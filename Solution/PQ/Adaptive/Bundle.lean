module
public import Solution.PQ.Adaptive.Triple

@[expose] public section

/-! A local guarantee that survives an arbitrary observed count. We charge
an additional half query per unit of shortfall from the reference count.
These charges telescope at every separating query. -/
namespace PQ.Adaptive

def budget (a u j : Nat) := a*j + 2*u - 1
def sites (a u : Nat) := 2*u*2^a - 1

structure LocalWin (a n u j A : Nat) (ps : Nat → Policy) : Prop where
  solves : ∀ i, i < 6 → Solves n j (ps i)
  cap : ∀ i, i < 6 → ∀ z, Valid n j z → cost (ps i) z ≤ budget a u j
  save : ∀ z, Valid n j z →
    total 6 ps z + A + 3*u ≤ 6*budget a u j + 3*j

def Bundle (a n u A : Nat) : Prop :=
  ∃ plan : Nat → Nat → Policy, ∀ j, LocalWin a n u j A (plan j)

variable {a n p u v A B j : Nat}

theorem local_target {ps : Nat → Policy} (hw : Win n u (budget a u u) 6 A ps) :
    LocalWin a n u u A ps where
  solves := hw.solves
  cap := hw.cap
  save z hz := Nat.add_le_add_right (hw.save z hz) _

def cheap (a u j : Nat) : Policy :=
  if j < u then regular (a+1) u j else regular a (2*u) j

theorem fallback (hn : n ≤ 2*u*2^a) (hu : 0 < u) (hA : A ≤ 3)
    (hj : j ≠ u) : LocalWin a n u j A (fun _ => cheap a u j) := by
  by_cases h : j < u
  · have he : n ≤ u * 2^(a+1) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (u * 2^a),
        ← Nat.mul_assoc]
      exact hn
    have hc (z) (hz : Valid n j z) := cost_regular he hz
    simp only [cheap, ite_eq_left h]
    constructor
    · exact fun _ _ => solve_regular he
    · intro _ _ z hz
      have := hc z hz
      unfold budget
      rw [Nat.succ_mul] at this
      omega
    · intro z hz
      have sc : total 6 (fun _ => regular (a+1) u j) z ≤ 6*((a+1)*j+(u-1)) :=
        sixCap (fun _ _ => hc z hz)
      unfold budget
      rw [Nat.succ_mul a j] at sc
      omega
  · simp only [cheap, ite_eq_right h]
    constructor
    · exact fun _ _ => solve_regular hn
    · intro _ _ z hz
      have := cost_regular hn hz
      unfold budget
      omega
    · intro z hz
      have sc : total 6 (fun _ => regular a (2*u) j) z ≤ 6*(a*j+(2*u-1)) :=
        sixCap (fun _ _ => cost_regular hn hz)
      unfold budget
      omega

theorem bundle_of_win (hn : n ≤ 2*u*2^a) (hu : 0 < u) (hA : A ≤ 3)
    (h : ∃ ps, Win n u (budget a u u) 6 A ps) : Bundle a n u A := by
  obtain ⟨ps,hp⟩ := h
  refine ⟨fun j => if j=u then ps else fun _ => cheap a u j, ?_⟩
  intro j
  dsimp only
  split
  · subst j; exact local_target hp
  · exact fallback hn hu hA (by assumption)

theorem budget_add (a j i : Nat) (hi : i ≤ j) (hu : 0 < u) (hv : 0 < v) :
    budget a (u+v) j = 1 + budget a u i + budget a v (j-i) := by
  have e : a*i+a*(j-i)=a*j := by rw [← Nat.mul_add, Nat.add_sub_of_le hi]
  unfold budget
  omega

theorem join_local (l r : Nat → Nat → Policy)
    (hl : ∀ i, LocalWin a n u i A (l i)) (hr : ∀ i, LocalWin a p v i B (r i))
    (hu : 0 < u) (hv : 0 < v) (j : Nat) :
    LocalWin a (n+p) (u+v) j (A+B)
      (fun k => branch n (fun i => l i k) (fun i => r (j-i) k)) := by
  have hp := Nat.le_add_right n p
  constructor
  · intro k hk
    apply solve_branch hp
    · exact fun i _ => (hl i).solves _ hk
    · intro i _
      rw [Nat.add_sub_cancel_left]
      exact (hr _).solves _ hk
  · intro k hk z hz
    have hz' := hz.right hp
    rw [Nat.add_sub_cancel_left] at hz'
    have c := (hl _).cap _ hk _ (hz.left n)
    have d := (hr _).cap _ hk _ hz'
    rw [cost_branch, budget_add _ _ _ (hz.le n) hu hv]
    omega
  · intro z hz
    have hz' := hz.right hp
    rw [Nat.add_sub_cancel_left] at hz'
    have c := (hl _).save _ (hz.left n)
    have d := (hr _).save _ hz'
    have h := hz.le n
    rw [total_branch, budget_add _ _ _ h hu hv]
    change 6 + total 6 (l (z n)) (left z n) + total 6 (r (j-z n)) (right z n) +
      (A+B) + 3*(u+v) ≤ _
    omega

theorem Bundle.join (hl : Bundle a n u A) (hr : Bundle a p v B)
    (hu : 0 < u) (hv : 0 < v) : Bundle a (n+p) (u+v) (A+B) := by
  obtain ⟨l,h⟩ := hl
  obtain ⟨r,g⟩ := hr
  exact ⟨_, join_local l r h g hu hv⟩

theorem Bundle.exact (h : Bundle a n u A) : ∃ ps, Win n u (budget a u u) 6 A ps := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l u, (hl u).solves, (hl u).cap, ?_⟩
  intro z hz
  have := (hl u).save z hz
  omega

theorem full3 (a : Nat) (ha : 1 ≤ a) : Bundle a (6*2^a) 3 2 := by
  apply bundle_of_win (u := 3) (a := a) (Nat.le_refl _) (by decide) (by decide)
  rw [show budget a 3 3 = 3*a+5 by unfold budget; omega]
  exact threeFull a ha

theorem short3 (a : Nat) (ha : 1 ≤ a) : Bundle a (sites a 3) 3 2 := by
  apply bundle_of_win (Nat.sub_le _ _) (by decide) (by decide)
  obtain ⟨ps,hw⟩ := (full3 a ha).exact
  exact ⟨ps, hw.pad (Nat.sub_le _ _)⟩

theorem Bundle.addThree (h : Bundle a (sites a u) u A) (ha : 1 ≤ a) (hu : 0 < u) :
    Bundle a (sites a (u+3)) (u+3) (A+2) := by
  have hd := (full3 a ha).join h (by decide) hu
  have he : 6*2^a+sites a u = sites a (u+3) := by
    have hp : 1 ≤ 2*u*2^a := Nat.mul_pos (Nat.mul_pos (by decide) hu) (Nat.pow_pos (by decide))
    unfold sites
    rw [Nat.mul_add 2 u 3, Nat.add_mul]
    omega
  rw [he, Nat.add_comm 3 u, Nat.add_comm 2 A] at hd
  exact hd

end PQ.Adaptive
