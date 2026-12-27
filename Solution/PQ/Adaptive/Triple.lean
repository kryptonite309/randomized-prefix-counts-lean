module
public import Solution.PQ.Adaptive.Single

@[expose] public section

namespace PQ.Adaptive

variable {a b j n m F L A K p : Nat} {z : Nat → Nat} {ps : Nat → Policy}

theorem sixCap (h : ∀ i, i < 6 → cost (ps i) z ≤ F) :
    total 6 ps z ≤ 6*F := by
  have t (i : Nat) (hi : i ≤ 6) : total i ps z ≤ i*F := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      rw [total, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (h i hi)
  exact t 6 (Nat.le_refl _)

theorem total_branch (L p : Nat) (l r : Nat → Nat → Policy) (z : Nat → Nat) :
    total L (fun i => branch p (l i) (r i)) z =
      L + total L (fun i => l i (z p)) (left z p) +
          total L (fun i => r i (z p)) (right z p) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [total, cost_branch, ih]
    omega

theorem Win.pad (h : Win n m F L A ps) (hp : p ≤ n) : Win p m F L A ps :=
  ⟨fun i hi => (h.solves i hi).pad hp,
   fun i hi f hf => h.cap i hi f (hf.pad hp),
   fun f hf => h.save f (hf.pad hp)⟩

theorem Win.extend (h : Win n m F L A ps) (hp : 0 < L) (hk : L ≤ K) :
    ∃ qs, Win n m F K A qs := by
  let idx := fun i => if i < L then i else 0
  have ix : ∀ i, idx i < L := by intro i; unfold idx; split <;> assumption
  let qs := fun i => ps (idx i)
  refine ⟨qs, ⟨?_, ?_, ?_⟩⟩
  · exact fun i _ => h.solves _ (ix i)
  · exact fun i _ => h.cap _ (ix i)
  · intro f hf
    have he : ∀ k ≤ L, total k qs f = total k ps f := by
      intro k he
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [total, total, ih (by omega)]
        simp [qs, idx, show k < L by omega]
    induction hk with
    | refl =>
      rw [he L (Nat.le_refl _)]
      exact h.save f hf
    | @step K _ ih =>
      have hc : cost (qs K) f ≤ F := h.cap _ (ix K) f hf
      rw [total, Nat.succ_mul]
      omega

theorem single_six (ha : 1 ≤ a) (hz : Valid (3*2^a) 1 z) :
    total 6 (fun i => single a (i%3)) z + 2 ≤ 6*(a+2) := by
  have h0 := cost_single ha (show 0 < 3 by decide) (Nat.le_refl _) hz
  have h1 := cost_single ha (show 1 < 3 by decide) (Nat.le_refl _) hz
  have h2 := cost_single ha (show 2 < 3 by decide) (Nat.le_refl _) hz
  have e0 := hz.zero
  have e3 := hz.last (Nat.le_refl _)
  change 0 + cost (single a 0) z + cost (single a 1) z + cost (single a 2) z +
    cost (single a 0) z + cost (single a 1) z + cost (single a 2) z + 2 ≤ _
  by_cases h : z 0 < z (2^a)
  · have := save_single ha (show 0 < 3 by decide) (Nat.le_refl _) hz (by simpa using h)
    omega
  by_cases h' : z (2^a) < z (2*2^a)
  · have := save_single ha (show 1 < 3 by decide) (Nat.le_refl _) hz (by simpa using h')
    omega
  have hit : z (2*2^a) < z (3*2^a) := by omega
  have := save_single ha (show 2 < 3 by decide) (Nat.le_refl _) hz hit
  omega

def tripleHalf (a i j : Nat) : Policy :=
  if j=0 then .stop else if j=1 then single a (i%3) else regular a 3 j

theorem solve_tripleHalf (ha : 1 ≤ a) (i j : Nat) :
    Solves (3*2^a) j (tripleHalf a i j) := by
  unfold tripleHalf
  split
  · subst j; exact solve_zero _
  · split
    · subst j; exact solve_single ha (Nat.mod_lt i (by decide)) (Nat.le_refl _)
    · exact solve_regular (Nat.le_refl _)

theorem cap_tripleHalf (ha : 1 ≤ a) (i : Nat) (hz : Valid (3*2^a) j z) :
    cost (tripleHalf a i j) z ≤ a*j+2 := by
  unfold tripleHalf
  split
  · simp [cost]
  · split
    · subst j
      simpa using cost_single ha (Nat.mod_lt i (show 0 < 3 by decide)) (Nat.le_refl _) hz
    · exact cost_regular (Nat.le_refl _) hz

theorem save_tripleHalf (ha : 1 ≤ a) (hz : Valid (3*2^a) j z) :
    total 6 (fun i => tripleHalf a i j) z + (if j ≤ 1 then 2 else 0) ≤ 6*(a*j+2) := by
  by_cases hj : j ≤ 1
  · rw [ite_eq_left hj]
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · simp [total, tripleHalf, cost]
    · simpa [tripleHalf] using single_six ha hz
  · simp only [ite_eq_right hj, Nat.add_zero]
    exact sixCap fun i _ => cap_tripleHalf ha i hz

def tripleFull (a i : Nat) : Policy :=
  branch (3*2^a) (tripleHalf a i) (fun j => tripleHalf a i (3-j))

theorem threeFull (a : Nat) (ha : 1 ≤ a) :
    ∃ ps, Win (6*2^a) 3 (3*a+5) 6 2 ps := by
  have hp : 3*2^a ≤ 6*2^a := Nat.mul_le_mul_right _ (by decide)
  have hd : 6*2^a-3*2^a=3*2^a := by omega
  have add : ∀ j ≤ 3, a*j + a*(3-j) = 3*a := by
    intro j hj
    rw [← Nat.mul_add, Nat.add_sub_of_le hj, Nat.mul_comm]
  refine ⟨tripleFull a, ?_⟩
  constructor
  · intro i _
    apply solve_branch hp
    · exact fun j _ => solve_tripleHalf ha i j
    · intro j _
      rw [hd]
      exact solve_tripleHalf ha i _
  · intro i _ f hf
    have hr := hf.right hp
    rw [hd] at hr
    have hl := cap_tripleHalf ha i (hf.left (3*2^a))
    have hr' := cap_tripleHalf ha i hr
    have := add _ (hf.le (3*2^a))
    rw [tripleFull, cost_branch]
    omega
  · intro f hf
    have hr := hf.right hp
    rw [hd] at hr
    have hl := save_tripleHalf ha (hf.left (3*2^a))
    have hr' := save_tripleHalf ha hr
    have := add _ (hf.le (3*2^a))
    unfold tripleFull
    rw [total_branch]
    split at hl <;> split at hr' <;> omega

end PQ.Adaptive
