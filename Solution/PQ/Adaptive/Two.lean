module
public import Solution.PQ.Adaptive.TwoBudget

@[expose] public section

namespace PQ.Adaptive
namespace TwoStep

variable {a i s t n F : Nat} {z : Nat → Nat} {ps : Nat → Policy}

def extend (a s t : Nat) (ps : Nat → Policy) (i : Nat) : Policy :=
  if i < 2 then startL a s t i (ps i) else startR a s t (i-2) (ps i)

def fav (s t i : Nat) (z : Nat → Nat) : Prop :=
  if i < 2 then favourL s i z else favourR s t (i-2) z

theorem cover (ht : t ≤ 2*s) (hz : Valid (s+t+s) 2 z) :
    (∃ i < 5, fav s t i z) ∨ (z s = 0 ∧ z (s+t) = 2) := by
  have hx := hz.le s
  have hy := hz.le (s+t)
  by_cases h0 : z (s+t) = 0
  · exact Or.inl ⟨2, by decide, Or.inl h0⟩
  by_cases h1 : z (s+t) = 1
  · have hl := hz.left (s+t)
    rw [h1] at hl
    let v := left z (s+t)
    have vz : v 0 = 0 := hl.zero
    have vl : v (3*s) = 1 := hl.last (by omega)
    left
    rcases (show v 0 < v s ∨ v s < v (2*s) ∨ v (2*s) < v (3*s) by omega)
      with h | h | h
    · refine ⟨2, by decide, Or.inr ⟨h1, ?_⟩⟩
      change v (0*s) < v (1*s)
      simpa using h
    · refine ⟨3, by decide, Or.inr ⟨h1, ?_⟩⟩
      change v (1*s) < v (2*s)
      simpa using h
    · exact ⟨4, by decide, Or.inr ⟨h1,h⟩⟩
  have h2 : z (s+t) = 2 := by omega
  by_cases h : z s = 0
  · exact Or.inr ⟨h,h2⟩
  by_cases h' : z s = 2
  · exact Or.inl ⟨0, by decide, Or.inl h'⟩
  have h1' : z s = 1 := by omega
  let v := right z s
  have vz : v 0 = 0 := by simp [v,right]
  have vl : 1 ≤ v (2*s) := by
    have := hz.mono (show s+t ≤ s+2*s by omega)
    unfold v right
    omega
  left
  rcases (show v 0 < v s ∨ v s < v (2*s) by omega) with h | h
  · refine ⟨0, by decide, Or.inr ⟨h1', ?_⟩⟩
    change v (0*s) < v (1*s)
    simpa using h
  · refine ⟨1, by decide, Or.inr ⟨h1', ?_⟩⟩
    change v (1*s) < v (2*s)
    simpa using h

theorem extend_cost (ha : 1 ≤ a) (hs : s=2^a) (ht : t ≤ 2*s)
    (win : Win t 2 (2*a+1) 5 1 ps) (hi : i < 5) (hz : Valid (s+t+s) 2 z) :
    cost (extend a s t ps i) z ≤ 2*a+3 ∧
    (fav s t i z ∨ recursiveSave a s t (ps i) z →
      cost (extend a s t ps i) z < 2*a+3) := by
  unfold extend fav
  split
  · exact left_cost ha (by omega) hs ht hz (win.cap i hi)
  · exact right_cost ha (by omega) hs ht hz (win.cap i hi)

theorem saved (win : Win n 2 F 5 1 ps) (hz : Valid n 2 z) :
    ∃ i < 5, cost (ps i) z < F := by
  have h := win.save z hz
  simp only [total] at h
  by_cases h0 : cost (ps 0) z < F
  · exact ⟨0, by decide, h0⟩
  by_cases h1 : cost (ps 1) z < F
  · exact ⟨1, by decide, h1⟩
  by_cases h2 : cost (ps 2) z < F
  · exact ⟨2, by decide, h2⟩
  by_cases h3 : cost (ps 3) z < F
  · exact ⟨3, by decide, h3⟩
  exact ⟨4, by decide, by omega⟩

theorem bound_total (cap : ∀ i < 5, cost (ps i) z ≤ F)
    (one : ∃ i < 5, cost (ps i) z < F) : total 5 ps z + 1 ≤ 5 * F := by
  obtain ⟨i,hi,h⟩ := one
  have h0 := cap 0 (by decide)
  have h1 := cap 1 (by decide)
  have h2 := cap 2 (by decide)
  have h3 := cap 3 (by decide)
  have h4 := cap 4 (by decide)
  simp only [total]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega

theorem step (ha : 1 ≤ a) (hs : s=2^a) (ht : t ≤ 2*s)
    (win : Win t 2 (2*a+1) 5 1 ps) :
    Win (s+t+s) 2 (2*a+3) 5 1 (extend a s t ps) := by
  constructor
  · intro i hi
    unfold extend
    split
    · exact solve_left ha (by omega) hs ht (win.solves i hi)
    · exact solve_right ha (by omega) hs ht (win.solves i hi)
  · intro i hi z hz
    exact (extend_cost ha hs ht win hi hz).1
  · intro z hz
    apply bound_total (fun i hi => (extend_cost ha hs ht win hi hz).1)
    rcases cover ht hz with ⟨i,hi,h⟩ | ⟨h0,h2⟩
    · exact ⟨i,hi,(extend_cost ha hs ht win hi hz).2 (Or.inl h)⟩
    · have hw : Valid t 2 (inside s t z) := by
        have h := (hz.right (show s ≤ s+t+s by omega)).left t
        have hr : right z s t = 2 := by unfold right; rw [h0,h2]
        rw [hr] at h
        exact h
      obtain ⟨i,hi,h⟩ := saved win hw
      exact ⟨i,hi,(extend_cost ha hs ht win hi hz).2 (Or.inr ⟨h0,h2,h⟩)⟩

/-- The first five rows of the published 15-site table already save one
    in aggregate. This avoids a separate 7-site base construction. -/
theorem five15 : TwoCert.accept TwoCert.table15 15 5 7 34 = true := by
  decide +kernel

theorem seed : ∃ ps, Win 15 2 7 5 1 ps :=
  ⟨_, TwoCert.accepted_win five15 (by decide)⟩

theorem familyFromTwo (a : Nat) (ha : 2 ≤ a) :
    ∃ ps, Win (4*2^a-1) 2 (2*a+3) 5 1 ps := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 1
    · subst a; exact seed
    obtain ⟨ps,w⟩ := ih (by omega)
    have hp : 0 < 2^a := Nat.pow_pos (by decide)
    have ht : 4*2^a-1 ≤ 2*2^(a+1) := by rw [Nat.pow_succ]; omega
    have he : 2*a+3 = 2*(a+1)+1 := by omega
    rw [he] at w
    have r := step (a:=a+1) (by omega) rfl ht w
    rw [show 2^(a+1)+(4*2^a-1)+2^(a+1) = 4*2^(a+1)-1 by
      rw [Nat.pow_succ]; omega] at r
    exact ⟨_,r⟩

theorem family (a : Nat) (ha : 3 ≤ a) :
    ∃ ps, Win (4*2^a-1) 2 (2*a+3) 5 1 ps :=
  familyFromTwo a (by omega)

end TwoStep

theorem twoFive (a : Nat) (ha : 2 ≤ a) :
    ∃ ps, Win (4*2^a-1) 2 (2*a+3) 5 1 ps :=
  TwoStep.familyFromTwo a ha

theorem twoLarge (a : Nat) (ha : 4 ≤ a) :
    ∃ ps, Win (4*2^a-1) 2 (2*a+3) 5 1 ps :=
  TwoStep.family a (by omega)

end PQ.Adaptive
