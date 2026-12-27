module
public import Solution.PQ.Adaptive.TwoStep

@[expose] public section

namespace PQ.Adaptive.TwoStep

variable {a i s t : Nat} {u : Policy} {z : Nat → Nat}

theorem inner_left (hs : s = 2^a) (ht : t ≤ 2*s)
    (hz : Valid (t+s) 2 z) (cap : ∀ v, Valid t 2 v → cost u v ≤ 2*a+1) :
    let e := pair t (central a u) (dyad a)
    cost e z ≤ 2*a+2 ∧ (z t = 2 → cost u (left z t) < 2*a+1 → cost e z < 2*a+2) := by
  have hzr := hz.right (Nat.le_add_right t s)
  rw [Nat.add_sub_cancel_left] at hzr
  have := hz.le t
  obtain ⟨b,h⟩ := inner hs ht (hz.left t) hzr (by omega) cap
  simp only [pair, cost_branch]
  constructor
  · omega
  · intro h1 h2
    have := h h1 h2
    omega

theorem inner_right (hs : s = 2^a) (ht : t ≤ 2*s)
    (hz : Valid (s+t) 2 z) (cap : ∀ v, Valid t 2 v → cost u v ≤ 2*a+1) :
    let e := pair s (dyad a) (central a u)
    cost e z ≤ 2*a+2 ∧ (z s = 0 → cost u (right z s) < 2*a+1 → cost e z < 2*a+2) := by
  have hzr := hz.right (Nat.le_add_right s t)
  rw [Nat.add_sub_cancel_left] at hzr
  have := hz.le s
  obtain ⟨b,h⟩ := inner hs ht hzr (hz.left s) (by omega) cap
  simp only [pair, cost_branch]
  constructor
  · omega
  · intro h1 h2
    have := h (by omega) h2
    omega

def inside (s t : Nat) (z : Nat → Nat) := left (right z s) t

theorem inside_eq (s t : Nat) (z : Nat → Nat) :
    inside s t z = right (left z (s+t)) s := by
  funext j
  unfold inside left right
  simp only
  rw [show min s (s+t) = s by omega, show min (s+j) (s+t) = s + min j t by omega]

def recursiveSave (a s t : Nat) (u : Policy) (z : Nat → Nat) : Prop :=
  z s = 0 ∧ z (s+t) = 2 ∧ cost u (inside s t z) < 2*a+1

def favourL (s i : Nat) (z : Nat → Nat) : Prop :=
  z s = 2 ∨ (z s = 1 ∧ hit s i (right z s))

def favourR (s t i : Nat) (z : Nat → Nat) : Prop :=
  z (s+t) = 0 ∨ (z (s+t) = 1 ∧ hit s i (left z (s+t)))

theorem left_cost (ha : 1 ≤ a) (hi : i < 3) (hs : s = 2^a)
    (ht : t ≤ 2*s) (hz : Valid (s+t+s) 2 z)
    (cap : ∀ v, Valid t 2 v → cost u v ≤ 2*a+1) :
    cost (startL a s t i u) z ≤ 2*a+3 ∧
    (favourL s i z ∨ recursiveSave a s t u z → cost (startL a s t i u) z < 2*a+3) := by
  have hw := hz.right (show s ≤ s+t+s by omega)
  rw [show s+t+s-s = t+s by omega] at hw
  have := hz.le s
  have aux : 2-z s=2 →
      let e := pair t (central a u) (dyad a)
      cost e (right z s) ≤ 2*a+2 ∧
        (recursiveSave a s t u z → cost e (right z s) < 2*a+2) := by
    intro h2
    rw [h2] at hw
    obtain ⟨b,h⟩ := inner_left hs ht hw cap
    refine ⟨b, ?_⟩
    intro hr
    apply h _ hr.2.2
    unfold right
    rw [hr.1,hr.2.1]
  obtain ⟨b,h⟩ := outer ha hi hs (by omega) hw (hz.left s) (by omega) aux
  simp only [startL, pair, cost_branch] at b h ⊢
  constructor
  · omega
  · intro hh
    have h' := h (by
      rcases hh with (ha | ⟨ha,hb⟩) | hr
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega,hb⟩)
      · exact Or.inr (Or.inr ⟨by rw [hr.1], hr⟩))
    omega

theorem right_cost (ha : 1 ≤ a) (hi : i < 3) (hs : s = 2^a)
    (ht : t ≤ 2*s) (hz : Valid (s+t+s) 2 z)
    (cap : ∀ v, Valid t 2 v → cost u v ≤ 2*a+1) :
    cost (startR a s t i u) z ≤ 2*a+3 ∧
    (favourR s t i z ∨ recursiveSave a s t u z → cost (startR a s t i u) z < 2*a+3) := by
  have hw := hz.right (Nat.le_add_right (s+t) s)
  rw [Nat.add_sub_cancel_left] at hw
  have := hz.le (s+t)
  have hl := hz.left (s+t)
  have aux : z (s+t)=2 →
      let e := pair s (dyad a) (central a u)
      cost e (left z (s+t)) ≤ 2*a+2 ∧
        (recursiveSave a s t u z → cost e (left z (s+t)) < 2*a+2) := by
    intro h2
    rw [h2] at hl
    obtain ⟨b,h⟩ := inner_right hs ht hl cap
    refine ⟨b, ?_⟩
    intro hr
    apply h
    · unfold left
      rw [show min s (s+t) = s by omega, hr.1]
    · rw [← inside_eq]
      exact hr.2.2
  obtain ⟨b,h⟩ := outer ha hi hs (by omega) hl hw (by omega) aux
  simp only [startR, pair, cost_branch] at b h ⊢
  constructor
  · omega
  · intro hh
    have h' := h (by
      rcases hh with (ha | hb) | hr
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr ⟨hr.2.1, hr⟩))
    omega

end PQ.Adaptive.TwoStep
