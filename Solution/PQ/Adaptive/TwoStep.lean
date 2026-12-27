module
public import Solution.PQ.Adaptive.Single
public import Solution.PQ.Adaptive.TwoFinite

@[expose] public section

/- Recursive step for two units. The two left starts favour the first
   two thirds of the remainder. The three right starts favour all three
   thirds of their remainder. Only a missing final site is padded.
   When both units are central the label is reused without reflection. -/
namespace PQ.Adaptive.TwoStep

variable {a i j k n p s t : Nat} {u : Policy} {z w : Nat → Nat}

def pair (p : Nat) (l r : Nat → Policy) : Policy :=
  branch p l fun j => r (2-j)

def central (a : Nat) (u : Policy) (j : Nat) : Policy :=
  if j = 2 then u else dyad (a+1) j

def remain (a i : Nat) (u : Policy) (j : Nat) : Policy :=
  if j = 0 then .stop else if j = 1 then single a i else u

def startL (a s t i : Nat) (u : Policy) : Policy :=
  pair s (dyad a) (remain a i (pair t (central a u) (dyad a)))

def startR (a s t i : Nat) (u : Policy) : Policy :=
  pair (s+t) (remain a i (pair s (dyad a) (central a u))) (dyad a)

def hit (s i : Nat) (z : Nat → Nat) : Prop := z (i*s) < z ((i+1)*s)

theorem solve_pair {l r : Nat → Policy}
    (hl : ∀ j ≤ 2, Solves s j (l j)) (hr : ∀ j ≤ 2, Solves t j (r j)) :
    Solves (s+t) 2 (pair s l r) := by
  apply solve_branch (Nat.le_add_right s t) hl
  intro j _
  rw [Nat.add_sub_cancel_left]
  exact hr (2-j) (by omega)

theorem central_solve (ht : t ≤ 2^(a+1)) (hu : Solves t 2 u) :
    ∀ j ≤ 2, Solves t j (central a u j) := by
  intro j _
  unfold central
  split
  · subst j; exact hu
  · exact solve_dyad ht

theorem remain_solve (ha : 1 ≤ a) (hi : i < 3) (hn : n ≤ 3*2^a)
    (hu : Solves n 2 u) : ∀ j ≤ 2, Solves n j (remain a i u j) := by
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · exact solve_zero _
  · exact solve_single ha hi hn
  · exact hu

theorem solve_left (ha : 1 ≤ a) (hi : i < 3) (hs : s = 2^a)
    (ht : t ≤ 2*s) (hu : Solves t 2 u) :
    Solves (s+t+s) 2 (startL a s t i u) := by
  rw [Nat.add_assoc]
  refine solve_pair (fun _ _ => solve_dyad (Nat.le_of_eq hs))
    (remain_solve ha hi (by omega) (solve_pair (central_solve ?_ hu)
      (fun _ _ => solve_dyad (Nat.le_of_eq hs))))
  rw [Nat.pow_succ]; omega

theorem solve_right (ha : 1 ≤ a) (hi : i < 3) (hs : s = 2^a)
    (ht : t ≤ 2*s) (hu : Solves t 2 u) :
    Solves (s+t+s) 2 (startR a s t i u) := by
  refine solve_pair (remain_solve ha hi (by omega) (solve_pair
    (fun _ _ => solve_dyad (Nat.le_of_eq hs)) (central_solve ?_ hu))) (fun _ _ => solve_dyad (Nat.le_of_eq hs))
  rw [Nat.pow_succ]; omega

theorem inner (hs : s = 2^a) (ht : t ≤ 2*s)
    (hz : Valid t j z) (hw : Valid s k w) (h : j + k = 2)
    (cap : ∀ v, Valid t 2 v → cost u v ≤ 2*a+1) :
    cost (dyad a k) w + cost (central a u j) z ≤ 2*a+1 ∧
      (j=2 → cost u z < 2*a+1 →
        cost (dyad a k) w + cost (central a u j) z < 2*a+1) := by
  have hh : t ≤ 2^(a+1) := by rw [Nat.pow_succ]; omega
  have hd := cost_dyad (Nat.le_of_eq hs) hw
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · have : k=2 := by omega
    subst k
    have := cost_dyad hh hz
    simp [central]
    omega
  · have : k=1 := by omega
    subst k
    have := cost_dyad hh hz
    simp [central]
    omega
  · have : k=0 := by omega
    subst k
    have := cap z hz
    simp [central]
    omega

theorem outer {C : Prop} (ha : 1 ≤ a) (hi : i < 3) (hs : s = 2^a)
    (hn : n ≤ 3*s) (hz : Valid n j z) (hw : Valid s k w) (h : j+k=2)
    (h2 : j=2 → cost u z ≤ 2*a+2 ∧ (C → cost u z < 2*a+2)) :
    cost (dyad a k) w + cost (remain a i u j) z ≤ 2*a+2 ∧
      (j=0 ∨ (j=1 ∧ hit s i z) ∨ (j=2 ∧ C) →
        cost (dyad a k) w + cost (remain a i u j) z < 2*a+2) := by
  have hd := cost_dyad (Nat.le_of_eq hs) hw
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · have : k=2 := by omega
    subst k
    simp [remain, cost]
    omega
  · have : k=1 := by omega
    subst k
    have hn' : n ≤ 3*2^a := by omega
    have hc := cost_single ha hi hn' hz
    have hf : hit s i z → cost (single a i) z ≤ a+1 := by
      subst s
      exact save_single ha hi hn' hz
    simp [remain]
    constructor
    · omega
    · intro H
      have := hf (by simpa using H)
      omega
  · have : k=0 := by omega
    subst k
    obtain ⟨hc,hf⟩ := h2 rfl
    simp [remain]
    constructor
    · omega
    · intro H
      have := hf (by simpa using H)
      omega

end PQ.Adaptive.TwoStep
