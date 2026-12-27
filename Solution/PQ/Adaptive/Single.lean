module
public import Solution.PQ.Adaptive.Basic

@[expose] public section

namespace PQ.Adaptive

/-- Search two consecutive intervals of capacities 2^a and 2^b. -/
def pairDyad (a b j : Nat) : Policy :=
  if j = 0 then .stop else branch (2^a) (dyad a) (fun i => dyad b (j-i))

theorem solve_pairDyad (a b j : Nat) :
    Solves (2^a+2^b) j (pairDyad a b j) := by
  unfold pairDyad
  split
  · subst j; exact solve_zero _
  · apply solve_branch (Nat.le_add_right _ _)
    · intro i _; exact solve_dyad_full a i
    · intro i _; apply solve_dyad; simp

theorem cost_pairDyad (a b : Nat) {z : Nat → Nat}
    (hz : Valid (2^a+2^b) 1 z) :
    cost (pairDyad a b 1) z ≤ 1 + (if z (2^a) = 0 then b else a) := by
  have hl := cost_dyad_full _ _ _ (hz.left (2^a))
  have hr := cost_dyad (a := b) (by simp) (hz.right (p := 2^a) (Nat.le_add_right _ _))
  simp only [pairDyad, Nat.one_ne_zero, ite_false, cost_branch]
  have := hz.le (2^a)
  by_cases h : z (2^a) = 0
  · simp [h] at hl hr ⊢
    omega
  · have he : z (2^a) = 1 := by omega
    simp [he] at hl hr ⊢
    omega

def centre (a : Nat) : Policy :=
  branch (2^(a+1)+2^a) (pairDyad (a+1) a) (fun j => pairDyad a (a+1) (1-j))

theorem solve_centre (a : Nat) : Solves (3*2^(a+1)) 1 (centre a) := by
  unfold centre
  apply solve_branch (by rw [Nat.pow_succ]; omega)
  · intro i _; exact solve_pairDyad _ _ i
  · intro i _; apply (solve_pairDyad _ _ _).pad; rw [Nat.pow_succ]; omega

theorem cost_centre (a : Nat) {z : Nat → Nat} (hz : Valid (3*2^(a+1)) 1 z) :
    cost (centre a) z ≤ a+2 ∨
    (cost (centre a) z ≤ a+3 ∧ z (2^(a+1)) = z (2*2^(a+1))) := by
  let p := 2^(a+1)+2^a
  have p1 : 2^(a+1) ≤ p := Nat.le_add_right _ _
  have p2 : p ≤ 2*2^(a+1) := by unfold p; rw [Nat.pow_succ]; omega
  have hp : p+2^a = 2*2^(a+1) := by unfold p; rw [Nat.pow_succ]; omega
  have he := hz.le p
  unfold centre
  rw [cost_branch]
  change 1 + cost (pairDyad (a+1) a (z p)) (left z p) +
      cost (pairDyad a (a+1) (1-z p)) (right z p) ≤ _ ∨
    (1 + cost (pairDyad (a+1) a (z p)) (left z p) +
      cost (pairDyad a (a+1) (1-z p)) (right z p) ≤ _ ∧ _)
  by_cases h : z p = 0
  · have hr := (hz.right (p := p) (by omega)).pad
        (show 3*2^(a+1)-p ≤ 2^a+2^(a+1) by unfold p; rw [Nat.pow_succ]; omega)
    rw [h, Nat.sub_zero] at hr ⊢
    have c := cost_pairDyad _ _ hr
    have hx : right z p (2^a) = z (2*2^(a+1)) := by simp [right, hp, h]
    have := hz.mono p1
    rw [hx] at c
    have c0 : cost (pairDyad (a+1) a 0) (left z p) = 0 := by rfl
    split at c <;> omega
  · have h1 : z p = 1 := by omega
    have hl := hz.left p
    rw [h1] at hl ⊢
    have c := cost_pairDyad (a+1) a hl
    have hx : left z p (2^(a+1)) = z (2^(a+1)) := by simp [left, Nat.min_eq_left p1]
    have := hz.le (2^(a+1))
    have := hz.mono p2
    have := hz.le (2*2^(a+1))
    rw [hx] at c
    have c0 : cost (pairDyad a (a+1) (1-1)) (right z p) = 0 := by rfl
    split at c <;> omega

/-- The chosen third is cheaper by one query whenever it contains the unit. -/
def single (a i : Nat) : Policy :=
  if i = 0 then pairDyad a (a+1) 1 else
  if i = 1 then centre (a-1) else pairDyad (a+1) a 1

variable {a i n : Nat} {z : Nat → Nat}

theorem solve_single (ha : 1 ≤ a) (_hi : i < 3) (hn : n ≤ 3*2^a) :
    Solves n 1 (single a i) := by
  unfold single
  split
  · apply (solve_pairDyad _ _ _).pad; rw [Nat.pow_succ]; omega
  · split
    · apply (solve_centre _).pad; rw [Nat.sub_add_cancel ha]; exact hn
    · apply (solve_pairDyad _ _ _).pad; rw [Nat.pow_succ]; omega

theorem single_aux (ha : 1 ≤ a) (hi : i < 3) (hn : n ≤ 3*2^a) (hz : Valid n 1 z) :
    cost (single a i) z ≤ a+1 ∨
    (cost (single a i) z ≤ a+2 ∧ z (i*2^a) = z ((i+1)*2^a)) := by
  have hend := hz.last hn
  have hz0 := hz.zero
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with h|h|h <;> subst i
  · have c := cost_pairDyad a (a+1)
        (hz.pad (show n ≤ 2^a+2^(a+1) by rw [Nat.pow_succ]; omega))
    simp [single]
    split at c <;> omega
  · have hp : a-1+1=a := by omega
    have c := cost_centre (a-1) (hz.pad (by rw [hp]; exact hn))
    rw [hp] at c
    simp [single]
    omega
  · have c := cost_pairDyad (a+1) a
        (hz.pad (show n ≤ 2^(a+1)+2^a by rw [Nat.pow_succ]; omega))
    have hle := hz.le (2*2^a)
    have eq : 2^(a+1)=2*2^a := by rw [Nat.pow_succ, Nat.mul_comm]
    simp [single]
    rw [eq] at c
    split at c <;> omega

theorem cost_single (ha : 1 ≤ a) (hi : i < 3) (hn : n ≤ 3*2^a) (hz : Valid n 1 z) :
    cost (single a i) z ≤ a+2 := by
  have := single_aux ha hi hn hz
  omega

theorem save_single (ha : 1 ≤ a) (hi : i < 3) (hn : n ≤ 3*2^a) (hz : Valid n 1 z)
    (hit : z (i*2^a) < z ((i+1)*2^a)) : cost (single a i) z ≤ a+1 := by
  have := single_aux ha hi hn hz
  omega

end PQ.Adaptive
