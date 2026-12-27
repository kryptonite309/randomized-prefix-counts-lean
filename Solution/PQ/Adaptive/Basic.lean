module
public import Solution.PQ.Adaptive.Core

@[expose] public section

/-! A binary split skips empty intervals. Each count is charged at most once
per level per occupied rank, so duplicates only reduce its cost. -/

namespace PQ.Adaptive

variable {a b j n : Nat} {z : Nat → Nat}

def dyad : Nat → Nat → Policy
  | 0, _ => .stop
  | a+1, j => if j = 0 then .stop else
      branch (2^a) (dyad a) (fun i => dyad a (j-i))

theorem dyad_empty (a : Nat) : dyad a 0 = .stop := by
  cases a <;> simp [dyad]

theorem solve_dyad_full (a j : Nat) : Solves (2^a) j (dyad a j) := by
  induction a generalizing j with
  | zero => exact solve_one j
  | succ a ih =>
    rw [dyad]
    split
    · subst j; exact solve_zero _
    · rw [Nat.pow_succ]
      apply solve_branch (by omega)
      · intro i _; exact ih i
      · intro i _
        apply (ih (j-i)).pad
        omega

theorem solve_dyad (hn : n ≤ 2^a) : Solves n j (dyad a j) :=
  (solve_dyad_full a j).pad hn

theorem cost_dyad_full (a j : Nat) (z : Nat → Nat) (hz : Valid (2^a) j z) :
    cost (dyad a j) z ≤ a*j := by
  induction a generalizing j z with
  | zero => simp [dyad, cost]
  | succ a ih =>
    rw [dyad]
    split
    · simp [cost]
    · have hp : 2^a ≤ 2^(a+1) := by rw [Nat.pow_succ]; omega
      have hl := ih _ _ (hz.left (2^a))
      have hr := ih _ _ ((hz.right hp).pad (by rw [Nat.pow_succ]; omega))
      have hj := hz.le (2^a)
      have sum : a * z (2^a) + a * (j - z (2^a)) = a*j := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hj]
      rw [cost_branch, Nat.succ_mul]
      omega

theorem cost_dyad (hn : n ≤ 2^a) (hz : Valid n j z) : cost (dyad a j) z ≤ a*j :=
  cost_dyad_full a j z (hz.pad hn)

/-- At most b intervals of dyadic capacity. -/
def regular (a : Nat) : Nat → Nat → Policy
  | 0, _ => .stop
  | b+1, j => if b = 0 then dyad a j else
      branch (2^a) (dyad a) (fun i => regular a b (j-i))

theorem solve_regular_full (a b j : Nat) : Solves (b*2^a) j (regular a b j) := by
  induction b generalizing j with
  | zero => exact (solve_one j).pad (by simp)
  | succ b ih =>
    rw [regular]
    split
    · subst b; exact solve_dyad (by simp)
    · rw [Nat.succ_mul]
      apply solve_branch (by omega)
      · intro i _; exact solve_dyad_full a i
      · intro i _
        exact (ih (j-i)).pad (by omega)

theorem solve_regular (hn : n ≤ b*2^a) : Solves n j (regular a b j) :=
  (solve_regular_full a b j).pad hn

theorem cost_regular_full (a b j : Nat) (z : Nat → Nat) (hz : Valid (b*2^a) j z) :
    cost (regular a b j) z ≤ a*j+(b-1) := by
  induction b generalizing j z with
  | zero => simp [regular, cost]
  | succ b ih =>
    rw [regular]
    split
    · subst b
      simpa using cost_dyad (a := a) (by simp) hz
    · have hp : 2^a ≤ (b+1)*2^a := by rw [Nat.succ_mul]; omega
      have hl := cost_dyad_full _ _ _ (hz.left (2^a))
      have hr := ih _ _ ((hz.right hp).pad (by rw [Nat.succ_mul]; omega))
      have hj := hz.le (2^a)
      have sum : a * z (2^a) + a * (j - z (2^a)) = a*j := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hj]
      rw [cost_branch]
      omega

theorem cost_regular (hn : n ≤ b*2^a) (hz : Valid n j z) :
    cost (regular a b j) z ≤ a*j + (b-1) :=
  cost_regular_full a b j z (hz.pad hn)

end PQ.Adaptive
