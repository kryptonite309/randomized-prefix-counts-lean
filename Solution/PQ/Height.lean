module
public import Solution.PQ.Fixed.Fixed

@[expose] public section

/-! Height and the number of internal nodes surviving a height truncation. -/
namespace PrefixCounts.Fixed

def Tree.height : Tree → ℕ
  | .leaf => 0
  | .node l r => max l.height r.height + 1

def Tree.above (q : ℕ) : Tree → ℕ
  | .leaf => 0
  | .node l r =>
    if q < max l.height r.height + 1 then 1 + l.above q + r.above q else 0

theorem Tree.width_le_pow_height (t : Tree) : t.width ≤ 2^t.height := by
  induction t with
  | leaf => simp [width,height]
  | node l r il ir =>
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.height r.height)
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.height r.height)
    rw [width,height,Nat.pow_succ]
    omega

theorem Tree.above_zero_of_height_le (t : Tree) (q : ℕ) (h : t.height ≤ q) :
    t.above q = 0 := by
  cases t with
  | leaf => rfl
  | node l r =>
    rw [height] at h
    rw [above, ite_eq_right (Nat.not_lt_of_le h)]

theorem Tree.width_le_capacity (t : Tree) (q : ℕ) :
    t.width ≤ (t.above q+1)*2^q := by
  induction t with
  | leaf =>
    have : 0 < 2^q := Nat.pow_pos (by decide)
    simp only [width,above,Nat.zero_add,Nat.one_mul]
    omega
  | node l r il ir =>
    by_cases h : q < max l.height r.height + 1
    · rw [width,above,ite_eq_left h,
          show 1+l.above q+r.above q+1 = (l.above q+1)+(r.above q+1) by omega,
          Nat.add_mul]
      exact Nat.add_le_add il ir
    · have hh : (l.node r).height ≤ q := by rw [height]; omega
      rw [Tree.above_zero_of_height_le _ _ hh,Nat.zero_add,Nat.one_mul]
      exact Nat.le_trans (l.node r).width_le_pow_height
        (Nat.pow_le_pow_right (by decide) hh)

end PrefixCounts.Fixed
