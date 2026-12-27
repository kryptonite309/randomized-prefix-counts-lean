module
public import Solution.PQ.Height

@[expose] public section

/-! One input for both capacity-equality cases of a height-capped fixed tree.
All offsets are absolute site indices, including inside subtrees. -/
namespace PrefixCounts.Fixed

/-- One unit on site one of every other nominal block of size 2^a. -/
def commonInput (m a : ℕ) : List ℕ :=
  (List.range m).map fun i => 2*i*2^a+1

theorem common_length (m a : ℕ) : (commonInput m a).length = m := by
  simp [commonInput]

theorem common_sorted (m a : ℕ) : (commonInput m a).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_lt_range.imp
  intro i j ij
  exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_right
    (show 2*i < 2*j by omega) (Nat.pow_pos (by decide)))

theorem common_valid {m a : ℕ} (ha : 2 ≤ a) :
    ∀ x ∈ commonInput m a, x < 2*m*2^a-1 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have im := List.mem_range.mp hi
  have cap : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have le := Nat.mul_le_mul_right (2^a) (show 2*i+2 ≤ 2*m by omega)
  rw [Nat.add_mul] at le
  omega

private theorem even_offset (k q : ℕ) (hq : 0 < q) : (k*2^q)%2 = 0 := by
  cases q with
  | zero => omega
  | succ q =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega

/-- A subtree with at most one missing leaf is deep at every occupied odd
site, provided a short subtree begins at an even offset. -/
private theorem odd_depth (y : List ℕ) {p : ℕ} (mem : p ∈ y) (odd : p%2=1)
    (q lo : ℕ) (t : Tree) (ht : t.height ≤ q) (wide : 2^q ≤ t.width+1)
    (short : t.width < 2^q → lo%2=0)
    (low : lo ≤ p) (high : p < lo+t.width) :
    q ≤ t.cost y lo := by
  induction q generalizing t lo with
  | zero => exact Nat.zero_le _
  | succ q ih =>
    cases t with
    | leaf =>
      rw [Tree.width] at wide short high
      by_cases z : q=0
      · subst q
        have even := short (by decide)
        omega
      · have more : 4 ≤ 2^(q+1) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ q+1 by omega)
        omega
    | node l r =>
      rw [Tree.height] at ht
      rw [Tree.width] at short high wide
      rw [Nat.pow_succ] at short wide
      have hl : l.height ≤ q := by omega
      have hr : r.height ≤ q := by omega
      have wl := Nat.le_trans l.width_le_pow_height (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
      have wr := Nat.le_trans r.width_le_pow_height (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
      have top : hit lo (l.width+r.width) y = 1 :=
        ite_eq_left ⟨p,mem,low,high⟩
      rw [Tree.cost, top]
      by_cases left : p < lo+l.width
      · have depth := ih lo l hl (by omega) (fun h => short (by omega)) low left
        omega
      · have parity : r.width < 2^q → (lo+l.width)%2=0 := by
          intro small
          have even := short (by omega)
          have full : l.width = 2^q := by omega
          have pos : 0 < q := by
            have nonempty := r.width_pos
            by_cases e : q = 0
            · subst q
              rw [Nat.pow_zero] at small
              omega
            · omega
          have pw := even_offset 1 q pos
          rw [Nat.one_mul] at pw
          omega
        have depth := ih (lo+l.width) r hr (by omega) parity (by omega) (by omega)
        omega

/-- f counts marked blocks before its argument. There is at most one mark
per block and every pair of adjacent blocks has a mark. -/
private structure Marks (q N : ℕ) (y : List ℕ) (f : ℕ → ℕ) : Prop where
  unit : ∀ k, f (k+1) ≤ f k + 1
  dense : ∀ k, f k < f (k+2)
  atBlock : ∀ k, k<N → f k < f (k+1) → k*2^q+1 ∈ y

variable {q N : ℕ} {y : List ℕ} {f : ℕ → ℕ}

/-- The nominal interval of blocks [k,b) differs from the actual interval by
at most one site. A joining node spans at least two blocks and is hit. -/
private theorem joining_hit (z : Marks q N y f) (size : 4 ≤ 2^q)
    (k b lo w : ℕ) (more : k+2 ≤ b) (fin : b ≤ N)
    (left : lo ≤ k*2^q) (right : b*2^q ≤ lo+w+1) : hit lo w y = 1 := by
  have marked : ∃ i, k ≤ i ∧ i < b ∧ f i < f (i+1) := by
    by_cases step : f k < f (k+1)
    · exact ⟨k, Nat.le_refl _, by omega, step⟩
    · have add := z.dense k
      exact ⟨k+1, by omega, by omega, Nat.lt_of_le_of_lt (Nat.le_of_not_gt step) add⟩
  obtain ⟨i,lb,ub,yes⟩ := marked
  have mem := z.atBlock i (by omega) yes
  have start := Nat.mul_le_mul_right (2^q) lb
  have stop := Nat.mul_le_mul_right (2^q) (Nat.succ_le_of_lt ub)
  rw [Nat.succ_mul] at stop
  exact ite_eq_left ⟨_,mem,by omega,by omega⟩

private theorem within_block (z : Marks q N y f) (hq : 2 ≤ q)
    (t : Tree) (k lo : ℕ) (low : t.height ≤ q)
    (fin : k+(t.above q+1) ≤ N) (left : lo ≤ k*2^q)
    (right : (k+(t.above q+1))*2^q ≤ lo+t.width+1) :
    t.above q + q*f (k+(t.above q+1)) ≤ t.cost y lo + q*f k := by
  have zero := t.above_zero_of_height_le q low
  simp only [zero,Nat.zero_add] at fin right ⊢
  rw [Nat.add_mul,Nat.one_mul] at right
  by_cases step : f k < f (k+1)
  · have mem := z.atBlock k fin step
    have size : 4 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    have even := even_offset k q (by omega)
    have depth := odd_depth y mem (by omega) q lo t low (by omega)
      (fun h => by omega) (by omega) (by omega)
    have rise := Nat.mul_le_mul_left q (z.unit k)
    rw [Nat.mul_succ] at rise
    omega
  · have bound := Nat.mul_le_mul_left q (Nat.le_of_not_gt step)
    omega

/-- Charge one query per joining node and q queries per marked block.
The f terms telescope across a split, including splits with an empty side
of the input. -/
private theorem common_slice (z : Marks q N y f) (hq : 2 ≤ q)
    (t : Tree) (k lo : ℕ) (fin : k+(t.above q+1) ≤ N)
    (left : lo ≤ k*2^q) (right : (k+(t.above q+1))*2^q ≤ lo+t.width+1) :
    t.above q + q*f (k+(t.above q+1)) ≤ t.cost y lo + q*f k := by
  induction t generalizing k lo with
  | leaf => exact within_block z hq .leaf k lo (Nat.zero_le _) fin left right
  | node l r il ir =>
    by_cases small : (Tree.node l r).height ≤ q
    · exact within_block z hq _ k lo small fin left right
    rw [Tree.height] at small
    let A := l.above q + 1
    let B := r.above q + 1
    have count : (Tree.node l r).above q = 1+l.above q+r.above q := by
      rw [Tree.above, ite_eq_left (Nat.lt_of_not_ge small)]
    have blocks : k+((Tree.node l r).above q+1) = k+A+B := by
      unfold A B
      omega
    rw [blocks] at fin right ⊢
    rw [Tree.width] at right
    have two : k+2 ≤ k+A+B := by unfold A B; omega
    have size : 4 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    have live := joining_hit z size k (k+A+B) lo _ two fin left right
    have wl : l.width ≤ A*2^q := l.width_le_capacity q
    have wr : r.width ≤ B*2^q := r.width_le_capacity q
    have startR : lo+l.width ≤ (k+A)*2^q := by
      rw [Nat.add_mul]
      omega
    have endL : (k+A)*2^q ≤ lo+l.width+1 := by
      rw [Nat.add_mul] at right
      omega
    have lc := il k lo (by change k+A ≤ N; omega) left endL
    have rc := ir (k+A) (lo+l.width) fin startR (by
      rw [Nat.add_assoc lo]
      exact right)
    rw [Tree.cost,live]
    change l.above q + q*f (k+A) ≤ l.cost y lo + q*f k at lc
    change r.above q + q*f (k+A+B) ≤ r.cost y (lo+l.width) + q*f (k+A) at rc
    omega


private theorem common_alternating (m a : ℕ) :
    Marks a (2*m) (commonInput m a) (fun k => (k+1)/2) := by
  constructor
  · intro k; omega
  · intro k; omega
  · intro k hi step
    have eq : 2*(k/2)=k := by omega
    apply List.mem_map.mpr
    exact ⟨k/2,List.mem_range.mpr (by omega),by rw [eq]⟩

private theorem common_full (m a : ℕ) :
    Marks (a+1) m (commonInput m a) (fun k => k) := by
  constructor
  · intro k; omega
  · intro k; omega
  · intro k hi _
    apply List.mem_map.mpr
    exact ⟨k,List.mem_range.mpr hi,by rw [Nat.pow_succ]; ring⟩

private theorem slice_root (z : Marks q N y f) (hq : 2 ≤ q) (t : Tree)
    (count : t.above q+1=N) (size : N*2^q ≤ t.width+1) (zero : f 0=0) :
    t.above q + q*f N ≤ t.cost y 0 := by
  have e := common_slice z hq t 0 0 (by omega) (Nat.zero_le _) (by simpa [count] using size)
  simpa only [Nat.zero_add,count,zero,Nat.mul_zero,Nat.add_zero] using e

/-- The same input works for every tree attaining either capacity bound. -/
theorem common_lower (t : Tree) {m a : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a)
    (ht : t.width = 2*m*2^a-1)
    (heq : t.above a + 1 = 2*m ∨ t.above (a+1) + 1 = m) :
    (a+2)*m-1 ≤ t.cost (commonInput m a) 0 := by
  have positive : 0 < 2*m*2^a := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have fit : 2*m*2^a ≤ t.width+1 := by omega
  rcases heq with lo | hi
  · have key := slice_root (common_alternating m a) ha t lo fit rfl
    change t.above a + a*((2*m+1)/2) ≤ t.cost (commonInput m a) 0 at key
    rw [show (2*m+1)/2=m by omega] at key
    rw [Nat.add_mul]
    omega
  · have fit' : m*2^(a+1) ≤ t.width+1 := by
      rw [show m*2^(a+1)=2*m*2^a by rw [Nat.pow_succ]; ring]
      exact fit
    have key := slice_root (common_full m a) (by omega) t hi fit' rfl
    change t.above (a+1)+(a+1)*m ≤ t.cost (commonInput m a) 0 at key
    rw [Nat.add_mul,Nat.one_mul] at key
    rw [Nat.add_mul]
    omega

end PrefixCounts.Fixed
