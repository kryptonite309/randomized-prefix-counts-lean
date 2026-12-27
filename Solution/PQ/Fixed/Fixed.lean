module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unrestricted mixtures of fixed ordered splitting trees

An ordered tree has one site at each leaf, in left-to-right order.
Its query count is the sum over internal nodes of the indicator that
the node interval contains a unit. Inputs are lists of site indices.
All bounds through 'tree_total' are inequalities of natural numbers.
-/

namespace PrefixCounts.Fixed

open Finset

inductive Tree where
  | leaf
  | node (left right : Tree)

def Tree.width : Tree → ℕ
  | .leaf => 1
  | .node l r => l.width + r.width

theorem Tree.width_pos (t : Tree) : 0 < t.width := by
  induction t with
  | leaf => simp [width]
  | node l r hl hr => rw [width]; omega

/-- An interval in the ordered set of sites is half open. -/
def hit (lo width : ℕ) (y : List ℕ) : ℕ :=
  if ∃ p ∈ y, lo ≤ p ∧ p < lo + width then 1 else 0

def Tree.cost (y : List ℕ) (lo : ℕ) : Tree → ℕ
  | .leaf => 0
  | .node l r =>
      hit lo (l.width + r.width) y + l.cost y lo + r.cost y (lo + l.width)

/-- The m columns of a row of the hard input family. -/
def sample (m h u : ℕ) : List ℕ :=
  (List.range m).map fun i => 2 * ((i * h + u) / m) + 1

theorem sample_length (m h u : ℕ) : (sample m h u).length = m := by
  simp [sample]

theorem sample_valid {m h u : ℕ} (hm : 0 < m) (hu : u < h) :
    ∀ p ∈ sample m h u, p < 2 * h + 1 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi' := Nat.mul_le_mul_right h (Nat.succ_le_of_lt (List.mem_range.mp hi))
  rw [Nat.succ_mul, Nat.mul_comm m h] at hi'
  have hlt : (i * h + u) / m < h := (Nat.div_lt_iff_lt_mul hm).2 (by omega)
  omega

/-- Number of odd sites in the indicated interval. -/
def odds (lo w : ℕ) : ℕ := (lo + w) / 2 - lo / 2

private theorem odds_add (lo x y : ℕ) :
    odds lo (x + y) = odds lo x + odds (lo + x) y := by
  unfold odds
  omega

private theorem mod_injective {b h i j : ℕ} (hi : i < h) (hj : j < h)
    (he : (b + i) % h = (b + j) % h) : i = j := by
  have hi' := Nat.div_add_mod (b + i) h
  have hj' := Nat.div_add_mod (b + j) h
  rw [he] at hi'
  rcases lt_trichotomy ((b + i) / h) ((b + j) / h) with hq | hq | hq
  · have hl := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at hl
    omega
  · rw [hq] at hi'
    omega
  · have hl := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at hl
    omega

private theorem hit_residue {m h lo w x : ℕ} (hm : 0 < m) (hh : 0 < h)
    (hw : lo + w ≤ 2 * h + 1)
    (hx : lo / 2 * m ≤ x) (hx' : x < (lo + w) / 2 * m) :
    hit lo w (sample m h (x % h)) = 1 := by
  have hix : x / h < m := by
    apply (Nat.div_lt_iff_lt_mul hh).2
    rw [Nat.mul_comm m h]
    exact lt_of_lt_of_le hx' (Nat.mul_le_mul_right m (by omega))
  have hleft := (Nat.le_div_iff_mul_le hm).2 hx
  have hright := (Nat.div_lt_iff_lt_mul hm).2 hx'
  apply ite_eq_left
  refine ⟨2 * (x / m) + 1, ?_, by omega, by omega⟩
  apply List.mem_map.mpr
  refine ⟨x / h, List.mem_range.mpr hix, ?_⟩
  rw [Nat.mul_comm (x / h) h, Nat.div_add_mod]

/-- Inject the first min(h,m z) successive integers into the residues.
Their quotients by h identify the witnessing columns of the input lists. -/
theorem interval_total {m h lo w : ℕ} (hm : 0 < m) (hh : 0 < h)
    (hw : lo + w ≤ 2 * h + 1) :
    min h (m * odds lo w) ≤ ∑ u ∈ range h, hit lo w (sample m h u) := by
  let n := min h (m * odds lo w)
  let b := lo / 2 * m
  let f := fun i : ℕ => (b + i) % h
  have hnh : n ≤ h := min_le_left _ _
  have he : b + m * odds lo w = (lo + w) / 2 * m := by
    unfold b
    rw [Nat.mul_comm m, ← Nat.add_mul]
    have hz : lo / 2 + odds lo w = (lo + w) / 2 := by unfold odds; omega
    rw [hz]
  have hsub : (range n).image f ⊆ range h := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (Nat.mod_lt _ hh)
  have hinj : Set.InjOn f ↑(range n) := by
    intro i hi j hj hij
    exact mod_injective (lt_of_lt_of_le (mem_range.mp hi) hnh)
      (lt_of_lt_of_le (mem_range.mp hj) hnh) hij
  calc
    n = ∑ _i ∈ range n, (1 : ℕ) := by simp
    _ = ∑ i ∈ range n, hit lo w (sample m h (f i)) := by
      apply sum_congr rfl
      intro i hi
      have hi' : i < m * odds lo w :=
        lt_of_lt_of_le (mem_range.mp hi) (min_le_right _ _)
      symm
      apply hit_residue hm hh hw (Nat.le_add_right _ _)
      rw [← he]
      exact Nat.add_lt_add_left hi' _
    _ = ∑ u ∈ (range n).image f, hit lo w (sample m h u) :=
        (sum_image (f := fun u => hit lo w (sample m h u)) hinj).symm
    _ ≤ ∑ u ∈ range h, hit lo w (sample m h u) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Sum of the costs over all h rows, without division or rounding. -/
def Tree.total (m h lo : ℕ) (t : Tree) : ℕ :=
  ∑ u ∈ range h, t.cost (sample m h u) lo

private theorem total_node (m h lo : ℕ) (l r : Tree) :
    (Tree.node l r).total m h lo =
      (∑ u ∈ range h, hit lo (l.width + r.width) (sample m h u)) +
        l.total m h lo + r.total m h (lo + l.width) := by
  simp only [Tree.total, Tree.cost, sum_add_distrib]

/-- Below the saturation threshold, charge each level its number of
odd leaves. The case k = 0 pays for one query per internal vertex. -/
private theorem small_tree {m h : ℕ} (hm : 0 < m) (hh : 0 < h)
    (t : Tree) (lo : ℕ) (hw : lo + t.width ≤ 2 * h + 1)
    (hs : m * odds lo t.width ≤ h) :
    ∀ k : ℕ, m * (t.width + k * odds lo t.width) ≤ t.total m h lo + m * 2 ^ k := by
  induction t generalizing lo with
  | leaf =>
    intro k
    have hl : odds lo 1 ≤ 1 := by unfold odds; omega
    have hk := Nat.mul_le_mul_left k hl
    have ht : k < 2 ^ k := Nat.lt_two_pow_self
    simp only [Tree.width, Tree.total, Tree.cost, sum_const_zero, zero_add]
    exact Nat.mul_le_mul_left m (by omega)
  | node l r il ir =>
    rw [Tree.width] at hw hs ⊢
    have hb := interval_total hm hh hw
    rw [min_eq_right hs, odds_add] at hb
    rw [odds_add, Nat.mul_add] at hs
    have a := il lo (by omega) (by omega)
    have b := ir (lo + l.width) (by omega) (by omega)
    intro k
    rw [odds_add, total_node]
    cases k with
    | zero =>
      have hl := l.width_pos
      have hr := r.width_pos
      have hz : 1 ≤ odds lo l.width + odds (lo + l.width) r.width := by
        rw [← odds_add]
        unfold odds
        omega
      have h1 := le_trans (Nat.mul_le_mul_left m hz) hb
      apply Nat.le_of_add_le_add_right (b := m)
      convert Nat.add_le_add (Nat.add_le_add (a 0) (b 0)) h1 using 1 <;> ring
    | succ k =>
      rw [pow_succ]
      convert Nat.add_le_add (Nat.add_le_add (a k) (b k)) hb using 1 <;> ring

/-- A single cut parameter r works for every depth k. At a saturated
vertex the two certificates merge with the extra cost h of that vertex. -/
private theorem certificate {m h : ℕ} (hm : 0 < m) (hh : 0 < h)
    (hmh : m ≤ h) (t : Tree) (lo : ℕ) (hw : lo + t.width ≤ 2 * h + 1) :
    ∃ r : ℕ, ∀ k : ℕ,
      m * (t.width + k * odds lo t.width) + h * r ≤
        t.total m h lo + h + m * 2 ^ k * r := by
  have small : ∀ (t : Tree) (lo : ℕ), lo + t.width ≤ 2 * h + 1 →
      m * odds lo t.width ≤ h → ∃ r : ℕ, ∀ k : ℕ,
      m * (t.width + k * odds lo t.width) + h * r ≤
        t.total m h lo + h + m * 2 ^ k * r := by
    intro t lo hw hs
    refine ⟨1, fun k => ?_⟩
    convert Nat.add_le_add_left (small_tree hm hh t lo hw hs k) h using 1 <;> ring
  induction t generalizing lo with
  | leaf =>
    apply small _ _ hw
    rw [Tree.width]
    have hl : odds lo 1 ≤ 1 := by unfold odds; omega
    exact le_trans (Nat.mul_le_mul_left m hl) (by omega)
  | node l r il ir =>
    by_cases hs : m * odds lo (Tree.node l r).width ≤ h
    · exact small _ _ hw hs
    rw [Tree.width] at hw hs ⊢
    have hb := interval_total hm hh hw
    rw [min_eq_left (le_of_not_ge hs)] at hb
    obtain ⟨u, hu⟩ := il lo (by omega)
    obtain ⟨v, hv⟩ := ir (lo + l.width) (by omega)
    refine ⟨u + v, fun k => ?_⟩
    rw [odds_add, total_node]
    apply Nat.le_of_add_le_add_right (b := h)
    convert Nat.add_le_add (Nat.add_le_add (hu k) (hv k)) hb using 1 <;> ring

private theorem gap_bound {m h r : ℕ} (hh : 0 < h) (hr : 2 * m ≤ r) :
    h * (2 * m) + r ≤ h * r + 2 * m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ h from hh)
  linarith only [Nat.zero_le (t * j)]

/-- The total over all h samples is at least h F - (m - 1).
We keep the two subtractions on opposite sides to work in ℕ. -/
theorem tree_total {m a h : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a)
    (he : h + 1 = m * 2 ^ a) (t : Tree) (hw : t.width = 2 * h + 1) :
    h * ((a + 2) * m) + 1 ≤ t.total m h 0 + h + m := by
  have hs : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (show 0 < (2 : ℕ) from Nat.zero_lt_succ 1) ha
  have hl := Nat.mul_le_mul_left m hs
  have hmh : m ≤ h := by omega
  have hh : 0 < h := by omega
  obtain ⟨r, hr⟩ := certificate (by omega) hh hmh t 0 (by omega)
  have ho : odds 0 (2 * h + 1) = h := by unfold odds; omega
  by_cases hsmall : r < 2 * m
  · have hb := hr a
    rw [hw, ho, ← he] at hb
    linarith only [hb, hsmall]
  · have hg := gap_bound hh (le_of_not_gt hsmall)
    cases a with
    | zero => omega
    | succ b =>
      have hb := hr b
      rw [hw, ho] at hb
      rw [pow_succ] at he
      have he' := congrArg (fun x : ℕ => x * r) he
      linarith only [hb, he', hg, hm]

section Mixtures

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The target lower bound in any linearly ordered field, in particular ℝ. -/
def benchmark (K : Type*) [Field K] (m a : ℕ) : K :=
  ((a : K) + 2) * m - 1 - ((m : K) - 1) / ((m : K) * 2 ^ a - 1)

private theorem per_tree {m a h : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a)
    (hh : 0 < h) (he : h + 1 = m * 2 ^ a)
    (t : Tree) (hw : t.width = 2 * h + 1) :
    (h : K) * benchmark K m a ≤
      ∑ u ∈ range h, (t.cost (sample m h u) 0 : K) := by
  have hb : (h : K) * (((a : K) + 2) * m) + 1 ≤
      (t.total m h 0 : K) + h + m := by
    exact_mod_cast tree_total hm ha he t hw
  have hc : (h : K) + 1 = (m : K) * 2 ^ a := by exact_mod_cast he
  have he' : (m : K) * 2 ^ a - 1 = h := by rw [← hc, add_sub_cancel_right]
  have hp : 0 < (h : K) := Nat.cast_pos.mpr hh
  rw [← Nat.cast_sum]
  change (h : K) * benchmark K m a ≤ (t.total m h 0 : K)
  unfold benchmark
  rw [he', mul_sub, mul_div_cancel₀ _ hp.ne']
  linarith only [hb]

/-- The only properties of an expectation used here are preservation
of constants, additivity and monotonicity on trees of the specified width.
The same input family therefore applies irrespective of the tree law. -/
theorem expectation_lower {m a : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a)
    (E : (Tree → K) → K)
    (hconst : ∀ c, E (fun _ => c) = c)
    (hadd : ∀ f g, E (fun t => f t + g t) = E f + E g)
    (hmono : ∀ f g, (∀ t : Tree, t.width = 2 * m * 2 ^ a - 1 → f t ≤ g t) →
      E f ≤ E g) :
    ∃ y : List ℕ, y.length = m ∧ (∀ p ∈ y, p < 2 * m * 2 ^ a - 1) ∧
      benchmark K m a ≤ E (fun t => (t.cost y 0 : K)) := by
  let h := m * 2 ^ a - 1
  have hbig : 2 ≤ m * 2 ^ a := by
    have hp := Nat.mul_le_mul_left m (Nat.one_le_pow a 2 (by omega))
    omega
  have hh : 0 < h := by unfold h; omega
  have he : h + 1 = m * 2 ^ a := by unfold h; omega
  have hw : 2 * m * 2 ^ a - 1 = 2 * h + 1 := by rw [Nat.mul_assoc]; omega
  let A := fun (u : ℕ) (t : Tree) => (t.cost (sample m h u) 0 : K)
  have hsum (j : ℕ) : E (fun t => ∑ u ∈ range j, A u t) =
      ∑ u ∈ range j, E (A u) := by
    induction j with
    | zero => simp [hconst]
    | succ j ih =>
      simp only [sum_range_succ]
      rw [hadd, ih]
  have avg := hmono (fun _ => (h : K) * benchmark K m a)
      (fun t => ∑ u ∈ range h, A u t) (by
    intro t ht
    rw [hw] at ht
    exact per_tree hm ha hh he t ht)
  rw [hconst, hsum] at avg
  by_contra hbad
  have hlt : ∀ u ∈ range h, E (A u) < benchmark K m a := by
    intro u hu
    apply lt_of_not_ge
    intro hge
    apply hbad
    refine ⟨sample m h u, sample_length _ _ _, ?_, hge⟩
    rw [hw]
    exact sample_valid (by omega) (mem_range.mp hu)
  have hlt' : (∑ u ∈ range h, E (A u)) < ∑ _u ∈ range h, benchmark K m a :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hh⟩ hlt
  rw [sum_const, card_range, nsmul_eq_mul] at hlt'
  exact (not_le_of_gt hlt') avg

/-- Explicit finite mixtures, with arbitrary real or other ordered-field
weights. The trees need no worst-case depth restriction. -/
theorem mixture_lower {m a : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a)
    {ι : Type*} (S : Finset ι) (T : ι → Tree) (p : ι → K)
    (ht : ∀ i ∈ S, (T i).width = 2 * m * 2 ^ a - 1)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hs : ∑ i ∈ S, p i = 1) :
    ∃ y : List ℕ, y.length = m ∧ (∀ q ∈ y, q < 2 * m * 2 ^ a - 1) ∧
      ((a : K) + 2) * m - 1 - ((m : K) - 1) / ((m : K) * 2 ^ a - 1) ≤
        ∑ i ∈ S, p i * ((T i).cost y 0 : K) := by
  refine expectation_lower hm ha (fun f => ∑ i ∈ S, p i * f (T i)) ?_ ?_ ?_
  · intro c
    rw [← sum_mul, hs, one_mul]
  · intro f g
    simp only [mul_add, sum_add_distrib]
  · intro f g h
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h (T i) (ht i hi)) (hp i hi))

end Mixtures

end PrefixCounts.Fixed
