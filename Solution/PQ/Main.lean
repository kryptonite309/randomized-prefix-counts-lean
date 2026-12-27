module
public import Solution.PQ.Adaptive.Main
public import Solution.PQ.Fixed.Fixed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! A uniform adaptive strategy and a common-input comparison with every
finite mixture of fixed ordered splitting trees. The ordered field K may
in particular be the real numbers. -/

namespace PrefixCounts

open Finset PQ.Adaptive

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Expected number of questions under a uniform random label. -/
def adaptiveMean (K : Type*) [Field K] (L : ℕ) (ps : ℕ → Policy) (y : List ℕ) : K :=
  (∑ i ∈ range L, (cost (ps i) (counts y) : K)) / (L : K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_cost (L : ℕ) (ps : ℕ → Policy) (y : List ℕ) :
    (∑ i ∈ range L, (cost (ps i) (counts y) : K)) = (total L ps (counts y) : K) := by
  induction L with
  | zero => simp [total]
  | succ L ih => rw [sum_range_succ, ih, total, Nat.cast_add]

private theorem denominator_pos {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) :
    0 < (m : K) * 2^a - 1 := by
  have h : 1 < m * 2^a := by have := positive_denominator ha hm; omega
  exact sub_pos.mpr (by exact_mod_cast h)

private theorem compare {a m L : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m)
    (hL : 0 < L) (ps : ℕ → Policy) (y : List ℕ)
    (h : 55*(m*2^a-1)*total L ps (counts y) + 55*L*(m-1) + 4*m*L*(m*2^a-1) ≤
         55*(m*2^a-1)*(L*((a+2)*m-1))) :
    adaptiveMean K L ps y + 4*(m : K)/55 ≤ Fixed.benchmark K m a := by
  have c :
      55*((m*2^a-1 : ℕ) : K)*(total L ps (counts y) : K) + 55*(L:K)*((m-1 : ℕ) : K) +
        4*(m : K)*L*((m*2^a-1 : ℕ) : K) ≤
      55*((m*2^a-1 : ℕ) : K)*((L:K)*(((a+2)*m-1 : ℕ) : K)) := by
    exact_mod_cast h
  have hp : 1 ≤ m*2^a := by have := positive_denominator ha hm; omega
  have hf : 1 ≤ (a+2)*m := Nat.mul_pos (by omega) (by omega)
  rw [Nat.cast_sub hp, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub hf] at c
  push_cast at c
  have pl : 0 < (L : K) := Nat.cast_pos.mpr hL
  have ph := denominator_pos (K := K) ha hm
  unfold adaptiveMean Fixed.benchmark
  rw [sum_cost]
  field_simp
  linarith only [c]

/-- Uniform in all finite tree laws. The adaptive policies are chosen before
the input and the competing law. For every competing law, the final witness
is one legal input on which both query means are evaluated. -/
theorem finite_separation.{u,v} (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    ∃ L : ℕ, 0 < L ∧ L ≤ 6 ∧ 0 < (L : K) ∧ 0 < (m : K)*2^a-1 ∧
    ∃ ps : ℕ → Policy,
      (∀ i, i < L → Internal (2*m*2^a-1) (ps i)) ∧
      (∀ y : List ℕ, y.length = m → (∀ x ∈ y, x < 2*m*2^a-1) →
        (∀ i, i < L →
          decode (2*m*2^a-1) m (transcript (ps i) (counts y)) = counts y ∧
          cost (ps i) (counts y) ≤ (a+2)*m-1) ∧
        adaptiveMean K L ps y + 4*(m : K)/55 ≤ Fixed.benchmark K m a) ∧
      ∀ {ι : Type v} (S : Finset ι) (T : ι → Fixed.Tree) (p : ι → K),
        (∀ i ∈ S, (T i).width = 2*m*2^a-1) →
        (∀ i ∈ S, 0 ≤ p i) → (∑ i ∈ S, p i) = 1 →
        ∃ y : List ℕ, y.length = m ∧ (∀ x ∈ y, x < 2*m*2^a-1) ∧
          adaptiveMean K L ps y + 4*(m : K)/55 ≤
            ∑ i ∈ S, p i * ((T i).cost y 0 : K) := by
  obtain ⟨L,hL,hL',ps,hp,hw⟩ := adaptive a m ha hm
  refine ⟨L,hL,hL',Nat.cast_pos.mpr hL,denominator_pos ha hm,ps,hp,?_,?_⟩
  · intro y hy hx
    obtain ⟨hdec, hc⟩ := hw y hy hx
    exact ⟨hdec, compare ha hm hL ps y hc⟩
  · intro ι S T p ht hn hs
    obtain ⟨y,hy,hx,hl⟩ := Fixed.mixture_lower hm ha S T p ht hn hs
    have hu := compare (K := K) ha hm hL ps y (hw y hy hx).2
    exact ⟨y,hy,hx,le_trans hu hl⟩


end PrefixCounts
