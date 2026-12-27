module
public import Solution.PQ.Main
public import Solution.PQ.Depth
public import Solution.PQ.Matching
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! Real worst-input values. The legal input is chosen independently of the
label. Correct identification means that no two inputs with different
multiplicities can produce the same transcript under a deterministic policy. -/

noncomputable section
namespace PrefixCounts.Values
open Finset PQ.Adaptive Fixed

def Legal (n m : ℕ) (y : List ℕ) : Prop := y.length = m ∧ ∀ x ∈ y, x < n

/-- The set of attainable worst-case upper bounds for finite, real-weight
mixtures. A single law must work for all legal inputs. -/
def Bounds {α : Type} (n m : ℕ) (ok : α → Prop) (q : α → List ℕ → ℕ) : Set ℝ :=
  {c | ∃ (ι : Type) (S : Finset ι) (t : ι → α) (p : ι → ℝ),
    (∀ i ∈ S, ok (t i)) ∧ (∀ i ∈ S, 0 ≤ p i) ∧ (∑ i ∈ S, p i) = 1 ∧
      ∀ y : List ℕ, Legal n m y → ∑ i ∈ S, p i * (q (t i) y : ℝ) ≤ c}

def Unrestricted (n m : ℕ) :=
  Bounds n m (fun t : Tree => t.width = n) (fun t y => t.cost y 0)

def Capped (n m d : ℕ) :=
  Bounds n m (fun t : Tree => t.width = n ∧
    ∀ y, Legal n m y → t.cost y 0 ≤ d) (fun t y => t.cost y 0)

def Adaptive (n m d : ℕ) :=
  Bounds n m (fun p : Policy => Internal n p ∧ PQ.Depth.Identifies n m p ∧
    ∀ y, Legal n m y → cost p (counts y) ≤ d) (fun p y => cost p (counts y))

theorem uniform {α : Type} {n m L : ℕ} {c : ℝ} {ok : α → Prop}
    {q : α → List ℕ → ℕ} (hL : 0 < L) (f : ℕ → α)
    (legal : ∀ i < L, ok (f i))
    (bound : ∀ y, Legal n m y → (∑ i ∈ range L, (q (f i) y : ℝ))/(L:ℝ) ≤ c) :
    c ∈ Bounds n m ok q := by
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr hL
  refine ⟨ℕ,range L,f,fun _ => (L:ℝ)⁻¹,fun i hi => legal i (mem_range.mp hi),
    fun _ _ => (inv_pos.mpr hl).le,?_,?_⟩
  · simp [sum_const, nsmul_eq_mul,mul_inv_cancel₀ hl.ne']
  · intro y hy
    rw [← Finset.mul_sum,mul_comm,← div_eq_mul_inv]
    exact bound y hy

theorem nonnegative {α : Type} {n m : ℕ} (hn : 0 < n) (ok : α → Prop)
    (q : α → List ℕ → ℕ) : BddBelow (Bounds n m ok q) := by
  refine ⟨0,?_⟩
  rintro c ⟨ι,S,t,p,_,hp,_,h⟩
  have valid : Legal n m (List.replicate m 0) := by
    simp only [Legal, List.length_replicate,true_and]
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact hn
  exact le_trans (sum_nonneg (fun i hi =>
    mul_nonneg (hp i hi) (Nat.cast_nonneg _))) (h _ valid)

theorem unrestricted_value (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    IsLeast (Unrestricted (2*m*2^a-1) m) (benchmark ℝ m a) := by
  constructor
  · obtain ⟨T,ht,hw⟩ := matching_upper ℝ a m ha hm
    have h : 0 < m*2^a-1 := by
      have h₂ : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
      have := Nat.mul_le_mul hm h₂
      omega
    exact uniform h T ht (fun y hy => hw y hy.1 hy.2)
  · rintro b ⟨ι,S,T,p,ht,hp,hs,cap⟩
    obtain ⟨y,hy,hx,lo⟩ := mixture_lower hm ha S T p ht hp hs
    exact lo.trans (cap y ⟨hy,hx⟩)

theorem adaptive_bound (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    benchmark ℝ m a - 4*(m:ℝ)/55 ∈ Adaptive (2*m*2^a-1) m ((a+2)*m-1) := by
  obtain ⟨L,hL,_,_,_,ps,interior,good,_⟩ := finite_separation.{0,0} ℝ a m ha hm
  apply uniform hL ps
  · intro i hi
    refine ⟨interior i hi,?_,fun y hy => ((good y hy.1 hy.2).1 i hi).2⟩
    intro y w hy hx hw hz he
    have ey := ((good y hy hx).1 i hi).1
    have ew := ((good w hw hz).1 i hi).1
    rw [he] at ey
    exact ey.symm.trans ew
  · intro y hy
    exact le_sub_iff_add_le.mpr (good y hy.1 hy.2).2

/-- Minimax separation at a budget that is itself exactly optimal. -/
theorem separation (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    (∀ d, PQ.Depth.Feasible (2*m*2^a-1) m d ↔ (a+2)*m-1 ≤ d) ∧
    sInf (Unrestricted (2*m*2^a-1) m) = benchmark ℝ m a ∧
    4*(m:ℝ)/55 ≤ sInf (Unrestricted (2*m*2^a-1) m) -
      sInf (Adaptive (2*m*2^a-1) m ((a+2)*m-1)) := by
  have val := (unrestricted_value a m ha hm).csInf_eq
  refine ⟨fun d => PQ.Depth.optimal_depth a m d ha hm,val,?_⟩
  have hn : 0 < 2*m*2^a-1 := by
    have h₂ : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have := Nat.mul_le_mul (show 4 ≤ 2*m by omega) h₂
    omega
  have ad : sInf (Adaptive (2*m*2^a-1) m ((a+2)*m-1)) ≤
      benchmark ℝ m a - 4*(m:ℝ)/55 :=
    csInf_le (nonnegative hn _ _) (adaptive_bound a m ha hm)
  rw [val]
  linarith only [ad]

end PrefixCounts.Values
end
