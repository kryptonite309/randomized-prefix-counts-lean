module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-! Prefix counts on a multiset represented by a list.
The first result is a minimax statement. The second gives a finite law
and compares both strategies on a common input. -/

namespace PQ.Adaptive

inductive Policy where
  | stop
  | ask (p : Nat) (next : Nat → Policy)

def cost : Policy → (Nat → Nat) → Nat
  | .stop, _ => 0
  | .ask p k, z => 1 + cost (k (z p)) z

def counts (y : List Nat) (p : Nat) : Nat := (y.filter (· < p)).length

/-- Internal questions are genuine cuts, even on unreachable branches. -/
def Internal (n : Nat) : Policy → Prop
  | .stop => True
  | .ask p k => 0 < p ∧ p < n ∧ ∀ b, Internal n (k b)

/-- The full public query transcript. -/
def transcript : Policy → (Nat → Nat) → List (Nat × Nat)
  | .stop, _ => []
  | .ask p k, f => (p, f p) :: transcript (k (f p)) f

/-- Largest observed count at a cut at or to the left of p. -/
def estimate : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | v::vs, p => max (if v.1 ≤ p then v.2 else 0) (estimate vs p)

def decode (n m : Nat) (vs : List (Nat × Nat)) (p : Nat) : Nat :=
  if n ≤ p then m else estimate vs p

end PQ.Adaptive

namespace PQ.Depth

open PQ.Adaptive

/-- An algorithm cannot return different multisets after the same transcript. -/
def Identifies (n m : Nat) (P : Policy) : Prop :=
  ∀ y w : List Nat, y.length = m → (∀ x ∈ y, x < n) →
    w.length = m → (∀ x ∈ w, x < n) →
    transcript P (counts y) = transcript P (counts w) → counts y = counts w

/-- Attainable worst-case depth with interior queries. On every legal input,
the cut at zero returns zero and cuts at or beyond n return m. The lower bound
in PQ.Depth.lower also holds without the interior-cut restriction. -/
def Feasible (n m d : Nat) : Prop :=
  ∃ P : Policy, Internal n P ∧ Identifies n m P ∧
    ∀ y : List Nat, y.length = m → (∀ x ∈ y, x < n) → cost P (counts y) ≤ d

end PQ.Depth

namespace PrefixCounts.Fixed

inductive Tree where
  | leaf
  | node (left right : Tree)

def Tree.width : Tree → ℕ
  | .leaf => 1
  | .node l r => l.width + r.width

/-- An interval in the ordered set of sites is half open. -/
def hit (lo width : ℕ) (y : List ℕ) : ℕ :=
  if ∃ p ∈ y, lo ≤ p ∧ p < lo + width then 1 else 0

def Tree.cost (y : List ℕ) (lo : ℕ) : Tree → ℕ
  | .leaf => 0
  | .node l r =>
      hit lo (l.width + r.width) y + l.cost y lo + r.cost y (lo + l.width)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The target lower bound in any linearly ordered field, in particular ℝ. -/
def benchmark (K : Type*) [Field K] (m a : ℕ) : K :=
  ((a : K) + 2) * m - 1 - ((m : K) - 1) / ((m : K) * 2 ^ a - 1)

end PrefixCounts.Fixed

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

/-- The minimax equalities and the guaranteed gap for all a,m at least two. -/
theorem bridge (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    let n := 2*m*2^a-1
    let F := (a+2)*m-1
    (∀ d, PQ.Depth.Feasible n m d ↔ F ≤ d) ∧
    sInf (Capped n m F) = (F:ℝ) ∧
    sInf (Unrestricted n m) = (F:ℝ) - ((m:ℝ)-1)/((m:ℝ)*2^a-1) ∧
    4*(m:ℝ)/55 ≤ sInf (Unrestricted n m) - sInf (Adaptive n m F) := by
  sorry

end PrefixCounts.Values
end

namespace PrefixCounts

open Finset PQ.Adaptive

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Expected number of questions under a uniform random label. -/
def adaptiveMean (K : Type*) [Field K] (L : ℕ) (ps : ℕ → Policy) (y : List ℕ) : K :=
  (∑ i ∈ range L, (cost (ps i) (counts y) : K)) / (L : K)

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
  sorry

end PrefixCounts
