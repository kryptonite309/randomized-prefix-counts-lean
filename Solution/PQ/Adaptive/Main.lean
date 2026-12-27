module
public import Solution.PQ.Adaptive.Guarantee
public import Solution.PQ.Adaptive.Four

@[expose] public section

/-! The adaptive part of the finite separation theorem. The list of
positions need not be sorted. Its prefix-count function determines the
multiset, including every multiplicity. Costs are ordinary natural numbers.
The expectation bound is stated after clearing positive denominators. -/

namespace PQ.Adaptive

theorem adaptive_profiles (a m : Nat) (ha : 2 ≤ a) (hm : 2 ≤ m) : Guarantee a m :=
  realize (combine ha hm (four a ha))

theorem adaptive (a m : Nat) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    ∃ L : Nat, 0 < L ∧ L ≤ 6 ∧ ∃ ps : Nat → Policy,
      (∀ i, i < L → Internal (2*m*2^a-1) (ps i)) ∧
      ∀ y : List Nat, y.length = m → (∀ x ∈ y, x < 2*m*2^a-1) →
        (∀ i, i < L →
          decode (2*m*2^a-1) m (transcript (ps i) (counts y)) = counts y ∧
          cost (ps i) (counts y) ≤ (a+2)*m-1) ∧
        55*(m*2^a-1)*total L ps (counts y) + 55*L*(m-1) + 4*m*L*(m*2^a-1) ≤
          55*(m*2^a-1)*(L*((a+2)*m-1)) :=
  on_lists (adaptive_profiles a m ha hm)


end PQ.Adaptive
