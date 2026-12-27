module
public import Solution.PQ.Adaptive.Combine
public import Solution.PQ.Adaptive.Realize

@[expose] public section

namespace PQ.Adaptive

variable {a m L A : Nat} {z : Nat → Nat} {ps : Nat → Policy}

theorem charged (he : Enough a m L A)
    (hf : total L ps z + A ≤ L*capDepth a m) :
    55*(m*2^a-1)*total L ps z + 55*L*(m-1) + 4*m*L*(m*2^a-1) ≤
      55*(m*2^a-1)*(L*capDepth a m) := by
  have scale := Nat.mul_le_mul_left (55*(m*2^a-1)) hf
  rw [Nat.mul_add] at scale
  unfold Enough at he
  omega

/-- The policy index is drawn once, uniformly, before any reply. All
bounds and recovery statements refer to the same family of policies. -/
def Guarantee (a m : Nat) : Prop :=
  ∃ L : Nat, 0 < L ∧ L ≤ 6 ∧ ∃ ps : Nat → Policy,
    (∀ i, i < L → Internal (sites a m) (ps i)) ∧
    ∀ z, Valid (sites a m) m z →
       (∀ i, i < L → decode (sites a m) m (transcript (ps i) z) = z ∧
                     cost (ps i) z ≤ capDepth a m) ∧
       55*(m*2^a-1)*total L ps z + 55*L*(m-1) + 4*m*L*(m*2^a-1) ≤
         55*(m*2^a-1)*(L*capDepth a m)

theorem realize (h : Meets a m) : Guarantee a m := by
  obtain ⟨K,B,hK,hK',he,qs,hw⟩ := h
  have good := hw.trimmed
  refine ⟨K,hK,hK',_,fun i _ => trim_internal _ m (qs i),?_⟩
  intro f hf
  exact ⟨fun i hi => ⟨recover (good.solves i hi) hf, good.cap i hi f hf⟩,
    charged he (good.save f hf)⟩

/-- A version directly on lists. Repetitions are allowed, in any order. -/
theorem on_lists (h : Guarantee a m) :
    ∃ L : Nat, 0 < L ∧ L ≤ 6 ∧ ∃ ps : Nat → Policy,
      (∀ i, i < L → Internal (2*m*2^a-1) (ps i)) ∧
      ∀ y : List Nat, y.length = m → (∀ x ∈ y, x < 2*m*2^a-1) →
        (∀ i, i < L →
          decode (2*m*2^a-1) m (transcript (ps i) (counts y)) = counts y ∧
          cost (ps i) (counts y) ≤ (a+2)*m-1) ∧
        55*(m*2^a-1)*total L ps (counts y) + 55*L*(m-1) + 4*m*L*(m*2^a-1) ≤
          55*(m*2^a-1)*(L*((a+2)*m-1)) := by
  obtain ⟨K,hK,hK',qs,hq,hw⟩ := h
  exact ⟨K,hK,hK',qs,hq,fun y hy hn => hw (counts y) (valid_counts y hy hn)⟩

theorem positive_denominator (ha : 2 ≤ a) (hm : 2 ≤ m) : 0 < m*2^a-1 := by
  have := Nat.mul_le_mul_left m (pow4 ha)
  omega

end PQ.Adaptive
