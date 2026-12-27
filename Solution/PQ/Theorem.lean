module
public import Solution.PQ.Values
public import Solution.PQ.Profile
public import Solution.PQ.Common

@[expose] public section

/-! The three values in the main theorem for randomized prefix counts.
The separate theorem PrefixCounts.finite_separation exhibits the policy
family and gives the common-input comparison. -/

noncomputable section
namespace PrefixCounts.Values
open Finset Fixed

theorem capped_value (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    IsLeast (Capped (2*m*2^a-1) m ((a+2)*m-1)) (((a+2)*m-1 : ℕ) : ℝ) := by
  constructor
  · obtain ⟨t,ht,cap⟩ := cap_upper a m ha hm
    apply uniform (show 0 < 1 by decide) (fun _ => t)
    · exact fun _ _ => ⟨ht,fun y hy => cap y hy.1 hy.2⟩
    · intro y hy
      simpa using (Nat.cast_le (α:=ℝ)).mpr (cap y hy.1 hy.2)
  · rintro B ⟨ι,S,T,p,valid,prob,sum,limit⟩
    let z := commonInput m a
    have legal : Legal (2*m*2^a-1) m z := ⟨common_length m a,common_valid ha⟩
    have hi : ∀ i ∈ S, (a+2)*m-1 ≤ (T i).cost z 0 := by
      intro i h
      obtain ⟨ht,hcap⟩ := valid i h
      apply common_lower _ hm ha ht
      apply cap_profile _ m a hm ha ht
      intro y hy hx
      exact hcap y ⟨hy,by simpa only [ht] using hx⟩
    refine le_trans ?_ (limit z legal)
    calc
      (((a+2)*m-1 : ℕ) : ℝ) = (∑ i ∈ S, p i) * (((a+2)*m-1 : ℕ) : ℝ) := by
        rw [sum,one_mul]
      _ ≤ ∑ i ∈ S, p i * ((T i).cost z 0 : ℝ) := by
        rw [sum_mul]
        exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (hi i h)) (prob i h)

/-- The minimax equalities and the guaranteed gap for all a,m at least two. -/
theorem bridge (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    let n := 2*m*2^a-1
    let F := (a+2)*m-1
    (∀ d, PQ.Depth.Feasible n m d ↔ F ≤ d) ∧
    sInf (Capped n m F) = (F:ℝ) ∧
    sInf (Unrestricted n m) = (F:ℝ) - ((m:ℝ)-1)/((m:ℝ)*2^a-1) ∧
    4*(m:ℝ)/55 ≤ sInf (Unrestricted n m) - sInf (Adaptive n m F) := by
  obtain ⟨depth,fixed,sep⟩ := separation a m ha hm
  refine ⟨depth,(capped_value a m ha hm).csInf_eq,?_,sep⟩
  have pos : 1 ≤ (a+2)*m := Nat.mul_pos (by omega) (by omega)
  rw [fixed,benchmark,Nat.cast_sub pos]
  push_cast
  rfl

end PrefixCounts.Values
end
