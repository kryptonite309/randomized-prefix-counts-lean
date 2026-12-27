module
public import Solution.PQ.Adaptive.FourSep

@[expose] public section

namespace PQ.Adaptive.FourAux

set_option maxHeartbeats 800000

theorem partialSingle (a j : Nat) (hj : j ≤ 2) :
    Under (2*2^a) 1 (fun z => z (2^a)=j) 0 (flat a) := by
  by_cases e : j ≤ 1
  · apply merge (reg a 1 j (2^a) (by omega))
      (reg a 1 (1-j) (2^a) (by omega)) (by omega) (by omega)
    intro z hz h
    refine ⟨h,?_⟩
    simp only [flat, Nat.zero_add, Nat.sub_self, Nat.add_zero, ← Nat.mul_add,
      Nat.add_sub_of_le e, Nat.mul_one]
    omega
  · refine ⟨.stop,?_,?_⟩
    · intro z w hz hw h
      have := hz.le (2^a)
      omega
    · intro z hz h
      have := hz.le (2^a)
      omega

/-- The second cut resolves which subblock to shorten on the far side. -/
def twoF (a : Nat) (d : Bool) (z : Counts) :=
  if z (2*2^a) = 1 then
    a+2 + fee a (if d then z (2^a) else 1-z (2^a))
      (rev (3*2^a-1) 1 (right z (2*2^a)))
  else 2*a+3

theorem twoB {a : Nat} (ha : 1 ≤ a) (d : Bool) :
    Bound (5*2^a-1) 2 (2*a+4) (twoF a d) := by
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  constructor
  · apply read (2*2^a)
    intro j hj
    have cases' : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases cases' with rfl|rfl|rfl
    · apply merge (empty (2*2^a)) (reg a 3 2 (3*2^a-1) (by omega)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [twoF,flat,e]
      omega
    · apply read (2^a)
      intro j hj
      apply mergeUnder (partialSingle a j hj)
        (mirror (unitPlan (n:=3*2^a-1) (i:=if d then j else 1-j) ha
          (by split <;> omega) (by omega))) (by omega) rfl
      rintro z hz ⟨⟨_,e⟩,f⟩
      refine ⟨e,?_,?_⟩
      · simp [left, Nat.min_eq_left (show 2^a≤2*2^a by omega),f]
      · simp only [twoF,e,ite_true,f,flat]
        omega
    · apply merge (reg a 2 2 (2*2^a) (by omega)) (empty (3*2^a-1)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [twoF,flat,e]
      omega
  · intro z _
    have := fee_le a (if d then z (2^a) else 1-z (2^a)) (rev (3*2^a-1) 1 (right z (2*2^a)))
    unfold twoF
    split <;> omega

theorem two_save (a : Nat) {z : Counts} (hz : Valid (5*2^a-1) 2 z) :
    twoF a false z + twoF a true (rev (5*2^a-1) 2 z) < 2*(2*a+4) := by
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  have h0 := hz.last (Nat.le_refl (5*2^a-1))
  have h1 := hz.mono (show 2^a≤2*2^a by omega)
  have h2 := hz.mono (show 2*2^a≤3*2^a-1 by omega)
  have h3 := hz.mono (show 3*2^a-1≤4*2^a-1 by omega)
  have h4 := hz.le (4*2^a-1)
  by_cases e : z (2*2^a)=1
  case neg =>
    have := fee_le a (rev (5*2^a-1) 2 z (2^a))
      (rev (3*2^a-1) 1 (right (rev (5*2^a-1) 2 z) (2*2^a)))
    simp only [twoF,e,ite_false,ite_true]
    split <;> omega
  have f : rev (5*2^a-1) 2 z (2*2^a)=2-z (3*2^a-1) := by
    unfold rev
    rw [show 5*2^a-1-2*2^a=3*2^a-1 by omega]
  by_cases g : z (3*2^a-1)=1
  case neg =>
    have := fee_le a (1-z (2^a)) (rev (3*2^a-1) 1 (right z (2*2^a)))
    simp only [twoF,e,f,ite_true,Bool.false_eq_true,ite_false]
    split <;> omega
  have hA : z (2^a)=0 ∨ z (2^a)=1 := by omega
  have hE : z (4*2^a-1)=1 ∨ z (4*2^a-1)=2 := by omega
  rcases hA with hA|hA <;> rcases hE with hE|hE <;>
    simp only [twoF,e,g,ite_true,Bool.false_eq_true,ite_false,rev,
      show 5*2^a-1-2^a=4*2^a-1 by omega,hA,hE,Nat.reduceSub,fee, right,
      Nat.reduceAdd,Nat.zero_mul,Nat.one_mul,Nat.sub_zero,
      show 2*2^a+(3*2^a-1)=5*2^a-1 by omega,
      show 2*2^a+(3*2^a-1-2^a)=4*2^a-1 by omega,
      show 2*2^a+(3*2^a-1-2*2^a)=3*2^a-1 by omega,
      Nat.sub_self,show 5*2^a-1-(4*2^a-1)=2^a by omega,
      show 5*2^a-1-(3*2^a-1)=2*2^a by omega,
      show 5*2^a-1-2*2^a=3*2^a-1 by omega,h0,hz.zero] <;>
    (try split) <;> (try split) <;> omega

end PQ.Adaptive.FourAux
