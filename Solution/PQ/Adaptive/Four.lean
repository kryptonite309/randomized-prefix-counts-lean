module
public import Solution.PQ.Adaptive.FourCover

@[expose] public section

/-! Six equally likely searches on the short four-unit block. -/
namespace PQ.Adaptive.FourAux
set_option maxHeartbeats 1200000

theorem Bound.realize {n m F : Nat} {f : Price} (hf : Bound n m F f) :
    ∃ p, Solves n m p ∧ (∀ z, Valid n m z → PQ.Adaptive.cost p z ≤ F) ∧
      (∀ z, Valid n m z → PQ.Adaptive.cost p z ≤ f z) := by
  obtain ⟨p,s,c⟩ := hf.plan
  have c' (z) (hz : Valid n m z) : PQ.Adaptive.cost p z ≤ f z := by
    simpa using c z hz trivial
  exact ⟨p,fun _ _ hz hw => s _ _ hz hw trivial trivial,
    fun z hz => Nat.le_trans (c' z hz) (hf.cost z hz),c'⟩

theorem six {n m F : Nat} {f g h i j k : Price}
    (hf : Bound n m F f) (hg : Bound n m F g) (hh : Bound n m F h)
    (hi : Bound n m F i) (hj : Bound n m F j) (hk : Bound n m F k)
    (hs : ∀ z, Valid n m z → f z+g z+h z+i z+j z+k z+3 ≤ 6*F) :
    ∃ ps, Win n m F 6 3 ps := by
  obtain ⟨a,sa,ca,za⟩ := hf.realize
  obtain ⟨b,sb,cb,zb⟩ := hg.realize
  obtain ⟨c,sc,cc,zc⟩ := hh.realize
  obtain ⟨d,sd,cd,zd⟩ := hi.realize
  obtain ⟨e,se,ce,ze⟩ := hj.realize
  obtain ⟨u,su,cu,zu⟩ := hk.realize
  let ps : Nat → Policy
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => e
    | _ => u
  have each (l : Nat) (hl : l < 6) :
      Solves n m (ps l) ∧ (∀ z, Valid n m z → cost (ps l) z ≤ F) := by
    have : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 ∨ l=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨sa,ca⟩
    · exact ⟨sb,cb⟩
    · exact ⟨sc,cc⟩
    · exact ⟨sd,cd⟩
    · exact ⟨se,ce⟩
    · exact ⟨su,cu⟩
  refine ⟨ps,fun l hl => (each l hl).1,fun l hl => (each l hl).2,?_⟩
  intro z hz
  change 0 + cost a z + cost b z + cost c z + cost d z + cost e z + cost u z + 3 ≤ _
  have := hs z hz
  have := za z hz
  have := zb z hz
  have := zc z hz
  have := zd z hz
  have := ze z hz
  have := zu z hz
  omega

theorem fee3 (a : Nat) {z : Counts} (hz : Valid (3*2^a) 1 z) :
    fee a 0 z + fee a 1 z + fee a 2 z < 3*(a+2) := by
  simp only [fee,Nat.reduceAdd,Nat.zero_mul,Nat.one_mul,hz.zero,hz.last (Nat.le_refl _)]
  split <;> split <;> split <;> omega

def parent (a i : Nat) (f g : Price) (z : Counts) :=
  if z (3*2^a) = 1 then 1 + fee a i (left z (3*2^a)) + f (right z (3*2^a))
  else if z (3*2^a) = 2 then 1 + (2*a+2) + g (right z (3*2^a))
  else 4*a+6

theorem parentB {a i : Nat} (ha : 2 ≤ a) (hi : i < 3) {f g : Price}
    (hf : Bound (5*2^a-1) 3 (3*a+4) f) (hg : Bound (5*2^a-1) 2 (2*a+4) g) :
    Bound (8*2^a-1) 4 (4*a+7) (parent a i f g) := by
  have pos : 0<2^a := Nat.pow_pos (by decide)
  constructor
  · apply read (3*2^a)
    intro j hj
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · apply merge (empty (3*2^a)) (reg a 5 4 (5*2^a-1) (by omega)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [parent,e,flat]
      omega
    · apply merge (unitPlan (a:=a) (n:=3*2^a) (by omega) hi (by omega)) hf.plan (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [parent,e]
    · apply merge (reg a 3 2 (3*2^a) (by omega)) hg.plan (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [parent,e,flat]
      omega
    · have len : 5*2^a-1≤ 1*2^(a+3) := by
        rw [Nat.pow_add,show 2^3=(8:Nat) by decide]
        omega
      apply merge (reg a 3 3 (3*2^a) (by omega)) (reg (a+3) 1 1 _ len) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [parent,e,flat]
      omega
    · apply merge (reg a 3 4 (3*2^a) (by omega)) (empty (5*2^a-1)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [parent,e,flat]
      omega
  · intro z hz
    have h := hz.right (show 3*2^a≤8*2^a-1 by omega)
    rw [show 8*2^a-1-3*2^a=5*2^a-1 by omega] at h
    unfold parent
    split
    · rw [‹z (3*2^a)=1›] at h
      have := hf.cost _ h
      have := fee_le a i (left z (3*2^a))
      omega
    · split
      · rw [‹z (3*2^a)=2›] at h
        have := hg.cost _ h
        omega
      · omega

end PQ.Adaptive.FourAux

namespace PQ.Adaptive
open FourAux
set_option maxHeartbeats 1200000

/-- At least three saved queries across six deterministic labels, for every
input, including repeated occupied sites. -/
theorem four (a : Nat) (ha : 2 ≤ a) :
    ∃ ps, Win (8*2^a-1) 4 (4*a+7) 6 3 ps := by
  have ha' : 1≤a := by omega
  have pos : 0<2^a := Nat.pow_pos (by decide)
  obtain ⟨p,q,r,t,hp,hq,hr,ht,hs⟩ := separated a ha'
  have h0 := primaryB ha' (i:=0) (by decide) hp
  have h1 := primaryB ha' (i:=1) (by decide) hq
  have h2 := extraB ha (i:=0) (by decide) hr
  have h3 := extraB ha (i:=1) (by decide) ht
  have tl := twoB ha' false
  have tr := (twoB ha' true).mirrorB
  apply six (parentB ha (i:=0) (by decide) h0 tl)
    (parentB ha (i:=0) (by decide) h1 tl)
    (parentB ha (i:=1) (by decide) h0.mirrorB tl)
    (parentB ha (i:=1) (by decide) h1.mirrorB tr)
    (parentB ha (i:=2) (by decide) h2 tr)
    (parentB ha (i:=2) (by decide) h3 tr)
  intro z hz
  have h := hz.right (show 3*2^a≤8*2^a-1 by omega)
  rw [show 8*2^a-1-3*2^a=5*2^a-1 by omega] at h
  by_cases e : z (3*2^a)=1
  · have l := hz.left (3*2^a)
    rw [e] at l h
    have := fee3 a l
    have H := cover ha hp hq hr ht hs _ h
    unfold turn at H
    simp only [parent,e,ite_true]
    omega
  by_cases g : z (3*2^a)=2
  · rw [g] at h
    have := two_save a h
    simp only [parent,g,show (2:Nat)≠1 by omega,ite_true,ite_false]
    omega
  · simp only [parent,e,g,ite_false]
    omega

end PQ.Adaptive
