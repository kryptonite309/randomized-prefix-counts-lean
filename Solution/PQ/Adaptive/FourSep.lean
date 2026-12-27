module
public import Solution.PQ.Adaptive.FourPlan
public import Solution.PQ.Adaptive.Single

@[expose] public section

namespace PQ.Adaptive.FourAux

set_option maxHeartbeats 800000

def fee (a i : Nat) (z : Counts) :=
  if z (i*2^a) < z ((i+1)*2^a) then a+1 else a+2

theorem fee_le (a i : Nat) (z : Counts) : fee a i z ≤ a+2 := by
  unfold fee
  split <;> omega

theorem cheaper (a : Nat) {z : Counts} {n} (hz : Valid n 1 z) (h : z (2*2^a) = 1) :
    fee a 0 z + fee a 1 z < 2*(a+2) := by
  simp only [fee, Nat.zero_mul, Nat.one_mul, hz.zero, Nat.reduceAdd, h]
  split <;> split <;> omega

theorem unitPlan {a i n : Nat} (ha : 1 ≤ a) (hi : i < 3) (hn : n ≤ 3*2^a) :
    Plan n 1 (fee a i) := by
  apply build (solve_single ha hi hn)
  intro z hz
  unfold fee
  split
  · exact save_single ha hi hn hz ‹_›
  · exact cost_single ha hi hn hz

def remainder (a : Nat) (w : Price) (z : Counts) :=
  if z (2*2^a-1) = 2 then 1 + w (left z (2*2^a-1)) else 2*a+2

theorem plan_rem {a : Nat} {w : Price} (h : Plan (2*2^a-1) 2 w) :
    Plan (3*2^a-1) 2 (remainder a w) := by
  have hpos : 0 < 2^a := Nat.pow_pos (by decide)
  apply read (2*2^a-1)
  intro j hj
  have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hj' with rfl|rfl|rfl
  · apply merge (empty (2*2^a-1)) (reg a 1 2 (2^a) (by omega)) (by omega) rfl
    rintro z hz ⟨_,e⟩
    simp [flat, remainder, e]
    omega
  · apply merge (reg a 2 1 (2*2^a-1) (by omega)) (reg a 1 1 (2^a) (by omega)) (by omega) rfl
    rintro z hz ⟨_,e⟩
    simp [flat, remainder, e]
    omega
  · apply merge h (empty (2^a)) (by omega) rfl
    rintro z hz ⟨_,e⟩
    simp [flat, remainder, e]

def lead (a i : Nat) (w : Price) (z : Counts) :=
  if z (2^a) = 0 then 1 + remainder a w (right z (2^a))
  else if z (2^a) = 1 then
    1 + a + fee a i (rev (3*2^a-1) 1 (right z (2^a)))
  else 2*a+3

theorem plan_lead {a i : Nat} {w : Price} (ha : 1 ≤ a) (hi : i < 2)
    (h : Plan (2*2^a-1) 2 w) : Plan (4*2^a-1) 2 (lead a i w) := by
  have hpos : 0 < 2^a := Nat.pow_pos (by decide)
  apply read (2^a)
  intro j hj
  have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hj' with rfl|rfl|rfl
  · apply merge (empty (2^a)) (plan_rem h) (by omega) rfl
    rintro z hz ⟨_,e⟩
    simp [flat,lead,e]
  · apply merge (reg a 1 1 (2^a) (by omega))
      (mirror (unitPlan (n:=3*2^a-1) (i:=i) ha (by omega) (by omega))) (by omega) rfl
    rintro z hz ⟨_,e⟩
    simp [flat,lead,e]
  · apply merge (reg a 1 2 (2^a) (by omega)) (empty (3*2^a-1)) (by omega) rfl
    rintro z hz ⟨_,e⟩
    simp [flat,lead,e]
    omega

theorem lead_bound {a i : Nat} {w : Price}
    (h : ∀ z, Valid (2*2^a-1) 2 z → w z ≤ 2*a+1)
    (z : Counts) (hz : Valid (4*2^a-1) 2 z) : lead a i w z ≤ 2*a+3 := by
  have hpos : 0 < 2^a := Nat.pow_pos (by decide)
  unfold lead
  split
  · have hv := hz.right (show 2^a ≤ 4*2^a-1 by omega)
    unfold remainder
    split
    · have hv' := hv.left (2*2^a-1)
      rw [‹right z (2^a) (2*2^a-1) = 2›] at hv'
      have := h _ hv'
      omega
    · omega
  · split
    · have := fee_le a i (rev (3*2^a-1) 1 (right z (2^a)))
      omega
    · omega

theorem lead_save {a : Nat} (w u : Price) {z : Counts} (hz : Valid (4*2^a-1) 2 z)
    (hfirst : z (2^a) = 1) (hmid : z (2*2^a-1) = 1) :
    lead a 0 w z + lead a 1 u z < 2*(2*a+3) := by
  have hpos : 0 < 2^a := Nat.pow_pos (by decide)
  have hv := hz.right (show 2^a ≤ 4*2^a-1 by omega)
  rw [hfirst, show 4*2^a-1-2^a = 3*2^a-1 by omega] at hv
  have h := cheaper a (vrev hv) (by
    unfold rev right
    rw [show 2^a+(3*2^a-1-2*2^a)=2*2^a-1 by omega, hmid, hfirst])
  simp only [lead,hfirst,show (1:Nat)≠0 by decide,ite_false,ite_true]
  omega

theorem lead_middle {a : Nat} (i : Nat) (w : Price) {z : Counts}
    (hfirst : z (2^a) = 0) (hlast : z (3*2^a-1) = 2) :
    lead a i w z = 2 + w (left (right z (2^a)) (2*2^a-1)) := by
  have hpos : 0 < 2^a := Nat.pow_pos (by decide)
  have e : right z (2^a) (2*2^a-1) = 2 := by
    unfold right
    rw [show 2^a+(2*2^a-1)=3*2^a-1 by omega, hfirst,hlast]
  simp only [lead,hfirst,ite_true,remainder,e]
  omega

theorem flip_middle {a : Nat} {z : Counts} (hfirst : z (2^a) = 0) (hlast : z (3*2^a-1) = 2)
    (hz : Valid (4*2^a-1) 2 z) :
    rev (2*2^a-1) 2 (left (right (rev (4*2^a-1) 2 z) (2^a)) (2*2^a-1)) =
      left (right z (2^a)) (2*2^a-1) := by
  have hpos : 0 < 2^a := Nat.pow_pos (by decide)
  funext i
  simp only [rev,left,right]
  rw [show 4*2^a-1-(2^a+min (2*2^a-1-i) (2*2^a-1))=2^a+min i (2*2^a-1) by omega,
      show 4*2^a-1-2^a=3*2^a-1 by omega,hlast,hfirst]
  have := hz.le (2^a+min i (2*2^a-1))
  omega

structure Bound (n m cap : Nat) (f : Price) : Prop where
  plan : Plan n m f
  cost : ∀ z, Valid n m z → f z ≤ cap

theorem Bound.mirrorB {n m cap : Nat} {f : Price} (h : Bound n m cap f) :
    Bound n m cap (fun z => f (rev n m z)) :=
  ⟨mirror h.plan, fun _ hz => h.cost _ (vrev hz)⟩

theorem bound_lead {a i : Nat} {w : Price} (ha : 1 ≤ a) (hi : i < 2)
    (h : Bound (2*2^a-1) 2 (2*a+1) w) :
    Bound (4*2^a-1) 2 (2*a+3) (lead a i w) :=
  ⟨plan_lead ha hi h.plan, lead_bound h.cost⟩

/-- The two starts at each end always use the same ordering in the middle.
At length three, reading both cuts already saves one unit of the cap. -/
theorem separated (a : Nat) (ha : 1 ≤ a) :
    ∃ p q r t : Price,
      Bound (2*2^a-1) 2 (2*a+1) p ∧ Bound (2*2^a-1) 2 (2*a+1) q ∧
      Bound (2*2^a-1) 2 (2*a+1) r ∧ Bound (2*2^a-1) 2 (2*a+1) t ∧
      ∀ z, Valid (2*2^a-1) 2 z → z (2^a-1) = 1 →
      p z + q z + r z + t z < 4*(2*a+1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha : 1 ≤ a
    case neg =>
      have e : a=0 := by omega
      subst a
      have h : Bound 3 2 3 (flat 2) :=
        ⟨reg 0 3 2 3 (by decide), fun _ _ => by simp [flat]⟩
      exact ⟨_,_,_,_,h,h,h,h,fun _ _ _ => by simp [flat]⟩
    obtain ⟨p,q,r,t,hp,hq,hr,ht,hs⟩ := ih ha
    have pos : 0 < 2^a := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,show 2*(2^a*2)=4*2^a by omega,
        show 2*(a+1)+1=2*a+3 by omega]
    have a0 := bound_lead ha (i:=0) (by decide) hp
    have a1 := bound_lead ha (i:=1) (by decide) hq
    have a2 := (bound_lead ha (i:=0) (by decide) hr.mirrorB).mirrorB
    have a3 := (bound_lead ha (i:=1) (by decide) ht.mirrorB).mirrorB
    refine ⟨_,_,_,_,a0,a1,a2,a3,?_⟩
    intro z hz hm
    rw [show 2^a*2=2*2^a by omega] at hm
    have m1 := hz.mono (show 2^a≤2*2^a-1 by omega)
    have m2 := hz.mono (show 2*2^a-1≤3*2^a-1 by omega)
    have m3 := hz.le (3*2^a-1)
    have c0 := a0.cost z hz
    have c1 := a1.cost z hz
    have c2 := a2.cost z hz
    have c3 := a3.cost z hz
    by_cases hl : z (2^a) = 1
    · have := lead_save p q hz hl hm
      omega
    have el : z (2^a) = 0 := by omega
    have e1 : rev (4*2^a-1) 2 z (2^a) = 2-z (3*2^a-1) := by
      unfold rev
      rw [show 4*2^a-1-2^a=3*2^a-1 by omega]
    by_cases hr' : z (3*2^a-1) = 1
    · have e2 : rev (4*2^a-1) 2 z (2*2^a-1) = 1 := by
        have := hz.mono (show 2*2^a-1≤2*2^a by omega)
        have := hz.mono (show 2*2^a≤3*2^a-1 by omega)
        unfold rev
        rw [show 4*2^a-1-(2*2^a-1)=2*2^a by omega]
        omega
      have := lead_save (fun u => r (rev (2*2^a-1) 2 u))
        (fun u => t (rev (2*2^a-1) 2 u)) (vrev hz) (by omega) e2
      omega
    have er : z (3*2^a-1)=2 := by omega
    have e3 : rev (4*2^a-1) 2 z (3*2^a-1) = 2 := by
      unfold rev
      rw [show 4*2^a-1-(3*2^a-1)=2^a by omega,el]
    have e0 : rev (4*2^a-1) 2 z (2^a) = 0 := by omega
    have hmid := (hz.right (show 2^a≤4*2^a-1 by omega)).left (2*2^a-1)
    rw [show right z (2^a) (2*2^a-1) = 2 by
      unfold right
      rw [show 2^a+(2*2^a-1)=3*2^a-1 by omega,er,el]] at hmid
    have hsave := hs _ hmid (by
      simp only [left,right,Nat.min_eq_left (show 2^a-1 ≤ 2*2^a-1 by omega)]
      rw [show 2^a+(2^a-1)=2*2^a-1 by omega,hm,el])
    simp only [lead_middle _ _ el er,lead_middle _ _ e0 e3,flip_middle el er hz]
    omega

end PQ.Adaptive.FourAux
