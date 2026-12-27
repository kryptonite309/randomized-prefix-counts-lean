module
public import Solution.PQ.Adaptive.FourPair

@[expose] public section

namespace PQ.Adaptive.FourAux
set_option maxHeartbeats 800000

/-- Both orientations use the separated pair on exactly the same physical interval. -/
def narrow (a : Nat) (p : Price) (z : Counts) :=
  if z (2*2^a-1) = 2 then 1+p (left z (2*2^a-1)) else 2*a+2

def slim (a : Nat) (p : Price) (z : Counts) :=
  if z (2^a) = 0 then 1+p (right z (2^a)) else 2*a+2

theorem narrowB {a : Nat} {p : Price} (hp : Bound (2*2^a-1) 2 (2*a+1) p) :
    Bound (3*2^a-1) 2 (2*a+2) (narrow a p) := by
  refine ⟨plan_rem hp.plan,?_⟩
  intro z hz
  unfold narrow
  split
  · have h := hz.left (2*2^a-1)
    rw [‹z (2*2^a-1)=2›] at h
    have := hp.cost _ h
    omega
  · omega

theorem slimB {a : Nat} {p : Price} (hp : Bound (2*2^a-1) 2 (2*a+1) p) :
    Bound (3*2^a-1) 2 (2*a+2) (slim a p) := by
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  constructor
  · apply read (2^a)
    intro j hj
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl|rfl
    · apply merge (empty (2^a)) hp.plan (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,slim,e]
    · apply merge (reg a 1 1 (2^a) (by omega)) (reg a 2 1 (2*2^a-1) (by omega)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,slim,e]
      omega
    · apply merge (reg a 1 2 (2^a) (by omega)) (empty (2*2^a-1)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,slim,e]
      omega
  · intro z hz
    unfold slim
    split
    · have h := hz.right (show 2^a ≤ 3*2^a-1 by omega)
      rw [‹z (2^a)=0›,show 3*2^a-1-2^a=2*2^a-1 by omega] at h
      have := hp.cost _ h
      omega
    · omega

def primary (a i : Nat) (p : Price) (z : Counts) :=
  if z (2*2^a) = 1 then a+2+narrow a p (right z (2*2^a))
  else if z (2*2^a) = 2 then 2*a+2+fee a i (rev (3*2^a-1) 1 (right z (2*2^a)))
  else 3*a+3

theorem primaryB {a i : Nat} {p : Price} (ha : 1 ≤ a) (hi : i < 2)
    (hp : Bound (2*2^a-1) 2 (2*a+1) p) :
    Bound (5*2^a-1) 3 (3*a+4) (primary a i p) := by
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  constructor
  · apply read (2*2^a)
    intro j hj
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · apply merge (empty (2*2^a)) (reg a 3 3 (3*2^a-1) (by omega)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,primary,e]
      omega
    · apply merge (reg a 2 1 (2*2^a) (by omega)) (narrowB hp).plan (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,primary,e]
      omega
    · apply merge (reg a 2 2 (2*2^a) (by omega))
        (mirror (unitPlan (n:=3*2^a-1) (i:=i) ha (by omega) (by omega))) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,primary,e]
      omega
    · apply merge (reg a 2 3 (2*2^a) (by omega)) (empty (3*2^a-1)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,primary,e]
      omega
  · intro z hz
    unfold primary
    split
    · have h := hz.right (show 2*2^a≤5*2^a-1 by omega)
      rw [‹z (2*2^a)=1›,show 5*2^a-1-2*2^a=3*2^a-1 by omega] at h
      have := (narrowB hp).cost _ h
      omega
    · have := fee_le a i (rev (3*2^a-1) 1 (right z (2*2^a)))
      split <;> omega

theorem primary_save (a : Nat) (p q : Price) {z : Counts} (hz : Valid (5*2^a-1) 3 z)
    (h0 : z (2*2^a)=0 ∨ 3 ≤ z (2*2^a) ∨ (z (2*2^a) = 2 ∧ z (3*2^a-1) = 2)) :
    primary a 0 p z + primary a 1 q z < 2*(3*a+4) := by
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  rcases h0 with H|H|⟨H,G⟩
  · simp [primary,H]; omega
  · simp [primary,show z (2*2^a)≠1 by omega, show z (2*2^a)≠2 by omega]; omega
  · have h := hz.right (show 2*2^a≤5*2^a-1 by omega)
    rw [H,show 5*2^a-1-2*2^a=3*2^a-1 by omega] at h
    have hv := cheaper a (vrev h) (by
      unfold rev right
      rw [show 2*2^a+(3*2^a-1-2*2^a)=3*2^a-1 by omega,G,H])
    simp only [primary,H,show (2:Nat)≠1 by omega,ite_false,ite_true]
    omega

/-- In the middle with three units, separate the two halves.
When just one unit is in a half, offer one shorter search there. -/
def third (b i : Nat) (z : Counts) :=
  if z (3*2^b-1) = 1 then
    1+fee b i (left z (3*2^b-1)) + (2*b+2)
  else if z (3*2^b-1) = 2 then
    1+(2*b+2)+fee b i (rev (3*2^b) 1 (right z (3*2^b-1)))
  else 3*b+5

theorem thirdB {b i : Nat} (hb : 1 ≤ b) (hi : i < 2) :
    Bound (6*2^b-1) 3 (3*b+5) (third b i) := by
  have pos : 0 < 2^b := Nat.pow_pos (by decide)
  constructor
  · apply read (3*2^b-1)
    intro j hj
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · apply merge (empty (3*2^b-1)) (reg b 3 3 (3*2^b) (by omega)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,third,e]
      omega
    · apply merge (unitPlan (n:=3*2^b-1) (i:=i) hb (by omega) (by omega))
        (reg b 3 2 (3*2^b) (by omega)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,third,e]
      omega
    · apply merge (reg b 3 2 (3*2^b-1) (by omega))
        (mirror (unitPlan (n:=3*2^b) (i:=i) hb (by omega) (by omega))) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,third,e]
      omega
    · apply merge (reg b 3 3 (3*2^b-1) (by omega)) (empty (3*2^b)) (by omega) rfl
      rintro z hz ⟨_,e⟩
      simp [flat,third,e]
      omega
  · intro z hz
    have := fee_le b i (left z (3*2^b-1))
    have := fee_le b i (rev (3*2^b) 1 (right z (3*2^b-1)))
    unfold third
    split
    · omega
    · split <;> omega

theorem third_save (b : Nat) {z : Counts} (hz : Valid (6*2^b-1) 3 z)
    (l : z (2*2^b)=1) (r : z (4*2^b-1)=2) :
    third b 0 z + third b 1 z < 2*(3*b+5) := by
  have pos : 0 < 2^b := Nat.pow_pos (by decide)
  have := hz.mono (show 2*2^b≤3*2^b-1 by omega)
  have := hz.mono (show 3*2^b-1≤4*2^b-1 by omega)
  by_cases e : z (3*2^b-1)=1
  · have h := hz.left (3*2^b-1)
    rw [e] at h
    have := cheaper b h (by simp [left,Nat.min_eq_left (show 2*2^b≤3*2^b-1 by omega),l])
    simp [third,e]
    omega
  · have e' : z (3*2^b-1)=2 := by omega
    have h := hz.right (show 3*2^b-1≤6*2^b-1 by omega)
    rw [e',show 6*2^b-1-(3*2^b-1)=3*2^b by omega] at h
    have := cheaper b (vrev h) (by
      unfold rev right
      rw [show 3*2^b-1+(3*2^b-2*2^b)=4*2^b-1 by omega,r,e'])
    simp [third,e']
    omega

end PQ.Adaptive.FourAux
