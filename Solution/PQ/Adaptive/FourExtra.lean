module
public import Solution.PQ.Adaptive.FourTri

@[expose] public section

namespace PQ.Adaptive.FourAux
set_option maxHeartbeats 800000

def room (a i : Nat) (p : Price) (j k : Nat) (z : Counts) :=
  if k = 3 then third (a-1) i z
  else if k = 2 then
    if j = 0 then slim a p (rev (3*2^a-1) 2 z) else slim a p z
  else if k = 1 then fee a 1 z
  else 0

theorem roomB {a i : Nat} {p : Price} (ha : 2 ≤ a) (hi : i < 2)
    (hp : Bound (2*2^a-1) 2 (2*a+1) p) (j k : Nat) (hk : k ≤ 3) :
    Bound (3*2^a-1) k (a*k+2) (room a i p j k) := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · refine ⟨empty _,?_⟩
    intro z _
    simp [room]
  · refine ⟨unitPlan (by omega) (i:=1) (by decide) (by omega),?_⟩
    intro z _
    simpa [room] using fee_le a 1 z
  · unfold room
    by_cases h : j = 0
    · simpa [h,Nat.mul_comm a 2] using (slimB hp).mirrorB
    · simpa [h,Nat.mul_comm a 2] using slimB hp
  · have h := thirdB (b:=a-1) (i:=i) (by omega) hi
    have eq : 2^a = 2^(a-1)*2 := by rw [← Nat.pow_succ, show (a-1).succ = a by omega]
    rw [show 6*2^(a-1)-1=3*2^a-1 by omega,
        show 3*(a-1)+5=a*3+2 by omega] at h
    exact h

def innerCost (a i : Nat) (p : Price) (j : Nat) (u : Counts) :=
  let k := u (3*2^a-1)
  1 + room a i p j k (left u (3*2^a-1)) + a*(3-j-k)

def extra (a i : Nat) (p : Price) (z : Counts) :=
  1 + a*z (2^a) + innerCost a i p (z (2^a)) (right z (2^a))

theorem innerB {a i : Nat} {p : Price} (ha : 2 ≤ a) (hi : i < 2)
    (hp : Bound (2*2^a-1) 2 (2*a+1) p) (j : Nat) (hj : j ≤ 3) :
    Bound (4*2^a-1) (3-j) (a*(3-j)+3) (innerCost a i p j) := by
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  constructor
  · apply read (3*2^a-1)
    intro k hk
    apply merge (roomB ha hi hp j k (by omega)).plan
      (reg a 1 (3-j-k) (2^a) (by omega)) (by omega) (by omega)
    rintro z hz ⟨_,h⟩
    simp [innerCost, flat, h]
  · intro z hz
    have h := hz.le (3*2^a-1)
    have h1 := (roomB ha hi hp j (z (3*2^a-1)) (by omega)).cost _ (hz.left _)
    have h2 : a*z (3*2^a-1) + a*(3-j-z (3*2^a-1)) = a*(3-j) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le h]
    simp only [innerCost]
    omega

theorem extraB {a i : Nat} {p : Price} (ha : 2 ≤ a) (hi : i < 2)
    (hp : Bound (2*2^a-1) 2 (2*a+1) p) :
    Bound (5*2^a-1) 3 (3*a+4) (extra a i p) := by
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  constructor
  · apply read (2^a)
    intro j hj
    apply merge (reg a 1 j (2^a) (by omega)) (innerB ha hi hp j hj).plan (by omega) (by omega)
    rintro z hz ⟨_,h⟩
    simp [extra, flat, h]
  · intro z hz
    have h := hz.le (2^a)
    have hr := hz.right (show 2^a ≤ 5*2^a-1 by omega)
    rw [show 5*2^a-1-2^a=4*2^a-1 by omega] at hr
    have h1 := (innerB ha hi hp _ h).cost _ hr
    have h2 : a*z (2^a) + a*(3-z (2^a)) = a*3 := by
      rw [← Nat.mul_add, Nat.add_sub_of_le h]
    unfold extra
    omega

def mid (s : Nat) (z : Counts) := left (right z s) (3*s-1)
def cd (s : Nat) (z : Counts) := left (right z (2*s)) (2*s-1)
def turn (s : Nat) (z : Counts) := rev (5*s-1) 3 z

theorem mid_ok {s j k : Nat} (hs : 0<s) {z : Counts} (hz : Valid (5*s-1) 3 z)
    (hj : z s=j) (hk : z (4*s-1)=j+k) : Valid (3*s-1) k (mid s z) := by
  have h := (hz.right (show s≤5*s-1 by omega)).left (3*s-1)
  rw [show right z s (3*s-1) = k by
    unfold right
    rw [show s+(3*s-1)=4*s-1 by omega,hj,hk]
    omega] at h
  exact h

theorem extra_eq {a j k : Nat} {z : Counts} (i : Nat) (p : Price)
    (hj : z (2^a)=j) (hk : z (4*2^a-1)=j+k) :
    extra a i p z = 1+a*j+(1+room a i p j k (mid (2^a) z)+a*(3-j-k)) := by
  have pos : 0<2^a := Nat.pow_pos (by decide)
  have h : right z (2^a) (3*2^a-1) = k := by
    unfold right
    rw [show 2^a+(3*2^a-1)=4*2^a-1 by omega,hj,hk]
    omega
  simp only [extra,innerCost,h,hj,mid]

theorem extra_center (a : Nat) (p q : Price) {z : Counts} (hz : Valid (5*2^a-1) 3 z)
    (hj : z (2^a)=1) (he : z (4*2^a-1)=2)
    (hl : z (2*2^a)=1) (hr : z (3*2^a-1)=2) :
    extra a 0 p z + extra a 1 q z < 2*(3*a+4) := by
  have pos : 0<2^a := Nat.pow_pos (by decide)
  have hc : mid (2^a) z (2^a) < mid (2^a) z (2*2^a) := by
    simp only [mid,left,right, Nat.min_eq_left (show 2^a≤3*2^a-1 by omega),
      Nat.min_eq_left (show 2*2^a≤3*2^a-1 by omega), show 2^a+2^a=2*2^a by omega,hl,hj]
    have e : z (2^a+2*2^a) ≥ 2 := by
      rw [show 2^a+2*2^a=3*2^a by omega]
      exact Nat.le_trans (Nat.le_of_eq hr.symm) (hz.mono (by omega))
    omega
  rw [extra_eq (k:=1) _ _ hj he,extra_eq (k:=1) _ _ hj he]
  simp [room,fee,hc]
  omega

theorem extra_empty (a : Nat) (ha : 2≤a) (p q : Price) {z : Counts} (hz : Valid (5*2^a-1) 3 z)
    (hj : z (2^a)=0) (he : z (4*2^a-1)=3)
    (hl : z (2*2^a)=1) (hr : z (3*2^a-1)=2) :
    extra a 0 p z + extra a 1 q z < 2*(3*a+4) := by
  have pos : 0<2^a := Nat.pow_pos (by decide)
  have eq : 2^a = 2^(a-1)*2 := by rw [← Nat.pow_succ, show (a-1).succ = a by omega]
  have h := mid_ok (k:=3) pos hz hj he
  rw [show 3*2^a-1=6*2^(a-1)-1 by omega] at h
  have h1 : mid (2^a) z (2*2^(a-1))=1 := by
    simp only [mid,left,right, Nat.min_eq_left (show 2*2^(a-1)≤3*2^a-1 by omega),
      show 2^a+2*2^(a-1)=2*2^a by omega,hl,hj]
  have h2 : mid (2^a) z (4*2^(a-1)-1)=2 := by
    simp only [mid,left,right, Nat.min_eq_left (show 4*2^(a-1)-1≤3*2^a-1 by omega),
      show 2^a+(4*2^(a-1)-1)=3*2^a-1 by omega,hr,hj]
  have := third_save _ h h1 h2
  rw [extra_eq (k:=3) _ _ hj he,extra_eq (k:=3) _ _ hj he]
  simp [room]
  omega

end PQ.Adaptive.FourAux
