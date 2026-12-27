module
public import Solution.PQ.Adaptive.FourExtra

@[expose] public section

namespace PQ.Adaptive.FourAux
set_option maxHeartbeats 800000

theorem cd_ok {s : Nat} (hs : 0<s) {z : Counts} (hz : Valid (5*s-1) 3 z)
    (hl : z (2*s)=1) (hc : z (3*s-1)=2) (hr : z (4*s-1)=3) :
    Valid (2*s-1) 2 (cd s z) ∧ cd s z (s-1)=1 := by
  have h := (hz.right (show 2*s ≤ 5*s-1 by omega)).left (2*s-1)
  rw [show right z (2*s) (2*s-1)=2 by
    unfold right
    rw [show 2*s+(2*s-1)=4*s-1 by omega,hl,hr]] at h
  refine ⟨h,?_⟩
  simp only [cd,left,right,Nat.min_eq_left (show s-1≤2*s-1 by omega),
    show 2*s+(s-1)=3*s-1 by omega,hl,hc]

theorem primary_cd (a i : Nat) (p : Price) {z : Counts}
    (hl : z (2*2^a)=1) (hr : z (4*2^a-1)=3) :
    primary a i p z = a+3 + p (cd (2^a) z) := by
  have pos : 0<2^a := Nat.pow_pos (by decide)
  have h : right z (2*2^a) (2*2^a-1)=2 := by
    unfold right
    rw [show 2*2^a+(2*2^a-1)=4*2^a-1 by omega,hl,hr]
  simp only [primary,hl,ite_true,narrow,h,cd]
  omega

theorem slim_cd {a : Nat} (p : Price) {z : Counts}
    (hj : z (2^a)=1) (hl : z (2*2^a)=1) :
    slim a p (mid (2^a) z) = 1+p (cd (2^a) z) := by
  have pos : 0<2^a := Nat.pow_pos (by decide)
  have h : mid (2^a) z (2^a)=0 := by
    simp only [mid,left,right,Nat.min_eq_left (show 2^a≤3*2^a-1 by omega),
      show 2^a+2^a=2*2^a by omega,hj,hl]
  have e : right (mid (2^a) z) (2^a) = cd (2^a) z := by
    funext i
    simp only [right,mid,left,cd,Nat.min_eq_left (show 2^a≤3*2^a-1 by omega),
      show 2^a+min (2^a+i) (3*2^a-1) = 2*2^a + min i (2*2^a-1) by omega,
      show 2^a+2^a=2*2^a by omega,hl,hj]
    omega
  simp [slim,h,e]

theorem extra_cd (a i : Nat) (p : Price) {z : Counts}
    (hj : z (2^a)=1) (hl : z (2*2^a)=1) (hr : z (4*2^a-1)=3) :
    extra a i p z = a+3 + p (cd (2^a) z) := by
  rw [extra_eq (k:=2) _ _ hj hr]
  simp [room,slim_cd p hj hl]
  omega

theorem flip_mid {s : Nat} (hs : 0<s) {z : Counts} (hz : Valid (5*s-1) 3 z)
    (h : z s=0) (g : z (4*s-1)=2) :
    rev (3*s-1) 2 (mid s z) = mid s (turn s z) := by
  funext i
  simp only [mid,rev,turn,left,right,
    show 5*s-1-(s+min i (3*s-1))=s+min (3*s-1-i) (3*s-1) by omega,
    show 5*s-1-s=4*s-1 by omega,g,h]
  have := hz.mono (show s+min (3*s-1-i) (3*s-1) ≤ 4*s-1 by omega)
  omega

theorem extra_right (a i : Nat) (p : Price) {z : Counts} (hz : Valid (5*2^a-1) 3 z)
    (hj : z (2^a)=0) (hc : z (3*2^a-1)=2) (hr : z (4*2^a-1)=2) :
    extra a i p z = a+3 + p (cd (2^a) (turn (2^a) z)) := by
  have pos : 0<2^a := Nat.pow_pos (by decide)
  have er : turn (2^a) z (2^a)=1 := by
    unfold turn rev
    rw [show 5*2^a-1-2^a=4*2^a-1 by omega,hr]
  have ec : turn (2^a) z (2*2^a)=1 := by
    unfold turn rev
    rw [show 5*2^a-1-2*2^a=3*2^a-1 by omega,hc]
  rw [extra_eq (k:=2) _ _ hj hr]
  simp [room,flip_mid pos hz hj hr,slim_cd p er ec]
  omega

theorem cover {a : Nat} (ha : 2≤a) {p q r t : Price}
    (hp : Bound (2*2^a-1) 2 (2*a+1) p) (hq : Bound (2*2^a-1) 2 (2*a+1) q)
    (hr : Bound (2*2^a-1) 2 (2*a+1) r) (ht : Bound (2*2^a-1) 2 (2*a+1) t)
    (hs : ∀ u, Valid (2*2^a-1) 2 u → u (2^a-1)=1 →
      p u+q u+r u+t u < 4*(2*a+1))
    (z : Counts) (hz : Valid (5*2^a-1) 3 z) :
    primary a 0 p z + primary a 1 q z +
    primary a 0 p (turn (2^a) z) + primary a 1 q (turn (2^a) z) +
    extra a 0 r z + extra a 1 t z < 6*(3*a+4) := by
  have pos : 0<2^a := Nat.pow_pos (by decide)
  have ha' : 1≤a := by omega
  have hw : Valid (5*2^a-1) 3 (turn (2^a) z) := vrev hz
  have c0 := (primaryB ha' (i:=0) (by decide) hp).cost z hz
  have c1 := (primaryB ha' (i:=1) (by decide) hq).cost z hz
  have c2 := (primaryB ha' (i:=0) (by decide) hp).cost _ hw
  have c3 := (primaryB ha' (i:=1) (by decide) hq).cost _ hw
  have c4 := (extraB ha (i:=0) (by decide) hr).cost z hz
  have c5 := (extraB ha (i:=1) (by decide) ht).cost z hz
  have m1 := hz.mono (show 2^a≤2*2^a by omega)
  have m2 := hz.mono (show 2*2^a≤3*2^a-1 by omega)
  have m3 := hz.mono (show 3*2^a-1≤4*2^a-1 by omega)
  have m4 := hz.le (4*2^a-1)
  have wl : turn (2^a) z (2*2^a)=3-z (3*2^a-1) := by
    unfold turn rev; rw [show 5*2^a-1-2*2^a=3*2^a-1 by omega]
  have wc : turn (2^a) z (3*2^a-1)=3-z (2*2^a) := by
    unfold turn rev; rw [show 5*2^a-1-(3*2^a-1)=2*2^a by omega]
  have wr : turn (2^a) z (4*2^a-1)=3-z (2^a) := by
    unfold turn rev; rw [show 5*2^a-1-(4*2^a-1)=2^a by omega]
  by_cases l : z (2*2^a)=0 ∨ 3 ≤ z (2*2^a) ∨ (z (2*2^a) = 2 ∧ z (3*2^a-1) = 2)
  · have := primary_save a p q hz l
    omega
  by_cases u : turn (2^a) z (2*2^a)=0 ∨ 3 ≤ turn (2^a) z (2*2^a) ∨
      (turn (2^a) z (2*2^a) = 2 ∧ turn (2^a) z (3*2^a-1) = 2)
  · have := primary_save a p q hw u
    omega
  have L : z (2*2^a)=1 := by omega
  have C : z (3*2^a-1)=2 := by omega
  have hA : z (2^a)=0 ∨ z (2^a)=1 := by omega
  have hE : z (4*2^a-1)=2 ∨ z (4*2^a-1)=3 := by omega
  rcases hA with hA|hA <;> rcases hE with hE|hE
  · have W1 : turn (2^a) z (2*2^a)=1 := by omega
    have W2 : turn (2^a) z (3*2^a-1)=2 := by omega
    have W3 : turn (2^a) z (4*2^a-1)=3 := by omega
    obtain ⟨g,e⟩ := cd_ok pos hw W1 W2 W3
    have := hs _ g e
    rw [primary_cd a 0 p W1 W3, primary_cd a 1 q W1 W3,
        extra_right a 0 r hz hA C hE,extra_right a 1 t hz hA C hE]
    omega
  · have := extra_empty a ha r t hz hA hE L C
    omega
  · have := extra_center a r t hz hA hE L C
    omega
  · obtain ⟨g,e⟩ := cd_ok pos hz L C hE
    have := hs _ g e
    rw [primary_cd a 0 p L hE,primary_cd a 1 q L hE,
        extra_cd a 0 r hA L hE,extra_cd a 1 t hA L hE]
    omega

end PQ.Adaptive.FourAux
