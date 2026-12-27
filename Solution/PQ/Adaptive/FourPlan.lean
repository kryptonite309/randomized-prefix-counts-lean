module
public import Solution.PQ.Adaptive.Basic

@[expose] public section

/-! Costed subsearches for the four-unit block. Conditions record only
answers to questions already charged. The cost functions are upper bounds,
and need not themselves be observable by the program. -/

namespace PQ.Adaptive.FourAux

abbrev Counts := Nat → Nat
abbrev Price := Counts → Nat

def Under (n m : Nat) (C : Counts → Prop) (paid : Nat) (f : Price) : Prop :=
  ∃ P : Policy,
    (∀ z w, Valid n m z → Valid n m w → C z → C w → Same P z w → z = w) ∧
    (∀ z, Valid n m z → C z → paid + cost P z ≤ f z)

abbrev Plan (n m : Nat) (f : Price) := Under n m (fun _ => True) 0 f
abbrev flat (b : Nat) : Price := fun _ => b

variable {n m d p x y i j : Nat} {f g b : Price} {C : Counts → Prop}

theorem build {P : Policy} (hs : Solves n m P)
    (hc : ∀ z, Valid n m z → cost P z ≤ f z) : Plan n m f :=
  ⟨P, fun z w hz hw _ _ => hs z w hz hw, fun z hz _ => by simpa using hc z hz⟩

theorem read (p : Nat)
    (h : ∀ j, j ≤ m → Under n m (fun z => C z ∧ z p = j) (d+1) f) :
    Under n m C d f := by
  let k : Nat → Policy := fun j =>
    if hj : j ≤ m then Classical.choose (h j hj) else .stop
  have hspec (j : Nat) (hj : j ≤ m) :
      (∀ z w, Valid n m z → Valid n m w → (C z ∧ z p = j) →
        (C w ∧ w p = j) → Same (k j) z w → z = w) ∧
      (∀ z, Valid n m z → (C z ∧ z p = j) → d+1+cost (k j) z ≤ f z) := by
    simp only [k, dite_eq_left hj]
    exact Classical.choose_spec (h j hj)
  refine ⟨.ask p k, ?_, ?_⟩
  · intro z w hz hw cz cw hs
    simp only [Same] at hs
    exact (hspec _ (hz.le p)).1 z w hz hw ⟨cz,rfl⟩ ⟨cw,hs.1.symm⟩ hs.2
  · intro z hz cz
    simp only [cost, ← Nat.add_assoc]
    exact (hspec _ (hz.le p)).2 z hz ⟨cz,rfl⟩

theorem mergeUnder {D : Counts → Prop} (L : Under x i D 0 f) (R : Plan y j g)
    (hn : x+y=n) (hm : i+j=m)
    (h : ∀ z, Valid n m z → C z →
      z x = i ∧ D (left z x) ∧ d+f (left z x)+g (right z x) ≤ b z) : Under n m C d b := by
  obtain ⟨P,hP,cP⟩ := L
  obtain ⟨Q,hQ,cQ⟩ := R
  have hx : x ≤ n := by omega
  have aux {z} (hz : Valid n m z) (hz' : z x = i) :
      Valid x i (left z x) ∧ Valid y j (right z x) := by
    have l := hz.left x
    have r := hz.right hx
    rw [hz'] at l
    rw [show n-x=y by omega, show m-z x=j by omega] at r
    exact ⟨l,r⟩
  refine ⟨followedBy (relabel (fun t => min t x) id P)
                     (relabel (fun t => x+t) (fun v => v-i) Q), ?_, ?_⟩
  · intro z w hz hw cz cw hs
    have ez := (h z hz cz).1
    have ew := (h w hw cw).1
    obtain ⟨hzl,hzr⟩ := aux hz ez
    obtain ⟨hwl,hwr⟩ := aux hw ew
    obtain ⟨hl,hr⟩ := same_followedBy _ _ _ _ hs
    apply ext_sides hz hw (ez.trans ew.symm)
    · exact hP _ _ hzl hwl (h z hz cz).2.1 (h w hw cw).2.1 (same_relabel _ _ _ _ _ hl)
    · apply hQ _ _ hzr hwr trivial trivial
      unfold right
      rw [ez,ew]
      exact same_relabel _ _ _ _ _ hr
  · intro z hz cz
    obtain ⟨ez,hD,hcost⟩ := h z hz cz
    obtain ⟨hzl,hzr⟩ := aux hz ez
    have c1 := cP _ hzl hD
    have c2 := cQ _ hzr trivial
    rw [cost_followedBy,cost_relabel,cost_relabel]
    change d + (cost P (left z x) + cost Q (fun t => z (x+t)-i)) ≤ b z
    rw [show (fun t => z (x+t)-i) = right z x by unfold right; rw [ez]]
    omega

theorem mono (L : Plan n m f) (h : ∀ z, Valid n m z → f z ≤ g z) : Plan n m g := by
  obtain ⟨P,hP,cP⟩ := L
  exact ⟨P,hP,fun z hz cz => Nat.le_trans (cP z hz cz) (h z hz)⟩

theorem empty (n : Nat) : Plan n 0 (flat 0) :=
  build (solve_zero n) (by intros; simp [cost, flat])

theorem reg (a b j n : Nat) (hn : n ≤ b*2^a) :
    Plan n j (flat (a*j+(b-1))) :=
  build (solve_regular hn) (fun _ hz => cost_regular hn hz)

def rev (n m : Nat) (z : Counts) : Counts := fun i => m-z (n-i)

theorem vrev {z : Counts} (hz : Valid n m z) : Valid n m (rev n m z) where
  zero := by simp [rev,hz.last (Nat.le_refl n)]
  mono := by
    intro i j h
    exact Nat.sub_le_sub_left (hz.mono (Nat.sub_le_sub_left h n)) m
  last := by intro i hi; simp [rev, Nat.sub_eq_zero_of_le hi, hz.zero]

theorem rev_rev {z : Counts} (hz : Valid n m z) : rev n m (rev n m z) = z := by
  funext i
  unfold rev
  by_cases hi : i ≤ n
  · rw [show n-(n-i)=i by omega]
    have := hz.le i
    omega
  · rw [show n-i=0 by omega,Nat.sub_zero,hz.last (Nat.le_refl n), hz.last (show n≤i by omega)]
    omega

theorem mirror (L : Plan n m f) : Plan n m (fun z => f (rev n m z)) := by
  obtain ⟨P,hP,cP⟩ := L
  refine build (P := relabel (fun i => n-i) (fun j => m-j) P) ?_ ?_
  · intro z w hz hw hs
    have e := hP _ _ (vrev hz) (vrev hw) trivial trivial (same_relabel _ _ _ _ _ hs)
    exact (rev_rev hz).symm.trans ((congrArg (rev n m) e).trans (rev_rev hw))
  · intro z hz
    rw [cost_relabel]
    change cost P (rev n m z) ≤ f (rev n m z)
    have h := cP _ (vrev hz) trivial
    rw [Nat.zero_add] at h
    exact h

theorem merge (L : Plan x i f) (R : Plan y j g) (hn : x+y=n) (hm : i+j=m)
    (h : ∀ z, Valid n m z → C z →
      z x = i ∧ d+f (left z x)+g (right z x) ≤ b z) : Under n m C d b :=
  mergeUnder L R hn hm (fun z hz cz => ⟨(h z hz cz).1, trivial,(h z hz cz).2⟩)

end PQ.Adaptive.FourAux
