module
public import Solution.PQ.Adaptive.Bundle
public import Solution.PQ.Adaptive.TripleSmall
public import Solution.PQ.Adaptive.Two

@[expose] public section

/-! Six equally likely labels suffice for all large counts. Start at
7, 8, or 9 reference ranks and prepend a six-block triple at each step. -/

namespace PQ.Adaptive

def capDepth (a m : Nat) := (a+2)*m-1

/-- The savings A over L labels pay the fixed-tree correction and the
claimed linear gap. No quotient on naturals is used. -/
def Enough (a m L A : Nat) :=
  55*L*(m-1) + 4*m*L*(m*2^a-1) ≤ 55*(m*2^a-1)*A

variable {a m L A : Nat}

theorem budget_eq (a m : Nat) : budget a m m = capDepth a m := by
  unfold budget capDepth
  rw [Nat.add_mul]

theorem pow4 (ha : 2 ≤ a) : 4 ≤ 2^a :=
  Nat.pow_le_pow_right (by decide : 0 < 2) ha

theorem pow8 (ha : 3 ≤ a) : 8 ≤ 2^a :=
  Nat.pow_le_pow_right (by decide : 0 < 2) ha

theorem enough_many (ha : 2 ≤ a) (h : 48*m+165 ≤ 110*A) : Enough a m 6 A := by
  have s := Nat.mul_le_mul_left m (pow4 ha)
  have base : 4*(m-1) ≤ m*2^a-1 := by omega
  have mult := Nat.mul_le_mul_right (m*2^a-1) h
  rw [Nat.add_mul, Nat.mul_assoc 48, Nat.mul_assoc 110, Nat.mul_comm A] at mult
  unfold Enough
  rw [show 4*m*6 = 24*m by omega, Nat.mul_assoc 24, Nat.mul_assoc 55 (m*2^a-1)]
  omega

theorem short2 (ha : 2 ≤ a) : Bundle a (sites a 2) 2 1 := by
  apply bundle_of_win (Nat.sub_le _ _) (by decide) (by decide)
  obtain ⟨ps,hw⟩ := twoFive a ha
  rw [show budget a 2 2 = 2*a+3 by unfold budget; omega]
  exact hw.extend (by decide) (by decide)

theorem short2_small : Bundle 2 (sites 2 2) 2 2 :=
  bundle_of_win (Nat.sub_le _ _) (by decide) (by decide) twoSmall

theorem short4 (ha : 2 ≤ a)
    (four : ∃ ps, Win (8*2^a-1) 4 (4*a+7) 6 3 ps) :
    Bundle a (sites a 4) 4 3 := by
  apply bundle_of_win (Nat.sub_le _ _) (by decide) (by decide)
  rw [show budget a 4 4 = 4*a+7 by unfold budget; omega]
  exact four

theorem many (ha : 2 ≤ a) (h4 : Bundle a (sites a 4) 4 3) (hm : 7 ≤ m) :
    ∃ A, Bundle a (sites a m) m A ∧ 48*m+165 ≤ 110*A := by
  have ha' : 1 ≤ a := by omega
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases (show m=7 ∨ m=8 ∨ m=9 ∨ 10 ≤ m by omega) with h|h|h|h
    · subst m
      exact ⟨5, h4.addThree ha' (by decide), by decide⟩
    · subst m
      exact ⟨5, ((short2 ha).addThree ha' (by decide)).addThree ha' (by decide), by decide⟩
    · subst m
      exact ⟨6, ((short3 a ha').addThree ha' (by decide)).addThree ha' (by decide), by decide⟩
    · obtain ⟨A,H,hA⟩ := ih (m-3) (by omega) (by omega)
      have S := H.addThree ha' (by omega)
      rw [Nat.sub_add_cancel (show 3 ≤ m by omega)] at S
      exact ⟨A+2, S, by omega⟩

def Meets (a m : Nat) : Prop :=
  ∃ L A, 0 < L ∧ L ≤ 6 ∧ Enough a m L A ∧
    ∃ ps, Win (sites a m) m (capDepth a m) L A ps

theorem using_bundle (h : Bundle a (sites a m) m A) (hA : Enough a m 6 A) :
    Meets a m := by
  refine ⟨6,A,by decide,by decide,hA,?_⟩
  rw [← budget_eq]
  exact h.exact

theorem small2 (ha : 2 ≤ a) : Meets a 2 := by
  rcases (show a=2 ∨ a=3 ∨ 4 ≤ a by omega) with h|h|h
  · subst a
    exact ⟨6,2,by decide,by decide,by unfold Enough; decide,twoSmall⟩
  · subst a
    exact ⟨4,1,by decide,by decide,by unfold Enough; decide,twoMedium⟩
  · have : 16 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) h
    refine ⟨5,1,by decide,by decide,by unfold Enough; omega,?_⟩
    rw [show capDepth a 2 = 2*a+3 by unfold capDepth; omega]
    exact twoLarge a h

theorem small3 (ha : 2 ≤ a) : Meets a 3 := by
  rcases Nat.eq_or_lt_of_le ha with h|h
  · subst a
    exact ⟨5,2,by decide,by decide,by unfold Enough; decide,threeSmall⟩
  · have := pow8 h
    apply using_bundle (short3 a (by omega))
    unfold Enough
    omega

theorem small5 (ha : 2 ≤ a) : Meets a 5 := by
  rcases Nat.eq_or_lt_of_le ha with h|h
  · subst a
    exact using_bundle (short2_small.addThree (by decide) (by decide)) (by unfold Enough; decide)
  · have := pow8 h
    apply using_bundle ((short2 ha).addThree (by omega) (by decide))
    unfold Enough
    omega

theorem combine (ha : 2 ≤ a) (hm : 2 ≤ m)
    (four : ∃ ps, Win (8*2^a-1) 4 (4*a+7) 6 3 ps) :
    Meets a m := by
  have h4 := short4 ha four
  have hp := pow4 ha
  rcases (show m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ 7 ≤ m by omega) with h|h|h|h|h|h
  · subst m; exact small2 ha
  · subst m; exact small3 ha
  · subst m; apply using_bundle h4; unfold Enough; omega
  · subst m; exact small5 ha
  · subst m
    apply using_bundle ((short3 a (by omega)).addThree (by omega) (by decide))
    unfold Enough
    omega
  · obtain ⟨A,H,hA⟩ := many ha h4 h
    exact using_bundle H (enough_many ha hA)

end PQ.Adaptive
