module
public import Solution.PQ.Adaptive.Core
public import Solution.PQ.Adaptive.TripleTable

@[expose] public section

namespace PQ.Adaptive

namespace TripleCert

private theorem crossing (f : Nat → Nat) (k n : Nat) (h0 : f 0 < k) (hn : k ≤ f n) :
    ∃ i, i < n ∧ f i < k ∧ k ≤ f (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k ≤ f n
    · obtain ⟨i,hi,ha,hb⟩ := ih h
      exact ⟨i, by omega, ha, hb⟩
    · exact ⟨n, Nat.lt_succ_self n, by omega, hn⟩

theorem decompose {f : Nat → Nat} (hf : Valid 23 3 f) :
    ∃ x y z, x ≤ y ∧ y ≤ z ∧ z < 23 ∧ f = triple x y z := by
  have hend := hf.last (Nat.le_refl 23)
  obtain ⟨x,_,hx,hx'⟩ := crossing f 1 23 (by rw [hf.zero]; decide) (by omega)
  obtain ⟨y,_,hy,hy'⟩ := crossing f 2 23 (by rw [hf.zero]; decide) (by omega)
  obtain ⟨z,hz0,hz,hz'⟩ := crossing f 3 23 (by rw [hf.zero]; decide) (by omega)
  have hxy : x ≤ y := by
    by_cases h : x ≤ y
    · exact h
    have := hf.mono (show y+1 ≤ x by omega)
    omega
  have hyz : y ≤ z := by
    by_cases h : y ≤ z
    · exact h
    have := hf.mono (show z+1 ≤ y by omega)
    omega
  refine ⟨x,y,z,hxy,hyz,hz0,?_⟩
  funext p
  unfold triple
  split
  · rename_i h
    have := hf.mono h
    omega
  · have := hf.mono (show x+1 ≤ p by omega)
    split
    · rename_i h
      have := hf.mono h
      omega
    · have := hf.mono (show y+1 ≤ p by omega)
      split
      · rename_i h
        have := hf.mono h
        omega
      · have := hf.mono (show z+1 ≤ p by omega)
        have := hf.le p
        omega

def compile : T → Policy
  | .tip _ => .stop
  | .cut p a b c d => .ask p fun i => match i with
    | 0 => compile a
    | 1 => compile b
    | 2 => compile c
    | _ => compile d

theorem depth (f : Nat → Nat) (t : T) : (play f t).2 = cost (compile t) f := by
  induction t with
  | tip => rfl
  | cut p a b c d ia ib ic id =>
    simp only [play, compile, inc, cost]
    rcases f p with _|(_|(_|j))
    · exact (congrArg Nat.succ ia).trans (Nat.add_comm _ 1)
    · exact (congrArg Nat.succ ib).trans (Nat.add_comm _ 1)
    · exact (congrArg Nat.succ ic).trans (Nat.add_comm _ 1)
    · exact (congrArg Nat.succ id).trans (Nat.add_comm _ 1)

theorem output (f g : Nat → Nat) (t : T) (hs : Same (compile t) f g) :
    play f t = play g t := by
  induction t with
  | tip => rfl
  | cut p a b c d ia ib ic id =>
    simp only [compile, Same] at hs
    obtain ⟨he,hr⟩ := hs
    simp only [play, ← he]
    rcases h : f p with _|(_|(_|j)) <;> rw [h] at hr
    · exact congrArg inc (ia hr)
    · exact congrArg inc (ib hr)
    · exact congrArg inc (ic hr)
    · exact congrArg inc (id hr)

theorem verified {x y z : Nat} (hx : x ≤ y) (hy : y ≤ z) (hz : z < 23) :
    check table x y z 5 53 = true :=
  allUnder_spec _ _ (allUnder_spec _ _ (allUnder_spec _ 23 validated z hz)
      y (Nat.lt_succ_of_le hy)) x (Nat.lt_succ_of_le hx)

theorem results {ts : Nat → T} {x y z L B : Nat}
    (h : check ts x y z L B = true) :
    (∀ i, i < L → (play (triple x y z) (ts i)).1 = enc x y z ∧
      cost (compile (ts i)) (triple x y z) ≤ 11) ∧
      total L (fun j => compile (ts j)) (triple x y z) ≤ B := by
  induction L generalizing B with
  | zero => exact ⟨by intro i hi; omega, Nat.zero_le B⟩
  | succ L ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv,hf⟩,hb⟩,hr⟩ := h
    obtain ⟨hs,ht⟩ := ih hr
    constructor
    · intro i hi
      by_cases e : i = L
      · subst i; exact ⟨hv, by rw [← depth]; exact hf⟩
      · exact hs i (by omega)
    · rw [total, ← depth]
      omega

theorem won : Win 23 3 11 5 2 (fun i => compile (table i)) := by
  constructor
  · intro i hi f g hf hg hs
    obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := decompose hf
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := decompose hg
    have e := output _ _ (table i) hs
    have el := ((results (verified hx hy hz)).1 i hi).1
    have er := ((results (verified ha hb hc)).1 i hi).1
    rw [e, er] at el
    unfold enc at el
    have ex : x=a := by omega
    have ey : y=b := by omega
    have ez : z=c := by omega
    rw [ex,ey,ez]
  · intro i hi f hf
    obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := decompose hf
    exact ((results (verified hx hy hz)).1 i hi).2
  · intro f hf
    obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := decompose hf
    exact Nat.add_le_add_right (results (verified hx hy hz)).2 2

end TripleCert

theorem threeSmall : ∃ ps, Win 23 3 11 5 2 ps := ⟨_, TripleCert.won⟩

end PQ.Adaptive
