module
public import Solution.PQ.Adaptive.Core
public import Solution.PQ.Adaptive.Two15
public import Solution.PQ.Adaptive.Two31

@[expose] public section

namespace PQ.Adaptive
namespace TwoCert

private theorem boundary (f : Nat → Nat) (p n : Nat)
    (hz : f 0 < p) (hn : p ≤ f n) :
    ∃ x, x < n ∧ f x < p ∧ p ≤ f (x+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : p ≤ f n
    · obtain ⟨x, hx, a, b⟩ := ih h
      exact ⟨x, by omega, a, b⟩
    · exact ⟨n, by omega, by omega, hn⟩

theorem asPair {z n} (hz : Valid n 2 z) :
    ∃ x y, x ≤ y ∧ y < n ∧ z = reply x y := by
  have hn := hz.last (Nat.le_refl n)
  obtain ⟨x, _, hx, hx'⟩ := boundary z 1 n (by rw [hz.zero]; decide) (by omega)
  obtain ⟨y, hy, hy', hy''⟩ := boundary z 2 n (by rw [hz.zero]; decide) (by omega)
  have hxy : x ≤ y := by
    by_cases h : x ≤ y
    · exact h
    have := hz.mono (show y+1 ≤ x by omega)
    omega
  refine ⟨x,y,hxy,hy,?_⟩
  funext p
  unfold reply
  split
  · rename_i h
    have := hz.mono h
    omega
  · rename_i h
    have := hz.mono (show x+1 ≤ p by omega)
    split
    · rename_i hp
      have := hz.mono hp
      omega
    · have := hz.mono (show y+1 ≤ p by omega)
      have := hz.le p
      omega

def compile : Tree → Policy
  | .tip _ _ => .stop
  | .cut p l c r => .ask p fun b => match b with
    | 0 => compile l
    | 1 => compile c
    | _ => compile r

theorem play_cost (z : Nat → Nat) (t : Tree) : (play z t).d = cost (compile t) z := by
  induction t with
  | tip => rfl
  | cut p l c r il ic ir =>
    simp only [play, compile, cost]
    cases z p with
    | zero => exact congrArg Nat.succ il |>.trans (Nat.add_comm _ 1)
    | succ a =>
      cases a
      · exact congrArg Nat.succ ic |>.trans (Nat.add_comm _ 1)
      · exact congrArg Nat.succ ir |>.trans (Nat.add_comm _ 1)

theorem play_same (z w : Nat → Nat) (t : Tree) (hs : Same (compile t) z w) :
    play z t = play w t := by
  induction t with
  | tip => rfl
  | cut p l c r il ic ir =>
    simp only [compile, Same] at hs
    obtain ⟨he,hr⟩ := hs
    simp only [play, ← he]
    cases h : z p with
    | zero => rw [h] at hr; exact congrArg bump (il hr)
    | succ i =>
      rw [h] at hr
      cases i
      · exact congrArg bump (ic hr)
      · exact congrArg bump (ir hr)

private theorem check_row {ts : Nat → Tree} {x y F L B : Nat}
    (h : row ts x y F L B = true) :
    (∀ i < L, (play (reply x y) (ts i)).x = x ∧
      (play (reply x y) (ts i)).y = y ∧ cost (compile (ts i)) (reply x y) ≤ F) ∧
      total L (fun j => compile (ts j)) (reply x y) ≤ B := by
  induction L generalizing B with
  | zero => exact ⟨by intro i hi; omega, Nat.zero_le B⟩
  | succ L ih =>
    simp only [row, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hx,hy⟩,hf⟩,hb⟩,hr⟩ := h
    obtain ⟨hs,ht⟩ := ih hr
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
      · subst i
        exact ⟨hx,hy,by rw [← play_cost]; exact hf⟩
      · exact hs _ h
    · rw [total, ← play_cost]
      omega

theorem accepted_win {ts : Nat → Tree} {n L F B A : Nat}
    (h : accept ts n L F B = true) (hb : B + A ≤ L * F) :
    Win n 2 F L A (fun i => compile (ts i)) := by
  constructor
  · intro i hi z w hz hw hs
    obtain ⟨x,y,hx,hy,rfl⟩ := asPair hz
    obtain ⟨a,b,ha,hb,rfl⟩ := asPair hw
    obtain ⟨x1,y1,_⟩ := (check_row (accept_spec h hx hy)).1 i hi
    obtain ⟨x2,y2,_⟩ := (check_row (accept_spec h ha hb)).1 i hi
    have he := play_same _ _ (ts i) hs
    rw [he] at x1 y1
    rw [← x1, ← y1, x2, y2]
  · intro i hi z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := asPair hz
    exact ((check_row (accept_spec h hx hy)).1 i hi).2.2
  · intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := asPair hz
    have ht := (check_row (accept_spec h hx hy)).2
    exact Nat.le_trans (Nat.add_le_add_right ht A) hb

end TwoCert

theorem twoSmall : ∃ ps, Win 15 2 7 6 2 ps :=
  ⟨_, TwoCert.accepted_win TwoCert.accepted15 (by decide)⟩
theorem twoMedium : ∃ ps, Win 31 2 9 4 1 ps :=
  ⟨_, TwoCert.accepted_win TwoCert.accepted31 (by decide)⟩

end PQ.Adaptive
