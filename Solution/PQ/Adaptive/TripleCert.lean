module
public import Std

@[expose] public section

/-! Reflexive verification of three-unit decision trees. The answer of a
leaf encodes the recovered ordered triple in base 23. -/
namespace PQ.Adaptive.TripleCert

inductive T where
  | tip (v : Nat)
  | cut (p : Nat) (r0 r1 r2 r3 : T)

def enc (x y z : Nat) : Nat := x + 23*y + 529*z

def triple (x y z p : Nat) : Nat :=
  if p ≤ x then 0 else if p ≤ y then 1 else if p ≤ z then 2 else 3

def inc (u : Nat × Nat) := (u.1, u.2+1)

def play (f : Nat → Nat) : T → Nat × Nat
  | .tip n => (n,0)
  | .cut p a b c d => inc (match f p with
    | 0 => play f a
    | 1 => play f b
    | 2 => play f c
    | _ => play f d)

def check (ts : Nat → T) (x y z : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | i+1, b =>
    let w := play (triple x y z) (ts i)
    (w.1 == enc x y z) && decide (w.2 ≤ 11) && decide (w.2 ≤ b) &&
      check ts x y z i (b-w.2)

def allUnder (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => allUnder f i && f i

def checkZ (ts : Nat → T) (z : Nat) : Bool :=
  allUnder (fun y => allUnder (fun x => check ts x y z 5 53) (y+1)) (z+1)

theorem allUnder_spec (f : Nat → Bool) (n : Nat) (h : allUnder f n = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allUnder, Bool.and_eq_true] at h
    by_cases eq : i=n
    · exact eq.symm ▸ h.2
    · exact ih h.1 (by omega)

end PQ.Adaptive.TripleCert
