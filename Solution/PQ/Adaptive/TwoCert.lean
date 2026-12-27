module
public import Std

@[expose] public section

/- Finite certificates for two units. The leaves carry the claimed sorted
   pair. The kernel checks both output coordinates, per-run cap, and total
   budget on every pair. Leaf labels are auxiliary proof data only. -/
namespace PQ.Adaptive.TwoCert

inductive Tree where
  | tip (x y : Nat)
  | cut (p : Nat) (l c r : Tree)

structure Result where
  x : Nat
  y : Nat
  d : Nat

def bump (r : Result) : Result := ⟨r.x, r.y, r.d+1⟩

def reply (x y p : Nat) : Nat :=
  if p ≤ x then 0 else if p ≤ y then 1 else 2

def play (z : Nat → Nat) : Tree → Result
  | .tip x y => ⟨x,y,0⟩
  | .cut p l c r => bump (match z p with
    | 0 => play z l
    | 1 => play z c
    | _ => play z r)

def row (ts : Nat → Tree) (x y F : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | L+1, B =>
    let a := play (reply x y) (ts L)
    (a.x == x) && (a.y == y) && decide (a.d ≤ F) &&
      decide (a.d ≤ B) && row ts x y F L (B-a.d)

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => every f i && f i

def accept (ts : Nat → Tree) (n L F B : Nat) : Bool :=
  every (fun y => every (fun x => row ts x y F L B) (y+1)) n

theorem every_spec (f : Nat → Bool) (n : Nat)
    (h : every f n = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
    · exact eq.symm ▸ h.2
    · exact ih h.1 i lt

theorem accept_spec {ts : Nat → Tree} {n L F B x y : Nat}
    (h : accept ts n L F B = true) (hx : x ≤ y) (hy : y < n) :
    row ts x y F L B = true :=
  every_spec _ _ (every_spec _ n h y hy) x (Nat.lt_succ_of_le hx)

end PQ.Adaptive.TwoCert
