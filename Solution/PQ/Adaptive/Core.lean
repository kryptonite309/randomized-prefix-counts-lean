module
public import Std

@[expose] public section

/-! Prefix-count decision trees. All questions, including repeated or endpoint
questions, are charged. Answers at or above the right endpoint are the known
total. A successful tree separates the possible count functions. -/

namespace PQ.Adaptive

structure Valid (n m : Nat) (z : Nat → Nat) : Prop where
  zero : z 0 = 0
  mono : ∀ {p q : Nat}, p ≤ q → z p ≤ z q
  last : ∀ {p : Nat}, n ≤ p → z p = m

variable {n m p q : Nat} {z w : Nat → Nat}

theorem Valid.le (h : Valid n m z) (p : Nat) : z p ≤ m := by
  rw [← h.last (Nat.le_max_left n p)]
  exact h.mono (Nat.le_max_right _ _)

theorem Valid.pad (h : Valid n m z) (hp : n ≤ p) : Valid p m z :=
  ⟨h.zero, h.mono, fun hq => h.last (Nat.le_trans hp hq)⟩

def left (z : Nat → Nat) (p : Nat) : Nat → Nat := fun i => z (min i p)
def right (z : Nat → Nat) (p : Nat) : Nat → Nat := fun i => z (p+i) - z p

theorem Valid.left (h : Valid n m z) (p : Nat) : Valid p (z p) (left z p) where
  zero := by simpa [PQ.Adaptive.left] using h.zero
  mono := by
    intro i j hij
    apply h.mono
    omega
  last := by intro i hi; simp [PQ.Adaptive.left, Nat.min_eq_right hi]

theorem Valid.right (h : Valid n m z) (hp : p ≤ n) :
    Valid (n-p) (m-z p) (right z p) where
  zero := by simp [PQ.Adaptive.right]
  mono := by
    intro i j hij
    exact Nat.sub_le_sub_right (h.mono (Nat.add_le_add_left hij p)) _
  last := by
    intro i hi
    simp only [PQ.Adaptive.right, h.last (p := p+i) (by omega)]

inductive Policy where
  | stop
  | ask (p : Nat) (next : Nat → Policy)

def cost : Policy → (Nat → Nat) → Nat
  | .stop, _ => 0
  | .ask p k, z => 1 + cost (k (z p)) z

/-- The full public query transcript. -/
def transcript : Policy → (Nat → Nat) → List (Nat × Nat)
  | .stop, _ => []
  | .ask p k, f => (p, f p) :: transcript (k (f p)) f

def Same : Policy → (Nat → Nat) → (Nat → Nat) → Prop
  | .stop, _, _ => True
  | .ask p k, z, w => z p = w p ∧ Same (k (z p)) z w

def Solves (n m : Nat) (P : Policy) : Prop :=
  ∀ z w, Valid n m z → Valid n m w → Same P z w → z = w

def total : Nat → (Nat → Policy) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | L+1, ps, z => total L ps z + cost (ps L) z

structure Win (n m F L A : Nat) (ps : Nat → Policy) : Prop where
  solves : ∀ i, i < L → Solves n m (ps i)
  cap : ∀ i, i < L → ∀ z, Valid n m z → cost (ps i) z ≤ F
  save : ∀ z, Valid n m z → total L ps z + A ≤ L * F

theorem Solves.pad {P : Policy} (h : Solves n m P) (hp : p ≤ n) :
    Solves p m P :=
  fun z w hz hw => h z w (hz.pad hp) (hw.pad hp)

theorem solve_zero (n : Nat) : Solves n 0 .stop := by
  intro z w hz hw _
  funext i
  have := hz.le i
  have := hw.le i
  omega

theorem solve_one (m : Nat) : Solves 1 m .stop := by
  intro z w hz hw _
  funext i
  cases i with
  | zero => rw [hz.zero, hw.zero]
  | succ i => rw [hz.last (Nat.succ_pos _), hw.last (Nat.succ_pos _)]

/-- Translate a local cut and its answer to the global coordinate system. -/
def relabel (ix f : Nat → Nat) : Policy → Policy
  | .stop => .stop
  | .ask p k => .ask (ix p) (fun b => relabel ix f (k (f b)))

theorem cost_relabel (ix f : Nat → Nat) (P : Policy) (z : Nat → Nat) :
    cost (relabel ix f P) z = cost P (fun i => f (z (ix i))) := by
  induction P with
  | stop => rfl
  | ask p k ih => simp only [relabel, cost, ih]

theorem same_relabel (ix f : Nat → Nat) (P : Policy) (z w : Nat → Nat)
    (h : Same (relabel ix f P) z w) :
    Same P (fun i => f (z (ix i))) (fun i => f (w (ix i))) := by
  induction P with
  | stop => trivial
  | ask p k ih =>
    simp only [relabel, Same] at h ⊢
    exact ⟨congrArg f h.1, ih _ h.2⟩

def followedBy : Policy → Policy → Policy
  | .stop, B => B
  | .ask p k, B => .ask p (fun b => followedBy (k b) B)

theorem cost_followedBy (A B : Policy) (z : Nat → Nat) :
    cost (followedBy A B) z = cost A z + cost B z := by
  induction A with
  | stop => simp [followedBy, cost]
  | ask p k ih => simp only [followedBy, cost, ih, Nat.add_assoc]

theorem same_followedBy (A B : Policy) (z w : Nat → Nat)
    (h : Same (followedBy A B) z w) : Same A z w ∧ Same B z w := by
  induction A with
  | stop => exact ⟨trivial, h⟩
  | ask p k ih =>
    simp only [followedBy, Same] at h ⊢
    have h' := ih _ h.2
    exact ⟨⟨h.1,h'.1⟩, h'.2⟩

def branch (p : Nat) (l r : Nat → Policy) : Policy :=
  .ask p fun j => followedBy (relabel (fun i => min i p) id (l j))
    (relabel (fun i => p+i) (fun v => v-j) (r j))

theorem cost_branch (p : Nat) (l r : Nat → Policy) (z : Nat → Nat) :
    cost (branch p l r) z =
      1 + cost (l (z p)) (left z p) + cost (r (z p)) (right z p) := by
  simp only [branch, cost, cost_followedBy, cost_relabel, Nat.add_assoc]
  rfl

theorem same_branch (p : Nat) (l r : Nat → Policy) (z w : Nat → Nat)
    (h : Same (branch p l r) z w) :
    z p = w p ∧ Same (l (z p)) (left z p) (left w p) ∧
      Same (r (z p)) (right z p) (right w p) := by
  simp only [branch, Same] at h
  obtain ⟨hl, hr⟩ := same_followedBy _ _ _ _ h.2
  have hR := same_relabel _ _ _ _ _ hr
  refine ⟨h.1, same_relabel _ _ _ _ _ hl, ?_⟩
  unfold right
  rw [← h.1]
  exact hR

theorem ext_sides (hz : Valid n m z) (hw : Valid n m w) (hp : z p = w p)
    (hl : left z p = left w p) (hr : right z p = right w p) : z = w := by
  funext i
  by_cases hi : i ≤ p
  · simpa [left, Nat.min_eq_left hi] using congrFun hl i
  · have he := congrFun hr (i-p)
    simp only [right, Nat.add_sub_of_le (show p ≤ i by omega)] at he
    have := hz.mono (show p ≤ i by omega)
    have := hw.mono (show p ≤ i by omega)
    omega

theorem solve_branch {l r : Nat → Policy} (hp : p ≤ n)
    (hl : ∀ j, j ≤ m → Solves p j (l j))
    (hr : ∀ j, j ≤ m → Solves (n-p) (m-j) (r j)) :
    Solves n m (branch p l r) := by
  intro z w hz hw hs
  obtain ⟨eq, sl, sr⟩ := same_branch p l r z w hs
  apply ext_sides hz hw eq
  · exact hl (z p) (hz.le p) _ _ (hz.left p) (eq.symm ▸ hw.left p) sl
  · exact hr (z p) (hz.le p) _ _ (hz.right hp) (eq.symm ▸ hw.right hp) sr

end PQ.Adaptive
