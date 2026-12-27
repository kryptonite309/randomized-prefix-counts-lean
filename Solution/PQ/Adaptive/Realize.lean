module
public import Solution.PQ.Adaptive.Core

@[expose] public section

/-! Removing virtual questions and decoding a count function from the
actual replies. No enumeration or access to the input is used by the decoder. -/

namespace PQ.Adaptive

variable {n m L F A : Nat} {z w : Nat → Nat} {P : Policy} {ps : Nat → Policy}

def counts (y : List Nat) (p : Nat) : Nat := (y.filter (· < p)).length

theorem valid_counts (y : List Nat) (hy : y.length = m) (hn : ∀ x ∈ y, x < n) :
    Valid n m (counts y) := by
  subst m
  induction y with
  | nil =>
    constructor <;> intros <;> simp [counts]
  | cons x y ih =>
    have hx := hn x (by simp)
    have h := ih (fun u hu => hn u (by simp [hu]))
    have e (p : Nat) : counts (x::y) p = counts y p + (if x < p then 1 else 0) := by
      by_cases h : x < p <;> simp [counts, h]
    constructor
    · simp [e, h.zero]
    · intro i j hij
      have := h.mono hij
      rw [e,e]
      split <;> split <;> omega
    · intro p hp
      rw [e, h.last hp, List.length_cons, ite_eq_left (Nat.lt_of_lt_of_le hx hp)]

/-- Internal questions are genuine cuts, even on unreachable branches. -/
def Internal (n : Nat) : Policy → Prop
  | .stop => True
  | .ask p k => 0 < p ∧ p < n ∧ ∀ b, Internal n (k b)

def trim (n m : Nat) : Policy → Policy
  | .stop => .stop
  | .ask p k =>
    if p=0 then trim n m (k 0)
    else if n ≤ p then trim n m (k m)
    else .ask p (fun b => trim n m (k b))

theorem trim_internal (n m : Nat) (P : Policy) : Internal n (trim n m P) := by
  induction P with
  | stop => trivial
  | ask p k ih =>
    rw [trim]
    split
    · exact ih _
    · split
      · exact ih _
      · exact ⟨by omega, by omega, ih⟩

theorem trim_cost (P : Policy) (hz : Valid n m z) : cost (trim n m P) z ≤ cost P z := by
  induction P with
  | stop => exact Nat.le_refl _
  | ask p k ih =>
    rw [trim, cost]
    split
    · subst p
      rw [hz.zero]
      exact Nat.le_trans (ih 0) (Nat.le_add_left _ _)
    · split
      · rename_i hp
        rw [hz.last hp]
        exact Nat.le_trans (ih _) (Nat.le_add_left _ _)
      · rw [cost]
        exact Nat.add_le_add_left (ih _) 1

theorem trim_same (P : Policy) (hz : Valid n m z) (hw : Valid n m w)
    (hs : Same (trim n m P) z w) : Same P z w := by
  induction P with
  | stop => trivial
  | ask p k ih =>
    rw [trim] at hs
    rw [Same]
    split at hs
    · subst p
      rw [hz.zero, hw.zero]
      exact ⟨rfl, ih 0 hs⟩
    · split at hs
      · rename_i hp
        rw [hz.last hp, hw.last hp]
        exact ⟨rfl, ih _ hs⟩
      · rw [Same] at hs
        exact ⟨hs.1, ih _ hs.2⟩

theorem trim_total (L : Nat) (ps : Nat → Policy) (hz : Valid n m z) :
    total L (fun i => trim n m (ps i)) z ≤ total L ps z := by
  induction L with
  | zero => exact Nat.le_refl _
  | succ L ih =>
    rw [total, total]
    exact Nat.add_le_add ih (trim_cost _ hz)

theorem Win.trimmed (h : Win n m F L A ps) :
    Win n m F L A (fun i => trim n m (ps i)) := by
  constructor
  · intro i hi f g hf hg hs
    exact h.solves _ hi f g hf hg (trim_same _ hf hg hs)
  · intro i hi f hf
    exact Nat.le_trans (trim_cost _ hf) (h.cap _ hi f hf)
  · intro f hf
    exact Nat.le_trans (Nat.add_le_add_right (trim_total _ _ hf) _) (h.save f hf)

/-- The full public query transcript. -/
def transcript : Policy → (Nat → Nat) → List (Nat × Nat)
  | .stop, _ => []
  | .ask p k, f => (p, f p) :: transcript (k (f p)) f

theorem transcript_length (P : Policy) (f : Nat → Nat) :
    (transcript P f).length = cost P f := by
  induction P with
  | stop => rfl
  | ask p k ih => simp only [transcript, cost, List.length_cons, ih, Nat.add_comm _ 1]

theorem transcript_true (P : Policy) (f : Nat → Nat) :
    ∀ v ∈ transcript P f, v.2 = f v.1 := by
  induction P with
  | stop => simp [transcript]
  | ask p k ih =>
    intro v hv
    rw [transcript, List.mem_cons] at hv
    rcases hv with h|h
    · subst v; rfl
    · exact ih _ _ h

theorem same_of_readings (P : Policy) (f g : Nat → Nat)
    (h : ∀ v ∈ transcript P f, v.2 = g v.1) : Same P f g := by
  induction P with
  | stop => trivial
  | ask p k ih =>
    rw [transcript] at h
    rw [Same]
    exact ⟨h (p, f p) (by simp), ih _ fun v hv => h v (by simp [hv])⟩

/-- Largest observed count at a cut at or to the left of p. -/
def estimate : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | v::vs, p => max (if v.1 ≤ p then v.2 else 0) (estimate vs p)

def decode (n m : Nat) (vs : List (Nat × Nat)) (p : Nat) : Nat :=
  if n ≤ p then m else estimate vs p

theorem estimate_mono (vs : List (Nat × Nat)) {p q : Nat} (h : p ≤ q) :
    estimate vs p ≤ estimate vs q := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    rw [estimate, estimate]
    split <;> split <;> omega

theorem estimate_le (hz : Valid n m z) (vs : List (Nat × Nat))
    (h : ∀ v ∈ vs, v.2 = z v.1) (p : Nat) : estimate vs p ≤ z p := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht := ih (fun u hu => h u (by simp [hu]))
    rw [estimate]
    split
    · rename_i hp
      have := hz.mono hp
      omega
    · omega

theorem estimate_ge (vs : List (Nat × Nat)) (v : Nat × Nat) (h : v ∈ vs) :
    v.2 ≤ estimate vs v.1 := by
  induction vs with
  | nil => simp at h
  | cons u us ih =>
    rw [estimate]
    rw [List.mem_cons] at h
    rcases h with e|e
    · subst v
      simp only [Nat.le_refl, ite_true]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem decode_valid (hz : Valid n m z) (P : Policy) :
    Valid n m (decode n m (transcript P z)) := by
  have below := estimate_le hz _ (transcript_true P z)
  constructor
  · unfold decode
    have := below 0
    have := hz.zero
    split
    · rename_i hp
      have := hz.last hp
      omega
    · omega
  · intro p q hp
    unfold decode
    have := hz.le p
    have := below p
    have := estimate_mono (transcript P z) hp
    split <;> split <;> omega
  · intro p hp; simp [decode, hp]

theorem recover (hs : Solves n m P) (hz : Valid n m z) :
    decode n m (transcript P z) = z := by
  symm
  apply hs z _ hz (decode_valid hz P)
  apply same_of_readings
  intro v hv
  have ht := transcript_true P z v hv
  unfold decode
  split
  · exact ht.trans (hz.last (by assumption))
  · have := estimate_ge _ _ hv
    have := estimate_le hz _ (transcript_true P z) v.1
    omega

end PQ.Adaptive
