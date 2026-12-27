module
public import Solution.PQ.Adaptive.Main

@[expose] public section

/-! Exact deterministic depth. The adversary keeps one closed interval per
rank. Adjacent intervals may share a site. A strict prefix cut can split
at most one of them. No cap or restriction on cuts is assumed for the
lower bound. -/

namespace PQ.Depth

open PQ.Adaptive

/-- An algorithm cannot return different multisets after the same transcript. -/
def Identifies (n m : Nat) (P : Policy) : Prop :=
  ∀ y w : List Nat, y.length = m → (∀ x ∈ y, x < n) →
    w.length = m → (∀ x ∈ w, x < n) →
    transcript P (counts y) = transcript P (counts w) → counts y = counts w

/-- Attainable worst-case depth with genuine interior queries only. -/
def Feasible (n m d : Nat) : Prop :=
  ∃ P : Policy, Internal n P ∧ Identifies n m P ∧
    ∀ y : List Nat, y.length = m → (∀ x ∈ y, x < n) → cost P (counts y) ≤ d

namespace Adversary

/-- At level k+1 an interval has 2^k+1 possible sites. -/
def width : Nat → Nat
  | 0 => 0
  | k+1 => 2^k

private theorem twice (k : Nat) : 2*width k ≤ width (k+1) := by
  cases k with
  | zero => decide
  | succ k => simp only [width, Nat.pow_succ 2 k, Nat.mul_comm (2^k) 2, Nat.le_refl]

structure Cell where
  lo : Nat
  level : Nat

def Cell.hi (c : Cell) := c.lo + width c.level

def potential : List Cell → Nat
  | [] => 0
  | c :: cs => c.level + potential cs

/-- The right endpoint of a cell is a lower bound for every later cell. -/
def Fits (l r : Nat) : List Cell → Prop
  | [] => l ≤ r
  | c :: cs => l ≤ c.lo ∧ Fits c.hi r cs

def Inside : List Cell → List Nat → Prop
  | [], [] => True
  | c :: cs, x :: xs => c.lo ≤ x ∧ x ≤ c.hi ∧ Inside cs xs
  | _, _ => False

variable {l r p : Nat} {cs : List Cell} {xs : List Nat}

private theorem lower_start (h : Fits l r cs) (hp : p ≤ l) : Fits p r cs := by
  cases cs with
  | nil => exact Nat.le_trans hp h
  | cons c cs => exact ⟨Nat.le_trans hp h.1, h.2⟩

private theorem nonempty (cs : List Cell) : Inside cs (cs.map Cell.lo) := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨Nat.le_refl _, Nat.le_add_right _ _, ih⟩

private theorem bounds (h : Fits l r cs) : l ≤ r := by
  induction cs generalizing l with
  | nil => exact h
  | cons c cs ih =>
    exact Nat.le_trans h.1 (Nat.le_trans (Nat.le_add_right _ _) (ih h.2))

private theorem legal (h : Fits l r cs) (g : Inside cs xs) :
    xs.length = cs.length ∧ ∀ x ∈ xs, l ≤ x ∧ x ≤ r := by
  induction cs generalizing l xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => contradiction
  | cons c cs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨hl,hr,hg⟩ := g
      obtain ⟨he,hall⟩ := ih h.2 hg
      refine ⟨by simp [he], ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with e|e
      · subst v
        exact ⟨Nat.le_trans h.1 hl, Nat.le_trans hr (bounds h.2)⟩
      · obtain ⟨ha,hb⟩ := hall v e
        exact ⟨Nat.le_trans h.1 (Nat.le_trans hl (Nat.le_trans hr ha)), hb⟩

private theorem count_head (x p : Nat) (xs : List Nat) :
    counts (x::xs) p = counts xs p + (if x < p then 1 else 0) := by
  by_cases h : x < p <;> simp [counts, h]

private theorem empty_before (h : Fits l r cs) (g : Inside cs xs) (hp : p ≤ l) :
    counts xs p = 0 := by
  have hall := (legal h g).2
  clear h g
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := (hall x (by simp)).1
    rw [count_head, ih (fun v hv => hall v (by simp [hv])), ite_eq_right (by omega)]

/-- A positive potential leaves at least two distinct count functions. -/
private theorem ambiguous (cs : List Cell) (hd : 0 < potential cs) :
    ∃ xs ys p, Inside cs xs ∧ Inside cs ys ∧ counts xs p ≠ counts ys p := by
  induction cs with
  | nil => simp [potential] at hd
  | cons c cs ih =>
    by_cases e : c.level = 0
    · rw [potential,e,Nat.zero_add] at hd
      obtain ⟨xs,ys,p,hx,hy,hn⟩ := ih hd
      refine ⟨c.lo::xs,c.lo::ys,p,⟨Nat.le_refl _,Nat.le_add_right _ _,hx⟩,
        ⟨Nat.le_refl _,Nat.le_add_right _ _,hy⟩,?_⟩
      rw [count_head, count_head]
      exact fun h => hn (Nat.add_right_cancel h)
    · have hd' : c.lo < c.hi := by
        unfold Cell.hi
        cases he : c.level with
        | zero => contradiction
        | succ k => exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
      let tail := cs.map Cell.lo
      refine ⟨c.lo::tail,c.hi::tail,c.hi,
        ⟨Nat.le_refl _,Nat.le_of_lt hd',nonempty _⟩,
        ⟨Nat.le_of_lt hd',Nat.le_refl _,nonempty _⟩,?_⟩
      rw [count_head, count_head, ite_eq_left hd', ite_eq_right (Nat.lt_irrefl _)]
      omega

/-- When the cut splits this cell, keep either its leftmost or rightmost
subinterval of the next lower level. -/
private theorem shrink (c : Cell) (p : Nat) (h1 : c.lo < p) (h2 : p ≤ c.hi) :
    ∃ d : Cell, c.lo ≤ d.lo ∧ d.hi ≤ c.hi ∧ c.level = d.level+1 ∧
      (d.hi < p ∨ p ≤ d.lo) := by
  rcases c with ⟨x,k⟩
  cases k with
  | zero =>
    simp [Cell.hi,width] at h1 h2
    omega
  | succ k =>
    have := twice k
    by_cases h : x+width k < p
    · refine ⟨⟨x,k⟩,Nat.le_refl _,?_,rfl,Or.inl h⟩
      simp only [Cell.hi]
      omega
    · refine ⟨⟨x+width (k+1)-width k,k⟩,?_,?_,rfl,Or.inr ?_⟩ <;>
        simp only [Cell.hi] <;> omega

private theorem answer (p : Nat) (h : Fits l r cs) :
    ∃ ds v, Fits l r ds ∧ potential cs ≤ 1 + potential ds ∧
      ∀ xs, Inside ds xs → Inside cs xs ∧ counts xs p = v := by
  induction cs generalizing l with
  | nil =>
    refine ⟨[],0,h,Nat.le_add_left _ _,fun xs hx =>
      ⟨hx,empty_before (cs := []) (l := p) (r := p) (Nat.le_refl p) hx (Nat.le_refl p)⟩⟩
  | cons c cs ih =>
    by_cases hp : p ≤ c.lo
    · have h' : Fits c.lo r (c::cs) := ⟨Nat.le_refl _,h.2⟩
      exact ⟨c::cs,0,h,Nat.le_add_left _ _,fun xs hx => ⟨hx,empty_before h' hx hp⟩⟩
    by_cases hq : c.hi < p
    · obtain ⟨ds,v,hf,hd,he⟩ := ih h.2
      refine ⟨c::ds,v+1,⟨h.1,hf⟩,by simp only [potential]; omega,?_⟩
      intro xs hx
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨hl,hr,hg⟩ := hx
        obtain ⟨ha,hb⟩ := he xs hg
        refine ⟨⟨hl,hr,ha⟩,?_⟩
        rw [count_head,hb,ite_eq_left (Nat.lt_of_le_of_lt hr hq)]
    · obtain ⟨d,hl,hr,hd,hsep⟩ := shrink c p (by omega) (by omega)
      refine ⟨d::cs,if d.hi < p then 1 else 0,
        ⟨Nat.le_trans h.1 hl,lower_start h.2 hr⟩,
        by simp only [potential]; omega,?_⟩
      intro xs hx
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨ha,hb,hg⟩ := hx
        refine ⟨⟨Nat.le_trans hl ha,Nat.le_trans hb hr,hg⟩,?_⟩
        rw [count_head, empty_before h.2 hg (by omega)]
        split <;> split <;> omega

/-- A branch chosen by the adversary contains an entire smaller box. -/
private theorem force (P : Policy) (h : Fits l r cs)
    (sep : ∀ xs ys, Inside cs xs → Inside cs ys →
      transcript P (counts xs) = transcript P (counts ys) → counts xs = counts ys) :
    ∃ xs, Inside cs xs ∧ potential cs ≤ cost P (counts xs) := by
  induction P generalizing cs with
  | stop =>
    refine ⟨_,nonempty cs,?_⟩
    rw [cost]
    by_cases hd : 0 < potential cs
    · obtain ⟨xs,ys,p,hx,hy,he⟩ := ambiguous cs hd
      exact False.elim (he (congrFun (sep xs ys hx hy rfl) p))
    · omega
  | ask p k ih =>
    obtain ⟨ds,v,hf,hd,he⟩ := answer p h
    have child : ∀ xs ys, Inside ds xs → Inside ds ys →
        transcript (k v) (counts xs) = transcript (k v) (counts ys) →
        counts xs = counts ys := by
      intro xs ys hx hy eq
      apply sep xs ys (he xs hx).1 (he ys hy).1
      rw [transcript,transcript,(he xs hx).2,(he ys hy).2,eq]
    obtain ⟨xs,hx,hc⟩ := ih v hf child
    refine ⟨xs,(he xs hx).1,?_⟩
    rw [cost,(he xs hx).2]
    exact Nat.le_trans hd (Nat.add_le_add_left hc _)

/-- k long intervals followed by a single short interval. -/
private def line (a : Nat) : Nat → Nat → List Cell
  | 0, x => [⟨x,a+1⟩]
  | k+1, x => ⟨x,a+2⟩ :: line a k (x+2*2^a)

private theorem line_length (a k x : Nat) : (line a k x).length = k+1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [line,ih]

private theorem line_potential (a k x : Nat) :
    potential (line a k x) = (a+2)*(k+1)-1 := by
  induction k generalizing x with
  | zero => simp [line,potential]
  | succ k ih =>
    have hp : 0 < (a+2)*(k+1) := Nat.mul_pos (by omega) (by omega)
    rw [line, potential, ih, Nat.mul_succ (a+2) (k+1)]
    change a+2+((a+2)*(k+1)-1) = _
    omega

private theorem line_fits (a k x : Nat) (hw : x+(2*k+1)*2^a ≤ r) :
    Fits x r (line a k x) := by
  induction k generalizing x with
  | zero =>
    simp [line, Fits, Cell.hi, width] at hw ⊢
    exact hw
  | succ k ih =>
    rw [line, Fits]
    refine ⟨Nat.le_refl _,?_⟩
    have e : 2*(k+1)+1=2+(2*k+1) := by omega
    rw [e,Nat.add_mul] at hw
    simp only [Cell.hi,width,Nat.pow_succ 2 a,Nat.mul_comm (2^a) 2]
    exact ih _ (by omega)

theorem rank_box (a m : Nat) (ha : 2 ≤ a) (hm : 2 ≤ m)
    (P : Policy) (hP : Identifies (2*m*2^a-1) m P) :
    ∃ y : List Nat, y.length=m ∧ (∀ x ∈ y, x < 2*m*2^a-1) ∧
      (a+2)*m-1 ≤ cost P (counts y) := by
  cases m with
  | zero => omega
  | succ k =>
    have hp : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) ha
    have hw : 0+(2*k+1)*2^a ≤ 2*(k+1)*2^a-2 := by
      rw [show 2*(k+1)=2*k+1+1 by omega,Nat.succ_mul (2*k+1)]
      omega
    have hf := line_fits a k 0 hw
    have admissible (xs : List Nat) (hx : Inside (line a k 0) xs) :
        xs.length=k+1 ∧ ∀ x ∈ xs, x < 2*(k+1)*2^a-1 := by
      have hl := legal hf hx
      refine ⟨hl.1.trans (line_length _ _ _),?_⟩
      intro x h
      have := (hl.2 x h).2
      have big : 4 ≤ 2*(k+1)*2^a :=
        Nat.le_trans hp (Nat.le_mul_of_pos_left _ (by omega))
      omega
    have sep := fun xs ys hx hy =>
      hP xs ys (admissible xs hx).1 (admissible xs hx).2
        (admissible ys hy).1 (admissible ys hy).2
    obtain ⟨xs,hx,hc⟩ := force P hf sep
    rw [line_potential] at hc
    exact ⟨xs,(admissible xs hx).1,(admissible xs hx).2,hc⟩

end Adversary

theorem lower (a m : Nat) (ha : 2 ≤ a) (hm : 2 ≤ m)
    (P : Policy) (hP : Identifies (2*m*2^a-1) m P) :
    ∃ y : List Nat, y.length=m ∧ (∀ x ∈ y, x < 2*m*2^a-1) ∧
      (a+2)*m-1 ≤ cost P (counts y) :=
  Adversary.rank_box a m ha hm P hP

/-- A hard cap d is feasible exactly when it reaches the stated depth. -/
theorem optimal_depth (a m d : Nat) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    Feasible (2*m*2^a-1) m d ↔ (a+2)*m-1 ≤ d := by
  constructor
  · rintro ⟨P,_,hP,hcap⟩
    obtain ⟨y,hy,hx,hc⟩ := lower a m ha hm P hP
    exact Nat.le_trans hc (hcap y hy hx)
  · intro hd
    obtain ⟨L,hL,_,ps,hp,hw⟩ := adaptive a m ha hm
    refine ⟨ps 0,hp 0 hL,?_,?_⟩
    · intro y w hy hx hw' hwx he
      have ey := ((hw y hy hx).1 0 hL).1
      have ew := ((hw w hw' hwx).1 0 hL).1
      rw [he] at ey
      exact ey.symm.trans ew
    · intro y hy hx
      exact Nat.le_trans ((hw y hy hx).1 0 hL).2 hd


end PQ.Depth
