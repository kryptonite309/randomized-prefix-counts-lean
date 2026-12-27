module
public import Solution.PQ.Height

@[expose] public section

/-!
# Height truncation forced by a cap on every input

At level q, the available slots are the roots of subtrees of height
exactly q. We put one unit below each selected slot, selecting enough
slots to meet every ancestor of height strictly greater than q.
A unit placed at maximum depth then pays another q internal nodes.
Repeated sites are permitted in the input.
-/
namespace PrefixCounts.Fixed
namespace Profile

/-- Number of vertices at exactly the specified subtree height. -/
def slots (q : ℕ) : Tree → ℕ
  | .leaf => if q = 0 then 1 else 0
  | .node l r =>
    if max l.height r.height + 1 = q then 1 else slots q l + slots q r

theorem slots_empty (t : Tree) (q : ℕ) (h : t.height < q) : slots q t = 0 := by
  induction t with
  | leaf =>
    rw [Tree.height] at h
    rw [slots, ite_eq_right (by omega)]
  | node l r hl hr =>
    rw [Tree.height] at h
    rw [slots, ite_eq_right (by omega),hl (by omega),hr (by omega)]

theorem slots_one (t : Tree) (q : ℕ) (h : t.height = q) : slots q t = 1 := by
  cases t with
  | leaf =>
    rw [Tree.height] at h
    rw [slots,ite_eq_left h.symm]
  | node l r =>
    rw [Tree.height] at h
    rw [slots,ite_eq_left h]

theorem slots_pos (t : Tree) (q : ℕ) (h : q ≤ t.height) : 0 < slots q t := by
  induction t with
  | leaf =>
    rw [slots_one _ _ (Nat.le_antisymm (Nat.zero_le q) h)]
    decide
  | node l r hl hr =>
    rw [Tree.height] at h
    rw [slots]
    split
    · decide
    · by_cases e : q ≤ l.height
      · have := hl e
        omega
      · have := hr (by omega)
        omega

theorem slots_le (t : Tree) (q : ℕ) : slots (q+1) t ≤ slots q t := by
  induction t with
  | leaf => simp [slots]
  | node l r hl hr =>
    by_cases e : (l.node r).height < q+1
    · rw [slots_empty _ _ e]; omega
    by_cases g : (l.node r).height = q+1
    · rw [slots_one _ _ g]
      exact slots_pos _ _ (by omega)
    rw [Tree.height] at e g
    rw [slots, slots, ite_eq_right g, ite_eq_right (by omega)]
    exact Nat.add_le_add hl hr

private theorem threshold_aux (t : Tree) (m q : ℕ) (h : slots (q+1) t ≤ m) :
    ∃ k, slots (k+1) t ≤ m ∧ (k = 0 ∨ m ≤ slots k t) := by
  induction q with
  | zero => exact ⟨0,h,Or.inl rfl⟩
  | succ q ih =>
    by_cases he : m ≤ slots (q+1) t
    · exact ⟨q+1,h,Or.inr he⟩
    · exact ih (by omega)

theorem threshold (t : Tree) (m : ℕ) :
    ∃ q, slots (q+1) t ≤ m ∧ (q=0 ∨ m ≤ slots q t) := by
  apply threshold_aux t m t.height
  rw [slots_empty _ _ (by omega)]
  omega

private theorem hit_mono (lo w : ℕ) {x y : List ℕ} (h : ∀ p ∈ x, p ∈ y) :
    hit lo w x ≤ hit lo w y := by
  unfold hit
  split
  · rename_i hx
    obtain ⟨p,hp,hl,hr⟩ := hx
    rw [ite_eq_left (show ∃ a ∈ y, lo ≤ a ∧ a < lo+w from ⟨p,h p hp,hl,hr⟩)]
  · omega

theorem cost_mono (t : Tree) (lo : ℕ) {x y : List ℕ} (h : ∀ p ∈ x, p ∈ y) :
    t.cost x lo ≤ t.cost y lo := by
  induction t generalizing lo with
  | leaf => simp [Tree.cost]
  | node l r hl hr =>
    rw [Tree.cost,Tree.cost]
    exact Nat.add_le_add (Nat.add_le_add (hit_mono _ _ h) (hl _)) (hr _)

private theorem hit_single {lo w p : ℕ} (hl : lo ≤ p) (hr : p < lo+w) :
    hit lo w [p] = 1 := by
  unfold hit
  exact ite_eq_left ⟨p,by simp,hl,hr⟩

theorem deepest (t : Tree) (lo : ℕ) :
    ∃ p, lo ≤ p ∧ p < lo+t.width ∧ t.height ≤ t.cost [p] lo := by
  induction t generalizing lo with
  | leaf => exact ⟨lo,by simp,by simp [Tree.width],by simp [Tree.height,Tree.cost]⟩
  | node l r hl hr =>
    rw [Tree.width,Tree.height]
    by_cases h : r.height ≤ l.height
    · obtain ⟨p,pl,pr,hc⟩ := hl lo
      have e : p < lo+(l.width+r.width) := by omega
      refine ⟨p,pl,e,?_⟩
      rw [Tree.cost,hit_single pl e]
      omega
    · obtain ⟨p,pl,pr,hc⟩ := hr (lo+l.width)
      have e : p < lo+(l.width+r.width) := by omega
      have g : lo ≤ p := by omega
      refine ⟨p,g,e,?_⟩
      rw [Tree.cost,hit_single g e]
      omega

def Reaches (t : Tree) (lo m q : ℕ) : Prop :=
  ∃ y : List ℕ, y.length = m ∧ (∀ p ∈ y, lo ≤ p ∧ p < lo+t.width) ∧
    q*m+t.above q ≤ t.cost y lo

theorem short (t : Tree) (lo m q : ℕ) (h : t.height ≤ q) (upper : q=0 ∨ m ≤ slots q t) :
    Reaches t lo m q := by
  have ht := t.width_pos
  have he := t.above_zero_of_height_le q h
  by_cases hq : q=0
  · refine ⟨List.replicate m lo,by simp,?_,by rw [he,hq]; simp⟩
    intro p hp
    have := (List.mem_replicate.mp hp).2
    omega
  by_cases hm : m=0
  · exact ⟨[],by simp [hm],by simp,by simp [he,hm]⟩
  have hs : m ≤ slots q t := upper.resolve_left hq
  have eq : t.height = q := by
    by_contra hu
    rw [slots_empty t q (by omega)] at hs
    omega
  rw [slots_one _ _ eq] at hs
  obtain ⟨p,hl,hr,hc⟩ := deepest t lo
  have hm' : m=1 := by omega
  refine ⟨[p],by simp [hm'],?_,by rw [he,hm',Nat.mul_one,Nat.add_zero,← eq]; exact hc⟩
  intro x hx
  simpa [List.mem_singleton.mp hx] using And.intro hl hr

private theorem split (l r : Tree) (m q : ℕ)
    (h : q < (l.node r).height)
    (lower : slots (q+1) (l.node r) ≤ m) (upper : q=0 ∨ m ≤ slots q (l.node r)) :
    ∃ i j : ℕ, i+j=m ∧ slots (q+1) l ≤ i ∧ (q=0 ∨ i ≤ slots q l) ∧
      slots (q+1) r ≤ j ∧ (q=0 ∨ j ≤ slots q r) := by
  rw [Tree.height] at h
  have bottom : slots (q+1) l + slots (q+1) r ≤ m := by
    by_cases g : max l.height r.height + 1 = q+1
    · rw [slots_empty l _ (by omega),slots_empty r _ (by omega)]
      omega
    · rw [slots,ite_eq_right g] at lower
      exact lower
  rcases upper with e|upper
  · exact ⟨slots (q+1) l,m-slots (q+1) l,by omega,by omega,Or.inl e,by omega,Or.inl e⟩
  rw [slots,ite_eq_right (by omega)] at upper
  have := slots_le l q
  have := slots_le r q
  let i := max (slots (q+1) l) (m-slots q r)
  refine ⟨i,m-i,?_,?_,Or.inr ?_,?_,Or.inr ?_⟩ <;> unfold i <;> omega

private theorem join {l r : Tree} {lo i j q : ℕ} (hm : 0 < i+j)
    (h : q < (l.node r).height)
    (hl : Reaches l lo i q) (hr : Reaches r (lo+l.width) j q) :
    Reaches (l.node r) lo (i+j) q := by
  obtain ⟨x,hx,xok,xc⟩ := hl
  obtain ⟨y,hy,yok,yc⟩ := hr
  have len : (x++y).length = i+j := by rw [List.length_append,hx,hy]
  have good : ∀ p ∈ x++y, lo ≤ p ∧ p < lo+(l.width+r.width) := by
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · have := xok _ hp
      omega
    · have := yok _ hp
      omega
  have hh : hit lo (l.width+r.width) (x++y) = 1 := by
    unfold hit
    apply ite_eq_left
    have ex : ∃ p, p ∈ x++y := by
      generalize x++y = z at len ⊢
      cases z with
      | nil => simp at len; omega
      | cons p z => exact ⟨p,by simp⟩
    obtain ⟨p,hp⟩ := ex
    exact ⟨p,hp,good p hp⟩
  refine ⟨x++y,len,by rw [Tree.width]; exact good,?_⟩
  have lx : l.cost x lo ≤ l.cost (x++y) lo :=
    cost_mono l lo (fun _ hp => List.mem_append.mpr (Or.inl hp))
  have ry : r.cost y (lo+l.width) ≤ r.cost (x++y) (lo+l.width) :=
    cost_mono r _ (fun _ hp => List.mem_append.mpr (Or.inr hp))
  rw [Tree.height] at h
  rw [Tree.cost,hh,Tree.above,ite_eq_left h,Nat.mul_add]
  omega

theorem witness (t : Tree) (lo m q : ℕ)
    (lower : slots (q+1) t ≤ m) (upper : q=0 ∨ m ≤ slots q t) :
    Reaches t lo m q := by
  induction t generalizing lo m with
  | leaf => exact short _ _ _ _ (by simp [Tree.height]) upper
  | node l r hl hr =>
    by_cases h : q < (l.node r).height
    · have hm : 0 < m := Nat.lt_of_lt_of_le (slots_pos _ _ h) lower
      obtain ⟨i,j,e,bi,ui,bj,uj⟩ := split l r m q h lower upper
      rw [← e]
      exact join (by omega) h (hl lo i bi ui) (hr _ j bj uj)
    · exact short _ _ _ _ (Nat.le_of_not_lt h) upper

theorem cap_threshold (t : Tree) (m B : ℕ)
    (cap : ∀ y : List ℕ, y.length=m → (∀ x∈y, x<t.width) → t.cost y 0 ≤ B) :
    ∃ q, q*m+t.above q ≤ B := by
  obtain ⟨q,hb,hu⟩ := threshold t m
  obtain ⟨y,hy,valid,cost⟩ := witness t 0 m q hb hu
  exact ⟨q,Nat.le_trans cost (cap y hy (fun x hx => by simpa using (valid x hx).2))⟩

private theorem exp_linear (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem full {B t w : ℕ} (hw : 2 ≤ w) (h1 : B ≤ t)
    (h2 : t*w ≤ B*w+1) : B=t := by
  by_contra hn
  have := Nat.mul_le_mul_right w (show B+1 ≤ t by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- The two adjacent scales are the only possibilities. If q is smaller
than a by r>0, the number of blocks must exceed the allowed number by at
least m. The one missing site cannot cover this shortfall. -/
theorem scales (q B m a : ℕ) (hm : 2 ≤ m) (ha : 2 ≤ a) (hb : 0 < B)
    (hcost : q*m+B ≤ (a+2)*m) (hcap : 2*m*2^a ≤ B*2^q+1) :
    (q=a ∧ B=2*m) ∨ (q=a+1 ∧ B=m) := by
  have hupper : q < a+2 := by
    by_contra h
    have := Nat.mul_le_mul_right m (Nat.le_of_not_lt h)
    omega
  have hlower : a ≤ q := by
    by_contra h
    let r := a-q
    have hr : 1 ≤ r := by unfold r; omega
    have ha' : a = r+q := by unfold r; omega
    have hsmall : B ≤ (r+2)*m := by
      rw [show a+2=q+(r+2) by omega,Nat.add_mul] at hcost
      omega
    have hlarge : B+2 ≤ 2*m*2^r := by
      have hrm := Nat.mul_le_mul_right m hr
      rw [Nat.one_mul] at hrm
      calc
        B+2 ≤ (r+2)*m + r*m := by omega
        _ = 2*m*(r+1) := by ring
        _ ≤ 2*m*2^r := Nat.mul_le_mul_left _ (exp_linear r)
    have hmul := Nat.mul_le_mul_right (2^q) hlarge
    rw [Nat.add_mul] at hmul
    rw [ha',Nat.pow_add,← Nat.mul_assoc] at hcap
    have : 0 < 2^q := Nat.pow_pos (by decide)
    omega
  have hqa : q=a ∨ q=a+1 := by omega
  have hp := exp_linear a
  rcases hqa with h|h
  · subst q
    rw [Nat.add_mul] at hcost
    exact Or.inl ⟨rfl,full (by omega) (by omega) hcap⟩
  · subst q
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hcost
    rw [show 2*m*2^a=m*2^(a+1) by rw [Nat.pow_succ]; ring] at hcap
    have := exp_linear (a+1)
    exact Or.inr ⟨rfl,full (by omega) (by omega) hcap⟩

end Profile

theorem cap_profile (t : Tree) (m a : ℕ) (hm : 2 ≤ m) (ha : 2 ≤ a)
    (ht : t.width = 2*m*2^a-1)
    (cap : ∀ y : List ℕ, y.length = m → (∀ x∈y, x<t.width) →
      t.cost y 0 ≤ (a+2)*m-1) :
    t.above a + 1 = 2*m ∨ t.above (a+1) + 1 = m := by
  obtain ⟨q,hq⟩ := Profile.cap_threshold t m _ cap
  have hsize := t.width_le_capacity q
  have hpos : 0 < (a+2)*m := Nat.mul_pos (by omega) (by omega)
  obtain ⟨eq,h⟩|⟨eq,h⟩ :=
    Profile.scales q (t.above q+1) m a hm ha (by omega) (by omega) (by omega)
  · exact Or.inl (eq ▸ h)
  · exact Or.inr (eq ▸ h)

end PrefixCounts.Fixed
