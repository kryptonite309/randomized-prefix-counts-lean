module
public import Solution.PQ.Fixed.Fixed

@[expose] public section

/-!
# Attaining the unrestricted fixed-tree benchmark

For each cyclic shift of an arbitrary set of pair offsets, contract the
selected disjoint pairs into two-leaf trees. Fill dyadic blocks of groups
in order, then join the blocks. The construction uses no input information.
-/

namespace PrefixCounts.Fixed

open Finset
namespace Matching

/-- Height in edges. -/
def height : Tree → ℕ
  | .leaf => 0
  | .node l r => max (height l) (height r) + 1

/-- Cost allowance on the interval, counting repeated units separately. -/
private def pay (f : ℕ → ℕ) (a l w : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: y => (if l ≤ p ∧ p < l+w then a + f p else 0) + pay f a l w y

private theorem pay_split (f : ℕ → ℕ) (a l u v : ℕ) (y : List ℕ) :
    pay f a l (u+v) y = pay f a l u y + pay f a (l+u) v y := by
  induction y with
  | nil => rfl
  | cons p y ih =>
    simp only [pay, ih]
    split_ifs <;> omega

private theorem hit_le (l w : ℕ) (y : List ℕ) : hit l w y ≤ 1 := by
  unfold hit
  split <;> omega

private theorem pay_level (f : ℕ → ℕ) (a l w : ℕ) (y : List ℕ) :
    hit l w y + pay f a l w y ≤ pay f (a+1) l w y := by
  induction y with
  | nil => simp [hit, pay]
  | cons p y ih =>
    by_cases hp : l ≤ p ∧ p < l+w
    · have h := hit_le l w (p :: y)
      simp only [pay, ite_eq_left hp]
      omega
    · have he : hit l w (p :: y) = hit l w y := by
        simp [hit, hp]
      simp only [pay, ite_eq_right hp, he]
      omega

private theorem pay_bound (f : ℕ → ℕ) (a l w : ℕ) (y : List ℕ) :
    pay f a l w y ≤ a*y.length + (y.map f).sum := by
  induction y with
  | nil => simp [pay]
  | cons p y ih =>
    rw [pay, List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
    split <;> omega

private def span (ts : List Tree) : ℕ := (ts.map Tree.width).sum

private theorem span_append (xs ys : List Tree) :
    span (xs ++ ys) = span xs + span ys := by
  simp [span]

/-- A list of groups is arranged from left to right without gaps. -/
private def Tiles (b : ℕ) (f : ℕ → ℕ) : ℕ → List Tree → Prop
  | _, [] => True
  | l, t :: ts => height t ≤ b ∧
      (∀ y, t.cost y l ≤ pay f 0 l t.width y) ∧ Tiles b f (l+t.width) ts

private theorem tiles_append (b : ℕ) (f : ℕ → ℕ) (l : ℕ) (xs ys : List Tree) :
    Tiles b f l (xs ++ ys) ↔ Tiles b f l xs ∧ Tiles b f (l+span xs) ys := by
  induction xs generalizing l with
  | nil => simp [span, Tiles]
  | cons x xs ih =>
    simp only [List.cons_append, Tiles, ih, span, List.map_cons, List.sum_cons,
      Nat.add_assoc, and_assoc]

private theorem tiles_split {b : ℕ} {f : ℕ → ℕ} {l : ℕ} {ts : List Tree}
    (h : Tiles b f l ts) (n : ℕ) :
    Tiles b f l (ts.take n) ∧ Tiles b f (l + span (ts.take n)) (ts.drop n) ∧
    span ts = span (ts.take n) + span (ts.drop n) := by
  have hs := (tiles_append b f l (ts.take n) (ts.drop n)).mp (by simpa using h)
  exact ⟨hs.1, hs.2, by rw [← span_append, List.take_append_drop]⟩

/-- A nonempty list of at most 2^a groups fits in a tree that uses at
most a further edges per group. The full list gives equal-depth groups. -/
private theorem dyadic (a : ℕ) {b : ℕ} {f : ℕ → ℕ} {l : ℕ} {ts : List Tree}
    (ht : Tiles b f l ts) (pos : 0 < ts.length) (cap : ts.length ≤ 2 ^ a) :
    ∃ t : Tree, t.width = span ts ∧ height t ≤ b+a ∧
      ∀ y, t.cost y l ≤ pay f a l (span ts) y := by
  induction a generalizing ts l with
  | zero =>
    cases ts with
    | nil => simp at pos
    | cons t ts =>
      have ez : ts = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, pow_zero] at cap
        omega)
      subst ts
      exact ⟨t, by simp [span], ht.1, by simpa [span] using ht.2.1⟩
  | succ a ih =>
    by_cases small : ts.length ≤ 2 ^ a
    · obtain ⟨t,hw,hd,hc⟩ := ih ht pos small
      refine ⟨t, hw, by omega, fun y => ?_⟩
      have := hc y
      have := pay_level f a l (span ts) y
      omega
    obtain ⟨left, right, split⟩ := tiles_split ht (2^a)
    have pow := Nat.one_le_pow a 2 (by omega)
    rw [pow_succ] at cap
    obtain ⟨x,xw,xd,xc⟩ := ih left (by rw [List.length_take]; omega)
      (by rw [List.length_take]; omega)
    obtain ⟨y,yw,yd,yc⟩ := ih right (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega)
    refine ⟨.node x y, by rw [Tree.width,xw,yw,split], ?_, fun z => ?_⟩
    · rw [height]
      omega
    · rw [Tree.cost, xw, yw, split]
      have hp := pay_level f a l (span (ts.take (2^a)) + span (ts.drop (2^a))) z
      rw [pay_split] at hp
      have hl := xc z
      have hr := yc z
      omega

/-- Join successive dyadic blocks, allowing the last block to be short. -/
private theorem blocks (k a : ℕ) {b : ℕ} {f : ℕ → ℕ} {l : ℕ} {ts : List Tree}
    (ht : Tiles b f l ts) (pos : 0 < ts.length) (cap : ts.length ≤ k * 2^a) :
    ∃ t : Tree, t.width = span ts ∧ ∀ y, t.cost y l + 1 ≤ k + pay f a l (span ts) y := by
  induction k generalizing ts l with
  | zero => rw [zero_mul] at cap; omega
  | succ k ih =>
    by_cases small : ts.length ≤ 2^a
    · obtain ⟨t,tw,_,tc⟩ := dyadic a ht pos small
      refine ⟨t,tw,fun y => ?_⟩
      have := tc y
      omega
    obtain ⟨left,right,split⟩ := tiles_split ht (2^a)
    have pow := Nat.one_le_pow a 2 (by omega)
    rw [Nat.succ_mul] at cap
    obtain ⟨x,xw,_,xc⟩ := dyadic a left (by rw [List.length_take]; omega)
      (by rw [List.length_take]; omega)
    obtain ⟨y,yw,yc⟩ := ih right (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega)
    refine ⟨.node x y,by rw [Tree.width,xw,yw,split],fun z => ?_⟩
    rw [Tree.cost,xw,yw,split,pay_split]
    have hh := hit_le l (span (ts.take (2^a)) + span (ts.drop (2^a))) z
    have hl := xc z
    have hr := yc z
    omega

private theorem paid_pair {e : ℕ → ℕ} {j : ℕ} (h : e j = 1) (y : List ℕ) :
    hit (2*j) 2 y ≤ pay (fun p => e (p/2)) 0 (2*j) 2 y := by
  induction y with
  | nil => simp [hit,pay]
  | cons p y ih =>
    by_cases hp : 2*j ≤ p ∧ p < 2*j+2
    · have hh := hit_le (2*j) 2 (p :: y)
      rw [pay, ite_eq_left hp, show p/2 = j by omega, h]
      omega
    · have he : hit (2*j) 2 (p :: y) = hit (2*j) 2 y := by simp [hit,hp]
      rw [he,pay,ite_eq_right hp,zero_add]
      exact ih

/-- Pair j occupies sites 2j and 2j+1, in that order. -/
private def groups (e : ℕ → ℕ) : ℕ → List Tree
  | 0 => []
  | j+1 => groups e j ++
      if e j = 1 then [.node .leaf .leaf] else [.leaf, .leaf]

private theorem group_data (e : ℕ → ℕ) (he : ∀ j, e j = 0 ∨ e j = 1) (r : ℕ) :
    span (groups e r) = 2*r ∧
    (groups e r).length + ∑ j ∈ range r, e j = 2*r ∧
    Tiles 1 (fun p => e (p/2)) 0 (groups e r) := by
  induction r with
  | zero => simp [groups,span,Tiles]
  | succ r ih =>
    obtain ⟨hw,hn,ht⟩ := ih
    rw [groups,span_append,List.length_append,sum_range_succ,tiles_append,hw,zero_add]
    rcases he r with hz | hz
    · simp only [hz, Nat.zero_ne_one, ite_false]
      refine ⟨?_,?_,ht,?_⟩
      · simp [span,Tree.width]; omega
      · simp only [List.length_cons,List.length_nil]; omega
      · simp [Tiles,height,Tree.cost]
    · simp only [hz,ite_true]
      refine ⟨?_,?_,ht,?_⟩
      · simp [span,Tree.width]; omega
      · simp only [List.length_cons,List.length_nil]; omega
      · refine ⟨by simp [height],fun y => ?_, trivial⟩
        simpa [Tree.cost,Tree.width] using paid_pair hz y

private theorem cyclic_sum (f : ℕ → ℕ) (h x : ℕ) :
    ∑ j ∈ range h, f ((x+j)%h) = ∑ j ∈ range h, f j := by
  induction x with
  | zero =>
    apply sum_congr rfl
    intro j hj
    rw [zero_add,Nat.mod_eq_of_lt (mem_range.mp hj)]
  | succ x ih =>
    have e := sum_range_succ' (fun j => f ((x+j)%h)) h
    rw [sum_range_succ, Nat.add_mod_right, add_zero] at e
    have e' := add_right_cancel e
    rw [← ih,e']
    apply sum_congr rfl
    intro j _
    rw [show x.succ+j=x+(j+1) by omega]

/-- S is an arbitrary set of cyclic offsets. -/
private def mark (h : ℕ) (S : Finset ℕ) (i j : ℕ) : ℕ :=
  if (i+j)%h ∈ S then 1 else 0

private theorem marked {S : Finset ℕ} {h : ℕ} (hs : S ⊆ range h) (i : ℕ) :
    ∑ j ∈ range h, mark h S i j = S.card := by
  unfold mark
  rw [cyclic_sum (fun j => if j ∈ S then (1:ℕ) else 0)]
  rw [sum_ite_mem,inter_eq_right.mpr hs]
  simp

private theorem extra_total {S : Finset ℕ} {h : ℕ} (hs : S ⊆ range h) (y : List ℕ) :
    (∑ i ∈ range h, (y.map fun p => mark h S i (p/2)).sum) = y.length*S.card := by
  induction y with
  | nil => simp
  | cons p y ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih,List.length_cons,Nat.succ_mul]
    rw [add_comm]
    congr 1
    rw [← marked hs (p/2)]
    apply sum_congr rfl
    intro i _
    unfold mark
    rw [Nat.add_comm i]

private theorem one_tree {h m a : ℕ} (hm : 2 ≤ m) (he : h+1 = m*2^a)
    {S : Finset ℕ} (hs : S ⊆ range h) (ht : S.card+1 = 2^a) (i : ℕ) :
    ∃ t : Tree, t.width = 2*h+1 ∧
      ∀ y, t.cost y 0 + 1 ≤ (2*m-1) + (a*y.length +
        (y.map fun p => mark h S i (p/2)).sum) := by
  let e := mark h S i
  let ts := groups e h ++ [Tree.leaf]
  have binary (j : ℕ) : e j = 0 ∨ e j = 1 := by unfold e mark; split <;> simp
  obtain ⟨hw,hn,hg⟩ := group_data e binary h
  rw [show (∑ j ∈ range h, e j) = S.card from marked hs i] at hn
  have wt : span ts = 2*h+1 := by
    unfold ts
    rw [span_append, hw]
    simp [span,Tree.width]
  have htiles : Tiles 1 (fun p => e (p/2)) 0 ts := by
    apply (tiles_append _ _ _ _ _).mpr
    exact ⟨hg,by simp [Tiles,height,Tree.cost]⟩
  have hcap : ts.length = (2*m-1)*2^a := by
    have eq : (2*m-1)*2^a + 2^a = 2*(m*2^a) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), Nat.mul_assoc]
    simp only [ts,List.length_append,List.length_nil,List.length_cons]
    omega
  obtain ⟨t,tw,tc⟩ := blocks (2*m-1) a htiles (by simp [ts]) hcap.le
  refine ⟨t,tw.trans wt, fun y => ?_⟩
  exact le_trans (tc y) (Nat.add_le_add_left (pay_bound _ _ _ _ _) _)

private theorem aggregate {h m a : ℕ} (hm : 2 ≤ m) (he : h+1 = m*2^a)
    {S : Finset ℕ} (hs : S ⊆ range h) (ht : S.card+1 = 2^a) :
    ∃ T : ℕ → Tree, (∀ i, (T i).width = 2*h+1) ∧
      ∀ y : List ℕ, y.length = m →
        (∑ i ∈ range h, (T i).cost y 0) + h + m ≤ h*((a+2)*m) + 1 := by
  let T := fun i => Classical.choose (one_tree hm he hs ht i)
  have spec := fun i => Classical.choose_spec (one_tree hm he hs ht i)
  refine ⟨T,fun i => (spec i).1,fun y hy => ?_⟩
  have each (i : ℕ) : (T i).cost y 0 + 1 ≤ (2*m-1) + (a*y.length +
        (y.map fun p => mark h S i (p/2)).sum) := (spec i).2 y
  have hall := sum_le_sum (s := range h) (fun i _ => each i)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    extra_total hs,hy] at hall
  have count : m*S.card + m = h+1 := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,ht,he]
  have cover : h*(2*m-1)+h = h*(2*m) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  linarith only [hall,count,cover]

end Matching

/-- Any set of 2^a - 1 distinct cyclic offsets works. The shift is chosen
uniformly before the input is known. -/
theorem matching_offsets (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m)
    (S : Finset ℕ) (hs : S ⊆ range (m*2^a-1)) (ht : S.card = 2^a-1) :
    ∃ T : ℕ → Tree, (∀ i < m*2^a-1, (T i).width = 2*m*2^a-1) ∧
      ∀ y : List ℕ, y.length = m → (∀ p ∈ y, p < 2*m*2^a-1) →
        (∑ i ∈ range (m*2^a-1), ((T i).cost y 0 : K)) /
          ((m*2^a-1 : ℕ) : K) ≤ benchmark K m a := by
  let h := m*2^a-1
  have big : 4 ≤ 2^a := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by omega) ha
  have hl := Nat.mul_le_mul_left m big
  have hh : 0 < h := by unfold h; omega
  have he : h+1 = m*2^a := by unfold h; omega
  have hn : 2*m*2^a-1 = 2*h+1 := by rw [Nat.mul_assoc]; omega
  obtain ⟨T,tw,tc⟩ := Matching.aggregate hm he hs (by omega)
  refine ⟨T,fun i _ => (tw i).trans hn.symm,fun y hy _ => ?_⟩
  have hc : ((∑ i ∈ range h, (T i).cost y 0 : ℕ) : K) + h + m ≤
      (h : K)*(((a : K)+2)*m)+1 := by exact_mod_cast tc y hy
  have hp : 0 < (h : K) := Nat.cast_pos.mpr hh
  have hw : (h:K)+1 = (m:K)*2^a := by exact_mod_cast he
  have hw' : (m:K)*2^a-1 = h := by rw [← hw,add_sub_cancel_right]
  rw [div_le_iff₀ hp, ← Nat.cast_sum, mul_comm (benchmark K m a)]
  unfold benchmark
  rw [hw', mul_sub, mul_div_cancel₀ _ hp.ne']
  linarith only [hc]

/-- A uniform mixture with h = m*2^a-1 labels attains the benchmark. -/
theorem matching_upper (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    ∃ T : ℕ → Tree, (∀ i < m*2^a-1, (T i).width = 2*m*2^a-1) ∧
      ∀ y : List ℕ, y.length = m → (∀ p ∈ y, p < 2*m*2^a-1) →
        (∑ i ∈ range (m*2^a-1), ((T i).cost y 0 : K)) /
          ((m*2^a-1 : ℕ) : K) ≤ benchmark K m a := by
  refine matching_offsets K a m ha hm (range (2^a-1)) ?_ (card_range _)
  apply range_mono
  have hs := Nat.mul_le_mul_right (2^a) (show 1 ≤ m by omega)
  omega

namespace Matching

/-- For given block widths, concatenate the blocks in their listed order
along a right spine. Each component tree has height at most a. -/
def Joined (a : ℕ) : List ℕ → Tree → Prop
  | [], _ => False
  | [s], t => t.width = s ∧ height t ≤ a
  | s :: r :: ws, t => ∃ x y, t = .node x y ∧ x.width = s ∧
      height x ≤ a ∧ Joined a (r :: ws) y

private theorem single (a l s : ℕ) (hs : 0 < s ∧ s ≤ 2^a) :
    ∃ x : Tree, x.width = s ∧ height x ≤ a ∧
      ∀ y, x.cost y l ≤ pay (fun _ => 0) a l s y := by
  have tiles (k l : ℕ) : Tiles 0 (fun _ => 0) l (List.replicate k .leaf) := by
    induction k generalizing l with
    | zero => simp [Tiles]
    | succ k ih =>
      rw [List.replicate_succ]
      exact ⟨le_rfl,fun _ => Nat.zero_le _,ih _⟩
  have w : span (List.replicate s .leaf) = s := by
    simp [span,Tree.width,List.sum_replicate]
  have h := dyadic a (tiles s l) (by simpa using hs.1) (by simpa using hs.2)
  rw [w, zero_add] at h
  exact h

private theorem prescribed (a l : ℕ) (ws : List ℕ) (hn : ws ≠ [])
    (hs : ∀ s ∈ ws, 0 < s ∧ s ≤ 2^a) :
    ∃ t : Tree, Joined a ws t ∧ t.width = ws.sum ∧
      ∀ y, t.cost y l + 1 ≤ ws.length + pay (fun _ => 0) a l ws.sum y := by
  induction ws generalizing l with
  | nil => exact False.elim (hn rfl)
  | cons s ws ih =>
    obtain ⟨x,xw,xd,xc⟩ := single a l s (hs s (by simp))
    cases ws with
    | nil =>
      refine ⟨x,⟨xw,xd⟩,by simpa using xw,fun y => ?_⟩
      have := xc y
      simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero]
      omega
    | cons r rs =>
      obtain ⟨y,hy,yw,yc⟩ := ih (l+s) (by simp)
        (fun p hp => hs p (List.mem_cons_of_mem s hp))
      refine ⟨.node x y,⟨x,y,rfl,xw,xd,hy⟩,by rw [List.sum_cons,Tree.width,xw,yw],?_⟩
      intro z
      rw [List.sum_cons,Tree.cost,xw,yw,pay_split,List.length_cons]
      have hh := hit_le l (s+(r::rs).sum) z
      have hl := xc z
      have hr := yc z
      omega

private theorem empty_charge (y : List ℕ) :
    (y.map fun _ => (0 : ℕ)).sum = 0 := by
  induction y <;> simp_all

end Matching

/-- Every prescribed sequence of 2m positive block widths of size at
most 2^a gives a valid fixed tree respecting the deterministic cap. -/
theorem prescribed_cap (a m : ℕ) (hm : 2 ≤ m) (ws : List ℕ)
    (hn : ws.length = 2*m) (hw : ws.sum = 2*m*2^a-1)
    (hs : ∀ s ∈ ws, 0 < s ∧ s ≤ 2^a) :
    ∃ t : Tree, Matching.Joined a ws t ∧ t.width = 2*m*2^a-1 ∧
      ∀ y : List ℕ, y.length = m → (∀ p ∈ y, p < 2*m*2^a-1) →
        t.cost y 0 ≤ (a+2)*m-1 := by
  obtain ⟨t,tg,tw,tc⟩ := Matching.prescribed a 0 ws
    (by intro eq; rw [eq,List.length_nil] at hn; omega) hs
  refine ⟨t,tg,tw.trans hw,fun y hy _ => ?_⟩
  have cost := tc y
  have extra := Matching.pay_bound (fun _ => 0) a 0 ws.sum y
  rw [Matching.empty_charge,hy] at extra
  rw [Nat.add_mul]
  omega

/-- A specific partition with all but the last block full. -/
theorem cap_upper (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    ∃ t : Tree, t.width = 2*m*2^a-1 ∧
      ∀ y : List ℕ, y.length = m → (∀ p ∈ y, p < 2*m*2^a-1) →
        t.cost y 0 ≤ (a+2)*m-1 := by
  let ws := List.replicate (2*m-1) (2^a) ++ [2^a-1]
  have big : 4 ≤ 2^a := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by omega) ha
  have hn : ws.length = 2*m := by
    simp only [ws,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  have hw : ws.sum = 2*m*2^a-1 := by
    have hc : (2*m-1)*2^a + 2^a = 2*m*2^a := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    simp only [ws,List.sum_append,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,
      List.sum_cons,List.sum_nil]
    omega
  have hs : ∀ s ∈ ws, 0 < s ∧ s ≤ 2^a := by
    intro s h
    simp only [ws,List.mem_append,List.mem_replicate,List.mem_singleton] at h
    omega
  obtain ⟨t,_,tw,tc⟩ := prescribed_cap a m hm ws hn hw hs
  exact ⟨t,tw,tc⟩


end PrefixCounts.Fixed
