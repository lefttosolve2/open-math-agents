import OMAStatements.S_mo_128756

/-!
Color the set bits of integer inputs, reading from low to high,
with zero ordered above all positive colors. In the semigroup of
ultrafilters divisible by every power of two, adding inputs almost
always concatenates their bit lists.

An idempotent concentrating on descending words concentrates on
words in just one fixed color. This forces a finite palette for
each finite product concentrating on descending words. Three tests
then distinguish the layers: palette size, unbounded colors, and a
color larger than an earlier bit index. The third test works even
after taking the closure of all finite products at once.

Every construction also transmits an independent ultrafilter on
auxiliary labels of the bit positions. This gives full cardinality
in every difference.
-/

noncomputable section
open Set Filter Cardinal OMA.S_mo_128756

namespace OMA.Palette

def Thin (p : U) : Prop :=
  ∀ k : ℕ, ∀ᶠ (x : ℕ) in p, ∀ i ∈ x.bitIndices, k ≤ i

theorem cat {q : U} (hq : Thin q) (x : ℕ) :
    ∀ᶠ (y : ℕ) in q, (x+y).bitIndices = x.bitIndices ++ y.bitIndices := by
  filter_upwards [hq (x+1)] with y hy
  have h : (x.bitIndices ++ y.bitIndices).SortedLT := by
    refine List.sortedLT_iff_pairwise.mpr (List.pairwise_append.mpr
      ⟨Nat.bitIndices_sorted.pairwise,Nat.bitIndices_sorted.pairwise,?_⟩)
    intro i hi j hj
    exact (Nat.lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices hi)).trans
      (hy j hj)
  simpa only [List.map_append,List.sum_append,Nat.sum_map_two_pow_bitIndices]
    using Nat.bitIndices_sum_map_two_pow h

theorem thinE {p : U} (hp : p ∈ E) : Thin p := by
  intro k
  let d := 2^k
  have : NeZero d := ⟨pow_ne_zero _ (by decide)⟩
  obtain ⟨r,hr⟩ : ∃ r : ZMod d, ∀ᶠ (x : ℕ) in p, (x : ZMod d) = r :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x => ⟨_,rfl⟩)
  have h : ∀ᶠ (x : ℕ) in p, ∀ᶠ (y : ℕ) in p, ((x+y : ℕ) : ZMod d) = r := by
    change ∀ᶠ (z : ℕ) in plus p p, (z : ZMod d) = r
    rwa [show plus p p = p from hp]
  obtain ⟨x,hx,hxy⟩ := (hr.and h).exists
  obtain ⟨y,hy,he⟩ := (hr.and hxy).exists
  rw [Nat.cast_add,hx,hy] at he
  have e : r = 0 := add_left_cancel (he.trans (add_zero r).symm)
  filter_upwards [hr] with z hz
  obtain ⟨n,rfl⟩ := (ZMod.natCast_eq_zero_iff z d).mp (hz.trans e)
  unfold d
  rw [Nat.bitIndices_two_pow_mul]
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  omega

theorem thinPlus {p q : U} (hp : Thin p) (hq : Thin q) : Thin (plus p q) := by
  intro k
  change ∀ᶠ (x : ℕ) in p, ∀ᶠ (y : ℕ) in q, ∀ i ∈ (x+y).bitIndices, k ≤ i
  filter_upwards [hp k] with x hx
  filter_upwards [hq k,cat hq x] with y hy he
  rw [he]
  intro i hi
  exact (List.mem_append.mp hi).elim (hx i) (hy i)

theorem thinLayer {n : ℕ} {p : U} (h : p ∈ layer n) : Thin p := by
  induction n generalizing p with
  | zero => exact False.elim h
  | succ n ih =>
    rw [layer] at h
    rcases h with h|⟨a,ha,b,hb,rfl⟩
    · exact thinE h
    exact thinPlus (thinE ha) (ih hb)

theorem hasBit {x : ℕ} (hx : x ≠ 0) : ∃ i, i ∈ x.bitIndices := by
  by_contra! e
  have h : x.bitIndices = [] := List.eq_nil_iff_forall_not_mem.mpr e
  have h' := Nat.sum_map_two_pow_bitIndices x
  rw [h] at h'
  exact hx h'.symm

def color (i : ℕ) := (Nat.unpair i).1
def label (i : ℕ) := (Nat.unpair (Nat.unpair i).2).1

def before (a b : ℕ) : Prop := a = 0 ∨ (0 < b ∧ b ≤ a)

def desc (x : ℕ) := x.bitIndices.Pairwise (fun i j => before (color i) (color j))

def monoWord (c x : ℕ) := ∀ i ∈ x.bitIndices, color i = c

theorem monoDesc {x c : ℕ} (h : monoWord c x) : desc x := by
  unfold desc
  refine (Nat.bitIndices_sorted (n := x)).pairwise.imp_of_mem ?_
  intro i j hi hj _
  rw [h i hi,h j hj]
  unfold before
  omega

theorem rigid {p : U} (hp : p ∈ E) (hd : ∀ᶠ (x : ℕ) in p, desc x) :
    ∃ c, ∀ᶠ (x : ℕ) in p, monoWord c x := by
  have h : ∀ᶠ (x : ℕ) in p, ∀ᶠ (y : ℕ) in p, desc (x+y) := by
    change ∀ᶠ (x : ℕ) in plus p p, desc x
    rwa [show plus p p = p from hp]
  have cross : ∀ᶠ (x : ℕ) in p, ∀ᶠ (y : ℕ) in p,
      ∀ i ∈ x.bitIndices, ∀ j ∈ y.bitIndices, before (color i) (color j) := by
    filter_upwards [h] with x hx
    filter_upwards [hx,cat (thinE hp) x] with y hy he
    unfold desc at hy
    rw [he] at hy
    exact (List.pairwise_append.mp hy).2.2
  by_cases h0 : ∀ᶠ (x : ℕ) in p, monoWord 0 x
  · exact ⟨0,h0⟩
  have dif : ∀ᶠ (x : ℕ) in p, ∃ i ∈ x.bitIndices, color i ≠ 0 := by
    filter_upwards [Ultrafilter.eventually_not.mpr h0] with x hx
    unfold monoWord at hx
    push Not at hx
    exact hx
  obtain ⟨a,⟨i,hi,hne⟩,ha⟩ := (dif.and cross).exists
  let occ := fun (c x : ℕ) => ∃ j ∈ x.bitIndices, color j = c
  have small : ∀ᶠ (y : ℕ) in p, ∃ c ∈ Iic (color i), occ c y := by
    filter_upwards [dif,ha] with y hy he
    obtain ⟨j,hj,_⟩ := hy
    exact ⟨_,((he i hi j hj).resolve_left hne).2,j,hj,rfl⟩
  obtain ⟨c,_,hc⟩ := (Ultrafilter.eventually_exists_mem_iff (P := occ)
    (finite_Iic _)).mp small
  obtain ⟨b,⟨k,hk,he⟩,hb⟩ := (hc.and cross).exists
  refine ⟨c,?_⟩
  filter_upwards [hb,cross] with x hx hx'
  obtain ⟨y,⟨j,hj,hj'⟩,hy⟩ := (hc.and hx').exists
  intro l hl
  have h1 := hx k hk l hl
  have h2 := hy l hl j hj
  rw [he] at h1
  rw [hj'] at h2
  unfold before at h1 h2
  omega

theorem palette {n : ℕ} {p : U} (hp : p ∈ layer n) (hd : ∀ᶠ (x : ℕ) in p, desc x) :
    ∃ C : Finset ℕ, C.card ≤ n ∧ ∀ᶠ (x : ℕ) in p, ∀ i ∈ x.bitIndices, color i ∈ C := by
  induction n generalizing p with
  | zero => exact False.elim hp
  | succ n ih =>
    rw [layer] at hp
    rcases hp with h|⟨a,ha,b,hb,rfl⟩
    · obtain ⟨c,hc⟩ := rigid h hd
      exact ⟨{c},by simp, hc.mono fun x hx i hi => Finset.mem_singleton.mpr (hx i hi)⟩
    have h : ∀ᶠ (x : ℕ) in a, desc x ∧ ∀ᶠ (y : ℕ) in b, desc y := by
      change ∀ᶠ (x : ℕ) in a, ∀ᶠ (y : ℕ) in b, desc (x+y) at hd
      filter_upwards [hd] with x hx
      have hxy : ∀ᶠ (y : ℕ) in b, desc x ∧ desc y := by
        filter_upwards [hx,cat (thinLayer hb) x] with y hy he
        unfold desc at hy
        rw [he] at hy
        exact ⟨(List.pairwise_append.mp hy).1,(List.pairwise_append.mp hy).2.1⟩
      exact ⟨hxy.exists.choose_spec.1,hxy.mono fun _ hy => hy.2⟩
    obtain ⟨c,hc⟩ := rigid ha (h.mono fun _ hx => hx.1)
    obtain ⟨C,hC,hC'⟩ := ih hb h.exists.choose_spec.2
    refine ⟨insert c C,(Finset.card_insert_le ..).trans (Nat.succ_le_succ hC),?_⟩
    change ∀ᶠ (x : ℕ) in a, ∀ᶠ (y : ℕ) in b, ∀ i ∈ (x+y).bitIndices, color i ∈ insert c C
    filter_upwards [hc] with x hx
    filter_upwards [hC',cat (thinLayer hb) x] with y hy he
    rw [he]
    intro i hi
    exact Finset.mem_insert.mpr ((List.mem_append.mp hi).imp (hx i) (hy i))

def Tagged (u p : U) := ∀ s ∈ u, ∀ᶠ (x : ℕ) in p,
  x ≠ 0 ∧ ∀ i ∈ x.bitIndices, label i ∈ s

theorem sizeTagged {A : Set U} (h : ∀ u : U, ∃ p ∈ A, Tagged u p) :
    #A = #U := by
  choose f hf hg using h
  let F : U → A := fun u => ⟨f u,hf u⟩
  refine le_antisymm (mk_subtype_le _) (mk_le_of_injective (f := F) ?_)
  intro u v he
  have e : f u = f v := congrArg Subtype.val he
  apply Ultrafilter.eq_of_le
  intro s hs
  rcases u.mem_or_compl_mem s with h|h
  · exact h
  have h' := hg u _ h
  rw [e] at h'
  obtain ⟨x,⟨hx,hx'⟩,_,hy⟩ := (h'.and (hg v _ hs)).exists
  obtain ⟨i,hi⟩ := hasBit hx
  exact False.elim (hx' i hi (hy i hi))

theorem tagPlus {a b u : U} (ha : Tagged u a) (hb : Tagged u b) (h : Thin b) :
    Tagged u (plus a b) := by
  intro s hs
  change ∀ᶠ (x : ℕ) in a, ∀ᶠ (y : ℕ) in b,
    x+y ≠ 0 ∧ ∀ i ∈ (x+y).bitIndices, label i ∈ s
  filter_upwards [ha s hs] with x hx
  filter_upwards [hb s hs,cat h x] with y hy he
  rw [he]
  refine ⟨by have := hx.1; omega, fun i hi => ?_⟩
  exact (List.mem_append.mp hi).elim (hx.2 i) (hy.2 i)

theorem nonzero {p u : U} (hp : Tagged u p) : ∀ᶠ (x : ℕ) in p, x ≠ 0 :=
  (hp univ univ_mem).mono fun _ h => h.1

def free : U := Ultrafilter.of atTop

theorem late (k : ℕ) : ∀ᶠ (i : ℕ) in free, k ≤ i :=
  (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)

def limU (f : ℕ → U) := Ultrafilter.bind free f

theorem inClosure {A : Set U} {f : ℕ → U} (h : ∀ i, f i ∈ A) :
    limU f ∈ closure A := by
  apply ultrafilterBasis_is_basis.mem_closure_iff.mpr
  rintro _ ⟨s,rfl⟩ hs
  have ev : ∀ᶠ (i : ℕ) in free, s ∈ f i := hs
  obtain ⟨i,hi⟩ := ev.exists
  exact ⟨f i,hi,h i⟩

theorem tagLim {u : U} {f : ℕ → U} (h : ∀ i, Tagged u (f i)) : Tagged u (limU f) := by
  intro s hs
  change ∀ᶠ (i : ℕ) in free, ∀ᶠ (x : ℕ) in f i, x ≠ 0 ∧ ∀ j ∈ x.bitIndices, label j ∈ s
  exact Eventually.of_forall (fun i => h i s hs)

theorem closedThin : IsClosed {p : U | Thin p} := by
  unfold Thin
  simp only [ofPred_forall]
  exact isClosed_iInter fun k => ultrafilter_isClosed_basic _

def index (c t k : ℕ) := Nat.pair c (Nat.pair t k)

theorem existsAtom (u : U) (c : ℕ) :
    ∃ p ∈ E, Tagged u p ∧ ∀ᶠ (x : ℕ) in p, monoWord c x := by
  let _ : AddSemigroup U := Ultrafilter.addSemigroup
  let A := {p : U | Thin p ∧ Tagged u p ∧ ∀ᶠ (x : ℕ) in p, monoWord c x}
  have hA : IsClosed A := by
    refine closedThin.inter (IsClosed.inter ?_ (ultrafilter_isClosed_basic _))
    change IsClosed {p : U | Tagged u p}
    unfold Tagged
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => ultrafilter_isClosed_basic _
  have ne : A.Nonempty := by
    let w := fun t k => 2 ^ index c t k
    let p : U := Ultrafilter.bind u (fun t => Ultrafilter.map (w t) free)
    refine ⟨p,?_,?_,?_⟩
    · intro n
      change ∀ᶠ (t : ℕ) in u, ∀ᶠ (k : ℕ) in free, ∀ i ∈ (w t k).bitIndices, n ≤ i
      apply Eventually.of_forall
      intro t
      filter_upwards [late n] with k hk
      rw [show w t k = 2 ^ index c t k from rfl,Nat.bitIndices_two_pow]
      intro i hi
      rw [List.mem_singleton.mp hi]
      exact hk.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))
    · intro s hs
      change ∀ᶠ (t : ℕ) in u, ∀ᶠ (k : ℕ) in free,
        w t k ≠ 0 ∧ ∀ i ∈ (w t k).bitIndices, label i ∈ s
      filter_upwards [hs] with t ht
      apply Eventually.of_forall
      intro k
      simp [w,index,label,ht]
    · change ∀ᶠ (t : ℕ) in u, ∀ᶠ (k : ℕ) in free, monoWord c (w t k)
      exact Eventually.of_forall fun t => Eventually.of_forall fun k =>
        by simp [monoWord,w,index,color]
  have mul : ∀ p ∈ A, ∀ q ∈ A, plus p q ∈ A := by
    rintro a ⟨ha,ta,ma⟩ b ⟨hb,tb,mb⟩
    refine ⟨thinPlus ha hb,tagPlus ta tb hb,?_⟩
    change ∀ᶠ (x : ℕ) in a, ∀ᶠ (y : ℕ) in b, monoWord c (x+y)
    filter_upwards [ma] with x hx
    filter_upwards [mb,cat hb x] with y hy he
    unfold monoWord
    rw [he]
    exact fun i hi => (List.mem_append.mp hi).elim (hx i) (hy i)
  obtain ⟨p,hp,he⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left A ne hA.isCompact mul
  exact ⟨p,he,hp.2⟩

theorem outside {A : Set U} {p : U} (f : ℕ → Prop) (hp : ∀ᶠ (x : ℕ) in p, f x)
    (h : ∀ q ∈ A, (∀ᶠ (x : ℕ) in q, f x) → False) : p ∉ closure A := by
  intro he
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp he _
    (ultrafilter_isOpen_basic {x | f x}) hp
  exact h q hq' hq

def many (k x : ℕ) :=
  desc x ∧ ∀ c : ℕ, c < k → ∃ i ∈ x.bitIndices, color i = c+1

def exactColors (k x : ℕ) :=
  many k x ∧ ∀ i ∈ x.bitIndices, 1 ≤ color i ∧ color i ≤ k

theorem nextLayer (u : U) (n : ℕ) :
    ∃ p ∈ layer (n+1), Tagged u p ∧ ∀ᶠ (x : ℕ) in p, exactColors (n+1) x := by
  induction n with
  | zero =>
    obtain ⟨p,hp,tp,mp⟩ := existsAtom u 1
    refine ⟨p,by rw [layer]; exact Or.inl hp,tp,?_⟩
    filter_upwards [mp,nonzero tp] with x hx hx'
    refine ⟨⟨monoDesc hx,?_⟩,fun i hi => by rw [hx i hi]; omega⟩
    intro c hc
    obtain ⟨i,hi⟩ := hasBit hx'
    exact ⟨i,hi,by rw [hx i hi]; omega⟩
  | succ n ih =>
    obtain ⟨q,hq,tq,mq⟩ := ih
    obtain ⟨p,hp,tp,mp⟩ := existsAtom u (n+2)
    refine ⟨plus p q,?_,tagPlus tp tq (thinLayer hq),?_⟩
    · rw [layer]
      exact Or.inr ⟨p,hp,q,hq,rfl⟩
    change ∀ᶠ (x : ℕ) in p, ∀ᶠ (y : ℕ) in q, exactColors (n+2) (x+y)
    filter_upwards [mp,nonzero tp] with x hx hx'
    filter_upwards [mq,cat (thinLayer hq) x] with y hy he
    unfold exactColors many desc
    rw [he]
    refine ⟨⟨List.pairwise_append.mpr ⟨monoDesc hx,hy.1.1,?_⟩,?_⟩,?_⟩
    · intro i hi j hj
      rw [hx i hi]
      have h := hy.2 j hj
      exact Or.inr ⟨h.1,by omega⟩
    · intro c hc
      by_cases h : c < n+1
      · obtain ⟨i,hi,e⟩ := hy.1.2 c h
        exact ⟨i,List.mem_append.mpr (Or.inr hi),e⟩
      obtain ⟨i,hi⟩ := hasBit hx'
      exact ⟨i,List.mem_append.mpr (Or.inl hi),by rw [hx i hi]; omega⟩
    · intro i hi
      rcases List.mem_append.mp hi with h|h
      · rw [hx i h]
        omega
      have := hy.2 i h
      omega

theorem fewer {n : ℕ} {p : U} (hp : ∀ᶠ (x : ℕ) in p, many (n+1) x) :
    p ∉ closure (layer n) := by
  apply outside _ hp
  intro q hq h
  obtain ⟨C,hC,hq'⟩ := palette hq (h.mono fun _ hx => hx.1)
  obtain ⟨x,hx,hx'⟩ := (h.and hq').exists
  have sub : Finset.Icc 1 (n+1) ⊆ C := by
    intro t ht
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp ht
    obtain ⟨i,hi,he⟩ := hx.2 (t-1) (by omega)
    rw [show t = color i by omega]
    exact hx' i hi
  have hle := (Finset.card_le_card sub).trans hC
  rw [Nat.card_Icc] at hle
  omega

theorem jump (n : ℕ) : #(layer (n+1) \ closure (layer n) : Set U) = #U := by
  apply sizeTagged
  intro u
  obtain ⟨p,hp,tp,mp⟩ := nextLayer u n
  exact ⟨p,⟨hp,fewer (mp.mono fun _ h => h.1)⟩,tp⟩

theorem unboundedLength : #(closure S \ ⋃ n, closure (layer n) : Set U) = #U := by
  apply sizeTagged
  intro u
  choose f hf h using nextLayer u
  refine ⟨limU f,⟨inClosure fun i => mem_iUnion.mpr ⟨i+1,hf i⟩,?_⟩,tagLim fun i => (h i).1⟩
  intro he
  obtain ⟨n,hn⟩ := mem_iUnion.mp he
  refine fewer (p := limU f) ?_ hn
  change ∀ᶠ (i : ℕ) in free, ∀ᶠ (x : ℕ) in f i, many (n+1) x
  filter_upwards [late n] with i hi
  filter_upwards [(h i).2] with x hx
  exact ⟨hx.1.1,fun c hc => hx.1.2 c (by omega)⟩

def far (k x : ℕ) := desc x ∧ ∃ i ∈ x.bitIndices, k < color i

theorem farAtom (u : U) : ∃ p ∈ closure E, Tagged u p ∧ ∀ k, ∀ᶠ (x : ℕ) in p, far k x := by
  choose f hf h using fun i => existsAtom u (i+1)
  refine ⟨limU f,inClosure hf,tagLim fun i => (h i).1,fun k => ?_⟩
  change ∀ᶠ (i : ℕ) in free, ∀ᶠ (x : ℕ) in f i, far k x
  filter_upwards [late k] with i hi
  filter_upwards [(h i).2,nonzero (h i).1] with x hx hx'
  obtain ⟨j,hj⟩ := hasBit hx'
  exact ⟨monoDesc hx,j,hj,by rw [hx j hj]; omega⟩

theorem boundedColors {p : U} (hp : p ∈ S) (h : ∀ᶠ (x : ℕ) in p, desc x) :
    ∃ k : ℕ, ∀ᶠ (x : ℕ) in p, ∀ i ∈ x.bitIndices, color i ≤ k := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hp
  obtain ⟨C,_,hc⟩ := palette hn h
  exact ⟨C.sup id,hc.mono fun _ hx i hi => Finset.le_sup (f := id) (hx i hi)⟩

theorem firstLimit : #(closure E \ S : Set U) = #U := by
  apply sizeTagged
  intro u
  obtain ⟨p,hp,tp,mp⟩ := farAtom u
  refine ⟨p,⟨hp,fun h => ?_⟩,tp⟩
  obtain ⟨k,hk⟩ := boundedColors h ((mp 0).mono fun _ hx => hx.1)
  obtain ⟨x,hx,_,i,hi,hc⟩ := (hk.and (mp k)).exists
  exact hc.not_ge (hx i hi)

def escape (x : ℕ) := desc x ∧ ∃ i ∈ x.bitIndices, ∃ j ∈ x.bitIndices, i < color j

theorem escapes {p : U} (hp : ∀ᶠ (x : ℕ) in p, escape x) : p ∉ closure S := by
  apply outside _ hp
  intro q hq h
  obtain ⟨k,hk⟩ := boundedColors hq (h.mono fun _ hx => hx.1)
  obtain ⟨n,hn⟩ := mem_iUnion.mp hq
  obtain ⟨x,⟨hx,ht⟩,_,i,hi,j,hj,he⟩ := ((hk.and (thinLayer hn k)).and h).exists
  exact he.not_ge ((hx _ hj).trans (ht i hi))

theorem iterate : #(H \ closure S : Set U) = #U := by
  apply sizeTagged
  intro u
  obtain ⟨p,hp,tp,mp⟩ := existsAtom u 0
  obtain ⟨q,hq,tq,mq⟩ := farAtom u
  have hthin : Thin q := closure_minimal (fun _ h => thinE h) closedThin hq
  refine ⟨plus p q,⟨?_,escapes ?_⟩,tagPlus tp tq hthin⟩
  · exact fun A ha hc hm => hm _ (ha hp) _ (closure_minimal ha hc hq)
  change ∀ᶠ (x : ℕ) in p, ∀ᶠ (y : ℕ) in q, escape (x+y)
  filter_upwards [mp,nonzero tp] with x hx hx'
  obtain ⟨i,hi⟩ := hasBit hx'
  filter_upwards [mq i,cat hthin x] with y hy he
  obtain ⟨j,hj,hj'⟩ := hy.2
  unfold escape desc
  rw [he]
  exact ⟨List.pairwise_append.mpr ⟨monoDesc hx,hy.1,fun a ha _ _ => Or.inl (hx a ha)⟩,
    i,List.mem_append.mpr (Or.inl hi),j,List.mem_append.mpr (Or.inr hj),hj'⟩

theorem outsideHull : #(Hᶜ : Set U) = #U := by
  let f := fun n : ℕ => 2*n+1
  have h (u : U) : Ultrafilter.map f u ∉ H := by
    intro hu
    have t : Thin (Ultrafilter.map f u) := hu _ (fun _ h => thinE h) closedThin
      (fun _ ha _ hb => thinPlus ha hb)
    have e : ∀ᶠ (n : ℕ) in u, ∀ i ∈ (2*n+1).bitIndices, 1 ≤ i := t 1
    obtain ⟨n,hn⟩ := e.exists
    have h0 : 0 ∈ (2*n+1).bitIndices := by rw [Nat.bitIndices_two_mul_add_one]; simp
    exact (by decide : ¬ 1 ≤ (0 : ℕ)) (hn 0 h0)
  let g : U → (Hᶜ : Set U) := fun u => ⟨_,h u⟩
  refine le_antisymm (mk_subtype_le _) (mk_le_of_injective (f := g) ?_)
  intro u v he
  have inj : Function.Injective f := by
    intro a b h
    unfold f at h
    omega
  have eq : Ultrafilter.map f u = Ultrafilter.map f v := congrArg Subtype.val he
  apply Ultrafilter.ext
  intro s
  have h' : f ⁻¹' (f '' s) ∈ u ↔ f ⁻¹' (f '' s) ∈ v := by
    change f '' s ∈ Ultrafilter.map f u ↔ f '' s ∈ Ultrafilter.map f v
    rw [eq]
  rwa [preimage_image_eq _ inj] at h'

end OMA.Palette

open OMA.Palette

theorem OMA.solution : type_of% @OMA.S_mo_128756.main := by
  exact ⟨jump,firstLimit,unboundedLength,iterate,outsideHull⟩

end
