import OMAStatements.S_mo_168463

/-!
# Splitting subsets of cardinals via bounded compatibility tests

Credit: @JohnnyHBomb

The argument for larger cardinals is a direct partial-order version of
the method of Kyle Bozeman, Weakly Dense Subsets of Homogeneous Complete
Boolean Algebras (1990), Chapter VI, Theorem 6.1 and Lemmas 6.2 and 6.3.
https://digital.library.unt.edu/ark:/67531/metadc330803/m2/1/high_res_d/1002718901-Bozeman.pdf
The edited answer on MathOverflow 168463 also points to this method.

We work in the given separative order throughout, without adjoining a
top condition or taking a Boolean completion. One sufficient condition at
density κ is that for every μ < κ, the powers 2^ν for ν < μ have a
common upper bound strictly below κ. This covers strong limits,
their successors, and ℵ₂ under CH. Independently, at ℵ₂ it also suffices
that one can densely decide every countable family of tests. In both
arguments we only use a small family of representatives for each cone.

A test touches a lower set when the test has an extension in that set.
Only the contacts with proper initial segments of the test list need
to be recorded. Localize failure of simultaneous splitting to a cone
in which disjoint lower sets cannot have identical contacts. Then
iterate a disjoint decomposition there to produce exactly such a pair.
-/

namespace OMA.R_mo_168463_R1

open Cardinal OMA.S_mo_168463

universe u

/-- Simultaneous splitting of an uncountable family at regular density when both criteria fail. -/
def H1 : Prop :=
  ∀ (κ : Cardinal.{0}), ℵ₁ < κ → κ.IsRegular →
    ∀ (P : Type) [PartialOrder P], Nonempty P → Separative P → UniformDensity P κ →
    ∀ F : Set P, ℵ₀ < #F → #F < κ →
      (¬ ∃ M : Cardinal.{0}, M < κ ∧ ∀ ν < #F, 2 ^ ν ≤ M) →
      (¬ ∀ S ⊆ F, #S < #F → ∀ x : P, ∃ y ≤ x, ∀ p ∈ S, y ≤ p ∨ Incompatible y p) →
      ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F, CanMeet V p ∧ CanMiss V p

/-- Singular density. Find increasing small families with dense union in
each cone, with a splitter only required at stages outside both criteria. -/
def H2 : Prop :=
  ∀ (κ : Cardinal.{0}), ℵ₁ < κ → ¬ κ.IsRegular →
    ∀ (P : Type) [PartialOrder P], Nonempty P → Separative P → UniformDensity P κ →
    ∀ a : P, ∃ F : κ.ord.ToType → Set P, Monotone F ∧
      (∀ p ≤ a, ∃ i, ∃ q ∈ F i, q ≤ p) ∧
      ∀ i, #(F i) < κ ∧ (ℵ₀ < #(F i) →
        (¬ ∃ M : Cardinal.{0}, M < κ ∧ ∀ ν < #(F i), 2 ^ ν ≤ M) →
        (¬ ∀ S ⊆ F i, #S < #(F i) → ∀ x : P, ∃ y ≤ x, ∀ p ∈ S, y ≤ p ∨ Incompatible y p) →
        ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F i, CanMeet V p ∧ CanMiss V p)

variable {κ : Cardinal.{u}} {P : Type u} [PartialOrder P] {I : Type u}

/-- One stage of the construction. If every extension of the selected
reserve contained some reserve, their range restricted to the cone
would be a dense subset of cardinality below κ. -/
lemma advance (sep : Separative P) (den : UniformDensity P κ)
    {I : Type u} (hI : #I < κ) (r : I → P) (i : I) :
    ∃ x : P, ∃ s : I → P, x ≤ r i ∧ s ≤ r ∧ ∀ j, Incompatible (s j) x := by
  classical
  have h : ∃ x ≤ r i, ∀ j, ¬ r j ≤ x := by
    by_contra! bad
    have hd : DenseBelow (r i) (Set.range r ∩ Set.Iic (r i)) := by
      refine ⟨Set.inter_subset_right, fun q hq => ?_⟩
      obtain ⟨j,hj⟩ := bad q hq
      exact ⟨r j, ⟨⟨j,rfl⟩,hj.trans hq⟩, hj⟩
    exact (not_le_of_gt hI) (((den (r i)).2 _ hd).trans
      ((mk_le_mk_of_subset Set.inter_subset_left).trans mk_range_le))
  obtain ⟨x,hx,h⟩ := h
  choose s hs ht using fun j => sep (r j) x (h j)
  exact ⟨x,s,hx,hs,ht⟩

/-- Split a countable family at once. Two tagged occurrences are scheduled
for each member. All selected witnesses are pairwise incompatible. -/
lemma countable_split (sep : Separative P) (den : UniformDensity P κ)
    (F : Set P) (hF : #F < κ) (hc : #F ≤ ℵ₀) :
    ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F, CanMeet V p ∧ CanMiss V p := by
  classical
  rcases F.eq_empty_or_nonempty with he | he
  · subst F
    exact ⟨∅, fun _ _ _ h => h, by simp⟩
  have : Nonempty F := he.to_subtype
  have : Countable F := mk_le_aleph0_iff.mp hc
  obtain ⟨schedule, onto⟩ := exists_surjective_nat (F × Bool)
  choose pick nextR hpick hnext hinc using
    fun (n : ℕ) (r : F → P) => advance sep den hF r (schedule n).1
  let R : ℕ → F → P := Nat.rec (motive := fun _ => F → P) Subtype.val nextR
  let x : ℕ → P := fun n => pick n (R n)
  have anti : Antitone R := antitone_nat_of_succ_le fun n => hnext n (R n)
  have below (n : ℕ) : x n ≤ (schedule n).1.val :=
    (hpick n (R n)).trans (anti (Nat.zero_le n) _)
  have apart (m n : ℕ) (hmn : m < n) : Incompatible (x n) (x m) := by
    rintro ⟨y,hy,hz⟩
    have sub : x n ≤ R (m+1) (schedule n).1 :=
      (hpick n (R n)).trans (anti hmn _)
    exact hinc m (R m) (schedule n).1 ⟨y,hy.trans sub,hz⟩
  refine ⟨{q | ∃ n, (schedule n).2 = true ∧ q ≤ x n}, ?_, ?_⟩
  · rintro u v huv ⟨n, hn, hv⟩
    exact ⟨n,hn,huv.trans hv⟩
  · intro p hp
    obtain ⟨m,hm⟩ := onto (⟨p,hp⟩,true)
    obtain ⟨n,hn⟩ := onto (⟨p,hp⟩,false)
    have hm' := below m
    have hn' := below n
    rw [hm] at hm'
    rw [hn] at hn'
    refine ⟨⟨x m,hm',m,by rw [hm],le_rfl⟩,x n,hn',?_⟩
    rintro y hy ⟨k,hk,hyk⟩
    rcases lt_trichotomy k n with h | h | h
    · exact apart k n h ⟨y,hy,hyk⟩
    · subst k
      simp [hn] at hk
    · exact apart n k h ⟨y,hyk,hy⟩

/-- An increasing cover with dense union lets every cone be split at all
sufficiently late stages, which suffices for arbitrary unbounded X. -/
lemma from_cover (sep : Separative P) (den : UniformDensity P κ) (a : P)
    (F : κ.ord.ToType → Set P) (inc : Monotone F)
    (hd : ∀ p ≤ a, ∃ i, ∃ q ∈ F i, q ≤ p)
    (hs : ∀ i, #(F i) < κ ∧ (ℵ₀ < #(F i) →
        ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F i, CanMeet V p ∧ CanMiss V p)) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p ≤ a,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  classical
  have all (i : κ.ord.ToType) :
      ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F i, CanMeet V p ∧ CanMiss V p := by
    rcases le_or_gt (#(F i)) ℵ₀ with h | h
    · exact countable_split sep den (F i) (hs i).1 h
    · exact (hs i).2 h
  choose U hlu hU using all
  refine ⟨U,hlu,?_⟩
  intro X hX p hp
  obtain ⟨j,q,hq,hqp⟩ := hd p hp
  obtain ⟨i,hi,hji⟩ := hX j
  obtain ⟨⟨x,hx,hpos⟩,⟨y,hy,hneg⟩⟩ := hU i q (inc hji hq)
  exact ⟨⟨i,hi,x,hx.trans hqp,hpos⟩,i,hi,y,hy.trans hqp,hneg⟩

lemma initial_segments (hκ : ℵ₀ ≤ κ) (sep : Separative P) (den : UniformDensity P κ)
    (hbig : ∀ F : Set P, ℵ₀ < #F → #F < κ →
      ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F, CanMeet V p ∧ CanMiss V p)
    (a : P) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p ≤ a,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  classical
  obtain ⟨D,hd,hcard⟩ := (den a).1
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans hcard.symm)
  let f := fun i => (e i).val
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ
  apply from_cover sep den a (fun i => f '' Set.Iio i)
  · exact fun i j hij => Set.image_mono (Set.Iio_subset_Iio hij)
  · intro p hp
    obtain ⟨q,hq,hqp⟩ := hd.2 p hp
    obtain ⟨i,rfl'⟩ := e.surjective ⟨q,hq⟩
    obtain ⟨j,hij⟩ := exists_gt i
    exact ⟨j,q,⟨i,hij,congrArg Subtype.val rfl'⟩,hqp⟩
  · intro i
    have card : #(Set.Iio i) < κ := by
      simpa using (Cardinal.mk_Iio_lt i (by simp))
    have small : #(f '' Set.Iio i) < κ := lt_of_le_of_lt Cardinal.mk_image_le card
    exact ⟨small,fun h => hbig _ h small⟩

lemma combine (localNames : ∀ a : P,
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p ≤ a,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p)) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  classical
  choose U hlow hu using localNames
  obtain ⟨A,hA,_⟩ := (IsChain.empty (r := @Incompatible P _)).exists_maxChain
  have predense (p : P) : ∃ a ∈ A, ∃ q ≤ p, q ≤ a := by
    by_contra! bad
    have h : IsChain Incompatible (insert p A) := by
      exact hA.1.insert fun b hb _ => Or.inl fun ⟨t,ht,hb'⟩ => bad b hb t ht hb'
    have hp : p ∈ A := (hA.2 h (Set.subset_insert p A)).symm ▸ Set.mem_insert p A
    exact bad p hp p le_rfl le_rfl
  refine ⟨fun i => {q | ∃ a ∈ A, q ≤ a ∧ q ∈ U a i}, ?_, ?_⟩
  · rintro i p q hpq ⟨a,ha,hqa,hq⟩
    exact ⟨a,ha,hpq.trans hqa,hlow a i hpq hq⟩
  · intro X hX p
    obtain ⟨a,ha,q,hqp,hqa⟩ := predense p
    obtain ⟨⟨i,hi,x,hx,hpos⟩,⟨j,hj,y,hy,hneg⟩⟩ := hu a X hX q hqa
    refine ⟨⟨i,hi,x,hx.trans hqp,a,ha,hx.trans hqa,hpos⟩,j,hj,y,hy.trans hqp,?_⟩
    rintro t ht ⟨b,hb,htb,hmem⟩
    have hta := ht.trans (hy.trans hqa)
    by_cases h : a = b
    · subst b
      exact hneg t ht hmem
    rcases hA.1 ha hb h with hn | hn
    · exact hn ⟨t,hta,htb⟩
    · exact hn ⟨t,htb,hta⟩


/-- In particular the original claim holds at both ℵ₀ and ℵ₁. -/
theorem through_aleph_one (hκ : ℵ₀ ≤ κ) (hsmall : κ ≤ ℵ₁)
    (sep : Separative P) (den : UniformDensity P κ) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  apply combine
  apply initial_segments hκ sep den
  intro F hb hF
  exact False.elim (hb.not_ge (lt_aleph_one_iff.mp (hF.trans_le hsmall)))


/-- If pairs with equal contacts exist arbitrarily far down, a maximal disjoint
collection gives one uniform splitter. -/
lemma assemble (f : I → P)
    (pairs : ∀ a : P, ∃ U V : Set P, IsLowerSet U ∧ IsLowerSet V ∧
      U ⊆ Set.Iic a ∧ V ⊆ Set.Iic a ∧ U.Nonempty ∧ Disjoint U V ∧
      ∀ i, CanMeet U (f i) ↔ CanMeet V (f i)) :
    ∃ U : Set P, IsLowerSet U ∧ ∀ i, CanMeet U (f i) ∧ CanMiss U (f i) := by
  classical
  choose U V hu hv subU subV live apart eq using pairs
  let region (a : P) := U a ∪ V a
  let rel (a b : P) := Disjoint (region a) (region b)
  obtain ⟨A,hA,_⟩ := (IsChain.empty (r := rel)).exists_maxChain
  have meets (i : I) : ∃ a ∈ A, CanMeet (U a) (f i) := by
    by_contra hn
    have h : IsChain rel (insert (f i) A) := by
      refine hA.1.insert fun a ha _ => Or.inl (Set.disjoint_left.mpr ?_)
      intro x hx hxa
      have le : x ≤ f i := hx.elim (fun h => subU _ h) (fun h => subV _ h)
      exact hn ⟨a,ha,hxa.elim (fun h => ⟨x,le,h⟩)
        (fun h => (eq a i).mpr ⟨x,le,h⟩)⟩
    have hm : f i ∈ A :=
      (hA.2 h (Set.subset_insert (f i) A)).symm ▸ Set.mem_insert (f i) A
    obtain ⟨x,hx⟩ := live (f i)
    exact hn ⟨f i,hm,x,subU _ hx,hx⟩
  refine ⟨{x | ∃ a ∈ A, x ∈ U a}, ?_, ?_⟩
  · rintro x y h ⟨a,ha,hy⟩
    exact ⟨a,ha,hu a h hy⟩
  · intro i
    obtain ⟨a,ha,x,hx,hxu⟩ := meets i
    obtain ⟨y,hy,hyv⟩ := (eq a i).mp ⟨x,hx,hxu⟩
    refine ⟨⟨x,hx,a,ha,hxu⟩,y,hy,?_⟩
    rintro t ht ⟨b,hb,htb⟩
    have hta := hv a ht hyv
    by_cases h : a = b
    · subst b
      exact Set.disjoint_left.mp (apart a) htb hta
    rcases hA.1 ha hb h with h' | h'
    · exact Set.disjoint_left.mp h' (Or.inr hta) (Or.inl htb)
    · exact Set.disjoint_left.mp h' (Or.inl htb) (Or.inr hta)


/-- In a cone with no disjoint pair of equal contacts, antichains have
size at most the number of tests. Throw out every small support, then
pick one cell per large support. Each large support still has a cell
left over, giving two colors with the same contacts. -/
lemma width (f : I → P) (hi : ℵ₀ ≤ #I) (d : P)
    (bad : ∀ U V : Set P, IsLowerSet U → IsLowerSet V →
      U ⊆ Set.Iic d → V ⊆ Set.Iic d → U.Nonempty → Disjoint U V →
      (∀ i, CanMeet U (f i) ↔ CanMeet V (f i)) → False)
    (A : Set P) (sub : A ⊆ Set.Iic d)
    (anti : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Incompatible x y) : #A ≤ #I := by
  classical
  by_contra! big
  let D (i : I) := {x ∈ A | CanMeet (Set.Iic x) (f i)}
  let small := {i | #(D i) ≤ #I}
  let B := ⋃ i ∈ small, D i
  have hb : #B ≤ #I := by
    refine (mk_biUnion_le D small).trans ?_
    exact (mul_le_mul' (mk_subtype_le _) (ciSup_le' fun i => i.property)).trans
      (mul_eq_self hi).le
  have pick (i : {i // #I < #(D i)}) : ∃ x ∈ D i, x ∉ B := by
    apply Set.not_subset.mp
    exact fun h => i.property.not_ge ((mk_le_mk_of_subset h).trans hb)
  choose b hD hB using pick
  let V := Set.range b
  have hv : #V ≤ #I := mk_range_le.trans (mk_subtype_le _)
  have hs : #(B ∪ V : Set P) ≤ #I :=
    (mk_union_le _ _).trans ((add_le_add hb hv).trans (add_eq_self hi).le)
  let U := A \ (B ∪ V)
  have hu : U.Nonempty :=
    Set.not_subset.mp fun h => big.not_ge ((mk_le_mk_of_subset h).trans hs)
  have va : V ⊆ A := by
    rintro x ⟨i,rfl⟩
    exact (hD i).1
  let down (S : Set P) := {t | ∃ x ∈ S, t ≤ x}
  have low (S) : IsLowerSet (down S) := by
    rintro t u h ⟨x,hx,hu'⟩
    exact ⟨x,hx,h.trans hu'⟩
  have below {S} (h : S ⊆ A) : down S ⊆ Set.Iic d := by
    rintro t ⟨x,hx,ht⟩
    exact le_trans ht (sub (h hx))
  have large {i : I} {x : P} (hx : x ∈ D i) (h : x ∉ B) : #I < #(D i) := by
    by_contra! h'
    exact h (Set.mem_iUnion₂.mpr ⟨i,h',hx⟩)
  refine bad (down U) (down V) (low _) (low _) (below Set.sdiff_subset)
    (below va) ?_ (Set.disjoint_left.mpr ?_) ?_
  · obtain ⟨x,hx⟩ := hu
    exact ⟨x,x,hx,le_rfl⟩
  · rintro t ⟨x,hx,ht⟩ ⟨y,hy,hty⟩
    exact anti x hx.1 y (va hy) (fun e => hx.2 (Or.inr (e.symm ▸ hy))) ⟨t,ht,hty⟩
  · intro i
    constructor
    · rintro ⟨t,ht,x,hx,htx⟩
      let j : {i // #I < #(D i)} :=
        ⟨i,large ⟨hx.1,t,ht,htx⟩ (fun h => hx.2 (Or.inl h))⟩
      obtain ⟨u,hu',hu''⟩ := (hD j).2
      exact ⟨u,hu',b j,⟨j,rfl⟩,hu''⟩
    · rintro ⟨t,ht,x,⟨j,rfl⟩,htx⟩
      have h : #I < #(D i) := large ⟨(hD j).1,t,ht,htx⟩ (hB j)
      obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp
        (show ¬ D i ⊆ B ∪ V from fun h' => h.not_ge ((mk_le_mk_of_subset h').trans hs))
      obtain ⟨u,hu',hu''⟩ := hy.2
      exact ⟨u,hu',y,⟨hy.1,hy'⟩,hu''⟩

variable [LinearOrder I]

/-- A maximal antichain of simultaneous decisions supplies a small list of
representatives. Here the bound comes from width, independently of 2^ν. -/
lemma representatives_of_decisions (f : I → P) (hi : ℵ₀ ≤ #I) (hiκ : #I < κ)
    (decide : ∀ k : I, ∀ x : P, ∃ y ≤ x, ∀ i, i < k → y ≤ f i ∨ Incompatible y (f i))
    (d : P)
    (bad : ∀ U V : Set P, IsLowerSet U → IsLowerSet V →
      U ⊆ Set.Iic d → V ⊆ Set.Iic d → U.Nonempty → Disjoint U V →
      (∀ i, CanMeet U (f i) ↔ CanMeet V (f i)) → False) :
    ∀ a : P, a ≤ d → ∃ S : Set P, #S < κ ∧
      ∀ (r i k : I) (x : P), x ≤ a → x ≤ f r → x ≤ f i →
        ∃ b ∈ S, b ≤ a ∧ b ≤ f r ∧ b ≤ f i ∧
          ∀ j, j < k → CanMeet (Set.Iic b) (f j) → CanMeet (Set.Iic x) (f j) := by
  classical
  intro a ha
  let L := I × I × I
  let good (w : L) := {x : P | x ≤ a ∧ x ≤ f w.1 ∧ x ≤ f w.2.1 ∧
    ∀ i, i < w.2.2 → x ≤ f i ∨ Incompatible x (f i)}
  have aux (w : L) : ∃ D : Set P, #D ≤ #I ∧ D ⊆ good w ∧
      ∀ x ∈ good w, ∃ b ∈ D, ∃ t ≤ b, t ≤ x := by
    let rel (p q : good w) := Incompatible p.val q.val
    obtain ⟨A,hA,_⟩ := (IsChain.empty (r := rel)).exists_maxChain
    let D := Subtype.val '' A
    have sub : D ⊆ good w := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    refine ⟨D,width f hi d bad D (fun _ h => (sub h).1.trans ha) ?_,sub,?_⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
      rcases hA.1 hx hy (fun e => h (congrArg Subtype.val e)) with hxy | hyx
      · exact hxy
      · exact fun ⟨t,ht,ht'⟩ => hyx ⟨t,ht',ht⟩
    · intro x hx
      let u : good w := ⟨x,hx⟩
      by_contra hn
      have h : IsChain rel (insert u A) :=
        hA.1.insert fun b hb _ => Or.inr fun ht => hn ⟨b.val,⟨b,hb,rfl⟩,ht⟩
      have hu : u ∈ A := (hA.2 h (Set.subset_insert u A)).symm ▸ Set.mem_insert u A
      exact hn ⟨x,⟨u,hu,rfl⟩,x,le_rfl,le_rfl⟩
  choose D size sub dense using aux
  refine ⟨⋃ w, D w,?_,?_⟩
  · have card : #L = #I := by simp only [L,mk_prod,lift_id,mul_eq_self hi]
    refine lt_of_le_of_lt ((mk_iUnion_le D).trans ?_) hiκ
    rw [card]
    exact (mul_le_mul' le_rfl (ciSup_le' size)).trans (mul_eq_self hi).le
  · intro r i k x hx hr hi'
    obtain ⟨y,hy,hd⟩ := decide k x
    let w : L := (r,i,k)
    obtain ⟨b,hb,t,ht,hty⟩ := dense w y ⟨hy.trans hx,hy.trans hr,hy.trans hi',hd⟩
    obtain ⟨hba,hbr,hbi,hdec⟩ := sub w hb
    refine ⟨b,Set.mem_iUnion.mpr ⟨w,hb⟩,hba,hbr,hbi,?_⟩
    rintro j hj ⟨v,hv,hvb⟩
    rcases hdec j hj with h | h
    · exact ⟨t,ht.trans h,hty.trans hy⟩
    · exact False.elim (h ⟨v,hvb,hv⟩)

/-- A different source of representatives. Record all possible contact
sets on each proper initial segment, with two designated tests. -/
lemma representatives_of_powers
    (f : I → P) (small : #((Σ i : I, Set (Set.Iio i)) × I × I) < κ) (d : P) :
    ∀ a : P, a ≤ d → ∃ S : Set P, #S < κ ∧
      ∀ (r i k : I) (x : P), x ≤ a → x ≤ f r → x ≤ f i →
        ∃ b ∈ S, b ≤ a ∧ b ≤ f r ∧ b ≤ f i ∧
          ∀ j, j < k → CanMeet (Set.Iic b) (f j) → CanMeet (Set.Iic x) (f j) := by
  classical
  intro a _
  let T (x : P) := {i | CanMeet (Set.Iic x) (f i)}
  let B (w : (Σ i : I, Set (Set.Iio i)) × I × I) : Set P :=
    {x | x ≤ a ∧ x ≤ f w.2.1 ∧ x ≤ f w.2.2 ∧
      ∀ i (hi : i < w.1.1), i ∈ T x → (⟨i,hi⟩ : Set.Iio w.1.1) ∈ w.1.2}
  have choices (w) : ∃ x : P, (B w).Nonempty → x ∈ B w := by
    by_cases h : (B w).Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨a,fun h' => False.elim (h h')⟩
  choose b hb using choices
  refine ⟨Set.range b,lt_of_le_of_lt mk_range_le small,?_⟩
  intro r i k x hx hr hi
  let w : (Σ j : I, Set (Set.Iio j)) × I × I := (⟨k,{u | u.val ∈ T x}⟩,r,i)
  have hbw : b w ∈ B w := hb w ⟨x,hx,hr,hi,fun _ _ ht => ht⟩
  exact ⟨b w,⟨w,rfl⟩,hbw.1,hbw.2.1,hbw.2.2.1,fun j hj => hbw.2.2.2 j hj⟩

variable [WellFoundedLT I] [NoMaxOrder I]

/-- Within a cone d admitting no equal pair, choose a central lower
set C below a. Each other piece is indexed by the first test outside
the contacts of C. Its index is at least the prescribed cutoff. -/
lemma local_pieces (sep : Separative P) (den : UniformDensity P κ)
    (f : I → P)
    (d : P)
    (bad : ∀ U V : Set P, IsLowerSet U → IsLowerSet V →
      U ⊆ Set.Iic d → V ⊆ Set.Iic d → U.Nonempty → Disjoint U V →
      (∀ i, CanMeet U (f i) ↔ CanMeet V (f i)) → False)
    (supply : ∀ a : P, a ≤ d → ∃ S : Set P, #S < κ ∧
      ∀ (r i k : I) (x : P), x ≤ a → x ≤ f r → x ≤ f i →
        ∃ b ∈ S, b ≤ a ∧ b ≤ f r ∧ b ≤ f i ∧
          ∀ j, j < k → CanMeet (Set.Iic b) (f j) → CanMeet (Set.Iic x) (f j))
    (a : P) (ha : a ≤ d) (cut : I) :
    ∃ (C : Set P) (Z : I → Set P), C.Nonempty ∧ IsLowerSet C ∧ C ⊆ Set.Iic a ∧
      (∀ i, IsLowerSet (Z i) ∧ Z i ⊆ Set.Iic a ∧ Disjoint C (Z i)) ∧
      (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
      (∀ i, CanMeet C (f i) → ∃ j, i < j ∧ CanMeet (Z j) (f i)) ∧
      (∀ i j, i < cut → CanMeet (Z j) (f i) → CanMeet C (f i)) := by
  classical
  let T (x : P) := {i | CanMeet (Set.Iic x) (f i)}
  have mono {x y : P} (h : x ≤ y) : T x ⊆ T y := by
    rintro i ⟨t,ht,hx⟩
    exact ⟨t,ht,le_trans hx h⟩
  obtain ⟨S,small,rep⟩ := supply a ha
  obtain ⟨s,hs,avoid⟩ : ∃ s ≤ a, ∀ b ∈ S, ¬ b ≤ s := by
    by_contra! h
    have hd : DenseBelow a (S ∩ Set.Iic a) := by
      refine ⟨Set.inter_subset_right, fun x hx => ?_⟩
      obtain ⟨b,hb,hw⟩ := h x hx
      exact ⟨b,⟨hb,hw.trans hx⟩,hw⟩
    exact small.not_ge (((den a).2 _ hd).trans (mk_le_mk_of_subset Set.inter_subset_left))
  let V : Set P := {x | x ≤ a ∧ T x ⊆ T s ∧ Incompatible x s}
  have hv : IsLowerSet V := by
    rintro x y h ⟨hy,hT,hinc⟩
    exact ⟨h.trans hy,(mono h).trans hT,fun ⟨t,ht,hts⟩ => hinc ⟨t,ht.trans h,hts⟩⟩
  have pick : ∃ r, r ∈ T s ∧ ¬ CanMeet V (f r) := by
    by_contra! h
    apply bad (Set.Iic s) V (isLowerSet_Iic s) hv (Set.Iic_subset_Iic.mpr (hs.trans ha))
      (fun _ hx => hx.1.trans ha) ⟨s,le_rfl⟩
    · exact Set.disjoint_left.mpr fun {x} hx hx' => hx'.2.2 ⟨x,le_rfl,hx⟩
    · intro i
      refine ⟨h i, ?_⟩
      rintro ⟨x,hx,hx'⟩
      exact hx'.2.1 (show i ∈ T x from ⟨x,hx,le_rfl⟩)
  obtain ⟨r,⟨t,ht,hts⟩,miss⟩ := pick
  let C : Set P := {x | x ≤ a ∧ x ≤ f r ∧ T x ⊆ T s}
  have lc : IsLowerSet C := by
    rintro x y h ⟨hy,hr,hT⟩
    exact ⟨h.trans hy,h.trans hr,(mono h).trans hT⟩
  have cs (x : P) (hx : x ∈ C) : x ≤ s := by
    by_contra h
    obtain ⟨y,hy,inc⟩ := sep _ _ h
    exact miss ⟨y,hy.trans hx.2.1,hy.trans hx.1,(mono hy).trans hx.2.2,inc⟩
  let Z (j : I) : Set P := {x | x ≤ a ∧ x ≤ f j ∧ ¬ CanMeet C (f j) ∧
      cut ≤ j ∧ ∀ i, i < j → i ∈ T x → CanMeet C (f i)}
  refine ⟨C,Z,⟨t,le_trans hts hs,ht,mono hts⟩,lc,fun _ hx => hx.1,?_,?_,?_,?_⟩
  · intro j
    refine ⟨?_, fun _ hx => hx.1, Set.disjoint_left.mpr ?_⟩
    · rintro x y h ⟨hy,hj,hno,hcut,hprev⟩
      exact ⟨h.trans hy,h.trans hj,hno,hcut,fun i hi hm => hprev i hi (mono h hm)⟩
    · exact fun {x} hc hz => hz.2.2.1 ⟨x,hz.2.1,hc⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.2.2.1 (hj.2.2.2.2 _ h ⟨x,hi.2.1,le_rfl⟩)
    · exact hj.2.2.1 (hi.2.2.2.2 _ h ⟨x,hj.2.1,le_rfl⟩)
  · rintro i ⟨x,hxi,hx⟩
    obtain ⟨k,hk⟩ := exists_gt (max i cut)
    obtain ⟨b,hb,hba,hbr,hbi,hback⟩ := rep r i k x hx.1 hx.2.1 hxi
    have witness : ∃ j, j ∈ T b ∧ ¬ CanMeet C (f j) := by
      by_contra! hn
      apply avoid b hb
      apply cs
      refine ⟨hba,hbr,?_⟩
      intro j hj
      obtain ⟨y,hy,hcy⟩ := hn j hj
      exact ⟨y,hy,cs y hcy⟩
    obtain ⟨j,⟨⟨y,hy,hyb⟩,hmiss⟩,least⟩ :=
      wellFounded_lt.has_min {j | j ∈ T b ∧ ¬ CanMeet C (f j)} witness
    have hkj : k ≤ j := by
      by_contra! h
      obtain ⟨v,hv,hvx⟩ := hback j h ⟨y,hy,hyb⟩
      exact hmiss ⟨v,hv,lc hvx hx⟩
    have hij := lt_of_lt_of_le hk hkj
    refine ⟨j,(max_lt_iff.mp hij).1,y,le_trans hyb hbi,
      le_trans hyb hba,hy,hmiss,(max_lt_iff.mp hij).2.le,?_⟩
    intro l hlj hl
    by_contra h
    exact least l ⟨mono hyb hl,h⟩ hlj
  · rintro i j h ⟨x,hx,hz⟩
    exact hz.2.2.2.2 i (h.trans_le hz.2.2.2.1) ⟨x,hx,le_rfl⟩

/-- Repeat the local construction inside the old pieces. Choose disjoint
regions maximally, so any old contact with index below its piece index
is retained by the new central set. -/
lemma refine_pieces (sep : Separative P) (den : UniformDensity P κ)
    (f : I → P)
    (d : P)
    (bad : ∀ U V : Set P, IsLowerSet U → IsLowerSet V →
      U ⊆ Set.Iic d → V ⊆ Set.Iic d → U.Nonempty → Disjoint U V →
      (∀ i, CanMeet U (f i) ↔ CanMeet V (f i)) → False)
    (supply : ∀ a : P, a ≤ d → ∃ S : Set P, #S < κ ∧
      ∀ (r i k : I) (x : P), x ≤ a → x ≤ f r → x ≤ f i →
        ∃ b ∈ S, b ≤ a ∧ b ≤ f r ∧ b ≤ f i ∧
          ∀ j, j < k → CanMeet (Set.Iic b) (f j) → CanMeet (Set.Iic x) (f j))
    (Y : I → Set P) (hy : ∀ i, IsLowerSet (Y i)) (yd : ∀ i, Y i ⊆ Set.Iic d)
    (apart : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)) :
    ∃ (C : Set P) (Z : I → Set P), IsLowerSet C ∧ C ⊆ ⋃ i, Y i ∧
      (∀ i, IsLowerSet (Z i) ∧ Z i ⊆ ⋃ j, Y j ∧ Disjoint C (Z i)) ∧
      (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
      (∀ i, CanMeet C (f i) → ∃ j, i < j ∧ CanMeet (Z j) (f i)) ∧
      (∀ i j, i < j → CanMeet (Y j) (f i) → CanMeet C (f i)) := by
  classical
  let J := Σ j : I, Y j
  choose c z live lc sc hz dz forward back using fun a : J =>
    local_pieces sep den f d bad supply a.2.val (yd _ a.2.property) a.1
  let R (a : J) := c a ∪ ⋃ j, z a j
  have below (a : J) : R a ⊆ Set.Iic a.2.val := by
    refine Set.union_subset (sc a) (Set.iUnion_subset fun j => (hz a j).2.1)
  have old (a : J) : R a ⊆ Y a.1 :=
    fun _ hx => hy _ (below a hx) a.2.property
  have inc (a : J) (j : I) : z a j ⊆ R a :=
    fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨j,hx⟩)
  let rel (a b : J) := Disjoint (R a) (R b)
  obtain ⟨A,hA,_⟩ := (IsChain.empty (r := rel)).exists_maxChain
  have unique {a b : J} (ha : a ∈ A) (hb : b ∈ A) {x : P}
      (hx : x ∈ R a) (hx' : x ∈ R b) : a = b := by
    by_contra h
    rcases hA.1 ha hb h with h' | h'
    · exact Set.disjoint_left.mp h' hx hx'
    · exact Set.disjoint_left.mp h' hx' hx
  have dense (a : J) : ∃ b ∈ A, ∃ x ∈ R a, x ∈ R b := by
    by_contra hn
    have h : IsChain rel (insert a A) :=
      hA.1.insert fun b hb _ => Or.inl (Set.disjoint_left.mpr
        fun {x} hxa hxb => hn ⟨b,hb,x,hxa,hxb⟩)
    have ha : a ∈ A := (hA.2 h (Set.subset_insert a A)).symm ▸ Set.mem_insert a A
    obtain ⟨x,hx⟩ := live a
    exact hn ⟨a,ha,x,Or.inl hx,Or.inl hx⟩
  refine ⟨{x | ∃ a ∈ A, x ∈ c a},fun j => {x | ∃ a ∈ A, x ∈ z a j},?_,?_,?_,?_,?_,?_⟩
  · rintro x y h ⟨a,ha,hy'⟩
    exact ⟨a,ha,lc a h hy'⟩
  · rintro x ⟨a,_,hx⟩
    exact Set.mem_iUnion.mpr ⟨a.1,old a (Or.inl hx)⟩
  · intro j
    refine ⟨?_,?_,Set.disjoint_left.mpr ?_⟩
    · rintro x y h ⟨a,ha,hy'⟩
      exact ⟨a,ha,(hz a j).1 h hy'⟩
    · rintro x ⟨a,_,hx⟩
      exact Set.mem_iUnion.mpr ⟨a.1,old a (inc a j hx)⟩
    · rintro x ⟨a,ha,hx⟩ ⟨b,hb,hx'⟩
      obtain rfl := unique ha hb (Or.inl hx) (inc b j hx')
      exact Set.disjoint_left.mp (hz a j).2.2 hx hx'
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha,hx⟩ ⟨b,hb,hx'⟩
    obtain rfl := unique ha hb (inc a i hx) (inc b j hx')
    exact Set.disjoint_left.mp (dz a i j hij) hx hx'
  · rintro i ⟨x,hx,a,ha,hxc⟩
    obtain ⟨j,hij,y,hy,hyz⟩ := forward a i ⟨x,hx,hxc⟩
    exact ⟨j,hij,y,hy,a,ha,hyz⟩
  · rintro i j hij ⟨x,hxi,hx⟩
    let a : J := ⟨j,x,hx⟩
    obtain ⟨b,hb,t,hta,htb⟩ := dense a
    have ht : t ≤ f i := le_trans (below a hta) hxi
    have h : j = b.1 := by
      by_contra h
      exact Set.disjoint_left.mp (apart j b.1 h) (old a hta) (old b htb)
    have hit : CanMeet (c b) (f i) := by
      rcases htb with hc | hz'
      · exact ⟨t,ht,hc⟩
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hz'
      exact back b i l (h ▸ hij) ⟨t,ht,hl⟩
    obtain ⟨y,hy',hyc⟩ := hit
    exact ⟨y,hy',b,hb,hyc⟩

/-- Iterate refinement. The central sets are pairwise disjoint and their
contacts increase, so the even and odd unions have identical contacts. -/
lemma split_indexed (sep : Separative P) (den : UniformDensity P κ)
    (f : I → P) (i₀ : I)
    (provide : ∀ d : P, (∀ U V : Set P, IsLowerSet U → IsLowerSet V →
      U ⊆ Set.Iic d → V ⊆ Set.Iic d → U.Nonempty → Disjoint U V →
      (∀ i, CanMeet U (f i) ↔ CanMeet V (f i)) → False) →
      ∀ a : P, a ≤ d → ∃ S : Set P, #S < κ ∧
        ∀ (r i k : I) (x : P), x ≤ a → x ≤ f r → x ≤ f i →
          ∃ b ∈ S, b ≤ a ∧ b ≤ f r ∧ b ≤ f i ∧
            ∀ j, j < k → CanMeet (Set.Iic b) (f j) → CanMeet (Set.Iic x) (f j)) :
    ∃ U : Set P, IsLowerSet U ∧ ∀ i, CanMeet U (f i) ∧ CanMiss U (f i) := by
  classical
  apply assemble f
  intro d
  by_contra impossible
  have bad : ∀ U V : Set P, IsLowerSet U → IsLowerSet V →
      U ⊆ Set.Iic d → V ⊆ Set.Iic d → U.Nonempty → Disjoint U V →
      (∀ i, CanMeet U (f i) ↔ CanMeet V (f i)) → False :=
    fun U V hu hv su sv h hd he => impossible ⟨U,V,hu,hv,su,sv,h,hd,he⟩
  have supply := provide d bad
  let State := {s : Set P × (I → Set P) //
    IsLowerSet s.1 ∧ s.1 ⊆ Set.Iic d ∧
    (∀ i, IsLowerSet (s.2 i) ∧ s.2 i ⊆ Set.Iic d ∧ Disjoint s.1 (s.2 i)) ∧
    (∀ i j, i ≠ j → Disjoint (s.2 i) (s.2 j)) ∧
    (∀ i, CanMeet s.1 (f i) → ∃ j, i < j ∧ CanMeet (s.2 j) (f i))}
  let rest (s : State) := ⋃ j, s.val.2 j
  have step (s : State) : ∃ t : State, t.val.1 ⊆ rest s ∧ rest t ⊆ rest s ∧
      ∀ i, CanMeet s.val.1 (f i) → CanMeet t.val.1 (f i) := by
    obtain ⟨_,_,hy,dis,fw⟩ := s.property
    obtain ⟨C,Z,lc,sc,hz,dz,forward,back⟩ :=
      refine_pieces sep den f d bad supply s.val.2 (fun i => (hy i).1)
        (fun i => (hy i).2.1) dis
    have sub : rest s ⊆ Set.Iic d := Set.iUnion_subset fun i => (hy i).2.1
    refine ⟨⟨(C,Z),lc,sc.trans sub,fun i =>
      ⟨(hz i).1,(hz i).2.1.trans sub,(hz i).2.2⟩,dz,forward⟩,sc,
      Set.iUnion_subset fun i => (hz i).2.1,?_⟩
    intro i hi
    obtain ⟨j,hij,hj⟩ := fw i hi
    exact back i j hij hj
  obtain ⟨C,Z,live,hc,sc,hz,dz,fw,_⟩ := local_pieces sep den f d bad supply d le_rfl i₀
  let start : State := ⟨(C,Z),hc,sc,hz,dz,fw⟩
  choose advance subC subZ grow using step
  let seq (n : ℕ) := advance^[n] start
  let W (n : ℕ) := (seq n).val.1
  have succ (n : ℕ) : seq (n + 1) = advance (seq n) := Function.iterate_succ_apply' _ _ _
  have dec : Antitone (fun n => rest (seq n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [succ]
    exact subZ _
  have apart {m n : ℕ} (h : m < n) : Disjoint (W m) (W n) := by
    obtain _ | n := n
    · omega
    have hn : W (n+1) ⊆ rest (seq m) := by
      unfold W
      rw [succ]
      exact (subC (seq n)).trans (dec (Nat.le_of_lt_succ h))
    apply Set.disjoint_left.mpr
    intro x hm hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hn hx)
    exact Set.disjoint_left.mp ((seq m).property.2.2.1 j).2.2 hm hj
  let color (r : ℕ) := {x | ∃ n : ℕ, n % 2 = r ∧ x ∈ W n}
  have lc (r : ℕ) : IsLowerSet (color r) := by
    rintro x y h ⟨n,hn,hy⟩
    exact ⟨n,hn,(seq n).property.1 h hy⟩
  have sub (r : ℕ) : color r ⊆ Set.Iic d := by
    rintro x ⟨n,_,hx⟩
    exact (seq n).property.2.1 hx
  have flip (i : I) (r t : ℕ) (h : ∀ n : ℕ, n % 2 = r → (n+1) % 2 = t)
      (hit : CanMeet (color r) (f i)) : CanMeet (color t) (f i) := by
    obtain ⟨x,hx,n,hn,hw⟩ := hit
    have ht : CanMeet (W (n+1)) (f i) := by
      unfold W
      rw [succ]
      exact grow _ i ⟨x,hx,hw⟩
    obtain ⟨y,hy,hyw⟩ := ht
    exact ⟨y,hy,n+1,h n hn,hyw⟩
  refine bad (color 0) (color 1) (lc _) (lc _) (sub _) (sub _) ?_
    (Set.disjoint_left.mpr ?_) (fun i => ⟨flip i 0 1 (by omega),flip i 1 0 (by omega)⟩)
  · obtain ⟨x,hx⟩ := live
    exact ⟨x,0,rfl,hx⟩
  · rintro x ⟨m,hm,hxm⟩ ⟨n,hn,hxn⟩
    rcases lt_or_gt_of_ne (show m ≠ n by omega) with h | h
    · exact Set.disjoint_left.mp (apart h) hxm hxn
    · exact Set.disjoint_left.mp (apart h) hxn hxm

/-- Only powers at cardinals strictly smaller than the size of F are
needed. Their common bound is significant for a singular density. -/
lemma bounded_split (sep : Separative P) (den : UniformDensity P κ)
    (F : Set P) (hu : ℵ₀ < #F) (hF : #F < κ)
    (bounds : ∃ M : Cardinal.{u}, M < κ ∧ ∀ ν < #F, 2 ^ ν ≤ M) :
    ∃ U : Set P, IsLowerSet U ∧ ∀ p ∈ F, CanMeet U p ∧ CanMiss U p := by
  classical
  obtain ⟨M,hM,hpow⟩ := bounds
  have hκ := (hu.trans hF).le
  have : NoMaxOrder (#F).ord.ToType := Cardinal.noMaxOrder hu.le
  let J := (#F).ord.ToType
  have hj : #J = #F := Cardinal.mk_ord_toType _
  have small : #((Σ i : J, Set (Set.Iio i)) × J × J) < κ := by
    simp only [mk_prod, lift_id, mk_sigma, mk_set, hj]
    refine mul_lt_of_lt hκ ?_ (mul_lt_of_lt hκ hF hF)
    have hsum : (sum fun i : J => 2 ^ #(Set.Iio i)) ≤ sum (fun _ : J => M) := by
      apply sum_le_sum
      intro i
      apply hpow
      simpa [J] using Cardinal.mk_Iio_lt i (by simp [J])
    refine hsum.trans_lt ?_
    rw [sum_const,lift_id,lift_id,hj]
    exact mul_lt_of_lt hκ hF hM
  obtain ⟨e⟩ := Cardinal.eq.mp hj
  obtain ⟨i₀⟩ := mk_ne_zero_iff.mp (show #J ≠ 0 by rw [hj]; exact (aleph0_pos.trans hu).ne')
  obtain ⟨U,lo,hit⟩ := split_indexed sep den (fun i => (e i).val) i₀
    (fun d _ => representatives_of_powers _ small d)
  refine ⟨U,lo,?_⟩
  intro p hp
  obtain ⟨i,he⟩ := e.surjective ⟨p,hp⟩
  simpa [he] using hit i

/-- If the order admits dense decisions of every strictly smaller
subfamily of F, the cardinal arithmetic bound can be dropped. -/
lemma decisions_split (sep : Separative P) (den : UniformDensity P κ)
    (F : Set P) (hu : ℵ₀ < #F) (hF : #F < κ)
    (decide : ∀ S ⊆ F, #S < #F → ∀ x : P, ∃ y ≤ x, ∀ p ∈ S, y ≤ p ∨ Incompatible y p) :
    ∃ U : Set P, IsLowerSet U ∧ ∀ p ∈ F, CanMeet U p ∧ CanMiss U p := by
  classical
  let J := (#F).ord.ToType
  have hj : #J = #F := Cardinal.mk_ord_toType _
  have : NoMaxOrder (#F).ord.ToType := Cardinal.noMaxOrder hu.le
  obtain ⟨e⟩ := Cardinal.eq.mp hj
  obtain ⟨i₀⟩ := mk_ne_zero_iff.mp (show #J ≠ 0 by rw [hj]; exact (aleph0_pos.trans hu).ne')
  let f (i : J) := (e i).val
  have initial (k : J) (x : P) :
      ∃ y ≤ x, ∀ i, i < k → y ≤ f i ∨ Incompatible y (f i) := by
    have sub : f '' Set.Iio k ⊆ F := by
      rintro _ ⟨i,_,rfl⟩
      exact (e i).property
    have card : #(Set.Iio k) < #F := by
      simpa [J] using Cardinal.mk_Iio_lt k (by simp [J])
    obtain ⟨y,hy,h⟩ := decide _ sub (mk_image_le.trans_lt card) x
    exact ⟨y,hy,fun i hi => h _ ⟨i,hi,rfl⟩⟩
  obtain ⟨U,lo,hit⟩ := split_indexed sep den f i₀
    (representatives_of_decisions f (hu.le.trans hj.ge) (hj.trans_lt hF) initial)
  refine ⟨U,lo,?_⟩
  intro p hp
  obtain ⟨i,he⟩ := e.surjective ⟨p,hp⟩
  simpa [f,he] using hit i

/-- It suffices that each smaller test cardinal has a uniform bound
below κ on all its proper initial power sets. -/
theorem bounded_powers (hκ : ℵ₀ ≤ κ)
    (h : ∀ μ < κ, ∃ M < κ, ∀ ν < μ, 2 ^ ν ≤ M)
    (sep : Separative P) (den : UniformDensity P κ) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  apply combine
  exact initial_segments hκ sep den fun F hu hF => bounded_split sep den F hu hF (h _ hF)

/-- This includes singular strong limits. -/
theorem strong_limit (hκ : ℵ₀ ≤ κ) (limit : κ.IsStrongLimit)
    (sep : Separative P) (den : UniformDensity P κ) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  apply bounded_powers hκ _ sep den
  intro μ hμ
  exact ⟨2 ^ μ,limit.isStrongPrelimit hμ,
    fun _ hν => power_le_power_left (by norm_num) hν.le⟩

theorem successor_strong_limit (hκ : ℵ₀ ≤ κ) (limit : κ.IsStrongLimit)
    (sep : Separative P) (den : UniformDensity P (Order.succ κ)) :
    ∃ U : (Order.succ κ).ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set (Order.succ κ).ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  apply bounded_powers (hκ.trans (Order.le_succ _)) _ sep den
  intro μ hμ
  exact ⟨κ,Order.lt_succ _,fun _ hν =>
    (limit.isStrongPrelimit (hν.trans_le (Order.lt_succ_iff.mp hμ))).le⟩

/-- CH alone suffices at the second uncountable cardinal. -/
theorem aleph_two_CH (ch : 2 ^ (ℵ₀ : Cardinal.{u}) ≤ ℵ₁)
    (sep : Separative P) (den : UniformDensity P (Order.succ ℵ₁)) :
    ∃ U : (Order.succ ℵ₁ : Cardinal.{u}).ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set (Order.succ ℵ₁ : Cardinal.{u}).ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  apply bounded_powers (aleph0_lt_aleph_one.le.trans (Order.le_succ _)) _ sep den
  intro μ hμ
  refine ⟨ℵ₁,Order.lt_succ _,?_⟩
  intro ν hν
  exact (power_le_power_left (by norm_num)
    (lt_aleph_one_iff.mp (hν.trans_le (Order.lt_succ_iff.mp hμ)))).trans ch

/-- A second, arithmetic-free case at ℵ₂. It is enough that every
countable set of conditions can be simultaneously decided below any x. -/
theorem aleph_two_decisions
    (decide : ∀ S : Set P, #S ≤ ℵ₀ → ∀ x : P, ∃ y ≤ x, ∀ p ∈ S, y ≤ p ∨ Incompatible y p)
    (sep : Separative P) (den : UniformDensity P (Order.succ ℵ₁)) :
    ∃ U : (Order.succ ℵ₁ : Cardinal.{u}).ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set (Order.succ ℵ₁ : Cardinal.{u}).ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  apply combine
  apply initial_segments (aleph0_lt_aleph_one.le.trans (Order.le_succ _)) sep den
  intro F hu hF
  apply decisions_split sep den F hu hF
  intro S _ hS
  exact decide S (lt_aleph_one_iff.mp (hS.trans_le (Order.lt_succ_iff.mp hF)))

/-- Only GCH strictly below κ is needed. Finite powers are bounded by ℵ₀. -/
theorem gch_below (hκ : ℵ₀ < κ)
    (gch : ∀ ν < κ, ℵ₀ ≤ ν → 2 ^ ν ≤ Order.succ ν)
    (sep : Separative P) (den : UniformDensity P κ) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  apply bounded_powers hκ.le _ sep den
  intro μ hμ
  refine ⟨max ℵ₀ μ,max_lt hκ hμ,?_⟩
  intro ν hν
  rcases lt_or_ge ν ℵ₀ with h | h
  · exact (isStrongLimit_aleph0.isStrongPrelimit h).le.trans (le_max_left _ _)
  · exact ((gch ν (hν.trans hμ) h).trans (Order.succ_le_of_lt hν)).trans (le_max_right _ _)

theorem main : H1 → H2 → type_of% @OMA.S_mo_168463.main := by
  intro h1 h2 κ hk P inst hP sep den
  rcases le_or_gt κ ℵ₁ with h | h
  · exact through_aleph_one hk h sep den
  apply combine
  by_cases hreg : κ.IsRegular
  · apply initial_segments hk sep den
    intro F hu hF
    by_cases bound : ∃ M < κ, ∀ ν < #F, 2 ^ ν ≤ M
    · exact bounded_split sep den F hu hF bound
    by_cases decide : ∀ S ⊆ F, #S < #F → ∀ x : P, ∃ y ≤ x, ∀ p ∈ S, y ≤ p ∨ Incompatible y p
    · exact decisions_split sep den F hu hF decide
    · exact h1 κ h hreg P hP sep den F hu hF bound decide
  · intro a
    obtain ⟨F,inc,hd,hs⟩ := h2 κ h hreg P hP sep den a
    refine from_cover sep den a F inc hd fun i => ⟨(hs i).1,fun hu => ?_⟩
    by_cases bound : ∃ M < κ, ∀ ν < #(F i), 2 ^ ν ≤ M
    · exact bounded_split sep den _ hu (hs i).1 bound
    by_cases decide : ∀ S ⊆ F i, #S < #(F i) → ∀ x : P,
        ∃ y ≤ x, ∀ p ∈ S, y ≤ p ∨ Incompatible y p
    · exact decisions_split sep den _ hu (hs i).1 decide
    · exact (hs i).2 hu bound decide

end OMA.R_mo_168463_R1
