import OMAStatements.S_mo_279866

open Set Filter MeasureTheory
open OMA.S_mo_279866
namespace RS
open Cardinal
abbrev J := continuum.{0}.ord.ToType
lemma init_small (a : J) : #(Iic a) < 𝔠 := by
  have h : #(Iio a) < 𝔠 := by simpa using (Cardinal.mk_Iio_lt a (by simp))
  rw [← Iio_union_right]
  exact (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt aleph0_le_continuum h (by simpa using one_lt_aleph0.trans aleph0_lt_continuum))
lemma ct_bdd (s : Set J) (hs : s.Countable) : BddAbove s := by
  have hc : ℵ₀ < Order.cof J := by
    change ℵ₀ < Order.cof (continuum.ord.ToType)
    rw [Ordinal.cof_toType]
    by_contra! h
    have h' := Cardinal.lt_power_cof Cardinal.aleph0_le_continuum
    exact (not_le_of_gt h') ((Cardinal.power_le_power_left continuum_ne_zero h).trans_eq (by simp))
  by_contra hn
  have hco : IsCofinal s := fun x => by
    by_contra! h
    exact hn ⟨x,fun a ha => (h a ha).le⟩
  exact hc.not_ge ((Order.cof_le hco).trans (Cardinal.mk_le_aleph0_iff.mpr hs))
lemma rank_exists {X : Type} (e : J ≃ X) (g : J → Equiv.Perm X) :
    ∃ r : X → J, (∀ a, #({x | r x ≤ a} : Set X) < 𝔠) ∧ ∀ j x, j < r x → r (g j x) = r x := by
  classical
  let f : J × Bool → X → X := fun b => if b.2 then g b.1 else (g b.1).symm
  let S (a : J) := range fun p : List (Iic a × Bool) × Iic a => p.1.foldr (fun b => f (b.1.val,b.2)) (e p.2)
  have monoS {a b : J} (hab : a ≤ b) : S a ⊆ S b := by
    rintro x ⟨⟨l,k⟩,rfl⟩
    let m : Iic a → Iic b := fun i => ⟨i.val,i.property.trans hab⟩
    exact ⟨(l.map (fun p => (m p.1,p.2)),m k),by simp [List.foldr_map,m]⟩
  have hS (x : X) : {a | x ∈ S a}.Nonempty := ⟨e.symm x, ⟨([],⟨e.symm x,mem_Iic.mpr le_rfl⟩), e.apply_symm_apply x⟩⟩
  let r (x : X) := wellFounded_lt.min _ (hS x)
  have hr (x : X) : x ∈ S (r x) := wellFounded_lt.min_mem _ (hS x)
  have hrle {x : X} {a : J} (h : x ∈ S a) : r x ≤ a := not_lt.mp (wellFounded_lt.not_lt_min {a | x ∈ S a} h)
  have step {a : J} {x : X} (h : x ∈ S a) (j : Iic a) (b : Bool) : f (j.val,b) x ∈ S a := by
    obtain ⟨⟨l,k⟩,rfl⟩ := h
    exact ⟨((j,b)::l,k),rfl⟩
  refine ⟨r,?_,?_⟩
  · intro a
    apply (mk_le_mk_of_subset (t := S a) (fun x hx => monoS hx (hr x))).trans_lt
    apply mk_range_le.trans_lt
    haveI : Nonempty (Iic a) := ⟨⟨a,mem_Iic.mpr le_rfl⟩⟩
    rw [mk_prod,mk_list_eq_max_mk_aleph0,mk_prod]
    simp only [lift_id,mk_fintype,Fintype.card_bool,Nat.cast_ofNat]
    have ha := init_small a
    exact mul_lt_of_lt aleph0_le_continuum (max_lt (mul_lt_of_lt aleph0_le_continuum ha ((natCast_lt_aleph0 (n := 2)).trans aleph0_lt_continuum)) aleph0_lt_continuum) ha
  · intro j x hx
    have h₁ : r (g j x) ≤ r x := hrle (step (hr x) ⟨j,hx.le⟩ true)
    apply le_antisymm h₁
    by_contra! hn
    have hmem := step (monoS (le_max_right j (r (g j x))) (hr (g j x))) ⟨j,mem_Iic.mpr (le_max_left _ _)⟩ false
    have hr' : r x ≤ max j (r (g j x)) := hrle (by simpa [f] using hmem)
    exact (max_lt hx hn).not_ge hr'

variable {X : Type} (r : X → J)
lemma ct_group (s : Set (Equiv.Perm X)) (hs : s.Countable) :
    ∃ H : Subgroup (Equiv.Perm X), Countable H ∧ s ⊆ H := by
  haveI : Countable s := hs.to_subtype
  let f := FreeGroup.lift (Subtype.val : s → Equiv.Perm X)
  exact ⟨f.range,f.rangeRestrict_surjective.countable,fun x hx => ⟨FreeGroup.of ⟨x,hx⟩,by simp [f]⟩⟩
lemma minimal (u : #X = 𝔠) (small : ∀ a, #({x | r x ≤ a} : Set X) < 𝔠) (a : J)
    (H : Subgroup (Equiv.Perm X)) [Countable H] : ∃ x, a < r x ∧ ∀ p : H, r x ≤ r (p.val x) := by
  classical
  let L := {x | r x ≤ a}
  let V := range (fun p : H × L => p.1.val p.2)
  have hv : #V < #X := by
    rw [u]
    apply mk_range_le.trans_lt
    rw [mk_prod]
    simp only [lift_id]
    exact mul_lt_of_lt aleph0_le_continuum (mk_le_aleph0.trans_lt aleph0_lt_continuum) (small a)
  obtain ⟨x,hx⟩ := compl_nonempty_of_mk_lt_mk hv
  let Q := range (fun p : H => r (p.val x))
  have hn : Q.Nonempty := range_nonempty _
  obtain ⟨p,hp⟩ := wellFounded_lt.min_mem _ hn
  refine ⟨p.val x,?_,?_⟩
  · by_contra! h
    exact hx ⟨(p⁻¹,⟨p.val x,h⟩),p.val.symm_apply_apply x⟩
  · intro g
    change r (p.val x) = _ at hp
    rw [hp]
    exact not_lt.mp (wellFounded_lt.not_lt_min Q (mem_range_self (g*p)))
lemma splitRank (F : Filter X) [F.NeBot] [CountableInterFilter F] (h : ∀ j, ∀ᶠ x in F, j < r x) :
    ∃ s : Set J, (F ⊓ 𝓟 (r ⁻¹' s)).NeBot ∧ (F ⊓ 𝓟 (r ⁻¹' sᶜ)).NeBot := by
  classical
  have hj : #J ≤ #(Set ℕ) := by simp [J]
  obtain ⟨c⟩ := hj
  by_contra! hn
  have hd (s : Set J) : r ⁻¹' s ∈ F ∨ r ⁻¹' sᶜ ∈ F := by
    by_cases h' : (F ⊓ 𝓟 (r ⁻¹' s)).NeBot
    · left
      have := hn s h'
      simpa [Filter.not_neBot,Filter.inf_principal_eq_bot] using this
    · right
      simpa [Filter.not_neBot,Filter.inf_principal_eq_bot] using h'
  have hp (n : ℕ) : ∀ᶠ x in F, (n ∈ c (r x)) = ({x | n ∈ c (r x)} ∈ F) := by
    rcases hd {i | n ∈ c i} with h'|h'
    · filter_upwards [h'] with x hx
      exact propext ⟨fun _ => h',fun _ => hx⟩
    · have h'' : {x | n ∈ c (r x)} ∉ F := fun hy => (Filter.nonempty_of_mem (inter_mem hy h')).ne_empty (inter_compl_self _)
      filter_upwards [h'] with x hx
      exact propext ⟨fun hi => (hx hi).elim,fun hf => (h'' hf).elim⟩
  have hall := eventually_countable_forall.mpr hp
  obtain ⟨x,hx⟩ := hall.exists
  obtain ⟨y,hy,hxy⟩ := (hall.and (h (r x))).exists
  exact hxy.ne (c.injective (Set.ext fun n => ((hx n).trans (hy n).symm).to_iff))
def test (a : J) (P : Set (Equiv.Perm X)) : Set X := {x | a < r x ∧ ∀ p ∈ P, r x ≤ r (p x)}
def large (s : Set X) := ∃ a P, P.Countable ∧ test r a P ⊆ s
lemma mkF : ∃ F : Filter X, CountableInterFilter F ∧ ∀ s, s ∈ F ↔ large r s := by
  classical
  let l := {s | large r s}
  have hh : ∀ T : Set (Set X), T.Countable → T ⊆ l → ⋂₀ T ∈ l := by
    intro T hT hTl
    choose a P hP hs using fun t : T => hTl t.2
    haveI : Countable T := hT.to_subtype
    obtain ⟨b,hb⟩ := ct_bdd (range a) (countable_range a)
    refine ⟨b,⋃ t, P t,countable_iUnion hP,?_⟩
    intro x hx
    apply mem_sInter.mpr
    intro t ht
    exact hs ⟨t,ht⟩ ⟨lt_of_le_of_lt (hb (mem_range_self (⟨t,ht⟩ : T))) hx.1,fun p hp => hx.2 p (mem_iUnion.mpr ⟨⟨t,ht⟩,hp⟩)⟩
  have hm : ∀ s t, s ∈ l → s ⊆ t → t ∈ l := by
    rintro s t ⟨a,P,hc,h⟩ h'
    exact ⟨a,P,hc,h.trans h'⟩
  exact ⟨Filter.ofCountableInter l hh hm,inferInstance,fun _ => Iff.rfl⟩
lemma moves {F : Filter X} (hf : ∀ s, s ∈ F ↔ large r s) (C : Set J) {g : Equiv.Perm X} {j : J}
    (hg : ∀ x, j < r x → r (g x) = r x) : Tendsto g (F ⊓ 𝓟 (r ⁻¹' C)) (F ⊓ 𝓟 (r ⁻¹' C)) := by
  have ht : Tendsto g F F := by
    intro s hs
    obtain ⟨a,P,hP,hs'⟩ := (hf s).mp hs
    apply (hf _).mpr
    refine ⟨max j a,(fun p => p * g) '' P,hP.image _,?_⟩
    intro x hx
    have hrg := hg x ((le_max_left _ _).trans_lt hx.1)
    apply hs'
    refine ⟨hrg ▸ (le_max_right _ _).trans_lt hx.1,?_⟩
    intro p hp
    rw [hrg]
    exact hx.2 _ (mem_image_of_mem _ hp)
  have hbig : {x | j < r x} ∈ F := (hf _).mpr ⟨j,∅,countable_empty,fun _ hx => hx.1⟩
  apply tendsto_inf.mpr
  refine ⟨ht.mono_left inf_le_left, tendsto_principal.mpr ?_⟩
  filter_upwards [mem_inf_of_left hbig, mem_inf_of_right (mem_principal_self (r ⁻¹' C))] with x hx hc
  simpa [hg x hx] using hc
lemma family {F : Filter X} (hf : ∀ s, s ∈ F ↔ large r s) (j : J) (C : Set J) (P : Set (Equiv.Perm X)) (hP : P.Countable) :
    ∃ A : Set X, ∀ p ∈ P, (p '' A : Set X) =ᶠ[F] (r ⁻¹' C) := by
  classical
  let A : Set X := {y | ∃ q ∈ P, r (q y) ∈ C ∧ ∀ k ∈ P, r (q y) ≤ r (k y)}
  refine ⟨A,?_⟩
  intro p hp
  have hx : test r j ((fun k => k * p.symm) '' P) ∈ F := (hf _).mpr ⟨_,_,hP.image _,Subset.rfl⟩
  filter_upwards [hx] with x hx
  apply propext
  change x ∈ p '' A ↔ r x ∈ C
  constructor
  · rintro ⟨y,⟨q,hq,hc,hm⟩,rfl⟩
    have hle := hx.2 _ (mem_image_of_mem _ hq)
    change r (p y) ≤ r (q (p.symm (p y))) at hle
    rw [p.symm_apply_apply] at hle
    simpa only [le_antisymm (hm p hp) hle] using hc
  · intro hc
    refine ⟨p.symm x, ⟨p,hp,by simpa using hc,?_⟩,p.apply_symm_apply _⟩
    intro k hk
    rw [p.apply_symm_apply]
    exact hx.2 (k*p.symm) (mem_image_of_mem _ hk)

open scoped Pointwise
lemma positive_card (B : Set ℝ) (h : MeasurableSet B) (hp : volume B ≠ 0) : #B = 𝔠 := by
  apply le_antisymm ((mk_set_le B).trans_eq Cardinal.mk_real)
  have hnh := volume.sub_mem_nhds_zero_of_addHaar_pos B h (pos_iff_ne_zero.mpr hp)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnh
  have hsub : Ioo (-ε) ε ⊆ B - B := by simpa [Real.ball_eq_Ioo] using hball
  have hcard := Cardinal.mk_le_mk_of_subset hsub
  rw [Cardinal.mk_Ioo_real (by linarith : -ε < ε)] at hcard
  have hm : #(B - B) ≤ #(B × B) := by
    apply mk_le_of_surjective (f := fun p : B × B => (⟨p.1.val - p.2.val, Set.sub_mem_sub p.1.2 p.2.2⟩ : B - B))
    rintro ⟨_,x,hx,y,hy,rfl⟩
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
  have hi : Infinite B := by
    by_contra! hfin
    exact hp ((Set.toFinite B).countable.measure_zero _)
  simpa [Cardinal.mk_prod] using hcard.trans hm
lemma flip (B : Set X) (hc : #(Bᶜ : Set X) ≤ #B) : ∃ g : Equiv.Perm X, ∀ x, x ∉ B → g x ∈ B := by
  classical
  obtain ⟨f⟩ := hc
  let U := range f
  let V : Set X := Subtype.val '' U
  have dis : Disjoint Bᶜ V := disjoint_left.mpr (fun x hx ⟨y,hy,he⟩ => hx (he ▸ y.2))
  let e : (Bᶜ : Set X) ≃ V := (Equiv.ofInjective _ f.injective).trans (Equiv.Set.image _ _ Subtype.val_injective)
  let g := (Equiv.sumComm (Bᶜ : Set X) V).trans (Equiv.sumCongr e.symm e)
  let g' : Equiv.Perm (Bᶜ ∪ V : Set X) := (Equiv.Set.union dis).trans (g.trans (Equiv.Set.union dis).symm)
  let g'' := g'.extendDomain (Equiv.refl _)
  refine ⟨g'',?_⟩
  intro x hx
  have hx' : x ∈ Bᶜ := hx
  let xx : (Bᶜ ∪ V : Set X) := ⟨x,Or.inl hx'⟩
  have hu : (Equiv.Set.union dis) xx = Sum.inl ⟨x,hx'⟩ := Equiv.Set.union_apply_left dis hx'
  have h' := g'.extendDomain_apply_image (Equiv.refl _) xx
  rw [show g'' x = _ from h']
  change ((Equiv.Set.union dis).symm (g ((Equiv.Set.union dis) xx))).val ∈ B
  rw [hu]
  change ((Equiv.Set.union dis).symm (Sum.inr (e ⟨x,hx'⟩))).val ∈ B
  rw [Equiv.Set.union_symm_apply_right]
  exact image_subset_iff.mpr (fun y _ => y.2) (e ⟨x,hx'⟩).2
lemma generators : ∃ G : J → Equiv.Perm ℝ, (∀ t : ℝ, ∃ j, ∀ x, G j x = x + t) ∧
    ∀ B : Set ℝ, MeasurableSet B → volume B ≠ 0 → ∃ j, ∀ x, x ∉ B → G j x ∈ B := by
  classical
  let D := {B : Set ℝ | MeasurableSet B ∧ volume B ≠ 0}
  choose fB hf using fun B : D => flip B.val (by rw [positive_card _ B.2.1 B.2.2,← mk_real]; exact mk_set_le _)
  have hD : #D ≤ 𝔠 := by
    apply (mk_le_mk_of_subset (t := {B : Set ℝ | MeasurableSet B}) fun B h => h.1).trans
    obtain ⟨b,hb,h⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := ℝ)
    change #({B : Set ℝ | @MeasurableSet _ (borel ℝ) B}) ≤ 𝔠
    rw [show borel ℝ = MeasurableSpace.generateFrom b from h]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum (mk_le_aleph0_iff.mpr hb |>.trans aleph0_le_continuum)
  have h : #(ℝ ⊕ D) ≤ #J := by simpa [J] using (add_le_of_le aleph0_le_continuum mk_real.le hD)
  obtain ⟨k⟩ := h
  let f : ℝ ⊕ D → Equiv.Perm ℝ := Sum.elim (fun t => Equiv.addRight t) fB
  let G := Function.extend k f (fun _ => Equiv.refl ℝ)
  have hg (i) : G (k i) = f i := k.injective.extend_apply ..
  exact ⟨G,fun t => ⟨k (.inl t),fun x => by rw [hg]; rfl⟩,fun B hb hp => ⟨k (.inr ⟨B,hb,hp⟩),fun x hx => by rw [hg]; exact hf (⟨B,hb,hp⟩ : D) x hx⟩⟩
end RS
namespace RS
variable {X : Type} [m₀ : MeasurableSpace X]
def rep (F : Filter X) (S B : Set X) : Prop := MeasurableSet B ∧ S =ᶠ[F] B
def extSpace (F : Filter X) [CountableInterFilter F] : MeasurableSpace X where
  MeasurableSet' S := ∃ B, rep F S B
  measurableSet_empty := ⟨∅,MeasurableSet.empty,EventuallyEq.rfl⟩
  measurableSet_compl S h := by obtain ⟨B,hB,h⟩ := h; exact ⟨Bᶜ,hB.compl,h.compl⟩
  measurableSet_iUnion f hf := by choose B hm h using hf; exact ⟨⋃ n, B n,.iUnion hm,Filter.EventuallyEq.countable_iUnion h⟩
lemma extend (μ : Measure X) (F : Filter X) [CountableInterFilter F]
    (hc : ∀ B : Set X, MeasurableSet B → Bᶜ ∈ F → μ B = 0) :
    ∃ ν : @Measure X (extSpace F), ∀ S B : Set X, rep F S B → ν S = μ B := by
  classical
  let pick (S : Set X) (h : @MeasurableSet X (extSpace F) S) := h.choose
  have hspec (S : Set X) (h : @MeasurableSet X (extSpace F) S) : rep F S (pick S h) := h.choose_spec
  have compat {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T) (h : S =ᶠ[F] T) : S =ᵐ[μ] T := by
    apply ae_eq_set.mpr
    constructor
    · apply hc _ (hS.diff hT)
      filter_upwards [h] with x hx
      exact fun hh => hh.2 (hx.mp hh.1)
    · apply hc _ (hT.diff hS)
      filter_upwards [h] with x hx
      exact fun hh => hh.2 (hx.mpr hh.1)
  let v (S : Set X) (h : @MeasurableSet X (extSpace F) S) := μ (pick S h)
  have hv {S B : Set X} (h : @MeasurableSet X (extSpace F) S) (hb : rep F S B) : v S h = μ B := by
    have hp := hspec S h
    exact measure_congr (compat hp.1 hb.1 (hp.2.symm.trans hb.2))
  have h0 : v ∅ (@MeasurableSet.empty _ (extSpace F)) = 0 := (hv _ ⟨MeasurableSet.empty,.rfl⟩).trans (measure_empty)
  have hadd : ∀ ⦃f : ℕ → Set X⦄ (h : ∀ i, @MeasurableSet X (extSpace F) (f i)),
      Pairwise (fun i j => Disjoint (f i) (f j)) → v (⋃ i, f i) (@MeasurableSet.iUnion _ _ (extSpace F) _ _ h) = ∑' i, v (f i) (h i) := by
    intro f h hd
    let B := fun i => pick (f i) (h i)
    have hm (i) : MeasurableSet (B i) := (hspec _ (h i)).1
    have hh (i) : f i =ᶠ[F] B i := (hspec _ (h i)).2
    rw [hv _ ⟨.iUnion hm, Filter.EventuallyEq.countable_iUnion hh⟩]
    apply measure_iUnion₀
    · intro i j hij
      apply hc _ ((hm i).inter (hm j))
      filter_upwards [hh i,hh j] with x hi hj
      exact fun hp => Set.disjoint_left.mp (hd hij) (hi.mpr hp.1) (hj.mpr hp.2)
    · exact fun i => (hm i).nullMeasurableSet
  refine ⟨@Measure.ofMeasurable _ (extSpace F) v h0 hadd,?_⟩
  intro S B hb
  exact (@Measure.ofMeasurable_apply _ (extSpace F) v h0 hadd S ⟨B,hb⟩).trans (hv _ hb)
abbrev lm {Y : Type} [MeasureSpace Y] (B : Set Y) := NullMeasurableSet B (volume : Measure Y)
abbrev eqv {Y : Type} [MeasureSpace Y] (B : Set Y) (a : ENNReal) := a = volume B
abbrev R (F : Filter ℝ) (S B : Set ℝ) := lm B ∧ S =ᶠ[F] B
lemma extR (F : Filter ℝ) [H : CountableInterFilter F] [F.NeBot] (hh : ∀ B : Set ℝ, MeasurableSet B → volume B ≠ 0 → ∃ g : Equiv.Perm ℝ, Tendsto g F F ∧ ∀ x, x ∉ B → g x ∈ B) :
    ∃ (M : MeasurableSpace ℝ) (u : @Measure ℝ M), (∀ S, @MeasurableSet _ M S ↔ ∃ B, R F S B) ∧ ∀ S B, R F S B → eqv B (u S) := by
  have hc (B : Set ℝ) (hB : lm B) (hF : Bᶜ ∈ F) : volume B = 0 := by
    obtain ⟨T,hT,hm,he⟩ := NullMeasurableSet.exists_measurable_subset_ae_eq hB
    rw [← measure_congr he]
    by_contra hn
    obtain ⟨g,hg,h⟩ := hh T hm hn
    have hT' : Tᶜ ∈ F := mem_of_superset hF (compl_subset_compl.mpr hT)
    obtain ⟨x,hx,hgx⟩ := Filter.nonempty_of_mem (inter_mem hT' (hg hT'))
    exact hgx (h x hx)
  obtain ⟨u,hu⟩ := @extend (NullMeasurableSpace ℝ volume) _ (volume : Measure ℝ).completion F H hc
  exact ⟨_,u,fun _ => Iff.rfl,hu⟩
lemma trRep (F : Filter ℝ) (ht : ∀ t : ℝ, Tendsto (· + t) F F) (t : ℝ) {S B : Set ℝ} (h : R F S B) :
    R F ((· + t) '' S) ((· + t) '' B) ∧ volume ((· + t) '' B) = volume B := by
  have he (C : Set ℝ) : (· + t) '' C = (· + -t) ⁻¹' C := by ext x; simp
  rw [he,he]
  exact ⟨⟨h.1.preimage (quasiMeasurePreserving_add_right volume _),h.2.comp_tendsto (ht _)⟩,measure_preimage_add_right ..⟩
def RealClaim := ∃ (m : MeasurableSpace ℝ) (v : @Measure ℝ m),
    (∀ B : Set ℝ, lm B → @MeasurableSet _ m B ∧ eqv B (v B)) ∧
    (∀ t : ℝ, ∀ S : Set ℝ, @MeasurableSet _ m S → @MeasurableSet _ m ((· + t) '' S) ∧ v ((· + t) '' S) = v S) ∧
    ∀ P : Set (Equiv.Perm ℝ), P.Countable → ∃ A : Set ℝ, ∀ p ∈ P, @MeasurableSet _ m (p '' A) ∧ ∀ B : Set ℝ, lm B → v (p '' A ∩ B) = 1 / 2 * v B
lemma combine {F G : Filter ℝ} (hF : ∀ t : ℝ, Tendsto (· + t) F F) (hG : ∀ t : ℝ, Tendsto (· + t) G G)
    (hs : ∀ P : Set (Equiv.Perm ℝ), P.Countable → ∃ A : Set ℝ, ∀ p ∈ P, p '' A ∈ F ∧ (p '' A)ᶜ ∈ G)
    (M N : MeasurableSpace ℝ) (u : @Measure ℝ M) (w : @Measure ℝ N)
    (hm : ∀ S, @MeasurableSet ℝ M S ↔ ∃ B, R F S B) (hn : ∀ S, @MeasurableSet ℝ N S ↔ ∃ B, R G S B)
    (hu : ∀ S B, R F S B → eqv B (u S)) (hw : ∀ S B, R G S B → eqv B (w S)) : RealClaim := by
  classical
  let m := M ⊓ N
  let v : @Measure ℝ m := (1/2 : ENNReal) • (u.trim (inf_le_left (b := N)) + w.trim (inf_le_right (a := M)))
  have spec {S B C : Set ℝ} (hB : R F S B) (hC : R G S C) :
      @MeasurableSet _ m S ∧ v S = 1/2 * (volume B + volume C) := by
    have hms : @MeasurableSet _ m S := ⟨(hm S).mpr ⟨B,hB⟩,(hn S).mpr ⟨C,hC⟩⟩
    refine ⟨hms,?_⟩
    dsimp only [v]
    rw [Measure.smul_apply,Measure.add_apply,trim_measurableSet_eq _ hms,trim_measurableSet_eq _ hms,hu _ _ hB,hw _ _ hC]; rfl
  have base (B : Set ℝ) (hB : lm B) : @MeasurableSet _ m B ∧ eqv B (v B) := by
    obtain ⟨hm,hh⟩ := spec (S := B) (B := B) (C := B) ⟨hB,.rfl⟩ ⟨hB,.rfl⟩
    refine ⟨hm,hh.trans ?_⟩
    rw [← two_mul,← mul_assoc,one_div,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
  refine ⟨m,v,base,?_,?_⟩
  · intro t S hS
    obtain ⟨B,hB⟩ := (hm _).mp hS.1
    obtain ⟨C,hC⟩ := (hn _).mp hS.2
    obtain ⟨hb,hv⟩ := trRep F hF t hB
    obtain ⟨hc,hw⟩ := trRep G hG t hC
    obtain ⟨hm,hh⟩ := spec hb hc
    exact ⟨hm,by rw [hh,hv,hw,(spec hB hC).2]⟩
  · intro P hP
    obtain ⟨A,hA⟩ := hs P hP
    refine ⟨A,?_⟩
    intro p hp
    obtain ⟨h1,h0⟩ := hA p hp
    have h1' : R F (p '' A) univ := ⟨nullMeasurableSet_univ,eventuallyEq_univ.mpr h1⟩
    have h0' : R G (p '' A) ∅ := ⟨nullMeasurableSet_empty,eventuallyEq_empty.mpr h0⟩
    refine ⟨(spec h1' h0').1,?_⟩
    intro B hB
    have h1b : R F (p '' A ∩ B) B := ⟨hB, by simpa only [univ_inter] using h1'.2.inter (EventuallyEq.rfl : B =ᶠ[F] B)⟩
    have h0b : R G (p '' A ∩ B) ∅ := ⟨nullMeasurableSet_empty,by simpa only [empty_inter] using h0'.2.inter (EventuallyEq.rfl : B =ᶠ[G] B)⟩
    simpa [(base B hB).2] using (spec h1b h0b).2
lemma realSol : RealClaim := by
  classical
  obtain ⟨G,htrans,hflip⟩ := generators
  have he : Nonempty (J ≃ ℝ) := Cardinal.eq.mp (by simp [J,Cardinal.mk_real])
  obtain ⟨r,hsmall,hr⟩ := rank_exists he.some G
  obtain ⟨F,hct,hf⟩ := mkF r
  have hn : F.NeBot := by
    constructor
    intro hh
    have hE : ∅ ∈ F := by rw [hh]; simp
    obtain ⟨a,P,hc,hsub⟩ := (hf _).mp hE
    obtain ⟨H,hH,hPH⟩ := ct_group P hc
    obtain ⟨x,hx,hm⟩ := minimal r Cardinal.mk_real hsmall a H
    exact hsub (show x ∈ test r a P from ⟨hx,fun p hp => hm ⟨p,hPH hp⟩⟩)
  obtain ⟨C,hC,hCc⟩ := splitRank r F (fun j => (hf _).mpr ⟨j,∅,countable_empty,fun _ hx => hx.1⟩)
  let D := fun (S : Set J) => F ⊓ 𝓟 (r ⁻¹' S)
  have tr (S : Set J) (t : ℝ) : Tendsto (· + t) (D S) (D S) := by
    obtain ⟨j,hj⟩ := htrans t
    exact (show (fun x => G j x) = (· + t) from funext hj) ▸ moves r hf S (hr j)
  have ex (S : Set J) (hn : (D S).NeBot) := @extR (D S) (by dsimp [D]; infer_instance) hn (fun B hb hp => by
    obtain ⟨j,hj⟩ := hflip B hb hp
    exact ⟨G j,moves r hf S (hr j),hj⟩)
  obtain ⟨M,u,hm,hu⟩ := ex C hC
  obtain ⟨N,w,hn,hw⟩ := ex Cᶜ hCc
  refine combine (tr _) (tr _) ?_ M N u w hm hn hu hw
  intro P hP
  obtain ⟨A,hA⟩ := family r hf (r 0) C P hP
  refine ⟨A,fun p hp => ⟨?_,?_⟩⟩
  · filter_upwards [mem_inf_of_left (hA p hp),mem_inf_of_right (mem_principal_self (r ⁻¹' C))] with x hx hx'
    exact hx.mpr hx'
  · filter_upwards [mem_inf_of_left (hA p hp),mem_inf_of_right (mem_principal_self (r ⁻¹' Cᶜ))] with x hx hx'
    exact fun hh => hx' (hx.mp hh)

abbrev I := ↥unitInterval
lemma bh (B : Set I) (hb : lm B) : lm (Subtype.val '' B : Set ℝ) := by
  obtain ⟨C,hC,hBC⟩ := hb
  refine ⟨Subtype.val '' C,measurableSet_Icc.subtype_image hC,?_⟩
  apply ae_eq_set.mpr
  have he := ae_eq_set.mp hBC
  rw [← Set.image_diff Subtype.val_injective,← Set.image_diff Subtype.val_injective]
  exact ⟨unitInterval.volume_apply.symm.trans he.1,unitInterval.volume_apply.symm.trans he.2⟩
lemma bridge : ∃ (m' : MeasurableSpace I) (ν : @Measure I m'), (∀ B : Set I, lm B → @MeasurableSet _ m' B ∧ eqv B (ν B)) ∧ IntervalTranslationInvariant ν ∧
    ∀ P : Set (Equiv.Perm I), P.Countable → ∃ A : Set I, ∀ p ∈ P, @MeasurableSet _ m' (p '' A) ∧ ∀ B : Set I, lm B → ν (p '' A ∩ B) = 1 / 2 * ν B := by
  classical
  obtain ⟨m,v,h,hi,hs⟩ := realSol
  have hI : @MeasurableSet _ m unitInterval := (h _ measurableSet_Icc.nullMeasurableSet).1
  let emb := (Subtype.val : I → ℝ)
  let m' := m.comap emb
  have he : @MeasurableEmbedding _ _ m' m emb := MeasurableEmbedding.subtype_coe hI
  let ν := @Measure.comap _ _ m' m emb v
  have hv (B : Set I) : ν B = v (emb '' B) := he.comap_apply ..
  refine ⟨m',ν,?_,?_,?_⟩
  · intro B hb
    obtain ⟨hb',hh⟩ := h _ (bh B hb)
    exact ⟨he.measurableSet_image.mp hb',(hv B).trans (hh.trans unitInterval.volume_apply.symm)⟩
  · intro t S hS hD
    let T : Set I := {y | ∃ x ∈ S, (x : ℝ) + t = y}
    have him : emb '' T = (· + t) '' (emb '' S) := by
      ext y
      constructor
      · rintro ⟨z,⟨x,hx,hxz⟩,rfl⟩
        exact ⟨x,⟨x,hx,rfl⟩,hxz⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨⟨_,hD x hx⟩,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨hme,heq⟩ := hi t _ (he.measurableSet_image.mpr hS)
    exact ⟨he.measurableSet_image.mp (him ▸ hme), (hv T).trans (him ▸ heq) |>.trans (hv S).symm⟩
  · intro P hP
    let g := fun p : Equiv.Perm I => p.extendDomain (Equiv.refl I)
    obtain ⟨A,hA⟩ := hs (g '' P) (hP.image _)
    refine ⟨emb ⁻¹' A,?_⟩
    intro p hp
    obtain ⟨hm,hB⟩ := hA _ (mem_image_of_mem g hp)
    have hh (y : I) : g p (emb y) = emb (p y) := p.extendDomain_apply_image _ _
    have hpre : p '' (emb ⁻¹' A) = emb ⁻¹' ((g p) '' A) := by
      ext x
      rw [Equiv.image_eq_preimage_symm]
      change (emb (p.symm x) ∈ A) ↔ ∃ y ∈ A, g p y = emb x
      have hxy := hh (p.symm x)
      rw [p.apply_symm_apply] at hxy
      exact ⟨fun h => ⟨_,h,hxy⟩,fun ⟨y,h,hy⟩ => (g p).injective (hy.trans hxy.symm) ▸ h⟩
    rw [hpre]
    refine ⟨he.measurable hm,?_⟩
    intro B hb
    rw [hv,hv,Set.image_preimage_inter]
    exact hB _ (bh _ hb)
lemma prob_of_filter {Y : Type} (F : Filter Y) [F.NeBot] [CountableInterFilter F] :
    ∃ (m : MeasurableSpace Y) (μ : @Measure Y m), @IsProbabilityMeasure Y m μ ∧ ae μ ≤ F := by
  classical
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem (univ_mem : (univ : Set Y) ∈ F)
  let μ := @Measure.dirac Y ⊥ x
  have hc (B : Set Y) (hB : @MeasurableSet Y ⊥ B) (h : Bᶜ ∈ F) : μ B = 0 := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hB with hB|hB
    · simp [hB]
    · simp [hB] at h
  obtain ⟨v,hv⟩ := @extend Y ⊥ μ F _ hc
  have hu : v univ = 1 := (hv _ _ ⟨@MeasurableSet.univ _ ⊥,.rfl⟩).trans (by simp [μ])
  exact ⟨_,v,⟨hu⟩,fun s hs => mem_ae_iff.mpr <| (hv _ ∅ ⟨@MeasurableSet.empty _ ⊥,eventuallyEq_empty.mpr (by simpa using hs)⟩).trans (by simp)⟩
lemma from_countable {Y K : Type} (f : K → Set Y) (h : ∀ s : Set K, s.Countable → ∃ x, ∀ k ∈ s, x ∈ f k) :
    ∃ (m : MeasurableSpace Y) (μ : @Measure Y m), @IsProbabilityMeasure Y m μ ∧ ∀ k, ∀ᵐ x ∂μ, x ∈ f k := by
  classical
  let F := Filter.countableGenerate (range f)
  have hb : F.NeBot := by
    constructor
    intro he
    have hem : ∅ ∈ F := by rw [he]; simp
    obtain ⟨S,hS,hc,hsub⟩ := Filter.mem_countableGenerate_iff.mp hem
    choose g hg using fun s : S => hS s.2
    haveI : Countable S := hc.to_subtype
    obtain ⟨x,hx⟩ := h (range g) (countable_range g)
    exact hsub (show x ∈ ⋂₀ S from mem_sInter.mpr (fun t ht => by
      simpa only [hg ⟨t, ht⟩] using hx _ (mem_range_self (⟨t,ht⟩ : S))))
  obtain ⟨m,μ,hm,hμ⟩ := prob_of_filter F
  exact ⟨m,μ,hm,fun k => hμ (Filter.CountableGenerateSets.basic (mem_range_self k))⟩
lemma variants (i h : Prop) : HasRandomSetMeasures i h := by
  obtain ⟨m,ν,hν,hinv,hp⟩ := bridge
  let f := fun (π : Equiv.Perm I) => {A : Set I | @MeasurableSet I m (π '' A) ∧ ∀ B : Set I, lm B → ν ((π '' A) ∩ B) = (1 / 2 : ENNReal) * ν B}
  obtain ⟨m',μ,hμ,hm⟩ := from_countable f hp
  refine ⟨m', μ, m, ν, hμ, hν, fun _ => hinv, ?_⟩
  intro π B hB
  exact (hm π).mono (fun A hA => ⟨hA.1,fun _ => hA.2 B hB⟩)
end RS

theorem OMA.solution : type_of% @OMA.S_mo_279866.main := by
  exact ⟨RS.variants _ _, RS.variants _ _, RS.variants _ _, RS.variants _ _⟩