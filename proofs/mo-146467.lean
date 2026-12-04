import OMAStatements.S_mo_146467
import Mathlib

open Set Filter Function
open scoped Topology Cardinal Ordinal

namespace OMA.X_mo_146467

abbrev Index := (ω₁ : Ordinal.{0}).ToType

lemma countable_initial (a : Index) : Countable (Iio a) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have hk : (Cardinal.mk Index).ord = Ordinal.type (α := Index) (· < ·) := by
    simp [Index, Ordinal.card_omega, Cardinal.ord_aleph]
  simpa [Index, Ordinal.card_omega] using Cardinal.mk_Iio_lt a hk

lemma uncountable_index : ¬ Countable Index := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, Ordinal.card_omega]
  exact not_le_of_gt Cardinal.aleph0_lt_aleph_one

lemma bound_countable {ι : Type} [Countable ι] (v : ι → Index) :
    ∃ a : Index, ∀ i, v i < a := by
  let g : ι → Ordinal := fun i => (Ordinal.ToType.mk.symm (v i)).val + 1
  have hg (i : ι) : g i < ω₁ := by
    apply (Cardinal.isSuccLimit_omega 1).add_one_lt
    exact (Ordinal.ToType.mk.symm (v i)).property
  let a : Iio (ω₁ : Ordinal.{0}) := ⟨⨆ i, g i, Ordinal.iSup_lt_omega_one hg⟩
  refine ⟨Ordinal.ToType.mk a, fun i => ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  exact (Order.lt_succ _ : (Ordinal.ToType.mk.symm (v i)).val < g i).trans_le (Ordinal.le_iSup g i)

noncomputable def enumeration (a : Index) (h : Nonempty (Iio a)) : ℕ → Iio a :=
  (@exists_surjective_nat (Iio a) h (countable_initial a)).choose

lemma enumeration_surj (a : Index) (h : Nonempty (Iio a)) : Surjective (enumeration a h) :=
  (@exists_surjective_nat (Iio a) h (countable_initial a)).choose_spec

lemma exists_cutoff (a x : Index) (hx : x < a) :
    ∃ n, x ≤ (enumeration a ⟨⟨x, hx⟩⟩ n).val := by
  obtain ⟨n, hn⟩ := enumeration_surj a ⟨⟨x, hx⟩⟩ ⟨x, hx⟩
  exact ⟨n, (congrArg Subtype.val hn).ge⟩

noncomputable def stage (a x : Index) (hx : x < a) : ℕ :=
  Nat.find (exists_cutoff a x hx)

noncomputable def cutoff (a x : Index) (hx : x < a) : Iio a :=
  enumeration a ⟨⟨x, hx⟩⟩ (stage a x hx)

lemma le_cutoff (a x : Index) (hx : x < a) : x ≤ (cutoff a x hx).val :=
  Nat.find_spec (exists_cutoff a x hx)

lemma index_wf : WellFounded ((· < ·) : Index → Index → Prop) := wellFounded_lt

noncomputable def coherent : Index → Index → ℕ :=
  WellFounded.fix index_wf fun a prev x =>
    if hx : x < a then max (stage a x hx) (prev (cutoff a x hx).val (cutoff a x hx).property x)
    else 0

lemma coherent_eq {a x : Index} (hx : x < a) :
    coherent a x = max (stage a x hx) (coherent (cutoff a x hx).val x) := by
  rw [coherent, WellFounded.fix_eq]
  simp only [dif_pos hx]

lemma coherent_slices {a b x : Index} (hb : b < a) (hx : x < b) :
    stage a x (hx.trans hb) ≤ stage a b hb := by
  apply Nat.find_min'
  exact hx.le.trans (le_cutoff a b hb)

lemma partial_finite_bounded {a : Index} (f : Index → ℕ) (k : ℕ)
    (hf : {x | x < a ∧ f x ≤ k}.Finite) :
    {x | x ≤ a ∧ f x ≤ k}.Finite := by
  apply (hf.insert a).subset
  rintro x ⟨hx, hk⟩
  exact (lt_or_eq_of_le hx).elim (fun h => Or.inr ⟨h, hk⟩) Or.inl

lemma coherent_finite (a : Index) (k : ℕ) : {x | x < a ∧ coherent a x ≤ k}.Finite := by
  induction a using WellFounded.induction index_wf with
  | h a ih =>
    by_cases hn : Nonempty (Iio a)
    · apply (Set.finite_iUnion (fun j : Fin (k+1) =>
        partial_finite_bounded _ k (ih (enumeration a hn j).val (enumeration a hn j).property))).subset
      rintro x ⟨hx, hk⟩
      rw [coherent_eq hx, max_le_iff] at hk
      refine mem_iUnion.mpr ⟨⟨stage a x hx, Nat.lt_succ_of_le hk.1⟩, ?_⟩
      exact ⟨le_cutoff a x hx, hk.2⟩
    · apply Set.finite_empty.subset
      rintro x ⟨hx, _⟩
      exact (hn ⟨⟨x, hx⟩⟩).elim

lemma coherent_diff (a : Index) :
    ∀ b < a, {x | x < b ∧ coherent a x ≠ coherent b x}.Finite := by
  induction a using WellFounded.induction index_wf with
  | h a ih =>
    intro b hb
    let k := stage a b hb
    let c : Fin (k+1) → Iio a := fun j => enumeration a ⟨⟨b, hb⟩⟩ j
    have hj (j : Fin (k+1)) : {x | x < b ∧ x ≤ (c j).val ∧ coherent (c j).val x ≠ coherent b x}.Finite := by
      rcases lt_trichotomy (c j).val b with h | h | h
      · apply ((ih b hb (c j).val h).insert (c j).val).subset
        rintro x ⟨_, hx, hd⟩
        exact (lt_or_eq_of_le hx).elim (fun h' => Or.inr ⟨h', Ne.symm hd⟩) Or.inl
      · simp [h]
      · exact (ih (c j).val (c j).property b h).subset fun x hx => ⟨hx.1, hx.2.2⟩
    have hj' (j : Fin (k+1)) : {x | x ≤ (c j).val ∧ coherent (c j).val x ≤ k}.Finite :=
      partial_finite_bounded _ _ (coherent_finite _ _)
    apply ((Set.finite_iUnion hj).union (Set.finite_iUnion hj')).subset
    rintro x ⟨hx, hd⟩
    let j : Fin (k+1) := ⟨stage a x (hx.trans hb), Nat.lt_succ_of_le (coherent_slices hb hx)⟩
    have hval : (c j).val = (cutoff a x (hx.trans hb)).val := rfl
    have hl : x ≤ (c j).val := hval.symm ▸ le_cutoff a x (hx.trans hb)
    by_cases he : coherent (c j).val x = coherent b x
    · right
      refine mem_iUnion.mpr ⟨j, hl, ?_⟩
      rw [coherent_eq (hx.trans hb), ← hval, ← he] at hd
      by_contra! hk
      exact hd (max_eq_right (le_trans (Nat.le_of_lt_succ j.isLt) hk.le))
    · exact Or.inl (mem_iUnion.mpr ⟨j, hx, hl, he⟩)

abbrev Coordinate (a : Index) := Finsupp.supported ℤ ℤ (Iio a)

local instance (a : Index) : UniformSpace (Coordinate a) := ⊥
local instance (a : Index) : DiscreteUniformity (Coordinate a) := by change @DiscreteUniformity _ ⊥; infer_instance
local instance (a : Index) : DiscreteTopology (Coordinate a) := inferInstance


abbrev ProductGroup := ∀ a : Index, Coordinate a

noncomputable def restrict (a : Index) : (Index →₀ ℤ) →ₗ[ℤ] Coordinate a := by
  classical
  exact Finsupp.restrictDom ℤ ℤ (Iio a)

lemma restrict_value (a : Index) (p : Index →₀ ℤ) (x : Index) :
    ((restrict a p).val : Index → ℤ) x = if x < a then p x else 0 := by
  classical
  rfl

lemma coord_zero_outside {a x : Index} (p : Coordinate a) (hx : ¬ x < a) :
    p.val x = 0 :=
  (Finsupp.mem_supported' ℤ p.val).mp p.property x hx

lemma restrict_restrict {a b : Index} (hab : a ≤ b) (p : Index →₀ ℤ) :
    restrict a (restrict b p).val = restrict a p := by
  classical
  ext x
  rw [restrict_value, restrict_value, restrict_value]
  split_ifs with h₁ h₂
  · rfl
  · exact (h₂ (h₁.trans_le hab)).elim
  · rfl

noncomputable def delta (a b : Index) (h : b ≤ a) : Coordinate b := by
  classical
  let g : Index → ℤ := fun x => if x < b then (coherent a x : ℤ) - coherent b x else 0
  have hg : (Function.support g).Finite := by
    rcases lt_or_eq_of_le h with h | rfl
    · apply (coherent_diff a b h).subset
      intro x hx
      simp only [Function.mem_support, g] at hx
      by_cases hx' : x < b
      · refine ⟨hx', fun he => ?_⟩
        exact hx (by simp [hx', he])
      · exact (hx (if_neg hx')).elim
    · simp [g]
  exact restrict b (Finsupp.ofSupportFinite g hg)

lemma delta_value {a b : Index} (h : b ≤ a) (x : Index) :
    (delta a b h).val x = if x < b then (coherent a x : ℤ) - coherent b x else 0 := by
  classical
  unfold delta
  rw [restrict_value, Finsupp.ofSupportFinite_coe]
  split_ifs <;> rfl

noncomputable def patch (a : Index) : ProductGroup :=
  fun b => if h : b ≤ a then delta a b h else 0

lemma patch_difference {a b c : Index} (hbc : b ≤ c) (hca : c ≤ a) :
    patch a b - restrict b (patch a c).val = delta c b hbc := by
  classical
  ext x
  change (patch a b).val x - (restrict b (patch a c).val).val x = (delta c b hbc).val x
  rw [patch, dif_pos (hbc.trans hca), patch, dif_pos hca]
  rw [delta_value, delta_value, restrict_value, delta_value]
  split_ifs with h₁ h₂
  · ring
  · exact (h₂ (h₁.trans_le hbc)).elim
  · ring

lemma no_global_finite {g : Index → ℤ}
    (hg : ∀ a z, {x | x < a ∧ g x = z}.Finite) : False := by
  apply uncountable_index
  have hf (z : ℤ) : {x | g x = z}.Finite := by
    by_contra! hi
    let e := hi.natEmbedding _
    obtain ⟨a, ha⟩ := bound_countable (fun n => (e n).val)
    let f : ℕ → {x | x < a ∧ g x = z} := fun n => ⟨(e n).val, ha n, (e n).property⟩
    have hfi : Injective f := fun i j h => e.injective (Subtype.ext (congrArg (fun t : {x | x < a ∧ g x = z} => t.val) h))
    let : Finite {x | x < a ∧ g x = z} := (hg a z).to_subtype
    exact @Infinite.not_finite ℕ inferInstance (Finite.of_injective f hfi)
  have hU := Set.countable_iUnion (fun z => (hf z).countable)
  exact Set.countable_univ_iff.mp (hU.mono fun x _ => mem_iUnion.mpr ⟨g x, rfl⟩)

lemma no_cocycle_lift (y : ProductGroup)
    (hy : ∀ b c (h : b ≤ c), y b - restrict b (y c).val = delta c b h) : False := by
  have hn (x : Index) : ∃ a, x < a := by
    obtain ⟨a, ha⟩ := bound_countable (fun _ : Unit => x)
    exact ⟨a, ha ()⟩
  let succ (x : Index) := (hn x).choose
  let g (x : Index) : ℤ := (coherent (succ x) x : ℤ) + (y (succ x)).val x
  have hcompat {a b x : Index} (hab : a ≤ b) (hx : x < a) :
      (coherent a x : ℤ) + (y a).val x = (coherent b x : ℤ) + (y b).val x := by
    have h := congrArg (fun q : Coordinate a => q.val x) (hy a b hab)
    change (y a).val x - (restrict a (y b).val).val x = (delta b a hab).val x at h
    rw [restrict_value, delta_value, if_pos hx, if_pos hx] at h
    linarith
  have hg {a x : Index} (hx : x < a) :
      g x = (coherent a x : ℤ) + (y a).val x := by
    rcases le_total (succ x) a with h | h
    · exact hcompat h (hn x).choose_spec
    · exact (hcompat h hx).symm
  apply no_global_finite (g := g)
  intro a z
  apply ((y a).val.support.finite_toSet.union (coherent_finite a z.natAbs)).subset
  rintro x ⟨hx, hz⟩
  rw [hg hx] at hz
  by_cases h : (y a).val x = 0
  · right
    refine ⟨hx, ?_⟩
    simpa [h] using congrArg Int.natAbs hz |>.le
  · exact Or.inl (Finsupp.mem_support_iff.mpr h)

local instance discrete_smul (S : Type) [TopologicalSpace S] [DiscreteTopology S]
    (a : Index) [SMul S (Coordinate a)] : ContinuousSMul S (Coordinate a) :=
  ⟨continuous_of_discreteTopology⟩

local instance product_smul (S : Type) [TopologicalSpace S] [DiscreteTopology S]
    [∀ a, SMul S (Coordinate a)] : ContinuousSMul S ProductGroup where
  continuous_smul := continuous_pi fun a =>
    (continuous_smul : Continuous fun p : S × Coordinate a => p.1 • p.2).comp
      (continuous_fst.prodMk ((continuous_apply a).comp continuous_snd))

abbrev BaseRing := TrivSqZeroExt ℤ ProductGroup

lemma ring_snd_mul (r s : BaseRing) (hs : s.fst = 0) :
    (r * s).snd = r.fst • s.snd := by
  simp [TrivSqZeroExt.snd_mul, hs]

noncomputable def closedIdeal : Ideal BaseRing where
  carrier := {r | r.fst = 0 ∧ ∀ b c (_ : b ≤ c), r.snd b = restrict b (r.snd c).val}
  zero_mem' := by simp
  add_mem' := by
    rintro r s ⟨hr, hrc⟩ ⟨hs, hsc⟩
    refine ⟨by simp [hr, hs], fun b c h => ?_⟩
    change r.snd b + s.snd b = restrict b ((r.snd c).val + (s.snd c).val)
    rw [map_add, ← hrc b c h, ← hsc b c h]
  smul_mem' := by
    rintro r s ⟨hs, hsc⟩
    change (r * s).fst = 0 ∧ ∀ b c (_ : b ≤ c),
      (r * s).snd b = restrict b ((r * s).snd c).val
    refine ⟨by simp [hs], fun b c h => ?_⟩
    rw [ring_snd_mul _ _ hs]
    change r.fst • s.snd b = restrict b (r.fst • (s.snd c).val)
    rw [map_smul, ← hsc b c h]

lemma continuous_coordinate (b : Index) : Continuous (fun r : BaseRing => r.snd b) :=
  (continuous_apply b).comp TrivSqZeroExt.continuous_snd

lemma continuous_restrict_coordinate (b c : Index) :
    Continuous (fun r : BaseRing => restrict b (r.snd c).val) :=
  (continuous_of_discreteTopology :
    Continuous (fun p : Coordinate c => restrict b p.val)).comp (continuous_coordinate c)

lemma ideal_closed : IsClosed (closedIdeal : Set BaseRing) := by
  have eq : (closedIdeal : Set BaseRing) =
      {r | r.fst = 0} ∩ ⋂ b : Index, ⋂ c : Index, ⋂ (_ : b ≤ c),
        {r | r.snd b = restrict b (r.snd c).val} := by
    ext r
    simp [closedIdeal]
  rw [eq]
  exact (isClosed_eq TrivSqZeroExt.continuous_fst continuous_const).inter
    (isClosed_iInter fun b => isClosed_iInter fun c => isClosed_iInter fun _ =>
      isClosed_eq (continuous_coordinate b) (continuous_restrict_coordinate b c))

noncomputable def window (J : Set Index) : Ideal BaseRing where
  carrier := {r | r.fst = 0 ∧ ∀ b ∈ J, r.snd b = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro r s ⟨hr, hrc⟩ ⟨hs, hsc⟩
    exact ⟨by simp [hr, hs], fun b hb => by change r.snd b + s.snd b = 0; simp [hrc b hb, hsc b hb]⟩
  smul_mem' := by
    rintro r s ⟨hs, hsc⟩
    change (r * s).fst = 0 ∧ ∀ b ∈ J, (r * s).snd b = 0
    refine ⟨by simp [hs], fun b hb => ?_⟩
    rw [ring_snd_mul _ _ hs]
    change r.fst • s.snd b = 0
    rw [hsc b hb, smul_zero]

lemma windows_basis :
    (𝓝 (0 : BaseRing)).HasBasis Set.Finite (fun J => (window J : Set BaseRing)) := by
  rw [TrivSqZeroExt.nhds_def]
  change ((𝓝 (0 : ℤ)) ×ˢ (𝓝 (0 : ProductGroup))).HasBasis _ _
  rw [nhds_discrete, nhds_pi]
  simp only [nhds_discrete]
  rw [← principal_singleton]
  exact (hasBasis_pi_pure (0 : ProductGroup)).principal_prod {0} |>.congr
    (fun _ => Iff.rfl) (fun _ _ => rfl)

lemma ring_linear : IsLinearTopology BaseRing BaseRing :=
  IsLinearTopology.mk_of_hasBasis _ windows_basis

lemma ring_complete : @CompleteSpace BaseRing (IsTopologicalAddGroup.rightUniformSpace BaseRing) := by
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

abbrev QuotRing := BaseRing ⧸ closedIdeal
noncomputable abbrev quotientMap : BaseRing →+* QuotRing :=
  Ideal.Quotient.mk closedIdeal

local instance : Nonempty Index := by
  obtain ⟨a, _⟩ := bound_countable (fun i : Empty => i.elim)
  exact ⟨a⟩

noncomputable def approx (a : Index) : QuotRing :=
  quotientMap (TrivSqZeroExt.inr (patch a))

lemma approx_small_difference {a b u : Index} {J : Set Index}
    (hJ : ∀ c ∈ J, c ≤ u) (ha : u ≤ a) (hb : u ≤ b) :
    approx a - approx b ∈ quotientMap '' (window J : Set BaseRing) := by
  let f : Index →₀ ℤ := (patch a u).val - (patch b u).val
  let z : BaseRing := TrivSqZeroExt.inr (fun c => restrict c f)
  let r : BaseRing := TrivSqZeroExt.inr (patch a) - TrivSqZeroExt.inr (patch b)
  have hz : z ∈ closedIdeal := ⟨rfl, fun c d h => (restrict_restrict h f).symm⟩
  refine ⟨r-z, ⟨by rfl, fun c hc => ?_⟩, ?_⟩
  · change patch a c - patch b c - restrict c f = 0
    have he₁ := patch_difference (hJ c hc) ha
    have he₂ := patch_difference (hJ c hc) hb
    rw [show f = (patch a u).val - (patch b u).val from rfl, map_sub]
    calc
      _ = (patch a c - restrict c (patch a u).val) -
          (patch b c - restrict c (patch b u).val) := by abel
      _ = 0 := by rw [he₁, he₂, sub_self]
  · have hm : quotientMap z = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 hz
    simp only [map_sub, hm, sub_zero]
    rfl

lemma continuous_quotient : Continuous quotientMap :=
  (QuotientRing.isOpenQuotientMap_mk closedIdeal).continuous

lemma approx_cauchy :
    @Cauchy QuotRing (IsTopologicalAddGroup.rightUniformSpace QuotRing)
      (Filter.map approx atTop) := by
  let : UniformSpace QuotRing := IsTopologicalAddGroup.rightUniformSpace QuotRing
  let : IsUniformAddGroup QuotRing := isUniformAddGroup_of_addCommGroup
  apply (IsUniformAddGroup.cauchy_map_iff_tendsto atTop approx).2
  refine ⟨inferInstance, ?_⟩
  rw [prod_atTop_atTop_eq]
  intro V hV
  have hpre : quotientMap ⁻¹' V ∈ 𝓝 (0 : BaseRing) := by
    apply continuous_quotient.continuousAt
    simpa only [map_zero] using hV
  obtain ⟨J, hfinite, hsub⟩ := windows_basis.mem_iff.mp hpre
  let : Countable J := hfinite.countable
  obtain ⟨u, hu⟩ := bound_countable (fun a : J => a.val)
  change ∀ᶠ p : Index × Index in atTop, approx p.1 - approx p.2 ∈ V
  apply (eventually_ge_atTop (u,u)).mono
  intro p hp
  rcases approx_small_difference (J := J) (fun c hc => (hu ⟨c,hc⟩).le) hp.1 hp.2 with
    ⟨r, hr, he⟩
  rw [← he]
  exact hsub hr

noncomputable def coordinateDifference (b c : Index) : BaseRing →+ Coordinate b where
  toFun r := r.snd b - restrict b (r.snd c).val
  map_zero' := by simp
  map_add' := by
    intro r s
    change r.snd b + s.snd b - restrict b ((r.snd c).val + (s.snd c).val) = _
    rw [map_add]
    change _ = (r.snd b - restrict b (r.snd c).val) + (s.snd b - restrict b (s.snd c).val)
    abel

noncomputable def quotientDifference (b c : Index) (h : b ≤ c) : QuotRing →+ Coordinate b :=
  QuotientAddGroup.lift closedIdeal.toAddSubgroup (coordinateDifference b c)
    (fun _ hx => sub_eq_zero.mpr (hx.2 b c h))

lemma quotientDifference_mk (b c : Index) (h : b ≤ c) (r : BaseRing) :
    quotientDifference b c h (quotientMap r) = r.snd b - restrict b (r.snd c).val := rfl

lemma continuous_quotientDifference (b c : Index) (h : b ≤ c) :
    Continuous (quotientDifference b c h) := by
  apply (QuotientRing.isOpenQuotientMap_mk closedIdeal).isQuotientMap.continuous_iff.2
  have he : (fun r : BaseRing => r.snd b - restrict b (r.snd c).val) =
      quotientDifference b c h ∘ quotientMap := funext fun r => (quotientDifference_mk b c h r).symm
  rw [← he]
  exact (continuous_coordinate b).sub (continuous_restrict_coordinate b c)

lemma approx_no_limit (r : BaseRing) :
    ¬ Tendsto approx atTop (𝓝 (quotientMap r)) := by
  intro h
  apply no_cocycle_lift r.snd
  intro b c hbc
  have hl := (continuous_quotientDifference b c hbc).continuousAt.tendsto.comp h
  change Tendsto (fun a => quotientDifference b c hbc (approx a)) atTop
    (𝓝 (quotientDifference b c hbc (quotientMap r))) at hl
  rw [quotientDifference_mk] at hl
  have he : (fun a => quotientDifference b c hbc (approx a)) =ᶠ[atTop]
      fun _ => delta c b hbc := by
    apply (eventually_ge_atTop c).mono
    intro a ha
    change quotientDifference b c hbc (quotientMap (TrivSqZeroExt.inr (patch a))) = _
    rw [quotientDifference_mk]
    exact patch_difference hbc ha
  exact tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds he

lemma quotient_incomplete :
    ¬ @CompleteSpace QuotRing (IsTopologicalAddGroup.rightUniformSpace QuotRing) := by
  intro h
  obtain ⟨r, hr⟩ := @CompleteSpace.complete QuotRing _ h _ approx_cauchy
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact approx_no_limit s hr

theorem exists_ring : type_of% @OMA.S_mo_146467.main := by
  exact ⟨BaseRing, inferInstance, inferInstance, inferInstance, ring_linear, inferInstance,
    closedIdeal, ring_complete, ideal_closed, quotient_incomplete⟩

end OMA.X_mo_146467

theorem OMA.solution : type_of% @OMA.S_mo_146467.main :=
  OMA.X_mo_146467.exists_ring
