import OMAStatements.S_mo_423313

namespace OMA.R_mo_423313_R1

open OMA.S_mo_423313 Set Finset
open scoped BigOperators

private def Hull {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (v : Fin n → E) (s : Finset (Fin n)) : Set E := convexHull ℝ (v '' (s : Set (Fin n)))

/-- A certificate assigns a strict separating hyperplane to each disjoint face pair. -/
private def HasSeparators {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set (Finset (Fin n))) (v : Fin n → E) : Prop :=
  ∀ s ∈ K, ∀ t ∈ K, Disjoint s t → ∃ (f : E →L[ℝ] ℝ) (c : ℝ),
    (∀ i ∈ s, f (v i) < c) ∧ (∀ i ∈ t, c < f (v i))

private theorem hull_disjoint {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set (Finset (Fin n))} {v : Fin n → E} (h : HasSeparators K v)
    {s t : Finset (Fin n)} (hs : s ∈ K) (ht : t ∈ K) (hd : Disjoint s t) :
    Disjoint (Hull v s) (Hull v t) := by
  obtain ⟨f, c, h₁, h₂⟩ := h s hs t ht hd
  have hleft : Hull v s ⊆ f ⁻¹' Iio c :=
    convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact h₁ i hi)
      ((convex_Iio c).linear_preimage f.toLinearMap)
  have hright : Hull v t ⊆ f ⁻¹' Ioi c :=
    convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact h₂ i hi)
      ((convex_Ioi c).linear_preimage f.toLinearMap)
  refine Set.disjoint_left.mpr (fun x hx hy => ?_)
  have hxc := hleft hx
  have hcx := hright hy
  change f x < c at hxc
  change c < f x at hcx
  exact (lt_asymm hxc) hcx

private theorem hull_weights {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (v : Fin n → E) (s : Finset (Fin n)) (x : E) :
    x ∈ Hull v s ↔ ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i ∉ s, w i = 0) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • v i) = x := by
  classical
  let C : Set E := {y | ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i ∉ s, w i = 0) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • v i) = y}
  change x ∈ Hull v s ↔ x ∈ C
  constructor
  · apply convexHull_min (s := v '' (s : Set (Fin n))) _ _
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨Pi.single i 1, ?_, ?_, by simp, ?_⟩
      · intro j
        by_cases hj : j = i <;> simp [hj]
      · intro j hj
        have hji : j ≠ i := fun he => hj (he ▸ hi)
        simp [hji]
      · refine (Finset.sum_eq_single i ?_ (by simp)).trans (by simp)
        intro j _ hj
        simp [hj]
    · rintro y ⟨p, hp, hps, hp₁, rfl⟩ z ⟨q, hq, hqs, hq₁, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * p i + b * q i, fun i => add_nonneg (mul_nonneg ha (hp i))
        (mul_nonneg hb (hq i)), fun i hi => by simp [hps i hi, hqs i hi], ?_, ?_⟩
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp₁, hq₁, hab]
      · simp [add_smul, mul_smul, Finset.sum_add_distrib, smul_sum]
  · rintro ⟨w, hw, hws, h₁, rfl⟩
    have hm : ∑ i ∈ s, w i = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hws i hi)] at h₁
      exact h₁
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => by simp [hws i hi]), ← s.centerMass_eq_of_sum_1 v hm]
    exact s.centerMass_mem_convexHull (fun i _ => hw i) (by rw [hm]; exact zero_lt_one)
      (fun i hi => mem_image_of_mem _ hi)

private theorem weights_unique {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set (Finset (Fin n))} {v : Fin n → E} (hK : IsSimplicialComplex K)
    (h : HasSeparators K v) {s t : Finset (Fin n)} (hs : s ∈ K) (ht : t ∈ K)
    {w u : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (hws : ∀ i ∉ s, w i = 0) (hut : ∀ i ∉ t, u i = 0) (hsum : ∑ i, w i = ∑ i, u i)
    (hv : ∑ i, w i • v i = ∑ i, u i • v i) : w = u := by
  classical
  by_contra hne
  let q : Fin n → ℝ := fun i => w i - u i
  have hq : ∑ i, q i = 0 := by simp [q, Finset.sum_sub_distrib, hsum]
  have hqv : ∑ i, q i • v i = 0 := by simp [q, sub_smul, Finset.sum_sub_distrib, hv]
  have hqne : ∃ i ∈ (univ : Finset (Fin n)), q i ≠ 0 := by
    by_contra! he
    exact hne (funext fun i => sub_eq_zero.mp (he i (mem_univ i)))
  let a : Finset (Fin n) := univ.filter fun i => 0 < q i
  let b : Finset (Fin n) := univ.filter fun i => q i < 0
  have hsplit {M : Type} [AddCommMonoid M] (f : Fin n → M) (hf : ∀ i, q i = 0 → f i = 0) :
      (∑ i ∈ a, f i) + (∑ i ∈ b, f i) = ∑ i, f i := by
    have hfilt : ∑ i ∈ univ.filter (fun i => ¬ 0 < q i), f i = ∑ i ∈ b, f i := by
      symm
      apply Finset.sum_subset
      · intro i hi
        simpa using (mem_filter.mp hi).2.le
      · intro i hi hib
        exact hf i (le_antisymm (le_of_not_gt (mem_filter.mp hi).2)
          (le_of_not_gt (fun hn => hib (mem_filter.mpr ⟨mem_univ _, hn⟩))))
    rw [← hfilt]
    exact sum_filter_add_sum_filter_not univ (fun i => 0 < q i) f
  have hsumab : (∑ i ∈ a, q i) + ∑ i ∈ b, q i = 0 := (hsplit q fun _ hi => hi).trans hq
  have hvab : (∑ i ∈ a, q i • v i) + ∑ i ∈ b, q i • v i = 0 :=
    (hsplit (fun i => q i • v i) fun i hi => by simp [hi]).trans hqv
  obtain ⟨j, hj, hjq⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ hq hqne
  have ha : a.Nonempty := ⟨j, mem_filter.mpr ⟨hj, hjq⟩⟩
  have hqa : 0 < ∑ i ∈ a, q i := sum_pos' (fun i hi => (mem_filter.mp hi).2.le)
    ⟨j, mem_filter.mpr ⟨hj, hjq⟩, hjq⟩
  have hqb : ∑ i ∈ b, q i < 0 := by linarith only [hsumab, hqa]
  have hb : b.Nonempty := by
    by_contra! he
    rw [he, Finset.sum_empty] at hqb
    exact (lt_irrefl 0) hqb
  have has : a ⊆ s := by
    intro i hi
    by_contra hn
    have := (mem_filter.mp hi).2
    dsimp [q] at this
    linarith only [this, hws i hn, hu i]
  have hbt : b ⊆ t := by
    intro i hi
    by_contra hn
    have := (mem_filter.mp hi).2
    dsimp [q] at this
    linarith only [this, hut i hn, hw i]
  have hdis : Disjoint a b := Finset.disjoint_left.mpr (fun i hi hj =>
    (mem_filter.mp hi).2.asymm (mem_filter.mp hj).2)
  have hma : a.centerMass q v ∈ Hull v a :=
    a.centerMass_mem_convexHull (fun i hi => (mem_filter.mp hi).2.le) hqa
      (fun i hi => mem_image_of_mem _ hi)
  have hmb : b.centerMass q v ∈ Hull v b :=
    b.centerMass_mem_convexHull_of_nonpos (fun i hi => (mem_filter.mp hi).2.le) hqb
      (fun i hi => mem_image_of_mem _ hi)
  rw [← Finset.centerMass_of_sum_add_sum_eq_zero hsumab hvab] at hmb
  exact Set.disjoint_left.mp (hull_disjoint h (hK.2 s hs a ha has) (hK.2 t ht b hb hbt) hdis) hma hmb

/-- Disjoint face certificates suffice even for faces that share vertices. -/
theorem linearEmbedding_of_separators {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set (Finset (Fin n))} {v : Fin n → E}
    (hK : IsSimplicialComplex K) (h : HasSeparators K v) : IsLinearEmbedding K v := by
  classical
  constructor
  · intro s hs
    by_contra hn
    obtain ⟨I, x, hx, hy⟩ := Convex.radon_partition hn
    let a : Finset (Fin n) := I.toFinset.image Subtype.val
    let b : Finset (Fin n) := Iᶜ.toFinset.image Subtype.val
    have ha : (a : Set (Fin n)) = Subtype.val '' I := by simp [a]
    have hb : (b : Set (Fin n)) = Subtype.val '' Iᶜ := by simp [b]
    have hxa : x ∈ Hull v a := by simpa [Hull, ha, Set.image_image, Function.comp_def] using hx
    have hxb : x ∈ Hull v b := by simpa [Hull, hb, Set.image_image, Function.comp_def] using hy
    have hne (t : Finset (Fin n)) (hh : x ∈ Hull v t) : t.Nonempty := by
      by_contra! hh'
      simp [Hull, hh'] at hh
    have hsub (t : Set (s : Set (Fin n))) : (Subtype.val '' t : Set (Fin n)) ⊆ s := by
      rintro _ ⟨i, _, rfl⟩
      exact i.property
    have hd : Disjoint a b := by
      rw [← Finset.disjoint_coe, ha, hb]
      exact disjoint_compl_right.image (Subtype.val_injective.injOn (s := Set.univ))
        (subset_univ _) (subset_univ _)
    exact Set.disjoint_left.mp (hull_disjoint h
      (hK.2 s hs a (hne a hxa) (Finset.coe_subset.mp (ha.symm ▸ hsub I)))
      (hK.2 s hs b (hne b hxb) (Finset.coe_subset.mp (hb.symm ▸ hsub Iᶜ))) hd) hxa hxb
  · intro s hs t ht
    change Hull v s ∩ Hull v t = Hull v (s ∩ t)
    refine Subset.antisymm ?_ (subset_inter (convexHull_mono (image_mono (by simp)))
      (convexHull_mono (image_mono (by simp))))
    rintro x ⟨hx, hy⟩
    obtain ⟨w, hw, hws, hw₁, hwv⟩ := (hull_weights v s x).mp hx
    obtain ⟨u, hu, hut, hu₁, huv⟩ := (hull_weights v t x).mp hy
    have he := weights_unique hK h hs ht hw hu hws hut (hw₁.trans hu₁.symm) (hwv.trans huv.symm)
    refine (hull_weights v (s ∩ t) x).mpr ⟨w, hw, ?_, hw₁, hwv⟩
    intro i hi
    by_cases his : i ∈ s
    · rw [he]
      exact hut i (fun hit => hi (mem_inter.mpr ⟨his, hit⟩))
    · exact hws i his

/-- An embedding yields the finite separator certificates by compact convex separation. -/
theorem separators_of_linearEmbedding {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set (Finset (Fin n))} {v : Fin n → E}
    (h : IsLinearEmbedding K v) : HasSeparators K v := by
  intro s hs t ht hd
  have hst := h.2 s hs t ht
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at hst
  have hsep : Disjoint (Hull v s) (Hull v t) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    simpa [Hull] using hst
  obtain ⟨f, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) ((s.finite_toSet.image v).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) ((t.finite_toSet.image v).isCompact_convexHull ℝ).isClosed hsep
  exact ⟨f, a, fun i hi => ha _ (subset_convexHull ℝ _ (mem_image_of_mem _ hi)),
    fun i hi => hab.trans (hb _ (subset_convexHull ℝ _ (mem_image_of_mem _ hi)))⟩

private theorem isOpen_hasSeparators {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set (Finset (Fin n))) :
    IsOpen {v : Fin n → E | HasSeparators K v} := by
  let D := {p : Finset (Fin n) × Finset (Fin n) // p.1 ∈ K ∧ p.2 ∈ K ∧ Disjoint p.1 p.2}
  have heq : {v : Fin n → E | HasSeparators K v} =
      ⋂ p : D, ⋃ (f : E →L[ℝ] ℝ) (c : ℝ),
        (⋂ i ∈ p.val.1, {v | f (v i) < c}) ∩ (⋂ i ∈ p.val.2, {v | c < f (v i)}) := by
    ext v
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, HasSeparators]
    exact ⟨fun h p => h p.val.1 p.property.1 p.val.2 p.property.2.1 p.property.2.2,
      fun h s hs t ht hd => h ⟨(s, t), hs, ht, hd⟩⟩
  rw [heq]
  apply isOpen_iInter_of_finite
  intro p
  apply isOpen_iUnion
  intro f
  apply isOpen_iUnion
  intro c
  exact (isOpen_biInter_finset fun i _ =>
    isOpen_lt (f.continuous.comp (continuous_apply i)) continuous_const).inter
      (isOpen_biInter_finset fun i _ =>
        isOpen_lt continuous_const (f.continuous.comp (continuous_apply i)))

private def rationalPlacement {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    Fin n → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))

/-- A valid embedding admits a rational placement with the same finite separation conditions. -/
theorem exists_rational_separators {n m : ℕ} {K : Set (Finset (Fin n))}
    {v : Fin n → EuclideanSpace ℝ (Fin m)} (hv : HasSeparators K v) :
    ∃ q : Fin n → Fin m → ℚ, HasSeparators K (rationalPlacement q) := by
  have hQ : DenseRange (fun q : Fin m → ℚ => fun j => (q j : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have he : DenseRange (fun q : Fin m → ℚ => WithLp.toLp 2 (fun j => (q j : ℝ))) :=
    (PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).symm.surjective.denseRange.comp hQ
      (PiLp.continuous_toLp 2 _)
  have hPi : DenseRange (rationalPlacement (n := n) (m := m)) :=
    DenseRange.piMap (fun _ => he)
  obtain ⟨_, hq, ⟨q, rfl⟩⟩ := hPi.inter_open_nonempty _ (isOpen_hasSeparators K) ⟨v, hv⟩
  exact ⟨q, hq⟩

private def RationalCertificate {n m : ℕ} (K : Set (Finset (Fin n)))
    (q : Fin n → Fin m → ℚ) : Prop :=
  ∀ s ∈ K, ∀ t ∈ K, Disjoint s t → ∃ (a : Fin m → ℚ) (c : ℚ),
    (∀ i ∈ s, (∑ j, a j * q i j) < c) ∧ (∀ i ∈ t, c < ∑ j, a j * q i j)

private theorem rationalCertificate_iff {n m : ℕ} (K : Set (Finset (Fin n)))
    (q : Fin n → Fin m → ℚ) : RationalCertificate K q ↔ HasSeparators K (rationalPlacement q) := by
  constructor
  · intro h s hs t ht hd
    obtain ⟨a, c, ha, hb⟩ := h s hs t ht hd
    let f : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      ∑ j : Fin m, (a j : ℝ) • PiLp.proj 2 (fun _ : Fin m => ℝ) j
    have hf (i : Fin n) : f (rationalPlacement q i) = ((∑ j, a j * q i j : ℚ) : ℝ) := by
      simp [f, PiLp.proj_apply, rationalPlacement]
    refine ⟨f, c, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hf]
      exact_mod_cast ha i hi
    · rw [hf]
      exact_mod_cast hb i hi
  · intro h s hs t ht hd
    obtain ⟨f, c, ha, hb⟩ := h s hs t ht hd
    let D : (Fin m → ℝ) × ℝ → Fin n → ℝ := fun z i => ∑ j, z.1 j * (q i j : ℝ)
    let U : Set ((Fin m → ℝ) × ℝ) :=
      (⋂ i ∈ s, {z | D z i < z.2}) ∩ (⋂ i ∈ t, {z | z.2 < D z i})
    have hD (i : Fin n) : Continuous (fun z => D z i) := by
      unfold D
      fun_prop
    have hU : IsOpen U := by
      exact (isOpen_biInter_finset fun i _ => isOpen_lt (hD i) continuous_snd).inter
        (isOpen_biInter_finset fun i _ => isOpen_lt continuous_snd (hD i))
    let a : Fin m → ℝ := fun j => f (EuclideanSpace.basisFun (Fin m) ℝ j)
    have heval (i : Fin n) : D (a, c) i = f (rationalPlacement q i) := by
      have he := congrArg f ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (rationalPlacement q i))
      simpa [D, a, rationalPlacement, map_sum, EuclideanSpace.basisFun_repr, mul_comm] using he
    have hmem : (a, c) ∈ U := by
      simp only [U, mem_inter_iff, mem_iInter, mem_ofPred_eq, heval]
      exact ⟨ha, hb⟩
    let F : (Fin m → ℚ) × ℚ → (Fin m → ℝ) × ℝ :=
      fun z => (fun j => (z.1 j : ℝ), (z.2 : ℝ))
    have hF : DenseRange F :=
      (DenseRange.piMap (fun _ : Fin m => Rat.denseRange_cast)).prodMap Rat.denseRange_cast
    obtain ⟨_, hq, ⟨⟨b, r⟩, rfl⟩⟩ := hF.inter_open_nonempty _ hU ⟨(a, c), hmem⟩
    simp only [U, mem_inter_iff, mem_iInter, mem_ofPred_eq, D, F] at hq
    refine ⟨b, r, fun i hi => ?_, fun i hi => ?_⟩
    · exact_mod_cast hq.1 i hi
    · exact_mod_cast hq.2 i hi

/-- Rational vertex certificates in dimensions zero, one, and two. -/
def H1 : Prop := ∀ d ≤ 2, ∀ (n : ℕ) (K : Set (Finset (Fin n))), IsSimplicialComplex K →
  Nonempty (realization K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) →
  ∃ q : Fin n → Fin (d + 1) → ℚ, RationalCertificate K q

/-- Rational vertex certificates in dimensions at least three. -/
def H2 : Prop := ∀ d ≥ 3, ∀ (n : ℕ) (K : Set (Finset (Fin n))), IsSimplicialComplex K →
  Nonempty (realization K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) →
  ∃ q : Fin n → Fin (d + 1) → ℚ, RationalCertificate K q

theorem main : H1 → H2 → type_of% @OMA.S_mo_423313.main := by
  intro h₁ h₂ d n K hK hS
  have h : ∃ q : Fin n → Fin (d + 1) → ℚ, RationalCertificate K q := by
    by_cases hd : d ≤ 2
    · exact h₁ d hd n K hK hS
    · exact h₂ d (by omega) n K hK hS
  obtain ⟨q, hq⟩ := h
  exact ⟨rationalPlacement q, linearEmbedding_of_separators hK ((rationalCertificate_iff K q).mp hq)⟩

theorem rational_certificate_criterion : (type_of% @OMA.S_mo_423313.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => main h.1 h.2⟩
  all_goals
    intro d _ n K hK hS
    obtain ⟨v, hv⟩ := h d n K hK hS
    obtain ⟨q, hq⟩ := exists_rational_separators (separators_of_linearEmbedding hv)
    exact ⟨q, (rationalCertificate_iff K q).mpr hq⟩

end OMA.R_mo_423313_R1
