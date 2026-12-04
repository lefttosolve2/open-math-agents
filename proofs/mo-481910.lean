import OMAStatements.S_mo_481910

namespace OMA
open Filter Polynomial Module LieAlgebra LieModule LieSubalgebra

lemma cartan_map {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (g : L ≃ₗ⁅ℂ⁆ L) :
    (H.map g.toLieHom).IsCartanSubalgebra := by
  refine ⟨(g.lieSubalgebraMap H).nilpotent_iff_equiv_nilpotent.mp inferInstance, ?_⟩
  apply le_antisymm _ (LieSubalgebra.le_normalizer _)
  intro x hx
  have he : g.symm x ∈ H.normalizer := by
    apply (H.mem_normalizer_iff _).mpr
    intro z hz
    have hg : g z ∈ H.map g.toLieHom := ⟨z, hz, rfl⟩
    obtain ⟨v, hv, he⟩ := ((H.map g.toLieHom).mem_normalizer_iff x).mp hx (g z) hg
    have hh : g ⁅g.symm x, z⁆ = g v := by
      rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
      exact he.symm
    exact g.injective hh ▸ hv
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at he
  exact ⟨g.symm x, he, g.apply_symm_apply x⟩

lemma regular_cartan_dim (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧ finrank ℂ H = LieAlgebra.rank ℂ L := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular ℂ L
  have h := (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx
  refine ⟨engel ℂ x, ⟨?_, normalizer_engel _ _⟩, h⟩
  apply isNilpotent_of_forall_le_engel
  intro y hy
  let E : {e : LieSubalgebra ℂ L | ∃ z ∈ engel ℂ x, engel ℂ z = e} :=
    ⟨engel ℂ x, x, self_mem_engel _ _, rfl⟩
  suffices hb : IsBot E from @hb ⟨engel ℂ y, y, hy, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin
  · exact Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp (inferInstance : Infinite ℂ))
  · exact le_rfl
  · rintro ⟨_, z, hz, rfl⟩ hzle
    have heq : engel ℂ z = engel ℂ x := by
      apply LieSubalgebra.toSubmodule_injective
      apply Submodule.eq_of_le_of_finrank_le hzle
      change finrank ℂ (engel ℂ x) ≤ finrank ℂ (engel ℂ z)
      rw [h]
      exact LieAlgebra.rank_le_finrank_engel ℂ z
    exact heq.ge

lemma avoid_hyperplanes {M ι : Type*} [AddCommGroup M] [Module ℂ M] [Finite ι]
    (f : ι → M →ₗ[ℂ] ℂ) (hf : ∀ i, f i ≠ 0) : ∃ x, ∀ i, f i x ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  suffices hs : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, f i x ≠ 0 by simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ : ∃ y, f a y ≠ 0 := by
      by_contra! hh
      exact hf a (LinearMap.ext (by simpa using hh))
    have hline (i : ι) (hi : i ∈ insert a s) :
        ∀ᶠ t : ℂ in cofinite, f i (x + t • y) ≠ 0 := by
      by_cases hiy : f i y = 0
      · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left (fun h => hy (h ▸ hiy))
        exact Filter.Eventually.of_forall (fun t => by simpa [hiy] using hx _ his)
      · filter_upwards [Filter.eventually_cofinite_ne (-(f i x) / f i y)] with t ht
        intro he
        apply ht
        exact (eq_div_iff hiy).mpr <| (add_eq_zero_iff_eq_neg').mp (by simpa using he : f i x + t * f i y = 0)
    have ht : ∀ᶠ t : ℂ in cofinite, ∀ i ∈ insert a s, f i (x + t • y) ≠ 0 :=
      (Filter.eventually_all_finite (↑(insert a s : Finset ι) : Set ι).toFinite).mpr hline
    obtain ⟨t, ht⟩ := ht.exists
    exact ⟨x + t • y, ht⟩

lemma cartan_rank_le {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    LieAlgebra.rank ℂ L ≤ finrank ℂ H := by
  obtain ⟨x, hx⟩ := avoid_hyperplanes
    (fun α : {α : Weight ℂ H L // α.IsNonZero} => α.1.toLinear) (fun α => by
      exact fun h => α.2 (Weight.coe_toLinear_eq_zero_iff.mp h))
  let N : LieSubmodule ℂ H L := genWeightSpaceOf L 0 x
  have hN : N ≤ H.toLieSubmodule := by
    rw [eq_iSup_inf_genWeightSpace ℂ H L N]
    apply iSup_le
    intro α
    by_cases hα : α.IsZero
    · simpa only [hα.eq, rootSpace_zero_eq] using
        (inf_le_right : N ⊓ genWeightSpace L (α : H → ℂ) ≤ genWeightSpace L α)
    · have hh : α x ≠ 0 := hx ⟨α, hα⟩
      have hd := disjoint_genWeightSpaceOf ℂ H L (x := x) hh.symm
      have hbot : N ⊓ genWeightSpace L α = ⊥ :=
        (hd.mono_right (genWeightSpace_le_genWeightSpaceOf L x α)).eq_bot
      rw [hbot]
      exact bot_le
  have hle : engel ℂ (x : L) ≤ H := fun y hy => hN hy
  exact (rank_le_finrank_engel ℂ (x : L)).trans (Submodule.finrank_mono hle)

lemma choose_optimal {X : Type*} [Nonempty X] (r c : X → ℕ) (b : ℕ) (hr : ∀ x, r x ≤ b) :
    ∃ x, (∀ y, r y ≤ r x) ∧ (∀ y, r y = r x → c x ≤ c y) := by
  classical
  obtain ⟨n, ⟨x, hx⟩, hn⟩ := Set.exists_max_image (Set.range r) id
    ((Set.finite_Iic b).subset (by rintro _ ⟨x, rfl⟩; exact hr x)) (Set.range_nonempty r)
  have he : ∃ m, ∃ y, r y = n ∧ c y = m := ⟨c x, x, hx, rfl⟩
  obtain ⟨y, hy, hc⟩ := Nat.find_spec he
  refine ⟨y, ?_, ?_⟩
  · intro z
    rw [hy]
    exact hn _ ⟨z, rfl⟩
  · intro z hz
    rw [hc]
    exact Nat.find_min' he ⟨z, hz.trans hy, rfl⟩

lemma sum_powers_mem {M : Type*} [AddCommGroup M] [Module ℂ M] (S : Submodule ℂ M)
    (v : ℕ → M) (n : ℕ) (h : {t : ℂ | (∑ i ∈ Finset.range n, t ^ i • v i) ∈ S}.Infinite)
    (j : ℕ) (hj : j < n) : v j ∈ S := by
  classical
  let b := Basis.ofVectorSpace ℂ (M ⧸ S)
  have hz (k : Basis.ofVectorSpaceIndex ℂ (M ⧸ S)) :
      (∑ i ∈ Finset.range n, monomial i (b.repr (S.mkQ (v i)) k) : ℂ[X]) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply h.mono
    intro t ht
    have hq : S.mkQ (∑ i ∈ Finset.range n, t ^ i • v i) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ht
    simpa [Polynomial.IsRoot.def, eval_finsetSum, eval_monomial, mul_comm] using
      congrArg (fun x => b.repr x k) hq
  rw [← Submodule.Quotient.mk_eq_zero]
  apply b.repr.injective
  ext k
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) (hz k)
  simpa [coeff_sum, coeff_monomial, hj, b] using hc

lemma shear_sup {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
    (U : Submodule ℂ M) (f g : P →ₗ[ℂ] M) (v : M) (c : P → ℂ)
    (hf : ∀ z, f z = g z - c z • v) (w : P) (hw : g w ∈ U) (hc : c w ≠ 0) :
    U ⊔ f.range = (U ⊔ g.range) ⊔ ℂ ∙ v := by
  have hv : v ∈ U ⊔ f.range := by
    have hx : g w ∈ U ⊔ f.range := (le_sup_left : U ≤ U ⊔ f.range) hw
    have hy : f w ∈ U ⊔ f.range := (le_sup_right : f.range ≤ U ⊔ f.range) (LinearMap.mem_range_self f w)
    have hh := (U ⊔ f.range).smul_mem (c w)⁻¹ ((U ⊔ f.range).sub_mem hx hy)
    rwa [hf, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul] at hh
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) ?_
    rintro _ ⟨z, rfl⟩
    rw [hf]
    have hx : g z ∈ U ⊔ g.range := (le_sup_right : g.range ≤ U ⊔ g.range) (LinearMap.mem_range_self g z)
    have hy : c z • v ∈ (ℂ ∙ v : Submodule ℂ M) := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    exact Submodule.sub_mem _ ((le_sup_left : U ⊔ g.range ≤ _) hx) ((le_sup_right : (ℂ ∙ v) ≤ _) hy)
  · refine sup_le (sup_le le_sup_left ?_) ?_
    · rintro _ ⟨z, rfl⟩
      have hy : f z ∈ U ⊔ f.range := (le_sup_right : f.range ≤ U ⊔ f.range) (LinearMap.mem_range_self f z)
      have hh := (U ⊔ f.range).add_mem hy ((U ⊔ f.range).smul_mem (c z) hv)
      rwa [hf, sub_add_cancel] at hh
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)

section
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

noncomputable def cartMap (H : LieSubalgebra ℂ L) (g : L ≃ₗ⁅ℂ⁆ L) : H →ₗ[ℂ] L :=
  g.toLinearEquiv.toLinearMap ∘ₗ H.incl.toLinearMap

noncomputable def sumCart (U : Submodule ℂ L) (H : LieSubalgebra ℂ L) (g : L ≃ₗ⁅ℂ⁆ L) : Submodule ℂ L :=
  U ⊔ (cartMap H g).range

noncomputable def rootIndices {ι : Type*} [Fintype ι] (e : ι → L) (S : Submodule ℂ L)
    (g : L ≃ₗ⁅ℂ⁆ L) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j => g (e j) ∈ S)

lemma cartMap_range (H : LieSubalgebra ℂ L) (g : L ≃ₗ⁅ℂ⁆ L) :
    (H.map g.toLieHom).toSubmodule = (cartMap H g).range := by
  ext x
  constructor <;> rintro ⟨u, hu⟩
  · obtain ⟨hu, he⟩ := hu
    exact ⟨⟨u, hu⟩, he⟩
  · exact ⟨u, u.property, hu⟩

variable [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

lemma optimal_root {ι : Type*} [Fintype ι]
    (e : ι → L) (U : Submodule ℂ L) (g : L ≃ₗ⁅ℂ⁆ L) (w : H) (hw : g (w : L) ∈ U)
    (hr : ∀ f, finrank ℂ (sumCart U H f) ≤ finrank ℂ (sumCart U H g))
    (hc : ∀ f, finrank ℂ (sumCart U H f) = finrank ℂ (sumCart U H g) →
      (rootIndices e (sumCart U H g) g).card ≤ (rootIndices e (sumCart U H f) f).card)
    (i : ι) (α : H → ℂ) (hα : α w ≠ 0) (A : ℂ → L ≃ₗ⁅ℂ⁆ L)
    (hA : ∀ t (z : H), A t z = (z : L) - (t * α z) • e i)
    (n : ℕ) (hn : 1 < n) (v : ℕ → L → L)
    (hv : ∀ t y, A t y = ∑ k ∈ Finset.range n, t ^ k • v k y)
    (hv0 : ∀ y, v 0 y = y) (hv1 : ∀ y, v 1 y = ⁅e i, y⁆) :
    g (e i) ∈ sumCart U H g ∧ ∀ j, g (e j) ∈ sumCart U H g → g ⁅e i, e j⁆ ∈ sumCart U H g := by
  classical
  let S := sumCart U H g
  let f (t : ℂ) := (A t).trans g
  have ht (t : ℂ) (ht0 : t ≠ 0) : sumCart U H (f t) = S ⊔ ℂ ∙ g (e i) := by
    apply shear_sup U _ _ _ (fun z => t * α z) _ w hw (mul_ne_zero ht0 hα)
    intro z
    change g (A t z) = g (z : L) - (t * α z) • g (e i)
    rw [hA, map_sub, map_smul]
  have hi : g (e i) ∈ S := by
    have hle : S ≤ sumCart U H (f 1) := by rw [ht 1 one_ne_zero]; exact le_sup_left
    have heq := Submodule.eq_of_le_of_finrank_le hle (hr (f 1))
    rw [ht 1 one_ne_zero] at heq
    exact heq ▸ (show g (e i) ∈ S ⊔ ℂ ∙ g (e i) from
      (le_sup_right : (ℂ ∙ g (e i)) ≤ _) (Submodule.mem_span_singleton_self _))
  refine ⟨hi, fun j hj => ?_⟩
  have ht' : ∀ᶠ t : ℂ in cofinite, sumCart U H (f t) = S := by
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℂ)] with t ht0
    rw [ht t ht0, sup_eq_left]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hi)
  have hpoly (t : ℂ) (y : L) : f t y = ∑ k ∈ Finset.range n, t ^ k • g (v k y) := by
    change g (A t y) = _
    simp only [hv, map_sum, map_smul]
  have hmiss (k : ι) : ∀ᶠ t : ℂ in cofinite, g (e k) ∉ S → f t (e k) ∉ S := by
    by_cases hk : g (e k) ∈ S
    · exact Filter.Eventually.of_forall fun _ h => (h hk).elim
    · apply Filter.eventually_cofinite.mpr
      by_contra he
      have hinf : {t : ℂ | (∑ l ∈ Finset.range n, t ^ l • g (v l (e k))) ∈ S}.Infinite := by
        change ¬ _
        simpa [hpoly, hk] using he
      exact hk (by simpa [hv0] using sum_powers_mem S _ n hinf 0 (by omega))
  have hmiss' := (Filter.eventually_all.mpr hmiss : ∀ᶠ t : ℂ in cofinite, ∀ k, g (e k) ∉ S → f t (e k) ∉ S)
  have hevent : ∀ᶠ t : ℂ in cofinite, f t (e j) ∈ S := by
    filter_upwards [ht', hmiss'] with t ht0 hmt
    let P := rootIndices e S g
    let Q := rootIndices e S (f t)
    have hQP : Q ⊆ P := by
      intro k hk
      simp only [Q, rootIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simpa [P, rootIndices] using (not_imp_not.mp (hmt k) hk)
    have hPQ : P.card ≤ Q.card := by
      have hh := hc (f t) (by rw [ht0])
      simpa only [ht0, P, Q, S] using hh
    have heq := Finset.eq_of_subset_of_card_le hQP hPQ
    have hp : j ∈ P := by simpa [P, rootIndices] using hj
    rw [← heq] at hp
    simpa [Q, rootIndices] using hp
  have hinf : {t : ℂ | (∑ k ∈ Finset.range n, t ^ k • g (v k (e j))) ∈ S}.Infinite := by
    simpa only [← hpoly, Set.compl_ofPred, not_not] using (Filter.eventually_cofinite.mp hevent).infinite_compl
  simpa [hv1] using sum_powers_mem S _ n hinf 1 hn

lemma orbit_rank_piece (U : Submodule ℂ L) (g : L ≃ₗ⁅ℂ⁆ L) (hh : finrank ℂ U + finrank ℂ H ≤ finrank ℂ L)
    (ha : sumCart U H g = ⊤) : U ⊓ (H.map g.toLieHom).toSubmodule = ⊥ := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U (H.map g.toLieHom).toSubmodule
  have hr := (g.lieSubalgebraMap H).toLinearEquiv.finrank_eq
  have htop : (U ⊔ (H.map g.toLieHom).toSubmodule) = ⊤ := by
    rw [cartMap_range]
    exact ha
  rw [htop, finrank_top] at hd
  change finrank ℂ H = finrank ℂ ↥(H.map g.toLieHom).toSubmodule at hr
  exact Submodule.finrank_eq_zero.mp (by omega)

lemma upper_piece (hr : 0 < LieAlgebra.rank ℂ L)
    (hcart : ∀ T : LieSubalgebra ℂ L, T.IsCartanSubalgebra → LieAlgebra.rank ℂ L ≤ finrank ℂ T)
    (d : ℤ) (hd : ∀ U : Submodule ℂ L, (finrank ℂ U : ℤ) ≤ d →
      ∃ T : LieSubalgebra ℂ L, T.IsCartanSubalgebra ∧ U ⊓ T.toSubmodule = ⊥) :
    d ≤ (finrank ℂ L : ℤ) - LieAlgebra.rank ℂ L := by
  classical
  by_contra! hh
  have hrn := LieAlgebra.rank_le_finrank ℂ L
  let n := finrank ℂ L - LieAlgebra.rank ℂ L + 1
  have hn : n ≤ finrank ℂ L := by omega
  let e : Fin n → Fin (finrank ℂ L) := fun i => ⟨i, lt_of_lt_of_le i.isLt hn⟩
  have he : Function.Injective e := fun a b hab => Fin.ext (congrArg (fun j : Fin (finrank ℂ L) => j.val) hab)
  let b := Module.finBasis ℂ L
  let U := Submodule.span ℂ (Set.range (b ∘ e))
  have hu : finrank ℂ U = n := by
    change finrank ℂ (Submodule.span ℂ (Set.range (b ∘ e))) = n
    rw [finrank_span_eq_card (b.linearIndependent.comp e he), Fintype.card_fin]
  obtain ⟨T, hT, hdj⟩ := hd U (by rw [hu]; omega)
  have hdim := hcart T hT
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U T.toSubmodule
  rw [hdj, finrank_bot, add_zero, hu] at hsup
  have hb := Submodule.finrank_le (U ⊔ T.toSubmodule)
  change _ ≤ finrank ℂ ↥T.toSubmodule at hdim
  omega

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
variable {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

lemma root_le_test (S : Submodule ℂ L) (h : ∀ (β : Weight ℂ H L), (rootSpace H β).toSubmodule ≤ S) : S = ⊤ := by
  have ht := (iSup_le h : (⨆ β : Weight ℂ H L, (rootSpace H β).toSubmodule) ≤ S)
  rwa [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule, top_le_iff] at ht

lemma root_nilp {α : H → ℂ} {a : L} (ha : a ∈ rootSpace H α) (hα : α ≠ 0) :
    IsNilpotent (ad ℂ L a) := by
  classical
  have hβ (β : Weight ℂ H L) : ∀ᶠ n : ℕ in Filter.atTop, rootSpace H (n • α + β) = ⊥ :=
    eventually_genWeightSpace_smul_add_eq_bot L α β hα
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all).2 hβ)
  refine ⟨n, ?_⟩
  have aux (β : Weight ℂ H L) {v : L} (hv : v ∈ rootSpace H β) (k : ℕ) :
      (ad ℂ L a ^ k) v ∈ rootSpace H (k • α + β) := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      change ⁅a, (ad ℂ L a ^ k) v⁆ ∈ rootSpace H ((k + 1) • α + β)
      rw [succ_nsmul', add_assoc]
      exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L α (k • α + β) ha ih
  apply LinearMap.ker_eq_top.mp (root_le_test (H := H) _ fun β x hx => ?_)
  have he := aux β hx n
  rw [hn n le_rfl β] at he
  exact (LieSubmodule.mem_bot _).mp he

end

section
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℚ L]

noncomputable def rootExp (a : L) (ha : IsNilpotent (ad ℂ L a)) (t : ℂ) : L ≃ₗ⁅ℂ⁆ L :=
  (LieDerivation.ad ℂ L (t • a)).exp (by
    rw [LieDerivation.coe_ad_apply_eq_ad_apply, map_smul]
    exact ha.smul t)

lemma rootExp_polynomial (a : L) (ha : IsNilpotent (ad ℂ L a)) (n : ℕ)
    (hn : ad ℂ L a ^ n = 0) (t : ℂ) (x : L) :
    rootExp a ha t x = ∑ i ∈ Finset.range n, t ^ i • ((↑i.factorial : ℚ)⁻¹ • (ad ℂ L a ^ i) x) := by
  rw [rootExp, LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply, map_smul]
  have hf : (t • ad ℂ L a) ^ n = 0 := by rw [_root_.smul_pow, hn, smul_zero]
  rw [IsNilpotent.exp_eq_sum hf, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [_root_.smul_pow, LinearMap.smul_apply, LinearMap.smul_apply, smul_comm]

lemma rootExp_on_cartan [FiniteDimensional ℂ L] [IsSimple ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    {α : H → ℂ} {a : L} (ha : a ∈ rootSpace H α) (hn : IsNilpotent (ad ℂ L a))
    (t : ℂ) (x : H) : rootExp a hn t x = (x : L) - (t * α x) • a := by
  have he : ⁅a, (x : L)⁆ = -(α x) • a := by
    rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module, IsKilling.lie_eq_smul_of_mem_rootSpace ha, neg_smul]
  have hp : (ad ℂ L (t • a) ^ 2) (x : L) = 0 := by
    rw [pow_two, Module.End.mul_apply]
    change ⁅t • a, ⁅t • a, (x : L)⁆⁆ = 0
    simp [smul_lie, lie_smul, he]
  rw [rootExp, LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply]
  have hn' : IsNilpotent (ad ℂ L (t • a)) := by rw [map_smul]; exact hn.smul t
  change (IsNilpotent.exp (ad ℂ L (t • a))) • (x : L) = _
  rw [IsNilpotent.exp_smul_eq_sum hp hn']
  norm_num [Finset.sum_range_succ, Module.End.smul_def, LieAlgebra.ad_apply, smul_lie, he, smul_smul, sub_eq_add_neg]

end

lemma lieSpan_stable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (s : Set L) (T : Submodule ℂ L)
    (hs : s ⊆ T) (h : ∀ x ∈ s, ∀ y ∈ T, ⁅x, y⁆ ∈ T) : (lieSpan ℂ L s).toSubmodule ≤ T := by
  let B : LieSubalgebra ℂ L :=
    { carrier := {x | x ∈ T ∧ ∀ y ∈ T, ⁅x, y⁆ ∈ T}
      zero_mem' := by simp
      add_mem' := fun hx hy => ⟨T.add_mem hx.1 hy.1, fun z hz => by rw [add_lie]; exact T.add_mem (hx.2 z hz) (hy.2 z hz)⟩
      smul_mem' := fun t _ hx => ⟨T.smul_mem t hx.1, fun z hz => by rw [smul_lie]; exact T.smul_mem t (hx.2 z hz)⟩
      lie_mem' := fun {x y} hx hy => ⟨hx.2 y hy.1, fun z hz => by
        rw [lie_lie]
        exact T.sub_mem (hx.2 _ (hy.2 z hz)) (hy.2 _ (hx.2 z hz))⟩ }
  have hb : lieSpan ℂ L s ≤ B := lieSpan_le.mpr (fun x hx => ⟨hs hx, h x hx⟩)
  exact fun x hx => (hb hx).1

section
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
variable {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

lemma bracket_generates (w : H) (hw : (w : L) ≠ 0) :
    lieSpan ℂ L (Set.range (ad ℂ L (w : L))) = ⊤ := by
  let A := lieSpan ℂ L (Set.range (ad ℂ L (w : L)))
  have hr (v : L) : ⁅(w : L), v⁆ ∈ A := subset_lieSpan ⟨v, rfl⟩
  have hcomm (x : L) (hx : ⁅(w : L), x⁆ = 0) : x ∈ A.normalizer := by
    apply (A.mem_normalizer_iff x).mpr
    intro y hy
    induction hy using lieSpan_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      change ⁅x, ⁅(w : L), v⁆⁆ ∈ A
      have hz : ⁅x, (w : L)⁆ = 0 := by rw [← lie_skew x (w : L), hx, neg_zero]
      rw [leibniz_lie, hz, zero_lie, zero_add]
      exact hr _
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add]; exact A.add_mem hu hv
    | smul t u _ hu => rw [lie_smul]; exact A.smul_mem t hu
    | lie u v hu0 hv0 hu hv => rw [leibniz_lie]; exact A.add_mem (A.lie_mem hu hv0) (A.lie_mem hu0 hv)
  have ht : A.normalizer.toSubmodule = ⊤ := root_le_test (H := H) _ (by
    intro β v hv
    have he : ⁅(w : L), v⁆ = β w • v := IsKilling.lie_eq_smul_of_mem_rootSpace hv w
    by_cases hβ : β w = 0
    · exact hcomm v (by simp [he, hβ])
    · have hvA : v ∈ A := by
        have hh := A.smul_mem (β w)⁻¹ (hr v)
        rwa [he, smul_smul, inv_mul_cancel₀ hβ, one_smul] at hh
      exact A.le_normalizer hvA)
  obtain ⟨I, hI⟩ := (LieSubalgebra.exists_lieIdeal_coe_eq_iff ℂ A).mpr (by
    intro x y hy
    exact (A.mem_normalizer_iff x).mp (by change x ∈ A.normalizer.toSubmodule; simp [ht]) y hy)
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with h | h
  · exfalso
    apply hw
    have hh : w ∈ ⨅ β : Weight ℂ H L, β.ker := by
      apply (Submodule.mem_iInf _).mpr
      intro β
      change β w = 0
      obtain ⟨v, hv, hv0⟩ := β.exists_ne_zero
      have hv' := hr v
      rw [← hI] at hv'
      change ⁅(w : L), v⁆ ∈ I at hv'
      rw [h] at hv'
      have hz := (LieSubmodule.mem_bot _).mp hv'
      have he : ⁅(w : L), v⁆ = β w • v := IsKilling.lie_eq_smul_of_mem_rootSpace hv w
      rw [he] at hz
      exact (smul_eq_zero.mp hz).resolve_right hv0
    have hwb : w = 0 := by simpa using hh
    simp [hwb]
  · change A = ⊤
    simpa [h] using hI.symm

lemma generation_piece (w : H) (T : Submodule ℂ L)
    (e : {α : Weight ℂ H L // α.IsNonZero} → L)
    (he : ∀ i, e i ∈ rootSpace H i.1) (he0 : ∀ i, e i ≠ 0)
    (heact : ∀ i, i.1 w ≠ 0 → e i ∈ T ∧ ∀ j, e j ∈ T → ⁅e i, e j⁆ ∈ T)
    (hgen : lieSpan ℂ L (Set.range (ad ℂ L (w : L))) = ⊤) : T = ⊤ := by
  let A := {y : L | y ∈ T ∧ ∃ β : H → ℂ, y ∈ rootSpace H β}
  let P := Submodule.span ℂ A
  let s := {y : L | ∃ i, i.1 w ≠ 0 ∧ e i = y}
  have hPT : P ≤ T := Submodule.span_le.mpr (fun y hy => hy.1)
  have hscalar (i : {α : Weight ℂ H L // α.IsNonZero}) {x : L} (hx : x ∈ rootSpace H i.1) :
      ∃ a : ℂ, x = a • e i := by
    have hd : finrank ℂ (rootSpace H i.1).toSubmodule = 1 := IsKilling.finrank_rootSpace_eq_one i.1 i.2
    have hh : x ∈ (ℂ ∙ e i : Submodule ℂ L) := by
      rw [← eq_span_singleton_of_mem_of_finrank_eq_one hd (he i) (he0 i)]
      exact hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hh
    exact ⟨a, ha.symm⟩
  have hall {β : H → ℂ} {x : L} (hx : x ∈ rootSpace H β) :
      x ∈ H ∨ ∃ (i : {α : Weight ℂ H L // α.IsNonZero}) (a : ℂ), x = a • e i := by
    by_cases hβ : β = 0
    · left
      change x ∈ H.toLieSubmodule
      rwa [hβ, rootSpace_zero_eq] at hx
    by_cases hx0 : x = 0
    · left
      simp [hx0]
    let b : Weight ℂ H L := ⟨β, by
      intro h
      change x ∈ genWeightSpace L β at hx
      rw [h] at hx
      exact hx0 ((LieSubmodule.mem_bot _).mp hx)⟩
    exact Or.inr (let i : {α : Weight ℂ H L // α.IsNonZero} := ⟨b, hβ⟩; ⟨i, hscalar i hx⟩)
  have hs : s ⊆ P := by
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨(heact i hi).1, _, he i⟩
  have hstable : ∀ x ∈ s, ∀ y ∈ P, ⁅x, y⁆ ∈ P := by
    rintro _ ⟨i, hi, rfl⟩ y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hyT, β, hyβ⟩ := hy
      apply Submodule.subset_span
      refine ⟨?_, (i.1 : H → ℂ) + β, ?_⟩
      · rcases hall hyβ with hyH | ⟨j, a, rfl⟩
        · have hbr : ⁅e i, y⁆ = -(i.1 ⟨y, hyH⟩) • e i := by
            rw [← lie_skew]
            change -⁅(⟨y, hyH⟩ : H), e i⁆ = _
            rw [IsKilling.lie_eq_smul_of_mem_rootSpace (he i), neg_smul]
          rw [hbr]
          exact T.smul_mem _ (heact i hi).1
        · by_cases ha : a = 0
          · simp [ha]
          · have hj := T.smul_mem a⁻¹ hyT
            rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hj
            rw [lie_smul]
            exact T.smul_mem a ((heact i hi).2 j hj)
      · exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L i.1 β (he i) hyβ
    | zero => simp
    | add x y _ _ hx hy => rw [lie_add]; exact P.add_mem hx hy
    | smul t x _ hx => rw [lie_smul]; exact P.smul_mem t hx
  let B := lieSpan ℂ L s
  let C := B.toSubmodule.comap (ad ℂ L (w : L))
  have hC : C = ⊤ := by
    apply root_le_test (H := H)
    intro β x hx
    change ⁅(w : L), x⁆ ∈ B
    have heq : ⁅(w : L), x⁆ = β w • x := IsKilling.lie_eq_smul_of_mem_rootSpace hx w
    rw [heq]
    by_cases hβ : β w = 0
    · simp [hβ]
    · have hβ' : β.IsNonZero := fun h => hβ (by simp [h.eq])
      let j : {α : Weight ℂ H L // α.IsNonZero} := ⟨β, hβ'⟩
      obtain ⟨a, rfl⟩ := hscalar j hx
      exact B.smul_mem _ (B.smul_mem _ (subset_lieSpan ⟨j, hβ, rfl⟩))
  have hB : B = ⊤ := by
    have h := (lieSpan_le (R := ℂ) (K := B)).mpr (show Set.range (ad ℂ L (w : L)) ⊆ (B : Set L) by
      rintro _ ⟨x, rfl⟩
      exact (show x ∈ C by simp [hC]))
    rw [hgen] at h
    exact top_unique h
  have hle := lieSpan_stable s P hs hstable
  change B.toSubmodule ≤ P at hle
  rw [hB, LieSubalgebra.top_toSubmodule] at hle
  exact top_unique (hle.trans hPT)

set_option maxHeartbeats 800000 in
lemma avoid_cartan (U : Submodule ℂ L) (hU : finrank ℂ U + finrank ℂ H ≤ finrank ℂ L) :
    ∃ K : LieSubalgebra ℂ L, K.IsCartanSubalgebra ∧ U ⊓ K.toSubmodule = ⊥ := by
  classical
  let : LieAlgebra ℚ L := LieAlgebra.RestrictScalars.lieAlgebra ℚ ℂ L
  let : Nonempty (L ≃ₗ⁅ℂ⁆ L) := ⟨LieEquiv.refl⟩
  let ι := {α : Weight ℂ H L // α.IsNonZero}
  let : Fintype ι := Fintype.ofFinite ι
  choose e he he0 using fun i : ι => i.1.exists_ne_zero
  obtain ⟨g, hr, hc⟩ := choose_optimal
    (fun f : L ≃ₗ⁅ℂ⁆ L => finrank ℂ (sumCart U H f))
    (fun f => (rootIndices e (sumCart U H f) f).card)
    (finrank ℂ L) (fun f => Submodule.finrank_le _)
  refine ⟨H.map g.toLieHom, cartan_map H g, ?_⟩
  by_contra h0
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp h0
  have hzR : z ∈ (cartMap H g).range := by rw [← cartMap_range]; exact hz.2
  obtain ⟨w, hw⟩ := hzR
  change g (w : L) = z at hw
  have hw0 : (w : L) ≠ 0 := by intro h; apply hz0; simpa [h] using hw.symm
  have hwU : g (w : L) ∈ U := by rw [hw]; exact hz.1
  let S := sumCart U H g
  let T := S.comap g.toLinearEquiv.toLinearMap
  have ha (i : ι) (hi : i.1 w ≠ 0) : e i ∈ T ∧ ∀ j, e j ∈ T → ⁅e i, e j⁆ ∈ T := by
    obtain ⟨n, hn⟩ := root_nilp (he i) i.2
    have hnil : IsNilpotent (ad ℂ L (e i)) := ⟨n, hn⟩
    have hn' : ad ℂ L (e i) ^ (n + 2) = 0 := by rw [pow_add, hn, zero_mul]
    exact optimal_root e U g w hwU hr hc i i.1 hi (rootExp (e i) hnil)
      (rootExp_on_cartan (he i) hnil) (n + 2) (by omega)
      (fun k y => (↑k.factorial : ℚ)⁻¹ • (ad ℂ L (e i) ^ k) y)
      (rootExp_polynomial (e i) hnil (n + 2) hn')
      (by intro y; norm_num) (by intro y; norm_num [LieAlgebra.ad_apply])
  have hT : T = ⊤ := generation_piece w T e he he0 ha (bracket_generates w hw0)
  have ht : S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := g.surjective x
    exact (show y ∈ T by simp [hT])
  exact h0 (orbit_rank_piece U g hU ht)

end
end OMA

open Module

theorem OMA.solution : type_of% @OMA.S_mo_481910.main := by
  intro L _ _ _ _
  obtain ⟨H, hH, hr⟩ := OMA.regular_cartan_dim L
  let : H.IsCartanSubalgebra := hH
  let : Nontrivial L := LieAlgebra.IsSimple.nontrivial ℂ L
  have hrpos : 0 < LieAlgebra.rank ℂ L := by
    rw [← hr]
    exact Module.finrank_pos
  constructor
  · intro U hU
    apply OMA.avoid_cartan (H := H) U
    rw [hr]
    omega
  · intro d hd
    apply OMA.upper_piece hrpos (fun T hT => @OMA.cartan_rank_le L _ _ _ _ T hT) d
    exact hd
