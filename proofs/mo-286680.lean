import OMAStatements.S_mo_286680

/-!
# Disproof of mo-286680 (Residue fields of smooth Q-algebras)
Source: https://mathoverflow.net/questions/286680

Counterexample: take `A` to be the splitting field `K` of `p(X) = X^5 - 4X + 2` over `ℚ`.
Then `K` is a finite separable (hence smooth) `ℚ`-algebra with `Gal(K/ℚ) ≃ S_5`.
Any `ℚ`-algebra map `f : K → B` to a residually abelian `B` embeds `K` into some residue
field `E = B ⧸ 𝔪` which is a Kummer extension of an abelian extension `L` of `ℚ`.
By Galois descent along `M = K ∩ L`, commutators in `Gal(K/ℚ)` fix `M` pointwise and
the subgroup `Gal(K/M)` embeds into `Gal(E/L)` (abelian), forcing `Gal(K/ℚ)` to be
metabelian—contradicting `(S_5)'' ≠ 1`.
-/

namespace OMA.P_mo_286680

open Polynomial OMA.S_mo_286680

/-! ### Section 1: The polynomial `X^5 - 4X + 2` and its splitting field -/

private noncomputable def pZ : ℤ[X] := X ^ 5 - 4 * X + 2

private noncomputable def p : ℚ[X] := X ^ 5 - 4 * X + 2

private lemma pZ_map_cast : pZ.map (Int.castRingHom ℚ) = p := by
  simp [pZ, p]

private lemma pZ_monic : pZ.Monic := by
  rw [show pZ = X ^ 5 + (-4 * X + 2) by unfold pZ; ring]
  exact (monic_X_pow 5).add_of_left (by compute_degree!)

private lemma pZ_natDegree : pZ.natDegree = 5 := by
  unfold pZ
  compute_degree!

private lemma p_natDegree : p.natDegree = 5 := by
  rw [← pZ_map_cast, pZ_monic.natDegree_map]
  exact pZ_natDegree

private lemma p_irreducible : Irreducible p := by
  have hirrZ : Irreducible pZ := by
    have hprime : (Ideal.span {(2 : ℤ)}).IsPrime := by
      rw [Ideal.span_singleton_prime (by norm_num)]
      exact Int.prime_two
    have hpZ_eq : pZ = X ^ 5 - C 4 * X + C 2 := by unfold pZ; simp
    have h4X : ∀ k : ℕ, (C (4 : ℤ) * X).coeff k = if 1 = k then 4 else 0 := fun k => by
      rw [coeff_C_mul, coeff_X]
      split_ifs <;> ring
    apply Polynomial.irreducible_of_eisenstein_criterion hprime
    · rw [pZ_monic.leadingCoeff]
      intro hmem
      rw [Ideal.mem_span_singleton] at hmem
      norm_num at hmem
    · intro n hn
      have hdeg : pZ.degree = 5 := by unfold pZ; compute_degree!
      rw [hdeg] at hn
      have hn' : n < 5 := Nat.cast_lt.mp hn
      rw [Ideal.mem_span_singleton, hpZ_eq]
      interval_cases n <;> simp only [coeff_add, coeff_sub, coeff_X_pow, h4X, coeff_C] <;> norm_num
    · have hdeg : pZ.degree = 5 := by unfold pZ; compute_degree!
      rw [hdeg]; norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hpZ_eq]
      simp only [coeff_add, coeff_sub, coeff_X_pow, h4X, coeff_C]
      norm_num
    · exact pZ_monic.isPrimitive
  rw [← pZ_map_cast, ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pZ_monic.isPrimitive]
  exact hirrZ

private lemma p_smooth_splittingField : Algebra.Smooth ℚ p.SplittingField := by
  have : Algebra.IsAlgebraic ℚ p.SplittingField := Algebra.IsAlgebraic.of_finite ℚ p.SplittingField
  have : Algebra.IsSeparable ℚ p.SplittingField := Algebra.IsSeparable.of_integral ℚ p.SplittingField
  have : Algebra.FormallyEtale ℚ p.SplittingField :=
    Algebra.FormallyEtale.of_isSeparable ℚ p.SplittingField
  have : Algebra.FiniteType ℚ p.SplittingField :=
    Module.Finite.finiteType (R := ℚ) (A := p.SplittingField)
  have : Algebra.FinitePresentation ℚ p.SplittingField :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

/-! ### Section 2: Full Galois group `p.Gal ≃* Perm (Fin 5)` and non-metabelianness -/

private lemma card_rootSet_complex : Fintype.card (p.rootSet ℂ) = 5 := by
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← (IsAlgClosed.splits (p.map (algebraMap ℚ ℂ))).natDegree_eq_card_roots,
    natDegree_map, p_natDegree]
  exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr p_irreducible.separable)

private lemma two_le_card_rootSet_real : 2 ≤ Fintype.card (p.rootSet ℝ) := by
  let f : ℝ → ℝ := fun x => x ^ 5 - 4 * x + 2
  have hcont : Continuous f := by fun_prop
  have h1 : (0 : ℝ) ∈ Set.Icc (f (-2)) (f 0) := by norm_num [f]
  have h2 : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by norm_num [f]
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 0) hcont.continuousOn h1
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn h2
  have hr₁_ne : r₁ ≠ 0 := by
    intro h0; subst h0; norm_num [f] at hr₁_eq
  have hr₂_ne : r₂ ≠ 0 := by
    intro h0; subst h0; norm_num [f] at hr₂_eq
  have hr₁_lt : r₁ < 0 := lt_of_le_of_ne hr₁_mem.2 hr₁_ne
  have hr₂_gt : 0 < r₂ := lt_of_le_of_ne hr₂_mem.1 hr₂_ne.symm
  have hr_ne : r₁ ≠ r₂ := ne_of_lt (lt_trans hr₁_lt hr₂_gt)
  have hp_ne : p ≠ 0 := p_irreducible.ne_zero
  have hae₁ : aeval r₁ p = 0 := by
    simpa [p, f, map_add, map_sub, map_pow, map_mul, map_ofNat] using hr₁_eq
  have hae₂ : aeval r₂ p = 0 := by
    simpa [p, f, map_add, map_sub, map_pow, map_mul, map_ofNat] using hr₂_eq
  have hm₁ : r₁ ∈ p.rootSet ℝ := mem_rootSet.mpr ⟨hp_ne, hae₁⟩
  have hm₂ : r₂ ∈ p.rootSet ℝ := mem_rootSet.mpr ⟨hp_ne, hae₂⟩
  have hsub : ({⟨r₁, hm₁⟩, ⟨r₂, hm₂⟩} : Finset (p.rootSet ℝ)).card = 2 := by
    rw [Finset.card_pair]
    intro h
    exact hr_ne (congrArg Subtype.val h)
  rw [← hsub]
  exact Finset.card_le_univ _

private lemma prod_five_coeff_vieta (a b c d e : ℝ) :
    let q : ℝ[X] := (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)
    q.coeff 4 = -(a + b + c + d + e) ∧
    q.coeff 3 = a*b + a*c + a*d + a*e + b*c + b*d + b*e + c*d + c*e + d*e := by
  intro q
  have hq : q = X ^ 5
      - C (a + b + c + d + e) * X ^ 4
      + C (a*b + a*c + a*d + a*e + b*c + b*d + b*e + c*d + c*e + d*e) * X ^ 3
      - C (a*b*c + a*b*d + a*b*e + a*c*d + a*c*e + a*d*e + b*c*d + b*c*e + b*d*e + c*d*e) * X ^ 2
      + C (a*b*c*d + a*b*c*e + a*b*d*e + a*c*d*e + b*c*d*e) * X
      - C (a*b*c*d*e) := by
    simp only [q, map_add, map_mul]
    ring
  rw [hq]
  constructor
  · simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]
    simp
  · simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]
    simp

private lemma card_rootSet_real_le_four : Fintype.card (p.rootSet ℝ) ≤ 4 := by
  by_contra h
  have hge : 5 ≤ Fintype.card (p.rootSet ℝ) := by omega
  let pR : ℝ[X] := p.map (algebraMap ℚ ℝ)
  have hpR_eq : pR = X ^ 5 - 4 * X + 2 := by simp [pR, p]
  have hpR_monic : pR.Monic := by
    dsimp [pR]
    rw [← pZ_map_cast, Polynomial.map_map]
    exact pZ_monic.map _
  have hpR_deg : pR.natDegree = 5 := by
    dsimp [pR]
    rw [natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℝ)), p_natDegree]
  have hnodup : pR.roots.Nodup :=
    nodup_roots ((separable_map (algebraMap ℚ ℝ)).mpr p_irreducible.separable)
  have hcard_roots : pR.roots.card = 5 := by
    have h1 : Fintype.card (p.rootSet ℝ) = pR.roots.card := by
      simp_rw [rootSet_def, pR, Finset.coe_sort_coe, Fintype.card_coe]
      exact Multiset.toFinset_card_of_nodup hnodup
    have h2 : pR.roots.card ≤ pR.natDegree := card_roots' pR
    omega
  have hsplits : pR.Splits := splits_iff_card_roots.mpr (by rw [hcard_roots, hpR_deg])
  have hprod : pR = (pR.roots.map fun r => X - C r).prod :=
    hsplits.eq_prod_roots_of_monic hpR_monic
  have hl : pR.roots.toList.length = 5 := by simp [hcard_roots]
  rcases hl_eq : pR.roots.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩
  all_goals try (simp [hl_eq] at hl)
  have hm : pR.roots = {a, b, c, d, e} := by
    rw [← Multiset.coe_toList pR.roots, hl_eq]
    rfl
  have hpR_factor : pR = (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e) := by
    rw [hprod, hm]
    simp [mul_assoc]
  have hc4 : pR.coeff 4 = 0 := by rw [hpR_eq]; simp [coeff_X_pow, coeff_X]
  have hc3 : pR.coeff 3 = 0 := by rw [hpR_eq]; simp [coeff_X_pow, coeff_X]
  obtain ⟨hv4, hv3⟩ := prod_five_coeff_vieta a b c d e
  rw [← hpR_factor, hc4] at hv4
  rw [← hpR_factor, hc3] at hv3
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = 0 := by
    linear_combination (a + b + c + d + e) * hv4 + 2 * hv3
  have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e]
  have ha_root : a ∈ pR.roots := by rw [hm]; simp
  have ha_eval : pR.eval a = 0 := isRoot_of_mem_roots ha_root
  rw [ha0, hpR_eq] at ha_eval
  norm_num at ha_eval

private lemma perm5_not_metabelian :
    ∃ a₁ b₁ a₂ b₂ : Equiv.Perm (Fin 5),
      (a₁ * b₁ * a₁⁻¹ * b₁⁻¹) * (a₂ * b₂ * a₂⁻¹ * b₂⁻¹) ≠
      (a₂ * b₂ * a₂⁻¹ * b₂⁻¹) * (a₁ * b₁ * a₁⁻¹ * b₁⁻¹) := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 3 4, ?_⟩
  intro h
  have h0 := congrArg (fun f : Equiv.Perm (Fin 5) => f 0) h
  revert h0
  decide

private lemma p_gal_not_metabelian :
    ∃ σ₁ τ₁ σ₂ τ₂ : p.SplittingField ≃ₐ[ℚ] p.SplittingField,
      (σ₁ * τ₁ * σ₁⁻¹ * τ₁⁻¹) * (σ₂ * τ₂ * σ₂⁻¹ * τ₂⁻¹) ≠
      (σ₂ * τ₂ * σ₂⁻¹ * τ₂⁻¹) * (σ₁ * τ₁ * σ₁⁻¹ * τ₁⁻¹) := by
  have : Fact (p.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom p ℂ) :=
    Polynomial.Gal.galActionHom_bijective_of_prime_degree' p_irreducible
      (by rw [p_natDegree]; exact Nat.prime_five)
      (by have := card_rootSet_complex; have := card_rootSet_real_le_four; omega)
      (by have := card_rootSet_complex; have := two_le_card_rootSet_real; omega)
  let e₁ : p.Gal ≃* Equiv.Perm (p.rootSet ℂ) :=
    MulEquiv.ofBijective (Polynomial.Gal.galActionHom p ℂ) hbij
  let σ : p.rootSet ℂ ≃ Fin 5 := Fintype.equivFinOfCardEq card_rootSet_complex
  let conj : Equiv.Perm (p.rootSet ℂ) ≃* Equiv.Perm (Fin 5) := {
    toFun := fun π => σ.symm.trans (π.trans σ)
    invFun := fun π => σ.trans (π.trans σ.symm)
    left_inv := fun π => by ext x; simp
    right_inv := fun π => by ext x; simp
    map_mul' := fun π₁ π₂ => by ext x; simp
  }
  let e : p.Gal ≃* Equiv.Perm (Fin 5) := e₁.trans conj
  obtain ⟨a₁, b₁, a₂, b₂, hneq⟩ := perm5_not_metabelian
  refine ⟨e.symm a₁, e.symm b₁, e.symm a₂, e.symm b₂, ?_⟩
  intro h
  apply hneq
  apply e.symm.injective
  simp only [map_mul, map_inv]
  exact h

/-! ### Section 3: Metabelian obstruction via embedding into an abelian-over-abelian tower -/

private lemma rat_ringHom_eq {R : Type*} [DivisionRing R] (f g : ℚ →+* R) : f = g := by
  ext r
  simp only [eq_ratCast]

private lemma gal_metabelian_of_embed
    {K E : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [Field E] [Algebra ℚ E] (ι : K →ₐ[ℚ] E)
    (L : IntermediateField ℚ E) (hL_gal : IsGalois ℚ L)
    (hL_comm : ∀ σ τ : L ≃ₐ[ℚ] L, σ * τ = τ * σ)
    (hE_gal : IsGalois L E) (hE_comm : ∀ σ τ : E ≃ₐ[L] E, σ * τ = τ * σ) :
    ∀ σ₁ τ₁ σ₂ τ₂ : K ≃ₐ[ℚ] K,
      (σ₁ * τ₁ * σ₁⁻¹ * τ₁⁻¹) * (σ₂ * τ₂ * σ₂⁻¹ * τ₂⁻¹) =
      (σ₂ * τ₂ * σ₂⁻¹ * τ₂⁻¹) * (σ₁ * τ₁ * σ₁⁻¹ * τ₁⁻¹) := by
  classical
  let M : IntermediateField ℚ K := {
    carrier := {x : K | ι x ∈ L}
    mul_mem' := fun hx hy => by simp [map_mul, L.mul_mem hx hy]
    one_mem' := by simp [L.one_mem]
    add_mem' := fun hx hy => by simp [map_add, L.add_mem hx hy]
    zero_mem' := by simp [L.zero_mem]
    algebraMap_mem' := fun r => by simp
    inv_mem' := fun {x} hx => by change ι x⁻¹ ∈ L; rw [map_inv₀]; exact L.inv_mem hx
  }
  have : Normal ℚ L := hL_gal.to_normal
  have : Normal L E := hE_gal.to_normal
  have hpres : ∀ (σ : K ≃ₐ[ℚ] K) {x : K}, x ∈ M → σ x ∈ M := by
    intro σ x hx
    change ι (σ x) ∈ L
    let y : L := ⟨ι x, hx⟩
    let q : ℚ[X] := minpoly ℚ y
    have hy_int : IsIntegral ℚ y := hL_gal.to_normal.isIntegral y
    have hq_monic : q.Monic := minpoly.monic hy_int
    have hq_y : aeval y q = 0 := minpoly.aeval ℚ y
    have hq_x : aeval x q = 0 := by
      apply ι.injective
      rw [map_zero]
      change ι (aeval x q) = 0
      rw [← Polynomial.aeval_algHom_apply ι x q]
      have hiy : ι x = algebraMap L E y := rfl
      rw [hiy, aeval_def]
      have hrat : algebraMap ℚ E = (algebraMap L E).comp (algebraMap ℚ L) := rat_ringHom_eq _ _
      rw [hrat, ← Polynomial.hom_eval₂]
      change algebraMap L E (aeval y q) = 0
      rw [hq_y, map_zero]
    have hq_sx : aeval (σ x) q = 0 := by
      rw [Polynomial.aeval_algHom_apply σ x q, hq_x, map_zero]
    have hq_isx : eval₂ (algebraMap ℚ E) (ι (σ x)) q = 0 := by
      change aeval (ι (σ x)) q = 0
      rw [Polynomial.aeval_algHom_apply ι (σ x) q, hq_sx, map_zero]
    have hsplits : (q.map (algebraMap ℚ L)).Splits := Normal.splits hL_gal.to_normal y
    have hprodL : q.map (algebraMap ℚ L) = ((q.map (algebraMap ℚ L)).roots.map fun a => X - C a).prod :=
      hsplits.eq_prod_roots_of_monic (hq_monic.map (algebraMap ℚ L))
    have hprodE : q.map (algebraMap ℚ E) =
        ((q.map (algebraMap ℚ L)).roots.map fun a => X - C (algebraMap L E a)).prod := by
      have hcomp : q.map (algebraMap ℚ E) = (q.map (algebraMap ℚ L)).map (algebraMap L E) := by
        rw [Polynomial.map_map]
        congr 1
        exact rat_ringHom_eq (algebraMap ℚ E) ((algebraMap L E).comp (algebraMap ℚ L))
      rw [hcomp, hprodL, Polynomial.map_multiset_prod, Multiset.map_map]
      simp [Function.comp_apply]
    rw [← Polynomial.eval_map, hprodE, eval_multiset_prod, Multiset.map_map,
      Multiset.prod_eq_zero_iff] at hq_isx
    simp only [Multiset.mem_map, Function.comp_apply, eval_sub, eval_X, eval_C] at hq_isx
    obtain ⟨a, _, ha_eq⟩ := hq_isx
    have hval : ι (σ x) = algebraMap L E a := sub_eq_zero.mp ha_eq
    rw [hval]
    exact a.2
  let j : M →ₐ[ℚ] L := {
    toFun := fun x => ⟨ι x.1, x.2⟩
    map_one' := Subtype.ext (map_one ι)
    map_mul' := fun a b => Subtype.ext (map_mul ι a.1 b.1)
    map_zero' := Subtype.ext (map_zero ι)
    map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1)
    commutes' := fun r => Subtype.ext
      (congrArg (fun f : ℚ →+* E => f r)
        (rat_ringHom_eq
          (ι.toRingHom.comp ((algebraMap M K).comp (algebraMap ℚ M)))
          ((algebraMap L E).comp (algebraMap ℚ L))))
  }
  have hj_inj : Function.Injective j := fun a b hab =>
    Subtype.ext (ι.injective (congrArg Subtype.val hab))
  let resM (σ : K ≃ₐ[ℚ] K) : M ≃ₐ[ℚ] M := {
    toFun := fun x => ⟨σ x.1, hpres σ x.2⟩
    invFun := fun x => ⟨σ⁻¹ x.1, hpres σ⁻¹ x.2⟩
    left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
    right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1)
    map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1)
    map_add' := fun a b => Subtype.ext (map_add σ a.1 b.1)
    commutes' := fun r => Subtype.ext
      (congrArg (fun f : ℚ →+* K => f r)
        (rat_ringHom_eq
          (σ.toAlgHom.toRingHom.comp ((algebraMap M K).comp (algebraMap ℚ M)))
          ((algebraMap M K).comp (algebraMap ℚ M))))
  }
  have hcomm_M : ∀ (σ τ : K ≃ₐ[ℚ] K) {x : K}, x ∈ M → (σ * τ * σ⁻¹ * τ⁻¹) x = x := by
    intro σ τ x hx
    let M' : IntermediateField ℚ L := j.fieldRange
    let eM : M ≃ₐ[ℚ] M' := AlgEquiv.ofInjectiveField j
    let lift_to_L (γ : K ≃ₐ[ℚ] K) : L ≃ₐ[ℚ] L :=
      (eM.symm.trans ((resM γ).trans eM)).liftNormal L
    have hlift_apply : ∀ (γ : K ≃ₐ[ℚ] K) (m : M), lift_to_L γ (j m) = j (resM γ m) := by
      intro γ m
      have hm_eq : j m = algebraMap M' L (eM m) := rfl
      rw [hm_eq, AlgEquiv.liftNormal_commutes]
      dsimp [AlgEquiv.trans_apply]
      rw [eM.symm_apply_apply]
      rfl
    have hst : (resM σ) * (resM τ) = (resM τ) * (resM σ) := by
      apply AlgEquiv.ext
      intro m
      apply hj_inj
      have lhs_eq : j ((resM σ * resM τ) m) = (lift_to_L σ * lift_to_L τ) (j m) := by
        simp [AlgEquiv.mul_apply, hlift_apply]
      have rhs_eq : j ((resM τ * resM σ) m) = (lift_to_L τ * lift_to_L σ) (j m) := by
        simp [AlgEquiv.mul_apply, hlift_apply]
      rw [lhs_eq, rhs_eq, hL_comm]
    have hres_mul : ∀ a b : K ≃ₐ[ℚ] K, resM (a * b) = resM a * resM b := fun a b => by
      ext m; rfl
    have hres_inv : ∀ a : K ≃ₐ[ℚ] K, resM a⁻¹ = (resM a)⁻¹ := fun a => by
      ext m; rfl
    have hres_comm : resM (σ * τ * σ⁻¹ * τ⁻¹) = 1 := by
      simp only [hres_mul, hres_inv, hst]
      group
    have hpt := congrArg (fun (f : M ≃ₐ[ℚ] M) => (f ⟨x, hx⟩).1) hres_comm
    simpa [resM] using hpt
  have hlift_E : ∀ (α : K ≃ₐ[ℚ] K), (∀ x ∈ M, α x = x) →
      ∃ αE : E ≃ₐ[L] E, ∀ x : K, αE (ι x) = ι (α x) := by
    intro α hα
    let αM : K ≃ₐ[M] K := {
      toFun := fun z => α z
      invFun := fun z => α.symm z
      left_inv := fun z => α.symm_apply_apply z
      right_inv := fun z => α.apply_symm_apply z
      map_mul' := α.map_mul
      map_add' := α.map_add
      commutes' := fun m => hα m.1 m.2
    }
    have : FiniteDimensional M K := FiniteDimensional.right ℚ M K
    have : Algebra.IsAlgebraic M K := Algebra.IsAlgebraic.of_finite M K
    have : Algebra.IsSeparable M K := Algebra.IsSeparable.of_integral M K
    have hMK_gal : IsGalois M K := IsGalois.tower_top_of_isGalois ℚ M K
    have : Normal M K := hMK_gal.to_normal
    obtain ⟨θ, hprim⟩ := Field.exists_primitive_element M K
    let g : M[X] := minpoly M θ
    let h : L[X] := minpoly L (ι θ)
    have hθ_int : IsIntegral M θ := Algebra.IsIntegral.isIntegral θ
    have hiθ_int : IsIntegral L (ι θ) := hE_gal.to_normal.isIntegral (ι θ)
    have hg_monic : g.Monic := minpoly.monic hθ_int
    have hh_monic : h.Monic := minpoly.monic hiθ_int
    have hh_irr : Irreducible h := minpoly.irreducible hiθ_int
    have hιM : ι.toRingHom.comp (algebraMap M K) = (algebraMap L E).comp j.toRingHom := rfl
    have haeval_gj : aeval (ι θ) (g.map j.toRingHom) = 0 := by
      rw [aeval_def, Polynomial.eval₂_map, ← hιM]
      have hev : eval₂ (ι.toRingHom.comp (algebraMap M K)) (ι θ) g = ι (aeval θ g) :=
        (Polynomial.hom_eval₂ g (algebraMap M K) ι.toRingHom θ).symm
      rw [hev, minpoly.aeval M θ, map_zero]
    have h_dvd_gj : h ∣ g.map j.toRingHom := minpoly.dvd L (ι θ) haeval_gj
    have h_eq_gj : h = g.map j.toRingHom := by
      have hg_splitsK : (g.map (algebraMap M K)).Splits := Normal.splits hMK_gal.to_normal θ
      have hg_splitsE : (g.map (ι.toRingHom.comp (algebraMap M K))).Splits := by
        simpa [Polynomial.map_map] using hg_splitsK.map ι.toRingHom
      have hg_ne0 : g.map (ι.toRingHom.comp (algebraMap M K)) ≠ 0 :=
        (hg_monic.map _).ne_zero
      have h_dvdE : h.map (algebraMap L E) ∣ g.map (ι.toRingHom.comp (algebraMap M K)) := by
        rw [hιM, ← Polynomial.map_map]
        exact Polynomial.map_dvd (algebraMap L E) h_dvd_gj
      have hh_splitsE : (h.map (algebraMap L E)).Splits :=
        hg_splitsE.of_dvd hg_ne0 h_dvdE
      have hh_prodE : h.map (algebraMap L E) =
          ((h.map (algebraMap L E)).roots.map fun w => X - C w).prod :=
        hh_splitsE.eq_prod_roots_of_monic (hh_monic.map (algebraMap L E))
      have hroot_pre : ∀ w ∈ (h.map (algebraMap L E)).roots, ∃ r : K, ι r = w := by
        intro w hw
        have hw_eval : (h.map (algebraMap L E)).eval w = 0 := isRoot_of_mem_roots hw
        have hg_eval_w : (g.map (ι.toRingHom.comp (algebraMap M K))).eval w = 0 :=
          eval_eq_zero_of_dvd_of_eval_eq_zero h_dvdE hw_eval
        have hg_prodE : g.map (ι.toRingHom.comp (algebraMap M K)) =
            ((g.map (algebraMap M K)).roots.map fun r => X - C (ι r)).prod := by
          have h1 : g.map (ι.toRingHom.comp (algebraMap M K)) =
              (g.map (algebraMap M K)).map ι.toRingHom := by
            rw [Polynomial.map_map]
          rw [h1, hg_splitsK.eq_prod_roots_of_monic (hg_monic.map (algebraMap M K)),
            Polynomial.map_multiset_prod, Multiset.map_map]
          simp [Function.comp_apply]
        rw [hg_prodE, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hg_eval_w
        simp only [Multiset.mem_map, Function.comp_apply, eval_sub, eval_X, eval_C] at hg_eval_w
        obtain ⟨r, _, hr⟩ := hg_eval_w
        exact ⟨r, (sub_eq_zero.mp hr).symm⟩
      let pre : E → K := fun w => if hw : ∃ r : K, ι r = w then Classical.choose hw else 0
      let hK : K[X] := ((h.map (algebraMap L E)).roots.map fun w => X - C (pre w)).prod
      have hhK_map : hK.map ι.toRingHom = h.map (algebraMap L E) := by
        rw [hh_prodE]
        dsimp [hK]
        rw [Polynomial.map_multiset_prod, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun w hw => ?_
        have hw_ex := hroot_pre w hw
        have hpre : ι (pre w) = w := by
          dsimp [pre]
          rw [dif_pos hw_ex]
          exact Classical.choose_spec hw_ex
        simp [hpre]
      have hcoeff_M : ∀ k : ℕ, hK.coeff k ∈ M := by
        intro k
        change ι (hK.coeff k) ∈ L
        have hc : ι (hK.coeff k) = algebraMap L E (h.coeff k) := by
          calc ι (hK.coeff k) = (hK.map ι.toRingHom).coeff k := (coeff_map ι.toRingHom k).symm
            _ = (h.map (algebraMap L E)).coeff k := by rw [hhK_map]
            _ = algebraMap L E (h.coeff k) := coeff_map (algebraMap L E) k
        rw [hc]
        exact (h.coeff k).2
      let hM : M[X] := ∑ k ∈ hK.support, C ⟨hK.coeff k, hcoeff_M k⟩ * X ^ k
      have hhM_K : hM.map (algebraMap M K) = hK := by
        ext k
        dsimp [hM]
        rw [Polynomial.map_sum]
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        change (∑ x ∈ hK.support, C (hK.coeff x) * X ^ x).coeff k = hK.coeff k
        rw [finsetSum_coeff]
        simp only [coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq]
        split_ifs with hk
        · rfl
        · rw [mem_support_iff, ne_eq, not_not] at hk; exact hk.symm
      have hhM_L : hM.map j.toRingHom = h := by
        ext k
        have hc1 : ((hM.map j.toRingHom).coeff k : E) =
            (hM.map ((algebraMap L E).comp j.toRingHom)).coeff k := by
          change algebraMap L E ((hM.map j.toRingHom).coeff k) = _
          rw [coeff_map, coeff_map, RingHom.comp_apply]
        have hc2 : hM.map ((algebraMap L E).comp j.toRingHom) = hK.map ι.toRingHom := by
          rw [← hιM, ← Polynomial.map_map, hhM_K]
        have hc3 : (h.coeff k : E) = (h.map (algebraMap L E)).coeff k :=
          (coeff_map (algebraMap L E) k).symm
        change ((hM.map j.toRingHom).coeff k : E) = (h.coeff k : E)
        rw [hc1, hc2, hhK_map, ← hc3]
      have hθ_hM : aeval θ hM = 0 := by
        apply ι.injective
        rw [map_zero, aeval_def]
        change ι (eval₂ (algebraMap M K) θ hM) = 0
        have hev : ι (eval₂ (algebraMap M K) θ hM) =
            eval₂ (ι.toRingHom.comp (algebraMap M K)) (ι θ) hM :=
          Polynomial.hom_eval₂ hM (algebraMap M K) ι.toRingHom θ
        rw [hev, hιM, ← Polynomial.eval₂_map, hhM_L]
        exact minpoly.aeval L (ι θ)
      have hg_dvd_hM : g ∣ hM := minpoly.dvd M θ hθ_hM
      have hgj_dvd_h : g.map j.toRingHom ∣ h := by
        rw [← hhM_L]
        exact Polynomial.map_dvd j.toRingHom hg_dvd_hM
      exact Polynomial.eq_of_monic_of_associated hh_monic (hg_monic.map j.toRingHom)
        (associated_of_dvd_dvd h_dvd_gj hgj_dvd_h)
    have h_aeval_alpha : aeval (ι (αM θ)) h = 0 := by
      rw [h_eq_gj, aeval_def, Polynomial.eval₂_map, ← hιM]
      have hev : eval₂ (ι.toRingHom.comp (algebraMap M K)) (ι (αM θ)) g = ι (aeval (αM θ) g) :=
        (Polynomial.hom_eval₂ g (algebraMap M K) ι.toRingHom (αM θ)).symm
      rw [hev, Polynomial.aeval_algHom_apply αM θ g, minpoly.aeval M θ, map_zero, map_zero]
    have h_min_eq : minpoly L (ι (αM θ)) = h := by
      have hiα_int : IsIntegral L (ι (αM θ)) := hE_gal.to_normal.isIntegral (ι (αM θ))
      have hd1 : minpoly L (ι (αM θ)) ∣ h := minpoly.dvd L (ι (αM θ)) h_aeval_alpha
      have hd2 : h ∣ minpoly L (ι (αM θ)) :=
        (minpoly.irreducible hiα_int).dvd_symm hh_irr hd1
      exact Polynomial.eq_of_monic_of_associated (minpoly.monic hiα_int) hh_monic
        (associated_of_dvd_dvd hd1 hd2)
    have h_orb : ι (αM θ) ∈ MulAction.orbit (E ≃ₐ[L] E) (ι θ) :=
      (Normal.minpoly_eq_iff_mem_orbit (F := L) (E := E)).mp h_min_eq
    obtain ⟨αE, hαE_θ⟩ := h_orb
    refine ⟨αE, fun x => ?_⟩
    let S : IntermediateField M K := {
      carrier := {z : K | αE (ι z) = ι (α z)}
      mul_mem' := fun {a b} ha hb => by
        change αE (ι a) = ι (α a) at ha
        change αE (ι b) = ι (α b) at hb
        change αE (ι (a * b)) = ι (α (a * b))
        rw [map_mul, map_mul, ha, hb, ← map_mul, ← map_mul]
      one_mem' := by change αE (ι 1) = ι (α 1); simp
      add_mem' := fun {a b} ha hb => by
        change αE (ι a) = ι (α a) at ha
        change αE (ι b) = ι (α b) at hb
        change αE (ι (a + b)) = ι (α (a + b))
        rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
      zero_mem' := by change αE (ι 0) = ι (α 0); simp
      algebraMap_mem' := fun m => by
        change αE (ι (algebraMap M K m)) = ι (α (algebraMap M K m))
        have h1 : ι (algebraMap M K m) = algebraMap L E (j m) := rfl
        have h2 : α (algebraMap M K m) = algebraMap M K m := hα m.1 m.2
        rw [h2, h1]
        exact αE.commutes (j m)
      inv_mem' := fun a ha => by
        change αE (ι a) = ι (α a) at ha
        change αE (ι a⁻¹) = ι (α a⁻¹)
        rw [map_inv₀, map_inv₀, ha, ← map_inv₀, ← map_inv₀]
    }
    have hθ_S : θ ∈ S := hαE_θ
    have htop : (⊤ : IntermediateField M K) ≤ S := by
      rw [← hprim, IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hθ_S
    exact htop IntermediateField.mem_top
  intro σ₁ τ₁ σ₂ τ₂
  set c₁ := σ₁ * τ₁ * σ₁⁻¹ * τ₁⁻¹
  set c₂ := σ₂ * τ₂ * σ₂⁻¹ * τ₂⁻¹
  obtain ⟨e₁, he₁⟩ := hlift_E c₁ (fun x hx => hcomm_M σ₁ τ₁ hx)
  obtain ⟨e₂, he₂⟩ := hlift_E c₂ (fun x hx => hcomm_M σ₂ τ₂ hx)
  ext x
  apply ι.injective
  calc ι ((c₁ * c₂) x) = ι (c₁ (c₂ x)) := rfl
    _ = e₁ (ι (c₂ x)) := (he₁ _).symm
    _ = e₁ (e₂ (ι x)) := by rw [he₂]
    _ = (e₁ * e₂) (ι x) := rfl
    _ = (e₂ * e₁) (ι x) := by rw [hE_comm]
    _ = e₂ (e₁ (ι x)) := rfl
    _ = e₂ (ι (c₁ x)) := by rw [he₁]
    _ = ι (c₂ (c₁ x)) := he₂ _
    _ = ι ((c₂ * c₁) x) := rfl

/-! ### Section 4: Top-level disproof -/

end OMA.P_mo_286680

open OMA.S_mo_286680 OMA.P_mo_286680 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286680.main) := by
  intro h
  have : Algebra.Smooth ℚ p.SplittingField := p_smooth_splittingField
  have : Algebra.IsSeparable ℚ p.SplittingField :=
    Algebra.IsSeparable.of_integral ℚ p.SplittingField
  have : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  have : Normal ℚ p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois ℚ p.SplittingField := ⟨⟩
  obtain ⟨B, _, _, f, ⟨𝔪, h𝔪, L, ⟨hL_gal, hL_comm⟩, ⟨n, _, _, ⟨hE_gal, hE_comm⟩, _⟩⟩, _⟩ :=
    h p.SplittingField
  let _ : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let ι : p.SplittingField →ₐ[ℚ] (B ⧸ 𝔪) := (Ideal.Quotient.mkₐ ℚ 𝔪).comp f
  have hmeta := gal_metabelian_of_embed ι L hL_gal hL_comm hE_gal hE_comm
  obtain ⟨σ₁, τ₁, σ₂, τ₂, hneq⟩ := p_gal_not_metabelian
  exact hneq (hmeta σ₁ τ₁ σ₂ τ₂)

