import OMAStatements.S_mo_361856

open MvPolynomial OMA.S_mo_361856

namespace OMA.P_mo_361856

private lemma eval_zero_eq_constantCoeff (p : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval (0 : Fin 2 → ℂ) p = (p : MvPowerSeries (Fin 2) ℂ).constantCoeff := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval_C, MvPolynomial.coe_C, MvPowerSeries.constantCoeff_C]
  | add p q hp hq => rw [map_add, MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero,
      MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, MvPowerSeries.constantCoeff_X, mul_zero]

private lemma mem_originIdeal_iff (p : MvPolynomial (Fin 2) ℂ) :
    p ∈ originIdeal ↔ MvPolynomial.eval (0 : Fin 2 → ℂ) p = 0 := RingHom.mem_ker

private lemma fin2_degree (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  change d.sum (fun _ n => n) = d 0 + d 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma monomial_fin2 (d : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial d c =
      MvPolynomial.C c * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ d 0 * (MvPolynomial.X 1) ^ d 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  simp [Fin.prod_univ_two]

private lemma mem_originIdeal_pow_of_coeff_zero {N : ℕ} (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ d : Fin 2 →₀ ℕ, d.degree < N → p.coeff d = 0) : p ∈ originIdeal ^ N := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hdeg : N ≤ d.degree := not_lt.mp fun hlt => (MvPolynomial.mem_support_iff.mp hd) (hp d hlt)
  rw [monomial_fin2]
  have hprod : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ d 0 * (MvPolynomial.X 1) ^ d 1 ∈
      originIdeal ^ (d 0 + d 1) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (by simp) _) (Ideal.pow_mem_pow (by simp) _)
  rw [← fin2_degree d] at hprod
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hdeg hprod)

private lemma originIdeal_eq_span :
    originIdeal = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> simp))
  intro p hp
  rw [mem_originIdeal_iff] at hp; rw [p.as_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h0 : p.coeff 0 = 0 := by
      have := eval_zero_eq_constantCoeff p
      rw [hp, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe] at this
      exact this.symm
    exact MvPolynomial.mem_support_iff.mp hd h0
  rw [monomial_fin2]
  refine Ideal.mul_mem_left _ _ ?_
  by_cases h0 : d 0 = 0
  · have h1 : 1 ≤ d 1 := Nat.pos_of_ne_zero fun h1 => hd0 (by ext i; fin_cases i <;> simp [h0, h1])
    rw [h0, pow_zero, one_mul, ← Nat.sub_add_cancel h1, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · have h0' : 1 ≤ d 0 := Nat.pos_of_ne_zero h0
    rw [← Nat.sub_add_cancel h0', pow_succ, mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))

private lemma coeff_X_mul_ps (i : Fin 2) (r : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    (MvPowerSeries.X i * r).coeff d =
      if Finsupp.single i 1 ≤ d then r.coeff (d - Finsupp.single i 1) else 0 := by
  rw [MvPowerSeries.coeff_mul]
  have hterm : ∀ p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ),
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ).coeff p.1 * r.coeff p.2 =
        if p.1 = Finsupp.single i 1 then r.coeff p.2 else 0 := fun p => by
    rw [MvPowerSeries.coeff_X]; split_ifs <;> simp
  simp_rw [hterm]
  by_cases hle : Finsupp.single i 1 ≤ d
  · rw [if_pos hle, Finset.sum_eq_single (Finsupp.single i 1, d - Finsupp.single i 1)]
    · simp
    · intro p hp hne
      rw [if_neg]; intro h1; apply hne
      have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [h1] at hadd
      exact Prod.ext h1 (tsub_eq_of_eq_add_rev hadd.symm).symm
    · intro hnot; exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal, add_tsub_cancel_of_le hle]
  · rw [if_neg hle, Finset.sum_eq_zero]
    intro p hp; rw [if_neg]; intro h1; apply hle
    have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hadd, h1]; exact le_self_add

private lemma mem_span_X_pow_of_coeff_zero :
    ∀ (N : ℕ) (r : MvPowerSeries (Fin 2) ℂ),
      (∀ d : Fin 2 →₀ ℕ, d.degree < N → r.coeff d = 0) →
      r ∈ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ), MvPowerSeries.X 1}) ^ N
  | 0, _, _ => by simp
  | N + 1, r, hr => by
    let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
    let r₀ : MvPowerSeries (Fin 2) ℂ := fun d => r.coeff (d + e0)
    let r₁ : MvPowerSeries (Fin 2) ℂ := fun d => if d 0 = 0 then r.coeff (d + e1) else 0
    have hr_eq : r = MvPowerSeries.X 0 * r₀ + MvPowerSeries.X 1 * r₁ := by
      ext d
      rw [map_add, coeff_X_mul_ps, coeff_X_mul_ps]
      by_cases h0 : d 0 = 0
      · have hnot0 : ¬ (e0 ≤ d) := fun h => by have := h 0; simp [e0, h0] at this
        rw [if_neg hnot0, zero_add]
        by_cases h1 : d 1 = 0
        · have hnot1 : ¬ (e1 ≤ d) := fun h => by have := h 1; simp [e1, h1] at this
          rw [if_neg hnot1]
          have hd0 : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
          subst hd0; exact hr 0 (Nat.zero_lt_succ N)
        · have hle1 : e1 ≤ d := Finsupp.single_le_iff.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero h1))
          rw [if_pos hle1]
          have hsub0 : (d - e1) 0 = 0 := by simp [e1, h0]
          change r.coeff d = if (d - e1) 0 = 0 then r.coeff ((d - e1) + e1) else 0
          rw [if_pos hsub0, tsub_add_cancel_of_le hle1]
      · have hle0 : e0 ≤ d := Finsupp.single_le_iff.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0))
        rw [if_pos hle0]
        have hr1_zero : (if e1 ≤ d then r₁.coeff (d - e1) else 0) = 0 := by
          split_ifs with hle1
          · have hsub0 : (d - e1) 0 ≠ 0 := by simp [e1, h0]
            change (if (d - e1) 0 = 0 then _ else 0) = 0
            rw [if_neg hsub0]
          · rfl
        rw [hr1_zero, add_zero]
        change r.coeff d = r.coeff ((d - e0) + e0)
        rw [tsub_add_cancel_of_le hle0]
    have hr₀ : ∀ d : Fin 2 →₀ ℕ, d.degree < N → r₀.coeff d = 0 := fun d hd =>
      hr (d + e0) (by rw [fin2_degree] at hd ⊢; simp [e0]; omega)
    have hr₁ : ∀ d : Fin 2 →₀ ℕ, d.degree < N → r₁.coeff d = 0 := fun d hd => by
      change (if d 0 = 0 then r.coeff (d + e1) else 0) = 0
      split_ifs
      · exact hr (d + e1) (by rw [fin2_degree] at hd ⊢; simp [e1]; omega)
      · rfl
    rw [hr_eq, pow_succ']
    refine Ideal.add_mem _
      (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (mem_span_X_pow_of_coeff_zero N r₀ hr₀))
      (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (mem_span_X_pow_of_coeff_zero N r₁ hr₁))

private noncomputable def locToPS : O_P →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
  let toPS : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
    MvPolynomial.coeToMvPowerSeries.algHom ℂ
  have hunit : ∀ u : originIdeal.primeCompl, IsUnit (toPS.toRingHom u.1) := fun u => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hne : MvPolynomial.eval 0 u.1 ≠ 0 := fun h => u.2 ((mem_originIdeal_iff u.1).mpr h)
    have hcc : (u.1 : MvPowerSeries (Fin 2) ℂ).constantCoeff ≠ 0 := by
      rwa [← eval_zero_eq_constantCoeff]
    exact hcc.isUnit
  { IsLocalization.lift (M := originIdeal.primeCompl) hunit with
    commutes' := fun c => by
      change IsLocalization.lift (M := originIdeal.primeCompl) hunit
        (algebraMap (MvPolynomial (Fin 2) ℂ) O_P (algebraMap ℂ _ c)) = _
      rw [IsLocalization.lift_eq]; exact toPS.commutes c }

private lemma locToPS_algebraMap (p : MvPolynomial (Fin 2) ℂ) :
    locToPS (algebraMap (MvPolynomial (Fin 2) ℂ) O_P p) = (p : MvPowerSeries (Fin 2) ℂ) := by
  change IsLocalization.lift (M := originIdeal.primeCompl) _
    (algebraMap (MvPolynomial (Fin 2) ℂ) O_P p) = _
  rw [IsLocalization.lift_eq]; rfl

private noncomputable def truncPSAlgHom (f g : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hN : 0 < N) :
    MvPowerSeries (Fin 2) ℂ →ₐ[ℂ]
      (MvPolynomial (Fin 2) ℂ ⧸ (Ideal.span {f, g} ⊔ originIdeal ^ N)) :=
  let I := Ideal.span {f, g} ⊔ originIdeal ^ N
  let q : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ I) := Ideal.Quotient.mkₐ ℂ I
  { toFun := fun p => q (p.truncTotal N)
    map_one' := by change q (MvPowerSeries.truncTotal N 1) = 1; rw [MvPowerSeries.truncTotal_one hN.ne', map_one]
    map_mul' := fun p₁ p₂ => by
      change q ((p₁ * p₂).truncTotal N) = q (p₁.truncTotal N) * q (p₂.truncTotal N)
      rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mem_sup_right (mem_originIdeal_pow_of_coeff_zero _ fun d hd => ?_)
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal_eq_ite, if_pos hd,
        MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul p₁ p₂ hd, sub_self]
    map_zero' := by simp
    map_add' := fun p₁ p₂ => by simp
    commutes' := fun c => by
      change q (MvPowerSeries.truncTotal N (algebraMap ℂ _ c)) = algebraMap ℂ _ c
      rw [Algebra.algebraMap_eq_smul_one, map_smul, MvPowerSeries.truncTotal_one hN.ne',
        map_smul, map_one, ← Algebra.algebraMap_eq_smul_one] }

private lemma truncPSAlgHom_coe (f g : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hN : 0 < N)
    (p : MvPolynomial (Fin 2) ℂ) :
    truncPSAlgHom f g N hN (p : MvPowerSeries (Fin 2) ℂ) = Ideal.Quotient.mk _ p := by
  change Ideal.Quotient.mk _ ((p : MvPowerSeries (Fin 2) ℂ).truncTotal N) = Ideal.Quotient.mk _ p
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.mem_sup_right (mem_originIdeal_pow_of_coeff_zero _ fun d hd => ?_)
  rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal_eq_ite, if_pos hd,
    MvPolynomial.coeff_coe, sub_self]

private noncomputable def truncLocAlgHom (f g : MvPolynomial (Fin 2) ℂ) (N : ℕ) (_hN : 0 < N) :
    O_P →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ (Ideal.span {f, g} ⊔ originIdeal ^ N)) :=
  let I := Ideal.span {f, g} ⊔ originIdeal ^ N
  let q : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ I) := Ideal.Quotient.mkₐ ℂ I
  have hunit : ∀ u : originIdeal.primeCompl, IsUnit (q.toRingHom u.1) := fun u => by
    have hc : MvPolynomial.eval 0 u.1 ≠ 0 := fun h => u.2 ((mem_originIdeal_iff u.1).mpr h)
    let c := MvPolynomial.eval 0 u.1
    let m := u.1 - MvPolynomial.C c
    have hm : m ∈ originIdeal := by rw [mem_originIdeal_iff]; simp [m, c]
    have hmn : q m ^ N = 0 := by
      rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.pow_mem_pow hm N)
    let x := -(algebraMap ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) c⁻¹ * q m)
    have hcc : algebraMap ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) c *
        algebraMap ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    have hu_eq : q u.1 = algebraMap ℂ _ c * (1 - x) := by
      have huc : u.1 = MvPolynomial.C c + m := by simp [m]
      have hcm : q (MvPolynomial.C c) = algebraMap ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) c := rfl
      rw [huc, map_add, hcm, show 1 - x = 1 + algebraMap ℂ _ c⁻¹ * q m by simp [x],
        mul_add, mul_one, ← mul_assoc, hcc, one_mul]
    have hgeom : (1 - x) * ∑ i ∈ Finset.range N, x ^ i = 1 - x ^ N := by
      have h1 : (1 - x) * ∑ i ∈ Finset.range N, x ^ i = -((∑ i ∈ Finset.range N, x ^ i) * (x - 1)) := by
        rw [mul_comm, ← mul_neg, neg_sub]
      rw [h1, geom_sum_mul x N, neg_sub]
    have hxN : x ^ N = 0 := by
      change (-(algebraMap ℂ _ c⁻¹ * q m)) ^ N = 0
      rw [neg_pow, mul_pow, hmn, mul_zero, mul_zero]
    have hinv : q u.1 * (algebraMap ℂ _ c⁻¹ * ∑ i ∈ Finset.range N, x ^ i) = 1 := by
      rw [hu_eq, mul_assoc, ← mul_assoc (1 - x), mul_comm (1 - x) (algebraMap ℂ _ c⁻¹),
        mul_assoc (algebraMap ℂ _ c⁻¹), hgeom, hxN, sub_zero, mul_one, hcc]
    exact IsUnit.of_mul_eq_one _ hinv
  { IsLocalization.lift (M := originIdeal.primeCompl) hunit with
    commutes' := fun c => by
      change IsLocalization.lift (M := originIdeal.primeCompl) hunit
        (algebraMap (MvPolynomial (Fin 2) ℂ) O_P (algebraMap ℂ _ c)) = _
      rw [IsLocalization.lift_eq]; exact q.commutes c }

private lemma truncLocAlgHom_algebraMap (f g : MvPolynomial (Fin 2) ℂ) (N : ℕ) (_hN : 0 < N)
    (p : MvPolynomial (Fin 2) ℂ) :
    truncLocAlgHom f g N _hN (algebraMap (MvPolynomial (Fin 2) ℂ) O_P p) = Ideal.Quotient.mk _ p := by
  change IsLocalization.lift (M := originIdeal.primeCompl) _
    (algebraMap (MvPolynomial (Fin 2) ℂ) O_P p) = _
  rw [IsLocalization.lift_eq]; rfl

private lemma truncLocAlgHom_surjective (f g : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hN : 0 < N) :
    Function.Surjective (truncLocAlgHom f g N hN) := fun y => by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap _ O_P p, truncLocAlgHom_algebraMap f g N hN p⟩

private lemma truncPSAlgHom_surjective (f g : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hN : 0 < N) :
    Function.Surjective (truncPSAlgHom f g N hN) := fun y => by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨(p : MvPowerSeries (Fin 2) ℂ), truncPSAlgHom_coe f g N hN p⟩

private lemma truncLocAlgHom_ker (f g : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hN : 0 < N)
    (hpow : (originIdeal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P)) ^ N ≤
      Ideal.span {algebraMap (MvPolynomial (Fin 2) ℂ) O_P f,
        algebraMap (MvPolynomial (Fin 2) ℂ) O_P g}) :
    RingHom.ker (truncLocAlgHom f g N hN).toRingHom =
      Ideal.span {algebraMap (MvPolynomial (Fin 2) ℂ) O_P f,
        algebraMap (MvPolynomial (Fin 2) ℂ) O_P g} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective originIdeal.primeCompl x
    dsimp only at hx ⊢
    have ha0 : truncLocAlgHom f g N hN (algebraMap _ O_P a) = 0 := by
      have hmk := IsLocalization.mk'_spec' O_P a s
      rw [← hmk, map_mul, show truncLocAlgHom f g N hN (IsLocalization.mk' O_P a s) = 0 from
        RingHom.mem_ker.mp hx, mul_zero]
    rw [truncLocAlgHom_algebraMap, Ideal.Quotient.eq_zero_iff_mem] at ha0
    have ha_loc : algebraMap _ O_P a ∈
        Ideal.span {algebraMap _ O_P f, algebraMap _ O_P g} ⊔
          (originIdeal.map (algebraMap _ O_P)) ^ N := by
      rcases Submodule.mem_sup.mp ha0 with ⟨u, hu, v, hv, huv⟩
      rw [← huv, map_add]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [Ideal.mem_span_pair] at hu
        obtain ⟨c₁, c₂, rfl⟩ := hu
        simp only [map_add, map_mul]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hv
    have ha_in : algebraMap _ O_P a ∈ Ideal.span {algebraMap _ O_P f, algebraMap _ O_P g} :=
      (sup_eq_left.mpr hpow) ▸ ha_loc
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ ha_in
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl) <;>
    · change truncLocAlgHom f g N hN _ = 0
      rw [truncLocAlgHom_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.subset_span (by simp))

private lemma map_originIdeal_pow_le_span_X (N : ℕ) :
    ((originIdeal : Ideal (MvPolynomial (Fin 2) ℂ)) ^ N).map
        (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 2) (R := ℂ)) ≤
      (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ), MvPowerSeries.X 1}) ^ N := by
  rw [originIdeal_eq_span, Ideal.map_pow, Ideal.map_span]
  refine pow_le_pow_left' ?_ N
  rw [Ideal.span_le]
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with rfl | rfl <;> exact Ideal.subset_span (by simp)

private lemma span_fg_le_ker_truncPS (f g : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hN : 0 < N) :
    Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)} ≤
      RingHom.ker (truncPSAlgHom f g N hN).toRingHom := by
  rw [Ideal.span_le]
  rintro _ (rfl | rfl) <;>
  · change truncPSAlgHom f g N hN _ = 0
    rw [truncPSAlgHom_coe, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.subset_span (by simp))

private lemma truncPSAlgHom_ker (f g : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hN : 0 < N)
    (hpow : (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ), MvPowerSeries.X 1}) ^ N ≤
      Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)}) :
    RingHom.ker (truncPSAlgHom f g N hN).toRingHom =
      Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)} := by
  refine le_antisymm ?_ (span_fg_le_ker_truncPS f g N hN)
  intro p hp
  change Ideal.Quotient.mk _ (p.truncTotal N) = 0 at hp
  rw [Ideal.Quotient.eq_zero_iff_mem] at hp
  have h1 : ((p.truncTotal N : MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ) ∈
      Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)} := by
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, v, hv, huv⟩
    rw [← huv, MvPolynomial.coe_add]
    refine Ideal.add_mem _ ?_ (hpow (map_originIdeal_pow_le_span_X N (Ideal.mem_map_of_mem _ hv)))
    rw [Ideal.mem_span_pair] at hu
    obtain ⟨c₁, c₂, rfl⟩ := hu
    rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have h2 : p - (p.truncTotal N : MvPowerSeries (Fin 2) ℂ) ∈
      (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ), MvPowerSeries.X 1}) ^ N := by
    apply mem_span_X_pow_of_coeff_zero
    intro d hd
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite, if_pos hd, sub_self]
  rw [← sub_add_cancel p (p.truncTotal N : MvPowerSeries (Fin 2) ℂ)]
  exact Ideal.add_mem _ (hpow h2) h1

private lemma exact_subtype_mkQ {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (K : Submodule R M) : Function.Exact K.subtype K.mkQ := by
  intro x; simp [Submodule.Quotient.mk_eq_zero]

private lemma length_OP_of_zero_smul {M : Type*} [AddCommGroup M] [Module ℂ M] [Module O_P M]
    [IsScalarTower ℂ O_P M]
    (hm : (originIdeal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P)) • (⊤ : Submodule O_P M) = ⊥) :
    Module.length O_P M = Module.length ℂ M := by
  have hsub_eq : ∀ (N : Submodule ℂ M), ∃ N' : Submodule O_P M, N'.restrictScalars ℂ = N := by
    intro N
    refine ⟨{ N with smul_mem' := fun x v hv => ?_ }, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective originIdeal.primeCompl x
    dsimp only
    let c : ℂ := MvPolynomial.eval 0 a / MvPolynomial.eval 0 s.1
    have hs0 : MvPolynomial.eval 0 s.1 ≠ 0 := fun h => s.2 ((mem_originIdeal_iff s.1).mpr h)
    have hdiff : a - MvPolynomial.C c * s.1 ∈ originIdeal := by
      rw [mem_originIdeal_iff, map_sub, map_mul, MvPolynomial.eval_C,
        div_mul_cancel₀ _ hs0, sub_self]
    have hm_mem : IsLocalization.mk' O_P (a - MvPolynomial.C c * s.1) s ∈
        originIdeal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P) := by
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hdiff)
    have hx_eq : IsLocalization.mk' O_P a s =
        algebraMap ℂ O_P c + IsLocalization.mk' O_P (a - MvPolynomial.C c * s.1) s := by
      apply IsLocalization.mk'_eq_iff_eq_mul.mpr
      have h1 : algebraMap ℂ O_P c = algebraMap (MvPolynomial (Fin 2) ℂ) O_P (MvPolynomial.C c) := rfl
      rw [add_mul, h1, mul_comm (IsLocalization.mk' _ _ _), IsLocalization.mk'_spec',
        ← map_mul, ← map_add]
      congr 1; ring
    rw [hx_eq, add_smul]
    have h0 : IsLocalization.mk' O_P (a - MvPolynomial.C c * s.1) s • v = 0 := by
      have hmem : IsLocalization.mk' O_P (a - MvPolynomial.C c * s.1) s • v ∈
          (originIdeal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P)) • (⊤ : Submodule O_P M) :=
        Submodule.smul_mem_smul hm_mem trivial
      rw [hm] at hmem
      exact (Submodule.mem_bot _).mp hmem
    rw [h0, add_zero, algebraMap_smul]
    exact N.smul_mem c hv
  let e : Submodule O_P M ≃o Submodule ℂ M :=
    { toFun := Submodule.restrictScalars ℂ
      invFun := fun N => (hsub_eq N).choose
      left_inv := fun N => Submodule.restrictScalars_injective ℂ _ _ (hsub_eq (N.restrictScalars ℂ)).choose_spec
      right_inv := fun N => (hsub_eq N).choose_spec
      map_rel_iff' := Iff.rfl }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length, Order.krullDim_eq_of_orderIso e]

private lemma length_OP_eq_length_C :
    ∀ (N : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [Module O_P M] [IsScalarTower ℂ O_P M],
      (originIdeal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P)) ^ N • (⊤ : Submodule O_P M) = ⊥ →
      Module.length O_P M = Module.length ℂ M
  | 0, M, _, _, _, _, h0 => by
    rw [pow_zero, one_smul] at h0
    have : Subsingleton M := subsingleton_iff_forall_eq 0 |>.mpr fun v => by
      have : v ∈ (⊥ : Submodule O_P M) := h0 ▸ trivial
      exact (Submodule.mem_bot _).mp this
    simp [Module.length_eq_zero]
  | N + 1, M, _, _, _, _, hN1 => by
    let mP := originIdeal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P)
    let K : Submodule O_P M := mP • (⊤ : Submodule O_P M)
    have hK_pow : mP ^ N • (⊤ : Submodule O_P K) = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      refine Submodule.smul_induction_on hw (fun r hr z _ => ?_) (fun _ _ ha hb => Submodule.add_mem _ ha hb)
      ext
      have hmem : r • z.1 ∈ mP ^ N • (mP • (⊤ : Submodule O_P M)) :=
        Submodule.smul_mem_smul hr z.2
      rw [← Submodule.mul_smul, ← pow_succ, hN1] at hmem
      exact (Submodule.mem_bot _).mp hmem
    have hQ : mP • (⊤ : Submodule O_P (M ⧸ K)) = ⊥ := by
      rw [eq_bot_iff]
      intro q hq
      refine Submodule.smul_induction_on hq (fun r hr q' _ => ?_) (fun _ _ ha hb => Submodule.add_mem _ ha hb)
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      rw [← Submodule.Quotient.mk_smul, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr trivial
    have h1 := @Module.length_eq_add_of_exact O_P M _ _ _ K (M ⧸ K) _ _ _ _ K.subtype K.mkQ
      (Submodule.subtype_injective K) (Submodule.mkQ_surjective K) (@exact_subtype_mkQ O_P M _ _ _ K)
    have h2 := @Module.length_eq_add_of_exact ℂ M _ _ _
      (K.restrictScalars ℂ) (M ⧸ K.restrictScalars ℂ) _ _ _ _
      (K.restrictScalars ℂ).subtype (K.restrictScalars ℂ).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (@exact_subtype_mkQ ℂ M _ _ _ (K.restrictScalars ℂ))
    have hK_len : Module.length O_P K = Module.length ℂ K := length_OP_eq_length_C N K hK_pow
    have hQ_len : Module.length O_P (M ⧸ K) = Module.length ℂ (M ⧸ K) := length_OP_of_zero_smul hQ
    let qC : M →ₗ[ℂ] (M ⧸ K) := K.mkQ.restrictScalars ℂ
    have hqC_ker : LinearMap.ker qC = K.restrictScalars ℂ := by
      ext x; exact Submodule.Quotient.mk_eq_zero K
    have hQ_iso : (M ⧸ K.restrictScalars ℂ) ≃ₗ[ℂ] (M ⧸ K) :=
      (Submodule.quotEquivOfEq _ _ hqC_ker.symm).trans
        (qC.quotKerEquivOfSurjective (Submodule.mkQ_surjective K))
    rw [h1, h2, hK_len, hQ_len, hQ_iso.symm.length_eq]; rfl

private lemma length_powerSeries_quot_of_ne_zero (g' : PowerSeries ℂ) (hg' : g' ≠ 0) :
    Module.length ℂ (PowerSeries ℂ ⧸
      Submodule.restrictScalars ℂ (Ideal.span {g'})) = g'.order := by
  let n : ℕ := g'.order.toNat
  have hn : g'.order = (n : ℕ∞) :=
    (ENat.natCast_toNat (PowerSeries.order_finite_iff_ne_zero.mpr hg').ne).symm
  rw [hn]
  have hdvd : PowerSeries.X ^ n ∣ g' := PowerSeries.X_pow_dvd_iff.mpr fun d hd =>
    PowerSeries.coeff_of_lt_order_toNat d hd
  obtain ⟨u, hu_eq⟩ := hdvd
  have hu_coeff : PowerSeries.constantCoeff u ≠ 0 := by
    intro h0
    have hgn : PowerSeries.coeff n g' = 0 := by
      rw [hu_eq, show PowerSeries.coeff n (PowerSeries.X ^ n * u) =
          PowerSeries.coeff (0 + n) (PowerSeries.X ^ n * u) by simp,
        PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff, h0]
    exact PowerSeries.coeff_order hg' (by rw [show g'.order.toNat = n from rfl]; exact hgn)
  have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr hu_coeff.isUnit
  have hid : Ideal.span {g'} = Ideal.span {(PowerSeries.X : PowerSeries ℂ) ^ n} := by
    rw [hu_eq]; exact Ideal.span_singleton_mul_right_unit hu _
  rw [hid]
  let L : PowerSeries ℂ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun p i => PowerSeries.coeff i.1 p
      map_add' := fun p q => by ext i; simp
      map_smul' := fun c p => by ext i; simp }
  have hL_surj : Function.Surjective L := fun v => by
    refine ⟨∑ i : Fin n, PowerSeries.monomial i.1 (v i), ?_⟩
    ext j; simp [L, PowerSeries.coeff_monomial, Fin.val_inj]
  have hL_ker : LinearMap.ker L =
      Submodule.restrictScalars ℂ (Ideal.span {(PowerSeries.X : PowerSeries ℂ) ^ n}) := by
    ext p
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ i : Fin n, PowerSeries.coeff i.1 p = 0) ↔
      p ∈ Ideal.span {(PowerSeries.X : PowerSeries ℂ) ^ n}
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩
  have heq : (PowerSeries ℂ ⧸
      Submodule.restrictScalars ℂ (Ideal.span {(PowerSeries.X : PowerSeries ℂ) ^ n})) ≃ₗ[ℂ]
      (Fin n → ℂ) :=
    (Submodule.quotEquivOfEq _ _ hL_ker.symm).trans (L.quotKerEquivOfSurjective hL_surj)
  rw [heq.length_eq, Module.length_eq_finrank, Module.finrank_fin_fun]

private lemma not_finiteDimensional_powerSeries :
    ¬ FiniteDimensional ℂ (PowerSeries ℂ) := by
  intro hfin
  let N := Module.finrank ℂ (PowerSeries ℂ)
  have hli : LinearIndependent ℂ (fun i : Fin (N + 1) => (PowerSeries.X : PowerSeries ℂ) ^ i.1) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have hcoeff := congrArg (PowerSeries.coeff i.1) hg
    simp only [map_sum, map_smul, map_zero, PowerSeries.coeff_X_pow, smul_eq_mul,
      Fin.val_inj] at hcoeff
    simpa [Finset.sum_ite_eq'] using hcoeff
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

private noncomputable def idealQuot_linearEquiv_restrict {A : Type*} [CommRing A] [Algebra ℂ A] (I : Ideal A) :
    (A ⧸ Submodule.restrictScalars ℂ I) ≃ₗ[ℂ] (A ⧸ I) := by
  let q : A →ₗ[ℂ] (A ⧸ I) := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hker : LinearMap.ker q = Submodule.restrictScalars ℂ I := by
    ext x
    change Ideal.Quotient.mk I x = 0 ↔ x ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (q.quotKerEquivOfSurjective Ideal.Quotient.mk_surjective)

private lemma mem_maxIdeal_pow_of_finiteDimensional (f g : MvPolynomial (Fin 2) ℂ)
    (hfin : FiniteDimensional ℂ
      (MvPowerSeries (Fin 2) ℂ ⧸
        Submodule.restrictScalars ℂ
          (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)}))) :
    ∃ N : ℕ, 0 < N ∧
      (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ), MvPowerSeries.X 1}) ^ N ≤
        Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)} := by
  classical
  let A := MvPowerSeries (Fin 2) ℂ
  let I : Ideal A := Ideal.span {(f : A), (g : A)}
  let J : Ideal A := IsLocalRing.maximalIdeal A
  let M := A ⧸ I
  have : FiniteDimensional ℂ M := (idealQuot_linearEquiv_restrict I).finiteDimensional
  let S : ℕ → Submodule A M := fun k => J ^ k • (⊤ : Submodule A M)
  have hS_anti : ∀ k, S (k + 1) ≤ S k := fun k => by
    dsimp [S]; rw [pow_succ', Submodule.mul_smul]; exact Submodule.smul_le_right
  have hS_fg : ∀ k, (S k).FG := fun k => by
    let Sk : Submodule ℂ M := (S k).restrictScalars ℂ
    have : FiniteDimensional ℂ Sk := inferInstance
    obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := ℂ) (M := Sk)
    refine ⟨B.image Subtype.val, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
    · intro x hx; rw [Finset.coe_image, Set.mem_image] at hx; obtain ⟨b, _, rfl⟩ := hx; exact b.2
    · intro x hx
      have hx' : (⟨x, hx⟩ : Sk) ∈ Submodule.span ℂ (B : Set Sk) := by rw [hB]; trivial
      have hmap : (Submodule.span ℂ (B : Set Sk)).map Sk.subtype ≤
          (Submodule.span A ((B.image Subtype.val : Finset M) : Set M)).restrictScalars ℂ := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨b, hb, rfl⟩
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
      exact hmap ⟨⟨x, hx⟩, hx', rfl⟩
  have hstab : ∃ k, S (k + 1) = S k := by
    by_contra hno; push Not at hno
    have hlt : ∀ k, (S (k + 1)).restrictScalars ℂ < (S k).restrictScalars ℂ := fun k =>
      lt_of_le_of_ne (hS_anti k) fun heq => hno k (Submodule.restrictScalars_injective ℂ _ _ heq)
    have hdim : ∀ k, Module.finrank ℂ ((S k).restrictScalars ℂ) + k ≤ Module.finrank ℂ M := fun k => by
      induction k with
      | zero => simpa using Submodule.finrank_le ((S 0).restrictScalars ℂ)
      | succ k ih => have := Submodule.finrank_lt_finrank_of_lt (hlt k); omega
    have := hdim (Module.finrank ℂ M + 1); omega
  obtain ⟨k, hk⟩ := hstab
  have hk_le : S k ≤ J • S k := by conv_lhs => rw [← hk]; dsimp [S]; rw [pow_succ', Submodule.mul_smul]
  have hk_bot : S k = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J (S k) (hS_fg k) hk_le
      (IsLocalRing.maximalIdeal_le_jacobson _)
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  have hJ_le : J ^ (k + 1) ≤ I := le_trans (Ideal.pow_le_pow_right (Nat.le_succ k)) fun x hx => by
    have hmem : x • (1 : M) ∈ S k := Submodule.smul_mem_smul hx trivial
    rw [hk_bot, Submodule.mem_bot] at hmem
    change Ideal.Quotient.mk I (x * 1) = 0 at hmem
    rw [mul_one] at hmem; exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  refine le_trans (pow_le_pow_left' ?_ (k + 1)) hJ_le
  rw [Ideal.span_le]
  rintro _ (rfl | rfl) <;>
  · change _ ∈ IsLocalRing.maximalIdeal A
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]; simp

private lemma mP_le_jacobson :
    originIdeal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P) ≤ Ideal.jacobson ⊥ := by
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal originIdeal O_P]
  exact IsLocalRing.maximalIdeal_le_jacobson _

private lemma ideal_map_quot_length_eq_zero_case (f g : MvPolynomial (Fin 2) ℂ)
    (k : ℕ) (hk : 0 < k) (y : PowerSeries ℂ) (hy : PowerSeries.constantCoeff y = 0)
    (hker : RingHom.ker (localNormMap k hk y hy).toRingHom =
      Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)})
    (hfin : FiniteDimensional ℂ ((PowerSeries ℂ) ⧸
      Submodule.restrictScalars ℂ (AlgHom.range (localNormMap k hk y hy)).toSubmodule))
    (hg0 : localNormMap k hk y hy (g : MvPowerSeries (Fin 2) ℂ) = 0) :
    Module.length O_P (O_P ⧸ Ideal.span {algebraMap (MvPolynomial (Fin 2) ℂ) O_P f,
      algebraMap (MvPolynomial (Fin 2) ℂ) O_P g}) = ⊤ := by
  by_contra hne
  let mP := originIdeal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P)
  let I_loc : Ideal O_P := Ideal.span {algebraMap (MvPolynomial (Fin 2) ℂ) O_P f,
    algebraMap (MvPolynomial (Fin 2) ℂ) O_P g}
  let M := O_P ⧸ I_loc
  have hfl : IsNoetherian O_P M ∧ IsArtinian O_P M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hne)
  have : IsNoetherian O_P M := hfl.1
  have : IsArtinian O_P M := hfl.2
  let S : ℕ → Submodule O_P M := fun j => mP ^ j • (⊤ : Submodule O_P M)
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun j => by
    dsimp [S]; rw [pow_succ', Submodule.mul_smul]; exact Submodule.smul_le_right
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (f := ⟨fun j => OrderDual.toDual (S j),
    fun _ _ h => hS_anti h⟩)
  have hN1 : S N ≤ mP • S N := by
    have heq : S (N + 1) = S N := (congrArg OrderDual.ofDual (hN (N + 1) (Nat.le_succ N))).symm
    conv_lhs => rw [← heq]
    dsimp [S]; rw [pow_succ', Submodule.mul_smul]
  have hSN_bot : S N = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mP (S N) (IsNoetherian.noetherian _) hN1 mP_le_jacobson
  have hmP_le : mP ^ (N + 1) ≤ I_loc := fun x hx => by
    have hmem : x • (1 : M) ∈ S N :=
      Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Nat.le_succ N) hx) trivial
    rw [hSN_bot, Submodule.mem_bot] at hmem
    change Ideal.Quotient.mk I_loc (x * 1) = 0 at hmem
    rw [mul_one] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  have hps_le : (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ),
      MvPowerSeries.X 1}) ^ (N + 1) ≤ Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)} := by
    have hg_mem : (g : MvPowerSeries (Fin 2) ℂ) ∈ Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)} := by
      rw [← hker, RingHom.mem_ker]; exact hg0
    have hmap_le : (mP ^ (N + 1)).map locToPS.toRingHom ≤
        Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)} := by
      rw [Ideal.map_le_iff_le_comap]
      refine le_trans hmP_le ?_
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · change locToPS (algebraMap _ O_P f) ∈ Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)}
        rw [locToPS_algebraMap]; exact Ideal.subset_span rfl
      · change locToPS (algebraMap _ O_P g) ∈ Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)}
        rw [locToPS_algebraMap]; exact hg_mem
    refine le_trans ?_ hmap_le
    rw [Ideal.map_pow]
    refine pow_le_pow_left' ?_ (N + 1)
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ∈ originIdeal := by simp
      have h0' := Ideal.mem_map_of_mem locToPS.toRingHom (Ideal.mem_map_of_mem (algebraMap _ O_P) h0)
      simpa [locToPS_algebraMap] using h0'
    · have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∈ originIdeal := by simp
      have h1' := Ideal.mem_map_of_mem locToPS.toRingHom (Ideal.mem_map_of_mem (algebraMap _ O_P) h1)
      simpa [locToPS_algebraMap] using h1'
  have hQ_fin : FiniteDimensional ℂ
      (MvPolynomial (Fin 2) ℂ ⧸ (Ideal.span {f, g} ⊔ originIdeal ^ (N + 1))) := by
    let Q := MvPolynomial (Fin 2) ℂ ⧸ (Ideal.span {f, g} ⊔ originIdeal ^ (N + 1))
    let q : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] Q := (Ideal.Quotient.mkₐ ℂ _).toLinearMap
    let S_idx : Finset (Fin 2 →₀ ℕ) :=
      (Finset.product (Finset.range (N + 1)) (Finset.range (N + 1))).image
        fun ab => Finsupp.single 0 ab.1 + Finsupp.single 1 ab.2
    let lin := Finsupp.linearCombination ℂ fun d : S_idx => q (MvPolynomial.monomial d.1 1)
    refine Module.Finite.of_surjective lin fun y => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    let p_tr : MvPolynomial (Fin 2) ℂ := (p : MvPowerSeries (Fin 2) ℂ).truncTotal (N + 1)
    have hdiff : p - p_tr ∈ Ideal.span {f, g} ⊔ originIdeal ^ (N + 1) := by
      refine Ideal.mem_sup_right (mem_originIdeal_pow_of_coeff_zero _ fun d hd => ?_)
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal_eq_ite, if_pos hd,
        MvPolynomial.coeff_coe, sub_self]
    have hqp : q p = q p_tr := by
      rw [← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
    have hmem_range : q p_tr ∈ LinearMap.range lin := by
      rw [p_tr.as_sum, map_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hd_lt : d.degree < N + 1 := by
        by_contra hge
        have hc : p_tr.coeff d = 0 := by
          dsimp [p_tr]; rw [MvPowerSeries.coeff_truncTotal_eq_ite, if_neg hge]
        exact (MvPolynomial.mem_support_iff.mp hd) hc
      have hd0 : d 0 < N + 1 := by rw [fin2_degree] at hd_lt; omega
      have hd1 : d 1 < N + 1 := by rw [fin2_degree] at hd_lt; omega
      have hd_in : d ∈ S_idx := Finset.mem_image.mpr ⟨(d 0, d 1),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd0, Finset.mem_range.mpr hd1⟩, by
        ext i; fin_cases i <;> simp⟩
      refine ⟨Finsupp.single ⟨d, hd_in⟩ (p_tr.coeff d), ?_⟩
      simp [lin, Finsupp.linearCombination_single, ← map_smul]
    rw [← hqp] at hmem_range; exact hmem_range
  have hker_eq : RingHom.ker (truncPSAlgHom f g (N + 1) (Nat.succ_pos N)).toRingHom =
      Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)} :=
    truncPSAlgHom_ker f g (N + 1) (Nat.succ_pos N) (le_trans hps_le (Ideal.span_mono (by simp)))
  have hid_eq : Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)} =
      Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)} := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ (rfl | rfl)
      · exact Ideal.subset_span rfl
      · change (g : MvPowerSeries (Fin 2) ℂ) ∈ Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)}
        rw [← hker, RingHom.mem_ker]; exact hg0
    · exact Ideal.span_mono (by simp)
  have heq_ps : (MvPowerSeries (Fin 2) ℂ ⧸
      Submodule.restrictScalars ℂ (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)})) ≃ₗ[ℂ]
      (MvPolynomial (Fin 2) ℂ ⧸ (Ideal.span {f, g} ⊔ originIdeal ^ (N + 1))) := by
    rw [← hid_eq]
    have hker_lin : LinearMap.ker (truncPSAlgHom f g (N + 1) (Nat.succ_pos N)).toLinearMap =
        Submodule.restrictScalars ℂ
          (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)}) := by
      ext x; exact hker_eq ▸ Iff.rfl
    exact (Submodule.quotEquivOfEq _ _ hker_lin.symm).trans
      ((truncPSAlgHom f g (N + 1) (Nat.succ_pos N)).toLinearMap.quotKerEquivOfSurjective
        (truncPSAlgHom_surjective f g (N + 1) (Nat.succ_pos N)))
  let φ := localNormMap k hk y hy
  let R : Submodule ℂ (PowerSeries ℂ) := Submodule.restrictScalars ℂ (AlgHom.range φ).toSubmodule
  let R0 : Submodule ℂ (PowerSeries ℂ) := LinearMap.range φ.toLinearMap
  have hR_iso : (MvPolynomial (Fin 2) ℂ ⧸ (Ideal.span {f, g} ⊔ originIdeal ^ (N + 1))) ≃ₗ[ℂ] R0 := by
    have hker_lin : LinearMap.ker φ.toLinearMap =
        Submodule.restrictScalars ℂ (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)}) := by
      ext x; exact hker ▸ Iff.rfl
    exact heq_ps.symm.trans ((Submodule.quotEquivOfEq _ _ hker_lin.symm).trans φ.toLinearMap.quotKerEquivRange)
  have hlen_ps_fin : Module.length ℂ (PowerSeries ℂ) ≠ ⊤ := by
    let f_emb := R0.subtype.comp hR_iso.toLinearMap
    have hexact : Function.Exact f_emb R.mkQ := fun x => by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change x ∈ R ↔ ∃ y, (hR_iso y).1 = x
      exact ⟨fun hx => ⟨hR_iso.symm ⟨x, hx⟩, by simp⟩, fun ⟨y, hy⟩ => hy ▸ (hR_iso y).2⟩
    have h1 := Module.length_eq_add_of_exact f_emb R.mkQ
      ((Submodule.subtype_injective R0).comp hR_iso.injective) (Submodule.mkQ_surjective R) hexact
    rw [h1, Module.length_eq_finrank ℂ _, Module.length_eq_finrank ℂ (PowerSeries ℂ ⧸ R)]
    exact WithTop.add_ne_top.mpr ⟨ENat.natCast_ne_top _, ENat.natCast_ne_top _⟩
  have hnoeth : IsNoetherian ℂ (PowerSeries ℂ) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlen_ps_fin)).1
  exact not_finiteDimensional_powerSeries (Module.Finite.of_fg_top (hnoeth.noetherian ⊤))

private lemma ideal_map_quot_length_ne_zero_case (f g : MvPolynomial (Fin 2) ℂ)
    (k : ℕ) (hk : 0 < k) (y : PowerSeries ℂ) (hy : PowerSeries.constantCoeff y = 0)
    (hker : RingHom.ker (localNormMap k hk y hy).toRingHom =
      Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)})
    (hfin : FiniteDimensional ℂ ((PowerSeries ℂ) ⧸
      Submodule.restrictScalars ℂ (AlgHom.range (localNormMap k hk y hy)).toSubmodule))
    (hg0 : localNormMap k hk y hy (g : MvPowerSeries (Fin 2) ℂ) ≠ 0) :
    Module.length O_P (O_P ⧸ Ideal.span {algebraMap (MvPolynomial (Fin 2) ℂ) O_P f,
      algebraMap (MvPolynomial (Fin 2) ℂ) O_P g}) =
      (localNormMap k hk y hy (g : MvPowerSeries (Fin 2) ℂ)).order := by
  classical
  let φ := localNormMap k hk y hy
  let g' : PowerSeries ℂ := φ (g : MvPowerSeries (Fin 2) ℂ)
  let R : Submodule ℂ (PowerSeries ℂ) := Submodule.restrictScalars ℂ (AlgHom.range φ).toSubmodule
  let gR : Submodule ℂ (PowerSeries ℂ) := R.map (LinearMap.mulLeft ℂ g')
  let gP : Submodule ℂ (PowerSeries ℂ) := Submodule.restrictScalars ℂ (Ideal.span {g'})
  have hgR_le_R : gR ≤ R := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨p, rfl⟩ := hr
    exact ⟨(g : MvPowerSeries (Fin 2) ℂ) * p, map_mul φ _ _⟩
  have hgR_le_gP : gR ≤ gP := by
    rintro _ ⟨r, _, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩
  let K₁ : Submodule ℂ (PowerSeries ℂ ⧸ gR) := R.map gR.mkQ
  have hlen1 : Module.length ℂ (PowerSeries ℂ ⧸ gR) =
      Module.length ℂ K₁ + Module.length ℂ (PowerSeries ℂ ⧸ R) := by
    have h := Module.length_eq_add_of_exact K₁.subtype K₁.mkQ
      (Submodule.subtype_injective K₁) (Submodule.mkQ_surjective K₁) (exact_subtype_mkQ K₁)
    rw [h, (Submodule.quotientQuotientEquivQuotient gR R hgR_le_R).length_eq]
  let K₂ : Submodule ℂ (PowerSeries ℂ ⧸ gR) := gP.map gR.mkQ
  have hlen2 : Module.length ℂ (PowerSeries ℂ ⧸ gR) =
      Module.length ℂ K₂ + Module.length ℂ (PowerSeries ℂ ⧸ gP) := by
    have h := Module.length_eq_add_of_exact K₂.subtype K₂.mkQ
      (Submodule.subtype_injective K₂) (Submodule.mkQ_surjective K₂) (exact_subtype_mkQ K₂)
    rw [h, (Submodule.quotientQuotientEquivQuotient gR gP hgR_le_gP).length_eq]
  let ψ : MvPowerSeries (Fin 2) ℂ →ₗ[ℂ] (PowerSeries ℂ ⧸ gR) := gR.mkQ.comp φ.toLinearMap
  have hψ_ker : LinearMap.ker ψ =
      Submodule.restrictScalars ℂ
        (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)}) := by
    ext p
    change gR.mkQ (φ p) = 0 ↔
      p ∈ Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)}
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_pair]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, hq⟩
      have hsub : p - q * (g : MvPowerSeries (Fin 2) ℂ) ∈ RingHom.ker φ.toRingHom := by
        rw [RingHom.mem_ker]
        change φ (p - q * g) = 0
        rw [map_sub, map_mul, mul_comm (φ q) g']
        exact sub_eq_zero.mpr hq.symm
      rw [hker, Ideal.mem_span_singleton] at hsub
      obtain ⟨r, hr⟩ := hsub
      refine ⟨r, q, ?_⟩
      calc r * (f : MvPowerSeries (Fin 2) ℂ) + q * (g : MvPowerSeries (Fin 2) ℂ)
          = (f : MvPowerSeries (Fin 2) ℂ) * r + q * g := by ring
        _ = (p - q * g) + q * g := by rw [← hr]
        _ = p := sub_add_cancel _ _
    · rintro ⟨a, b, rfl⟩
      refine ⟨φ b, ⟨b, rfl⟩, ?_⟩
      have hf0 : φ (f : MvPowerSeries (Fin 2) ℂ) = 0 := by
        change (f : MvPowerSeries (Fin 2) ℂ) ∈ RingHom.ker φ.toRingHom
        rw [hker]; exact Ideal.subset_span rfl
      change g' * φ b = φ (a * f + b * g)
      rw [map_add, map_mul, map_mul, hf0, mul_zero, zero_add, mul_comm]
  have hψ_range : LinearMap.range ψ = K₁ := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map, K₁, R, ψ]
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨φ p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  have eK₁ : (MvPowerSeries (Fin 2) ℂ ⧸
      Submodule.restrictScalars ℂ
        (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)})) ≃ₗ[ℂ] K₁ :=
    ((Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans ψ.quotKerEquivRange).trans
      (LinearEquiv.ofEq _ _ hψ_range)
  let θ : PowerSeries ℂ →ₗ[ℂ] (PowerSeries ℂ ⧸ gR) := gR.mkQ.comp (LinearMap.mulLeft ℂ g')
  have hθ_ker : LinearMap.ker θ = R := by
    ext p
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, θ]
    constructor
    · rintro ⟨r, hr, heq⟩
      have : r = p := mul_left_cancel₀ hg0 heq
      rwa [← this]
    · intro hp; exact ⟨p, hp, rfl⟩
  have hθ_range : LinearMap.range θ = K₂ := by
    ext y
    change (∃ p : PowerSeries ℂ, gR.mkQ (g' * p) = y) ↔ ∃ x ∈ Ideal.span {g'}, gR.mkQ x = y
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨g' * p, Ideal.mem_span_singleton.mpr ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact ⟨p, rfl⟩
  have eK₂ : (PowerSeries ℂ ⧸ R) ≃ₗ[ℂ] K₂ :=
    ((Submodule.quotEquivOfEq _ _ hθ_ker.symm).trans θ.quotKerEquivRange).trans
      (LinearEquiv.ofEq _ _ hθ_range)
  have hlenR_ne_top : Module.length ℂ (PowerSeries ℂ ⧸ R) ≠ ⊤ := by
    rw [Module.length_eq_finrank]; exact ENat.natCast_ne_top _
  have hlen_ps : Module.length ℂ (MvPowerSeries (Fin 2) ℂ ⧸
      Submodule.restrictScalars ℂ
        (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)})) = g'.order := by
    have heq : Module.length ℂ K₁ + Module.length ℂ (PowerSeries ℂ ⧸ R) =
        Module.length ℂ (PowerSeries ℂ ⧸ gP) + Module.length ℂ (PowerSeries ℂ ⧸ R) := by
      rw [← hlen1, hlen2, ← eK₂.length_eq, add_comm]
    rw [eK₁.length_eq, WithTop.add_right_cancel hlenR_ne_top heq,
      length_powerSeries_quot_of_ne_zero g' hg0]
  have hfin_ps : FiniteDimensional ℂ (MvPowerSeries (Fin 2) ℂ ⧸
      Submodule.restrictScalars ℂ
        (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)})) := by
    have hne : Module.length ℂ (MvPowerSeries (Fin 2) ℂ ⧸
        Submodule.restrictScalars ℂ
          (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)})) ≠ ⊤ := by
      rw [hlen_ps]
      exact (PowerSeries.order_finite_iff_ne_zero.mpr hg0).ne
    have hnoeth : IsNoetherian ℂ (MvPowerSeries (Fin 2) ℂ ⧸
        Submodule.restrictScalars ℂ
          (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)})) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hne)).1
    exact Module.Finite.of_fg_top (hnoeth.noetherian ⊤)
  obtain ⟨N, hN, hpow_ps⟩ := mem_maxIdeal_pow_of_finiteDimensional f g hfin_ps
  let mP := originIdeal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P)
  let I_loc : Ideal O_P := Ideal.span {algebraMap (MvPolynomial (Fin 2) ℂ) O_P f,
    algebraMap (MvPolynomial (Fin 2) ℂ) O_P g}
  have horig_le : originIdeal ^ N ≤ Ideal.span {f, g} ⊔ originIdeal ^ (N + 1) := by
    intro p hp
    have hp_ps : (p : MvPowerSeries (Fin 2) ℂ) ∈
        Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)} :=
      hpow_ps (map_originIdeal_pow_le_span_X N (Ideal.mem_map_of_mem _ hp))
    have h0 : truncPSAlgHom f g (N + 1) (Nat.succ_pos N) (p : MvPowerSeries (Fin 2) ℂ) = 0 :=
      RingHom.mem_ker.mp (span_fg_le_ker_truncPS f g (N + 1) (Nat.succ_pos N) hp_ps)
    rw [truncPSAlgHom_coe, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0
  have hmP_step : mP ^ N ≤ I_loc ⊔ mP ^ (N + 1) := by
    rw [← Ideal.map_pow]
    refine le_trans (Ideal.map_mono (f := algebraMap (MvPolynomial (Fin 2) ℂ) O_P) horig_le) ?_
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_span]
    refine sup_le_sup_right ?_ _
    rw [Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl <;> exact Ideal.subset_span (by simp)
  let S : Submodule O_P (O_P ⧸ I_loc) := mP ^ N • (⊤ : Submodule O_P (O_P ⧸ I_loc))
  have hS_fg : S.FG := by
    have hmP_fg : mP.FG := by
      have hmP_eq : mP = Ideal.span {algebraMap (MvPolynomial (Fin 2) ℂ) O_P (MvPolynomial.X 0),
          algebraMap (MvPolynomial (Fin 2) ℂ) O_P (MvPolynomial.X 1)} := by
        calc mP = Ideal.map (algebraMap (MvPolynomial (Fin 2) ℂ) O_P)
              (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}) :=
            congrArg (Ideal.map _) originIdeal_eq_span
          _ = _ := by rw [Ideal.map_span, Set.image_pair]
      rw [hmP_eq]
      exact ⟨{algebraMap (MvPolynomial (Fin 2) ℂ) O_P (MvPolynomial.X 0),
        algebraMap (MvPolynomial (Fin 2) ℂ) O_P (MvPolynomial.X 1)}, by simp⟩
    have htop_fg : (⊤ : Submodule O_P (O_P ⧸ I_loc)).FG := by
      refine ⟨{1}, eq_top_iff.mpr fun x _ => ?_⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [show Ideal.Quotient.mk I_loc r = r • (1 : O_P ⧸ I_loc) by
        change Ideal.Quotient.mk I_loc r = Ideal.Quotient.mk I_loc (r * 1); rw [mul_one]]
      exact Submodule.smul_mem _ r (Submodule.subset_span (by simp))
    exact Submodule.FG.smul (Submodule.FG.pow hmP_fg N) htop_fg
  have hS_le : S ≤ mP • S := by
    intro w hw
    refine Submodule.smul_induction_on hw (fun r hr z _ => ?_)
      (fun _ _ ha hb => Submodule.add_mem _ ha hb)
    rcases Submodule.mem_sup.mp (hmP_step hr) with ⟨u, hu, v, hv, rfl⟩
    rw [add_smul]
    have huz : u • z = 0 := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk I_loc (u * a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right a I_loc hu)
    rw [huz, zero_add]
    have hvz : v • z ∈ mP ^ (N + 1) • (⊤ : Submodule O_P (O_P ⧸ I_loc)) :=
      Submodule.smul_mem_smul hv trivial
    rwa [pow_succ', Submodule.mul_smul] at hvz
  have hS_bot : S = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mP S hS_fg hS_le mP_le_jacobson
  have hpow_loc : mP ^ N ≤ I_loc := fun x hx => by
    have hmem : x • (1 : O_P ⧸ I_loc) ∈ S := Submodule.smul_mem_smul hx trivial
    rw [hS_bot, Submodule.mem_bot] at hmem
    change Ideal.Quotient.mk I_loc (x * 1) = 0 at hmem
    rw [mul_one] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  rw [length_OP_eq_length_C N (O_P ⧸ I_loc) hS_bot]
  have e_loc : (O_P ⧸ I_loc) ≃ₐ[ℂ]
      (MvPolynomial (Fin 2) ℂ ⧸ (Ideal.span {f, g} ⊔ originIdeal ^ N)) :=
    (Ideal.quotientEquivAlgOfEq ℂ (truncLocAlgHom_ker f g N hN hpow_loc).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (truncLocAlgHom_surjective f g N hN))
  have e_ps : (MvPowerSeries (Fin 2) ℂ ⧸
      Submodule.restrictScalars ℂ
        (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)})) ≃ₗ[ℂ]
      (MvPolynomial (Fin 2) ℂ ⧸ (Ideal.span {f, g} ⊔ originIdeal ^ N)) := by
    have hker_lin : LinearMap.ker (truncPSAlgHom f g N hN).toLinearMap =
        Submodule.restrictScalars ℂ
          (Ideal.span {(f : MvPowerSeries (Fin 2) ℂ), (g : MvPowerSeries (Fin 2) ℂ)}) := by
      ext x; exact (truncPSAlgHom_ker f g N hN hpow_ps) ▸ Iff.rfl
    exact (Submodule.quotEquivOfEq _ _ hker_lin.symm).trans
      ((truncPSAlgHom f g N hN).toLinearMap.quotKerEquivOfSurjective
        (truncPSAlgHom_surjective f g N hN))
  rw [(e_loc.toLinearEquiv.trans e_ps.symm).length_eq, hlen_ps]

end OMA.P_mo_361856

theorem OMA.solution : type_of% @OMA.S_mo_361856.main := by
  intro f g k hk y hy hker hfin
  by_cases hg0 : localNormMap k hk y hy (g : MvPowerSeries (Fin 2) ℂ) = 0
  · rw [hg0, PowerSeries.order_zero]
    exact OMA.P_mo_361856.ideal_map_quot_length_eq_zero_case f g k hk y hy hker hfin hg0
  · exact OMA.P_mo_361856.ideal_map_quot_length_ne_zero_case f g k hk y hy hker hfin hg0
