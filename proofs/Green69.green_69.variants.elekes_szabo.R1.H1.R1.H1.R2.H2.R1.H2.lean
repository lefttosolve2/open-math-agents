import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2_H2_R1

-- Step Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R2.H2.R1
-- Credit: @marsrat
-- H2 := ∀ (d : ℕ) (B : Finset (ℝ × ℝ)) (G : MvPolynomial (Fin 2) ℝ),     Irreducible G → ¬ Irreducible (MvPolynomial.map Complex.ofRealHom G) →     G.totalDegree ≤ d → (∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] G = 0) →     #B ≤ d ^ 2

open scoped nonZeroDivisors Finset

private noncomputable def polyRe (W : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ W.support, MvPolynomial.monomial m (W.coeff m).re

private noncomputable def polyIm (W : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ W.support, MvPolynomial.monomial m (W.coeff m).im

private lemma coeff_polyRe (W : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    (polyRe W).coeff m = (W.coeff m).re := by
  classical
  simp only [polyRe, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ W.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    · intro b hb; rw [if_neg (fun h => hm (by rw [← h]; exact hb))]

private lemma coeff_polyIm (W : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    (polyIm W).coeff m = (W.coeff m).im := by
  classical
  simp only [polyIm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ W.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    · intro b hb; rw [if_neg (fun h => hm (by rw [← h]; exact hb))]

private lemma polyRe_add_I_polyIm (W : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.map Complex.ofRealHom (polyRe W) +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (polyIm W) = W := by
  ext m
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul,
    Complex.ofRealHom_eq_coe, coeff_polyRe, coeff_polyIm, mul_comm Complex.I]
  exact Complex.re_add_im (W.coeff m)

private lemma polyRe_totalDegree_le (W : MvPolynomial (Fin 2) ℂ) :
    (polyRe W).totalDegree ≤ W.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => MvPolynomial.le_totalDegree ?_
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  rw [coeff_polyRe] at hm
  intro h0
  simp [h0] at hm

private lemma polyIm_totalDegree_le (W : MvPolynomial (Fin 2) ℂ) :
    (polyIm W).totalDegree ≤ W.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => MvPolynomial.le_totalDegree ?_
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  rw [coeff_polyIm] at hm
  intro h0
  simp [h0] at hm

private lemma polyRe_map_mul (A : MvPolynomial (Fin 2) ℝ) (B : MvPolynomial (Fin 2) ℂ) :
    polyRe (MvPolynomial.map Complex.ofRealHom A * B) = A * polyRe B := by
  classical
  ext m
  simp only [coeff_polyRe, MvPolynomial.coeff_mul, MvPolynomial.coeff_map]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp only [Complex.ofRealHom_eq_coe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma polyIm_map_mul (A : MvPolynomial (Fin 2) ℝ) (B : MvPolynomial (Fin 2) ℂ) :
    polyIm (MvPolynomial.map Complex.ofRealHom A * B) = A * polyIm B := by
  classical
  ext m
  simp only [coeff_polyIm, MvPolynomial.coeff_mul, MvPolynomial.coeff_map]
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp only [Complex.ofRealHom_eq_coe, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]

private lemma polyRe_map (A : MvPolynomial (Fin 2) ℝ) :
    polyRe (MvPolynomial.map Complex.ofRealHom A) = A := by
  ext m
  simp [coeff_polyRe, MvPolynomial.coeff_map]

private lemma polyIm_map (A : MvPolynomial (Fin 2) ℝ) :
    polyIm (MvPolynomial.map Complex.ofRealHom A) = 0 := by
  ext m
  simp [coeff_polyIm, MvPolynomial.coeff_map]

private lemma totalDegree_map_ofReal (P : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.map Complex.ofRealHom P).totalDegree = P.totalDegree := by
  unfold MvPolynomial.totalDegree
  congr 1
  ext m
  simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]

private lemma eval_map_ofReal (x y : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval ![(x : ℂ), (y : ℂ)] (MvPolynomial.map Complex.ofRealHom P) =
      (MvPolynomial.eval ![x, y] P : ℂ) := by
  have hfn : (fun i => Complex.ofRealHom (![x, y] i)) = ![(x : ℂ), (y : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.eval_map, ← Complex.ofRealHom_eq_coe]
  change MvPolynomial.eval₂ Complex.ofRealHom ![(x : ℂ), (y : ℂ)] P =
    Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id ℝ) ![x, y] P)
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id, hfn]

private lemma eval_polyRe_polyIm {W : MvPolynomial (Fin 2) ℂ} {x y : ℝ}
    (hW : MvPolynomial.eval ![(x : ℂ), (y : ℂ)] W = 0) :
    MvPolynomial.eval ![x, y] (polyRe W) = 0 ∧ MvPolynomial.eval ![x, y] (polyIm W) = 0 := by
  have hsplit : (MvPolynomial.eval ![x, y] (polyRe W) : ℂ) +
      Complex.I * (MvPolynomial.eval ![x, y] (polyIm W) : ℂ) = 0 := by
    have heq := congrArg (MvPolynomial.eval ![(x : ℂ), (y : ℂ)]) (polyRe_add_I_polyIm W)
    simp only [map_add, map_mul, MvPolynomial.eval_C, eval_map_ofReal] at heq
    rw [hW] at heq
    exact heq
  have hre := congrArg Complex.re hsplit
  have him := congrArg Complex.im hsplit
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, Complex.ofReal_im, Complex.zero_re, add_zero] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    one_mul, zero_mul, zero_add, Complex.ofReal_re, Complex.zero_im] at him
  exact ⟨hre, him⟩

private lemma mvpoly_not_isUnit_iff {K : Type*} [Field K] {W : MvPolynomial (Fin 2) K}
    (hW : W ≠ 0) : ¬ IsUnit W ↔ 1 ≤ W.totalDegree := by
  constructor
  · intro hnu
    by_contra hlt
    have hz : W.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz
    have hc : W.coeff 0 ≠ 0 := by
      intro h0
      apply hW
      rw [hz, h0, map_zero]
    apply hnu
    rw [hz]
    exact IsUnit.map MvPolynomial.C (Ne.isUnit hc)
  · intro hpos hu
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu.dvd one_ne_zero
    rw [MvPolynomial.totalDegree_one] at hle
    omega

private lemma complex_factor_split {G : MvPolynomial (Fin 2) ℝ}
    {W Z : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (hfac : MvPolynomial.map Complex.ofRealHom G = W * Z)
    (hW : ¬ IsUnit W) (hZ : ¬ IsUnit Z) :
    polyRe W ≠ 0 ∧ polyIm W ≠ 0 ∧ ∀ D, D ∣ polyRe W → D ∣ polyIm W → IsUnit D := by
  have hGc0 : MvPolynomial.map Complex.ofRealHom G ≠ 0 := by
    intro h0
    exact hG.ne_zero (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective (by simpa using h0))
  have hW0 : W ≠ 0 := fun h => hGc0 (by simp [hfac, h])
  have hZ0 : Z ≠ 0 := fun h => hGc0 (by simp [hfac, h])
  have hWpos : 1 ≤ W.totalDegree := (mvpoly_not_isUnit_iff hW0).mp hW
  have hZpos : 1 ≤ Z.totalDegree := (mvpoly_not_isUnit_iff hZ0).mp hZ
  have hGdeg : (MvPolynomial.map Complex.ofRealHom G).totalDegree = G.totalDegree :=
    totalDegree_map_ofReal G
  have hWlt : W.totalDegree < G.totalDegree := by
    rw [← hGdeg, hfac, MvPolynomial.totalDegree_mul_of_isDomain hW0 hZ0]
    omega
  have hnodvd : ∀ D, D ∣ polyRe W → D ∣ polyIm W → IsUnit D := by
    intro D hDr hDi
    have hDW : MvPolynomial.map Complex.ofRealHom D ∣ W := by
      rw [← polyRe_add_I_polyIm W]
      exact dvd_add (map_dvd _ hDr) (dvd_mul_of_dvd_right (map_dvd _ hDi) _)
    obtain ⟨E, hE⟩ := dvd_trans hDW ⟨Z, hfac⟩
    have hGprod : G = D * polyRe E := by
      have := congrArg polyRe hE
      rw [polyRe_map, polyRe_map_mul] at this
      exact this
    have hD0 : D ≠ 0 := fun h => hG.ne_zero (by simp [hGprod, h])
    have hG0im : D * polyIm E = 0 := by
      have := congrArg polyIm hE
      rw [polyIm_map, polyIm_map_mul] at this
      exact this.symm
    have hEim0 : polyIm E = 0 := (mul_eq_zero.mp hG0im).resolve_left hD0
    rcases hG.isUnit_or_isUnit hGprod with hDu | hEu
    · exact hDu
    · exfalso
      have hDle : D.totalDegree ≤ W.totalDegree := by
        calc D.totalDegree
            = (MvPolynomial.map Complex.ofRealHom D).totalDegree :=
                (totalDegree_map_ofReal D).symm
          _ ≤ W.totalDegree := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hDW hW0
      have hDeqG : D.totalDegree = G.totalDegree := by
        have hE0 : polyRe E ≠ 0 := hEu.ne_zero
        rw [hGprod, MvPolynomial.totalDegree_mul_of_isDomain hD0 hE0]
        have hEdeg : (polyRe E).totalDegree = 0 := by
          have := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hEu.dvd one_ne_zero
          rw [MvPolynomial.totalDegree_one] at this
          omega
        omega
      omega
  refine ⟨?_, ?_, hnodvd⟩
  · intro h0
    have hIm_unit := hnodvd (polyIm W) (by rw [h0]; exact dvd_zero _) dvd_rfl
    have hWunit : IsUnit W := by
      rw [← polyRe_add_I_polyIm W, h0, map_zero, zero_add]
      exact IsUnit.mul (IsUnit.map MvPolynomial.C (by simp : IsUnit Complex.I))
        (IsUnit.map (MvPolynomial.map Complex.ofRealHom) hIm_unit)
    exact hW hWunit
  · intro h0
    have hRe_unit := hnodvd (polyRe W) dvd_rfl (by rw [h0]; exact dvd_zero _)
    have hWunit : IsUnit W := by
      rw [← polyRe_add_I_polyIm W, h0, map_zero, mul_zero, add_zero]
      exact IsUnit.map (MvPolynomial.map Complex.ofRealHom) hRe_unit
    exact hW hWunit

private noncomputable def fin1ToPoly : MvPolynomial (Fin 1) ℝ ≃ₐ[ℝ] Polynomial ℝ :=
  (MvPolynomial.finSuccEquiv ℝ 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)))

private noncomputable def toPoly : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).trans
    ((MvPolynomial.finSuccEquiv ℝ 1).trans (Polynomial.mapAlgEquiv fin1ToPoly))

private lemma fin1ToPoly_X : fin1ToPoly (MvPolynomial.X 0) = Polynomial.X := by
  simp [fin1ToPoly, MvPolynomial.finSuccEquiv_X_zero]

private lemma toPoly_C (r : ℝ) : toPoly (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
    IsScalarTower.algebraMap_apply ℝ (Polynomial ℝ) (Polynomial (Polynomial ℝ)),
    Polynomial.algebraMap_eq, Polynomial.algebraMap_eq]

private lemma toPoly_X_zero : toPoly (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  change Polynomial.map (fin1ToPoly : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ)
      (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0))) =
    Polynomial.C Polynomial.X
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change Polynomial.map (fin1ToPoly : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ)
      (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (Fin.succ 0))) =
    Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  exact congrArg Polynomial.C fin1ToPoly_X

private lemma toPoly_X_one : toPoly (MvPolynomial.X 1) = Polynomial.X := by
  simp [toPoly, MvPolynomial.renameEquiv_apply, MvPolynomial.finSuccEquiv_X_zero]

private lemma toPoly_monomial (m : Fin 2 →₀ ℕ) (r : ℝ) :
    toPoly (MvPolynomial.monomial m r) =
      Polynomial.monomial (m 1) (Polynomial.monomial (m 0) r) := by
  have hm : MvPolynomial.monomial m r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_pow, Fin.prod_univ_two, mul_assoc]
  rw [hm, map_mul, map_mul, map_pow, map_pow, toPoly_C, toPoly_X_zero, toPoly_X_one]
  rw [← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma toPoly_coeff_coeff_le_totalDegree (P : MvPolynomial (Fin 2) ℝ) (a b : ℕ)
    (h : ((toPoly P).coeff b).coeff a ≠ 0) : a + b ≤ P.totalDegree := by
  have hsum : toPoly P = ∑ m ∈ P.support, Polynomial.monomial (m 1) (Polynomial.monomial (m 0) (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => toPoly_monomial m (P.coeff m)
  rw [hsum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at h
  have hex : ∃ m ∈ P.support,
      ((Polynomial.monomial (m 1) (Polynomial.monomial (m 0) (P.coeff m))).coeff b).coeff a ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact h (Finset.sum_eq_zero fun m hm => hnone m hm)
  obtain ⟨m, hm, hmne⟩ := hex
  simp only [Polynomial.coeff_monomial] at hmne
  split_ifs at hmne with hb
  · simp only [Polynomial.coeff_monomial] at hmne
    split_ifs at hmne with ha
    · rw [← ha, ← hb]
      have hle := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
      exact hle
    · exact absurd rfl hmne
  · simp at hmne

private lemma toPoly_coeff_deg_add_le (P : MvPolynomial (Fin 2) ℝ) (b : ℕ)
    (hb : (toPoly P).coeff b ≠ 0) : ((toPoly P).coeff b).natDegree + b ≤ P.totalDegree := by
  have hlc : ((toPoly P).coeff b).coeff ((toPoly P).coeff b).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hb
  exact toPoly_coeff_coeff_le_totalDegree P _ b hlc

private lemma toPoly_natDegree_le (P : MvPolynomial (Fin 2) ℝ) :
    (toPoly P).natDegree ≤ P.totalDegree := by
  by_cases h0 : toPoly P = 0
  · simp [h0]
  have hb := toPoly_coeff_deg_add_le P (toPoly P).natDegree (Polynomial.leadingCoeff_ne_zero.mpr h0)
  omega

private lemma eval_toPoly (x y : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom x) (toPoly P)) = MvPolynomial.eval ![x, y] P := by
  let ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ :=
    { toRingHom := ((Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))).comp
        toPoly.toRingHom
      commutes' := fun r => by simp [toPoly_C] }
  change ψ P = MvPolynomial.aeval ![x, y] P
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [ψ, toPoly_X_zero]
  · simp [ψ, toPoly_X_one]

private noncomputable def shearHom (c : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1]

private noncomputable def shearEquiv (c : ℝ) : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  AlgEquiv.ofAlgHom (shearHom c) (shearHom (-c))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [shearHom, map_mul]
      · simp [shearHom])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [shearHom, map_mul]
      · simp [shearHom])

private lemma shearHom_totalDegree_le (c : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    (shearHom c P).totalDegree ≤ P.totalDegree := by
  have hX0 : (MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [show (MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.X 0 + MvPolynomial.C (-c) * MvPolynomial.X 1 by simp [sub_eq_add_neg]]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le
    · calc (MvPolynomial.C (-c) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree
          ≤ (MvPolynomial.C (-c) : MvPolynomial (Fin 2) ℝ).totalDegree +
              (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 := by simp
  have hsum : ∀ s : Finset (Fin 2 →₀ ℕ), s ⊆ P.support →
      (∑ m ∈ s, shearHom c (MvPolynomial.monomial m (P.coeff m))).totalDegree ≤ P.totalDegree := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)))
      have has : a ∈ P.support := hs (Finset.mem_insert_self _ _)
      have ha_mon : MvPolynomial.monomial a (P.coeff a) =
          MvPolynomial.C (P.coeff a) * MvPolynomial.X 0 ^ (a 0) * MvPolynomial.X 1 ^ (a 1) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_pow, Fin.prod_univ_two, mul_assoc]
      rw [ha_mon, map_mul, map_mul, map_pow, map_pow]
      have hdeg := MvPolynomial.le_totalDegree has
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
      calc ((shearHom c) (MvPolynomial.C (P.coeff a)) * (shearHom c) (MvPolynomial.X 0) ^ a 0 *
              (shearHom c) (MvPolynomial.X 1) ^ a 1).totalDegree
          ≤ ((shearHom c) (MvPolynomial.C (P.coeff a)) * (shearHom c) (MvPolynomial.X 0) ^ a 0).totalDegree +
              ((shearHom c) (MvPolynomial.X 1) ^ a 1).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ ((shearHom c) (MvPolynomial.C (P.coeff a))).totalDegree +
              ((shearHom c) (MvPolynomial.X 0) ^ a 0).totalDegree +
              a 1 * ((shearHom c) (MvPolynomial.X 1)).totalDegree := by
                gcongr
                · exact MvPolynomial.totalDegree_mul _ _
                · exact MvPolynomial.totalDegree_pow _ _
        _ ≤ 0 + a 0 * 1 + a 1 * 1 := by
                simp only [shearHom, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                  MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
                gcongr
                exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hX0)
        _ ≤ P.totalDegree := by omega
  conv_lhs => rw [P.as_sum, map_sum]
  exact hsum P.support Finset.Subset.rfl

private lemma eval_shearHom (c x y : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval ![x + c * y, y] (shearHom c P) = MvPolynomial.eval ![x, y] P := by
  let ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ :=
    (MvPolynomial.aeval ![x + c * y, y]).comp (shearHom c)
  change ψ P = MvPolynomial.aeval ![x, y] P
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [ψ, shearHom]
  · simp [ψ, shearHom]

private lemma natDegree_sum_le_of_forall {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (F : ι → Polynomial R) (M : ℕ) (h : ∀ i ∈ s, (F i).natDegree ≤ M) :
    (∑ i ∈ s, F i).natDegree ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self _ _)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private lemma resultant_natDegree_le (f g : Polynomial (Polynomial ℝ)) (D : ℕ)
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ D)
    (hg : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ D)
    (hfm : f.natDegree ≤ D) (hgn : g.natDegree ≤ D) :
    (f.resultant g).natDegree ≤ D ^ 2 := by
  let m := f.natDegree
  let n := g.natDegree
  change (f.sylvester g m n).det.natDegree ≤ D ^ 2
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall Finset.univ _ (D ^ 2) fun σ _ => ?_
  let Pσ : Polynomial ℝ := ∏ j : Fin (m + n), f.sylvester g m n (σ j) j
  have hsmul : (σ.sign • Pσ).natDegree ≤ Pσ.natDegree := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  refine hsmul.trans ?_
  by_cases hzero : ∃ j : Fin (m + n), f.sylvester g m n (σ j) j = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hP0 : Pσ = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
    simp [hP0]
  push Not at hzero
  have hprod : (Pσ.natDegree : ℤ) ≤
      ∑ j : Fin (m + n), ((f.sylvester g m n (σ j) j).natDegree : ℤ) := by
    exact_mod_cast Polynomial.natDegree_prod_le Finset.univ (fun j => f.sylvester g m n (σ j) j)
  have hterm : ∀ j : Fin (m + n),
      ((f.sylvester g m n (σ j) j).natDegree : ℤ) ≤
        (D : ℤ) - (σ j : ℤ) + (j : ℤ) - (if m ≤ (j : ℕ) then (m : ℤ) else 0) := by
    intro j
    have hne := hzero j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc,
        Fin.val_castAdd] at hne ⊢
      rw [if_neg (Nat.not_le_of_lt j₁.isLt)]
      by_cases hmem : (j₁ : ℕ) ≤ (σ (Fin.castAdd n j₁) : ℕ) ∧
          (σ (Fin.castAdd n j₁) : ℕ) ≤ (j₁ : ℕ) + n
      · rw [if_pos hmem] at hne ⊢
        have hgd := hg ((σ (Fin.castAdd n j₁) : ℕ) - j₁) hne
        omega
      · rw [if_neg hmem] at hne
        exact absurd rfl hne
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc,
        Fin.val_natAdd] at hne ⊢
      rw [if_pos (Nat.le_add_right m _)]
      by_cases hmem : (j₁ : ℕ) ≤ (σ (Fin.natAdd m j₁) : ℕ) ∧
          (σ (Fin.natAdd m j₁) : ℕ) ≤ (j₁ : ℕ) + m
      · rw [if_pos hmem] at hne ⊢
        have hfd := hf ((σ (Fin.natAdd m j₁) : ℕ) - j₁) hne
        omega
      · rw [if_neg hmem] at hne
        exact absurd rfl hne
  have hsumσ : (∑ j : Fin (m + n), ((σ j : ℕ) : ℤ)) = ∑ j : Fin (m + n), ((j : ℕ) : ℤ) :=
    Equiv.sum_comp σ (fun j : Fin (m + n) => ((j : ℕ) : ℤ))
  have hsumif : (∑ j : Fin (m + n), (if m ≤ (j : ℕ) then (m : ℤ) else 0)) = (n : ℤ) * (m : ℤ) := by
    rw [Fin.sum_univ_add]
    have hl : (∑ j : Fin m, (if m ≤ ((Fin.castAdd n j : Fin (m + n)) : ℕ) then (m : ℤ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Nat.not_le_of_lt j.isLt]
    have hr : (∑ j : Fin n, (if m ≤ ((Fin.natAdd m j : Fin (m + n)) : ℕ) then (m : ℤ) else 0)) = (n : ℤ) * (m : ℤ) := by
      have hconst : ∀ j : Fin n,
          (if m ≤ ((Fin.natAdd m j : Fin (m + n)) : ℕ) then (m : ℤ) else 0) = (m : ℤ) := fun j => by
        simp
      rw [Finset.sum_congr rfl fun j _ => hconst j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hl, hr, zero_add]
  have hboundZ : (Pσ.natDegree : ℤ) ≤ (D : ℤ) ^ 2 := by
    calc (Pσ.natDegree : ℤ)
        ≤ ∑ j : Fin (m + n), ((f.sylvester g m n (σ j) j).natDegree : ℤ) := hprod
      _ ≤ ∑ j : Fin (m + n), ((D : ℤ) - (σ j : ℤ) + (j : ℤ) - (if m ≤ (j : ℕ) then (m : ℤ) else 0)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ((m : ℤ) + (n : ℤ)) * (D : ℤ) - (n : ℤ) * (m : ℤ) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, hsumσ, hsumif]
          ring
      _ ≤ (D : ℤ) ^ 2 := by
          have hnonneg : (0 : ℤ) ≤ ((D : ℤ) - m) * ((D : ℤ) - n) :=
            mul_nonneg (by omega) (by omega)
          linarith
  exact_mod_cast hboundZ

private lemma resultant_ne_zero_of_no_common (f g : Polynomial (Polynomial ℝ))
    (hf0 : f ≠ 0) (_hg0 : g ≠ 0)
    (hnodvd : ∀ d, d ∣ f → d ∣ g → IsUnit d)
    (_hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0) :
    f.resultant g ≠ 0 := by
  let R := Polynomial ℝ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  intro hres0
  have hresK : (f.map ι).resultant (g.map ι) = 0 := by
    have hm : (f.map ι).natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective hinj f
    have hn : (g.map ι).natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hinj g
    change Polynomial.resultant (f.map ι) (g.map ι) (f.map ι).natDegree (g.map ι).natDegree = 0
    rw [hm, hn, Polynomial.resultant_map_map, hres0, map_zero]
  have hnotcop : ¬ IsCoprime (f.map ι) (g.map ι) := by
    intro hcop
    exact Polynomial.resultant_ne_zero (f.map ι) (g.map ι) hcop hresK
  let hK := EuclideanDomain.gcd (f.map ι) (g.map ι)
  have hKf : hK ∣ f.map ι := EuclideanDomain.gcd_dvd_left _ _
  have hKg : hK ∣ g.map ι := EuclideanDomain.gcd_dvd_right _ _
  have hfK0 : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hf0
  have hK0 : hK ≠ 0 := fun h => hfK0 (by simpa [h] using hKf)
  have hKnu : ¬ IsUnit hK := by
    intro hu
    apply hnotcop
    obtain ⟨u, hu'⟩ := hu
    have heq := EuclideanDomain.gcd_eq_gcd_ab (f.map ι) (g.map ι)
    refine ⟨((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdA (f.map ι) (g.map ι),
      ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdB (f.map ι) (g.map ι), ?_⟩
    calc (((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdA (f.map ι) (g.map ι)) * (f.map ι) +
          (((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdB (f.map ι) (g.map ι)) * (g.map ι)
        = ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) *
            ((f.map ι) * EuclideanDomain.gcdA (f.map ι) (g.map ι) +
              (g.map ι) * EuclideanDomain.gcdB (f.map ι) (g.map ι)) := by ring
      _ = ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * (u : Polynomial K) := by rw [← heq, hu']
      _ = 1 := by simp [← Units.val_mul]
  let nH := IsLocalization.integerNormalization R⁰ hK
  let h0 := nH.primPart
  have h0prim : h0.IsPrimitive := Polynomial.isPrimitive_primPart nH
  have h0nu : ¬ IsUnit h0 := fun hu =>
    hKnu (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hK0 hu)
  obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec R⁰ hK
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hc
  have hnH0 : nH ≠ 0 := by
    intro h0'
    change nH.map ι = Polynomial.C (ι c) * hK at hc
    rw [h0', Polynomial.map_zero] at hc
    have hcK0 : ι c ≠ 0 := mt ((injective_iff_map_eq_zero ι).1 hinj c) (nonZeroDivisors.ne_zero hc0)
    have hsm : Polynomial.C (ι c) * hK = 0 := hc.symm
    rcases mul_eq_zero.mp hsm with hC | hK0'
    · exact hcK0 (by simpa using hC)
    · exact hK0 hK0'
  have hcont0 : nH.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hnH0
  have hcK0 : ι c ≠ 0 := mt ((injective_iff_map_eq_zero ι).1 hinj c) (nonZeroDivisors.ne_zero hc0)
  have h0_dvd_map : h0.map ι ∣ hK := by
    have hnHeq := nH.eq_C_content_mul_primPart
    have hmap : Polynomial.C (ι c) * hK = Polynomial.C (ι nH.content) * h0.map ι := by
      calc Polynomial.C (ι c) * hK = nH.map ι := by simpa [Polynomial.C_mul] using hc.symm
        _ = Polynomial.C (ι nH.content) * h0.map ι := by
              conv_lhs => rw [hnHeq, Polynomial.map_mul, Polynomial.map_C]
    refine ⟨Polynomial.C ((ι c)⁻¹ * ι nH.content), ?_⟩
    calc hK = (Polynomial.C (ι c)⁻¹ * Polynomial.C (ι c)) * hK := by
            rw [← Polynomial.C_mul, inv_mul_cancel₀ hcK0, Polynomial.C_1, one_mul]
      _ = Polynomial.C (ι c)⁻¹ * (Polynomial.C (ι c) * hK) := by rw [mul_assoc]
      _ = Polynomial.C (ι c)⁻¹ * (Polynomial.C (ι nH.content) * h0.map ι) := by rw [hmap]
      _ = h0.map ι * Polynomial.C ((ι c)⁻¹ * ι nH.content) := by rw [Polynomial.C_mul]; ring
  have h0f : h0 ∣ f := h0prim.dvd_of_fraction_map_dvd_fraction_map (dvd_trans h0_dvd_map hKf)
  have h0g : h0 ∣ g := h0prim.dvd_of_fraction_map_dvd_fraction_map (dvd_trans h0_dvd_map hKg)
  exact h0nu (hnodvd h0 h0f h0g)

private lemma card_common_zeros_le (P Q : MvPolynomial (Fin 2) ℝ) (m : ℕ)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hnodvd : ∀ D, D ∣ P → D ∣ Q → IsUnit D)
    (hPm : P.totalDegree ≤ m) (hQm : Q.totalDegree ≤ m)
    (S : Finset (ℝ × ℝ))
    (hS : ∀ a ∈ S, MvPolynomial.eval ![a.1, a.2] P = 0 ∧ MvPolynomial.eval ![a.1, a.2] Q = 0) :
    S.card ≤ m ^ 2 := by
  classical
  let bad : Finset ℝ := (S ×ˢ S).image fun ab =>
    if ab.1.2 = ab.2.2 then 0 else (ab.2.1 - ab.1.1) / (ab.1.2 - ab.2.2)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  have hinjS : Set.InjOn (fun a : ℝ × ℝ => a.1 + c * a.2) (S : Set (ℝ × ℝ)) := by
    intro a ha b hb heq
    dsimp only at heq
    by_cases h2 : a.2 = b.2
    · rw [h2] at heq
      exact Prod.ext (add_right_cancel heq) h2
    · have hne : a.2 - b.2 ≠ 0 := sub_ne_zero.mpr h2
      have hmul : c * (a.2 - b.2) = b.1 - a.1 := by linarith
      have hceq : c = (b.1 - a.1) / (a.2 - b.2) := eq_div_of_mul_eq hne hmul
      exfalso
      apply hc
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      simp [h2, hceq.symm]
  let P' := shearEquiv c P
  let Q' := shearEquiv c Q
  have hP'0 : P' ≠ 0 := (shearEquiv c).injective.ne hP0
  have hQ'0 : Q' ≠ 0 := (shearEquiv c).injective.ne hQ0
  have hP'm : P'.totalDegree ≤ m := (shearHom_totalDegree_le c P).trans hPm
  have hQ'm : Q'.totalDegree ≤ m := (shearHom_totalDegree_le c Q).trans hQm
  have hnodvd' : ∀ D, D ∣ P' → D ∣ Q' → IsUnit D := by
    intro D hDP hDQ
    have h1 := map_dvd (shearEquiv c).symm hDP
    have h2 := map_dvd (shearEquiv c).symm hDQ
    rw [AlgEquiv.symm_apply_apply] at h1 h2
    have hu := hnodvd _ h1 h2
    simpa using hu.map (shearEquiv c)
  let f := toPoly P'
  let g := toPoly Q'
  have hf0 : f ≠ 0 := fun h => hP'0 (toPoly.injective (by simpa [f] using h))
  have hg0 : g ≠ 0 := fun h => hQ'0 (toPoly.injective (by simpa [g] using h))
  have hnodvdfg : ∀ d, d ∣ f → d ∣ g → IsUnit d := by
    intro d hdf hdg
    have h1 := map_dvd toPoly.symm hdf
    have h2 := map_dvd toPoly.symm hdg
    rw [AlgEquiv.symm_apply_apply] at h1 h2
    have hu := hnodvd' _ h1 h2
    simpa using hu.map toPoly
  have hf_coeff : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ m := fun i hi =>
    (toPoly_coeff_deg_add_le P' i hi).trans hP'm
  have hg_coeff : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ m := fun i hi =>
    (toPoly_coeff_deg_add_le Q' i hi).trans hQ'm
  have hf_deg : f.natDegree ≤ m := (toPoly_natDegree_le P').trans hP'm
  have hg_deg : g.natDegree ≤ m := (toPoly_natDegree_le Q').trans hQ'm
  by_cases hdeg0 : f.natDegree = 0 ∧ g.natDegree = 0
  · obtain ⟨f₀, hf₀⟩ := Polynomial.natDegree_eq_zero.mp hdeg0.1
    obtain ⟨g₀, hg₀⟩ := Polynomial.natDegree_eq_zero.mp hdeg0.2
    have hfcop : IsCoprime f₀ g₀ := by
      let gc := EuclideanDomain.gcd f₀ g₀
      have hgcd_f : Polynomial.C gc ∣ f := by
        rw [← hf₀]
        exact map_dvd Polynomial.C (EuclideanDomain.gcd_dvd_left f₀ g₀)
      have hgcd_g : Polynomial.C gc ∣ g := by
        rw [← hg₀]
        exact map_dvd Polynomial.C (EuclideanDomain.gcd_dvd_right f₀ g₀)
      rcases isUnit_iff_exists_inv.mp (hnodvdfg _ hgcd_f hgcd_g) with ⟨e, he⟩
      have hgc_unit : IsUnit gc := by
        refine isUnit_iff_exists_inv.mpr ⟨e.coeff 0, ?_⟩
        have h0 := congrArg (fun p : Polynomial (Polynomial ℝ) => p.coeff 0) he
        simpa using h0
      obtain ⟨u, hu⟩ := hgc_unit
      have heq := EuclideanDomain.gcd_eq_gcd_ab f₀ g₀
      refine ⟨((u⁻¹ : (Polynomial ℝ)ˣ) : Polynomial ℝ) * EuclideanDomain.gcdA f₀ g₀,
        ((u⁻¹ : (Polynomial ℝ)ˣ) : Polynomial ℝ) * EuclideanDomain.gcdB f₀ g₀, ?_⟩
      calc (((u⁻¹ : (Polynomial ℝ)ˣ) : Polynomial ℝ) * EuclideanDomain.gcdA f₀ g₀) * f₀ +
            (((u⁻¹ : (Polynomial ℝ)ˣ) : Polynomial ℝ) * EuclideanDomain.gcdB f₀ g₀) * g₀
          = ((u⁻¹ : (Polynomial ℝ)ˣ) : Polynomial ℝ) *
              (f₀ * EuclideanDomain.gcdA f₀ g₀ + g₀ * EuclideanDomain.gcdB f₀ g₀) := by ring
        _ = ((u⁻¹ : (Polynomial ℝ)ˣ) : Polynomial ℝ) * (u : Polynomial ℝ) := by rw [← heq, hu]
        _ = 1 := by simp [← Units.val_mul]
    have hSempty : S = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hfev : f₀.eval (a.1 + c * a.2) = 0 := by
        have h1 := eval_toPoly (a.1 + c * a.2) a.2 P'
        have h2 := eval_shearHom c a.1 a.2 P
        change Polynomial.eval a.2 (Polynomial.map (Polynomial.evalRingHom (a.1 + c * a.2)) f) =
          MvPolynomial.eval ![a.1 + c * a.2, a.2] (shearHom c P) at h1
        rw [← hf₀, Polynomial.map_C, Polynomial.eval_C, h2, (hS a ha).1] at h1
        exact h1
      have hgev : g₀.eval (a.1 + c * a.2) = 0 := by
        have h1 := eval_toPoly (a.1 + c * a.2) a.2 Q'
        have h2 := eval_shearHom c a.1 a.2 Q
        change Polynomial.eval a.2 (Polynomial.map (Polynomial.evalRingHom (a.1 + c * a.2)) g) =
          MvPolynomial.eval ![a.1 + c * a.2, a.2] (shearHom c Q) at h1
        rw [← hg₀, Polynomial.map_C, Polynomial.eval_C, h2, (hS a ha).2] at h1
        exact h1
      obtain ⟨A, B, hAB⟩ := hfcop
      have hev1 := congrArg (Polynomial.eval (a.1 + c * a.2)) hAB
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hfev, hgev,
        mul_zero, add_zero] at hev1
      exact one_ne_zero hev1.symm
    simp [hSempty]
  · have hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hdeg0 hnot
    let res := f.resultant g
    have hres0 : res ≠ 0 := resultant_ne_zero_of_no_common f g hf0 hg0 hnodvdfg hdeg
    have hresdeg : res.natDegree ≤ m ^ 2 :=
      resultant_natDegree_le f g m hf_coeff hg_coeff hf_deg hg_deg
    obtain ⟨A, B, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hdeg
    have hsub : S.image (fun a : ℝ × ℝ => a.1 + c * a.2) ⊆ res.roots.toFinset := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hres0, Polynomial.IsRoot]
      let ev : Polynomial (Polynomial ℝ) →+* ℝ :=
        (Polynomial.evalRingHom a.2).comp (Polynomial.mapRingHom (Polynomial.evalRingHom (a.1 + c * a.2)))
      have hevf : ev f = 0 := by
        change Polynomial.eval a.2 (Polynomial.map (Polynomial.evalRingHom (a.1 + c * a.2)) (toPoly P')) = 0
        rw [eval_toPoly, show P' = shearHom c P from rfl, eval_shearHom, (hS a ha).1]
      have hevg : ev g = 0 := by
        change Polynomial.eval a.2 (Polynomial.map (Polynomial.evalRingHom (a.1 + c * a.2)) (toPoly Q')) = 0
        rw [eval_toPoly, show Q' = shearHom c Q from rfl, eval_shearHom, (hS a ha).2]
      have hev := congrArg ev hbez
      simp only [map_add, map_mul, hevf, hevg, zero_mul, add_zero] at hev
      have hevr : ev (Polynomial.C res) = res.eval (a.1 + c * a.2) := by
        simp [ev]
      rw [hevr] at hev
      exact hev.symm
    calc S.card = (S.image fun a : ℝ × ℝ => a.1 + c * a.2).card :=
          (Finset.card_image_of_injOn hinjS).symm
      _ ≤ res.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ res.roots.card := Multiset.toFinset_card_le _
      _ ≤ res.natDegree := Polynomial.card_roots' res
      _ ≤ m ^ 2 := hresdeg

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  intro d B G hGirr hGred hGdeg hBeval
  have hGc0 : MvPolynomial.map Complex.ofRealHom G ≠ 0 := by
    intro h0
    exact hGirr.ne_zero (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective (by simpa using h0))
  have hGcnu : ¬ IsUnit (MvPolynomial.map Complex.ofRealHom G) := by
    intro hu
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu.dvd one_ne_zero
    rw [MvPolynomial.totalDegree_one, totalDegree_map_ofReal] at hle
    have hGz : G.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hGz
    have hc : G.coeff 0 ≠ 0 := by
      intro h0
      apply hGirr.ne_zero
      rw [hGz, h0, map_zero]
    apply hGirr.not_isUnit
    rw [hGz]
    exact IsUnit.map MvPolynomial.C (Ne.isUnit hc)
  have hfac_ex : ∃ U V : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.map Complex.ofRealHom G = U * V ∧ ¬ IsUnit U ∧ ¬ IsUnit V := by
    by_contra hno
    push Not at hno
    exact hGred ⟨hGcnu, fun a b h => by
      by_contra hboth
      push Not at hboth
      exact hboth.2 (hno a b h hboth.1)⟩
  obtain ⟨U, V, hUV, hUnu, hVnu⟩ := hfac_ex
  have hU0 : U ≠ 0 := fun h => hGc0 (by simp [hUV, h])
  have hV0 : V ≠ 0 := fun h => hGc0 (by simp [hUV, h])
  have hGdeg' : (MvPolynomial.map Complex.ofRealHom G).totalDegree = G.totalDegree :=
    totalDegree_map_ofReal G
  have hUVdeg : U.totalDegree + V.totalDegree ≤ d := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hU0 hV0, ← hUV, hGdeg']
    exact hGdeg
  obtain ⟨hUre0, hUim0, hUnodvd⟩ := complex_factor_split hGirr hUV hUnu hVnu
  have hVU : MvPolynomial.map Complex.ofRealHom G = V * U := by rw [hUV, mul_comm]
  obtain ⟨hVre0, hVim0, hVnodvd⟩ := complex_factor_split hGirr hVU hVnu hUnu
  let B1 := B.filter fun a : ℝ × ℝ => MvPolynomial.eval ![(a.1 : ℂ), (a.2 : ℂ)] U = 0
  let B2 := B.filter fun a : ℝ × ℝ => MvPolynomial.eval ![(a.1 : ℂ), (a.2 : ℂ)] V = 0
  have hBcov : B ⊆ B1 ∪ B2 := by
    intro a ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hGe : MvPolynomial.eval ![(a.1 : ℂ), (a.2 : ℂ)] (MvPolynomial.map Complex.ofRealHom G) = 0 := by
      rw [eval_map_ofReal, hBeval a ha, Complex.ofReal_zero]
    rw [hUV, map_mul, mul_eq_zero] at hGe
    rcases hGe with hU | hV
    · exact Or.inl ⟨ha, hU⟩
    · exact Or.inr ⟨ha, hV⟩
  have hB1 : B1.card ≤ U.totalDegree ^ 2 := by
    refine card_common_zeros_le (polyRe U) (polyIm U) U.totalDegree hUre0 hUim0 hUnodvd
      (polyRe_totalDegree_le U) (polyIm_totalDegree_le U) B1 fun a ha => ?_
    exact eval_polyRe_polyIm (Finset.mem_filter.mp ha).2
  have hB2 : B2.card ≤ V.totalDegree ^ 2 := by
    refine card_common_zeros_le (polyRe V) (polyIm V) V.totalDegree hVre0 hVim0 hVnodvd
      (polyRe_totalDegree_le V) (polyIm_totalDegree_le V) B2 fun a ha => ?_
    exact eval_polyRe_polyIm (Finset.mem_filter.mp ha).2
  calc B.card ≤ (B1 ∪ B2).card := Finset.card_le_card hBcov
    _ ≤ B1.card + B2.card := Finset.card_union_le B1 B2
    _ ≤ U.totalDegree ^ 2 + V.totalDegree ^ 2 := Nat.add_le_add hB1 hB2
    _ ≤ (U.totalDegree + V.totalDegree) ^ 2 := by nlinarith
    _ ≤ d ^ 2 := Nat.pow_le_pow_left hUVdeg 2

