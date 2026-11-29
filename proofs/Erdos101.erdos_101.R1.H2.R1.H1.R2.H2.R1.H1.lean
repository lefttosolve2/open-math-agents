import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1
open MvPolynomial
namespace OMA101B
open Polynomial Polynomial.Bivariate

lemma eval_equiv (v : Fin 2 → ℝ) (P : ℝ[X][X]) :
    MvPolynomial.eval v (equivMvPolynomial ℝ P) = P.evalEval (v 0) (v 1) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, evalEval_add]
  | monomial n p =>
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_all [evalEval_add]
  | monomial m a =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [evalEval_mul, evalEval_pow, evalEval_X, evalEval_C]

lemma fin2_finsupp (s : Fin 2 →₀ ℕ) : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
  ext i; fin_cases i <;> simp

lemma single_eq_iff (m n k j : ℕ) :
    (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n = Finsupp.single 0 k + Finsupp.single 1 j)
      ↔ m = k ∧ n = j := by
  constructor
  · intro h
    have h0 := congrArg (fun s => s 0) h
    have h1 := congrArg (fun s => s 1) h
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma coeff_equiv (P : ℝ[X][X]) (j k : ℕ) :
    (equivMvPolynomial ℝ P).coeff (Finsupp.single 0 k + Finsupp.single 1 j) = (P.coeff j).coeff k := by
  induction P using Polynomial.induction_on' generalizing j with
  | add p q hp hq => simp [hp, hq]
  | monomial n p =>
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_all [Polynomial.coeff_monomial]
  | monomial m a =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, equivMvPolynomial_C_C, equivMvPolynomial_C_X, equivMvPolynomial_X]
    have hL : MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X 1 ^ n =
        MvPolynomial.monomial (Finsupp.single 0 m + Finsupp.single 1 n) a := by
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul]
    have hR : Polynomial.C (Polynomial.C a) * Polynomial.C Polynomial.X ^ m * (Polynomial.X : ℝ[X][X]) ^ n =
        Polynomial.C (Polynomial.monomial m a) * Polynomial.X ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow]
    rw [hL, hR, MvPolynomial.coeff_monomial, Polynomial.coeff_C_mul_X_pow]
    simp only [single_eq_iff]
    by_cases h1 : j = n <;> by_cases h2 : k = m
    · simp [h1, h2]
    · simp [h1, h2, Polynomial.coeff_monomial, eq_comm]
    · simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]

lemma sum_single (k j : ℕ) :
    (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 j).sum (fun _ e => e) = k + j := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  simp

lemma tdeg_le_iff (P : ℝ[X][X]) (D : ℕ) :
    (equivMvPolynomial ℝ P).totalDegree ≤ D ↔ ∀ j k, (P.coeff j).coeff k ≠ 0 → k + j ≤ D := by
  constructor
  · intro h j k hjk
    rw [← coeff_equiv] at hjk
    have := le_totalDegree (MvPolynomial.mem_support_iff.mpr hjk)
    rw [sum_single] at this
    omega
  · intro h
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun s hs => ?_
    rw [fin2_finsupp s] at hs ⊢
    rw [sum_single]
    rw [MvPolynomial.mem_support_iff, coeff_equiv] at hs
    exact h _ _ hs

lemma natDegree_le_of_tdeg (P : ℝ[X][X]) (D : ℕ) (h : (equivMvPolynomial ℝ P).totalDegree ≤ D) :
    P.natDegree ≤ D := by
  rw [tdeg_le_iff] at h
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hk := Polynomial.leadingCoeff_ne_zero.mpr hc
  have := h _ _ hk
  omega

lemma coeff_natDegree_le_of_tdeg (P : ℝ[X][X]) (D : ℕ) (h : (equivMvPolynomial ℝ P).totalDegree ≤ D)
    (j : ℕ) : (P.coeff j).natDegree ≤ D := by
  rw [tdeg_le_iff] at h
  rcases eq_or_ne (P.coeff j) 0 with h0 | h0
  · simp [h0]
  have hc : (P.coeff j).coeff (P.coeff j).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
  have := h _ _ hc
  omega


lemma isUnit_of_C_dvd (P : ℝ[X][X]) (hP : Irreducible P) (hd : derivative P ≠ 0)
    (r : ℝ[X]) (hr : Polynomial.C r ∣ P) : IsUnit r := by
  obtain ⟨Q, hQ⟩ := hr
  rcases hP.isUnit_or_isUnit hQ with h | h
  · exact Polynomial.isUnit_C.mp h
  · obtain ⟨q, -, rfl⟩ := Polynomial.isUnit_iff.mp h
    exact absurd (by rw [hQ, ← Polynomial.C_mul, Polynomial.derivative_C]) hd

lemma irreducible_of_C (a : ℝ[X]) (h : Irreducible (Polynomial.C a : ℝ[X][X])) : Irreducible a := by
  refine ⟨fun ha => h.not_isUnit (Polynomial.isUnit_C.mpr ha), fun b c hbc => ?_⟩
  rcases h.isUnit_or_isUnit (show Polynomial.C a = Polynomial.C b * Polynomial.C c by
    rw [hbc, Polynomial.C_mul]) with h1 | h1
  · exact Or.inl (Polynomial.isUnit_C.mp h1)
  · exact Or.inr (Polynomial.isUnit_C.mp h1)

lemma derivative_ne_zero_of (P : ℝ[X][X]) (hP : Irreducible P)
    (h4 : 4 ≤ (equivMvPolynomial ℝ P).totalDegree) : derivative P ≠ 0 := by
  intro hd
  have hPC := Polynomial.eq_C_of_derivative_eq_zero hd
  have ha : Irreducible (P.coeff 0) := irreducible_of_C _ (hPC ▸ hP)
  have h2 := ha.natDegree_le_two
  have : (equivMvPolynomial ℝ P).totalDegree ≤ 2 := by
    rw [tdeg_le_iff]
    intro j k hjk
    rw [hPC, Polynomial.coeff_C] at hjk
    split_ifs at hjk with hj
    · subst hj
      have := Polynomial.le_natDegree_of_ne_zero hjk
      omega
    · exact absurd rfl hjk
  omega

lemma map_eval_ne_zero (P : ℝ[X][X]) (hP : Irreducible P) (hd : derivative P ≠ 0) (x : ℝ) :
    P.map (Polynomial.evalRingHom x) ≠ 0 := by
  intro h0
  have hdvd : Polynomial.C (Polynomial.X - Polynomial.C x) ∣ P := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => q.coeff i) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_evalRingHom] at this
    exact Polynomial.dvd_iff_isRoot.mpr this
  exact Polynomial.not_isUnit_X_sub_C x (isUnit_of_C_dvd P hP hd _ hdvd)

lemma resultant_eval_eq_zero (P : ℝ[X][X]) (hd : derivative P ≠ 0) (x y : ℝ)
    (h1 : P.evalEval x y = 0) (h2 : (derivative P).evalEval x y = 0) :
    (resultant P (derivative P)).eval x = 0 := by
  have hn : P.natDegree ≠ 0 := Polynomial.derivative_ne_zero.mp hd
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant P (derivative P)
    le_rfl le_rfl (Or.inl hn)
  have := congrArg (Polynomial.evalEval x y) e
  rw [evalEval_add, evalEval_mul, evalEval_mul, h1, h2, evalEval_C] at this
  simpa using this.symm


lemma resultant_ne_zero_of (P : ℝ[X][X]) (hP : Irreducible P) (hd : derivative P ≠ 0) :
    resultant P (derivative P) ≠ 0 := by
  set φ := algebraMap ℝ[X] (FractionRing ℝ[X])
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hprim : P.IsPrimitive := fun r hr => isUnit_of_C_dvd P hP hd r hr
  have hirr : Irreducible (P.map φ) := hprim.irreducible_iff_irreducible_map_fraction_map.mp hP
  have hn : P.natDegree ≠ 0 := Polynomial.derivative_ne_zero.mp hd
  have hd' : (derivative P).map φ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hd
  have hlt : ((derivative P).map φ).natDegree < (P.map φ).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj]
    exact Polynomial.natDegree_derivative_lt hn
  have hndvd : ¬ P.map φ ∣ (derivative P).map φ := fun h =>
    absurd (Polynomial.natDegree_le_of_dvd h hd') (not_le.mpr hlt)
  have hcop := (hirr.coprime_iff_not_dvd).mpr hndvd
  have hne := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at hne
  intro h0
  exact hne (by rw [h0, map_zero])

lemma natDegree_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ[X]) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ n * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hp : (∏ i, M (σ i) i).natDegree ≤ n * D := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => h _ _
      _ = n * D := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · simpa using hp
  · simpa using hp


lemma resultant_natDegree_le (P : ℝ[X][X]) (d : ℕ) (hP : P.natDegree ≤ d)
    (hc : ∀ j, (P.coeff j).natDegree ≤ d) :
    (resultant P (derivative P)).natDegree ≤ 2 * d * d := by
  have hc' : ∀ j, ((derivative P).coeff j).natDegree ≤ d := by
    intro j
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : ((j : ℝ[X]) + 1).natDegree = 0 := by
      rw [show ((j : ℝ[X]) + 1) = Polynomial.C ((j : ℝ) + 1) by simp]
      exact Polynomial.natDegree_C _
    rw [this]
    simpa using hc (j + 1)
  have hsize : P.natDegree + (derivative P).natDegree ≤ 2 * d := by
    have := Polynomial.natDegree_derivative_le P
    omega
  unfold resultant
  refine (natDegree_det_le _ d ?_).trans (Nat.mul_le_mul_right _ hsize)
  intro i j
  simp only [sylvester, Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left]
    split_ifs
    · exact hc' _
    · simp
  · simp only [Fin.addCases_right]
    split_ifs
    · exact hc _
    · simp

end OMA101B

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro d
  refine ⟨d * (2 * d * d), ?_⟩
  intro S F hF h4 hd hS
  set P := (Polynomial.Bivariate.equivMvPolynomial ℝ).symm F with hPdef
  have hFP : F = Polynomial.Bivariate.equivMvPolynomial ℝ P := (AlgEquiv.apply_symm_apply _ _).symm
  have hPirr : Irreducible P := by
    rw [hFP] at hF
    exact (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℝ).toMulEquiv).mp hF
  rw [hFP] at h4 hd
  have hder := OMA101B.derivative_ne_zero_of P hPirr h4
  have hPd := OMA101B.natDegree_le_of_tdeg P d hd
  have hR0 := OMA101B.resultant_ne_zero_of P hPirr hder
  have hRdeg := OMA101B.resultant_natDegree_le P d hPd (OMA101B.coeff_natDegree_le_of_tdeg P d hd)
  have heval : ∀ p : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval (fun i => p i) F = P.evalEval (p 0) (p 1) := fun p => by
    rw [hFP, OMA101B.eval_equiv]
  have hevalG : ∀ p : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval (fun i => p i) (pderiv 1 F) =
        (Polynomial.derivative P).evalEval (p 0) (p 1) := fun p => by
    rw [hFP, Polynomial.Bivariate.pderiv_one_equivMvPolynomial, OMA101B.eval_equiv]
  set R := Polynomial.resultant P (Polynomial.derivative P)
  have hmem : ∀ p ∈ S.filter (fun p => MvPolynomial.eval (fun i => p i) (pderiv 1 F) = 0),
      P.evalEval (p 0) (p 1) = 0 ∧ (Polynomial.derivative P).evalEval (p 0) (p 1) = 0 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨(heval p) ▸ hS p hp.1, (hevalG p) ▸ hp.2⟩
  calc _ ≤ d * R.roots.toFinset.card := by
        refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => p 0) ?_ d ?_
        · intro p hp
          obtain ⟨h1, h2⟩ := hmem p hp
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0]
          exact OMA101B.resultant_eval_eq_zero P hder _ _ h1 h2
        · intro x0 _
          have hne := OMA101B.map_eval_ne_zero P hPirr hder x0
          calc _ ≤ ((P.map (Polynomial.evalRingHom x0)).roots.toFinset).card := by
                refine Finset.card_le_card_of_injOn (fun p => p 1) ?_ ?_
                · intro p hp
                  rw [Finset.mem_coe, Finset.mem_filter] at hp
                  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
                    Polynomial.IsRoot, Polynomial.map_evalRingHom_eval, ← hp.2]
                  exact (hmem p hp.1).1
                · intro p hp q hq hpq
                  rw [Finset.mem_coe, Finset.mem_filter] at hp hq
                  ext i
                  fin_cases i
                  · simp [hp.2, hq.2]
                  · simpa using hpq
            _ ≤ (P.map (Polynomial.evalRingHom x0)).roots.card := Multiset.toFinset_card_le _
            _ ≤ (P.map (Polynomial.evalRingHom x0)).natDegree := Polynomial.card_roots' _
            _ ≤ d := (Polynomial.natDegree_map_le).trans hPd
    _ ≤ d * (2 * d * d) := by
        refine Nat.mul_le_mul_left _ ?_
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hRdeg)
