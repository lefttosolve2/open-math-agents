import OMAStatements.S_mo_491835

open OMA.S_mo_491835 LaurentPolynomial Polynomial

theorem polyCore_aux {R : Type} [CommRing R] (N : ℕ) (a b c d u e : R[X])
    (hdet : a * d - b * c = X ^ N) (hu : a * u = 1 + X ^ N * e) :
    ∃ A B : Matrix (Fin 2) (Fin 2) R[X], A.det = 1 ∧ B.det = 1 ∧
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R[X]) = A * !![X ^ N, 0; 0, 1] * B := by
  set β : R[X] := -(b * e) with hβ
  set γ : R[X] := -(c * e) with hγ
  set d2 : R[X] := d - c * u * b + c * u * b * X ^ N * e with hd2
  have h1 : a * d2 = X ^ N * (1 + X ^ N * β * γ) := by
    rw [hd2, hβ, hγ]
    linear_combination hdet + (b * c * (X ^ N * e - 1)) * hu
  have h2 : d2 = X ^ N * (u * (1 + X ^ N * β * γ) - e * d2) := by
    have : d2 * (1 + X ^ N * e) = X ^ N * (1 + X ^ N * β * γ) * u := by
      rw [← hu]; linear_combination u * h1
    linear_combination this
  set δ : R[X] := u * (1 + X ^ N * β * γ) - e * d2 with hδ
  have h3 : a * δ - X ^ N * β * γ = 1 := by
    have hreg : (X ^ N : R[X]).Monic := monic_X_pow N
    have : X ^ N * (a * δ - X ^ N * β * γ - 1) = 0 := by
      have h4 : a * d2 = X ^ N * (a * δ) := by linear_combination a * h2
      linear_combination h1 - h4
    have := (Polynomial.Monic.mul_right_eq_zero_iff hreg).1 this
    linear_combination this
  refine ⟨!![1, 0; c * u, 1] * !![a, β; γ * X ^ N, δ] * !![0, -1; 1, 0],
    !![0, 1; -1, 0] * !![1, u * b; 0, 1], ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]; linear_combination h3
  · simp [Matrix.det_fin_two]
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hβ]; linear_combination (-b) * hu
    · rw [hγ]; linear_combination (-c) * hu
    · rw [hβ, hγ]; linear_combination h2 + (-(c * u * b)) * hu - hd2

theorem exists_inv_mod {R : Type} [CommRing R] (N : ℕ) (a : R[X]) (h : IsUnit (a.coeff 0)) :
    ∃ u e : R[X], a * u = 1 + X ^ N * e := by
  obtain ⟨v, hv⟩ := h
  set w : R := ((v⁻¹ : Rˣ) : R) with hw
  have hvw : a.coeff 0 * w = 1 := by rw [← hv, hw]; exact v.mul_inv
  set q : R[X] := a.divX with hq
  have ha : a = q * X + Polynomial.C (a.coeff 0) := (Polynomial.divX_mul_X_add a).symm
  set x : R[X] := -(q * Polynomial.C w * X) with hx
  have hax : a * Polynomial.C w = 1 - x := by
    have : Polynomial.C (a.coeff 0) * Polynomial.C w = 1 := by rw [← Polynomial.C_mul, hvw]; simp
    rw [hx]
    calc a * Polynomial.C w = (q * X + Polynomial.C (a.coeff 0)) * Polynomial.C w := by rw [← ha]
      _ = 1 - -(q * Polynomial.C w * X) := by linear_combination this
  refine ⟨Polynomial.C w * ∑ i ∈ Finset.range N, x ^ i, -((-(q * Polynomial.C w)) ^ N), ?_⟩
  have h1 := mul_neg_geom_sum x N
  have h2 : x ^ N = (-(q * Polynomial.C w)) ^ N * X ^ N := by rw [hx, ← mul_pow]; ring_nf
  calc a * (Polynomial.C w * ∑ i ∈ Finset.range N, x ^ i)
      = (a * Polynomial.C w) * ∑ i ∈ Finset.range N, x ^ i := by ring
    _ = 1 - x ^ N := by rw [hax, h1]
    _ = _ := by rw [h2]; ring

theorem polyCore {R : Type} [CommRing R] (N : ℕ) (M : Matrix (Fin 2) (Fin 2) R[X])
    (hdet : M.det = X ^ N) (h : ∃ i j, IsUnit ((M i j).coeff 0)) :
    ∃ A B : Matrix (Fin 2) (Fin 2) R[X], A.det = 1 ∧ B.det = 1 ∧
      M = A * !![X ^ N, 0; 0, 1] * B := by
  have hM : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := Matrix.eta_fin_two M
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = X ^ N := by rw [← Matrix.det_fin_two]; exact hdet
  have h4 : IsUnit ((M 0 0).coeff 0) ∨ IsUnit ((M 0 1).coeff 0) ∨ IsUnit ((M 1 0).coeff 0) ∨
      IsUnit ((M 1 1).coeff 0) := by
    obtain ⟨i, j, hij⟩ := h
    fin_cases i <;> fin_cases j <;>
      first | exact Or.inl hij | exact Or.inr (Or.inl hij) | exact Or.inr (Or.inr (Or.inl hij)) | exact Or.inr (Or.inr (Or.inr hij))
  generalize M 0 0 = a, M 0 1 = b, M 1 0 = c, M 1 1 = d at hM hd h4
  rcases h4 with h | h | h | h
  · obtain ⟨u, e, hue⟩ := exists_inv_mod N a h
    obtain ⟨A, B, hA, hB, hAB⟩ := polyCore_aux N a b c d u e hd hue
    exact ⟨A, B, hA, hB, hM.trans hAB⟩
  · obtain ⟨u, e, hue⟩ := exists_inv_mod N b h
    obtain ⟨A, B, hA, hB, hAB⟩ := polyCore_aux N b (-a) d (-c) u e (by linear_combination hd) hue
    refine ⟨A, B * !![0, 1; -1, 0], hA, ?_, ?_⟩
    · simp [Matrix.det_fin_two, hB]
    · rw [← Matrix.mul_assoc, ← hAB, hM]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · obtain ⟨u, e, hue⟩ := exists_inv_mod N (-c) (by simpa using h.neg)
    obtain ⟨A, B, hA, hB, hAB⟩ := polyCore_aux N (-c) (-d) a b u e (by linear_combination hd) hue
    refine ⟨!![0, 1; -1, 0] * A, B, ?_, hB, ?_⟩
    · rw [Matrix.det_mul, hA]; simp [Matrix.det_fin_two]
    · have : M = !![0, 1; -1, 0] * (A * !![X ^ N, 0; 0, 1] * B) := by
        rw [← hAB, hM]
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [this]; simp only [Matrix.mul_assoc]
  · obtain ⟨u, e, hue⟩ := exists_inv_mod N (-d) (by simpa using h.neg)
    obtain ⟨A, B, hA, hB, hAB⟩ := polyCore_aux N (-d) c b (-a) u e (by linear_combination hd) hue
    refine ⟨!![0, 1; -1, 0] * A, B * !![0, 1; -1, 0], ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, hA]; simp [Matrix.det_fin_two]
    · rw [Matrix.det_mul, hB]; simp [Matrix.det_fin_two]
    · have : M = !![0, 1; -1, 0] * (A * !![X ^ N, 0; 0, 1] * B) * !![0, 1; -1, 0] := by
        rw [← hAB, hM]
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [this]; simp only [Matrix.mul_assoc]

theorem toLaurent_trunc' {R : Type} [CommRing R] (e : R[T;T⁻¹]) (h : ∀ j : ℤ, j < 0 → e.coeff j = 0) :
    toLaurent (trunc e) = e := by
  refine LaurentPolynomial.ext fun j => ?_
  rcases j with k | k
  · rw [coeff_toLaurent]
    have : ((k : ℕ) : ℤ) = Nat.castEmbedding k := rfl
    rw [Int.ofNat_eq_natCast, this, Finsupp.mapDomain_apply Nat.castEmbedding.injective]
    rfl
  · have hr : (Int.negSucc k) ∉ Set.range (Nat.castEmbedding : ℕ → ℤ) := by
      rintro ⟨m, hm⟩
      simp at hm
    rw [coeff_toLaurent, Finsupp.mapDomain_of_notMem_range _ _ hr, h _ (Int.negSucc_lt_zero k)]

theorem map_toLaurent' {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p : R[X]) :
    AddMonoidAlgebra.mapRingHom ℤ φ (toLaurent p) = toLaurent (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [← single_eq_C_mul_T]

theorem coeff_toLaurent_neg {R : Type} [CommRing R] (p : R[X]) (j : ℤ) (hj : j < 0) :
    (toLaurent p).coeff j = 0 := by
  have hr : j ∉ Set.range (Nat.castEmbedding : ℕ → ℤ) := by
    rintro ⟨m, hm⟩
    simp at hm
    omega
  rw [coeff_toLaurent, Finsupp.mapDomain_of_notMem_range _ _ hr]

theorem diag_map {R : Type} [CommRing R] (n : ℕ) :
    (!![X ^ (2 * n), 0; 0, 1] : Matrix (Fin 2) (Fin 2) R[X]).map (toLaurent (R := R)) =
      (T (n : ℤ) : R[T;T⁻¹]) • !![(T (n : ℤ) : R[T;T⁻¹]), 0; 0, T (-(n : ℤ))] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, map_zero, map_one, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Fin.isValue]
  · rw [Polynomial.toLaurent_X_pow, ← T_add]; congr 1; push_cast; ring
  · rw [← T_add]; simp

theorem fiber_eq {R k : Type} [CommRing R] [CommRing k] (φ : R →+* k) (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]) (A B : Matrix (Fin 2) (Fin 2) k[X])
    (hAB : g.map (AddMonoidAlgebra.mapRingHom ℤ φ) =
        A.map (toLaurent (R := k)) * !![(T (n : ℤ) : k[T;T⁻¹]), 0; 0, T (-(n : ℤ))] *
          B.map (toLaurent (R := k))) :
    (((T (n : ℤ) : R[T;T⁻¹]) • g).map (AddMonoidAlgebra.mapRingHom ℤ φ)) =
      (A * !![X ^ (2 * n), 0; 0, 1] * B).map (toLaurent (R := k)) := by
  have hT : AddMonoidAlgebra.mapRingHom ℤ φ (T (n : ℤ) : R[T;T⁻¹]) = (T (n : ℤ) : k[T;T⁻¹]) := by
    show AddMonoidAlgebra.mapRingHom ℤ φ (AddMonoidAlgebra.single (n : ℤ) 1) =
      AddMonoidAlgebra.single (n : ℤ) 1
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  have h1 : (((T (n : ℤ) : R[T;T⁻¹]) • g).map (AddMonoidAlgebra.mapRingHom ℤ φ)) =
      (T (n : ℤ) : k[T;T⁻¹]) • g.map (AddMonoidAlgebra.mapRingHom ℤ φ) := by
    refine Matrix.ext fun i j => ?_
    simp [hT]
  rw [h1, hAB, Matrix.map_mul, Matrix.map_mul, diag_map, Matrix.mul_smul, Matrix.smul_mul]

theorem OMA.solution : type_of% @OMA.S_mo_491835.main := by
  intro R _ _ _ n g hg h
  have hneg : ∀ i j (m : ℤ), m < 0 → ((T (n : ℤ) : R[T;T⁻¹]) * g i j).coeff m = 0 := by
    intro i j m hm
    have hmem : ∀ P : PrimeSpectrum R, ((T (n : ℤ) : R[T;T⁻¹]) * g i j).coeff m ∈ P.asIdeal := by
      intro P
      obtain ⟨A, B, _, _, hAB⟩ := h P
      have h2 := congrFun (congrFun (fiber_eq _ n g A B hAB) i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h2
      have h3 := congrArg (fun x => x.coeff m) h2
      simp only [AddMonoidAlgebra.coeff_mapRingHom] at h3
      rw [coeff_toLaurent_neg _ _ hm] at h3
      exact Ideal.algebraMap_residueField_eq_zero.1 h3
    have hnil : IsNilpotent (((T (n : ℤ) : R[T;T⁻¹]) * g i j).coeff m) := by
      rw [← mem_nilradical, nilradical_eq_sInf]
      exact (Ideal.mem_sInf).2 fun J hJ => hmem ⟨J, hJ⟩
    exact hnil.eq_zero
  set m : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun i j => trunc ((T (n : ℤ) : R[T;T⁻¹]) * g i j) with hm
  have hmL : m.map (toLaurent (R := R)) = (T (n : ℤ) : R[T;T⁻¹]) • g := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hm, Matrix.of_apply]
    exact toLaurent_trunc' _ (hneg i j)
  have hdet : m.det = X ^ (2 * n) := by
    apply Polynomial.toLaurent_injective
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmL, Matrix.det_smul, hg, Polynomial.toLaurent_X_pow]
    simp [T_pow]
  have hunit : ∃ i j, IsUnit ((m i j).coeff 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨A, B, hA, hB, hAB⟩ := h ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
    have h1 := fiber_eq _ n g A B hAB
    rw [← hmL] at h1
    have h2 : m.map (Polynomial.map (algebraMap R (IsLocalRing.maximalIdeal R).ResidueField)) =
        A * !![X ^ (2 * n), 0; 0, 1] * B := by
      apply Matrix.map_injective (Polynomial.toLaurent_injective)
      dsimp only
      rw [← h1]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply]
      rw [map_toLaurent']
    have h3 := congrArg (fun M => M.map (Polynomial.evalRingHom 0)) h2
    simp only [Matrix.map_mul] at h3
    have h4 : (m.map (Polynomial.map (algebraMap R (IsLocalRing.maximalIdeal R).ResidueField))).map
        (Polynomial.evalRingHom 0) = 0 := by
      refine Matrix.ext fun i j => ?_
      have hn : (m i j).coeff 0 ∈ IsLocalRing.maximalIdeal R := hcon i j
      simp only [Matrix.map_apply, Matrix.zero_apply, Polynomial.coe_evalRingHom]
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      exact Ideal.algebraMap_residueField_eq_zero.2 hn
    rw [h4] at h3
    have hA0 : (A.map (Polynomial.evalRingHom 0)).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hA, map_one]
    have hB0 : (B.map (Polynomial.evalRingHom 0)).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hB, map_one]
    have h5 : (!![X ^ (2 * n), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (IsLocalRing.maximalIdeal R).ResidueField[X]).map (Polynomial.evalRingHom 0) =
        0 := by
      generalize A.map (Polynomial.evalRingHom 0) = A0 at h3 hA0
      generalize B.map (Polynomial.evalRingHom 0) = B0 at h3 hB0
      generalize (!![X ^ (2 * n), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (IsLocalRing.maximalIdeal R).ResidueField[X]).map
        (Polynomial.evalRingHom 0) = D0 at h3 ⊢
      calc D0 = (Matrix.adjugate A0 * A0) * D0 * (B0 * Matrix.adjugate B0) := by
            rw [Matrix.adjugate_mul, Matrix.mul_adjugate, hA0, hB0]; simp
        _ = Matrix.adjugate A0 * (A0 * D0 * B0) * Matrix.adjugate B0 := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [← h3]; simp
    have h6 := congrFun (congrFun h5 1) 1
    simp at h6
  obtain ⟨A, B, hA, hB, hmAB⟩ := polyCore (2 * n) m hdet hunit
  refine ⟨A, B, hA, hB, ?_⟩
  have hg' : g = (T (-(n : ℤ)) : R[T;T⁻¹]) • ((T (n : ℤ) : R[T;T⁻¹]) • g) := by
    rw [smul_smul, ← T_add]; simp
  rw [hg', ← hmL, hmAB, Matrix.map_mul, Matrix.map_mul, diag_map, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← T_add]
  simp
