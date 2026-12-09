import OMAStatements.S_mo_230972

open OMA.S_mo_230972 Polynomial

lemma base_case {K : Type*} [Field K] (d : K) (hd : ¬ IsSquare d) (a b : K[X])
    (h : a ^ 2 - C d * b ^ 2 = 1) : ∃ α β : K, a = C α ∧ b = C β := by
  by_contra hcon
  have hn0 : 0 < max a.natDegree b.natDegree := by
    by_contra h0
    have h1 : a.natDegree = 0 := by
      have := le_max_left a.natDegree b.natDegree
      omega
    have h2 : b.natDegree = 0 := by
      have := le_max_right a.natDegree b.natDegree
      omega
    exact hcon ⟨a.coeff 0, b.coeff 0, eq_C_of_natDegree_eq_zero h1, eq_C_of_natDegree_eq_zero h2⟩
  set n := max a.natDegree b.natDegree with hn
  have hc := congrArg (fun p => p.coeff (2 * n)) h
  have ha : (a ^ 2).coeff (2 * n) = a.coeff n ^ 2 :=
    coeff_pow_of_natDegree_le (le_max_left _ _)
  have hb : (b ^ 2).coeff (2 * n) = b.coeff n ^ 2 :=
    coeff_pow_of_natDegree_le (le_max_right _ _)
  simp only [coeff_sub, coeff_C_mul, ha, hb, coeff_one] at hc
  have h2n : 2 * n ≠ 0 := by omega
  rw [if_neg h2n] at hc
  have hcb : b.coeff n ≠ 0 := by
    intro hb0
    rw [hb0] at hc
    have hca : a.coeff n = 0 := by
      have : a.coeff n ^ 2 = 0 := by linear_combination hc
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rcases le_total a.natDegree b.natDegree with h1 | h1
    · have e1 : b.natDegree = n := by simp [hn, h1]
      have : b.coeff b.natDegree ≠ 0 := by
        apply coeff_ne_zero_of_eq_degree
        have : b ≠ 0 := by
          intro hb'; rw [hb'] at e1; simp at e1; omega
        exact degree_eq_natDegree this
      rw [e1] at this
      exact this hb0
    · have e1 : a.natDegree = n := by simp [hn, h1]
      have : a.coeff a.natDegree ≠ 0 := by
        apply coeff_ne_zero_of_eq_degree
        have : a ≠ 0 := by
          intro ha'; rw [ha'] at e1; simp at e1; omega
        exact degree_eq_natDegree this
      rw [e1] at this
      exact this hca
  apply hd
  refine ⟨a.coeff n / b.coeff n, ?_⟩
  field_simp
  linear_combination -hc

lemma poly_aux {K : Type*} [Field K] (d : K) (hd : ¬ IsSquare d) :
    ∀ (N : ℕ) (a b : K[X]), a ^ 2 - C d * b ^ 2 = X ^ (2 * N) →
      ∃ α β : K, a = C α * X ^ N ∧ b = C β * X ^ N := by
  intro N
  induction N with
  | zero =>
    intro a b h
    simp only [mul_zero, pow_zero] at h
    obtain ⟨α, β, h1, h2⟩ := base_case d hd a b h
    exact ⟨α, β, by simp [h1], by simp [h2]⟩
  | succ N ih =>
    intro a b h
    have h0 := congrArg (fun p => p.eval 0) h
    simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X] at h0
    rw [zero_pow (by omega)] at h0
    have hb0 : b.eval 0 = 0 := by
      by_contra hb
      apply hd
      refine ⟨a.eval 0 / b.eval 0, ?_⟩
      field_simp
      linear_combination -h0
    have ha0 : a.eval 0 = 0 := by
      rw [hb0] at h0
      have : a.eval 0 ^ 2 = 0 := by linear_combination h0
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    obtain ⟨a', rfl⟩ : X ∣ a := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact ha0
    obtain ⟨b', rfl⟩ : X ∣ b := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact hb0
    have h' : a' ^ 2 - C d * b' ^ 2 = X ^ (2 * N) := by
      have hX : (X : K[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
      apply mul_left_cancel₀ hX
      calc (X : K[X]) ^ 2 * (a' ^ 2 - C d * b' ^ 2)
          = (X * a') ^ 2 - C d * (X * b') ^ 2 := by ring
        _ = X ^ (2 * (N + 1)) := h
        _ = X ^ 2 * X ^ (2 * N) := by rw [← pow_add]; congr 1; ring
    obtain ⟨α, β, h1, h2⟩ := ih a' b' h'
    exact ⟨α, β, by rw [h1]; ring, by rw [h2]; ring⟩

lemma laurent_aux {K : Type*} [Field K] (d : K) (hd : ¬ IsSquare d)
    (P Q : LaurentPolynomial K)
    (h : P ^ 2 - LaurentPolynomial.C d * Q ^ 2 = 1) :
    ∃ α β : K, P = LaurentPolynomial.C α ∧ Q = LaurentPolynomial.C β := by
  obtain ⟨n1, a, ha⟩ := LaurentPolynomial.exists_T_pow P
  obtain ⟨n2, b, hb⟩ := LaurentPolynomial.exists_T_pow Q
  have hA : toLaurent (a * X ^ n2) = P * LaurentPolynomial.T ((n1 + n2 : ℕ) : ℤ) := by
    rw [map_mul, ha, Polynomial.toLaurent_X_pow, LaurentPolynomial.mul_T_assoc]
    push_cast; rfl
  have hB : toLaurent (b * X ^ n1) = Q * LaurentPolynomial.T ((n1 + n2 : ℕ) : ℤ) := by
    rw [map_mul, hb, Polynomial.toLaurent_X_pow, LaurentPolynomial.mul_T_assoc]
    push_cast; rw [add_comm]
  have hT : (LaurentPolynomial.T ((n1 + n2 : ℕ) : ℤ) : LaurentPolynomial K) ^ 2
      = LaurentPolynomial.T (((2 * (n1 + n2) : ℕ)) : ℤ) := by
    rw [LaurentPolynomial.T_pow]; push_cast; ring_nf
  have hmain : (a * X ^ n2) ^ 2 - C d * (b * X ^ n1) ^ 2 = X ^ (2 * (n1 + n2)) := by
    apply Polynomial.toLaurent_injective
    rw [Polynomial.toLaurent_X_pow, map_sub, map_mul, map_pow, map_pow, hA, hB,
      Polynomial.toLaurent_C, mul_pow, mul_pow, hT]
    have : P ^ 2 * LaurentPolynomial.T (((2 * (n1 + n2) : ℕ)) : ℤ)
        - LaurentPolynomial.C d * (Q ^ 2 * LaurentPolynomial.T (((2 * (n1 + n2) : ℕ)) : ℤ))
        = (P ^ 2 - LaurentPolynomial.C d * Q ^ 2) * LaurentPolynomial.T (((2 * (n1 + n2) : ℕ)) : ℤ) := by
      ring
    rw [this, h, one_mul]
  obtain ⟨α, β, h1, h2⟩ := poly_aux d hd (n1 + n2) _ _ hmain
  have hu : IsUnit (LaurentPolynomial.T ((n1 + n2 : ℕ) : ℤ) : LaurentPolynomial K) :=
    LaurentPolynomial.isUnit_T _
  refine ⟨α, β, ?_, ?_⟩
  · have := congrArg toLaurent h1
    rw [hA, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow] at this
    exact (hu.mul_left_inj).1 this
  · have := congrArg toLaurent h2
    rw [hB, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow] at this
    exact (hu.mul_left_inj).1 this

lemma norm_rel {K : Type*} [Field K] (d : K) :
    (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 0 ^ 2 - MvPolynomial.C d * MvPolynomial.X 1 ^ 2 - 1
        : MvPolynomial (Fin 2) K)}) (MvPolynomial.X 0)) ^ 2
      - algebraMap K (NormOne K d) d * (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 0 ^ 2
        - MvPolynomial.C d * MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) K)})
        (MvPolynomial.X 1)) ^ 2 = 1 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.subset_span (Set.mem_singleton (MvPolynomial.X 0 ^ 2 - MvPolynomial.C d
      * MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) K)))
  simp only [map_sub, map_mul, map_pow, map_one] at h
  have h2 : algebraMap K (NormOne K d) d = Ideal.Quotient.mk _ (MvPolynomial.C d) := rfl
  rw [h2]
  linear_combination h

lemma key {K : Type*} [Field K] {d : K} (B : Type*) [CommRing B] [Algebra K B]
    (e : B ≃ₐ[K] NormOne K d)
    (hP : ∀ P Q : B, P ^ 2 - algebraMap K B d * Q ^ 2 = 1 →
      ∃ α β : K, P = algebraMap K B α ∧ Q = algebraMap K B β)
    (hB : ∃ b : B, ∀ α : K, b ≠ algebraMap K B α) : False := by
  obtain ⟨P, Q, hPQ⟩ : ∃ P Q : B, P ^ 2 - algebraMap K B d * Q ^ 2 = 1 ∧
      e P = Ideal.Quotient.mk _ (MvPolynomial.X 0) ∧ e Q = Ideal.Quotient.mk _ (MvPolynomial.X 1) := by
    refine ⟨e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 0)),
      e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 1)), ?_, by simp, by simp⟩
    have := congrArg e.symm (norm_rel d)
    simpa using this
  obtain ⟨hr, hx, hy⟩ := hPQ
  obtain ⟨α, β, h1, h2⟩ := hP P Q hr
  rw [h1, AlgEquiv.commutes] at hx
  rw [h2, AlgEquiv.commutes] at hy
  have hall : ∀ a : NormOne K d, ∃ γ : K, a = algebraMap K (NormOne K d) γ := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨c, rfl⟩
    | add p q hp hq =>
      obtain ⟨γ1, hγ1⟩ := hp
      obtain ⟨γ2, hγ2⟩ := hq
      exact ⟨γ1 + γ2, by rw [map_add, hγ1, hγ2, map_add]⟩
    | mul_X p n hp =>
      obtain ⟨γ1, hγ1⟩ := hp
      rw [map_mul, hγ1]
      fin_cases n
      · exact ⟨γ1 * α, by simp only [Fin.zero_eta, map_mul]; rw [← hx]⟩
      · exact ⟨γ1 * β, by simp only [Fin.mk_one, map_mul]; rw [← hy]⟩
  obtain ⟨b, hb⟩ := hB
  obtain ⟨γ, hγ⟩ := hall (e b)
  apply hb γ
  apply e.injective
  rw [hγ, AlgEquiv.commutes]

lemma not_laurent {K : Type*} [Field K] (d : K) (hd : ¬ IsSquare d) :
    ¬ Nonempty (LaurentPolynomial K ≃ₐ[K] NormOne K d) := by
  rintro ⟨e⟩
  refine key (LaurentPolynomial K) e ?_ ?_
  · intro P Q h
    rw [← LaurentPolynomial.C_eq_algebraMap] at h
    obtain ⟨α, β, h1, h2⟩ := laurent_aux d hd P Q h
    exact ⟨α, β, by rw [h1, LaurentPolynomial.C_eq_algebraMap],
      by rw [h2, LaurentPolynomial.C_eq_algebraMap]⟩
  · refine ⟨LaurentPolynomial.T 1, fun α h => ?_⟩
    have := congrArg (fun f => f.coeff 1) h
    simp [← LaurentPolynomial.C_eq_algebraMap] at this

lemma not_poly {K : Type*} [Field K] (d : K) (hd : ¬ IsSquare d) :
    ¬ Nonempty (K[X] ≃ₐ[K] NormOne K d) := by
  rintro ⟨e⟩
  refine key K[X] e ?_ ?_
  · intro P Q h
    rw [Polynomial.algebraMap_eq] at h ⊢
    obtain ⟨α, β, h1, h2⟩ := base_case d hd P Q h
    exact ⟨α, β, h1, h2⟩
  · refine ⟨X, fun α h => ?_⟩
    rw [Polynomial.algebraMap_eq] at h
    exact X_ne_C α h

lemma rel_laurent {K : Type*} [Field K] [NeZero (2 : K)] (r : K) (hr0 : r ≠ 0) :
    (LaurentPolynomial.C (1 / 2 : K) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) ^ 2
      - LaurentPolynomial.C (r * r) * (LaurentPolynomial.C (1 / (2 * r)) *
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))) ^ 2 - 1 = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have huv : (LaurentPolynomial.T 1 : LaurentPolynomial K) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have e1 : LaurentPolynomial.C (1 / 2 : K) ^ 2 * 4 = 1 := by
    have : (LaurentPolynomial.C ((1 / 2 : K) ^ 2 * 4) : LaurentPolynomial K) = 1 := by
      have : ((1 / 2 : K) ^ 2 * 4) = 1 := by field_simp; norm_num
      rw [this, map_one]
    simpa only [map_mul, map_pow, map_ofNat] using this
  have e2 : LaurentPolynomial.C (r * r) * LaurentPolynomial.C (1 / (2 * r)) ^ 2
      = (LaurentPolynomial.C (1 / 2 : K)) ^ 2 := by
    rw [← map_pow, ← map_pow, ← map_mul]
    congr 1
    field_simp
  linear_combination (-(LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 2
      : LaurentPolynomial K) * e2 + (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)
      : LaurentPolynomial K) * e1 + huv

lemma exists_f {K : Type*} [Field K] [NeZero (2 : K)] (r : K) (hr0 : r ≠ 0) :
    ∃ f : NormOne K (r * r) →ₐ[K] LaurentPolynomial K,
      f (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
        LaurentPolynomial.C (1 / 2 : K) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ∧
      f (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
        LaurentPolynomial.C (1 / (2 * r)) * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) := by
  let φ : MvPolynomial (Fin 2) K →ₐ[K] LaurentPolynomial K :=
    MvPolynomial.aeval ![LaurentPolynomial.C (1 / 2 : K) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)),
      LaurentPolynomial.C (1 / (2 * r)) * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))]
  have hφ : ∀ a ∈ Ideal.span {(MvPolynomial.X 0 ^ 2 - MvPolynomial.C (r * r) * MvPolynomial.X 1 ^ 2 - 1
      : MvPolynomial (Fin 2) K)}, φ a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    have : φ (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (r * r) * MvPolynomial.X 1 ^ 2 - 1) = 0 := by
      simp only [φ, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← LaurentPolynomial.C_eq_algebraMap]
      have := rel_laurent r hr0
      rw [map_mul] at this
      exact this
    rw [map_mul, this, zero_mul]
  refine ⟨Ideal.Quotient.liftₐ _ φ hφ, ?_, ?_⟩
  · have hc := Ideal.Quotient.liftₐ_comp _ φ hφ
    refine (congrArg (fun g => g (MvPolynomial.X 0)) hc).trans ?_
    simp [φ]
  · have hc := Ideal.Quotient.liftₐ_comp _ φ hφ
    refine (congrArg (fun g => g (MvPolynomial.X 1)) hc).trans ?_
    simp [φ]

lemma exists_g {K : Type*} [Field K] (r : K) :
    ∃ (g : LaurentPolynomial K →ₐ[K] NormOne K (r * r)) (U : (NormOne K (r * r))ˣ),
      (U : NormOne K (r * r)) = Ideal.Quotient.mk _ (MvPolynomial.X 0)
        + algebraMap K _ r * Ideal.Quotient.mk _ (MvPolynomial.X 1) ∧
      ((U⁻¹ : (NormOne K (r * r))ˣ) : NormOne K (r * r)) = Ideal.Quotient.mk _ (MvPolynomial.X 0)
        - algebraMap K _ r * Ideal.Quotient.mk _ (MvPolynomial.X 1) ∧
      ∀ n : ℤ, g (LaurentPolynomial.T n) = ((U ^ n : (NormOne K (r * r))ˣ) : NormOne K (r * r)) := by
  have hab := norm_rel (K := K) (r * r)
  have hmm : algebraMap K (NormOne K (r * r)) (r * r) = algebraMap K _ r * algebraMap K _ r :=
    map_mul _ _ _
  rw [hmm] at hab
  have hU : (Ideal.Quotient.mk _ (MvPolynomial.X 0) + algebraMap K (NormOne K (r * r)) r
        * Ideal.Quotient.mk _ (MvPolynomial.X 1)) *
      (Ideal.Quotient.mk _ (MvPolynomial.X 0) - algebraMap K (NormOne K (r * r)) r
        * Ideal.Quotient.mk _ (MvPolynomial.X 1)) = 1 := by
    linear_combination hab
  let U : (NormOne K (r * r))ˣ := ⟨_, _, hU, by linear_combination hU⟩
  refine ⟨AddMonoidAlgebra.lift K (NormOne K (r * r)) ℤ
    ((Units.coeHom (NormOne K (r * r))).comp (zpowersHom (NormOne K (r * r))ˣ U)), U, rfl, rfl, ?_⟩
  intro n
  have hT : (LaurentPolynomial.T n : LaurentPolynomial K) = AddMonoidAlgebra.single n 1 := rfl
  rw [hT, AddMonoidAlgebra.lift_single]
  simp

lemma square_iso {K : Type*} [Field K] [NeZero (2 : K)] (r : K) (hr0 : r ≠ 0) :
    Nonempty (LaurentPolynomial K ≃ₐ[K] NormOne K (r * r)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  obtain ⟨f, hfa, hfb⟩ := exists_f r hr0
  obtain ⟨g, U, hU, hUi, hgT⟩ := exists_g r
  have e3 : LaurentPolynomial.C r * LaurentPolynomial.C (1 / (2 * r)) =
      (LaurentPolynomial.C (1 / 2 : K) : LaurentPolynomial K) := by
    rw [← map_mul]; congr 1; field_simp
  have e4 : LaurentPolynomial.C (1 / 2 : K) * 2 = (1 : LaurentPolynomial K) := by
    have : (LaurentPolynomial.C ((1 / 2 : K) * 2) : LaurentPolynomial K) = 1 := by
      have : ((1 / 2 : K) * 2) = 1 := by field_simp
      rw [this, map_one]
    simpa only [map_mul, map_ofNat] using this
  have hfU : f (U : NormOne K (r * r)) = LaurentPolynomial.T 1 := by
    rw [hU, map_add f _ _, map_mul f _ _, hfa, hfb, AlgHom.commutes, ← LaurentPolynomial.C_eq_algebraMap]
    linear_combination (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial K) * e3
      + (LaurentPolynomial.T 1 : LaurentPolynomial K) * e4
  have hfUi : f ((U⁻¹ : (NormOne K (r * r))ˣ) : NormOne K (r * r)) = LaurentPolynomial.T (-1) := by
    rw [hUi, map_sub f _ _, map_mul f _ _, hfa, hfb, AlgHom.commutes, ← LaurentPolynomial.C_eq_algebraMap]
    linear_combination (-(LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) : LaurentPolynomial K) * e3
      + (LaurentPolynomial.T (-1) : LaurentPolynomial K) * e4
  have hfg : ∀ n : ℤ, f (g (LaurentPolynomial.T n)) = LaurentPolynomial.T n := by
    intro n
    rw [hgT]
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [zpow_add_one, Units.val_mul, map_mul, ih, hfU, ← LaurentPolynomial.T_add]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, map_mul, ih, hfUi, ← LaurentPolynomial.T_add,
        ← sub_eq_add_neg]
  have h₂ : f.comp g = AlgHom.id K _ := by
    refine AddMonoidAlgebra.algHom_ext (fun m => hfg m) ?_
    exact Subsingleton.elim _ _
  have e5 : algebraMap K (NormOne K (r * r)) (1 / 2 : K) * 2 = 1 := by
    have : algebraMap K (NormOne K (r * r)) ((1 / 2 : K) * 2) = 1 := by
      have : ((1 / 2 : K) * 2) = 1 := by field_simp
      rw [this, map_one]
    simpa only [map_mul, map_ofNat] using this
  have e6 : algebraMap K (NormOne K (r * r)) (1 / (2 * r)) * (2 * algebraMap K _ r) = 1 := by
    have : algebraMap K (NormOne K (r * r)) ((1 / (2 * r)) * (2 * r)) = 1 := by
      have : ((1 / (2 * r)) * (2 * r)) = 1 := by field_simp
      rw [this, map_one]
    simpa only [map_mul, map_ofNat] using this
  have h₁ : g.comp f = AlgHom.id K _ := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hfa, AlgHom.id_apply]
      rw [map_mul g _ _, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, map_add g _ _, hgT 1, hgT (-1),
        zpow_one, zpow_neg_one, hU, hUi]
      linear_combination (Ideal.Quotient.mk _ (MvPolynomial.X 0) : NormOne K (r * r)) * e5
    · simp only [Fin.mk_one, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hfb, AlgHom.id_apply]
      rw [map_mul g _ _, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, map_sub g _ _, hgT 1, hgT (-1),
        zpow_one, zpow_neg_one, hU, hUi]
      linear_combination (Ideal.Quotient.mk _ (MvPolynomial.X 1) : NormOne K (r * r)) * e6
  exact ⟨AlgEquiv.ofAlgHom g f h₁ h₂⟩

theorem OMA.solution : type_of% @OMA.S_mo_230972.main := by
  intro K _ _
  refine ⟨?_, fun d hd => ⟨not_laurent d hd, not_poly d hd⟩⟩
  intro d hd hs
  obtain ⟨r, rfl⟩ := hs
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hd (by simp)
  exact square_iso r hr0
