import OMAStatements.S_mo_140228

open OMA.S_mo_140228

noncomputable def amap140228 (m n : ℕ) (x : Fin (m + n + 1) → ℝ) :
    ((Fin (m + 1) → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin (m + n + 1) → ℝ) where
  toFun s := fun k => ∑ i : Fin (m + 1), s.1 i * x k ^ i.val
  map_add' s t := by
    ext k
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c s := by
    ext k
    simp [Finset.mul_sum, mul_assoc]

noncomputable def bmap140228 (m n : ℕ) (x : Fin (m + n + 1) → ℝ) :
    ((Fin (m + 1) → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin (m + n + 1) → ℝ) where
  toFun s := fun k => ∑ j : Fin n, s.2 j * x k ^ (j.val + 1)
  map_add' s t := by
    ext k
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c s := by
    ext k
    simp [Finset.mul_sum, mul_assoc]

noncomputable def tmap140228 (m n : ℕ) (x y : Fin (m + n + 1) → ℝ) :
    ((Fin (m + 1) → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin (m + n + 1) → ℝ) where
  toFun s := amap140228 m n x s - y * bmap140228 m n x s
  map_add' s t := by
    rw [map_add, map_add]
    ring
  map_smul' c s := by
    rw [map_smul, map_smul]
    simp only [RingHom.id_apply, mul_smul_comm]
    rw [smul_sub]

lemma tmap_apply140228 (m n : ℕ) (x y : Fin (m + n + 1) → ℝ) (s : (Fin (m + 1) → ℝ) × (Fin n → ℝ))
    (k : Fin (m + n + 1)) :
    tmap140228 m n x y s k = ∑ i : Fin (m + 1), s.1 i * x k ^ i.val
      - y k * ∑ j : Fin n, s.2 j * x k ^ (j.val + 1) := rfl

lemma tmap_diff140228 (m n : ℕ) (x y ys : Fin (m + n + 1) → ℝ)
    (s : (Fin (m + 1) → ℝ) × (Fin n → ℝ)) :
    tmap140228 m n x y s = tmap140228 m n x ys s - (y - ys) * bmap140228 m n x s := by
  ext k
  simp only [tmap_apply140228, Pi.sub_apply, Pi.mul_apply]
  have : bmap140228 m n x s k = ∑ j : Fin n, s.2 j * x k ^ (j.val + 1) := rfl
  rw [this]
  ring

lemma perturb140228 (m n : ℕ) (x ys : Fin (m + n + 1) → ℝ)
    (hker : LinearMap.ker (tmap140228 m n x ys) = ⊥)
    (s0 : (Fin (m + 1) → ℝ) × (Fin n → ℝ)) (hs0 : tmap140228 m n x ys s0 = ys) :
    ∃ C : ℝ, 0 < C ∧ ∃ η : ℝ, 0 < η ∧ ∀ y : Fin (m + n + 1) → ℝ, ‖y - ys‖ ≤ η →
      (∃! s, tmap140228 m n x y s = y) ∧
        ∀ s, tmap140228 m n x y s = y → ‖s - s0‖ ≤ C * ‖y - ys‖ := by
  obtain ⟨K, hKpos, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hK' : ∀ s, ‖s‖ ≤ K * ‖tmap140228 m n x ys s‖ := by
    intro s
    have := hK.le_mul_dist s 0
    simpa [dist_eq_norm] using this
  set Bc := LinearMap.toContinuousLinearMap (bmap140228 m n x) with hBc
  set L := ‖Bc‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  have hB : ∀ s, ‖bmap140228 m n x s‖ ≤ L * ‖s‖ := fun s => Bc.le_opNorm s
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hs0n : 0 ≤ ‖s0‖ := norm_nonneg _
  refine ⟨2 * K * (1 + L * ‖s0‖), by positivity, 1 / (2 * K * (L + 1)), by positivity, ?_⟩
  intro y hy
  have hlow : ∀ s, ‖s‖ ≤ 2 * K * ‖tmap140228 m n x y s‖ := by
    intro s
    have h1 : ‖(y - ys) * bmap140228 m n x s‖ ≤ ‖y - ys‖ * (L * ‖s‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB s) (norm_nonneg _))
    have h2 : ‖tmap140228 m n x ys s‖ ≤ ‖tmap140228 m n x y s‖ + ‖(y - ys) * bmap140228 m n x s‖ := by
      have : tmap140228 m n x ys s = tmap140228 m n x y s + (y - ys) * bmap140228 m n x s := by
        rw [tmap_diff140228 m n x y ys s]
        ring
      rw [this]
      exact norm_add_le _ _
    have h3 : ‖y - ys‖ * (L * ‖s‖) ≤ (1 / (2 * K * (L + 1))) * (L * ‖s‖) :=
      mul_le_mul_of_nonneg_right hy (by positivity)
    have hη : (K : ℝ) * (1 / (2 * K * (L + 1))) * (L + 1) = 1 / 2 := by
      field_simp
    have hKη : 0 ≤ (K : ℝ) * (1 / (2 * K * (L + 1))) := by positivity
    have hsn : 0 ≤ ‖s‖ := norm_nonneg _
    have h4 : (K : ℝ) * ((1 / (2 * K * (L + 1))) * (L * ‖s‖)) ≤ ‖s‖ / 2 := by
      have : (K : ℝ) * ((1 / (2 * K * (L + 1))) * (L * ‖s‖))
          = ((K : ℝ) * (1 / (2 * K * (L + 1)))) * (L * ‖s‖) := by ring
      rw [this]
      have h5 : ((K : ℝ) * (1 / (2 * K * (L + 1)))) * (L * ‖s‖)
          ≤ ((K : ℝ) * (1 / (2 * K * (L + 1)))) * ((L + 1) * ‖s‖) := by
        apply mul_le_mul_of_nonneg_left _ hKη
        nlinarith
      have h6 : ((K : ℝ) * (1 / (2 * K * (L + 1)))) * ((L + 1) * ‖s‖) = ‖s‖ / 2 := by
        calc _ = ((K : ℝ) * (1 / (2 * K * (L + 1))) * (L + 1)) * ‖s‖ := by ring
          _ = ‖s‖ / 2 := by rw [hη]; ring
      linarith
    have h7 := hK' s
    have h2' : ‖tmap140228 m n x ys s‖ ≤ ‖tmap140228 m n x y s‖ +
        (1 / (2 * K * (L + 1))) * (L * ‖s‖) := by linarith
    have h8 : (K : ℝ) * ‖tmap140228 m n x ys s‖ ≤ K * (‖tmap140228 m n x y s‖ +
        (1 / (2 * K * (L + 1))) * (L * ‖s‖)) :=
      mul_le_mul_of_nonneg_left h2' hKr.le
    nlinarith
  have hinj : Function.Injective (tmap140228 m n x y) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have := hlow s
    rw [hs] at this
    simpa using this
  have hrank : Module.finrank ℝ ((Fin (m + 1) → ℝ) × (Fin n → ℝ)) =
      Module.finrank ℝ (Fin (m + n + 1) → ℝ) := by
    simp [Module.finrank_prod]
    omega
  have hsurj : Function.Surjective (tmap140228 m n x y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := hsurj y
    exact ⟨s, hs, fun s' hs' => hinj (hs'.trans hs.symm)⟩
  · intro s hs
    have hdiff : tmap140228 m n x y (s - s0) = (y - ys) * (1 + bmap140228 m n x s0) := by
      rw [map_sub, hs, tmap_diff140228 m n x y ys s0, hs0]
      ring
    have h1 : ‖(1 : Fin (m + n + 1) → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro k
      simp
    have h2 : ‖(y - ys) * (1 + bmap140228 m n x s0)‖ ≤ ‖y - ys‖ * (1 + L * ‖s0‖) := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_add_le _ _).trans (add_le_add h1 (hB s0))
    have h3 := hlow (s - s0)
    rw [hdiff] at h3
    have h4 : 2 * (K : ℝ) * ‖(y - ys) * (1 + bmap140228 m n x s0)‖ ≤
        2 * K * (‖y - ys‖ * (1 + L * ‖s0‖)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith

lemma kernel140228 (m n : ℕ) (P Q : Polynomial ℝ) (hP : P.natDegree ≤ m) (hQ : Q.natDegree = n)
    (hQ0 : Q.coeff 0 = 1) (hcop : IsCoprime P Q)
    (hQpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, Q.eval t ≠ 0)
    (x : Fin (m + n + 1) → ℝ) (hx : Function.Injective x) (hx01 : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    LinearMap.ker (tmap140228 m n x (fun k => P.eval (x k) / Q.eval (x k))) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro s hs
  set Pt : Polynomial ℝ := ∑ i : Fin (m + 1), Polynomial.C (s.1 i) * Polynomial.X ^ i.val with hPt
  set Qt : Polynomial ℝ :=
    ∑ j : Fin n, Polynomial.C (s.2 j) * Polynomial.X ^ (j.val + 1) with hQt
  have hPtd : Pt.natDegree ≤ m := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    have := i.2
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hQtd : Qt.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    have := j.2
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hPe : ∀ t : ℝ, Pt.eval t = ∑ i : Fin (m + 1), s.1 i * t ^ i.val := by
    intro t
    simp [hPt, Polynomial.eval_finsetSum]
  have hQe : ∀ t : ℝ, Qt.eval t = ∑ j : Fin n, s.2 j * t ^ (j.val + 1) := by
    intro t
    simp [hQt, Polynomial.eval_finsetSum]
  have hPc : ∀ i : Fin (m + 1), Pt.coeff i.val = s.1 i := by
    intro i
    simp [hPt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Fin.val_inj]
  have hQc : ∀ j : Fin n, Qt.coeff (j.val + 1) = s.2 j := by
    intro j
    simp [hQt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Fin.val_inj]
  have hQc0 : Qt.coeff 0 = 0 := by
    simp [hQt, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  have hQne : Q ≠ 0 := by
    intro h
    rw [h] at hQ0
    simp at hQ0
  -- the key polynomial identity
  have hR : Pt * Q - P * Qt = 0 := by
    by_contra hne
    have hdeg : (Pt * Q - P * Qt).natDegree ≤ m + n := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by omega)
      · exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hsub : (Finset.univ.image x).val ⊆ (Pt * Q - P * Qt).roots := by
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨k, _, rfl⟩ := hz
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_mul]
      have h1 := congrFun hs k
      rw [tmap_apply140228, ← hPe, ← hQe] at h1
      have h2 := hQpos (x k) (hx01 k)
      simp only [Pi.zero_apply] at h1
      have h3 : Pt.eval (x k) = P.eval (x k) / Q.eval (x k) * Qt.eval (x k) := by linarith
      rw [h3]
      field_simp
      ring
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hdvd : Q ∣ Qt := by
    have h1 : Q ∣ P * Qt := ⟨Pt, by rw [← sub_eq_zero.mp hR]; ring⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hQt0 : Qt = 0 := by
    by_contra hne
    obtain ⟨R, hRe⟩ := hdvd
    have hRne : R ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hRe)
    have hd := Polynomial.natDegree_mul hQne hRne
    rw [← hRe] at hd
    have hR0 : R.natDegree = 0 := by omega
    have hc : R.coeff 0 = 0 := by
      have := congrArg (fun p => Polynomial.coeff p 0) hRe
      simp only [Polynomial.mul_coeff_zero, hQ0, one_mul] at this
      rw [hQc0] at this
      exact this.symm
    exact hRne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hR0, hc]; simp)
  have hPt0 : Pt = 0 := by
    rw [hQt0, mul_zero, sub_zero] at hR
    exact (mul_eq_zero.mp hR).resolve_right hQne
  ext
  · rename_i i
    rw [← hPc i, hPt0]
    simp
  · rename_i j
    rw [← hQc j, hQt0]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_140228.main := by
  intro m n P Q hP hQ hQ0 hcop hQpos x hx hx01
  have hker := kernel140228 m n P Q hP hQ hQ0 hcop hQpos x hx hx01
  set ys : Fin (m + n + 1) → ℝ := fun k => P.eval (x k) / Q.eval (x k) with hys
  set s0 : (Fin (m + 1) → ℝ) × (Fin n → ℝ) :=
    (fun i => P.coeff i.val, fun j => Q.coeff (j.val + 1)) with hs0def
  have hs0 : tmap140228 m n x ys s0 = ys := by
    ext k
    rw [tmap_apply140228]
    have hPe : P.eval (x k) = ∑ i : Fin (m + 1), P.coeff i.val * x k ^ i.val := by
      rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by omega)]
      exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * x k ^ i) (m + 1)).symm
    have hQe : Q.eval (x k) = 1 + ∑ j : Fin n, Q.coeff (j.val + 1) * x k ^ (j.val + 1) := by
      rw [Polynomial.eval_eq_sum_range' (n := n + 1) (by omega), Finset.sum_range_succ',
        Fin.sum_univ_eq_sum_range (fun j => Q.coeff (j + 1) * x k ^ (j + 1)) n]
      simp [hQ0, add_comm]
    have hne := hQpos (x k) (hx01 k)
    have hmul : ys k * Q.eval (x k) = P.eval (x k) := by
      simp only [hys]
      field_simp
    show ∑ i : Fin (m + 1), P.coeff i.val * x k ^ i.val
      - ys k * ∑ j : Fin n, Q.coeff (j.val + 1) * x k ^ (j.val + 1) = ys k
    rw [← hPe]
    have : ∑ j : Fin n, Q.coeff (j.val + 1) * x k ^ (j.val + 1) = Q.eval (x k) - 1 := by
      rw [hQe]; ring
    rw [this]
    linear_combination (-1 : ℝ) * hmul
  obtain ⟨C, hC, η, hη, hmain⟩ := perturb140228 m n x ys hker s0 hs0
  refine ⟨C, hC, η, hη, ?_⟩
  intro g δ hδ0 hδε hg
  set y : Fin (m + n + 1) → ℝ := fun k => g (x k) with hy
  have hyd : ‖y - ys‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ0]
    intro k
    have := hg (x k) (hx01 k)
    simp only [Pi.sub_apply, hy, hys, Real.norm_eq_abs]
    rw [abs_sub_comm]
    exact this
  obtain ⟨hex, herr⟩ := hmain y (hyd.trans hδε)
  have hequiv : ∀ s : (Fin (m + 1) → ℝ) × (Fin n → ℝ),
      (∀ k : Fin (m + n + 1), g (x k) * (1 + ∑ j : Fin n, s.2 j * x k ^ (j.val + 1)) =
        ∑ i : Fin (m + 1), s.1 i * x k ^ i.val) ↔ tmap140228 m n x y s = y := by
    intro s
    constructor
    · intro h
      ext k
      rw [tmap_apply140228]
      have := h k
      simp only [hy]
      linear_combination (-1 : ℝ) * this
    · intro h k
      have := congrFun h k
      rw [tmap_apply140228] at this
      simp only [hy] at this
      linear_combination (-1 : ℝ) * this
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, huniq⟩ := hex
    exact ⟨s, (hequiv s).mpr hs, fun s' h' => huniq s' ((hequiv s').mp h')⟩
  · intro s hs
    have h1 := herr s ((hequiv s).mp hs)
    have h2 : ‖s - s0‖ ≤ C * δ := h1.trans (mul_le_mul_of_nonneg_left hyd hC.le)
    have h3 : ‖(s - s0).1‖ ≤ ‖s - s0‖ := norm_fst_le _
    have h4 : ‖(s - s0).2‖ ≤ ‖s - s0‖ := norm_snd_le _
    constructor
    · intro i
      have h5 : ‖(s - s0).1 i‖ ≤ ‖(s - s0).1‖ := norm_le_pi_norm _ i
      have : |P.coeff i.val - s.1 i| = ‖(s - s0).1 i‖ := by
        rw [Real.norm_eq_abs, abs_sub_comm]
        rfl
      rw [this]
      linarith
    · intro j
      have h5 : ‖(s - s0).2 j‖ ≤ ‖(s - s0).2‖ := norm_le_pi_norm _ j
      have : |Q.coeff (j.val + 1) - s.2 j| = ‖(s - s0).2 j‖ := by
        rw [Real.norm_eq_abs, abs_sub_comm]
        rfl
      rw [this]
      linarith
