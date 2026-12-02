import OMAStatements.S_mo_224007

open OMA.S_mo_224007

private def Q0 : QuadraticForm ℤ (Fin 2 → ℤ) :=
  QuadraticMap.sq.comp (LinearMap.proj (0 : Fin 2)) -
    QuadraticMap.sq.comp (LinearMap.proj (1 : Fin 2))

private lemma Q0_apply (x : Fin 2 → ℤ) : Q0 x = x 0 ^ 2 - x 1 ^ 2 := by
  simp [Q0, QuadraticMap.sq, sq]

private lemma Q0_nondeg :
    (Matrix.of fun i j : Fin 2 =>
      QuadraticMap.polar Q0 (Pi.single i 1) (Pi.single j 1)).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [QuadraticMap.polar, Q0_apply]

private lemma Q0_local (M : ℕ) (hM : 0 < M) :
    ∃ x : Fin 2 → ℤ,
      (∀ i : Fin 2, (15 : ℤ) ∣ (x i - ![1, 4] i)) ∧ (M : ℤ) ∣ Q0 x := by
  set k : ℕ := M.factorization 5
  set q : ℕ := M / 5 ^ k
  have h5k_dvd : 5 ^ k ∣ M := Nat.ordProj_dvd M 5
  have hM_eq : 5 ^ k * q = M := Nat.mul_div_cancel' h5k_dvd
  have h5_not_dvd_q : ¬ 5 ∣ q := by
    intro h5q
    have hdvd : 5 ^ (k + 1) ∣ M := by
      rcases h5q with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      calc
        M = 5 ^ k * q := hM_eq.symm
        _ = 5 ^ k * (5 * r) := by rw [hr]
        _ = 5 ^ (k + 1) * r := by rw [pow_succ]; ring
    have hle : k + 1 ≤ k := by
      have hp : Nat.Prime 5 := by decide
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hM)).mp hdvd
    omega
  set B : ℕ := 5 * 5 ^ k
  set A : ℕ := 3 * q
  have h5_dvd_B : (5 : ℤ) ∣ (B : ℤ) := by
    exact_mod_cast dvd_mul_right 5 (5 ^ k)
  have h3_dvd_A : (3 : ℤ) ∣ (A : ℤ) := by
    exact_mod_cast dvd_mul_right 3 q
  have hcop_5_A : Nat.Coprime 5 A := by
    have h1 : Nat.Coprime 5 3 := by decide
    have h2 : Nat.Coprime 5 q := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5_not_dvd_q
    exact h1.mul_right h2
  have hcop_B_A : Nat.Coprime B A := by
    have hB : B = 5 ^ (k + 1) := by simp [B, pow_succ']
    rw [hB]
    exact hcop_5_A.pow_left _
  have hcop_AB : Nat.Coprime A B := hcop_B_A.symm
  have hbez : (1 : ℤ) = (A : ℤ) * Nat.gcdA A B + (B : ℤ) * Nat.gcdB A B := by
    have h := Nat.gcd_eq_gcd_ab A B
    rw [hcop_AB.gcd_eq_one] at h
    exact_mod_cast h
  set v : ℤ := (B : ℤ) * Nat.gcdB A B - (A : ℤ) * Nat.gcdA A B
  have hA_sub : (A : ℤ) ∣ (1 - v) := by
    refine ⟨2 * Nat.gcdA A B, ?_⟩
    linarith [hbez]
  have hB_add : (B : ℤ) ∣ (1 + v) := by
    refine ⟨2 * Nat.gcdB A B, ?_⟩
    linarith [hbez]
  refine ⟨![1, v], ?_, ?_⟩
  · intro i
    fin_cases i
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have h3 : (3 : ℤ) ∣ (v - 4) := by
        have h3_1v : (3 : ℤ) ∣ (1 - v) := dvd_trans h3_dvd_A hA_sub
        obtain ⟨r, hr⟩ := h3_1v
        exact ⟨-(r + 1), by linarith⟩
      have h5 : (5 : ℤ) ∣ (v - 4) := by
        have h5_1v : (5 : ℤ) ∣ (1 + v) := dvd_trans h5_dvd_B hB_add
        obtain ⟨r, hr⟩ := h5_1v
        exact ⟨r - 1, by linarith⟩
      have hcop35 : IsCoprime (3 : ℤ) (5 : ℤ) := ⟨2, -1, by norm_num⟩
      simpa using hcop35.mul_dvd h3 h5
  · rw [Q0_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hAB_dvd : ((A * B : ℕ) : ℤ) ∣ (1 ^ 2 - v ^ 2) := by
      have hmul : (A : ℤ) * (B : ℤ) ∣ (1 - v) * (1 + v) := mul_dvd_mul hA_sub hB_add
      have heq : (1 - v) * (1 + v) = 1 ^ 2 - v ^ 2 := by ring
      rw [heq] at hmul
      exact_mod_cast hmul
    have hM_dvd_AB : (M : ℤ) ∣ ((A * B : ℕ) : ℤ) := by
      have hnat : M ∣ A * B := by
        refine ⟨15, ?_⟩
        calc
          A * B = (3 * q) * (5 * 5 ^ k) := rfl
          _ = (5 ^ k * q) * 15 := by ring
          _ = M * 15 := by rw [hM_eq]
      exact_mod_cast hnat
    exact dvd_trans hM_dvd_AB hAB_dvd

private lemma Q0_cong_empty (T : ℝ) :
    quadZerosCong 2 Q0 T 15 ![1, 4] = ∅ := by
  ext x
  simp only [quadZerosCong, quadZeros, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, hQ⟩, hcong⟩
  rw [Q0_apply] at hQ
  have hsq : (x 0 - x 1) * (x 0 + x 1) = 0 := by linarith
  have h0 : (15 : ℤ) ∣ (x 0 - 1) := by simpa using hcong 0
  have h1 : (15 : ℤ) ∣ (x 1 - 4) := by simpa using hcong 1
  rcases mul_eq_zero.mp hsq with hsub | hadd
  · have hxeq : x 0 = x 1 := by linarith
    rw [hxeq] at h0
    have h3 : (15 : ℤ) ∣ (3 : ℤ) := by
      have hd := dvd_sub h0 h1
      have : (x 1 - 1) - (x 1 - 4) = 3 := by ring
      rwa [this] at hd
    norm_num at h3
  · have hxeq : x 0 = -x 1 := by linarith
    rw [hxeq] at h0
    have h5 : (15 : ℤ) ∣ (-5 : ℤ) := by
      have hd := dvd_add h0 h1
      have : (-x 1 - 1) + (x 1 - 4) = -5 := by ring
      rwa [this] at hd
    norm_num at h5

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224007.main) := by
  intro hmain
  have hpos := hmain 2 Q0 Q0_nondeg
    ⟨![1, 0], by simp [Q0_apply]⟩
    ⟨![0, 1], by simp [Q0_apply]⟩
    ⟨![1, 1], by intro h; have := congr_fun h 0; norm_num at this, by simp [Q0_apply]⟩
    15 (by norm_num) ![1, 4] Q0_local
  have hfun :
      (fun T : ℝ =>
        ((quadZerosCong 2 Q0 T 15 ![1, 4]).ncard : ℝ) / ((quadZeros 2 Q0 T).ncard : ℝ)) =
      fun _ : ℝ => (0 : ℝ) := by
    funext T
    rw [Q0_cong_empty T, Set.ncard_empty]
    simp
  rw [hfun] at hpos
  have hlim : Filter.liminf (fun _ : ℝ => (0 : ℝ)) Filter.atTop = (0 : ℝ) := by
    exact Filter.liminf_const (0 : ℝ)
  linarith
