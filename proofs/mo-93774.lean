import OMAStatements.S_mo_93774

open Matrix

noncomputable def φa (x : ℝ) : ℝ := Real.sqrt ((1 + x) / 2)
noncomputable def φg (x : ℝ) : ℝ := if φa x = 0 then 0 else 1 / (2 * φa x)
noncomputable def φp (x : ℝ) : ℝ := if φa x = 0 then 1 else 0

lemma φa_sq (x : ℝ) (hx : x ^ 2 ≤ 1) : φa x * φa x = (1 + x) / 2 := by
  unfold φa
  apply Real.mul_self_sqrt
  nlinarith

lemma φa_zero (x : ℝ) (hx : x ^ 2 ≤ 1) (h : φa x = 0) : x = -1 := by
  have := φa_sq x hx
  rw [h] at this
  nlinarith

lemma φ_ag (x : ℝ) : φa x * φg x = (1 - φp x) / 2 := by
  unfold φg φp
  by_cases h : φa x = 0
  · simp [h]
  · simp only [h, if_false]; field_simp; ring

lemma φ_ap (x : ℝ) : φa x * φp x = 0 := by
  unfold φp; by_cases h : φa x = 0 <;> simp [h]

lemma φ_gp (x : ℝ) : φg x * φp x = 0 := by
  unfold φg φp; by_cases h : φa x = 0 <;> simp [h]

lemma φ_pp (x : ℝ) : φp x * φp x = φp x := by
  unfold φp; by_cases h : φa x = 0 <;> simp [h]

lemma φ_px (x : ℝ) (hx : x ^ 2 ≤ 1) : φp x * x = - φp x := by
  unfold φp; by_cases h : φa x = 0
  · simp [h, φa_zero x hx h]
  · simp [h]

lemma φ_g2 (x : ℝ) (hx : x ^ 2 ≤ 1) :
    (1 - x * x) * (φg x * φg x) = (1 - x) / 2 * (1 - φp x) := by
  by_cases h : φa x = 0
  · have := φa_zero x hx h
    have hg : φg x = 0 := by simp [φg, h]
    have hp : φp x = 1 := by simp [φp, h]
    rw [hg, hp]; ring
  · have h2 := φa_sq x hx
    have hg : φg x = 1 / (2 * φa x) := by simp [φg, h]
    have hp : φp x = 0 := by simp [φp, h]
    rw [hg, hp]
    generalize φa x = a at *
    have hx' : x = 2 * (a * a) - 1 := by linarith
    subst hx'
    field_simp
    ring

lemma dadd {n : ℕ} (f g : Fin n → ℝ) :
    diagonal f + diagonal g = diagonal (fun i => f i + g i) := by
  ext i j; by_cases h : i = j <;> simp [diagonal_apply, h]

lemma dsub {n : ℕ} (f g : Fin n → ℝ) :
    diagonal f - diagonal g = diagonal (fun i => f i - g i) := by
  ext i j; by_cases h : i = j <;> simp [diagonal_apply, h]

lemma diag_case (n : ℕ) (d : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : Tᵀ = T) (hc : T * diagonal d = diagonal d * T)
    (hs : diagonal d * diagonal d + T * T = 1) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, Aᵀ = A ∧ Bᵀ = B ∧ A * B = B * A ∧
      A * A - B * B = diagonal d ∧ A * B + B * A = T ∧ A * A + B * B = 1 := by
  have hTs : ∀ i j, T j i = T i j := fun i j => by
    have := congrFun (congrFun hT i) j
    simpa [transpose_apply] using this
  have hrow : ∀ i, d i * d i + ∑ k, T i k * T i k = 1 := by
    intro i
    have := congrFun (congrFun hs i) i
    simp only [mul_apply, diagonal_apply, one_apply] at this
    simpa [Finset.sum_ite_eq, hTs, Matrix.add_apply, mul_apply] using this
  have hd : ∀ i, d i ^ 2 ≤ 1 := by
    intro i
    have h1 := hrow i
    have h2 : 0 ≤ ∑ k, T i k * T i k := Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    nlinarith
  have hcomm : ∀ (φ : ℝ → ℝ), T * diagonal (fun i => φ (d i)) = diagonal (fun i => φ (d i)) * T := by
    intro φ
    ext i j
    simp only [mul_diagonal, diagonal_mul]
    by_cases h : d i = d j
    · rw [h]; ring
    · have := congrFun (congrFun hc i) j
      simp only [mul_diagonal, diagonal_mul] at this
      have : T i j = 0 := by
        have h3 : T i j * (d j - d i) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact h4
        · exact absurd (by linarith) h
      simp [this]
  have hTP : T * diagonal (fun i => φp (d i)) = 0 := by
    ext i j
    simp only [mul_diagonal, Matrix.zero_apply]
    by_cases h : φp (d j) = 0
    · simp [h]
    · have hz : φa (d j) = 0 := by
        by_contra hne; exact h (by simp [φp, hne])
      have hdj := φa_zero _ (hd j) hz
      have h1 := hrow j
      have hk : ∀ k, T j k * T j k = 0 := by
        have h2 : ∀ k ∈ Finset.univ, 0 ≤ T j k * T j k := fun k _ => mul_self_nonneg _
        have h3 : ∑ k, T j k * T j k = 0 := by rw [hdj] at h1; linarith
        exact fun k => (Finset.sum_eq_zero_iff_of_nonneg h2).mp h3 k (Finset.mem_univ k)
      have : T j i = 0 := mul_self_eq_zero.mp (hk i)
      rw [hTs] at this
      simp [this]
  have hPT : diagonal (fun i => φp (d i)) * T = 0 := by
    rw [← hcomm]; exact hTP
  set A : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => φa (d i)) with hA
  set G : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => φg (d i)) with hG
  set P : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => φp (d i)) with hP
  have hTA : T * A = A * T := hcomm φa
  have hTG : T * G = G * T := hcomm φg
  have hAA : A * A = diagonal (fun i => (1 + d i) / 2) := by
    rw [hA, diagonal_mul_diagonal]; congr 1; ext i; exact φa_sq _ (hd i)
  have hAG : A * G = diagonal (fun i => (1 - φp (d i)) / 2) := by
    rw [hA, hG, diagonal_mul_diagonal]; congr 1; ext i; exact φ_ag _
  have hAP : A * P = 0 := by
    rw [hA, hP, diagonal_mul_diagonal]
    have : (fun i => φa (d i) * φp (d i)) = 0 := by ext i; exact φ_ap _
    rw [this]; simp
  have hGP : G * P = 0 := by
    rw [hG, hP, diagonal_mul_diagonal]
    have : (fun i => φg (d i) * φg (d i) * 0 + φg (d i) * φp (d i)) = 0 := by
      ext i; simp [φ_gp]
    simp only [φ_gp]; simp
  have hPG : P * G = 0 := by
    rw [hP, hG, diagonal_mul_diagonal]
    have : (fun i => φp (d i) * φg (d i)) = 0 := by ext i; rw [mul_comm]; exact φ_gp _
    rw [this]; simp
  have hPA : P * A = 0 := by
    rw [hP, hA, diagonal_mul_diagonal]
    have : (fun i => φp (d i) * φa (d i)) = 0 := by ext i; rw [mul_comm]; exact φ_ap _
    rw [this]; simp
  have hPP : P * P = P := by
    rw [hP, diagonal_mul_diagonal]; congr 1; ext i; exact φ_pp _
  have hTT : T * T = diagonal (fun i => 1 - d i * d i) := by
    have : T * T = 1 - diagonal d * diagonal d := by rw [← hs]; abel
    rw [this, diagonal_mul_diagonal]
    ext i j; by_cases h : i = j <;> simp [diagonal_apply, one_apply, h]
  have hGG : T * T * (G * G) = diagonal (fun i => (1 - d i) / 2 * (1 - φp (d i))) := by
    rw [hTT, hG, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i
    exact φ_g2 _ (hd i)
  have hAGc : A * G = G * A := by
    rw [hA, hG, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; ring
  have hcTG : Commute G T := hTG.symm
  set B : Matrix (Fin n) (Fin n) ℝ := T * G + P with hB
  have hBB : B * B = diagonal (fun i => (1 - d i) / 2) := by
    have e1 : B * B = (T * T) * (G * G) + T * (G * P) + (P * T) * G + P * P := by
      rw [hB, add_mul, mul_add, mul_add, hcTG.mul_mul_mul_comm T G]
      simp only [mul_assoc]
      abel
    rw [e1, hGG, hGP, hPT, hPP, mul_zero, zero_mul, add_zero, add_zero, hP,
      dadd]
    congr 1; ext i
    have h1 := φ_px _ (hd i)
    show (1 - d i) / 2 * (1 - φp (d i)) + φp (d i) = (1 - d i) / 2
    nlinarith
  have e1 : A * B = T * (A * G) := by
    rw [hB, mul_add, hAP, add_zero, ← mul_assoc, ← hTA, mul_assoc]
  have e2 : B * A = T * (A * G) := by
    rw [hB, add_mul, hPA, add_zero, mul_assoc, ← hAGc]
  have hsum : A * G + A * G = 1 - P := by
    rw [hAG, dadd, hP, ← diagonal_one, dsub]
    congr 1; ext i; ring
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA, diagonal_transpose]
  · rw [hB, transpose_add, transpose_mul, hG, hP, diagonal_transpose, diagonal_transpose, hT, ← hG, ← hTG]
  · rw [e1, e2]
  · rw [hAA, hBB, dsub]; congr 1; ext i; show (1 + d i) / 2 - (1 - d i) / 2 = d i; ring
  · rw [e1, e2, ← mul_add, hsum, mul_sub, mul_one, hTP, sub_zero]
  · rw [hAA, hBB, dadd, ← diagonal_one]; congr 1; ext i
    show (1 + d i) / 2 + (1 - d i) / 2 = 1; ring

lemma real_spectral (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = X) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      X = Q * diagonal d * Qᵀ := by
  have hH : X.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hX
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), hH.eigenvalues, ?_, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

lemma qmul {n : ℕ} (Q M N : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) :
    (Q * M * Qᵀ) * (Q * N * Qᵀ) = Q * (M * N) * Qᵀ := by
  calc (Q * M * Qᵀ) * (Q * N * Qᵀ) = Q * M * (Qᵀ * Q) * N * Qᵀ := by simp only [mul_assoc]
    _ = Q * (M * N) * Qᵀ := by rw [hQ]; simp only [mul_assoc, mul_one]

lemma real_case (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (hXY : X * Y = Y * X) (hs : X * X + Y * Y = 1) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, Aᵀ = A ∧ Bᵀ = B ∧ A * B = B * A ∧
      A * A - B * B = X ∧ A * B + B * A = Y ∧ A * A + B * B = 1 := by
  obtain ⟨Q, d, hQ1, hQ2, hXd⟩ := real_spectral n X hX
  have hD : diagonal d = Qᵀ * X * Q := by
    rw [hXd]; calc diagonal d = (Qᵀ * Q) * diagonal d * (Qᵀ * Q) := by rw [hQ1]; simp
      _ = _ := by simp only [mul_assoc]
  have hTT : (Qᵀ * Y * Q)ᵀ = Qᵀ * Y * Q := by
    simp [transpose_mul, hY, mul_assoc]
  have hc : (Qᵀ * Y * Q) * diagonal d = diagonal d * (Qᵀ * Y * Q) := by
    rw [hD]
    calc Qᵀ * Y * Q * (Qᵀ * X * Q) = Qᵀ * (Y * (Q * Qᵀ) * X) * Q := by simp only [mul_assoc]
      _ = Qᵀ * (X * (Q * Qᵀ) * Y) * Q := by rw [hQ2]; simp only [mul_one, hXY.symm]
      _ = _ := by simp only [mul_assoc]
  have hs' : diagonal d * diagonal d + (Qᵀ * Y * Q) * (Qᵀ * Y * Q) = 1 := by
    rw [hD]
    calc Qᵀ * X * Q * (Qᵀ * X * Q) + Qᵀ * Y * Q * (Qᵀ * Y * Q)
        = Qᵀ * ((X * (Q * Qᵀ) * X) + (Y * (Q * Qᵀ) * Y)) * Q := by
          simp only [mul_assoc, mul_add, add_mul]
      _ = 1 := by rw [hQ2]; simp only [mul_one, hs]; simp [hQ1]
  obtain ⟨A, B, hA, hB, hAB, h1, h2, h3⟩ := diag_case n d _ hTT hc hs'
  have hX' : X = Q * diagonal d * Qᵀ := hXd
  have hY' : Y = Q * (Qᵀ * Y * Q) * Qᵀ := by
    calc Y = (Q * Qᵀ) * Y * (Q * Qᵀ) := by rw [hQ2]; simp
      _ = _ := by simp only [mul_assoc]
  have hI : (1 : Matrix (Fin n) (Fin n) ℝ) = Q * 1 * Qᵀ := by simp [hQ2]
  refine ⟨Q * A * Qᵀ, Q * B * Qᵀ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [transpose_mul, hA, mul_assoc]
  · simp [transpose_mul, hB, mul_assoc]
  · rw [qmul Q _ _ hQ1, qmul Q _ _ hQ1, hAB]
  · rw [qmul Q _ _ hQ1, qmul Q _ _ hQ1, ← sub_mul, ← mul_sub, h1, ← hX']
  · rw [qmul Q _ _ hQ1, qmul Q _ _ hQ1, ← add_mul, ← mul_add, h2, ← hY']
  · rw [qmul Q _ _ hQ1, qmul Q _ _ hQ1, ← add_mul, ← mul_add, h3, ← hI]

lemma main_core (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, Kᵀ * K = 1 ∧
      (K.map (algebraMap ℝ ℂ) * U)ᵀ = K.map (algebraMap ℝ ℂ) * U := by
  set f : ℝ →+* ℂ := algebraMap ℝ ℂ with hf
  have hfinj : Function.Injective f := Complex.ofReal_injective
  set W : Matrix (Fin n) (Fin n) ℂ := Uᵀ * U with hW
  set Ub : Matrix (Fin n) (Fin n) ℂ := (Uᴴ)ᵀ with hUb
  have hUbU : Uᵀ * Ub = 1 := by
    rw [hUb, ← transpose_mul, hU2, transpose_one]
  have hUbU' : Ub * Uᵀ = 1 := mul_eq_one_comm.mp hUbU
  have hWs : Wᵀ = W := by simp [hW, transpose_mul]
  have hWh : Wᴴ = Uᴴ * Ub := by
    rw [hW, conjTranspose_mul]
    congr 1
  have hWWh : W * Wᴴ = 1 := by
    rw [hWh, hW]
    calc Uᵀ * U * (Uᴴ * Ub) = Uᵀ * (U * Uᴴ) * Ub := by simp only [mul_assoc]
      _ = 1 := by rw [hU1, mul_one, hUbU]
  set X : Matrix (Fin n) (Fin n) ℝ := W.map Complex.re with hXdef
  set Y : Matrix (Fin n) (Fin n) ℝ := W.map Complex.im with hYdef
  have hWXY : W = X.map f + Complex.I • Y.map f := by
    ext i j
    simp [hXdef, hYdef, hf, Matrix.add_apply, Matrix.smul_apply, Complex.ext_iff]
  have hWhXY : Wᴴ = X.map f - Complex.I • Y.map f := by
    ext i j
    have : W j i = W i j := by
      have := congrFun (congrFun hWs i) j
      simpa [transpose_apply] using this
    simp [conjTranspose_apply, this, hXdef, hYdef, hf, Matrix.sub_apply, Matrix.smul_apply, Complex.ext_iff]
  have hXs : Xᵀ = X := by
    ext i j
    have := congrFun (congrFun hWs i) j
    simp [hXdef, transpose_apply] at this ⊢
    rw [this]
  have hYs : Yᵀ = Y := by
    ext i j
    have := congrFun (congrFun hWs i) j
    simp [hYdef, transpose_apply] at this ⊢
    rw [this]
  have hmA : ∀ M N : Matrix (Fin n) (Fin n) ℝ, (M + N).map f = M.map f + N.map f := by
    intro M N; ext i j; simp
  have hmS : ∀ M N : Matrix (Fin n) (Fin n) ℝ, (M - N).map f = M.map f - N.map f := by
    intro M N; ext i j; simp
  have hE : (X * X + Y * Y).map f + Complex.I • (Y * X - X * Y).map f = 1 := by
    have := hWWh
    rw [hWhXY, hWXY] at this
    rw [← this]
    simp only [hmA, hmS, Matrix.map_mul]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_smul, one_smul, smul_sub, sub_smul]
    match_scalars <;> simp [Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq]
  have hXX : X * X + Y * Y = 1 := by
    ext i j
    have := congrFun (congrFun hE i) j
    have h2 := congrArg Complex.re this
    by_cases h : i = j
    · subst h; simpa [hf, Matrix.add_apply, Matrix.smul_apply] using h2
    · simpa [hf, Matrix.add_apply, Matrix.smul_apply, h, one_apply] using h2
  have hXYc : X * Y = Y * X := by
    ext i j
    have := congrFun (congrFun hE i) j
    have h2 := congrArg Complex.im this
    by_cases h : i = j
    · subst h; simp [hf, Matrix.add_apply, Matrix.smul_apply] at h2; linarith
    · simp [hf, Matrix.add_apply, Matrix.smul_apply, h, one_apply] at h2; linarith
  obtain ⟨A, B, hA, hB, hAB, h1, h2, h3⟩ := real_case n X Y hXs hYs hXYc hXX
  set V : Matrix (Fin n) (Fin n) ℂ := A.map f + Complex.I • B.map f with hV
  have hA' : ∀ i j, A j i = A i j := fun i j => by
    simpa [transpose_apply] using congrFun (congrFun hA i) j
  have hB' : ∀ i j, B j i = B i j := fun i j => by
    simpa [transpose_apply] using congrFun (congrFun hB i) j
  have hVs : Vᵀ = V := by
    ext i j
    simp [hV, Matrix.add_apply, Matrix.smul_apply, transpose_apply, hA' i j, hB' i j]
  have hVV : V * V = W := by
    rw [hWXY, ← h1, ← h2]
    simp only [hV, hmA, hmS, Matrix.map_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_smul, Complex.I_mul_I]
    match_scalars <;> simp [Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq]
  have hVh : Vᴴ = A.map f - Complex.I • B.map f := by
    ext i j
    simp [hV, conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      hA' i j, hB' i j, hf, Complex.ext_iff]
  have hVVh : V * Vᴴ = 1 := by
    rw [hVh, hV]
    have e : (A * A + B * B).map f + Complex.I • (B * A - A * B).map f = 1 := by
      rw [h3, hAB, sub_self]; simp
    rw [← e]
    simp only [hmA, hmS, Matrix.map_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_smul, Complex.I_mul_I]
    match_scalars <;> simp [Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq]
  have hVhV : Vᴴ * V = 1 := mul_eq_one_comm.mp hVVh
  set K : Matrix (Fin n) (Fin n) ℂ := V * Uᴴ with hK
  have hKt : Kᵀ = Ub * V := by rw [hK, transpose_mul, hVs]
  have hKtK : Kᵀ * K = 1 := by
    rw [hKt, hK]
    calc Ub * V * (V * Uᴴ) = Ub * (V * V) * Uᴴ := by simp only [mul_assoc]
      _ = 1 := by
        rw [hVV, hW]
        calc Ub * (Uᵀ * U) * Uᴴ = (Ub * Uᵀ) * (U * Uᴴ) := by simp only [mul_assoc]
          _ = 1 := by rw [hUbU', hU1, mul_one]
  have hKhK : Kᴴ * K = 1 := by
    rw [hK, conjTranspose_mul, conjTranspose_conjTranspose]
    calc U * Vᴴ * (V * Uᴴ) = U * (Vᴴ * V) * Uᴴ := by simp only [mul_assoc]
      _ = 1 := by rw [hVhV, mul_one, hU1]
  have hKKh : K * Kᴴ = 1 := mul_eq_one_comm.mp hKhK
  have hKtH : Kᵀ = Kᴴ := by
    calc Kᵀ = Kᵀ * (K * Kᴴ) := by rw [hKKh, mul_one]
      _ = (Kᵀ * K) * Kᴴ := (mul_assoc _ _ _).symm
      _ = Kᴴ := by rw [hKtK, one_mul]
  have hKr : (K.map Complex.re).map f = K := by
    ext i j
    have h := congrFun (congrFun hKtH j) i
    simp only [transpose_apply, conjTranspose_apply] at h
    have him : (K i j).im = 0 := by
      have := congrArg Complex.im h
      simp at this
      linarith
    simp [hf, Complex.ext_iff, him]
  refine ⟨K.map Complex.re, ?_, ?_⟩
  · have key : ((K.map Complex.re)ᵀ * K.map Complex.re).map f = (1 : Matrix (Fin n) (Fin n) ℝ).map f := by
      rw [Matrix.map_mul, Matrix.transpose_map, hKr, hKtK]
      exact (Matrix.map_one f (map_zero f) (map_one f)).symm
    exact Matrix.map_injective hfinj key
  · show ((K.map Complex.re).map f * U)ᵀ = (K.map Complex.re).map f * U
    rw [hKr, hK, mul_assoc, hU2, mul_one, hVs]

theorem OMA.solution : type_of% @OMA.S_mo_93774.main := by
  intro n U hU
  have h1 : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have h2 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  exact main_core n U h1 h2
