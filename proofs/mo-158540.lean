import OMAStatements.S_mo_158540

open OMA.S_mo_158540

private def Ω : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

private def J : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  prod3 Ω Ω Ω

private lemma prod3_mul {d₁ d₂ d₃ : ℕ}
    (A₁ B₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (A₂ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (A₃ B₃ : Matrix (Fin d₃) (Fin d₃) ℂ) :
    prod3 A₁ A₂ A₃ * prod3 B₁ B₂ B₃ = prod3 (A₁ * B₁) (A₂ * B₂) (A₃ * B₃) := by
  ext x y
  calc (prod3 A₁ A₂ A₃ * prod3 B₁ B₂ B₃) x y
      = ∑ z₁ : Fin d₁, ∑ z₂ : Fin d₂, ∑ z₃ : Fin d₃,
          (A₁ x.1 z₁ * B₁ z₁ y.1) * ((A₂ x.2.1 z₂ * B₂ z₂ y.2.1) * (A₃ x.2.2 z₃ * B₃ z₃ y.2.2)) := by
            simp only [Matrix.mul_apply, prod3, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
              Finset.sum_congr rfl fun z₃ _ => by ring
    _ = (∑ z₁ : Fin d₁, A₁ x.1 z₁ * B₁ z₁ y.1) *
          ((∑ z₂ : Fin d₂, A₂ x.2.1 z₂ * B₂ z₂ y.2.1) *
            (∑ z₃ : Fin d₃, A₃ x.2.2 z₃ * B₃ z₃ y.2.2)) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = prod3 (A₁ * B₁) (A₂ * B₂) (A₃ * B₃) x y := by
            simp only [prod3, Matrix.mul_apply, mul_assoc]

private lemma prod3_transpose {d₁ d₂ d₃ : ℕ}
    (A₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (A₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (A₃ : Matrix (Fin d₃) (Fin d₃) ℂ) :
    (prod3 A₁ A₂ A₃).transpose = prod3 A₁.transpose A₂.transpose A₃.transpose := by
  ext x y
  rfl

private lemma transpose_mul_omega_mul (U : Matrix (Fin 2) (Fin 2) ℂ) :
    U.transpose * Ω * U = U.det • Ω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.det_fin_two, Ω, Fin.sum_univ_two] <;> ring

private lemma J_entry_000_111 : J (0, 0, 0) (1, 1, 1) = 1 := by
  simp [J, prod3, Ω]

private lemma J_entry_001_110 : J (0, 0, 1) (1, 1, 0) = -1 := by
  simp [J, prod3, Ω]

private lemma unitary_coe_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.unitaryGroup n ℂ) : A⁻¹.1 = star A.1 := by
  have h1 : A.1 * A⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have h2 : star A.1 * A.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp A.2
  calc A⁻¹.1 = (star A.1 * A.1) * A⁻¹.1 := by rw [h2, Matrix.one_mul]
    _ = star A.1 * (A.1 * A⁻¹.1) := by rw [Matrix.mul_assoc]
    _ = star A.1 := by rw [h1, Matrix.mul_one]

private def G_carrier : Set (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ) :=
  { M | M.1.transpose * J * M.1 = ((M.1.transpose * J * M.1) (0, 0, 0) (1, 1, 1)) • J }

private def G_subgroup : Subgroup (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ) where
  carrier := G_carrier
  one_mem' := by
    simp [G_carrier, J_entry_000_111]
  mul_mem' := by
    intro M₁ M₂ h₁ h₂
    change (M₁.1 * M₂.1).transpose * J * (M₁.1 * M₂.1) =
      (((M₁.1 * M₂.1).transpose * J * (M₁.1 * M₂.1)) (0, 0, 0) (1, 1, 1)) • J
    set lam₁ := (M₁.1.transpose * J * M₁.1) (0, 0, 0) (1, 1, 1)
    set lam₂ := (M₂.1.transpose * J * M₂.1) (0, 0, 0) (1, 1, 1)
    have hcalc : (M₁.1 * M₂.1).transpose * J * (M₁.1 * M₂.1) = (lam₁ * lam₂) • J := by
      calc (M₁.1 * M₂.1).transpose * J * (M₁.1 * M₂.1)
          = M₂.1.transpose * (M₁.1.transpose * J * M₁.1) * M₂.1 := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = M₂.1.transpose * (lam₁ • J) * M₂.1 := by rw [h₁]
        _ = lam₁ • (M₂.1.transpose * J * M₂.1) := by
              rw [mul_smul_comm, smul_mul_assoc]
        _ = lam₁ • (lam₂ • J) := by rw [h₂]
        _ = (lam₁ * lam₂) • J := by rw [smul_smul]
    rw [hcalc]
    have hpt : ((lam₁ * lam₂) • J) (0, 0, 0) (1, 1, 1) = lam₁ * lam₂ := by
      simp [J_entry_000_111]
    rw [hpt]
  inv_mem' := by
    intro M hM
    change (M⁻¹.1).transpose * J * M⁻¹.1 = (((M⁻¹.1).transpose * J * M⁻¹.1) (0, 0, 0) (1, 1, 1)) • J
    set lam := (M.1.transpose * J * M.1) (0, 0, 0) (1, 1, 1)
    have hmul : M.1 * M⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel M)
    have hinv : lam • ((M⁻¹.1).transpose * J * M⁻¹.1) = J := by
      calc lam • ((M⁻¹.1).transpose * J * M⁻¹.1)
          = (M⁻¹.1).transpose * (lam • J) * M⁻¹.1 := by
              rw [mul_smul_comm, smul_mul_assoc]
        _ = (M⁻¹.1).transpose * (M.1.transpose * J * M.1) * M⁻¹.1 := by rw [← hM]
        _ = (M.1 * M⁻¹.1).transpose * J * (M.1 * M⁻¹.1) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J := by rw [hmul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hlam_mul : lam * ((M⁻¹.1).transpose * J * M⁻¹.1) (0, 0, 0) (1, 1, 1) = 1 := by
      have := congrFun (congrFun hinv (0, 0, 0)) (1, 1, 1)
      simpa [J_entry_000_111] using this
    have hlam_ne : lam ≠ 0 := left_ne_zero_of_mul_eq_one hlam_mul
    have hinv2 : (M⁻¹.1).transpose * J * M⁻¹.1 = lam⁻¹ • J := by
      calc (M⁻¹.1).transpose * J * M⁻¹.1
          = (lam⁻¹ * lam) • ((M⁻¹.1).transpose * J * M⁻¹.1) := by rw [inv_mul_cancel₀ hlam_ne, one_smul]
        _ = lam⁻¹ • (lam • ((M⁻¹.1).transpose * J * M⁻¹.1)) := by rw [smul_smul]
        _ = lam⁻¹ • J := by rw [hinv]
    rw [hinv2]
    have hpt : (lam⁻¹ • J) (0, 0, 0) (1, 1, 1) = lam⁻¹ := by simp [J_entry_000_111]
    rw [hpt]

private lemma G_isCompact :
    IsCompact (Subtype.val '' (G_subgroup : Set (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ))) := by
  let box : Set (Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  let S : Set (Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) :=
    { A | A ∈ Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ ∧
          A.transpose * J * A = ((A.transpose * J * A) (0, 0, 0) (1, 1, 1)) • J }
  have hEq : Subtype.val '' (G_subgroup : Set (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ)) = S := by
    ext A
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact ⟨M.2, hM⟩
    · rintro ⟨hA, hG⟩
      exact ⟨⟨A, hA⟩, hG, rfl⟩
  rw [hEq]
  refine IsCompact.of_isClosed_subset hbox_compact ?_ ?_
  · have hU : IsClosed { A : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ |
        A ∈ Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ } := by
      have h2 : IsClosed { A : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ |
          A * star A = 1 } :=
        isClosed_eq (continuous_id.mul continuous_star) continuous_const
      convert h2 using 1
      ext A
      exact Matrix.mem_unitaryGroup_iff
    have hcont_t : Continuous (Matrix.transpose :
        Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ →
        Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) :=
      continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)
    have hG_closed : IsClosed { A : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ |
        A.transpose * J * A = ((A.transpose * J * A) (0, 0, 0) (1, 1, 1)) • J } := by
      have hcont : Continuous fun A : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ =>
          A.transpose * J * A :=
        (hcont_t.mul continuous_const).mul continuous_id
      have hcont_rhs : Continuous fun A : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ =>
          ((A.transpose * J * A) (0, 0, 0) (1, 1, 1)) • J :=
        (((continuous_apply (1, 1, 1)).comp ((continuous_apply (0, 0, 0)).comp hcont)).smul continuous_const)
      exact isClosed_eq hcont hcont_rhs
    exact hU.inter hG_closed
  · intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hunit : star A * A = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.1
    have hdiag : (star A * A) j j = 1 := by
      have h := congrFun (congrFun hunit j) j
      simpa [Matrix.one_apply_eq] using h
    have hsum : ∑ k : Fin 2 × Fin 2 × Fin 2, ‖A k j‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hdiag
      simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Complex.one_re] at hre
      have hterm : ∀ k, (starRingEnd ℂ (A k j) * A k j).re = ‖A k j‖ ^ 2 := by
        intro k
        have hnsq := Complex.normSq_eq_norm_sq (A k j)
        rw [Complex.normSq_apply] at hnsq
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        linarith
      simpa [Complex.re_sum, hterm] using hre
    have hle : ‖A i j‖ ^ 2 ≤ 1 := by
      calc ‖A i j‖ ^ 2 ≤ ∑ k : Fin 2 × Fin 2 × Fin 2, ‖A k j‖ ^ 2 :=
            Finset.single_le_sum (f := fun k => ‖A k j‖ ^ 2)
              (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        _ = 1 := hsum
    nlinarith [norm_nonneg (A i j)]

private lemma localUnitarySet_subset_G :
    localUnitarySet 2 2 2 ⊆ (G_subgroup : Set (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ)) := by
  rintro M ⟨U₁, U₂, U₃, hM⟩
  change M.1.transpose * J * M.1 = ((M.1.transpose * J * M.1) (0, 0, 0) (1, 1, 1)) • J
  have hcalc : M.1.transpose * J * M.1 = (U₁.1.det * U₂.1.det * U₃.1.det) • J := by
    rw [hM, prod3_transpose]
    change prod3 U₁.1.transpose U₂.1.transpose U₃.1.transpose * prod3 Ω Ω Ω * prod3 U₁.1 U₂.1 U₃.1 = _
    rw [prod3_mul, prod3_mul, transpose_mul_omega_mul, transpose_mul_omega_mul,
      transpose_mul_omega_mul]
    ext x y
    simp [J, prod3]
    ring
  rw [hcalc]
  have hpt : ((U₁.1.det * U₂.1.det * U₃.1.det) • J) (0, 0, 0) (1, 1, 1) =
      U₁.1.det * U₂.1.det * U₃.1.det := by
    simp [J_entry_000_111]
  rw [hpt]

private def diagMatrix (d : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal d

private lemma diag_mem_unitary {d : Fin 2 × Fin 2 × Fin 2 → ℂ}
    (hd : ∀ x, star (d x) * d x = 1) :
    diagMatrix d ∈ Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  simp only [diagMatrix, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy
      simpa [Matrix.one_apply_eq] using hd x
    · simp [hxy, Matrix.one_apply_ne]
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

private lemma diag_mul_J_mul_diag (d : Fin 2 × Fin 2 × Fin 2 → ℂ) (x y : Fin 2 × Fin 2 × Fin 2) :
    ((diagMatrix d).transpose * J * diagMatrix d) x y = d x * J x y * d y := by
  simp only [diagMatrix, Matrix.diagonal_transpose, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · simp only [ite_true]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx
      simp [Ne.symm hzx]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  · intro z _ hzy
    simp [hzy]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

private lemma G_ne_top : G_subgroup ≠ ⊤ := by
  intro htop
  let d₁ : Fin 2 × Fin 2 × Fin 2 → ℂ := fun x => if x = (0, 0, 0) then Complex.I else 1
  have hd₁ : ∀ x, star (d₁ x) * d₁ x = 1 := by
    intro x
    by_cases hx : x = (0, 0, 0) <;> simp [d₁, hx]
  let M₁ : Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ := ⟨diagMatrix d₁, diag_mem_unitary hd₁⟩
  have hmem : M₁ ∈ G_subgroup := by rw [htop]; trivial
  have h000 : (M₁.1.transpose * J * M₁.1) (0, 0, 0) (1, 1, 1) = Complex.I := by
    change ((diagMatrix d₁).transpose * J * diagMatrix d₁) (0, 0, 0) (1, 1, 1) = Complex.I
    rw [diag_mul_J_mul_diag]
    simp [d₁, J_entry_000_111]
  have h001 : (M₁.1.transpose * J * M₁.1) (0, 0, 1) (1, 1, 0) = -1 := by
    change ((diagMatrix d₁).transpose * J * diagMatrix d₁) (0, 0, 1) (1, 1, 0) = -1
    rw [diag_mul_J_mul_diag]
    simp [d₁, J_entry_001_110]
  have heq := congrFun (congrFun hmem (0, 0, 1)) (1, 1, 0)
  rw [h000, h001] at heq
  simp [J_entry_001_110] at heq
  have him := congrArg Complex.im heq
  simp at him

private def d₀ : Fin 2 × Fin 2 × Fin 2 → ℂ
  | (0, 0, 1) => Complex.I
  | (1, 1, 0) => -Complex.I
  | _ => 1

private lemma d₀_unit (x : Fin 2 × Fin 2 × Fin 2) : star (d₀ x) * d₀ x = 1 := by
  rcases x with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [d₀]

private def M₀ : Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ :=
  ⟨diagMatrix d₀, diag_mem_unitary d₀_unit⟩

private lemma M₀_mem_G : M₀ ∈ G_subgroup := by
  change M₀.1.transpose * J * M₀.1 = ((M₀.1.transpose * J * M₀.1) (0, 0, 0) (1, 1, 1)) • J
  have hJ : M₀.1.transpose * J * M₀.1 = J := by
    ext x y
    change ((diagMatrix d₀).transpose * J * diagMatrix d₀) x y = J x y
    rw [diag_mul_J_mul_diag]
    rcases x with ⟨a₁, b₁, c₁⟩
    rcases y with ⟨a₂, b₂, c₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases c₁ <;>
      fin_cases a₂ <;> fin_cases b₂ <;> fin_cases c₂ <;>
      simp [d₀, J, prod3, Ω]
  rw [hJ]
  have hpt : J (0, 0, 0) (1, 1, 1) = 1 := J_entry_000_111
  rw [hpt, one_smul]

private lemma M₀_not_mem_12_3 :
    M₀ ∉ Subgroup.closure (group12_3Set 2 2 2) := by
  let H : Subgroup (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ) :=
    { carrier := { M | ∃ (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
                        (U₃ : Matrix (Fin 2) (Fin 2) ℂ),
                      M.1 = prod12_3 W U₃ }
      one_mem' := by
        refine ⟨1, 1, ?_⟩
        ext x y
        rcases x with ⟨x₁, x₂, x₃⟩
        rcases y with ⟨y₁, y₂, y₃⟩
        by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> by_cases h₃ : x₃ = y₃ <;>
          simp [prod12_3, Matrix.one_apply, Prod.ext_iff, h₁, h₂, h₃]
      mul_mem' := by
        rintro A B ⟨WA, UA, hA⟩ ⟨WB, UB, hB⟩
        refine ⟨WA * WB, UA * UB, ?_⟩
        ext x y
        calc (A.1 * B.1) x y
            = ∑ z₁ : Fin 2, ∑ z₂ : Fin 2, ∑ z₃ : Fin 2,
                (WA (x.1, x.2.1) (z₁, z₂) * WB (z₁, z₂) (y.1, y.2.1)) *
                  (UA x.2.2 z₃ * UB z₃ y.2.2) := by
                simp only [Matrix.mul_apply, hA, hB, prod12_3, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
                  Finset.sum_congr rfl fun z₃ _ => by ring
          _ = (∑ z₁ : Fin 2, ∑ z₂ : Fin 2,
                  WA (x.1, x.2.1) (z₁, z₂) * WB (z₁, z₂) (y.1, y.2.1)) *
                (∑ z₃ : Fin 2, UA x.2.2 z₃ * UB z₃ y.2.2) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = prod12_3 (WA * WB) (UA * UB) x y := by
                simp only [prod12_3, Matrix.mul_apply, Fintype.sum_prod_type]
      inv_mem' := by
        rintro A ⟨WA, UA, hA⟩
        refine ⟨star WA, star UA, ?_⟩
        ext x y
        rw [unitary_coe_inv, Matrix.star_apply, hA]
        simp only [prod12_3, star_mul, Matrix.star_apply, mul_comm] }
  intro hmem
  have hsub : Subgroup.closure (group12_3Set 2 2 2) ≤ H := by
    rw [Subgroup.closure_le]
    intro M ⟨W, U₃, hM⟩
    exact ⟨W.1, U₃.1, hM⟩
  obtain ⟨W, U₃, hM₀⟩ := hsub hmem
  have e1 := congrFun (congrFun hM₀ (0, 0, 0)) (0, 0, 0)
  have e2 := congrFun (congrFun hM₀ (0, 1, 1)) (0, 1, 1)
  have e3 := congrFun (congrFun hM₀ (0, 0, 1)) (0, 0, 1)
  have e4 := congrFun (congrFun hM₀ (0, 1, 0)) (0, 1, 0)
  simp [M₀, diagMatrix, d₀, prod12_3] at e1 e2 e3 e4
  have hcontr : (1 : ℂ) = Complex.I := by
    calc (1 : ℂ) = 1 * 1 := by ring
      _ = (W (0, 0) (0, 0) * U₃ 0 0) * (W (0, 1) (0, 1) * U₃ 1 1) := by rw [← e1, ← e2]
      _ = (W (0, 0) (0, 0) * U₃ 1 1) * (W (0, 1) (0, 1) * U₃ 0 0) := by ring
      _ = Complex.I * 1 := by rw [← e3, ← e4]
      _ = Complex.I := by ring
  have him := congrArg Complex.im hcontr
  simp at him

private lemma M₀_not_mem_1_23 :
    M₀ ∉ Subgroup.closure (group1_23Set 2 2 2) := by
  let H : Subgroup (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ) :=
    { carrier := { M | ∃ (U₁ : Matrix (Fin 2) (Fin 2) ℂ)
                        (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
                      M.1 = prod1_23 U₁ W }
      one_mem' := by
        refine ⟨1, 1, ?_⟩
        ext x y
        rcases x with ⟨x₁, x₂, x₃⟩
        rcases y with ⟨y₁, y₂, y₃⟩
        by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> by_cases h₃ : x₃ = y₃ <;>
          simp [prod1_23, Matrix.one_apply, Prod.ext_iff, h₁, h₂, h₃]
      mul_mem' := by
        rintro A B ⟨UA, WA, hA⟩ ⟨UB, WB, hB⟩
        refine ⟨UA * UB, WA * WB, ?_⟩
        ext x y
        calc (A.1 * B.1) x y
            = ∑ z₁ : Fin 2, ∑ z₂ : Fin 2, ∑ z₃ : Fin 2,
                (UA x.1 z₁ * UB z₁ y.1) * (WA x.2 (z₂, z₃) * WB (z₂, z₃) y.2) := by
                simp only [Matrix.mul_apply, hA, hB, prod1_23, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
                  Finset.sum_congr rfl fun z₃ _ => by ring
          _ = (∑ z₁ : Fin 2, UA x.1 z₁ * UB z₁ y.1) *
                (∑ z₂ : Fin 2, ∑ z₃ : Fin 2, WA x.2 (z₂, z₃) * WB (z₂, z₃) y.2) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = prod1_23 (UA * UB) (WA * WB) x y := by
                simp only [prod1_23, Matrix.mul_apply, Fintype.sum_prod_type]
      inv_mem' := by
        rintro A ⟨UA, WA, hA⟩
        refine ⟨star UA, star WA, ?_⟩
        ext x y
        rw [unitary_coe_inv, Matrix.star_apply, hA]
        simp only [prod1_23, star_mul, Matrix.star_apply, mul_comm] }
  intro hmem
  have hsub : Subgroup.closure (group1_23Set 2 2 2) ≤ H := by
    rw [Subgroup.closure_le]
    intro M ⟨U₁, W, hM⟩
    exact ⟨U₁.1, W.1, hM⟩
  obtain ⟨U₁, W, hM₀⟩ := hsub hmem
  have e1 := congrFun (congrFun hM₀ (0, 0, 0)) (0, 0, 0)
  have e2 := congrFun (congrFun hM₀ (1, 0, 1)) (1, 0, 1)
  have e3 := congrFun (congrFun hM₀ (0, 0, 1)) (0, 0, 1)
  have e4 := congrFun (congrFun hM₀ (1, 0, 0)) (1, 0, 0)
  simp [M₀, diagMatrix, d₀, prod1_23] at e1 e2 e3 e4
  have hcontr : (1 : ℂ) = Complex.I := by
    calc (1 : ℂ) = 1 * 1 := by ring
      _ = (U₁ 0 0 * W (0, 0) (0, 0)) * (U₁ 1 1 * W (0, 1) (0, 1)) := by rw [← e1, ← e2]
      _ = (U₁ 0 0 * W (0, 1) (0, 1)) * (U₁ 1 1 * W (0, 0) (0, 0)) := by ring
      _ = Complex.I * 1 := by rw [← e3, ← e4]
      _ = Complex.I := by ring
  have him := congrArg Complex.im hcontr
  simp at him

private lemma M₀_not_mem_13_2 :
    M₀ ∉ Subgroup.closure (group13_2Set 2 2 2) := by
  let H : Subgroup (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ) :=
    { carrier := { M | ∃ (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
                        (U₂ : Matrix (Fin 2) (Fin 2) ℂ),
                      M.1 = prod13_2 W U₂ }
      one_mem' := by
        refine ⟨1, 1, ?_⟩
        ext x y
        rcases x with ⟨x₁, x₂, x₃⟩
        rcases y with ⟨y₁, y₂, y₃⟩
        by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> by_cases h₃ : x₃ = y₃ <;>
          simp [prod13_2, Matrix.one_apply, Prod.ext_iff, h₁, h₂, h₃]
      mul_mem' := by
        rintro A B ⟨WA, UA, hA⟩ ⟨WB, UB, hB⟩
        refine ⟨WA * WB, UA * UB, ?_⟩
        ext x y
        calc (A.1 * B.1) x y
            = ∑ z₂ : Fin 2, ∑ z₁ : Fin 2, ∑ z₃ : Fin 2,
                (WA (x.1, x.2.2) (z₁, z₃) * WB (z₁, z₃) (y.1, y.2.2)) *
                  (UA x.2.1 z₂ * UB z₂ y.2.1) := by
                simp only [Matrix.mul_apply, hA, hB, prod13_2, Fintype.sum_prod_type]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₁ _ =>
                  Finset.sum_congr rfl fun z₃ _ => by ring
          _ = (∑ z₁ : Fin 2, ∑ z₃ : Fin 2,
                  WA (x.1, x.2.2) (z₁, z₃) * WB (z₁, z₃) (y.1, y.2.2)) *
                (∑ z₂ : Fin 2, UA x.2.1 z₂ * UB z₂ y.2.1) := by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = prod13_2 (WA * WB) (UA * UB) x y := by
                simp only [prod13_2, Matrix.mul_apply, Fintype.sum_prod_type]
      inv_mem' := by
        rintro A ⟨WA, UA, hA⟩
        refine ⟨star WA, star UA, ?_⟩
        ext x y
        rw [unitary_coe_inv, Matrix.star_apply, hA]
        simp only [prod13_2, star_mul, Matrix.star_apply, mul_comm] }
  intro hmem
  have hsub : Subgroup.closure (group13_2Set 2 2 2) ≤ H := by
    rw [Subgroup.closure_le]
    intro M ⟨W, U₂, hM⟩
    exact ⟨W.1, U₂.1, hM⟩
  obtain ⟨W, U₂, hM₀⟩ := hsub hmem
  have e1 := congrFun (congrFun hM₀ (0, 0, 0)) (0, 0, 0)
  have e2 := congrFun (congrFun hM₀ (0, 1, 1)) (0, 1, 1)
  have e3 := congrFun (congrFun hM₀ (0, 0, 1)) (0, 0, 1)
  have e4 := congrFun (congrFun hM₀ (0, 1, 0)) (0, 1, 0)
  simp [M₀, diagMatrix, d₀, prod13_2] at e1 e2 e3 e4
  have hcontr : (1 : ℂ) = Complex.I := by
    calc (1 : ℂ) = 1 * 1 := by ring
      _ = (W (0, 0) (0, 0) * U₂ 0 0) * (W (0, 1) (0, 1) * U₂ 1 1) := by rw [← e1, ← e2]
      _ = (W (0, 1) (0, 1) * U₂ 0 0) * (W (0, 0) (0, 0) * U₂ 1 1) := by ring
      _ = Complex.I * 1 := by rw [← e3, ← e4]
      _ = Complex.I := by ring
  have him := congrArg Complex.im hcontr
  simp at him

private def coord : Fin 3 → Fin 2 × Fin 2 × Fin 2 → Fin 2
  | 0, x => x.1
  | 1, x => x.2.1
  | 2, x => x.2.2

private def permProd (σ : Equiv.Perm (Fin 3)) (U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  fun x y => ∏ i : Fin 3, U i (coord i x) (coord (σ i) y)

private def coordEquiv (σ : Equiv.Perm (Fin 3)) :
    (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun x i := coord (σ i) x
  invFun f := (f (σ⁻¹ 0), f (σ⁻¹ 1), f (σ⁻¹ 2))
  left_inv x := by
    rcases x with ⟨a, b, c⟩
    ext <;> simp [coord]
  right_inv f := by
    funext i
    have hi : i = σ⁻¹ (σ i) := (σ.symm_apply_apply i).symm
    match h : σ i with
    | 0 =>
      have h0 : i = σ⁻¹ 0 := by rw [hi, h]
      show coord (σ i) (f (σ⁻¹ 0), f (σ⁻¹ 1), f (σ⁻¹ 2)) = f i
      rw [h, h0]; rfl
    | 1 =>
      have h1 : i = σ⁻¹ 1 := by rw [hi, h]
      show coord (σ i) (f (σ⁻¹ 0), f (σ⁻¹ 1), f (σ⁻¹ 2)) = f i
      rw [h, h1]; rfl
    | 2 =>
      have h2 : i = σ⁻¹ 2 := by rw [hi, h]
      show coord (σ i) (f (σ⁻¹ 0), f (σ⁻¹ 1), f (σ⁻¹ 2)) = f i
      rw [h, h2]; rfl

private lemma and_ite3 {α : Type*} [DecidableEq α] (x₁ y₁ x₂ y₂ x₃ y₃ : α) :
    (if x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ then (1 : ℂ) else 0) =
      ((if y₁ = x₁ then 1 else 0) * if y₂ = x₂ then 1 else 0) * if y₃ = x₃ then 1 else 0 := by
  by_cases h₁ : x₁ = y₁
  · subst h₁; by_cases h₂ : x₂ = y₂
    · subst h₂; by_cases h₃ : x₃ = y₃
      · subst h₃; simp
      · simp [h₃, Ne.symm h₃]
    · simp [h₂, Ne.symm h₂]
  · simp [h₁, Ne.symm h₁]

private lemma M₀_not_mem_swaps
    (S : Set (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ))
    (hS : S ⊆ swap12 (rfl : (2 : ℕ) = 2) ∪ swap23 (rfl : (2 : ℕ) = 2) ∪ swap13 (rfl : (2 : ℕ) = 2)) :
    M₀ ∉ Subgroup.closure (localUnitarySet 2 2 2 ∪ S) := by
  let H : Subgroup (Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ) :=
    { carrier := { M | ∃ (σ : Equiv.Perm (Fin 3)) (U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ),
                      M.1 = permProd σ U }
      one_mem' := by
        refine ⟨1, fun _ => 1, ?_⟩
        ext x y
        rw [permProd, Fin.prod_univ_three]
        rcases x with ⟨a₁, b₁, c₁⟩
        rcases y with ⟨a₂, b₂, c₂⟩
        by_cases h₁ : a₁ = a₂ <;> by_cases h₂ : b₁ = b₂ <;> by_cases h₃ : c₁ = c₂ <;>
          simp [Equiv.Perm.one_apply, coord, Matrix.one_apply, Prod.ext_iff, h₁, h₂, h₃]
      mul_mem' := by
        rintro A B ⟨σ, U, hA⟩ ⟨τ, V, hB⟩
        refine ⟨τ * σ, fun i => U i * V (σ i), ?_⟩
        ext x z
        change (A.1 * B.1) x z = _
        rw [hA, hB, Matrix.mul_apply]
        simp only [permProd]
        have hstep : ∀ y,
            (∏ i : Fin 3, U i (coord i x) (coord (σ i) y)) *
              (∏ j : Fin 3, V j (coord j y) (coord (τ j) z)) =
            ∏ i : Fin 3, U i (coord i x) (coord (σ i) y) *
              V (σ i) (coord (σ i) y) (coord (τ (σ i)) z) := by
          intro y
          have hre : (∏ j : Fin 3, V j (coord j y) (coord (τ j) z)) =
              ∏ i : Fin 3, V (σ i) (coord (σ i) y) (coord (τ (σ i)) z) :=
            (Fintype.prod_equiv σ _ _ fun _ => rfl).symm
          rw [hre, ← Finset.prod_mul_distrib]
        simp_rw [hstep]
        have hsum_eq :
            (∑ y : Fin 2 × Fin 2 × Fin 2, ∏ i : Fin 3,
              U i (coord i x) (coord (σ i) y) * V (σ i) (coord (σ i) y) (coord (τ (σ i)) z)) =
            ∑ f : Fin 3 → Fin 2, ∏ i : Fin 3,
              U i (coord i x) (f i) * V (σ i) (f i) (coord (τ (σ i)) z) :=
          Fintype.sum_equiv (coordEquiv σ) _ _ fun _ => rfl
        have hps := Fintype.prod_sum
          (fun (i : Fin 3) (k : Fin 2) => U i (coord i x) k * V (σ i) k (coord (τ (σ i)) z))
        rw [hsum_eq, ← hps]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Matrix.mul_apply, Equiv.Perm.mul_apply]
      inv_mem' := by
        rintro A ⟨σ, U, hA⟩
        refine ⟨σ⁻¹, fun j => star (U (σ⁻¹ j)), ?_⟩
        ext x y
        rw [unitary_coe_inv, Matrix.star_apply, hA]
        simp only [permProd, star_prod, Matrix.star_apply]
        exact (Fintype.prod_equiv σ.symm _ _ fun j => by
          simp [Equiv.apply_symm_apply]).symm }
  intro hmem
  have hsub : Subgroup.closure (localUnitarySet 2 2 2 ∪ S) ≤ H := by
    rw [Subgroup.closure_le]
    rintro M (⟨U₁, U₂, U₃, hM⟩ | hMS)
    · refine ⟨1, ![U₁.1, U₂.1, U₃.1], ?_⟩
      ext x y
      rw [hM]
      simp [prod3, permProd, coord, Fin.prod_univ_three, mul_assoc]
    · rcases hS hMS with (h12 | h23) | h13
      · refine ⟨Equiv.swap 0 1, fun _ => 1, ?_⟩
        ext x y
        rw [h12, permMatrix, permProd, Fin.prod_univ_three]
        rcases x with ⟨a₁, b₁, c₁⟩
        rcases y with ⟨a₂, b₂, c₂⟩
        have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
        have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
        have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        simp only [coord, hs0, hs1, hs2, Matrix.one_apply, Fin.cast_eq_self,
          Equiv.coe_fn_mk, Prod.ext_iff]
        rw [and_ite3]; ring
      · refine ⟨Equiv.swap 1 2, fun _ => 1, ?_⟩
        ext x y
        rw [h23, permMatrix, permProd, Fin.prod_univ_three]
        rcases x with ⟨a₁, b₁, c₁⟩
        rcases y with ⟨a₂, b₂, c₂⟩
        have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
        have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
        have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
        simp only [coord, hs0, hs1, hs2, Matrix.one_apply, Fin.cast_eq_self,
          Equiv.coe_fn_mk, Prod.ext_iff]
        rw [and_ite3]; ring
      · refine ⟨Equiv.swap 0 2, fun _ => 1, ?_⟩
        ext x y
        rw [h13, permMatrix, permProd, Fin.prod_univ_three]
        rcases x with ⟨a₁, b₁, c₁⟩
        rcases y with ⟨a₂, b₂, c₂⟩
        have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
        have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
        have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
        simp only [coord, hs0, hs1, hs2, Matrix.one_apply, Fin.cast_eq_self,
          Equiv.coe_fn_mk, Prod.ext_iff]
        rw [and_ite3]; ring
  obtain ⟨σ, U, hM₀⟩ := hsub hmem
  let z : Fin 2 × Fin 2 × Fin 2 := (0, 0, 0)
  let e : Fin 3 → Fin 2 × Fin 2 × Fin 2
    | 0 => (1, 0, 0)
    | 1 => (0, 1, 0)
    | 2 => (0, 0, 1)
  have hcz : ∀ j : Fin 3, coord j z = 0 := fun j => by fin_cases j <;> rfl
  have hce : ∀ i r : Fin 3, coord i (e r) = if i = r then 1 else 0 := fun i r => by
    fin_cases i <;> fin_cases r <;> rfl
  have hz : M₀.1 z z = 1 := by
    simp only [M₀, diagMatrix, Matrix.diagonal_apply, ite_true, d₀, z]
  rw [hM₀] at hz
  have hU00 : ∀ i : Fin 3, U i 0 0 ≠ 0 := by
    have hprod : ∏ i : Fin 3, U i 0 0 = 1 := by
      simpa only [permProd, hcz] using hz
    intro i hi
    have : ∏ j : Fin 3, U j 0 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [this] at hprod
    exact zero_ne_one hprod
  have hU10 : ∀ r : Fin 3, U r 1 0 = 0 := by
    intro r
    have hmr : M₀.1 (e r) z = 0 := by
      fin_cases r <;>
        simp only [M₀, diagMatrix, Matrix.diagonal_apply_ne, e, z, ne_eq, Prod.mk.injEq,
          Fin.reduceEq, false_and, and_false, not_false_eq_true]
    rw [hM₀] at hmr
    have hzero : ∏ i : Fin 3, U i (coord i (e r)) 0 = 0 := by
      simpa only [permProd, hcz] using hmr
    have hsplit : ∏ i : Fin 3, U i (coord i (e r)) 0 =
        U r 1 0 * ∏ i ∈ Finset.univ.erase r, U i 0 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [hce r r, if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hce i r, if_neg (Finset.mem_erase.mp hi).1]
    rw [hsplit] at hzero
    rcases mul_eq_zero.mp hzero with h1 | hrest
    · exact h1
    · exfalso
      rw [Finset.prod_eq_zero_iff] at hrest
      obtain ⟨i, _, hi⟩ := hrest
      exact hU00 i hi
  have hσ : ∀ r : Fin 3, σ r = r := by
    intro r
    have hmrr : M₀.1 (e r) (e r) ≠ 0 := by
      fin_cases r <;>
        simp only [M₀, diagMatrix, Matrix.diagonal_apply, ite_true, d₀, e, ne_eq,
          one_ne_zero, Complex.I_ne_zero, not_false_eq_true]
    rw [hM₀] at hmrr
    have hprod : ∏ i : Fin 3, U i (coord i (e r)) (coord (σ i) (e r)) ≠ 0 := by
      simpa only [permProd] using hmrr
    have hfac : U r (coord r (e r)) (coord (σ r) (e r)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod r (Finset.mem_univ r)
    rw [hce r r, if_pos rfl, hce (σ r) r] at hfac
    by_contra hne
    rw [if_neg hne, hU10 r] at hfac
    exact hfac rfl
  have hσ_id : σ = 1 := Equiv.ext hσ
  rw [hσ_id] at hM₀
  have f1 := congrFun (congrFun hM₀ (0, 0, 0)) (0, 0, 0)
  have f2 := congrFun (congrFun hM₀ (0, 1, 1)) (0, 1, 1)
  have f3 := congrFun (congrFun hM₀ (0, 0, 1)) (0, 0, 1)
  have f4 := congrFun (congrFun hM₀ (0, 1, 0)) (0, 1, 0)
  simp only [M₀, diagMatrix, Matrix.diagonal_apply, ite_true, d₀, permProd, coord,
    Fin.prod_univ_three, Equiv.Perm.one_apply] at f1 f2 f3 f4
  have hcontr : (1 : ℂ) = Complex.I := by
    calc (1 : ℂ) = 1 * 1 := by ring
      _ = (U 0 0 0 * U 1 0 0 * U 2 0 0) * (U 0 0 0 * U 1 1 1 * U 2 1 1) := by rw [← f1, ← f2]
      _ = (U 0 0 0 * U 1 0 0 * U 2 1 1) * (U 0 0 0 * U 1 1 1 * U 2 0 0) := by ring
      _ = Complex.I * 1 := by rw [← f3, ← f4]
      _ = Complex.I := by ring
  have him := congrArg Complex.im hcontr
  simp at him

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158540.main) := by
  intro h
  have hobv := h 2 2 2 (by norm_num) (by norm_num) (by norm_num)
    G_subgroup G_isCompact localUnitarySet_subset_G
  rcases hobv with htop | h12 | ⟨hdim, _⟩ | h23 | ⟨hdim, _⟩ | h13 | ⟨hdim, _⟩ | ⟨S, hS, hcl⟩
  · exact G_ne_top htop
  · exact M₀_not_mem_12_3 (h12 ▸ M₀_mem_G)
  · omega
  · exact M₀_not_mem_1_23 (h23 ▸ M₀_mem_G)
  · omega
  · exact M₀_not_mem_13_2 (h13 ▸ M₀_mem_G)
  · omega
  · have hS' : S ⊆ swap12 (rfl : (2 : ℕ) = 2) ∪ swap23 (rfl : (2 : ℕ) = 2) ∪
        swap13 (rfl : (2 : ℕ) = 2) := by
      simpa using hS
    exact M₀_not_mem_swaps S hS' (hcl ▸ M₀_mem_G)
