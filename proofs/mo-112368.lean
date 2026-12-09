import OMAStatements.S_mo_112368

open scoped BigOperators Matrix ComplexOrder

namespace OMA.P_mo_112368

open OMA.S_mo_112368

/-! ### Section 1: Basic Matrix, Trace, and PosSemidef Helpers -/

private lemma hs_inner_zero_self {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (h : (Aᴴ * A).trace = 0) : A = 0 := by
  have hre : ((Aᴴ * A).trace).re = 0 := by rw [h]; rfl
  have hsum : ∑ i : α, ∑ j : α, ((A j i).re ^ 2 + (A j i).im ^ 2) = 0 := by
    have h1 : ((Aᴴ * A).trace).re =
        ∑ i : α, ∑ j : α, ((A j i).re ^ 2 + (A j i).im ^ 2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      congr 1; ext i; congr 1; ext j; ring
    linarith
  ext j i
  have hnonneg : ∀ x ∈ (Finset.univ : Finset α),
      0 ≤ ∑ y : α, ((A y x).re ^ 2 + (A y x).im ^ 2) := fun x _ =>
    Finset.sum_nonneg fun y _ => by positivity
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).mp hi j
    (Finset.mem_univ j)
  have hre0 : (A j i).re = 0 := by nlinarith
  have him0 : (A j i).im = 0 := by nlinarith
  exact Complex.ext hre0 him0

private lemma posSemidef_sum {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}
    (s : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma trace_conjTranspose_eq_star {α : Type*} [Fintype α]
    (A B : Matrix α α ℂ) : (Aᴴ * B).trace = star ((Bᴴ * A).trace) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma posSemidef_mul_conjTranspose_self {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (S : Matrix α β ℂ) : (S * Sᴴ).PosSemidef := by
  have h1 : (1 : Matrix β β ℂ).PosSemidef := Matrix.PosSemidef.one
  simpa [Matrix.mul_one] using h1.mul_mul_conjTranspose_same S

private lemma diagonal_real_conjTranspose {α : Type*} [DecidableEq α] (f : α → ℝ) :
    (Matrix.diagonal (fun i => (f i : ℂ)))ᴴ = Matrix.diagonal (fun i => (f i : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

private lemma posSemidef_eq_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix α α ℂ, A = S * Sᴴ := by
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let D : Matrix α α ℂ := Matrix.diagonal fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)
  refine ⟨U * D, ?_⟩
  have hDD : D * Dᴴ = Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    rw [diagonal_real_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    have hnn : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
    show (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) *
        (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) = (hA.isHermitian.eigenvalues i : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  have hspec := hA.isHermitian.spectral_theorem
  calc
    A = ((Unitary.conjStarAlgAut ℂ (Matrix α α ℂ)) hA.isHermitian.eigenvectorUnitary)
          (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)) := hspec
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ := by
          simp [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    _ = U * (D * Dᴴ) * Uᴴ := by rw [hDD]
    _ = (U * D) * (U * D)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp [Matrix.mul_assoc]

/-! ### Section 2: Subspace Expansion and Projection onto `VComplex S` -/

private lemma real_span_le_VComplex {n r d : ℕ} (S : OperatorSystemSetup n r d)
    {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ∈ Submodule.span ℝ (Set.range S.X ∪ Set.range S.Y)) :
    M ∈ VComplex S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · intro x hx; exact Submodule.subset_span hx
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    have : (c : ℝ) • x = (c : ℂ) • x := by ext a b; simp [Complex.real_smul]
    rw [this]
    exact Submodule.smul_mem _ (c : ℂ) hx

private lemma one_mem_VComplex {n r d : ℕ} (S : OperatorSystemSetup n r d) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ VComplex S :=
  real_span_le_VComplex S S.one_mem

private lemma Xtilde_mem_VComplex {n r d : ℕ} (S : OperatorSystemSetup n r d) (i : Fin r) :
    S.Xtilde i ∈ VComplex S :=
  real_span_le_VComplex S (S.Xtilde_mem i)

private lemma Ytilde_mem_VComplex {n r d : ℕ} (S : OperatorSystemSetup n r d) (j : Fin d) :
    S.Ytilde j ∈ VComplex S :=
  real_span_le_VComplex S (S.Ytilde_mem j)

private lemma UComplex_le_VComplex {n r d : ℕ} (S : OperatorSystemSetup n r d) :
    UComplex S ≤ VComplex S := by
  rw [UComplex, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Xtilde_mem_VComplex S i

private lemma VComplex_conjTranspose {n r d : ℕ} (S : OperatorSystemSetup n r d)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ VComplex S) :
    Mᴴ ∈ VComplex S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [S.X_herm i]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    · rw [S.Y_herm j]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.conjTranspose_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [Matrix.conjTranspose_smul]
    exact Submodule.smul_mem _ (star c) hx

private def projV {n r d : ℕ} (S : OperatorSystemSetup n r d) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := ∑ i : Fin r, (A * S.X i).trace • S.Xtilde i +
    ∑ j : Fin d, (A * S.Y j).trace • S.Ytilde j
  map_add' A B := by
    simp only [Matrix.add_mul, Matrix.trace_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c A := by
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_smul,
      Finset.smul_sum, RingHom.id_apply, smul_add]

private lemma projV_mem_VComplex {n r d : ℕ} (S : OperatorSystemSetup n r d)
    (A : Matrix (Fin n) (Fin n) ℂ) : projV S A ∈ VComplex S := by
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Xtilde_mem_VComplex S i)
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Ytilde_mem_VComplex S j)

private lemma trace_projV_mul_X {n r d : ℕ} (S : OperatorSystemSetup n r d)
    (A : Matrix (Fin n) (Fin n) ℂ) (i₀ : Fin r) :
    (projV S A * S.X i₀).trace = (A * S.X i₀).trace := by
  simp only [projV, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_mul, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have h1 : ∀ i : Fin r, (S.Xtilde i * S.X i₀).trace = if i₀ = i then 1 else 0 := by
    intro i; rw [Matrix.trace_mul_comm]; exact S.trace_XX i₀ i
  have h2 : ∀ j : Fin d, (S.Ytilde j * S.X i₀).trace = 0 := by
    intro j; rw [Matrix.trace_mul_comm]; exact S.trace_XY i₀ j
  simp [h1, h2]

private lemma trace_projV_mul_Y {n r d : ℕ} (S : OperatorSystemSetup n r d)
    (A : Matrix (Fin n) (Fin n) ℂ) (j₀ : Fin d) :
    (projV S A * S.Y j₀).trace = (A * S.Y j₀).trace := by
  simp only [projV, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_mul, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have h1 : ∀ i : Fin r, (S.Xtilde i * S.Y j₀).trace = 0 := by
    intro i; rw [Matrix.trace_mul_comm]; exact S.trace_YX j₀ i
  have h2 : ∀ j : Fin d, (S.Ytilde j * S.Y j₀).trace = if j₀ = j then 1 else 0 := by
    intro j; rw [Matrix.trace_mul_comm]; exact S.trace_YY j₀ j
  simp [h1, h2]

private lemma hsOrth_sub_projV {n r d : ℕ} (S : OperatorSystemSetup n r d)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    HSOrth (VComplex S) (A - projV S A) := by
  intro B hB
  have hBh : Bᴴ ∈ VComplex S := VComplex_conjTranspose S hB
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hBh
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.trace_sub, trace_projV_mul_X, sub_self]
    · rw [Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.trace_sub, trace_projV_mul_Y, sub_self]
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul, Matrix.trace_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]

private lemma projV_eq_self_of_mem {n r d : ℕ} (S : OperatorSystemSetup n r d)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ VComplex S) :
    projV S M = M := by
  have hR : M - projV S M ∈ VComplex S := Submodule.sub_mem _ hM (projV_mem_VComplex S M)
  have h0 : ((M - projV S M)ᴴ * (M - projV S M)).trace = 0 :=
    hsOrth_sub_projV S M (M - projV S M) hR
  exact (sub_eq_zero.mp (hs_inner_zero_self (M - projV S M) h0)).symm

private lemma mem_VComplex_of_hsOrth_zero {n r d : ℕ} (S : OperatorSystemSetup n r d)
    {M : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ Z, HSOrth (VComplex S) Z → (Zᴴ * M).trace = 0) :
    M ∈ VComplex S := by
  let Z := M - projV S M
  have hZ : HSOrth (VComplex S) Z := hsOrth_sub_projV S M
  have h1 : (Zᴴ * M).trace = 0 := h Z hZ
  have h2 : (Zᴴ * projV S M).trace = 0 := by
    rw [trace_conjTranspose_eq_star, hZ (projV S M) (projV_mem_VComplex S M), star_zero]
  have h3 : (Zᴴ * Z).trace = 0 := by
    show (Zᴴ * (M - projV S M)).trace = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, sub_zero]
  have hZ0 : Z = 0 := hs_inner_zero_self Z h3
  have hMeq : M = projV S M := sub_eq_zero.mp hZ0
  rw [hMeq]
  exact projV_mem_VComplex S M

private lemma hsOrth_iff_trace_X_Y {n r d : ℕ} (S : OperatorSystemSetup n r d)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    HSOrth (VComplex S) A ↔
      (∀ i : Fin r, (A * S.X i).trace = 0) ∧ (∀ j : Fin d, (A * S.Y j).trace = 0) := by
  constructor
  · intro hA
    constructor
    · intro i
      have := hA (S.X i) (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      rw [S.X_herm i, Matrix.trace_mul_comm] at this
      exact this
    · intro j
      have := hA (S.Y j) (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      rw [S.Y_herm j, Matrix.trace_mul_comm] at this
      exact this
  · rintro ⟨hX, hY⟩ B hB
    have hBh : Bᴴ ∈ VComplex S := VComplex_conjTranspose S hB
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hBh
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · rw [Matrix.trace_mul_comm]; exact hX i
      · rw [Matrix.trace_mul_comm]; exact hY j
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.add_mul, Matrix.trace_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]

/-! ### Section 3: Choi's Theorem and Kraus Representations -/

private def amp {k n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun a b => M (p.1, a) (q.1, b)) p.2 q.2

private def choiMatrix {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

private lemma matrix_eq_sum_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A = ∑ a : Fin n, ∑ b : Fin n, A a b • Matrix.single a b (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma linearMap_apply_eq_sum_choi {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (c d : Fin n) :
    Φ A c d = ∑ a : Fin n, ∑ b : Fin n, A a b * choiMatrix Φ (a, c) (b, d) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    choiMatrix, Matrix.of_apply]

private lemma cp_implies_choi_psd {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hΦ : IsCompletelyPositive Φ) :
    (choiMatrix Φ).PosSemidef := by
  let W : Matrix (Fin n × Fin n) Unit ℂ :=
    Matrix.of fun p _ => if p.1 = p.2 then 1 else 0
  have hΩ : (W * Wᴴ).PosSemidef := posSemidef_mul_conjTranspose_self W
  have hamp := hΦ n (W * Wᴴ) hΩ
  have heq : amp Φ (W * Wᴴ) = choiMatrix Φ := by
    ext p q
    have hblk : (Matrix.of fun a b => (W * Wᴴ) (p.1, a) (q.1, b)) = Matrix.single p.1 q.1 1 := by
      ext a b
      simp only [W, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_unique, Matrix.single_apply]
      by_cases h1 : p.1 = a <;> by_cases h2 : q.1 = b <;> simp [h1, h2]
    simp only [amp, choiMatrix, Matrix.of_apply, hblk]
  rw [← heq]
  exact hamp

private lemma choi_psd_implies_kraus {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hC : (choiMatrix Φ).PosSemidef) :
    ∃ (m : ℕ) (B : Fin m → Matrix (Fin n) (Fin n) ℂ),
      ∀ A : Matrix (Fin n) (Fin n) ℂ, Φ A = ∑ t : Fin m, B t * A * (B t)ᴴ := by
  obtain ⟨S, hS⟩ := posSemidef_eq_mul_conjTranspose hC
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  refine ⟨n * n, fun t => Matrix.of fun c a => S (a, c) (e.symm t), ?_⟩
  intro A
  ext c d
  rw [linearMap_apply_eq_sum_choi Φ A c d]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hsum :
      ∑ t : Fin (n * n), ∑ b : Fin n, (∑ a : Fin n, S (a, c) (e.symm t) * A a b) *
          star (S (b, d) (e.symm t)) =
      ∑ a : Fin n, ∑ b : Fin n, A a b *
          ∑ t : Fin (n * n), S (a, c) (e.symm t) * star (S (b, d) (e.symm t)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    congr 1; ext a; congr 1; ext b
    rw [Finset.mul_sum]
    congr 1; ext t; ring
  rw [hsum]
  congr 1; ext a; congr 1; ext b
  have hEntry : choiMatrix Φ (a, c) (b, d) =
      ∑ t : Fin (n * n), S (a, c) (e.symm t) * star (S (b, d) (e.symm t)) := by
    rw [hS, Matrix.mul_apply]
    have := Equiv.sum_comp e.symm (fun u => S (a, c) u * star (S (b, d) u))
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hEntry]

private def krausLinearMap {n m : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := ∑ t : Fin m, B t * A * (B t)ᴴ
  map_add' A₁ A₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

private lemma kraus_implies_cp {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (B : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ A, Φ A = ∑ t : Fin m, B t * A * (B t)ᴴ) :
    IsCompletelyPositive Φ := by
  intro k M hM
  let D : Fin m → Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ :=
    fun t => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℂ) (B t)
  have heq : amp Φ M = ∑ t : Fin m, D t * M * (D t)ᴴ := by
    ext p q
    simp only [amp, Matrix.of_apply, hB, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, D, Matrix.kroneckerMap_apply, Matrix.one_apply]
    congr 1; ext t
    have h1 : ∀ x : Fin k × Fin n,
        (∑ y : Fin k × Fin n,
          ((if p.1 = y.1 then (1 : ℂ) else 0) * B t p.2 y.2) * M y x) =
        ∑ a : Fin n, B t p.2 a * M (p.1, a) x := by
      intro x
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_ite_eq]
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    have h2 : ∀ r : Fin k,
        ∑ b : Fin n, (∑ a : Fin n, B t p.2 a * M (p.1, a) (r, b)) *
          star ((if q.1 = r then (1 : ℂ) else 0) * B t q.2 b) =
        if q.1 = r then
          ∑ b : Fin n, (∑ a : Fin n, B t p.2 a * M (p.1, a) (q.1, b)) * star (B t q.2 b)
        else 0 := by
      intro r
      by_cases hr : q.1 = r
      · subst hr; simp
      · simp [hr]
    simp_rw [h2]
    simp
  change (amp Φ M).PosSemidef
  rw [heq]
  exact posSemidef_sum Finset.univ _ fun t _ => hM.mul_mul_conjTranspose_same (D t)

private lemma isCompletelyPositive_iff_choi {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef := by
  constructor
  · exact cp_implies_choi_psd
  · intro hC
    obtain ⟨m, B, hB⟩ := choi_psd_implies_kraus hC
    exact kraus_implies_cp B hB

/-! ### Section 4: Parts 1, 2, and 3 (Exact Characterizations for All `d`) -/

private def coneLinearMap {n r d : ℕ} (S : OperatorSystemSetup n r d)
    (K : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := ∑ i : Fin r, (A * S.X i).trace • S.Xtilde i +
    ∑ j : Fin d, (A * S.Y j).trace • (K j).transpose
  map_add' A B := by
    simp only [Matrix.add_mul, Matrix.trace_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c A := by
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_smul,
      Finset.smul_sum, RingHom.id_apply, smul_add]

private lemma trace_single_mul {n : ℕ} (a b : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.single a b (1 : ℂ) * M).trace = M b a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi.symm]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma choiMatrix_coneLinearMap {n r d : ℕ} (S : OperatorSystemSetup n r d)
    (K : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    choiMatrix (coneLinearMap S K) =
      (∑ i : Fin r, Matrix.kroneckerMap (· * ·) (S.X i) (S.Xtilde i).transpose +
        ∑ j : Fin d, Matrix.kroneckerMap (· * ·) (S.Y j) (K j)).transpose := by
  ext p q
  simp only [choiMatrix, coneLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_single_mul,
    Matrix.transpose_apply, Matrix.kroneckerMap_apply]

private lemma part1_cp_iff {n r d : ℕ} (S : OperatorSystemSetup n r d) :
    InCone S.X S.Y (fun i => (S.Xtilde i).transpose) ↔
      ∃ Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
        IsCompletelyPositive Ψ ∧
        (∀ A, HSOrth (VComplex S) A → Ψ A = 0) ∧
        (∀ u ∈ UComplex S, Ψ u = u) := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨coneLinearMap S K, ?_, ?_, ?_⟩
    · rw [isCompletelyPositive_iff_choi, choiMatrix_coneLinearMap]
      exact hK.transpose
    · intro A hA
      obtain ⟨hX, hY⟩ := (hsOrth_iff_trace_X_Y S A).mp hA
      simp [coneLinearMap, hX, hY]
    · intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i₀, rfl⟩
        simp only [coneLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : ∀ i : Fin r, (S.Xtilde i₀ * S.X i).trace = if i = i₀ then 1 else 0 := by
          intro i; rw [Matrix.trace_mul_comm]; exact S.trace_XX i i₀
        have h2 : ∀ j : Fin d, (S.Xtilde i₀ * S.Y j).trace = 0 := by
          intro j; rw [Matrix.trace_mul_comm]; exact S.trace_YX j i₀
        simp [h1, h2]
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy]
      · intro c x _ hx; rw [map_smul, hx]
  · rintro ⟨Ψ, hΨcp, hΨker, hΨU⟩
    let K : Fin d → Matrix (Fin n) (Fin n) ℂ := fun j => (Ψ (S.Ytilde j)).transpose
    refine ⟨K, ?_⟩
    have hEq : Ψ = coneLinearMap S K := by
      ext A c c'
      have hdecomp : A = projV S A + (A - projV S A) := by abel
      have hker : Ψ (A - projV S A) = 0 := hΨker _ (hsOrth_sub_projV S A)
      have hΨA : Ψ A = Ψ (projV S A) := by
        conv_lhs => rw [hdecomp]
        rw [map_add, hker, add_zero]
      have hU : ∀ i : Fin r, Ψ (S.Xtilde i) = S.Xtilde i := fun i =>
        hΨU (S.Xtilde i) (Submodule.subset_span ⟨i, rfl⟩)
      have hK' : ∀ j : Fin d, (K j).transpose = Ψ (S.Ytilde j) := fun j => by
        simp [K, Matrix.transpose_transpose]
      rw [hΨA]
      simp [projV, coneLinearMap, hU, hK']
    have hChoi : (choiMatrix (coneLinearMap S K)).PosSemidef := by
      rw [← hEq]
      exact cp_implies_choi_psd hΨcp
    rw [choiMatrix_coneLinearMap] at hChoi
    have hT := hChoi.transpose
    simpa [Matrix.transpose_transpose] using hT

private lemma part3_kraus_iff {n r d : ℕ} (S : OperatorSystemSetup n r d) :
    InCone S.X S.Y (fun i => (S.Xtilde i).transpose) ↔
      ∃ (m : ℕ) (B : Fin m → Matrix (Fin n) (Fin n) ℂ),
        (∀ A, HSOrth (VComplex S) A →
          ∑ t : Fin m, B t * A * (B t).conjTranspose = 0) ∧
        (∀ u ∈ UComplex S,
          ∑ t : Fin m, B t * u * (B t).conjTranspose = u) := by
  rw [part1_cp_iff]
  constructor
  · rintro ⟨Ψ, hΨcp, hΨker, hΨU⟩
    obtain ⟨m, B, hB⟩ := choi_psd_implies_kraus (cp_implies_choi_psd hΨcp)
    refine ⟨m, B, ?_, ?_⟩
    · intro A hA; rw [← hB A]; exact hΨker A hA
    · intro u hu; rw [← hB u]; exact hΨU u hu
  · rintro ⟨m, B, hker, hU⟩
    refine ⟨krausLinearMap B, kraus_implies_cp B (fun _ => rfl), hker, hU⟩

private lemma trace_kraus_adj {n m : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Xᴴ * ∑ t : Fin m, (B t)ᴴ * Y * B t).trace =
      ((∑ t : Fin m, B t * X * (B t)ᴴ)ᴴ * Y).trace := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  congr 1; ext t
  have hL : Xᴴ * ((B t)ᴴ * Y * B t) = (Xᴴ * (B t)ᴴ * Y) * B t := by simp [Matrix.mul_assoc]
  have hR : B t * (Xᴴ * (B t)ᴴ) * Y = B t * (Xᴴ * (B t)ᴴ * Y) := by simp [Matrix.mul_assoc]
  rw [hL, Matrix.trace_mul_comm, hR]

private lemma trace_kraus_adj_symm {n m : ℕ} (C : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Xᴴ * ∑ t : Fin m, (C t)ᴴ * Y * C t).trace =
      ((∑ t : Fin m, C t * X * (C t)ᴴ)ᴴ * Y).trace :=
  trace_kraus_adj C X Y

private lemma part2_dual_iff {n r d : ℕ} (S : OperatorSystemSetup n r d) :
    InCone S.X S.Y (fun i => (S.Xtilde i).transpose) ↔
      ∃ E : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
        IsCompletelyPositive E ∧
        (∀ A, E A ∈ VComplex S) ∧
        (∀ A, ∀ u ∈ UComplex S,
          (u.conjTranspose * E A).trace = (u.conjTranspose * A).trace) := by
  rw [part3_kraus_iff]
  constructor
  · rintro ⟨m, B, hker, hU⟩
    let E := krausLinearMap (fun t => (B t)ᴴ)
    refine ⟨E, kraus_implies_cp (fun t => (B t)ᴴ) (fun _ => rfl), ?_, ?_⟩
    · intro A
      refine mem_VComplex_of_hsOrth_zero S fun Z hZ => ?_
      have hEq : (Zᴴ * E A).trace = ((∑ t : Fin m, B t * Z * (B t)ᴴ)ᴴ * A).trace := by
        show (Zᴴ * ∑ t : Fin m, (B t)ᴴ * A * ((B t)ᴴ)ᴴ).trace = _
        simp_rw [Matrix.conjTranspose_conjTranspose]
        exact trace_kraus_adj B Z A
      rw [hEq, hker Z hZ]
      simp
    · intro A u hu
      have hEq : (uᴴ * E A).trace = ((∑ t : Fin m, B t * u * (B t)ᴴ)ᴴ * A).trace := by
        show (uᴴ * ∑ t : Fin m, (B t)ᴴ * A * ((B t)ᴴ)ᴴ).trace = _
        simp_rw [Matrix.conjTranspose_conjTranspose]
        exact trace_kraus_adj B u A
      rw [hEq, hU u hu]
  · rintro ⟨E, hEcp, hEran, hEU⟩
    obtain ⟨m, C, hC⟩ := choi_psd_implies_kraus (cp_implies_choi_psd hEcp)
    refine ⟨m, fun t => (C t)ᴴ, ?_, ?_⟩
    · intro A hA
      have hmain : ∀ W : Matrix (Fin n) (Fin n) ℂ,
          W = ∑ t : Fin m, (C t)ᴴ * A * C t → W = 0 := by
        intro W hW
        suffices h0 : (Wᴴ * W).trace = 0 from hs_inner_zero_self W h0
        have hEq : (Wᴴ * W).trace = ((E W)ᴴ * A).trace := by
          conv_lhs => arg 1; arg 2; rw [hW]
          rw [trace_kraus_adj_symm C W A, ← hC W]
        rw [hEq]
        exact hA (E W) (hEran W)
      simpa [Matrix.conjTranspose_conjTranspose] using
        hmain (∑ t : Fin m, (C t)ᴴ * A * C t) rfl
    · intro u hu
      have hmain : ∀ W : Matrix (Fin n) (Fin n) ℂ,
          W = ∑ t : Fin m, (C t)ᴴ * u * C t → W = u := by
        intro W hW
        suffices h0 : ((W - u)ᴴ * (W - u)).trace = 0 from sub_eq_zero.mp (hs_inner_zero_self _ h0)
        have hEq : ((W - u)ᴴ * W).trace = ((E (W - u))ᴴ * u).trace := by
          conv_lhs => arg 1; arg 2; rw [hW]
          rw [trace_kraus_adj_symm C (W - u) u, ← hC (W - u)]
        have hEq2 : ((E (W - u))ᴴ * u).trace = ((W - u)ᴴ * u).trace := by
          rw [trace_conjTranspose_eq_star, hEU (W - u) u hu, ← trace_conjTranspose_eq_star]
        rw [Matrix.mul_sub, Matrix.trace_sub, hEq, hEq2, sub_self]
      simpa [Matrix.conjTranspose_conjTranspose] using
        hmain (∑ t : Fin m, (C t)ᴴ * u * C t) rfl

/-! ### Section 5: Unital `*-Subalgebra` Projection, Part 4 (`d = 0`), and Part 5a -/

private def matToEuc (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) where
  toFun M := WithLp.toLp 2 (fun p : Fin n × Fin n => M p.1 p.2)
  invFun v := Matrix.of fun i j => v (i, j)
  left_inv M := by ext i j; rfl
  right_inv v := by ext p; rfl
  map_add' M N := by ext p; rfl
  map_smul' c M := by ext p; rfl

private lemma inner_matToEuc {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    inner ℂ (matToEuc n A) (matToEuc n B) = (Aᴴ * B).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [matToEuc, LinearEquiv.coe_mk, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.inner_apply]
  rw [Finset.sum_comm]
  congr 1; ext j; congr 1; ext i
  rw [mul_comm]
  rfl

private noncomputable def hsOrthProj {n : ℕ}
    (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin n)) := W.map (matToEuc n).toLinearMap
  haveI : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  (matToEuc n).symm.toLinearMap.comp (K.starProjection.toLinearMap.comp (matToEuc n).toLinearMap)

private lemma hsOrthProj_mem {n : ℕ} (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : hsOrthProj W A ∈ W := by
  let K := W.map (matToEuc n).toLinearMap
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hmem : K.starProjection (matToEuc n A) ∈ K :=
    Submodule.starProjection_apply_mem K (matToEuc n A)
  rcases hmem with ⟨B, hBW, hBeq⟩
  change (matToEuc n).symm (K.starProjection (matToEuc n A)) ∈ W
  rw [← hBeq]
  have hsymm : (matToEuc n).symm ((matToEuc n).toLinearMap B) = B :=
    (matToEuc n).symm_apply_apply B
  rw [hsymm]
  exact hBW

private lemma hsOrthProj_trace_eq {n : ℕ} (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ W) :
    (Bᴴ * hsOrthProj W A).trace = (Bᴴ * A).trace := by
  let K := W.map (matToEuc n).toLinearMap
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hBK : matToEuc n B ∈ K := ⟨B, hB, rfl⟩
  rw [← inner_matToEuc, ← inner_matToEuc]
  have hsub : inner ℂ (matToEuc n B) (matToEuc n A - matToEuc n (hsOrthProj W A)) = 0 := by
    have h1 : matToEuc n (hsOrthProj W A) = K.starProjection (matToEuc n A) := by
      simp [hsOrthProj, K]
    rw [h1]
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := K) (matToEuc n A)
    exact horth (matToEuc n B) hBK
  rw [inner_sub_right] at hsub
  exact (sub_eq_zero.mp hsub).symm

private lemma hsOrthProj_eq_self {n : ℕ} (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ W) : hsOrthProj W A = A := by
  have hdiff : hsOrthProj W A - A ∈ W := Submodule.sub_mem _ (hsOrthProj_mem W A) hA
  have h0 : ((hsOrthProj W A - A)ᴴ * (hsOrthProj W A - A)).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hsOrthProj_trace_eq W A hdiff, sub_self]
  exact sub_eq_zero.mp (hs_inner_zero_self _ h0)

private lemma hsOrthProj_eq_zero_of_hsOrth {n : ℕ}
    (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : HSOrth W A) : hsOrthProj W A = 0 := by
  have h0 : ((hsOrthProj W A)ᴴ * hsOrthProj W A).trace = 0 := by
    rw [hsOrthProj_trace_eq W A (hsOrthProj_mem W A)]
    exact hA (hsOrthProj W A) (hsOrthProj_mem W A)
  exact hs_inner_zero_self _ h0

private def evalLinFactors {N : ℕ} : List ℝ → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ
  | [], _ => 1
  | c :: cs, H => (H - (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * evalLinFactors cs H

private lemma evalLinFactors_mem {N : ℕ} {W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)}
    (hW : IsStarSubalgebra W) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H ∈ W) :
    ∀ cs : List ℝ, evalLinFactors cs H ∈ W
  | [] => hW.1
  | _ :: cs =>
    hW.2.2 _ (Submodule.sub_mem _ hH (Submodule.smul_mem _ _ hW.1)) _
      (evalLinFactors_mem hW hH cs)

private lemma unitary_conj_hermitian_diag {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    let U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    Uᴴ * H * U = Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
  intro U
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  calc
    Uᴴ * H * U = (Uᴴ * U) * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * (Uᴴ * U) := by
      conv_lhs => rw [hspec]
      simp [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
      rw [hU_left, Matrix.one_mul, Matrix.mul_one]

private lemma evalLinFactors_conj_diag {N : ℕ} (cs : List ℝ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    let U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    Uᴴ * evalLinFactors cs H * U =
      Matrix.diagonal (fun k => (((cs.map fun c => hH.eigenvalues k - c).prod : ℝ) : ℂ)) := by
  intro U
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hDiag : Uᴴ * H * U = Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) :=
    unitary_conj_hermitian_diag hH
  induction cs with
  | nil => simp [evalLinFactors, hU_left]
  | cons c cs ih =>
    simp only [evalLinFactors, List.map_cons, List.prod_cons, Complex.ofReal_mul,
      Complex.ofReal_sub]
    calc
      Uᴴ * ((H - (c : ℂ) • 1) * evalLinFactors cs H) * U
          = (Uᴴ * (H - (c : ℂ) • 1) * U) * (Uᴴ * evalLinFactors cs H * U) := by
            calc
              Uᴴ * ((H - (c : ℂ) • 1) * evalLinFactors cs H) * U
                  = Uᴴ * (H - (c : ℂ) • 1) * (U * Uᴴ) * evalLinFactors cs H * U := by
                    rw [hU_right]; simp [Matrix.mul_assoc]
              _ = (Uᴴ * (H - (c : ℂ) • 1) * U) * (Uᴴ * evalLinFactors cs H * U) := by
                    simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ) - (c : ℂ)) *
            Matrix.diagonal (fun k => (((cs.map fun x => hH.eigenvalues k - x).prod : ℝ) : ℂ)) := by
            rw [ih]
            congr 1
            rw [Matrix.mul_sub, Matrix.sub_mul, hDiag, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, hU_left]
            ext i j
            simp [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs <;> simp
      _ = Matrix.diagonal (fun k =>
            ((hH.eigenvalues k : ℂ) - (c : ℂ)) *
              (((cs.map fun x => hH.eigenvalues k - x).prod : ℝ) : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal]

private lemma posSemidef_of_trace_quad_nonneg_in_starSubalgebra {N : ℕ}
    {W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)} (hW : IsStarSubalgebra W)
    {H : Matrix (Fin N) (Fin N) ℂ} (hHmem : H ∈ W) (hH : H.IsHermitian)
    (htr : ∀ B ∈ W, 0 ≤ (Bᴴ * H * B).trace) :
    H.PosSemidef := by
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change 0 ≤ hH.eigenvalues i
  let S : Finset (Fin N) := Finset.univ.filter fun j => hH.eigenvalues j ≠ hH.eigenvalues i
  let cs : List ℝ := S.toList.map hH.eigenvalues
  let Q : Matrix (Fin N) (Fin N) ℂ := evalLinFactors cs H
  have hQmem : Q ∈ W := evalLinFactors_mem hW hHmem cs
  have htrQ : 0 ≤ (Qᴴ * H * Q).trace := htr Q hQmem
  let U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU_right : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let d : Fin N → ℝ := fun k => (cs.map fun c => hH.eigenvalues k - c).prod
  have hQU : Uᴴ * Q * U = Matrix.diagonal (fun k => (d k : ℂ)) :=
    evalLinFactors_conj_diag cs hH
  have hQHU : Uᴴ * Qᴴ * U = Matrix.diagonal (fun k => (d k : ℂ)) := by
    have h1 : (Uᴴ * Q * U)ᴴ = Matrix.diagonal (fun k => (d k : ℂ)) := by
      rw [hQU, diagonal_real_conjTranspose]
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h1
  have hHU : Uᴴ * H * U = Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) :=
    unitary_conj_hermitian_diag hH
  have hTrEq : (Qᴴ * H * Q).trace =
      (((∑ k : Fin N, d k ^ 2) * hH.eigenvalues i : ℝ) : ℂ) := by
    have h1 : (Qᴴ * H * Q).trace = (Uᴴ * (Qᴴ * H * Q) * U).trace := by
      calc
        (Qᴴ * H * Q).trace = ((Qᴴ * H * Q) * (U * Uᴴ)).trace := by rw [hU_right, Matrix.mul_one]
        _ = (((Qᴴ * H * Q) * U) * Uᴴ).trace := by simp [Matrix.mul_assoc]
        _ = (Uᴴ * ((Qᴴ * H * Q) * U)).trace := Matrix.trace_mul_comm _ _
        _ = (Uᴴ * (Qᴴ * H * Q) * U).trace := by simp [Matrix.mul_assoc]
    have h2 : Uᴴ * (Qᴴ * H * Q) * U =
        (Uᴴ * Qᴴ * U) * (Uᴴ * H * U) * (Uᴴ * Q * U) := by
      calc
        Uᴴ * (Qᴴ * H * Q) * U
            = Uᴴ * Qᴴ * (U * Uᴴ) * H * (U * Uᴴ) * Q * U := by
              rw [hU_right]; simp [Matrix.mul_assoc]
        _ = (Uᴴ * Qᴴ * U) * (Uᴴ * H * U) * (Uᴴ * Q * U) := by simp [Matrix.mul_assoc]
    rw [h1, h2, hQHU, hHU, hQU, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    push_cast
    rw [Finset.sum_mul]
    congr 1; ext k
    by_cases hk : hH.eigenvalues k = hH.eigenvalues i
    · rw [hk]; ring
    · have hdk : d k = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_map]
        refine ⟨hH.eigenvalues k, ?_, sub_self _⟩
        rw [List.mem_map]
        refine ⟨k, ?_, rfl⟩
        rw [Finset.mem_toList]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      simp [hdk]
  have hdi_ne : d i ≠ 0 := by
    apply List.prod_ne_zero
    intro h0
    rw [List.mem_map] at h0
    rcases h0 with ⟨c, hc, hsub⟩
    rw [List.mem_map] at hc
    rcases hc with ⟨j, hj, rfl⟩
    rw [Finset.mem_toList] at hj
    exact (Finset.mem_filter.mp hj).2 (sub_eq_zero.mp hsub).symm
  have hsum_pos : 0 < ∑ k : Fin N, d k ^ 2 := by
    have hpos : 0 < d i ^ 2 := sq_pos_of_ne_zero hdi_ne
    have hle : d i ^ 2 ≤ ∑ k : Fin N, d k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (d k)) (Finset.mem_univ i)
    linarith
  rw [hTrEq] at htrQ
  have hre : 0 ≤ (∑ k : Fin N, d k ^ 2) * hH.eigenvalues i := by
    have h := (Complex.le_def.mp htrQ).1
    rw [Complex.ofReal_re, Complex.zero_re] at h
    exact h
  nlinarith

private lemma hsOrthProj_cp_of_starSubalgebra {n : ℕ}
    {A : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} (hA : IsStarSubalgebra A) :
    IsCompletelyPositive (hsOrthProj A) := by
  intro k M hM
  let e : Fin k × Fin n ≃ Fin (k * n) := finProdFinEquiv
  let blk : Matrix (Fin (k * n)) (Fin (k * n)) ℂ → Fin k → Fin k → Matrix (Fin n) (Fin n) ℂ :=
    fun X a b => Matrix.of fun u v => X (e (a, u)) (e (b, v))
  let W : Submodule ℂ (Matrix (Fin (k * n)) (Fin (k * n)) ℂ) :=
    { carrier := {X | ∀ a b : Fin k, blk X a b ∈ A}
      add_mem' := fun {X Y} hX hY a b => by
        have : blk (X + Y) a b = blk X a b + blk Y a b := by ext u v; rfl
        rw [this]; exact Submodule.add_mem A (hX a b) (hY a b)
      zero_mem' := fun a b => by
        have : blk 0 a b = 0 := by ext u v; rfl
        rw [this]; exact Submodule.zero_mem A
      smul_mem' := fun c {X} hX a b => by
        have : blk (c • X) a b = c • blk X a b := by ext u v; rfl
        rw [this]; exact Submodule.smul_mem A c (hX a b) }
  have hW : IsStarSubalgebra W := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      by_cases hab : a = b
      · subst hab
        have : blk 1 a a = 1 := by ext u v; simp [blk, Matrix.one_apply]
        rw [this]; exact hA.1
      · have : blk 1 a b = 0 := by ext u v; simp [blk, hab]
        rw [this]; exact Submodule.zero_mem A
    · intro X hX a b
      have : blk Xᴴ a b = (blk X b a)ᴴ := by ext u v; simp [blk, Matrix.conjTranspose_apply]
      rw [this]; exact hA.2.1 _ (hX b a)
    · intro X hX Y hY a b
      have : blk (X * Y) a b = ∑ r : Fin k, blk X a r * blk Y r b := by
        ext u v
        simp only [blk, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      rw [this]
      exact Submodule.sum_mem A fun r _ => hA.2.2 _ (hX a r) _ (hY r b)
  let H0 : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ := amp (hsOrthProj A) M
  let H : Matrix (Fin (k * n)) (Fin (k * n)) ℂ := Matrix.of fun i j => H0 (e.symm i) (e.symm j)
  have hHmem : H ∈ W := by
    intro a b
    have : blk H a b = hsOrthProj A (Matrix.of fun u v => M (a, u) (b, v)) := by
      ext u v; simp [blk, H, H0, amp]
    rw [this]; exact hsOrthProj_mem A _
  have hP_herm : ∀ X : Matrix (Fin n) (Fin n) ℂ, (hsOrthProj A X)ᴴ = hsOrthProj A Xᴴ := by
    intro X
    have hmem : (hsOrthProj A X)ᴴ - hsOrthProj A Xᴴ ∈ A :=
      Submodule.sub_mem _ (hA.2.1 _ (hsOrthProj_mem A X)) (hsOrthProj_mem A Xᴴ)
    have htr : ∀ B ∈ A, (Bᴴ * (hsOrthProj A X)ᴴ).trace = (Bᴴ * hsOrthProj A Xᴴ).trace := by
      intro B hB
      rw [hsOrthProj_trace_eq A Xᴴ hB]
      have h1 : (Bᴴ * (hsOrthProj A X)ᴴ).trace = star ((B * hsOrthProj A X).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.trace_mul_comm]
      have h2 : (Bᴴ * Xᴴ).trace = star ((B * X).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.trace_mul_comm]
      rw [h1, h2]
      congr 1
      simpa [Matrix.conjTranspose_conjTranspose] using hsOrthProj_trace_eq A X (hA.2.1 B hB)
    have h0 : (((hsOrthProj A X)ᴴ - hsOrthProj A Xᴴ)ᴴ *
        ((hsOrthProj A X)ᴴ - hsOrthProj A Xᴴ)).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub, htr _ hmem, sub_self]
    exact sub_eq_zero.mp (hs_inner_zero_self _ h0)
  have hH0_herm : H0.IsHermitian := by
    ext p q
    have hMh : Mᴴ = M := hM.isHermitian
    have hblk : (Matrix.of fun a b => M (q.1, a) (p.1, b))ᴴ =
        Matrix.of fun a b => M (p.1, a) (q.1, b) := by
      ext a b
      have := congr_fun (congr_fun hMh (p.1, a)) (q.1, b)
      simpa [Matrix.conjTranspose_apply] using this
    have h1 := congr_fun (congr_fun (hP_herm (Matrix.of fun a b => M (q.1, a) (p.1, b))) p.2) q.2
    rw [hblk] at h1
    simpa [H0, amp, Matrix.conjTranspose_apply] using h1
  have hH_herm : H.IsHermitian := by
    ext i j
    have := congr_fun (congr_fun hH0_herm (e.symm i)) (e.symm j)
    simpa [H, Matrix.conjTranspose_apply] using this
  have hH_psd : H.PosSemidef := by
    refine posSemidef_of_trace_quad_nonneg_in_starSubalgebra hW hHmem hH_herm fun B hB => ?_
    let B0 : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ := Matrix.of fun p q => B (e p) (e q)
    let C : Matrix (Fin (k * n)) (Fin (k * n)) ℂ := B * Bᴴ
    have hCmem : C ∈ W := hW.2.2 B hB Bᴴ (hW.2.1 B hB)
    have hTrEq : (Bᴴ * H * B).trace = (B0ᴴ * M * B0).trace := by
      have h1 : (Bᴴ * H * B).trace = (Cᴴ * H).trace := by
        have hCh : Cᴴ = C := by simp [C, Matrix.conjTranspose_mul]
        rw [hCh, Matrix.trace_mul_comm, Matrix.mul_assoc]
      have h2 : (B0ᴴ * M * B0).trace = ((B0 * B0ᴴ)ᴴ * M).trace := by
        have hCh : (B0 * B0ᴴ)ᴴ = B0 * B0ᴴ := by simp [Matrix.conjTranspose_mul]
        rw [hCh, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [h1, h2]
      have hC0 : (B0 * B0ᴴ)ᴴ = Matrix.of fun p q => Cᴴ (e p) (e q) := by
        ext p q
        simp only [B0, C, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.mul_apply]
        rw [← Equiv.sum_comp e]
      rw [hC0]
      have hL : (Cᴴ * H).trace = ∑ a : Fin k, ∑ b : Fin k,
          ((blk C b a)ᴴ * hsOrthProj A (Matrix.of fun v u => M (b, v) (a, u))).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, H, Matrix.of_apply,
          Matrix.conjTranspose_apply]
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        congr 1; ext a
        conv_lhs =>
          arg 2; ext u
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        congr 1; ext b
        simp [blk, H0, amp]
      have hR : ((Matrix.of fun p q => Cᴴ (e p) (e q)) * M).trace = ∑ a : Fin k, ∑ b : Fin k,
          ((blk C b a)ᴴ * (Matrix.of fun v u => M (b, v) (a, u))).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
          Matrix.conjTranspose_apply]
        rw [Fintype.sum_prod_type]
        congr 1; ext a
        conv_lhs =>
          arg 2; ext u
          rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rfl
      rw [hL, hR]
      congr 1; ext a; congr 1; ext b
      exact hsOrthProj_trace_eq A _ (hCmem b a)
    rw [hTrEq]
    exact (hM.conjTranspose_mul_mul_same B0).trace_nonneg
  change H0.PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH0_herm, fun x => ?_⟩
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH_psd).2 (fun i => x (e.symm i))
  have heq : star x ⬝ᵥ H0.mulVec x =
      star (fun i => x (e.symm i)) ⬝ᵥ H.mulVec (fun i => x (e.symm i)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, H, Matrix.of_apply]
    rw [← Equiv.sum_comp e]
    congr 1; ext p
    have h1 : star (x (e.symm (e p))) = star (x p) := by simp
    have h2 : (∑ j : Fin (k * n), H0 (e.symm (e p)) (e.symm j) * x (e.symm j)) =
        ∑ q : Fin k × Fin n, H0 p q * x q := by
      rw [← Equiv.sum_comp e]; simp
    rw [h1, h2]
  rw [heq]
  exact hpsd

private lemma star_dotProduct_mulVec_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → ℂ) :
    star x ⬝ᵥ M.mulVec y = star (Mᴴ.mulVec x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec]
  have h : Matrix.vecMul (star x) M = star (Mᴴ.mulVec x) := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      (Matrix.vecMul_conjTranspose Mᴴ (star x))
  rw [h]

private lemma sum_mulVec_eq {n m : ℕ} (F : Fin m → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (∑ t : Fin m, F t).mulVec v = ∑ t : Fin m, (F t).mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma star_dotProduct_self_eq_sum_norm_sq {n : ℕ} (u : Fin n → ℂ) :
    star u ⬝ᵥ u = ((∑ i : Fin n, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  congr 1; ext i
  rw [RCLike.star_def, Complex.conj_mul']

private lemma kadison_schwarz_kraus {n m : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (h1 : ∑ t : Fin m, B t * (B t)ᴴ = 1)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (krausLinearMap B (Aᴴ * A) - (krausLinearMap B A)ᴴ * krausLinearMap B A).PosSemidef := by
  let Ψ := krausLinearMap B
  have hHerm : (Ψ (Aᴴ * A) - (Ψ A)ᴴ * Ψ A).IsHermitian := by
    have h1' : (Ψ (Aᴴ * A))ᴴ = Ψ (Aᴴ * A) := by
      simp [Ψ, krausLinearMap, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    have h2' : ((Ψ A)ᴴ * Ψ A)ᴴ = (Ψ A)ᴴ * Ψ A := by simp [Matrix.conjTranspose_mul]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, h1', h2']
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  let u : Fin n → ℂ := (Ψ A).mulVec v
  let w : Fin m → Fin n → ℂ := fun t => A.mulVec ((B t)ᴴ.mulVec v)
  let z : Fin m → Fin n → ℂ := fun t => (B t)ᴴ.mulVec u
  have hu_norm : star v ⬝ᵥ ((Ψ A)ᴴ * Ψ A).mulVec v =
      ((∑ i : Fin n, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, star_dotProduct_mulVec_eq, Matrix.conjTranspose_conjTranspose]
    exact star_dotProduct_self_eq_sum_norm_sq u
  have hz_norm : ∑ t : Fin m, ∑ j : Fin n, ‖z t j‖ ^ 2 = ∑ i : Fin n, ‖u i‖ ^ 2 := by
    have hC : ((∑ t : Fin m, ∑ j : Fin n, ‖z t j‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin n, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      have hL : ((∑ t : Fin m, ∑ j : Fin n, ‖z t j‖ ^ 2 : ℝ) : ℂ) =
          ∑ t : Fin m, star u ⬝ᵥ (B t * (B t)ᴴ).mulVec u := by
        rw [Complex.ofReal_sum]
        congr 1; ext t
        rw [← Matrix.mulVec_mulVec, star_dotProduct_mulVec_eq]
        exact (star_dotProduct_self_eq_sum_norm_sq (z t)).symm
      have hR : ∑ t : Fin m, star u ⬝ᵥ (B t * (B t)ᴴ).mulVec u = star u ⬝ᵥ u := by
        rw [← dotProduct_sum, ← sum_mulVec_eq, h1, Matrix.one_mulVec]
      rw [hL, hR, star_dotProduct_self_eq_sum_norm_sq u]
    exact Complex.ofReal_injective hC
  have hw_norm : star v ⬝ᵥ (Ψ (Aᴴ * A)).mulVec v =
      ((∑ t : Fin m, ∑ j : Fin n, ‖w t j‖ ^ 2 : ℝ) : ℂ) := by
    change star v ⬝ᵥ (∑ t : Fin m, B t * (Aᴴ * A) * (B t)ᴴ).mulVec v = _
    rw [sum_mulVec_eq, dotProduct_sum, Complex.ofReal_sum]
    congr 1; ext t
    have hassoc : B t * (Aᴴ * A) * (B t)ᴴ = (A * (B t)ᴴ)ᴴ * (A * (B t)ᴴ) := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hassoc, ← Matrix.mulVec_mulVec, star_dotProduct_mulVec_eq,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec]
    exact star_dotProduct_self_eq_sum_norm_sq (w t)
  have hu_eq_zw : ((∑ i : Fin n, ‖u i‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Fin m × Fin n, star (z p.1 p.2) * w p.1 p.2 := by
    rw [← star_dotProduct_self_eq_sum_norm_sq u]
    have hu_sum : u = ∑ t : Fin m, (B t).mulVec (w t) := by
      change (∑ t : Fin m, B t * A * (B t)ᴴ).mulVec v = _
      rw [sum_mulVec_eq]
      congr 1; ext t
      simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    conv_lhs => arg 2; rw [hu_sum]
    rw [dotProduct_sum, Fintype.sum_prod_type]
    congr 1; ext t
    rw [star_dotProduct_mulVec_eq]
    rfl
  have hCS : (∑ i : Fin n, ‖u i‖ ^ 2) ^ 2 ≤
      (∑ i : Fin n, ‖u i‖ ^ 2) * (∑ t : Fin m, ∑ j : Fin n, ‖w t j‖ ^ 2) := by
    have hle1 : ∑ i : Fin n, ‖u i‖ ^ 2 ≤
        ∑ p : Fin m × Fin n, ‖z p.1 p.2‖ * ‖w p.1 p.2‖ := by
      have hnorm : ‖((∑ i : Fin n, ‖u i‖ ^ 2 : ℝ) : ℂ)‖ = ∑ i : Fin n, ‖u i‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [← hnorm, hu_eq_zw]
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_mul, RCLike.star_def, Complex.norm_conj]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
      (fun p => ‖z p.1 p.2‖) (fun p => ‖w p.1 p.2‖)
    have hnn : 0 ≤ ∑ i : Fin n, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq1 : (∑ i : Fin n, ‖u i‖ ^ 2) ^ 2 ≤
        (∑ p : Fin m × Fin n, ‖z p.1 p.2‖ * ‖w p.1 p.2‖) ^ 2 :=
      pow_le_pow_left₀ hnn hle1 2
    have hzprod : ∑ p : Fin m × Fin n, ‖z p.1 p.2‖ ^ 2 = ∑ i : Fin n, ‖u i‖ ^ 2 := by
      rw [Fintype.sum_prod_type, hz_norm]
    have hwprod : ∑ p : Fin m × Fin n, ‖w p.1 p.2‖ ^ 2 =
        ∑ t : Fin m, ∑ j : Fin n, ‖w t j‖ ^ 2 :=
      Fintype.sum_prod_type _
    rw [hzprod, hwprod] at hsq
    exact le_trans hsq1 hsq
  have hreal_ineq : ∑ i : Fin n, ‖u i‖ ^ 2 ≤ ∑ t : Fin m, ∑ j : Fin n, ‖w t j‖ ^ 2 := by
    by_cases h0 : ∑ i : Fin n, ‖u i‖ ^ 2 = 0
    · rw [h0]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hpos : 0 < ∑ i : Fin n, ‖u i‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
      nlinarith
  have hsub : star v ⬝ᵥ (Ψ (Aᴴ * A) - (Ψ A)ᴴ * Ψ A).mulVec v =
      (((∑ t : Fin m, ∑ j : Fin n, ‖w t j‖ ^ 2) - ∑ i : Fin n, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hw_norm, hu_norm, Complex.ofReal_sub]
  rw [hsub, Complex.le_def]
  exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact sub_nonneg.mpr hreal_ineq,
    by rw [Complex.zero_im, Complex.ofReal_im]⟩

private lemma part5a_sufficient {n r d : ℕ} (S : OperatorSystemSetup n r d)
    (h : ∃ A : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
      IsStarSubalgebra A ∧ UComplex S ≤ A ∧ A ≤ VComplex S) :
    InCone S.X S.Y (fun i => (S.Xtilde i).transpose) := by
  rcases h with ⟨A, hA, hUA, hAV⟩
  rw [part1_cp_iff]
  refine ⟨hsOrthProj A, hsOrthProj_cp_of_starSubalgebra hA, ?_, ?_⟩
  · intro M hM
    exact hsOrthProj_eq_zero_of_hsOrth A fun B hB => hM B (hAV hB)
  · intro u hu
    exact hsOrthProj_eq_self A (hUA hu)

private lemma part4_d0_iff {n r : ℕ} (S : OperatorSystemSetup n r 0) :
    InCone S.X S.Y (fun i => (S.Xtilde i).transpose) ↔ IsStarSubalgebra (VComplex S) := by
  have hUV : UComplex S = VComplex S := by
    apply le_antisymm (UComplex_le_VComplex S)
    intro M hM
    have hEq := projV_eq_self_of_mem S hM
    rw [← hEq]
    simp only [projV, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  constructor
  · intro hIn
    rw [part3_kraus_iff] at hIn
    rcases hIn with ⟨m, B, hker, hU⟩
    let Ψ := krausLinearMap B
    have hΨV : ∀ M ∈ VComplex S, Ψ M = M := fun M hM => hU M (hUV.symm ▸ hM)
    have hΨker : ∀ M, HSOrth (VComplex S) M → Ψ M = 0 := hker
    have h1 : ∑ t : Fin m, B t * (B t)ᴴ = 1 := by
      have := hΨV 1 (one_mem_VComplex S)
      simpa [Ψ, krausLinearMap, Matrix.mul_one] using this
    have hΨ_eq_proj : ∀ M : Matrix (Fin n) (Fin n) ℂ, Ψ M = projV S M := by
      intro M
      have hdecomp : M = projV S M + (M - projV S M) := by abel
      conv_lhs => rw [hdecomp]
      rw [map_add, hΨV _ (projV_mem_VComplex S M), hΨker _ (hsOrth_sub_projV S M), add_zero]
    have hΨ_tr : ∀ M : Matrix (Fin n) (Fin n) ℂ, (Ψ M).trace = M.trace := by
      intro M
      have horth := hsOrth_sub_projV S M 1 (one_mem_VComplex S)
      rw [← hΨ_eq_proj M] at horth
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_sub, sub_eq_zero] at horth
      exact horth.symm
    have hsq : ∀ A ∈ VComplex S, Aᴴ * A ∈ VComplex S := by
      intro A hA
      have hKS : (Ψ (Aᴴ * A) - (Ψ A)ᴴ * Ψ A).PosSemidef := kadison_schwarz_kraus B h1 A
      rw [hΨV A hA] at hKS
      have htr0 : (Ψ (Aᴴ * A) - Aᴴ * A).trace = 0 := by
        rw [Matrix.trace_sub, hΨ_tr, sub_self]
      have heq0 : Ψ (Aᴴ * A) - Aᴴ * A = 0 := hKS.trace_eq_zero_iff.mp htr0
      have heq : Aᴴ * A = projV S (Aᴴ * A) := by
        rw [← hΨ_eq_proj]
        exact (sub_eq_zero.mp heq0).symm
      rw [heq]
      exact projV_mem_VComplex S _
    refine ⟨one_mem_VComplex S, fun A hA => VComplex_conjTranspose S hA, ?_⟩
    intro A hA B hB
    have hAh : Aᴴ ∈ VComplex S := VComplex_conjTranspose S hA
    have hp1 := hsq (Aᴴ + B) (Submodule.add_mem _ hAh hB)
    have hp2 := hsq (Aᴴ - B) (Submodule.sub_mem _ hAh hB)
    have hp3 := hsq (Aᴴ + Complex.I • B) (Submodule.add_mem _ hAh (Submodule.smul_mem _ _ hB))
    have hp4 := hsq (Aᴴ - Complex.I • B) (Submodule.sub_mem _ hAh (Submodule.smul_mem _ _ hB))
    have hpol :
        (4 : ℂ) • (A * B) =
          (Aᴴ + B)ᴴ * (Aᴴ + B) - (Aᴴ - B)ᴴ * (Aᴴ - B) -
          Complex.I • ((Aᴴ + Complex.I • B)ᴴ * (Aᴴ + Complex.I • B)) +
          Complex.I • ((Aᴴ - Complex.I • B)ᴴ * (Aᴴ - Complex.I • B)) := by
      ext i j
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, RCLike.star_def, Complex.conj_I]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination
        (A * B) i j * (2 * hI) + (Bᴴ * Aᴴ) i j * (-2 * hI) +
        (Bᴴ * B) i j * (-(Complex.I * hI) + Complex.I * hI)
    have h4mem : (4 : ℂ) • (A * B) ∈ VComplex S := by
      rw [hpol]
      exact Submodule.add_mem _
        (Submodule.sub_mem _ (Submodule.sub_mem _ hp1 hp2) (Submodule.smul_mem _ _ hp3))
        (Submodule.smul_mem _ _ hp4)
    have hinv : ((1 / 4 : ℂ) • ((4 : ℂ) • (A * B))) = A * B := by
      rw [smul_smul]; norm_num
    rw [← hinv]
    exact Submodule.smul_mem _ _ h4mem
  · intro hAlg
    exact part5a_sufficient S ⟨VComplex S, hAlg, hUV.le, le_rfl⟩

/-! ### Section 6: Explicit Witnesses for Parts 5b (`4 × 4`) and 5c (`3 × 3`) -/

private def blk4 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 2 then 0 else B ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

private def blk4BL (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then 0
    else if hj : j.val < 2 then C ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩ else 0

private lemma blk4_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (blk4 A B)ᴴ = blk4 Aᴴ Bᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blk4, Matrix.conjTranspose_apply]

private lemma blk4_isHermitian {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (blk4 A B).IsHermitian := by
  rw [Matrix.IsHermitian, blk4_conjTranspose, hA, hB]

private lemma blk4_smul (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    c • blk4 A B = blk4 (c • A) (c • B) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blk4]

private lemma blk4_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blk4 A₁ B₁ * blk4 A₂ B₂ = blk4 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private lemma blk4_trace (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (blk4 A B).trace = A.trace + B.trace := by
  simp [blk4, Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

private lemma blk4_one : blk4 1 1 = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk4]

private lemma blk4_add (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blk4 A₁ B₁ + blk4 A₂ B₂ = blk4 (A₁ + A₂) (B₁ + B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk4]

private lemma blk4_sub (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blk4 A₁ B₁ - blk4 A₂ B₂ = blk4 (A₁ - A₂) (B₁ - B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk4]

private lemma blk4BL_mul_blk4_mul_conjTranspose (C A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blk4BL C * blk4 A B * (blk4BL C)ᴴ = blk4 0 (C * A * Cᴴ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk4, blk4BL, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]

private lemma blk4_10_mul_zero {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hUL : ∀ a b : Fin 2, A ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = 0) :
    blk4 1 0 * A * (blk4 1 0)ᴴ = 0 := by
  have h00 : A 0 0 = 0 := hUL 0 0
  have h01 : A 0 1 = 0 := hUL 0 1
  have h10 : A 1 0 = 0 := hUL 1 0
  have h11 : A 1 1 = 0 := hUL 1 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      h00, h01, h10, h11]

private lemma blk4BL_mul_zero (C : Matrix (Fin 2) (Fin 2) ℂ) {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hUL : ∀ a b : Fin 2, A ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = 0) :
    blk4BL C * A * (blk4BL C)ᴴ = 0 := by
  have h00 : A 0 0 = 0 := hUL 0 0
  have h01 : A 0 1 = 0 := hUL 0 1
  have h10 : A 1 0 = 0 := hUL 1 0
  have h11 : A 1 1 = 0 := hUL 1 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk4BL, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      h00, h01, h10, h11]

private lemma isHermitian_real_smul {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA]
  simp

private def sigX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def sigY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
private def sigZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private lemma sigX_herm : sigX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigX, Matrix.conjTranspose_apply]

private lemma sigY_herm : sigY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigY, Matrix.conjTranspose_apply]

private lemma sigZ_herm : sigZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigZ, Matrix.conjTranspose_apply]

private noncomputable def ex4Xtilde : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => blk4 1 1
  | 1 => blk4 sigX (((1 / 2 : ℝ) : ℂ) • sigX)
  | 2 => blk4 sigY 0
  | 3 => blk4 sigZ (((1 / 2 : ℝ) : ℂ) • sigZ)

private noncomputable def ex4X : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => ((1 / 4 : ℝ) : ℂ) • ex4Xtilde 0
  | 1 => ((2 / 5 : ℝ) : ℂ) • ex4Xtilde 1
  | 2 => ((1 / 2 : ℝ) : ℂ) • ex4Xtilde 2
  | 3 => ((2 / 5 : ℝ) : ℂ) • ex4Xtilde 3

private noncomputable def ex4Y : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => blk4 (-1) 1
  | 1 => blk4 (((-1 / 2 : ℝ) : ℂ) • sigX) sigX
  | 2 => blk4 (((-1 / 2 : ℝ) : ℂ) • sigZ) sigZ

private noncomputable def ex4Ytilde : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => ((1 / 4 : ℝ) : ℂ) • ex4Y 0
  | 1 => ((2 / 5 : ℝ) : ℂ) • ex4Y 1
  | 2 => ((2 / 5 : ℝ) : ℂ) • ex4Y 2

private lemma ex4Xtilde_herm (i : Fin 4) : (ex4Xtilde i).IsHermitian := by
  fin_cases i
  · exact blk4_isHermitian Matrix.isHermitian_one Matrix.isHermitian_one
  · exact blk4_isHermitian sigX_herm (isHermitian_real_smul _ sigX_herm)
  · exact blk4_isHermitian sigY_herm Matrix.isHermitian_zero
  · exact blk4_isHermitian sigZ_herm (isHermitian_real_smul _ sigZ_herm)

private lemma ex4Y_herm (j : Fin 3) : (ex4Y j).IsHermitian := by
  fin_cases j
  · exact blk4_isHermitian (by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_one]) Matrix.isHermitian_one
  · exact blk4_isHermitian (isHermitian_real_smul _ sigX_herm) sigX_herm
  · exact blk4_isHermitian (isHermitian_real_smul _ sigZ_herm) sigZ_herm

private noncomputable def ex4Setup : OperatorSystemSetup 4 4 3 where
  X := ex4X
  Y := ex4Y
  Xtilde := ex4Xtilde
  Ytilde := ex4Ytilde
  X_herm := fun i => by
    fin_cases i <;> exact isHermitian_real_smul _ (ex4Xtilde_herm _)
  Y_herm := ex4Y_herm
  Xtilde_herm := ex4Xtilde_herm
  Ytilde_herm := fun j => by
    fin_cases j <;> exact isHermitian_real_smul _ (ex4Y_herm _)
  one_mem := by
    have h0 : (1 : Matrix (Fin 4) (Fin 4) ℂ) = (4 : ℝ) • ex4X 0 := by
      rw [← blk4_one]
      ext a b
      simp [ex4X, ex4Xtilde, Complex.real_smul]
    rw [h0]
    exact Submodule.smul_mem _ (4 : ℝ) (Submodule.subset_span (Or.inl ⟨0, rfl⟩))
  Xtilde_mem := by
    rintro ⟨i, hi⟩
    interval_cases i
    · have h : ex4Xtilde 0 = (4 : ℝ) • ex4X 0 := by
        ext a b; simp [ex4X, Complex.real_smul]
      change ex4Xtilde 0 ∈ _
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨0, rfl⟩))
    · have h : ex4Xtilde 1 = (5 / 2 : ℝ) • ex4X 1 := by
        ext a b; simp [ex4X, Complex.real_smul]; ring
      change ex4Xtilde 1 ∈ _
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨1, rfl⟩))
    · have h : ex4Xtilde 2 = (2 : ℝ) • ex4X 2 := by
        ext a b; simp [ex4X, Complex.real_smul]
      change ex4Xtilde 2 ∈ _
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨2, rfl⟩))
    · have h : ex4Xtilde 3 = (5 / 2 : ℝ) • ex4X 3 := by
        ext a b; simp [ex4X, Complex.real_smul]; ring
      change ex4Xtilde 3 ∈ _
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨3, rfl⟩))
  Ytilde_mem := by
    rintro ⟨j, hj⟩
    interval_cases j
    · have h : ex4Ytilde 0 = (1 / 4 : ℝ) • ex4Y 0 := by
        ext a b; simp [ex4Ytilde, Complex.real_smul]
      change ex4Ytilde 0 ∈ _
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
    · have h : ex4Ytilde 1 = (2 / 5 : ℝ) • ex4Y 1 := by
        ext a b; simp [ex4Ytilde, Complex.real_smul]
      change ex4Ytilde 1 ∈ _
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨1, rfl⟩))
    · have h : ex4Ytilde 2 = (2 / 5 : ℝ) • ex4Y 2 := by
        ext a b; simp [ex4Ytilde, Complex.real_smul]
      change ex4Ytilde 2 ∈ _
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨2, rfl⟩))
  trace_XX := by
    intro i i'
    fin_cases i <;> fin_cases i' <;>
      (simp only [ex4X, ex4Xtilde, Matrix.smul_mul, Matrix.mul_smul, blk4_mul,
        Matrix.trace_smul, blk4_trace, smul_eq_mul];
       simp [sigX, sigY, sigZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num)
  trace_YY := by
    intro j j'
    fin_cases j <;> fin_cases j' <;>
      (simp only [ex4Y, ex4Ytilde, Matrix.smul_mul, Matrix.mul_smul, blk4_mul,
        Matrix.trace_smul, blk4_trace, smul_eq_mul];
       simp [sigX, sigZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num)
  trace_XY := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ex4X, ex4Xtilde, ex4Y, ex4Ytilde, Matrix.smul_mul, Matrix.mul_smul, blk4_mul,
        Matrix.trace_smul, blk4_trace, smul_eq_mul];
       simp [sigX, sigY, sigZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num)
  trace_YX := by
    intro j i
    fin_cases j <;> fin_cases i <;>
      (simp only [ex4Xtilde, ex4Y, Matrix.smul_mul, Matrix.mul_smul, blk4_mul,
        Matrix.trace_smul, blk4_trace, smul_eq_mul];
       simp [sigX, sigY, sigZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num)
  one_not_mem_Y := by
    intro hmem
    have htr0 : ∀ M ∈ Submodule.span ℝ (Set.range ex4Y), M.trace = 0 := by
      intro M hM
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
      · rintro _ ⟨j, rfl⟩
        fin_cases j <;>
          (simp only [ex4Y, blk4_trace];
           simp [sigX, sigZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two])
      · simp
      · intro x y _ _ hx hy; rw [Matrix.trace_add, hx, hy, add_zero]
      · intro c x _ hx
        have : (c : ℝ) • x = (c : ℂ) • x := by ext a b; simp [Complex.real_smul]
        rw [this, Matrix.trace_smul, hx, smul_zero]
    have h1 := htr0 1 hmem
    simp [Matrix.trace, Matrix.diag] at h1

private noncomputable def ex4Kraus : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => blk4 1 0
  | 1 => blk4BL (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  | 2 => blk4BL ((1 / 2 : ℂ) • sigX)
  | 3 => blk4BL ((1 / 2 : ℂ) • sigZ)

private lemma ex4_part5b :
    0 < (3 : ℕ) ∧
    InCone ex4Setup.X ex4Setup.Y (fun i => (ex4Setup.Xtilde i).transpose) ∧
    ¬ ∃ A : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ),
      IsStarSubalgebra A ∧ UComplex ex4Setup ≤ A ∧ A ≤ VComplex ex4Setup := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [part3_kraus_iff]
    refine ⟨4, ex4Kraus, ?_, ?_⟩
    · intro A hA
      have hUL : ∀ a b : Fin 2, A ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = 0 := by
        have hmem_blk : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, blk4 M 0 ∈ VComplex ex4Setup := by
          intro M
          have h10 : blk4 1 0 ∈ VComplex ex4Setup := by
            have heq : blk4 1 0 = (2 : ℂ) • ex4X 0 - (1 / 2 : ℂ) • ex4Y 0 := by
              simp only [ex4X, ex4Xtilde, ex4Y, blk4_smul, blk4_sub]
              congr 1 <;> (ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num)
            rw [heq]
            exact Submodule.sub_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨0, rfl⟩)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨0, rfl⟩)))
          have hx0 : blk4 sigX 0 ∈ VComplex ex4Setup := by
            have heq : blk4 sigX 0 = (2 : ℂ) • ex4X 1 - (2 / 5 : ℂ) • ex4Y 1 := by
              simp only [ex4X, ex4Xtilde, ex4Y, blk4_smul, blk4_sub]
              congr 1 <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [sigX] <;> norm_num)
            rw [heq]
            exact Submodule.sub_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨1, rfl⟩)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨1, rfl⟩)))
          have hy0 : blk4 sigY 0 ∈ VComplex ex4Setup := by
            have heq : blk4 sigY 0 = (2 : ℂ) • ex4X 2 := by
              simp only [ex4X, ex4Xtilde, blk4_smul]
              congr 1 <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [sigY])
            rw [heq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨2, rfl⟩))
          have hz0 : blk4 sigZ 0 ∈ VComplex ex4Setup := by
            have heq : blk4 sigZ 0 = (2 : ℂ) • ex4X 3 - (2 / 5 : ℂ) • ex4Y 2 := by
              simp only [ex4X, ex4Xtilde, ex4Y, blk4_smul, blk4_sub]
              congr 1 <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [sigZ] <;> norm_num)
            rw [heq]
            exact Submodule.sub_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨3, rfl⟩)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨2, rfl⟩)))
          have hM : blk4 M 0 =
              ((M 0 0 + M 1 1) / 2) • blk4 1 0 +
              ((M 0 1 + M 1 0) / 2) • blk4 sigX 0 +
              (Complex.I * (M 0 1 - M 1 0) / 2) • blk4 sigY 0 +
              ((M 0 0 - M 1 1) / 2) • blk4 sigZ 0 := by
            simp only [blk4_smul, blk4_add]
            congr 1
            · ext a b; fin_cases a <;> fin_cases b <;>
                simp [sigX, sigY, sigZ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
            · simp
          rw [hM]
          exact Submodule.add_mem _
            (Submodule.add_mem _
              (Submodule.add_mem _ (Submodule.smul_mem _ _ h10) (Submodule.smul_mem _ _ hx0))
              (Submodule.smul_mem _ _ hy0))
            (Submodule.smul_mem _ _ hz0)
        intro a b
        have hSingle := hA (blk4 (Matrix.single a b 1) 0) (hmem_blk _)
        have htr : ((blk4 (Matrix.single a b 1) 0)ᴴ * A).trace =
            A ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by
          fin_cases a <;> fin_cases b <;>
            simp [blk4, Matrix.single_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Fin.sum_univ_four]
        rw [htr] at hSingle
        exact hSingle
      rw [Fin.sum_univ_four]
      simp only [ex4Kraus, blk4_10_mul_zero hUL, blk4BL_mul_zero _ hUL, add_zero]
    · intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        have hsqrt : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1 / 2 := by
          rw [← Complex.ofReal_mul]
          have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
            have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            field_simp
            linarith
          rw [h2]; push_cast; rfl
        have hPhi : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
            ∑ t : Fin 4, ex4Kraus t * blk4 A B * (ex4Kraus t)ᴴ =
              blk4 A (((1 / 2 : ℂ) • A) + ((1 / 4 : ℂ) • (sigX * A * sigX)) +
                ((1 / 4 : ℂ) • (sigZ * A * sigZ))) := by
          intro A B
          rw [Fin.sum_univ_four]
          simp only [ex4Kraus, blk4_conjTranspose, Matrix.conjTranspose_one,
            Matrix.conjTranspose_zero, blk4_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
            Matrix.mul_zero, blk4BL_mul_blk4_mul_conjTranspose, blk4_add, add_zero, zero_add]
          congr 1
          have hT1 :
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
              (1 / 2 : ℂ) • A := by
            rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
              RCLike.star_def, Complex.conj_ofReal, hsqrt]
          have hT2 :
              ((1 / 2 : ℂ) • sigX) * A * ((1 / 2 : ℂ) • sigX)ᴴ =
              (1 / 4 : ℂ) • (sigX * A * sigX) := by
            rw [Matrix.conjTranspose_smul, sigX_herm, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul, smul_smul]
            have hc : star (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
            rw [hc]
          have hT3 :
              ((1 / 2 : ℂ) • sigZ) * A * ((1 / 2 : ℂ) • sigZ)ᴴ =
              (1 / 4 : ℂ) • (sigZ * A * sigZ) := by
            rw [Matrix.conjTranspose_smul, sigZ_herm, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul, smul_smul]
            have hc : star (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
            rw [hc]
          rw [hT1, hT2, hT3]
        fin_cases i
        · simp only [ex4Setup, ex4Xtilde, hPhi]
          congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [sigX, sigZ] <;> norm_num
        · simp only [ex4Setup, ex4Xtilde, hPhi]
          congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [sigX, sigZ]
        · simp only [ex4Setup, ex4Xtilde, hPhi]
          congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [sigX, sigY, sigZ] <;> ring
        · simp only [ex4Setup, ex4Xtilde, hPhi]
          congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [sigX, sigZ]
      · simp
      · intro x y _ _ hx hy
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, hx, hy]
      · intro c x _ hx
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, hx]
  · rintro ⟨A, hAlg, hUA, hAV⟩
    have hsym : ∀ M ∈ VComplex ex4Setup, M 2 3 = M 3 2 := by
      intro M hM
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
      · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · fin_cases i <;> simp [ex4Setup, ex4X, ex4Xtilde, blk4, sigX, sigY, sigZ]
        · fin_cases j <;> simp [ex4Setup, ex4Y, blk4, sigX, sigZ]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    have h1 : ex4Xtilde 1 ∈ A := hUA (Submodule.subset_span ⟨1, rfl⟩)
    have h3 : ex4Xtilde 3 ∈ A := hUA (Submodule.subset_span ⟨3, rfl⟩)
    have hprod : ex4Xtilde 1 * ex4Xtilde 3 ∈ VComplex ex4Setup := hAV (hAlg.2.2 _ h1 _ h3)
    have hEq := hsym _ hprod
    have hL : (ex4Xtilde 1 * ex4Xtilde 3) 2 3 = -(1 / 4 : ℂ) := by
      simp only [ex4Xtilde, blk4_mul]
      simp [blk4, sigX, sigZ]
      norm_num
    have hR : (ex4Xtilde 1 * ex4Xtilde 3) 3 2 = (1 / 4 : ℂ) := by
      simp only [ex4Xtilde, blk4_mul]
      simp [blk4, sigX, sigZ]
      norm_num
    rw [hL, hR] at hEq
    norm_num at hEq

private def blk3 (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j.val < 2 then 0 else c

private lemma blk3_isHermitian {A : Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ}
    (hA : A.IsHermitian) : (blk3 A (c : ℂ)).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk3, Matrix.conjTranspose_apply] <;>
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA _) _

private def ex3X : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => blk3 1 0
  | 1 => blk3 sigX 0
  | 2 => blk3 sigZ 0

private noncomputable def ex3Xtilde : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | i => ((1 / 2 : ℝ) : ℂ) • ex3X i

private def ex3Y : Fin 1 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => blk3 0 1

private lemma ex3X_herm (i : Fin 3) : (ex3X i).IsHermitian := by
  fin_cases i
  · exact blk3_isHermitian (c := 0) Matrix.isHermitian_one
  · exact blk3_isHermitian (c := 0) sigX_herm
  · exact blk3_isHermitian (c := 0) sigZ_herm

private lemma ex3Y_herm (j : Fin 1) : (ex3Y j).IsHermitian := by
  fin_cases j
  exact blk3_isHermitian (c := 1) Matrix.isHermitian_zero

private noncomputable def ex3Setup : OperatorSystemSetup 3 3 1 where
  X := ex3X
  Y := ex3Y
  Xtilde := ex3Xtilde
  Ytilde := ex3Y
  X_herm := ex3X_herm
  Y_herm := ex3Y_herm
  Xtilde_herm := fun i => isHermitian_real_smul _ (ex3X_herm i)
  Ytilde_herm := ex3Y_herm
  one_mem := by
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) = ex3X 0 + ex3Y 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [ex3X, ex3Y, blk3]
    rw [h1]
    exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨0, rfl⟩))
      (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
  Xtilde_mem := by
    intro i
    have h : ex3Xtilde i = (1 / 2 : ℝ) • ex3X i := by
      ext a b; simp [ex3Xtilde, Complex.real_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  Ytilde_mem := fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  trace_XX := by
    intro i i'; fin_cases i <;> fin_cases i' <;>
      simp [ex3X, ex3Xtilde, blk3, sigX, sigZ, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  trace_YY := by
    intro j j'; fin_cases j; fin_cases j'
    simp [ex3Y, blk3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  trace_XY := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [ex3X, ex3Y, blk3, sigX, sigZ, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_three]
  trace_YX := by
    intro j i; fin_cases j; fin_cases i <;>
      simp [ex3Xtilde, ex3X, ex3Y, blk3, sigX, sigZ, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_three]
  one_not_mem_Y := by
    intro hmem
    have h00 : ∀ M ∈ Submodule.span ℝ (Set.range ex3Y), M 0 0 = 0 := by
      intro M hM
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
      · rintro _ ⟨j, rfl⟩; fin_cases j; simp [ex3Y, blk3]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    have := h00 1 hmem
    simp at this

private def ex2X : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => sigX
  | 2 => sigZ

private lemma ex2X_herm (i : Fin 3) : (ex2X i).IsHermitian := by
  fin_cases i
  · exact Matrix.isHermitian_one
  · exact sigX_herm
  · exact sigZ_herm

private noncomputable def ex2Setup : OperatorSystemSetup 2 3 0 where
  X := ex2X
  Y := Fin.elim0
  Xtilde := fun i => ((1 / 2 : ℝ) : ℂ) • ex2X i
  Ytilde := Fin.elim0
  X_herm := ex2X_herm
  Y_herm := fun j => j.elim0
  Xtilde_herm := fun i => isHermitian_real_smul _ (ex2X_herm i)
  Ytilde_herm := fun j => j.elim0
  one_mem := Submodule.subset_span (Or.inl ⟨0, rfl⟩)
  Xtilde_mem := by
    intro i
    have h : ((1 / 2 : ℝ) : ℂ) • ex2X i = (1 / 2 : ℝ) • ex2X i := by
      ext a b; simp [Complex.real_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  Ytilde_mem := fun j => j.elim0
  trace_XX := by
    intro i i'; fin_cases i <;> fin_cases i' <;>
      simp [ex2X, sigX, sigZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  trace_YY := fun j => j.elim0
  trace_XY := fun _ j => j.elim0
  trace_YX := fun j => j.elim0
  one_not_mem_Y := by
    have hbot :
        Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → Matrix (Fin 2) (Fin 2) ℂ)) = ⊥ := by
      simp [Set.range_eq_empty]
    rw [hbot, Submodule.mem_bot]
    intro h
    have := congr_fun (congr_fun h 0) 0
    simp at this

private lemma ex3_part5c :
    0 < (1 : ℕ) ∧ ¬ InCone ex3Setup.X ex3Setup.Y (fun i => (ex3Setup.Xtilde i).transpose) := by
  refine ⟨by norm_num, ?_⟩
  rw [part3_kraus_iff]
  rintro ⟨m, B, hker, hU⟩
  have hX0 : ∑ t : Fin m, B t * ex3X 0 * (B t)ᴴ = ex3X 0 := by
    have h := hU (ex3Xtilde 0) (Submodule.subset_span ⟨0, rfl⟩)
    have h2 := congr_arg (fun M => (2 : ℂ) • M) h
    simpa [ex3Xtilde, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_smul] using h2
  have hX1 : ∑ t : Fin m, B t * ex3X 1 * (B t)ᴴ = ex3X 1 := by
    have h := hU (ex3Xtilde 1) (Submodule.subset_span ⟨1, rfl⟩)
    have h2 := congr_arg (fun M => (2 : ℂ) • M) h
    simpa [ex3Xtilde, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_smul] using h2
  have hX2 : ∑ t : Fin m, B t * ex3X 2 * (B t)ᴴ = ex3X 2 := by
    have h := hU (ex3Xtilde 2) (Submodule.subset_span ⟨2, rfl⟩)
    have h2 := congr_arg (fun M => (2 : ℂ) • M) h
    simpa [ex3Xtilde, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_smul] using h2
  have hYorth : HSOrth (VComplex ex3Setup) (blk3 sigY 0) := by
    rw [hsOrth_iff_trace_X_Y]
    constructor
    · intro i; fin_cases i <;>
        simp [ex3Setup, ex3X, blk3, sigX, sigY, sigZ, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Fin.sum_univ_three]
    · intro j; fin_cases j
      simp [ex3Setup, ex3Y, blk3, sigY, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_three]
  have hSy : ∑ t : Fin m, B t * blk3 sigY 0 * (B t)ᴴ = 0 := hker _ hYorth
  let Bt : Fin m → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t => Matrix.of fun a b => B t ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  have hBlock : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.of (fun a b : Fin 2 =>
        (∑ t : Fin m, B t * blk3 M 0 * (B t)ᴴ) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
      ∑ t : Fin m, Bt t * M * (Bt t)ᴴ := by
    intro M
    ext a b
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Bt, Fin.sum_univ_three, Fin.sum_univ_two, blk3]
    congr 1; ext t; fin_cases a <;> fin_cases b <;> simp
  have hIn2 : InCone ex2Setup.X ex2Setup.Y (fun i => (ex2Setup.Xtilde i).transpose) := by
    rw [part3_kraus_iff]
    refine ⟨m, Bt, ?_, ?_⟩
    · intro A hA
      have hA_eq : A = (Complex.I * (A 0 1 - A 1 0) / 2) • sigY := by
        obtain ⟨hX, _⟩ := (hsOrth_iff_trace_X_Y ex2Setup A).mp hA
        have h0 := hX 0
        have h1 := hX 1
        have h2 := hX 2
        simp [ex2Setup, ex2X, sigX, sigZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Fin.sum_univ_two] at h0 h1 h2
        ext a b; fin_cases a <;> fin_cases b <;> simp [sigY]
        · linear_combination (h0 + h2) / 2
        · have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination (h1 / 2) + ((A 0 1 - A 1 0) / 2) * hI2
        · have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination (h1 / 2) - ((A 0 1 - A 1 0) / 2) * hI2
        · linear_combination (h0 - h2) / 2
      have hSy2 : ∑ t : Fin m, Bt t * sigY * (Bt t)ᴴ = 0 := by
        rw [← hBlock sigY, hSy]
        ext a b; simp
      rw [hA_eq]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, hSy2, smul_zero]
    · intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        have hXi : ∑ t : Fin m, Bt t * ex2X i * (Bt t)ᴴ = ex2X i := by
          rw [← hBlock (ex2X i)]
          fin_cases i
          · change Matrix.of (fun a b : Fin 2 =>
              (∑ t : Fin m, B t * ex3X 0 * (B t)ᴴ) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) = 1
            rw [hX0]; ext a b; fin_cases a <;> fin_cases b <;> simp [ex3X, blk3]
          · change Matrix.of (fun a b : Fin 2 =>
              (∑ t : Fin m, B t * ex3X 1 * (B t)ᴴ) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) = sigX
            rw [hX1]; ext a b; fin_cases a <;> fin_cases b <;> simp [ex3X, blk3, sigX]
          · change Matrix.of (fun a b : Fin 2 =>
              (∑ t : Fin m, B t * ex3X 2 * (B t)ᴴ) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) = sigZ
            rw [hX2]; ext a b; fin_cases a <;> fin_cases b <;> simp [ex3X, blk3, sigZ]
        simp only [ex2Setup, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, hXi]
      · simp
      · intro x y _ _ hx hy
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, hx, hy]
      · intro c x _ hx
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, hx]
  have hAlg2 : IsStarSubalgebra (VComplex ex2Setup) := (part4_d0_iff ex2Setup).mp hIn2
  have hsym2 : ∀ M ∈ VComplex ex2Setup, M 0 1 = M 1 0 := by
    intro M hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases i <;> simp [ex2Setup, ex2X, sigX, sigZ]
      · exact j.elim0
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  have hprod2 : sigX * sigZ ∈ VComplex ex2Setup :=
    hAlg2.2.2 _ (Submodule.subset_span (Or.inl ⟨1, rfl⟩)) _
      (Submodule.subset_span (Or.inl ⟨2, rfl⟩))
  have hEq := hsym2 _ hprod2
  have hL : (sigX * sigZ) 0 1 = -1 := by
    simp [sigX, sigZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hR : (sigX * sigZ) 1 0 = 1 := by
    simp [sigX, sigZ, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hL, hR] at hEq
  norm_num at hEq

end OMA.P_mo_112368

theorem OMA.solution : type_of% @OMA.S_mo_112368.main :=
  ⟨fun _ _ _ S => OMA.P_mo_112368.part1_cp_iff S,
   fun _ _ _ S => OMA.P_mo_112368.part2_dual_iff S,
   fun _ _ _ S => OMA.P_mo_112368.part3_kraus_iff S,
   fun _ _ S => OMA.P_mo_112368.part4_d0_iff S,
   fun _ _ _ S h => OMA.P_mo_112368.part5a_sufficient S h,
   ⟨4, 4, 3, OMA.P_mo_112368.ex4Setup, OMA.P_mo_112368.ex4_part5b⟩,
   ⟨3, 3, 1, OMA.P_mo_112368.ex3Setup, OMA.P_mo_112368.ex3_part5c⟩⟩
