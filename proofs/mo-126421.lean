import OMAStatements.S_mo_126421

-- Disproof against a statement another account has sent (pull request 125114); not merged yet.
-- For n = 4 the polarized Pfaffian is an Ad(SO(4))-invariant symmetric form on so(4) that is
-- not a multiple of the trace form; adding a quarter of it to the trace form keeps it positive.

open Matrix OMA.S_mo_126421

def OMA.pf_126421 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

def OMA.pfp_126421 (M N : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  OMA.pf_126421 (M + N) - OMA.pf_126421 M - OMA.pf_126421 N

theorem OMA.pf_conj_126421 (g X : Matrix (Fin 4) (Fin 4) ℝ) (hX : Xᵀ = -X) :
    OMA.pf_126421 (g * X * gᵀ) = g.det * OMA.pf_126421 X := by
  have h : ∀ i j, X j i = - X i j := by
    intro i j
    have := congrFun (congrFun hX i) j
    simpa using this
  have h00 : X 0 0 = 0 := by linarith [h 0 0]
  have h11 : X 1 1 = 0 := by linarith [h 1 1]
  have h22 : X 2 2 = 0 := by linarith [h 2 2]
  have h33 : X 3 3 = 0 := by linarith [h 3 3]
  have h10 := h 0 1
  have h20 := h 0 2
  have h30 := h 0 3
  have h21 := h 1 2
  have h31 := h 1 3
  have h32 := h 2 3
  simp only [OMA.pf_126421, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.succ, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

noncomputable def OMA.f_126421 (M N : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(1 / 2) * trace (M * N) + (1 / 4) * OMA.pfp_126421 M N

theorem OMA.f_add_left_126421 (M M' N : Matrix (Fin 4) (Fin 4) ℝ) :
    OMA.f_126421 (M + M') N = OMA.f_126421 M N + OMA.f_126421 M' N := by
  simp only [OMA.f_126421, OMA.pfp_126421, OMA.pf_126421, Matrix.add_mul, trace_add,
    Matrix.add_apply]
  ring

theorem OMA.f_add_right_126421 (M N N' : Matrix (Fin 4) (Fin 4) ℝ) :
    OMA.f_126421 M (N + N') = OMA.f_126421 M N + OMA.f_126421 M N' := by
  simp only [OMA.f_126421, OMA.pfp_126421, OMA.pf_126421, Matrix.mul_add, trace_add,
    Matrix.add_apply]
  ring

theorem OMA.f_smul_left_126421 (c : ℝ) (M N : Matrix (Fin 4) (Fin 4) ℝ) :
    OMA.f_126421 (c • M) N = c * OMA.f_126421 M N := by
  simp only [OMA.f_126421, OMA.pfp_126421, OMA.pf_126421, Matrix.smul_mul, trace_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem OMA.f_smul_right_126421 (c : ℝ) (M N : Matrix (Fin 4) (Fin 4) ℝ) :
    OMA.f_126421 M (c • N) = c * OMA.f_126421 M N := by
  simp only [OMA.f_126421, OMA.pfp_126421, OMA.pf_126421, Matrix.mul_smul, trace_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable def OMA.B_126421 : LinearMap.BilinForm ℝ (so 4) :=
  LinearMap.mk₂ ℝ (fun X Y : so 4 => OMA.f_126421 (X : Matrix (Fin 4) (Fin 4) ℝ) Y)
    (fun X X' Y => OMA.f_add_left_126421 _ _ _)
    (fun c X Y => OMA.f_smul_left_126421 _ _ _)
    (fun X Y Y' => OMA.f_add_right_126421 _ _ _)
    (fun c X Y => OMA.f_smul_right_126421 _ _ _)

theorem OMA.B_apply_126421 (X Y : so 4) :
    OMA.B_126421 X Y = OMA.f_126421 (X : Matrix (Fin 4) (Fin 4) ℝ) Y := rfl

theorem OMA.skew_126421 (X : so 4) : (X : Matrix (Fin 4) (Fin 4) ℝ)ᵀ = -X :=
  (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).mp X.2

theorem OMA.pos_126421 (X : so 4) (hX : X ≠ 0) : 0 < OMA.B_126421 X X := by
  rw [OMA.B_apply_126421]
  set M : Matrix (Fin 4) (Fin 4) ℝ := (X : Matrix (Fin 4) (Fin 4) ℝ) with hM
  have hs := OMA.skew_126421 X
  rw [← hM] at hs
  have h : ∀ i j, M j i = - M i j := by
    intro i j
    have := congrFun (congrFun hs i) j
    simpa using this
  have h00 : M 0 0 = 0 := by linarith [h 0 0]
  have h11 : M 1 1 = 0 := by linarith [h 1 1]
  have h22 : M 2 2 = 0 := by linarith [h 2 2]
  have h33 : M 3 3 = 0 := by linarith [h 3 3]
  have h10 := h 0 1
  have h20 := h 0 2
  have h30 := h 0 3
  have h21 := h 1 2
  have h31 := h 1 3
  have h32 := h 2 3
  have hne : M 0 1 ≠ 0 ∨ M 0 2 ≠ 0 ∨ M 0 3 ≠ 0 ∨ M 1 2 ≠ 0 ∨ M 1 3 ≠ 0 ∨ M 2 3 ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    apply hX
    apply Subtype.ext
    show M = 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.zero_apply, c1, c2, c3, c4, c5, c6, h00, h11, h22, h33, h10, h20, h30, h21,
        h31, h32]
  have hsum : 0 < M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 + M 1 2 ^ 2 + M 1 3 ^ 2 + M 2 3 ^ 2 := by
    rcases hne with h1 | h1 | h1 | h1 | h1 | h1 <;> positivity
  simp only [OMA.f_126421, OMA.pfp_126421, OMA.pf_126421, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply]
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  nlinarith [sq_nonneg (M 0 1 + M 2 3), sq_nonneg (M 0 2 - M 1 3), sq_nonneg (M 0 3 + M 1 2)]

def OMA.E_126421 : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

def OMA.F_126421 : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  if i = 2 ∧ j = 3 then 1 else if i = 3 ∧ j = 2 then -1 else 0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126421.main) := by
  intro hmain
  have hB : IsBiInvariantMetric 4 OMA.B_126421 := by
    refine ⟨fun X Y => ?_, OMA.pos_126421, ?_⟩
    · rw [OMA.B_apply_126421, OMA.B_apply_126421]
      simp only [OMA.f_126421, OMA.pfp_126421]
      rw [Matrix.trace_mul_comm, add_comm (Y : Matrix (Fin 4) (Fin 4) ℝ)]
      ring
    · intro g hg X Y X' Y' hX' hY'
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hg
      obtain ⟨hgo, hdet⟩ := hg
      have hgo' : gᵀ * g = 1 := mul_eq_one_comm.mp hgo
      rw [OMA.B_apply_126421, OMA.B_apply_126421, hX', hY']
      have hXs := OMA.skew_126421 X
      have hYs := OMA.skew_126421 Y
      obtain ⟨x, hx⟩ := X
      obtain ⟨y, hy⟩ := Y
      change xᵀ = -x at hXs
      change yᵀ = -y at hYs
      change OMA.f_126421 (g * x * gᵀ) (g * y * gᵀ) = OMA.f_126421 x y
      have hXYs : (x + y)ᵀ = -(x + y) := by
        rw [Matrix.transpose_add, hXs, hYs, neg_add]
      have htr : trace (g * x * gᵀ * (g * y * gᵀ)) = trace (x * y) := by
        have e : g * x * gᵀ * (g * y * gᵀ) = g * (x * y) * gᵀ := by
          calc g * x * gᵀ * (g * y * gᵀ) = g * x * (gᵀ * g) * y * gᵀ := by
                simp only [Matrix.mul_assoc]
            _ = g * (x * y) * gᵀ := by
                rw [hgo', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgo', Matrix.one_mul]
      have hsum : g * x * gᵀ + g * y * gᵀ = g * (x + y) * gᵀ := by
        rw [Matrix.mul_add, Matrix.add_mul]
      simp only [OMA.f_126421, OMA.pfp_126421]
      rw [htr, hsum, OMA.pf_conj_126421 g _ hXYs, OMA.pf_conj_126421 g _ hXs,
        OMA.pf_conj_126421 g _ hYs, hdet]
      ring
  obtain ⟨c, hc⟩ := hmain 4 OMA.B_126421 hB
  have hE : OMA.E_126421 ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.E_126421]
  have hF : OMA.F_126421 ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.F_126421]
  have := hc ⟨OMA.E_126421, hE⟩ ⟨OMA.F_126421, hF⟩
  rw [OMA.B_apply_126421] at this
  have h1 : trace (OMA.E_126421 * OMA.F_126421) = 0 := by
    simp [OMA.E_126421, OMA.F_126421, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
  have h2 : OMA.pfp_126421 OMA.E_126421 OMA.F_126421 = 1 := by
    simp [OMA.pfp_126421, OMA.pf_126421, OMA.E_126421, OMA.F_126421]
  change OMA.f_126421 OMA.E_126421 OMA.F_126421 =
    c * (-(1 / 2) * trace (OMA.E_126421 * OMA.F_126421)) at this
  rw [OMA.f_126421, h1, h2] at this
  norm_num at this
