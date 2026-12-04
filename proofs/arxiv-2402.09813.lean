import OMAStatements.S_arxiv_2402_09813

open OMA.S_arxiv_2402_09813 Matrix
open scoped Matrix

private def velocity (k : Fin 2) (_ : Fin 1) : ℝ :=
  if k = 0 then -1 else 1

private noncomputable def hessian (k : Fin 2) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => if k = 0 then -1 / 2 else 3 / 2

private theorem hessian_sum : (∑ k, hessian k) = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Fin.sum_univ_two, hessian, Matrix.one_apply]

private theorem positive_hessian_sum : PositiveSymmetric (∑ k, hessian k) := by
  rw [hessian_sum]
  constructor
  · exact Matrix.isSymm_one
  · intro x hx
    have h0 : x 0 ≠ 0 := by
      intro hz
      apply hx
      ext i
      fin_cases i
      exact hz
    simpa [dotProduct, Fin.sum_univ_one, pow_two] using sq_pos_of_ne_zero h0

private theorem moment_basis : HasMomentBasis (d := 1) (m := 1) (c := 0) velocity hessian := by
  refine ⟨!![1, 1; -1, 1], ?_, ?_, ?_, ?_⟩
  · change IsUnit ((!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det)
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
    norm_num
  · intro k
    fin_cases k <;> rfl
  · intro i k
    fin_cases i
    fin_cases k <;> norm_num [velocity]
  · intro j hj
    omega

private def symmetrizer : Matrix (KineticIndex 2 1) (KineticIndex 2 1) ℝ :=
  fun a b => !![(47 : ℝ), 18; 18, 9] a.1 b.1

private theorem symmetrizer_positive : PositiveSymmetric symmetrizer := by
  constructor
  · ext a b
    rcases a with ⟨a, a'⟩
    rcases b with ⟨b, b'⟩
    fin_cases a <;> fin_cases b <;> rfl
  · intro x hx
    have hn : x (0, 0) ≠ 0 ∨ x (1, 0) ≠ 0 := by
      by_contra! he
      apply hx
      ext z
      rcases z with ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · exact he.1
      · exact he.2
    have hpoly :
        x ⬝ᵥ (symmetrizer *ᵥ x) =
          11 * x (0, 0) ^ 2 + 9 * (2 * x (0, 0) + x (1, 0)) ^ 2 := by
      norm_num [dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_one, symmetrizer]
      ring
    rw [hpoly]
    rcases hn with h | h
    · positivity
    · by_cases h0 : x (0, 0) = 0
      · rw [h0]
        simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
          mul_zero, zero_add]
        positivity
      · positivity

set_option maxHeartbeats 2000000 in
private theorem eq_is_hyperbolic :
    Hyperbolic (equivalentMatrix velocity hessian (3 / 2)) := by
  refine ⟨symmetrizer, symmetrizer_positive, ?_⟩
  intro i
  fin_cases i
  change (symmetrizer * equivalentMatrix velocity hessian (3 / 2) 0).IsSymm
  rw [Matrix.IsSymm]
  ext a b
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    norm_num [equivalentMatrix, splitCoefficient, relaxation, equilibriumProjection, hessian_sum,
      velocity, hessian, symmetrizer, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.one_apply]

private theorem negative_first_hessian : ¬ PositiveSymmetric (hessian 0) := by
  intro hp
  have hn : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
    intro h
    have hh := congrFun h 0
    norm_num at hh
  have ht := hp.2 _ hn
  norm_num [dotProduct, Matrix.mulVec, hessian, Fin.sum_univ_one] at ht

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_09813.main) := by
  intro h
  have hAll := (h 1 1 0 (by decide) (by decide) velocity hessian
    moment_basis (fun _ => by ext; rfl) positive_hessian_sum (3 / 2)
    (by norm_num) (by norm_num)).mp eq_is_hyperbolic
  exact negative_first_hessian (hAll 0)
