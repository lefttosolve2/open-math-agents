import OMAStatements.S_mo_348289
import Mathlib

/-!
# Proof of MO 348289: the curve `γ(t) = (5 sin t, 5 cos t, sin 2t, cos 2t)` in `ℝ⁴`

1. Expanding the Euclidean distance squared between `γ s` and `γ t` yields
   `dist (γ s) (γ t) ^ 2 = 54 - 50 * cos (s - t) - 4 * cos (s - t) ^ 2`.
   On `[-1, 1]`, the quadratic `c ↦ 54 - 50 c - 4 c ^ 2` is injective because
   `(54 - 50 c - 4 c ^ 2) - (54 - 50 c' - 4 c' ^ 2) = -(c - c') * (50 + 4 (c + c'))` and
   `50 + 4 (c + c') ≥ 42 > 0`. Since `dist ≥ 0` and `arccos` is injective on `[-1, 1]`,
   both `dist (γ s) (γ t) = dist (γ s') (γ t')` and `dγ s t = dγ s' t'` are equivalent to
   `cos (s - t) = cos (s' - t')`.
2. If `γ` lies in an affine subspace `P`, then the three displacement vectors
   `γ π -ᵥ γ 0`, `γ (π / 2) -ᵥ γ 0`, and `γ (π / 4) -ᵥ γ 0` belong to `P.direction`.
   Evaluating a vanishing linear combination at coordinates `2`, `0`, and `1` in order shows
   they are linearly independent, forcing `3 ≤ finrank ℝ P.direction`.
-/

-- Credit: @Oceanswave

open OMA.S_mo_348289

theorem OMA.solution : type_of% @OMA.S_mo_348289.main := by
  constructor
  · have hdist_sq : ∀ s t : ℝ,
        dist (γ s) (γ t) ^ 2 = 54 - 50 * Real.cos (s - t) - 4 * Real.cos (s - t) ^ 2 := by
      intro s t
      calc dist (γ s) (γ t) ^ 2
          = (5 * Real.sin s - 5 * Real.sin t) ^ 2 + (5 * Real.cos s - 5 * Real.cos t) ^ 2 +
            (Real.sin (2 * s) - Real.sin (2 * t)) ^ 2 +
            (Real.cos (2 * s) - Real.cos (2 * t)) ^ 2 := by
              rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_four]
              simp [γ, Real.dist_eq, sq_abs]
        _ = 25 * ((Real.sin s ^ 2 + Real.cos s ^ 2) + (Real.sin t ^ 2 + Real.cos t ^ 2)) -
            50 * (Real.cos s * Real.cos t + Real.sin s * Real.sin t) +
            ((Real.sin (2 * s) ^ 2 + Real.cos (2 * s) ^ 2) +
              (Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2)) -
            2 * (Real.cos (2 * s) * Real.cos (2 * t) + Real.sin (2 * s) * Real.sin (2 * t)) := by
              ring
        _ = 52 - 50 * Real.cos (s - t) - 2 * Real.cos (2 * (s - t)) := by
              rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq,
                  Real.sin_sq_add_cos_sq, ← Real.cos_sub s t, ← Real.cos_sub (2 * s) (2 * t)]
              have h2sub : 2 * s - 2 * t = 2 * (s - t) := by ring
              rw [h2sub]
              ring
        _ = 54 - 50 * Real.cos (s - t) - 4 * Real.cos (s - t) ^ 2 := by
              rw [Real.cos_two_mul]
              ring
    intro s t s' t'
    have h1 : dist (γ s) (γ t) = dist (γ s') (γ t') ↔
        Real.cos (s - t) = Real.cos (s' - t') := by
      constructor
      · intro h
        have hsq : dist (γ s) (γ t) ^ 2 = dist (γ s') (γ t') ^ 2 := by rw [h]
        rw [hdist_sq s t, hdist_sq s' t'] at hsq
        have hfac : (Real.cos (s - t) - Real.cos (s' - t')) *
            (50 + 4 * (Real.cos (s - t) + Real.cos (s' - t'))) = 0 := by
          linarith [show (Real.cos (s - t) - Real.cos (s' - t')) *
              (50 + 4 * (Real.cos (s - t) + Real.cos (s' - t'))) =
              (54 - 50 * Real.cos (s' - t') - 4 * Real.cos (s' - t') ^ 2) -
              (54 - 50 * Real.cos (s - t) - 4 * Real.cos (s - t) ^ 2) by ring]
        have hpos : (0 : ℝ) < 50 + 4 * (Real.cos (s - t) + Real.cos (s' - t')) := by
          linarith [Real.neg_one_le_cos (s - t), Real.neg_one_le_cos (s' - t')]
        rcases mul_eq_zero.mp hfac with h0 | h0
        · linarith
        · linarith
      · intro hc
        have hsq : dist (γ s) (γ t) ^ 2 = dist (γ s') (γ t') ^ 2 := by
          rw [hdist_sq s t, hdist_sq s' t', hc]
        have hd1 : 0 ≤ dist (γ s) (γ t) := dist_nonneg
        have hd2 : 0 ≤ dist (γ s') (γ t') := dist_nonneg
        nlinarith
    have h2 : dγ s t = dγ s' t' ↔ Real.cos (s - t) = Real.cos (s' - t') := by
      have hsqrt_ne : Real.sqrt 29 ≠ 0 := by positivity
      simp only [dγ, mul_right_inj' hsqrt_ne]
      constructor
      · intro harc
        have hcos := congrArg Real.cos harc
        rwa [Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _),
             Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)] at hcos
      · intro hc
        rw [hc]
    exact h1.trans h2.symm
  · rintro ⟨P, hdim, hmem⟩
    let v : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
      ![γ Real.pi -ᵥ γ 0, γ (Real.pi / 2) -ᵥ γ 0, γ (Real.pi / 4) -ᵥ γ 0]
    have hv_mem : ∀ i : Fin 3, v i ∈ P.direction := by
      intro i
      fin_cases i
      · exact AffineSubspace.vsub_mem_direction (hmem Real.pi) (hmem 0)
      · exact AffineSubspace.vsub_mem_direction (hmem (Real.pi / 2)) (hmem 0)
      · exact AffineSubspace.vsub_mem_direction (hmem (Real.pi / 4)) (hmem 0)
    let w : Fin 3 → P.direction := fun i => ⟨v i, hv_mem i⟩
    have hli : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0 := by
        have hval := congrArg Subtype.val hc
        simpa [w, Fin.sum_univ_three] using hval
      have heval2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) hsum
      have heval0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) hsum
      have heval1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) hsum
      have h2pi4 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      have h2pi2 : 2 * (Real.pi / 2) = Real.pi := by ring
      have hc2 : c 2 = 0 := by
        simp [v, vsub_eq_sub, γ, h2pi4, h2pi2, Real.sin_two_pi, Real.sin_pi_div_two] at heval2
        linarith
      have hc1 : c 1 = 0 := by
        simp [v, vsub_eq_sub, γ, hc2, Real.sin_pi_div_two] at heval0
        linarith
      have hc0 : c 0 = 0 := by
        simp [v, vsub_eq_sub, γ, hc2, hc1, Real.cos_pi, Real.cos_zero] at heval1
        norm_num at heval1
        linarith
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have hle : 3 ≤ Module.finrank ℝ P.direction := by
      simpa using hli.fintype_card_le_finrank
    omega
