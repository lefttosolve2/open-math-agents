import OMAStatements.S_mo_348289
import Mathlib

open OMA.S_mo_348289

theorem mo348289_trig (a b : ℝ) :
    (Real.sin a - Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2 = 2 - 2 * Real.cos (a - b) := by
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

theorem mo348289_dist (s t : ℝ) :
    dist (γ s) (γ t) =
      Real.sqrt ((1 - Real.cos (s - t)) * (54 + 4 * Real.cos (s - t))) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [γ, Fin.sum_univ_four, Real.dist_eq, sq_abs]
  simp
  have h1 := mo348289_trig s t
  have h2 := mo348289_trig (2 * s) (2 * t)
  have h3 : Real.cos (2 * s - 2 * t) = 2 * Real.cos (s - t) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  linear_combination 25 * h1 + h2 - 2 * h3

theorem mo348289_f (c c' : ℝ) (hc : -1 ≤ c) (hc' : -1 ≤ c') :
    (1 - c) * (54 + 4 * c) = (1 - c') * (54 + 4 * c') ↔ c = c' := by
  constructor
  · intro h
    have h0 : (c - c') * (50 + 4 * (c + c')) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h0 with h0 | h0
    · linarith
    · linarith
  · rintro rfl; rfl

theorem mo348289_part1 (s t s' t' : ℝ) :
    dist (γ s) (γ t) = dist (γ s') (γ t') ↔ dγ s t = dγ s' t' := by
  set c := Real.cos (s - t) with hc
  set c' := Real.cos (s' - t') with hc'
  have hc1 : -1 ≤ c := Real.neg_one_le_cos _
  have hc2 : c ≤ 1 := Real.cos_le_one _
  have hc1' : -1 ≤ c' := Real.neg_one_le_cos _
  have hc2' : c' ≤ 1 := Real.cos_le_one _
  rw [mo348289_dist, mo348289_dist, ← hc, ← hc']
  have e1 : Real.sqrt ((1 - c) * (54 + 4 * c)) = Real.sqrt ((1 - c') * (54 + 4 * c')) ↔ c = c' := by
    rw [Real.sqrt_inj (by nlinarith) (by nlinarith)]
    exact mo348289_f c c' hc1 hc1'
  have e2 : dγ s t = dγ s' t' ↔ c = c' := by
    unfold dγ
    rw [← hc, ← hc']
    have h29 : Real.sqrt 29 ≠ 0 := by positivity
    rw [mul_right_inj' h29]
    constructor
    · intro h
      exact Real.arccos_injOn ⟨hc1, hc2⟩ ⟨hc1', hc2'⟩ h
    · intro h; rw [h]
  rw [e1, e2]

theorem mo348289_part2 : ¬ ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4)),
    Module.finrank ℝ P.direction ≤ 2 ∧ ∀ t, γ t ∈ P := by
  rintro ⟨P, hP, hmem⟩
  have hv : ∀ a b : ℝ, γ a -ᵥ γ b ∈ P.direction := fun a b =>
    AffineSubspace.vsub_mem_direction (hmem a) (hmem b)
  let w : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
    ![γ (Real.pi / 2) -ᵥ γ (-(Real.pi / 2)), γ 0 -ᵥ γ Real.pi, γ 0 -ᵥ γ (Real.pi / 2)]
  have hw : ∀ i, w i ∈ P.direction := by
    intro i; fin_cases i
    · exact hv _ _
    · exact hv _ _
    · exact hv _ _
  let v : Fin 3 → P.direction := fun i => ⟨w i, hw i⟩
  have hsin : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring]; exact Real.sin_pi
  have hcos : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring]; exact Real.cos_pi
  have hsin' : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring]; simp
  have hcos' : Real.cos (2 * -(Real.pi / 2)) = -1 := by
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring]; simp
  have hsin2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hcos2 : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) hg
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) hg
    have e3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) hg
    simp [w, γ, Fin.sum_univ_three, hsin, hcos, hsin', hcos', hsin2, hcos2] at e0 e1 e3
    have g2 : g 2 = 0 := by linarith
    have g0 : g 0 = 0 := by linarith
    have g1 : g 1 = 0 := by linarith
    intro i; fin_cases i <;> simp [g0, g1, g2]
  have hliv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp P.direction.subtype
    exact hli
  have := hliv.fintype_card_le_finrank
  simp at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_348289.main :=
  ⟨mo348289_part1, mo348289_part2⟩
