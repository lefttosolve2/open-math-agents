import OMAStatements.S_mo_410392

/-!
Proof of `OMA.S_mo_410392.main`:
Witness the four corners `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)` of the unit square `[0, 1]²`,
whose pairwise Euclidean distances are `1` or `√2` (all `≥ 1`), and verify
`⌊(1 + 4 · 1) / (π · 1²)⌋ + 1 < 4` by showing `2.6 < π` via `Real.one_sub_sq_div_two_lt_cos`.
-/

namespace OMA.Proof_mo_410392

private def corners : Fin 4 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 0)
  | ⟨3, _⟩ => (1, 1)

private lemma corners_mem (k : Fin 4) :
    0 ≤ (corners k).1 ∧ (corners k).1 ≤ 1 ∧ 0 ≤ (corners k).2 ∧ (corners k).2 ≤ 1 := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  all_goals try omega
  all_goals simp only [corners] <;> norm_num

private lemma corners_dist (k l : Fin 4) (hkl : k ≠ l) :
    1 ≤ Real.sqrt (((corners k).1 - (corners l).1) ^ 2 +
      ((corners k).2 - (corners l).2) ^ 2) := by
  have h1 : (1 : ℝ) ≤ ((corners k).1 - (corners l).1) ^ 2 +
      ((corners k).2 - (corners l).2) ^ 2 := by
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩ <;> try omega
    all_goals rcases l with ⟨_ | _ | _ | _ | l, hl⟩ <;> try omega
    all_goals simp only [corners]
    all_goals first | exact absurd rfl hkl | norm_num
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (((corners k).1 - (corners l).1) ^ 2 +
          ((corners k).2 - (corners l).2) ^ 2) := Real.sqrt_le_sqrt h1

end OMA.Proof_mo_410392

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨OMA.Proof_mo_410392.corners, OMA.Proof_mo_410392.corners_mem,
    OMA.Proof_mo_410392.corners_dist, ?_⟩
  have hpi_gt_two : (2 : ℝ) < Real.pi := by
    have hsin := Real.sin_lt Real.pi_div_two_pos
    rw [Real.sin_pi_div_two] at hsin
    linarith
  have hcos_pos : (0 : ℝ) < Real.cos (1.3 : ℝ) := by
    have h := Real.one_sub_sq_div_two_lt_cos (by norm_num : (1.3 : ℝ) ≠ 0)
    linarith
  have hpi_gt_26 : (2.6 : ℝ) < Real.pi := by
    by_contra hle
    push Not at hle
    have h1 : (0 : ℝ) ≤ 1.3 - Real.pi / 2 := by linarith
    have h2 : (1.3 : ℝ) - Real.pi / 2 ≤ Real.pi := by linarith
    have hsin_nn : 0 ≤ Real.sin ((1.3 : ℝ) - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    have hcos_eq : Real.cos (1.3 : ℝ) = -Real.sin ((1.3 : ℝ) - Real.pi / 2) := by
      have hh := Real.cos_add_pi_div_two ((1.3 : ℝ) - Real.pi / 2)
      ring_nf at hh ⊢
      exact hh
    linarith
  have hlt : (1 + 4 * 1 : ℝ) / (Real.pi * 1 ^ 2) < ((2 : ℤ) : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    norm_num
    linarith
  have hfloor : Int.floor ((1 + 4 * 1 : ℝ) / (Real.pi * 1 ^ 2)) < 2 := Int.floor_lt.mpr hlt
  omega
