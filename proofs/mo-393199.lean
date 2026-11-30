import OMAStatements.S_mo_393199

-- Credit: @Genbox

open OMA.S_mo_393199 Matrix Polynomial

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℝ
private def A₀ : M₂ := !![-2, 3; -2, 3]
private def C₀ : M₂ := diagonal ![1, 0]

private lemma pev (e t : ℝ) (ht : t ≠ 0) :
    (block A₀ 0 C₀ e).charpoly.eval t = t ^ 2 * ((t + e + 2 + t⁻¹ * e) * (t + e - 3) + 6) := by
  let I : M₂ := 1; let D : M₂ := t • I
  have hb : scalar (Fin 2 ⊕ Fin 2) t - block A₀ 0 C₀ e =
      fromBlocks ((t + e) • I - A₀) (-I) (e • C₀) D := by
    rw [scalar_apply, ← smul_one_eq_diagonal, ← fromBlocks_one, fromBlocks_smul]
    ext (_ | _) (_ | _) <;> (simp [block, I, D, smul_eq_mul]; ring)
  let : Invertible D := ⟨t⁻¹ • I, by simp [D, I, ht], by simp [D, I, ht]⟩
  rw [eval_charpoly, hb, det_fromBlocks₂₂, show ⅟D = t⁻¹ • I from rfl,
    show (-I) * (t⁻¹ • I) * (e • C₀) = -((t⁻¹ * e) • C₀) by simp [I, smul_smul, mul_comm],
    show D.det = t ^ 2 by simp [D, I], sub_neg_eq_add, det_fin_two]
  norm_num [A₀, C₀, I]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393199.main) := by
  intro h
  have hAp : A₀.charpoly = X * (X - C 1) := by
    rw [charpoly_fin_two, trace_fin_two, det_fin_two]; norm_num [A₀]; ring
  have hsim : A₀.charpoly.rootMultiplicity 1 = 1 := by
    rw [hAp, ← pow_one (X - C (1 : ℝ)), rootMultiplicity_mul_X_sub_C_pow X_ne_zero,
      rootMultiplicity_eq_zero (by simp [IsRoot])]
  obtain ⟨δ, hδ, hst⟩ := h 2 A₀ 0 C₀ hsim
    (fun z hz hz1 => by
      rw [hAp] at hz; simp only [map_mul, map_sub, aeval_X, map_one] at hz
      rcases mul_eq_zero.mp hz with rfl | hz; · simp
      · exact (hz1 (sub_eq_zero.mp hz)).elim)
    (fun z hz => by rw [charpoly_fin_two] at hz; simp at hz; simp [hz])
    (posSemidef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num)
    (Commute.zero_left _)
  let e := min (δ / 2) (1 / 4)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he4 : e ≤ 1 / 4 := min_le_right _ _
  let p := (block A₀ 0 C₀ e).charpoly
  have hp1 : p.eval 1 < 0 := by
    change (block A₀ 0 C₀ e).charpoly.eval 1 < 0
    rw [pev e 1 one_ne_zero]; nlinarith
  have hp2 : 0 < p.eval 2 := by
    change 0 < (block A₀ 0 C₀ e).charpoly.eval 2
    rw [pev e 2 (by norm_num)]; nlinarith [sq_nonneg e]
  obtain ⟨t, ht, hp⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) p.continuous.continuousOn ⟨hp1.le, hp2.le⟩
  have hnorm := hst e ⟨he, (min_le_left _ _).trans_lt (by linarith)⟩ t
    (by rw [show (t : ℂ) = algebraMap ℝ ℂ t from rfl, aeval_algebraMap_apply_eq_algebraMap_eval,
      show p.eval t = 0 from hp, map_zero])
  rw [Complex.norm_of_nonneg (by linarith [ht.1])] at hnorm
  linarith [ht.1]
