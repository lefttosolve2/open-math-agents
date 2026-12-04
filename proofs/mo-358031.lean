import OMAStatements.S_mo_358031
open OMA.S_mo_358031
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358031.main) := by
  intro h
  let v : Fin 1 → ℝ := fun _ => 1
  have hs : ContDiff ℝ ∞ (fun x : Fin 1 → ℝ => -x) := contDiff_id.neg
  have hi : Function.LeftInverse (fun x : Fin 1 → ℝ => -x) (fun x => -x) :=
    fun x => neg_neg x
  obtain ⟨f, _, ⟨n, a, b, _, hf⟩, ha⟩ :=
    h 1 (fun x => -x) (fun x => -x) hs hs hi hi (neg_zero) {v}
      isCompact_singleton 0 1 zero_lt_one
  have hh := ha v (Set.mem_singleton v) 0 (Nat.zero_le _)
  have he : ‖f v - -v‖ < 1 := by
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at hh
    change ‖(continuousMultilinearCurryFin0 ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).symm (f v) -
      (continuousMultilinearCurryFin0 ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).symm (-v)‖ < 1 at hh
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at hh
  let A := ∑ i, b i v • a i
  let B := (1 / 2 : ℝ) • A
  have hB : B + B = A := by
    dsimp [B]
    rw [← add_smul]
    norm_num
  have hx : NormedSpace.exp A = NormedSpace.exp B * NormedSpace.exp B := by
    rw [← hB]
    exact Matrix.exp_add_of_commute B B rfl
  have hpos : 0 ≤ f v 0 := by
    rw [hf]
    change 0 ≤ ((NormedSpace.exp A).mulVec v) 0
    rw [hx]
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, v] using
      mul_self_nonneg ((NormedSpace.exp B) 0 0)
  have hnorm : ‖(f v - -v) 0‖ ≤ ‖f v - -v‖ := by
    exact norm_le_pi_norm (f v - -v) 0
  have hval : (f v - -v) 0 = f v 0 + 1 := by simp [v, sub_neg_eq_add]
  rw [hval, Real.norm_of_nonneg (by linarith)] at hnorm
  linarith
