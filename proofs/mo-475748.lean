import OMAStatements.S_mo_475748

open OMA.S_mo_475748 Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Matrix.Norms.L2Operator Matrix Topology

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475748.main) := by
  intro h
  obtain ⟨C, p, hC, hp, hbound⟩ := h.1
  let R := C + 1
  let I := Icc (-R) R
  let ν := gaussianReal 0 1
  let q := ν I
  have hc0 : ν Iᶜ ≠ 0 := by
    intro hz
    have hs : Ioi R ⊆ Iᶜ := fun x hx hmem => (not_lt_of_ge hmem.2) hx
    have hl := (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)) hz
    have hn : volume (Ioi R) ≤ volume Iᶜ := measure_mono hs
    rw [hl, Real.volume_Ioi] at hn
    simpa using hn
  have hq : q < 1 := by
    have h := prob_add_prob_compl (μ := ν) (s := I) measurableSet_Icc
    exact (ENNReal.lt_add_right (measure_ne_top ν I) hc0).trans_eq h
  have hlim := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp)).exists
  let v : Fin (k + 1) → ℝ≥0 := fun _ => 1
  have hprob := hbound 0 k v (fun _ _ _ => le_rfl)
  let E : Set (Fin 1 × Fin (k + 1) → ℝ) :=
    {z | ‖weightedGram (samples v z)‖ ≤ C * (0 + 1 : ℝ) * (v 0 : ℝ)}
  have hprob' : ENNReal.ofReal p ≤ standard 1 (k + 1) E := by
    simpa only [E, Nat.cast_zero] using hprob
  let B : Set (Fin 1 × Fin (k + 1) → ℝ) := univ.pi (fun _ => I)
  have hEB : E ⊆ B := by
    intro z hz
    intro i hi
    obtain ⟨i, j⟩ := i
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    let M := weightedGram (samples v z)
    have hM : ‖M‖ ≤ C := by simpa [E, M, v] using hz
    let e : EuclideanSpace ℝ (Fin (k + 1)) := PiLp.single 2 j 1
    have hen : ‖e‖ = 1 := by simp [e]
    have hMe : ‖M j j‖ ≤ ‖M‖ := by
      let w := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (M *ᵥ e)
      have hj : w j = M j j := by
        change (M *ᵥ Pi.single j 1) j = M j j
        simp
      have hle := (PiLp.norm_apply_le w j).trans (M.l2_opNorm_mulVec e)
      simpa only [hj, hen, mul_one] using hle
    have hentry : M j j = (∑ l : Fin (k + 1), (z (0, l)) ^ 2) * (z (0, j)) ^ 2 := by
      simp [M, weightedGram, samples, v, Fin.sum_univ_one, vecMulVec_apply, pow_two]
    have hsum : (z (0, j)) ^ 2 ≤ ∑ l : Fin (k + 1), (z (0, l)) ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (z (0, l))) (Finset.mem_univ j)
    have hfour : |z (0, j)| ^ 4 ≤ C := by
      rw [hentry, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg (fun l _ =>
        sq_nonneg (z (0, l)))) (sq_nonneg _))] at hMe
      have hh := mul_le_mul_of_nonneg_right hsum (sq_nonneg (z (0, j)))
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, sq]
      exact hh.trans (hMe.trans hM)
    have hzR : |z (0, j)| ≤ R := by
      by_contra! hlarge
      have hone : 1 ≤ |z (0, j)| := by dsimp [R] at hlarge; linarith
      have hh := (le_self_pow₀ hone (by decide : (4 : ℕ) ≠ 0)).trans hfour
      dsimp [R] at hlarge
      linarith
    exact (abs_le.mp hzR)
  have hB : standard 1 (k + 1) B = q ^ (k + 1) := by
    change (Measure.pi (fun _ : Fin 1 × Fin (k + 1) => ν)) (univ.pi (fun _ => I)) = _
    rw [Measure.pi_pi]
    simp [q, ν]
  have hcontr := hprob'.trans ((measure_mono hEB).trans_eq hB)
  exact (not_lt_of_ge hcontr) hk
