import OMAStatements.S_mo_386858

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Filter Topology OMA.S_mo_386858

theorem OMA.solution : type_of% @OMA.S_mo_386858.main := by
  intro h
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let f : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) := fun x _ => p x * p x
  let t : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ => 1
  let v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => (EuclideanSpace.equiv (Fin 1) ℝ).symm
      (fun _ => if 0 < p x then -1 else if p x < 0 then 1 else 0)
  have hf_has : ∀ x, HasFDerivAt f (ContinuousLinearMap.pi fun _ => p x • p + p x • p) x :=
    fun x => hasFDerivAt_pi.mpr (fun _ => p.hasFDerivAt.mul p.hasFDerivAt)
  have hf_diff : Differentiable ℝ f := fun x => (hf_has x).differentiableAt
  have hf_fderiv : ∀ x w j, fderiv ℝ f x w j = 2 * p x * p w := by
    intro x w j
    rw [(hf_has x).fderiv]
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_add', Pi.add_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
    ring
  have hpv : ∀ x, p (v x) = if 0 < p x then -1 else if p x < 0 then 1 else 0 := by
    intro x
    simp [p, v]
  have hdesc_of_ne : ∀ x, p x ≠ 0 → IsDescentDir f x (v x) := by
    intro x hx j
    rw [hf_fderiv, hpv]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]
      linarith
    · rw [if_pos hgt]
      linarith
  have hv_ok : ∀ x, v x = 0 ∨ IsDescentDir f x (v x) := by
    intro x
    by_cases hx : p x = 0
    · left
      ext i
      fin_cases i
      have : p (v x) = 0 := by rw [hpv, hx]; simp
      simpa [p] using this
    · right
      exact hdesc_of_ne x hx
  have hC : ParetoCritical f = {0} := by
    ext x
    simp only [ParetoCritical, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      have hpx : p x ≠ 0 := by
        intro h0
        apply hne
        ext i
        fin_cases i
        simpa [p] using h0
      exact hx ⟨v x, hdesc_of_ne x hpx⟩
    · rintro rfl ⟨w, hw⟩
      have h0 := hw 0
      rw [hf_fderiv] at h0
      simp [p] at h0
  obtain ⟨U, hU_open, hC_sub, h_attr⟩ := h 1 1 f t v hf_diff (fun _ => zero_lt_one) hv_ok
  have h0U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U := hC_sub (by simp [hC])
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let c : ℝ := min (r / 2) (1 / 4)
  have hc_pos : 0 < c := lt_min (half_pos hr_pos) (by norm_num)
  have hc_le_quarter : c ≤ 1 / 4 := min_le_right _ _
  have hc_lt_r : c < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  let x₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => c)
  have hpx₀ : p x₀ = c := by simp [p, x₀]
  have hx₀_mem : x₀ ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rw [show x₀ 0 = c from hpx₀, Real.sqrt_sq hc_pos.le]
    exact hc_lt_r
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x => x + t x • v x
  have hpg : ∀ x, p (g x) = p x + p (v x) := by
    intro x
    simp [g, t]
  have hpgx₀ : p (g x₀) = c - 1 := by
    rw [hpg, hpv, hpx₀, if_pos hc_pos]
    ring
  have hggx₀ : g (g x₀) = x₀ := by
    ext i
    fin_cases i
    have : p (g (g x₀)) = p x₀ := by
      rw [hpg, hpv, hpgx₀, if_neg (by linarith), if_pos (by linarith), hpx₀]
      ring
    simpa [p] using this
  have hiter : ∀ n : ℕ, g^[n] x₀ = if Even n then x₀ else g x₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hn : Even n
      · rw [if_pos hn, if_neg (by simpa [Nat.even_add_one] using hn)]
      · rw [if_neg hn, if_pos (by simpa [Nat.even_add_one] using hn), hggx₀]
  have hbound : ∀ n : ℕ, c ≤ Metric.infDist (g^[n] x₀) (ParetoCritical f) := by
    intro n
    rw [hC, Metric.infDist_singleton, dist_zero_right, hiter n]
    have hle : |p (if Even n then x₀ else g x₀)| ≤ ‖if Even n then x₀ else g x₀‖ := by
      simpa [p, Real.norm_eq_abs] using PiLp.norm_apply_le (if Even n then x₀ else g x₀) (0 : Fin 1)
    refine le_trans ?_ hle
    split_ifs
    · rw [hpx₀, abs_of_pos hc_pos]
    · rw [hpgx₀, abs_of_neg (by linarith)]
      linarith
  have htend := h_attr x₀ hx₀_mem
  have hle0 : c ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
  linarith
