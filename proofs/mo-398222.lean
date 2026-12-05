import OMAStatements.S_mo_398222

open Real Set MeasureTheory

namespace OMA.S_mo_398222

lemma grad_const {n : ℕ} (c : ℝ) (x : Space n) : gradient (fun _ : Space n => c) x = 0 := by
  simp [gradient]

lemma energy_const_right {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ) (c : ℝ) :
    energy Ω u (fun _ => c) = 0 := by
  simp [energy, grad_const]

lemma energy_const_left {n : ℕ} (Ω : Set (Space n)) (v : Space n → ℝ) (c : ℝ) :
    energy Ω (fun _ => c) v = 0 := by
  simp [energy, grad_const]

lemma part1 {n : ℕ} (Ω : Set (Space n)) (hO : IsOpen Ω) (hne : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) (d : ℝ) :
    ¬ ∃ y p : Field n, NeumannSolution Ω d (π/2) Prod.snd (fun q => -q.1)
      (fun _ => 0) (fun _ => 1) y p := by
  rintro ⟨y, p, h0, -, hv⟩
  obtain ⟨hYc, hPc, hd⟩ := hv (fun _ => 1) contDiff_const
  have hY : ∀ t ∈ Ioo (0:ℝ) (π/2), HasDerivAt (moment Ω y (fun _ => 1))
      (moment Ω p (fun _ => 1) t) t := by
    intro t ht
    have h := (hd t ht).1
    rw [energy_const_right] at h
    simpa [moment] using h
  have hP : ∀ t ∈ Ioo (0:ℝ) (π/2), HasDerivAt (moment Ω p (fun _ => 1))
      (-(moment Ω y (fun _ => 1) t)) t := by
    intro t ht
    have h := (hd t ht).2
    rw [energy_const_right] at h
    simpa [moment, integral_neg] using h
  have hK : ∀ t ∈ Ioo (0:ℝ) (π/2), HasDerivAt
      (fun t => moment Ω y (fun _ => 1) t * cos t - moment Ω p (fun _ => 1) t * sin t)
      ((fun _ => (0:ℝ)) t) t := by
    intro t ht
    have h : HasDerivAt
        (fun t => moment Ω y (fun _ => 1) t * cos t - moment Ω p (fun _ => 1) t * sin t) _ t :=
      ((hY t ht).mul (hasDerivAt_cos t)).sub ((hP t ht).mul (hasDerivAt_sin t))
    exact h.congr_deriv (by ring)
  have hKc : ContinuousOn
      (fun t => moment Ω y (fun _ => 1) t * cos t - moment Ω p (fun _ => 1) t * sin t)
      (Icc 0 (π/2)) :=
    (hYc.mul continuous_cos.continuousOn).sub (hPc.mul continuous_sin.continuousOn)
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope _ _ (by positivity : (0:ℝ) < π/2) hKc hK
  have hpi : (0:ℝ) < π/2 := by positivity
  have hEq : moment Ω y (fun _ => 1) (π/2) * cos (π/2) - moment Ω p (fun _ => 1) (π/2) * sin (π/2)
      = moment Ω y (fun _ => 1) 0 * cos 0 - moment Ω p (fun _ => 1) 0 * sin 0 := by
    have h2 := hc.symm
    rw [div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · linarith
    · linarith
  have hY0 : moment Ω y (fun _ => 1) 0 = 0 := by
    unfold moment
    rw [setIntegral_congr_fun hO.measurableSet (g := fun _ => (0:ℝ))
      (fun x hx => by simp [(h0 x hx).1])]
    simp
  have hP1 : moment Ω p (fun _ => 1) (π/2) = (volume Ω).toReal := by
    unfold moment
    rw [setIntegral_congr_fun hO.measurableSet (g := fun _ => (1:ℝ))
      (fun x hx => by simp [(h0 x hx).2])]
    simp [Measure.real]
  have hpos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hO.measure_pos volume hne).ne' hb.measure_lt_top.ne
  simp [hY0, hP1] at hEq
  linarith

lemma part2 {n : ℕ} (Ω : Set (Space n)) (d A : ℝ) :
    NeumannSolution Ω d (π/2) Prod.snd (fun q => -q.1) (fun _ => 0) (fun _ => 0)
      (fun t _ => A * sin t) (fun t _ => A * cos t) := by
  refine ⟨fun x _ => by simp, fun t _ => ⟨contDiffOn_const, contDiffOn_const⟩, fun v _ => ?_⟩
  have e1 : moment Ω (fun t _ => A * sin t) v = fun t => A * sin t * ∫ x in Ω, v x := by
    funext t
    simp [moment, integral_const_mul]
  have e2 : moment Ω (fun t _ => A * cos t) v = fun t => A * cos t * ∫ x in Ω, v x := by
    funext t
    simp [moment, integral_const_mul]
  rw [e1, e2]
  refine ⟨by fun_prop, by fun_prop, fun t _ => ⟨?_, ?_⟩⟩
  · rw [energy_const_left]
    have h := ((hasDerivAt_sin t).const_mul A).mul_const (∫ x in Ω, v x)
    exact h.congr_deriv (by simp [integral_const_mul])
  · rw [energy_const_left]
    have h := ((hasDerivAt_cos t).const_mul A).mul_const (∫ x in Ω, v x)
    exact h.congr_deriv (by simp [integral_neg, integral_const_mul])

end OMA.S_mo_398222

theorem OMA.solution : type_of% @OMA.S_mo_398222.main := by
  intro n _ Ω hO hne hb d _
  exact ⟨OMA.S_mo_398222.part1 Ω hO hne hb d, fun A => OMA.S_mo_398222.part2 Ω d A⟩
