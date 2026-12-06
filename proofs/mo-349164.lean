import OMAStatements.S_mo_349164
import Mathlib
open OMA.S_mo_349164
private theorem pyth {X : Type*} [MetricSpace X] (C : Comparison X) (F : Plane → X) (I : Isometry F) (v : X) (p q : Plane) (M : ∀ z, dist v (F p) ≤ dist v (F z)) : dist v (F p)^2 + dist p q^2 ≤ dist v (F q)^2 := by
  by_contra! bad
  obtain ⟨t,ht,h1,he⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * dist p q ^ 2 < dist v (F p)^2 + dist p q^2 - dist v (F q)^2 := by
    let D := dist v (F p)^2 + dist p q^2 - dist v (F q)^2
    have hd : 0 < D := by dsimp [D]; linarith
    have hb : 0 < dist p q ^ 2 + 1 := by positivity
    refine ⟨min 1 (D / (dist p q ^ 2 + 1)), lt_min (by norm_num) (div_pos hd hb), min_le_left .., ?_⟩
    have H := (le_div_iff₀ hb).mp (min_le_right 1 (D / (dist p q ^ 2 + 1)))
    have H' := lt_min (show (0:ℝ)<1 by norm_num) (div_pos hd hb)
    change _ < D
    nlinarith
  let z := p + t • (q-p)
  have A : dist p z = t * dist p q := by
    rw [dist_comm p z, dist_comm p q, dist_eq_norm, dist_eq_norm]; simp [z, norm_smul, abs_of_pos ht]
  have B : dist z q = (1-t)*dist p q := by
    rw [dist_comm z q, dist_comm p q, dist_eq_norm, dist_eq_norm]
    have eqn : q-z = (1-t) • (q-p) := by dsimp [z]; module
    rw [eqn, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have H := C (F p) (F q) v (F z) t ht.le h1 (by simpa only [I.dist_eq] using A) (by simpa only [I.dist_eq] using B)
  rw [I.dist_eq] at H
  have L := pow_le_pow_left₀ (dist_nonneg (x:=v) (y:=F p)) (M z) 2
  nlinarith [mul_pos ht (sub_pos.mpr he)]
theorem OMA.solution : type_of% @OMA.S_mo_349164.main := by
  intro X _ _ _ C F I K v p h M
  obtain ⟨θ,T⟩ := K v h
  have S (t : ℝ) (ht : 0 ≤ t) := pyth C F I v p (t • h) M
  have E (t : ℝ) (ht : 0 ≤ t) : dist v (F p)^2 + ‖p‖^2 + t * (2 * dist v (F 0) * ‖h‖ * Real.cos θ - 2 * inner ℝ p h) ≤ dist v (F 0)^2 := by
    have H := S t ht
    rw [T t ht, dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at H
    linarith
  let a := 2 * dist v (F 0) * ‖h‖ * Real.cos θ - 2 * inner ℝ p h
  have ha : a ≤ 0 := by
    by_contra! H
    have L := E ((dist v (F 0)^2 + 1)/a) (by positivity)
    change _ + _ / a * a ≤ _ at L
    rw [div_mul_cancel₀ _ H.ne'] at L
    nlinarith [sq_nonneg (dist v (F p)), sq_nonneg ‖p‖]
  have L := T 1 (by norm_num)
  simp only [one_smul, one_mul, mul_one] at L
  unfold pairing
  rw [dist_comm (F h) v, L, I.dist_eq, I.dist_eq, I.dist_eq, dist_zero_right, dist_zero_right, dist_comm h p, dist_eq_norm, norm_sub_sq_real]
  dsimp [a] at ha
  linarith
