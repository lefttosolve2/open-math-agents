import OMAStatements.S_mo_154783
import Mathlib

private lemma bl154783_d1 : deriv (fun x : ℝ => x ^ 2 + 1) = fun x => 2 * x := by
  ext x
  have h : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  exact h.deriv

private lemma bl154783_d2 : iteratedDeriv 2 (fun x : ℝ => x ^ 2 + 1) = fun _ => 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, bl154783_d1]
  ext x
  have h : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  exact h.deriv

private lemma bl154783_prod (l : List ℝ) (hl : ∀ z ∈ l, z = 0) (x : ℝ) :
    (l.map (fun z => |x - z|)).prod = |x| ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a = 0 := hl a (by simp)
    have hl' : ∀ z ∈ l, z = 0 := fun z hz => hl z (by simp [hz])
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih hl', ha, sub_zero]
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154783.main) := by
  intro h
  have hcd : ContDiff ℝ 2 (fun x : ℝ => x ^ 2 + 1) := by fun_prop
  have hder : ∀ x : ℝ, (1 / 4 : ℝ) < |iteratedDeriv 2 (fun x : ℝ => x ^ 2 + 1) x| ∧
      |iteratedDeriv 2 (fun x : ℝ => x ^ 2 + 1) x| < (1 / 4 : ℝ)⁻¹ := by
    intro x
    rw [bl154783_d2]
    norm_num
  have hz : Set.ncard {x : ℝ | x ^ 2 + 1 = 0} < 2 := by
    have : {x : ℝ | x ^ 2 + 1 = 0} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg x]
    rw [this, Set.ncard_empty]
    norm_num
  obtain ⟨centers, C, hC, hcent, hx⟩ :=
    h 2 (fun x : ℝ => x ^ 2 + 1) (1 / 4) le_rfl (by norm_num) hcd hder hz
  have hall : ∀ z ∈ centers, z = 0 := by
    intro z hzc
    obtain ⟨j, hj, hj0⟩ := hcent z hzc
    interval_cases j
    · simp only [iteratedDeriv_zero] at hj0
      nlinarith [sq_nonneg z]
    · rw [iteratedDeriv_one, bl154783_d1] at hj0
      simp only at hj0
      linarith
  have hnot : ∀ x : ℝ, x ≠ 0 → x ∉ centers := by
    intro x hx0 hxc
    exact hx0 (hall x hxc)
  rcases Nat.eq_zero_or_pos centers.length with hm | hm
  · -- no centers: the upper bound fails at infinity
    set x : ℝ := C⁻¹ + 1 with hxdef
    have hCi : 0 < C⁻¹ := inv_pos.mpr hC
    have hxpos : 0 < x := by rw [hxdef]; linarith
    have := (hx x (hnot x hxpos.ne')).2
    rw [bl154783_prod centers hall x, hm, pow_zero, mul_one,
      abs_of_pos (by positivity : (0 : ℝ) < x ^ 2 + 1)] at this
    nlinarith [sq_nonneg (x - 1)]
  · -- some centers: the upper bound fails near zero
    set x : ℝ := min 1 C / 2 with hxdef
    have hmin_pos : 0 < min 1 C := lt_min one_pos hC
    have hxpos : 0 < x := by rw [hxdef]; linarith
    have hx1 : x ≤ 1 := by
      rw [hxdef]; linarith [min_le_left (1 : ℝ) C]
    have hxC : x ≤ C / 2 := by
      rw [hxdef]; linarith [min_le_right (1 : ℝ) C]
    have := (hx x (hnot x hxpos.ne')).2
    rw [bl154783_prod centers hall x, abs_of_pos hxpos,
      abs_of_pos (by positivity : (0 : ℝ) < x ^ 2 + 1)] at this
    have hpow : x ^ centers.length ≤ x := by
      calc x ^ centers.length ≤ x ^ 1 :=
            pow_le_pow_of_le_one hxpos.le hx1 hm
        _ = x := pow_one x
    have h2 : C⁻¹ * x ^ centers.length ≤ C⁻¹ * x :=
      mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hC.le)
    have h3 : C⁻¹ * x ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hC]
      linarith
    nlinarith [sq_nonneg x]
