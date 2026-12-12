import OMAStatements.S_mo_130638
import Mathlib

open OMA.S_mo_130638

private lemma agm_nonneg (β : ℝ) (hβ : 1 < β) (n : ℕ) :
    0 ≤ (agm β n).1 ∧ 0 ≤ (agm β n).2 := by
  induction n with
  | zero =>
      simp [agm]
      linarith
  | succ n ih =>
      change 0 ≤ ((agm β n).1 + (agm β n).2)/2 ∧
        0 ≤ Real.sqrt ((agm β n).1 * (agm β n).2)
      constructor
      · exact div_nonneg (add_nonneg ih.1 ih.2) (by norm_num)
      · exact Real.sqrt_nonneg _

private lemma magm_invariant (β : ℝ) (hβ : 1 < β) (n : ℕ) :
    (magm β n).1 - (magm β n).2.2 =
        (2 : ℝ)^n * (agm β n).1^2 ∧
    (magm β n).2.1 - (magm β n).2.2 =
        (2 : ℝ)^n * (agm β n).2^2 := by
  induction n with
  | zero =>
      simp [agm, magm]
  | succ n ih =>
      rcases ih with ⟨hξ, hη⟩
      obtain ⟨ha, hb⟩ := agm_nonneg β hβ n
      let a := (agm β n).1
      let b := (agm β n).2
      let ξ := (magm β n).1
      let η := (magm β n).2.1
      let ζ := (magm β n).2.2
      have hξ' : ξ - ζ = (2 : ℝ)^n * a^2 := hξ
      have hη' : η - ζ = (2 : ℝ)^n * b^2 := hη
      have hroot : Real.sqrt ((ξ-ζ) * (η-ζ)) = (2:ℝ)^n * a * b := by
        rw [hξ', hη']
        have hsquare : ((2:ℝ)^n * a^2) * ((2:ℝ)^n * b^2) =
            ((2:ℝ)^n * a * b)^2 := by ring
        rw [hsquare, Real.sqrt_sq_eq_abs]
        exact abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) ha) hb)
      have hξeq : ξ = ζ + (2:ℝ)^n * a^2 := by linarith [hξ']
      have hηeq : η = ζ + (2:ℝ)^n * b^2 := by linarith [hη']
      change ((ξ+η)/2 - (ζ - Real.sqrt ((ξ-ζ)*(η-ζ))) =
          (2:ℝ)^(n+1)*((a+b)/2)^2) ∧
        (ζ + Real.sqrt ((ξ-ζ)*(η-ζ)) -
          (ζ - Real.sqrt ((ξ-ζ)*(η-ζ))) =
          (2:ℝ)^(n+1) * (Real.sqrt (a*b))^2)
      rw [hroot]
      constructor
      · rw [hξeq, hηeq, pow_succ]
        ring
      · rw [Real.sq_sqrt (mul_nonneg ha hb), pow_succ]
        ring

private lemma magm_step (β : ℝ) (hβ : 1 < β) (n : ℕ) :
    (magm β (n + 1)).1 = (magm β n).1 -
      (2 : ℝ)^n * (((agm β n).1^2 - (agm β n).2^2)/2) := by
  obtain ⟨hξ, hη⟩ := magm_invariant β hβ n
  have hdiff : (magm β n).1 - (magm β n).2.1 =
      (2 : ℝ)^n * ((agm β n).1^2 - (agm β n).2^2) := by
    linarith [hξ, hη]
  change ((magm β n).1 + (magm β n).2.1)/2 = (magm β n).1 -
      (2 : ℝ)^n * (((agm β n).1^2 - (agm β n).2^2)/2)
  linarith [hdiff]

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  induction n with
  | zero => simp [magm]
  | succ n ih =>
      calc
        (magm β (n+1)).1 = (magm β n).1 -
            (2 : ℝ)^n * (((agm β n).1^2 - (agm β n).2^2)/2) := magm_step β hβ n
        _ = β^2 - (∑ m ∈ Finset.range n,
            (2 : ℝ)^m * (((agm β m).1^2 - (agm β m).2^2)/2) +
            (2 : ℝ)^n * (((agm β n).1^2 - (agm β n).2^2)/2)) := by
              rw [ih]
              ring
        _ = β^2 - ∑ m ∈ Finset.range (n+1),
            (2 : ℝ)^m * (((agm β m).1^2 - (agm β m).2^2)/2) := by
              rw [Finset.sum_range_succ]
