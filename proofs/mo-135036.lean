import OMAStatements.S_mo_135036

namespace OMA.P_mo_135036
open OMA.S_mo_135036

theorem solution :
    let u : ℝ × ℝ → ℝ := fun p => 10 + (1 - p.2) * Real.arctan p.1;
    let f : ℝ × ℝ → ℝ := fun p => -Real.arctan p.1;
    let c : ℝ × ℝ → ℝ := fun p =>
      (-2 * Real.arctan p.1 + 2 * p.1 * (1 - p.2) / (1 + p.1 ^ 2) ^ 2) /
        (10 + (1 - p.2) * Real.arctan p.1);
    (∀ x t, 0 < t → t < 3 →
      deriv (deriv (fun y => u (y, t))) x + c (x, t) * u (x, t)
        - deriv (fun s => u (x, s)) t = f (x, t)) ∧
    Monotone (fun x => u (x, 0)) ∧
    (∀ t, 0 < t → t < 3 → Antitone (fun x => f (x, t))) ∧
    ¬ Monotone (fun x => u (x, 2)) := by
  dsimp only
  refine ⟨fun x t ht0 ht3 => ?_, ?_, fun t _ _ => ?_, ?_⟩
  · have hd1 : deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y) =
        fun y : ℝ => (1 - t) / (1 + y ^ 2) := by
      ext y
      have h1 : HasDerivAt (fun y : ℝ => 10 + (1 - t) * Real.arctan y)
          ((1 - t) * (1 + y ^ 2)⁻¹) y := by
        simpa using (hasDerivAt_const y (10 : ℝ)).fun_add ((Real.hasDerivAt_arctan y).const_mul (1 - t))
      rw [h1.deriv, div_eq_mul_inv]
    have hd2 : deriv (deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y)) x =
        -2 * x * (1 - t) / (1 + x ^ 2) ^ 2 := by
      rw [hd1]
      have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
      have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
      have hd : HasDerivAt (fun y : ℝ => (1 - t) / (1 + y ^ 2))
          ((0 * (1 + x ^ 2) - (1 - t) * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
        (hasDerivAt_const x (1 - t)).div hq hden
      rw [hd.deriv]
      ring
    have hdt : deriv (fun s : ℝ => 10 + (1 - s) * Real.arctan x) t = -Real.arctan x := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => 10 + (1 - s) * Real.arctan x)
          (0 + (-1) * Real.arctan x) t :=
        (hasDerivAt_const t (10 : ℝ)).add (h1.mul_const (Real.arctan x))
      rw [h2.deriv]
      ring
    have hu_ne : 10 + (1 - t) * Real.arctan x ≠ 0 := by
      have hlt := Real.arctan_lt_pi_div_two x
      have hgt := Real.neg_pi_div_two_lt_arctan x
      have hpi := Real.pi_lt_four
      have habs : |Real.arctan x| < 2 := by rw [abs_lt]; constructor <;> linarith
      have ht_abs : |1 - t| < 2 := by rw [abs_lt]; constructor <;> linarith
      have hprod : |(1 - t) * Real.arctan x| < 4 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (1 - t), abs_nonneg (Real.arctan x)]
      have hlow : -4 < (1 - t) * Real.arctan x := (abs_lt.mp hprod).1
      linarith
    rw [hd2, hdt, div_mul_cancel₀ _ hu_ne]
    ring
  · intro x y hxy
    have := Real.arctan_strictMono.monotone hxy
    linarith
  · intro x y hxy
    have := Real.arctan_strictMono.monotone hxy
    linarith
  · intro hmon
    have hle := hmon (show (0 : ℝ) ≤ 1 by norm_num)
    have hlt : Real.arctan 0 < Real.arctan 1 := Real.arctan_strictMono (by norm_num)
    linarith

end OMA.P_mo_135036

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := OMA.P_mo_135036.solution
