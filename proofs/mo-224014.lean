import OMAStatements.S_mo_224014

open OMA.S_mo_224014

private theorem parts_coeff (n d : ℕ) :
    PowerSeries.coeff d (F n) = (partitions n d : ℂ) := by
  induction h : n + d using Nat.strong_induction_on generalizing n d with
  | h k ih =>
    cases n with
    | zero =>
      rw [F, Finset.prod_range_zero, partitions]
      by_cases hd : d = 0 <;> simp [PowerSeries.coeff_one, hd]
    | succ n =>
      let Xk : PowerSeries ℂ := PowerSeries.X ^ (n + 1)
      have hc : PowerSeries.constantCoeff (1 - Xk) ≠ 0 := by
        simp [Xk]
      have hm : F (n + 1) * (1 - Xk) = F n := by
        conv_lhs => rw [F, Finset.prod_range_succ]
        change (F n * (1 - Xk)⁻¹) * (1 - Xk) = F n
        rw [mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one]
      have he := congrArg (PowerSeries.coeff d) hm
      rw [mul_sub, mul_one, map_sub, sub_eq_iff_eq_add] at he
      rw [he, partitions, Nat.cast_add, ih (n + d) (by omega) n d rfl]
      change _ + PowerSeries.coeff d (F (n + 1) * PowerSeries.X ^ (n + 1)) = _
      rw [PowerSeries.coeff_mul_X_pow']
      by_cases hd : n + 1 ≤ d
      · rw [if_pos hd, if_pos hd, ih (n + 1 + (d - (n + 1))) (by omega) (n + 1) _ rfl]
      · simp [hd]

private theorem root_norm {ζ : ℂ} {k : ℕ} (h : ζ ^ (k+1) = 1) : ‖ζ‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (Nat.succ_ne_zero k)).mp
    (by rw [← norm_pow, h, norm_one])

private theorem clear_identity (m : ℕ) (r z : ℂ) (hz : z ≠ 0) :
    den m (r / z) = (∏ j ∈ Finset.range m, (z^(j+1) - r^(j+1))) / z ^ D m := by
  unfold den D
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [div_pow, sub_div, div_self (pow_ne_zero _ hz)]

theorem OMA.solution : type_of% @OMA.S_mo_224014.main := by
  intro n m
  constructor
  · intro d
    simp [hadamard, parts_coeff]
  · intro hm r hr _
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hD : 1 ≤ D m := by
      unfold D
      simpa using Finset.single_le_sum (f := fun j : ℕ => j + 1)
        (fun j _ => Nat.zero_le (j+1)) (Finset.mem_range.mpr hm : 0 ∈ Finset.range m)
    have hnorm : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [clear_identity m r z hz, ← mul_div_assoc]
      have hpow : z ^ D m = z * z ^ (D m - 1) := by
        conv_lhs => rw [show D m = 1 + (D m - 1) by omega]
        rw [pow_add, pow_one]
      have hmul (a b : ℂ) : z * a * b / z ^ D m = a * b / z ^ (D m - 1) := by
        rw [hpow, show z * a * b = z * (a * b) by ring]
        exact mul_div_mul_left _ _ hz
      rw [hmul, div_div_eq_mul_div, one_mul, cleared]
    · simp [cleared, den, Finset.prod_ne_zero_iff, hr0]
    · intro z
      unfold cleared den
      rw [mul_eq_zero, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff, or_comm]
      simp only [Finset.mem_range, sub_eq_zero]
      constructor
      · rintro (⟨j,hj,he⟩ | ⟨i,hi,he⟩)
        · have hζ : (z / r) ^ (j + 1) = 1 := by
            rw [div_pow, he, div_self (pow_ne_zero _ hr0)]
          have hz' : z = (r : ℂ) * (z / r) := by
            rw [mul_comm, div_mul_cancel₀ _ hr0]
          refine Or.inl ⟨j,hj,z / r,hζ,hz',?_⟩
          conv_lhs => rw [hz']
          rw [norm_mul, root_norm hζ, mul_one, hnorm]
        · refine Or.inr ⟨i,hi,r * z,he.symm,?_,?_⟩
          · rw [mul_comm, mul_div_cancel_right₀ _ hr0]
          · have h := root_norm he.symm
            rw [norm_mul, hnorm] at h
            rw [eq_div_iff hr.ne']
            simpa [mul_comm] using h
      · rintro (⟨j,hj,ζ,hζ,rfl,_⟩ | ⟨i,hi,ζ,hζ,rfl,_⟩)
        · exact Or.inl ⟨j,hj,by rw [mul_pow, hζ, mul_one]⟩
        · exact Or.inr ⟨i,hi,by rw [mul_comm, div_mul_cancel₀ _ hr0, hζ]⟩
