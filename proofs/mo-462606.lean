import OMAStatements.S_mo_462606

private lemma mul_sq_log_le_four {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    t * (Real.log t) ^ 2 ≤ 4 := by
  by_cases h0 : t = 0
  · subst h0
    norm_num
  have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  by_cases h1 : t ≤ 1
  · have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr hpos
    have hinv_pos : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr hsqrt_pos
    have hlog_inv : Real.log (Real.sqrt t)⁻¹ ≤ (Real.sqrt t)⁻¹ := by
      have := Real.log_le_sub_one_of_pos hinv_pos
      linarith
    have hlog_eq : Real.log t⁻¹ = 2 * Real.log (Real.sqrt t)⁻¹ := by
      rw [Real.log_inv, Real.log_inv, Real.log_sqrt ht0]
      ring
    have hlog_nonneg : 0 ≤ Real.log t⁻¹ := by
      rw [Real.log_inv]
      have : Real.log t ≤ 0 := Real.log_nonpos ht0 h1
      linarith
    have hbound : Real.log t⁻¹ ≤ 2 * (Real.sqrt t)⁻¹ := by linarith
    have hsq : (Real.log t⁻¹) ^ 2 ≤ (2 * (Real.sqrt t)⁻¹) ^ 2 := by nlinarith
    have hlog_sq : (Real.log t) ^ 2 = (Real.log t⁻¹) ^ 2 := by
      rw [Real.log_inv]
      ring
    rw [hlog_sq]
    have hmul : t * (2 * (Real.sqrt t)⁻¹) ^ 2 = 4 := by
      have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0
      have hne : Real.sqrt t ≠ 0 := ne_of_gt hsqrt_pos
      field_simp
      linarith
    nlinarith
  · have h1' : 1 < t := lt_of_not_ge h1
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt h1')
    have hlog_le : Real.log t ≤ 1 := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hsq : (Real.log t) ^ 2 ≤ 1 := by nlinarith
    nlinarith

private lemma id_satisfies :
    OMA.S_mo_462606.satisfies
      (fun f : Bool → ℝ => (LinearMap.id : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) f) := by
  intro f
  change (∑ x : Bool, (f x) ^ 2 * (Real.log (|f x| / OMA.S_mo_462606.rms f)) ^ 2) ≤
    ∑ x : Bool, f x * f x
  set S : ℝ := ∑ x : Bool, (f x) ^ 2 with hS_def
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun x _ => sq_nonneg (f x))
  by_cases hS0 : S = 0
  · have hf0 : ∀ x : Bool, f x = 0 := by
      intro x
      have hle : (f x) ^ 2 ≤ S :=
        Finset.single_le_sum (f := fun y : Bool => (f y) ^ 2)
          (fun y _ => sq_nonneg (f y)) (Finset.mem_univ x)
      have hsq0 : (f x) ^ 2 = 0 := le_antisymm (hS0 ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    simp [hf0]
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
  have hrms : OMA.S_mo_462606.rms f = Real.sqrt (S / 2) := by
    simp [OMA.S_mo_462606.rms, hS_def]
  have hterm : ∀ x : Bool,
      (f x) ^ 2 * (Real.log (|f x| / OMA.S_mo_462606.rms f)) ^ 2 ≤ S / 2 := by
    intro x
    set t : ℝ := 2 * (f x) ^ 2 / S with ht_def
    have ht0 : 0 ≤ t := by positivity
    have hfx_le : (f x) ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun y : Bool => (f y) ^ 2)
        (fun y _ => sq_nonneg (f y)) (Finset.mem_univ x)
    have ht2 : t ≤ 2 := by
      rw [ht_def, div_le_iff₀ hS_pos]
      linarith
    have hdiv_eq : |f x| / OMA.S_mo_462606.rms f = Real.sqrt t := by
      rw [hrms, ht_def, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_div (sq_nonneg (f x))]
      congr 1
      field_simp
    have hlog_eq : Real.log (|f x| / OMA.S_mo_462606.rms f) = Real.log t / 2 := by
      rw [hdiv_eq, Real.log_sqrt ht0]
    rw [hlog_eq]
    have hfx_sq : (f x) ^ 2 = S / 2 * t := by
      rw [ht_def]
      field_simp
    rw [hfx_sq]
    have h4 := mul_sq_log_le_four ht0 ht2
    have heq : S / 2 * t * (Real.log t / 2) ^ 2 = S / 8 * (t * (Real.log t) ^ 2) := by ring
    rw [heq]
    nlinarith
  calc
    (∑ x : Bool, (f x) ^ 2 * (Real.log (|f x| / OMA.S_mo_462606.rms f)) ^ 2)
      ≤ ∑ _x : Bool, (S / 2) := Finset.sum_le_sum (fun x _ => hterm x)
    _ = S := by simp; ring
    _ = ∑ x : Bool, f x * f x := by
        rw [hS_def]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462606.main) := by
  intro hmain
  have hsat := hmain 10 (by norm_num) (fun _ => LinearMap.id) (fun _ => id_satisfies)
  let x0 : Fin 10 → Bool := fun _ => false
  let f : (Fin 10 → Bool) → ℝ := fun x => if x = x0 then 1 else 0
  have hineq := hsat f
  have hsum_sq : (∑ x : Fin 10 → Bool, (f x) ^ 2) = 1 := by
    rw [Finset.sum_eq_single x0]
    · simp [f]
    · intro x _ hx
      simp [f, hx]
    · intro hx
      exact absurd (Finset.mem_univ x0) hx
  have hcard : (Fintype.card (Fin 10 → Bool) : ℝ) = 1024 := by
    norm_num [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hrms : OMA.S_mo_462606.rms f = 1 / 32 := by
    rw [OMA.S_mo_462606.rms, hsum_sq, hcard]
    have h32 : (1 : ℝ) / 1024 = (1 / 32) ^ 2 := by norm_num
    rw [h32, Real.sqrt_sq (by norm_num)]
  have hrhs :
      (∑ x : Fin 10 → Bool,
        (∑ i : Fin 10,
          (LinearMap.id : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ))
            (fun b => f (Function.update x i b)) (x i)) * f x) = 10 := by
    have hinner : ∀ x : Fin 10 → Bool,
        (∑ i : Fin 10,
          (LinearMap.id : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ))
            (fun b => f (Function.update x i b)) (x i)) = 10 * f x := by
      intro x
      simp [Function.update_eq_self]
    simp_rw [hinner]
    calc
      (∑ x : Fin 10 → Bool, 10 * f x * f x)
        = 10 * ∑ x : Fin 10 → Bool, (f x) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            ring
      _ = 10 := by rw [hsum_sq]; ring
  have hlhs_ge :
      (f x0) ^ 2 * (Real.log (|f x0| / OMA.S_mo_462606.rms f)) ^ 2 ≤
        ∑ x : Fin 10 → Bool, (f x) ^ 2 * (Real.log (|f x| / OMA.S_mo_462606.rms f)) ^ 2 := by
    exact Finset.single_le_sum
      (f := fun x : Fin 10 → Bool => (f x) ^ 2 * (Real.log (|f x| / OMA.S_mo_462606.rms f)) ^ 2)
      (fun x _ => by positivity) (Finset.mem_univ x0)
  have hterm0 :
      (f x0) ^ 2 * (Real.log (|f x0| / OMA.S_mo_462606.rms f)) ^ 2 = 25 * (Real.log 2) ^ 2 := by
    rw [hrms]
    have hfx0 : f x0 = 1 := by simp [f]
    rw [hfx0]
    have h32 : |(1 : ℝ)| / (1 / 32) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    push_cast
    ring
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  nlinarith
