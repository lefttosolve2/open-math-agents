import OMAStatements.S_mo_110994

namespace OMA.S_mo_110994
open MeasureTheory Set

lemma exp_orth (m : ℤ) :
    ∫ t in (0:ℝ)..1, Complex.exp (-2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)
      = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hc : (-2 * Real.pi * (m : ℂ) * Complex.I) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc
    have e : ∀ t : ℝ, -2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I
        = (-2 * Real.pi * (m : ℂ) * Complex.I) * t := fun t => by ring
    simp_rw [e]
    rw [h]
    have h1 : Complex.exp (-2 * Real.pi * (m : ℂ) * Complex.I * ((1:ℝ):ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-m)
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

lemma gap_lip (f : ℝ → ℂ) (r : ℕ) (hr : 0 < r) (L : ℝ)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ L * |x - y|) :
    gap f r ≤ L / (r : ℝ) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have L0 : 0 ≤ L := by
    have := hL 0 (by simp) 1 (by simp)
    have h2 : 0 ≤ ‖f 0 - f 1‖ := norm_nonneg _
    norm_num at this; linarith
  have hosc : ∀ j : Fin r, oscillation f ((j.val : ℝ) / r) (((j.val : ℝ) + 1) / r) ≤ L / r := by
    intro j
    have hj : ((j.val : ℝ) + 1) ≤ r := by exact_mod_cast j.isLt
    apply csSup_le
    · exact ⟨_, (j.val : ℝ) / r, ⟨le_refl _, by gcongr; linarith⟩, (j.val : ℝ) / r,
        ⟨le_refl _, by gcongr; linarith⟩, rfl⟩
    · rintro d ⟨x, hx, y, hy, rfl⟩
      have h0 : (0:ℝ) ≤ (j.val : ℝ) / r := by positivity
      have h1 : ((j.val : ℝ) + 1) / r ≤ 1 := by rw [div_le_one hr']; exact hj
      refine (hL x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y
        ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans ?_
      have : |x - y| ≤ 1 / r := by
        rw [abs_le]
        have : ((j.val : ℝ) + 1) / r - (j.val : ℝ) / r = 1 / r := by field_simp; ring
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      calc L * |x - y| ≤ L * (1 / r) := by gcongr
        _ = L / r := by ring
  unfold gap
  rw [div_le_div_iff_of_pos_right hr']
  calc (∑ j : Fin r, oscillation f ((j.val : ℝ) / r) (((j.val : ℝ) + 1) / r))
      ≤ ∑ j : Fin r, L / r := Finset.sum_le_sum (fun j _ => hosc j)
    _ = L := by simp; field_simp

lemma cell_sub (r : ℕ) (hr : 0 < r) (k : ℕ) (hk : k < r) :
    Icc ((k : ℝ) / r) (((k : ℝ) + 1) / r) ⊆ Icc (0:ℝ) 1 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hj : ((k : ℝ) + 1) ≤ r := by exact_mod_cast hk
  intro t ht
  refine ⟨le_trans (by positivity) ht.1, ht.2.trans ?_⟩
  rw [div_le_one hr']; exact hj

lemma coeff_zero (f : ℝ → ℂ) : coeff f 0 = ∫ t in (0:ℝ)..1, f t := by
  simp [coeff]

lemma coeff_split (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (r : ℕ) (hr : 0 < r) :
    ∫ t in (0:ℝ)..1, f t = ∑ k ∈ Finset.range r, ∫ t in ((k:ℝ)/r)..(((k:ℝ)+1)/r), f t := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ => (k:ℝ)/r) (n := r) (by
      intro k hk
      apply hf.mono_set
      rw [uIcc_of_le (by gcongr; linarith), uIcc_of_le zero_le_one]
      have := cell_sub r hr k hk
      simpa using this)
  push_cast at this
  rw [this]; simp [hr'.ne']

lemma osc_bdd (f : ℝ → ℂ) (B : ℝ) (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) (a b : ℝ)
    (hab : Icc a b ⊆ Icc (0:ℝ) 1) :
    BddAbove {d : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, d = ‖f x - f y‖} := by
  refine ⟨2 * B, ?_⟩
  rintro d ⟨x, hx, y, hy, rfl⟩
  have := hB x (hab hx); have := hB y (hab hy)
  have := norm_sub_le (f x) (f y); linarith

lemma osc_nonneg (f : ℝ → ℂ) (B : ℝ) (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) (a b : ℝ)
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0:ℝ) 1) : 0 ≤ oscillation f a b := by
  apply le_csSup (osc_bdd f B hB a b hsub)
  exact ⟨a, ⟨le_refl _, hab⟩, a, ⟨le_refl _, hab⟩, by simp⟩

lemma avg_bound (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (B : ℝ)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) (r : ℕ) (hr : 0 < r) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖average f r x - coeff f 0‖ ≤ gap f r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have key : ∀ k : ℕ, k < r →
      ‖f ((x + k) / r) / (r:ℂ) - ∫ t in ((k:ℝ)/r)..(((k:ℝ)+1)/r), f t‖
        ≤ oscillation f ((k : ℝ) / r) (((k : ℝ) + 1) / r) / r := by
    intro k hk
    have hsub := cell_sub r hr k hk
    have hle : (k:ℝ)/r ≤ ((k:ℝ)+1)/r := by gcongr; linarith
    have hint : IntervalIntegrable f volume ((k:ℝ)/r) (((k:ℝ)+1)/r) := by
      apply hf.mono_set
      rw [uIcc_of_le hle, uIcc_of_le zero_le_one]; exact hsub
    have hp : (x + k) / r ∈ Icc ((k : ℝ) / r) (((k : ℝ) + 1) / r) := by
      constructor
      · exact div_le_div_of_nonneg_right (by linarith [hx.1]) hr'.le
      · exact div_le_div_of_nonneg_right (by linarith [hx.2]) hr'.le
    have e : f ((x + k) / r) / (r:ℂ) - ∫ t in ((k:ℝ)/r)..(((k:ℝ)+1)/r), f t
        = ∫ t in ((k:ℝ)/r)..(((k:ℝ)+1)/r), (f ((x + k) / r) - f t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
        intervalIntegral.integral_const]
      congr 1
      have : ((k:ℝ)+1)/r - (k:ℝ)/r = 1/r := by field_simp; ring
      rw [this, Complex.real_smul]; push_cast; ring
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := oscillation f ((k : ℝ) / r) (((k : ℝ) + 1) / r)) ?_).trans ?_
    · intro t ht
      rw [uIoc_of_le hle] at ht
      apply le_csSup (osc_bdd f B hB _ _ hsub)
      exact ⟨_, hp, t, ⟨ht.1.le, ht.2⟩, rfl⟩
    · have : ((k:ℝ)+1)/r - (k:ℝ)/r = 1/r := by field_simp; ring
      rw [this, abs_of_pos (by positivity)]; ring_nf; exact le_refl _
  have e2 : average f r x - coeff f 0 = ∑ k ∈ Finset.range r,
      (f ((x + k) / r) / (r:ℂ) - ∫ t in ((k:ℝ)/r)..(((k:ℝ)+1)/r), f t) := by
    rw [Finset.sum_sub_distrib, ← coeff_split f hf r hr, ← coeff_zero, average,
      Finset.sum_div]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun k => f ((x + k) / r) / (r:ℂ)) r
  rw [e2, gap, Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun k => oscillation f ((k : ℝ) / r) (((k : ℝ) + 1) / r) / r) r]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => key k (Finset.mem_range.mp hk))

lemma psi_int (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (m : ℤ) :
    IntervalIntegrable (fun s : ℝ => f s *
      Complex.exp (-2 * Real.pi * (m : ℂ) * (s : ℂ) * Complex.I)) volume 0 1 :=
  hf.mul_continuousOn (by fun_prop)

lemma exp_shift (r : ℕ) (hr : 0 < r) (k : ℤ) (j : ℕ) (t : ℝ) :
    Complex.exp (-2 * Real.pi * (((r:ℤ) * k : ℤ) : ℂ) * (((t + j) / r : ℝ) : ℂ) * Complex.I)
      = Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I) := by
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : -2 * Real.pi * (((r:ℤ) * k : ℤ) : ℂ) * (((t + j) / r : ℝ) : ℂ) * Complex.I
      = -2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I
        + ((-(k * (j:ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma coeff_avg (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (r : ℕ) (hr : 0 < r)
    (k : ℤ) : coeff (average f r) k = coeff f ((r : ℤ) * k) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  set Ψ : ℝ → ℂ := fun s => f s *
      Complex.exp (-2 * Real.pi * ((((r:ℤ) * k : ℤ)) : ℂ) * (s : ℂ) * Complex.I) with hΨ
  have hΨi : IntervalIntegrable Ψ volume 0 1 := psi_int f hf _
  have pt : ∀ t : ℝ, average f r t * Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I)
      = ∑ j ∈ Finset.range r, Ψ ((t + j) / r) / (r:ℂ) := by
    intro t
    rw [average, Fin.sum_univ_eq_sum_range (fun j => f ((t + j) / r)) r, Finset.sum_div,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hΨ]; simp only
    rw [exp_shift r hr k j t]; ring
  have hcomp : ∀ j : ℕ, j < r → IntervalIntegrable (fun t => Ψ ((t + j) / r) / (r:ℂ)) volume 0 1 := by
    intro j hj
    have h1 : IntervalIntegrable Ψ volume ((j:ℝ)/r) (((j:ℝ)+1)/r) := by
      apply hΨi.mono_set
      rw [uIcc_of_le (by gcongr; linarith), uIcc_of_le zero_le_one]
      exact cell_sub r hr j hj
    have h2 := h1.comp_add_right ((j:ℝ)/r)
    have h3 := h2.comp_mul_left (c := (r:ℝ)⁻¹)
    have e1 : ((j:ℝ)/r - (j:ℝ)/r) / (r:ℝ)⁻¹ = 0 := by simp
    have e2 : ((((j:ℝ)+1)/r) - (j:ℝ)/r) / (r:ℝ)⁻¹ = 1 := by field_simp; ring
    rw [e1, e2] at h3
    refine (h3.div_const (r:ℂ)).congr ?_
    intro t _
    simp only
    congr 2; field_simp
  unfold coeff
  simp_rw [pt]
  rw [intervalIntegral.integral_finsetSum (fun j hj => hcomp j (Finset.mem_range.mp hj))]
  rw [coeff_split _ hΨi r hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_div]
  have e : ∀ t : ℝ, Ψ ((t + j) / r) = Ψ (t / r + (j:ℝ)/r) := fun t => by congr 1; field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_comp_div_add (f := Ψ) (a := 0) (b := 1) (c := (r:ℝ)) hr'.ne' ((j:ℝ)/(r:ℝ))]
  have e1 : (0:ℝ) / (r:ℝ) + (j:ℝ)/r = (j:ℝ)/r := by simp
  have e2 : (1:ℝ) / (r:ℝ) + (j:ℝ)/r = ((j:ℝ)+1)/r := by field_simp; ring
  rw [e1, e2, Complex.real_smul, Complex.ofReal_natCast]
  have : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

noncomputable abbrev EE (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)

lemma EE_cont (m : ℤ) : Continuous (EE m) := by unfold EE; fun_prop

lemma EE_mul_conj (i j : ℤ) (t : ℝ) : EE i t * (starRingEnd ℂ) (EE j t) = EE (i - j) t := by
  unfold EE
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  simp [Complex.conj_ofReal, h2]
  ring

lemma norm_EE (m : ℤ) (t : ℝ) : ‖EE m t‖ = 1 := by
  unfold EE
  rw [Complex.norm_exp]
  simp

lemma avg_int (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (r : ℕ) (hr : 0 < r) :
    IntervalIntegrable (average f r) volume 0 1 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hcomp : ∀ j : ℕ, j < r → IntervalIntegrable (fun t => f ((t + j) / r) / (r:ℂ)) volume 0 1 := by
    intro j hj
    have h1 : IntervalIntegrable f volume ((j:ℝ)/r) (((j:ℝ)+1)/r) := by
      apply hf.mono_set
      rw [uIcc_of_le (by gcongr; linarith), uIcc_of_le zero_le_one]
      exact cell_sub r hr j hj
    have h2 := h1.comp_add_right ((j:ℝ)/r)
    have h3 := h2.comp_mul_left (c := (r:ℝ)⁻¹)
    have e1 : ((j:ℝ)/r - (j:ℝ)/r) / (r:ℝ)⁻¹ = 0 := by simp
    have e2 : ((((j:ℝ)+1)/r) - (j:ℝ)/r) / (r:ℝ)⁻¹ = 1 := by field_simp; ring
    rw [e1, e2] at h3
    refine (h3.div_const (r:ℂ)).congr ?_
    intro t _
    simp only
    congr 2; field_simp
  have : average f r = fun t => ∑ j ∈ Finset.range r, f ((t + j) / r) / (r:ℂ) := by
    funext t
    rw [average, Fin.sum_univ_eq_sum_range (fun j => f ((t + j) / r)) r, Finset.sum_div]
  rw [this]
  have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) (Finset.range r)
    (f := fun j t => f ((t + j) / r) / (r:ℂ)) (fun j hj => hcomp j (Finset.mem_range.mp hj))
  have e : (fun t => ∑ j ∈ Finset.range r, f ((t + j) / r) / (r:ℂ))
      = ∑ j ∈ Finset.range r, (fun t => f ((t + j) / r) / (r:ℂ)) := by
    funext t; simp [Finset.sum_apply]
  rw [e]; exact this

lemma coeff_h (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (r : ℕ) (hr : 0 < r) (m : ℤ) :
    ∫ t in (0:ℝ)..1, (average f r t - coeff f 0) * EE m t
      = coeff f ((r:ℤ) * m) - (if m = 0 then coeff f 0 else 0) := by
  have hA := avg_int f hf r hr
  have hi : IntervalIntegrable (fun t => average f r t * EE m t) volume 0 1 :=
    hA.mul_continuousOn (EE_cont m).continuousOn
  have hc : IntervalIntegrable (fun t => coeff f 0 * EE m t) volume 0 1 :=
    ((EE_cont m).const_mul _).intervalIntegrable _ _
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hi hc, intervalIntegral.integral_const_mul]
  have := coeff_avg f hf r hr m
  unfold coeff at this
  unfold EE
  rw [this, exp_orth]
  split_ifs <;> simp [coeff]

lemma gram {n : ℕ} (a b : Fin n → ℂ) :
    ∫ t in (0:ℝ)..1, ∑ i, ∑ j, a i * b j * EE ((i.val:ℤ) - (j.val:ℤ)) t = ∑ i, a i * b i := by
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => (EE_cont _).const_mul _)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    ((EE_cont _).const_mul _).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  unfold EE
  simp_rw [exp_orth, sub_eq_zero, Int.natCast_inj, Fin.val_inj]
  simp

lemma normsq_int {n : ℕ} (a : Fin n → ℂ) :
    ∫ t in (0:ℝ)..1, ‖∑ i, a i * EE (i.val:ℤ) t‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have pt : ∀ t : ℝ, ((‖∑ i, a i * EE (i.val:ℤ) t‖ ^ 2 : ℝ) : ℂ)
      = ∑ i, ∑ j, a i * (starRingEnd ℂ) (a j) * EE ((i.val:ℤ) - (j.val:ℤ)) t := by
    intro t
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← EE_mul_conj]; ring
  simp_rw [pt]
  rw [gram]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj']

lemma W_cont {n : ℕ} (a : Fin n → ℂ) : Continuous (fun t => ∑ i, a i * EE (i.val:ℤ) t) :=
  continuous_finsetSum _ (fun i _ => (EE_cont _).const_mul _)

lemma comp_repr (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (r : ℕ) (hr : 0 < r)
    {n : ℕ} (u v : Fin n → ℂ) :
    compressed f r u v = ∫ t in (0:ℝ)..1, (average f r t - coeff f 0) *
      ((∑ i, star (u i) * EE (i.val:ℤ) t) *
        (starRingEnd ℂ) (∑ j, star (v j) * EE (j.val:ℤ) t)) := by
  have hint : ∀ m : ℤ, IntervalIntegrable (fun t => (average f r t - coeff f 0) * EE m t)
      volume 0 1 := fun m =>
    ((avg_int f hf r hr).sub intervalIntegrable_const).mul_continuousOn (EE_cont m).continuousOn
  have pt : ∀ t : ℝ, (average f r t - coeff f 0) *
      ((∑ i, star (u i) * EE (i.val:ℤ) t) *
        (starRingEnd ℂ) (∑ j, star (v j) * EE (j.val:ℤ) t))
      = ∑ i, ∑ j, (star (u i) * v j) *
          ((average f r t - coeff f 0) * EE ((i.val:ℤ) - (j.val:ℤ)) t) := by
    intro t
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← EE_mul_conj]
    simp only [Complex.star_def, Complex.conj_conj]; ring
  simp_rw [pt]
  have hsum : ∀ i : Fin n, IntervalIntegrable (fun t => ∑ j, (star (u i) * v j) *
          ((average f r t - coeff f 0) * EE ((i.val:ℤ) - (j.val:ℤ)) t)) volume 0 1 := by
    intro i
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) Finset.univ
      (f := fun j t => (star (u i) * v j) *
          ((average f r t - coeff f 0) * EE ((i.val:ℤ) - (j.val:ℤ)) t))
      (fun j _ => (hint _).const_mul _)
    have e : (fun t => ∑ j, (star (u i) * v j) *
          ((average f r t - coeff f 0) * EE ((i.val:ℤ) - (j.val:ℤ)) t))
        = ∑ j, (fun t => (star (u i) * v j) *
          ((average f r t - coeff f 0) * EE ((i.val:ℤ) - (j.val:ℤ)) t)) := by
      funext t; simp [Finset.sum_apply]
    rw [e]; exact this
  rw [intervalIntegral.integral_finsetSum (fun i _ => hsum i)]
  unfold compressed
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hint _).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, coeff_h f hf r hr]
  have : ((i.val:ℤ) - (j.val:ℤ) = 0) ↔ i = j := by
    rw [sub_eq_zero, Int.natCast_inj, Fin.val_inj]
  simp only [this]
  ring

lemma amgm (a b l : ℝ) (hl : 0 < l) : a * b ≤ (l * a ^ 2 + b ^ 2 / l) / 2 := by
  rw [← sub_nonneg]
  have : (l * a ^ 2 + b ^ 2 / l) / 2 - a * b = (l * a - b) ^ 2 / (2 * l) := by
    field_simp; ring
  rw [this]; positivity

lemma comp_bound (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (r : ℕ) (hr : 0 < r)
    (G : ℝ) (hG : ∀ x ∈ Icc (0:ℝ) 1, ‖average f r x - coeff f 0‖ ≤ G)
    {n : ℕ} (u v : Fin n → ℂ) (l : ℝ) (hl : 0 < l) :
    ‖compressed f r u v‖ ≤ G * (l * ∑ i, ‖u i‖ ^ 2 + (∑ i, ‖v i‖ ^ 2) / l) / 2 := by
  have G0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 (by simp))
  rw [comp_repr f hf r hr]
  set A := fun t => ∑ i, star (u i) * EE (i.val:ℤ) t with hA
  set B := fun t => ∑ j, star (v j) * EE (j.val:ℤ) t with hB
  have cA : Continuous A := W_cont _
  have cB : Continuous B := W_cont _
  have IA : ∫ t in (0:ℝ)..1, ‖A t‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
    rw [hA, normsq_int]; simp
  have IB : ∫ t in (0:ℝ)..1, ‖B t‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    rw [hB, normsq_int]; simp
  have iA : IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume 0 1 :=
    (cA.norm.pow 2).intervalIntegrable _ _
  have iB : IntervalIntegrable (fun t => ‖B t‖ ^ 2) volume 0 1 :=
    (cB.norm.pow 2).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t =>
      G / 2 * (l * ‖A t‖ ^ 2 + ‖B t‖ ^ 2 / l)) zero_le_one
      (Filter.Eventually.of_forall fun t ht => ?_) ?_).trans (le_of_eq ?_)
  · rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 := hG t ⟨ht.1.le, ht.2⟩
    have h2 := amgm ‖A t‖ ‖B t‖ l hl
    calc ‖average f r t - coeff f 0‖ * (‖A t‖ * ‖B t‖) ≤ G * (‖A t‖ * ‖B t‖) := by
          gcongr
      _ ≤ G * ((l * ‖A t‖ ^ 2 + ‖B t‖ ^ 2 / l) / 2) := by gcongr
      _ = _ := by ring
  · exact ((iA.const_mul l).add (iB.div_const l)).const_mul _
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (iA.const_mul l)
      (iB.div_const l), intervalIntegral.integral_const_mul, intervalIntegral.integral_div, IA, IB]
    ring

end OMA.S_mo_110994

theorem OMA.solution : type_of% @OMA.S_mo_110994.main := by
  open OMA.S_mo_110994 in
  intro f _ hf hBex r hr
  obtain ⟨B, hB⟩ := hBex
  refine ⟨coeff_avg f hf r hr, avg_bound f hf B hB r hr, ?_, gap_lip f r hr⟩
  intro n u v
  have hG := avg_bound f hf B hB r hr
  have G0 : 0 ≤ gap f r := (norm_nonneg _).trans (hG 0 (by simp))
  by_cases hu : ∑ i, ‖u i‖ ^ 2 = 0
  · have : ∀ i, u i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hu i
        (Finset.mem_univ _)
      simpa using this
    have : compressed f r u v = 0 := by simp [compressed, this]
    rw [this, norm_zero]; positivity
  by_cases hv : ∑ i, ‖v i‖ ^ 2 = 0
  · have : ∀ i, v i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hv i
        (Finset.mem_univ _)
      simpa using this
    have : compressed f r u v = 0 := by simp [compressed, this]
    rw [this, norm_zero]; positivity
  have su0 : 0 < ∑ i, ‖u i‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => by positivity) (Ne.symm hu)
  have sv0 : 0 < ∑ i, ‖v i‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => by positivity) (Ne.symm hv)
  set a := Real.sqrt (∑ i, ‖u i‖ ^ 2) with ha
  set b := Real.sqrt (∑ i, ‖v i‖ ^ 2) with hb
  have a0 : 0 < a := Real.sqrt_pos.mpr su0
  have b0 : 0 < b := Real.sqrt_pos.mpr sv0
  have ea : ∑ i, ‖u i‖ ^ 2 = a ^ 2 := (Real.sq_sqrt su0.le).symm
  have eb : ∑ i, ‖v i‖ ^ 2 = b ^ 2 := (Real.sq_sqrt sv0.le).symm
  have := comp_bound f hf r hr (gap f r) hG u v (b / a) (by positivity)
  refine this.trans (le_of_eq ?_)
  rw [ea, eb]
  field_simp
  ring
