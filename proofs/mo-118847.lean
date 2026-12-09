import OMAStatements.S_mo_118847

open OMA.S_mo_118847 Set MeasureTheory

namespace MO118847

/-- The partial derivative in `x` from the joint derivative. -/
lemma partial_x {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => w p.1 p.2) (x, t)) :
    HasDerivAt (fun y => w y t) (fderiv ℝ (fun p : ℝ × ℝ => w p.1 p.2) (x, t) (1, 0)) x := by
  have hγ : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact h.hasFDerivAt.comp_hasDerivAt x hγ

/-- The partial derivative in `t` from the joint derivative. -/
lemma partial_t {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => w p.1 p.2) (x, t)) :
    HasDerivAt (fun s => w x s) (fderiv ℝ (fun p : ℝ × ℝ => w p.1 p.2) (x, t) (0, 1)) t := by
  have hγ : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact h.hasFDerivAt.comp_hasDerivAt t hγ

/-- Solutions are constant along the characteristics `x (T - s) = const`. -/
lemma char_formula {T : ℝ} (hT : 0 < T) {w₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsClassicalSolution T w₀ w) {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ico 0 T) :
    w x t = w₀ (x * ((T - t) / T)) := by
  obtain ⟨hcont, hinit, hpde⟩ := hw
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · subst h0
    rw [sub_zero, div_self hT.ne', mul_one]
    exact hinit x (Ioo_subset_Icc_self hx)
  · have hTt : 0 < T - t := sub_pos.mpr ht.2
    have hKpos : 0 < x * (T - t) := mul_pos hx.1 hTt
    let γ : ℝ → ℝ × ℝ := fun s => (x * (T - t) / (T - s), s)
    let g : ℝ → ℝ := fun s => w (x * (T - t) / (T - s)) s
    have hmaps : MapsTo γ (Icc 0 t) (Icc 0 1 ×ˢ Icc 0 T) := by
      intro s hs
      have hTs : 0 < T - s := by linarith [hs.2, ht.2]
      refine ⟨⟨?_, ?_⟩, hs.1, by linarith [hs.2, ht.2]⟩
      · exact (div_pos hKpos hTs).le
      · rw [div_le_one hTs]
        nlinarith [hx.1, hx.2, hs.2]
    have hγc : ContinuousOn γ (Icc 0 t) := by
      have hden : ∀ s ∈ Icc 0 t, T - s ≠ 0 := by
        intro s hs
        have h := hs.2
        have : 0 < T - s := by linarith
        exact this.ne'
      have hc1 : ContinuousOn (fun s : ℝ => x * (T - t) / (T - s)) (Icc 0 t) :=
        ContinuousOn.div continuousOn_const (by fun_prop) hden
      exact hc1.prodMk continuousOn_id
    have hgc : ContinuousOn g (Icc 0 t) := hcont.comp hγc hmaps
    have hgd : ∀ s ∈ Ioo 0 t, HasDerivAt g ((fun _ => (0 : ℝ)) s) s := by
      intro s hs
      have hTs : 0 < T - s := by linarith [hs.2, ht.2]
      have hy : x * (T - t) / (T - s) ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos hKpos hTs, ?_⟩
        rw [div_lt_one hTs]
        nlinarith [hx.1, hx.2, hs.2]
      have hs' : s ∈ Ioo 0 T := ⟨hs.1, by linarith [hs.2, ht.2]⟩
      obtain ⟨hdiff, hpdeq⟩ := hpde _ hy s hs'
      have h1 : HasDerivAt (fun r => x * (T - t) / (T - r)) (x * (T - t) / (T - s) ^ 2) s := by
        have hd : HasDerivAt (fun r => T - r) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub T
        have := (hasDerivAt_const s (x * (T - t))).div hd hTs.ne'
        exact this.congr_deriv (by ring)
      have hγd : HasDerivAt γ (x * (T - t) / (T - s) ^ 2, (1 : ℝ)) s :=
        h1.prodMk (hasDerivAt_id s)
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := γ) s hdiff.hasFDerivAt hγd
      set L := fderiv ℝ (fun p : ℝ × ℝ => w p.1 p.2) (x * (T - t) / (T - s), s) with hL
      have hLx := (partial_x hdiff).deriv
      have hLt := (partial_t hdiff).deriv
      have hsplit : L (x * (T - t) / (T - s) ^ 2, 1) =
          x * (T - t) / (T - s) ^ 2 * L (1, 0) + L (0, 1) := by
        have hv : ((x * (T - t) / (T - s) ^ 2 : ℝ), (1 : ℝ)) =
            (x * (T - t) / (T - s) ^ 2) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hv, map_add, map_smul, smul_eq_mul]
      have hzero : L (x * (T - t) / (T - s) ^ 2, 1) = 0 := by
        rw [hsplit, ← hLx, ← hLt]
        have hc : x * (T - t) / (T - s) ^ 2 = x * (T - t) / (T - s) / (T - s) := by
          rw [div_div, sq]
        rw [hc]
        linarith [hpdeq]
      rw [hzero] at hcomp
      exact hcomp
    obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) htpos hgc hgd
    have hgt : g t = g 0 := by
      have h' : (g t - g 0) / (t - 0) = 0 := hc'.symm
      rw [div_eq_zero_iff] at h'
      rcases h' with h | h
      · linarith
      · exfalso; linarith
    have e1 : g t = w x t := by
      simp only [g]
      rw [mul_div_assoc, div_self hTt.ne', mul_one]
    have hmem : x * (T - t) / (T - 0) ∈ Icc (0 : ℝ) 1 := (hmaps ⟨le_refl 0, htpos.le⟩).1
    have e0 : g 0 = w₀ (x * ((T - t) / T)) := by
      simp only [g]
      rw [hinit _ hmem, sub_zero, mul_div_assoc]
    rw [← e1, hgt, e0]

lemma cont_w0 {T : ℝ} (hT : 0 < T) {w₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsClassicalSolution T w₀ w) : ContinuousOn w₀ (Icc 0 1) := by
  obtain ⟨hcont, hinit, -⟩ := hw
  have hmaps : MapsTo (fun x : ℝ => (x, (0 : ℝ))) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 T) :=
    fun x hx => ⟨hx, le_refl 0, hT.le⟩
  have h1 : ContinuousOn (fun x => w x 0) (Icc 0 1) :=
    hcont.comp (continuousOn_id.prodMk continuousOn_const) hmaps
  exact h1.congr (fun x hx => (hinit x hx).symm)

/-- Part 1: the stability estimate with constant `T/(T-t)`. -/
lemma stability {T : ℝ} (hT : 0 < T) {w₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsClassicalSolution T w₀ w) (t : ℝ) (ht : t ∈ Ico 0 T) :
    L2sq (fun x => w x t) ≤ T / (T - t) * L2sq w₀ := by
  have hTt : 0 < T - t := sub_pos.mpr ht.2
  have hs0 : 0 < (T - t) / T := div_pos hTt hT
  have hs1 : (T - t) / T ≤ 1 := by rw [div_le_one hT]; linarith [ht.1]
  have h1 : L2sq (fun x => w x t) = ∫ x in (0 : ℝ)..1, (w₀ (x * ((T - t) / T))) ^ 2 := by
    unfold L2sq
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only
    rw [char_formula hT hw hx ht]
  have h2 : ∫ x in (0 : ℝ)..1, (w₀ (x * ((T - t) / T))) ^ 2 =
      ((T - t) / T)⁻¹ * ∫ y in (0 : ℝ)..((T - t) / T), (w₀ y) ^ 2 := by
    have := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1) (fun y => w₀ y ^ 2)
      hs0.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at this
    exact this
  have h3 : ∫ y in (0 : ℝ)..((T - t) / T), (w₀ y) ^ 2 ≤ ∫ y in (0 : ℝ)..1, (w₀ y) ^ 2 := by
    apply intervalIntegral.integral_mono_interval le_rfl hs0.le hs1
    · exact Filter.Eventually.of_forall (fun y => sq_nonneg (w₀ y))
    · exact ((cont_w0 hT hw).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hsinv : ((T - t) / T)⁻¹ = T / (T - t) := inv_div _ _
  rw [h1, h2, hsinv]
  unfold L2sq
  exact mul_le_mul_of_nonneg_left h3 (div_nonneg hT.le hTt.le)

/-- The explicit solutions `(1 - x (T - t)/T)^n`. -/
lemma example_sol {T : ℝ} (hT : 0 < T) (n : ℕ) :
    IsClassicalSolution T (fun y => (1 - y) ^ n) (fun x t => (1 - x * ((T - t) / T)) ^ n) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    fun_prop
  · intro x _
    simp only
    rw [sub_zero, div_self hT.ne', mul_one]
  · intro x _ t ht
    have hTt : T - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    refine ⟨by fun_prop, ?_⟩
    have hdt : HasDerivAt (fun s => (1 - x * ((T - s) / T)) ^ n)
        (n * (1 - x * ((T - t) / T)) ^ (n - 1) * (x / T)) t := by
      have h1 : HasDerivAt (fun s => 1 - x * ((T - s) / T)) (x / T) t := by
        have := ((((hasDerivAt_id t).const_sub T).div_const T).const_mul x).const_sub 1
        exact this.congr_deriv (by ring)
      exact h1.fun_pow n
    have hdx : HasDerivAt (fun y => (1 - y * ((T - t) / T)) ^ n)
        (n * (1 - x * ((T - t) / T)) ^ (n - 1) * (-((T - t) / T))) x := by
      have h1 : HasDerivAt (fun y => 1 - y * ((T - t) / T)) (-((T - t) / T)) x := by
        have := ((hasDerivAt_id x).mul_const ((T - t) / T)).const_sub 1
        exact this.congr_deriv (by ring)
      exact h1.fun_pow n
    rw [hdt.deriv, hdx.deriv]
    field_simp
    ring

lemma integral_pow_lin (s : ℝ) (hs : s ≠ 0) (m : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x * s) ^ m = (1 - (1 - s) ^ (m + 1)) / (s * (m + 1)) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  set c : ℝ := -1 / (s * (m + 1)) with hc
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => (1 - x * s) ^ (m + 1) * c) ((1 - x * s) ^ m) x := by
    intro x _
    have h1 : HasDerivAt (fun x => 1 - x * s) (-s) x :=
      (((hasDerivAt_id x).mul_const s).const_sub 1).congr_deriv (by ring)
    have h2 := (h1.fun_pow (m + 1)).mul_const c
    refine h2.congr_deriv ?_
    rw [Nat.add_sub_cancel, hc]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [one_mul, zero_mul, sub_zero, one_pow]
  rw [hc]
  field_simp
  ring

lemma L2sq_lin (s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    L2sq (fun x => (1 - x * s) ^ n) = (1 - (1 - s) ^ (2 * n + 1)) / (s * (2 * n + 1)) := by
  unfold L2sq
  simp_rw [← pow_mul]
  rw [mul_comm n 2, integral_pow_lin s hs (2 * n)]
  push_cast
  ring

lemma L2sq_init (n : ℕ) : L2sq (fun y => (1 - y) ^ n) = 1 / (2 * n + 1) := by
  have h := L2sq_lin 1 one_ne_zero n
  simp only [mul_one, sub_self, one_mul] at h
  rw [h, zero_pow (by omega), sub_zero]

end MO118847

theorem OMA.solution : type_of% @OMA.S_mo_118847.main := by
  intro T hT
  refine ⟨fun w₀ w hw t ht => MO118847.stability hT hw t ht, ?_, ?_⟩
  · intro t ht c hc
    have hTt : 0 < T - t := sub_pos.mpr ht.2
    set s := (T - t) / T with hsdef
    have hs0 : 0 < s := div_pos hTt hT
    have hs1 : s ≤ 1 := by rw [hsdef, div_le_one hT]; linarith [ht.1]
    have hcs : c * s < 1 := by
      have : c < s⁻¹ := by rw [hsdef, inv_div]; exact hc
      calc c * s < s⁻¹ * s := mul_lt_mul_of_pos_right this hs0
        _ = 1 := inv_mul_cancel₀ hs0.ne'
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hcs) (show 1 - s < 1 by linarith)
    have hpow : (1 - s) ^ (2 * n + 1) ≤ (1 - s) ^ n :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    refine ⟨_, _, MO118847.example_sol hT n, ?_⟩
    rw [MO118847.L2sq_init n]
    show c * (1 / (2 * (n : ℝ) + 1)) < L2sq (fun x => (1 - x * s) ^ n)
    rw [MO118847.L2sq_lin s hs0.ne' n]
    have hN : (0 : ℝ) < 2 * n + 1 := by positivity
    rw [mul_one_div, div_lt_div_iff₀ hN (mul_pos hs0 hN)]
    have key : c * s < 1 - (1 - s) ^ (2 * n + 1) := by linarith
    nlinarith [key, hN]
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h := hC _ _ (MO118847.example_sol hT n) T ⟨hT.le, le_rfl⟩
    rw [MO118847.L2sq_init n] at h
    have hfin : L2sq (fun x => (1 - x * ((T - T) / T)) ^ n) = 1 := by
      unfold L2sq
      simp
    have hN : (0 : ℝ) < 2 * n + 1 := by positivity
    change L2sq (fun x => (1 - x * ((T - T) / T)) ^ n) ≤ C * (1 / (2 * n + 1)) at h
    rw [hfin, mul_one_div, le_div_iff₀ hN] at h
    have : (n : ℝ) ≥ 0 := by positivity
    linarith
