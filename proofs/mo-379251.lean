import OMAStatements.S_mo_379251

namespace OMA.X_mo_379251

open OMA.S_mo_379251

theorem char_sum (N : ℕ) (hN : 0 < N) (ω : ℂ) (hω : IsPrimitiveRoot ω N) (j i : ℕ) :
    ∑ t : Fin N, (ω ^ ((t : ℕ) * j) * ω⁻¹ ^ (i * (t : ℕ))) =
      if j ≡ i [MOD N] then (N : ℂ) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero hN.ne'
  set ζ : ℂ := ω ^ j * ω⁻¹ ^ i with hζ
  have e : ∀ t : ℕ, ω ^ (t * j) * ω⁻¹ ^ (i * t) = ζ ^ t := by
    intro t; rw [hζ, mul_pow, ← pow_mul, ← pow_mul, mul_comm t j]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ t)]
  have hζz : ζ = ω ^ ((j : ℤ) - i) := by
    rw [hζ, zpow_sub₀ hω0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  split_ifs with h
  · have : ζ = 1 := by
      rw [hζz, hω.zpow_eq_one_iff_dvd]
      have := (Nat.modEq_iff_dvd.mp h.symm)
      exact this
    simp [this]
  · have h1 : ζ ≠ 1 := by
      rw [hζz, Ne, hω.zpow_eq_one_iff_dvd]
      intro hd; apply h
      exact (Nat.modEq_iff_dvd.mpr hd).symm
    rw [geom_sum_eq h1]
    have : ζ ^ N = 1 := by
      rw [hζ, mul_pow, ← pow_mul, ← pow_mul, mul_comm j N, mul_comm i N, pow_mul, pow_mul,
        hω.pow_eq_one, inv_pow, hω.pow_eq_one]
      simp
    simp [this]

theorem char_sum_pi (d N : ℕ) (hN : 0 < N) (ω : ℂ) (hω : IsPrimitiveRoot ω N) (j i : Fin d → ℕ) :
    ∑ θ : Fin d → Fin N, ∏ k, (ω ^ ((θ k : ℕ) * j k) * ω⁻¹ ^ (i k * (θ k : ℕ))) =
      if (∀ k, j k ≡ i k [MOD N]) then (N : ℂ) ^ d else 0 := by
  rw [show (∑ θ : Fin d → Fin N, ∏ k, (ω ^ ((θ k : ℕ) * j k) * ω⁻¹ ^ (i k * (θ k : ℕ)))) =
      ∏ k, ∑ t : Fin N, (ω ^ ((t : ℕ) * j k) * ω⁻¹ ^ (i k * (t : ℕ))) from
    (Fintype.prod_sum (fun k (t : Fin N) => ω ^ ((t : ℕ) * j k) * ω⁻¹ ^ (i k * (t : ℕ)))).symm]
  simp_rw [char_sum N hN ω hω]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun k _ => if_pos (h k))]; simp
  · push_neg at h
    obtain ⟨k, hk⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem split_tsum {α : Type*} [DecidableEq α] (F : α → ℝ) (hF : Summable F) (s : Finset α) :
    ∑' j, (if j ∈ s then 0 else F j) = ∑' j, F j - ∑ j ∈ s, F j := by
  have h1 : ∑' j, (if j ∈ s then F j else 0) = ∑ j ∈ s, F j := by
    rw [tsum_eq_sum (s := s) (fun b hb => if_neg hb)]
    exact Finset.sum_congr rfl (fun j hj => if_pos hj)
  have s1 : Summable (fun j => if j ∈ s then F j else 0) :=
    summable_of_ne_finset_zero (s := s) (fun b hb => if_neg hb)
  have s2 : Summable (fun j => if j ∈ s then 0 else F j) := by
    have : (fun j => if j ∈ s then 0 else F j) = fun j => F j - (if j ∈ s then F j else 0) := by
      funext j; split_ifs <;> simp
    rw [this]; exact hF.sub s1
  have : ∑' j, F j = ∑' j, (if j ∈ s then F j else 0) + ∑' j, (if j ∈ s then 0 else F j) := by
    rw [← s1.tsum_add s2]; congr 1; funext j; split_ifs <;> simp
  linarith

theorem core (d : ℕ) (ρ : Fin d → ℝ) (f : (Fin d → ℂ) → ℂ) (c : (Fin d → ℕ) → ℂ) (M : ℝ)
    (hsum : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) →
      HasSum (fun i : Fin d → ℕ => c i * ∏ k, z k ^ i k) (f z))
    (hM : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) → ‖f z‖ ≤ M)
    (r : Fin d → ℝ) (hr0 : ∀ k, 0 < r k) (hr1 : ∀ k, r k < ρ k) (i : Fin d → ℕ) :
    ‖c i‖ * ∏ k, r k ^ i k ≤ M := by
  set g : (Fin d → ℕ) → ℂ := fun j => c j * ∏ k, ((r k : ℂ)) ^ j k with hgdef
  have hrn : ∀ k, ‖((r k : ℝ) : ℂ)‖ = r k := fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr0 k).le]
  have hg : Summable (fun j => ‖g j‖) := by
    have h := hsum (fun k => (r k : ℂ)) (fun k => by rw [hrn]; exact hr1 k)
    exact summable_norm_iff.mpr h.summable
  set box : ℕ → Finset (Fin d → ℕ) := fun N => Fintype.piFinset (fun _ => Finset.range N) with hbox
  have key : ∀ N : ℕ, 0 < N → (∀ k, i k < N) →
      ‖g i‖ ≤ M + (∑' j, ‖g j‖ - ∑ j ∈ box N, ‖g j‖) := by
    intro N hN hiN
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hωdef
    have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
    have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one hN.ne'
    set z : (Fin d → Fin N) → Fin d → ℂ := fun θ k => (r k : ℂ) * ω ^ (θ k : ℕ) with hz
    have hzn : ∀ θ, ∀ k, ‖z θ k‖ < ρ k := fun θ k => by
      simp only [hz, norm_mul, norm_pow, hω1, one_pow, mul_one, hrn]; exact hr1 k
    set w : (Fin d → Fin N) → ℂ := fun θ => ∏ k, ω⁻¹ ^ (i k * (θ k : ℕ)) with hw
    have hwn : ∀ θ, ‖w θ‖ = 1 := fun θ => by
      simp [hw, norm_prod, norm_pow, norm_inv, hω1]
    have H : HasSum (fun j => ∑ θ, w θ * (c j * ∏ k, z θ k ^ j k)) (∑ θ, w θ * f (z θ)) :=
      hasSum_sum (fun θ _ => (hsum (z θ) (hzn θ)).mul_left (w θ))
    have E : ∀ j, ∑ θ, w θ * (c j * ∏ k, z θ k ^ j k) =
        (N : ℂ) ^ d * (if ∀ k, j k ≡ i k [MOD N] then g j else 0) := by
      intro j
      have := char_sum_pi d N hN ω hω j i
      have e2 : (N : ℂ) ^ d * (if ∀ k, j k ≡ i k [MOD N] then g j else 0) =
          g j * (if (∀ k, j k ≡ i k [MOD N]) then (N : ℂ) ^ d else 0) := by
        split_ifs <;> ring
      rw [e2, ← this, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro θ _
      simp only [hw, hz, hgdef, mul_pow, Finset.prod_mul_distrib, ← pow_mul]
      ring
    simp_rw [E] at H
    have hNd : (N : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN.ne')
    set A := ∑ θ, w θ * f (z θ) with hA
    have H2 : HasSum (fun j => if ∀ k, j k ≡ i k [MOD N] then g j else 0) (A / (N : ℂ) ^ d) := by
      rw [← hasSum_mul_left_iff hNd, mul_div_cancel₀ _ hNd]; exact H
    have hAn : ‖A / (N : ℂ) ^ d‖ ≤ M := by
      rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
      calc ‖A‖ ≤ ∑ θ, ‖w θ * f (z θ)‖ := norm_sum_le _ _
        _ ≤ ∑ _θ : Fin d → Fin N, M := Finset.sum_le_sum (fun θ _ => by
            rw [norm_mul, hwn, one_mul]; exact hM _ (hzn θ))
        _ = M * (N : ℝ) ^ d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    set h := fun j => if ∀ k, j k ≡ i k [MOD N] then g j else 0 with hh
    have T := H2.summable.tsum_eq_add_tsum_ite i
    rw [H2.tsum_eq] at T
    have hi : h i = g i := by
      simp only [hh]; rw [if_pos (fun k => Nat.ModEq.refl _)]
    rw [hi] at T
    have hrest : ‖∑' j, (if j = i then 0 else h j)‖ ≤ ∑' j, (if j ∈ box N then 0 else ‖g j‖) := by
      have hb : ∀ j, ‖(if j = i then 0 else h j)‖ ≤ (if j ∈ box N then 0 else ‖g j‖) := by
        intro j
        by_cases hj : j = i
        · simp only [hj, if_true, norm_zero]; split_ifs <;> simp
        · rw [if_neg hj]
          by_cases hjb : j ∈ box N
          · rw [if_pos hjb]
            have hP : ¬ ∀ k, j k ≡ i k [MOD N] := by
              intro hP; apply hj; funext k
              have hjk : j k < N := by
                have := (Fintype.mem_piFinset.mp hjb) k; simpa using this
              exact Nat.ModEq.eq_of_lt_of_lt (hP k) hjk (hiN k)
            simp [hh, hP]
          · rw [if_neg hjb]
            simp only [hh]; split_ifs <;> simp
      have s2 : Summable (fun j => if j ∈ box N then 0 else ‖g j‖) := by
        refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> simp) (fun j => ?_) hg
        split_ifs <;> simp
      calc ‖∑' j, (if j = i then 0 else h j)‖ ≤ ∑' j, ‖(if j = i then 0 else h j)‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _) hb s2)
        _ ≤ _ := Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun j => norm_nonneg _) hb s2) s2
    rw [split_tsum _ hg] at hrest
    have : g i = A / (N : ℂ) ^ d - ∑' j, (if j = i then 0 else h j) := by rw [T]; ring
    rw [this]
    calc ‖A / (N : ℂ) ^ d - ∑' j, (if j = i then 0 else h j)‖
        ≤ ‖A / (N : ℂ) ^ d‖ + ‖∑' j, (if j = i then 0 else h j)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hAn hrest
  -- limit N → ∞
  have hbt : Filter.Tendsto box Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_finset_of_monotone
    · intro a b hab
      intro x hx
      rw [Fintype.mem_piFinset] at hx ⊢
      intro k; have := hx k; simp at this ⊢; omega
    · intro x
      refine ⟨∑ k, x k + 1, ?_⟩
      rw [Fintype.mem_piFinset]
      intro k
      have := Finset.single_le_sum (f := x) (fun k _ => Nat.zero_le _) (Finset.mem_univ k)
      simp; omega
  have ht : Filter.Tendsto (fun N => ∑ j ∈ box N, ‖g j‖) Filter.atTop (nhds (∑' j, ‖g j‖)) :=
    hg.hasSum.comp hbt
  have ht2 : Filter.Tendsto (fun N => M + (∑' j, ‖g j‖ - ∑ j ∈ box N, ‖g j‖)) Filter.atTop
      (nhds (M + (∑' j, ‖g j‖ - ∑' j, ‖g j‖))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.sub ht)
  rw [sub_self, add_zero] at ht2
  have hev : ∀ᶠ N in Filter.atTop, ‖g i‖ ≤ M + (∑' j, ‖g j‖ - ∑ j ∈ box N, ‖g j‖) := by
    rw [Filter.eventually_atTop]
    refine ⟨∑ k, i k + 1, fun N hN => key N (by omega) (fun k => ?_)⟩
    have := Finset.single_le_sum (f := i) (fun k _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have := ge_of_tendsto ht2 hev
  have hgn : ‖g i‖ = ‖c i‖ * ∏ k, r k ^ i k := by
    simp only [hgdef, norm_mul, norm_prod, norm_pow, hrn]
  rw [hgn] at this
  exact this

theorem X_main : ∀ (d : ℕ) (ρ : Fin d → ℝ) (f : (Fin d → ℂ) → ℂ) (c : (Fin d → ℕ) → ℂ) (M : ℝ),
    (∀ k, 0 < ρ k) →
    DifferentiableOn ℂ f {z | ∀ k, ‖z k‖ < ρ k} →
    (∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) →
      HasSum (fun i : Fin d → ℕ => c i * ∏ k, z k ^ i k) (f z)) →
    (∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) → ‖f z‖ ≤ M) →
    ∀ i : Fin d → ℕ, ‖c i‖ ≤ (2 * Real.pi) ^ d * (∏ k, ρ k ^ i k)⁻¹ * M := by
  intro d ρ f c M hρ _ hsum hM i
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (fun k => by simpa using hρ k))
  have hP : 0 < ∏ k, ρ k ^ i k := Finset.prod_pos (fun k _ => pow_pos (hρ k) _)
  have hbound : ‖c i‖ * ∏ k, ρ k ^ i k ≤ M := by
    have hcont : Continuous (fun s : ℝ => ‖c i‖ * ∏ k, (s * ρ k) ^ i k) := by fun_prop
    have ht : Filter.Tendsto (fun s : ℝ => ‖c i‖ * ∏ k, (s * ρ k) ^ i k)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (‖c i‖ * ∏ k, ρ k ^ i k)) := by
      have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using this
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact core d ρ f c M hsum hM (fun k => s * ρ k) (fun k => mul_pos hs.1 (hρ k))
      (fun k => by have := hρ k; have := hs.2; nlinarith) i
  have h2pi : 1 ≤ (2 * Real.pi) ^ d := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have h1 : ‖c i‖ ≤ (∏ k, ρ k ^ i k)⁻¹ * M := by
    rw [inv_mul_eq_div, le_div_iff₀ hP]; exact hbound
  have h3 : 0 ≤ (∏ k, ρ k ^ i k)⁻¹ * M := mul_nonneg (inv_nonneg.mpr hP.le) hM0
  calc ‖c i‖ ≤ (∏ k, ρ k ^ i k)⁻¹ * M := h1
    _ ≤ (2 * Real.pi) ^ d * ((∏ k, ρ k ^ i k)⁻¹ * M) := le_mul_of_one_le_left h3 h2pi
    _ = _ := by ring

end OMA.X_mo_379251

theorem OMA.solution : type_of% @OMA.S_mo_379251.main := OMA.X_mo_379251.X_main
