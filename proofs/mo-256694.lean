import OMAStatements.S_mo_256694
open OMA.S_mo_256694 Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_256694.main := by
  intro X _ _ Ω S hΩ hS R U B L hR hU hB hL E hE K
  have hK : 0 ≤ K := by unfold K; positivity
  have decay (x : X) (hx : x ∈ Ω) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      E x r ≤ K*r := by
    -- Reserve a quadratic term in the induction bound to absorb the error.
    have aux (n : ℕ) (s : ℝ) (hs : 0 < s) (hsR : s ≤ R) (hn : R ≤ s * 2^n) :
        E x s ≤ K*s - 4*B*s^2 := by
      induction n generalizing s with
      | zero =>
        simp only [pow_zero,mul_one] at hn
        have h := (hE x hx s hs hsR).2.1
        obtain rfl := le_antisymm hsR hn
        unfold K
        rw [add_mul, div_mul_cancel₀ _ hs.ne']
        linarith
      | succ n ih =>
        by_cases h : 2*s ≤ R
        · have hu := ih (2*s) (by positivity) h (by rw [pow_succ] at hn; linarith)
          obtain ⟨hpos,_,H,V,_,hv,horth,htest,hhalf⟩ := hE x hx (2*s) (by positivity) h
          rw [show 2*s/2 = s by ring] at hhalf
          have hh : H ≤ E x (2*s) := by
            by_contra! hc
            nlinarith [sq_nonneg V]
          have he : V ≤ B*(2*s)^2 := by
            rcases hv.eq_or_lt with hzero|hpos'
            · rw [← hzero]; positivity
            exact le_of_mul_le_mul_right (by rw [← sq]; exact htest) hpos'
          linarith
        · have hbase := (hE x hx s hs hsR).2.1
          have hbig : U ≤ 2*U/R*s := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hR]
            nlinarith
          unfold K
          linarith [mul_nonneg (mul_nonneg hB hs.le) (sub_nonneg.mpr hsR)]
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ) < 2)
    have h := aux n r hr hrR (by rw [mul_comm]; exact ((div_lt_iff₀ hr).mp hn).le)
    linarith [show 0 ≤ B*r^2 by positivity]
  constructor
  · intro x hx r hr hrR
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hE x hx r hr hrR).1 (decay x hx r hr hrR) 2
  intro u g ρ hρ hg hu
  have hl : LipschitzOnWith (Real.toNNReal (L*K)) u S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.coe_toNNReal _ (mul_nonneg hL hK), dist_eq_norm, dist_eq_norm]
    apply le_of_tendsto ((hu x hx).sub (hu y hy)).norm
    filter_upwards with n
    apply hΩ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun t ht => (hg n t ht).1) _ (hS hy) (hS hx)
    intro t ht
    have hr := (hρ n).1
    calc
      _ ≤ L / ρ n * E t (ρ n) := (hg n t ht).2
      _ ≤ L / ρ n * (K * ρ n) :=
        mul_le_mul_of_nonneg_left (decay t ht _ hr (hρ n).2) (by positivity)
      _ = L * K := by field_simp
  exact hl.extend_real
