import OMAStatements.S_arxiv_2009_03553
import Mathlib

open Filter Topology Polynomial

lemma OMA.S2009.inv_tendsto :
    Tendsto (fun m : ℝ => (m : ℂ)⁻¹) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  simpa [Function.comp_def] using h

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_03553.main := by
  intro k d ell hell
  set c : ℂ := ((k + 1 : ℕ) : ℂ) / ell with hc
  have hfac : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have heq : ∀ᶠ m : ℝ in atTop,
      (∏ i ∈ Finset.range d, (c * (m : ℂ)⁻¹ ^ k + (i : ℂ) * (m : ℂ)⁻¹ ^ (k + 1))) /
        (d.factorial : ℂ) =
      (-1 : ℂ) ^ d * Ring.choose (-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell) d /
        (m : ℂ) ^ ((k + 1) * d) := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    set x : ℂ := -((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell with hx
    have hch : Ring.choose x d = (∏ i ∈ Finset.range d, (x - (i : ℂ))) / (d.factorial : ℂ) := by
      rw [eq_div_iff hfac, mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
        ← eval₂_smulOneHom_eq_smeval, Subsingleton.elim (RingHom.smulOneHom : ℤ →+* ℂ) (Int.castRingHom ℂ),
        ← eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range]
    have hfactor : ∀ i : ℕ, c * (m : ℂ)⁻¹ ^ k + (i : ℂ) * (m : ℂ)⁻¹ ^ (k + 1) =
        (-(x - (i : ℂ))) / (m : ℂ) ^ (k + 1) := by
      intro i
      rw [hx, hc, inv_pow, inv_pow]
      field_simp
      ring
    simp_rw [hfactor]
    rw [Finset.prod_div_distrib, Finset.prod_neg, Finset.prod_const, Finset.card_range, hch,
      ← pow_mul]
    field_simp
  have hlim : Tendsto (fun m : ℝ =>
      (∏ i ∈ Finset.range d, (c * (m : ℂ)⁻¹ ^ k + (i : ℂ) * (m : ℂ)⁻¹ ^ (k + 1))) /
        (d.factorial : ℂ)) atTop
      (𝓝 ((∏ i ∈ Finset.range d, (c * (0 : ℂ) ^ k + (i : ℂ) * (0 : ℂ) ^ (k + 1))) /
        (d.factorial : ℂ))) := by
    refine Tendsto.div_const (tendsto_finsetProd _ (fun i _ => ?_)) _
    exact (tendsto_const_nhds.mul (OMA.S2009.inv_tendsto.pow k)).add
      (tendsto_const_nhds.mul (OMA.S2009.inv_tendsto.pow (k + 1)))
  have hval : (∏ i ∈ Finset.range d, (c * (0 : ℂ) ^ k + (i : ℂ) * (0 : ℂ) ^ (k + 1))) /
        (d.factorial : ℂ) =
      (if k = 0 then (ell⁻¹) ^ d / (d.factorial : ℂ) else if d = 0 then 1 else 0) := by
    simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero, Finset.prod_const,
      Finset.card_range]
    split_ifs with hk hd hd
    · subst hk; rw [hc]; simp
    · subst hd; simp
    · rw [zero_pow hk, mul_zero, zero_pow hd, zero_div]
  rw [← hval]
  exact hlim.congr' heq
