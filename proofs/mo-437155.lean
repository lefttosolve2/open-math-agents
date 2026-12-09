import OMAStatements.S_mo_437155

open Polynomial

namespace OMA.S_mo_437155

private lemma tangent {a b : ℝ} {c : ℚ} {z : ℂ} (h : (c : ℝ) = a+b)
    (hz : ‖z‖ = a) (hw : ‖(c : ℂ)-z‖ = b) : z = (a : ℂ) := by
  have h₁ : z.re ≤ a := hz ▸ Complex.re_le_norm z
  have h₂ : (c : ℝ) - z.re ≤ b := by
    simpa [hw] using Complex.re_le_norm ((c : ℂ)-z)
  have hre : z.re = a := by linarith
  have him := Complex.sq_norm_sub_sq_re z
  rw [hz, hre, sub_self] at him
  exact Complex.ext (by simpa using hre) (by simpa using (sq_eq_zero_iff.mp him.symm))

private lemma both_rational {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) {A B c : ℚ}
    (hA : a^d = (A : ℝ)) (hB : b^e = (B : ℝ)) (hc : (c : ℝ) = a+b) :
    ∃ x y : ℚ, (x : ℝ) = a ∧ (y : ℝ) = b := by
  classical
  let f : ℚ[X] := X^d - C A
  let g : ℚ[X] := (C c - X)^e - C B
  have hA' : (a : ℂ)^d = (A : ℂ) := by exact_mod_cast hA
  have hB' : (b : ℂ)^e = (B : ℂ) := by exact_mod_cast hB
  have hcb : (c : ℂ) - (a : ℂ) = (b : ℂ) := by
    exact_mod_cast (show (c : ℝ) - a = b by linarith)
  have hf : aeval (a : ℂ) f = 0 := by simp [f, hA']
  have hg : aeval (a : ℂ) g = 0 := by simp [g, hcb, hB']
  have hi : IsIntegral ℚ (a : ℂ) := ⟨f, monic_X_pow_sub_C A hd.ne', hf⟩
  let m := minpoly ℚ (a : ℂ)
  let M := m.map (algebraMap ℚ ℂ)
  have hm : m ≠ 0 := minpoly.ne_zero hi
  have hM : M ≠ 0 := map_ne_zero hm
  have root_dvd {z : ℂ} (hz : z ∈ M.roots) (p : ℚ[X]) (hp : m ∣ p) :
      (p.map (algebraMap ℚ ℂ)).eval z = 0 := by
    obtain ⟨w, rfl⟩ := hp
    have hzero : M.eval z = 0 := (mem_roots hM).mp hz
    rw [Polynomial.map_mul, eval_mul]
    change M.eval z * _ = 0
    rw [hzero, zero_mul]
  have hunique (z : ℂ) (hz : z ∈ M.roots) : z = (a : ℂ) := by
    have hfa := root_dvd hz f (minpoly.dvd ℚ _ hf)
    have hgb := root_dvd hz g (minpoly.dvd ℚ _ hg)
    have hzA : z^d = (A : ℂ) := by simpa [f, sub_eq_zero] using hfa
    have hzB : ((c : ℂ)-z)^e = (B : ℂ) := by simpa [g, sub_eq_zero] using hgb
    have hnA : ‖z‖^d = a^d := by
      simpa [norm_pow, Complex.norm_real, abs_of_nonneg ha.le] using
        congrArg (fun z : ℂ => ‖z‖) (hzA.trans hA'.symm)
    have hnB : ‖(c : ℂ)-z‖^e = b^e := by
      simpa [norm_pow, Complex.norm_real, abs_of_nonneg hb.le] using
        congrArg (fun z : ℂ => ‖z‖) (hzB.trans hB'.symm)
    exact tangent hc ((pow_left_inj₀ (norm_nonneg _) ha.le hd.ne').mp hnA)
      ((pow_left_inj₀ (norm_nonneg _) hb.le he.ne').mp hnB)
  have hmem : (a : ℂ) ∈ M.roots := by
    change (a : ℂ) ∈ (m.map (algebraMap ℚ ℂ)).roots
    rw [mem_roots_map hm]
    exact minpoly.aeval ℚ (a : ℂ)
  have hset : M.roots.toFinset = {(a : ℂ)} := by
    ext z
    simp only [Multiset.mem_toFinset, Finset.mem_singleton]
    exact ⟨hunique z, fun h => h ▸ hmem⟩
  have hsep : M.Separable := (minpoly.irreducible hi).separable.map
  have hnodup : M.roots.Nodup := nodup_roots hsep
  have hdeg : m.natDegree = 1 := by
    rw [← natDegree_map (algebraMap ℚ ℂ), (IsAlgClosed.splits M).natDegree_eq_card_roots,
      ← Multiset.toFinset_card_of_nodup hnodup, hset, Finset.card_singleton]
  obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
  have hr' : (r : ℝ) = a := by simpa using congrArg Complex.re hr
  refine ⟨r, c-r, hr', ?_⟩
  push_cast
  linarith

private lemma rational_power (m : ℕ) (x : ℚ) :
    (((m : ℝ) ^ (x : ℝ)) ^ x.den) = ((((m : ℚ) ^ x.num) : ℚ) : ℝ) := by
  have hden : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
  have h : (x : ℝ) * x.den = x.num := (eq_div_iff hden).mp (Rat.cast_def x)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h, Real.rpow_intCast]
  rw [Rat.cast_zpow, Rat.cast_natCast]

private def spacingDenominator (m : ℕ) : ℕ := padicValNat m.minFac m

private lemma denominator_pos {m : ℕ} (hm : 1 < m) : 0 < spacingDenominator m := by
  let : Fact m.minFac.Prime := ⟨Nat.minFac_prime hm.ne'⟩
  change 1 ≤ padicValNat m.minFac m
  exact (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mp (by simpa using Nat.minFac_dvd m)

private lemma exponent_in_axis {m : ℕ} (hm : 1 < m) {x a : ℚ}
    (ha : (a : ℝ) = (m : ℝ)^(x : ℝ)) :
    ∃ i : ℤ, x = (i : ℚ) / (spacingDenominator m : ℚ) := by
  let p := m.minFac
  let : Fact p.Prime := ⟨Nat.minFac_prime hm.ne'⟩
  have heq : a^x.den = (m : ℚ)^x.num := by
    exact_mod_cast (show (a : ℝ)^x.den = (((m : ℚ)^x.num : ℚ) : ℝ) by
      rw [ha, rational_power])
  have hval := congrArg (padicValRat p) heq
  rw [padicValRat.pow, padicValRat.zpow, ← padicValRat_of_nat] at hval
  refine ⟨padicValRat p a, ?_⟩
  calc
    x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
    _ = (padicValRat p a : ℚ) / (spacingDenominator m : ℚ) := by
      apply (div_eq_div_iff (by exact_mod_cast x.den_nz) (by
        exact_mod_cast (denominator_pos hm).ne')).mpr
      change (x.num : ℚ) * (padicValNat p m : ℚ) = (padicValRat p a : ℚ) * (x.den : ℚ)
      rw [mul_comm (padicValRat p a : ℚ)]
      simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) hval.symm

end OMA.S_mo_437155

open OMA.S_mo_437155 in
theorem OMA.solution : type_of% @OMA.S_mo_437155.main := by
  intro m n hm hn
  let d := spacingDenominator m
  let e := spacingDenominator n
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos hm).ne'
  have he : (e : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos hn).ne'
  let u := Units.mk0 ((d : ℚ)⁻¹) (inv_ne_zero hd)
  let v := Units.mk0 ((e : ℚ)⁻¹) (inv_ne_zero he)
  let b := (Module.Basis.finTwoProd ℚ).unitsSMul ![u,v]
  refine ⟨0, b, ?_⟩
  rintro ⟨x,y⟩ ⟨hx, hy, k, hk⟩
  let a := (m : ℝ)^(x : ℝ)
  let c := (n : ℝ)^(y : ℝ)
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let sumRat : ℚ := ((m * n + 1 : ℕ) : ℚ) * (k : ℚ)
  have hsum : (sumRat : ℝ) = a+c := by
    simpa [sumRat, a, c] using hk.symm
  obtain ⟨r, s, hr, hs⟩ := both_rational (Real.rpow_pos_of_pos hm₀ _)
    (Real.rpow_pos_of_pos hn₀ _) x.den_pos y.den_pos (rational_power m x)
    (rational_power n y) hsum
  obtain ⟨i, hi⟩ := exponent_in_axis hm hr
  obtain ⟨j, hj⟩ := exponent_in_axis hn hs
  refine ⟨i, j, ?_⟩
  apply Prod.ext
  · simpa [b, u, v, Units.smul_def, Module.Basis.unitsSMul_apply, div_eq_mul_inv] using hi
  · simpa [b, u, v, Units.smul_def, Module.Basis.unitsSMul_apply, div_eq_mul_inv] using hj
