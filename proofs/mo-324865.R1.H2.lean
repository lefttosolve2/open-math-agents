import OMAReductions.R_mo_324865_R1

open Polynomial Finset

-- Credit: @parton69
-- Proof strategy: @AndrewG179, author of the merged reduction.

private noncomputable def shiftedFactorial (n : ℕ) : ℚ[X] :=
  (∏ i ∈ range n, ∑ j ∈ range (i+1), (X : ℚ[X])^j) + 1

private theorem eval_shifted (n : ℕ) (z : ℂ) :
    aeval z (shiftedFactorial n) = (∏ i ∈ range n, ∑ j ∈ range (i+1), z^j) + 1 := by
  simp [shiftedFactorial, map_add, map_prod, map_sum, map_pow]

private theorem transfer_root {m n : ℕ} {z w : ℂ} (hm : 0 < m)
    (hz : IsPrimitiveRoot z m) (hw : IsPrimitiveRoot w m)
    (h : (∏ i ∈ range n, ∑ j ∈ range (i+1), z^j) = -1) :
    (∏ i ∈ range n, ∑ j ∈ range (i+1), w^j) = -1 := by
  have hz0 : aeval z (shiftedFactorial n) = 0 := by rw [eval_shifted,h,neg_add_cancel]
  have hd := minpoly.dvd ℚ z hz0
  rw [← cyclotomic_eq_minpoly_rat hz hm] at hd
  have hw0 : aeval w (cyclotomic m ℚ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_cyclotomic, ← IsRoot.def]
    exact hw.isRoot_cyclotomic hm
  obtain ⟨q,hq⟩ := hd
  have H : aeval w (shiftedFactorial n) = 0 := by rw [hq,map_mul,hw0,zero_mul]
  rw [eval_shifted] at H
  linear_combination H

private theorem sin_strict_interior {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < Real.pi-a) :
    Real.sin a < Real.sin b := by
  by_cases hb' : b ≤ Real.pi/2
  · apply Real.strictMonoOn_sin _ _ hab
    · exact ⟨by linarith [Real.pi_pos], hab.le.trans hb'⟩
    · exact ⟨by linarith [Real.pi_pos], hb'⟩
  · rw [← Real.sin_pi_sub b]
    have hb'' : Real.pi-b ≤ Real.pi/2 := by linarith
    have hb''' : a < Real.pi-b := by linarith
    apply Real.strictMonoOn_sin _ _ hb'''
    · exact ⟨by linarith [Real.pi_pos], hb'''.le.trans hb''⟩
    · exact ⟨by linarith [Real.pi_pos], hb''⟩

private theorem sin_min_interior {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.pi-a) :
    Real.sin a ≤ Real.sin b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  rcases hb.eq_or_lt with rfl | hb
  · rw [Real.sin_pi_sub]
  exact (sin_strict_interior ha hab hb).le

private noncomputable def principal (m : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/m)

private theorem norm_principal_pow_sub {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    ‖principal m ^ k -1‖ = 2*Real.sin ((k:ℝ)*(Real.pi/m)) := by
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hn : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hc : (k:ℝ) < m := by exact_mod_cast hk
  have hpos : 0 ≤ (k:ℝ)*(Real.pi/m) := by positivity
  have hle : (k:ℝ)*(Real.pi/m) ≤ Real.pi := by
    rw [← mul_div_assoc, div_le_iff₀ hmp]
    linarith [mul_nonneg (sub_nonneg.mpr hc.le) Real.pi_nonneg]
  have he : principal m ^ k = Complex.exp (Complex.I*((2*(k:ℝ)*(Real.pi/m):ℝ):ℂ)) := by
    unfold principal
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one]
  have he' : (2*(k:ℝ)*(Real.pi/m))/2 = (k:ℝ)*(Real.pi/m) := by ring
  rw [he',Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hpos hle))]

private theorem norm_geometric {m k : ℕ} (hm : 1 < m) (hk : k < m) :
    ‖∑ j ∈ range k, principal m ^ j‖ = Real.sin ((k:ℝ)*(Real.pi/m)) / Real.sin (Real.pi/m) := by
  have hmp : (1:ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < Real.pi/(m:ℝ) := by positivity
  have hp1 : Real.pi/(m:ℝ) < Real.pi := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hps := Real.sin_pos_of_pos_of_lt_pi hp0 hp1
  have h := congrArg (fun z : ℂ => ‖z‖) (geom_sum_mul (principal m) k)
  rw [norm_mul, norm_principal_pow_sub (hm:=by omega) hk] at h
  have hbase := norm_principal_pow_sub (m:=m) (k:=1) (zero_lt_one.trans hm) hm
  simp only [pow_one, Nat.cast_one, one_mul] at hbase
  rw [hbase] at h
  apply (eq_div_iff hps.ne').2
  linarith

private theorem principal_product {n m : ℕ} (hn : 3 ≤ n) (hm : n < m) :
    (∏ i ∈ range n, ∑ j ∈ range (i+1), principal m ^ j) ≠ -1 := by
  have hnp : (n:ℝ) < m := by exact_mod_cast hm
  have hmp : (3:ℝ) < m := by exact_mod_cast show 3 < m by omega
  have ht0 : 0 < Real.pi/(m:ℝ) := by positivity
  have ht1 : Real.pi/(m:ℝ) < Real.pi := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht0 ht1
  have bound (i : ℕ) (hi : i ∈ range n) :
      1 ≤ ‖∑ j ∈ range (i+1), principal m ^ j‖ := by
    have hip := mem_range.mp hi
    have hik : i+1 ≤ n := by omega
    have hcast : ((i+1:ℕ):ℝ) ≤ (m:ℝ)-1 := by
      have hs : ((i+2:ℕ):ℝ) ≤ m := by exact_mod_cast (show i+2 ≤ m by omega)
      push_cast at hs ⊢
      linarith
    rw [norm_geometric (by omega : 1 < m) (by omega : i+1 < m), le_div_iff₀ hsin, one_mul]
    apply sin_min_interior ht0
    · have hpos : (1:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ i+1 by omega)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpos ht0.le
    · have he : Real.pi = (m:ℝ)*(Real.pi/m) := by field_simp
      have H := mul_le_mul_of_nonneg_right hcast ht0.le
      rw [sub_mul, one_mul, ← he] at H
      exact H
  have hstrict : 1 < ‖∑ j ∈ range (1+1), principal m ^ j‖ := by
    rw [norm_geometric (by omega : 1 < m) (by omega : 1+1 < m), lt_div_iff₀ hsin, one_mul]
    apply sin_strict_interior ht0
    · norm_num
      linarith
    · norm_num
      have he : Real.pi = (m:ℝ)*(Real.pi/m) := by field_simp
      nlinarith [mul_pos (sub_pos.mpr hmp) ht0]
  intro bad
  have hex : ‖∑ j ∈ range (1+1), principal m ^ j‖ ≤ ‖∏ i ∈ range n, ∑ j ∈ range (i+1), principal m ^ j‖ := by
    rw [norm_prod]
    let F (i : ℕ) := ‖∑ j ∈ range (i+1), principal m ^ j‖
    have he : 1 ∈ range n := mem_range.mpr (by omega)
    have hprod : 1 ≤ ∏ i ∈ (range n).erase 1, F i := by
      simpa only [Finset.prod_const_one] using (Finset.prod_le_prod
        (f:=fun _ : ℕ => (1:ℝ)) (fun _ _ => zero_le_one) (fun i hi => bound i (mem_of_mem_erase hi)))
    change F 1 ≤ ∏ i ∈ range n, F i
    rw [← Finset.prod_erase_mul _ _ he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  rw [bad, norm_neg, norm_one] at hex
  exact (not_lt_of_ge hex) hstrict

private theorem root_one_product (n : ℕ) :
    (∏ i ∈ range n, ∑ j ∈ range (i+1), (1:ℂ)^j) ≠ -1 := by
  have h (i : ℕ) : (∑ j ∈ range (i+1), (1:ℂ)^j) = ((i+1:ℕ):ℂ) := by simp
  intro bad
  simp_rw [h, ← Complex.ofReal_natCast, ← Complex.ofReal_prod] at bad
  have hab := congrArg Complex.re bad
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hab
  have hp : (0:ℝ) ≤ ∏ i ∈ range n, ((i+1:ℕ):ℝ) := Finset.prod_nonneg (fun _ _ => by positivity)
  linarith

private theorem cyclotomic_exclusion : ∀ n : ℕ, 0 < n → ∀ z : ℂ, z ≠ 0 →
    z ^ (∑ i ∈ range n, i) = 1 → (∏ i ∈ range n, ∑ j ∈ range (i+1), z^j) ≠ -1 := by
  intro n hn z hz0 hz
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · norm_num
  rcases n with _ | n
  · have he : (∑ i ∈ range 2, i) = 1 := by decide
    rw [he,pow_one] at hz
    simpa [hz] using root_one_product 2
  let N := n+3
  change z ^ (∑ i ∈ range N, i) = 1 at hz
  change (∏ i ∈ range N, ∑ j ∈ range (i+1), z^j) ≠ -1
  have hsum : 0 < ∑ i ∈ range N, i := by
    have h1 := single_le_sum (f:=fun i : ℕ => i) (fun i _ => Nat.zero_le i) (mem_range.mpr (by dsimp [N]; omega : 1 < N))
    omega
  let m := orderOf z
  have hm : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hsum,hz⟩)
  have hp : IsPrimitiveRoot z m := IsPrimitiveRoot.orderOf z
  by_cases h1 : m = 1
  · obtain rfl : z = 1 := by simpa [h1] using hp.pow_eq_one
    exact root_one_product N
  by_cases hs : m ≤ N
  · have hmem : m-1 ∈ range N := by exact mem_range.mpr (by omega)
    have hfactor : ∑ j ∈ range ((m-1)+1), z^j = 0 := by
      rw [show (m-1)+1=m by omega]
      have H := geom_sum_mul z m
      rw [hp.pow_eq_one, sub_self] at H
      have hne : z ≠ 1 := by
        intro ho
        have he : m=1 := by simp [m,ho]
        exact h1 he
      exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hne)
    rw [Finset.prod_eq_zero hmem hfactor]
    norm_num
  · have hp' : IsPrimitiveRoot (principal m) m := Complex.isPrimitiveRoot_exp m hm.ne'
    intro h
    exact principal_product (by dsimp [N]; omega) (by omega : N < m) (transfer_root hm hp hp' h)


theorem OMA.solution : OMA.R_mo_324865_R1.H2 := by
  exact cyclotomic_exclusion
