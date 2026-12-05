import OMAStatements.S_mo_112458

open Polynomial

namespace OMA.S_mo_112458.Aux


lemma norm_int_one (k : ℤ) (hk : ¬ (3:ℤ) ∣ k) : ‖(k : ℚ_[3])‖ = 1 := by
  have h1 := Padic.norm_int_le_one (p := 3) k
  have h2 : ¬ ‖(k : ℚ_[3])‖ < 1 := by
    rw [Padic.norm_intCast_lt_one_iff]; exact_mod_cast hk
  linarith [not_lt.mp h2]

lemma norm_three : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
  have := Padic.norm_p (p := 3)
  exact_mod_cast this

lemma norm_two : ‖(2 : ℚ_[3])‖ = 1 := by
  have := norm_int_one 2 (by decide)
  exact_mod_cast this

lemma coe3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by
  rw [show (3:ℤ_[3]) = ((3:ℕ):ℤ_[3]) by norm_num, PadicInt.coe_natCast]
  norm_num

lemma coe2 : ((2 : ℤ_[3]) : ℚ_[3]) = 2 := by
  rw [show (2:ℤ_[3]) = ((2:ℕ):ℤ_[3]) by norm_num, PadicInt.coe_natCast]
  norm_num

lemma norm3z (n : ℤ) : ‖(3:ℚ_[3]) ^ n‖ = (3:ℝ) ^ (-n) := by
  have := Padic.norm_p_zpow (p := 3) n
  exact_mod_cast this

lemma norm_val (x : ℚ_[3]) (hx : x ≠ 0) : ‖x‖ = (3:ℝ) ^ (-x.valuation) := by
  have := Padic.norm_eq_zpow_neg_valuation hx
  exact_mod_cast this

lemma sq_of_near_one (w : ℚ_[3]) (hw : ‖w - 1‖ < 1) : ∃ z : ℚ_[3], z ^ 2 = w := by
  have hw1 : ‖w‖ ≤ 1 := by
    have := Padic.nonarchimedean (w - 1) 1
    simp only [sub_add_cancel, norm_one] at this
    exact this.trans (max_le hw.le le_rfl)
  set W : ℤ_[3] := ⟨w, hw1⟩ with hWdef
  have hW : (W : ℚ_[3]) = w := rfl
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := (X ^ 2 - C W : ℤ_[3][X])) (a := (1 : ℤ_[3])) (by
    simp only [map_sub, map_pow, aeval_X, aeval_C, derivative_X_pow,
      derivative_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [PadicInt.norm_def, PadicInt.norm_def]
    push_cast [coe3, coe2]
    rw [hW, norm_sub_rev]
    norm_num
    refine hw.trans_le (le_of_eq ?_)
    norm_num [norm_two, coe2, PadicInt.norm_def])
  refine ⟨z, ?_⟩
  have := congrArg (fun t : ℤ_[3] => (t : ℚ_[3])) hz
  simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply] at this
  push_cast [coe3, coe2] at this
  rw [hW] at this
  linear_combination this

lemma g_onto_int (y : ℚ_[3]) (hy : ‖y‖ ≤ 1) : ∃ x : ℚ_[3], 3 * x ^ 3 + x = y := by
  set Y : ℤ_[3] := ⟨y, hy⟩ with hYdef
  have hY : (Y : ℚ_[3]) = y := rfl
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := (C 3 * X ^ 3 + X - C Y : ℤ_[3][X])) (a := Y) (by
    have hd : ‖(Polynomial.derivative (C 3 * X ^ 3 + X - C Y : ℤ_[3][X])).aeval Y‖ = 1 := by
      simp only [derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
        derivative_X, derivative_C, zero_mul, zero_add, sub_zero, map_add, map_mul, map_pow,
        aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, map_one, map_natCast]
      rw [PadicInt.norm_def]
      push_cast [coe3, coe2]
      rw [hY]
      have h9 : ‖(3:ℚ_[3]) * ((3:ℚ_[3]) * y ^ 2)‖ < ‖(1:ℚ_[3])‖ := by
        rw [norm_mul, norm_mul, norm_pow, norm_three, norm_one]
        have : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
        nlinarith [norm_nonneg y]
      rw [Padic.add_eq_max_of_ne h9.ne, max_eq_right h9.le, norm_one]
    rw [hd]
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, add_sub_cancel_right, one_pow]
    rw [PadicInt.norm_def]
    push_cast [coe3, coe2]
    rw [hY, norm_mul, norm_pow, norm_three]
    have : ‖y‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
    nlinarith [norm_nonneg y])
  refine ⟨z, ?_⟩
  have := congrArg (fun t : ℤ_[3] => (t : ℚ_[3])) hz
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply] at this
  push_cast [coe3, coe2] at this
  rw [hY] at this
  linear_combination this

lemma decomp (y : ℚ_[3]) (hy : y ≠ 0) :
    ∃ t u : ℚ_[3], ‖u‖ = 1 ∧ (y = t ^ 2 * u ∨ y = 3 * t ^ 2 * u) := by
  have h3 : (3:ℚ_[3]) ≠ 0 := three_ne_zero
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' y.valuation
  · refine ⟨(3:ℚ_[3]) ^ m, y * (3:ℚ_[3]) ^ (-(2 * m)), ?_, Or.inl ?_⟩
    · rw [norm_mul, norm_val y hy, norm3z, hm, ← zpow_add₀ (by norm_num)]
      simp
    · rw [← zpow_natCast, ← zpow_mul, zpow_neg]
      field_simp
      ring_nf
  · refine ⟨(3:ℚ_[3]) ^ m, y * (3:ℚ_[3]) ^ (-(2 * m + 1)), ?_, Or.inr ?_⟩
    · rw [norm_mul, norm_val y hy, norm3z, hm, ← zpow_add₀ (by norm_num)]
      simp
    · rw [← zpow_natCast, ← zpow_mul, zpow_neg, zpow_add₀ h3, zpow_one]
      field_simp
      ring_nf

lemma residue (u : ℚ_[3]) (hu : ‖u‖ = 1) : ‖u - 1‖ < 1 ∨ ‖u - 2‖ < 1 := by
  set U : ℤ_[3] := ⟨u, hu.le⟩ with hUdef
  have hU : (U : ℚ_[3]) = u := rfl
  obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range U
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def] at hmem
  push_cast [coe3, coe2] at hmem
  rw [hU] at hmem
  interval_cases n
  · simp only [Nat.cast_zero, sub_zero] at hmem; linarith
  · left; simpa using hmem
  · right; simpa using hmem

lemma not_sq_three_mul (k : ℤ) (hk : ¬ (3:ℤ) ∣ k) (z : ℚ_[3]) : z ^ 2 ≠ 3 * (k : ℚ_[3]) := by
  intro h
  have h1 : ‖z‖ ^ 2 = (3:ℝ) ^ (-1:ℤ) := by
    rw [← norm_pow, h, norm_mul, norm_three, norm_int_one k hk]; simp
  have hz : z ≠ 0 := by rintro rfl; norm_num at h1
  rw [norm_val z hz, ← zpow_natCast, ← zpow_mul] at h1
  have := zpow_right_injective₀ (a := (3:ℝ)) (by norm_num) (by norm_num) h1
  omega

lemma not_sq_two_mod (k : ℤ) (hk : (3:ℤ) ∣ k - 2) (z : ℚ_[3]) : z ^ 2 ≠ (k : ℚ_[3]) := by
  intro h
  have hz1 : ‖z‖ ≤ 1 := by
    have : ‖z‖ ^ 2 ≤ 1 := by rw [← norm_pow, h]; exact Padic.norm_int_le_one k
    nlinarith [norm_nonneg z]
  set Z : ℤ_[3] := ⟨z, hz1⟩ with hZdef
  have hZ : Z ^ 2 = (k : ℤ_[3]) := by
    apply Subtype.ext
    rw [PadicInt.coe_pow, PadicInt.coe_intCast]
    exact h
  have h2 := congrArg PadicInt.toZMod hZ
  rw [map_pow, map_intCast] at h2
  have hk2 : ((k:ℤ) : ZMod 3) = 2 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 2) 3).2 (by exact_mod_cast hk)
    push_cast [coe3, coe2] at this
    linear_combination this
  rw [hk2] at h2
  generalize PadicInt.toZMod Z = a at h2
  revert h2; revert a; decide

lemma g_miss (c : ℚ_[3]) (j : ℤ) (hc : ‖c‖ = (3:ℝ) ^ j) (hj : 0 < j) (hj3 : j % 3 ≠ 2)
    (x : ℚ_[3]) : 3 * x ^ 3 + x ≠ c := by
  intro h
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have hle : ‖3 * x ^ 3 + x‖ ≤ 1 := by
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ hx)
      rw [norm_mul, norm_pow, norm_three]
      have : ‖x‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
      nlinarith [norm_nonneg x]
    rw [h, hc] at hle
    have : (1:ℝ) < 3 ^ j := one_lt_zpow₀ (by norm_num) hj
    linarith
  · have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    have hxn := norm_val x hx0
    set n := -x.valuation with hndef
    have hn : 0 < n := by
      rw [hxn] at hx; exact (one_lt_zpow_iff_right₀ (by norm_num)).1 hx
    have h3 : ‖3 * x ^ 3‖ = (3:ℝ) ^ (3 * n - 1) := by
      rw [norm_mul, norm_pow, norm_three, hxn, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one,
        ← zpow_add₀ (by norm_num)]
      ring_nf
    have hlt : ‖x‖ < ‖3 * x ^ 3‖ := by
      rw [h3, hxn]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have := Padic.add_eq_max_of_ne hlt.ne'
    rw [max_eq_left hlt.le, h, hc, h3] at this
    have := zpow_right_injective₀ (a := (3:ℝ)) (by norm_num) (by norm_num) this
    omega


lemma norm_w1 : ‖(2:ℚ_[3]) / 81‖ = (3:ℝ) ^ (4:ℤ) := by
  rw [norm_div, norm_two, show (81:ℚ_[3]) = 3 ^ (4:ℤ) by norm_num, norm3z]; norm_num

lemma norm_w2 : ‖(1:ℚ_[3]) / 27‖ = (3:ℝ) ^ (3:ℤ) := by
  rw [norm_div, norm_one, show (27:ℚ_[3]) = 3 ^ (3:ℤ) by norm_num, norm3z]; norm_num

lemma norm_w3 : ‖(2:ℚ_[3]) / 27‖ = (3:ℝ) ^ (3:ℤ) := by
  rw [norm_div, norm_two, show (27:ℚ_[3]) = 3 ^ (3:ℤ) by norm_num, norm3z]; norm_num

lemma norm_w4 : ‖(1:ℚ_[3]) / 81‖ = (3:ℝ) ^ (4:ℤ) := by
  rw [norm_div, norm_one, show (81:ℚ_[3]) = 3 ^ (4:ℤ) by norm_num, norm3z]; norm_num

open Classical in
/-- The counterexample for `p = 3`: `2x², 3x², 6x², x² + 3, 3x³ + x`. -/
noncomputable def Cset : Finset ℚ_[3][X] :=
  {C 2 * X ^ 2, C 3 * X ^ 2, C 6 * X ^ 2, X ^ 2 + C 3, C 3 * X ^ 3 + X}

lemma g_mem : (C 3 * X ^ 3 + X : ℚ_[3][X]) ∈ Cset := by simp [Cset]

lemma cover : IsCover ℚ_[3] Cset := by
  intro y
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · obtain ⟨x, hx⟩ := g_onto_int y hy
    exact ⟨_, g_mem, x, by simpa using hx⟩
  · have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
    obtain ⟨t, u, hu, hyu | hyu⟩ := decomp y hy0
    · rcases residue u hu with h1 | h2
      · obtain ⟨s, hs⟩ := sq_of_near_one u h1
        have hw : ‖(1 - 3 / y) - 1‖ < 1 := by
          rw [sub_sub_cancel_left, norm_neg, norm_div, norm_three]
          have : (0:ℝ) < ‖y‖ := by linarith
          rw [div_lt_one this]
          linarith [show (3:ℝ)⁻¹ < 1 by norm_num]
        obtain ⟨r, hr⟩ := sq_of_near_one _ hw
        refine ⟨X ^ 2 + C 3, by simp [Cset], t * s * r, ?_⟩
        simp only [eval_add, eval_pow, eval_X, eval_C]
        rw [mul_pow, mul_pow, hs, hr, ← hyu]
        field_simp
        ring
      · have hw : ‖u / 2 - 1‖ < 1 := by
          rw [show u / 2 - 1 = (u - 2) / 2 by ring, norm_div, norm_two, div_one]
          exact h2
        obtain ⟨s, hs⟩ := sq_of_near_one _ hw
        refine ⟨C 2 * X ^ 2, by simp [Cset], t * s, ?_⟩
        simp only [eval_mul, eval_pow, eval_X, eval_C]
        rw [mul_pow, hs, hyu]
        ring
    · rcases residue u hu with h1 | h2
      · obtain ⟨s, hs⟩ := sq_of_near_one u h1
        refine ⟨C 3 * X ^ 2, by simp [Cset], t * s, ?_⟩
        simp only [eval_mul, eval_pow, eval_X, eval_C]
        rw [mul_pow, hs, hyu]
        ring
      · have hw : ‖u / 2 - 1‖ < 1 := by
          rw [show u / 2 - 1 = (u - 2) / 2 by ring, norm_div, norm_two, div_one]
          exact h2
        obtain ⟨s, hs⟩ := sq_of_near_one _ hw
        refine ⟨C 6 * X ^ 2, by simp [Cset], t * s, ?_⟩
        simp only [eval_mul, eval_pow, eval_X, eval_C]
        rw [mul_pow, hs, hyu]
        ring

lemma witness (f : ℚ_[3][X]) (hf : f ∈ Cset) :
    ∃ y : ℚ_[3], ∀ f' ∈ Cset, f' ≠ f → ∀ x, f'.eval x ≠ y := by
  simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · refine ⟨2 / 81, fun f' hf' hne x => ?_⟩
    simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul 2 (by norm_num) (27 * x) (by push_cast; linear_combination 243 * h)
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul 1 (by norm_num) (27 * x)
        (by push_cast; linear_combination (243 / 2) * h)
    · simp only [eval_add, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_two_mod (-241) (by norm_num) (9 * x) (by push_cast; linear_combination 81 * h)
    · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      exact g_miss _ 4 norm_w1 (by norm_num) (by norm_num) x
  · refine ⟨1 / 27, fun f' hf' hne x => ?_⟩
    simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul 2 (by norm_num) (18 * x) (by push_cast; linear_combination 162 * h)
    · exact absurd rfl hne
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_two_mod 2 (by norm_num) (18 * x) (by push_cast; linear_combination 54 * h)
    · simp only [eval_add, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul (-80) (by norm_num) (9 * x)
        (by push_cast; linear_combination 81 * h)
    · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      exact g_miss _ 3 norm_w2 (by norm_num) (by norm_num) x
  · refine ⟨2 / 27, fun f' hf' hne x => ?_⟩
    simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul 1 (by norm_num) (9 * x)
        (by push_cast; linear_combination (81 / 2) * h)
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_two_mod 2 (by norm_num) (9 * x) (by push_cast; linear_combination 27 * h)
    · exact absurd rfl hne
    · simp only [eval_add, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul (-79) (by norm_num) (9 * x)
        (by push_cast; linear_combination 81 * h)
    · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      exact g_miss _ 3 norm_w3 (by norm_num) (by norm_num) x
  · refine ⟨1 / 81, fun f' hf' hne x => ?_⟩
    simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_two_mod 2 (by norm_num) (18 * x) (by push_cast; linear_combination 162 * h)
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul 1 (by norm_num) (27 * x) (by push_cast; linear_combination 243 * h)
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul 2 (by norm_num) (54 * x) (by push_cast; linear_combination 486 * h)
    · exact absurd rfl hne
    · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      exact g_miss _ 4 norm_w4 (by norm_num) (by norm_num) x
  · refine ⟨9, fun f' hf' hne x => ?_⟩
    simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_two_mod 2 (by norm_num) (2 / 3 * x)
        (by push_cast; linear_combination (2 / 9) * h)
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul 1 (by norm_num) x (by push_cast; linear_combination (1 / 3) * h)
    · simp only [eval_mul, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul 2 (by norm_num) (2 * x)
        (by push_cast; linear_combination (2 / 3) * h)
    · simp only [eval_add, eval_pow, eval_X, eval_C]; intro h
      exact not_sq_three_mul 2 (by norm_num) x (by push_cast; linear_combination h)
    · exact absurd rfl hne

lemma minimal : IsMinimalCover ℚ_[3] Cset := by
  refine ⟨cover, fun D hD hcov => ?_⟩
  obtain ⟨f, hfC, hfD⟩ := Finset.exists_of_ssubset hD
  obtain ⟨y, hy⟩ := witness f hfC
  obtain ⟨f', hf'D, x, hx⟩ := hcov y
  exact hy f' (hD.1 hf'D) (fun h => hfD (h ▸ hf'D)) x hx

lemma not_change (s : ℚ_[3]) (hs : s ≠ 0) (n : ℕ) (α β γ δ : ℚ_[3]) (hα : α ≠ 0)
    (hγ : γ ≠ 0)
    (h : (C 3 * X ^ 3 + X : ℚ_[3][X]) = C γ * (C s * X ^ n).comp (C α * X + C β) + C δ) :
    False := by
  simp only [mul_comp, C_comp, X_pow_comp] at h
  have hdeg : (C 3 * X ^ 3 + X : ℚ_[3][X]).natDegree = 3 := by compute_degree!
  have hdeg2 : (C γ * (C s * (C α * X + C β) ^ n) + C δ).natDegree = n := by
    rw [natDegree_add_C, natDegree_C_mul hγ, natDegree_C_mul hs, natDegree_pow,
      natDegree_linear hα, mul_one]
  have hn : n = 3 := by rw [← hdeg2, ← h, hdeg]
  subst hn
  have e : C γ * (C s * (C α * X + C β) ^ 3) + C δ = C (γ * s * α ^ 3) * X ^ 3
      + C (γ * s * (3 * α ^ 2 * β)) * X ^ 2 + C (γ * s * (3 * α * β ^ 2)) * X
      + C (γ * s * β ^ 3 + δ) := by
    simp only [map_mul, map_pow, map_add, map_ofNat]
    ring
  rw [e] at h
  have h2 := congrArg (fun q => coeff q 2) h
  have h1 := congrArg (fun q => coeff q 1) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1 h2
  norm_num at h1 h2
  rcases h2 with (h2 | h2) | h2 | h2
  · exact hγ h2
  · exact hs h2
  · exact hα h2
  · subst h2
    norm_num at h1

end OMA.S_mo_112458.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112458.main) := by
  intro hmain
  obtain ⟨n, -, S, hS, hf, -⟩ := hmain 3 OMA.S_mo_112458.Aux.Cset OMA.S_mo_112458.Aux.minimal
  obtain ⟨s, hsS, α, β, γ, δ, hα, hγ, heq⟩ := hf _ OMA.S_mo_112458.Aux.g_mem
  exact OMA.S_mo_112458.Aux.not_change s (hS.1 s hsS) n α β γ δ hα hγ heq
