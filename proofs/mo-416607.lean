import OMAStatements.S_mo_416607

namespace MO416607

open Complex Filter Topology

theorem chi_abs_le (a : ZMod 4) : |ZMod.χ₄ a| ≤ 1 := by
  rcases ZMod.isQuadratic_χ₄ a with h | h | h <;> rw [h] <;> norm_num

theorem chi_neg (a : ZMod 4) : ZMod.χ₄ (-a) = -ZMod.χ₄ a := by
  revert a
  decide

theorem chi_sq_of_odd {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : (ZMod.χ₄ (q : ZMod 4)) ^ 2 = 1 := by
  have hodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left h2
  rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega)]
  split_ifs <;> norm_num

noncomputable def cf (m : ℕ) : ℤ := if m.Prime then ZMod.χ₄ (m : ZMod 4) else 0

noncomputable def ef (k : ℕ) : ℤ := ZMod.χ₄ ((Nat.nth Nat.Prime k : ℕ) : ZMod 4)

noncomputable def Tf (j : ℕ) : ℤ := ∑ k ∈ Finset.range j, ef k

theorem cf_zero : cf 0 = 0 := by
  unfold cf
  rw [if_neg Nat.not_prime_zero]

theorem cf_abs_le (m : ℕ) : |cf m| ≤ 1 := by
  unfold cf
  split_ifs
  · exact chi_abs_le _
  · norm_num

theorem sum_cf_eq (N : ℕ) : ∑ m ∈ Finset.range N, cf m = Tf (Nat.count Nat.Prime N) := by
  induction N with
  | zero => simp [Tf]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ]
    by_cases hN : N.Prime
    · rw [if_pos hN]
      unfold Tf
      rw [Finset.sum_range_succ]
      unfold cf ef
      rw [if_pos hN, Nat.nth_count hN]
    · rw [if_neg hN, add_zero]
      unfold cf
      rw [if_neg hN, add_zero]

theorem ef_step {n₀ : ℕ}
    (h : ∀ n : ℕ, n₀ < n →
      ((Nat.nth Nat.Prime (n + 1) : ℤ) ≡ -(Nat.nth Nat.Prime n : ℤ) [ZMOD 4]))
    (n : ℕ) (hn : n₀ < n) : ef (n + 1) = -ef n := by
  have h1 := h n hn
  have h2 : (((Nat.nth Nat.Prime (n + 1) : ℕ) : ℤ) : ZMod 4)
      = ((-((Nat.nth Nat.Prime n : ℕ) : ℤ) : ℤ) : ZMod 4) :=
    (ZMod.intCast_eq_intCast_iff _ _ 4).mpr h1
  have h3 : ((Nat.nth Nat.Prime (n + 1) : ℕ) : ZMod 4) = -((Nat.nth Nat.Prime n : ℕ) : ZMod 4) := by
    simpa using h2
  unfold ef
  rw [h3, chi_neg]

theorem ef_abs_le (k : ℕ) : |ef k| ≤ 1 := chi_abs_le _

theorem Tf_abs_le (j : ℕ) : |Tf j| ≤ (j : ℤ) := by
  unfold Tf
  calc |∑ k ∈ Finset.range j, ef k| ≤ ∑ k ∈ Finset.range j, |ef k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum (fun k _ => ef_abs_le k)
    _ = (j : ℤ) := by simp

theorem Tf_alt {n₀ : ℕ} (he : ∀ n, n₀ < n → ef (n + 1) = -ef n) (i : ℕ) :
    (Tf (n₀ + 1 + i) = Tf (n₀ + 1) ∧ ef (n₀ + 1 + i) = ef (n₀ + 1)) ∨
    (Tf (n₀ + 1 + i) = Tf (n₀ + 1) + ef (n₀ + 1) ∧ ef (n₀ + 1 + i) = -ef (n₀ + 1)) := by
  induction i with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ i ih =>
    have hT : Tf (n₀ + 1 + (i + 1)) = Tf (n₀ + 1 + i) + ef (n₀ + 1 + i) := by
      unfold Tf
      rw [← add_assoc, Finset.sum_range_succ]
    have hE : ef (n₀ + 1 + (i + 1)) = -ef (n₀ + 1 + i) := by
      rw [← add_assoc]
      exact he _ (by omega)
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by rw [hT, h1, h2], by rw [hE, h2]⟩
    · refine Or.inl ⟨?_, by rw [hE, h2, neg_neg]⟩
      rw [hT, h1, h2]
      ring

theorem Tf_bound {n₀ : ℕ} (he : ∀ n, n₀ < n → ef (n + 1) = -ef n) (j : ℕ) :
    |Tf j| ≤ (n₀ : ℤ) + 2 := by
  by_cases hj : j ≤ n₀ + 1
  · have h1 := Tf_abs_le j
    have h2 : (j : ℤ) ≤ (n₀ : ℤ) + 1 := by exact_mod_cast hj
    linarith
  · obtain ⟨i, rfl⟩ : ∃ i, j = n₀ + 1 + i := ⟨j - (n₀ + 1), by omega⟩
    have h0 := Tf_abs_le (n₀ + 1)
    have h1 := ef_abs_le (n₀ + 1)
    push_cast at h0
    rcases Tf_alt he i with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      linarith
    · rw [h]
      have h2 := abs_add_le (Tf (n₀ + 1)) (ef (n₀ + 1))
      linarith

theorem psum_bound {n₀ : ℕ}
    (h : ∀ n : ℕ, n₀ < n →
      ((Nat.nth Nat.Prime (n + 1) : ℤ) ≡ -(Nat.nth Nat.Prime n : ℤ) [ZMOD 4]))
    (N : ℕ) : |∑ m ∈ Finset.range N, cf m| ≤ (n₀ : ℤ) + 2 := by
  rw [sum_cf_eq]
  exact Tf_bound (ef_step h) _

noncomputable def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem chi_apply (a : ZMod 4) : chi a = ((ZMod.χ₄ a : ℤ) : ℂ) := rfl

theorem chi_ne_one : chi ≠ 1 := by
  intro h
  have h3 : chi (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) := by rw [h]
  have hu : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  rw [chi_apply, MulChar.one_apply hu] at h3
  have h4 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rw [h4] at h3
  norm_num at h3

noncomputable def Bs (n : ℕ) : ℂ := ((∑ m ∈ Finset.range (n + 1), cf m : ℤ) : ℂ)

theorem Bs_zero : Bs 0 = 0 := by
  unfold Bs
  rw [Finset.sum_range_one, cf_zero, Int.cast_zero]

theorem Bs_succ (n : ℕ) : Bs (n + 1) = Bs n + (cf (n + 1) : ℂ) := by
  unfold Bs
  rw [Finset.sum_range_succ, Int.cast_add]

theorem cpow_eq_exp {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (-s) = cexp (-s * ((Real.log (n : ℝ) : ℝ) : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.natCast_log, mul_comm]

theorem cpow_diff_bound {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * ((n : ℝ) ^ (-s.re) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hn0 (by push_cast; linarith)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => cexp (-s * (x : ℂ))) (f' := fun x : ℝ => -s * cexp (-s * (x : ℂ)))
    (s := Set.Icc (Real.log (n : ℝ)) (Real.log ((n + 1 : ℕ) : ℝ)))
    (C := ‖s‖ * (n : ℝ) ^ (-s.re)) (x := Real.log (n : ℝ)) (y := Real.log ((n + 1 : ℕ) : ℝ))
    (fun x _ => by
      have h1 : HasDerivAt (fun w : ℂ => cexp (-s * w)) (cexp (-s * (x : ℂ)) * (-s * 1)) (x : ℂ) :=
        ((hasDerivAt_id (x : ℂ)).const_mul (-s)).cexp
      have h2 := h1.comp_ofReal
      rw [mul_one, mul_comm] at h2
      exact h2.hasDerivWithinAt)
    (fun x hx => by
      have hre : (-s * (x : ℂ)).re = -s.re * x := by simp
      rw [norm_mul, norm_neg, Complex.norm_exp, hre, Real.rpow_def_of_pos hn0]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg s)
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hx.1)])
    (convex_Icc _ _) (Set.left_mem_Icc.mpr hlog) (Set.right_mem_Icc.mpr hlog)
  rw [← cpow_eq_exp hn s, ← cpow_eq_exp (by omega : 1 ≤ n + 1) s] at key
  have hgap : ‖Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)‖ ≤ 1 / n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlog), ← Real.log_div hn1.ne' hn0.ne']
    have h3 := Real.log_le_sub_one_of_pos (div_pos hn1 hn0)
    have h4 : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by
      push_cast
      field_simp
      ring
    linarith
  rw [norm_sub_rev]
  calc ‖((n + 1 : ℕ) : ℂ) ^ (-s) - (n : ℂ) ^ (-s)‖
      ≤ ‖s‖ * (n : ℝ) ^ (-s.re) * ‖Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)‖ := key
    _ ≤ ‖s‖ * (n : ℝ) ^ (-s.re) * (1 / n) :=
        mul_le_mul_of_nonneg_left hgap (mul_nonneg (norm_nonneg s) (Real.rpow_nonneg hn0.le _))
    _ = ‖s‖ * ((n : ℝ) ^ (-s.re) / n) := by ring

noncomputable def tm (s : ℂ) (n : ℕ) : ℂ := Bs n * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))

noncomputable def As (s : ℂ) : ℂ := ∑' n : ℕ, tm s n

noncomputable def Zc : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-((1 : ℝ) / 2 + 1))

theorem tm_bound {C : ℝ} (hB : ∀ n, ‖Bs n‖ ≤ C) {δ : ℝ} (hδ0 : 0 ≤ δ) {s : ℂ} (hδ : δ ≤ s.re)
    (n : ℕ) : ‖tm s n‖ ≤ C * ‖s‖ * (n : ℝ) ^ (-(δ + 1)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hB 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold tm
    rw [Bs_zero, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg hC (norm_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := cpow_diff_bound hn (s := s) (by linarith)
    have h3 : (n : ℝ) ^ (-(δ + 1)) = (n : ℝ) ^ (-δ) / n := by
      rw [show -(δ + 1) = -δ - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]
    have h2 : (n : ℝ) ^ (-s.re) / n ≤ (n : ℝ) ^ (-(δ + 1)) := by
      rw [h3]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hn0.le
    unfold tm
    rw [norm_mul]
    calc ‖Bs n‖ * ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ C * (‖s‖ * ((n : ℝ) ^ (-s.re) / n)) := mul_le_mul (hB n) h1 (norm_nonneg _) hC
      _ ≤ C * (‖s‖ * (n : ℝ) ^ (-(δ + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg s)) hC
      _ = C * ‖s‖ * (n : ℝ) ^ (-(δ + 1)) := by ring

theorem As_differentiableAt {C : ℝ} (hB : ∀ n, ‖Bs n‖ ≤ C) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ As s₀ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hB 0)
  have hδ0 : 0 < s₀.re / 2 := by linarith
  have hUo : IsOpen {s : ℂ | s₀.re / 2 < s.re ∧ ‖s‖ < ‖s₀‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hmem : s₀ ∈ {s : ℂ | s₀.re / 2 < s.re ∧ ‖s‖ < ‖s₀‖ + 1} :=
    ⟨by linarith, by linarith⟩
  have hsum : Summable (fun n : ℕ => C * (‖s₀‖ + 1) * (n : ℝ) ^ (-(s₀.re / 2 + 1))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left (C * (‖s₀‖ + 1))
  have hdiff : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, tm s n)
      {s : ℂ | s₀.re / 2 < s.re ∧ ‖s‖ < ‖s₀‖ + 1} := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n => ?_) hUo
      (fun n s hs => ?_)
    · intro s hs
      have hs0 : s ≠ 0 := by
        rintro rfl
        have h1 : s₀.re / 2 < (0 : ℂ).re := hs.1
        rw [Complex.zero_re] at h1
        linarith
      have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ (-w)) s :=
        (differentiableAt_id.neg).const_cpow (Or.inr hns)
      have hd2 : DifferentiableAt ℂ (fun w : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-w)) s :=
        (differentiableAt_id.neg).const_cpow (Or.inr hns)
      unfold tm
      exact ((differentiableAt_const (Bs n)).mul (hd1.sub hd2)).differentiableWithinAt
    · calc ‖tm s n‖ ≤ C * ‖s‖ * (n : ℝ) ^ (-(s₀.re / 2 + 1)) :=
            tm_bound hB hδ0.le hs.1.le n
        _ ≤ C * (‖s₀‖ + 1) * (n : ℝ) ^ (-(s₀.re / 2 + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le hC)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact hdiff.differentiableAt (hUo.mem_nhds hmem)

theorem As_norm_le {C : ℝ} (hB : ∀ n, ‖Bs n‖ ≤ C) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖As s‖ ≤ C * ‖s‖ * Zc := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-((1 : ℝ) / 2 + 1))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact tsum_of_norm_bounded (hsum.hasSum.mul_left (C * ‖s‖))
    (fun n => tm_bound hB (by norm_num) hs n)

theorem abel {C : ℝ} (hB : ∀ n, ‖Bs n‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    As s = ∑' n : ℕ, (cf n : ℂ) * (n : ℂ) ^ (-s) := by
  have hre : (-s).re ≠ 0 := by
    rw [Complex.neg_re]
    linarith
  have hlt : (-s).re < -1 := by
    rw [Complex.neg_re]
    linarith
  have hsumr : Summable (fun n : ℕ => C * (n : ℝ) ^ (-s).re) :=
    (Real.summable_nat_rpow.mpr hlt).mul_left C
  have hS1 : Summable (fun n : ℕ => Bs n * (n : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded hsumr (fun n => ?_)
    rw [norm_mul, Complex.norm_natCast_cpow_of_re_ne_zero n hre]
    exact mul_le_mul_of_nonneg_right (hB n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hS2 : Summable (fun n : ℕ => Bs n * ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hsumr) (fun n => ?_)
    rw [norm_mul, Complex.norm_natCast_cpow_of_re_ne_zero (n + 1) hre]
    exact mul_le_mul_of_nonneg_right (hB n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hS3 : Summable (fun n : ℕ => Bs (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
    (summable_nat_add_iff 1).mpr hS1
  have hS4 : Summable (fun n : ℕ => (cf n : ℂ) * (n : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (Real.summable_nat_rpow.mpr hlt) (fun n => ?_)
    rw [norm_mul, Complex.norm_natCast_cpow_of_re_ne_zero n hre]
    have h1 : ‖(cf n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast cf_abs_le n
    calc ‖(cf n : ℂ)‖ * (n : ℝ) ^ (-s).re ≤ 1 * (n : ℝ) ^ (-s).re :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (n : ℝ) ^ (-s).re := one_mul _
  have hA : As s = ∑' n : ℕ, Bs n * (n : ℂ) ^ (-s)
      - ∑' n : ℕ, Bs n * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    unfold As
    rw [← hS1.tsum_sub hS2]
    congr 1
    funext n
    unfold tm
    ring
  have e1 : ∑' n : ℕ, Bs n * (n : ℂ) ^ (-s)
      = ∑' n : ℕ, Bs (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [hS1.tsum_eq_zero_add, Bs_zero, zero_mul, zero_add]
  have e2 : ∑' n : ℕ, (cf n : ℂ) * (n : ℂ) ^ (-s)
      = ∑' n : ℕ, (cf (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [hS4.tsum_eq_zero_add, cf_zero, Int.cast_zero, zero_mul, zero_add]
  rw [hA, e1, e2, ← hS3.tsum_sub hS2]
  congr 1
  funext n
  rw [Bs_succ]
  ring

noncomputable def zf (s : ℂ) (q : Nat.Primes) : ℂ :=
  chi ((q : ℕ) : ZMod 4) * ((q : ℕ) : ℂ) ^ (-s)

noncomputable def hf (s : ℂ) (q : Nat.Primes) : ℂ := -Complex.log (1 - zf s q) - zf s q

noncomputable def Hs (s : ℂ) : ℂ := ∑' q : Nat.Primes, hf s q

theorem zf_norm_le (s : ℂ) (q : Nat.Primes) : ‖zf s q‖ ≤ ((q : ℕ) : ℝ) ^ (-s.re) := by
  unfold zf
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos q.prop.pos, Complex.neg_re]
  calc ‖chi ((q : ℕ) : ZMod 4)‖ * ((q : ℕ) : ℝ) ^ (-s.re) ≤ 1 * ((q : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one chi _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = ((q : ℕ) : ℝ) ^ (-s.re) := one_mul _

theorem q_rpow_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (q : Nat.Primes) :
    ((q : ℕ) : ℝ) ^ (-(2 * σ)) ≤ 1 / 2 := by
  have hq2 : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.prop.two_le
  calc ((q : ℕ) : ℝ) ^ (-(2 * σ)) ≤ ((q : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (((q : ℕ) : ℝ))⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) hq2

theorem zf_sq_le (s : ℂ) (q : Nat.Primes) :
    ‖zf s q‖ ^ 2 ≤ ((q : ℕ) : ℝ) ^ (-(2 * s.re)) := by
  have h1 := zf_norm_le s q
  have hq0 : (0 : ℝ) ≤ ((q : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (((q : ℕ) : ℝ) ^ (-s.re)) ^ 2 = ((q : ℕ) : ℝ) ^ (-(2 * s.re)) := by
    rw [← Real.rpow_natCast (((q : ℕ) : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hq0]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem zf_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (q : Nat.Primes) : ‖zf s q‖ ≤ 3 / 4 := by
  have h1 := zf_sq_le s q
  have h2 := q_rpow_le hs q
  nlinarith [norm_nonneg (zf s q)]

theorem hf_norm_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (q : Nat.Primes) :
    ‖hf s q‖ ≤ 2 * ((q : ℕ) : ℝ) ^ (-(2 * s.re)) := by
  have hz := zf_le hs q
  have hz2 := zf_sq_le s q
  have hlt : ‖-zf s q‖ < 1 := by
    rw [norm_neg]
    linarith
  have h1 := Complex.norm_log_one_add_sub_self_le hlt
  rw [norm_neg] at h1
  have h2 : hf s q = -(Complex.log (1 + -zf s q) - -zf s q) := by
    unfold hf
    rw [← sub_eq_add_neg]
    ring
  have h3 : (1 - ‖zf s q‖)⁻¹ ≤ 4 := by
    rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  rw [h2, norm_neg]
  calc ‖Complex.log (1 + -zf s q) - -zf s q‖ ≤ ‖zf s q‖ ^ 2 * (1 - ‖zf s q‖)⁻¹ / 2 := h1
    _ ≤ ‖zf s q‖ ^ 2 * 4 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (by norm_num)
    _ = 2 * ‖zf s q‖ ^ 2 := by ring
    _ ≤ 2 * ((q : ℕ) : ℝ) ^ (-(2 * s.re)) := mul_le_mul_of_nonneg_left hz2 (by norm_num)

theorem Hs_differentiableAt {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) : DifferentiableAt ℂ Hs s₀ := by
  have hδ1 : 1 / 2 < (1 / 2 + s₀.re) / 2 := by linarith
  have hδ2 : (1 / 2 + s₀.re) / 2 < s₀.re := by linarith
  have hUo : IsOpen {s : ℂ | (1 / 2 + s₀.re) / 2 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hsum : Summable (fun q : Nat.Primes =>
      2 * ((q : ℕ) : ℝ) ^ (-(2 * ((1 / 2 + s₀.re) / 2)))) :=
    (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left 2
  have hdiff : DifferentiableOn ℂ (fun s : ℂ => ∑' q : Nat.Primes, hf s q)
      {s : ℂ | (1 / 2 + s₀.re) / 2 < s.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun q => ?_) hUo
      (fun q s hs => ?_)
    · intro s hs
      have hs1 : (1 / 2 + s₀.re) / 2 < s.re := hs
      have hs' : 1 / 2 ≤ s.re := by linarith
      have hq0 : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
      have hzd : DifferentiableAt ℂ (fun w : ℂ => zf w q) s := by
        unfold zf
        exact (differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl hq0))
      have hslit : 1 - zf s q ∈ Complex.slitPlane := by
        have h1 := Complex.mem_slitPlane_of_norm_lt_one (z := -zf s q)
          (by rw [norm_neg]; linarith [zf_le hs' q])
        rwa [← sub_eq_add_neg] at h1
      have hsub : DifferentiableAt ℂ (fun w : ℂ => 1 - zf w q) s :=
        (differentiableAt_const (1 : ℂ)).sub hzd
      have hlog : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - zf w q)) s :=
        hsub.clog hslit
      unfold hf
      exact (hlog.neg.sub hzd).differentiableWithinAt
    · have hs1 : (1 / 2 + s₀.re) / 2 < s.re := hs
      have hs' : 1 / 2 ≤ s.re := by linarith
      have hq1 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.prop.one_lt.le
      calc ‖hf s q‖ ≤ 2 * ((q : ℕ) : ℝ) ^ (-(2 * s.re)) := hf_norm_le hs' q
        _ ≤ 2 * ((q : ℕ) : ℝ) ^ (-(2 * ((1 / 2 + s₀.re) / 2))) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by norm_num)
  exact hdiff.differentiableAt (hUo.mem_nhds hδ2)

theorem summable_zf {s : ℂ} (hs : 1 < s.re) : Summable (zf s) :=
  Summable.of_norm_bounded (Nat.Primes.summable_rpow.mpr (by linarith : -s.re < -1))
    (fun q => zf_norm_le s q)

theorem summable_hf {s : ℂ} (hs : 1 / 2 < s.re) : Summable (hf s) :=
  Summable.of_norm_bounded
    ((Nat.Primes.summable_rpow.mpr (by linarith : -(2 * s.re) < -1)).mul_left 2)
    (fun q => hf_norm_le hs.le q)

theorem tsum_primes_eq (s : ℂ) :
    ∑' q : Nat.Primes, zf s q = ∑' n : ℕ, (cf n : ℂ) * (n : ℂ) ^ (-s) := by
  have hrfl (f : Nat.Primes → ℂ) :
      ∑' (q : Nat.Primes), f q = ∑' (q : ↑{q : ℕ | q.Prime}), f q := rfl
  unfold zf
  rw [hrfl, tsum_subtype _ fun n : ℕ => chi (n : ZMod 4) * (n : ℂ) ^ (-s)]
  congr 1
  funext n
  by_cases hn : n.Prime
  · rw [Set.indicator_of_mem (show n ∈ {q : ℕ | q.Prime} from hn)]
    unfold cf
    rw [if_pos hn, chi_apply]
  · rw [Set.indicator_of_notMem (show n ∉ {q : ℕ | q.Prime} from hn)]
    unfold cf
    rw [if_neg hn, Int.cast_zero, zero_mul]

theorem exp_eq_of_one_lt {C : ℝ} (hB : ∀ n, ‖Bs n‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    cexp (As s + Hs s) = DirichletCharacter.LFunction chi s := by
  rw [DirichletCharacter.LFunction_eq_LSeries chi hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log chi hs]
  congr 1
  have hz := summable_zf hs
  have hh := summable_hf (by linarith : 1 / 2 < s.re)
  have h1 : ∑' p : Nat.Primes, -Complex.log (1 - chi ((p : ℕ) : ZMod 4) * ((p : ℕ) : ℂ) ^ (-s))
      = ∑' q : Nat.Primes, (zf s q + hf s q) := by
    congr 1
    funext q
    unfold hf zf
    ring
  rw [h1, hz.tsum_add hh, abel hB hs, tsum_primes_eq]
  rfl

theorem L_eq {C : ℝ} (hB : ∀ n, ‖Bs n‖ ≤ C) {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction chi s = cexp (As s + Hs s) := by
  have hU : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {w : ℂ | 1 / 2 < w.re} :=
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hd : DifferentiableOn ℂ (fun w : ℂ => cexp (As w + Hs w)) {w : ℂ | 1 / 2 < w.re} := by
    intro w hw
    have hw1 : 1 / 2 < w.re := hw
    have h1 : DifferentiableAt ℂ As w := As_differentiableAt hB (by linarith)
    have h2 : DifferentiableAt ℂ Hs w := Hs_differentiableAt hw1
    exact (h1.add h2).cexp.differentiableWithinAt
  have hf1 : AnalyticOnNhd ℂ (fun w : ℂ => cexp (As w + Hs w)) {w : ℂ | 1 / 2 < w.re} :=
    hd.analyticOnNhd hU
  have hg1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi) {w : ℂ | 1 / 2 < w.re} :=
    (DirichletCharacter.differentiable_LFunction chi_ne_one).differentiableOn.analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ {w : ℂ | 1 / 2 < w.re} := by
    show 1 / 2 < (2 : ℂ).re
    norm_num
  have hev : (fun w : ℂ => cexp (As w + Hs w)) =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunction chi := by
    have hopen : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by show 1 < (2 : ℂ).re; norm_num)
    filter_upwards [hopen] with w hw using exp_eq_of_one_lt hB hw
  exact (hf1.eqOn_of_preconnected_of_eventuallyEq hg1 hconn h2 hev hs).symm

theorem zf_real (σ : ℝ) (q : Nat.Primes) :
    zf (σ : ℂ) q
      = (((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) * ((q : ℕ) : ℝ) ^ (-σ) : ℝ) := by
  have h1 : ((((q : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) = ((q : ℕ) : ℂ) ^ (-(σ : ℂ)) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.ofReal_natCast]
  unfold zf
  rw [chi_apply, Complex.ofReal_mul, h1, Complex.ofReal_intCast]

theorem real_log_ineq {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    x ^ 2 / 8 ≤ -Real.log (1 - x) - x := by
  have hx2 : x ^ 2 < 1 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - x) (by linarith : (0 : ℝ) < 1 + x)]
  have hy : 0 < 1 - x / 2 - x ^ 2 / 16 := by linarith
  have hle : 1 - x ≤ (1 - x / 2 - x ^ 2 / 16) ^ 2 := by
    have h3 : (1 - x / 2 - x ^ 2 / 16) ^ 2 - (1 - x)
        = x ^ 2 * (1 / 8 + x / 16) + (x ^ 2) ^ 2 / 256 := by ring
    have h4 : 0 ≤ x ^ 2 * (1 / 8 + x / 16) := mul_nonneg (sq_nonneg x) (by linarith)
    have h5 : 0 ≤ (x ^ 2) ^ 2 / 256 := by positivity
    linarith
  have h3 := Real.log_le_log (by linarith : (0 : ℝ) < 1 - x) hle
  rw [Real.log_pow] at h3
  have h4 := Real.log_le_sub_one_of_pos hy
  push_cast at h3
  linarith

theorem re_hf_ge {σ : ℝ} (hσ : 1 / 2 ≤ σ) (q : Nat.Primes) :
    ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ (-(2 * σ)) / 8
      ≤ (hf (σ : ℂ) q).re := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) * ((q : ℕ) : ℝ) ^ (-σ) :=
    ⟨_, rfl⟩
  have hzx : zf (σ : ℂ) q = (x : ℂ) := by
    rw [hx]
    exact zf_real σ q
  have hnorm : |x| ≤ 3 / 4 := by
    have h1 := zf_le (s := (σ : ℂ)) (by rw [Complex.ofReal_re]; exact hσ) q
    rwa [hzx, Complex.norm_real, Real.norm_eq_abs] at h1
  have hx1 : -1 < x := by linarith [(abs_le.mp hnorm).1]
  have hx2 : x < 1 := by linarith [(abs_le.mp hnorm).2]
  have hnm : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hre : (hf (σ : ℂ) q).re = -Real.log (1 - x) - x := by
    unfold hf
    rw [hzx, Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.ofReal_re, hnm]
  have hsq : x ^ 2
      = ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ (-(2 * σ)) := by
    have h2 : (((q : ℕ) : ℝ) ^ (-σ)) ^ 2 = ((q : ℕ) : ℝ) ^ (-(2 * σ)) := by
      rw [← Real.rpow_natCast (((q : ℕ) : ℝ) ^ (-σ)) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      ring
    rw [hx, mul_pow, h2]
  rw [hre, ← hsq]
  exact real_log_ineq hx1 hx2

theorem chi_two : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  norm_num

theorem summable_contra {K : ℝ}
    (hK : ∀ F : Finset Nat.Primes,
      ∑ q ∈ F, ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * (((q : ℕ) : ℝ))⁻¹ ≤ K) : False := by
  classical
  have hs1 : Summable (fun q : Nat.Primes =>
      ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * (((q : ℕ) : ℝ))⁻¹) :=
    summable_of_sum_le (fun q => by positivity) hK
  have hs2 : Summable (fun q : Nat.Primes =>
      if q = (⟨2, Nat.prime_two⟩ : Nat.Primes) then (1 / 2 : ℝ) else 0) :=
    (hasSum_ite_eq _ _).summable
  apply Nat.Primes.not_summable_one_div
  refine (hs1.add hs2).congr (fun q => ?_)
  by_cases hq : q = (⟨2, Nat.prime_two⟩ : Nat.Primes)
  · have hq2 : (q : ℕ) = 2 := by rw [hq]
    rw [if_pos hq, hq2, chi_two]
    norm_num
  · have hq2 : (q : ℕ) ≠ 2 := fun h => hq (Subtype.ext h)
    have h1 := chi_sq_of_odd q.prop hq2
    have h2 : ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h1
    rw [if_neg hq, add_zero, h2, one_mul, one_div]

theorem no_bound (C : ℝ) (hB : ∀ n, ‖Bs n‖ ≤ C) : False := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hB 0)
  have hZ0 : 0 ≤ Zc := tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hLc : Continuous (DirichletCharacter.LFunction chi) :=
    (DirichletCharacter.differentiable_LFunction chi_ne_one).continuous
  have claim1 : ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 1 → ∀ F : Finset Nat.Primes,
      Real.exp (-(C * Zc) + ∑ q ∈ F,
        ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ (-(2 * σ)) / 8)
      ≤ ‖DirichletCharacter.LFunction chi (σ : ℂ)‖ := by
    intro σ hσ1 hσ2 F
    have hσre : 1 / 2 < ((σ : ℂ)).re := by
      rw [Complex.ofReal_re]
      exact hσ1
    rw [L_eq hB hσre, Complex.norm_exp, Complex.add_re]
    apply Real.exp_le_exp.mpr
    have hA : -(C * Zc) ≤ (As (σ : ℂ)).re := by
      have h1 := As_norm_le hB hσre.le
      have h2 : ‖(σ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        exact hσ2
      have h3 : C * ‖(σ : ℂ)‖ * Zc ≤ C * 1 * Zc :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) hZ0
      have h4 := abs_le.mp ((Complex.abs_re_le_norm (As (σ : ℂ))).trans h1)
      linarith [h4.1]
    have hH : ∑ q ∈ F,
        ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ (-(2 * σ)) / 8
        ≤ (Hs (σ : ℂ)).re := by
      have hsum := summable_hf hσre
      have hsumre : Summable (fun q : Nat.Primes => (hf (σ : ℂ) q).re) :=
        (Complex.hasSum_re hsum.hasSum).summable
      unfold Hs
      rw [Complex.re_tsum hsum]
      calc ∑ q ∈ F,
            ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ (-(2 * σ)) / 8
          ≤ ∑ q ∈ F, (hf (σ : ℂ) q).re := Finset.sum_le_sum (fun q _ => re_hf_ge hσ1.le q)
        _ ≤ ∑' q : Nat.Primes, (hf (σ : ℂ) q).re :=
            hsumre.sum_le_tsum F (fun q _ => le_trans (by positivity) (re_hf_ge hσ1.le q))
    linarith
  have claim2 : ∀ F : Finset Nat.Primes,
      Real.exp (-(C * Zc) + ∑ q ∈ F,
        ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * (((q : ℕ) : ℝ))⁻¹ / 8)
      ≤ ‖DirichletCharacter.LFunction chi ((1 / 2 : ℝ) : ℂ)‖ := by
    intro F
    have hfc : Continuous (fun σ : ℝ => Real.exp (-(C * Zc) + ∑ q ∈ F,
        ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ (-(2 * σ)) / 8)) := by
      refine Real.continuous_exp.comp (continuous_const.add (continuous_finsetSum F (fun q _ => ?_)))
      refine (continuous_const.mul ?_).div_const 8
      exact continuous_const.rpow (by fun_prop)
        (fun σ => Or.inl (by exact_mod_cast q.prop.ne_zero))
    have hgc : Continuous (fun σ : ℝ => ‖DirichletCharacter.LFunction chi (σ : ℂ)‖) :=
      (hLc.comp Complex.continuous_ofReal).norm
    have h1 := (hfc.tendsto (1 / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 / 2 : ℝ)))
    have h2 := (hgc.tendsto (1 / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 / 2 : ℝ)))
    have h3 : (fun σ : ℝ => Real.exp (-(C * Zc) + ∑ q ∈ F,
        ((ZMod.χ₄ ((q : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 * ((q : ℕ) : ℝ) ^ (-(2 * σ)) / 8))
        ≤ᶠ[𝓝[>] (1 / 2 : ℝ)] (fun σ : ℝ => ‖DirichletCharacter.LFunction chi (σ : ℂ)‖) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with σ hσ
      exact claim1 σ hσ.1 hσ.2 F
    have h4 := le_of_tendsto_of_tendsto h1 h2 h3
    have h5 : ∀ q : Nat.Primes,
        ((q : ℕ) : ℝ) ^ (-(2 * (1 / 2 : ℝ))) = (((q : ℕ) : ℝ))⁻¹ := by
      intro q
      rw [show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    simp only [h5] at h4
    exact h4
  have hpos : 0 < ‖DirichletCharacter.LFunction chi ((1 / 2 : ℝ) : ℂ)‖ :=
    lt_of_lt_of_le (Real.exp_pos _) (claim2 ∅)
  apply summable_contra
    (K := 8 * (Real.log ‖DirichletCharacter.LFunction chi ((1 / 2 : ℝ) : ℂ)‖ + C * Zc))
  intro F
  have h1 := (Real.le_log_iff_exp_le hpos).mpr (claim2 F)
  rw [← Finset.sum_div] at h1
  linarith

end MO416607

theorem OMA.solution : type_of% @OMA.S_mo_416607.main := by
  rintro ⟨n₀, h⟩
  refine MO416607.no_bound ((n₀ : ℝ) + 2) (fun n => ?_)
  unfold MO416607.Bs
  rw [Complex.norm_intCast]
  exact_mod_cast MO416607.psum_bound h (n + 1)
