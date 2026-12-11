import FormalConjectures.ErdosProblems.«840»

section
open Finset Filter Asymptotics
open scoped Pointwise Real ZMod

private lemma sp {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (hzN : z ^ (2 * N) = 1) :
    ‖∑ a ∈ A, z ^ a‖ ^ 2 ≤ #A ^ 2 + 4 * N - 4 * #(A + A) + 2 * #A := by
  classical
  let I := Icc 1 (2 * N); let r t := #((A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 + p.2 = t)
  have hm : ∀ p ∈ A ×ˢ A, p.1 + p.2 ∈ I := fun p hp ↦ by
    have := mem_Icc.1 (hA (mem_product.1 hp).1); have := mem_Icc.1 (hA (mem_product.1 hp).2); exact mem_Icc.2 ⟨by omega, by omega⟩
  have hpt t : |(r t : ℝ) - 2| ≤ r t + 2 - 4 * (if t ∈ A + A then 1 else 0) + 2 * (if t ∈ A.image (fun a ↦ a + a) then 1 else 0) := by
    have := (r t).cast_nonneg (α := ℝ); rw [abs_le]
    split_ifs with h1 h2 h2
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 h2
      have : (1 : ℝ) ≤ r (a + a) := by exact_mod_cast card_pos.2 ⟨(a, a), by simp [ha]⟩
      constructor <;> linarith
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 h1
      have : (2 : ℝ) ≤ r (a + b) := by exact_mod_cast one_lt_card.2 ⟨(a, b), by simp [ha, hb], (b, a), by simp [ha, hb, add_comm],
        fun h ↦ h2 (mem_image.2 ⟨a, ha, by rw [(Prod.mk.inj h).1]⟩)⟩
      constructor <;> linarith
    all_goals constructor <;> linarith
  have horth : ∑ t ∈ I, z ^ t = 0 := by dsimp [I]; rw [← Ico_add_one_right_eq_Icc, geom_sum_Ico hz1 (by omega), pow_succ, hzN]; simp
  have hpoly : (∑ a ∈ A, z ^ a) ^ 2 = ∑ t ∈ I, ((r t : ℂ) - 2) * z ^ t := by
    have he := sum_fiberwise_of_maps_to' hm fun t ↦ z ^ t; simp only [sum_const, nsmul_eq_mul] at he
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, horth, mul_zero, sub_zero]
    rw [he, sq, sum_mul_sum, ← sum_product']; simp [pow_add]
  have hs : A + A ⊆ I := by rw [add_def]; exact image_subset_iff.2 hm
  have hB : (#(I ∩ A.image fun a ↦ a + a) : ℝ) ≤ #A := by exact_mod_cast (card_le_card inter_subset_right).trans card_image_le
  have hsum : ∑ t ∈ I, (r t : ℝ) = #A ^ 2 := by rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hm]; simp [sq]
  rw [← norm_pow, hpoly]
  refine ((norm_sum_le _ _).trans_eq (sum_congr rfl fun t _ ↦ by rw [← Real.norm_eq_abs, ← Complex.norm_real]; simp [hz])).trans ((sum_le_sum fun t _ ↦ hpt t).trans ?_)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, inter_eq_right.2 hs, sum_const, Nat.card_Icc,
    add_tsub_cancel_right, nsmul_eq_mul, hsum, Nat.cast_mul, Nat.cast_ofNat, I]; linarith

section
open Complex

private lemma fb {N : ℕ} (hn : 2 ≤ N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    (2 / π * Real.cos (π / 2 / N) * #A) ^ 2 ≤ (1 + 2 / π * Real.cos (π / 2 / N)) ^ 2 * (#A ^ 2 + 4 * N - 4 * #(A + A) + 2 * #A) := by
  have : NeZero N := ⟨by omega⟩; have hN0 : N ≠ 0 := by omega
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  generalize hD : (#A ^ 2 + 4 * N - 4 * #(A + A) + 2 * #A : ℝ) = D
  have hM (z : ℂ) (h1 : ‖z‖ = 1) (h2 : z ≠ 1) (h3 : z ^ (2 * N) = 1) : ‖∑ a ∈ A, z ^ a‖ ≤ √D := Real.le_sqrt_of_sq_le (hD ▸ sp A hA z h1 h2 h3)
  set x := π / 2 / N with hx; set θ := π / N with hθ0; have hθ : θ = 2 * x := by rw [hθ0, hx]; ring
  have hNx : N * x = π / 2 := by rw [hx]; field_simp
  have hxle : x < π / 2 := div_lt_self (by positivity) (by norm_cast)
  have hx0 : 0 < x := div_pos (by positivity) hNp
  have hsx := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hcx := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxle.le⟩
  have hsin : 0 < Real.sin θ := by rw [hθ]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let χ := ZMod.stdAddChar (N := N); let s (t : ZMod N) := sin (t.val * θ)
  let c (j : ZMod N) := Real.sin θ / (Real.cos (2 * (-j).val * θ) - Real.cos θ)
  let F (j : ZMod N) := ∑ a ∈ A, χ j ^ a
  have hexp (j : ZMod N) : χ j = exp (2 * j.val * θ * I) := by rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, hθ0]; congr 1; push_cast; ring
  have hpow (j : ZMod N) (a : ℕ) : χ j ^ a = χ (j * (a : ZMod N)) := by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  have hb (j : ZMod N) : 𝓕 s j = c j := by
    have hdft : 𝓕 s j * (cos (2 * (-j).val * θ) - cos θ) = sin θ := by
      have sg {y d z z' : ℂ} (hy : N * y = π) (hz : z ^ N = 1) (h2 : 2 * d = z + z') (h3 : z * z' = 1) :
          (∑ t ∈ range N, sin (t * y) * z ^ t) * (d - cos y) = sin y := by
        let g (t : ℕ) := sin (t * y) * z ^ t
        have key (n : ℕ) : (∑ t ∈ range n, g t) * (z ^ 2 - 2 * z * cos y + 1) = z * sin y - z ^ n * sin (n * y) + z ^ (n + 1) * sin ((n - 1) * y) := by
          induction n with | zero => simp | succ n ih => rw [sum_range_succ, add_mul, ih]; dsimp [g]; push_cast; simp only [add_sub_cancel_right, add_mul, sub_mul, one_mul, sin_add, sin_sub]; ring
        have := key N; rw [sub_mul, one_mul, hy, sin_pi, sin_pi_sub] at this
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (left_ne_zero_of_mul_eq_one h3))
        linear_combination this + z * sin y * hz + (∑ t ∈ range N, g t) * (z * h2 + h3)
      rw [← sg (z := exp (2 * (-j).val * θ * I)) (by rw [hθ0]; push_cast; exact mul_div_cancel₀ _ hN) (by rw [← hexp, hpow]; simp) (two_cos _) (by rw [← exp_add]; simp)]
      congr 1; rw [← hexp, ZMod.dft_apply, ← Fin.sum_univ_eq_sum_range]
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      exact sum_congr rfl fun t _ ↦ by
        rw [smul_eq_mul, mul_comm, hpow]
        show _ = sin ((t.val : ℂ) * _) * ZMod.stdAddChar (-j * (t.val : ZMod (n + 1))); rw [ZMod.natCast_zmod_val, neg_mul, mul_comm j]
    push_cast [c]; exact eq_div_of_mul_eq (right_ne_zero_of_mul (hdft.trans_ne (by exact_mod_cast hsin.ne'))) hdft
  have hinv (k : ZMod N) : s k = (N : ℂ)⁻¹ * ∑ j, χ (j * k) * c j := by rw [← LinearEquiv.symm_apply_apply ZMod.dft s, ZMod.invDFT_apply]; simp only [smul_eq_mul, hb, χ]
  have hsum : (N : ℂ) * ∑ a ∈ A, s a = ∑ j, F j * c j := by simp only [F, sum_mul, mul_sum, hinv, hpow, mul_inv_cancel_left₀ hN]; exact sum_comm
  have hs0 : ∑ j, c j = 0 := by have := hinv 0; simp [s, hN0] at this; exact_mod_cast this
  let w := exp (↑θ * I)
  have hw : w ^ N = -1 := by rw [← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, hθ0, mul_div_cancel₀ _ hNp.ne', exp_pi_mul_I]
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_pow] at hw; norm_num at hw
  have hw2 : w ^ (2 * N) = 1 := by rw [pow_mul', hw]; norm_num
  have h1 : ‖∑ a ∈ A, s a‖ ≤ √D := by
    rw [show ∑ a ∈ A, s a = ((∑ a ∈ A, w ^ a).im : ℂ) by
      rw [im_sum, ofReal_sum]; refine sum_congr rfl fun a ha ↦ ?_
      rw [← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_im]
      rcases (mem_Icc.1 (hA ha)).2.lt_or_eq with h | rfl
      · simp [s, ZMod.val_natCast_of_lt h, -ZMod.natCast_val]
      · simp [s, hθ0, mul_div_cancel₀ _ hNp.ne']]
    exact (norm_real _).trans_le ((abs_im_le_norm _).trans (hM _ (norm_exp_ofReal_mul_I _) hw1 hw2))
  have hneg (j : ZMod N) (hj : j ≠ 0) : c j ≤ 0 := by
    have h5 : (1 : ℝ) ≤ (-j).val := by exact_mod_cast ZMod.val_pos.2 (neg_ne_zero.2 hj)
    have h6 : ((-j).val : ℝ) + 1 ≤ N := by exact_mod_cast ZMod.val_lt (-j)
    refine div_nonpos_of_nonneg_of_nonpos hsin.le (sub_nonpos.2 (sub_neg.1 ?_).le)
    rw [Real.cos_sub_cos, hθ]
    refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;>
      nlinarith [mul_le_mul_of_nonneg_right h5 hx0.le, mul_le_mul_of_nonneg_right h6 hx0.le]
  have hle : c 0 * #A ≤ N * √D + c 0 * √D := by
    have := sum_le_sum fun j (_ : j ∈ univ) ↦ show c j * √D + (if j = 0 then c 0 * #A - c 0 * √D else 0) ≤ (F j * c j).re by
      split_ifs with h
      · simp [h, F, χ, mul_comm]
      · rw [add_zero, re_mul_ofReal]; nlinarith [hneg j h, (re_le_norm (F j)).trans (hM _ (by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _)
          (fun h' ↦ h (ZMod.injective_stdAddChar (h'.trans (AddChar.map_zero_eq_one _).symm))) (by rw [hpow]; simp))]
    rw [sum_add_distrib, ← sum_mul, hs0, zero_mul, zero_add, sum_ite_eq', if_pos (mem_univ _), ← re_sum, ← hsum] at this
    have : (N * ∑ a ∈ A, s a).re ≤ N * ‖∑ a ∈ A, s a‖ := (re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_natCast])
    nlinarith [mul_le_mul_of_nonneg_left h1 hNp.le]
  set α := 2 / π * Real.cos x
  have hm : N * α ≤ c 0 := by
    rw [show c 0 = Real.cos x / Real.sin x by simp [c, hθ, Real.sin_two_mul, Real.cos_two_mul, Real.cos_sq']; rw [div_eq_div_iff (ne_of_gt (by nlinarith)) hsx.ne']; ring,
      show (N : ℝ) * α = Real.cos x / x by dsimp [α]; rw [eq_div_iff hx0.ne', hx]; field_simp]
    exact div_le_div_of_nonneg_left hcx hsx (Real.sin_le hx0.le)
  have hm0 : 0 ≤ α := mul_nonneg (by positivity) hcx
  have := pow_le_pow_left₀ (mul_nonneg hm0 (Nat.cast_nonneg _)) (show α * #A ≤ (1 + α) * √D by
    rcases le_total (#A : ℝ) √D with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h hm0, Real.sqrt_nonneg D]
    · nlinarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.2 h)]) 2
  rwa [mul_pow _ √D, Real.sq_sqrt (hD ▸ (sq_nonneg _).trans (sp A hA _ (norm_exp_ofReal_mul_I _) hw1 hw2))] at this

end

open Real in
theorem OMA.solution : type_of% @Erdos840.erdos_840.variants.pikhurko := fun c ⟨A, hAsub, hk, hs⟩ => by
  have hN : (fun N : ℕ ↦ (N : ℝ)) ~[atTop] _ := .refl
  have hx : Tendsto (fun N ↦ (#(A N) : ℝ) ^ 2 / N) atTop (nhds (c ^ 2)) :=
    ((hk.pow 2).div hN).symm.tendsto_nhds (tendsto_const_nhds.congr' <| by filter_upwards [eventually_ne_atTop 0] with N hN; simp [mul_pow, hN])
  have hy : Tendsto (fun N ↦ (#(A N) : ℝ) / N) atTop (nhds 0) :=
    (hk.div hN).symm.tendsto_nhds (((tendsto_const_nhds (x := c)).div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr fun N ↦ by simp [mul_div_assoc, sqrt_div_self']; ring)
  have hz : Tendsto (fun N ↦ (#(A N + A N) : ℝ) / N) atTop (nhds ((c ^ 2 - 0) / 2)) :=
    (hs.div hN).symm.tendsto_nhds (((hx.sub hy).div_const 2).congr fun N ↦ by simp [Nat.cast_choose_two]; ring)
  have hm := ((continuous_cos.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (π / 2))).const_mul (2 / π)
  have hineq := le_of_tendsto_of_tendsto ((hm.pow 2).mul hx) (((hm.const_add 1).pow 2).mul (((hx.add_const 4).sub (hz.const_mul 4)).add (hy.const_mul 2))) <| by
    filter_upwards [eventually_ge_atTop 2] with N hN; simp only [Function.comp_apply]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    convert div_le_div_of_nonneg_right (fb hN (A N) (hAsub N)) (Nat.cast_nonneg N) using 1 <;> field_simp
  norm_num at hineq; have hb : 0 < 1 / 4 + 1 / (π + 2) ^ 2 := by positivity
  rw [neg_div, rpow_neg hb.le, ← sqrt_eq_rpow, ← sqrt_inv, inv_eq_one_div]
  exact (le_abs_self c).trans (abs_le_sqrt ((le_div_iff₀ hb).2 (by field_simp at hineq ⊢; nlinarith only [hineq])))

end
