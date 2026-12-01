import OMAStatements.S_mo_103668
import Mathlib

namespace OMA.MO103668
open OMA.S_mo_103668

/-- The function equal to `u` at `0` and `v` elsewhere. -/
noncomputable def pw (n : ℕ) (u v : ℝ) : (Fin n → ZMod 2) → ℝ := fun x => if x = 0 then u else v

lemma card_eq (n : ℕ) : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by
  simp [Fintype.card_pi, ZMod.card]

lemma sum_pw (n : ℕ) (u v : ℝ) : ∑ x, pw n u v x = u + (2 ^ n - 1) * v := by
  have h : ∀ x : Fin n → ZMod 2, pw n u v x = v + (if x = 0 then (u - v) else 0) := by
    intro x; unfold pw; split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.card_univ, nsmul_eq_mul, card_eq]
  ring

lemma sum_pw_fun (n : ℕ) (u v : ℝ) (F : ℝ → ℝ) :
    ∑ x, F (pw n u v x) = F u + (2 ^ n - 1) * F v := by
  have : ∀ x, F (pw n u v x) = pw n (F u) (F v) x := by
    intro x; unfold pw; split_ifs <;> rfl
  simp only [this, sum_pw]

lemma entropy_pw (n : ℕ) (u v : ℝ) : entropy (pw n u v) =
    -(u ^ 2 * Real.log (u ^ 2) + (2 ^ n - 1) * (v ^ 2 * Real.log (v ^ 2))) := by
  unfold entropy
  rw [sum_pw_fun n u v (fun t => t ^ 2 * Real.log (t ^ 2))]

lemma conv_pw (n : ℕ) (u v : ℝ) : conv (pw n u v) =
    pw n (u ^ 2 + (2 ^ n - 1) * v ^ 2) (2 * u * v + (2 ^ n - 2) * v ^ 2) := by
  funext x
  unfold conv
  by_cases hx : x = 0
  · subst hx
    simp only [zero_add]
    have h : ∑ y, pw n u v y * pw n u v y = u * u + (2 ^ n - 1) * (v * v) :=
      sum_pw_fun n u v (fun t => t * t)
    rw [h]; simp [pw]; ring
  · have h : ∀ y : Fin n → ZMod 2, pw n u v y * pw n u v (x + y) =
        v ^ 2 + (if y = 0 then (u * v - v ^ 2) else 0) +
          (if y = -x then (u * v - v ^ 2) else 0) := by
      intro y
      unfold pw
      by_cases hy : y = 0
      · subst hy
        have h0 : (0 : Fin n → ZMod 2) ≠ -x := by
          intro h; apply hx; exact neg_eq_zero.mp h.symm
        simp [hx, h0]
      · by_cases hy2 : y = -x
        · subst hy2; simp [hy]; ring
        · have h3 : x + y ≠ 0 := by
            intro h; apply hy2; exact eq_neg_of_add_eq_zero_right h
          simp [hy, hy2, h3]; ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.card_univ, nsmul_eq_mul, card_eq]
    simp [pw, hx]; ring

lemma H2_lower (N B : ℝ) (hN : 3 ≤ N) (hB : 1 ≤ (N - 1) * B ^ 2) :
    Real.log 2 / 2 ≤ -((1 / (1 + (N - 1) * B ^ 2)) * Real.log (1 / (1 + (N - 1) * B ^ 2)) +
      (N - 1) * ((B ^ 2 / (1 + (N - 1) * B ^ 2)) *
        Real.log (B ^ 2 / (1 + (N - 1) * B ^ 2)))) := by
  set W := 1 + (N - 1) * B ^ 2 with hW
  have hW1 : 1 ≤ W := by linarith
  have hWpos : 0 < W := by linarith
  have h1 : (1 / W) * Real.log (1 / W) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply Real.log_nonpos (by positivity)
    rw [div_le_one hWpos]; exact hW1
  have hB2 : 0 < B ^ 2 := by
    by_contra h
    have h0 : B ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg B)
    rw [h0] at hB; norm_num at hB
  have hq : B ^ 2 / W ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hWpos (by norm_num)]; nlinarith
  have hqpos : 0 < B ^ 2 / W := by positivity
  have hlog : Real.log (B ^ 2 / W) ≤ -Real.log 2 := by
    have := Real.log_le_log hqpos hq
    rwa [one_div, Real.log_inv] at this
  have hmass : 1 / 2 ≤ (N - 1) * (B ^ 2 / W) := by
    rw [← mul_div_assoc, le_div_iff₀ hWpos]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : (N - 1) * (B ^ 2 / W * Real.log (B ^ 2 / W)) ≤ -(Real.log 2 / 2) := by
    have h3 : 0 ≤ ((N - 1) * (B ^ 2 / W) - 1 / 2) * (-Real.log (B ^ 2 / W)) :=
      mul_nonneg (sub_nonneg.mpr hmass) (by linarith)
    nlinarith
  linarith

lemma H1_bounds (c S N : ℝ) (hc : 2 ≤ c) (hN : N = c ^ 6) (hS : S = c ^ 8 + N - 1) :
    0 ≤ -((c ^ 8 / S) * Real.log (c ^ 8 / S) + (N - 1) * ((1 / S) * Real.log (1 / S))) ∧
    -((c ^ 8 / S) * Real.log (c ^ 8 / S) + (N - 1) * ((1 / S) * Real.log (1 / S))) ≤ 11 / c := by
  have hc0 : 0 < c := by linarith
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ (by linarith)
  have hc8 : 0 < c ^ 8 := by positivity
  have hN1 : 0 ≤ N - 1 := by linarith
  have hS8 : c ^ 8 ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hS1 : 1 ≤ S := by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ c by linarith) (n := 8)]
  have hp : 0 < c ^ 8 / S := by positivity
  have hp1 : c ^ 8 / S ≤ 1 := by rw [div_le_one hSpos]; exact hS8
  have hlogp : Real.log (c ^ 8 / S) ≤ 0 := Real.log_nonpos hp.le hp1
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hinv : Real.log (1 / S) = -Real.log S := by rw [one_div, Real.log_inv]
  -- first term
  have ht1 : -(c ^ 8 / S * Real.log (c ^ 8 / S)) ≤ 1 - c ^ 8 / S := by
    have := Real.one_sub_inv_le_log_of_pos hp
    have h2 : c ^ 8 / S * (1 - (c ^ 8 / S)⁻¹) ≤ c ^ 8 / S * Real.log (c ^ 8 / S) :=
      mul_le_mul_of_nonneg_left this hp.le
    have h3 : c ^ 8 / S * (1 - (c ^ 8 / S)⁻¹) = c ^ 8 / S - 1 := by
      field_simp
    linarith
  have hfrac : (N - 1) / S ≤ 1 / c ^ 2 := by
    rw [div_le_div_iff₀ hSpos (by positivity)]
    have : c ^ 6 * c ^ 2 = c ^ 8 := by ring
    nlinarith [pow_pos hc0 2]
  have ht1' : 1 - c ^ 8 / S = (N - 1) / S := by
    field_simp; linarith
  -- second term
  have hlogS10 : Real.log S ≤ 10 * c := by
    have hS10 : S ≤ c ^ 10 := by
      have : c ^ 10 = c ^ 8 * c ^ 2 := by ring
      have h4 : (4:ℝ) ≤ c ^ 2 := by nlinarith
      have h68 : c ^ 6 ≤ c ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h1 : Real.log S ≤ Real.log (c ^ 10) := Real.log_le_log hSpos hS10
    have h2 : Real.log (c ^ 10) = 10 * Real.log c := by
      rw [Real.log_pow]; norm_num
    have h3 : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc0
    linarith
  have ht2 : (N - 1) * (1 / S * Real.log (1 / S)) = -((N - 1) / S * Real.log S) := by
    rw [hinv]; field_simp
  have hfrac0 : 0 ≤ (N - 1) / S := by positivity
  constructor
  · have : c ^ 8 / S * Real.log (c ^ 8 / S) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le hlogp
    rw [ht2]
    have : 0 ≤ (N - 1) / S * Real.log S := mul_nonneg hfrac0 hlogS
    linarith
  · rw [ht2]
    have h5 : (N - 1) / S * Real.log S ≤ 1 / c ^ 2 * (10 * c) :=
      mul_le_mul hfrac hlogS10 hlogS (by positivity)
    have h6 : 1 / c ^ 2 * (10 * c) = 10 / c := by field_simp
    have h7 : 1 / c ^ 2 ≤ 1 / c := by
      rw [div_le_div_iff₀ (by positivity) hc0]; nlinarith
    have h8 : (11 : ℝ) / c = 1 / c + 10 / c := by ring
    linarith

lemma poly_ineq (c : ℝ) (hc : 3 ≤ c) :
    (c ^ 8 + c ^ 6 - 1) ^ 2 ≤ (c ^ 6 - 1) * (2 * c ^ 4 + c ^ 6 - 2) ^ 2 := by
  have hc0 : 0 < c := by linarith
  have hc4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ (by linarith)
  have h68 : c ^ 6 ≤ c ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hA : (c ^ 8 + c ^ 6 - 1) ^ 2 ≤ (2 * c ^ 8) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (c ^ 6) ^ 2 ≤ (2 * c ^ 4 + c ^ 6 - 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hC : (c ^ 6 - 1) * (c ^ 6) ^ 2 ≤ (c ^ 6 - 1) * (2 * c ^ 4 + c ^ 6 - 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hD : (2 * c ^ 8) ^ 2 ≤ (c ^ 6 - 1) * (c ^ 6) ^ 2 := by
    have h9 : (9:ℝ) ≤ c ^ 2 := by nlinarith
    have e1 : (2 * c ^ 8) ^ 2 = c ^ 12 * (4 * c ^ 4) := by ring
    have e2 : (c ^ 6 - 1) * (c ^ 6) ^ 2 = c ^ 12 * (c ^ 6 - 1) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : c ^ 6 = c ^ 4 * c ^ 2 := by ring
    nlinarith
  linarith

end OMA.MO103668

set_option maxHeartbeats 1000000 in
open OMA.S_mo_103668 OMA.MO103668 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103668.main) := by
  rintro ⟨C, hC⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max 3 (22 * max C 0 / Real.log 2))
  have hk3 : (3:ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hkC : 22 * max C 0 / Real.log 2 < k := lt_of_le_of_lt (le_max_right _ _) hk
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 ^ k := ⟨_, rfl⟩
  have hck : (k:ℝ) < c := by
    have := Nat.lt_two_pow_self (n := k)
    have h2 : ((k:ℕ):ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
    rw [hcdef]; simpa using h2
  have hc3 : 3 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = c ^ 6 := ⟨_, rfl⟩
  have hN2 : (2:ℝ) ^ (6 * k) = N := by
    rw [hNdef, hcdef, ← pow_mul, mul_comm]
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = c ^ 8 + N - 1 := ⟨_, rfl⟩
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ (by linarith)
  have hSpos : 0 < S := by
    have : 0 < c ^ 8 := by positivity
    linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt S := ⟨_, rfl⟩
  have hs2 : s ^ 2 = S := by rw [hsdef]; exact Real.sq_sqrt hSpos.le
  have hspos : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hSpos
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = c ^ 4 / s := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 / s := ⟨_, rfl⟩
  have hu2 : u ^ 2 = c ^ 8 / S := by
    rw [hu, div_pow, hs2]; ring
  have hv2 : v ^ 2 = 1 / S := by
    rw [hv, div_pow, hs2]; ring
  have huv : u * v = c ^ 4 / S := by
    rw [hu, hv, ← hs2]; field_simp
  have hnorm : u ^ 2 + (2 ^ (6 * k) - 1) * v ^ 2 = 1 := by
    rw [hu2, hv2, hN2]; field_simp; rw [hSdef]; ring
  have hsum : ∑ x, pw (6 * k) u v x ^ 2 = 1 := by
    rw [sum_pw_fun (6 * k) u v (fun t => t ^ 2)]; exact hnorm
  have key := hC (6 * k) (pw (6 * k) u v) hsum
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 * u * v + (2 ^ (6 * k) - 2) * v ^ 2 := ⟨_, rfl⟩
  have hconv : conv (pw (6 * k) u v) = pw (6 * k) 1 B := by
    rw [conv_pw, hnorm, hBdef]
  have hBval : B = (2 * c ^ 4 + N - 2) / S := by
    rw [hBdef, mul_assoc, huv, hv2, hN2]; field_simp; ring
  have hW : ∑ x, pw (6 * k) 1 B x ^ 2 = 1 + (N - 1) * B ^ 2 := by
    rw [sum_pw_fun (6 * k) 1 B (fun t => t ^ 2), hN2]; norm_num
  have hBN : 1 ≤ (N - 1) * B ^ 2 := by
    rw [hBval, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    have := poly_ineq c hc3
    rw [hSdef, hNdef]
    linarith
  have hWpos : 0 < 1 + (N - 1) * B ^ 2 := by linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.sqrt (1 + (N - 1) * B ^ 2) := ⟨_, rfl⟩
  have ht2 : t ^ 2 = 1 + (N - 1) * B ^ 2 := by rw [htdef]; exact Real.sq_sqrt hWpos.le
  have hfun : (fun x => conv (pw (6 * k) u v) x / l2norm (conv (pw (6 * k) u v))) =
      pw (6 * k) (1 / t) (B / t) := by
    funext x
    rw [hconv]
    unfold l2norm
    rw [hW, ← htdef]
    unfold pw
    split_ifs <;> rfl
  have e1 : entropy (pw (6 * k) u v) =
      -(c ^ 8 / S * Real.log (c ^ 8 / S) + (N - 1) * (1 / S * Real.log (1 / S))) := by
    rw [entropy_pw, hu2, hv2, hN2]
  have e2 : entropy (pw (6 * k) (1 / t) (B / t)) =
      -((1 / (1 + (N - 1) * B ^ 2)) * Real.log (1 / (1 + (N - 1) * B ^ 2)) +
      (N - 1) * ((B ^ 2 / (1 + (N - 1) * B ^ 2)) *
        Real.log (B ^ 2 / (1 + (N - 1) * B ^ 2)))) := by
    rw [entropy_pw, div_pow, div_pow, ht2, one_pow, hN2]
  rw [hfun, e1, e2] at key
  have hN3 : 3 ≤ N := by
    have : c ^ 6 = c * c ^ 5 := by ring
    have h5 : 1 ≤ c ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have hlow := H2_lower N B hN3 hBN
  obtain ⟨hH0, hH1⟩ := H1_bounds c S N (by linarith) hNdef hSdef
  have hCH : C * -(c ^ 8 / S * Real.log (c ^ 8 / S) + (N - 1) * (1 / S * Real.log (1 / S)))
      ≤ max C 0 * (11 / c) := by
    calc C * -(c ^ 8 / S * Real.log (c ^ 8 / S) + (N - 1) * (1 / S * Real.log (1 / S)))
        ≤ max C 0 * -(c ^ 8 / S * Real.log (c ^ 8 / S) + (N - 1) * (1 / S * Real.log (1 / S))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hH0
      _ ≤ max C 0 * (11 / c) := mul_le_mul_of_nonneg_left hH1 (le_max_right _ _)
  have hsmall : max C 0 * (11 / c) < Real.log 2 / 2 := by
    have h1 : 22 * max C 0 < c * Real.log 2 := by
      have h2 := (div_lt_iff₀ hlog2).mp hkC
      have h3 : (k:ℝ) * Real.log 2 ≤ c * Real.log 2 :=
        mul_le_mul_of_nonneg_right hck.le hlog2.le
      linarith
    rw [← mul_div_assoc, div_lt_div_iff₀ hc0 (by norm_num)]
    linarith
  linarith
