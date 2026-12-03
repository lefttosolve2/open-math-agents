import OMAStatements.S_mo_491434
import Mathlib

namespace OMA.P_mo_491434

open OMA.S_mo_491434 UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open scoped ArithmeticFunction.sigma

private lemma qExp_add (f g : ModularForm 𝒮ℒ 24) :
    qExpansion 1 ⇑(f + g) = qExpansion 1 f + qExpansion 1 g := by
  simpa [ModularForm.coe_add] using ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL f g

private lemma qExp_sub (f g : ModularForm 𝒮ℒ 24) :
    qExpansion 1 ⇑(f - g) = qExpansion 1 f - qExpansion 1 g := by
  simpa [ModularForm.coe_sub] using ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g

private lemma qExp_smul (c : ℂ) (f : ModularForm 𝒮ℒ 24) :
    qExpansion 1 ⇑(c • f) = c • qExpansion 1 f := by
  simpa [ModularForm.coe_smul] using ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c f

private lemma bernoulli_4_val : bernoulli 4 = -1 / 30 := by decide +kernel
private lemma bernoulli_6_val : bernoulli 6 = 1 / 42 := by decide +kernel

private lemma bernoulli_24_val : bernoulli 24 = -236364091 / 2730 := by
  have hb_step : ∀ m : ℕ, 1 ≤ m →
      bernoulli (2 * m) = -(∑ k ∈ Finset.range (2 * m),
        (((2 * m + 1).choose k : ℚ) * bernoulli k)) / (2 * m + 1 : ℚ) := by
    intro m hm
    have hsum := sum_bernoulli (2 * m + 1)
    have hne1 : 2 * m + 1 ≠ 1 := by omega
    rw [if_neg hne1, Finset.sum_range_succ, Nat.choose_succ_self_right] at hsum
    have hpos : (2 * m + 1 : ℚ) ≠ 0 := by positivity
    have h1 : (2 * m + 1 : ℚ) * bernoulli (2 * m) =
        -(∑ k ∈ Finset.range (2 * m), (((2 * m + 1).choose k : ℚ) * bernoulli k)) := by
      push_cast at hsum
      linarith
    rw [eq_div_iff hpos, mul_comm]
    exact h1
  have hodd : ∀ m : ℕ, 1 ≤ m → bernoulli (2 * m + 1) = 0 := fun m hm =>
    bernoulli_eq_zero_of_odd (⟨m, rfl⟩ : Odd (2 * m + 1)) (by omega)
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 1 / 6 := by
    rw [hb_step 1 (by omega)]; norm_num [Finset.sum_range_succ, h0, h1]
  have h3 : bernoulli 3 = 0 := hodd 1 (by omega)
  have h4 : bernoulli 4 = -1 / 30 := bernoulli_4_val
  have h5 : bernoulli 5 = 0 := hodd 2 (by omega)
  have h6 : bernoulli 6 = 1 / 42 := bernoulli_6_val
  have h7 : bernoulli 7 = 0 := hodd 3 (by omega)
  have h8 : bernoulli 8 = -1 / 30 := by
    rw [hb_step 4 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7]; decide +kernel
  have h9 : bernoulli 9 = 0 := hodd 4 (by omega)
  have h10 : bernoulli 10 = 5 / 66 := by
    rw [hb_step 5 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; decide +kernel
  have h11 : bernoulli 11 = 0 := hodd 5 (by omega)
  have h12 : bernoulli 12 = -691 / 2730 := by
    rw [hb_step 6 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    decide +kernel
  have h13 : bernoulli 13 = 0 := hodd 6 (by omega)
  have h14 : bernoulli 14 = 7 / 6 := by
    rw [hb_step 7 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
    decide +kernel
  have h15 : bernoulli 15 = 0 := hodd 7 (by omega)
  have h16 : bernoulli 16 = -3617 / 510 := by
    rw [hb_step 8 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15]
    decide +kernel
  have h17 : bernoulli 17 = 0 := hodd 8 (by omega)
  have h18 : bernoulli 18 = 43867 / 798 := by
    rw [hb_step 9 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17]
    decide +kernel
  have h19 : bernoulli 19 = 0 := hodd 9 (by omega)
  have h20 : bernoulli 20 = -174611 / 330 := by
    rw [hb_step 10 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19]
    decide +kernel
  have h21 : bernoulli 21 = 0 := hodd 10 (by omega)
  have h22 : bernoulli 22 = 854513 / 138 := by
    rw [hb_step 11 (by omega)]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21]
    decide +kernel
  have h23 : bernoulli 23 = 0 := hodd 11 (by omega)
  rw [hb_step 12 (by omega)]
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]
  decide +kernel

private noncomputable def E24 : ModularForm 𝒮ℒ 24 :=
  ModularForm.E (k := 24) (by norm_num)

private lemma E4_coeff (m : ℕ) :
    (qExpansion 1 E₄).coeff m = if m = 0 then 1 else (240 : ℂ) * (σ 3 m : ℂ) := by
  have h := E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ m
  rw [bernoulli_4_val] at h
  convert h using 1
  split_ifs <;> norm_num

private lemma E6_coeff (m : ℕ) :
    (qExpansion 1 E₆).coeff m = if m = 0 then 1 else (-504 : ℂ) * (σ 5 m : ℂ) := by
  have h := E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ m
  rw [bernoulli_6_val] at h
  convert h using 1
  split_ifs <;> norm_num

private lemma E24_coeff (m : ℕ) :
    (qExpansion 1 E24).coeff m =
      if m = 0 then 1 else (131040 / 236364091 : ℂ) * (σ 23 m : ℂ) := by
  unfold E24
  have h := E_qExpansion_coeff (k := 24) (by norm_num) ⟨12, rfl⟩ m
  rw [bernoulli_24_val] at h
  convert h using 1
  split_ifs <;> norm_num

private noncomputable def UZ : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (σ 3 n : ℤ)

private noncomputable def VZ : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (σ 5 n : ℤ)

private noncomputable def QZ : PowerSeries ℤ :=
  1 + (240 : ℤ) • UZ

private noncomputable def RZ : PowerSeries ℤ :=
  1 - (504 : ℤ) • VZ

private lemma QZ_coeff (n : ℕ) :
    QZ.coeff n = if n = 0 then 1 else 240 * (σ 3 n : ℤ) := by
  cases n with
  | zero =>
    simp only [QZ, UZ, map_add, LinearMap.map_smul_of_tower, PowerSeries.coeff_one,
      PowerSeries.coeff_mk, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
  | succ n =>
    simp only [QZ, UZ, map_add, LinearMap.map_smul_of_tower, PowerSeries.coeff_one,
      PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, smul_eq_mul, zero_add]

private lemma RZ_coeff (n : ℕ) :
    RZ.coeff n = if n = 0 then 1 else -504 * (σ 5 n : ℤ) := by
  cases n with
  | zero =>
    simp only [RZ, VZ, map_sub, LinearMap.map_smul_of_tower, PowerSeries.coeff_one,
      PowerSeries.coeff_mk, ↓reduceIte, smul_eq_mul, mul_zero, sub_zero]
  | succ n =>
    simp only [RZ, VZ, map_sub, LinearMap.map_smul_of_tower, PowerSeries.coeff_one,
      PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, smul_eq_mul, zero_sub, neg_mul]

private lemma dvd_12_five_cube_seven_fifth (d : ℕ) : 12 ∣ (5 * d ^ 3 + 7 * d ^ 5 : ℕ) := by
  have hmod : (5 * d ^ 3 + 7 * d ^ 5) % 12 = (5 * (d % 12) ^ 3 + 7 * (d % 12) ^ 5) % 12 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [Nat.dvd_iff_mod_eq_zero, hmod]
  have hlt : d % 12 < 12 := Nat.mod_lt d (by norm_num)
  interval_cases (d % 12) <;> norm_num

private lemma dvd_1728_Q3_sub_R2 (n : ℕ) : (1728 : ℤ) ∣ (QZ ^ 3 - RZ ^ 2).coeff n := by
  have hdecomp : QZ ^ 3 - RZ ^ 2 =
      (1728 : ℤ) • ((100 : ℤ) • UZ ^ 2 + (8000 : ℤ) • UZ ^ 3 - (147 : ℤ) • VZ ^ 2) +
      ((720 : ℤ) • UZ + (1008 : ℤ) • VZ) := by
    unfold QZ RZ
    have hsmul : ∀ (k : ℤ) (p : PowerSeries ℤ), k • p = PowerSeries.C k * p := fun k p => by
      ext m; simp
    simp only [hsmul, map_ofNat]
    ring
  rw [hdecomp, map_add, map_add, LinearMap.map_smul_of_tower]
  refine dvd_add (dvd_mul_right 1728 _) ?_
  cases n with
  | zero => simp [UZ, VZ]
  | succ m =>
    simp only [UZ, VZ, LinearMap.map_smul_of_tower, PowerSeries.coeff_mk, Nat.succ_ne_zero,
      ↓reduceIte, smul_eq_mul]
    have hsum_eq : 720 * (σ 3 (m + 1) : ℤ) + 1008 * (σ 5 (m + 1) : ℤ) =
        144 * ∑ d ∈ (m + 1).divisors, (5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) := by
      simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsum_eq]
    have h12 : (12 : ℤ) ∣ ∑ d ∈ (m + 1).divisors, (5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) := by
      refine Finset.dvd_sum fun d _ => ?_
      have hd := dvd_12_five_cube_seven_fifth d
      exact_mod_cast hd
    rcases h12 with ⟨q, hq⟩
    rw [hq]
    exact ⟨q, by ring⟩

private noncomputable def DZ : PowerSeries ℤ :=
  PowerSeries.mk fun n => (QZ ^ 3 - RZ ^ 2).coeff n / 1728

private lemma mul_1728_DZ : (1728 : ℤ) • DZ = QZ ^ 3 - RZ ^ 2 := by
  ext n
  simp only [DZ, LinearMap.map_smul_of_tower, PowerSeries.coeff_mk, smul_eq_mul]
  exact Int.mul_ediv_cancel' (dvd_1728_Q3_sub_R2 n)

private lemma qExp_E4_eq : qExpansion 1 E₄ = QZ.map (Int.castRingHom ℂ) := by
  ext n
  rw [E4_coeff, PowerSeries.coeff_map, QZ_coeff]
  split_ifs <;> simp

private lemma qExp_E6_eq : qExpansion 1 E₆ = RZ.map (Int.castRingHom ℂ) := by
  ext n
  rw [E6_coeff, PowerSeries.coeff_map, RZ_coeff]
  split_ifs <;> simp

private lemma qExp_Q6 : qExpansion 1 Q6 = (QZ ^ 6).map (Int.castRingHom ℂ) := by
  simp only [Q6, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    qExp_E4_eq, map_pow]

private lemma qExp_Q3R2 : qExpansion 1 Q3R2 = (QZ ^ 3 * RZ ^ 2).map (Int.castRingHom ℂ) := by
  simp only [Q3R2, coe_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, qExp_E4_eq, qExp_E6_eq, map_mul,
    map_pow]

private lemma qExp_R4 : qExpansion 1 R4 = (RZ ^ 4).map (Int.castRingHom ℂ) := by
  simp only [R4, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    qExp_E6_eq, map_pow]

private lemma qExp_b2 : qExpansion 1 b2 = (QZ ^ 3 * DZ).map (Int.castRingHom ℂ) := by
  have h1 : (1728 : ℂ) • qExpansion 1 b2 = qExpansion 1 Q6 - qExpansion 1 Q3R2 := by
    rw [b2, qExp_smul, qExp_sub, smul_smul]
    norm_num
  have h2 : (1728 : ℂ) • (QZ ^ 3 * DZ).map (Int.castRingHom ℂ) =
      (QZ ^ 6).map (Int.castRingHom ℂ) - (QZ ^ 3 * RZ ^ 2).map (Int.castRingHom ℂ) := by
    have hmul : (1728 : ℤ) • (QZ ^ 3 * DZ) = QZ ^ 6 - QZ ^ 3 * RZ ^ 2 := by
      rw [← mul_smul_comm, mul_1728_DZ, mul_sub]
      ring
    ext n
    have hm := congrArg (PowerSeries.coeff n) hmul
    simp only [PowerSeries.coeff_map, map_sub, LinearMap.map_smul_of_tower, smul_eq_mul,
      eq_intCast] at hm ⊢
    exact_mod_cast hm
  rw [qExp_Q6, qExp_Q3R2, ← h2] at h1
  ext n
  have hn := congrArg (PowerSeries.coeff n) h1
  simp only [LinearMap.map_smul_of_tower, smul_eq_mul] at hn
  exact mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) hn

private lemma qExp_b3 : qExpansion 1 b3 = (DZ ^ 2).map (Int.castRingHom ℂ) := by
  have h1 : (2985984 : ℂ) • qExpansion 1 b3 =
      qExpansion 1 Q6 - (2 : ℂ) • qExpansion 1 Q3R2 + qExpansion 1 R4 := by
    rw [b3, qExp_smul, qExp_add, qExp_sub, qExp_smul, smul_smul]
    norm_num
  have h2 : (2985984 : ℂ) • (DZ ^ 2).map (Int.castRingHom ℂ) =
      (QZ ^ 6).map (Int.castRingHom ℂ) - (2 : ℂ) • (QZ ^ 3 * RZ ^ 2).map (Int.castRingHom ℂ) +
      (RZ ^ 4).map (Int.castRingHom ℂ) := by
    have hmul : (2985984 : ℤ) • DZ ^ 2 = QZ ^ 6 - (2 : ℤ) • (QZ ^ 3 * RZ ^ 2) + RZ ^ 4 := by
      have hsq : ((1728 : ℤ) • DZ) ^ 2 = (QZ ^ 3 - RZ ^ 2) ^ 2 := congrArg (· ^ 2) mul_1728_DZ
      have hsmul : ∀ (k : ℤ) (p : PowerSeries ℤ), k • p = PowerSeries.C k * p := fun k p => by
        ext m; simp
      simp only [hsmul, map_ofNat] at hsq ⊢
      linear_combination hsq
    ext n
    have hm := congrArg (PowerSeries.coeff n) hmul
    simp only [PowerSeries.coeff_map, map_add, map_sub, LinearMap.map_smul_of_tower, smul_eq_mul,
      eq_intCast] at hm ⊢
    exact_mod_cast hm
  rw [qExp_Q6, qExp_Q3R2, qExp_R4, ← h2] at h1
  ext n
  have hn := congrArg (PowerSeries.coeff n) h1
  simp only [LinearMap.map_smul_of_tower, smul_eq_mul] at hn
  exact mul_left_cancel₀ (by norm_num : (2985984 : ℂ) ≠ 0) hn

private noncomputable def F0Z : PowerSeries ℤ :=
  QZ ^ 6 - (1440 : ℤ) • (QZ ^ 3 * DZ) + (125280 : ℤ) • DZ ^ 2

private lemma qExp_131040_b1 :
    (131040 : ℂ) • qExpansion 1 b1 = F0Z.map (Int.castRingHom ℂ) := by
  have hrel : (131040 : ℂ) • b1 = Q6 - (1440 : ℂ) • b2 + (125280 : ℂ) • b3 := by
    ext z
    simp only [b1, b2, b3, smul_apply, add_apply, sub_apply, smul_eq_mul]
    ring
  rw [← qExp_smul, hrel, qExp_add, qExp_sub, qExp_smul, qExp_smul, qExp_Q6, qExp_b2, qExp_b3]
  ext n
  simp only [F0Z, map_add, map_sub, PowerSeries.coeff_map, LinearMap.map_smul_of_tower,
    smul_eq_mul, eq_intCast]
  push_cast
  ring

private lemma coeff_mul_range (f g : PowerSeries ℤ) (n : ℕ) :
    (f * g).coeff n = ∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)]

private lemma QZ_coeffs :
    QZ.coeff 0 = 1 ∧ QZ.coeff 1 = 240 ∧ QZ.coeff 2 = 2160 ∧
    QZ.coeff 3 = 6720 ∧ QZ.coeff 4 = 17520 ∧ QZ.coeff 5 = 30240 := by
  have hs1 : σ 3 1 = 1 := by decide
  have hs2 : σ 3 2 = 9 := by decide
  have hs3 : σ 3 3 = 28 := by decide
  have hs4 : σ 3 4 = 73 := by decide
  have hs5 : σ 3 5 = 126 := by decide
  simp [QZ_coeff, hs1, hs2, hs3, hs4, hs5]

private lemma RZ_coeffs :
    RZ.coeff 0 = 1 ∧ RZ.coeff 1 = -504 ∧ RZ.coeff 2 = -16632 ∧
    RZ.coeff 3 = -122976 ∧ RZ.coeff 4 = -532728 ∧ RZ.coeff 5 = -1575504 := by
  have hs1 : σ 5 1 = 1 := by decide
  have hs2 : σ 5 2 = 33 := by decide
  have hs3 : σ 5 3 = 244 := by decide
  have hs4 : σ 5 4 = 1057 := by decide
  have hs5 : σ 5 5 = 3126 := by decide
  simp [RZ_coeff, hs1, hs2, hs3, hs4, hs5]

private lemma QZ3_coeffs :
    (QZ ^ 3).coeff 0 = 1 ∧ (QZ ^ 3).coeff 1 = 720 ∧ (QZ ^ 3).coeff 2 = 179280 ∧
    (QZ ^ 3).coeff 3 = 16954560 ∧ (QZ ^ 3).coeff 4 = 396974160 ∧ (QZ ^ 3).coeff 5 = 4632858720 := by
  rcases QZ_coeffs with ⟨q0, q1, q2, q3, q4, q5⟩
  have hQ2 : (QZ ^ 2).coeff 0 = 1 ∧ (QZ ^ 2).coeff 1 = 480 ∧ (QZ ^ 2).coeff 2 = 61920 ∧
      (QZ ^ 2).coeff 3 = 1050240 ∧ (QZ ^ 2).coeff 4 = 7926240 ∧ (QZ ^ 2).coeff 5 = 37500480 := by
    simp only [sq, coeff_mul_range, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      q0, q1, q2, q3, q4, q5]
    norm_num
  rcases hQ2 with ⟨s0, s1, s2, s3, s4, s5⟩
  have hpow : QZ ^ 3 = QZ ^ 2 * QZ := by ring
  rw [hpow]
  simp only [coeff_mul_range, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    q0, q1, q2, q3, q4, q5, s0, s1, s2, s3, s4, s5]
  norm_num

private lemma RZ2_coeffs :
    (RZ ^ 2).coeff 0 = 1 ∧ (RZ ^ 2).coeff 1 = -1008 ∧ (RZ ^ 2).coeff 2 = 220752 ∧
    (RZ ^ 2).coeff 3 = 16519104 ∧ (RZ ^ 2).coeff 4 = 399517776 ∧ (RZ ^ 2).coeff 5 = 4624512480 := by
  rcases RZ_coeffs with ⟨r0, r1, r2, r3, r4, r5⟩
  simp only [sq, coeff_mul_range, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    r0, r1, r2, r3, r4, r5]
  norm_num

private lemma DZ_coeffs :
    DZ.coeff 0 = 0 ∧ DZ.coeff 1 = 1 ∧ DZ.coeff 2 = -24 ∧
    DZ.coeff 3 = 252 ∧ DZ.coeff 4 = -1472 ∧ DZ.coeff 5 = 4830 := by
  rcases QZ3_coeffs with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases RZ2_coeffs with ⟨b0, b1, b2, b3, b4, b5⟩
  simp only [DZ, PowerSeries.coeff_mk, map_sub, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]
  norm_num

private lemma QZ6_coeffs :
    (QZ ^ 6).coeff 0 = 1 ∧ (QZ ^ 6).coeff 1 = 1440 ∧ (QZ ^ 6).coeff 2 = 876960 ∧
    (QZ ^ 6).coeff 3 = 292072320 ∧ (QZ ^ 6).coeff 4 = 57349833120 ∧ (QZ ^ 6).coeff 5 = 6660135541440 := by
  rcases QZ3_coeffs with ⟨a0, a1, a2, a3, a4, a5⟩
  have hpow : QZ ^ 6 = QZ ^ 3 * QZ ^ 3 := by ring
  rw [hpow]
  simp only [coeff_mul_range, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    a0, a1, a2, a3, a4, a5]
  norm_num

private lemma QZ3DZ_coeffs :
    (QZ ^ 3 * DZ).coeff 0 = 0 ∧ (QZ ^ 3 * DZ).coeff 1 = 1 ∧ (QZ ^ 3 * DZ).coeff 2 = 696 ∧
    (QZ ^ 3 * DZ).coeff 3 = 162252 ∧ (QZ ^ 3 * DZ).coeff 4 = 12831808 ∧
    (QZ ^ 3 * DZ).coeff 5 = 34188270 := by
  rcases QZ3_coeffs with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases DZ_coeffs with ⟨d0, d1, d2, d3, d4, d5⟩
  simp only [coeff_mul_range, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    a0, a1, a2, a3, a4, a5, d0, d1, d2, d3, d4, d5]
  norm_num

private lemma DZ2_coeffs :
    (DZ ^ 2).coeff 0 = 0 ∧ (DZ ^ 2).coeff 1 = 0 ∧ (DZ ^ 2).coeff 2 = 1 ∧
    (DZ ^ 2).coeff 3 = -48 ∧ (DZ ^ 2).coeff 4 = 1080 ∧ (DZ ^ 2).coeff 5 = -15040 := by
  rcases DZ_coeffs with ⟨d0, d1, d2, d3, d4, d5⟩
  simp only [sq, coeff_mul_range, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    d0, d1, d2, d3, d4, d5]
  norm_num

private lemma F0Z_coeffs :
    F0Z.coeff 0 = 1 ∧ F0Z.coeff 1 = 0 ∧ F0Z.coeff 2 = 0 ∧
    F0Z.coeff 3 = 52416000 ∧ F0Z.coeff 4 = 39007332000 ∧ F0Z.coeff 5 = 6609020221440 := by
  rcases QZ6_coeffs with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases QZ3DZ_coeffs with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases DZ2_coeffs with ⟨c0, c1, c2, c3, c4, c5⟩
  simp only [F0Z, map_add, map_sub, LinearMap.map_smul_of_tower, smul_eq_mul,
    a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, c0, c1, c2, c3, c4, c5]
  norm_num

private lemma b1_coeffs :
    (qExpansion 1 b1).coeff 0 = 1 / 131040 ∧
    (qExpansion 1 b1).coeff 1 = 0 ∧
    (qExpansion 1 b1).coeff 2 = 0 ∧
    (qExpansion 1 b1).coeff 3 = 400 ∧
    (qExpansion 1 b1).coeff 4 = 297675 ∧
    (qExpansion 1 b1).coeff 5 = 50435136 := by
  have hget : ∀ m : ℕ, (131040 : ℂ) * (qExpansion 1 b1).coeff m = (F0Z.coeff m : ℂ) := by
    intro m
    have h := congrArg (PowerSeries.coeff m) qExp_131040_b1
    simpa [PowerSeries.coeff_map, LinearMap.map_smul_of_tower, smul_eq_mul] using h
  rcases F0Z_coeffs with ⟨f0, f1, f2, f3, f4, f5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hget 0; rw [f0] at this; push_cast at this; linear_combination this / 131040
  · have := hget 1; rw [f1] at this; push_cast at this; linear_combination this / 131040
  · have := hget 2; rw [f2] at this; push_cast at this; linear_combination this / 131040
  · have := hget 3; rw [f3] at this; push_cast at this; linear_combination this / 131040
  · have := hget 4; rw [f4] at this; push_cast at this; linear_combination this / 131040
  · have := hget 5; rw [f5] at this; push_cast at this; linear_combination this / 131040

private lemma b2_coeffs_012 :
    (qExpansion 1 b2).coeff 0 = 0 ∧ (qExpansion 1 b2).coeff 1 = 1 ∧ (qExpansion 1 b2).coeff 2 = 696 := by
  rcases QZ3DZ_coeffs with ⟨c0, c1, c2, _, _, _⟩
  rw [qExp_b2, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, c0, c1, c2]
  norm_num

private lemma b3_coeffs_012 :
    (qExpansion 1 b3).coeff 0 = 0 ∧ (qExpansion 1 b3).coeff 1 = 0 ∧ (qExpansion 1 b3).coeff 2 = 1 := by
  rcases DZ2_coeffs with ⟨c0, c1, c2, _, _, _⟩
  rw [qExp_b3, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, c0, c1, c2]
  norm_num

private lemma sturm_wt24 (f : ModularForm 𝒮ℒ 24)
    (h0 : (qExpansion 1 f).coeff 0 = 0)
    (h1 : (qExpansion 1 f).coeff 1 = 0)
    (h2 : (qExpansion 1 f).coeff 2 = 0) : f = 0 := by
  apply ModularForm.sturm_bound_levelOne_nat (k := 24)
  change ((2 : ℕ) : ℕ∞) < (qExpansion 1 f).order
  by_contra hle
  push Not at hle
  have hne : qExpansion 1 f ≠ 0 := by
    intro hz
    rw [hz, PowerSeries.order_zero] at hle
    exact not_lt_of_ge hle (ENat.natCast_lt_top 2)
  have hord_ne : (qExpansion 1 f).order ≠ ⊤ := fun htop =>
    hne (PowerSeries.order_eq_top.mp htop)
  set m := (qExpansion 1 f).order.toNat
  have hm_eq : (qExpansion 1 f).order = (m : ℕ∞) := (ENat.natCast_toNat hord_ne).symm
  have hm_le : m ≤ 2 := by
    rw [hm_eq] at hle
    exact_mod_cast hle
  have hcoeff_ne : (qExpansion 1 f).coeff m ≠ 0 := PowerSeries.coeff_order hne
  interval_cases m
  · exact hcoeff_ne h0
  · exact hcoeff_ne h1
  · exact hcoeff_ne h2

private lemma E24_relation :
    (236364091 : ℂ) • b1 = (236364091 / 131040 : ℂ) • E24 - b2 - (8387913 : ℂ) • b3 := by
  apply sub_eq_zero.mp
  apply sturm_wt24
  · rw [qExp_sub, qExp_smul, qExp_sub, qExp_sub, qExp_smul, qExp_smul]
    simp only [map_sub, LinearMap.map_smul_of_tower, smul_eq_mul, b1_coeffs.1, b2_coeffs_012.1,
      b3_coeffs_012.1, E24_coeff 0, ↓reduceIte]
    ring
  · have hs1 : σ 23 1 = 1 := by decide
    rw [qExp_sub, qExp_smul, qExp_sub, qExp_sub, qExp_smul, qExp_smul]
    simp only [map_sub, LinearMap.map_smul_of_tower, smul_eq_mul, b1_coeffs.2.1, b2_coeffs_012.2.1,
      b3_coeffs_012.2.1, E24_coeff 1, Nat.one_ne_zero, ↓reduceIte, hs1]
    norm_num
  · have hs2 : σ 23 2 = 8388609 := by
      rw [ArithmeticFunction.sigma_apply]
      have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
      rw [hdiv]
      norm_num
    rw [qExp_sub, qExp_smul, qExp_sub, qExp_sub, qExp_smul, qExp_smul]
    simp only [map_sub, LinearMap.map_smul_of_tower, smul_eq_mul, b1_coeffs.2.2.1, b2_coeffs_012.2.2,
      b3_coeffs_012.2.2, E24_coeff 2, OfNat.ofNat_ne_zero, ↓reduceIte, hs2]
    norm_num

private lemma inLattice_b2 : InLattice b2 := fun n _ =>
  ⟨(QZ ^ 3 * DZ).coeff n, by rw [qExp_b2, PowerSeries.coeff_map]; simp⟩

private lemma inLattice_b3 : InLattice b3 := fun n _ =>
  ⟨(DZ ^ 2).coeff n, by rw [qExp_b3, PowerSeries.coeff_map]; simp⟩

private lemma inLattice_b1 : InLattice b1 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hA : (131040 : ℂ) * (qExpansion 1 b1).coeff n = (F0Z.coeff n : ℂ) := by
    have h := congrArg (PowerSeries.coeff n) qExp_131040_b1
    simpa [PowerSeries.coeff_map, LinearMap.map_smul_of_tower, smul_eq_mul] using h
  have hB : (236364091 : ℂ) * (qExpansion 1 b1).coeff n =
      ((σ 23 n : ℤ) - (QZ ^ 3 * DZ).coeff n - 8387913 * (DZ ^ 2).coeff n : ℤ) := by
    have h := congrArg (fun g : ModularForm 𝒮ℒ 24 => (qExpansion 1 g).coeff n) E24_relation
    rw [qExp_smul, qExp_sub, qExp_sub, qExp_smul, qExp_smul] at h
    simp only [map_sub, LinearMap.map_smul_of_tower, smul_eq_mul, E24_coeff n, hn0, ↓reduceIte,
      qExp_b2, qExp_b3, PowerSeries.coeff_map, eq_intCast] at h
    push_cast
    linear_combination h
  refine ⟨93126081 * F0Z.coeff n -
      51629 * ((σ 23 n : ℤ) - (QZ ^ 3 * DZ).coeff n - 8387913 * (DZ ^ 2).coeff n), ?_⟩
  push_cast at hB ⊢
  linear_combination 93126081 * hA - 51629 * hB

lemma main_proof : type_of% @OMA.S_mo_491434.main := by
  refine ⟨⟨inLattice_b1, inLattice_b2, inLattice_b3⟩, fun f hf => ?_⟩
  rcases hf 1 (by omega) with ⟨k1, hk1⟩
  rcases hf 2 (by omega) with ⟨k2, hk2⟩
  let m2 : ℤ := k1
  let m3 : ℤ := k2 - 696 * k1
  let g : ModularForm 𝒮ℒ 24 := f - (m2 : ℂ) • b2 - (m3 : ℂ) • b3
  have hg_in : InLattice g := by
    intro n hn
    rcases hf n hn with ⟨kf, hkf⟩
    rcases inLattice_b2 n hn with ⟨kb2, hkb2⟩
    rcases inLattice_b3 n hn with ⟨kb3, hkb3⟩
    refine ⟨kf - m2 * kb2 - m3 * kb3, ?_⟩
    dsimp only [g]
    rw [qExp_sub, qExp_sub, qExp_smul, qExp_smul]
    simp only [map_sub, LinearMap.map_smul_of_tower, smul_eq_mul, hkf, hkb2, hkb3]
    push_cast
    ring
  let c : ℂ := 131040 * (qExpansion 1 g).coeff 0
  have hg_eq : g = c • b1 := by
    apply sub_eq_zero.mp
    apply sturm_wt24
    · rw [qExp_sub, qExp_smul]
      simp only [map_sub, LinearMap.map_smul_of_tower, smul_eq_mul, b1_coeffs.1, c]
      ring
    · rw [qExp_sub, qExp_smul]
      dsimp only [g]
      rw [qExp_sub, qExp_sub, qExp_smul, qExp_smul]
      simp only [map_sub, LinearMap.map_smul_of_tower, smul_eq_mul, b1_coeffs.2.1,
        b2_coeffs_012.2.1, b3_coeffs_012.2.1, hk1, m2]
      ring
    · rw [qExp_sub, qExp_smul]
      dsimp only [g]
      rw [qExp_sub, qExp_sub, qExp_smul, qExp_smul]
      simp only [map_sub, LinearMap.map_smul_of_tower, smul_eq_mul, b1_coeffs.2.2.1,
        b2_coeffs_012.2.2, b3_coeffs_012.2.2, hk2, m2, m3]
      push_cast
      ring
  rcases hg_in 3 (by omega) with ⟨g3, hg3⟩
  rcases hg_in 4 (by omega) with ⟨g4, hg4⟩
  rcases hg_in 5 (by omega) with ⟨g5, hg5⟩
  have hc3 : c * 400 = (g3 : ℂ) := by
    have h := congrArg (fun h : ModularForm 𝒮ℒ 24 => (qExpansion 1 h).coeff 3) hg_eq
    rw [qExp_smul] at h
    simp only [LinearMap.map_smul_of_tower, smul_eq_mul, b1_coeffs.2.2.2.1, hg3] at h
    exact h.symm
  have hc4 : c * 297675 = (g4 : ℂ) := by
    have h := congrArg (fun h : ModularForm 𝒮ℒ 24 => (qExpansion 1 h).coeff 4) hg_eq
    rw [qExp_smul] at h
    simp only [LinearMap.map_smul_of_tower, smul_eq_mul, b1_coeffs.2.2.2.2.1, hg4] at h
    exact h.symm
  have hc5 : c * 50435136 = (g5 : ℂ) := by
    have h := congrArg (fun h : ModularForm 𝒮ℒ 24 => (qExpansion 1 h).coeff 5) hg_eq
    rw [qExp_smul] at h
    simp only [LinearMap.map_smul_of_tower, smul_eq_mul, b1_coeffs.2.2.2.2.2, hg5] at h
    exact h.symm
  let m1 : ℤ := 67560890929 * g3 - 90783245 * g4 - 9 * g5
  have hc_eq : c = (m1 : ℂ) := by
    dsimp only [m1]
    push_cast
    linear_combination 67560890929 * hc3 - 90783245 * hc4 - 9 * hc5
  refine ⟨![m1, m2, m3], ?_, ?_⟩
  · have hf_eq : f = g + (m2 : ℂ) • b2 + (m3 : ℂ) • b3 := by
      dsimp only [g]; abel
    rw [hf_eq, hg_eq, hc_eq]
    simp
  · intro d hd
    have hdiff : ((d 0 - m1 : ℤ) : ℂ) • b1 + ((d 1 - m2 : ℤ) : ℂ) • b2 +
        ((d 2 - m3 : ℤ) : ℂ) • b3 = 0 := by
      have hf_eq : f = (m1 : ℂ) • b1 + (m2 : ℂ) • b2 + (m3 : ℂ) • b3 := by
        have : f = g + (m2 : ℂ) • b2 + (m3 : ℂ) • b3 := by dsimp only [g]; abel
        rw [this, hg_eq, hc_eq]
      ext z
      have h1 := congrArg (fun h : ModularForm 𝒮ℒ 24 => h z) hd
      have h2 := congrArg (fun h : ModularForm 𝒮ℒ 24 => h z) hf_eq
      simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at h1 h2 ⊢
      push_cast
      linear_combination h2 - h1
    have h0 := congrArg (fun h : ModularForm 𝒮ℒ 24 => (qExpansion 1 h).coeff 0) hdiff
    have h1 := congrArg (fun h : ModularForm 𝒮ℒ 24 => (qExpansion 1 h).coeff 1) hdiff
    have h2 := congrArg (fun h : ModularForm 𝒮ℒ 24 => (qExpansion 1 h).coeff 2) hdiff
    rw [qExp_add, qExp_add, qExp_smul, qExp_smul, qExp_smul] at h0 h1 h2
    simp only [qExpansion_zero, map_add, LinearMap.map_smul_of_tower, smul_eq_mul, map_zero,
      b1_coeffs.1, b1_coeffs.2.1, b1_coeffs.2.2.1,
      b2_coeffs_012.1, b2_coeffs_012.2.1, b2_coeffs_012.2.2,
      b3_coeffs_012.1, b3_coeffs_012.2.1, b3_coeffs_012.2.2] at h0 h1 h2
    have hd0 : d 0 = m1 := by
      have : ((d 0 - m1 : ℤ) : ℂ) = 0 := by linear_combination 131040 * h0
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp this)
    have hd1 : d 1 = m2 := by
      have : ((d 1 - m2 : ℤ) : ℂ) = 0 := by linear_combination h1
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp this)
    have hd2 : d 2 = m3 := by
      have : ((d 2 - m3 : ℤ) : ℂ) = 0 := by
        rw [hd1, sub_self, Int.cast_zero] at h2
        linear_combination h2
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp this)
    ext i
    fin_cases i <;> simp [hd0, hd1, hd2]

end OMA.P_mo_491434

theorem OMA.solution : type_of% @OMA.S_mo_491434.main := OMA.P_mo_491434.main_proof
