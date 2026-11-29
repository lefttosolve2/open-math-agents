import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3.H3

Unconditional vacuity proof (`A = 0`) for hypothesis `H3` of reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3`.
Credit: @ejh1919
-/

namespace OMA.Step1052R3H3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime mersenne_bound
  kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3 (master_gen_t
  strip_subset hK_strip3 v3_eq one_le_v3_of_dvd far_step_t prod_le_active leaf3_lt_53
  leaf3_tail_le_one forced_e5 close_20 nx5_e5 nx7_e5 nx19_e5 nx23_e5 nx37_e5 nx137_e5)

private theorem nx13_181 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) : p = 103 ∨ 181 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private theorem nx103_823 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) : p = 617 ∨ 823 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private theorem nx17_271 {p : ℕ} (hp : p.Prime) (hd : 17 ∣ p + 1) :
    p = 67 ∨ p = 101 ∨ 271 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 17 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private theorem nx67_937 {p : ℕ} (hp : p.Prime) (hd : 67 ∣ p + 1) : p = 401 ∨ 937 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 67 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private theorem nx47_751 {p : ℕ} (hp : p.Prime) (hd : 47 ∣ p + 1) :
    p = 281 ∨ p = 563 ∨ 751 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 47 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private theorem nx73_1021 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1) : 1021 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private theorem nx127_1269 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) :
    p = 761 ∨ 1269 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 10 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private theorem kill_no11 {m : ℕ} {P F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hm20 : 2 ^ 20 ≤ m)
    (hFP : F ⊆ P) (h31F : 31 ∈ F) (h5F : 5 ∉ F) (h11P : 11 ∉ P)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1)
    (hrem : ∑ p ∈ P \ F, padicValNat 3 (p + 1) ≤ 4)
    (hKK : ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
      (244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153)) : False := by
  have hE' := strip_subset hFP E
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hP p (hFP hp)).1
  have hK0 : 0 < 3 ^ 5 * ∏ p ∈ F, p :=
    mul_pos (by positivity) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  let t : ℚ := 27 / 26
  have hv5 : padicValNat 3 6 = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv7 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv13 : padicValNat 3 14 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv103 : padicValNat 3 104 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv17 : padicValNat 3 18 = 2 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv67 : padicValNat 3 68 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv19 : padicValNat 3 20 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv23 : padicValNat 3 24 = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv37 : padicValNat 3 38 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv47 : padicValNat 3 48 = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv73 : padicValNat 3 74 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv127 : padicValNat 3 128 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv137 : padicValNat 3 138 = 1 := v3_eq (r := 46) (by decide) (by norm_num)
  classical
  let b73 : ℚ := (74 / 73) * (1022 / 1020)
  let b37 : ℚ := (38 / 37) * b73
  let b19 : ℚ := (20 / 19) * b37
  let b5 : ℚ := (6 / 5 / t) * b19
  let b103 : ℚ := (104 / 103) * (824 / 822)
  let b13 : ℚ := (14 / 13) * b103
  let b7 : ℚ := (8 / 7) * b13
  let b67 : ℚ := (68 / 67) * (938 / 936)
  let b17 : ℚ := (18 / 17 / t ^ 2) * b67
  let b137 : ℚ := (138 / 137 / t) * (548 / 546)
  let b23 : ℚ := (24 / 23 / t) * (368 / 366)
  let b47 : ℚ := (48 / 47 / t) * (752 / 750)
  let b127 : ℚ := (128 / 127) * (1270 / 1268)
  let β : ℕ → ℚ := fun x =>
    if x = 5 then b5
    else if x = 19 then b19
    else if x = 37 then b37
    else if x = 73 then b73
    else if x = 7 then b7
    else if x = 13 then b13
    else if x = 103 then b103
    else if x = 17 then b17
    else if x = 67 then b67
    else if x = 23 then b23
    else if x = 137 then b137
    else if x = 47 then b47
    else if x = 127 then b127
    else (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1)
  have hBd : ∀ p ∈ P \ F, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases e5 : p = 5; · subst e5; simp only [β, if_pos rfl, show 5 + 1 = 6 by norm_num, hv5]; norm_num [b5, b19, b37, b73, t]
    by_cases e19 : p = 19; · subst e19; simp only [β, if_neg e5, if_pos rfl, show 19 + 1 = 20 by norm_num, hv19]; norm_num [b19, b37, b73, t]
    by_cases e37 : p = 37; · subst e37; simp only [β, if_neg e5, if_neg e19, if_pos rfl, show 37 + 1 = 38 by norm_num, hv37]; norm_num [b37, b73, t]
    by_cases e73 : p = 73; · subst e73; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_pos rfl, show 73 + 1 = 74 by norm_num, hv73]; norm_num [b73, t]
    by_cases e7 : p = 7; · subst e7; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_pos rfl, show 7 + 1 = 8 by norm_num, hv7]; norm_num [b7, b13, b103, t]
    by_cases e13 : p = 13; · subst e13; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_pos rfl, show 13 + 1 = 14 by norm_num, hv13]; norm_num [b13, b103, t]
    by_cases e103 : p = 103; · subst e103; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_pos rfl, show 103 + 1 = 104 by norm_num, hv103]; norm_num [b103, t]
    by_cases e17 : p = 17; · subst e17; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e103, if_pos rfl, show 17 + 1 = 18 by norm_num, hv17]; norm_num [b17, b67, t]
    by_cases e67 : p = 67; · subst e67; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e103, if_neg e17, if_pos rfl, show 67 + 1 = 68 by norm_num, hv67]; norm_num [b67, t]
    by_cases e23 : p = 23; · subst e23; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e103, if_neg e17, if_neg e67, if_pos rfl, show 23 + 1 = 24 by norm_num, hv23]; norm_num [b23, t]
    by_cases e137 : p = 137; · subst e137; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e103, if_neg e17, if_neg e67, if_neg e23, if_pos rfl, show 137 + 1 = 138 by norm_num, hv137]; norm_num [b137, t]
    by_cases e47 : p = 47; · subst e47; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e103, if_neg e17, if_neg e67, if_neg e23, if_neg e137, if_pos rfl, show 47 + 1 = 48 by norm_num, hv47]; norm_num [b47, t]
    by_cases e127 : p = 127; · subst e127; simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13, if_neg e103, if_neg e17, if_neg e67, if_neg e23, if_neg e137, if_neg e47, if_pos rfl, show 127 + 1 = 128 by norm_num, hv127]; norm_num [b127, t]
    simp only [β, if_neg e5, if_neg e19, if_neg e37, if_neg e73, if_neg e7, if_neg e13,
      if_neg e103, if_neg e17, if_neg e67, if_neg e23, if_neg e137, if_neg e47, if_neg e127]
    refine ⟨div_le_div_of_nonneg_right ?_ (pow_nonneg (by norm_num [t]) _), le_refl _⟩
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP' p hp).1.two_le
    have h0 : (0 : ℚ) < p := by linarith
    have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    rw [one_add_div h0.ne', div_le_div_iff₀ h0 h1]
    nlinarith
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 3 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c _ hd hmin hne
    have hpp := (hP' p hp).1
    have hwp := (hBd p hp).2
    have hcases : c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨
        c = 17 ∨ c = 67 ∨ c = 23 ∨ c = 137 ∨ c = 47 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5,
        if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 5 + 1 = 6 by norm_num, hv5, show β 5 = b5 by simp [β]]
      rcases nx5_e5 hpp hd with rfl | hfar
      · rw [show β 19 = b19 by simp [β]]; norm_num [b5, b19, b37, b73, t]
      · exact far_step_t (c := 5) (N := 29) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b5, b19, b37, b73, t])
    · rw [show 19 + 1 = 20 by norm_num, hv19, show β 19 = b19 by simp [β]]
      rcases nx19_e5 hpp hd with rfl | hfar
      · rw [show β 37 = b37 by simp [β]]; norm_num [b19, b37, b73, t]
      · exact far_step_t (c := 19) (N := 113) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b19, b37, b73, t])
    · rw [show 37 + 1 = 38 by norm_num, hv37, show β 37 = b37 by simp [β]]
      rcases nx37_e5 hpp hd with rfl | hfar
      · rw [show β 73 = b73 by simp [β]]; norm_num [b37, b73, t]
      · exact far_step_t (c := 37) (N := 221) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b37, b73, t])
    · rw [show 73 + 1 = 74 by norm_num, hv73, show β 73 = b73 by simp [β]]
      exact far_step_t (c := 73) (N := 1021) (vc := 0) (vp := 0) (by norm_num) (nx73_1021 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b73, t])
    · rw [show 7 + 1 = 8 by norm_num, hv7, show β 7 = b7 by simp [β]]
      rcases nx7_e5 hpp hd with rfl | hfar
      · rw [show β 13 = b13 by simp [β]]; norm_num [b7, b13, b103, t]
      · exact far_step_t (c := 7) (N := 41) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b7, b13, b103, t])
    · rw [show 13 + 1 = 14 by norm_num, hv13, show β 13 = b13 by simp [β]]
      rcases nx13_181 hpp hd with rfl | hfar
      · rw [show β 103 = b103 by simp [β]]; norm_num [b13, b103, t]
      · exact far_step_t (c := 13) (N := 181) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b13, b103, t])
    · rw [show 103 + 1 = 104 by norm_num, hv103, show β 103 = b103 by simp [β]]
      rcases nx103_823 hpp hd with rfl | hfar
      · exact far_step_t (c := 103) (N := 617) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b103, t])
      · exact far_step_t (c := 103) (N := 823) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b103, t])
    · rw [show 17 + 1 = 18 by norm_num, hv17, show β 17 = b17 by simp [β]]
      rcases nx17_271 hpp hd with rfl | rfl | hfar
      · rw [show β 67 = b67 by simp [β]]; norm_num [b17, b67, t]
      · exact far_step_t (c := 17) (N := 101) (vc := 2) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b17, b67, t])
      · exact far_step_t (c := 17) (N := 271) (vc := 2) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b17, b67, t])
    · rw [show 67 + 1 = 68 by norm_num, hv67, show β 67 = b67 by simp [β]]
      rcases nx67_937 hpp hd with rfl | hfar
      · exact far_step_t (c := 67) (N := 401) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b67, t])
      · exact far_step_t (c := 67) (N := 937) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b67, t])
    · rw [show 23 + 1 = 24 by norm_num, hv23, show β 23 = b23 by simp [β]]
      have h5n' : ¬ 5 ∣ p + 1 := fun h5d => by
        have := hmin 5 Nat.prime_five (by norm_num) (by simp [h5F]) h5d; omega
      rcases nx23_e5 hpp hd h5n' with rfl | hfar
      · rw [show β 137 = b137 by simp [β]]; norm_num [b23, b137, t]
      · exact far_step_t (c := 23) (N := 367) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b23, t])
    · rw [show 137 + 1 = 138 by norm_num, hv137, show β 137 = b137 by simp [β]]
      exact far_step_t (c := 137) (N := 547) (vc := 1) (vp := 0) (by norm_num) (nx137_e5 hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b137, t])
    · rw [show 47 + 1 = 48 by norm_num, hv47, show β 47 = b47 by simp [β]]
      rcases nx47_751 hpp hd with rfl | rfl | hfar
      · exact far_step_t (c := 47) (N := 281) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 563) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 751) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b47, t])
    · rw [show 127 + 1 = 128 by norm_num, hv127, show β 127 = b127 by simp [β]]
      rcases nx127_1269 hpp hd with rfl | hfar
      · exact far_step_t (c := 127) (N := 761) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b127, t])
      · exact far_step_t (c := 127) (N := 1269) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b127, t])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen_t hP' (hK_strip3 hFp) hK0 hE'
    (t := t) (by norm_num [t]) hrem β hBd h4β
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hcF
    · rfl
    · exact absurd hd (hFcl q (hLP' hq) c hcF)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num [t]) _)) (hBd x (hLP' hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ b7 * b127 * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun x => if x = 3 ∨ x = 31 then 1 else β x
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxL := (Finset.mem_filter.mp hx).1
      have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
      have hx31 : x ≠ 31 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (he ▸ h31F)
      simp [β', hx3, hx31]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 3 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn3 (hleaf3 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        have hx3 : x ≠ 3 := fun he => h3P (he ▸ (Finset.mem_sdiff.mp (hLP' hxL)).1)
        have hx31 : x ≠ 31 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (he ▸ h31F)
        have hv0 : padicValNat 3 (x + 1) = 0 := padicValNat.eq_zero_of_not_dvd hn3
        simp only [β', if_neg (show ¬ (x = 3 ∨ x = 31) by rintro (rfl | rfl) <;> contradiction)]
        exact ⟨hpos x hxL, by simpa [hv0] using (hBd x (hLP' hxL)).2⟩)
      (by simp only [β', β]; norm_num [b7, b13, b103, b127])
    have hβ'3 : β' 3 = 1 := by simp [β']
    have hβ'31 : β' 31 = 1 := by simp [β']
    have hβ'7 : β' 7 = b7 := by simp [β', β]
    have hβ'127 : β' 127 = b127 := by simp [β', β]
    rw [hβ'3, hβ'7, hβ'31, hβ'127] at h
    linarith
  set A : Finset ℕ := {5, 23}
  have hZ : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x ≤ b5 * b23 := by
    have hleA : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x ≤ ∏ x ∈ A, β x := by
      refine prod_le_active ?_ ?_ ?_
      · exact fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le
      · intro q hq hqA
        obtain ⟨hqL, h3q⟩ := Finset.mem_filter.mp hq
        by_cases hlt : q < 53
        · have hmem5 := leaf3_lt_53 (hP' q (hLP' hqL)).1 (hP' q (hLP' hqL)).2 h3q (hleaf3 q hqL) hlt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem5
          rcases hmem5 with rfl | rfl | rfl | rfl | rfl
          · exact absurd (by simp [A]) hqA
          · exact absurd (Finset.mem_sdiff.mp (hLP' hqL)).1 h11P
          · simp only [β]; norm_num [b17, b67, t]
          · exact absurd (by simp [A]) hqA
          · simp only [β]; norm_num [b47, t]
        · exact (hBd q (hLP' hqL)).2.trans (by
            simpa [t, show ((26 : ℚ) + 1) / 26 = 27 / 26 by norm_num] using
              leaf3_tail_le_one (d := 26) (by norm_num) (by omega) h3q)
      · intro q hqA
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hqA
        rcases hqA with rfl | rfl
        · simp only [β]; norm_num [b5, b19, b37, b73, t]
        · simp only [β]; norm_num [b23, t]
    have hexp : ∏ x ∈ A, β x = b5 * b23 := by
      have h1 : ∏ x ∈ A, β x = β 5 * β 23 := by simp [A]
      rw [h1]; simp [β]
    exact hleA.trans (le_of_eq hexp)
  have hX : ∏ x ∈ L, β x ≤ (b7 * b127 * (2048 / 2047)) * (b5 * b23) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 3 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num [b7, b13, b103, b127])
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
      ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153)) * t ^ 4 * ∏ q ∈ L, β q := by
    have hprod_nonneg : 0 ≤ t ^ 4 * ∏ q ∈ L, β q :=
      mul_nonneg (by norm_num [t]) (Finset.prod_nonneg fun x hx => (hpos x hx).le)
    have hmul1 : (1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
        ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
        (1 + 1 / (2 : ℚ) ^ m) * ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153)) :=
      mul_le_mul_of_nonneg_left hKK (by positivity)
    calc (2 : ℚ)
        ≤ (1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
            ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) * t ^ 4 * ∏ q ∈ L, β q := hmain
      _ = ((1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
            ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ))) * (t ^ 4 * ∏ q ∈ L, β q) := by ring
      _ ≤ ((1 + 1 / (2 : ℚ) ^ m) * ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153))) *
            (t ^ 4 * ∏ q ∈ L, β q) := mul_le_mul_of_nonneg_right hmul1 hprod_nonneg
      _ = (1 + 1 / (2 : ℚ) ^ m) * ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153)) *
            t ^ 4 * ∏ q ∈ L, β q := by ring
  have hmain2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
      ((244 * 32 * 62 : ℚ) / (243 * 31 * 61) * (2097154 / 2097153) * t ^ 4) *
      ((b7 * b127 * (2048 / 2047)) * (b5 * b23)) := by
    have h1 := hmain1.trans (mul_le_mul_of_nonneg_left hX (by norm_num [t]; positivity))
    exact h1.trans (le_of_eq (by ring))
  exact close_20 hm20 hmain2 (by norm_num [t])
    (by norm_num [b7, b13, b103, b127, b5, b19, b37, b73, b23, t])
    (by norm_num [b7, b13, b103, b127, b5, b19, b37, b73, b23, t])

theorem prove_h3 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3.H3 := by
  refine ⟨0, fun n h hiff he hd33 h11n _ _ => ?_⟩
  by_cases hm0 : padicValNat 2 n = 0
  · rw [hm0]
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  rw [he, hfa] at E
  obtain ⟨k, u, hu, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hk33 : 33 ≤ k := by
    have hcop : Nat.Coprime (2 ^ 33) u :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by rcases hu with ⟨v, rfl⟩; omega)).pow_left 33
    have hd2k : 2 ^ 33 ∣ 2 ^ k := hcop.dvd_of_dvd_mul_right (hmu ▸ hd33)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hd2k
  have hmod : padicValNat 2 n % 2 ^ (k + 1) = 2 ^ k := by
    obtain ⟨v, rfl⟩ := hu
    rw [hmu, pow_succ, Nat.mul_mod_mul_left]
    simp
  have hm20 : 2 ^ 20 ≤ padicValNat 2 n := by
    have hle : 2 ^ 33 ≤ padicValNat 2 n := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd33
    have hpow : 2 ^ 20 ≤ 2 ^ 33 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  obtain ⟨qF, _, hqFge0, _, _, hFP, hFcl, hrem, hKK⟩ :=
    forced_e5 hP h3P E (k := k) (by omega) hmod
  have hqFge : 2 ^ 34 + 1 ≤ qF := by
    have hpow : 2 ^ 34 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set F : Finset ℕ := {31, 61, qF}
  have h5F : 5 ∉ F := by simp [F]; omega
  have h11P : 11 ∉ P := fun h11 =>
    h11n (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h11).1))
  exact False.elim (kill_no11 hP h3P E hm20 hFP (by simp [F]) h5F h11P hFcl hrem hKK)

end OMA.Step1052R3H3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3.H3 :=
  OMA.Step1052R3H3.prove_h3
