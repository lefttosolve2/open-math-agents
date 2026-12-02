import OMAReductions.R_mo_195995_R1
import Mathlib

open Finset

private lemma exists_crt_finset (T : Finset ℕ) (m r : ℕ → ℕ)
    (hcop : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, ∀ j ∈ T, x ≡ r j [MOD m j] := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert j₀ s hj₀ ih =>
    obtain ⟨x₀, hx₀⟩ := ih (fun i hi j hj hij =>
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    have hcop_prod : Nat.Coprime (m j₀) (∏ j ∈ s, m j) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop j₀ (mem_insert_self j₀ s) j (mem_insert_of_mem hj)
          (fun h => hj₀ (h ▸ hj))
    let res := Nat.chineseRemainder hcop_prod (r j₀) x₀
    refine ⟨res.1, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hjs
    · exact res.2.1
    · exact (res.2.2.of_dvd (dvd_prod_of_mem m hjs)).trans (hx₀ j hjs)

private lemma modEq_prod_of_pairwise_coprime (T : Finset ℕ) (m : ℕ → ℕ) (x y : ℕ)
    (hcop : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Nat.Coprime (m i) (m j))
    (hmod : ∀ j ∈ T, x ≡ y [MOD m j]) :
    x ≡ y [MOD ∏ j ∈ T, m j] := by
  classical
  induction T using Finset.induction with
  | empty => simp [Nat.modEq_one]
  | @insert j₀ s hj₀ ih =>
    rw [prod_insert hj₀]
    have hcop_prod : Nat.Coprime (m j₀) (∏ j ∈ s, m j) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop j₀ (mem_insert_self j₀ s) j (mem_insert_of_mem hj)
          (fun h => hj₀ (h ▸ hj))
    have h1 : x ≡ y [MOD m j₀] := hmod j₀ (mem_insert_self j₀ s)
    have h2 : x ≡ y [MOD ∏ j ∈ s, m j] :=
      ih (fun i hi j hj hij =>
          hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
         (fun j hj => hmod j (mem_insert_of_mem hj))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_prod).mp ⟨h1, h2⟩

theorem OMA.solution : OMA.R_mo_195995_R1.H1 := by
  classical
  intro S B q hS hq hq_inj
  dsimp only
  set T : Finset ℕ := range (B + 1) \ S
  set P : ℕ := ∏ j ∈ T, q j
  set M : ℕ := 4 * P
  have hT_le : ∀ j ∈ T, j ≤ B := fun j hj =>
    Nat.lt_succ_iff.mp (mem_range.mp (mem_sdiff.mp hj).1)
  have hT_cop : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Nat.Coprime (q i) (q j) := by
    intro i hi j hj hij
    have hqi : (q i).Prime := (hq i (hT_le i hi)).1
    have hqj : (q j).Prime := (hq j (hT_le j hj)).1
    exact (Nat.coprime_primes hqi hqj).mpr (fun h => hij (hq_inj h))
  have h4_cop_q : ∀ j ∈ T, Nat.Coprime 4 (q j) := by
    intro j hj
    have hqj : (q j).Prime := (hq j (hT_le j hj)).1
    have h4lt : 4 < q j := (hq j (hT_le j hj)).2.1
    refine ((hqj.coprime_iff_not_dvd).mpr ?_).symm
    intro hdvd
    have hle : q j ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h4_cop_P : Nat.Coprime 4 P := Nat.Coprime.prod_right h4_cop_q
  have hP_pos : 0 < P :=
    Finset.prod_pos fun j hj => lt_trans (by decide : 0 < 4) (hq j (hT_le j hj)).2.1
  have hM_pos : 0 < M := Nat.mul_pos (by decide) hP_pos
  obtain ⟨x₀, hx₀⟩ := exists_crt_finset T q (fun j => q j - j) hT_cop
  let res := Nat.chineseRemainder h4_cop_P 0 x₀
  let a : ℕ := res.1 % M
  have ha_lt : a < M := Nat.mod_lt res.1 hM_pos
  have ha_mod_M : a ≡ res.1 [MOD M] := Nat.mod_modEq res.1 M
  have h4_dvd_a : 4 ∣ a := by
    have hmod4 : a ≡ 0 [MOD 4] :=
      (ha_mod_M.of_dvd (dvd_mul_right 4 P)).trans res.2.1
    exact Nat.dvd_of_mod_eq_zero hmod4
  have ha_mod_q : ∀ j ∈ T, a ≡ q j - j [MOD q j] := by
    intro j hj
    have hqj_dvd_P : q j ∣ P := dvd_prod_of_mem q hj
    have hqj_dvd_M : q j ∣ M := hqj_dvd_P.trans (dvd_mul_left P 4)
    exact ((ha_mod_M.of_dvd hqj_dvd_M).trans (res.2.2.of_dvd hqj_dvd_P)).trans (hx₀ j hj)
  have hqj_dvd_aj : ∀ j ∈ T, q j ∣ a + j := by
    intro j hj
    have hj_lt : j < q j := lt_of_le_of_lt (hT_le j hj) (hq j (hT_le j hj)).2.2
    have hmod : a + j ≡ (q j - j) + j [MOD q j] := (ha_mod_q j hj).add_right j
    rw [Nat.sub_add_cancel (le_of_lt hj_lt)] at hmod
    have hmod0 : a + j ≡ 0 [MOD q j] := hmod.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    exact Nat.modEq_zero_iff_dvd.mp hmod0
  refine ⟨a, ha_lt, h4_dvd_a, ha_mod_q, ?_, ?_⟩
  · intro d hd
    constructor
    · intro hcopM
      by_contra hdS
      have hdT : d ∈ T := mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hd), hdS⟩
      have hqd_dvd_ad : q d ∣ a + d := hqj_dvd_aj d hdT
      have hqd_dvd_M : q d ∣ M := (dvd_prod_of_mem q hdT).trans (dvd_mul_left P 4)
      have hqd_dvd_1 : q d ∣ 1 := by
        rw [← hcopM.gcd_eq_one]
        exact Nat.dvd_gcd hqd_dvd_ad hqd_dvd_M
      have hqd_gt : 4 < q d := (hq d hd).2.1
      have hqd_le1 : q d ≤ 1 := Nat.le_of_dvd Nat.one_pos hqd_dvd_1
      omega
    · intro hdS
      rw [Nat.coprime_mul_iff_right]
      constructor
      · rcases h4_dvd_a with ⟨k, hk⟩
        rw [hk, add_comm, mul_comm 4 k]
        exact (Nat.coprime_add_mul_right_left d 4 k).mpr (hS d hdS).2
      · rw [Nat.coprime_prod_right_iff]
        intro j hj
        have hqj_prime : (q j).Prime := (hq j (hT_le j hj)).1
        have hB_lt : B < q j := (hq j (hT_le j hj)).2.2
        have hdj : d ≠ j := fun h => (mem_sdiff.mp hj).2 (h ▸ hdS)
        refine ((hqj_prime.coprime_iff_not_dvd).mpr ?_).symm
        intro hqj_dvd_ad
        have hqj_dvd_aj' : q j ∣ a + j := hqj_dvd_aj j hj
        rcases le_or_gt j d with hle | hlt
        · have hsub : a + d = (a + j) + (d - j) := by omega
          rw [hsub] at hqj_dvd_ad
          have hdvd_diff : q j ∣ d - j := (Nat.dvd_add_right hqj_dvd_aj').mp hqj_dvd_ad
          have hpos : 0 < d - j := by omega
          have hle_diff : q j ≤ d - j := Nat.le_of_dvd hpos hdvd_diff
          omega
        · have hsub : a + j = (a + d) + (j - d) := by omega
          rw [hsub] at hqj_dvd_aj'
          have hdvd_diff : q j ∣ j - d := (Nat.dvd_add_right hqj_dvd_ad).mp hqj_dvd_aj'
          have hpos : 0 < j - d := by omega
          have hle_diff : q j ≤ j - d := Nat.le_of_dvd hpos hdvd_diff
          have hjB : j ≤ B := hT_le j hj
          omega
  · intro a' ha'_lt h4_dvd_a' ha'_mod_q
    have hmod4 : a' ≡ a [MOD 4] :=
      (Nat.modEq_zero_iff_dvd.mpr h4_dvd_a').trans (Nat.modEq_zero_iff_dvd.mpr h4_dvd_a).symm
    have hmodP : a' ≡ a [MOD P] :=
      modEq_prod_of_pairwise_coprime T q a' a hT_cop
        (fun j hj => (ha'_mod_q j hj).trans (ha_mod_q j hj).symm)
    have hmodM : a' ≡ a [MOD M] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h4_cop_P).mp ⟨hmod4, hmodP⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha'_lt, Nat.mod_eq_of_lt ha_lt] at hmodM
    exact hmodM
