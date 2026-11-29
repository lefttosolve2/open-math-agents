import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W17P_Erdos396_R3H2R3H2R1H2R1H2R2H1

open scoped BigOperators Classical

private lemma sum_inv_sq_le (B S : ℕ) (hB : 0 < B) :
    ∑ p ∈ Finset.Ioc B S, (1 : ℚ) / (p : ℚ) ^ 2 ≤
      (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((max B S : ℕ) : ℚ) := by
  induction S with
  | zero =>
    have h0 : Finset.Ioc B 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    have hmax : max B 0 = B := Nat.max_eq_left (Nat.zero_le B)
    rw [h0, Finset.sum_empty, hmax, sub_self]
  | succ m ih =>
    by_cases hBm : B ≤ m
    · have hIoc : Finset.Ioc B (m + 1) = insert (m + 1) (Finset.Ioc B m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Ioc B m := by simp
      rw [hIoc, Finset.sum_insert hnot]
      rw [Nat.max_eq_right hBm] at ih
      rw [Nat.max_eq_right (by omega : B ≤ m + 1)]
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
      have hstep : (1 : ℚ) / ((m + 1 : ℕ) : ℚ) ^ 2 ≤
          1 / (m : ℚ) - 1 / ((m + 1 : ℕ) : ℚ) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne']
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      linarith
    · have h0 : Finset.Ioc B (m + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      have hmax : max B (m + 1) = B := Nat.max_eq_left (by omega)
      rw [h0, Finset.sum_empty, hmax, sub_self]

private lemma card_prog_sq_le {M i T p : ℕ} (hp : p.Prime) (hcop : (p ^ 2).Coprime M)
    (hMi : i + 1 ≤ M) :
    ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤ T / p ^ 2 + 1 := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hle : ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      (Finset.range (T / p ^ 2 + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t => t / p ^ 2) ?_ ?_
    · intro t ht
      have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htT.le)))
    · intro t₁ ht₁ t₂ ht₂ hq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
      have hstep : ∀ a b : ℕ, a ≤ b →
          p ^ 2 ∣ (M * (a + 1) - 1) - i → p ^ 2 ∣ (M * (b + 1) - 1) - i →
          a / p ^ 2 = b / p ^ 2 → a = b := by
        intro a b hab ha hb hdiv
        have hMa : M ≤ M * (a + 1) := Nat.le_mul_of_pos_right M (by omega)
        have hmul : M * (b + 1) = M * (a + 1) + M * (b - a) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hadd : ((M * (a + 1) - 1) - i) + M * (b - a) = (M * (b + 1) - 1) - i := by omega
        rw [← hadd] at hb
        have hdM : p ^ 2 ∣ M * (b - a) := (Nat.dvd_add_iff_right ha).mpr hb
        have hdb : p ^ 2 ∣ b - a := hcop.dvd_of_dvd_mul_left hdM
        have ha_ge : p ^ 2 * (b / p ^ 2) ≤ a := by
          have ha_eq : p ^ 2 * (b / p ^ 2) + a % p ^ 2 = a := by
            rw [← hdiv]; exact Nat.div_add_mod a (p ^ 2)
          exact (Nat.le_add_right _ _).trans_eq ha_eq
        have hb_eq : p ^ 2 * (b / p ^ 2) + b % p ^ 2 = b := Nat.div_add_mod b (p ^ 2)
        have hbmod : b % p ^ 2 < p ^ 2 := Nat.mod_lt b hp2_pos
        have hlt : b - a < p ^ 2 := by omega
        have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdb hlt
        omega
      rcases le_total t₁ t₂ with h | h
      · exact hstep t₁ t₂ h h1 h2 hq
      · exact (hstep t₂ t₁ h h2 h1 hq.symm).symm
  simpa using hle

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2.H1 := by
  intro k B T hB
  dsimp only
  set M := B.factorial ^ (k + 1)
  set S := Nat.sqrt (M * T)
  have hBM : B ≤ M := (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega : k + 1 ≠ 0) _)
  have hcov_i : ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)) ⊆
      (Finset.range (k + 1)).biUnion (fun i =>
        (Finset.range T).filter (fun t =>
          ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)) := by
    intro t ht
    obtain ⟨htT, p, hp, hBp, i, hik, hdvd⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨htT, p, hp, hBp, hdvd⟩⟩
  have hdiv : ∑ p ∈ Finset.Ioc B S, T / p ^ 2 ≤ T / B := by
    have hrat : ((∑ p ∈ Finset.Ioc B S, T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
      push_cast
      calc ∑ p ∈ Finset.Ioc B S, ((T / p ^ 2 : ℕ) : ℚ)
          ≤ ∑ p ∈ Finset.Ioc B S, (T : ℚ) / (p : ℚ) ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_pos : (0 : ℚ) < (p : ℚ) ^ 2 := by
              have : 0 < p := by have := (Finset.mem_Ioc.mp hp).1; omega
              positivity
            rw [le_div_iff₀ hp_pos]
            have hnat : (T / p ^ 2) * p ^ 2 ≤ T := Nat.div_mul_le_self T (p ^ 2)
            exact_mod_cast hnat
        _ = (T : ℚ) * ∑ p ∈ Finset.Ioc B S, (1 : ℚ) / (p : ℚ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (T : ℚ) * ((1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((max B S : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le B S (by omega)) (Nat.cast_nonneg T)
        _ ≤ (T : ℚ) * ((1 : ℚ) / (B : ℚ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
            have : (0 : ℚ) ≤ 1 / ((max B S : ℕ) : ℚ) := by positivity
            linarith
        _ = (T : ℚ) / (B : ℚ) := by ring
    have hBmul : (∑ p ∈ Finset.Ioc B S, T / p ^ 2) * B ≤ T := by
      have hBpos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (show 0 < B by omega)
      have hq := (le_div_iff₀ hBpos).mp hrat
      exact_mod_cast hq
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hBmul
  have hper_i : ∀ i ∈ Finset.range (k + 1),
      ((Finset.range T).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      T / B + S + 1 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcov_p : ((Finset.range T).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)) ⊆
        ((Finset.Ioc B S).filter Nat.Prime).biUnion (fun p =>
          (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)) := by
      intro t ht
      obtain ⟨htT, p, hp, hBp, hdvd⟩ := Finset.mem_filter.mp ht
      have ht_lt : t < T := Finset.mem_range.mp htT
      have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
      have hpos : 0 < (M * (t + 1) - 1) - i := by omega
      have hle_MT : (M * (t + 1) - 1) - i ≤ M * T := by
        have : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
        omega
      have hp2_le : p ^ 2 ≤ M * T := (Nat.le_of_dvd hpos hdvd).trans hle_MT
      have hpS : p ≤ S := Nat.le_sqrt.mpr (by rw [← sq]; exact hp2_le)
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hpS⟩, hp⟩,
        Finset.mem_filter.mpr ⟨htT, hdvd⟩⟩
    calc ((Finset.range T).filter (fun t =>
            ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
        ≤ (((Finset.Ioc B S).filter Nat.Prime).biUnion (fun p =>
            (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card :=
          Finset.card_le_card hcov_p
      _ ≤ ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime,
            ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (T / p ^ 2 + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
          have hBp : B < p := (Finset.mem_Ioc.mp hI).1
          have hndvd : ¬ p ∣ B.factorial := fun h => by
            have := (hpr.dvd_factorial).mp h; omega
          have hcop : (p ^ 2).Coprime M :=
            (hpr.coprime_iff_not_dvd.mpr hndvd).pow 2 (k + 1)
          exact card_prog_sq_le hpr hcop (by omega)
      _ ≤ ∑ p ∈ Finset.Ioc B S, (T / p ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (∑ p ∈ Finset.Ioc B S, T / p ^ 2) + (Finset.Ioc B S).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ T / B + S + 1 := by
          have hc : (Finset.Ioc B S).card = S - B := Nat.card_Ioc B S
          omega
  calc ((Finset.range T).filter (fun t =>
          ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
      ≤ ((Finset.range (k + 1)).biUnion (fun i =>
          (Finset.range T).filter (fun t =>
            ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i))).card :=
        Finset.card_le_card hcov_i
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          ((Finset.range T).filter (fun t =>
            ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B + S + 1) := Finset.sum_le_sum hper_i
    _ = (k + 1) * (T / B + S + 1) := by simp

end W17P_Erdos396_R3H2R3H2R1H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2.H1 :=
  W17P_Erdos396_R3H2R3H2R1H2R1H2R2H1.sol
