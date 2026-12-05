import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R2
import Mathlib

open Finset
open scoped Classical

namespace Ku396

lemma tele (B T : ℕ) (hB : 0 < B) (n : ℕ) :
    ((∑ p ∈ Ioc B (B + n), T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) * (1 / (B : ℝ) - 1 / ((B + n : ℕ) : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega)]
    push_cast at ih ⊢
    have hx : (0 : ℝ) < (B : ℝ) + n := by positivity
    have h1 : ((T / (B + n + 1) ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / ((B : ℝ) + n + 1) ^ 2 := by
      have := Nat.cast_div_le (α := ℝ) (m := T) (n := (B + n + 1) ^ 2)
      push_cast at this
      exact this
    have h2 : (1 : ℝ) / ((B : ℝ) + n + 1) ^ 2 ≤ 1 / ((B : ℝ) + n) - 1 / ((B : ℝ) + n + 1) := by
      have e : 1 / ((B : ℝ) + n) - 1 / ((B : ℝ) + n + 1) = 1 / (((B : ℝ) + n) * ((B : ℝ) + n + 1)) := by
        field_simp
        ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h3 : (T : ℝ) / ((B : ℝ) + n + 1) ^ 2 ≤ (T : ℝ) * (1 / ((B : ℝ) + n) - 1 / ((B : ℝ) + n + 1)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    push_cast
    nlinarith

lemma sum_le (B T S : ℕ) (hB : 0 < B) : (∑ p ∈ Ioc B S, T / p ^ 2) ≤ T / B := by
  rw [Nat.le_div_iff_mul_le hB]
  rcases le_or_gt S B with h | h
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have := tele B T hB n
    have hBr : (0 : ℝ) < B := by exact_mod_cast hB
    have h4 : (T : ℝ) * (1 / (B : ℝ) - 1 / ((B + n : ℕ) : ℝ)) ≤ (T : ℝ) * (1 / (B : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have : (0 : ℝ) ≤ 1 / ((B + n : ℕ) : ℝ) := by positivity
      linarith
    have h5 : ((∑ p ∈ Ioc B (B + n), T / p ^ 2 : ℕ) : ℝ) * B ≤ T := by
      calc ((∑ p ∈ Ioc B (B + n), T / p ^ 2 : ℕ) : ℝ) * B ≤ (T : ℝ) * (1 / (B : ℝ)) * B :=
            mul_le_mul_of_nonneg_right (this.trans h4) hBr.le
        _ = T := by field_simp
    exact_mod_cast h5

lemma count (M B k i p T : ℕ) (hB : 2 * k + 2 ≤ B) (hM : M = B.factorial ^ (k + 1))
    (hp : p.Prime) (hpB : B < p) (hi : i ≤ k) :
    ((range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤ T / p ^ 2 + 1 := by
  have hMge : B ≤ M := by
    rw [hM]
    exact (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega) _)
  have hcop : Nat.Coprime M (p ^ 2) := by
    apply Nat.Coprime.pow_right
    rw [hM]
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_comm]
    rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
    omega
  have hq : 0 < p ^ 2 := pow_pos hp.pos 2
  refine le_trans (Finset.card_le_card_of_injOn (t := range (T / p ^ 2 + 1)) (fun t => t / p ^ 2) ?_ ?_) (by simp)
  · intro t ht
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ht
    simp only [coe_range, Set.mem_Iio]
    have : t / p ^ 2 ≤ T / p ^ 2 := Nat.div_le_div_right (by omega)
    omega
  · intro t ht t' ht' h
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ht ht'
    have key : ∀ s, s + 1 ≤ T → p ^ 2 ∣ (M * (s + 1) - 1) - i → (1 + i) ≡ M * (s + 1) [MOD p ^ 2] := by
      intro s _ hs
      have hle : 1 + i ≤ M * (s + 1) := by
        have : M ≤ M * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [Nat.modEq_iff_dvd' hle]
      have : M * (s + 1) - (1 + i) = (M * (s + 1) - 1) - i := by omega
      rw [this]; exact hs
    have e1 := key t ht.1 ht.2
    have e2 := key t' ht'.1 ht'.2
    have e3 : M * (t + 1) ≡ M * (t' + 1) [MOD p ^ 2] := e1.symm.trans e2
    have e4 : t + 1 ≡ t' + 1 [MOD p ^ 2] := Nat.ModEq.cancel_left_of_coprime (by simpa using hcop.symm.gcd_eq_one) e3
    have e5 : t % p ^ 2 = t' % p ^ 2 := Nat.ModEq.add_right_cancel' 1 e4
    have a1 := Nat.div_add_mod t (p ^ 2)
    have a2 := Nat.div_add_mod t' (p ^ 2)
    simp only at h
    rw [h, e5] at a1
    omega

theorem main : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R2.H1 := by
  intro k B T hB M
  have hMge : B ≤ M := (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega) _)
  set S := Nat.sqrt (M * T) with hS
  let P := (Ioc B S).filter Nat.Prime
  have hsub : (Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      (range (k + 1)).biUnion (fun i => P.biUnion (fun p =>
        (range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))) := by
    intro t ht
    simp only [mem_filter, mem_range] at ht
    obtain ⟨htT, p, hp, hpB, i, hi, hd⟩ := ht
    simp only [mem_biUnion, mem_range, mem_filter, P, mem_Ioc]
    refine ⟨i, by omega, p, ⟨⟨hpB, ?_⟩, hp⟩, htT, hd⟩
    rw [hS, Nat.le_sqrt, ← pow_two]
    have hle : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left _ htT
    have hpos : 0 < (M * (t + 1) - 1) - i := by
      have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have := Nat.le_of_dvd hpos hd
    omega
  refine (Finset.card_le_card hsub).trans ?_
  refine card_biUnion_le.trans ?_
  have hper : ∀ i ∈ range (k + 1), (P.biUnion (fun p =>
        (range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card ≤ T / B + S := by
    intro i hi
    refine card_biUnion_le.trans ?_
    calc ∑ p ∈ P, ((range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
        ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := by
          apply sum_le_sum
          intro p hp
          simp only [P, mem_filter, mem_Ioc] at hp
          exact count M B k i p T hB rfl hp.2 hp.1.1 (Nat.lt_succ_iff.mp (mem_range.mp hi))
      _ ≤ ∑ p ∈ Ioc B S, (T / p ^ 2 + 1) :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ p ∈ Ioc B S, T / p ^ 2 + (Ioc B S).card := by simp [sum_add_distrib]
      _ ≤ T / B + S := by
          have := sum_le B T S (by omega)
          have h2 : (Ioc B S).card ≤ S := by simp
          omega
  calc _ ≤ ∑ i ∈ range (k + 1), (T / B + S) := sum_le_sum hper
    _ = (k + 1) * (T / B + S) := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end Ku396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R2.H1 := Ku396.main
