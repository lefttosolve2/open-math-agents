import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1
import Mathlib

/-!
# Pre-verified proof of PR #41705 H1 (`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1`)
Finite leaf product bound for `z = 7` (`≤ 4/3`) and `z = 31` (`≤ 11/10`) via rational Weierstrass
product inequality and geometric series.
Credit: @DPS0340
-/

namespace Scratch41705H1

open Finset

private lemma one_sub_sum_le_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx => (hf x (Finset.mem_insert_of_mem hx)).1
    have hmul : (1 - f a) * (1 - ∑ x ∈ s, f x) ≤ (1 - f a) * ∏ x ∈ s, (1 - f x) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

private lemma prod_one_add_le_inv {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hsum : ∑ x ∈ s, f x < 1) :
    ∏ x ∈ s, (1 + f x) ≤ (1 - ∑ x ∈ s, f x)⁻¹ := by
  have hle1 : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x hx
    refine ⟨hf x hx, ?_⟩
    have hle := Finset.single_le_sum (fun y hy => hf y hy) hx
    linarith
  have hweier : 1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := one_sub_sum_le_prod s f hle1
  have hprod_le1 : (∏ x ∈ s, (1 - f x)) * (∏ x ∈ s, (1 + f x)) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    have hle_one : ∀ x ∈ s, 0 ≤ (1 - f x) * (1 + f x) ∧ (1 - f x) * (1 + f x) ≤ 1 := by
      intro x hx
      have hfx := hle1 x hx
      constructor <;> nlinarith
    exact Finset.prod_le_one (fun x hx => (hle_one x hx).1) (fun x hx => (hle_one x hx).2)
  have hpos_lhs : 0 < 1 - ∑ x ∈ s, f x := by linarith
  have hprod_nn : 0 ≤ ∏ x ∈ s, (1 + f x) :=
    Finset.prod_nonneg fun x hx => by linarith [hf x hx]
  have hmul : (1 - ∑ x ∈ s, f x) * ∏ x ∈ s, (1 + f x) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hweier hprod_nn) hprod_le1
  rw [← one_div, le_div_iff₀ hpos_lhs, mul_comm]
  exact hmul

private lemma geom_sum_inv_pow_le (r a N : ℕ) (hr : 2 ≤ r) :
    ∑ k ∈ Finset.Ico a N, (1 : ℚ) / (r : ℚ) ^ k ≤
      ((r : ℚ) / ((r : ℚ) - 1)) * (1 / (r : ℚ) ^ a) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (1 : ℚ) < (r : ℚ) := by exact_mod_cast (show 1 < r by omega)
  by_cases haN : N ≤ a
  · rw [Finset.Ico_eq_empty_of_le haN, Finset.sum_empty]
    have h1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
    positivity
  · set m := N - a
    have hbij : ∑ k ∈ Finset.Ico a N, (1 : ℚ) / (r : ℚ) ^ k =
        (1 / (r : ℚ) ^ a) * ∑ i ∈ Finset.range m, ((1 : ℚ) / (r : ℚ)) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_Ico.mp hk₁).1
        have h2 := (Finset.mem_Ico.mp hk₂).1
        omega
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        exact ⟨a + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have h1 := (Finset.mem_Ico.mp hk).1
        rw [one_div_pow, one_div_mul_one_div, ← pow_add, Nat.add_sub_cancel' h1]
    rw [hbij]
    have hne : (1 : ℚ) / (r : ℚ) ≠ 1 := by
      intro h
      have := (div_eq_one_iff_eq hr_pos.ne').mp h
      linarith
    have hgeom := geom_sum_eq hne m
    have hsub : (1 : ℚ) / (r : ℚ) - 1 = -(((r : ℚ) - 1) / (r : ℚ)) := by
      field_simp [hr_pos.ne']; ring
    have hbound : ∑ i ∈ Finset.range m, ((1 : ℚ) / (r : ℚ)) ^ i ≤ (r : ℚ) / ((r : ℚ) - 1) := by
      rw [hgeom, hsub]
      have hpow_nn : (0 : ℚ) ≤ ((1 : ℚ) / (r : ℚ)) ^ m := by positivity
      have hden_pos : (0 : ℚ) < (r : ℚ) - 1 := by linarith
      have h1 : (((1 : ℚ) / (r : ℚ)) ^ m - 1) / -(((r : ℚ) - 1) / (r : ℚ)) =
          (1 - ((1 : ℚ) / (r : ℚ)) ^ m) * ((r : ℚ) / ((r : ℚ) - 1)) := by
        field_simp [hr_pos.ne', hden_pos.ne']
        ring
      rw [h1]
      nlinarith [div_pos hr_pos hden_pos]
    calc (1 / (r : ℚ) ^ a) * ∑ i ∈ Finset.range m, ((1 : ℚ) / (r : ℚ)) ^ i
        ≤ (1 / (r : ℚ) ^ a) * ((r : ℚ) / ((r : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ((r : ℚ) / ((r : ℚ) - 1)) * (1 / (r : ℚ) ^ a) := mul_comm _ _

private lemma sum_inv_pow_prod_le (z a b M : ℕ) (hz : 2 ≤ z) :
    ∑ p ∈ (Finset.Ico a M) ×ˢ (Finset.Ico b M), (1 : ℚ) / ((2 : ℚ) ^ p.1 * (z : ℚ) ^ p.2) ≤
      ((2 : ℚ) / (2 : ℚ) ^ a) * (((z : ℚ) / ((z : ℚ) - 1)) * (1 / (z : ℚ) ^ b)) := by
  rw [Finset.sum_product]
  have hrew : ∀ k : ℕ,
      (∑ j ∈ Finset.Ico b M, (1 : ℚ) / ((2 : ℚ) ^ k * (z : ℚ) ^ j)) =
      (1 / (2 : ℚ) ^ k) * ∑ j ∈ Finset.Ico b M, (1 : ℚ) / (z : ℚ) ^ j := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_div_mul_one_div]
  simp_rw [hrew, ← Finset.sum_mul]
  have h1 := geom_sum_inv_pow_le 2 a M (by norm_num)
  have h2 := geom_sum_inv_pow_le z b M hz
  have h1' : ∑ k ∈ Finset.Ico a M, (1 : ℚ) / (2 : ℚ) ^ k ≤ (2 : ℚ) / (2 : ℚ) ^ a := by
    have hnorm : ((2 : ℚ) / ((2 : ℚ) - 1)) * (1 / (2 : ℚ) ^ a) = (2 : ℚ) / (2 : ℚ) ^ a := by
      ring
    linarith
  have hnn1 : 0 ≤ ∑ k ∈ Finset.Ico a M, (1 : ℚ) / (2 : ℚ) ^ k :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ ∑ j ∈ Finset.Ico b M, (1 : ℚ) / (z : ℚ) ^ j :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hnn3 : 0 ≤ (2 : ℚ) / (2 : ℚ) ^ a := by positivity
  exact mul_le_mul h1' h2 hnn2 hnn3

theorem h1 :
    ∀ z : ℕ, (z = 7 ∨ z = 31) → ∀ L : Finset ℕ,
      (∀ q ∈ L, q.Prime ∧ ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / (z : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        if z = 7 then 4 / 3 else 11 / 10 := by
  intro z hz L hL
  classical
  have hex : ∀ q : ℕ, ∃ p : ℕ × ℕ, q ∈ L → 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ q + 1 = 2 ^ p.1 * z ^ p.2 := by
    intro q
    by_cases hq : q ∈ L
    · obtain ⟨_, k, j, hk, hj, heq⟩ := hL q hq
      exact ⟨(k, j), fun _ => ⟨hk, hj, heq⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hq⟩
  choose kj hkj using hex
  have hkj_inj : ∀ S : Finset ℕ, S ⊆ L → Set.InjOn kj (S : Set ℕ) := by
    intro S hSL q₁ hq₁ q₂ hq₂ heq
    have h1 := (hkj q₁ (hSL hq₁)).2.2
    have h2 := (hkj q₂ (hSL hq₂)).2.2
    rw [heq] at h1
    omega
  set M : ℕ := L.sup (fun q => max (kj q).1 (kj q).2) + 10
  rcases hz with rfl | rfl
  · simp only [ite_true]
    let L' := L.erase 13
    have hsplit : ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (7 / 6 : ℚ) * ∏ q ∈ L', (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      have hprod_nn : 0 ≤ ∏ q ∈ L', (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
        apply Finset.prod_nonneg
        intro q hq
        have hqp := (hL q (Finset.mem_of_mem_erase hq)).1
        have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqp.two_le
        have hden : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        positivity
      by_cases h13 : 13 ∈ L
      · rw [← Finset.mul_prod_erase L _ h13]
        have h13val : (((13 : ℕ) : ℚ) + 1) / (((13 : ℕ) : ℚ) - 1) = 7 / 6 := by norm_num
        rw [h13val]
      · rw [show L' = L from Finset.erase_eq_of_notMem h13] at hprod_nn ⊢
        linarith
    have hL'_sub : L' ⊆ L := Finset.erase_subset 13 L
    have hterm : ∀ q ∈ L', (((q : ℚ) + 1) / ((q : ℚ) - 1)) = 1 + 2 / ((q : ℚ) - 1) := by
      intro q hq
      have hqp := (hL q (hL'_sub hq)).1
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqp.two_le
      have hden : ((q : ℚ) - 1) ≠ 0 := by linarith
      field_simp [hden]
      ring
    have hq_ge : ∀ q ∈ L', ((kj q).1 ≥ 5 ∧ (kj q).2 = 1) ∨ ((kj q).1 ≥ 1 ∧ (kj q).2 ≥ 2) := by
      intro q hq
      have hqL : q ∈ L := hL'_sub hq
      have hq13 : q ≠ 13 := (Finset.mem_erase.mp hq).1
      have hqp : q.Prime := (hL q hqL).1
      obtain ⟨hk, hj, heq⟩ := hkj q hqL
      by_cases hj1 : (kj q).2 = 1
      · left
        refine ⟨?_, hj1⟩
        by_contra hlt
        have hk4 : (kj q).1 ≤ 4 := by omega
        rw [hj1, pow_one] at heq
        interval_cases hkv : (kj q).1
        · omega
        · have : q = 27 := by omega
          subst this; exact absurd hqp (by decide)
        · have : q = 55 := by omega
          subst this; exact absurd hqp (by decide)
        · have : q = 111 := by omega
          subst this; exact absurd hqp (by decide)
      · right; omega
    have hterm_le : ∀ q ∈ L', 2 / ((q : ℚ) - 1) ≤ (49 / 24 : ℚ) * (1 / ((2 : ℚ) ^ (kj q).1 * (7 : ℚ) ^ (kj q).2)) := by
      intro q hq
      obtain ⟨hk, hj, heq⟩ := hkj q (hL'_sub hq)
      have hge98 : 98 ≤ 2 ^ (kj q).1 * 7 ^ (kj q).2 := by
        rcases hq_ge q hq with ⟨hk5, hj1⟩ | ⟨hk1, hj2⟩
        · rw [hj1, pow_one]
          have h32 : 32 ≤ 2 ^ (kj q).1 := by
            calc 32 = 2 ^ 5 := by norm_num
              _ ≤ 2 ^ (kj q).1 := Nat.pow_le_pow_right (by norm_num) hk5
          omega
        · have h2 : 2 ≤ 2 ^ (kj q).1 := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (kj q).1 := Nat.pow_le_pow_right (by norm_num) hk1
          have h49 : 49 ≤ 7 ^ (kj q).2 := by
            calc 49 = 7 ^ 2 := by norm_num
              _ ≤ 7 ^ (kj q).2 := Nat.pow_le_pow_right (by norm_num) hj2
          nlinarith
      have hq_rat : (q : ℚ) + 1 = (2 : ℚ) ^ (kj q).1 * (7 : ℚ) ^ (kj q).2 := by exact_mod_cast heq
      have h98 : (98 : ℚ) ≤ (2 : ℚ) ^ (kj q).1 * (7 : ℚ) ^ (kj q).2 := by exact_mod_cast hge98
      have hq1_pos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (kj q).1 * (7 : ℚ) ^ (kj q).2 := by positivity
      rw [mul_one_div, div_le_div_iff₀ hq1_pos hpow_pos]
      nlinarith
    have himg : L'.image kj ⊆
        (Finset.Ico 5 M ×ˢ Finset.Ico 1 2) ∪ (Finset.Ico 1 M ×ˢ Finset.Ico 2 M) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqL : q ∈ L := hL'_sub hq
      have hle_sup : max (kj q).1 (kj q).2 ≤ L.sup (fun x => max (kj x).1 (kj x).2) :=
        Finset.le_sup (f := fun x => max (kj x).1 (kj x).2) hqL
      have hkM : (kj q).1 < M := by dsimp [M]; omega
      have hjM : (kj q).2 < M := by dsimp [M]; omega
      rw [Finset.mem_union]
      rcases hq_ge q hq with ⟨hk5, hj1⟩ | ⟨hk1, hj2⟩
      · left
        exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hk5, hkM⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      · right
        exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hkM⟩, Finset.mem_Ico.mpr ⟨hj2, hjM⟩⟩
    have hsum_le : ∑ q ∈ L', (2 : ℚ) / ((q : ℚ) - 1) ≤ 77 / 1152 := by
      have h1 : ∑ q ∈ L', (2 : ℚ) / ((q : ℚ) - 1) ≤
          (49 / 24 : ℚ) * ∑ q ∈ L', (1 : ℚ) / ((2 : ℚ) ^ (kj q).1 * (7 : ℚ) ^ (kj q).2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_le
      have h2 : ∑ q ∈ L', (1 : ℚ) / ((2 : ℚ) ^ (kj q).1 * (7 : ℚ) ^ (kj q).2) =
          ∑ p ∈ L'.image kj, (1 : ℚ) / ((2 : ℚ) ^ p.1 * (7 : ℚ) ^ p.2) :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => (1 : ℚ) / ((2 : ℚ) ^ p.1 * (7 : ℚ) ^ p.2))
          (hkj_inj L' hL'_sub)).symm
      have h3 : ∑ p ∈ L'.image kj, (1 : ℚ) / ((2 : ℚ) ^ p.1 * (7 : ℚ) ^ p.2) ≤
          (∑ p ∈ Finset.Ico 5 M ×ˢ Finset.Ico 1 2, (1 : ℚ) / ((2 : ℚ) ^ p.1 * (7 : ℚ) ^ p.2)) +
          (∑ p ∈ Finset.Ico 1 M ×ˢ Finset.Ico 2 M, (1 : ℚ) / ((2 : ℚ) ^ p.1 * (7 : ℚ) ^ p.2)) := by
        have hdisj : Disjoint (Finset.Ico 5 M ×ˢ Finset.Ico 1 2) (Finset.Ico 1 M ×ˢ Finset.Ico 2 M) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hp1).2).2
          have h2 := (Finset.mem_Ico.mp (Finset.mem_product.mp hp2).2).1
          omega
        calc _ ≤ ∑ p ∈ (Finset.Ico 5 M ×ˢ Finset.Ico 1 2) ∪ (Finset.Ico 1 M ×ˢ Finset.Ico 2 M),
                (1 : ℚ) / ((2 : ℚ) ^ p.1 * (7 : ℚ) ^ p.2) :=
              Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
          _ = _ := Finset.sum_union hdisj
      have h4 : ∑ p ∈ Finset.Ico 5 M ×ˢ Finset.Ico 1 2, (1 : ℚ) / ((2 : ℚ) ^ p.1 * (7 : ℚ) ^ p.2) ≤ 1 / 112 := by
        rw [Finset.sum_product]
        have hIco12 : Finset.Ico 1 2 = {1} := by decide
        simp only [hIco12, Finset.sum_singleton, pow_one]
        have hrew : ∑ k ∈ Finset.Ico 5 M, (1 : ℚ) / ((2 : ℚ) ^ k * 7) =
            (1 / 7 : ℚ) * ∑ k ∈ Finset.Ico 5 M, (1 : ℚ) / (2 : ℚ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hrew]
        have hg := geom_sum_inv_pow_le 2 5 M (by norm_num)
        simp only [Nat.cast_ofNat] at hg
        have hnum : ((2 : ℚ) / ((2 : ℚ) - 1)) * (1 / (2 : ℚ) ^ 5) = 1 / 16 := by norm_num
        rw [hnum] at hg
        linarith
      have h5 : ∑ p ∈ Finset.Ico 1 M ×ˢ Finset.Ico 2 M, (1 : ℚ) / ((2 : ℚ) ^ p.1 * (7 : ℚ) ^ p.2) ≤ 1 / 42 := by
        have hg := sum_inv_pow_prod_le 7 1 2 M (by norm_num)
        simp only [Nat.cast_ofNat] at hg
        have hnum : ((2 : ℚ) / (2 : ℚ) ^ 1) * (((7 : ℚ) / ((7 : ℚ) - 1)) * (1 / (7 : ℚ) ^ 2)) = 1 / 42 := by
          norm_num
        rw [hnum] at hg
        exact hg
      linarith
    have hprod_L' : ∏ q ∈ L', (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1152 / 1075 := by
      rw [Finset.prod_congr rfl hterm]
      have hweier := prod_one_add_le_inv L' (fun q => 2 / ((q : ℚ) - 1))
        (fun q hq => by
          have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hL q (hL'_sub hq)).1.two_le
          have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
          positivity)
        (by linarith)
      have hinv : (1 - ∑ q ∈ L', (2 : ℚ) / ((q : ℚ) - 1))⁻¹ ≤ (1 - (77 / 1152 : ℚ))⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      have hnum : (1 - (77 / 1152 : ℚ))⁻¹ = 1152 / 1075 := by norm_num
      linarith
    have hcoeff : (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) = 50 / 49 := by norm_num
    rw [hcoeff]
    have hprod_le : ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (7 / 6) * (1152 / 1075) :=
      le_trans hsplit (mul_le_mul_of_nonneg_left hprod_L' (by norm_num))
    nlinarith
  · simp only [show (31 : ℕ) ≠ 7 by decide, ite_false]
    have hterm : ∀ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) = 1 + 2 / ((q : ℚ) - 1) := by
      intro q hq
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hL q hq).1.two_le
      have hden : ((q : ℚ) - 1) ≠ 0 := by linarith
      field_simp [hden]
      ring
    have hterm_le : ∀ q ∈ L, 2 / ((q : ℚ) - 1) ≤ (31 / 15 : ℚ) * (1 / ((2 : ℚ) ^ (kj q).1 * (31 : ℚ) ^ (kj q).2)) := by
      intro q hq
      obtain ⟨hk, hj, heq⟩ := hkj q hq
      have h2 : 2 ≤ 2 ^ (kj q).1 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (kj q).1 := Nat.pow_le_pow_right (by norm_num) hk
      have h31 : 31 ≤ 31 ^ (kj q).2 := by
        calc 31 = 31 ^ 1 := by norm_num
          _ ≤ 31 ^ (kj q).2 := Nat.pow_le_pow_right (by norm_num) hj
      have h62 : (62 : ℚ) ≤ (2 : ℚ) ^ (kj q).1 * (31 : ℚ) ^ (kj q).2 := by
        exact_mod_cast (show 62 ≤ 2 ^ (kj q).1 * 31 ^ (kj q).2 by nlinarith)
      have hq_rat : (q : ℚ) + 1 = (2 : ℚ) ^ (kj q).1 * (31 : ℚ) ^ (kj q).2 := by exact_mod_cast heq
      have hq1_pos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (kj q).1 * (31 : ℚ) ^ (kj q).2 := by positivity
      rw [mul_one_div, div_le_div_iff₀ hq1_pos hpow_pos]
      nlinarith
    have himg : L.image kj ⊆ Finset.Ico 1 M ×ˢ Finset.Ico 1 M := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hk, hj, _⟩ := hkj q hq
      have hle_sup : max (kj q).1 (kj q).2 ≤ L.sup (fun x => max (kj x).1 (kj x).2) :=
        Finset.le_sup (f := fun x => max (kj x).1 (kj x).2) hq
      exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hk, by dsimp [M]; omega⟩,
        Finset.mem_Ico.mpr ⟨hj, by dsimp [M]; omega⟩⟩
    have hsum_le : ∑ q ∈ L, (2 : ℚ) / ((q : ℚ) - 1) ≤ 31 / 450 := by
      have h1 : ∑ q ∈ L, (2 : ℚ) / ((q : ℚ) - 1) ≤
          (31 / 15 : ℚ) * ∑ q ∈ L, (1 : ℚ) / ((2 : ℚ) ^ (kj q).1 * (31 : ℚ) ^ (kj q).2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_le
      have h2 : ∑ q ∈ L, (1 : ℚ) / ((2 : ℚ) ^ (kj q).1 * (31 : ℚ) ^ (kj q).2) =
          ∑ p ∈ L.image kj, (1 : ℚ) / ((2 : ℚ) ^ p.1 * (31 : ℚ) ^ p.2) :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => (1 : ℚ) / ((2 : ℚ) ^ p.1 * (31 : ℚ) ^ p.2))
          (hkj_inj L (Finset.Subset.refl L))).symm
      have h3 : ∑ p ∈ L.image kj, (1 : ℚ) / ((2 : ℚ) ^ p.1 * (31 : ℚ) ^ p.2) ≤
          ∑ p ∈ Finset.Ico 1 M ×ˢ Finset.Ico 1 M, (1 : ℚ) / ((2 : ℚ) ^ p.1 * (31 : ℚ) ^ p.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      have h4 := sum_inv_pow_prod_le 31 1 1 M (by norm_num)
      simp only [Nat.cast_ofNat] at h4
      have hnum : ((2 : ℚ) / (2 : ℚ) ^ 1) * (((31 : ℚ) / ((31 : ℚ) - 1)) * (1 / (31 : ℚ) ^ 1)) = 1 / 30 := by
        norm_num
      rw [hnum] at h4
      linarith
    have hprod_L : ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 450 / 419 := by
      rw [Finset.prod_congr rfl hterm]
      have hweier := prod_one_add_le_inv L (fun q => 2 / ((q : ℚ) - 1))
        (fun q hq => by
          have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hL q hq).1.two_le
          have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
          positivity)
        (by linarith)
      have hinv : (1 - ∑ q ∈ L, (2 : ℚ) / ((q : ℚ) - 1))⁻¹ ≤ (1 - (31 / 450 : ℚ))⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      have hnum : (1 - (31 / 450 : ℚ))⁻¹ = 450 / 419 := by norm_num
      linarith
    have hcoeff : (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) = 962 / 961 := by norm_num
    rw [hcoeff]
    nlinarith

end Scratch41705H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.H1 := Scratch41705H1.h1
