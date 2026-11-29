import OMAStatements.S_oeis_a223578
import Mathlib

open OMA.S_oeis_a223578
open scoped Classical

namespace OMA.Proof_oeis_a223578

private noncomputable def c (m : ℕ) : ℝ := Real.cot (Real.pi / (2 * (m : ℝ)))

private noncomputable def g (m : ℕ) : ℤ := -f (-(m : ℤ))

private lemma cot_neg_real (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

private lemma f_neg_nat (m : ℕ) : f (-(m : ℤ)) = ⌊-c m⌋ := by
  unfold f c
  congr 1
  have h : Real.pi / (2 * ((-(m : ℤ) : ℤ) : ℝ)) = -(Real.pi / (2 * (m : ℝ))) := by
    push_cast
    ring
  rw [h, cot_neg_real]

private lemma g_eq_ceil (m : ℕ) : g m = ⌈c m⌉ := by
  unfold g
  rw [f_neg_nat, Int.floor_neg, neg_neg]

private lemma c_one : c 1 = 0 := by
  unfold c
  have h : Real.pi / (2 * ((1 : ℕ) : ℝ)) = Real.pi / 2 := by push_cast; ring
  rw [h, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]

private lemma c_two : c 2 = 1 := by
  unfold c
  have h : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by push_cast; ring
  rw [h, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]

private lemma g_one : g 1 = 0 := by
  rw [g_eq_ceil, c_one]
  norm_num

private lemma g_two : g 2 = 1 := by
  rw [g_eq_ceil, c_two]
  norm_num

private lemma sin_lower_small {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 4) :
    (89 / 100 : ℝ) * x < Real.sin x := by
  have hpi4 : Real.pi / 4 < 4 / 5 := by
    have := Real.pi_lt_d2
    linarith
  have hsin := Real.sin_gt_sub_cube hx0
  have hx2 : x ^ 2 < 16 / 25 := by nlinarith
  have hmul : x ^ 3 / 6 < (11 / 100 : ℝ) * x := by
    have : x ^ 2 / 6 < 11 / 100 := by linarith
    nlinarith
  linarith

private lemma cot_step_id {m : ℕ} (hm : 2 ≤ m) :
    c (m + 1) - c m =
      Real.sin (Real.pi / (2 * (m : ℝ) * ((m : ℝ) + 1))) /
        (Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) * Real.sin (Real.pi / (2 * (m : ℝ)))) := by
  unfold c
  push_cast
  set A : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
  set B : ℝ := Real.pi / (2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hA_lt : A < Real.pi := by
    dsimp only [A]
    rw [div_lt_iff₀ (by positivity)]
    have := Real.pi_pos
    nlinarith
  have hB_lt : B < Real.pi := by
    dsimp only [B]
    rw [div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have := Real.pi_pos
    nlinarith
  have hsA : Real.sin A ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hA_pos hA_lt)
  have hsB : Real.sin B ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hB_pos hB_lt)
  have hBA : B - A = Real.pi / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
    dsimp only [A, B]
    field_simp
    ring
  rw [← hBA, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
  field_simp [hsA, hsB]

private lemma cot_step_bounds {m : ℕ} (hm : 2 ≤ m) :
    (3 / 5 : ℝ) < c (m + 1) - c m ∧ c (m + 1) - c m < 1 := by
  rw [cot_step_id hm]
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  set A : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
  set B : ℝ := Real.pi / (2 * (m : ℝ))
  set D : ℝ := Real.pi / (2 * (m : ℝ) * ((m : ℝ) + 1))
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hD_pos : 0 < D := by positivity
  have hA_le : A ≤ Real.pi / 4 := by
    dsimp only [A]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hB_le : B ≤ Real.pi / 4 := by
    dsimp only [B]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hD_le : D ≤ Real.pi / 4 := by
    dsimp only [D]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (4 : ℝ) ≤ 2 * (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
    nlinarith
  have hsA_lo : (89 / 100 : ℝ) * A < Real.sin A := sin_lower_small hA_pos hA_le
  have hsB_lo : (89 / 100 : ℝ) * B < Real.sin B := sin_lower_small hB_pos hB_le
  have hsA_hi : Real.sin A ≤ A := Real.sin_le (le_of_lt hA_pos)
  have hsB_hi : Real.sin B ≤ B := Real.sin_le (le_of_lt hB_pos)
  have hsD_hi : Real.sin D ≤ D := Real.sin_le (le_of_lt hD_pos)
  have hD_le_small : D ≤ 1 / 2 := by
    dsimp only [D]
    rw [div_le_iff₀ (by positivity)]
    have h12 : (12 : ℝ) ≤ 2 * (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
    nlinarith
  have hsD_lo : (95 / 100 : ℝ) * D < Real.sin D := by
    have hs := Real.sin_gt_sub_cube hD_pos
    have hD2 : D ^ 2 ≤ 1 / 4 := by nlinarith
    have : D ^ 3 / 6 < (5 / 100 : ℝ) * D := by nlinarith
    linarith
  have hsA_pos : 0 < Real.sin A := by linarith
  have hsB_pos : 0 < Real.sin B := by linarith
  have hden_pos : 0 < Real.sin A * Real.sin B := mul_pos hsA_pos hsB_pos
  have hpos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by positivity
  have hAB : A * B = (Real.pi ^ 2 / 4) / ((m : ℝ) * ((m : ℝ) + 1)) := by
    dsimp only [A, B]
    field_simp
    norm_num
  have hD_eq : D = (Real.pi / 2) / ((m : ℝ) * ((m : ℝ) + 1)) := by
    dsimp only [D]
    field_simp
  constructor
  · rw [lt_div_iff₀ hden_pos]
    have h1 : Real.sin A * Real.sin B ≤ A * B :=
      mul_le_mul hsA_hi hsB_hi (le_of_lt hsB_pos) (le_of_lt hA_pos)
    have h2 : (3 / 5 : ℝ) * (A * B) < (95 / 100 : ℝ) * D := by
      have hL : (3 / 5 : ℝ) * (A * B) = ((3 / 5 : ℝ) * (Real.pi ^ 2 / 4)) / ((m : ℝ) * ((m : ℝ) + 1)) := by
        rw [hAB]; ring
      have hR : (95 / 100 : ℝ) * D = ((95 / 100 : ℝ) * (Real.pi / 2)) / ((m : ℝ) * ((m : ℝ) + 1)) := by
        rw [hD_eq]; ring
      rw [hL, hR]
      apply div_lt_div_of_pos_right _ hpos
      nlinarith
    linarith
  · rw [div_lt_one hden_pos]
    have h1 : ((89 / 100 : ℝ) * A) * ((89 / 100 : ℝ) * B) < Real.sin A * Real.sin B :=
      mul_lt_mul'' hsA_lo hsB_lo (by positivity) (by positivity)
    have h2 : D < ((89 / 100 : ℝ) * A) * ((89 / 100 : ℝ) * B) := by
      have hR : ((89 / 100 : ℝ) * A) * ((89 / 100 : ℝ) * B) =
          ((89 / 100 : ℝ) * (89 / 100 : ℝ) * (Real.pi ^ 2 / 4)) / ((m : ℝ) * ((m : ℝ) + 1)) := by
        calc ((89 / 100 : ℝ) * A) * ((89 / 100 : ℝ) * B)
            = (89 / 100 : ℝ) * (89 / 100 : ℝ) * (A * B) := by ring
          _ = _ := by rw [hAB, mul_div_assoc]
      rw [hD_eq, hR]
      apply div_lt_div_of_pos_right _ hpos
      nlinarith
    linarith

private lemma c_step_lower {m : ℕ} (hm : 1 ≤ m) : (3 / 5 : ℝ) < c (m + 1) - c m := by
  by_cases h1 : m = 1
  · subst h1; rw [c_one, c_two]; norm_num
  · exact (cot_step_bounds (by omega)).1

private lemma c_step_upper {m : ℕ} (hm : 1 ≤ m) : c (m + 1) - c m ≤ 1 := by
  by_cases h1 : m = 1
  · subst h1; rw [c_one, c_two]; norm_num
  · exact le_of_lt (cot_step_bounds (by omega)).2

private lemma g_mono_step {m : ℕ} (hm : 1 ≤ m) : g m ≤ g (m + 1) := by
  rw [g_eq_ceil, g_eq_ceil]
  apply Int.ceil_le_ceil
  linarith [c_step_lower hm]

private lemma g_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
  induction hab with
  | refl => exact le_rfl
  | @step k hak ih => exact ih.trans (g_mono_step (le_trans ha hak))

private lemma g_step_le_one {m : ℕ} (hm : 1 ≤ m) : g (m + 1) ≤ g m + 1 := by
  rw [g_eq_ceil, g_eq_ceil]
  have h1 : c (m + 1) ≤ c m + (1 : ℤ) := by
    push_cast
    linarith [c_step_upper hm]
  calc ⌈c (m + 1)⌉ ≤ ⌈c m + (1 : ℤ)⌉ := Int.ceil_le_ceil h1
    _ = ⌈c m⌉ + 1 := Int.ceil_add_intCast (c m) 1

private lemma g_step_two_gt {m : ℕ} (hm : 1 ≤ m) : g m + 1 ≤ g (m + 2) := by
  rw [g_eq_ceil, g_eq_ceil]
  have h1 := c_step_lower hm
  have h2 := c_step_lower (show 1 ≤ m + 1 by omega)
  have h3 : c m + (1 : ℤ) ≤ c (m + 2) := by
    push_cast
    linarith
  calc ⌈c m⌉ + 1 = ⌈c m + (1 : ℤ)⌉ := (Int.ceil_add_intCast (c m) 1).symm
    _ ≤ ⌈c (m + 2)⌉ := Int.ceil_le_ceil h3

private lemma g_step_five_ge_three {m : ℕ} (hm : 1 ≤ m) : g m + 3 ≤ g (m + 5) := by
  rw [g_eq_ceil, g_eq_ceil]
  have h1 := c_step_lower hm
  have h2 := c_step_lower (show 1 ≤ m + 1 by omega)
  have h3 := c_step_lower (show 1 ≤ m + 2 by omega)
  have h4 := c_step_lower (show 1 ≤ m + 3 by omega)
  have h5 := c_step_lower (show 1 ≤ m + 4 by omega)
  have hsum : c m + (3 : ℤ) ≤ c (m + 5) := by
    push_cast
    linarith
  calc ⌈c m⌉ + 3 = ⌈c m + (3 : ℤ)⌉ := (Int.ceil_add_intCast (c m) 3).symm
    _ ≤ ⌈c (m + 5)⌉ := Int.ceil_le_ceil hsum

private lemma g_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) : 1 ≤ g m := by
  calc (1 : ℤ) = g 2 := g_two.symm
    _ ≤ g m := g_mono (by omega) hm

private lemma g_surj (k : ℕ) (hk : 1 ≤ k) : ∃ m : ℕ, 2 ≤ m ∧ g m = (k : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨2, le_rfl, g_two⟩
  | succ k hk ih =>
    obtain ⟨m, hm2, hgm⟩ := ih
    have h2 : g m + 1 ≤ g (m + 2) := g_step_two_gt (by omega)
    have h1 : g m ≤ g (m + 1) := g_mono_step (by omega)
    have h1u : g (m + 1) ≤ g m + 1 := g_step_le_one (by omega)
    have h2u : g (m + 2) ≤ g (m + 1) + 1 := g_step_le_one (by omega)
    by_cases heq : g (m + 1) = (k : ℤ) + 1
    · exact ⟨m + 1, by omega, by push_cast; exact heq⟩
    · have hm1 : g (m + 1) = (k : ℤ) := by omega
      exact ⟨m + 2, by omega, by push_cast; omega⟩

private noncomputable def L (k : ℕ) : ℕ :=
  if h : 1 ≤ k then Nat.find (g_surj k h) else 0

private lemma L_spec {k : ℕ} (hk : 1 ≤ k) : 2 ≤ L k ∧ g (L k) = (k : ℤ) := by
  unfold L
  rw [dif_pos hk]
  exact Nat.find_spec (g_surj k hk)

private lemma L_min {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hgm : g m = (k : ℤ)) : L k ≤ m := by
  unfold L
  rw [dif_pos hk]
  exact Nat.find_min' (g_surj k hk) ⟨hm, hgm⟩

private lemma L_one : L 1 = 2 := by
  have h1 := L_spec (show 1 ≤ 1 by omega)
  have h2 := L_min (show 1 ≤ 1 by omega) le_rfl g_two
  omega

private lemma g_lt_of_lt_L {k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hml : m < L k) :
    g m < (k : ℤ) := by
  by_cases hm2 : 2 ≤ m
  · have hle : g m ≤ g (L k) := g_mono (by omega) (le_of_lt hml)
    rw [(L_spec hk).2] at hle
    by_contra hge
    have heq : g m = (k : ℤ) := by omega
    have := L_min hk hm2 heq
    omega
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    rw [g_one]
    omega

private lemma g_pred_L {k : ℕ} (hk : 1 ≤ k) : g (L k - 1) < (k : ℤ) := by
  have h2 := (L_spec hk).1
  exact g_lt_of_lt_L hk (by omega) (by omega)

private lemma g_hit_iff {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    g m = (k : ℤ) ↔ m = L k ∨ (m = L k + 1 ∧ g (L k + 1) = (k : ℤ)) := by
  have hspec := L_spec hk
  constructor
  · intro hgm
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      subst this
      rw [g_one] at hgm
      omega
    have hge : L k ≤ m := L_min hk hm2 hgm
    have hlt2 : m < L k + 2 := by
      by_contra hge2
      have := g_step_two_gt (show 1 ≤ L k by omega)
      have := g_mono (show 1 ≤ L k + 2 by omega) (show L k + 2 ≤ m by omega)
      omega
    by_cases h0 : m = L k
    · exact Or.inl h0
    · have h1 : m = L k + 1 := by omega
      exact Or.inr ⟨h1, h1 ▸ hgm⟩
  · rintro (rfl | ⟨rfl, h⟩)
    · exact hspec.2
    · exact h

private lemma inA223577_iff_g_succ {k : ℕ} (hk : 1 ≤ k) :
    InA223577 k ↔ g (L k + 1) = (k : ℤ) + 1 := by
  have hspec := L_spec hk
  have hmono := g_mono_step (show 1 ≤ L k by omega)
  have hup := g_step_le_one (show 1 ≤ L k by omega)
  constructor
  · rintro ⟨_, m₀, ⟨hm₀_neg, hfm₀⟩, huniq⟩
    have hm_lk : -(L k : ℤ) = m₀ := huniq (-(L k : ℤ)) ⟨by omega, by
      have : -f (-(L k : ℤ)) = (k : ℤ) := hspec.2
      omega⟩
    by_contra hne
    have hsame : g (L k + 1) = (k : ℤ) := by omega
    have hm_lk1 : -((L k + 1 : ℕ) : ℤ) = m₀ := huniq (-((L k + 1 : ℕ) : ℤ)) ⟨by omega, by
      have : -f (-((L k + 1 : ℕ) : ℤ)) = (k : ℤ) := hsame
      omega⟩
    omega
  · intro hsucc
    refine ⟨by omega, -(L k : ℤ), ⟨by omega, by
      have : -f (-(L k : ℤ)) = (k : ℤ) := hspec.2
      omega⟩, ?_⟩
    intro z ⟨hz_neg, hfz⟩
    set m : ℕ := (-z).toNat
    have hzm : z = -(m : ℤ) := by omega
    have hm1 : 1 ≤ m := by omega
    have hgm : g m = (k : ℤ) := by
      unfold g
      rw [← hzm, hfz]
      ring
    rcases (g_hit_iff hk hm1).mp hgm with hm_eq | ⟨_, hbad⟩
    · rw [hzm, hm_eq]
    · omega

private lemma L_succ_of_in {k : ℕ} (hk : 1 ≤ k) (h : InA223577 k) :
    L (k + 1) = L k + 1 := by
  have hs := (inA223577_iff_g_succ hk).mp h
  have hspec := L_spec hk
  have hspec1 := L_spec (show 1 ≤ k + 1 by omega)
  have hle : L (k + 1) ≤ L k + 1 := L_min (by omega) (by omega) (by push_cast; exact hs)
  have hgt : L k < L (k + 1) := by
    by_contra hge
    have := g_mono (show 1 ≤ L (k + 1) by omega) (show L (k + 1) ≤ L k by omega)
    omega
  omega

private lemma L_succ_of_not_in {k : ℕ} (hk : 1 ≤ k) (h : ¬ InA223577 k) :
    L (k + 1) = L k + 2 := by
  have hspec := L_spec hk
  have hmono := g_mono_step (show 1 ≤ L k by omega)
  have hup := g_step_le_one (show 1 ≤ L k by omega)
  have hns : g (L k + 1) ≠ (k : ℤ) + 1 := mt (inA223577_iff_g_succ hk).mpr h
  have hsame : g (L k + 1) = (k : ℤ) := by omega
  have h2lo := g_step_two_gt (show 1 ≤ L k by omega)
  have h2hi : g (L k + 2) ≤ g (L k + 1) + 1 := by
    simpa [Nat.add_assoc] using g_step_le_one (show 1 ≤ L k + 1 by omega)
  have h2eq : g (L k + 2) = ((k + 1 : ℕ) : ℤ) := by push_cast; omega
  have hle : L (k + 1) ≤ L k + 2 := L_min (by omega) (by omega) h2eq
  have hgt : L k + 1 < L (k + 1) := by
    by_contra hge
    have hsp := (L_spec (show 1 ≤ k + 1 by omega))
    have := g_mono (show 1 ≤ L (k + 1) by omega) (show L (k + 1) ≤ L k + 1 by omega)
    omega
  omega

private lemma L_strictMono_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : L a < L b := by
  induction b, hab using Nat.le_induction with
  | base =>
    by_cases h : InA223577 a
    · rw [L_succ_of_in ha h]; omega
    · rw [L_succ_of_not_in ha h]; omega
  | succ b hab ih =>
    have hb : 1 ≤ b := by omega
    by_cases h : InA223577 b
    · rw [L_succ_of_in hb h]; omega
    · rw [L_succ_of_not_in hb h]; omega

private lemma L_plus_count (k : ℕ) (hk : 1 ≤ k) :
    L k + Nat.count InA223577 k = 2 * k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [L_one]
    have h0 : ¬ InA223577 0 := fun h => by have := h.1; omega
    rw [Nat.count_succ, if_neg h0, Nat.count_zero]
  | succ k hk ih =>
    rw [Nat.count_succ]
    by_cases h : InA223577 k
    · rw [if_pos h, L_succ_of_in hk h]
      omega
    · rw [if_neg h, L_succ_of_not_in hk h]
      omega

private lemma inA223578_iff (m : ℕ) :
    InA223578 m ↔ ∃ k : ℕ, InA223577 k ∧ m = L k := by
  constructor
  · intro hm
    rcases hm with ⟨hm2, hlt1, hlt2⟩
    have hg1 : g m < g (m + 1) := by
      unfold g
      have h1 : (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1] at hlt1
      omega
    have hg0 : g (m - 1) < g m := by
      unfold g
      have h2 : (-(m : ℤ) + 1) = -((m - 1 : ℕ) : ℤ) := by omega
      rw [h2] at hlt2
      omega
    have hgpos : 1 ≤ g m := g_pos_of_two_le hm2
    set k : ℕ := (g m).toNat
    have hk1 : 1 ≤ k := by omega
    have hgk : g m = (k : ℤ) := by omega
    have hml : m = L k := by
      have hge : L k ≤ m := L_min hk1 hm2 hgk
      have hL2 : 2 ≤ L k := (L_spec hk1).1
      by_contra hne
      have hlt : L k ≤ m - 1 := by omega
      have hmono := g_mono (show 1 ≤ L k by omega) hlt
      rw [(L_spec hk1).2] at hmono
      omega
    refine ⟨k, ?_, hml⟩
    rw [inA223577_iff_g_succ hk1, ← hml]
    have hup := g_step_le_one (show 1 ≤ m by omega)
    rw [hgk] at hg1 hup
    omega
  · rintro ⟨k, hk_in, rfl⟩
    have hk1 : 1 ≤ k := hk_in.1
    have hspec := L_spec hk1
    have hpred := g_pred_L hk1
    have hsucc := (inA223577_iff_g_succ hk1).mp hk_in
    refine ⟨hspec.1, ?_, ?_⟩
    · unfold g at hspec hsucc
      have h1 : (-(L k : ℤ) - 1) = -((L k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1]
      omega
    · unfold g at hspec hpred
      have h2 : (-(L k : ℤ) + 1) = -((L k - 1 : ℕ) : ℤ) := by omega
      rw [h2]
      omega

private lemma infinite_inA223577 : Set.Infinite {k : ℕ | InA223577 k} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  set k0 : ℕ := max N 1 + 1
  have hk0 : 1 ≤ k0 := by omega
  by_contra hall
  push Not at hall
  have hnot0 : ¬ InA223577 k0 := fun h => by have := hall k0 h; omega
  have hnot1 : ¬ InA223577 (k0 + 1) := fun h => by have := hall (k0 + 1) h; omega
  have hnot2 : ¬ InA223577 (k0 + 2) := fun h => by have := hall (k0 + 2) h; omega
  have hL1 : L (k0 + 1) = L k0 + 2 := L_succ_of_not_in hk0 hnot0
  have hL2 : L (k0 + 2) = L k0 + 4 := by rw [L_succ_of_not_in (by omega) hnot1, hL1]
  have hL3 : L (k0 + 3) = L k0 + 6 := by rw [L_succ_of_not_in (by omega) hnot2, hL2]
  have hLk0 : 2 ≤ L k0 := (L_spec hk0).1
  have hstep5 := g_step_five_ge_three (show 1 ≤ L k0 by omega)
  have hsp0 : g (L k0) = (k0 : ℤ) := (L_spec hk0).2
  have hlt : g (L k0 + 5) < ((k0 + 3 : ℕ) : ℤ) :=
    g_lt_of_lt_L (show 1 ≤ k0 + 3 by omega) (by omega) (by rw [hL3]; omega)
  push_cast at hlt
  omega

private lemma infinite_inA223578 : Set.Infinite {m : ℕ | InA223578 m} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨k, hk_in, hk_gt⟩ := Set.infinite_iff_exists_gt.mp infinite_inA223577 (N + 1)
  have hk1 : 1 ≤ k := hk_in.1
  refine ⟨L k, (inA223578_iff (L k)).mpr ⟨k, hk_in, rfl⟩, ?_⟩
  have hcnt := L_plus_count k hk1
  have hle : Nat.count InA223577 k ≤ k := Nat.count_le InA223577
  omega

private lemma count_inA223578_L {k : ℕ} (hk : 1 ≤ k) :
    Nat.count InA223578 (L k) = Nat.count InA223577 k := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun m _ => (g m).toNat) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    obtain ⟨hmlt, hm_in⟩ := hm
    obtain ⟨j, hj_in, rfl⟩ := (inA223578_iff m).mp hm_in
    have hj1 : 1 ≤ j := hj_in.1
    have hgj : (g (L j)).toNat = j := by rw [(L_spec hj1).2]; omega
    rw [hgj]
    refine ⟨?_, hj_in⟩
    by_contra hge
    have hle : k ≤ j := by omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := L_strictMono_pos hk hlt; omega
  · intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2
    obtain ⟨j1, hj1, rfl⟩ := (inA223578_iff m1).mp hm1.2
    obtain ⟨j2, hj2, rfl⟩ := (inA223578_iff m2).mp hm2.2
    have h1 : (g (L j1)).toNat = j1 := by rw [(L_spec hj1.1).2]; omega
    have h2 : (g (L j2)).toNat = j2 := by rw [(L_spec hj2.1).2]; omega
    rw [h1, h2] at heq
    rw [heq]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjlt, hj_in⟩ := hj
    refine ⟨L j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨L_strictMono_pos hj_in.1 hjlt, (inA223578_iff (L j)).mpr ⟨j, hj_in, rfl⟩⟩
    · rw [(L_spec hj_in.1).2]; omega

private lemma nth_inA223578_eq_L_nth (i : ℕ) :
    Nat.nth InA223578 i = L (Nat.nth InA223577 i) := by
  set k := Nat.nth InA223577 i
  have hk_in : InA223577 k := Nat.nth_mem_of_infinite infinite_inA223577 i
  have hL_in : InA223578 (L k) := (inA223578_iff (L k)).mpr ⟨k, hk_in, rfl⟩
  have hcnt : Nat.count InA223578 (L k) = i := by
    rw [count_inA223578_L hk_in.1]
    exact Nat.count_nth_of_infinite infinite_inA223577 i
  rw [← hcnt]
  exact Nat.nth_count hL_in

end OMA.Proof_oeis_a223578

theorem OMA.solution : type_of% @OMA.S_oeis_a223578.main := by
  intro n hn
  unfold A223578 A223577
  set k := Nat.nth InA223577 (n - 1)
  have hk_in : InA223577 k :=
    Nat.nth_mem_of_infinite OMA.Proof_oeis_a223578.infinite_inA223577 (n - 1)
  have hnth : Nat.nth InA223578 (n - 1) = OMA.Proof_oeis_a223578.L k :=
    OMA.Proof_oeis_a223578.nth_inA223578_eq_L_nth (n - 1)
  have hcnt : Nat.count InA223577 k = n - 1 :=
    Nat.count_nth_of_infinite OMA.Proof_oeis_a223578.infinite_inA223577 (n - 1)
  have hsum := OMA.Proof_oeis_a223578.L_plus_count k hk_in.1
  rw [hcnt] at hsum
  rw [hnth]
  omega
