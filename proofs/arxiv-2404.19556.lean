import OMAStatements.S_arxiv_2404_19556
import Mathlib

-- Colouring after Lemma 6 of arXiv:2404.19556 (sign parity plus dyadic band), order reversed.

open OMA.S_arxiv_2404_19556

namespace LOC2404

theorem two_band (r P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q)
    (h1 : r ≤ Real.logb 2 P) (h2 : r ≤ Real.logb 2 Q) : r + 1 ≤ Real.logb 2 (P + Q) := by
  rw [Real.le_logb_iff_rpow_le one_lt_two hP] at h1
  rw [Real.le_logb_iff_rpow_le one_lt_two hQ] at h2
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_add_one (by norm_num)]
  linarith

noncomputable def lev (u : ℝ) (m : ℝ) : ℝ := Real.logb 2 (|u| / m)

noncomputable def col (u m : ℝ) : ℕ :=
  if 0 < u then 2 * ⌊(lev u m + 1) / 2⌋₊ else 2 * ⌊lev u m / 2⌋₊ + 1

theorem lev_nonneg (u m : ℝ) (hm : 0 < m) (h : m ≤ |u|) : 0 ≤ lev u m := by
  unfold lev
  apply Real.logb_nonneg one_lt_two
  rw [le_div_iff₀ hm]; linarith

theorem key (a b z m : ℝ) (hm : 0 < m) (ha : m ≤ |a|) (hb : m ≤ |b|) (hz : m ≤ |z|)
    (hsum : a + b + z = 0) (hc : col a m = col b m) : col a m < col z m := by
  have hpa : 0 < |a| / m := div_pos (by linarith) hm
  have hpb : 0 < |b| / m := div_pos (by linarith) hm
  have la := lev_nonneg a m hm ha
  have lb := lev_nonneg b m hm hb
  have lz := lev_nonneg z m hm hz
  unfold col at hc ⊢
  by_cases a0 : 0 < a <;> by_cases b0 : 0 < b <;> simp only [a0, b0, if_true, if_false] at hc ⊢
  · -- both positive
    have z0 : ¬ 0 < z := by linarith
    simp only [z0, if_false]
    set ℓ := ⌊(lev a m + 1) / 2⌋₊ with hℓ
    have hℓb : ⌊(lev b m + 1) / 2⌋₊ = ℓ := by omega
    have h1 : (ℓ : ℝ) ≤ (lev a m + 1) / 2 := Nat.floor_le (by linarith)
    have h2 : (ℓ : ℝ) ≤ (lev b m + 1) / 2 := by rw [← hℓb]; exact Nat.floor_le (by linarith)
    have habs : |z| / m = |a| / m + |b| / m := by
      rw [← add_div]; congr 1
      rw [abs_of_pos a0, abs_of_pos b0, show z = -(a + b) by linarith, abs_neg,
        abs_of_pos (by linarith)]
    have hz2 : 2 * (ℓ : ℝ) - 1 + 1 ≤ lev z m := by
      unfold lev; rw [habs]
      apply two_band _ _ _ hpa hpb <;> [unfold lev at h1; unfold lev at h2] <;> linarith
    have : ℓ ≤ ⌊lev z m / 2⌋₊ := Nat.le_floor (by linarith)
    omega
  · omega
  · omega
  · -- both negative
    have a1 : a < 0 := lt_of_le_of_ne (not_lt.mp a0) (fun h => by rw [h] at ha; simp at ha; linarith)
    have b1 : b < 0 := lt_of_le_of_ne (not_lt.mp b0) (fun h => by rw [h] at hb; simp at hb; linarith)
    have z0 : 0 < z := by linarith
    simp only [z0, if_true]
    set ℓ := ⌊lev a m / 2⌋₊ with hℓ
    have hℓb : ⌊lev b m / 2⌋₊ = ℓ := by omega
    have h1 : (ℓ : ℝ) ≤ lev a m / 2 := Nat.floor_le (by linarith)
    have h2 : (ℓ : ℝ) ≤ lev b m / 2 := by rw [← hℓb]; exact Nat.floor_le (by linarith)
    have habs : |z| / m = |a| / m + |b| / m := by
      rw [← add_div]; congr 1
      rw [abs_of_neg a1, abs_of_neg b1, abs_of_pos z0]; linarith
    have hz2 : 2 * (ℓ : ℝ) + 1 ≤ lev z m := by
      unfold lev; rw [habs]
      apply two_band _ _ _ hpa hpb <;> [unfold lev at h1; unfold lev at h2] <;> linarith
    have : ℓ + 1 ≤ ⌊(lev z m + 1) / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega

theorem col_le (u m M : ℝ) (hm : 0 < m) (h1 : m ≤ |u|) (h2 : |u| ≤ M) :
    (col u m : ℝ) ≤ 1 + Real.logb 2 (M / m) := by
  have l0 := lev_nonneg u m hm h1
  have hl : lev u m ≤ Real.logb 2 (M / m) := by
    unfold lev
    apply Real.logb_le_logb_of_le one_lt_two (div_pos (by linarith) hm)
    exact div_le_div_of_nonneg_right h2 hm.le
  unfold col
  split_ifs
  · have : (⌊(lev u m + 1) / 2⌋₊ : ℝ) ≤ (lev u m + 1) / 2 := Nat.floor_le (by linarith)
    push_cast; linarith
  · have : (⌊lev u m / 2⌋₊ : ℝ) ≤ lev u m / 2 := Nat.floor_le (by linarith)
    push_cast; linarith

end LOC2404

open LOC2404 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_19556.main := by
  classical
  intro V E u m M hcard hsum hm hb
  refine ⟨fun x => col (u x) m, fun x => col_le (u x) m M hm (hb x).1 (hb x).2, ?_⟩
  intro e he
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hcard e he)
  have hs := hsum _ he
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at hs
  have k1 : col (u a) m = col (u b) m → col (u a) m < col (u c) m :=
    key _ _ _ m hm (hb a).1 (hb b).1 (hb c).1 (by linarith)
  have k2 : col (u a) m = col (u c) m → col (u a) m < col (u b) m :=
    key _ _ _ m hm (hb a).1 (hb c).1 (hb b).1 (by linarith)
  have k3 : col (u b) m = col (u c) m → col (u b) m < col (u a) m :=
    key _ _ _ m hm (hb b).1 (hb c).1 (hb a).1 (by linarith)
  by_cases h1 : col (u b) m < col (u a) m ∧ col (u c) m < col (u a) m
  · refine ⟨a, by simp, fun y hy hya => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact absurd rfl hya
    · exact h1.1
    · exact h1.2
  by_cases h2 : col (u a) m < col (u b) m ∧ col (u c) m < col (u b) m
  · refine ⟨b, by simp, fun y hy hyb => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact h2.1
    · exact absurd rfl hyb
    · exact h2.2
  by_cases h3 : col (u a) m < col (u c) m ∧ col (u b) m < col (u c) m
  · refine ⟨c, by simp, fun y hy hyc => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact h3.1
    · exact h3.2
    · exact absurd rfl hyc
  exfalso
  omega
