import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
open Real Set
open scoped BigOperators

namespace OMA.S14T
open Finset

lemma thr {ι : Type} (s : Finset ι) (c : ι → ℝ) (C : ℝ) (hC : 0 < C) :
    ∀ (k : ℕ) (γ : ι → ℝ) (M : ℝ), (s.filter (fun j => 0 < γ j)).card ≤ k → 0 < M →
      (∀ j ∈ s, 0 ≤ γ j ∧ γ j ≤ M) → C * M ≤ ∑ j ∈ s, c j * γ j →
      ∃ t, 0 < t ∧ t ≤ M ∧ C ≤ ∑ j ∈ s, (if t ≤ γ j then c j else 0) := by
  classical
  intro k
  induction k with
  | zero =>
    intro γ M hk hM hγ hsum
    exfalso
    have hz : ∀ j ∈ s, γ j = 0 := by
      intro j hj
      by_contra hne
      have hpos : 0 < γ j := lt_of_le_of_ne (hγ j hj).1 (Ne.symm hne)
      have hmem : j ∈ s.filter (fun j => 0 < γ j) := Finset.mem_filter.mpr ⟨hj, hpos⟩
      have := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    have h0 : ∑ j ∈ s, c j * γ j = 0 := Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
    rw [h0] at hsum
    nlinarith
  | succ k ih =>
    intro γ M hk hM hγ hsum
    by_cases hT : (s.filter (fun j => 0 < γ j)).Nonempty
    · obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (s.filter (fun j => 0 < γ j)) γ hT
      obtain ⟨hj0s, hj0pos⟩ := Finset.mem_filter.mp hj0
      set v := γ j0 with hv
      have hvM : v ≤ M := (hγ j0 hj0s).2
      have hcase : ∀ j ∈ s, γ j = 0 ∨ v ≤ γ j := by
        intro j hj
        by_cases hp : 0 < γ j
        · exact Or.inr (hmin j (Finset.mem_filter.mpr ⟨hj, hp⟩))
        · exact Or.inl (le_antisymm (not_lt.mp hp) (hγ j hj).1)
      by_cases hS : C ≤ ∑ j ∈ s, (if v ≤ γ j then c j else 0)
      · exact ⟨v, hj0pos, hvM, hS⟩
      · have hS' : (∑ j ∈ s, (if v ≤ γ j then c j else 0)) < C := not_le.mp hS
        have hdecomp : ∑ j ∈ s, c j * γ j
            = ∑ j ∈ s, c j * max (γ j - v) 0 + v * ∑ j ∈ s, (if v ≤ γ j then c j else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          rcases hcase j hj with h0 | hge
          · have hlt : ¬ v ≤ γ j := by rw [h0]; exact not_le.mpr hj0pos
            have hm : max (γ j - v) 0 = 0 := max_eq_right (by rw [h0]; linarith)
            rw [if_neg hlt, hm, h0]
            ring
          · have hm : max (γ j - v) 0 = γ j - v := max_eq_left (by linarith)
            rw [if_pos hge, hm]
            ring
        have hvS : v * (∑ j ∈ s, (if v ≤ γ j then c j else 0)) < v * C := mul_lt_mul_of_pos_left hS' hj0pos
        have hsum' : C * (M - v) < ∑ j ∈ s, c j * max (γ j - v) 0 := by
          have := hsum
          rw [hdecomp] at this
          nlinarith
        have hM' : 0 < M - v := by
          by_contra hle
          have hMv : M = v := le_antisymm (by linarith) hvM
          have hz : ∑ j ∈ s, c j * max (γ j - v) 0 = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have : max (γ j - v) 0 = 0 := max_eq_right (by linarith [(hγ j hj).2])
            rw [this, mul_zero]
          rw [hz, hMv, sub_self, mul_zero] at hsum'
          exact lt_irrefl _ hsum'
        have hcard : (s.filter (fun j => 0 < max (γ j - v) 0)).card ≤ k := by
          have hsub : s.filter (fun j => 0 < max (γ j - v) 0) ⊂ s.filter (fun j => 0 < γ j) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro j hj
              obtain ⟨hjs, hjp⟩ := Finset.mem_filter.mp hj
              refine Finset.mem_filter.mpr ⟨hjs, ?_⟩
              rcases lt_max_iff.mp hjp with h | h
              · linarith
              · exact absurd h (lt_irrefl _)
            · intro heq
              have : j0 ∈ s.filter (fun j => 0 < max (γ j - v) 0) := by rw [heq]; exact hj0
              have hp := (Finset.mem_filter.mp this).2
              rw [← hv, sub_self, max_self] at hp
              exact lt_irrefl _ hp
          have := Finset.card_lt_card hsub
          omega
        obtain ⟨t', ht'0, ht'M, ht'⟩ := ih (fun j => max (γ j - v) 0) (M - v) hcard hM'
          (fun j hj => ⟨le_max_right _ _, max_le (by linarith [(hγ j hj).2]) hM'.le⟩) hsum'.le
        refine ⟨t' + v, by linarith, by linarith, ?_⟩
        refine ht'.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        have hiff : t' ≤ max (γ j - v) 0 ↔ t' + v ≤ γ j := by
          constructor
          · intro h
            rcases le_max_iff.mp h with h1 | h1
            · linarith
            · linarith
          · intro h
            exact le_max_of_le_left (by linarith)
        exact if_congr hiff rfl rfl
    · exfalso
      have hz : ∀ j ∈ s, γ j = 0 := by
        intro j hj
        by_contra hne
        have hpos : 0 < γ j := lt_of_le_of_ne (hγ j hj).1 (Ne.symm hne)
        exact hT ⟨j, Finset.mem_filter.mpr ⟨hj, hpos⟩⟩
      have h0 : ∑ j ∈ s, c j * γ j = 0 := Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
      rw [h0] at hsum
      nlinarith
end OMA.S14T

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N f g x a hx ha hN hf hg hscore hcorr μ
  classical
  have hex := exp_pos (-x)
  have hNpos : (0 : ℝ) < N := (exp_pos _).trans_le hN
  set B := max a μ with hBdef
  have hBa : a ≤ B := le_max_left _ _
  have hBμ : μ ≤ B := le_max_right _ _
  have hscoreB : exp (-x) / 2 ≤ 𝔼 i : Fin N, (f i.val - B) * g i.val := by
    rcases max_cases a μ with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hBdef, h1]
      linarith
    · rw [hBdef, h1]
      exact hcorr
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (f i - B) * g i), le_div_iff₀ hNpos] at hscoreB
  obtain ⟨P, hP, hPsize, hrem, hPlen⟩ := Erdos142Lifting.exists_prime_block_size (p := x + 2)
    (by linarith) (N := N) (by simpa only [add_comm (x + 2) 2] using hN)
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have h4 : (4 : ℝ) ≤ exp 2 := by
    have h1 := add_one_le_exp (1 : ℝ)
    have h2 : exp 2 = exp 1 * exp 1 := by
      rw [← exp_add]
      norm_num
    nlinarith
  have he2 : exp (-(x + 2)) ≤ exp (-x) / 4 := by
    have h5 : exp (-x) = exp (-(x + 2)) * exp 2 := by
      rw [← exp_add]
      ring_nf
    nlinarith [exp_pos (-(x + 2))]
  have hF1 : ∀ i < N, (fun i : ℕ => (f i - B) * g i) i ≤ 1 := by
    intro i hi
    have h1 := hf i hi
    have h2 := hg i hi
    simp only [Set.mem_Icc] at h1 h2
    show (f i - B) * g i ≤ 1
    by_cases hs : f i - B ≤ 0
    · have := mul_nonpos_of_nonpos_of_nonneg hs h2.1
      linarith
    · have h6 : (f i - B) * g i ≤ (f i - B) * 1 := mul_le_mul_of_nonneg_left h2.2 (by linarith)
      linarith
  obtain ⟨m, hm, hdense⟩ := Erdos142Lifting.exists_dense_block (N := N) (P := P) (a := exp (-x) / 4)
    (δ := exp (-x) / 4) (by positivity) (fun i : ℕ => (f i - B) * g i) hF1 (by linarith)
    (hrem.trans_le (mul_le_mul_of_nonneg_right he2 hNpos.le))
  have hin : ∀ j ∈ Finset.range P, m * P + j < N := by
    intro j hj
    have := Finset.mem_range.mp hj
    rw [Nat.succ_mul] at hm
    omega
  have hgb : ∀ j ∈ Finset.range P, 0 ≤ g (m * P + j) ∧ g (m * P + j) ≤ 1 := by
    intro j hj
    have h2 := hg _ (hin j hj)
    simp only [Set.mem_Icc] at h2
    exact h2
  obtain ⟨t, ht0, ht1, hthr⟩ := OMA.S14T.thr (Finset.range P) (fun j => f (m * P + j) - B)
    (exp (-x) / 4 * P) (by positivity) P (fun j => g (m * P + j)) 1
    ((Finset.card_filter_le _ _).trans (by simp)) one_pos hgb (by rw [mul_one]; exact hdense)
  refine ⟨P, m, hP, hPsize, hm, by simpa only [add_comm (x + 2) 2] using hPlen, t, ⟨ht0, ht1⟩, ?_⟩
  intro b hb
  have hbB : b ≤ B := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hBa
    · exact hBμ
  constructor
  · rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun j : ℕ => (f (m * P + j) - b) * g (m * P + j)), le_div_iff₀ hPpos]
    refine hdense.trans (Finset.sum_le_sum fun j hj => ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (hgb j hj).1
  · rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun j : ℕ => if t ≤ g (m * P + j) then f (m * P + j) - b else 0),
      le_div_iff₀ hPpos]
    refine hthr.trans (Finset.sum_le_sum fun j hj => ?_)
    split_ifs <;> linarith
