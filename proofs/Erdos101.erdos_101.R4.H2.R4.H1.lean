import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R4.H2.R4.H1`

Dyadic bucketing of the `A`-degrees on `V0`. Each `p in V0` has degree at least `eta |V|`
and, by `rainbow_star_le_part`, at most `|Vj|` for `j = 1, 2, 3`. With `lo = ceil(eta |V|)` and
`K = ceil(1 / eta)` every degree lies in `[lo, lo 2^K)`, so pigeonhole over the `K` dyadic
classes gives `B0 subset V0` with `|B0| >= |V0| / K` and a common scale `D = lo 2^j`.
-/

namespace OMAProofR4H2R4H1

open EuclideanGeometry
open scoped Classical Finset

lemma dyadic {α : Type*} (W : Finset α) (f : α → ℕ) (lo K : ℕ) (hlo : 0 < lo)
    (hf : ∀ p ∈ W, lo ≤ f p ∧ f p < lo * 2 ^ K) :
    ∃ j : ℕ, W.card ≤ K * (W.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j))).card := by
  rcases W.eq_empty_or_nonempty with hW | ⟨p0, hp0⟩
  · exact ⟨0, by simp [hW]⟩
  let g : α → ℕ := fun p => Nat.log 2 (f p / lo)
  have hmaps : ∀ p ∈ W, g p ∈ Finset.range K := by
    intro p hp
    obtain ⟨h1, h2⟩ := hf p hp
    have hq : f p / lo < 2 ^ K := (Nat.div_lt_iff_lt_mul hlo).mpr (by linarith [mul_comm lo (2 ^ K)])
    have hne : f p / lo ≠ 0 := by
      have : 1 ≤ f p / lo := (Nat.le_div_iff_mul_le hlo).mpr (by linarith)
      omega
    exact Finset.mem_range.mpr (Nat.log_lt_of_lt_pow hne hq)
  have hne : (Finset.range K).Nonempty := ⟨g p0, hmaps p0 hp0⟩
  obtain ⟨j, hj, hmax⟩ := (Finset.range K).exists_max_image
    (fun j => (W.filter (fun p => g p = j)).card) hne
  refine ⟨j, ?_⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hle : ∑ b ∈ Finset.range K, (W.filter (fun p => g p = b)).card ≤
      (Finset.range K).card • (W.filter (fun p => g p = j)).card :=
    Finset.sum_le_card_nsmul _ _ _ (fun b hb => hmax b hb)
  have hsub : W.filter (fun p => g p = j) ⊆
      W.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j)) := by
    intro p hp
    obtain ⟨hpW, hgp⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpW, ?_, ?_⟩
    · obtain ⟨h1, _⟩ := hf p hpW
      have hne : f p / lo ≠ 0 := by
        have : 1 ≤ f p / lo := (Nat.le_div_iff_mul_le hlo).mpr (by linarith)
        omega
      have h2 : 2 ^ j ≤ f p / lo := by rw [← hgp]; exact Nat.pow_log_le_self 2 hne
      calc lo * 2 ^ j ≤ lo * (f p / lo) := Nat.mul_le_mul_left _ h2
        _ ≤ f p := Nat.mul_div_le (f p) lo
    · have h2 : f p / lo < 2 ^ (j + 1) := by rw [← hgp]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have h3 : f p < lo * (f p / lo + 1) := Nat.lt_mul_div_succ (f p) hlo
      have h4 : f p / lo + 1 ≤ 2 ^ (j + 1) := h2
      calc f p < lo * (f p / lo + 1) := h3
        _ ≤ lo * 2 ^ (j + 1) := Nat.mul_le_mul_left _ h4
        _ = 2 * (lo * 2 ^ j) := by ring
  have := Finset.card_le_card hsub
  simp only [Finset.card_range, smul_eq_mul] at hle
  calc W.card = _ := hsum
    _ ≤ K * (W.filter (fun p => g p = j)).card := hle
    _ ≤ _ := Nat.mul_le_mul_left _ this

theorem main : OMA.R_Erdos101_erdos_101_R4_H2_R4.H1 := by
  intro η hη
  set K : ℕ := ⌈1 / η⌉₊ with hK
  have hK1 : (1 : ℝ) / η ≤ K := Nat.le_ceil _
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have h2K : (K : ℝ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  have hη2K : 1 < η * 2 ^ K := by
    have : 1 / η < 2 ^ K := lt_of_le_of_lt hK1 h2K
    rw [div_lt_iff₀ hη] at this; linarith
  have hm : 0 < min η 1 := lt_min hη one_pos
  refine ⟨min η 1 * η / K, by positivity, 1, ?_⟩
  intro V V0 V1 V2 V3 hN _ hV0 hV1 hV2 hV3 d01 d02 d03 d12 d13 d23 hc0 hc1 hc2 hc3 A hA hdeg _
  set n := V.card with hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
  set lo : ℕ := ⌈η * n⌉₊ with hlo
  have hloR : η * n ≤ lo := Nat.le_ceil _
  have hlopos : 0 < lo := Nat.ceil_pos.mpr (by positivity)
  let f : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  have hup1 : ∀ p ∈ V0, f p ≤ V1.card := fun p hp =>
    OMA.R_Erdos101_erdos_101_R4_H2_R4.rainbow_star_le_part d01
      (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.1⟩) hp
  have hup2 : ∀ p ∈ V0, f p ≤ V2.card := fun p hp =>
    OMA.R_Erdos101_erdos_101_R4_H2_R4.rainbow_star_le_part d02
      (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.1⟩) hp
  have hup3 : ∀ p ∈ V0, f p ≤ V3.card := fun p hp =>
    OMA.R_Erdos101_erdos_101_R4_H2_R4.rainbow_star_le_part d03
      (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.2⟩) hp
  have hV1n : V1.card ≤ n := Finset.card_le_card hV1
  have hf : ∀ p ∈ V0, lo ≤ f p ∧ f p < lo * 2 ^ K := by
    intro p hp
    have hAf : η * (n : ℝ) ≤ f p := hdeg p (by simp [hp])
    have hfn : (f p : ℝ) ≤ n := by
      have : f p ≤ n := (hup1 p hp).trans hV1n
      exact_mod_cast this
    constructor
    · exact Nat.le_of_lt_add_one (by
        have : (lo : ℝ) < f p + 1 := by
          have := Nat.ceil_lt_add_one (show 0 ≤ η * (n : ℝ) by positivity)
          linarith
        exact_mod_cast this)
    · have : (f p : ℝ) < lo * 2 ^ K := by
        have h1 : (n : ℝ) < η * n * 2 ^ K := by nlinarith
        have h2 : η * n * 2 ^ K ≤ lo * 2 ^ K := by
          apply mul_le_mul_of_nonneg_right hloR; positivity
        linarith
      exact_mod_cast this
  obtain ⟨j, hj⟩ := dyadic V0 f lo K hlopos hf
  set B := V0.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j)) with hB
  have hV0pos : 0 < V0.card := by
    have : (0 : ℝ) < V0.card := lt_of_lt_of_le (by positivity) hc0
    exact_mod_cast this
  have hBpos : 0 < B.card := by
    rcases Nat.eq_zero_or_pos B.card with h | h
    · rw [h] at hj; omega
    · exact h
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hBpos
  obtain ⟨ha0V, ha0a, ha0b⟩ := Finset.mem_filter.mp ha0
  have hjR : (V0.card : ℝ) ≤ K * B.card := by exact_mod_cast hj
  have hBn : η * n / K ≤ B.card := by rw [div_le_iff₀ hKR]; linarith
  have hDlo : (lo : ℝ) ≤ ((lo * 2 ^ j : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right lo (by positivity)
  have hmη : min η 1 ≤ η := min_le_left _ _
  have hm1 : min η 1 ≤ 1 := min_le_right _ _
  refine ⟨B, lo * 2 ^ j, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : min η 1 * η / K * n = min η 1 * (η * n / K) := by ring
    rw [e]
    have : min η 1 * (η * n / K) ≤ 1 * (η * n / K) :=
      mul_le_mul_of_nonneg_right hm1 (by positivity)
    linarith
  · linarith
  · exact ha0a.trans (hup1 a0 ha0V)
  · exact ha0a.trans (hup2 a0 ha0V)
  · exact ha0a.trans (hup3 a0 ha0V)
  · have e : min η 1 * η / K * (n : ℝ) ^ 2 = min η 1 * n * (η * n / K) := by ring
    rw [e]
    have h1 : min η 1 * n * (η * n / K) ≤ η * n * (η * n / K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmη (by positivity)) (by positivity)
    have h2 : η * n * (η * n / K) ≤ ((lo * 2 ^ j : ℕ) : ℝ) * B.card :=
      mul_le_mul (by linarith) hBn (by positivity) (by positivity)
    rw [mul_comm (B.card : ℝ)]
    linarith
  · intro a ha
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp ha
    exact ⟨h1, h2⟩

end OMAProofR4H2R4H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4.H1 := OMAProofR4H2R4H1.main
