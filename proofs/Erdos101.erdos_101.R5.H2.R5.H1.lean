import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R5.H2.R5.H1`

Dyadic bucketing of four-point-line degrees. Every point of `W` has degree at least
`|A| >= eta |V|` and at most `(|V| - 1) / 3` (by `focal_pencil_le_third` with `q := p`).
With `lo = ceil(eta |V|)` and `K = ceil(1 / eta)`, all degrees lie in `[lo, lo 2^K)`, so by
pigeonhole over the `K` dyadic classes `[lo 2^j, lo 2^(j+1))` one class holds at least
`|W| / K >= (eta / K) |V|` points. Take `D = lo 2^j`.
-/

namespace OMAProofR5H2R5H1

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

lemma exists_other {X : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : ((L : Set ℝ²) ∩ X).ncard = 4) (p : ℝ²) :
    ∃ x ∈ X, x ≠ p ∧ x ∈ L := by
  have hfin : ((L : Set ℝ²) ∩ X).Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega)
  by_cases hap : a = p
  · exact ⟨b, hb.2, fun h => hab (hap.trans h.symm), hb.1⟩
  · exact ⟨a, ha.2, hap, ha.1⟩

lemma deg_le (V : Finset ℝ²) (p : ℝ²) (hp : p ∈ V) :
    3 * ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card
      ≤ V.card - 1 := by
  let W0 := V.filter (fun x => line[ℝ, p, x] ∈ linesWithPointsFor 4 (V : Set ℝ²))
  have h4 : ∀ x ∈ W0, line[ℝ, p, x] ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hsub : (OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)
      ⊆ W0.image (fun x => line[ℝ, p, x]) := by
    intro L hL
    obtain ⟨hL4, hpL⟩ := Finset.mem_filter.mp hL
    rw [Set.Finite.mem_toFinset] at hL4
    obtain ⟨x, hxV, hxp, hxL⟩ := exists_other hL4.2 p
    have heq : line[ℝ, p, x] = L := by
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL4
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hxL (Ne.symm hxp)
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxV, ?_⟩, heq⟩
    rw [heq]; exact hL4
  have := OMA.R_Erdos101_erdos_101_R5_H2_R5.focal_pencil_le_third hp h4
  have := Finset.card_le_card hsub
  omega

theorem main : OMA.R_Erdos101_erdos_101_R5_H2_R5.H1 := by
  intro η hη
  set K : ℕ := ⌈1 / η⌉₊ with hK
  have hK1 : (1 : ℝ) / η ≤ K := Nat.le_ceil _
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have h2K : (K : ℝ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  have hη2K : 1 < η * 2 ^ K := by
    have : 1 / η < 2 ^ K := lt_of_le_of_lt hK1 h2K
    rw [div_lt_iff₀ hη] at this; linarith
  refine ⟨η / K, by positivity, 1, ?_⟩
  intro V W hN hWV _ hW hdeg
  set n := V.card with hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
  set lo : ℕ := ⌈η * n⌉₊ with hlo
  have hloR : η * n ≤ lo := Nat.le_ceil _
  have hlopos : 0 < lo := Nat.ceil_pos.mpr (by positivity)
  let f : ℝ² → ℕ := fun p =>
    ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card
  have hf : ∀ p ∈ W, lo ≤ f p ∧ f p < lo * 2 ^ K := by
    intro p hp
    obtain ⟨A, hA, hAL⟩ := hdeg p hp
    have hsub : A ⊆ (OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter
        (fun L => p ∈ L) := by
      intro L hL
      exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (hAL L hL).2, (hAL L hL).1⟩
    have hAf : (A.card : ℝ) ≤ f p := by exact_mod_cast Finset.card_le_card hsub
    have hup := deg_le V p (hWV hp)
    have hfn : (f p : ℝ) < n := by
      have : f p < n := by
        have : 1 ≤ n := hN
        change 3 * f p ≤ n - 1 at hup; omega
      exact_mod_cast this
    constructor
    · exact Nat.le_of_lt_add_one (by
        have : (lo : ℝ) < f p + 1 := by
          have := Nat.ceil_lt_add_one (show 0 ≤ η * (n : ℝ) by positivity)
          linarith
        exact_mod_cast this)
    · have : (f p : ℝ) < lo * 2 ^ K := by
        have h1 : (n : ℝ) ≤ η * n * 2 ^ K := by nlinarith
        have h2 : η * n * 2 ^ K ≤ lo * 2 ^ K := by
          apply mul_le_mul_of_nonneg_right hloR; positivity
        linarith
      exact_mod_cast this
  obtain ⟨j, hj⟩ := dyadic W f lo K hlopos hf
  set W' := W.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j)) with hW'
  have hWpos : 0 < W.card := by
    have : (0 : ℝ) < W.card := lt_of_lt_of_le (by positivity) hW
    exact_mod_cast this
  have hW'pos : 0 < W'.card := by
    rcases Nat.eq_zero_or_pos W'.card with h | h
    · rw [h] at hj; omega
    · exact h
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hW'pos
  obtain ⟨hp0W, hp0a, hp0b⟩ := Finset.mem_filter.mp hp0
  refine ⟨W', lo * 2 ^ j, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · have hjR : (W.card : ℝ) ≤ K * W'.card := by exact_mod_cast hj
    rw [div_mul_eq_mul_div, div_le_iff₀ hKR]
    linarith
  · have : lo ≤ lo * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    have : (lo : ℝ) ≤ ((lo * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  · have hup := deg_le V p0 (hWV hp0W)
    change 3 * f p0 ≤ n - 1 at hup
    omega
  · intro p hp
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
    exact ⟨h1, h2⟩

end OMAProofR5H2R5H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5.H1 := OMAProofR5H2R5H1.main
