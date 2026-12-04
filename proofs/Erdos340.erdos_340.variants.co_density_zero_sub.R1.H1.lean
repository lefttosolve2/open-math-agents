import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1
import Mathlib

/-!
# Step `Erdos340.erdos_340.variants.co_density_zero_sub.R1.H1`

Let `S` be the set of `n` that are not a forward difference `gs (i + d) - gs i` with `d ≥ 1`.
Every `n ∉ S` lies in `A - A`. Below `b` the set `S` has at most `1 + #(S ∩ [1, b))` elements,
and the hypothesis bounds `K · #(S ∩ [1, b)) ≤ b` for large `b`, so the partial densities are at
most `1/b + 1/K`, which forces density `0`.
-/

open scoped Pointwise Classical

namespace OMAStepErdos340H1

theorem ncard_Iio (b : ℕ) : (Set.univ ∩ Set.Iio b : Set ℕ).ncard = b := by
  have : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
    ext x; simp
  rw [this, Set.ncard_coe_finset, Finset.card_range]

theorem ncard_le (P : ℕ → Prop) (b : ℕ) :
    (({n | P n} ∩ Set.univ) ∩ Set.Iio b : Set ℕ).ncard ≤
      1 + ((Finset.Ico 1 b).filter P).card := by
  have hsub : (({n | P n} ∩ Set.univ) ∩ Set.Iio b : Set ℕ) ⊆
      ↑(insert 0 ((Finset.Ico 1 b).filter P)) := by
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ, Set.mem_Iio] at hx
    simp only [Finset.coe_insert, Finset.coe_filter, Set.mem_insert_iff, Set.mem_setOf_eq,
      Finset.mem_Ico]
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr ⟨⟨hpos, hx.2⟩, hx.1.1⟩
  calc _ ≤ (↑(insert 0 ((Finset.Ico 1 b).filter P)) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (insert 0 ((Finset.Ico 1 b).filter P)).card := Set.ncard_coe_finset _
    _ ≤ ((Finset.Ico 1 b).filter P).card + 1 := Finset.card_insert_le _ _
    _ = 1 + ((Finset.Ico 1 b).filter P).card := by ring

end OMAStepErdos340H1

open OMAStepErdos340H1 in
theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1.H1 := by
  intro h
  refine ⟨{n | ∀ i d : ℕ, 1 ≤ d → Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n}, ?_, ?_⟩
  · unfold Set.HasDensity
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m0, hm0⟩ := exists_nat_gt (2 / ε)
    obtain ⟨N₀, hN₀⟩ := h (m0 + 1) (by omega)
    refine ⟨max N₀ (m0 + 1), fun b hb => ?_⟩
    have hbN : N₀ ≤ b := le_of_max_le_left hb
    have hbm : m0 + 1 ≤ b := le_of_max_le_right hb
    have hc := hN₀ b hbN
    have hle := ncard_le (fun n => ∀ i d : ℕ, 1 ≤ d →
      Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n) b
    simp only [Set.partialDensity, ncard_Iio, Real.dist_eq, sub_zero]
    set c := ((Finset.Ico 1 b).filter (fun n => ∀ i d : ℕ, 1 ≤ d →
      Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n)).card
    set s := (({n | ∀ i d : ℕ, 1 ≤ d → Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n}
      ∩ Set.univ) ∩ Set.Iio b : Set ℕ).ncard
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ hb0]
    have hs : (s : ℝ) ≤ 1 + c := by exact_mod_cast hle
    have hcK : ((m0 + 1 : ℕ) : ℝ) * c ≤ b := by exact_mod_cast hc
    have hbm' : ((m0 + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hbm
    have hm2 : 2 < ε * ((m0 + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hε] at hm0
      push_cast
      nlinarith
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  · intro n hn
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_not] at hn
    obtain ⟨i, d, _, hid⟩ := hn
    exact ⟨Finset.greedySidon (i + d), ⟨_, rfl⟩, Finset.greedySidon i, ⟨_, rfl⟩, by
      show Finset.greedySidon (i + d) - Finset.greedySidon i = n
      omega⟩
