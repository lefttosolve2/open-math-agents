import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1
import Mathlib

-- Step Erdos1206.erdos_1206.parts.ii.R1.H1: hypothesis H1 of reduction Erdos1206.erdos_1206.parts.ii.R1
-- Credit: @ehsanmok

open Filter
open scoped Classical

theorem keyLD (P : ℕ → Prop) [DecidablePred P] (K N0 : ℕ) (hK : 1 ≤ K)
    (h : ∀ N : ℕ, N0 ≤ N → N ≤ K * ((Finset.range N).filter P).card) :
    1 / (K : ℝ) ≤ ({m | P m} : Set ℕ).lowerDensity := by
  unfold Set.lowerDensity
  apply Filter.le_liminf_of_le
  · exact Filter.isCoboundedUnder_ge_of_le atTop (fun b => Set.partialDensity_le_one _ _ b)
  · rw [Filter.eventually_atTop]
    refine ⟨max N0 1, fun N hN => ?_⟩
    have h1 : N0 ≤ N := le_of_max_le_left hN
    have h2 : 1 ≤ N := le_of_max_le_right hN
    have hc : (({m | P m} ∩ Set.univ) ∩ Set.Iio N : Set ℕ).ncard = ((Finset.range N).filter P).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext m
      simp [and_comm]
    have hu : ((Set.univ : Set ℕ) ∩ Set.Iio N).ncard = N := by
      rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    simp only [Set.partialDensity]
    rw [hc, hu]
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hNpos : (0 : ℝ) < N := by exact_mod_cast h2
    rw [div_le_div_iff₀ hKpos hNpos]
    have := h N h1
    have : (N : ℝ) ≤ K * ((Finset.range N).filter P).card := by exact_mod_cast this
    linarith

theorem t1206 : (∃ A : Set ℕ,
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    ∃ K N0 : ℕ, 1 ≤ K ∧ ∀ N : ℕ, N0 ≤ N →
      N ≤ K * ((Finset.range N).filter (· ∈ A)).card) →
  ∃ A : Set ℕ, A.Infinite ∧ 0 < A.lowerDensity ∧ IsSidon ((fun a : ℕ => a ^ 3) '' A) := by
  classical
  rintro ⟨A, hS, K, N0, hK, hN⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · intro hfin
    set n := hfin.toFinset.card
    have hle : ((Finset.range (max N0 (K * n + 1))).filter (· ∈ A)).card ≤ n := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter] at hx
      simpa using hx.2
    have := hN (max N0 (K * n + 1)) (le_max_left _ _)
    have h3 : K * ((Finset.range (max N0 (K * n + 1))).filter (· ∈ A)).card ≤ K * n :=
      Nat.mul_le_mul_left K hle
    have h4 : K * n + 1 ≤ max N0 (K * n + 1) := le_max_right _ _
    omega
  · have := keyLD (· ∈ A) K N0 hK hN
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    exact lt_of_lt_of_le (by positivity) this
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ he
    rcases hS a ha c hc b hb d hd he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R1.H1 := t1206
