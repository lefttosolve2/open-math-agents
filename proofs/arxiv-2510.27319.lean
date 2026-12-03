import OMAStatements.S_arxiv_2510_27319
import Mathlib

/-!
If there are at least two scoped pulls, the latest one s₀ is preceded by all the others, so the number
K of earlier pulls of the arm satisfies N ≤ K + 1 and K ≥ 1. The confidence comparison at s₀, squared,
gives K ≤ 4 ζ² β / (qρ - qν)². The quantile gap, squared, bounds this by 4 β ρ t / (ψ ν), which is at
least 1, so the last bound follows.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27319.main := by
  intro play arm t scope β ζ ψ ρ ν qρ qν hβ hζ hψ hψρ hρν hν1 hq hgap hucb
  set S := OMA.S_arxiv_2510_27319.scopedPulls play arm t scope
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hρt : 0 < ρ * (t : ℝ) := by linarith
  have hρ : 0 < ρ := by nlinarith [ht]
  have hν : 0 < ν := by linarith
  have hψν : 0 < ψ * ν := mul_pos (by linarith) hν
  have hD : 0 < qρ - qν := by linarith
  have hD2 : 0 < (qρ - qν) ^ 2 := by positivity
  have hX0 : 0 ≤ 4 * ζ ^ 2 * β / (qρ - qν) ^ 2 := by positivity
  -- first claim
  have h1 : (S.card : ℝ) ≤ 4 * ζ ^ 2 * β / (qρ - qν) ^ 2 + 1 := by
    by_cases hN : S.card ≤ 1
    · have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hN
      linarith
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hmem := S.max'_mem hne
      have hsub : S.erase (S.max' hne) ⊆
          (Finset.range (S.max' hne)).filter (fun s => play s = arm) := by
        intro y hy
        rw [Finset.mem_erase] at hy
        obtain ⟨hy1, hy2⟩ := hy
        have hle := S.le_max' y hy2
        have hy3 : y ∈ (Finset.range t).filter (fun s => s ∈ scope ∧ play s = arm) := hy2
        rw [Finset.mem_filter] at hy3
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_of_le_of_ne hle hy1, hy3.2.2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at hcard
      have hK : S.card - 1 ≤ OMA.S_arxiv_2510_27319.priorPulls play arm (S.max' hne) := hcard
      have hKpos : 0 < OMA.S_arxiv_2510_27319.priorPulls play arm (S.max' hne) := by omega
      have hNK : S.card ≤ OMA.S_arxiv_2510_27319.priorPulls play arm (S.max' hne) + 1 := by
        omega
      have hNKr : (S.card : ℝ) ≤
          (OMA.S_arxiv_2510_27319.priorPulls play arm (S.max' hne) : ℝ) + 1 := by
        exact_mod_cast hNK
      have hKr : (0 : ℝ) < OMA.S_arxiv_2510_27319.priorPulls play arm (S.max' hne) := by
        exact_mod_cast hKpos
      have hu := hucb _ hmem hKpos
      set K : ℝ := (OMA.S_arxiv_2510_27319.priorPulls play arm (S.max' hne) : ℝ)
      have hY : 0 ≤ ζ ^ 2 * β / K := by positivity
      have hsq := Real.sq_sqrt hY
      have hsn := Real.sqrt_nonneg (ζ ^ 2 * β / K)
      have hle : qρ - qν ≤ 2 * Real.sqrt (ζ ^ 2 * β / K) := by linarith
      have hDY : (qρ - qν) ^ 2 ≤ 4 * (ζ ^ 2 * β / K) := by
        nlinarith [mul_self_le_mul_self hD.le hle]
      have hKY : K * (ζ ^ 2 * β / K) = ζ ^ 2 * β := by
        linear_combination (ζ ^ 2 * β) * mul_inv_cancel₀ hKr.ne'
      have hKX : K ≤ 4 * ζ ^ 2 * β / (qρ - qν) ^ 2 := by
        rw [le_div_iff₀ hD2]
        nlinarith [mul_le_mul_of_nonneg_left hDY hKr.le]
      linarith
  -- second claim
  have hW : 0 ≤ ν * ψ / (ρ * t) := by positivity
  have hsqW := Real.sq_sqrt hW
  have hsnW := mul_nonneg hζ (Real.sqrt_nonneg (ν * ψ / (ρ * t)))
  have hζW : ζ ^ 2 * (ν * ψ / (ρ * t)) ≤ (qρ - qν) ^ 2 := by
    have e : ζ ^ 2 * (ν * ψ / (ρ * t)) =
        (ζ * Real.sqrt (ν * ψ / (ρ * t))) * (ζ * Real.sqrt (ν * ψ / (ρ * t))) := by
      linear_combination (-ζ ^ 2) * hsqW
    rw [e]
    nlinarith [mul_self_le_mul_self hsnW (by linarith : ζ * Real.sqrt (ν * ψ / (ρ * t)) ≤ qρ - qν)]
  have hW' : (ρ * t) * (ν * ψ / (ρ * t)) = ν * ψ := by
    linear_combination (ν * ψ) * mul_inv_cancel₀ hρt.ne'
  have hW'' : 4 * β * (ρ * t) * (ζ ^ 2 * (ν * ψ / (ρ * t))) = 4 * ζ ^ 2 * β * (ψ * ν) := by
    linear_combination (4 * β * ζ ^ 2) * hW'
  have h4β : 0 ≤ 4 * β * (ρ * t) := by positivity
  have hXR : 4 * ζ ^ 2 * β / (qρ - qν) ^ 2 ≤ 4 * β * (ρ * t) / (ψ * ν) := by
    rw [div_le_div_iff₀ hD2 hψν]
    nlinarith [mul_le_mul_of_nonneg_left hζW h4β]
  -- third claim
  have hR1 : 1 ≤ 4 * β * (ρ * t) / (ψ * ν) := by
    rw [le_div_iff₀ hψν, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hν1 (by linarith : (0 : ℝ) ≤ ψ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * β - 1) hρt.le]
  have h8 : 8 * β * (ρ * t) / (ψ * ν) = 2 * (4 * β * (ρ * t) / (ψ * ν)) := by ring
  refine ⟨h1, by linarith, by linarith⟩
