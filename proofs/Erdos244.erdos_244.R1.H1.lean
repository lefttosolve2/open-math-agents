import OMAReductions.R_Erdos244_erdos_244_R1

-- Credit: @Oceanswave
/-! Finset-counting and `liminf` lower-density bridge (`Erdos244.erdos_244.R1.H1`). -/

open Filter
open scoped Classical

private lemma partialDensity_eq_range_div (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N = (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ) := by
  unfold Set.partialDensity
  have h1 : ((S ∩ Set.univ) ∩ Set.Iio N).ncard = ((Finset.range N).filter (· ∈ S)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Set.mem_Iio, Finset.mem_range]
    tauto
  have h2 : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext x
      simp [Set.mem_Iio]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  rw [h1, h2]

theorem OMA.solution : OMA.R_Erdos244_erdos_244_R1.H1 := by
  intro h2 C hC
  obtain ⟨K, N0, hK1, hcount⟩ := h2 C hC
  let S : Set ℕ := { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) }
  have hmem_iff : ∀ m : ℕ, m ∈ S ↔ ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m := by
    intro m
    simp only [S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, k, hp, rfl⟩; exact ⟨p, k, hp, rfl⟩
    · rintro ⟨p, k, hp, rfl⟩; exact ⟨p, k, hp, rfl⟩
  have hcard_eq : ∀ N : ℕ,
      ((Finset.range N).filter (· ∈ S)).card =
      ((Finset.range N).filter (fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card := by
    intro N
    congr 1
    ext m
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right fun _ => hmem_iff m
  unfold Set.lowerDensity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hinv_pos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  have hle_liminf : 1 / (K : ℝ) ≤ atTop.liminf (fun N : ℕ => S.partialDensity Set.univ N) := by
    refine Filter.le_liminf_of_le ?_ ?_
    · exact Filter.IsBoundedUnder.isCoboundedUnder_ge
        ⟨(1 : ℝ), Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N => Set.partialDensity_le_one S Set.univ N)⟩
    · filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
      have hN0 : N0 ≤ N := (le_max_left _ _).trans hN
      have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      rw [partialDensity_eq_range_div, hcard_eq N, div_le_div_iff₀ hK_pos hN_pos, one_mul]
      have hmul : N ≤ ((Finset.range N).filter
          (fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card * K := by
        simpa [Nat.mul_comm] using hcount N hN0
      exact_mod_cast hmul
  exact hinv_pos.trans_le hle_liminf
