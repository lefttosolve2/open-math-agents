import OMAReductions.R_Green24_variants_conjecture_R1_H1_R1
import Mathlib

/-! For each m the counting bound gives max013AffineTranslates n ≤ (1/3 + 1/m) n ^ 2 for large n,
so the limsup is at most 1/3 + 1/m for every m, hence at most 1/3. -/

namespace OMA.Green24H1Bridge

theorem max_bound (m N : ℕ)
    (hN : ∀ A : Finset ℤ, N ≤ A.card →
      3 * m * ((A ×ˢ A).filter (fun (x, y) => x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤
        (m + 3) * A.card ^ 2)
    (n : ℕ) (hn : N ≤ n) :
    3 * m * Green24.max013AffineTranslates n ≤ (m + 3) * n ^ 2 := by
  have hne : { k | ∃ A : Finset ℤ, A.card = n ∧
      k = ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card }.Nonempty :=
    ⟨_, ⟨(Finset.range n).image Int.ofNat, by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩⟩
  have hbdd : BddAbove { k | ∃ A : Finset ℤ, A.card = n ∧
      k = ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card } := by
    refine ⟨n ^ 2, ?_⟩
    rintro k ⟨A, hA, rfl⟩
    apply le_trans (Finset.card_filter_le _ _)
    rw [Finset.card_product, hA, pow_two]
  obtain ⟨A, hA, hk⟩ := Nat.sSup_mem hne hbdd
  unfold Green24.max013AffineTranslates
  rw [hk]
  have := hN A (by omega)
  rw [hA] at this
  exact this

end OMA.Green24H1Bridge

open Filter in
theorem OMA.solution : OMA.R_Green24_variants_conjecture_R1_H1_R1.H1 := by
  intro h
  have hb : ∀ m : ℕ, 1 ≤ m → Green24.variants.gamma ≤ 1 / 3 + 1 / (m : ℝ) := by
    intro m hm
    obtain ⟨N, hN⟩ := h m hm
    unfold Green24.variants.gamma
    apply Filter.limsup_le_of_le
    · exact Filter.isCoboundedUnder_le_of_le atTop (fun n => by positivity)
    · rw [Filter.eventually_atTop]
      refine ⟨max N 1, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have key := OMA.Green24H1Bridge.max_bound m N hN n hnN
      have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        positivity
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have key' : (3 * m * (Green24.max013AffineTranslates n : ℕ) : ℝ) ≤ (m + 3) * (n : ℝ) ^ 2 := by
        exact_mod_cast key
      rw [div_le_iff₀ hn']
      have e : (1 / 3 + 1 / (m : ℝ)) * (n : ℝ) ^ 2 = (m + 3) * (n : ℝ) ^ 2 / (3 * m) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      linarith
  by_contra hc
  push_neg at hc
  have hpos : 0 < Green24.variants.gamma - 1 / 3 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (Green24.variants.gamma - 1 / 3))
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  have h1 := hb m hm1
  have h2 : 1 / (m : ℝ) < Green24.variants.gamma - 1 / 3 := by
    rw [div_lt_iff₀ hm0]
    rw [div_lt_iff₀ hpos] at hm
    linarith
  linarith
