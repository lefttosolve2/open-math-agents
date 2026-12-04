import OMAStatements.S_arxiv_2607_01219
import Mathlib

namespace OMA.P_arxiv_2607_01219

open OMA.S_arxiv_2607_01219
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hΔ_even hp _ hper j hj
  dsimp only
  set w : ℤ → ℚ := fun m => (-1 : ℚ) ^ m * (b m : ℚ)
  set χ : ℚ := (∑ m ∈ Finset.Ico P (P + Δ), w m) / (Δ : ℚ)
  have hw_per : ∀ m : ℤ, P ≤ m → w (m + Δ) = w m := by
    intro m hm
    dsimp only [w]
    rw [hper m hm, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
    obtain ⟨r, hr⟩ := hΔ_even
    have h1 : (-1 : ℚ) ^ Δ = 1 := by
      rw [hr, show r + r = 2 * r by ring, zpow_mul]
      norm_num
    rw [h1, mul_one]
  -- Any Δ-length window starting at a ≥ P has the same sum as Ico P (P + Δ)!
  have hwindow : ∀ k : ℕ, (∑ m ∈ Finset.Ico (P + (k : ℤ)) (P + (k : ℤ) + Δ), w m) =
      ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      set a : ℤ := P + (k : ℤ)
      have haP : P ≤ a := by omega
      have h1 : Finset.Ico a (a + Δ) = insert a (Finset.Ico (a + 1) (a + Δ)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h2 : Finset.Ico (a + 1) (a + 1 + Δ) =
          insert (a + Δ) (Finset.Ico (a + 1) (a + Δ)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have ha_not : a ∉ Finset.Ico (a + 1) (a + Δ) := by simp
      have haΔ_not : a + Δ ∉ Finset.Ico (a + 1) (a + Δ) := by simp
      have heq_idx : P + ((k + 1 : ℕ) : ℤ) = a + 1 := by push_cast; ring
      rw [heq_idx, h1, h2, Finset.sum_insert ha_not, Finset.sum_insert haΔ_not, hw_per a haP]
  have hjp : P ≤ j + p + 1 := by omega
  let k : ℕ := (j + p + 1 - P).toNat
  have hk_eq : P + (k : ℤ) = j + p + 1 := by
    dsimp only [k]
    omega
  have hsum_window : (∑ m ∈ Finset.Ico (j + p + 1) (j + Δ + p + 1), w m) =
      ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    have htop : j + Δ + p + 1 = j + p + 1 + Δ := by ring
    rw [htop, ← hk_eq]
    exact hwindow k
  have hsplit : (∑ m ∈ Finset.Ico L (j + Δ + p + 1), w m) =
      (∑ m ∈ Finset.Ico L (j + p + 1), w m) + ∑ m ∈ Finset.Ico (j + p + 1) (j + Δ + p + 1), w m := by
    have hdisj : Disjoint (Finset.Ico L (j + p + 1)) (Finset.Ico (j + p + 1) (j + Δ + p + 1)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Ico] at hm1 hm2
      omega
    have hunion : Finset.Ico L (j + Δ + p + 1) =
        Finset.Ico L (j + p + 1) ∪ Finset.Ico (j + p + 1) (j + Δ + p + 1) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit, hsum_window]
  have hΔ_ne : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hΔχ : (Δ : ℚ) * χ = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    dsimp only [χ]
    field_simp [hΔ_ne]
  rw [← hΔχ]
  push_cast
  ring

end OMA.P_arxiv_2607_01219

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main :=
  OMA.P_arxiv_2607_01219.solution
