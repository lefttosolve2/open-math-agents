import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2
import Mathlib

/-
Erdos 142, step lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R2.H1 (reduction by @cfopuser): if A has no
four-term progression, then for each of twelve pairs (d, s) no x in A has x + s, x + 2s, x + d,
x + d + s, x + d + 2s all in A. A finite case check.

Proof. In each case four of the six points x, x + s, x + 2s, x + d, x + d + s, x + d + 2s form
a four-term progression: for example for (d, s) = (3, 2) the points x + 2, x + 3, x + 4, x + 5,
and for (6, 4) the points x + 4, x + 6, x + 8, x + 10.

The lemma `xl.Dp` (progression-free means no a, d > 0 with a + i d in the set for all i < k) is
taken unchanged from the merged proof of step lower.R1.H2.R1.H2 in this repository (first
submitted by @adammcarter, current shorter version by @weizj99). The rest is mine.
-/
section
namespace xl
open Erdos142 Finset
theorem Dp {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ S) := by
  constructor
  · intro h a d hd yW
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have E0 : Set.IsAPOfLength (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range]
      · ext x
        simp [smul_eq_mul]
    have uI : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact yW i hi
    have := h _ uI E0
    have : k ≤ 1 := by exact_mod_cast this
    omega
  · intro h t ht E0
    exfalso
    obtain ⟨a, d, fE, heq⟩ := E0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : t = {a} := by
        rw [heq]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [this] at fE
      simp at fE
      have : k = 1 := by exact_mod_cast fE.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
end xl
end

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2.H1 := by
  intro A hA d s hds
  have hA4 : (A : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := hA
  rw [xl.Dp (by norm_num : 2 ≤ 4)] at hA4
  have mv : ∀ {u v : ℕ}, u ∈ A → u = v → v ∈ A := fun h e => e ▸ h
  have ap : ∀ a e : ℕ, 0 < e → a ∈ A → a + e ∈ A → a + 2 * e ∈ A → a + 3 * e ∈ A → False := by
    intro a e he h0 h1 h2 h3
    apply hA4 a e he
    intro i hi
    interval_cases i
    · exact Finset.mem_coe.mpr (mv h0 (by omega))
    · exact Finset.mem_coe.mpr (mv h1 (by omega))
    · exact Finset.mem_coe.mpr h2
    · exact Finset.mem_coe.mpr h3
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x hx ⟨h1, h2, h3, h4, h5⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hds
  rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ap x 1 (by norm_num) (mv hx (by omega)) (mv h1 (by omega)) (mv h2 (by omega))
      (mv h4 (by omega))
  · exact ap x 2 (by norm_num) (mv hx (by omega)) (mv h1 (by omega)) (mv h2 (by omega))
      (mv h5 (by omega))
  · exact ap x 2 (by norm_num) (mv hx (by omega)) (mv h3 (by omega)) (mv h1 (by omega))
      (mv h4 (by omega))
  · exact ap x 1 (by norm_num) (mv hx (by omega)) (mv h1 (by omega)) (mv h2 (by omega))
      (mv h3 (by omega))
  · exact ap (x + 2) 1 (by norm_num) (mv h1 (by omega)) (mv h3 (by omega)) (mv h2 (by omega))
      (mv h4 (by omega))
  · exact ap x 3 (by norm_num) (mv hx (by omega)) (mv h1 (by omega)) (mv h2 (by omega))
      (mv h5 (by omega))
  · exact ap x 2 (by norm_num) (mv hx (by omega)) (mv h2 (by omega)) (mv h3 (by omega))
      (mv h5 (by omega))
  · exact ap x 2 (by norm_num) (mv hx (by omega)) (mv h1 (by omega)) (mv h2 (by omega))
      (mv h4 (by omega))
  · exact ap x 4 (by norm_num) (mv hx (by omega)) (mv h1 (by omega)) (mv h2 (by omega))
      (mv h5 (by omega))
  · exact ap x 2 (by norm_num) (mv hx (by omega)) (mv h1 (by omega)) (mv h2 (by omega))
      (mv h3 (by omega))
  · exact ap x 3 (by norm_num) (mv hx (by omega)) (mv h1 (by omega)) (mv h2 (by omega))
      (mv h4 (by omega))
  · exact ap (x + 4) 2 (by norm_num) (mv h1 (by omega)) (mv h3 (by omega)) (mv h2 (by omega))
      (mv h4 (by omega))
