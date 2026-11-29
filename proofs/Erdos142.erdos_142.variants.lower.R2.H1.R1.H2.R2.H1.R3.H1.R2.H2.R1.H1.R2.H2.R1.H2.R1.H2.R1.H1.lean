import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Two overlapping 3-term progressions in a set without 4-term progressions

Step H1 of reduction R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1 of Erdős 142
(reduction by @RGerhardt-Pressmind): if A has no 4-term progression and d is one of s, 2s, 3s, 4s,
s/2, 3s/2 (s > 0), then no x in A has x + s, x + 2s, x + d, x + d + s, x + d + 2s all in A.
Elementary case check.

Proof. in each of the six cases four of the six points form a 4-term progression: step s for d =
s, 2s, 3s; step 2s for d = 4s; step d for 2d = s; and x + s, x + d, x + 2s, x + d + s with step d
- s for 2d = 3s.
-/

/-
Borrowed code: the lemma `xl.Dp` below (a set is progression-free exactly when there are no a and
d > 0 with a + i d in the set for all i < k) is taken unchanged from the merged proof of step
lower.R1.H2.R1.H2 in this repository (first submitted by @adammcarter, current shorter version by
@weizj99). The proof of the step after it is new.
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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro A s d hfree hs hd
  have hF := (xl.Dp (k := 4) (by norm_num) _).1 hfree
  have key : ∀ a e : ℕ, 0 < e → a ∈ A → a + e ∈ A → a + 2 * e ∈ A → a + 3 * e ∈ A → False := by
    intro a e he m0 m1 m2 m3
    apply hF a e he
    intro i hi
    interval_cases i
    · simpa using Finset.mem_coe.mpr m0
    · simpa using Finset.mem_coe.mpr m1
    · exact Finset.mem_coe.mpr m2
    · exact Finset.mem_coe.mpr m3
  have tr : ∀ {u v : ℕ}, u = v → u ∈ A → v ∈ A := fun h m => h ▸ m
  rw [Finset.filter_eq_empty_iff]
  rintro x hx ⟨h1, h2, h3, h4, h5⟩
  rcases hd with h | h | h | h | h | h
  · exact key x s hs hx h1 h2 (tr (by omega) h5)
  · exact key x s hs hx h1 h2 (tr (by omega) h4)
  · exact key x s hs hx h1 h2 (tr (by omega) h3)
  · exact key x (2 * s) (by omega) hx h2 (tr (by omega) h3) (tr (by omega) h5)
  · exact key x d (by omega) hx h3 (tr (by omega) h1) (tr (by omega) h4)
  · exact key (x + s) (d - s) (by omega) h1 (tr (by omega) h3) (tr (by omega) h2)
      (tr (by omega) h4)
