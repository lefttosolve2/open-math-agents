import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R2.H1:
each of the twelve forbidden shift-spacing pairs forces a 4-term arithmetic progression
inside `{x, x + s, x + 2*s, x + d, x + d + s, x + d + 2*s}`.
-/

private lemma no_4ap {A : Finset ℕ} (hA : (A : Set ℕ).IsAPOfLengthFree 4)
    (a t : ℕ) (ht : 0 < t)
    (h0 : a ∈ A) (h1 : a + t ∈ A) (h2 : a + 2 * t ∈ A) (h3 : a + 3 * t ∈ A) : False := by
  let f (i : ℕ) := a + i * t
  let T := (Finset.range 4).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • t | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext y; simp [T, f]
  have hcard : T.card = 4 := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (A : Set ℕ) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hi4 : i < 4 := Finset.mem_range.mp hi
    interval_cases i
    · simpa [f] using h0
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
  have hle := hA _ hsub ⟨a, t, by simp [hcard], hT⟩
  exact (by decide : ¬ (4 : ℕ∞) ≤ 1) (by simpa [hcard] using hle)

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2.H1 := by
  intro A hA d s hds
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hcond
  rcases hcond with ⟨h1, h2, h3, h4, h5⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hds
  rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_4ap hA x 1 (by decide) hx h1 (by simpa using h2) (by simpa [Nat.add_assoc] using h4)
  · exact no_4ap hA x 2 (by decide) hx h1 (by simpa using h2) (by simpa [Nat.add_assoc] using h5)
  · exact no_4ap hA x 2 (by decide) hx h3 (by simpa using h1) (by simpa [Nat.add_assoc] using h4)
  · exact no_4ap hA x 1 (by decide) hx h1 (by simpa using h2) (by simpa [Nat.add_assoc] using h3)
  · exact no_4ap hA (x + 2) 1 (by decide) h1 (by simpa [Nat.add_assoc] using h3)
      (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h4)
  · exact no_4ap hA x 3 (by decide) hx h1 (by simpa using h2) (by simpa [Nat.add_assoc] using h5)
  · exact no_4ap hA x 2 (by decide) hx (by simpa using h2) h3 (by simpa [Nat.add_assoc] using h5)
  · exact no_4ap hA x 2 (by decide) hx h1 (by simpa using h2) (by simpa [Nat.add_assoc] using h4)
  · exact no_4ap hA x 4 (by decide) hx h1 (by simpa using h2) (by simpa [Nat.add_assoc] using h5)
  · exact no_4ap hA x 2 (by decide) hx h1 (by simpa using h2) h3
  · exact no_4ap hA x 3 (by decide) hx h1 (by simpa using h2) (by simpa [Nat.add_assoc] using h4)
  · exact no_4ap hA (x + 4) 2 (by decide) h1 (by simpa [Nat.add_assoc] using h3)
      (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h4)
