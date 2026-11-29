import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Three disjoint translates of T inside B

Step H2 of reduction R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1 of Erdős 142
(reduction by @RGerhardt-Pressmind): if x, x + s, x + 2s lie in B for every x in T, and x + s, x +
2s never lie in T for x in T (s > 0), then 3 |T| ≤ |B|. Elementary.

Proof. T, T + s and T + 2s are pairwise disjoint (an overlap would put some x + s or x + 2s with x
in T back into T) and all lie in B.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro T B s hs hB hT
  classical
  have hinj1 : Function.Injective (fun x : ℕ => x + s) := add_left_injective s
  have hinj2 : Function.Injective (fun x : ℕ => x + 2 * s) := add_left_injective (2 * s)
  have d12 : Disjoint T (T.image (fun x : ℕ => x + s)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    exact (hT y hy).1 hx
  have d13 : Disjoint T (T.image (fun x : ℕ => x + 2 * s)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    exact (hT y hy).2 hx
  have d23 : Disjoint (T.image (fun x : ℕ => x + s)) (T.image (fun x : ℕ => x + 2 * s)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, e⟩ := Finset.mem_image.mp hx'
    have e' : z + 2 * s = y + s := e
    have h1 : z + s = y := by omega
    exact (hT z hz).1 (h1 ▸ hy)
  have hsub : T ∪ T.image (fun x : ℕ => x + s) ∪ T.image (fun x : ℕ => x + 2 * s) ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact (hB x h).1
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        exact (hB y hy).2.1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact (hB y hy).2.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩),
    Finset.card_union_of_disjoint d12, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2] at hc
  omega
