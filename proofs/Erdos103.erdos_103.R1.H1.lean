import OMAReductions.R_Erdos103_erdos_103_R1

/-!
# Erdős 103, step `R1.H1`: from `m` incongruent minimisers to `h n → ⊤`

By `tendsto_order`, it suffices that for every `k : ℕ`, eventually `k < h n`. Apply the core with
`m = k + 1`: the family `A : Fin (k + 1) → Finset ℝ²` is injective (equal sets are congruent via
the identity isometry), so its image is a family of `k + 1` pairwise incongruent minimisers, and
`h n` is at least its cardinality.
-/

namespace OMA.E103R1H1

open Filter EuclideanGeometry
open scoped Topology Classical

theorem bridge
    (hcore : ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ A : Fin m → Finset ℝ²,
        (∀ i, Erdos103.IsMinimiser n (A i)) ∧
        ∀ i j, i ≠ j → ¬ Erdos103.Congruent (A i) (A j)) :
    Tendsto Erdos103.h atTop (nhds ⊤) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => absurd ha not_top_lt⟩
  lift a to ℕ using ha.ne
  obtain ⟨N, hN⟩ := hcore (a + 1)
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨A, hmin, hinc⟩ := hN n hn
  have hinj : Function.Injective A := by
    intro i j hij
    by_contra hne
    exact hinc i j hne ⟨IsometryEquiv.refl _, by rw [hij]; exact Set.image_id _⟩
  have hcard : (Finset.univ.image A).card = a + 1 := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have hle : (((Finset.univ.image A).card : ℕ) : ℕ∞) ≤ Erdos103.h n := by
    unfold Erdos103.h
    refine le_iSup₂_of_le (f := fun (S : Finset (Finset ℝ²)) (_ : (∀ A ∈ S, Erdos103.IsMinimiser n A) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Erdos103.Congruent A B) => ((S.card : ℕ) : ℕ∞))
      (Finset.univ.image A) ⟨?_, ?_⟩ le_rfl
    · intro B hB; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB; exact hmin i
    · intro B hB C hC hBC
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hC
      exact hinc i j (fun h => hBC (h ▸ rfl))
  rw [hcard] at hle
  calc (a : ℕ∞) < ((a + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self a
    _ ≤ _ := hle

end OMA.E103R1H1

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R1.H1 := OMA.E103R1H1.bridge
