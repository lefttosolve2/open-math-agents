import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R4

-- Proof of Erdos604.erdos_604.variants.sqrt_log.R4.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos604.erdos_604.variants.sqrt_log.R4.H1`

Proves that for every `n : ℕ`, the set defining `Erdos604.pinnedDistinctDistances n` is nonempty
(witnessed by `n` collinear points `(k, 0)`), and hence `Nat.sInf_mem` yields an optimal `n`-point
configuration `A : Finset ℝ²` with `∀ x ∈ A, distinctDistancesFrom A x ≤ pinnedDistinctDistances n`.
-/

namespace OMA.P_Erdos604_erdos_604_variants_sqrt_log_R4_H1

open scoped EuclideanGeometry Finset

lemma exists_finset_card (n : ℕ) : ∃ A : Finset ℝ², #A = n := by
  let f : ℕ → ℝ² := fun i => EuclideanSpace.single 0 (i : ℝ)
  have hinj : Function.Injective f := fun i j hij => by
    have h := congrArg (fun v : ℝ² => v 0) hij
    simp only [f, EuclideanSpace.single_apply, ite_true] at h
    exact Nat.cast_injective h
  exact ⟨(Finset.range n).image f, by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]⟩

end OMA.P_Erdos604_erdos_604_variants_sqrt_log_R4_H1

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R4.H1 := by
  intro n
  obtain ⟨A0, hA0⟩ := OMA.P_Erdos604_erdos_604_variants_sqrt_log_R4_H1.exists_finset_card n
  have hne : {m : ℕ | ∃ A : Finset ℝ², A.card = n ∧ A.sup (distinctDistancesFrom A) = m}.Nonempty :=
    ⟨A0.sup (distinctDistancesFrom A0), A0, hA0, rfl⟩
  obtain ⟨A, hAcard, hAsup⟩ := Nat.sInf_mem hne
  refine ⟨A, hAcard, fun x hx => ?_⟩
  rw [Erdos604.pinnedDistinctDistances, ← hAsup]
  exact Finset.le_sup (f := distinctDistancesFrom A) hx
