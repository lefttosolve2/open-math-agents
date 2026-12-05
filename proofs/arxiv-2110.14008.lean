import OMAStatements.S_arxiv_2110_14008
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2110.14008`: Total variation bound from a strong stationary time

Let `q = ∑ ξ, joint.val (ξ, true)` and `r = ∑ ξ, joint.val (ξ, false)`. Since `joint` lies in
the standard simplex on `V × Bool`, we have `q + r = 1` and `r ≥ 0`. Using the strong stationary
time condition `joint.val (ξ, true) = q * π.val ξ`, each state satisfies
`π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false)) = r * π.val ξ - joint.val (ξ, false) ≤ r * π.val ξ`,
and `0 ≤ r * π.val ξ`. Taking `max _ 0` and summing over `ξ ∈ V` yields the bound
`r * ∑ ξ, π.val ξ = r`.
-/

namespace OMA.S_arxiv_2110_14008.ProofAux

private lemma main_proof : ∀ (V : Type) [Fintype V] (joint : stdSimplex ℝ (V × Bool))
    (π : stdSimplex ℝ V),
    let q := ∑ ξ, joint.val (ξ, true)
    (∀ ξ, joint.val (ξ, true) = q * π.val ξ) →
    (∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0) ≤
      ∑ ξ, joint.val (ξ, false) := by
  intro V _ joint π
  dsimp only
  intro hq
  set q := ∑ ξ, joint.val (ξ, true)
  set r := ∑ ξ, joint.val (ξ, false)
  have hqr : q + r = 1 := by
    have h1 : (∑ x : V × Bool, joint.val x) = 1 := joint.property.2
    rw [Fintype.sum_prod_type] at h1
    have h2 : ∀ ξ : V, (∑ b : Bool, joint.val (ξ, b)) =
        joint.val (ξ, true) + joint.val (ξ, false) := fun ξ => Fintype.sum_bool _
    simp_rw [h2] at h1
    rw [Finset.sum_add_distrib] at h1
    exact h1
  have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun ξ _ => joint.property.1 (ξ, false)
  have h1q : 1 - q = r := by linarith
  have hpoint : ∀ ξ : V,
      max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0 ≤ r * π.val ξ := by
    intro ξ
    have hpi_nn : 0 ≤ π.val ξ := π.property.1 ξ
    have hf_nn : 0 ≤ joint.val (ξ, false) := joint.property.1 (ξ, false)
    refine max_le ?_ (mul_nonneg hr_nonneg hpi_nn)
    rw [hq ξ, ← h1q, sub_mul, one_mul]
    linarith
  calc ∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0
      ≤ ∑ ξ, r * π.val ξ := Finset.sum_le_sum fun ξ _ => hpoint ξ
    _ = r * ∑ ξ, π.val ξ := (Finset.mul_sum Finset.univ (fun ξ => π.val ξ) r).symm
    _ = r * 1 := by rw [π.property.2]
    _ = r := mul_one r

end OMA.S_arxiv_2110_14008.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main :=
  OMA.S_arxiv_2110_14008.ProofAux.main_proof
