import OMAStatements.S_mo_212017

-- Counterexample following a comment by YCor on the question: the cyclic group of order 2
-- (finite, hence finitely generated and Følner) with the step distribution δ_a at the
-- generator a. Then μ^n = δ_{a^n} and ‖a μ^n - μ^n‖₁ = 2 for every n.

namespace OMA.P212017

open OMA.S_mo_212017

abbrev C2 := Multiplicative (ZMod 2)

def a : C2 := Multiplicative.ofAdd 1

theorem foelner_C2 : Foelner C2 := by
  intro S ε hε
  refine ⟨Finset.univ, Finset.univ_nonempty, fun s _ => ?_⟩
  have : (Finset.univ.image (s * ·)) \ (Finset.univ : Finset C2) = ∅ := by
    simp
  rw [this, Finset.card_empty, Nat.cast_zero]
  positivity

theorem l1_single_sub {x y : C2} (hxy : x ≠ y) :
    l1 (MonoidAlgebra.single x (1 : ℝ) - MonoidAlgebra.single y 1) = 2 := by
  unfold l1
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => abs_zero)]
  have huniv : (Finset.univ : Finset C2) = {x, y} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    revert x y z
    decide
  rw [huniv, Finset.sum_pair hxy]
  simp [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, hxy,
    Ne.symm hxy]
  norm_num

theorem disproof_aux : ¬ (∀ (G : Type) [Group G] [DecidableEq G], Group.FG G → Foelner G →
    ∀ μ : MonoidAlgebra ℝ G, (∀ x, 0 ≤ μ.coeff x) → (μ.coeff.sum fun _ a => a) = 1 →
    ∀ g : G, Filter.Tendsto (fun n : ℕ => l1 (MonoidAlgebra.single g 1 * μ ^ n - μ ^ n))
      Filter.atTop (nhds 0)) := by
  intro h
  have hμ0 : ∀ x, 0 ≤ (MonoidAlgebra.single a (1 : ℝ)).coeff x := by
    intro x
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hμ1 : ((MonoidAlgebra.single a (1 : ℝ)).coeff.sum fun _ r => r) = 1 := by
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
  have ht := h C2 inferInstance foelner_C2 (MonoidAlgebra.single a 1) hμ0 hμ1 a
  have hconst : ∀ n : ℕ, l1 (MonoidAlgebra.single a (1 : ℝ) * MonoidAlgebra.single a 1 ^ n -
      MonoidAlgebra.single a 1 ^ n) = 2 := by
    intro n
    rw [MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_pow, one_mul]
    apply l1_single_sub
    intro heq
    have : a = 1 := by
      have := congrArg (· * (a ^ n)⁻¹) heq
      simpa using this
    exact absurd this (by decide)
  simp only [hconst] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at this

end OMA.P212017

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212017.main) := OMA.P212017.disproof_aux
