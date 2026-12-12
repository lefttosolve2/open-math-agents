import OMAStatements.S_mo_480687

-- Reduction mo-480687.R1 of Analytic continuation of an integral over a simplex
-- Credit: @para1lel

namespace OMA.R_mo_480687_R1

open scoped ContDiff
open OMA.S_mo_480687

/-- Resolve the boundary singularities and the principal-argument cuts into finitely many
cube integrals. Each chart contributes the monomial powers coming from the vanishing
orders and the Jacobian. Its remaining amplitude is smooth, with entire parameter slices. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (V : Affine.Simplex ℝ (Fin n → ℝ) n)
    (a : Fin m → Fin n → ℂ) (b : Fin m → ℂ),
    (∀ x ∈ interior V.closedInterior, factorProduct a b x ≠ 0) →
    ∀ E : (Fin n → ℂ) → ℂ, Differentiable ℂ E →
    ∃ (N : ℕ) (p q : Fin N → Fin n → ℕ) (A : Fin N → ((Fin n → ℝ) × ℂ) → ℂ),
      (∀ j, ContDiff ℝ ∞ (A j) ∧
        ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, Differentiable ℂ (fun s => A j (x, s))) ∧
      ∀ s : ℂ, 0 ≤ s.re →
        (∫ x in V.closedInterior, (factorProduct a b x) ^ s * E (fun i => (x i : ℂ))) =
        ∑ j, ∫ x in Set.Icc (0 : Fin n → ℝ) 1,
          (∏ i, (x i : ℂ) ^ ((p j i : ℂ) * s + (q j i : ℂ))) * A j (x, s)

/-- A normal-crossing Mellin integral on the cube admits continuation with at most one
pole from each coordinate. This step has only coordinate monomials, so repeated Taylor
subtraction can be done in the cube variables without geometric resolution. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℕ) (A : ((Fin n → ℝ) × ℂ) → ℂ),
    ContDiff ℝ ∞ A →
    (∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, Differentiable ℂ (fun s => A (x, s))) →
    ∃ F : ℂ → ℂ, Meromorphic F ∧
      (∀ s : ℂ, 0 ≤ s.re → F s = ∫ x in Set.Icc (0 : Fin n → ℝ) 1,
        (∏ i, (x i : ℂ) ^ ((p i : ℂ) * s + (q i : ℂ))) * A (x, s)) ∧
      ∀ k : ℕ, 0 < k → (-(n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F (-(k : ℂ))

private theorem finite_sum_meromorphic {ι : Type*} (t : Finset ι) (F : ι → ℂ → ℂ)
    (z : ℂ) (b : WithTop ℤ)
    (h : ∀ j ∈ t, Meromorphic (F j) ∧ b ≤ meromorphicOrderAt (F j) z) :
    Meromorphic (∑ j ∈ t, F j) ∧ b ≤ meromorphicOrderAt (∑ j ∈ t, F j) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨fun _ => analyticAt_const.meromorphicAt, by simp⟩
  | @insert j t hj ih =>
      have hhead := h j (Finset.mem_insert_self j t)
      have htail := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert hj]
      exact ⟨fun w => (hhead.1 w).add (htail.1 w),
        (le_min hhead.2 htail.2).trans (meromorphicOrderAt_add (hhead.1 z) (htail.1 z))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_480687.main := by
  intro hcharts hmellin n m V a b hnonzero E hE
  obtain ⟨N, p, q, A, hA, hsum⟩ := hcharts n m V a b hnonzero E hE
  choose F hF hvalues horder using fun j => hmellin n (p j) (q j) (A j) (hA j).1 (hA j).2
  refine ⟨∑ j, F j, ?_, ?_, ?_⟩
  · exact Meromorphic.sum fun j _ => hF j
  · intro s hs
    rw [hsum s hs, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hvalues j s hs
  · intro k hk
    exact (finite_sum_meromorphic Finset.univ F (-(k : ℂ)) (-(n : ℤ))
      fun j _ => ⟨hF j, horder j k hk⟩).2

end OMA.R_mo_480687_R1
