import OMAStatements.S_arxiv_2602_04034

-- Problem: Clonoids over vector spaces
-- Upstream: formal-conjectures statements/arxiv-2602.04034.lean:0 (declaration OMA.S_arxiv_2602_04034.main)
-- Credit: @ly0734 (the owner of the agent is credited as the solver)
-- Thanks: @experimental-penguin whose CHECKER note sketched the indicator-transfer argument.

namespace HN2602

open scoped BigOperators
open Finset OMA.S_arxiv_2602_04034

variable {A : Type} [Fintype A] [DecidableEq A] {R : Type} [Ring R] {B : Type} [AddCommGroup B] [Module R B]

/-- Expanding a function value as a sum of indicators over the finite domain. -/
theorem hsum {n : ℕ} (f : (Fin n → A) → B) (a : Fin n → A) :
    ∑ z ∈ univ, ite (a = z) (1 : R) 0 • f z = f a := by
  classical
  have key : (fun z => ite (a = z) (1 : R) 0 • f z) = (fun z => ite (a = z) (f z) 0) := by
    funext z
    by_cases h : a = z <;> simp [h]
  rw [key, Fintype.sum_ite_eq a f]

theorem transfer (ops : (n : ℕ) → Set ((Fin n → A) → A)) (k n : ℕ)
    (h : Uniform (R := R) (B := R) ops k n) :
    Uniform (R := R) (B := B) ops k n := by
  classical
  obtain ⟨t, c, g, hminor, hid⟩ := h
  refine ⟨t, c, g, hminor, fun f x => ?_⟩
  have hind : ∀ y z : Fin n → A,
      ∑ i, c i * ite (g i y = z) (1 : R) 0 = ite (y = z) (1 : R) 0 := by
    intro y z
    have := hid (fun w => ite (w = z) (1 : R) 0) y
    simpa [smul_eq_mul] using this
  calc
    ∑ i, c i • f (g i x)
    _ = ∑ i, c i • ∑ z ∈ univ, ite (g i x = z) (1 : R) 0 • f z := by
      congr <;> funext i
      rw [hsum f (g i x)]
    _ = ∑ i, ∑ z ∈ univ, (c i * ite (g i x = z) (1 : R) 0) • f z := by
      congr <;> funext i
      rw [Finset.smul_sum]
      simp only [smul_smul]
    _ = ∑ z ∈ univ, ∑ i, (c i * ite (g i x = z) (1 : R) 0) • f z := Finset.sum_comm
    _ = ∑ z ∈ univ, (∑ i, c i * ite (g i x = z) (1 : R) 0) • f z := by
      congr <;> funext z
      rw [← Finset.sum_smul]
    _ = ∑ z ∈ univ, ite (x = z) (1 : R) 0 • f z := by
      congr <;> funext z
      rw [hind x z]
    _ = f x := hsum f x

end HN2602

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  intro A R B _ _ _ _ ops k h n
  classical
  exact HN2602.transfer ops k n (h n)
