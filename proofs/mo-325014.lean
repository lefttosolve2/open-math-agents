import OMAStatements.S_mo_325014
import Mathlib

-- Problem: mo-325014
-- Upstream: https://mathoverflow.net/questions/325014
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux325014
open MvPolynomial

theorem aux (p : ℕ) [Fact p.Prime] (a b c d e f : ZMod p) :
      ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * x * y + e * x * z + f * y * z = 0 := by
  classical
  set P : MvPolynomial (Fin 3) (ZMod p) :=
    C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2 + C d * X 0 * X 1 + C e * X 0 * X 2
      + C f * X 1 * X 2 with hP
  have hC : ∀ r : ZMod p, (C r : MvPolynomial (Fin 3) (ZMod p)).IsHomogeneous 0 :=
    fun r => isHomogeneous_C _ r
  have hX : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) (ZMod p)).IsHomogeneous 1 :=
    fun i => isHomogeneous_X _ i
  have hhom : P.IsHomogeneous 2 := by
    rw [hP]
    refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add
      (IsHomogeneous.add ?_ ?_) ?_) ?_) ?_) ?_
    · simpa using (hC a).mul ((hX 0).pow 2)
    · simpa using (hC b).mul ((hX 1).pow 2)
    · simpa using (hC c).mul ((hX 2).pow 2)
    · simpa using ((hC d).mul (hX 0)).mul (hX 1)
    · simpa using ((hC e).mul (hX 0)).mul (hX 2)
    · simpa using ((hC f).mul (hX 1)).mul (hX 2)
  have hdeg : P.totalDegree < Fintype.card (Fin 3) := by
    have := hhom.totalDegree_le
    simp only [Fintype.card_fin]; omega
  have hdvd := char_dvd_card_solutions p hdeg
  by_contra hcon
  push Not at hcon
  have h0 : eval (0 : Fin 3 → ZMod p) P = 0 := by simp [hP]
  have hsub : Subsingleton { x : Fin 3 → ZMod p // eval x P = 0 } := by
    refine ⟨fun x y => ?_⟩
    have key : ∀ x : Fin 3 → ZMod p, eval x P = 0 → x = 0 := by
      intro x hx
      by_contra hne
      have hx' : a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 + d * x 0 * x 1 + e * x 0 * x 2
          + f * x 1 * x 2 = 0 := by simpa [hP] using hx
      apply hne
      funext i
      by_contra hi
      refine hcon (x 0) (x 1) (x 2) ?_ hx'
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    exact Subtype.ext ((key x x.2).trans (key y y.2).symm)
  have hcard : Fintype.card { x : Fin 3 → ZMod p // eval x P = 0 } = 1 := by
    apply le_antisymm
    · exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    · exact Fintype.card_pos_iff.mpr ⟨⟨0, h0⟩⟩
  rw [hcard] at hdvd
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp hdvd)

end OMA.Aux325014

theorem OMA.solution : type_of% @OMA.S_mo_325014.main := by
  intro p _ a b c d e f
  exact OMA.Aux325014.aux p a b c d e f
