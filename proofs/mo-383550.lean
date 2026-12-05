import OMAStatements.S_mo_383550
import Mathlib

/-!
Induction on the expression. Inputs: the degree of a component is at most the sum of degrees.
Intersections: a component `C` of `X ⊓ Y` lies in components `A` of `X` and `B` of `Y`, and by
maximality it is a component of `A ⊓ B`, so Bezout bounds its degree. If `C` equals `A` or `B`
the bound is inherited; otherwise its dimension drops strictly below both, and
`2 ^ (d - dim A) + 2 ^ (d - dim B) ≤ 2 ^ (d - dim C)`. Brackets: a component of an irreducible
component is that component itself.
-/

theorem OMA.solution : type_of% @OMA.S_mo_383550.main := by
  intro V _ g d D hD X hE
  have hDle : ∀ k : ℕ, D ≤ D ^ (2 ^ k) := fun k => by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ (2 ^ k) := Nat.pow_le_pow_right hD Nat.one_le_two_pow
  induction hE with
  | @input X hd hDs =>
    intro C hC
    have hle : g.degree C ≤ ∑ C' ∈ g.components X, g.degree C' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
    exact ⟨(g.dim_mono (g.component_le hC)).trans hd, hle.trans (hDs.trans (hDle _))⟩
  | @inter _ _ _ _ ihX ihY =>
    intro C hC
    have hCi := g.component_irred hC
    have hCle := g.component_le hC
    obtain ⟨A, hA, hCA⟩ := g.cover hCi (hCle.trans inf_le_left)
    obtain ⟨B, hB, hCB⟩ := g.cover hCi (hCle.trans inf_le_right)
    have hAi := g.component_irred hA
    have hBi := g.component_irred hB
    obtain ⟨C', hC', hCC'⟩ := g.cover hCi (le_inf hCA hCB)
    have heq : C' = C := g.maximal hC (g.component_irred hC') hCC'
      ((g.component_le hC').trans (inf_le_inf (g.component_le hA) (g.component_le hB)))
    rw [heq] at hC'
    have hbz := g.bezout hAi hBi hC'
    obtain ⟨hdA, hgA⟩ := ihX A hA
    obtain ⟨hdB, hgB⟩ := ihY B hB
    have hdCA := g.dim_mono hCA
    refine ⟨hdCA.trans hdA, ?_⟩
    rcases hCA.eq_or_lt with h1 | h1
    · rw [h1]
      exact hgA
    rcases hCB.eq_or_lt with h2 | h2
    · rw [h2]
      exact hgB
    have hlt1 := g.dim_strict hCi hAi h1
    have hlt2 := g.dim_strict hCi hBi h2
    obtain ⟨m, hm⟩ : ∃ m, d - g.dim C = m + 1 := ⟨d - g.dim C - 1, by omega⟩
    have e1 : 2 ^ (d - g.dim A) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (d - g.dim B) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc g.degree C ≤ g.degree A * g.degree B := hbz
      _ ≤ D ^ (2 ^ (d - g.dim A)) * D ^ (2 ^ (d - g.dim B)) := Nat.mul_le_mul hgA hgB
      _ = D ^ (2 ^ (d - g.dim A) + 2 ^ (d - g.dim B)) := (pow_add _ _ _).symm
      _ ≤ D ^ (2 ^ (d - g.dim C)) := by
        apply Nat.pow_le_pow_right hD
        rw [hm, pow_succ]
        omega
  | @bracket _ C _ hC ih =>
    intro C' hC'
    have heq : C = C' := g.maximal hC' (g.component_irred hC) (g.component_le hC') le_rfl
    rw [← heq]
    exact ih C hC
