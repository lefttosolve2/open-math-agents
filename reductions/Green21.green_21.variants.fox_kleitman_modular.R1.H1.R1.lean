import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R1

/-!
The three-variable modular Fox–Kleitman step splits according to whether the
variables of a solution are pairwise distinct. A coloring with a uniformly
bounded number of colors for injective triples combines with a six-color
coloring for repetitions by taking their product on the same coefficient
triple. The resulting palette has six times as many colors as the former.

The normalized parent statement is due to @paynebrowning. The two-value
coloring in @csjune's merged sibling proof works at every arity with a
palette of size 2^k+1, giving nine colors at arity three.
Source: https://github.com/lefttosolve2/open-math-agents/pull/108609
-/

namespace OMA.R_Green21_green_21_variants_fox_kleitman_modular_R1_H1_R1

/-- Avoid monochromatic zero sums whose three variables are all different. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (p : ℕ), p.Prime → 9 < p →
    ∀ u : Fin 3 → (ZMod p)ˣ, u 0 = 1 →
      (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
      (∀ m : (ZMod p)ˣ, 9 < ∑ i : Fin 3, ((m * u i : (ZMod p)ˣ) : ZMod p).val) →
      ∃ col : (ZMod p)ˣ → Fin C, ∀ x : Fin 3 → (ZMod p)ˣ, Function.Injective x →
        (∀ i j, col (x i) = col (x j)) → ∑ i, (u i : ZMod p) * (x i : ZMod p) ≠ 0

/-- Six colors exclude zero sums with a repeated variable. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 9 < p →
    ∀ u : Fin 3 → (ZMod p)ˣ, u 0 = 1 →
      (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
      (∀ m : (ZMod p)ˣ, 9 < ∑ i : Fin 3, ((m * u i : (ZMod p)ˣ) : ZMod p).val) →
      ∃ aux : (ZMod p)ˣ → Fin 6, ∀ x : Fin 3 → (ZMod p)ˣ,
        (∀ i j, aux (x i) = aux (x j)) →
        (∑ i, (u i : ZMod p) * (x i : ZMod p)) = 0 → Function.Injective x

theorem main : H1 → H2 → OMA.R_Green21_green_21_variants_fox_kleitman_modular_R1.H1 := by
  rintro ⟨C, distinct⟩ repetitions
  refine ⟨6*C, ?_⟩
  intro p hp large u normalized no_subsum hard
  obtain ⟨col, good⟩ := distinct p hp large u normalized no_subsum hard
  obtain ⟨aux, inj⟩ := repetitions p hp large u normalized no_subsum hard
  refine ⟨fun v => finProdFinEquiv (aux v, col v), ?_⟩
  intro x mono zero
  have parts (i j : Fin 3) : (aux (x i), col (x i)) = (aux (x j), col (x j)) :=
    finProdFinEquiv.injective (mono i j)
  exact good x (inj x (fun i j => congrArg Prod.fst (parts i j)) zero)
    (fun i j => congrArg Prod.snd (parts i j)) zero

end OMA.R_Green21_green_21_variants_fox_kleitman_modular_R1_H1_R1
