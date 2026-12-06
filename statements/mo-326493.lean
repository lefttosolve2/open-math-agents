import Mathlib

/-!
# Hilbert compression exponent of the lamplighter over the lamplighter group

Source: MathOverflow question 326493, https://mathoverflow.net/questions/326493

The Hilbert compression exponent `α*(G)` of a finitely generated group `G` with word metric `d`
is the supremum of the `α ≥ 0` for which there are a Lipschitz map `f` from `G` to a Hilbert
space and a constant `c > 0` with `‖f x - f y‖ ≥ c d(x, y)^α` for all `x ≠ y`; it does not
depend on the finite generating set. The question asks for `α*(C₂ ≀ (C₂ ≀ ℤ))`, the restricted
wreath product of the cyclic group of order two with the lamplighter group `C₂ ≀ ℤ`, which Naor
and Peres list as an open problem (L_p compression, traveling salesmen, and stable walks, Duke
Math. J. 157 (2011), Section 10). The asker notes that the random walk on this group has speed
exponent `1`, so `α* ≤ 1/2` by Naor–Peres, and is inclined to think the exponent is exactly
`1/2`. A theorem of S. Li (Compression bounds for wreath products, Proc. AMS 2010) gives
`α* ≥ 1/4`. `main` states the expected value `1/2`.

Formalization. For a graph `Γ` on `V`, `lamplighter Γ` is the graph on pairs `(f, x)` with
`f : V →₀ ZMod 2` a finitely supported lamp configuration and `x ∈ V` the lamplighter position,
where `(f, x)` is adjacent to `(f + δ_x, x)` (switch the lamp at `x`) and to `(f, y)` for every
neighbour `y` of `x` in `Γ` (move). If `Γ` is the Cayley graph of `H` for a finite symmetric
generating set `S`, then `lamplighter Γ` is the Cayley graph of `C₂ ≀ H = (H →₀ ZMod 2) ⋊ H`
for the generating set made of the lamp at the identity and the elements of `S`, since right
multiplication by these generators acts on `(f, x)` exactly as above. `lineZ` is the Cayley
graph of `ℤ` for the generators `±1`, so `lamplighter (lamplighter lineZ)` is a Cayley graph of
`C₂ ≀ (C₂ ≀ ℤ)` and its graph distance `SimpleGraph.dist` is a word metric. The Hilbert space is
`ℓ²(ℕ)`, which contains an isometric copy of every separable Hilbert space and hence of the
closed span of the image of any map from this countable set. Lipschitz maps are normalised to be
`1`-Lipschitz, which does not change the exponent.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_326493

def lamplighter {V : Type} (Γ : SimpleGraph V) : SimpleGraph ((V →₀ ZMod 2) × V) :=
  SimpleGraph.fromRel fun p q =>
    (q.2 = p.2 ∧ q.1 = p.1 + Finsupp.single p.2 1) ∨ (q.1 = p.1 ∧ Γ.Adj p.2 q.2)

def lineZ : SimpleGraph ℤ :=
  SimpleGraph.fromRel fun a b => b = a + 1

noncomputable def hilbertCompression {V : Type} (Γ : SimpleGraph V) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ ∃ (f : V → lp (fun _ : ℕ => ℝ) 2) (c : ℝ), 0 < c ∧
    (∀ x y, ‖f x - f y‖ ≤ (Γ.dist x y : ℝ)) ∧
    ∀ x y, x ≠ y → c * (Γ.dist x y : ℝ) ^ α ≤ ‖f x - f y‖}

theorem main : hilbertCompression (lamplighter (lamplighter lineZ)) = 1 / 2 := by
  sorry

end OMA.S_mo_326493
