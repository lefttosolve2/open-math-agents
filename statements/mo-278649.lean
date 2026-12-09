import Mathlib

/-!
# Non-vanishing of left- vs. right-averages over lattices in $SL(2,\mathbb{R})$

Source: https://mathoverflow.net/questions/278649
Credit: @SirMacke

Setting of the source. `G = SL(2, ℝ)`, `Γ` a lattice in `G` (a discrete subgroup such that
`Γ \ G` has finite Haar measure, i.e. some measurable fundamental domain for the action of `Γ` by
left multiplication has finite Haar measure). The source moves to the unit disc model through
`T = !![1, -i; 1, i]`, i.e. it works with `SU(1,1) = T SL(2,ℝ) T⁻¹` and with `T Γ T⁻¹`. Here we
keep `g ∈ SL(2, ℝ)` and `γ ∈ Γ ⊆ SL(2, ℝ)` and evaluate the disc-model function at the conjugate
`T g T⁻¹`; summing over `T Γ T⁻¹` is the same as summing over `Γ` and conjugating.

For a complex `2 × 2` matrix `h = !![a, b; c, d]`, `j(h, w) = c w + d` and `h.w = (a w + b)/(c w + d)`.
With `φₙ(w) = wⁿ`, the source's function is
  `φ_{m,n}(h) = j(h⁻¹, 0)^(-m) φₙ(h⁻¹.0)`   (`n, m ∈ ℤ`, `n ≥ 0`, `m ≥ 4`).
The left and right Poincaré series are
  `ᴸP(g) = ∑_{γ ∈ Γ} φ_{m,n}(γ g)`,   `ᴿP(g) = ∑_{γ ∈ Γ} φ_{m,n}(g γ)`
(both converge absolutely by Borel, Thm 6.1 and its mirror image, so `tsum` is the honest sum).

Question ("True, or false?"; the asker expects true): `ᴸP ≢ 0 ↔ ᴿP ≢ 0`.
We state the expected answer (true); a disproof settles it the other way.
-/

namespace OMA.S_mo_278649

open scoped MatrixGroups

/-- Borel σ-algebra on `SL(2, ℝ)` (with its usual topology as a subspace of matrices). -/
instance : MeasurableSpace SL(2, ℝ) := borel _

instance : BorelSpace SL(2, ℝ) := ⟨rfl⟩

/-- `SL(2, ℝ)` is closed in the (locally compact) space of real `2 × 2` matrices. -/
instance : LocallyCompactSpace SL(2, ℝ) :=
  haveI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- A lattice in `SL(2, ℝ)`: a discrete subgroup `Γ` admitting a measurable fundamental domain,
for the action of `Γ` on `SL(2, ℝ)` by left multiplication, of finite Haar measure. -/
def IsLattice (Γ : Subgroup SL(2, ℝ)) : Prop :=
  DiscreteTopology Γ ∧
    ∃ s : Set SL(2, ℝ), MeasureTheory.IsFundamentalDomain Γ s MeasureTheory.Measure.haar ∧
      MeasureTheory.Measure.haar s < ⊤

/-- The Cayley matrix `T = !![1, -i; 1, i]` (sends `i` to `0`). -/
noncomputable def T : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; 1, Complex.I]

/-- The disc model `T g T⁻¹ ∈ SU(1,1)` of `g ∈ SL(2, ℝ)`. -/
noncomputable def toDisc (g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  T * (g : Matrix (Fin 2) (Fin 2) ℝ).map (fun x : ℝ => (x : ℂ)) * T⁻¹

/-- `j(h, w) = c w + d` for `h = !![a, b; c, d]`. -/
def j (h : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℂ := h 1 0 * w + h 1 1

/-- The Möbius action `h.w = (a w + b) / (c w + d)`. -/
noncomputable def moeb (h : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℂ :=
  (h 0 0 * w + h 0 1) / (h 1 0 * w + h 1 1)

/-- `φ_{m,n}(h) = j(h⁻¹, 0)^(-m) φₙ(h⁻¹.0)` with `φₙ(w) = wⁿ`. -/
noncomputable def phi (m : ℤ) (n : ℕ) (h : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  j h⁻¹ 0 ^ (-m) * moeb h⁻¹ 0 ^ n

/-- The left Poincaré series `ᴸP_{φ_{m,n}}(g) = ∑_{γ ∈ Γ} φ_{m,n}(γ g)`. -/
noncomputable def leftP (Γ : Subgroup SL(2, ℝ)) (m : ℤ) (n : ℕ) (g : SL(2, ℝ)) : ℂ :=
  ∑' γ : Γ, phi m n (toDisc ((γ : SL(2, ℝ)) * g))

/-- The right Poincaré series `ᴿP_{φ_{m,n}}(g) = ∑_{γ ∈ Γ} φ_{m,n}(g γ)`. -/
noncomputable def rightP (Γ : Subgroup SL(2, ℝ)) (m : ℤ) (n : ℕ) (g : SL(2, ℝ)) : ℂ :=
  ∑' γ : Γ, phi m n (toDisc (g * (γ : SL(2, ℝ))))

/-- For every lattice `Γ ⊆ SL(2, ℝ)` and all integers `m ≥ 4`, `n ≥ 0`:
`ᴸP_{φ_{m,n}} ≢ 0 ↔ ᴿP_{φ_{m,n}} ≢ 0`. -/
theorem main : ∀ Γ : Subgroup SL(2, ℝ), IsLattice Γ → ∀ m : ℤ, 4 ≤ m → ∀ n : ℕ,
    ((∃ g : SL(2, ℝ), leftP Γ m n g ≠ 0) ↔ (∃ g : SL(2, ℝ), rightP Γ m n g ≠ 0)) := by
  sorry

end OMA.S_mo_278649
