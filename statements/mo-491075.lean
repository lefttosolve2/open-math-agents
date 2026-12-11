import Mathlib

/-!
# Zariski density of torsion points of a formal group law of finite height

Source: https://mathoverflow.net/questions/491075
-/

namespace OMA.S_mo_491075

/-- Substitution of two `d`-tuples of power series into the two variable blocks of a
formal group law in `Fin d ⊕ Fin d` variables. -/
noncomputable def evalF {R : Type*} [CommRing R] {d : ℕ} {τ : Type*}
    (F : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (a b : Fin d → MvPowerSeries τ R) (i : Fin d) : MvPowerSeries τ R :=
  MvPowerSeries.subst (Sum.elim a b) (F i)

/-- A `d`-dimensional commutative formal group law over a commutative ring `R`. -/
structure FormalGroupLaw (R : Type*) [CommRing R] (d : ℕ) where
  series : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R
  left_id : ∀ i : Fin d,
    evalF series (fun _ => 0) MvPowerSeries.X i = MvPowerSeries.X i
  right_id : ∀ i : Fin d,
    evalF series MvPowerSeries.X (fun _ => 0) i = MvPowerSeries.X i
  assoc : ∀ i : Fin d,
    evalF series
      (evalF series (fun j => MvPowerSeries.X (Sum.inl (Sum.inl j)))
        (fun j => MvPowerSeries.X (Sum.inl (Sum.inr j))))
      (fun j => MvPowerSeries.X (Sum.inr j)) i =
    evalF series
      (fun j => MvPowerSeries.X (Sum.inl (Sum.inl j)))
      (evalF series (fun j => MvPowerSeries.X (Sum.inl (Sum.inr j)))
        (fun j => MvPowerSeries.X (Sum.inr j))) i
  comm : ∀ i : Fin d,
    evalF series (fun j => MvPowerSeries.X (Sum.inr j))
      (fun j => MvPowerSeries.X (Sum.inl j)) i = series i

/-- Multiplication by `m : ℕ` on a formal group law `F`. -/
noncomputable def mulNat {R : Type*} [CommRing R] {d : ℕ}
    (F : FormalGroupLaw R d) : ℕ → Fin d → MvPowerSeries (Fin d) R
  | 0, _ => 0
  | m + 1, i => evalF F.series (mulNat F m) MvPowerSeries.X i

/-- The `n`-th iterate `[p^n]_F` of multiplication by `p` on `F`. -/
noncomputable def iterMulP {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}
    (F : FormalGroupLaw ℤ_[p] d) : ℕ → Fin d → MvPowerSeries (Fin d) ℤ_[p]
  | 0, i => MvPowerSeries.X i
  | n + 1, i => MvPowerSeries.subst (iterMulP F n) (mulNat F p i)

/-- Reduction of `[p]_F` modulo `p`. -/
noncomputable def mulPBar {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}
    (F : FormalGroupLaw ℤ_[p] d) (i : Fin d) : MvPowerSeries (Fin d) (ZMod p) :=
  MvPowerSeries.map PadicInt.toZMod (mulNat F p i)

/-- A `d`-dimensional formal group law over `ℤ_[p]` has finite height if
`𝔽_p[[x_1, …, x_d]] / ([p]_F mod p)` is finite. -/
def HasFiniteHeight {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}
    (F : FormalGroupLaw ℤ_[p] d) : Prop :=
  Finite (MvPowerSeries (Fin d) (ZMod p) ⧸ Ideal.span (Set.range (mulPBar F)))

/-- Canonical ring homomorphism `ℤ_[p] →+* ℂ_[p]`. -/
noncomputable def padicIntToComplex (p : ℕ) [Fact (Nat.Prime p)] : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

/-- Analytic evaluation of `f ∈ ℤ_[p][[x_1, …, x_d]]` at `a ∈ ℂ_[p]^d` (convergent on the
open unit polydisk `‖a i‖ < 1`). -/
noncomputable def evalDisk {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}
    (f : MvPowerSeries (Fin d) ℤ_[p]) (a : Fin d → ℂ_[p]) : ℂ_[p] :=
  ∑' α : Fin d →₀ ℕ,
    padicIntToComplex p (MvPowerSeries.coeff α f) * (α.prod fun i k => (a i) ^ k)

/-- The set `F[p^∞]` of `p`-power torsion points of `F` in the open unit polydisk `𝔪_{ℂ_[p]}^d`. -/
def torsionPoints {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}
    (F : FormalGroupLaw ℤ_[p] d) : Set (Fin d → ℂ_[p]) :=
  {a : Fin d → ℂ_[p] |
    (∀ i : Fin d, ‖a i‖ < 1) ∧ ∃ n : ℕ, ∀ i : Fin d, evalDisk (iterMulP F n i) a = 0}


/-- Every polynomial in `ℂ_[p][x_1, …, x_d]` vanishing on all `p`-power torsion points
`F[p^∞]` of a finite-height formal group law `F` over `ℤ_[p]` is identically zero, so
`F[p^∞]` is Zariski dense in `𝔪_{ℂ_[p]}^d`. -/
theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (d : ℕ) (F : FormalGroupLaw ℤ_[p] d),
      HasFiniteHeight F →
      ∀ P : MvPolynomial (Fin d) ℂ_[p],
        (∀ a ∈ torsionPoints F, MvPolynomial.eval a P = 0) → P = 0 := by
  sorry

end OMA.S_mo_491075
