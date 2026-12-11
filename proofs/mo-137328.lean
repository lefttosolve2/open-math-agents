import OMAStatements.S_mo_137328
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Disproof of Triviality for Perfect Linear Central Extensions of `SL_n(F)` (MO 137328)

For `F = ℂ` and `n = 4` (rank `3`), we construct a perfect linear group `H ≤ GL(V)` on the
`38`-dimensional complex vector space `V = ℂ × M₄(ℂ) × M₄(ℂ) × ℂ × ℂ⁴` together with a
surjective abstract group homomorphism `π : H →* SL₄(ℂ)` whose kernel is central in `H` and
nontrivial:

1. Pick `a, b ∈ ℂˣ` algebraically independent over `ℚ` and extend the two coordinate partial
   derivations via Zorn's lemma to additive Leibniz derivations `D₁, D₂ : ℂ → ℂ` satisfying
   `D₁ a = 1, D₁ b = 0, D₂ a = 0, D₂ b = 1`.
2. Embed the semidirect product of the Heisenberg group of `(M₄(ℂ) ⊕ M₄(ℂ), ω)` (with
   `SL₄(ℂ)`-invariant alternating form `ω((X₁, Y₁), (X₂, Y₂)) = tr(X₁ Y₂ - Y₁ X₂)`) by
   `SL₄(ℂ)` faithfully into `GL(V)`, and pull back along the pair of adjoint `1`-cocycles
   `g ↦ (D₁(g) g⁻¹, D₂(g) g⁻¹)` to obtain a linear central extension `1 → ℂ → E → SL₄(ℂ) → 1`.
3. Set `H = ⁅E, E⁆`. Since `SL₄(ℂ)` is perfect, `π : H →* SL₄(ℂ)` is surjective, `ker π ≤ Z(H)`,
   and `⁅H, H⁆ = H`; yet the commutator of the lifts of `diag(a, a⁻¹, 1, 1)` and
   `diag(b, b⁻¹, 1, 1)` lies in `ker π` with nontrivial central coordinate `4 a⁻¹ b⁻¹ ≠ 0`.
-/

open scoped Matrix commutatorElement

namespace OMA.P_mo_137328

/-! ### Step 1: Derivations on subfields of `ℂ` and Zorn extension -/

/-- An additive map `d : K → ℂ` on a subfield `K` of `ℂ` satisfying the Leibniz rule. -/
private structure SubDeriv (K : Subfield ℂ) where
  toFun : K → ℂ
  map_add' : ∀ x y : K, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y : K, toFun (x * y) = (x : ℂ) * toFun y + (y : ℂ) * toFun x

private lemma SubDeriv.map_zero {K : Subfield ℂ} (d : SubDeriv K) : d.toFun 0 = 0 := by
  have h := d.map_add' 0 0
  rw [zero_add] at h
  exact add_eq_left.mp h.symm

private lemma SubDeriv.map_one {K : Subfield ℂ} (d : SubDeriv K) : d.toFun 1 = 0 := by
  have h := d.map_mul' 1 1
  simp only [mul_one, OneMemClass.coe_one, one_mul] at h
  exact add_eq_left.mp h.symm

private lemma SubDeriv.map_neg {K : Subfield ℂ} (d : SubDeriv K) (x : K) :
    d.toFun (-x) = -d.toFun x := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← d.map_add', neg_add_cancel, d.map_zero]

open Polynomial in
/-- Apply a subfield derivation `d` to the coefficients of `p : K[X]` and evaluate at `z : ℂ`. -/
private noncomputable def coeffDeriv {K : Subfield ℂ} (d : SubDeriv K) (z : ℂ) (p : K[X]) : ℂ :=
  p.sum fun k c => d.toFun c * z ^ k

open Polynomial in
private noncomputable def polyDerivAt {K : Subfield ℂ} (d : SubDeriv K) (z w : ℂ) (p : K[X]) : ℂ :=
  coeffDeriv d z p + w * aeval z (derivative p)

open Polynomial in
private lemma coeffDeriv_add {K : Subfield ℂ} (d : SubDeriv K) (z : ℂ) (p q : K[X]) :
    coeffDeriv d z (p + q) = coeffDeriv d z p + coeffDeriv d z q :=
  sum_add_index p q _ (fun _ => by simp [d.map_zero]) (fun _ _ _ => by simp [d.map_add', add_mul])

open Polynomial in
private lemma coeffDeriv_monomial {K : Subfield ℂ} (d : SubDeriv K) (z : ℂ) (k : ℕ) (c : K) :
    coeffDeriv d z (monomial k c) = d.toFun c * z ^ k :=
  sum_monomial_index _ _ (by rw [d.map_zero, zero_mul])

open Polynomial in
private lemma coeffDeriv_mul {K : Subfield ℂ} (d : SubDeriv K) (z : ℂ) (p q : K[X]) :
    coeffDeriv d z (p * q) = aeval z p * coeffDeriv d z q + aeval z q * coeffDeriv d z p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, coeffDeriv_add, ih₁, ih₂, map_add, coeffDeriv_add]; ring
  | monomial k a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, coeffDeriv_add, ih₁, ih₂, map_add, coeffDeriv_add]; ring
    | monomial m b =>
      rw [monomial_mul_monomial, coeffDeriv_monomial, coeffDeriv_monomial, coeffDeriv_monomial,
        aeval_monomial, aeval_monomial, d.map_mul']
      simp only [Algebra.algebraMap_eq_smul_one, Subfield.smul_def, pow_add]
      ring

open Polynomial in
private lemma polyDerivAt_add {K : Subfield ℂ} (d : SubDeriv K) (z w : ℂ) (p q : K[X]) :
    polyDerivAt d z w (p + q) = polyDerivAt d z w p + polyDerivAt d z w q := by
  simp only [polyDerivAt, coeffDeriv_add, map_add]; ring

open Polynomial in
private lemma polyDerivAt_mul {K : Subfield ℂ} (d : SubDeriv K) (z w : ℂ) (p q : K[X]) :
    polyDerivAt d z w (p * q) =
      aeval z p * polyDerivAt d z w q + aeval z q * polyDerivAt d z w p := by
  simp only [polyDerivAt, coeffDeriv_mul, derivative_mul, map_add, map_mul]; ring

open Polynomial in
private lemma polyDerivAt_C {K : Subfield ℂ} (d : SubDeriv K) (z w : ℂ) (c : K) :
    polyDerivAt d z w (C c) = d.toFun c := by
  simp [polyDerivAt, coeffDeriv, sum_C_index, d.map_zero]

open Polynomial in
private lemma polyDerivAt_X {K : Subfield ℂ} (d : SubDeriv K) (z w : ℂ) :
    polyDerivAt d z w X = w := by
  rw [polyDerivAt, derivative_X, map_one, mul_one, ← monomial_one_one_eq_X,
    coeffDeriv_monomial, d.map_one, zero_mul, zero_add]

open Polynomial in
/-- Single-element extension of a subfield derivation (choosing `d(z) = w` when `z` is
transcendental over `K`, or the unique value forced by `minpoly K z` when algebraic). -/
private noncomputable def extendOne {K : Subfield ℂ} (d : SubDeriv K) (z w₀ : ℂ) :
    Σ L : Subfield ℂ,
      { d' : SubDeriv L //
        ∃ (hKL : K ≤ L) (hz : z ∈ L),
          (∀ x : K, d'.toFun ⟨x.1, hKL x.2⟩ = d.toFun x) ∧
          (¬ IsAlgebraic K z → d'.toFun ⟨z, hz⟩ = w₀) } := by
  classical
  let L : Subfield ℂ := Subfield.closure ((K : Set ℂ) ∪ {z})
  have hKL : K ≤ L := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hzL : z ∈ L := Subfield.subset_closure (Or.inr rfl)
  let ev : K[X] →ₐ[K] ℂ := aeval z
  have hrange : ∀ y : L, ∃ p q : K[X], ev q ≠ 0 ∧ (y : ℂ) = ev p / ev q := by
    let S : Subfield ℂ :=
      { carrier := {u : ℂ | ∃ p q : K[X], ev q ≠ 0 ∧ u = ev p / ev q}
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * p₂, q₁ * q₂, by simp [map_mul, hq₁, hq₂], by simp [map_mul, div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [map_mul, hq₁, hq₂],
            by rw [div_add_div _ _ hq₁ hq₂]; simp only [map_add, map_mul]; ring⟩
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        neg_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩
          exact ⟨-p, q, hq, by simp [map_neg, neg_div]⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩
          by_cases hp : ev p = 0
          · exact ⟨0, 1, by simp, by simp [hp]⟩
          · exact ⟨q, p, hp, inv_div (ev p) (ev q)⟩ }
    have hLS : L ≤ S := Subfield.closure_le.mpr fun u hu => by
      rcases hu with huK | rfl
      · refine ⟨C ⟨u, huK⟩, 1, by simp, ?_⟩
        simp [ev, Algebra.algebraMap_eq_smul_one, Subfield.smul_def]
      · exact ⟨X, 1, by simp, by simp [ev]⟩
    exact fun y => hLS y.2
  let w : ℂ :=
    if IsAlgebraic K z then
      -coeffDeriv d z (minpoly K z) / ev (derivative (minpoly K z))
    else w₀
  have hker : ∀ f : K[X], ev f = 0 → polyDerivAt d z w f = 0 := by
    intro f hf
    by_cases halg : IsAlgebraic K z
    · have hmin : minpoly K z ∣ f := minpoly.dvd K z hf
      rcases hmin with ⟨q, rfl⟩
      have hsep : (minpoly K z).Separable :=
        IsAlgebraic.isIntegral halg |> minpoly.irreducible |> Irreducible.separable
      have hderiv_ne : ev (derivative (minpoly K z)) ≠ 0 := by
        intro h0
        have hdvd : minpoly K z ∣ derivative (minpoly K z) := minpoly.dvd K z h0
        rcases hsep with ⟨u, v, huv⟩
        have h1 : minpoly K z ∣ 1 :=
          huv ▸ dvd_add (dvd_mul_left _ u) (dvd_mul_of_dvd_right hdvd v)
        exact (minpoly.irreducible (IsAlgebraic.isIntegral halg)).not_isUnit (isUnit_of_dvd_one h1)
      have hmp : polyDerivAt d z w (minpoly K z) = 0 := by
        simp only [polyDerivAt, w, if_pos halg, ev] at hderiv_ne ⊢
        field_simp [hderiv_ne]; ring
      rw [polyDerivAt_mul, minpoly.aeval K z, hmp, zero_mul, mul_zero, add_zero]
    · have hf0 : f = 0 := by
        by_contra hne
        exact halg ⟨f, hne, hf⟩
      rw [hf0, ← C.map_zero]
      exact (polyDerivAt_C d z w 0).trans d.map_zero
  let fracVal (p q : K[X]) : ℂ :=
    (ev q * polyDerivAt d z w p - ev p * polyDerivAt d z w q) / ev q ^ 2
  have hwd : ∀ p₁ q₁ p₂ q₂ : K[X], ev q₁ ≠ 0 → ev q₂ ≠ 0 →
      ev p₁ / ev q₁ = ev p₂ / ev q₂ → fracVal p₁ q₁ = fracVal p₂ q₂ := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ heq
    have hmul : ev (p₁ * q₂ - p₂ * q₁) = 0 := by
      simp only [map_sub, map_mul]
      exact sub_eq_zero.mpr ((div_eq_div_iff hq₁ hq₂).mp heq)
    have hd0 := hker _ hmul
    rw [show p₁ * q₂ - p₂ * q₁ = p₁ * q₂ + C (-1 : K) * (p₂ * q₁) by simp [sub_eq_add_neg],
      polyDerivAt_add, polyDerivAt_mul, polyDerivAt_mul, polyDerivAt_mul,
      polyDerivAt_C, d.map_neg, d.map_one, neg_zero] at hd0
    simp only [map_neg, map_one, map_mul, mul_zero, add_zero] at hd0
    have hrel : ev p₁ * polyDerivAt d z w q₂ + ev q₂ * polyDerivAt d z w p₁ =
        ev p₂ * polyDerivAt d z w q₁ + ev q₁ * polyDerivAt d z w p₂ := by
      linear_combination hd0
    have hpeq : ev p₁ * ev q₂ = ev p₂ * ev q₁ := (div_eq_div_iff hq₁ hq₂).mp heq
    simp only [fracVal]
    rw [div_eq_div_iff (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂)]
    linear_combination (ev q₁ * ev q₂) * hrel -
      (polyDerivAt d z w q₁ * ev q₂ + ev q₁ * polyDerivAt d z w q₂) * hpeq
  let fn (y : L) : ℂ :=
    fracVal (Classical.choose (hrange y)) (Classical.choose (Classical.choose_spec (hrange y)))
  have hfn : ∀ (y : L) (p q : K[X]), ev q ≠ 0 → (y : ℂ) = ev p / ev q → fn y = fracVal p q := by
    intro y p q hq hy
    have hspec := Classical.choose_spec (Classical.choose_spec (hrange y))
    exact hwd _ _ p q hspec.1 hq (hspec.2.symm.trans hy)
  let d' : SubDeriv L :=
    { toFun := fn
      map_add' := fun x y => by
        obtain ⟨p₁, q₁, hq₁, hx⟩ := hrange x
        obtain ⟨p₂, q₂, hq₂, hy⟩ := hrange y
        have hsum : ((x + y : L) : ℂ) = ev (p₁ * q₂ + p₂ * q₁) / ev (q₁ * q₂) := by
          rw [Subfield.coe_add, hx, hy, div_add_div _ _ hq₁ hq₂]
          simp only [map_add, map_mul]; ring
        rw [hfn x p₁ q₁ hq₁ hx, hfn y p₂ q₂ hq₂ hy,
          hfn (x + y) (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) (by simp [map_mul, hq₁, hq₂]) hsum]
        simp only [fracVal, polyDerivAt_add, polyDerivAt_mul, map_add, map_mul]
        field_simp [hq₁, hq₂]; ring
      map_mul' := fun x y => by
        obtain ⟨p₁, q₁, hq₁, hx⟩ := hrange x
        obtain ⟨p₂, q₂, hq₂, hy⟩ := hrange y
        rw [hfn x p₁ q₁ hq₁ hx, hfn y p₂ q₂ hq₂ hy,
          hfn (x * y) (p₁ * p₂) (q₁ * q₂) (by simp [map_mul, hq₁, hq₂])
            (by simp [hx, hy, map_mul, div_mul_div_comm]), hx, hy]
        simp only [fracVal, polyDerivAt_mul, map_mul]
        field_simp [hq₁, hq₂]; ring }
  refine ⟨L, d', hKL, hzL, ?_, ?_⟩
  · intro x
    have hx := hfn ⟨x.1, hKL x.2⟩ (C x) 1 (by simp)
      (by simp [ev, Algebra.algebraMap_eq_smul_one, Subfield.smul_def])
    have h1 : polyDerivAt d z w 1 = 0 := by
      rw [← C.map_one]; exact (polyDerivAt_C d z w 1).trans d.map_one
    simp [d', hx, fracVal, polyDerivAt_C, h1]
  · intro htr
    have hz := hfn ⟨z, hzL⟩ X 1 (by simp) (by simp [ev])
    have h1 : polyDerivAt d z w 1 = 0 := by
      rw [← C.map_one]; exact (polyDerivAt_C d z w 1).trans d.map_one
    have hv : d'.toFun ⟨z, hzL⟩ = w := by simp [d', hz, fracVal, polyDerivAt_X, h1]
    exact hv.trans (if_neg htr)

/-- Any subfield derivation `d : K → ℂ` extends to a global derivation `D : ℂ → ℂ`. -/
private theorem extend_to_complex {K₀ : Subfield ℂ} (d₀ : SubDeriv K₀) :
    ∃ D : ℂ → ℂ,
      (∀ x y, D (x + y) = D x + D y) ∧
      (∀ x y, D (x * y) = x * D y + y * D x) ∧
      (∀ x : K₀, D x.1 = d₀.toFun x) := by
  let Ext := { p : Σ K : Subfield ℂ, SubDeriv K //
    ∃ h : K₀ ≤ p.1, ∀ x : K₀, p.2.toFun ⟨x.1, h x.2⟩ = d₀.toFun x }
  let leExt (p q : Ext) : Prop :=
    ∃ h : p.1.1 ≤ q.1.1, ∀ x : p.1.1, q.1.2.toFun ⟨x.1, h x.2⟩ = p.1.2.toFun x
  have hchain : ∀ c : Set Ext, IsChain leExt c → ∃ ub : Ext, ∀ a ∈ c, leExt a ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have hdir : DirectedOn (fun p q : Ext => p.1.1 ≤ q.1.1) c := by
        intro p hp q hq
        by_cases hpq : p = q
        · exact ⟨p, hp, hpq ▸ le_rfl, hpq ▸ le_rfl⟩
        · rcases hc hp hq hpq with ⟨h, _⟩ | ⟨h, _⟩
          · exact ⟨q, hq, h, le_rfl⟩
          · exact ⟨p, hp, le_rfl, h⟩
      let U : Subfield ℂ :=
        { carrier := ⋃ p ∈ c, (p.1.1 : Set ℂ)
          mul_mem' := by
            intro x y hx hy
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
            obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
            obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
            exact Set.mem_iUnion₂.mpr ⟨r, hr, r.1.1.mul_mem (hpr hxp) (hqr hyq)⟩
          one_mem' := Set.mem_iUnion₂.mpr ⟨a₀, ha₀, a₀.1.1.one_mem⟩
          add_mem' := by
            intro x y hx hy
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
            obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
            obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
            exact Set.mem_iUnion₂.mpr ⟨r, hr, r.1.1.add_mem (hpr hxp) (hqr hyq)⟩
          zero_mem' := Set.mem_iUnion₂.mpr ⟨a₀, ha₀, a₀.1.1.zero_mem⟩
          neg_mem' := by
            intro x hx
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_iUnion₂.mpr ⟨p, hp, p.1.1.neg_mem hxp⟩
          inv_mem' := by
            intro x hx
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_iUnion₂.mpr ⟨p, hp, p.1.1.inv_mem hxp⟩ }
      have hagree : ∀ (p q : Ext), p ∈ c → q ∈ c → ∀ (u : ℂ) (hp' : u ∈ p.1.1) (hq' : u ∈ q.1.1),
          p.1.2.toFun ⟨u, hp'⟩ = q.1.2.toFun ⟨u, hq'⟩ := by
        intro p q hp hq u hp' hq'
        by_cases hpq : p = q
        · subst hpq; rfl
        · rcases hc hp hq hpq with ⟨h, heq⟩ | ⟨h, heq⟩
          · exact (heq ⟨u, hp'⟩).symm
          · exact heq ⟨u, hq'⟩
      let g (x : U) : ℂ :=
        let h := Set.mem_iUnion₂.mp x.2
        let p := Classical.choose h
        let hp := Classical.choose_spec h
        p.1.2.toFun ⟨x.1, Classical.choose_spec hp⟩
      have hg : ∀ (p : Ext) (hp : p ∈ c) (u : ℂ) (hu : u ∈ p.1.1),
          g ⟨u, Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩⟩ = p.1.2.toFun ⟨u, hu⟩ := by
        intro p hp u hu
        have h := Set.mem_iUnion₂.mp (show u ∈ (U : Set ℂ) from Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩)
        exact hagree _ p (Classical.choose (Classical.choose_spec h)) hp u _ hu
      let dU : SubDeriv U :=
        { toFun := g
          map_add' := fun x y => by
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp x.2
            obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp y.2
            obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
            have hxy : x + y = ⟨x.1 + y.1, Set.mem_iUnion₂.mpr
                ⟨r, hr, r.1.1.add_mem (hpr hxp) (hqr hyq)⟩⟩ := rfl
            rw [hxy, hg r hr (x.1 + y.1) (r.1.1.add_mem (hpr hxp) (hqr hyq)),
              hg r hr x.1 (hpr hxp), hg r hr y.1 (hqr hyq)]
            exact r.1.2.map_add' ⟨x.1, hpr hxp⟩ ⟨y.1, hqr hyq⟩
          map_mul' := fun x y => by
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp x.2
            obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp y.2
            obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
            have hxy : x * y = ⟨x.1 * y.1, Set.mem_iUnion₂.mpr
                ⟨r, hr, r.1.1.mul_mem (hpr hxp) (hqr hyq)⟩⟩ := rfl
            rw [hxy, hg r hr (x.1 * y.1) (r.1.1.mul_mem (hpr hxp) (hqr hyq)),
              hg r hr x.1 (hpr hxp), hg r hr y.1 (hqr hyq)]
            exact r.1.2.map_mul' ⟨x.1, hpr hxp⟩ ⟨y.1, hqr hyq⟩ }
      obtain ⟨hK₀a, heqa⟩ := a₀.2
      have hK₀U : K₀ ≤ U := fun u hu => Set.mem_iUnion₂.mpr ⟨a₀, ha₀, hK₀a hu⟩
      refine ⟨⟨⟨U, dU⟩, hK₀U, fun x => (hg a₀ ha₀ x.1 (hK₀a x.2)).trans (heqa x)⟩, ?_⟩
      intro p hp
      exact ⟨fun u hu => Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩, fun x => hg p hp x.1 x.2⟩
    · refine ⟨⟨⟨K₀, d₀⟩, le_rfl, fun _ => rfl⟩, fun _ ha => (hne ⟨_, ha⟩).elim⟩
  obtain ⟨m, hm⟩ := @zorn_le Ext
    { le := leExt
      le_refl := fun _ => ⟨le_rfl, fun _ => rfl⟩
      le_trans := fun _ _ _ ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ =>
        ⟨h₁.trans h₂, fun x => (e₂ ⟨x.1, h₁ x.2⟩).trans (e₁ x)⟩ } hchain
  have hmem : ∀ z : ℂ, z ∈ m.1.1 := by
    intro z
    by_contra hz
    obtain ⟨L, d', hML, hzL, hext, _⟩ := extendOne m.1.2 z 0
    obtain ⟨hK₀m, heqm⟩ := m.2
    let m' : Ext := ⟨⟨L, d'⟩, hK₀m.trans hML, fun x => (hext ⟨x.1, hK₀m x.2⟩).trans (heqm x)⟩
    obtain ⟨hLm, _⟩ := hm (show leExt m m' from ⟨hML, hext⟩)
    exact hz (hLm hzL)
  refine ⟨fun z => m.1.2.toFun ⟨z, hmem z⟩,
    fun x y => m.1.2.map_add' ⟨x, hmem x⟩ ⟨y, hmem y⟩,
    fun x y => m.1.2.map_mul' ⟨x, hmem x⟩ ⟨y, hmem y⟩, ?_⟩
  obtain ⟨_, heq⟩ := m.2
  exact fun x => heq x

/-- Uncountability of `ℝ` via nested trisected intervals. -/
private lemma real_not_countable : ¬ Countable ℝ := by
  classical
  intro hc
  obtain ⟨g, hg⟩ := exists_injective_nat ℝ
  let f (m : ℕ) : ℝ := if h : ∃ r : ℝ, g r = m then Classical.choose h else 0
  have hf : Function.Surjective f := fun r => by
    have hex : ∃ s : ℝ, g s = g r := ⟨r, rfl⟩
    exact ⟨g r, (dif_pos hex).trans (hg (Classical.choose_spec hex))⟩
  let step (m : ℕ) (ab : ℝ × ℝ) : ℝ × ℝ :=
    if f m ≤ (2 * ab.1 + ab.2) / 3 then ((ab.1 + 2 * ab.2) / 3, ab.2)
    else (ab.1, (2 * ab.1 + ab.2) / 3)
  let seq : ℕ → ℝ × ℝ := fun m => Nat.rec (0, 1) step m
  have hlen : ∀ m, (seq m).2 - (seq m).1 = (1 / 3 : ℝ) ^ m := by
    intro m; induction m with
    | zero => norm_num [seq]
    | succ m ih =>
      simp only [seq, step]; split_ifs <;> (rw [pow_succ]; linarith)
  have hmono : ∀ m, (seq m).1 ≤ (seq (m + 1)).1 ∧ (seq (m + 1)).2 ≤ (seq m).2 := fun m => by
    have hpos : (0 : ℝ) < (seq m).2 - (seq m).1 := by rw [hlen]; positivity
    simp only [seq, step]; split_ifs <;> constructor <;> linarith
  have ha_mono : Monotone (fun m => (seq m).1) := monotone_nat_of_le_succ fun m => (hmono m).1
  have hb_anti : Antitone (fun m => (seq m).2) := fun j k hjk => by
    have hm : Monotone (fun m => -(seq m).2) :=
      monotone_nat_of_le_succ fun m => neg_le_neg (hmono m).2
    exact neg_le_neg_iff.mp (hm hjk)
  have hab : ∀ j k, (seq j).1 ≤ (seq k).2 := fun j k => by
    have hmid : (seq (max j k)).1 ≤ (seq (max j k)).2 := by
      have : (0 : ℝ) < (seq (max j k)).2 - (seq (max j k)).1 := by rw [hlen]; positivity
      linarith
    exact (ha_mono (le_max_left j k)).trans (hmid.trans (hb_anti (le_max_right j k)))
  let x : ℝ := sSup (Set.range fun m => (seq m).1)
  have hbdd : BddAbove (Set.range fun m => (seq m).1) :=
    ⟨(seq 0).2, by rintro _ ⟨j, rfl⟩; exact hab j 0⟩
  have hax : ∀ m, (seq m).1 ≤ x := fun m => le_csSup hbdd ⟨m, rfl⟩
  have hxb : ∀ m, x ≤ (seq m).2 := fun m => csSup_le ⟨(seq 0).1, ⟨0, rfl⟩⟩
    (by rintro _ ⟨j, rfl⟩; exact hab j m)
  obtain ⟨m, hfm⟩ := hf x
  rw [← hfm] at hax hxb
  have h1 := hax (m + 1); have h2 := hxb (m + 1)
  have hpos : (0 : ℝ) < (seq m).2 - (seq m).1 := by rw [hlen]; positivity
  simp only [seq, step] at h1 h2
  split_ifs at h1 h2 <;> linarith

/-- Countability of `K[X]` for any countable subfield `K`. -/
private lemma countable_poly {K : Subfield ℂ} (hK : Countable K) : Countable (Polynomial K) := by
  have : Countable K := hK
  let encode : ∀ m : ℕ, {p : Polynomial K // p.natDegree < m} → (Fin m → K) :=
    fun _ p i => p.1.coeff i.1
  have hinj : ∀ m, Function.Injective (encode m) := fun m p q h => by
    refine Subtype.ext (Polynomial.ext fun k => ?_)
    by_cases hk : k < m
    · exact congrFun h ⟨k, hk⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p.2.trans_le (Nat.le_of_not_lt hk)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (q.2.trans_le (Nat.le_of_not_lt hk))]
  have hcnt : ∀ m, Countable {p : Polynomial K // p.natDegree < m} :=
    fun m => (hinj m).countable
  have hsurj : Function.Surjective
      (fun x : Σ m : ℕ, {p : Polynomial K // p.natDegree < m} => x.2.1) :=
    fun p => ⟨⟨p.natDegree + 1, ⟨p, Nat.lt_succ_self _⟩⟩, rfl⟩
  exact hsurj.countable

/-- Countability of `Subfield.closure ((K : Set ℂ) ∪ {z})` when `K` is countable. -/
private lemma countable_adjoin_one (K : Subfield ℂ) (hK : Countable K) (z : ℂ) :
    Countable (Subfield.closure ((K : Set ℂ) ∪ {z})) := by
  have : Countable (Polynomial K) := countable_poly hK
  let ev : Polynomial K →ₐ[K] ℂ := Polynomial.aeval z
  let S : Subfield ℂ :=
    { carrier := {u : ℂ | ∃ p q : Polynomial K, ev q ≠ 0 ∧ u = ev p / ev q}
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, by simp [map_mul, hq₁, hq₂], by simp [map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [map_mul, hq₁, hq₂],
          by rw [div_add_div _ _ hq₁ hq₂]; simp only [map_add, map_mul]; ring⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by rintro _ ⟨p, q, hq, rfl⟩; exact ⟨-p, q, hq, by simp [map_neg, neg_div]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : ev p = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, inv_div (ev p) (ev q)⟩ }
  have hLS : Subfield.closure ((K : Set ℂ) ∪ {z}) ≤ S := Subfield.closure_le.mpr fun u hu => by
    rcases hu with huK | rfl
    · exact ⟨Polynomial.C ⟨u, huK⟩, 1, by simp,
        by simp [ev, Algebra.algebraMap_eq_smul_one, Subfield.smul_def]⟩
    · exact ⟨Polynomial.X, 1, by simp, by simp [ev]⟩
  have hS : (S : Set ℂ).Countable := by
    have hsub : (S : Set ℂ) ⊆ Set.range (fun pq : Polynomial K × Polynomial K => ev pq.1 / ev pq.2) :=
      fun _ ⟨p, q, _, hu⟩ => ⟨(p, q), hu.symm⟩
    exact (Set.countable_range _).mono hsub
  exact Set.countable_coe_iff.mpr (hS.mono hLS)

/-- Every countable subfield `K` of `ℂ` admits an element `z : ℂ` transcendental over `K`. -/
private lemma exists_transcendental_over (K : Subfield ℂ) (hK : Countable K) :
    ∃ z : ℂ, ¬ IsAlgebraic K z := by
  classical
  have : Countable (Polynomial K) := countable_poly hK
  have halg_cnt : ({z : ℂ | IsAlgebraic K z}).Countable := by
    have hsub : {z : ℂ | IsAlgebraic K z} ⊆
        ⋃ p : {q : Polynomial K // q ≠ 0}, ((p.1.map (algebraMap K ℂ)).roots.toFinset : Set ℂ) := by
      intro z ⟨p, hp, hpz⟩
      refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ?_)⟩
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp)]
      simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hpz
    exact (Set.countable_iUnion fun _ => Finset.countable_toSet _).mono hsub
  by_contra hall
  have hC : (Set.univ : Set ℂ).Countable := halg_cnt.mono fun z _ => by
    by_contra hna; exact hall ⟨z, hna⟩
  have : Countable ℂ := Set.countable_univ_iff.mp hC
  exact real_not_countable (Function.Injective.countable Complex.ofReal_injective)

/-- Existence of `a, b ∈ ℂˣ` and two derivations `D₁, D₂ : ℂ → ℂ` with
`D₁ a = 1, D₁ b = 0, D₂ a = 0, D₂ b = 1`. -/
private lemma exists_two_derivations :
    ∃ (a b : ℂ) (D₁ D₂ : ℂ → ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧
      (∀ x y, D₁ (x + y) = D₁ x + D₁ y) ∧ (∀ x y, D₁ (x * y) = x * D₁ y + y * D₁ x) ∧
      (∀ x y, D₂ (x + y) = D₂ x + D₂ y) ∧ (∀ x y, D₂ (x * y) = x * D₂ y + y * D₂ x) ∧
      D₁ a = 1 ∧ D₁ b = 0 ∧ D₂ a = 0 ∧ D₂ b = 1 := by
  let K₀ : Subfield ℂ := ⊥
  have hcnt₀ : Countable K₀ := by
    let Qsub : Subfield ℂ := (Rat.castHom ℂ).fieldRange
    have hle : K₀ ≤ Qsub := bot_le
    have hQ : (Qsub : Set ℂ).Countable := Set.countable_range (Rat.castHom ℂ)
    exact Set.countable_coe_iff.mpr (hQ.mono hle)
  let d₀ : SubDeriv K₀ := ⟨fun _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩
  obtain ⟨a, ha⟩ := exists_transcendental_over K₀ hcnt₀
  have ha0 : a ≠ 0 := fun h => ha (h ▸ isAlgebraic_zero)
  let e1 := extendOne d₀ a 1
  let e2 := extendOne d₀ a 0
  have he1_fst : e1.1 = Subfield.closure ((K₀ : Set ℂ) ∪ {a}) := rfl
  have he2_fst : e2.1 = Subfield.closure ((K₀ : Set ℂ) ∪ {a}) := rfl
  have hcnt₁ : Countable e1.1 := he1_fst ▸ countable_adjoin_one K₀ hcnt₀ a
  obtain ⟨b, hb⟩ := exists_transcendental_over e1.1 hcnt₁
  have hb0 : b ≠ 0 := fun h => hb (h ▸ isAlgebraic_zero)
  obtain ⟨_, ha₁, _, hda₁⟩ := e1.2.2
  obtain ⟨_, ha₁', _, hda₂⟩ := e2.2.2
  obtain ⟨K₂, d₁b, h12, hb₂, hext₁, hdb₁⟩ := extendOne e1.2.1 b 0
  obtain ⟨K₂', d₂b, h12', hb₂', hext₂, hdb₂⟩ := extendOne e2.2.1 b 1
  obtain ⟨D₁, hD₁a, hD₁m, hD₁e⟩ := extend_to_complex d₁b
  obtain ⟨D₂, hD₂a, hD₂m, hD₂e⟩ := extend_to_complex d₂b
  have hb' : ¬ IsAlgebraic e2.1 b := (he2_fst.trans he1_fst.symm) ▸ hb
  refine ⟨a, b, D₁, D₂, ha0, hb0, hD₁a, hD₁m, hD₂a, hD₂m, ?_, ?_, ?_, ?_⟩
  · exact (hD₁e ⟨a, h12 ha₁⟩).trans ((hext₁ ⟨a, ha₁⟩).trans (hda₁ ha))
  · exact (hD₁e ⟨b, hb₂⟩).trans (hdb₁ hb)
  · exact (hD₂e ⟨a, h12' ha₁'⟩).trans ((hext₂ ⟨a, ha₁'⟩).trans (hda₂ ha))
  · exact (hD₂e ⟨b, hb₂'⟩).trans (hdb₂ hb')

/-! ### Step 2: Perfectness of `SL_n(ℂ)` for `n ≥ 4` -/

private lemma sl_perfect :
    ∀ g : Matrix.SpecialLinearGroup (Fin 4) ℂ,
      g ∈ ⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 4) ℂ)),
        (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 4) ℂ))⁆ := by
  let n : ℕ := 4
  have hn : 4 ≤ n := le_rfl
  let G := Matrix.SpecialLinearGroup (Fin n) ℂ
  let C : Subgroup G := ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
  let tv (i j : Fin n) (hij : i ≠ j) (c : ℂ) : G :=
    ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j hij c⟩
  have hsn : ∀ (a b c d : Fin n) (hbc : b ≠ c) (x y : ℂ),
      Matrix.single a b x * Matrix.single c d y = 0 := fun _ b c _ hbc _ _ => by
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [Matrix.single_apply]
    by_cases hbm : b = m
    · have hcm : c ≠ m := fun h => hbc (hbm.trans h.symm)
      simp [hcm]
    · simp [hbm]
  have htv_mul : ∀ i j (hij : i ≠ j) (c d : ℂ), tv i j hij c * tv i j hij d = tv i j hij (c + d) :=
    fun i j hij c d => Subtype.ext <| by
      change (1 + Matrix.single i j c) * (1 + Matrix.single i j d) = 1 + Matrix.single i j (c + d)
      simp only [add_mul, mul_add, one_mul, mul_one, hsn i j i j hij.symm, Matrix.single_add]
      abel
  have htv_inv : ∀ i j (hij : i ≠ j) (c : ℂ), (tv i j hij c)⁻¹ = tv i j hij (-c) := fun i j hij c =>
    inv_eq_of_mul_eq_one_right <| (htv_mul i j hij c (-c)).trans <| Subtype.ext <| by
      simp [tv, Matrix.transvection]
  have htv_mem : ∀ i j (hij : i ≠ j) (c : ℂ), tv i j hij c ∈ C := by
    intro i j hij c
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
      obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({i, j} : Finset (Fin n))) (t := Finset.univ) (by
          have hle : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          simp [n]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk.2⟩
    have hcomm : ⁅tv i k hki.symm c, tv k j hkj 1⁆ = tv i j hij c := by
      rw [commutatorElement_def, htv_inv i k hki.symm c, htv_inv k j hkj 1]
      refine Subtype.ext ?_
      change (1 + Matrix.single i k c) * (1 + Matrix.single k j 1) *
        (1 + Matrix.single i k (-c)) * (1 + Matrix.single k j (-1)) = 1 + Matrix.single i j c
      have s1 : (1 + Matrix.single i k c) * (1 + Matrix.single k j (1 : ℂ)) =
          1 + Matrix.single i k c + Matrix.single k j 1 + Matrix.single i j c := by
        simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same, mul_one]
        abel
      have s2 : (1 + Matrix.single i k (-c)) * (1 + Matrix.single k j (-1 : ℂ)) =
          1 + Matrix.single i k (-c) + Matrix.single k j (-1) + Matrix.single i j c := by
        simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same, neg_mul_neg,
          mul_one]
        abel
      rw [mul_assoc (_ * _), s1, s2]
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
        hsn _ k i _ hki, hsn _ j k _ hkj.symm, hsn _ j i _ hij.symm, mul_neg, mul_one]
      have hneg : ∀ (a b : Fin n) (x : ℂ),
          Matrix.single a b x + Matrix.single a b (-x) = 0 := fun a b x => by
        rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
      have hc1 := hneg i k c
      have hc2 := hneg k j 1
      have hc3 := hneg i j c
      calc _ = 1 + (Matrix.single i k c + Matrix.single i k (-c)) +
            (Matrix.single k j 1 + Matrix.single k j (-1)) +
            (Matrix.single i j c + Matrix.single i j (-c)) + Matrix.single i j c := by abel
        _ = 1 + Matrix.single i j c := by rw [hc1, hc2, hc3]; abel
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hts : ∀ t : Matrix.TransvectionStruct (Fin n) ℂ,
      (⟨t.toMatrix, t.det⟩ : G) ∈ C := fun t => htv_mem t.i t.j t.hij t.c
  have hdet_list : ∀ L : List (Matrix.TransvectionStruct (Fin n) ℂ),
      (L.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 := by
    intro L; induction L with
    | nil => simp
    | cons t ts ih => simp [Matrix.det_mul, t.det, ih]
  have hlist : ∀ L : List (Matrix.TransvectionStruct (Fin n) ℂ),
      (⟨(L.map Matrix.TransvectionStruct.toMatrix).prod, hdet_list L⟩ : G) ∈ C := by
    intro L
    induction L with
    | nil => exact C.one_mem
    | cons t ts ih =>
      let a : G := ⟨t.toMatrix, t.det⟩
      let b : G := ⟨(ts.map Matrix.TransvectionStruct.toMatrix).prod, hdet_list ts⟩
      have heq : (⟨((t :: ts).map Matrix.TransvectionStruct.toMatrix).prod, hdet_list (t :: ts)⟩ : G) =
          a * b := Subtype.ext rfl
      rw [heq]
      exact C.mul_mem (hts t) ih
  -- Whitehead lemma: `diag(..., i ↦ u, ..., j ↦ u⁻¹, ...) ∈ C` for `u ≠ 0`, `i ≠ j`.
  have hdiag2 : ∀ (i j : Fin n) (hij : i ≠ j) (u : ℂ) (hu : u ≠ 0),
      (⟨Matrix.diagonal (Function.update (Function.update (1 : Fin n → ℂ) i u) j u⁻¹), by
        rw [Matrix.det_diagonal]
        have hp : ∏ k : Fin n, Function.update (Function.update (1 : Fin n → ℂ) i u) j u⁻¹ k =
            u * u⁻¹ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            Function.update_self,
            ← Finset.mul_prod_erase (Finset.univ.erase j) _
              (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
            Function.update_of_ne hij, Function.update_self]
          have h1 : ∏ k ∈ (Finset.univ.erase j).erase i,
              Function.update (Function.update (1 : Fin n → ℂ) i u) j u⁻¹ k = 1 :=
            Finset.prod_eq_one fun k hk => by
              simp only [Finset.mem_erase] at hk
              rw [Function.update_of_ne hk.2.1, Function.update_of_ne hk.1]; rfl
          rw [h1, mul_one, mul_comm]
        exact hp.trans (mul_inv_cancel₀ hu)⟩ : G) ∈ C := by
    intro i j hij u hu
    -- w(u) = e_{ij}(u) e_{ji}(-u⁻¹) e_{ij}(u), and diag(u, u⁻¹) = w(u) w(-1)
    let w (v : ℂ) (hv : v ≠ 0) : G :=
      tv i j hij v * tv j i hij.symm (-v⁻¹) * tv i j hij v
    have hw : ∀ v (hv : v ≠ 0), w v hv ∈ C := fun v hv =>
      C.mul_mem (C.mul_mem (htv_mem i j hij v) (htv_mem j i hij.symm (-v⁻¹))) (htv_mem i j hij v)
    have hw_mat : ∀ v (hv : v ≠ 0), ((w v hv : G) : Matrix (Fin n) (Fin n) ℂ) =
        1 - Matrix.single i i 1 - Matrix.single j j 1 +
          Matrix.single i j v - Matrix.single j i v⁻¹ := fun v hv => by
      have hss : ∀ (a b c : Fin n) (x y : ℂ),
          Matrix.single a b x * Matrix.single b c y = Matrix.single a c (x * y) :=
        fun a b c x y => Matrix.single_mul_single_same x a b c y
      have hsneg : ∀ (a b : Fin n) (x : ℂ), Matrix.single a b (-x) = -Matrix.single a b x :=
        fun a b x => eq_neg_of_add_eq_zero_left <| by
          rw [← Matrix.single_add, neg_add_cancel, Matrix.single_zero]
      change (1 + Matrix.single i j v) * (1 + Matrix.single j i (-v⁻¹)) *
        (1 + Matrix.single i j v) = _
      have p1 : (1 + Matrix.single i j v) * (1 + Matrix.single j i (-v⁻¹)) =
          1 + Matrix.single i j v - Matrix.single j i v⁻¹ - Matrix.single i i 1 := by
        simp only [add_mul, mul_add, one_mul, mul_one, hss, mul_neg, mul_inv_cancel₀ hv,
          hsneg, sub_eq_add_neg]
        abel
      rw [p1]
      simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, one_mul, mul_one, hss,
        hsn i j i j hij.symm, inv_mul_cancel₀ hv]
      abel
    have heq : ((w u hu * w (-1) (by norm_num) : G) : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (Function.update (Function.update (1 : Fin n → ℂ) i u) j u⁻¹) := by
      have hss : ∀ (a b c : Fin n) (x y : ℂ),
          Matrix.single a b x * Matrix.single b c y = Matrix.single a c (x * y) :=
        fun a b c x y => Matrix.single_mul_single_same x a b c y
      change ((w u hu : G) : Matrix (Fin n) (Fin n) ℂ) *
        ((w (-1) (by norm_num) : G) : Matrix (Fin n) (Fin n) ℂ) = _
      rw [hw_mat u hu, hw_mat (-1) (by norm_num)]
      have hprod : (1 - Matrix.single i i (1 : ℂ) - Matrix.single j j 1 +
            Matrix.single i j u - Matrix.single j i u⁻¹) *
          (1 - Matrix.single i i 1 - Matrix.single j j 1 +
            Matrix.single i j (-1) - Matrix.single j i (-1)⁻¹) =
          1 - Matrix.single i i 1 - Matrix.single j j 1 +
            Matrix.single i i u + Matrix.single j j u⁻¹ := by
        have hm1 : (-1 : ℂ)⁻¹ = -1 := by norm_num
        rw [hm1]
        have hsneg : ∀ (a b : Fin n) (x : ℂ), Matrix.single a b (-x) = -Matrix.single a b x :=
          fun a b x => eq_neg_of_add_eq_zero_left <| by
            rw [← Matrix.single_add, neg_add_cancel, Matrix.single_zero]
        simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one,
          hss, hsn _ i j _ hij, hsn _ j i _ hij.symm, hsneg, neg_neg]
        abel
      rw [hprod]
      ext r s
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply,
        Matrix.diagonal_apply]
      by_cases hrs : r = s
      · subst hrs
        by_cases hri : r = i
        · subst hri; simp [hij, hij.symm, Function.update_of_ne]
        · by_cases hrj : r = j
          · subst hrj; simp [hij]
          · simp [hri, hrj, Ne.symm hri, Ne.symm hrj, Function.update_of_ne]
      · have h1 : ¬ (i = r ∧ i = s) := fun h => hrs (h.1.symm.trans h.2)
        have h2 : ¬ (j = r ∧ j = s) := fun h => hrs (h.1.symm.trans h.2)
        simp [hrs, h1, h2]
    suffices ∀ g : G, (g : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (Function.update (Function.update (1 : Fin n → ℂ) i u) j u⁻¹) → g ∈ C from
      this _ rfl
    intro g hg
    have hge : g = w u hu * w (-1) (by norm_num) := Subtype.ext (hg.trans heq.symm)
    rw [hge]
    exact C.mul_mem (hw u hu) (hw (-1) (by norm_num))
  have hdiag : ∀ (d : Fin n → ℂ) (hd : ∏ k, d k = 1),
      (⟨Matrix.diagonal d, Matrix.det_diagonal.trans hd⟩ : G) ∈ C := by
    intro d hd
    let bad (e : Fin n → ℂ) : Finset (Fin n) :=
      Finset.univ.filter fun k => k ≠ (0 : Fin n) ∧ e k ≠ 1
    suffices ∀ m : ℕ, ∀ (d : Fin n → ℂ) (hd : ∏ k, d k = 1), (bad d).card ≤ m →
        (⟨Matrix.diagonal d, Matrix.det_diagonal.trans hd⟩ : G) ∈ C from
      this n d hd ((Finset.card_le_univ _).trans (by simp [n]))
    intro m; induction m with
    | zero =>
      intro d hd h0
      have hall : ∀ k : Fin n, k ≠ 0 → d k = 1 := fun k hk => by
        by_contra hne
        have : k ∈ bad d := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, hne⟩
        have := Finset.card_pos.mpr ⟨k, this⟩
        omega
      have hd0 : d 0 = 1 := by
        have hp := hd
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
          Finset.prod_eq_one fun k hk => hall k (Finset.mem_erase.mp hk).1, mul_one] at hp
        exact hp
      have h1 : (⟨Matrix.diagonal d, Matrix.det_diagonal.trans hd⟩ : G) = (1 : G) :=
        Subtype.ext (Matrix.diagonal_eq_one.mpr (funext fun k =>
          if hk : k = 0 then hk ▸ hd0 else hall k hk))
      rw [h1]; exact C.one_mem
    | succ m ih =>
      intro d hd hcard
      by_cases hex : ∃ j : Fin n, j ≠ 0 ∧ d j ≠ 1
      · obtain ⟨j, hj0, hdj⟩ := hex
        have hdj0 : d j ≠ 0 := fun h0 =>
          one_ne_zero (hd.symm.trans (Finset.prod_eq_zero (Finset.mem_univ j) h0))
        let f := Function.update (Function.update (1 : Fin n → ℂ) j (d j)) 0 (d j)⁻¹
        let d' : Fin n → ℂ := fun k => d k * (f k)⁻¹
        have hfG := hdiag2 j 0 hj0 (d j) hdj0
        have hf1 : ∏ k, f k = 1 := by
          rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (0 : Fin n))]
          simp only [f, Function.update_self]
          rw [← Finset.mul_prod_erase (Finset.univ.erase 0) _
            (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩),
            Function.update_of_ne hj0, Function.update_self,
            Finset.prod_eq_one fun k hk => by
              simp only [Finset.mem_erase] at hk
              rw [Function.update_of_ne hk.2.1, Function.update_of_ne hk.1]; rfl,
            mul_one, inv_mul_cancel₀ hdj0]
        have hd'1 : ∏ k, d' k = 1 := by
          simp only [d', Finset.prod_mul_distrib, hd, one_mul, Finset.prod_inv_distrib, hf1, inv_one]
        have hss : bad d' ⊂ bad d := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk => ?_, fun heq => ?_⟩
          · obtain ⟨_, hk0, hdk⟩ := Finset.mem_filter.mp hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, ?_⟩
            by_cases hkj : k = j
            · subst hkj; simp [d', f, Function.update_of_ne hj0, mul_inv_cancel₀ hdj0] at hdk
            · simpa [d', f, Function.update_of_ne hk0, Function.update_of_ne hkj] using hdk
          · have hjm : j ∈ bad d' := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hdj⟩
            exact (Finset.mem_filter.mp hjm).2.2
              (by simp [d', f, Function.update_of_ne hj0, mul_inv_cancel₀ hdj0])
        have hlt : (bad d').card ≤ m := Nat.lt_succ_iff.mp ((Finset.card_lt_card hss).trans_le hcard)
        let gd : G := ⟨Matrix.diagonal d, Matrix.det_diagonal.trans hd⟩
        let gd' : G := ⟨Matrix.diagonal d', Matrix.det_diagonal.trans hd'1⟩
        let gf : G := ⟨Matrix.diagonal f, Matrix.det_diagonal.trans hf1⟩
        have hfac : gd = gd' * gf := by
          refine Subtype.ext ?_
          change Matrix.diagonal d = Matrix.diagonal d' * Matrix.diagonal f
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext k
          have hfk : f k ≠ 0 := fun h0 =>
            one_ne_zero (hf1.symm.trans (Finset.prod_eq_zero (Finset.mem_univ k) h0))
          simp [d', inv_mul_cancel_right₀ hfk]
        change gd ∈ C
        rw [hfac]
        exact C.mul_mem (ih d' hd'1 hlt) hfG
      · have hempty : bad d = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
          hex ⟨k, (Finset.mem_filter.mp hk).2⟩
        exact ih d hd (by rw [hempty]; exact Nat.zero_le m)
  intro g
  obtain ⟨L, L', D, hfac⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (g : Matrix (Fin n) (Fin n) ℂ)
  have hdetD : ∏ k, D k = 1 := by
    have hg1 := g.2
    rw [hfac, Matrix.det_mul, Matrix.det_mul, hdet_list L, hdet_list L', Matrix.det_diagonal] at hg1
    simpa using hg1
  let gL : G := ⟨(L.map Matrix.TransvectionStruct.toMatrix).prod, hdet_list L⟩
  let gD : G := ⟨Matrix.diagonal D, Matrix.det_diagonal.trans hdetD⟩
  let gL' : G := ⟨(L'.map Matrix.TransvectionStruct.toMatrix).prod, hdet_list L'⟩
  have hg_eq : g = gL * gD * gL' := Subtype.ext hfac
  rw [hg_eq]
  exact C.mul_mem (C.mul_mem (hlist L) (hdiag D hdetD)) (hlist L')

/-! ### Step 3: Heisenberg–Adjoint linear central extension of `SL_n(ℂ)` -/

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℂ
private abbrev Rep (n : ℕ) := ℂ × Mat n × Mat n × ℂ × (Fin n → ℂ)

private def conjSL {n : ℕ} (g : SL n) (A : Mat n) : Mat n :=
  (g : Mat n) * A * ((g⁻¹ : SL n) : Mat n)

private lemma conjSL_one {n : ℕ} (A : Mat n) : conjSL 1 A = A := by simp [conjSL]

private lemma conjSL_mul {n : ℕ} (g₁ g₂ : SL n) (A : Mat n) :
    conjSL (g₁ * g₂) A = conjSL g₁ (conjSL g₂ A) := by
  simp [conjSL, mul_inv_rev, Matrix.mul_assoc]

private lemma conjSL_add {n : ℕ} (g : SL n) (A B : Mat n) :
    conjSL g (A + B) = conjSL g A + conjSL g B := by
  simp [conjSL, mul_add, add_mul]

private lemma conjSL_smul {n : ℕ} (g : SL n) (c : ℂ) (A : Mat n) :
    conjSL g (c • A) = c • conjSL g A := by
  simp [conjSL]

private lemma sl_mul_inv {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    (g : Matrix (Fin n) (Fin n) ℂ) * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  congrArg Subtype.val (mul_inv_cancel g)

private lemma sl_inv_mul {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  congrArg Subtype.val (inv_mul_cancel g)

private lemma trace_conjSL_mul {n : ℕ} (g : SL n) (X A : Mat n) :
    Matrix.trace (conjSL g X * conjSL g A) = Matrix.trace (X * A) := by
  have hmul : conjSL g X * conjSL g A = (g : Mat n) * (X * A) * ((g⁻¹ : SL n) : Mat n) := by
    simp only [conjSL, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((g⁻¹ : SL n) : Mat n) (g : Mat n), sl_inv_mul g, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl_inv_mul g, Matrix.one_mul]

private noncomputable def phiMap {n : ℕ} (X Y : Mat n) (t : ℂ) (g : SL n) :
    Rep n →ₗ[ℂ] Rep n where
  toFun p :=
    (p.1 + Matrix.trace (X * conjSL g p.2.1 - Y * conjSL g p.2.2.1) + t * p.2.2.2.1,
     conjSL g p.2.1 + p.2.2.2.1 • Y,
     conjSL g p.2.2.1 + p.2.2.2.1 • X,
     p.2.2.2.1,
     (g : Mat n).mulVec p.2.2.2.2)
  map_add' p q := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_)))
    · simp only [Prod.fst_add, Prod.snd_add, conjSL_add, mul_add, Matrix.trace_add,
        Matrix.trace_sub, add_sub_add_comm]
      ring
    · simp only [Prod.snd_add, Prod.fst_add, conjSL_add, add_smul]; abel
    · simp only [Prod.snd_add, Prod.fst_add, conjSL_add, add_smul]; abel
    · simp [Matrix.mulVec_add]
  map_smul' c p := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_)))
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, conjSL_smul, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_smul, RingHom.id_apply]
      ring
    · simp [conjSL_smul, mul_smul]
    · simp [conjSL_smul, mul_smul]
    · simp [Matrix.mulVec_smul]

private lemma phiMap_comp {n : ℕ} (X₁ Y₁ : Mat n) (t₁ : ℂ) (g₁ : SL n)
    (X₂ Y₂ : Mat n) (t₂ : ℂ) (g₂ : SL n) :
    (phiMap X₁ Y₁ t₁ g₁).comp (phiMap X₂ Y₂ t₂ g₂) =
      phiMap (X₁ + conjSL g₁ X₂) (Y₁ + conjSL g₁ Y₂)
        (t₁ + t₂ + Matrix.trace (X₁ * conjSL g₁ Y₂ - Y₁ * conjSL g₁ X₂)) (g₁ * g₂) := by
  refine LinearMap.ext fun p => Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_)))
  · simp only [LinearMap.comp_apply, phiMap, LinearMap.coe_mk, AddHom.coe_mk,
      conjSL_add, conjSL_smul, conjSL_mul, add_mul, mul_add, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [trace_conjSL_mul g₁ X₂ (conjSL g₂ p.2.1), trace_conjSL_mul g₁ Y₂ (conjSL g₂ p.2.2.1)]
    ring
  · simp only [LinearMap.comp_apply, phiMap, LinearMap.coe_mk, AddHom.coe_mk,
      conjSL_add, conjSL_smul, ← conjSL_mul, smul_add]; abel
  · simp only [LinearMap.comp_apply, phiMap, LinearMap.coe_mk, AddHom.coe_mk,
      conjSL_add, conjSL_smul, ← conjSL_mul, smul_add]; abel
  · simp [phiMap, Matrix.mulVec_mulVec]

private lemma phiMap_one {n : ℕ} : phiMap (0 : Mat n) 0 0 1 = LinearMap.id :=
  LinearMap.ext fun p => by simp [phiMap, conjSL_one]

private lemma conjSL_neg_inv {n : ℕ} (g : SL n) (X : Mat n) :
    conjSL g (-conjSL g⁻¹ X) = -X := by
  have h : conjSL g (conjSL g⁻¹ X) = X := by rw [← conjSL_mul, mul_inv_cancel, conjSL_one]
  simpa [conjSL] using congrArg Neg.neg h

private noncomputable def phiEquiv {n : ℕ} (X Y : Mat n) (t : ℂ) (g : SL n) :
    Rep n ≃ₗ[ℂ] Rep n :=
  LinearEquiv.ofLinearMap (phiMap X Y t g) (phiMap (-conjSL g⁻¹ X) (-conjSL g⁻¹ Y) (-t) g⁻¹)
    (by
      rw [phiMap_comp, conjSL_neg_inv, conjSL_neg_inv, add_neg_cancel, add_neg_cancel,
        mul_inv_cancel, add_neg_cancel, zero_add]
      have ht : Matrix.trace (X * -Y - Y * -X) = 0 := by
        rw [mul_neg, mul_neg, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_neg,
          Matrix.trace_mul_comm Y X, sub_self]
      rw [ht]; exact phiMap_one)
    (by
      rw [phiMap_comp]
      have hX : -conjSL g⁻¹ X + conjSL g⁻¹ X = 0 := neg_add_cancel _
      have hY : -conjSL g⁻¹ Y + conjSL g⁻¹ Y = 0 := neg_add_cancel _
      have ht : Matrix.trace (-conjSL g⁻¹ X * conjSL g⁻¹ Y - -conjSL g⁻¹ Y * conjSL g⁻¹ X) = 0 := by
        rw [neg_mul, neg_mul, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_neg,
          Matrix.trace_mul_comm (conjSL g⁻¹ Y), sub_self]
      have h1 : (-conjSL g⁻¹ X) + conjSL g⁻¹ X = 0 := hX
      simp only [h1, hY, inv_mul_cancel, neg_add_cancel, zero_add, ht, phiMap_one])

private lemma phiEquiv_mul {n : ℕ} (X₁ Y₁ : Mat n) (t₁ : ℂ) (g₁ : SL n)
    (X₂ Y₂ : Mat n) (t₂ : ℂ) (g₂ : SL n) :
    phiEquiv X₁ Y₁ t₁ g₁ * phiEquiv X₂ Y₂ t₂ g₂ =
      phiEquiv (X₁ + conjSL g₁ X₂) (Y₁ + conjSL g₁ Y₂)
        (t₁ + t₂ + Matrix.trace (X₁ * conjSL g₁ Y₂ - Y₁ * conjSL g₁ X₂)) (g₁ * g₂) :=
  LinearEquiv.ext fun p => LinearMap.congr_fun (phiMap_comp X₁ Y₁ t₁ g₁ X₂ Y₂ t₂ g₂) p

private def matDeriv {n : ℕ} (D : ℂ → ℂ) (A : Mat n) : Mat n :=
  fun i j => D (A i j)

private lemma deriv_zero (D : ℂ → ℂ) (ha : ∀ x y, D (x + y) = D x + D y) : D 0 = 0 := by
  have h := ha 0 0; rw [zero_add] at h; exact add_eq_left.mp h.symm

private lemma deriv_one (D : ℂ → ℂ) (hm : ∀ x y, D (x * y) = x * D y + y * D x) : D 1 = 0 := by
  have h := hm 1 1; simp only [mul_one, one_mul] at h; exact add_eq_left.mp h.symm

private lemma matDeriv_mul {n : ℕ} (D : ℂ → ℂ)
    (ha : ∀ x y, D (x + y) = D x + D y) (hm : ∀ x y, D (x * y) = x * D y + y * D x)
    (A B : Mat n) : matDeriv D (A * B) = matDeriv D A * B + A * matDeriv D B := by
  have h0 : D 0 = 0 := deriv_zero D ha
  have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → ℂ), D (∑ k ∈ s, f k) = ∑ k ∈ s, D (f k) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert k s hks ih => simp [Finset.sum_insert hks, ha, ih]
  ext i j
  simp only [matDeriv, Matrix.mul_apply, Matrix.add_apply, hsum, hm, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private def logDeriv {n : ℕ} (D : ℂ → ℂ) (g : SL n) : Mat n :=
  matDeriv D (g : Mat n) * ((g⁻¹ : SL n) : Mat n)

private lemma logDeriv_one {n : ℕ} (D : ℂ → ℂ)
    (ha : ∀ x y, D (x + y) = D x + D y) (hm : ∀ x y, D (x * y) = x * D y + y * D x) :
    logDeriv D (1 : SL n) = 0 := by
  have h0 := deriv_zero D ha
  have h1 := deriv_one D hm
  have hd : matDeriv D (1 : Mat n) = 0 := by
    ext i j; by_cases h : i = j <;> simp [matDeriv, Matrix.one_apply, h, h0, h1]
  simp [logDeriv, hd]

private lemma logDeriv_mul {n : ℕ} (D : ℂ → ℂ)
    (ha : ∀ x y, D (x + y) = D x + D y) (hm : ∀ x y, D (x * y) = x * D y + y * D x)
    (g₁ g₂ : SL n) :
    logDeriv D (g₁ * g₂) = logDeriv D g₁ + conjSL g₁ (logDeriv D g₂) := by
  simp only [logDeriv, conjSL, Matrix.SpecialLinearGroup.coe_mul, mul_inv_rev,
    matDeriv_mul D ha hm, add_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (g₂ : Mat n), sl_mul_inv g₂, Matrix.one_mul]

private lemma logDeriv_inv {n : ℕ} (D : ℂ → ℂ)
    (ha : ∀ x y, D (x + y) = D x + D y) (hm : ∀ x y, D (x * y) = x * D y + y * D x)
    (g : SL n) : logDeriv D g⁻¹ = -conjSL g⁻¹ (logDeriv D g) := by
  have h := logDeriv_mul D ha hm g⁻¹ g
  rw [inv_mul_cancel, logDeriv_one D ha hm] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Disproof of `mainProp` (MO-137328). -/
theorem disproof : ¬ (type_of% @OMA.S_mo_137328.main) := by
  intro hmain
  let n : ℕ := 4
  have hn : 4 ≤ n := le_rfl
  obtain ⟨a, b, D₁, D₂, ha0, hb0, hD₁a, hD₁m, hD₂a, hD₂m, h1a, h1b, h2a, h2b⟩ :=
    exists_two_derivations
  let ψ (g : SL n) (t : ℂ) : Rep n ≃ₗ[ℂ] Rep n :=
    phiEquiv (logDeriv D₁ g) (logDeriv D₂ g) t g
  let β (g₁ g₂ : SL n) : ℂ :=
    Matrix.trace (logDeriv D₁ g₁ * conjSL g₁ (logDeriv D₂ g₂) -
      logDeriv D₂ g₁ * conjSL g₁ (logDeriv D₁ g₂))
  have hψ_mul : ∀ g₁ t₁ g₂ t₂, ψ g₁ t₁ * ψ g₂ t₂ = ψ (g₁ * g₂) (t₁ + t₂ + β g₁ g₂) := by
    intro g₁ t₁ g₂ t₂
    simp only [ψ, β, phiEquiv_mul, logDeriv_mul D₁ hD₁a hD₁m, logDeriv_mul D₂ hD₂a hD₂m]
  have hβ_inv : ∀ u : SL n, β u u⁻¹ = 0 := fun u => by
    simp only [β, logDeriv_inv D₁ hD₁a hD₁m, logDeriv_inv D₂ hD₂a hD₂m, conjSL_neg_inv]
    rw [mul_neg, mul_neg, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_neg,
      Matrix.trace_mul_comm (logDeriv D₂ u), sub_self]
  have hψ_one : ψ 1 0 = 1 :=
    LinearEquiv.ext fun p => by
      simp [ψ, phiEquiv, logDeriv_one D₁ hD₁a hD₁m, logDeriv_one D₂ hD₂a hD₂m, phiMap, conjSL_one]
  have hψ_inv : ∀ g t, (ψ g t)⁻¹ = ψ g⁻¹ (-t) := fun g t =>
    inv_eq_of_mul_eq_one_right <| by
      rw [hψ_mul, mul_inv_cancel, add_neg_cancel, zero_add, hβ_inv, hψ_one]
  let E : Subgroup (Rep n ≃ₗ[ℂ] Rep n) :=
    { carrier := {f | ∃ g t, f = ψ g t}
      mul_mem' := by rintro _ _ ⟨g₁, t₁, rfl⟩ ⟨g₂, t₂, rfl⟩; exact ⟨_, _, hψ_mul g₁ t₁ g₂ t₂⟩
      one_mem' := ⟨1, 0, hψ_one.symm⟩
      inv_mem' := by rintro _ ⟨g, t, rfl⟩; exact ⟨_, _, hψ_inv g t⟩ }
  have hψ_proj : ∀ g₁ t₁ g₂ t₂, ψ g₁ t₁ = ψ g₂ t₂ → g₁ = g₂ := by
    intro g₁ t₁ g₂ t₂ heq
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have hv := congrArg (fun f : Rep n ≃ₗ[ℂ] Rep n =>
      (f (0, 0, 0, 0, Pi.single j 1)).2.2.2.2 i) heq
    simpa [ψ, phiEquiv, phiMap] using hv
  let πE : E →* SL n :=
    { toFun := fun x => Classical.choose x.2
      map_one' := by
        have hspec := Classical.choose_spec (Classical.choose_spec (1 : E).2)
        exact hψ_proj _ _ 1 0 (hspec.symm.trans hψ_one.symm)
      map_mul' := fun x y => by
        have hx := Classical.choose_spec (Classical.choose_spec x.2)
        have hy := Classical.choose_spec (Classical.choose_spec y.2)
        have hxy := Classical.choose_spec (Classical.choose_spec (x * y).2)
        have hmul : (x * y : E).1 = ψ (Classical.choose x.2 * Classical.choose y.2)
            (Classical.choose (Classical.choose_spec x.2) +
              Classical.choose (Classical.choose_spec y.2) +
              β (Classical.choose x.2) (Classical.choose y.2)) := by
          change x.1 * y.1 = _
          exact (congrArg₂ (· * ·) hx hy).trans (hψ_mul _ _ _ _)
        exact hψ_proj _ _ _ _ (hxy.symm.trans hmul) }
  have hπE_ψ : ∀ g t, πE ⟨ψ g t, g, t, rfl⟩ = g := fun g t => by
    have hspec := Classical.choose_spec (Classical.choose_spec (⟨ψ g t, g, t, rfl⟩ : E).2)
    exact hψ_proj _ _ g t hspec.symm
  have hcenter : ∀ t : ℂ, ∀ f ∈ E, ψ 1 t * f = f * ψ 1 t := by
    rintro t _ ⟨g, s, rfl⟩
    rw [hψ_mul, hψ_mul, one_mul, mul_one]
    simp [β, logDeriv_one D₁ hD₁a hD₁m, logDeriv_one D₂ hD₂a hD₂m, conjSL, add_comm t s]
  have hkerE : ∀ x : E, πE x = 1 → ∀ y : E, x * y = y * x := by
    intro x hx y
    have hspec : x.1 = ψ (πE x) (Classical.choose (Classical.choose_spec x.2)) :=
      Classical.choose_spec (Classical.choose_spec x.2)
    refine Subtype.ext ?_
    change x.1 * y.1 = y.1 * x.1
    rw [hspec, hx]
    exact hcenter _ y.1 y.2
  let H : Subgroup (Rep n ≃ₗ[ℂ] Rep n) := ⁅E, E⁆
  have hHE : H ≤ E := Subgroup.commutator_le.mpr fun x hx y hy =>
    E.mul_mem (E.mul_mem (E.mul_mem hx hy) (E.inv_mem hx)) (E.inv_mem hy)
  let π : H →* SL n := πE.comp (Subgroup.inclusion hHE)
  have hsurj : Function.Surjective π := by
    have hcomm_sub : ⁅(⊤ : Subgroup (SL n)), (⊤ : Subgroup (SL n))⁆ ≤ π.range :=
      Subgroup.commutator_le.mpr fun g₁ _ g₂ _ => by
        have hmem : ⁅ψ g₁ 0, ψ g₂ 0⁆ ∈ H :=
          Subgroup.commutator_mem_commutator (show ψ g₁ 0 ∈ E from ⟨g₁, 0, rfl⟩)
            (show ψ g₂ 0 ∈ E from ⟨g₂, 0, rfl⟩)
        refine ⟨⟨⁅ψ g₁ 0, ψ g₂ 0⁆, hmem⟩, ?_⟩
        change πE (⁅(⟨ψ g₁ 0, g₁, 0, rfl⟩ : E), ⟨ψ g₂ 0, g₂, 0, rfl⟩⁆) = ⁅g₁, g₂⁆
        rw [map_commutatorElement, hπE_ψ, hπE_ψ]
    exact fun g => hcomm_sub (sl_perfect g)
  have hker_cent : π.ker ≤ Subgroup.center H := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hcomm := hkerE (Subgroup.inclusion hHE y)
    have hx' := hkerE (Subgroup.inclusion hHE x) hx (Subgroup.inclusion hHE y)
    exact Subtype.ext (congrArg Subtype.val hx').symm
  have hperf : ⁅H, H⁆ = H := by
    refine le_antisymm (Subgroup.commutator_le.mpr fun x hx y hy =>
      H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)) ?_
    refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
    obtain ⟨h₁, hh₁⟩ := hsurj (πE ⟨x, hx⟩)
    obtain ⟨h₂, hh₂⟩ := hsurj (πE ⟨y, hy⟩)
    let z₁ : E := (Subgroup.inclusion hHE h₁)⁻¹ * ⟨x, hx⟩
    let z₂ : E := (Subgroup.inclusion hHE h₂)⁻¹ * ⟨y, hy⟩
    have hz₁ : ∀ u : E, z₁ * u = u * z₁ :=
      hkerE z₁ (by simp [z₁, show πE (Subgroup.inclusion hHE h₁) = π h₁ from rfl, hh₁])
    have hz₂ : ∀ u : E, z₂ * u = u * z₂ :=
      hkerE z₂ (by simp [z₂, show πE (Subgroup.inclusion hHE h₂) = π h₂ from rfl, hh₂])
    have hc1 : ∀ u ∈ E, z₁.1 * u = u * z₁.1 := fun u hu => congrArg Subtype.val (hz₁ ⟨u, hu⟩)
    have hc2 : ∀ u ∈ E, z₂.1 * u = u * z₂.1 := fun u hu => congrArg Subtype.val (hz₂ ⟨u, hu⟩)
    have hx_eq : x = h₁.1 * z₁.1 := by simp [z₁]
    have hy_eq : y = h₂.1 * z₂.1 := by simp [z₂]
    have hcomm_eq : ⁅x, y⁆ = ⁅h₁.1, h₂.1⁆ := by
      have hz₁E : z₁.1 ∈ E := z₁.2
      have hz₂E : z₂.1 ∈ E := z₂.2
      have hh₁E : h₁.1 ∈ E := hHE h₁.2
      have hh₂E : h₂.1 ∈ E := hHE h₂.2
      rw [commutatorElement_def, hx_eq, hy_eq, mul_inv_rev, mul_inv_rev]
      -- h₁ z₁ h₂ z₂ z₁⁻¹ h₁⁻¹ z₂⁻¹ h₂⁻¹ = h₁ h₂ h₁⁻¹ h₂⁻¹
      have s1 : h₁.1 * z₁.1 * (h₂.1 * z₂.1) * (z₁.1⁻¹ * h₁.1⁻¹) * (z₂.1⁻¹ * h₂.1⁻¹) =
          h₁.1 * (z₁.1 * h₂.1) * z₁.1⁻¹ * h₁.1⁻¹ * (z₂.1 * z₂.1⁻¹) * h₂.1⁻¹ := by
        have cz2 : ∀ u ∈ E, u * z₂.1 = z₂.1 * u := fun u hu => (hc2 u hu).symm
        calc h₁.1 * z₁.1 * (h₂.1 * z₂.1) * (z₁.1⁻¹ * h₁.1⁻¹) * (z₂.1⁻¹ * h₂.1⁻¹)
            = h₁.1 * z₁.1 * h₂.1 * (z₂.1 * (z₁.1⁻¹ * h₁.1⁻¹)) * z₂.1⁻¹ * h₂.1⁻¹ := by group
          _ = h₁.1 * z₁.1 * h₂.1 * ((z₁.1⁻¹ * h₁.1⁻¹) * z₂.1) * z₂.1⁻¹ * h₂.1⁻¹ := by
              rw [hc2 _ (E.mul_mem (E.inv_mem hz₁E) (E.inv_mem hh₁E))]
          _ = h₁.1 * (z₁.1 * h₂.1) * z₁.1⁻¹ * h₁.1⁻¹ * (z₂.1 * z₂.1⁻¹) * h₂.1⁻¹ := by group
      rw [s1, hc1 h₂.1 hh₂E, mul_inv_cancel, mul_one]
      simp [commutatorElement_def, mul_assoc]
    rw [hcomm_eq]
    exact Subgroup.commutator_mem_commutator h₁.2 h₂.2
  let df (u : ℂ) : Fin n → ℂ := ![u, u⁻¹, 1, 1]
  have hdf_det : ∀ u : ℂ, u ≠ 0 → (Matrix.diagonal (df u)).det = 1 := fun u hu => by
    rw [Matrix.det_diagonal]; simp [n, df, Fin.prod_univ_four, mul_inv_cancel₀ hu]
  let g : SL n := ⟨Matrix.diagonal (df a), hdf_det a ha0⟩
  let h : SL n := ⟨Matrix.diagonal (df b), hdf_det b hb0⟩
  have hgh : g * h = h * g := by
    refine Subtype.ext ?_
    change Matrix.diagonal (df a) * Matrix.diagonal (df b) =
      Matrix.diagonal (df b) * Matrix.diagonal (df a)
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; exact mul_comm _ _
  have hcomm_mem : ⁅ψ g 0, ψ h 0⁆ ∈ H :=
    Subgroup.commutator_mem_commutator (show ψ g 0 ∈ E from ⟨g, 0, rfl⟩)
      (show ψ h 0 ∈ E from ⟨h, 0, rfl⟩)
  let κ : H := ⟨⁅ψ g 0, ψ h 0⁆, hcomm_mem⟩
  have hκ_ker : κ ∈ π.ker := by
    change πE (⁅(⟨ψ g 0, g, 0, rfl⟩ : E), ⟨ψ h 0, h, 0, rfl⟩⁆) = 1
    rw [map_commutatorElement, hπE_ψ, hπE_ψ, commutatorElement_def, hgh]
    group
  have hκ_val : κ.1 = ψ 1 (β g h - β h g) := by
    change ⁅ψ g 0, ψ h 0⁆ = _
    rw [commutatorElement_def, mul_assoc (ψ g 0 * ψ h 0), ← mul_inv_rev, hψ_mul, hψ_mul,
      hψ_inv, hψ_mul, ← hgh, mul_inv_cancel, hβ_inv]
    congr 1; ring
  have hdinv : ∀ (D : ℂ → ℂ), (∀ x y, D (x * y) = x * D y + y * D x) → ∀ u : ℂ, u ≠ 0 →
      D u⁻¹ = -(D u) * (u⁻¹ * u⁻¹) := by
    intro D hm u hu
    have h := (hm u u⁻¹).symm.trans (by rw [mul_inv_cancel₀ hu, deriv_one D hm])
    have h' : u * D u⁻¹ = -(u⁻¹ * D u) := eq_neg_of_add_eq_zero_left h
    calc D u⁻¹ = u⁻¹ * (u * D u⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
      _ = -(D u) * (u⁻¹ * u⁻¹) := by rw [h']; ring
  have hdiag_inv : ∀ (u : ℂ) (hu : u ≠ 0),
      (((⟨Matrix.diagonal (df u), hdf_det u hu⟩ : SL n)⁻¹ : SL n) : Mat n) =
        Matrix.diagonal (df u⁻¹) := by
    intro u hu
    let du : SL n := ⟨Matrix.diagonal (df u), hdf_det u hu⟩
    let dui : SL n := ⟨Matrix.diagonal (df u⁻¹), hdf_det u⁻¹ (inv_ne_zero hu)⟩
    have hmul : du * dui = 1 := by
      refine Subtype.ext ?_
      change Matrix.diagonal (df u) * Matrix.diagonal (df u⁻¹) = 1
      rw [Matrix.diagonal_mul_diagonal]
      exact Matrix.diagonal_eq_one.mpr (funext fun k => by
        fin_cases k <;> simp [df, mul_inv_cancel₀ hu, inv_mul_cancel₀ hu])
    exact congrArg (fun x : SL n => (x : Mat n)) (inv_eq_of_mul_eq_one_right hmul)
  have hlog : ∀ (D : ℂ → ℂ), (∀ x y, D (x + y) = D x + D y) →
      (∀ x y, D (x * y) = x * D y + y * D x) → ∀ (u : ℂ) (hu : u ≠ 0),
      logDeriv D (⟨Matrix.diagonal (df u), hdf_det u hu⟩ : SL n) =
        Matrix.diagonal ![D u * u⁻¹, -(D u * u⁻¹), 0, 0] := by
    intro D ha hm u hu
    have hmd : matDeriv D (Matrix.diagonal (df u)) =
        Matrix.diagonal ![D u, -(D u) * (u⁻¹ * u⁻¹), 0, 0] := by
      ext i j
      by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [matDeriv, df, deriv_one D hm, hdinv D hm u hu]
      · simp [matDeriv, Matrix.diagonal_apply_ne _ hij, deriv_zero D ha]
    change matDeriv D (Matrix.diagonal (df u)) * _ = _
    rw [hdiag_inv u hu, hmd, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; fin_cases k <;> simp [df]
    field_simp [hu]
  have hzero4 : Matrix.diagonal (![0, 0, 0, 0] : Fin n → ℂ) = 0 := by
    ext i j; by_cases h : i = j <;> [subst h; skip]
    · fin_cases i <;> rfl
    · simp [Matrix.diagonal_apply_ne _ h]
  have hc1g : logDeriv D₁ g = Matrix.diagonal ![a⁻¹, -a⁻¹, 0, 0] := by
    simpa [g, h1a] using hlog D₁ hD₁a hD₁m a ha0
  have hc2g : logDeriv D₂ g = 0 := by
    rw [← hzero4]; simpa [g, h2a] using hlog D₂ hD₂a hD₂m a ha0
  have hc1h : logDeriv D₁ h = 0 := by
    rw [← hzero4]; simpa [h, h1b] using hlog D₁ hD₁a hD₁m b hb0
  have hc2h : logDeriv D₂ h = Matrix.diagonal ![b⁻¹, -b⁻¹, 0, 0] := by
    simpa [h, h2b] using hlog D₂ hD₂a hD₂m b hb0
  have hconj_diag : ∀ (u : ℂ) (hu : u ≠ 0) (v : Fin n → ℂ),
      conjSL (⟨Matrix.diagonal (df u), hdf_det u hu⟩ : SL n) (Matrix.diagonal v) =
        Matrix.diagonal v := by
    intro u hu v
    change Matrix.diagonal (df u) * Matrix.diagonal v * _ = _
    rw [hdiag_inv u hu, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; fin_cases k <;> simp [df] <;> field_simp [hu]
  have hdiff : β g h - β h g = 4 * a⁻¹ * b⁻¹ := by
    simp only [β, hc1g, hc2g, hc1h, hc2h, conjSL, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, zero_sub, Matrix.trace_neg]
    change Matrix.trace (Matrix.diagonal ![a⁻¹, -a⁻¹, 0, 0] *
        conjSL g (Matrix.diagonal ![b⁻¹, -b⁻¹, 0, 0])) -
      -Matrix.trace (Matrix.diagonal ![b⁻¹, -b⁻¹, 0, 0] *
        conjSL h (Matrix.diagonal ![a⁻¹, -a⁻¹, 0, 0])) = _
    rw [hconj_diag a ha0, hconj_diag b hb0, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal]
    simp [Fin.sum_univ_four]; ring
  have hκ_ne : κ ≠ 1 := by
    intro h1
    have hv := congrArg (fun x : H => (x.1 (0, 0, 0, 1, 0)).1) h1
    simp only [hκ_val, hdiff, ψ, phiEquiv, phiMap, logDeriv_one D₁ hD₁a hD₁m,
      logDeriv_one D₂ hD₂a hD₂m] at hv
    have hval : 4 * a⁻¹ * b⁻¹ = 0 := by simpa using hv
    exact mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero ha0)) (inv_ne_zero hb0) hval
  have htriv := hmain ℂ n hn (Rep n) H π hsurj hker_cent hperf
  exact hκ_ne ((Subgroup.mem_bot.mp (htriv ▸ hκ_ker)))

end OMA.P_mo_137328

/-- Over `F = ℂ` and `n = 4`, there exists a perfect linear group `H ≤ GL(V)` (`dim_ℂ V = 38`)
with a surjective abstract group homomorphism `π : H →* SL₄(ℂ)` having nontrivial central kernel. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137328.main) :=
  OMA.P_mo_137328.disproof
