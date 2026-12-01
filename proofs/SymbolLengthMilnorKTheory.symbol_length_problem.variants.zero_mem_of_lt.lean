import FormalConjectures.Other.SymbolLengthMilnorKTheory
import Mathlib

-- Problem: K^M_n(C(x_1, ..., x_m))/p = 0 for n > m and every prime p.
-- Upstream: formal-conjectures FormalConjectures/Other/SymbolLengthMilnorKTheory.lean
-- Credit: @yus100

/-!
Direct proof that `K^M_n(ℂ(x_1, …, x_m)) / p = 0` for `n > m` and every prime `p`.

The proof builds no norm maps on Milnor K-theory. It shows, by induction on `n`, that over an
algebraically closed field `k` of characteristic `0` the symbol `{a_1, …, a_n}` of units of a field
`L ⊇ k` that are algebraically dependent over `k` vanishes modulo `p` (`main_vanish`).
For `{a_0, a_1, …, a_n}` with `a_0` transcendental, `y = {a_1, …, a_n}` dies over the compositum of
`L` with the algebraic closure of `k(a_0)` (induction), hence in a finite extension `L(T)`
(`milnor_continuity`); `a_0` is a norm from `L(T)` by Tsen's theorem (`tsen_norm`); and a class
that dies in a finite extension is killed by every norm from it (`norm_kills`).

The last statement replaces the norm maps. It follows from a grade-free form of Milnor's theorem
on `K(E(t))` (`milnor_ker`: a class with zero residue at every monic irreducible polynomial is
constant), proved through Milnor's degree filtration and the action of `K(E[X]/q)` on a quotient of
the filtration (`key_lemma`): if `y ∈ K(E)` dies in `K(E[X]/π)` then `y {π} = 0` in `K(E(t))`
(`pf_t`), so `y {π(0)} = 0` (`pf_zero`) and `y = 0` when `p ∤ deg π` (`inj_of_not_dvd`).

All primes are treated at once: the only place where the sign matters is `{-1} = 0`, which holds
in every field containing an algebraically closed field (hypothesis `h1` below). The residue and
specialization maps of a place of `E(t)` are the entries of one ring homomorphism into the upper
triangular `2 × 2` matrices over the Milnor K-ring of the residue field (`PolyVal.theta`), for an
abstract valuation on polynomials (`PolyVal`) that covers the finite places and the place at
infinity.
-/

namespace OMA.ZML

section ZMLPrelude

open MilnorK Polynomial

section Basic

variable {F : Type*} [Field F] {p : ℕ}

theorem mk_neg_mul (x y : MilnorK F p) : (-x) * y = -(x * y) := neg_mul x y

theorem mk_mul_neg (x y : MilnorK F p) : x * (-y) = -(x * y) := mul_neg x y

theorem p_nsmul_eq_zero (p : ℕ) (x : MilnorK F p) : p • x = 0 := by
  simp [nsmul_eq_mul, natCast_eq_zero]

/-- Induction principle for `MilnorK F ℓ`: it is generated as a ring by the classes `{a}`. -/
theorem milnor_induction {ℓ : ℕ} {P : MilnorK F ℓ → Prop}
    (hof : ∀ a : Fˣ, P (of ℓ a)) (hint : ∀ n : ℤ, P (n : MilnorK F ℓ))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x y, P x → P y → P (x * y)) :
    ∀ x, P x := by
  intro x
  obtain ⟨y, rfl⟩ := RingQuot.mkRingHom_surjective (MilnorK.Rel F ℓ) x
  induction y using TensorAlgebra.induction with
  | algebraMap r =>
    have : RingQuot.mkRingHom (MilnorK.Rel F ℓ) (algebraMap ℤ _ r) = ((r : ℤ) : MilnorK F ℓ) := by
      simp
    rw [this]; exact hint r
  | ι a => exact hof a.toMul
  | add a b iha ihb => rw [map_add]; exact hadd _ _ iha ihb
  | mul a b iha ihb => rw [map_mul]; exact hmul _ _ iha ihb

/-- Two ring homomorphisms out of `MilnorK F ℓ` that agree on the classes `{a}` are equal. -/
theorem milnor_hom_ext {ℓ : ℕ} {R : Type*} [Ring R]
    (f g : MilnorK F ℓ →+* R) (h : ∀ a : Fˣ, f (of ℓ a) = g (of ℓ a)) : f = g := by
  refine RingHom.ext fun x => ?_
  induction x using milnor_induction with
  | hof a => exact h a
  | hint n => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hmul x y hx hy => rw [map_mul, map_mul, hx, hy]

/-- Ring maps out of `MilnorK F ℓ`: an additive map from `Fˣ` into a ring that kills the
Steinberg relations and `ℓ`. -/
noncomputable def liftHom (ℓ : ℕ) {R : Type*} [Ring R] (f : Additive Fˣ →+ R)
    (hst : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → f (Additive.ofMul a) * f (Additive.ofMul b) = 0)
    (hℓ : (ℓ : R) = 0) : MilnorK F ℓ →+* R :=
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ f.toIntLinearMap).toRingHom, by
    rintro _ _ (⟨a, b, h⟩ | _)
    · simpa using hst a b h
    · simpa using hℓ⟩

@[simp] theorem liftHom_of (ℓ : ℕ) {R : Type*} [Ring R] (f : Additive Fˣ →+ R)
    (hst : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → f (Additive.ofMul a) * f (Additive.ofMul b) = 0)
    (hℓ : (ℓ : R) = 0) (a : Fˣ) : liftHom ℓ f hst hℓ (of ℓ a) = f (Additive.ofMul a) := by
  simp [liftHom, of, RingQuot.lift_mkRingHom_apply]

/-- Functoriality of `MilnorK · p` along a ring homomorphism between fields. -/
noncomputable def mapRingHom {E : Type*} [Field E] (p : ℕ) (f : F →+* E) :
    MilnorK F p →+* MilnorK E p :=
  liftHom p ((ofHom (F := E) p).comp (MonoidHom.toAdditive (Units.map f.toMonoidHom)))
    (fun a b hab => of_mul_of_eq_zero p _ _ (by
      simpa [map_add, map_one] using congrArg f hab)) (natCast_eq_zero p)

@[simp] theorem mapRingHom_of {E : Type*} [Field E] (p : ℕ) (f : F →+* E) (a : Fˣ) :
    mapRingHom p f (of p a) = of p (Units.map f.toMonoidHom a) :=
  liftHom_of p _ _ _ a

theorem mapRingHom_comp_apply {E G : Type*} [Field E] [Field G] (p : ℕ) (f : F →+* E)
    (g : E →+* G) (x : MilnorK F p) :
    mapRingHom p g (mapRingHom p f x) = mapRingHom p (g.comp f) x := by
  have : (mapRingHom p g).comp (mapRingHom p f) = mapRingHom p (g.comp f) := by
    apply milnor_hom_ext
    intro a
    simp only [RingHom.comp_apply, mapRingHom_of]
    congr 1
  rw [← this]; rfl

theorem mapRingHom_id (p : ℕ) (x : MilnorK F p) : mapRingHom p (RingHom.id F) x = x := by
  have : mapRingHom p (RingHom.id F) = RingHom.id _ := by
    apply milnor_hom_ext
    intro a
    simp only [mapRingHom_of, RingHom.id_apply]
    congr 1
  rw [this]; rfl

theorem mapRingHom_symbol {E : Type*} [Field E] (p : ℕ) (f : F →+* E) {n : ℕ} (s : Fin n → Fˣ) :
    mapRingHom p f (symbol p s) = symbol p (fun i => Units.map f.toMonoidHom (s i)) := by
  rw [symbol, symbol, map_list_prod, List.map_ofFn]
  exact congrArg _ (congrArg _ (funext fun i => mapRingHom_of p f (s i)))

/-- `{-1} = 0` is inherited along field homomorphisms. -/
theorem of_neg_one_map {E : Type*} [Field E] (f : F →+* E) (h1 : of p (-1 : Fˣ) = 0) :
    of p (-1 : Eˣ) = 0 := by
  have := congrArg (mapRingHom p f) h1
  rw [mapRingHom_of, map_zero] at this
  rw [← this]
  congr 1
  ext
  simp

/-- `{-1} = 0` when `-1` is a `p`-th power. -/
theorem of_neg_one_of_pow (hp : 0 < p) (ζ : F) (hζ : ζ ^ p = -1) : of p (-1 : Fˣ) = 0 := by
  have h0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hζ; norm_num at hζ
  have : (-1 : Fˣ) = Units.mk0 ζ h0 ^ p := Units.ext (by simp [hζ])
  rw [this, of_pow, p_nsmul_eq_zero]

theorem of_neg (h1 : of p (-1 : Fˣ) = 0) (a : Fˣ) : of p (-a) = of p a := by
  have : (-a : Fˣ) = (-1 : Fˣ) * a := by simp
  rw [this, of_mul, h1, zero_add]

/-- `{a}{a} = 0` when `{-1} = 0`: write `-a = (1 - a) / (1 - a⁻¹)` and use the Steinberg relation
for `a` and for `a⁻¹`. -/
theorem of_mul_self (h1 : of p (-1 : Fˣ) = 0) (a : Fˣ) : of p a * of p a = 0 := by
  by_cases ha : (a : F) = 1
  · rw [show a = 1 from Units.ext ha, of_one, mul_zero]
  have hb : (1 : F) - a ≠ 0 := fun h => ha (sub_eq_zero.mp h).symm
  have hc : (1 : F) - ((a⁻¹ : Fˣ) : F) ≠ 0 := fun h =>
    ha (by simpa using (sub_eq_zero.mp h).symm)
  have e : -a = Units.mk0 _ hb * (Units.mk0 _ hc)⁻¹ := by
    apply Units.ext
    have := a.ne_zero
    have hc' : (1 : F) - (a : F)⁻¹ ≠ 0 := by simpa using hc
    simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    ring
  have s1 := of_mul_of_eq_zero p a (Units.mk0 _ hb) (by simp)
  have s2 := of_mul_of_eq_zero p a⁻¹ (Units.mk0 _ hc) (by simp)
  rw [of_inv, mk_neg_mul, neg_eq_zero] at s2
  have := congrArg (fun t => of p a * of p t) e
  simp only [of_neg h1, of_mul, of_inv, mul_add, mk_mul_neg, s1, s2, neg_zero, add_zero] at this
  exact this

theorem of_mul_anticomm (h1 : of p (-1 : Fˣ) = 0) (a b : Fˣ) :
    of p a * of p b = -(of p b * of p a) := by
  have h := of_mul_self h1 (a * b)
  simp only [of_mul, mul_add, add_mul, of_mul_self h1, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Parity involution on `MilnorK F p` sending `{a}` to `-{a}`. -/
noncomputable def parity (F : Type*) [Field F] (p : ℕ) : MilnorK F p →+* MilnorK F p :=
  liftHom p (-(ofHom (F := F) p)) (fun a b hab => by
    simp only [AddMonoidHom.neg_apply, ofHom_apply, toMul_ofMul]
    rw [mk_neg_mul, mk_mul_neg, neg_neg]
    exact of_mul_of_eq_zero p a b hab) (natCast_eq_zero p)

@[simp] theorem parity_of (a : Fˣ) : parity F p (of p a) = -of p a :=
  liftHom_of p _ _ _ a

theorem parity_mapRingHom {E : Type*} [Field E] (f : F →+* E) (x : MilnorK F p) :
    parity E p (mapRingHom p f x) = mapRingHom p f (parity F p x) := by
  have : (parity E p).comp (mapRingHom p f) = (mapRingHom p f).comp (parity F p) := by
    apply milnor_hom_ext
    intro a
    simp
  exact congrArg (fun h => h x) this

theorem parity_parity (x : MilnorK F p) : parity F p (parity F p x) = x := by
  have : (parity F p).comp (parity F p) = RingHom.id _ := by
    apply milnor_hom_ext
    intro a
    simp
  exact congrArg (fun h => h x) this

/-- Graded commutativity: `{a} x = x̂ {a}`. -/
theorem of_mul_comm (h1 : of p (-1 : Fˣ) = 0) (a : Fˣ) (x : MilnorK F p) :
    of p a * x = parity F p x * of p a := by
  induction x using milnor_induction with
  | hof b => rw [parity_of, mk_neg_mul, of_mul_anticomm h1]
  | hint n => rw [map_intCast]; exact (Int.cast_comm n (of p a)).symm
  | hadd x y hx hy => rw [mul_add, hx, hy, map_add, add_mul]
  | hmul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul]

/-- Graded commutativity: `x {a} = {a} x̂`. -/
theorem mul_of_comm (h1 : of p (-1 : Fˣ) = 0) (a : Fˣ) (x : MilnorK F p) :
    x * of p a = of p a * parity F p x := by
  rw [of_mul_comm h1, parity_parity]

end Basic

section Residue

variable {E κ : Type*} [Field E] [Field κ] {p : ℕ}

/-- The upper triangular matrix `[[a, b], [0, -a]]`, additively in `(a, b)`. Products of such
matrices twist the off-diagonal entry by the sign of the degree, which is what the residue map of
Milnor K-theory needs. -/
noncomputable def tri (κ : Type*) [Field κ] (p : ℕ) :
    MilnorK κ p × MilnorK κ p →+ Matrix (Fin 2) (Fin 2) (MilnorK κ p) where
  toFun x := !![x.1, x.2; 0, -x.1]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem tri_mul {a b c d : MilnorK κ p} (h : a * c = 0) (h' : a * d = b * c) :
    tri κ p (a, b) * tri κ p (c, d) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri, Matrix.mul_apply, Fin.sum_univ_two, h, h', mk_mul_neg, mk_neg_mul]

/-- A place of `E(t)` with a chosen uniformizer, given on the nonzero polynomials: the valuation
`v` and the residue `r` of the unit part. -/
structure PolyVal (E κ : Type*) [Field E] [Field κ] where
  v : Polynomial E → ℤ
  r : Polynomial E → κˣ
  mul : ∀ f g, f ≠ 0 → g ≠ 0 → v (f * g) = v f + v g ∧ r (f * g) = r f * r g
  add : ∀ f g, f ≠ 0 → g ≠ 0 → f + g ≠ 0 →
    (v f < v g → v (f + g) = v f ∧ r (f + g) = r f) ∧
    (v f = v g → (v f < v (f + g) ∧ (r f : κ) + (r g : κ) = 0) ∨
      (v (f + g) = v f ∧ (r (f + g) : κ) = (r f : κ) + (r g : κ)))

/-- The matrix `[[{r f}, v(f)], [0, -{r f}]]` of a polynomial. -/
noncomputable def PolyVal.cl (V : PolyVal E κ) (p : ℕ) (f : Polynomial E) :
    Matrix (Fin 2) (Fin 2) (MilnorK κ p) :=
  tri κ p (of p (V.r f), (V.v f : ℤ))

theorem PolyVal.cl_mul (V : PolyVal E κ) (p : ℕ) {f g : Polynomial E} (hf : f ≠ 0) (hg : g ≠ 0) :
    V.cl p (f * g) = V.cl p f + V.cl p g := by
  obtain ⟨h1, h2⟩ := V.mul f g hf hg
  rw [PolyVal.cl, PolyVal.cl, PolyVal.cl, ← map_add, h1, h2, of_mul, Int.cast_add]
  rfl

theorem PolyVal.cl_sub (V : PolyVal E κ) (p : ℕ) (f g : Polynomial E) :
    V.cl p f - V.cl p g = tri κ p (of p (V.r f * (V.r g)⁻¹), ((V.v f - V.v g : ℤ) : ℤ)) := by
  rw [PolyVal.cl, PolyVal.cl, ← map_sub, of_mul, of_inv, Int.cast_sub, ← sub_eq_add_neg]
  rfl

/-- The Steinberg relation for the matrices of polynomials with `f + g = h`. -/
theorem PolyVal.cl_steinberg (V : PolyVal E κ) (h1 : of p (-1 : κˣ) = 0) {f g h : Polynomial E}
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (e : f + g = h) :
    (V.cl p f - V.cl p h) * (V.cl p g - V.cl p h) = 0 := by
  have A := V.add f g hf hg (by rw [e]; exact hh)
  have B := V.add g f hg hf (by rw [add_comm, e]; exact hh)
  rw [e] at A
  rw [add_comm, e] at B
  rcases lt_trichotomy (V.v f) (V.v g) with hlt | heq | hgt
  · obtain ⟨hv, hr⟩ := A.1 hlt
    have hc : V.cl p h = V.cl p f := by rw [PolyVal.cl, PolyVal.cl, hv, hr]
    rw [hc, sub_self, zero_mul]
  · rcases A.2 heq with ⟨-, hr⟩ | ⟨hv, hr⟩
    · have hru : V.r g = -V.r f := Units.ext (by rw [Units.val_neg]; linear_combination hr)
      have hc : V.cl p g = V.cl p f := by rw [PolyVal.cl, PolyVal.cl, hru, of_neg h1, heq]
      rw [hc, V.cl_sub]
      exact tri_mul (of_mul_self h1 _) (Int.cast_comm _ _).symm
    · rw [V.cl_sub, V.cl_sub, hv, ← heq, sub_self]
      refine tri_mul (of_mul_of_eq_zero p _ _ ?_) (by simp)
      have := (V.r h).ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
      exact hr.symm
  · obtain ⟨hv, hr⟩ := B.1 hgt
    have hc : V.cl p h = V.cl p g := by rw [PolyVal.cl, PolyVal.cl, hv, hr]
    rw [hc, sub_self, mul_zero]

/-- The class of a nonzero rational function. -/
noncomputable def PolyVal.phi (V : PolyVal E κ) (p : ℕ) (a : (RatFunc E)ˣ) :
    Matrix (Fin 2) (Fin 2) (MilnorK κ p) :=
  V.cl p a.1.num - V.cl p a.1.denom

theorem PolyVal.phi_eq (V : PolyVal E κ) (p : ℕ) (a : (RatFunc E)ˣ) {f g : Polynomial E}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (h : (a : RatFunc E) * algebraMap (Polynomial E) (RatFunc E) g = algebraMap _ _ f) :
    V.phi p a = V.cl p f - V.cl p g := by
  have hinj := IsFractionRing.injective (Polynomial E) (RatFunc E)
  have hn := RatFunc.num_ne_zero a.ne_zero
  have hd := RatFunc.denom_ne_zero a.1
  have hcross : a.1.num * g = f * a.1.denom := by
    apply hinj
    rw [map_mul, map_mul, ← h]
    have hd' : algebraMap (Polynomial E) (RatFunc E) a.1.denom ≠ 0 := (map_ne_zero_iff _ hinj).mpr hd
    have := RatFunc.num_div_denom a.1
    rw [div_eq_iff hd'] at this
    rw [this]; ring
  have := congrArg (V.cl p) hcross
  rw [V.cl_mul p hn hg, V.cl_mul p hf hd] at this
  rw [PolyVal.phi, sub_eq_sub_iff_add_eq_add, this]

/-- The ring homomorphism `MilnorK (E(t)) p →+* M₂(MilnorK κ p)` of a place: it sends `{f}` to
`[[{r f}, v(f)], [0, -{r f}]]`. Its diagonal entry is the specialization and its off-diagonal entry
the residue. -/
noncomputable def PolyVal.theta (V : PolyVal E κ) (h1 : of p (-1 : κˣ) = 0) :
    MilnorK (RatFunc E) p →+* Matrix (Fin 2) (Fin 2) (MilnorK κ p) :=
  have hinj := IsFractionRing.injective (Polynomial E) (RatFunc E)
  have key : ∀ a : (RatFunc E)ˣ,
      (a : RatFunc E) * algebraMap (Polynomial E) (RatFunc E) a.1.denom = algebraMap _ _ a.1.num :=
    fun a => ((div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))).mp
      (RatFunc.num_div_denom a.1)).symm
  liftHom p (AddMonoidHom.mk' (fun a => V.phi p a.toMul) (fun a b => by
    have h1 := RatFunc.num_ne_zero a.toMul.ne_zero
    have h2 := RatFunc.denom_ne_zero a.toMul.1
    have h3 := RatFunc.num_ne_zero b.toMul.ne_zero
    have h4 := RatFunc.denom_ne_zero b.toMul.1
    show V.phi p (a.toMul * b.toMul) = V.phi p a.toMul + V.phi p b.toMul
    rw [V.phi_eq p (a.toMul * b.toMul) (mul_ne_zero h1 h3) (mul_ne_zero h2 h4) (by
      rw [map_mul, map_mul, Units.val_mul, ← key, ← key]; ring), V.cl_mul p h1 h3, V.cl_mul p h2 h4,
      PolyVal.phi, PolyVal.phi]
    abel)) (fun a b hab => by
    have hf := RatFunc.num_ne_zero a.ne_zero
    have hg := RatFunc.denom_ne_zero a.1
    have hb : (b : RatFunc E) * algebraMap (Polynomial E) (RatFunc E) a.1.denom =
        algebraMap _ _ (a.1.denom - a.1.num) := by
      rw [map_sub, ← key a]
      linear_combination (algebraMap (Polynomial E) (RatFunc E) a.1.denom) * hab
    have hh : a.1.denom - a.1.num ≠ 0 := by
      intro h
      rw [h, map_zero] at hb
      exact b.ne_zero ((mul_eq_zero.mp hb).resolve_right (RatFunc.algebraMap_ne_zero hg))
    show V.phi p a * V.phi p b = 0
    rw [V.phi_eq p b hh hg hb]
    exact V.cl_steinberg h1 hf hh hg (add_sub_cancel _ _))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.natCast_apply, natCast_eq_zero])

/-- A nonzero polynomial as a unit of `E(t)`. -/
noncomputable def polyUnit (f : Polynomial E) (hf : f ≠ 0) : (RatFunc E)ˣ :=
  Units.mk0 (algebraMap (Polynomial E) (RatFunc E) f) (RatFunc.algebraMap_ne_zero hf)

@[simp] theorem val_polyUnit (f : Polynomial E) (hf : f ≠ 0) :
    (polyUnit f hf : RatFunc E) = algebraMap (Polynomial E) (RatFunc E) f := rfl

theorem polyUnit_mul (f g : Polynomial E) (hf : f ≠ 0) (hg : g ≠ 0) :
    polyUnit (f * g) (mul_ne_zero hf hg) = polyUnit f hf * polyUnit g hg :=
  Units.ext (map_mul _ f g)

theorem PolyVal.theta_polyUnit (V : PolyVal E κ) (h1 : of p (-1 : κˣ) = 0)
    (f : Polynomial E) (hf : f ≠ 0) : V.theta h1 (of p (polyUnit f hf)) = V.cl p f := by
  have h0 : V.cl p 1 = 0 := by
    have := V.cl_mul p (one_ne_zero (α := Polynomial E)) one_ne_zero
    rw [mul_one] at this
    exact left_eq_add.mp this
  rw [PolyVal.theta, liftHom_of]
  show V.phi p (polyUnit f hf) = V.cl p f
  rw [V.phi_eq p _ hf one_ne_zero (by simp), h0, sub_zero]

/-- The matrices in the image of `theta` are upper triangular. -/
theorem PolyVal.theta_low (V : PolyVal E κ) (h1 : of p (-1 : κˣ) = 0)
    (x : MilnorK (RatFunc E) p) : V.theta h1 x 1 0 = 0 := by
  induction x using milnor_induction with
  | hof a =>
    rw [PolyVal.theta, liftHom_of]
    show (V.cl p _ - V.cl p _) 1 0 = 0
    simp [PolyVal.cl, tri]
  | hint n => rw [map_intCast, Matrix.intCast_apply, if_neg (by decide), Int.cast_zero]
  | hadd x y hx hy => rw [map_add, Matrix.add_apply, hx, hy, add_zero]
  | hmul x y hx hy =>
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, zero_mul, mul_zero, add_zero]

/-- The specialization at a place: the diagonal entry of `theta`. -/
noncomputable def PolyVal.sp (V : PolyVal E κ) (h1 : of p (-1 : κˣ) = 0) :
    MilnorK (RatFunc E) p →+* MilnorK κ p where
  toFun x := V.theta h1 x 0 0
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, V.theta_low h1 y, mul_zero, add_zero]
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

/-- The residue at a place: the off-diagonal entry of `theta`. -/
noncomputable def PolyVal.res (V : PolyVal E κ) (h1 : of p (-1 : κˣ) = 0) :
    MilnorK (RatFunc E) p →+ MilnorK κ p :=
  (Matrix.entryAddMonoidHom (MilnorK κ p) 0 1).comp (V.theta h1).toAddMonoidHom

/-- The residue of a product whose first factor has zero residue. -/
theorem PolyVal.res_mul (V : PolyVal E κ) (h1 : of p (-1 : κˣ) = 0) {x : MilnorK (RatFunc E) p}
    (hx : V.res h1 x = 0) (y : MilnorK (RatFunc E) p) :
    V.res h1 (x * y) = V.sp h1 x * V.res h1 y := by
  have : V.theta h1 (x * y) 0 1 = V.theta h1 x 0 0 * V.theta h1 y 0 1 + V.res h1 x * V.theta h1 y 1 1 := by
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  rw [hx, zero_mul, add_zero] at this
  exact this

/-- The classes with zero residue at a place form a subring. -/
noncomputable def PolyVal.unram (V : PolyVal E κ) (h1 : of p (-1 : κˣ) = 0) :
    Subring (MilnorK (RatFunc E) p) where
  carrier := {x | V.res h1 x = 0}
  mul_mem' {a b} ha hb := by
    show V.res h1 (a * b) = 0
    rw [V.res_mul h1 ha, show V.res h1 b = 0 from hb, mul_zero]
  one_mem' := by
    show V.theta h1 1 0 1 = 0
    rw [map_one]
    exact Matrix.one_apply_ne (by decide)
  add_mem' {a b} ha hb := by
    show V.res h1 (a + b) = 0
    rw [map_add, show V.res h1 a = 0 from ha, show V.res h1 b = 0 from hb, add_zero]
  zero_mem' := map_zero _
  neg_mem' {a} ha := by
    show V.res h1 (-a) = 0
    rw [map_neg, show V.res h1 a = 0 from ha, neg_zero]

theorem PolyVal.sp_res_polyUnit (V : PolyVal E κ) (h1 : of p (-1 : κˣ) = 0)
    (f : Polynomial E) (hf : f ≠ 0) :
    V.sp h1 (of p (polyUnit f hf)) = of p (V.r f) ∧
      V.res h1 (of p (polyUnit f hf)) = (V.v f : ℤ) := by
  have h := V.theta_polyUnit h1 f hf
  exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1⟩

end Residue

section Places

variable {E : Type*} [Field E]

/-- A monic irreducible polynomial over `E`: a finite place of `E(t)`. -/
structure MonicIrred (E : Type*) [Field E] where
  poly : Polynomial E
  monic : poly.Monic
  irred : Irreducible poly

theorem MonicIrred.ne_zero (π : MonicIrred E) : π.poly ≠ 0 := π.monic.ne_zero

theorem MonicIrred.natDegree_pos (π : MonicIrred E) : 0 < π.poly.natDegree :=
  π.irred.natDegree_pos

instance MonicIrred.instFact (π : MonicIrred E) : Fact (Irreducible π.poly) := ⟨π.irred⟩

theorem MonicIrred.not_dvd_of_ne {π₁ π₂ : MonicIrred E} (hne : π₁ ≠ π₂) :
    ¬ π₁.poly ∣ π₂.poly := fun hd => hne (by
  have := eq_of_monic_of_associated π₁.monic π₂.monic
    (π₁.irred.associated_of_dvd π₂.irred hd)
  cases π₁
  cases π₂
  simpa using this)

theorem mk_ne_zero_of_not_dvd (π : MonicIrred E) {f : Polynomial E} (h : ¬ π.poly ∣ f) :
    AdjoinRoot.mk π.poly f ≠ 0 := fun h0 => h (AdjoinRoot.mk_eq_zero.mp h0)

/-- `f` with the largest power of `π` divided out. -/
noncomputable def strip (π : MonicIrred E) (f : Polynomial E) : Polynomial E :=
  f /ₘ π.poly ^ multiplicity π.poly f

theorem ord_strip (π : MonicIrred E) {f g : Polynomial E} {n : ℕ} (hg : ¬ π.poly ∣ g)
    (e : f = π.poly ^ n * g) : multiplicity π.poly f = n ∧ strip π f = g := by
  have h : multiplicity π.poly f = n :=
    multiplicity_eq_of_dvd_of_not_dvd (e ▸ dvd_mul_right _ _) (by
      rw [e, pow_succ]
      exact fun h => hg ((mul_dvd_mul_iff_left (pow_ne_zero n π.ne_zero)).mp h))
  exact ⟨h, by rw [strip, h, e, mul_divByMonic_cancel_left _ (π.monic.pow n)]⟩

theorem exists_strip (π : MonicIrred E) {f : Polynomial E} (hf : f ≠ 0) :
    f = π.poly ^ multiplicity π.poly f * strip π f ∧ ¬ π.poly ∣ strip π f := by
  obtain ⟨n, g, hg, e⟩ := WfDvdMonoid.max_power_factor hf π.irred
  obtain ⟨h1, h2⟩ := ord_strip π hg e
  rw [h1, h2]
  exact ⟨e, hg⟩

/-- The place of `E(t)` at a monic irreducible polynomial, with residue field `E[X]/π`. -/
noncomputable def finVal (π : MonicIrred E) : PolyVal E (AdjoinRoot π.poly) where
  v f := multiplicity π.poly f
  r f := open Classical in
    if hf : f ≠ 0 then Units.mk0 (AdjoinRoot.mk π.poly (strip π f))
      (mk_ne_zero_of_not_dvd π (exists_strip π hf).2) else 1
  mul f g hf hg := by
    obtain ⟨ef, nf⟩ := exists_strip π hf
    obtain ⟨eg, ng⟩ := exists_strip π hg
    obtain ⟨h1, h2⟩ := ord_strip π (fun h => (π.irred.prime.dvd_or_dvd h).elim nf ng)
      (show f * g = π.poly ^ (multiplicity π.poly f + multiplicity π.poly g) *
        (strip π f * strip π g) by rw [pow_add, mul_mul_mul_comm, ← ef, ← eg])
    refine ⟨by rw [h1, Nat.cast_add], ?_⟩
    rw [dif_pos hf, dif_pos hg, dif_pos (mul_ne_zero hf hg)]
    exact Units.ext (by simp [h2])
  add f g hf hg hfg := by
    obtain ⟨ef, nf⟩ := exists_strip π hf
    obtain ⟨eg, ng⟩ := exists_strip π hg
    rw [dif_pos hf, dif_pos hg, dif_pos hfg]
    constructor
    · intro hlt
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Int.ofNat_lt.mp hlt)
      obtain ⟨h1, h2⟩ := ord_strip π (f := f + g) (n := multiplicity π.poly f)
        (g := strip π f + π.poly ^ (m + 1) * strip π g)
        (fun hd => nf ((dvd_add_left (dvd_mul_of_dvd_left
          (dvd_pow_self _ (Nat.succ_ne_zero m)) _)).mp hd))
        (by
          conv_lhs => rw [ef, eg, hm, add_assoc, pow_add]
          ring)
      exact ⟨by rw [h1], Units.ext (by simp [h2])⟩
    · intro heq
      have hfac : f + g = π.poly ^ multiplicity π.poly f * (strip π f + strip π g) := by
        conv_lhs => rw [ef, eg, ← Int.ofNat_inj.mp heq]
        ring
      by_cases hd : π.poly ∣ strip π f + strip π g
      · left
        refine ⟨Int.ofNat_lt.mpr ((FiniteMultiplicity.of_prime_left π.irred.prime
          hfg).le_multiplicity_of_pow_dvd ?_), ?_⟩
        · rw [hfac, pow_succ]
          exact mul_dvd_mul_left _ hd
        · simp only [Units.val_mk0]
          rw [← map_add, AdjoinRoot.mk_eq_zero]
          exact hd
      · right
        obtain ⟨h1, h2⟩ := ord_strip π hd hfac
        exact ⟨by rw [h1], by simp [h2]⟩

theorem finVal_of_not_dvd (π : MonicIrred E) {f : Polynomial E} (hf : f ≠ 0)
    (hd : ¬ π.poly ∣ f) : (finVal π).v f = 0 ∧
      (finVal π).r f = Units.mk0 (AdjoinRoot.mk π.poly f) (mk_ne_zero_of_not_dvd π hd) := by
  obtain ⟨h1, h2⟩ := ord_strip π (n := 0) (f := f) hd (by simp)
  refine ⟨by show ((multiplicity π.poly f : ℕ) : ℤ) = 0; rw [h1]; rfl, ?_⟩
  exact (dif_pos hf).trans (Units.ext (by simp [h2]))

theorem finVal_self (π : MonicIrred E) : (finVal π).v π.poly = 1 ∧ (finVal π).r π.poly = 1 := by
  obtain ⟨h1, h2⟩ := ord_strip π (f := π.poly) (g := 1) (n := 1)
    (fun h => π.irred.not_isUnit (isUnit_of_dvd_one h)) (by simp)
  refine ⟨by show ((multiplicity π.poly π.poly : ℕ) : ℤ) = 1; rw [h1]; rfl, ?_⟩
  exact (dif_pos π.ne_zero).trans (Units.ext (by simp [h2]))

/-- The place of `E(t)` at infinity, with uniformizer `1/t`. -/
noncomputable def infVal (E : Type*) [Field E] : PolyVal E E where
  v f := -(f.natDegree : ℤ)
  r f := open Classical in
    if hf : f ≠ 0 then Units.mk0 f.leadingCoeff (leadingCoeff_ne_zero.mpr hf) else 1
  mul f g hf hg := by
    refine ⟨by rw [natDegree_mul hf hg]; push_cast; ring, ?_⟩
    rw [dif_pos hf, dif_pos hg, dif_pos (mul_ne_zero hf hg)]
    ext
    simp
  add f g hf hg hfg := by
    rw [dif_pos hf, dif_pos hg, dif_pos hfg]
    constructor
    · intro hlt
      have hlt' : g.natDegree < f.natDegree := by omega
      refine ⟨by rw [natDegree_add_eq_left_of_natDegree_lt hlt'], Units.ext ?_⟩
      simp [leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt')]
    · intro heq
      have heq' : f.natDegree = g.natDegree := by omega
      have hdeg : f.degree = g.degree := by
        rw [degree_eq_natDegree hf, degree_eq_natDegree hg, heq']
      by_cases hl : f.leadingCoeff + g.leadingCoeff = 0
      · left
        refine ⟨?_, by simpa using hl⟩
        have hle : (f + g).natDegree ≤ f.natDegree :=
          (natDegree_add_le f g).trans (by rw [heq', max_self])
        have hne : (f + g).natDegree ≠ f.natDegree := by
          intro h
          apply hfg
          rw [← leadingCoeff_eq_zero, leadingCoeff, h, coeff_add, coeff_natDegree, heq',
            coeff_natDegree]
          exact hl
        have : (f + g).natDegree < f.natDegree := lt_of_le_of_ne hle hne
        omega
      · right
        have h1 := degree_add_eq_of_leadingCoeff_add_ne_zero hl
        rw [← hdeg, max_self] at h1
        refine ⟨by rw [natDegree_eq_of_degree_eq h1], ?_⟩
        simp [leadingCoeff_add_of_degree_eq hdeg hl]

theorem infVal_apply {f : Polynomial E} (hf : f ≠ 0) : (infVal E).v f = -(f.natDegree : ℤ) ∧
    (infVal E).r f = Units.mk0 f.leadingCoeff (leadingCoeff_ne_zero.mpr hf) := by
  exact ⟨rfl, dif_pos hf⟩

end Places

end ZMLPrelude

section ZMLCore

open MilnorK Polynomial

section Core

variable {E : Type*} [Field E] {p : ℕ}

/-- The class of a nonzero polynomial. -/
noncomputable def cls (p : ℕ) (f : Polynomial E) (hf : f ≠ 0) : MilnorK (RatFunc E) p :=
  of p (polyUnit f hf)

theorem cls_mul (f g : Polynomial E) (hf : f ≠ 0) (hg : g ≠ 0) :
    cls p (f * g) (mul_ne_zero hf hg) = cls p f hf + cls p g hg := by
  rw [cls, polyUnit_mul f g hf hg, of_mul]; rfl

theorem cls_congr {f g : Polynomial E} (h : f = g) (hf : f ≠ 0) :
    cls p f hf = cls p g (h ▸ hf) := by subst h; rfl

/-- Steinberg's relation for polynomials: `{f/h}{g/h} = 0` when `f + g = h`. -/
theorem cls_steinberg {f g h : Polynomial E} (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (e : f + g = h) : (cls p f hf - cls p h hh) * (cls p g hg - cls p h hh) = 0 := by
  have hS : ((polyUnit f hf * (polyUnit h hh)⁻¹ : (RatFunc E)ˣ) : RatFunc E) +
      ((polyUnit g hg * (polyUnit h hh)⁻¹ : (RatFunc E)ˣ) : RatFunc E) = 1 := by
    have h0 : algebraMap (Polynomial E) (RatFunc E) h ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial E) (RatFunc E))).mpr hh
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, val_polyUnit]
    rw [← add_mul, ← map_add, e, mul_inv_cancel₀ h0]
  have := of_mul_of_eq_zero p _ _ hS
  rwa [of_mul, of_mul, of_inv, ← sub_eq_add_neg, ← sub_eq_add_neg] at this

/-- The constants, as a ring homomorphism `K(E) → K(E(t))`. -/
noncomputable def iota (E : Type*) [Field E] (p : ℕ) : MilnorK E p →+* MilnorK (RatFunc E) p :=
  mapRingHom p (algebraMap E (RatFunc E))

theorem iota_of (c : Eˣ) :
    iota E p (of p c) = cls p (C (c : E)) (C_ne_zero.mpr c.ne_zero) := by
  rw [iota, mapRingHom_of, cls]
  congr 1
  apply Units.ext
  simp [polyUnit, RatFunc.algebraMap_C]

/-- At a place where the nonzero constants are units with residues given by `j`, the constants
`K(E)` have zero residue and specialize through `j`. -/
theorem PolyVal.sp_res_iota {κ : Type*} [Field κ] (V : PolyVal E κ) (hκ : of p (-1 : κˣ) = 0)
    (j : E →+* κ)
    (hC : ∀ c : Eˣ, V.v (C (c : E)) = 0 ∧ V.r (C (c : E)) = Units.map j.toMonoidHom c)
    (y : MilnorK E p) :
    V.sp hκ (iota E p y) = mapRingHom p j y ∧ V.res hκ (iota E p y) = 0 := by
  have hc : ∀ c : Eˣ, V.sp hκ (iota E p (of p c)) = of p (Units.map j.toMonoidHom c) ∧
      V.res hκ (iota E p (of p c)) = 0 := by
    intro c
    have h := V.sp_res_polyUnit hκ _ (C_ne_zero.mpr c.ne_zero)
    rw [(hC c).1, (hC c).2, Int.cast_zero] at h
    rw [iota_of]
    exact h
  constructor
  · have : (V.sp hκ).comp (iota E p) = mapRingHom p j := milnor_hom_ext _ _ fun c => by
      rw [RingHom.comp_apply, (hc c).1, mapRingHom_of]
    exact congrArg (fun h => h y) this
  · show iota E p y ∈ V.unram hκ
    induction y using milnor_induction with
    | hof c => exact (hc c).2
    | hint n => rw [map_intCast]; exact intCast_mem _ n
    | hadd x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
    | hmul x y hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy

/-- The specialization homomorphism at a monic irreducible polynomial. -/
noncomputable def spPi (h1 : of p (-1 : Eˣ) = 0) (π : MonicIrred E) :
    MilnorK (RatFunc E) p →+* MilnorK (AdjoinRoot π.poly) p :=
  (finVal π).sp (of_neg_one_map (algebraMap E (AdjoinRoot π.poly)) h1)

/-- The residue map at a monic irreducible polynomial. -/
noncomputable def resPi (h1 : of p (-1 : Eˣ) = 0) (π : MonicIrred E) :
    MilnorK (RatFunc E) p →+ MilnorK (AdjoinRoot π.poly) p :=
  (finVal π).res (of_neg_one_map (algebraMap E (AdjoinRoot π.poly)) h1)

theorem resPi_mul (h1 : of p (-1 : Eˣ) = 0) (π : MonicIrred E) {x : MilnorK (RatFunc E) p}
    (hx : resPi h1 π x = 0) (y : MilnorK (RatFunc E) p) :
    resPi h1 π (x * y) = spPi h1 π x * resPi h1 π y :=
  (finVal π).res_mul _ hx y

theorem spPi_cls_not_dvd (h1 : of p (-1 : Eˣ) = 0) (π : MonicIrred E) (f : Polynomial E)
    (hf : f ≠ 0) (hd : ¬ π.poly ∣ f) :
    spPi h1 π (cls p f hf) =
        of p (Units.mk0 (AdjoinRoot.mk π.poly f) (mk_ne_zero_of_not_dvd π hd)) ∧
      resPi h1 π (cls p f hf) = 0 := by
  obtain ⟨hv, hr⟩ := finVal_of_not_dvd π hf hd
  have h := (finVal π).sp_res_polyUnit (of_neg_one_map (algebraMap E (AdjoinRoot π.poly)) h1) f hf
  rw [hv, hr, Int.cast_zero] at h
  exact h

theorem resPi_cls_self (h1 : of p (-1 : Eˣ) = 0) (π : MonicIrred E) :
    resPi h1 π (cls p π.poly π.ne_zero) = 1 := by
  have h := ((finVal π).sp_res_polyUnit (of_neg_one_map (algebraMap E (AdjoinRoot π.poly)) h1)
    π.poly π.ne_zero).2
  rw [(finVal_self π).1, Int.cast_one] at h
  exact h

theorem spPi_iota (h1 : of p (-1 : Eˣ) = 0) (π : MonicIrred E) (y : MilnorK E p) :
    spPi h1 π (iota E p y) = mapRingHom p (algebraMap E (AdjoinRoot π.poly)) y ∧
      resPi h1 π (iota E p y) = 0 :=
  (finVal π).sp_res_iota _ _ (fun c => by
    have hc : C (c : E) ≠ 0 := C_ne_zero.mpr c.ne_zero
    obtain ⟨hv, hr⟩ := finVal_of_not_dvd π hc
      (not_dvd_of_natDegree_lt hc (by rw [natDegree_C]; exact π.natDegree_pos))
    exact ⟨hv, hr.trans (Units.ext rfl)⟩) y

theorem inf_cls (h1 : of p (-1 : Eˣ) = 0) (f : Polynomial E) (hf : f ≠ 0) :
    (infVal E).sp h1 (cls p f hf) =
        of p (Units.mk0 f.leadingCoeff (leadingCoeff_ne_zero.mpr hf)) ∧
      (infVal E).res h1 (cls p f hf) = ((-(f.natDegree : ℤ) : ℤ) : MilnorK E p) := by
  obtain ⟨hv, hr⟩ := infVal_apply hf
  have h := (infVal E).sp_res_polyUnit h1 f hf
  rw [hv, hr] at h
  exact h

theorem inf_iota (h1 : of p (-1 : Eˣ) = 0) (y : MilnorK E p) :
    (infVal E).sp h1 (iota E p y) = y ∧ (infVal E).res h1 (iota E p y) = 0 := by
  have h := (infVal E).sp_res_iota h1 (RingHom.id E) (fun c => by
    obtain ⟨hv, hr⟩ := infVal_apply (C_ne_zero.mpr c.ne_zero)
    exact ⟨by rw [hv, natDegree_C]; rfl, hr.trans (Units.ext (leadingCoeff_C _))⟩) y
  rw [mapRingHom_id] at h
  exact h

/-- Milnor's filtration: the subring generated by the classes of the polynomials of degree `≤ d`. -/
noncomputable def Afil (E : Type*) [Field E] (p d : ℕ) : Subring (MilnorK (RatFunc E) p) :=
  Subring.closure {x | ∃ (f : Polynomial E) (hf : f ≠ 0), f.natDegree ≤ d ∧ x = cls p f hf}

theorem cls_mem_Afil {d : ℕ} (f : Polynomial E) (hf : f ≠ 0) (hd : f.natDegree ≤ d) :
    cls p f hf ∈ Afil E p d :=
  Subring.subset_closure ⟨f, hf, hd, rfl⟩

theorem Afil_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : Afil E p d₁ ≤ Afil E p d₂ := by
  apply Subring.closure_mono
  rintro _ ⟨f, hf, hd, rfl⟩
  exact ⟨f, hf, hd.trans h, rfl⟩

theorem parity_mem_Afil {d : ℕ} {x : MilnorK (RatFunc E) p} (hx : x ∈ Afil E p d) :
    parity (RatFunc E) p x ∈ Afil E p d := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨f, hf, hd, rfl⟩ := hx
    rw [cls, parity_of]
    exact Subring.neg_mem _ (cls_mem_Afil f hf hd)
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | neg x _ hx => rw [map_neg]; exact Subring.neg_mem _ hx
  | mul x y _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy

theorem exists_mem_Afil (x : MilnorK (RatFunc E) p) : ∃ d, x ∈ Afil E p d := by
  induction x using milnor_induction with
  | hof a =>
    refine ⟨max a.1.num.natDegree a.1.denom.natDegree, ?_⟩
    have h : of p a = cls p a.1.num (RatFunc.num_ne_zero a.ne_zero) -
        cls p a.1.denom (RatFunc.denom_ne_zero a.1) := by
      rw [cls, cls, sub_eq_add_neg, ← of_inv, ← of_mul]
      exact congrArg _ (Units.ext (by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, val_polyUnit, val_polyUnit,
          ← div_eq_mul_inv, RatFunc.num_div_denom]))
    rw [h]
    exact Subring.sub_mem _ (cls_mem_Afil _ _ (le_max_left _ _))
      (cls_mem_Afil _ _ (le_max_right _ _))
  | hint n => exact ⟨0, intCast_mem _ n⟩
  | hadd x y hx hy =>
    obtain ⟨d₁, h₁⟩ := hx
    obtain ⟨d₂, h₂⟩ := hy
    exact ⟨max d₁ d₂, Subring.add_mem _ (Afil_mono (le_max_left _ _) h₁)
      (Afil_mono (le_max_right _ _) h₂)⟩
  | hmul x y hx hy =>
    obtain ⟨d₁, h₁⟩ := hx
    obtain ⟨d₂, h₂⟩ := hy
    exact ⟨max d₁ d₂, Subring.mul_mem _ (Afil_mono (le_max_left _ _) h₁)
      (Afil_mono (le_max_right _ _) h₂)⟩

theorem resPi_Afil (h1 : of p (-1 : Eˣ) = 0) (π : MonicIrred E) {d : ℕ}
    (hd : d < π.poly.natDegree) {z : MilnorK (RatFunc E) p} (hz : z ∈ Afil E p d) :
    resPi h1 π z = 0 := by
  have : Afil E p d ≤ (finVal π).unram (of_neg_one_map (algebraMap E (AdjoinRoot π.poly)) h1) := by
    rw [Afil, Subring.closure_le]
    rintro _ ⟨f, hf, hfd, rfl⟩
    exact (spPi_cls_not_dvd h1 π f hf (not_dvd_of_natDegree_lt hf (by omega))).2
  exact this hz

theorem Afil_zero_le_range : Afil E p 0 ≤ (iota E p).range := by
  rw [Afil, Subring.closure_le]
  rintro _ ⟨f, hf, hfd, rfl⟩
  have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_le_zero hfd
  have hc : f.coeff 0 ≠ 0 := by
    intro h; apply hf; rw [hfC, h, C_0]
  refine ⟨of p (Units.mk0 _ hc), ?_⟩
  rw [iota_of]
  exact (cls_congr hfC hf).symm

/-! ### The structure of `A_{d+1}` over `A_d` -/

theorem poly_trichotomy {d : ℕ} (f : Polynomial E) (hf : f ≠ 0) (hd : f.natDegree ≤ d + 1) :
    f.natDegree ≤ d ∨
    (∃ f₁ f₂ : Polynomial E, f = f₁ * f₂ ∧ f₁.natDegree ≤ d ∧ f₂.natDegree ≤ d) ∨
    (∃ (c : E) (π : MonicIrred E), c ≠ 0 ∧ π.poly.natDegree = d + 1 ∧ f = C c * π.poly) := by
  by_cases hlow : f.natDegree ≤ d
  · exact Or.inl hlow
  have hlc := leadingCoeff_ne_zero.mpr hf
  have hmon := monic_mul_leadingCoeff_inv hf
  have hdeg : (f * C f.leadingCoeff⁻¹).natDegree = d + 1 := by
    rw [natDegree_mul_C (inv_ne_zero hlc)]
    omega
  have hfm : f = C f.leadingCoeff * (f * C f.leadingCoeff⁻¹) := by
    rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ hlc, C_1, mul_one]
  by_cases hirr : Irreducible (f * C f.leadingCoeff⁻¹)
  · exact Or.inr (Or.inr ⟨_, ⟨_, hmon, hirr⟩, hlc, hdeg, hfm⟩)
  rw [hmon.irreducible_iff_natDegree] at hirr
  push Not at hirr
  obtain ⟨a, b, ha, hb, hab, ha0, hb0⟩ := hirr (fun h => by
    rw [h, natDegree_one] at hdeg
    omega)
  have hsum : a.natDegree + b.natDegree = d + 1 := by
    rw [← hdeg, ← hab, natDegree_mul ha.ne_zero hb.ne_zero]
  exact Or.inr (Or.inl ⟨C f.leadingCoeff * a, b, by rw [mul_assoc, hab, ← hfm],
    by rw [natDegree_C_mul hlc]; omega, by omega⟩)

theorem MonicIrred.ext' {π π' : MonicIrred E} (h : π.poly = π'.poly) : π = π' := by
  cases π; cases π'; simp_all

theorem cls_two_pi (h1 : of p (-1 : Eˣ) = 0) {π π' : MonicIrred E}
    (hdeg : π.poly.natDegree = π'.poly.natDegree) (hne : π ≠ π') :
    ∃ (r : Polynomial E) (hr : r ≠ 0), r.natDegree < π.poly.natDegree ∧
      cls p π.poly π.ne_zero * cls p π'.poly π'.ne_zero =
        cls p r hr * cls p π'.poly π'.ne_zero - cls p r hr * cls p π.poly π.ne_zero := by
  have hr0 : π.poly - π'.poly ≠ 0 := fun h => hne (MonicIrred.ext' (sub_eq_zero.mp h))
  have hrd : (π.poly - π'.poly).natDegree < π.poly.natDegree :=
    natDegree_lt_natDegree hr0 (degree_sub_lt_left (by
      rw [degree_eq_natDegree π.ne_zero, degree_eq_natDegree π'.ne_zero, hdeg]) π.ne_zero
        (by rw [π.monic.leadingCoeff, π'.monic.leadingCoeff]))
  refine ⟨_, hr0, hrd, ?_⟩
  have hst := cls_steinberg (p := p) hr0 π'.ne_zero π.ne_zero (sub_add_cancel _ _)
  have hPP : cls p π.poly π.ne_zero * cls p π.poly π.ne_zero = 0 :=
    of_mul_self (of_neg_one_map (algebraMap E (RatFunc E)) h1) _
  rw [sub_mul, mul_sub, mul_sub, hPP, sub_zero] at hst
  exact (sub_eq_zero.mp hst).symm

/-- `A_d + ∑_π A_d {π}`, the sum over the monic irreducibles of degree `d + 1`. -/
noncomputable def Bfil (E : Type*) [Field E] (p d : ℕ) : AddSubgroup (MilnorK (RatFunc E) p) :=
  AddSubgroup.closure ((Afil E p d : Set (MilnorK (RatFunc E) p)) ∪
    {x | ∃ z ∈ Afil E p d, ∃ π : MonicIrred E, π.poly.natDegree = d + 1 ∧
      x = z * cls p π.poly π.ne_zero})

theorem Afil_le_Bfil {d : ℕ} {x : MilnorK (RatFunc E) p} (hx : x ∈ Afil E p d) :
    x ∈ Bfil E p d :=
  AddSubgroup.subset_closure (Or.inl hx)

theorem mul_cls_mem_Bfil {d : ℕ} {z : MilnorK (RatFunc E) p} (hz : z ∈ Afil E p d)
    {π : MonicIrred E} (hdeg : π.poly.natDegree = d + 1) :
    z * cls p π.poly π.ne_zero ∈ Bfil E p d :=
  AddSubgroup.subset_closure (Or.inr ⟨z, hz, π, hdeg, rfl⟩)

theorem Bfil_mul_Afil (h1 : of p (-1 : Eˣ) = 0) {d : ℕ} {b a : MilnorK (RatFunc E) p}
    (hb : b ∈ Bfil E p d) (ha : a ∈ Afil E p d) : b * a ∈ Bfil E p d := by
  induction hb using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, π, hdeg, rfl⟩
    · exact Afil_le_Bfil (Subring.mul_mem _ hx ha)
    · rw [mul_assoc, cls, of_mul_comm (of_neg_one_map (algebraMap E (RatFunc E)) h1), ← mul_assoc]
      exact mul_cls_mem_Bfil (Subring.mul_mem _ hz (parity_mem_Afil ha)) hdeg
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [mk_neg_mul]; exact neg_mem hx

theorem Bfil_mul_cls (h1 : of p (-1 : Eˣ) = 0) {d : ℕ} {b : MilnorK (RatFunc E) p}
    (hb : b ∈ Bfil E p d) (π' : MonicIrred E) (hdeg' : π'.poly.natDegree = d + 1) :
    b * cls p π'.poly π'.ne_zero ∈ Bfil E p d := by
  induction hb using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, π, hdeg, rfl⟩
    · exact mul_cls_mem_Bfil hx hdeg'
    · by_cases h : π = π'
      · subst h
        rw [mul_assoc, cls, of_mul_self (of_neg_one_map (algebraMap E (RatFunc E)) h1), mul_zero]
        exact zero_mem _
      · obtain ⟨r, hr, hrdeg, hid⟩ := cls_two_pi (p := p) h1 (hdeg.trans hdeg'.symm) h
        rw [mul_assoc, hid, mul_sub, ← mul_assoc, ← mul_assoc]
        have hzr : z * cls p r hr ∈ Afil E p d :=
          Subring.mul_mem _ hz (cls_mem_Afil r hr (by omega))
        exact sub_mem (mul_cls_mem_Bfil hzr hdeg') (mul_cls_mem_Bfil hzr hdeg)
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [mk_neg_mul]; exact neg_mem hx

theorem Afil_succ_le_Bfil (h1 : of p (-1 : Eˣ) = 0) {d : ℕ} {x : MilnorK (RatFunc E) p}
    (hx : x ∈ Afil E p (d + 1)) : x ∈ Bfil E p d := by
  suffices h : ∀ b ∈ Bfil E p d, b * x ∈ Bfil E p d by
    simpa using h 1 (Afil_le_Bfil (Subring.one_mem _))
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨f, hf, hfd, rfl⟩ := hx
    intro b hb
    rcases poly_trichotomy f hf hfd with h | ⟨f₁, f₂, rfl, h₁, h₂⟩ | ⟨c, π, hc, hdeg, rfl⟩
    · exact Bfil_mul_Afil h1 hb (cls_mem_Afil f hf h)
    · have hf₁ : f₁ ≠ 0 := left_ne_zero_of_mul hf
      have hf₂ : f₂ ≠ 0 := right_ne_zero_of_mul hf
      rw [cls_mul f₁ f₂ hf₁ hf₂]
      exact Bfil_mul_Afil h1 hb
        (Subring.add_mem _ (cls_mem_Afil f₁ hf₁ h₁) (cls_mem_Afil f₂ hf₂ h₂))
    · rw [cls_mul (C c) π.poly (C_ne_zero.mpr hc) π.ne_zero, mul_add]
      exact add_mem (Bfil_mul_Afil h1 hb (cls_mem_Afil _ _ (by simp)))
        (Bfil_mul_cls h1 hb π hdeg)
  | zero => intro b hb; rw [mul_zero]; exact zero_mem _
  | one => intro b hb; rw [mul_one]; exact hb
  | add x y _ _ hx hy => intro b hb; rw [mul_add]; exact add_mem (hx b hb) (hy b hb)
  | neg x _ hx => intro b hb; rw [mk_mul_neg]; exact neg_mem (hx b hb)
  | mul x y _ _ hx hy => intro b hb; rw [← mul_assoc]; exact hy _ (hx b hb)

/-- Every element of `A_d + ∑_π A_d {π}` is `z₀ + ∑_π c_π {π}` with finitely many `c_π ∈ A_d`. -/
theorem Bfil_repr {d : ℕ} {x : MilnorK (RatFunc E) p} (hx : x ∈ Bfil E p d) :
    ∃ c : MonicIrred E →₀ MilnorK (RatFunc E) p, (∀ π, c π ∈ Afil E p d) ∧
      (∀ π ∈ c.support, π.poly.natDegree = d + 1) ∧
      x - c.sum (fun π z => z * cls p π.poly π.ne_zero) ∈ Afil E p d := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨z, hz, π, hdeg, rfl⟩
    · exact ⟨0, fun _ => Subring.zero_mem _, by simp, by simpa using hx⟩
    · refine ⟨Finsupp.single π z, fun π' => ?_, fun π' hπ' => ?_, ?_⟩
      · rw [Finsupp.single_apply]; split_ifs
        · exact hz
        · exact Subring.zero_mem _
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hπ')]; exact hdeg
      · rw [Finsupp.sum_single_index (zero_mul _), sub_self]; exact Subring.zero_mem _
  | zero => exact ⟨0, fun _ => Subring.zero_mem _, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, hc₁, hd₁, h₁⟩ := hx
    obtain ⟨c₂, hc₂, hd₂, h₂⟩ := hy
    refine ⟨c₁ + c₂, fun π => Subring.add_mem _ (hc₁ π) (hc₂ π), fun π hπ => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hπ) with h | h
      · exact hd₁ π h
      · exact hd₂ π h
    · rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      have := Subring.add_mem _ h₁ h₂
      convert this using 1
      abel
  | neg x _ hx =>
    obtain ⟨c, hc, hd, h⟩ := hx
    refine ⟨-c, fun π => Subring.neg_mem _ (hc π), fun π hπ => hd π (by simpa using hπ), ?_⟩
    have e : (-c).sum (fun π z => z * cls p π.poly π.ne_zero) =
        -c.sum (fun π z => z * cls p π.poly π.ne_zero) := by
      rw [Finsupp.sum_neg_index (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun π _ => mk_neg_mul _ _
    rw [e]
    have := Subring.neg_mem _ h
    convert this using 1
    abel

/-! ### The key lemma: the action of `K(E[X]/q)` on `A_d / I` -/

noncomputable def repPoly (q : MonicIrred E) (x : AdjoinRoot q.poly) : Polynomial E :=
  Function.surjInv AdjoinRoot.mk_surjective x %ₘ q.poly

theorem mk_repPoly (q : MonicIrred E) (x : AdjoinRoot q.poly) :
    AdjoinRoot.mk q.poly (repPoly q x) = x := by
  have h := modByMonic_add_div (Function.surjInv AdjoinRoot.mk_surjective x) q.poly
  have hx := Function.surjInv_eq (f := AdjoinRoot.mk q.poly) AdjoinRoot.mk_surjective x
  have := congrArg (AdjoinRoot.mk q.poly) h
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, hx] at this
  exact this

theorem repPoly_natDegree_lt (q : MonicIrred E) (x : AdjoinRoot q.poly) :
    (repPoly q x).natDegree < q.poly.natDegree := by
  refine natDegree_modByMonic_lt _ q.monic ?_
  intro h
  have := q.natDegree_pos
  rw [h, natDegree_one] at this
  omega

theorem repPoly_unique (q : MonicIrred E) {g : Polynomial E}
    (hg : g.natDegree < q.poly.natDegree) : g = repPoly q (AdjoinRoot.mk q.poly g) := by
  have hdvd : q.poly ∣ g - repPoly q (AdjoinRoot.mk q.poly g) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, mk_repPoly, sub_self]
  have hlt : (g - repPoly q (AdjoinRoot.mk q.poly g)).natDegree < q.poly.natDegree :=
    (natDegree_sub_le _ _).trans_lt (max_lt hg (repPoly_natDegree_lt q _))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hdvd hlt)

theorem repPoly_ne_zero (q : MonicIrred E) {x : AdjoinRoot q.poly} (hx : x ≠ 0) :
    repPoly q x ≠ 0 := by
  intro h; apply hx; rw [← mk_repPoly q x, h, map_zero]

/-- The class of the lift of degree `< deg q` of a unit of `E[X]/q`. -/
noncomputable def repCls (p : ℕ) (q : MonicIrred E) (x : (AdjoinRoot q.poly)ˣ) :
    MilnorK (RatFunc E) p :=
  cls p (repPoly q x) (repPoly_ne_zero q x.ne_zero)

theorem repCls_mem {d : ℕ} (q : MonicIrred E) (hq : q.poly.natDegree = d + 1)
    (x : (AdjoinRoot q.poly)ˣ) : repCls p q x ∈ Afil E p d :=
  cls_mem_Afil _ _ (by have := repPoly_natDegree_lt q (x : AdjoinRoot q.poly); omega)

theorem repCls_mk {d : ℕ} (q : MonicIrred E) (hq : q.poly.natDegree = d + 1)
    (f : Polynomial E) (hf : f ≠ 0) (hfd : f.natDegree ≤ d) (h : AdjoinRoot.mk q.poly f ≠ 0) :
    repCls p q (Units.mk0 _ h) = cls p f hf :=
  (cls_congr (repPoly_unique q (by omega)) hf).symm

/-- The left ideal `{z ∈ A_d : z {q} ∈ A_d}` of `A_d`. -/
noncomputable def keyIdeal (p d : ℕ) (q : MonicIrred E) :
    Submodule ↥(Afil E p d) ↥(Afil E p d) where
  carrier := {z | (z : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d}
  add_mem' := by
    intro a b ha hb
    show ((a + b : ↥(Afil E p d)) : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d
    rw [Subring.coe_add, add_mul]
    exact Subring.add_mem _ ha hb
  zero_mem' := by
    show ((0 : ↥(Afil E p d)) : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d
    rw [Subring.coe_zero, zero_mul]
    exact Subring.zero_mem _
  smul_mem' := by
    intro c z hz
    show ((c • z : ↥(Afil E p d)) : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d
    rw [smul_eq_mul, Subring.coe_mul, mul_assoc]
    exact Subring.mul_mem _ c.2 hz

theorem mem_keyIdeal {d : ℕ} (q : MonicIrred E) (z : ↥(Afil E p d)) :
    z ∈ keyIdeal p d q ↔ (z : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero ∈ Afil E p d :=
  Iff.rfl

theorem repCls_defect {d : ℕ} (q : MonicIrred E)
    (hq : q.poly.natDegree = d + 1) (a b : (AdjoinRoot q.poly)ˣ) :
    (repCls p q a + repCls p q b - repCls p q (a * b)) * cls p q.poly q.ne_zero ∈ Afil E p d := by
  have ha0 := repPoly_ne_zero q a.ne_zero
  have hb0 := repPoly_ne_zero q b.ne_zero
  have hab0 := repPoly_ne_zero q (a * b).ne_zero
  have hdvd : q.poly ∣ repPoly q (a : AdjoinRoot q.poly) * repPoly q (b : AdjoinRoot q.poly) -
      repPoly q ((a * b : (AdjoinRoot q.poly)ˣ) : AdjoinRoot q.poly) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, mk_repPoly, mk_repPoly, mk_repPoly,
      Units.val_mul, sub_self]
  obtain ⟨h, hh⟩ := hdvd
  have hA := repCls_mem (p := p) q hq a
  have hB := repCls_mem (p := p) q hq b
  have hAB := repCls_mem (p := p) q hq (a * b)
  have hD : repCls p q a + repCls p q b - repCls p q (a * b) ∈ Afil E p d :=
    Subring.sub_mem _ (Subring.add_mem _ hA hB) hAB
  have hmul : repCls p q a + repCls p q b = cls p _ (mul_ne_zero ha0 hb0) :=
    (cls_mul _ _ ha0 hb0).symm
  by_cases hh0 : h = 0
  · have : repCls p q a + repCls p q b = repCls p q (a * b) := by
      rw [hmul]
      exact cls_congr (by rw [hh0, mul_zero, sub_eq_zero] at hh; exact hh) _
    rw [this, sub_self, zero_mul]
    exact Subring.zero_mem _
  have hdh : (-h).natDegree ≤ d := by
    rw [natDegree_neg]
    have h1 : (repPoly q (a : AdjoinRoot q.poly) * repPoly q (b : AdjoinRoot q.poly) -
        repPoly q ((a * b : (AdjoinRoot q.poly)ˣ) : AdjoinRoot q.poly)).natDegree ≤ d + d := by
      have := repPoly_natDegree_lt q (a : AdjoinRoot q.poly)
      have := repPoly_natDegree_lt q (b : AdjoinRoot q.poly)
      have := repPoly_natDegree_lt q ((a * b : (AdjoinRoot q.poly)ˣ) : AdjoinRoot q.poly)
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by omega)
      · omega
    rw [hh, natDegree_mul q.ne_zero hh0, hq] at h1
    omega
  have hnh : -h ≠ 0 := neg_ne_zero.mpr hh0
  have hst := cls_steinberg (p := p) (mul_ne_zero ha0 hb0) (mul_ne_zero q.ne_zero hnh) hab0 (by
    rw [mul_neg, ← hh]; ring)
  rw [← hmul, cls_mul _ _ q.ne_zero hnh] at hst
  have hst' : (repCls p q a + repCls p q b - repCls p q (a * b)) *
      (cls p q.poly q.ne_zero + cls p (-h) hnh - repCls p q (a * b)) = 0 := hst
  rw [mul_sub, mul_add] at hst'
  have e : (repCls p q a + repCls p q b - repCls p q (a * b)) * cls p q.poly q.ne_zero =
      (repCls p q a + repCls p q b - repCls p q (a * b)) * repCls p q (a * b) -
      (repCls p q a + repCls p q b - repCls p q (a * b)) * cls p (-h) hnh := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero]
    exact hst'
  rw [e]
  exact Subring.sub_mem _ (Subring.mul_mem _ hD hAB)
    (Subring.mul_mem _ hD (cls_mem_Afil (-h) hnh hdh))

theorem repPoly_add_eq_one (q : MonicIrred E) (a b : (AdjoinRoot q.poly)ˣ)
    (hab : (a : AdjoinRoot q.poly) + (b : AdjoinRoot q.poly) = 1) :
    repPoly q (a : AdjoinRoot q.poly) + repPoly q (b : AdjoinRoot q.poly) = 1 := by
  have hpos := q.natDegree_pos
  have h1 := repPoly_unique q (g := repPoly q (a : AdjoinRoot q.poly) + repPoly q (b : AdjoinRoot q.poly))
    ((natDegree_add_le _ _).trans_lt (max_lt (repPoly_natDegree_lt q _) (repPoly_natDegree_lt q _)))
  have h2 := repPoly_unique q (g := (1 : Polynomial E)) (by rw [natDegree_one]; exact hpos)
  rw [map_add, mk_repPoly, mk_repPoly, hab] at h1
  rw [map_one] at h2
  rw [h1, ← h2]

/-- The action of `K(E[X]/q)` on `A_d / I` through the lifts of degree `< deg q`. -/
theorem exists_keyHom (h1 : of p (-1 : Eˣ) = 0) {d : ℕ} (q : MonicIrred E)
    (hq : q.poly.natDegree = d + 1) :
    ∃ Θ : MilnorK (AdjoinRoot q.poly) p →+* AddMonoid.End (↥(Afil E p d) ⧸ keyIdeal p d q),
      ∀ a : (AdjoinRoot q.poly)ˣ, Θ (of p a) =
        Module.toAddMonoidEnd ↥(Afil E p d) (↥(Afil E p d) ⧸ keyIdeal p d q)
          ⟨repCls p q a, repCls_mem q hq a⟩ := by
  let c : (AdjoinRoot q.poly)ˣ → ↥(Afil E p d) := fun a => ⟨repCls p q a, repCls_mem q hq a⟩
  let T := Module.toAddMonoidEnd ↥(Afil E p d) (↥(Afil E p d) ⧸ keyIdeal p d q)
  have hadd : ∀ a b : (AdjoinRoot q.poly)ˣ, T (c (a * b)) = T (c a) + T (c b) := by
    intro a b
    rw [← map_add]
    refine DFunLike.ext _ _ fun w => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    show c (a * b) • (Submodule.Quotient.mk z : ↥(Afil E p d) ⧸ keyIdeal p d q) =
      (c a + c b) • (Submodule.Quotient.mk z : ↥(Afil E p d) ⧸ keyIdeal p d q)
    rw [← Submodule.Quotient.mk_smul (keyIdeal p d q), ← Submodule.Quotient.mk_smul (keyIdeal p d q),
      Submodule.Quotient.eq, mem_keyIdeal]
    have hz : parity (RatFunc E) p (z : MilnorK (RatFunc E) p) ∈ Afil E p d := parity_mem_Afil z.2
    have : ((c (a * b) • z - (c a + c b) • z : ↥(Afil E p d)) : MilnorK (RatFunc E) p) *
        cls p q.poly q.ne_zero =
        -((repCls p q a + repCls p q b - repCls p q (a * b)) * cls p q.poly q.ne_zero *
          parity (RatFunc E) p (z : MilnorK (RatFunc E) p)) := by
      show (repCls p q (a * b) * (z : MilnorK (RatFunc E) p) -
          (repCls p q a + repCls p q b) * (z : MilnorK (RatFunc E) p)) * cls p q.poly q.ne_zero = _
      rw [← sub_mul, ← neg_sub, mk_neg_mul, mk_neg_mul, mul_assoc,
        show (z : MilnorK (RatFunc E) p) * cls p q.poly q.ne_zero = _ from
          mul_of_comm (of_neg_one_map (algebraMap E (RatFunc E)) h1) _ _, mul_assoc]
      rfl
    rw [this]
    exact Subring.neg_mem _ (Subring.mul_mem _ (repCls_defect q hq a b) hz)
  refine ⟨liftHom p (AddMonoidHom.mk' (fun a => T (c a.toMul)) (fun a b => hadd a.toMul b.toMul))
    (fun a b hab => ?_) ?_, fun a => liftHom_of p _ _ _ a⟩
  · show T (c a) * T (c b) = 0
    rw [← map_mul]
    have : c a * c b = 0 := by
      apply Subtype.ext
      show repCls p q a * repCls p q b = 0
      apply of_mul_of_eq_zero
      simp only [val_polyUnit, ← map_add, repPoly_add_eq_one q a b hab, map_one]
    rw [this, map_zero]
  · refine DFunLike.ext _ _ fun w => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [AddMonoid.End.natCast_apply, AddMonoid.End.zero_apply,
      ← Submodule.Quotient.mk_smul (keyIdeal p d q)]
    have : p • z = 0 := by
      apply Subtype.ext
      show ((p • z : ↥(Afil E p d)) : MilnorK (RatFunc E) p) = 0
      rw [AddSubmonoidClass.coe_nsmul]
      exact p_nsmul_eq_zero p _
    rw [this, Submodule.Quotient.mk_zero]

/-- **Key lemma.** If `z ∈ A_d` specializes to `0` at a monic irreducible `q` of degree `d + 1`,
then `z {q} ∈ A_d`. -/
theorem key_lemma (h1 : of p (-1 : Eˣ) = 0) {d : ℕ} (q : MonicIrred E)
    (hq : q.poly.natDegree = d + 1) {z : MilnorK (RatFunc E) p} (hz : z ∈ Afil E p d)
    (h0 : spPi h1 q z = 0) : z * cls p q.poly q.ne_zero ∈ Afil E p d := by
  obtain ⟨Θ, hΘ⟩ := exists_keyHom (p := p) h1 q hq
  have hag : ∀ {z : MilnorK (RatFunc E) p} (hz : z ∈ Afil E p d), Θ (spPi h1 q z) =
      Module.toAddMonoidEnd ↥(Afil E p d) (↥(Afil E p d) ⧸ keyIdeal p d q) ⟨z, hz⟩ := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨f, hf, hfd, rfl⟩ := hx
      have hnd : ¬ q.poly ∣ f := not_dvd_of_natDegree_lt hf (by omega)
      rw [(spPi_cls_not_dvd h1 q f hf hnd).1, hΘ]
      congr 1
      exact Subtype.ext (repCls_mk q hq f hf hfd _)
    | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
    | one => rw [map_one, map_one]; exact (map_one _).symm
    | add x y hx hy ihx ihy => rw [map_add, map_add, ihx, ihy, ← map_add]; rfl
    | neg x hx ih => rw [map_neg, map_neg, ih, ← map_neg]; rfl
    | mul x y hx hy ihx ihy => rw [map_mul, map_mul, ihx, ihy, ← map_mul]; rfl
  have h := hag hz
  rw [h0, map_zero] at h
  have h2 : (⟨z, hz⟩ : ↥(Afil E p d)) • (Submodule.Quotient.mk (1 : ↥(Afil E p d)) :
      ↥(Afil E p d) ⧸ keyIdeal p d q) = 0 :=
    (congrArg (fun T => T (Submodule.Quotient.mk (1 : ↥(Afil E p d)))) h).symm
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_keyIdeal] at h2
  simpa using h2

/-! ### Milnor's theorem: a class with zero residue at every finite place is constant -/

theorem resPi_mul_cls (h1 : of p (-1 : Eˣ) = 0) (q π : MonicIrred E) {d : ℕ}
    (hq : d < q.poly.natDegree) {z : MilnorK (RatFunc E) p} (hz : z ∈ Afil E p d) :
    (π ≠ q → resPi h1 q (z * cls p π.poly π.ne_zero) = 0) ∧
      resPi h1 q (z * cls p q.poly q.ne_zero) = spPi h1 q z := by
  have hm := resPi_mul h1 q (resPi_Afil h1 q hq hz)
  refine ⟨fun h => ?_, ?_⟩
  · rw [hm, (spPi_cls_not_dvd h1 q π.poly π.ne_zero (MonicIrred.not_dvd_of_ne (Ne.symm h))).2,
      mul_zero]
  · rw [hm, resPi_cls_self, mul_one]

theorem Afil_desc (h1 : of p (-1 : Eˣ) = 0) {d : ℕ} {x : MilnorK (RatFunc E) p}
    (hx : x ∈ Afil E p (d + 1))
    (h : ∀ q : MonicIrred E, q.poly.natDegree = d + 1 → resPi h1 q x = 0) :
    x ∈ Afil E p d := by
  classical
  obtain ⟨c, hc, hdeg, hxc⟩ := Bfil_repr (Afil_succ_le_Bfil h1 hx)
  suffices hs : c.sum (fun π z => z * cls p π.poly π.ne_zero) ∈ Afil E p d by
    have := Subring.add_mem _ hxc hs
    rwa [sub_add_cancel] at this
  refine Subring.sum_mem _ fun q hq => key_lemma h1 q (hdeg q hq) (hc q) ?_
  have hqd := hdeg q hq
  have h2 : resPi h1 q (c.sum fun π z => z * cls p π.poly π.ne_zero) = spPi h1 q (c q) := by
    rw [Finsupp.sum, map_sum, Finset.sum_eq_single q
      (fun π _ hne => (resPi_mul_cls h1 q π (by omega) (hc π)).1 hne) (fun hn => absurd hq hn)]
    exact (resPi_mul_cls h1 q q (by omega) (hc q)).2
  have h3 := resPi_Afil h1 q (Nat.lt_of_lt_of_eq (Nat.lt_succ_self d) hqd.symm) hxc
  rw [map_sub, h q hqd, h2, zero_sub, neg_eq_zero] at h3
  exact h3

/-- **Milnor's theorem** (grade-free): zero residue at every monic irreducible implies constant. -/
theorem milnor_ker (h1 : of p (-1 : Eˣ) = 0) {x : MilnorK (RatFunc E) p}
    (h : ∀ q : MonicIrred E, resPi h1 q x = 0) : x ∈ Afil E p 0 := by
  obtain ⟨d, hd⟩ := exists_mem_Afil x
  induction d with
  | zero => exact hd
  | succ d ih => exact ih (Afil_desc h1 hd (fun q _ => h q))

/-- **(PF-t)** If `y ∈ K(E)` dies in `K(E[X]/π)`, then `y {π} = 0` in `K(E(t))`. -/
theorem pf_t (h1 : of p (-1 : Eˣ) = 0) (π : MonicIrred E) (y : MilnorK E p)
    (hy : mapRingHom p (algebraMap E (AdjoinRoot π.poly)) y = 0) :
    iota E p y * cls p π.poly π.ne_zero = 0 := by
  have hker : iota E p y * cls p π.poly π.ne_zero ∈ Afil E p 0 := by
    apply milnor_ker h1
    intro q
    obtain ⟨e1, e2⟩ := spPi_iota h1 q y
    rw [resPi_mul h1 q e2, e1]
    by_cases h : q = π
    · subst h
      rw [hy, zero_mul]
    · rw [(spPi_cls_not_dvd h1 q π.poly π.ne_zero (MonicIrred.not_dvd_of_ne h)).2, mul_zero]
  obtain ⟨x₀, hx₀⟩ := Afil_zero_le_range hker
  have h2 := congrArg ((infVal E).sp h1) hx₀
  rw [(inf_iota h1 x₀).1, map_mul, (inf_cls h1 π.poly π.ne_zero).1,
    show Units.mk0 π.poly.leadingCoeff _ = 1 from Units.ext π.monic.leadingCoeff, of_one,
    mul_zero] at h2
  rw [← hx₀, h2, map_zero]

/-- The place `t = 0`. -/
noncomputable def monicIrredX (M : Type*) [Field M] : MonicIrred M := ⟨X, monic_X, irreducible_X⟩

theorem pf_zero (M : Type) [Field M] (μ : Polynomial M) [hμi : Fact (Irreducible μ)]
    (hμ : μ.Monic) (h1 : of p (-1 : Mˣ) = 0) (y : MilnorK M p)
    (hy : mapRingHom p (algebraMap M (AdjoinRoot μ)) y = 0) (h0 : μ.coeff 0 ≠ 0) :
    y * of p (Units.mk0 _ h0) = 0 := by
  have ht := pf_t h1 (⟨μ, hμ, hμi.out⟩ : MonicIrred M) y hy
  have hX : ¬ (monicIrredX M).poly ∣ μ := fun h => h0 (X_dvd_iff.mp h)
  have h2 := congrArg (spPi h1 (monicIrredX M)) ht
  rw [map_mul, map_zero] at h2
  rw [(spPi_iota h1 (monicIrredX M) y).1,
    (spPi_cls_not_dvd h1 (monicIrredX M) μ hμ.ne_zero hX).1] at h2
  let ev : AdjoinRoot (monicIrredX M).poly →+* M :=
    AdjoinRoot.lift (RingHom.id M) 0 (by simp [monicIrredX])
  have h3 := congrArg (mapRingHom p ev) h2
  rw [map_mul, map_zero, mapRingHom_comp_apply, mapRingHom_of] at h3
  have hid : ev.comp (algebraMap M (AdjoinRoot (monicIrredX M).poly)) = RingHom.id M := by
    ext c
    simp [ev, AdjoinRoot.algebraMap_eq]
  rw [hid, mapRingHom_id] at h3
  have hu : Units.map ev.toMonoidHom (Units.mk0 (AdjoinRoot.mk (monicIrredX M).poly μ)
      (mk_ne_zero_of_not_dvd (monicIrredX M) hX)) = Units.mk0 _ h0 := by
    apply Units.ext
    show ev (AdjoinRoot.mk (monicIrredX M).poly μ) = μ.coeff 0
    simp [ev, coeff_zero_eq_eval_zero]
  rw [hu] at h3
  exact h3

theorem inj_of_not_dvd (hp : p.Prime) (M : Type) [Field M] (μ : Polynomial M)
    [hμi : Fact (Irreducible μ)] (hμ : μ.Monic) (h1 : of p (-1 : Mˣ) = 0) (y : MilnorK M p)
    (hy : mapRingHom p (algebraMap M (AdjoinRoot μ)) y = 0) (hdeg : ¬ p ∣ μ.natDegree) :
    y = 0 := by
  have ht := pf_t h1 (⟨μ, hμ, hμi.out⟩ : MonicIrred M) y hy
  have h2 := congrArg ((infVal M).res h1) ht
  rw [map_zero, (infVal M).res_mul h1 (inf_iota h1 y).2, (inf_iota h1 y).1,
    (inf_cls h1 μ hμ.ne_zero).2, ← zsmul_eq_mul'] at h2
  have hn0 : (μ.natDegree : ℤ) • y = 0 := by
    rw [neg_zsmul, neg_eq_zero] at h2
    exact h2
  have hp0 : (p : ℤ) • y = 0 := by
    rw [natCast_zsmul]; exact p_nsmul_eq_zero p y
  obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) (μ.natDegree : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hdeg)
  calc y = (1 : ℤ) • y := (one_zsmul y).symm
    _ = (u * (p : ℤ) + v * (μ.natDegree : ℤ)) • y := by rw [huv]
    _ = u • ((p : ℤ) • y) + v • ((μ.natDegree : ℤ) • y) := by
        rw [add_zsmul, mul_smul, mul_smul]
    _ = 0 := by rw [hp0, hn0, zsmul_zero, zsmul_zero, add_zero]

end Core

end ZMLCore

section ZMLCont

open MilnorK

/-- Index type: the finite subsets of `S`. -/
abbrev cont_J {Ω : Type} (S : Set Ω) : Type := {T : Finset Ω // (T : Set Ω) ⊆ S}

/-- The Milnor K-ring of the subfield generated by a finite subset of `S`. -/
abbrev cont_K (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω)
    (T : cont_J S) : Type :=
  MilnorK ↥(IntermediateField.adjoin L (T.1 : Set Ω)) p

noncomputable def cont_sup {Ω : Type} {S : Set Ω} (T₁ T₂ : cont_J S) : cont_J S :=
  haveI : DecidableEq Ω := Classical.decEq Ω
  ⟨T₁.1 ∪ T₂.1, by
    rw [Finset.coe_union]
    exact Set.union_subset T₁.2 T₂.2⟩

theorem cont_sup_left {Ω : Type} {S : Set Ω} (T₁ T₂ : cont_J S) : T₁.1 ⊆ (cont_sup T₁ T₂).1 := by
  unfold cont_sup
  classical
  exact Finset.subset_union_left

theorem cont_sup_right {Ω : Type} {S : Set Ω} (T₁ T₂ : cont_J S) : T₂.1 ⊆ (cont_sup T₁ T₂).1 := by
  unfold cont_sup
  classical
  exact Finset.subset_union_right

def cont_bot {Ω : Type} (S : Set Ω) : cont_J S := ⟨∅, by simp⟩

/-- Two families are identified when they agree on all large enough finite subsets. -/
def cont_con (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω) :
    RingCon (∀ T : cont_J S, cont_K L p S T) where
  r w w' := ∃ T₀ : cont_J S, ∀ T : cont_J S, T₀.1 ⊆ T.1 → w T = w' T
  iseqv := by
    refine ⟨fun w => ⟨cont_bot S, fun _ _ => rfl⟩, ?_, ?_⟩
    · rintro w w' ⟨T₀, h⟩
      exact ⟨T₀, fun T hT => (h T hT).symm⟩
    · rintro w w' w'' ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
      exact ⟨cont_sup T₁ T₂, fun T hT =>
        (h₁ T ((cont_sup_left T₁ T₂).trans hT)).trans (h₂ T ((cont_sup_right T₁ T₂).trans hT))⟩
  mul' := by
    rintro w x y z ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
    refine ⟨cont_sup T₁ T₂, fun T hT => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, h₁ T ((cont_sup_left T₁ T₂).trans hT),
      h₂ T ((cont_sup_right T₁ T₂).trans hT)]
  add' := by
    rintro w x y z ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
    refine ⟨cont_sup T₁ T₂, fun T hT => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, h₁ T ((cont_sup_left T₁ T₂).trans hT),
      h₂ T ((cont_sup_right T₁ T₂).trans hT)]

theorem cont_mk_eq {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {p : ℕ} {S : Set Ω}
    {w w' : ∀ T : cont_J S, cont_K L p S T} :
    RingCon.mk' (cont_con L p S) w = RingCon.mk' (cont_con L p S) w' ↔
      ∃ T₀ : cont_J S, ∀ T : cont_J S, T₀.1 ⊆ T.1 → w T = w' T :=
  RingCon.eq _

/-- A nonzero element of an intermediate field, as a unit of it. -/
def cont_unit {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {F : IntermediateField L Ω}
    (x : Ω) (hx : x ≠ 0) (h : x ∈ F) : (↥F)ˣ :=
  Units.mk0 ⟨x, h⟩ (fun h0 => hx (congrArg Subtype.val h0))

theorem cont_unit_ne {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {F : IntermediateField L Ω}
    (a : (↥F)ˣ) : ((a : ↥F) : Ω) ≠ 0 := by
  intro h
  exact a.ne_zero (Subtype.ext h)

/-- The family attached to a unit of `adjoin L S`: its class over each `adjoin L T` containing it. -/
noncomputable def cont_fam (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ)
    (S : Set Ω) (a : (↥(IntermediateField.adjoin L S))ˣ) : ∀ T : cont_J S, cont_K L p S T :=
  fun T =>
    haveI := Classical.propDecidable (((a : ↥(IntermediateField.adjoin L S)) : Ω) ∈
        IntermediateField.adjoin L (T.1 : Set Ω))
    if h : ((a : ↥(IntermediateField.adjoin L S)) : Ω) ∈
        IntermediateField.adjoin L (T.1 : Set Ω) then
      of p (cont_unit _ (cont_unit_ne a) h)
    else 0

theorem cont_fam_eq {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) {S : Set Ω}
    (a : (↥(IntermediateField.adjoin L S))ˣ) (T : cont_J S) (x : Ω) (hx : x ≠ 0)
    (hxa : ((a : ↥(IntermediateField.adjoin L S)) : Ω) = x)
    (h : x ∈ IntermediateField.adjoin L (T.1 : Set Ω)) :
    cont_fam L p S a T = of p (cont_unit x hx h) := by
  subst hxa
  classical
  simp only [cont_fam, dif_pos h]

theorem cont_exists_T {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {S : Set Ω}
    (a : ↥(IntermediateField.adjoin L S)) :
    ∃ T₀ : cont_J S, ∀ T : cont_J S, T₀.1 ⊆ T.1 →
      (a : Ω) ∈ IntermediateField.adjoin L (T.1 : Set Ω) := by
  obtain ⟨T, hTS, hT⟩ := IntermediateField.exists_finset_of_mem_adjoin a.2
  exact ⟨⟨T, hTS⟩, fun T' hT' =>
    IntermediateField.adjoin.mono L _ _ (Finset.coe_subset.2 hT') hT⟩

/-- The additive map from the units of `adjoin L S` to the reduced product. -/
noncomputable def cont_phi (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ)
    (S : Set Ω) : Additive (↥(IntermediateField.adjoin L S))ˣ →+ (cont_con L p S).Quotient where
  toFun a := RingCon.mk' (cont_con L p S) (cont_fam L p S a.toMul)
  map_zero' := by
    rw [← map_zero (RingCon.mk' (cont_con L p S))]
    refine cont_mk_eq.2 ⟨cont_bot S, fun T _ => ?_⟩
    rw [cont_fam_eq p _ T 1 one_ne_zero rfl (one_mem _), Pi.zero_apply]
    have h1 : cont_unit (1 : Ω) one_ne_zero
        (one_mem (IntermediateField.adjoin L (T.1 : Set Ω))) = 1 := Units.ext rfl
    rw [h1, of_one]
  map_add' a b := by
    rw [← map_add (RingCon.mk' (cont_con L p S))]
    obtain ⟨Ta, hTa⟩ := cont_exists_T (a.toMul : ↥(IntermediateField.adjoin L S))
    obtain ⟨Tb, hTb⟩ := cont_exists_T (b.toMul : ↥(IntermediateField.adjoin L S))
    refine cont_mk_eq.2 ⟨cont_sup Ta Tb, fun T hT => ?_⟩
    have ha := hTa T ((cont_sup_left Ta Tb).trans hT)
    have hb := hTb T ((cont_sup_right Ta Tb).trans hT)
    rw [Pi.add_apply, cont_fam_eq p _ T _ (cont_unit_ne a.toMul) rfl ha,
      cont_fam_eq p _ T _ (cont_unit_ne b.toMul) rfl hb,
      cont_fam_eq p _ T _ (mul_ne_zero (cont_unit_ne a.toMul) (cont_unit_ne b.toMul)) rfl
        (mul_mem ha hb), ← of_mul]
    exact congrArg (of p) (Units.ext (Subtype.ext rfl))

theorem cont_phi_steinberg {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω)
    (a b : (↥(IntermediateField.adjoin L S))ˣ)
    (hab : (a : ↥(IntermediateField.adjoin L S)) + (b : ↥(IntermediateField.adjoin L S)) = 1) :
    cont_phi L p S (Additive.ofMul a) * cont_phi L p S (Additive.ofMul b) = 0 := by
  have hab' : ((a : ↥(IntermediateField.adjoin L S)) : Ω) +
      ((b : ↥(IntermediateField.adjoin L S)) : Ω) = 1 := by
    rw [← IntermediateField.coe_add, hab, IntermediateField.coe_one]
  change RingCon.mk' (cont_con L p S) (cont_fam L p S a) *
    RingCon.mk' (cont_con L p S) (cont_fam L p S b) = 0
  rw [← map_mul, ← map_zero (RingCon.mk' (cont_con L p S))]
  obtain ⟨Ta, hTa⟩ := cont_exists_T (a : ↥(IntermediateField.adjoin L S))
  obtain ⟨Tb, hTb⟩ := cont_exists_T (b : ↥(IntermediateField.adjoin L S))
  refine cont_mk_eq.2 ⟨cont_sup Ta Tb, fun T hT => ?_⟩
  have ha := hTa T ((cont_sup_left Ta Tb).trans hT)
  have hb := hTb T ((cont_sup_right Ta Tb).trans hT)
  rw [Pi.mul_apply, cont_fam_eq p _ T _ (cont_unit_ne a) rfl ha,
    cont_fam_eq p _ T _ (cont_unit_ne b) rfl hb, Pi.zero_apply]
  apply of_mul_of_eq_zero
  apply Subtype.ext
  rw [IntermediateField.coe_add, IntermediateField.coe_one]
  exact hab'


theorem cont_natCast {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω) :
    ((p : ℕ) : (cont_con L p S).Quotient) = 0 := by
  rw [← map_natCast (RingCon.mk' (cont_con L p S)), ← map_zero (RingCon.mk' (cont_con L p S))]
  refine cont_mk_eq.2 ⟨cont_bot S, fun T _ => ?_⟩
  rw [Pi.natCast_apply, Pi.zero_apply, natCast_eq_zero]

theorem milnor_continuity {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (p : ℕ) (S : Set Ω)
    (y : MilnorK L p)
    (hy : mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L S)) y = 0) :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ S ∧
      mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L (T : Set Ω))) y = 0 := by
  have hcomp : (liftHom (R := (cont_con L p S).Quotient) p (cont_phi L p S) (cont_phi_steinberg p S)
      (cont_natCast (L := L) p S)).comp
      (mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L S))) =
      (RingCon.mk' (cont_con L p S)).comp (RingHom.pi fun T : cont_J S =>
        mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L (T.1 : Set Ω)))) := by
    apply milnor_hom_ext
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, mapRingHom_of, liftHom_of]
    refine cont_mk_eq.2 ⟨cont_bot S, fun T _ => ?_⟩
    have hne : algebraMap L Ω (a : L) ≠ 0 := (map_ne_zero _).2 a.ne_zero
    change cont_fam L p S
        (Units.map (algebraMap L ↥(IntermediateField.adjoin L S)).toMonoidHom a) T =
      mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L (T.1 : Set Ω))) (of p a)
    rw [mapRingHom_of,
      cont_fam_eq p _ T (algebraMap L Ω (a : L)) hne rfl (IntermediateField.algebraMap_mem _ _)]
    exact congrArg (of p) (Units.ext (Subtype.ext rfl))
  have h0 := congrArg (fun f => f y) hcomp
  simp only [RingHom.comp_apply, hy, map_zero] at h0
  obtain ⟨T₀, hT₀⟩ := cont_mk_eq.1 (h0.symm.trans (map_zero (RingCon.mk' (cont_con L p S))).symm)
  exact ⟨T₀.1, T₀.2, hT₀ T₀ subset_rfl⟩

end ZMLCont

section ZMLNormKills

open MilnorK

/-- Vanishing after base change is transported along an algebra isomorphism. -/
theorem nk_transport {p : ℕ} {M A B : Type} [Field M] [Field A] [Field B] [Algebra M A]
    [Algebra M B] (e : A ≃ₐ[M] B) (y : MilnorK M p)
    (h : mapRingHom p (algebraMap M B) y = 0) : mapRingHom p (algebraMap M A) y = 0 := by
  have h2 : (e.symm : B →+* A).comp (algebraMap M B) = algebraMap M A := by
    ext x
    simp
  rw [← h2, ← mapRingHom_comp_apply, h, map_zero]

theorem nk_of_neg_one_pow_mul {F : Type} [Field F] {p : ℕ} (h1 : of p (-1 : Fˣ) = 0)
    (d : ℕ) (u : Fˣ) : of p ((-1 : Fˣ) ^ d * u) = of p u := by
  rw [of_mul, of_pow, h1, smul_zero, zero_add]

/-- **Norm principle.** A class of `K(L)` that dies in a finite extension `E` of `L` is killed by
the norm of every element of `E`. -/
theorem norm_kills {p : ℕ} (hp : p.Prime)
    {L E : Type} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E] [CharZero L]
    (h1 : of p (-1 : Lˣ) = 0) (y : MilnorK L p) (hy : mapRingHom p (algebraMap L E) y = 0)
    (z : E) (hz : Algebra.norm L z ≠ 0) : y * of p (Units.mk0 _ hz) = 0 := by
  have hzint : IsIntegral L z := IsIntegral.of_finite L z
  have hnorm : Algebra.norm L z =
      Algebra.norm L (IntermediateField.AdjoinSimple.gen L z) ^ Module.finrank ↥(IntermediateField.adjoin L {z}) E :=
    Algebra.norm_eq_norm_adjoin L z
  have hw : Algebra.norm L (IntermediateField.AdjoinSimple.gen L z) ≠ 0 := by
    intro h
    apply hz
    rw [hnorm, h, zero_pow]
    exact (Module.finrank_pos).ne'
  have hunit : Units.mk0 _ hz = (Units.mk0 _ hw) ^ Module.finrank ↥(IntermediateField.adjoin L {z}) E := by
    ext
    simp [hnorm]
  rw [hunit, of_pow]
  by_cases hps : p ∣ Module.finrank ↥(IntermediateField.adjoin L {z}) E
  · obtain ⟨k, hk⟩ := hps
    rw [hk, mul_nsmul, p_nsmul_eq_zero, smul_zero, mul_zero]
  · suffices hsuff : y * of p (Units.mk0 _ hw) = 0 by
      rw [mul_smul_comm, hsuff, smul_zero]
    have : CharZero ↥(IntermediateField.adjoin L {z}) := charZero_of_injective_algebraMap (algebraMap L ↥(IntermediateField.adjoin L {z})).injective
    obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ↥(IntermediateField.adjoin L {z}) E
    have hθint : IsIntegral ↥(IntermediateField.adjoin L {z}) θ := IsIntegral.of_finite _ θ
    have : Fact (Irreducible (minpoly ↥(IntermediateField.adjoin L {z}) θ)) := ⟨minpoly.irreducible hθint⟩
    have hyE : mapRingHom p (algebraMap ↥(IntermediateField.adjoin L {z}) E) (mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L {z})) y) = 0 := by
      rw [mapRingHom_comp_apply, ← IsScalarTower.algebraMap_eq, hy]
    have hE1 := nk_transport ((IntermediateField.adjoinRootEquivAdjoin ↥(IntermediateField.adjoin L {z}) hθint).trans
      ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)) _ hyE
    have hdeg : (minpoly ↥(IntermediateField.adjoin L {z}) θ).natDegree = Module.finrank ↥(IntermediateField.adjoin L {z}) E := by
      rw [← IntermediateField.adjoin.finrank hθint, hθ, IntermediateField.finrank_top']
    have hyM : mapRingHom p (algebraMap L ↥(IntermediateField.adjoin L {z})) y = 0 :=
      inj_of_not_dvd hp ↥(IntermediateField.adjoin L {z}) (minpoly ↥(IntermediateField.adjoin L {z}) θ) (minpoly.monic hθint)
        (of_neg_one_map (algebraMap L ↥(IntermediateField.adjoin L {z})) h1) _ hE1 (by rw [hdeg]; exact hps)
    have : Fact (Irreducible (minpoly L z)) := ⟨minpoly.irreducible hzint⟩
    have h2 := nk_transport (IntermediateField.adjoinRootEquivAdjoin L hzint) y hyM
    have hwc : Algebra.norm L (IntermediateField.AdjoinSimple.gen L z) =
        (-1) ^ (IntermediateField.adjoin.powerBasis hzint).dim * (minpoly L z).coeff 0 := by
      have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
        (IntermediateField.adjoin.powerBasis hzint)
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen] at h
      exact h
    have hc0 : (minpoly L z).coeff 0 ≠ 0 := by
      intro h
      apply hw
      rw [hwc, h, mul_zero]
    have h3 := pf_zero L (minpoly L z) (minpoly.monic hzint) h1 y h2 hc0
    have hu : Units.mk0 _ hw =
        (-1 : Lˣ) ^ (IntermediateField.adjoin.powerBasis hzint).dim * Units.mk0 _ hc0 := by
      ext
      simp [hwc]
    rw [hu, nk_of_neg_one_pow_mul h1, h3]

end ZMLNormKills

section ZMLCommonZero

section CommonZero

open MvPolynomial

/-- Over an algebraically closed field, fewer polynomials without constant term than variables
have a common zero other than the origin. -/
theorem common_zero {k σ : Type*} [Field k] [IsAlgClosed k] [Fintype σ]
    (s : Finset (MvPolynomial σ k)) (hs : s.card < Fintype.card σ)
    (h0 : ∀ f ∈ s, MvPolynomial.constantCoeff f = 0) :
    ∃ v : σ → k, v ≠ 0 ∧ ∀ f ∈ s, MvPolynomial.eval v f = 0 := by
  classical
  by_contra hne
  push Not at hne
  -- Every maximal ideal has height at most `s.card`, so the dimension is at most `s.card`.
  have hdim : ringKrullDim (MvPolynomial σ k) ≤ (s.card : ℕ∞) := by
    rw [ringKrullDim_le_iff_isMaximal_height_le]
    intro P hP
    -- `P` is the ideal of a point `x`. Translate `s` to `x`: as `x` is the only common zero
    -- of the translates, `P` is a minimal prime over them, and Krull's height theorem applies.
    obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hP
    have hrad : vanishingIdeal k {x} = (Ideal.span
        (s.image (bind₁ fun i => X i - C (x i)) : Set (MvPolynomial σ k))).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), zeroLocus_span]
      congr 1
      ext v
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.coe_image, Set.forall_mem_image,
        Finset.mem_coe, aeval_bind₁]
      constructor
      · rintro rfl f hf
        simp [h0 f hf]
      · intro h
        by_contra hv
        obtain ⟨f, hf, hfv⟩ := hne (v - x) (sub_ne_zero.2 hv)
        exact hfv (by simpa [Pi.sub_def] using h hf)
    have hle := Ideal.height_le_card_of_mem_minimalPrimes_span_finset
      ⟨⟨hP.isPrime, hrad ▸ Ideal.le_radical⟩, fun q hq _ => hrad ▸ hq.1.radical_le_iff.2 hq.2⟩
    exact WithBot.coe_le_coe.2 (hle.trans (Nat.cast_le.2 Finset.card_image_le))
  rw [ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at hdim
  exact absurd (by exact_mod_cast hdim) hs.not_ge

end CommonZero

end ZMLCommonZero

section ZMLTsenPart

/-!
Tsen's theorem in the form needed for the Milnor K-theory vanishing: if `k` is algebraically
closed of characteristic zero, `a₀ ∈ L` is transcendental over `k` and `T` is a finite set of
elements algebraic over `k(a₀)`, then `a₀` is a norm from `L(T)`.
-/


namespace Tsen

open MvPolynomial

/-- A field is `C_1`: every form of degree `d ≥ 1` in more than `d` variables has a nontrivial
zero. -/
def IsC1 (F : Type*) [Field F] : Prop :=
  ∀ (σ : Type) [Fintype σ] (d : ℕ) (Φ : MvPolynomial σ F), 0 < d → Φ.IsHomogeneous d →
    d < Fintype.card σ → ∃ v : σ → F, v ≠ 0 ∧ eval v Φ = 0

/-- For a form `Φ` over an `F`-algebra `A`, a finite family `b` in `A` and a linear functional
`ℓ`, the map `x ↦ ℓ (Φ (∑ i, x (i, ·) • b i))` is a form of the same degree over `F`. -/
theorem exists_form {F A ι τ : Type*} [Field F] [CommRing A] [Algebra F A] [Fintype ι]
    (b : ι → A) {d : ℕ} {Φ : MvPolynomial τ A} (hΦ : Φ.IsHomogeneous d) (ℓ : A →ₗ[F] F) :
    ∃ G : MvPolynomial (ι × τ) F, G.IsHomogeneous d ∧
      ∀ x, eval x G = ℓ (eval (fun j ↦ ∑ i, x (i, j) • b i) Φ) := by
  classical
  let V : τ → MvPolynomial (ι × τ) A := fun j ↦ ∑ i, C (b i) * X (i, j)
  have hΨ : (bind₁ V Φ).IsHomogeneous d := by
    have h := hΦ.aeval V fun j ↦ IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa using (isHomogeneous_C _ (b i)).mul (isHomogeneous_X A (i, j))
    rwa [one_mul] at h
  refine ⟨∑ m ∈ (bind₁ V Φ).support, monomial m (ℓ (coeff m (bind₁ V Φ))),
    IsHomogeneous.sum _ _ _ fun m hm ↦ isHomogeneous_monomial _
      (Finsupp.degree_eq_weight_one (R := ℕ) ▸ hΨ (mem_support_iff.mp hm)), fun x ↦ ?_⟩
  have hw : eval (fun u ↦ algebraMap F A (x u)) (bind₁ V Φ) =
      eval (fun j ↦ eval (fun u ↦ algebraMap F A (x u)) (V j)) Φ :=
    eval₂Hom_bind₁ (RingHom.id A) _ V Φ
  have hV : (fun j ↦ eval (fun u ↦ algebraMap F A (x u)) (V j)) = fun j ↦ ∑ i, x (i, j) • b i :=
    funext fun j ↦ by
      simp only [V, map_sum, map_mul, eval_C, eval_X, Algebra.smul_def, mul_comm]
  rw [← hV, ← hw]
  conv_rhs => rw [(bind₁ V Φ).as_sum]
  simp only [map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h : (m.prod fun n e ↦ (algebraMap F A (x n)) ^ e) =
      algebraMap F A (m.prod fun n e ↦ x n ^ e) := by
    rw [map_finsuppProd]
    simp only [map_pow]
  rw [h, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Linear combinations of a linearly independent family with a nonzero coefficient vector. -/
theorem comb_ne {F A ι τ : Type*} [Field F] [CommRing A] [Algebra F A] [Fintype ι] {b : ι → A}
    (hb : LinearIndependent F b) {x : ι × τ → F} (hx : x ≠ 0) :
    (fun j ↦ ∑ i, x (i, j) • b i) ≠ 0 := fun h ↦ hx (funext fun u ↦
  Fintype.linearIndependent_iff.mp hb (fun i ↦ x (i, u.2)) (congrFun h u.2) u.1)

/-- The determinant of a matrix of forms of degree `d` is a form of degree `n * d`. -/
theorem det_isHomogeneous {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {d : ℕ}
    {M : Matrix ι ι (MvPolynomial σ R)} (hM : ∀ i j, (M i j).IsHomogeneous d) :
    M.det.IsHomogeneous (Fintype.card ι * d) := by
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  have h0 : IsHomogeneous ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial σ R)) 0 := by
    rw [← map_intCast (C : R →+* MvPolynomial σ R)]
    exact isHomogeneous_C _ _
  simpa using h0.mul (IsHomogeneous.prod Finset.univ (fun i ↦ M (τ i) i) (fun _ ↦ d)
    fun i _ ↦ hM _ _)

/-- Lang: a finite extension (with a basis) of a `C_1` field is `C_1`. Applied to the norm of
`Φ (∑ i, x (i, ·) • b i)`, which is a form of degree `n * d` in the coordinates `x`. -/
theorem lang_step {F E : Type*} [Field F] [Field E] [Algebra F E] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι F E) (hF : IsC1 F) : IsC1 E := by
  intro σ _ d Φ hd hΦ hσ
  have := Module.Finite.of_basis b
  have : Nonempty ι := b.index_nonempty
  choose G hG hGe using fun i k ↦ exists_form b hΦ (b.coord i ∘ₗ LinearMap.mulRight F (b k))
  obtain ⟨x, hx0, hx⟩ := hF (ι × σ) (Fintype.card ι * d) (Matrix.of G).det
    (Nat.mul_pos Fintype.card_pos hd) (det_isHomogeneous hG) (by
      rw [Fintype.card_prod]
      exact Nat.mul_lt_mul_of_pos_left hσ Fintype.card_pos)
  refine ⟨_, comb_ne b.linearIndependent hx0, (Algebra.norm_eq_zero_iff (R := F)).mp ?_⟩
  rw [← hx, RingHom.map_det, Algebra.norm_eq_matrix_det b]
  congr 1
  ext i k
  simp [hGe, Algebra.leftMulMatrix_eq_repr_mul]

/-- Tsen's count: over `k[x]`, `k` algebraically closed, a form of degree `d ≥ 1` in more than
`d` variables has a nontrivial zero. If the coefficients have degree at most `r`, look for a
zero among the polynomials of degree at most `r`: its `(r + 1) * n` coefficients have to
satisfy `r + d * r + 1` equations without constant term. -/
theorem lang_poly {k σ : Type*} [Field k] [IsAlgClosed k] [Fintype σ] {d : ℕ} (hd : 0 < d)
    (hσ : d < Fintype.card σ) {Φ : MvPolynomial σ (Polynomial k)} (hΦ : Φ.IsHomogeneous d) :
    ∃ W : σ → Polynomial k, W ≠ 0 ∧ eval W Φ = 0 := by
  classical
  set r := Φ.support.sup fun s ↦ (coeff s Φ).natDegree
  let b : Fin (r + 1) → Polynomial k := fun i ↦ Polynomial.monomial i 1
  have hb : LinearIndependent k b := by
    have h := (Polynomial.basisMonomials k).linearIndependent.comp (Fin.val : Fin (r + 1) → ℕ)
      Fin.val_injective
    rwa [Polynomial.coe_basisMonomials] at h
  choose G hG hGe using fun e : ℕ ↦ exists_form b hΦ (Polynomial.lcoeff k e)
  obtain ⟨t, ht0, ht⟩ := common_zero
    ((Finset.range (r + d * r + 1)).image G) (Finset.card_image_le.trans_lt (by
      rw [Finset.card_range, Fintype.card_prod, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul_left (r + 1) hσ])) (fun f hf ↦ by
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hf
      exact (hG e).coeff_eq_zero (by simpa using hd.ne))
  refine ⟨_, comb_ne hb ht0, Polynomial.ext fun e ↦ ?_⟩
  rw [Polynomial.coeff_zero]
  by_cases he : e < r + d * r + 1
  · exact (hGe e t).symm.trans (ht _ (Finset.mem_image_of_mem G (Finset.mem_range.mpr he)))
  · refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (not_lt.mp he))
    rw [eval_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
      Polynomial.natDegree_mul_le_of_le (Finset.le_sup (f := fun s ↦ (coeff s Φ).natDegree) hs)
        ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [hΦ.degree_eq_sum_deg_support hs, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ Polynomial.natDegree_pow_le_of_le _
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_smul_le _ _).trans
          ((Polynomial.natDegree_monomial_le 1).trans i.is_le))

/-- Tsen: `k(a₀)` is `C_1` when `k` is algebraically closed and `a₀` is transcendental over
`k`. The coefficients of a form are brought to a common denominator and `lang_poly` applies. -/
theorem isC1_adjoin {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {a₀ : L}
    (ha : Transcendental k a₀) : IsC1 ↥(IntermediateField.adjoin k {a₀}) := by
  classical
  intro σ _ d Φ hd hΦ hσ
  let e := RatFunc.algEquivOfTranscendental a₀ ha
  let φ : Polynomial k →+* ↥(IntermediateField.adjoin k {a₀}) :=
    (e : RatFunc k →+* ↥(IntermediateField.adjoin k {a₀})).comp (algebraMap _ _)
  have hφ : Function.Injective φ := e.injective.comp (RatFunc.algebraMap_injective k)
  have hfrac : ∀ x, x * φ (e.symm x).denom = φ (e.symm x).num := fun x ↦
    e.symm.injective (by
      simpa [φ] using ((div_eq_iff ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr
        (RatFunc.denom_ne_zero _))).mp (RatFunc.num_div_denom (e.symm x))).symm)
  obtain ⟨W, hW0, hW⟩ := lang_poly hd hσ (Φ := ∑ s ∈ Φ.support, monomial s
      ((e.symm (coeff s Φ)).num * ∏ t ∈ Φ.support.erase s, (e.symm (coeff t Φ)).denom))
    (IsHomogeneous.sum _ _ _ fun s hs ↦ isHomogeneous_monomial _
      (Finsupp.degree_eq_weight_one (R := ℕ) ▸ hΦ (mem_support_iff.mp hs)))
  refine ⟨fun j ↦ φ (W j), fun h ↦ hW0 (funext fun j ↦ hφ ?_), ?_⟩
  · simpa using congrFun h j
  have hb : φ (∏ s ∈ Φ.support, (e.symm (coeff s Φ)).denom) ≠ 0 :=
    (map_ne_zero_iff φ hφ).mpr (Finset.prod_ne_zero_iff.mpr fun s _ ↦ RatFunc.denom_ne_zero _)
  refine (mul_eq_zero.mp ?_).resolve_left hb
  rw [← map_zero φ, ← hW, eval_eq, Finset.mul_sum]
  simp only [map_sum, eval_monomial, map_mul, map_prod, Finsupp.prod, map_pow]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [← Finset.mul_prod_erase _ _ hs, ← hfrac]
  ring

/-- Adjoining to `L` a set, or the field that this set generates over a subfield `E` of `L`,
gives the same field. -/
theorem adjoin_adjoin (E : Type*) {L Ω : Type*} [Field E] [Field L] [Field Ω] [Algebra E L]
    [Algebra L Ω] [Algebra E Ω] [IsScalarTower E L Ω] (S : Set Ω) :
    IntermediateField.adjoin L (IntermediateField.adjoin E S : Set Ω) =
      IntermediateField.adjoin L S :=
  le_antisymm (IntermediateField.adjoin_le_iff.mpr (IntermediateField.adjoin_le_iff
      (T := (IntermediateField.adjoin L S).restrictScalars E).mpr
      (IntermediateField.subset_adjoin L S)))
    (IntermediateField.adjoin.mono L _ _ (IntermediateField.subset_adjoin E S))

/-- Over a `C_1` field `E`, every element of `E` is a norm from `L(θ)` over `L`, for any field
`L` containing `E` and any `θ` algebraic over `E`. The matrix of multiplication by `θ` in the
power basis has its entries in a finite extension `E₁` of `E` inside `L`, so the norm of
`∑ l, c l * θ ^ l` is a form of degree `[L(θ) : L]` over `E₁` in the `c l`. -/
theorem norm_simple {E L Ω : Type*} [Field E] [Field L] [Algebra E L] [Field Ω] [Algebra L Ω]
    [Algebra E Ω] [IsScalarTower E L Ω] (hE : IsC1 E) {θ : Ω} (hθ : IsIntegral E θ) (a : E) :
    ∃ z : ↥(IntermediateField.adjoin L {θ}), Algebra.norm L z = algebraMap E L a := by
  classical
  have hθL : IsIntegral L θ := hθ.tower_top
  let B := IntermediateField.adjoin.powerBasis hθL
  have := B.finite
  have hdvd := minpoly.dvd_map_of_isScalarTower E L θ
  rw [← IntermediateField.minpoly_gen L θ] at hdvd
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map L (minpoly.monic hθ)
    (minpoly.monic B.isIntegral_gen) hdvd
  have hA : ∀ i j, IsIntegral E (Algebra.leftMulMatrix B.basis B.gen i j) := fun i j ↦ by
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hlift i
    rw [B.leftMulMatrix, Matrix.of_apply, B.minpolyGen_eq, ← hy]
    split_ifs
    · exact y.2.neg
    · exact isIntegral_one
    · exact isIntegral_zero
  let E₁ : IntermediateField E L := IntermediateField.adjoin E
    (Set.range fun u : Fin B.dim × Fin B.dim ↦ Algebra.leftMulMatrix B.basis B.gen u.1 u.2)
  have : FiniteDimensional E E₁ := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨u, rfl⟩
    exact hA u.1 u.2)
  let A₁ : Matrix (Fin B.dim) (Fin B.dim) E₁ := fun i j ↦
    ⟨_, IntermediateField.subset_adjoin E _ ⟨(i, j), rfl⟩⟩
  have hpow : ∀ l : ℕ, Algebra.leftMulMatrix B.basis B.gen ^ l =
      (A₁ ^ l).map (algebraMap E₁ L) := fun l ↦ (map_pow (algebraMap E₁ L).mapMatrix A₁ l).symm
  let M : Matrix (Fin B.dim) (Fin B.dim) (MvPolynomial (Option (Fin B.dim)) E₁) :=
    Matrix.of fun i j ↦ ∑ l : Fin B.dim, X (some l) * C ((A₁ ^ (l : ℕ)) i j)
  have hM : M.det.IsHomogeneous B.dim := by
    simpa using det_isHomogeneous (M := M) (d := 1) fun i j ↦ by
      simp only [M, Matrix.of_apply]
      exact IsHomogeneous.sum _ _ _ fun l _ ↦ by
        simpa using (isHomogeneous_X E₁ (some l)).mul (isHomogeneous_C _ ((A₁ ^ (l : ℕ)) i j))
  obtain ⟨v, hv0, hv⟩ := lang_step (Module.finBasis E E₁) hE (Option (Fin B.dim)) B.dim
    (M.det - C (algebraMap E E₁ a) * X none ^ B.dim) B.dim_pos
    (hM.sub (isHomogeneous_C_mul_X_pow _ _ _)) (by simp)
  set z := ∑ l, algebraMap E₁ L (v (some l)) • B.basis l
  have key : Algebra.norm L z = algebraMap E L a * algebraMap E₁ L (v none) ^ B.dim := by
    rw [map_sub, sub_eq_zero] at hv
    have h : algebraMap E₁ L (eval v M.det) = Algebra.norm L z := by
      rw [Algebra.norm_eq_matrix_det B.basis, RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      simp [z, M, B.basis_eq_pow, hpow, Matrix.sum_apply]
    rw [← h, hv]
    simp
  have hw : algebraMap E₁ L (v none) ≠ 0 := fun hw ↦ hv0 (by
    rw [hw, zero_pow B.dim_pos.ne', mul_zero, Algebra.norm_eq_zero_iff] at key
    have hli := Fintype.linearIndependent_iff.mp B.basis.linearIndependent _ key
    funext o
    cases o with
    | none => exact (map_eq_zero _).mp hw
    | some l => exact (map_eq_zero _).mp (hli l))
  have hn := Algebra.norm_algebraMap_of_basis B.basis (algebraMap E₁ L (v none))
  rw [Fintype.card_fin] at hn
  refine ⟨z * (algebraMap L _ (algebraMap E₁ L (v none)))⁻¹,
    mul_right_cancel₀ (pow_ne_zero B.dim hw) ?_⟩
  rw [← key, ← hn, ← map_mul, inv_mul_cancel_right₀ ((map_ne_zero _).mpr hw)]

end Tsen

theorem tsen_norm {k L Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L]
    [Field Ω] [Algebra L Ω]
    (a₀ : L) (ha : Transcendental k a₀) (T : Finset Ω)
    (hT : ∀ x ∈ T, IsAlgebraic ↥(IntermediateField.adjoin k {a₀}) x) :
    ∃ z : ↥(IntermediateField.adjoin L (T : Set Ω)), Algebra.norm L z = a₀ := by
  set E₀ := IntermediateField.adjoin k {a₀}
  rw [← Tsen.adjoin_adjoin E₀]
  set M := IntermediateField.adjoin E₀ (T : Set Ω)
  have : CharZero E₀ := charZero_of_injective_algebraMap (algebraMap k E₀).injective
  have : FiniteDimensional E₀ M :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ (hT x hx).isIntegral
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E₀ M
  have h := congrArg (IntermediateField.map M.val) hα
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val] at h
  rw [← h, Tsen.adjoin_adjoin]
  exact Tsen.norm_simple (Tsen.isC1_adjoin ha) ((Algebra.IsIntegral.isIntegral α).map M.val)
    ⟨a₀, IntermediateField.mem_adjoin_simple_self k a₀⟩

end ZMLTsenPart

section ZMLMainPart

open MilnorK


section Main

/-- `(R[x₁, …, xₙ])[X] → (R[X])[x₁, …, xₙ]`. -/
noncomputable def swapHom (k : Type*) [CommRing k] (n : ℕ) :
    Polynomial (MvPolynomial (Fin n) k) →+* MvPolynomial (Fin n) (Polynomial k) :=
  Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)

noncomputable def swapInv (k : Type*) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin n) (Polynomial k) →+* Polynomial (MvPolynomial (Fin n) k) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

theorem swapInv_comp_swapHom (k : Type*) [CommRing k] (n : ℕ) :
    (swapInv k n).comp (swapHom k n) = RingHom.id _ := by
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext
    · intro r; simp [swapHom, swapInv]
    · intro i; simp [swapHom, swapInv]
  · simp [swapHom, swapInv]

theorem swapHom_injective (k : Type*) [CommRing k] (n : ℕ) :
    Function.Injective (swapHom k n) :=
  Function.LeftInverse.injective (g := swapInv k n)
    (fun x => congrArg (fun h => h x) (swapInv_comp_swapHom k n))

/-- A polynomial relation among `a₀, t₁, …, tₙ` over `k`, with `a₀` transcendental, gives a
polynomial relation among `t₁, …, tₙ` over `k(a₀)`. -/
theorem exists_relation_over_adjoin {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    (a₀ : L) (ha : Transcendental k a₀) (t : Fin n → L) (P : MvPolynomial (Fin (n + 1)) k)
    (hP : P ≠ 0) (h : P.eval₂ (algebraMap k L) (Fin.cons a₀ t) = 0) :
    ∃ P' : MvPolynomial (Fin n) ↥(IntermediateField.adjoin k {a₀}),
      P' ≠ 0 ∧ P'.eval₂ (algebraMap ↥(IntermediateField.adjoin k {a₀}) L) t = 0 := by
  let a₀' : ↥(IntermediateField.adjoin k {a₀}) := ⟨a₀, IntermediateField.mem_adjoin_simple_self k a₀⟩
  have ha' : Transcendental k a₀' := by
    intro halg
    exact ha (halg.algHom (IntermediateField.val (IntermediateField.adjoin k {a₀})))
  have hinj : Function.Injective (Polynomial.aeval (R := k) a₀') :=
    transcendental_iff_injective.mp ha'
  let G : Polynomial (MvPolynomial (Fin n) k) →+*
      MvPolynomial (Fin n) ↥(IntermediateField.adjoin k {a₀}) :=
    (MvPolynomial.map (Polynomial.aeval (R := k) a₀').toRingHom).comp (swapHom k n)
  have hG : Function.Injective G :=
    (MvPolynomial.map_injective _ hinj).comp (swapHom_injective k n)
  refine ⟨G (MvPolynomial.finSuccEquiv k n P), ?_, ?_⟩
  · intro h0
    apply hP
    have := hG (h0.trans (map_zero G).symm)
    exact (MvPolynomial.finSuccEquiv k n).injective (this.trans (map_zero _).symm)
  · have hcomp : ((MvPolynomial.eval₂Hom (algebraMap ↥(IntermediateField.adjoin k {a₀}) L) t).comp
        G).comp (MvPolynomial.finSuccEquiv k n : MvPolynomial (Fin (n + 1)) k →+* _) =
        MvPolynomial.eval₂Hom (algebraMap k L) (Fin.cons a₀ t) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [G, swapHom, a₀', MvPolynomial.finSuccEquiv_apply, ← IsScalarTower.algebraMap_apply]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [G, swapHom, a₀', MvPolynomial.finSuccEquiv_X_zero]
        · simp [G, swapHom, a₀', MvPolynomial.finSuccEquiv_X_succ]
    have := congrArg (fun f => f P) hcomp
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom] at this
    rw [h] at this
    exact this

/-- The algebraic closure of `k(a₀)` inside the algebraic closure of `L`. -/
noncomputable abbrev ktil (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (a₀ : L) :
    IntermediateField ↥(IntermediateField.adjoin k {a₀}) (AlgebraicClosure L) :=
  algebraicClosure ↥(IntermediateField.adjoin k {a₀}) (AlgebraicClosure L)

/-- The compositum of `L` and the algebraic closure of `k(a₀)`. -/
noncomputable abbrev Mfld (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (a₀ : L) :
    IntermediateField L (AlgebraicClosure L) :=
  IntermediateField.adjoin L (ktil k a₀ : Set (AlgebraicClosure L))

/-- The inclusion of the algebraic closure of `k(a₀)` into the compositum. -/
noncomputable def ktilToM (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (a₀ : L) :
    ↥(ktil k a₀) →+* ↥(Mfld k a₀) where
  toFun x := ⟨(x : AlgebraicClosure L), IntermediateField.subset_adjoin L _ x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem main_step {p : ℕ} (hp : p.Prime) (n : ℕ)
    (ih : ∀ (k L : Type) [Field k] [Field L] [IsAlgClosed k] [CharZero k] (φ : k →+* L)
      (a : Fin n → Lˣ),
      (∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ P.eval₂ φ (fun i => (a i : L)) = 0) →
      symbol p a = 0)
    (k L : Type) [Field k] [Field L] [IsAlgClosed k] [CharZero k] [Algebra k L]
    (a : Fin (n + 1) → Lˣ)
    (h : ∃ P : MvPolynomial (Fin (n + 1)) k, P ≠ 0 ∧
      P.eval₂ (algebraMap k L) (fun i => (a i : L)) = 0) :
    symbol p a = 0 := by
  obtain ⟨P, hP, h⟩ := h
  rw [symbol_succ]
  by_cases halg : IsAlgebraic k (a 0 : L)
  · -- `a 0` is algebraic over `k`, hence a `p`-th power
    have hdeg : (minpoly k (a 0 : L)).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible halg.isIntegral)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k (a 0 : L) hdeg
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    have hb0 : algebraMap k L b ≠ 0 := by
      intro h0
      apply (a 0).ne_zero
      rw [← hc, ← hb, map_pow, h0, zero_pow hp.pos.ne']
    have hpow : a 0 = (Units.mk0 (algebraMap k L b) hb0) ^ p :=
      Units.ext (by simp [← hc, ← hb])
    rw [hpow, of_pow, p_nsmul_eq_zero, zero_mul]
  · have ha : Transcendental k (a 0 : L) := halg
    have hcons : (fun i => (a i : L)) = Fin.cons (a 0 : L) (fun i => (a i.succ : L)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hcons] at h
    obtain ⟨P', hP', h'⟩ := exists_relation_over_adjoin (a 0 : L) ha _ P hP h
    have : IsAlgClosed ↥(ktil k (a 0 : L)) :=
      IsAlgClosure.isAlgClosed ↥(IntermediateField.adjoin k {(a 0 : L)})
    have : CharZero ↥(ktil k (a 0 : L)) :=
      charZero_of_injective_ringHom
        ((algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) ↥(ktil k (a 0 : L))).comp
          (algebraMap k ↥(IntermediateField.adjoin k {(a 0 : L)}))).injective
    have hrel : ∃ P'' : MvPolynomial (Fin n) ↥(ktil k (a 0 : L)), P'' ≠ 0 ∧
        P''.eval₂ (ktilToM k (a 0 : L)) (fun i =>
          ((Units.map (algebraMap L ↥(Mfld k (a 0 : L))).toMonoidHom (a i.succ) :
            (↥(Mfld k (a 0 : L)))ˣ) : ↥(Mfld k (a 0 : L)))) = 0 := by
      refine ⟨MvPolynomial.map
        (algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) ↥(ktil k (a 0 : L))) P', ?_, ?_⟩
      · intro h0
        apply hP'
        exact MvPolynomial.map_injective _ (RingHom.injective _) (h0.trans (map_zero _).symm)
      · rw [MvPolynomial.eval₂_map]
        have hcomp : (ktilToM k (a 0 : L)).comp
            (algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) ↥(ktil k (a 0 : L))) =
            (algebraMap L ↥(Mfld k (a 0 : L))).comp
              (algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) L) := by
          ext e
          rfl
        rw [hcomp]
        have := MvPolynomial.eval₂_comp_left (algebraMap L ↥(Mfld k (a 0 : L)))
          (algebraMap ↥(IntermediateField.adjoin k {(a 0 : L)}) L) (fun i => (a i.succ : L)) P'
        rw [h', map_zero] at this
        exact this.symm
    have hM := ih ↥(ktil k (a 0 : L)) ↥(Mfld k (a 0 : L)) (ktilToM k (a 0 : L)) _ hrel
    have hyM : mapRingHom p (algebraMap L ↥(Mfld k (a 0 : L)))
        (symbol p (fun i => a i.succ)) = 0 := by
      rw [mapRingHom_symbol]; exact hM
    obtain ⟨T, hTS, hyT⟩ := milnor_continuity p _ _ hyM
    have hTalg : ∀ x ∈ T, IsAlgebraic ↥(IntermediateField.adjoin k {(a 0 : L)}) x :=
      fun x hx => mem_algebraicClosure_iff.mp (hTS (Finset.mem_coe.mpr hx))
    obtain ⟨z, hz⟩ := tsen_norm (a 0 : L) ha T hTalg
    have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
    have : FiniteDimensional L ↥(IntermediateField.adjoin L (T : Set (AlgebraicClosure L))) :=
      IntermediateField.finiteDimensional_adjoin
        (fun x hx => ((hTalg x (Finset.mem_coe.mp hx)).tower_top L).isIntegral)
    have hnz : Algebra.norm L z ≠ 0 := by rw [hz]; exact (a 0).ne_zero
    have h1 : of p (-1 : Lˣ) = 0 := by
      obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) hp.pos
      exact of_neg_one_map (algebraMap k L) (of_neg_one_of_pow hp.pos ζ hζ)
    have key := norm_kills hp h1 (parity L p (symbol p (fun i => a i.succ)))
      (by rw [← parity_mapRingHom, hyT, map_zero]) z hnz
    rw [show Units.mk0 _ hnz = a 0 from Units.ext hz] at key
    rw [of_mul_comm h1]
    exact key

/-- **Main theorem.** Over an algebraically closed field `k` of characteristic `0`, the symbol of
`n` units that satisfy a nonzero polynomial relation over `k` vanishes modulo a prime. -/
theorem main_vanish {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) (k L : Type) [Field k] [Field L] [IsAlgClosed k] [CharZero k] (φ : k →+* L)
      (a : Fin n → Lˣ),
      (∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ P.eval₂ φ (fun i => (a i : L)) = 0) →
      symbol p a = 0 := by
  intro n
  induction n with
  | zero =>
    intro k L _ _ _ _ φ a ⟨P, hP, h⟩
    exfalso
    have hPC : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := MvPolynomial.eq_C_of_isEmpty P
    rw [hPC, MvPolynomial.eval₂_C] at h
    apply hP
    rw [hPC, (map_eq_zero φ).mp h, map_zero]
  | succ n ih =>
    intro k L _ _ _ _ φ a hrel
    letI : Algebra k L := φ.toAlgebra
    exact main_step hp n ih k L a hrel

/-- More than `m` elements of `ℂ(x₁, …, xₘ)` satisfy a nonzero polynomial relation over `ℂ`. -/
theorem exists_relation_mvRatFunc {m n : ℕ} (hmn : m < n) (s : Fin n → MvRatFunc (Fin m) ℂ) :
    ∃ P : MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
      P.eval₂ (algebraMap ℂ (MvRatFunc (Fin m) ℂ)) s = 0 := by
  by_contra hcon
  have hAI : AlgebraicIndependent ℂ s := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    exact hcon ⟨P, hP0, by rw [← MvPolynomial.aeval_def]; exact hP⟩
  have h1 := hAI.lift_cardinalMk_le_trdeg
  have : Algebra.IsAlgebraic (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin m) ℂ))
  have h2 := trdeg_add_eq ℂ (MvPolynomial (Fin m) ℂ) (A := MvRatFunc (Fin m) ℂ)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin m) ℂ) (A := MvRatFunc (Fin m) ℂ), add_zero,
    MvPolynomial.trdeg_of_isDomain] at h2
  rw [← h2] at h1
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_le] at h1
  omega

end Main

end ZMLMainPart

end OMA.ZML


theorem OMA.solution : type_of% @SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt := by
  intro m n p hmn hp
  rw [MilnorK.zero_mem_symbolLengthBounds_iff, eq_bot_iff, MilnorK.grade, AddSubgroup.closure_le]
  rintro _ ⟨s, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_bot]
  exact OMA.ZML.main_vanish hp n ℂ (MvRatFunc (Fin m) ℂ) (algebraMap ℂ (MvRatFunc (Fin m) ℂ)) s
    (OMA.ZML.exists_relation_mvRatFunc hmn (fun i => (s i : MvRatFunc (Fin m) ℂ)))
