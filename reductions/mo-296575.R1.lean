import OMAStatements.S_mo_296575

-- Reduction mo-296575.R1 of CH and automorphisms of ultrapowers of $\mathbb{Z}$ and $\mathbb{R}$
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_296575_R1

open Filter

private theorem restrictGermAutomorphism {l : Filter ℕ} {A B : Type} [Ring A] [Ring B]
    (f : A →+* B) (hf : Function.Injective f) (e : Germ l B ≃+* Germ l B)
    (preserve : ∀ z, e z ∈ Set.range (Germ.map f : Germ l A → Germ l B) ↔
      z ∈ Set.range (Germ.map f : Germ l A → Germ l B)) :
    ∃ r : Germ l A ≃+* Germ l A, ∀ x, Germ.map f (r x) = e (Germ.map f x) := by
  let lift : Germ l A →+* Germ l B :=
    { toFun := Germ.map f
      map_one' := congrArg Germ.ofFun (funext fun _ => map_one f)
      map_zero' := congrArg Germ.ofFun (funext fun _ => map_zero f)
      map_add' := fun x y => Germ.inductionOn₂ x y fun a b =>
        congrArg Germ.ofFun (funext fun i => map_add f (a i) (b i))
      map_mul' := fun x y => Germ.inductionOn₂ x y fun a b =>
        congrArg Germ.ofFun (funext fun i => map_mul f (a i) (b i)) }
  have liftInjective : Function.Injective lift := by
    intro x y
    induction x, y using Germ.inductionOn₂ with
    | h a b =>
      intro h
      exact Germ.coe_eq.mpr ((Germ.coe_eq.mp h).mono fun _ hi => hf hi)
  have forward (x : Germ l A) : ∃ y, lift y = e (lift x) :=
    (preserve (lift x)).mpr ⟨x, rfl⟩
  classical
  choose r hr using forward
  let restrict : Germ l A →+* Germ l A :=
    { toFun := r
      map_one' := liftInjective (by rw [hr, map_one, map_one])
      map_zero' := liftInjective (by rw [hr, map_zero, map_zero])
      map_add' := fun x y => liftInjective (by simp only [hr, map_add])
      map_mul' := fun x y => liftInjective (by simp only [hr, map_mul]) }
  have bijective : Function.Bijective restrict := by
    constructor
    · intro x y h
      exact liftInjective (e.injective ((hr x).symm.trans ((congrArg lift h).trans (hr y))))
    · intro y
      have hy : e (e.symm (lift y)) ∈ Set.range (Germ.map f : Germ l A → Germ l B) := by
        rw [e.apply_symm_apply]
        exact ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := (preserve (e.symm (lift y))).mp hy
      refine ⟨x, liftInjective ?_⟩
      change lift (r x) = lift y
      rw [hr, show lift x = e.symm (lift y) from hx, e.apply_symm_apply]
  exact ⟨RingEquiv.ofBijective restrict bijective, hr⟩

private theorem rationalFixed {l : Filter ℕ} (e : Germ l ℚ ≃+* Germ l ℚ)
    (fixIntegers : ∀ x : Germ l ℤ,
      e (Germ.map (fun n : ℤ => (n : ℚ)) x) = Germ.map (fun n : ℤ => (n : ℚ)) x)
    (q : Germ l ℚ) : e q = q := by
  induction q using Germ.inductionOn with
  | h q =>
    let numerator : Germ l ℤ := Germ.ofFun fun i => (q i).num
    let denominator : Germ l ℤ := Germ.ofFun fun i => ((q i).den : ℤ)
    let n := Germ.map (fun z : ℤ => (z : ℚ)) numerator
    let d := Germ.map (fun z : ℤ => (z : ℚ)) denominator
    let inverse : Germ l ℚ := Germ.ofFun fun i => ((q i).den : ℚ)⁻¹
    have product : (q : Germ l ℚ) * d = n := by
      apply congrArg Germ.ofFun
      funext i
      change q i * (((q i).den : ℤ) : ℚ) = ((q i).num : ℚ)
      rw [Int.cast_natCast]
      have nonzero : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_nz
      calc
        q i * ((q i).den : ℚ) = ((q i).num : ℚ) / (q i).den * (q i).den :=
          congrArg (· * ((q i).den : ℚ)) (Rat.num_div_den (q i)).symm
        _ = ((q i).num : ℚ) := div_mul_cancel₀ _ nonzero
    have unit : d * inverse = 1 := by
      apply congrArg Germ.ofFun
      funext i
      change (((q i).den : ℤ) : ℚ) * ((q i).den : ℚ)⁻¹ = 1
      rw [Int.cast_natCast, mul_inv_cancel₀]
      exact_mod_cast (q i).den_nz
    have fixedProduct : e (q : Germ l ℚ) * d = (q : Germ l ℚ) * d := by
      calc
        e (q : Germ l ℚ) * d = e ((q : Germ l ℚ) * d) := by
          rw [map_mul, show e d = d from fixIntegers denominator]
        _ = (q : Germ l ℚ) * d := by
          rw [product]
          exact fixIntegers numerator
    simpa only [mul_assoc, unit, mul_one] using congrArg (· * inverse) fixedProduct

private theorem complexRange {l : Filter ℕ} (z : Germ l ℂ) :
    z ∈ Set.range (Germ.map Complex.ofRealHom : Germ l ℝ → Germ l ℂ) ↔
      Germ.map (starRingEnd ℂ) z = z := by
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Germ.inductionOn with
    | h x => exact congrArg Germ.ofFun (funext fun i => Complex.conj_ofReal (x i))
  · induction z using Germ.inductionOn with
    | h z =>
      intro hz
      exact ⟨Germ.ofFun fun i => (z i).re,
        Germ.coe_eq.mpr ((Germ.coe_eq.mp hz).mono fun _ hi => Complex.conj_eq_iff_re.mp hi)⟩

private theorem complexFixed {l : Filter ℕ} (e : Germ l ℂ ≃+* Germ l ℂ)
    (fixReals : ∀ x : Germ l ℝ, e (Germ.map Complex.ofRealHom x) = Germ.map Complex.ofRealHom x)
    (fixI : e (Germ.const Complex.I) = Germ.const Complex.I) (z : Germ l ℂ) : e z = z := by
  induction z using Germ.inductionOn with
  | h z =>
    let re : Germ l ℝ := Germ.ofFun fun i => (z i).re
    let im : Germ l ℝ := Germ.ofFun fun i => (z i).im
    have parts : Germ.map Complex.ofRealHom re + Germ.map Complex.ofRealHom im *
        Germ.const Complex.I = (z : Germ l ℂ) :=
      congrArg Germ.ofFun (funext fun i => Complex.re_add_im (z i))
    calc
      e (z : Germ l ℂ) = e (Germ.map Complex.ofRealHom re + Germ.map Complex.ofRealHom im *
          Germ.const Complex.I) := congrArg e parts.symm
      _ = (z : Germ l ℂ) := by rw [map_add, map_mul, fixReals, fixReals, fixI, parts]

/-- In the rational ultrapower, an automorphism moves a rational germ and preserves
the subring represented by integer-valued sequences. -/
def H1 : Prop :=
  Cardinal.continuum.{0} ≠ Cardinal.aleph 1 →
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
    let integerImage := Set.range (Germ.map (fun n : ℤ => (n : ℚ)) :
      Germ (U : Filter ℕ) ℤ → Germ (U : Filter ℕ) ℚ)
    ∃ (e : Germ (U : Filter ℕ) ℚ ≃+* Germ (U : Filter ℕ) ℚ) (q : Germ (U : Filter ℕ) ℚ),
      e q ≠ q ∧ ∀ z, e z ∈ integerImage ↔ z ∈ integerImage

/-- In the complex ultrapower, an automorphism moves a complex germ, commutes with
pointwise conjugation, and fixes the constant imaginary unit. -/
def H2 : Prop :=
  Cardinal.continuum.{0} ≠ Cardinal.aleph 1 →
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
    let conjugate : Germ (U : Filter ℕ) ℂ → Germ (U : Filter ℕ) ℂ :=
      Germ.map (starRingEnd ℂ)
    ∃ (e : Germ (U : Filter ℕ) ℂ ≃+* Germ (U : Filter ℕ) ℂ) (z : Germ (U : Filter ℕ) ℂ),
      e z ≠ z ∧ (∀ t, e (conjugate t) = conjugate (e t)) ∧ e (Germ.const Complex.I) =
        Germ.const Complex.I

theorem main : H1 → H2 → type_of% @OMA.S_mo_296575.main := by
  intro hRat hComplex hCH U hU
  constructor
  · obtain ⟨e, q, moved, preserve⟩ := hRat hCH U hU
    obtain ⟨r, hr⟩ := restrictGermAutomorphism (Int.castRingHom ℚ) Int.cast_injective e preserve
    refine ⟨r, ?_⟩
    by_contra! fixed
    apply moved
    apply rationalFixed e (fun x => ?_) q
    exact (hr x).symm.trans (congrArg (Germ.map (fun n : ℤ => (n : ℚ))) (fixed x))
  · obtain ⟨e, z, moved, commute, fixI⟩ := hComplex hCH U hU
    have preserve (t : Germ (U : Filter ℕ) ℂ) :
        e t ∈ Set.range (Germ.map Complex.ofRealHom : Germ (U : Filter ℕ) ℝ → _) ↔
          t ∈ Set.range (Germ.map Complex.ofRealHom : Germ (U : Filter ℕ) ℝ → _) := by
      rw [complexRange, complexRange, ← commute t, e.injective.eq_iff]
    obtain ⟨r, hr⟩ := restrictGermAutomorphism Complex.ofRealHom Complex.ofReal_injective e preserve
    refine ⟨r, ?_⟩
    by_contra! fixed
    apply moved
    apply complexFixed e (fun x => ?_) fixI z
    exact (hr x).symm.trans (congrArg (Germ.map Complex.ofRealHom) (fixed x))

end OMA.R_mo_296575_R1
