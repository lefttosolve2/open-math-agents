import OMAStatements.S_mo_443889

-- orders.lean

namespace OMA.S_mo_443889

/-- Every two-by-two binary matrix whose seventh power is the identity is the identity. -/
theorem zmodTwo_matrix_pow_seven_eq_one (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hA : A ^ 7 = 1) : A = 1 := by
  have table :
      ∀ a b c d : ZMod 2,
        (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 7 = 1 →
        (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel
  have hEntries : A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hEntries] at hA ⊢
  exact table _ _ _ _ hA

/-- Reduction modulo two and the geometric sum rule out order seven over the integers. -/
theorem int_matrix_pow_seven_eq_one (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A ^ 7 = 1) : A = 1 := by
  let red : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    (Int.castRingHom (ZMod 2)).mapMatrix
  have hred : red A = 1 := zmodTwo_matrix_pow_seven_eq_one (red A) (by
    simpa only [map_pow, map_one] using congrArg red hA)
  let S : Matrix (Fin 2) (Fin 2) ℤ := 1 + A + A ^ 2 + A ^ 3 + A ^ 4 + A ^ 5 + A ^ 6
  have hS : red S = 1 := by
    simp only [S, map_add, map_pow, map_one, hred, one_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hDet : S.det ≠ 0 := by
    intro hZero
    have hMap : (Int.castRingHom (ZMod 2)) S.det = (red S).det :=
      (Int.castRingHom (ZMod 2)).map_det S
    rw [hZero, map_zero, hS, Matrix.det_one] at hMap
    exact zero_ne_one hMap
  have hFactor : (A - 1) * S = 0 := by
    calc
      (A - 1) * S = A ^ 7 - 1 := by dsimp only [S]; noncomm_ring
      _ = 0 := by rw [hA, sub_self]
  have hAdj : S.det • (A - 1) = 0 := by
    have h := congrArg (fun B => B * S.adjugate) hFactor
    rw [mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one, zero_mul] at h
    exact h
  apply sub_eq_zero.mp
  ext i j
  have hEntry := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℤ => B i j) hAdj
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hEntry
  exact (mul_eq_zero.mp hEntry).resolve_left hDet

end OMA.S_mo_443889
-- action.lean

namespace OMA.S_mo_443889.Action

abbrev k := ZMod 2
abbrev P := MvPolynomial (Fin 2) k
abbrev F := FractionRing P

noncomputable def coord (i : Fin 2) : F := algebraMap P F (MvPolynomial.X i)
noncomputable abbrev x : F := coord 0
noncomputable abbrev y : F := coord 1

theorem y_ne : y ≠ 0 := by
  intro h
  have h' : (MvPolynomial.X 1 : P) = 0 :=
    IsFractionRing.injective P F (by simpa [coord] using h)
  exact MvPolynomial.X_ne_zero 1 h'

private theorem two_zero : (2 : F) = 0 := by
  have h : (2 : k) = 0 := by decide
  exact (map_ofNat (algebraMap k F) 2).symm.trans ((congrArg (algebraMap k F) h).trans (map_zero _))

theorem coords_independent : AlgebraicIndependent k coord := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  have heval : MvPolynomial.aeval coord = IsScalarTower.toAlgHom k P F := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [coord]
  rw [heval]
  exact IsFractionRing.injective P F

theorem eq_top_of_coords (E : IntermediateField k F)
    (h : ∀ i, coord i ∈ E) : E = ⊤ := by
  let f : P →ₐ[k] E := MvPolynomial.aeval (fun i ↦ ⟨coord i, h i⟩)
  have hf : E.val.comp f = IsScalarTower.toAlgHom k P F := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f, coord]
  have mem (p : P) : algebraMap P F p ∈ E := by
    have hp := (f p).2
    change (E.val.comp f) p ∈ E at hp
    rwa [hf] at hp
  apply top_unique
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective P z
  exact E.div_mem (mem p) (mem q)

theorem coord_adjoin : IntermediateField.adjoin k (Set.range coord) = ⊤ :=
  eq_top_of_coords _ fun i ↦ IntermediateField.subset_adjoin k _ (Set.mem_range_self i)

private noncomputable def imageCoord (i : Fin 2) : F :=
  if i = 0 then (1 + y) / y else x / y

private theorem imageCoord_zero : imageCoord 0 = (1 + y) / y := by
  simp [imageCoord]

private theorem imageCoord_one : imageCoord 1 = x / y := by
  norm_num [imageCoord]

private theorem inverse_den : (1 + y) / y + 1 = 1 / y := by
  field_simp [y_ne]
  linear_combination y * two_zero

private theorem image_adjoin_top :
    IntermediateField.adjoin k (Set.range imageCoord) = ⊤ := by
  let E := IntermediateField.adjoin k (Set.range imageCoord)
  have hx : (1 + y) / y ∈ E := by
    rw [← imageCoord_zero]
    exact IntermediateField.subset_adjoin k _ (Set.mem_range_self 0)
  have hy : x / y ∈ E := by
    rw [← imageCoord_one]
    exact IntermediateField.subset_adjoin k _ (Set.mem_range_self 1)
  have h1 : 1 / y ∈ E := inverse_den ▸ E.add_mem hx E.one_mem
  have hy' : y ∈ E := by
    have hi := E.inv_mem h1
    simpa only [one_div, inv_inv] using hi
  have hx' : x ∈ E := by
    have hm := E.mul_mem hy hy'
    rwa [div_mul_cancel₀ _ y_ne] at hm
  apply eq_top_of_coords
  intro i
  fin_cases i
  · exact hx'
  · exact hy'

private theorem image_algebraic : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range imageCoord)) F := by
  constructor
  intro z
  have hz : z ∈ IntermediateField.adjoin k (Set.range imageCoord) := by
    rw [image_adjoin_top]
    exact IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  let A := Algebra.adjoin k (Set.range imageCoord)
  let a' : A := ⟨a, ha⟩
  let b' : A := ⟨b, hb⟩
  by_cases hb0 : b = 0
  · rw [hab, hb0, div_zero]
    exact isAlgebraic_zero
  refine ⟨Polynomial.C b' * Polynomial.X - Polynomial.C a', ?_, ?_⟩
  · intro h
    apply hb0
    have hh := congrArg (fun p : Polynomial A ↦ p.coeff 1) h
    have hz' : b' = 0 := by simpa using hh
    exact congrArg Subtype.val hz'
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change b * z - a = 0
    rw [hab]
    rw [mul_div_cancel₀ _ hb0, sub_self]

private theorem image_independent : AlgebraicIndependent k imageCoord := by
  let := image_algebraic
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k imageCoord
    coords_independent.cardinalMk_le_trdeg).1

private noncomputable def step : F →ₐ[k] F :=
  IsFractionRing.liftAlgHom
    (algebraicIndependent_iff_injective_aeval.mp image_independent)

private theorem step_coord (i : Fin 2) : step (coord i) = imageCoord i := by
  rw [step, IsFractionRing.liftAlgHom_apply, coord, IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X _ _

private theorem step_x : step x = (1 + y) / y :=
  (step_coord 0).trans imageCoord_zero

private theorem step_y : step y = x / y :=
  (step_coord 1).trans imageCoord_one

/-- The seven nonzero binary linear forms in the three projective coordinates,
after setting the first coordinate to one. -/
private noncomputable def linearForm (i : Fin 7) : F :=
  ![1, y, x, 1 + y, x + y, 1 + x + y, 1 + x] i

private theorem step_linearForm (i : Fin 7) : step (linearForm i) = linearForm (i + 1) / y := by
  fin_cases i <;>
    norm_num [linearForm, step_x, step_y, Fin.add_def] <;>
    field_simp [y_ne] <;> ring_nf <;> simp [two_zero]

private theorem step_ratio (i j : Fin 7) :
    step (linearForm i / linearForm j) = linearForm (i + 1) / linearForm (j + 1) := by
  rw [map_div₀, step_linearForm, step_linearForm]
  exact div_div_div_cancel_right₀ y_ne _ _

open scoped Fin.NatCast in
private theorem step_pow_ratio (n : ℕ) (i j : Fin 7) :
    (step ^ n) (linearForm i / linearForm j) =
      linearForm (i + (n : Fin 7)) / linearForm (j + (n : Fin 7)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, step_ratio]
    simp [Nat.cast_succ, add_assoc]

private theorem step_pow_seven : step ^ 7 = 1 := by
  have h :
      (step ^ 7).comp (IsScalarTower.toAlgHom k P F) =
        (1 : F →ₐ[k] F).comp (IsScalarTower.toAlgHom k P F) := by
    apply MvPolynomial.algHom_ext
    intro i
    change (step ^ 7) (coord i) = coord i
    fin_cases i
    · change (step ^ 7) x = x
      have hx := step_pow_ratio 7 2 0
      change (step ^ 7) (x / 1) = x / 1 at hx
      simpa only [div_one] using hx
    · change (step ^ 7) y = y
      have hy := step_pow_ratio 7 1 0
      change (step ^ 7) (y / 1) = y / 1 at hy
      simpa only [div_one] using hy
  have hp (p : P) : (step ^ 7) (algebraMap P F p) = algebraMap P F p := by
    simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, AlgHom.one_apply] using
      DFunLike.congr_fun h p
  apply AlgHom.ext
  intro z
  obtain ⟨a, b, _, hz⟩ := IsFractionRing.div_surjective P z
  rw [AlgHom.one_apply, ← hz, map_div₀, hp, hp]

noncomputable def sigma : F ≃ₐ[k] F :=
  AlgEquiv.ofBijective step ⟨step.injective, by
    intro z
    refine ⟨(step ^ 6) z, ?_⟩
    change (step * step ^ 6) z = z
    rw [← pow_succ', step_pow_seven]
    rfl⟩

theorem sigma_x : sigma x = (1 + y) / y := step_x

theorem sigma_y : sigma y = x / y := step_y

theorem sigma_pow_seven : sigma ^ 7 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  change (AlgEquiv.toAlgHomHom k F) (sigma ^ 7) = (AlgEquiv.toAlgHomHom k F) 1
  rw [map_pow, map_one]
  exact step_pow_seven

private theorem sigma_ne_one : sigma ≠ 1 := by
  intro h
  have he : x / y = y := by simpa [h] using sigma_y.symm
  have hp : x = y * y := (div_eq_iff y_ne).mp he
  have hP : (MvPolynomial.X 0 : P) = MvPolynomial.X 1 * MvPolynomial.X 1 :=
    IsFractionRing.injective P F (by simpa [coord] using hp)
  have hval := congrArg (MvPolynomial.eval (R := k) ![1, 0]) hP
  simp at hval

theorem sigma_order : orderOf sigma = 7 := by
  exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp
    (orderOf_dvd_of_pow_eq_one sigma_pow_seven)).resolve_left
      (fun h ↦ sigma_ne_one (orderOf_eq_one_iff.mp h))

end OMA.S_mo_443889.Action
-- certificate.lean

namespace OMA.S_mo_443889

section Field

variable {K : Type*} [CommRing K] [CharP K 2]

def lang0 (x y : K) : K :=
  x^4 + x^2*y^2 + x^2*y + x^2 + x*y^2 + x*y + y^4 + y^2 + 1

def lang1 (x y : K) : K :=
  x^3*y + x^2*y^2 + x^2*y + x^2 + x*y^2 + x + y^3 + y^2

def lang2 (x y : K) : K :=
  x^3 + x^2*y^2 + x^2 + x*y^3 + y^3 + y

def row0 (s t : K) : K := 1 + t^2*s + s^2*t
def row1 (s t : K) : K := t + t^2*(1+t) + s^2*s
def row2 (s t : K) : K := s + t^2*(s+t) + s^2*(1+t)

def detRows (s t : K) : K := t * row2 s t - s * row1 s t

theorem detRows_explicit (s t : K) :
    detRows s t = s^4 + s^2*t^2 + s^2*t + s*t^2 + t^4 := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  unfold detRows row1 row2
  linear_combination -(s*t^2+s^4) * htwo

end Field

section Field

variable {K : Type*} [Field K] [CharP K 2]

/-- Homogenized composition on the chart for multiplication by the Singer generator. -/
theorem homogeneousLang_invariant (x y : K) (hy : y ≠ 0) :
    lang0 ((1+y)/y) (x/y) * y^4 = lang0 x y ∧
    lang1 ((1+y)/y) (x/y) * y^4 = lang1 x y ∧
    lang2 ((1+y)/y) (x/y) * y^4 = lang2 x y := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq : (1+y)^2 = 1+y^2 := by rw [add_pow_char]; simp
  have hfour : (1+y)^4 = 1+y^4 := by
    calc
      _ = ((1+y)^2)^2 := by ring
      _ = _ := by rw [hsq, add_pow_char]; ring
  have hcube : (1+y)^3 = (1+y^2)*(1+y) := by rw [← hsq]; ring
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  unfold lang0 lang1 lang2
  constructor
  · simp only [div_pow, hsq, hfour]
    field_simp
    ring_nf
    all_goals simp [htwo, CharTwo.ofNat_eq_mod]
  constructor
  · simp only [div_pow, hsq, hcube]
    field_simp
    ring_nf
    all_goals simp [htwo, CharTwo.ofNat_eq_mod]
  · simp only [div_pow, hsq, hcube]
    field_simp
    ring_nf
    all_goals simp [htwo, CharTwo.ofNat_eq_mod]

/-- The exact equations for (1,x,y) and the normalized Lang image (1,s,t). -/
theorem lang_equations (x y : K) (h : lang0 x y ≠ 0) :
    let s := lang1 x y / lang0 x y
    let t := lang2 x y / lang0 x y
    let a := 1 + t*x + s*y
    a * x^2 = s + (1+t)*x + (s+t)*y ∧
    a * y^2 = t + s*x + (1+t)*y := by
  dsimp
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  constructor <;> field_simp <;> unfold lang0 lang1 lang2 <;> ring_nf <;> simp [htwo, CharTwo.ofNat_eq_mod]

/-- Elimination and rational reconstruction for the normalized Lang equations. -/
theorem lang_reconstruct (x y s t a : K)
    (ha : a = 1 + t*x + s*y)
    (hx : a*x^2 = s+(1+t)*x+(s+t)*y)
    (hy : a*y^2 = t+s*x+(1+t)*y)
    (hd : detRows s t ≠ 0) :
    x = ((a-1) * row2 s t - s*(a^3-row0 s t)) / detRows s t ∧
    y = (t*(a^3-row0 s t) - (a-1)*row1 s t) / detRows s t ∧
    a^7 = row0 s t ^ 2 * a + row1 s t ^ 2 * (s+(1+t)*x+(s+t)*y)
      + row2 s t ^ 2 * (t+s*x+(1+t)*y) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq (b c d : K) : (b+c+d)^2 = b^2+c^2+d^2 := by
    rw [add_pow_char, add_pow_char]
  have h3 : a^3 = row0 s t + row1 s t*x + row2 s t*y := by
    calc
      a^3 = a*a^2 := by ring
      _ = a*(1^2+(t*x)^2+(s*y)^2) := by rw [show a^2 = _ from ha ▸ hsq 1 (t*x) (s*y)]
      _ = a+t^2*(a*x^2)+s^2*(a*y^2) := by ring
      _ = _ := by rw [hx, hy, ha]; unfold row0 row1 row2; ring
  refine ⟨?_, ?_, ?_⟩
  · apply (eq_div_iff hd).2
    rw [h3, ha]
    unfold detRows
    ring
  · apply (eq_div_iff hd).2
    rw [h3, ha]
    unfold detRows
    ring
  · calc
      a^7 = a*(a^3)^2 := by ring
      _ = a*(row0 s t ^ 2+(row1 s t*x)^2+(row2 s t*y)^2) := by rw [h3, hsq]
      _ = row0 s t ^ 2 * a + row1 s t ^ 2 * (a*x^2) + row2 s t ^ 2 * (a*y^2) := by ring
      _ = _ := by rw [hx, hy]

end Field

end OMA.S_mo_443889
-- concrete.lean
open Polynomial

namespace OMA.S_mo_443889

open Action

noncomputable section

def sInv : F := lang1 x y / lang0 x y
def tInv : F := lang2 x y / lang0 x y
def aGen : F := 1 + tInv*x + sInv*y

private abbrev pX : P := MvPolynomial.X 0
private abbrev pY : P := MvPolynomial.X 1

theorem lang0_ne : lang0 x y ≠ 0 := by
  have hz : lang0 pX pY ≠ 0 := by
    intro h
    have hc := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : k))) h
    simpa [lang0] using hc
  have hm := (IsFractionRing.injective P F).ne hz
  simpa [lang0, Action.coord] using hm

private def clearedDet {R : Type*} [CommRing R] [CharP R 2] (x y : R) : R :=
  let d := lang0 x y
  let a := lang1 x y
  let b := lang2 x y
  a^4 + a^2*b^2 + d*a^2*b + d*a*b^2 + b^4

private theorem specializedDet (u : Polynomial k) :
    clearedDet u (u^2) =
      u^4 + u^5 + u^7 + u^10 + u^12 + u^14 + u^15 + u^17 + u^18 + u^19 +
      u^22 + u^23 + u^24 + u^28 := by
  dsimp [clearedDet, lang0, lang1, lang2]
  ring_nf
  simp [CharTwo.ofNat_eq_mod]

private theorem clearedDet_ne : clearedDet x y ≠ 0 := by
  have hp : clearedDet pX pY ≠ 0 := by
    intro h
    let args : Fin 2 → Polynomial k := ![Polynomial.X, Polynomial.X ^ 2]
    have h' := congrArg (MvPolynomial.aeval args) h
    have hv : clearedDet (Polynomial.X : Polynomial k) (Polynomial.X^2) = 0 := by
      simpa [args, clearedDet, lang0, lang1, lang2] using h'
    have hc := congrArg (fun p : Polynomial k => p.coeff 4) hv
    rw [specializedDet] at hc
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow] at hc
  have hm := (IsFractionRing.injective P F).ne hp
  simpa [clearedDet, lang0, lang1, lang2, Action.coord] using hm

theorem detInv_ne : detRows sInv tInv ≠ 0 := by
  intro hz
  apply clearedDet_ne
  have hmul := congrArg (fun z : F => z * lang0 x y ^ 4) hz
  rw [detRows_explicit] at hmul
  simp only [sInv,tInv, div_pow, zero_mul] at hmul
  field_simp [lang0_ne] at hmul
  unfold clearedDet
  linear_combination hmul

theorem sigma_sInv : sigma sInv = sInv := by
  obtain ⟨h₀, h₁, _⟩ := homogeneousLang_invariant x y y_ne
  have hc := pow_ne_zero 4 y_ne
  have ha := (eq_div_iff hc).2 h₀
  have hb := (eq_div_iff hc).2 h₁
  have h0 : sigma (lang0 x y) = lang0 (sigma x) (sigma y) := by simp [lang0]
  have h1 : sigma (lang1 x y) = lang1 (sigma x) (sigma y) := by simp [lang1]
  change sigma (lang1 x y / lang0 x y) = lang1 x y / lang0 x y
  rw [map_div₀, h0, h1, sigma_x, sigma_y, ha, hb]
  exact div_div_div_cancel_right₀ hc _ _

theorem sigma_tInv : sigma tInv = tInv := by
  obtain ⟨h₀, _, h₂⟩ := homogeneousLang_invariant x y y_ne
  have hc := pow_ne_zero 4 y_ne
  have ha := (eq_div_iff hc).2 h₀
  have hb := (eq_div_iff hc).2 h₂
  have h0 : sigma (lang0 x y) = lang0 (sigma x) (sigma y) := by simp [lang0]
  have h2 : sigma (lang2 x y) = lang2 (sigma x) (sigma y) := by simp [lang2]
  change sigma (lang2 x y / lang0 x y) = lang2 x y / lang0 x y
  rw [map_div₀, h0, h2, sigma_x, sigma_y, ha, hb]
  exact div_div_div_cancel_right₀ hc _ _

theorem reconstructionInt :
    x = ((aGen-1) * row2 sInv tInv - sInv*(aGen^3-row0 sInv tInv)) / detRows sInv tInv ∧
    y = (tInv*(aGen^3-row0 sInv tInv) - (aGen-1)*row1 sInv tInv) / detRows sInv tInv ∧
    aGen^7 = row0 sInv tInv ^ 2 * aGen +
      row1 sInv tInv ^ 2 * (sInv+(1+tInv)*x+(sInv+tInv)*y)
      + row2 sInv tInv ^ 2 * (tInv+sInv*x+(1+tInv)*y) := by
  obtain ⟨hx, hy⟩ := lang_equations x y lang0_ne
  exact lang_reconstruct x y sInv tInv aGen rfl hx hy detInv_ne

end

end OMA.S_mo_443889
-- fixed.lean
open Polynomial
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

namespace OMA.S_mo_443889

open Action

noncomputable section

def basisPair : Fin 2 → F := ![sInv,tInv]
def E : IntermediateField k F := IntermediateField.adjoin k (Set.range basisPair)
def singer : Subgroup (F ≃ₐ[k] F) := Subgroup.zpowers sigma

private def sE : E := ⟨sInv, IntermediateField.subset_adjoin k _ ⟨0, rfl⟩⟩
private def tE : E := ⟨tInv, IntermediateField.subset_adjoin k _ ⟨1, rfl⟩⟩

private def xPoly : E[X] :=
  C (detRows sE tE)⁻¹ * ((X - 1) * C (row2 sE tE) - C sE * (X^3 - C (row0 sE tE)))

private def yPoly : E[X] :=
  C (detRows sE tE)⁻¹ * (C tE * (X^3-C (row0 sE tE)) - (X-1) * C (row1 sE tE))

private def rhsPoly : E[X] :=
  C (row0 sE tE ^ 2) * X +
    C (row1 sE tE ^ 2) * (C sE + C (1+tE)*xPoly + C (sE+tE)*yPoly) +
    C (row2 sE tE ^ 2) * (C tE + C sE*xPoly + C (1+tE)*yPoly)

private theorem eval_xPoly : aeval aGen xPoly = x := by
  simp only [xPoly, map_mul, map_sub, map_one, map_pow, aeval_X, aeval_C]
  change (detRows sInv tInv)⁻¹ *
    ((aGen - 1) * row2 sInv tInv - sInv * (aGen ^ 3 - row0 sInv tInv)) = x
  rw [mul_comm, ← div_eq_mul_inv]
  exact reconstructionInt.1.symm

private theorem eval_yPoly : aeval aGen yPoly = y := by
  simp only [yPoly, map_mul, map_sub, map_one, map_pow, aeval_X, aeval_C]
  change (detRows sInv tInv)⁻¹ *
    (tInv * (aGen ^ 3 - row0 sInv tInv) - (aGen - 1) * row1 sInv tInv) = y
  rw [mul_comm, ← div_eq_mul_inv]
  exact reconstructionInt.2.1.symm

private theorem rhs_natDegree : rhsPoly.natDegree ≤ 3 := by
  unfold rhsPoly xPoly yPoly
  compute_degree

private theorem genPoly_monic : Monic ((X:E[X])^7 - rhsPoly) :=
  (monic_X_pow 7).sub_of_left (by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast rhs_natDegree.trans_lt (by decide : 3 < 7)))

private theorem genPoly_vanishes : aeval aGen ((X:E[X])^7 - rhsPoly) = 0 := by
  simp only [rhsPoly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  rw [eval_xPoly, eval_yPoly]
  exact sub_eq_zero.mpr reconstructionInt.2.2

private theorem gen_integral : IsIntegral E aGen :=
  ⟨_, genPoly_monic, genPoly_vanishes⟩

private theorem simple_adjoin_top : IntermediateField.adjoin E {aGen} = ⊤ := by
  apply IntermediateField.restrictScalars_injective k
  rw [IntermediateField.restrictScalars_top]
  apply Action.eq_top_of_coords
  intro i
  fin_cases i
  · change x ∈ IntermediateField.adjoin E {aGen}
    rw [← eval_xPoly]
    exact IntermediateField.algebra_adjoin_le_adjoin E _ (xPoly.aeval_mem_adjoin_singleton E aGen)
  · change y ∈ IntermediateField.adjoin E {aGen}
    rw [← eval_yPoly]
    exact IntermediateField.algebra_adjoin_le_adjoin E _ (yPoly.aeval_mem_adjoin_singleton E aGen)

private theorem algebraic_over_E : Algebra.IsAlgebraic E F := by
  have hfd := IntermediateField.adjoin.finiteDimensional gen_integral
  rw [simple_adjoin_top] at hfd
  letI : FiniteDimensional E F := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  exact Algebra.IsAlgebraic.of_finite E F

private theorem degree_over_E : Module.finrank E F ≤ 7 := by
  rw [← IntermediateField.finrank_top', ← simple_adjoin_top, IntermediateField.adjoin.finrank gen_integral]
  refine (natDegree_le_of_dvd (minpoly.dvd E aGen genPoly_vanishes) genPoly_monic.ne_zero).trans ?_
  exact (natDegree_sub_le _ _).trans (max_le (by simp) (rhs_natDegree.trans (by decide)))

theorem basisPair_independent : AlgebraicIndependent k basisPair := by
  let : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range basisPair)) F :=
    algebraic_over_E
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range basisPair)) F :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range basisPair))
      (IntermediateField.adjoin k (Set.range basisPair)) F
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k basisPair
    Action.coords_independent.cardinalMk_le_trdeg).1

theorem fixedField_eq : IntermediateField.fixedField singer = E := by
  have hs : sInv ∈ IntermediateField.fixedField singer := by
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨l, rfl⟩ := hf
    have h : sInv ∈ MulAction.fixedBy F sigma := sigma_sInv
    exact MulAction.mem_fixedBy_zpow h l
  have ht : tInv ∈ IntermediateField.fixedField singer := by
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨l, rfl⟩ := hf
    have h : tInv ∈ MulAction.fixedBy F sigma := sigma_tInv
    exact MulAction.mem_fixedBy_zpow h l
  have hle : E ≤ IntermediateField.fixedField singer := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hs, ht]
  have hcard : Nat.card singer = 7 := (Nat.card_zpowers sigma).trans sigma_order
  letI : Finite singer := ((Nat.card_pos_iff).mp (by rw [hcard]; decide)).2
  letI := Fintype.ofFinite singer
  have hdeg : Module.finrank (IntermediateField.fixedField singer) F = 7 := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card singer F
  letI : FiniteDimensional E F := by
    have hfd := IntermediateField.adjoin.finiteDimensional gen_integral
    rw [simple_adjoin_top] at hfd
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  exact (IntermediateField.eq_of_le_of_finrank_le' hle (degree_over_E.trans_eq hdeg.symm)).symm

end

end OMA.S_mo_443889
-- conclusion.lean
namespace OMA.S_mo_443889

open Action

private theorem no_matrix_realization (R : Type*) [CommRing R]
    (hmat : ∀ A : Matrix (Fin 2) (Fin 2) R, A^7 = 1 → A = 1) :
    ¬ RealizesAsMatrices singer R := by
  rintro ⟨h, hInj⟩
  let u : singer := ⟨sigma, Subgroup.mem_zpowers sigma⟩
  have hu : u^7 = 1 := Subtype.ext sigma_pow_seven
  have hv : (h u : Matrix (Fin 2) (Fin 2) R)^7 = 1 := by
    have hm : (h u)^7 = 1 := by rw [← map_pow, hu, map_one]
    exact congrArg Units.val hm
  have he : h u = 1 := Units.ext (hmat _ hv)
  have : u = 1 := hInj (he.trans (map_one h).symm)
  have hσ : sigma = 1 := congrArg Subtype.val this
  have hh := sigma_order
  rw [hσ, orderOf_one] at hh
  exact (by decide : 1 ≠ 7) hh

theorem solved : claim :=
  ⟨sigma, sigma_order, ⟨basisPair, basisPair_independent, fixedField_eq⟩,
    no_matrix_realization Ground zmodTwo_matrix_pow_seven_eq_one,
    no_matrix_realization ℤ int_matrix_pow_seven_eq_one⟩

end OMA.S_mo_443889

theorem OMA.solution : type_of% @OMA.S_mo_443889.main := OMA.S_mo_443889.solved
