import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1
import Mathlib

-- Proof of step Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R3.H1.R1.H1.R1.H3


-- Adapted from open-math-agents proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H2.R1.H2.lean (Apache-2.0).

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
theorem sum_divisorsAntidiagonal_Icc_eq_hyperbola
    {A : Type*} [AddCommMonoid A] (F : Nat -> Nat -> A) (y : Nat) :
    ∑ n ∈ Icc 1 y, ∑ pair ∈ Nat.divisorsAntidiagonal n,
        F pair.1 pair.2 =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), F m k := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij
    (fun x _ => Sigma.mk x.2.1 x.2.2)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hn, hp⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hprod, hn0⟩
    have hm0 : Ne x.2.1 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have hk0 : Ne x.2.2 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0, by
        calc
          x.2.1 <= x.2.1 * x.2.2 :=
            Nat.le_mul_of_pos_right x.2.1 (Nat.pos_of_ne_zero hk0)
          _ = x.1 := hprod
          _ <= y := (Finset.mem_Icc.mp hn).2⟩
    · apply Finset.mem_Icc.mpr
      constructor
      · exact Nat.one_le_iff_ne_zero.mpr hk0
      · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm0)).mpr
        simpa [Nat.mul_comm, hprod] using (Finset.mem_Icc.mp hn).2
  · intro x hx z hz heq
    rcases x with ⟨n, ⟨m, k⟩⟩
    rcases z with ⟨n', ⟨m', k'⟩⟩
    simp only [Sigma.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hxprod := (Nat.mem_divisorsAntidiagonal.mp
      (Finset.mem_sigma.mp hx).2).1
    have hzprod := (Nat.mem_divisorsAntidiagonal.mp
      (Finset.mem_sigma.mp hz).2).1
    have hnn : n = n' := hxprod.symm.trans hzprod
    cases hnn
    rfl
  · intro z hz
    rcases z with ⟨m, k⟩
    rcases Finset.mem_sigma.mp hz with ⟨hm, hk⟩
    have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hprod : m * k <= y :=
      (by
        have := (Nat.le_div_iff_mul_le hmpos).mp (Finset.mem_Icc.mp hk).2
        simpa [Nat.mul_comm] using this)
    refine ⟨Sigma.mk (m * k) (m, k), ?_, ?_⟩
    · apply Finset.mem_sigma.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hmpos hkpos, hprod⟩
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,
          (Nat.mul_pos hmpos hkpos).ne'⟩
    · rfl
  · intro x hx
    rfl
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive
def intervalCharacterSum (a : Int -> Complex) (M : Int) (N q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)), a n * chi (n : ZMod q)
def unitCharacterSum {q : Nat} (a : (ZMod q)ˣ -> Complex)
    (chi : DirichletCharacter Complex q) : Complex := by
  letI : Fintype (ZMod q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * chi (x : ZMod q)
end BombieriVinogradov.LargeSieve
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)
def maximalPsiNorm (x : Real) {q : Nat}
    (chi : DirichletCharacter Complex q) : Real :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) fun y => ‖psiCharacterSum y q chi‖
def primitivePsiMean (x : Real) (Q : Nat) : Real :=
  ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
    ∑ chi ∈ primitiveCharacters q, maximalPsiNorm x chi
def basicMeanValueMajorant (x : Real) (Q : Nat) : Real :=
  (x + x ^ (5 / 6 : Real) * (Q : Real) +
      x ^ (1 / 2 : Real) * (Q : Real) ^ 2) *
    Real.log (x * (Q : Real)) ^ 3
def VaughanMeanValueStatement : Prop :=
  Exists fun C : Real =>
    0 < C ∧ ∀ (x : Real) (Q : Nat), 2 <= x -> 1 <= Q ->
      primitivePsiMean x Q <= C * basicMeanValueMajorant x Q
def restrictedBilinearCharacterSum (a b : Nat -> Complex)
    (M N Y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if m * n <= Y then a m * b n * chi ((m * n : Nat) : ZMod q) else 0
def maximalBilinearNorm (a b : Nat -> Complex)
    (M N X : Nat) {q : Nat} (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖restrictedBilinearCharacterSum a b M N Y q chi‖
def coefficientMass (a : Nat -> Complex) (M : Nat) : Real :=
  ∑ m ∈ Icc 1 M, ‖a m‖ ^ 2
def positiveIntervalCoefficients (a : Nat -> Complex) (n : Int) : Complex :=
  a n.toNat
def positiveCharacterSum (a : Nat -> Complex) (M q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  intervalCharacterSum (positiveIntervalCoefficients a) 0 M q chi
def positiveCoefficientMass (a : Nat -> Complex) (M : Nat) : Real :=
  ∑ n ∈ Ioc (0 : Int) (M : Int), ‖positiveIntervalCoefficients a n‖ ^ 2
def bilinearCharacterProduct (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  positiveCharacterSum a M q chi * positiveCharacterSum b N q chi
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem star_stdAddChar_apply {q : Nat} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hq : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ := ZMod.stdAddChar) x)
theorem stdAddCharOrthogonality {q : Nat} [NeZero q] (x y : ZMod q) :
    (∑ a : ZMod q,
        star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) =
      if x = y then (q : Complex) else 0 := by
  have rearrange (a : ZMod q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [star_stdAddChar_apply, ← AddChar.map_add_eq_mul, rearrange]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := ZMod q) (R' := Complex) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def additiveTransform {q : Nat} [NeZero q] (f : ZMod q -> Complex)
    (a : ZMod q) : Complex :=
  ∑ x, f x * ZMod.stdAddChar (x * a)
theorem additiveParseval {q : Nat} [NeZero q] (f : ZMod q -> Complex) :
    (∑ a : ZMod q, star (additiveTransform f a) * additiveTransform f a) =
      (q : Complex) * ∑ x, star (f x) * f x := by
  classical
  unfold additiveTransform
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  have rearrange (a x y : ZMod q) :
      star (ZMod.stdAddChar (x * a)) * star (f x) *
          (f y * ZMod.stdAddChar (y * a)) =
        (star (f x) * f y) *
          (star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [stdAddCharOrthogonality]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
end BombieriVinogradov.LargeSieve
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
noncomputable local instance unitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem primitiveSum_le_all (q : Nat) (f : DirichletCharacter Complex q -> Real)
    (hf : ∀ chi, 0 <= f chi) :
    ∑ chi ∈ primitiveCharacters q, f chi <= ∑ chi, f chi := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := primitiveCharacters q) hf
theorem star_character_apply_unit {q : Nat} (chi : DirichletCharacter Complex q)
    (x : (ZMod q)ˣ) :
    star (chi (x : ZMod q)) = chi ((x : ZMod q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
theorem characterOrthogonalityOnUnits {q : Nat} [NeZero q]
    (x y : (ZMod q)ˣ) :
    (∑ chi : DirichletCharacter Complex q,
        star (chi (x : ZMod q)) * chi (y : ZMod q)) =
      if x = y then (q.totient : Complex) else 0 := by
  simp_rw [star_character_apply_unit]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex)
      x.isUnit (y : ZMod q))
theorem characterParseval {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q,
        star (unitCharacterSum a chi) * unitCharacterSum a chi) =
      (q.totient : Complex) * ∑ x, star (a x) * a x := by
  classical
  unfold unitCharacterSum
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  have rearrange (chi : DirichletCharacter Complex q) (x y : (ZMod q)ˣ) :
      star (chi (x : ZMod q)) * star (a x) *
          (a y * chi (y : ZMod q)) =
        (star (a x) * a y) *
          (star (chi (x : ZMod q)) * chi (y : ZMod q)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [characterOrthogonalityOnUnits]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
theorem characterParseval_normSq {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q, ‖unitCharacterSum a chi‖ ^ 2) =
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using
    (characterParseval a)
theorem primitiveCharacterParseval_le {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum a chi‖ ^ 2 <=
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ <= ∑ chi : DirichletCharacter Complex q,
        ‖unitCharacterSum a chi‖ ^ 2 :=
      primitiveSum_le_all q _ (fun chi => sq_nonneg ‖unitCharacterSum a chi‖)
    _ = _ := characterParseval_normSq a
end BombieriVinogradov.LargeSieve
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem dirichletCharacterEnergy {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ x : ZMod q, star (chi x) * chi x) = (q.totient : Complex) := by
  calc
    _ = ∑ x : ZMod q, (star chi * chi) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : ZMod q, (1 : DirichletCharacter Complex q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      exact ZMod.card_units_eq_totient q
theorem gaussSumShiftParseval {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q : Complex) * (q.totient : Complex) := by
  calc
    _ = ∑ a : ZMod q,
        star (additiveTransform (fun x => chi x) a) *
          additiveTransform (fun x => chi x) a := by
      simp only [additiveTransform, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : Complex) * ∑ x : ZMod q, star (chi x) * chi x :=
      additiveParseval (fun x => chi x)
    _ = _ := by rw [dirichletCharacterEnergy]
theorem gaussSumShiftEnergy_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchi]
  simp_rw [star_mul]
  have rearrange (a : ZMod q) :
      star (gaussSum chi ZMod.stdAddChar) * star (chi⁻¹ a) *
          (chi⁻¹ a * gaussSum chi ZMod.stdAddChar) =
        (star (chi⁻¹ a) * chi⁻¹ a) *
          (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
    ring
  simp_rw [rearrange]
  rw [← Finset.sum_mul]
  rw [dirichletCharacterEnergy (chi := chi⁻¹)]
theorem gaussSum_star_mul_self_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar =
      (q : Complex) := by
  have htotient : (q.totient : Complex) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ htotient
  calc
    (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) =
      ∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a) :=
      (gaussSumShiftEnergy_of_isPrimitive hchi).symm
    _ = (q : Complex) * (q.totient : Complex) := gaussSumShiftParseval chi
    _ = (q.totient : Complex) * (q : Complex) := by ring
theorem normSq_gaussSum_stdAddChar {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    Complex.normSq (gaussSum chi ZMod.stdAddChar) = (q : Real) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simpa only [RCLike.star_def] using gaussSum_star_mul_self_of_isPrimitive hchi
theorem norm_gaussSum_stdAddChar_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    ‖gaussSum chi ZMod.stdAddChar‖ ^ 2 = (q : Real) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact normSq_gaussSum_stdAddChar hchi
end BombieriVinogradov.LargeSieve
end
end

section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem schurBoundFinset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι -> ι -> Real) (hk : ∀ i ∈ s, ∀ j ∈ s, 0 <= k i j)
    (hsymm : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    {B : Real} (hrow : ∀ i ∈ s, ∑ j ∈ s, k i j <= B) (b : ι -> Real) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j <=
      B * ∑ i ∈ s, b i ^ 2 := by
  have hpoint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * (b i * b j * k i j) <= b i ^ 2 * k i j + b j ^ 2 * k i j := by
    have hab : 2 * (b i * b j) <= b i ^ 2 + b j ^ 2 := by
      nlinarith [sq_nonneg (b i - b j)]
    nlinarith [mul_le_mul_of_nonneg_right hab (hk i hi j hj)]
  have hcol (j : ι) (hj : j ∈ s) : ∑ i ∈ s, k i j <= B := by
    calc
      ∑ i ∈ s, k i j = ∑ i ∈ s, k j i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hsymm i hi j hj
      _ <= B := hrow j hj
  have hdouble :
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) <=
        2 * (B * ∑ i ∈ s, b i ^ 2) := by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s, 2 * (b i * b j * k i j) := by
        simp_rw [Finset.mul_sum]
      _ <= ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j) := by
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hpoint i hi j hj
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * k i j) := by
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ j ∈ s, b j ^ 2 * ∑ i ∈ s, k i j) := by
        congr 1
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ <= (∑ i ∈ s, b i ^ 2 * B) + (∑ j ∈ s, b j ^ 2 * B) := by
        apply add_le_add
        · exact Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg (b i))
        · exact Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hcol j hj) (sq_nonneg (b j))
      _ = 2 * (B * ∑ i ∈ s, b i ^ 2) := by
        simp_rw [← Finset.sum_mul]
        ring
  linarith
end BombieriVinogradov.LargeSieve
end

section
noncomputable section
open Complex Finset
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
theorem complexEnergyFinset_eq_gram {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ -> ι -> Complex) (b : ι -> Complex) :
    (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : Real) : Real) : Complex) =
      ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
        ∑ r ∈ sr, conj (A r i) * A r j := by
  have hterm (z : Complex) : ((‖z‖ ^ 2 : Real) : Complex) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_sum]
  simp_rw [hterm]
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro r hr
  ring
theorem complexGramSchurBoundFinset {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ -> ι -> Complex) (b : ι -> Complex)
    (k : ι -> ι -> Real)
    (hk : ∀ i ∈ si, ∀ j ∈ si, 0 <= k i j)
    (hsymm : ∀ i ∈ si, ∀ j ∈ si, k i j = k j i)
    {B : Real} (hrow : ∀ i ∈ si, ∑ j ∈ si, k i j <= B)
    (hgram : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr, conj (A r i) * A r j‖ <= k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 <=
      B * ∑ i ∈ si, ‖b i‖ ^ 2 := by
  let G : Complex := ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
    ∑ r ∈ sr, conj (A r i) * A r j
  have henergy := complexEnergyFinset_eq_gram sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : Real) : Complex) = G at henergy
  have hre : ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : Real) : Complex)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re := congrArg Complex.re henergy
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := hre
    _ <= ‖G‖ := Complex.re_le_norm G
    _ <= ∑ i ∈ si, ‖∑ j ∈ si, conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact norm_sum_le _ _
    _ <= ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact Finset.sum_le_sum fun i hi => norm_sum_le _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr, conj (A r i) * A r j‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [norm_mul, norm_conj]
    _ <= ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j := by
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hgram i hi j hj)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ <= B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      schurBoundFinset si k hk hsymm hrow (fun i => ‖b i‖)
theorem sum_comp_le_sum_of_injective {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : α -> β) (he : Function.Injective e)
    (g : β -> Real) (hg : ∀ b, 0 <= g b) :
    ∑ a, g (e a) <= ∑ b, g b := by
  have hsubset : Finset.univ.image e ⊆ (Finset.univ : Finset β) := by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a, g (e a) = ∑ b ∈ Finset.univ.image e, g b :=
      (Finset.sum_image he.injOn).symm
    _ <= ∑ b, g b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro b hb hnot
        exact hg b)
end BombieriVinogradov.LargeSieve
end
end

section
namespace BombieriVinogradov.LargeSieve
theorem ratAbsLowerBound {D : Nat} (hD : 0 < D) {z : Rat}
    (hzden : z.den <= D) (hz : Ne z 0) :
    (1 : Real) / (D : Real) <= |(z : Real)| := by
  have hnumNat : 1 <= z.num.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz))
  have hnum : (1 : Real) <= |(z.num : Real)| := by
    calc
      (1 : Real) <= (z.num.natAbs : Real) := by exact_mod_cast hnumNat
      _ = |(z.num : Real)| := by simp
  have hDReal : 0 < (D : Real) := by exact_mod_cast hD
  have hdenReal : 0 < (z.den : Real) := by exact_mod_cast z.den_pos
  have hrecip : (1 : Real) / (D : Real) <= 1 / (z.den : Real) := by
    gcongr
  calc
    (1 : Real) / (D : Real) <= 1 / (z.den : Real) := hrecip
    _ <= |(z.num : Real)| / (z.den : Real) := by gcongr
    _ = |(z : Real)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos hdenReal]
theorem ratAbsSubLowerBound {Q : Nat} (hQ : 0 < Q) {x y : Rat}
    (hx : x.den <= Q) (hy : y.den <= Q) (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= |(x : Real) - (y : Real)| := by
  let z : Rat := x - y
  have hz : Ne z 0 := sub_ne_zero.mpr hxy
  have hden : z.den <= x.den * y.den :=
    Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have hdenQ : z.den <= Q ^ 2 := by
    calc
      z.den <= x.den * y.den := hden
      _ <= Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    ratAbsLowerBound (D := Q ^ 2) (Nat.pow_pos hQ) hdenQ hz
def ratCircleDistance (x y : Rat) : Real :=
  min |(x : Real) - (y : Real)| (1 - |(x : Real) - (y : Real)|)
theorem ratCircleSeparation {Q : Nat} (hQ : 0 < Q) {x y : Rat}
    (hx0 : 0 <= x) (hx1 : x < 1) (hy0 : 0 <= y) (hy1 : y < 1)
    (hxden : x.den <= Q) (hyden : y.den <= Q) (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= ratCircleDistance x y := by
  have hlinear := ratAbsSubLowerBound hQ hxden hyden hxy
  have hsub_lt_one : |x - y| < (1 : Rat) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : Rat := 1 - |x - y|
  have hwpos : 0 < w := sub_pos.mpr hsub_lt_one
  have hwden : w.den <= Q ^ 2 := by
    have hxyden : (x - y).den <= Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul hxden hyden
    simpa [w] using hxyden
  have hcircular : (1 : Real) / (Q : Real) ^ 2 <= |(w : Real)| := by
    simpa only [Nat.cast_pow] using
      ratAbsLowerBound (D := Q ^ 2) (Nat.pow_pos hQ) hwden hwpos.ne'
  have hwcast : |(w : Real)| = 1 - |(x : Real) - (y : Real)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast hwpos
  rw [ratCircleDistance, le_min_iff]
  exact And.intro hlinear (hwcast ▸ hcircular)
end BombieriVinogradov.LargeSieve
end

section
namespace BombieriVinogradov.LargeSieve
def unitFraction {q : Nat} (a : (ZMod q)ˣ) : Rat :=
  (a.val.val : Rat) / (q : Rat)
theorem unitFraction_coprime {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    Nat.Coprime a.val.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
theorem unitFraction_den {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).den = q := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  have hden : ((unitFraction a).den : Int) = (q : Int) := by
    simpa [unitFraction] using Rat.den_div_eq_of_coprime hqInt hcInt
  exact Int.ofNat_inj.mp hden
theorem unitFraction_num {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).num = (a.val.val : Int) := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  simpa [unitFraction] using Rat.num_div_eq_of_coprime hqInt hcInt
abbrev FareyIndex (Q : Nat) :=
  Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ
def fareyValue {Q : Nat} (i : FareyIndex Q) : Rat :=
  unitFraction i.2
theorem fareyValue_den {Q : Nat} (i : FareyIndex Q) :
    (fareyValue i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  exact unitFraction_den i.2
theorem fareyValue_nonneg {Q : Nat} (i : FareyIndex Q) :
    0 <= fareyValue i := by
  unfold fareyValue unitFraction
  positivity
theorem fareyValue_lt_one {Q : Nat} (i : FareyIndex Q) :
    fareyValue i < 1 := by
  let _ : NeZero i.1.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  unfold fareyValue unitFraction
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
theorem fareyValue_injective (Q : Nat) :
    Function.Injective (fareyValue (Q := Q)) := by
  intro x y hxy
  have hxpos : 0 < x.1.1 := (Finset.mem_Icc.mp x.1.2).1
  have hypos : 0 < y.1.1 := (Finset.mem_Icc.mp y.1.2).1
  let _ : NeZero x.1.1 := ⟨hxpos.ne'⟩
  let _ : NeZero y.1.1 := ⟨hypos.ne'⟩
  have hq : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (fareyValue x).den := (fareyValue_den x).symm
      _ = (fareyValue y).den := congrArg Rat.den hxy
      _ = y.1.1 := fareyValue_den y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at hq
          have hqr : q = r := Subtype.ext hq
          subst r
          have hnum : (a.val.val : Int) = (b.val.val : Int) := by
            calc
              (a.val.val : Int) = (unitFraction a).num := (unitFraction_num a).symm
              _ = (unitFraction b).num := congrArg Rat.num hxy
              _ = (b.val.val : Int) := unitFraction_num b
          have habNat : a.val.val = b.val.val := Int.ofNat_inj.mp hnum
          have habZMod : a.val = b.val := ZMod.val_injective q.1 habNat
          have hab : a = b := Units.ext habZMod
          subst b
          rfl
theorem fareyValue_circle_separation {Q : Nat} (hQ : 0 < Q)
    {x y : FareyIndex Q} (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= ratCircleDistance (fareyValue x) (fareyValue y) := by
  apply ratCircleSeparation hQ
  · exact fareyValue_nonneg x
  · exact fareyValue_lt_one x
  · exact fareyValue_nonneg y
  · exact fareyValue_lt_one y
  · rw [fareyValue_den]
    exact (Finset.mem_Icc.mp x.1.2).2
  · rw [fareyValue_den]
    exact (Finset.mem_Icc.mp y.1.2).2
  · intro hvalue
    exact hxy (fareyValue_injective Q hvalue)
end BombieriVinogradov.LargeSieve
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
def additivePhase (x : Real) : Complex :=
  circleMap 0 1 (2 * Real.pi * x)
@[simp]
theorem norm_additivePhase (x : Real) : ‖additivePhase x‖ = 1 := by
  simp [additivePhase]
@[simp]
theorem additivePhase_zero : additivePhase 0 = 1 := by
  simp [additivePhase, circleMap_zero]
theorem additivePhase_add (x y : Real) :
    additivePhase (x + y) = additivePhase x * additivePhase y := by
  simpa [additivePhase, mul_add] using
    (circleMap_zero_mul 1 1 (2 * Real.pi * x) (2 * Real.pi * y)).symm
theorem additivePhase_nat_mul (n : Nat) (x : Real) :
    additivePhase ((n : Real) * x) = additivePhase x ^ n := by
  rw [additivePhase, additivePhase, circleMap_zero, circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
theorem additivePhase_one : additivePhase 1 = 1 := by
  simp [additivePhase, circleMap_zero, Complex.exp_two_pi_mul_I]
@[simp]
theorem additivePhase_nat (n : Nat) : additivePhase (n : Real) = 1 := by
  calc
    additivePhase (n : Real) = additivePhase ((n : Real) * 1) := by simp
    _ = additivePhase 1 ^ n := additivePhase_nat_mul n 1
    _ = 1 := by simp
@[simp]
theorem conj_additivePhase (x : Real) :
    conj (additivePhase x) = additivePhase (-x) := by
  rw [additivePhase, additivePhase, conj_circleMap_zero]
  congr 2
  ring
def phaseSum (N : Nat) (x : Real) : Complex :=
  ∑ j ∈ range N, additivePhase ((j : Real) * x)
theorem conj_phaseSum (N : Nat) (x : Real) :
    conj (phaseSum N x) = phaseSum N (-x) := by
  simp [phaseSum, conj_additivePhase]
theorem phaseSum_one_sub (N : Nat) (x : Real) :
    phaseSum N (1 - x) = conj (phaseSum N x) := by
  rw [phaseSum, phaseSum]
  simp_rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    additivePhase ((j : Real) * (1 - x)) =
        additivePhase ((j : Real) + (-((j : Real) * x))) := by
      congr 1
      ring
    _ = additivePhase (j : Real) * additivePhase (-((j : Real) * x)) :=
      additivePhase_add _ _
    _ = 1 * conj (additivePhase ((j : Real) * x)) := by
      rw [additivePhase_nat, conj_additivePhase]
    _ = conj (additivePhase ((j : Real) * x)) := one_mul _
@[simp]
theorem norm_phaseSum_neg (N : Nat) (x : Real) :
    ‖phaseSum N (-x)‖ = ‖phaseSum N x‖ := by
  rw [← conj_phaseSum]
  exact norm_conj _
@[simp]
theorem norm_phaseSum_one_sub (N : Nat) (x : Real) :
    ‖phaseSum N (1 - x)‖ = ‖phaseSum N x‖ := by
  rw [phaseSum_one_sub]
  exact norm_conj _
@[simp]
theorem norm_phaseSum_abs (N : Nat) (x : Real) :
    ‖phaseSum N |x|‖ = ‖phaseSum N x‖ := by
  by_cases hx : 0 <= x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx), norm_phaseSum_neg]
def phaseDistance (x : Real) : Real := min |x| (1 - |x|)
theorem phaseDistance_pos {x : Real} (hx0 : Ne x 0) (hx1 : |x| < 1) :
    0 < phaseDistance x := by
  rw [phaseDistance, lt_min_iff]
  exact And.intro (abs_pos.mpr hx0) (sub_pos.mpr hx1)
def fejerKernel (N : Nat) (x : Real) : Real :=
  (2 / (N : Real)) * ‖phaseSum N x‖ ^ 2
@[simp]
theorem fejerKernel_neg (N : Nat) (x : Real) :
    fejerKernel N (-x) = fejerKernel N x := by
  unfold fejerKernel
  rw [norm_phaseSum_neg]
theorem fejerKernel_nonneg (N : Nat) (x : Real) :
    0 <= fejerKernel N x := by
  unfold fejerKernel
  positivity
@[simp]
theorem fejerKernel_zero (x : Real) : fejerKernel 0 x = 0 := by
  simp [fejerKernel]
theorem norm_phaseSum_le (N : Nat) (x : Real) :
    ‖phaseSum N x‖ <= N := by
  calc
    ‖phaseSum N x‖ <= ∑ j ∈ range N, ‖additivePhase ((j : Real) * x)‖ :=
      norm_sum_le _ _
    _ = N := by simp
theorem fejerKernel_le (N : Nat) (x : Real) :
    fejerKernel N x <= 2 * N := by
  by_cases hN : N = 0
  · simp [hN]
  have hNpos : (0 : Real) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hsq : ‖phaseSum N x‖ ^ 2 <= (N : Real) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_phaseSum_le N x) 2
  calc
    fejerKernel N x <= (2 / (N : Real)) * (N : Real) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * N := by field_simp
theorem phaseSum_eq_geom (N : Nat) (x : Real) :
    phaseSum N x = ∑ j ∈ range N, additivePhase x ^ j := by
  apply Finset.sum_congr rfl
  intro j hj
  exact additivePhase_nat_mul j x
theorem phaseSum_mul_sub_one (N : Nat) (x : Real) :
    phaseSum N x * (additivePhase x - 1) = additivePhase x ^ N - 1 := by
  rw [phaseSum_eq_geom]
  exact geom_sum_mul (additivePhase x) N
theorem norm_additivePhase_sub_one_lower {x : Real}
    (hx0 : 0 <= x) (hx : x <= 1 / 2) :
    4 * x <= ‖additivePhase x - 1‖ := by
  have hpix0 : 0 <= Real.pi * x := mul_nonneg Real.pi_pos.le hx0
  have hpix : |Real.pi * x| <= Real.pi / 2 := by
    rw [abs_of_nonneg hpix0]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hpix
  rw [abs_of_nonneg hpix0] at hsin
  rw [additivePhase, circleMap_zero]
  norm_num
  have harg : (2 : Complex) * Real.pi * x * I =
      I * ((2 * Real.pi * x : Real) : Complex) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 2)]
  have hcancel : 2 / Real.pi * (Real.pi * x) = 2 * x := by
    field_simp [Real.pi_ne_zero]
  nlinarith [Real.pi_pos]
theorem norm_phaseSum_le_inv {N : Nat} {x : Real}
    (hx0 : 0 < x) (hx : x <= 1 / 2) :
    ‖phaseSum N x‖ <= 1 / (2 * x) := by
  have hden := norm_additivePhase_sub_one_lower hx0.le hx
  have hgeom := congrArg norm (phaseSum_mul_sub_one N x)
  rw [norm_mul] at hgeom
  have hright : ‖additivePhase x ^ N - 1‖ <= 2 := by
    calc
      ‖additivePhase x ^ N - 1‖ <=
          ‖additivePhase x ^ N‖ + ‖(1 : Complex)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_additivePhase]
  have hprod : ‖phaseSum N x‖ * ‖additivePhase x - 1‖ <= 2 := by
    rw [hgeom]
    exact hright
  have hscaled : ‖phaseSum N x‖ * (4 * x) <= 2 := by
    calc
      ‖phaseSum N x‖ * (4 * x) <=
          ‖phaseSum N x‖ * ‖additivePhase x - 1‖ :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ <= 2 := hprod
  have htwo : ‖phaseSum N x‖ * (2 * x) <= 1 := by
    nlinarith [norm_nonneg (phaseSum N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) hx0)).2 htwo
theorem norm_phaseSum_le_phaseDistance {N : Nat} {x : Real}
    (hx0 : Ne x 0) (hx1 : |x| < 1) :
    ‖phaseSum N x‖ <= 1 / (2 * phaseDistance x) := by
  have habs0 : 0 < |x| := abs_pos.mpr hx0
  by_cases hhalf : |x| <= 1 / 2
  · have hmin : min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖phaseSum N x‖ = ‖phaseSum N |x|‖ := (norm_phaseSum_abs N x).symm
      _ <= 1 / (2 * |x|) := norm_phaseSum_le_inv habs0 hhalf
      _ = 1 / (2 * phaseDistance x) := by rw [phaseDistance, hmin]
  · have hhalf' : 1 - |x| <= 1 / 2 := by linarith
    have hcomp0 : 0 < 1 - |x| := sub_pos.mpr hx1
    have hmin : min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖phaseSum N x‖ = ‖phaseSum N |x|‖ := (norm_phaseSum_abs N x).symm
      _ = ‖phaseSum N (1 - |x|)‖ := (norm_phaseSum_one_sub N |x|).symm
      _ <= 1 / (2 * (1 - |x|)) := norm_phaseSum_le_inv hcomp0 hhalf'
      _ = 1 / (2 * phaseDistance x) := by rw [phaseDistance, hmin]
theorem fejerKernel_le_inv_phaseDistance {N : Nat} (hN : 0 < N)
    {x : Real} (hx0 : Ne x 0) (hx1 : |x| < 1) :
    fejerKernel N x <= 1 / (2 * (N : Real) * phaseDistance x ^ 2) := by
  have hdist := phaseDistance_pos hx0 hx1
  have hnorm := norm_phaseSum_le_phaseDistance (N := N) hx0 hx1
  have hsq : ‖phaseSum N x‖ ^ 2 <= (1 / (2 * phaseDistance x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  unfold fejerKernel
  calc
    2 / (N : Real) * ‖phaseSum N x‖ ^ 2 <=
        2 / (N : Real) * (1 / (2 * phaseDistance x)) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (2 * (N : Real) * phaseDistance x ^ 2) := by
      field_simp [Nat.ne_of_gt hN, ne_of_gt hdist]
theorem phaseDistance_rat_sub (x y : Rat) :
    phaseDistance ((x : Real) - (y : Real)) = ratCircleDistance x y := rfl
theorem fejerKernel_rat_sub_le {N : Nat} (hN : 0 < N)
    {x y : Rat} (hx0 : 0 <= x) (hx1 : x < 1)
    (hy0 : 0 <= y) (hy1 : y < 1) (hxy : Ne x y) :
    fejerKernel N ((x : Real) - (y : Real)) <=
      1 / (2 * (N : Real) * ratCircleDistance x y ^ 2) := by
  have hx0' : (0 : Real) <= x := by exact_mod_cast hx0
  have hx1' : (x : Real) < 1 := by exact_mod_cast hx1
  have hy0' : (0 : Real) <= y := by exact_mod_cast hy0
  have hy1' : (y : Real) < 1 := by exact_mod_cast hy1
  have hcast : Ne (x : Real) (y : Real) := by exact_mod_cast hxy
  have hsub : Ne ((x : Real) - (y : Real)) 0 := sub_ne_zero.mpr hcast
  have habs : |(x : Real) - (y : Real)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [phaseDistance_rat_sub] using
    fejerKernel_le_inv_phaseDistance hN hsub habs
end BombieriVinogradov.LargeSieve
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def packingBin (delta x : Real) : Nat := Nat.floor (x / delta)
theorem abs_sub_lt_of_packingBin_eq {delta x y : Real} (hdelta : 0 < delta)
    (hx : 0 <= x) (hy : 0 <= y)
    (hbin : packingBin delta x = packingBin delta y) :
    |x - y| < delta := by
  have hxq0 : 0 <= x / delta := div_nonneg hx hdelta.le
  have hyq0 : 0 <= y / delta := div_nonneg hy hdelta.le
  have hxlo : ((packingBin delta x : Nat) : Real) <= x / delta :=
    Nat.floor_le hxq0
  have hxhi : x / delta < (packingBin delta x : Nat) + 1 :=
    Nat.lt_floor_add_one _
  have hylo : ((packingBin delta y : Nat) : Real) <= y / delta :=
    Nat.floor_le hyq0
  have hyhi : y / delta < (packingBin delta y : Nat) + 1 :=
    Nat.lt_floor_add_one _
  have hxyq : x / delta - y / delta < 1 := by
    rw [hbin] at hxhi
    linarith
  have hyxq : y / delta - x / delta < 1 := by
    rw [hbin] at hxlo
    linarith
  have hxy : x - y < delta := by
    rw [← sub_div] at hxyq
    exact (div_lt_one hdelta).mp hxyq
  have hyx : y - x < delta := by
    rw [← sub_div] at hyxq
    exact (div_lt_one hdelta).mp hyxq
  rw [abs_lt]
  exact And.intro (by linarith) hxy
def fejerRankMajorant (N : Nat) (delta : Real) (k : Nat) : Real :=
  if k = 0 then 0
  else min (2 * (N : Real))
    (1 / (2 * (N : Real) * ((k : Real) * delta) ^ 2))
theorem fejerRankMajorant_nonneg {N : Nat} (hN : 0 < N)
    {delta : Real} (hdelta : 0 < delta) (k : Nat) :
    0 <= fejerRankMajorant N delta k := by
  rw [fejerRankMajorant]
  split_ifs
  · exact le_rfl
  · rw [le_min_iff]
    exact And.intro (by positivity) (by positivity)
theorem fejerRankMajorant_le_diagonal (N : Nat) (delta : Real) (k : Nat) :
    fejerRankMajorant N delta k <= 2 * (N : Real) := by
  rw [fejerRankMajorant]
  split_ifs
  · positivity
  · exact min_le_left _ _
theorem fejerRankMajorant_le_inv {N k : Nat} (hN : 0 < N) (hk : Ne k 0)
    {delta : Real} (hdelta : 0 < delta) :
    fejerRankMajorant N delta k <=
      (1 / (2 * (N : Real) * delta ^ 2)) * (((k : Real) ^ 2)⁻¹) := by
  rw [fejerRankMajorant, if_neg hk]
  calc
    min (2 * (N : Real))
        (1 / (2 * (N : Real) * ((k : Real) * delta) ^ 2)) <=
      1 / (2 * (N : Real) * ((k : Real) * delta) ^ 2) := min_le_right _ _
    _ = (1 / (2 * (N : Real) * delta ^ 2)) * (((k : Real) ^ 2)⁻¹) := by
      field_simp [Nat.ne_of_gt hN, hk, ne_of_gt hdelta]
theorem sum_fejerRankMajorant_le {N : Nat} (hN : 0 < N)
    {delta : Real} (hdelta : 0 < delta) (K : Nat) :
    ∑ k ∈ range K, fejerRankMajorant N delta k <=
      4 * (N : Real) + 5 / (2 * delta) := by
  let a : Real := 1 / ((N : Real) * delta)
  let A : Nat := Nat.ceil a
  have ha0 : 0 < a := by simp [a]; positivity
  have hAone : 1 <= A := Nat.one_le_ceil_iff.mpr ha0
  have hAne : Ne A 0 := Nat.ne_of_gt (Nat.zero_lt_one.trans_le hAone)
  have hApos : (0 : Real) < A := by exact_mod_cast hAone
  have hAle : a <= (A : Real) := Nat.le_ceil a
  have hAlt : (A : Real) < a + 1 := Nat.ceil_lt_add_one ha0.le
  let head : Finset Nat := (range K).filter fun k => k <= A
  let tail : Finset Nat := (range K).filter fun k => ¬k <= A
  have hhead_subset : head ⊆ range (A + 1) := by
    intro k hk
    simp only [head, mem_filter] at hk
    exact mem_range.mpr (Nat.lt_succ_iff.mpr hk.2)
  have hhead_card : (head.card : Real) <= A + 1 := by
    have hcardNat : head.card <= A + 1 := by
      simpa using Finset.card_le_card hhead_subset
    exact_mod_cast hcardNat
  have hhead : ∑ k ∈ head, fejerRankMajorant N delta k <=
      2 * (N : Real) * (A + 1) := by
    calc
      ∑ k ∈ head, fejerRankMajorant N delta k <=
          ∑ k ∈ head, 2 * (N : Real) :=
        Finset.sum_le_sum fun k hk => fejerRankMajorant_le_diagonal N delta k
      _ = head.card * (2 * (N : Real)) := by simp
      _ <= 2 * (N : Real) * (A + 1) := by
        nlinarith
  have hhead_final : ∑ k ∈ head, fejerRankMajorant N delta k <=
      4 * (N : Real) + 2 / delta := by
    apply hhead.trans
    have hAone' : (A : Real) + 1 <= a + 2 := by linarith
    calc
      2 * (N : Real) * ((A : Real) + 1) <=
          2 * (N : Real) * (a + 2) := by gcongr
      _ = 4 * (N : Real) + 2 / delta := by
        dsimp [a]
        field_simp [Nat.ne_of_gt hN, ne_of_gt hdelta]
        ring
  have htail_subset : tail ⊆ Ioc A (max A K) := by
    intro k hk
    simp only [tail, mem_filter, mem_range] at hk
    exact mem_Ioc.mpr ⟨Nat.lt_of_not_ge hk.2, (Nat.le_of_lt hk.1).trans (le_max_right _ _)⟩
  have htail_inv : ∑ k ∈ tail, (((k : Real) ^ 2)⁻¹) <= ((A : Real)⁻¹) := by
    calc
      ∑ k ∈ tail, (((k : Real) ^ 2)⁻¹) <=
          ∑ k ∈ Ioc A (max A K), (((k : Real) ^ 2)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg htail_subset (by
          intro k hk hnot
          positivity)
      _ <= (A : Real)⁻¹ - (((max A K : Nat) : Real)⁻¹) :=
        sum_Ioc_inv_sq_le_sub hAne (le_max_left _ _)
      _ <= (A : Real)⁻¹ := by
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have htail : ∑ k ∈ tail, fejerRankMajorant N delta k <=
      (1 / (2 * (N : Real) * delta ^ 2)) * ((A : Real)⁻¹) := by
    calc
      ∑ k ∈ tail, fejerRankMajorant N delta k <=
          ∑ k ∈ tail,
            (1 / (2 * (N : Real) * delta ^ 2)) * (((k : Real) ^ 2)⁻¹) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkA : A < k := by
          simp only [tail, mem_filter] at hk
          exact Nat.lt_of_not_ge hk.2
        have hk0 : Ne k 0 := by omega
        exact fejerRankMajorant_le_inv hN hk0 hdelta
      _ = (1 / (2 * (N : Real) * delta ^ 2)) *
          ∑ k ∈ tail, (((k : Real) ^ 2)⁻¹) := by rw [Finset.mul_sum]
      _ <= (1 / (2 * (N : Real) * delta ^ 2)) * ((A : Real)⁻¹) := by
        gcongr
  have hAinv : ((A : Real)⁻¹) <= (N : Real) * delta := by
    apply (inv_le_iff_one_le_mul₀ hApos).2
    have hmul := mul_le_mul_of_nonneg_left hAle
      (mul_nonneg (Nat.cast_nonneg N) hdelta.le)
    have hcancel : (N : Real) * delta * a = 1 := by
      dsimp [a]
      field_simp [Nat.ne_of_gt hN, ne_of_gt hdelta]
    nlinarith
  have htail_final : ∑ k ∈ tail, fejerRankMajorant N delta k <=
      1 / (2 * delta) := by
    apply htail.trans
    calc
      (1 / (2 * (N : Real) * delta ^ 2)) * ((A : Real)⁻¹) <=
          (1 / (2 * (N : Real) * delta ^ 2)) * ((N : Real) * delta) := by
        gcongr
      _ = 1 / (2 * delta) := by
        field_simp [Nat.ne_of_gt hN, ne_of_gt hdelta]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (range K) (fun k => k <= A) (fejerRankMajorant N delta)
  change (∑ k ∈ head, fejerRankMajorant N delta k) +
      (∑ k ∈ tail, fejerRankMajorant N delta k) =
        ∑ k ∈ range K, fejerRankMajorant N delta k at hsplit
  calc
    ∑ k ∈ range K, fejerRankMajorant N delta k =
        (∑ k ∈ head, fejerRankMajorant N delta k) +
          (∑ k ∈ tail, fejerRankMajorant N delta k) := hsplit.symm
    _ <= (4 * (N : Real) + 2 / delta) + 1 / (2 * delta) :=
      add_le_add hhead_final htail_final
    _ = 4 * (N : Real) + 5 / (2 * delta) := by ring
theorem sum_le_sum_range_of_injective {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (e : ι -> Nat) (K : Nat)
    (he : ∀ i ∈ s, e i < K) (hinj : Set.InjOn e (s : Set ι))
    (g : Nat -> Real) (hg : ∀ k, 0 <= g k)
    (w : ι -> Real) (hw : ∀ i ∈ s, w i <= g (e i)) :
    ∑ i ∈ s, w i <= ∑ k ∈ range K, g k := by
  have hsubset : s.image e ⊆ range K := by
    intro k hk
    rw [mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    exact mem_range.mpr (he i hi)
  calc
    ∑ i ∈ s, w i <= ∑ i ∈ s, g (e i) :=
      Finset.sum_le_sum fun i hi => hw i hi
    _ = ∑ k ∈ s.image e, g k := (Finset.sum_image hinj).symm
    _ <= ∑ k ∈ range K, g k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro k hk hnot
        exact hg k)
theorem packedFejerSum {ι : Type*} [DecidableEq ι]
    {N : Nat} (hN : 0 < N) {delta : Real} (hdelta : 0 < delta)
    (s : Finset ι) (d : ι -> Real)
    (hd0 : ∀ i ∈ s, delta <= d i) (hd1 : ∀ i ∈ s, d i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, Ne i j -> delta <= |d i - d j|)
    (w : ι -> Real)
    (hw : ∀ i ∈ s, w i <=
      min (2 * (N : Real)) (1 / (2 * (N : Real) * d i ^ 2))) :
    ∑ i ∈ s, w i <= 4 * (N : Real) + 5 / (2 * delta) := by
  let e : ι -> Nat := fun i => packingBin delta (d i)
  let K : Nat := Nat.ceil (1 / delta)
  have hdnonneg : ∀ i ∈ s, 0 <= d i := by
    intro i hi
    exact hdelta.le.trans (hd0 i hi)
  have heinj : Set.InjOn e (s : Set ι) := by
    intro i hi j hj heq
    by_contra hij
    have hlt := abs_sub_lt_of_packingBin_eq hdelta
      (hdnonneg i hi) (hdnonneg j hj) heq
    exact (not_lt_of_ge (hsep i hi j hj hij)) hlt
  have heK : ∀ i ∈ s, e i < K := by
    intro i hi
    apply Nat.floor_lt_ceil_of_lt_of_pos
    · exact (div_lt_div_iff_of_pos_right hdelta).2 (hd1 i hi)
    · positivity
  have hweight : ∀ i ∈ s, w i <= fejerRankMajorant N delta (e i) := by
    intro i hi
    have hquot : ((1 : Nat) : Real) <= d i / delta :=
      (le_div_iff₀ hdelta).2 (by simpa using hd0 i hi)
    have heone : 1 <= e i := Nat.le_floor hquot
    have he0 : Ne (e i) 0 := Nat.ne_of_gt (Nat.zero_lt_one.trans_le heone)
    have hfloor : ((e i : Nat) : Real) <= d i / delta :=
      Nat.floor_le (div_nonneg (hdnonneg i hi) hdelta.le)
    have helower : (e i : Real) * delta <= d i := by
      have hmul := mul_le_mul_of_nonneg_right hfloor hdelta.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hdelta)] at hmul
    apply (hw i hi).trans
    rw [fejerRankMajorant, if_neg he0]
    apply min_le_min le_rfl
    apply one_div_le_one_div_of_le
    · positivity
    · have hesq : ((e i : Real) * delta) ^ 2 <= d i ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) helower 2
      nlinarith [show (0 : Real) < N by exact_mod_cast hN]
  calc
    ∑ i ∈ s, w i <= ∑ k ∈ range K, fejerRankMajorant N delta k :=
      sum_le_sum_range_of_injective s e K heK heinj
        (fejerRankMajorant N delta)
        (fejerRankMajorant_nonneg hN hdelta) w hweight
    _ <= 4 * (N : Real) + 5 / (2 * delta) :=
      sum_fejerRankMajorant_le hN hdelta K
end BombieriVinogradov.LargeSieve
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem fareyFejerSubsum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) (s : Finset (FareyIndex Q)) (d : FareyIndex Q -> Real)
    (hdist : ∀ y ∈ s, ratCircleDistance (fareyValue x) (fareyValue y) = d y)
    (hdlt : ∀ y ∈ s, d y < 1)
    (hdiff : ∀ y ∈ s, ∀ z ∈ s,
      |d y - d z| = |(fareyValue y : Real) - (fareyValue z : Real)|)
    (hne : ∀ y ∈ s, Ne x y) :
    ∑ y ∈ s,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  let delta : Real := (1 : Real) / (Q : Real) ^ 2
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  apply packedFejerSum hN hdelta s d
  · intro y hy
    rw [← hdist y hy]
    exact fareyValue_circle_separation hQ (hne y hy)
  · exact hdlt
  · intro y hy z hz hyz
    calc
      delta <= ratCircleDistance (fareyValue y) (fareyValue z) :=
        fareyValue_circle_separation hQ hyz
      _ <= |(fareyValue y : Real) - (fareyValue z : Real)| := by
        exact min_le_left _ _
      _ = |d y - d z| := (hdiff y hy z hz).symm
  · intro y hy
    rw [le_min_iff]
    constructor
    · exact fejerKernel_le N _
    · have hvalue : Ne (fareyValue x) (fareyValue y) := by
        intro hxy
        exact hne y hy (fareyValue_injective Q hxy)
      have hinv := fejerKernel_rat_sub_le hN
          (fareyValue_nonneg x) (fareyValue_lt_one x)
          (fareyValue_nonneg y) (fareyValue_lt_one y) hvalue
      rwa [hdist y hy] at hinv
def fareyIndices (Q : Nat) : Finset (FareyIndex Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    letI : Fintype (ZMod q.1)ˣ := Fintype.ofFinite _
    exact Finset.univ
@[simp]
theorem mem_fareyIndices {Q : Nat} (x : FareyIndex Q) : x ∈ fareyIndices Q := by
  rcases x with ⟨q, a⟩
  simp [fareyIndices]
def fareyRightNear {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue x : Real) < (fareyValue y : Real) ∧
      (fareyValue y : Real) - (fareyValue x : Real) <= 1 / 2
def fareyRightFar {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue x : Real) < (fareyValue y : Real) ∧
      1 / 2 < (fareyValue y : Real) - (fareyValue x : Real)
def fareyLeftNear {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue y : Real) < (fareyValue x : Real) ∧
      (fareyValue x : Real) - (fareyValue y : Real) <= 1 / 2
def fareyLeftFar {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue y : Real) < (fareyValue x : Real) ∧
      1 / 2 < (fareyValue x : Real) - (fareyValue y : Real)
theorem fareyRightNear_disjoint_rightFar {Q : Nat} (x : FareyIndex Q) :
    Disjoint (fareyRightNear x) (fareyRightFar x) := by
  rw [Finset.disjoint_left]
  intro y hyNear hyFar
  simp only [fareyRightNear, fareyRightFar, mem_filter] at hyNear hyFar
  linarith [hyNear.2.2, hyFar.2.2]
theorem fareyLeftNear_disjoint_leftFar {Q : Nat} (x : FareyIndex Q) :
    Disjoint (fareyLeftNear x) (fareyLeftFar x) := by
  rw [Finset.disjoint_left]
  intro y hyNear hyFar
  simp only [fareyLeftNear, fareyLeftFar, mem_filter] at hyNear hyFar
  linarith [hyNear.2.2, hyFar.2.2]
theorem fareyRight_disjoint_left {Q : Nat} (x : FareyIndex Q) :
    Disjoint (fareyRightNear x ∪ fareyRightFar x)
      (fareyLeftNear x ∪ fareyLeftFar x) := by
  rw [Finset.disjoint_left]
  intro y hyRight hyLeft
  simp only [mem_union] at hyRight hyLeft
  rcases hyRight with hyNear | hyFar
  · rcases hyLeft with hzNear | hzFar
    · simp only [fareyRightNear, fareyLeftNear, mem_filter] at hyNear hzNear
      linarith [hyNear.2.1, hzNear.2.1]
    · simp only [fareyRightNear, fareyLeftFar, mem_filter] at hyNear hzFar
      linarith [hyNear.2.1, hzFar.2.1]
  · rcases hyLeft with hzNear | hzFar
    · simp only [fareyRightFar, fareyLeftNear, mem_filter] at hyFar hzNear
      linarith [hyFar.2.1, hzNear.2.1]
    · simp only [fareyRightFar, fareyLeftFar, mem_filter] at hyFar hzFar
      linarith [hyFar.2.1, hzFar.2.1]
theorem fareyOffdiag_partition {Q : Nat} (x : FareyIndex Q) :
    (fareyIndices Q).erase x =
      (fareyRightNear x ∪ fareyRightFar x) ∪
        (fareyLeftNear x ∪ fareyLeftFar x) := by
  ext y
  simp only [mem_erase, mem_fareyIndices, and_true, mem_union,
    fareyRightNear, fareyRightFar, fareyLeftNear, fareyLeftFar, mem_filter]
  constructor
  · intro hy
    have hvalue : Ne (fareyValue y : Real) (fareyValue x : Real) := by
      intro hxy
      have hrat : fareyValue y = fareyValue x := by exact_mod_cast hxy
      exact hy (fareyValue_injective Q hrat)
    rcases lt_or_gt_of_ne hvalue with hyx | hxy
    · by_cases hhalf : (fareyValue x : Real) - (fareyValue y : Real) <= 1 / 2
      · exact Or.inr (Or.inl ⟨trivial, hyx, hhalf⟩)
      · exact Or.inr (Or.inr ⟨trivial, hyx, lt_of_not_ge hhalf⟩)
    · by_cases hhalf : (fareyValue y : Real) - (fareyValue x : Real) <= 1 / 2
      · exact Or.inl (Or.inl ⟨trivial, hxy, hhalf⟩)
      · exact Or.inl (Or.inr ⟨trivial, hxy, lt_of_not_ge hhalf⟩)
  · intro hy
    rcases hy with (⟨_, hxy, _⟩ | ⟨_, hxy, _⟩) |
      (⟨_, hyx, _⟩ | ⟨_, hyx, _⟩)
    · exact fun heq => by subst y; exact lt_irrefl _ hxy
    · exact fun heq => by subst y; exact lt_irrefl _ hxy
    · exact fun heq => by subst y; exact lt_irrefl _ hyx
    · exact fun heq => by subst y; exact lt_irrefl _ hyx
theorem fareyRightNear_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyRightNear x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyRightNear x)
    (fun y => (fareyValue y : Real) - (fareyValue x : Real))
  · intro y hy
    simp only [fareyRightNear, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue y : Real) - (fareyValue x : Real) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy.2.1)), neg_sub]
    rw [habs, min_eq_left]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyRightNear, mem_filter] at hy
    have hx0 : (0 : Real) <= fareyValue x := by
      exact_mod_cast fareyValue_nonneg x
    have hy1 : (fareyValue y : Real) < 1 := by
      exact_mod_cast fareyValue_lt_one y
    linarith
  · intro y hy z hz
    congr 1
    ring
  · intro y hy hxy
    subst y
    simp only [fareyRightNear, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyRightFar_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyRightFar x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyRightFar x)
    (fun y => 1 - ((fareyValue y : Real) - (fareyValue x : Real)))
  · intro y hy
    simp only [fareyRightFar, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue y : Real) - (fareyValue x : Real) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy.2.1)), neg_sub]
    rw [habs, min_eq_right]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyRightFar, mem_filter] at hy
    linarith [hy.2.1]
  · intro y hy z hz
    rw [show
      (1 - ((fareyValue y : Real) - (fareyValue x : Real))) -
          (1 - ((fareyValue z : Real) - (fareyValue x : Real))) =
        -((fareyValue y : Real) - (fareyValue z : Real)) by ring, abs_neg]
  · intro y hy hxy
    subst y
    simp only [fareyRightFar, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyLeftNear_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyLeftNear x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyLeftNear x)
    (fun y => (fareyValue x : Real) - (fareyValue y : Real))
  · intro y hy
    simp only [fareyLeftNear, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue x : Real) - (fareyValue y : Real) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.2.1))]
    rw [habs, min_eq_left]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyLeftNear, mem_filter] at hy
    have hx1 : (fareyValue x : Real) < 1 := by
      exact_mod_cast fareyValue_lt_one x
    have hy0 : (0 : Real) <= fareyValue y := by
      exact_mod_cast fareyValue_nonneg y
    linarith
  · intro y hy z hz
    rw [show
      ((fareyValue x : Real) - (fareyValue y : Real)) -
          ((fareyValue x : Real) - (fareyValue z : Real)) =
        -((fareyValue y : Real) - (fareyValue z : Real)) by ring, abs_neg]
  · intro y hy hxy
    subst y
    simp only [fareyLeftNear, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyLeftFar_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyLeftFar x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyLeftFar x)
    (fun y => 1 - ((fareyValue x : Real) - (fareyValue y : Real)))
  · intro y hy
    simp only [fareyLeftFar, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue x : Real) - (fareyValue y : Real) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.2.1))]
    rw [habs, min_eq_right]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyLeftFar, mem_filter] at hy
    linarith [hy.2.1]
  · intro y hy z hz
    congr 1
    ring
  · intro y hy hxy
    subst y
    simp only [fareyLeftFar, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyFejerRowSum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyIndices Q,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      18 * ((N : Real) + (Q : Real) ^ 2) := by
  let f : FareyIndex Q -> Real := fun y =>
    fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real))
  let B : Real := 4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2))
  have hpartition : ∑ y ∈ (fareyIndices Q).erase x, f y =
      (∑ y ∈ fareyRightNear x, f y) + (∑ y ∈ fareyRightFar x, f y) +
        ((∑ y ∈ fareyLeftNear x, f y) + (∑ y ∈ fareyLeftFar x, f y)) := by
    rw [fareyOffdiag_partition]
    rw [Finset.sum_union (fareyRight_disjoint_left x)]
    rw [Finset.sum_union (fareyRightNear_disjoint_rightFar x)]
    rw [Finset.sum_union (fareyLeftNear_disjoint_leftFar x)]
  have hrightNear : ∑ y ∈ fareyRightNear x, f y <= B := by
    exact fareyRightNear_sum hQ hN x
  have hrightFar : ∑ y ∈ fareyRightFar x, f y <= B := by
    exact fareyRightFar_sum hQ hN x
  have hleftNear : ∑ y ∈ fareyLeftNear x, f y <= B := by
    exact fareyLeftNear_sum hQ hN x
  have hleftFar : ∑ y ∈ fareyLeftFar x, f y <= B := by
    exact fareyLeftFar_sum hQ hN x
  have hoffdiag : ∑ y ∈ (fareyIndices Q).erase x, f y <= 4 * B := by
    rw [hpartition]
    linarith
  have hdiag : f x <= 2 * (N : Real) := by
    simpa [f] using fejerKernel_le N 0
  have htotal := add_le_add hoffdiag hdiag
  have hdecomp := Finset.sum_erase_add (fareyIndices Q) f (mem_fareyIndices x)
  change (∑ y ∈ (fareyIndices Q).erase x, f y) + f x =
    ∑ y ∈ fareyIndices Q, f y at hdecomp
  calc
    ∑ y ∈ fareyIndices Q, f y =
        (∑ y ∈ (fareyIndices Q).erase x, f y) + f x := hdecomp.symm
    _ <= 4 * B + 2 * (N : Real) := htotal
    _ <= 18 * ((N : Real) + (Q : Real) ^ 2) := by
      dsimp [B]
      have hQreal : (0 : Real) < Q := by exact_mod_cast hQ
      field_simp [ne_of_gt hQreal]
      nlinarith
end BombieriVinogradov.LargeSieve
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
def doubledPhaseMatrix {ι : Type*} (L : Nat) (x : ι -> Real)
    (r : Fin L × Fin L) (i : ι) : Complex :=
  additivePhase ((r.1 : Nat) * x i) * additivePhase (-((r.2 : Nat) * x i))
theorem doubledPhase_gram {ι : Type*} (L : Nat) (x : ι -> Real) (i j : ι) :
    ∑ r : Fin L × Fin L,
        conj (doubledPhaseMatrix L x r i) * doubledPhaseMatrix L x r j =
      phaseSum L (x j - x i) * conj (phaseSum L (x j - x i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [doubledPhaseMatrix, map_mul, conj_additivePhase]
  simp only [neg_neg]
  have hterm (u v : Fin L) :
      (additivePhase (-((u : Nat) * x i)) * additivePhase ((v : Nat) * x i)) *
          (additivePhase ((u : Nat) * x j) * additivePhase (-((v : Nat) * x j))) =
        additivePhase ((u : Nat) * (x j - x i)) *
          additivePhase (-((v : Nat) * (x j - x i))) := by
    calc
      (additivePhase (-((u : Nat) * x i)) * additivePhase ((v : Nat) * x i)) *
          (additivePhase ((u : Nat) * x j) * additivePhase (-((v : Nat) * x j))) =
        additivePhase (-((u : Nat) * x i) + (v : Nat) * x i) *
          additivePhase ((u : Nat) * x j + (-((v : Nat) * x j))) := by
            rw [additivePhase_add, additivePhase_add]
      _ = additivePhase
          ((-((u : Nat) * x i) + (v : Nat) * x i) +
            ((u : Nat) * x j + (-((v : Nat) * x j)))) :=
        (additivePhase_add _ _).symm
      _ = additivePhase
          ((u : Nat) * (x j - x i) + (-((v : Nat) * (x j - x i)))) := by
        congr 1
        ring
      _ = additivePhase ((u : Nat) * (x j - x i)) *
          additivePhase (-((v : Nat) * (x j - x i))) := additivePhase_add _ _
  simp_rw [hterm]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hpos : (∑ u : Fin L, additivePhase ((u : Nat) * (x j - x i))) =
      phaseSum L (x j - x i) := by
    rw [phaseSum]
    exact (Finset.sum_range (fun u => additivePhase ((u : Real) * (x j - x i)))).symm
  have hneg : (∑ v : Fin L, additivePhase (-((v : Nat) * (x j - x i)))) =
      conj (phaseSum L (x j - x i)) := by
    calc
      (∑ v : Fin L, additivePhase (-((v : Nat) * (x j - x i)))) =
          ∑ v : Fin L, conj (additivePhase ((v : Nat) * (x j - x i))) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [conj_additivePhase]
      _ = conj (∑ v : Fin L, additivePhase ((v : Nat) * (x j - x i))) := by
        rw [map_sum]
      _ = conj (phaseSum L (x j - x i)) := by rw [hpos]
  rw [hpos, hneg]
theorem norm_doubledPhase_gram {ι : Type*} {N : Nat} (hN : 0 < N)
    (x : ι -> Real) (i j : ι) :
    ‖∑ r : Fin (2 * N) × Fin (2 * N),
        conj (doubledPhaseMatrix (2 * N) x r i) *
          doubledPhaseMatrix (2 * N) x r j‖ =
      (N : Real) * fejerKernel (2 * N) (x j - x i) := by
  rw [doubledPhase_gram, norm_mul, norm_conj]
  unfold fejerKernel
  have hNreal : Ne (N : Real) 0 := by exact_mod_cast Nat.ne_of_gt hN
  push_cast
  field_simp [hNreal]
theorem fareyDoubledWindowEnergy {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (b : FareyIndex Q -> Complex) :
    ∑ r ∈ (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ fareyIndices Q,
          doubledPhaseMatrix (2 * N)
            (fun y => (fareyValue y : Real)) r i * b i‖ ^ 2 <=
      ((N : Real) * 18 * ((2 * N : Nat) + (Q : Real) ^ 2)) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 := by
  let xv : FareyIndex Q -> Real := fun y => (fareyValue y : Real)
  let k : FareyIndex Q -> FareyIndex Q -> Real := fun i j =>
    (N : Real) * fejerKernel (2 * N) (xv j - xv i)
  apply complexGramSchurBoundFinset
    (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N)))
    (fareyIndices Q) (doubledPhaseMatrix (2 * N) xv) b k
  · intro i hi j hj
    dsimp [k]
    exact mul_nonneg (Nat.cast_nonneg N) (fejerKernel_nonneg _ _)
  · intro i hi j hj
    dsimp [k, xv]
    congr 1
    rw [show (fareyValue j : Real) - (fareyValue i : Real) =
      -((fareyValue i : Real) - (fareyValue j : Real)) by ring, fejerKernel_neg]
  · intro i hi
    have hrow := fareyFejerRowSum hQ
      (Nat.mul_pos (by norm_num : 0 < 2) hN) i
    dsimp [k, xv]
    calc
      ∑ j ∈ fareyIndices Q, (N : Real) *
          fejerKernel (2 * N) ((fareyValue j : Real) - (fareyValue i : Real)) =
        (N : Real) * ∑ j ∈ fareyIndices Q,
          fejerKernel (2 * N) ((fareyValue j : Real) - (fareyValue i : Real)) := by
            rw [Finset.mul_sum]
      _ = (N : Real) * ∑ j ∈ fareyIndices Q,
          fejerKernel (2 * N) ((fareyValue i : Real) - (fareyValue j : Real)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [show (fareyValue j : Real) - (fareyValue i : Real) =
          -((fareyValue i : Real) - (fareyValue j : Real)) by ring, fejerKernel_neg]
      _ <= (N : Real) *
          (18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2)) := by
        gcongr
      _ = (N : Real) * 18 * ((2 * N : Nat) + (Q : Real) ^ 2) := by ring
  · intro i hi j hj
    simpa using (norm_doubledPhase_gram hN xv i j).le
def fareyDualSample {Q : Nat} (b : FareyIndex Q -> Complex) (n : Nat) : Complex :=
  ∑ i ∈ fareyIndices Q,
    additivePhase ((n : Real) * (fareyValue i : Real)) * b i
def doubledWindowEmbedding (N : Nat) :
    Fin N × Fin N -> Fin (2 * N) × Fin (2 * N) := fun p =>
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.2.1, by omega⟩)
theorem doubledWindowEmbedding_injective (N : Nat) :
    Function.Injective (doubledWindowEmbedding N) := by
  intro p q hpq
  have hsecond : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) hpq
  have hfirst : p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) hpq
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact hsecond
theorem doubledWindowEmbedding_apply {Q N : Nat}
    (b : FareyIndex Q -> Complex) (p : Fin N × Fin N) :
    ∑ i ∈ fareyIndices Q,
        doubledPhaseMatrix (2 * N) (fun y => (fareyValue y : Real))
          (doubledWindowEmbedding N p) i * b i =
      fareyDualSample b p.1.1 := by
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [doubledPhaseMatrix, doubledWindowEmbedding, fareyDualSample]
  congr 1
  rw [← additivePhase_add]
  congr 1
  push_cast
  ring
theorem fareyDualSample_le_doubledWindow {Q N : Nat}
    (b : FareyIndex Q -> Complex) :
    (N : Real) * ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      ∑ r : Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ fareyIndices Q,
          doubledPhaseMatrix (2 * N) (fun y => (fareyValue y : Real)) r i * b i‖ ^ 2 := by
  let g : (Fin (2 * N) × Fin (2 * N)) -> Real := fun r =>
    ‖∑ i ∈ fareyIndices Q,
      doubledPhaseMatrix (2 * N) (fun y => (fareyValue y : Real)) r i * b i‖ ^ 2
  have hinj := doubledWindowEmbedding_injective N
  have hle := sum_comp_le_sum_of_injective (doubledWindowEmbedding N) hinj g
    (fun r => sq_nonneg _)
  have heq : ∑ p : Fin N × Fin N, g (doubledWindowEmbedding N p) =
      (N : Real) * ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [g, doubledWindowEmbedding_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [← heq]
  exact hle
theorem fareyDualEnergy {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (b : FareyIndex Q -> Complex) :
    ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 := by
  have hmajor := fareyDualSample_le_doubledWindow (N := N) b
  have hwindow := fareyDoubledWindowEnergy hQ hN b
  have hmul : (N : Real) * ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      (N : Real) *
        (18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2) *
          ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2) := by
    exact hmajor.trans (by simpa [mul_assoc] using hwindow)
  have hNreal : (0 : Real) < N := by exact_mod_cast hN
  have hbase : ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left hNreal).mp hmul
  apply hbase.trans
  have hmass : 0 <= ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 := by positivity
  have hcoef : 18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2) <=
      36 * ((N : Real) + (Q : Real) ^ 2) := by
    push_cast
    nlinarith [sq_nonneg (Q : Real)]
  exact mul_le_mul_of_nonneg_right hcoef hmass
def fareyAdditiveSample {Q : Nat} (a : Nat -> Complex) (N : Nat)
    (i : FareyIndex Q) : Complex :=
  ∑ n ∈ range N,
    a n * additivePhase ((n : Real) * (fareyValue i : Real))
theorem fareyAdditive_duality {Q N : Nat} (a : Nat -> Complex) :
    (((∑ i ∈ fareyIndices Q, ‖fareyAdditiveSample a N i‖ ^ 2 : Real) : Real) :
        Complex) =
      ∑ n ∈ range N, a n *
        fareyDualSample (Q := Q)
          (fun i : FareyIndex Q => conj (fareyAdditiveSample (Q := Q) a N i)) n := by
  have hterm (z : Complex) : ((‖z‖ ^ 2 : Real) : Complex) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_sum]
  simp_rw [hterm, fareyAdditiveSample, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [fareyDualSample, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem additiveLargeSieve {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (a : Nat -> Complex) :
    ∑ i ∈ fareyIndices Q, ‖fareyAdditiveSample a N i‖ ^ 2 <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let S : FareyIndex Q -> Complex := fun i => fareyAdditiveSample a N i
  let E : Real := ∑ i ∈ fareyIndices Q, ‖S i‖ ^ 2
  let mass : Real := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b : FareyIndex Q -> Complex := fun i => conj (S i)
  let T : Nat -> Complex := fun n => fareyDualSample b n
  let B : Real := 36 * ((N : Real) + (Q : Real) ^ 2)
  have hE0 : 0 <= E := by dsimp [E]; positivity
  have hid := fareyAdditive_duality (Q := Q) (N := N) a
  change (E : Complex) = ∑ n ∈ range N, a n * T n at hid
  have hnorm : E = ‖∑ n ∈ range N, a n * T n‖ := by
    calc
      E = ‖(E : Complex)‖ := by simp [abs_of_nonneg hE0]
      _ = ‖∑ n ∈ range N, a n * T n‖ := congrArg norm hid
  have htri : E <= ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N, a n * T n‖ := hnorm
      _ <= ∑ n ∈ range N, ‖a n * T n‖ := norm_sum_le _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [norm_mul]
  have hsq : E ^ 2 <= (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    pow_le_pow_left₀ hE0 htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have hpre : E ^ 2 <= mass * ∑ n ∈ range N, ‖T n‖ ^ 2 := by
    exact hsq.trans (by simpa [mass] using hcs)
  have hdualFin := fareyDualEnergy hQ hN b
  have hdual : ∑ n ∈ range N, ‖T n‖ ^ 2 <= B * E := by
    rw [Finset.sum_range]
    simpa [T, B, b, E] using hdualFin
  have hmass0 : 0 <= mass := by dsimp [mass]; positivity
  have hE2 : E ^ 2 <= mass * (B * E) :=
    hpre.trans (mul_le_mul_of_nonneg_left hdual hmass0)
  by_cases hEz : E = 0
  · change E <= B * mass
    rw [hEz]
    dsimp [B, mass]
    positivity
  · have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hEz)
    have hcancel : E <= mass * B := by
      apply (mul_le_mul_iff_of_pos_right hEpos).mp
      nlinarith [hE2]
    change E <= B * mass
    nlinarith
end BombieriVinogradov.LargeSieve
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
noncomputable local instance characterReductionUnitFintype
    (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem additivePhase_int_unitFraction {q : Nat} [NeZero q]
    (n : Int) (u : (ZMod q)ˣ) :
    additivePhase ((n : Real) * (unitFraction u : Real)) =
      ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
  rw [show (n : ZMod q) * (u : ZMod q) =
    (n * u.val.val : Int) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [additivePhase, circleMap_zero]
  unfold unitFraction
  push_cast
  field_simp [NeZero.ne q]
theorem sum_units_eq_sum_residues {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) (f : ZMod q -> Complex) :
    ∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u =
      ∑ x : ZMod q, chi x * f x := by
  classical
  let s : Finset (ZMod q) := Finset.univ.filter IsUnit
  have hunits : (∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u) =
      ∑ x ∈ s, chi x * f x := by
    apply Finset.sum_bij (s := (Finset.univ : Finset (ZMod q)ˣ))
      (t := s) (fun u hu => (u : ZMod q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv huv
      exact Units.ext huv
    · intro x hx
      have hxunit : IsUnit x := by simpa [s] using hx
      exact ⟨hxunit.unit, Finset.mem_univ _, hxunit.unit_spec⟩
    · intro u hu
      rfl
  rw [hunits]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hxuniv hxnot
  have hxnonunit : ¬IsUnit x := by simpa [s] using hxnot
  rw [MulChar.map_nonunit chi hxnonunit, zero_mul]
def intervalAdditiveResidueSum (a : Int -> Complex) (M : Int) (N q : Nat)
    [NeZero q] (u : (ZMod q)ˣ) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)),
    a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))
theorem gauss_mul_intervalCharacterSum {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi =
      unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹ := by
  classical
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  have hshift (n : Int) :
      ∑ u : (ZMod q)ˣ,
          chi⁻¹ (u : ZMod q) *
            ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) =
        chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar := by
    calc
      _ = ∑ x : ZMod q,
          chi⁻¹ x * ZMod.stdAddChar ((n : ZMod q) * x) :=
        sum_units_eq_sum_residues chi⁻¹ _
      _ = gaussSum chi⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchiInv (n : ZMod q))
  unfold intervalCharacterSum unitCharacterSum intervalAdditiveResidueSum
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    gaussSum chi⁻¹ ZMod.stdAddChar * (a n * chi (n : ZMod q)) =
        a n * (chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar) := by ring
    _ = a n * ∑ u : (ZMod q)ˣ,
        chi⁻¹ (u : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
      rw [hshift n]
    _ = ∑ u : (ZMod q)ˣ,
        a n * (chi⁻¹ (u : ZMod q) *
          ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))) := by
      rw [Finset.mul_sum]
    _ = ∑ u : (ZMod q)ˣ,
        a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) *
          chi⁻¹ (u : ZMod q) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
theorem q_mul_norm_intervalCharacterSum_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
      ‖unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹‖ ^ 2 := by
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  calc
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
        ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ ^ 2 *
          ‖intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_gaussSum_stdAddChar_sq hchiInv]
    _ = ‖gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_mul]
      ring
    _ = _ := by
      rw [gauss_mul_intervalCharacterSum hchi a M N]
theorem sum_primitive_inv (q : Nat) (f : DirichletCharacter Complex q -> Real) :
    ∑ chi ∈ primitiveCharacters q, f chi⁻¹ =
      ∑ chi ∈ primitiveCharacters q, f chi := by
  classical
  apply Finset.sum_bij (s := primitiveCharacters q) (t := primitiveCharacters q)
    (fun chi hchi => chi⁻¹)
  · intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    have hinv : DirichletCharacter.IsPrimitive chi⁻¹ := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hprimitive
    simpa [primitiveCharacters] using hinv
  · intro chi hchi psi hpsi heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro psi hpsi
    refine ⟨psi⁻¹, ?_, ?_⟩
    · have hprimitive : DirichletCharacter.IsPrimitive psi := by
        simpa [primitiveCharacters] using hpsi
      have hinv : DirichletCharacter.IsPrimitive psi⁻¹ := by
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
        exact hprimitive
      simpa [primitiveCharacters] using hinv
    · simp
  · intro chi hchi
    rfl
theorem weightedPrimitiveCharacterSum_le_additive {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  classical
  let b : (ZMod q)ˣ -> Complex := intervalAdditiveResidueSum a M N q
  let S : Real := ∑ chi ∈ primitiveCharacters q,
    ‖intervalCharacterSum a M N q chi‖ ^ 2
  let E : Real := ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2
  have hscaled : (q : Real) * S =
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    exact q_mul_norm_intervalCharacterSum_sq hprimitive a M N
  have hinv :
      (∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2) =
        ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 := by
    exact sum_primitive_inv q (fun chi => ‖unitCharacterSum b chi‖ ^ 2)
  have hparseval :
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 <=
        (q.totient : Real) * E := by
    simpa [E] using primitiveCharacterParseval_le b
  have hcore : (q : Real) * S <= (q.totient : Real) * E := by
    rw [hscaled, hinv]
    exact hparseval
  have hphi : 0 < (q.totient : Real) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  change ((q : Real) / (q.totient : Real)) * S <= E
  calc
    ((q : Real) / (q.totient : Real)) * S =
        ((q : Real) * S) / (q.totient : Real) := by ring
    _ <= ((q.totient : Real) * E) / (q.totient : Real) := by
      exact (div_le_div_iff_of_pos_right hphi).2 hcore
    _ = E := by field_simp
theorem sum_int_Ioc_eq_sum_range {R : Type*} [AddCommMonoid R]
    (f : Int -> R) (M : Int) (N : Nat) :
    ∑ n ∈ Ioc M (M + (N : Int)), f n =
      ∑ k ∈ range N, f (M + (k : Int) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hle : M <= M + (N : Int) := by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hle]
      rw [Finset.sum_insert]
      · rw [Finset.sum_range_succ, ih]
        simp [add_comm, add_assoc]
      · simp
def shiftedIntervalCoefficients (a : Int -> Complex) (M : Int) (k : Nat) : Complex :=
  a (M + (k : Int) + 1)
theorem intervalAdditiveResidueSum_eq_phase_mul_fareySample
    {Q q : Nat} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : Int -> Complex) (M : Int) (N : Nat) (u : (ZMod q)ˣ) :
    intervalAdditiveResidueSum a M N q u =
      additivePhase (((M + 1 : Int) : Real) * (unitFraction u : Real)) *
        fareyAdditiveSample (shiftedIntervalCoefficients a M) N ⟨⟨q, hq⟩, u⟩ := by
  rw [intervalAdditiveResidueSum, sum_int_Ioc_eq_sum_range]
  unfold fareyAdditiveSample shiftedIntervalCoefficients fareyValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← additivePhase_int_unitFraction (M + (k : Int) + 1) u]
  rw [show (((M + (k : Int) + 1 : Int) : Real) * (unitFraction u : Real)) =
      (((M + 1 : Int) : Real) * (unitFraction u : Real)) +
        ((k : Real) * (unitFraction u : Real)) by
    push_cast
    ring]
  rw [additivePhase_add]
  ring
theorem norm_intervalAdditiveResidueSum_eq_fareySample
    {Q q : Nat} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : Int -> Complex) (M : Int) (N : Nat) (u : (ZMod q)ˣ) :
    ‖intervalAdditiveResidueSum a M N q u‖ =
      ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N ⟨⟨q, hq⟩, u⟩‖ := by
  rw [intervalAdditiveResidueSum_eq_phase_mul_fareySample hq a M N u]
  rw [norm_mul, norm_additivePhase, one_mul]
theorem sum_fareyIndices_eq_sum_attach {Q : Nat} (f : FareyIndex Q -> Real) :
    ∑ i ∈ fareyIndices Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩ := by
  unfold fareyIndices
  rw [Finset.sum_sigma]
def modulusAdditiveEnergy (a : Int -> Complex) (M : Int) (N q : Nat) : Real :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2
theorem modulusAdditiveEnergy_eq {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    modulusAdditiveEnergy a M N q =
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  simp [modulusAdditiveEnergy, NeZero.ne q]
theorem sum_modulusAdditiveEnergy_eq_fareySamples
    (Q : Nat) (a : Int -> Complex) (M : Int) (N : Nat) :
    ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q =
      ∑ i ∈ fareyIndices Q,
        ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N i‖ ^ 2 := by
  rw [sum_fareyIndices_eq_sum_attach]
  rw [← Finset.sum_attach (Icc 1 Q) (modulusAdditiveEnergy a M N)]
  apply Finset.sum_congr rfl
  intro q hqattach
  let _ : NeZero q.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp q.2).1⟩
  rw [modulusAdditiveEnergy_eq]
  apply Finset.sum_congr rfl
  intro u hu
  rw [norm_intervalAdditiveResidueSum_eq_fareySample q.2 a M N u]
theorem characterLargeSieveNat (M : Int) (N Q : Nat) (a : Int -> Complex)
    (hQ : 1 <= Q) :
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : Int)), ‖a n‖ ^ 2 := by
  by_cases hNzero : N = 0
  · subst N
    simp [intervalCharacterSum]
  have hN : 0 < N := Nat.pos_of_ne_zero hNzero
  have hQpos : 0 < Q := Nat.zero_lt_of_lt hQ
  have hfixed :
      (∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q,
            ‖intervalCharacterSum a M N q chi‖ ^ 2) <=
        ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q := by
    apply Finset.sum_le_sum
    intro q hq
    let _ : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
    rw [modulusAdditiveEnergy_eq]
    exact weightedPrimitiveCharacterSum_le_additive a M N
  calc
    _ <= ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q := hfixed
    _ = ∑ i ∈ fareyIndices Q,
        ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N i‖ ^ 2 :=
      sum_modulusAdditiveEnergy_eq_fareySamples Q a M N
    _ <= 36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ k ∈ range N, ‖shiftedIntervalCoefficients a M k‖ ^ 2 :=
      additiveLargeSieve hQpos hN (shiftedIntervalCoefficients a M)
    _ = 36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : Int)), ‖a n‖ ^ 2 := by
      rw [sum_int_Ioc_eq_sum_range (fun n => ‖a n‖ ^ 2) M N]
      rfl
end BombieriVinogradov.LargeSieve
end
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.LargeSieve

noncomputable local instance shiftedUnitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _

def shiftedCharacterSum (a : Int -> Complex) (M : Int) (N q : Nat) (h : ZMod q)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)), a n * chi ((n : ZMod q) + h)

def shiftedResidueSum (a : Int -> Complex) (M : Int) (N q : Nat) [NeZero q] (h : ZMod q)
    (u : (ZMod q)ˣ) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)),
    a n * ZMod.stdAddChar (((n : ZMod q) + h) * (u : ZMod q))

theorem norm_shiftedResidueSum {q : Nat} [NeZero q] (a : Int -> Complex) (M : Int) (N : Nat)
    (h : ZMod q) (u : (ZMod q)ˣ) :
    ‖shiftedResidueSum a M N q h u‖ = ‖intervalAdditiveResidueSum a M N q u‖ := by
  have : shiftedResidueSum a M N q h u =
      ZMod.stdAddChar (h * (u : ZMod q)) * intervalAdditiveResidueSum a M N q u := by
    unfold shiftedResidueSum intervalAdditiveResidueSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [add_mul, AddChar.map_add_eq_mul]
    ring
  rw [this, norm_mul, AddChar.norm_apply, one_mul]

theorem gauss_mul_shiftedCharacterSum {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) (h : ZMod q) :
    gaussSum chi⁻¹ ZMod.stdAddChar * shiftedCharacterSum a M N q h chi =
      unitCharacterSum (shiftedResidueSum a M N q h) chi⁻¹ := by
  classical
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  have hshift (x : ZMod q) :
      ∑ u : (ZMod q)ˣ,
          chi⁻¹ (u : ZMod q) * ZMod.stdAddChar (x * (u : ZMod q)) =
        chi x * gaussSum chi⁻¹ ZMod.stdAddChar := by
    calc
      _ = ∑ y : ZMod q, chi⁻¹ y * ZMod.stdAddChar (x * y) :=
        sum_units_eq_sum_residues chi⁻¹ _
      _ = gaussSum chi⁻¹ (ZMod.stdAddChar.mulShift x) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchiInv x)
  unfold shiftedCharacterSum unitCharacterSum shiftedResidueSum
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    gaussSum chi⁻¹ ZMod.stdAddChar * (a n * chi ((n : ZMod q) + h)) =
        a n * (chi ((n : ZMod q) + h) * gaussSum chi⁻¹ ZMod.stdAddChar) := by ring
    _ = a n * ∑ u : (ZMod q)ˣ,
        chi⁻¹ (u : ZMod q) * ZMod.stdAddChar (((n : ZMod q) + h) * (u : ZMod q)) := by
      rw [hshift ((n : ZMod q) + h)]
    _ = ∑ u : (ZMod q)ˣ,
        a n * (chi⁻¹ (u : ZMod q) *
          ZMod.stdAddChar (((n : ZMod q) + h) * (u : ZMod q))) := by
      rw [Finset.mul_sum]
    _ = ∑ u : (ZMod q)ˣ,
        a n * ZMod.stdAddChar (((n : ZMod q) + h) * (u : ZMod q)) *
          chi⁻¹ (u : ZMod q) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring

theorem weightedPrimitive_shifted_le_additive {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) (h : ZMod q) :
    ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖shiftedCharacterSum a M N q h chi‖ ^ 2 <=
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  classical
  let b : (ZMod q)ˣ -> Complex := shiftedResidueSum a M N q h
  let S : Real := ∑ chi ∈ primitiveCharacters q,
    ‖shiftedCharacterSum a M N q h chi‖ ^ 2
  let E : Real := ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2
  have hscaled : (q : Real) * S =
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hprimitive
    calc
      (q : Real) * ‖shiftedCharacterSum a M N q h chi‖ ^ 2 =
          ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ ^ 2 *
            ‖shiftedCharacterSum a M N q h chi‖ ^ 2 := by
        rw [norm_gaussSum_stdAddChar_sq hchiInv]
      _ = ‖gaussSum chi⁻¹ ZMod.stdAddChar * shiftedCharacterSum a M N q h chi‖ ^ 2 := by
        rw [norm_mul]
        ring
      _ = _ := by
        rw [gauss_mul_shiftedCharacterSum hprimitive a M N h]
  have hinv :
      (∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2) =
        ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 := by
    exact sum_primitive_inv q (fun chi => ‖unitCharacterSum b chi‖ ^ 2)
  have hparseval :
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 <=
        (q.totient : Real) * E := by
    simpa [E] using primitiveCharacterParseval_le b
  have hcore : (q : Real) * S <= (q.totient : Real) * E := by
    rw [hscaled, hinv]
    exact hparseval
  have hphi : 0 < (q.totient : Real) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hE : E = ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
    dsimp [E, b]
    apply Finset.sum_congr rfl
    intro u hu
    rw [norm_shiftedResidueSum]
  rw [← hE]
  change ((q : Real) / (q.totient : Real)) * S <= E
  calc
    ((q : Real) / (q.totient : Real)) * S =
        ((q : Real) * S) / (q.totient : Real) := by ring
    _ <= ((q.totient : Real) * E) / (q.totient : Real) := by
      exact (div_le_div_iff_of_pos_right hphi).2 hcore
    _ = E := by field_simp

theorem sum_modulusAdditiveEnergy_le (M : Int) (N Q : Nat) (a : Int -> Complex)
    (hQ : 1 <= Q) :
    ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : Int)), ‖a n‖ ^ 2 := by
  by_cases hNzero : N = 0
  · subst N
    have : ∀ q ∈ Icc 1 Q, modulusAdditiveEnergy a M 0 q = 0 := by
      intro q hq
      let _ : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
      rw [modulusAdditiveEnergy_eq]
      apply Finset.sum_eq_zero
      intro u hu
      simp [intervalAdditiveResidueSum]
    rw [Finset.sum_eq_zero this]
    simp
  have hN : 0 < N := Nat.pos_of_ne_zero hNzero
  have hQpos : 0 < Q := Nat.zero_lt_of_lt hQ
  calc
    _ = ∑ i ∈ fareyIndices Q,
        ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N i‖ ^ 2 :=
      sum_modulusAdditiveEnergy_eq_fareySamples Q a M N
    _ <= 36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ k ∈ range N, ‖shiftedIntervalCoefficients a M k‖ ^ 2 :=
      additiveLargeSieve hQpos hN (shiftedIntervalCoefficients a M)
    _ = 36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : Int)), ‖a n‖ ^ 2 := by
      rw [sum_int_Ioc_eq_sum_range (fun n => ‖a n‖ ^ 2) M N]
      rfl

end BombieriVinogradov.LargeSieve
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace W6

def twChar (V c : ℕ) (χ' : DirichletCharacter ℂ c) (ψ : DirichletCharacter ℂ V) :
    DirichletCharacter ℂ (V * c) :=
  DirichletCharacter.changeLevel (dvd_mul_right V c) ψ *
    DirichletCharacter.changeLevel (dvd_mul_left c V) χ'

theorem twChar_apply (V c : ℕ) (χ' : DirichletCharacter ℂ c) (ψ : DirichletCharacter ℂ V)
    (n : ℤ) :
    twChar V c χ' ψ (n : ZMod (V * c)) = ψ (n : ZMod V) * χ' (n : ZMod c) := by
  unfold twChar
  rw [MulChar.mul_apply]
  by_cases h : IsCoprime n ((V * c : ℕ) : ℤ)
  · have h' : IsCoprime n ((V : ℤ) * (c : ℤ)) := by simpa using h
    have h1 : IsCoprime n (V : ℤ) := h'.of_mul_right_left
    have h2 : IsCoprime n (c : ℤ) := h'.of_mul_right_right
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ h,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ h]
  · have hn : ¬ IsUnit (n : ZMod (V * c)) := by
      intro hu
      exact h (((ZMod.coe_int_isUnit_iff_isCoprime _ _).mp hu).symm)
    rw [MulChar.map_nonunit _ hn, zero_mul]
    by_contra hne
    apply h
    have h1 : ψ (n : ZMod V) ≠ 0 := left_ne_zero_of_mul (Ne.symm hne)
    have h2 : χ' (n : ZMod c) ≠ 0 := right_ne_zero_of_mul (Ne.symm hne)
    have u1 : IsUnit (n : ZMod V) := by
      by_contra hh
      exact h1 (MulChar.map_nonunit _ hh)
    have u2 : IsUnit (n : ZMod c) := by
      by_contra hh
      exact h2 (MulChar.map_nonunit _ hh)
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at u1 u2
    simpa using (IsCoprime.mul_left u1 u2).symm

theorem window_sum {β : Type*} [AddCommMonoid β] (V : ℕ) [NeZero V] (b0 : ℤ) (M : ℤ) (N : ℕ)
    (g : ℤ → β) :
    ∑ j ∈ Ioc ((M - b0) / (V : ℤ)) ((M - b0) / (V : ℤ) + ((N / V + 1 : ℕ) : ℤ)),
        (if b0 + (V : ℤ) * j ∈ Ioc M (M + (N : ℤ)) then g (b0 + (V : ℤ) * j) else 0) =
      ∑ n ∈ (Ioc M (M + (N : ℤ))).filter (fun n => (V : ℤ) ∣ n - b0), g n := by
  have hV : (0 : ℤ) < V := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne V)
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun j => b0 + (V : ℤ) * j) (fun n => (n - b0) / (V : ℤ))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hj ⊢
    refine ⟨hj.2, ?_⟩
    exact ⟨j, by ring⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨hn1, hn2⟩, t, ht⟩ := hn
    have htt : (n - b0) / (V : ℤ) = t := by
      rw [ht]; exact Int.mul_ediv_cancel_left _ hV.ne'
    rw [htt]
    have hnt : n = b0 + (V : ℤ) * t := by linarith
    have hr1 : (V : ℤ) * ((M - b0) / (V : ℤ)) ≤ M - b0 := Int.mul_ediv_self_le hV.ne'
    have hr2 : M - b0 < (V : ℤ) * ((M - b0) / (V : ℤ) + 1) := by
      have h1 := Int.emod_lt_of_pos (M - b0) hV
      have h2 := Int.emod_add_mul_ediv (M - b0) (V : ℤ)
      nlinarith
    have hNd : (N : ℤ) < (V : ℤ) * ((N / V : ℕ) + 1 : ℤ) := by
      have := Nat.lt_mul_div_succ N (Nat.pos_of_ne_zero (NeZero.ne V))
      exact_mod_cast this
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hcon
      push Not at hcon
      have : (V : ℤ) * t ≤ (V : ℤ) * ((M - b0) / (V : ℤ)) := by nlinarith
      linarith
    · by_contra hcon
      push Not at hcon
      have h3 : (M - b0) / (V : ℤ) + ((N / V + 1 : ℕ) : ℤ) + 1 ≤ t := by omega
      have : (V : ℤ) * ((M - b0) / (V : ℤ) + ((N / V + 1 : ℕ) : ℤ) + 1) ≤ (V : ℤ) * t :=
        mul_le_mul_of_nonneg_left h3 hV.le
      simp only [Nat.cast_add, Nat.cast_one] at this
      have hVt : (V : ℤ) * t = n - b0 := by linarith
      nlinarith
    · rw [← hnt]; exact ⟨hn1, hn2⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hj
    show (b0 + (V : ℤ) * j - b0) / (V : ℤ) = j
    rw [add_sub_cancel_left]
    exact Int.mul_ediv_cancel_left _ hV.ne'
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨_, t, ht⟩ := hn
    show b0 + (V : ℤ) * ((n - b0) / (V : ℤ)) = n
    rw [ht, Int.mul_ediv_cancel_left _ hV.ne']
    linarith
  · intro j hj
    simp only [Finset.mem_filter] at hj
    rfl

end W6
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace W6

noncomputable local instance w6UnitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _

def classSum (V c : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (χ' : DirichletCharacter ℂ c) (x : ZMod V) :
    ℂ :=
  ∑ n ∈ (Ioc M (M + (N : ℤ))).filter (fun n : ℤ => (n : ZMod V) = x),
    a n * χ' (n : ZMod c)

theorem interval_twChar_eq (V c : ℕ) [NeZero V] (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (χ' : DirichletCharacter ℂ c) (ψ : DirichletCharacter ℂ V) :
    intervalCharacterSum a M N (V * c) (twChar V c χ' ψ) =
      ∑ x : (ZMod V)ˣ, ψ (x : ZMod V) * classSum V c a M N χ' (x : ZMod V) := by
  classical
  unfold intervalCharacterSum
  have h1 : ∀ n : ℤ, a n * twChar V c χ' ψ (n : ZMod (V * c)) =
      ψ (n : ZMod V) * (a n * χ' (n : ZMod c)) := by
    intro n
    rw [twChar_apply]
    ring
  simp_rw [h1]
  rw [← Finset.sum_fiberwise (Ioc M (M + (N : ℤ))) (fun n : ℤ => (n : ZMod V))]
  rw [sum_units_eq_sum_residues ψ (fun x => classSum V c a M N χ' x)]
  apply Finset.sum_congr rfl
  intro x hx
  unfold classSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [(Finset.mem_filter.mp hn).2]

theorem sum_sq_twChar (V c : ℕ) [NeZero V] (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (χ' : DirichletCharacter ℂ c) :
    ∑ ψ : DirichletCharacter ℂ V, ‖intervalCharacterSum a M N (V * c) (twChar V c χ' ψ)‖ ^ 2 =
      (V.totient : ℝ) *
        ∑ x : (ZMod V)ˣ, ‖classSum V c a M N χ' (x : ZMod V)‖ ^ 2 := by
  classical
  have := characterParseval_normSq (q := V) (fun x : (ZMod V)ˣ => classSum V c a M N χ' (x : ZMod V))
  rw [← this]
  apply Finset.sum_congr rfl
  intro ψ hψ
  rw [interval_twChar_eq]
  unfold unitCharacterSum
  congr 2
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- coefficient sequence of the residue class `x` modulo `V`, indexed by the quotient. -/
def classCoeff (V : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (b0 : ℤ) (j : ℤ) : ℂ :=
  if b0 + (V : ℤ) * j ∈ Ioc M (M + (N : ℤ)) then a (b0 + (V : ℤ) * j) else 0

theorem classSum_eq (V c : ℕ) [NeZero V] (hc : Nat.Coprime V c) (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (χ' : DirichletCharacter ℂ c) (x : ZMod V) :
    classSum V c a M N χ' x =
      χ' (V : ZMod c) *
        BombieriVinogradov.LargeSieve.shiftedCharacterSum
          (classCoeff V a M N ((x.val : ℕ) : ℤ)) ((M - ((x.val : ℕ) : ℤ)) / (V : ℤ))
          (N / V + 1) c (((x.val : ℕ) : ZMod c) * (V : ZMod c)⁻¹) χ' := by
  set b0 : ℤ := ((x.val : ℕ) : ℤ) with hb0
  have hxb : ((b0 : ℤ) : ZMod V) = x := by
    rw [hb0]; simp
  have hfilter : (Ioc M (M + (N : ℤ))).filter (fun n : ℤ => (n : ZMod V) = x) =
      (Ioc M (M + (N : ℤ))).filter (fun n : ℤ => (V : ℤ) ∣ n - b0) := by
    apply Finset.filter_congr
    intro n hn
    rw [← hxb, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact dvd_sub_comm
  have hunit : IsUnit (V : ZMod c) := (ZMod.isUnit_iff_coprime V c).mpr hc
  have hinv : (V : ZMod c) * (V : ZMod c)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit
  unfold classSum
  rw [hfilter]
  rw [← window_sum V b0 M N (fun n => a n * χ' (n : ZMod c))]
  unfold BombieriVinogradov.LargeSieve.shiftedCharacterSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold classCoeff
  by_cases hm : b0 + (V : ℤ) * j ∈ Ioc M (M + (N : ℤ))
  · rw [if_pos hm, if_pos hm]
    have : ((b0 + (V : ℤ) * j : ℤ) : ZMod c) =
        (V : ZMod c) * ((j : ZMod c) + ((x.val : ℕ) : ZMod c) * (V : ZMod c)⁻¹) := by
      have hb0c : ((b0 : ℤ) : ZMod c) = ((x.val : ℕ) : ZMod c) := by
        rw [hb0]; simp
      have hk : (V : ZMod c) * (((x.val : ℕ) : ZMod c) * (V : ZMod c)⁻¹) =
          ((x.val : ℕ) : ZMod c) := by
        calc _ = ((x.val : ℕ) : ZMod c) * ((V : ZMod c) * (V : ZMod c)⁻¹) := by ring
          _ = _ := by rw [hinv, mul_one]
      push_cast
      rw [hb0c, mul_add, hk]
      ring
    rw [this, map_mul]
    ring
  · rw [if_neg hm, if_neg hm]
    simp

end W6
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace W6

noncomputable local instance w6UnitFintype4 (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _

theorem modulusAdditiveEnergy_nonneg (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) :
    0 ≤ modulusAdditiveEnergy a M N q := by
  unfold modulusAdditiveEnergy
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg (fun u _ => sq_nonneg _)

theorem perc_bound (V c : ℕ) [NeZero V] [NeZero c] (hc : Nat.Coprime V c) (a : ℤ → ℂ) (M : ℤ)
    (N : ℕ) :
    ((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ primitiveCharacters c, ∑ ψ : DirichletCharacter ℂ V,
          ‖intervalCharacterSum a M N (V * c) (twChar V c χ' ψ)‖ ^ 2 ≤
      (V.totient : ℝ) * ∑ x : (ZMod V)ˣ,
        modulusAdditiveEnergy (classCoeff V a M N (((x : ZMod V).val : ℕ) : ℤ))
          ((M - (((x : ZMod V).val : ℕ) : ℤ)) / (V : ℤ)) (N / V + 1) c := by
  classical
  simp_rw [sum_sq_twChar]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro x hx
  rw [modulusAdditiveEnergy_eq]
  have hunit : IsUnit (V : ZMod c) := (ZMod.isUnit_iff_coprime V c).mpr hc
  have hnorm : ∀ χ' ∈ primitiveCharacters c,
      ‖classSum V c a M N χ' (x : ZMod V)‖ ^ 2 =
        ‖shiftedCharacterSum
          (classCoeff V a M N (((x : ZMod V).val : ℕ) : ℤ))
          ((M - (((x : ZMod V).val : ℕ) : ℤ)) / (V : ℤ)) (N / V + 1) c
          ((((x : ZMod V).val : ℕ) : ZMod c) * (V : ZMod c)⁻¹) χ'‖ ^ 2 := by
    intro χ' _
    rw [classSum_eq V c hc, norm_mul]
    have := DirichletCharacter.unit_norm_eq_one χ' hunit.unit
    simp only [IsUnit.unit_spec] at this
    rw [this, one_mul]
  rw [Finset.sum_congr rfl hnorm]
  exact weightedPrimitive_shifted_le_additive _ _ _ _

theorem sum_sq_classCoeff (V : ℕ) [NeZero V] (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (x : ZMod V) :
    ∑ j ∈ Ioc ((M - (((x.val : ℕ) : ℤ))) / (V : ℤ))
        ((M - (((x.val : ℕ) : ℤ))) / (V : ℤ) + ((N / V + 1 : ℕ) : ℤ)),
      ‖classCoeff V a M N ((x.val : ℕ) : ℤ) j‖ ^ 2 =
      ∑ n ∈ (Ioc M (M + (N : ℤ))).filter (fun n : ℤ => (n : ZMod V) = x), ‖a n‖ ^ 2 := by
  have hxb : ((((x.val : ℕ) : ℤ) : ZMod V)) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hfilter : (Ioc M (M + (N : ℤ))).filter (fun n : ℤ => (n : ZMod V) = x) =
      (Ioc M (M + (N : ℤ))).filter (fun n : ℤ => (V : ℤ) ∣ n - ((x.val : ℕ) : ℤ)) := by
    apply Finset.filter_congr
    intro n hn
    have key : ((n : ZMod V) = x) ↔
        ((n : ZMod V) = (((x.val : ℕ) : ℤ) : ZMod V)) := by rw [hxb]
    rw [key, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact dvd_sub_comm
  rw [hfilter, ← window_sum V ((x.val : ℕ) : ℤ) M N (fun n => ‖a n‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold classCoeff
  split_ifs <;> simp

theorem twisted_large_sieve (V k : ℕ) [NeZero V] (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ primitiveCharacters c, ∑ ψ : DirichletCharacter ℂ V,
          ‖intervalCharacterSum a M N (V * c) (twChar V c χ' ψ)‖ ^ 2 ≤
      36 * ((N : ℝ) + (V : ℝ) * (1 + (k : ℝ) ^ 2)) * ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
  classical
  have hVpos : (0 : ℝ) < V := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne V)
  have hphiV : (V.totient : ℝ) ≤ V := by exact_mod_cast Nat.totient_le V
  have hsum_nonneg : 0 ≤ ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => sq_nonneg _)
  by_cases hk : k = 0
  · subst hk
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 2), Finset.filter_empty,
      Finset.sum_empty]
    positivity
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  -- step 1: per modulus
  have step1 : ∀ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ primitiveCharacters c, ∑ ψ : DirichletCharacter ℂ V,
          ‖intervalCharacterSum a M N (V * c) (twChar V c χ' ψ)‖ ^ 2 ≤
      (V.totient : ℝ) * ∑ x : (ZMod V)ˣ,
        modulusAdditiveEnergy (classCoeff V a M N (((x : ZMod V).val : ℕ) : ℤ))
          ((M - (((x : ZMod V).val : ℕ) : ℤ)) / (V : ℤ)) (N / V + 1) c := by
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    haveI : NeZero c := ⟨by have := (Finset.mem_Icc.mp hc'.1).1; omega⟩
    exact perc_bound V c hc'.2.symm a M N
  calc
    _ ≤ ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
        (V.totient : ℝ) * ∑ x : (ZMod V)ˣ,
          modulusAdditiveEnergy (classCoeff V a M N (((x : ZMod V).val : ℕ) : ℤ))
            ((M - (((x : ZMod V).val : ℕ) : ℤ)) / (V : ℤ)) (N / V + 1) c :=
      Finset.sum_le_sum step1
    _ = (V.totient : ℝ) * ∑ x : (ZMod V)ˣ,
        ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
          modulusAdditiveEnergy (classCoeff V a M N (((x : ZMod V).val : ℕ) : ℤ))
            ((M - (((x : ZMod V).val : ℕ) : ℤ)) / (V : ℤ)) (N / V + 1) c := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (V.totient : ℝ) * ∑ x : (ZMod V)ˣ,
        (36 * (((N / V + 1 : ℕ) : ℝ) + (k : ℝ) ^ 2) *
          ∑ n ∈ (Ioc M (M + (N : ℤ))).filter
            (fun n : ℤ => (n : ZMod V) = (x : ZMod V)), ‖a n‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro x hx
      have hsub : (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V) ⊆ Finset.Icc 1 k := by
        intro c hc
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1)
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      calc
        _ ≤ ∑ c ∈ Finset.Icc 1 k,
            modulusAdditiveEnergy (classCoeff V a M N (((x : ZMod V).val : ℕ) : ℤ))
              ((M - (((x : ZMod V).val : ℕ) : ℤ)) / (V : ℤ)) (N / V + 1) c :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun c _ _ => modulusAdditiveEnergy_nonneg _ _ _ _)
        _ ≤ _ := by
          refine (sum_modulusAdditiveEnergy_le _ _ k _ hk1).trans (le_of_eq ?_)
          rw [sum_sq_classCoeff V a M N (x : ZMod V)]
    _ ≤ _ := by
      have hfib : ∑ x : (ZMod V)ˣ,
          ∑ n ∈ (Ioc M (M + (N : ℤ))).filter (fun n : ℤ => (n : ZMod V) = (x : ZMod V)),
            ‖a n‖ ^ 2 ≤ ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
        calc
          _ = ∑ y ∈ (Finset.univ : Finset (ZMod V)ˣ).image (fun x : (ZMod V)ˣ => (x : ZMod V)),
              ∑ n ∈ (Ioc M (M + (N : ℤ))).filter (fun n : ℤ => (n : ZMod V) = y),
                ‖a n‖ ^ 2 := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            exact Units.ext hxy
          _ ≤ ∑ y : ZMod V,
              ∑ n ∈ (Ioc M (M + (N : ℤ))).filter (fun n : ℤ => (n : ZMod V) = y),
                ‖a n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun y _ _ => Finset.sum_nonneg (fun n _ => sq_nonneg _))
          _ = _ := Finset.sum_fiberwise (Ioc M (M + (N : ℤ))) (fun n : ℤ => (n : ZMod V))
              (fun n => ‖a n‖ ^ 2)
      rw [← Finset.mul_sum]
      have hdiv : ((N / V : ℕ) : ℝ) ≤ (N : ℝ) / V := Nat.cast_div_le
      have hA : (V.totient : ℝ) * (((N / V + 1 : ℕ) : ℝ) + (k : ℝ) ^ 2) ≤
          (N : ℝ) + (V : ℝ) * (1 + (k : ℝ) ^ 2) := by
        push_cast
        have h1 : (V.totient : ℝ) * ((N / V : ℕ) : ℝ) ≤ N := by
          calc _ ≤ (V : ℝ) * ((N : ℝ) / V) :=
                mul_le_mul hphiV hdiv (Nat.cast_nonneg _) hVpos.le
            _ = N := by field_simp
        have h2 : (V.totient : ℝ) * (1 + (k : ℝ) ^ 2) ≤ (V : ℝ) * (1 + (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hphiV (by positivity)
        nlinarith
      have hF := hfib
      have hpos : 0 ≤ 36 * (((N / V + 1 : ℕ) : ℝ) + (k : ℝ) ^ 2) := by positivity
      calc (V.totient : ℝ) * (36 * (((N / V + 1 : ℕ) : ℝ) + (k : ℝ) ^ 2) * _)
          ≤ (V.totient : ℝ) * (36 * (((N / V + 1 : ℕ) : ℝ) + (k : ℝ) ^ 2) *
              ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hpos) (Nat.cast_nonneg _)
        _ = 36 * ((V.totient : ℝ) * (((N / V + 1 : ℕ) : ℝ) + (k : ℝ) ^ 2)) *
              ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hsum_nonneg
            linarith

end W6
end

section
noncomputable section
open Complex MeasureTheory Real Set
open scoped FourierTransform Interval
namespace BombieriVinogradov.LogCutoff
def intervalBox (a b : Real) : Real -> Complex :=
  (Icc a b).indicator fun _ => 1
theorem intervalBox_integrable (a b : Real) : Integrable (intervalBox a b) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
theorem integral_intervalBox (a b : Real) (hab : a <= b) :
    ∫ x : Real, intervalBox a b x = (b - a : Complex) := by
  rw [intervalBox, integral_indicator measurableSet_Icc]
  simp [hab]
theorem intervalBox_fourier_eq_intervalIntegral (a b xi : Real) (hab : a <= b) :
    𝓕 (intervalBox a b) xi =
      ∫ x in a..b, Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * x) := by
  rw [Real.fourier_eq]
  simp only [intervalBox, Circle.smul_def, Real.fourierChar_apply]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc a b
  · simp only [indicator_of_mem hx, smul_eq_mul, mul_one]
    congr 1
    push_cast
    simp
    ring
  · simp [hx]
theorem intervalBox_fourier_of_ne (a b xi : Real) (hab : a <= b) (hxi : Ne xi 0) :
    𝓕 (intervalBox a b) xi =
      (Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * b) -
          Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * a)) /
        (-2 * Real.pi * Complex.I * (xi : Complex)) := by
  rw [intervalBox_fourier_eq_intervalIntegral a b xi hab]
  have hc : Ne (-2 * Real.pi * Complex.I * (xi : Complex)) 0 := by
    norm_num [hxi, Real.pi_ne_zero]
  simpa using
    (integral_exp_mul_complex (a := a) (b := b) hc)
theorem intervalBox_fourier_norm_le_inv (a b xi : Real) (hab : a <= b)
    (hxi : Ne xi 0) :
    ‖𝓕 (intervalBox a b) xi‖ <= 1 / (Real.pi * |xi|) := by
  rw [intervalBox_fourier_of_ne a b xi hab hxi, norm_div]
  have hnum :
      ‖Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * b) -
          Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * a)‖ <= 2 := by
    calc
      _ <= ‖Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * b)‖ +
          ‖Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * a)‖ :=
        norm_sub_le _ _
      _ = 2 := by
        simp [Complex.norm_exp]
        norm_num
  have hden :
      ‖-2 * Real.pi * Complex.I * (xi : Complex)‖ = 2 * Real.pi * |xi| := by
    simp [abs_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  rw [hden]
  calc
    _ <= 2 / (2 * Real.pi * |xi|) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * |xi|) := by
      field_simp
theorem intervalBox_fourier_norm_le_length (a b xi : Real) (hab : a <= b) :
    ‖𝓕 (intervalBox a b) xi‖ <= b - a := by
  calc
    ‖𝓕 (intervalBox a b) xi‖ <= ∫ x : Real, ‖intervalBox a b x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm
        Real.fourierChar volume (innerₗ Real) (intervalBox a b) xi
    _ = b - a := by
      simp only [intervalBox, norm_indicator_eq_indicator_norm, norm_one]
      rw [integral_indicator measurableSet_Icc]
      simp [hab]
end BombieriVinogradov.LogCutoff
end
end

section
noncomputable section
open Complex MeasureTheory Real Set
open scoped Convolution FourierTransform Interval
namespace BombieriVinogradov.LogCutoff
def logTrapezoid (eps L : Real) : Real -> Complex :=
  (eps : Complex)⁻¹ •
    (intervalBox 0 eps ⋆[ContinuousLinearMap.mul Complex Complex]
      intervalBox (-2 * eps) (L + eps))
theorem logTrapezoid_integrable (eps L : Real) : Integrable (logTrapezoid eps L) := by
  have h := (intervalBox_integrable 0 eps).integrable_convolution
    (ContinuousLinearMap.mul Complex Complex)
    (intervalBox_integrable (-2 * eps) (L + eps))
  change Integrable (fun x : Real => (eps : Complex)⁻¹ *
    (intervalBox 0 eps ⋆[ContinuousLinearMap.mul Complex Complex]
      intervalBox (-2 * eps) (L + eps)) x)
  exact h.const_mul ((eps : Complex)⁻¹)
theorem fourier_logTrapezoid (eps L xi : Real) :
    𝓕 (logTrapezoid eps L) xi =
      (eps : Complex)⁻¹ * 𝓕 (intervalBox 0 eps) xi *
        𝓕 (intervalBox (-2 * eps) (L + eps)) xi := by
  rw [logTrapezoid]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Real)
      ((eps : Complex)⁻¹ •
        (intervalBox 0 eps ⋆[ContinuousLinearMap.mul Complex Complex]
          intervalBox (-2 * eps) (L + eps))) xi = _
  rw [VectorFourier.fourierIntegral_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hconv := Real.fourier_mul_convolution_eq
    (intervalBox_integrable 0 eps)
    (intervalBox_integrable (-2 * eps) (L + eps)) xi
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Real)
      (intervalBox 0 eps ⋆[ContinuousLinearMap.mul Complex Complex]
        intervalBox (-2 * eps) (L + eps)) xi = _ at hconv
  rw [hconv]
  ring
theorem norm_fourier_logTrapezoid_le_length (eps L xi : Real)
    (heps : 0 < eps) (hL : 0 <= L) :
    ‖𝓕 (logTrapezoid eps L) xi‖ <= L + 3 * eps := by
  have horder : -2 * eps <= L + eps := by linarith
  have hsmall : ‖𝓕 (intervalBox 0 eps) xi‖ <= eps := by
    simpa using intervalBox_fourier_norm_le_length 0 eps xi heps.le
  have hlarge : ‖𝓕 (intervalBox (-2 * eps) (L + eps)) xi‖ <= L + 3 * eps := by
    convert intervalBox_fourier_norm_le_length (-2 * eps) (L + eps) xi horder using 1
    ring
  have hinv : ‖(eps : Complex)⁻¹‖ = eps⁻¹ := by
    simp [abs_of_pos heps]
  rw [fourier_logTrapezoid, norm_mul, norm_mul, hinv]
  calc
    eps⁻¹ * ‖𝓕 (intervalBox 0 eps) xi‖ *
        ‖𝓕 (intervalBox (-2 * eps) (L + eps)) xi‖ <=
      eps⁻¹ * eps * (L + 3 * eps) := by gcongr
    _ = L + 3 * eps := by field_simp [heps.ne']
theorem norm_fourier_logTrapezoid_le_inv (eps L xi : Real)
    (heps : 0 < eps) (hL : 0 <= L) (hxi : Ne xi 0) :
    ‖𝓕 (logTrapezoid eps L) xi‖ <= 1 / (Real.pi * |xi|) := by
  have horder : -2 * eps <= L + eps := by linarith
  have hsmall : ‖𝓕 (intervalBox 0 eps) xi‖ <= eps := by
    simpa using intervalBox_fourier_norm_le_length 0 eps xi heps.le
  have hlarge := intervalBox_fourier_norm_le_inv
    (-2 * eps) (L + eps) xi horder hxi
  have hinv : ‖(eps : Complex)⁻¹‖ = eps⁻¹ := by
    simp [abs_of_pos heps]
  rw [fourier_logTrapezoid, norm_mul, norm_mul, hinv]
  calc
    eps⁻¹ * ‖𝓕 (intervalBox 0 eps) xi‖ *
        ‖𝓕 (intervalBox (-2 * eps) (L + eps)) xi‖ <=
      eps⁻¹ * eps * (1 / (Real.pi * |xi|)) := by gcongr
    _ = 1 / (Real.pi * |xi|) := by field_simp [heps.ne']
theorem norm_fourier_logTrapezoid_le_inv_sq (eps L xi : Real)
    (heps : 0 < eps) (hL : 0 <= L) (hxi : Ne xi 0) :
    ‖𝓕 (logTrapezoid eps L) xi‖ <=
      1 / (eps * Real.pi ^ 2 * |xi| ^ 2) := by
  have horder : -2 * eps <= L + eps := by linarith
  have hsmall := intervalBox_fourier_norm_le_inv 0 eps xi heps.le hxi
  have hlarge := intervalBox_fourier_norm_le_inv
    (-2 * eps) (L + eps) xi horder hxi
  have hinv : ‖(eps : Complex)⁻¹‖ = eps⁻¹ := by
    simp [abs_of_pos heps]
  rw [fourier_logTrapezoid, norm_mul, norm_mul, hinv]
  calc
    eps⁻¹ * ‖𝓕 (intervalBox 0 eps) xi‖ *
        ‖𝓕 (intervalBox (-2 * eps) (L + eps)) xi‖ <=
      eps⁻¹ * (1 / (Real.pi * |xi|)) *
        (1 / (Real.pi * |xi|)) := by gcongr
    _ = 1 / (eps * Real.pi ^ 2 * |xi| ^ 2) := by
      field_simp [heps.ne', Real.pi_ne_zero, abs_ne_zero.mpr hxi]
def centerMajorant (A : Real) : Real -> Real :=
  (Icc 0 A⁻¹).indicator fun _ => A
def middleMajorant (A eps : Real) : Real -> Real :=
  (Ioc A⁻¹ eps⁻¹).indicator fun x => x⁻¹
def tailMajorant (eps : Real) : Real -> Real :=
  (Ioi eps⁻¹).indicator fun x => eps⁻¹ * x ^ (-2 : Real)
def positiveSpectralMajorant (A eps : Real) : Real -> Real :=
  centerMajorant A + middleMajorant A eps + tailMajorant eps
def spectralMajorant (A eps : Real) (x : Real) : Real :=
  positiveSpectralMajorant A eps |x|
theorem centerMajorant_integrable (A : Real) : Integrable (centerMajorant A) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
theorem middleMajorant_integrable (A eps : Real) (hA : 0 < A) :
    Integrable (middleMajorant A eps) := by
  have hcontinuous : ContinuousOn (fun x : Real => x⁻¹) (Icc A⁻¹ eps⁻¹) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt ((inv_pos.mpr hA).trans_le hx.1)
  exact IntegrableOn.integrable_indicator
    (hcontinuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
theorem tailMajorant_integrable (eps : Real) (heps : 0 < eps) :
    Integrable (tailMajorant eps) := by
  have htail := integrableOn_Ioi_rpow_of_lt (a := (-2 : Real)) (by norm_num)
    (inv_pos.mpr heps)
  exact IntegrableOn.integrable_indicator (htail.const_mul eps⁻¹) measurableSet_Ioi
theorem positiveSpectralMajorant_integrable (A eps : Real)
    (hA : 0 < A) (heps : 0 < eps) :
    Integrable (positiveSpectralMajorant A eps) := by
  exact ((centerMajorant_integrable A).add (middleMajorant_integrable A eps hA)).add
    (tailMajorant_integrable eps heps)
theorem integral_centerMajorant (A : Real) (hA : 0 < A) :
    ∫ x : Real, centerMajorant A x = 1 := by
  rw [centerMajorant, integral_indicator measurableSet_Icc]
  simp only [integral_const, Measure.real, smul_eq_mul]
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, ENNReal.toReal_ofReal (inv_nonneg.mpr hA.le)]
  field_simp [hA.ne']
theorem integral_middleMajorant (A eps : Real) (hA : 0 < A)
    (heps : 0 < eps) (hepsA : eps <= A) :
    ∫ x : Real, middleMajorant A eps x = Real.log (A / eps) := by
  have hinvle : A⁻¹ <= eps⁻¹ := (inv_le_inv₀ hA heps).2 hepsA
  rw [middleMajorant, integral_indicator measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le hinvle]
  rw [integral_inv_of_pos (inv_pos.mpr hA) (inv_pos.mpr heps)]
  congr 1
  field_simp [hA.ne', heps.ne']
theorem integral_tailMajorant (eps : Real) (heps : 0 < eps) :
    ∫ x : Real, tailMajorant eps x = 1 := by
  rw [tailMajorant, integral_indicator measurableSet_Ioi]
  rw [integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (a := (-2 : Real)) (by norm_num) (inv_pos.mpr heps)]
  norm_num [Real.rpow_neg_one, heps.ne']
theorem integral_positiveSpectralMajorant (A eps : Real) (hA : 0 < A)
    (heps : 0 < eps) (hepsA : eps <= A) :
    ∫ x : Real, positiveSpectralMajorant A eps x = 2 + Real.log (A / eps) := by
  have hc := centerMajorant_integrable A
  have hm := middleMajorant_integrable A eps hA
  have ht := tailMajorant_integrable eps heps
  change ∫ x : Real, (centerMajorant A x + middleMajorant A eps x) +
    tailMajorant eps x = _
  calc
    _ = (∫ x : Real, centerMajorant A x + middleMajorant A eps x) +
        ∫ x : Real, tailMajorant eps x := integral_add (hc.add hm) ht
    _ = ((∫ x : Real, centerMajorant A x) +
          ∫ x : Real, middleMajorant A eps x) +
        ∫ x : Real, tailMajorant eps x := by rw [integral_add hc hm]
    _ = 2 + Real.log (A / eps) := by
      rw [integral_centerMajorant A hA,
        integral_middleMajorant A eps hA heps hepsA,
        integral_tailMajorant eps heps]
      ring
theorem positiveSpectralMajorant_eq_zero_of_nonpos (A eps x : Real)
    (hA : 0 < A) (heps : 0 < eps) (hx : x < 0) :
    positiveSpectralMajorant A eps x = 0 := by
  have hAinv : 0 < A⁻¹ := inv_pos.mpr hA
  have hepsinv : 0 < eps⁻¹ := inv_pos.mpr heps
  have hnotcenter : x ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
    (not_le_of_gt hx) hmem.1
  have hnotmiddle : x ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
    (not_lt_of_ge hAinv.le) (hmem.1.trans hx)
  have hnottail : x ∉ Ioi eps⁻¹ := fun hmem =>
    (not_lt_of_ge hepsinv.le) (hmem.trans hx)
  simp [positiveSpectralMajorant, centerMajorant, middleMajorant,
    tailMajorant, hnotcenter, hnotmiddle, hnottail]
theorem spectralMajorant_integrable (A eps : Real) (hA : 0 < A)
    (heps : 0 < eps) : Integrable (spectralMajorant A eps) := by
  have hpositive := positiveSpectralMajorant_integrable A eps hA heps
  have hright : IntegrableOn (spectralMajorant A eps) (Ioi (0 : Real)) := by
    refine hpositive.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    rw [spectralMajorant, abs_of_pos (mem_Ioi.mp hx)]
  change IntegrableOn (fun x : Real => positiveSpectralMajorant A eps |x|)
    (Ioi (0 : Real)) at hright
  have hleft : IntegrableOn (spectralMajorant A eps) (Iic (0 : Real)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure Real)]
    let m : MeasurableEmbedding fun x : Real => -x := (Homeomorph.neg Real).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa only [Function.comp_def, spectralMajorant, abs_neg, neg_preimage,
      neg_Iic, neg_zero] using
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hright)
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hleft.union hright
theorem integral_spectralMajorant (A eps : Real) (hA : 0 < A)
    (heps : 0 < eps) (hepsA : eps <= A) :
    ∫ x : Real, spectralMajorant A eps x =
      4 + 2 * Real.log (A / eps) := by
  change ∫ x : Real, positiveSpectralMajorant A eps |x| = _
  rw [integral_comp_abs]
  have hrestrict :
      ∫ x : Real in Ioi 0, positiveSpectralMajorant A eps x =
        ∫ x : Real, positiveSpectralMajorant A eps x := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(volume : Measure Real).ae_ne 0] with x hxzero
    by_cases hx : x ∈ Ioi (0 : Real)
    · simp [hx]
    · simp only [Set.indicator_apply, if_neg hx]
      exact (positiveSpectralMajorant_eq_zero_of_nonpos A eps x hA heps
        (lt_of_le_of_ne (not_lt.mp hx) hxzero)).symm
  rw [hrestrict, integral_positiveSpectralMajorant A eps hA heps hepsA]
  ring
theorem norm_fourier_logTrapezoid_le_spectralMajorant (eps L xi : Real)
    (heps : 0 < eps) (hL : 0 <= L) :
    ‖𝓕 (logTrapezoid eps L) xi‖ <= spectralMajorant (L + 3 * eps) eps xi := by
  let A : Real := L + 3 * eps
  have hA : 0 < A := by dsimp [A]; linarith
  have hepsA : eps <= A := by dsimp [A]; linarith
  have hinvle : A⁻¹ <= eps⁻¹ := (inv_le_inv₀ hA heps).2 hepsA
  have hpi : 1 <= Real.pi := by nlinarith [Real.one_le_pi_div_two]
  change ‖𝓕 (logTrapezoid eps L) xi‖ <= spectralMajorant A eps xi
  by_cases hcenter : |xi| <= A⁻¹
  · have hcenterMem : |xi| ∈ Icc (0 : Real) A⁻¹ := ⟨abs_nonneg xi, hcenter⟩
    have hmiddleNot : |xi| ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
      (not_lt_of_ge hcenter) hmem.1
    have htailNot : |xi| ∉ Ioi eps⁻¹ := fun hmem =>
      (not_lt_of_ge (hcenter.trans hinvle)) hmem
    have hbound : ‖𝓕 (logTrapezoid eps L) xi‖ <= A := by
      simpa [A] using norm_fourier_logTrapezoid_le_length eps L xi heps hL
    rw [spectralMajorant]
    simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
      tailMajorant, hcenterMem, hmiddleNot, htailNot] using hbound
  · have hAxi : A⁻¹ < |xi| := lt_of_not_ge hcenter
    by_cases hmiddle : |xi| <= eps⁻¹
    · have hmiddleMem : |xi| ∈ Ioc A⁻¹ eps⁻¹ := ⟨hAxi, hmiddle⟩
      have hcenterNot : |xi| ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) hAxi
      have htailNot : |xi| ∉ Ioi eps⁻¹ := fun hmem =>
        (not_lt_of_ge hmiddle) hmem
      have hy : 0 < |xi| := (inv_pos.mpr hA).trans hAxi
      have hxi : Ne xi 0 := abs_pos.mp hy
      have hpiBound : 1 / (Real.pi * |xi|) <= |xi|⁻¹ := by
        have hyMul : |xi| <= Real.pi * |xi| := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hy.le
        simpa only [one_div] using one_div_le_one_div_of_le hy hyMul
      have hbound := (norm_fourier_logTrapezoid_le_inv eps L xi heps hL hxi).trans
        hpiBound
      rw [spectralMajorant]
      simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
        tailMajorant, hcenterNot, hmiddleMem, htailNot] using hbound
    · have htail : eps⁻¹ < |xi| := lt_of_not_ge hmiddle
      have htailMem : |xi| ∈ Ioi eps⁻¹ := htail
      have hcenterNot : |xi| ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) hAxi
      have hmiddleNot : |xi| ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) htail
      have hy : 0 < |xi| := (inv_pos.mpr heps).trans htail
      have hxi : Ne xi 0 := abs_pos.mp hy
      have hpiSq : 1 <= Real.pi ^ 2 := by nlinarith
      have hden : eps * |xi| ^ 2 <= eps * Real.pi ^ 2 * |xi| ^ 2 := by
        calc
          eps * |xi| ^ 2 = (eps * |xi| ^ 2) * 1 := by ring
          _ <= (eps * |xi| ^ 2) * Real.pi ^ 2 :=
            mul_le_mul_of_nonneg_left hpiSq (mul_nonneg heps.le (sq_nonneg _))
          _ = eps * Real.pi ^ 2 * |xi| ^ 2 := by ring
      have hdenPos : 0 < eps * |xi| ^ 2 := mul_pos heps (sq_pos_of_pos hy)
      have hpiBound :
          1 / (eps * Real.pi ^ 2 * |xi| ^ 2) <= 1 / (eps * |xi| ^ 2) := by
        exact one_div_le_one_div_of_le hdenPos hden
      have hrpow : |xi| ^ (-2 : Real) = (|xi| ^ 2)⁻¹ := by
        calc
          |xi| ^ (-2 : Real) = |xi| ^ (-2 : Int) :=
            Real.rpow_neg_natCast |xi| 2
          _ = (|xi| ^ 2)⁻¹ := by norm_num [zpow_neg]
      have halgebra : 1 / (eps * |xi| ^ 2) = eps⁻¹ * |xi| ^ (-2 : Real) := by
        rw [hrpow]
        field_simp [heps.ne', abs_ne_zero.mpr hxi]
      have hbound := (norm_fourier_logTrapezoid_le_inv_sq eps L xi heps hL hxi).trans
        hpiBound
      rw [spectralMajorant]
      simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
        tailMajorant, hcenterNot, hmiddleNot, htailMem, halgebra, mul_comm] using hbound
theorem fourier_logTrapezoid_integrable (eps L : Real)
    (heps : 0 < eps) (hL : 0 <= L) : Integrable (𝓕 (logTrapezoid eps L)) := by
  have hA : 0 < L + 3 * eps := by linarith
  have hmajorant := spectralMajorant_integrable (L + 3 * eps) eps hA heps
  have hcontinuous : Continuous (𝓕 (logTrapezoid eps L)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL Real).continuous₂ (logTrapezoid_integrable eps L)
  exact hmajorant.mono' hcontinuous.aestronglyMeasurable
    (ae_of_all volume fun xi =>
      norm_fourier_logTrapezoid_le_spectralMajorant eps L xi heps hL)
theorem logTrapezoid_eq_one (eps L x : Real) (heps : 0 < eps)
    (hxlow : -eps <= x) (hxhigh : x <= L + eps) :
    logTrapezoid eps L x = 1 := by
  have hintegrand :
      (fun t : Real => intervalBox 0 eps t *
        intervalBox (-2 * eps) (L + eps) (x - t)) = intervalBox 0 eps := by
    funext t
    by_cases ht : t ∈ Icc (0 : Real) eps
    · have hxtlow : -2 * eps <= x - t := by
        rcases ht with ⟨htlow, hthigh⟩
        linarith
      have hxthigh : x - t <= L + eps := by
        rcases ht with ⟨htlow, hthigh⟩
        linarith
      have hxt : x - t ∈ Icc (-2 * eps) (L + eps) := ⟨hxtlow, hxthigh⟩
      simp only [intervalBox, Set.indicator_apply, if_pos ht, if_pos hxt, one_mul]
    · simp only [intervalBox, Set.indicator_apply, if_neg ht, zero_mul]
  change (eps : Complex)⁻¹ *
      (∫ t : Real, intervalBox 0 eps t *
        intervalBox (-2 * eps) (L + eps) (x - t)) = 1
  rw [hintegrand, integral_intervalBox 0 eps heps.le]
  norm_num [heps.ne']
theorem logTrapezoid_eq_zero_of_gt (eps L x : Real)
    (hx : L + 2 * eps < x) : logTrapezoid eps L x = 0 := by
  have hintegrand :
      (fun t : Real => intervalBox 0 eps t *
        intervalBox (-2 * eps) (L + eps) (x - t)) = 0 := by
    funext t
    by_cases ht : t ∈ Icc (0 : Real) eps
    · have hxt : L + eps < x - t := by
        rcases ht with ⟨htlow, hthigh⟩
        linarith
      have hnot : x - t ∉ Icc (-2 * eps) (L + eps) := fun hmem =>
        (not_le_of_gt hxt) hmem.2
      simp only [intervalBox, Set.indicator_apply, if_pos ht, if_neg hnot, mul_zero]
      rfl
    · simp only [intervalBox, Set.indicator_apply, if_neg ht, zero_mul]
      rfl
  change (eps : Complex)⁻¹ *
      (∫ t : Real, intervalBox 0 eps t *
        intervalBox (-2 * eps) (L + eps) (x - t)) = 0
  rw [hintegrand]
  simp
theorem continuousAt_logTrapezoid_of_mem_plateau (eps L x : Real)
    (heps : 0 < eps) (hxlow : -eps < x) (hxhigh : x < L + eps) :
    ContinuousAt (logTrapezoid eps L) x := by
  apply (continuousAt_const : ContinuousAt (fun _ : Real => (1 : Complex)) x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hxlow, hxhigh⟩] with y hy
  exact logTrapezoid_eq_one eps L y heps hy.1.le hy.2.le
theorem continuousAt_logTrapezoid_of_gt (eps L x : Real)
    (hx : L + 2 * eps < x) : ContinuousAt (logTrapezoid eps L) x := by
  apply (continuousAt_const : ContinuousAt (fun _ : Real => (0 : Complex)) x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact logTrapezoid_eq_zero_of_gt eps L y hy
theorem logTrapezoid_fourier_inversion (eps L x : Real)
    (heps : 0 < eps) (hL : 0 <= L)
    (hcontinuous : ContinuousAt (logTrapezoid eps L) x) :
    logTrapezoid eps L x =
      ∫ xi : Real, Real.fourierChar (xi * x) • 𝓕 (logTrapezoid eps L) xi := by
  have hinversion := (logTrapezoid_integrable eps L).fourierInv_fourier_eq
    (fourier_logTrapezoid_integrable eps L heps hL) hcontinuous
  rw [Real.fourierInv_eq] at hinversion
  simpa [mul_comm] using hinversion.symm
end BombieriVinogradov.LogCutoff
end
end

section
noncomputable section
open Complex MeasureTheory Real Set
open scoped FourierTransform
namespace BombieriVinogradov.LogCutoff
def integerLogGap (Y : Nat) : Real :=
  Real.log ((Y + 1 : Nat) : Real) - Real.log (Y : Real)
def integerLogEpsilon (Y : Nat) : Real :=
  integerLogGap Y / 4
def integerLogCutoff (Y : Nat) : Real -> Complex :=
  logTrapezoid (integerLogEpsilon Y) (Real.log (Y : Real))
theorem integerLogGap_pos (Y : Nat) (hY : 1 <= Y) : 0 < integerLogGap Y := by
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hsuccpos : 0 < ((Y + 1 : Nat) : Real) := by positivity
  have hlt : (Y : Real) < ((Y + 1 : Nat) : Real) := by exact_mod_cast Nat.lt_succ_self Y
  exact sub_pos.mpr (Real.strictMonoOn_log hYpos hsuccpos hlt)
theorem integerLogEpsilon_pos (Y : Nat) (hY : 1 <= Y) :
    0 < integerLogEpsilon Y := by
  exact div_pos (integerLogGap_pos Y hY) (by norm_num)
theorem log_nat_nonneg (Y : Nat) (hY : 1 <= Y) : 0 <= Real.log (Y : Real) := by
  exact Real.log_nonneg (by exact_mod_cast hY)
theorem integerLogCutoff_eq_one (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) (hkY : k <= Y) :
    integerLogCutoff Y (Real.log (k : Real)) = 1 := by
  have heps := integerLogEpsilon_pos Y hY
  have hkpos : 0 < (k : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hlogk : 0 <= Real.log (k : Real) := Real.log_nonneg (by exact_mod_cast hk)
  have hlogle : Real.log (k : Real) <= Real.log (Y : Real) :=
    Real.strictMonoOn_log.monotoneOn hkpos hYpos (by exact_mod_cast hkY)
  apply logTrapezoid_eq_one
  · exact heps
  · linarith
  · linarith
theorem integerLogCutoff_eq_zero (Y k : Nat) (hY : 1 <= Y)
    (hk : Y + 1 <= k) :
    integerLogCutoff Y (Real.log (k : Real)) = 0 := by
  have heps := integerLogEpsilon_pos Y hY
  have hsuccpos : 0 < ((Y + 1 : Nat) : Real) := by positivity
  have hkpos : 0 < (k : Real) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.zero_lt_succ Y) hk)
  have hlogle : Real.log ((Y + 1 : Nat) : Real) <= Real.log (k : Real) :=
    Real.strictMonoOn_log.monotoneOn hsuccpos hkpos (by exact_mod_cast hk)
  apply logTrapezoid_eq_zero_of_gt
  calc
    Real.log (Y : Real) + 2 * integerLogEpsilon Y <
        Real.log (Y : Real) + 4 * integerLogEpsilon Y := by linarith
    _ = Real.log ((Y + 1 : Nat) : Real) := by
      rw [integerLogEpsilon, integerLogGap]
      ring
    _ <= Real.log (k : Real) := hlogle
theorem continuousAt_integerLogCutoff (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) :
    ContinuousAt (integerLogCutoff Y) (Real.log (k : Real)) := by
  have heps := integerLogEpsilon_pos Y hY
  have hkpos : 0 < (k : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hlogk : 0 <= Real.log (k : Real) := Real.log_nonneg (by exact_mod_cast hk)
  by_cases hkY : k <= Y
  · have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
    have hlogle : Real.log (k : Real) <= Real.log (Y : Real) :=
      Real.strictMonoOn_log.monotoneOn hkpos hYpos (by exact_mod_cast hkY)
    apply continuousAt_logTrapezoid_of_mem_plateau
    · exact heps
    · linarith
    · linarith
  · have hsucc : Y + 1 <= k := Nat.add_one_le_iff.mpr (Nat.lt_of_not_ge hkY)
    have hsuccpos : 0 < ((Y + 1 : Nat) : Real) := by positivity
    have hlogle : Real.log ((Y + 1 : Nat) : Real) <= Real.log (k : Real) :=
      Real.strictMonoOn_log.monotoneOn hsuccpos hkpos (by exact_mod_cast hsucc)
    apply continuousAt_logTrapezoid_of_gt
    calc
      Real.log (Y : Real) + 2 * integerLogEpsilon Y <
          Real.log (Y : Real) + 4 * integerLogEpsilon Y := by linarith
      _ = Real.log ((Y + 1 : Nat) : Real) := by
        rw [integerLogEpsilon, integerLogGap]
        ring
      _ <= Real.log (k : Real) := hlogle
theorem integerLogCutoff_indicator (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) :
    integerLogCutoff Y (Real.log (k : Real)) = if k <= Y then 1 else 0 := by
  split_ifs with hkY
  · exact integerLogCutoff_eq_one Y k hY hk hkY
  · exact integerLogCutoff_eq_zero Y k hY
      (Nat.add_one_le_iff.mpr (Nat.lt_of_not_ge hkY))
theorem integerLogCutoff_fourier_inversion (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) :
    integerLogCutoff Y (Real.log (k : Real)) =
      ∫ xi : Real, Real.fourierChar (xi * Real.log (k : Real)) •
        𝓕 (integerLogCutoff Y) xi := by
  exact logTrapezoid_fourier_inversion
    (integerLogEpsilon Y) (Real.log (Y : Real)) (Real.log (k : Real))
    (integerLogEpsilon_pos Y hY) (log_nat_nonneg Y hY)
    (continuousAt_integerLogCutoff Y k hY hk)
theorem integerIndicator_fourier_representation (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) :
    (if k <= Y then 1 else 0 : Complex) =
      ∫ xi : Real, Real.fourierChar (xi * Real.log (k : Real)) •
        𝓕 (integerLogCutoff Y) xi := by
  rw [← integerLogCutoff_fourier_inversion Y k hY hk]
  exact (integerLogCutoff_indicator Y k hY hk).symm
theorem fourier_integerLogCutoff_integrable (Y : Nat) (hY : 1 <= Y) :
    Integrable (𝓕 (integerLogCutoff Y)) := by
  exact fourier_logTrapezoid_integrable
    (integerLogEpsilon Y) (Real.log (Y : Real))
    (integerLogEpsilon_pos Y hY) (log_nat_nonneg Y hY)
theorem one_div_succ_le_integerLogGap (Y : Nat) (hY : 1 <= Y) :
    1 / ((Y : Real) + 1) <= integerLogGap Y := by
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hgap : integerLogGap Y = Real.log (1 + ((Y : Real))⁻¹) := by
    rw [integerLogGap, ← Real.log_div (by positivity) hYpos.ne']
    congr 1
    push_cast
    field_simp [hYpos.ne']
  rw [hgap]
  apply (show 1 / ((Y : Real) + 1) <=
    2 * ((Y : Real))⁻¹ / (((Y : Real))⁻¹ + 2) by
      field_simp [hYpos.ne']
      nlinarith).trans
  exact Real.le_log_one_add_of_nonneg (inv_nonneg.mpr hYpos.le)
theorem integerLogCutoff_ratio_le (Y : Nat) (hY : 1 <= Y) :
    (Real.log (Y : Real) + 3 * integerLogEpsilon Y) / integerLogEpsilon Y <=
      7 * ((Y : Real) + 1) ^ 2 := by
  let y : Real := Y
  let gap : Real := integerLogGap Y
  have hy : 1 <= y := by
    dsimp [y]
    exact_mod_cast hY
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hgap : 0 < gap := by exact integerLogGap_pos Y hY
  have hgapLower : 1 / (y + 1) <= gap := by
    simpa [y, gap] using one_div_succ_le_integerLogGap Y hY
  have hgapInv : gap⁻¹ <= y + 1 := by
    have h := (inv_le_inv₀ hgap (one_div_pos.mpr (by linarith))).2 hgapLower
    simpa [one_div] using h
  have hlogle : Real.log y <= y :=
    (Real.log_le_sub_one_of_pos hypos).trans (by linarith)
  have hproduct : Real.log y * gap⁻¹ <= y * (y + 1) := by
    exact mul_le_mul hlogle hgapInv (inv_nonneg.mpr hgap.le) hypos.le
  have hratio :
      (Real.log y + 3 * (gap / 4)) / (gap / 4) =
        4 * (Real.log y * gap⁻¹) + 3 := by
    field_simp [hgap.ne']
  change (Real.log y + 3 * (gap / 4)) / (gap / 4) <= 7 * (y + 1) ^ 2
  rw [hratio]
  nlinarith [sq_nonneg (y + 1)]
theorem log_integerLogCutoff_ratio_le (Y : Nat) (hY : 1 <= Y) :
    Real.log ((Real.log (Y : Real) + 3 * integerLogEpsilon Y) /
      integerLogEpsilon Y) <= 6 + 2 * Real.log ((Y : Real) + 1) := by
  have heps := integerLogEpsilon_pos Y hY
  have hL := log_nat_nonneg Y hY
  have hratioPos : 0 <
      (Real.log (Y : Real) + 3 * integerLogEpsilon Y) /
        integerLogEpsilon Y := div_pos (by linarith) heps
  have htargetPos : 0 < 7 * ((Y : Real) + 1) ^ 2 := by positivity
  have hlog := Real.strictMonoOn_log.monotoneOn hratioPos htargetPos
    (integerLogCutoff_ratio_le Y hY)
  have hlogSeven : Real.log (7 : Real) <= 6 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 7 by norm_num)
    norm_num at h ⊢
    exact h
  calc
    Real.log ((Real.log (Y : Real) + 3 * integerLogEpsilon Y) /
        integerLogEpsilon Y) <= Real.log (7 * ((Y : Real) + 1) ^ 2) := hlog
    _ = Real.log 7 + 2 * Real.log ((Y : Real) + 1) := by
      rw [Real.log_mul (by norm_num : Ne (7 : Real) 0)
        (by positivity : Ne (((Y : Real) + 1) ^ 2) 0)]
      rw [Real.log_pow]
      norm_num
    _ <= 6 + 2 * Real.log ((Y : Real) + 1) := by linarith
end BombieriVinogradov.LogCutoff
end
end

section
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.LogCutoff
theorem positiveCharacterSum_eq_sum_nat (a : Nat -> Complex) (M q : Nat)
    (chi : DirichletCharacter Complex q) :
    positiveCharacterSum a M q chi =
      ∑ m ∈ Icc 1 M, a m * chi (m : ZMod q) := by
  unfold positiveCharacterSum intervalCharacterSum
  apply Finset.sum_bij (fun n _ => n.toNat)
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hnpos : (0 : Int) < n := by omega
    have hnle : n <= (M : Int) := by omega
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr fun hzero =>
        (not_le_of_gt hnpos) (Int.toNat_eq_zero.mp hzero)
    · have hcast : (n.toNat : Int) <= (M : Int) := by
        simpa [Int.toNat_of_nonneg hnpos.le] using hnle
      exact_mod_cast hcast
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_Ioc] at hn₁ hn₂
    have hn₁pos : (0 : Int) < n₁ := by omega
    have hn₂pos : (0 : Int) < n₂ := by omega
    calc
      n₁ = (n₁.toNat : Int) := (Int.toNat_of_nonneg hn₁pos.le).symm
      _ = (n₂.toNat : Int) := by exact_mod_cast heq
      _ = n₂ := Int.toNat_of_nonneg hn₂pos.le
  · intro m hm
    refine ⟨(m : Int), ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      constructor
      · exact_mod_cast (show 0 < m from (Finset.mem_Icc.mp hm).1)
      · simpa using (show (m : Int) <= (M : Int) by
          exact_mod_cast (Finset.mem_Icc.mp hm).2)
    · simp
  · intro n hn
    have hnpos : (0 : Int) <= n := by
      have := Finset.mem_Ioc.mp hn
      omega
    rw [show n = (n.toNat : Int) by exact (Int.toNat_of_nonneg hnpos).symm]
    simp [positiveIntervalCoefficients]
theorem positiveCoefficientMass_eq_coefficientMass (a : Nat -> Complex) (M : Nat) :
    positiveCoefficientMass a M = coefficientMass a M := by
  unfold positiveCoefficientMass coefficientMass
  apply Finset.sum_bij (fun n _ => n.toNat)
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hnpos : (0 : Int) < n := by omega
    have hnle : n <= (M : Int) := by omega
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr fun hzero =>
        (not_le_of_gt hnpos) (Int.toNat_eq_zero.mp hzero)
    · have hcast : (n.toNat : Int) <= (M : Int) := by
        simpa [Int.toNat_of_nonneg hnpos.le] using hnle
      exact_mod_cast hcast
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_Ioc] at hn₁ hn₂
    have hn₁pos : (0 : Int) < n₁ := by omega
    have hn₂pos : (0 : Int) < n₂ := by omega
    calc
      n₁ = (n₁.toNat : Int) := (Int.toNat_of_nonneg hn₁pos.le).symm
      _ = (n₂.toNat : Int) := by exact_mod_cast heq
      _ = n₂ := Int.toNat_of_nonneg hn₂pos.le
  · intro m hm
    refine ⟨(m : Int), ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      constructor
      · exact_mod_cast (show 0 < m from (Finset.mem_Icc.mp hm).1)
      · simpa using (show (m : Int) <= (M : Int) by
          exact_mod_cast (Finset.mem_Icc.mp hm).2)
    · simp
  · intro n hn
    simp [positiveIntervalCoefficients]
def fourierTwist (xi : Real) (a : Nat -> Complex) (m : Nat) : Complex :=
  Real.fourierChar (xi * Real.log (m : Real)) • a m
theorem norm_fourierTwist (xi : Real) (a : Nat -> Complex) (m : Nat) :
    ‖fourierTwist xi a m‖ = ‖a m‖ := by
  simp [fourierTwist, Circle.norm_smul]
theorem coefficientMass_fourierTwist (xi : Real) (a : Nat -> Complex) (M : Nat) :
    coefficientMass (fourierTwist xi a) M = coefficientMass a M := by
  simp [coefficientMass, norm_fourierTwist]
theorem positiveCoefficientMass_fourierTwist
    (xi : Real) (a : Nat -> Complex) (M : Nat) :
    positiveCoefficientMass (fourierTwist xi a) M = positiveCoefficientMass a M := by
  rw [positiveCoefficientMass_eq_coefficientMass,
    coefficientMass_fourierTwist,
    positiveCoefficientMass_eq_coefficientMass]
theorem fourierChar_log_mul (xi : Real) (m n : Nat)
    (hm : 1 <= m) (hn : 1 <= n) :
    Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) =
      Real.fourierChar (xi * Real.log (m : Real)) *
        Real.fourierChar (xi * Real.log (n : Real)) := by
  have hm0 : Ne (m : Real) 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hm))
  have hn0 : Ne (n : Real) 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))
  push_cast
  rw [Real.log_mul hm0 hn0]
  rw [mul_add, AddChar.map_add_eq_mul]
theorem bilinearCharacterProduct_fourierTwist (xi : Real)
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b) M N q chi =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
          (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
  rw [bilinearCharacterProduct, positiveCharacterSum_eq_sum_nat,
    positiveCharacterSum_eq_sum_nat]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hm1 : 1 <= m := (Finset.mem_Icc.mp hm).1
  have hn1 : 1 <= n := (Finset.mem_Icc.mp hn).1
  have hchi : chi ((m * n : Nat) : ZMod q) =
      chi (m : ZMod q) * chi (n : ZMod q) := by
    rw [show ((m * n : Nat) : ZMod q) = (m : ZMod q) * (n : ZMod q) by
      push_cast
      rfl]
    exact map_mul chi _ _
  rw [fourierChar_log_mul xi m n hm1 hn1]
  simp only [fourierTwist, Circle.smul_def, hchi, Circle.coe_mul]
  ring
theorem fourierCutoffTerm_integrable (Y k : Nat) (hY : 1 <= Y)
    (c : Complex) :
    Integrable (fun xi : Real =>
      (Real.fourierChar (xi * Real.log (k : Real)) •
        𝓕 (integerLogCutoff Y) xi) * c) := by
  have hcontinuous : Continuous (fun xi : Real =>
      Real.fourierChar (xi * Real.log (k : Real))) := by
    fun_prop
  have hfourier := fourier_integerLogCutoff_integrable Y hY
  have hproduct : Integrable (fun xi : Real =>
      Real.fourierChar (xi * Real.log (k : Real)) •
        𝓕 (integerLogCutoff Y) xi) := by
    simp_rw [← integrable_norm_iff
      (hcontinuous.aestronglyMeasurable.fun_smul hfourier.1),
      Circle.norm_smul]
    exact hfourier.norm
  exact hproduct.mul_const c
theorem restrictedBilinearCharacterSum_fourier (a b : Nat -> Complex)
    (M N Y q : Nat) (chi : DirichletCharacter Complex q) (hY : 1 <= Y) :
    restrictedBilinearCharacterSum a b M N Y q chi =
      ∫ xi : Real, 𝓕 (integerLogCutoff Y) xi *
        bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
          M N q chi := by
  rw [restrictedBilinearCharacterSum]
  calc
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        if m * n <= Y then a m * b n * chi ((m * n : Nat) : ZMod q) else 0) =
        ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
          (if m * n <= Y then 1 else 0 : Complex) *
            (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
          (∫ xi : Real,
            Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
              𝓕 (integerLogCutoff Y) xi) *
            (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      rw [integerIndicator_fourier_representation Y (m * n) hY]
      exact Nat.mul_pos (Nat.zero_lt_of_lt (Finset.mem_Icc.mp hm).1)
        (Nat.zero_lt_of_lt (Finset.mem_Icc.mp hn).1)
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
          ∫ xi : Real,
            (Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
              𝓕 (integerLogCutoff Y) xi) *
              (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
      simp_rw [integral_mul_const]
    _ = ∫ xi : Real, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
          (Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
            𝓕 (integerLogCutoff Y) xi) *
            (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
      rw [integral_finsetSum]
      · congr 1
        funext m
        rw [integral_finsetSum]
        intro n hn
        exact fourierCutoffTerm_integrable Y (m * n) hY _
      · intro m hm
        exact integrable_finsetSum (Icc 1 N) (fun n hn =>
          fourierCutoffTerm_integrable Y (m * n) hY _)
    _ = ∫ xi : Real, 𝓕 (integerLogCutoff Y) xi *
        bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
          M N q chi := by
      apply integral_congr_ae
      filter_upwards with xi
      rw [bilinearCharacterProduct_fourierTwist]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Circle.smul_def]
      ring
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LogCutoff
theorem integerLogGap_eq_log_ratio (Y : Nat) (hY : 1 <= Y) :
    integerLogGap Y = Real.log (((Y + 1 : Nat) : Real) / (Y : Real)) := by
  have hY0 : Ne (Y : Real) 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hY))
  rw [integerLogGap, Real.log_div (by positivity) hY0]
theorem integerLogEpsilon_antitone {Y X : Nat} (hY : 1 <= Y) (hYX : Y <= X) :
    integerLogEpsilon X <= integerLogEpsilon Y := by
  have hX : 1 <= X := hY.trans hYX
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hXpos : 0 < (X : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hX)
  have hratio : (((X + 1 : Nat) : Real) / (X : Real)) <=
      (((Y + 1 : Nat) : Real) / (Y : Real)) := by
    rw [div_le_div_iff₀ hXpos hYpos]
    push_cast
    nlinarith [show (Y : Real) <= (X : Real) by exact_mod_cast hYX]
  have hratioPos : 0 < (((X + 1 : Nat) : Real) / (X : Real)) := by positivity
  have hlog := Real.log_le_log hratioPos hratio
  rw [← integerLogGap_eq_log_ratio X hX,
    ← integerLogGap_eq_log_ratio Y hY] at hlog
  unfold integerLogEpsilon
  linarith
theorem integerLogAmplitude_monotone {Y X : Nat}
    (hY : 1 <= Y) (hYX : Y <= X) :
    Real.log (Y : Real) + 3 * integerLogEpsilon Y <=
      Real.log (X : Real) + 3 * integerLogEpsilon X := by
  have hX : 1 <= X := hY.trans hYX
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hXpos : 0 < (X : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hX)
  have hlogY : Real.log (Y : Real) <= Real.log (X : Real) :=
    Real.strictMonoOn_log.monotoneOn hYpos hXpos (by exact_mod_cast hYX)
  have hlogSucc : Real.log ((Y + 1 : Nat) : Real) <=
      Real.log ((X + 1 : Nat) : Real) := by
    exact Real.strictMonoOn_log.monotoneOn
      (show 0 < ((Y + 1 : Nat) : Real) by positivity)
      (show 0 < ((X + 1 : Nat) : Real) by positivity)
      (by exact_mod_cast Nat.add_le_add_right hYX 1)
  unfold integerLogEpsilon integerLogGap
  linarith
theorem norm_fourier_integerLogCutoff_le_commonSpectralMajorant
    {Y X : Nat} (hY : 1 <= Y) (hYX : Y <= X) (xi : Real) :
    ‖𝓕 (integerLogCutoff Y) xi‖ <=
      spectralMajorant
        (Real.log (X : Real) + 3 * integerLogEpsilon X)
        (integerLogEpsilon X) xi := by
  let A : Real := Real.log (X : Real) + 3 * integerLogEpsilon X
  let eps : Real := integerLogEpsilon X
  have hX : 1 <= X := hY.trans hYX
  have hepsY := integerLogEpsilon_pos Y hY
  have heps : 0 < eps := by simpa [eps] using integerLogEpsilon_pos X hX
  have hLY := log_nat_nonneg Y hY
  have hA : 0 < A := by
    dsimp [A, eps]
    linarith [integerLogEpsilon_pos X hX, log_nat_nonneg X hX]
  have hepsA : eps <= A := by
    dsimp [A, eps]
    linarith [integerLogEpsilon_pos X hX, log_nat_nonneg X hX]
  have hAmplitude : Real.log (Y : Real) + 3 * integerLogEpsilon Y <= A := by
    simpa [A] using integerLogAmplitude_monotone hY hYX
  have hepsOrder : eps <= integerLogEpsilon Y := by
    simpa [eps] using integerLogEpsilon_antitone hY hYX
  have hinvle : A⁻¹ <= eps⁻¹ := (inv_le_inv₀ hA heps).2 hepsA
  have hpi : 1 <= Real.pi := by nlinarith [Real.one_le_pi_div_two]
  change ‖𝓕 (logTrapezoid (integerLogEpsilon Y)
    (Real.log (Y : Real))) xi‖ <= spectralMajorant A eps xi
  by_cases hcenter : |xi| <= A⁻¹
  · have hcenterMem : |xi| ∈ Icc (0 : Real) A⁻¹ := ⟨abs_nonneg xi, hcenter⟩
    have hmiddleNot : |xi| ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
      (not_lt_of_ge hcenter) hmem.1
    have htailNot : |xi| ∉ Ioi eps⁻¹ := fun hmem =>
      (not_lt_of_ge (hcenter.trans hinvle)) hmem
    have hbound := norm_fourier_logTrapezoid_le_length
      (integerLogEpsilon Y) (Real.log (Y : Real)) xi hepsY hLY
    rw [spectralMajorant]
    simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
      tailMajorant, hcenterMem, hmiddleNot, htailNot] using hbound.trans hAmplitude
  · have hAxi : A⁻¹ < |xi| := lt_of_not_ge hcenter
    by_cases hmiddle : |xi| <= eps⁻¹
    · have hmiddleMem : |xi| ∈ Ioc A⁻¹ eps⁻¹ := ⟨hAxi, hmiddle⟩
      have hcenterNot : |xi| ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) hAxi
      have htailNot : |xi| ∉ Ioi eps⁻¹ := fun hmem =>
        (not_lt_of_ge hmiddle) hmem
      have hy : 0 < |xi| := (inv_pos.mpr hA).trans hAxi
      have hxi : Ne xi 0 := abs_pos.mp hy
      have hpiBound : 1 / (Real.pi * |xi|) <= |xi|⁻¹ := by
        have hyMul : |xi| <= Real.pi * |xi| := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hy.le
        simpa only [one_div] using one_div_le_one_div_of_le hy hyMul
      have hbound := (norm_fourier_logTrapezoid_le_inv
        (integerLogEpsilon Y) (Real.log (Y : Real)) xi hepsY hLY hxi).trans hpiBound
      rw [spectralMajorant]
      simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
        tailMajorant, hcenterNot, hmiddleMem, htailNot] using hbound
    · have htail : eps⁻¹ < |xi| := lt_of_not_ge hmiddle
      have htailMem : |xi| ∈ Ioi eps⁻¹ := htail
      have hcenterNot : |xi| ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) hAxi
      have hmiddleNot : |xi| ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) htail
      have hy : 0 < |xi| := (inv_pos.mpr heps).trans htail
      have hxi : Ne xi 0 := abs_pos.mp hy
      have hpiSq : 1 <= Real.pi ^ 2 := by nlinarith
      have hden : eps * |xi| ^ 2 <=
          integerLogEpsilon Y * Real.pi ^ 2 * |xi| ^ 2 := by
        calc
          eps * |xi| ^ 2 <= integerLogEpsilon Y * |xi| ^ 2 :=
            mul_le_mul_of_nonneg_right hepsOrder (sq_nonneg _)
          _ = (integerLogEpsilon Y * |xi| ^ 2) * 1 := by ring
          _ <= (integerLogEpsilon Y * |xi| ^ 2) * Real.pi ^ 2 :=
            mul_le_mul_of_nonneg_left hpiSq
              (mul_nonneg hepsY.le (sq_nonneg _))
          _ = integerLogEpsilon Y * Real.pi ^ 2 * |xi| ^ 2 := by ring
      have hdenPos : 0 < eps * |xi| ^ 2 := mul_pos heps (sq_pos_of_pos hy)
      have hpiBound :
          1 / (integerLogEpsilon Y * Real.pi ^ 2 * |xi| ^ 2) <=
            1 / (eps * |xi| ^ 2) := by
        exact one_div_le_one_div_of_le hdenPos hden
      have hrpow : |xi| ^ (-2 : Real) = (|xi| ^ 2)⁻¹ := by
        calc
          |xi| ^ (-2 : Real) = |xi| ^ (-2 : Int) :=
            Real.rpow_neg_natCast |xi| 2
          _ = (|xi| ^ 2)⁻¹ := by norm_num [zpow_neg]
      have halgebra : 1 / (eps * |xi| ^ 2) =
          eps⁻¹ * |xi| ^ (-2 : Real) := by
        rw [hrpow]
        field_simp [heps.ne', abs_ne_zero.mpr hxi]
      have hbound := (norm_fourier_logTrapezoid_le_inv_sq
        (integerLogEpsilon Y) (Real.log (Y : Real)) xi hepsY hLY hxi).trans hpiBound
      rw [spectralMajorant]
      simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
        tailMajorant, hcenterNot, hmiddleNot, htailMem, halgebra, mul_comm] using hbound
theorem spectralMajorant_nonneg (A eps xi : Real)
    (hA : 0 <= A) (heps : 0 <= eps) :
    0 <= spectralMajorant A eps xi := by
  rw [spectralMajorant, positiveSpectralMajorant, centerMajorant,
    middleMajorant, tailMajorant]
  simp only [Pi.add_apply, Set.indicator_apply]
  split_ifs <;> positivity
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.LogCutoff
theorem norm_positiveCharacterSum_fourierTwist_le (xi : Real)
    (a : Nat -> Complex) (M q : Nat) (chi : DirichletCharacter Complex q) :
    ‖positiveCharacterSum (fourierTwist xi a) M q chi‖ <=
      ∑ m ∈ Icc 1 M, ‖a m‖ := by
  rw [positiveCharacterSum_eq_sum_nat]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [norm_mul, norm_fourierTwist]
  exact mul_le_of_le_one_right (norm_nonneg _) (chi.norm_le_one _)
theorem norm_bilinearCharacterProduct_fourierTwist_le (xi : Real)
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
      M N q chi‖ <=
      (∑ m ∈ Icc 1 M, ‖a m‖) * (∑ n ∈ Icc 1 N, ‖b n‖) := by
  rw [bilinearCharacterProduct, norm_mul]
  exact mul_le_mul
    (norm_positiveCharacterSum_fourierTwist_le xi a M q chi)
    (norm_positiveCharacterSum_fourierTwist_le xi b N q chi)
    (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
theorem continuous_bilinearCharacterProduct_fourierTwist
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    Continuous (fun xi : Real =>
      bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
        M N q chi) := by
  rw [show (fun xi : Real =>
      bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
        M N q chi) = fun xi : Real =>
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
          (a m * b n * chi ((m * n : Nat) : ZMod q)) by
    funext xi
    exact bilinearCharacterProduct_fourierTwist xi a b M N q chi]
  fun_prop
theorem commonSpectralBilinearIntegrable (X : Nat) (hX : 1 <= X)
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    Integrable (fun xi : Real =>
      spectralMajorant
          (Real.log (X : Real) + 3 * integerLogEpsilon X)
          (integerLogEpsilon X) xi *
        ‖bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
          M N q chi‖) := by
  have heps := integerLogEpsilon_pos X hX
  have hA : 0 < Real.log (X : Real) + 3 * integerLogEpsilon X := by
    linarith [log_nat_nonneg X hX]
  have hmajorant := spectralMajorant_integrable
    (Real.log (X : Real) + 3 * integerLogEpsilon X)
    (integerLogEpsilon X) hA heps
  have hmeas : AEStronglyMeasurable (fun xi : Real =>
      ‖bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
        M N q chi‖) :=
    (continuous_bilinearCharacterProduct_fourierTwist a b M N q chi).norm
      |>.aestronglyMeasurable
  exact hmajorant.mul_bdd hmeas (Filter.Eventually.of_forall fun xi =>
    by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        norm_bilinearCharacterProduct_fourierTwist_le xi a b M N q chi)
theorem fourierBilinearIntegrable (Y : Nat) (hY : 1 <= Y)
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    Integrable (fun xi : Real =>
      𝓕 (integerLogCutoff Y) xi *
        bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
          M N q chi) := by
  have hfourier := fourier_integerLogCutoff_integrable Y hY
  have hmeas : AEStronglyMeasurable (fun xi : Real =>
      bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
        M N q chi) :=
    (continuous_bilinearCharacterProduct_fourierTwist a b M N q chi)
      |>.aestronglyMeasurable
  exact hfourier.mul_bdd hmeas (Filter.Eventually.of_forall fun xi =>
    norm_bilinearCharacterProduct_fourierTwist_le xi a b M N q chi)
theorem maximalBilinearNorm_le_commonIntegral
    (X M N : Nat) (a b : Nat -> Complex) (q : Nat)
    (chi : DirichletCharacter Complex q) (hX : 2 <= X) :
    maximalBilinearNorm a b M N X chi <=
      ∫ xi : Real,
        spectralMajorant
            (Real.log (X : Real) + 3 * integerLogEpsilon X)
            (integerLogEpsilon X) xi *
          ‖bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
            M N q chi‖ := by
  have hX1 : 1 <= X := le_trans (by norm_num) hX
  have hepsX := integerLogEpsilon_pos X hX1
  have hAX : 0 <= Real.log (X : Real) + 3 * integerLogEpsilon X := by
    have := log_nat_nonneg X hX1
    positivity
  unfold maximalBilinearNorm
  apply Finset.sup'_le (by simp) _
  intro Y hYrange
  have hYX : Y <= X := Nat.le_of_lt_succ (Finset.mem_range.mp hYrange)
  by_cases hYzero : Y = 0
  · subst Y
    have hrestricted : restrictedBilinearCharacterSum a b M N 0 q chi = 0 := by
      rw [restrictedBilinearCharacterSum]
      apply Finset.sum_eq_zero
      intro m hm
      apply Finset.sum_eq_zero
      intro n hn
      have hmpos : 0 < m := Nat.zero_lt_of_lt (Finset.mem_Icc.mp hm).1
      have hnpos : 0 < n := Nat.zero_lt_of_lt (Finset.mem_Icc.mp hn).1
      simp [Nat.not_le_of_lt (Nat.mul_pos hmpos hnpos)]
    rw [hrestricted, norm_zero]
    apply integral_nonneg
    intro xi
    exact mul_nonneg (spectralMajorant_nonneg _ _ _ hAX hepsX.le) (norm_nonneg _)
  · have hY1 : 1 <= Y := Nat.one_le_iff_ne_zero.mpr hYzero
    rw [restrictedBilinearCharacterSum_fourier a b M N Y q chi hY1]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono
      (fourierBilinearIntegrable Y hY1 a b M N q chi).norm
      (commonSpectralBilinearIntegrable X hX1 a b M N q chi)
    intro xi
    simpa only [norm_mul] using
      mul_le_mul_of_nonneg_right
        (norm_fourier_integerLogCutoff_le_commonSpectralMajorant hY1 hYX xi)
        (norm_nonneg (bilinearCharacterProduct
          (fourierTwist xi a) (fourierTwist xi b) M N q chi))
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.LogCutoff

structure Fam where
  T : Type
  s : Finset T
  w : T → ℝ
  q : T → ℕ
  chi : ∀ t, DirichletCharacter ℂ (q t)
  hw : ∀ t, 0 ≤ w t

def Fam.mean (F : Fam) (G : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ) : ℝ :=
  ∑ t ∈ F.s, F.w t * G (F.q t) (F.chi t)

def Fam.LS (F : Fam) (Λ : ℝ) : Prop :=
  ∀ (M : ℕ) (a : ℕ → ℂ),
    ∑ t ∈ F.s, F.w t * ‖positiveCharacterSum a M (F.q t) (F.chi t)‖ ^ 2 ≤
      36 * ((M : ℝ) + Λ) * positiveCoefficientMass a M

theorem Fam.mean_mono (F : Fam) {G H : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ}
    (h : ∀ t ∈ F.s, G (F.q t) (F.chi t) ≤ H (F.q t) (F.chi t)) : F.mean G ≤ F.mean H := by
  unfold Fam.mean
  exact Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (h t ht) (F.hw t))

theorem Fam.mean_add (F : Fam) (G H : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ) :
    F.mean (fun q chi => G q chi + H q chi) = F.mean G + F.mean H := by
  unfold Fam.mean
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t _ => mul_add _ _ _)

theorem Fam.mean_const (F : Fam) (c : ℝ) :
    F.mean (fun _ _ => c) = (∑ t ∈ F.s, F.w t) * c := by
  unfold Fam.mean
  rw [Finset.sum_mul]

theorem nonmaximalBilinearLargeSieve (F : Fam) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hF : F.LS Λ)
    (M N : Nat) (a b : Nat -> Complex) :
    F.mean (fun q chi => ‖bilinearCharacterProduct a b M N q chi‖) <=
      Real.sqrt (36 * ((M : Real) + Λ) * positiveCoefficientMass a M) *
        Real.sqrt (36 * ((N : Real) + Λ) * positiveCoefficientMass b N) := by
  unfold Fam.mean
  have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt F.s
    (fun t => Real.sqrt (F.w t) * ‖positiveCharacterSum a M (F.q t) (F.chi t)‖)
    (fun t => Real.sqrt (F.w t) * ‖positiveCharacterSum b N (F.q t) (F.chi t)‖)
  have hflat : ∑ t ∈ F.s, F.w t * ‖bilinearCharacterProduct a b M N (F.q t) (F.chi t)‖ =
      ∑ t ∈ F.s, (Real.sqrt (F.w t) * ‖positiveCharacterSum a M (F.q t) (F.chi t)‖) *
        (Real.sqrt (F.w t) * ‖positiveCharacterSum b N (F.q t) (F.chi t)‖) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [show bilinearCharacterProduct a b M N (F.q t) (F.chi t) =
      positiveCharacterSum a M (F.q t) (F.chi t) *
        positiveCharacterSum b N (F.q t) (F.chi t) by rfl, norm_mul]
    have := Real.mul_self_sqrt (F.hw t)
    calc _ = (Real.sqrt (F.w t) * Real.sqrt (F.w t)) *
          (‖positiveCharacterSum a M (F.q t) (F.chi t)‖ *
            ‖positiveCharacterSum b N (F.q t) (F.chi t)‖) := by rw [this]
      _ = _ := by ring
  rw [hflat]
  apply hcauchy.trans
  have e1 : ∑ t ∈ F.s, (Real.sqrt (F.w t) * ‖positiveCharacterSum a M (F.q t) (F.chi t)‖) ^ 2 =
      ∑ t ∈ F.s, F.w t * ‖positiveCharacterSum a M (F.q t) (F.chi t)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [mul_pow, Real.sq_sqrt (F.hw t)]
  have e2 : ∑ t ∈ F.s, (Real.sqrt (F.w t) * ‖positiveCharacterSum b N (F.q t) (F.chi t)‖) ^ 2 =
      ∑ t ∈ F.s, F.w t * ‖positiveCharacterSum b N (F.q t) (F.chi t)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [mul_pow, Real.sq_sqrt (F.hw t)]
  rw [e1, e2]
  exact mul_le_mul (Real.sqrt_le_sqrt (hF M a)) (Real.sqrt_le_sqrt (hF N b))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

def twistedBilinearMean (xi : Real) (a b : Nat -> Complex) (M N : Nat) (F : Fam) : Real :=
  F.mean (fun q chi => ‖bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b) M N q chi‖)

theorem commonSpectralTwistedMeanIntegrable (X M N : Nat) (F : Fam)
    (a b : Nat -> Complex) (hX : 1 <= X) :
    Integrable (fun xi : Real =>
      spectralMajorant
          (Real.log (X : Real) + 3 * integerLogEpsilon X)
          (integerLogEpsilon X) xi *
        twistedBilinearMean xi a b M N F) := by
  unfold twistedBilinearMean Fam.mean
  simpa only [Finset.mul_sum] using
    integrable_finsetSum F.s (fun t ht => by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        (commonSpectralBilinearIntegrable X hX a b M N (F.q t) (F.chi t)).const_mul (F.w t))

theorem weightedMaximalBilinear_le_commonIntegral
    (X M N : Nat) (F : Fam) (a b : Nat -> Complex) (hX : 2 <= X) :
    F.mean (fun q chi => maximalBilinearNorm a b M N X chi) <=
      ∫ xi : Real,
        spectralMajorant
            (Real.log (X : Real) + 3 * integerLogEpsilon X)
            (integerLogEpsilon X) xi *
          twistedBilinearMean xi a b M N F := by
  have hX1 : 1 <= X := le_trans (by norm_num) hX
  calc
    F.mean (fun q chi => maximalBilinearNorm a b M N X chi) <=
        ∑ t ∈ F.s, F.w t *
          ∫ xi : Real,
              spectralMajorant
                  (Real.log (X : Real) + 3 * integerLogEpsilon X)
                  (integerLogEpsilon X) xi *
                ‖bilinearCharacterProduct
                  (fourierTwist xi a) (fourierTwist xi b) M N (F.q t) (F.chi t)‖ := by
      apply Finset.sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_left
        (maximalBilinearNorm_le_commonIntegral X M N a b (F.q t) (F.chi t) hX) (F.hw t)
    _ = ∫ xi : Real,
        spectralMajorant
            (Real.log (X : Real) + 3 * integerLogEpsilon X)
            (integerLogEpsilon X) xi *
          twistedBilinearMean xi a b M N F := by
      unfold twistedBilinearMean Fam.mean
      symm
      calc
        (∫ xi : Real,
            spectralMajorant
                (Real.log (X : Real) + 3 * integerLogEpsilon X)
                (integerLogEpsilon X) xi *
              ∑ t ∈ F.s, F.w t *
                  ‖bilinearCharacterProduct
                    (fourierTwist xi a) (fourierTwist xi b) M N (F.q t) (F.chi t)‖) =
            ∫ xi : Real, ∑ t ∈ F.s, F.w t *
                  (spectralMajorant
                      (Real.log (X : Real) + 3 * integerLogEpsilon X)
                      (integerLogEpsilon X) xi *
                    ‖bilinearCharacterProduct
                      (fourierTwist xi a) (fourierTwist xi b) M N (F.q t) (F.chi t)‖) := by
          apply integral_congr_ae
          filter_upwards with xi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          ring
        _ = ∑ t ∈ F.s, ∫ xi : Real, F.w t *
                  (spectralMajorant
                      (Real.log (X : Real) + 3 * integerLogEpsilon X)
                      (integerLogEpsilon X) xi *
                    ‖bilinearCharacterProduct
                      (fourierTwist xi a) (fourierTwist xi b) M N (F.q t) (F.chi t)‖) := by
          rw [integral_finsetSum]
          intro t ht
          exact (commonSpectralBilinearIntegrable X hX1 a b M N (F.q t) (F.chi t)).const_mul _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [integral_const_mul]

theorem weightedMaximalBilinear_le_cutoffFactor
    (X M N : Nat) (F : Fam) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hF : F.LS Λ) (a b : Nat -> Complex)
    (hX : 2 <= X) :
    F.mean (fun q chi => maximalBilinearNorm a b M N X chi) <=
      (16 + 4 * Real.log ((X : Real) + 1)) *
        (Real.sqrt (36 * ((M : Real) + Λ) * positiveCoefficientMass a M) *
          Real.sqrt (36 * ((N : Real) + Λ) * positiveCoefficientMass b N)) := by
  let A : Real := Real.log (X : Real) + 3 * integerLogEpsilon X
  let eps : Real := integerLogEpsilon X
  let K : Real :=
    Real.sqrt (36 * ((M : Real) + Λ) * positiveCoefficientMass a M) *
      Real.sqrt (36 * ((N : Real) + Λ) * positiveCoefficientMass b N)
  have hX1 : 1 <= X := le_trans (by norm_num) hX
  have heps : 0 < eps := by simpa [eps] using integerLogEpsilon_pos X hX1
  have hA : 0 < A := by
    dsimp [A]
    linarith [log_nat_nonneg X hX1, integerLogEpsilon_pos X hX1]
  have hepsA : eps <= A := by
    dsimp [A, eps]
    linarith [log_nat_nonneg X hX1, integerLogEpsilon_pos X hX1]
  have hK : 0 <= K := by dsimp [K]; positivity
  have hnonmax (xi : Real) : twistedBilinearMean xi a b M N F <= K := by
    unfold twistedBilinearMean
    simpa only [positiveCoefficientMass_fourierTwist] using
      nonmaximalBilinearLargeSieve F Λ hΛ hF M N
        (fourierTwist xi a) (fourierTwist xi b)
  have hmajorant := spectralMajorant_integrable A eps hA heps
  have hintegral : ∫ xi : Real, spectralMajorant A eps xi <=
      16 + 4 * Real.log ((X : Real) + 1) := by
    calc
      (∫ xi : Real, spectralMajorant A eps xi) =
          4 + 2 * Real.log (A / eps) :=
        integral_spectralMajorant A eps hA heps hepsA
      _ <= 16 + 4 * Real.log ((X : Real) + 1) := by
        dsimp [A, eps]
        linarith [log_integerLogCutoff_ratio_le X hX1]
  calc
    F.mean (fun q chi => maximalBilinearNorm a b M N X chi) <=
        ∫ xi : Real, spectralMajorant A eps xi *
          twistedBilinearMean xi a b M N F := by
      simpa [A, eps] using
        weightedMaximalBilinear_le_commonIntegral X M N F a b hX
    _ <= ∫ xi : Real, spectralMajorant A eps xi * K := by
      apply integral_mono
        (by simpa [A, eps] using
          commonSpectralTwistedMeanIntegrable X M N F a b hX1)
        (hmajorant.mul_const K)
      intro xi
      exact mul_le_mul_of_nonneg_left (hnonmax xi)
        (spectralMajorant_nonneg A eps xi hA.le heps.le)
    _ = (∫ xi : Real, spectralMajorant A eps xi) * K :=
      integral_mul_const K _
    _ <= (16 + 4 * Real.log ((X : Real) + 1)) * K :=
      mul_le_mul_of_nonneg_right hintegral hK
theorem cutoffFactor_le_log_product (X M N : Nat)
    (hX : 2 <= X) (hM : 1 <= M) (hN : 1 <= N) :
    16 + 4 * Real.log ((X : Real) + 1) <=
      40 * Real.log ((X * M * N : Nat) : Real) := by
  have hZNat : X <= X * M * N := by
    simpa [mul_assoc] using
      Nat.mul_le_mul (Nat.mul_le_mul_left X hM) hN
  have hXReal : (2 : Real) <= (X : Real) := by exact_mod_cast hX
  have hZReal : (X : Real) <= ((X * M * N : Nat) : Real) := by
    exact_mod_cast hZNat
  have hZPos : 0 < ((X * M * N : Nat) : Real) := by linarith
  have hXp1Zsq : (X : Real) + 1 <= ((X * M * N : Nat) : Real) ^ 2 := by
    have hXsq : (X : Real) + 1 <= (X : Real) ^ 2 := by nlinarith
    have hsq : (X : Real) ^ 2 <= ((X * M * N : Nat) : Real) ^ 2 := by
      nlinarith
    exact hXsq.trans hsq
  have hlogXp1 : Real.log ((X : Real) + 1) <=
      2 * Real.log ((X * M * N : Nat) : Real) := by
    calc
      Real.log ((X : Real) + 1) <=
          Real.log (((X * M * N : Nat) : Real) ^ 2) :=
        Real.log_le_log (by linarith) hXp1Zsq
      _ = 2 * Real.log ((X * M * N : Nat) : Real) := by
        rw [Real.log_pow]
        norm_num
  have hhalfLogTwo : (1 / 2 : Real) <= Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogTwoZ : Real.log 2 <= Real.log ((X * M * N : Nat) : Real) :=
    Real.log_le_log (by norm_num) (hXReal.trans hZReal)
  have hhalfLogZ : (1 / 2 : Real) <=
      Real.log ((X * M * N : Nat) : Real) := hhalfLogTwo.trans hlogTwoZ
  linarith
theorem sqrt_thirtySix_mul_product (U V : Real) (hU : 0 <= U) :
    Real.sqrt (36 * U) * Real.sqrt (36 * V) =
      36 * Real.sqrt (U * V) := by
  calc
    Real.sqrt (36 * U) * Real.sqrt (36 * V) =
        Real.sqrt ((36 * U) * (36 * V)) := by
      rw [Real.sqrt_mul (by positivity : 0 <= 36 * U)]
    _ = Real.sqrt (36 ^ 2 * (U * V)) := by
      congr 1
      ring
    _ = Real.sqrt (36 ^ 2) * Real.sqrt (U * V) := by
      rw [Real.sqrt_mul (sq_nonneg (36 : Real))]
    _ = 36 * Real.sqrt (U * V) := by norm_num
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
def lambdaHead (u : Nat) : ArithmeticFunction Real :=
  truncateLE ArithmeticFunction.vonMangoldt u
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
def typeI1Kernel (v : Nat) : ArithmeticFunction Real :=
  moebiusHead v * ArithmeticFunction.log
def typeI2Kernel (u v : Nat) : ArithmeticFunction Real :=
  lambdaHead u * moebiusHead v * ArithmeticFunction.zeta
def typeIIKernel (u v : Nat) : ArithmeticFunction Real :=
  (ArithmeticFunction.log - lambdaHead u * ArithmeticFunction.zeta) *
    ((ArithmeticFunction.moebius : ArithmeticFunction Real) - moebiusHead v)
def weightedKernelSum (kernel : ArithmeticFunction Real)
    (y : Nat) (f : Nat -> Complex) : Complex :=
  ∑ n ∈ Icc 1 y, (kernel n : Complex) * f n
def mangoldtSum (y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum ArithmeticFunction.vonMangoldt y f
def vaughanS1 (v y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum (typeI1Kernel v) y f
def vaughanS2 (u v y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum (typeI2Kernel u v) y f
def vaughanS3 (u v y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum (typeIIKernel u v) y f
def vaughanS4 (u y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum (lambdaHead u) y f
end BombieriVinogradov.VaughanIdentity
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
theorem vaughanKernelIdentity (u v : Nat) :
    ArithmeticFunction.vonMangoldt =
      typeI1Kernel v - typeI2Kernel u v + typeIIKernel u v + lambdaHead u := by
  have hzetaMu :
      (ArithmeticFunction.zeta : ArithmeticFunction Real) *
          (ArithmeticFunction.moebius : ArithmeticFunction Real) = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  calc
    ArithmeticFunction.vonMangoldt =
        ArithmeticFunction.log *
          (ArithmeticFunction.moebius : ArithmeticFunction Real) :=
      ArithmeticFunction.log_mul_moebius_eq_vonMangoldt.symm
    _ = typeI1Kernel v - typeI2Kernel u v + typeIIKernel u v + lambdaHead u := by
      calc
        ArithmeticFunction.log *
            (ArithmeticFunction.moebius : ArithmeticFunction Real) =
          typeI1Kernel v - typeI2Kernel u v + typeIIKernel u v + lambdaHead u +
            lambdaHead u *
              ((ArithmeticFunction.zeta : ArithmeticFunction Real) *
                (ArithmeticFunction.moebius : ArithmeticFunction Real) - 1) := by
            unfold typeI1Kernel typeI2Kernel typeIIKernel
            ring
        _ = _ := by rw [hzetaMu]; simp
theorem typeI1Kernel_apply (v n : Nat) :
    typeI1Kernel v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        (if pair.1 <= v then
          ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.1)
        else 0) * Real.log pair.2 := by
  unfold typeI1Kernel
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro pair hpair
  simp [moebiusHead, truncateLE, ArithmeticFunction.log_apply]
theorem typeI2Kernel_apply (u v n : Nat) :
    typeI2Kernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        (∑ factors ∈ Nat.divisorsAntidiagonal pair.1,
          (if factors.1 <= u then ArithmeticFunction.vonMangoldt factors.1 else 0) *
            (if factors.2 <= v then
              ((ArithmeticFunction.moebius : ArithmeticFunction Real) factors.2)
            else 0)) *
          ((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2) := by
  unfold typeI2Kernel
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro pair hpair
  apply congrArg (fun value : Real =>
    value * ((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2))
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro factors hfactors
  simp [lambdaHead, moebiusHead, truncateLE]
theorem log_sub_lambdaHead_mul_zeta (u : Nat) :
    ArithmeticFunction.log - lambdaHead u * ArithmeticFunction.zeta =
      (ArithmeticFunction.vonMangoldt - lambdaHead u) * ArithmeticFunction.zeta := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  ring
theorem typeIIKernel_apply (u v n : Nat) :
    typeIIKernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        (∑ factors ∈ Nat.divisorsAntidiagonal pair.1,
          (if factors.1 <= u then 0 else ArithmeticFunction.vonMangoldt factors.1) *
            ((ArithmeticFunction.zeta : ArithmeticFunction Real) factors.2)) *
          (if pair.2 <= v then 0 else
            ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2)) := by
  rw [typeIIKernel, log_sub_lambdaHead_mul_zeta]
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro pair hpair
  have hleft :
      ((ArithmeticFunction.vonMangoldt - lambdaHead u) *
          ArithmeticFunction.zeta) pair.1 =
        ∑ factors ∈ Nat.divisorsAntidiagonal pair.1,
          (if factors.1 <= u then 0 else ArithmeticFunction.vonMangoldt factors.1) *
            ((ArithmeticFunction.zeta : ArithmeticFunction Real) factors.2) := by
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro factors hfactors
    have htail :
        (ArithmeticFunction.vonMangoldt - lambdaHead u) factors.1 =
          if factors.1 <= u then 0 else ArithmeticFunction.vonMangoldt factors.1 := by
      change ArithmeticFunction.vonMangoldt factors.1 -
        (if factors.1 <= u then ArithmeticFunction.vonMangoldt factors.1 else 0) = _
      by_cases hle : factors.1 <= u <;> simp [hle]
    rw [htail]
  have hright :
      ((ArithmeticFunction.moebius : ArithmeticFunction Real) - moebiusHead v) pair.2 =
        if pair.2 <= v then 0 else
          ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2) := by
    change ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2) -
      (if pair.2 <= v then
        ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2) else 0) = _
    by_cases hle : pair.2 <= v <;> simp [hle]
  rw [hleft, hright]
end BombieriVinogradov.VaughanIdentity
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
def typeIILeftKernelCoefficient (u m : Nat) : Real :=
  ∑ factors ∈ Nat.divisorsAntidiagonal m,
    (if factors.1 <= u then 0 else ArithmeticFunction.vonMangoldt factors.1) *
      ((ArithmeticFunction.zeta : ArithmeticFunction Real) factors.2)
def typeIIBlockLeftCoefficient (u M m : Nat) : Complex :=
  if M < m ∧ m <= 2 * M then (typeIILeftKernelCoefficient u m : Complex) else 0
def typeIIRightCoefficient (v n : Nat) : Complex :=
  if n <= v then 0 else
    (((ArithmeticFunction.moebius : ArithmeticFunction Real) n : Real) : Complex)
theorem typeIILeftKernelCoefficient_nonneg (u m : Nat) :
    0 <= typeIILeftKernelCoefficient u m := by
  unfold typeIILeftKernelCoefficient
  apply Finset.sum_nonneg
  intro factors hfactors
  have hright : Ne factors.2 0 :=
    Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
  by_cases hcutoff : factors.1 <= u
  · simp [hcutoff]
  · simp [hcutoff, ArithmeticFunction.zeta_apply_ne hright,
      ArithmeticFunction.vonMangoldt_nonneg]
theorem typeIILeftKernelCoefficient_le_log (u m : Nat) :
    typeIILeftKernelCoefficient u m <= Real.log (m : Real) := by
  calc
    typeIILeftKernelCoefficient u m <=
        ∑ factors ∈ Nat.divisorsAntidiagonal m,
          ArithmeticFunction.vonMangoldt factors.1 *
            ((ArithmeticFunction.zeta : ArithmeticFunction Real) factors.2) := by
      unfold typeIILeftKernelCoefficient
      apply Finset.sum_le_sum
      intro factors hfactors
      have hright : Ne factors.2 0 :=
        Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
      by_cases hcutoff : factors.1 <= u
      · simp [hcutoff, ArithmeticFunction.zeta_apply_ne hright,
          ArithmeticFunction.vonMangoldt_nonneg]
      · simp [hcutoff]
    _ = (ArithmeticFunction.vonMangoldt *
        (ArithmeticFunction.zeta : ArithmeticFunction Real)) m := by
      rw [ArithmeticFunction.mul_apply]
    _ = Real.log (m : Real) := by
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rfl
theorem typeIIKernel_apply_coefficients (u v n : Nat) :
    typeIIKernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        typeIILeftKernelCoefficient u pair.1 *
          (if pair.2 <= v then 0 else
            ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2)) := by
  rw [typeIIKernel_apply]
  rfl
def typeIICharacterSum (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m),
    (typeIILeftKernelCoefficient u m : Complex) * typeIIRightCoefficient v n *
      chi ((m * n : Nat) : ZMod q)
theorem vaughanS3_eq_typeIICharacterSum (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    vaughanS3 u v Y (fun n => chi (n : ZMod q)) =
      typeIICharacterSum u v Y q chi := by
  unfold vaughanS3 weightedKernelSum
  simp_rw [typeIIKernel_apply_coefficients]
  push_cast
  simp_rw [Finset.sum_mul]
  have hreindex :
      (∑ k ∈ Icc 1 Y, ∑ pair ∈ Nat.divisorsAntidiagonal k,
        (typeIILeftKernelCoefficient u pair.1 : Complex) *
          (((if pair.2 <= v then 0 else
            ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2)) : Real) : Complex) *
              chi (k : ZMod q)) =
        ∑ k ∈ Icc 1 Y, ∑ pair ∈ Nat.divisorsAntidiagonal k,
          (typeIILeftKernelCoefficient u pair.1 : Complex) *
            (((if pair.2 <= v then 0 else
              ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2)) : Real) : Complex) *
                chi ((pair.1 * pair.2 : Nat) : ZMod q) := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro pair hpair
    rw [(Nat.mem_divisorsAntidiagonal.mp hpair).1]
  rw [hreindex]
  have hhyper := sum_divisorsAntidiagonal_Icc_eq_hyperbola
    (fun m n =>
      (typeIILeftKernelCoefficient u m : Complex) *
        (((if n <= v then 0 else
          ((ArithmeticFunction.moebius : ArithmeticFunction Real) n)) : Real) : Complex) *
            chi ((m * n : Nat) : ZMod q)) Y
  rw [hhyper]
  unfold typeIICharacterSum typeIIRightCoefficient
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hcutoff : n <= v <;> simp [hcutoff]
theorem norm_typeIIBlockLeftCoefficient_le (u M m : Nat) :
    ‖typeIIBlockLeftCoefficient u M m‖ <= Real.log ((2 * M : Nat) : Real) := by
  by_cases hsupport : M < m ∧ m <= 2 * M
  · rw [typeIIBlockLeftCoefficient, if_pos hsupport]
    have hnonneg := typeIILeftKernelCoefficient_nonneg u m
    have hlog := typeIILeftKernelCoefficient_le_log u m
    have hlogMono : Real.log (m : Real) <= Real.log ((2 * M : Nat) : Real) := by
      apply Real.log_le_log
      · exact_mod_cast (show 0 < m by omega)
      · exact_mod_cast hsupport.2
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hlog.trans hlogMono
  · rw [typeIIBlockLeftCoefficient, if_neg hsupport, norm_zero]
    simpa using Real.log_natCast_nonneg (2 * M)
theorem typeIIBlockLeftCoefficient_mass_le (u M : Nat) :
    coefficientMass (typeIIBlockLeftCoefficient u M) (2 * M) <=
      (2 * M : Nat) * Real.log ((2 * M : Nat) : Real) ^ 2 := by
  unfold coefficientMass
  have hlog : 0 <= Real.log ((2 * M : Nat) : Real) :=
    Real.log_natCast_nonneg (2 * M)
  calc
    ∑ m ∈ Icc 1 (2 * M), ‖typeIIBlockLeftCoefficient u M m‖ ^ 2 <=
        ∑ m ∈ Icc 1 (2 * M),
          Real.log ((2 * M : Nat) : Real) ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      nlinarith [norm_nonneg (typeIIBlockLeftCoefficient u M m),
        norm_typeIIBlockLeftCoefficient_le u M m]
    _ = (2 * M : Nat) * Real.log ((2 * M : Nat) : Real) ^ 2 := by simp
theorem norm_typeIIRightCoefficient_le_one (v n : Nat) :
    ‖typeIIRightCoefficient v n‖ <= 1 := by
  by_cases hcutoff : n <= v
  · simp [typeIIRightCoefficient, hcutoff]
  · rw [typeIIRightCoefficient, if_neg hcutoff]
    rcases ArithmeticFunction.moebius_eq_or n with hzero | hone | hneg
    · simp [hzero]
    · simp [hone]
    · simp [hneg]
theorem typeIIRightCoefficient_mass_le (v N : Nat) :
    coefficientMass (typeIIRightCoefficient v) N <= (N : Real) := by
  unfold coefficientMass
  calc
    ∑ n ∈ Icc 1 N, ‖typeIIRightCoefficient v n‖ ^ 2 <=
        ∑ n ∈ Icc 1 N, (1 : Real) := by
      apply Finset.sum_le_sum
      intro n hn
      nlinarith [norm_nonneg (typeIIRightCoefficient v n),
        norm_typeIIRightCoefficient_le_one v n]
    _ = (N : Real) := by simp
def typeIIBlockMean (u v M N X : Nat) (F : Fam) : Real :=
  F.mean (fun q chi =>
      maximalBilinearNorm
        (typeIIBlockLeftCoefficient u M) (typeIIRightCoefficient v)
        (2 * M) N X chi)
theorem typeIIBlockMean_le (u v M N X : Nat) Q (hQ : 0 <= Q) (F : Fam)
    (hF : F.LS (Q ^ 2)) (hX : 2 <= X) :
    typeIIBlockMean u v M N X F <=
      (16 + 4 * Real.log ((X : Real) + 1)) *
        (Real.sqrt (36 * (((2 * M : Nat) : Real) + Q ^ 2) *
            (((2 * M : Nat) : Real) * Real.log ((2 * M : Nat) : Real) ^ 2)) *
          Real.sqrt (36 * ((N : Real) + Q ^ 2) * (N : Real))) := by
  have hraw := weightedMaximalBilinear_le_cutoffFactor
    X (2 * M) N F (Q ^ 2) (sq_nonneg Q) hF
      (typeIIBlockLeftCoefficient u M) (typeIIRightCoefficient v) hX
  rw [positiveCoefficientMass_eq_coefficientMass,
    positiveCoefficientMass_eq_coefficientMass] at hraw
  unfold typeIIBlockMean
  apply hraw.trans
  have hleft := typeIIBlockLeftCoefficient_mass_le u M
  have hright := typeIIRightCoefficient_mass_le v N
  have hleftFactor : 0 <=
      36 * (((2 * M : Nat) : Real) + Q ^ 2) := by positivity
  have hrightFactor : 0 <= 36 * ((N : Real) + Q ^ 2) := by positivity
  have hcutoff : 0 <= 16 + 4 * Real.log ((X : Real) + 1) := by
    have : 0 <= Real.log ((X : Real) + 1) := by
      apply Real.log_nonneg
      have hnat : 1 <= X + 1 := by omega
      exact_mod_cast hnat
    positivity
  have hsqrtLeft :
      Real.sqrt (36 * (((2 * M : Nat) : Real) + Q ^ 2) *
          coefficientMass (typeIIBlockLeftCoefficient u M) (2 * M)) <=
        Real.sqrt (36 * (((2 * M : Nat) : Real) + Q ^ 2) *
          (((2 * M : Nat) : Real) * Real.log ((2 * M : Nat) : Real) ^ 2)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hleft hleftFactor
  have hsqrtRight :
      Real.sqrt (36 * ((N : Real) + Q ^ 2) *
          coefficientMass (typeIIRightCoefficient v) N) <=
        Real.sqrt (36 * ((N : Real) + Q ^ 2) * (N : Real)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hright hrightFactor
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hsqrtLeft hsqrtRight (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hcutoff
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
def dyadicExponentSet (X : Nat) : Finset Nat :=
  range (Nat.log 2 X + 1)
theorem dyadicExponent_mem_for {m X : Nat} (hm : 2 <= m) (hmX : m <= X) :
    let k := Nat.log 2 (m - 1)
    k ∈ dyadicExponentSet X ∧ 2 ^ k < m ∧ m <= 2 * 2 ^ k := by
  let k := Nat.log 2 (m - 1)
  have hmSub : Ne (m - 1) 0 := by omega
  have hpowLower : 2 ^ k <= m - 1 := by
    exact Nat.pow_log_le_self 2 hmSub
  have hpowUpper : m - 1 < 2 ^ (k + 1) := by
    simpa [k] using Nat.lt_pow_succ_log_self Nat.one_lt_two (m - 1)
  have hlogMono : k <= Nat.log 2 X := by
    apply Nat.log_mono_right
    omega
  have hsubLt : m - 1 < m := Nat.sub_lt (by omega) (by omega)
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hlogMono), ?_, ?_⟩
  · exact hpowLower.trans_lt hsubLt
  · have hmEq : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have hmle : m <= 2 ^ (k + 1) := by
      rw [← hmEq]
      exact Nat.succ_le_iff.mpr hpowUpper
    simpa [pow_succ, mul_comm] using hmle
theorem dyadicExponent_unique {k m : Nat}
    (hblock : 2 ^ k < m ∧ m <= 2 * 2 ^ k) :
    Nat.log 2 (m - 1) = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · have hsubLt : m - 1 < m := Nat.sub_lt (by omega) (by omega)
    simpa [pow_succ, mul_comm] using hsubLt.trans_le hblock.2
theorem typeIILeftKernelCoefficient_eq_zero_of_le {u m : Nat} (hmu : m <= u) :
    typeIILeftKernelCoefficient u m = 0 := by
  unfold typeIILeftKernelCoefficient
  apply Finset.sum_eq_zero
  intro factors hfactors
  have hright : 0 < factors.2 := Nat.pos_of_ne_zero
    (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors)
  have hproduct := (Nat.mem_divisorsAntidiagonal.mp hfactors).1
  have hleft : factors.1 <= m := by
    calc
      factors.1 <= factors.1 * factors.2 :=
        Nat.le_mul_of_pos_right factors.1 hright
      _ = m := hproduct
  simp [hleft.trans hmu]
theorem sum_typeIIBlockLeftCoefficient_eq (u X m : Nat)
    (hu : 1 <= u) (hmX : m <= X) :
    ∑ k ∈ dyadicExponentSet X, typeIIBlockLeftCoefficient u (2 ^ k) m =
      (typeIILeftKernelCoefficient u m : Complex) := by
  by_cases hmu : m <= u
  · have hzero := typeIILeftKernelCoefficient_eq_zero_of_le hmu
    simp [typeIIBlockLeftCoefficient, hzero]
  · have hm : 2 <= m := by omega
    let k₀ := Nat.log 2 (m - 1)
    have hk₀Data := dyadicExponent_mem_for hm hmX
    change k₀ ∈ dyadicExponentSet X ∧ 2 ^ k₀ < m ∧ m <= 2 * 2 ^ k₀ at hk₀Data
    rw [Finset.sum_eq_single k₀]
    · rw [typeIIBlockLeftCoefficient, if_pos hk₀Data.2]
    · intro k hk hne
      rw [typeIIBlockLeftCoefficient, if_neg]
      intro hblock
      apply hne
      exact (dyadicExponent_unique hblock).symm
    · intro hknot
      exact (hknot hk₀Data.1).elim
theorem Icc_one_div_eq_filter (Y m : Nat) (hm : 1 <= m) :
    Icc 1 (Y / m) = (Icc 1 Y).filter fun n => m * n <= Y := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_filter]
  constructor
  · intro hn
    have hproduct : m * n <= Y := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hn.2
      simpa [Nat.mul_comm] using this
    exact ⟨⟨hn.1, (Nat.le_mul_of_pos_left n (by omega)).trans hproduct⟩, hproduct⟩
  · intro hn
    refine ⟨hn.1.1, ?_⟩
    apply (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
    simpa [Nat.mul_comm] using hn.2
theorem typeIICharacterSum_eq_restricted (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    typeIICharacterSum u v Y q chi =
      restrictedBilinearCharacterSum
        (fun m => (typeIILeftKernelCoefficient u m : Complex))
        (typeIIRightCoefficient v) Y Y Y q chi := by
  unfold typeIICharacterSum restrictedBilinearCharacterSum
  apply Finset.sum_congr rfl
  intro m hm
  rw [Icc_one_div_eq_filter Y m (Finset.mem_Icc.mp hm).1]
  rw [Finset.sum_filter]
def typeIIDyadicGlobalBlockSum (u v Y q k : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  restrictedBilinearCharacterSum
    (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
    Y Y Y q chi
theorem typeIICharacterSum_eq_sum_dyadicGlobalBlocks
    (u v X Y q : Nat) (chi : DirichletCharacter Complex q)
    (hu : 1 <= u) (hYX : Y <= X) :
    typeIICharacterSum u v Y q chi =
      ∑ k ∈ dyadicExponentSet X, typeIIDyadicGlobalBlockSum u v Y q k chi := by
  rw [typeIICharacterSum_eq_restricted]
  unfold typeIIDyadicGlobalBlockSum restrictedBilinearCharacterSum
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hproduct : m * n <= Y
  · simp only [hproduct, if_true]
    rw [← Finset.sum_mul]
    rw [← Finset.sum_mul]
    rw [sum_typeIIBlockLeftCoefficient_eq u X m hu
      ((Finset.mem_Icc.mp hm).2.trans hYX)]
  · simp [hproduct]
def typeIIBlockPairSet (M A B Y : Nat) : Finset (Nat × Nat) :=
  (Icc 1 A ×ˢ Icc 1 B).filter fun pair =>
    M < pair.1 ∧ pair.1 <= 2 * M ∧ pair.1 * pair.2 <= Y
def typeIIBlockPairSum (u v M A B Y q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ pair ∈ typeIIBlockPairSet M A B Y,
    (typeIILeftKernelCoefficient u pair.1 : Complex) * typeIIRightCoefficient v pair.2 *
      chi ((pair.1 * pair.2 : Nat) : ZMod q)
theorem restricted_typeIIBlock_eq_pairSum
    (u v M A B Y q : Nat) (chi : DirichletCharacter Complex q) :
    restrictedBilinearCharacterSum
        (typeIIBlockLeftCoefficient u M) (typeIIRightCoefficient v)
        A B Y q chi = typeIIBlockPairSum u v M A B Y q chi := by
  unfold restrictedBilinearCharacterSum typeIIBlockPairSum typeIIBlockPairSet
  rw [← Finset.sum_product']
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro pair hpair
  by_cases hsupport : M < pair.1 ∧ pair.1 <= 2 * M
  · by_cases hproduct : pair.1 * pair.2 <= Y
    · simp [hsupport, hproduct, typeIIBlockLeftCoefficient]
    · simp [hsupport, hproduct]
  · rw [typeIIBlockLeftCoefficient, if_neg hsupport]
    have hall : ¬(M < pair.1 ∧ pair.1 <= 2 * M ∧ pair.1 * pair.2 <= Y) := by
      intro h
      exact hsupport ⟨h.1, h.2.1⟩
    simp [hall]
theorem typeIIBlockPairSet_global_eq_efficient
    (M X Y : Nat) (hM : 1 <= M) (hYX : Y <= X) :
    typeIIBlockPairSet M Y Y Y = typeIIBlockPairSet M (2 * M) (X / M) Y := by
  ext pair
  unfold typeIIBlockPairSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro hpair
    have hMn : M * pair.2 <= pair.1 * pair.2 :=
      Nat.mul_le_mul_right pair.2 hpair.2.1.le
    have hnDiv : pair.2 <= X / M := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr
      simpa [Nat.mul_comm] using hMn.trans (hpair.2.2.2.trans hYX)
    exact ⟨⟨⟨hpair.1.1.1, hpair.2.2.1⟩, ⟨hpair.1.2.1, hnDiv⟩⟩,
      hpair.2⟩
  · intro hpair
    have hmpos : 0 < pair.1 := by omega
    have hnpos : 0 < pair.2 := by omega
    have hmY : pair.1 <= Y :=
      (Nat.le_mul_of_pos_right pair.1 hnpos).trans hpair.2.2.2
    have hnY : pair.2 <= Y :=
      (Nat.le_mul_of_pos_left pair.2 hmpos).trans hpair.2.2.2
    exact ⟨⟨⟨by omega, hmY⟩, ⟨by omega, hnY⟩⟩, hpair.2⟩
def typeIIDyadicBlockSum (u v X Y q k : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  restrictedBilinearCharacterSum
    (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
    (2 * 2 ^ k) (X / 2 ^ k) Y q chi
theorem typeIIDyadicGlobalBlockSum_eq_blockSum
    (u v X Y q k : Nat) (chi : DirichletCharacter Complex q)
    (hYX : Y <= X) :
    typeIIDyadicGlobalBlockSum u v Y q k chi =
      typeIIDyadicBlockSum u v X Y q k chi := by
  unfold typeIIDyadicGlobalBlockSum typeIIDyadicBlockSum
  rw [restricted_typeIIBlock_eq_pairSum, restricted_typeIIBlock_eq_pairSum]
  unfold typeIIBlockPairSum
  have hpowOne : 1 <= 2 ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (by omega))
  rw [typeIIBlockPairSet_global_eq_efficient (2 ^ k) X Y hpowOne hYX]
theorem vaughanS3_eq_sum_dyadicBlocks
    (u v X Y q : Nat) (chi : DirichletCharacter Complex q)
    (hu : 1 <= u) (hYX : Y <= X) :
    vaughanS3 u v Y (fun n => chi (n : ZMod q)) =
      ∑ k ∈ dyadicExponentSet X, typeIIDyadicBlockSum u v X Y q k chi := by
  rw [vaughanS3_eq_typeIICharacterSum]
  rw [typeIICharacterSum_eq_sum_dyadicGlobalBlocks u v X Y q chi hu hYX]
  apply Finset.sum_congr rfl
  intro k hk
  exact typeIIDyadicGlobalBlockSum_eq_blockSum u v X Y q k chi hYX
def maximalTypeIICharacterNorm (u v X q : Nat)
    (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖vaughanS3 u v Y (fun n => chi (n : ZMod q))‖
theorem maximalTypeIICharacterNorm_le_sum_blocks
    (u v X q : Nat) (chi : DirichletCharacter Complex q) (hu : 1 <= u) :
    maximalTypeIICharacterNorm u v X q chi <=
      ∑ k ∈ dyadicExponentSet X,
        maximalBilinearNorm
          (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
          (2 * 2 ^ k) (X / 2 ^ k) X chi := by
  unfold maximalTypeIICharacterNorm
  apply Finset.sup'_le
  intro Y hY
  have hYX : Y <= X := by
    have := Finset.mem_range.mp hY
    omega
  rw [vaughanS3_eq_sum_dyadicBlocks u v X Y q chi hu hYX]
  calc
    ‖∑ k ∈ dyadicExponentSet X, typeIIDyadicBlockSum u v X Y q k chi‖ <=
        ∑ k ∈ dyadicExponentSet X,
          ‖typeIIDyadicBlockSum u v X Y q k chi‖ := norm_sum_le _ _
    _ <= ∑ k ∈ dyadicExponentSet X,
        maximalBilinearNorm
          (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
          (2 * 2 ^ k) (X / 2 ^ k) X chi := by
      apply Finset.sum_le_sum
      intro k hk
      unfold typeIIDyadicBlockSum maximalBilinearNorm
      exact Finset.le_sup'
        (fun Z => ‖restrictedBilinearCharacterSum
          (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
          (2 * 2 ^ k) (X / 2 ^ k) Z q chi‖) hY
def typeIIDyadicMean (u v X : Nat) (F : Fam) : Real :=
  F.mean (fun q chi => maximalTypeIICharacterNorm u v X q chi)
theorem Fam.mean_sum_comm (F : Fam) (S : Finset Nat)
    (G : ∀ q : ℕ, DirichletCharacter ℂ q → Nat → Real) :
    F.mean (fun q chi => ∑ k ∈ S, G q chi k) = ∑ k ∈ S, F.mean (fun q chi => G q chi k) := by
  unfold Fam.mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
theorem typeIIDyadicMean_le_sum_blockMeans
    (u v X : Nat) (F : Fam) (hu : 1 <= u) :
    typeIIDyadicMean u v X F <=
      ∑ k ∈ dyadicExponentSet X,
        typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X F := by
  unfold typeIIDyadicMean typeIIBlockMean
  rw [← Fam.mean_sum_comm F (dyadicExponentSet X)
    (fun q chi k => maximalBilinearNorm
      (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
      (2 * 2 ^ k) (X / 2 ^ k) X chi)]
  apply Fam.mean_mono
  intro t ht
  exact maximalTypeIICharacterNorm_le_sum_blocks u v X _ _ hu
def typeIIBlockMajorant (M N X : Nat) (Q : Real) : Real :=
  (16 + 4 * Real.log ((X : Real) + 1)) *
    (Real.sqrt (36 * (((2 * M : Nat) : Real) + Q ^ 2) *
        (((2 * M : Nat) : Real) * Real.log ((2 * M : Nat) : Real) ^ 2)) *
      Real.sqrt (36 * ((N : Real) + Q ^ 2) * (N : Real)))
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def activeDyadicExponentSet (u v X : Nat) : Finset Nat :=
  (dyadicExponentSet X).filter fun k =>
    u < 2 * 2 ^ k ∧ v < X / 2 ^ k
theorem typeIIBlockLeftCoefficient_eq_zero_of_double_le
    {u M : Nat} (hMu : 2 * M <= u) (m : Nat) :
    typeIIBlockLeftCoefficient u M m = 0 := by
  by_cases hsupport : M < m ∧ m <= 2 * M
  · rw [typeIIBlockLeftCoefficient, if_pos hsupport]
    rw [typeIILeftKernelCoefficient_eq_zero_of_le (hsupport.2.trans hMu)]
    rfl
  · simp [typeIIBlockLeftCoefficient, hsupport]
theorem Fam.mean_eq_zero (F : Fam) {G : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ}
    (h : ∀ q chi, G q chi = 0) : F.mean G = 0 := by
  unfold Fam.mean
  simp [h]
theorem typeIIBlockMean_eq_zero_of_left
    {u v M N X : Nat} {F : Fam} (hMu : 2 * M <= u) :
    typeIIBlockMean u v M N X F = 0 := by
  have hleft : typeIIBlockLeftCoefficient u M = 0 := by
    funext m
    exact typeIIBlockLeftCoefficient_eq_zero_of_double_le hMu m
  unfold typeIIBlockMean
  apply Fam.mean_eq_zero
  intro q chi
  unfold maximalBilinearNorm restrictedBilinearCharacterSum
  rw [hleft]
  simp
theorem restricted_typeIIBlock_eq_zero_of_right
    {u v M N Y q : Nat} (hNv : N <= v)
    (chi : DirichletCharacter Complex q) :
    restrictedBilinearCharacterSum
      (typeIIBlockLeftCoefficient u M) (typeIIRightCoefficient v)
      (2 * M) N Y q chi = 0 := by
  unfold restrictedBilinearCharacterSum
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  have hnv : n <= v := (Finset.mem_Icc.mp hn).2.trans hNv
  simp [typeIIRightCoefficient, hnv]
theorem typeIIBlockMean_eq_zero_of_right
    {u v M N X : Nat} {F : Fam} (hNv : N <= v) :
    typeIIBlockMean u v M N X F = 0 := by
  unfold typeIIBlockMean
  apply Fam.mean_eq_zero
  intro q chi
  unfold maximalBilinearNorm
  simp_rw [restricted_typeIIBlock_eq_zero_of_right hNv]
  simp
theorem typeIIBlockMean_eq_zero_of_inactive
    {u v M N X : Nat} {F : Fam} (hinactive : 2 * M <= u ∨ N <= v) :
    typeIIBlockMean u v M N X F = 0 := by
  rcases hinactive with hleft | hright
  · exact typeIIBlockMean_eq_zero_of_left hleft
  · exact typeIIBlockMean_eq_zero_of_right hright
theorem typeIIDyadicMean_le_sum_activeBlockMeans
    (u v X : Nat) (F : Fam) (hu : 1 <= u) :
    typeIIDyadicMean u v X F <=
      ∑ k ∈ activeDyadicExponentSet u v X,
        typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X F := by
  calc
    typeIIDyadicMean u v X F <=
        ∑ k ∈ dyadicExponentSet X,
          typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X F :=
      typeIIDyadicMean_le_sum_blockMeans u v X F hu
    _ = ∑ k ∈ activeDyadicExponentSet u v X,
        typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X F := by
      symm
      unfold activeDyadicExponentSet
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hactive : u < 2 * 2 ^ k ∧ v < X / 2 ^ k
      · simp [hactive]
      · have hinactive : 2 * 2 ^ k <= u ∨ X / 2 ^ k <= v := by omega
        rw [typeIIBlockMean_eq_zero_of_inactive hinactive]
        simp [hactive]
theorem typeIIDyadicMean_le_sum_activeMajorants
    (u v X : Nat) Q (hQ : 0 <= Q) (F : Fam) (hF : F.LS (Q ^ 2))
    (hu : 1 <= u) (hX : 2 <= X) :
    typeIIDyadicMean u v X F <=
      ∑ k ∈ activeDyadicExponentSet u v X,
        typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := by
  calc
    typeIIDyadicMean u v X F <=
        ∑ k ∈ activeDyadicExponentSet u v X,
          typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X F :=
      typeIIDyadicMean_le_sum_activeBlockMeans u v X F hu
    _ <= ∑ k ∈ activeDyadicExponentSet u v X,
        typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := by
      apply Finset.sum_le_sum
      intro k hk
      simpa [typeIIBlockMajorant] using
        typeIIBlockMean_le u v (2 ^ k) (X / 2 ^ k) X Q hQ F hF hX
theorem typeII_sqrt_core_bound
    {x u m n q : Real}
    (hx : 0 <= x) (hu : 0 < u) (hm : 0 <= m) (hn : 0 <= n) (hq : 0 <= q)
    (hmn : m * n <= x) (hum : u <= 2 * m) (hun : u <= n) :
    Real.sqrt ((2 * m + q ^ 2) * (2 * m) * (n + q ^ 2) * n) <=
      2 * x + 3 * (x * q / Real.sqrt u) +
        2 * (Real.sqrt x * q ^ 2) := by
  let B : Real := x * q / Real.sqrt u
  let C : Real := Real.sqrt x * q ^ 2
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hB : 0 <= B := by dsimp [B]; positivity
  have hC : 0 <= C := by dsimp [C]; positivity
  have hBmul : B ^ 2 * u = x ^ 2 * q ^ 2 := by
    dsimp [B]
    rw [div_pow, Real.sq_sqrt hu.le]
    field_simp [hu.ne']
  have hCsq : C ^ 2 = x * q ^ 4 := by
    dsimp [C]
    rw [mul_pow, Real.sq_sqrt hx]
    ring
  have hmu : m * u <= x := by
    exact (mul_le_mul_of_nonneg_left hun hm).trans hmn
  have hunTwo : u * n <= 2 * x := by
    calc
      u * n <= (2 * m) * n := mul_le_mul_of_nonneg_right hum hn
      _ = 2 * (m * n) := by ring
      _ <= 2 * x := by linarith
  have hmnNonneg : 0 <= m * n := mul_nonneg hm hn
  have htermOne : (m * n) ^ 2 <= x ^ 2 := by nlinarith
  have hprodTwo : (m * n) * (m * u) <= x * x :=
    mul_le_mul hmn hmu (mul_nonneg hm hu.le) hx
  have hprodTwoQ := mul_le_mul_of_nonneg_right hprodTwo (sq_nonneg q)
  have htermTwo : m ^ 2 * n * q ^ 2 <= B ^ 2 := by
    have hscaled : (m ^ 2 * n * q ^ 2) * u <= (B ^ 2) * u := by
      nlinarith [hprodTwoQ, hBmul]
    exact (mul_le_mul_iff_of_pos_right hu).mp (by simpa [mul_assoc] using hscaled)
  have hprodThree : (m * n) * (u * n) <= x * (2 * x) :=
    mul_le_mul hmn hunTwo (mul_nonneg hu.le hn) hx
  have hprodThreeQ := mul_le_mul_of_nonneg_right hprodThree (sq_nonneg q)
  have htermThree : m * n ^ 2 * q ^ 2 <= 2 * B ^ 2 := by
    have hscaled : (m * n ^ 2 * q ^ 2) * u <= (2 * B ^ 2) * u := by
      nlinarith [hprodThreeQ, hBmul]
    exact (mul_le_mul_iff_of_pos_right hu).mp (by simpa [mul_assoc] using hscaled)
  have htermFour : m * n * q ^ 4 <= C ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hmn (by positivity : 0 <= q ^ 4), hCsq]
  have hradicand :
      (2 * m + q ^ 2) * (2 * m) * (n + q ^ 2) * n <=
        (2 * x + 3 * B + 2 * C) ^ 2 := by
    nlinarith [htermOne, htermTwo, htermThree, htermFour,
      sq_nonneg (2 * x + 3 * B + 2 * C)]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simpa [B, C] using hradicand
theorem typeIIBlockMajorant_eq_core (M N X : Nat) (Q : Real) :
    typeIIBlockMajorant M N X Q =
      36 * (16 + 4 * Real.log ((X : Real) + 1)) *
        Real.log ((2 * M : Nat) : Real) *
          Real.sqrt (((((2 * M : Nat) : Real) + Q ^ 2) *
            ((2 * M : Nat) : Real)) *
              (((N : Real) + Q ^ 2) * (N : Real))) := by
  let L : Real := Real.log ((2 * M : Nat) : Real)
  let U : Real := ((((2 * M : Nat) : Real) + Q ^ 2) *
    (((2 * M : Nat) : Real) * L ^ 2))
  let V : Real := (((N : Real) + Q ^ 2) * (N : Real))
  have hU : 0 <= U := by dsimp [U]; positivity
  have hL : 0 <= L := by
    dsimp [L]
    exact Real.log_natCast_nonneg (2 * M)
  unfold typeIIBlockMajorant
  rw [show 36 * (((2 * M : Nat) : Real) + Q ^ 2) *
      (((2 * M : Nat) : Real) * Real.log ((2 * M : Nat) : Real) ^ 2) =
        36 * U by dsimp [U, L]; ring]
  rw [show 36 * ((N : Real) + Q ^ 2) * (N : Real) =
      36 * V by dsimp [V]; ring]
  rw [sqrt_thirtySix_mul_product U V hU]
  have hfactor : U * V = L ^ 2 *
      (((((2 * M : Nat) : Real) + Q ^ 2) *
        ((2 * M : Nat) : Real)) *
          (((N : Real) + Q ^ 2) * (N : Real))) := by
    dsimp [U, V]
    ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs, abs_of_nonneg hL]
  dsimp [L]
  ring
def typeIISourceCore (X u : Nat) (Q : Real) : Real :=
  2 * (X : Real) + 3 * ((X : Real) * Q / Real.sqrt (u : Real)) +
    2 * (Real.sqrt (X : Real) * Q ^ 2)
theorem active_typeIIBlockMajorant_le
    (M X u : Nat) (Q : Real) (hQ : 0 <= Q) (hX : 2 <= X) (hu : 1 <= u)
    (hMX : M <= X) (hactive : u < 2 * M ∧ u < X / M) :
    typeIIBlockMajorant M (X / M) X Q <=
      2880 * Real.log (X : Real) ^ 2 * typeIISourceCore X u Q := by
  have hXnonneg : 0 <= (X : Real) := by positivity
  have hupos : 0 < (u : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hu)
  have hMnonneg : 0 <= (M : Real) := by positivity
  have hNnonneg : 0 <= ((X / M : Nat) : Real) := by positivity
  have hQnonneg : 0 <= Q := hQ
  have hMNnat : M * (X / M) <= X := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self X M
  have hMN : (M : Real) * ((X / M : Nat) : Real) <= (X : Real) := by
    exact_mod_cast hMNnat
  have huM : (u : Real) <= 2 * (M : Real) := by
    exact_mod_cast hactive.1.le
  have huN : (u : Real) <= ((X / M : Nat) : Real) := by
    exact_mod_cast hactive.2.le
  have hcore := typeII_sqrt_core_bound hXnonneg hupos hMnonneg hNnonneg hQnonneg
    hMN huM huN
  have hcore' :
      Real.sqrt (((((2 * M : Nat) : Real) + Q ^ 2) *
        ((2 * M : Nat) : Real)) *
          ((((X / M : Nat) : Real) + Q ^ 2) * ((X / M : Nat) : Real))) <=
        2 * (X : Real) + 3 * ((X : Real) * Q / Real.sqrt (u : Real)) +
          2 * (Real.sqrt (X : Real) * Q ^ 2) := by
    simpa [typeIISourceCore, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hcore
  have hcutoff : 16 + 4 * Real.log ((X : Real) + 1) <=
      40 * Real.log (X : Real) := by
    simpa using cutoffFactor_le_log_product X 1 1 hX (by norm_num) (by norm_num)
  have hMpos : 0 < M := by omega
  have hlogMX : Real.log (M : Real) <= Real.log (X : Real) := by
    apply Real.log_le_log
    · exact_mod_cast hMpos
    · exact_mod_cast hMX
  have hlogTwoX : Real.log 2 <= Real.log (X : Real) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast hX
  have hlogDouble : Real.log ((2 * M : Nat) : Real) <=
      2 * Real.log (X : Real) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num : Ne (2 : Real) 0)
      (by exact_mod_cast hMpos.ne' : Ne (M : Real) 0)]
    linarith
  have hlogX : 0 <= Real.log (X : Real) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) hX))
  have hsource : 0 <= typeIISourceCore X u Q := by
    unfold typeIISourceCore
    positivity
  rw [typeIIBlockMajorant_eq_core]
  calc
    36 * (16 + 4 * Real.log ((X : Real) + 1)) *
          Real.log ((2 * M : Nat) : Real) *
            Real.sqrt (((((2 * M : Nat) : Real) + Q ^ 2) *
              ((2 * M : Nat) : Real)) *
                ((((X / M : Nat) : Real) + Q ^ 2) *
                  ((X / M : Nat) : Real))) <=
        36 * (40 * Real.log (X : Real)) *
          (2 * Real.log (X : Real)) * typeIISourceCore X u Q := by
      unfold typeIISourceCore
      gcongr
    _ = 2880 * Real.log (X : Real) ^ 2 * typeIISourceCore X u Q := by ring
theorem dyadicExponentSet_card_le_log (X : Nat) (hX : 2 <= X) :
    ((dyadicExponentSet X).card : Real) <= 4 * Real.log (X : Real) := by
  have hXne : Ne X 0 := by omega
  have hpowNat : 2 ^ Nat.log 2 X <= X := Nat.pow_log_le_self 2 hXne
  have hpow : ((2 : Real) ^ Nat.log 2 X) <= (X : Real) := by
    exact_mod_cast hpowNat
  have hpowPos : 0 < ((2 : Real) ^ Nat.log 2 X) := by positivity
  have hlogPow : Real.log ((2 : Real) ^ Nat.log 2 X) <= Real.log (X : Real) :=
    Real.log_le_log hpowPos hpow
  rw [Real.log_pow] at hlogPow
  have hhalfLogTwo : (1 / 2 : Real) <= Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogTwoX : Real.log 2 <= Real.log (X : Real) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast hX
  have hcard : (dyadicExponentSet X).card = Nat.log 2 X + 1 := by
    simp [dyadicExponentSet]
  rw [hcard]
  push_cast
  nlinarith
theorem typeIIDyadicMean_le_sourceScale
    (u X : Nat) Q (hQ : 0 <= Q) (F : Fam) (hF : F.LS (Q ^ 2))
    (hu : 1 <= u) (hX : 2 <= X) :
    typeIIDyadicMean u u X F <=
      11520 * Real.log (X : Real) ^ 3 * typeIISourceCore X u Q := by
  have hbase := typeIIDyadicMean_le_sum_activeMajorants u u X Q hQ F hF hu hX
  have hlogX : 0 <= Real.log (X : Real) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) hX))
  have hsource : 0 <= typeIISourceCore X u Q := by
    unfold typeIISourceCore
    positivity
  let C : Real := 2880 * Real.log (X : Real) ^ 2 * typeIISourceCore X u Q
  have hC : 0 <= C := by dsimp [C]; positivity
  calc
    typeIIDyadicMean u u X F <=
        ∑ k ∈ activeDyadicExponentSet u u X,
          typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := hbase
    _ <= ∑ k ∈ activeDyadicExponentSet u u X, C := by
      apply Finset.sum_le_sum
      intro k hk
      have hkData := Finset.mem_filter.mp hk
      have hkLog : k <= Nat.log 2 X := by
        have := Finset.mem_range.mp hkData.1
        simp only [dyadicExponentSet] at hkData
        omega
      have hpowX : 2 ^ k <= X := by
        calc
          2 ^ k <= 2 ^ Nat.log 2 X := Nat.pow_le_pow_right (by omega) hkLog
          _ <= X := Nat.pow_log_le_self 2 (by omega)
      exact active_typeIIBlockMajorant_le (2 ^ k) X u Q hQ hX hu hpowX hkData.2
    _ = ((activeDyadicExponentSet u u X).card : Real) * C := by simp
    _ <= ((dyadicExponentSet X).card : Real) * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ <= (4 * Real.log (X : Real)) * C := by
      exact mul_le_mul_of_nonneg_right (dyadicExponentSet_card_le_log X hX) hC
    _ = 11520 * Real.log (X : Real) ^ 3 * typeIISourceCore X u Q := by
      dsimp [C]
      ring
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
noncomputable local instance polyaVinogradovUnitFintype
    (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
def oneIntegerCoefficient (_ : Int) : Complex := 1
theorem norm_intervalAdditiveResidueSum_one_eq_phaseSum
    {q : Nat} [NeZero q] (M : Int) (N : Nat) (u : (ZMod q)ˣ) :
    ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖ =
      ‖phaseSum N (unitFraction u : Real)‖ := by
  have hq : q ∈ Finset.Icc 1 q :=
    Finset.mem_Icc.mpr ⟨NeZero.pos q, le_rfl⟩
  rw [norm_intervalAdditiveResidueSum_eq_fareySample hq
    oneIntegerCoefficient M N u]
  simp [fareyAdditiveSample, shiftedIntervalCoefficients,
    oneIntegerCoefficient, phaseSum, fareyValue]
theorem unitValue_pos {q : Nat} [NeZero q] (hq : 1 < q) (u : (ZMod q)ˣ) :
    0 < u.val.val := by
  have hcoprime := unitFraction_coprime u
  have hne : Ne u.val.val 0 := by
    intro hzero
    have : q = 1 := by simpa [hzero] using hcoprime
    omega
  exact Nat.pos_of_ne_zero hne
theorem norm_phaseSum_unitFraction_le (N : Nat) {q : Nat} [NeZero q]
    (hq : 1 < q) (u : (ZMod q)ˣ) :
    ‖phaseSum N (unitFraction u : Real)‖ <=
      ((q : Real) / 2) *
        (((u.val.val : Real))⁻¹ + ((q - u.val.val : Nat) : Real)⁻¹) := by
  have hqpos : 0 < (q : Real) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have haposNat : 0 < u.val.val := unitValue_pos hq u
  have hapos : 0 < (u.val.val : Real) := by exact_mod_cast haposNat
  have haltNat : u.val.val < q := ZMod.val_lt u.val
  have haleNat : u.val.val <= q := haltNat.le
  have hbposNat : 0 < q - u.val.val := Nat.sub_pos_of_lt haltNat
  have hbpos : 0 < ((q - u.val.val : Nat) : Real) := by exact_mod_cast hbposNat
  have hfrac : (unitFraction u : Real) = (u.val.val : Real) / (q : Real) := by
    unfold unitFraction
    push_cast
    rfl
  have hfracPos : 0 < (unitFraction u : Real) := by rw [hfrac]; positivity
  have hfracLt : (unitFraction u : Real) < 1 := by
    rw [hfrac, div_lt_one hqpos]
    exact_mod_cast haltNat
  have hbase := norm_phaseSum_le_phaseDistance (N := N)
    hfracPos.ne' (by rw [abs_of_pos hfracPos]; exact hfracLt)
  apply hbase.trans
  rw [phaseDistance, abs_of_pos hfracPos]
  by_cases hside : (unitFraction u : Real) <= 1 - (unitFraction u : Real)
  · rw [min_eq_left hside, hfrac]
    have hidentity : 1 / (2 * ((u.val.val : Real) / (q : Real))) =
        ((q : Real) / 2) * (u.val.val : Real)⁻¹ := by
      field_simp [hqpos.ne', hapos.ne']
    rw [hidentity]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (inv_nonneg.mpr hbpos.le)) (by positivity)
  · rw [min_eq_right (le_of_not_ge hside), hfrac]
    have hcomplement : 1 - (u.val.val : Real) / (q : Real) =
        ((q - u.val.val : Nat) : Real) / (q : Real) := by
      rw [Nat.cast_sub haleNat]
      field_simp [hqpos.ne']
    rw [hcomplement]
    have hidentity : 1 / (2 * (((q - u.val.val : Nat) : Real) / (q : Real))) =
        ((q : Real) / 2) * ((q - u.val.val : Nat) : Real)⁻¹ := by
      field_simp [hqpos.ne', hbpos.ne']
    rw [hidentity]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (inv_nonneg.mpr hapos.le)) (by positivity)
def phaseReciprocalWeight (q a : Nat) : Real :=
  ((q : Real) / 2) * (((a : Real))⁻¹ + ((q - a : Nat) : Real)⁻¹)
def unitValues (q : Nat) : Finset Nat :=
  Finset.univ.image fun u : (ZMod q)ˣ => u.val.val
theorem unitValues_subset_Ico {q : Nat} [NeZero q] (hq : 1 < q) :
    unitValues q ⊆ Ico 1 q := by
  intro a ha
  rw [unitValues] at ha
  rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
  exact Finset.mem_Ico.mpr ⟨unitValue_pos hq u, ZMod.val_lt u.val⟩
theorem sum_unit_phaseReciprocalWeight_eq {q : Nat} [NeZero q] :
    ∑ u : (ZMod q)ˣ, phaseReciprocalWeight q u.val.val =
      ∑ a ∈ unitValues q, phaseReciprocalWeight q a := by
  rw [unitValues]
  symm
  apply Finset.sum_image
  intro u hu v hv huv
  apply Units.ext
  exact ZMod.val_injective q huv
theorem sum_phaseReciprocalWeight_Ico (q : Nat) (hq : 1 <= q) :
    ∑ a ∈ Ico 1 q, phaseReciprocalWeight q a =
      (q : Real) * (harmonic (q - 1) : Real) := by
  have hreflect :
      (∑ a ∈ Ico 1 q, ((q - a : Nat) : Real)⁻¹) =
        ∑ a ∈ Ico 1 q, (a : Real)⁻¹ := by
    simpa using
      (Finset.sum_Ico_reflect (fun a : Nat => (a : Real)⁻¹) 1
        (m := q) (n := q) (by omega))
  have hinterval : Ico 1 q = Icc 1 (q - 1) := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hharmonic :
      (∑ a ∈ Ico 1 q, (a : Real)⁻¹) =
        (harmonic (q - 1) : Real) := by
    rw [hinterval, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  unfold phaseReciprocalWeight
  rw [← Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  rw [hreflect, hharmonic]
  ring
theorem sum_unit_phaseSum_le_q_harmonic (M : Int) (N : Nat)
    {q : Nat} [NeZero q] (hq : 1 < q) :
    ∑ u : (ZMod q)ˣ,
        ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖ <=
      (q : Real) * (harmonic (q - 1) : Real) := by
  calc
    (∑ u : (ZMod q)ˣ,
        ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖) =
        ∑ u : (ZMod q)ˣ, ‖phaseSum N (unitFraction u : Real)‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      exact norm_intervalAdditiveResidueSum_one_eq_phaseSum M N u
    _ <= ∑ u : (ZMod q)ˣ, phaseReciprocalWeight q u.val.val := by
      apply Finset.sum_le_sum
      intro u hu
      exact norm_phaseSum_unitFraction_le N hq u
    _ = ∑ a ∈ unitValues q, phaseReciprocalWeight q a :=
      sum_unit_phaseReciprocalWeight_eq
    _ <= ∑ a ∈ Ico 1 q, phaseReciprocalWeight q a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (unitValues_subset_Ico hq)
      intro a haIco haUnits
      unfold phaseReciprocalWeight
      positivity
    _ = (q : Real) * (harmonic (q - 1) : Real) :=
      sum_phaseReciprocalWeight_Ico q hq.le
theorem harmonic_sub_one_le_two_log (q : Nat) (hq : 1 < q) :
    (harmonic (q - 1) : Real) <= 2 * Real.log (2 * (q : Real)) := by
  have hq1 : 1 <= q := hq.le
  have hsubposNat : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have hsubpos : 0 < ((q - 1 : Nat) : Real) := by exact_mod_cast hsubposNat
  have hsuble : ((q - 1 : Nat) : Real) <= (q : Real) := by
    exact_mod_cast Nat.sub_le q 1
  have hlogSub : Real.log ((q - 1 : Nat) : Real) <= Real.log (q : Real) :=
    Real.log_le_log hsubpos hsuble
  have hlogq : 0 <= Real.log (q : Real) := Real.log_nonneg (by exact_mod_cast hq1)
  have hhalfLogTwo : (1 / 2 : Real) <= Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogProduct : Real.log (2 * (q : Real)) =
      Real.log 2 + Real.log (q : Real) := by
    rw [Real.log_mul (by norm_num : Ne (2 : Real) 0)]
    exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hq))
  calc
    (harmonic (q - 1) : Real) <= 1 + Real.log ((q - 1 : Nat) : Real) :=
      harmonic_le_one_add_log (q - 1)
    _ <= 2 * Real.log (2 * (q : Real)) := by
      rw [hlogProduct]
      linarith
theorem sum_unit_phaseSum_le_log (M : Int) (N : Nat)
    {q : Nat} [NeZero q] (hq : 1 < q) :
    ∑ u : (ZMod q)ˣ,
        ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖ <=
      2 * (q : Real) * Real.log (2 * (q : Real)) := by
  calc
    _ <= (q : Real) * (harmonic (q - 1) : Real) :=
      sum_unit_phaseSum_le_q_harmonic M N hq
    _ <= (q : Real) * (2 * Real.log (2 * (q : Real))) := by
      exact mul_le_mul_of_nonneg_left (harmonic_sub_one_le_two_log q hq) (by positivity)
    _ = 2 * (q : Real) * Real.log (2 * (q : Real)) := by ring
theorem norm_unitCharacterSum_intervalOne_le_log (M : Int) (N : Nat)
    {q : Nat} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter Complex q) :
    ‖unitCharacterSum
        (intervalAdditiveResidueSum oneIntegerCoefficient M N q) chi‖ <=
      2 * (q : Real) * Real.log (2 * (q : Real)) := by
  unfold unitCharacterSum
  calc
    ‖∑ u : (ZMod q)ˣ,
        intervalAdditiveResidueSum oneIntegerCoefficient M N q u *
          chi (u : ZMod q)‖ <=
        ∑ u : (ZMod q)ˣ,
          ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u *
            chi (u : ZMod q)‖ := norm_sum_le _ _
    _ = ∑ u : (ZMod q)ˣ,
        ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [norm_mul, DirichletCharacter.unit_norm_eq_one, mul_one]
    _ <= _ := sum_unit_phaseSum_le_log M N hq
theorem polyaVinogradov {q : Nat} [NeZero q] (hq : 1 < q)
    {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (M : Int) (N : Nat) :
    ‖intervalCharacterSum oneIntegerCoefficient M N q chi‖ <=
      2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) := by
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  have hqnonneg : 0 <= (q : Real) := by positivity
  have hsqrtPos : 0 < Real.sqrt (q : Real) := Real.sqrt_pos.2 (by
    exact_mod_cast (lt_trans Nat.zero_lt_one hq))
  have hgauss : ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ = Real.sqrt (q : Real) := by
    have hsq := norm_gaussSum_stdAddChar_sq hchiInv
    nlinarith [Real.sq_sqrt hqnonneg, norm_nonneg (gaussSum chi⁻¹ ZMod.stdAddChar),
      Real.sqrt_nonneg (q : Real)]
  have hinversion := congrArg norm
    (gauss_mul_intervalCharacterSum hchi oneIntegerCoefficient M N)
  rw [norm_mul, hgauss] at hinversion
  have hunit := norm_unitCharacterSum_intervalOne_le_log M N hq chi⁻¹
  have hscaled :
      Real.sqrt (q : Real) *
          ‖intervalCharacterSum oneIntegerCoefficient M N q chi‖ <=
        Real.sqrt (q : Real) *
          (2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real))) := by
    calc
      _ = ‖unitCharacterSum
          (intervalAdditiveResidueSum oneIntegerCoefficient M N q) chi⁻¹‖ := hinversion
      _ <= 2 * (q : Real) * Real.log (2 * (q : Real)) := hunit
      _ = Real.sqrt (q : Real) *
          (2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real))) := by
        let L : Real := Real.log (2 * (q : Real))
        change 2 * (q : Real) * L =
          Real.sqrt (q : Real) * (2 * Real.sqrt (q : Real) * L)
        calc
          2 * (q : Real) * L =
              2 * (Real.sqrt (q : Real) * Real.sqrt (q : Real)) * L := by
            rw [Real.mul_self_sqrt hqnonneg]
          _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left hsqrtPos).mp hscaled
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def logWeightedCharacterPrefix (L q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 L, (Real.log (n : Real) : Complex) * chi (n : ZMod q)
theorem intervalCharacterSum_one_eq_sum_range (N q : Nat)
    (chi : DirichletCharacter Complex q) :
    intervalCharacterSum oneIntegerCoefficient 0 N q chi =
      ∑ i ∈ range N, chi ((i + 1 : Nat) : ZMod q) := by
  calc
    intervalCharacterSum oneIntegerCoefficient 0 N q chi =
        positiveCharacterSum (fun _ : Nat => (1 : Complex)) N q chi := by
      rfl
    _ = ∑ n ∈ Icc 1 N, chi (n : ZMod q) := by
      rw [positiveCharacterSum_eq_sum_nat]
      simp
    _ = ∑ i ∈ range N, chi ((i + 1 : Nat) : ZMod q) := by
      apply Finset.sum_bij (fun n _ => n - 1)
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        simp only [Finset.mem_range]
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro i hi
        refine ⟨i + 1, ?_, ?_⟩
        · simp only [Finset.mem_Icc, Nat.one_le_iff_ne_zero, ne_eq]
          constructor
          · omega
          · exact Nat.succ_le_iff.mpr (Finset.mem_range.mp hi)
        · omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        congr 2
        omega
theorem logWeightedCharacterPrefix_eq_sum_range (L q : Nat)
    (chi : DirichletCharacter Complex q) :
    logWeightedCharacterPrefix L q chi =
      ∑ i ∈ range L,
        (Real.log ((i + 1 : Nat) : Real) : Complex) *
          chi ((i + 1 : Nat) : ZMod q) := by
  unfold logWeightedCharacterPrefix
  apply Finset.sum_bij (fun n _ => n - 1)
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_Icc] at hn₁ hn₂
    omega
  · intro i hi
    have hil : i < L := Finset.mem_range.mp hi
    refine ⟨i + 1, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have hback : n - 1 + 1 = n := Nat.sub_add_cancel hn.1
    rw [hback]
theorem logWeightedCharacterPrefix_by_parts (L q : Nat)
    (chi : DirichletCharacter Complex q) :
    logWeightedCharacterPrefix L q chi =
      (Real.log (L : Real) : Complex) *
          intervalCharacterSum oneIntegerCoefficient 0 L q chi -
        ∑ i ∈ range (L - 1),
          (Real.log ((i + 2 : Nat) : Real) -
              Real.log ((i + 1 : Nat) : Real) : Real) •
            intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi := by
  by_cases hL : L = 0
  · simp [hL, logWeightedCharacterPrefix, intervalCharacterSum]
  rw [logWeightedCharacterPrefix_eq_sum_range]
  change (∑ i ∈ range L,
      Real.log ((i + 1 : Nat) : Real) • chi ((i + 1 : Nat) : ZMod q)) = _
  change _ = Real.log (L : Real) •
      intervalCharacterSum oneIntegerCoefficient 0 L q chi - _
  have hparts := Finset.sum_range_by_parts
    (fun i : Nat => Real.log ((i + 1 : Nat) : Real))
    (fun i : Nat => chi ((i + 1 : Nat) : ZMod q)) L
  rw [hparts]
  simp_rw [← intervalCharacterSum_one_eq_sum_range]
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  rw [Nat.sub_add_cancel hLpos]
theorem sum_log_successive_differences (K : Nat) :
    ∑ i ∈ range K,
        (Real.log ((i + 2 : Nat) : Real) -
          Real.log ((i + 1 : Nat) : Real)) =
      Real.log ((K + 1 : Nat) : Real) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring
theorem log_successive_difference_nonneg (i : Nat) :
    0 <= Real.log ((i + 2 : Nat) : Real) -
      Real.log ((i + 1 : Nat) : Real) := by
  apply sub_nonneg.mpr
  apply Real.log_le_log
  · positivity
  · exact_mod_cast (show i + 1 <= i + 2 by omega)
theorem norm_logWeightedCharacterPrefix_le_of_prefix_bound
    (L q : Nat) (chi : DirichletCharacter Complex q) (B : Real)
    (hB : 0 <= B)
    (hprefix : ∀ k, k <= L ->
      ‖intervalCharacterSum oneIntegerCoefficient 0 k q chi‖ <= B) :
    ‖logWeightedCharacterPrefix L q chi‖ <=
      2 * B * Real.log ((L + 1 : Nat) : Real) := by
  by_cases hL : L = 0
  · simp [hL, logWeightedCharacterPrefix]
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  have hlogL : 0 <= Real.log (L : Real) := Real.log_natCast_nonneg L
  have hmain :
      ‖logWeightedCharacterPrefix L q chi‖ <=
        Real.log (L : Real) * B + Real.log (L : Real) * B := by
    rw [logWeightedCharacterPrefix_by_parts]
    calc
      ‖(Real.log (L : Real) : Complex) *
            intervalCharacterSum oneIntegerCoefficient 0 L q chi -
          ∑ i ∈ range (L - 1),
            (Real.log ((i + 2 : Nat) : Real) -
                Real.log ((i + 1 : Nat) : Real) : Real) •
              intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi‖ <=
          ‖(Real.log (L : Real) : Complex) *
              intervalCharacterSum oneIntegerCoefficient 0 L q chi‖ +
            ‖∑ i ∈ range (L - 1),
              (Real.log ((i + 2 : Nat) : Real) -
                  Real.log ((i + 1 : Nat) : Real) : Real) •
                intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi‖ :=
        norm_sub_le _ _
      _ <= Real.log (L : Real) * B +
          ∑ i ∈ range (L - 1),
            (Real.log ((i + 2 : Nat) : Real) -
              Real.log ((i + 1 : Nat) : Real)) * B := by
        apply add_le_add
        · rw [norm_mul]
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogL]
          exact mul_le_mul_of_nonneg_left (hprefix L le_rfl) hlogL
        · calc
            ‖∑ i ∈ range (L - 1),
                (Real.log ((i + 2 : Nat) : Real) -
                    Real.log ((i + 1 : Nat) : Real) : Real) •
                  intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi‖ <=
                ∑ i ∈ range (L - 1),
                  ‖(Real.log ((i + 2 : Nat) : Real) -
                      Real.log ((i + 1 : Nat) : Real) : Real) •
                    intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi‖ :=
              norm_sum_le _ _
            _ <= ∑ i ∈ range (L - 1),
                (Real.log ((i + 2 : Nat) : Real) -
                  Real.log ((i + 1 : Nat) : Real)) * B := by
              apply Finset.sum_le_sum
              intro i hi
              have hiL : i + 1 <= L := by
                have hirange := Finset.mem_range.mp hi
                omega
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (log_successive_difference_nonneg i)]
              exact mul_le_mul_of_nonneg_left (hprefix (i + 1) hiL)
                (log_successive_difference_nonneg i)
      _ = Real.log (L : Real) * B + Real.log (L : Real) * B := by
        rw [← Finset.sum_mul, sum_log_successive_differences]
        rw [Nat.sub_add_cancel hLpos]
  have hlogMono : Real.log (L : Real) <=
      Real.log ((L + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · exact_mod_cast hLpos
    · exact_mod_cast (show L <= L + 1 by omega)
  calc
    ‖logWeightedCharacterPrefix L q chi‖ <=
        Real.log (L : Real) * B + Real.log (L : Real) * B := hmain
    _ = 2 * B * Real.log (L : Real) := by ring
    _ <= 2 * B * Real.log ((L + 1 : Nat) : Real) := by
      exact mul_le_mul_of_nonneg_left hlogMono (by positivity)
theorem norm_logWeightedCharacterPrefix_le {q : Nat} [NeZero q]
    (hq : 1 < q) {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (L : Nat) :
    ‖logWeightedCharacterPrefix L q chi‖ <=
      4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
        Real.log ((L + 1 : Nat) : Real) := by
  have hlogq : 0 <= Real.log (2 * (q : Real)) := by
    apply Real.log_nonneg
    have : (1 : Real) <= (q : Real) := by exact_mod_cast hq.le
    linarith
  have hbound := norm_logWeightedCharacterPrefix_le_of_prefix_bound
    L q chi (2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)))
    (by positivity) (fun k hk => polyaVinogradov hq hchi 0 k)
  convert hbound using 1
  all_goals ring
theorem norm_logWeightedCharacterPrefix_trivial (L q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖logWeightedCharacterPrefix L q chi‖ <=
      (L : Real) * Real.log ((L + 1 : Nat) : Real) := by
  unfold logWeightedCharacterPrefix
  calc
    ‖∑ n ∈ Icc 1 L,
        (Real.log (n : Real) : Complex) * chi (n : ZMod q)‖ <=
        ∑ n ∈ Icc 1 L,
          ‖(Real.log (n : Real) : Complex) * chi (n : ZMod q)‖ :=
      norm_sum_le _ _
    _ <= ∑ n ∈ Icc 1 L,
        Real.log ((L + 1 : Nat) : Real) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnBounds := Finset.mem_Icc.mp hn
      have hlogn : 0 <= Real.log (n : Real) := Real.log_natCast_nonneg n
      have hlog : Real.log (n : Real) <=
          Real.log ((L + 1 : Nat) : Real) := by
        apply Real.log_le_log
        · exact_mod_cast (show 0 < n by omega)
        · exact_mod_cast (show n <= L + 1 by omega)
      calc
        ‖(Real.log (n : Real) : Complex) * chi (n : ZMod q)‖ =
            Real.log (n : Real) * ‖chi (n : ZMod q)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogn]
        _ <= Real.log (n : Real) * 1 := by
          exact mul_le_mul_of_nonneg_left
            (DirichletCharacter.norm_le_one chi (n : ZMod q)) hlogn
        _ <= Real.log ((L + 1 : Nat) : Real) := by simpa using hlog
    _ = (L : Real) * Real.log ((L + 1 : Nat) : Real) := by simp
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
def typeIOneCharacterSum (v y q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ m ∈ Icc 1 y,
    if m <= v then
      (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
        chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi
    else 0
theorem vaughanS1_eq_typeIOneCharacterSum (v y q : Nat)
    (chi : DirichletCharacter Complex q) :
    vaughanS1 v y (fun n => chi (n : ZMod q)) =
      typeIOneCharacterSum v y q chi := by
  unfold vaughanS1 weightedKernelSum
  simp_rw [typeI1Kernel_apply]
  push_cast
  simp_rw [Finset.sum_mul]
  have hreindex :
      (∑ n ∈ Icc 1 y, ∑ pair ∈ Nat.divisorsAntidiagonal n,
        (((if pair.1 <= v then
            ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.1 : Real)
          else 0) : Real) : Complex) * Complex.log (pair.2 : Complex) * chi (n : ZMod q)) =
        ∑ n ∈ Icc 1 y, ∑ pair ∈ Nat.divisorsAntidiagonal n,
          (((if pair.1 <= v then
              ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.1 : Real)
            else 0) : Real) : Complex) * Complex.log (pair.2 : Complex) *
              chi ((pair.1 * pair.2 : Nat) : ZMod q) := by
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro pair hp
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
  rw [hreindex]
  have hhyper := sum_divisorsAntidiagonal_Icc_eq_hyperbola
    (fun m k =>
      ((((if m <= v then
          ((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real)
        else 0) : Real) : Complex) * Complex.log (k : Complex) *
          chi ((m * k : Nat) : ZMod q))) y
  rw [hhyper]
  unfold typeIOneCharacterSum
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hmv : m <= v
  · simp only [hmv, if_true]
    unfold logWeightedCharacterPrefix
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hchiMul : chi ((m * k : Nat) : ZMod q) =
        chi (m : ZMod q) * chi (k : ZMod q) := by
      rw [Nat.cast_mul, map_mul]
    rw [hchiMul, ← Complex.natCast_log]
    ring
  · simp [hmv]
theorem norm_realMoebius_le_one (m : Nat) :
    ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex)‖ <= 1 := by
  rcases ArithmeticFunction.moebius_eq_or m with hzero | hone | hneg
  · simp [hzero]
  · simp [hone]
  · simp [hneg]
theorem norm_typeIOneCharacterSum_le {q : Nat} [NeZero q]
    (hq : 1 < q) {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (v y : Nat) :
    ‖typeIOneCharacterSum v y q chi‖ <=
      (v : Real) *
        (4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
          Real.log ((y + 1 : Nat) : Real)) := by
  let C : Real :=
    4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
      Real.log ((y + 1 : Nat) : Real)
  have hlogq : 0 <= Real.log (2 * (q : Real)) := by
    apply Real.log_nonneg
    have : (1 : Real) <= (q : Real) := by exact_mod_cast hq.le
    linarith
  have hlogy : 0 <= Real.log ((y + 1 : Nat) : Real) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 <= y + 1 by omega)
  have hfront : 0 <=
      4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) := by
    positivity
  have hC : 0 <= C := by
    dsimp [C]
    exact mul_nonneg hfront hlogy
  let active : Finset Nat := (Icc 1 y).filter fun m => m <= v
  have hrewrite : typeIOneCharacterSum v y q chi =
      ∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi := by
    unfold typeIOneCharacterSum active
    rw [Finset.sum_filter]
  have hterm : ∀ m ∈ active,
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <= C := by
    intro m hm
    have hprefix : ‖logWeightedCharacterPrefix (y / m) q chi‖ <= C := by
      calc
        ‖logWeightedCharacterPrefix (y / m) q chi‖ <=
            4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
              Real.log (((y / m) + 1 : Nat) : Real) :=
          norm_logWeightedCharacterPrefix_le hq hchi (y / m)
        _ <= C := by
          dsimp [C]
          have hnat : y / m + 1 <= y + 1 :=
            Nat.add_le_add_right (Nat.div_le_self y m) 1
          have hlog : Real.log (((y / m) + 1 : Nat) : Real) <=
              Real.log ((y + 1 : Nat) : Real) := by
            apply Real.log_le_log
            · positivity
            · exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_left hlog hfront
    calc
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ =
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex)‖ *
            ‖chi (m : ZMod q)‖ *
              ‖logWeightedCharacterPrefix (y / m) q chi‖ := by
        rw [norm_mul, norm_mul]
      _ <= 1 * 1 * C := by
        gcongr
        · exact norm_realMoebius_le_one m
        · exact DirichletCharacter.norm_le_one chi (m : ZMod q)
      _ = C := by ring
  have hactive : active ⊆ Icc 1 v := by
    intro m hm
    simp only [active, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1.1, hm.2⟩
  have hcardNat : active.card <= v := by
    have := Finset.card_le_card hactive
    simpa using this
  have hcard : (active.card : Real) <= (v : Real) := by exact_mod_cast hcardNat
  rw [hrewrite]
  calc
    ‖∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <=
        ∑ m ∈ active,
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
            chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ :=
      norm_sum_le _ _
    _ <= ∑ m ∈ active, C := by
      exact Finset.sum_le_sum hterm
    _ = (active.card : Real) * C := by simp
    _ <= (v : Real) * C := mul_le_mul_of_nonneg_right hcard hC
    _ = (v : Real) *
        (4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
          Real.log ((y + 1 : Nat) : Real)) := by rfl
theorem harmonic_le_three_log_add_one (y : Nat) :
    (harmonic y : Real) <= 3 * Real.log ((y + 1 : Nat) : Real) := by
  by_cases hy : y = 0
  · simp [hy]
  have hypos : 0 < y := Nat.pos_of_ne_zero hy
  have hlogMono : Real.log (y : Real) <=
      Real.log ((y + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · exact_mod_cast hypos
    · exact_mod_cast (show y <= y + 1 by omega)
  have hhalfLogTwo : (1 / 2 : Real) <= Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogTwo : Real.log 2 <= Real.log ((y + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast (show 2 <= y + 1 by omega)
  calc
    (harmonic y : Real) <= 1 + Real.log (y : Real) :=
      harmonic_le_one_add_log y
    _ <= 3 * Real.log ((y + 1 : Nat) : Real) := by linarith
theorem norm_typeIOneCharacterSum_trivial (v y q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖typeIOneCharacterSum v y q chi‖ <=
      3 * (y : Real) * Real.log ((y + 1 : Nat) : Real) ^ 2 := by
  let active : Finset Nat := (Icc 1 y).filter fun m => m <= v
  have hrewrite : typeIOneCharacterSum v y q chi =
      ∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi := by
    unfold typeIOneCharacterSum active
    rw [Finset.sum_filter]
  have hlogy : 0 <= Real.log ((y + 1 : Nat) : Real) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 <= y + 1 by omega)
  have hterm : ∀ m ∈ active,
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <=
        (y : Real) * (m : Real)⁻¹ * Real.log ((y + 1 : Nat) : Real) := by
    intro m hm
    have hmActive := Finset.mem_filter.mp hm
    have hmpos : 0 < m := (Finset.mem_Icc.mp hmActive.1).1
    have hprefix : ‖logWeightedCharacterPrefix (y / m) q chi‖ <=
        (y : Real) * (m : Real)⁻¹ * Real.log ((y + 1 : Nat) : Real) := by
      have hfloor : ((y / m : Nat) : Real) <= (y : Real) / (m : Real) :=
        Nat.cast_div_le
      have hnat : y / m + 1 <= y + 1 :=
        Nat.add_le_add_right (Nat.div_le_self y m) 1
      have hlog : Real.log (((y / m) + 1 : Nat) : Real) <=
          Real.log ((y + 1 : Nat) : Real) := by
        apply Real.log_le_log
        · positivity
        · exact_mod_cast hnat
      calc
        ‖logWeightedCharacterPrefix (y / m) q chi‖ <=
            ((y / m : Nat) : Real) *
              Real.log (((y / m) + 1 : Nat) : Real) :=
          norm_logWeightedCharacterPrefix_trivial (y / m) q chi
        _ <= ((y : Real) / (m : Real)) *
              Real.log (((y / m) + 1 : Nat) : Real) :=
          mul_le_mul_of_nonneg_right hfloor (Real.log_natCast_nonneg _)
        _ <= ((y : Real) / (m : Real)) *
              Real.log ((y + 1 : Nat) : Real) := by
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (y : Real) * (m : Real)⁻¹ *
              Real.log ((y + 1 : Nat) : Real) := by
          rw [div_eq_mul_inv]
    calc
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ =
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex)‖ *
            ‖chi (m : ZMod q)‖ *
              ‖logWeightedCharacterPrefix (y / m) q chi‖ := by
        rw [norm_mul, norm_mul]
      _ <= 1 * 1 *
          ((y : Real) * (m : Real)⁻¹ * Real.log ((y + 1 : Nat) : Real)) := by
        gcongr
        · exact norm_realMoebius_le_one m
        · exact DirichletCharacter.norm_le_one chi (m : ZMod q)
      _ = (y : Real) * (m : Real)⁻¹ *
          Real.log ((y + 1 : Nat) : Real) := by ring
  have hactive : active ⊆ Icc 1 y := by
    exact fun m hm => (Finset.mem_filter.mp hm).1
  have hharmonic :
      ∑ m ∈ Icc 1 y, (m : Real)⁻¹ = (harmonic y : Real) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [hrewrite]
  calc
    ‖∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <=
        ∑ m ∈ active,
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
            chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ :=
      norm_sum_le _ _
    _ <= ∑ m ∈ active,
        (y : Real) * (m : Real)⁻¹ *
          Real.log ((y + 1 : Nat) : Real) := Finset.sum_le_sum hterm
    _ <= ∑ m ∈ Icc 1 y,
        (y : Real) * (m : Real)⁻¹ *
          Real.log ((y + 1 : Nat) : Real) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hactive
      intro m hmAll hmActive
      positivity
    _ = (y : Real) * (harmonic y : Real) *
        Real.log ((y + 1 : Nat) : Real) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hharmonic]
    _ <= (y : Real) *
        (3 * Real.log ((y + 1 : Nat) : Real)) *
          Real.log ((y + 1 : Nat) : Real) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (harmonic_le_three_log_add_one y) (by positivity)) hlogy
    _ = 3 * (y : Real) * Real.log ((y + 1 : Nat) : Real) ^ 2 := by ring
theorem primitiveCharacters_card_le_totient (q : Nat) [NeZero q] :
    (primitiveCharacters q).card <= q.totient := by
  calc
    (primitiveCharacters q).card <=
        (Finset.univ : Finset (DirichletCharacter Complex q)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = q.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex q
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
def typeITwoKernelCoefficient (u v m : Nat) : Real :=
  ∑ factors ∈ Nat.divisorsAntidiagonal m,
    (if factors.1 <= u then ArithmeticFunction.vonMangoldt factors.1 else 0) *
      (if factors.2 <= v then
        ((ArithmeticFunction.moebius : ArithmeticFunction Real) factors.2)
      else 0)
theorem typeI2Kernel_apply_coefficients (u v n : Nat) :
    typeI2Kernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        typeITwoKernelCoefficient u v pair.1 *
          ((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2) := by
  rw [typeI2Kernel_apply]
  rfl
theorem typeITwoKernelCoefficient_abs_le_log (u v m : Nat) :
    |typeITwoKernelCoefficient u v m| <= Real.log (m : Real) := by
  calc
    |typeITwoKernelCoefficient u v m| <=
        ∑ factors ∈ Nat.divisorsAntidiagonal m,
          |(if factors.1 <= u then ArithmeticFunction.vonMangoldt factors.1 else 0) *
            (if factors.2 <= v then
              ((ArithmeticFunction.moebius : ArithmeticFunction Real) factors.2)
            else 0)| := by
      unfold typeITwoKernelCoefficient
      exact Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ factors ∈ Nat.divisorsAntidiagonal m,
          ArithmeticFunction.vonMangoldt factors.1 *
            ((ArithmeticFunction.zeta : ArithmeticFunction Real) factors.2) := by
      apply Finset.sum_le_sum
      intro factors hfactors
      have hright : Ne factors.2 0 :=
        Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
      have hlambda : 0 <= ArithmeticFunction.vonMangoldt factors.1 :=
        ArithmeticFunction.vonMangoldt_nonneg
      by_cases hleftCutoff : factors.1 <= u
      · by_cases hrightCutoff : factors.2 <= v
        · rcases ArithmeticFunction.moebius_eq_or factors.2 with hzero | hone | hneg
          · simp [hleftCutoff, hrightCutoff, hzero,
              ArithmeticFunction.zeta_apply_ne hright,
              ArithmeticFunction.vonMangoldt_nonneg]
          · simp [hleftCutoff, hrightCutoff, hone,
              ArithmeticFunction.zeta_apply_ne hright,
              abs_of_nonneg hlambda]
          · simp [hleftCutoff, hrightCutoff, hneg,
              ArithmeticFunction.zeta_apply_ne hright,
              abs_of_nonneg hlambda]
        · simp [hleftCutoff, hrightCutoff,
            ArithmeticFunction.zeta_apply_ne hright,
            ArithmeticFunction.vonMangoldt_nonneg]
      · simp [hleftCutoff, ArithmeticFunction.zeta_apply_ne hright,
          ArithmeticFunction.vonMangoldt_nonneg]
    _ = (ArithmeticFunction.vonMangoldt *
        (ArithmeticFunction.zeta : ArithmeticFunction Real)) m := by
      rw [ArithmeticFunction.mul_apply]
    _ = Real.log (m : Real) := by
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rfl
def typeITwoCharacterSum (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m),
    (typeITwoKernelCoefficient u v m : Complex) *
      chi ((m * n : Nat) : ZMod q)
theorem vaughanS2_eq_typeITwoCharacterSum (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    vaughanS2 u v Y (fun n => chi (n : ZMod q)) =
      typeITwoCharacterSum u v Y q chi := by
  unfold vaughanS2 weightedKernelSum
  simp_rw [typeI2Kernel_apply_coefficients]
  push_cast
  simp_rw [Finset.sum_mul]
  have hreindex :
      (∑ k ∈ Icc 1 Y, ∑ pair ∈ Nat.divisorsAntidiagonal k,
        (typeITwoKernelCoefficient u v pair.1 : Complex) *
          (((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2 : Real) : Complex) *
            chi (k : ZMod q)) =
        ∑ k ∈ Icc 1 Y, ∑ pair ∈ Nat.divisorsAntidiagonal k,
          (typeITwoKernelCoefficient u v pair.1 : Complex) *
            (((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2 : Real) : Complex) *
              chi ((pair.1 * pair.2 : Nat) : ZMod q) := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro pair hpair
    rw [(Nat.mem_divisorsAntidiagonal.mp hpair).1]
  rw [hreindex]
  have hhyper := sum_divisorsAntidiagonal_Icc_eq_hyperbola
    (fun m n =>
      (typeITwoKernelCoefficient u v m : Complex) *
        (((ArithmeticFunction.zeta : ArithmeticFunction Real) n : Real) : Complex) *
          chi ((m * n : Nat) : ZMod q)) Y
  rw [hhyper]
  unfold typeITwoCharacterSum
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : Ne n 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  simp [ArithmeticFunction.zeta_apply_ne hn0]
theorem intervalCharacterSum_one_eq_Icc (L q : Nat)
    (chi : DirichletCharacter Complex q) :
    intervalCharacterSum oneIntegerCoefficient 0 L q chi =
      ∑ n ∈ Icc 1 L, chi (n : ZMod q) := by
  calc
    intervalCharacterSum oneIntegerCoefficient 0 L q chi =
        positiveCharacterSum (fun _ : Nat => (1 : Complex)) L q chi := by
      rfl
    _ = ∑ n ∈ Icc 1 L, chi (n : ZMod q) := by
      rw [positiveCharacterSum_eq_sum_nat]
      simp
theorem typeITwoInnerSum_eq_prefix (u v Y m q : Nat)
    (chi : DirichletCharacter Complex q) :
    (∑ n ∈ Icc 1 (Y / m),
      (typeITwoKernelCoefficient u v m : Complex) *
        chi ((m * n : Nat) : ZMod q)) =
      (typeITwoKernelCoefficient u v m : Complex) * chi (m : ZMod q) *
        intervalCharacterSum oneIntegerCoefficient 0 (Y / m) q chi := by
  rw [intervalCharacterSum_one_eq_Icc]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Nat.cast_mul, map_mul]
  ring
def typeITwoSmallCharacterSum (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ m ∈ (Icc 1 Y).filter (fun m => m <= u), ∑ n ∈ Icc 1 (Y / m),
    (typeITwoKernelCoefficient u v m : Complex) *
      chi ((m * n : Nat) : ZMod q)
def typeITwoLargeCharacterSum (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ m ∈ (Icc 1 Y).filter (fun m => u < m), ∑ n ∈ Icc 1 (Y / m),
    (typeITwoKernelCoefficient u v m : Complex) *
      chi ((m * n : Nat) : ZMod q)
theorem typeITwoCharacterSum_eq_small_add_large (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    typeITwoCharacterSum u v Y q chi =
      typeITwoSmallCharacterSum u v Y q chi +
        typeITwoLargeCharacterSum u v Y q chi := by
  let F : Nat -> Complex := fun m =>
    ∑ n ∈ Icc 1 (Y / m),
      (typeITwoKernelCoefficient u v m : Complex) *
        chi ((m * n : Nat) : ZMod q)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Icc 1 Y) (fun m => m <= u) F
  unfold typeITwoCharacterSum typeITwoSmallCharacterSum typeITwoLargeCharacterSum
  change (∑ m ∈ Icc 1 Y, F m) =
    (∑ m ∈ (Icc 1 Y).filter (fun m => m <= u), F m) +
      ∑ m ∈ (Icc 1 Y).filter (fun m => u < m), F m
  rw [hsplit.symm]
  simp only [not_le]
theorem norm_typeITwoSmallCharacterSum_le {q : Nat} [NeZero q]
    (hq : 1 < q) {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (u v Y : Nat) :
    ‖typeITwoSmallCharacterSum u v Y q chi‖ <=
      (u : Real) *
        (2 * Real.log (u : Real) * Real.sqrt (q : Real) *
          Real.log (2 * (q : Real))) := by
  let active : Finset Nat := (Icc 1 Y).filter fun m => m <= u
  let C : Real :=
    2 * Real.log (u : Real) * Real.sqrt (q : Real) *
      Real.log (2 * (q : Real))
  have hlogq : 0 <= Real.log (2 * (q : Real)) := by
    apply Real.log_nonneg
    have hqone : (1 : Real) <= (q : Real) := by exact_mod_cast hq.le
    linarith
  have hterm : ∀ m ∈ active,
      ‖∑ n ∈ Icc 1 (Y / m),
        (typeITwoKernelCoefficient u v m : Complex) *
          chi ((m * n : Nat) : ZMod q)‖ <= C := by
    intro m hm
    have hmData := Finset.mem_filter.mp hm
    have hmpos : 0 < m := (Finset.mem_Icc.mp hmData.1).1
    have hupos : 0 < u := lt_of_lt_of_le hmpos hmData.2
    have hlogu : 0 <= Real.log (u : Real) :=
      Real.log_nonneg (by exact_mod_cast hupos)
    have hcoeff : ‖(typeITwoKernelCoefficient u v m : Complex)‖ <=
        Real.log (u : Real) := by
      calc
        ‖(typeITwoKernelCoefficient u v m : Complex)‖ =
            |typeITwoKernelCoefficient u v m| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        _ <= Real.log (m : Real) := typeITwoKernelCoefficient_abs_le_log u v m
        _ <= Real.log (u : Real) := by
          apply Real.log_le_log
          · exact_mod_cast hmpos
          · exact_mod_cast hmData.2
    rw [typeITwoInnerSum_eq_prefix]
    calc
      ‖(typeITwoKernelCoefficient u v m : Complex) * chi (m : ZMod q) *
          intervalCharacterSum oneIntegerCoefficient 0 (Y / m) q chi‖ =
          ‖(typeITwoKernelCoefficient u v m : Complex)‖ *
            ‖chi (m : ZMod q)‖ *
              ‖intervalCharacterSum oneIntegerCoefficient 0 (Y / m) q chi‖ := by
        rw [norm_mul, norm_mul]
      _ <= Real.log (u : Real) * 1 *
          (2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real))) := by
        gcongr
        · exact DirichletCharacter.norm_le_one chi (m : ZMod q)
        · exact polyaVinogradov hq hchi 0 (Y / m)
      _ = C := by
        dsimp [C]
        ring
  have hactive : active ⊆ Icc 1 u := by
    intro m hm
    have hmData := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmData.1).1, hmData.2⟩
  have hcard : ((active.card : Nat) : Real) <= (u : Real) := by
    have hcardNat : active.card <= u := by
      calc
        active.card <= (Icc 1 u).card := Finset.card_le_card hactive
        _ = u := by simp
    exact_mod_cast hcardNat
  have hC : 0 <= C := by
    by_cases hu : u = 0
    · simp [C, hu]
    · dsimp [C]
      have hlogu : 0 <= Real.log (u : Real) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu)
      positivity
  unfold typeITwoSmallCharacterSum
  change ‖∑ m ∈ active, ∑ n ∈ Icc 1 (Y / m),
      (typeITwoKernelCoefficient u v m : Complex) *
        chi ((m * n : Nat) : ZMod q)‖ <= _
  calc
    _ <= ∑ m ∈ active, ‖∑ n ∈ Icc 1 (Y / m),
        (typeITwoKernelCoefficient u v m : Complex) *
          chi ((m * n : Nat) : ZMod q)‖ := norm_sum_le _ _
    _ <= ∑ m ∈ active, C := Finset.sum_le_sum hterm
    _ = (active.card : Real) * C := by simp
    _ <= (u : Real) * C := mul_le_mul_of_nonneg_right hcard hC
    _ = (u : Real) *
        (2 * Real.log (u : Real) * Real.sqrt (q : Real) *
          Real.log (2 * (q : Real))) := by
      dsimp [C]
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def typeITwoBlockLeftCoefficient (u v M m : Nat) : Complex :=
  if u < m ∧ M < m ∧ m <= 2 * M then
    (typeITwoKernelCoefficient u v m : Complex)
  else 0
def typeITwoRightCoefficient (_ : Nat) : Complex := 1
theorem norm_typeITwoBlockLeftCoefficient_le (u v M m : Nat) :
    ‖typeITwoBlockLeftCoefficient u v M m‖ <=
      Real.log ((2 * M : Nat) : Real) := by
  by_cases hsupport : u < m ∧ M < m ∧ m <= 2 * M
  · rw [typeITwoBlockLeftCoefficient, if_pos hsupport]
    have hlog := typeITwoKernelCoefficient_abs_le_log u v m
    have hlogMono : Real.log (m : Real) <= Real.log ((2 * M : Nat) : Real) := by
      apply Real.log_le_log
      · exact_mod_cast (show 0 < m by omega)
      · exact_mod_cast hsupport.2.2
    simpa [Complex.norm_real, Real.norm_eq_abs] using hlog.trans hlogMono
  · rw [typeITwoBlockLeftCoefficient, if_neg hsupport, norm_zero]
    simpa using Real.log_natCast_nonneg (2 * M)
theorem typeITwoBlockLeftCoefficient_mass_le (u v M : Nat) :
    coefficientMass (typeITwoBlockLeftCoefficient u v M) (2 * M) <=
      (2 * M : Nat) * Real.log ((2 * M : Nat) : Real) ^ 2 := by
  unfold coefficientMass
  calc
    ∑ m ∈ Icc 1 (2 * M), ‖typeITwoBlockLeftCoefficient u v M m‖ ^ 2 <=
        ∑ m ∈ Icc 1 (2 * M),
          Real.log ((2 * M : Nat) : Real) ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      nlinarith [norm_nonneg (typeITwoBlockLeftCoefficient u v M m),
        norm_typeITwoBlockLeftCoefficient_le u v M m,
        Real.log_natCast_nonneg (2 * M)]
    _ = (2 * M : Nat) * Real.log ((2 * M : Nat) : Real) ^ 2 := by simp
theorem typeITwoRightCoefficient_mass_le (N : Nat) :
    coefficientMass typeITwoRightCoefficient N <= (N : Real) := by
  unfold coefficientMass typeITwoRightCoefficient
  simp
def typeITwoBlockMean (u v M N X : Nat) (F : Fam) : Real :=
  F.mean (fun q chi =>
      maximalBilinearNorm
        (typeITwoBlockLeftCoefficient u v M) typeITwoRightCoefficient
        (2 * M) N X chi)
theorem typeITwoBlockMean_le (u v M N X : Nat) Q (hQ : 0 <= Q) (F : Fam)
    (hF : F.LS (Q ^ 2)) (hX : 2 <= X) :
    typeITwoBlockMean u v M N X F <= typeIIBlockMajorant M N X Q := by
  have hraw := weightedMaximalBilinear_le_cutoffFactor
    X (2 * M) N F (Q ^ 2) (sq_nonneg Q) hF
      (typeITwoBlockLeftCoefficient u v M) typeITwoRightCoefficient hX
  rw [positiveCoefficientMass_eq_coefficientMass,
    positiveCoefficientMass_eq_coefficientMass] at hraw
  unfold typeITwoBlockMean typeIIBlockMajorant
  apply hraw.trans
  have hleft := typeITwoBlockLeftCoefficient_mass_le u v M
  have hright := typeITwoRightCoefficient_mass_le N
  have hleftFactor : 0 <=
      36 * (((2 * M : Nat) : Real) + Q ^ 2) := by positivity
  have hrightFactor : 0 <= 36 * ((N : Real) + Q ^ 2) := by positivity
  have hcutoff : 0 <= 16 + 4 * Real.log ((X : Real) + 1) := by
    have : 0 <= Real.log ((X : Real) + 1) := by
      apply Real.log_nonneg
      exact_mod_cast (show 1 <= X + 1 by omega)
    positivity
  have hsqrtLeft :
      Real.sqrt (36 * (((2 * M : Nat) : Real) + Q ^ 2) *
          coefficientMass (typeITwoBlockLeftCoefficient u v M) (2 * M)) <=
        Real.sqrt (36 * (((2 * M : Nat) : Real) + Q ^ 2) *
          (((2 * M : Nat) : Real) * Real.log ((2 * M : Nat) : Real) ^ 2)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hleft hleftFactor
  have hsqrtRight :
      Real.sqrt (36 * ((N : Real) + Q ^ 2) *
          coefficientMass typeITwoRightCoefficient N) <=
        Real.sqrt (36 * ((N : Real) + Q ^ 2) * (N : Real)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hright hrightFactor
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hsqrtLeft hsqrtRight (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hcutoff
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def typeITwoLargeCoefficient (u v m : Nat) : Complex :=
  if u < m then (typeITwoKernelCoefficient u v m : Complex) else 0
theorem sum_typeITwoBlockLeftCoefficient_eq (u v X m : Nat)
    (hu : 1 <= u) (hmX : m <= X) :
    ∑ k ∈ dyadicExponentSet X, typeITwoBlockLeftCoefficient u v (2 ^ k) m =
      typeITwoLargeCoefficient u v m := by
  by_cases hmu : m <= u
  · simp [typeITwoBlockLeftCoefficient, typeITwoLargeCoefficient,
      not_lt.mpr hmu]
  · have hm : 2 <= m := by omega
    let k₀ := Nat.log 2 (m - 1)
    have hk₀Data := dyadicExponent_mem_for hm hmX
    change k₀ ∈ dyadicExponentSet X ∧ 2 ^ k₀ < m ∧ m <= 2 * 2 ^ k₀ at hk₀Data
    rw [Finset.sum_eq_single k₀]
    · rw [typeITwoBlockLeftCoefficient,
        if_pos ⟨lt_of_not_ge hmu, hk₀Data.2⟩,
        typeITwoLargeCoefficient, if_pos (lt_of_not_ge hmu)]
    · intro k hk hne
      rw [typeITwoBlockLeftCoefficient, if_neg]
      intro hblock
      apply hne
      exact (dyadicExponent_unique hblock.2).symm
    · intro hknot
      exact (hknot hk₀Data.1).elim
theorem typeITwoLargeCharacterSum_eq_restricted (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    typeITwoLargeCharacterSum u v Y q chi =
      restrictedBilinearCharacterSum
        (typeITwoLargeCoefficient u v) typeITwoRightCoefficient Y Y Y q chi := by
  unfold typeITwoLargeCharacterSum restrictedBilinearCharacterSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Icc_one_div_eq_filter Y m (Finset.mem_Icc.mp hm).1]
  rw [Finset.sum_filter]
  by_cases hmu : u < m
  · simp [hmu, typeITwoLargeCoefficient, typeITwoRightCoefficient]
  · simp [hmu, typeITwoLargeCoefficient]
def typeITwoDyadicGlobalBlockSum (u v Y q k : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  restrictedBilinearCharacterSum
    (typeITwoBlockLeftCoefficient u v (2 ^ k)) typeITwoRightCoefficient
    Y Y Y q chi
theorem typeITwoLargeCharacterSum_eq_sum_globalBlocks
    (u v X Y q : Nat) (chi : DirichletCharacter Complex q)
    (hu : 1 <= u) (hYX : Y <= X) :
    typeITwoLargeCharacterSum u v Y q chi =
      ∑ k ∈ dyadicExponentSet X, typeITwoDyadicGlobalBlockSum u v Y q k chi := by
  rw [typeITwoLargeCharacterSum_eq_restricted]
  unfold typeITwoDyadicGlobalBlockSum restrictedBilinearCharacterSum
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hproduct : m * n <= Y
  · simp only [hproduct, if_true, typeITwoRightCoefficient]
    simp_rw [mul_one]
    rw [← Finset.sum_mul]
    rw [sum_typeITwoBlockLeftCoefficient_eq u v X m hu
      ((Finset.mem_Icc.mp hm).2.trans hYX)]
  · simp [hproduct]
def typeITwoBlockPairSum (u v M A B Y q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ pair ∈ typeIIBlockPairSet M A B Y,
    typeITwoLargeCoefficient u v pair.1 *
      chi ((pair.1 * pair.2 : Nat) : ZMod q)
theorem restricted_typeITwoBlock_eq_pairSum
    (u v M A B Y q : Nat) (chi : DirichletCharacter Complex q) :
    restrictedBilinearCharacterSum
        (typeITwoBlockLeftCoefficient u v M) typeITwoRightCoefficient
        A B Y q chi = typeITwoBlockPairSum u v M A B Y q chi := by
  unfold restrictedBilinearCharacterSum typeITwoBlockPairSum typeIIBlockPairSet
  rw [← Finset.sum_product']
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro pair hpair
  by_cases hblock : M < pair.1 ∧ pair.1 <= 2 * M
  · by_cases hlarge : u < pair.1
    · have hsupport : u < pair.1 ∧ M < pair.1 ∧ pair.1 <= 2 * M :=
        ⟨hlarge, hblock⟩
      by_cases hproduct : pair.1 * pair.2 <= Y
      · simp [hsupport, hproduct, typeITwoBlockLeftCoefficient,
          typeITwoLargeCoefficient, typeITwoRightCoefficient]
      · simp [hsupport, hproduct]
    · have hsupport : ¬(u < pair.1 ∧ M < pair.1 ∧ pair.1 <= 2 * M) := by
        exact fun h => hlarge h.1
      simp [hlarge, typeITwoBlockLeftCoefficient,
        typeITwoLargeCoefficient]
  · have hsupport : ¬(u < pair.1 ∧ M < pair.1 ∧ pair.1 <= 2 * M) := by
      exact fun h => hblock h.2
    rw [typeITwoBlockLeftCoefficient, if_neg hsupport]
    have hall : ¬(M < pair.1 ∧ pair.1 <= 2 * M ∧ pair.1 * pair.2 <= Y) := by
      intro h
      exact hblock ⟨h.1, h.2.1⟩
    simp [hall]
def typeITwoDyadicBlockSum (u v X Y q k : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  restrictedBilinearCharacterSum
    (typeITwoBlockLeftCoefficient u v (2 ^ k)) typeITwoRightCoefficient
    (2 * 2 ^ k) (X / 2 ^ k) Y q chi
theorem typeITwoDyadicGlobalBlockSum_eq_blockSum
    (u v X Y q k : Nat) (chi : DirichletCharacter Complex q)
    (hYX : Y <= X) :
    typeITwoDyadicGlobalBlockSum u v Y q k chi =
      typeITwoDyadicBlockSum u v X Y q k chi := by
  unfold typeITwoDyadicGlobalBlockSum typeITwoDyadicBlockSum
  rw [restricted_typeITwoBlock_eq_pairSum, restricted_typeITwoBlock_eq_pairSum]
  unfold typeITwoBlockPairSum
  have hpowOne : 1 <= 2 ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (by omega))
  rw [typeIIBlockPairSet_global_eq_efficient (2 ^ k) X Y hpowOne hYX]
theorem typeITwoLargeCharacterSum_eq_sum_dyadicBlocks
    (u v X Y q : Nat) (chi : DirichletCharacter Complex q)
    (hu : 1 <= u) (hYX : Y <= X) :
    typeITwoLargeCharacterSum u v Y q chi =
      ∑ k ∈ dyadicExponentSet X, typeITwoDyadicBlockSum u v X Y q k chi := by
  rw [typeITwoLargeCharacterSum_eq_sum_globalBlocks u v X Y q chi hu hYX]
  apply Finset.sum_congr rfl
  intro k hk
  exact typeITwoDyadicGlobalBlockSum_eq_blockSum u v X Y q k chi hYX
def maximalTypeITwoLargeCharacterNorm (u v X q : Nat)
    (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖typeITwoLargeCharacterSum u v Y q chi‖
theorem maximalTypeITwoLargeCharacterNorm_le_sum_blocks
    (u v X q : Nat) (chi : DirichletCharacter Complex q) (hu : 1 <= u) :
    maximalTypeITwoLargeCharacterNorm u v X q chi <=
      ∑ k ∈ dyadicExponentSet X,
        maximalBilinearNorm
          (typeITwoBlockLeftCoefficient u v (2 ^ k)) typeITwoRightCoefficient
          (2 * 2 ^ k) (X / 2 ^ k) X chi := by
  unfold maximalTypeITwoLargeCharacterNorm
  apply Finset.sup'_le
  intro Y hY
  have hYX : Y <= X := by
    have := Finset.mem_range.mp hY
    omega
  rw [typeITwoLargeCharacterSum_eq_sum_dyadicBlocks u v X Y q chi hu hYX]
  calc
    _ <= ∑ k ∈ dyadicExponentSet X,
        ‖typeITwoDyadicBlockSum u v X Y q k chi‖ := norm_sum_le _ _
    _ <= ∑ k ∈ dyadicExponentSet X,
        maximalBilinearNorm
          (typeITwoBlockLeftCoefficient u v (2 ^ k)) typeITwoRightCoefficient
          (2 * 2 ^ k) (X / 2 ^ k) X chi := by
      apply Finset.sum_le_sum
      intro k hk
      unfold typeITwoDyadicBlockSum maximalBilinearNorm
      exact Finset.le_sup'
        (fun Z => ‖restrictedBilinearCharacterSum
          (typeITwoBlockLeftCoefficient u v (2 ^ k)) typeITwoRightCoefficient
          (2 * 2 ^ k) (X / 2 ^ k) Z q chi‖) hY
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def typeITwoLargeMean (u v X : Nat) (F : Fam) : Real :=
  F.mean (fun q chi => maximalTypeITwoLargeCharacterNorm u v X q chi)
theorem typeITwoLargeMean_le_sum_blockMeans
    (u v X : Nat) (F : Fam) (hu : 1 <= u) :
    typeITwoLargeMean u v X F <=
      ∑ k ∈ dyadicExponentSet X,
        typeITwoBlockMean u v (2 ^ k) (X / 2 ^ k) X F := by
  unfold typeITwoLargeMean typeITwoBlockMean
  rw [← Fam.mean_sum_comm F (dyadicExponentSet X)
    (fun q chi k => maximalBilinearNorm
      (typeITwoBlockLeftCoefficient u v (2 ^ k)) typeITwoRightCoefficient
      (2 * 2 ^ k) (X / 2 ^ k) X chi)]
  apply Fam.mean_mono
  intro t ht
  exact maximalTypeITwoLargeCharacterNorm_le_sum_blocks u v X _ _ hu
theorem typeITwoKernelCoefficient_eq_zero_of_mul_lt
    {u v m : Nat} (huv : u * v < m) :
    typeITwoKernelCoefficient u v m = 0 := by
  unfold typeITwoKernelCoefficient
  apply Finset.sum_eq_zero
  intro factors hfactors
  have hproduct := (Nat.mem_divisorsAntidiagonal.mp hfactors).1
  by_cases hleft : factors.1 <= u
  · by_cases hright : factors.2 <= v
    · have : m <= u * v := by
        rw [← hproduct]
        exact Nat.mul_le_mul hleft hright
      omega
    · simp [hright]
  · simp [hleft]
theorem typeITwoBlockMean_eq_zero_of_upper
    {u v M N X : Nat} {F : Fam} (huvM : u * v <= M) :
    typeITwoBlockMean u v M N X F = 0 := by
  have hcoeff : ∀ m, typeITwoBlockLeftCoefficient u v M m = 0 := by
    intro m
    unfold typeITwoBlockLeftCoefficient
    by_cases hs : u < m ∧ M < m ∧ m <= 2 * M
    · rw [if_pos hs, typeITwoKernelCoefficient_eq_zero_of_mul_lt (lt_of_le_of_lt huvM hs.2.1)]
      simp
    · simp [hs]
  unfold typeITwoBlockMean
  apply Fam.mean_eq_zero
  intro q chi
  unfold maximalBilinearNorm restrictedBilinearCharacterSum
  simp_rw [hcoeff]
  simp
def activeTypeITwoExponentSet (u v X : Nat) : Finset Nat :=
  (dyadicExponentSet X).filter fun k => u < 2 * 2 ^ k ∧ 2 ^ k < u * v
theorem typeITwoLargeMean_le_sum_activeMajorants
    (u v X : Nat) Q (hQ : 0 <= Q) (F : Fam) (hF : F.LS (Q ^ 2))
    (hu : 1 <= u) (hX : 2 <= X) :
    typeITwoLargeMean u v X F <=
      ∑ k ∈ activeTypeITwoExponentSet u v X,
        typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := by
  calc
    typeITwoLargeMean u v X F <=
        ∑ k ∈ dyadicExponentSet X,
          typeITwoBlockMean u v (2 ^ k) (X / 2 ^ k) X F :=
      typeITwoLargeMean_le_sum_blockMeans u v X F hu
    _ = ∑ k ∈ activeTypeITwoExponentSet u v X,
        typeITwoBlockMean u v (2 ^ k) (X / 2 ^ k) X F := by
      symm
      unfold activeTypeITwoExponentSet
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hactive : u < 2 * 2 ^ k ∧ 2 ^ k < u * v
      · simp [hactive]
      · have hinactive : 2 * 2 ^ k <= u ∨ u * v <= 2 ^ k := by omega
        rcases hinactive with hlow | hupp
        · have hzero : typeITwoBlockLeftCoefficient u v (2 ^ k) = 0 := by
            funext m
            unfold typeITwoBlockLeftCoefficient
            rw [if_neg (by
              intro hs
              omega)]
            rfl
          have : typeITwoBlockMean u v (2 ^ k) (X / 2 ^ k) X F = 0 := by
            unfold typeITwoBlockMean
            apply Fam.mean_eq_zero
            intro q chi
            unfold maximalBilinearNorm restrictedBilinearCharacterSum
            simp_rw [hzero]
            simp
          rw [this]
          simp [hactive]
        · rw [typeITwoBlockMean_eq_zero_of_upper hupp]
          simp [hactive]
    _ <= ∑ k ∈ activeTypeITwoExponentSet u v X,
        typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := by
      apply Finset.sum_le_sum
      intro k hk
      exact typeITwoBlockMean_le u v (2 ^ k) (X / 2 ^ k) X Q hQ F hF hX
def typeITwoSourceCore (X u : Nat) (Q : Real) : Real :=
  2 * (X : Real) + 2 * ((X : Real) * Q / Real.sqrt (u : Real)) +
    2 * ((u : Real) * Real.sqrt (X : Real) * Q) +
      2 * (Real.sqrt (X : Real) * Q ^ 2)
theorem typeITwo_sqrt_core_bound
    {x u m n q : Real}
    (hx : 0 <= x) (hu : 0 < u) (hm : 0 <= m) (hn : 0 <= n) (hq : 0 <= q)
    (hmn : m * n <= x) (hum : u <= 2 * m) (hmu : m <= u ^ 2) :
    Real.sqrt ((2 * m + q ^ 2) * (2 * m) * (n + q ^ 2) * n) <=
      2 * x + 2 * (x * q / Real.sqrt u) +
        2 * (u * Real.sqrt x * q) + 2 * (Real.sqrt x * q ^ 2) := by
  let A : Real := u * Real.sqrt x * q
  let B : Real := x * q / Real.sqrt u
  let C : Real := Real.sqrt x * q ^ 2
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hA : 0 <= A := by dsimp [A]; positivity
  have hB : 0 <= B := by dsimp [B]; positivity
  have hC : 0 <= C := by dsimp [C]; positivity
  have hA2 : A ^ 2 = u ^ 2 * x * q ^ 2 := by
    dsimp [A]
    rw [mul_pow, mul_pow, Real.sq_sqrt hx]
  have hBmul : B ^ 2 * u = x ^ 2 * q ^ 2 := by
    dsimp [B]
    rw [div_pow, Real.sq_sqrt hu.le]
    field_simp [hu.ne']
  have hC2 : C ^ 2 = x * q ^ 4 := by
    dsimp [C]
    rw [mul_pow, Real.sq_sqrt hx]
    ring
  have hmnNonneg : 0 <= m * n := mul_nonneg hm hn
  have htermOne : 4 * (m * n) ^ 2 <= 4 * x ^ 2 := by nlinarith
  have hmProduct : m * (m * n) <= u ^ 2 * x :=
    mul_le_mul hmu hmn hmnNonneg (sq_nonneg u)
  have hmProductQ := mul_le_mul_of_nonneg_right hmProduct (sq_nonneg q)
  have htermTwo : 4 * m ^ 2 * n * q ^ 2 <= 4 * A ^ 2 := by
    nlinarith [hA2, hmProductQ]
  have huProduct : u * (m * n ^ 2) <= 2 * (m * n) ^ 2 := by
    have hscaled := mul_le_mul_of_nonneg_right hum (mul_nonneg hm (sq_nonneg n))
    nlinarith
  have huProductX : u * (m * n ^ 2) <= 2 * x ^ 2 := by
    have hsquare : (m * n) ^ 2 <= x ^ 2 :=
      (sq_le_sq₀ hmnNonneg hx).2 hmn
    nlinarith [huProduct, hsquare]
  have huProductQ := mul_le_mul_of_nonneg_right huProductX (sq_nonneg q)
  have htermThree : 2 * m * n ^ 2 * q ^ 2 <= 4 * B ^ 2 := by
    have hscaled : (2 * m * n ^ 2 * q ^ 2) * u <= (4 * B ^ 2) * u := by
      nlinarith [huProductQ, hBmul]
    exact (mul_le_mul_iff_of_pos_right hu).mp (by simpa [mul_assoc] using hscaled)
  have htermFour : 2 * m * n * q ^ 4 <= 2 * C ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hmn (by positivity : 0 <= q ^ 4), hC2]
  have hradicand :
      (2 * m + q ^ 2) * (2 * m) * (n + q ^ 2) * n <=
        (2 * x + 2 * B + 2 * A + 2 * C) ^ 2 := by
    nlinarith [htermOne, htermTwo, htermThree, htermFour,
      sq_nonneg (2 * x + 2 * B + 2 * A + 2 * C)]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simpa [A, B, C] using hradicand
theorem active_typeITwoBlockMajorant_le
    (M X u : Nat) (Q : Real) (hQ : 0 <= Q) (hX : 2 <= X) (hu : 1 <= u)
    (hMX : M <= X) (hactive : u < 2 * M ∧ M < u * u) :
    typeIIBlockMajorant M (X / M) X Q <=
      2880 * Real.log (X : Real) ^ 2 * typeITwoSourceCore X u Q := by
  have hMNnat : M * (X / M) <= X := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self X M
  have hMN : (M : Real) * ((X / M : Nat) : Real) <= (X : Real) := by
    exact_mod_cast hMNnat
  have hcore := typeITwo_sqrt_core_bound
    (show 0 <= (X : Real) by positivity)
    (show 0 < (u : Real) by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hu))
    (show 0 <= (M : Real) by positivity)
    (show 0 <= ((X / M : Nat) : Real) by positivity)
    hQ hMN
    (by exact_mod_cast hactive.1.le)
    (by
      have hNat : M <= u ^ 2 := by simpa [pow_two] using hactive.2.le
      exact_mod_cast hNat)
  have hcore' :
      Real.sqrt (((((2 * M : Nat) : Real) + Q ^ 2) *
        ((2 * M : Nat) : Real)) *
          ((((X / M : Nat) : Real) + Q ^ 2) * ((X / M : Nat) : Real))) <=
        typeITwoSourceCore X u Q := by
    simpa [typeITwoSourceCore, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hcore
  have hcutoff : 16 + 4 * Real.log ((X : Real) + 1) <=
      40 * Real.log (X : Real) := by
    simpa using cutoffFactor_le_log_product X 1 1 hX (by norm_num) (by norm_num)
  have hMpos : 0 < M := by omega
  have hlogMX : Real.log (M : Real) <= Real.log (X : Real) := by
    apply Real.log_le_log
    · exact_mod_cast hMpos
    · exact_mod_cast hMX
  have hlogTwoX : Real.log 2 <= Real.log (X : Real) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast hX
  have hlogDouble : Real.log ((2 * M : Nat) : Real) <=
      2 * Real.log (X : Real) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num : Ne (2 : Real) 0)
      (by exact_mod_cast hMpos.ne' : Ne (M : Real) 0)]
    linarith
  have hsource : 0 <= typeITwoSourceCore X u Q := by
    unfold typeITwoSourceCore
    positivity
  rw [typeIIBlockMajorant_eq_core]
  calc
    _ <= 36 * (40 * Real.log (X : Real)) *
        (2 * Real.log (X : Real)) * typeITwoSourceCore X u Q := by
      gcongr
    _ = 2880 * Real.log (X : Real) ^ 2 * typeITwoSourceCore X u Q := by ring
theorem typeITwoLargeMean_le_sourceScale
    (u X : Nat) Q (hQ : 0 <= Q) (F : Fam) (hF : F.LS (Q ^ 2))
    (hu : 1 <= u) (hX : 2 <= X) :
    typeITwoLargeMean u u X F <=
      11520 * Real.log (X : Real) ^ 3 * typeITwoSourceCore X u Q := by
  have hbase := typeITwoLargeMean_le_sum_activeMajorants u u X Q hQ F hF hu hX
  let C : Real := 2880 * Real.log (X : Real) ^ 2 * typeITwoSourceCore X u Q
  have hC : 0 <= C := by
    dsimp [C]
    unfold typeITwoSourceCore
    positivity
  calc
    typeITwoLargeMean u u X F <=
        ∑ k ∈ activeTypeITwoExponentSet u u X,
          typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := hbase
    _ <= ∑ k ∈ activeTypeITwoExponentSet u u X, C := by
      apply Finset.sum_le_sum
      intro k hk
      have hkData := Finset.mem_filter.mp hk
      have hkLog : k <= Nat.log 2 X := by
        have hkRange := Finset.mem_range.mp hkData.1
        simp only [dyadicExponentSet] at hkData
        omega
      have hpowX : 2 ^ k <= X := by
        calc
          2 ^ k <= 2 ^ Nat.log 2 X := Nat.pow_le_pow_right (by omega) hkLog
          _ <= X := Nat.pow_log_le_self 2 (by omega)
      have hQn : 0 <= Q := hQ
      exact active_typeITwoBlockMajorant_le (2 ^ k) X u Q hQ hX hu hpowX hkData.2
    _ = ((activeTypeITwoExponentSet u u X).card : Real) * C := by simp
    _ <= ((dyadicExponentSet X).card : Real) * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ <= (4 * Real.log (X : Real)) * C := by
      exact mul_le_mul_of_nonneg_right (dyadicExponentSet_card_le_log X hX) hC
    _ = 11520 * Real.log (X : Real) ^ 3 * typeITwoSourceCore X u Q := by
      dsimp [C]
      ring
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
def maximalTypeITwoSmallCharacterNorm (u v X q : Nat)
    (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖typeITwoSmallCharacterSum u v Y q chi‖
def maximalTypeITwoCharacterNorm (u v X q : Nat)
    (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖vaughanS2 u v Y (fun n => chi (n : ZMod q))‖
theorem maximalTypeITwoCharacterNorm_le (u v X q : Nat)
    (chi : DirichletCharacter Complex q) :
    maximalTypeITwoCharacterNorm u v X q chi <=
      maximalTypeITwoSmallCharacterNorm u v X q chi +
        maximalTypeITwoLargeCharacterNorm u v X q chi := by
  unfold maximalTypeITwoCharacterNorm
  apply Finset.sup'_le
  intro Y hY
  rw [vaughanS2_eq_typeITwoCharacterSum,
    typeITwoCharacterSum_eq_small_add_large]
  calc
    _ <= ‖typeITwoSmallCharacterSum u v Y q chi‖ +
        ‖typeITwoLargeCharacterSum u v Y q chi‖ := norm_add_le _ _
    _ <= maximalTypeITwoSmallCharacterNorm u v X q chi +
        maximalTypeITwoLargeCharacterNorm u v X q chi := by
      apply add_le_add
      · unfold maximalTypeITwoSmallCharacterNorm
        exact Finset.le_sup'
          (fun Z => ‖typeITwoSmallCharacterSum u v Z q chi‖) hY
      · unfold maximalTypeITwoLargeCharacterNorm
        exact Finset.le_sup'
          (fun Z => ‖typeITwoLargeCharacterSum u v Z q chi‖) hY
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
theorem norm_vaughanS4_le (u Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ <=
      (u : Real) * Real.log ((u + 1 : Nat) : Real) := by
  let active : Finset Nat := (Icc 1 Y).filter fun n => n <= u
  have hterm : ∀ n ∈ active,
      ‖(ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)‖ <=
        Real.log ((u + 1 : Nat) : Real) := by
    intro n hn
    have hnData := Finset.mem_filter.mp hn
    have hnpos : 0 < n := (Finset.mem_Icc.mp hnData.1).1
    calc
      _ = ArithmeticFunction.vonMangoldt n * ‖chi (n : ZMod q)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ <= Real.log (n : Real) * 1 := by
        exact mul_le_mul ArithmeticFunction.vonMangoldt_le_log
          (DirichletCharacter.norm_le_one chi (n : ZMod q))
          (norm_nonneg _) (Real.log_natCast_nonneg n)
      _ <= Real.log ((u + 1 : Nat) : Real) := by
        rw [mul_one]
        apply Real.log_le_log
        · exact_mod_cast hnpos
        · exact_mod_cast Nat.le_succ_of_le hnData.2
  have hactive : active ⊆ Icc 1 u := by
    intro n hn
    have hnData := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnData.1).1, hnData.2⟩
  unfold vaughanS4 weightedKernelSum lambdaHead truncateLE
  change ‖∑ n ∈ Icc 1 Y,
      ((if n <= u then ArithmeticFunction.vonMangoldt n else 0 : Real) : Complex) *
        chi (n : ZMod q)‖ <= _
  have hrewrite :
      (∑ n ∈ Icc 1 Y,
        ((if n <= u then ArithmeticFunction.vonMangoldt n else 0 : Real) : Complex) *
          chi (n : ZMod q)) =
        ∑ n ∈ active,
          (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q) := by
    unfold active
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnu : n <= u <;> simp [hnu]
  rw [hrewrite]
  change ‖∑ n ∈ active,
      (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)‖ <= _
  calc
    _ <= ∑ n ∈ active,
        ‖(ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)‖ :=
      norm_sum_le _ _
    _ <= ∑ n ∈ active, Real.log ((u + 1 : Nat) : Real) :=
      Finset.sum_le_sum hterm
    _ = (active.card : Real) * Real.log ((u + 1 : Nat) : Real) := by simp
    _ <= (u : Real) * Real.log ((u + 1 : Nat) : Real) := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg (u + 1))
      have hcard : active.card <= u := by
        calc
          active.card <= (Icc 1 u).card := Finset.card_le_card hactive
          _ = u := by simp
      exact_mod_cast hcard
def maximalVaughanS4Norm (u X q : Nat)
    (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖
theorem maximalVaughanS4Norm_le (u X q : Nat)
    (chi : DirichletCharacter Complex q) :
    maximalVaughanS4Norm u X q chi <=
      (u : Real) * Real.log ((u + 1 : Nat) : Real) := by
  unfold maximalVaughanS4Norm
  apply Finset.sup'_le
  intro Y hY
  exact norm_vaughanS4_le u Y q chi
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
theorem vaughanIdentity_allEndpoints (u v Y : Nat) (f : Nat -> Complex) :
    mangoldtSum Y f =
      vaughanS1 v Y f - vaughanS2 u v Y f +
        vaughanS3 u v Y f + vaughanS4 u Y f := by
  unfold mangoldtSum vaughanS1 vaughanS2 vaughanS3 vaughanS4 weightedKernelSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hcoeff := congrArg (fun kernel : ArithmeticFunction Real => kernel n)
    (vaughanKernelIdentity u v)
  change ((ArithmeticFunction.vonMangoldt n : Real) : Complex) * f n = _
  rw [hcoeff]
  change (((typeI1Kernel v n - typeI2Kernel u v n + typeIIKernel u v n +
    lambdaHead u n : Real) : Complex) * f n) = _
  push_cast
  ring
def maximalMangoldtCharacterNorm (X q : Nat)
    (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖mangoldtSum Y (fun n => chi (n : ZMod q))‖
def maximalVaughanS1Norm (v X q : Nat)
    (chi : DirichletCharacter Complex q) : Real :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖vaughanS1 v Y (fun n => chi (n : ZMod q))‖
theorem maximalMangoldtCharacterNorm_le_parts
    (u v X q : Nat) (chi : DirichletCharacter Complex q) :
    maximalMangoldtCharacterNorm X q chi <=
      maximalVaughanS1Norm v X q chi +
        maximalTypeITwoCharacterNorm u v X q chi +
          maximalTypeIICharacterNorm u v X q chi + maximalVaughanS4Norm u X q chi := by
  unfold maximalMangoldtCharacterNorm
  apply Finset.sup'_le
  intro Y hY
  rw [vaughanIdentity_allEndpoints]
  calc
    _ <= ‖vaughanS1 v Y (fun n => chi (n : ZMod q))‖ +
          ‖vaughanS2 u v Y (fun n => chi (n : ZMod q))‖ +
        ‖vaughanS3 u v Y (fun n => chi (n : ZMod q))‖ +
          ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ := by
      calc
        _ <= ‖vaughanS1 v Y (fun n => chi (n : ZMod q)) -
            vaughanS2 u v Y (fun n => chi (n : ZMod q)) +
              vaughanS3 u v Y (fun n => chi (n : ZMod q))‖ +
            ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ := norm_add_le _ _
        _ <= (‖vaughanS1 v Y (fun n => chi (n : ZMod q)) -
              vaughanS2 u v Y (fun n => chi (n : ZMod q))‖ +
            ‖vaughanS3 u v Y (fun n => chi (n : ZMod q))‖) +
            ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ := by gcongr; exact norm_add_le _ _
        _ <= ((‖vaughanS1 v Y (fun n => chi (n : ZMod q))‖ +
              ‖vaughanS2 u v Y (fun n => chi (n : ZMod q))‖) +
            ‖vaughanS3 u v Y (fun n => chi (n : ZMod q))‖) +
            ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ := by
          gcongr
          exact norm_sub_le _ _
        _ = _ := by ring
    _ <= _ := by
      gcongr
      · unfold maximalVaughanS1Norm
        exact Finset.le_sup' (fun Z => ‖vaughanS1 v Z (fun n => chi (n : ZMod q))‖) hY
      · unfold maximalTypeITwoCharacterNorm
        exact Finset.le_sup' (fun Z => ‖vaughanS2 u v Z (fun n => chi (n : ZMod q))‖) hY
      · unfold maximalTypeIICharacterNorm
        exact Finset.le_sup' (fun Z => ‖vaughanS3 u v Z (fun n => chi (n : ZMod q))‖) hY
      · unfold maximalVaughanS4Norm
        exact Finset.le_sup' (fun Z => ‖vaughanS4 u Z (fun n => chi (n : ZMod q))‖) hY
end BombieriVinogradov.VaughanMeanValue
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
theorem norm_typeIOneCharacterSum_le_P {q : Nat}
    (chi : DirichletCharacter Complex q) (P : Real) (hP : 0 <= P)
    (hpref : ∀ k, ‖intervalCharacterSum oneIntegerCoefficient 0 k q chi‖ <= P)
    (v y : Nat) :
    ‖typeIOneCharacterSum v y q chi‖ <=
      (v : Real) * (2 * P * Real.log ((y + 1 : Nat) : Real)) := by
  let C : Real := 2 * P * Real.log ((y + 1 : Nat) : Real)
  have hlogy : 0 <= Real.log ((y + 1 : Nat) : Real) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 <= y + 1 by omega)
  have hfront : 0 <= 2 * P := by positivity
  have hC : 0 <= C := by
    dsimp [C]
    exact mul_nonneg hfront hlogy
  let active : Finset Nat := (Icc 1 y).filter fun m => m <= v
  have hrewrite : typeIOneCharacterSum v y q chi =
      ∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi := by
    unfold typeIOneCharacterSum active
    rw [Finset.sum_filter]
  have hterm : ∀ m ∈ active,
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <= C := by
    intro m hm
    have hprefix : ‖logWeightedCharacterPrefix (y / m) q chi‖ <= C := by
      calc
        ‖logWeightedCharacterPrefix (y / m) q chi‖ <=
            2 * P * Real.log (((y / m) + 1 : Nat) : Real) :=
          norm_logWeightedCharacterPrefix_le_of_prefix_bound (y / m) q chi P hP
            (fun k _ => hpref k)
        _ <= C := by
          dsimp [C]
          have hnat : y / m + 1 <= y + 1 :=
            Nat.add_le_add_right (Nat.div_le_self y m) 1
          have hlog : Real.log (((y / m) + 1 : Nat) : Real) <=
              Real.log ((y + 1 : Nat) : Real) := by
            apply Real.log_le_log
            · positivity
            · exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_left hlog hfront
    calc
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ =
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex)‖ *
            ‖chi (m : ZMod q)‖ *
              ‖logWeightedCharacterPrefix (y / m) q chi‖ := by
        rw [norm_mul, norm_mul]
      _ <= 1 * 1 * C := by
        gcongr
        · exact norm_realMoebius_le_one m
        · exact DirichletCharacter.norm_le_one chi (m : ZMod q)
      _ = C := by ring
  have hactive : active ⊆ Icc 1 v := by
    intro m hm
    simp only [active, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1.1, hm.2⟩
  have hcardNat : active.card <= v := by
    have := Finset.card_le_card hactive
    simpa using this
  have hcard : (active.card : Real) <= (v : Real) := by exact_mod_cast hcardNat
  rw [hrewrite]
  calc
    ‖∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <=
        ∑ m ∈ active,
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
            chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ :=
      norm_sum_le _ _
    _ <= ∑ m ∈ active, C := by
      exact Finset.sum_le_sum hterm
    _ = (active.card : Real) * C := by simp
    _ <= (v : Real) * C := mul_le_mul_of_nonneg_right hcard hC
    _ = (v : Real) * (2 * P * Real.log ((y + 1 : Nat) : Real)) := by rfl
theorem norm_typeITwoSmallCharacterSum_le_P {q : Nat}
    (chi : DirichletCharacter Complex q) (P : Real) (hP : 0 <= P)
    (hpref : ∀ k, ‖intervalCharacterSum oneIntegerCoefficient 0 k q chi‖ <= P)
    (u v Y : Nat) :
    ‖typeITwoSmallCharacterSum u v Y q chi‖ <=
      (u : Real) * (Real.log (u : Real) * P) := by
  let active : Finset Nat := (Icc 1 Y).filter fun m => m <= u
  let C : Real := Real.log (u : Real) * P
  have hterm : ∀ m ∈ active,
      ‖∑ n ∈ Icc 1 (Y / m),
        (typeITwoKernelCoefficient u v m : Complex) *
          chi ((m * n : Nat) : ZMod q)‖ <= C := by
    intro m hm
    have hmData := Finset.mem_filter.mp hm
    have hmpos : 0 < m := (Finset.mem_Icc.mp hmData.1).1
    have hupos : 0 < u := lt_of_lt_of_le hmpos hmData.2
    have hlogu : 0 <= Real.log (u : Real) :=
      Real.log_nonneg (by exact_mod_cast hupos)
    have hcoeff : ‖(typeITwoKernelCoefficient u v m : Complex)‖ <=
        Real.log (u : Real) := by
      calc
        ‖(typeITwoKernelCoefficient u v m : Complex)‖ =
            |typeITwoKernelCoefficient u v m| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        _ <= Real.log (m : Real) := typeITwoKernelCoefficient_abs_le_log u v m
        _ <= Real.log (u : Real) := by
          apply Real.log_le_log
          · exact_mod_cast hmpos
          · exact_mod_cast hmData.2
    rw [typeITwoInnerSum_eq_prefix]
    calc
      ‖(typeITwoKernelCoefficient u v m : Complex) * chi (m : ZMod q) *
          intervalCharacterSum oneIntegerCoefficient 0 (Y / m) q chi‖ =
          ‖(typeITwoKernelCoefficient u v m : Complex)‖ *
            ‖chi (m : ZMod q)‖ *
              ‖intervalCharacterSum oneIntegerCoefficient 0 (Y / m) q chi‖ := by
        rw [norm_mul, norm_mul]
      _ <= Real.log (u : Real) * 1 * P := by
        gcongr
        · exact DirichletCharacter.norm_le_one chi (m : ZMod q)
        · exact hpref (Y / m)
      _ = C := by
        dsimp [C]
        ring
  have hactive : active ⊆ Icc 1 u := by
    intro m hm
    have hmData := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmData.1).1, hmData.2⟩
  have hcard : ((active.card : Nat) : Real) <= (u : Real) := by
    have hcardNat : active.card <= u := by
      calc
        active.card <= (Icc 1 u).card := Finset.card_le_card hactive
        _ = u := by simp
    exact_mod_cast hcardNat
  have hC : 0 <= C := by
    by_cases hu : u = 0
    · simp [C, hu]
    · dsimp [C]
      have hlogu : 0 <= Real.log (u : Real) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu)
      positivity
  unfold typeITwoSmallCharacterSum
  change ‖∑ m ∈ active, ∑ n ∈ Icc 1 (Y / m),
      (typeITwoKernelCoefficient u v m : Complex) *
        chi ((m * n : Nat) : ZMod q)‖ <= _
  calc
    _ <= ∑ m ∈ active, ‖∑ n ∈ Icc 1 (Y / m),
        (typeITwoKernelCoefficient u v m : Complex) *
          chi ((m * n : Nat) : ZMod q)‖ := norm_sum_le _ _
    _ <= ∑ m ∈ active, C := Finset.sum_le_sum hterm
    _ = (active.card : Real) * C := by simp
    _ <= (u : Real) * C := mul_le_mul_of_nonneg_right hcard hC
    _ = (u : Real) * (Real.log (u : Real) * P) := by
      dsimp [C]
theorem maximalVaughanS1Norm_le_P {q : Nat}
    (chi : DirichletCharacter Complex q) (P : Real) (hP : 0 <= P)
    (hpref : ∀ k, ‖intervalCharacterSum oneIntegerCoefficient 0 k q chi‖ <= P)
    (v X : Nat) :
    maximalVaughanS1Norm v X q chi <=
      (v : Real) * (2 * P * Real.log ((X + 1 : Nat) : Real)) := by
  unfold maximalVaughanS1Norm
  apply Finset.sup'_le
  intro Y hY
  have hYX : Y <= X := by
    have := Finset.mem_range.mp hY
    omega
  rw [vaughanS1_eq_typeIOneCharacterSum]
  apply (norm_typeIOneCharacterSum_le_P chi P hP hpref v Y).trans
  have hlog : Real.log ((Y + 1 : Nat) : Real) <=
      Real.log ((X + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast Nat.add_le_add_right hYX 1
  gcongr
theorem maximalTypeITwoSmallCharacterNorm_le_P {q : Nat}
    (chi : DirichletCharacter Complex q) (P : Real) (hP : 0 <= P)
    (hpref : ∀ k, ‖intervalCharacterSum oneIntegerCoefficient 0 k q chi‖ <= P)
    (u v X : Nat) :
    maximalTypeITwoSmallCharacterNorm u v X q chi <=
      (u : Real) * (Real.log (u : Real) * P) := by
  unfold maximalTypeITwoSmallCharacterNorm
  apply Finset.sup'_le
  intro Y hY
  exact norm_typeITwoSmallCharacterSum_le_P chi P hP hpref u v Y
end BombieriVinogradov.VaughanMeanValue
end
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_phaseSum_frac_le (N : Nat) {m a : Nat} (hm : 1 < m) (ha1 : 1 ≤ a) (ha2 : a < m) :
    ‖phaseSum N ((a : Real) / (m : Real))‖ <= phaseReciprocalWeight m a := by
  have hqpos : 0 < (m : Real) := by exact_mod_cast (lt_trans Nat.zero_lt_one hm)
  have hapos : 0 < (a : Real) := by exact_mod_cast ha1
  have haleNat : a <= m := ha2.le
  have hbposNat : 0 < m - a := Nat.sub_pos_of_lt ha2
  have hbpos : 0 < ((m - a : Nat) : Real) := by exact_mod_cast hbposNat
  have hfracPos : 0 < (a : Real) / (m : Real) := by positivity
  have hfracLt : (a : Real) / (m : Real) < 1 := by
    rw [div_lt_one hqpos]
    exact_mod_cast ha2
  have hbase := norm_phaseSum_le_phaseDistance (N := N)
    hfracPos.ne' (by rw [abs_of_pos hfracPos]; exact hfracLt)
  apply hbase.trans
  rw [phaseDistance, abs_of_pos hfracPos]
  unfold phaseReciprocalWeight
  by_cases hside : (a : Real) / (m : Real) <= 1 - (a : Real) / (m : Real)
  · rw [min_eq_left hside]
    have hidentity : 1 / (2 * ((a : Real) / (m : Real))) =
        ((m : Real) / 2) * (a : Real)⁻¹ := by
      field_simp [hqpos.ne', hapos.ne']
    rw [hidentity]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (inv_nonneg.mpr hbpos.le)) (by positivity)
  · rw [min_eq_right (le_of_not_ge hside)]
    have hcomplement : 1 - (a : Real) / (m : Real) =
        ((m - a : Nat) : Real) / (m : Real) := by
      rw [Nat.cast_sub haleNat]
      field_simp [hqpos.ne']
    rw [hcomplement]
    have hidentity : 1 / (2 * (((m - a : Nat) : Real) / (m : Real))) =
        ((m : Real) / 2) * ((m - a : Nat) : Real)⁻¹ := by
      field_simp [hqpos.ne', hbpos.ne']
    rw [hidentity]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (inv_nonneg.mpr hapos.le)) (by positivity)

theorem phaseSum_mod (N : Nat) (x : Real) (z : Nat) :
    phaseSum N (x + (z : Real)) = phaseSum N x := by
  unfold phaseSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_add, additivePhase_add]
  have : additivePhase ((j : Real) * (z : Real)) = 1 := by
    have := additivePhase_nat (j * z)
    simpa using this
  rw [this, mul_one]

theorem stdAddChar_int_mul {q : Nat} [NeZero q] (n : Int) (x : ZMod q) :
    ZMod.stdAddChar ((n : ZMod q) * x) =
      additivePhase ((n : Real) * ((x.val : Real) / (q : Real))) := by
  rw [show (n : ZMod q) * x = ((n * (x.val : Int) : Int) : ZMod q) by simp]
  rw [ZMod.stdAddChar_coe]
  rw [additivePhase, circleMap_zero]
  push_cast
  field_simp [NeZero.ne q]

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.VaughanMeanValue

noncomputable local instance h2UnitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _

def pairIdx (V c : Nat) (t : ZMod V) (u : (ZMod c)ˣ) : Nat :=
  (t.val * c + u.val.val * V) % (V * c)

theorem residue_norm_eq (V c : Nat) [NeZero V] [NeZero c] (t : ZMod V) (u : (ZMod c)ˣ)
    (k : Nat) :
    ‖intervalAdditiveResidueSum (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex))
        0 k c u‖ =
      ‖phaseSum k ((pairIdx V c t u : Real) / ((V * c : Nat) : Real))‖ := by
  have hV : (V : Real) ≠ 0 := by exact_mod_cast NeZero.ne V
  have hc : (c : Real) ≠ 0 := by exact_mod_cast NeZero.ne c
  set θ : Real := (t.val : Real) / (V : Real) + (u.val.val : Real) / (c : Real) with hθ
  have hterm : ∀ n : Int,
      (ZMod.stdAddChar ((n : ZMod V) * t) : Complex) *
        ZMod.stdAddChar ((n : ZMod c) * (u : ZMod c)) = additivePhase ((n : Real) * θ) := by
    intro n
    rw [stdAddChar_int_mul n t, ← additivePhase_int_unitFraction n u, ← additivePhase_add]
    congr 1
    rw [hθ, mul_add]
    unfold unitFraction
    push_cast
    rfl
  have hsum : intervalAdditiveResidueSum
      (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex)) 0 k c u =
      additivePhase θ * phaseSum k θ := by
    unfold intervalAdditiveResidueSum
    simp only [hterm]
    have hr := sum_int_Ioc_eq_sum_range (fun n : Int => additivePhase ((n : Real) * θ)) 0 k
    simp only [zero_add] at hr ⊢
    rw [hr]
    unfold phaseSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← additivePhase_add]
    congr 1
    push_cast
    ring
  rw [hsum, norm_mul, norm_additivePhase, one_mul]
  have hm : ((V * c : Nat) : Real) ≠ 0 := by
    push_cast; exact mul_ne_zero hV hc
  have hdecomp : θ = (pairIdx V c t u : Real) / ((V * c : Nat) : Real) +
      (((t.val * c + u.val.val * V) / (V * c) : Nat) : Real) := by
    have h1 := Nat.mod_add_div (t.val * c + u.val.val * V) (V * c)
    have h2 : ((t.val * c + u.val.val * V : Nat) : Real) =
        (pairIdx V c t u : Real) + ((V * c : Nat) : Real) *
          (((t.val * c + u.val.val * V) / (V * c) : Nat) : Real) := by
      unfold pairIdx
      exact_mod_cast h1.symm
    have h3 : θ = ((t.val * c + u.val.val * V : Nat) : Real) / ((V * c : Nat) : Real) := by
      rw [hθ]; push_cast; field_simp
    rw [h3, h2]
    field_simp
  rw [hdecomp, phaseSum_mod]

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.VaughanMeanValue

noncomputable local instance h3UnitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _

theorem pairIdx_mem (V c : Nat) [NeZero V] [NeZero c] (hVc : Nat.Coprime V c) (hc : 1 < c)
    (t : ZMod V) (u : (ZMod c)ˣ) : pairIdx V c t u ∈ Finset.Ico 1 (V * c) := by
  have hm : 0 < V * c := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne V))
    (Nat.pos_of_ne_zero (NeZero.ne c))
  refine Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ hm⟩
  by_contra hcon
  have h0 : pairIdx V c t u = 0 := by omega
  unfold pairIdx at h0
  have hdvd : V * c ∣ t.val * c + u.val.val * V := Nat.dvd_of_mod_eq_zero h0
  have hc1 : c ∣ t.val * c + u.val.val * V := (Dvd.intro_left V rfl).trans hdvd
  have hc2 : c ∣ u.val.val * V := by
    have : c ∣ t.val * c := Dvd.intro_left _ rfl
    exact (Nat.dvd_add_right this).mp hc1
  have hcop : Nat.Coprime c (u.val.val * V) := by
    apply Nat.Coprime.symm
    exact Nat.Coprime.mul_left (unitFraction_coprime u) hVc
  have := hcop.eq_one_of_dvd hc2
  omega

theorem pairIdx_injective (V c : Nat) [NeZero V] [NeZero c] (hVc : Nat.Coprime V c) :
    Function.Injective (fun p : ZMod V × (ZMod c)ˣ => pairIdx V c p.1 p.2) := by
  rintro ⟨t, u⟩ ⟨t', u'⟩ h
  simp only at h
  unfold pairIdx at h
  have hmod : (t.val * c + u.val.val * V) ≡ (t'.val * c + u'.val.val * V) [MOD V * c] := h
  have h1 : (t.val * c + u.val.val * V) ≡ (t'.val * c + u'.val.val * V) [MOD V] :=
    Nat.ModEq.of_mul_right c hmod
  have h2 : (t.val * c + u.val.val * V) ≡ (t'.val * c + u'.val.val * V) [MOD c] :=
    Nat.ModEq.of_mul_left V hmod
  have h1' : t.val * c ≡ t'.val * c [MOD V] := by
    unfold Nat.ModEq at h1 ⊢
    simpa [Nat.add_mul_mod_self_right] using h1
  have h2' : u.val.val * V ≡ u'.val.val * V [MOD c] := by
    unfold Nat.ModEq at h2 ⊢
    simpa [Nat.add_mul_mod_self_left, Nat.add_comm] using h2
  have ht : t.val ≡ t'.val [MOD V] := Nat.ModEq.cancel_right_of_coprime hVc.symm.symm h1'
  have hu : u.val.val ≡ u'.val.val [MOD c] := Nat.ModEq.cancel_right_of_coprime hVc.symm h2'
  have ht2 : t.val = t'.val := by
    have := ht
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt t), Nat.mod_eq_of_lt (ZMod.val_lt t')] at this
  have hu2 : u.val.val = u'.val.val := by
    have := hu
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt u.val), Nat.mod_eq_of_lt (ZMod.val_lt u'.val)] at this
  have hu3 : u = u' := Units.ext (ZMod.val_injective c hu2)
  rw [ZMod.val_injective V ht2, hu3]

theorem sum_pair_phase_le (V c : Nat) [NeZero V] [NeZero c] (hVc : Nat.Coprime V c) (hc : 1 < c)
    (k : Nat) :
    ∑ t : ZMod V, ∑ u : (ZMod c)ˣ,
      ‖intervalAdditiveResidueSum
        (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex)) 0 k c u‖ ≤
      2 * ((V * c : Nat) : Real) * Real.log (2 * ((V * c : Nat) : Real)) := by
  have hm1 : 1 < V * c := by
    have : 1 ≤ V := Nat.pos_of_ne_zero (NeZero.ne V)
    nlinarith
  calc
    _ ≤ ∑ t : ZMod V, ∑ u : (ZMod c)ˣ, phaseReciprocalWeight (V * c) (pairIdx V c t u) := by
      apply Finset.sum_le_sum
      intro t _
      apply Finset.sum_le_sum
      intro u _
      rw [residue_norm_eq]
      have hmem := Finset.mem_Ico.mp (pairIdx_mem V c hVc hc t u)
      exact norm_phaseSum_frac_le k hm1 hmem.1 hmem.2
    _ = ∑ p : ZMod V × (ZMod c)ˣ, phaseReciprocalWeight (V * c) (pairIdx V c p.1 p.2) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ a ∈ Finset.univ.image (fun p : ZMod V × (ZMod c)ˣ => pairIdx V c p.1 p.2),
          phaseReciprocalWeight (V * c) a := by
      rw [Finset.sum_image]
      intro p _ p' _ hp
      exact pairIdx_injective V c hVc hp
    _ ≤ ∑ a ∈ Finset.Ico 1 (V * c), phaseReciprocalWeight (V * c) a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
        exact pairIdx_mem V c hVc hc p.1 p.2
      · intro a ha _
        unfold phaseReciprocalWeight
        have hlt := (Finset.mem_Ico.mp ha).2
        positivity
    _ = ((V * c : Nat) : Real) * (harmonic (V * c - 1) : Real) :=
      sum_phaseReciprocalWeight_Ico (V * c) hm1.le
    _ ≤ ((V * c : Nat) : Real) * (2 * Real.log (2 * ((V * c : Nat) : Real))) :=
      mul_le_mul_of_nonneg_left (harmonic_sub_one_le_two_log (V * c) hm1) (by positivity)
    _ = _ := by ring

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.VaughanMeanValue

noncomputable local instance h4UnitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _

def gcoef (V : Nat) [NeZero V] (ψ : DirichletCharacter Complex V) (t : ZMod V) : Complex :=
  (V : Complex)⁻¹ * ZMod.dft (fun x : ZMod V => ψ x) t

theorem fourier_inv (V : Nat) [NeZero V] (ψ : DirichletCharacter Complex V) (n : ZMod V) :
    ψ n = ∑ t : ZMod V, gcoef V ψ t * ZMod.stdAddChar (n * t) := by
  have h := congrFun (LinearEquiv.symm_apply_apply ZMod.dft (fun x : ZMod V => (ψ x : Complex))) n
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  rw [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold gcoef
  rw [smul_eq_mul, mul_comm n t]
  ring

theorem sum_sq_gcoef (V : Nat) [NeZero V] (t : ZMod V) :
    ∑ ψ : DirichletCharacter Complex V, ‖gcoef V ψ t‖ ^ 2 =
      ((V.totient : Real) / (V : Real)) ^ 2 := by
  have hV : (V : Real) ≠ 0 := by exact_mod_cast NeZero.ne V
  let a : (ZMod V)ˣ → Complex := fun x => ZMod.stdAddChar (-((x : ZMod V) * t))
  have h1 : ∀ ψ : DirichletCharacter Complex V,
      ZMod.dft (fun x : ZMod V => (ψ x : Complex)) t = unitCharacterSum a ψ := by
    intro ψ
    rw [ZMod.dft_apply]
    unfold unitCharacterSum
    simp only [smul_eq_mul]
    have := sum_units_eq_sum_residues ψ (fun j : ZMod V => (ZMod.stdAddChar (-(j * t)) : Complex))
    calc _ = ∑ x : ZMod V, ψ x * (ZMod.stdAddChar (-(x * t)) : Complex) :=
          Finset.sum_congr rfl (fun x _ => mul_comm _ _)
      _ = _ := by
        rw [← this]
        apply Finset.sum_congr rfl
        intro x _
        simp only [a]
        ring
  have h2 : ∀ ψ : DirichletCharacter Complex V, ‖gcoef V ψ t‖ ^ 2 =
      ((V : Real) ^ 2)⁻¹ * ‖unitCharacterSum a ψ‖ ^ 2 := by
    intro ψ
    unfold gcoef
    rw [h1, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
    rw [inv_pow]
  simp_rw [h2]
  rw [← Finset.mul_sum, characterParseval_normSq a]
  have hcard : ∑ x : (ZMod V)ˣ, ‖a x‖ ^ 2 = (V.totient : Real) := by
    have : ∀ x : (ZMod V)ˣ, ‖a x‖ ^ 2 = 1 := by
      intro x; simp only [a, AddChar.norm_apply]; norm_num
    simp only [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : (Finset.univ : Finset (ZMod V)ˣ).card = V.totient := by
      rw [Finset.card_univ]
      convert ZMod.card_units_eq_totient V
    exact_mod_cast hc
  rw [hcard]
  field_simp

theorem sum_norm_gcoef_le (V : Nat) [NeZero V] (t : ZMod V) :
    ∑ ψ : DirichletCharacter Complex V, ‖gcoef V ψ t‖ ≤ Real.sqrt (V : Real) := by
  have hVpos : (0 : Real) < V := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne V)
  have hphi : (V.totient : Real) ≤ V := by exact_mod_cast Nat.totient_le V
  have hcardψ : (Finset.univ : Finset (DirichletCharacter Complex V)).card = V.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex V
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (DirichletCharacter Complex V))
    (fun _ => (1 : Real)) (fun ψ => ‖gcoef V ψ t‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [sum_sq_gcoef, hcardψ] at hcs
  apply hcs.trans
  have hsq : Real.sqrt (((V.totient : Real) / (V : Real)) ^ 2) = (V.totient : Real) / (V : Real) :=
    Real.sqrt_sq (by positivity)
  rw [hsq]
  have h1 : (V.totient : Real) / (V : Real) ≤ 1 := by
    rw [div_le_one hVpos]; exact hphi
  have h2 : Real.sqrt (V.totient : Real) ≤ Real.sqrt (V : Real) := Real.sqrt_le_sqrt hphi
  calc Real.sqrt (V.totient : Real) * ((V.totient : Real) / (V : Real))
      ≤ Real.sqrt (V : Real) * 1 :=
        mul_le_mul h2 h1 (by positivity) (Real.sqrt_nonneg _)
    _ = _ := mul_one _

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.VaughanMeanValue

noncomputable local instance h5UnitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _

def Wt (V c : Nat) (t : ZMod V) : Real :=
  ∑ u : (ZMod c)ˣ, phaseReciprocalWeight (V * c) (pairIdx V c t u)

def Pbound (V c : Nat) [NeZero V] (ψ : DirichletCharacter Complex V) : Real :=
  (Real.sqrt (c : Real))⁻¹ * ∑ t : ZMod V, ‖gcoef V ψ t‖ * Wt V c t

theorem Wt_nonneg (V c : Nat) (t : ZMod V) : 0 ≤ Wt V c t := by
  unfold Wt phaseReciprocalWeight
  apply Finset.sum_nonneg
  intro u _
  positivity

theorem sum_Wt_le (V c : Nat) [NeZero V] [NeZero c] (hVc : Nat.Coprime V c) (hc : 1 < c) :
    ∑ t : ZMod V, Wt V c t ≤ 2 * ((V * c : Nat) : Real) * Real.log (2 * ((V * c : Nat) : Real)) := by
  have hm1 : 1 < V * c := by
    have : 1 ≤ V := Nat.pos_of_ne_zero (NeZero.ne V)
    nlinarith
  unfold Wt
  calc
    _ = ∑ p : ZMod V × (ZMod c)ˣ, phaseReciprocalWeight (V * c) (pairIdx V c p.1 p.2) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ a ∈ Finset.univ.image (fun p : ZMod V × (ZMod c)ˣ => pairIdx V c p.1 p.2),
          phaseReciprocalWeight (V * c) a := by
      rw [Finset.sum_image]
      intro p _ p' _ hp
      exact pairIdx_injective V c hVc hp
    _ ≤ ∑ a ∈ Finset.Ico 1 (V * c), phaseReciprocalWeight (V * c) a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
        exact pairIdx_mem V c hVc hc p.1 p.2
      · intro a ha _
        unfold phaseReciprocalWeight
        have hlt := (Finset.mem_Ico.mp ha).2
        positivity
    _ = ((V * c : Nat) : Real) * (harmonic (V * c - 1) : Real) :=
      sum_phaseReciprocalWeight_Ico (V * c) hm1.le
    _ ≤ ((V * c : Nat) : Real) * (2 * Real.log (2 * ((V * c : Nat) : Real))) :=
      mul_le_mul_of_nonneg_left (harmonic_sub_one_le_two_log (V * c) hm1) (by positivity)
    _ = _ := by ring

theorem sum_Pbound_le (V c : Nat) [NeZero V] [NeZero c] (hVc : Nat.Coprime V c) (hc : 1 < c) :
    ∑ ψ : DirichletCharacter Complex V, Pbound V c ψ ≤
      Real.sqrt (V : Real) * (Real.sqrt (c : Real))⁻¹ *
        (2 * ((V * c : Nat) : Real) * Real.log (2 * ((V * c : Nat) : Real))) := by
  have hsc : 0 ≤ (Real.sqrt (c : Real))⁻¹ := by positivity
  unfold Pbound
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∑ t : ZMod V, ∑ ψ : DirichletCharacter Complex V, ‖gcoef V ψ t‖ * Wt V c t ≤
      ∑ t : ZMod V, Real.sqrt (V : Real) * Wt V c t := by
    apply Finset.sum_le_sum
    intro t _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_norm_gcoef_le V t) (Wt_nonneg V c t)
  calc (Real.sqrt (c : Real))⁻¹ * _ ≤ (Real.sqrt (c : Real))⁻¹ *
        ∑ t : ZMod V, Real.sqrt (V : Real) * Wt V c t :=
        mul_le_mul_of_nonneg_left this hsc
    _ = Real.sqrt (V : Real) * (Real.sqrt (c : Real))⁻¹ * ∑ t : ZMod V, Wt V c t := by
        rw [← Finset.mul_sum]; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (sum_Wt_le V c hVc hc)
        positivity

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.VaughanMeanValue

noncomputable local instance h6UnitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _

theorem norm_T_le (V c : Nat) [NeZero V] [NeZero c] (hVc : Nat.Coprime V c) (hc : 1 < c)
    (χ' : DirichletCharacter Complex c) (hχ : χ'.IsPrimitive) (t : ZMod V) (k : Nat) :
    ‖intervalCharacterSum (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex))
        0 k c χ'‖ ≤ (Real.sqrt (c : Real))⁻¹ * Wt V c t := by
  have hchiInv : DirichletCharacter.IsPrimitive χ'⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have hcpos : (0 : Real) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hsq : 0 < Real.sqrt (c : Real) := Real.sqrt_pos.2 hcpos
  have hgauss : ‖gaussSum χ'⁻¹ ZMod.stdAddChar‖ = Real.sqrt (c : Real) := by
    have h := norm_gaussSum_stdAddChar_sq hchiInv
    nlinarith [Real.sq_sqrt hcpos.le, norm_nonneg (gaussSum χ'⁻¹ ZMod.stdAddChar),
      Real.sqrt_nonneg (c : Real)]
  have hinv := congrArg norm
    (gauss_mul_intervalCharacterSum hχ
      (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex)) 0 k)
  rw [norm_mul, hgauss] at hinv
  have hbound : ‖unitCharacterSum (intervalAdditiveResidueSum
      (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex)) 0 k c) χ'⁻¹‖ ≤
      Wt V c t := by
    unfold unitCharacterSum
    calc _ ≤ ∑ u : (ZMod c)ˣ, ‖intervalAdditiveResidueSum
          (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex)) 0 k c u *
            χ'⁻¹ (u : ZMod c)‖ := norm_sum_le _ _
      _ = ∑ u : (ZMod c)ˣ, ‖intervalAdditiveResidueSum
          (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex)) 0 k c u‖ := by
        apply Finset.sum_congr rfl
        intro u _
        rw [norm_mul, DirichletCharacter.unit_norm_eq_one, mul_one]
      _ ≤ Wt V c t := by
        unfold Wt
        apply Finset.sum_le_sum
        intro u _
        rw [residue_norm_eq]
        have hmem := Finset.mem_Ico.mp (pairIdx_mem V c hVc hc t u)
        have hm1 : 1 < V * c := by
          have : 1 ≤ V := Nat.pos_of_ne_zero (NeZero.ne V)
          nlinarith
        exact norm_phaseSum_frac_le k hm1 hmem.1 hmem.2
  have h2 : Real.sqrt (c : Real) * ‖intervalCharacterSum
      (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex)) 0 k c χ'‖ ≤ Wt V c t := by
    rw [hinv]; exact hbound
  rw [inv_mul_eq_div, le_div_iff₀ hsq]
  linarith

theorem prefix_twChar (V c : Nat) [NeZero V] [NeZero c] (hVc : Nat.Coprime V c) (hc : 1 < c)
    (χ' : DirichletCharacter Complex c) (hχ : χ'.IsPrimitive) (ψ : DirichletCharacter Complex V)
    (k : Nat) :
    ‖intervalCharacterSum oneIntegerCoefficient 0 k (V * c) (W6.twChar V c χ' ψ)‖ ≤
      Pbound V c ψ := by
  have hS : intervalCharacterSum oneIntegerCoefficient 0 k (V * c) (W6.twChar V c χ' ψ) =
      ∑ t : ZMod V, gcoef V ψ t * intervalCharacterSum
        (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex)) 0 k c χ' := by
    unfold intervalCharacterSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [W6.twChar_apply, fourier_inv V ψ (n : ZMod V), Finset.sum_mul]
    unfold oneIntegerCoefficient
    rw [one_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hS]
  unfold Pbound
  rw [Finset.mul_sum]
  calc _ ≤ ∑ t : ZMod V, ‖gcoef V ψ t * intervalCharacterSum
        (fun n : Int => (ZMod.stdAddChar ((n : ZMod V) * t) : Complex)) 0 k c χ'‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t : ZMod V, (Real.sqrt (c : Real))⁻¹ * (‖gcoef V ψ t‖ * Wt V c t) := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul]
      calc _ ≤ ‖gcoef V ψ t‖ * ((Real.sqrt (c : Real))⁻¹ * Wt V c t) :=
            mul_le_mul_of_nonneg_left (norm_T_le V c hVc hc χ' hχ t k) (norm_nonneg _)
        _ = _ := by ring

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.VaughanMeanValue

def twFam (V k : Nat) [NeZero V] : Fam where
  T := Σ c : Nat, DirichletCharacter Complex c × DirichletCharacter Complex V
  s := ((Finset.Icc 2 k).filter (fun c => Nat.Coprime c V)).sigma
    (fun c => (primitiveCharacters c) ×ˢ
      (Finset.univ : Finset (DirichletCharacter Complex V)))
  w t := (t.1 : Real) / (t.1.totient : Real)
  q t := V * t.1
  chi t := W6.twChar V t.1 t.2.1 t.2.2
  hw t := by positivity

theorem twFam_mean (V k : Nat) [NeZero V]
    (G : ∀ q : Nat, DirichletCharacter Complex q → Real) :
    (twFam V k).mean G =
      ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
        ((c : Real) / (c.totient : Real)) *
          ∑ χ' ∈ primitiveCharacters c, ∑ ψ : DirichletCharacter Complex V,
            G (V * c) (W6.twChar V c χ' ψ) := by
  unfold Fam.mean twFam
  simp only
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ' _
  rw [Finset.mul_sum]

theorem twFam_LS (V k : Nat) [NeZero V] : (twFam V k).LS ((V : Real) * (1 + (k : Real) ^ 2)) := by
  intro M a
  have h := W6.twisted_large_sieve V k (positiveIntervalCoefficients a) 0 M
  have e : ∑ t ∈ (twFam V k).s, (twFam V k).w t *
      ‖positiveCharacterSum a M ((twFam V k).q t) ((twFam V k).chi t)‖ ^ 2 =
      (twFam V k).mean (fun q chi => ‖positiveCharacterSum a M q chi‖ ^ 2) := rfl
  rw [e, twFam_mean]
  unfold positiveCoefficientMass
  simpa [positiveCharacterSum] using h

theorem twFam_weight_le (V k : Nat) [NeZero V] :
    ∑ t ∈ (twFam V k).s, (twFam V k).w t ≤ (V : Real) * (k : Real) ^ 2 := by
  have hm := twFam_mean V k (fun _ _ => (1 : Real))
  have e : ∑ t ∈ (twFam V k).s, (twFam V k).w t = (twFam V k).mean (fun _ _ => (1 : Real)) := by
    unfold Fam.mean; simp
  rw [e, hm]
  have hterm : ∀ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : Real) / (c.totient : Real)) *
        ∑ χ' ∈ primitiveCharacters c, ∑ ψ : DirichletCharacter Complex V, (1 : Real) ≤
      (c : Real) * V := by
    intro c hc
    have hc2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
    haveI : NeZero c := ⟨by omega⟩
    have hcardψ : ((Finset.univ : Finset (DirichletCharacter Complex V)).card : Real) ≤ V := by
      have : (Finset.univ : Finset (DirichletCharacter Complex V)).card = V.totient := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex V
      rw [this]; exact_mod_cast Nat.totient_le V
    have hphi : (0 : Real) < (c.totient : Real) := by
      exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)
    have hprim : ((primitiveCharacters c).card : Real) ≤ (c.totient : Real) := by
      exact_mod_cast primitiveCharacters_card_le_totient c
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ((c : Real) / (c.totient : Real)) *
          ((primitiveCharacters c).card * ((Finset.univ : Finset (DirichletCharacter Complex V)).card : Real))
        ≤ ((c : Real) / (c.totient : Real)) * ((c.totient : Real) * V) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hprim hcardψ (by positivity) hphi.le
      _ = (c : Real) * V := by field_simp
  calc _ ≤ ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V), (c : Real) * V :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ c ∈ Finset.Icc 1 k, (k : Real) * V := by
        calc _ ≤ ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V), (k : Real) * V := by
              apply Finset.sum_le_sum
              intro c hc
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
              have hk : (c : Real) ≤ k := by exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hk (by positivity)
          _ ≤ _ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro c hc
                have := Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
                exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
              · intro c _ _; positivity
    _ = (V : Real) * (k : Real) ^ 2 := by simp; ring

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.VaughanMeanValue

theorem Pbound_nonneg (V c : Nat) [NeZero V] (ψ : DirichletCharacter Complex V) :
    0 ≤ Pbound V c ψ := by
  unfold Pbound
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (norm_nonneg _) (Wt_nonneg V c t)

theorem typeI_family_bound (V k : Nat) [NeZero V]
    (G : ∀ q : Nat, DirichletCharacter Complex q → Real) (A : Real) (hA : 0 ≤ A)
    (hG : ∀ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ∀ χ' ∈ primitiveCharacters c, ∀ ψ : DirichletCharacter Complex V,
        G (V * c) (W6.twChar V c χ' ψ) ≤ A * Pbound V c ψ) :
    (twFam V k).mean G ≤
      A * (2 * ((V : Real) * Real.sqrt (V : Real)) *
        ((k : Real) * ((k : Real) * Real.sqrt (k : Real))) *
          Real.log (2 * ((V : Real) * (k : Real)))) := by
  rw [twFam_mean]
  have hVpos : (0 : Real) < V := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne V)
  have hterm : ∀ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : Real) / (c.totient : Real)) *
        ∑ χ' ∈ primitiveCharacters c, ∑ ψ : DirichletCharacter Complex V,
          G (V * c) (W6.twChar V c χ' ψ) ≤
      A * (2 * ((V : Real) * Real.sqrt (V : Real)) *
        ((k : Real) * Real.sqrt (k : Real)) *
          Real.log (2 * ((V : Real) * (k : Real)))) := by
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    have hc2 := (Finset.mem_Icc.mp hc'.1)
    haveI : NeZero c := ⟨by omega⟩
    have hcpos : (0 : Real) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
    have hphi : (0 : Real) < (c.totient : Real) := by
      exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)
    have hprim : ((primitiveCharacters c).card : Real) ≤ (c.totient : Real) := by
      exact_mod_cast primitiveCharacters_card_le_totient c
    have hVc : Nat.Coprime V c := hc'.2.symm
    have hS := sum_Pbound_le V c hVc (by omega)
    have h1 : ∑ χ' ∈ primitiveCharacters c, ∑ ψ : DirichletCharacter Complex V,
          G (V * c) (W6.twChar V c χ' ψ) ≤
        ∑ χ' ∈ primitiveCharacters c, ∑ ψ : DirichletCharacter Complex V,
          A * Pbound V c ψ := by
      apply Finset.sum_le_sum
      intro χ' hχ'
      apply Finset.sum_le_sum
      intro ψ _
      exact hG c hc χ' hχ' ψ
    have h2 : ∑ χ' ∈ primitiveCharacters c, ∑ ψ : DirichletCharacter Complex V,
          A * Pbound V c ψ =
        ((primitiveCharacters c).card : Real) * (A * ∑ ψ : DirichletCharacter Complex V, Pbound V c ψ) := by
      simp [Finset.mul_sum]
    have hsumP : 0 ≤ ∑ ψ : DirichletCharacter Complex V, Pbound V c ψ :=
      Finset.sum_nonneg (fun ψ _ => Pbound_nonneg V c ψ)
    have hcle : (c : Real) ≤ k := by exact_mod_cast hc2.2
    have hlog : Real.log (2 * ((V * c : Nat) : Real)) ≤ Real.log (2 * ((V : Real) * (k : Real))) := by
      apply Real.log_le_log
      · push_cast; positivity
      · push_cast
        have : (V : Real) * c ≤ V * k := mul_le_mul_of_nonneg_left hcle hVpos.le
        linarith
    have hlogc : 0 ≤ Real.log (2 * ((V * c : Nat) : Real)) := by
      apply Real.log_nonneg
      have : (1 : Real) ≤ ((V * c : Nat) : Real) := by
        exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne V)) (Nat.pos_of_ne_zero (NeZero.ne c))
      linarith
    have hsqrtc : Real.sqrt (c : Real) ≤ Real.sqrt (k : Real) := Real.sqrt_le_sqrt hcle
    have hsc : 0 < Real.sqrt (c : Real) := Real.sqrt_pos.2 hcpos
    have hcc : (c : Real) * (Real.sqrt (c : Real))⁻¹ = Real.sqrt (c : Real) := by
      field_simp
      rw [Real.sq_sqrt hcpos.le]
    calc ((c : Real) / (c.totient : Real)) * _ ≤ ((c : Real) / (c.totient : Real)) *
          (((primitiveCharacters c).card : Real) *
            (A * ∑ ψ : DirichletCharacter Complex V, Pbound V c ψ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← h2]; exact h1
      _ ≤ ((c : Real) / (c.totient : Real)) * ((c.totient : Real) *
            (A * ∑ ψ : DirichletCharacter Complex V, Pbound V c ψ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hprim (by positivity)
      _ = (c : Real) * (A * ∑ ψ : DirichletCharacter Complex V, Pbound V c ψ) := by
          field_simp
      _ ≤ (c : Real) * (A * (Real.sqrt (V : Real) * (Real.sqrt (c : Real))⁻¹ *
            (2 * ((V * c : Nat) : Real) * Real.log (2 * ((V * c : Nat) : Real))))) := by
          apply mul_le_mul_of_nonneg_left _ hcpos.le
          exact mul_le_mul_of_nonneg_left hS hA
      _ = A * (2 * ((V : Real) * Real.sqrt (V : Real)) * (((c : Real) * (Real.sqrt (c : Real))⁻¹) * (c : Real)) *
            Real.log (2 * ((V * c : Nat) : Real))) := by
          push_cast; ring
      _ ≤ _ := by
          rw [hcc]
          apply mul_le_mul_of_nonneg_left _ hA
          have hb : Real.sqrt (c : Real) * (c : Real) ≤ (k : Real) * Real.sqrt (k : Real) := by
            rw [mul_comm]
            exact mul_le_mul hcle hsqrtc (Real.sqrt_nonneg _) (by positivity)
          have hV2 : 0 ≤ 2 * ((V : Real) * Real.sqrt (V : Real)) := by positivity
          calc _ ≤ 2 * ((V : Real) * Real.sqrt (V : Real)) * ((k : Real) * Real.sqrt (k : Real)) *
                Real.log (2 * ((V * c : Nat) : Real)) := by
                apply mul_le_mul_of_nonneg_right _ hlogc
                exact mul_le_mul_of_nonneg_left hb hV2
            _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left hlog (by positivity)
  calc _ ≤ ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
        A * (2 * ((V : Real) * Real.sqrt (V : Real)) *
          ((k : Real) * Real.sqrt (k : Real)) * Real.log (2 * ((V : Real) * (k : Real)))) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc 2 k).filter (fun c => Nat.Coprime c V)).card : Real) *
        (A * (2 * ((V : Real) * Real.sqrt (V : Real)) *
          ((k : Real) * Real.sqrt (k : Real)) * Real.log (2 * ((V : Real) * (k : Real))))) := by
        simp
    _ ≤ _ := by
        have hcard : (((Finset.Icc 2 k).filter (fun c => Nat.Coprime c V)).card : Real) ≤ k := by
          have : ((Finset.Icc 2 k).filter (fun c => Nat.Coprime c V)).card ≤ k :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast this
        have hnn : 0 ≤ A * (2 * ((V : Real) * Real.sqrt (V : Real)) *
          ((k : Real) * Real.sqrt (k : Real)) * Real.log (2 * ((V : Real) * (k : Real)))) := by
          by_cases hk : k = 0
          · subst hk; simp
          · have hk1 : (1 : Real) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
            have hl : 0 ≤ Real.log (2 * ((V : Real) * (k : Real))) := by
              apply Real.log_nonneg
              have : (1 : Real) ≤ V := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne V)
              nlinarith
            positivity
        calc _ ≤ (k : Real) * (A * (2 * ((V : Real) * Real.sqrt (V : Real)) *
          ((k : Real) * Real.sqrt (k : Real)) * Real.log (2 * ((V : Real) * (k : Real))))) :=
            mul_le_mul_of_nonneg_right hcard hnn
          _ = _ := by ring

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
namespace BombieriVinogradov.VaughanMeanValue

theorem prim_of_mem (c : Nat) (χ' : DirichletCharacter Complex c) (h : χ' ∈ primitiveCharacters c) :
    χ'.IsPrimitive := by
  simpa [primitiveCharacters] using h

theorem main_family (V k x u : Nat) [NeZero V] (hu : 1 ≤ u) (hx : 2 ≤ x) :
    (twFam V k).mean (fun q chi => maximalMangoldtCharacterNorm x q chi) ≤
      ((u : Real) * 2 * Real.log ((x + 1 : Nat) : Real) + (u : Real) * Real.log (u : Real)) *
        (2 * ((V : Real) * Real.sqrt (V : Real)) *
          ((k : Real) * ((k : Real) * Real.sqrt (k : Real))) *
            Real.log (2 * ((V : Real) * (k : Real)))) +
      11520 * Real.log (x : Real) ^ 3 *
        typeITwoSourceCore x u (Real.sqrt ((V : Real) * (1 + (k : Real) ^ 2))) +
      11520 * Real.log (x : Real) ^ 3 *
        typeIISourceCore x u (Real.sqrt ((V : Real) * (1 + (k : Real) ^ 2))) +
      (V : Real) * (k : Real) ^ 2 * ((u : Real) * Real.log ((u + 1 : Nat) : Real)) := by
  set F := twFam V k with hFdef
  set Q : Real := Real.sqrt ((V : Real) * (1 + (k : Real) ^ 2)) with hQdef
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hF : F.LS (Q ^ 2) := by
    rw [hQdef, Real.sq_sqrt (by positivity)]
    exact twFam_LS V k
  -- pointwise decomposition
  have hparts : F.mean (fun q chi => maximalMangoldtCharacterNorm x q chi) ≤
      F.mean (fun q chi => maximalVaughanS1Norm u x q chi +
        (maximalTypeITwoSmallCharacterNorm u u x q chi +
          maximalTypeITwoLargeCharacterNorm u u x q chi) +
        maximalTypeIICharacterNorm u u x q chi + maximalVaughanS4Norm u x q chi) := by
    apply Fam.mean_mono
    intro t _
    have h1 := maximalMangoldtCharacterNorm_le_parts u u x (F.q t) (F.chi t)
    have h2 := maximalTypeITwoCharacterNorm_le u u x (F.q t) (F.chi t)
    linarith
  rw [Fam.mean_add, Fam.mean_add, Fam.mean_add, Fam.mean_add] at hparts
  refine hparts.trans ?_
  have hS1 : F.mean (fun q chi => maximalVaughanS1Norm u x q chi) ≤
      ((u : Real) * 2 * Real.log ((x + 1 : Nat) : Real)) *
        (2 * ((V : Real) * Real.sqrt (V : Real)) *
          ((k : Real) * ((k : Real) * Real.sqrt (k : Real))) *
            Real.log (2 * ((V : Real) * (k : Real)))) := by
    apply typeI_family_bound V k _ _ (by positivity)
    intro c hc χ' hχ' ψ
    have hc' := Finset.mem_filter.mp hc
    have hc2 := Finset.mem_Icc.mp hc'.1
    haveI : NeZero c := ⟨by omega⟩
    have hpref := prefix_twChar V c hc'.2.symm (by omega) χ' (prim_of_mem c χ' hχ') ψ
    have := maximalVaughanS1Norm_le_P (W6.twChar V c χ' ψ) (Pbound V c ψ)
      (Pbound_nonneg V c ψ) hpref u x
    calc _ ≤ _ := this
      _ = _ := by ring
  have hSm : F.mean (fun q chi => maximalTypeITwoSmallCharacterNorm u u x q chi) ≤
      ((u : Real) * Real.log (u : Real)) *
        (2 * ((V : Real) * Real.sqrt (V : Real)) *
          ((k : Real) * ((k : Real) * Real.sqrt (k : Real))) *
            Real.log (2 * ((V : Real) * (k : Real)))) := by
    apply typeI_family_bound V k _ _ (by positivity)
    intro c hc χ' hχ' ψ
    have hc' := Finset.mem_filter.mp hc
    have hc2 := Finset.mem_Icc.mp hc'.1
    haveI : NeZero c := ⟨by omega⟩
    have hpref := prefix_twChar V c hc'.2.symm (by omega) χ' (prim_of_mem c χ' hχ') ψ
    have := maximalTypeITwoSmallCharacterNorm_le_P (W6.twChar V c χ' ψ) (Pbound V c ψ)
      (Pbound_nonneg V c ψ) hpref u u x
    calc _ ≤ _ := this
      _ = _ := by ring
  have hLg : F.mean (fun q chi => maximalTypeITwoLargeCharacterNorm u u x q chi) ≤
      11520 * Real.log (x : Real) ^ 3 * typeITwoSourceCore x u Q :=
    typeITwoLargeMean_le_sourceScale u x Q hQ F hF hu hx
  have h3 : F.mean (fun q chi => maximalTypeIICharacterNorm u u x q chi) ≤
      11520 * Real.log (x : Real) ^ 3 * typeIISourceCore x u Q :=
    typeIIDyadicMean_le_sourceScale u x Q hQ F hF hu hx
  have hS4 : F.mean (fun q chi => maximalVaughanS4Norm u x q chi) ≤
      (V : Real) * (k : Real) ^ 2 * ((u : Real) * Real.log ((u + 1 : Nat) : Real)) := by
    have hb : F.mean (fun q chi => maximalVaughanS4Norm u x q chi) ≤
        F.mean (fun _ _ => (u : Real) * Real.log ((u + 1 : Nat) : Real)) :=
      Fam.mean_mono F (fun t _ => maximalVaughanS4Norm_le u x _ _)
    rw [Fam.mean_const] at hb
    refine hb.trans ?_
    exact mul_le_mul_of_nonneg_right (twFam_weight_le V k) (by positivity)
  linarith

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
namespace BombieriVinogradov.VaughanMeanValue

set_option maxHeartbeats 1600000 in
theorem numeric_real (y X Vr kr ur sV sk Q su lx lx1 lu lu1 L l2 : Real)
    (hy1 : 1 ≤ y) (hy6 : y ^ 6 = X) (hV1 : 1 ≤ Vr) (hk1 : 1 ≤ kr) (hu1 : 1 ≤ ur)
    (hu2 : ur ≤ y ^ 2) (hu3 : y ^ 2 ≤ 2 * ur) (hsV : sV * sV = Vr) (hsk : sk * sk = kr)
    (hsV1 : 1 ≤ sV) (hsk1 : 1 ≤ sk) (hQ : Q * Q = Vr * (1 + kr ^ 2)) (hQ0 : 0 ≤ Q)
    (hsu : y / 2 ≤ su)
    (hlx0 : 0 ≤ lx) (hlx : lx ≤ L) (hlx1 : lx1 ≤ 2 * L) (hlu0 : 0 ≤ lu) (hlu : lu ≤ lx1)
    (hlu10 : 0 ≤ lu1) (hlu1 : lu1 ≤ lx1) (hl20 : 0 ≤ l2) (hl2 : l2 ≤ L) (hL : 1 / 2 ≤ L) :
    (ur * 2 * lx1 + ur * lu) * (2 * (Vr * sV) * (kr * (kr * sk)) * l2) +
      11520 * lx ^ 3 * (2 * X + 2 * (X * Q / su) + 2 * (ur * y ^ 3 * Q) + 2 * (y ^ 3 * Q ^ 2)) +
      11520 * lx ^ 3 * (2 * X + 3 * (X * Q / su) + 2 * (y ^ 3 * Q ^ 2)) +
      Vr * kr ^ 2 * (ur * lu1) ≤
    1200000 * L ^ 5 * (X + y ^ 5 * sV * kr + y ^ 3 * Vr * kr ^ 2 +
      y ^ 2 * (Vr * sV) * (kr * (kr * sk))) := by
  have hypos : 0 < y := by linarith
  have hsupos : 0 < su := lt_of_lt_of_le (by positivity) hsu
  have hsVpos : 0 < sV := by linarith
  have hskpos : 0 < sk := by linarith
  have hLpos : 0 < L := by linarith
  have hQle : Q ≤ 2 * sV * kr := by
    have h : Q * Q ≤ (2 * sV * kr) * (2 * sV * kr) := by
      have : (2 * sV * kr) * (2 * sV * kr) = 4 * (sV * sV) * kr ^ 2 := by ring
      rw [this, hsV, hQ]
      have hk2 : 1 ≤ kr ^ 2 := by nlinarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ Vr) (by linarith : 0 ≤ kr ^ 2 - 1)]
    exact le_of_sq_le_sq (by nlinarith) (by positivity)
  have hQ2 : Q ^ 2 ≤ 2 * Vr * kr ^ 2 := by
    have : Q ^ 2 = Vr * (1 + kr ^ 2) := by rw [← hQ]; ring
    rw [this]
    have hk2 : 1 ≤ kr ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ Vr) (by linarith : 0 ≤ kr ^ 2 - 1)]
  have hXQ : X * Q / su ≤ 4 * y ^ 5 * sV * kr := by
    rw [div_le_iff₀ hsupos]
    have h1 : X * Q ≤ y ^ 6 * (2 * sV * kr) := by
      rw [hy6]; exact mul_le_mul_of_nonneg_left hQle (by rw [← hy6]; positivity)
    have h2 : 4 * y ^ 5 * sV * kr * (y / 2) ≤ 4 * y ^ 5 * sV * kr * su :=
      mul_le_mul_of_nonneg_left hsu (by positivity)
    have h3 : 4 * y ^ 5 * sV * kr * (y / 2) = y ^ 6 * (2 * sV * kr) := by ring
    linarith
  set T : Real := y ^ 6 + y ^ 5 * sV * kr + y ^ 3 * Vr * kr ^ 2 with hT
  have hTpos : 0 < T := by positivity
  have hy3Q2 : y ^ 3 * Q ^ 2 ≤ y ^ 3 * (2 * Vr * kr ^ 2) :=
    mul_le_mul_of_nonneg_left hQ2 (by positivity)
  have hcore2 : 2 * X + 3 * (X * Q / su) + 2 * (y ^ 3 * Q ^ 2) ≤ 12 * T := by
    rw [← hy6] at hXQ
    rw [← hy6]
    have : 0 ≤ y ^ 5 * sV * kr := by positivity
    have : 0 ≤ y ^ 3 * Vr * kr ^ 2 := by positivity
    have : 0 ≤ y ^ 6 := by positivity
    rw [hT]
    nlinarith
  have hcore1 : 2 * X + 2 * (X * Q / su) + 2 * (ur * y ^ 3 * Q) + 2 * (y ^ 3 * Q ^ 2) ≤ 12 * T := by
    have h2 : ur * y ^ 3 * Q ≤ y ^ 2 * y ^ 3 * (2 * sV * kr) := by
      have : ur * Q ≤ y ^ 2 * (2 * sV * kr) := mul_le_mul hu2 hQle hQ0 (by positivity)
      calc ur * y ^ 3 * Q = y ^ 3 * (ur * Q) := by ring
        _ ≤ y ^ 3 * (y ^ 2 * (2 * sV * kr)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    rw [← hy6] at hXQ
    rw [← hy6]
    have : 0 ≤ y ^ 5 * sV * kr := by positivity
    have : 0 ≤ y ^ 3 * Vr * kr ^ 2 := by positivity
    have : 0 ≤ y ^ 6 := by positivity
    have e : y ^ 2 * y ^ 3 * (2 * sV * kr) = 2 * (y ^ 5 * sV * kr) := by ring
    rw [hT]
    nlinarith
  set Z : Real := y ^ 2 * (Vr * sV) * (kr * (kr * sk)) with hZ
  have hZpos : 0 < Z := by positivity
  have hI : (ur * 2 * lx1 + ur * lu) * (2 * (Vr * sV) * (kr * (kr * sk)) * l2) ≤ 12 * L ^ 2 * Z := by
    have hA : ur * 2 * lx1 + ur * lu ≤ y ^ 2 * (3 * (2 * L)) := by
      have : ur * (2 * lx1 + lu) ≤ y ^ 2 * (3 * (2 * L)) :=
        mul_le_mul hu2 (by linarith) (by linarith) (by positivity)
      linarith
    have hB : 2 * (Vr * sV) * (kr * (kr * sk)) * l2 ≤ 2 * (Vr * sV) * (kr * (kr * sk)) * L :=
      mul_le_mul_of_nonneg_left hl2 (by positivity)
    calc _ ≤ (y ^ 2 * (3 * (2 * L))) * (2 * (Vr * sV) * (kr * (kr * sk)) * L) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = 12 * L ^ 2 * Z := by rw [hZ]; ring
  have hS4 : Vr * kr ^ 2 * (ur * lu1) ≤ 2 * L * T := by
    have h1 : ur * lu1 ≤ y ^ 2 * (2 * L) :=
      mul_le_mul hu2 (hlu1.trans hlx1) hlu10 (by positivity)
    have h2 : y ^ 2 ≤ y ^ 3 := by nlinarith [pow_pos hypos 2]
    have h5 : 0 < y ^ 5 * sV * kr := by positivity
    have h6 : 0 < y ^ 6 := by positivity
    have h3 : y ^ 3 * Vr * kr ^ 2 ≤ T := by
      rw [hT]
      linarith
    calc Vr * kr ^ 2 * (ur * lu1) ≤ Vr * kr ^ 2 * (y ^ 2 * (2 * L)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ Vr * kr ^ 2 * (y ^ 3 * (2 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
      _ = 2 * L * (y ^ 3 * Vr * kr ^ 2) := by ring
      _ ≤ 2 * L * T := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hL3 : L ^ 3 ≤ 4 * L ^ 5 := by
    have : 1 ≤ 4 * L ^ 2 := by nlinarith
    nlinarith [pow_nonneg hLpos.le 3]
  have hL2' : L ^ 2 ≤ 8 * L ^ 5 := by
    have : 1 ≤ 8 * L ^ 3 := by nlinarith [pow_pos hLpos 2]
    nlinarith [pow_nonneg hLpos.le 2]
  have hL1 : L ≤ 16 * L ^ 5 := by
    have : 1 ≤ 16 * L ^ 4 := by nlinarith [pow_pos hLpos 2, pow_pos hLpos 3]
    nlinarith [pow_nonneg hLpos.le 1]
  have hlx3 : lx ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hlx0 hlx 3
  have hc1 : 11520 * lx ^ 3 * (2 * X + 2 * (X * Q / su) + 2 * (ur * y ^ 3 * Q) + 2 * (y ^ 3 * Q ^ 2))
      ≤ 11520 * L ^ 3 * (12 * T) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hlx3 (by norm_num)) hcore1 (by
      have : 0 ≤ X := by rw [← hy6]; positivity
      have : 0 ≤ X * Q / su := by positivity
      have : 0 ≤ ur * y ^ 3 * Q := by positivity
      have : 0 ≤ y ^ 3 * Q ^ 2 := by positivity
      linarith) (by positivity)
  have hc2 : 11520 * lx ^ 3 * (2 * X + 3 * (X * Q / su) + 2 * (y ^ 3 * Q ^ 2))
      ≤ 11520 * L ^ 3 * (12 * T) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hlx3 (by norm_num)) hcore2 (by
      have : 0 ≤ X := by rw [← hy6]; positivity
      have : 0 ≤ X * Q / su := by positivity
      have : 0 ≤ y ^ 3 * Q ^ 2 := by positivity
      linarith) (by positivity)
  have hxT : X + y ^ 5 * sV * kr + y ^ 3 * Vr * kr ^ 2 = T := by rw [hT, hy6]
  have hcalc : 11520 * L ^ 3 * (12 * T) + 11520 * L ^ 3 * (12 * T) + 12 * L ^ 2 * Z + 2 * L * T ≤
      1200000 * L ^ 5 * (T + Z) := by
    nlinarith [mul_le_mul_of_nonneg_right hL3 hTpos.le, mul_le_mul_of_nonneg_right hL2' hZpos.le,
      mul_le_mul_of_nonneg_right hL1 hTpos.le]
  have : X + y ^ 5 * sV * kr + y ^ 3 * Vr * kr ^ 2 + y ^ 2 * (Vr * sV) * (kr * (kr * sk)) = T + Z := by
    rw [hxT]
  rw [this]
  linarith [hI, hc1, hc2, hS4, hcalc]

end BombieriVinogradov.VaughanMeanValue
end

noncomputable section
open BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.VaughanIdentity
open BombieriVinogradov.LargeSieve

theorem maxMang_twChar_eq (V c x : Nat) (χ' : DirichletCharacter Complex c)
    (ψ : DirichletCharacter Complex V) :
    maximalMangoldtCharacterNorm x (V * c) (W6.twChar V c χ' ψ) =
      (Finset.range (x + 1)).sup' (by simp) (fun y =>
        ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : Complex) *
          ψ (n : ZMod V) * χ' (n : ZMod c)‖) := by
  unfold maximalMangoldtCharacterNorm
  congr 1
  funext y
  unfold mangoldtSum weightedKernelSum
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have := W6.twChar_apply V c χ' ψ (n : Int)
  simp only [Int.cast_natCast] at this
  show _ * (W6.twChar V c χ' ψ) (n : ZMod (V * c)) = _
  rw [this]
  ring

theorem numeric_apply (x V k : Nat) (hx : 2 ≤ x) (hV : 1 ≤ V) (hk : 1 ≤ k) :
    ∃ y : Real, ∃ u : Nat, 1 ≤ y ∧ y ^ 6 = (x : Real) ∧ 1 ≤ u ∧ (u : Real) ≤ y ^ 2 ∧
      y ^ 2 ≤ 2 * (u : Real) ∧ y = (x : Real) ^ (1 / 6 : Real) := by
  have hx1 : (1 : Real) ≤ (x : Real) := by exact_mod_cast (by omega : 1 ≤ x)
  refine ⟨(x : Real) ^ (1 / 6 : Real), ⌊((x : Real) ^ (1 / 6 : Real)) ^ 2⌋₊, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact Real.one_le_rpow hx1 (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  · apply Nat.le_floor
    have := Real.one_le_rpow hx1 (by norm_num : (0 : Real) ≤ 1 / 6)
    push_cast
    nlinarith
  · exact Nat.floor_le (by positivity)
  · have h1 := Nat.lt_floor_add_one (((x : Real) ^ (1 / 6 : Real)) ^ 2)
    have h2 : 1 ≤ ⌊((x : Real) ^ (1 / 6 : Real)) ^ 2⌋₊ := by
      apply Nat.le_floor
      have := Real.one_le_rpow hx1 (by norm_num : (0 : Real) ≤ 1 / 6)
      push_cast
      nlinarith
    have h3 : (1 : Real) ≤ (⌊((x : Real) ^ (1 / 6 : Real)) ^ 2⌋₊ : Real) := by exact_mod_cast h2
    linarith

set_option maxHeartbeats 4000000 in
open Classical in
/-- W6 target: Davenport-type mean value for the twisted family ψχ′ (ψ mod V, χ′ primitive mod c, (c,V)=1). -/
theorem W6_twistedDavenport : ∃ K : ℝ, 0 < K ∧ ∀ x V k : ℕ, 2 ≤ x → 1 ≤ V → 1 ≤ k →
    ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ c => χ'.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ V,
            (Finset.range (x + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ' (n : ZMod c)‖) ≤
      K * Real.log ((x : ℝ) * V * k) ^ 5 *
        (x + (x : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k + (x : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 +
          (x : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ)) := by
  refine ⟨1200000, by norm_num, ?_⟩
  intro x V k hx hV hk
  haveI : NeZero V := ⟨by omega⟩
  obtain ⟨y, u, hy1, hy6, hu1, hu2, hu3, hyx⟩ := numeric_apply x V k hx hV hk
  have hx1 : (1 : Real) ≤ (x : Real) := by exact_mod_cast (by omega : 1 ≤ x)
  have hx2 : (2 : Real) ≤ (x : Real) := by exact_mod_cast hx
  -- LHS as family mean
  have hLHS : (∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ c => χ'.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ V,
            (Finset.range (x + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ' (n : ZMod c)‖)) =
      (twFam V k).mean (fun q chi => maximalMangoldtCharacterNorm x q chi) := by
    rw [twFam_mean]
    apply Finset.sum_congr (by congr)
    intro c _
    congr 1
    apply Finset.sum_congr (by unfold primitiveCharacters; congr)
    intro χ' _
    apply Finset.sum_congr rfl
    intro ψ _
    rw [maxMang_twChar_eq]
  rw [hLHS]
  refine (main_family V k x u hu1 hx).trans ?_
  -- rewrite the right-hand side in terms of y
  have hxV1 : (1 : Real) ≤ (V : Real) := by exact_mod_cast hV
  have hxk1 : (1 : Real) ≤ (k : Real) := by exact_mod_cast hk
  have h56 : (x : Real) ^ (5 / 6 : Real) = y ^ 5 := by
    rw [hyx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h12 : (x : Real) ^ (1 / 2 : Real) = y ^ 3 := by
    rw [hyx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h13 : (x : Real) ^ (1 / 3 : Real) = y ^ 2 := by
    rw [hyx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hV32 : (V : Real) ^ (3 / 2 : Real) = (V : Real) * Real.sqrt V := by
    rw [show (3 / 2 : Real) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hk52 : (k : Real) ^ (5 / 2 : Real) = (k : Real) * ((k : Real) * Real.sqrt k) := by
    rw [show (5 / 2 : Real) = 2 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.sqrt_eq_rpow]
    norm_num
    ring
  rw [h56, h12, h13, hV32, hk52]
  have hsx : Real.sqrt (x : Real) = y ^ 3 := by
    rw [← hy6, show y ^ 6 = (y ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hu1r : (1 : Real) ≤ (u : Real) := by exact_mod_cast hu1
  have hsu : y / 2 ≤ Real.sqrt (u : Real) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  unfold typeITwoSourceCore typeIISourceCore
  rw [hsx]
  have key := numeric_real y (x : Real) (V : Real) (k : Real) (u : Real) (Real.sqrt V)
    (Real.sqrt k) (Real.sqrt ((V : Real) * (1 + (k : Real) ^ 2))) (Real.sqrt (u : Real))
    (Real.log (x : Real)) (Real.log ((x + 1 : Nat) : Real)) (Real.log (u : Real))
    (Real.log ((u + 1 : Nat) : Real)) (Real.log ((x : Real) * V * k))
    (Real.log (2 * ((V : Real) * (k : Real)))) hy1 hy6 hxV1 hxk1 hu1r hu2 hu3
    (Real.mul_self_sqrt (by linarith)) (Real.mul_self_sqrt (by linarith))
    (Real.one_le_sqrt.mpr hxV1) (Real.one_le_sqrt.mpr hxk1)
    (Real.mul_self_sqrt (by positivity)) (Real.sqrt_nonneg _) hsu
    (Real.log_nonneg hx1)
    (by
      apply Real.log_le_log (by positivity)
      have : (1 : Real) ≤ (V : Real) * k := by nlinarith
      nlinarith)
    (by
      have h2 : Real.log ((x + 1 : Nat) : Real) ≤ Real.log (2 * (x : Real)) := by
        apply Real.log_le_log (by positivity)
        push_cast; linarith
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have h3 : Real.log 2 ≤ Real.log (x : Real) := Real.log_le_log (by norm_num) hx2
      have h4 : Real.log (x : Real) ≤ Real.log ((x : Real) * V * k) := by
        apply Real.log_le_log (by positivity)
        have : (1 : Real) ≤ (V : Real) * k := by nlinarith
        nlinarith
      linarith)
    (Real.log_natCast_nonneg u)
    (by
      apply Real.log_le_log (by positivity)
      have : (u : Real) ≤ (x : Real) := by
        rw [← hy6]
        calc (u : Real) ≤ y ^ 2 := hu2
          _ ≤ y ^ 6 := by nlinarith [pow_pos (by linarith : (0 : Real) < y) 2,
              pow_le_pow_right₀ hy1 (by norm_num : 2 ≤ 6)]
      push_cast; linarith)
    (Real.log_natCast_nonneg _)
    (by
      apply Real.log_le_log (by positivity)
      have : (u : Real) ≤ (x : Real) := by
        rw [← hy6]
        calc (u : Real) ≤ y ^ 2 := hu2
          _ ≤ y ^ 6 := by nlinarith [pow_pos (by linarith : (0 : Real) < y) 2,
              pow_le_pow_right₀ hy1 (by norm_num : 2 ≤ 6)]
      push_cast; linarith)
    (by
      apply Real.log_nonneg
      have : (1 : Real) ≤ (V : Real) * k := by nlinarith
      nlinarith)
    (by
      apply Real.log_le_log (by positivity)
      have : (1 : Real) ≤ (V : Real) * k := by nlinarith
      nlinarith)
    (by
      have := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
      have h5 : Real.log 2 ≤ Real.log ((x : Real) * V * k) := by
        apply Real.log_le_log (by norm_num)
        have : (1 : Real) ≤ (V : Real) * k := by nlinarith
        nlinarith
      norm_num at this
      linarith)
  have e1 : (x : Real) = y ^ 6 := hy6.symm
  calc _ ≤ _ := key
    _ = _ := by ring

open Classical in
theorem P3_solution : ∃ K : ℝ, 0 < K ∧ ∀ x V k : ℕ, 2 ≤ x → 1 ≤ V → 1 ≤ k →
    ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ c => χ'.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ V,
            (Finset.range (x + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ' (n : ZMod c)‖) ≤
      K * Real.log ((x : ℝ) * V * k) ^ 5 *
        (x + (x : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k + (x : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 +
          (x : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ)) :=
  W6_twistedDavenport

open Classical in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1.H3 := P3_solution
