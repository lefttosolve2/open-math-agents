import OMAStatements.S_mo_324714
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_324714

open Polynomial
open scoped Pointwise

noncomputable section

private abbrev K := AlgebraicClosure ℚ
private abbrev L := LaurentPolynomial K
private abbrev F := FractionRing L

private def terms (p : L) : ℕ := p.coeff.support.card

private theorem terms_toLaurent (p : Polynomial K) : terms p.toLaurent = p.support.card := by
  rw [terms, LaurentPolynomial.support_coeff_toLaurent, Finset.card_map]

private theorem terms_mul_T (p : L) (m : ℤ) :
    terms (p * LaurentPolynomial.T m) = terms p := by
  rw [terms, LaurentPolynomial.T, AddMonoidAlgebra.support_coeff_mul_single _ _ (by simp),
    Finset.card_map]
  rfl

private theorem terms_add (p q : L) : terms (p + q) ≤ terms p + terms q := by
  exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

private theorem terms_mul (p q : L) : terms (p * q) ≤ terms p * terms q := by
  exact (Finset.card_le_card (AddMonoidAlgebra.support_coeff_mul_subset p q)).trans
    (Finset.card_image₂_le _ _ _)

private theorem nonunit_of_root {p : Polynomial K} {a : K} (ha : a ≠ 0)
    (hp : p.IsRoot a) : ¬ IsUnit p.toLaurent := by
  let f := LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 a ha)
  have hz : f p.toLaurent = 0 := by
    simpa [f, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id] using hp
  intro hu
  have hu' := hu.map f
  rw [hz] at hu'
  exact not_isUnit_zero hu'

private theorem nonzero_root {p : Polynomial K} (h₀ : p.eval 0 ≠ 0) (hd : 0 < p.natDegree) :
    ∃ a : K, a ≠ 0 ∧ p.IsRoot a := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (ne_of_gt (natDegree_pos_iff_degree_pos.mp hd))
  exact ⟨a, fun h => h₀ (by simpa [IsRoot, h] using ha), ha⟩

/-- A univariate irreducible Laurent polynomial over `K` has at most two terms. -/
private theorem irreducible_terms {y : L} (hy : Irreducible y) : terms y ≤ 2 := by
  classical
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow y
  have hp₀ : p ≠ 0 := by
    intro h
    exact (mul_ne_zero hy.ne_zero (LaurentPolynomial.isUnit_T (R := K) n).ne_zero)
      (by simpa [h] using hp.symm)
  let m := p.natTrailingDegree
  obtain ⟨q, hq⟩ : (X : Polynomial K) ^ m ∣ p :=
    X_pow_dvd_iff.mpr fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have hq₀ : q.eval 0 ≠ 0 := by
    have hc : p.coeff m ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hp₀
    rwa [hq, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero] at hc
  have hT : LaurentPolynomial.T (m : ℤ) * q.toLaurent = y * LaurentPolynomial.T n := by
    rw [← hp, hq, map_mul, toLaurent_X_pow]
  have hshift : q.toLaurent = y * LaurentPolynomial.T ((n : ℤ) - m) := by
    rw [LaurentPolynomial.T_sub, ← mul_assoc, ← hT, mul_comm (LaurentPolynomial.T _) q.toLaurent,
      mul_assoc, ← LaurentPolynomial.T_add]
    simp [LaurentPolynomial.T_zero]
  have hqi : Irreducible q.toLaurent := by
    rw [hshift]
    exact (irreducible_mul_isUnit (LaurentPolynomial.isUnit_T _)).mpr hy
  have hd : q.natDegree ≤ 1 := by
    by_contra! hd
    obtain ⟨a, ha, hr⟩ := nonzero_root hq₀ (by omega)
    obtain ⟨r, hrq⟩ := dvd_iff_isRoot.mpr hr
    have hr₀ : r.eval 0 ≠ 0 := by
      intro he
      apply hq₀
      simp [hrq, he]
    have hrne : r ≠ 0 := by
      intro he
      simp [he] at hr₀
    have hrd : 0 < r.natDegree := by
      rw [hrq, natDegree_mul (X_sub_C_ne_zero a) hrne, natDegree_X_sub_C] at hd
      omega
    have hu := hqi.isUnit_or_isUnit (by rw [hrq, map_mul] :
      q.toLaurent = (X - C a).toLaurent * r.toLaurent)
    obtain ⟨b, hb, hbr⟩ := nonzero_root hr₀ hrd
    exact hu.elim (nonunit_of_root ha (by simp [IsRoot])) (nonunit_of_root hb hbr)
  have hsub : q.support ⊆ Finset.range 2 := by
    intro i hi
    exact Finset.mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt (by omega))
  have hsize : terms y = q.support.card := by
    rw [← terms_toLaurent, hshift, terms_mul_T]
  rw [hsize]
  simpa using Finset.card_le_card hsub

/-- Substitution of two-term Laurent polynomials into a fixed polynomial gives a uniform term bound. -/
private theorem substitution_bound {ι : Type} (p : MvPolynomial ι K) :
    ∃ B : ℕ, ∀ s : ι → L, (∀ i, terms (s i) ≤ 2) →
      terms (MvPolynomial.aeval s p) ≤ B := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨1, fun s _ => ?_⟩
    rw [MvPolynomial.aeval_C, LaurentPolynomial.algebraMap_apply]
    simpa [terms, LaurentPolynomial.T_zero] using
      Finset.card_le_card (LaurentPolynomial.support_C_mul_T a 0)
  | add p q hp hq =>
    obtain ⟨bp, hp⟩ := hp
    obtain ⟨bq, hq⟩ := hq
    exact ⟨bp + bq, fun s hs => by
      rw [map_add]
      exact (terms_add _ _).trans (Nat.add_le_add (hp s hs) (hq s hs))⟩
  | mul_X p i hp =>
    obtain ⟨b, hb⟩ := hp
    exact ⟨b * 2, fun s hs => by
      rw [map_mul, MvPolynomial.aeval_X]
      exact (terms_mul _ _).trans (Nat.mul_le_mul (hb s hs) (hs i))⟩

/-- In characteristic zero a nonzero polynomial has more terms than its multiplicity at `1`.
The operator `X D - natDegree(p)` removes the leading term and loses at most one order of vanishing. -/
private theorem rootMultiplicity_lt_terms (p : Polynomial K) (hp : p ≠ 0) :
    p.rootMultiplicity 1 < p.support.card := by
  classical
  induction hc : p.support.card using Nat.strong_induction_on generalizing p with
  | h count ih =>
    by_cases hsmall : p.support.card ≤ 1
    · have he : p.eval 1 ≠ 0 := by
        conv_lhs => rw [← C_mul_X_pow_eq_self hsmall]
        simpa using leadingCoeff_ne_zero.mpr hp
      have hpos : 0 < p.support.card := Finset.card_pos.mpr (nonempty_support_iff.mpr hp)
      simpa [rootMultiplicity_eq_zero he, ← hc] using hpos
    · let q := X * p.derivative - C (p.natDegree : K) * p
      have hqcoeff (i : ℕ) : q.coeff i = ((i : K) - p.natDegree) * p.coeff i := by
        cases i with
        | zero => simp [q]
        | succ j =>
            simp [q, coeff_X_mul, coeff_derivative, Nat.cast_succ]
            ring
      have hqs : q.support = p.support.erase p.natDegree := by
        ext i
        simp [mem_support_iff, hqcoeff, sub_eq_zero, and_comm]
      have hqc : q.support.card = p.support.card - 1 := by
        rw [hqs, Finset.card_erase_of_mem (natDegree_mem_support_of_nonzero hp)]
      have hq : q ≠ 0 := by
        intro hz
        simp [hz] at hqc
        omega
      have hqd : (X - C (1 : K)) ^ (p.rootMultiplicity 1 - 1) ∣ q := by
        apply dvd_sub
        · exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd
            (p.pow_rootMultiplicity_dvd 1)) X
        · exact dvd_mul_of_dvd_right
            ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (p.pow_rootMultiplicity_dvd 1)) _
      have hm := (le_rootMultiplicity_iff hq).mpr hqd
      have hi := ih q.support.card (by omega) q hq rfl
      omega

private def laurentEquiv : LaurentRing K 1 ≃ₐ[K] L :=
  AddMonoidAlgebra.domCongr K K (Finsupp.uniqueAddEquiv (0 : Fin 1))

private def fieldEquiv : RationalField K 1 ≃ₐ[K] F :=
  IsFractionRing.algEquivOfAlgEquiv laurentEquiv

private instance : CharZero F :=
  (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance

private def incl : L →ₐ[K] F := IsScalarTower.toAlgHom K L F

private def polyIncl : Polynomial K →ₐ[K] F := incl.comp Polynomial.toLaurentAlg

private theorem incl_injective : Function.Injective (incl : L → F) :=
  IsFractionRing.injective L F

private theorem polyIncl_injective : Function.Injective (polyIncl : Polynomial K → F) :=
  incl_injective.comp Polynomial.toLaurent_injective

private theorem incl_ne_zero {p : L} (hp : p ≠ 0) : incl p ≠ 0 := by
  simpa only [map_zero] using incl_injective.ne hp

private theorem polyIncl_ne_zero {p : Polynomial K} (hp : p ≠ 0) : polyIncl p ≠ 0 := by
  simpa only [map_zero] using polyIncl_injective.ne hp

private theorem fieldEquiv_incl (y : LaurentRing K 1) :
    fieldEquiv (algebraMap (LaurentRing K 1) (RationalField K 1) y) = incl (laurentEquiv y) := by
  exact IsFractionRing.algEquivOfAlgEquiv_algebraMap laurentEquiv y

private theorem fieldEquiv_coordinate (i : Fin 1) : fieldEquiv (coordinate i) = polyIncl X := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [coordinate, fieldEquiv_incl, polyIncl, AlgHom.comp_apply, Polynomial.coe_toLaurentAlg,
    Polynomial.toLaurent_X]
  congr 1
  simp only [laurentEquiv, AddMonoidAlgebra.domCongr_single, Finsupp.uniqueAddEquiv_apply,
    Finsupp.single_eq_same, LaurentPolynomial.T]

private def polyEquiv : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K :=
  MvPolynomial.uniqueAlgEquiv K (Fin 1)

private theorem aeval_coordinate (p : MvPolynomial (Fin 1) K) :
    fieldEquiv (MvPolynomial.aeval coordinate p) = polyIncl (polyEquiv p) := by
  change (fieldEquiv.toAlgHom.comp (MvPolynomial.aeval coordinate)) p =
    (polyIncl.comp polyEquiv.toAlgHom) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simpa [polyEquiv, MvPolynomial.uniqueAlgEquiv_apply] using fieldEquiv_coordinate i

private theorem eval_polyEquiv (a : Fin 1 → K) (p : MvPolynomial (Fin 1) K) :
    MvPolynomial.eval a p = (polyEquiv p).eval (a 0) := by
  simpa [polyEquiv, Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
    (MvPolynomial.eval₂_uniqueAlgEquiv (f := p) (φ := RingHom.id K) (a := a)).symm

private theorem regularAt_iff (f : RationalField K 1) (a : Fin 1 → K) :
    RegularAt f a ↔ ∃ p q : Polynomial K, q.eval (a 0) ≠ 0 ∧
      fieldEquiv f = polyIncl p / polyIncl q := by
  constructor
  · rintro ⟨p, q, hq, rfl⟩
    exact ⟨polyEquiv p, polyEquiv q, by rwa [eval_polyEquiv] at hq,
      by simp [map_div₀, aeval_coordinate]⟩
  · rintro ⟨p, q, hq, hf⟩
    refine ⟨polyEquiv.symm p, polyEquiv.symm q, by simpa [eval_polyEquiv], ?_⟩
    apply fieldEquiv.injective
    simpa [map_div₀, aeval_coordinate] using hf

private def V : Polynomial K := C 2 * (X - C 1)
private def A (d : ℕ) : Polynomial K := C 2 * X ^ d
private def D (d : ℕ) : Polynomial K := A d - V ^ d

private theorem D_at_one {d : ℕ} (hd : 0 < d) : (D d).eval 1 = 2 := by
  simp [D, A, V, zero_pow hd.ne']

private theorem D_ne_zero {d : ℕ} (hd : 0 < d) : D d ≠ 0 := by
  intro h
  have he := D_at_one hd
  rw [h, eval_zero] at he
  norm_num at he

private def value (d : ℕ) : F := polyIncl (A d) / polyIncl (D d)

private def orbit (k : ℕ) : RationalField K 1 := fieldEquiv.symm (value (2 ^ k))

private theorem fieldEquiv_orbit (k : ℕ) : fieldEquiv (orbit k) = value (2 ^ k) :=
  fieldEquiv.apply_symm_apply _

private theorem at_start : value 1 = polyIncl X := by
  have hd : D 1 = C 2 := by simp only [D, V, A, pow_one, map_one]; ring
  simp only [value, hd, A, pow_one, map_mul]
  have ht : polyIncl (C 2) ≠ 0 := polyIncl_ne_zero (by simp)
  field_simp

private theorem step {d : ℕ} (hd : 0 < d) :
    let z := value d
    z ^ 2 - 2 * (z - 1) ^ 2 ≠ 0 ∧ value (d * 2) = z ^ 2 / (z ^ 2 - 2 * (z - 1) ^ 2) := by
  let a := polyIncl X ^ d
  let b := polyIncl V ^ d
  have htwo : polyIncl (C 2) = (2 : F) := by simp only [map_ofNat]
  have hA : polyIncl (A d) = 2 * a := by simp only [A, a, map_mul, htwo, map_pow]
  have hA' : polyIncl (A (d * 2)) = 2 * a ^ 2 := by
    simp only [A, a, map_mul, htwo, map_pow, pow_mul]
  have hD : polyIncl (D d) = 2 * a - b := by simp [D, hA, b]
  have hD' : polyIncl (D (d * 2)) = 2 * a ^ 2 - b ^ 2 := by simp [D, hA', b, pow_mul]
  have hn : 2 * a - b ≠ 0 := hD ▸ polyIncl_ne_zero (D_ne_zero hd)
  have hn' : 2 * a ^ 2 - b ^ 2 ≠ 0 := hD' ▸ polyIncl_ne_zero (D_ne_zero (by omega))
  simp only [value, hA, hA', hD, hD']
  have he : (2 * a / (2 * a - b)) ^ 2 - 2 * (2 * a / (2 * a - b) - 1) ^ 2 =
      2 * (2 * a ^ 2 - b ^ 2) / (2 * a - b) ^ 2 := by
    field_simp
    ring
  rw [he]
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) hn') (pow_ne_zero _ hn), ?_⟩
  field_simp

private theorem recurrence : IsRecurrence (MvPolynomial.X (0 : Fin 1) ^ 2)
    (MvPolynomial.X (0 : Fin 1) ^ 2 - 2 * (MvPolynomial.X 0 - 1) ^ 2) orbit := by
  constructor
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply fieldEquiv.injective
    simpa [fieldEquiv_orbit, fieldEquiv_coordinate] using at_start
  · intro k
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, MvPolynomial.aeval_X,
      Fin.val_zero, Nat.add_zero]
    have hs := step (d := 2 ^ k) (by positivity)
    have hi : 1 + k = k + 1 := Nat.add_comm _ _
    constructor
    · intro h
      apply hs.1
      simpa [fieldEquiv_orbit, map_ofNat] using congrArg fieldEquiv h
    · apply fieldEquiv.injective
      simpa [fieldEquiv_orbit, hi, pow_succ, map_div₀, map_ofNat] using hs.2

private theorem confinement : HasConfinement orbit := by
  intro a h
  have he : (D 2).eval (a 0) = 0 := by
    by_contra hn
    exact h ((regularAt_iff _ _).mpr ⟨A 2, D 2, hn, by simp [fieldEquiv_orbit, value]⟩)
  let t := a 0
  change (D 2).eval t = 0 at he
  have he' : (2 * (t - 1)) ^ 2 = 2 * t ^ 2 := by
    exact eq_of_sub_eq_zero (by simpa [D, A, V] using he) |>.symm
  have ht : t ≠ 0 := by
    intro h₀
    norm_num [h₀] at he'
  have hf : (D 4).eval t ≠ 0 := by
    simp only [D, A, V, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    have hh : (2 * (t - 1)) ^ 4 = (2 * t ^ 2) ^ 2 := by
      convert congrArg (fun z : K => z ^ 2) he' using 1; ring
    rw [hh]
    have hh' : 2 * t ^ 4 - (2 * t ^ 2) ^ 2 = -2 * t ^ 4 := by ring
    rw [hh']
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  exact ⟨1, by omega, (regularAt_iff _ _).mpr
    ⟨A 4, D 4, hf, by simp [fieldEquiv_orbit, value]⟩⟩

private theorem has_pole : ∃ a : Fin 1 → K, ¬ RegularAt (orbit 1) a := by
  have hD : D 2 = C (-2) * X ^ 2 + C 8 * X - C 4 := by
    simp only [D, A, V, map_ofNat, map_neg, map_one]
    ring
  have hc : (D 2).coeff 2 ≠ 0 := by
    rw [hD, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hd : 0 < (D 2).natDegree := (by omega : 0 < 2).trans_le (le_natDegree_of_ne_zero hc)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (D 2)
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp hd))
  change (D 2).eval a = 0 at ha
  have ha' : a ≠ 0 := by
    intro h
    norm_num [hD, h] at ha
  refine ⟨fun _ => a, ?_⟩
  intro hr
  obtain ⟨p, q, hq, he⟩ := (regularAt_iff _ _).mp hr
  have hh : polyIncl (A 2) / polyIncl (D 2) = polyIncl p / polyIncl q := by
    simpa [fieldEquiv_orbit, value] using he
  have hq₀ : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hcross : A 2 * q = p * D 2 := polyIncl_injective (by
    simpa only [map_mul] using (div_eq_div_iff
      (polyIncl_ne_zero (D_ne_zero (by omega))) (polyIncl_ne_zero hq₀)).mp hh)
  have hz : (A 2).eval a * q.eval a = 0 := by
    simpa [ha] using congrArg (Polynomial.eval a) hcross
  exact (mul_ne_zero (by simp [A, ha']) hq) hz

private theorem value_term_bound {d : ℕ} (hd : 0 < d) (p q : L) (hq : q ≠ 0)
    (he : value d = incl p / incl q) : d < terms (p - q) := by
  have hD := D_ne_zero hd
  have hcross : (A d).toLaurent * q = p * (D d).toLaurent := incl_injective (by
    simpa only [value, map_mul, polyIncl, AlgHom.comp_apply, Polynomial.coe_toLaurentAlg] using
      (div_eq_div_iff (polyIncl_ne_zero hD) (incl_ne_zero hq)).mp he)
  have hdiff : (D d).toLaurent * (p - q) = (V ^ d).toLaurent * q := by
    calc
      _ = p * (D d).toLaurent - q * (D d).toLaurent := by ring
      _ = _ := by
        rw [← hcross, D, map_sub]
        ring
  have hV : V ≠ 0 := mul_ne_zero (by simp) (X_sub_C_ne_zero 1)
  have hpq : p - q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdiff
    exact (mul_ne_zero (Polynomial.toLaurent_ne_zero.mpr (pow_ne_zero _ hV)) hq) hdiff.symm
  obtain ⟨m, a, ha⟩ := LaurentPolynomial.exists_T_pow (p - q)
  obtain ⟨n, b, hb⟩ := LaurentPolynomial.exists_T_pow q
  have ha₀ : a ≠ 0 := by
    intro hz
    exact (mul_ne_zero hpq (LaurentPolynomial.isUnit_T (R := K) m).ne_zero)
      (by simpa [hz] using ha.symm)
  have hs : a.support.card = terms (p - q) := by
    rw [← terms_toLaurent, ha, terms_mul_T]
  have hpoly : D d * a * X ^ n = V ^ d * b * X ^ m := by
    apply Polynomial.toLaurent_injective
    simp only [map_mul, Polynomial.toLaurent_X_pow, ha, hb]
    calc
      _ = (D d).toLaurent * (p - q) *
          (LaurentPolynomial.T (m : ℤ) * LaurentPolynomial.T (n : ℤ)) := by ring
      _ = _ := by rw [hdiff]; ring
  have hdiv : (X - C (1 : K)) ^ d ∣ D d * a * X ^ n := by
    rw [hpoly, V, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hX : (X : Polynomial K) ^ n ≠ 0 := pow_ne_zero _ X_ne_zero
  have hprod : D d * a * X ^ n ≠ 0 := mul_ne_zero (mul_ne_zero hD ha₀) hX
  have hm := (le_rootMultiplicity_iff hprod).mpr hdiv
  have hD₁ : (D d).eval 1 ≠ 0 := by rw [D_at_one hd]; norm_num
  rw [rootMultiplicity_mul hprod, rootMultiplicity_mul (mul_ne_zero hD ha₀),
    rootMultiplicity_eq_zero hD₁,
    rootMultiplicity_eq_zero (show ((X : Polynomial K) ^ n).eval 1 ≠ 0 by simp),
    zero_add, add_zero] at hm
  rw [← hs]
  exact hm.trans_lt (rootMultiplicity_lt_terms a ha₀)

private theorem no_laurentification : ¬ HasLaurentification orbit := by
  rintro ⟨ell, N, p, q, y, _, hy, _, h⟩
  obtain ⟨B, hB⟩ := substitution_bound (p - q)
  let k := max N B
  have hk : N ≤ k := le_max_left _ _
  let s : Fin ell → L := fun j => laurentEquiv (y (k * ell + j))
  have hs : ∀ i, terms (s i) ≤ 2 := fun i => irreducible_terms <|
    (MulEquiv.irreducible_iff laurentEquiv.toRingEquiv.toMulEquiv).mpr (hy _)
  have hsub (r : MvPolynomial (Fin ell) K) :
      fieldEquiv (MvPolynomial.aeval (fun j : Fin ell =>
        algebraMap (LaurentRing K 1) (RationalField K 1) (y (k * ell + j))) r) =
      incl (MvPolynomial.aeval s r) := by
    change (fieldEquiv.toAlgHom.comp (MvPolynomial.aeval _)) r =
      (incl.comp (MvPolynomial.aeval s)) r
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact fieldEquiv_incl _
  obtain ⟨hq, he⟩ := h k hk
  have hq₀ : MvPolynomial.aeval s q ≠ 0 := by
    intro hz
    apply hq
    apply fieldEquiv.injective
    rw [hsub, hz, map_zero, map_zero]
  have heq : value (2 ^ (1 + k)) = incl (MvPolynomial.aeval s p) /
      incl (MvPolynomial.aeval s q) := by
    simpa only [fieldEquiv_orbit, hsub, map_div₀] using congrArg fieldEquiv he
  have hl := value_term_bound (d := 2 ^ (1 + k)) (by positivity) _ _ hq₀ heq
  have hbound := hB s hs
  rw [map_sub] at hbound
  have hpow : k ≤ 2 ^ (1 + k) := by
    have hlt : 1 + k < 2 ^ (1 + k) := Nat.lt_pow_self (by omega)
    omega
  exact (not_lt_of_ge ((le_max_right N B).trans hpow)) (hl.trans_le hbound)

end

end OMA.S_mo_324714

open OMA.S_mo_324714 in
theorem OMA.solution : type_of% @OMA.S_mo_324714.main := by
  exact ⟨K, inferInstance, inferInstance, 1, by omega, _, _, orbit, recurrence, confinement,
    no_laurentification⟩
