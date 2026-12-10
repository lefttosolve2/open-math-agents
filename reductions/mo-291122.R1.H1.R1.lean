import OMAReductions.R_mo_291122_R1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
The odd-rank irreducible family is empty. In rank two a Gram-preserving matrix of
unit determinant other than either scalar matrix has negative discriminant,
so its trace is -1, 0, or 1. Negation converts trace -1 to trace 1.
A shortest vector and its image form a basis, since rounding in their
real span would otherwise give a strictly shorter nonzero vector.
The resulting integer generating pair has equal squared norms and a
prescribed inner product. Fixing every coordinate of the second vector
except two leaves a line-circle intersection of at most two points.
Counting the coordinate boxes gives the rank-two bound.

In odd rank the determinant identity forces eigenvalue 1. An irreducible
minimal polynomial with that root forces the identity. The remaining
hypotheses separate the rank-four counts by cyclotomic degree and retain
the original count in the larger even ranks.
Source: https://mathoverflow.net/questions/291122/subgroups-of-mathbbzn-with-rotational-symmetries
-/

-- Credit: @marksbuild

namespace OMA.BinaryLatticeShortestBasis

private theorem near_integer (x : ℚ) : ∃ k : ℤ, |x - k| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [Int.floor_le (x + 1 / 2)]
  · linarith [Int.lt_floor_add_one (x + 1 / 2)]

private theorem square_bound {x : ℚ} (h : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  obtain ⟨lo, hi⟩ := abs_le.mp h
  nlinarith [mul_nonneg (by linarith : 0 ≤ (1 : ℚ) / 2 - x) (by linarith : 0 ≤ 1 / 2 + x)]

open Matrix

/-- A binary integral form admitting a special-linear isometry of trace zero
or one has a unimodular basis with equal diagonal entries. The doubled
cross entry is the trace times that common diagonal entry. -/
theorem normal_basis (G U : Matrix (Fin 2) (Fin 2) ℤ)
    (symmetric : G 1 0 = G 0 1) (positive : 0 < G 0 0) (gramDet : 0 < G.det)
    (unitDet : U.det = 1) (preserves : U.transpose * G * U = G)
    (traceCases : U.trace = 0 ∨ U.trace = 1) :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℤ) (s : ℤ), IsUnit W.det ∧ 0 < s ∧
      (W.transpose * G * W) 0 0 = s ∧ (W.transpose * G * W) 1 1 = s ∧
      2 * (W.transpose * G * W) 0 1 = U.trace * s := by
  classical
  let qform {R : Type} [CommRing R] (a b c : R) (u : R × R) : R :=
    a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2

  let pairing {R : Type} [CommRing R] (a b c : R) (u v : R × R) : R :=
    a * u.1 * v.1 + b * (u.1 * v.2 + u.2 * v.1) + c * u.2 * v.2

  let determinant {R : Type} [CommRing R] (v w : R × R) : R :=
    v.1 * w.2 - v.2 * w.1
  have shortest_pair_basis (a b c : ℤ) (v w : ℤ × ℤ)
      (positive : 0 < qform a b c v) (equal : qform a b c w = qform a b c v)
      (angle : |2 * pairing a b c v w| ≤ qform a b c v)
      (shortest : ∀ u : ℤ × ℤ, u ≠ (0, 0) → qform a b c v ≤ qform a b c u) :
      IsUnit (determinant v w) := by
    let d := determinant v w
    let s := qform a b c v
    let h := pairing a b c v w
    have dNe : d ≠ 0 := by
      intro zero
      have identity : qform a b c v * qform a b c w - h ^ 2 = (a * c - b ^ 2) * d ^ 2 := by
        dsimp [h, d, qform, pairing, determinant]
        ring
      rw [zero, zero_pow (by decide : 2 ≠ 0), mul_zero, equal] at identity
      have strip : -(2 * h) ≤ s ∧ 2 * h ≤ s := by
        rcases abs_le.mp angle with ⟨lo, hi⟩
        exact ⟨by linarith, hi⟩
      have hp : 0 < s := positive
      have prod := mul_nonneg (show 0 ≤ s - 2 * h by omega) (show 0 ≤ s + 2 * h by omega)
      change s * s - h ^ 2 = 0 at identity
      nlinarith [sq_pos_of_pos hp]
    have spans (u : ℤ × ℤ) : ∃ m n : ℤ, m * v.1 + n * w.1 = u.1 ∧ m * v.2 + n * w.2 = u.2 := by
      let vr : ℚ × ℚ := (v.1, v.2)
      let wr : ℚ × ℚ := (w.1, w.2)
      let ur : ℚ × ℚ := (u.1, u.2)
      have castDet : determinant vr wr = (d : ℚ) := by simp [d, vr, wr, determinant]
      have castDNe : (d : ℚ) ≠ 0 := by exact_mod_cast dNe
      let r : ℚ := determinant ur wr / d
      let t : ℚ := determinant vr ur / d
      have first : r * vr.1 + t * wr.1 = ur.1 := by
        dsimp [r, t]
        field_simp [castDNe]
        simp only [← castDet, determinant]
        ring
      have second : r * vr.2 + t * wr.2 = ur.2 := by
        dsimp [r, t]
        field_simp [castDNe]
        simp only [← castDet, determinant]
        ring
      obtain ⟨m, hm⟩ := near_integer r
      obtain ⟨n, hn⟩ := near_integer t
      let x := r - (m : ℚ)
      let y := t - (n : ℚ)
      let rem : ℤ × ℤ := (u.1 - (m * v.1 + n * w.1), u.2 - (m * v.2 + n * w.2))
      let remr : ℚ × ℚ := (rem.1, rem.2)
      have remFirst : remr.1 = x * vr.1 + y * wr.1 := by
        dsimp [remr, rem, x, y, vr, wr, ur] at first ⊢
        push_cast
        linear_combination -first
      have remSecond : remr.2 = x * vr.2 + y * wr.2 := by
        dsimp [remr, rem, x, y, vr, wr, ur] at second ⊢
        push_cast
        linear_combination -second
      have normV : qform (a : ℚ) b c vr = (s : ℚ) := by simp [qform, vr, s]
      have normW : qform (a : ℚ) b c wr = (s : ℚ) := by
        have norm : qform (a : ℚ) b c wr = (qform (R := ℤ) a b c w : ℚ) := by simp [qform, wr]
        rw [norm, equal]
      have cross : pairing (a : ℚ) b c vr wr = (h : ℚ) := by simp [pairing, vr, wr, h]
      have remCast : qform (a : ℚ) b c remr = (qform (R := ℤ) a b c rem : ℚ) := by simp [qform, remr]
      have normR : (qform (R := ℤ) a b c rem : ℚ) = x ^ 2 * s + y ^ 2 * s + x * y * (2 * h) := by
        calc
          _ = qform (a : ℚ) b c remr := remCast.symm
          _ = x ^ 2 * qform (a : ℚ) b c vr + y ^ 2 * qform (a : ℚ) b c wr +
              x * y * (2 * pairing (a : ℚ) b c vr wr) := by
            simp only [qform, pairing, remFirst, remSecond]
            ring
          _ = _ := by rw [normV, normW, cross]
      have positiveQ : (0 : ℚ) < s := by exact_mod_cast positive
      have hXY : |x * y| ≤ (1 : ℚ) / 4 := by
        rw [abs_mul]
        calc
          |x| * |y| ≤ (1 / 2 : ℚ) * (1 / 2) := mul_le_mul hm hn (abs_nonneg _) (by norm_num)
          _ = _ := by norm_num
      have hAngle : |(2 : ℚ) * h| ≤ s := by exact_mod_cast angle
      have crossBound : x * y * (2 * (h : ℚ)) ≤ s / 4 := by
        calc
          x * y * (2 * (h : ℚ)) ≤ |x * y * (2 * (h : ℚ))| := le_abs_self _
          _ = |x * y| * |(2 : ℚ) * h| := abs_mul _ _
          _ ≤ (1 / 4 : ℚ) * s := mul_le_mul hXY hAngle (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      have aBound := mul_le_mul_of_nonneg_right (square_bound (x := x) hm) positiveQ.le
      have bBound := mul_le_mul_of_nonneg_right (square_bound (x := y) hn) positiveQ.le
      have strict : (qform (R := ℤ) a b c rem : ℚ) < s := by linarith
      have zero : rem = (0, 0) := by
        by_contra! nonzero
        have lower : (s : ℚ) ≤ (qform (R := ℤ) a b c rem : ℚ) := by exact_mod_cast shortest rem nonzero
        exact (not_le_of_gt strict) lower
      have z0 := congrArg Prod.fst zero
      have z1 := congrArg Prod.snd zero
      refine ⟨m, n, ?_, ?_⟩
      · change u.1 - (m * v.1 + n * w.1) = 0 at z0
        omega
      · change u.2 - (m * v.2 + n * w.2) = 0 at z1
        omega
    obtain ⟨m, n, h₁, h₂⟩ := spans (1, 0)
    obtain ⟨k, l, h₃, h₄⟩ := spans (0, 1)
    apply isUnit_iff_dvd_one.mpr
    refine ⟨m * l - n * k, ?_⟩
    symm
    calc
      determinant v w * (m * l - n * k) =
          (m * v.1 + n * w.1) * (k * v.2 + l * w.2) - (k * v.1 + l * w.1) * (m * v.2 + n * w.2) := by
        simp [determinant]
        ring
      _ = 1 := by rw [h₁, h₂, h₃, h₄]; norm_num
  have form_positive {a b c : ℤ} (ha : 0 < a) (det : 0 < a * c - b ^ 2)
      {u : ℤ × ℤ} (nonzero : u ≠ (0, 0)) : 0 < qform a b c u := by
    have square : a * qform a b c u = (a * u.1 + b * u.2) ^ 2 + (a * c - b ^ 2) * u.2 ^ 2 := by
      simp only [qform]
      ring
    have positive : 0 < a * qform a b c u := by
      rw [square]
      by_cases zero : u.2 = 0
      · have h : u.1 ≠ 0 := by
          intro first
          apply nonzero
          exact Prod.ext first zero
        simpa [zero] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' h)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos det (sq_pos_of_ne_zero zero))
    exact pos_of_mul_pos_right positive ha.le
  let a := G 0 0
  let b := G 0 1
  let c := G 1 1
  have positiveForm (u : ℤ × ℤ) (hu : u ≠ (0, 0)) : 0 < qform a b c u := by
    apply form_positive positive _ hu
    simpa [Matrix.det_fin_two, symmetric, pow_two, a, b, c] using gramDet
  let length (k : ℕ) := ∃ u : ℤ × ℤ, u ≠ (0, 0) ∧ qform a b c u = (k : ℤ)
  have finiteLength : ∃ k : ℕ, length k := by
    have nonzero : ((1, 0) : ℤ × ℤ) ≠ (0, 0) := by decide
    exact ⟨(qform a b c (1, 0)).toNat, (1, 0), nonzero, (Int.toNat_of_nonneg (positiveForm _ nonzero).le).symm⟩
  obtain ⟨v, vNonzero, lengthV⟩ := Nat.find_spec finiteLength
  have shortest (u : ℤ × ℤ) (hu : u ≠ (0, 0)) : qform a b c v ≤ qform a b c u := by
    have eq : ((qform a b c u).toNat : ℤ) = qform a b c u := Int.toNat_of_nonneg (positiveForm _ hu).le
    have bound := Nat.find_min' finiteLength (show length (qform a b c u).toNat from ⟨u, hu, eq.symm⟩)
    rw [lengthV, ← eq]
    exact_mod_cast bound
  let w : ℤ × ℤ := (U 0 0 * v.1 + U 0 1 * v.2, U 1 0 * v.1 + U 1 1 * v.2)
  have entry (V : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
      (V.transpose * G * V) i j = pairing a b c (V 0 i, V 1 i) (V 0 j, V 1 j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, pairing,
      symmetric, a, b, c]
    ring
  have e00 := (entry U 0 0).symm.trans (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) preserves)
  have e01 := (entry U 0 1).symm.trans (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) preserves)
  have e11 := (entry U 1 1).symm.trans (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) preserves)
  have equalLength : qform a b c w = qform a b c v := by
    simp only [pairing, a, b, c] at e00 e01 e11
    simp only [qform, w, a, b, c]
    linear_combination v.1 ^ 2 * e00 + 2 * v.1 * v.2 * e01 + v.2 ^ 2 * e11
  have inverse : U * adjugate U = 1 := by rw [Matrix.mul_adjugate, unitDet, one_smul]
  have skew : U.transpose * G = G * adjugate U := by
    calc
      _ = (U.transpose * G) * (U * adjugate U) := by rw [inverse, mul_one]
      _ = ((U.transpose * G) * U) * adjugate U := by simp only [mul_assoc]
      _ = _ := by rw [preserves]
  have rel00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) skew
  have rel01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) skew
  have rel11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) skew
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, symmetric] at rel00 rel01 rel11
  have cross : 2 * pairing a b c v w = U.trace * qform a b c v := by
    simp only [pairing, qform, w, Matrix.trace_fin_two, a, b, c]
    linear_combination v.1 ^ 2 * rel00 + 2 * v.1 * v.2 * rel01 + v.2 ^ 2 * rel11
  have angle : |2 * pairing a b c v w| ≤ qform a b c v := by
    rw [cross]
    rcases traceCases with h | h
    · simpa [h] using (positiveForm v vNonzero).le
    · simp [h, abs_of_pos (positiveForm v vNonzero)]
  have isBasis := shortest_pair_basis a b c v w (positiveForm v vNonzero) equalLength angle shortest
  let W : Matrix (Fin 2) (Fin 2) ℤ := !![v.1, w.1; v.2, w.2]
  refine ⟨W, qform a b c v, ?_, positiveForm v vNonzero, ?_, ?_, ?_⟩
  · simpa [W, Matrix.det_fin_two, determinant, mul_comm w.1 v.2] using isBasis
  · rw [entry]
    simp [W, pairing, qform]
    ring
  · rw [entry, ← equalLength]
    simp [W, pairing, qform]
    ring
  · simpa [entry, W] using cross


end OMA.BinaryLatticeShortestBasis
namespace OMA.LatticeRankTwoCount

open Matrix OMA.S_mo_291122
open scoped BigOperators

private theorem column_lattice_mul_le {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ)
    (W : Matrix (Fin 2) (Fin 2) ℤ) : columnLattice (B * W) ≤ columnLattice B := by
  apply (AddSubgroup.closure_le (columnLattice B)).mpr
  intro x member
  obtain ⟨j, rfl⟩ := member
  have col (i : Fin 2) : (fun r : Fin n => B r i) ∈ columnLattice B :=
    AddSubgroup.subset_closure ⟨i, rfl⟩
  have combined := (columnLattice B).add_mem ((columnLattice B).zsmul_mem (col 0) (W 0 j))
    ((columnLattice B).zsmul_mem (col 1) (W 1 j))
  have vectorEq : (fun r : Fin n => (B * W) r j) =
      W 0 j • (fun r : Fin n => B r 0) + W 1 j • (fun r : Fin n => B r 1) := by
    funext r
    simp [Matrix.mul_apply, Fin.sum_univ_two, zsmul_eq_mul, mul_comm]
  change (fun r : Fin n => (B * W) r j) ∈ columnLattice B
  rw [vectorEq]
  exact combined

private theorem column_lattice_change {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ)
    {W : Matrix (Fin 2) (Fin 2) ℤ} (h : IsUnit W.det) : columnLattice (B * W) = columnLattice B := by
  refine le_antisymm (column_lattice_mul_le B W) ?_
  simpa only [Matrix.mul_nonsing_inv_cancel_right W B h] using column_lattice_mul_le (B * W) W⁻¹

private theorem gram_change {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ)
    (W : Matrix (Fin 2) (Fin 2) ℤ) : gram (B * W) = W.transpose * gram B * W := by
  simp only [gram, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem gram_det_change {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ)
    {W : Matrix (Fin 2) (Fin 2) ℤ} (h : IsUnit W.det) : (gram (B * W)).det = (gram B).det := by
  rw [gram_change, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases Int.isUnit_eq_one_or h with hu | hu <;> simp [hu]

private theorem gram_symmetric {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ) : gram B 1 0 = gram B 0 1 := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem gram_positive {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ) (h : 0 < (gram B).det) :
    0 < gram B 0 0 := by
  have nonneg : 0 ≤ gram B 0 0 := by
    simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (B i 0)
  rcases eq_or_lt_of_le nonneg with zero | hp
  · rw [Matrix.det_fin_two, gram_symmetric B, ← zero, zero_mul] at h
    nlinarith [mul_self_nonneg (gram B 0 1)]
  · exact hp

/-- A rank-two lattice admitting the specified rotation has a generating
pair of equal norms. Its dot product is determined by the trace. -/
theorem normal_lattice {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ)
    (positive : 0 < (gram B).det) (unitDet : U.det = 1)
    (preserves : U.transpose * gram B * U = gram B) (traceCases : U.trace = 0 ∨ U.trace = 1) :
    ∃ B' : Matrix (Fin n) (Fin 2) ℤ, columnLattice B' = columnLattice B ∧
      (gram B').det = (gram B).det ∧
      gram B' 0 0 = gram B' 1 1 ∧ 2 * gram B' 0 1 = U.trace * gram B' 0 0 := by
  obtain ⟨W, s, hW, _, eq₀, eq₁, inner⟩ := OMA.BinaryLatticeShortestBasis.normal_basis
    (gram B) U (gram_symmetric B) (gram_positive B positive) positive unitDet preserves traceCases
  refine ⟨B * W, column_lattice_change B hW, gram_det_change B hW, ?_, ?_⟩
  · rw [gram_change, eq₀, eq₁]
  · rwa [gram_change, eq₀]


end OMA.LatticeRankTwoCount

namespace OMA.BinaryLatticeCounting

open scoped BigOperators

/-- With one nonzero coefficient, an integral line meets a circle in at most two points. -/
private theorem at_most_two {β : Type*} (S : Finset β) (x y : β → ℤ)
    (inj : Set.InjOn (fun b => (x b, y b)) (↑S : Set β))
    {a b k q : ℤ} (ha : a ≠ 0)
    (linear : ∀ z ∈ S, a * x z + b * y z = k)
    (circle : ∀ z ∈ S, x z ^ 2 + y z ^ 2 = q) : S.card ≤ 2 := by
  classical
  have doubled (u v : β) (hu : u ∈ S) (hv : v ∈ S) (hy : y u = y v) : u = v := by
    have rel : a * (x u - x v) = 0 := by
      have left := linear u hu
      have right := linear v hv
      rw [hy] at left
      linear_combination left - right
    have hx : x u = x v := sub_eq_zero.mp ((mul_eq_zero.mp rel).resolve_left ha)
    exact inj hu hv (Prod.ext hx hy)
  have constrained (u : β) (hu : u ∈ S) :
      (a ^ 2 + b ^ 2) * y u ^ 2 - 2 * k * b * y u + k ^ 2 = a ^ 2 * q := by
    have line : a * x u = k - b * y u := by linarith [linear u hu]
    calc
      _ = (k - b * y u) ^ 2 + a ^ 2 * y u ^ 2 := by ring
      _ = (a * x u) ^ 2 + a ^ 2 * y u ^ 2 := by rw [← line]
      _ = _ := by linear_combination a ^ 2 * circle u hu
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  by_cases single : ∀ u ∈ S, u = z
  · have hs : S ⊆ {z, z} := fun u hu => by simp [single u hu]
    exact (Finset.card_le_card hs).trans Finset.card_le_two
  push Not at single
  obtain ⟨other, ho, distinct⟩ := single
  have roots (u : β) (hu : u ∈ S) (diff : u ≠ z) :
      (a ^ 2 + b ^ 2) * (y u + y z) - 2 * k * b = 0 := by
    have factor : (y u - y z) * ((a ^ 2 + b ^ 2) * (y u + y z) - 2 * k * b) = 0 := by
      linear_combination constrained u hu - constrained z hz
    exact (mul_eq_zero.mp factor).resolve_left (fun h => diff (doubled u z hu hz (sub_eq_zero.mp h)))
  have hs : S ⊆ {z, other} := by
    intro u hu
    by_cases h : u = z
    · simp [h]
    · have eq : (a ^ 2 + b ^ 2) * (y u - y other) = 0 := by
        linear_combination roots u hu h - roots other ho distinct
      have pos : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
      have same : y u = y other := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left pos.ne')
      simp [doubled u other hu ho same]
  exact (Finset.card_le_card hs).trans Finset.card_le_two


private theorem count_one_row {α : Type*} [Fintype α] {n : ℕ} (dimension : 2 ≤ n)
    (coordinate : α → ℤ) (coordinate_injective : Function.Injective coordinate)
    (weight : Fin n → ℤ) (i : Fin n) (nonzero : weight i ≠ 0) (k q : ℤ) :
    let rows := (Finset.univ : Finset (Fin n → α)).filter fun v =>
      (∑ l, weight l * coordinate (v l)) = k ∧ (∑ l, coordinate (v l) ^ 2) = q
    rows.card ≤ 2 * Fintype.card α ^ (n - 2) := by
  classical
  intro rows
  let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have distinct : j ≠ i := by
    intro eq
    have values := congrArg Fin.val eq
    by_cases zero : i.val = 0 <;> simp [j, zero] at values <;> omega
  have mi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have mj : j ∈ (Finset.univ : Finset (Fin n)).erase i := Finset.mem_erase.mpr ⟨distinct, Finset.mem_univ _⟩
  let indices := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have countIndices : indices.card = n - 2 := by
    simp only [indices, Finset.card_erase_of_mem mj, Finset.card_erase_of_mem mi, Finset.card_univ, Fintype.card_fin]
    omega
  let restrictCoords (v : Fin n → α) (l : ↥indices) := v l.val
  have prefixCount : Fintype.card (↥indices → α) = Fintype.card α ^ (n - 2) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, countIndices]
  have fiberBound (p : ↥indices → α) : (rows.filter fun v => restrictCoords v = p).card ≤ 2 := by
    let fiber := rows.filter fun v => restrictCoords v = p
    change fiber.card ≤ 2
    by_cases nonempty : fiber.Nonempty
    · obtain ⟨u, hu⟩ := nonempty
      have agree (v w : Fin n → α) (hv : v ∈ fiber) (hw : w ∈ fiber) :
          ∀ l ∈ indices, v l = w l := by
        intro l hl
        have hvp : restrictCoords v = p := (Finset.mem_filter.mp hv).2
        have hwp : restrictCoords w = p := (Finset.mem_filter.mp hw).2
        exact congrFun (hvp.trans hwp.symm) ⟨l, hl⟩
      have sameDot (v : Fin n → α) (hv : v ∈ fiber) :
          weight i * coordinate (v i) + weight j * coordinate (v j) =
          weight i * coordinate (u i) + weight j * coordinate (u j) := by
        have dotV := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
        have dotU := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
        rw [← Finset.sum_erase_add _ _ mi, ← Finset.sum_erase_add _ _ mj] at dotV dotU
        have prefixSum : (∑ l ∈ indices, weight l * coordinate (v l)) =
            ∑ l ∈ indices, weight l * coordinate (u l) := by
          exact Finset.sum_congr rfl fun l hl => by rw [agree v u hv hu l hl]
        change (∑ l ∈ indices, weight l * coordinate (v l)) + weight j * coordinate (v j) +
          weight i * coordinate (v i) = k at dotV
        change (∑ l ∈ indices, weight l * coordinate (u l)) + weight j * coordinate (u j) +
          weight i * coordinate (u i) = k at dotU
        rw [prefixSum] at dotV
        linarith
      have sameNorm (v : Fin n → α) (hv : v ∈ fiber) :
          coordinate (v i) ^ 2 + coordinate (v j) ^ 2 = coordinate (u i) ^ 2 + coordinate (u j) ^ 2 := by
        have normV := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
        have normU := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2
        rw [← Finset.sum_erase_add _ _ mi, ← Finset.sum_erase_add _ _ mj] at normV normU
        have prefixSum : (∑ l ∈ indices, coordinate (v l) ^ 2) =
            ∑ l ∈ indices, coordinate (u l) ^ 2 := by
          exact Finset.sum_congr rfl fun l hl => by rw [agree v u hv hu l hl]
        change (∑ l ∈ indices, coordinate (v l) ^ 2) + coordinate (v j) ^ 2 + coordinate (v i) ^ 2 = q at normV
        change (∑ l ∈ indices, coordinate (u l) ^ 2) + coordinate (u j) ^ 2 + coordinate (u i) ^ 2 = q at normU
        rw [prefixSum] at normV
        linarith
      apply at_most_two fiber (fun v => coordinate (v i)) (fun v => coordinate (v j)) ?_ nonzero sameDot sameNorm
      intro v hv w hw eq
      funext l
      by_cases hi : l = i
      · subst l
        exact coordinate_injective (congrArg Prod.fst eq)
      by_cases hj : l = j
      · subst l
        exact coordinate_injective (congrArg Prod.snd eq)
      exact agree v w hv hw l (Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  calc
    rows.card = ∑ p : ↥indices → α, (rows.filter fun v => restrictCoords v = p).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : ↥indices → α, 2 := Finset.sum_le_sum fun p _ => fiberBound p
    _ = _ := by simp [prefixCount, Nat.mul_comm]

/-- The box of possible ordered pairs can be counted by rows and two-coordinate fibers. -/
theorem count_equal_length_pairs {α : Type*} [Fintype α] {n : ℕ} (dimension : 2 ≤ n)
    (coordinate : α → ℤ) (coordinate_injective : Function.Injective coordinate) (trace : ℤ) :
    let pairs := (Finset.univ : Finset ((Fin n → α) × (Fin n → α))).filter fun p =>
      (∃ i, coordinate (p.1 i) ≠ 0) ∧
      (∑ l, (2 * coordinate (p.1 l)) * coordinate (p.2 l)) = trace * ∑ l, coordinate (p.1 l) ^ 2 ∧
      (∑ l, coordinate (p.2 l) ^ 2) = ∑ l, coordinate (p.1 l) ^ 2
    pairs.card ≤ 2 * Fintype.card α ^ (2 * (n - 1)) := by
  classical
  intro pairs
  have fiberBound (u : Fin n → α) :
      (pairs.filter fun p => p.1 = u).card ≤ 2 * Fintype.card α ^ (n - 2) := by
    let fiber := pairs.filter fun p => p.1 = u
    change fiber.card ≤ _
    by_cases nonempty : fiber.Nonempty
    · obtain ⟨p, hp⟩ := nonempty
      have hFirst : p.1 = u := (Finset.mem_filter.mp hp).2
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      rw [hFirst] at hi
      let row := (Finset.univ : Finset (Fin n → α)).filter fun v =>
        (∑ l, (2 * coordinate (u l)) * coordinate (v l)) = trace * ∑ l, coordinate (u l) ^ 2 ∧
        (∑ l, coordinate (v l) ^ 2) = ∑ l, coordinate (u l) ^ 2
      have cardinal : fiber.card ≤ row.card := by
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro r hr
          have first : r.1 = u := (Finset.mem_filter.mp hr).2
          have props := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
          rw [first] at props
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, props⟩
        · intro a ha b hb eq
          exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) eq
      exact cardinal.trans (count_one_row dimension coordinate coordinate_injective
        (fun l => 2 * coordinate (u l)) i (by omega) _ _)
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  calc
    pairs.card = ∑ u : Fin n → α, (pairs.filter fun p => p.1 = u).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : Fin n → α, 2 * Fintype.card α ^ (n - 2) := Finset.sum_le_sum fun u _ => fiberBound u
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi_const]
      change Fintype.card α ^ n * (2 * Fintype.card α ^ (n - 2)) = _
      rw [← mul_assoc, mul_comm (Fintype.card α ^ n) 2, mul_assoc, ← pow_add]
      congr 2
      omega


end OMA.BinaryLatticeCounting
namespace OMA.LatticeRankTwoCount

open Matrix OMA.S_mo_291122
open scoped BigOperators

private theorem bounded_coordinate {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ) {t : ℤ}
    (traceCases : t = 0 ∨ t = 1) {X : ℝ} (lower : 1 ≤ X)
    (positive : 0 < (gram B).det) (covolume : ((gram B).det : ℝ) ≤ X ^ 2)
    (equal : gram B 0 0 = gram B 1 1) (inner : 2 * gram B 0 1 = t * gram B 0 0)
    (i : Fin n) (j : Fin 2) : |(B i j : ℝ)| ≤ Real.sqrt (2 * X) := by
  let S : ℝ := (gram B 0 0 : ℤ)
  let C : ℝ := (gram B 0 1 : ℤ)
  have normPositive : 0 < S := by
    dsimp only [S]
    exact_mod_cast gram_positive B positive
  have determinant : ((gram B).det : ℝ) = S ^ 2 - C ^ 2 := by
    rw [Matrix.det_fin_two, gram_symmetric B, ← equal]
    push_cast
    simp only [pow_two, S, C]
  have cross : 2 * C = (t : ℝ) * S := by
    dsimp only [C, S]
    exact_mod_cast inner
  have normSquare : S ^ 2 ≤ (2 * X) ^ 2 := by
    rw [determinant] at covolume
    rcases traceCases with h | h
    · rw [h] at cross
      have zero : C = 0 := by norm_num at cross; linarith
      nlinarith [sq_nonneg X]
    · rw [h] at cross
      have sq := congrArg (fun x : ℝ => x ^ 2) cross
      norm_num at sq
      nlinarith [sq_nonneg X]
  have normBound : S ≤ 2 * X := by
    by_contra! h
    have prod := mul_pos (sub_pos.mpr h) (by linarith : 0 < S + 2 * X)
    nlinarith
  have oneTerm : B i j ^ 2 ≤ gram B j j := by
    change B i j ^ 2 ≤ (B.transpose * B) j j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
    exact Finset.single_le_sum (fun r _ => sq_nonneg (B r j)) (Finset.mem_univ _)
  have diag : gram B j j = gram B 0 0 := by
    fin_cases j
    · rfl
    · exact equal.symm
  rw [diag] at oneTerm
  have oneTermR : (B i j : ℝ) ^ 2 ≤ S := by
    dsimp only [S]
    exact_mod_cast oneTerm
  exact Real.abs_le_sqrt (oneTermR.trans normBound)

/-- The uniform count for rank-two lattices admitting the specified trace. -/
theorem bound_normal_family {n : ℕ} (dimension : 2 ≤ n) {t : ℤ}
    (traceCases : t = 0 ∨ t = 1) {X : ℝ} (lower : 1 ≤ X)
    (A : Set (AddSubgroup (Fin n → ℤ)))
    (family : A = {L | ∃ B : Matrix (Fin n) (Fin 2) ℤ, columnLattice B = L ∧
      0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
      gram B 0 0 = gram B 1 1 ∧ 2 * gram B 0 1 = t * gram B 0 0}) :
    A.Finite ∧ (A.ncard : ℝ) ≤ (2 * 18 ^ (n - 1)) * X ^ (n - 1) := by
  classical
  let R : ℤ := ⌊Real.sqrt (2 * X)⌋
  let box : Finset ℤ := Finset.Icc (-R) R
  let coord : ↥box → ℤ := Subtype.val
  have coordInj : Function.Injective coord := Subtype.val_injective
  let pairs := (Finset.univ : Finset ((Fin n → ↥box) × (Fin n → ↥box))).filter fun p =>
    (∃ i, coord (p.1 i) ≠ 0) ∧
    (∑ l, (2 * coord (p.1 l)) * coord (p.2 l)) = t * ∑ l, coord (p.1 l) ^ 2 ∧
    (∑ l, coord (p.2 l) ^ 2) = ∑ l, coord (p.1 l) ^ 2
  let decode (p : (Fin n → ↥box) × (Fin n → ↥box)) : Matrix (Fin n) (Fin 2) ℤ :=
    Matrix.of fun i j => if j = 0 then coord (p.1 i) else coord (p.2 i)
  let candidates := pairs.image (fun p => columnLattice (decode p))
  have cover : A ⊆ (↑candidates : Set (AddSubgroup (Fin n → ℤ))) := by
    intro L member
    rw [family] at member
    obtain ⟨B, eqL, positive, small, equal, inner⟩ := member
    have bounded (i : Fin n) (j : Fin 2) : B i j ∈ box := by
      have real := bounded_coordinate B traceCases lower positive small equal inner i j
      have int : |B i j| ≤ R := Int.le_floor.mpr (by exact_mod_cast real)
      exact Finset.mem_Icc.mpr (abs_le.mp int)
    let p : (Fin n → ↥box) × (Fin n → ↥box) :=
      (fun i => ⟨B i 0, bounded i 0⟩, fun i => ⟨B i 1, bounded i 1⟩)
    have nonzero : ∃ i, B i 0 ≠ 0 := by
      by_contra! h
      have contradiction := gram_positive B positive
      simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, h, mul_zero,
        Finset.sum_const_zero, lt_self_iff_false] at contradiction
    have pairMember : p ∈ pairs := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, nonzero, ?_, ?_⟩
      · simpa only [gram, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum, mul_assoc, pow_two] using inner
      · simpa only [gram, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using equal.symm
    have decoded : decode p = B := by
      ext i j
      fin_cases j <;> simp [decode, p, coord]
    exact Finset.mem_image.mpr ⟨p, pairMember, decoded ▸ eqL⟩
  have total : A.ncard ≤ candidates.card := by
    simpa using Set.ncard_le_ncard cover candidates.finite_toSet
  have cardPairs : pairs.card ≤ 2 * Fintype.card ↥box ^ (2 * (n - 1)) :=
    OMA.BinaryLatticeCounting.count_equal_length_pairs dimension coord coordInj t
  have rNonneg : 0 ≤ R := Int.floor_nonneg.mpr (Real.sqrt_nonneg _)
  have boxCard : (Fintype.card ↥box : ℤ) = 2 * R + 1 := by
    rw [Fintype.card_coe]
    change ((Finset.Icc (-R) R).card : ℤ) = _
    rw [Int.card_Icc_of_le (-R) R (by omega)]
    ring
  have boxCardReal : (Fintype.card ↥box : ℝ) = 2 * (R : ℝ) + 1 := by exact_mod_cast boxCard
  have rootBound : 1 ≤ Real.sqrt (2 * X) := Real.one_le_sqrt.mpr (by linarith)
  have kBound : (Fintype.card ↥box : ℝ) ≤ 3 * Real.sqrt (2 * X) := by
    rw [boxCardReal]
    linarith [Int.floor_le (Real.sqrt (2 * X))]
  have sqBound : (Fintype.card ↥box : ℝ) ^ 2 ≤ 18 * X := by
    calc
      _ ≤ (3 * Real.sqrt (2 * X)) ^ 2 := pow_le_pow_left₀ (by positivity) kBound 2
      _ = _ := by nlinarith [Real.sq_sqrt (show 0 ≤ 2 * X by linarith)]
  refine ⟨candidates.finite_toSet.subset cover, ?_⟩
  calc
    (A.ncard : ℝ) ≤ candidates.card := by exact_mod_cast total
    _ ≤ pairs.card := by exact_mod_cast Finset.card_image_le
    _ ≤ 2 * (Fintype.card ↥box : ℝ) ^ (2 * (n - 1)) := by exact_mod_cast cardPairs
    _ = 2 * ((Fintype.card ↥box : ℝ) ^ 2) ^ (n - 1) := by rw [pow_mul]
    _ ≤ 2 * (18 * X) ^ (n - 1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sqBound _) (by norm_num)
    _ = _ := by rw [mul_pow]; ring


private theorem rotation_discriminant (G U : Matrix (Fin 2) (Fin 2) ℤ)
    (symmetric : G 1 0 = G 0 1) (positive : 0 < G 0 0) (gramDet : 0 < G.det)
    (unitDet : U.det = 1) (nontrivial : U ≠ 1) (nonreflection : U ≠ -1)
    (preserves : U.transpose * G * U = G) : U.trace ^ 2 - 4 < 0 := by
  have inverse : U * adjugate U = 1 := by rw [Matrix.mul_adjugate, unitDet, one_smul]
  have skew : U.transpose * G = G * adjugate U := by
    calc
      U.transpose * G = (U.transpose * G) * (U * adjugate U) := by rw [inverse, mul_one]
      _ = ((U.transpose * G) * U) * adjugate U := by simp only [mul_assoc]
      _ = G * adjugate U := by rw [preserves]
  have at00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) skew
  have at01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) skew
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, symmetric] at at00 at01
  have eq00 : G 0 0 * (U 0 0 - U 1 1) = -(2 * G 0 1 * U 1 0) := by linear_combination at00
  have eq01 : G 0 0 * U 0 1 = -(G 1 1 * U 1 0) := by linear_combination at01
  have det := unitDet
  rw [Matrix.det_fin_two] at det
  have offdiag : U 1 0 ≠ 0 := by
    intro zero
    have top : U 0 1 = 0 := by
      have product : G 0 0 * U 0 1 = 0 := by simpa [zero] using eq01
      exact (mul_eq_zero.mp product).resolve_left positive.ne'
    have diagonal : U 0 0 = U 1 1 := by
      have product : G 0 0 * (U 0 0 - U 1 1) = 0 := by simpa [zero] using eq00
      exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left positive.ne')
    have square : U 0 0 * U 0 0 = 1 := by simpa [top, ← diagonal] using det
    have product : (U 0 0 - 1) * (U 0 0 + 1) = 0 := by linear_combination square
    rcases mul_eq_zero.mp product with h | h
    · have value : U 0 0 = 1 := sub_eq_zero.mp h
      apply nontrivial
      ext i j
      fin_cases i <;> fin_cases j <;> simp [top, zero, ← diagonal, value]
    · have value : U 0 0 = -1 := eq_neg_of_add_eq_zero_left h
      apply nonreflection
      ext i j
      fin_cases i <;> fin_cases j <;> simp [top, zero, ← diagonal, value]
  have scaledDiscriminant : G 0 0 ^ 2 * (U.trace ^ 2 - 4) = -(4 * G.det * (U 1 0) ^ 2) := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, symmetric]
    calc
      _ = (G 0 0 * (U 0 0 - U 1 1)) ^ 2 + 4 * (G 0 0 * U 0 1) * (G 0 0 * U 1 0) := by
        linear_combination 4 * (G 0 0)^2 * det
      _ = _ := by rw [eq00, eq01]; ring
  have discriminant : U.trace ^ 2 - 4 < 0 := by
    have rightPositive : 0 < 4 * G.det * (U 1 0) ^ 2 :=
      mul_pos (mul_pos (by decide) gramDet) (sq_pos_of_ne_zero offdiag)
    by_contra! h
    have leftNonneg := mul_nonneg (sq_nonneg (G 0 0)) h
    linarith
  exact discriminant

/-- The nontrivial determinant-one rotations of an integral rank-two Gram form have only three possible traces. -/
private theorem rank_two_traces {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℤ) (positiveDet : 0 < (gram B).det)
    (unitDet : U.det = 1) (one : U ≠ 1) (negativeOne : U ≠ -1)
    (preserves : U.transpose * gram B * U = gram B) :
    U.trace = -1 ∨ U.trace = 0 ∨ U.trace = 1 := by
  let G := gram B
  have symmetry : G 1 0 = G 0 1 := by
    change (B.transpose * B) 1 0 = (B.transpose * B) 0 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have firstNonnegative : 0 ≤ G 0 0 := by
    change 0 ≤ (B.transpose * B) 0 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (B i 0)
  have firstPositive : 0 < G 0 0 := by
    have bound : 0 < G.det := positiveDet
    rw [Matrix.det_fin_two, symmetry] at bound
    rcases eq_or_lt_of_le firstNonnegative with zero | hp
    · rw [← zero, zero_mul] at bound
      nlinarith [mul_self_nonneg (G 0 1)]
    · exact hp
  have discr := rotation_discriminant G U symmetry firstPositive positiveDet unitDet one negativeOne preserves
  have lower : -2 < U.trace := by
    by_contra! h
    have prod := mul_nonneg (by omega : 0 ≤ -2 - U.trace) (by omega : 0 ≤ 2 - U.trace)
    nlinarith
  have upper : U.trace < 2 := by
    by_contra! h
    have prod := mul_nonneg (by omega : 0 ≤ U.trace - 2) (by omega : 0 ≤ U.trace + 2)
    nlinarith
  omega

/-- The irreducible rank-two family satisfies the stated covolume bound. -/
theorem rank_two_bound (n : ℕ) (dimension : 2 < n) {X : ℝ} (lower : 1 ≤ X)
    (A : Set (AddSubgroup (Fin n → ℤ)))
    (definition : A = {L | ∃ (B : Matrix (Fin n) (Fin 2) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ),
      columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
      U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
      Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))}) :
    A.Finite ∧ (A.ncard : ℝ) ≤ (4 * 18 ^ (n - 1)) * X ^ (n - 1) := by
  let family (t : ℤ) : Set (AddSubgroup (Fin n → ℤ)) :=
    {L | ∃ B : Matrix (Fin n) (Fin 2) ℤ,
      columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
      gram B 0 0 = gram B 1 1 ∧ 2 * gram B 0 1 = t * gram B 0 0}
  have getBasis (L : AddSubgroup (Fin n → ℤ)) (B : Matrix (Fin n) (Fin 2) ℤ)
      (V : Matrix (Fin 2) (Fin 2) ℤ) (hL : columnLattice B = L) (hp : 0 < (gram B).det)
      (bound : ((gram B).det : ℝ) ≤ X ^ 2) (hd : V.det = 1)
      (hV : V.transpose * gram B * V = gram B) (traceCases : V.trace = 0 ∨ V.trace = 1) :
      L ∈ family V.trace := by
    obtain ⟨B', eqL, eqDet, eqDiag, eqInner⟩ := normal_lattice B V hp hd hV traceCases
    exact ⟨B', eqL.trans hL, eqDet.symm ▸ hp, eqDet.symm ▸ bound, eqDiag, eqInner⟩
  have cover : A ⊆ family 0 ∪ family 1 := by
    intro L member
    rw [definition] at member
    obtain ⟨B, U, hL, hp, bound, hd, one, negativeOne, hU, _⟩ := member
    rcases rank_two_traces B U hp hd one negativeOne hU with t | t | t
    · have negDet : (-U).det = 1 := by simp [Matrix.det_neg, hd]
      have negPreserves : (-U).transpose * gram B * (-U) = gram B := by simpa using hU
      have negTrace : (-U).trace = 1 := by simp [Matrix.trace_neg, t]
      exact Or.inr (negTrace ▸ getBasis L B (-U) hL hp bound negDet negPreserves (Or.inr negTrace))
    · exact Or.inl (t ▸ getBasis L B U hL hp bound hd hU (Or.inl t))
    · exact Or.inr (t ▸ getBasis L B U hL hp bound hd hU (Or.inr t))
  obtain ⟨finite₀, bound₀⟩ := bound_normal_family (t := 0) (by omega : 2 ≤ n)
    (Or.inl rfl) lower (family 0) rfl
  obtain ⟨finite₁, bound₁⟩ := bound_normal_family (t := 1) (by omega : 2 ≤ n)
    (Or.inr rfl) lower (family 1) rfl
  have finiteUnion := finite₀.union finite₁
  refine ⟨finiteUnion.subset cover, ?_⟩
  calc
    (A.ncard : ℝ) ≤ ((family 0 ∪ family 1).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard cover finiteUnion
    _ ≤ (family 0).ncard + (family 1).ncard := by exact_mod_cast Set.ncard_union_le (family 0) (family 1)
    _ ≤ (2 * 18 ^ (n - 1)) * X ^ (n - 1) + (2 * 18 ^ (n - 1)) * X ^ (n - 1) := add_le_add bound₀ bound₁
    _ = _ := by ring


end OMA.LatticeRankTwoCount



namespace OMA.OddRankRotation

open Matrix Polynomial

/-- In odd dimension a determinant-one Gram isometry with irreducible
rational minimal polynomial must be the identity. -/
theorem rational_identity {m : ℕ} (odd : Odd m) (G U : Matrix (Fin m) (Fin m) ℚ)
    (nondegenerate : G.det ≠ 0) (unitDet : U.det = 1)
    (preserves : U.transpose * G * U = G) (irreducible : Irreducible (minpoly ℚ U)) : U = 1 := by
  have split : U.transpose * G * (U - 1) = (1 - U.transpose) * G := by
    rw [mul_sub, sub_mul, preserves, mul_one, one_mul]
  have transposeDet : (1 - U.transpose).det = (1 - U).det := by
    rw [← Matrix.det_transpose (1 - U), Matrix.transpose_sub, Matrix.transpose_one]
  have determinant : G.det * (U - 1).det = G.det * (1 - U).det := by
    have rel := congrArg Matrix.det split
    simpa only [Matrix.det_mul, Matrix.det_transpose, unitDet, one_mul, transposeDet,
      mul_comm (1 - U).det G.det] using rel
  have sign : (U - 1).det = -(1 - U).det := by
    rw [show U - 1 = -(1 - U) by abel, Matrix.det_neg, Fintype.card_fin, odd.neg_one_pow, neg_one_mul]
  have vanishes : (1 - U).det = 0 := by
    have equal := mul_left_cancel₀ nondegenerate determinant
    linarith
  have rootChar : U.charpoly.IsRoot 1 := by
    simpa only [Polynomial.IsRoot, Matrix.eval_charpoly, map_one] using vanishes
  have eigen : Module.End.HasEigenvalue U.toLin' (1 : ℚ) := by
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  have rootMin : (minpoly ℚ U).IsRoot 1 := by
    simpa only [Matrix.minpoly_toLin'] using Module.End.isRoot_of_hasEigenvalue eigen
  have degree : (minpoly ℚ U).natDegree = 1 := by
    exact natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irreducible rootMin)
  have polynomial := (minpoly.monic U.isIntegral).eq_X_add_C degree
  have coefficient : (minpoly ℚ U).coeff 0 = -1 := by
    change (minpoly ℚ U).eval 1 = 0 at rootMin
    nth_rw 1 [polynomial] at rootMin
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at rootMin
    linarith
  have exactPolynomial : minpoly ℚ U = Polynomial.X - Polynomial.C 1 := by
    exact polynomial.trans (by rw [coefficient, Polynomial.C_neg, sub_eq_add_neg])
  have annihilates := minpoly.aeval ℚ U
  rw [exactPolynomial] at annihilates
  have zero : U - 1 = 0 := by simpa using annihilates
  exact sub_eq_zero.mp zero

/-- The same exclusion applies to integral Gram isometries after a rational base change. -/
theorem integral_identity {m : ℕ} (odd : Odd m) (G U : Matrix (Fin m) (Fin m) ℤ)
    (nondegenerate : G.det ≠ 0) (unitDet : U.det = 1)
    (preserves : U.transpose * G * U = G)
    (irreducible : Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))) : U = 1 := by
  let toQ := Int.castRingHom ℚ
  have injective : Function.Injective (toQ.mapMatrix :
      Matrix (Fin m) (Fin m) ℤ → Matrix (Fin m) (Fin m) ℚ) := Matrix.map_injective Int.cast_injective
  have nondegenerateQ : (toQ.mapMatrix G).det ≠ 0 := by
    rw [← RingHom.map_det]
    change ((G.det : ℤ) : ℚ) ≠ 0
    exact_mod_cast nondegenerate
  have detQ : (toQ.mapMatrix U).det = 1 := by rw [← RingHom.map_det, unitDet, map_one]
  have preservesQ : (toQ.mapMatrix U).transpose * toQ.mapMatrix G * toQ.mapMatrix U =
      toQ.mapMatrix G := by
    have cast := congrArg toQ.mapMatrix preserves
    simpa only [map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map] using cast
  exact injective ((rational_identity odd (toQ.mapMatrix G) (toQ.mapMatrix U) nondegenerateQ detQ
    preservesQ irreducible).trans (map_one toQ.mapMatrix).symm)


end OMA.OddRankRotation


namespace OMA.GramRotationFiniteOrder

open Matrix Polynomial
open scoped BigOperators

private theorem abs_le_square (x : ℤ) : |x| ≤ x ^ 2 := by
  calc
    |x| ≤ |x| ^ 2 := by
      by_cases zero : |x| = 0
      · simp [zero]
      · have positive := lt_of_le_of_ne (abs_nonneg x) (Ne.symm zero)
        have prod := mul_nonneg (by omega : 0 ≤ |x| - 1) (abs_nonneg x)
        nlinarith
    _ = _ := sq_abs x

/-- An integral isometry of a nondegenerate Gram matrix has finite order. -/
theorem integer_order {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℤ) (U : Matrix (Fin m) (Fin m) ℤ)
    (nondegenerate : (B.transpose * B).det ≠ 0) (unitDet : U.det = 1)
    (preserves : U.transpose * (B.transpose * B) * U = B.transpose * B) :
    ∃ k : ℕ, 0 < k ∧ U ^ k = 1 := by
  classical
  let G := B.transpose * B
  have powers (k : ℕ) : (U ^ k).transpose * G * U ^ k = G := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc
        _ = U.transpose * ((U ^ k).transpose * G * U ^ k) * U := by simp only [mul_assoc]
        _ = _ := by rw [ih]; exact preserves
  have gramPower (k : ℕ) : (B * U ^ k).transpose * (B * U ^ k) = G := by
    have congruent := powers k
    simpa only [G, Matrix.transpose_mul, Matrix.mul_assoc] using congruent
  let R : ℤ := ∑ j : Fin m, G j j
  have diagNonneg (j : Fin m) : 0 ≤ G j j := by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (B i j)
  have height (k : ℕ) (i : Fin n) (j : Fin m) : |(B * U ^ k) i j| ≤ R := by
    let C := B * U ^ k
    have first : C i j ^ 2 ≤ (C.transpose * C) j j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
      exact Finset.single_le_sum (fun r _ => sq_nonneg (C r j)) (Finset.mem_univ _)
    have second : G j j ≤ R := Finset.single_le_sum (fun l _ => diagNonneg l) (Finset.mem_univ _)
    calc
      _ ≤ C i j ^ 2 := abs_le_square _
      _ ≤ G j j := first.trans_eq (congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => M j j) (gramPower k))
      _ ≤ _ := second
  let box := Finset.Icc (-R) R
  let encoded (k : ℕ) (i : Fin n) (j : Fin m) : ↥box :=
    ⟨(B * U ^ k) i j, Finset.mem_Icc.mpr (abs_le.mp (height k i j))⟩
  obtain ⟨i, j, distinct, repeats⟩ := Finite.exists_ne_map_eq_of_infinite encoded
  have finish {i j : ℕ} (ordered : i < j) (repeats : encoded i = encoded j) :
      ∃ k : ℕ, 0 < k ∧ U ^ k = 1 := by
    have repeated : B * U ^ i = B * U ^ j := by
      ext r s
      exact congrArg (fun f : Fin n → Fin m → ↥box => (f r s).val) repeats
    have equivalent : G * U ^ i = G * U ^ j := by
      have left := congrArg (fun C => B.transpose * C) repeated
      simpa only [G, Matrix.mul_assoc] using left
    have scaled : G.det • U ^ i = G.det • U ^ j := by
      have rel := congrArg (fun C => adjugate G * C) equivalent
      simpa only [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul] using rel
    have powerRepeated : U ^ i = U ^ j := by
      ext r s
      have eq := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => M r s) scaled
      change G.det * (U ^ i) r s = G.det * (U ^ j) r s at eq
      exact mul_left_cancel₀ nondegenerate eq
    have unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (unitDet ▸ isUnit_one)
    refine ⟨j - i, by omega, (unit.pow i).mul_left_cancel ?_⟩
    rw [← pow_add, Nat.add_sub_of_le ordered.le, mul_one, powerRepeated]
  exact (lt_or_gt_of_ne distinct).elim (fun h => finish h repeats) (fun h => finish h repeats.symm)

/-- A rational matrix of finite order with irreducible minimal polynomial
has a cyclotomic minimal polynomial. -/
theorem cyclotomic_minpoly {m : ℕ} (U : Matrix (Fin m) (Fin m) ℚ)
    {k : ℕ} (positive : 0 < k) (power : U ^ k = 1)
    (irreducible : Irreducible (minpoly ℚ U)) :
    ∃ d ∈ Nat.divisors k, minpoly ℚ U = Polynomial.cyclotomic d ℚ := by
  have divides : minpoly ℚ U ∣ (Polynomial.X : ℚ[X]) ^ k - 1 := by
    apply minpoly.dvd ℚ U
    simp [power]
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one positive ℚ] at divides
  obtain ⟨d, hd, factor⟩ := (irreducible.prime.dvd_finsetProd_iff _).mp divides
  have cyclIrreducible := Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_mem_divisors hd)
  refine ⟨d, hd, Polynomial.eq_of_monic_of_associated (minpoly.monic U.isIntegral)
    (Polynomial.cyclotomic.monic d ℚ) (irreducible.associated_of_dvd cyclIrreducible factor)⟩


/-- The positive integers whose totients are at most four. -/
private theorem small_totient {d : ℕ} (positive : 0 < d) (bound : d.totient ≤ 4) :
    d ∈ ([1, 2, 3, 4, 5, 6, 8, 10, 12] : List ℕ) := by
  have divisorBound (x : ℕ) (divisor : x ∣ d) : x.totient ≤ 4 :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr positive) (Nat.totient_dvd_of_dvd divisor)).trans bound
  have powerBound {p e : ℕ} (prime : Nat.Prime p) (large : 4 < (p ^ e).totient) :
      d.factorization p < e := by
    by_contra! h
    have divisor : p ^ e ∣ d := (prime.pow_dvd_iff_le_factorization positive.ne').mpr h
    exact large.not_ge (divisorBound _ divisor)
  have divides : d ∣ 120 := by
    apply (Nat.factorization_le_iff_dvd positive.ne' (by decide : (120 : ℕ) ≠ 0)).mp
    intro p
    by_cases zero : d.factorization p = 0
    · simp [zero]
    have prime : Nat.Prime p := by
      by_contra notPrime
      exact zero (Nat.factorization_eq_zero_of_not_prime d notPrime)
    have maxP : p ≤ 5 := by
      have hd := divisorBound p (Nat.dvd_of_factorization_pos zero)
      rw [Nat.totient_prime prime] at hd
      omega
    have minP := prime.two_le
    have choices : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;> revert prime <;> decide
    rcases choices with rfl | rfl | rfl
    · have hsmall := powerBound (p := 2) (e := 4) Nat.prime_two (by decide +kernel)
      have hlarge := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (120 : ℕ) ≠ 0)).mp
        (by decide +kernel : 2 ^ 3 ∣ 120)
      omega
    · have hsmall := powerBound (p := 3) (e := 2) Nat.prime_three (by decide +kernel)
      have hlarge := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : (120 : ℕ) ≠ 0)).mp
        (by decide +kernel : 3 ^ 1 ∣ 120)
      omega
    · have hsmall := powerBound (p := 5) (e := 2) Nat.prime_five (by decide +kernel)
      have hlarge := (Nat.prime_five.pow_dvd_iff_le_factorization (by decide : (120 : ℕ) ≠ 0)).mp
        (by decide +kernel : 5 ^ 1 ∣ 120)
      omega
  have limit := Nat.le_of_dvd (by decide : 0 < (120 : ℕ)) divides
  interval_cases d <;> revert bound <;> decide +kernel

/-- The possible positive periods of the rank-four irreducible rotations
can be restricted to the seven indicated orders. -/
theorem rank_four_period {n : ℕ} (B : Matrix (Fin n) (Fin 4) ℤ) (U : Matrix (Fin 4) (Fin 4) ℤ)
    (nondegenerate : (B.transpose * B).det ≠ 0) (unitDet : U.det = 1)
    (preserves : U.transpose * (B.transpose * B) * U = B.transpose * B)
    (one : U ≠ 1) (negativeOne : U ≠ -1)
    (irreducible : Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))) :
    orderOf U ∈ ([3, 4, 5, 6, 8, 10, 12] : List ℕ) := by
  have finite : IsOfFinOrder U :=
    isOfFinOrder_iff_pow_eq_one.mpr (integer_order B U nondegenerate unitDet preserves)
  have hk : 0 < orderOf U := orderOf_pos_iff.mpr finite
  let toQ := Int.castRingHom ℚ
  let V := toQ.mapMatrix U
  have castInjective : Function.Injective (toQ.mapMatrix :
      Matrix (Fin 4) (Fin 4) ℤ → Matrix (Fin 4) (Fin 4) ℚ) := Matrix.map_injective Int.cast_injective
  have powered : V ^ orderOf U = 1 := by
    change (toQ.mapMatrix U) ^ orderOf U = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨d, hd, polynomial⟩ := cyclotomic_minpoly V hk powered irreducible
  have positive : 0 < d := Nat.pos_of_mem_divisors hd
  have degree := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly V) V.charpoly_monic.ne_zero
  rw [polynomial, Polynomial.natDegree_cyclotomic, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at degree
  have options := small_totient positive degree
  have cycloDvd : minpoly ℚ V ∣ (Polynomial.X : ℚ[X]) ^ d - 1 := by
    rw [polynomial, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one positive ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self d positive.ne')
  have ann : Polynomial.aeval V ((Polynomial.X : ℚ[X]) ^ d - 1) = 0 :=
    minpoly.dvd_iff.mp cycloDvd
  have period : V ^ d = 1 := by
    have eq : V ^ d - 1 = 0 := by simpa using ann
    exact sub_eq_zero.mp eq
  have integerPeriod : U ^ d = 1 := by
    apply castInjective
    simpa only [map_pow, map_one] using period
  have notOne : d ≠ 1 := by
    intro h
    exact one (by simpa [h] using integerPeriod)
  have notTwo : d ≠ 2 := by
    intro h
    have ann := minpoly.aeval ℚ V
    rw [polynomial, h, Polynomial.cyclotomic_two] at ann
    have neg : V = -1 := by
      have zero : V + 1 = 0 := by simpa using ann
      exact eq_neg_of_add_eq_zero_left zero
    apply negativeOne
    exact castInjective (neg.trans (by rw [map_neg, map_one]))
  have actual : d ∈ ([3, 4, 5, 6, 8, 10, 12] : List ℕ) := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, notOne, notTwo, false_or] using options
  have order : orderOf U = d :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one integerPeriod) (Nat.dvd_of_mem_divisors hd)
  simpa only [order] using actual


end OMA.GramRotationFiniteOrder

namespace OMA.R_mo_291122_R1_H1_R1

open Matrix OMA.S_mo_291122

/-- The rank-four family with cyclotomic minimal polynomial of degree two. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin 4) ℤ) (U : Matrix (Fin 4) (Fin 4) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
          Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ))) ∧ orderOf U ∈ ([3, 4, 6] : List ℕ)} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)

/-- The rank-four family with cyclotomic minimal polynomial of degree four. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin 4) ℤ) (U : Matrix (Fin 4) (Fin 4) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
          Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ))) ∧ orderOf U ∈ ([5, 8, 10, 12] : List ℕ)} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)

/-- The irreducible family in even ranks six and above. -/
def H3 : Prop :=
  ∀ n m : ℕ, 6 ≤ m → Even m → m < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin m) ℤ) (U : Matrix (Fin m) (Fin m) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
          Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)

/-- The two order lists together cover the rank-four count. -/
theorem rank_four_count (small : H1) (large : H2) (n : ℕ) (dimension : 4 < n) :
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin 4) ℤ) (U : Matrix (Fin 4) (Fin 4) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
          Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1) := by
  obtain ⟨C₀, X₀, pos₀, low₀, count₀⟩ := small n dimension
  obtain ⟨C₁, X₁, pos₁, _, count₁⟩ := large n dimension
  refine ⟨C₀ + C₁, max X₀ X₁, add_pos pos₀ pos₁, low₀.trans (le_max_left _ _), ?_⟩
  intro X lower A definition
  let family (orders : List ℕ) : Set (AddSubgroup (Fin n → ℤ)) :=
    {L | ∃ (B : Matrix (Fin n) (Fin 4) ℤ) (U : Matrix (Fin 4) (Fin 4) ℤ),
      columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
      U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
      Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ))) ∧ orderOf U ∈ orders}
  let A₀ := family [3, 4, 6]
  let A₁ := family [5, 8, 10, 12]
  obtain ⟨finite₀, bound₀⟩ := count₀ X ((le_max_left _ _).trans lower) A₀ rfl
  obtain ⟨finite₁, bound₁⟩ := count₁ X ((le_max_right _ _).trans lower) A₁ rfl
  have cover : A ⊆ A₀ ∪ A₁ := by
    intro L member
    rw [definition] at member
    obtain ⟨B, U, hL, positive, small, determinant, one, negativeOne, preserves, irreducible⟩ := member
    have order := OMA.GramRotationFiniteOrder.rank_four_period B U positive.ne' determinant
      preserves one negativeOne irreducible
    have orders : orderOf U ∈ ([3, 4, 6] : List ℕ) ∨ orderOf U ∈ ([5, 8, 10, 12] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at order ⊢
      tauto
    rcases orders with first | second
    · exact Or.inl ⟨B, U, hL, positive, small, determinant, one, negativeOne, preserves, irreducible, first⟩
    · exact Or.inr ⟨B, U, hL, positive, small, determinant, one, negativeOne, preserves, irreducible, second⟩
  have finiteUnion := finite₀.union finite₁
  refine ⟨finiteUnion.subset cover, ?_⟩
  calc
    (A.ncard : ℝ) ≤ ((A₀ ∪ A₁).ncard : ℝ) := by exact_mod_cast Set.ncard_le_ncard cover finiteUnion
    _ ≤ A₀.ncard + A₁.ncard := by exact_mod_cast Set.ncard_union_le A₀ A₁
    _ ≤ C₀ * X ^ (n - 1) + C₁ * X ^ (n - 1) := add_le_add bound₀ bound₁
    _ = _ := (add_mul C₀ C₁ _).symm

theorem main : H1 → H2 → H3 → OMA.R_mo_291122_R1.H1 := by
  intro degreeTwo degreeFour larger n m mPositive mLess
  rcases Nat.even_or_odd m with even | odd
  · by_cases two : m = 2
    · subst m
      refine ⟨4 * 18 ^ (n - 1), 1, by positivity, le_rfl, ?_⟩
      intro X lower A definition
      exact OMA.LatticeRankTwoCount.rank_two_bound n mLess lower A definition
    by_cases four : m = 4
    · subst m
      exact rank_four_count degreeTwo degreeFour n mLess
    have big : 6 ≤ m := by
      obtain ⟨k, hk⟩ := even
      omega
    exact larger n m big even mLess
  · refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
    intro X lower A definition
    have empty : A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro L seen
      rw [definition] at seen
      obtain ⟨B, U, _, positive, _, determinant, one, _, preserves, irreducible⟩ := seen
      exact one (OMA.OddRankRotation.integral_identity odd (gram B) U positive.ne' determinant preserves irreducible)
    rw [empty]
    exact ⟨Set.finite_empty, by simpa using pow_nonneg (by linarith : 0 ≤ X) (n - 1)⟩

end OMA.R_mo_291122_R1_H1_R1
