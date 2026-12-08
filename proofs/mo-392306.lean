import OMAStatements.S_mo_392306
import Mathlib

open OMA.S_mo_392306
open scoped Matrix

namespace OMA.Mo392306

/-! ### Section 1: The E8 quadratic lattice and its rational sum-of-squares isometry -/

def e8Q {R : Type*} [CommRing R] (x : Fin 8 → R) : R :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 -
    x 0 * x 1 - x 1 * x 2 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 2 * x 7

def e8B {R : Type*} [CommRing R] (x y : Fin 8 → R) : R :=
  e8Q (x + y) - e8Q x - e8Q y

lemma e8B_explicit {R : Type*} [CommRing R] (x y : Fin 8 → R) :
    e8B x y =
      2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 +
        x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7) -
      (x 0 * y 1 + x 1 * y 0) - (x 1 * y 2 + x 2 * y 1) -
      (x 2 * y 3 + x 3 * y 2) - (x 3 * y 4 + x 4 * y 3) -
      (x 4 * y 5 + x 5 * y 4) - (x 5 * y 6 + x 6 * y 5) -
      (x 2 * y 7 + x 7 * y 2) := by
  simp only [e8B, e8Q, Pi.add_apply]
  ring

lemma e8Q_zero {R : Type*} [CommRing R] : e8Q (0 : Fin 8 → R) = 0 := by
  simp only [e8Q, Pi.zero_apply]
  ring

lemma e8Q_smul {R : Type*} [CommRing R] (c : R) (x : Fin 8 → R) :
    e8Q (c • x) = c ^ 2 * e8Q x := by
  simp only [e8Q, Pi.smul_apply, smul_eq_mul]
  ring

lemma e8Q_neg {R : Type*} [CommRing R] (x : Fin 8 → R) : e8Q (-x) = e8Q x := by
  simp only [e8Q, Pi.neg_apply]
  ring

lemma e8Q_add {R : Type*} [CommRing R] (x y : Fin 8 → R) :
    e8Q (x + y) = e8Q x + e8Q y + e8B x y := by
  simp only [e8B]
  ring

lemma e8Q_sub {R : Type*} [CommRing R] (x y : Fin 8 → R) :
    e8Q (x - y) = e8Q x + e8Q y - e8B x y := by
  simp only [e8Q, e8B, Pi.sub_apply, Pi.add_apply]
  ring

lemma e8B_comm {R : Type*} [CommRing R] (x y : Fin 8 → R) : e8B x y = e8B y x := by
  simp only [e8B_explicit]
  ring

lemma e8B_self {R : Type*} [CommRing R] (x : Fin 8 → R) : e8B x x = 2 * e8Q x := by
  simp only [e8B_explicit, e8Q]
  ring

lemma e8B_add_left {R : Type*} [CommRing R] (x y z : Fin 8 → R) :
    e8B (x + y) z = e8B x z + e8B y z := by
  simp only [e8B_explicit, Pi.add_apply]
  ring

lemma e8B_add_right {R : Type*} [CommRing R] (x y z : Fin 8 → R) :
    e8B x (y + z) = e8B x y + e8B x z := by
  rw [e8B_comm, e8B_add_left, e8B_comm z x, e8B_comm y x]

lemma e8B_smul_left {R : Type*} [CommRing R] (c : R) (x y : Fin 8 → R) :
    e8B (c • x) y = c * e8B x y := by
  simp only [e8B_explicit, Pi.smul_apply, smul_eq_mul]
  ring

lemma e8B_smul_right {R : Type*} [CommRing R] (c : R) (x y : Fin 8 → R) :
    e8B x (c • y) = c * e8B x y := by
  rw [e8B_comm, e8B_smul_left, e8B_comm]

lemma e8B_zero_left {R : Type*} [CommRing R] (y : Fin 8 → R) : e8B 0 y = 0 := by
  simpa using e8B_smul_left (0 : R) 0 y

lemma e8B_zero_right {R : Type*} [CommRing R] (x : Fin 8 → R) : e8B x 0 = 0 := by
  rw [e8B_comm, e8B_zero_left]

lemma e8Q_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin 8 → R) :
    e8Q (f ∘ x) = f (e8Q x) := by
  simp only [e8Q, Function.comp_apply, map_sub, map_add, map_mul, map_pow]

lemma e8B_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : Fin 8 → R) :
    e8B (f ∘ x) (f ∘ y) = f (e8B x y) := by
  have hxy : f ∘ (x + y) = f ∘ x + f ∘ y := funext fun i => map_add f (x i) (y i)
  simp only [e8B, ← e8Q_map, hxy, map_sub]

def e8Gram (R : Type*) [CommRing R] : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j => e8B (Pi.single i 1) (Pi.single j 1)

lemma e8B_eq_dotProduct {R : Type*} [CommRing R] (x y : Fin 8 → R) :
    e8B x y = dotProduct x (e8Gram R *ᵥ y) := by
  have hsum : ∀ v : Fin 8 → R, v = ∑ i : Fin 8, v i • Pi.single i (1 : R) := by
    intro v
    ext j
    simp [Pi.single_apply]
  have hbL : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Fin 8 → R) (z : Fin 8 → R),
      e8B (∑ i ∈ s, f i) z = ∑ i ∈ s, e8B (f i) z := by
    intro s f z
    induction s using Finset.cons_induction with
    | empty => simp [e8B_zero_left]
    | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, e8B_add_left, ih]
  have hbR : ∀ (z : Fin 8 → R) (s : Finset (Fin 8)) (f : Fin 8 → Fin 8 → R),
      e8B z (∑ j ∈ s, f j) = ∑ j ∈ s, e8B z (f j) := by
    intro z s f
    rw [e8B_comm, hbL]
    exact Finset.sum_congr rfl fun j _ => e8B_comm _ _
  conv_lhs => rw [hsum x, hsum y]
  rw [hbL]
  simp only [dotProduct, Matrix.mulVec, e8Gram, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e8B_smul_left, hbR]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e8B_smul_right, mul_comm]

def stdQ {R : Type*} [CommRing R] (y : Fin 8 → R) : R :=
  ∑ i : Fin 8, y i ^ 2

lemma stdQ_explicit {R : Type*} [CommRing R] (y : Fin 8 → R) :
    stdQ y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2 := by
  simp only [stdQ, Fin.sum_univ_eight]

def e8TwoPInt : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, -1, 0, 0, 0, 0, 2;
     1, -2, 1, 0, 0, 0, 0, 0;
     -1, 0, 1, 0, -1, 0, 0, 0;
     0, 0, 1, -2, 1, 0, 0, 0;
     -1, 0, 0, 0, 1, 0, -1, 0;
     0, 0, 0, 0, 1, -2, 1, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     -1, 0, 0, 0, 0, 0, 1, 0]

def e8PInvInt : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 2, -2;
     0, -1, 1, 0, 1, 0, 4, -3;
     0, 0, 2, 0, 2, 0, 6, -4;
     0, 0, 1, -1, 2, 0, 5, -3;
     0, 0, 0, 0, 2, 0, 4, -2;
     0, 0, 0, 0, 1, -1, 3, -1;
     0, 0, 0, 0, 0, 0, 2, 0;
     1, 0, 1, 0, 1, 0, 3, -2]

lemma e8TwoPInt_mul_PInvInt : e8TwoPInt * e8PInvInt = (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [e8TwoPInt, e8PInvInt]

lemma e8PInvInt_mul_TwoPInt : e8PInvInt * e8TwoPInt = (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [e8TwoPInt, e8PInvInt]

lemma stdQ_e8TwoP {R : Type*} [CommRing R] (x : Fin 8 → R) :
    stdQ ((e8TwoPInt.map (algebraMap ℤ R)) *ᵥ x) = 4 * e8Q x := by
  let v := (e8TwoPInt.map (algebraMap ℤ R)) *ᵥ x
  have h0 : v 0 = -x 2 + 2 * x 7 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, e8TwoPInt]
  have h1 : v 1 = x 0 - 2 * x 1 + x 2 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, e8TwoPInt]; ring
  have h2 : v 2 = -x 0 + x 2 - x 4 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, e8TwoPInt]; ring
  have h3 : v 3 = x 2 - 2 * x 3 + x 4 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, e8TwoPInt]; ring
  have h4 : v 4 = -x 0 + x 4 - x 6 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, e8TwoPInt]; ring
  have h5 : v 5 = x 4 - 2 * x 5 + x 6 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, e8TwoPInt]; ring
  have h6 : v 6 = x 6 := by simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, e8TwoPInt]
  have h7 : v 7 = -x 0 + x 6 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, e8TwoPInt]
  change stdQ v = 4 * e8Q x
  rw [stdQ_explicit, h0, h1, h2, h3, h4, h5, h6, h7, e8Q]
  ring

def e8PMat (R : Type*) [CommRing R] (half : R) : Matrix (Fin 8) (Fin 8) R :=
  half • e8TwoPInt.map (algebraMap ℤ R)

def e8PInvMat (R : Type*) [CommRing R] : Matrix (Fin 8) (Fin 8) R :=
  e8PInvInt.map (algebraMap ℤ R)

lemma e8PMat_mul_inv {R : Type*} [CommRing R] (half : R) (hh : 2 * half = 1) :
    e8PMat R half * e8PInvMat R = 1 := by
  simp only [e8PMat, e8PInvMat, Matrix.smul_mul, ← Matrix.map_mul, e8TwoPInt_mul_PInvInt]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [map_ofNat]
  linear_combination hh

lemma e8PInvMat_mul {R : Type*} [CommRing R] (half : R) (hh : 2 * half = 1) :
    e8PInvMat R * e8PMat R half = 1 := by
  simp only [e8PMat, e8PInvMat, Matrix.mul_smul, ← Matrix.map_mul, e8PInvInt_mul_TwoPInt]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [map_ofNat]
  linear_combination hh

def e8PGL (R : Type*) [CommRing R] (half : R) (hh : 2 * half = 1) :
    Matrix.GeneralLinearGroup (Fin 8) R where
  val := e8PMat R half
  inv := e8PInvMat R
  val_inv := e8PMat_mul_inv half hh
  inv_val := e8PInvMat_mul half hh

lemma stdQ_e8PMat {R : Type*} [CommRing R] (half : R) (hh : 2 * half = 1) (x : Fin 8 → R) :
    stdQ (e8PMat R half *ᵥ x) = e8Q x := by
  have h1 : stdQ (e8PMat R half *ᵥ x) =
    half ^ 2 * stdQ ((e8TwoPInt.map (algebraMap ℤ R)) *ᵥ x) := by
    simp only [e8PMat, Matrix.smul_mulVec, stdQ, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
  rw [h1, stdQ_e8TwoP]
  have h4 : half ^ 2 * 4 = 1 := by linear_combination (2 * half + 1) * hh
  linear_combination e8Q x * h4

lemma e8Q_e8PInvMat {R : Type*} [CommRing R] (half : R) (hh : 2 * half = 1) (y : Fin 8 → R) :
    e8Q (e8PInvMat R *ᵥ y) = stdQ y := by
  rw [← stdQ_e8PMat half hh (e8PInvMat R *ᵥ y), Matrix.mulVec_mulVec, e8PMat_mul_inv half hh,
    Matrix.one_mulVec]

lemma dotProduct_e8PMat {R : Type*} [CommRing R] (half : R) (hh : 2 * half = 1)
    (x y : Fin 8 → R) :
    dotProduct (e8PMat R half *ᵥ x) (e8PMat R half *ᵥ y) = half * e8B x y := by
  have hadd : stdQ (e8PMat R half *ᵥ x + e8PMat R half *ᵥ y) -
      stdQ (e8PMat R half *ᵥ x) - stdQ (e8PMat R half *ᵥ y) =
      2 * dotProduct (e8PMat R half *ᵥ x) (e8PMat R half *ᵥ y) := by
    simp only [stdQ, dotProduct, Pi.add_apply, Fin.sum_univ_eight]
    ring
  rw [← Matrix.mulVec_add, stdQ_e8PMat half hh, stdQ_e8PMat half hh, stdQ_e8PMat half hh] at hadd
  change e8B x y = 2 * dotProduct (e8PMat R half *ᵥ x) (e8PMat R half *ᵥ y) at hadd
  calc
    dotProduct (e8PMat R half *ᵥ x) (e8PMat R half *ᵥ y) =
        half * (2 * dotProduct (e8PMat R half *ᵥ x) (e8PMat R half *ᵥ y)) := by
      linear_combination -dotProduct (e8PMat R half *ᵥ x) (e8PMat R half *ᵥ y) * hh
    _ = half * e8B x y := by rw [hadd]

def IsStdSO {R : Type*} [CommRing R] (h : Matrix (Fin 8) (Fin 8) R) : Prop :=
  h.transpose * h = 1 ∧ h.det = 1

def IsE8SO {R : Type*} [CommRing R] (g : Matrix (Fin 8) (Fin 8) R) : Prop :=
  (∀ x : Fin 8 → R, e8Q (g *ᵥ x) = e8Q x) ∧ g.det = 1

lemma isStdSO_iff_stdQ {R : Type*} [CommRing R] (half : R) (hh : 2 * half = 1)
    (h : Matrix (Fin 8) (Fin 8) R) :
    IsStdSO h ↔ (∀ y : Fin 8 → R, stdQ (h *ᵥ y) = stdQ y) ∧ h.det = 1 := by
  refine and_congr_left fun _ => ⟨fun horth y => ?_, fun hq => ?_⟩
  · have hd : dotProduct (h *ᵥ y) (h *ᵥ y) = dotProduct y y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth,
        Matrix.one_mulVec]
    simpa only [stdQ, dotProduct, sq] using hd
  · ext i j
    have hpol : ∀ u v : Fin 8 → R,
        2 * dotProduct (h *ᵥ u) (h *ᵥ v) = 2 * dotProduct u v := by
      intro u v
      have h1 : stdQ (h *ᵥ (u + v)) - stdQ (h *ᵥ u) - stdQ (h *ᵥ v) =
          stdQ (u + v) - stdQ u - stdQ v := by rw [hq, hq, hq]
      simp only [Matrix.mulVec_add, stdQ, dotProduct, Pi.add_apply, Fin.sum_univ_eight] at h1 ⊢
      linear_combination h1
    have hij := congrArg (half * ·) (hpol (Pi.single i 1) (Pi.single j 1))
    have hcancel : ∀ r : R, half * (2 * r) = r := fun r => by linear_combination r * hh
    rw [hcancel, hcancel] at hij
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at hij
    have hij' : (h.transpose * h) j i = if j = i then 1 else 0 := by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
    have hts : (h.transpose * h) i j = (h.transpose * h) j i := by
      simp [Matrix.mul_apply, mul_comm]
    rw [hts, hij', Matrix.one_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hij0 : i ≠ j := fun h => hji h.symm; simp [hji, hij0]

lemma isE8SO_iff_conj_isStdSO {R : Type*} [CommRing R] (half : R) (hh : 2 * half = 1)
    (g : Matrix (Fin 8) (Fin 8) R) :
    IsE8SO g ↔ IsStdSO (e8PMat R half * g * e8PInvMat R) := by
  rw [isStdSO_iff_stdQ half hh]
  have hdet : (e8PMat R half * g * e8PInvMat R).det = g.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      e8PMat_mul_inv half hh, Matrix.det_one, one_mul]
  rw [hdet]
  refine and_congr_left fun _ => ⟨fun hg y => ?_, fun hh' x => ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, stdQ_e8PMat half hh, hg,
      e8Q_e8PInvMat half hh]
  · have := hh' (e8PMat R half *ᵥ x)
    rw [Matrix.mulVec_mulVec, mul_assoc (e8PMat R half * g), e8PInvMat_mul half hh, mul_one,
      ← Matrix.mulVec_mulVec, stdQ_e8PMat half hh, stdQ_e8PMat half hh] at this
    exact this

lemma isE8SO_one (R : Type*) [CommRing R] : IsE8SO (1 : Matrix (Fin 8) (Fin 8) R) :=
  ⟨fun x => by rw [Matrix.one_mulVec], Matrix.det_one⟩

lemma isE8SO_mul {R : Type*} [CommRing R] {g₁ g₂ : Matrix (Fin 8) (Fin 8) R}
    (h₁ : IsE8SO g₁) (h₂ : IsE8SO g₂) : IsE8SO (g₁ * g₂) :=
  ⟨fun x => by rw [← Matrix.mulVec_mulVec, h₁.1, h₂.1],
    by rw [Matrix.det_mul, h₁.2, h₂.2, mul_one]⟩

lemma isE8SO_inv {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 8) R)
    (hg : IsE8SO g.val) : IsE8SO (g⁻¹).val := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [← hg.1 ((g⁻¹).val *ᵥ x), Matrix.mulVec_mulVec, Units.mul_inv g, Matrix.one_mulVec]
  · have h1 : g.val.det * (g⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, Units.mul_inv g, Matrix.det_one]
    rwa [hg.2, one_mul] at h1

lemma isStdSO_mul_transpose {R : Type*} [CommRing R] {h : Matrix (Fin 8) (Fin 8) R}
    (hh : IsStdSO h) : h * h.transpose = 1 :=
  mul_eq_one_comm.mpr hh.1

noncomputable def e8PField (K : Type*) [Field K] [CharZero K] : Matrix (Fin 8) (Fin 8) K :=
  e8PMat K (2 : K)⁻¹

lemma two_mul_inv_two (K : Type*) [Field K] [CharZero K] : (2 : K) * (2 : K)⁻¹ = 1 :=
  mul_inv_cancel₀ two_ne_zero

lemma e8Q_pos_rat {x : Fin 8 → ℚ} (hx : x ≠ 0) : 0 < e8Q x := by
  rw [← stdQ_e8PMat (2 : ℚ)⁻¹ (two_mul_inv_two ℚ) x]
  have hy : e8PMat ℚ (2 : ℚ)⁻¹ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have := congrArg (e8PInvMat ℚ *ᵥ ·) h0
    simpa [Matrix.mulVec_mulVec, e8PInvMat_mul (2 : ℚ)⁻¹ (two_mul_inv_two ℚ)] using this
  obtain ⟨i, hi⟩ : ∃ i, (e8PMat ℚ (2 : ℚ)⁻¹ *ᵥ x) i ≠ 0 := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-! ### Section 2: Cayley transform, double-Cayley generation, and Zariski density -/

abbrev SkewVar : Type :=
  {p : Fin 8 × Fin 8 // p.1 < p.2}

def skewMat {R : Type*} [CommRing R] (y : SkewVar → R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j =>
    if h : i < j then y ⟨(i, j), h⟩
    else if h' : j < i then -y ⟨(j, i), h'⟩
    else 0

lemma skewMat_transpose {R : Type*} [CommRing R] (y : SkewVar → R) :
    (skewMat y).transpose = -skewMat y := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewMat, Matrix.of_apply]
  by_cases h1 : j < i
  · have h2 : ¬ i < j := lt_asymm h1
    simp [h1, h2]
  · by_cases h2 : i < j
    · simp [h1, h2]
    · simp [h1, h2]

lemma skewMat_of_transpose_eq_neg {R : Type*} [CommRing R] (Y : Matrix (Fin 8) (Fin 8) R)
    (hY : Y.transpose = -Y) (hhalf : ∀ r : R, 2 * r = 0 → r = 0) :
    Y = skewMat (fun p => Y p.1.1 p.1.2) := by
  ext i j
  simp only [skewMat, Matrix.of_apply]
  by_cases h1 : i < j
  · simp [h1]
  · by_cases h2 : j < i
    · have hij : Y j i = -Y i j := by
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hY i) j
      simp [h1, h2, hij]
    · have heq : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst heq
      have hii : Y i i = -Y i i := by
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hY i) i
      have h0 : Y i i = 0 := hhalf (Y i i) (by linear_combination hii)
      simp [h0]

noncomputable def cayleyMat {K : Type*} [Field K] (Y : Matrix (Fin 8) (Fin 8) K) :
    Matrix (Fin 8) (Fin 8) K :=
  (1 - Y) * (1 + Y)⁻¹

lemma isStdSO_cayleyMat {K : Type*} [Field K] {Y : Matrix (Fin 8) (Fin 8) K}
    (hY : Y.transpose = -Y) (hdet : (1 + Y).det ≠ 0) :
    IsStdSO (cayleyMat Y) := by
  have hu : IsUnit (1 + Y).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : (1 + Y) * (1 + Y)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + Y) hu
  have hinv_mul : (1 + Y)⁻¹ * (1 + Y) = 1 := Matrix.nonsing_inv_mul (1 + Y) hu
  have ht1 : (1 - Y).transpose = 1 + Y := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hY, sub_neg_eq_add]
  have ht2 : (1 + Y).transpose = 1 - Y := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hY, ← sub_eq_add_neg]
  have hdet2 : (1 - Y).det = (1 + Y).det := by rw [← ht2, Matrix.det_transpose]
  have hcomm : (1 - Y) * (1 + Y) = (1 + Y) * (1 - Y) := by noncomm_ring
  refine ⟨?_, ?_⟩
  · rw [cayleyMat, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, ht1, ht2]
    have hmid : (1 + Y) * (1 - Y) * (1 + Y)⁻¹ = 1 - Y := by
      rw [← hcomm, mul_assoc, hmul, mul_one]
    rw [mul_assoc, ← mul_assoc (1 + Y), hmid]
    exact Matrix.nonsing_inv_mul (1 - Y) (hdet2 ▸ hu)
  · rw [cayleyMat, Matrix.det_mul, Matrix.det_nonsing_inv, hdet2, Ring.inverse_of_isUnit hu];
    exact hu.mul_val_inv

lemma exists_skew_of_det_one_add_ne_zero {K : Type*} [Field K] [CharZero K]
    {h : Matrix (Fin 8) (Fin 8) K} (hh : IsStdSO h) (hdet : (1 + h).det ≠ 0) :
    ∃ y : SkewVar → K, (1 + skewMat y).det ≠ 0 ∧ h = cayleyMat (skewMat y) := by
  have hu : IsUnit (1 + h).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : (1 + h) * (1 + h)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + h) hu
  have hinv_mul : (1 + h)⁻¹ * (1 + h) = 1 := Matrix.nonsing_inv_mul (1 + h) hu
  let Y : Matrix (Fin 8) (Fin 8) K := (1 - h) * (1 + h)⁻¹
  have hcomm : (1 - h) * (1 + h) = (1 + h) * (1 - h) := by noncomm_ring
  have hYt : Y.transpose = -Y := by
    have hrel : (1 + h).transpose * ((1 - h) * (1 + h)⁻¹) = -(1 - h).transpose := by
      have h1 : (1 + h).transpose * (1 - h) = -(1 - h).transpose * (1 + h) := by
        simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one]
        calc
          (1 + h.transpose) * (1 - h) = 1 - h + h.transpose - h.transpose * h := by noncomm_ring
          _ = h.transpose - h := by rw [hh.1]; noncomm_ring
          _ = h.transpose * h - 1 + h.transpose - h := by rw [hh.1]; noncomm_ring
          _ = -(1 - h.transpose) * (1 + h) := by noncomm_ring
      rw [← mul_assoc, h1, mul_assoc, hmul, mul_one]
    have hu' : IsUnit (1 + h).transpose.det := by rwa [Matrix.det_transpose]
    have hstep := congrArg ((1 + h).transpose⁻¹ * ·) hrel
    rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu', one_mul, Matrix.mul_neg] at hstep
    simpa only [Y, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, neg_eq_iff_eq_neg] using
      hstep.symm
  have honeY : 1 + Y = (2 : K) • (1 + h)⁻¹ := by
    have h2 : (1 + Y) * (1 + h) = (2 : K) • 1 := by
      simp only [Y, add_mul, one_mul, mul_assoc, hinv_mul, mul_one]
      ext i j; simp; ring
    have := congrArg (· * (1 + h)⁻¹) h2
    simpa [mul_assoc, hmul] using this
  have hdetY : (1 + Y).det ≠ 0 := by
    rw [honeY, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_of_isUnit hu]
    exact mul_ne_zero (pow_ne_zero 8 two_ne_zero) (Units.ne_zero _)
  have hYeq : Y = skewMat (fun p => Y p.1.1 p.1.2) :=
    skewMat_of_transpose_eq_neg Y hYt fun r hr => (mul_eq_zero.mp hr).resolve_left two_ne_zero
  refine ⟨fun p => Y p.1.1 p.1.2, hYeq ▸ hdetY, ?_⟩
  rw [← hYeq, cayleyMat]
  have h1mY : 1 - Y = (2 : K) • (h * (1 + h)⁻¹) := by
    have h2 : (1 - Y) * (1 + h) = (2 : K) • h := by
      simp only [Y, sub_mul, one_mul, mul_assoc, hinv_mul, mul_one]
      ext i j
      simp
      ring
    have := congrArg (· * (1 + h)⁻¹) h2
    simpa [mul_assoc, hmul] using this
  have hinv1Y : (1 + Y)⁻¹ = (2 : K)⁻¹ • (1 + h) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [honeY, smul_mul_smul_comm, mul_inv_cancel₀ two_ne_zero, hinv_mul, one_smul]
  rw [h1mY, hinv1Y, smul_mul_smul_comm, mul_inv_cancel₀ two_ne_zero, one_smul, mul_assoc,
    hinv_mul, mul_one]

lemma proj_onto_sub {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) : ∃ p : V →ₗ[K] S, ∀ x : S, p x.1 = x := by
  obtain ⟨C, hC⟩ := S.exists_isCompl
  let e : (S × C) ≃ₗ[K] V := S.prodEquivOfIsCompl C hC
  refine ⟨(LinearMap.fst K S C).comp e.symm.toLinearMap, fun x => ?_⟩
  have hx : e (x, 0) = x.1 := by simp [e]
  have he : e.symm x.1 = (x, 0) := e.injective (by rw [e.apply_symm_apply, hx])
  simp [he]

lemma bilin_finrank_orth_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hsym : B.IsSymm) (S : Submodule K V) :
    Module.finrank K (B.orthogonal S) + Module.finrank K S = Module.finrank K V := by
  let res : V →ₗ[K] Module.Dual K S :=
    { toFun := fun v => (B v).comp S.subtype
      map_add' := fun u v => by ext x; simp
      map_smul' := fun c v => by ext x; simp }
  have hker : LinearMap.ker res = B.orthogonal S := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, res,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.BilinForm.mem_orthogonal_iff]
    exact ⟨fun h x hx => (hsym.eq x v).trans (h ⟨x, hx⟩),
      fun h ⟨x, hx⟩ => (hsym.eq v x).trans (h x hx)⟩
  have hsurj : Function.Surjective res := by
    intro φ
    obtain ⟨pr, hpr⟩ := proj_onto_sub S
    let φExt : Module.Dual K V := φ.comp pr
    have hbinj : Function.Injective B := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v hv =>
      hnd v fun w => LinearMap.congr_fun hv w)
    have hbsurj : Function.Surjective B :=
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
        rw [LinearMap.finrank_range_of_inj hbinj, Subspace.dual_finrank_eq]))
    obtain ⟨v, hv⟩ := hbsurj φExt
    refine ⟨v, LinearMap.ext fun x => ?_⟩
    change B v x.1 = φ x
    rw [hv]; simp [φExt, hpr x]
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    add_comm] at hrn
  exact hrn

lemma det_eq_restrict_mul_quotient {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (S : Submodule K V) (hS : ∀ x ∈ S, f x ∈ S) :
    LinearMap.det f = LinearMap.det (f.restrict hS) *
      LinearMap.det (Submodule.mapQ S S f hS) := by
  obtain ⟨C, hC⟩ := S.exists_isCompl
  let bS := Module.finBasis K S
  let bC := Module.finBasis K C
  let eSC : (S × C) ≃ₗ[K] V := S.prodEquivOfIsCompl C hC
  let bV : Module.Basis (Fin (Module.finrank K S) ⊕ Fin (Module.finrank K C)) K V :=
    (bS.prod bC).map eSC
  let eCQ : C ≃ₗ[K] (V ⧸ S) := (S.quotientEquivOfIsCompl C hC).symm
  let bQ : Module.Basis (Fin (Module.finrank K C)) K (V ⧸ S) := bC.map eCQ
  let M := LinearMap.toMatrix bV bV f
  have hzero : ∀ (j : Fin (Module.finrank K S)) (i : Fin (Module.finrank K C)),
      M (Sum.inr i) (Sum.inl j) = 0 := by
    intro j i
    have hbv : bV (Sum.inl j) = (bS j).1 := by simp [bV, eSC, Module.Basis.prod_apply]
    have hmem : f (bV (Sum.inl j)) ∈ S := hbv ▸ hS _ (bS j).2
    have hrep : eSC.symm (f (bV (Sum.inl j))) = (⟨f (bV (Sum.inl j)), hmem⟩, 0) :=
      eSC.injective (by rw [eSC.apply_symm_apply]; simp [eSC])
    simp only [M, LinearMap.toMatrix_apply, bV, Module.Basis.map_repr,
      LinearEquiv.trans_apply, hrep, Module.Basis.prod_repr_inr,
      map_zero, Finsupp.zero_apply]
  have h11 : Matrix.of (fun i j => M (Sum.inl i) (Sum.inl j)) =
      LinearMap.toMatrix bS bS (f.restrict hS) := by
    ext i j
    have hbv : bV (Sum.inl j) = (bS j).1 := by simp [bV, eSC, Module.Basis.prod_apply]
    have hmem : f (bV (Sum.inl j)) ∈ S := hbv ▸ hS _ (bS j).2
    have hrep : eSC.symm (f (bV (Sum.inl j))) = (⟨f (bV (Sum.inl j)), hmem⟩, 0) :=
      eSC.injective (by rw [eSC.apply_symm_apply]; simp [eSC])
    simp only [Matrix.of_apply, M, LinearMap.toMatrix_apply, bV, Module.Basis.map_repr,
      LinearEquiv.trans_apply, hrep, Module.Basis.prod_repr_inl]
    have harg : (⟨f (bV (Sum.inl j)), hmem⟩ : S) = (f.restrict hS) (bS j) := by
      apply Subtype.ext; change f (bV (Sum.inl j)) = f (bS j).1; rw [hbv]
    rw [harg]
  have h22 : Matrix.of (fun i j => M (Sum.inr i) (Sum.inr j)) =
      LinearMap.toMatrix bQ bQ (Submodule.mapQ S S f hS) := by
    ext i j
    have hbv : bV (Sum.inr j) = (bC j).1 := by simp [bV, eSC, Module.Basis.prod_apply]
    let p := eSC.symm (f (bV (Sum.inr j)))
    have hp : (p.1 : V) + (p.2 : V) = f (bC j).1 := by
      have := eSC.apply_symm_apply (f (bV (Sum.inr j)))
      simpa [p, eSC, hbv] using this
    have hmk : Submodule.Quotient.mk (p := S) (f (bC j).1) = eCQ p.2 := by
      have h1 : eCQ p.2 = Submodule.Quotient.mk (p.2 : V) := rfl
      rw [h1, ← hp, Submodule.Quotient.eq, add_sub_cancel_right]; exact p.1.2
    have hbq : bQ j = Submodule.Quotient.mk (bC j).1 := by simp [bQ]; rfl
    simp only [Matrix.of_apply, M, LinearMap.toMatrix_apply, hbq, bV, bQ, Module.Basis.map_repr,
      LinearEquiv.trans_apply, Module.Basis.prod_repr_inr]
    change bC.repr p.2 i = bC.repr (eCQ.symm (Submodule.Quotient.mk (f (bC j).1))) i
    rw [hmk, eCQ.symm_apply_apply]
  have hfb : M = Matrix.fromBlocks
      (LinearMap.toMatrix bS bS (f.restrict hS)) (Matrix.of fun i j => M (Sum.inl i) (Sum.inr j))
      0 (LinearMap.toMatrix bQ bQ (Submodule.mapQ S S f hS)) := by
    ext (i | i) (j | j)
    · exact congrFun (congrFun h11 i) j
    · rfl
    · exact hzero j i
    · exact congrFun (congrFun h22 i) j
  have hdm : LinearMap.det f = M.det := (LinearMap.det_toMatrix bV f).symm
  rw [hdm, hfb, Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- On any finite-dimensional non-degenerate symmetric bilinear space of even dimension over a
field of characteristic `0`, any orthogonal automorphism with determinant `1` has an
even-dimensional `(-1)`-eigenspace. -/
lemma even_finrank_neg_one_eigenspace {K : Type*} [Field K] [CharZero K] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = 2 * m →
      ∀ (B : LinearMap.BilinForm K V),
        B.IsSymm →
        (∀ x, (∀ y, B x y = 0) → x = 0) →
        ∀ (f : V →ₗ[K] V),
          (∀ x y, B (f x) (f y) = B x y) →
          LinearMap.det f = 1 →
          Even (Module.finrank K (LinearMap.ker (LinearMap.id + f))) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ hdim _ _ _ f _ _
    have hle := Submodule.finrank_le (LinearMap.ker (LinearMap.id + f))
    rw [hdim, mul_zero, Nat.le_zero] at hle
    rw [hle]
    exact Even.zero
  | succ m ih =>
    intro V _ _ _ hdim B hsym hnd f hB hdet
    let g : V →ₗ[K] V := LinearMap.id + f
    let W : Submodule K V := LinearMap.ker g
    have hf_inj : Function.Injective f := by
      let b0 := Module.finBasis K V
      let M0 := LinearMap.toMatrix b0 b0 f
      have hM0 : IsUnit M0 := (Matrix.isUnit_iff_isUnit_det M0).mpr
        (by rw [LinearMap.det_toMatrix, hdet]; exact isUnit_one)
      obtain ⟨uM, huM⟩ := hM0
      intro x y hxy
      have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hmv := LinearMap.toMatrix_mulVec_repr b0 b0 f (x - y)
      change M0 *ᵥ (fun i => b0.repr (x - y) i) = _ at hmv
      rw [h0, map_zero] at hmv
      have hvec : (fun i => b0.repr (x - y) i) = 0 := by
        have := congrArg (uM⁻¹.val *ᵥ ·) hmv
        rw [← huM, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
        exact this.trans (by ext i; simp [Matrix.mulVec, dotProduct])
      exact sub_eq_zero.mp (b0.repr.injective (by
        rw [map_zero]; ext i; exact congrFun hvec i))
    have hf_bij : Function.Bijective f :=
      ⟨hf_inj, LinearMap.injective_iff_surjective.mp hf_inj⟩
    let fEquiv : V ≃ₗ[K] V := LinearEquiv.ofBijective f hf_bij
    have hW_apply : ∀ w ∈ W, f w = -w := fun w hw => eq_neg_of_add_eq_zero_right hw
    have hW_inv : ∀ w ∈ W, fEquiv.symm w = -w := fun w hw => by
      apply hf_inj
      have h1 : f (fEquiv.symm w) = w := fEquiv.apply_symm_apply w
      rw [h1, map_neg, hW_apply w hw, neg_neg]
    have hrange_le_orth : LinearMap.range g ≤ B.orthogonal W := by
      rintro _ ⟨u, rfl⟩ w hw
      change B w (u + f u) = 0
      have hfw : f (fEquiv.symm w) = w := fEquiv.apply_symm_apply w
      rw [map_add]
      conv in B w (f u) => rw [← hfw]
      rw [hB, hW_inv w hw, map_neg, LinearMap.neg_apply, add_neg_cancel]
    have horth_eq_range : B.orthogonal W = LinearMap.range g := by
      refine (Submodule.eq_of_le_of_finrank_eq hrange_le_orth ?_).symm
      have hrn : Module.finrank K (LinearMap.range g) + Module.finrank K W =
          Module.finrank K V := LinearMap.finrank_range_add_finrank_ker g
      have horth := bilin_finrank_orth_add hnd hsym W
      omega
    -- Helper: split off a 2-dim non-degenerate subspace U ≤ W.
    have split_two : ∀ (w₀ w₁ : V), w₀ ∈ W → w₁ ∈ W →
        B w₀ w₀ * B w₁ w₁ - B w₀ w₁ * B w₀ w₁ ≠ 0 → Even (Module.finrank K W) := by
      intro w₀ w₁ hw₀ hw₁ hdisc
      let U : Submodule K V := Submodule.span K {w₀, w₁}
      have hUle : U ≤ W := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl) <;> assumption
      have hli : LinearIndependent K ![w₀, w₁] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hb0 : c 0 * B w₀ w₀ + c 1 * B w₁ w₀ = 0 := by
          simpa using congrArg (fun z => B z w₀) hc
        have hb1 : c 0 * B w₀ w₁ + c 1 * B w₁ w₁ = 0 := by
          simpa using congrArg (fun z => B z w₁) hc
        rw [hsym.eq w₁ w₀] at hb0
        have hc0 : c 0 * (B w₀ w₀ * B w₁ w₁ - B w₀ w₁ * B w₀ w₁) = 0 := by
          linear_combination B w₁ w₁ * hb0 - B w₀ w₁ * hb1
        have hc1 : c 1 * (B w₀ w₀ * B w₁ w₁ - B w₀ w₁ * B w₀ w₁) = 0 := by
          linear_combination B w₀ w₀ * hb1 - B w₀ w₁ * hb0
        intro i
        fin_cases i
        · exact (mul_eq_zero.mp hc0).resolve_right hdisc
        · exact (mul_eq_zero.mp hc1).resolve_right hdisc
      have hdimU : Module.finrank K U = 2 := by
        have h1 := finrank_span_eq_card hli
        have hr : Set.range ![w₀, w₁] = {w₀, w₁} := by
          ext z; simp; tauto
        rw [hr] at h1; exact h1
      have hdisj : Disjoint U (B.orthogonal U) := by
        rw [Submodule.disjoint_def]
        intro x hxU hxO
        rw [Submodule.mem_span_pair] at hxU
        obtain ⟨a, b, rfl⟩ := hxU
        have hb0 : a * B w₀ w₀ + b * B w₁ w₀ = 0 := by
          have : B (a • w₀ + b • w₁) w₀ = 0 :=
            hsym.eq w₀ _ ▸ hxO w₀ (Submodule.subset_span (by simp))
          simpa using this
        have hb1 : a * B w₀ w₁ + b * B w₁ w₁ = 0 := by
          have : B (a • w₀ + b • w₁) w₁ = 0 :=
            hsym.eq w₁ _ ▸ hxO w₁ (Submodule.subset_span (by simp))
          simpa using this
        rw [hsym.eq w₁ w₀] at hb0
        have ha : a = 0 := (mul_eq_zero.mp
          (show a * (B w₀ w₀ * B w₁ w₁ - B w₀ w₁ * B w₀ w₁) = 0 by
            linear_combination B w₁ w₁ * hb0 - B w₀ w₁ * hb1)).resolve_right hdisc
        have hb : b = 0 := (mul_eq_zero.mp
          (show b * (B w₀ w₀ * B w₁ w₁ - B w₀ w₁ * B w₀ w₁) = 0 by
            linear_combination B w₀ w₀ * hb1 - B w₀ w₁ * hb0)).resolve_right hdisc
        simp [ha, hb]
      let U' : Submodule K V := B.orthogonal U
      have hdimU' : Module.finrank K U' = 2 * m := by
        have hsum := bilin_finrank_orth_add hnd hsym U
        change Module.finrank K U' + Module.finrank K U = Module.finrank K V at hsum
        omega
      have hsup : U ⊔ U' = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq U U'
          rw [hdisj.eq_bot, finrank_bot, add_zero, hdimU, hdimU'] at h1
          omega)
      have hUinv : ∀ x ∈ U, f x ∈ U := fun x hx => by
        rw [hW_apply x (hUle hx)]
        exact U.neg_mem hx
      have hU'inv : ∀ y ∈ U', f y ∈ U' := by
        intro y hy u hu
        have : f (-u) = u := by rw [map_neg, hW_apply u (hUle hu), neg_neg]
        rw [← this, hB, map_neg, LinearMap.neg_apply, neg_eq_zero]
        exact hy u hu
      let fU : U →ₗ[K] U := f.restrict hUinv
      let fU' : U' →ₗ[K] U' := f.restrict hU'inv
      have hfU_eq : fU = -LinearMap.id := by
        ext ⟨u, hu⟩
        exact hW_apply u (hUle hu)
      have hdetU : LinearMap.det fU = 1 := by
        rw [hfU_eq, ← neg_one_smul K (LinearMap.id : U →ₗ[K] U), LinearMap.det_smul,
          LinearMap.det_id, hdimU]
        norm_num
      have hdet_prod : LinearMap.det f = LinearMap.det fU * LinearMap.det fU' := by
        let e : (U × U') ≃ₗ[K] V :=
          LinearEquiv.ofBijective (U.subtype.coprod U'.subtype)
            ⟨by
              intro ⟨a, b⟩ ⟨a', b'⟩ hab
              change (a : V) + b = a' + b' at hab
              have heq : (a - a' : V) = (b' - b : V) := by
                calc (a : V) - a' = (a + b) - b - a' := by abel
                  _ = (a' + b') - b - a' := by rw [hab]
                  _ = b' - b := by abel
              have ha0 : (a - a' : V) = 0 := Submodule.disjoint_def.mp hdisj _ (a - a').2
                (heq ▸ (b' - b).2)
              have hb0 : (b' - b : V) = 0 := heq ▸ ha0
              exact Prod.ext (Subtype.ext (sub_eq_zero.mp ha0))
                (Subtype.ext (sub_eq_zero.mp hb0).symm),
              fun v => by
                have hv : v ∈ U ⊔ U' := hsup ▸ Submodule.mem_top
                obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
                exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
        have hconj : e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap = fU.prodMap fU' := by
          apply LinearMap.ext
          intro ⟨a, b⟩
          apply e.injective
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
          change f ((a : V) + (b : V)) = (f a.1 : V) + (f b.1 : V)
          exact map_add f a.1 b.1
        have hdc := LinearMap.det_conj f e.symm
        change LinearMap.det (e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap) = LinearMap.det f at hdc
        rw [← hdc, hconj, LinearMap.det_prodMap]
      have hdetU' : LinearMap.det fU' = 1 := by
        rw [hdet, hdetU, one_mul] at hdet_prod
        exact hdet_prod.symm
      let BU' : LinearMap.BilinForm K U' := B.restrict U'
      have hsymU' : BU'.IsSymm := ⟨fun x y => hsym.eq x.1 y.1⟩
      have hndU' : ∀ x : U', (∀ z : U', BU' x z = 0) → x = 0 := by
        intro ⟨y, hy⟩ hy0
        ext
        refine hnd y fun v => ?_
        have hv : v ∈ U ⊔ U' := hsup ▸ Submodule.mem_top
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add, hsym.eq y a, hy a ha, zero_add]
        exact hy0 ⟨b, hb⟩
      have heven' := ih hdimU' BU' hsymU' hndU' fU' (fun x y => hB x.1 y.1) hdetU'
      let kerU' := LinearMap.ker (LinearMap.id + fU')
      have hmap : Submodule.map U'.subtype kerU' = W ⊓ U' := by
        ext v
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨y, hy⟩, hyk, rfl⟩
          exact ⟨congrArg Subtype.val hyk, hy⟩
        · rintro ⟨hvk, hvU'⟩
          exact ⟨⟨v, hvU'⟩, Subtype.ext hvk, rfl⟩
      have hdim_ker : Module.finrank K kerU' = Module.finrank K (W ⊓ U' : Submodule K V) := by
        rw [← hmap, Submodule.finrank_map_subtype_eq]
      have hWsplit : U ⊔ (W ⊓ U') = W := by
        refine le_antisymm (sup_le hUle inf_le_left) fun w hw => ?_
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : w ∈ U ⊔ U')
        have hbW : b ∈ W := by
          have : a + b - a ∈ W := W.sub_mem hw (hUle ha)
          simpa using this
        exact Submodule.mem_sup.mpr ⟨a, ha, b, ⟨hbW, hb⟩, rfl⟩
      have hWsum := Submodule.finrank_sup_add_finrank_inf_eq U (W ⊓ U')
      have hWinf : U ⊓ (W ⊓ U') = ⊥ :=
        eq_bot_iff.mpr (le_trans (inf_le_inf_left U inf_le_right) hdisj.le_bot)
      rw [hWsplit, hWinf, finrank_bot, add_zero, hdimU, ← hdim_ker] at hWsum
      change Module.finrank K (LinearMap.ker (LinearMap.id + f)) =
        2 + Module.finrank K kerU' at hWsum
      rw [hWsum]
      exact Even.add even_two heven'
    by_cases hW0 : W = ⊥
    · change Even (Module.finrank K W)
      rw [hW0, finrank_bot K V]
      exact Even.zero
    by_cases hiso : ∃ w₀ ∈ W, w₀ ≠ 0 ∧ B w₀ w₀ = 0
    · obtain ⟨w₀, hw₀, hw₀nz, hw₀0⟩ := hiso
      by_cases hmem : w₀ ∈ LinearMap.range g
      · -- Jordan reduction to `(K w₀)⊥ ⧸ (K w₀)` of dimension `2m`.
        obtain ⟨u₀, hu₀⟩ := hmem
        have hbu₀ : B u₀ w₀ = 0 := by
          have h1 : B (f u₀) (f u₀) = B u₀ u₀ := hB u₀ u₀
          have hfu : f u₀ = w₀ - u₀ := eq_sub_of_add_eq' hu₀
          rw [hfu] at h1
          simp only [map_sub, LinearMap.sub_apply, hw₀0, hsym.eq w₀ u₀] at h1
          exact (mul_eq_zero.mp (show (2 : K) * B u₀ w₀ = 0 by linear_combination -h1)).resolve_left
            two_ne_zero
        let L : Submodule K V := Submodule.span K {w₀}
        let L' : Submodule K V := B.orthogonal L
        have hdimL : Module.finrank K L = 1 := finrank_span_singleton hw₀nz
        have hdimL' : Module.finrank K L' = 2 * m + 1 := by
          have hsum := bilin_finrank_orth_add hnd hsym L
          change Module.finrank K L' + Module.finrank K L = Module.finrank K V at hsum
          omega
        have hLleL' : L ≤ L' := by
          rw [Submodule.span_le, Set.singleton_subset_iff]
          intro x hx
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          change B (c • w₀) w₀ = 0; simp [hw₀0]
        have hu₀L' : u₀ ∈ L' := by
          intro x hx
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          change B (c • w₀) u₀ = 0; simp [hsym.eq w₀ u₀, hbu₀]
        have hWleL' : W ≤ L' := by
          intro w hw x hx
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          have hw₀_orth : w₀ ∈ B.orthogonal W := by rw [horth_eq_range]; exact ⟨u₀, hu₀⟩
          have hor : B w w₀ = 0 := hw₀_orth w hw
          change B (c • w₀) w = 0; simp [hsym.eq w₀ w, hor]
        let Lsub : Submodule K L' := L.comap L'.subtype
        have hmapLsub : Submodule.map L'.subtype Lsub = L :=
          Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])
        have hdimLsub : Module.finrank K Lsub = 1 := by
          rw [← hdimL, ← hmapLsub, Submodule.finrank_map_subtype_eq]
        let Q := L' ⧸ Lsub
        have hdimQ : Module.finrank K Q = 2 * m := by
          have hq := Submodule.finrank_quotient_add_finrank Lsub
          change Module.finrank K Q + Module.finrank K Lsub = Module.finrank K L' at hq
          omega
        have hL'inv : ∀ y ∈ L', f y ∈ L' := by
          intro y hy x hx
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          have hfw : f (-w₀) = w₀ := by rw [map_neg, hW_apply w₀ hw₀, neg_neg]
          change B (c • w₀) (f y) = 0
          have hy0 : B w₀ y = 0 := hy w₀ (Submodule.mem_span_singleton_self w₀)
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hfw, hB, map_neg,
            LinearMap.neg_apply, hy0, neg_zero, mul_zero]
        have hLsub_inv : ∀ x ∈ Lsub, (f.restrict hL'inv) x ∈ Lsub := by
          rintro ⟨x, hx'⟩ hxL
          change f x ∈ L
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
          rw [map_smul, hW_apply w₀ hw₀, smul_neg]
          exact L.neg_mem (Submodule.smul_mem L c (Submodule.mem_span_singleton_self w₀))
        let fL' : L' →ₗ[K] L' := f.restrict hL'inv
        let fQ : Q →ₗ[K] Q := Submodule.mapQ Lsub Lsub fL' hLsub_inv
        have hdetL' : LinearMap.det f = LinearMap.det fL' * (-1) := by
          have hL'lt : L' < ⊤ := by
            rw [lt_top_iff_ne_top]; intro htop
            rw [htop, finrank_top] at hdimL'
            omega
          obtain ⟨z₀, _, hz₀⟩ := SetLike.exists_of_lt hL'lt
          have hbz : B z₀ w₀ ≠ 0 := fun h0 => hz₀ (by
            intro x hx
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
            simp [hsym.eq w₀ z₀, h0])
          have hfbar : f z₀ + z₀ ∈ L' := by
            intro x hx
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
            have h1 : B w₀ (f z₀ + z₀) = B (f (-w₀)) (f z₀) + B w₀ z₀ := by
              rw [map_add, map_neg, hW_apply w₀ hw₀, neg_neg]
            rw [hB, map_neg, LinearMap.neg_apply, neg_add_cancel] at h1
            simp [h1]
          let fQuot : (V ⧸ L') →ₗ[K] (V ⧸ L') := Submodule.mapQ L' L' f fun y hy => hL'inv y hy
          have hfQuot_eq : fQuot = -LinearMap.id := by
            apply LinearMap.ext; intro qv
            obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L' qv
            have hc : v - (B v w₀ / B z₀ w₀) • z₀ ∈ L' := by
              intro x hx
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
              simp only [map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul]
              rw [hsym.eq w₀ v, hsym.eq w₀ z₀]
              field_simp [hbz]; ring
            have hv : Submodule.Quotient.mk (p := L') v =
                (B v w₀ / B z₀ w₀) • Submodule.Quotient.mk z₀ := by
              rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
              simpa using L'.neg_mem hc
            rw [hv, map_smul, map_smul]
            congr 1
            change Submodule.Quotient.mk (p := L') (f z₀) = -Submodule.Quotient.mk z₀
            rw [← Submodule.Quotient.mk_neg, Submodule.Quotient.eq, sub_neg_eq_add]
            exact hfbar
          have hdimQuot : Module.finrank K (V ⧸ L') = 1 := by
            have hq := Submodule.finrank_quotient_add_finrank L'
            omega
          have hdetQuot : LinearMap.det fQuot = -1 := by
            rw [hfQuot_eq, ← neg_one_smul K (LinearMap.id : (V ⧸ L') →ₗ[K] (V ⧸ L')),
              LinearMap.det_smul, LinearMap.det_id, hdimQuot]
            norm_num
          rw [det_eq_restrict_mul_quotient f L' hL'inv, hdetQuot]
        have hdetLsub : LinearMap.det (fL'.restrict hLsub_inv) = -1 := by
          have heq : fL'.restrict hLsub_inv = -LinearMap.id := by
            ext ⟨⟨x, hx'⟩, hxL⟩
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
            change f (c • w₀) = -(c • w₀); rw [map_smul]
            rw [hW_apply w₀ hw₀, smul_neg]
          rw [heq, ← neg_one_smul K (LinearMap.id : Lsub →ₗ[K] Lsub),
            LinearMap.det_smul, LinearMap.det_id, hdimLsub]
          norm_num
        have hdetQ : LinearMap.det fQ = 1 := by
          have h1 := det_eq_restrict_mul_quotient fL' Lsub hLsub_inv
          change LinearMap.det fL' = LinearMap.det (fL'.restrict hLsub_inv) * LinearMap.det fQ at h1
          rw [hdet, h1, hdetLsub] at hdetL'
          linear_combination -hdetL'
        let BQ1 : L' →ₗ[K] Q →ₗ[K] K :=
          { toFun := fun x => Submodule.liftQ Lsub ((B.restrict L') x) (by
              rintro ⟨y, hy'⟩ hyL
              change B x.1 y = 0
              rw [hsym.eq]; exact x.2 y hyL)
            map_add' := fun x₁ x₂ => LinearMap.ext fun q => by
              obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Lsub q
              change B (x₁.1 + x₂.1) y.1 = B x₁.1 y.1 + B x₂.1 y.1; simp
            map_smul' := fun c x => LinearMap.ext fun q => by
              obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Lsub q
              change B (c • x.1) y.1 = c * B x.1 y.1; simp }
        let BQ : LinearMap.BilinForm K Q :=
          Submodule.liftQ Lsub BQ1 (by
            intro x hxL
            rw [LinearMap.mem_ker]
            refine LinearMap.ext fun q => ?_
            obtain ⟨⟨y, hy'⟩, rfl⟩ := Submodule.Quotient.mk_surjective Lsub q
            exact hy' x.1 hxL)
        have hsymQ : BQ.IsSymm := ⟨fun q₁ q₂ => by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Lsub q₁
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Lsub q₂
          exact hsym.eq x.1 y.1⟩
        have hndQ : ∀ q : Q, (∀ q' : Q, BQ q q' = 0) → q = 0 := by
          intro q hq
          obtain ⟨⟨x, hx'⟩, rfl⟩ := Submodule.Quotient.mk_surjective Lsub q
          rw [Submodule.Quotient.mk_eq_zero]
          change x ∈ L
          have hxLL : x ∈ B.orthogonal L' := fun y hy => by
            have : B x y = 0 := hq (Submodule.Quotient.mk ⟨y, hy⟩)
            rwa [hsym.eq]
          have hLL : B.orthogonal L' = L := by
            refine (Submodule.eq_of_le_of_finrank_eq (fun z hz y hy => by
              rw [hsym.eq]; exact hy z hz) ?_).symm
            have hsum := bilin_finrank_orth_add hnd hsym L'
            omega
          exact hLL ▸ hxLL
        have hBQ : ∀ q₁ q₂, BQ (fQ q₁) (fQ q₂) = BQ q₁ q₂ := by
          intro q₁ q₂
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Lsub q₁
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Lsub q₂
          exact hB x.1 y.1
        have hevenQ := ih hdimQ BQ hsymQ hndQ fQ hBQ hdetQ
        -- Relate `finrank ker(id + fQ)` to `finrank W`.
        let kerQ := LinearMap.ker (LinearMap.id + fQ)
        let P : Submodule K L' := kerQ.comap (Submodule.mkQ Lsub)
        have hLleP : Lsub ≤ P := fun x hx => by
          change ((LinearMap.id : Q →ₗ[K] Q) + fQ) (Submodule.Quotient.mk x) = 0
          rw [(Submodule.Quotient.mk_eq_zero Lsub).mpr hx, map_zero]
        have hdimP : Module.finrank K P = Module.finrank K kerQ + 1 := by
          have hmapP : P.map (Submodule.mkQ Lsub) = kerQ :=
            Submodule.map_comap_eq_self (fun q _ => Submodule.Quotient.mk_surjective Lsub q)
          have hrn := LinearMap.finrank_range_add_finrank_ker ((Submodule.mkQ Lsub).domRestrict P)
          have hrg : LinearMap.range ((Submodule.mkQ Lsub).domRestrict P) = kerQ := by
            rw [LinearMap.range_domRestrict, hmapP]
          have hkr : Module.finrank K (LinearMap.ker ((Submodule.mkQ Lsub).domRestrict P)) =
              Module.finrank K Lsub := by
            let iso : Lsub ≃ₗ[K] LinearMap.ker ((Submodule.mkQ Lsub).domRestrict P) :=
              { toFun := fun x => ⟨⟨x.1, hLleP x.2⟩,
                  (Submodule.Quotient.mk_eq_zero Lsub).mpr x.2⟩
                invFun := fun y => ⟨y.1.1, (Submodule.Quotient.mk_eq_zero Lsub).mp y.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            exact iso.finrank_eq.symm
          rw [hrg, hkr, hdimLsub] at hrn
          exact hrn.symm
        let u₀' : L' := ⟨u₀, hu₀L'⟩
        let Wsub : Submodule K L' := W.comap L'.subtype
        have hdimWsub : Module.finrank K Wsub = Module.finrank K W := by
          have hm : Wsub.map L'.subtype = W :=
            Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])
          rw [← hm, Submodule.finrank_map_subtype_eq]
        have hPeq : P = Wsub ⊔ Submodule.span K {u₀'} := by
          ext ⟨y, hy'⟩
          simp only [P, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.add_apply,
            LinearMap.id_apply, kerQ]
          change Submodule.mkQ Lsub ⟨y + f y, L'.add_mem hy' (hL'inv y hy')⟩ = 0 ↔ _
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change y + f y ∈ L ↔ _
          refine ⟨fun hL => ?_, fun hsup => ?_⟩
          · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hL
            refine Submodule.mem_sup.mpr ⟨⟨y - c • u₀, L'.sub_mem hy' (L'.smul_mem c hu₀L')⟩, ?_,
              c • u₀', Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
                Subtype.ext (sub_add_cancel y (c • u₀))⟩
            change g (y - c • u₀) = 0
            rw [map_sub, map_smul, hu₀]
            exact sub_eq_zero.mpr hc.symm
          · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsup
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
            have hy : y = a.1 + c • u₀ := (congrArg Subtype.val hab).symm
            change g y ∈ L
            have ha0 : g a.1 = 0 := ha
            rw [hy, map_add, ha0, zero_add, map_smul, hu₀]
            exact Submodule.smul_mem L c (Submodule.mem_span_singleton_self w₀)
        have hu₀notW : u₀' ∉ Wsub := by
          intro hmemW
          have : g u₀ = 0 := hmemW
          exact hw₀nz (hu₀ ▸ this)
        have hdisjW : Wsub ⊓ Submodule.span K {u₀'} = ⊥ := by
          rw [eq_bot_iff]
          intro x ⟨hxW, hxS⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxS
          by_cases hc : c = 0
          · simp [hc]
          · exact False.elim (hu₀notW (by simpa [hc] using Wsub.smul_mem c⁻¹ hxW))
        have hu₀nz : u₀' ≠ 0 := fun h0 => hu₀notW (h0 ▸ Wsub.zero_mem)
        have hsumP := Submodule.finrank_sup_add_finrank_inf_eq Wsub (Submodule.span K {u₀'})
        rw [← hPeq, hdisjW, finrank_bot, add_zero, finrank_span_singleton hu₀nz,
          hdimWsub, hdimP] at hsumP
        have heqW : Module.finrank K W = Module.finrank K kerQ := by omega
        exact heqW ▸ hevenQ
      · -- `w₀ ∉ range g = W⊥`, so `∃ w₁ ∈ W, B w₀ w₁ ≠ 0`.
        rw [← horth_eq_range] at hmem
        have : ∃ w₁ ∈ W, B w₁ w₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hmem hall
        obtain ⟨w₁, hw₁, hbw⟩ := this
        rw [hsym.eq w₁ w₀] at hbw
        refine split_two w₀ w₁ hw₀ hw₁ ?_
        rw [hw₀0, zero_mul, zero_sub, neg_ne_zero]
        exact mul_ne_zero hbw hbw
    · -- `W` is anisotropic and `W ≠ ⊥`.
      push Not at hiso
      obtain ⟨w₀, hw₀, hw₀nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
      have hbw₀ : B w₀ w₀ ≠ 0 := hiso w₀ hw₀ hw₀nz
      by_cases hsub : ∃ w₁ ∈ W, w₁ ≠ 0 ∧ B w₀ w₁ = 0
      · obtain ⟨w₁, hw₁, hw₁nz, hbw01⟩ := hsub
        have hbw₁ : B w₁ w₁ ≠ 0 := hiso w₁ hw₁ hw₁nz
        refine split_two w₀ w₁ hw₀ hw₁ ?_
        rw [hbw01, mul_zero, sub_zero]
        exact mul_ne_zero hbw₀ hbw₁
      · -- Otherwise `finrank W = 1`, which contradicts `det(f|_{(K w₀)⊥}) = -1` in odd dim.
        push Not at hsub
        exfalso
        have hWspan : W = Submodule.span K {w₀} := by
          refine le_antisymm (fun w hw => ?_)
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀))
          let w₁ := w - (B w₀ w / B w₀ w₀) • w₀
          have hw₁W : w₁ ∈ W := W.sub_mem hw (W.smul_mem _ hw₀)
          have hbw₁ : B w₀ w₁ = 0 := by
            simp [w₁, div_mul_cancel₀ _ hbw₀]
          have hw₁0 : w₁ = 0 := by
            by_contra hnz
            exact hsub w₁ hw₁W hnz hbw₁
          rw [sub_eq_zero.mp hw₁0]
          exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
        let U' : Submodule K V := B.orthogonal W
        have hdisj : Disjoint W U' := by
          rw [Submodule.disjoint_def]
          intro x hxW hxU'
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hWspan ▸ hxW)
          have h0 : c * (c * B w₀ w₀) = 0 := by simpa using hxU' (c • w₀) hxW
          have hc0 : c = 0 := by
            rcases mul_eq_zero.mp h0 with hc | h0'
            · exact hc
            · exact (mul_eq_zero.mp h0').resolve_right hbw₀
          simp [hc0]
        have hdimW : Module.finrank K W = 1 := by rw [hWspan, finrank_span_singleton hw₀nz]
        have hdimU' : Module.finrank K U' = 2 * m + 1 := by
          have hsum := bilin_finrank_orth_add hnd hsym W
          change Module.finrank K U' + Module.finrank K W = Module.finrank K V at hsum
          omega
        have hsup : W ⊔ U' = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq W U'
            rw [hdisj.eq_bot, finrank_bot, add_zero, hdimW, hdimU'] at h1
            omega)
        have hWinv : ∀ x ∈ W, f x ∈ W := fun x hx => (hW_apply x hx) ▸ W.neg_mem hx
        have hU'inv : ∀ y ∈ U', f y ∈ U' := by
          intro y hy w hw
          have : f (-w) = w := by rw [map_neg, hW_apply w hw, neg_neg]
          rw [← this, hB, map_neg, LinearMap.neg_apply, neg_eq_zero]
          exact hy w hw
        let fW : W →ₗ[K] W := f.restrict hWinv
        let fU' : U' →ₗ[K] U' := f.restrict hU'inv
        have hdetW : LinearMap.det fW = -1 := by
          have heq : fW = -LinearMap.id := by ext ⟨w, hw⟩; exact hW_apply w hw
          rw [heq, ← neg_one_smul K (LinearMap.id : W →ₗ[K] W), LinearMap.det_smul,
            LinearMap.det_id, hdimW]
          norm_num
        let e : (W × U') ≃ₗ[K] V :=
          LinearEquiv.ofBijective (W.subtype.coprod U'.subtype)
            ⟨by
              intro ⟨a, b⟩ ⟨a', b'⟩ hab
              change (a : V) + b = a' + b' at hab
              have heq : (a - a' : V) = (b' - b : V) := by
                calc (a : V) - a' = (a + b) - b - a' := by abel
                  _ = (a' + b') - b - a' := by rw [hab]
                  _ = b' - b := by abel
              have ha0 : (a - a' : V) = 0 := Submodule.disjoint_def.mp hdisj _ (a - a').2
                (heq ▸ (b' - b).2)
              have hb0 : (b' - b : V) = 0 := heq ▸ ha0
              exact Prod.ext (Subtype.ext (sub_eq_zero.mp ha0))
                (Subtype.ext (sub_eq_zero.mp hb0).symm),
              fun v => by
                obtain ⟨a, ha, b, hb, hab⟩ :=
                  Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : v ∈ W ⊔ U')
                exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩
        have hconj : e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap = fW.prodMap fU' := by
          apply LinearMap.ext
          intro ⟨a, b⟩
          apply e.injective
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
          change f ((a : V) + (b : V)) = (f a.1 : V) + (f b.1 : V)
          exact map_add f a.1 b.1
        have hdetU' : LinearMap.det fU' = -1 := by
          have hdc := LinearMap.det_conj f e.symm
          change LinearMap.det (e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap) = LinearMap.det f at hdc
          have hp : LinearMap.det f = LinearMap.det fW * LinearMap.det fU' := by
            rw [← hdc, hconj, LinearMap.det_prodMap]
          rw [hdet, hdetW] at hp
          linear_combination hp
        -- On `U'`, `id + fU'` is injective, yet `det(id + fU') = -det(id + fU')`, contradiction.
        let BU' : LinearMap.BilinForm K U' := B.restrict U'
        have hndU' : ∀ x : U', (∀ z : U', BU' x z = 0) → x = 0 := by
          intro ⟨y, hy⟩ hy0
          ext
          refine hnd y fun v => ?_
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : v ∈ W ⊔ U')
          rw [map_add, hsym.eq y a, hy a ha, zero_add]
          exact hy0 ⟨b, hb⟩
        let bU' := Module.finBasis K U'
        let M : Matrix (Fin (Module.finrank K U')) (Fin (Module.finrank K U')) K :=
          LinearMap.toMatrix bU' bU' fU'
        let G : Matrix (Fin (Module.finrank K U')) (Fin (Module.finrank K U')) K :=
          LinearMap.BilinForm.toMatrix bU' BU'
        have hGdet : IsUnit G.det := isUnit_iff_ne_zero.mpr fun h0 => by
          obtain ⟨c, hcnz, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
          have hv0 : ∑ j, c j • bU' j = 0 := hndU' _ fun z => by
            have hz : z = ∑ i, bU'.repr z i • bU' i := (bU'.sum_repr z).symm
            rw [hz]
            simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hi := congrFun hc0 i
            simp only [Matrix.mulVec, dotProduct, G, LinearMap.BilinForm.toMatrix_apply,
              Pi.zero_apply] at hi
            have hsi : (∑ j, bU'.repr z i * (c j * BU' (bU' j) (bU' i))) =
                bU'.repr z i * ∑ j, BU' (bU' i) (bU' j) * c j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by
                have hs : BU' (bU' j) (bU' i) = BU' (bU' i) (bU' j) := hsym.eq _ _
                rw [hs]; ring
            rw [hsi, hi, mul_zero]
          exact hcnz (funext fun j => Fintype.linearIndependent_iff.mp bU'.linearIndependent c hv0
            j)
        have hMorth : M.transpose * G * M = G := by
          ext i j
          have h1 : fU' (bU' i) = ∑ k, M k i • bU' k := by
            simp only [M, LinearMap.toMatrix_apply]; exact (bU'.sum_repr (fU' (bU' i))).symm
          have h2 : fU' (bU' j) = ∑ l, M l j • bU' l := by
            simp only [M, LinearMap.toMatrix_apply]; exact (bU'.sum_repr (fU' (bU' j))).symm
          have hbi : BU' (fU' (bU' i)) (fU' (bU' j)) = G i j := by
            simp only [BU', fU', G, LinearMap.BilinForm.toMatrix_apply,
              LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
              LinearMap.restrict_apply]
            exact hB (bU' i).1 (bU' j).1
          rw [← hbi, h1, h2]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, G,
            LinearMap.BilinForm.toMatrix_apply, map_sum, map_smul, LinearMap.sum_apply,
            LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        have hMdet : M.det = -1 := by rwa [← LinearMap.det_toMatrix bU' fU'] at hdetU'
        have h1M : (1 + M).det ≠ 0 := by
          have htoM : 1 + M = LinearMap.toMatrix bU' bU' (LinearMap.id + fU') := by
            rw [map_add, LinearMap.toMatrix_id]
          rw [htoM, LinearMap.det_toMatrix]
          intro h0
          rw [← LinearMap.det_toMatrix bU'] at h0
          obtain ⟨c, hcnz, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
          let u : U' := ∑ j, c j • bU' j
          have hunz : u ≠ 0 := fun hu => hcnz (funext fun j =>
            Fintype.linearIndependent_iff.mp bU'.linearIndependent c hu j)
          have huk : ((LinearMap.id : U' →ₗ[K] U') + fU') u = 0 := by
            apply bU'.repr.injective
            rw [map_zero]
            have hrep : ∀ k, bU'.repr u k = c k := fun k => by
              simp [u, map_sum, map_smul, Finsupp.single_apply]
            ext j
            have htm := congrFun (LinearMap.toMatrix_mulVec_repr bU' bU'
              ((LinearMap.id : U' →ₗ[K] U') + fU') u) j
            have hc0j : ((LinearMap.toMatrix bU' bU'
              ((LinearMap.id : U' →ₗ[K] U') + fU')) *ᵥ c) j = 0 := congrFun hc0 j
            have hrc : (⇑(bU'.repr u)) = c := funext hrep
            rw [hrc, hc0j] at htm
            exact htm.symm
          obtain ⟨⟨y, hy⟩, hyk, hynz⟩ : ∃ x : U',
            ((LinearMap.id : U' →ₗ[K] U') + fU') x = 0 ∧ x ≠ 0 :=
            ⟨u, huk, hunz⟩
          have hyW : y ∈ W := by
            change y + f y = 0
            exact congrArg Subtype.val hyk
          exact hynz (Subtype.ext (Submodule.disjoint_def.mp hdisj y hyW hy))
        have hflip : ((1 + M).transpose * G * M).det = (G * (1 + M)).det := by
          congr 1
          rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, one_mul, add_mul,
            hMorth, mul_add, mul_one, add_comm]
        simp only [Matrix.det_mul, Matrix.det_transpose, hMdet] at hflip
        have h0 : (1 + M).det = 0 := by
          have : G.det * ((2 : K) * (1 + M).det) = 0 := by linear_combination -hflip
          exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hGdet.ne_zero)).resolve_left
            two_ne_zero
        exact h1M h0

lemma exists_skew_nondeg_on_ker {K : Type*} [Field K] [CharZero K] {h : Matrix (Fin 8) (Fin 8) K}
    (hh : IsStdSO h) :
    ∃ Y₀ : Matrix (Fin 8) (Fin 8) K, Y₀.transpose = -Y₀ ∧
      ∀ w ∈ (LinearMap.id + h.mulVecLin).ker,
        (∀ w' ∈ (LinearMap.id + h.mulVecLin).ker, dotProduct w' (Y₀ *ᵥ w) = 0) → w = 0 := by
  let B : LinearMap.BilinForm K (Fin 8 → K) :=
    Matrix.toBilin' (1 : Matrix (Fin 8) (Fin 8) K)
  have hBapply : ∀ x y : Fin 8 → K, B x y = dotProduct x y := fun x y => by
    simp [B, Matrix.toBilin'_apply']
  have hsym : B.IsSymm := ⟨fun x y => by simp [hBapply, dotProduct_comm]⟩
  have hnd : ∀ x : Fin 8 → K, (∀ y, B x y = 0) → x = 0 := fun x hx => by
    ext i
    simpa [hBapply, dotProduct, Pi.single_apply] using hx (Pi.single i 1)
  have hdim : Module.finrank K (Fin 8 → K) = 2 * 4 := by simp
  have heven := even_finrank_neg_one_eigenspace 4 hdim B hsym hnd h.mulVecLin
    (fun x y => by
      simp only [hBapply, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hh.1, Matrix.one_mulVec])
    (by
      rw [← LinearMap.det_toMatrix (Pi.basisFun K (Fin 8))]
      have htm : LinearMap.toMatrix (Pi.basisFun K (Fin 8)) (Pi.basisFun K (Fin 8)) h.mulVecLin =
          h := by ext a b; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [htm, hh.2])
  let W := LinearMap.ker (LinearMap.id + h.mulVecLin)
  obtain ⟨k, hk⟩ := heven
  have h2k : Module.finrank K W = 2 * k := by change Module.finrank K W = k + k at hk; omega
  let bW : Module.Basis (Fin (2 * k)) K W := (Module.finBasis K W).reindex (finCongr h2k)
  have hliW : LinearIndependent K (fun i : Fin (2 * k) => (bW i : Fin 8 → K)) :=
    bW.linearIndependent.map' W.subtype W.ker_subtype
  -- Dual functionals `φ i : (Fin 8 → K) →ₗ[K] K` with `φ i (bW j) = δ_{ij}`.
  let fW : W →ₗ[K] (Fin (2 * k) → K) := bW.equivFun.toLinearMap
  obtain ⟨fExt, hfExt⟩ : ∃ fExt : (Fin 8 → K) →ₗ[K] (Fin (2 * k) → K),
      fExt.comp W.subtype = fW := by
    obtain ⟨pr, hpr⟩ := proj_onto_sub W
    refine ⟨fW.comp pr, LinearMap.ext fun w => ?_⟩
    simp [hpr w]
  let u : Fin (2 * k) → (Fin 8 → K) := fun r j => fExt (Pi.single j 1) r
  have hu_dot : ∀ (r : Fin (2 * k)) (v : Fin 8 → K), dotProduct (u r) v = fExt v r := by
    intro r v
    have hv : v = ∑ j : Fin 8, v j • Pi.single j (1 : K) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hv]
    simp [map_sum, map_smul, dotProduct, u, mul_comm]
  have hu_bW : ∀ r s : Fin (2 * k), dotProduct (u r) (bW s).1 = if r = s then 1 else 0 := by
    intro r s
    rw [hu_dot]
    have : fExt (bW s).1 = fW (bW s) := LinearMap.congr_fun hfExt (bW s)
    rw [this]
    simp [fW, eq_comm]
  let Y₀ : Matrix (Fin 8) (Fin 8) K :=
    ∑ j : Fin k,
      let r0 : Fin (2 * k) := ⟨2 * j.1, by omega⟩
      let r1 : Fin (2 * k) := ⟨2 * j.1 + 1, by omega⟩
      Matrix.vecMulVec (u r0) (u r1) - Matrix.vecMulVec (u r1) (u r0)
  have hY₀t : Y₀.transpose = -Y₀ := by
    simp only [Y₀, Matrix.transpose_sum, Matrix.transpose_sub, Matrix.transpose_vecMulVec,
      ← Finset.sum_neg_distrib, neg_sub]
  have hY₀_nd : ∀ w ∈ W, (∀ w' ∈ W, dotProduct w' (Y₀ *ᵥ w) = 0) → w = 0 := by
    intro w hw hall
    let c : Fin (2 * k) → K := bW.equivFun ⟨w, hw⟩
    suffices ∀ s : Fin (2 * k), c s = 0 by
      have hw0 : (⟨w, hw⟩ : W) = 0 := bW.equivFun.injective (by ext s; simp [c, this s])
      exact congrArg Subtype.val hw0
    intro s
    have hdot : ∀ r : Fin (2 * k),
        dotProduct (bW r).1 (Y₀ *ᵥ w) =
          ∑ j : Fin k,
            ((if (⟨2 * j.1, by omega⟩ : Fin (2 * k)) = r then (1 : K) else 0) *
              c ⟨2 * j.1 + 1, by omega⟩ -
             (if (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) = r then (1 : K) else 0) *
              c ⟨2 * j.1, by omega⟩) := by
      intro r
      have hcw : ∀ t : Fin (2 * k), dotProduct (u t) w = c t := by
        intro t
        rw [hu_dot]
        have : fExt w = fW ⟨w, hw⟩ := LinearMap.congr_fun hfExt ⟨w, hw⟩
        rw [this]
        rfl
      simp only [Y₀, Matrix.sum_mulVec, Matrix.sub_mulVec, dotProduct_sum, dotProduct_sub]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hvmv : ∀ a b x y : Fin 8 → K,
          dotProduct x (Matrix.vecMulVec a b *ᵥ y) = dotProduct a x * dotProduct b y := by
        intro a b x y
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hvmv, hvmv, hu_bW, hu_bW, hcw, hcw]
    by_cases he : Even s.1
    · obtain ⟨m, hm⟩ := he
      let j₀ : Fin k := ⟨m, by omega⟩
      let r : Fin (2 * k) := ⟨2 * m + 1, by omega⟩
      have h0 := hall (bW r).1 (bW r).2
      rw [hdot r] at h0
      have hsum : (∑ j : Fin k,
          ((if (⟨2 * j.1, by omega⟩ : Fin (2 * k)) = r then (1 : K) else 0) *
            c ⟨2 * j.1 + 1, by omega⟩ -
           (if (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) = r then (1 : K) else 0) *
            c ⟨2 * j.1, by omega⟩)) = -c ⟨2 * m, by omega⟩ := by
        rw [Finset.sum_eq_single j₀]
        · have hne : (⟨2 * j₀.1, by omega⟩ : Fin (2 * k)) ≠ r := by
            intro h'; have := congrArg Fin.val h'; dsimp [j₀, r] at this; omega
          have heq : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * k)) = r := Fin.ext (by simp [j₀, r])
          simp [hne, heq, j₀]
        · intro j _ hjj₀
          have hne1 : (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ≠ r := by
            intro h'; have := congrArg Fin.val h'; dsimp [r] at this; omega
          have hne2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) ≠ r := by
            intro h'; apply hjj₀; apply Fin.ext
            have h'v : 2 * j.1 + 1 = 2 * m + 1 := congrArg Fin.val h'
            change j.1 = m; omega
          simp [hne1, hne2]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
      have hs : (⟨2 * m, by omega⟩ : Fin (2 * k)) = s := Fin.ext (by change 2 * m = s.1; omega)
      rw [hsum, hs, neg_eq_zero] at h0
      exact h0
    · rw [Nat.not_even_iff_odd] at he
      obtain ⟨m, hm⟩ := he
      let j₀ : Fin k := ⟨m, by omega⟩
      let r : Fin (2 * k) := ⟨2 * m, by omega⟩
      have h0 := hall (bW r).1 (bW r).2
      rw [hdot r] at h0
      have hsum : (∑ j : Fin k,
          ((if (⟨2 * j.1, by omega⟩ : Fin (2 * k)) = r then (1 : K) else 0) *
            c ⟨2 * j.1 + 1, by omega⟩ -
           (if (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) = r then (1 : K) else 0) *
            c ⟨2 * j.1, by omega⟩)) = c ⟨2 * m + 1, by omega⟩ := by
        rw [Finset.sum_eq_single j₀]
        · have heq : (⟨2 * j₀.1, by omega⟩ : Fin (2 * k)) = r := Fin.ext (by simp [j₀, r])
          have hne : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * k)) ≠ r := by
            intro h'; have := congrArg Fin.val h'; dsimp [j₀, r] at this; omega
          simp [heq, hne, j₀]
        · intro j _ hjj₀
          have hne1 : (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ≠ r := by
            intro h'; apply hjj₀; apply Fin.ext
            have h'v : 2 * j.1 = 2 * m := congrArg Fin.val h'
            change j.1 = m; omega
          have hne2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) ≠ r := by
            intro h'; have := congrArg Fin.val h'; dsimp [r] at this; omega
          simp [hne1, hne2]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
      have hs : (⟨2 * m + 1, by omega⟩ : Fin (2 * k)) = s :=
        Fin.ext (by change 2 * m + 1 = s.1; omega)
      rw [hsum, hs] at h0
      exact h0
  exact ⟨Y₀, hY₀t, hY₀_nd⟩

lemma poly_mat_exists_mulVec_eq_zero {K : Type*} [Field K]
    {M : Matrix (Fin 8) (Fin 8) (Polynomial K)} (hdet : M.det = 0) :
    ∃ q : Fin 8 → Polynomial K, (∃ i, q i ≠ 0) ∧ M *ᵥ q = 0 := by
  let F := FractionRing (Polynomial K)
  let ι : Polynomial K →+* F := algebraMap (Polynomial K) F
  have hdetF : (M.map ι).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hvnz, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetF
  have hsurj : ∀ i : Fin 8, ∃ a : Polynomial K, ∃ b : nonZeroDivisors (Polynomial K),
      IsLocalization.mk' F a b = v i := fun i =>
    Prod.exists.mp (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) (v i))
  choose num den hfrac using hsurj
  let D : Polynomial K := ∏ i : Fin 8, (den i : Polynomial K)
  have hDnz : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
  let q : Fin 8 → Polynomial K := fun i =>
    num i * ∏ j ∈ Finset.univ.erase i, (den j : Polynomial K)
  have hq_eq : ∀ i, ι (q i) = ι D * v i := by
    intro i
    let rest : Polynomial K := ∏ j ∈ Finset.univ.erase i, (den j : Polynomial K)
    have hDsplit : D = (den i : Polynomial K) * rest :=
      (Finset.mul_prod_erase Finset.univ (fun j => (den j : Polynomial K))
        (Finset.mem_univ i)).symm
    have hsp : ι (den i : Polynomial K) * IsLocalization.mk' F (num i) (den i) = ι (num i) :=
      IsLocalization.mk'_spec' F (num i) (den i)
    calc ι (q i) = ι (num i) * ι rest := map_mul ι (num i) rest
      _ = (ι (den i : Polynomial K) * IsLocalization.mk' F (num i) (den i)) * ι rest := by
            rw [hsp]
      _ = (ι (den i : Polynomial K) * ι rest) * v i := by rw [hfrac i]; ring
      _ = ι D * v i := by rw [hDsplit, map_mul]
  have hqnz : ∃ i, q i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hvnz
    refine ⟨i, fun hqi => ?_⟩
    have h1 := hq_eq i
    rw [hqi, map_zero] at h1
    have hD0 : ι D ≠ 0 := fun hd =>
      hDnz ((IsFractionRing.injective (Polynomial K) F) (hd.trans (map_zero ι).symm))
    exact hi ((mul_eq_zero.mp h1.symm).resolve_left hD0)
  refine ⟨q, hqnz, funext fun i => ?_⟩
  apply IsFractionRing.injective (Polynomial K) F
  change ι ((M *ᵥ q) i) = ι 0
  rw [map_zero]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hi := congrFun hv0 i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi
  calc ∑ j : Fin 8, ι (M i j) * ι (q j)
      = ∑ j : Fin 8, ι (M i j) * (ι D * v j) :=
          Finset.sum_congr rfl fun j _ => by rw [hq_eq j]
    _ = ι D * ∑ j : Fin 8, ι (M i j) * v j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [hi, mul_zero]

lemma det_cayley_pencil_ne_zero {K : Type*} [Field K] [CharZero K]
    {h Y₀ : Matrix (Fin 8) (Fin 8) K} (hh : IsStdSO h)
    (hY₀_nd : ∀ w ∈ (LinearMap.id + h.mulVecLin).ker,
      (∀ w' ∈ (LinearMap.id + h.mulVecLin).ker, dotProduct w' (Y₀ *ᵥ w) = 0) → w = 0) :
    ((1 + h).map Polynomial.C +
      (Polynomial.X : Polynomial K) • ((1 - h) * Y₀).map Polynomial.C).det ≠ 0 := by
  let W : Submodule K (Fin 8 → K) := (LinearMap.id + h.mulVecLin).ker
  let M₂ : Matrix (Fin 8) (Fin 8) (Polynomial K) :=
    (1 + h).map Polynomial.C +
      (Polynomial.X : Polynomial K) • ((1 - h) * Y₀).map Polynomial.C
  change M₂.det ≠ 0
  intro h0
  obtain ⟨q, hqnz, hM₂q⟩ := poly_mat_exists_mulVec_eq_zero h0
  -- Factor out common powers of `X` from `q` by induction on minimum total degree.
  have hno_prim : ∀ (n : ℕ) (p : Fin 8 → Polynomial K),
      (∃ i, p i ≠ 0 ∧ (p i).natDegree = n) → M₂ *ᵥ p = 0 → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro p ⟨i₀, hi₀nz, hi₀deg⟩ hp0
      by_cases hc0 : ∀ i, (p i).coeff 0 = 0
      · have hdvd : ∀ i, Polynomial.X ∣ p i := fun i => Polynomial.X_dvd_iff.mpr (hc0 i)
        choose p' hp' using hdvd
        have hp'0 : M₂ *ᵥ p' = 0 := by
          funext i
          have hi := congrFun hp0 i
          simp only [Matrix.mulVec, dotProduct, hp', Pi.zero_apply] at hi
          have : Polynomial.X * (M₂ *ᵥ p') i = 0 := by
            simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] using hi
          exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
        have hp'nz : p' i₀ ≠ 0 := fun h0 => hi₀nz (by rw [hp' i₀, h0, mul_zero])
        have hdeg : (p' i₀).natDegree < n := by
          have := Polynomial.natDegree_mul Polynomial.X_ne_zero hp'nz
          rw [← hp' i₀, Polynomial.natDegree_X, hi₀deg] at this
          omega
        exact ihn _ hdeg p' ⟨i₀, hp'nz, rfl⟩ hp'0
      · push Not at hc0
        obtain ⟨i₁, hi₁⟩ := hc0
        let x₀ : Fin 8 → K := fun j => (p j).coeff 0
        let x₁ : Fin 8 → K := fun j => (p j).coeff 1
        have hx₀W : x₀ ∈ W := by
          change x₀ + h *ᵥ x₀ = 0
          funext i
          have hi := congrArg (fun f => Polynomial.coeff f 0) (congrFun hp0 i)
          simp only [M₂, Matrix.mulVec, dotProduct, Pi.zero_apply, Polynomial.coeff_zero,
            Polynomial.finsetSum_coeff, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
            smul_eq_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            mul_assoc, Polynomial.coeff_X_mul_zero, add_zero] at hi
          simpa only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, add_mul,
            Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, x₀] using hi
        have hdeg1 : (1 + h) *ᵥ x₁ + ((1 - h) * Y₀) *ᵥ x₀ = 0 := by
          funext i
          have hi := congrArg (fun f => Polynomial.coeff f 1) (congrFun hp0 i)
          simp only [M₂, Matrix.mulVec, dotProduct, Pi.zero_apply, Polynomial.coeff_zero,
            Polynomial.finsetSum_coeff, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
            smul_eq_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            mul_assoc, Polynomial.coeff_X_mul] at hi
          simpa only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
            add_mul, Finset.sum_add_distrib, x₀, x₁] using hi
        have hx₀0 : x₀ = 0 := hY₀_nd x₀ hx₀W fun w hw => by
          have hfw : h *ᵥ w = -w := eq_neg_of_add_eq_zero_right hw
          have htw : h.transpose *ᵥ w = -w := by
            calc h.transpose *ᵥ w = h.transpose *ᵥ (h *ᵥ (-w)) := by
                  rw [Matrix.mulVec_neg, hfw, neg_neg]
              _ = -w := by rw [Matrix.mulVec_mulVec, hh.1, Matrix.one_mulVec]
          have hd := congrArg (dotProduct w) hdeg1
          rw [dotProduct_zero, dotProduct_add] at hd
          have hd1 : dotProduct w ((1 + h) *ᵥ x₁) = 0 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_add,
              Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec, htw, add_neg_cancel,
              zero_dotProduct]
          have hd2 : dotProduct w (((1 - h) * Y₀) *ᵥ x₀) = 2 * dotProduct w (Y₀ *ᵥ x₀) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
              htw, sub_neg_eq_add, ← two_smul K w, smul_dotProduct, smul_eq_mul]
          rw [hd1, zero_add, hd2] at hd
          exact (mul_eq_zero.mp hd).resolve_left two_ne_zero
        exact hi₁ (congrFun hx₀0 i₁)
  obtain ⟨i₀, hi₀⟩ := hqnz
  exact hno_prim (q i₀).natDegree q ⟨i₀, hi₀, rfl⟩ hM₂q

lemma eval_lin_pencil_det {K : Type*} [CommRing K] (A B : Matrix (Fin 8) (Fin 8) K) (t : K) :
    Polynomial.eval t
      (A.map Polynomial.C + (Polynomial.X : Polynomial K) • B.map Polynomial.C).det =
      (A + t • B).det := by
  let φ : Polynomial K →+* K := Polynomial.evalRingHom t
  have hmap : φ.mapMatrix
      (A.map Polynomial.C + (Polynomial.X : Polynomial K) • B.map Polynomial.C) = A + t • B := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, φ, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  change φ _ = _
  rw [RingHom.map_det, hmap]

lemma poly_exists_eval_ne_zero {K : Type*} [Field K] [CharZero K] {P Q : Polynomial K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ t : K, Polynomial.eval t P ≠ 0 ∧ Polynomial.eval t Q ≠ 0 := by
  classical
  let R : Polynomial K := P * Q
  have hR : R ≠ 0 := mul_ne_zero hP hQ
  let S : Finset K := (Finset.range (R.natDegree + 2)).image (fun n : ℕ => (n : K))
  have hcardS : S.card = R.natDegree + 2 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hnot_sub : ¬ (S ⊆ R.roots.toFinset) := fun hsub => by
    have h1 : S.card ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    have h2 : R.roots.toFinset.card ≤ R.roots.card := Multiset.toFinset_card_le R.roots
    have h3 : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
    omega
  obtain ⟨t, _, htR⟩ := Finset.not_subset.mp hnot_sub
  have hne : Polynomial.eval t R ≠ 0 := fun h0 =>
    htR (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr h0))
  rw [show Polynomial.eval t R = Polynomial.eval t P * Polynomial.eval t Q from
    Polynomial.eval_mul] at hne
  exact ⟨t, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

lemma exists_double_cayley {K : Type*} [Field K] [CharZero K] {h : Matrix (Fin 8) (Fin 8) K}
    (hh : IsStdSO h) :
    ∃ y₁ y₂ : SkewVar → K,
      (1 + skewMat y₁).det ≠ 0 ∧ (1 + skewMat y₂).det ≠ 0 ∧
      h = cayleyMat (skewMat y₁) * cayleyMat (skewMat y₂) := by
  obtain ⟨Y₀, hY₀t, hY₀_nd⟩ := exists_skew_nondeg_on_ker hh
  have hP₁ : ((1 : Matrix (Fin 8) (Fin 8) K).map Polynomial.C +
      (Polynomial.X : Polynomial K) • Y₀.map Polynomial.C).det ≠ 0 := fun h0 => by
    have hev := eval_lin_pencil_det (1 : Matrix (Fin 8) (Fin 8) K) Y₀ 0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero, Matrix.det_one] at hev
    exact zero_ne_one hev
  have hP₂ := det_cayley_pencil_ne_zero hh hY₀_nd
  obtain ⟨t, ht1p, ht2p⟩ := poly_exists_eval_ne_zero hP₁ hP₂
  have ht1 : (1 + t • Y₀).det ≠ 0 := by rwa [eval_lin_pencil_det] at ht1p
  have ht2 : ((1 + h) + t • ((1 - h) * Y₀)).det ≠ 0 := by rwa [eval_lin_pencil_det] at ht2p
  let Y : Matrix (Fin 8) (Fin 8) K := t • Y₀
  have hYt : Y.transpose = -Y := by rw [Matrix.transpose_smul, hY₀t, smul_neg]
  have hYskew : Y = skewMat (fun p => Y p.1.1 p.1.2) :=
    skewMat_of_transpose_eq_neg Y hYt fun r hr => (mul_eq_zero.mp hr).resolve_left two_ne_zero
  let g₁ : Matrix (Fin 8) (Fin 8) K := h * cayleyMat Y
  have hcY : IsStdSO (cayleyMat Y) := isStdSO_cayleyMat hYt ht1
  have hg₁SO : IsStdSO g₁ :=
    ⟨by
      simp only [g₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc h.transpose, hh.1, Matrix.one_mul, hcY.1],
     by rw [Matrix.det_mul, hh.2, hcY.2, one_mul]⟩
  have hg₁det : (1 + g₁).det ≠ 0 := by
    have hfac : (1 + g₁) * (1 + Y) = (1 + h) + t • ((1 - h) * Y₀) := by
      have hmul : (1 + Y)⁻¹ * (1 + Y) = 1 :=
        Matrix.nonsing_inv_mul (1 + Y) (isUnit_iff_ne_zero.mpr ht1)
      have h1 : (1 + g₁) * (1 + Y) = 1 + Y + h * (1 - Y) := by
        simp only [g₁, cayleyMat, add_mul, one_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
      rw [h1]
      simp only [Y, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_smul, smul_sub]
      abel
    intro h0
    apply ht2
    rw [← hfac, Matrix.det_mul, h0, zero_mul]
  obtain ⟨y₁, hy₁det, hy₁eq⟩ := exists_skew_of_det_one_add_ne_zero hg₁SO hg₁det
  let y₂ : SkewVar → K := fun p => -Y p.1.1 p.1.2
  have hskew₂ : skewMat y₂ = -Y := by
    conv_rhs => rw [hYskew]
    ext i j
    simp only [skewMat, Matrix.of_apply, Matrix.neg_apply, y₂]
    split_ifs <;> ring
  have hy₂det : (1 + skewMat y₂).det ≠ 0 := by
    rw [hskew₂, ← sub_eq_add_neg]
    have ht' : (1 + Y).transpose = 1 - Y := by
      rw [Matrix.transpose_add, Matrix.transpose_one, hYt, ← sub_eq_add_neg]
    rwa [← ht', Matrix.det_transpose]
  have hcay_inv : cayleyMat Y * cayleyMat (skewMat y₂) = 1 := by
    rw [hskew₂, cayleyMat, cayleyMat, sub_neg_eq_add, ← sub_eq_add_neg]
    have hu1 : IsUnit (1 + Y).det := isUnit_iff_ne_zero.mpr ht1
    have hu2 : IsUnit (1 - Y).det :=
      isUnit_iff_ne_zero.mpr (by simpa [hskew₂, sub_eq_add_neg] using hy₂det)
    rw [mul_assoc, ← mul_assoc (1 + Y)⁻¹, Matrix.nonsing_inv_mul _ hu1, one_mul,
      Matrix.mul_nonsing_inv _ hu2]
  refine ⟨y₁, y₂, hy₁det, hy₂det, ?_⟩
  rw [← hy₁eq]
  simp only [g₁, mul_assoc, hcay_inv, mul_one]

/-- Universal double-Cayley polynomial pullback into `MvPolynomial (SkewVar ⊕ SkewVar) K`. -/
noncomputable def doubleCayleyDen (R : Type*) [CommRing R] :
    MvPolynomial (SkewVar ⊕ SkewVar) R :=
  let Y₁ := skewMat (fun p => MvPolynomial.X (R := R) (Sum.inl p))
  let Y₂ := skewMat (fun p => MvPolynomial.X (R := R) (Sum.inr p))
  (1 + Y₁).det * (1 + Y₂).det

noncomputable def doubleCayleyNum (R : Type*) [CommRing R] :
    Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) R) :=
  let Y₁ := skewMat (fun p => MvPolynomial.X (R := R) (Sum.inl p))
  let Y₂ := skewMat (fun p => MvPolynomial.X (R := R) (Sum.inr p))
  let C₁ := (1 - Y₁) * (1 + Y₁).adjugate
  let C₂ := (1 - Y₂) * (1 + Y₂).adjugate
  (e8PInvMat R).map MvPolynomial.C * (C₁ * C₂) *
    (e8TwoPInt.map (algebraMap ℤ R)).map MvPolynomial.C

lemma aeval_doubleCayleyDen {K : Type*} [Field K] (y₁ y₂ : SkewVar → K) :
    MvPolynomial.aeval (Sum.elim y₁ y₂) (doubleCayleyDen K) =
      (1 + skewMat y₁).det * (1 + skewMat y₂).det := by
  have hmap1 : (1 + skewMat (fun p => MvPolynomial.X (R := K) (Sum.inl p))).map
      (MvPolynomial.aeval (Sum.elim y₁ y₂)).toRingHom = 1 + skewMat y₁ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, skewMat, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add]
    split_ifs <;> simp
  have hmap2 : (1 + skewMat (fun p => MvPolynomial.X (R := K) (Sum.inr p))).map
      (MvPolynomial.aeval (Sum.elim y₁ y₂)).toRingHom = 1 + skewMat y₂ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, skewMat, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add]
    split_ifs <;> simp
  simp only [doubleCayleyDen, map_mul]
  have hd1 := RingHom.map_det (MvPolynomial.aeval (Sum.elim y₁ y₂)).toRingHom
      (1 + skewMat (fun p => MvPolynomial.X (R := K) (Sum.inl p)))
  have hd2 := RingHom.map_det (MvPolynomial.aeval (Sum.elim y₁ y₂)).toRingHom
      (1 + skewMat (fun p => MvPolynomial.X (R := K) (Sum.inr p)))
  rw [RingHom.mapMatrix_apply, hmap1] at hd1
  rw [RingHom.mapMatrix_apply, hmap2] at hd2
  exact congrArg₂ (· * ·) hd1 hd2

lemma doubleCayleyDen_ne_zero (K : Type*) [Field K] : doubleCayleyDen K ≠ 0 := by
  intro h0
  have := aeval_doubleCayleyDen (K := K) 0 0
  have hz : skewMat (0 : SkewVar → K) = 0 := by ext i j; simp [skewMat]
  rw [h0, map_zero, hz, add_zero, Matrix.det_one, mul_one] at this
  exact zero_ne_one this

lemma aeval_doubleCayleyNum {K : Type*} [Field K] [CharZero K] (y₁ y₂ : SkewVar → K)
    (h₁ : (1 + skewMat y₁).det ≠ 0) (h₂ : (1 + skewMat y₂).det ≠ 0) :
    (doubleCayleyNum K).map (MvPolynomial.aeval (Sum.elim y₁ y₂)).toRingHom =
      ((2 : K) * ((1 + skewMat y₁).det * (1 + skewMat y₂).det)) •
        (e8PInvMat K * (cayleyMat (skewMat y₁) * cayleyMat (skewMat y₂)) * e8PField K) := by
  let ev : MvPolynomial (SkewVar ⊕ SkewVar) K →+* K :=
    (MvPolynomial.aeval (Sum.elim y₁ y₂)).toRingHom
  have hY1 : (skewMat (fun p => MvPolynomial.X (R := K) (Sum.inl p))).map ev = skewMat y₁ := by
    ext i j; simp only [Matrix.map_apply, skewMat, Matrix.of_apply, ev]; split_ifs <;> simp
  have hY2 : (skewMat (fun p => MvPolynomial.X (R := K) (Sum.inr p))).map ev = skewMat y₂ := by
    ext i j; simp only [Matrix.map_apply, skewMat, Matrix.of_apply, ev]; split_ifs <;> simp
  have hadj1 : (1 + skewMat y₁).adjugate = (1 + skewMat y₁).det • (1 + skewMat y₁)⁻¹ := by
    have := Matrix.nonsing_inv_apply (1 + skewMat y₁)
    rw [Matrix.inv_def] at *
    have hsm : (1 + skewMat y₁).det • ((Ring.inverse (1 + skewMat y₁).det) •
        (1 + skewMat y₁).adjugate) = (1 + skewMat y₁).adjugate := by
      rw [smul_smul, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr h₁),
        IsUnit.mul_val_inv, one_smul]
    exact hsm.symm
  have hadj2 : (1 + skewMat y₂).adjugate = (1 + skewMat y₂).det • (1 + skewMat y₂)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr h₂),
      IsUnit.mul_val_inv, one_smul]
  have hC : ∀ M : Matrix (Fin 8) (Fin 8) K, (M.map MvPolynomial.C).map ev = M := by
    intro M; ext i j; simp [ev]
  have h1s : (1 : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) K)).map ev = 1 :=
    Matrix.map_one ev (map_zero ev) (map_one ev)
  have hadj_gen : ∀ M : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) K),
      M.adjugate.map ev = (M.map ev).adjugate := fun M => by
    simpa only [RingHom.mapMatrix_apply] using RingHom.map_adjugate ev M
  have hadd : ∀ A B : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) K),
      (A + B).map ev = A.map ev + B.map ev := fun A B => by ext a b; simp
  have hmul : ∀ A B : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) K),
      (A * B).map ev = A.map ev * B.map ev := fun A B => by ext a b; simp [Matrix.mul_apply]
  have hsub : ∀ A B : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) K),
      (A - B).map ev = A.map ev - B.map ev := fun A B => by ext a b; simp
  unfold doubleCayleyNum
  rw [hmul, hmul, hmul, hmul, hmul, hsub, hsub, hadj_gen, hadj_gen, hadd, hadd,
    h1s, hY1, hY2, hC, hC, hadj1, hadj2]
  simp only [e8PField, e8PMat, cayleyMat, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]
  congr 1
  have h2nz : (2 : K) ≠ 0 := two_ne_zero
  field_simp [h2nz]

/-- Pull back `f ∈ MvPolynomial (GLVar 8) K` to a cleared-denominator polynomial in
`MvPolynomial (SkewVar ⊕ SkewVar) K`. -/
noncomputable def pullbackSO {K : Type*} [Field K] [CharZero K]
    (f : MvPolynomial (GLVar 8) K) : MvPolynomial (SkewVar ⊕ SkewVar) K :=
  let D := MvPolynomial.C (2 : K) * doubleCayleyDen K
  let d := f.totalDegree
  ∑ s ∈ f.support,
    MvPolynomial.C (f.coeff s) *
      D ^ (d - s.sum fun _ e => e) *
      ∏ v ∈ s.support,
        (match v with
          | Sum.inl (i, j) => doubleCayleyNum K i j
          | Sum.inr () => D) ^ (s v)

lemma aeval_pullbackSO {K : Type} [Field K] [CharZero K] (f : MvPolynomial (GLVar 8) K)
    (y₁ y₂ : SkewVar → K) (h₁ : (1 + skewMat y₁).det ≠ 0) (h₂ : (1 + skewMat y₂).det ≠ 0)
    (g : Matrix.GeneralLinearGroup (Fin 8) K)
    (hg : g.val = e8PInvMat K * (cayleyMat (skewMat y₁) * cayleyMat (skewMat y₂)) * e8PField K)
    (hgdet : g.val.det = 1) :
    MvPolynomial.aeval (Sum.elim y₁ y₂) (pullbackSO f) =
      ((2 : K) * ((1 + skewMat y₁).det * (1 + skewMat y₂).det)) ^ f.totalDegree *
        MvPolynomial.aeval (glEval g) f := by
  set δ : K := (2 : K) * ((1 + skewMat y₁).det * (1 + skewMat y₂).det)
  have hD : MvPolynomial.aeval (Sum.elim y₁ y₂) (MvPolynomial.C (2 : K) * doubleCayleyDen K) =
      δ := by rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        aeval_doubleCayleyDen]
  have hN := aeval_doubleCayleyNum y₁ y₂ h₁ h₂
  have hginv : (↑g.det⁻¹ : K) = 1 := by
    have hmul : (g.det : K) * (↑g.det⁻¹ : K) = 1 := Units.mul_inv g.det
    rw [Matrix.GeneralLinearGroup.val_det_apply, hgdet, one_mul] at hmul
    exact hmul
  have hvar : ∀ v : GLVar 8,
      MvPolynomial.aeval (Sum.elim y₁ y₂)
        (match v with
          | Sum.inl (i, j) => doubleCayleyNum K i j
          | Sum.inr () => MvPolynomial.C (2 : K) * doubleCayleyDen K) =
      δ * glEval g v := by
    rintro (⟨i, j⟩ | ⟨⟩)
    · have hij := congrFun (congrFun hN i) j
      simpa [glEval, hg, δ, Matrix.smul_apply, smul_eq_mul] using hij
    · simp [glEval, hginv, hD]
  set d : ℕ := f.totalDegree
  change MvPolynomial.aeval (Sum.elim y₁ y₂) (pullbackSO f) =
    δ ^ d * MvPolynomial.aeval (glEval g) f
  rw [pullbackSO, show f.totalDegree = d from rfl, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hle : (s.sum fun _ e => e) ≤ f.totalDegree :=
    Finset.le_sup (f := fun t : GLVar 8 →₀ ℕ => t.sum fun _ e => e) hs
  rw [map_mul, map_mul, map_pow, hD, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, map_prod]
  have hpr : (∏ x ∈ s.support, MvPolynomial.aeval (Sum.elim y₁ y₂)
      ((match x with
        | Sum.inl (i, j) => doubleCayleyNum K i j
        | Sum.inr () => MvPolynomial.C (2 : K) * doubleCayleyDen K) ^ s x)) =
      δ ^ (s.sum fun _ e => e) * ∏ x ∈ s.support, glEval g x ^ s x := by
    simp only [map_pow, hvar, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
      Finsupp.sum]
  have hbind : MvPolynomial.aeval (glEval g) (MvPolynomial.monomial s (f.coeff s)) =
      f.coeff s * ∏ x ∈ s.support, glEval g x ^ s x := by
    simp [MvPolynomial.aeval_monomial, Finsupp.prod]
  rw [hpr, hbind]
  calc f.coeff s * δ ^ (f.totalDegree - s.sum fun _ e => e) *
        (δ ^ (s.sum fun _ e => e) * ∏ x ∈ s.support, glEval g x ^ s x)
      = (δ ^ (f.totalDegree - s.sum fun _ e => e) * δ ^ (s.sum fun _ e => e)) *
          (f.coeff s * ∏ x ∈ s.support, glEval g x ^ s x) := by ring
    _ = δ ^ f.totalDegree * (f.coeff s * ∏ x ∈ s.support, glEval g x ^ s x) := by
          rw [← pow_add, Nat.sub_add_cancel hle]

lemma mkGL_of_isE8SO {K : Type*} [Field K] {M : Matrix (Fin 8) (Fin 8) K} (hM : IsE8SO M) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 8) K, g.val = M :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (hM.2.symm ▸ one_ne_zero), rfl⟩

lemma isE8SO_of_doubleCayley {K : Type*} [Field K] [CharZero K] (y₁ y₂ : SkewVar → K)
    (h₁ : (1 + skewMat y₁).det ≠ 0) (h₂ : (1 + skewMat y₂).det ≠ 0) :
    IsE8SO (e8PInvMat K * (cayleyMat (skewMat y₁) * cayleyMat (skewMat y₂)) * e8PField K) := by
  rw [isE8SO_iff_conj_isStdSO (2 : K)⁻¹ (two_mul_inv_two K)]
  have hsimp : e8PMat K (2 : K)⁻¹ *
      (e8PInvMat K * (cayleyMat (skewMat y₁) * cayleyMat (skewMat y₂)) * e8PField K) *
      e8PInvMat K = cayleyMat (skewMat y₁) * cayleyMat (skewMat y₂) := by
    simp only [e8PField, ← mul_assoc, e8PMat_mul_inv (2 : K)⁻¹ (two_mul_inv_two K), one_mul]
    rw [mul_assoc, e8PMat_mul_inv (2 : K)⁻¹ (two_mul_inv_two K), mul_one]
  rw [hsimp]
  have hs1 := isStdSO_cayleyMat (skewMat_transpose y₁) h₁
  have hs2 := isStdSO_cayleyMat (skewMat_transpose y₂) h₂
  exact ⟨by rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (cayleyMat (skewMat y₁)).transpose,
      hs1.1, one_mul, hs2.1],
    by rw [Matrix.det_mul, hs1.2, hs2.2, mul_one]⟩

lemma pullbackSO_eq_zero_of_vanish {K : Type} [Field K] [CharZero K]
    {f : MvPolynomial (GLVar 8) K}
    (hf : ∀ g : Matrix.GeneralLinearGroup (Fin 8) K, IsE8SO g.val →
      MvPolynomial.aeval (glEval g) f = 0) :
    pullbackSO f = 0 := by
  have hprod : doubleCayleyDen K * pullbackSO f = 0 := by
    refine MvPolynomial.funext fun z => ?_
    rw [map_zero, ← MvPolynomial.aeval_eq_eval, map_mul]
    let y₁ : SkewVar → K := z ∘ Sum.inl
    let y₂ : SkewVar → K := z ∘ Sum.inr
    have hz : Sum.elim y₁ y₂ = z := by ext (p | p) <;> rfl
    rw [← hz, aeval_doubleCayleyDen]
    by_cases h12 : (1 + skewMat y₁).det * (1 + skewMat y₂).det = 0
    · rw [h12, zero_mul]
    · have h1 : (1 + skewMat y₁).det ≠ 0 := left_ne_zero_of_mul h12
      have h2 : (1 + skewMat y₂).det ≠ 0 := right_ne_zero_of_mul h12
      have hso := isE8SO_of_doubleCayley y₁ y₂ h1 h2
      obtain ⟨g, hg⟩ := mkGL_of_isE8SO hso
      rw [aeval_pullbackSO f y₁ y₂ h1 h2 g hg (hg ▸ hso.2), hf g (hg ▸ hso), mul_zero, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left (doubleCayleyDen_ne_zero K)

lemma vanish_of_pullbackSO_eq_zero {K : Type} [Field K] [CharZero K]
    {f : MvPolynomial (GLVar 8) K} (hp : pullbackSO f = 0)
    (g : Matrix.GeneralLinearGroup (Fin 8) K) (hg : IsE8SO g.val) :
    MvPolynomial.aeval (glEval g) f = 0 := by
  have hstd : IsStdSO (e8PField K * g.val * e8PInvMat K) :=
    (isE8SO_iff_conj_isStdSO (2 : K)⁻¹ (two_mul_inv_two K) g.val).mp hg
  obtain ⟨y₁, y₂, h₁, h₂, hcay⟩ := exists_double_cayley hstd
  have hgeq : g.val =
      e8PInvMat K * (cayleyMat (skewMat y₁) * cayleyMat (skewMat y₂)) * e8PField K := by
    rw [← hcay, e8PField]
    simp only [← mul_assoc, e8PInvMat_mul (2 : K)⁻¹ (two_mul_inv_two K), one_mul]
    rw [mul_assoc, e8PInvMat_mul (2 : K)⁻¹ (two_mul_inv_two K), mul_one]
  have hev := aeval_pullbackSO f y₁ y₂ h₁ h₂ g hgeq hg.2
  rw [hp, map_zero] at hev
  have hδ : ((2 : K) * ((1 + skewMat y₁).det * (1 + skewMat y₂).det)) ^ f.totalDegree ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (mul_ne_zero h₁ h₂))
  exact (mul_eq_zero.mp hev.symm).resolve_left hδ

/-- Zariski density of `SO(E_8)(ℚ)` in `SO(E_8)(K)` for every characteristic-`0` field `K`. -/
lemma vanish_over_charZero_of_vanish_rat {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
    {f : MvPolynomial (GLVar 8) ℚ}
    (hf : ∀ g : Matrix.GeneralLinearGroup (Fin 8) ℚ, IsE8SO g.val →
      MvPolynomial.aeval (glEval g) f = 0)
    (g : Matrix.GeneralLinearGroup (Fin 8) K) (hg : IsE8SO g.val) :
    MvPolynomial.aeval (glEval g) f = 0 := by
  have hpQ : pullbackSO f = 0 := pullbackSO_eq_zero_of_vanish hf
  let fK : MvPolynomial (GLVar 8) K := MvPolynomial.map (algebraMap ℚ K) f
  have hmap_den : MvPolynomial.map (algebraMap ℚ K) (doubleCayleyDen ℚ) = doubleCayleyDen K := by
    have hM : ∀ (s : SkewVar → SkewVar ⊕ SkewVar),
        MvPolynomial.map (algebraMap ℚ K)
          (1 + skewMat (fun p => MvPolynomial.X (R := ℚ) (s p))).det =
        (1 + skewMat (fun p => MvPolynomial.X (R := K) (s p))).det := fun s => by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]; congr 1; ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, skewMat, Matrix.of_apply,
        map_add]
      split_ifs <;> simp
    simp only [doubleCayleyDen, map_mul, hM]
  have hmap_num : ∀ i j,
      MvPolynomial.map (algebraMap ℚ K) (doubleCayleyNum ℚ i j) = doubleCayleyNum K i j := by
    have hM : ∀ (s : SkewVar → SkewVar ⊕ SkewVar),
        (skewMat (fun p => MvPolynomial.X (R := ℚ) (s p))).map
          (MvPolynomial.map (algebraMap ℚ K)) =
        skewMat (fun p => MvPolynomial.X (R := K) (s p)) := by
      intro s; ext i j
      simp only [Matrix.map_apply, skewMat, Matrix.of_apply]
      split_ifs <;> simp
    have hC : ∀ A : Matrix (Fin 8) (Fin 8) ℤ,
        ((A.map (algebraMap ℤ ℚ)).map
          (MvPolynomial.C : ℚ →+* MvPolynomial (SkewVar ⊕ SkewVar) ℚ)).map
          (MvPolynomial.map (algebraMap ℚ K)) =
        (A.map (algebraMap ℤ K)).map MvPolynomial.C := by
      intro A; ext i j; simp
    let mp := MvPolynomial.map (σ := SkewVar ⊕ SkewVar) (algebraMap ℚ K)
    have h1m : (1 : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) ℚ)).map mp = 1 :=
      Matrix.map_one mp (map_zero mp) (map_one mp)
    have hadj_gen : ∀ M : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) ℚ),
        M.adjugate.map mp = (M.map mp).adjugate := fun M => by
      simpa only [RingHom.mapMatrix_apply] using RingHom.map_adjugate mp M
    have hadd : ∀ A B : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) ℚ),
        (A + B).map mp = A.map mp + B.map mp := fun A B => by ext a b; simp
    have hmul : ∀ A B : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) ℚ),
        (A * B).map mp = A.map mp * B.map mp := fun A B => by ext a b; simp [Matrix.mul_apply]
    have hsub : ∀ A B : Matrix (Fin 8) (Fin 8) (MvPolynomial (SkewVar ⊕ SkewVar) ℚ),
        (A - B).map mp = A.map mp - B.map mp := fun A B => by ext a b; simp
    intro i j
    have hm : (doubleCayleyNum ℚ).map mp = doubleCayleyNum K := by
      unfold doubleCayleyNum e8PInvMat
      rw [hmul, hmul, hmul, hmul, hmul, hsub, hsub, hadj_gen, hadj_gen, hadd, hadd,
        h1m, hM Sum.inl, hM Sum.inr, hC, hC]
    exact congrFun (congrFun hm i) j
  have hsupp : fK.support = f.support :=
    MvPolynomial.support_map_of_injective f (algebraMap ℚ K).injective
  have hdeg : fK.totalDegree = f.totalDegree := by
    simp only [MvPolynomial.totalDegree, hsupp]
  have hpK : pullbackSO fK = MvPolynomial.map (algebraMap ℚ K) (pullbackSO f) := by
    simp only [pullbackSO, hsupp, hdeg, map_sum, map_mul, map_pow, map_prod,
      MvPolynomial.map_C, map_ofNat, hmap_den]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [fK, MvPolynomial.coeff_map]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    cases v with
    | inl ij => simp [hmap_num]
    | inr u => simp [hmap_den]
  rw [hpQ, map_zero] at hpK
  have heq : MvPolynomial.aeval (glEval g) f = MvPolynomial.aeval (glEval g) fK := by
    simp [fK, MvPolynomial.aeval_map_algebraMap]
  rw [heq]
  exact vanish_of_pullbackSO_eq_zero hpK g hg

/-- Irreducibility of `SO(E_8)(K)` over every characteristic-`0` field `K`. -/
lemma soE8_irreducible {K : Type} [Field K] [CharZero K]
    {f₁ f₂ : MvPolynomial (GLVar 8) K}
    (h12 : ∀ g : Matrix.GeneralLinearGroup (Fin 8) K, IsE8SO g.val →
      MvPolynomial.aeval (glEval g) (f₁ * f₂) = 0) :
    (∀ g : Matrix.GeneralLinearGroup (Fin 8) K, IsE8SO g.val →
      MvPolynomial.aeval (glEval g) f₁ = 0) ∨
    (∀ g : Matrix.GeneralLinearGroup (Fin 8) K, IsE8SO g.val →
      MvPolynomial.aeval (glEval g) f₂ = 0) := by
  have hmul : doubleCayleyDen K * (pullbackSO f₁ * pullbackSO f₂) = 0 := by
    refine MvPolynomial.funext fun z => ?_
    rw [map_zero, ← MvPolynomial.aeval_eq_eval, map_mul, map_mul]
    let y₁ : SkewVar → K := z ∘ Sum.inl
    let y₂ : SkewVar → K := z ∘ Sum.inr
    have hz : Sum.elim y₁ y₂ = z := by ext (p | p) <;> rfl
    rw [← hz, aeval_doubleCayleyDen]
    by_cases hd : (1 + skewMat y₁).det * (1 + skewMat y₂).det = 0
    · rw [hd, zero_mul]
    · have h₁ : (1 + skewMat y₁).det ≠ 0 := left_ne_zero_of_mul hd
      have h₂ : (1 + skewMat y₂).det ≠ 0 := right_ne_zero_of_mul hd
      have hso := isE8SO_of_doubleCayley y₁ y₂ h₁ h₂
      obtain ⟨g, hg⟩ := mkGL_of_isE8SO hso
      have hfg := h12 g (hg ▸ hso)
      rw [map_mul] at hfg
      rw [aeval_pullbackSO f₁ y₁ y₂ h₁ h₂ g hg (hg ▸ hso.2),
        aeval_pullbackSO f₂ y₁ y₂ h₁ h₂ g hg (hg ▸ hso.2)]
      have : MvPolynomial.aeval (glEval g) f₁ * MvPolynomial.aeval (glEval g) f₂ = 0 := hfg
      calc
        (1 + skewMat y₁).det * (1 + skewMat y₂).det *
          (((2 : K) * ((1 + skewMat y₁).det * (1 + skewMat y₂).det)) ^ f₁.totalDegree *
            MvPolynomial.aeval (glEval g) f₁ *
           (((2 : K) * ((1 + skewMat y₁).det * (1 + skewMat y₂).det)) ^ f₂.totalDegree *
            MvPolynomial.aeval (glEval g) f₂)) =
          (1 + skewMat y₁).det * (1 + skewMat y₂).det *
            ((2 : K) * ((1 + skewMat y₁).det * (1 + skewMat y₂).det)) ^ f₁.totalDegree *
            ((2 : K) * ((1 + skewMat y₁).det * (1 + skewMat y₂).det)) ^ f₂.totalDegree *
            (MvPolynomial.aeval (glEval g) f₁ * MvPolynomial.aeval (glEval g) f₂) := by ring
        _ = 0 := by rw [this, mul_zero]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (doubleCayleyDen_ne_zero K)) with
    hp1 | hp2
  · exact Or.inl fun g hg => vanish_of_pullbackSO_eq_zero hp1 g hg
  · exact Or.inr fun g hg => vanish_of_pullbackSO_eq_zero hp2 g hg

/-! ### Section 3: The affine group scheme SO(E8) over Z and Q, reductivity, and compactness -/

def soE8Ideal (k : Type) [CommRing k] [Algebra k ℚ] : Ideal (MvPolynomial (GLVar 8) k) where
  carrier := {f | ∀ g : Matrix.GeneralLinearGroup (Fin 8) ℚ, IsE8SO g.val →
    MvPolynomial.aeval (glEval g) f = 0}
  add_mem' := fun ha hb g hg => by rw [map_add, ha g hg, hb g hg, add_zero]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := fun c _ hf g hg => by rw [smul_eq_mul, map_mul, hf g hg, mul_zero]

lemma glDetRel_aeval_zero {n : ℕ} {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    MvPolynomial.aeval (glEval g) (glDetRel n k) = 0 := by
  have hmat : ((Matrix.of fun i j : Fin n => MvPolynomial.X (R := k) (Sum.inl (i, j)))).map
      (MvPolynomial.aeval (glEval g)).toRingHom = g.val := by
    ext i j
    simp [glEval]
  simp only [glDetRel, map_sub, map_mul, map_one]
  have hdm := RingHom.map_det (MvPolynomial.aeval (glEval g)).toRingHom (Matrix.of fun i j : Fin n
    => MvPolynomial.X (R := k) (Sum.inl (i, j)))
  rw [RingHom.mapMatrix_apply, hmat] at hdm
  change (MvPolynomial.aeval (glEval g)).toRingHom _ * _ - 1 = 0
  rw [hdm]
  simp only [MvPolynomial.aeval_X, glEval]
  change (↑g.det : R) * (↑g.det⁻¹ : R) - 1 = 0
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]

/-- Hopf comultiplication on `MvPolynomial (GLVar 8) k`. -/
noncomputable def glComul (k : Type) [CommRing k] :
    MvPolynomial (GLVar 8) k →ₐ[k] MvPolynomial (GLVar 8 ⊕ GLVar 8) k :=
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl (i, j) =>
      ∑ l : Fin 8, MvPolynomial.X (Sum.inl (Sum.inl (i, l))) *
        MvPolynomial.X (Sum.inr (Sum.inl (l, j)))
    | Sum.inr () =>
      MvPolynomial.X (Sum.inl (Sum.inr ())) * MvPolynomial.X (Sum.inr (Sum.inr ()))

/-- Hopf antipode on `MvPolynomial (GLVar 8) k`. -/
noncomputable def glAntipode (k : Type) [CommRing k] :
    MvPolynomial (GLVar 8) k →ₐ[k] MvPolynomial (GLVar 8) k :=
  let Xmat : Matrix (Fin 8) (Fin 8) (MvPolynomial (GLVar 8) k) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl (i, j) => MvPolynomial.X (Sum.inr ()) * Xmat.adjugate i j
    | Sum.inr () => Xmat.det

lemma aeval_glComul {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (g h : Matrix.GeneralLinearGroup (Fin 8) R) (f : MvPolynomial (GLVar 8) k) :
    MvPolynomial.aeval (Sum.elim (glEval g) (glEval h)) (glComul k f) =
      MvPolynomial.aeval (glEval (g * h)) f := by
  have hcomp : (MvPolynomial.aeval (Sum.elim (glEval g) (glEval h))).comp (glComul k) =
      MvPolynomial.aeval (glEval (g * h)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i, j⟩ | ⟨⟩)
    · simp [glComul, glEval, Matrix.mul_apply]
    · simp [glComul, glEval, map_mul, mul_inv_rev, mul_comm]
  exact AlgHom.congr_fun hcomp f

lemma aeval_glAntipode {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (g : Matrix.GeneralLinearGroup (Fin 8) R) (f : MvPolynomial (GLVar 8) k) :
    MvPolynomial.aeval (glEval g) (glAntipode k f) =
      MvPolynomial.aeval (glEval g⁻¹) f := by
  have hcomp : (MvPolynomial.aeval (glEval g)).comp (glAntipode k) =
      MvPolynomial.aeval (glEval g⁻¹) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i, j⟩ | ⟨⟩)
    · have hX : (Matrix.of fun a b : Fin 8 => MvPolynomial.X (R := k) (Sum.inl (a, b))).map
          (MvPolynomial.aeval (glEval g)).toRingHom = g.val := by ext a b; simp [glEval]
      have hadj : (↑g.det⁻¹ : R) * g.val.adjugate i j = (g⁻¹).val i j := by
        have hinv : (g⁻¹).val = g.val⁻¹ := Matrix.inv_eq_left_inv (Units.inv_mul g) |>.symm
        rw [hinv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
        congr 1
        have hmul : g.val.det * (↑g.det⁻¹ : R) = 1 := by
          change (↑g.det : R) * (↑g.det⁻¹ : R) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have hu : IsUnit g.val.det := g.det.isUnit
        rw [Ring.inverse_of_isUnit hu]
        exact hu.mul_left_cancel (hmul.trans hu.mul_val_inv.symm)
      simp only [glAntipode, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, glEval]
      rw [← hadj]
      congr 1
      let evR : MvPolynomial (GLVar 8) k →+* R := (MvPolynomial.aeval (glEval g)).toRingHom
      let MX : Matrix (Fin 8) (Fin 8) (MvPolynomial (GLVar 8) k) :=
        Matrix.of fun a b => MvPolynomial.X (Sum.inl (a, b))
      have hadjM : evR (MX.adjugate i j) = g.val.adjugate i j := by
        have h1 := congrFun (congrFun (RingHom.map_adjugate evR MX) i) j
        rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hX, Matrix.map_apply] at h1
        exact h1
      exact hadjM
    · have hX : (Matrix.of fun a b : Fin 8 => MvPolynomial.X (R := k) (Sum.inl (a, b))).map
          (MvPolynomial.aeval (glEval g)).toRingHom = g.val := by ext a b; simp [glEval]
      simp only [glAntipode, AlgHom.comp_apply, MvPolynomial.aeval_X, glEval]
      have hdm := RingHom.map_det (MvPolynomial.aeval (glEval g)).toRingHom
        (Matrix.of fun a b : Fin 8 => MvPolynomial.X (R := k) (Sum.inl (a, b)))
      rw [RingHom.mapMatrix_apply, hX] at hdm
      have hdd : (↑(g⁻¹.det)⁻¹ : R) = g.val.det := by
        rw [map_inv, inv_inv, Matrix.GeneralLinearGroup.val_det_apply]
      exact hdm.trans hdd.symm
  exact AlgHom.congr_fun hcomp f

lemma flat_quotient_soE8IdealZ :
    Module.Flat ℤ (MvPolynomial (GLVar 8) ℤ ⧸ soE8Ideal ℤ) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Submodule.mem_torsion_iff] at hx
  obtain ⟨⟨m, hm⟩, hmf⟩ := hx
  have hmnz : (m : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hm
  rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  intro g hg
  have h0 : MvPolynomial.aeval (glEval g) (m • f) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem.mp hmf) g hg
  rw [zsmul_eq_mul, map_mul, map_intCast] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hmnz)

lemma soE8IdealQ_eq_map_Z :
    soE8Ideal ℚ = Ideal.map (MvPolynomial.map (algebraMap ℤ ℚ)) (soE8Ideal ℤ) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    -- Clear denominators of all coefficients of `f`.
    let D : ℕ := ∏ s ∈ f.support, (f.coeff s).den
    have hDpos : 0 < D :=
      Finset.prod_pos fun s _ => (f.coeff s).pos
    have hDnz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    have hint : ∀ s : GLVar 8 →₀ ℕ, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * f.coeff s := by
      intro s
      by_cases hs : s ∈ f.support
      · have hdvd : (f.coeff s).den ∣ D := Finset.dvd_prod_of_mem _ hs
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨(f.coeff s).num * (k : ℤ), ?_⟩
        rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        have hden := Rat.mul_den_eq_num (f.coeff s)
        have hdnz : ((f.coeff s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff s).pos.ne'
        calc
          (f.coeff s).num * (k : ℚ) = f.coeff s * (f.coeff s).den * k := by rw [hden]
          _ = (f.coeff s).den * k * f.coeff s := by ring
      · rw [MvPolynomial.notMem_support_iff.mp hs, mul_zero]
        exact ⟨0, Int.cast_zero⟩
    choose zc hzc using hint
    let fZ : MvPolynomial (GLVar 8) ℤ :=
      ∑ s ∈ f.support, MvPolynomial.monomial s (zc s)
    have hmap : MvPolynomial.map (algebraMap ℤ ℚ) fZ = MvPolynomial.C (D : ℚ) * f := by
      conv_rhs => rw [f.as_sum, Finset.mul_sum]
      simp only [fZ, map_sum, MvPolynomial.map_monomial, eq_intCast, hzc,
        MvPolynomial.C_mul_monomial]
    have hfZ : fZ ∈ soE8Ideal ℤ := by
      intro g hg
      have : MvPolynomial.aeval (glEval g) (MvPolynomial.map (algebraMap ℤ ℚ) fZ) =
          MvPolynomial.aeval (glEval g) fZ :=
        MvPolynomial.aeval_map_algebraMap ℚ (glEval g) fZ
      rw [← this, hmap, map_mul, hf g hg, mul_zero]
    have hfeq : f = MvPolynomial.C (D : ℚ)⁻¹ * MvPolynomial.map (algebraMap ℤ ℚ) fZ := by
      rw [hmap, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hDnz, MvPolynomial.C_1,
        one_mul]
    rw [hfeq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hfZ)
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf g hg
    exact (MvPolynomial.aeval_map_algebraMap ℚ (glEval g) f).trans (hf g hg)

/-- Key tensor-product vanishing lemma: if `F ∈ k[V ⊕ V]` vanishes on `(g, h)` for all
`g, h ∈ SO(E_8)(ℚ)`, then `F ∈ I_L + I_R` (for both `k = ℚ` and `k = ℤ`). -/
lemma glComul_mem_sum_Q {f : MvPolynomial (GLVar 8) ℚ} (hf : f ∈ soE8Ideal ℚ) :
    glComul ℚ f ∈
      Ideal.map (MvPolynomial.rename Sum.inl) (soE8Ideal ℚ) +
      Ideal.map (MvPolynomial.rename Sum.inr) (soE8Ideal ℚ) := by
  let A := MvPolynomial (GLVar 8) ℚ ⧸ soE8Ideal ℚ
  let mkA : MvPolynomial (GLVar 8) ℚ →ₐ[ℚ] A := Ideal.Quotient.mkₐ ℚ (soE8Ideal ℚ)
  let phi : MvPolynomial (GLVar 8 ⊕ GLVar 8) ℚ →ₐ[ℚ] TensorProduct ℚ A A :=
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl x => TensorProduct.tmul ℚ (mkA (MvPolynomial.X x)) 1
      | Sum.inr y => TensorProduct.tmul ℚ 1 (mkA (MvPolynomial.X y))
  -- Build a left inverse from `A ⊗ A` modulo `I_L + I_R` to see `ker phi ≤ I_L + I_R`.
  let J : Ideal (MvPolynomial (GLVar 8 ⊕ GLVar 8) ℚ) :=
    Ideal.map (MvPolynomial.rename Sum.inl) (soE8Ideal ℚ) +
    Ideal.map (MvPolynomial.rename Sum.inr) (soE8Ideal ℚ)
  let mkJ : MvPolynomial (GLVar 8 ⊕ GLVar 8) ℚ →ₐ[ℚ]
      MvPolynomial (GLVar 8 ⊕ GLVar 8) ℚ ⧸ J := Ideal.Quotient.mkₐ ℚ J
  let inL : A →ₐ[ℚ] MvPolynomial (GLVar 8 ⊕ GLVar 8) ℚ ⧸ J :=
    Ideal.Quotient.liftₐ (soE8Ideal ℚ)
      (mkJ.comp (MvPolynomial.rename Sum.inl)) fun p hp =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hp))
  let inR : A →ₐ[ℚ] MvPolynomial (GLVar 8 ⊕ GLVar 8) ℚ ⧸ J :=
    Ideal.Quotient.liftₐ (soE8Ideal ℚ)
      (mkJ.comp (MvPolynomial.rename Sum.inr)) fun p hp =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right (Ideal.mem_map_of_mem _ hp))
  let psi : TensorProduct ℚ A A →ₐ[ℚ] MvPolynomial (GLVar 8 ⊕ GLVar 8) ℚ ⧸ J :=
    Algebra.TensorProduct.lift inL inR fun _ _ => Commute.all _ _
  have hcomp : psi.comp phi = mkJ := by
    apply MvPolynomial.algHom_ext
    rintro (x | y)
    · simp only [AlgHom.comp_apply, phi, MvPolynomial.aeval_X, psi,
        Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change mkJ (MvPolynomial.rename Sum.inl (MvPolynomial.X x)) = _
      rw [MvPolynomial.rename_X]
    · simp only [AlgHom.comp_apply, phi, MvPolynomial.aeval_X, psi,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change mkJ (MvPolynomial.rename Sum.inr (MvPolynomial.X y)) = _
      rw [MvPolynomial.rename_X]
  suffices h0 : phi (glComul ℚ f) = 0 by
    have : mkJ (glComul ℚ f) = 0 := by
      rw [← AlgHom.congr_fun hcomp, AlgHom.comp_apply, h0, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  -- Use evaluation functionals `evA g : A →ₗ[ℚ] ℚ` for `g ∈ SO(E_8)(ℚ)`: they separate points of
  -- `A`.
  let evA : ∀ g : Matrix.GeneralLinearGroup (Fin 8) ℚ, IsE8SO g.val → (A →ₗ[ℚ] ℚ) :=
    fun g hg => Submodule.liftQ ((soE8Ideal ℚ).restrictScalars ℚ)
      (MvPolynomial.aeval (glEval g)).toLinearMap fun p hp => LinearMap.mem_ker.mpr (hp g hg)
  have hsep : ∀ a : A, (∀ g hg, evA g hg a = 0) → a = 0 := by
    intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr fun g hg => ha g hg
  have hev_phi : ∀ (g h : Matrix.GeneralLinearGroup (Fin 8) ℚ) (hg : IsE8SO g.val)
      (hh : IsE8SO h.val),
      ((TensorProduct.lift ((LinearMap.lsmul ℚ ℚ).comp (evA g hg))).comp
        (TensorProduct.map LinearMap.id (evA h hh))) (phi (glComul ℚ f)) = 0 := by
    intro g h hg hh
    let ev2 : TensorProduct ℚ A A →ₐ[ℚ] ℚ :=
      Algebra.TensorProduct.lift
        (Ideal.Quotient.liftₐ (soE8Ideal ℚ) (MvPolynomial.aeval (glEval g)) fun p hp => hp g hg)
        (Ideal.Quotient.liftₐ (soE8Ideal ℚ) (MvPolynomial.aeval (glEval h)) fun p hp => hp h hh)
        fun _ _ => Commute.all _ _
    have hev2_comp : ev2.comp phi = MvPolynomial.aeval (Sum.elim (glEval g) (glEval h)) := by
      apply MvPolynomial.algHom_ext
      rintro (x | y)
      · simp only [AlgHom.comp_apply, phi, MvPolynomial.aeval_X, ev2,
          Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        change MvPolynomial.aeval (glEval g) (MvPolynomial.X x) = _
        simp
      · simp only [AlgHom.comp_apply, phi, MvPolynomial.aeval_X, ev2,
          Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change MvPolynomial.aeval (glEval h) (MvPolynomial.X y) = _
        simp
    have hval : ev2 (phi (glComul ℚ f)) = 0 := by
      rw [← AlgHom.comp_apply, hev2_comp, aeval_glComul]
      exact hf (g * h) (isE8SO_mul hg hh)
    have hlin : (TensorProduct.lift ((LinearMap.lsmul ℚ ℚ).comp (evA g hg))).comp
        (TensorProduct.map LinearMap.id (evA h hh)) = ev2.toLinearMap := by
      apply TensorProduct.ext'
      intro a b
      obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hl : ((TensorProduct.lift ((LinearMap.lsmul ℚ ℚ).comp (evA g hg))).comp
          (TensorProduct.map LinearMap.id (evA h hh)))
          (TensorProduct.tmul ℚ (Ideal.Quotient.mk (soE8Ideal ℚ) pa)
            (Ideal.Quotient.mk (soE8Ideal ℚ) pb)) =
          MvPolynomial.aeval (glEval g) pa * MvPolynomial.aeval (glEval h) pb := by
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          TensorProduct.lift.tmul, LinearMap.lsmul_apply, smul_eq_mul]
        rfl
      rw [hl]
      change _ = ev2 (TensorProduct.tmul ℚ (Ideal.Quotient.mk (soE8Ideal ℚ) pa)
        (Ideal.Quotient.mk (soE8Ideal ℚ) pb))
      simp only [ev2, Algebra.TensorProduct.lift_tmul]; rfl
    rw [hlin]
    exact hval
  classical
  let bA := Module.Basis.ofVectorSpace ℚ A
  let z := phi (glComul ℚ f)
  -- Expand `z` in the basis `bA ⊗ bA` and apply `evA h` then `evA g`.
  let bAA := bA.tensorProduct bA
  let c := bAA.repr z
  have hrepr : z = ∑ ij ∈ c.support, c ij • TensorProduct.tmul ℚ (bA ij.1) (bA ij.2) := by
    have h1 := (bAA.linearCombination_repr z).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
    exact h1.trans (Finset.sum_congr rfl fun ⟨i, j⟩ _ => by
      change c (i, j) • bAA (i, j) = c (i, j) • TensorProduct.tmul ℚ (bA i) (bA j)
      rw [Module.Basis.tensorProduct_apply])
  let S₁ : Finset _ := c.support.image Prod.fst
  let S₂ : Finset _ := c.support.image Prod.snd
  have hz_sum : z = ∑ i ∈ S₁, TensorProduct.tmul ℚ (bA i)
      (∑ j ∈ S₂, c (i, j) • bA j) := by
    rw [hrepr]
    have hsub : c.support ⊆ S₁ ×ˢ S₂ := fun ij hij =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hij, Finset.mem_image_of_mem _ hij⟩
    rw [Finset.sum_subset hsub (fun ij _ hij => by rw [Finsupp.notMem_support_iff.mp hij,
      zero_smul]),
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => (TensorProduct.tmul_smul _ _ _).symm
  suffices hall : ∀ i ∈ S₁, ∑ j ∈ S₂, c (i, j) • bA j = 0 by
    change z = 0; rw [hz_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, TensorProduct.tmul_zero]
  intro i₀ hi₀
  refine hsep _ fun h hh => ?_
  have h1 : ∑ i ∈ S₁, evA h hh (∑ j ∈ S₂, c (i, j) • bA j) • bA i = 0 := by
    refine hsep _ fun g hg => ?_
    have h0 : ((TensorProduct.lift ((LinearMap.lsmul ℚ ℚ).comp (evA g hg))).comp
        (TensorProduct.map LinearMap.id (evA h hh))) z = 0 := hev_phi g h hg hh
    rw [hz_sum, map_sum] at h0
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.lift.tmul, LinearMap.lsmul_apply, smul_eq_mul, map_sum, map_smul] at h0 ⊢
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hli := Fintype.linearIndependent_iff.mp (bA.linearIndependent.comp
    (fun x : S₁ => x.1) Subtype.val_injective)
  have hsum' : ∑ x : S₁, evA h hh (∑ j ∈ S₂, c (x.1, j) • bA j) • bA x.1 = 0 := by
    rwa [Finset.sum_coe_sort S₁ (fun i => evA h hh (∑ j ∈ S₂, c (i, j) • bA j) • bA i)]
  exact hli _ hsum' ⟨i₀, hi₀⟩

lemma glComul_mem_sum_Z {f : MvPolynomial (GLVar 8) ℤ} (hf : f ∈ soE8Ideal ℤ) :
    glComul ℤ f ∈
      Ideal.map (MvPolynomial.rename Sum.inl) (soE8Ideal ℤ) +
      Ideal.map (MvPolynomial.rename Sum.inr) (soE8Ideal ℤ) := by
  let IZ := soE8Ideal ℤ
  let JZ : Ideal (MvPolynomial (GLVar 8 ⊕ GLVar 8) ℤ) :=
    Ideal.map (MvPolynomial.rename Sum.inl) IZ +
    Ideal.map (MvPolynomial.rename Sum.inr) IZ
  let AZ := MvPolynomial (GLVar 8) ℤ ⧸ IZ
  have _ : Module.Flat ℤ AZ := flat_quotient_soE8IdealZ
  let fQ : MvPolynomial (GLVar 8) ℚ := MvPolynomial.map (algebraMap ℤ ℚ) f
  have hfQ : fQ ∈ soE8Ideal ℚ := by
    rw [soE8IdealQ_eq_map_Z]
    exact Ideal.mem_map_of_mem _ hf
  have hcomQ := glComul_mem_sum_Q hfQ
  have hmapLR : Ideal.map (MvPolynomial.rename (Sum.inl : GLVar 8 → GLVar 8 ⊕ GLVar 8))
        (soE8Ideal ℚ) +
      Ideal.map (MvPolynomial.rename (Sum.inr : GLVar 8 → GLVar 8 ⊕ GLVar 8))
        (soE8Ideal ℚ) =
      Ideal.map (MvPolynomial.map (algebraMap ℤ ℚ)) JZ := by
    have hL : Ideal.map (MvPolynomial.rename (Sum.inl : GLVar 8 → GLVar 8 ⊕ GLVar 8))
        (soE8Ideal ℚ) = Ideal.map (MvPolynomial.map (algebraMap ℤ ℚ))
          (Ideal.map (MvPolynomial.rename Sum.inl) IZ) := by
      change Ideal.map (MvPolynomial.rename Sum.inl).toRingHom (soE8Ideal ℚ) =
        Ideal.map (MvPolynomial.map (algebraMap ℤ ℚ))
          (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom IZ)
      rw [soE8IdealQ_eq_map_Z, Ideal.map_map, Ideal.map_map]
      congr 1; apply MvPolynomial.ringHom_ext <;> intro x <;> simp
    have hR : Ideal.map (MvPolynomial.rename (Sum.inr : GLVar 8 → GLVar 8 ⊕ GLVar 8))
        (soE8Ideal ℚ) = Ideal.map (MvPolynomial.map (algebraMap ℤ ℚ))
          (Ideal.map (MvPolynomial.rename Sum.inr) IZ) := by
      change Ideal.map (MvPolynomial.rename Sum.inr).toRingHom (soE8Ideal ℚ) =
        Ideal.map (MvPolynomial.map (algebraMap ℤ ℚ))
          (Ideal.map (MvPolynomial.rename Sum.inr).toRingHom IZ)
      rw [soE8IdealQ_eq_map_Z, Ideal.map_map, Ideal.map_map]
      congr 1; apply MvPolynomial.ringHom_ext <;> intro x <;> simp
    rw [hL, hR, Ideal.add_eq_sup, ← Ideal.map_sup]; rfl
  rw [hmapLR] at hcomQ
  have hcom_eq : glComul ℚ fQ = MvPolynomial.map (algebraMap ℤ ℚ) (glComul ℤ f) := by
    have hext : (glComul ℚ).toRingHom.comp (MvPolynomial.map (algebraMap ℤ ℚ)) =
        (MvPolynomial.map (algebraMap ℤ ℚ)).comp (glComul ℤ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · rintro (⟨i, j⟩ | ⟨⟩) <;> simp [glComul]
    exact RingHom.congr_fun hext f
  rw [hcom_eq] at hcomQ
  -- `map (glComul ℤ f) ∈ Ideal.map (map ℤ→ℚ) JZ` implies `∃ m ≠ 0, (m : ℤ) • glComul ℤ f ∈ JZ`.
  have clear_den : ∀ c : MvPolynomial (GLVar 8 ⊕ GLVar 8) ℚ,
      ∃ (d : ℕ) (cz : MvPolynomial (GLVar 8 ⊕ GLVar 8) ℤ), d ≠ 0 ∧
        MvPolynomial.map (algebraMap ℤ ℚ) cz = MvPolynomial.C (d : ℚ) * c := by
    intro c
    let d : ℕ := ∏ s ∈ c.support, (c.coeff s).den
    have hd : d ≠ 0 := (Finset.prod_pos fun s _ => (c.coeff s).pos).ne'
    have hint : ∀ s, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * c.coeff s := fun s => by
      by_cases hs : s ∈ c.support
      · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun t => (c.coeff t).den) hs
        refine ⟨(c.coeff s).num * k, ?_⟩
        have hd_eq : d = (c.coeff s).den * k := hk
        rw [hd_eq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        linear_combination (k : ℚ) * (Rat.mul_den_eq_num (c.coeff s)).symm
      · rw [MvPolynomial.notMem_support_iff.mp hs, mul_zero]; exact ⟨0, Int.cast_zero⟩
    choose zc hzc using hint
    refine ⟨d, ∑ s ∈ c.support, MvPolynomial.monomial s (zc s), hd, ?_⟩
    conv_rhs => rw [c.as_sum]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, eq_intCast, hzc s]
  have hlift : ∃ m : ℕ, m ≠ 0 ∧ ∃ q ∈ JZ,
      MvPolynomial.C (m : ℚ) * MvPolynomial.map (algebraMap ℤ ℚ) (glComul ℤ f) =
        MvPolynomial.map (algebraMap ℤ ℚ) q := by
    refine Submodule.span_induction
      (p := fun x _ => ∃ m : ℕ, m ≠ 0 ∧ ∃ q ∈ JZ,
        MvPolynomial.C (m : ℚ) * x = MvPolynomial.map (algebraMap ℤ ℚ) q) ?_ ?_ ?_ ?_ hcomQ
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨1, one_ne_zero, q, hq, by simp⟩
    · exact ⟨1, one_ne_zero, 0, JZ.zero_mem, by simp⟩
    · rintro x y _ _ ⟨mx, hmx0, qx, hqx, hex⟩ ⟨my, hmy0, qy, hqy, hey⟩
      refine ⟨mx * my, mul_ne_zero hmx0 hmy0,
        (my : ℤ) • qx + (mx : ℤ) • qy,
        JZ.add_mem (JZ.toAddSubgroup.zsmul_mem hqx my) (JZ.toAddSubgroup.zsmul_mem hqy mx), ?_⟩
      simp only [Nat.cast_mul, mul_add, zsmul_eq_mul, map_add, map_mul, Int.cast_natCast]
      have hx' : MvPolynomial.C (mx : ℚ) * MvPolynomial.C (my : ℚ) * x =
          MvPolynomial.C (my : ℚ) * (MvPolynomial.C (mx : ℚ) * x) := by ring
      have hy' : MvPolynomial.C (mx : ℚ) * MvPolynomial.C (my : ℚ) * y =
          MvPolynomial.C (mx : ℚ) * (MvPolynomial.C (my : ℚ) * y) := by ring
      rw [hx', hy', hex, hey]
      simp
    · rintro c x _ ⟨mx, hmx0, qx, hqx, hex⟩
      obtain ⟨dc, cz, hdc0, hcz⟩ := clear_den c
      refine ⟨dc * mx, mul_ne_zero hdc0 hmx0, cz * qx, JZ.mul_mem_left cz hqx, ?_⟩
      rw [smul_eq_mul, map_mul, hcz, Nat.cast_mul, MvPolynomial.C_mul]
      calc
        MvPolynomial.C (dc : ℚ) * MvPolynomial.C (mx : ℚ) * (c * x) =
          (MvPolynomial.C (dc : ℚ) * c) * (MvPolynomial.C (mx : ℚ) * x) := by ring
        _ = MvPolynomial.C (dc : ℚ) * c * MvPolynomial.map (algebraMap ℤ ℚ) qx := by rw [hex]
  obtain ⟨m, hm0, q, hq, hmq⟩ := hlift
  have hmul_mem : ∃ m : ℕ, m ≠ 0 ∧ (m : ℤ) • glComul ℤ f ∈ JZ := by
    refine ⟨m, hm0, ?_⟩
    have heq : (m : ℤ) • glComul ℤ f = q := by
      apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
      rw [← hmq, zsmul_eq_mul, map_mul]
      simp
    exact heq ▸ hq
  obtain ⟨m, hm0, hmem⟩ := hmul_mem
  let mkA : MvPolynomial (GLVar 8) ℤ →ₐ[ℤ] AZ := Ideal.Quotient.mkₐ ℤ IZ
  let phi : MvPolynomial (GLVar 8 ⊕ GLVar 8) ℤ →ₐ[ℤ] TensorProduct ℤ AZ AZ :=
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl x => TensorProduct.tmul ℤ (mkA (MvPolynomial.X x)) 1
      | Sum.inr y => TensorProduct.tmul ℤ 1 (mkA (MvPolynomial.X y))
  let mkJ : MvPolynomial (GLVar 8 ⊕ GLVar 8) ℤ →ₐ[ℤ]
      MvPolynomial (GLVar 8 ⊕ GLVar 8) ℤ ⧸ JZ := Ideal.Quotient.mkₐ ℤ JZ
  let psi : TensorProduct ℤ AZ AZ →ₐ[ℤ] MvPolynomial (GLVar 8 ⊕ GLVar 8) ℤ ⧸ JZ :=
    Algebra.TensorProduct.lift
      (Ideal.Quotient.liftₐ IZ (mkJ.comp (MvPolynomial.rename Sum.inl)) fun p hp =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hp)))
      (Ideal.Quotient.liftₐ IZ (mkJ.comp (MvPolynomial.rename Sum.inr)) fun p hp =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right (Ideal.mem_map_of_mem _ hp)))
      fun _ _ => Commute.all _ _
  have hcomp : psi.comp phi = mkJ := by
    apply MvPolynomial.algHom_ext
    rintro (x | y)
    · simp only [AlgHom.comp_apply, phi, MvPolynomial.aeval_X, psi,
        Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change mkJ (MvPolynomial.rename Sum.inl (MvPolynomial.X x)) = _
      rw [MvPolynomial.rename_X]
    · simp only [AlgHom.comp_apply, phi, MvPolynomial.aeval_X, psi,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change mkJ (MvPolynomial.rename Sum.inr (MvPolynomial.X y)) = _
      rw [MvPolynomial.rename_X]
  have hphiJ : ∀ q ∈ JZ, phi q = 0 := by
    intro q hq
    have hq_span : q ∈ Ideal.span
        ((MvPolynomial.rename Sum.inl) '' (IZ : Set (MvPolynomial (GLVar 8) ℤ)) ∪
         (MvPolynomial.rename Sum.inr) '' (IZ : Set (MvPolynomial (GLVar 8) ℤ))) := by
      rwa [Ideal.span_union]
    refine Submodule.span_induction (p := fun q _ => phi q = 0) ?_ (map_zero phi)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1]; exact mul_zero (phi r)) hq_span
    · rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · have : phi.comp (MvPolynomial.rename Sum.inl) =
            (Algebra.TensorProduct.includeLeft).comp mkA := by
          apply MvPolynomial.algHom_ext; intro x; simp [phi, mkA]
        have h1 := AlgHom.congr_fun this a
        have ha0 : mkA a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
        simpa only [AlgHom.comp_apply, ha0, map_zero] using h1
      · have : phi.comp (MvPolynomial.rename Sum.inr) =
            (Algebra.TensorProduct.includeRight).comp mkA := by
          apply MvPolynomial.algHom_ext; intro y; simp [phi, mkA]
        have h1 := AlgHom.congr_fun this b
        have hb0 : mkA b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
        simpa only [AlgHom.comp_apply, hb0, map_zero] using h1
  have hmphi : (m : ℤ) • phi (glComul ℤ f) = 0 := by
    rw [← map_zsmul]; exact hphiJ _ hmem
  have h0 : phi (glComul ℤ f) = 0 := by
    have hfl : Module.Flat ℤ AZ := flat_quotient_soE8IdealZ
    let sm : AZ →ₗ[ℤ] AZ := (m : ℤ) • LinearMap.id
    have hsm_inj : Function.Injective sm := by
      have hregA : IsSMulRegular AZ (m : ℤ) :=
        hfl.isSMulRegular_of_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hm0))
      intro a b hab
      exact hregA hab
    have hlT_inj : Function.Injective (sm.lTensor AZ) :=
      hfl.lTensor_preserves_injective_linearMap sm hsm_inj
    have hsm_eq : sm.lTensor AZ (phi (glComul ℤ f)) = (m : ℤ) • phi (glComul ℤ f) := by
      have hl : sm.lTensor AZ = (m : ℤ) • LinearMap.id := by
        apply TensorProduct.ext'
        intro a b
        simp only [LinearMap.lTensor_tmul, sm, LinearMap.smul_apply, LinearMap.id_apply,
          TensorProduct.tmul_smul]
      rw [hl]; rfl
    exact hlT_inj (by rw [hsm_eq, hmphi, map_zero])
  have hmk : mkJ (glComul ℤ f) = 0 := by
    rw [← AlgHom.congr_fun hcomp, AlgHom.comp_apply, h0, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk

lemma eval_sum_ideal_zero {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    {I : Ideal (MvPolynomial (GLVar 8) k)}
    {g h : Matrix.GeneralLinearGroup (Fin 8) R}
    (hg : ∀ p ∈ I, MvPolynomial.aeval (glEval g) p = 0)
    (hh : ∀ p ∈ I, MvPolynomial.aeval (glEval h) p = 0)
    {F : MvPolynomial (GLVar 8 ⊕ GLVar 8) k}
    (hF : F ∈ Ideal.map (MvPolynomial.rename Sum.inl) I +
      Ideal.map (MvPolynomial.rename Sum.inr) I) :
    MvPolynomial.aeval (Sum.elim (glEval g) (glEval h)) F = 0 := by
  rw [Ideal.add_eq_sup, Ideal.map, Ideal.map, ← Submodule.span_union] at hF
  refine Submodule.span_induction
    (p := fun x _ => MvPolynomial.aeval (Sum.elim (glEval g) (glEval h)) x = 0)
    ?_ (map_zero _)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun c _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hF
  rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · simpa [MvPolynomial.aeval_rename] using hg p hp
  · simpa [MvPolynomial.aeval_rename] using hh p hp

noncomputable def soE8Z : AffineGroupSubschemeGL 8 ℤ where
  ideal := soE8Ideal ℤ
  det_rel_mem := fun g _ => glDetRel_aeval_zero g
  one_mem := fun R _ _ f hf => by
    have hZ : MvPolynomial.eval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8) ℤ)) f = 0 := by
      have hQ : MvPolynomial.aeval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8) ℚ)) f = 0 :=
        hf 1 (isE8SO_one ℚ)
      have hcomp : (MvPolynomial.aeval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8) ℚ))).toRingHom
        =
          (algebraMap ℤ ℚ).comp (MvPolynomial.eval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8)
            ℤ))) := by
        apply MvPolynomial.ringHom_ext
        · intro z; simp
        · rintro (⟨i, j⟩ | ⟨⟩)
          · by_cases hij : i = j <;> simp [glEval, hij]
          · simp [glEval]
      have h1 : algebraMap ℤ ℚ
          (MvPolynomial.eval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8) ℤ)) f) = 0 :=
        (RingHom.congr_fun hcomp f).symm.trans hQ
      exact Int.cast_injective (h1.trans (map_zero (algebraMap ℤ ℚ)).symm)
    have hcomp : (MvPolynomial.aeval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8) R))).toRingHom =
        (algebraMap ℤ R).comp (MvPolynomial.eval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8) ℤ)))
          := by
      apply MvPolynomial.ringHom_ext
      · intro z; simp
      · rintro (⟨i, j⟩ | ⟨⟩)
        · by_cases hij : i = j <;> simp [glEval, hij]
        · simp [glEval]
    exact (RingHom.congr_fun hcomp f).trans (by simp [hZ])
  mul_mem := fun _ _ _ g h hg hh f hf => by
    rw [← aeval_glComul]
    exact eval_sum_ideal_zero hg hh (glComul_mem_sum_Z hf)
  inv_mem := fun _ _ _ g hg f hf => by
    rw [← aeval_glAntipode]
    refine hg (glAntipode ℤ f) fun x hx => ?_
    rw [aeval_glAntipode]
    exact hf x⁻¹ (isE8SO_inv x hx)

noncomputable def soE8Q : AffineGroupSubschemeGL 8 ℚ where
  ideal := soE8Ideal ℚ
  det_rel_mem := fun g _ => glDetRel_aeval_zero g
  one_mem := fun R _ _ f hf => by
    have hQ : MvPolynomial.aeval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8) ℚ)) f = 0 :=
      hf 1 (isE8SO_one ℚ)
    have hcomp : MvPolynomial.aeval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8) R)) =
        (Algebra.ofId ℚ R).comp
          (MvPolynomial.aeval (glEval (1 : Matrix.GeneralLinearGroup (Fin 8) ℚ))) := by
      apply MvPolynomial.algHom_ext
      rintro (⟨i, j⟩ | ⟨⟩)
      · by_cases hij : i = j <;> simp [glEval, hij]
      · simp [glEval]
    rw [AlgHom.congr_fun hcomp f, AlgHom.comp_apply, hQ, map_zero]
  mul_mem := fun _ _ _ g h hg hh f hf => by
    rw [← aeval_glComul]
    exact eval_sum_ideal_zero hg hh (glComul_mem_sum_Q hf)
  inv_mem := fun _ _ _ g hg f hf => by
    rw [← aeval_glAntipode]
    refine hg (glAntipode ℚ f) fun x hx => ?_
    rw [aeval_glAntipode]
    exact hf x⁻¹ (isE8SO_inv x hx)

lemma isZModel_soE8 : IsZModel soE8Z soE8Q :=
  ⟨flat_quotient_soE8IdealZ, soE8IdealQ_eq_map_Z⟩

/-- Explicit quadratic + determinant polynomials belong to `soE8Ideal ℤ`, and hence characterize
`soE8Z.points R` for every subring of a characteristic-`0` field. -/
lemma isE8SO_of_mem_soE8Z_points {R : Type} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 8) R)
    (hg : g ∈ soE8Z.points R) : IsE8SO g.val := by
  let Xmat : Matrix (Fin 8) (Fin 8) (MvPolynomial (GLVar 8) ℤ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))
  have hXmap : Xmat.map (MvPolynomial.aeval (glEval g)).toRingHom = g.val := by
    ext i j; simp [Xmat, glEval]
  refine ⟨fun x => ?_, ?_⟩
  · -- Universal vector identity `e8Q (g *ᵥ x) = e8Q x` from `e8Q (X e_i) = e8Q e_i` and `e8B`.
    have hdiag : ∀ i : Fin 8, e8Q (g.val *ᵥ Pi.single i 1) = e8Q (Pi.single i 1) := by
      intro i
      let p : MvPolynomial (GLVar 8) ℤ :=
        e8Q (fun r => Xmat r i) - MvPolynomial.C (e8Q (Pi.single i (1 : ℤ)))
      have hp : p ∈ soE8Ideal ℤ := fun q hq => by
        have hcol : (fun r => q.val r i) = q.val *ᵥ Pi.single i 1 := by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have h1 : MvPolynomial.aeval (glEval q) (e8Q fun r => Xmat r i) =
            e8Q (fun r => q.val r i) := by
          simpa [Xmat, glEval, Function.comp_def] using
            (e8Q_map (MvPolynomial.aeval (glEval q)).toRingHom (fun r => Xmat r i)).symm
        have h2 : algebraMap ℤ ℚ (e8Q (Pi.single i (1 : ℤ))) = e8Q (Pi.single i (1 : ℚ)) := by
          rw [← e8Q_map]
          congr 1; ext r; simp [Pi.single_apply]
        simp only [p, map_sub, h1, hcol, hq.1, MvPolynomial.aeval_C, h2, sub_self]
      have h0 := hg p hp
      have hcol : (fun r => g.val r i) = g.val *ᵥ Pi.single i 1 := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h1 : MvPolynomial.aeval (glEval g) (e8Q fun r => Xmat r i) =
          e8Q (fun r => g.val r i) := by
        simpa [Xmat, glEval, Function.comp_def] using
          (e8Q_map (MvPolynomial.aeval (glEval g)).toRingHom (fun r => Xmat r i)).symm
      have h2 : algebraMap ℤ R (e8Q (Pi.single i (1 : ℤ))) = e8Q (Pi.single i (1 : R)) := by
        rw [← e8Q_map]
        congr 1; ext r; simp [Pi.single_apply]
      simp only [p, map_sub, h1, hcol, MvPolynomial.aeval_C, h2] at h0
      exact sub_eq_zero.mp h0
    have hoff : ∀ i j : Fin 8,
        e8B (g.val *ᵥ Pi.single i 1) (g.val *ᵥ Pi.single j 1) =
          e8B (Pi.single i 1) (Pi.single j 1) := by
      intro i j
      let p : MvPolynomial (GLVar 8) ℤ :=
        e8B (fun r => Xmat r i) (fun r => Xmat r j) -
          MvPolynomial.C (e8B (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ)))
      have hp : p ∈ soE8Ideal ℤ := fun q hq => by
        have hc : ∀ a : Fin 8, (fun r => q.val r a) = q.val *ᵥ Pi.single a 1 := fun a => by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have h1 : MvPolynomial.aeval (glEval q) (e8B (fun r => Xmat r i) (fun r => Xmat r j)) =
            e8B (fun r => q.val r i) (fun r => q.val r j) := by
          simpa [Xmat, glEval, Function.comp_def] using
            (e8B_map (MvPolynomial.aeval (glEval q)).toRingHom
              (fun r => Xmat r i) (fun r => Xmat r j)).symm
        have h2 : algebraMap ℤ ℚ (e8B (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ))) =
            e8B (Pi.single i (1 : ℚ)) (Pi.single j (1 : ℚ)) := by
          rw [← e8B_map]
          congr 1 <;> (ext r; simp [Pi.single_apply])
        have hqb : e8B (q.val *ᵥ Pi.single i 1) (q.val *ᵥ Pi.single j 1) =
            e8B (Pi.single i 1) (Pi.single j 1) := by
          simp only [e8B, ← Matrix.mulVec_add, hq.1]
        simp only [p, map_sub, h1, hc, hqb, MvPolynomial.aeval_C, h2, sub_self]
      have h0 := hg p hp
      have hc : ∀ a : Fin 8, (fun r => g.val r a) = g.val *ᵥ Pi.single a 1 := fun a => by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h1 : MvPolynomial.aeval (glEval g) (e8B (fun r => Xmat r i) (fun r => Xmat r j)) =
          e8B (fun r => g.val r i) (fun r => g.val r j) := by
        simpa [Xmat, glEval, Function.comp_def] using
          (e8B_map (MvPolynomial.aeval (glEval g)).toRingHom
            (fun r => Xmat r i) (fun r => Xmat r j)).symm
      have h2 : algebraMap ℤ R (e8B (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ))) =
          e8B (Pi.single i (1 : R)) (Pi.single j (1 : R)) := by
        rw [← e8B_map]
        congr 1 <;> (ext r; simp [Pi.single_apply])
      simp only [p, map_sub, h1, hc, MvPolynomial.aeval_C, h2] at h0
      exact sub_eq_zero.mp h0
    have hsum_q : ∀ (s : Finset (Fin 8)),
        e8Q (g.val *ᵥ ∑ i ∈ s, x i • Pi.single i (1 : R)) =
          e8Q (∑ i ∈ s, x i • Pi.single i (1 : R)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [e8Q_zero]
      | cons a s has ih =>
        rw [Finset.sum_cons, Matrix.mulVec_add, e8Q_add, e8Q_add, ih, Matrix.mulVec_smul,
          e8Q_smul, e8Q_smul, hdiag a]
        congr 1
        have hb : ∀ t : Finset (Fin 8),
            e8B (x a • (g.val *ᵥ Pi.single a 1)) (g.val *ᵥ ∑ j ∈ t, x j • Pi.single j 1) =
              e8B (x a • Pi.single a 1) (∑ j ∈ t, x j • Pi.single j 1) := by
          intro t
          induction t using Finset.cons_induction with
          | empty => simp [e8B_zero_right]
          | cons b t hbt iht =>
            rw [Finset.sum_cons, Matrix.mulVec_add, e8B_add_right, e8B_add_right, iht]
            congr 1
            rw [Matrix.mulVec_smul,
              e8B_smul_left, e8B_smul_right, e8B_smul_left, e8B_smul_right, hoff a b]
        exact hb s
    have hx : (∑ i : Fin 8, x i • Pi.single i (1 : R)) = x := by
      ext j; simp [Pi.single_apply]
    simpa only [hx] using hsum_q Finset.univ
  · let p : MvPolynomial (GLVar 8) ℤ := Xmat.det - 1
    have hp : p ∈ soE8Ideal ℤ := fun q hq => by
      have hXq : Xmat.map (MvPolynomial.aeval (glEval q)).toRingHom = q.val := by
        ext i j; simp [Xmat, glEval]
      have hd := RingHom.map_det (MvPolynomial.aeval (glEval q)).toRingHom Xmat
      rw [RingHom.mapMatrix_apply, hXq, hq.2] at hd
      simp only [p, map_sub, map_one]; exact sub_eq_zero.mpr hd
    have h0 := hg p hp
    have hd := RingHom.map_det (MvPolynomial.aeval (glEval g)).toRingHom Xmat
    rw [RingHom.mapMatrix_apply, hXmap] at hd
    simp only [p, map_sub, map_one] at h0
    exact hd.symm.trans (sub_eq_zero.mp h0)

lemma mem_soE8Z_points_iff_field {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
    (g : Matrix.GeneralLinearGroup (Fin 8) K) :
    g ∈ soE8Z.points K ↔ IsE8SO g.val := by
  refine ⟨isE8SO_of_mem_soE8Z_points g, fun hg f hf => ?_⟩
  let fQ : MvPolynomial (GLVar 8) ℚ := MvPolynomial.map (algebraMap ℤ ℚ) f
  have hfQ : ∀ q : Matrix.GeneralLinearGroup (Fin 8) ℚ, IsE8SO q.val →
      MvPolynomial.aeval (glEval q) fQ = 0 := fun q hq => by
    exact (MvPolynomial.aeval_map_algebraMap ℚ (glEval q) f).trans (hf q hq)
  have h0 := vanish_over_charZero_of_vanish_rat hfQ g hg
  have heq : MvPolynomial.aeval (glEval g) fQ = MvPolynomial.aeval (glEval g) f := by
    have : (MvPolynomial.aeval (glEval g)).toRingHom.comp (MvPolynomial.map (algebraMap ℤ ℚ)) =
        (MvPolynomial.aeval (glEval g)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro z; simp
      · intro v; simp
    exact RingHom.congr_fun this f
  exact heq ▸ h0

lemma mem_soE8Q_points_iff_field {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
    (g : Matrix.GeneralLinearGroup (Fin 8) K) :
    g ∈ soE8Q.points K ↔ IsE8SO g.val := by
  refine ⟨fun hg => isE8SO_of_mem_soE8Z_points g fun f hf => ?_,
    fun hg f hf => vanish_over_charZero_of_vanish_rat hf g hg⟩
  have hfQ : MvPolynomial.map (algebraMap ℤ ℚ) f ∈ soE8Ideal ℚ := by
    rw [soE8IdealQ_eq_map_Z]
    exact Ideal.mem_map_of_mem _ hf
  have h0 := hg _ hfQ
  have heq : MvPolynomial.aeval (glEval g) (MvPolynomial.map (algebraMap ℤ ℚ) f) =
      MvPolynomial.aeval (glEval g) f := by
    have : (MvPolynomial.aeval (glEval g)).toRingHom.comp (MvPolynomial.map (algebraMap ℤ ℚ)) =
        (MvPolynomial.aeval (glEval g)).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro x <;> simp
    exact RingHom.congr_fun this f
  exact heq ▸ h0

lemma gl_map_mem_points {n : ℕ} {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (σ : R →+* S)
    (hσ : σ.comp (algebraMap k R) = algebraMap k S)
    (H : AffineGroupSubschemeGL n k) (g : Matrix.GeneralLinearGroup (Fin n) R)
    (hg : g ∈ H.points R) :
    Matrix.GeneralLinearGroup.map σ g ∈ H.points S := by
  intro f hf
  have hcomp : (MvPolynomial.aeval (R := k)
        (glEval (Matrix.GeneralLinearGroup.map σ g))).toRingHom =
      σ.comp (MvPolynomial.aeval (R := k) (glEval g)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have := RingHom.congr_fun hσ c
      simpa using this.symm
    · rintro (⟨i, j⟩ | ⟨⟩)
      · simp [glEval, Matrix.GeneralLinearGroup.map]
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          RingHom.comp_apply, glEval]
        have hdet : (Matrix.GeneralLinearGroup.map σ g).det =
            Units.map σ.toMonoidHom g.det := by
          ext
          change (g.val.map σ).det = σ g.val.det
          exact (RingHom.map_det σ g.val).symm
        rw [hdet, ← map_inv (Units.map σ.toMonoidHom)]
        rfl
  change (MvPolynomial.aeval (glEval (Matrix.GeneralLinearGroup.map σ g))).toRingHom f = 0
  rw [hcomp, RingHom.comp_apply]
  change σ (MvPolynomial.aeval (glEval g) f) = 0
  rw [hg f hf, map_zero]

/-- Characterization of `soE8Q.baseChangeIdeal (AlgebraicClosure ℚ)` as the exact vanishing ideal
of `SO(E_8)(AlgebraicClosure ℚ)`. -/
lemma mem_baseChangeIdeal_soE8Q_iff (f : MvPolynomial (GLVar 8) (AlgebraicClosure ℚ)) :
    f ∈ soE8Q.baseChangeIdeal (AlgebraicClosure ℚ) ↔
      ∀ g : Matrix.GeneralLinearGroup (Fin 8) (AlgebraicClosure ℚ), IsE8SO g.val →
        MvPolynomial.aeval (glEval g) f = 0 := by
  let Qbar := AlgebraicClosure ℚ
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · refine Submodule.span_induction
      (p := fun x _ => ∀ g : Matrix.GeneralLinearGroup (Fin 8) Qbar, IsE8SO g.val →
        MvPolynomial.aeval (glEval g) x = 0) ?_
      (fun _ _ => map_zero _)
      (fun _ _ _ _ h1 h2 g hg => by rw [map_add, h1 g hg, h2 g hg, add_zero])
      (fun c _ _ h1 g hg => by rw [smul_eq_mul, map_mul, h1 g hg, mul_zero]) hf
    rintro _ ⟨p, hp, rfl⟩ g hg
    rw [MvPolynomial.aeval_map_algebraMap]
    exact vanish_over_charZero_of_vanish_rat hp g hg
  · -- Expand every coefficient of `f` in a `ℚ`-basis of `Qbar`.
    classical
    let b := Module.Basis.ofVectorSpace ℚ Qbar
    let S : Finset _ := f.support.biUnion fun s => (b.repr (f.coeff s)).support
    let fQ : _ → MvPolynomial (GLVar 8) ℚ := fun α =>
      ∑ s ∈ f.support, MvPolynomial.monomial s (b.repr (f.coeff s) α)
    have hdecomp : f = ∑ α ∈ S, MvPolynomial.C (b α) *
        MvPolynomial.map (algebraMap ℚ Qbar) (fQ α) := by
      conv_lhs => rw [f.as_sum]
      have hcoeff : ∀ s ∈ f.support, f.coeff s =
          ∑ α ∈ S, algebraMap ℚ Qbar (b.repr (f.coeff s) α) * b α := by
        intro s hs
        have h1 : f.coeff s = ∑ α ∈ (b.repr (f.coeff s)).support,
            (b.repr (f.coeff s) α) • b α := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
            (b.linearCombination_repr (f.coeff s)).symm
        conv_lhs => rw [h1]
        have hsub : (b.repr (f.coeff s)).support ⊆ S := fun α hα =>
          Finset.mem_biUnion.mpr ⟨s, hs, hα⟩
        rw [Finset.sum_subset hsub fun α _ hα => by
          rw [Finsupp.notMem_support_iff.mp hα, zero_smul]]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hsm := Algebra.smul_def (b.repr (f.coeff s) α) (b α)
        exact hsm
      calc
        ∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s) =
            ∑ s ∈ f.support, ∑ α ∈ S,
              MvPolynomial.C (b α) *
                MvPolynomial.monomial s (algebraMap ℚ Qbar (b.repr (f.coeff s) α)) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          conv_lhs => rw [hcoeff s hs]
          rw [map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [MvPolynomial.C_mul_monomial, mul_comm]
        _ = ∑ α ∈ S, MvPolynomial.C (b α) *
              MvPolynomial.map (algebraMap ℚ Qbar) (fQ α) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          simp only [fQ, map_sum, MvPolynomial.map_monomial, Finset.mul_sum]
    have hfQ_mem : ∀ α ∈ S, fQ α ∈ soE8Ideal ℚ := by
      intro α₀ hα₀ g hg
      let gK : Matrix.GeneralLinearGroup (Fin 8) Qbar :=
        Matrix.GeneralLinearGroup.map (algebraMap ℚ Qbar) g
      have hgK : IsE8SO gK.val := by
        have hg' : g ∈ soE8Q.points ℚ := (mem_soE8Q_points_iff_field g).mpr hg
        exact (mem_soE8Q_points_iff_field gK).mp
          (gl_map_mem_points (algebraMap ℚ Qbar) (RingHom.comp_id _) soE8Q g hg')
      have h0 := hf gK hgK
      rw [hdecomp, map_sum] at h0
      have heval : ∀ α, MvPolynomial.aeval (glEval gK)
          (MvPolynomial.map (algebraMap ℚ Qbar) (fQ α)) =
          algebraMap ℚ Qbar (MvPolynomial.aeval (glEval g) (fQ α)) := by
        intro α
        rw [MvPolynomial.aeval_map_algebraMap]
        have hcomp : (MvPolynomial.aeval (glEval gK)) =
            (Algebra.ofId ℚ Qbar).comp (MvPolynomial.aeval (glEval g)) := by
          apply MvPolynomial.algHom_ext
          rintro (⟨i, j⟩ | ⟨⟩)
          · simp [gK, glEval, Matrix.GeneralLinearGroup.map]
          · simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, Algebra.ofId_apply, glEval]
            have hdet : (↑gK.det⁻¹ : Qbar) = algebraMap ℚ Qbar (↑g.det⁻¹ : ℚ) := by
              have h1 : (gK.det : Qbar) = algebraMap ℚ Qbar (g.det : ℚ) := by
                rw [Matrix.GeneralLinearGroup.val_det_apply,
                  Matrix.GeneralLinearGroup.val_det_apply]
                exact (RingHom.map_det (algebraMap ℚ Qbar) g.val).symm
              have h2 : (gK.det : Qbar) * algebraMap ℚ Qbar (↑g.det⁻¹ : ℚ) = 1 := by
                rw [h1, ← map_mul, Units.mul_inv, map_one]
              have h3 : (↑gK.det⁻¹ : Qbar) * (gK.det : Qbar) = 1 := Units.inv_mul gK.det
              calc (↑gK.det⁻¹ : Qbar)
                  = (↑gK.det⁻¹ : Qbar) * ((gK.det : Qbar) * algebraMap ℚ Qbar (↑g.det⁻¹ : ℚ)) := by
                    rw [h2, mul_one]
                _ = algebraMap ℚ Qbar (↑g.det⁻¹ : ℚ) := by rw [← mul_assoc, h3, one_mul]
            exact hdet
        exact AlgHom.congr_fun hcomp (fQ α)
      have hlin : ∑ x : S, (MvPolynomial.aeval (glEval g) (fQ x.1)) • b x.1 = 0 := by
        rw [Finset.sum_coe_sort S (fun α => MvPolynomial.aeval (glEval g) (fQ α) • b α)]
        convert h0 using 1
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, heval α,
          Algebra.smul_def, mul_comm]
      exact Fintype.linearIndependent_iff.mp
        (b.linearIndependent.comp (fun x : S => x.1) Subtype.val_injective) _ hlin ⟨α₀, hα₀⟩
    rw [hdecomp]
    exact Ideal.sum_mem _ fun α hα =>
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hfQ_mem α hα))

lemma isDomain_soE8Q_baseChange :
    IsDomain (MvPolynomial (GLVar 8) (AlgebraicClosure ℚ) ⧸
      soE8Q.baseChangeIdeal (AlgebraicClosure ℚ)) := by
  rw [Ideal.Quotient.isDomain_iff_prime]
  refine ⟨fun htop => ?_, fun {f₁ f₂} h12 => ?_⟩
  · have h1 : (1 : MvPolynomial (GLVar 8) (AlgebraicClosure ℚ)) ∈
        soE8Q.baseChangeIdeal (AlgebraicClosure ℚ) := htop ▸ Submodule.mem_top
    have h0 := (mem_baseChangeIdeal_soE8Q_iff 1).mp h1 1 (isE8SO_one _)
    rw [map_one] at h0
    exact one_ne_zero h0
  · have hvan := (mem_baseChangeIdeal_soE8Q_iff (f₁ * f₂)).mp h12
    rcases soE8_irreducible hvan with h1 | h2
    · exact Or.inl ((mem_baseChangeIdeal_soE8Q_iff f₁).mpr h1)
    · exact Or.inr ((mem_baseChangeIdeal_soE8Q_iff f₂).mpr h2)

/-- Two-coordinate sign-flip matrix in `SO_8(K)`. -/
def signFlipMat (R : Type*) [CommRing R] (a b : Fin 8) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.diagonal fun i => if i = a ∨ i = b then -1 else 1

lemma isStdSO_signFlipMat {R : Type*} [CommRing R] {a b : Fin 8} (hab : a ≠ b) :
    IsStdSO (signFlipMat R a b) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [signFlipMat, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring
  · simp only [signFlipMat, Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : (∏ i ∈ (Finset.univ.erase a).erase b,
        (if i = a ∨ i = b then (-1 : R) else 1)) = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp only [Finset.mem_erase] at hi; simp [hi.1, hi.2.1]
    rw [hrest, mul_one, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]; ring

/-- Quarter-turn rotation matrix in the `(a, b)`-plane in `SO_8(R)`. -/
def planeRotMat (R : Type*) [CommRing R] (a b : Fin 8) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j =>
    if i = a ∧ j = a then 0
    else if i = b ∧ j = b then 0
    else if i = a ∧ j = b then -1
    else if i = b ∧ j = a then 1
    else if i = j then 1
    else 0

lemma isStdSO_planeRotMat {R : Type*} [CommRing R] {a b : Fin 8} (hab : a ≠ b) :
    IsStdSO (planeRotMat R a b) := by
  have hba : b ≠ a := hab.symm
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, planeRotMat, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hia : i = a
    · subst hia
      by_cases hja : j = i
      · rw [hja, Finset.sum_eq_single b]
        · simp [hab, hba]
        · intro k _ hkb; by_cases hki : k = i <;> simp [hki, hkb, hab]
        · intro hm; exact False.elim (hm (Finset.mem_univ b))
      · rw [Finset.sum_eq_single b]
        · by_cases hjb : j = b
          · rw [hjb]; simp [hba, hab]
          · simp [hja, Ne.symm hja, hjb, Ne.symm hjb, hab, hba]
        · intro k _ hkb; by_cases hki : k = i <;> simp [hki, hkb, hja, hab]
        · intro hm; exact False.elim (hm (Finset.mem_univ b))
    · by_cases hib : i = b
      · rw [hib] at hia ⊢
        rw [Finset.sum_eq_single a]
        · by_cases hja : j = a
          · rw [hja]; simp [hab, hba]
          · by_cases hjb : j = b
            · rw [hjb]; simp [hab, hba]
            · simp [hja, Ne.symm hja, hjb, Ne.symm hjb, hab, hba]
        · intro k _ hka; by_cases hkb : k = b <;> simp [hka, hkb, hba]
        · intro hm; exact False.elim (hm (Finset.mem_univ a))
      · rw [Finset.sum_eq_single i]
        · by_cases hji : j = i
          · subst hji; simp [hia, hib]
          · simp [hia, hib, Ne.symm hji]
        · intro k _ hki
          have h1 : ¬ (k = a ∧ i = a) := fun h => hia h.2
          have h2 : ¬ (k = b ∧ i = b) := fun h => hib h.2
          have h3 : ¬ (k = a ∧ i = b) := fun h => hib h.2
          have h4 : ¬ (k = b ∧ i = a) := fun h => hia h.2
          simp [h1, h2, h3, h4, hki]
        · intro hm; exact False.elim (hm (Finset.mem_univ i))
  · -- Determinant `1`: swap `(a, b)` into the permutation formula via `Equiv.swap a b`.
    have hdet : (planeRotMat R a b).det = 1 := by
      rw [Matrix.det_apply]
      have hsingle : ∀ σ : Equiv.Perm (Fin 8),
          σ ≠ 1 → σ ≠ Equiv.swap a b →
          (∏ i : Fin 8, planeRotMat R a b (σ i) i) = 0 := by
        intro σ h1 hsw
        by_contra hnz
        have hnz' : ∀ i : Fin 8, planeRotMat R a b (σ i) i ≠ 0 := fun i hi0 =>
          hnz (Finset.prod_eq_zero (Finset.mem_univ i) hi0)
        have hfix : ∀ i : Fin 8, i ≠ a → i ≠ b → σ i = i := by
          intro i hia hib
          have hi := hnz' i
          simp only [planeRotMat, Matrix.of_apply, hia, hib, and_false, ↓reduceIte] at hi
          by_contra hne; exact hi (if_neg hne)
        have ha : σ a = b := by
          have hi := hnz' a
          by_contra hne
          have h0 : planeRotMat R a b (σ a) a = 0 := by
            simp only [planeRotMat, Matrix.of_apply]
            by_cases h1 : σ a = a
            · simp [h1]
            · simp [h1, hne, hab]
          exact hi h0
        have hb : σ b = a := by
          have hi := hnz' b
          by_contra hne
          have h0 : planeRotMat R a b (σ b) b = 0 := by
            simp only [planeRotMat, Matrix.of_apply]
            by_cases h1 : σ b = b
            · simp [h1, hba]
            · simp [h1, hne, hba]
          exact hi h0
        apply hsw
        ext i
        by_cases hia : i = a
        · subst hia; simp [ha]
        · by_cases hib : i = b
          · subst hib; simp [hb]
          · rw [hfix i hia hib, Equiv.swap_apply_of_ne_of_ne hia hib]
      rw [Finset.sum_eq_single (Equiv.swap a b)]
      · rw [Equiv.Perm.sign_swap hab]
        have hprod : (∏ i : Fin 8, planeRotMat R a b (Equiv.swap a b i) i) = -1 := by
          have h1 : ∀ i : Fin 8, i ≠ a → i ≠ b →
              planeRotMat R a b (Equiv.swap a b i) i = 1 := fun i hia hib => by
            simp [Equiv.swap_apply_of_ne_of_ne hia hib, planeRotMat, hia, hib]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase (Finset.univ.erase a) _
              (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)]
          have hrest : (∏ i ∈ (Finset.univ.erase a).erase b,
              planeRotMat R a b (Equiv.swap a b i) i) = 1 :=
            Finset.prod_eq_one fun i hi => by
              simp only [Finset.mem_erase] at hi
              exact h1 i hi.2.1 hi.1
          rw [hrest, mul_one]
          simp [planeRotMat, hab, hba]
        simp [hprod]
      · intro σ _ hσsw
        by_cases hσ1 : σ = 1
        · subst hσ1
          have : (∏ i : Fin 8, planeRotMat R a b i i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ a) (by simp [planeRotMat])
          simp [this]
        · simp [hsingle σ hσ1 hσsw]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    exact hdet

/-- Over an algebraically closed field of char `0`, a matrix `M ∈ M_n(K)` satisfying
`trace(M ^ k) = 0` for all `k ≥ 1` is nilpotent (Newton's identities). -/
lemma charpoly_pow_roots {L : Type*} [Field L] [IsAlgClosed L] :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (k : ℕ),
      (A ^ k).charpoly.roots = A.charpoly.roots.map (· ^ k) := by
  intro n
  induction n with
  | zero =>
    intro A k
    have hA : A = 0 := Subsingleton.elim A 0
    have hAk : A ^ k = 0 := Subsingleton.elim (A ^ k) 0
    simp [hA]
  | succ m ihm =>
    intro A k
    rcases k.eq_zero_or_pos with rfl | hkpos
    · have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) L).charpoly =
          (Polynomial.X - 1) ^ (m + 1) := by simp [Matrix.charpoly_one]
      have hdegA : A.charpoly.roots.card = m + 1 := by
        have hs := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly)
        simpa [Matrix.charpoly_natDegree_eq_dim] using hs
      rw [pow_zero, h1, Polynomial.roots_pow,
        show (Polynomial.X - (1 : Polynomial L)) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
      have hmap : A.charpoly.roots.map (fun x : L => x ^ 0) =
          Multiset.replicate A.charpoly.roots.card (1 : L) := by
        simp [pow_zero]
      rw [hmap, hdegA]
    · have hdeg0 : A.charpoly.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact_mod_cast Nat.succ_ne_zero m
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root A.charpoly hdeg0
      have hdet0 : (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) L) - A).det = 0 := by
        have hev : Polynomial.eval μ A.charpoly = 0 := Polynomial.IsRoot.def.mp hμ
        rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det] at hev
        convert hev using 2
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
          Matrix.charmatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Polynomial.eval_sub]
        by_cases hij : i = j <;> simp [hij]
      obtain ⟨v, hvnz, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hAv : A *ᵥ v = μ • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
        exact hv0.symm
      have hpow : ∀ j : ℕ, (A ^ j) *ᵥ v = (μ ^ j) • v := fun j => by
        induction j with
        | zero => simp
        | succ j ihj =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihj, Matrix.mulVec_smul, hAv, smul_smul,
            ← pow_succ]
      let S : Submodule L (Fin (m + 1) → L) := Submodule.span L {v}
      have hSinv : ∀ (j : ℕ), ∀ x ∈ S, (A ^ j).mulVecLin x ∈ S := fun j x hx => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, Matrix.mulVecLin_apply, hpow j, smul_comm]
        exact S.smul_mem _ (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
      have hS1 : ∀ x ∈ S, A.mulVecLin x ∈ S := fun x hx => by simpa [pow_one] using hSinv 1 x hx
      let Q := (Fin (m + 1) → L) ⧸ S
      have hdimS : Module.finrank L S = 1 := finrank_span_singleton hvnz
      have hdimQ : Module.finrank L Q = m := by
        have hfq := Submodule.finrank_quotient_add_finrank S
        rw [hdimS, Module.finrank_fin_fun] at hfq
        change Module.finrank L Q + 1 = m + 1 at hfq
        omega
      let bQ : Module.Basis (Fin m) L Q := (Module.finBasis L Q).reindex (finCongr hdimQ)
      obtain ⟨C, hC⟩ := S.exists_isCompl
      let eCQ : C ≃ₗ[L] Q := (S.quotientEquivOfIsCompl C hC).symm
      let bC : Module.Basis (Fin m) L C := bQ.map eCQ.symm
      let bS : Module.Basis (Fin 1) L S :=
        (Module.Basis.singleton (Fin 1) L).map
          (LinearEquiv.ofBijective
            (LinearMap.toSpanSingleton L S ⟨v, Submodule.mem_span_singleton_self v⟩)
            ⟨fun a b hab => by
              have hval : (a - b) • v = 0 := by
                have := congrArg Subtype.val hab
                change a • v = b • v at this
                rw [sub_smul, this, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp hval).resolve_right hvnz),
             fun ⟨x, hx⟩ => by
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
              exact ⟨c, rfl⟩⟩)
      let eSC : (S × C) ≃ₗ[L] (Fin (m + 1) → L) := Submodule.prodEquivOfIsCompl S C hC
      let bV : Module.Basis (Fin 1 ⊕ Fin m) L (Fin (m + 1) → L) := (bS.prod bC).map eSC
      have hbS0 : (bS 0 : Fin (m + 1) → L) = v := by
        simp only [bS, Module.Basis.map_apply, Module.Basis.singleton_apply]
        change ((1 : L) • v) = v
        exact one_smul L v
      have hbV_inl : bV (Sum.inl 0) = v := by
        simp [bV, eSC, hbS0, Module.Basis.prod_apply]
      have hbV_inr : ∀ j : Fin m, Submodule.Quotient.mk (p := S) (bV (Sum.inr j)) = bQ j := by
        intro j
        have h1 : bV (Sum.inr j) = (bC j).1 := by simp [bV, eSC, Module.Basis.prod_apply]
        rw [h1]
        have h3 : Submodule.Quotient.mk (p := S) (bC j).1 = eCQ (bC j) := rfl
        rw [h3]; exact eCQ.apply_symm_apply (bQ j)
      let fQ : Q →ₗ[L] Q := Submodule.mapQ S S A.mulVecLin hS1
      let AQ : Matrix (Fin m) (Fin m) L := LinearMap.toMatrix bQ bQ fQ
      have hcp_gen : ∀ (j : ℕ), 0 < j →
          (A ^ j).charpoly = (Polynomial.X - Polynomial.C (μ ^ j)) * (AQ ^ j).charpoly := by
        intro j _
        let Mj : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) L :=
          LinearMap.toMatrix bV bV (A ^ j).mulVecLin
        have hcpM : (A ^ j).charpoly = Mj.charpoly := by
          have h1 := LinearMap.charpoly_toMatrix (A ^ j).mulVecLin (Pi.basisFun L (Fin (m + 1)))
          have h2 := LinearMap.charpoly_toMatrix (A ^ j).mulVecLin bV
          have htm : LinearMap.toMatrix (Pi.basisFun L (Fin (m + 1)))
              (Pi.basisFun L (Fin (m + 1))) (A ^ j).mulVecLin = A ^ j := by
            ext a b; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [htm] at h1
          exact h1.trans h2.symm
        have h21 : Mj.toBlocks₂₁ = 0 := by
          ext i r; fin_cases r
          have hrep : eSC.symm ((A ^ j).mulVecLin (bV (Sum.inl 0))) =
              (⟨(μ ^ j) • v, S.smul_mem _ (Submodule.mem_span_singleton_self v)⟩, 0) :=
            eSC.injective (by
              rw [eSC.apply_symm_apply, hbV_inl, Matrix.mulVecLin_apply, hpow j]; simp [eSC])
          change Mj (Sum.inr i) (Sum.inl 0) = 0
          simp only [Mj, LinearMap.toMatrix_apply, bV, Module.Basis.map_repr,
            LinearEquiv.trans_apply]
          rw [hrep]
          simp [Module.Basis.prod_repr_inr]
        have h11 : Mj.toBlocks₁₁ = Matrix.of (fun _ _ : Fin 1 => μ ^ j) := by
          ext r s; fin_cases r; fin_cases s
          have hrep : eSC.symm ((A ^ j).mulVecLin (bV (Sum.inl 0))) =
              ((μ ^ j) • bS 0, 0) :=
            eSC.injective (by
              rw [eSC.apply_symm_apply, hbV_inl, Matrix.mulVecLin_apply, hpow j]
              simp [eSC, hbS0])
          change Mj (Sum.inl 0) (Sum.inl 0) = μ ^ j
          simp only [Mj, LinearMap.toMatrix_apply, bV, Module.Basis.map_repr,
            LinearEquiv.trans_apply]
          rw [hrep]
          simp [Module.Basis.prod_repr_inl]
        have hfQ_pow : ∀ d : ℕ, Submodule.mapQ S S (A ^ d).mulVecLin (hSinv d) = fQ ^ d := by
          intro d; induction d with
          | zero =>
            apply LinearMap.ext; intro q
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
            simp
          | succ r ihr =>
            apply LinearMap.ext; intro q
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
            have hstep : (A ^ (r + 1)).mulVecLin x = A.mulVecLin ((A ^ r).mulVecLin x) := by
              simp [pow_succ', Matrix.mulVec_mulVec]
            change Submodule.Quotient.mk ((A ^ (r + 1)).mulVecLin x) =
              (fQ ^ (r + 1)) (Submodule.Quotient.mk x)
            have hfr : (fQ ^ (r + 1)) (Submodule.Quotient.mk x) =
                fQ ((fQ ^ r) (Submodule.Quotient.mk x)) := by
              rw [pow_succ']; rfl
            rw [hfr, ← ihr]
            change Submodule.Quotient.mk ((A ^ (r + 1)).mulVecLin x) =
              Submodule.Quotient.mk (A.mulVecLin ((A ^ r).mulVecLin x))
            rw [hstep]
        have h22 : Mj.toBlocks₂₂ = AQ ^ j := by
          have hpowM : ∀ d : ℕ, AQ ^ d = LinearMap.toMatrix bQ bQ (fQ ^ d) := fun d => by
            induction d with
            | zero => simp [LinearMap.toMatrix_one]
            | succ r ihr => rw [pow_succ, pow_succ, ihr, ← LinearMap.toMatrix_mul]
          rw [hpowM j, ← hfQ_pow j]
          ext r s
          let p := eSC.symm ((A ^ j).mulVecLin (bV (Sum.inr s)))
          have hp : (p.1 : Fin (m + 1) → L) + (p.2 : Fin (m + 1) → L) =
              (A ^ j).mulVecLin (bV (Sum.inr s)) := eSC.apply_symm_apply _
          have hqeq : Submodule.Quotient.mk (p := S) ((A ^ j).mulVecLin (bV (Sum.inr s))) =
              eCQ p.2 := by
            rw [← hp, Submodule.Quotient.mk_add,
              (Submodule.Quotient.mk_eq_zero S).mpr p.1.2, zero_add]
            rfl
          have hmk : Submodule.mapQ S S (A ^ j).mulVecLin (hSinv j) (bQ s) = eCQ p.2 := by
            rw [← hbV_inr s]; exact hqeq
          simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Mj, LinearMap.toMatrix_apply,
            bV, Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inr,
            bC, LinearEquiv.symm_symm]
          change (bQ.repr (eCQ p.2)) r = _
          rw [← hmk]
        have hfb : Mj = Matrix.fromBlocks Mj.toBlocks₁₁ Mj.toBlocks₁₂ 0 Mj.toBlocks₂₂ := by
          rw [← h21, Matrix.fromBlocks_toBlocks]
        rw [hcpM, hfb, Matrix.charpoly_fromBlocks_zero₂₁, h11, h22]
        congr 1
        simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique]
      have hcp1 := hcp_gen 1 Nat.one_pos
      rw [pow_one, pow_one, pow_one] at hcp1
      have hcpk := hcp_gen k hkpos
      have hnz1 : (Polynomial.X - Polynomial.C μ) * AQ.charpoly ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Matrix.charpoly_monic _).ne_zero
      have hnzk : (Polynomial.X - Polynomial.C (μ ^ k)) * (AQ ^ k).charpoly ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Matrix.charpoly_monic _).ne_zero
      rw [hcp1, hcpk, Polynomial.roots_mul hnz1, Polynomial.roots_mul hnzk,
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, ihm AQ k, Multiset.map_add,
        Multiset.map_singleton]

lemma isNilpotent_of_forall_trace_pow_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (htr : ∀ k : ℕ, 1 ≤ k → (M ^ k).trace = 0) :
    IsNilpotent M := by
  -- Use Newton's identity on the monic charpoly `p = M.charpoly = X^n + ∑_{j<n} c_j X^j`:
  -- if `p ≠ X^n`, let `m` be largest `< n` with `c_m ≠ 0`, and descend on `n - m`.
  let p : Polynomial K := M.charpoly
  have hmon : p.Monic := Matrix.charpoly_monic M
  have hdeg : p.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  suffices hcoeff : ∀ d : ℕ, 1 ≤ d → d ≤ n → p.coeff (n - d) = 0 by
    have hpeq : p = Polynomial.X ^ n := by
      ext k
      rw [Polynomial.coeff_X_pow]
      by_cases hkn : k = n
      · subst hkn; rw [if_pos rfl, ← hdeg]; exact hmon.leadingCoeff
      · rw [if_neg hkn]
        by_cases hlt : k < n
        · have := hcoeff (n - k) (by omega) (by omega)
          rwa [show n - (n - k) = k by omega] at this
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact ⟨n, by simpa [p, hpeq] using Matrix.aeval_self_charpoly M⟩
  -- Split `p` over `AlgebraicClosure K` into linear factors `∏ i : Fin n, (X - C (r i))`.
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let ML : Matrix (Fin n) (Fin n) L := M.map ι
  have hpL : p.map ι = ML.charpoly := by simp [p, ML, Matrix.charpoly_map]
  have hsplits : ML.charpoly.Splits := IsAlgClosed.splits ML.charpoly
  have hcard : ML.charpoly.roots.card = n := by
    have h1 := Polynomial.splits_iff_card_roots.mp hsplits
    simpa [Matrix.charpoly_natDegree_eq_dim] using h1
  let rootsList : List L := ML.charpoly.roots.toList
  have hlen : rootsList.length = n := by simpa [rootsList] using hcard
  let r : Fin n → L := fun i => rootsList.get (i.cast hlen.symm)
  have hmult : ML.charpoly.roots = Multiset.ofList (List.ofFn r) := by
    have hof : List.ofFn r = rootsList := List.ext_get (by simp [hlen]) (by simp [r])
    rw [hof]
    exact (Multiset.coe_toList _).symm
  have hfac : ML.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
    have h1 := hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic ML)
    rw [hmult] at h1
    simpa [List.prod_ofFn] using h1
  -- Power sums `∑ i, (r i) ^ k = (ML ^ k).trace = 0` for all `1 ≤ k`.
  have hpow_sum : ∀ k : ℕ, 1 ≤ k → ∑ i : Fin n, r i ^ k = 0 := by
    intro k hk
    have htrk : (ML ^ k).trace = 0 := by
      have hm : ML ^ k = (M ^ k).map ι := (Matrix.map_pow M ι k).symm
      rw [hm]
      change (∑ i, ι ((M ^ k) i i)) = 0
      rw [← map_sum]
      change ι (M ^ k).trace = 0
      rw [htr k hk, map_zero]
    -- `ML.trace_pow_eq_sum_roots_pow`: prove via `Matrix.trace_eq_sum_roots_charpoly_of_splits`
    -- applied to `ML ^ k`, whose charpoly roots are `(r i) ^ k`.
    have hchar_pow : (ML ^ k).charpoly.roots = ML.charpoly.roots.map (· ^ k) :=
      charpoly_pow_roots ML k
    have htr_roots : (ML ^ k).trace = (ML ^ k).charpoly.roots.sum :=
      Matrix.trace_eq_sum_roots_charpoly (ML ^ k)
    rw [htr_roots, hchar_pow, hmult, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn,
      List.sum_ofFn] at htrk
    exact htrk
  -- Elementary symmetric polynomials of `r` vanish by Newton's identity!
  -- Vieta: `ML.charpoly.coeff (n - d) = (-1)^d * esymm d r`, and `d * esymm d` is a combination
  -- of `esymm j * psum (d - j)` for `j < d`.
  have hall_r_zero : ∀ i : Fin n, r i = 0 := by
    by_contra hnot
    push Not at hnot
    -- Distinct nonzero values among `r i` have positive-natural-number multiplicities `m_a ≠ 0`
    -- in `L` (since `CharZero L`), contradicting Vandermonde invertibility!
    classical
    let S : Finset L := (Finset.univ.image r).erase 0
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hnot
      exact ⟨r i, Finset.mem_erase.mpr ⟨hi, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩⟩
    let mult : L → L := fun a => ((Finset.univ.filter fun i : Fin n => r i = a).card : L)
    let m := S.card
    let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hvand : ∀ k : Fin m,
        ∑ j : Fin m, mult (eS j).1 * (eS j).1 ^ (k.1 + 1) = 0 := by
      intro k
      have hk := hpow_sum (k.1 + 1) (Nat.succ_pos k.1)
      have hpart : (∑ i : Fin n, r i ^ (k.1 + 1)) =
          ∑ a ∈ S, mult a * a ^ (k.1 + 1) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ.image r)
          (fun i _ => Finset.mem_image_of_mem r (Finset.mem_univ i))]
        have herase : ∑ a ∈ Finset.univ.image r,
            (∑ i ∈ Finset.univ.filter (fun i => r i = a), r i ^ (k.1 + 1)) =
            ∑ a ∈ S, mult a * a ^ (k.1 + 1) := by
          have h0 : ∀ a ∈ Finset.univ.image r, a ∉ S →
              (∑ i ∈ Finset.univ.filter (fun i => r i = a), r i ^ (k.1 + 1)) = 0 := by
            intro a ha hna
            have ha0 : a = 0 := by
              by_contra hne; exact hna (Finset.mem_erase.mpr ⟨hne, ha⟩)
            subst ha0
            exact Finset.sum_eq_zero fun i hi => by
              rw [(Finset.mem_filter.mp hi).2, zero_pow (Nat.succ_ne_zero k.1)]
          rw [← Finset.sum_subset (Finset.erase_subset 0 (Finset.univ.image r)) h0]
          refine Finset.sum_congr rfl fun a _ => ?_
          have : ∀ i ∈ Finset.univ.filter (fun i => r i = a), r i ^ (k.1 + 1) = a ^ (k.1 + 1) :=
            fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        exact herase
      rw [hpart] at hk
      rw [← hk, ← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv eS _ _ fun _ => rfl
    let V : Matrix (Fin m) (Fin m) L := Matrix.vandermonde fun j : Fin m => (eS j).1
    let w : Fin m → L := fun j => mult (eS j).1 * (eS j).1
    have hVw : V.transpose *ᵥ w = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
        w, Pi.zero_apply]
      convert hvand k using 1
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    have hVdet : V.transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j hij => sub_ne_zero.mpr fun heq => ?_
      have : i = j := eS.injective (Subtype.ext heq.symm)
      exact (Finset.mem_Ioi.mp hij).ne this
    have hw0 : w = 0 := by
      by_contra hwnz
      exact hVdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hwnz, hVw⟩)
    obtain ⟨a, ha⟩ := hSne
    let j₀ : Fin m := eS.symm ⟨a, ha⟩
    have hj₀ : w j₀ = 0 := congrFun hw0 j₀
    have heS : (eS j₀).1 = a := by simp [j₀]
    simp only [w, heS] at hj₀
    have hanz : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hma : mult a = 0 := (mul_eq_zero.mp hj₀).resolve_right hanz
    obtain ⟨_, haimg⟩ := Finset.mem_erase.mp ha
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp haimg
    have hpos : 0 < (Finset.univ.filter fun i : Fin n => r i = r i₀).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
    exact Nat.cast_ne_zero.mpr hpos.ne' hma
  have hML : ML.charpoly = Polynomial.X ^ n := by
    rw [hfac]
    simp [hall_r_zero]
  intro d hd1 hdn
  apply ι.injective
  rw [map_zero, ← Polynomial.coeff_map, hpL, hML, Polynomial.coeff_X_pow,
    if_neg (by omega)]

lemma isReductiveQ_soE8Q : IsReductiveQ soE8Q := by
  let Qbar := AlgebraicClosure ℚ
  refine ⟨isDomain_soE8Q_baseChange, fun U _ _ hnorm hunip u hu => ?_⟩
  -- Every `v ∈ U(Qbar)` is unipotent, hence `trace v = 8`.
  have htr8 : ∀ v ∈ U.points Qbar, v.val.trace = 8 := by
    intro v hv
    have h0 : (v.val - 1).trace = 0 :=
      (Matrix.isNilpotent_trace_of_isNilpotent (hunip v hv)).eq_zero
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at h0
    exact sub_eq_zero.mp (by simpa using h0)
  -- Common fixed subspace `W = {x ∈ Qbar^8 | ∀ v ∈ U(Qbar), v *ᵥ x = x}` is nonzero.
  let W : Submodule Qbar (Fin 8 → Qbar) :=
    { carrier := {x | ∀ v ∈ U.points Qbar, v.val *ᵥ x = x}
      add_mem' := fun {a b} ha hb v hv => by rw [Matrix.mulVec_add, ha v hv, hb v hv]
      zero_mem' := fun v _ => Matrix.mulVec_zero v.val
      smul_mem' := fun c {a} ha v hv => by rw [Matrix.mulVec_smul, ha v hv] }
  have hWne : W ≠ ⊥ := by
    -- The `Qbar`-span `I₀` of `{v - 1 | v ∈ U(Qbar)}` consists of nilpotent matrices!
    let A : Subalgebra Qbar (Matrix (Fin 8) (Fin 8) Qbar) :=
      Algebra.adjoin Qbar {M | ∃ v ∈ U.points Qbar, M = v.val}
    have hA_span : Subalgebra.toSubmodule A =
        Submodule.span Qbar {M | ∃ v ∈ U.points Qbar, M = v.val} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr Algebra.subset_adjoin)
      rw [Algebra.adjoin_eq_span]
      refine Submodule.span_mono ?_
      intro M hM
      refine Submonoid.closure_induction
        (fun x hx => hx) ⟨1, (U.points Qbar).one_mem, rfl⟩
        (fun _ _ _ _ h1 h2 => ?_) hM
      rcases h1 with ⟨v₁, hv₁, rfl⟩
      rcases h2 with ⟨v₂, hv₂, rfl⟩
      exact ⟨v₁ * v₂, (U.points Qbar).mul_mem hv₁ hv₂, rfl⟩
    let I₀ : Submodule Qbar (Matrix (Fin 8) (Fin 8) Qbar) :=
      Submodule.span Qbar {M | ∃ v ∈ U.points Qbar, M = v.val - 1}
    have hI₀_mul : ∀ x ∈ I₀, ∀ y ∈ Subalgebra.toSubmodule A, x * y ∈ I₀ := by
      intro x hx y hy
      rw [hA_span] at hy
      refine Submodule.span_induction (p := fun x _ => x * y ∈ I₀) ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact I₀.add_mem h1 h2)
        (fun c _ _ h1 => by rw [smul_mul_assoc]; exact I₀.smul_mem c h1) hx
      rintro _ ⟨v₁, hv₁, rfl⟩
      refine Submodule.span_induction (p := fun y _ => (v₁.val - 1) * y ∈ I₀) ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact I₀.add_mem h1 h2)
        (fun c _ _ h1 => by rw [mul_smul_comm]; exact I₀.smul_mem c h1) hy
      rintro _ ⟨v₂, hv₂, rfl⟩
      have heq : (v₁.val - 1) * v₂.val = ((v₁ * v₂).val - 1) - (v₂.val - 1) := by
        change (v₁.val - 1) * v₂.val = (v₁.val * v₂.val - 1) - (v₂.val - 1)
        rw [sub_mul, one_mul]; abel
      rw [heq]
      exact I₀.sub_mem
        (Submodule.subset_span ⟨v₁ * v₂, (U.points Qbar).mul_mem hv₁ hv₂, rfl⟩)
        (Submodule.subset_span ⟨v₂, hv₂, rfl⟩)
    have hI₀_tr : ∀ x ∈ I₀, x.trace = 0 := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ => x.trace = 0) ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [Matrix.trace_add, h1, h2, add_zero])
        (fun c _ _ h1 => by rw [Matrix.trace_smul, h1, smul_zero]) hx
      rintro _ ⟨v, hv, rfl⟩
      rw [Matrix.trace_sub, htr8 v hv, Matrix.trace_one, Fintype.card_fin]
      norm_num
    have hI₀_le_A : I₀ ≤ Subalgebra.toSubmodule A := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact A.sub_mem (Algebra.subset_adjoin ⟨v, hv, rfl⟩) A.one_mem
    have hI₀_pow : ∀ x ∈ I₀, ∀ k : ℕ, 1 ≤ k → x ^ k ∈ I₀ := by
      intro x hx k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      induction m with
      | zero => simpa using hx
      | succ m ihm =>
        rw [pow_succ]
        exact hI₀_mul _ (ihm (Nat.succ_pos m)) x (hI₀_le_A hx)
    have hI₀_nil : ∀ x ∈ I₀, IsNilpotent x := fun x hx =>
      isNilpotent_of_forall_trace_pow_zero x fun k hk => hI₀_tr _ (hI₀_pow x hx k hk)
    -- Choose a nonzero subspace `S ≤ Qbar^8` of minimal `finrank` invariant under `I₀`.
    -- Even simpler: pick `x ∈ Qbar^8 \ {0}` minimizing `finrank (I₀ x)`; if `I₀ x ≠ 0`, then
    -- since `I₀` is finite-dimensional with a basis `b₁,...,b_r`, take nonzero `S ≤ Qbar^8` with
    -- `I₀ S < S`: actually `I₀ ^ m = 0` by Engel/Wedderburn via `jacobson A`!
    let J : Ideal A :=
      { carrier := {a : A | a.1 ∈ I₀}
        add_mem' := I₀.add_mem
        zero_mem' := I₀.zero_mem
        smul_mem' := fun a {x} hx => by
          -- Also prove left multiplication `a * x ∈ I₀`!
          change a.1 * x.1 ∈ I₀
          have ha : a.1 ∈ Subalgebra.toSubmodule A := a.2
          rw [hA_span] at ha
          refine Submodule.span_induction (p := fun m _ => m * x.1 ∈ I₀) ?_ (by simp)
            (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact I₀.add_mem h1 h2)
            (fun c _ _ h1 => by rw [smul_mul_assoc]; exact I₀.smul_mem c h1) ha
          rintro _ ⟨v₁, hv₁, rfl⟩
          have hx' : x.1 ∈ I₀ := hx
          refine Submodule.span_induction (p := fun y _ => v₁.val * y ∈ I₀) ?_ (by simp)
            (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact I₀.add_mem h1 h2)
            (fun c _ _ h1 => by rw [mul_smul_comm]; exact I₀.smul_mem c h1) hx'
          rintro _ ⟨v₂, hv₂, rfl⟩
          have heq : v₁.val * (v₂.val - 1) = ((v₁ * v₂).val - 1) - (v₁.val - 1) := by
            change v₁.val * (v₂.val - 1) = (v₁.val * v₂.val - 1) - (v₁.val - 1)
            rw [mul_sub, mul_one, sub_sub_sub_cancel_right]
          rw [heq]
          exact I₀.sub_mem
            (Submodule.subset_span ⟨v₁ * v₂, (U.points Qbar).mul_mem hv₁ hv₂, rfl⟩)
            (Submodule.subset_span ⟨v₁, hv₁, rfl⟩) }
    -- Every `j ∈ J` is nilpotent, so `1 - a * j` is invertible in `A` (geometric series!).
    have hJ_unit : ∀ j : A, j ∈ J → IsUnit (1 - j) := by
      intro j hj
      obtain ⟨m, hm⟩ := hI₀_nil j.1 hj
      have hmA : j ^ m = 0 := Subtype.ext (by
        have hpw : ∀ k : ℕ, (j ^ k).1 = j.1 ^ k := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
        rw [hpw]; exact hm)
      have hg1 : (1 - j) * (∑ r ∈ Finset.range m, j ^ r) = 1 := by
        have hgs := mul_neg_geom_sum j m
        rw [hmA, sub_zero] at hgs; exact hgs
      have hg2 : (∑ r ∈ Finset.range m, j ^ r) * (1 - j) = 1 := by
        have hgs := geom_sum_mul_neg j m
        rw [hmA, sub_zero] at hgs; exact hgs
      exact ⟨⟨1 - j, ∑ r ∈ Finset.range m, j ^ r, hg1, hg2⟩, rfl⟩
    -- Define the `I₀`-image subspace `F(V₀) = span{x *ᵥ w | x ∈ I₀, w ∈ V₀}` and show `F(⊤) < ⊤`!
    let step : Submodule Qbar (Fin 8 → Qbar) → Submodule Qbar (Fin 8 → Qbar) := fun V₀ =>
      Submodule.span Qbar {z | ∃ x ∈ I₀, ∃ w ∈ V₀, z = x *ᵥ w}
    have hstep_le : ∀ V₀, (∀ v ∈ U.points Qbar, ∀ w ∈ V₀, v.val *ᵥ w ∈ V₀) → step V₀ ≤ V₀ := by
      intro V₀ hinv
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, w, hw, rfl⟩
      refine Submodule.span_induction (p := fun x _ => x *ᵥ w ∈ V₀) ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [Matrix.add_mulVec]; exact V₀.add_mem h1 h2)
        (fun c _ _ h1 => by rw [Matrix.smul_mulVec]; exact V₀.smul_mem c h1) hx
      rintro _ ⟨v, hv, rfl⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact V₀.sub_mem (hinv v hv w hw) hw
    -- Iterate `step`: strictly decreases `finrank` until `step V₀ = ⊥` with `V₀ ≠ ⊥`!
    have hiter : ∀ (d : ℕ) (V₀ : Submodule Qbar (Fin 8 → Qbar)),
        V₀ ≠ ⊥ → Module.finrank Qbar V₀ = d →
        (∀ v ∈ U.points Qbar, ∀ w ∈ V₀, v.val *ᵥ w ∈ V₀) →
        ∃ w ∈ V₀, w ≠ 0 ∧ w ∈ W := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro V₀ hV₀ hdim hinv
        by_cases hs0 : step V₀ = ⊥
        · obtain ⟨w, hw, hwnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₀
          refine ⟨w, hw, hwnz, fun v hv => ?_⟩
          have hmem : (v.val - 1) *ᵥ w ∈ step V₀ :=
            Submodule.subset_span ⟨v.val - 1, Submodule.subset_span ⟨v, hv, rfl⟩, w, hw, rfl⟩
          rw [hs0, Submodule.mem_bot, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmem
          exact hmem
        · have hle : step V₀ ≤ V₀ := hstep_le V₀ hinv
          have hlt : step V₀ < V₀ := by
            refine lt_of_le_of_ne hle fun heq => ?_
            -- Same Nakayama on a finite basis of `V₀`!
            let m := Module.finrank Qbar V₀
            let bV := Module.finBasis Qbar V₀
            have hindV : ∀ k : ℕ, k ≤ m →
                ∀ w ∈ V₀, ∃ c : Fin m → A,
                  (∀ j : Fin m, j.1 < k → c j = 0) ∧
                  w = ∑ j : Fin m, (c j).1 *ᵥ (bV j).1 := by
              intro k
              induction k with
              | zero =>
                intro _ w hw
                refine ⟨fun j => algebraMap Qbar A (bV.repr ⟨w, hw⟩ j), fun j hj => by omega, ?_⟩
                have h1 := congrArg Subtype.val (bV.sum_repr ⟨w, hw⟩).symm
                simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h1
                convert h1 using 1
                exact Finset.sum_congr rfl fun j _ => by
                  simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
              | succ k ihk =>
                intro hk w hw
                let jk : Fin m := ⟨k, hk⟩
                have hJexp : ∀ z ∈ step V₀, ∃ d : Fin m → A,
                    (∀ j : Fin m, j.1 < k → d j = 0) ∧ (∀ j, d j ∈ J) ∧
                    z = ∑ j : Fin m, (d j).1 *ᵥ (bV j).1 := by
                  intro z hz
                  refine Submodule.span_induction
                    (p := fun z _ => ∃ d : Fin m → A, (∀ j : Fin m, j.1 < k → d j = 0) ∧
                      (∀ j, d j ∈ J) ∧ z = ∑ j : Fin m, (d j).1 *ᵥ (bV j).1) ?_
                    ⟨0, fun _ _ => rfl, fun _ => J.zero_mem, by simp⟩
                    (fun _ _ _ _ ⟨d₁, h1a, h1b, h1c⟩ ⟨d₂, h2a, h2b, h2c⟩ =>
                      ⟨d₁ + d₂, fun j hj => by simp [h1a j hj, h2a j hj],
                        fun j => J.add_mem (h1b j) (h2b j),
                        by simp [h1c, h2c, Matrix.add_mulVec, Finset.sum_add_distrib]⟩)
                    (fun r _ _ ⟨d, ha, hb, hc⟩ =>
                      ⟨fun j => algebraMap Qbar A r * d j,
                        fun j hj => by simp [ha j hj],
                        fun j => J.mul_mem_left _ (hb j), by
                          rw [hc, Finset.smul_sum]
                          exact Finset.sum_congr rfl fun j _ => by
                            change r • _ = ((algebraMap Qbar A r).1 * (d j).1) *ᵥ _
                            simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]⟩) hz
                  rintro _ ⟨x, hx, u₀, hu₀, rfl⟩
                  obtain ⟨c, hca, hcb⟩ := ihk (by omega) u₀ hu₀
                  let xA : A := ⟨x, hI₀_le_A hx⟩
                  refine ⟨fun j => xA * c j, fun j hj => by simp [hca j hj],
                    fun j => hI₀_mul x hx (c j).1 (c j).2, ?_⟩
                  rw [hcb, Matrix.mulVec_sum]
                  exact Finset.sum_congr rfl fun j _ => Matrix.mulVec_mulVec _ _ _
                obtain ⟨d, hda, hdb, hdc⟩ := hJexp (bV jk).1 (heq.symm ▸ (bV jk).2)
                obtain ⟨uA, huA⟩ : IsUnit (1 - d jk) := hJ_unit (d jk) (hdb jk)
                have hek : (bV jk).1 =
                    ∑ j ∈ Finset.univ.erase jk, (↑uA⁻¹ * d j : A).1 *ᵥ (bV j).1 := by
                  have h1 : (1 - (d jk).1) *ᵥ (bV jk).1 =
                      ∑ j ∈ Finset.univ.erase jk, (d j).1 *ᵥ (bV j).1 := by
                    have hsp := (Finset.add_sum_erase Finset.univ
                      (fun j => (d j).1 *ᵥ (bV j).1) (Finset.mem_univ jk)).symm
                    rw [← hdc] at hsp
                    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
                    exact (eq_sub_of_add_eq' hsp.symm).symm
                  have h2 := congrArg ((↑uA⁻¹ : A).1 *ᵥ ·) h1
                  have hinv : (↑uA⁻¹ : A).1 * (1 - (d jk).1) = 1 :=
                    congrArg Subtype.val (huA ▸ Units.inv_mul uA)
                  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_sum] at h2
                  rw [h2]
                  exact Finset.sum_congr rfl fun j _ => Matrix.mulVec_mulVec _ _ _
                obtain ⟨c, hca, hcb⟩ := ihk (by omega) w hw
                refine ⟨fun j => if j = jk then 0 else c j + c jk * ↑uA⁻¹ * d j, ?_, ?_⟩
                · intro j hj
                  by_cases hjjk : j = jk
                  · simp [hjjk]
                  · have hlt : j.1 < k := by
                      have : j.1 ≠ k := fun h => hjjk (Fin.ext h); omega
                    simp [hjjk, hca j hlt, hda j hlt]
                · rw [hcb, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk), hek,
                    Matrix.mulVec_sum]
                  conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk)]
                  simp only [↓reduceIte, ZeroMemClass.coe_zero, Matrix.zero_mulVec, zero_add,
                    ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j hj => ?_
                  rw [if_neg (Finset.mem_erase.mp hj).1]
                  change (c jk).1 *ᵥ (((↑uA⁻¹ : A).1 * (d j).1) *ᵥ (bV j).1) +
                      (c j).1 *ᵥ (bV j).1 =
                    ((c j).1 + (c jk).1 * (↑uA⁻¹ : A).1 * (d j).1) *ᵥ (bV j).1
                  rw [Matrix.add_mulVec, add_comm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            obtain ⟨w₀, hw₀, hw₀nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₀
            obtain ⟨c, hca, hcb⟩ := hindV m le_rfl w₀ hw₀
            have hall0 : ∀ j : Fin m, c j = 0 := fun j => hca j j.2
            simp [hall0] at hcb
            exact hw₀nz hcb
          have hinv' : ∀ v ∈ U.points Qbar, ∀ w ∈ step V₀, v.val *ᵥ w ∈ step V₀ := by
            intro v hv w hw
            have : (v.val - 1) *ᵥ w ∈ step V₀ :=
              Submodule.subset_span ⟨v.val - 1, Submodule.subset_span ⟨v, hv, rfl⟩,
                w, hle hw, rfl⟩
            have hadd := (step V₀).add_mem this hw
            rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel] at hadd
          have hlt_dim : Module.finrank Qbar (step V₀) < d := by
            rw [← hdim]; exact Submodule.finrank_lt_finrank_of_lt hlt
          obtain ⟨w, hw, hwnz, hwW⟩ := ihd _ hlt_dim (step V₀) hs0 rfl hinv'
          exact ⟨w, hle hw, hwnz, hwW⟩
    obtain ⟨w, _, hwnz, hwW⟩ := hiter (Module.finrank Qbar (⊤ : Submodule Qbar (Fin 8 → Qbar)))
      ⊤ top_ne_bot rfl (fun _ _ _ _ => Submodule.mem_top)
    intro hW0
    exact hwnz ((Submodule.mem_bot Qbar).mp (hW0 ▸ hwW))
  -- `W` is `SO(E_8)(Qbar)`-invariant (by normality of `U`), hence `P(W) = Qbar^8` by
  -- irreducibility!
  have hWinv_std : ∀ h : Matrix (Fin 8) (Fin 8) Qbar, IsStdSO h →
      ∀ w ∈ W, e8PInvMat Qbar *ᵥ (h *ᵥ (e8PField Qbar *ᵥ w)) ∈ W := by
    intro h hh w hw v hv
    let M : Matrix (Fin 8) (Fin 8) Qbar := e8PInvMat Qbar * h * e8PField Qbar
    have hMSO : IsE8SO M := by
      rw [isE8SO_iff_conj_isStdSO (2 : Qbar)⁻¹ (two_mul_inv_two Qbar)]
      have : e8PMat Qbar (2 : Qbar)⁻¹ * M * e8PInvMat Qbar = h := by
        simp only [M, e8PField, ← mul_assoc, e8PMat_mul_inv (2 : Qbar)⁻¹ (two_mul_inv_two Qbar),
          one_mul]
        rw [mul_assoc, e8PMat_mul_inv (2 : Qbar)⁻¹ (two_mul_inv_two Qbar), mul_one]
      rwa [this]
    obtain ⟨g, hg⟩ := mkGL_of_isE8SO hMSO
    have hgG : g ∈ soE8Q.points Qbar := (mem_soE8Q_points_iff_field g).mpr (hg ▸ hMSO)
    have hconj : g⁻¹ * v * g ∈ U.points Qbar := by
      simpa using hnorm g⁻¹ ((soE8Q.points Qbar).inv_mem hgG) v hv
    have hfix := hw (g⁻¹ * v * g) hconj
    have h1 : g.val *ᵥ (((g⁻¹).val * v.val * g.val) *ᵥ w) = g.val *ᵥ w :=
      congrArg (g.val *ᵥ ·) hfix
    have h2 : g.val *ᵥ (((g⁻¹).val * v.val * g.val) *ᵥ w) = v.val *ᵥ (g.val *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Units.mul_inv g, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    have hg_app : g.val *ᵥ w = e8PInvMat Qbar *ᵥ (h *ᵥ (e8PField Qbar *ᵥ w)) := by
      rw [hg]; dsimp only [M]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h2, hg_app] at h1
    exact h1
  -- Irreducibility of `Qbar^8` under `SO_8(Qbar)`: `W = ⊤`!
  obtain ⟨w₀, hw₀, hw₀nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  let y₀ : Fin 8 → Qbar := e8PField Qbar *ᵥ w₀
  have hy₀nz : y₀ ≠ 0 := fun h0 => hw₀nz (by
    have h1 : e8PInvMat Qbar *ᵥ y₀ = 0 := by rw [h0, Matrix.mulVec_zero]
    dsimp only [y₀, e8PField] at h1
    rw [Matrix.mulVec_mulVec, e8PInvMat_mul (2 : Qbar)⁻¹ (two_mul_inv_two Qbar),
      Matrix.one_mulVec] at h1
    exact h1)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hy₀nz
  -- Pick two distinct indices `b, c` different from `a`.
  obtain ⟨b, c, hab, hac, hbc⟩ : ∃ b c : Fin 8, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    by_cases h0 : a = 0
    · exact ⟨1, 2, by rw [h0]; exact Fin.ne_of_val_ne (by omega),
        by rw [h0]; exact Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
    · by_cases h1 : a = 1
      · exact ⟨0, 2, by rw [h1]; exact Fin.ne_of_val_ne (by omega),
          by rw [h1]; exact Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
      · exact ⟨0, 1, h0, h1, Fin.ne_of_val_ne (by omega)⟩
  let WS : Submodule Qbar (Fin 8 → Qbar) :=
    { carrier := {y | e8PInvMat Qbar *ᵥ y ∈ W}
      add_mem' := fun {x y} hx hy => by
        change e8PInvMat Qbar *ᵥ (x + y) ∈ W; rw [Matrix.mulVec_add]; exact W.add_mem hx hy
      zero_mem' := by change e8PInvMat Qbar *ᵥ 0 ∈ W; rw [Matrix.mulVec_zero]; exact W.zero_mem
      smul_mem' := fun r {x} hx => by
        change e8PInvMat Qbar *ᵥ (r • x) ∈ W; rw [Matrix.mulVec_smul]; exact W.smul_mem r hx }
  have hWS_inv : ∀ h : Matrix (Fin 8) (Fin 8) Qbar, IsStdSO h → ∀ y ∈ WS, h *ᵥ y ∈ WS := by
    intro h hh y hy
    have h1 := hWinv_std h hh (e8PInvMat Qbar *ᵥ y) hy
    change e8PInvMat Qbar *ᵥ (h *ᵥ (e8PMat Qbar (2 : Qbar)⁻¹ *ᵥ (e8PInvMat Qbar *ᵥ y))) ∈ W at h1
    rw [Matrix.mulVec_mulVec y, e8PMat_mul_inv (2 : Qbar)⁻¹ (two_mul_inv_two Qbar),
      Matrix.one_mulVec] at h1
    exact h1
  have hy₀WS : y₀ ∈ WS := by
    change e8PInvMat Qbar *ᵥ (e8PField Qbar *ᵥ w₀) ∈ W
    rwa [e8PField, Matrix.mulVec_mulVec, e8PInvMat_mul (2 : Qbar)⁻¹ (two_mul_inv_two Qbar),
      Matrix.one_mulVec]
  let y₁ : Fin 8 → Qbar := (2 : Qbar)⁻¹ • (y₀ - signFlipMat Qbar a b *ᵥ y₀)
  have hy₁WS : y₁ ∈ WS :=
    WS.smul_mem _ (WS.sub_mem hy₀WS (hWS_inv _ (isStdSO_signFlipMat hab) y₀ hy₀WS))
  let y₂ : Fin 8 → Qbar := (2 : Qbar)⁻¹ • (y₁ - signFlipMat Qbar a c *ᵥ y₁)
  have hy₂WS : y₂ ∈ WS :=
    WS.smul_mem _ (WS.sub_mem hy₁WS (hWS_inv _ (isStdSO_signFlipMat hac) y₁ hy₁WS))
  have hy₂_eq : y₂ = y₀ a • Pi.single a 1 := by
    ext i
    simp only [y₂, y₁, signFlipMat, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Pi.single_apply]
    by_cases hia : i = a
    · subst hia; simp only [true_or, ↓reduceIte, mul_one]
      have h2 : (2 : Qbar) * (2 : Qbar)⁻¹ = 1 := two_mul_inv_two Qbar
      linear_combination (y₀ i * (1 + (2 : Qbar)⁻¹)) * h2
    · by_cases hib : i = b
      · subst hib; simp [hia, hbc]
      · by_cases hic : i = c
        · subst hic; simp [hia, hib]
        · simp [hia, hib, hic]
  have hea : (Pi.single a 1 : Fin 8 → Qbar) ∈ WS := by
    have := WS.smul_mem (y₀ a)⁻¹ hy₂WS
    rwa [hy₂_eq, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  have hall_e : ∀ j : Fin 8, (Pi.single j 1 : Fin 8 → Qbar) ∈ WS := by
    intro j
    by_cases hja : j = a
    · exact hja ▸ hea
    · have hrot := hWS_inv _ (isStdSO_planeRotMat (Ne.symm hja)) _ hea
      have heq : planeRotMat Qbar a j *ᵥ Pi.single a (1 : Qbar) = Pi.single j 1 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_boole, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, planeRotMat, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij; simp [hja, Ne.symm hja]
        · by_cases hia : i = a <;> simp [hia, hij, Ne.symm hja]
      rwa [heq] at hrot
  have hWtop : ∀ x : Fin 8 → Qbar, x ∈ W := by
    intro x
    have hy : e8PField Qbar *ᵥ x ∈ WS := by
      have hsum : e8PField Qbar *ᵥ x =
          ∑ j : Fin 8, (e8PField Qbar *ᵥ x) j • Pi.single j (1 : Qbar) := by
        ext i; simp [Pi.single_apply]
      rw [hsum]
      exact WS.sum_mem fun j _ => WS.smul_mem _ (hall_e j)
    change e8PInvMat Qbar *ᵥ (e8PField Qbar *ᵥ x) ∈ W at hy
    rwa [e8PField, Matrix.mulVec_mulVec, e8PInvMat_mul (2 : Qbar)⁻¹ (two_mul_inv_two Qbar),
      Matrix.one_mulVec] at hy
  ext i j
  have hi := congrFun (hWtop (Pi.single j 1) u hu) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hi

lemma isNonAbelianQ_soE8Q : IsNonAbelianQ soE8Q := by
  let Qbar := AlgebraicClosure ℚ
  let M₁ : Matrix (Fin 8) (Fin 8) Qbar :=
    e8PInvMat Qbar * planeRotMat Qbar 0 1 * e8PField Qbar
  let M₂ : Matrix (Fin 8) (Fin 8) Qbar :=
    e8PInvMat Qbar * planeRotMat Qbar 1 2 * e8PField Qbar
  have h1 : IsE8SO M₁ := by
    rw [isE8SO_iff_conj_isStdSO (2 : Qbar)⁻¹ (two_mul_inv_two Qbar)]
    have : e8PMat Qbar (2 : Qbar)⁻¹ * M₁ * e8PInvMat Qbar = planeRotMat Qbar 0 1 := by
      simp only [M₁, e8PField, ← mul_assoc, e8PMat_mul_inv (2 : Qbar)⁻¹ (two_mul_inv_two Qbar),
        one_mul]
      rw [mul_assoc, e8PMat_mul_inv (2 : Qbar)⁻¹ (two_mul_inv_two Qbar), mul_one]
    rw [this]; exact isStdSO_planeRotMat (Fin.ne_of_val_ne (by omega))
  have h2 : IsE8SO M₂ := by
    rw [isE8SO_iff_conj_isStdSO (2 : Qbar)⁻¹ (two_mul_inv_two Qbar)]
    have : e8PMat Qbar (2 : Qbar)⁻¹ * M₂ * e8PInvMat Qbar = planeRotMat Qbar 1 2 := by
      simp only [M₂, e8PField, ← mul_assoc, e8PMat_mul_inv (2 : Qbar)⁻¹ (two_mul_inv_two Qbar),
        one_mul]
      rw [mul_assoc, e8PMat_mul_inv (2 : Qbar)⁻¹ (two_mul_inv_two Qbar), mul_one]
    rw [this]; exact isStdSO_planeRotMat (Fin.ne_of_val_ne (by omega))
  obtain ⟨g₁, hg₁⟩ := mkGL_of_isE8SO h1
  obtain ⟨g₂, hg₂⟩ := mkGL_of_isE8SO h2
  refine ⟨⟨g₁, (mem_soE8Q_points_iff_field g₁).mpr (hg₁ ▸ h1)⟩,
    ⟨g₂, (mem_soE8Q_points_iff_field g₂).mpr (hg₂ ▸ h2)⟩, fun hcomm => ?_⟩
  have hmat : M₁ * M₂ = M₂ * M₁ := by
    have := congrArg (fun x : soE8Q.points Qbar => x.1.val) hcomm
    simpa [hg₁, hg₂] using this
  have hrot : planeRotMat Qbar 0 1 * planeRotMat Qbar 1 2 =
      planeRotMat Qbar 1 2 * planeRotMat Qbar 0 1 := by
    have hconj : ∀ A B : Matrix (Fin 8) (Fin 8) Qbar,
        e8PField Qbar * ((e8PInvMat Qbar * A * e8PField Qbar) *
          (e8PInvMat Qbar * B * e8PField Qbar)) * e8PInvMat Qbar = A * B := by
      intro A B
      have hPI := e8PMat_mul_inv (2 : Qbar)⁻¹ (two_mul_inv_two Qbar)
      change e8PMat Qbar (2 : Qbar)⁻¹ * _ * e8PInvMat Qbar = A * B
      simp only [e8PField, mul_assoc]
      simp only [← mul_assoc (e8PMat Qbar (2 : Qbar)⁻¹) (e8PInvMat Qbar), hPI, one_mul, mul_one]
    have := congrArg (fun X => e8PField Qbar * X * e8PInvMat Qbar) hmat
    simpa only [M₁, M₂, hconj] using this
  have h02 := congrFun (congrFun hrot 0) 2
  simp [Matrix.mul_apply, Fin.sum_univ_eight, planeRotMat] at h02

lemma compactSpace_soE8Z_real : CompactSpace (soE8Z.points ℝ) := by
  let eop : Matrix (Fin 8) (Fin 8) ℝ × (Matrix (Fin 8) (Fin 8) ℝ)ᵐᵒᵖ ≃ₜ
      Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ :=
    (Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm
  let emb : Matrix.GeneralLinearGroup (Fin 8) ℝ →
      Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ :=
    fun g => eop (Units.embedProduct (Matrix (Fin 8) (Fin 8) ℝ) g)
  have hind : Topology.IsInducing emb :=
    eop.isInducing.comp Units.isInducing_embedProduct
  let S : Set (Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ) :=
    {p | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 ∧ IsStdSO (e8PField ℝ * p.1 * e8PInvMat ℝ)}
  have himg : emb '' (soE8Z.points ℝ : Set (Matrix.GeneralLinearGroup (Fin 8) ℝ)) = S := by
    ext ⟨A, B⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, heq⟩
      have hso : IsStdSO (e8PField ℝ * g.val * e8PInvMat ℝ) :=
        (isE8SO_iff_conj_isStdSO (2 : ℝ)⁻¹ (two_mul_inv_two ℝ) g.val).mp
          ((mem_soE8Z_points_iff_field g).mp hg)
      have hA : g.val = A := congrArg Prod.fst heq
      have hB : (↑g⁻¹ : Matrix (Fin 8) (Fin 8) ℝ) = B := congrArg Prod.snd heq
      exact ⟨hA ▸ hB ▸ Units.mul_inv g, hA ▸ hB ▸ Units.inv_mul g, hA ▸ hso⟩
    · rintro ⟨h1, h2, hso⟩
      let g : Matrix.GeneralLinearGroup (Fin 8) ℝ := ⟨A, B, h1, h2⟩
      have hg : g ∈ soE8Z.points ℝ := (mem_soE8Z_points_iff_field g).mpr
        ((isE8SO_iff_conj_isStdSO (2 : ℝ)⁻¹ (two_mul_inv_two ℝ) A).mpr hso)
      exact ⟨g, hg, rfl⟩
  have hclosed : IsClosed S := by
    have hc1 : IsClosed {p : Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ |
        p.1 * p.2 = 1} :=
      isClosed_eq (continuous_fst.matrix_mul continuous_snd) continuous_const
    have hc2 : IsClosed {p : Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ |
        p.2 * p.1 = 1} :=
      isClosed_eq (continuous_snd.matrix_mul continuous_fst) continuous_const
    have hcf : Continuous (fun p : Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ =>
        e8PField ℝ * p.1 * e8PInvMat ℝ) :=
      (continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const
    have hc3 : IsClosed {p : Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ |
        (e8PField ℝ * p.1 * e8PInvMat ℝ).transpose * (e8PField ℝ * p.1 * e8PInvMat ℝ) = 1} :=
      isClosed_eq (hcf.matrix_transpose.matrix_mul hcf) continuous_const
    have hc4 : IsClosed {p : Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ |
        (e8PField ℝ * p.1 * e8PInvMat ℝ).det = 1} :=
      isClosed_eq hcf.matrix_det continuous_const
    exact hc1.inter (hc2.inter (hc3.inter hc4))
  -- Every `h` with `IsStdSO h` has `|h i j| ≤ 1`, hence `A = P⁻¹ h P` and `B = P⁻¹ hᵀ P` are
  -- bounded.
  let Bnd : ℝ := ∑ k : Fin 8, ∑ l : Fin 8, |e8PInvMat ℝ k l| + 1
  let Bnd2 : ℝ := ∑ k : Fin 8, ∑ l : Fin 8, |e8PField ℝ k l| + 1
  let M : ℝ := Bnd * Bnd2
  let boxM : Set (Matrix (Fin 8) (Fin 8) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-M) M
  have hboxCompact : IsCompact (boxM ×ˢ boxM) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hbound_orth : ∀ h : Matrix (Fin 8) (Fin 8) ℝ, h.transpose * h = 1 →
      e8PInvMat ℝ * h * e8PField ℝ ∈ boxM := by
    intro h hh i _ j _
    have hentry : ∀ k l : Fin 8, |h k l| ≤ 1 := by
      intro k l
      have hll : ∑ r : Fin 8, h r l ^ 2 = 1 := by
        have := congrFun (congrFun hh l) l
        simpa [Matrix.mul_apply, sq] using this
      have hle : h k l ^ 2 ≤ 1 := by
        rw [← hll]
        exact Finset.single_le_sum (f :=
          fun r : Fin 8 => h r l ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ k)
      exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hle)
    change (e8PInvMat ℝ * h * e8PField ℝ) i j ∈ Set.Icc (-M) M
    rw [Set.mem_Icc, ← abs_le]
    simp only [Matrix.mul_apply]
    calc
      |∑ l, (∑ k, e8PInvMat ℝ i k * h k l) * e8PField ℝ l j|
        ≤ ∑ l, |(∑ k, e8PInvMat ℝ i k * h k l)| * |e8PField ℝ l j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l _ => by rw [abs_mul])
      _ ≤ ∑ l, Bnd * |e8PField ℝ l j| := by
          refine Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc
            |∑ k, e8PInvMat ℝ i k * h k l|
              ≤ ∑ k, |e8PInvMat ℝ i k| * |h k l| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun k _ => by rw [abs_mul])
            _ ≤ ∑ k, |e8PInvMat ℝ i k| :=
                Finset.sum_le_sum fun k _ =>
                  mul_le_of_le_one_right (abs_nonneg _) (hentry k l)
            _ ≤ ∑ a : Fin 8, ∑ k : Fin 8, |e8PInvMat ℝ a k| :=
                Finset.single_le_sum (f := fun a : Fin 8 => ∑ b : Fin 8, |e8PInvMat ℝ a b|)
                  (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            _ ≤ Bnd := by simp [Bnd]
      _ = Bnd * ∑ l, |e8PField ℝ l j| := (Finset.mul_sum _ _ _).symm
      _ ≤ Bnd * Bnd2 := by
          refine mul_le_mul_of_nonneg_left ?_
            (by positivity)
          calc
            ∑ l, |e8PField ℝ l j| ≤ ∑ l : Fin 8, ∑ b : Fin 8, |e8PField ℝ l b| :=
              Finset.sum_le_sum fun l _ =>
                Finset.single_le_sum (f := fun b : Fin 8 => |e8PField ℝ l b|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
            _ ≤ Bnd2 := by simp [Bnd2]
  have hsub : S ⊆ boxM ×ˢ boxM := by
    rintro ⟨A, B⟩ ⟨hAB, _, hso⟩
    let h := e8PField ℝ * A * e8PInvMat ℝ
    have hA : A = e8PInvMat ℝ * h * e8PField ℝ := by
      simp only [h, e8PField, ← mul_assoc, e8PInvMat_mul (2 : ℝ)⁻¹ (two_mul_inv_two ℝ), one_mul]
      rw [mul_assoc, e8PInvMat_mul (2 : ℝ)⁻¹ (two_mul_inv_two ℝ), mul_one]
    have hB : B = e8PInvMat ℝ * h.transpose * e8PField ℝ := by
      have hmul : A * (e8PInvMat ℝ * h.transpose * e8PField ℝ) = 1 := by
        rw [hA]
        have hPI := e8PMat_mul_inv (2 : ℝ)⁻¹ (two_mul_inv_two ℝ)
        have hIP := e8PInvMat_mul (2 : ℝ)⁻¹ (two_mul_inv_two ℝ)
        have hht : h * h.transpose = 1 := isStdSO_mul_transpose hso
        calc
          e8PInvMat ℝ * h * e8PField ℝ * (e8PInvMat ℝ * h.transpose * e8PField ℝ) =
            e8PInvMat ℝ * (h * ((e8PField ℝ * e8PInvMat ℝ) * h.transpose)) * e8PField ℝ := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [e8PField, hPI, one_mul, hht, mul_one, hIP]
      calc B = B * (A * (e8PInvMat ℝ * h.transpose * e8PField ℝ)) := by rw [hmul, mul_one]
        _ = (B * A) * (e8PInvMat ℝ * h.transpose * e8PField ℝ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [mul_eq_one_comm.mp hAB, one_mul]
    have hht : h.transpose.transpose * h.transpose = 1 := by
      rw [Matrix.transpose_transpose]; exact isStdSO_mul_transpose hso
    exact ⟨hA ▸ hbound_orth h hso.1, hB ▸ hbound_orth h.transpose hht⟩
  have hScomp : IsCompact S := hboxCompact.of_isClosed_subset hclosed hsub
  have hGcomp : IsCompact (soE8Z.points ℝ : Set (Matrix.GeneralLinearGroup (Fin 8) ℝ)) :=
    hind.isCompact_iff.mpr (himg ▸ hScomp)
  exact isCompact_iff_compactSpace.mp hGcomp

lemma compactSpace_soE8Z_mod_center :
    CompactSpace (soE8Z.points ℝ ⧸ Subgroup.center (soE8Z.points ℝ)) := by
  have _ : CompactSpace (soE8Z.points ℝ) := compactSpace_soE8Z_real
  exact Quotient.compactSpace

/-! ### Section 4: The maximal Q-torus T = P⁻¹ (SO₂⁴) P of SO(E8)_ℚ -/

def rotBlock {R : Type*} [CommRing R] (a b : Fin 4 → R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j =>
    if i.1 / 2 = j.1 / 2 then
      let m : Fin 4 := ⟨i.1 / 2, by omega⟩
      if i.1 % 2 = 0 ∧ j.1 % 2 = 0 then a m
      else if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then -b m
      else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then b m
      else a m
    else 0

lemma rotBlock_one (R : Type*) [CommRing R] : rotBlock (fun _ => (1 : R)) (fun _ => 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotBlock]

lemma rotBlock_mul {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ : Fin 4 → R) :
    rotBlock a₁ b₁ * rotBlock a₂ b₂ =
      rotBlock (fun m => a₁ m * a₂ m - b₁ m * b₂ m) (fun m => a₁ m * b₂ m + b₁ m * a₂ m) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;> simp [rotBlock] <;> ring

lemma rotBlock_transpose {R : Type*} [CommRing R] (a b : Fin 4 → R) :
    (rotBlock a b).transpose = rotBlock a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotBlock]

lemma rotBlock_det {R : Type*} [CommRing R] (a b : Fin 4 → R)
    (hc : ∀ m : Fin 4, a m ^ 2 + b m ^ 2 = 1) :
    (rotBlock a b).det = 1 := by
  -- Block upper-triangular via `2 × 2` blocks of determinant `a m ^ 2 + b m ^ 2 = 1`.
  let e : Fin 8 ≃ Fin 2 × Fin 4 :=
    { toFun := fun i => (⟨i.1 % 2, by omega⟩, ⟨i.1 / 2, by omega⟩)
      invFun := fun p => ⟨2 * p.2.1 + p.1.1, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun ⟨r, m⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
  let blk : Fin 4 → Matrix (Fin 2) (Fin 2) R := fun m => !![a m, -b m; b m, a m]
  have hblk : Matrix.reindex e e (rotBlock a b) = Matrix.blockDiagonal blk := by
    ext ⟨r₁, m₁⟩ ⟨r₂, m₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
      Matrix.blockDiagonal_apply, rotBlock, Matrix.of_apply, blk]
    have hq10 : (2 * m₁.1) / 2 = m₁.1 := by omega
    have hq11 : (2 * m₁.1 + 1) / 2 = m₁.1 := by omega
    have hq20 : (2 * m₂.1) / 2 = m₂.1 := by omega
    have hq21 : (2 * m₂.1 + 1) / 2 = m₂.1 := by omega
    have hr10 : (2 * m₁.1) % 2 = 0 := by omega
    have hr11 : (2 * m₁.1 + 1) % 2 = 1 := by omega
    have hr20 : (2 * m₂.1) % 2 = 0 := by omega
    have hr21 : (2 * m₂.1 + 1) % 2 = 1 := by omega
    by_cases hm : m₁ = m₂
    · subst hm
      fin_cases r₁ <;> fin_cases r₂ <;> simp [hq10, hq11, hr10, hr11]
    · have hval : m₁.1 ≠ m₂.1 := fun hv => hm (Fin.ext hv)
      fin_cases r₁ <;> fin_cases r₂ <;> simp [hm, hval, hq10, hq11, hq20, hq21]
  rw [← Matrix.det_reindex_self e (rotBlock a b), hblk, Matrix.det_blockDiagonal]
  refine Finset.prod_eq_one fun m _ => ?_
  simp only [blk, Matrix.det_fin_two_of]
  linear_combination hc m

lemma isStdSO_rotBlock {R : Type*} [CommRing R] {a b : Fin 4 → R}
    (hc : ∀ m : Fin 4, a m ^ 2 + b m ^ 2 = 1) :
    IsStdSO (rotBlock a b) := by
  refine ⟨?_, rotBlock_det a b hc⟩
  rw [rotBlock_transpose, rotBlock_mul, ← rotBlock_one R]
  congr 1
  · ext m; simp only [Pi.neg_apply]; linear_combination hc m
  · ext m; simp only [Pi.neg_apply]; ring

/-- Defining polynomial generators of `T = P⁻¹ (SO₂⁴) P` in `MvPolynomial (GLVar 8) ℚ`. -/
noncomputable def torusGenSet : Set (MvPolynomial (GLVar 8) ℚ) :=
  let Xmat : Matrix (Fin 8) (Fin 8) (MvPolynomial (GLVar 8) ℚ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))
  let Y : Matrix (Fin 8) (Fin 8) (MvPolynomial (GLVar 8) ℚ) :=
    (e8PField ℚ).map MvPolynomial.C * Xmat * (e8PInvMat ℚ).map MvPolynomial.C
  let a : Fin 4 → MvPolynomial (GLVar 8) ℚ := fun m => Y ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩
  let b : Fin 4 → MvPolynomial (GLVar 8) ℚ :=
    fun m => Y ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩
  {glDetRel 8 ℚ, MvPolynomial.X (Sum.inr ()) - 1} ∪
    {f | ∃ i j : Fin 8, f = Y i j - (rotBlock a b) i j} ∪
    {f | ∃ m : Fin 4, f = a m ^ 2 + b m ^ 2 - 1}

noncomputable def torusIdeal : Ideal (MvPolynomial (GLVar 8) ℚ) :=
  Ideal.span torusGenSet

lemma mem_torus_iff {R : Type} [CommRing R] [Algebra ℚ R]
    (g : Matrix.GeneralLinearGroup (Fin 8) R) :
    (∀ f ∈ torusIdeal, MvPolynomial.aeval (glEval g) f = 0) ↔
      ∃ a b : Fin 4 → R, (∀ m, a m ^ 2 + b m ^ 2 = 1) ∧
        g.val = e8PInvMat R * rotBlock a b * e8PMat R (algebraMap ℚ R (2 : ℚ)⁻¹) := by
  let halfR : R := algebraMap ℚ R (2 : ℚ)⁻¹
  have hhalf : 2 * halfR = 1 := by
    change 2 * algebraMap ℚ R (2 : ℚ)⁻¹ = 1
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, two_mul_inv_two ℚ, map_one]
  let Xmat : Matrix (Fin 8) (Fin 8) (MvPolynomial (GLVar 8) ℚ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))
  let Y : Matrix (Fin 8) (Fin 8) (MvPolynomial (GLVar 8) ℚ) :=
    (e8PField ℚ).map MvPolynomial.C * Xmat * (e8PInvMat ℚ).map MvPolynomial.C
  have hYev : Y.map (MvPolynomial.aeval (glEval g)).toRingHom =
      e8PMat R halfR * g.val * e8PInvMat R := by
    have hP : ((e8PField ℚ).map MvPolynomial.C).map (MvPolynomial.aeval (glEval g)).toRingHom =
        e8PMat R halfR := by
      ext i j; simp [e8PField, e8PMat, halfR]
    have hPI : ((e8PInvMat ℚ).map MvPolynomial.C).map (MvPolynomial.aeval (glEval g)).toRingHom =
        e8PInvMat R := by
      ext i j; simp [e8PInvMat]
    have hX : Xmat.map (MvPolynomial.aeval (glEval g)).toRingHom = g.val := by
      ext i j; simp [Xmat, glEval]
    simp only [Y, Matrix.map_mul, hP, hPI, hX]
  refine ⟨fun hg => ?_, fun ⟨a, b, hc, hgeq⟩ => ?_⟩
  · let YR := e8PMat R halfR * g.val * e8PInvMat R
    let a : Fin 4 → R := fun m => YR ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩
    let b : Fin 4 → R := fun m => YR ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩
    have hyij : ∀ i j, MvPolynomial.aeval (glEval g) (Y i j) = YR i j := fun i j =>
      congrFun (congrFun hYev i) j
    have hc : ∀ m : Fin 4, a m ^ 2 + b m ^ 2 = 1 := by
      intro m
      have hmem : Y ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩ ^ 2 +
          Y ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩ ^ 2 - 1 ∈ torusIdeal :=
        Ideal.subset_span (Or.inr ⟨m, rfl⟩)
      have h0 := hg _ hmem
      simp only [map_sub, map_add, map_pow, map_one, hyij] at h0
      exact sub_eq_zero.mp h0
    have hYeq : YR = rotBlock a b := by
      ext i j
      have hmem : Y i j - (rotBlock
          (fun m => Y ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩)
          (fun m => Y ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩)) i j ∈ torusIdeal :=
        Ideal.subset_span (Or.inl (Or.inr ⟨i, j, rfl⟩))
      have h0 := hg _ hmem
      rw [map_sub, hyij] at h0
      have hrb : MvPolynomial.aeval (glEval g)
          ((rotBlock (fun m => Y ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩)
            (fun m => Y ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩)) i j) =
          rotBlock a b i j := by
        simp only [rotBlock, Matrix.of_apply]
        split_ifs <;> simp [hyij, a, b]
      rw [hrb] at h0
      exact sub_eq_zero.mp h0
    refine ⟨a, b, hc, ?_⟩
    rw [← hYeq]
    simp only [YR, ← mul_assoc, e8PInvMat_mul halfR hhalf, one_mul]
    rw [mul_assoc, e8PInvMat_mul halfR hhalf, mul_one]
  · have hYR : e8PMat R halfR * g.val * e8PInvMat R = rotBlock a b := by
      rw [hgeq]
      simp only [← mul_assoc, e8PMat_mul_inv halfR hhalf, one_mul]
      rw [mul_assoc, e8PMat_mul_inv halfR hhalf, mul_one]
    have hyij : ∀ i j, MvPolynomial.aeval (glEval g) (Y i j) = rotBlock a b i j := fun i j =>
      (congrFun (congrFun hYev i) j).trans (congrFun (congrFun hYR i) j)
    have ha_eq : ∀ m : Fin 4,
        rotBlock a b ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩ = a m := by
      intro m; fin_cases m <;> simp [rotBlock]
    have hb_eq : ∀ m : Fin 4,
        rotBlock a b ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩ = b m := by
      intro m; fin_cases m <;> simp [rotBlock]
    have hdet1 : g.det = 1 := by
      ext
      change g.val.det = 1
      rw [hgeq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        e8PInvMat_mul halfR hhalf, Matrix.det_one, one_mul]
      exact rotBlock_det a b hc
    intro f hf
    refine Submodule.span_induction
      (p := fun f _ => MvPolynomial.aeval (glEval g) f = 0) ?_ (map_zero _)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hf
    rintro _ (((rfl | rfl) | ⟨i, j, rfl⟩) | ⟨m, rfl⟩)
    · exact glDetRel_aeval_zero g
    · simp [glEval, hdet1]
    · rw [map_sub, hyij]
      have hrb : MvPolynomial.aeval (glEval g)
          ((rotBlock (fun m => Y ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩)
            (fun m => Y ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩)) i j) =
          rotBlock a b i j := by
        have hma : ∀ m : Fin 4,
            MvPolynomial.aeval (glEval g) (Y ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩) = a m :=
          fun m => by rw [hyij]; exact ha_eq m
        have hmb : ∀ m : Fin 4,
            MvPolynomial.aeval (glEval g) (Y ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩) = b m :=
          fun m => by rw [hyij]; exact hb_eq m
        unfold rotBlock
        simp only [Matrix.of_apply]
        by_cases hq : i.1 / 2 = j.1 / 2
        · simp only [hq, ↓reduceIte]
          rcases (show i.1 % 2 = 0 ∨ i.1 % 2 = 1 by omega) with hi0 | hi1
          · rcases (show j.1 % 2 = 0 ∨ j.1 % 2 = 1 by omega) with hj0 | hj1
            · simp only [hi0, hj0, and_self, ↓reduceIte]; exact hma ⟨j.1 / 2, by omega⟩
            · simp [hi0, hj1, hmb ⟨j.1 / 2, by omega⟩]
          · rcases (show j.1 % 2 = 0 ∨ j.1 % 2 = 1 by omega) with hj0 | hj1
            · simp only [hi1, hj0, one_ne_zero, false_and, and_self, ↓reduceIte]
              exact hmb ⟨j.1 / 2, by omega⟩
            · simp only [hi1, hj1, one_ne_zero, false_and, ↓reduceIte]
              exact hma ⟨j.1 / 2, by omega⟩
        · simp [hq]
      rw [hrb, sub_self]
    · rw [map_sub, map_add, map_pow, map_pow, map_one]
      have h1 : MvPolynomial.aeval (glEval g) (Y ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩) =
          a m := by rw [hyij]; exact ha_eq m
      have h2 : MvPolynomial.aeval (glEval g) (Y ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩) =
          b m := by rw [hyij]; exact hb_eq m
      rw [h1, h2, hc m, sub_self]

noncomputable def torusQ : AffineGroupSubschemeGL 8 ℚ where
  ideal := torusIdeal
  det_rel_mem := Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  one_mem := fun R _ _ => (mem_torus_iff 1).mpr ⟨fun _ => 1, fun _ => 0, fun _ => by ring, by
    rw [rotBlock_one, mul_one,
      e8PInvMat_mul (algebraMap ℚ R (2 : ℚ)⁻¹) (by
        rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, two_mul_inv_two ℚ, map_one])]
    rfl⟩
  mul_mem := fun R _ _ g h hg hh => by
    obtain ⟨a₁, b₁, hc₁, hg₁⟩ := (mem_torus_iff g).mp hg
    obtain ⟨a₂, b₂, hc₂, hg₂⟩ := (mem_torus_iff h).mp hh
    have hhalf : 2 * algebraMap ℚ R (2 : ℚ)⁻¹ = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, two_mul_inv_two ℚ, map_one]
    refine (mem_torus_iff (g * h)).mpr
      ⟨fun m => a₁ m * a₂ m - b₁ m * b₂ m, fun m => a₁ m * b₂ m + b₁ m * a₂ m,
        fun m => by
          calc (a₁ m * a₂ m - b₁ m * b₂ m) ^ 2 + (a₁ m * b₂ m + b₁ m * a₂ m) ^ 2 =
              (a₁ m ^ 2 + b₁ m ^ 2) * (a₂ m ^ 2 + b₂ m ^ 2) := by ring
            _ = 1 := by rw [hc₁ m, hc₂ m, mul_one],
        by
          change g.val * h.val = _
          rw [hg₁, hg₂, ← rotBlock_mul]
          simp only [mul_assoc]
          congr 2
          rw [← mul_assoc (e8PMat R _), e8PMat_mul_inv _ hhalf, one_mul]⟩
  inv_mem := fun R _ _ g hg => by
    obtain ⟨a, b, hc, hgeq⟩ := (mem_torus_iff g).mp hg
    have hhalf : 2 * algebraMap ℚ R (2 : ℚ)⁻¹ = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, two_mul_inv_two ℚ, map_one]
    refine (mem_torus_iff g⁻¹).mpr ⟨a, -b, fun m => by simp [hc m], ?_⟩
    have hmul : g.val * (e8PInvMat R * rotBlock a (-b) *
        e8PMat R (algebraMap ℚ R (2 : ℚ)⁻¹)) = 1 := by
      rw [hgeq, ← rotBlock_transpose]
      have hso := (isStdSO_rotBlock hc).1
      rw [mul_eq_one_comm] at hso
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (e8PMat R _), e8PMat_mul_inv _ hhalf, Matrix.one_mul,
        ← Matrix.mul_assoc (rotBlock a b), hso, Matrix.one_mul, e8PInvMat_mul _ hhalf]
    let ginvR := e8PInvMat R * rotBlock a (-b) * e8PMat R (algebraMap ℚ R (2 : ℚ)⁻¹)
    have hmul' : g.val * ginvR = 1 := hmul
    calc (g⁻¹).val = (g⁻¹).val * (g.val * ginvR) := by rw [hmul', Matrix.mul_one]
      _ = ((g⁻¹).val * g.val) * ginvR := by rw [Matrix.mul_assoc]
      _ = ginvR := by rw [Units.inv_mul g, Matrix.one_mul]

/-- Explicit `i ∈ AlgebraicClosure ℚ` with `i ^ 2 = -1`. -/
lemma exists_sq_eq_neg_one_qbar : ∃ I : AlgebraicClosure ℚ, I ^ 2 = -1 := by
  let p : Polynomial (AlgebraicClosure ℚ) := Polynomial.X ^ 2 + 1
  have hdeg : p.degree ≠ 0 := by
    change (Polynomial.X ^ 2 + Polynomial.C (1 : AlgebraicClosure ℚ)).degree ≠ 0
    rw [Polynomial.degree_X_pow_add_C two_pos 1]
    norm_num
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_root p hdeg
  rw [Polynomial.IsRoot.def] at hI
  simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hI
  exact ⟨I, eq_neg_of_add_eq_zero_left hI⟩

/-- Explicit group-scheme isomorphism `𝔾_m^4 ≃* T_R` for any `AlgebraicClosure ℚ`-algebra `R`. -/
noncomputable def torusEquiv (I : AlgebraicClosure ℚ) (hI : I ^ 2 = -1)
    (R : Type) [CommRing R] [Algebra ℚ R] [Algebra (AlgebraicClosure ℚ) R]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) R] :
    (Fin 4 → Rˣ) ≃* torusQ.points R := by
  let half : R := algebraMap ℚ R (2 : ℚ)⁻¹
  let iR : R := algebraMap (AlgebraicClosure ℚ) R I
  have hhalf : 2 * half = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, two_mul_inv_two ℚ, map_one]
  have hiR : iR ^ 2 = -1 := by
    change (algebraMap (AlgebraicClosure ℚ) R I) ^ 2 = -1
    rw [← map_pow, hI, map_neg, map_one]
  let aOf : (Fin 4 → Rˣ) → Fin 4 → R := fun u m => half * ((u m : R) + (↑(u m)⁻¹ : R))
  let bOf : (Fin 4 → Rˣ) → Fin 4 → R := fun u m => -iR * half * ((u m : R) - (↑(u m)⁻¹ : R))
  have hcircle : ∀ u m, aOf u m ^ 2 + bOf u m ^ 2 = 1 := by
    intro u m
    have hu : (u m : R) * (↑(u m)⁻¹ : R) = 1 := Units.mul_inv (u m)
    have h4 : 4 * half ^ 2 = 1 := by linear_combination (2 * half + 1) * hhalf
    dsimp only [aOf, bOf]
    calc
      (half * ((u m : R) + ↑(u m)⁻¹)) ^ 2 + (-iR * half * ((u m : R) - ↑(u m)⁻¹)) ^ 2 =
        half ^ 2 * (((u m : R) + ↑(u m)⁻¹) ^ 2 + iR ^ 2 * ((u m : R) - ↑(u m)⁻¹) ^ 2) := by ring
      _ = half ^ 2 * (4 * ((u m : R) * ↑(u m)⁻¹)) := by rw [hiR]; ring
      _ = 1 := by rw [hu]; linear_combination h4
  let matOf : (Fin 4 → Rˣ) → Matrix (Fin 8) (Fin 8) R := fun u =>
    e8PInvMat R * rotBlock (aOf u) (bOf u) * e8PMat R half
  have hmat_mul : ∀ u v, matOf (u * v) = matOf u * matOf v := by
    intro u v
    have ha : ∀ m, aOf (u * v) m = aOf u m * aOf v m - bOf u m * bOf v m := by
      intro m
      dsimp only [aOf, bOf, Pi.mul_apply]
      rw [mul_inv_rev, Units.val_mul, Units.val_mul]
      calc
        half * ((u m : R) * v m + ↑(v m)⁻¹ * ↑(u m)⁻¹) =
          half * (2 * half) * ((u m : R) * v m + ↑(v m)⁻¹ * ↑(u m)⁻¹) := by
            rw [hhalf, mul_one]
        _ = half * ((u m : R) + ↑(u m)⁻¹) * (half * ((v m : R) + ↑(v m)⁻¹)) -
            (-1) * half * ((u m : R) - ↑(u m)⁻¹) * (half * ((v m : R) - ↑(v m)⁻¹)) := by ring
        _ = _ := by
          have : (-iR * half * ((u m : R) - ↑(u m)⁻¹)) *
              (-iR * half * ((v m : R) - ↑(v m)⁻¹)) =
              iR ^ 2 * half * ((u m : R) - ↑(u m)⁻¹) * (half * ((v m : R) - ↑(v m)⁻¹)) := by ring
          rw [this, hiR]
    have hb : ∀ m, bOf (u * v) m = aOf u m * bOf v m + bOf u m * aOf v m := by
      intro m
      dsimp only [aOf, bOf, Pi.mul_apply]
      rw [mul_inv_rev, Units.val_mul, Units.val_mul]
      calc
        -iR * half * ((u m : R) * v m - ↑(v m)⁻¹ * ↑(u m)⁻¹) =
          -iR * half * (2 * half) * ((u m : R) * v m - ↑(v m)⁻¹ * ↑(u m)⁻¹) := by
            rw [hhalf, mul_one]
        _ = _ := by ring
    simp only [matOf]
    rw [show aOf (u * v) = fun m => aOf u m * aOf v m - bOf u m * bOf v m from funext ha,
      show bOf (u * v) = fun m => aOf u m * bOf v m + bOf u m * aOf v m from funext hb,
      ← rotBlock_mul]
    simp only [mul_assoc]
    congr 2
    rw [← mul_assoc (e8PMat R half), e8PMat_mul_inv half hhalf, one_mul]
  have hmat_one : matOf 1 = 1 := by
    have ha : aOf 1 = fun _ => 1 := funext fun m => by
      change half * ((1 : R) + 1) = 1; linear_combination hhalf
    have hb : bOf 1 = fun _ => 0 := funext fun m => by simp [bOf]
    simp only [matOf, ha, hb, rotBlock_one, mul_one, e8PInvMat_mul half hhalf]
  let glOf : (Fin 4 → Rˣ) → Matrix.GeneralLinearGroup (Fin 8) R := fun u =>
    { val := matOf u
      inv := matOf u⁻¹
      val_inv := by rw [← hmat_mul, mul_inv_cancel, hmat_one]
      inv_val := by rw [← hmat_mul, inv_mul_cancel, hmat_one] }
  let toF : (Fin 4 → Rˣ) → torusQ.points R := fun u =>
    ⟨glOf u, (mem_torus_iff (glOf u)).mpr ⟨aOf u, bOf u, hcircle u, rfl⟩⟩
  let invF : torusQ.points R → (Fin 4 → Rˣ) := fun g m =>
    let YR := e8PMat R half * g.1.val * e8PInvMat R
    let am := YR ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩
    let bm := YR ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩
    { val := am + iR * bm
      inv := am - iR * bm
      val_inv := by
        obtain ⟨a, b, hc, hgeq⟩ := (mem_torus_iff g.1).mp g.2
        have hY : YR = rotBlock a b := by
          simp only [YR, hgeq, half, ← mul_assoc, e8PMat_mul_inv half hhalf, one_mul]
          rw [mul_assoc, e8PMat_mul_inv half hhalf, mul_one]
        have ham : am = a m := by
          change YR _ _ = a m; rw [hY]; fin_cases m <;> simp [rotBlock]
        have hbm : bm = b m := by
          change YR _ _ = b m; rw [hY]; fin_cases m <;> simp [rotBlock]
        calc (am + iR * bm) * (am - iR * bm) = am ^ 2 - iR ^ 2 * bm ^ 2 := by ring
          _ = a m ^ 2 + b m ^ 2 := by rw [hiR, ham, hbm]; ring
          _ = 1 := hc m
      inv_val := by
        obtain ⟨a, b, hc, hgeq⟩ := (mem_torus_iff g.1).mp g.2
        have hY : YR = rotBlock a b := by
          simp only [YR, hgeq, half, ← mul_assoc, e8PMat_mul_inv half hhalf, one_mul]
          rw [mul_assoc, e8PMat_mul_inv half hhalf, mul_one]
        have ham : am = a m := by
          change YR _ _ = a m; rw [hY]; fin_cases m <;> simp [rotBlock]
        have hbm : bm = b m := by
          change YR _ _ = b m; rw [hY]; fin_cases m <;> simp [rotBlock]
        calc (am - iR * bm) * (am + iR * bm) = am ^ 2 - iR ^ 2 * bm ^ 2 := by ring
          _ = a m ^ 2 + b m ^ 2 := by rw [hiR, ham, hbm]; ring
          _ = 1 := hc m }
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun u => by
        ext m
        have hY : e8PMat R half * (toF u).1.val * e8PInvMat R = rotBlock (aOf u) (bOf u) := by
          change e8PMat R half * matOf u * e8PInvMat R = _
          simp only [matOf, ← mul_assoc, e8PMat_mul_inv half hhalf, one_mul]
          rw [mul_assoc, e8PMat_mul_inv half hhalf, mul_one]
        have ham : (e8PMat R half * (toF u).1.val * e8PInvMat R)
            ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩ = aOf u m := by
          rw [hY]; fin_cases m <;> simp [rotBlock]
        have hbm : (e8PMat R half * (toF u).1.val * e8PInvMat R)
            ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩ = bOf u m := by
          rw [hY]; fin_cases m <;> simp [rotBlock]
        change (e8PMat R half * (toF u).1.val * e8PInvMat R) _ _ +
          iR * (e8PMat R half * (toF u).1.val * e8PInvMat R) _ _ = (u m : R)
        rw [ham, hbm]
        dsimp only [aOf, bOf]
        calc
          half * ((u m : R) + ↑(u m)⁻¹) + iR * (-iR * half * ((u m : R) - ↑(u m)⁻¹)) =
            half * ((u m : R) + ↑(u m)⁻¹) - iR ^ 2 * half * ((u m : R) - ↑(u m)⁻¹) := by ring
          _ = (2 * half) * (u m : R) := by rw [hiR]; ring
          _ = (u m : R) := by rw [hhalf, one_mul]
      right_inv := fun g => by
        obtain ⟨a, b, _, hgeq⟩ := (mem_torus_iff g.1).mp g.2
        have hY : e8PMat R half * g.1.val * e8PInvMat R = rotBlock a b := by
          simp only [hgeq, half, ← mul_assoc, e8PMat_mul_inv half hhalf, one_mul]
          rw [mul_assoc, e8PMat_mul_inv half hhalf, mul_one]
        have ha' : aOf (invF g) = a := funext fun m => by
          have ham : (e8PMat R half * g.1.val * e8PInvMat R)
              ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩ = a m := by
            rw [hY]; fin_cases m <;> simp [rotBlock]
          have hbm : (e8PMat R half * g.1.val * e8PInvMat R)
              ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩ = b m := by
            rw [hY]; fin_cases m <;> simp [rotBlock]
          change half * ((_ + iR * _) + (_ - iR * _)) = a m
          rw [ham, hbm]
          linear_combination a m * hhalf
        have hb' : bOf (invF g) = b := funext fun m => by
          have ham : (e8PMat R half * g.1.val * e8PInvMat R)
              ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩ = a m := by
            rw [hY]; fin_cases m <;> simp [rotBlock]
          have hbm : (e8PMat R half * g.1.val * e8PInvMat R)
              ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩ = b m := by
            rw [hY]; fin_cases m <;> simp [rotBlock]
          change -iR * half * ((_ + iR * _) - (_ - iR * _)) = b m
          rw [ham, hbm]
          calc -iR * half * ((a m + iR * b m) - (a m - iR * b m)) =
              -iR ^ 2 * (2 * half) * b m := by ring
            _ = b m := by rw [hiR, hhalf]; ring
        ext i j
        change (matOf (invF g)) i j = g.1.val i j
        simp only [matOf, ha', hb', hgeq, half]
      map_mul' := fun u v => by
        ext i j
        exact congrFun (congrFun (hmat_mul u v) i) j }

lemma torusEquiv_natural (I : AlgebraicClosure ℚ) (hI : I ^ 2 = -1)
    (R R' : Type) [CommRing R] [Algebra ℚ R] [Algebra (AlgebraicClosure ℚ) R]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) R] [CommRing R'] [Algebra ℚ R']
    [Algebra (AlgebraicClosure ℚ) R'] [IsScalarTower ℚ (AlgebraicClosure ℚ) R']
    (σ : R →ₐ[AlgebraicClosure ℚ] R') (u : Fin 4 → Rˣ) :
    (torusEquiv I hI R' (fun m => Units.map σ.toRingHom.toMonoidHom (u m))).val =
      Matrix.GeneralLinearGroup.map σ.toRingHom (torusEquiv I hI R u).val := by
  have hσQ : ∀ q : ℚ, σ (algebraMap ℚ R q) = algebraMap ℚ R' q := fun q => by
    rw [IsScalarTower.algebraMap_apply ℚ (AlgebraicClosure ℚ) R, σ.commutes,
      ← IsScalarTower.algebraMap_apply ℚ (AlgebraicClosure ℚ) R']
  have hσZ : ∀ z : ℤ, σ (algebraMap ℤ R z) = algebraMap ℤ R' z := fun z => map_intCast σ z
  have hσI : σ (algebraMap (AlgebraicClosure ℚ) R I) = algebraMap (AlgebraicClosure ℚ) R' I :=
    σ.commutes I
  have huinv : ∀ m, (↑(Units.map σ.toRingHom.toMonoidHom (u m))⁻¹ : R') = σ (↑(u m)⁻¹ : R) := by
    intro m; rw [← map_inv (Units.map σ.toRingHom.toMonoidHom)]; rfl
  ext i j
  change (torusEquiv I hI R' _).1.val i j = σ ((torusEquiv I hI R u).1.val i j)
  simp only [torusEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  have hPI : (e8PInvMat R).map σ = e8PInvMat R' := by
    ext a b; simp [e8PInvMat]
  have hP : (e8PMat R (algebraMap ℚ R (2 : ℚ)⁻¹)).map σ =
      e8PMat R' (algebraMap ℚ R' (2 : ℚ)⁻¹) := by
    ext a b
    change σ (algebraMap ℚ R (2 : ℚ)⁻¹ * (e8TwoPInt a b : R)) =
      algebraMap ℚ R' (2 : ℚ)⁻¹ * (e8TwoPInt a b : R')
    rw [map_mul, hσQ, map_intCast]
  have hRB : ∀ (a b : Fin 4 → R),
      (rotBlock a b).map σ = rotBlock (σ ∘ a) (σ ∘ b) := by
    intro a b; ext r s; simp only [Matrix.map_apply, rotBlock, Matrix.of_apply]
    split_ifs <;> simp
  have hmm : ∀ A B : Matrix (Fin 8) (Fin 8) R, (A * B).map σ = A.map σ * B.map σ :=
    fun A B => by ext a b; simp [Matrix.mul_apply]
  let aR : Fin 4 → R := fun m => algebraMap ℚ R (2 : ℚ)⁻¹ * ((u m : R) + ↑(u m)⁻¹)
  let bR : Fin 4 → R := fun m =>
    -algebraMap (AlgebraicClosure ℚ) R I * algebraMap ℚ R (2 : ℚ)⁻¹ * ((u m : R) - ↑(u m)⁻¹)
  have hmap : (e8PInvMat R * rotBlock aR bR * e8PMat R (algebraMap ℚ R (2 : ℚ)⁻¹)).map σ =
      e8PInvMat R' * rotBlock (σ ∘ aR) (σ ∘ bR) * e8PMat R' (algebraMap ℚ R' (2 : ℚ)⁻¹) := by
    rw [hmm, hmm, hPI, hP, hRB]
  have hmat := congrFun (congrFun hmap i) j
  simp only [Matrix.map_apply] at hmat
  refine Eq.trans ?_ hmat.symm
  have ha_eq : (fun m => algebraMap ℚ R' (2 : ℚ)⁻¹ *
      ((Units.map σ.toRingHom.toMonoidHom (u m) : R') +
        ↑(Units.map σ.toRingHom.toMonoidHom (u m))⁻¹)) = σ ∘ aR := by
    ext m; change _ = σ (aR m); simp only [aR, map_mul, map_add, hσQ, huinv]; rfl
  have hb_eq : (fun m => -algebraMap (AlgebraicClosure ℚ) R' I * algebraMap ℚ R' (2 : ℚ)⁻¹ *
      ((Units.map σ.toRingHom.toMonoidHom (u m) : R') -
        ↑(Units.map σ.toRingHom.toMonoidHom (u m))⁻¹)) = σ ∘ bR := by
    ext m; change _ = σ (bR m); simp only [bR, map_mul, map_neg, map_sub, hσQ, hσI, huinv]; rfl
  rw [← ha_eq, ← hb_eq]

/-- Any Laurent polynomial in `r` variables over an infinite field vanishing on `(Kˣ)^r` is `0`. -/
lemma laurent_vanish_zero {K : Type} [Field K] [Infinite K] (r : ℕ)
    (P : MvPolynomial (Fin r) K)
    (hvan : ∀ u : Fin r → Kˣ, MvPolynomial.eval (fun i => (u i : K)) P = 0) :
    P = 0 := by
  have hmul : (∏ i : Fin r, MvPolynomial.X i) * P = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_zero, map_mul, map_prod]
    by_cases h0 : ∃ i, x i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · push Not at h0
      let u : Fin r → Kˣ := fun i => Units.mk0 (x i) (h0 i)
      have hx : x = fun i => (u i : K) := funext fun _ => rfl
      rw [hx, hvan u, mul_zero]
  have hprod_nz : (∏ i : Fin r, MvPolynomial.X (R := K) i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
  exact (mul_eq_zero.mp hmul).resolve_left hprod_nz

/-- Centralizer of `T(Qbar)` inside `SO_8(Qbar)` is `T(Qbar)`. -/
lemma stdSO_mem_rotBlock_of_comm {K : Type*} [Field K] [CharZero K]
    (I : K) (hI : I ^ 2 = -1)
    {h : Matrix (Fin 8) (Fin 8) K} (hh : IsStdSO h)
    (hcomm : ∀ a b : Fin 4 → K, (∀ m, a m ^ 2 + b m ^ 2 = 1) →
      h * rotBlock a b = rotBlock a b * h) :
    ∃ a b : Fin 4 → K, (∀ m, a m ^ 2 + b m ^ 2 = 1) ∧ h = rotBlock a b := by
  -- Step 1: commute with sign flips `a m = -1, b m = 0` on a single block `m`, `a = 1` elsewhere
  -- to kill all off-block entries!
  have hoff : ∀ i j : Fin 8, i.1 / 2 ≠ j.1 / 2 → h i j = 0 := by
    intro i j hij
    let m₀ : Fin 4 := ⟨j.1 / 2, by omega⟩
    let a : Fin 4 → K := fun m => if m = m₀ then -1 else 1
    let b : Fin 4 → K := fun _ => 0
    have hc : ∀ m, a m ^ 2 + b m ^ 2 = 1 := fun m => by dsimp [a, b]; split_ifs <;> ring
    have hdiag : rotBlock a b = Matrix.diagonal (fun k : Fin 8 =>
        if k.1 / 2 = j.1 / 2 then (-1 : K) else 1) := by
      ext r s
      simp only [rotBlock, Matrix.of_apply, Matrix.diagonal_apply, a, b, m₀]
      have hfin : (⟨r.1 / 2, by omega⟩ : Fin 4) = ⟨j.1 / 2, by omega⟩ ↔ r.1 / 2 = j.1 / 2 :=
        ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      by_cases hrs : r = s
      · subst hrs
        rcases (show r.1 % 2 = 0 ∨ r.1 % 2 = 1 by omega) with hr | hr <;> simp [hr, hfin]
      · have hval : r.1 ≠ s.1 := fun hv => hrs (Fin.ext hv)
        have hnot : ¬ (r.1 / 2 = s.1 / 2 ∧ r.1 % 2 = s.1 % 2) := by omega
        by_cases hd : r.1 / 2 = s.1 / 2
        · rcases (show (r.1 % 2 = 0 ∧ s.1 % 2 = 1) ∨ (r.1 % 2 = 1 ∧ s.1 % 2 = 0) by omega) with
            ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> simp [hrs, hd, hr, hs]
        · simp [hrs, hd]
    have heq := congrFun (congrFun (hcomm a b hc) i) j
    rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul] at heq
    simp only [hij, ↓reduceIte, mul_neg, mul_one, one_mul] at heq
    exact (mul_eq_zero.mp (show (2 : K) * h i j = 0 by linear_combination -heq)).resolve_left
      two_ne_zero
  -- Step 2: on each `2 × 2` block `m`, commute with the `90°` rotation in block `m`.
  let a : Fin 4 → K := fun m => h ⟨2 * m.1, by omega⟩ ⟨2 * m.1, by omega⟩
  let b : Fin 4 → K := fun m => h ⟨2 * m.1 + 1, by omega⟩ ⟨2 * m.1, by omega⟩
  have hblk : h = rotBlock a b := by
    have h1 : ∀ m : Fin 4,
        let i0 : Fin 8 := ⟨2 * m.1, by omega⟩
        let i1 : Fin 8 := ⟨2 * m.1 + 1, by omega⟩
        h i1 i1 = h i0 i0 ∧ h i0 i1 = -h i1 i0 := by
      intro m i0 i1
      let a' : Fin 4 → K := fun r => if r = m then 0 else 1
      let b' : Fin 4 → K := fun r => if r = m then 1 else 0
      have hc' : ∀ r, a' r ^ 2 + b' r ^ 2 = 1 := fun r => by dsimp [a', b']; split_ifs <;> ring
      have hrb_col0 : ∀ k : Fin 8, rotBlock a' b' k i0 = if k = i1 then 1 else 0 := fun k => by
        fin_cases m <;> fin_cases k <;> simp [rotBlock, a', b', i0, i1]
      have hrb_row0 : ∀ k : Fin 8, rotBlock a' b' i0 k = if k = i1 then -1 else 0 := fun k => by
        fin_cases m <;> fin_cases k <;> simp [rotBlock, a', b', i0, i1]
      have hrb_row1 : ∀ k : Fin 8, rotBlock a' b' i1 k = if k = i0 then 1 else 0 := fun k => by
        fin_cases m <;> fin_cases k <;> simp [rotBlock, a', b', i0, i1]
      have he1 := congrFun (congrFun (hcomm a' b' hc') i1) i0
      have he2 := congrFun (congrFun (hcomm a' b' hc') i0) i0
      simp only [Matrix.mul_apply, hrb_col0, hrb_row0, hrb_row1,
        mul_ite, ite_mul, mul_one, one_mul, neg_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at he1 he2
      exact ⟨he1, he2⟩
    ext i j
    by_cases hij : i.1 / 2 = j.1 / 2
    · let m : Fin 4 := ⟨i.1 / 2, by omega⟩
      obtain ⟨h11, h01⟩ := h1 m
      have hi01 : i = ⟨2 * m.1, by omega⟩ ∨ i = ⟨2 * m.1 + 1, by omega⟩ := by
        rcases (show i.1 % 2 = 0 ∨ i.1 % 2 = 1 by omega) with h0 | h1
        · exact Or.inl (Fin.ext (by dsimp [m]; omega))
        · exact Or.inr (Fin.ext (by dsimp [m]; omega))
      have hj01 : j = ⟨2 * m.1, by omega⟩ ∨ j = ⟨2 * m.1 + 1, by omega⟩ := by
        rcases (show j.1 % 2 = 0 ∨ j.1 % 2 = 1 by omega) with h0 | h1
        · exact Or.inl (Fin.ext (by dsimp [m]; omega))
        · exact Or.inr (Fin.ext (by dsimp [m]; omega))
      have hcase : ∀ (k : Fin 4) (u v : Fin 8),
          h ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ =
            h ⟨2 * k.1, by omega⟩ ⟨2 * k.1, by omega⟩ →
          h ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ =
            -h ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩ →
          (u = ⟨2 * k.1, by omega⟩ ∨ u = ⟨2 * k.1 + 1, by omega⟩) →
          (v = ⟨2 * k.1, by omega⟩ ∨ v = ⟨2 * k.1 + 1, by omega⟩) →
          h u v = rotBlock a b u v := by
        rintro k u v hk11 hk01 (rfl | rfl) (rfl | rfl)
        · fin_cases k <;> simp [rotBlock, a]
        · rw [hk01]; fin_cases k <;> simp [rotBlock, b]
        · fin_cases k <;> simp [rotBlock, b]
        · rw [hk11]; fin_cases k <;> simp [rotBlock, a]
      exact hcase m i j h11 h01 hi01 hj01
    · rw [hoff i j hij]; simp [rotBlock, hij]
  have _ := hI
  refine ⟨a, b, fun m => ?_, hblk⟩
  have horth := hh.1
  rw [hblk, rotBlock_transpose, rotBlock_mul] at horth
  have hm := congrFun (congrFun horth ⟨2 * m.1, by omega⟩) ⟨2 * m.1, by omega⟩
  fin_cases m <;> simpa [rotBlock, sq] using hm

lemma isMaximalTorusQ_torusQ : IsMaximalTorusQ torusQ soE8Q := by
  obtain ⟨I, hI⟩ := exists_sq_eq_neg_one_qbar
  have hsub : soE8Q.ideal ≤ torusQ.ideal := by
    intro f hf
    -- Pull back `f` to `T(L)` for the universal Laurent ring `L = (AlgebraicClosure
    -- ℚ)[t_0^{±1},...,t_3^{±1}]`!
    let A := MvPolynomial (GLVar 8) (AlgebraicClosure ℚ) ⧸ torusQ.baseChangeIdeal (AlgebraicClosure
      ℚ)
    let mkA : MvPolynomial (GLVar 8) (AlgebraicClosure ℚ) →ₐ[(AlgebraicClosure ℚ)] A :=
      Ideal.Quotient.mkₐ (AlgebraicClosure ℚ) (torusQ.baseChangeIdeal (AlgebraicClosure ℚ))
    -- Construct the universal point `gA ∈ torusQ.points A`.
    let Xmat : Matrix (Fin 8) (Fin 8) A :=
      Matrix.of fun i j => mkA (MvPolynomial.X (Sum.inl (i, j)))
    have hdetA : Xmat.det * mkA (MvPolynomial.X (Sum.inr ())) = 1 := by
      have hmem : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (glDetRel 8 ℚ) ∈
          torusQ.baseChangeIdeal (AlgebraicClosure ℚ) := Ideal.mem_map_of_mem _ torusQ.det_rel_mem
      have h0 : mkA (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (glDetRel 8 ℚ)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      have hmap : ((Matrix.of fun i j : Fin 8 => MvPolynomial.X (R := ℚ) (Sum.inl (i, j))).map
          (mkA.toRingHom.comp (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))))) = Xmat := by
        ext i j; simp [Xmat]
      simp only [glDetRel, map_sub, map_mul, map_one, MvPolynomial.map_X] at h0
      have hd : mkA (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
          (Matrix.of fun i j : Fin 8 => MvPolynomial.X (R := ℚ) (Sum.inl (i, j))).det) =
          Xmat.det := by
        change (mkA.toRingHom.comp (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)))) _ = _
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
      rw [hd] at h0
      exact sub_eq_zero.mp h0
    have hdetA' : mkA (MvPolynomial.X (Sum.inr ())) * Xmat.det = 1 := by rw [mul_comm]; exact hdetA
    let gA : Matrix.GeneralLinearGroup (Fin 8) A := Matrix.GeneralLinearGroup.mk' Xmat
      ⟨mkA (MvPolynomial.X (Sum.inr ())), hdetA', hdetA⟩
    have hglEval : glEval gA = fun v => mkA (MvPolynomial.X v) := by
      ext (⟨i, j⟩ | ⟨⟩)
      · rfl
      · change (↑gA.det⁻¹ : A) = mkA (MvPolynomial.X (Sum.inr ()))
        have h1 : (gA.det : A) * mkA (MvPolynomial.X (Sum.inr ())) = 1 := by
          rw [Matrix.GeneralLinearGroup.val_det_apply]; exact hdetA
        have h2 : (↑gA.det⁻¹ : A) * (gA.det : A) = 1 := Units.inv_mul gA.det
        calc (↑gA.det⁻¹ : A) =
          (↑gA.det⁻¹ : A) * ((gA.det : A) * mkA (MvPolynomial.X (Sum.inr ()))) := by
              rw [h1, mul_one]
          _ = mkA (MvPolynomial.X (Sum.inr ())) := by rw [← mul_assoc, h2, one_mul]
    have hgA_mem : gA ∈ torusQ.points A := by
      intro p hp
      have hcomp : MvPolynomial.aeval (glEval gA) p =
          mkA (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) p) := by
        rw [hglEval, ← MvPolynomial.aeval_map_algebraMap (AlgebraicClosure ℚ)]
        have : MvPolynomial.aeval (fun v => mkA (MvPolynomial.X v)) = mkA := by
          apply MvPolynomial.algHom_ext; intro v; simp
        exact AlgHom.congr_fun this _
      rw [hcomp]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
    -- Lift `uA := (torusEquiv I hI A).symm ⟨gA, hgA_mem⟩` to the Laurent localization `L`!
    let uA : Fin 4 → Aˣ := (torusEquiv I hI A).symm ⟨gA, hgA_mem⟩
    let prodX : MvPolynomial (Fin 4) (AlgebraicClosure ℚ) := ∏ m : Fin 4, MvPolynomial.X m
    let L := Localization.Away prodX
    have huL_unit : ∀ m : Fin 4, IsUnit (algebraMap (MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) L
        (MvPolynomial.X m)) := by
      intro m
      have hprod_u : IsUnit (algebraMap (MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) L prodX) :=
        IsLocalization.Away.algebraMap_isUnit prodX
      have hdvd : MvPolynomial.X m ∣ prodX :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ m)
      exact isUnit_of_dvd_unit (map_dvd _ hdvd) hprod_u
    let uL : Fin 4 → Lˣ := fun m => (huL_unit m).unit
    let φ0 : MvPolynomial (Fin 4) (AlgebraicClosure ℚ) →ₐ[(AlgebraicClosure ℚ)] A :=
      MvPolynomial.aeval fun m => (uA m : A)
    have hφ0_unit : IsUnit (φ0 prodX) := by
      simp only [prodX, map_prod, φ0, MvPolynomial.aeval_X]
      exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun m _ => (uA
        m).isUnit
    let φRing : L →+* A := IsLocalization.Away.lift prodX hφ0_unit
    let φ : L →ₐ[(AlgebraicClosure ℚ)] A :=
      { φRing with
        commutes' := fun c => by
          change φRing (algebraMap (MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) L (MvPolynomial.C c))
            =
            algebraMap (AlgebraicClosure ℚ) A c
          rw [IsLocalization.Away.lift_eq]
          simp [φ0] }
    have hφ_u : (fun m => Units.map φ.toRingHom.toMonoidHom (uL m)) = uA := by
      ext m
      change φRing (algebraMap _ L (MvPolynomial.X m)) = (uA m : A)
      rw [IsLocalization.Away.lift_eq]; simp [φ0]
    have hgA_eq : gA = Matrix.GeneralLinearGroup.map φ.toRingHom (torusEquiv I hI L uL).1 := by
      have hnat := torusEquiv_natural I hI L A φ uL
      rw [hφ_u, MulEquiv.apply_symm_apply] at hnat
      exact hnat
    -- Show `aeval (glEval (torusEquiv L uL)) f = 0` in `L` by evaluating at all `c : Fin 4 →
    -- (AlgebraicClosure ℚ)ˣ`!
    have hL0 : MvPolynomial.aeval (glEval (torusEquiv I hI L uL).1) f = 0 := by
      obtain ⟨⟨P, ⟨_, ⟨k, rfl⟩⟩⟩, hP⟩ :=
        IsLocalization.surj (Submonoid.powers prodX)
          (MvPolynomial.aeval (glEval (torusEquiv I hI L uL).1) f)
      dsimp only at hP
      have hP0 : P = 0 := laurent_vanish_zero 4 P fun c => by
        let ev0 : MvPolynomial (Fin 4) (AlgebraicClosure ℚ) →ₐ[(AlgebraicClosure ℚ)]
          (AlgebraicClosure ℚ) :=
          MvPolynomial.aeval fun m => (c m : (AlgebraicClosure ℚ))
        have hev0_u : IsUnit (ev0 prodX) := by
          simp only [prodX, map_prod, ev0, MvPolynomial.aeval_X]
          exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun m _ => (c
            m).isUnit
        let evL : L →ₐ[(AlgebraicClosure ℚ)] (AlgebraicClosure ℚ) :=
          { IsLocalization.Away.lift prodX hev0_u with
            commutes' := fun q => by
              change IsLocalization.Away.lift prodX hev0_u
                (algebraMap (MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) L (MvPolynomial.C q)) = q
              rw [IsLocalization.Away.lift_eq]; simp [ev0] }
        have hev_u : (fun m => Units.map evL.toRingHom.toMonoidHom (uL m)) = c := by
          ext m
          change IsLocalization.Away.lift prodX hev0_u (algebraMap _ L (MvPolynomial.X m)) = _
          rw [IsLocalization.Away.lift_eq]; simp [ev0]
        have hgc : Matrix.GeneralLinearGroup.map evL.toRingHom (torusEquiv I hI L uL).1 =
            (torusEquiv I hI (AlgebraicClosure ℚ) c).1 := by
          rw [← torusEquiv_natural I hI L (AlgebraicClosure ℚ) evL uL, hev_u]
        have hevP : MvPolynomial.eval (fun m => (c m : (AlgebraicClosure ℚ))) P =
            evL (algebraMap (MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) L P) := by
          change _ = IsLocalization.Away.lift prodX hev0_u _
          rw [IsLocalization.Away.lift_eq]; simp [ev0]
        have hevf : evL (MvPolynomial.aeval (glEval (torusEquiv I hI L uL).1) f) =
            MvPolynomial.aeval (glEval (torusEquiv I hI (AlgebraicClosure ℚ) c).1) f := by
          rw [← hgc]
          have hcomp : evL.toRingHom.comp
              (MvPolynomial.aeval (R := ℚ) (glEval (torusEquiv I hI L uL).1)).toRingHom =
              (MvPolynomial.aeval (R := ℚ) (glEval
                (Matrix.GeneralLinearGroup.map evL.toRingHom (torusEquiv I hI L uL).1))).toRingHom
                  := by
            apply MvPolynomial.ringHom_ext
            · intro q
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.aeval_C]
              rw [IsScalarTower.algebraMap_apply ℚ (AlgebraicClosure ℚ) L, evL.commutes]
              rfl
            · rintro (⟨i, j⟩ | ⟨⟩)
              · simp [glEval, Matrix.GeneralLinearGroup.map]
              · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                  MvPolynomial.aeval_X, glEval]
                have hd : (Matrix.GeneralLinearGroup.map evL.toRingHom
                    (torusEquiv I hI L uL).1).det =
                    Units.map evL.toRingHom.toMonoidHom (torusEquiv I hI L uL).1.det := by
                  apply Units.ext
                  simp only [Units.coe_map, Matrix.GeneralLinearGroup.val_det_apply]
                  exact (RingHom.map_det evL.toRingHom _).symm
                change evL (↑(torusEquiv I hI L uL).1.det⁻¹ : L) =
                  (↑(Matrix.GeneralLinearGroup.map evL.toRingHom (torusEquiv I hI L uL).1).det⁻¹ :
                    AlgebraicClosure ℚ)
                rw [hd, ← map_inv (Units.map evL.toRingHom.toMonoidHom)]; rfl
          exact RingHom.congr_fun hcomp f
        have hcSO : IsE8SO (torusEquiv I hI (AlgebraicClosure ℚ) c).1.val := by
          obtain ⟨a, b, hcc, hceq⟩ := (mem_torus_iff (torusEquiv I hI (AlgebraicClosure ℚ) c).1).mp
            (torusEquiv I hI (AlgebraicClosure ℚ) c).2
          rw [isE8SO_iff_conj_isStdSO (2 : (AlgebraicClosure ℚ))⁻¹ (two_mul_inv_two
            (AlgebraicClosure ℚ))]
          have : e8PMat (AlgebraicClosure ℚ) (2 : AlgebraicClosure ℚ)⁻¹ *
              (torusEquiv I hI (AlgebraicClosure ℚ) c).1.val * e8PInvMat (AlgebraicClosure ℚ) =
              rotBlock a b := by
            have hhalfK : (2 : AlgebraicClosure ℚ) * (2 : AlgebraicClosure ℚ)⁻¹ = 1 :=
              two_mul_inv_two (AlgebraicClosure ℚ)
            have hmap2 : algebraMap ℚ (AlgebraicClosure ℚ) (2 : ℚ)⁻¹ =
                (2 : AlgebraicClosure ℚ)⁻¹ := by simp
            rw [hceq, hmap2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              e8PMat_mul_inv _ hhalfK, Matrix.one_mul, Matrix.mul_assoc,
              e8PMat_mul_inv _ hhalfK, Matrix.mul_one]
          rw [this]; exact isStdSO_rotBlock hcc
        have h0c : MvPolynomial.aeval (glEval (torusEquiv I hI (AlgebraicClosure ℚ) c).1) f = 0 :=
          vanish_over_charZero_of_vanish_rat hf _ hcSO
        rw [hevP, ← hP, map_mul, hevf, h0c, zero_mul]
      rw [hP0, map_zero] at hP
      have hunit : IsUnit (algebraMap (MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) L (prodX ^ k)) :=
        by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit prodX).pow k
      exact hunit.mul_right_cancel (by rw [zero_mul]; exact hP)
    -- Map `hL0` along `φ` to obtain `mkA (map f) = 0`, then descend from `(AlgebraicClosure ℚ)` to
    -- `ℚ`!
    have hA0 : mkA (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f) = 0 := by
      have h1 : MvPolynomial.aeval (glEval gA) f = 0 := by
        rw [hgA_eq]
        have hcomp : (MvPolynomial.aeval (R := ℚ) (glEval
            (Matrix.GeneralLinearGroup.map φ.toRingHom (torusEquiv I hI L uL).1))).toRingHom =
            φ.toRingHom.comp
              (MvPolynomial.aeval (R := ℚ) (glEval (torusEquiv I hI L uL).1)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro q
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.comp_apply,
              MvPolynomial.aeval_C]
            rw [IsScalarTower.algebraMap_apply ℚ (AlgebraicClosure ℚ) L, φ.commutes,
              ← IsScalarTower.algebraMap_apply ℚ (AlgebraicClosure ℚ) A]
          · rintro (⟨i, j⟩ | ⟨⟩)
            · simp [glEval, Matrix.GeneralLinearGroup.map]
            · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
                RingHom.comp_apply, glEval]
              have hd : (Matrix.GeneralLinearGroup.map φ.toRingHom
                  (torusEquiv I hI L uL).1).det =
                  Units.map φ.toRingHom.toMonoidHom (torusEquiv I hI L uL).1.det := by
                apply Units.ext
                simp only [Units.coe_map, Matrix.GeneralLinearGroup.val_det_apply]
                exact (RingHom.map_det φ.toRingHom _).symm
              change (↑(Matrix.GeneralLinearGroup.map φ.toRingHom
                (torusEquiv I hI L uL).1).det⁻¹ : A) =
                φ (↑(torusEquiv I hI L uL).1.det⁻¹ : L)
              rw [hd, ← map_inv (Units.map φ.toRingHom.toMonoidHom)]; rfl
        change (MvPolynomial.aeval _).toRingHom f = 0
        rw [hcomp, RingHom.comp_apply]
        change φ (MvPolynomial.aeval _ f) = 0
        rw [hL0, map_zero]
      have h2 : MvPolynomial.aeval (glEval gA) f =
        mkA (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f) := by
        rw [hglEval, ← MvPolynomial.aeval_map_algebraMap (AlgebraicClosure ℚ)]
        have : MvPolynomial.aeval (fun v => mkA (MvPolynomial.X v)) = mkA := by
          apply MvPolynomial.algHom_ext; intro v; simp
        exact AlgHom.congr_fun this _
      exact h2 ▸ h1
    have hmemQbar : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f ∈ torusQ.baseChangeIdeal
      (AlgebraicClosure ℚ) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hA0
    -- Apply a `ℚ`-linear retraction `π : (AlgebraicClosure ℚ) →ₗ[ℚ] ℚ` with `π 1 = 1`.
    obtain ⟨π, hπ1⟩ : ∃ π : (AlgebraicClosure ℚ) →ₗ[ℚ] ℚ, π 1 = 1 := by
      let S1 : Submodule ℚ (AlgebraicClosure ℚ) := Submodule.span ℚ {(1 : (AlgebraicClosure ℚ))}
      obtain ⟨pr, hpr⟩ := proj_onto_sub S1
      let b1 : Module.Basis (Fin 1) ℚ S1 :=
        (Module.Basis.singleton (Fin 1) ℚ).map
          (LinearEquiv.toSpanNonzeroSingleton ℚ (AlgebraicClosure ℚ) (1 : (AlgebraicClosure ℚ))
            one_ne_zero)
      refine ⟨(b1.coord 0).comp pr, ?_⟩
      have hproj : pr 1 = ⟨1, Submodule.mem_span_singleton_self 1⟩ :=
        hpr ⟨1, Submodule.mem_span_singleton_self 1⟩
      have hb0 : b1 0 = ⟨1, Submodule.mem_span_singleton_self 1⟩ := by
        apply Subtype.ext
        simp only [b1, Module.Basis.map_apply, Module.Basis.singleton_apply]
        exact one_smul ℚ (1 : AlgebraicClosure ℚ)
      simp [LinearMap.comp_apply, hproj, ← hb0]
    have hπq : ∀ q : ℚ, π (algebraMap ℚ (AlgebraicClosure ℚ) q) = q := fun q => by
      have : algebraMap ℚ (AlgebraicClosure ℚ) q = q • (1 : (AlgebraicClosure ℚ)) := by
        rw [Algebra.smul_def, mul_one]
      rw [this, map_smul, hπ1, smul_eq_mul, mul_one]
    let mapπ : MvPolynomial (GLVar 8) (AlgebraicClosure ℚ) → MvPolynomial (GLVar 8) ℚ := fun p =>
      ∑ s ∈ p.support, MvPolynomial.monomial s (π (p.coeff s))
    have hmapπ_add : ∀ p₁ p₂, mapπ (p₁ + p₂) = mapπ p₁ + mapπ p₂ := by
      intro p₁ p₂
      ext s
      have hsupp : ∀ (q : MvPolynomial (GLVar 8) (AlgebraicClosure ℚ)),
          (mapπ q).coeff s = π (q.coeff s) := fun q => by
        simp only [mapπ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hsq : s ∈ q.support
        · simp [hsq]
        · rw [Finset.sum_eq_zero fun t ht => if_neg (fun he : t = s => hsq (he ▸ ht)),
            MvPolynomial.notMem_support_iff.mp hsq, map_zero]
      rw [hsupp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hsupp, hsupp, map_add]
    have hmapπ_mul_map : ∀ (c : MvPolynomial (GLVar 8) (AlgebraicClosure ℚ)) (q : MvPolynomial
      (GLVar 8) ℚ),
        mapπ (c * MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) q) = mapπ c * q := by
      intro c q
      ext s
      have hc1 : ∀ p t, (mapπ p).coeff t = π (p.coeff t) := by
        intro p t
        simp only [mapπ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
        split_ifs with hs
        · rfl
        · rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]
      rw [hc1, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      have hsc : c.coeff ab.1 * algebraMap ℚ (AlgebraicClosure ℚ) (q.coeff ab.2) =
          q.coeff ab.2 • c.coeff ab.1 := by rw [Algebra.smul_def, mul_comm]
      rw [MvPolynomial.coeff_map, hsc, map_smul, smul_eq_mul, hc1 c ab.1]; ring
    have hmapπ_self : ∀ q : MvPolynomial (GLVar 8) ℚ,
        mapπ (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) q) = q := by
      intro q; ext s
      simp only [mapπ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        MvPolynomial.coeff_map]
      split_ifs with hs
      · exact hπq _
      · have : algebraMap ℚ (AlgebraicClosure ℚ) (q.coeff s) = 0 := by
          exact MvPolynomial.notMem_support_iff.mp hs
        exact ((algebraMap ℚ (AlgebraicClosure ℚ)).injective (this.trans (map_zero _).symm)).symm
    have hπ_mem : ∀ p ∈ torusQ.baseChangeIdeal (AlgebraicClosure ℚ), mapπ p ∈ torusQ.ideal := by
      intro p hp
      refine Submodule.span_induction (p := fun p _ => mapπ p ∈ torusQ.ideal) ?_
        (by simp [mapπ])
        (fun p₁ p₂ _ _ h1 h2 => by rw [hmapπ_add]; exact torusQ.ideal.add_mem h1 h2)
        (fun c p₁ _ h1 => ?_) hp
      · rintro _ ⟨q, hq, rfl⟩
        rw [hmapπ_self]; exact hq
      · -- Further induct on `p₁` as span of `map q`, since `baseChangeIdeal` is `Ideal.map`.
        clear h1
        revert c
        refine Submodule.span_induction
          (p := fun p₁ _ => ∀ c, mapπ (c • p₁) ∈ torusQ.ideal) ?_
          (fun c => by simp [mapπ])
          (fun a b _ _ ha hb c => by
            rw [smul_add, hmapπ_add]; exact torusQ.ideal.add_mem (ha c) (hb c))
          (fun d a _ ha c => by rw [smul_eq_mul, smul_eq_mul, ← mul_assoc]; exact ha (c * d))
          ‹p₁ ∈ _›
        rintro _ ⟨q, hq, rfl⟩ c
        rw [smul_eq_mul, hmapπ_mul_map]
        exact torusQ.ideal.mul_mem_left _ hq
    simpa [hmapπ_self] using hπ_mem _ hmemQbar
  refine ⟨hsub, ⟨4, torusEquiv I hI, torusEquiv_natural I hI⟩, ?_⟩
  -- Maximality: any closed torus `S ≤ SO(E_8)_{(AlgebraicClosure ℚ)}` containing
  -- `T_{(AlgebraicClosure ℚ)}` equals `T_{(AlgebraicClosure ℚ)}`!
  intro S hGS ⟨r, eS, heS⟩ hST
  refine le_antisymm hST ?_
  -- Step 1: `T(AlgebraicClosure ℚ) ≤ S(AlgebraicClosure ℚ)`, and since `S(AlgebraicClosure ℚ) ≃
  -- ((AlgebraicClosure ℚ)ˣ)^r` is commutative and contained in
  -- `SO(E_8)(AlgebraicClosure ℚ)`, `S(AlgebraicClosure ℚ) ≤ T(AlgebraicClosure ℚ)`.
  have hT_le_S : ∀ g : Matrix.GeneralLinearGroup (Fin 8) (AlgebraicClosure ℚ),
      g ∈ torusQ.points (AlgebraicClosure ℚ) → g ∈ S.points (AlgebraicClosure ℚ) := by
    intro g hg f hf
    have hfT : f ∈ torusQ.baseChangeIdeal (AlgebraicClosure ℚ) := hST hf
    refine Submodule.span_induction
      (p := fun x _ => MvPolynomial.aeval (glEval g) x = 0) ?_ (map_zero _)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hfT
    rintro _ ⟨p, hp, rfl⟩
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hg p hp
  have hS_le_G : ∀ s : Matrix.GeneralLinearGroup (Fin 8) (AlgebraicClosure ℚ),
      s ∈ S.points (AlgebraicClosure ℚ) → IsE8SO s.val := by
    intro s hs
    refine (mem_soE8Q_points_iff_field s).mp fun p hp => ?_
    have hpS : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) p ∈ S.ideal :=
      hGS (Ideal.mem_map_of_mem _ hp)
    simpa [MvPolynomial.aeval_map_algebraMap] using hs _ hpS
  have hS_comm : ∀ s₁ s₂ : S.points (AlgebraicClosure ℚ), s₁.1 * s₂.1 = s₂.1 * s₁.1 := by
    intro s₁ s₂
    have : s₁ * s₂ = s₂ * s₁ := (eS (AlgebraicClosure ℚ)).symm.injective (by
      rw [map_mul, map_mul, mul_comm])
    exact congrArg Subtype.val this
  have hS_le_T : ∀ s : Matrix.GeneralLinearGroup (Fin 8) (AlgebraicClosure ℚ),
      s ∈ S.points (AlgebraicClosure ℚ) → s ∈ torusQ.points (AlgebraicClosure ℚ) := by
    intro s hs
    have hsSO := hS_le_G s hs
    let h : Matrix (Fin 8) (Fin 8) (AlgebraicClosure ℚ) :=
      e8PField (AlgebraicClosure ℚ) * s.val * e8PInvMat (AlgebraicClosure ℚ)
    have hhSO : IsStdSO h :=
      (isE8SO_iff_conj_isStdSO (2 : (AlgebraicClosure ℚ))⁻¹ (two_mul_inv_two (AlgebraicClosure ℚ))
        s.val).mp hsSO
    have hhcomm : ∀ a b : Fin 4 → (AlgebraicClosure ℚ), (∀ m, a m ^ 2 + b m ^ 2 = 1) →
        h * rotBlock a b = rotBlock a b * h := by
      intro a b hc
      let M : Matrix (Fin 8) (Fin 8) (AlgebraicClosure ℚ) :=
        e8PInvMat (AlgebraicClosure ℚ) * rotBlock a b * e8PField (AlgebraicClosure ℚ)
      have hMdet : M.det = 1 := by
        have hpinv : e8PInvMat (AlgebraicClosure ℚ) * e8PField (AlgebraicClosure ℚ) = 1 :=
          e8PInvMat_mul (2 : AlgebraicClosure ℚ)⁻¹ (two_mul_inv_two (AlgebraicClosure ℚ))
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
          hpinv, Matrix.det_one, one_mul]
        exact rotBlock_det a b hc
      let t : Matrix.GeneralLinearGroup (Fin 8) (AlgebraicClosure ℚ) :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero M (hMdet.symm ▸ one_ne_zero)
      have htT : t ∈ torusQ.points (AlgebraicClosure ℚ) := (mem_torus_iff t).mpr ⟨a, b, hc, by
        have h2m : algebraMap ℚ (AlgebraicClosure ℚ) (2 : ℚ)⁻¹ = (2 : AlgebraicClosure ℚ)⁻¹ := by
          simp
        change M = _
        simp only [M, e8PField, h2m]⟩
      have htS : t ∈ S.points (AlgebraicClosure ℚ) := hT_le_S t htT
      have hst : s.val * t.val = t.val * s.val :=
        congrArg Units.val (hS_comm ⟨s, hs⟩ ⟨t, htS⟩)
      have hPI := e8PMat_mul_inv (2 : (AlgebraicClosure ℚ))⁻¹ (two_mul_inv_two (AlgebraicClosure ℚ))
      have h1 := congrArg (fun X => e8PField (AlgebraicClosure ℚ) * X *
        e8PInvMat (AlgebraicClosure ℚ)) hst
      have hL : e8PField (AlgebraicClosure ℚ) * (s.val * M) * e8PInvMat (AlgebraicClosure ℚ) =
          h * rotBlock a b := by
        dsimp only [h, M, e8PField]
        calc e8PMat (AlgebraicClosure ℚ) 2⁻¹ *
              (s.val * (e8PInvMat (AlgebraicClosure ℚ) * rotBlock a b *
                e8PMat (AlgebraicClosure ℚ) 2⁻¹)) * e8PInvMat (AlgebraicClosure ℚ)
            = (e8PMat (AlgebraicClosure ℚ) 2⁻¹ * s.val * e8PInvMat (AlgebraicClosure ℚ)) *
              rotBlock a b *
              (e8PMat (AlgebraicClosure ℚ) 2⁻¹ * e8PInvMat (AlgebraicClosure ℚ)) := by
                simp only [Matrix.mul_assoc]
          _ = (e8PMat (AlgebraicClosure ℚ) 2⁻¹ * s.val * e8PInvMat (AlgebraicClosure ℚ)) *
              rotBlock a b := by rw [hPI, Matrix.mul_one]
      have hR : e8PField (AlgebraicClosure ℚ) * (M * s.val) * e8PInvMat (AlgebraicClosure ℚ) =
          rotBlock a b * h := by
        dsimp only [h, M, e8PField]
        calc e8PMat (AlgebraicClosure ℚ) 2⁻¹ *
              (e8PInvMat (AlgebraicClosure ℚ) * rotBlock a b *
                e8PMat (AlgebraicClosure ℚ) 2⁻¹ * s.val) * e8PInvMat (AlgebraicClosure ℚ)
            = (e8PMat (AlgebraicClosure ℚ) 2⁻¹ * e8PInvMat (AlgebraicClosure ℚ)) *
              (rotBlock a b *
                (e8PMat (AlgebraicClosure ℚ) 2⁻¹ * s.val * e8PInvMat (AlgebraicClosure ℚ))) := by
                simp only [Matrix.mul_assoc]
          _ = rotBlock a b *
              (e8PMat (AlgebraicClosure ℚ) 2⁻¹ * s.val * e8PInvMat (AlgebraicClosure ℚ)) := by
                rw [hPI, Matrix.one_mul]
      exact hL.symm.trans (h1.trans hR)
    obtain ⟨a, b, hc, hheq⟩ := stdSO_mem_rotBlock_of_comm I hI hhSO hhcomm
    refine (mem_torus_iff s).mpr ⟨a, b, hc, ?_⟩
    have h2m : algebraMap ℚ (AlgebraicClosure ℚ) (2 : ℚ)⁻¹ = (2 : AlgebraicClosure ℚ)⁻¹ := by simp
    rw [h2m, ← hheq]
    have hp1 : e8PInvMat (AlgebraicClosure ℚ) *
        e8PMat (AlgebraicClosure ℚ) (2 : AlgebraicClosure ℚ)⁻¹ = 1 :=
      e8PInvMat_mul (2 : AlgebraicClosure ℚ)⁻¹ (two_mul_inv_two (AlgebraicClosure ℚ))
    dsimp only [h, e8PField]
    calc s.val = (e8PInvMat (AlgebraicClosure ℚ) * e8PMat (AlgebraicClosure ℚ) 2⁻¹) * s.val *
          (e8PInvMat (AlgebraicClosure ℚ) * e8PMat (AlgebraicClosure ℚ) 2⁻¹) := by
            rw [hp1, Matrix.one_mul, Matrix.mul_one]
      _ = e8PInvMat (AlgebraicClosure ℚ) *
          (e8PMat (AlgebraicClosure ℚ) 2⁻¹ * s.val * e8PInvMat (AlgebraicClosure ℚ)) *
          e8PMat (AlgebraicClosure ℚ) 2⁻¹ := by simp only [Matrix.mul_assoc]
  -- Step 2: By Yoneda on `AS = (AlgebraicClosure ℚ)[GL_8] ⧸ S.ideal` via the universal Laurent ring
  -- of `𝔾_m^r`,
  -- every `f ∈ torusQ.baseChangeIdeal (AlgebraicClosure ℚ)` lies in `S.ideal`!
  rw [AffineGroupSubschemeGL.baseChangeIdeal, Ideal.map_le_iff_le_comap]
  intro p hp
  change MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) p ∈ S.ideal
  let f := MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) p
  let AS := MvPolynomial (GLVar 8) (AlgebraicClosure ℚ) ⧸ S.ideal
  let mkS : MvPolynomial (GLVar 8) (AlgebraicClosure ℚ) →ₐ[(AlgebraicClosure ℚ)] AS :=
    Ideal.Quotient.mkₐ (AlgebraicClosure ℚ) S.ideal
  let XS : Matrix (Fin 8) (Fin 8) AS := Matrix.of fun i j => mkS (MvPolynomial.X (Sum.inl (i, j)))
  have hdetS : XS.det * mkS (MvPolynomial.X (Sum.inr ())) = 1 := by
    have h0 : mkS (glDetRel 8 (AlgebraicClosure ℚ)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr S.det_rel_mem
    have hmap : (Matrix.of fun i j : Fin 8 => MvPolynomial.X (R :=
      (AlgebraicClosure ℚ)) (Sum.inl (i, j))).map
        mkS.toRingHom = XS := by ext i j; simp [XS]
    have hd := RingHom.map_det mkS.toRingHom
      (Matrix.of fun i j : Fin 8 => MvPolynomial.X (R := (AlgebraicClosure ℚ)) (Sum.inl (i, j)))
    rw [RingHom.mapMatrix_apply, hmap] at hd
    simp only [glDetRel, map_sub, map_mul, map_one] at h0
    change mkS.toRingHom _ * _ - 1 = 0 at h0
    rw [hd] at h0
    exact sub_eq_zero.mp h0
  let gS : Matrix.GeneralLinearGroup (Fin 8) AS := Matrix.GeneralLinearGroup.mk' XS
    ⟨mkS (MvPolynomial.X (Sum.inr ())), by rw [mul_comm]; exact hdetS, hdetS⟩
  have hglS : glEval gS = fun v => mkS (MvPolynomial.X v) := by
    ext (⟨i, j⟩ | ⟨⟩)
    · rfl
    · change (↑gS.det⁻¹ : AS) = mkS (MvPolynomial.X (Sum.inr ()))
      have h1 : (gS.det : AS) * mkS (MvPolynomial.X (Sum.inr ())) = 1 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply]; exact hdetS
      have h2 : (↑gS.det⁻¹ : AS) * (gS.det : AS) = 1 := Units.inv_mul gS.det
      calc (↑gS.det⁻¹ : AS) =
        (↑gS.det⁻¹ : AS) * ((gS.det : AS) * mkS (MvPolynomial.X (Sum.inr ()))) := by
            rw [h1, mul_one]
        _ = mkS (MvPolynomial.X (Sum.inr ())) := by rw [← mul_assoc, h2, one_mul]
  have hgS_mem : gS ∈ S.points AS := by
    intro q hq
    have : MvPolynomial.aeval (glEval gS) q = mkS q := by
      rw [hglS]
      have hext : MvPolynomial.aeval (fun v => mkS (MvPolynomial.X v)) = mkS := by
        apply MvPolynomial.algHom_ext; intro v; simp
      exact AlgHom.congr_fun hext q
    rw [this]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  let uS : Fin r → ASˣ := (eS AS).symm ⟨gS, hgS_mem⟩
  let prodR : MvPolynomial (Fin r) (AlgebraicClosure ℚ) := ∏ i : Fin r, MvPolynomial.X i
  let LR := Localization.Away prodR
  have huLR : ∀ i : Fin r,
      IsUnit (algebraMap (MvPolynomial (Fin r) (AlgebraicClosure ℚ)) LR (MvPolynomial.X i)) :=
        fun i =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      (IsLocalization.Away.algebraMap_isUnit prodR)
  let uLR : Fin r → LRˣ := fun i => (huLR i).unit
  let ψ0 : MvPolynomial (Fin r) (AlgebraicClosure ℚ) →ₐ[(AlgebraicClosure ℚ)] AS :=
    MvPolynomial.aeval fun i => (uS i : AS)
  have hψ0 : IsUnit (ψ0 prodR) := by
    simp only [prodR, map_prod, ψ0, MvPolynomial.aeval_X]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun i _ => (uS
      i).isUnit
  let ψ : LR →ₐ[(AlgebraicClosure ℚ)] AS :=
    { IsLocalization.Away.lift prodR hψ0 with
      commutes' := fun c => by
        have hlc : (IsLocalization.Away.lift prodR hψ0)
            (algebraMap (MvPolynomial (Fin r) (AlgebraicClosure ℚ)) LR (MvPolynomial.C c)) =
            algebraMap (AlgebraicClosure ℚ) AS c := by
          rw [IsLocalization.Away.lift_eq]; exact ψ0.commutes c
        exact hlc }
  have hψ_u : (fun i => Units.map ψ.toRingHom.toMonoidHom (uLR i)) = uS := by
    ext i
    change IsLocalization.Away.lift prodR hψ0 (algebraMap _ LR (MvPolynomial.X i)) = _
    rw [IsLocalization.Away.lift_eq]; simp [ψ0]
  have hgS_eq : gS = Matrix.GeneralLinearGroup.map ψ.toRingHom (eS LR uLR).1 := by
    have hnat := heS LR AS ψ uLR
    rw [hψ_u, MulEquiv.apply_symm_apply] at hnat
    exact hnat
  have hLR0 : MvPolynomial.aeval (glEval (eS LR uLR).1) f = 0 := by
    obtain ⟨⟨P, ⟨_, ⟨k, rfl⟩⟩⟩, hP⟩ :=
      IsLocalization.surj (Submonoid.powers prodR)
        (MvPolynomial.aeval (glEval (eS LR uLR).1) f)
    dsimp only at hP
    have hP0 : P = 0 := laurent_vanish_zero r P fun c => by
      let ev0 : MvPolynomial (Fin r) (AlgebraicClosure ℚ) →ₐ[(AlgebraicClosure ℚ)] (AlgebraicClosure
        ℚ) := MvPolynomial.aeval fun i => (c i : (AlgebraicClosure ℚ))
      have hev0 : IsUnit (ev0 prodR) := by
        simp only [prodR, map_prod, ev0, MvPolynomial.aeval_X]
        exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun i _ => (c
          i).isUnit
      let evLR : LR →ₐ[(AlgebraicClosure ℚ)] (AlgebraicClosure ℚ) :=
        { IsLocalization.Away.lift prodR hev0 with
          commutes' := fun q => by
            change IsLocalization.Away.lift prodR hev0 (algebraMap (MvPolynomial (Fin r)
              (AlgebraicClosure ℚ)) LR (MvPolynomial.C q)) = q
            rw [IsLocalization.Away.lift_eq]; simp [ev0] }
      have hev_u : (fun i => Units.map evLR.toRingHom.toMonoidHom (uLR i)) = c := by
        ext i
        change IsLocalization.Away.lift prodR hev0 (algebraMap _ LR (MvPolynomial.X i)) = _
        rw [IsLocalization.Away.lift_eq]; simp [ev0]
      have hgc : Matrix.GeneralLinearGroup.map evLR.toRingHom (eS LR uLR).1 =
        (eS (AlgebraicClosure ℚ) c).1 := by
        rw [← heS LR (AlgebraicClosure ℚ) evLR uLR, hev_u]
      have hevP : MvPolynomial.eval (fun i => (c i : (AlgebraicClosure ℚ))) P =
          evLR (algebraMap (MvPolynomial (Fin r) (AlgebraicClosure ℚ)) LR P) := by
        change _ = IsLocalization.Away.lift prodR hev0 _
        rw [IsLocalization.Away.lift_eq]; simp [ev0]
      have hevf : evLR (MvPolynomial.aeval (glEval (eS LR uLR).1) f) =
          MvPolynomial.aeval (glEval (eS (AlgebraicClosure ℚ) c).1) f := by
        rw [← hgc]
        have hcomp : evLR.comp (MvPolynomial.aeval (glEval (eS LR uLR).1)) =
            MvPolynomial.aeval (glEval
              (Matrix.GeneralLinearGroup.map evLR.toRingHom (eS LR uLR).1)) := by
          apply MvPolynomial.algHom_ext
          rintro (⟨i, j⟩ | ⟨⟩)
          · simp [glEval, Matrix.GeneralLinearGroup.map]
          · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, glEval]
            have hd : (Matrix.GeneralLinearGroup.map evLR.toRingHom (eS LR uLR).1).det =
                Units.map evLR.toRingHom.toMonoidHom (eS LR uLR).1.det := by
              apply Units.ext
              simp only [Units.coe_map, Matrix.GeneralLinearGroup.val_det_apply]
              exact (RingHom.map_det evLR.toRingHom _).symm
            rw [hd, ← map_inv (Units.map evLR.toRingHom.toMonoidHom)]; rfl
        exact AlgHom.congr_fun hcomp f
      have hcT : (eS (AlgebraicClosure ℚ) c).1 ∈ torusQ.points (AlgebraicClosure ℚ) :=
        hS_le_T _ (eS (AlgebraicClosure ℚ) c).2
      have h0c : MvPolynomial.aeval (glEval (eS (AlgebraicClosure ℚ) c).1) f = 0 := by
        simpa [f, MvPolynomial.aeval_map_algebraMap] using hcT p hp
      rw [hevP, ← hP, map_mul, hevf, h0c, zero_mul]
    rw [hP0, map_zero] at hP
    have hunit : IsUnit (algebraMap (MvPolynomial (Fin r) (AlgebraicClosure ℚ)) LR (prodR ^ k)) :=
      by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit prodR).pow k
    exact hunit.mul_right_cancel (by rw [zero_mul]; exact hP)
  have hmk0 : mkS f = 0 := by
    have h1 : mkS f = MvPolynomial.aeval (glEval gS) f := by
      rw [hglS]
      have hext : MvPolynomial.aeval (fun v => mkS (MvPolynomial.X v)) = mkS := by
        apply MvPolynomial.algHom_ext; intro v; simp
      exact (AlgHom.congr_fun hext f).symm
    have h2 : MvPolynomial.aeval (glEval gS) f =
        ψ (MvPolynomial.aeval (glEval (eS LR uLR).1) f) := by
      rw [hgS_eq]
      have hcomp : MvPolynomial.aeval (glEval
          (Matrix.GeneralLinearGroup.map ψ.toRingHom (eS LR uLR).1)) =
          ψ.comp (MvPolynomial.aeval (glEval (eS LR uLR).1)) := by
        apply MvPolynomial.algHom_ext
        rintro (⟨i, j⟩ | ⟨⟩)
        · simp [glEval, Matrix.GeneralLinearGroup.map]
        · simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, glEval]
          have hd : (Matrix.GeneralLinearGroup.map ψ.toRingHom (eS LR uLR).1).det =
              Units.map ψ.toRingHom.toMonoidHom (eS LR uLR).1.det := by
            apply Units.ext
            simp only [Units.coe_map, Matrix.GeneralLinearGroup.val_det_apply]
            exact (RingHom.map_det ψ.toRingHom _).symm
          rw [hd, ← map_inv (Units.map ψ.toRingHom.toMonoidHom)]; rfl
      exact AlgHom.congr_fun hcomp f
    rw [h1, h2, hLR0, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0

/-! ### Section 5: The spinor norm on SO(E8)(K) via explicit Clifford matrices -/

def sqSubgroup (K : Type*) [Field K] : Subgroup Kˣ where
  carrier := {u | ∃ v : Kˣ, v ^ 2 = u}
  one_mem' := ⟨1, one_pow 2⟩
  mul_mem' := fun ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ => ⟨v₁ * v₂, by rw [mul_pow, h₁, h₂]⟩
  inv_mem' := fun ⟨v, h⟩ => ⟨v⁻¹, by rw [inv_pow, h]⟩

noncomputable def sqMk {K : Type*} [Field K] {a : K} (ha : a ≠ 0) : Kˣ ⧸ sqSubgroup K :=
  QuotientGroup.mk (Units.mk0 a ha)

lemma sqMk_one (K : Type*) [Field K] : sqMk (one_ne_zero : (1 : K) ≠ 0) = 1 := by
  change QuotientGroup.mk (Units.mk0 (1 : K) one_ne_zero) = 1
  have h1 : Units.mk0 (1 : K) one_ne_zero = 1 := by ext; rfl
  rw [h1, QuotientGroup.mk_one]

lemma sqMk_mul {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    sqMk (mul_ne_zero ha hb) = sqMk ha * sqMk hb := by
  change QuotientGroup.mk _ = QuotientGroup.mk _ * QuotientGroup.mk _
  rw [← QuotientGroup.mk_mul, Units.mk0_mul]

lemma sqMk_eq_one_iff {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    sqMk ha = 1 ↔ ∃ s : K, s ^ 2 = a := by
  change QuotientGroup.mk (Units.mk0 a ha) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  refine ⟨fun ⟨v, hv⟩ => ⟨(v : K), by simpa [sq] using congrArg Units.val hv⟩, fun ⟨s, hs⟩ => ?_⟩
  have hs0 : s ≠ 0 := fun h0 => ha (by rw [← hs, h0, zero_pow two_ne_zero])
  exact ⟨Units.mk0 s hs0, Units.ext (by simpa [sq] using hs)⟩

lemma sqQuot_mul_self {K : Type*} [Field K] (z : Kˣ ⧸ sqSubgroup K) : z * z = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective z
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  exact ⟨u, sq u⟩

lemma sqMk_eq_iff {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    sqMk ha = sqMk hb ↔ ∃ s : K, s ^ 2 = a * b := by
  rw [← sqMk_eq_one_iff (mul_ne_zero ha hb), sqMk_mul ha hb]
  refine ⟨fun h => by rw [h, sqQuot_mul_self], fun h => ?_⟩
  have h1 : sqMk ha * (sqMk ha * sqMk hb) = sqMk ha := by
    rw [h]; exact mul_one (sqMk ha)
  have h2 : (sqMk ha * sqMk ha) * sqMk hb = sqMk hb := by
    rw [sqQuot_mul_self]; exact one_mul (sqMk hb)
  exact (h2.symm.trans ((mul_assoc _ _ _).trans h1)).symm

noncomputable def sqMap {K L : Type*} [Field K] [Field L] (σ : K →+* L) :
    (Kˣ ⧸ sqSubgroup K) →* (Lˣ ⧸ sqSubgroup L) :=
  QuotientGroup.map (sqSubgroup K) (sqSubgroup L) (Units.map σ.toMonoidHom)
    (fun _ ⟨v, hv⟩ => ⟨Units.map σ.toMonoidHom v, by rw [← map_pow, hv]⟩)

lemma sqMap_sqMk {K L : Type*} [Field K] [Field L] (σ : K →+* L) {a : K} (ha : a ≠ 0) :
    sqMap σ (sqMk ha) = sqMk ((map_ne_zero σ).mpr ha) := by
  change QuotientGroup.mk (Units.map σ.toMonoidHom (Units.mk0 a ha)) =
    QuotientGroup.mk (Units.mk0 (σ a) ((map_ne_zero σ).mpr ha))
  congr 1; ext; rfl

lemma stdQ_add {R : Type*} [CommRing R] (x y : Fin 8 → R) :
    stdQ (x + y) = stdQ x + stdQ y + 2 * dotProduct x y := by
  simp only [stdQ, dotProduct, Pi.add_apply, Fin.sum_univ_eight]
  ring

lemma stdQ_sub {R : Type*} [CommRing R] (x y : Fin 8 → R) :
    stdQ (x - y) = stdQ x + stdQ y - 2 * dotProduct x y := by
  simp only [stdQ, dotProduct, Pi.sub_apply, Fin.sum_univ_eight]
  ring

lemma stdQ_smul {R : Type*} [CommRing R] (c : R) (x : Fin 8 → R) :
    stdQ (c • x) = c ^ 2 * stdQ x := by
  simp only [stdQ, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  ring

lemma stdQ_single_one {R : Type*} [CommRing R] (i : Fin 8) :
    stdQ (Pi.single i (1 : R)) = 1 := by
  simp only [stdQ]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hm; exact False.elim (hm (Finset.mem_univ i))

lemma vecMulVec_mulVec {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (u v x : ι → R) : Matrix.vecMulVec u v *ᵥ x = dotProduct v x • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

noncomputable def stdRefl {K : Type*} [Field K] (u : Fin 8 → K) : Matrix (Fin 8) (Fin 8) K :=
  1 - ((2 : K) * (stdQ u)⁻¹) • Matrix.vecMulVec u u

lemma stdRefl_mulVec {K : Type*} [Field K] (u x : Fin 8 → K) :
    stdRefl u *ᵥ x = x - ((2 : K) * (stdQ u)⁻¹ * dotProduct u x) • u := by
  simp only [stdRefl, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, smul_smul]

lemma stdRefl_transpose {K : Type*} [Field K] (u : Fin 8 → K) :
    (stdRefl u).transpose = stdRefl u := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [stdRefl, Matrix.vecMulVec_apply]
  · simp [stdRefl, Matrix.vecMulVec_apply, hij, Ne.symm hij, mul_comm]

lemma stdRefl_self {K : Type*} [Field K] {u : Fin 8 → K} (hu : stdQ u ≠ 0) :
    stdRefl u *ᵥ u = -u := by
  have hdu : dotProduct u u = stdQ u := by
    simp only [dotProduct, stdQ]; exact Finset.sum_congr rfl fun i _ => (sq (u i)).symm
  rw [stdRefl_mulVec, hdu, mul_assoc, inv_mul_cancel₀ hu, mul_one, two_smul]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring

lemma stdRefl_orth {K : Type*} [Field K] (u : Fin 8 → K) {x : Fin 8 → K}
    (hx : dotProduct u x = 0) : stdRefl u *ᵥ x = x := by
  rw [stdRefl_mulVec, hx, mul_zero, zero_smul, sub_zero]

lemma stdRefl_mul_self {K : Type*} [Field K] {u : Fin 8 → K} (hu : stdQ u ≠ 0) :
    stdRefl u * stdRefl u = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  conv_lhs => arg 2; rw [stdRefl_mulVec]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, stdRefl_self hu, stdRefl_mulVec, smul_neg]
  ext a; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma stdRefl_orth_mat {K : Type*} [Field K] {u : Fin 8 → K} (hu : stdQ u ≠ 0) :
    (stdRefl u).transpose * stdRefl u = 1 := by
  rw [stdRefl_transpose, stdRefl_mul_self hu]

lemma stdQ_stdRefl {K : Type*} [Field K] {u : Fin 8 → K} (hu : stdQ u ≠ 0) (x : Fin 8 → K) :
    stdQ (stdRefl u *ᵥ x) = stdQ x := by
  have hd : ∀ v : Fin 8 → K, stdQ v = dotProduct v v := fun v => by
    simp only [stdQ, dotProduct]; exact Finset.sum_congr rfl fun i _ => sq (v i)
  rw [hd, hd, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    stdRefl_orth_mat hu, Matrix.one_mulVec]

lemma stdRefl_det {K : Type*} [Field K] [CharZero K] {u : Fin 8 → K} (hu : stdQ u ≠ 0) :
    (stdRefl u).det = -1 := by
  have hunz : u ≠ 0 := fun h0 => hu (by simp [stdQ, h0])
  let f : (Fin 8 → K) →ₗ[K] (Fin 8 → K) := (stdRefl u).mulVecLin
  let S : Submodule K (Fin 8 → K) := Submodule.span K {u}
  let C : Submodule K (Fin 8 → K) :=
    { carrier := {x | dotProduct u x = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by change dotProduct u _ = 0; rw [dotProduct_add, hx, hy, add_zero]
      smul_mem' := fun c _ hx => by
        change dotProduct u _ = 0; rw [dotProduct_smul, hx, smul_zero] }
  have hdu : dotProduct u u = stdQ u := by
    simp only [dotProduct, stdQ]; exact Finset.sum_congr rfl fun i _ => (sq (u i)).symm
  have hSinv : ∀ x ∈ S, f x ∈ S := fun x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul]; change c • (stdRefl u *ᵥ u) ∈ S; rw [stdRefl_self hu, smul_neg, ← neg_smul]
    exact Submodule.mem_span_singleton.mpr ⟨-c, rfl⟩
  have hdet_eq : (stdRefl u).det = LinearMap.det f := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun K (Fin 8))]
    congr 1; ext a b; simp [f, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hdet_eq, det_eq_restrict_mul_quotient f S hSinv]
  have hdimS : Module.finrank K S = 1 := finrank_span_singleton hunz
  have hres : f.restrict hSinv = -LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply Subtype.ext; change f (c • u) = -(c • u)
    rw [map_smul, Matrix.mulVecLin_apply, stdRefl_self hu, smul_neg]
  have hquot : Submodule.mapQ S S f hSinv = LinearMap.id := by
    apply LinearMap.ext; intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    let c : K := (stdQ u)⁻¹ * dotProduct u x
    have hxC : x - c • u ∈ C := by
      change dotProduct u (x - c • u) = 0
      rw [dotProduct_sub, dotProduct_smul, hdu, smul_eq_mul]
      dsimp only [c]; field_simp [hu]; ring
    have hdiff : f x - x ∈ S := by
      have : f x - x = (f (x - c • u) - (x - c • u)) + c • (f u - u) := by
        simp only [map_sub, map_smul, smul_sub]; abel
      rw [this, show f (x - c • u) = x - c • u from stdRefl_orth u hxC, sub_self, zero_add]
      change c • (stdRefl u *ᵥ u - u) ∈ S
      rw [stdRefl_self hu]
      exact Submodule.mem_span_singleton.mpr ⟨-(2 * c), by
        ext a; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring⟩
    change Submodule.Quotient.mk (f x) = Submodule.Quotient.mk x
    rwa [Submodule.Quotient.eq]
  rw [hres, hquot, LinearMap.det_id, mul_one, ← neg_one_smul K (LinearMap.id : S →ₗ[K] S),
    LinearMap.det_smul, LinearMap.det_id, hdimS, pow_one, mul_one]

lemma stdRefl_map {K L : Type*} [Field K] [Field L] (σ : K →+* L) (u : Fin 8 → K) :
    (stdRefl u).map σ = stdRefl (σ ∘ u) := by
  have hq : σ (stdQ u) = stdQ (σ ∘ u) := by simp [stdQ]
  ext a b
  simp only [stdRefl, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, map_sub, map_mul, map_inv₀, map_ofNat, hq,
    Function.comp_apply]
  by_cases hab : a = b <;> simp [hab]

lemma exists_stdRefl_list_aux {K : Type*} [Field K] [CharZero K] :
    ∀ (k : ℕ), k ≤ 8 →
      ∀ (h : Matrix (Fin 8) (Fin 8) K), h.transpose * h = 1 →
        (∀ j : Fin 8, j.1 < 8 - k → h *ᵥ Pi.single j 1 = Pi.single j 1) →
        ∃ us : List (Fin 8 → K), (∀ u ∈ us, stdQ u ≠ 0) ∧ (us.map stdRefl).prod = h := by
  intro k
  induction k with
  | zero =>
    intro _ h _ hfix
    refine ⟨[], by simp, ?_⟩
    simp only [List.map_nil, List.prod_nil]
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec, hfix j j.2]
  | succ k ih =>
    intro hk h horth hfix
    let i : Fin 8 := ⟨8 - (k + 1), by omega⟩
    let ei : Fin 8 → K := Pi.single i 1
    let w : Fin 8 → K := h *ᵥ ei
    have hdot_pres : ∀ x y : Fin 8 → K, dotProduct (h *ᵥ x) (h *ᵥ y) = dotProduct x y := by
      intro x y
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth,
        Matrix.one_mulVec]
    have hqei : stdQ ei = 1 := stdQ_single_one i
    have hqw : stdQ w = 1 := by
      have hd : ∀ v : Fin 8 → K, stdQ v = dotProduct v v := fun v => by
        simp only [stdQ, dotProduct]; exact Finset.sum_congr rfl fun a _ => sq (v a)
      rw [hd, hdot_pres, ← hd, hqei]
    have hw_orth : ∀ j : Fin 8, j.1 < i.1 → dotProduct w (Pi.single j 1) = 0 := by
      intro j hj
      have hjfix : h *ᵥ Pi.single j 1 = Pi.single j 1 := hfix j (by dsimp [i] at hj; omega)
      have hne : i ≠ j := fun heq => by rw [heq] at hj; exact lt_irrefl _ hj
      rw [← hjfix, hdot_pres]
      simp [ei, dotProduct, Pi.single_apply, hne.symm]
    have hei_orth : ∀ j : Fin 8, j.1 < i.1 → dotProduct ei (Pi.single j 1) = 0 := by
      intro j hj
      have hne : i ≠ j := fun heq => by rw [heq] at hj; exact lt_irrefl _ hj
      simp [ei, dotProduct, Pi.single_apply, hne.symm]
    have hsum4 : stdQ (w - ei) + stdQ (w + ei) = 4 := by
      rw [stdQ_sub, stdQ_add, hqw, hqei]; ring
    by_cases hsub : stdQ (w - ei) ≠ 0
    · let u := w - ei
      have hrw : stdRefl u *ᵥ w = ei := by
        have hduw : (2 : K) * dotProduct u w = stdQ u := by
          have hww : dotProduct w w = stdQ w := by
            simp only [dotProduct, stdQ]; exact Finset.sum_congr rfl fun a _ => (sq (w a)).symm
          rw [stdQ_sub, hqw, hqei]
          simp only [u, sub_dotProduct, hww, hqw, dotProduct_comm ei w]; ring
        rw [stdRefl_mulVec, mul_comm ((2 : K) * (stdQ u)⁻¹), ← mul_assoc, mul_comm _ (2 : K),
          hduw, mul_inv_cancel₀ hsub, one_smul]
        ext a; simp only [u, Pi.sub_apply]; ring
      let h' := stdRefl u * h
      have horth' : h'.transpose * h' = 1 := by
        simp only [h', Matrix.transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (stdRefl u).transpose, stdRefl_orth_mat hsub, Matrix.one_mul, horth]
      have hfix' : ∀ j : Fin 8, j.1 < 8 - k → h' *ᵥ Pi.single j 1 = Pi.single j 1 := by
        intro j hj
        by_cases hji : j.1 < i.1
        · rw [← Matrix.mulVec_mulVec, hfix j (by dsimp [i] at hji; omega)]
          exact stdRefl_orth u (by
            rw [sub_dotProduct, hw_orth j hji, hei_orth j hji, sub_zero])
        · have hjeq : j = i := Fin.ext (by dsimp [i] at hji ⊢; omega)
          rw [hjeq, ← Matrix.mulVec_mulVec]; exact hrw
      obtain ⟨us', hus', hprod'⟩ := ih (by omega) h' horth' hfix'
      refine ⟨u :: us', ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hsub
        · exact hus' v hv'
      · rw [List.map_cons, List.prod_cons, hprod', ← Matrix.mul_assoc,
          stdRefl_mul_self hsub, Matrix.one_mul]
    · push Not at hsub
      have hadd : stdQ (w + ei) ≠ 0 := by
        rw [hsub, zero_add] at hsum4; rw [hsum4]; norm_num
      have hqei_nz : stdQ ei ≠ 0 := by rw [hqei]; exact one_ne_zero
      let u := w + ei
      have hrw : stdRefl ei *ᵥ (stdRefl u *ᵥ w) = ei := by
        have hduw : (2 : K) * dotProduct u w = stdQ u := by
          have hww : dotProduct w w = stdQ w := by
            simp only [dotProduct, stdQ]; exact Finset.sum_congr rfl fun a _ => (sq (w a)).symm
          rw [stdQ_add, hqw, hqei]
          simp only [u, add_dotProduct, hww, hqw, dotProduct_comm ei w]; ring
        have h1 : stdRefl u *ᵥ w = -ei := by
          rw [stdRefl_mulVec, mul_comm ((2 : K) * (stdQ u)⁻¹), ← mul_assoc, mul_comm _ (2 : K),
            hduw, mul_inv_cancel₀ hadd, one_smul]
          ext a; simp only [u, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
        rw [h1, Matrix.mulVec_neg, stdRefl_self hqei_nz, neg_neg]
      let h' := stdRefl ei * (stdRefl u * h)
      have horth' : h'.transpose * h' = 1 := by
        simp only [h', Matrix.transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (stdRefl ei).transpose, stdRefl_orth_mat hqei_nz, Matrix.one_mul,
          ← Matrix.mul_assoc (stdRefl u).transpose, stdRefl_orth_mat hadd, Matrix.one_mul, horth]
      have hfix' : ∀ j : Fin 8, j.1 < 8 - k → h' *ᵥ Pi.single j 1 = Pi.single j 1 := by
        intro j hj
        by_cases hji : j.1 < i.1
        · simp only [h', ← Matrix.mulVec_mulVec]
          rw [hfix j (by dsimp [i] at hji; omega),
            stdRefl_orth u (by rw [add_dotProduct, hw_orth j hji, hei_orth j hji, add_zero]),
            stdRefl_orth ei (hei_orth j hji)]
        · have hjeq : j = i := Fin.ext (by dsimp [i] at hji ⊢; omega)
          simp only [h', hjeq, ← Matrix.mulVec_mulVec]; exact hrw
      obtain ⟨us', hus', hprod'⟩ := ih (by omega) h' horth' hfix'
      refine ⟨u :: ei :: us', ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv1
        · exact hadd
        · rcases List.mem_cons.mp hv1 with rfl | hv2
          · exact hqei_nz
          · exact hus' v hv2
      · simp only [List.map_cons, List.prod_cons, hprod', h']
        rw [← Matrix.mul_assoc (stdRefl ei), stdRefl_mul_self hqei_nz, Matrix.one_mul,
          ← Matrix.mul_assoc (stdRefl u), stdRefl_mul_self hadd, Matrix.one_mul]

lemma stdRefl_list_det {K : Type*} [Field K] [CharZero K] (us : List (Fin 8 → K))
    (hus : ∀ u ∈ us, stdQ u ≠ 0) :
    ((us.map stdRefl).prod).det = (-1 : K) ^ us.length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons, List.prod_cons, Matrix.det_mul,
      stdRefl_det (hus u List.mem_cons_self),
      ih (fun v hv => hus v (List.mem_cons_of_mem u hv)), List.length_cons, pow_succ']

lemma even_of_neg_one_pow_eq_one {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (h : (-1 : K) ^ n = 1) : Even n := by
  by_contra hne
  rw [Nat.not_even_iff_odd] at hne
  rw [Odd.neg_one_pow hne] at h
  exact (two_ne_zero : (2 : K) ≠ 0) (by linear_combination -h)

lemma exists_stdRefl_list {K : Type*} [Field K] [CharZero K] {h : Matrix (Fin 8) (Fin 8) K}
    (hh : IsStdSO h) :
    ∃ us : List (Fin 8 → K),
      (∀ u ∈ us, stdQ u ≠ 0) ∧ Even us.length ∧ (us.map stdRefl).prod = h := by
  obtain ⟨us, hus, hprod⟩ :=
    exists_stdRefl_list_aux 8 le_rfl h hh.1 (fun j hj => by omega)
  have hdet := stdRefl_list_det us hus
  rw [hprod, hh.2] at hdet
  exact ⟨us, hus, even_of_neg_one_pow_eq_one hdet.symm, hprod⟩

/-- Sign factor `(-1)^{|{k ∈ S : k < i}|}` for the `i`-th Clifford generator on `Finset (Fin 8)`. -/
def cliffSign (i : Fin 8) (S : Finset (Fin 8)) : ℤ :=
  (-1 : ℤ) ^ (S.filter (· < i)).card

lemma cliffSign_mul_self (i : Fin 8) (S : Finset (Fin 8)) :
    cliffSign i S * cliffSign i S = 1 := by
  simp only [cliffSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma mem_symmDiff_singleton {α : Type*} [DecidableEq α] (S : Finset α) (a x : α) :
    x ∈ symmDiff S ({a} : Finset α) ↔ (x ∈ S ↔ x ≠ a) := by
  rw [Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases hxa : x = a <;> by_cases hxS : x ∈ S <;> simp [hxa, hxS]

lemma cliffSign_toggle_ge {i j : Fin 8} (hij : i ≤ j) (S : Finset (Fin 8)) :
    cliffSign i (symmDiff S {j}) = cliffSign i S := by
  simp only [cliffSign]
  congr 2
  ext k
  simp only [Finset.mem_filter, mem_symmDiff_singleton]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1.mpr (fun hk => by subst hk; exact not_lt_of_ge hij h2), h2⟩,
    fun ⟨h1, h2⟩ => ⟨⟨fun _ => fun hk => by subst hk; exact not_lt_of_ge hij h2, fun _ => h1⟩, h2⟩⟩

lemma cliffSign_toggle_lt {i j : Fin 8} (hij : i < j) (S : Finset (Fin 8)) :
    cliffSign j (symmDiff S {i}) = -cliffSign j S := by
  simp only [cliffSign]
  by_cases hiS : i ∈ S
  · have hfilt : (S.filter (· < j)) = insert i ((symmDiff S {i}).filter (· < j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert, mem_symmDiff_singleton]
      by_cases hki : k = i
      · subst hki; simp [hiS, hij]
      · simp [hki]
    have hnot : i ∉ (symmDiff S {i}).filter (· < j) := by
      simp [mem_symmDiff_singleton, hiS]
    rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ]
    ring
  · have hfilt : ((symmDiff S {i}).filter (· < j)) = insert i (S.filter (· < j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert, mem_symmDiff_singleton]
      by_cases hki : k = i
      · subst hki; simp [hiS, hij]
      · simp [hki]
    have hnot : i ∉ S.filter (· < j) := by simp [hiS]
    rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ]
    ring

def cliffGen (K : Type*) [Field K] (i : Fin 8) :
    Matrix (Finset (Fin 8)) (Finset (Fin 8)) K :=
  Matrix.of fun S T => if S = symmDiff T {i} then (cliffSign i T : K) else 0

lemma symmDiff_singleton_invol {α : Type*} [DecidableEq α] (S : Finset α) (a : α) :
    symmDiff (symmDiff S ({a} : Finset α)) ({a} : Finset α) = S :=
  by ext x; simp

lemma cliffGen_transpose (K : Type*) [Field K] (i : Fin 8) :
    (cliffGen K i).transpose = cliffGen K i := by
  ext S T
  simp only [Matrix.transpose_apply, cliffGen, Matrix.of_apply]
  by_cases h : S = symmDiff T {i}
  · have h' : T = symmDiff S {i} := by rw [h, symmDiff_singleton_invol]
    rw [if_pos h', if_pos h, h, cliffSign_toggle_ge le_rfl]
  · have h' : T ≠ symmDiff S {i} := fun ht => h (by rw [ht, symmDiff_singleton_invol])
    rw [if_neg h', if_neg h]

lemma cliffGen_mul_self (K : Type*) [Field K] (i : Fin 8) :
    cliffGen K i * cliffGen K i = 1 := by
  ext S T
  simp only [Matrix.mul_apply, cliffGen, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (symmDiff T {i})]
  · rw [if_pos rfl, symmDiff_singleton_invol, cliffSign_toggle_ge le_rfl]
    by_cases hST : S = T
    · simp [hST, ← Int.cast_mul, cliffSign_mul_self]
    · simp [hST]
  · intro U _ hU; rw [if_neg hU, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma cliffGen_anticomm (K : Type*) [Field K] {i j : Fin 8} (hij : i ≠ j) :
    cliffGen K i * cliffGen K j + cliffGen K j * cliffGen K i = 0 := by
  have hlt : ∀ {a b : Fin 8}, a < b →
      cliffGen K a * cliffGen K b + cliffGen K b * cliffGen K a = 0 := by
    intro a b hab
    ext S T
    simp only [Matrix.add_apply, Matrix.mul_apply, cliffGen, Matrix.of_apply, Matrix.zero_apply]
    have hs1 : (∑ U : Finset (Fin 8),
        (if S = symmDiff U {a} then (cliffSign a U : K) else 0) *
        (if U = symmDiff T {b} then (cliffSign b T : K) else 0)) =
        if S = symmDiff (symmDiff T {b}) {a} then
          (cliffSign a (symmDiff T {b}) * cliffSign b T : K) else 0 := by
      rw [Finset.sum_eq_single (symmDiff T {b})]
      · rw [if_pos rfl]; split_ifs <;> simp
      · intro U _ hU; rw [if_neg hU, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hs2 : (∑ U : Finset (Fin 8),
        (if S = symmDiff U {b} then (cliffSign b U : K) else 0) *
        (if U = symmDiff T {a} then (cliffSign a T : K) else 0)) =
        if S = symmDiff (symmDiff T {a}) {b} then
          (cliffSign b (symmDiff T {a}) * cliffSign a T : K) else 0 := by
      rw [Finset.sum_eq_single (symmDiff T {a})]
      · rw [if_pos rfl]; split_ifs <;> simp
      · intro U _ hU; rw [if_neg hU, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hcomm : symmDiff (symmDiff T ({b} : Finset (Fin 8))) {a} =
        symmDiff (symmDiff T {a}) {b} := symmDiff_right_comm T {b} {a}
    rw [hs1, hs2, hcomm, cliffSign_toggle_ge hab.le, cliffSign_toggle_lt hab]
    split_ifs
    · push_cast; ring
    · ring
  rcases lt_or_gt_of_ne hij with h1 | h2
  · exact hlt h1
  · rw [add_comm]; exact hlt h2

lemma cliffGen_conj (K : Type*) [Field K] (i j : Fin 8) :
    cliffGen K i * cliffGen K j * cliffGen K i =
      (if i = j then (1 : K) else -1) • cliffGen K j := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, one_smul, cliffGen_mul_self, Matrix.one_mul]
  · rw [if_neg hij, neg_one_smul]
    have hanti : cliffGen K i * cliffGen K j = -(cliffGen K j * cliffGen K i) :=
      eq_neg_of_add_eq_zero_left (cliffGen_anticomm K hij)
    rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, cliffGen_mul_self, Matrix.mul_one]

/-- Basis element `γ_A = ∏_{i ∈ A, increasing} L_i` of the Clifford matrix algebra. -/
def cliffBasis (K : Type*) [Field K] (A : Finset (Fin 8)) :
    Matrix (Finset (Fin 8)) (Finset (Fin 8)) K :=
  ((A.sort (· ≤ ·)).map (cliffGen K)).prod

lemma cliffBasis_empty (K : Type*) [Field K] : cliffBasis K ∅ = 1 := by
  simp [cliffBasis]

lemma cliffBasis_apply_empty (K : Type*) [Field K] (A S : Finset (Fin 8)) :
    (S ≠ A → cliffBasis K A S ∅ = 0) ∧
    (cliffBasis K A A ∅ = 1 ∨ cliffBasis K A A ∅ = -1) := by
  have hlist : ∀ (l : List (Fin 8)),
      (∀ S, S ≠ l.foldr (fun i T => symmDiff T {i}) ∅ →
        ((l.map (cliffGen K)).prod) S ∅ = 0) ∧
      let T := l.foldr (fun i T => symmDiff T {i}) ∅
      ((l.map (cliffGen K)).prod) T ∅ = 1 ∨ ((l.map (cliffGen K)).prod) T ∅ = -1 := by
    intro l
    induction l with
    | nil =>
      refine ⟨fun S hS => by simp only [List.foldr_nil] at hS; simp [hS], Or.inl (by simp)⟩
    | cons i l ih =>
      let T0 : Finset (Fin 8) := l.foldr (fun j T => symmDiff T {j}) ∅
      have heval : ∀ S, ((cliffGen K i * (l.map (cliffGen K)).prod) S ∅) =
          (if S = symmDiff T0 {i} then (cliffSign i T0 : K) else 0) *
          ((l.map (cliffGen K)).prod) T0 ∅ := by
        intro S
        rw [Matrix.mul_apply, Finset.sum_eq_single T0]
        · rfl
        · intro U _ hU; rw [ih.1 U hU, mul_zero]
        · intro hm; exact False.elim (hm (Finset.mem_univ T0))
      have hsign : (cliffSign i T0 : K) = 1 ∨ (cliffSign i T0 : K) = -1 := by
        rcases Nat.even_or_odd (T0.filter (· < i)).card with he | ho
        · exact Or.inl (by simp [cliffSign, he.neg_one_pow])
        · exact Or.inr (by simp [cliffSign, ho.neg_one_pow])
      refine ⟨fun S hS => ?_, ?_⟩
      · change ((cliffGen K i * (l.map (cliffGen K)).prod) S ∅) = 0
        have hS' : S ≠ symmDiff T0 {i} := hS
        rw [heval, if_neg hS', zero_mul]
      · change ((cliffGen K i * (l.map (cliffGen K)).prod) (symmDiff T0 {i}) ∅) = 1 ∨
          ((cliffGen K i * (l.map (cliffGen K)).prod) (symmDiff T0 {i}) ∅) = -1
        rw [heval, if_pos rfl]
        rcases hsign with hs1 | hs2
        · rcases ih.2 with ht1 | ht2
          · exact Or.inl (by rw [hs1, ht1, one_mul])
          · exact Or.inr (by rw [hs1, ht2, one_mul])
        · rcases ih.2 with ht1 | ht2
          · exact Or.inr (by rw [hs2, ht1, mul_one])
          · exact Or.inl (by rw [hs2, ht2]; ring)
  have hfold : ∀ (l : List (Fin 8)), l.Nodup →
      l.foldr (fun i T => symmDiff T ({i} : Finset (Fin 8))) ∅ = l.toFinset := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, ih hl.2, List.toFinset_cons]
      ext x
      simp only [mem_symmDiff_singleton, Finset.mem_insert, List.mem_toFinset]
      by_cases hxi : x = i
      · subst hxi; simp [hl.1]
      · simp [hxi]
  have hA : (A.sort (· ≤ ·)).foldr (fun i T => symmDiff T ({i} : Finset (Fin 8))) ∅ = A := by
    rw [hfold _ (A.sort_nodup (· ≤ ·)), Finset.sort_toFinset]
  obtain ⟨h1, h2⟩ := hlist (A.sort (· ≤ ·))
  dsimp only at h2
  rw [hA] at h1 h2
  exact ⟨h1 S, h2⟩

lemma cliffGen_mul_cliffBasis (K : Type*) [Field K] (i : Fin 8) (A : Finset (Fin 8)) :
    ∃ ε : K, cliffGen K i * cliffBasis K A = ε • cliffBasis K (symmDiff A {i}) := by
  -- Commute `cliffGen K i` past all elements of `A.sort (· ≤ ·)` strictly less than `i`.
  have hlist : ∀ (l : List (Fin 8)), l.Pairwise (· < ·) →
      ∃ (ε : K) (l' : List (Fin 8)),
        l'.Pairwise (· < ·) ∧
        (∀ x, x ∈ l' ↔ (x ∈ l ↔ x ≠ i)) ∧
        cliffGen K i * (l.map (cliffGen K)).prod = ε • (l'.map (cliffGen K)).prod := by
    intro l hl
    induction l with
    | nil =>
      exact ⟨1, [i], List.pairwise_singleton _ _, fun x => by simp [eq_comm], by simp⟩
    | cons j l ih =>
      rw [List.pairwise_cons] at hl
      rcases lt_trichotomy i j with hij | rfl | hji
      · refine ⟨1, i :: j :: l, List.pairwise_cons.mpr ⟨fun x hx => ?_,
          List.pairwise_cons.mpr hl⟩, fun x => ?_, by simp⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hij
          · exact lt_trans hij (hl.1 x hx')
        · simp only [List.mem_cons]
          by_cases hxi : x = i
          · subst hxi
            have hnotin : x ∉ j :: l := by
              intro hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact lt_irrefl _ hij
              · exact lt_irrefl _ (lt_trans hij (hl.1 _ hm'))
            have hxj : x ≠ j := hij.ne
            have hxl : x ∉ l := fun hm => (lt_trans hij (hl.1 x hm)).ne rfl
            simp [hxj, hxl]
          · simp [hxi]
      · refine ⟨1, l, hl.2, fun x => ?_, ?_⟩
        · simp only [List.mem_cons]
          by_cases hxi : x = i
          · subst hxi
            have hnotin : x ∉ l := fun hm => lt_irrefl _ (hl.1 _ hm)
            simp [hnotin]
          · simp [hxi]
        · rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, cliffGen_mul_self,
            Matrix.one_mul, one_smul]
      · obtain ⟨ε, l', hl'p, hl'm, hprod⟩ := ih hl.2
        have hanti : cliffGen K i * cliffGen K j = -(cliffGen K j * cliffGen K i) :=
          eq_neg_of_add_eq_zero_left (cliffGen_anticomm K hji.ne')
        refine ⟨-ε, j :: l', List.pairwise_cons.mpr ⟨fun x hx => ?_, hl'p⟩, fun x => ?_, ?_⟩
        · rw [hl'm] at hx
          by_cases hxi : x = i
          · subst hxi; exact hji
          · exact hl.1 x (hx.mpr hxi)
        · simp only [List.mem_cons, hl'm]
          by_cases hxi : x = i
          · subst hxi; simp [hji.ne']
          · by_cases hxj : x = j
            · subst hxj; simp [hxi]
            · simp [hxi, hxj]
        · rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, hanti, Matrix.neg_mul,
            Matrix.mul_assoc, hprod, Matrix.mul_smul, neg_smul, List.map_cons, List.prod_cons]
  have hpw : (A.sort (· ≤ ·)).Pairwise (· < ·) := A.sortedLT_sort.pairwise
  obtain ⟨ε, l', hl'p, hl'm, hprod⟩ := hlist (A.sort (· ≤ ·)) hpw
  have hle : l'.Pairwise (· ≤ ·) := hl'p.imp fun h => le_of_lt h
  have hperm : l'.Perm ((symmDiff A {i}).sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hl'p.nodup (Finset.sort_nodup _ _)).mpr fun x => by
      rw [Finset.mem_sort, mem_symmDiff_singleton, hl'm, Finset.mem_sort]
  have hsort : l' = (symmDiff A {i}).sort (· ≤ ·) :=
    hperm.eq_of_pairwise' hle ((symmDiff A {i}).pairwise_sort (· ≤ ·))
  exact ⟨ε, by simpa only [cliffBasis, hsort] using hprod⟩

lemma cliffGen_conj_cliffBasis (K : Type*) [Field K] (i : Fin 8) (A : Finset (Fin 8)) :
    cliffGen K i * cliffBasis K A * cliffGen K i =
      ((-1 : K) ^ (A.erase i).card) • cliffBasis K A := by
  have hlist : ∀ (l : List (Fin 8)),
      cliffGen K i * (l.map (cliffGen K)).prod * cliffGen K i =
        ((-1 : K) ^ (l.filter (· ≠ i)).length) • (l.map (cliffGen K)).prod := by
    intro l
    induction l with
    | nil => simp [cliffGen_mul_self]
    | cons j l ih =>
      have hinsert : cliffGen K i * (cliffGen K j * (l.map (cliffGen K)).prod) * cliffGen K i =
          (cliffGen K i * cliffGen K j * cliffGen K i) *
          (cliffGen K i * (l.map (cliffGen K)).prod * cliffGen K i) := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc (cliffGen K i), cliffGen_mul_self, Matrix.one_mul]
      rw [List.map_cons, List.prod_cons, hinsert, cliffGen_conj, ih,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.filter_cons]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji, pow_succ']
  have hlen : ((A.sort (· ≤ ·)).filter (· ≠ i)).length = (A.erase i).card := by
    have hnd : ((A.sort (· ≤ ·)).filter (· ≠ i)).Nodup :=
      (A.sort_nodup (· ≤ ·)).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext x; simp [Finset.mem_erase, and_comm]
  simpa only [cliffBasis, hlen] using hlist (A.sort (· ≤ ·))

def cliffVec (K : Type*) [Field K] (u : Fin 8 → K) :
    Matrix (Finset (Fin 8)) (Finset (Fin 8)) K :=
  ∑ i : Fin 8, u i • cliffGen K i

lemma cliffVec_single (K : Type*) [Field K] (i : Fin 8) :
    cliffVec K (Pi.single i 1) = cliffGen K i := by
  simp only [cliffVec]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hm; exact False.elim (hm (Finset.mem_univ i))

lemma cliffVec_transpose (K : Type*) [Field K] (u : Fin 8 → K) :
    (cliffVec K u).transpose = cliffVec K u := by
  simp [cliffVec, Matrix.transpose_sum, cliffGen_transpose]

lemma cliffVec_linear (K : Type*) [Field K] (a b : K) (u v : Fin 8 → K) :
    cliffVec K (a • u + b • v) = a • cliffVec K u + b • cliffVec K v := by
  simp only [cliffVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

lemma cliffVec_anticomm (K : Type*) [Field K] (u v : Fin 8 → K) :
    cliffVec K u * cliffVec K v + cliffVec K v * cliffVec K u =
      ((2 : K) * dotProduct u v) • 1 := by
  have hexp : ∀ a b : Fin 8 → K,
      cliffVec K a * cliffVec K b =
        ∑ i : Fin 8, ∑ j : Fin 8, (a i * b j) • (cliffGen K i * cliffGen K j) := fun a b => by
    simp only [cliffVec, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [hexp u v, hexp v u]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hswap : (∑ i : Fin 8, ((∑ j : Fin 8, (u i * v j) • (cliffGen K i * cliffGen K j)) +
      (∑ j : Fin 8, (v j * u i) • (cliffGen K j * cliffGen K i)))) =
      ∑ i : Fin 8, ∑ j : Fin 8,
        (u i * v j) • (cliffGen K i * cliffGen K j + cliffGen K j * cliffGen K i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (v j) (u i), smul_add]
  rw [hswap]
  have hrow : ∀ i : Fin 8,
      (∑ j : Fin 8, (u i * v j) •
        (cliffGen K i * cliffGen K j + cliffGen K j * cliffGen K i)) =
      ((2 : K) * (u i * v i)) • (1 : Matrix (Finset (Fin 8)) (Finset (Fin 8)) K) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [cliffGen_mul_self, ← two_smul K (1 : Matrix _ _ K), smul_smul, mul_comm]
    · intro j _ hji; rw [cliffGen_anticomm K hji.symm, smul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ i))
  simp only [hrow, ← Finset.sum_smul, ← Finset.mul_sum, dotProduct]

lemma cliffVec_mul_self {K : Type*} [Field K] [CharZero K] (u : Fin 8 → K) :
    cliffVec K u * cliffVec K u = stdQ u • 1 := by
  have h := cliffVec_anticomm K u u
  have hdu : dotProduct u u = stdQ u := by
    simp only [dotProduct, stdQ]; exact Finset.sum_congr rfl fun i _ => (sq (u i)).symm
  rw [← two_smul K (cliffVec K u * cliffVec K u), hdu] at h
  ext S T
  have hST := congrFun (congrFun h S) T
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc] at hST
  exact mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0) hST

lemma cliffVec_conj {K : Type*} [Field K] [CharZero K] {u : Fin 8 → K} (hu : stdQ u ≠ 0)
    (v : Fin 8 → K) :
    cliffVec K u * cliffVec K v * cliffVec K u =
      (-stdQ u) • cliffVec K (stdRefl u *ᵥ v) := by
  have hanti : cliffVec K u * cliffVec K v =
      ((2 : K) * dotProduct u v) • 1 - cliffVec K v * cliffVec K u :=
    eq_sub_of_add_eq (cliffVec_anticomm K u v)
  rw [hanti, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    cliffVec_mul_self, Matrix.mul_smul, Matrix.mul_one, stdRefl_mulVec]
  have hlin : cliffVec K (v - ((2 : K) * (stdQ u)⁻¹ * dotProduct u v) • u) =
      cliffVec K v + (-(2 : K) * (stdQ u)⁻¹ * dotProduct u v) • cliffVec K u := by
    have := cliffVec_linear K 1 (-(2 : K) * (stdQ u)⁻¹ * dotProduct u v) v u
    simpa [sub_eq_add_neg, neg_mul] using this
  rw [hlin, smul_add, smul_smul]
  have hcoeff : (-stdQ u) * (-(2 : K) * (stdQ u)⁻¹ * dotProduct u v) =
      (2 : K) * dotProduct u v := by field_simp [hu]
  rw [hcoeff, neg_smul, sub_eq_add_neg, add_comm]

lemma card_symmDiff_singleton_parity (A : Finset (Fin 8)) (i : Fin 8) :
    Even (symmDiff A {i}).card ↔ ¬ Even A.card := by
  by_cases hi : i ∈ A
  · have hA : A = insert i (symmDiff A {i}) := by
      ext x; simp only [Finset.mem_insert, mem_symmDiff_singleton]
      by_cases hxi : x = i
      · subst hxi; simp [hi]
      · simp [hxi]
    have hnot : i ∉ symmDiff A {i} := by simp [mem_symmDiff_singleton, hi]
    have hc : A.card = (symmDiff A {i}).card + 1 := by
      conv_lhs => rw [hA]
      exact Finset.card_insert_of_notMem hnot
    rw [hc, Nat.even_add_one, not_not]
  · have hA : symmDiff A {i} = insert i A := by
      ext x; simp only [Finset.mem_insert, mem_symmDiff_singleton]
      by_cases hxi : x = i
      · subst hxi; simp [hi]
      · simp [hxi]
    rw [hA, Finset.card_insert_of_notMem hi, Nat.even_add_one]

lemma cliffVec_list_basis_decomp {K : Type*} [Field K] (us : List (Fin 8 → K)) :
    ∃ c : Finset (Fin 8) → K,
      (∀ A, c A ≠ 0 → (Even A.card ↔ Even us.length)) ∧
      (us.map (cliffVec K)).prod = ∑ A : Finset (Fin 8), c A • cliffBasis K A := by
  induction us with
  | nil =>
    refine ⟨fun A => if A = ∅ then 1 else 0, ?_, ?_⟩
    · intro A hA
      have hAe : A = ∅ := by by_contra hne; exact hA (if_neg hne)
      subst hAe; simp
    · simp [cliffBasis_empty]
  | cons u us ih =>
    obtain ⟨c, hcpar, hcprod⟩ := ih
    choose ε hε using fun (i : Fin 8) (A : Finset (Fin 8)) => cliffGen_mul_cliffBasis K i A
    let c' : Finset (Fin 8) → K := fun B =>
      ∑ i : Fin 8, u i * c (symmDiff B {i}) * ε i (symmDiff B {i})
    refine ⟨c', ?_, ?_⟩
    · intro B hB
      obtain ⟨i, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB
      have hcnz : c (symmDiff B {i}) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul hterm)
      have hp := hcpar (symmDiff B {i}) hcnz
      rw [card_symmDiff_singleton_parity] at hp
      rw [List.length_cons, Nat.even_add_one]
      tauto
    · rw [List.map_cons, List.prod_cons, hcprod, cliffVec, Matrix.sum_mul]
      simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hε, smul_smul]
      have hinner : ∀ i : Fin 8,
          (∑ A : Finset (Fin 8), (u i * (c A * ε i A)) • cliffBasis K (symmDiff A {i})) =
          ∑ B : Finset (Fin 8),
            (u i * c (symmDiff B {i}) * ε i (symmDiff B {i})) • cliffBasis K B := by
        intro i
        refine Finset.sum_bij (fun A _ => symmDiff A {i})
          (fun _ _ => Finset.mem_univ _)
          (fun A₁ _ A₂ _ h => by
            have := congrArg (fun X => symmDiff X ({i} : Finset (Fin 8))) h
            simpa only [symmDiff_singleton_invol] using this)
          (fun B _ => ⟨symmDiff B {i}, Finset.mem_univ _, symmDiff_singleton_invol B i⟩)
          (fun A _ => by rw [symmDiff_singleton_invol, mul_assoc])
      calc ∑ i : Fin 8, ∑ A : Finset (Fin 8),
              (c A * (u i * (ε i A : K))) • cliffBasis K (symmDiff A {i})
          = ∑ i : Fin 8, ∑ A : Finset (Fin 8),
              (u i * (c A * (ε i A : K))) • cliffBasis K (symmDiff A {i}) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A _ => by
              rw [mul_left_comm]
        _ = ∑ i : Fin 8, ∑ B : Finset (Fin 8),
              (u i * c (symmDiff B {i}) * (ε i (symmDiff B {i}) : K)) • cliffBasis K B :=
            Finset.sum_congr rfl fun i _ => hinner i
        _ = ∑ B : Finset (Fin 8), c' B • cliffBasis K B := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun B _ => by simp only [c', Finset.sum_smul]

/-- Crucial spinor well-definedness theorem: if an even product of reflections is `1`, the
product of their quadratic norms is a square in `K`. -/
lemma isSquare_prod_stdQ_of_refl_prod_eq_one {K : Type*} [Field K] [CharZero K]
    (us : List (Fin 8 → K)) (hus : ∀ u ∈ us, stdQ u ≠ 0)
    (heven : Even us.length) (hprod : (us.map stdRefl).prod = 1) :
    ∃ s : K, s ^ 2 = (us.map stdQ).prod := by
  let U : Matrix (Finset (Fin 8)) (Finset (Fin 8)) K := (us.map (cliffVec K)).prod
  let P : K := (us.map stdQ).prod
  have hPnz : P ≠ 0 := List.prod_ne_zero fun h0 => by
    obtain ⟨u, hu, hu0⟩ := List.mem_map.mp h0
    exact hus u hu hu0
  have hnorm : ∀ (ls : List (Fin 8 → K)),
      (ls.map (cliffVec K)).prod * ((ls.map (cliffVec K)).prod).transpose =
        (ls.map stdQ).prod • 1 := by
    intro ls
    induction ls with
    | nil => simp
    | cons u ls ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, cliffVec_transpose]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((ls.map (cliffVec K)).prod), ih,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, cliffVec_mul_self, smul_smul, mul_comm]
  have hconj : ∀ (ls : List (Fin 8 → K)), (∀ u ∈ ls, stdQ u ≠ 0) →
      ∀ (v : Fin 8 → K),
        (ls.map (cliffVec K)).prod * cliffVec K v * ((ls.map (cliffVec K)).prod).transpose =
          ((-1 : K) ^ ls.length * (ls.map stdQ).prod) •
            cliffVec K ((ls.map stdRefl).prod *ᵥ v) := by
    intro ls hls v
    induction ls with
    | nil => simp
    | cons u ls ih =>
      have hu : stdQ u ≠ 0 := hls u List.mem_cons_self
      have hls' : ∀ w ∈ ls, stdQ w ≠ 0 := fun w hw => hls w (List.mem_cons_of_mem u hw)
      simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, cliffVec_transpose,
        List.length_cons]
      have hassoc : cliffVec K u * (ls.map (cliffVec K)).prod * cliffVec K v *
          ((ls.map (cliffVec K)).prod.transpose * cliffVec K u) =
          cliffVec K u * ((ls.map (cliffVec K)).prod * cliffVec K v *
            (ls.map (cliffVec K)).prod.transpose) * cliffVec K u := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, ih hls', Matrix.mul_smul, Matrix.smul_mul, cliffVec_conj hu, smul_smul,
        Matrix.mulVec_mulVec]
      congr 1; rw [pow_succ]; ring
  have hcomm : ∀ i : Fin 8, cliffGen K i * U * cliffGen K i = U := by
    intro i
    have hc := hconj us hus (Pi.single i 1)
    rw [Even.neg_one_pow heven, one_mul, hprod, Matrix.one_mulVec, cliffVec_single] at hc
    change U * cliffGen K i * U.transpose = P • cliffGen K i at hc
    have hmul := congrArg (· * U) hc
    have hnormT : U.transpose * U = P • 1 := by
      have hrev : U.transpose = (us.reverse.map (cliffVec K)).prod := by
        clear * -
        induction us with
        | nil => simp [U]
        | cons u ls ih =>
          have hsn : ((ls.reverse ++ [u]).map (cliffVec K)).prod =
              (ls.reverse.map (cliffVec K)).prod * cliffVec K u := by
            simp [List.map_append, List.prod_append]
          change ((cliffVec K u * (ls.map (cliffVec K)).prod)).transpose = _
          rw [Matrix.transpose_mul, cliffVec_transpose, ih, List.reverse_cons, hsn]
      have hn := hnorm us.reverse
      have hpr : (us.reverse.map stdQ).prod = P := by
        simp [P, List.map_reverse, List.prod_reverse]
      rw [← hrev, Matrix.transpose_transpose, hpr] at hn
      exact hn
    simp only [Matrix.mul_assoc, hnormT, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul] at hmul
    have hUL : U * cliffGen K i = cliffGen K i * U := by
      ext S T
      have hST := congrFun (congrFun hmul S) T
      simp only [Matrix.smul_apply, smul_eq_mul] at hST
      exact mul_left_cancel₀ hPnz hST
    rw [← hUL, Matrix.mul_assoc, cliffGen_mul_self, Matrix.mul_one]
  obtain ⟨c, hcpar, hUsum⟩ := cliffVec_list_basis_decomp us
  have hc_zero : ∀ A : Finset (Fin 8), A ≠ ∅ → c A = 0 := by
    intro A hAne
    by_contra hcnz
    have hAeven : Even A.card := (hcpar A hcnz).mpr heven
    obtain ⟨i, hiA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
    have hodd : Odd (A.erase i).card := by
      have hcard : (A.erase i).card + 1 = A.card := Finset.card_erase_add_one hiA
      obtain ⟨m, hm⟩ := hAeven
      have hodd' : ¬ Even (A.erase i).card := by
        intro ⟨r, hr⟩; omega
      exact Nat.not_even_iff_odd.mp hodd'
    have hUsum' : U = ∑ B : Finset (Fin 8), c B • cliffBasis K B := hUsum
    have hconjU : cliffGen K i * U * cliffGen K i =
        ∑ B : Finset (Fin 8), (c B * (-1 : K) ^ (B.erase i).card) • cliffBasis K B := by
      rw [hUsum', Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, cliffGen_conj_cliffBasis, smul_smul]
    have heq := hcomm i
    rw [hconjU] at heq
    conv_rhs at heq => rw [hUsum']
    have hentry := congrFun (congrFun heq A) ∅
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hentry
    rw [Finset.sum_eq_single A, Finset.sum_eq_single A] at hentry
    · rw [Odd.neg_one_pow hodd] at hentry
      have hbnz : cliffBasis K A A ∅ ≠ 0 := by
        rcases (cliffBasis_apply_empty K A A).2 with h1 | h2
        · rw [h1]; exact one_ne_zero
        · rw [h2]; exact neg_ne_zero.mpr one_ne_zero
      have hcc : c A * (-1) = c A := mul_right_cancel₀ hbnz hentry
      exact hcnz ((mul_eq_zero.mp (show (2 : K) * c A = 0 by linear_combination -hcc)).resolve_left
        two_ne_zero)
    · intro B _ hBA; rw [(cliffBasis_apply_empty K B A).1 hBA.symm, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ A))
    · intro B _ hBA; rw [(cliffBasis_apply_empty K B A).1 hBA.symm, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ A))
  have hUscalar : U = c ∅ • 1 := by
    change (us.map (cliffVec K)).prod = c ∅ • 1
    rw [hUsum, Finset.sum_eq_single ∅, cliffBasis_empty]
    · intro A _ hA; rw [hc_zero A hA, zero_smul]
    · intro hm; exact False.elim (hm (Finset.mem_univ ∅))
  have hUU : U * U.transpose = P • 1 := hnorm us
  rw [hUscalar, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, ← sq] at hUU
  refine ⟨c ∅, ?_⟩
  have h00 := congrFun (congrFun hUU ∅) ∅
  simpa [Matrix.smul_apply, Matrix.one_apply] using h00

lemma list_prod_stdQ_ne_zero {K : Type*} [Field K] {us : List (Fin 8 → K)}
    (hus : ∀ u ∈ us, stdQ u ≠ 0) : (us.map stdQ).prod ≠ 0 :=
  List.prod_ne_zero fun h0 => by
    obtain ⟨u, hu, hu0⟩ := List.mem_map.mp h0
    exact hus u hu hu0

lemma sqMk_prod_stdQ_unique {K : Type*} [Field K] [CharZero K]
    {us₁ us₂ : List (Fin 8 → K)}
    (h₁ : ∀ u ∈ us₁, stdQ u ≠ 0) (h₂ : ∀ u ∈ us₂, stdQ u ≠ 0)
    (he₁ : Even us₁.length) (he₂ : Even us₂.length)
    (hp : (us₁.map stdRefl).prod = (us₂.map stdRefl).prod) :
    sqMk (list_prod_stdQ_ne_zero h₁) = sqMk (list_prod_stdQ_ne_zero h₂) := by
  let us := us₁ ++ us₂.reverse
  have hus : ∀ u ∈ us, stdQ u ≠ 0 := fun u hu => by
    rcases List.mem_append.mp hu with hu1 | hu2
    · exact h₁ u hu1
    · exact h₂ u (List.mem_reverse.mp hu2)
  have heven : Even us.length := by
    rw [List.length_append, List.length_reverse]; exact he₁.add he₂
  have hcancel : ∀ (ls : List (Fin 8 → K)), (∀ u ∈ ls, stdQ u ≠ 0) →
      (ls.map stdRefl).prod * (ls.reverse.map stdRefl).prod = 1 := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons u ls ih =>
      have hsn : ((u :: ls).reverse.map stdRefl).prod =
          (ls.reverse.map stdRefl).prod * stdRefl u := by
        simp [List.reverse_cons, List.map_append, List.prod_append]
      rw [List.map_cons, List.prod_cons, hsn]
      calc stdRefl u * (ls.map stdRefl).prod * ((ls.reverse.map stdRefl).prod * stdRefl u)
          = stdRefl u * ((ls.map stdRefl).prod * (ls.reverse.map stdRefl).prod) * stdRefl u := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [ih (fun v hv => hls v (List.mem_cons_of_mem u hv)), Matrix.mul_one,
                stdRefl_mul_self (hls u List.mem_cons_self)]
  have hprod1 : (us.map stdRefl).prod = 1 := by
    rw [List.map_append, List.prod_append, hp]; exact hcancel us₂ h₂
  obtain ⟨s, hs⟩ := isSquare_prod_stdQ_of_refl_prod_eq_one us hus heven hprod1
  rw [List.map_append, List.prod_append, List.map_reverse, List.prod_reverse] at hs
  exact (sqMk_eq_iff _ _).mpr ⟨s, hs⟩

noncomputable def stdSpinorNorm (K : Type*) [Field K] [CharZero K]
    (h : Matrix (Fin 8) (Fin 8) K) (hh : IsStdSO h) : Kˣ ⧸ sqSubgroup K :=
  sqMk (list_prod_stdQ_ne_zero (Classical.choose_spec (exists_stdRefl_list hh)).1)

lemma stdSpinorNorm_eq_of_list {K : Type*} [Field K] [CharZero K]
    {h : Matrix (Fin 8) (Fin 8) K} (hh : IsStdSO h)
    {us : List (Fin 8 → K)} (hus : ∀ u ∈ us, stdQ u ≠ 0)
    (heven : Even us.length) (hprod : (us.map stdRefl).prod = h) :
    stdSpinorNorm K h hh = sqMk (list_prod_stdQ_ne_zero hus) := by
  have hspec := Classical.choose_spec (exists_stdRefl_list hh)
  exact sqMk_prod_stdQ_unique hspec.1 hus hspec.2.1 heven (hspec.2.2.trans hprod.symm)

lemma isStdSO_one (K : Type*) [Field K] : IsStdSO (1 : Matrix (Fin 8) (Fin 8) K) :=
  ⟨by simp, by simp⟩

lemma isStdSO_mul {K : Type*} [Field K] {h₁ h₂ : Matrix (Fin 8) (Fin 8) K}
    (hh₁ : IsStdSO h₁) (hh₂ : IsStdSO h₂) : IsStdSO (h₁ * h₂) :=
  ⟨by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h₁.transpose,
        hh₁.1, Matrix.one_mul, hh₂.1],
   by rw [Matrix.det_mul, hh₁.2, hh₂.2, mul_one]⟩

lemma isStdSO_two_refl {K : Type*} [Field K] [CharZero K] {u v : Fin 8 → K}
    (hu : stdQ u ≠ 0) (hv : stdQ v ≠ 0) : IsStdSO (stdRefl u * stdRefl v) :=
  ⟨by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (stdRefl u).transpose,
        stdRefl_orth_mat hu, Matrix.one_mul, stdRefl_orth_mat hv],
   by rw [Matrix.det_mul, stdRefl_det hu, stdRefl_det hv]; ring⟩

lemma stdSpinorNorm_one (K : Type*) [Field K] [CharZero K] :
    stdSpinorNorm K 1 (isStdSO_one K) = 1 := by
  rw [stdSpinorNorm_eq_of_list (isStdSO_one K) (us := []) (by simp) Even.zero (by simp)]
  exact sqMk_one K

lemma stdSpinorNorm_mul {K : Type*} [Field K] [CharZero K]
    {h₁ h₂ : Matrix (Fin 8) (Fin 8) K} (hh₁ : IsStdSO h₁) (hh₂ : IsStdSO h₂) :
    stdSpinorNorm K (h₁ * h₂) (isStdSO_mul hh₁ hh₂) =
      stdSpinorNorm K h₁ hh₁ * stdSpinorNorm K h₂ hh₂ := by
  obtain ⟨us₁, hus₁, he₁, hp₁⟩ := exists_stdRefl_list hh₁
  obtain ⟨us₂, hus₂, he₂, hp₂⟩ := exists_stdRefl_list hh₂
  have hus : ∀ u ∈ us₁ ++ us₂, stdQ u ≠ 0 := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact hus₁ u h
    · exact hus₂ u h
  rw [stdSpinorNorm_eq_of_list hh₁ hus₁ he₁ hp₁,
    stdSpinorNorm_eq_of_list hh₂ hus₂ he₂ hp₂,
    stdSpinorNorm_eq_of_list (isStdSO_mul hh₁ hh₂) hus
      (by rw [List.length_append]; exact he₁.add he₂)
      (by rw [List.map_append, List.prod_append, hp₁, hp₂])]
  have hpr : ((us₁ ++ us₂).map stdQ).prod = (us₁.map stdQ).prod * (us₂.map stdQ).prod := by
    rw [List.map_append, List.prod_append]
  rw [← sqMk_mul]
  change QuotientGroup.mk _ = QuotientGroup.mk _; congr 1; apply Units.ext; exact hpr

lemma stdSpinorNorm_two_refl {K : Type*} [Field K] [CharZero K]
    {u v : Fin 8 → K} (hu : stdQ u ≠ 0) (hv : stdQ v ≠ 0) :
    stdSpinorNorm K (stdRefl u * stdRefl v) (isStdSO_two_refl hu hv) =
      sqMk (mul_ne_zero hu hv) := by
  have hus : ∀ w ∈ [u, v], stdQ w ≠ 0 := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · exact hu
    · rcases List.mem_cons.mp hw1 with rfl | hw2
      · exact hv
      · cases hw2
  rw [stdSpinorNorm_eq_of_list (isStdSO_two_refl hu hv) hus (by exact ⟨1, rfl⟩) (by simp)]
  change QuotientGroup.mk _ = QuotientGroup.mk _; congr 1; apply Units.ext; simp

lemma stdSpinorNorm_map {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (σ : K →+* L) {h : Matrix (Fin 8) (Fin 8) K} (hh : IsStdSO h)
    (hhL : IsStdSO (h.map σ)) :
    stdSpinorNorm L (h.map σ) hhL = sqMap σ (stdSpinorNorm K h hh) := by
  obtain ⟨us, hus, heven, hprod⟩ := exists_stdRefl_list hh
  let usL : List (Fin 8 → L) := us.map (fun u => σ ∘ u)
  have hqmap : ∀ u : Fin 8 → K, stdQ (σ ∘ u) = σ (stdQ u) := fun u => by simp [stdQ]
  have husL : ∀ v ∈ usL, stdQ v ≠ 0 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [hqmap]; exact (map_ne_zero σ).mpr (hus u hu)
  have hevenL : Even usL.length := by simpa [usL] using heven
  have hprodL : (usL.map stdRefl).prod = h.map σ := by
    rw [← hprod]
    clear * -
    induction us with
    | nil => ext a b; by_cases hab : a = b <;> simp [usL, hab]
    | cons u ls ih =>
      have hmm : ∀ A B : Matrix (Fin 8) (Fin 8) K, (A * B).map σ = A.map σ * B.map σ :=
        fun A B => by ext a b; simp [Matrix.mul_apply]
      simp only [usL, List.map_cons, List.prod_cons, hmm, stdRefl_map]
      congr 1
  rw [stdSpinorNorm_eq_of_list hh hus heven hprod,
    stdSpinorNorm_eq_of_list hhL husL hevenL hprodL, sqMap_sqMk]
  change QuotientGroup.mk _ = QuotientGroup.mk _; congr 1; apply Units.ext
  have hpr_map : ∀ ls : List (Fin 8 → K),
      ((ls.map (fun u => σ ∘ u)).map stdQ).prod = σ (ls.map stdQ).prod := fun ls => by
    induction ls with
    | nil => simp
    | cons u ls ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, hqmap]
      rw [ih]
  exact hpr_map us

lemma stdSpinorNorm_rat_pos {h : Matrix (Fin 8) (Fin 8) ℚ} (hh : IsStdSO h) :
    ∃ (q : ℚ) (hq : 0 < q), stdSpinorNorm ℚ h hh = sqMk hq.ne' := by
  obtain ⟨us, hus, heven, hprod⟩ := exists_stdRefl_list hh
  have hpos : 0 < (us.map stdQ).prod := List.prod_pos fun r hr => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have hnn : 0 ≤ stdQ u := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
    exact lt_of_le_of_ne hnn (hus u hu).symm
  exact ⟨(us.map stdQ).prod, hpos, stdSpinorNorm_eq_of_list hh hus heven hprod⟩

lemma conj_isStdSO_of_mem_soE8Z {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
    (g : soE8Z.points K) :
    IsStdSO (e8PField K * g.1.val * e8PInvMat K) :=
  (isE8SO_iff_conj_isStdSO (2 : K)⁻¹ (two_mul_inv_two K) g.1.val).mp
    ((mem_soE8Z_points_iff_field g.1).mp g.2)

/-- The spinor norm homomorphism `θ_K : SO(E_8)(K) →* Kˣ / (Kˣ)²`. -/
noncomputable def spinorNorm (K : Type) [Field K] [CharZero K] [Algebra ℚ K] :
    soE8Z.points K →* (Kˣ ⧸ sqSubgroup K) where
  toFun := fun g => stdSpinorNorm K (e8PField K * g.1.val * e8PInvMat K)
    (conj_isStdSO_of_mem_soE8Z g)
  map_one' := by
    have heq : e8PField K * (1 : soE8Z.points K).1.val * e8PInvMat K = 1 := by
      change e8PMat K (2 : K)⁻¹ * 1 * e8PInvMat K = 1
      rw [Matrix.mul_one, e8PMat_mul_inv _ (two_mul_inv_two K)]
    have hcongr : ∀ (A B : Matrix (Fin 8) (Fin 8) K) (hA : IsStdSO A) (hB : IsStdSO B),
        A = B → stdSpinorNorm K A hA = stdSpinorNorm K B hB := by
      rintro A _ hA hB rfl; rfl
    rw [hcongr _ 1 _ (isStdSO_one K) heq, stdSpinorNorm_one]
  map_mul' := fun g₁ g₂ => by
    have heq : e8PField K * (g₁ * g₂).1.val * e8PInvMat K =
        (e8PField K * g₁.1.val * e8PInvMat K) * (e8PField K * g₂.1.val * e8PInvMat K) := by
      change e8PMat K (2 : K)⁻¹ * (g₁.1.val * g₂.1.val) * e8PInvMat K =
        (e8PMat K (2 : K)⁻¹ * g₁.1.val * e8PInvMat K) *
        (e8PMat K (2 : K)⁻¹ * g₂.1.val * e8PInvMat K)
      simp only [Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc (e8PInvMat K), e8PInvMat_mul _ (two_mul_inv_two K), Matrix.one_mul]
    have hcongr : ∀ (A B : Matrix (Fin 8) (Fin 8) K) (hA : IsStdSO A) (hB : IsStdSO B),
        A = B → stdSpinorNorm K A hA = stdSpinorNorm K B hB := by
      rintro A _ hA hB rfl; rfl
    rw [hcongr _ _ _ (isStdSO_mul (conj_isStdSO_of_mem_soE8Z g₁) (conj_isStdSO_of_mem_soE8Z g₂))
      heq, stdSpinorNorm_mul]

lemma spinorNorm_map {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra ℚ K] [Algebra ℚ L] (σ : K →+* L) (g : soE8Z.points K) :
    spinorNorm L ⟨Matrix.GeneralLinearGroup.map σ g.1,
      gl_map_mem_points σ (Subsingleton.elim _ _) soE8Z g.1 g.2⟩ =
      sqMap σ (spinorNorm K g) := by
  have hmm : ∀ A B : Matrix (Fin 8) (Fin 8) K, (A * B).map σ = A.map σ * B.map σ :=
    fun A B => by ext a b; simp [Matrix.mul_apply]
  have hP : (e8PField K).map σ = e8PField L := by
    ext a b; change σ ((2 : K)⁻¹ * (e8TwoPInt a b : K)) = (2 : L)⁻¹ * (e8TwoPInt a b : L)
    rw [map_mul, map_inv₀, map_ofNat, map_intCast]
  have hPI : (e8PInvMat K).map σ = e8PInvMat L := by
    ext a b; simp [e8PInvMat]
  have heq : (e8PField K * g.1.val * e8PInvMat K).map σ =
      e8PField L * (Matrix.GeneralLinearGroup.map σ g.1).val * e8PInvMat L := by
    rw [hmm, hmm, hP, hPI]; rfl
  have hLSO : IsStdSO (e8PField L * (Matrix.GeneralLinearGroup.map σ g.1).val * e8PInvMat L) :=
    conj_isStdSO_of_mem_soE8Z ⟨Matrix.GeneralLinearGroup.map σ g.1,
      gl_map_mem_points σ (Subsingleton.elim _ _) soE8Z g.1 g.2⟩
  change stdSpinorNorm L _ hLSO = sqMap σ (stdSpinorNorm K _ (conj_isStdSO_of_mem_soE8Z g))
  rw [← stdSpinorNorm_map σ (conj_isStdSO_of_mem_soE8Z g) (heq.symm ▸ hLSO)]
  generalize_proofs h1
  revert h1; rw [heq]; intro _; rfl

/-! ### Section 6: Integral split-hyperbolic spinor norm over Z_l (all primes l) and Z[1/p] -/

def hypQ (m : ℕ) {R : Type*} [CommRing R] (x : Fin m × Bool → R) : R :=
  ∑ i : Fin m, x (i, false) * x (i, true)

def hypB (m : ℕ) {R : Type*} [CommRing R] (x y : Fin m × Bool → R) : R :=
  ∑ i : Fin m, (x (i, false) * y (i, true) + x (i, true) * y (i, false))

lemma hypQ_add (m : ℕ) {R : Type*} [CommRing R] (x y : Fin m × Bool → R) :
    hypQ m (x + y) = hypQ m x + hypQ m y + hypB m x y := by
  simp only [hypQ, hypB, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hypQ_sub (m : ℕ) {R : Type*} [CommRing R] (x y : Fin m × Bool → R) :
    hypQ m (x - y) = hypQ m x + hypQ m y - hypB m x y := by
  simp only [hypQ, hypB, Pi.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hypQ_smul (m : ℕ) {R : Type*} [CommRing R] (c : R) (x : Fin m × Bool → R) :
    hypQ m (c • x) = c ^ 2 * hypQ m x := by
  simp only [hypQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hypB_comm (m : ℕ) {R : Type*} [CommRing R] (x y : Fin m × Bool → R) :
    hypB m x y = hypB m y x :=
  Finset.sum_congr rfl fun i _ => by ring

lemma hypB_self (m : ℕ) {R : Type*} [CommRing R] (x : Fin m × Bool → R) :
    hypB m x x = 2 * hypQ m x := by
  simp only [hypB, hypQ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hypB_pres (m : ℕ) {R : Type*} [CommRing R] {A : Matrix (Fin m × Bool) (Fin m × Bool) R}
    (hA : ∀ x, hypQ m (A *ᵥ x) = hypQ m x) (x y : Fin m × Bool → R) :
    hypB m (A *ᵥ x) (A *ᵥ y) = hypB m x y := by
  have h1 := hA (x + y)
  rw [Matrix.mulVec_add, hypQ_add, hypQ_add, hA x, hA y] at h1
  linear_combination h1

def hypSwap (m : ℕ) (R : Type*) [CommRing R] : Matrix (Fin m × Bool) (Fin m × Bool) R :=
  Matrix.of fun p q => if p = (q.1, !q.2) then 1 else 0

lemma hypSwap_mul_self (m : ℕ) (R : Type*) [CommRing R] :
    hypSwap m R * hypSwap m R = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, hypSwap, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (j, !b)]
  · simp
  · intro u _ hu; rw [if_neg hu, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma hypB_eq_dotProduct (m : ℕ) {R : Type*} [CommRing R] (x y : Fin m × Bool → R) :
    hypB m x y = dotProduct x (hypSwap m R *ᵥ y) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, hypB]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmv : ∀ (b : Bool), (hypSwap m R *ᵥ y) (i, b) = y (i, !b) := fun b => by
    simp only [Matrix.mulVec, dotProduct, hypSwap, Matrix.of_apply]
    rw [Finset.sum_eq_single (i, !b)]
    · simp
    · rintro ⟨j, c⟩ _ hne
      have hp : (i, b) ≠ (j, !c) := fun h => hne (by cases h; simp)
      rw [if_neg hp, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hmv false, hmv true]; simp; ring

/-- Integral reflection in `v : Fin m × Bool → R` when `u * hypQ m v = 1`. -/
def hypReflInt {m : ℕ} {R : Type*} [CommRing R] (v : Fin m × Bool → R) (u : R) :
    Matrix (Fin m × Bool) (Fin m × Bool) R :=
  1 - u • Matrix.vecMulVec v (fun p => v (p.1, !p.2))

lemma hypReflInt_mulVec {m : ℕ} {R : Type*} [CommRing R] (v : Fin m × Bool → R) (u : R)
    (x : Fin m × Bool → R) :
    hypReflInt v u *ᵥ x = x - (u * hypB m v x) • v := by
  simp only [hypReflInt, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, smul_smul]
  have hd : dotProduct (fun p : Fin m × Bool => v (p.1, !p.2)) x = hypB m v x := by
    simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, hypB]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [hd]

lemma hypQ_hypReflInt {m : ℕ} {R : Type*} [CommRing R] {v : Fin m × Bool → R} {u : R}
    (hu : u * hypQ m v = 1) (x : Fin m × Bool → R) :
    hypQ m (hypReflInt v u *ᵥ x) = hypQ m x := by
  rw [hypReflInt_mulVec, hypQ_sub, hypQ_smul]
  have hb : hypB m x ((u * hypB m v x) • v) = u * hypB m v x * hypB m v x := by
    simp only [hypB, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hb]
  linear_combination (u * (hypB m v x) ^ 2) * hu

lemma hypReflInt_mul_self {m : ℕ} {R : Type*} [CommRing R] {v : Fin m × Bool → R} {u : R}
    (hu : u * hypQ m v = 1) : hypReflInt v u * hypReflInt v u = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  conv_lhs => arg 2; rw [hypReflInt_mulVec]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hypReflInt_mulVec, hypReflInt_mulVec, hypB_self]
  have h2 : u * (2 * hypQ m v) = 2 := by linear_combination 2 * hu
  rw [h2]
  ext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Eichler transvection on `H ⊕ H^m`, defined over any commutative ring `R`. -/
def eichlerMat {m : ℕ} {R : Type*} [CommRing R] (z : Fin m × Bool → R) :
    Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) R :=
  Matrix.of fun p q =>
    (if p = q then 1 else 0) +
    if p = (0, false) then
      if q = (0, true) then -hypQ m z
      else if hq : q.1 ≠ 0 then -z (q.1.pred hq, !q.2)
      else 0
    else if hp : p.1 ≠ 0 then
      if q = (0, true) then z (p.1.pred hp, p.2) else 0
    else 0

lemma eichlerMat_mulVec {m : ℕ} {R : Type*} [CommRing R] (z : Fin m × Bool → R)
    (x : Fin (m + 1) × Bool → R) :
    (eichlerMat z *ᵥ x) (0, false) =
      x (0, false) - x (0, true) * hypQ m z - hypB m z (fun q => x (q.1.succ, q.2)) ∧
    (eichlerMat z *ᵥ x) (0, true) = x (0, true) ∧
    ∀ (i : Fin m) (b : Bool),
      (eichlerMat z *ᵥ x) (i.succ, b) = x (i.succ, b) + x (0, true) * z (i, b) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, eichlerMat, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib]
    have h1 : (∑ q : Fin (m + 1) × Bool,
        (if ((0 : Fin (m + 1)), false) = q then (1 : R) else 0) * x q) = x (0, false) := by
      rw [Finset.sum_eq_single (0, false)]
      · simp
      · intro q _ hq; rw [if_neg hq.symm, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [h1, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool]
    have h0f : ¬ ((0 : Fin (m + 1)) ≠ 0) := not_not.mpr rfl
    have hst : ∀ (i : Fin m) (b : Bool), ¬ ((i.succ, b) = ((0 : Fin (m + 1)), true)) :=
      fun i _ h => Fin.succ_ne_zero i (congrArg Prod.fst h)
    simp only [↓reduceIte, Prod.mk.injEq, true_and, Bool.false_eq_true, h0f, ↓reduceDIte,
      zero_mul, hst, Fin.pred_succ, Fintype.sum_bool, Bool.not_false, Bool.not_true, hypB]
    have hsum : (∑ i : Fin m,
        ((if h : i.succ ≠ 0 then -z (i, false) else 0) * x (i.succ, true) +
         (if h : i.succ ≠ 0 then -z (i, true) else 0) * x (i.succ, false))) =
        -(∑ i : Fin m, (z (i, false) * x (i.succ, true) + z (i, true) * x (i.succ, false))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dif_pos (Fin.succ_ne_zero i), dif_pos (Fin.succ_ne_zero i)]; ring
    rw [hsum]; ring
  · simp only [Matrix.mulVec, dotProduct, eichlerMat, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib]
    have h1 : (∑ q : Fin (m + 1) × Bool, (if (0, true) = q then 1 else 0) * x q) = x (0, true) := by
      rw [Finset.sum_eq_single (0, true)]
      · simp
      · intro q _ hq; rw [if_neg hq.symm, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have h2 : (∑ q : Fin (m + 1) × Bool,
        (if ((0 : Fin (m + 1)), true) = (0, false) then
          if q = (0, true) then -hypQ m z
          else if hq : q.1 ≠ 0 then -z (q.1.pred hq, !q.2) else 0
        else if hp : ((0 : Fin (m + 1)), true).1 ≠ 0 then
          if q = (0, true) then z (((0 : Fin (m + 1)), true).1.pred hp, true) else 0
        else 0) * x q) = 0 := by simp
    rw [h1, h2, add_zero]
  · intro i b
    simp only [Matrix.mulVec, dotProduct, eichlerMat, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib]
    have h1 : (∑ q : Fin (m + 1) × Bool, (if (i.succ, b) = q then 1 else 0) * x q) =
        x (i.succ, b) := by
      rw [Finset.sum_eq_single (i.succ, b)]
      · simp
      · intro q _ hq; rw [if_neg hq.symm, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hne : (i.succ, b) ≠ ((0 : Fin (m + 1)), false) :=
      fun h => Fin.succ_ne_zero i (congrArg Prod.fst h)
    rw [h1, Finset.sum_eq_single (0, true)]
    · simp [hne, Fin.succ_ne_zero, mul_comm]
    · intro q _ hq; simp [hne, Fin.succ_ne_zero, hq]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma hypQ_eichlerMat {m : ℕ} {R : Type*} [CommRing R] (z : Fin m × Bool → R)
    (x : Fin (m + 1) × Bool → R) :
    hypQ (m + 1) (eichlerMat z *ᵥ x) = hypQ (m + 1) x := by
  obtain ⟨h0f, h0t, hs⟩ := eichlerMat_mulVec z x
  have hsplit : ∀ v : Fin (m + 1) × Bool → R,
      hypQ (m + 1) v = v (0, false) * v (0, true) + hypQ m (fun q => v (q.1.succ, q.2)) :=
    fun v => by simp only [hypQ, Fin.sum_univ_succ]
  rw [hsplit, hsplit, h0f, h0t]
  have htail : (fun q : Fin m × Bool => (eichlerMat z *ᵥ x) (q.1.succ, q.2)) =
      (fun q => x (q.1.succ, q.2)) + x (0, true) • z := by
    ext ⟨i, b⟩; simp [hs i b]
  rw [htail, hypQ_add, hypQ_smul]
  have hbc : hypB m (fun q : Fin m × Bool => x (q.1.succ, q.2)) (x (0, true) • z) =
      x (0, true) * hypB m z (fun q => x (q.1.succ, q.2)) := by
    simp only [hypB, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hbc]
  ring

lemma eichlerMat_zero (m : ℕ) (R : Type*) [CommRing R] :
    eichlerMat (0 : Fin m × Bool → R) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro q
  obtain ⟨h0f, h0t, hs⟩ := eichlerMat_mulVec (0 : Fin m × Bool → R) (Pi.single q 1)
  have hq0 : hypQ m (0 : Fin m × Bool → R) = 0 := by simp [hypQ]
  have hb0 : ∀ y, hypB m (0 : Fin m × Bool → R) y = 0 := fun y => by simp [hypB]
  ext ⟨i, b⟩
  rw [Matrix.one_mulVec]
  refine Fin.cases ?_ ?_ i
  · cases b
    · rw [h0f, hq0, hb0]; ring
    · exact h0t
  · intro j; rw [hs j b]; simp

lemma eichlerMat_mul {m : ℕ} {R : Type*} [CommRing R] (z₁ z₂ : Fin m × Bool → R) :
    eichlerMat z₁ * eichlerMat z₂ = eichlerMat (z₁ + z₂) := by
  apply Matrix.ext_of_mulVec_single
  intro q
  let x : Fin (m + 1) × Bool → R := Pi.single q 1
  rw [← Matrix.mulVec_mulVec];
    change eichlerMat z₁ *ᵥ (eichlerMat z₂ *ᵥ x) = eichlerMat (z₁ + z₂) *ᵥ x
  obtain ⟨h2f, h2t, h2s⟩ := eichlerMat_mulVec z₂ x
  obtain ⟨h1f, h1t, h1s⟩ := eichlerMat_mulVec z₁ (eichlerMat z₂ *ᵥ x)
  obtain ⟨h3f, h3t, h3s⟩ := eichlerMat_mulVec (z₁ + z₂) x
  ext ⟨i, b⟩
  refine Fin.cases ?_ ?_ i
  · cases b
    · rw [h1f, h2f, h2t, h3f, hypQ_add]
      have htail : (fun r : Fin m × Bool => (eichlerMat z₂ *ᵥ x) (r.1.succ, r.2)) =
          (fun r => x (r.1.succ, r.2)) + x (0, true) • z₂ := by
        ext ⟨j, c⟩; simp [h2s j c]
      rw [htail]
      simp only [hypB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : (∑ j : Fin m,
          (z₁ (j, false) * (x (j.succ, true) + x (0, true) * z₂ (j, true)) +
           z₁ (j, true) * (x (j.succ, false) + x (0, true) * z₂ (j, false)))) =
          (∑ j : Fin m, (z₁ (j, false) * x (j.succ, true) + z₁ (j, true) * x (j.succ, false))) +
          x (0, true) * (∑ j : Fin m,
            (z₁ (j, false) * z₂ (j, true) + z₁ (j, true) * z₂ (j, false))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have haddB : (∑ j : Fin m,
          ((z₁ (j, false) + z₂ (j, false)) * x (j.succ, true) +
           (z₁ (j, true) + z₂ (j, true)) * x (j.succ, false))) =
          (∑ j : Fin m, (z₁ (j, false) * x (j.succ, true) + z₁ (j, true) * x (j.succ, false))) +
          (∑ j : Fin m, (z₂ (j, false) * x (j.succ, true) + z₂ (j, true) * x (j.succ, false))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hlin, haddB]; ring
    · rw [h1t, h2t, h3t]
  · intro j; rw [h1s j b, h2s j b, h2t, h3s j b]; simp only [Pi.add_apply]; ring

lemma eichlerMat_det {m : ℕ} {R : Type*} [CommRing R] (z : Fin m × Bool → R) :
    (eichlerMat z).det = 1 := by
  -- Reindex to `Fin (2 * (m + 1))` with `(0, false) ↦ 0`, `(i.succ, b) ↦ 1..2m`, `(0, true) ↦ 2m+1`
  -- so `eichlerMat z` becomes upper triangular with `1`s on the diagonal!
  let toIdx : Fin (m + 1) × Bool → Fin (2 * m + 2) := fun ⟨i, b⟩ =>
    if hi : i = 0 then
      if b then ⟨2 * m + 1, by omega⟩ else ⟨0, by omega⟩
    else
      ⟨2 * (i.1 - 1) + (if b then 2 else 1), by
        have : 0 < i.1 := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
        cases b <;> (dsimp; omega)⟩
  let fromIdx : Fin (2 * m + 2) → Fin (m + 1) × Bool := fun k =>
    if hk0 : k.1 = 0 then (0, false)
    else if hk1 : k.1 = 2 * m + 1 then (0, true)
    else (⟨(k.1 - 1) / 2 + 1, by have hk2 : k.1 < 2 * m + 2 := k.2; omega⟩,
      if (k.1 - 1) % 2 = 1 then true else false)
  let e : Fin (m + 1) × Bool ≃ Fin (2 * m + 2) :=
    { toFun := toIdx
      invFun := fromIdx
      left_inv := fun ⟨i, b⟩ => by
        by_cases hi : i = 0
        · subst hi; cases b <;> simp [toIdx, fromIdx]
        · have hpos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun hv => hi (Fin.ext hv)
          have hilt : i.1 < m + 1 := i.2
          cases b
          · have hti : toIdx (i, false) = ⟨2 * (i.1 - 1) + 1, by omega⟩ := by simp [toIdx, hi]
            rw [hti]
            have h1 : 2 * (i.1 - 1) + 1 ≠ 0 := by omega
            have h2 : 2 * (i.1 - 1) + 1 ≠ 2 * m + 1 := by omega
            have h3 : (2 * (i.1 - 1) + 1 - 1) % 2 ≠ 1 := by omega
            dsimp only [fromIdx]
            rw [dif_neg h1, dif_neg h2, if_neg h3]
            exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
          · have hti : toIdx (i, true) = ⟨2 * (i.1 - 1) + 2, by omega⟩ := by simp [toIdx, hi]
            rw [hti]
            have h1 : 2 * (i.1 - 1) + 2 ≠ 0 := by omega
            have h2 : 2 * (i.1 - 1) + 2 ≠ 2 * m + 1 := by omega
            have h3 : (2 * (i.1 - 1) + 2 - 1) % 2 = 1 := by omega
            dsimp only [fromIdx]
            rw [dif_neg h1, dif_neg h2, if_pos h3]
            exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      right_inv := fun k => by
        have hklt : k.1 < 2 * m + 2 := k.2
        by_cases hk0 : k.1 = 0
        · have hfk : fromIdx k = (0, false) := by dsimp only [fromIdx]; rw [dif_pos hk0]
          rw [hfk]; apply Fin.ext; simp [toIdx, hk0]
        · by_cases hkl : k.1 = 2 * m + 1
          · have hfk : fromIdx k = (0, true) := by
              dsimp only [fromIdx]; rw [dif_neg hk0, dif_pos hkl]
            rw [hfk]; apply Fin.ext; simp [toIdx, hkl]
          · have hfk : fromIdx k = (⟨(k.1 - 1) / 2 + 1, by omega⟩,
                if (k.1 - 1) % 2 = 1 then true else false) := by
              dsimp only [fromIdx]; rw [dif_neg hk0, dif_neg hkl]
            rw [hfk]; apply Fin.ext
            have hne : (⟨(k.1 - 1) / 2 + 1, by omega⟩ : Fin (m + 1)) ≠ 0 :=
              fun h => by have := congrArg Fin.val h; dsimp at this; omega
            by_cases hmod : (k.1 - 1) % 2 = 1
            · rw [if_pos hmod]; dsimp only [toIdx]; rw [dif_neg hne]; simp only [↓reduceIte]; omega
            · rw [if_neg hmod]; dsimp only [toIdx]; rw [dif_neg hne]
              simp only [Bool.false_eq_true, ↓reduceIte]; omega }
  rw [← Matrix.det_reindex_self e]
  have hut : (Matrix.reindex e e (eichlerMat z)).BlockTriangular id := by
    intro a b hab
    change eichlerMat z (e.symm a) (e.symm b) = 0
    have hne : e.symm a ≠ e.symm b := fun h => hab.ne' (e.symm.injective h)
    have hnot0 : e.symm a ≠ (0, false) := fun h => by
      have : a.1 = 0 := by
        have ha := congrArg e h; rw [e.apply_symm_apply] at ha
        exact congrArg Fin.val ha
      change b.1 < a.1 at hab; omega
    have hnott : e.symm b ≠ (0, true) := fun h => by
      have : b.1 = 2 * m + 1 := by
        have hb := congrArg e h; rw [e.apply_symm_apply] at hb
        exact congrArg Fin.val hb
      change b.1 < a.1 at hab; omega
    simp only [eichlerMat, Matrix.of_apply, hne, hnot0, hnott, ↓reduceIte, zero_add]
    split_ifs <;> rfl
  rw [Matrix.det_of_isUpperTriangular hut]
  refine Finset.prod_eq_one fun a _ => ?_
  change eichlerMat z (e.symm a) (e.symm a) = 1
  simp only [eichlerMat, Matrix.of_apply, ↓reduceIte]
  rcases h : e.symm a with ⟨i, b⟩
  by_cases hi : i = 0
  · subst hi; cases b <;> simp
  · have h1 : ((i, b) : Fin (m + 1) × Bool) ≠ (0, false) := fun hc => hi (congrArg Prod.fst hc)
    have h2 : ((i, b) : Fin (m + 1) × Bool) ≠ (0, true) := fun hc => hi (congrArg Prod.fst hc)
    simp [h1, h2, hi]

lemma eichlerMat_map {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
    (z : Fin m × Bool → R) :
    (eichlerMat z).map σ = eichlerMat (σ ∘ z) := by
  have hq : σ (hypQ m z) = hypQ m (σ ∘ z) := by simp [hypQ]
  ext p q
  simp only [eichlerMat, Matrix.map_apply, Matrix.of_apply, map_add]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp [hq, Function.comp_apply]

/-- A matrix `B` over `ℚ_[ℓ]` preserving `hypQ m` is a square in `SO(hypQ m)(ℚ_[ℓ])`. -/
def IsHypSOSq (ℓ m : ℕ) [Fact ℓ.Prime] (B : Matrix (Fin m × Bool) (Fin m × Bool) ℚ_[ℓ]) : Prop :=
  ∃ C : Matrix (Fin m × Bool) (Fin m × Bool) ℚ_[ℓ],
    (∀ x, hypQ m (C *ᵥ x) = hypQ m x) ∧ C.det = 1 ∧ B = C * C

lemma isHypSOSq_eichler (ℓ m : ℕ) [Fact ℓ.Prime] (z : Fin m × Bool → ℤ_[ℓ]) :
    IsHypSOSq ℓ (m + 1) ((eichlerMat z).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) := by
  let zQ : Fin m × Bool → ℚ_[ℓ] := fun q => ((2 : ℚ_[ℓ])⁻¹) * algebraMap ℤ_[ℓ] ℚ_[ℓ] (z q)
  refine ⟨eichlerMat zQ, hypQ_eichlerMat zQ, eichlerMat_det zQ, ?_⟩
  rw [eichlerMat_map, eichlerMat_mul]
  congr 1; ext q
  simp only [Function.comp_apply, Pi.add_apply, zQ]
  have h2 : (2 : ℚ_[ℓ]) ≠ 0 := two_ne_zero
  field_simp [h2]; ring

/-- Block extension `I_2 ⊕ B` from `Fin m × Bool` to `Fin (m + 1) × Bool`. -/
def hypBlockLift {m : ℕ} {R : Type*} [CommRing R] (B : Matrix (Fin m × Bool) (Fin m × Bool) R) :
    Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) R :=
  Matrix.of fun p q =>
    if hp : p.1 = 0 then (if p = q then 1 else 0)
    else if hq : q.1 = 0 then 0
    else B (p.1.pred hp, p.2) (q.1.pred hq, q.2)

lemma hypBlockLift_mul {m : ℕ} {R : Type*} [CommRing R]
    (B₁ B₂ : Matrix (Fin m × Bool) (Fin m × Bool) R) :
    hypBlockLift (B₁ * B₂) = hypBlockLift B₁ * hypBlockLift B₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, hypBlockLift, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Fintype.sum_bool]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · cases a <;> cases b <;> simp
  · intro j'
    have h0s : ∀ x : Fin m, ¬ ((0 : Fin (m + 1)) = x.succ) :=
      fun x h => Fin.succ_ne_zero x h.symm
    cases a <;> cases b <;> simp [Fin.succ_ne_zero, h0s]
  · intro i'; cases a <;> cases b <;> simp [Fin.succ_ne_zero]
  · intro i' j'; simp [Fin.succ_ne_zero]

lemma hypQ_hypBlockLift {m : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin m × Bool) (Fin m × Bool) R}
    (hB : ∀ x, hypQ m (B *ᵥ x) = hypQ m x) (x : Fin (m + 1) × Bool → R) :
    hypQ (m + 1) (hypBlockLift B *ᵥ x) = hypQ (m + 1) x := by
  have h0 : ∀ b : Bool, (hypBlockLift B *ᵥ x) (0, b) = x (0, b) := fun b => by
    simp only [Matrix.mulVec, dotProduct, hypBlockLift, Matrix.of_apply, ↓reduceDIte]
    rw [Finset.sum_eq_single (0, b)]
    · simp
    · intro q _ hq; rw [if_neg hq.symm, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hs : (fun q : Fin m × Bool => (hypBlockLift B *ᵥ x) (q.1.succ, q.2)) =
      B *ᵥ (fun q => x (q.1.succ, q.2)) := by
    ext ⟨i, a⟩
    simp only [Matrix.mulVec, dotProduct, hypBlockLift, Matrix.of_apply, Fin.succ_ne_zero,
      ↓reduceDIte, Fin.pred_succ, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool]
    simp
  have h1 : hypQ m (fun q => (hypBlockLift B *ᵥ x) (q.1.succ, q.2)) =
      hypQ m (fun q => x (q.1.succ, q.2)) := by rw [hs, hB]
  simp only [hypQ, Fin.sum_univ_succ, h0]
  exact congrArg ((x (0, false) * x (0, true)) + ·) h1

lemma hypBlockLift_det {m : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin m × Bool) (Fin m × Bool) R) :
    (hypBlockLift B).det = B.det := by
  let e : Fin (m + 1) × Bool ≃ Bool ⊕ (Fin m × Bool) :=
    { toFun := fun ⟨i, b⟩ => if hi : i = 0 then Sum.inl b else Sum.inr (i.pred hi, b)
      invFun := Sum.elim (fun b => (0, b)) (fun ⟨j, b⟩ => (j.succ, b))
      left_inv := fun ⟨i, b⟩ => by
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [Fin.succ_ne_zero]
      right_inv := by rintro (b | ⟨j, b⟩) <;> simp [Fin.succ_ne_zero] }
  rw [← Matrix.det_reindex_self e]
  have hfb : Matrix.reindex e e (hypBlockLift B) = Matrix.fromBlocks 1 0 0 B := by
    ext p q
    rcases p with a | ⟨i, a⟩ <;> rcases q with b | ⟨j, b⟩ <;>
      simp [e, hypBlockLift, Matrix.fromBlocks, Matrix.one_apply, Fin.succ_ne_zero,
        (Fin.succ_ne_zero _).symm]
  rw [hfb, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Every `ℤ_[ℓ]`-automorphism of `hypQ m` factors over `ℚ_[ℓ]` as a product of squares in
`SO(hypQ m)(ℚ_[ℓ])` followed by a product of `ℤ_[ℓ]`-unit-norm reflections (valid uniformly for
ALL primes `ℓ`, including `ℓ = 2`!). -/
lemma hypO_padicInt_factor (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ (m : ℕ) (A : Matrix (Fin m × Bool) (Fin m × Bool) ℤ_[ℓ]),
      (∀ x, hypQ m (A *ᵥ x) = hypQ m x) →
      ∃ (sqs : List (Matrix (Fin m × Bool) (Fin m × Bool) ℚ_[ℓ]))
        (vs : List (Fin m × Bool → ℤ_[ℓ])) (us : List ℤ_[ℓ]),
        (∀ B ∈ sqs, IsHypSOSq ℓ m B) ∧
        vs.length = us.length ∧
        (∀ k (hk : k < vs.length) (hku : k < us.length),
          us[k]'hku * hypQ m (vs[k]'hk) = 1) ∧
        A.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
          sqs.prod *
          ((List.zipWith (fun v u => (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) vs us).prod) :=
            by
  -- Helper: append a single unit-norm reflection on the LEFT by commuting it past `sqs`.
  have push_refl : ∀ {m : ℕ} (v : Fin m × Bool → ℤ_[ℓ]) (u : ℤ_[ℓ])
      (hu : u * hypQ m v = 1)
      (sqs : List (Matrix (Fin m × Bool) (Fin m × Bool) ℚ_[ℓ]))
      (hsqs : ∀ B ∈ sqs, IsHypSOSq ℓ m B),
      ∃ sqs' : List (Matrix (Fin m × Bool) (Fin m × Bool) ℚ_[ℓ]),
        (∀ B ∈ sqs', IsHypSOSq ℓ m B) ∧
        (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) * sqs.prod =
          sqs'.prod * (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) := by
    intro m v u hu sqs hsqs
    let R := (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
    have hmm : ∀ X Y : Matrix (Fin m × Bool) (Fin m × Bool) ℤ_[ℓ],
        (X * Y).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
          X.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) * Y.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) :=
      fun X Y => by ext a b; simp [Matrix.mul_apply]
    have hR2 : R * R = 1 := by
      rw [← hmm, hypReflInt_mul_self hu]; ext a b;
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hRQ : ∀ x, hypQ m (R *ᵥ x) = hypQ m x := by
      intro x
      let vQ : Fin m × Bool → ℚ_[ℓ] := algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ v
      let uQ : ℚ_[ℓ] := algebraMap ℤ_[ℓ] ℚ_[ℓ] u
      have hReq : R = hypReflInt vQ uQ := by
        ext a b; simp [R, vQ, uQ, hypReflInt, Matrix.vecMulVec_apply, Matrix.one_apply]
        split_ifs <;> simp
      have huQ : uQ * hypQ m vQ = 1 := by
        have := congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]) hu
        simpa [uQ, vQ, hypQ] using this
      rw [hReq]; exact hypQ_hypReflInt huQ x
    have hRdet_u : R.det * R.det = 1 := by
      rw [← Matrix.det_mul, hR2, Matrix.det_one]
    refine ⟨sqs.map (fun B => R * B * R), ?_, ?_⟩
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      obtain ⟨C, hCQ, hCdet, rfl⟩ := hsqs B hB
      refine ⟨R * C * R, fun x => ?_, ?_, ?_⟩
      · simp only [← Matrix.mulVec_mulVec, hRQ, hCQ]
      · rw [Matrix.det_mul, Matrix.det_mul, hCdet, mul_one, hRdet_u]
      · simp only [Matrix.mul_assoc]
        congr 2; rw [← Matrix.mul_assoc R, hR2, Matrix.one_mul]
    · induction sqs with
      | nil => simp
      | cons B ls ih =>
        simp only [List.map_cons, List.prod_cons]
        have ih' := ih (fun X hX => hsqs X (List.mem_cons_of_mem B hX))
        calc R * (B * ls.prod) = R * B * 1 * ls.prod := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = R * B * (R * R) * ls.prod := by rw [hR2]
          _ = (R * B * R) * (R * ls.prod) := by simp only [Matrix.mul_assoc]
          _ = (R * B * R) * ((List.map (fun X => R * X * R) ls).prod * R) := by rw [ih']
          _ = (R * B * R) * (List.map (fun X => R * X * R) ls).prod * R := by
              simp only [Matrix.mul_assoc]
  have add_left_refl : ∀ {m : ℕ} (v : Fin m × Bool → ℤ_[ℓ]) (u : ℤ_[ℓ])
      (hu : u * hypQ m v = 1) (A : Matrix (Fin m × Bool) (Fin m × Bool) ℤ_[ℓ]),
      (∃ (sqs : List (Matrix (Fin m × Bool) (Fin m × Bool) ℚ_[ℓ]))
        (vs : List (Fin m × Bool → ℤ_[ℓ])) (us : List ℤ_[ℓ]),
        (∀ B ∈ sqs, IsHypSOSq ℓ m B) ∧ vs.length = us.length ∧
        (∀ k (hk : k < vs.length) (hku : k < us.length), us[k]'hku * hypQ m (vs[k]'hk) = 1) ∧
        (hypReflInt v u * A).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
          sqs.prod * (List.zipWith
            (fun w t => (hypReflInt w t).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) vs us).prod) →
      ∃ (sqs : List (Matrix (Fin m × Bool) (Fin m × Bool) ℚ_[ℓ]))
        (vs : List (Fin m × Bool → ℤ_[ℓ])) (us : List ℤ_[ℓ]),
        (∀ B ∈ sqs, IsHypSOSq ℓ m B) ∧ vs.length = us.length ∧
        (∀ k (hk : k < vs.length) (hku : k < us.length), us[k]'hku * hypQ m (vs[k]'hk) = 1) ∧
        A.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
          sqs.prod * (List.zipWith
            (fun w t => (hypReflInt w t).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) vs us).prod := by
    intro m v u hu A ⟨sqs, vs, us, hsqs, hlen, hunit, hfac⟩
    obtain ⟨sqs', hsqs', hcomm⟩ := push_refl v u hu sqs hsqs
    refine ⟨sqs', v :: vs, u :: us, hsqs', by simp [hlen], ?_, ?_⟩
    · intro k hk hku
      cases k with
      | zero => exact hu
      | succ k =>
        simp only [List.length_cons] at hk hku
        exact hunit k (by omega) (by omega)
    · have hA : A = hypReflInt v u * (hypReflInt v u * A) := by
        rw [← Matrix.mul_assoc, hypReflInt_mul_self hu, Matrix.one_mul]
      have hmm : (hypReflInt v u * (hypReflInt v u * A)).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
          (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) *
          (hypReflInt v u * A).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) := by
        ext a b; simp [Matrix.mul_apply]
      conv_lhs => rw [hA]
      rw [hmm, hfac, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, List.zipWith_cons_cons,
        List.prod_cons]
  intro m
  induction m with
  | zero =>
    intro A _
    refine ⟨[], [], [], by simp, rfl, by simp, ?_⟩
    ext ⟨i, _⟩ _; exact Fin.elim0 i
  | succ m ih =>
    intro A hA
    -- Step 1: reduce `A` by unit-norm reflections to `A₁` with `A₁ *ᵥ e_{0,false} = e_{0,false}`.
    let e0f : Fin (m + 1) × Bool → ℤ_[ℓ] := Pi.single (0, false) 1
    let e0t : Fin (m + 1) × Bool → ℤ_[ℓ] := Pi.single (0, true) 1
    have hfix_case : ∀ (A₁ : Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) ℤ_[ℓ]),
        (∀ x, hypQ (m + 1) (A₁ *ᵥ x) = hypQ (m + 1) x) →
        A₁ *ᵥ e0f = e0f →
        ∃ (sqs : List (Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) ℚ_[ℓ]))
          (vs : List (Fin (m + 1) × Bool → ℤ_[ℓ])) (us : List ℤ_[ℓ]),
          (∀ B ∈ sqs, IsHypSOSq ℓ (m + 1) B) ∧ vs.length = us.length ∧
          (∀ k (hk : k < vs.length) (hku : k < us.length),
            us[k]'hku * hypQ (m + 1) (vs[k]'hk) = 1) ∧
          A₁.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
            sqs.prod * (List.zipWith
              (fun w t => (hypReflInt w t).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) vs us).prod := by
      intro A₁ hA₁ hfix0
      let y := A₁ *ᵥ e0t
      have hy0t : y (0, true) = 1 := by
        have hb := hypB_pres (m + 1) hA₁ e0f e0t
        rw [hfix0] at hb
        have hl : hypB (m + 1) e0f y = y (0, true) := by
          simp [hypB, e0f, Pi.single_apply]
        have hr : hypB (m + 1) e0f e0t = 1 := by
          simp [hypB, e0f, e0t, Pi.single_apply]
        rw [hl, hr] at hb; exact hb
      let z : Fin m × Bool → ℤ_[ℓ] := fun q => y (q.1.succ, q.2)
      have hy0f : y (0, false) = -hypQ m z := by
        have hq := hA₁ e0t
        have hqe : hypQ (m + 1) e0t = 0 := by
          simp [hypQ, e0t, Pi.single_apply]
        rw [hqe] at hq
        have hq' : y (0, false) * y (0, true) + hypQ m z = 0 := by
          simpa only [hypQ, Fin.sum_univ_succ] using hq
        rw [hy0t, mul_one] at hq'
        have hq := hq'
        linear_combination hq
      let A₂ := eichlerMat (-z) * A₁
      have hA₂Q : ∀ x, hypQ (m + 1) (A₂ *ᵥ x) = hypQ (m + 1) x := fun x => by
        rw [← Matrix.mulVec_mulVec, hypQ_eichlerMat, hA₁]
      have hA₂_0f : A₂ *ᵥ e0f = e0f := by
        rw [← Matrix.mulVec_mulVec]
        rw [hfix0]
        obtain ⟨h1, h2, h3⟩ := eichlerMat_mulVec (-z) e0f
        ext ⟨i, b⟩
        refine Fin.cases ?_ ?_ i
        · cases b
          · rw [h1]; simp [e0f, hypB]
          · exact h2
        · intro j; rw [h3 j b]; simp [e0f]
      have hA₂_0t : A₂ *ᵥ e0t = e0t := by
        rw [← Matrix.mulVec_mulVec]; change eichlerMat (-z) *ᵥ y = e0t
        obtain ⟨h1, h2, h3⟩ := eichlerMat_mulVec (-z) y
        ext ⟨i, b⟩
        refine Fin.cases ?_ ?_ i
        · cases b
          · rw [h1, hy0f, hy0t, one_mul]
            have hqz : hypQ m (-z) = hypQ m z := by
              simpa using hypQ_smul m (-1 : ℤ_[ℓ]) z
            have hbz : hypB m (-z) z = -(2 * hypQ m z) := by
              simp only [hypB, hypQ, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            change -hypQ m z - hypQ m (-z) - hypB m (-z) z = e0t (0, false)
            rw [hqz, hbz]; simp [e0t]; ring
          · rw [h2, hy0t]; simp [e0t]
        · intro j
          rw [h3 j b, hy0t, one_mul]
          change z (j, b) + (-z (j, b)) = e0t (j.succ, b)
          simp [e0t, Fin.succ_ne_zero]
      -- `A₂ = hypBlockLift B` for `B : Matrix (Fin m × Bool) (Fin m × Bool) ℤ_[ℓ]`!
      let B : Matrix (Fin m × Bool) (Fin m × Bool) ℤ_[ℓ] :=
        Matrix.of fun p q => A₂ (p.1.succ, p.2) (q.1.succ, q.2)
      have hA₂_eq : A₂ = hypBlockLift B := by
        apply Matrix.ext_of_mulVec_single
        rintro ⟨i, b⟩
        refine Fin.cases ?_ ?_ i
        · cases b
          · rw [hA₂_0f]; ext ⟨r, c⟩
            simp only [hypBlockLift, Matrix.mulVec, dotProduct, Matrix.of_apply, e0f]
            rw [Finset.sum_eq_single (0, false)]
            · refine Fin.cases ?_ ?_ r
              · cases c <;> simp
              · intro r'; simp [Fin.succ_ne_zero]
            · intro q _ hq; simp [Pi.single_eq_of_ne hq]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · rw [hA₂_0t]; ext ⟨r, c⟩
            simp only [hypBlockLift, Matrix.mulVec, dotProduct, Matrix.of_apply, e0t]
            rw [Finset.sum_eq_single (0, true)]
            · refine Fin.cases ?_ ?_ r
              · cases c <;> simp
              · intro r'; simp [Fin.succ_ne_zero]
            · intro q _ hq; simp [Pi.single_eq_of_ne hq]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro j
          let ej : Fin (m + 1) × Bool → ℤ_[ℓ] := Pi.single (j.succ, b) 1
          have h0t_zero : (A₂ *ᵥ ej) (0, true) = 0 := by
            have hb := hypB_pres (m + 1) hA₂Q e0f ej
            rw [hA₂_0f] at hb
            have hl : hypB (m + 1) e0f (A₂ *ᵥ ej) = (A₂ *ᵥ ej) (0, true) := by
              simp [hypB, e0f, Pi.single_apply]
            have hr : hypB (m + 1) e0f ej = 0 := by
              have h0j : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
              rw [hypB, Fin.sum_univ_succ]; simp [e0f, ej, Pi.single_apply, h0j, Fin.succ_ne_zero]
            rwa [hl, hr] at hb
          have h0f_zero : (A₂ *ᵥ ej) (0, false) = 0 := by
            have hb := hypB_pres (m + 1) hA₂Q e0t ej
            rw [hA₂_0t] at hb
            have hl : hypB (m + 1) e0t (A₂ *ᵥ ej) = (A₂ *ᵥ ej) (0, false) := by
              simp [hypB, e0t, Pi.single_apply]
            have hr : hypB (m + 1) e0t ej = 0 := by
              have h0j : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
              rw [hypB, Fin.sum_univ_succ]; simp [e0t, ej, Pi.single_apply, h0j, Fin.succ_ne_zero]
            rwa [hl, hr] at hb
          ext ⟨r, c⟩
          change (A₂ *ᵥ ej) (r, c) = (hypBlockLift B *ᵥ ej) (r, c)
          refine Fin.cases ?_ ?_ r
          · cases c
            · rw [h0f_zero]; simp [hypBlockLift, Matrix.mulVec, dotProduct, ej, Pi.single_apply,
                (Fin.succ_ne_zero j).symm]
            · rw [h0t_zero]; simp [hypBlockLift, Matrix.mulVec, dotProduct, ej, Pi.single_apply,
                (Fin.succ_ne_zero j).symm]
          · intro r'
            simp [hypBlockLift, B, Matrix.mulVec, dotProduct, ej, Pi.single_apply,
              Fin.succ_ne_zero]
      have hBQ : ∀ x, hypQ m (B *ᵥ x) = hypQ m x := fun x => by
        let x' : Fin (m + 1) × Bool → ℤ_[ℓ] := fun ⟨i, b⟩ =>
          if hi : i = 0 then 0 else x (i.pred hi, b)
        have h := hA₂Q x'
        rw [hA₂_eq] at h
        have htail : (fun q : Fin m × Bool => (hypBlockLift B *ᵥ x') (q.1.succ, q.2)) =
            B *ᵥ x := by
          ext ⟨i, a⟩
          simp [Matrix.mulVec, dotProduct, hypBlockLift, x', Fintype.sum_prod_type,
            Fin.sum_univ_succ, Fin.succ_ne_zero]
        have h0 : (hypBlockLift B *ᵥ x') (0, false) = 0 := by
          simp only [Matrix.mulVec, dotProduct, hypBlockLift, Matrix.of_apply, ↓reduceDIte]
          rw [Finset.sum_eq_single (0, false)]
          · simp [x']
          · intro q _ hq; rw [if_neg hq.symm, zero_mul]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have h1 : hypQ (m + 1) x' = hypQ m x := by
          simp [hypQ, Fin.sum_univ_succ, x', Fin.succ_ne_zero]
        have h2 : hypQ (m + 1) (hypBlockLift B *ᵥ x') = hypQ m (B *ᵥ x) := by
          rw [← htail]; simp [hypQ, Fin.sum_univ_succ, h0]
        rwa [h1, h2] at h
      obtain ⟨sqsB, vsB, usB, hsqsB, hlenB, hunitB, hfacB⟩ := ih B hBQ
      let liftV : (Fin m × Bool → ℤ_[ℓ]) → (Fin (m + 1) × Bool → ℤ_[ℓ]) := fun v ⟨i, b⟩ =>
        if hi : i = 0 then 0 else v (i.pred hi, b)
      have hlift_q : ∀ v, hypQ (m + 1) (liftV v) = hypQ m v := fun v => by
        simp [hypQ, Fin.sum_univ_succ, liftV, Fin.succ_ne_zero]
      have hlift_refl : ∀ v u, hypBlockLift (hypReflInt v u) = hypReflInt (liftV v) u := by
        intro v u; ext ⟨i, a⟩ ⟨j, b⟩
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
          simp [hypBlockLift, hypReflInt, liftV, Matrix.vecMulVec_apply, Matrix.one_apply,
            Fin.succ_ne_zero]
      have hlift_map : ∀ X : Matrix (Fin m × Bool) (Fin m × Bool) ℤ_[ℓ],
          (hypBlockLift X).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
            hypBlockLift (X.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) := by
        intro X; ext ⟨i, a⟩ ⟨j, b⟩
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
          simp [hypBlockLift, Fin.succ_ne_zero]
      have hlift_prod : ∀ ls : List (Matrix (Fin m × Bool) (Fin m × Bool) ℚ_[ℓ]),
          hypBlockLift ls.prod = (ls.map hypBlockLift).prod := by
        intro ls
        induction ls with
        | nil =>
          ext ⟨i, a⟩ ⟨j, b⟩
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
            simp [hypBlockLift, Matrix.one_apply, Fin.succ_ne_zero]
        | cons X ls ihl => simp [List.prod_cons, hypBlockLift_mul, ihl]
      let E := (eichlerMat z).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
      refine ⟨E :: sqsB.map hypBlockLift, vsB.map liftV, usB, ?_, by simp [hlenB], ?_, ?_⟩
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hM'
        · exact isHypSOSq_eichler ℓ m z
        · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hM'
          obtain ⟨C, hCQ, hCdet, rfl⟩ := hsqsB X hX
          exact ⟨hypBlockLift C, hypQ_hypBlockLift hCQ,
            by rw [hypBlockLift_det, hCdet], hypBlockLift_mul C C⟩
      · intro k hk hku
        simp only [List.length_map] at hk
        simp only [List.getElem_map, hlift_q]
        exact hunitB k hk hku
      · have hA₁_eq : A₁ = eichlerMat z * A₂ := by
          simp only [A₂, ← Matrix.mul_assoc, eichlerMat_mul, add_neg_cancel, eichlerMat_zero,
            Matrix.one_mul]
        have hmm : (eichlerMat z * A₂).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
            E * A₂.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) := by ext a b; simp [E, Matrix.mul_apply]
        have hzip : (List.map hypBlockLift
            (List.zipWith (fun v u => (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) vsB usB)) =
            List.zipWith (fun w t => (hypReflInt w t).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]))
              (vsB.map liftV) usB := by
          clear * - hlift_refl hlift_map
          induction vsB generalizing usB with
          | nil => simp
          | cons v vs ihv =>
            cases usB with
            | nil => simp
            | cons u us =>
              simp only [List.map_cons, List.zipWith_cons_cons, ← hlift_map, hlift_refl, ihv us]
        conv_lhs => rw [hA₁_eq]
        rw [hmm, hA₂_eq, hlift_map, hfacB, hypBlockLift_mul, hlift_prod, hlift_prod, hzip,
          List.prod_cons, Matrix.mul_assoc]
    -- Case 1: `‖(A *ᵥ e0f) (0, true)‖ = 1` (one reflection to `e0f`).
    have case1 : ∀ (A₁ : Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) ℤ_[ℓ]),
        (∀ x, hypQ (m + 1) (A₁ *ᵥ x) = hypQ (m + 1) x) →
        ‖(A₁ *ᵥ e0f) (0, true)‖ = 1 →
        ∃ (sqs : List (Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) ℚ_[ℓ]))
          (vs : List (Fin (m + 1) × Bool → ℤ_[ℓ])) (us : List ℤ_[ℓ]),
          (∀ B ∈ sqs, IsHypSOSq ℓ (m + 1) B) ∧ vs.length = us.length ∧
          (∀ k (hk : k < vs.length) (hku : k < us.length),
            us[k]'hku * hypQ (m + 1) (vs[k]'hk) = 1) ∧
          A₁.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
            sqs.prod * (List.zipWith
              (fun w t => (hypReflInt w t).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) vs us).prod := by
      intro A₁ hA₁ hn1
      let x := A₁ *ᵥ e0f
      have hqx : hypQ (m + 1) x = 0 := by
        rw [hA₁]; simp [hypQ, e0f, Pi.single_apply]
      let v := x - e0f
      have hqv : hypQ (m + 1) v = -x (0, true) := by
        rw [hypQ_sub, hqx]
        have hqe : hypQ (m + 1) e0f = 0 := by
          simp [hypQ, e0f, Pi.single_apply]
        have hbe : hypB (m + 1) x e0f = x (0, true) := by
          simp [hypB, e0f, Pi.single_apply]
        rw [hqe, hbe]; ring
      have huv : IsUnit (hypQ (m + 1) v) :=
        PadicInt.isUnit_iff.mpr (by rw [hqv, norm_neg, hn1])
      obtain ⟨u0, hu0⟩ := huv
      let u : ℤ_[ℓ] := ↑u0⁻¹
      have hu : u * hypQ (m + 1) v = 1 := by rw [← hu0]; exact Units.inv_mul u0
      refine add_left_refl v u hu A₁ (hfix_case (hypReflInt v u * A₁)
        (fun w => by rw [← Matrix.mulVec_mulVec, hypQ_hypReflInt hu, hA₁]) ?_)
      rw [← Matrix.mulVec_mulVec]; change hypReflInt v u *ᵥ x = e0f
      rw [hypReflInt_mulVec]
      have hbv : hypB (m + 1) v x = hypQ (m + 1) v := by
        rw [hqv]
        have : hypB (m + 1) (x - e0f) x = hypB (m + 1) x x - hypB (m + 1) e0f x := by
          simp only [hypB, Pi.sub_apply, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hypB_self, hqx, mul_zero, zero_sub]
        simp [hypB, e0f, Pi.single_apply]
      rw [hbv, hu, one_smul]; ext q; simp only [v, Pi.sub_apply]; ring
    -- Case 2: `‖(A *ᵥ e0f) (0, false)‖ = 1` (swap `(0,false) ↔ (0,true)`, then Case 1).
    have swap_refl : ∀ (j : Fin (m + 1)),
        let vj : Fin (m + 1) × Bool → ℤ_[ℓ] := Pi.single (j, false) 1 - Pi.single (j, true) 1
        (-1 : ℤ_[ℓ]) * hypQ (m + 1) vj = 1 ∧
        ∀ w : Fin (m + 1) × Bool → ℤ_[ℓ],
          (hypReflInt vj (-1) *ᵥ w) (j, false) = w (j, true) ∧
          (hypReflInt vj (-1) *ᵥ w) (j, true) = w (j, false) := by
      intro j vj
      have hqv : hypQ (m + 1) vj = -1 := by
        simp only [hypQ, vj, Pi.sub_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hr; simp [hr]
        · intro hm; exact False.elim (hm (Finset.mem_univ j))
      have hbv : ∀ w, hypB (m + 1) vj w = w (j, true) - w (j, false) := fun w => by
        simp only [hypB, vj, Pi.sub_apply]
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro r _ hr; simp [hr]
        · intro hm; exact False.elim (hm (Finset.mem_univ j))
      refine ⟨by rw [hqv]; ring, fun w => ?_⟩
      rw [hypReflInt_mulVec, hbv]
      exact ⟨by simp [vj], by simp [vj]⟩
    have case2 : ∀ (A₁ : Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) ℤ_[ℓ]),
        (∀ x, hypQ (m + 1) (A₁ *ᵥ x) = hypQ (m + 1) x) →
        ‖(A₁ *ᵥ e0f) (0, false)‖ = 1 →
        ∃ (sqs : List (Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) ℚ_[ℓ]))
          (vs : List (Fin (m + 1) × Bool → ℤ_[ℓ])) (us : List ℤ_[ℓ]),
          (∀ B ∈ sqs, IsHypSOSq ℓ (m + 1) B) ∧ vs.length = us.length ∧
          (∀ k (hk : k < vs.length) (hku : k < us.length),
            us[k]'hku * hypQ (m + 1) (vs[k]'hk) = 1) ∧
          A₁.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
            sqs.prod * (List.zipWith
              (fun w t => (hypReflInt w t).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) vs us).prod := by
      intro A₁ hA₁ hn0
      obtain ⟨hu0, hsw0⟩ := swap_refl 0
      let v0 : Fin (m + 1) × Bool → ℤ_[ℓ] := e0f - e0t
      refine add_left_refl v0 (-1) hu0 A₁ (case1 (hypReflInt v0 (-1) * A₁)
        (fun w => by rw [← Matrix.mulVec_mulVec, hypQ_hypReflInt hu0, hA₁]) ?_)
      rw [← Matrix.mulVec_mulVec, (hsw0 (A₁ *ᵥ e0f)).2]; exact hn0
    -- General case on `x = A *ᵥ e0f`: since `hypB x (A *ᵥ e0t) = 1`, some coordinate of `x`
    -- is a unit in `ℤ_[ℓ]`!
    have hex_unit : ∃ q : Fin (m + 1) × Bool, ‖(A *ᵥ e0f) q‖ = 1 := by
      by_contra hall
      push Not at hall
      have hlt : ∀ q, ‖(A *ᵥ e0f) q‖ < 1 := fun q =>
        lt_of_le_of_ne (PadicInt.norm_le_one _) (hall q)
      have hb : hypB (m + 1) (A *ᵥ e0f) (A *ᵥ e0t) = 1 := by
        rw [hypB_pres (m + 1) hA]
        simp [hypB, e0f, e0t, Pi.single_apply]
      have hsum_lt : ∀ (s : Finset (Fin (m + 1))),
          ‖∑ j ∈ s, ((A *ᵥ e0f) (j, false) * (A *ᵥ e0t) (j, true) +
            (A *ᵥ e0f) (j, true) * (A *ᵥ e0t) (j, false))‖ < 1 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons j s hjs ihs =>
          rw [Finset.sum_cons]
          have h1 : ‖(A *ᵥ e0f) (j, false) * (A *ᵥ e0t) (j, true)‖ < 1 := by
            rw [mul_comm]; exact PadicInt.norm_lt_one_mul (hlt (j, false))
          have h2 : ‖(A *ᵥ e0f) (j, true) * (A *ᵥ e0t) (j, false)‖ < 1 := by
            rw [mul_comm]; exact PadicInt.norm_lt_one_mul (hlt (j, true))
          exact PadicInt.norm_lt_one_add (PadicInt.norm_lt_one_add h1 h2) ihs
      have h1lt : ‖(1 : ℤ_[ℓ])‖ < 1 := hb ▸ hsum_lt Finset.univ
      simp at h1lt
    by_cases h0t : ‖(A *ᵥ e0f) (0, true)‖ = 1
    · exact case1 A hA h0t
    · by_cases h0f : ‖(A *ᵥ e0f) (0, false)‖ = 1
      · exact case2 A hA h0f
      · obtain ⟨⟨j, b⟩, hjb⟩ := hex_unit
        have hj0 : j ≠ 0 := by
          rintro rfl; cases b
          · exact h0f hjb
          · exact h0t hjb
        -- Helper when `‖(A₁ *ᵥ e0f) (j, false)‖ = 1` with `j ≠ 0`: reflect `x ↦ e_{j,true}` then
        -- `e_{j,true} ↦ e_{0,false} + e_{j,false}`, which lies in Case 2!
        have case_j : ∀ (A₁ : Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) ℤ_[ℓ]),
            (∀ x, hypQ (m + 1) (A₁ *ᵥ x) = hypQ (m + 1) x) →
            ‖(A₁ *ᵥ e0f) (j, false)‖ = 1 →
            ∃ (sqs : List (Matrix (Fin (m + 1) × Bool) (Fin (m + 1) × Bool) ℚ_[ℓ]))
              (vs : List (Fin (m + 1) × Bool → ℤ_[ℓ])) (us : List ℤ_[ℓ]),
              (∀ B ∈ sqs, IsHypSOSq ℓ (m + 1) B) ∧ vs.length = us.length ∧
              (∀ k (hk : k < vs.length) (hku : k < us.length),
                us[k]'hku * hypQ (m + 1) (vs[k]'hk) = 1) ∧
              A₁.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
                sqs.prod * (List.zipWith
                  (fun w t => (hypReflInt w t).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) vs us).prod := by
          intro A₁ hA₁ hnj
          let x := A₁ *ᵥ e0f
          let ejt : Fin (m + 1) × Bool → ℤ_[ℓ] := Pi.single (j, true) 1
          let ejf : Fin (m + 1) × Bool → ℤ_[ℓ] := Pi.single (j, false) 1
          have hqx : hypQ (m + 1) x = 0 := by
            rw [hA₁]; simp [hypQ, e0f, Pi.single_apply]
          let v1 := x - ejt
          have hqejt : hypQ (m + 1) ejt = 0 := by
            simp only [hypQ]; refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hr : r = j <;> simp [ejt, hr]
          have hbejt : hypB (m + 1) x ejt = x (j, false) := by
            simp only [hypB]; rw [Finset.sum_eq_single j]
            · simp [ejt]
            · intro r _ hr; simp [ejt, hr]
            · intro hm; exact False.elim (hm (Finset.mem_univ j))
          have hqv1 : hypQ (m + 1) v1 = -x (j, false) := by
            rw [hypQ_sub, hqx, hqejt, hbejt]; ring
          have hqv1_n : ‖hypQ (m + 1) v1‖ = 1 := by rw [hqv1, norm_neg, hnj]
          obtain ⟨u1u, hu1u⟩ := PadicInt.isUnit_iff.mpr hqv1_n
          let u1 : ℤ_[ℓ] := (↑(u1u⁻¹) : ℤ_[ℓ])
          have hu1 : u1 * hypQ (m + 1) v1 = 1 := by rw [← hu1u]; exact Units.inv_mul u1u
          have hrx : hypReflInt v1 u1 *ᵥ x = ejt := by
            rw [hypReflInt_mulVec]
            have hbv : hypB (m + 1) v1 x = hypQ (m + 1) v1 := by
              have hsub : hypB (m + 1) (x - ejt) x = hypB (m + 1) x x - hypB (m + 1) ejt x := by
                simp only [hypB, Pi.sub_apply, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun r _ => by ring
              rw [hqv1, hsub, hypB_self, hqx, mul_zero, hypB_comm (m + 1) ejt x, hbejt, zero_sub]
            rw [hbv, hu1, one_smul]; ext q; simp only [v1, Pi.sub_apply]; ring
          let v2 : Fin (m + 1) × Bool → ℤ_[ℓ] := ejt - (e0f + ejf)
          have hqv2 : (-1 : ℤ_[ℓ]) * hypQ (m + 1) v2 = 1 := by
            have hq2 : hypQ (m + 1) v2 = -1 := by
              simp only [hypQ, v2, Pi.sub_apply, Pi.add_apply]
              rw [Finset.sum_eq_single j]
              · simp [ejt, e0f, ejf, hj0]
              · intro r _ hr; simp [ejt, e0f, ejf, Pi.single_apply, hr]
              · intro hm; exact False.elim (hm (Finset.mem_univ j))
            rw [hq2]; ring
          have hr2 : (hypReflInt v2 (-1) *ᵥ ejt) (0, false) = 1 := by
            have hbv2 : hypB (m + 1) v2 ejt = -1 := by
              simp only [hypB, v2, Pi.sub_apply, Pi.add_apply]
              rw [Finset.sum_eq_single j]
              · simp [ejt, e0f, ejf, hj0]
              · intro r _ hr; simp [ejt, e0f, ejf, Pi.single_apply, hr]
              · intro hm; exact False.elim (hm (Finset.mem_univ j))
            rw [hypReflInt_mulVec, hbv2]
            simp [v2, ejt, e0f, ejf, Ne.symm hj0]
          refine add_left_refl v1 u1 hu1 A₁
            (add_left_refl v2 (-1) hqv2 (hypReflInt v1 u1 * A₁)
              (case2 (hypReflInt v2 (-1) * (hypReflInt v1 u1 * A₁))
                (fun w => by
                  simp only [← Matrix.mulVec_mulVec]
                  rw [hypQ_hypReflInt hqv2, hypQ_hypReflInt hu1, hA₁]) ?_))
          simp only [← Matrix.mulVec_mulVec]
          change ‖(hypReflInt v2 (-1) *ᵥ (hypReflInt v1 u1 *ᵥ x)) (0, false)‖ = 1
          rw [hrx, hr2, norm_one]
        cases b
        · exact case_j A hA hjb
        · obtain ⟨huj, hswj⟩ := swap_refl j
          let vj : Fin (m + 1) × Bool → ℤ_[ℓ] := Pi.single (j, false) 1 - Pi.single (j, true) 1
          refine add_left_refl vj (-1) huj A (case_j (hypReflInt vj (-1) * A)
            (fun w => by rw [← Matrix.mulVec_mulVec, hypQ_hypReflInt huj, hA]) ?_)
          rw [← Matrix.mulVec_mulVec, (hswj (A *ᵥ e0f)).1]; exact hjb

/-- Hensel quadratic solver over `ℤ_[ℓ]` (for all primes `ℓ`, incl. `ℓ = 2`):
if `‖d‖ < 1`, then `c * t ^ 2 + t + d = 0` has a root in `ℤ_[ℓ]`. -/
lemma padicInt_quad_root (ℓ : ℕ) [Fact ℓ.Prime] (c d : ℤ_[ℓ]) (hd : ‖d‖ < 1) :
    ∃ t : ℤ_[ℓ], c * t ^ 2 + t + d = 0 := by
  let F : Polynomial ℤ_[ℓ] :=
    Polynomial.C c * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C d
  have hF0 : F.aeval (0 : ℤ_[ℓ]) = d := by simp [F]
  have hFd : F.derivative = Polynomial.C (2 * c) * Polynomial.X + 1 := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_X, add_zero,
      Polynomial.C_mul]
    ring
  have hFd0 : F.derivative.aeval (0 : ℤ_[ℓ]) = 1 := by simp [hFd]
  have hnorm : ‖F.aeval (0 : ℤ_[ℓ])‖ < ‖F.derivative.aeval (0 : ℤ_[ℓ])‖ ^ 2 := by
    rw [hF0, hFd0, norm_one, one_pow]; exact hd
  obtain ⟨t, ht, _⟩ := hensels_lemma hnorm
  refine ⟨t, ?_⟩
  simpa [F] using ht

/-- Over `ℤ_[ℓ]` for any odd prime `ℓ`, there exist `a, b : ℤ_[ℓ]` with `a^2 + b^2 + 1 = 0`. -/
lemma exists_sum_sq_eq_neg_one_padicInt (ℓ : ℕ) [Fact ℓ.Prime] (hodd : ℓ ≠ 2) :
    ∃ a b : ℤ_[ℓ], a ^ 2 + b ^ 2 + 1 = 0 := by
  have hp : ℓ.Prime := Fact.out
  -- Pigeonhole in `ZMod ℓ` on `{x^2}` and `{-1 - y^2}`.
  have hcard_sq : (Finset.univ.image (fun x : ZMod ℓ => x ^ 2)).card * 2 ≥ ℓ + 1 := by
    have h0 : (0 : ZMod ℓ) ^ 2 ∈ Finset.univ.image (fun x : ZMod ℓ => x ^ 2) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    let S := Finset.univ.image (fun x : ZMod ℓ => x ^ 2)
    have hpart : (Finset.univ : Finset (ZMod ℓ)).card =
        ∑ s ∈ S, (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [S]
      · intro s₁ _ s₂ _ hne
        refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
        simp only [Finset.mem_filter] at ht1 ht2
        exact hne (ht1.2.symm.trans ht2.2)
    have hfib0 : (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = 0)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      simp only [Finset.mem_filter, sq_eq_zero_iff] at hx hy
      rw [hx.2, hy.2]
    have hfib : ∀ s ∈ S, (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s)).card ≤ 2 := by
      intro s _
      by_cases hne : (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        simp only [Finset.mem_filter] at hx₀
        have hsub : Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s) ⊆ {x₀, -x₀} := by
          intro x hx
          simp only [Finset.mem_filter] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact sq_eq_sq_iff_eq_or_eq_neg.mp (hx.2.trans hx₀.2.symm)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hle : (Finset.univ : Finset (ZMod ℓ)).card ≤ 1 + (S.erase 0).card * 2 := by
      have h0S : (0 : ZMod ℓ) ∈ S := by simp [S]
      rw [hpart, ← Finset.add_sum_erase S _ h0S]
      have hs2 : ∑ s ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s)).card ≤
          ∑ _ ∈ S.erase 0, 2 :=
        Finset.sum_le_sum fun s hs => hfib s (Finset.mem_of_mem_erase hs)
      simp only [Finset.sum_const, smul_eq_mul] at hs2
      omega
    have hsc : (S.erase 0).card + 1 = S.card :=
      Finset.card_erase_add_one (by simp [S])
    have hle' : ℓ ≤ 1 + (S.erase 0).card * 2 := by
      have hc : (Finset.univ : Finset (ZMod ℓ)).card = ℓ := by rw [Finset.card_univ, ZMod.card ℓ]
      omega
    have hsc' : (S.erase 0).card + 1 = S.card := hsc
    dsimp only [S] at hle' hsc'
    omega
  let S₁ := Finset.univ.image (fun x : ZMod ℓ => x ^ 2)
  let S₂ := Finset.univ.image (fun y : ZMod ℓ => (-1 : ZMod ℓ) - y ^ 2)
  have hS₂ : S₂.card = S₁.card := by
    have : S₂ = S₁.image (fun s => (-1 : ZMod ℓ) - s) := by
      ext z; simp [S₁, S₂]
    rw [this]
    exact Finset.card_image_of_injective _ fun a b hab => by linear_combination -hab
  have hgt : (Finset.univ : Finset (ZMod ℓ)).card < S₁.card + S₂.card := by
    have hcard1 : S₁.card * 2 ≥ ℓ + 1 := hcard_sq
    rw [Finset.card_univ, ZMod.card ℓ, hS₂]; omega
  have hinter : (S₁ ∩ S₂).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hu := Finset.card_union_add_card_inter S₁ S₂
    rw [hem, Finset.card_empty, add_zero] at hu
    have hle : (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (ZMod ℓ)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    omega
  obtain ⟨z, hz⟩ := hinter
  rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
  obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hz1
  obtain ⟨y₀, _, hy₀⟩ := Finset.mem_image.mp hz2
  have hsum0 : x₀ ^ 2 + y₀ ^ 2 + 1 = 0 := by linear_combination hx₀ - hy₀
  obtain ⟨u₀, v₀, huv, hunz⟩ : ∃ u₀ v₀ : ZMod ℓ, u₀ ^ 2 + v₀ ^ 2 + 1 = 0 ∧ u₀ ≠ 0 := by
    by_cases hx0 : x₀ ≠ 0
    · exact ⟨x₀, y₀, hsum0, hx0⟩
    · push Not at hx0
      refine ⟨y₀, x₀, by linear_combination hsum0, fun hy0 => ?_⟩
      rw [hx0, hy0] at hsum0; simp at hsum0
  let a₀ : ℤ_[ℓ] := (u₀.val : ℤ_[ℓ])
  let b : ℤ_[ℓ] := (v₀.val : ℤ_[ℓ])
  have hdvd : ℓ ∣ u₀.val ^ 2 + v₀.val ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [ZMod.natCast_zmod_val] using huv
  have hndvd : ¬ (ℓ ∣ 2 * u₀.val) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    refine mul_ne_zero ?_ hunz
    intro h20
    have h2d : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h20
    exact hodd ((Nat.dvd_prime Nat.prime_two).mp h2d |>.resolve_left hp.ne_one)
  let F : Polynomial ℤ_[ℓ] := Polynomial.X ^ 2 + Polynomial.C (b ^ 2 + 1)
  have hFa : F.aeval a₀ = ((u₀.val ^ 2 + v₀.val ^ 2 + 1 : ℕ) : ℤ_[ℓ]) := by
    simp only [F, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, a₀, b, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    ring
  have hFda : F.derivative.aeval a₀ = ((2 * u₀.val : ℕ) : ℤ_[ℓ]) := by
    have hd : F.derivative = Polynomial.C 2 * Polynomial.X := by
      simp only [F, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, add_zero]
      simp
    simp [hd, a₀]
  have hnorm : ‖F.aeval a₀‖ < ‖F.derivative.aeval a₀‖ ^ 2 := by
    have hn1 : ‖F.derivative.aeval a₀‖ = 1 := by
      rw [hFda, PadicInt.norm_def, PadicInt.coe_natCast]
      exact Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hndvd)
    have hn2 : ‖F.aeval a₀‖ < 1 := by
      rw [hFa, PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_natCast_lt_one_iff]
      exact hdvd
    rwa [hn1, one_pow]
  obtain ⟨a, ha, _⟩ := hensels_lemma hnorm
  refine ⟨a, b, ?_⟩
  have ha' : a ^ 2 + (b ^ 2 + 1) = 0 := by simpa [F] using ha
  linear_combination ha'

lemma padicInt_inv_nat (ℓ n : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ n) :
    ∃ r : ℤ_[ℓ], (n : ℤ_[ℓ]) * r = 1 := by
  have hu : IsUnit (n : ℤ_[ℓ]) := PadicInt.isUnit_iff.mpr (by
    rw [PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_natCast_eq_one_iff]
    exact (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hndvd)
  obtain ⟨u, hu'⟩ := hu
  exact ⟨↑u⁻¹, by rw [← hu']; exact Units.mul_inv u⟩

/-- Explicit `ℤ_[ℓ]`-isometry `(ℤ_[ℓ]^8, e8Q) ≅ (ℤ_[ℓ]^{4×2}, hypQ 4)` for EVERY prime `ℓ`
(including `ℓ = 2`!). -/
lemma exists_e8_hyp_isometry (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ M : Matrix (Fin 8) (Fin 4 × Bool) ℤ_[ℓ],
      ∀ x : Fin 4 × Bool → ℤ_[ℓ], e8Q (M *ᵥ x) = hypQ 4 x := by
  have hprime : ℓ.Prime := Fact.out
  by_cases h2 : ℓ = 2
  · -- `ℓ = 2`: split `E_8 ⊗ ℤ_[2]` into three orthogonal unimodular blocks of ranks `4 + 2 + 2`
    -- (since `3, 5 ∈ ℤ_[2]ˣ`) and trivialize each via `padicInt_quad_root`.
    obtain ⟨i3, hi3_nat⟩ := padicInt_inv_nat ℓ 3 (by rw [h2]; omega)
    have hi3 : (3 : ℤ_[ℓ]) * i3 = 1 := by simpa using hi3_nat
    obtain ⟨i5, hi5_nat⟩ := padicInt_inv_nat ℓ 5 (by rw [h2]; omega)
    have hi5 : (5 : ℤ_[ℓ]) * i5 = 1 := by simpa using hi5_nat
    have h2lt : ‖(2 : ℤ_[ℓ])‖ < 1 := by
      have : ((2 : ℤ_[ℓ]) : ℚ_[ℓ]) = ((2 : ℕ) : ℚ_[ℓ]) := rfl
      rw [PadicInt.norm_def, this, Padic.norm_natCast_lt_one_iff, h2]
    obtain ⟨a, ha⟩ := padicInt_quad_root ℓ 1 2 h2lt
    rw [one_mul] at ha
    obtain ⟨t₁, ht₁⟩ := padicInt_quad_root ℓ 1 (2 * i3) (by
      rw [mul_comm]; exact PadicInt.norm_lt_one_mul h2lt)
    rw [one_mul] at ht₁
    obtain ⟨t₂, ht₂⟩ := padicInt_quad_root ℓ (2 * i5) (2 * i3) (by
      rw [mul_comm (2 : ℤ_[ℓ]) i3]; exact PadicInt.norm_lt_one_mul h2lt)
    have hunit_one_add_two : ∀ z : ℤ_[ℓ], ∃ s : ℤ_[ℓ], (1 + 2 * z) * s = 1 := fun z => by
      have hlt : ‖(2 : ℤ_[ℓ]) * z‖ < 1 := by
        rw [mul_comm]; exact PadicInt.norm_lt_one_mul h2lt
      have hn1 : ‖(1 : ℤ_[ℓ]) + 2 * z‖ = 1 := by
        have hlt' : ‖((2 * z : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1 := hlt
        rw [PadicInt.norm_def, PadicInt.coe_add, PadicInt.coe_one,
          Padic.add_eq_max_of_ne (by rw [norm_one]; exact hlt'.ne'),
          norm_one, max_eq_left hlt'.le]
      obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr hn1
      exact ⟨↑u⁻¹, by rw [← hu]; exact Units.mul_inv u⟩
    obtain ⟨s₁, hs₁⟩ := hunit_one_add_two t₁
    obtain ⟨s₂, hs₂⟩ := hunit_one_add_two (2 * i5 * t₂)
    -- Block 1 (`A_2 ⊕ A_2` on coords `{0, 1, 5, 6}`):
    let u0 : Fin 8 → ℤ_[ℓ] := ![1, -a, 0, 0, 0, 1, 0, 0]
    let u1 : Fin 8 → ℤ_[ℓ] := ![a, 1 + a, 0, 0, 0, 0, 1, 0]
    let v0 : Fin 8 → ℤ_[ℓ] := i3 • (![0, 0, 0, 0, 0, 2, 1, 0] - u0 - u1)
    let v1 : Fin 8 → ℤ_[ℓ] := i3 • (![0, 0, 0, 0, 0, 1, 2, 0] - u1)
    -- Block 2 (orthogonal rank-2 unimodular block):
    let p2 : Fin 8 → ℤ_[ℓ] := ![i3, 2 * i3, 1, 0, 0, 0, 0, 0]
    let q2 : Fin 8 → ℤ_[ℓ] := ![0, 0, 0, 0, 0, 0, 0, -1]
    let u2 : Fin 8 → ℤ_[ℓ] := p2 + t₁ • q2
    let v2 : Fin 8 → ℤ_[ℓ] := s₁ • q2 - (s₁ ^ 2) • u2
    -- Block 3 (remaining orthogonal rank-2 unimodular block):
    let p3 : Fin 8 → ℤ_[ℓ] := ![0, 0, 0, 0, 1, 2 * i3, i3, 0]
    let q3 : Fin 8 → ℤ_[ℓ] := ![-2 * i5, -4 * i5, -6 * i5, -1, 0, 0, 0, -3 * i5]
    let u3 : Fin 8 → ℤ_[ℓ] := p3 + t₂ • q3
    let v3 : Fin 8 → ℤ_[ℓ] := s₂ • q3 - (2 * i5 * s₂ ^ 2) • u3
    let col : Fin 4 × Bool → (Fin 8 → ℤ_[ℓ]) := fun ⟨m, b⟩ =>
      match m, b with
      | 0, false => u0
      | 0, true => v0
      | 1, false => u1
      | 1, true => v1
      | 2, false => u2
      | 2, true => v2
      | 3, false => u3
      | 3, true => v3
    let M : Matrix (Fin 8) (Fin 4 × Bool) ℤ_[ℓ] := Matrix.of fun i p => col p i
    -- Clean algebraic identities for the 3 orthogonal blocks:
    have hp2Q : e8Q p2 = 2 * i3 := by
      simp only [e8Q, p2, Matrix.cons_val]; linear_combination (i3 - 1) * hi3
    have hq2Q : e8Q q2 = 1 := by simp only [e8Q, q2, Matrix.cons_val]; ring
    have hpq2B : e8B p2 q2 = 1 := by simp only [e8B_explicit, p2, q2, Matrix.cons_val]; ring
    have hp3Q : e8Q p3 = 2 * i3 := by
      simp only [e8Q, p3, Matrix.cons_val]; linear_combination (i3 - 1) * hi3
    have hq3Q : e8Q q3 = 2 * i5 := by
      simp only [e8Q, q3, Matrix.cons_val]; linear_combination (3 * i5 - 1) * hi5
    have hpq3B : e8B p3 q3 = 1 := by simp only [e8B_explicit, p3, q3, Matrix.cons_val]; ring
    have hu2Q : e8Q u2 = 0 := by
      change e8Q (p2 + t₁ • q2) = 0
      rw [e8Q_add, e8Q_smul, e8B_smul_right, hp2Q, hq2Q, hpq2B]; linear_combination ht₁
    have hu2q2B : e8B u2 q2 = 1 + 2 * t₁ := by
      change e8B (p2 + t₁ • q2) q2 = _
      rw [e8B_add_left, e8B_smul_left, e8B_self, hpq2B, hq2Q]; ring
    have hv2Q : e8Q v2 = 0 := by
      change e8Q (s₁ • q2 - (s₁ ^ 2) • u2) = 0
      rw [e8Q_sub, e8Q_smul, e8Q_smul, e8B_smul_left, e8B_smul_right, hq2Q, hu2Q,
        e8B_comm q2 u2, hu2q2B]; linear_combination (-s₁ ^ 2) * hs₁
    have hu3Q : e8Q u3 = 0 := by
      change e8Q (p3 + t₂ • q3) = 0
      rw [e8Q_add, e8Q_smul, e8B_smul_right, hp3Q, hq3Q, hpq3B]; linear_combination ht₂
    have hu3q3B : e8B u3 q3 = 1 + 4 * i5 * t₂ := by
      change e8B (p3 + t₂ • q3) q3 = _
      rw [e8B_add_left, e8B_smul_left, e8B_self, hpq3B, hq3Q]; ring
    have hv3Q : e8Q v3 = 0 := by
      change e8Q (s₂ • q3 - (2 * i5 * s₂ ^ 2) • u3) = 0
      rw [e8Q_sub, e8Q_smul, e8Q_smul, e8B_smul_left, e8B_smul_right, hq3Q, hu3Q,
        e8B_comm q3 u3, hu3q3B]; linear_combination (-2 * i5 * s₂ ^ 2) * hs₂
    have hQcol : ∀ p : Fin 4 × Bool, e8Q (col p) = 0 := by
      rintro ⟨m, b⟩
      fin_cases m <;> cases b
      · simp only [col, u0, e8Q, Matrix.cons_val]; linear_combination ha
      · simp only [col, v0, u0, u1, e8Q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Matrix.cons_val]; linear_combination i3 ^ 2 * ha
      · simp only [col, u1, e8Q, Matrix.cons_val]; linear_combination ha
      · simp only [col, v1, u1, e8Q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Matrix.cons_val]; linear_combination i3 ^ 2 * ha
      · exact hu2Q
      · exact hv2Q
      · exact hu3Q
      · exact hv3Q
    have hBcol : ∀ p q : Fin 4 × Bool,
        e8B (col p) (col q) = if p = (q.1, !q.2) then 1 else 0 := by
      have hpair : ∀ (m : Fin 4), e8B (col (m, false)) (col (m, true)) = 1 := by
        intro m; fin_cases m
        · simp only [col, u0, v0, u1, e8B_explicit, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, Matrix.cons_val]; linear_combination (-i3) * ha + hi3
        · simp only [col, u1, v1, e8B_explicit, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, Matrix.cons_val]; linear_combination (-2 * i3) * ha + hi3
        · have hv2' : v2 = s₁ • q2 + (-(s₁ ^ 2)) • u2 := by
            dsimp only [v2]; rw [sub_eq_add_neg, neg_smul]
          change e8B u2 v2 = 1
          rw [hv2', e8B_add_right, e8B_smul_right, e8B_smul_right, e8B_self, hu2Q, hu2q2B]
          linear_combination hs₁
        · have hv3' : v3 = s₂ • q3 + (-(2 * i5 * s₂ ^ 2)) • u3 := by
            dsimp only [v3]; rw [sub_eq_add_neg, neg_smul]
          change e8B u3 v3 = 1
          rw [hv3', e8B_add_right, e8B_smul_right, e8B_smul_right, e8B_self, hu3Q, hu3q3B]
          linear_combination hs₂
      have hb01 : e8B u0 u1 = 0 ∧ e8B u0 v1 = 0 ∧ e8B v0 u1 = 0 ∧ e8B v0 v1 = 0 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [e8B_explicit, u0, u1, Matrix.cons_val]; linear_combination -ha
        · simp only [e8B_explicit, u0, v1, u1, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Matrix.cons_val]; linear_combination i3 * ha
        · simp only [e8B_explicit, v0, u0, u1, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Matrix.cons_val]; linear_combination (-i3) * ha
        · simp only [e8B_explicit, v0, v1, u0, u1, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Matrix.cons_val]; linear_combination i3 ^ 2 * ha
      let w0 : Fin 8 → ℤ_[ℓ] := ![0, 0, 0, 0, 0, 2, 1, 0]
      let w1 : Fin 8 → ℤ_[ℓ] := ![0, 0, 0, 0, 0, 1, 2, 0]
      have hlinB : ∀ (y : Fin 8 → ℤ_[ℓ]),
          e8B u0 y = 0 → e8B u1 y = 0 → e8B w0 y = 0 → e8B w1 y = 0 →
          e8B v0 y = 0 ∧ e8B v1 y = 0 := fun y h1 h2 h3 h4 => by
        refine ⟨?_, ?_⟩
        · have hv0' : v0 = i3 • (w0 + (-1 : ℤ_[ℓ]) • u0 + (-1 : ℤ_[ℓ]) • u1) := by
            change i3 • (w0 - u0 - u1) = _
            simp only [sub_eq_add_neg, neg_smul, one_smul]
          rw [hv0']; simp only [e8B_smul_left, e8B_add_left, h1, h2, h3, mul_zero, add_zero]
        · have hv1' : v1 = i3 • (w1 + (-1 : ℤ_[ℓ]) • u1) := by
            change i3 • (w1 - u1) = _
            simp only [sub_eq_add_neg, neg_smul, one_smul]
          rw [hv1']; simp only [e8B_smul_left, e8B_add_left, h2, h4, mul_zero, add_zero]
      have hup2 : e8B u0 p2 = 0 := by
        simp only [e8B_explicit, u0, p2, Matrix.cons_val]; linear_combination (-a) * hi3
      have hu1p2 : e8B u1 p2 = 0 := by
        simp only [e8B_explicit, u1, p2, Matrix.cons_val]; linear_combination (1 + a) * hi3
      have hw0p2 : e8B w0 p2 = 0 := by simp only [e8B_explicit, w0, p2, Matrix.cons_val]; ring
      have hw1p2 : e8B w1 p2 = 0 := by simp only [e8B_explicit, w1, p2, Matrix.cons_val]; ring
      have hup2v := hlinB p2 hup2 hu1p2 hw0p2 hw1p2
      have huq2 : e8B u0 q2 = 0 := by simp only [e8B_explicit, u0, q2, Matrix.cons_val]; ring
      have hu1q2 : e8B u1 q2 = 0 := by simp only [e8B_explicit, u1, q2, Matrix.cons_val]; ring
      have hw0q2 : e8B w0 q2 = 0 := by simp only [e8B_explicit, w0, q2, Matrix.cons_val]; ring
      have hw1q2 : e8B w1 q2 = 0 := by simp only [e8B_explicit, w1, q2, Matrix.cons_val]; ring
      have huq2v := hlinB q2 huq2 hu1q2 hw0q2 hw1q2
      have horth12 : ∀ w ∈ ({u0, v0, u1, v1} : Set (Fin 8 → ℤ_[ℓ])),
          e8B w p2 = 0 ∧ e8B w q2 = 0 := by
        rintro w (rfl | rfl | rfl | rfl)
        · exact ⟨hup2, huq2⟩
        · exact ⟨hup2v.1, huq2v.1⟩
        · exact ⟨hu1p2, hu1q2⟩
        · exact ⟨hup2v.2, huq2v.2⟩
      have hup3 : e8B u0 p3 = 0 := by
        simp only [e8B_explicit, u0, p3, Matrix.cons_val]; linear_combination hi3
      have hu1p3 : e8B u1 p3 = 0 := by simp only [e8B_explicit, u1, p3, Matrix.cons_val]; ring
      have hw0p3 : e8B w0 p3 = 0 := by
        simp only [e8B_explicit, w0, p3, Matrix.cons_val]; linear_combination 2 * hi3
      have hw1p3 : e8B w1 p3 = 0 := by
        simp only [e8B_explicit, w1, p3, Matrix.cons_val]; linear_combination hi3
      have hup3v := hlinB p3 hup3 hu1p3 hw0p3 hw1p3
      have huq3 : e8B u0 q3 = 0 := by simp only [e8B_explicit, u0, q3, Matrix.cons_val]; ring
      have hu1q3 : e8B u1 q3 = 0 := by simp only [e8B_explicit, u1, q3, Matrix.cons_val]; ring
      have hw0q3 : e8B w0 q3 = 0 := by simp only [e8B_explicit, w0, q3, Matrix.cons_val]; ring
      have hw1q3 : e8B w1 q3 = 0 := by simp only [e8B_explicit, w1, q3, Matrix.cons_val]; ring
      have huq3v := hlinB q3 huq3 hu1q3 hw0q3 hw1q3
      have horth13 : ∀ w ∈ ({u0, v0, u1, v1} : Set (Fin 8 → ℤ_[ℓ])),
          e8B w p3 = 0 ∧ e8B w q3 = 0 := by
        rintro w (rfl | rfl | rfl | rfl)
        · exact ⟨hup3, huq3⟩
        · exact ⟨hup3v.1, huq3v.1⟩
        · exact ⟨hu1p3, hu1q3⟩
        · exact ⟨hup3v.2, huq3v.2⟩
      have horth23 : e8B p2 p3 = 0 ∧ e8B p2 q3 = 0 ∧ e8B q2 p3 = 0 ∧ e8B q2 q3 = 0 :=
        ⟨by simp only [e8B_explicit, p2, p3, Matrix.cons_val]; ring,
         by simp only [e8B_explicit, p2, q3, Matrix.cons_val]; linear_combination -hi5,
         by simp only [e8B_explicit, q2, p3, Matrix.cons_val]; ring,
         by simp only [e8B_explicit, q2, q3, Matrix.cons_val]; ring⟩
      have hu2v2 : ∀ (w : Fin 8 → ℤ_[ℓ]), e8B w p2 = 0 → e8B w q2 = 0 →
          e8B w u2 = 0 ∧ e8B w v2 = 0 := fun w h1 h2 => by
        have hu : e8B w u2 = 0 := by
          change e8B w (p2 + t₁ • q2) = 0
          rw [e8B_add_right, e8B_smul_right, h1, h2, mul_zero, add_zero]
        refine ⟨hu, ?_⟩
        change e8B w (s₁ • q2 - (s₁ ^ 2) • u2) = 0
        rw [show s₁ • q2 - (s₁ ^ 2) • u2 = s₁ • q2 + (-(s₁ ^ 2)) • u2 by
          ext k; simp [sub_eq_add_neg],
          e8B_add_right, e8B_smul_right, e8B_smul_right, h2, hu, mul_zero, mul_zero, add_zero]
      have hu3v3 : ∀ (w : Fin 8 → ℤ_[ℓ]), e8B w p3 = 0 → e8B w q3 = 0 →
          e8B w u3 = 0 ∧ e8B w v3 = 0 := fun w h1 h2 => by
        have hu : e8B w u3 = 0 := by
          change e8B w (p3 + t₂ • q3) = 0
          rw [e8B_add_right, e8B_smul_right, h1, h2, mul_zero, add_zero]
        refine ⟨hu, ?_⟩
        change e8B w (s₂ • q3 - (2 * i5 * s₂ ^ 2) • u3) = 0
        rw [show s₂ • q3 - (2 * i5 * s₂ ^ 2) • u3 = s₂ • q3 + (-(2 * i5 * s₂ ^ 2)) • u3 by
          ext k; simp [sub_eq_add_neg],
          e8B_add_right, e8B_smul_right, e8B_smul_right, h2, hu, mul_zero, mul_zero, add_zero]
      rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
      by_cases hm : m₁ = m₂
      · subst hm
        by_cases hb : b₁ = b₂
        · subst hb; simp [e8B_self, hQcol]
        · cases b₁ <;> cases b₂
          · exact False.elim (hb rfl)
          · simpa using hpair m₁
          · rw [e8B_comm]; simpa using hpair m₁
          · exact False.elim (hb rfl)
      · have hne : ((m₁, b₁) : Fin 4 × Bool) ≠ (m₂, !b₂) := fun h => hm (congrArg Prod.fst h)
        rw [if_neg hne]
        have h12 : ∀ b c : Bool,
            e8B (col (b.rec 0 1, c)) (col (2, false)) = 0 ∧
            e8B (col (b.rec 0 1, c)) (col (2, true)) = 0 := by
          intro b c
          have hmem : col (b.rec 0 1, c) ∈ ({u0, v0, u1, v1} : Set (Fin 8 → ℤ_[ℓ])) := by
            cases b <;> cases c <;> simp [col]
          exact hu2v2 _ (horth12 _ hmem).1 (horth12 _ hmem).2
        have h13 : ∀ b c : Bool,
            e8B (col (b.rec 0 1, c)) (col (3, false)) = 0 ∧
            e8B (col (b.rec 0 1, c)) (col (3, true)) = 0 := by
          intro b c
          have hmem : col (b.rec 0 1, c) ∈ ({u0, v0, u1, v1} : Set (Fin 8 → ℤ_[ℓ])) := by
            cases b <;> cases c <;> simp [col]
          exact hu3v3 _ (horth13 _ hmem).1 (horth13 _ hmem).2
        have h23 : ∀ c : Bool,
            e8B (col (2, c)) (col (3, false)) = 0 ∧ e8B (col (2, c)) (col (3, true)) = 0 := by
          intro c
          have hp := hu3v3 p2 horth23.1 horth23.2.1
          have hq := hu3v3 q2 horth23.2.2.1 horth23.2.2.2
          have hf : ∀ d : Bool, e8B (col (3, d)) (col (2, c)) = 0 := fun d => by
            cases d <;> cases c
            · exact (hu2v2 u3 (e8B_comm p2 u3 ▸ hp.1) (e8B_comm q2 u3 ▸ hq.1)).1
            · exact (hu2v2 u3 (e8B_comm p2 u3 ▸ hp.1) (e8B_comm q2 u3 ▸ hq.1)).2
            · exact (hu2v2 v3 (e8B_comm p2 v3 ▸ hp.2) (e8B_comm q2 v3 ▸ hq.2)).1
            · exact (hu2v2 v3 (e8B_comm p2 v3 ▸ hp.2) (e8B_comm q2 v3 ▸ hq.2)).2
          exact ⟨by rw [e8B_comm]; exact hf false, by rw [e8B_comm]; exact hf true⟩
        fin_cases m₁ <;> fin_cases m₂ <;> try exact False.elim (hm rfl)
        · cases b₁ <;> cases b₂ <;> simp [col, hb01]
        · cases b₂; exact (h12 false b₁).1; exact (h12 false b₁).2
        · cases b₂; exact (h13 false b₁).1; exact (h13 false b₁).2
        · rw [e8B_comm]; cases b₁ <;> cases b₂ <;> simp [col, hb01]
        · cases b₂; exact (h12 true b₁).1; exact (h12 true b₁).2
        · cases b₂; exact (h13 true b₁).1; exact (h13 true b₁).2
        · rw [e8B_comm]; cases b₁; exact (h12 false b₂).1; exact (h12 false b₂).2
        · rw [e8B_comm]; cases b₁; exact (h12 true b₂).1; exact (h12 true b₂).2
        · cases b₂; exact (h23 b₁).1; exact (h23 b₁).2
        · rw [e8B_comm]; cases b₁; exact (h13 false b₂).1; exact (h13 false b₂).2
        · rw [e8B_comm]; cases b₁; exact (h13 true b₂).1; exact (h13 true b₂).2
        · rw [e8B_comm]; cases b₁; exact (h23 b₂).1; exact (h23 b₂).2
    refine ⟨M, fun x => ?_⟩
    have hsum : M *ᵥ x = ∑ p : Fin 4 × Bool, x p • col p := by
      ext i; simp [M, Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]
    have hind : ∀ (s : Finset (Fin 4 × Bool)),
        e8Q (∑ p ∈ s, x p • col p) =
          ∑ p ∈ s, ∑ q ∈ s, if p = (q.1, !q.2) ∧ p.2 = false then x p * x q else 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [e8Q_zero]
      | cons p s hps ihs =>
        rw [Finset.sum_cons, e8Q_add, e8Q_smul, hQcol p, mul_zero, zero_add, ihs]
        have hb : e8B (x p • col p) (∑ q ∈ s, x q • col q) =
            ∑ q ∈ s, x p * x q * (if p = (q.1, !q.2) then 1 else 0) := by
          rw [e8B_smul_left]
          have : ∀ (t : Finset (Fin 4 × Bool)),
              e8B (col p) (∑ q ∈ t, x q • col q) =
                ∑ q ∈ t, x q * (if p = (q.1, !q.2) then 1 else 0) := by
            intro t
            induction t using Finset.cons_induction with
            | empty => simp [e8B_zero_right]
            | cons q t hqt iht =>
              rw [Finset.sum_cons, e8B_add_right, e8B_smul_right, hBcol, iht, Finset.sum_cons]
          rw [this, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        rw [hb, Finset.sum_cons]
        simp only [Finset.sum_cons]
        have hdiag : ¬ (p = (p.1, !p.2) ∧ p.2 = false) := by rcases p with ⟨_, _ | _⟩ <;> simp
        rw [if_neg hdiag, zero_add, Finset.sum_add_distrib]
        have hmatch : (∑ q ∈ s, x p * x q * (if p = (q.1, !q.2) then 1 else 0)) =
            (∑ q ∈ s, if p = (q.1, !q.2) ∧ p.2 = false then x p * x q else 0) +
            (∑ q ∈ s, if q = (p.1, !p.2) ∧ q.2 = false then x q * x p else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          rcases p with ⟨m₁, _ | _⟩ <;> rcases q with ⟨m₂, _ | _⟩ <;>
            (by_cases hm : m₁ = m₂
             · subst hm; simp [mul_comm]
             · simp [hm, Ne.symm hm])
        linear_combination hmatch
    rw [hind Finset.univ]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hypQ]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Bool.true_eq_false, and_false, ↓reduceIte, add_zero, Finset.sum_const_zero,
      zero_add, and_true]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'; simp [hm'.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  · -- Odd prime `ℓ`: `2 ∈ ℤ_[ℓ]ˣ`, so `e8PInvMat ℤ_[ℓ]` maps `stdQ` to `e8Q`, and
    -- `a^2 + b^2 + 1 = 0` maps `hypQ 4` to `stdQ`.
    obtain ⟨half, hhalf_nat⟩ := padicInt_inv_nat ℓ 2 (fun hd =>
      h2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hprime.ne_one))
    have hhalf : (2 : ℤ_[ℓ]) * half = 1 := by simpa using hhalf_nat
    obtain ⟨a, b, hab⟩ := exists_sum_sq_eq_neg_one_padicInt ℓ h2
    let i2 := half
    let N : Matrix (Fin 8) (Fin 4 × Bool) ℤ_[ℓ] := Matrix.of fun i p =>
      let i4 : ℤ_[ℓ] := half ^ 2
      let blk : Fin 4 → (Bool → ℤ_[ℓ]) → (Bool → ℤ_[ℓ]) → ℤ_[ℓ] := fun r c0 c1 =>
        match r with
        | 0 => a * c0 false - i4 * a * c0 true - b * c1 false + i4 * b * c1 true
        | 1 => b * c0 false - i4 * b * c0 true + a * c1 false - i4 * a * c1 true
        | 2 => c0 false + i4 * c0 true
        | 3 => c1 false + i4 * c1 true
      if hi : i.1 < 4 then
        if p.1 = 0 then blk ⟨i.1, hi⟩ (fun t => if p.2 = t then 1 else 0) (fun _ => 0)
        else if p.1 = 1 then blk ⟨i.1, hi⟩ (fun _ => 0) (fun t => if p.2 = t then 1 else 0)
        else 0
      else
        if p.1 = 2 then
          blk ⟨i.1 - 4, by have hilt := i.2; omega⟩ (fun t => if p.2 = t then 1 else 0) (fun _ => 0)
        else if p.1 = 3 then
          blk ⟨i.1 - 4, by have hilt := i.2; omega⟩ (fun _ => 0) (fun t => if p.2 = t then 1 else 0)
        else 0
    have hstdN : ∀ x : Fin 4 × Bool → ℤ_[ℓ], stdQ (N *ᵥ x) = hypQ 4 x := by
      intro x
      let i4 : ℤ_[ℓ] := half ^ 2
      have h4 : ∀ (u0 v0 u1 v1 : ℤ_[ℓ]),
          (a * u0 - i4 * a * v0 - b * u1 + i4 * b * v1) ^ 2 +
          (b * u0 - i4 * b * v0 + a * u1 - i4 * a * v1) ^ 2 +
          (u0 + i4 * v0) ^ 2 + (u1 + i4 * v1) ^ 2 = u0 * v0 + u1 * v1 := fun u0 v0 u1 v1 => by
        dsimp only [i4]
        linear_combination
          ((u0 - half ^ 2 * v0) ^ 2 + (u1 - half ^ 2 * v1) ^ 2) * hab +
          ((u0 * v0 + u1 * v1) * (2 * half + 1)) * hhalf
      have hmv : N *ᵥ x =
          ![a * x (0, false) - i4 * a * x (0, true) - b * x (1, false) + i4 * b * x (1, true),
            b * x (0, false) - i4 * b * x (0, true) + a * x (1, false) - i4 * a * x (1, true),
            x (0, false) + i4 * x (0, true),
            x (1, false) + i4 * x (1, true),
            a * x (2, false) - i4 * a * x (2, true) - b * x (3, false) + i4 * b * x (3, true),
            b * x (2, false) - i4 * b * x (2, true) + a * x (3, false) - i4 * a * x (3, true),
            x (2, false) + i4 * x (2, true),
            x (3, false) + i4 * x (3, true)] := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
          Fintype.sum_bool, N, Matrix.of_apply]
        fin_cases r <;> simp <;> ring
      rw [hmv, stdQ_explicit]
      simp only [Matrix.cons_val, hypQ, Fin.sum_univ_four]
      linear_combination
        h4 (x (0, false)) (x (0, true)) (x (1, false)) (x (1, true)) +
        h4 (x (2, false)) (x (2, true)) (x (3, false)) (x (3, true))
    refine ⟨e8PInvMat ℤ_[ℓ] * N, fun x => ?_⟩
    rw [← Matrix.mulVec_mulVec, e8Q_e8PInvMat half hhalf, hstdN]

lemma e8Gram_det_one (R : Type*) [CommRing R] : (e8Gram R).det = 1 := by
  have hmap : e8Gram R = (e8Gram ℤ).map (Int.castRingHom R) := by
    ext i j
    have hm := e8B_map (Int.castRingHom R) (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ))
    have hs : ∀ k : Fin 8, (Int.castRingHom R) ∘ Pi.single k (1 : ℤ) = Pi.single k (1 : R) := by
      intro k; ext a; by_cases hak : a = k <;> simp [hak]
    simp only [e8Gram, Matrix.of_apply, Matrix.map_apply, ← hm, hs]
  have hZ : (e8Gram ℤ).det = 1 := by
    have hP : e8TwoPInt.transpose * e8TwoPInt = (2 : ℤ) • e8Gram ℤ := by
      have hmapZ : e8TwoPInt.map (algebraMap ℤ ℤ) = e8TwoPInt := by ext a b; rfl
      ext i j
      let ei : Fin 8 → ℤ := Pi.single i 1
      let ej : Fin 8 → ℤ := Pi.single j 1
      have h1 : stdQ (e8TwoPInt *ᵥ (ei + ej)) = 4 * e8Q (ei + ej) := by
        have ht := stdQ_e8TwoP (ei + ej); rwa [hmapZ] at ht
      have h2 : stdQ (e8TwoPInt *ᵥ ei) = 4 * e8Q ei := by
        have ht := stdQ_e8TwoP ei; rwa [hmapZ] at ht
      have h3 : stdQ (e8TwoPInt *ᵥ ej) = 4 * e8Q ej := by
        have ht := stdQ_e8TwoP ej; rwa [hmapZ] at ht
      have hdiff : stdQ (e8TwoPInt *ᵥ (ei + ej)) -
          stdQ (e8TwoPInt *ᵥ ei) - stdQ (e8TwoPInt *ᵥ ej) =
          2 * (e8TwoPInt.transpose * e8TwoPInt) i j := by
        rw [Matrix.mulVec_add, stdQ_add]
        have hd : dotProduct (e8TwoPInt *ᵥ ei) (e8TwoPInt *ᵥ ej) =
            (e8TwoPInt.transpose * e8TwoPInt) i j := by
          simp [ei, ej, Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
        rw [hd]; ring
      have hrhs : 4 * e8Q (ei + ej) - 4 * e8Q ei - 4 * e8Q ej = 4 * (e8Gram ℤ) i j := by
        have hb : e8B ei ej = e8Gram ℤ i j := rfl
        rw [← hb]; simp only [e8B]; ring
      simp only [Matrix.smul_apply, smul_eq_mul]; omega
    let σc : Equiv.Perm (Fin 8) := Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7
    let σr : Equiv.Perm (Fin 8) := Equiv.swap 0 7 * σc
    have hσc : (![0, 1, 3, 2, 5, 4, 7, 6] : Fin 8 → Fin 8) = σc := by
      ext k; fin_cases k <;> rfl
    have hσr : (![7, 1, 3, 2, 5, 4, 0, 6] : Fin 8 → Fin 8) = σr := by
      ext k; fin_cases k <;> rfl
    let T : Matrix (Fin 8) (Fin 8) ℤ :=
      e8PInvInt.submatrix ![7, 1, 3, 2, 5, 4, 0, 6] ![0, 1, 3, 2, 5, 4, 7, 6]
    have hTdet : T.det = 16 := by
      have hut : T.BlockTriangular id := by
        intro i j hij
        have hlt : j.1 < i.1 := hij
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hlt (by dsimp at hlt; omega) | rfl
      rw [Matrix.det_of_isUpperTriangular hut, Fin.prod_univ_eight]
      rfl
    have hIdet_sq : e8PInvInt.det ^ 2 = 256 := by
      let e1 : ℤ := ((Equiv.Perm.sign σr : ℤˣ) : ℤ)
      let e2 : ℤ := ((Equiv.Perm.sign σc : ℤˣ) : ℤ)
      have hsub : T.det = e1 * (e2 * e8PInvInt.det) := by
        have hTeq : T = e8PInvInt.submatrix σr σc := by simp only [T, hσr, hσc]
        rw [hTeq, show e8PInvInt.submatrix σr σc =
            (e8PInvInt.submatrix id σc).submatrix σr id from rfl,
          Matrix.det_permute, show e8PInvInt.submatrix id σc =
            (e8PInvInt.transpose.submatrix σc id).transpose from rfl,
          Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
        rfl
      have hs1 : e1 ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σr) with h | h <;> simp [e1, h]
      have hs2 : e2 ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σc) with h | h <;> simp [e2, h]
      have hsq : T.det ^ 2 = e8PInvInt.det ^ 2 := by
        rw [hsub]
        linear_combination (e8PInvInt.det ^ 2 * e2 ^ 2) * hs1 + (e8PInvInt.det ^ 2) * hs2
      rw [← hsq, hTdet]; norm_num
    have hmul : e8TwoPInt.det * e8PInvInt.det = 256 := by
      have hm := congrArg Matrix.det e8TwoPInt_mul_PInvInt
      rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one] at hm
      linarith
    have hPdet_sq : e8TwoPInt.det ^ 2 = 256 := by
      have h1 : e8TwoPInt.det ^ 2 * 256 = 256 * 256 := by
        calc e8TwoPInt.det ^ 2 * 256 = (e8TwoPInt.det * e8PInvInt.det) ^ 2 := by
              rw [← hIdet_sq]; ring
          _ = 256 * 256 := by rw [hmul]; norm_num
      omega
    have hd := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, hPdet_sq, Matrix.det_smul,
      Fintype.card_fin] at hd
    omega
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hZ, map_one]

/-- Every element of `SO(E_8)(ℚ_[ℓ])` with entries in `ℤ_[ℓ]` has spinor norm represented by a
`p`-adic unit `u ∈ ℚ_[ℓ]` (`‖u‖ = 1`), for EVERY prime `ℓ` (including `ℓ = 2`!). -/
lemma det_conj_rect {K : Type*} [CommRing K] (e : Fin 8 ≃ Fin 4 × Bool)
    (A : Matrix (Fin 8) (Fin 4 × Bool) K) (B : Matrix (Fin 4 × Bool) (Fin 8) K)
    (hAB : A * B = 1) (X : Matrix (Fin 4 × Bool) (Fin 4 × Bool) K) :
    (A * X * B).det = X.det := by
  let A' : Matrix (Fin 8) (Fin 8) K := A.submatrix id e
  let B' : Matrix (Fin 8) (Fin 8) K := B.submatrix e id
  let X' : Matrix (Fin 8) (Fin 8) K := X.submatrix e e
  have heq : A * X * B = A' * X' * B' := by
    ext i j
    simp only [Matrix.mul_apply, A', B', X', Matrix.submatrix_apply, id_eq]
    refine Fintype.sum_equiv e.symm (fun q => (∑ p, A i p * X p q) * B q j)
      (fun b => (∑ a, A i (e a) * X (e a) (e b)) * B (e b) j) fun q => ?_
    simp only [Equiv.apply_symm_apply]
    congr 1
    exact Fintype.sum_equiv e.symm (fun p => A i p * X p q)
      (fun a => A i (e a) * X (e a) q) fun p => by simp only [Equiv.apply_symm_apply]
  have h1 : A' * B' = 1 := by
    ext i j
    have hij := congrFun (congrFun hAB i) j
    simp only [Matrix.mul_apply, A', B', Matrix.submatrix_apply, id_eq] at hij ⊢
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans hij
  have hxdet : X'.det = X.det := Matrix.det_reindex_self e.symm X
  rw [heq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h1,
    Matrix.det_one, one_mul, hxdet]

lemma spinorNorm_padicInt_unit (ℓ : ℕ) [Fact ℓ.Prime] (g : soE8Z.points ℚ_[ℓ])
    (hint : ∀ i j : Fin 8, ‖g.1.val i j‖ ≤ 1) :
    ∃ (u : ℚ_[ℓ]) (hu : u ≠ 0), ‖u‖ = 1 ∧ spinorNorm ℚ_[ℓ] g = sqMk hu := by
  let gZ : Matrix (Fin 8) (Fin 8) ℤ_[ℓ] := Matrix.of fun i j => ⟨g.1.val i j, hint i j⟩
  have hgZ_map : gZ.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) = g.1.val := by ext i j; rfl
  have hgSO : IsE8SO g.1.val := (mem_soE8Z_points_iff_field g.1).mp g.2
  have hgZ_Q : ∀ x : Fin 8 → ℤ_[ℓ], e8Q (gZ *ᵥ x) = e8Q x := fun x => by
    apply Subtype.ext
    have h1 : algebraMap ℤ_[ℓ] ℚ_[ℓ] (e8Q (gZ *ᵥ x)) =
        e8Q (g.1.val *ᵥ (algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ x)) := by
      rw [← e8Q_map]
      have hmv : (algebraMap ℤ_[ℓ] ℚ_[ℓ]) ∘ (gZ *ᵥ x) =
          g.1.val *ᵥ (algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ x) := by
        ext i; simp [← hgZ_map, Matrix.mulVec, dotProduct]
      rw [hmv]
    have h2 : algebraMap ℤ_[ℓ] ℚ_[ℓ] (e8Q x) = e8Q (algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ x) :=
      (e8Q_map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) x).symm
    exact h1.trans ((hgSO.1 _).trans h2.symm)
  obtain ⟨M, hMQ⟩ := exists_e8_hyp_isometry ℓ
  -- Construct `M_inv : Matrix (Fin 4 × Bool) (Fin 8) ℤ_[ℓ]` via `Mᵀ * e8Gram * M = hypSwap 4`!
  have hMG : M.transpose * e8Gram ℤ_[ℓ] * M = hypSwap 4 ℤ_[ℓ] := by
    ext p q
    have h1 := hMQ (Pi.single p 1 + Pi.single q 1)
    have h2 := hMQ (Pi.single p 1)
    have h3 := hMQ (Pi.single q 1)
    rw [Matrix.mulVec_add, e8Q_add, hypQ_add, h2, h3] at h1
    have hbp : e8B (M *ᵥ Pi.single p 1) (M *ᵥ Pi.single q 1) =
      hypB 4 (Pi.single p 1) (Pi.single q 1) := by
      linear_combination h1
    have hbp'' : dotProduct (Pi.single p (1 : ℤ_[ℓ]))
        ((M.transpose * (e8Gram ℤ_[ℓ] * M)) *ᵥ Pi.single q 1) =
        dotProduct (Pi.single p 1) (hypSwap 4 ℤ_[ℓ] *ᵥ Pi.single q 1) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
        ← Matrix.mulVec_mulVec, ← e8B_eq_dotProduct, hbp, hypB_eq_dotProduct]
    have hbp := hbp''
    have hl : dotProduct (Pi.single p (1 : ℤ_[ℓ]))
        ((M.transpose * (e8Gram ℤ_[ℓ] * M)) *ᵥ Pi.single q 1) =
        (M.transpose * e8Gram ℤ_[ℓ] * M) p q := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.mul_assoc]
    have hr : dotProduct (Pi.single p (1 : ℤ_[ℓ])) (hypSwap 4 ℤ_[ℓ] *ᵥ Pi.single q 1) =
        hypSwap 4 ℤ_[ℓ] p q := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rwa [hl, hr] at hbp
  let Minv : Matrix (Fin 4 × Bool) (Fin 8) ℤ_[ℓ] := hypSwap 4 ℤ_[ℓ] * M.transpose * e8Gram ℤ_[ℓ]
  have hMinv_M : Minv * M = 1 := by
    simp only [Minv, Matrix.mul_assoc]
    rw [show M.transpose * (e8Gram ℤ_[ℓ] * M) = M.transpose * e8Gram ℤ_[ℓ] * M by
      rw [Matrix.mul_assoc], hMG, hypSwap_mul_self]
  let e84 : Fin 8 ≃ Fin 4 × Bool :=
    { toFun := fun i => (⟨i.1 / 2, by omega⟩, if i.1 % 2 = 1 then true else false)
      invFun := fun ⟨m, b⟩ => ⟨2 * m.1 + if b then 1 else 0, by cases b <;> simp <;> omega⟩
      left_inv := fun i => Fin.ext (by
        dsimp
        by_cases h : i.1 % 2 = 1 <;> simp [h] <;> omega)
      right_inv := fun ⟨m, b⟩ => by
        cases b
        · have h0 : (2 * m.1 + 0) % 2 ≠ 1 := by omega
          exact Prod.ext (Fin.ext (by dsimp; omega)) (by simp)
        · have h1 : (2 * m.1 + 1) % 2 = 1 := by omega
          exact Prod.ext (Fin.ext (by dsimp; omega)) (by simp [h1]) }
  have hM_Minv : M * Minv = 1 := by
    let M' : Matrix (Fin 8) (Fin 8) ℤ_[ℓ] := M.submatrix id e84
    let N' : Matrix (Fin 8) (Fin 8) ℤ_[ℓ] := Minv.submatrix e84 id
    have hNM : N' * M' = 1 := by
      ext i j
      have := congrFun (congrFun hMinv_M (e84 i)) (e84 j)
      simpa [N', M', Matrix.mul_apply, Matrix.one_apply, e84.apply_eq_iff_eq] using this
    have hMN : M' * N' = 1 := mul_eq_one_comm.mp hNM
    ext i j
    have := congrFun (congrFun hMN i) j
    simpa [M', N', Matrix.mul_apply] using (Fintype.sum_equiv e84
      (fun k => M i (e84 k) * Minv (e84 k) j) (fun p => M i p *
        Minv p j) (fun _ => rfl)).symm.trans this
  let A : Matrix (Fin 4 × Bool) (Fin 4 × Bool) ℤ_[ℓ] := Minv * gZ * M
  have hAQ : ∀ x : Fin 4 × Bool → ℤ_[ℓ], hypQ 4 (A *ᵥ x) = hypQ 4 x := fun x => by
    rw [← hMQ, Matrix.mulVec_mulVec]
    have : M * A = gZ * M := by
      simp only [A, ← Matrix.mul_assoc, hM_Minv, Matrix.one_mul]
    rw [this, ← Matrix.mulVec_mulVec, hgZ_Q, hMQ]
  obtain ⟨sqs, vs, us, hsqs, hlen, hunit, hfac⟩ := hypO_padicInt_factor ℓ 4 A hAQ
  -- Conjugate back from `Fin 4 × Bool` to `stdQ` on `Fin 8` via `S := e8PField ℚ_[ℓ] * M_ℚ`!
  let MQ : Matrix (Fin 8) (Fin 4 × Bool) ℚ_[ℓ] := M.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  let MinvQ : Matrix (Fin 4 × Bool) (Fin 8) ℚ_[ℓ] := Minv.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  let S : Matrix (Fin 8) (Fin 4 × Bool) ℚ_[ℓ] := e8PField ℚ_[ℓ] * MQ
  let Sinv : Matrix (Fin 4 × Bool) (Fin 8) ℚ_[ℓ] := MinvQ * e8PInvMat ℚ_[ℓ]
  have hS_Sinv : S * Sinv = 1 := by
    have hMM : MQ * MinvQ = 1 := by
      have : (M * Minv).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) = MQ * MinvQ := by
        ext a b; simp [MQ, MinvQ, Matrix.mul_apply]
      rw [← this, hM_Minv]; ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    simp only [S, Sinv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc MQ, hMM, Matrix.one_mul]
    exact e8PMat_mul_inv _ (two_mul_inv_two ℚ_[ℓ])
  have hSinv_S : Sinv * S = 1 := by
    have hMM : MinvQ * MQ = 1 := by
      have : (Minv * M).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) = MinvQ * MQ := by
        ext a b; simp [MQ, MinvQ, Matrix.mul_apply]
      rw [← this, hMinv_M]; ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    calc Sinv * S = MinvQ * ((e8PInvMat ℚ_[ℓ] * e8PField ℚ_[ℓ]) * MQ) := by
          simp only [S, Sinv, Matrix.mul_assoc]
      _ = 1 := by
          rw [e8PField, e8PInvMat_mul _ (two_mul_inv_two ℚ_[ℓ]), Matrix.one_mul, hMM]
  have hSQ : ∀ x : Fin 4 × Bool → ℚ_[ℓ], stdQ (S *ᵥ x) = hypQ 4 x := fun x => by
    dsimp only [S, e8PField]
    rw [← Matrix.mulVec_mulVec, stdQ_e8PMat _ (two_mul_inv_two ℚ_[ℓ])]
    -- `e8Q (MQ *ᵥ x) = hypQ 4 x` by bilinear polarization from `hMQ`!
    have hMQ_rat : e8Q (MQ *ᵥ x) = hypQ 4 x := by
      have hMGQ : MQ.transpose * e8Gram ℚ_[ℓ] * MQ = hypSwap 4 ℚ_[ℓ] := by
        ext p q
        have hmapG : (e8Gram ℤ_[ℓ]).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) = e8Gram ℚ_[ℓ] := by
          ext a b
          have hm := e8B_map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (Pi.single a (1 : ℤ_[ℓ])) (Pi.single b 1)
          have hs : ∀ k : Fin 8, (algebraMap ℤ_[ℓ] ℚ_[ℓ]) ∘ Pi.single k (1 : ℤ_[ℓ]) =
              Pi.single k (1 : ℚ_[ℓ]) := fun k => by ext c; by_cases hc : c = k <;> simp [hc]
          simp only [e8Gram, Matrix.of_apply, Matrix.map_apply, ← hm, hs]
        have hpq := congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (congrFun (congrFun hMG p) q)
        have hml : algebraMap ℤ_[ℓ] ℚ_[ℓ] ((M.transpose * e8Gram ℤ_[ℓ] * M) p q) =
            (MQ.transpose * e8Gram ℚ_[ℓ] * MQ) p q := by
          simp [MQ, ← hmapG, Matrix.mul_apply]
        have hmr : algebraMap ℤ_[ℓ] ℚ_[ℓ] (hypSwap 4 ℤ_[ℓ] p q) = hypSwap 4 ℚ_[ℓ] p q := by
          simp only [hypSwap, Matrix.of_apply]; split_ifs <;> simp
        rwa [hml, hmr] at hpq
      have h2eq : (2 : ℚ_[ℓ]) * e8Q (MQ *ᵥ x) = (2 : ℚ_[ℓ]) * hypQ 4 x := by
        rw [← e8B_self, ← hypB_self, e8B_eq_dotProduct, hypB_eq_dotProduct,
          Matrix.mulVec_mulVec, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
          Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hMGQ]
      exact mul_left_cancel₀ two_ne_zero h2eq
    exact hMQ_rat
  have hconj_mul : ∀ X Y : Matrix (Fin 4 × Bool) (Fin 4 × Bool) ℚ_[ℓ],
      S * (X * Y) * Sinv = (S * X * Sinv) * (S * Y * Sinv) := fun X Y => by
    calc S * (X * Y) * Sinv = S * X * ((Sinv * S) * (Y * Sinv)) := by
          rw [hSinv_S, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (S * X * Sinv) * (S * Y * Sinv) := by simp only [Matrix.mul_assoc]
  have hconj_prod : ∀ ls : List (Matrix (Fin 4 × Bool) (Fin 4 × Bool) ℚ_[ℓ]),
      S * ls.prod * Sinv = (ls.map (fun X => S * X * Sinv)).prod := by
    intro ls
    induction ls with
    | nil => simp [hS_Sinv]
    | cons X ls ih => simp [List.prod_cons, hconj_mul, ih]
  have hconj_det : ∀ X : Matrix (Fin 4 × Bool) (Fin 4 × Bool) ℚ_[ℓ],
      (S * X * Sinv).det = X.det := det_conj_rect e84 S Sinv hS_Sinv
  have hconj_orth : ∀ X : Matrix (Fin 4 × Bool) (Fin 4 × Bool) ℚ_[ℓ],
      (∀ x, hypQ 4 (X *ᵥ x) = hypQ 4 x) →
      (S * X * Sinv).transpose * (S * X * Sinv) = 1 := fun X hXQ => by
    let Y : Matrix (Fin 8) (Fin 8) ℚ_[ℓ] := S * X * Sinv
    have hYQ : ∀ y : Fin 8 → ℚ_[ℓ], stdQ (Y *ᵥ y) = stdQ y := fun y => by
      simp only [Y, ← Matrix.mulVec_mulVec, hSQ, hXQ]
      have hsy : S *ᵥ (Sinv *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, hS_Sinv, Matrix.one_mulVec]
      rw [← hSQ (Sinv *ᵥ y), hsy]
    ext i j
    have h1 := hYQ (Pi.single i 1 + Pi.single j 1)
    rw [Matrix.mulVec_add, stdQ_add, stdQ_add, hYQ, hYQ] at h1
    have hd : dotProduct (Y *ᵥ Pi.single i 1) (Y *ᵥ Pi.single j 1) =
        dotProduct (Pi.single i (1 : ℚ_[ℓ])) (Pi.single j 1) :=
      mul_left_cancel₀ two_ne_zero (by linear_combination h1)
    have hl : dotProduct (Y *ᵥ Pi.single i 1) (Y *ᵥ Pi.single j 1) =
        (Y.transpose * Y) i j := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
    have hr : dotProduct (Pi.single i (1 : ℚ_[ℓ])) (Pi.single j 1) =
        (1 : Matrix (Fin 8) (Fin 8) ℚ_[ℓ]) i j := by
      by_cases hij : i = j
      · subst hij; simp [dotProduct, Pi.single_apply]
      · simp [dotProduct, Pi.single_apply, hij, Ne.symm hij]
    exact hl.symm.trans (hd.trans hr)
  have hconj_refl : ∀ (v : Fin 4 × Bool → ℤ_[ℓ]) (u : ℤ_[ℓ]),
      u * hypQ 4 v = 1 →
      let vQ : Fin 4 × Bool → ℚ_[ℓ] := algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ v
      stdQ (S *ᵥ vQ) = algebraMap ℤ_[ℓ] ℚ_[ℓ] (hypQ 4 v) ∧
      stdQ (S *ᵥ vQ) ≠ 0 ∧
      S * (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) * Sinv = stdRefl (S *ᵥ vQ) := by
    intro v u hu vQ
    have hq : stdQ (S *ᵥ vQ) = algebraMap ℤ_[ℓ] ℚ_[ℓ] (hypQ 4 v) := by
      rw [hSQ]; simp [hypQ, vQ, Function.comp_def]
    have huQ : algebraMap ℤ_[ℓ] ℚ_[ℓ] u * stdQ (S *ᵥ vQ) = 1 := by
      rw [hq, ← map_mul, hu, map_one]
    have hqnz : stdQ (S *ᵥ vQ) ≠ 0 := right_ne_zero_of_mul_eq_one huQ
    have huinv : algebraMap ℤ_[ℓ] ℚ_[ℓ] u = (stdQ (S *ᵥ vQ))⁻¹ :=
      mul_right_cancel₀ hqnz (huQ.trans (inv_mul_cancel₀ hqnz).symm)
    refine ⟨hq, hqnz, ?_⟩
    apply Matrix.ext_of_mulVec_single
    intro j
    let y : Fin 8 → ℚ_[ℓ] := Pi.single j 1
    let x : Fin 4 × Bool → ℚ_[ℓ] := Sinv *ᵥ y
    have hSx : S *ᵥ x = y := by rw [Matrix.mulVec_mulVec, hS_Sinv, Matrix.one_mulVec]
    have hmapR : (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) *ᵥ x =
        x - (algebraMap ℤ_[ℓ] ℚ_[ℓ] u * hypB 4 vQ x) • vQ := by
      have : (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) =
          hypReflInt vQ (algebraMap ℤ_[ℓ] ℚ_[ℓ] u) := by
        ext a b; simp [hypReflInt, vQ, Matrix.vecMulVec_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [this, hypReflInt_mulVec]
    have hdot : (2 : ℚ_[ℓ]) * dotProduct (S *ᵥ vQ) y = hypB 4 vQ x := by
      have h1 := stdQ_add (S *ᵥ vQ) (S *ᵥ x)
      rw [← Matrix.mulVec_add, hSQ, hSQ, hSQ, hypQ_add, hSx] at h1
      linear_combination -h1
    simp only [← Matrix.mulVec_mulVec]
    change S *ᵥ ((hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) *ᵥ x) = stdRefl (S *ᵥ vQ) *ᵥ y
    rw [hmapR, Matrix.mulVec_sub, Matrix.mulVec_smul, hSx, stdRefl_mulVec, huinv, ← hdot]
    congr 2; ring
  have hsq_so : IsStdSO (S * sqs.prod * Sinv) ∧
      ∀ (hs : IsStdSO (S * sqs.prod * Sinv)), stdSpinorNorm ℚ_[ℓ] (S * sqs.prod * Sinv) hs = 1 := by
    clear hfac
    induction sqs with
    | nil =>
      have h1 : S * ([].prod : Matrix (Fin 4 × Bool) (Fin 4 × Bool) ℚ_[ℓ]) * Sinv = 1 := by
        rw [List.prod_nil, Matrix.mul_one]; exact hS_Sinv
      refine ⟨h1.symm ▸ isStdSO_one ℚ_[ℓ], fun hs => ?_⟩
      revert hs; rw [h1]; intro hs; exact stdSpinorNorm_one ℚ_[ℓ]
    | cons B ls ih =>
      obtain ⟨C, hCQ, hCdet, rfl⟩ := hsqs B List.mem_cons_self
      obtain ⟨hih_so, hih_sn⟩ := ih (fun X hX => hsqs X (List.mem_cons_of_mem _ hX))
      have hCso : IsStdSO (S * C * Sinv) := ⟨hconj_orth C hCQ, by rw [hconj_det, hCdet]⟩
      have heq : S * (C * C * ls.prod) * Sinv =
          ((S * C * Sinv) * (S * C * Sinv)) * (S * ls.prod * Sinv) := by
        rw [hconj_mul, hconj_mul]
      have hsn_eq : ∀ (M : Matrix (Fin 8) (Fin 8) ℚ_[ℓ])
          (hM : M = ((S * C * Sinv) * (S * C * Sinv)) * (S * ls.prod * Sinv))
          (hs : IsStdSO M), stdSpinorNorm ℚ_[ℓ] M hs = 1 := by
        rintro _ rfl hs
        rw [stdSpinorNorm_mul (isStdSO_mul hCso hCso) hih_so, stdSpinorNorm_mul hCso hCso,
          sqQuot_mul_self, hih_sn]
        exact mul_one (1 : ℚ_[ℓ]ˣ ⧸ sqSubgroup ℚ_[ℓ])
      exact ⟨heq.symm ▸ isStdSO_mul (isStdSO_mul hCso hCso) hih_so, hsn_eq _ heq⟩
  have hA_conj : S * A.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) * Sinv =
      e8PField ℚ_[ℓ] * g.1.val * e8PInvMat ℚ_[ℓ] := by
    have hAm : A.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) = MinvQ * g.1.val * MQ := by
      rw [← hgZ_map]; ext a b; simp [A, MinvQ, MQ, Matrix.mul_apply]
    have hMM : MQ * MinvQ = 1 := by
      have : (M * Minv).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) = MQ * MinvQ := by
        ext a b; simp [MQ, MinvQ, Matrix.mul_apply]
      rw [← this, hM_Minv]; ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    rw [hAm]
    calc S * (MinvQ * g.1.val * MQ) * Sinv
        = e8PField ℚ_[ℓ] * ((MQ * MinvQ) * (g.1.val * ((MQ * MinvQ) * e8PInvMat ℚ_[ℓ]))) := by
            simp only [S, Sinv, Matrix.mul_assoc]
      _ = e8PField ℚ_[ℓ] * g.1.val * e8PInvMat ℚ_[ℓ] := by
            simp only [hMM, Matrix.one_mul, Matrix.mul_assoc]
  let ws : List (Fin 8 → ℚ_[ℓ]) := vs.map (fun v => S *ᵥ (algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ v))
  have hws_prod : S * (List.zipWith
      (fun v u => (hypReflInt v u).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) vs us).prod * Sinv =
      (ws.map stdRefl).prod := by
    rw [hconj_prod]
    congr 1
    clear hfac
    induction vs generalizing us with
    | nil => simp [ws]
    | cons v vs ihv =>
      cases us with
      | nil => simp at hlen
      | cons u us =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hu0 : u * hypQ 4 v = 1 := hunit 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hunit' : ∀ k (hk : k < vs.length) (hku : k < us.length),
            us[k]'hku * hypQ 4 (vs[k]'hk) = 1 :=
          fun k hk hku => hunit (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hku)
        simp only [ws, List.zipWith_cons_cons, List.map_cons, (hconj_refl v u hu0).2.2,
          ihv us hlen hunit']
  have hws_nz : ∀ w ∈ ws, stdQ w ≠ 0 := by
    intro w hw
    rw [List.mem_iff_getElem] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    simp only [ws, List.length_map] at hk
    simpa only [ws, List.getElem_map] using
      (hconj_refl (vs[k]'hk) (us[k]'(hlen ▸ hk)) (hunit k hk (hlen ▸ hk))).2.1
  have hws_so : IsStdSO (ws.map stdRefl).prod := by
    have htot : IsStdSO (e8PField ℚ_[ℓ] * g.1.val * e8PInvMat ℚ_[ℓ]) :=
      conj_isStdSO_of_mem_soE8Z g
    rw [← hA_conj, hfac, hconj_mul, hws_prod] at htot
    refine ⟨?_, ?_⟩
    · have h1 := htot.1
      have hsq1 := hsq_so.1.1
      rw [Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (S * sqs.prod * Sinv).transpose, hsq1, Matrix.one_mul] at h1
      exact h1
    · have h2 := htot.2
      rw [Matrix.det_mul, hsq_so.1.2, one_mul] at h2
      exact h2
  have hws_even : Even ws.length :=
    even_of_neg_one_pow_eq_one ((stdRefl_list_det ws hws_nz).symm.trans hws_so.2)
  have hws_norm : ‖(ws.map stdQ).prod‖ = 1 := by
    rw [List.norm_prod]
    have hall1 : ∀ r ∈ (ws.map stdQ).map (fun x : ℚ_[ℓ] => ‖x‖), r = 1 := by
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨q, ⟨w, hw, rfl⟩, rfl⟩ := hr
      rw [List.mem_iff_getElem] at hw
      obtain ⟨k, hk, hwk⟩ := hw
      have hkv : k < vs.length := by simpa only [ws, List.length_map] using hk
      have hweq : w = S *ᵥ (algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ vs[k]'hkv) := by
        rw [← hwk]; exact List.getElem_map _
      have hqk := (hconj_refl (vs[k]'hkv) (us[k]'(hlen ▸ hkv)) (hunit k hkv (hlen ▸ hkv))).1
      rw [hweq, hqk]
      have hm1 : us[k]'(hlen ▸ hkv) * hypQ 4 (vs[k]'hkv) = 1 := hunit k hkv (hlen ▸ hkv)
      have huk : IsUnit (hypQ 4 (vs[k]'hkv)) :=
        ⟨⟨hypQ 4 (vs[k]'hkv), us[k]'(hlen ▸ hkv), by rw [mul_comm]; exact hm1, hm1⟩, rfl⟩
      exact PadicInt.isUnit_iff.mp huk
    exact List.prod_eq_one hall1
  refine ⟨(ws.map stdQ).prod, list_prod_stdQ_ne_zero hws_nz, hws_norm, ?_⟩
  have hprod_eq : e8PField ℚ_[ℓ] * g.1.val * e8PInvMat ℚ_[ℓ] =
      (S * sqs.prod * Sinv) * (ws.map stdRefl).prod := by
    rw [← hA_conj, hfac, hconj_mul, hws_prod]
  have hfin : ∀ (M : Matrix (Fin 8) (Fin 8) ℚ_[ℓ])
      (hM : M = (S * sqs.prod * Sinv) * (ws.map stdRefl).prod) (hs : IsStdSO M),
      stdSpinorNorm ℚ_[ℓ] M hs = sqMk (list_prod_stdQ_ne_zero hws_nz) := by
    rintro _ rfl hs
    rw [stdSpinorNorm_mul hsq_so.1 hws_so, hsq_so.2 hsq_so.1,
      stdSpinorNorm_eq_of_list hws_so hws_nz hws_even rfl]
    exact one_mul (sqMk (list_prod_stdQ_ne_zero hws_nz))
  exact hfin _ hprod_eq (conj_isStdSO_of_mem_soE8Z g)

/-- Canonical ring homomorphism `ℤ[1/p] →+* ℚ`. -/
noncomputable def zInvPToRat (p : ℕ) [Fact p.Prime] :
    Localization.Away (p : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (p : ℤ)
    (IsUnit.mk0 ((algebraMap ℤ ℚ) (p : ℤ))
      (by simp [(Fact.out : p.Prime).ne_zero]))

lemma zInvPToPadic_eq_comp (p : ℕ) [Fact p.Prime] :
    zInvPToPadic p = (algebraMap ℚ ℚ_[p]).comp (zInvPToRat p) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ))
  ext
  simp [zInvPToPadic, zInvPToRat]

/-- Global `ℤ[1/p]` spinor-norm bound: every `γ ∈ SO(E_8)(ℤ[1/p])` has `p`-adic spinor norm in
`{1, p mod (ℚ_pˣ)²}`! -/
lemma spinorNorm_zInvP (p : ℕ) [Fact p.Prime]
    (γ : soE8Z.points (Localization.Away (p : ℤ))) :
    let hp_nz : (p : ℚ_[p]) ≠ 0 :=
      (Nat.cast_ne_zero (R := ℚ_[p])).mpr (Fact.out : p.Prime).ne_zero
    let γp : soE8Z.points ℚ_[p] :=
      ⟨Matrix.GeneralLinearGroup.map (zInvPToPadic p) γ.1,
        gl_map_mem_points (zInvPToPadic p) (Subsingleton.elim _ _) soE8Z γ.1 γ.2⟩
    spinorNorm ℚ_[p] γp = 1 ∨ spinorNorm ℚ_[p] γp = sqMk hp_nz := by
  intro hp_nz γp
  have hpp : p.Prime := Fact.out
  let γQ : soE8Z.points ℚ :=
    ⟨Matrix.GeneralLinearGroup.map (zInvPToRat p) γ.1,
      gl_map_mem_points (zInvPToRat p) (Subsingleton.elim _ _) soE8Z γ.1 γ.2⟩
  obtain ⟨q, hqpos, hqsn⟩ := stdSpinorNorm_rat_pos (conj_isStdSO_of_mem_soE8Z γQ)
  have hsnQ : spinorNorm ℚ γQ = sqMk hqpos.ne' := hqsn
  -- For every prime `ℓ ≠ p`, `γQ` is `ℤ_[ℓ]`-integral, so `Even (padicValRat ℓ q)`!
  have heven_val : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ≠ p → Even (padicValRat ℓ q) := by
    intro ℓ hℓ hℓp
    let fℓ : Fact ℓ.Prime := ⟨hℓ⟩
    have hint : ∀ i j : Fin 8,
        ‖(algebraMap ℚ ℚ_[ℓ]) (γQ.1.val i j)‖ ≤ 1 := by
      intro i j
      obtain ⟨⟨a, ⟨_, ⟨k, rfl⟩⟩⟩, hab⟩ :=
        IsLocalization.surj (Submonoid.powers (p : ℤ)) (γ.1.val i j)
      dsimp only at hab
      have hab' : γ.1.val i j * (algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ)) ^ k =
          algebraMap ℤ (Localization.Away (p : ℤ)) a := by
        simpa only [map_pow] using hab
      have hmap : zInvPToRat p (γ.1.val i j) * (p : ℚ) ^ k = (a : ℚ) := by
        have hm := congrArg (zInvPToRat p) hab'
        rw [map_mul, map_pow] at hm
        have hzp : zInvPToRat p (algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ)) = (p : ℚ) := by
          simp [zInvPToRat]
        have hza : zInvPToRat p (algebraMap ℤ (Localization.Away (p : ℤ)) a) = (a : ℚ) := by
          simp [zInvPToRat]
        rwa [hzp, hza] at hm
      have hp1 : ‖(p : ℚ_[ℓ])‖ = 1 :=
        Padic.norm_natCast_eq_one_iff.mpr (hℓ.coprime_iff_not_dvd.mpr fun hd =>
          hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hpp).mp hd))
      have heq := congrArg (fun r : ℚ => ‖(r : ℚ_[ℓ])‖) hmap
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast,
        norm_mul, norm_pow, hp1, one_pow, mul_one] at heq
      change ‖(zInvPToRat p (γ.1.val i j) : ℚ_[ℓ])‖ ≤ 1
      rw [heq]
      exact Padic.norm_int_le_one a
    let γℓ : soE8Z.points ℚ_[ℓ] :=
      ⟨Matrix.GeneralLinearGroup.map (algebraMap ℚ ℚ_[ℓ]) γQ.1,
        gl_map_mem_points (algebraMap ℚ ℚ_[ℓ]) (Subsingleton.elim _ _) soE8Z γQ.1 γQ.2⟩
    obtain ⟨u, hunz, hu1, husn⟩ := @spinorNorm_padicInt_unit ℓ fℓ γℓ hint
    have hmap_sn := @spinorNorm_map ℚ ℚ_[ℓ] _ _ _ _ _ _ (algebraMap ℚ ℚ_[ℓ]) γQ
    change spinorNorm ℚ_[ℓ] γℓ = sqMap (algebraMap ℚ ℚ_[ℓ]) (spinorNorm ℚ γQ) at hmap_sn
    rw [hsnQ, sqMap_sqMk, husn] at hmap_sn
    obtain ⟨s, hs⟩ := (sqMk_eq_iff hunz ((map_ne_zero (algebraMap ℚ ℚ_[ℓ])).mpr hqpos.ne')).mp
      hmap_sn
    have hsnz : s ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hs
      exact mul_ne_zero hunz ((map_ne_zero (algebraMap ℚ ℚ_[ℓ])).mpr hqpos.ne') hs.symm
    have huval : u.valuation = 0 := by
      have hnu := Padic.norm_eq_zpow_neg_valuation hunz
      rw [hu1] at hnu
      have hgt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.one_lt
      have h0 : -u.valuation = 0 := by
        by_contra hne
        exact hnu.not_lt (by
          rcases lt_or_gt_of_ne hne with hl | hg
          · exact False.elim ((zpow_lt_one_of_neg₀ hgt hl).ne' hnu)
          · exact one_lt_zpow₀ hgt hg)
      omega
    have hnmul : ‖s ^ 2‖ = ‖u‖ * ‖(q : ℚ_[ℓ])‖ := (congrArg norm hs).trans (norm_mul u (q : ℚ_[ℓ]))
    have hqnzℓ : (q : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hqpos.ne'
    have h1z : ((ℓ : ℝ) ^ (-s.valuation)) ^ (2 : ℕ) = (ℓ : ℝ) ^ (-(2 * s.valuation)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    rw [norm_pow, hu1, one_mul, Padic.norm_eq_zpow_neg_valuation hsnz,
      Padic.norm_eq_zpow_neg_valuation hqnzℓ, h1z] at hnmul
    have hgt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.one_lt
    have hinj : -(2 * s.valuation) = -(q : ℚ_[ℓ]).valuation :=
      (zpow_right_strictMono₀ hgt).injective hnmul
    exact ⟨s.valuation, by
      have hqv : (q : ℚ_[ℓ]).valuation = padicValRat ℓ q := Padic.valuation_ratCast q
      omega⟩
  -- Deduce `q = s^2` or `q = p * s^2` in `ℚ`!
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos
  have hapos : 0 < a := Int.natAbs_pos.mpr hnum_pos.ne'
  have hbpos : 0 < b := q.pos
  have hq_ab : q = (a : ℚ) / (b : ℚ) := by
    have ha : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    rw [← Rat.num_div_den q, ← ha, Int.cast_natCast]
  let N : ℕ := a * b
  have hNnz : N ≠ 0 := (mul_pos hapos hbpos).ne'
  have heven_N : ∀ ℓ ∈ N.primeFactors, ℓ ≠ p → Even (N.factorization ℓ) := by
    intro ℓ hℓm hℓp
    have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓm
    let _ : Fact ℓ.Prime := ⟨hℓ⟩
    have hv : padicValRat ℓ q = (padicValNat ℓ a : ℤ) - (padicValNat ℓ b : ℤ) := by
      rw [hq_ab, padicValRat.div (Nat.cast_ne_zero.mpr hapos.ne') (Nat.cast_ne_zero.mpr hbpos.ne'),
        padicValRat.of_nat, padicValRat.of_nat]
    have hfN : N.factorization ℓ = padicValNat ℓ a + padicValNat ℓ b := by
      rw [Nat.factorization_mul hapos.ne' hbpos.ne', Finsupp.add_apply,
        Nat.factorization_def a hℓ, Nat.factorization_def b hℓ]
    obtain ⟨k, hk⟩ := heven_val ℓ hℓ hℓp
    rw [hv] at hk
    have hev : Even (padicValNat ℓ a + padicValNat ℓ b) := by
      refine ⟨Int.toNat ((padicValNat ℓ a : ℤ) - k), ?_⟩
      omega
    rwa [hfN]
  have hN_fac : N = ∏ ℓ ∈ N.primeFactors, ℓ ^ (N.factorization ℓ) :=
    (Nat.prod_factorization_pow_eq_self hNnz).symm
  let r : ℕ := ∏ ℓ ∈ N.primeFactors, ℓ ^ (N.factorization ℓ / 2)
  have hN_sq : N = r ^ 2 ∨ N = p * r ^ 2 := by
    by_cases hpe : Even (N.factorization p)
    · left
      have hall : ∀ ℓ ∈ N.primeFactors, N.factorization ℓ = 2 * (N.factorization ℓ / 2) := by
        intro ℓ hℓ
        by_cases hℓp : ℓ = p
        · subst hℓp; obtain ⟨k, hk⟩ := hpe; omega
        · obtain ⟨k, hk⟩ := heven_N ℓ hℓ hℓp; omega
      conv_lhs => rw [hN_fac]
      simp only [r, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      rw [← pow_mul, mul_comm _ 2, ← hall ℓ hℓ]
    · right
      have hp_mem : p ∈ N.primeFactors := by
        by_contra hnm
        have h0 : N.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
          rwa [Nat.support_factorization])
        exact hpe (h0 ▸ Even.zero)
      rw [Nat.not_even_iff_odd] at hpe
      have h1 : N = p ^ (N.factorization p) *
          ∏ ℓ ∈ N.primeFactors.erase p, ℓ ^ (N.factorization ℓ) := by
        conv_lhs => rw [hN_fac]
        rw [← Finset.mul_prod_erase _ _ hp_mem]
      have h2 : r ^ 2 = p ^ (2 * (N.factorization p / 2)) *
          ∏ ℓ ∈ N.primeFactors.erase p, ℓ ^ (N.factorization ℓ) := by
        dsimp only [r]
        rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hp_mem, ← pow_mul,
          mul_comm (N.factorization p / 2) 2]
        congr 1
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        rw [← pow_mul]
        obtain ⟨k, hk⟩ := heven_N ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ)
        congr 1; omega
      have hpf : p ^ (N.factorization p) = p * p ^ (2 * (N.factorization p / 2)) := by
        rw [← pow_succ']
        congr 1; obtain ⟨k, hk⟩ := hpe; omega
      rw [h1, h2, hpf, mul_assoc]
  have hQ_or : spinorNorm ℚ γQ = 1 ∨
      spinorNorm ℚ γQ = sqMk (Nat.cast_ne_zero.mpr hpp.ne_zero : (p : ℚ) ≠ 0) := by
    have hbnz : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hbpos.ne'
    have hqN : q = (N : ℚ) / (b : ℚ) ^ 2 := by
      rw [hq_ab]; simp only [N, Nat.cast_mul]; field_simp [hbnz]
    rcases hN_sq with h1 | h2
    · left
      rw [hsnQ, sqMk_eq_one_iff]
      refine ⟨(r : ℚ) / (b : ℚ), ?_⟩
      rw [hqN, h1, Nat.cast_pow, div_pow]
    · right
      rw [hsnQ, sqMk_eq_iff]
      refine ⟨(p : ℚ) * (r : ℚ) / (b : ℚ), ?_⟩
      rw [hqN, h2]; push_cast; field_simp [hbnz]
  have hγp_eq : γp = ⟨Matrix.GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) γQ.1,
      gl_map_mem_points (algebraMap ℚ ℚ_[p]) (Subsingleton.elim _ _) soE8Z γQ.1 γQ.2⟩ := by
    apply Subtype.ext; ext i j
    change zInvPToPadic p (γ.1.val i j) = algebraMap ℚ ℚ_[p] (zInvPToRat p (γ.1.val i j))
    rw [zInvPToPadic_eq_comp]; rfl
  rw [hγp_eq, spinorNorm_map]
  rcases hQ_or with h1 | h2
  · left; rw [h1, map_one]
  · right; rw [h2, sqMap_sqMk];
    exact congrArg QuotientGroup.mk (Units.ext (map_natCast (algebraMap ℚ ℚ_[p]) p))

/-! ### Section 7: Continuity, non-square unit realization, 2-divisibility, and final theorem -/

/-- Uniform Hensel local-square lemma on `ℚ_[p]` (valid for both `p = 2` and `p` odd):
if `‖z‖ < ‖(2 : ℚ_[p])‖ ^ 2`, then `1 + z` is a square in `ℚ_[p]`. -/
lemma padic_isSquare_one_add (p : ℕ) [Fact p.Prime] {z : ℚ_[p]}
    (hz : ‖z‖ < ‖(2 : ℚ_[p])‖ ^ 2) : ∃ s : ℚ_[p], s ^ 2 = 1 + z := by
  have h2le : ‖(2 : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) 2
  have hzle : ‖z‖ ≤ 1 := le_of_lt (hz.trans_le (by nlinarith [norm_nonneg (2 : ℚ_[p])]))
  let zZ : ℤ_[p] := ⟨z, hzle⟩
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C (1 + zZ)
  have hF1 : F.aeval (1 : ℤ_[p]) = -zZ := by simp [F]
  have hFd : F.derivative = Polynomial.C 2 * Polynomial.X := by
    simp only [F, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero]
    simp
  have hFd1 : F.derivative.aeval (1 : ℤ_[p]) = 2 := by simp [hFd]
  have hnorm : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hF1, norm_neg, hFd1]; exact hz
  obtain ⟨s, hs, _⟩ := hensels_lemma hnorm
  refine ⟨(s : ℚ_[p]), ?_⟩
  have hs' : s ^ 2 = 1 + zZ := sub_eq_zero.mp (by simpa [F] using hs)
  have hsc := congrArg (algebraMap ℤ_[p] ℚ_[p]) hs'
  rw [map_pow, map_add, map_one] at hsc; exact hsc

/-- Ultrametric Cartan-Dieudonne continuity of `stdSpinorNorm ℚ_[p]` at `1` (uniform for ALL
primes `p`, including `p = 2`): if `‖h - 1‖_∞ ≤ ‖(2 : ℚ_[p])‖^2 / 2`, then
`stdSpinorNorm ℚ_[p] h = 1`. -/
lemma stdSpinorNorm_eq_one_of_close (p : ℕ) [Fact p.Prime] :
    let δ : ℝ := ‖(2 : ℚ_[p])‖ ^ 2 / 2
    ∀ (k : ℕ), k ≤ 8 →
      ∀ (h : Matrix (Fin 8) (Fin 8) ℚ_[p]) (hh : IsStdSO h),
        (∀ j : Fin 8, j.1 < 8 - k → h *ᵥ Pi.single j 1 = Pi.single j 1) →
        (∀ a b : Fin 8, ‖h a b - (1 : Matrix (Fin 8) (Fin 8) ℚ_[p]) a b‖ ≤ δ) →
        stdSpinorNorm ℚ_[p] h hh = 1 := by
  intro δ k
  have h2pos : 0 < ‖(2 : ℚ_[p])‖ := norm_pos_iff.mpr two_ne_zero
  have h2le : ‖(2 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 2
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_sq : δ < ‖(2 : ℚ_[p])‖ ^ 2 := by dsimp [δ]; nlinarith
  have hδ_lt_two : δ < ‖(2 : ℚ_[p])‖ := hδ_lt_sq.trans_le (by nlinarith)
  have hδ_lt_one : δ < 1 := hδ_lt_two.trans_le h2le
  have h4norm : ‖(4 : ℚ_[p])‖ = ‖(2 : ℚ_[p])‖ ^ 2 := by
    rw [show (4 : ℚ_[p]) = 2 ^ 2 by norm_num, norm_pow]
  have hsum_na : ∀ {ι : Type} (s : Finset ι) (f : ι → ℚ_[p]) (C : ℝ),
      0 ≤ C → (∀ x ∈ s, ‖f x‖ ≤ C) → ‖∑ x ∈ s, f x‖ ≤ C := by
    intro ι s f C hC hf
    induction s using Finset.cons_induction with
    | empty => simp [hC]
    | cons x s hxs ihs =>
      rw [Finset.sum_cons]
      exact (Padic.nonarchimedean _ _).trans
        (max_le (hf x (Finset.mem_cons_self x s))
          (ihs fun y hy => hf y (Finset.mem_cons_of_mem hy)))
  induction k with
  | zero =>
    intro _ h hh hfix _
    have h1 : h = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro j; rw [Matrix.one_mulVec, hfix j j.2]
    revert hh; rw [h1]; intro hh; exact stdSpinorNorm_one ℚ_[p]
  | succ k ih =>
    intro hk h hh hfix hclose
    let i : Fin 8 := ⟨8 - (k + 1), by omega⟩
    let ei : Fin 8 → ℚ_[p] := Pi.single i 1
    let η : Fin 8 → ℚ_[p] := fun a => h a i - (1 : Matrix (Fin 8) (Fin 8) ℚ_[p]) a i
    have hcol : ∀ b : Fin 8, h *ᵥ Pi.single b 1 = fun a => h a b := fun b => by
      ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hη_eq : h *ᵥ ei = ei + η := by
      rw [hcol i]; ext a; simp [ei, η, Matrix.one_apply, Pi.single_apply]
    have hη_le : ∀ a : Fin 8, ‖η a‖ ≤ δ := fun a => hclose a i
    let v : Fin 8 → ℚ_[p] := h *ᵥ ei + ei
    have hv_eq : v = (2 : ℚ_[p]) • ei + η := by
      change h *ᵥ ei + ei = _; rw [hη_eq]; ext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hqη_le : ‖stdQ η‖ ≤ δ ^ 2 := by
      refine hsum_na (Finset.univ : Finset (Fin 8)) (fun a => η a ^ 2) (δ ^ 2) (by positivity) fun a
        _ => ?_
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hη_le a) 2
    let z : ℚ_[p] := η i + (4 : ℚ_[p])⁻¹ * stdQ η
    have hqv : stdQ v = 4 * (1 + z) := by
      rw [hv_eq, stdQ_add, stdQ_smul, stdQ_single_one]
      have hd : dotProduct ((2 : ℚ_[p]) • ei) η = 2 * η i := by
        simp [ei, dotProduct, Pi.single_apply]
      rw [hd]; dsimp [z]; field_simp; ring
    have hz_lt : ‖z‖ < ‖(2 : ℚ_[p])‖ ^ 2 := by
      have hterm2 : ‖(4 : ℚ_[p])⁻¹ * stdQ η‖ < ‖(2 : ℚ_[p])‖ ^ 2 := by
        rw [norm_mul, norm_inv, h4norm]
        have hle : (‖(2 : ℚ_[p])‖ ^ 2)⁻¹ * ‖stdQ η‖ ≤ (‖(2 : ℚ_[p])‖ ^ 2)⁻¹ * δ ^ 2 :=
          mul_le_mul_of_nonneg_left hqη_le (by positivity)
        have heq : (‖(2 : ℚ_[p])‖ ^ 2)⁻¹ * δ ^ 2 = ‖(2 : ℚ_[p])‖ ^ 2 / 4 := by
          dsimp [δ]; field_simp [h2pos.ne']; ring
        linarith
      exact (Padic.nonarchimedean _ _).trans_lt (max_lt ((hη_le i).trans_lt hδ_lt_sq) hterm2)
    obtain ⟨s, hs⟩ := padic_isSquare_one_add p hz_lt
    have hqv_sq : stdQ v = (2 * s) ^ 2 := by rw [hqv, ← hs]; ring
    have h1z_norm : ‖(1 : ℚ_[p]) + z‖ = 1 := by
      have hz1 : ‖z‖ < 1 := hz_lt.trans_le (by nlinarith)
      rw [Padic.add_eq_max_of_ne (by rw [norm_one]; exact hz1.ne'), norm_one, max_eq_left hz1.le]
    have hqv_norm : ‖stdQ v‖ = ‖(2 : ℚ_[p])‖ ^ 2 := by
      rw [hqv, norm_mul, h4norm, h1z_norm, mul_one]
    have hqv_nz : stdQ v ≠ 0 := norm_ne_zero_iff.mp (by rw [hqv_norm]; positivity)
    have hqei_nz : stdQ ei ≠ 0 := by rw [stdQ_single_one]; exact one_ne_zero
    have hdot_pres : ∀ x y : Fin 8 → ℚ_[p], dotProduct (h *ᵥ x) (h *ᵥ y) = dotProduct x y := by
      intro x y
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hh.1,
        Matrix.one_mulVec]
    have hrv_ei : stdRefl ei *ᵥ (stdRefl v *ᵥ (h *ᵥ ei)) = ei := by
      have hqw : stdQ (h *ᵥ ei) = 1 := by
        have hd : ∀ w : Fin 8 → ℚ_[p], stdQ w = dotProduct w w := fun w => by
          simp only [stdQ, dotProduct]; exact Finset.sum_congr rfl fun a _ => sq (w a)
        rw [hd, hdot_pres, ← hd, stdQ_single_one]
      have hdv : (2 : ℚ_[p]) * dotProduct v (h *ᵥ ei) = stdQ v := by
        have hww : dotProduct (h *ᵥ ei) (h *ᵥ ei) = 1 := by
          rw [← hqw]; simp only [dotProduct, stdQ]
          exact Finset.sum_congr rfl fun a _ => (sq _).symm
        change (2 : ℚ_[p]) * dotProduct (h *ᵥ ei + ei) (h *ᵥ ei) = stdQ (h *ᵥ ei + ei)
        rw [stdQ_add, hqw, stdQ_single_one, add_dotProduct, hww, dotProduct_comm ei]; ring
      have h1 : stdRefl v *ᵥ (h *ᵥ ei) = -ei := by
        rw [stdRefl_mulVec, mul_comm ((2 : ℚ_[p]) * (stdQ v)⁻¹), ← mul_assoc,
          mul_comm _ (2 : ℚ_[p]), hdv, mul_inv_cancel₀ hqv_nz, one_smul]
        change h *ᵥ ei - (h *ᵥ ei + ei) = -ei; abel
      rw [h1, Matrix.mulVec_neg, stdRefl_self hqei_nz, neg_neg]
    let h' : Matrix (Fin 8) (Fin 8) ℚ_[p] := (stdRefl ei * stdRefl v) * h
    have hh' : IsStdSO h' := isStdSO_mul (isStdSO_two_refl hqei_nz hqv_nz) hh
    have hfix' : ∀ j : Fin 8, j.1 < 8 - k → h' *ᵥ Pi.single j 1 = Pi.single j 1 := by
      intro j hj
      by_cases hji : j.1 < i.1
      · have hne : i ≠ j := fun heq => by rw [heq] at hji; exact lt_irrefl _ hji
        have hjf : h *ᵥ Pi.single j 1 = Pi.single j 1 := hfix j (by dsimp [i] at hji; omega)
        have h1 : dotProduct (h *ᵥ ei) (Pi.single j 1) = 0 := by
          rw [← hjf, hdot_pres]; simp [ei, dotProduct, Pi.single_apply, hne.symm]
        have h2 : dotProduct ei (Pi.single j 1) = 0 := by
          simp [ei, dotProduct, Pi.single_apply, hne.symm]
        simp only [h', ← Matrix.mulVec_mulVec]
        rw [hjf, stdRefl_orth v (by rw [add_dotProduct, h1, h2, add_zero]), stdRefl_orth ei h2]
      · have hjeq : j = i := Fin.ext (by dsimp [i] at hji ⊢; omega)
        simp only [h', hjeq, ← Matrix.mulVec_mulVec]; exact hrv_ei
    have hclose' : ∀ a b : Fin 8, ‖h' a b - (1 : Matrix (Fin 8) (Fin 8) ℚ_[p]) a b‖ ≤ δ := by
      intro a b
      have hentry : h' a b = (h' *ᵥ Pi.single b 1) a := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hone : (1 : Matrix (Fin 8) (Fin 8) ℚ_[p]) a b = (Pi.single b (1 : ℚ_[p]) : Fin 8 →
        ℚ_[p]) a := by
        simp [Matrix.one_apply, Pi.single_apply]
      rw [hentry, hone]
      by_cases hbi : b = i
      · have hfixi : h' *ᵥ Pi.single b 1 = Pi.single b 1 := by
          rw [hbi]; simp only [h', ← Matrix.mulVec_mulVec]; exact hrv_ei
        rw [hfixi, sub_self, norm_zero]; exact hδpos.le
      · -- Key identity: `dotProduct v (h *ᵥ e_b) = h i b` since `(h *ᵥ e_i) · (h *ᵥ e_b) = 0`!
        have hvx : dotProduct v (h *ᵥ Pi.single b 1) = h i b := by
          change dotProduct (h *ᵥ ei + ei) (h *ᵥ Pi.single b 1) = h i b
          rw [add_dotProduct, hdot_pres]
          have h0 : dotProduct ei (Pi.single b 1) = 0 := by
            simp [ei, dotProduct, Pi.single_apply, hbi]
          have h1 : dotProduct ei (h *ᵥ Pi.single b 1) = h i b := by
            rw [hcol b]; simp [ei, dotProduct, Pi.single_apply]
          rw [h0, zero_add, h1]
        have hhib_le : ‖h i b‖ ≤ δ := by
          have := hclose i b
          rwa [Matrix.one_apply, if_neg (Ne.symm hbi), sub_zero] at this
        have hcoeff_norm : ‖(2 : ℚ_[p]) * (stdQ v)⁻¹ * h i b‖ ≤ ‖(2 : ℚ_[p])‖⁻¹ * δ := by
          rw [norm_mul, norm_mul, norm_inv, hqv_norm]
          have heq : ‖(2 : ℚ_[p])‖ * (‖(2 : ℚ_[p])‖ ^ 2)⁻¹ = ‖(2 : ℚ_[p])‖⁻¹ := by
            field_simp [h2pos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_left hhib_le (by positivity)
        have hrei : ∀ y : Fin 8 → ℚ_[p],
            (stdRefl ei *ᵥ y) a = if a = i then -y i else y a := fun y => by
          rw [stdRefl_mulVec, stdQ_single_one, inv_one, mul_one]
          have hd : dotProduct ei y = y i := by simp [ei, dotProduct, Pi.single_apply]
          rw [hd]
          by_cases hai : a = i
          · subst hai; simp only [ei, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
              ↓reduceIte]; ring
          · simp [ei, hai]
        have hval : (h' *ᵥ Pi.single b 1) a =
            (stdRefl ei *ᵥ (stdRefl v *ᵥ (h *ᵥ Pi.single b 1))) a := by
          simp only [h', ← Matrix.mulVec_mulVec]
        rw [hval, hrei, stdRefl_mulVec, hvx]
        by_cases hai : a = i
        · rw [if_pos hai, hai]
          have hsp0 : (Pi.single b (1 : ℚ_[p]) : Fin 8 → ℚ_[p]) i = 0 := by
            simp [hbi]
          simp only [hsp0, sub_zero, norm_neg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol b]
          have hvi_le : ‖v i‖ ≤ ‖(2 : ℚ_[p])‖ := by
            have hvi : v i = 2 + η i := by
              rw [hv_eq]; simp [ei]
            rw [hvi]
            exact (Padic.nonarchimedean _ _).trans (max_le le_rfl ((hη_le i).trans hδ_lt_two.le))
          have hprod_le : ‖(2 : ℚ_[p]) * (stdQ v)⁻¹ * h i b * v i‖ ≤ δ := by
            rw [norm_mul]
            calc ‖(2 : ℚ_[p]) * (stdQ v)⁻¹ * h i b‖ * ‖v i‖
                ≤ (‖(2 : ℚ_[p])‖⁻¹ * δ) * ‖(2 : ℚ_[p])‖ :=
                  mul_le_mul hcoeff_norm hvi_le (norm_nonneg _) (by positivity)
              _ = δ := by field_simp [h2pos.ne']
          have hneg_le : ‖-((2 : ℚ_[p]) * (stdQ v)⁻¹ * h i b * v i)‖ ≤ δ := by
            rwa [norm_neg]
          have hsplit : h i b - 2 * (stdQ v)⁻¹ * h i b * v i =
              h i b + (-(2 * (stdQ v)⁻¹ * h i b * v i)) := sub_eq_add_neg _ _
          rw [hsplit]
          exact (Padic.nonarchimedean _ _).trans (max_le hhib_le hneg_le)
        · simp only [hai, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol b]
          have hva : v a = η a := by
            rw [hv_eq]; simp [ei, Pi.single_eq_of_ne hai]
          rw [hva]
          have hsplit : h a b - 2 * (stdQ v)⁻¹ * h i b * η a -
              (Pi.single b (1 : ℚ_[p]) : Fin 8 → ℚ_[p]) a =
              (h a b - (1 : Matrix (Fin 8) (Fin 8) ℚ_[p]) a b) +
                (-(2 * (stdQ v)⁻¹ * h i b * η a)) := by rw [hone]; ring
          rw [hsplit]
          have hprod_le : ‖(2 : ℚ_[p]) * (stdQ v)⁻¹ * h i b * η a‖ ≤ δ := by
            rw [norm_mul]
            calc ‖(2 : ℚ_[p]) * (stdQ v)⁻¹ * h i b‖ * ‖η a‖
                ≤ (‖(2 : ℚ_[p])‖⁻¹ * δ) * δ :=
                  mul_le_mul hcoeff_norm (hη_le a) (norm_nonneg _) (by positivity)
              _ = (‖(2 : ℚ_[p])‖ / 2) * δ := by dsimp [δ]; field_simp [h2pos.ne']
              _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
              _ = δ := one_mul δ
          exact (Padic.nonarchimedean _ _).trans (max_le (hclose a b) (by rwa [norm_neg]))
    have hsn' : stdSpinorNorm ℚ_[p] h' hh' = 1 := ih (by omega) h' hh' hfix' hclose'
    have hfac : h = (stdRefl v * stdRefl ei) * h' := by
      simp only [h', ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (stdRefl v), stdRefl_mul_self hqei_nz, Matrix.mul_one,
        stdRefl_mul_self hqv_nz, Matrix.one_mul]
    have hsn_pair : stdSpinorNorm ℚ_[p] (stdRefl v * stdRefl ei)
        (isStdSO_two_refl hqv_nz hqei_nz) = 1 := by
      rw [stdSpinorNorm_two_refl hqv_nz hqei_nz, sqMk_eq_one_iff]
      exact ⟨2 * s, by rw [hqv_sq, stdQ_single_one, mul_one]⟩
    revert hh; rw [hfac]; intro hh
    rw [stdSpinorNorm_mul (isStdSO_two_refl hqv_nz hqei_nz) hh', hsn_pair, hsn']
    exact mul_one (1 : ℚ_[p]ˣ ⧸ sqSubgroup ℚ_[p])

/-- Every fiber of `spinorNorm ℚ_[p]` is a neighborhood of each of its points in
`soE8Z.points ℚ_[p]`. -/
lemma spinorNorm_locally_const (p : ℕ) [Fact p.Prime] (g₀ : soE8Z.points ℚ_[p]) :
    {g : soE8Z.points ℚ_[p] | spinorNorm ℚ_[p] g = spinorNorm ℚ_[p] g₀} ∈ nhds g₀ := by
  let f : soE8Z.points ℚ_[p] → Matrix (Fin 8) (Fin 8) ℚ_[p] := fun g =>
    e8PField ℚ_[p] * (g₀⁻¹ * g).1.val * e8PInvMat ℚ_[p]
  have hcont_val : Continuous (fun g : soE8Z.points ℚ_[p] => g.1.val) :=
    Units.continuous_val.comp continuous_subtype_val
  have hcont_f : Continuous f := by
    have hc1 : Continuous (fun g : soE8Z.points ℚ_[p] => (g₀⁻¹ * g).1.val) :=
      hcont_val.comp (continuous_const.mul continuous_id)
    exact (continuous_const.mul hc1).mul continuous_const
  have hf0 : f g₀ = 1 := by
    simp only [f, inv_mul_cancel]
    change e8PMat ℚ_[p] (2 : ℚ_[p])⁻¹ * 1 * e8PInvMat ℚ_[p] = 1
    rw [Matrix.mul_one, e8PMat_mul_inv _ (two_mul_inv_two ℚ_[p])]
  let δ : ℝ := ‖(2 : ℚ_[p])‖ ^ 2 / 2
  have hδpos : 0 < δ := by
    have : 0 < ‖(2 : ℚ_[p])‖ := norm_pos_iff.mpr two_ne_zero
    positivity
  let U : Set (soE8Z.points ℚ_[p]) :=
    ⋂ p_ab : Fin 8 × Fin 8,
      {g | ‖f g p_ab.1 p_ab.2 - (1 : Matrix (Fin 8) (Fin 8) ℚ_[p]) p_ab.1 p_ab.2‖ < δ}
  have hUopen : IsOpen U := isOpen_iInter_of_finite fun ⟨a, b⟩ => by
    have hcab : Continuous (fun g : soE8Z.points ℚ_[p] =>
        ‖f g a b - (1 : Matrix (Fin 8) (Fin 8) ℚ_[p]) a b‖) := by
      have heval : Continuous (fun M : Matrix (Fin 8) (Fin 8) ℚ_[p] => M a b) :=
        (continuous_apply b).comp (continuous_apply a)
      exact ((heval.comp hcont_f).sub continuous_const).norm
    exact isOpen_lt hcab continuous_const
  have hg₀U : g₀ ∈ U := Set.mem_iInter.mpr fun ⟨a, b⟩ => by
    simp [hf0, hδpos]
  refine Filter.mem_of_superset (hUopen.mem_nhds hg₀U) fun g hg => ?_
  have hclose : ∀ a b : Fin 8,
      ‖f g a b - (1 : Matrix (Fin 8) (Fin 8) ℚ_[p]) a b‖ ≤ δ := fun a b =>
    le_of_lt (Set.mem_iInter.mp hg (a, b))
  have hsn1 : spinorNorm ℚ_[p] (g₀⁻¹ * g) = 1 :=
    stdSpinorNorm_eq_one_of_close p 8 le_rfl (f g) (conj_isStdSO_of_mem_soE8Z (g₀⁻¹ * g))
      (fun j hj => by omega) hclose
  change spinorNorm ℚ_[p] g = spinorNorm ℚ_[p] g₀
  have : g = g₀ * (g₀⁻¹ * g) := by group
  conv_lhs => rw [this]
  rw [map_mul, hsn1]; exact mul_one (spinorNorm ℚ_[p] g₀)

/-- For EVERY prime `p` (both `p = 2` and `p` odd), there exists `w : Fin 8 → ℚ_[p]` such that
`‖stdQ w‖ = 1` and `stdQ w` is NOT a square in `ℚ_[p]`! -/
lemma exists_nonsquare_unit_stdQ (p : ℕ) [Fact p.Prime] :
    ∃ w : Fin 8 → ℚ_[p], ‖stdQ w‖ = 1 ∧ ∀ s : ℚ_[p], s ^ 2 ≠ stdQ w := by
  have hpp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    let w : Fin 8 → ℚ_[2] := ![1, 1, 1, 0, 0, 0, 0, 0]
    have hqw : stdQ w = 3 := by
      rw [stdQ_explicit]; simp [w]; norm_num
    have hn1 : ‖stdQ w‖ = 1 := by
      rw [hqw, show (3 : ℚ_[2]) = ((3 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_natCast_eq_one_iff]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    refine ⟨w, hn1, fun s hs => ?_⟩
    have hs1 : ‖s‖ ≤ 1 := by
      have : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs, hn1]
      nlinarith [norm_nonneg s]
    let sZ : ℤ_[2] := ⟨s, hs1⟩
    have hsZ : sZ ^ 2 = 3 := Subtype.ext (by change s ^ 2 = 3; rwa [← hqw])
    let φ : ℤ_[2] →+* ZMod (2 ^ 3) := PadicInt.toZModPow 3
    have hmod : (φ sZ) ^ 2 = (3 : ZMod 8) := by
      have h1 := congrArg φ hsZ
      rw [map_pow, show (3 : ℤ_[2]) = ((3 : ℕ) : ℤ_[2]) by norm_num, map_natCast] at h1
      exact h1
    have hno : ∀ x : ZMod 8, x ^ 2 ≠ (3 : ZMod 8) := by
      intro x hc
      have hxlt : x.val < 8 := x.2
      have hmv : x.val * x.val % 8 = 3 := by
        have hv := congrArg ZMod.val (show x * x = (3 : ZMod 8) by simpa [sq] using hc)
        simpa [ZMod.val_mul, show (3 : ZMod 8).val = 3 from rfl] using hv
      rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
          x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 by omega) with
        h | h | h | h | h | h | h | h <;> rw [h] at hmv <;> omega
    exact hno (φ sZ) hmod
  · -- Odd prime `p`: pick a non-square unit `u₀ ∈ (ZMod p)ˣ` and write `u₀ = x₀^2 + y₀^2`.
    have hneg_ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
      intro hc
      have hv : (-1 : ZMod p) = 1 := congrArg Units.val hc
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by
        change (2 : ZMod p) = 0; linear_combination -hv
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hpp.ne_one)
    have hnot_inj : ¬ Function.Injective (fun x : (ZMod p)ˣ => x ^ 2) := fun hinj =>
      hneg_ne (hinj (by simp))
    have hnot_surj : ¬ Function.Surjective (fun x : (ZMod p)ˣ => x ^ 2) := fun hsurj =>
      hnot_inj ((Finite.injective_iff_surjective).mpr hsurj)
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨u₀, hu₀⟩ := hnot_surj
    have hu₀_ns : ∀ x : ZMod p, x ^ 2 ≠ (u₀ : ZMod p) := by
      intro x hx
      have hxnz : x ≠ 0 := fun h0 => u₀.ne_zero (by rw [← hx, h0, zero_pow two_ne_zero])
      exact hu₀ (Units.mk0 x hxnz) (Units.ext (by simpa [sq] using hx))
    -- Pigeonhole on `{x^2}` and `{u₀ - y^2}` in `ZMod p`.
    let S₁ : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
    have hS₁ : S₁.card * 2 ≥ p + 1 := by
      have h0 : (0 : ZMod p) ∈ S₁ :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
      have hpart : (Finset.univ : Finset (ZMod p)).card =
          ∑ s ∈ S₁, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp [S₁]
        · intro s₁ _ s₂ _ hne
          refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
          simp only [Finset.mem_filter] at ht1 ht2
          exact hne (ht1.2.symm.trans ht2.2)
      have hfib0 : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0)).card ≤ 1 :=
        Finset.card_le_one.mpr fun x hx y hy => by
          simp only [Finset.mem_filter, sq_eq_zero_iff] at hx hy; rw [hx.2, hy.2]
      have hfib : ∀ s ∈ S₁, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card ≤ 2 := by
        intro s _
        by_cases hne : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).Nonempty
        · obtain ⟨a, ha⟩ := hne
          simp only [Finset.mem_filter] at ha
          have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = s) ⊆ {a, -a} := fun x hx => by
            simp only [Finset.mem_filter] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact sq_eq_sq_iff_eq_or_eq_neg.mp (hx.2.trans ha.2.symm)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      have hle : (Finset.univ : Finset (ZMod p)).card ≤ 1 + (S₁.erase 0).card * 2 := by
        rw [hpart, ← Finset.add_sum_erase S₁ _ h0]
        have hs2 : ∑ s ∈ S₁.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card ≤
            ∑ _ ∈ S₁.erase 0, 2 :=
          Finset.sum_le_sum fun s hs => hfib s (Finset.mem_of_mem_erase hs)
        simp only [Finset.sum_const, smul_eq_mul] at hs2; omega
      have hsc : (S₁.erase 0).card + 1 = S₁.card := Finset.card_erase_add_one h0
      rw [Finset.card_univ, ZMod.card p] at hle
      omega
    let S₂ : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => (u₀ : ZMod p) - y ^ 2)
    have hS₂ : S₂.card = S₁.card := by
      have : S₂ = S₁.image (fun s => (u₀ : ZMod p) - s) := by ext z; simp [S₁, S₂]
      rw [this]
      exact Finset.card_image_of_injective _ fun a b hab => by linear_combination -hab
    have hinter : (S₁ ∩ S₂).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hu := Finset.card_union_add_card_inter S₁ S₂
      rw [hem, Finset.card_empty, add_zero] at hu
      have hle : (S₁ ∪ S₂).card ≤ p := by
        have h1 : (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (ZMod p)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rwa [Finset.card_univ, ZMod.card p] at h1
      omega
    obtain ⟨z, hz⟩ := hinter
    rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
    obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hz1
    obtain ⟨y₀, _, hy₀⟩ := Finset.mem_image.mp hz2
    have hxy : x₀ ^ 2 + y₀ ^ 2 = (u₀ : ZMod p) := by linear_combination hx₀ - hy₀
    let m : ℕ := x₀.val ^ 2 + y₀.val ^ 2
    have hm_mod : (m : ZMod p) = (u₀ : ZMod p) := by
      simp [m, hxy]
    have hndvd : ¬ p ∣ m := by
      rw [← ZMod.natCast_eq_zero_iff, hm_mod]; exact u₀.ne_zero
    let w : Fin 8 → ℚ_[p] := ![(x₀.val : ℚ_[p]), (y₀.val : ℚ_[p]), 0, 0, 0, 0, 0, 0]
    have hqw : stdQ w = (m : ℚ_[p]) := by
      rw [stdQ_explicit]; simp [w, m]
    have hn1 : ‖stdQ w‖ = 1 := by
      rw [hqw, Padic.norm_natCast_eq_one_iff]; exact hpp.coprime_iff_not_dvd.mpr hndvd
    refine ⟨w, hn1, fun s hs => ?_⟩
    have hs1 : ‖s‖ ≤ 1 := by
      have : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs, hn1]
      nlinarith [norm_nonneg s]
    let sZ : ℤ_[p] := ⟨s, hs1⟩
    have hsZ : sZ ^ 2 = (m : ℤ_[p]) := Subtype.ext (by change s ^ 2 = (m : ℚ_[p]); rwa [← hqw])
    have hmod := congrArg (PadicInt.toZMod (p := p)) hsZ
    rw [map_pow, map_natCast, hm_mod] at hmod
    exact hu₀_ns (PadicInt.toZMod sZ) hmod

/-- For EVERY prime `p`, there exists `g₀ ∈ SO(E_8)(ℚ_p)` whose spinor norm is outside
`{1, p mod (ℚ_pˣ)²}`! -/
lemma exists_bad_soE8_point (p : ℕ) [Fact p.Prime] :
    let hp_nz : (p : ℚ_[p]) ≠ 0 :=
      (Nat.cast_ne_zero (R := ℚ_[p])).mpr (Fact.out : p.Prime).ne_zero
    ∃ g₀ : soE8Z.points ℚ_[p],
      spinorNorm ℚ_[p] g₀ ≠ 1 ∧ spinorNorm ℚ_[p] g₀ ≠ sqMk hp_nz := by
  intro hp_nz
  have hpp : p.Prime := Fact.out
  obtain ⟨w, hwn, hwns⟩ := exists_nonsquare_unit_stdQ p
  have hwnz : stdQ w ≠ 0 := norm_ne_zero_iff.mp (by rw [hwn]; exact one_ne_zero)
  let e0 : Fin 8 → ℚ_[p] := Pi.single 0 1
  have he0nz : stdQ e0 ≠ 0 := by rw [stdQ_single_one]; exact one_ne_zero
  let h₀ : Matrix (Fin 8) (Fin 8) ℚ_[p] := stdRefl e0 * stdRefl w
  have hh₀ : IsStdSO h₀ := isStdSO_two_refl he0nz hwnz
  let M₀ : Matrix (Fin 8) (Fin 8) ℚ_[p] := e8PInvMat ℚ_[p] * h₀ * e8PField ℚ_[p]
  have hconj : e8PField ℚ_[p] * M₀ * e8PInvMat ℚ_[p] = h₀ := by
    dsimp only [M₀, e8PField]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e8PMat_mul_inv _ (two_mul_inv_two ℚ_[p]),
      Matrix.one_mul, Matrix.mul_assoc, e8PMat_mul_inv _ (two_mul_inv_two ℚ_[p]), Matrix.mul_one]
  have hM₀ : IsE8SO M₀ :=
    (isE8SO_iff_conj_isStdSO (2 : ℚ_[p])⁻¹ (two_mul_inv_two ℚ_[p]) M₀).mpr (hconj.symm ▸ hh₀)
  obtain ⟨gl₀, hgl₀⟩ := mkGL_of_isE8SO hM₀
  let g₀ : soE8Z.points ℚ_[p] := ⟨gl₀, (mem_soE8Z_points_iff_field gl₀).mpr (hgl₀ ▸ hM₀)⟩
  have hsn : spinorNorm ℚ_[p] g₀ = sqMk hwnz := by
    change stdSpinorNorm ℚ_[p] (e8PField ℚ_[p] * gl₀.val * e8PInvMat ℚ_[p])
      (conj_isStdSO_of_mem_soE8Z g₀) = sqMk hwnz
    have heq : e8PField ℚ_[p] * gl₀.val * e8PInvMat ℚ_[p] = h₀ := by rw [hgl₀, hconj]
    generalize_proofs _ pf
    revert pf; rw [heq]; intro pf
    rw [stdSpinorNorm_two_refl he0nz hwnz]
    change QuotientGroup.mk _ = QuotientGroup.mk _; congr 1; apply Units.ext
    simp [e0, stdQ_single_one]
  refine ⟨g₀, ?_, ?_⟩
  · rw [hsn]; intro hc; obtain ⟨s, hs⟩ := (sqMk_eq_one_iff hwnz).mp hc; exact hwns s hs
  · rw [hsn]; intro hc; obtain ⟨s, hs⟩ := (sqMk_eq_iff hwnz hp_nz).mp hc
    have hsnz : s ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hs
      exact mul_ne_zero hwnz hp_nz hs.symm
    have hnm : ‖s ^ 2‖ = ‖stdQ w‖ * ‖(p : ℚ_[p])‖ := by rw [hs, norm_mul]
    rw [norm_pow, hwn, one_mul, Padic.norm_eq_zpow_neg_valuation hsnz,
      Padic.norm_p, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one] at hnm
    have hinj := (zpow_right_strictMono₀ (show (1 : ℝ) < (p : ℝ) by exact_mod_cast
      hpp.one_lt)).injective
      hnm
    omega

/-- Unconditional failure of density of `SO(E_8)(ℤ[1/p]) · Im(φ)` in `SO(E_8)(ℚ_p)` for EVERY
prime `p` and EVERY additive group homomorphism `φ : ℚ_p →+ SO(E_8)(ℚ_p)` (by 2-divisibility of
`ℚ_p`, `Im(φ) ⊆ ker(spinorNorm)`, so `spinorNorm` takes only values in `{1, p mod (ℚ_pˣ)²}` on
the product set and misses the nonempty open coset `spinorNorm⁻¹(u (ℚ_pˣ)²)`). -/
theorem not_dense_zInvPProductSet (p : ℕ) [Fact p.Prime]
    (φ : ℚ_[p] →+ Additive (soE8Z.points ℚ_[p])) :
    ¬ Dense (zInvPProductSet soE8Z p φ) := by
  intro hdense
  let hp_nz : (p : ℚ_[p]) ≠ 0 :=
    (Nat.cast_ne_zero (R := ℚ_[p])).mpr (Fact.out : p.Prime).ne_zero
  -- Every `φ x` lies in `ker (spinorNorm ℚ_[p])` because `ℚ_[p]` is `2`-divisible!
  have hφ_one : ∀ x : ℚ_[p], spinorNorm ℚ_[p] (Additive.toMul (φ x)) = 1 := fun x => by
    let y : ℚ_[p] := x / 2
    have hxy : x = y + y := by dsimp [y]; ring
    have hmul : Additive.toMul (φ x) = Additive.toMul (φ y) * Additive.toMul (φ y) := by
      rw [hxy, map_add]; rfl
    rw [hmul, map_mul, sqQuot_mul_self]
  obtain ⟨g₀, hne1, hnep⟩ := exists_bad_soE8_point p
  have hnhds := spinorNorm_locally_const p g₀
  obtain ⟨U, hUsub, hUopen, hg₀U⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨g, hgS, hgU⟩ := hdense.exists_mem_open hUopen ⟨g₀, hg₀U⟩
  have hgsn : spinorNorm ℚ_[p] g = spinorNorm ℚ_[p] g₀ := hUsub hgU
  obtain ⟨γ, x, hgx⟩ := hgS
  let γp : soE8Z.points ℚ_[p] :=
    ⟨Matrix.GeneralLinearGroup.map (zInvPToPadic p) γ.1,
      gl_map_mem_points (zInvPToPadic p) (Subsingleton.elim _ _) soE8Z γ.1 γ.2⟩
  have hgeq : g = γp * Additive.toMul (φ x) := Subtype.ext hgx
  rw [hgeq, map_mul, hφ_one x] at hgsn
  have hgsn' : spinorNorm ℚ_[p] γp = spinorNorm ℚ_[p] g₀ :=
    (mul_one (spinorNorm ℚ_[p] γp)).symm.trans hgsn
  clear hgsn; have hgsn := hgsn'
  rcases spinorNorm_zInvP p γ with h1 | hp'
  · exact hne1 (hgsn.symm.trans h1)
  · exact hnep (hgsn.symm.trans hp')

end OMA.Mo392306

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392306.main) := by
  intro hmain
  obtain ⟨p, hp, φ, _, _, _, hdense⟩ :=
    hmain 8 Mo392306.soE8Q Mo392306.soE8Z Mo392306.torusQ
      Mo392306.isReductiveQ_soE8Q Mo392306.isNonAbelianQ_soE8Q
      Mo392306.isZModel_soE8 Mo392306.compactSpace_soE8Z_mod_center
      Mo392306.isMaximalTorusQ_torusQ
  exact @Mo392306.not_dense_zInvPProductSet p hp φ hdense
