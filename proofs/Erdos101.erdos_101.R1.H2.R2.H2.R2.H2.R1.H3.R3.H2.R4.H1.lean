import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R4.H1`

Constructs the bounded-degree exceptional locus `P(m, b) ∈ ℝ[m][b]` for a finite set `C` of
irreducible bivariate polynomials `G(X, Y) ∈ ℝ[X, Y]` of total degree `1 ≤ k ≤ d` as the product
over `G ∈ C` of the leading coefficient `L_G(m)` and the `(2k-1) × (2k-1)` Sylvester discriminant
`Res_Y(G(mY+b, Y), ∂_Y G(mY+b, Y))`.
-/

namespace OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1

noncomputable section

open Polynomial MvPolynomial Matrix
open scoped BigOperators Polynomial

section Sylvester

variable {R : Type*} [CommRing R]

/-- The `(2*k - 1) × (2*k - 1)` Sylvester matrix of `f` (deg ≤ k) and `g` (deg ≤ k - 1),
for `k ≥ 1`. Rows `0 .. k-2` hold shifted coefficients of `f`; rows `k-1 .. 2k-2` hold
shifted coefficients of `g`. -/
private def q1 (k : ℕ) (f g : R[X]) : Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) R :=
  fun i j =>
    if i.val < k - 1 then
      if i.val ≤ j.val then f.coeff (j.val - i.val) else 0
    else
      let r := i.val - (k - 1)
      if r ≤ j.val then g.coeff (j.val - r) else 0

def q2 (k : ℕ) (f g : R[X]) : R := (q1 k f g).det

private lemma q3 {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (f g : R[X]) :
    (q1 k f g).map φ = q1 k (f.map φ) (g.map φ) := by
  ext i j
  simp only [Matrix.map_apply, q1]
  split_ifs <;> simp [Polynomial.coeff_map]

private lemma q4 {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (f g : R[X]) :
    φ (q2 k f g) = q2 k (f.map φ) (g.map φ) := by
  unfold q2
  rw [RingHom.map_det]
  exact congrArg Matrix.det (q3 φ k f g)

private def q5 (k : ℕ) (w : Fin (2 * k - 1) → R) : R[X] :=
  ∑ i : Fin (k - 1), Polynomial.C (w ⟨i.val, by omega⟩) * Polynomial.X ^ i.val

private def q6 (k : ℕ) (w : Fin (2 * k - 1) → R) : R[X] :=
  ∑ r : Fin k, Polynomial.C (w ⟨(k - 1) + r.val, by omega⟩) * Polynomial.X ^ r.val

private lemma q7 (k : ℕ) (w : Fin (2 * k - 1) → R) (i : ℕ) :
    (q5 k w).coeff i = if h : i < k - 1 then w ⟨i, by omega⟩ else 0 := by
  unfold q5
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro x _ hx; rw [if_neg]; intro heq; apply hx; exact Fin.ext heq.symm
    · intro hx; exact absurd (Finset.mem_univ _) hx
  · apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]; omega

private lemma q8 (k : ℕ) (w : Fin (2 * k - 1) → R) (r : ℕ) :
    (q6 k w).coeff r = if h : r < k then w ⟨(k - 1) + r, by omega⟩ else 0 := by
  unfold q6
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩]
    · simp
    · intro x _ hx; rw [if_neg]; intro heq; apply hx; exact Fin.ext heq.symm
    · intro hx; exact absurd (Finset.mem_univ _) hx
  · apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]; omega

private lemma q9 (k : ℕ) (hk : 1 ≤ k) (f g : R[X])
    (w : Fin (2 * k - 1) → R) (j : Fin (2 * k - 1)) :
    (w ᵥ* q1 k f g) j = (q5 k w * f + q6 k w * g).coeff j.val := by
  rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
  simp only [Matrix.vecMul, dotProduct]
  have hsplit : ∑ i : Fin (2 * k - 1), w i * q1 k f g i j =
      (∑ i : Fin (k - 1), w ⟨i.val, by omega⟩ * (if i.val ≤ j.val then f.coeff (j.val - i.val) else 0)) +
      (∑ r : Fin k, w ⟨(k - 1) + r.val, by omega⟩ * (if r.val ≤ j.val then g.coeff (j.val - r.val) else 0)) := by
    have hcard : 2 * k - 1 = (k - 1) + k := by omega
    let e : Fin (k - 1) ⊕ Fin k ≃ Fin (2 * k - 1) :=
      finSumFinEquiv.trans (finCongr hcard.symm)
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      have he : (e (Sum.inl i)).val = i.val := by simp [e]
      have hfin : e (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext he
      rw [hfin]
      simp only [q1, if_pos i.isLt]
    · apply Finset.sum_congr rfl; intro r _
      have he : (e (Sum.inr r)).val = (k - 1) + r.val := by simp [e]
      have hfin : e (Sum.inr r) = ⟨(k - 1) + r.val, by omega⟩ := Fin.ext he
      rw [hfin]
      simp only [q1, show ¬ (k - 1) + r.val < k - 1 by omega, ↓reduceIte,
        show (k - 1) + r.val - (k - 1) = r.val by omega]
  rw [hsplit]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (q5 k w).coeff x * f.coeff y)]
    have h1 : ∑ x ∈ Finset.range (j.val + 1), (q5 k w).coeff x * f.coeff (j.val - x) =
        ∑ x ∈ Finset.range (j.val + 1), if x < k - 1 then w ⟨min x (2 * k - 2), by omega⟩ * f.coeff (j.val - x) else 0 := by
      apply Finset.sum_congr rfl; intro x _
      rw [q7]
      by_cases hx : x < k - 1
      · rw [dif_pos hx, if_pos hx]
        have hmin : min x (2 * k - 2) = x := Nat.min_eq_left (by omega)
        simp [hmin]
      · rw [dif_neg hx, if_neg hx, zero_mul]
    rw [h1]
    symm
    calc ∑ x ∈ Finset.range (j.val + 1), (if x < k - 1 then w ⟨min x (2 * k - 2), by omega⟩ * f.coeff (j.val - x) else 0)
        = ∑ i : Fin (k - 1), if i.val ≤ j.val then w ⟨i.val, by omega⟩ * f.coeff (j.val - i.val) else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · intro x hx
            have ⟨hx1, _⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)⟩
          · intro x1 _ x2 _ h; exact congrArg Fin.val h
          · intro i hi
            refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2), i.isLt⟩, rfl⟩
          · intro x hx
            have hx2 := (Finset.mem_filter.mp hx).2
            have hmin : min x (2 * k - 2) = x := Nat.min_eq_left (by omega)
            simp [hmin]
      _ = ∑ i : Fin (k - 1), w ⟨i.val, by omega⟩ * (if i.val ≤ j.val then f.coeff (j.val - i.val) else 0) := by
          apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (q6 k w).coeff x * g.coeff y)]
    have h1 : ∑ x ∈ Finset.range (j.val + 1), (q6 k w).coeff x * g.coeff (j.val - x) =
        ∑ x ∈ Finset.range (j.val + 1), if x < k then w ⟨min ((k - 1) + x) (2 * k - 2), by omega⟩ * g.coeff (j.val - x) else 0 := by
      apply Finset.sum_congr rfl; intro x _
      rw [q8]
      by_cases hx : x < k
      · rw [dif_pos hx, if_pos hx]
        have hmin : min ((k - 1) + x) (2 * k - 2) = (k - 1) + x := Nat.min_eq_left (by omega)
        simp [hmin]
      · rw [dif_neg hx, if_neg hx, zero_mul]
    rw [h1]
    symm
    calc ∑ x ∈ Finset.range (j.val + 1), (if x < k then w ⟨min ((k - 1) + x) (2 * k - 2), by omega⟩ * g.coeff (j.val - x) else 0)
        = ∑ r : Fin k, if r.val ≤ j.val then w ⟨(k - 1) + r.val, by omega⟩ * g.coeff (j.val - r.val) else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · intro x hx
            have ⟨hx1, _⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)⟩
          · intro x1 _ x2 _ h; exact congrArg Fin.val h
          · intro r hr
            refine ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2), r.isLt⟩, rfl⟩
          · intro x hx
            have hx2 := (Finset.mem_filter.mp hx).2
            have hmin : min ((k - 1) + x) (2 * k - 2) = (k - 1) + x := Nat.min_eq_left (by omega)
            simp [hmin]
      _ = ∑ r : Fin k, w ⟨(k - 1) + r.val, by omega⟩ * (if r.val ≤ j.val then g.coeff (j.val - r.val) else 0) := by
          apply Finset.sum_congr rfl; intro r _; split_ifs <;> simp

private lemma q10 {k : ℕ} (w : Fin (2 * k - 1) → R) {i : ℕ} (hi : k - 1 ≤ i) :
    (q5 k w).coeff i = 0 := by
  rw [q7, dif_neg (by omega)]

private lemma q11 {k : ℕ} (w : Fin (2 * k - 1) → R) {r : ℕ} (hr : k ≤ r) :
    (q6 k w).coeff r = 0 := by
  rw [q8, dif_neg (by omega)]

private lemma q12 {k : ℕ} (hk : 1 ≤ k) {w : Fin (2 * k - 1) → R}
    (ha : q5 k w = 0) (hb : q6 k w = 0) : w = 0 := by
  funext i
  by_cases hi : i.val < k - 1
  · have h := congrArg (fun p : R[X] => p.coeff i.val) ha
    rw [q7, dif_pos hi, Polynomial.coeff_zero] at h
    exact h
  · have hr : i.val - (k - 1) < k := by omega
    have h := congrArg (fun p : R[X] => p.coeff (i.val - (k - 1))) hb
    rw [q8, dif_pos hr, Polynomial.coeff_zero] at h
    have hidx : (⟨(k - 1) + (i.val - (k - 1)), by omega⟩ : Fin (2 * k - 1)) = i := Fin.ext (by dsimp; omega)
    rwa [hidx] at h

private lemma q13 {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {f g : K[X]} (hf : f.natDegree = k) (hg : g.natDegree ≤ k - 1)
    (hcop : IsCoprime f g) : q2 k f g ≠ 0 := by
  intro hdet
  have hdetT : (q1 k f g)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨w, hw0, hmw⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := (q1 k f g)ᵀ)).mpr hdetT
  have hvm : w ᵥ* q1 k f g = 0 := by
    rw [← Matrix.mulVec_transpose]; exact hmw
  have hlin : q5 k w * f + q6 k w * g = 0 := by
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j < 2 * k - 1
    · have h := congrFun hvm ⟨j, hj⟩
      rw [q9 k hk f g w ⟨j, hj⟩] at h
      exact h
    · rw [Polynomial.coeff_add]
      have h1 : (q5 k w * f).coeff j = 0 := by
        by_cases hA : q5 k w = 0
        · simp [hA]
        · have hAdeg : (q5 k w).natDegree < k - 1 := by
            by_contra hge; push Not at hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hA (q10 w hge)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega))
      have h2 : (q6 k w * g).coeff j = 0 := by
        by_cases hB : q6 k w = 0
        · simp [hB]
        · have hBdeg : (q6 k w).natDegree < k := by
            by_contra hge; push Not at hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hB (q11 w hge)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega))
      rw [h1, h2, add_zero]
  have hfdvd : f ∣ q6 k w * g := ⟨-q5 k w, by linear_combination hlin⟩
  have hfdvdb : f ∣ q6 k w := hcop.dvd_of_dvd_mul_right hfdvd
  have hb0 : q6 k w = 0 := by
    by_contra hne
    have hle : f.natDegree ≤ (q6 k w).natDegree := Polynomial.natDegree_le_of_dvd hfdvdb hne
    have hlt : (q6 k w).natDegree < k := by
      by_contra hge; push Not at hge
      have hc := q11 w hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne hc
    omega
  have ha0 : q5 k w = 0 := by
    rw [hb0, zero_mul, add_zero] at hlin
    have hf0 : f ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hf; omega
    exact (mul_eq_zero.mp hlin).resolve_right hf0
  exact hw0 (q12 hk ha0 hb0)

private lemma q14 {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {f g : K[X]} (hf : f.natDegree = k) (hg : g.natDegree ≤ k - 1)
    (hdet : q2 k f g ≠ 0) : IsCoprime f g := by
  classical
  have hf0 : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hf; omega
  set d := EuclideanDomain.gcd f g
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_right f g
  have hd0 : d ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdf))
  have hd_deg : d.natDegree = 0 := by
    by_contra hpos
    have hd1 : 1 ≤ d.natDegree := Nat.pos_of_ne_zero hpos
    obtain ⟨u, hu⟩ := hdf
    obtain ⟨v, hv⟩ := hdg
    have hu0 : u ≠ 0 := fun h0 => hf0 (by rw [hu, h0, mul_zero])
    have hu_deg : u.natDegree < k := by
      have := Polynomial.natDegree_mul hd0 hu0
      rw [← hu, hf] at this; omega
    have hv_deg : v.natDegree < k - 1 ∨ v = 0 := by
      by_cases hv0 : v = 0
      · exact Or.inr hv0
      · left
        have := Polynomial.natDegree_mul hd0 hv0
        rw [← hv] at this; omega
    let w : Fin (2 * k - 1) → K := fun i =>
      if i.val < k - 1 then v.coeff i.val else -(u.coeff (i.val - (k - 1)))
    have hwA : q5 k w = v := by
      ext i
      rw [q7]
      split_ifs with h
      · simp [w, h]
      · rcases hv_deg with hlt | rfl
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · simp
    have hwB : q6 k w = -u := by
      ext r
      rw [q8]
      split_ifs with h
      · simp only [w, show ¬ (k - 1) + r < k - 1 by omega, ↓reduceIte,
          show (k - 1) + r - (k - 1) = r by omega, Polynomial.coeff_neg]
      · rw [Polynomial.coeff_neg, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]
    have hw0 : w ≠ 0 := by
      intro h0
      have : -u = 0 := by rw [← hwB, h0]; ext r; rw [q8]; split_ifs <;> simp
      exact hu0 (neg_eq_zero.mp this)
    have hvm : w ᵥ* q1 k f g = 0 := by
      funext j
      rw [q9 k hk f g w j, hwA, hwB]
      have hzero : v * f + (-u) * g = 0 := by rw [hu, hv]; ring
      rw [hzero, Polynomial.coeff_zero]; rfl
    have hmw : (q1 k f g)ᵀ *ᵥ w = 0 := by rw [Matrix.mulVec_transpose]; exact hvm
    have hdetT : (q1 k f g)ᵀ.det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff (M := (q1 k f g)ᵀ)).mp ⟨w, hw0, hmw⟩
    rw [Matrix.det_transpose] at hdetT
    exact hdet hdetT
  have hd_unit : IsUnit d := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hd0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg, h0, map_zero])))
  obtain ⟨u, hu⟩ := hd_unit
  have hbez : (u : K[X]) = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
    hu.trans (EuclideanDomain.gcd_eq_gcd_ab f g)
  refine ⟨EuclideanDomain.gcdA f g * (↑u⁻¹ : K[X]), EuclideanDomain.gcdB f g * (↑u⁻¹ : K[X]), ?_⟩
  calc EuclideanDomain.gcdA f g * (↑u⁻¹ : K[X]) * f + EuclideanDomain.gcdB f g * (↑u⁻¹ : K[X]) * g
      = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * (↑u⁻¹ : K[X]) := by ring
    _ = (u : K[X]) * (↑u⁻¹ : K[X]) := by rw [← hbez]
    _ = 1 := Units.mul_inv u

end Sylvester

/- ### Universal substitution and bivariate degree bounds -/

private abbrev A := Polynomial (Polynomial ℝ)

def evA (m b : ℝ) : A →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom m) b

private def q17 : A := Polynomial.C Polynomial.X
private def q18 : A := Polynomial.X

def q19 : MvPolynomial (Fin 2) ℝ →+* Polynomial A :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))
    ![Polynomial.C q17 * Polynomial.X + Polynomial.C q18, Polynomial.X]

private lemma q20 (G : MvPolynomial (Fin 2) ℝ) (m b : ℝ) :
    (q19 G).map (evA m b) =
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C m * Polynomial.X + Polynomial.C b, Polynomial.X] G := by
  have h : (Polynomial.mapRingHom (evA m b)).comp q19 =
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C m * Polynomial.X + Polynomial.C b, Polynomial.X] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [q19, evA]
    · intro i; fin_cases i <;> simp [q19, evA, q17, q18]
  exact RingHom.congr_fun h G

/-- Bidegree bound `P.natDegree ≤ D ∧ ∀ j, (P.coeff j).natDegree ≤ D` in `A = ℝ[m][b]`. -/
private def q21 (P : A) (D : ℕ) : Prop :=
  P.natDegree ≤ D ∧ ∀ j, (P.coeff j).natDegree ≤ D

private lemma q22 (D : ℕ) : q21 0 D := by
  refine ⟨by simp, fun j => by simp⟩

private lemma q23 (c : ℝ) (D : ℕ) : q21 (Polynomial.C (Polynomial.C c)) D := by
  refine ⟨by simp, fun j => by cases j <;> simp⟩

private lemma q24 : q21 q17 1 := by
  refine ⟨by simp [q17], fun j => by cases j <;> simp [q17]⟩

private lemma q25 : q21 q18 1 := by
  refine ⟨by simp [q18], fun j => by
    by_cases h1 : j = 1
    · subst h1; simp [q18]
    · rw [show q18 = Polynomial.X from rfl, Polynomial.coeff_X_of_ne_one h1]; simp⟩

lemma q26 {P : A} {D₁ D₂ : ℕ} (h : q21 P D₁) (hle : D₁ ≤ D₂) : q21 P D₂ :=
  ⟨h.1.trans hle, fun j => (h.2 j).trans hle⟩

private lemma q27 {P Q : A} {D : ℕ} (hP : q21 P D) (hQ : q21 Q D) : q21 (P + Q) D := by
  refine ⟨Polynomial.natDegree_add_le_of_degree_le hP.1 hQ.1, fun j => ?_⟩
  rw [Polynomial.coeff_add]
  exact Polynomial.natDegree_add_le_of_degree_le (hP.2 j) (hQ.2 j)

private lemma q28 {P Q : A} {D₁ D₂ : ℕ} (hP : q21 P D₁) (hQ : q21 Q D₂) :
    q21 (P * Q) (D₁ + D₂) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun j => ?_⟩
  rw [Polynomial.coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hP.2 x.1) (hQ.2 x.2))

private lemma q29 {ι : Type*} (s : Finset ι) (f : ι → A) (D : ℕ)
    (hf : ∀ i ∈ s, q21 (f i) D) : q21 (∑ i ∈ s, f i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using q22 D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact q27 (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma q30 {ι : Type*} (s : Finset ι) (f : ι → A) (D : ℕ)
    (hf : ∀ i ∈ s, q21 (f i) D) : q21 (∏ i ∈ s, f i) (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using q23 1 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact q28 (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma q31 {P : A} {D : ℕ} (z : ℤ) (hP : q21 P D) : q21 (z • P) D := by
  have h1 : z • P = Polynomial.C (Polynomial.C (z : ℝ)) * P := by
    rw [← zsmul_one, map_zsmul, map_zsmul, map_one, map_one, smul_mul_assoc, one_mul]
  rw [h1]
  simpa using q28 (q23 (z : ℝ) 0) hP

private lemma q32 {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (D : ℕ)
    (hM : ∀ i j, q21 (M i j) D) : q21 M.det (n * D) := by
  rw [Matrix.det_apply]
  apply q29
  intro σ _
  apply q31
  have h := q30 Finset.univ (fun i : Fin n => M (σ i) i) D (fun i _ => hM (σ i) i)
  simpa using h

private lemma q33 (s : Fin 2 →₀ ℕ) (c : ℝ) :
    let q := q19 (MvPolynomial.monomial s c)
    q.natDegree ≤ s 0 + s 1 ∧ ∀ t, q21 (q.coeff t) (s 0) := by
  intro q
  have hq : q = Polynomial.C (Polynomial.C (Polynomial.C c)) *
      (Polynomial.C q17 * Polynomial.X + Polynomial.C q18) ^ (s 0) * Polynomial.X ^ (s 1) := by
    simp only [q, q19, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_assoc]
    rfl
  -- Prove by induction on n = s 0 that (C q17 * X + C q18)^n has natDegree <= n and coeffs q21 n
  have hpow : ∀ n : ℕ, ((Polynomial.C q17 * Polynomial.X + Polynomial.C q18) ^ n).natDegree ≤ n ∧
      ∀ t, q21 (((Polynomial.C q17 * Polynomial.X + Polynomial.C q18) ^ n).coeff t) n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, fun t => by
        rw [pow_zero, Polynomial.coeff_one]
        split_ifs
        · exact q23 1 0
        · exact q22 0⟩
    | succ n ih =>
      rw [pow_succ]
      have hlin_deg : (Polynomial.C q17 * Polynomial.X + Polynomial.C q18).natDegree ≤ 1 := by
        have h1 : (Polynomial.C q17 * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le q17 Polynomial.X).trans Polynomial.natDegree_X_le
        have h2 : (Polynomial.C q18 : Polynomial A).natDegree ≤ 1 := by simp
        exact Polynomial.natDegree_add_le_of_degree_le h1 h2
      refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 hlin_deg), fun t => ?_⟩
      cases t with
      | zero =>
        rw [mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X_zero,
          Polynomial.coeff_mul_C, zero_add]
        exact q28 (ih.2 0) q25
      | succ t =>
        rw [mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          Polynomial.coeff_mul_C]
        exact q27 (q28 (ih.2 t) q24) (q28 (ih.2 (t + 1)) q25)
  obtain ⟨hd, hc⟩ := hpow (s 0)
  rw [hq]
  refine ⟨?_, fun t => ?_⟩
  · have h1 : (Polynomial.C (Polynomial.C (Polynomial.C c)) *
        (Polynomial.C q17 * Polynomial.X + Polynomial.C q18) ^ (s 0)).natDegree ≤ s 0 :=
      Polynomial.natDegree_C_mul_le _ _ |>.trans hd
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 (Polynomial.natDegree_X_pow_le (s 1)))
  · rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul]
    split_ifs with h
    · simpa using q28 (q23 c 0) (hc (t - s 1))
    · exact q22 (s 0)

private lemma q34 (G : MvPolynomial (Fin 2) ℝ) :
    (q19 G).natDegree ≤ G.totalDegree ∧
    ∀ t, q21 ((q19 G).coeff t) G.totalDegree := by
  have hsum : G = ∑ s ∈ G.support, MvPolynomial.monomial s (G.coeff s) := G.as_sum
  have hterm : ∀ s ∈ G.support, s 0 + s 1 ≤ G.totalDegree := by
    intro s hs
    have hle : s.sum (fun _ e => e) ≤ G.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hs
    have hss : s.sum (fun _ e => e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  constructor
  · nth_rw 1 [hsum]
    rw [map_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
      (q33 s (G.coeff s)).1.trans (hterm s hs)
  · intro t
    nth_rw 1 [hsum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    apply q29
    intro s hs
    exact q26 ((q33 s (G.coeff s)).2 t) (by have := hterm s hs; omega)

/- ### Top homogeneous part `q35 G` and non-vanishing of `L_G` -/

private def q35 (G : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  ∑ s ∈ G.support.filter (fun s => s 0 + s 1 = G.totalDegree),
    Polynomial.C (G.coeff s) * Polynomial.X ^ (s 0)

private lemma q36 {G : MvPolynomial (Fin 2) ℝ} (hdeg : 1 ≤ G.totalDegree) :
    q35 G ≠ 0 := by
  have hG0 : G ≠ 0 := by intro h; rw [h, MvPolynomial.totalDegree_zero] at hdeg; omega
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG0
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup G.support hne (fun s => s.sum (fun _ e => e))
  have hs₀_deg : s₀ 0 + s₀ 1 = G.totalDegree := by
    have hss : s₀.sum (fun _ e => e) = s₀ 0 + s₀ 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [MvPolynomial.totalDegree, hmax, hss]
  intro h0
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff (s₀ 0)) h0
  rw [Polynomial.coeff_zero, q35, Polynomial.finset_sum_coeff] at hc
  simp only [Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_eq_single s₀] at hc
  · simp only [↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp hs₀) hc
  · intro s hs hne'
    rw [if_neg]
    intro heq
    apply hne'
    have hs_deg := (Finset.mem_filter.mp hs).2
    ext i; fin_cases i
    · exact heq.symm
    · dsimp; omega
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hs₀, hs₀_deg⟩) hnot

private lemma q37 (G : MvPolynomial (Fin 2) ℝ) :
    (q19 G).coeff G.totalDegree = Polynomial.C (q35 G) := by
  have hmon : ∀ (s : Fin 2 →₀ ℕ) (c : ℝ),
      (q19 (MvPolynomial.monomial s c)).coeff (s 0 + s 1) =
        Polynomial.C (Polynomial.C c * Polynomial.X ^ (s 0)) := by
    intro s c
    have hq : q19 (MvPolynomial.monomial s c) =
        Polynomial.C (Polynomial.C (Polynomial.C c)) *
        (Polynomial.C q17 * Polynomial.X + Polynomial.C q18) ^ (s 0) * Polynomial.X ^ (s 1) := by
      simp only [q19, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_assoc]
      rfl
    have htop : ∀ n : ℕ, ((Polynomial.C q17 * Polynomial.X + Polynomial.C q18) ^ n).coeff n = q17 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, ih]
        have hlt : ((Polynomial.C q17 * Polynomial.X + Polynomial.C q18) ^ n).natDegree < n + 1 := by
          have h1 : (Polynomial.C q17 * Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_C_mul_le q17 Polynomial.X).trans Polynomial.natDegree_X_le
          have h2 : (Polynomial.C q18 : Polynomial A).natDegree ≤ 1 := by simp
          have hlin : (Polynomial.C q17 * Polynomial.X + Polynomial.C q18).natDegree ≤ 1 :=
            Polynomial.natDegree_add_le_of_degree_le h1 h2
          have hpow : ((Polynomial.C q17 * Polynomial.X + Polynomial.C q18) ^ n).natDegree ≤ n :=
            Polynomial.natDegree_pow_le.trans (by nlinarith)
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, add_zero, pow_succ]
    rw [hq, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, htop (s 0)]
    simp [q17, map_mul, map_pow]
  have hsum : G = ∑ s ∈ G.support, MvPolynomial.monomial s (G.coeff s) := G.as_sum
  nth_rw 1 [hsum]
  rw [map_sum, Polynomial.finsetSum_coeff, q35, map_sum, ← Finset.sum_filter_add_sum_filter_not G.support (fun s => s 0 + s 1 = G.totalDegree)]
  have hzero : ∑ s ∈ G.support.filter (fun s => ¬ (s 0 + s 1 = G.totalDegree)),
      (q19 (MvPolynomial.monomial s (G.coeff s))).coeff G.totalDegree = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have ⟨hsS, hne⟩ := Finset.mem_filter.mp hs
    have hle : s 0 + s 1 ≤ G.totalDegree := by
      have h1 : s.sum (fun _ e => e) ≤ G.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hsS
      have h2 : s.sum (fun _ e => e) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have hlt : (q19 (MvPolynomial.monomial s (G.coeff s))).natDegree < G.totalDegree :=
      (q33 s (G.coeff s)).1.trans_lt (lt_of_le_of_ne hle hne)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro s hs
  have heq := (Finset.mem_filter.mp hs).2
  rw [← heq]
  exact hmon s (G.coeff s)

/- ### Non-vanishing of the Sylvester discriminant for irreducible `G` -/

private def q38 : MvPolynomial (Fin 1) ℝ ≃+* Polynomial ℝ :=
  (MvPolynomial.finSuccEquiv ℝ 0).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)))

private lemma q39 (c : ℝ) : q38 (MvPolynomial.C c) = Polynomial.C c := by
  have h0 : MvPolynomial.finSuccEquiv ℝ 0 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  change (MvPolynomial.finSuccEquiv ℝ 0 (MvPolynomial.C c)).map
      (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).toRingHom = Polynomial.C c
  rw [h0, Polynomial.map_C]
  apply congrArg Polynomial.C
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.isEmptyRingEquiv_apply]
  exact (MvPolynomial.coeff_C (m := 0) (a := c)).trans (if_pos rfl)

private lemma q40 : q38 (MvPolynomial.X 0) = Polynomial.X := by
  change (MvPolynomial.finSuccEquiv ℝ 0 (MvPolynomial.X 0)).map
      (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).toRingHom = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private def q41 : MvPolynomial (Fin 2) ℝ ≃+* Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).toRingEquiv.trans (Polynomial.mapEquiv q38)

private lemma q42 (c : ℝ) : q41 (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  have h1 : MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  change (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.C c)).map q38.toRingHom =
    Polynomial.C (Polynomial.C c)
  rw [h1, Polynomial.map_C]
  exact congrArg Polynomial.C (q39 c)

private lemma q43 : q41 (MvPolynomial.X 0) = Polynomial.X := by
  change (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X 0)).map q38.toRingHom = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private lemma q44 : q41 (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (Fin.succ 0))).map q38.toRingHom =
    Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  exact congrArg Polynomial.C q40

private def q45 (m₀ : ℝ) : MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C m₀ * MvPolynomial.X 1 + MvPolynomial.X 0, MvPolynomial.X 1]

private def q46 (m₀ : ℝ) : MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0 - MvPolynomial.C m₀ * MvPolynomial.X 1, MvPolynomial.X 1]

private def q47 (m₀ : ℝ) : MvPolynomial (Fin 2) ℝ ≃+* Polynomial (Polynomial ℝ) :=
  let sh : MvPolynomial (Fin 2) ℝ ≃+* MvPolynomial (Fin 2) ℝ :=
    { toFun := q45 m₀
      invFun := q46 m₀
      left_inv := fun p => by
        have h : (q46 m₀).comp (q45 m₀) = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp [q45, q46]
          · intro i; fin_cases i <;> simp [q45, q46]
        exact RingHom.congr_fun h p
      right_inv := fun p => by
        have h : (q45 m₀).comp (q46 m₀) = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp [q45, q46]
          · intro i; fin_cases i <;> simp [q45, q46]
        exact RingHom.congr_fun h p
      map_mul' := (q45 m₀).map_mul
      map_add' := (q45 m₀).map_add }
  let sw : MvPolynomial (Fin 2) ℝ ≃+* MvPolynomial (Fin 2) ℝ :=
    (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv
  (sh.trans sw).trans q41

private lemma q48 (m₀ : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    q47 m₀ p = q41 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (q45 m₀ p)) := rfl

private lemma q49 (m₀ : ℝ) (G : MvPolynomial (Fin 2) ℝ) :
    q47 m₀ G = (q19 G).map (Polynomial.mapRingHom (Polynomial.evalRingHom m₀)) := by
  have h : (q47 m₀).toRingHom =
      (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom m₀))).comp q19 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [q48, q45, q19, q42]
    · intro i
      fin_cases i
      · change q41 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (q45 m₀ (MvPolynomial.X 0))) =
          (q19 (MvPolynomial.X 0)).map (Polynomial.mapRingHom (Polynomial.evalRingHom m₀))
        simp [q45, q19, q42, q43, q44, q17, q18]
      · change q41 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (q45 m₀ (MvPolynomial.X 1))) =
          (q19 (MvPolynomial.X 1)).map (Polynomial.mapRingHom (Polynomial.evalRingHom m₀))
        simp [q45, q19, q43]
  exact RingHom.congr_fun h G

lemma q50 {G : MvPolynomial (Fin 2) ℝ}
    (hG : Irreducible G) (hk1 : 1 ≤ G.totalDegree) :
    let k := G.totalDegree
    let F := q19 G
    let P_G : A := F.coeff k * q2 k F (Polynomial.derivative F)
    P_G ≠ 0 ∧ q21 P_G (2 * k * k) ∧
    ∀ m b : ℝ, evA m b P_G ≠ 0 →
      let f := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C m * Polynomial.X + Polynomial.C b, Polynomial.X] G
      f.natDegree = k ∧ Squarefree f := by
  intro k F P_G
  have hF_deg : F.natDegree ≤ k := (q34 G).1
  have hF_bi : ∀ t, q21 (F.coeff t) k := (q34 G).2
  have hdF_bi : ∀ t, q21 ((Polynomial.derivative F).coeff t) k := by
    intro t
    rw [Polynomial.coeff_derivative]
    have hcast : (F.coeff (t + 1)) * ((t : A) + 1) = (((t + 1 : ℕ) : ℤ) • F.coeff (t + 1)) := by
      rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one, mul_comm]
    rw [hcast]
    exact q31 _ (hF_bi (t + 1))
  have hSyl_bi : q21 (q2 k F (Polynomial.derivative F)) ((2 * k - 1) * k) := by
    apply q32
    intro i j
    simp only [q1]
    split_ifs
    · exact hF_bi _
    · exact q22 k
    · exact hdF_bi _
    · exact q22 k
  have hPG_bi : q21 P_G (2 * k * k) := by
    have h := q28 (hF_bi k) hSyl_bi
    refine q26 h ?_
    have : k + (2 * k - 1) * k = 2 * k * k := by
      have : 1 ≤ 2 * k := by omega
      zify [this]; ring
    omega
  have htop_ne : q35 G ≠ 0 := q36 hk1
  have hL_ne : F.coeff k ≠ 0 := by
    rw [q37 G]
    exact Polynomial.C_ne_zero.mpr htop_ne
  -- Pick m₀ ∈ ℝ with (q35 G).eval m₀ ≠ 0
  have hm₀_ex : ∃ m₀ : ℝ, (q35 G).eval m₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set ℝ) ⊆ ((q35 G).roots.toFinset : Set ℝ) := fun x _ =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots htop_ne).mpr (hall x))
    exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)
  obtain ⟨m₀, hm₀⟩ := hm₀_ex
  -- Show q2 k F (derivative F) ≠ 0 by evaluating at m₀ and mapping to FractionRing (Polynomial ℝ)
  have hD_ne : q2 k F (Polynomial.derivative F) ≠ 0 := by
    let ψ : A →+* Polynomial ℝ := Polynomial.mapRingHom (Polynomial.evalRingHom m₀)
    let H : Polynomial (Polynomial ℝ) := F.map ψ
    have hH_eq : H = q47 m₀ G := (q49 m₀ G).symm
    have hH_irred : Irreducible H := hH_eq ▸ (MulEquiv.irreducible_iff (q47 m₀).toMulEquiv).mpr hG
    have hH_coeff_k : H.coeff k = Polynomial.C ((q35 G).eval m₀) := by
      change (F.map ψ).coeff k = _
      rw [Polynomial.coeff_map, q37 G]
      simp [ψ]
    have hH_deg : H.natDegree = k := by
      have hle : H.natDegree ≤ k := Polynomial.natDegree_map_le.trans hF_deg
      have hge : k ≤ H.natDegree := Polynomial.le_natDegree_of_ne_zero (by
        rw [hH_coeff_k]; exact Polynomial.C_ne_zero.mpr hm₀)
      omega
    have hH_prim : H.IsPrimitive := by
      intro r hr
      have hlc : r ∣ H.leadingCoeff := by
        obtain ⟨q, hq⟩ := hr
        refine ⟨q.leadingCoeff, ?_⟩
        rw [hq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      rw [Polynomial.leadingCoeff, hH_deg, hH_coeff_k] at hlc
      exact isUnit_of_dvd_unit hlc (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm₀))
    let K := FractionRing (Polynomial ℝ)
    let ι : Polynomial ℝ →+* K := algebraMap (Polynomial ℝ) K
    have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℝ) K
    let HK : K[X] := H.map ι
    have hHK_irred : Irreducible HK :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hH_prim).mp hH_irred
    have hHK_deg : HK.natDegree = k := by
      rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hH_deg]
    have hdHK_deg : (Polynomial.derivative HK).natDegree ≤ k - 1 := by
      have := Polynomial.natDegree_derivative_le HK
      omega
    have hdHK_ne : Polynomial.derivative HK ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : K[X] => p.coeff (k - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative,
        show k - 1 + 1 = k by omega] at hc
      have hck : HK.coeff k ≠ 0 := by
        rw [← hHK_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hHK_irred.ne_zero
      have hk_ne : ((k - 1 : ℕ) : K) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (by omega)
      exact (mul_ne_zero hck hk_ne) hc
    have hcop_HK : IsCoprime HK (Polynomial.derivative HK) := by
      rw [hHK_irred.coprime_iff_not_dvd]
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hdHK_ne
      omega
    have hdet_K : q2 k HK (Polynomial.derivative HK) ≠ 0 :=
      q13 hk1 hHK_deg hdHK_deg hcop_HK
    intro h0
    apply hdet_K
    have h1 : ι (ψ (q2 k F (Polynomial.derivative F))) = q2 k HK (Polynomial.derivative HK) := by
      rw [q4, q4, Polynomial.derivative_map, Polynomial.derivative_map]
    rw [← h1, h0, map_zero, map_zero]
  refine ⟨mul_ne_zero hL_ne hD_ne, hPG_bi, fun m b hne => ?_⟩
  intro f
  have hf_eq : f = F.map (evA m b) := (q20 G m b).symm
  rw [map_mul] at hne
  have hL_ev : evA m b (F.coeff k) ≠ 0 := left_ne_zero_of_mul hne
  have hD_ev : evA m b (q2 k F (Polynomial.derivative F)) ≠ 0 := right_ne_zero_of_mul hne
  have hf_deg : f.natDegree = k := by
    have hle : f.natDegree ≤ k := hf_eq ▸ Polynomial.natDegree_map_le.trans hF_deg
    have hge : k ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero (by
      rw [hf_eq, Polynomial.coeff_map]; exact hL_ev)
    omega
  have hdf_deg : (Polynomial.derivative f).natDegree ≤ k - 1 := by
    have := Polynomial.natDegree_derivative_le f; omega
  have hdet_f : q2 k f (Polynomial.derivative f) ≠ 0 := by
    rw [hf_eq, Polynomial.derivative_map, ← q4]
    exact hD_ev
  have hcop : IsCoprime f (Polynomial.derivative f) :=
    q14 hk1 hf_deg hdf_deg hdet_f
  exact ⟨hf_deg, Polynomial.Separable.squarefree hcop⟩

end

end OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1

open OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4.H1 := by
  intro d
  refine ⟨2 * d * d * d, fun C hC hG => ?_⟩
  classical
  let fac (G : MvPolynomial (Fin 2) ℝ) : Polynomial (Polynomial ℝ) :=
    let F := q19 G
    F.coeff G.totalDegree *
      q2 G.totalDegree F (Polynomial.derivative F)
  have hcard_mul : C.card * (2 * d * d) ≤ 2 * d * d * d :=
    calc C.card * (2 * d * d) ≤ d * (2 * d * d) := Nat.mul_le_mul_right _ hC
      _ = 2 * d * d * d := by ring
  refine ⟨∏ G ∈ C, fac G, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun G hGC =>
      (q50 (hG G hGC).1 (hG G hGC).2.1).1
  · have hbi := q30 C fac (2 * d * d)
      (fun G hGC => q26
        (q50 (hG G hGC).1 (hG G hGC).2.1).2.1
        (by have hle := (hG G hGC).2.2; nlinarith))
    exact hbi.1.trans hcard_mul
  · intro j
    have hbi := q30 C fac (2 * d * d)
      (fun G hGC => q26
        (q50 (hG G hGC).1 (hG G hGC).2.1).2.1
        (by have hle := (hG G hGC).2.2; nlinarith))
    exact (hbi.2 j).trans hcard_mul
  · intro m b hne G hGC
    have hne' : evA m b (∏ G' ∈ C, fac G') ≠ 0 := hne
    rw [map_prod] at hne'
    have hGne : evA m b (fac G) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne' G hGC
    exact (q50 (hG G hGC).1 (hG G hGC).2.1).2.2 m b hGne
