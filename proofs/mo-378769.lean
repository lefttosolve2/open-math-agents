import OMAStatements.S_mo_378769
import Mathlib

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace Mo378769Proof

open OMA.S_mo_378769 Polynomial Matrix TopologicalSpace
open scoped Classical TensorProduct

/-. ### Section 1: Quaternion polynomial algebra over `ℍ[ℝ][X]` -/

abbrev H : Type := Quaternion ℝ

def hi : H := ⟨0, 1, 0, 0⟩
def hj : H := ⟨0, 0, 1, 0⟩
def hk : H := ⟨0, 0, 0, 1⟩

lemma h_one_def : (1 : H) = ⟨1, 0, 0, 0⟩ := rfl
lemma h_zero_def : (0 : H) = ⟨0, 0, 0, 0⟩ := rfl

lemma hi_ne_one : hi ≠ (1 : H) := by
  intro h
  have h1 : (0 : ℝ) = 1 := congr_arg QuaternionAlgebra.re h
  norm_num at h1

/-- Elementary upper-triangular matrix `[[1, c * X], [0, 1]]` over `H[X]`. -/
def elemU (c : H) : Matrix (Fin 2) (Fin 2) H[X] :=
  !![1, C c * X; 0, 1]

/-- Elementary lower-triangular matrix `[[1, 0], [c * X, 1]]` over `H[X]`. -/
def elemL (c : H) : Matrix (Fin 2) (Fin 2) H[X] :=
  !![1, 0; C c * X, 1]

lemma elemU_mul_neg (c : H) : elemU c * elemU (-c) = 1 := by
  ext r s : 2
  fin_cases r <;> fin_cases s <;>
    simp [elemU, Matrix.mul_apply, Fin.sum_univ_two, map_neg, neg_mul]

lemma elemL_mul_neg (c : H) : elemL c * elemL (-c) = 1 := by
  ext r s : 2
  fin_cases r <;> fin_cases s <;>
    simp [elemL, Matrix.mul_apply, Fin.sum_univ_two, map_neg, neg_mul]

/-- Evaluate an `H[X]` polynomial at a real scalar `r : ℝ` (central in `H`). -/
def evalReal (r : ℝ) : H[X] →+* H where
  toFun p := p.eval₂ (RingHom.id H) (algebraMap ℝ H r)
  map_one' := Polynomial.eval₂_one _ _
  map_zero' := Polynomial.eval₂_zero _ _
  map_add' _ _ := Polynomial.eval₂_add _ _
  map_mul' _ q := Polynomial.eval₂_mul_noncomm _ _ fun k =>
    (Algebra.commutes r (q.coeff k)).symm

lemma evalReal_C (r : ℝ) (q : H) : evalReal r (C q) = q :=
  Polynomial.eval₂_C _ _

lemma evalReal_X (r : ℝ) : evalReal r (X : H[X]) = algebraMap ℝ H r :=
  Polynomial.eval₂_X _ _

lemma evalReal_zero_elemU (c : H) : (elemU c).map (evalReal 0) = 1 := by
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;> simp [elemU, evalReal_X]

lemma evalReal_zero_elemL (c : H) : (elemL c).map (evalReal 0) = 1 := by
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;> simp [elemL, evalReal_X]

lemma evalReal_one_elemU (c : H) : (elemU c).map (evalReal 1) = !![1, c; 0, 1] := by
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;> simp [elemU, evalReal_C, evalReal_X]

lemma evalReal_one_elemL (c : H) : (elemL c).map (evalReal 1) = !![1, 0; c, 1] := by
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;> simp [elemL, evalReal_C, evalReal_X]

/-- Whitehead product in `E₂(H[X])` evaluating to `1` at `t = 0` and `diag(a b a⁻¹ b⁻¹, 1)`
at `t = 1`. -/
def whiteheadComm (a ai b bi : H) : Matrix (Fin 2) (Fin 2) H[X] :=
  elemU (a * (b - 1)) * elemL ai * elemU (a * (bi - 1)) * elemL (-b * ai) *
    elemU (bi - 1) * elemL 1 * elemU (b - 1) * elemL (-bi)

def whiteheadCommInv (a ai b bi : H) : Matrix (Fin 2) (Fin 2) H[X] :=
  elemL (-(-bi)) * elemU (-(b - 1)) * elemL (-1) * elemU (-(bi - 1)) *
    elemL (-(-b * ai)) * elemU (-(a * (bi - 1))) * elemL (-ai) * elemU (-(a * (b - 1)))

lemma mul_pair_cancel {R : Type*} [Ring R] (x y yi z : R) (h : y * yi = 1) :
    x * y * (yi * z) = x * z := by
  rw [mul_assoc x y (yi * z), ← mul_assoc y yi z, h, one_mul]

lemma whiteheadComm_mul_inv (a ai b bi : H) :
    whiteheadComm a ai b bi * whiteheadCommInv a ai b bi = 1 := by
  unfold whiteheadComm whiteheadCommInv
  have step (M N Ni K : Matrix (Fin 2) (Fin 2) H[X]) (h : N * Ni = 1) :
      M * N * (Ni * K) = M * K := mul_pair_cancel M N Ni K h
  simp only [mul_assoc]
  have cancelL (c : H) (K : Matrix (Fin 2) (Fin 2) H[X]) :
      elemL c * (elemL (-c) * K) = K := by
    rw [← mul_assoc, elemL_mul_neg, one_mul]
  have cancelU (c : H) (K : Matrix (Fin 2) (Fin 2) H[X]) :
      elemU c * (elemU (-c) * K) = K := by
    rw [← mul_assoc, elemU_mul_neg, one_mul]
  simp only [cancelL, cancelU, elemU_mul_neg]

lemma whiteheadCommInv_mul (a ai b bi : H) :
    whiteheadCommInv a ai b bi * whiteheadComm a ai b bi = 1 := by
  unfold whiteheadComm whiteheadCommInv
  simp only [mul_assoc]
  have cancelL (c : H) (K : Matrix (Fin 2) (Fin 2) H[X]) :
      elemL (-c) * (elemL c * K) = K := by
    have h := elemL_mul_neg (-c)
    rw [neg_neg] at h
    rw [← mul_assoc, h, one_mul]
  have cancelU (c : H) (K : Matrix (Fin 2) (Fin 2) H[X]) :
      elemU (-c) * (elemU c * K) = K := by
    have h := elemU_mul_neg (-c)
    rw [neg_neg] at h
    rw [← mul_assoc, h, one_mul]
  have hlast := elemL_mul_neg (-bi)
  rw [neg_neg] at hlast
  simp only [cancelL, cancelU]
  simpa using elemL_mul_neg (-(-bi))

lemma exists_stably_free_matrix :
    ∃ U Uinv : Matrix (Fin 2) (Fin 2) H[X],
      U * Uinv = 1 ∧ Uinv * U = 1 ∧
      U.map (evalReal 0) = 1 ∧
      U.map (evalReal 1) = !![hi, 0; 0, 1] := by
  let a : H := 1 + hi
  let ai : H := ⟨1 / 2, -(1 / 2), 0, 0⟩
  let b : H := hj
  let bi : H := -hj
  refine ⟨whiteheadComm a ai b bi, whiteheadCommInv a ai b bi,
    whiteheadComm_mul_inv a ai b bi, whiteheadCommInv_mul a ai b bi, ?_, ?_⟩
  · have hm (A B : Matrix (Fin 2) (Fin 2) H[X]) :
        (A * B).map (evalReal 0) = A.map (evalReal 0) * B.map (evalReal 0) :=
      (RingHom.mapMatrix (evalReal 0)).map_mul A B
    unfold whiteheadComm
    simp only [hm, evalReal_zero_elemU, evalReal_zero_elemL, mul_one]
  · have hm (A B : Matrix (Fin 2) (Fin 2) H[X]) :
        (A * B).map (evalReal 1) = A.map (evalReal 1) * B.map (evalReal 1) :=
      (RingHom.mapMatrix (evalReal 1)).map_mul A B
    unfold whiteheadComm
    simp only [hm, evalReal_one_elemU, evalReal_one_elemL]
    have m2 (x y : H) (hx : x * y = 1) (hy : y * x = 1) :
        (!![1, x - 1; 0, 1] * !![1, 0; 1, 1] * !![1, y - 1; 0, 1] * !![1, 0; -x, 1] :
          Matrix (Fin 2) (Fin 2) H) = !![x, 0; 0, y] := by
      refine Matrix.ext fun r s => ?_
      fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_sub,           hx, hy]
    have mc (u ui x y : H) (hu : u * ui = 1) (hui : ui * u = 1) (hx : x * y = 1) (hy : y * x = 1) :
        (!![1, u * (x - 1); 0, 1] * !![1, 0; ui, 1] * !![1, u * (y - 1); 0, 1] *
          !![1, 0; -x * ui, 1] : Matrix (Fin 2) (Fin 2) H) = !![u * x * ui, 0; 0, y] := by
      have step : (!![u, 0; 0, 1] * (!![1, x - 1; 0, 1] * !![1, 0; 1, 1] *
          !![1, y - 1; 0, 1] * !![1, 0; -x, 1]) * !![ui, 0; 0, 1] : Matrix (Fin 2) (Fin 2) H) =
          !![u * x * ui, 0; 0, y] := by
        rw [m2 x y hx hy]
        refine Matrix.ext fun r s => ?_
        fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
      have conj1 (z : H) : (!![u, 0; 0, 1] * !![1, z; 0, 1] * !![ui, 0; 0, 1] :
          Matrix (Fin 2) (Fin 2) H) = !![1, u * z; 0, 1] := by
        refine Matrix.ext fun r s => ?_
        fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu]
      have conj2 (z : H) : (!![u, 0; 0, 1] * !![1, 0; z, 1] * !![ui, 0; 0, 1] :
          Matrix (Fin 2) (Fin 2) H) = !![1, 0; z * ui, 1] := by
        refine Matrix.ext fun r s => ?_
        fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu]
      have ins : (!![ui, 0; 0, 1] * !![u, 0; 0, 1] : Matrix (Fin 2) (Fin 2) H) = 1 := by
        refine Matrix.ext fun r s => ?_
        fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hui]
      have conj2_1 := conj2 1; rw [one_mul] at conj2_1
      rw [← step, ← conj1 (x - 1), ← conj2_1, ← conj1 (y - 1), ← conj2 (-x)]
      simp only [mul_assoc]
      simp only [← mul_assoc !![ui, 0; 0, 1] !![u, 0; 0, 1], ins, one_mul]
    have hqext {x y : H} (h1 : x.re = y.re) (h2 : x.imI = y.imI)
        (h3 : x.imJ = y.imJ) (h4 : x.imK = y.imK) : x = y := by ext <;> assumption
    have hmul_comp (x y : H) :
        (x * y).re = x.re * y.re - x.imI * y.imI - x.imJ * y.imJ - x.imK * y.imK ∧
        (x * y).imI = x.re * y.imI + x.imI * y.re + x.imJ * y.imK - x.imK * y.imJ ∧
        (x * y).imJ = x.re * y.imJ - x.imI * y.imK + x.imJ * y.re + x.imK * y.imI ∧
        (x * y).imK = x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re :=
      ⟨by simp, by simp, by simp, by simp⟩
    have h1_c : (1 : H).re = 1 ∧ (1 : H).imI = 0 ∧ (1 : H).imJ = 0 ∧ (1 : H).imK = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    have ha_c : a.re = 1 ∧ a.imI = 1 ∧ a.imJ = 0 ∧ a.imK = 0 := by dsimp [a]; simp [h1_c, hi]
    have hai_c : ai.re = 1/2 ∧ ai.imI = -(1/2) ∧ ai.imJ = 0 ∧ ai.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hb_c : b.re = 0 ∧ b.imI = 0 ∧ b.imJ = 1 ∧ b.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hbi_c : bi.re = 0 ∧ bi.imI = 0 ∧ bi.imJ = -1 ∧ bi.imK = 0 := by dsimp [bi]; simp [hj]
    have ha1 : a * ai = 1 := by
      rcases hmul_comp a ai with ⟨h1, h2, h3, h4⟩
      exact hqext (by simp [h1, ha_c, hai_c, h1_c]; norm_num) (by simp [h2, ha_c, hai_c, h1_c])
        (by simp [h3, ha_c, hai_c, h1_c]) (by simp [h4, ha_c, hai_c, h1_c])
    have ha2 : ai * a = 1 := by
      rcases hmul_comp ai a with ⟨h1, h2, h3, h4⟩
      exact hqext (by simp [h1, ha_c, hai_c, h1_c]; norm_num) (by simp [h2, ha_c, hai_c, h1_c])
        (by simp [h3, ha_c, hai_c, h1_c]) (by simp [h4, ha_c, hai_c, h1_c])
    have hb1 : b * bi = 1 := by
      rcases hmul_comp b bi with ⟨h1, h2, h3, h4⟩
      exact hqext (by simp [h1, hb_c, hbi_c, h1_c]) (by simp [h2, hb_c, hbi_c, h1_c])
        (by simp [h3, hb_c, hbi_c, h1_c]) (by simp [h4, hb_c, hbi_c, h1_c])
    have hb2 : bi * b = 1 := by
      rcases hmul_comp bi b with ⟨h1, h2, h3, h4⟩
      exact hqext (by simp [h1, hb_c, hbi_c, h1_c]) (by simp [h2, hb_c, hbi_c, h1_c])
        (by simp [h3, hb_c, hbi_c, h1_c]) (by simp [h4, hb_c, hbi_c, h1_c])
    have hcomm : a * b * ai * bi = hi := by
      rcases hmul_comp a b with ⟨p1, p2, p3, p4⟩
      rcases hmul_comp (a * b) ai with ⟨q1, q2, q3, q4⟩
      rcases hmul_comp (a * b * ai) bi with ⟨r1, r2, r3, r4⟩
      exact hqext (by simp [r1, q1, q2, q3, q4, p1, p2, p3, p4, ha_c, hai_c, hb_c, hbi_c, hi])
        (by simp [r2, q1, q2, q3, q4, p1, p2, p3, p4, ha_c, hai_c, hb_c, hbi_c, hi]; norm_num)
        (by simp [r3, q1, q2, q3, q4, p1, p2, p3, p4, ha_c, hai_c, hb_c, hbi_c, hi])
        (by simp [r4, q1, q2, q3, q4, p1, p2, p3, p4, ha_c, hai_c, hb_c, hbi_c, hi])
    have hfirst := mc a ai b bi ha1 ha2 hb1 hb2
    have hsecond := m2 bi b hb2 hb1
    have hassoc :
      (!![1, a * (b - 1); 0, 1] * !![1, 0; ai, 1] * !![1, a * (bi - 1); 0, 1] *
        !![1, 0; -b * ai, 1] * !![1, bi - 1; 0, 1] * !![1, 0; 1, 1] *
        !![1, b - 1; 0, 1] * !![1, 0; -bi, 1] : Matrix (Fin 2) (Fin 2) H) =
      (!![1, a * (b - 1); 0, 1] * !![1, 0; ai, 1] * !![1, a * (bi - 1); 0, 1] *
        !![1, 0; -b * ai, 1]) *
      (!![1, bi - 1; 0, 1] * !![1, 0; 1, 1] * !![1, b - 1; 0, 1] * !![1, 0; -bi, 1]) := by
      simp only [mul_assoc]
    rw [hassoc, hfirst, hsecond]
    refine Matrix.ext fun r s => ?_
    fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hcomm, hb2]

/-- Factor out `(X - C (algebraMap ℝ H r))` when `evalReal r p = 0`. -/
lemma dvd_of_evalReal_eq_zero (r : ℝ) (p : H[X]) (hp : evalReal r p = 0) :
    ∃ q : H[X], p = (X - C (algebraMap ℝ H r)) * q := by
  let c : H := algebraMap ℝ H r
  have hc_comm : ∀ a : H, c * a = a * c := fun a => Algebra.commutes r a
  have hX_pow : ∀ n : ℕ, ∃ q : H[X], (X : H[X]) ^ n - C (c ^ n) = (X - C c) * q := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q * X + C (c ^ n), ?_⟩
      calc
        (X : H[X]) ^ (n + 1) - C (c ^ (n + 1))
          = (X ^ n - C (c ^ n)) * X + (X - C c) * C (c ^ n) := by
              rw [pow_succ, pow_succ, map_mul, sub_mul, sub_mul, Polynomial.X_mul_C]
              have hcc : C c * C (c ^ n) = C (c ^ n) * C c := by
                rw [← map_mul, ← map_mul, pow_mul_comm']
              rw [hcc]
              abel
        _ = (X - C c) * (q * X + C (c ^ n)) := by
              rw [hq, mul_add, mul_assoc]
  have hdecomp : ∃ q : H[X], p - C (evalReal r p) = (X - C c) * q := by
    refine Polynomial.induction_on' p ?_ ?_
    · rintro p₁ p₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
      refine ⟨q₁ + q₂, ?_⟩
      rw [map_add, map_add, mul_add, ← hq₁, ← hq₂]
      abel
    · intro n a
      obtain ⟨q, hq⟩ := hX_pow n
      refine ⟨q * C a, ?_⟩
      have hev : evalReal r (C a * X ^ n) = a * c ^ n := by
        rw [map_mul, map_pow, evalReal_C, evalReal_X]
      have hcomm_n : c ^ n * a = a * c ^ n := Commute.pow_left (hc_comm a) n
      have hCX : (C a : H[X]) * X = X * C a := (Polynomial.X_mul_C a).symm
      have hXC : ∀ m : ℕ, (C a : H[X]) * X ^ m = X ^ m * C a := fun m => by
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, ← mul_assoc, ihk, mul_assoc, hCX, ← mul_assoc, ← pow_succ]
      rw [← C_mul_X_pow_eq_monomial, hev, ← hcomm_n, map_mul, ← mul_assoc, ← hq, sub_mul, hXC n]
  obtain ⟨q, hq⟩ := hdecomp
  rw [hp, map_zero, sub_zero] at hq
  exact ⟨q, hq⟩

/-- Simultaneous vanishing at `t = 0` and `t = 1` implies left divisibility by `X * (X - 1)`. -/
lemma dvd_X_mul_X_sub_one (p : H[X]) (h0 : evalReal 0 p = 0) (h1 : evalReal 1 p = 0) :
    ∃ q : H[X], p = (X * (X - 1)) * q := by
  obtain ⟨q₀, hq₀⟩ := dvd_of_evalReal_eq_zero 0 p h0
  simp only [map_zero, sub_zero] at hq₀
  have hq₀1 : evalReal 1 q₀ = 0 := by
    have := h1
    rw [hq₀, map_mul, evalReal_X, map_one, one_mul] at this
    exact this
  obtain ⟨q, hq⟩ := dvd_of_evalReal_eq_zero 1 q₀ hq₀1
  simp only [map_one] at hq
  exact ⟨q, by rw [hq₀, hq, mul_assoc]⟩

/-- The stabilizing polynomial data in `H[X]`: `U * Uinv = Uinv * U = 1` and
`U 0 0 = (1 - X) + C hi * X + X * (X - 1) * q₁`, `U 0 1 = X * (X - 1) * q₂`. -/
def betaE : H[X] := 1 - X + C hi * X

def alphaPoly : H[X] := X * (X - 1)

lemma exists_stabilizing_data :
    ∃ (U Uinv : Matrix (Fin 2) (Fin 2) H[X]) (q₁ q₂ : H[X]),
      U * Uinv = 1 ∧ Uinv * U = 1 ∧
      U 0 0 = betaE + alphaPoly * q₁ ∧
      U 0 1 = alphaPoly * q₂ := by
  obtain ⟨U, Uinv, h1, h2, hev0, hev1⟩ := exists_stably_free_matrix
  have hu00_0 : evalReal 0 (U 0 0 - betaE) = 0 := by
    have := congr_fun (congr_fun hev0 0) 0
    simp only [Matrix.map_apply, Matrix.one_apply_eq] at this
    simp [betaE, this, evalReal_C, evalReal_X]
  have hu00_1 : evalReal 1 (U 0 0 - betaE) = 0 := by
    have := congr_fun (congr_fun hev1 0) 0
    simp only [Matrix.map_apply, of_apply, cons_val_zero] at this
    simp [betaE, this, evalReal_C, evalReal_X]
  have hu01_0 : evalReal 0 (U 0 1) = 0 := by
    have := congr_fun (congr_fun hev0 0) 1
    simpa [Matrix.map_apply] using this
  have hu01_1 : evalReal 1 (U 0 1) = 0 := by
    have := congr_fun (congr_fun hev1 0) 1
    simpa [Matrix.map_apply] using this
  obtain ⟨q₁, hq₁⟩ := dvd_X_mul_X_sub_one (U 0 0 - betaE) hu00_0 hu00_1
  obtain ⟨q₂, hq₂⟩ := dvd_X_mul_X_sub_one (U 0 1) hu01_0 hu01_1
  exact ⟨U, Uinv, q₁, q₂, h1, h2, eq_add_of_sub_eq' hq₁, hq₂⟩

/-- Units of `H[X]` are nonzero constant quaternions. -/
lemma eq_C_of_mul_eq_one {p q : H[X]} (hpq : p * q = 1) :
    ∃ c : H, c ≠ 0 ∧ p = C c := by
  have hp0 : p ≠ 0 := left_ne_zero_of_mul_eq_one hpq
  have hq0 : q ≠ 0 := right_ne_zero_of_mul_eq_one hpq
  have hdeg : p.natDegree = 0 := by
    have h := Polynomial.natDegree_mul hp0 hq0
    rw [hpq, Polynomial.natDegree_one] at h
    omega
  refine ⟨p.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  intro hc
  exact hp0 ((Polynomial.eq_C_of_natDegree_eq_zero hdeg).trans (by simp [hc]))

/-- Core non-cancellation obstruction in `H[X]`: no `a ∈ ℝˣ`, `n₂₂ ∈ H`, `q₁ ∈ H[X]` satisfy
`alphaPoly * q₁ + C n₂₂ = algebraMap ℝ H a • betaE`. -/
lemma no_direct_cancellation (a : ℝ) (ha : a ≠ 0) (n₂₂ : H) (q₁ : H[X])
    (h : alphaPoly * q₁ + C n₂₂ = C (algebraMap ℝ H a) * betaE) : False := by
  have h0 := congr_arg (evalReal 0) h
  simp only [alphaPoly, betaE, map_add, map_mul, map_sub, map_one,
    evalReal_C, evalReal_X, map_zero, zero_mul, zero_add, sub_zero, mul_zero, add_zero,
    mul_one] at h0
  have h1 := congr_arg (evalReal 1) h
  simp only [alphaPoly, betaE, map_add, map_mul, map_sub, map_one,
    evalReal_C, evalReal_X, sub_self, mul_zero, zero_mul, zero_add, mul_one] at h1
  have heq : algebraMap ℝ H a = algebraMap ℝ H a * hi := h0.symm.trans h1
  have hmul : algebraMap ℝ H a * (1 - hi) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero]
    exact heq
  rcases mul_eq_zero.mp hmul with ha0 | hhi
  · exact ha (congr_arg QuaternionAlgebra.re ha0)
  · exact hi_ne_one (sub_eq_zero.mp hhi).symm

/-. ### Section 2: Conic coordinate algebra and quaternionic bundle over any `ℝ`-algebra -/

/-- For any commutative ring `K`, `ConicAlg K = K[u][v] / (v² + (1 + u²))`. -/
def conicModPoly (K : Type) [CommRing K] : K[X][X] :=
  X ^ 2 + C (1 + X ^ 2)

lemma conicModPoly_monic (K : Type) [CommRing K] [Nontrivial K] :
    (conicModPoly K).Monic := by
  unfold conicModPoly
  exact Polynomial.monic_X_pow_add_C _ (by norm_num)

abbrev ConicAlg (K : Type) [CommRing K] : Type :=
  AdjoinRoot (conicModPoly K)

def conicU (K : Type) [CommRing K] : ConicAlg K :=
  AdjoinRoot.of (conicModPoly K) X

def conicV (K : Type) [CommRing K] : ConicAlg K :=
  AdjoinRoot.root (conicModPoly K)

def conicC (K : Type) [CommRing K] : K →+* ConicAlg K :=
  (AdjoinRoot.of (conicModPoly K)).comp Polynomial.C

lemma conic_rel (K : Type) [CommRing K] :
    1 + (conicU K) ^ 2 + (conicV K) ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (conicModPoly K)
  have h1 : eval₂ (AdjoinRoot.of (conicModPoly K)) (conicV K) (conicModPoly K) =
      (conicV K) ^ 2 + (1 + (conicU K) ^ 2) := by
    conv_lhs => arg 3; rw [conicModPoly]
    rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow]; rfl
  exact (add_comm _ _).trans (h1.symm.trans h)

/-- The overlap algebra `ConicOv K = K[u, u⁻¹][v] / (v² + (1 + u²))`. -/
def conicOvModPoly (K : Type) [CommRing K] : (LaurentPolynomial K)[X] :=
  X ^ 2 + C (1 + (LaurentPolynomial.T 1) ^ 2)

lemma conicOvModPoly_monic (K : Type) [CommRing K] [Nontrivial K] :
    (conicOvModPoly K).Monic := by
  unfold conicOvModPoly
  exact Polynomial.monic_X_pow_add_C _ (by norm_num)

abbrev ConicOv (K : Type) [CommRing K] : Type :=
  AdjoinRoot (conicOvModPoly K)

def ovU (K : Type) [CommRing K] : ConicOv K :=
  AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T 1)

def ovUInv (K : Type) [CommRing K] : ConicOv K :=
  AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T (-1))

def ovV (K : Type) [CommRing K] : ConicOv K :=
  AdjoinRoot.root (conicOvModPoly K)

lemma ovU_mul_inv (K : Type) [CommRing K] : ovU K * ovUInv K = 1 := by
  rw [ovU, ovUInv, ← map_mul, ← LaurentPolynomial.T_add]
  simp [LaurentPolynomial.T_zero]

lemma ovUInv_mul (K : Type) [CommRing K] : ovUInv K * ovU K = 1 := by
  rw [mul_comm, ovU_mul_inv]

lemma ov_rel (K : Type) [CommRing K] :
    1 + (ovU K) ^ 2 + (ovV K) ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (conicOvModPoly K)
  have h1 : eval₂ (AdjoinRoot.of (conicOvModPoly K)) (ovV K) (conicOvModPoly K) =
      (ovV K) ^ 2 + (1 + (ovU K) ^ 2) := by
    conv_lhs => arg 3; rw [conicOvModPoly]
    rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow]; rfl
  exact (add_comm _ _).trans (h1.symm.trans h)

/-- Chart-0 inclusion `ConicAlg K →+* ConicOv K`: `u ↦ u`, `v ↦ v`. -/
def embedConic₀ (K : Type) [CommRing K] : ConicAlg K →+* ConicOv K :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (conicOvModPoly K)).comp Polynomial.toLaurent)
    (ovV K)
    (by
      rw [conicModPoly, eval₂_add, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_add, map_one,
        map_pow, Polynomial.toLaurent_X, map_add, map_one, map_pow]
      change (ovV K) ^ 2 + (1 + (ovU K) ^ 2) = 0
      linear_combination ov_rel K)

/-- Ring homomorphism `K[X] →+* LaurentPolynomial K` sending `X ↦ T (-1)`. -/
def polyToInvLaurent (K : Type) [CommRing K] : K[X] →+* LaurentPolynomial K :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

lemma polyToInvLaurent_C {K : Type} [CommRing K] (a : K) :
    polyToInvLaurent K (C a) = LaurentPolynomial.C a := by
  simp [polyToInvLaurent]

lemma polyToInvLaurent_X {K : Type} [CommRing K] :
    polyToInvLaurent K X = LaurentPolynomial.T (-1) := by
  simp [polyToInvLaurent]

/-- Chart-1 inclusion `ConicAlg K →+* ConicOv K`: `u' ↦ u⁻¹`, `v' ↦ v * u⁻¹`. -/
def embedConic₁ (K : Type) [CommRing K] : ConicAlg K →+* ConicOv K :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (conicOvModPoly K)).comp (polyToInvLaurent K))
    (ovV K * ovUInv K)
    (by
      have hrel : (ovV K) ^ 2 = -1 - (ovU K) ^ 2 := by linear_combination ov_rel K
      have h : (ovV K * ovUInv K) ^ 2 + (1 + (ovUInv K) ^ 2) = 0 := by
        calc
          (ovV K * ovUInv K) ^ 2 + (1 + (ovUInv K) ^ 2)
            = (ovV K) ^ 2 * (ovUInv K) ^ 2 + 1 + (ovUInv K) ^ 2 := by ring
          _ = (-1 - (ovU K) ^ 2) * (ovUInv K) ^ 2 + 1 + (ovUInv K) ^ 2 := by rw [hrel]
          _ = 1 - (ovU K * ovUInv K) ^ 2 := by ring
          _ = 0 := by rw [ovU_mul_inv]; ring
      rw [conicModPoly, eval₂_add, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_add, map_one,
        map_pow, polyToInvLaurent_X, map_add, map_one, map_pow]
      exact h)

/-- Unique decomposition `x = of p + of q * root` in `ConicAlg K` and `ConicOv K`. -/
lemma conicAlg_decomp {K : Type} [CommRing K] (x : ConicAlg K) :
    ∃ p q : K[X], x = AdjoinRoot.of (conicModPoly K) p +
      AdjoinRoot.of (conicModPoly K) q * conicV K := by
  by_cases hK : Nontrivial K
  · let hpb := AdjoinRoot.powerBasis' (conicModPoly_monic K)
    have hdim : hpb.dim = 2 := by
      rw [AdjoinRoot.powerBasis'_dim, conicModPoly, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
    let c := hpb.basis.repr x
    refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, ?_⟩
    conv_lhs => rw [← hpb.basis.sum_repr x]
    have huniv : (Finset.univ : Finset (Fin hpb.dim)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
      omega
    rw [huniv, Finset.sum_pair (by simp), hpb.basis_eq_pow, hpb.basis_eq_pow]
    simp [hpb, c, conicV, Algebra.smul_def]
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    have : Subsingleton (ConicAlg K) := Module.subsingleton K _
    exact ⟨0, 0, Subsingleton.elim _ _⟩

lemma conicOv_eq_iff {K : Type} [CommRing K] (p₁ q₁ p₂ q₂ : LaurentPolynomial K) :
    AdjoinRoot.of (conicOvModPoly K) p₁ + AdjoinRoot.of (conicOvModPoly K) q₁ * ovV K =
    AdjoinRoot.of (conicOvModPoly K) p₂ + AdjoinRoot.of (conicOvModPoly K) q₂ * ovV K ↔
    p₁ = p₂ ∧ q₁ = q₂ := by
  constructor
  · intro h
    by_cases hK : Nontrivial K
    · let hpb := AdjoinRoot.powerBasis' (conicOvModPoly_monic K)
      have hdim : hpb.dim = 2 := by
        rw [AdjoinRoot.powerBasis'_dim, conicOvModPoly, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
      have hlin := Fintype.linearIndependent_iff.mp hpb.basis.linearIndependent
      have h0 := hlin (fun i : Fin hpb.dim => if i.1 = 0 then p₁ - p₂ else q₁ - q₂) (by
        have huniv : (Finset.univ : Finset (Fin hpb.dim)) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext ⟨i, hi⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
            true_iff]
          omega
        rw [huniv, Finset.sum_pair (by simp), hpb.basis_eq_pow, hpb.basis_eq_pow]
        simp only [pow_zero, pow_one, ↓reduceIte, one_ne_zero, Algebra.smul_def]
        have halg (r : LaurentPolynomial K) :
            algebraMap (LaurentPolynomial K) (ConicOv K) r = AdjoinRoot.of (conicOvModPoly K) r :=
          rfl
        rw [halg, halg, map_sub, map_sub]
        have hpb_gen : hpb.gen = ovV K := AdjoinRoot.powerBasis'_gen _
        rw [hpb_gen]
        linear_combination h)
      have hp := h0 ⟨0, by omega⟩
      have hq := h0 ⟨1, by omega⟩
      simp only [↓reduceIte, one_ne_zero, sub_eq_zero] at hp hq
      exact ⟨hp, hq⟩
    · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Coefficient extraction `(LaurentPolynomial K) →+ K` at exponent `n : ℤ`. -/
def lcoeff {K : Type} [CommRing K] (n : ℤ) (f : LaurentPolynomial K) : K :=
  f.coeff n

lemma lcoeff_zero {K : Type} [CommRing K] (n : ℤ) :
    lcoeff n (0 : LaurentPolynomial K) = 0 := rfl

lemma lcoeff_add {K : Type} [CommRing K] (n : ℤ) (f g : LaurentPolynomial K) :
    lcoeff n (f + g) = lcoeff n f + lcoeff n g := rfl

lemma lcoeff_sub {K : Type} [CommRing K] (n : ℤ) (f g : LaurentPolynomial K) :
    lcoeff n (f - g) = lcoeff n f - lcoeff n g := rfl

lemma lcoeff_neg {K : Type} [CommRing K] (n : ℤ) (f : LaurentPolynomial K) :
    lcoeff n (-f) = -lcoeff n f := rfl

lemma lcoeff_C {K : Type} [CommRing K] (a : K) (n : ℤ) :
    lcoeff n (LaurentPolynomial.C a) = if n = 0 then a else 0 :=
  LaurentPolynomial.C_apply a n

lemma lcoeff_C_mul_T {K : Type} [CommRing K] (a : K) (d n : ℤ) :
    lcoeff n (LaurentPolynomial.C a * LaurentPolynomial.T d) = if n = d then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, lcoeff]
  change (Finsupp.single d a) n = _
  rw [Finsupp.single_apply]
  congr 1
  exact propext eq_comm

lemma toLaurent_coeff_neg {K : Type} [CommRing K] (p : K[X]) {n : ℤ} (hn : n < 0) :
    lcoeff n (Polynomial.toLaurent p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, lcoeff_add, h₁, h₂, add_zero]
  | monomial k a =>
    rw [Polynomial.toLaurent_C_mul_T, lcoeff_C_mul_T]
    split_ifs with h
    · exfalso; omega
    · rfl

lemma toLaurent_coeff_nat {K : Type} [CommRing K] (p : K[X]) (k : ℕ) :
    lcoeff (k : ℤ) (Polynomial.toLaurent p) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, lcoeff_add, coeff_add, h₁, h₂]
  | monomial m a =>
    rw [Polynomial.toLaurent_C_mul_T, lcoeff_C_mul_T, Polynomial.coeff_monomial]
    congr 1
    exact propext ⟨fun h => Int.ofNat.inj h.symm, fun h => congr_arg Nat.cast h.symm⟩

lemma polyToInvLaurent_coeff_pos {K : Type} [CommRing K] (p : K[X]) {n : ℤ} (hn : 0 < n) :
    lcoeff n (polyToInvLaurent K p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, lcoeff_add, h₁, h₂, add_zero]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, polyToInvLaurent_C, polyToInvLaurent_X,
      LaurentPolynomial.T_pow, lcoeff_C_mul_T]
    split_ifs with h
    · exfalso; omega
    · rfl

lemma polyToInvLaurent_coeff_neg_nat {K : Type} [CommRing K] (p : K[X]) (m : ℕ) :
    lcoeff (-(m : ℤ)) (polyToInvLaurent K p) = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, lcoeff_add, coeff_add, h₁, h₂]
  | monomial k a =>
    have hTpow : ∀ j : ℕ, (LaurentPolynomial.T (-1) : LaurentPolynomial K) ^ j =
        LaurentPolynomial.T (-(j : ℤ)) := fun j => by
      induction j with
      | zero => simp [LaurentPolynomial.T_zero]
      | succ j ih =>
        rw [pow_succ, ih, ← LaurentPolynomial.T_add]
        exact congr_arg LaurentPolynomial.T (by push_cast; ring)
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      polyToInvLaurent_C, polyToInvLaurent_X, hTpow, lcoeff_C_mul_T,
      C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩

lemma coeff_mul_T {K : Type} [CommRing K] (f : LaurentPolynomial K) (d n : ℤ) :
    lcoeff n (f * LaurentPolynomial.T d) = lcoeff (n - d) f := by
  refine LaurentPolynomial.induction_on' f ?_ ?_
  · intro p q hp hq
    rw [add_mul, lcoeff_add, lcoeff_add, hp, hq]
  · intro m a
    rw [LaurentPolynomial.mul_T_assoc, lcoeff_C_mul_T, lcoeff_C_mul_T]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩

lemma embedConic₀_injective (K : Type) [CommRing K] :
    Function.Injective (embedConic₀ K) := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨p, q, rfl⟩ := conicAlg_decomp x
  simp only [RingHom.mem_ker, embedConic₀, map_add, map_mul, AdjoinRoot.lift_of,
    RingHom.coe_comp, Function.comp_apply] at hx
  have hx' :
      AdjoinRoot.of (conicOvModPoly K) (Polynomial.toLaurent p) +
        AdjoinRoot.of (conicOvModPoly K) (Polynomial.toLaurent q) * ovV K =
      AdjoinRoot.of (conicOvModPoly K) 0 + AdjoinRoot.of (conicOvModPoly K) 0 * ovV K := by
    simpa [conicV] using hx
  rw [conicOv_eq_iff] at hx'
  have hp : p = 0 := by
    ext k; rw [← toLaurent_coeff_nat, hx'.1, lcoeff_zero, coeff_zero]
  have hq : q = 0 := by
    ext k; rw [← toLaurent_coeff_nat, hx'.2, lcoeff_zero, coeff_zero]
  simp [hp, hq]

/-- Global functions on the conic `C_K`: `R₀ ∩ R₁ = K`. -/
lemma conic_global_sections {K : Type} [CommRing K] (f g : ConicAlg K)
    (h : embedConic₀ K f = embedConic₁ K g) :
    ∃ c : K, f = conicC K c := by
  obtain ⟨p, q, rfl⟩ := conicAlg_decomp f
  obtain ⟨P, Q, rfl⟩ := conicAlg_decomp g
  simp only [embedConic₀, embedConic₁, conicV, map_add, map_mul, AdjoinRoot.lift_of,
    AdjoinRoot.lift_root, RingHom.coe_comp, Function.comp_apply, ovUInv] at h
  have hmul : AdjoinRoot.of (conicOvModPoly K) (polyToInvLaurent K Q) *
      (ovV K * AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T (-1))) =
      AdjoinRoot.of (conicOvModPoly K) (polyToInvLaurent K Q * LaurentPolynomial.T (-1)) *
        ovV K := by
    rw [map_mul]; ring
  rw [hmul, conicOv_eq_iff] at h
  refine ⟨p.coeff 0, ?_⟩
  have hp : p = Polynomial.C (p.coeff 0) := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_C_succ, ← toLaurent_coeff_nat, h.1]
      exact polyToInvLaurent_coeff_pos P (Int.natCast_pos.mpr (Nat.succ_pos k))
  have hq : q = 0 := by
    ext k
    simp only [← toLaurent_coeff_nat, h.2, coeff_mul_T]
    exact polyToInvLaurent_coeff_pos Q (by omega)
  rw [hp, hq, map_zero, zero_mul, add_zero, Polynomial.coeff_C_zero]; rfl

/-- Transition matrix `g = [[1, 0], [-v, -u]]` of the quaternionic bundle `S^v` on `C_K`. -/
def gConic (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) (ConicOv K) :=
  !![1, 0; -ovV K, -ovU K]

def gConicInv (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) (ConicOv K) :=
  !![1, 0; -ovV K * ovUInv K, -ovUInv K]

lemma gConic_mul_inv (K : Type) [CommRing K] : gConic K * gConicInv K = 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [gConic, gConicInv, Matrix.mul_apply, Fin.sum_univ_two]
  · calc
      -ovV K + ovU K * (ovV K * ovUInv K)
        = -ovV K + ovV K * (ovU K * ovUInv K) := by ring
      _ = 0 := by rw [ovU_mul_inv]; ring
  · exact ovU_mul_inv K

lemma gConicInv_mul (K : Type) [CommRing K] : gConicInv K * gConic K = 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [gConic, gConicInv, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · exact ovUInv_mul K

/-- Vanishing `H⁰(C_K, S^v) = 0`: any glued section `g * w₀ = w₁` vanishes identically. -/
lemma conic_Sv_h0_zero {K : Type} [CommRing K] (w₀ w₁ : Fin 2 → ConicAlg K)
    (h : (gConic K).mulVec (fun i => embedConic₀ K (w₀ i)) =
      fun i => embedConic₁ K (w₁ i)) :
    w₀ = 0 := by
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  simp only [gConic, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one, one_mul, zero_mul, add_zero, neg_mul] at h0 h1
  obtain ⟨c, hc⟩ := conic_global_sections (w₀ 0) (w₁ 0) h0
  obtain ⟨p₂, q₂, hw₂⟩ := conicAlg_decomp (w₀ 1)
  obtain ⟨P, Q, hW₁⟩ := conicAlg_decomp (w₁ 1)
  rw [hc, hw₂, hW₁] at h1
  have hlhs : -(ovV K * embedConic₀ K (conicC K c)) +
      -(ovU K * embedConic₀ K (AdjoinRoot.of (conicModPoly K) p₂ +
        AdjoinRoot.of (conicModPoly K) q₂ * conicV K)) =
      AdjoinRoot.of (conicOvModPoly K) (-(Polynomial.toLaurent p₂ * LaurentPolynomial.T 1)) +
      AdjoinRoot.of (conicOvModPoly K)
        (-(LaurentPolynomial.C c + Polynomial.toLaurent q₂ * LaurentPolynomial.T 1)) * ovV K := by
    simp only [embedConic₀, conicC, map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_root,
      RingHom.coe_comp, Function.comp_apply,
      Polynomial.toLaurent_C, conicV, ovU, map_neg]
    ring
  have hrhs : embedConic₁ K (AdjoinRoot.of (conicModPoly K) P +
      AdjoinRoot.of (conicModPoly K) Q * conicV K) =
      AdjoinRoot.of (conicOvModPoly K) (polyToInvLaurent K P) +
      AdjoinRoot.of (conicOvModPoly K) (polyToInvLaurent K Q * LaurentPolynomial.T (-1)) *
        ovV K := by
    simp only [embedConic₁, conicV, ovUInv, map_add, map_mul, AdjoinRoot.lift_of,
      AdjoinRoot.lift_root, RingHom.coe_comp, Function.comp_apply]
    ring
  rw [hlhs, hrhs, conicOv_eq_iff] at h1
  have hp₂ : p₂ = 0 := by
    ext k
    have hk := congr_arg (lcoeff ((k : ℤ) + 1)) h1.1
    rw [lcoeff_neg, coeff_mul_T, add_sub_cancel_right, toLaurent_coeff_nat,
      polyToInvLaurent_coeff_pos P (by omega), neg_eq_zero] at hk
    exact hk
  have hc0 : c = 0 := by
    have h0c := congr_arg (lcoeff 0) h1.2
    rw [lcoeff_neg, lcoeff_add, lcoeff_C, if_pos rfl, coeff_mul_T,
      toLaurent_coeff_neg q₂ (by omega), add_zero, coeff_mul_T,
      polyToInvLaurent_coeff_pos Q (by omega), neg_eq_zero] at h0c
    exact h0c
  have hq₂ : q₂ = 0 := by
    ext k
    have hk := congr_arg (lcoeff ((k : ℤ) + 1)) h1.2
    rw [lcoeff_neg, lcoeff_add, hc0, map_zero, lcoeff_zero, zero_add, coeff_mul_T,
      add_sub_cancel_right, toLaurent_coeff_nat, coeff_mul_T,
      polyToInvLaurent_coeff_pos Q (by omega), neg_eq_zero] at hk
    exact hk
  ext i
  fin_cases i
  · simp [hc, hc0]
  · simp [hw₂, hp₂, hq₂]

/-- Extract each real polynomial component (`re`, `imI`, `imJ`, `imK`) of `p : H[X]`. -/
def qComp (proj : H →+ ℝ) : H[X] →+ ℝ[X] where
  toFun p := ∑ n ∈ p.support, Polynomial.monomial n (proj (p.coeff n))
  map_zero' := by simp
  map_add' p q := by
    have hc (x : H[X]) (k : ℕ) :
        (∑ n ∈ x.support, Polynomial.monomial n (proj (x.coeff n))).coeff k = proj (x.coeff k) := by
      simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq]
      by_cases h : x.coeff k = 0 <;> simp [h]
    ext k
    rw [coeff_add, hc, hc, hc, coeff_add, map_add]

lemma qComp_coeff (proj : H →+ ℝ) (p : H[X]) (n : ℕ) :
    (qComp proj p).coeff n = proj (p.coeff n) := by
  simp only [qComp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, finsetSum_coeff, coeff_monomial,
    Finset.sum_ite_eq', mem_support_iff, ne_eq]
  by_cases h : p.coeff n = 0 <;> simp [h]

def qRe : H[X] →+ ℝ[X] := qComp ⟨⟨QuaternionAlgebra.re, QuaternionAlgebra.re_zero⟩, fun _ _ => rfl⟩
def qImI : H[X] →+ ℝ[X] := qComp ⟨⟨QuaternionAlgebra.imI, QuaternionAlgebra.imI_zero⟩, fun _ _ => rfl⟩
def qImJ : H[X] →+ ℝ[X] := qComp ⟨⟨QuaternionAlgebra.imJ, QuaternionAlgebra.imJ_zero⟩, fun _ _ => rfl⟩
def qImK : H[X] →+ ℝ[X] := qComp ⟨⟨QuaternionAlgebra.imK, QuaternionAlgebra.imK_zero⟩, fun _ _ => rfl⟩

lemma qRe_coeff (p : H[X]) (n : ℕ) : (qRe p).coeff n = (p.coeff n).re := qComp_coeff _ p n
lemma qImI_coeff (p : H[X]) (n : ℕ) : (qImI p).coeff n = (p.coeff n).imI := qComp_coeff _ p n
lemma qImJ_coeff (p : H[X]) (n : ℕ) : (qImJ p).coeff n = (p.coeff n).imJ := qComp_coeff _ p n
lemma qImK_coeff (p : H[X]) (n : ℕ) : (qImK p).coeff n = (p.coeff n).imK := qComp_coeff _ p n

def qMk (a0 a1 a2 a3 : ℝ[X]) : H[X] :=
  (∑ n ∈ a0.support, Polynomial.monomial n (⟨a0.coeff n, 0, 0, 0⟩ : H)) +
  (∑ n ∈ a1.support, Polynomial.monomial n (⟨0, a1.coeff n, 0, 0⟩ : H)) +
  (∑ n ∈ a2.support, Polynomial.monomial n (⟨0, 0, a2.coeff n, 0⟩ : H)) +
  (∑ n ∈ a3.support, Polynomial.monomial n (⟨0, 0, 0, a3.coeff n⟩ : H))

lemma qMk_comp (a0 a1 a2 a3 : ℝ[X]) :
    qRe (qMk a0 a1 a2 a3) = a0 ∧ qImI (qMk a0 a1 a2 a3) = a1 ∧
    qImJ (qMk a0 a1 a2 a3) = a2 ∧ qImK (qMk a0 a1 a2 a3) = a3 := by
  have hsum (p : ℝ[X]) (mkH : ℝ → H) (hm0 : mkH 0 = 0) (n : ℕ) :
      (∑ k ∈ p.support, Polynomial.monomial k (mkH (p.coeff k))).coeff n = mkH (p.coeff n) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq]
    by_cases h : p.coeff n = 0 <;> simp [h, hm0]
  have hc (n : ℕ) : (qMk a0 a1 a2 a3).coeff n =
      ⟨a0.coeff n, a1.coeff n, a2.coeff n, a3.coeff n⟩ := by
    let s0 : H[X] := ∑ k ∈ a0.support, Polynomial.monomial k (⟨a0.coeff k, 0, 0, 0⟩ : H)
    let s1 : H[X] := ∑ k ∈ a1.support, Polynomial.monomial k (⟨0, a1.coeff k, 0, 0⟩ : H)
    let s2 : H[X] := ∑ k ∈ a2.support, Polynomial.monomial k (⟨0, 0, a2.coeff k, 0⟩ : H)
    let s3 : H[X] := ∑ k ∈ a3.support, Polynomial.monomial k (⟨0, 0, 0, a3.coeff k⟩ : H)
    have hadd : (s0 + s1 + s2 + s3).coeff n = s0.coeff n + s1.coeff n + s2.coeff n + s3.coeff n := by
      simp only [Polynomial.coeff_add]
    refine hadd.trans ?_
    have h0 : s0.coeff n = (⟨a0.coeff n, 0, 0, 0⟩ : H) := hsum a0 (fun r => ⟨r, 0, 0, 0⟩) rfl n
    have h1 : s1.coeff n = (⟨0, a1.coeff n, 0, 0⟩ : H) := hsum a1 (fun r => ⟨0, r, 0, 0⟩) rfl n
    have h2 : s2.coeff n = (⟨0, 0, a2.coeff n, 0⟩ : H) := hsum a2 (fun r => ⟨0, 0, r, 0⟩) rfl n
    have h3 : s3.coeff n = (⟨0, 0, 0, a3.coeff n⟩ : H) := hsum a3 (fun r => ⟨0, 0, 0, r⟩) rfl n
    rw [h0, h1, h2, h3]
    have hadd4 (w x y z : ℝ) :
        (({ re := w, imI := 0, imJ := 0, imK := 0 } : H) +
         { re := 0, imI := x, imJ := 0, imK := 0 } +
         { re := 0, imI := 0, imJ := y, imK := 0 } +
         { re := 0, imI := 0, imJ := 0, imK := z }) =
        { re := w, imI := x, imJ := y, imK := z } := by
      ext <;> simp
    exact hadd4 _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext n <;>
    simp [qRe_coeff, qImI_coeff, qImJ_coeff, qImK_coeff, hc]

lemma qpoly_ext {p q : H[X]}
    (h0 : qRe p = qRe q) (h1 : qImI p = qImI q)
    (h2 : qImJ p = qImJ q) (h3 : qImK p = qImK q) : p = q := by
  ext n
  · simpa [qRe_coeff] using congr_arg (fun r => r.coeff n) h0
  · simpa [qImI_coeff] using congr_arg (fun r => r.coeff n) h1
  · simpa [qImJ_coeff] using congr_arg (fun r => r.coeff n) h2
  · simpa [qImK_coeff] using congr_arg (fun r => r.coeff n) h3

/-- Realization of `H[X]` as `2 × 2` matrices on chart `U₀` and chart `U₁` of `C × 𝔸¹`. -/
def quatMat₀ (q : H[X]) : Matrix (Fin 2) (Fin 2) (ConicAlg ℝ[X]) :=
  let w0 := conicC ℝ[X] (qRe q)
  let w1 := conicC ℝ[X] (qImI q)
  let w2 := conicC ℝ[X] (qImJ q)
  let w3 := conicC ℝ[X] (qImK q)
  let u := conicU ℝ[X]
  let v := conicV ℝ[X]
  !![w0 + w2 * u - w1 * v, -w3 - w1 * u - w2 * v;
     w3 - w1 * u - w2 * v,  w0 - w2 * u + w1 * v]

def quatMat₁ (q : H[X]) : Matrix (Fin 2) (Fin 2) (ConicAlg ℝ[X]) :=
  let w0 := conicC ℝ[X] (qRe q)
  let w1 := conicC ℝ[X] (qImI q)
  let w2 := conicC ℝ[X] (qImJ q)
  let w3 := conicC ℝ[X] (qImK q)
  let up := conicU ℝ[X]
  let vp := conicV ℝ[X]
  !![w0 - w2 * up + w3 * vp,  w1 + w3 * up + w2 * vp;
    -w1 + w3 * up + w2 * vp,  w0 + w2 * up - w3 * vp]

def quatMat (a : Bool) (q : H[X]) : Matrix (Fin 2) (Fin 2) (ConicAlg ℝ[X]) :=
  if a then quatMat₁ q else quatMat₀ q

def quatRow (a : Bool) (q : H[X]) : Fin 2 → ConicAlg ℝ[X] :=
  fun j => quatMat a q 0 j

lemma qcomp_add (p q : H[X]) :
    qRe (p + q) = qRe p + qRe q ∧ qImI (p + q) = qImI p + qImI q ∧
    qImJ (p + q) = qImJ p + qImJ q ∧ qImK (p + q) = qImK p + qImK q :=
  ⟨map_add qRe p q, map_add qImI p q, map_add qImJ p q, map_add qImK p q⟩

lemma qcomp_mul (p q : H[X]) :
    qRe (p * q) = qRe p * qRe q - qImI p * qImI q - qImJ p * qImJ q - qImK p * qImK q ∧
    qImI (p * q) = qRe p * qImI q + qImI p * qRe q + qImJ p * qImK q - qImK p * qImJ q ∧
    qImJ (p * q) = qRe p * qImJ q - qImI p * qImK q + qImJ p * qRe q + qImK p * qImI q ∧
    qImK (p * q) = qRe p * qImK q + qImI p * qImJ q - qImJ p * qImI q + qImK p * qRe q := by
  have hre (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → H) : (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re :=
    map_sum (AddMonoidHom.mk' QuaternionAlgebra.re fun _ _ => rfl) f s
  have himI (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → H) : (∑ x ∈ s, f x).imI = ∑ x ∈ s, (f x).imI :=
    map_sum (AddMonoidHom.mk' QuaternionAlgebra.imI fun _ _ => rfl) f s
  have himJ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → H) : (∑ x ∈ s, f x).imJ = ∑ x ∈ s, (f x).imJ :=
    map_sum (AddMonoidHom.mk' QuaternionAlgebra.imJ fun _ _ => rfl) f s
  have himK (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → H) : (∑ x ∈ s, f x).imK = ∑ x ∈ s, (f x).imK :=
    map_sum (AddMonoidHom.mk' QuaternionAlgebra.imK fun _ _ => rfl) f s
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext n <;>
    simp only [qRe_coeff, qImI_coeff, qImJ_coeff, qImK_coeff,
      coeff_sub, coeff_add, coeff_mul, hre, himI, himJ, himK,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
    refine Finset.sum_congr rfl (fun _ _ => by simp)

/-- `quatMat a : H[X] →+* Matrix (Fin 2) (Fin 2) (ConicAlg ℝ[X])` is a ring homomorphism. -/
def quatMatHom (a : Bool) : H[X] →+* Matrix (Fin 2) (Fin 2) (ConicAlg ℝ[X]) where
  toFun := quatMat a
  map_one' := by
    have h1 : qRe 1 = 1 ∧ qImI 1 = 0 ∧ qImJ 1 = 0 ∧ qImK 1 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext n <;> rcases n with _ | n <;>
        simp only [qRe_coeff, qImI_coeff, qImJ_coeff, qImK_coeff, coeff_one, coeff_zero,
          ↓reduceIte, Nat.add_one_ne_zero] <;> rfl
    cases a <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [quatMat, quatMat₀, quatMat₁, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
  map_zero' := by
    cases a <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [quatMat, quatMat₀, quatMat₁]
  map_add' p q := by
    cases a <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [quatMat, quatMat₀, quatMat₁] <;> ring
  map_mul' p q := by
    obtain ⟨h0, h1, h2, h3⟩ := qcomp_mul p q
    have hr := conic_rel ℝ[X]
    cases a <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [quatMat, quatMat₀, quatMat₁, h0, h1, h2, h3, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -(conicC ℝ[X] (qImI p) * conicC ℝ[X] (qImI q) +
        conicC ℝ[X] (qImJ p) * conicC ℝ[X] (qImJ q)) * hr
    · linear_combination (-conicC ℝ[X] (qImI p) * conicC ℝ[X] (qImJ q) +
        conicC ℝ[X] (qImJ p) * conicC ℝ[X] (qImI q)) * hr
    · linear_combination (conicC ℝ[X] (qImI p) * conicC ℝ[X] (qImJ q) -
        conicC ℝ[X] (qImJ p) * conicC ℝ[X] (qImI q)) * hr
    · linear_combination -(conicC ℝ[X] (qImI p) * conicC ℝ[X] (qImI q) +
        conicC ℝ[X] (qImJ p) * conicC ℝ[X] (qImJ q)) * hr
    · linear_combination -(conicC ℝ[X] (qImJ p) * conicC ℝ[X] (qImJ q) +
        conicC ℝ[X] (qImK p) * conicC ℝ[X] (qImK q)) * hr
    · linear_combination (conicC ℝ[X] (qImJ p) * conicC ℝ[X] (qImK q) -
        conicC ℝ[X] (qImK p) * conicC ℝ[X] (qImJ q)) * hr
    · linear_combination (conicC ℝ[X] (qImK p) * conicC ℝ[X] (qImJ q) -
        conicC ℝ[X] (qImJ p) * conicC ℝ[X] (qImK q)) * hr
    · linear_combination -(conicC ℝ[X] (qImJ p) * conicC ℝ[X] (qImJ q) +
        conicC ℝ[X] (qImK p) * conicC ℝ[X] (qImK q)) * hr

lemma quatMat_glues (q : H[X]) :
    gConic ℝ[X] * (quatMat₀ q).map (embedConic₀ ℝ[X]) =
    (quatMat₁ q).map (embedConic₁ ℝ[X]) * gConic ℝ[X] := by
  have hC (r : ℝ[X]) : embedConic₁ ℝ[X] (conicC ℝ[X] r) = embedConic₀ ℝ[X] (conicC ℝ[X] r) := by
    simp [embedConic₀, embedConic₁, conicC, polyToInvLaurent, Polynomial.toLaurent_C]
  have hu0 : embedConic₀ ℝ[X] (conicU ℝ[X]) = ovU ℝ[X] := by
    simp [embedConic₀, conicU, ovU, Polynomial.toLaurent_X]
  have hv0 : embedConic₀ ℝ[X] (conicV ℝ[X]) = ovV ℝ[X] := by
    simp [embedConic₀, conicV]
  have hu1 : embedConic₁ ℝ[X] (conicU ℝ[X]) = ovUInv ℝ[X] := by
    simp [embedConic₁, conicU, ovUInv, polyToInvLaurent]
  have hv1 : embedConic₁ ℝ[X] (conicV ℝ[X]) = ovV ℝ[X] * ovUInv ℝ[X] := by
    simp [embedConic₁, conicV]
  have hinv := ovU_mul_inv ℝ[X]
  have hr := ov_rel ℝ[X]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [gConic, quatMat₀, quatMat₁, Matrix.mul_apply, Fin.sum_univ_two,
      hC, hu0, hv0, hu1, hv1]
  · linear_combination embedConic₀ ℝ[X] (conicC ℝ[X] (qImJ q)) * ovUInv ℝ[X] * hr -
      embedConic₀ ℝ[X] (conicC ℝ[X] (qImJ q)) * ovU ℝ[X] * hinv
  · linear_combination (embedConic₀ ℝ[X] (conicC ℝ[X] (qImK q)) +
      embedConic₀ ℝ[X] (conicC ℝ[X] (qImJ q)) * ovV ℝ[X]) * hinv
  · linear_combination embedConic₀ ℝ[X] (conicC ℝ[X] (qImI q)) * hr -
      embedConic₀ ℝ[X] (conicC ℝ[X] (qImK q)) * ovUInv ℝ[X] * hr +
      embedConic₀ ℝ[X] (conicC ℝ[X] (qImK q)) * ovU ℝ[X] * hinv
  · linear_combination embedConic₀ ℝ[X] (conicC ℝ[X] (qImJ q)) * hr +
      (embedConic₀ ℝ[X] (conicC ℝ[X] (qImJ q)) -
        embedConic₀ ℝ[X] (conicC ℝ[X] (qImK q)) * ovV ℝ[X]) * hinv

lemma quatRow_glues (q : H[X]) (j : Fin 2) :
    (∑ k : Fin 2, embedConic₁ ℝ[X] (quatRow true q k) * gConic ℝ[X] k j) =
    embedConic₀ ℝ[X] (quatRow false q j) := by
  have h := congr_fun (congr_fun (quatMat_glues q) 0) j
  simp only [gConic, quatRow, quatMat, Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.map_apply, of_apply, cons_val_zero, cons_val_one,
    one_mul, zero_mul, add_zero] at h ⊢
  exact h.symm

lemma quatRow_mul_quatMat (a : Bool) (p q : H[X]) (j : Fin 2) :
    (∑ k : Fin 2, quatRow a p k * quatMat a q k j) = quatRow a (p * q) j := by
  have h := congr_fun (congr_fun ((quatMatHom a).map_mul p q) 0) j
  simpa [quatMatHom, quatRow, Matrix.mul_apply] using h.symm

lemma quatRow_injective : Function.Injective (quatRow false) := by
  intro p q h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  simp only [quatRow, quatMat, Bool.false_eq_true, ↓reduceIte, quatMat₀, of_apply,
    cons_val_zero, cons_val_one] at h0 h1
  have extract (a0 a1 a2 : ℝ[X])
      (ha : conicC ℝ[X] a0 + conicC ℝ[X] a1 * conicU ℝ[X] + conicC ℝ[X] a2 * conicV ℝ[X] = 0) :
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
    have himg := congr_arg (embedConic₀ ℝ[X]) ha
    simp only [embedConic₀, conicC, conicU, conicV, map_add, map_mul, map_zero,
      AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingHom.coe_comp, Function.comp_apply, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X] at himg
    rw [← map_mul, ← map_add] at himg
    have hz : (0 : ConicOv ℝ[X]) =
        AdjoinRoot.of (conicOvModPoly ℝ[X]) 0 + AdjoinRoot.of (conicOvModPoly ℝ[X]) 0 * ovV ℝ[X] :=
      by simp
    rw [hz, conicOv_eq_iff] at himg
    have ha0 := congr_arg (lcoeff 0) himg.1
    have ha1 := congr_arg (lcoeff 1) himg.1
    have ha2 := congr_arg (lcoeff 0) himg.2
    rw [lcoeff_add, lcoeff_C, coeff_mul_T, lcoeff_C, lcoeff_zero] at ha0 ha1
    rw [lcoeff_C, lcoeff_zero] at ha2
    refine ⟨?_, ?_, by simpa using ha2⟩
    · simpa using ha0
    · simpa using ha1
  obtain ⟨hre, hj', hi'⟩ := extract (qRe p - qRe q) (qImJ p - qImJ q) (-(qImI p - qImI q)) (by
    simp only [map_sub, map_neg]; linear_combination h0)
  obtain ⟨hk', _, _⟩ := extract (-(qImK p - qImK q)) (-(qImI p - qImI q)) (-(qImJ p - qImJ q)) (by
    simp only [map_sub, map_neg]; linear_combination h1)
  exact qpoly_ext (sub_eq_zero.mp hre) (sub_eq_zero.mp (neg_eq_zero.mp hi'))
    (sub_eq_zero.mp hj') (sub_eq_zero.mp (neg_eq_zero.mp hk'))

lemma quatMat₀_injective : Function.Injective quatMat₀ := by
  intro p q h
  exact quatRow_injective (funext fun j => congr_fun (congr_fun h 0) j)

lemma embedConic₁_injective (K : Type) [CommRing K] :
    Function.Injective (embedConic₁ K) := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨P, Q, rfl⟩ := conicAlg_decomp x
  have h1 : embedConic₁ K (AdjoinRoot.of (conicModPoly K) P +
      AdjoinRoot.of (conicModPoly K) Q * conicV K) =
      AdjoinRoot.of (conicOvModPoly K) (polyToInvLaurent K P) +
      AdjoinRoot.of (conicOvModPoly K)
        (polyToInvLaurent K Q * LaurentPolynomial.T (-1)) * ovV K := by
    simp only [embedConic₁, conicV, ovUInv, map_add, map_mul, AdjoinRoot.lift_of,
      AdjoinRoot.lift_root, RingHom.coe_comp, Function.comp_apply]
    ring
  have hx' : AdjoinRoot.of (conicOvModPoly K) (polyToInvLaurent K P) +
      AdjoinRoot.of (conicOvModPoly K)
        (polyToInvLaurent K Q * LaurentPolynomial.T (-1)) * ovV K =
      AdjoinRoot.of (conicOvModPoly K) 0 + AdjoinRoot.of (conicOvModPoly K) 0 * ovV K := by
    rw [← h1]
    simpa using hx
  rw [conicOv_eq_iff] at hx'
  have hP : P = 0 := by
    ext m
    rw [← polyToInvLaurent_coeff_neg_nat P m, hx'.1, lcoeff_zero, coeff_zero]
  have hQ : Q = 0 := by
    ext m
    have hm := congr_arg (lcoeff (-(m : ℤ) - 1)) hx'.2
    rw [coeff_mul_T, show -(m : ℤ) - 1 - -1 = -(m : ℤ) by omega,
      polyToInvLaurent_coeff_neg_nat Q m, lcoeff_zero] at hm
    simpa using hm
  simp [hP, hQ]

lemma conic_Sv_end_zero_of_row0 (D₀ D₁ : Matrix (Fin 2) (Fin 2) (ConicAlg ℝ[X]))
    (hD00 : D₀ 0 0 = 0) (hD01 : D₀ 0 1 = 0)
    (hD_glue : gConic ℝ[X] * D₀.map (embedConic₀ ℝ[X]) =
      D₁.map (embedConic₁ ℝ[X]) * gConic ℝ[X]) :
    D₀ = 0 ∧ D₁ = 0 := by
  let K := ℝ[X]
  have hD11_eq : embedConic₀ K (D₀ 1 1) = embedConic₁ K (D₁ 1 1) := by
    have h11 := congr_fun (congr_fun hD_glue 1) 1
    simp only [gConic, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, of_apply,
      cons_val_zero, cons_val_one, Fin.isValue, hD01, map_zero, mul_zero, zero_add] at h11
    calc
      embedConic₀ K (D₀ 1 1)
        = (-ovUInv K) * (-ovU K * embedConic₀ K (D₀ 1 1)) := by
            rw [← mul_assoc, neg_mul_neg, ovUInv_mul, one_mul]
      _ = (-ovUInv K) * (embedConic₁ K (D₁ 1 1) * -ovU K) := by rw [h11]
      _ = embedConic₁ K (D₁ 1 1) * (ovU K * ovUInv K) := by ring
      _ = embedConic₁ K (D₁ 1 1) := by rw [ovU_mul_inv, mul_one]
  obtain ⟨c11, hc11⟩ := conic_global_sections (D₀ 1 1) (D₁ 1 1) hD11_eq
  have hc11_1 : embedConic₁ K (D₁ 1 1) = embedConic₀ K (conicC K c11) := by
    rw [← hD11_eq, hc11]
  have hcol0 : (gConic K).mulVec (fun i => embedConic₀ K (![-conicC K c11, D₀ 1 0] i)) =
      fun i => embedConic₁ K (![-conicC K c11, D₁ 1 0] i) := by
    ext i
    fin_cases i
    · simp [gConic, mulVec, dotProduct, Fin.sum_univ_two, embedConic₀, embedConic₁,
        conicC, polyToInvLaurent_C, Polynomial.toLaurent_C]
    · have h10 := congr_fun (congr_fun hD_glue 1) 0
      change (gConic K * D₀.map (embedConic₀ K)) 1 0 =
        (D₁.map (embedConic₁ K) * gConic K) 1 0 at h10
      simp only [gConic, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, of_apply,
        cons_val_zero, cons_val_one, Fin.isValue, hD00, map_zero, mul_zero, zero_add, mul_one,
        hc11_1] at h10
      have hg1 : (gConic K).mulVec (fun j => embedConic₀ K (![-conicC K c11, D₀ 1 0] j)) 1 =
          -ovV K * (-embedConic₀ K (conicC K c11)) + (-ovU K) * embedConic₀ K (D₀ 1 0) := by
        simp [gConic, mulVec, dotProduct, Fin.sum_univ_two, map_neg]
      change (gConic K).mulVec (fun j => embedConic₀ K (![-conicC K c11, D₀ 1 0] j)) 1 =
        embedConic₁ K (D₁ 1 0)
      rw [hg1]; linear_combination h10
  have hw0 := conic_Sv_h0_zero ![-conicC K c11, D₀ 1 0] ![-conicC K c11, D₁ 1 0] hcol0
  have hD10 : D₀ 1 0 = 0 := by simpa using congr_fun hw0 1
  have hD11 : D₀ 1 1 = 0 := hc11.trans (neg_eq_zero.mp (by simpa using congr_fun hw0 0))
  have hD0 : D₀ = 0 := by ext r s; fin_cases r <;> fin_cases s <;> assumption
  refine ⟨hD0, ?_⟩
  have hD1_zero : D₁.map (embedConic₁ K) = 0 := by
    have hDg : gConic K * D₀.map (embedConic₀ K) = D₁.map (embedConic₁ K) * gConic K := hD_glue
    have : D₀.map (embedConic₀ K) = 0 := by ext r s; simp [hD0]
    rw [this, mul_zero] at hDg
    have hmul := congr_arg (· * gConicInv K) hDg.symm
    simpa only [mul_assoc, gConic_mul_inv, mul_one, zero_mul] using hmul
  ext r s
  exact embedConic₁_injective K (by simpa using congr_fun (congr_fun hD1_zero r) s)

/-- Complete computation `End_{C × 𝔸¹}(S^v) = H[X]`: every pair of `2 × 2` matrices `M₀, M₁`
over `ConicAlg ℝ[X]` satisfying `g * M₀ = M₁ * g` equals `(quatMat₀ q, quatMat₁ q)` for a unique
`q : H[X]`. -/
lemma conic_Sv_end_eq_quatMat (M₀ M₁ : Matrix (Fin 2) (Fin 2) (ConicAlg ℝ[X]))
    (h : gConic ℝ[X] * M₀.map (embedConic₀ ℝ[X]) =
      M₁.map (embedConic₁ ℝ[X]) * gConic ℝ[X]) :
    ∃ q : H[X], M₀ = quatMat₀ q ∧ M₁ = quatMat₁ q := by
  let K := ℝ[X]
  have hconj : gConic K * M₀.map (embedConic₀ K) * gConicInv K = M₁.map (embedConic₁ K) := by
    rw [h, mul_assoc, gConic_mul_inv, mul_one]
  obtain ⟨pa, qa, ha⟩ := conicAlg_decomp (K := K) (M₀ 0 0)
  obtain ⟨pb, qb, hb⟩ := conicAlg_decomp (K := K) (M₀ 0 1)
  have inR1 (r s : Fin 2) :
      ∃ P Q : K[X], (gConic K * M₀.map (embedConic₀ K) * gConicInv K) r s =
        AdjoinRoot.of (conicOvModPoly K) (polyToInvLaurent K P) +
        AdjoinRoot.of (conicOvModPoly K) (polyToInvLaurent K Q * LaurentPolynomial.T (-1)) * ovV K := by
    rw [hconj]
    obtain ⟨P, Q, hPQ⟩ := conicAlg_decomp (K := K) (M₁ r s)
    refine ⟨P, Q, ?_⟩
    simp only [Matrix.map_apply, hPQ, embedConic₁, conicV, ovUInv, map_add, map_mul,
      AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingHom.coe_comp, Function.comp_apply]
    ring
  have emb0 (p q : K[X]) :
      embedConic₀ K (AdjoinRoot.of (conicModPoly K) p +
        AdjoinRoot.of (conicModPoly K) q * conicV K) =
      AdjoinRoot.of (conicOvModPoly K) (Polynomial.toLaurent p) +
      AdjoinRoot.of (conicOvModPoly K) (Polynomial.toLaurent q) * ovV K := by
    simp only [embedConic₀, conicV, map_add, map_mul, AdjoinRoot.lift_of,
      AdjoinRoot.lift_root, RingHom.coe_comp, Function.comp_apply]
  have hrel : (ovV K) ^ 2 = AdjoinRoot.of (conicOvModPoly K) (-(1 + LaurentPolynomial.T 2)) := by
    have hT2 : (LaurentPolynomial.T 1 : LaurentPolynomial K) ^ 2 = LaurentPolynomial.T 2 := by
      rw [sq, ← LaurentPolynomial.T_add]; exact congr_arg LaurentPolynomial.T (by norm_num)
    rw [map_neg, map_add, map_one, ← hT2, map_pow]
    change (ovV K) ^ 2 = -(1 + (ovU K) ^ 2)
    linear_combination ov_rel K
  let T : ℤ → LaurentPolynomial K := LaurentPolynomial.T
  have hT_add (m n : ℤ) : T m * T n = T (m + n) := (LaurentPolynomial.T_add m n).symm
  -- Step 1: Entry (0, 1) gives `b = b0 + b1 * u + b2 * v`.
  obtain ⟨P01, Q01, h01⟩ := inR1 0 1
  have e01 : (gConic K * M₀.map (embedConic₀ K) * gConicInv K) 0 1 =
      AdjoinRoot.of (conicOvModPoly K) (-(Polynomial.toLaurent pb * LaurentPolynomial.T (-1))) +
      AdjoinRoot.of (conicOvModPoly K) (-(Polynomial.toLaurent qb * LaurentPolynomial.T (-1))) * ovV K := by
    have hstep : (gConic K * M₀.map (embedConic₀ K) * gConicInv K) 0 1 =
        embedConic₀ K (M₀ 0 1) * (-ovUInv K) := by
      simp [gConic, gConicInv, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
    rw [hstep, hb, emb0, ovUInv]
    simp only [map_neg, map_mul]
    ring
  rw [e01, conicOv_eq_iff] at h01
  let b0 : K := pb.coeff 0
  let b1 : K := pb.coeff 1
  let b2 : K := qb.coeff 0
  have hpb : pb = Polynomial.C b0 + Polynomial.C b1 * X := by
    apply Polynomial.ext; intro k
    rcases k with _ | _ | k
    · simp [b0]
    · simp [b1]
    · simp only [coeff_add, coeff_C_succ, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero,
        zero_add]
      have hk := congr_arg (lcoeff ((k : ℤ) + 1)) h01.1
      rw [lcoeff_neg, coeff_mul_T, show (k : ℤ) + 1 - -1 = ((k + 1 + 1 : ℕ) : ℤ) by omega,
        toLaurent_coeff_nat, polyToInvLaurent_coeff_pos P01 (by show (0 : ℤ) < _; omega), neg_eq_zero] at hk
      exact (hk : pb.coeff (k + 1 + 1) = 0)
  have hqb : qb = Polynomial.C b2 := by
    apply Polynomial.ext; intro k
    rcases k with _ | k
    · simp [b2]
    · simp only [coeff_C_succ]
      have hk := congr_arg (lcoeff (k : ℤ)) h01.2
      rw [lcoeff_neg, coeff_mul_T, show (k : ℤ) - -1 = ((k + 1 : ℕ) : ℤ) by omega,
        toLaurent_coeff_nat, coeff_mul_T,
        polyToInvLaurent_coeff_pos Q01 (by show (0 : ℤ) < _; omega), neg_eq_zero] at hk
      exact (hk : qb.coeff (k + 1) = 0)
  have hLb : Polynomial.toLaurent pb = LaurentPolynomial.C b0 + LaurentPolynomial.C b1 * LaurentPolynomial.T 1 := by
    simp [ hpb, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
  have hLqb : Polynomial.toLaurent qb = LaurentPolynomial.C b2 := by
    simp [ hqb, Polynomial.toLaurent_C]
  -- Step 2: Entry (0, 0) gives `a = a0 - b2 * u + b1 * v`.
  obtain ⟨P00, Q00, h00⟩ := inR1 0 0
  have e00 : (gConic K * M₀.map (embedConic₀ K) * gConicInv K) 0 0 =
      AdjoinRoot.of (conicOvModPoly K)
        (Polynomial.toLaurent pa + LaurentPolynomial.C b2 * LaurentPolynomial.T (-1) + LaurentPolynomial.C b2 * LaurentPolynomial.T 1) +
      AdjoinRoot.of (conicOvModPoly K)
        (Polynomial.toLaurent qa - LaurentPolynomial.C b0 * LaurentPolynomial.T (-1) - LaurentPolynomial.C b1) * ovV K := by
    have hstep : (gConic K * M₀.map (embedConic₀ K) * gConicInv K) 0 0 =
        embedConic₀ K (M₀ 0 0) + embedConic₀ K (M₀ 0 1) * (-(ovV K * ovUInv K)) := by
      simp [gConic, gConicInv, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
    rw [hstep, ha, hb, emb0, emb0, hLb, hLqb, ovUInv]
    have hcalc :
      (AdjoinRoot.of (conicOvModPoly K) (Polynomial.toLaurent pa) +
        AdjoinRoot.of (conicOvModPoly K) (Polynomial.toLaurent qa) * ovV K) +
      (AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.C b0 + LaurentPolynomial.C b1 * LaurentPolynomial.T 1) +
        AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.C b2) * ovV K) *
      (-(ovV K * AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T (-1)))) =
      AdjoinRoot.of (conicOvModPoly K) (Polynomial.toLaurent pa) -
        AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.C b2) *
          AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T (-1)) * (ovV K) ^ 2 +
      (AdjoinRoot.of (conicOvModPoly K) (Polynomial.toLaurent qa) -
        AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.C b0 + LaurentPolynomial.C b1 * LaurentPolynomial.T 1) *
          AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T (-1))) * ovV K := by ring
    rw [hcalc, hrel]
    simp only [map_add, map_sub, map_neg, map_one, map_mul]
    have h1m1 : (LaurentPolynomial.T 1 : LaurentPolynomial K) * LaurentPolynomial.T (-1) = 1 := by rw [hT_add]; simp [T, LaurentPolynomial.T_zero]
    have hm12 : (LaurentPolynomial.T (-1) : LaurentPolynomial K) * LaurentPolynomial.T 2 = LaurentPolynomial.T 1 := by rw [hT_add]; congr 1
    have hof1 : AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T 1) *
        AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T (-1)) = 1 := by rw [← map_mul, h1m1, map_one]
    have hof2 : AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T (-1)) *
        AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T 2) = AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.T 1) := by
      rw [← map_mul, hm12]
    linear_combination -AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.C b1) *
      ovV K * hof1 + AdjoinRoot.of (conicOvModPoly K) (LaurentPolynomial.C b2) * hof2
  rw [e00, conicOv_eq_iff] at h00
  let a0 : K := pa.coeff 0
  have hpa : pa = Polynomial.C a0 - Polynomial.C b2 * X := by
    apply Polynomial.ext; intro k
    rcases k with _ | _ | k
    · simp [a0]
    · simp only [show (0 : ℕ) + 1 = 1 from rfl, coeff_sub, coeff_C_succ, coeff_C_mul,
        coeff_X_one, mul_one, zero_sub]
      have hk := congr_arg (lcoeff 1) h00.1
      rw [lcoeff_add, lcoeff_add, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, toLaurent_coeff_nat,
        lcoeff_C_mul_T, if_neg (by omega), add_zero, lcoeff_C_mul_T, if_pos rfl,
        polyToInvLaurent_coeff_pos P00 (by omega)] at hk
      exact eq_neg_of_add_eq_zero_left hk
    · simp only [coeff_sub, coeff_C_succ, coeff_C_mul, coeff_X,
        show ¬(1 = k + 1 + 1) by omega, ↓reduceIte, mul_zero, sub_zero]
      have hk := congr_arg (lcoeff ((k + 1 + 1 : ℕ) : ℤ)) h00.1
      rw [lcoeff_add, lcoeff_add, toLaurent_coeff_nat,
        lcoeff_C_mul_T, if_neg (by omega), add_zero, lcoeff_C_mul_T, if_neg (by omega), add_zero,
        polyToInvLaurent_coeff_pos P00 (by show (0 : ℤ) < _; omega)] at hk
      exact hk
  have hqa : qa = Polynomial.C b1 := by
    apply Polynomial.ext; intro k
    rcases k with _ | k
    · have hk := congr_arg (lcoeff 0) h00.2
      rw [lcoeff_sub, lcoeff_sub, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, toLaurent_coeff_nat,
        coeff_mul_T, lcoeff_C, if_neg (by omega), sub_zero, lcoeff_C, if_pos (by omega), coeff_mul_T,
        polyToInvLaurent_coeff_pos Q00 (by show (0 : ℤ) < _; omega)] at hk
      simpa only [coeff_C_zero] using (sub_eq_zero.mp hk : qa.coeff 0 = b1)
    · have hk := congr_arg (lcoeff ((k + 1 : ℕ) : ℤ)) h00.2
      rw [lcoeff_sub, lcoeff_sub, toLaurent_coeff_nat, coeff_mul_T, lcoeff_C,
        if_neg (by omega), lcoeff_C, if_neg (by omega), sub_zero, sub_zero, coeff_mul_T,
        polyToInvLaurent_coeff_pos Q00 (by show (0 : ℤ) < _; omega)] at hk
      simpa only [coeff_C_succ] using hk
  -- Step 3: Build the candidate quaternion polynomial `q` from `(a0, -b1, -b2, -b0)` and
  -- subtract `quatMat q`. Then the first row of `M₀ - quatMat₀ q` IS ZERO.
  let q : H[X] := qMk a0 (-b1) (-b2) (-b0)
  have hq_comp : qRe q = a0 ∧ qImI q = -b1 ∧ qImJ q = -b2 ∧ qImK q = -b0 :=
    qMk_comp a0 (-b1) (-b2) (-b0)
  let D₀ := M₀ - quatMat₀ q
  let D₁ := M₁ - quatMat₁ q
  have hD00 : D₀ 0 0 = 0 := by
    simp only [D₀, Matrix.sub_apply, quatMat₀, of_apply, cons_val_zero,
      hq_comp.1, hq_comp.2.1, hq_comp.2.2.1, ha, hpa, hqa, conicC, conicU,
      map_sub, map_neg, map_mul, RingHom.coe_comp, Function.comp_apply]
    ring
  have hD01 : D₀ 0 1 = 0 := by
    simp only [D₀, Matrix.sub_apply, quatMat₀, of_apply, cons_val_zero, cons_val_one,
      hq_comp.2.1, hq_comp.2.2.1, hq_comp.2.2.2, hb, hpb, hqb, conicC, conicU,
      map_add, map_neg, map_mul, RingHom.coe_comp, Function.comp_apply]
    ring
  have hD_glue : gConic K * D₀.map (embedConic₀ K) = D₁.map (embedConic₁ K) * gConic K := by
    have hmap0 : D₀.map (embedConic₀ K) =
        M₀.map (embedConic₀ K) - (quatMat₀ q).map (embedConic₀ K) := by
      ext r s; simp [D₀]
    have hmap1 : D₁.map (embedConic₁ K) =
        M₁.map (embedConic₁ K) - (quatMat₁ q).map (embedConic₁ K) := by
      ext r s; simp [D₁]
    rw [hmap0, hmap1, mul_sub, sub_mul, h, quatMat_glues]
  obtain ⟨hD0, hD1⟩ := conic_Sv_end_zero_of_row0 D₀ D₁ hD00 hD01 hD_glue
  exact ⟨q, sub_eq_zero.mp hD0, sub_eq_zero.mp hD1⟩

/-. ### Section 3: Four-chart algebra of `E`, `F`, `G` on `(C × ℙ¹) × 𝔸¹` -/

/-- Each of the 4 charts `W (a, b)` has coordinate ring `(ConicAlg ℝ[t])[s_b]`. -/
abbrev ChartAlg : Type := (ConicAlg ℝ[X])[X]

/-- The `ℙ¹`-overlap ring on conic chart `a`: `LaurentPolynomial (ConicAlg ℝ[t])`. -/
abbrev POvAlg : Type := LaurentPolynomial (ConicAlg ℝ[X])

/-- The `C`-overlap ring on `ℙ¹`-chart `b`: `(ConicOv ℝ[t])[s_b]`. -/
abbrev COvAlg : Type := (ConicOv ℝ[X])[X]

/-- The quadruple-overlap ring: `LaurentPolynomial (ConicOv ℝ[t])`. -/
abbrev FullOvAlg : Type := LaurentPolynomial (ConicOv ℝ[X])

def chartToPOv (b : Bool) : ChartAlg →+* POvAlg :=
  if b then polyToInvLaurent (ConicAlg ℝ[X]) else Polynomial.toLaurent

def chartToCOv (a : Bool) : ChartAlg →+* COvAlg :=
  Polynomial.mapRingHom (if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X])

def chartToFull (i : Bool × Bool) : ChartAlg →+* FullOvAlg :=
  (if i.2 then polyToInvLaurent (ConicOv ℝ[X]) else Polynomial.toLaurent).comp
    (chartToCOv i.1)

def pOvToFull (a : Bool) : POvAlg →+* FullOvAlg :=
  let φ : ConicAlg ℝ[X] →+* ConicOv ℝ[X] := if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X]
  AddMonoidAlgebra.liftNCRingHom (LaurentPolynomial.C.comp φ)
    (MonoidHom.mk (OneHom.mk (fun n : Multiplicative ℤ => (LaurentPolynomial.T n.toAdd : FullOvAlg))
      LaurentPolynomial.T_zero) (fun m n => LaurentPolynomial.T_add m.toAdd n.toAdd))
    (fun _ _ => Commute.all _ _)

lemma pOvToFull_C (a : Bool) (x : ConicAlg ℝ[X]) :
    pOvToFull a (LaurentPolynomial.C x) =
    LaurentPolynomial.C ((if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X]) x) := by
  rw [pOvToFull, ← LaurentPolynomial.single_eq_C]
  exact (AddMonoidAlgebra.liftNC_single _ _ (0 : ℤ) x).trans (by simp [LaurentPolynomial.T_zero])

lemma pOvToFull_T (a : Bool) (n : ℤ) :
    pOvToFull a (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  rw [pOvToFull, LaurentPolynomial.T]
  exact (AddMonoidAlgebra.liftNC_single _ _ n (1 : ConicAlg ℝ[X])).trans (by simp)

def cOvToFull (b : Bool) : COvAlg →+* FullOvAlg :=
  if b then polyToInvLaurent (ConicOv ℝ[X]) else Polynomial.toLaurent

lemma pOvToFull_comp_chartToPOv (a b : Bool) :
    (pOvToFull a).comp (chartToPOv b) = chartToFull (a, b) := by
  apply Polynomial.ringHom_ext
  · intro x
    cases a <;> cases b <;>
      simp only [RingHom.comp_apply, chartToPOv, chartToFull, chartToCOv,
        Bool.false_eq_true, ↓reduceIte, Polynomial.toLaurent_C, polyToInvLaurent_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C, pOvToFull_C]
  · cases a <;> cases b <;>
      simp only [RingHom.comp_apply, chartToPOv, chartToFull, chartToCOv,
        Bool.false_eq_true, ↓reduceIte, Polynomial.toLaurent_X, polyToInvLaurent_X,
        Polynomial.coe_mapRingHom, Polynomial.map_X, pOvToFull_T]

lemma cOvToFull_comp_chartToCOv (a b : Bool) :
    (cOvToFull b).comp (chartToCOv a) = chartToFull (a, b) := rfl

/-- `5 × 5` transition matrix along `ℙ¹` (`b : false → true`) on conic chart `a`, for an
extension `0 → A_Y → V → B_Y ⊕ D_Y → 0` with class `(alpha, beta) ∈ H[X]²`.
Indices: `0` for `A_Y` (rk 1), `1, 2` for `B_Y` (rk 2), `3, 4` for `D_Y` (rk 2). -/
lemma vec5_2 {α : Type*} (a0 a1 a2 a3 a4 : α) : ![a0, a1, a2, a3, a4] 2 = a2 := rfl
lemma vec5_3 {α : Type*} (a0 a1 a2 a3 a4 : α) : ![a0, a1, a2, a3, a4] 3 = a3 := rfl
lemma vec5_4 {α : Type*} (a0 a1 a2 a3 a4 : α) : ![a0, a1, a2, a3, a4] 4 = a4 := rfl

def transP5 (a : Bool) (alpha beta : H[X]) : Matrix (Fin 5) (Fin 5) POvAlg :=
  let rA := quatRow a alpha
  let rB := quatRow a beta
  let Tm1 : POvAlg := LaurentPolynomial.T (-1)
  let Tm2 : POvAlg := LaurentPolynomial.T (-2)
  let Tm3 : POvAlg := LaurentPolynomial.T (-3)
  let c : ConicAlg ℝ[X] →+* POvAlg := LaurentPolynomial.C
  !![1, c (rA 0) * Tm2, c (rA 1) * Tm2, c (rB 0) * Tm1, c (rB 1) * Tm1;
     0, Tm3,            0,              0,              0;
     0, 0,              Tm3,            0,              0;
     0, 0,              0,              Tm2,            0;
     0, 0,              0,              0,              Tm2]

def transP5Inv (a : Bool) (alpha beta : H[X]) : Matrix (Fin 5) (Fin 5) POvAlg :=
  let rA := quatRow a alpha
  let rB := quatRow a beta
  let T1 : POvAlg := LaurentPolynomial.T 1
  let T2 : POvAlg := LaurentPolynomial.T 2
  let T3 : POvAlg := LaurentPolynomial.T 3
  let c : ConicAlg ℝ[X] →+* POvAlg := LaurentPolynomial.C
  !![1, -(c (rA 0) * T1), -(c (rA 1) * T1), -(c (rB 0) * T1), -(c (rB 1) * T1);
     0, T3,               0,                0,                0;
     0, 0,                T3,               0,                0;
     0, 0,                0,                T2,               0;
     0, 0,                0,                0,                T2]

lemma transP5_mul_inv (a : Bool) (alpha beta : H[X]) :
    transP5 a alpha beta * transP5Inv a alpha beta = 1 := by
  have hT (m n : ℤ) : (LaurentPolynomial.T m : POvAlg) * LaurentPolynomial.T n =
      LaurentPolynomial.T (m + n) := (LaurentPolynomial.T_add m n).symm
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [transP5, transP5Inv, Matrix.mul_apply, Fin.sum_univ_succ, mul_assoc, hT]

lemma transP5Inv_mul (a : Bool) (alpha beta : H[X]) :
    transP5Inv a alpha beta * transP5 a alpha beta = 1 := by
  have hT (m n : ℤ) : (LaurentPolynomial.T m : POvAlg) * LaurentPolynomial.T n =
      LaurentPolynomial.T (m + n) := (LaurentPolynomial.T_add m n).symm
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [transP5, transP5Inv, Matrix.mul_apply, Fin.sum_univ_succ, mul_assoc, hT]

/-- `5 × 5` transition matrix along `C` (`a : false → true`) on `ℙ¹`-chart `b`. -/
def transC5 : Matrix (Fin 5) (Fin 5) COvAlg :=
  let g := (gConic ℝ[X]).map Polynomial.C
  !![1, 0,     0,     0,     0;
     0, g 0 0, g 0 1, 0,     0;
     0, g 1 0, g 1 1, 0,     0;
     0, 0,     0,     g 0 0, g 0 1;
     0, 0,     0,     g 1 0, g 1 1]

def transC5Inv : Matrix (Fin 5) (Fin 5) COvAlg :=
  let g := (gConicInv ℝ[X]).map Polynomial.C
  !![1, 0,     0,     0,     0;
     0, g 0 0, g 0 1, 0,     0;
     0, g 1 0, g 1 1, 0,     0;
     0, 0,     0,     g 0 0, g 0 1;
     0, 0,     0,     g 1 0, g 1 1]

lemma transC5_mul_inv : transC5 * transC5Inv = 1 := by
  have hg := gConic_mul_inv ℝ[X]
  have entry (i j : Fin 2) :
      gConic ℝ[X] i 0 * gConicInv ℝ[X] 0 j + gConic ℝ[X] i 1 * gConicInv ℝ[X] 1 j =
      (1 : Matrix (Fin 2) (Fin 2) (ConicOv ℝ[X])) i j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hg i) j
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [transC5, transC5Inv, Matrix.mul_apply, Fin.sum_univ_succ, ← map_mul, ← map_add, entry]

lemma transC5Inv_mul : transC5Inv * transC5 = 1 := by
  have hg := gConicInv_mul ℝ[X]
  have entry (i j : Fin 2) :
      gConicInv ℝ[X] i 0 * gConic ℝ[X] 0 j + gConicInv ℝ[X] i 1 * gConic ℝ[X] 1 j =
      (1 : Matrix (Fin 2) (Fin 2) (ConicOv ℝ[X])) i j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hg i) j
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [transC5, transC5Inv, Matrix.mul_apply, Fin.sum_univ_succ, ← map_mul, ← map_add, entry]

/-- Quadruple-overlap commutation: `transP5 true * transC5 = transC5 * transP5 false`. -/
lemma trans5_comm (alpha beta : H[X]) :
    (transP5 true alpha beta).map (pOvToFull true) * transC5.map (cOvToFull false) =
    transC5.map (cOvToFull true) * (transP5 false alpha beta).map (pOvToFull false) := by
  have hC (b : Bool) (x : ConicOv ℝ[X]) :
      cOvToFull b (Polynomial.C x) = LaurentPolynomial.C x := by
    cases b <;> simp only [cOvToFull, Bool.false_eq_true, ↓reduceIte,
      polyToInvLaurent_C, Polynomial.toLaurent_C]
  have hpC (a : Bool) (x : ConicAlg ℝ[X]) :
      pOvToFull a (LaurentPolynomial.C x) =
      LaurentPolynomial.C ((if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X]) x) :=
    pOvToFull_C a x
  have hpT (a : Bool) (n : ℤ) :
      pOvToFull a (LaurentPolynomial.T n) = LaurentPolynomial.T n :=
    pOvToFull_T a n
  have hrow (q : H[X]) (j : Fin 2) (n : ℤ) :
      LaurentPolynomial.C (embedConic₁ ℝ[X] (quatRow true q 0)) * LaurentPolynomial.T n *
        LaurentPolynomial.C (gConic ℝ[X] 0 j) +
      LaurentPolynomial.C (embedConic₁ ℝ[X] (quatRow true q 1)) * LaurentPolynomial.T n *
        LaurentPolynomial.C (gConic ℝ[X] 1 j) =
      LaurentPolynomial.C (embedConic₀ ℝ[X] (quatRow false q j)) * LaurentPolynomial.T n := by
    have hq := quatRow_glues q j
    simp only [Fin.sum_univ_two] at hq
    calc
      _ = (LaurentPolynomial.C (embedConic₁ ℝ[X] (quatRow true q 0) * gConic ℝ[X] 0 j +
            embedConic₁ ℝ[X] (quatRow true q 1) * gConic ℝ[X] 1 j)) * LaurentPolynomial.T n := by
          simp only [map_add, map_mul]; ring
      _ = _ := by rw [hq]
  have hcommT (x : ConicOv ℝ[X]) (n : ℤ) :
      LaurentPolynomial.T n * LaurentPolynomial.C x =
      LaurentPolynomial.C x * LaurentPolynomial.T n := mul_comm _ _
  have hrow0 (s : Fin 5) :
      ((transP5 true alpha beta).map (pOvToFull true) * transC5.map (cOvToFull false)) 0 s =
      (transC5.map (cOvToFull true) * (transP5 false alpha beta).map (pOvToFull false)) 0 s := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_five]
    fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.map_apply, transP5, transC5,
        Fin.isValue, of_apply, cons_val_zero, cons_val_one, vec5_2, vec5_3, vec5_4, map_zero,
        map_one, map_mul, hC, hpC, hpT, Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero,
        one_mul, mul_one, add_zero, zero_add]
    · exact hrow alpha 0 (-2)
    · exact hrow alpha 1 (-2)
    · exact hrow beta 0 (-1)
    · exact hrow beta 1 (-1)
  refine Matrix.ext fun r s => ?_
  fin_cases r
  · exact hrow0 s
  all_goals
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_five]
    fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.map_apply, transP5, transC5,
        Fin.isValue, of_apply, cons_val_zero, cons_val_one, vec5_2, vec5_3, vec5_4, map_zero,
        map_one, hC, hpT, zero_mul, mul_zero, mul_one, add_zero, zero_add] <;>
      first | rfl | exact hcommT _ _

/-- Algebraic non-isomorphism `E ≇ G` on the 4-chart cover. -/
theorem no_5x5_isomorphism
    (Phi Psi : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg)
    (hinv : ∀ i, Phi i * Psi i = 1 ∧ Psi i * Phi i = 1)
    (hC : ∀ b : Bool,
      transC5 * (Phi (false, b)).map (chartToCOv false) =
      (Phi (true, b)).map (chartToCOv true) * transC5)
    (hC_inv : ∀ b : Bool,
      transC5 * (Psi (false, b)).map (chartToCOv false) =
      (Psi (true, b)).map (chartToCOv true) * transC5)
    (hP : ∀ a : Bool,
      transP5 a alphaPoly 1 * (Phi (a, false)).map (chartToPOv false) =
      (Phi (a, true)).map (chartToPOv true) * transP5 a alphaPoly betaE)
    (hP_inv : ∀ a : Bool,
      transP5 a alphaPoly betaE * (Psi (a, false)).map (chartToPOv false) =
      (Psi (a, true)).map (chartToPOv true) * transP5 a alphaPoly 1) :
    False := by
  -- Helper 1: `H⁰(C, S^v) = 0` at every `s`-degree forces rows `{1,2,3,4}` of col `0` to be 0.
  have col0_vanish (M : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg)
      (hMC : ∀ b, transC5 * (M (false, b)).map (chartToCOv false) =
        (M (true, b)).map (chartToCOv true) * transC5)
      (b : Bool) (offset : Fin 2) :
      let r0 : Fin 5 := if offset = 0 then 1 else 3
      let r1 : Fin 5 := if offset = 0 then 2 else 4
      M (false, b) r0 0 = 0 ∧ M (false, b) r1 0 = 0 := by
    intro r0 r1
    have hcoeff (m : ℕ) :
        (fun i : Fin 2 => (M (false, b) (if i = 0 then r0 else r1) 0).coeff m) = 0 := by
      apply conic_Sv_h0_zero _
        (fun i : Fin 2 => (M (true, b) (if i = 0 then r0 else r1) 0).coeff m)
      ext i
      have hrow := congr_arg (fun p => p.coeff m)
        (congr_fun (congr_fun (hMC b) (if i = 0 then r0 else r1)) 0)
      fin_cases offset <;> fin_cases i <;>
        simpa [r0, r1, transC5, chartToCOv, Matrix.mul_apply, Fin.sum_univ_succ,
          mulVec, dotProduct, Fin.sum_univ_two, Polynomial.coeff_C_mul] using hrow
    refine ⟨?_, ?_⟩ <;> ext m
    · simpa using congr_fun (hcoeff m) 0
    · simpa using congr_fun (hcoeff m) 1
  have hPhi_col0 (b : Bool) :
      Phi (false, b) 1 0 = 0 ∧ Phi (false, b) 2 0 = 0 ∧
      Phi (false, b) 3 0 = 0 ∧ Phi (false, b) 4 0 = 0 :=
    ⟨(col0_vanish Phi hC b 0).1, (col0_vanish Phi hC b 0).2,
     (col0_vanish Phi hC b 1).1, (col0_vanish Phi hC b 1).2⟩
  have hPsi_col0 (b : Bool) :
      Psi (false, b) 1 0 = 0 ∧ Psi (false, b) 2 0 = 0 ∧
      Psi (false, b) 3 0 = 0 ∧ Psi (false, b) 4 0 = 0 :=
    ⟨(col0_vanish Psi hC_inv b 0).1, (col0_vanish Psi hC_inv b 0).2,
     (col0_vanish Psi hC_inv b 1).1, (col0_vanish Psi hC_inv b 1).2⟩
  -- Helper 2: `(0, 0)` entry of `Phi` (and `Psi`) is a nonzero real constant `a ∈ ℝˣ`.
  have entry00_const (M : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg)
      (hMC : ∀ b, transC5 * (M (false, b)).map (chartToCOv false) =
        (M (true, b)).map (chartToCOv true) * transC5)
      (hMP : ∀ a, ∃ α₁ β₁ α₂ β₂,
        transP5 a α₁ β₁ * (M (a, false)).map (chartToPOv false) =
        (M (a, true)).map (chartToPOv true) * transP5 a α₂ β₂) :
      ∃ p : ℝ[X], M (false, false) 0 0 = Polynomial.C (conicC ℝ[X] p) := by
    have h00C := congr_fun (congr_fun (hMC false) 0) 0
    simp only [transC5, Matrix.mul_apply, Fin.sum_univ_five, Fin.isValue, Matrix.map_apply,
      of_apply, cons_val_zero, cons_val_one, vec5_2, vec5_3, vec5_4, one_mul, mul_one, zero_mul, mul_zero,
      add_zero] at h00C
    obtain ⟨α₁, β₁, α₂, β₂, hP0⟩ := hMP false
    have h00P := congr_fun (congr_fun hP0 0) 0
    have hc1 := (col0_vanish M hMC false 0).1
    have hc2 := (col0_vanish M hMC false 0).2
    have hc3 := (col0_vanish M hMC false 1).1
    have hc4 := (col0_vanish M hMC false 1).2
    simp only [transP5, Matrix.mul_apply, Fin.sum_univ_five, Fin.isValue, Matrix.map_apply,
      of_apply, cons_val_zero, cons_val_one, vec5_2, vec5_3, vec5_4,
      one_mul, mul_one, mul_zero, add_zero] at h00P
    change M (false, false) 1 0 = 0 at hc1; change M (false, false) 2 0 = 0 at hc2; change M (false, false) 3 0 = 0 at hc3; change M (false, false) 4 0 = 0 at hc4
    rw [hc1, hc2, hc3, hc4] at h00P
    simp only [map_zero, mul_zero, add_zero, chartToPOv, Bool.false_eq_true, ↓reduceIte] at h00P
    have hconst_s : M (false, false) 0 0 = Polynomial.C ((M (false, false) 0 0).coeff 0) := by
      apply Polynomial.ext; intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [coeff_C_succ, ← toLaurent_coeff_nat]
        have hk := congr_arg (lcoeff ((k + 1 : ℕ) : ℤ)) h00P
        exact hk.trans (polyToInvLaurent_coeff_pos (M (false, true) 0 0) (Int.natCast_pos.mpr (Nat.succ_pos k)))
    have hc0 : embedConic₀ ℝ[X] ((M (false, false) 0 0).coeff 0) =
        embedConic₁ ℝ[X] ((M (true, false) 0 0).coeff 0) := by
      have hc0' := congr_arg (fun f : COvAlg => f.coeff 0) h00C
      simpa only [chartToCOv, Bool.false_eq_true, ↓reduceIte, Polynomial.coe_mapRingHom,
        Polynomial.coeff_map] using hc0'
    obtain ⟨p, hp⟩ := conic_global_sections _ _ hc0
    exact ⟨p, hconst_s.trans (congr_arg Polynomial.C hp)⟩
  obtain ⟨pa, hpa⟩ := entry00_const Phi hC (fun a => ⟨_, _, _, _, hP a⟩)
  obtain ⟨pb, hpb⟩ := entry00_const Psi hC_inv (fun a => ⟨_, _, _, _, hP_inv a⟩)
  have hpab : pa * pb = 1 := by
    have h00 := congr_fun (congr_fun (hinv (false, false)).1 0) 0
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hPsi_col0 false
    simp only [Matrix.mul_apply, Fin.sum_univ_five, Fin.isValue, hc1, hc2, hc3, hc4,
      mul_zero, add_zero, Matrix.one_apply_eq, hpa, hpb, ← map_mul] at h00
    have h00' : conicC ℝ[X] (pa * pb) = conicC ℝ[X] 1 := by
      simpa only [coeff_C_zero, coeff_one_zero, map_one] using
        congr_arg (fun f : ChartAlg => f.coeff 0) h00
    have h00'' := congr_arg (embedConic₀ ℝ[X]) h00'
    simp only [embedConic₀, conicC, RingHom.coe_comp, Function.comp_apply] at h00''
    have h00''' : AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C (pa * pb)) +
        AdjoinRoot.of (conicOvModPoly ℝ[X]) 0 * ovV ℝ[X] =
        AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C 1) +
        AdjoinRoot.of (conicOvModPoly ℝ[X]) 0 * ovV ℝ[X] := by simpa using h00''
    have hL := (conicOv_eq_iff _ _ _ _).mp h00'''
    have hL0 := congr_arg (lcoeff 0) hL.1
    simp only [lcoeff_C, ↓reduceIte] at hL0
    exact hL0
  have hpa_deg : pa.natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one pb hpab)
  let a : ℝ := pa.coeff 0
  have hpa_eq : pa = Polynomial.C a := Polynomial.eq_C_of_natDegree_eq_zero hpa_deg
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [hpa_eq, h0, map_zero, zero_mul] at hpab
    exact zero_ne_one hpab
  -- Also compute `Phi (false, true) 0 0 = C (conicC (C a))`.
  have hpa_true : Phi (false, true) 0 0 = Polynomial.C (conicC ℝ[X] (Polynomial.C a)) := by
    have h00P := congr_fun (congr_fun (hP false) 0) 0
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hPhi_col0 false
    simp only [transP5, Matrix.mul_apply, Fin.sum_univ_five, Fin.isValue, Matrix.map_apply,
      of_apply, cons_val_zero, cons_val_one, vec5_2, vec5_3, vec5_4, hc1, hc2, hc3, hc4, map_zero,
      one_mul, mul_one, mul_zero, add_zero, hpa, hpa_eq,
      chartToPOv, Bool.false_eq_true, ↓reduceIte,
      Polynomial.toLaurent_C] at h00P
    ext m
    have h00P' : polyToInvLaurent (ConicAlg ℝ[X]) (Phi (false, true) 0 0) =
        LaurentPolynomial.C (conicC ℝ[X] (Polynomial.C a)) := h00P.symm
    have hm := congr_arg (lcoeff (-(m : ℤ))) h00P'
    rw [polyToInvLaurent_coeff_neg_nat, lcoeff_C] at hm
    cases m with
    | zero => simpa using hm
    | succ m =>
      rw [if_neg (by omega)] at hm; rw [coeff_C_succ]; exact hm
  -- Helper 3: `H⁰(ℙ¹, 𝒪(d))` bound on every `2 × 2` block `(B/D ← B/D)`:
  -- `T (-d_row) * L(f₀) = R(f₁) * T (-d_col)` implies `f₀.coeff m = 0` for `m > d_row - d_col`.
  have block_deg (M : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg)
      (hMC0 : M (false, true) 1 0 = 0 ∧ M (false, true) 2 0 = 0 ∧
        M (false, true) 3 0 = 0 ∧ M (false, true) 4 0 = 0)
      (hMP : ∃ α₁ β₁ α₂ β₂,
        transP5 false α₁ β₁ * (M (false, false)).map (chartToPOv false) =
        (M (false, true)).map (chartToPOv true) * transP5 false α₂ β₂)
      (r s : Fin 5) (dr ds : ℤ)
      (hdr : r = 1 ∧ dr = 3 ∨ r = 2 ∧ dr = 3 ∨ r = 3 ∧ dr = 2 ∨ r = 4 ∧ dr = 2)
      (hds : s = 1 ∧ ds = 3 ∨ s = 2 ∧ ds = 3 ∨ s = 3 ∧ ds = 2 ∨ s = 4 ∧ ds = 2)
      (m : ℕ) (hm : dr - ds < (m : ℤ)) :
      (M (false, false) r s).coeff m = 0 := by
    obtain ⟨α₁, β₁, α₂, β₂, hP0⟩ := hMP
    have hr0 : M (false, true) r 0 = 0 := by
      rcases hdr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hMC0.1
      · exact hMC0.2.1
      · exact hMC0.2.2.1
      · exact hMC0.2.2.2
    have hrs := congr_fun (congr_fun hP0 r) s
    have hline : (LaurentPolynomial.T (-dr) : POvAlg) *
        Polynomial.toLaurent (M (false, false) r s) =
        polyToInvLaurent (ConicAlg ℝ[X]) (M (false, true) r s) * LaurentPolynomial.T (-ds) := by
      rcases hdr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [transP5, chartToPOv, Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply,
          Fin.sum_univ_five, Fin.isValue, Matrix.map_apply, of_apply, cons_val_zero,
          cons_val_one, vec5_2, vec5_3, vec5_4, hr0, map_zero,
          zero_mul, mul_zero, add_zero, zero_add] at hrs <;>
        exact hrs
    have hc := congr_arg (lcoeff ((m : ℤ) - dr)) hline
    rw [mul_comm (LaurentPolynomial.T (-dr)), coeff_mul_T, coeff_mul_T,
      show (m : ℤ) - dr - -dr = (m : ℤ) by omega, toLaurent_coeff_nat] at hc
    exact hc.trans (polyToInvLaurent_coeff_pos _ (by omega))
  -- Therefore:
  -- 1) Block `(D ← B)` (`r ∈ {3,4}`, `s ∈ {1,2}`, `dr - ds = -1`) is IDENTICALLY ZERO.
  have hDB_zero (M : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg)
      (hMC0 : M (false, true) 1 0 = 0 ∧ M (false, true) 2 0 = 0 ∧
        M (false, true) 3 0 = 0 ∧ M (false, true) 4 0 = 0)
      (hMP : ∃ α₁ β₁ α₂ β₂,
        transP5 false α₁ β₁ * (M (false, false)).map (chartToPOv false) =
        (M (false, true)).map (chartToPOv true) * transP5 false α₂ β₂)
      (i j : Fin 2) :
      M (false, false) (if i = 0 then 3 else 4) (if j = 0 then 1 else 2) = 0 := by
    ext m
    fin_cases i <;> fin_cases j <;>
      exact block_deg M hMC0 hMP _ _ 2 3 (by simp) (by simp) m (by omega)
  -- 2) Each `s`-coefficient of any `2 × 2` block is `quatMat₀ q` by `conic_Sv_end_eq_quatMat`.
  have block_quat (M : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg)
      (hMC : transC5 * (M (false, false)).map (chartToCOv false) =
        (M (true, false)).map (chartToCOv true) * transC5)
      (rowD colD : Bool) (m : ℕ) :
      ∃ q : H[X], (Matrix.of fun i j : Fin 2 =>
        (M (false, false) (if rowD then (if i = 0 then 3 else 4) else (if i = 0 then 1 else 2))
          (if colD then (if j = 0 then 3 else 4) else (if j = 0 then 1 else 2))).coeff m) =
        quatMat₀ q := by
    let B (a : Bool) : Matrix (Fin 2) (Fin 2) (ConicAlg ℝ[X]) :=
      Matrix.of fun i j : Fin 2 =>
        (M (a, false) (if rowD then (if i = 0 then 3 else 4) else (if i = 0 then 1 else 2))
          (if colD then (if j = 0 then 3 else 4) else (if j = 0 then 1 else 2))).coeff m
    obtain ⟨q, hq, _⟩ := conic_Sv_end_eq_quatMat (B false) (B true) (by
      ext i j
      have hij := congr_arg (fun f => f.coeff m) (congr_fun (congr_fun hMC
        (if rowD then (if i = 0 then 3 else 4) else (if i = 0 then 1 else 2)))
        (if colD then (if j = 0 then 3 else 4) else (if j = 0 then 1 else 2)))
      have hmapC (a : Bool) (p : ChartAlg) :
          (chartToCOv a p).coeff m =
            (if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X]) (p.coeff m) :=
        Polynomial.coeff_map _ _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
      cases rowD <;> cases colD <;> fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Bool.false_eq_true, ↓reduceIte, Fin.isValue,
          one_ne_zero, transC5, Matrix.mul_apply, Fin.sum_univ_five, Matrix.map_apply,
          of_apply, cons_val_zero, cons_val_one, vec5_2, vec5_3, vec5_4,
          zero_mul, mul_zero, add_zero, zero_add, coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_mul_C, hmapC] at hij ⊢ <;>
        simpa only [B, Bool.false_eq_true, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          one_ne_zero, Fin.zero_ne_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
          of_apply] using hij)
    exact ⟨q, hq⟩
  -- Extract `n₂₂ ∈ H` (constant.) for block `(D ← D)` of `Phi`, and `q₀, q₁ ∈ H[X]` for `(B ← D)`.
  obtain ⟨p22, hp22⟩ := block_quat Phi (hC false) true true 0
  obtain ⟨p22_inv, hp22_inv⟩ := block_quat Psi (hC_inv false) true true 0
  have hPhiDD (i j : Fin 2) :
      Phi (false, false) (if i = 0 then 3 else 4) (if j = 0 then 3 else 4) =
      Polynomial.C (quatMat₀ p22 i j) := by
    ext m
    cases m with
    | zero =>
      simpa using congr_fun (congr_fun hp22 i) j
    | succ m =>
      simp only [coeff_C_succ]
      fin_cases i <;> fin_cases j <;>
        exact block_deg Phi (hPhi_col0 true) ⟨_, _, _, _, hP false⟩ _ _ 2 2 (by simp) (by simp) (m + 1) (by omega)
  have hPsiDD (i j : Fin 2) :
      Psi (false, false) (if i = 0 then 3 else 4) (if j = 0 then 3 else 4) =
      Polynomial.C (quatMat₀ p22_inv i j) := by
    ext m
    cases m with
    | zero =>
      simpa using congr_fun (congr_fun hp22_inv i) j
    | succ m =>
      simp only [coeff_C_succ]
      fin_cases i <;> fin_cases j <;>
        exact block_deg Psi (hPsi_col0 true) ⟨_, _, _, _, hP_inv false⟩ _ _ 2 2 (by simp) (by simp) (m + 1)
          (by omega)
  have hp22_unit : p22 * p22_inv = 1 := by
    apply quatMat₀_injective
    change quatMatHom false (p22 * p22_inv) = quatMatHom false 1
    rw [map_mul, map_one]
    ext i j
    have hij := congr_arg (fun f => f.coeff 0) (congr_fun (congr_fun (hinv (false, false)).1
      (if i = 0 then 3 else 4)) (if j = 0 then 3 else 4))
    have h00 := hDB_zero Phi (hPhi_col0 true) ⟨_, _, _, _, hP false⟩ i 0
    have h01 := hDB_zero Phi (hPhi_col0 true) ⟨_, _, _, _, hP false⟩ i 1
    obtain ⟨_, _, hc3, hc4⟩ := hPhi_col0 false
    have hci : Phi (false, false) (if i = 0 then 3 else 4) 0 = 0 := by
      fin_cases i <;> assumption
    have h3 := hPhiDD i 0; have h4 := hPhiDD i 1
    have k3 := hPsiDD 0 j; have k4 := hPsiDD 1 j
    rw [Matrix.mul_apply, Fin.sum_univ_five] at hij
    have hz1 : Phi (false, false) (if i = 0 then 3 else 4) 1 = 0 := h00
    have hz2 : Phi (false, false) (if i = 0 then 3 else 4) 2 = 0 := h01
    simp only [↓reduceIte, Fin.isValue, one_ne_zero] at h3 h4 k3 k4
    rw [hci, hz1, hz2, h3, h4, k3, k4] at hij
    simp only [zero_mul, zero_add, ← map_mul, ← map_add, Polynomial.coeff_C] at hij
    have hone : ((1 : Matrix (Fin 5) (Fin 5) ChartAlg) (if i = 0 then 3 else 4)
        (if j = 0 then 3 else 4)).coeff 0 =
        (1 : Matrix (Fin 2) (Fin 2) (ConicAlg ℝ[X])) i j := by
      fin_cases i <;> fin_cases j <;> simp
    rw [hone] at hij
    simpa only [quatMatHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, quatMat,
      Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two] using hij
  obtain ⟨n22, _, rfl⟩ := eq_C_of_mul_eq_one hp22_unit
  -- Extract `q₀, q₁ ∈ H[X]` for block `(B ← D)` (`dr - ds = 1`, so degree ≤ 1 in `s`).
  obtain ⟨q0, hq0⟩ := block_quat Phi (hC false) false true 0
  obtain ⟨q1, hq1⟩ := block_quat Phi (hC false) false true 1
  have hPhiBD (i j : Fin 2) :
      Phi (false, false) (if i = 0 then 1 else 2) (if j = 0 then 3 else 4) =
      Polynomial.C (quatMat₀ q0 i j) + Polynomial.C (quatMat₀ q1 i j) * X := by
    apply Polynomial.ext; intro m
    rcases m with _ | _ | m
    · simpa using congr_fun (congr_fun hq0 i) j
    · simpa using congr_fun (congr_fun hq1 i) j
    · simp only [coeff_add, coeff_C_succ, coeff_C_mul, coeff_X,
        show ¬(1 = m + 1 + 1) by omega, ↓reduceIte, mul_zero, add_zero]
      fin_cases i <;> fin_cases j
      · exact block_deg Phi (hPhi_col0 true) ⟨_, _, _, _, hP false⟩ 1 3 3 2 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (m + 1 + 1) (by omega)
      · exact block_deg Phi (hPhi_col0 true) ⟨_, _, _, _, hP false⟩ 1 4 3 2 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (m + 1 + 1) (by omega)
      · exact block_deg Phi (hPhi_col0 true) ⟨_, _, _, _, hP false⟩ 2 3 3 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (m + 1 + 1) (by omega)
      · exact block_deg Phi (hPhi_col0 true) ⟨_, _, _, _, hP false⟩ 2 4 3 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (m + 1 + 1) (by omega)
  -- FINAL KILL: extract coefficient of `T (-1)` in entry `(0, 3)` and `(0, 4)` of `hP false`.
  have hrow_eq : quatRow false (alphaPoly * q1 + Polynomial.C n22) =
      quatRow false (Polynomial.C (algebraMap ℝ H a) * betaE) := by
    ext j
    have heq := congr_arg (lcoeff (-1))
      (congr_fun (congr_fun (hP false) 0) (if j = 0 then 3 else 4))
    have hbd0 := hPhiBD 0 j
    have hbd1 := hPhiBD 1 j
    have hdd0 := hPhiDD 0 j
    have hdd1 := hPhiDD 1 j
    simp only [transP5, Matrix.mul_apply, Fin.sum_univ_five, Fin.isValue, Matrix.map_apply,
      of_apply, cons_val_zero, cons_val_one, vec5_2, vec5_3, vec5_4, one_mul,       hpa_true, chartToPOv, Bool.false_eq_true, ↓reduceIte
      ] at heq
    -- Simplify `coeff (-1)` of both sides:
    have hterm0 : lcoeff (-1) (Polynomial.toLaurent (Phi (false, false) 0 (if j = 0 then 3 else 4))) = 0 := toLaurent_coeff_neg _ (by omega)
    have htermR : lcoeff (-1) (polyToInvLaurent (ConicAlg ℝ[X])
        (Phi (false, true) 0 (if j = 0 then 3 else 4)) * LaurentPolynomial.T (-2)) =
        0 := by
      rw [coeff_mul_T]; exact polyToInvLaurent_coeff_pos _ (by omega)
    have hTm2 (x y z : ConicAlg ℝ[X]) :
        lcoeff (-1) (LaurentPolynomial.C x * LaurentPolynomial.T (-2) *
          (LaurentPolynomial.C y + LaurentPolynomial.C z * LaurentPolynomial.T 1)) =
        x * z := by
      have hsplit : LaurentPolynomial.C x * LaurentPolynomial.T (-2) *
          (LaurentPolynomial.C y + LaurentPolynomial.C z * LaurentPolynomial.T 1) =
          LaurentPolynomial.C (x * y) * LaurentPolynomial.T (-2) +
          LaurentPolynomial.C (x * z) * LaurentPolynomial.T (-1) := by
        simp only [map_mul, mul_add, mul_assoc]
        congr 2
        · rw [mul_comm (LaurentPolynomial.T (-2))]
        · rw [mul_left_comm (LaurentPolynomial.T (-2)), ← LaurentPolynomial.T_add]; norm_num
      rw [hsplit, lcoeff_add, lcoeff_C_mul_T, lcoeff_C_mul_T]
      simp
    have hTm1 (x y : ConicAlg ℝ[X]) :
        lcoeff (-1) (LaurentPolynomial.C x * LaurentPolynomial.T (-1) * LaurentPolynomial.C y) =
        x * y := by
      have : LaurentPolynomial.C x * LaurentPolynomial.T (-1) * LaurentPolynomial.C y =
          LaurentPolynomial.C (x * y) * LaurentPolynomial.T (-1) := by
        rw [map_mul]; ring
      rw [this, lcoeff_C_mul_T, if_pos rfl]
    have hTm1' (x y : ConicAlg ℝ[X]) :
        lcoeff (-1) (LaurentPolynomial.C x * (LaurentPolynomial.C y * LaurentPolynomial.T (-1))) =
        x * y := by
      rw [← mul_assoc, ← map_mul, lcoeff_C_mul_T, if_pos rfl]
    have hlhs :
        quatRow false alphaPoly 0 * quatMat₀ q1 0 j +
        quatRow false alphaPoly 1 * quatMat₀ q1 1 j +
        (quatRow false 1 0 * quatMat₀ (Polynomial.C n22) 0 j +
         quatRow false 1 1 * quatMat₀ (Polynomial.C n22) 1 j) =
        conicC ℝ[X] (Polynomial.C a) * quatRow false betaE j := by
      have hbd0' : Phi (false, false) 1 (if j = 0 then 3 else 4) =
          Polynomial.C (quatMat₀ q0 0 j) + Polynomial.C (quatMat₀ q1 0 j) * X := hPhiBD 0 j
      have hbd1' : Phi (false, false) 2 (if j = 0 then 3 else 4) =
          Polynomial.C (quatMat₀ q0 1 j) + Polynomial.C (quatMat₀ q1 1 j) * X := hPhiBD 1 j
      have hdd0' : Phi (false, false) 3 (if j = 0 then 3 else 4) =
          Polynomial.C (quatMat₀ (Polynomial.C n22) 0 j) := hPhiDD 0 j
      have hdd1' : Phi (false, false) 4 (if j = 0 then 3 else 4) =
          Polynomial.C (quatMat₀ (Polynomial.C n22) 1 j) := hPhiDD 1 j
      rw [hbd0', hbd1', hdd0', hdd1'] at heq
      have htr0 : lcoeff (-1) (polyToInvLaurent (ConicAlg ℝ[X]) (Phi (false, true) 0 3) *
          LaurentPolynomial.T (-2)) = 0 := by
        rw [coeff_mul_T]; exact polyToInvLaurent_coeff_pos _ (by omega)
      have htr1 : lcoeff (-1) (polyToInvLaurent (ConicAlg ℝ[X]) (Phi (false, true) 0 4) *
          LaurentPolynomial.T (-2)) = 0 := by
        rw [coeff_mul_T]; exact polyToInvLaurent_coeff_pos _ (by omega)
      have hsub (t0 t1 t2 t3 t4 rhs : POvAlg)
          (h : lcoeff (-1) (t0 + t1 + t2 + t3 + t4) = lcoeff (-1) rhs) :
          lcoeff (-1) t0 + lcoeff (-1) t1 + lcoeff (-1) t2 +
            (lcoeff (-1) t3 + lcoeff (-1) t4) = lcoeff (-1) rhs := by
        simp only [lcoeff_add, add_assoc] at h ⊢; exact h
      have heq' := hsub _ _ _ _ _ _ heq
      rw [hterm0, zero_add] at heq'
      simp only [map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
        hTm2, hTm1] at heq'
      rw [heq']
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero,
          vec5_3, vec5_4, polyToInvLaurent_C, mul_zero, add_zero, lcoeff_add,
          htr0, htr1, hTm1']
    have hmul1 := quatRow_mul_quatMat false alphaPoly q1 j
    have hmul2 := quatRow_mul_quatMat false 1 (Polynomial.C n22) j
    have hadd : quatRow false (alphaPoly * q1) j + quatRow false (Polynomial.C n22) j =
        quatRow false (alphaPoly * q1 + Polynomial.C n22) j := by
      simpa [quatMatHom, quatRow] using
        (congr_fun (congr_fun ((quatMatHom false).map_add (alphaPoly * q1) (Polynomial.C n22)) 0)
          j).symm
    have hscalar : conicC ℝ[X] (Polynomial.C a) * quatRow false betaE j =
        quatRow false (Polynomial.C (algebraMap ℝ H a) * betaE) j := by
      have hmul3 := quatRow_mul_quatMat false (Polynomial.C (algebraMap ℝ H a)) betaE j
      have hCa : quatMat₀ (Polynomial.C (algebraMap ℝ H a)) =
          !![conicC ℝ[X] (Polynomial.C a), 0; 0, conicC ℝ[X] (Polynomial.C a)] := by
        have hcomp : qRe (Polynomial.C (algebraMap ℝ H a)) = Polynomial.C a ∧
            qImI (Polynomial.C (algebraMap ℝ H a)) = 0 ∧
            qImJ (Polynomial.C (algebraMap ℝ H a)) = 0 ∧
            qImK (Polynomial.C (algebraMap ℝ H a)) = 0 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Polynomial.ext; intro n; rcases n with _ | n <;>
            (simp only [qRe_coeff, qImI_coeff, qImJ_coeff, qImK_coeff, coeff_C, coeff_zero,
              ↓reduceIte, Nat.add_one_ne_zero]; rfl))
        refine Matrix.ext fun i1 i2 => ?_
        fin_cases i1 <;> fin_cases i2 <;>
          simp only [Fin.zero_eta, Fin.mk_one, quatMat₀, of_apply, cons_val_zero, cons_val_one, hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2, map_zero, zero_mul, add_zero, sub_zero, neg_zero]
      simp only [Fin.sum_univ_two, quatRow, quatMat, Bool.false_eq_true, ↓reduceIte,
        hCa, of_apply, cons_val_zero, cons_val_one, zero_mul, add_zero] at hmul3 ⊢
      exact hmul3
    simp only [Fin.sum_univ_two, one_mul, quatMat, Bool.false_eq_true, ↓reduceIte] at hmul1 hmul2
    rw [← hadd, ← hmul1, ← hmul2, ← hscalar, hlhs]
  exact no_direct_cancellation a ha_ne n22 q1 (quatRow_injective hrow_eq)

/-- `2 × 2` transition matrices of `F = D_Y` (`S^v ⊠ 𝒪(2)`) along `ℙ¹` and `C`. -/
def transP2 : Matrix (Fin 2) (Fin 2) POvAlg :=
  !![LaurentPolynomial.T (-2), 0; 0, LaurentPolynomial.T (-2)]

def transP2Inv : Matrix (Fin 2) (Fin 2) POvAlg :=
  !![LaurentPolynomial.T 2, 0; 0, LaurentPolynomial.T 2]

lemma transP2_mul_inv : transP2 * transP2Inv = 1 := by
  have hT (m n : ℤ) : (LaurentPolynomial.T m : POvAlg) * LaurentPolynomial.T n =
      LaurentPolynomial.T (m + n) := (LaurentPolynomial.T_add m n).symm
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [transP2, transP2Inv, Matrix.mul_apply, Fin.sum_univ_two, hT, LaurentPolynomial.T_zero]

lemma transP2Inv_mul : transP2Inv * transP2 = 1 := by
  have hT (m n : ℤ) : (LaurentPolynomial.T m : POvAlg) * LaurentPolynomial.T n =
      LaurentPolynomial.T (m + n) := (LaurentPolynomial.T_add m n).symm
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [transP2, transP2Inv, Matrix.mul_apply, Fin.sum_univ_two, hT, LaurentPolynomial.T_zero]

def transC2 : Matrix (Fin 2) (Fin 2) COvAlg :=
  (gConic ℝ[X]).map Polynomial.C

def transC2Inv : Matrix (Fin 2) (Fin 2) COvAlg :=
  (gConicInv ℝ[X]).map Polynomial.C

lemma transC2_mul_inv : transC2 * transC2Inv = 1 := by
  rw [transC2, transC2Inv, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← map_mul, gConic_mul_inv, map_one]

lemma transC2Inv_mul : transC2Inv * transC2 = 1 := by
  rw [transC2, transC2Inv, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← map_mul, gConicInv_mul, map_one]

lemma trans2_comm :
    transP2.map (pOvToFull true) * transC2.map (cOvToFull false) =
    transC2.map (cOvToFull true) * transP2.map (pOvToFull false) := by
  have hC (b : Bool) (x : ConicOv ℝ[X]) :
      cOvToFull b (Polynomial.C x) = LaurentPolynomial.C x := by
    cases b <;> simp only [cOvToFull, Bool.false_eq_true, ↓reduceIte,
      polyToInvLaurent_C, Polynomial.toLaurent_C]
  have hpT (a : Bool) (n : ℤ) :
      pOvToFull a (LaurentPolynomial.T n) = LaurentPolynomial.T n :=
    pOvToFull_T a n
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, transP2, transC2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      of_apply, cons_val_zero, cons_val_one, Fin.isValue, map_zero, hC, hpT,
      zero_mul, mul_zero, add_zero, zero_add] <;>
    first | rfl | exact mul_comm _ _

/-- Block-diagonal sum `(n₁ × n₁) ⊕ (n₂ × n₂)` indexed by `Fin (n₁ + n₂)`. -/
lemma vec7_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : ![a0, a1, a2, a3, a4, a5, a6] 2 = a2 := rfl
lemma vec7_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : ![a0, a1, a2, a3, a4, a5, a6] 3 = a3 := rfl
lemma vec7_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : ![a0, a1, a2, a3, a4, a5, a6] 4 = a4 := rfl
lemma vec7_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : ![a0, a1, a2, a3, a4, a5, a6] 5 = a5 := rfl
lemma vec7_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : ![a0, a1, a2, a3, a4, a5, a6] 6 = a6 := rfl

lemma sum_univ_seven {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, add_assoc]
  rfl

def blockDiagMat {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R :=
  Matrix.of fun i j =>
    if hi : i.1 < n₁ then
      if hj : j.1 < n₁ then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if hj : j.1 < n₁ then 0 else B ⟨i.1 - n₁, by omega⟩ ⟨j.1 - n₁, by omega⟩

def qBlockC (a : Bool) (q : H[X]) : Matrix (Fin 2) (Fin 2) ChartAlg :=
  (quatMat a q).map Polynomial.C

def qBlockX (a : Bool) (b : Bool) (q : H[X]) : Matrix (Fin 2) (Fin 2) ChartAlg :=
  if b then qBlockC a q else (quatMat a q).map (fun x => Polynomial.C x * X)

def mk7 (B1 B2 U00 U01 U10 U11 : Matrix (Fin 2) (Fin 2) ChartAlg) :
    Matrix (Fin 7) (Fin 7) ChartAlg :=
  !![1, 0,      0,      0,       0,       0,       0;
     0, 1,      0,      B1 0 0,  B1 0 1,  B2 0 0,  B2 0 1;
     0, 0,      1,      B1 1 0,  B1 1 1,  B2 1 0,  B2 1 1;
     0, 0,      0,      U00 0 0, U00 0 1, U01 0 0, U01 0 1;
     0, 0,      0,      U00 1 0, U00 1 1, U01 1 0, U01 1 1;
     0, 0,      0,      U10 0 0, U10 0 1, U11 0 0, U11 0 1;
     0, 0,      0,      U10 1 0, U10 1 1, U11 1 0, U11 1 1]

/-- Algebraic stabilized isomorphism `E ⊕ F ≅ G ⊕ F` on the 4-chart cover. -/
lemma blockDiagMat_one {n₁ n₂ : ℕ} {R : Type} [CommRing R] :
    blockDiagMat (1 : Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₂) (Fin n₂) R) = 1 := by
  refine Matrix.ext fun r s => ?_
  simp only [blockDiagMat, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

lemma blockDiagMat_map {n₁ n₂ : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    (blockDiagMat A B).map φ = blockDiagMat (A.map φ) (B.map φ) := by
  refine Matrix.ext fun r s => ?_
  simp only [blockDiagMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> first | rfl | exact map_zero φ

lemma blockDiagMat_mul {n₁ n₂ : ℕ} {R : Type} [CommRing R]
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) R) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) R) :
    blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂ = blockDiagMat (A₁ * A₂) (B₁ * B₂) := by
  refine Matrix.ext fun r s => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  have hcast (i : Fin n₁) : (Fin.castAdd n₂ i).1 = i.1 := Fin.val_castAdd n₂ i
  have hnat (j : Fin n₂) : (Fin.natAdd n₁ j).1 = n₁ + j.1 := Fin.val_natAdd n₁ j
  by_cases hr : r.1 < n₁ <;> by_cases hs : s.1 < n₁
  · have h1 : ∀ i : Fin n₁, blockDiagMat A₁ B₁ r (Fin.castAdd n₂ i) *
        blockDiagMat A₂ B₂ (Fin.castAdd n₂ i) s = A₁ ⟨r.1, hr⟩ i * A₂ i ⟨s.1, hs⟩ := fun i => by
      simp only [blockDiagMat, Matrix.of_apply, hr, hs, hcast, i.2, ↓reduceDIte]
    have h2 : ∀ j : Fin n₂, blockDiagMat A₁ B₁ r (Fin.natAdd n₁ j) *
        blockDiagMat A₂ B₂ (Fin.natAdd n₁ j) s = 0 := fun j => by
      simp only [blockDiagMat, Matrix.of_apply, hr, hnat, show ¬(n₁ + j.1 < n₁) by omega, ↓reduceDIte, zero_mul]
    simp [blockDiagMat, Matrix.of_apply, hr, hs, Matrix.mul_apply]
  · have h1 : ∀ i : Fin n₁, blockDiagMat A₁ B₁ r (Fin.castAdd n₂ i) *
        blockDiagMat A₂ B₂ (Fin.castAdd n₂ i) s = 0 := fun i => by
      simp only [blockDiagMat, Matrix.of_apply, hr, hs, hcast, i.2, ↓reduceDIte, mul_zero]
    have h2 : ∀ j : Fin n₂, blockDiagMat A₁ B₁ r (Fin.natAdd n₁ j) *
        blockDiagMat A₂ B₂ (Fin.natAdd n₁ j) s = 0 := fun j => by
      simp only [blockDiagMat, Matrix.of_apply, hr, hnat, show ¬(n₁ + j.1 < n₁) by omega, ↓reduceDIte, zero_mul]
    simp [blockDiagMat, Matrix.of_apply, hr, hs]
  · have h1 : ∀ i : Fin n₁, blockDiagMat A₁ B₁ r (Fin.castAdd n₂ i) *
        blockDiagMat A₂ B₂ (Fin.castAdd n₂ i) s = 0 := fun i => by
      simp only [blockDiagMat, Matrix.of_apply, hr, hcast, i.2, ↓reduceDIte, zero_mul]
    have h2 : ∀ j : Fin n₂, blockDiagMat A₁ B₁ r (Fin.natAdd n₁ j) *
        blockDiagMat A₂ B₂ (Fin.natAdd n₁ j) s = 0 := fun j => by
      simp only [blockDiagMat, Matrix.of_apply, hs, hnat, show ¬(n₁ + j.1 < n₁) by omega, ↓reduceDIte, mul_zero]
    simp [blockDiagMat, Matrix.of_apply, hr, hs]
  · have h1 : ∀ i : Fin n₁, blockDiagMat A₁ B₁ r (Fin.castAdd n₂ i) *
        blockDiagMat A₂ B₂ (Fin.castAdd n₂ i) s = 0 := fun i => by
      simp only [blockDiagMat, Matrix.of_apply, hr, hcast, i.2, ↓reduceDIte, zero_mul]
    have h2 : ∀ j : Fin n₂, blockDiagMat A₁ B₁ r (Fin.natAdd n₁ j) *
        blockDiagMat A₂ B₂ (Fin.natAdd n₁ j) s =
        B₁ ⟨r.1 - n₁, by omega⟩ j * B₂ j ⟨s.1 - n₁, by omega⟩ := fun j => by
      simp only [blockDiagMat, Matrix.of_apply, hr, hs, hnat, show ¬(n₁ + j.1 < n₁) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left]
    simp [blockDiagMat, Matrix.of_apply, hr, hs, Matrix.mul_apply]

lemma blockDiag52_eq {R : Type} [Zero R] (A : Matrix (Fin 5) (Fin 5) R)
    (B : Matrix (Fin 2) (Fin 2) R) :
    blockDiagMat A B =
      !![A 0 0, A 0 1, A 0 2, A 0 3, A 0 4, 0,     0;
         A 1 0, A 1 1, A 1 2, A 1 3, A 1 4, 0,     0;
         A 2 0, A 2 1, A 2 2, A 2 3, A 2 4, 0,     0;
         A 3 0, A 3 1, A 3 2, A 3 3, A 3 4, 0,     0;
         A 4 0, A 4 1, A 4 2, A 4 3, A 4 4, 0,     0;
         0,     0,     0,     0,     0,     B 0 0, B 0 1;
         0,     0,     0,     0,     0,     B 1 0, B 1 1] := by
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;> rfl

def mk7Mat {R : Type} [Zero R] [One R] (X1 X2 U00 U01 U10 U11 : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 7) (Fin 7) R :=
  !![1, 0,       0,       0,       0,       0,       0;
     0, 1,       0,       X1 0 0,  X1 0 1,  X2 0 0,  X2 0 1;
     0, 0,       1,       X1 1 0,  X1 1 1,  X2 1 0,  X2 1 1;
     0, 0,       0,       U00 0 0, U00 0 1, U01 0 0, U01 0 1;
     0, 0,       0,       U00 1 0, U00 1 1, U01 1 0, U01 1 1;
     0, 0,       0,       U10 0 0, U10 0 1, U11 0 0, U11 0 1;
     0, 0,       0,       U10 1 0, U10 1 1, U11 1 0, U11 1 1]

lemma mk7Mat_mul {R : Type} [CommRing R]
    (X1 X2 A00 A01 A10 A11 Y1 Y2 B00 B01 B10 B11 : Matrix (Fin 2) (Fin 2) R) :
    mk7Mat X1 X2 A00 A01 A10 A11 * mk7Mat Y1 Y2 B00 B01 B10 B11 =
    mk7Mat (Y1 + X1 * B00 + X2 * B10) (Y2 + X1 * B01 + X2 * B11)
      (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
      (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  refine Matrix.ext fun r s => ?_
  rw [Matrix.mul_apply, sum_univ_seven]
  dsimp only [mk7Mat]
  fin_cases r <;> fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, of_apply,
      cons_val_zero, cons_val_one, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, add_assoc]

lemma mk7Mat_one {R : Type} [CommRing R] :
    mk7Mat (0 : Matrix (Fin 2) (Fin 2) R) 0 1 0 0 1 = 1 := by
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;> rfl

lemma mk7Mat_intertwine_diag {R : Type} [CommRing R]
    (G : Matrix (Fin 2) (Fin 2) R)
    (X1 X2 U00 U01 U10 U11 Y1 Y2 V00 V01 V10 V11 : Matrix (Fin 2) (Fin 2) R)
    (hX1 : G * X1 = Y1 * G) (hX2 : G * X2 = Y2 * G)
    (h00 : G * U00 = V00 * G) (h01 : G * U01 = V01 * G)
    (h10 : G * U10 = V10 * G) (h11 : G * U11 = V11 * G) :
    let D : Matrix (Fin 7) (Fin 7) R :=
      !![1, 0,     0,     0,     0,     0,     0;
         0, G 0 0, G 0 1, 0,     0,     0,     0;
         0, G 1 0, G 1 1, 0,     0,     0,     0;
         0, 0,     0,     G 0 0, G 0 1, 0,     0;
         0, 0,     0,     G 1 0, G 1 1, 0,     0;
         0, 0,     0,     0,     0,     G 0 0, G 0 1;
         0, 0,     0,     0,     0,     G 1 0, G 1 1]
    D * mk7Mat X1 X2 U00 U01 U10 U11 = mk7Mat Y1 Y2 V00 V01 V10 V11 * D := by
  have entry {P Q : Matrix (Fin 2) (Fin 2) R} (h : G * P = Q * G) (u v : Fin 2) :
      G u 0 * P 0 v + G u 1 * P 1 v = Q u 0 * G 0 v + Q u 1 * G 1 v := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun h u) v
  intro D
  refine Matrix.ext fun r s => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_univ_seven, sum_univ_seven]
  dsimp only [D, mk7Mat]
  fin_cases r <;> fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, of_apply,
      cons_val_zero, cons_val_one, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
      entry hX1, entry hX2, entry h00, entry h01, entry h10, entry h11]

theorem exists_7x7_isomorphism :
    ∃ (Phi Psi : Bool × Bool → Matrix (Fin 7) (Fin 7) ChartAlg),
      (∀ i, Phi i * Psi i = 1 ∧ Psi i * Phi i = 1) ∧
      (∀ b : Bool,
        blockDiagMat transC5 transC2 * (Phi (false, b)).map (chartToCOv false) =
        (Phi (true, b)).map (chartToCOv true) * blockDiagMat transC5 transC2) ∧
      (∀ a : Bool,
        blockDiagMat (transP5 a alphaPoly 1) transP2 *
          (Phi (a, false)).map (chartToPOv false) =
        (Phi (a, true)).map (chartToPOv true) *
          blockDiagMat (transP5 a alphaPoly betaE) transP2) := by
  obtain ⟨U, Uinv, q1, q2, hUU, hUiU, hu00, hu01⟩ := exists_stabilizing_data
  let qBC (a : Bool) (q : H[X]) : Matrix (Fin 2) (Fin 2) ChartAlg :=
    (quatMat a q).map Polynomial.C
  let qBX (a b : Bool) (q : H[X]) : Matrix (Fin 2) (Fin 2) ChartAlg :=
    if b then qBC a q else (qBC a q).map (· * X)
  let facU (i : Bool × Bool) : Matrix (Fin 7) (Fin 7) ChartAlg :=
    mk7Mat 0 0 (qBC i.1 (U 0 0)) (qBC i.1 (U 0 1)) (qBC i.1 (U 1 0)) (qBC i.1 (U 1 1))
  let facUInv (i : Bool × Bool) : Matrix (Fin 7) (Fin 7) ChartAlg :=
    mk7Mat 0 0 (qBC i.1 (Uinv 0 0)) (qBC i.1 (Uinv 0 1)) (qBC i.1 (Uinv 1 0)) (qBC i.1 (Uinv 1 1))
  let facQ (i : Bool × Bool) : Matrix (Fin 7) (Fin 7) ChartAlg :=
    mk7Mat (qBX i.1 i.2 (-q1)) (qBX i.1 i.2 (-q2)) 1 0 0 1
  let facQInv (i : Bool × Bool) : Matrix (Fin 7) (Fin 7) ChartAlg :=
    mk7Mat (qBX i.1 i.2 q1) (qBX i.1 i.2 q2) 1 0 0 1
  have qBC_hom (a : Bool) :
      (∀ p q, qBC a p * qBC a q = qBC a (p * q)) ∧
      (∀ p q, qBC a p + qBC a q = qBC a (p + q)) ∧
      qBC a 0 = 0 ∧ qBC a 1 = 1 := by
    refine ⟨fun p q => ?_, fun p q => ?_, ?_, ?_⟩
    · have hm := (quatMatHom a).map_mul p q
      refine Matrix.ext fun u v => ?_; simpa [qBC, quatMatHom, Matrix.mul_apply, Fin.sum_univ_two] using
        congr_arg Polynomial.C (congr_fun (congr_fun hm u) v).symm
    · have ha := (quatMatHom a).map_add p q
      refine Matrix.ext fun u v => ?_; simpa [qBC, quatMatHom] using
        congr_arg Polynomial.C (congr_fun (congr_fun ha u) v).symm
    · have hz : quatMat a 0 = 0 := (quatMatHom a).map_zero
      ext u v; simp [qBC, hz]
    · have ho : quatMat a 1 = 1 := (quatMatHom a).map_one
      ext u v; by_cases h : u = v <;> simp [qBC, ho, h, Matrix.one_apply]
  have qBX_neg (a b : Bool) (q : H[X]) : qBX a b (-q) = -qBX a b q := by
    have hn : quatMat a (-q) = -quatMat a q := (quatMatHom a).map_neg q
    ext u v; cases b <;> simp [qBX, qBC, hn]
  have hU_mul (a : Bool) (A B : Matrix (Fin 2) (Fin 2) H[X]) (hAB : A * B = 1) :
      mk7Mat 0 0 (qBC a (A 0 0)) (qBC a (A 0 1)) (qBC a (A 1 0)) (qBC a (A 1 1)) *
      mk7Mat 0 0 (qBC a (B 0 0)) (qBC a (B 0 1)) (qBC a (B 1 0)) (qBC a (B 1 1)) = 1 := by
    rcases qBC_hom a with ⟨hm, ha, hz, ho⟩
    have hb (r s : Fin 2) :
        qBC a (A r 0) * qBC a (B 0 s) + qBC a (A r 1) * qBC a (B 1 s) =
        if r = s then 1 else 0 := by
      rw [hm, hm, ha]
      have h := congr_fun (congr_fun hAB r) s
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h
      rw [h]; split_ifs <;> [exact ho; exact hz]
    rw [mk7Mat_mul]
    simp only [zero_mul, add_zero, hb, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, mk7Mat_one]
  refine ⟨fun i => facU i * facQ i, fun i => facQInv i * facUInv i, ?_, ?_, ?_⟩
  · intro i
    have h1 : facQ i * facQInv i = 1 := by
      simp only [facQ, facQInv, mk7Mat_mul, qBX_neg, mul_one, mul_zero, add_zero, zero_add,
        add_neg_cancel, mk7Mat_one]
    have h2 : facQInv i * facQ i = 1 := by
      simp only [facQ, facQInv, mk7Mat_mul, qBX_neg, mul_one, mul_zero, add_zero, zero_add,
        neg_add_cancel, mk7Mat_one]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc (facQ i), h1, one_mul]; exact hU_mul i.1 U Uinv hUU
    · dsimp only; rw [mul_assoc, ← mul_assoc (facUInv i), hU_mul i.1 Uinv U hUiU, one_mul, h2]
  · intro b
    let G : Matrix (Fin 2) (Fin 2) COvAlg := (gConic ℝ[X]).map Polynomial.C
    have hBD : blockDiagMat transC5 transC2 =
        !![1, 0,     0,     0,     0,     0,     0;
           0, G 0 0, G 0 1, 0,     0,     0,     0;
           0, G 1 0, G 1 1, 0,     0,     0,     0;
           0, 0,     0,     G 0 0, G 0 1, 0,     0;
           0, 0,     0,     G 1 0, G 1 1, 0,     0;
           0, 0,     0,     0,     0,     G 0 0, G 0 1;
           0, 0,     0,     0,     0,     G 1 0, G 1 1] := by
      refine Matrix.ext fun r s => ?_; fin_cases r <;> fin_cases s <;> rfl
    have hmap7 (c : Bool) (X1 X2 A00 A01 A10 A11 : Matrix (Fin 2) (Fin 2) ChartAlg) :
        (mk7Mat X1 X2 A00 A01 A10 A11).map (chartToCOv c) =
        mk7Mat (X1.map (chartToCOv c)) (X2.map (chartToCOv c))
          (A00.map (chartToCOv c)) (A01.map (chartToCOv c))
          (A10.map (chartToCOv c)) (A11.map (chartToCOv c)) := by
      refine Matrix.ext fun r s => ?_
      fin_cases r <;> fin_cases s <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mk7Mat, Matrix.map_apply,
          of_apply, cons_val_zero, cons_val_one, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
          map_zero, map_one]
    have hgC (q : H[X]) :
        G * (qBC false q).map (chartToCOv false) = (qBC true q).map (chartToCOv true) * G := by
      have hg := quatMat_glues q
      refine Matrix.ext fun u v => ?_
      have huv := congr_arg Polynomial.C (congr_fun (congr_fun hg u) v)
      simpa only [G, qBC, quatMat, chartToCOv, Bool.false_eq_true, ↓reduceIte,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_C, map_add, map_mul] using huv
    have hgX (q : H[X]) :
        G * (qBX false b q).map (chartToCOv false) = (qBX true b q).map (chartToCOv true) * G := by
      cases b
      · refine Matrix.ext fun u v => ?_
        have huv := congr_fun (congr_fun (hgC q) u) v
        simp only [qBX, Bool.false_eq_true, ↓reduceIte, chartToCOv, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.map_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
          Polynomial.map_X] at huv ⊢
        calc
          _ = (G u 0 * Polynomial.map (embedConic₀ ℝ[X]) (qBC false q 0 v) +
               G u 1 * Polynomial.map (embedConic₀ ℝ[X]) (qBC false q 1 v)) * X := by ring
          _ = _ := by rw [huv]; ring
      · exact hgC q
    have hg0 : G * (0 : Matrix (Fin 2) (Fin 2) ChartAlg).map (chartToCOv false) =
        (0 : Matrix (Fin 2) (Fin 2) ChartAlg).map (chartToCOv true) * G := by
      have h0 (c : Bool) : (0 : Matrix (Fin 2) (Fin 2) ChartAlg).map (chartToCOv c) = 0 := by
        ext u v; simp
      rw [h0, h0, mul_zero, zero_mul]
    have hg1 : G * (1 : Matrix (Fin 2) (Fin 2) ChartAlg).map (chartToCOv false) =
        (1 : Matrix (Fin 2) (Fin 2) ChartAlg).map (chartToCOv true) * G := by
      have h1 (c : Bool) : (1 : Matrix (Fin 2) (Fin 2) ChartAlg).map (chartToCOv c) = 1 :=
        (RingHom.mapMatrix (chartToCOv c)).map_one
      rw [h1, h1, mul_one, one_mul]
    have hcommU : blockDiagMat transC5 transC2 * (facU (false, b)).map (chartToCOv false) =
        (facU (true, b)).map (chartToCOv true) * blockDiagMat transC5 transC2 := by
      rw [hBD, hmap7, hmap7]
      exact mk7Mat_intertwine_diag G _ _ _ _ _ _ _ _ _ _ _ _ hg0 hg0
        (hgC _) (hgC _) (hgC _) (hgC _)
    have hcommQ : blockDiagMat transC5 transC2 * (facQ (false, b)).map (chartToCOv false) =
        (facQ (true, b)).map (chartToCOv true) * blockDiagMat transC5 transC2 := by
      rw [hBD, hmap7, hmap7]
      exact mk7Mat_intertwine_diag G _ _ _ _ _ _ _ _ _ _ _ _ (hgX _) (hgX _) hg1 hg0 hg0 hg1
    have hmul_map (c : Bool) : (facU (c, b) * facQ (c, b)).map (chartToCOv c) =
        (facU (c, b)).map (chartToCOv c) * (facQ (c, b)).map (chartToCOv c) :=
      (RingHom.mapMatrix (chartToCOv c)).map_mul _ _
    rw [hmul_map, hmul_map, ← mul_assoc, hcommU, mul_assoc, hcommQ, ← mul_assoc]
  · intro a
    have hPhi (b : Bool) : facU (a, b) * facQ (a, b) =
        mk7Mat (qBX a b (-q1)) (qBX a b (-q2))
          (qBC a (U 0 0)) (qBC a (U 0 1)) (qBC a (U 1 0)) (qBC a (U 1 1)) := by
      simp [facU, facQ, mk7Mat_mul]
    dsimp only; rw [hPhi false, hPhi true]
    have hT (m n : ℤ) : (LaurentPolynomial.T m : POvAlg) * LaurentPolynomial.T n =
        LaurentPolynomial.T (m + n) := (LaurentPolynomial.T_add m n).symm
    have hrow_step (j : Fin 2) (q u0 target : H[X]) (ht : u0 = target + alphaPoly * q) :
        LaurentPolynomial.C (quatRow a alphaPoly 0) * LaurentPolynomial.T (-2) *
          (LaurentPolynomial.C (quatMat a (-q) 0 j) * LaurentPolynomial.T 1) +
        (LaurentPolynomial.C (quatRow a alphaPoly 1) * LaurentPolynomial.T (-2) *
          (LaurentPolynomial.C (quatMat a (-q) 1 j) * LaurentPolynomial.T 1) +
        (LaurentPolynomial.C (quatRow a 1 0) * LaurentPolynomial.T (-1) *
          LaurentPolynomial.C (quatMat a u0 0 j) +
         LaurentPolynomial.C (quatRow a 1 1) * LaurentPolynomial.T (-1) *
          LaurentPolynomial.C (quatMat a u0 1 j))) =
        LaurentPolynomial.C (quatRow a target j) * LaurentPolynomial.T (-1) := by
      have hm1 := quatRow_mul_quatMat a alphaPoly (-q) j
      have hm2 := quatRow_mul_quatMat a 1 u0 j
      simp only [Fin.sum_univ_two, one_mul, mul_neg] at hm1 hm2
      have hsum : quatRow a (-(alphaPoly * q)) j + quatRow a u0 j = quatRow a target j := by
        have hadd := congr_fun (congr_fun ((quatMatHom a).map_add (-(alphaPoly * q)) u0) 0) j
        have harg : -(alphaPoly * q) + u0 = target := by rw [ht]; abel
        rw [harg] at hadd; exact hadd.symm
      have h21 : (LaurentPolynomial.T (-2) : POvAlg) * LaurentPolynomial.T 1 =
          LaurentPolynomial.T (-1) := by rw [hT]; congr 1
      calc
        _ = LaurentPolynomial.C
              ((quatRow a alphaPoly 0 * quatMat a (-q) 0 j +
                quatRow a alphaPoly 1 * quatMat a (-q) 1 j) +
               (quatRow a 1 0 * quatMat a u0 0 j +
                quatRow a 1 1 * quatMat a u0 1 j)) * LaurentPolynomial.T (-1) := by
            simp only [map_add, map_mul, ← h21]; ring
        _ = _ := by rw [hm1, hm2, hsum]
    have hzero (j : Fin 2) : quatRow a 0 j = 0 := by
      change quatMatHom a 0 0 j = 0; rw [map_zero]; rfl
    have hXB (q : H[X]) (u v : Fin 2) :
        LaurentPolynomial.T (-3) * chartToPOv false (qBX a false q u v) =
        chartToPOv true (qBX a true q u v) * LaurentPolynomial.T (-2) := by
      simp only [qBX, qBC, chartToPOv, Bool.false_eq_true, ↓reduceIte, Matrix.map_apply,
        map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X, polyToInvLaurent_C]
      have h31 : (LaurentPolynomial.T (-3) : POvAlg) * LaurentPolynomial.T 1 =
          LaurentPolynomial.T (-2) := by rw [hT]; congr 1
      rw [← h31]; ring
    have hCB (q : H[X]) (u v : Fin 2) :
        LaurentPolynomial.T (-2) * chartToPOv false (qBC a q u v) =
        chartToPOv true (qBC a q u v) * LaurentPolynomial.T (-2) := by
      simp only [qBC, chartToPOv, Bool.false_eq_true, ↓reduceIte, Matrix.map_apply,
        Polynomial.toLaurent_C, polyToInvLaurent_C, mul_comm]
    refine Matrix.ext fun r s => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_univ_seven, sum_univ_seven]
    simp only [Matrix.map_apply, blockDiag52_eq, mk7Mat]
    fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, transP5, transP2,
        Fin.isValue, of_apply, cons_val_zero, cons_val_one,
        vec5_2, vec5_3, vec5_4, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
        map_zero, map_one, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
    · simp only [qBX, qBC, chartToPOv, Bool.false_eq_true, ↓reduceIte, Matrix.map_apply,
        map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X, add_assoc]
      exact hrow_step 0 q1 (U 0 0) betaE hu00
    · simp only [qBX, qBC, chartToPOv, Bool.false_eq_true, ↓reduceIte, Matrix.map_apply,
        map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X, add_assoc]
      exact hrow_step 1 q1 (U 0 0) betaE hu00
    · have hs := hrow_step 0 q2 (U 0 1) 0 (by rw [zero_add]; exact hu01)
      rw [hzero 0, map_zero, zero_mul] at hs
      simp only [qBX, qBC, chartToPOv, Bool.false_eq_true, ↓reduceIte, Matrix.map_apply,
        map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X, add_assoc]
      exact hs
    · have hs := hrow_step 1 q2 (U 0 1) 0 (by rw [zero_add]; exact hu01)
      rw [hzero 1, map_zero, zero_mul] at hs
      simp only [qBX, qBC, chartToPOv, Bool.false_eq_true, ↓reduceIte, Matrix.map_apply,
        map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X, add_assoc]
      exact hs
    all_goals simp only [hXB, hCB]

/-. ### Section 4A: `IsDomain (ConicAlg ℝ)` and `Nontrivial (ConicOv ℝ)` -/

instance instAlgebraRealConicAlg : Algebra ℝ (ConicAlg ℝ) :=
  (conicC ℝ).toAlgebra

instance instAlgebraRealConicOv : Algebra ℝ (ConicOv ℝ) :=
  ((AdjoinRoot.of (conicOvModPoly ℝ)).comp LaurentPolynomial.C).toAlgebra

lemma conicModPoly_real_irreducible : Irreducible (conicModPoly ℝ) := by
  have hmon : (conicModPoly ℝ).Monic :=
    by rw [conicModPoly]; exact Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hdeg : (conicModPoly ℝ).natDegree = 2 := by
    rw [conicModPoly, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  have hno_root : ∀ p : ℝ[X], (conicModPoly ℝ).eval p ≠ 0 := by
    intro p hp
    have h0 : (p.eval 0) ^ 2 + 1 = 0 := by
      have hev := congr_arg (Polynomial.eval (0 : ℝ)) hp
      simpa [conicModPoly] using hev
    nlinarith [sq_nonneg (p.eval 0)]
  have hnu : ¬ IsUnit (conicModPoly ℝ) := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnu, ?_⟩
  intro a b hab
  by_cases ha : a.natDegree = 0
  · left
    have hac := Polynomial.eq_C_of_natDegree_eq_zero ha; rw [hac] at hab ⊢
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hmon.ne_zero hab
    have hlc : a.coeff 0 * b.leadingCoeff = 1 := by
      have := congr_arg Polynomial.leadingCoeff hab
      rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at this
      exact this.symm
    exact Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one b.leadingCoeff hlc)
  · by_cases hb : b.natDegree = 0
    · right
      have hbc := Polynomial.eq_C_of_natDegree_eq_zero hb; rw [hbc] at hab ⊢
      have hlc : b.coeff 0 * a.leadingCoeff = 1 := by
        have := congr_arg Polynomial.leadingCoeff hab
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          mul_comm] at this
        exact this.symm
      exact Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one a.leadingCoeff hlc)
    · exfalso
      have ha0 : a ≠ 0 := fun h => ha (by simp [h])
      have hb0 : b ≠ 0 := fun h => hb (by simp [h])
      have hd : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have ha1 : a.natDegree = 1 := by omega
      have hlc : IsUnit a.leadingCoeff := by
        refine IsUnit.of_mul_eq_one b.leadingCoeff ?_
        have := congr_arg Polynomial.leadingCoeff hab
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
        exact this.symm
      obtain ⟨u, hu⟩ := hlc
      let r : ℝ[X] := -(a.coeff 0) * ↑(u⁻¹)
      have har : a.eval r = 0 := by
        have hlc1 : a.coeff 1 = ↑u := by
          rw [hu, Polynomial.leadingCoeff, ha1]
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1), hlc1]
        simp only [eval_add, eval_mul, eval_C, eval_X, r]
        calc
          ↑u * (-(a.coeff 0) * ↑u⁻¹) + a.coeff 0
            = -(a.coeff 0) * (↑u * ↑u⁻¹) + a.coeff 0 := by ring
          _ = 0 := by rw [Units.mul_inv]; ring
      exact hno_root r (by rw [hab, eval_mul, har, zero_mul])

instance instIsDomainConicAlgReal : IsDomain (ConicAlg ℝ) :=
  AdjoinRoot.isDomain_of_prime conicModPoly_real_irreducible.prime

instance instNontrivialConicOvReal : Nontrivial (ConicOv ℝ) :=
  AdjoinRoot.nontrivial _ (by
    have hm : (conicOvModPoly ℝ).Monic := by
      rw [conicOvModPoly]; exact Polynomial.monic_X_pow_add_C _ (by norm_num)
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, conicOvModPoly,
      Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
    norm_num)

/-. ### Section 4B: Graded conic ring `SC = ℝ[X₀, X₁, X₂] / (X₀² + X₁² + X₂²)` and `Proj` -/

instance instGradedAlgebraMv (σ : Type) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ ℝ) :=
  MvPolynomial.gradedAlgebra

abbrev Poly3 : Type := MvPolynomial (Fin 3) ℝ

lemma isHomog_deg {σ : Type} [Fintype σ] {f : MvPolynomial σ ℝ} {n : ℕ}
    (hf : f.IsHomogeneous n) {m : σ →₀ ℕ} (hm : MvPolynomial.coeff m f ≠ 0) :
    ∑ i : σ, m i = n := by
  have h := hf hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
  simpa using h

def conicQ : Poly3 := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

lemma conicQ_homog : conicQ.IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) 2).add
    (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) 2)).add
    (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (2 : Fin 3) 2)

def conicIdeal : Ideal Poly3 := Ideal.span {conicQ}

abbrev SC : Type := Poly3 ⧸ conicIdeal

def mkSC : Poly3 →ₐ[ℝ] SC := Ideal.Quotient.mkₐ ℝ conicIdeal

def AC (n : ℕ) : Submodule ℝ SC :=
  (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n).map mkSC.toLinearMap

instance instGradedMonoidAC : SetLike.GradedMonoid AC where
  one_mem := ⟨1, MvPolynomial.isHomogeneous_one (Fin 3) ℝ, map_one mkSC⟩
  mul_mem i j _ _ := by
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, ha.mul hb, map_mul mkSC a b⟩

lemma homogComp_mem_conicIdeal {f : Poly3} (hf : f ∈ conicIdeal) (n : ℕ) :
    MvPolynomial.homogeneousComponent n f ∈ conicIdeal := by
  rw [conicIdeal, Ideal.mem_span_singleton] at hf ⊢
  obtain ⟨g, rfl⟩ := hf
  let H3 := MvPolynomial.homogeneousSubmodule (Fin 3) ℝ
  have hsum : g = ∑ k ∈ (DirectSum.decompose H3 g).support, ((DirectSum.decompose H3 g k : H3 k) : Poly3) :=
    (DirectSum.sum_support_decompose H3 g).symm
  have hcomp (k : ℕ) :
      MvPolynomial.homogeneousComponent n (conicQ * (DirectSum.decompose H3 g k : Poly3)) =
      if 2 + k = n then conicQ * (DirectSum.decompose H3 g k : Poly3) else 0 := by
    have hh : (conicQ * (DirectSum.decompose H3 g k : Poly3)).IsHomogeneous (2 + k) :=
      conicQ_homog.mul (DirectSum.decompose H3 g k).2
    rw [MvPolynomial.homogeneousComponent_of_mem hh]
    split_ifs <;> first | rfl | (exfalso; omega)
  by_cases hn : 2 ≤ n
  · refine ⟨(DirectSum.decompose H3 g (n - 2) : Poly3), ?_⟩
    conv_lhs => rw [hsum, Finset.mul_sum, map_sum]
    simp only [hcomp]
    by_cases hmem : n - 2 ∈ (DirectSum.decompose H3 g).support
    · rw [Finset.sum_eq_single (n - 2)]
      · rw [if_pos (by omega)]
      · intro k _ hk; rw [if_neg (by omega)]
      · intro h; exact absurd hmem h
    · have hsz : (∑ k ∈ (DirectSum.decompose H3 g).support,
          if 2 + k = n then conicQ * (DirectSum.decompose H3 g k : Poly3) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => if_neg (fun he : 2 + k = n => hmem ((show k = n - 2 by omega) ▸ hk))
      have h0 : DirectSum.decompose H3 g (n - 2) = 0 := DFinsupp.notMem_support_iff.mp hmem
      rw [hsz, h0, Submodule.coe_zero, mul_zero]
  · refine ⟨0, ?_⟩
    rw [mul_zero]
    conv_lhs => rw [hsum, Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun k _ => (hcomp k).trans (if_neg (by omega))

def mkSCHomog (n : ℕ) : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n →ₗ[ℝ] AC n :=
  LinearMap.restrict mkSC.toLinearMap (fun x hx => ⟨x, hx, rfl⟩)

def decomposeSCPre : Poly3 →ₗ[ℝ] DirectSum ℕ (fun n => AC n) :=
  (DirectSum.lmap mkSCHomog).comp
    (DirectSum.decomposeLinearEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)).toLinearMap

lemma decomposeSCPre_zero {f : Poly3} (hf : f ∈ conicIdeal) : decomposeSCPre f = 0 := by
  ext n : 2
  change mkSC ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) f n :
      MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n) : Poly3) = 0
  have heq : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) f n :
      MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n) : Poly3) =
      MvPolynomial.homogeneousComponent n f := by
    have hsum : f = ∑ i ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent i f :=
      (MvPolynomial.sum_homogeneousComponent f).symm
    conv_lhs => rw [hsum]
    change (((DirectSum.decomposeLinearEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)) _ n : _) : Poly3) = _
    rw [map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    have hterm (i : ℕ) : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)
        (MvPolynomial.homogeneousComponent i f) n : _) : Poly3) =
        if i = n then MvPolynomial.homogeneousComponent n f else 0 := by
      by_cases hin : i = n
      · subst hin
        rw [if_pos rfl, DirectSum.decompose_of_mem_same _
          (MvPolynomial.homogeneousComponent_isHomogeneous i f)]
      · rw [if_neg hin, DirectSum.decompose_of_mem_ne _
          (MvPolynomial.homogeneousComponent_isHomogeneous i f) hin]
    have hterm' (i : ℕ) : (((DirectSum.decomposeLinearEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)) (MvPolynomial.homogeneousComponent i f) n : _) : Poly3) = if i = n then MvPolynomial.homogeneousComponent n f else 0 := hterm i
    rw [Finset.sum_congr rfl fun i _ => hterm' i, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (MvPolynomial.homogeneousComponent_eq_zero' n f fun d hd hdn =>
        h (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdn ▸ MvPolynomial.le_totalDegree hd)))).symm
  rw [heq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (homogComp_mem_conicIdeal hf n)

def decomposeSCLin : SC →ₗ[ℝ] DirectSum ℕ (fun n => AC n) where
  toFun := Quotient.lift (fun f : Poly3 => decomposeSCPre f) (fun a b hab => by
    have hmem : a - b ∈ conicIdeal := Ideal.Quotient.eq.mp (Quotient.sound hab)
    exact sub_eq_zero.mp ((map_sub decomposeSCPre a b).symm.trans (decomposeSCPre_zero hmem)))
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact map_add decomposeSCPre a b
  map_smul' r x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact map_smul decomposeSCPre r a

instance instGradedAlgebraAC : GradedAlgebra AC where
  decompose' := decomposeSCLin
  left_inv x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (DirectSum.coeAddMonoidHom AC) (decomposeSCLin (mkSC f)) = mkSC f
    have hnat : ∀ d : DirectSum ℕ (fun n => MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n),
        (DirectSum.coeAddMonoidHom AC) (DirectSum.lmap mkSCHomog d) =
        mkSC ((DirectSum.coeAddMonoidHom (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)) d) := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => simp
      | of n y => simp [mkSCHomog]; rfl
      | add d₁ d₂ h₁ h₂ => simp [map_add, h₁, h₂]
    exact (hnat _).trans (congr_arg mkSC
      ((DirectSum.coeAddMonoidHom_eq_dfinsuppSum _ _).trans
        (DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) f)))
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | add d₁ d₂ h₁ h₂ =>
      change decomposeSCLin _ = _
      rw [map_add, map_add, h₁, h₂]
    | of n y =>
      rcases y with ⟨_, ⟨a, ha, rfl⟩⟩
      have h1 : decomposeSCLin ((DirectSum.coeAddMonoidHom AC)
          (DirectSum.of (fun i => AC i) n ⟨mkSC.toLinearMap a, ⟨a, ha, rfl⟩⟩)) =
          DirectSum.lmap mkSCHomog
            (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) a) := by
        rw [DirectSum.coeAddMonoidHom_of]; rfl
      refine h1.trans ?_
      rw [DirectSum.decompose_of_mem (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) ha,
        DirectSum.lmap_of]
      rfl

instance instFiniteTypeAC : Algebra.FiniteType (AC 0) SC := by
  classical
  refine ⟨⟨Finset.univ.image (fun i : Fin 3 => mkSC (MvPolynomial.X i)), ?_⟩⟩
  rw [eq_top_iff]
  rintro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  suffices ∀ g : Poly3, mkSC g ∈ Algebra.adjoin (AC 0)
      (↑(Finset.univ.image (fun i : Fin 3 => mkSC (MvPolynomial.X i))) : Set SC) from this f
  intro g
  induction g using MvPolynomial.induction_on with
  | C r =>
    have hmem : mkSC (MvPolynomial.C r) ∈ AC 0 :=
      ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin 3) r, rfl⟩
    exact Subalgebra.algebraMap_mem _ (⟨mkSC (MvPolynomial.C r), hmem⟩ : AC 0)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

abbrev AP : ℕ → Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℝ

instance instFiniteTypeAP : Algebra.FiniteType (AP 0) (MvPolynomial (Fin 2) ℝ) := by
  classical
  refine ⟨⟨Finset.univ.image (fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ)), ?_⟩⟩
  rw [eq_top_iff]
  suffices ∀ g : MvPolynomial (Fin 2) ℝ, g ∈ Algebra.adjoin (AP 0)
      (↑(Finset.univ.image (fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ))) : Set _) from
    fun f _ => this f
  intro g
  induction g using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩ : AP 0)
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Ring isomorphisms `ℝ ≃+* AC 0` and `ℝ ≃+* AP 0`. -/
def realToAC0 : ℝ ≃+* AC 0 :=
  RingEquiv.ofBijective
    (RingHom.mk (MonoidHom.mk (OneHom.mk
      (fun r : ℝ => (⟨mkSC (MvPolynomial.C r), MvPolynomial.C r,
        MvPolynomial.isHomogeneous_C _ r, rfl⟩ : AC 0))
      (Subtype.ext (map_one mkSC)))
      (fun r s => Subtype.ext (by simp [map_mul])))
      (Subtype.ext (by simp))
      (fun r s => Subtype.ext (by simp [map_add])))
    ⟨fun r s h => by
      have h0 : MvPolynomial.C (r - s) ∈ conicIdeal := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have := congr_arg Subtype.val h
        change mkSC (MvPolynomial.C r) = mkSC (MvPolynomial.C s) at this
        change mkSC (MvPolynomial.C (r - s)) = 0; rw [map_sub, map_sub, sub_eq_zero]; exact this
      have hc := homogComp_mem_conicIdeal h0 0
      rw [conicIdeal, Ideal.mem_span_singleton] at hc
      obtain ⟨g, hg⟩ := hc
      have hev := congr_arg (MvPolynomial.eval (0 : Fin 3 → ℝ)) hg
      have hC0 : MvPolynomial.homogeneousComponent 0 (MvPolynomial.C (r - s) : Poly3) =
          MvPolynomial.C (r - s) :=
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ (r - s))
          |>.trans (if_pos rfl)
      rw [hC0, map_mul, MvPolynomial.eval_C] at hev
      have hq0 : MvPolynomial.eval (0 : Fin 3 → ℝ) conicQ = 0 := by simp [conicQ]
      rw [hq0, zero_mul] at hev
      linarith,
     fun ⟨_, f, hf, rfl⟩ => by
      change f.IsHomogeneous 0 at hf
      refine ⟨MvPolynomial.coeff 0 f, Subtype.ext ?_⟩
      change mkSC (MvPolynomial.C (MvPolynomial.coeff 0 f)) = mkSC f
      congr 1; ext m
      rw [MvPolynomial.coeff_C]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [if_neg (Ne.symm hm)]
        by_contra hne
        have hd := hf (Ne.symm hne)
        have : m = 0 := Finsupp.support_eq_empty.mp (by
          ext i; simp only [Finsupp.mem_support_iff, Finset.notMem_empty, iff_false, not_not]
          have : ∑ j : Fin 3, m j = 0 := isHomog_deg hf (Ne.symm hne)
          exact Finset.sum_eq_zero_iff.mp this i (Finset.mem_univ i))
        exact hm this⟩

def realToAP0 : ℝ ≃+* AP 0 :=
  RingEquiv.ofBijective
    (RingHom.mk (MonoidHom.mk (OneHom.mk
      (fun r : ℝ => (⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩ : AP 0)) rfl)
      (fun r s => Subtype.ext (map_mul MvPolynomial.C r s)))
      (Subtype.ext (map_zero MvPolynomial.C))
      (fun r s => Subtype.ext (map_add MvPolynomial.C r s)))
    ⟨fun r s h => MvPolynomial.C_injective _ _ (congr_arg Subtype.val h),
     fun ⟨f, hf⟩ => by
      change f.IsHomogeneous 0 at hf
      refine ⟨MvPolynomial.coeff 0 f, Subtype.ext ?_⟩
      change MvPolynomial.C (MvPolynomial.coeff 0 f) = f
      ext m; rw [MvPolynomial.coeff_C]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [if_neg (Ne.symm hm)]
        by_contra hne
        have hd : ∑ j : Fin 2, m j = 0 := isHomog_deg hf (Ne.symm hne)
        exact hm (Finsupp.ext fun i => Finset.sum_eq_zero_iff.mp hd i (Finset.mem_univ i))⟩

/-- The smooth projective conic `C = Proj AC`, projective line `P = Proj AP`,
and smooth projective surface `X = C ×_ℝ ℙ¹_ℝ`. -/
abbrev conicScheme : Scheme.{0} := Proj AC
abbrev p1Scheme : Scheme.{0} := Proj AP

def fC : conicScheme ⟶ Spec (.of ℝ) :=
  Proj.toSpecZero AC ≫ Spec.map (CommRingCat.ofHom realToAC0.toRingHom)

def fP : p1Scheme ⟶ Spec (.of ℝ) :=
  Proj.toSpecZero AP ≫ Spec.map (CommRingCat.ofHom realToAP0.toRingHom)

instance instIsIsoSpecRealToAC0 : IsIso (Spec.map (CommRingCat.ofHom realToAC0.toRingHom)) :=
  ⟨Spec.map (CommRingCat.ofHom realToAC0.symm.toRingHom),
    by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x => realToAC0.apply_symm_apply x))).trans (Spec.map_id _),
    by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x => realToAC0.symm_apply_apply x))).trans (Spec.map_id _)⟩

instance instIsIsoSpecRealToAP0 : IsIso (Spec.map (CommRingCat.ofHom realToAP0.toRingHom)) :=
  ⟨Spec.map (CommRingCat.ofHom realToAP0.symm.toRingHom),
    by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x => realToAP0.apply_symm_apply x))).trans (Spec.map_id _),
    by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x => realToAP0.symm_apply_apply x))).trans (Spec.map_id _)⟩

instance instIsProperFC : IsProper fC := by
  unfold fC conicScheme; infer_instance
instance instIsProperFP : IsProper fP := by
  unfold fP p1Scheme; infer_instance

def surfaceX : Scheme.{0} := pullback fC fP
def fX : surfaceX ⟶ Spec (.of ℝ) := pullback.fst fC fP ≫ fC

lemma surfaceX_isProper : IsProper fX := by
  unfold fX surfaceX; infer_instance

/-. ### Section 4C: Explicit degree-0 homogeneous localization isomorphisms for `C` and `ℙ¹` -/

def cX (i : Fin 3) : SC := mkSC (MvPolynomial.X i)

lemma cX_mem (i : Fin 3) : cX i ∈ AC 1 :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℝ i, rfl⟩

lemma cX_mul_mem : cX 0 * cX 1 ∈ AC 2 :=
  SetLike.mul_mem_graded (cX_mem 0) (cX_mem 1)

def pY (i : Fin 2) : MvPolynomial (Fin 2) ℝ := MvPolynomial.X i

lemma pY_mem (i : Fin 2) : pY i ∈ AP 1 := MvPolynomial.isHomogeneous_X ℝ i

lemma pY_mul_mem : pY 0 * pY 1 ∈ AP 2 :=
  SetLike.mul_mem_graded (pY_mem 0) (pY_mem 1)

lemma conic_cover :
    Proj.basicOpen AC (cX 0) ⊔ Proj.basicOpen AC (cX 1) = ⊤ := by
  rw [eq_top_iff]
  rintro p _
  by_contra hp
  simp only [TopologicalSpace.Opens.mem_sup, not_or] at hp
  have h0 : cX 0 ∈ p.asHomogeneousIdeal := by
    exact Set.notMem_compl_iff.mp hp.1
  have h1 : cX 1 ∈ p.asHomogeneousIdeal := by
    exact Set.notMem_compl_iff.mp hp.2
  have hrel : cX 0 ^ 2 + cX 1 ^ 2 + cX 2 ^ 2 = 0 := by
    change mkSC conicQ = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h2sq : cX 2 ^ 2 ∈ p.asHomogeneousIdeal.toIdeal := by
    have : cX 2 ^ 2 = -(cX 0 * cX 0 + cX 1 * cX 1) := by linear_combination hrel
    rw [this]
    exact Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h0) (Ideal.mul_mem_left _ _ h1))
  have h2 : cX 2 ∈ p.asHomogeneousIdeal.toIdeal := p.isPrime.mem_of_pow_mem 2 h2sq
  apply p.not_irrelevant_le
  intro x hx
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hx
  have hmem_deg : ∀ n : ℕ, 0 < n → ∀ y ∈ AC n, y ∈ p.asHomogeneousIdeal.toIdeal := by
    rintro n hn _ ⟨f, hf, rfl⟩
    change f.IsHomogeneous n at hf
    rw [f.as_sum, map_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hdeg : ∑ i : Fin 3, m i = n := isHomog_deg hf (MvPolynomial.mem_support_iff.mp hm)
    obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin 3)), 0 < m i := by
      by_contra hall; push Not at hall
      have : ∑ i : Fin 3, m i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i (Finset.mem_univ i))
      omega
    have hci : cX i ^ m i ∈ p.asHomogeneousIdeal.toIdeal := by
      refine Ideal.pow_mem_of_mem _ ?_ _ hi; fin_cases i <;> assumption
    change mkSC _ ∈ _; rw [MvPolynomial.monomial_eq, map_mul mkSC, Finsupp.prod, map_prod mkSC]
    refine Ideal.mul_mem_left _ _ ?_
    classical
    have him : i ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
    simp only [map_pow mkSC]; rw [← Finset.mul_prod_erase m.support (fun j => mkSC (MvPolynomial.X j) ^ m j) him, mul_comm]
    exact Ideal.mul_mem_left _ _ hci
  classical
  rw [← DirectSum.sum_support_decompose AC x]
  refine Ideal.sum_mem _ fun n _ => ?_
  cases n with
  | zero =>
    change ((DirectSum.decompose AC x 0 : AC 0) : SC) ∈ p.asHomogeneousIdeal.toIdeal
    have h0 : ((DirectSum.decompose AC x 0 : AC 0) : SC) = 0 := hx
    rw [h0]; exact Submodule.zero_mem _
  | succ n => exact hmem_deg (n + 1) (Nat.succ_pos n) _ (DirectSum.decompose AC x (n + 1)).2

lemma p1_cover :
    Proj.basicOpen AP (pY 0) ⊔ Proj.basicOpen AP (pY 1) = ⊤ := by
  rw [eq_top_iff]
  rintro p _
  by_contra hp
  simp only [TopologicalSpace.Opens.mem_sup, not_or] at hp
  have h0 : pY 0 ∈ p.asHomogeneousIdeal.toIdeal := by
    exact Set.notMem_compl_iff.mp hp.1
  have h1 : pY 1 ∈ p.asHomogeneousIdeal.toIdeal := by
    exact Set.notMem_compl_iff.mp hp.2
  apply p.not_irrelevant_le
  intro f hf
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hf
  have hmem_deg : ∀ n : ℕ, 0 < n → ∀ g ∈ AP n, g ∈ p.asHomogeneousIdeal.toIdeal := by
    intro n hn g hg
    change g.IsHomogeneous n at hg
    rw [g.as_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hdeg : ∑ i : Fin 2, m i = n := isHomog_deg hg (MvPolynomial.mem_support_iff.mp hm)
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, 0 < m i := by
      by_contra hall; push Not at hall
      have : ∑ i : Fin 2, m i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
      omega
    have hpi : MvPolynomial.X i ^ m i ∈ p.asHomogeneousIdeal.toIdeal := by
      refine Ideal.pow_mem_of_mem _ ?_ _ hi; fin_cases i <;> assumption
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    refine Ideal.mul_mem_left _ _ ?_
    have him : i ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
    classical
    rw [← Finset.mul_prod_erase m.support (fun j => (MvPolynomial.X j : MvPolynomial (Fin 2) ℝ) ^ m j) him, mul_comm]
    exact Ideal.mul_mem_left _ _ hpi
  classical
  rw [← DirectSum.sum_support_decompose AP f]
  refine Ideal.sum_mem _ fun n _ => ?_
  cases n with
  | zero =>
    have h0 : ((DirectSum.decompose AP f 0 : AP 0) : MvPolynomial (Fin 2) ℝ) = 0 := hf
    rw [h0]; exact Submodule.zero_mem _
  | succ n => exact hmem_deg (n + 1) (Nat.succ_pos n) _ (DirectSum.decompose AP f (n + 1)).2

/-- Ring equivalences `Away AC (cX a) ≃+* ConicAlg ℝ` and `Away AC (cX 0 * cX 1) ≃+* ConicOv ℝ`. -/
def scEvalChart (a : Bool) : SC →+* ConicAlg ℝ :=
  Ideal.Quotient.lift conicIdeal
    (MvPolynomial.eval₂Hom (conicC ℝ)
      (if a then ![conicU ℝ, 1, conicV ℝ] else ![1, conicU ℝ, conicV ℝ]))
    (fun f hf => by
      rw [conicIdeal, Ideal.mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      rw [map_mul]
      suffices MvPolynomial.eval₂Hom (conicC ℝ)
          (if a then ![conicU ℝ, 1, conicV ℝ] else ![1, conicU ℝ, conicV ℝ]) conicQ = 0 by
        rw [this, zero_mul]
      cases a <;> simp only [conicQ, Bool.false_eq_true, ↓reduceIte, map_add, map_pow,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, one_pow]
      · exact conic_rel ℝ
      · change (conicU ℝ) ^ 2 + 1 + (conicV ℝ) ^ 2 = 0; linear_combination conic_rel ℝ)

def mkRingEquiv {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : S →+* R)
    (hgf : g.comp f = RingHom.id R) (hfg : f.comp g = RingHom.id S) : R ≃+* S :=
  { f with
    invFun := g
    left_inv := fun x => congr_fun (congr_arg DFunLike.coe hgf) x
    right_inv := fun y => congr_fun (congr_arg DFunLike.coe hfg) y }

lemma powers_pow {A : Type} [CommRing A] (x : A) (m : ℕ) :
    (⟨x, 1, pow_one x⟩ : Submonoid.powers x) ^ m = ⟨x ^ m, m, rfl⟩ :=
  Subtype.ext (by simp)

lemma lift_away_mk_iff {A B : Type} [CommRing A] [CommRing B] {x : A} {f : A →+* B}
    {hx : IsUnit (f x)} {a : A} {s : Submonoid.powers x} {b : B} :
    IsLocalization.Away.lift (S := Localization.Away x) x hx (Localization.mk a s) = b ↔
      f a = f s.1 * b := by
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]

lemma lift_away_one {A B : Type} [CommRing A] [CommRing B] {x : A} {f : A →+* B}
    {hx : IsUnit (f x)} {a : A} :
    IsLocalization.Away.lift (S := Localization.Away x) x hx (Localization.mk a 1) = f a :=
  lift_away_mk_iff.mpr (by simp)

lemma single_eq_CT {R : Type} [CommRing R] (n : ℤ) (r : R) :
    (AddMonoidAlgebra.single n r : LaurentPolynomial R) =
      LaurentPolynomial.C r * LaurentPolynomial.T n := by
  rw [← LaurentPolynomial.single_eq_C, LaurentPolynomial.T, AddMonoidAlgebra.single_mul_single,
    zero_add, mul_one]

lemma scEvalChart_unit (a : Bool) : IsUnit (scEvalChart a (if a then cX 1 else cX 0)) := by
  have h : scEvalChart a (if a then cX 1 else cX 0) = 1 := by
    cases a <;> simp [cX, mkSC, scEvalChart]
  rw [h]; exact isUnit_one

def awayCEquiv (a : Bool) :
    HomogeneousLocalization.Away AC (if a then cX 1 else cX 0) ≃+* ConicAlg ℝ := by
  let x : SC := if a then cX 1 else cX 0
  have hx1 : x ∈ AC 1 := by cases a <;> exact cX_mem _
  have hevx : scEvalChart a x = 1 := by
    cases a <;> simp [x, cX, mkSC, scEvalChart]
  let toLoc : Localization.Away x →+* ConicAlg ℝ :=
    IsLocalization.Away.lift x (scEvalChart_unit a)
  let valHom : HomogeneousLocalization.Away AC x →+* Localization.Away x :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
  let fwd : HomogeneousLocalization.Away AC x →+* ConicAlg ℝ := toLoc.comp valHom
  let mkRat (y : SC) (hy : y ∈ AC 1) : HomogeneousLocalization.Away AC x :=
    HomogeneousLocalization.mk ⟨1, ⟨y, hy⟩, ⟨x, hx1⟩, ⟨1, pow_one x⟩⟩
  let uElt : HomogeneousLocalization.Away AC x := mkRat (if a then cX 0 else cX 1)
    (by cases a <;> exact cX_mem _)
  let vElt : HomogeneousLocalization.Away AC x := mkRat (cX 2) (cX_mem 2)
  let bwd : ConicAlg ℝ →+* HomogeneousLocalization.Away AC x :=
    AdjoinRoot.lift (Polynomial.eval₂RingHom
      ((HomogeneousLocalization.fromZeroRingHom AC (.powers x)).comp realToAC0.toRingHom) uElt)
      vElt (by
        dsimp only [conicModPoly]; rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow,
          coe_eval₂RingHom, eval₂_X]
        apply HomogeneousLocalization.val_injective
        have hrel : cX 0 ^ 2 + cX 1 ^ 2 + cX 2 ^ 2 = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simp only [uElt, vElt, mkRat, HomogeneousLocalization.val_add,
          HomogeneousLocalization.val_pow, HomogeneousLocalization.val_one,
          HomogeneousLocalization.val_zero, HomogeneousLocalization.val_mk,
          Localization.mk_pow, ← Localization.mk_one, Localization.add_mk]
        rw [← Localization.mk_zero 1]; apply Localization.mk_eq_mk_iff.mpr; rw [Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        cases a <;> simp only [x, Bool.false_eq_true, ↓reduceIte, OneMemClass.coe_one,
          SubmonoidClass.coe_pow, mul_zero, one_mul, mul_one]
        · linear_combination cX 0 ^ 2 * hrel
        · linear_combination cX 1 ^ 2 * hrel)
  exact mkRingEquiv fwd bwd (by
    apply RingHom.ext; intro z
    obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ :=
      HomogeneousLocalization.mk_surjective z
    change _ ^ k = den at hk
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    by_cases hxk : x ^ k = 0
    · have := HomogeneousLocalization.subsingleton AC (x := .powers x) ⟨k, hxk⟩
      exact Subsingleton.elim _ _
    have hdk : d = k := DirectSum.degree_eq_of_mem_mem AC hden
      (by rw [← hk]; simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k hx1)
      (by rw [← hk]; exact hxk)
    subst d
    have hfwd_mk : fwd (HomogeneousLocalization.mk ⟨k, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩) =
        scEvalChart a num := by
      have hden_ev : scEvalChart a den = 1 := by rw [← hk, map_pow, hevx, one_pow]
      simp only [fwd, toLoc, RingHom.coe_comp, Function.comp_apply]
      change IsLocalization.Away.lift x _ (Localization.mk num (⟨den, k, hk⟩ : Submonoid.powers _)) = _
      rw [lift_away_mk_iff]; simp [hden_ev]
    rw [hfwd_mk]
    apply HomogeneousLocalization.val_injective
    have hval_u : uElt.val = Localization.mk (if a then cX 0 else cX 1) (⟨x, 1, pow_one x⟩ : Submonoid.powers x) := rfl
    have hval_v : vElt.val = Localization.mk (cX 2) (⟨x, 1, pow_one x⟩ : Submonoid.powers x) := rfl
    have hbwd_eval : ∀ (m : Fin 3 →₀ ℕ) (r : ℝ),
        (bwd (scEvalChart a (mkSC (MvPolynomial.monomial m r)))).val =
        Localization.mk (mkSC (MvPolynomial.monomial m r))
          (⟨x ^ (m 0 + m 1 + m 2), m 0 + m 1 + m 2, rfl⟩ : Submonoid.powers x) := by
      intro m r
      have hbwd_r : (bwd (conicC ℝ r)).val = Localization.mk (mkSC (MvPolynomial.C r)) 1 := by
        simp only [bwd, conicC, RingHom.coe_comp, Function.comp_apply, AdjoinRoot.lift_of,
          coe_eval₂RingHom, eval₂_C]
        rfl
      have hbwd_u : (bwd (conicU ℝ)).val = uElt.val := by simp [bwd, conicU]
      have hbwd_v : (bwd (conicV ℝ)).val = vElt.val := by simp [bwd, conicV]
      have hfp (m : Fin 3 →₀ ℕ) : (m.prod fun i e => (MvPolynomial.X i : Poly3) ^ e) = ∏ i : Fin 3, MvPolynomial.X i ^ m i := Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
      rw [MvPolynomial.monomial_eq, hfp, map_mul, map_prod, Fin.prod_univ_three, map_mul, map_mul,
        map_mul, map_pow, map_pow, map_pow]
      have hv2 (x0 x1 x2 : ConicAlg ℝ) : ![x0, x1, x2] 2 = x2 := rfl
      have hval_mul (p q : HomogeneousLocalization.Away AC x) : (p * q).val = p.val * q.val :=
        HomogeneousLocalization.val_mul p q
      have hval_pow (p : HomogeneousLocalization.Away AC x) (n : ℕ) : (p ^ n).val = p.val ^ n :=
        HomogeneousLocalization.val_pow p n
      have hval_one : (1 : HomogeneousLocalization.Away AC x).val = Localization.mk 1 1 := rfl
      cases a <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, scEvalChart, mkSC, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.lift_mk, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, Fin.isValue,
          map_mul, map_pow, one_pow, mul_one, one_mul]
        rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul,
          HomogeneousLocalization.val_pow, HomogeneousLocalization.val_pow,
          hbwd_r, hbwd_u, hbwd_v, hval_u, hval_v,
          Localization.mk_pow, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul]
        apply Localization.mk_eq_mk_iff.mpr; rw [Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, Submonoid.coe_mul, SubmonoidClass.coe_pow, one_mul]
        dsimp only [x, cX, mkSC, Ideal.Quotient.mkₐ_eq_mk]
        simp only [Bool.false_eq_true, ↓reduceIte, pow_add]; ring
    rcases hnum with ⟨f, hf, rfl⟩
    change f.IsHomogeneous k at hf
    rw [HomogeneousLocalization.val_mk]
    conv_lhs => rw [f.as_sum]
    have hval_sum {ι : Type} (s : Finset ι) (g : ι → HomogeneousLocalization.Away AC x) :
        (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val :=
      map_sum valHom g s
    simp only [map_sum, hval_sum]
    conv_rhs => arg 1; arg 2; rw [f.as_sum]
    rw [map_sum]
    have hsum_loc : ∀ s : Finset (Fin 3 →₀ ℕ),
        (∀ m ∈ s, m 0 + m 1 + m 2 = k) →
        (∑ m ∈ s, Localization.mk (mkSC (MvPolynomial.monomial m (f.coeff m)))
          ((⟨x ^ k, k, rfl⟩ : Submonoid.powers x) : Submonoid.powers x)) =
        Localization.mk (∑ m ∈ s, mkSC (MvPolynomial.monomial m (f.coeff m)))
          (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert m s hms ih =>
        rw [Finset.sum_insert hms, Finset.sum_insert hms,
          ih (fun m' hm' => hs m' (Finset.mem_insert_of_mem hm')), Localization.add_mk_self]
    have hdeg_m : ∀ m ∈ f.support, m 0 + m 1 + m 2 = k := by
      intro m hm
      simpa [Fin.sum_univ_three] using isHomog_deg hf (MvPolynomial.mem_support_iff.mp hm)
    calc
      ∑ m ∈ f.support, (bwd (scEvalChart a (mkSC (MvPolynomial.monomial m (f.coeff m))))).val
        = ∑ m ∈ f.support, Localization.mk (mkSC (MvPolynomial.monomial m (f.coeff m)))
            (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hbwd_eval, hdeg_m m hm]
      _ = Localization.mk (∑ m ∈ f.support, mkSC (MvPolynomial.monomial m (f.coeff m)))
            (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) := hsum_loc f.support hdeg_m
      _ = Localization.mk (∑ m ∈ f.support, mkSC (MvPolynomial.monomial m (f.coeff m)))
            (⟨den, k, hk⟩ : Submonoid.powers _) := by exact congr_arg (Localization.mk _) (Subtype.ext (show _ = den from hk))
  ) (by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, bwd,
          AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_C]
        change toLoc (Localization.mk (mkSC (MvPolynomial.C r)) 1) = conicC ℝ r
        rw [lift_away_one]
        have hmk : (algebraMap ℝ SC r) = Ideal.Quotient.mk conicIdeal (MvPolynomial.C r) := rfl
        cases a <;> simp [scEvalChart, hmk, conicC]
      · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, bwd,
          AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_X]
        change toLoc (Localization.mk (if a then cX 0 else cX 1) (⟨x, 1, pow_one x⟩ : Submonoid.powers x)) = conicU ℝ
        rw [lift_away_mk_iff]; simp [hevx]
        cases a <;> simp [scEvalChart, cX, mkSC, conicU]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, bwd,
        AdjoinRoot.lift_root]
      change toLoc (Localization.mk (cX 2) (⟨x, 1, pow_one x⟩ : Submonoid.powers x)) = conicV ℝ
      rw [lift_away_mk_iff]; simp [hevx]
      cases a <;> simp [scEvalChart, cX, mkSC, conicV])

def scEvalOv : SC →+* ConicOv ℝ :=
  Ideal.Quotient.lift conicIdeal
    (MvPolynomial.eval₂Hom ((AdjoinRoot.of (conicOvModPoly ℝ)).comp LaurentPolynomial.C)
      ![1, ovU ℝ, ovV ℝ])
    (fun f hf => by
      rw [conicIdeal, Ideal.mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      rw [map_mul]
      have h0 : MvPolynomial.eval₂Hom
          ((AdjoinRoot.of (conicOvModPoly ℝ)).comp LaurentPolynomial.C)
          ![1, ovU ℝ, ovV ℝ] conicQ = 0 := by
        simp only [conicQ, map_add, map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_pow]
        exact ov_rel ℝ
      rw [h0, zero_mul])

lemma scEvalOv_unit : IsUnit (scEvalOv (cX 0 * cX 1)) := by
  have h : scEvalOv (cX 0 * cX 1) = ovU ℝ := by simp [cX, mkSC, scEvalOv]
  rw [h]; exact IsUnit.of_mul_eq_one (ovUInv ℝ) (ovU_mul_inv ℝ)

def awayCOvEquiv :
    HomogeneousLocalization.Away AC (cX 0 * cX 1) ≃+* ConicOv ℝ := by
  let x : SC := cX 0 * cX 1
  have hx2 : x ∈ AC 2 := cX_mul_mem
  have hevx : scEvalOv x = ovU ℝ := by simp [x, cX, mkSC, scEvalOv]
  have hux : IsUnit (scEvalOv x) := by
    rw [hevx]; exact IsUnit.of_mul_eq_one (ovUInv ℝ) (ovU_mul_inv ℝ)
  let toLoc : Localization.Away x →+* ConicOv ℝ := IsLocalization.Away.lift x scEvalOv_unit
  let valHom : HomogeneousLocalization.Away AC x →+* Localization.Away x :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
  let fwd : HomogeneousLocalization.Away AC x →+* ConicOv ℝ := toLoc.comp valHom
  let uElt : HomogeneousLocalization.Away AC x :=
    HomogeneousLocalization.mk ⟨2, ⟨cX 1 ^ 2, by simpa using SetLike.pow_mem_graded 2 (cX_mem 1)⟩,
      ⟨x, hx2⟩, ⟨1, pow_one x⟩⟩
  let uiElt : HomogeneousLocalization.Away AC x :=
    HomogeneousLocalization.mk ⟨2, ⟨cX 0 ^ 2, by simpa using SetLike.pow_mem_graded 2 (cX_mem 0)⟩,
      ⟨x, hx2⟩, ⟨1, pow_one x⟩⟩
  let vElt : HomogeneousLocalization.Away AC x :=
    HomogeneousLocalization.mk ⟨2, ⟨cX 1 * cX 2, SetLike.mul_mem_graded (cX_mem 1) (cX_mem 2)⟩,
      ⟨x, hx2⟩, ⟨1, pow_one x⟩⟩
  have hu_inv : uElt * uiElt = 1 := by
    apply HomogeneousLocalization.val_injective
    simp only [uElt, uiElt, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      HomogeneousLocalization.val_mk, Localization.mk_mul]
    rw [← Localization.mk_one]; apply Localization.mk_eq_mk_iff.mpr; rw [Localization.r_iff_exists]
    refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, mul_one, x]; ring
  let uUnit : (HomogeneousLocalization.Away AC x)ˣ :=
    ⟨uElt, uiElt, hu_inv, (mul_comm uiElt uElt).trans hu_inv⟩
  let cHom : ℝ →+* HomogeneousLocalization.Away AC x :=
    (HomogeneousLocalization.fromZeroRingHom AC (.powers x)).comp realToAC0.toRingHom
  let lHom : LaurentPolynomial ℝ →+* HomogeneousLocalization.Away AC x :=
    AddMonoidAlgebra.liftNCRingHom cHom
      (MonoidHom.mk (OneHom.mk (fun n : Multiplicative ℤ => ((uUnit ^ n.toAdd : _) : _)) (by simp))
        (fun m n => by dsimp only; rw [toAdd_mul, _root_.zpow_add, Units.val_mul]))
      (fun _ _ => Commute.all _ _)
  let bwd : ConicOv ℝ →+* HomogeneousLocalization.Away AC x :=
    AdjoinRoot.lift lHom vElt (by
      have hlT1 : lHom (LaurentPolynomial.T 1) = uElt := by
        rw [LaurentPolynomial.T]
        exact (AddMonoidAlgebra.liftNC_single _ _ (1 : ℤ) (1 : ℝ)).trans (by simp [uUnit])
      dsimp only [conicOvModPoly]; rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow, hlT1]
      apply HomogeneousLocalization.val_injective
      have hrel : cX 0 ^ 2 + cX 1 ^ 2 + cX 2 ^ 2 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp only [uElt, vElt, HomogeneousLocalization.val_add, HomogeneousLocalization.val_pow,
        HomogeneousLocalization.val_one, HomogeneousLocalization.val_zero,
        HomogeneousLocalization.val_mk, Localization.mk_pow, ← Localization.mk_one,
        Localization.add_mk]
      rw [← Localization.mk_zero 1]; apply Localization.mk_eq_mk_iff.mpr; rw [Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, Submonoid.coe_mul,
        SubmonoidClass.coe_pow, one_mul, mul_one, mul_zero, x]
      linear_combination cX 0 ^ 2 * cX 1 ^ 4 * hrel)
  have hlC (r : ℝ) : bwd (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.C r)) = cHom r := by
    simp only [bwd, AdjoinRoot.lift_of, lHom, ← LaurentPolynomial.single_eq_C]
    exact (AddMonoidAlgebra.liftNC_single _ _ (0 : ℤ) r).trans (by simp)
  have hlU : bwd (ovU ℝ) = uElt := by
    simp only [bwd, ovU, AdjoinRoot.lift_of, lHom, LaurentPolynomial.T]
    exact (AddMonoidAlgebra.liftNC_single _ _ (1 : ℤ) (1 : ℝ)).trans (by simp [uUnit])
  have hlUi : bwd (ovUInv ℝ) = uiElt := by
    simp only [bwd, ovUInv, AdjoinRoot.lift_of, lHom, LaurentPolynomial.T]
    exact (AddMonoidAlgebra.liftNC_single _ _ (-1 : ℤ) (1 : ℝ)).trans (by simp [uUnit])
  have hlV : bwd (ovV ℝ) = vElt := by simp [bwd, ovV]
  have hfwd_u : fwd uElt = ovU ℝ := by
    change toLoc (Localization.mk (cX 1 ^ 2) (⟨x, 1, pow_one x⟩ : Submonoid.powers x)) = ovU ℝ
    rw [lift_away_mk_iff]; simp [map_pow,  hevx]
    simp [scEvalOv, cX, mkSC, sq]
  have hfwd_ui : fwd uiElt = ovUInv ℝ := by
    change toLoc (Localization.mk (cX 0 ^ 2) (⟨x, 1, pow_one x⟩ : Submonoid.powers x)) = ovUInv ℝ
    rw [lift_away_mk_iff]; simp [map_pow,  hevx, ovU_mul_inv]
    simp [scEvalOv, cX, mkSC]
  have hfwd_v : fwd vElt = ovV ℝ := by
    change toLoc (Localization.mk (cX 1 * cX 2) (⟨x, 1, pow_one x⟩ : Submonoid.powers x)) = ovV ℝ
    rw [lift_away_mk_iff]; simp [hevx]
    simp [scEvalOv, cX, mkSC]
  exact mkRingEquiv fwd bwd (by
    apply RingHom.ext; intro z
    obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ :=
      HomogeneousLocalization.mk_surjective z
    change _ ^ k = den at hk
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    by_cases hxk : x ^ k = 0
    · have := HomogeneousLocalization.subsingleton AC (x := .powers x) ⟨k, hxk⟩
      exact Subsingleton.elim _ _
    have hdk : d = 2 * k := by
      apply DirectSum.degree_eq_of_mem_mem AC hden
      · rw [← hk]; convert SetLike.pow_mem_graded k hx2; simp [smul_eq_mul, mul_comm]
      · rwa [← hk]
    cases hdk
    have hfwd_mk : fwd (HomogeneousLocalization.mk ⟨2 * k, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩) =
        scEvalOv num * (ovUInv ℝ) ^ k := by
      change toLoc (Localization.mk num (⟨den, k, hk⟩ : Submonoid.powers _)) = _
      rw [lift_away_mk_iff]
      change scEvalOv num = scEvalOv den * (scEvalOv num * ovUInv ℝ ^ k)
      rw [← hk, map_pow, hevx, mul_comm (ovU ℝ ^ k), mul_assoc, ← mul_pow,
        mul_comm (ovUInv ℝ), ovU_mul_inv, one_pow, mul_one]
    rw [hfwd_mk]
    apply HomogeneousLocalization.val_injective
    have hbwd_mon : ∀ (m : Fin 3 →₀ ℕ) (r : ℝ), m 0 + m 1 + m 2 = 2 * k →
        (bwd (scEvalOv (mkSC (MvPolynomial.monomial m r)) * (ovUInv ℝ) ^ k)).val =
        Localization.mk (mkSC (MvPolynomial.monomial m r)) (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) := by
      intro m r hdeg
      have hfp (m : Fin 3 →₀ ℕ) : (m.prod fun i e => (MvPolynomial.X i : Poly3) ^ e) = ∏ i : Fin 3, MvPolynomial.X i ^ m i := Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
      have hmeq : mkSC (MvPolynomial.monomial m r) =
          mkSC (MvPolynomial.C r) * (mkSC (MvPolynomial.X 0) ^ m 0 *
            mkSC (MvPolynomial.X 1) ^ m 1 * mkSC (MvPolynomial.X 2) ^ m 2) := by
        rw [MvPolynomial.monomial_eq, hfp, Fin.prod_univ_three]; simp [map_mul, map_pow]
      rw [hmeq]
      have hv2 (x0 x1 x2 : ConicOv ℝ) : ![x0, x1, x2] 2 = x2 := rfl
      have hcr : (cHom r).val = Localization.mk (mkSC (MvPolynomial.C r)) 1 := rfl
      simp only [scEvalOv, mkSC, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.lift_mk,
        map_mul, map_pow, one_pow, one_mul, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        hv2, Fin.isValue, RingHom.coe_comp, Function.comp_apply, hlC, hlU, hlUi, hlV,
        HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, hcr]
      simp only [uElt, uiElt, vElt, HomogeneousLocalization.val_mk,
        Localization.mk_pow, Localization.mk_mul]
      apply Localization.mk_eq_mk_iff.mpr; rw [Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, x, cX, mkSC, Ideal.Quotient.mkₐ_eq_mk, mul_pow,
        ← pow_mul]
      set X0 : SC := Ideal.Quotient.mk conicIdeal (MvPolynomial.X 0)
      set X1 : SC := Ideal.Quotient.mk conicIdeal (MvPolynomial.X 1)
      set X2 : SC := Ideal.Quotient.mk conicIdeal (MvPolynomial.X 2)
      set Cr : SC := Ideal.Quotient.mk conicIdeal (MvPolynomial.C r)
      have he0 : 2 * k + k = m 0 + (m 1 + m 2 + k) := by omega
      have he1 : 2 * m 1 + m 2 + k = m 1 + (m 1 + m 2 + k) := by omega
      change X0 ^ k * X1 ^ k * (Cr * (X1 ^ (2 * m 1) * (X1 ^ m 2 * X2 ^ m 2)) * X0 ^ (2 * k)) =
        1 * ((X0 * X1) ^ m 1 * (X0 * X1) ^ m 2) * (X0 * X1) ^ k *
          (Cr * (X0 ^ m 0 * X1 ^ m 1 * X2 ^ m 2))
      calc
        X0 ^ k * X1 ^ k * (Cr * (X1 ^ (2 * m 1) * (X1 ^ m 2 * X2 ^ m 2)) * X0 ^ (2 * k))
          = Cr * X0 ^ (2 * k + k) * X1 ^ (2 * m 1 + m 2 + k) * X2 ^ m 2 := by
              simp only [pow_add]; ring
        _ = 1 * ((X0 * X1) ^ m 1 * (X0 * X1) ^ m 2) * (X0 * X1) ^ k *
              (Cr * (X0 ^ m 0 * X1 ^ m 1 * X2 ^ m 2)) := by
              rw [he0, he1]; simp only [one_mul, mul_pow, pow_add]; ring
    rcases hnum with ⟨f, hf, rfl⟩
    change f.IsHomogeneous (2 * k) at hf
    rw [HomogeneousLocalization.val_mk]
    have hval_sum {ι : Type} (s : Finset ι) (g : ι → HomogeneousLocalization.Away AC x) :
        (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := map_sum valHom g s
    conv_lhs => rw [f.as_sum]
    simp only [map_sum, Finset.sum_mul, hval_sum]
    conv_rhs => arg 1; arg 2; rw [f.as_sum]
    rw [map_sum]
    have hdeg_m : ∀ m ∈ f.support, m 0 + m 1 + m 2 = 2 * k := fun m hm => by
      simpa [Fin.sum_univ_three] using isHomog_deg hf (MvPolynomial.mem_support_iff.mp hm)
    have hsum_loc : ∀ s : Finset (Fin 3 →₀ ℕ),
        (∑ m ∈ s, Localization.mk (mkSC (MvPolynomial.monomial m (f.coeff m)))
          ((⟨x ^ k, k, rfl⟩ : Submonoid.powers x) : Submonoid.powers x)) =
        Localization.mk (∑ m ∈ s, mkSC (MvPolynomial.monomial m (f.coeff m))) (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert m s hms ih => rw [Finset.sum_insert hms, Finset.sum_insert hms, ih, Localization.add_mk_self]
    calc
      ∑ m ∈ f.support, (bwd (scEvalOv (mkSC (MvPolynomial.monomial m (f.coeff m))) * (ovUInv ℝ) ^ k)).val
        = ∑ m ∈ f.support, Localization.mk (mkSC (MvPolynomial.monomial m (f.coeff m))) (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) :=
          Finset.sum_congr rfl fun m hm => hbwd_mon m (f.coeff m) (hdeg_m m hm)
      _ = Localization.mk (∑ m ∈ f.support, mkSC (MvPolynomial.monomial m (f.coeff m))) (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) :=
          hsum_loc f.support
      _ = Localization.mk (∑ m ∈ f.support, mkSC (MvPolynomial.monomial m (f.coeff m))) (⟨den, k, hk⟩ : Submonoid.powers _) := by
          exact congr_arg (Localization.mk _) (Subtype.ext (show _ = den from hk))
  ) (by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext; intro p
      refine LaurentPolynomial.induction_on' p (fun a b ha hb => by simp [map_add, ha, hb]) ?_
      intro n r
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
      rw [map_mul, map_mul, hlC]
      have hfr : fwd (cHom r) = AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.C r) := by
        change toLoc (Localization.mk (mkSC (MvPolynomial.C r)) 1) = _
        rw [lift_away_one]
        have hmk : (algebraMap ℝ SC r) = Ideal.Quotient.mk conicIdeal (MvPolynomial.C r) := rfl
        simp [scEvalOv, hmk]
      have hfT : fwd (bwd (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n))) =
          AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n) := by
        cases n with
        | ofNat m =>
          induction m with
          | zero => simp [LaurentPolynomial.T_zero]
          | succ m ih =>
            have hTm : (LaurentPolynomial.T (Int.ofNat (m + 1)) : LaurentPolynomial ℝ) =
                LaurentPolynomial.T (Int.ofNat m) * LaurentPolynomial.T 1 := by
              rw [← LaurentPolynomial.T_add]; congr 1
            rw [hTm, map_mul (AdjoinRoot.of _), map_mul bwd, map_mul fwd, ih]; congr 1
            exact (congr_arg fwd hlU).trans hfwd_u
        | negSucc m =>
          induction m with
          | zero =>
            change fwd (bwd (ovUInv ℝ)) = ovUInv ℝ
            rw [hlUi, hfwd_ui]
          | succ m ih =>
            have hTm : (LaurentPolynomial.T (Int.negSucc (m + 1)) : LaurentPolynomial ℝ) =
                LaurentPolynomial.T (Int.negSucc m) * LaurentPolynomial.T (-1) := by
              rw [← LaurentPolynomial.T_add]; congr 1
            rw [hTm, map_mul (AdjoinRoot.of _), map_mul bwd, map_mul fwd, ih]; congr 1
            exact (congr_arg fwd hlUi).trans hfwd_ui
      rw [map_mul fwd, hfr, hfT]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
      change fwd (bwd (ovV ℝ)) = ovV ℝ
      rw [hlV, hfwd_v])

lemma awayCEquiv_mk (a : Bool) (v : HomogeneousLocalization.NumDenSameDeg AC
    (.powers (if a then cX 1 else cX 0))) :
    awayCEquiv a (HomogeneousLocalization.mk v) = scEvalChart a v.num.1 := by
  obtain ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩ := v
  change _ ^ k = den at hk
  change IsLocalization.Away.lift _ (scEvalChart_unit a) (Localization.mk num (⟨den, k, hk⟩ : Submonoid.powers _)) = scEvalChart a num
  rw [lift_away_mk_iff]
  have hx : scEvalChart a (if a then cX 1 else cX 0) = 1 := by
    cases a <;> simp [cX, mkSC, scEvalChart]
  change scEvalChart a num = scEvalChart a den * scEvalChart a num
  rw [← hk, map_pow, hx, one_pow, one_mul]

lemma awayCOvEquiv_mk (v : HomogeneousLocalization.NumDenSameDeg AC (.powers (cX 0 * cX 1)))
    (k : ℕ) (hk : (cX 0 * cX 1) ^ k = v.den.1) :
    awayCOvEquiv (HomogeneousLocalization.mk v) = scEvalOv v.num.1 * (ovUInv ℝ) ^ k := by
  change IsLocalization.Away.lift (cX 0 * cX 1) scEvalOv_unit (Localization.mk v.num.1 (⟨v.den.1, v.den_mem⟩ : Submonoid.powers _)) = _
  rw [lift_away_mk_iff]
  change scEvalOv v.num.1 = scEvalOv v.den.1 * (scEvalOv v.num.1 * (ovUInv ℝ) ^ k)
  have hx : scEvalOv (cX 0 * cX 1) = ovU ℝ := by simp [cX, mkSC, scEvalOv]
  rw [← hk, map_pow, hx, mul_comm ((ovU ℝ) ^ k), mul_assoc, ← mul_pow, mul_comm (ovUInv ℝ), ovU_mul_inv, one_pow, mul_one]

lemma awayCOv_comp_awayMap (a : Bool) :
    awayCOvEquiv.toRingHom.comp
      (HomogeneousLocalization.awayMap AC
        (show (if a then cX 0 else cX 1) ∈ AC 1 by cases a <;> exact cX_mem _)
        (show cX 0 * cX 1 = (if a then cX 1 else cX 0) * (if a then cX 0 else cX 1) by
          cases a <;> simp [mul_comm])) =
    (if a then embedConic₁ ℝ else embedConic₀ ℝ).comp (awayCEquiv a).toRingHom := by
  apply RingHom.ext; intro z
  obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  change _ ^ k = den at hk
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  have h0 : (cX 0 * cX 1) ^ k ≠ 0 := fun he => by
    have := congr_arg scEvalOv he
    have h1 : scEvalOv (cX 0 * cX 1) = ovU ℝ := by simp [cX, mkSC, scEvalOv]
    rw [map_pow, map_zero, h1] at this
    have hu : (1 : ConicOv ℝ) = 0 := by
      rw [← one_pow k, ← ovU_mul_inv ℝ, mul_pow, this, zero_mul]
    exact one_ne_zero hu
  have hden_mem : den ∈ AC k := by
    rw [← hk]
    have h1 : (if a then cX 1 else cX 0) ∈ AC 1 := by cases a <;> exact cX_mem _
    have hp := SetLike.pow_mem_graded k h1
    rwa [smul_eq_mul, mul_one] at hp
  have hdk : d = k := DirectSum.degree_eq_of_mem_mem AC hden hden_mem
    (fun hd0 => h0 (by rw [mul_pow]; rw [hd0] at hk; cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;> simp [hk]))
  cases hdk
  have hnum_mem : num * (if a then cX 0 else cX 1) ^ d ∈ AC (d + d) := by
    have h1 : (if a then cX 0 else cX 1) ∈ AC 1 := by cases a <;> exact cX_mem _
    have hp := SetLike.pow_mem_graded d h1
    rw [smul_eq_mul, mul_one] at hp
    exact SetLike.mul_mem_graded hnum hp
  have hcx_mem : (cX 0 * cX 1) ^ d ∈ AC (d + d) := by
    have hp := SetLike.pow_mem_graded d cX_mul_mem
    rwa [smul_eq_mul, mul_two] at hp
  have hval : HomogeneousLocalization.awayMap AC
      (show (if a then cX 0 else cX 1) ∈ AC 1 by cases a <;> exact cX_mem _)
      (show cX 0 * cX 1 = (if a then cX 1 else cX 0) * (if a then cX 0 else cX 1) by
        cases a <;> simp [mul_comm])
      (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨d, hk⟩⟩) =
      HomogeneousLocalization.mk
        ⟨d + d, ⟨num * (if a then cX 0 else cX 1) ^ d, hnum_mem⟩,
         ⟨(cX 0 * cX 1) ^ d, hcx_mem⟩,
         (⟨d, rfl⟩ : (cX 0 * cX 1) ^ d ∈ Submonoid.powers (cX 0 * cX 1))⟩ := by
    subst hk
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_mk]
  rw [hval]; change awayCOvEquiv _ = _; rw [awayCOvEquiv_mk _ d rfl]
  have hrel_eval : scEvalOv num * scEvalOv (if a then cX 0 else cX 1) ^ d * ovUInv ℝ ^ d =
      (if a then embedConic₁ ℝ else embedConic₀ ℝ) (scEvalChart a num) := by
    rcases hnum with ⟨f, hf, rfl⟩
    change f.IsHomogeneous d at hf
    have hmon : ∀ (m : Fin 3 →₀ ℕ) (r : ℝ), m 0 + m 1 + m 2 = d →
        scEvalOv (mkSC (MvPolynomial.monomial m r)) *
          scEvalOv (if a then cX 0 else cX 1) ^ d * ovUInv ℝ ^ d =
        (if a then embedConic₁ ℝ else embedConic₀ ℝ)
          (scEvalChart a (mkSC (MvPolynomial.monomial m r))) := by
      intro m r hm
      have hfp : (m.prod fun i e => (MvPolynomial.X i : Poly3) ^ e) =
          MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      have hv2 {R : Type} (x0 x1 x2 : R) : ![x0, x1, x2] 2 = x2 := rfl
      have hcr : ∀ c : ℝ, embedConic₀ ℝ (conicC ℝ c) =
          AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.C c) ∧
          embedConic₁ ℝ (conicC ℝ c) =
          AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.C c) := fun c => by
        simp [embedConic₀, embedConic₁, conicC, Polynomial.toLaurent_C, polyToInvLaurent]
      have hu0 : embedConic₀ ℝ (conicU ℝ) = ovU ℝ := by
        simp [embedConic₀, conicU, ovU, Polynomial.toLaurent_X]
      have hu1 : embedConic₁ ℝ (conicU ℝ) = ovUInv ℝ := by
        simp [embedConic₁, conicU, ovUInv, polyToInvLaurent]
      have hv0 : embedConic₀ ℝ (conicV ℝ) = ovV ℝ := by simp [embedConic₀, conicV]
      have hv1 : embedConic₁ ℝ (conicV ℝ) = ovV ℝ * ovUInv ℝ := by simp [embedConic₁, conicV]
      rw [MvPolynomial.monomial_eq, hfp]
      cases a
      · have hd : d = m 0 + m 1 + m 2 := hm.symm
        simp only [Bool.false_eq_true, ↓reduceIte, scEvalOv, scEvalChart, cX, mkSC,
          Ideal.Quotient.mkₐ_eq_mk, map_mul, map_pow, Ideal.Quotient.lift_mk,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, hv2, Fin.isValue, one_pow, one_mul,
          (hcr r).1, hu0, hv0]
        have hcan : ovU ℝ ^ d * ovUInv ℝ ^ d = 1 := by rw [← mul_pow, ovU_mul_inv, one_pow]
        rw [mul_assoc _ (ovU ℝ ^ d), hcan, mul_one]; rfl
      · have he : m 1 = d - (m 0 + m 2) := by omega
        have hcan : ovU ℝ ^ m 1 * ovUInv ℝ ^ d = ovUInv ℝ ^ m 0 * ovUInv ℝ ^ m 2 := by
          rw [← hm, show m 0 + m 1 + m 2 = m 1 + (m 0 + m 2) by omega, pow_add,
            ← mul_assoc, ← mul_pow, ovU_mul_inv, one_pow, one_mul, pow_add]
        simp only [↓reduceIte, scEvalOv, scEvalChart, cX, mkSC,
          Ideal.Quotient.mkₐ_eq_mk, map_mul, map_pow, Ideal.Quotient.lift_mk,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, hv2, Fin.isValue, one_pow, one_mul,
          mul_one, (hcr r).2, hu1, hv1, mul_pow]
        simp only [RingHom.comp_apply]
        calc
          _ = AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.C r) * ovV ℝ ^ m 2 *
                (ovU ℝ ^ m 1 * ovUInv ℝ ^ d) := by ring
          _ = _ := by rw [hcan]; ring
    have hfsum : mkSC f = ∑ m ∈ f.support, mkSC (MvPolynomial.monomial m (f.coeff m)) := by
      conv_lhs => rw [f.as_sum]
      exact map_sum _ _ _
    change scEvalOv (mkSC f) * _ * _ =
      (if a then embedConic₁ ℝ else embedConic₀ ℝ) (scEvalChart a (mkSC f))
    rw [hfsum, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => hmon m (f.coeff m) ?_
    simpa [Fin.sum_univ_three] using isHomog_deg hf (MvPolynomial.mem_support_iff.mp hm)
  have hce : (awayCEquiv a)
      (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨d, hk⟩⟩) =
      scEvalChart a num := awayCEquiv_mk a ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨d, hk⟩⟩
  rw [map_mul, map_pow]; exact hrel_eval.trans (congr_arg _ hce.symm)

def spEvalChart (b : Bool) : MvPolynomial (Fin 2) ℝ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (if b then ![X, 1] else ![1, X])

lemma spEvalChart_unit (b : Bool) : IsUnit (spEvalChart b (if b then pY 1 else pY 0)) := by
  have h : spEvalChart b (if b then pY 1 else pY 0) = 1 := by cases b <;> simp [pY, spEvalChart]
  rw [h]; exact isUnit_one

def awayPEquiv (b : Bool) :
    HomogeneousLocalization.Away AP (if b then pY 1 else pY 0) ≃+* ℝ[X] := by
  let y : MvPolynomial (Fin 2) ℝ := if b then pY 1 else pY 0
  have hy1 : y ∈ AP 1 := by cases b <;> exact pY_mem _
  have hevy : spEvalChart b y = 1 := by cases b <;> simp [y, pY, spEvalChart]
  let toLoc : Localization.Away y →+* ℝ[X] :=
    IsLocalization.Away.lift y (spEvalChart_unit b)
  let valHom : HomogeneousLocalization.Away AP y →+* Localization.Away y :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
  let fwd : HomogeneousLocalization.Away AP y →+* ℝ[X] := toLoc.comp valHom
  let sElt : HomogeneousLocalization.Away AP y :=
    HomogeneousLocalization.mk ⟨1, ⟨if b then pY 0 else pY 1, by cases b <;> exact pY_mem _⟩,
      ⟨y, hy1⟩, ⟨1, pow_one y⟩⟩
  let bwd : ℝ[X] →+* HomogeneousLocalization.Away AP y :=
    Polynomial.eval₂RingHom
      ((HomogeneousLocalization.fromZeroRingHom AP (.powers y)).comp realToAP0.toRingHom) sElt
  exact mkRingEquiv fwd bwd (by
    apply RingHom.ext; intro z
    obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ :=
      HomogeneousLocalization.mk_surjective z
    change _ ^ k = den at hk
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    by_cases hyk : y ^ k = 0
    · have := HomogeneousLocalization.subsingleton AP (x := .powers y) ⟨k, hyk⟩
      exact Subsingleton.elim _ _
    have hdk : d = k := DirectSum.degree_eq_of_mem_mem AP hden
      (by rw [← hk]; simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k hy1) (by rwa [← hk])
    subst d
    have hfwd_mk : fwd (HomogeneousLocalization.mk ⟨k, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩) =
        spEvalChart b num := by
      change toLoc (Localization.mk num (⟨den, k, hk⟩ : Submonoid.powers _)) = _
      rw [lift_away_mk_iff]; change spEvalChart b num = spEvalChart b den * spEvalChart b num; rw [← hk, map_pow, hevy, one_pow, one_mul]
    rw [hfwd_mk]
    apply HomogeneousLocalization.val_injective
    have hnum_h : num.IsHomogeneous k := hnum
    have hbwd_mon : ∀ (m : Fin 2 →₀ ℕ) (r : ℝ), m 0 + m 1 = k →
        (bwd (spEvalChart b (MvPolynomial.monomial m r))).val =
        Localization.mk (MvPolynomial.monomial m r) (⟨y ^ k, k, rfl⟩ : Submonoid.powers y) := by
      intro m r hdeg
      have hfp : (m.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ e) =
          MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      have hbC (c : ℝ) : (bwd (Polynomial.C c)).val = Localization.mk (MvPolynomial.C c) 1 := by
        simp only [bwd, coe_eval₂RingHom, eval₂_C]; rfl
      have hbX : (bwd X).val = Localization.mk (if b then pY 0 else pY 1)
          (⟨y, 1, pow_one y⟩ : Submonoid.powers y) := by
        simp only [bwd, coe_eval₂RingHom, eval₂_X]; rfl
      rw [MvPolynomial.monomial_eq, hfp]
      have hse : bwd (spEvalChart b (MvPolynomial.C r *
          (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1))) =
          bwd (Polynomial.C r) * bwd X ^ (if b then m 0 else m 1) := by
        simp only [spEvalChart, map_mul, map_pow,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue, map_one, one_pow, mul_one, one_mul]
      rw [hse, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
        hbC, hbX, Localization.mk_pow, Localization.mk_mul]
      apply Localization.mk_eq_mk_iff.mpr; rw [Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, SubmonoidClass.coe_pow, one_mul]
      dsimp only [y, pY]
      cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte, Fin.isValue, ← hdeg, pow_add]; ring)
    rw [HomogeneousLocalization.val_mk]
    have hval_sum {ι : Type} (s : Finset ι) (g : ι → HomogeneousLocalization.Away AP y) :
        (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := map_sum valHom g s
    conv_lhs => rw [num.as_sum]
    simp only [map_sum, hval_sum]
    have hdeg_m : ∀ m ∈ num.support, m 0 + m 1 = k := fun m hm => by
      simpa [Fin.sum_univ_two] using isHomog_deg hnum_h (MvPolynomial.mem_support_iff.mp hm)
    have hsum_loc : ∀ s : Finset (Fin 2 →₀ ℕ),
        (∑ m ∈ s, Localization.mk (MvPolynomial.monomial m (num.coeff m))
          ((⟨y ^ k, k, rfl⟩ : Submonoid.powers y) : Submonoid.powers y)) =
        Localization.mk (∑ m ∈ s, MvPolynomial.monomial m (num.coeff m)) (⟨y ^ k, k, rfl⟩ : Submonoid.powers y) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert m s hms ih => rw [Finset.sum_insert hms, Finset.sum_insert hms, ih, Localization.add_mk_self]
    calc
      ∑ m ∈ num.support, (bwd (spEvalChart b (MvPolynomial.monomial m (num.coeff m)))).val
        = ∑ m ∈ num.support, Localization.mk (MvPolynomial.monomial m (num.coeff m)) (⟨y ^ k, k, rfl⟩ : Submonoid.powers y) :=
          Finset.sum_congr rfl fun m hm => hbwd_mon m (num.coeff m) (hdeg_m m hm)
      _ = Localization.mk (∑ m ∈ num.support, MvPolynomial.monomial m (num.coeff m)) (⟨y ^ k, k, rfl⟩ : Submonoid.powers y) :=
          hsum_loc num.support
      _ = Localization.mk num (⟨den, k, hk⟩ : Submonoid.powers _) := by
          rw [← num.as_sum]; exact congr_arg (Localization.mk _) (Subtype.ext (show _ = den from hk))
  ) (by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, bwd, coe_eval₂RingHom, eval₂_C]
      change toLoc (Localization.mk (MvPolynomial.C r) 1) = Polynomial.C r
      rw [lift_away_one]; simp [spEvalChart]
    · simp only [RingHom.comp_apply, RingHom.id_apply, bwd, coe_eval₂RingHom, eval₂_X]
      change toLoc (Localization.mk (if b then pY 0 else pY 1) (⟨y, 1, pow_one y⟩ : Submonoid.powers y)) = X
      rw [lift_away_mk_iff]; simp [hevy]
      cases b <;> simp [spEvalChart, pY])

def spEvalOv : MvPolynomial (Fin 2) ℝ →+* LaurentPolynomial ℝ :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C ![1, LaurentPolynomial.T 1]

lemma spEvalOv_unit : IsUnit (spEvalOv (pY 0 * pY 1)) := by
  have h : spEvalOv (pY 0 * pY 1) = LaurentPolynomial.T 1 := by simp [pY, spEvalOv]
  have hT : (LaurentPolynomial.T 1 : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero]
  rw [h]; exact IsUnit.of_mul_eq_one _ hT

def awayPOvEquiv :
    HomogeneousLocalization.Away AP (pY 0 * pY 1) ≃+* LaurentPolynomial ℝ := by
  let y : MvPolynomial (Fin 2) ℝ := pY 0 * pY 1
  have hy2 : y ∈ AP 2 := pY_mul_mem
  have hevy : spEvalOv y = LaurentPolynomial.T 1 := by simp [y, pY, spEvalOv]
  have hT_inv : (LaurentPolynomial.T 1 : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero]
  have huy : IsUnit (spEvalOv y) := by
    rw [hevy]; exact IsUnit.of_mul_eq_one _ hT_inv
  let toLoc : Localization.Away y →+* LaurentPolynomial ℝ := IsLocalization.Away.lift y spEvalOv_unit
  let valHom : HomogeneousLocalization.Away AP y →+* Localization.Away y :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
  let fwd : HomogeneousLocalization.Away AP y →+* LaurentPolynomial ℝ := toLoc.comp valHom
  let sElt : HomogeneousLocalization.Away AP y :=
    HomogeneousLocalization.mk ⟨2, ⟨pY 1 ^ 2, by simpa using SetLike.pow_mem_graded 2 (pY_mem 1)⟩,
      ⟨y, hy2⟩, ⟨1, pow_one y⟩⟩
  let siElt : HomogeneousLocalization.Away AP y :=
    HomogeneousLocalization.mk ⟨2, ⟨pY 0 ^ 2, by simpa using SetLike.pow_mem_graded 2 (pY_mem 0)⟩,
      ⟨y, hy2⟩, ⟨1, pow_one y⟩⟩
  have hs_inv : sElt * siElt = 1 := by
    apply HomogeneousLocalization.val_injective
    simp only [sElt, siElt, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      HomogeneousLocalization.val_mk, Localization.mk_mul]
    rw [← Localization.mk_one]; apply Localization.mk_eq_mk_iff.mpr; rw [Localization.r_iff_exists]
    refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, mul_one, y]; ring
  let sUnit : (HomogeneousLocalization.Away AP y)ˣ :=
    ⟨sElt, siElt, hs_inv, (mul_comm siElt sElt).trans hs_inv⟩
  let cHom : ℝ →+* HomogeneousLocalization.Away AP y :=
    (HomogeneousLocalization.fromZeroRingHom AP (.powers y)).comp realToAP0.toRingHom
  let bwd : LaurentPolynomial ℝ →+* HomogeneousLocalization.Away AP y :=
    AddMonoidAlgebra.liftNCRingHom cHom
      (MonoidHom.mk (OneHom.mk (fun n : Multiplicative ℤ => ((sUnit ^ n.toAdd : _) : _)) (by simp))
        (fun m n => by dsimp only; rw [toAdd_mul, _root_.zpow_add, Units.val_mul]))
      (fun _ _ => Commute.all _ _)
  have hbC (r : ℝ) : bwd (LaurentPolynomial.C r) = cHom r := by
    rw [← LaurentPolynomial.single_eq_C]
    exact (AddMonoidAlgebra.liftNC_single _ _ (0 : ℤ) r).trans (by simp)
  have hbS : bwd (LaurentPolynomial.T 1) = sElt := by
    rw [LaurentPolynomial.T]
    exact (AddMonoidAlgebra.liftNC_single _ _ (1 : ℤ) (1 : ℝ)).trans (by simp [sUnit])
  have hbSi : bwd (LaurentPolynomial.T (-1)) = siElt := by
    rw [LaurentPolynomial.T]
    exact (AddMonoidAlgebra.liftNC_single _ _ (-1 : ℤ) (1 : ℝ)).trans (by simp [sUnit])
  have hfwd_s : fwd sElt = LaurentPolynomial.T 1 := by
    change toLoc (Localization.mk (pY 1 ^ 2) (⟨y, 1, pow_one y⟩ : Submonoid.powers y)) = _
    rw [lift_away_mk_iff]; simp [map_pow,  hevy]; simp [spEvalOv, pY, sq]
  have hfwd_si : fwd siElt = LaurentPolynomial.T (-1) := by
    change toLoc (Localization.mk (pY 0 ^ 2) (⟨y, 1, pow_one y⟩ : Submonoid.powers y)) = _
    rw [lift_away_mk_iff]; simp [map_pow,  hevy, hT_inv]
    simp [spEvalOv, pY]
  exact mkRingEquiv fwd bwd (by
    apply RingHom.ext; intro z
    obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ :=
      HomogeneousLocalization.mk_surjective z
    change _ ^ k = den at hk
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    by_cases hyk : y ^ k = 0
    · have := HomogeneousLocalization.subsingleton AP (x := .powers y) ⟨k, hyk⟩
      exact Subsingleton.elim _ _
    have hdk : d = 2 * k := by
      apply DirectSum.degree_eq_of_mem_mem AP hden
      · rw [← hk]; convert SetLike.pow_mem_graded k hy2; simp [smul_eq_mul, mul_comm]
      · rwa [← hk]
    cases hdk
    have hfwd_mk : fwd (HomogeneousLocalization.mk ⟨2 * k, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩) =
        spEvalOv num * (LaurentPolynomial.T (-1)) ^ k := by
      change toLoc (Localization.mk num (⟨den, k, hk⟩ : Submonoid.powers _)) = _
      rw [lift_away_mk_iff]
      change spEvalOv num = spEvalOv den * (spEvalOv num * LaurentPolynomial.T (-1) ^ k)
      rw [← hk, map_pow, hevy, mul_comm (LaurentPolynomial.T 1 ^ k), mul_assoc, ← mul_pow,
        mul_comm (LaurentPolynomial.T (-1)), hT_inv, one_pow, mul_one]
    rw [hfwd_mk]
    apply HomogeneousLocalization.val_injective
    change num.IsHomogeneous (2 * k) at hnum
    have hbwd_mon : ∀ (m : Fin 2 →₀ ℕ) (r : ℝ), m 0 + m 1 = 2 * k →
        (bwd (spEvalOv (MvPolynomial.monomial m r) * (LaurentPolynomial.T (-1)) ^ k)).val =
        Localization.mk (MvPolynomial.monomial m r) (⟨y ^ k, k, rfl⟩ : Submonoid.powers y) := by
      intro m r hdeg
      have hfp (m : Fin 2 →₀ ℕ) : (m.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ e) = ∏ i : Fin 2, MvPolynomial.X i ^ m i := Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
      rw [MvPolynomial.monomial_eq, hfp, Fin.prod_univ_two]
      simp only [spEvalOv, map_mul, map_pow, one_pow, one_mul, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, hbC, hbS, hbSi, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
      change (Localization.mk (MvPolynomial.C r) 1 *
        (Localization.mk (pY 1 ^ 2) (⟨y, 1, pow_one y⟩ : Submonoid.powers y)) ^ m 1 *
        (Localization.mk (pY 0 ^ 2) (⟨y, 1, pow_one y⟩ : Submonoid.powers y)) ^ k) = _
      simp only [Localization.mk_pow, Localization.mk_mul, one_mul,         powers_pow]
      apply Localization.mk_eq_mk_iff.mpr; rw [Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, y, pY, mul_pow, ← pow_mul]
      have he0 : 2 * k + k = m 0 + (m 1 + k) := by omega
      have he1 : 2 * m 1 + k = m 1 + (m 1 + k) := by omega
      exact (show (MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X 1 ^ k) *
            (MvPolynomial.C r * MvPolynomial.X 1 ^ (2 * m 1) * MvPolynomial.X 0 ^ (2 * k)) =
          ((MvPolynomial.X 0 ^ m 1 * MvPolynomial.X 1 ^ m 1) *
            (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ k)) *
            (MvPolynomial.C r * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1)) from by
      calc
        (MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X 1 ^ k) *
            (MvPolynomial.C r * MvPolynomial.X 1 ^ (2 * m 1) * MvPolynomial.X 0 ^ (2 * k))
          = MvPolynomial.C r * MvPolynomial.X 0 ^ (2 * k + k) * MvPolynomial.X 1 ^ (2 * m 1 + k) := by
              simp only [pow_add]; ring
        _ = ((MvPolynomial.X 0 ^ m 1 * MvPolynomial.X 1 ^ m 1) *
              (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ k)) *
              (MvPolynomial.C r * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1)) := by
              rw [he0, he1]; simp only [pow_add]; ring)
    rw [HomogeneousLocalization.val_mk]
    have hval_sum {ι : Type} (s : Finset ι) (g : ι → HomogeneousLocalization.Away AP y) :
        (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := map_sum valHom g s
    conv_lhs => rw [num.as_sum]
    simp only [map_sum, Finset.sum_mul, hval_sum]
    have hdeg_m : ∀ m ∈ num.support, m 0 + m 1 = 2 * k := fun m hm => by
      simpa [Fin.sum_univ_two] using isHomog_deg hnum (MvPolynomial.mem_support_iff.mp hm)
    have hsum_loc : ∀ s : Finset (Fin 2 →₀ ℕ),
        (∑ m ∈ s, Localization.mk (MvPolynomial.monomial m (num.coeff m))
          ((⟨y ^ k, k, rfl⟩ : Submonoid.powers y) : Submonoid.powers y)) =
        Localization.mk (∑ m ∈ s, MvPolynomial.monomial m (num.coeff m)) (⟨y ^ k, k, rfl⟩ : Submonoid.powers y) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert m s hms ih => rw [Finset.sum_insert hms, Finset.sum_insert hms, ih, Localization.add_mk_self]
    calc
      ∑ m ∈ num.support, (bwd (spEvalOv (MvPolynomial.monomial m (num.coeff m)) *
          (LaurentPolynomial.T (-1)) ^ k)).val
        = ∑ m ∈ num.support, Localization.mk (MvPolynomial.monomial m (num.coeff m)) (⟨y ^ k, k, rfl⟩ : Submonoid.powers y) :=
          Finset.sum_congr rfl fun m hm => hbwd_mon m (num.coeff m) (hdeg_m m hm)
      _ = Localization.mk (∑ m ∈ num.support, MvPolynomial.monomial m (num.coeff m)) (⟨y ^ k, k, rfl⟩ : Submonoid.powers y) :=
          hsum_loc num.support
      _ = Localization.mk num (⟨den, k, hk⟩ : Submonoid.powers _) := by
          rw [← num.as_sum]; exact congr_arg (Localization.mk _) (Subtype.ext (show _ = den from hk))
  ) (by
    apply RingHom.ext; intro p
    refine LaurentPolynomial.induction_on' p (fun a b ha hb => by simp [map_add, ha, hb]) ?_
    intro n r
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    rw [map_mul, map_mul, hbC]
    have hfr : fwd (cHom r) = LaurentPolynomial.C r := by
      change toLoc (Localization.mk (MvPolynomial.C r) 1) = _
      rw [lift_away_one]; simp [spEvalOv]
    have hfT : fwd (bwd (LaurentPolynomial.T n)) = LaurentPolynomial.T n := by
      cases n with
      | ofNat m =>
        induction m with
        | zero => simp [LaurentPolynomial.T_zero]
        | succ m ih =>
          have hTm : (LaurentPolynomial.T (Int.ofNat (m + 1)) : LaurentPolynomial ℝ) =
              LaurentPolynomial.T (Int.ofNat m) * LaurentPolynomial.T 1 := by
            rw [← LaurentPolynomial.T_add]; congr 1
          rw [hTm, map_mul bwd, map_mul fwd, ih, hbS, hfwd_s]
      | negSucc m =>
        induction m with
        | zero => exact (congr_arg fwd hbSi).trans hfwd_si
        | succ m ih =>
          have hTm : (LaurentPolynomial.T (Int.negSucc (m + 1)) : LaurentPolynomial ℝ) =
              LaurentPolynomial.T (Int.negSucc m) * LaurentPolynomial.T (-1) := by
            rw [← LaurentPolynomial.T_add]; congr 1
          rw [hTm, map_mul, map_mul, ih, hbSi, hfwd_si]
    rw [hfr, hfT])

lemma awayPEquiv_mk (b : Bool) (v : HomogeneousLocalization.NumDenSameDeg AP
    (.powers (if b then pY 1 else pY 0))) :
    awayPEquiv b (HomogeneousLocalization.mk v) = spEvalChart b v.num.1 := by
  obtain ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩ := v
  change _ ^ k = den at hk
  change IsLocalization.Away.lift _ (spEvalChart_unit b) (Localization.mk num (⟨den, k, hk⟩ : Submonoid.powers _)) = spEvalChart b num
  rw [lift_away_mk_iff]
  have hy : spEvalChart b (if b then pY 1 else pY 0) = 1 := by
    cases b <;> simp [pY, spEvalChart]
  change spEvalChart b num = spEvalChart b den * spEvalChart b num
  rw [← hk, map_pow, hy, one_pow, one_mul]

lemma awayPOvEquiv_mk (v : HomogeneousLocalization.NumDenSameDeg AP (.powers (pY 0 * pY 1)))
    (k : ℕ) (hk : (pY 0 * pY 1) ^ k = v.den.1) :
    awayPOvEquiv (HomogeneousLocalization.mk v) =
      spEvalOv v.num.1 * (LaurentPolynomial.T (-1)) ^ k := by
  change IsLocalization.Away.lift (pY 0 * pY 1) spEvalOv_unit (Localization.mk v.num.1 (⟨v.den.1, v.den_mem⟩ : Submonoid.powers _)) = _
  rw [lift_away_mk_iff]
  have hy : spEvalOv (pY 0 * pY 1) = LaurentPolynomial.T 1 := by simp [pY, spEvalOv]
  have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial ℝ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero]
  change spEvalOv v.num.1 = spEvalOv v.den.1 * (spEvalOv v.num.1 * (LaurentPolynomial.T (-1)) ^ k)
  rw [← hk, map_pow, hy, mul_comm ((LaurentPolynomial.T 1) ^ k), mul_assoc, ← mul_pow, hT, one_pow, mul_one]

lemma awayPOv_comp_awayMap (b : Bool) :
    awayPOvEquiv.toRingHom.comp
      (HomogeneousLocalization.awayMap AP
        (show (if b then pY 0 else pY 1) ∈ AP 1 by cases b <;> exact pY_mem _)
        (show pY 0 * pY 1 = (if b then pY 1 else pY 0) * (if b then pY 0 else pY 1) by
          cases b <;> simp [mul_comm])) =
    (if b then polyToInvLaurent ℝ else Polynomial.toLaurent).comp (awayPEquiv b).toRingHom := by
  apply RingHom.ext; intro z
  obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  change _ ^ k = den at hk
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  have hT : (LaurentPolynomial.T 1 : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero]
  have h0 : (pY 0 * pY 1) ^ k ≠ 0 := fun he => by
    have := congr_arg spEvalOv he
    simp only [map_pow, map_zero, show spEvalOv (pY 0 * pY 1) = LaurentPolynomial.T 1 by
      simp [pY, spEvalOv]] at this
    exact (@one_ne_zero (LaurentPolynomial ℝ) _ _) (by rw [← one_pow k, ← hT, mul_pow, this, zero_mul])
  have hden_mem : den ∈ AP k := by
    rw [← hk]
    have h1 : (if b then pY 1 else pY 0) ∈ AP 1 := by cases b <;> exact pY_mem _
    have hp := SetLike.pow_mem_graded k h1
    rwa [smul_eq_mul, mul_one] at hp
  have hdk : d = k := DirectSum.degree_eq_of_mem_mem AP hden hden_mem
    (fun hd0 => h0 (by rw [mul_pow]; rw [hd0] at hk; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;> simp [hk]))
  cases hdk
  have hnum_mem : num * (if b then pY 0 else pY 1) ^ d ∈ AP (d + d) := by
    have h1 : (if b then pY 0 else pY 1) ∈ AP 1 := by cases b <;> exact pY_mem _
    have hp := SetLike.pow_mem_graded d h1; rw [smul_eq_mul, mul_one] at hp
    exact SetLike.mul_mem_graded hnum hp
  have hpy_mem : (pY 0 * pY 1) ^ d ∈ AP (d + d) := by
    have hp := SetLike.pow_mem_graded d pY_mul_mem; rwa [smul_eq_mul, mul_two] at hp
  have hval : HomogeneousLocalization.awayMap AP
      (show (if b then pY 0 else pY 1) ∈ AP 1 by cases b <;> exact pY_mem _)
      (show pY 0 * pY 1 = (if b then pY 1 else pY 0) * (if b then pY 0 else pY 1) by
        cases b <;> simp [mul_comm])
      (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨d, hk⟩⟩) =
      HomogeneousLocalization.mk
        ⟨d + d, ⟨num * (if b then pY 0 else pY 1) ^ d, hnum_mem⟩,
         ⟨(pY 0 * pY 1) ^ d, hpy_mem⟩,
         (⟨d, rfl⟩ : (pY 0 * pY 1) ^ d ∈ Submonoid.powers (pY 0 * pY 1))⟩ := by
    subst hk
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_mk]
  rw [hval]; change awayPOvEquiv _ = _; rw [awayPOvEquiv_mk _ d rfl, map_mul, map_pow]
  have hnum_h : num.IsHomogeneous d := hnum
  have hmon : ∀ (m : Fin 2 →₀ ℕ) (r : ℝ), m 0 + m 1 = d →
      spEvalOv (MvPolynomial.monomial m r) *
        spEvalOv (if b then pY 0 else pY 1) ^ d * LaurentPolynomial.T (-1) ^ d =
      (if b then polyToInvLaurent ℝ else Polynomial.toLaurent)
        (spEvalChart b (MvPolynomial.monomial m r)) := by
    intro m r hm
    have hfp : (m.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ e) =
        MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    rw [MvPolynomial.monomial_eq, hfp]
    cases b
    · have hcan : (LaurentPolynomial.T 1 : LaurentPolynomial ℝ) ^ d *
          LaurentPolynomial.T (-1) ^ d = 1 := by rw [← mul_pow, hT, one_pow]
      simp only [Bool.false_eq_true, ↓reduceIte, spEvalOv, spEvalChart, pY, map_mul, map_pow,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_pow, one_mul,
        Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      rw [mul_assoc _ (LaurentPolynomial.T 1 ^ d), hcan, mul_one]
    · have hcan : (LaurentPolynomial.T 1 : LaurentPolynomial ℝ) ^ m 1 *
          LaurentPolynomial.T (-1) ^ d = LaurentPolynomial.T (-1) ^ m 0 := by
        rw [← hm, add_comm (m 0) (m 1), pow_add, ← mul_assoc, ← mul_pow, hT, one_pow, one_mul]
      have hpC : polyToInvLaurent ℝ (Polynomial.C r) = LaurentPolynomial.C r := by
        simp [polyToInvLaurent]
      have hpX : polyToInvLaurent ℝ X = LaurentPolynomial.T (-1) := by
        simp [polyToInvLaurent]
      simp only [↓reduceIte, spEvalOv, spEvalChart, pY, map_mul, map_pow,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_pow, one_mul, mul_one,
        hpC, hpX, mul_assoc, hcan]
  have hns1 : spEvalOv num = ∑ m ∈ num.support, spEvalOv (MvPolynomial.monomial m (num.coeff m)) := by
    conv_lhs => rw [num.as_sum]
    exact map_sum _ _ _
  have hns2 : spEvalChart b num =
      ∑ m ∈ num.support, spEvalChart b (MvPolynomial.monomial m (num.coeff m)) := by
    conv_lhs => rw [num.as_sum]
    exact map_sum _ _ _
  have hns3 : (if b then polyToInvLaurent ℝ else Polynomial.toLaurent) (spEvalChart b num) =
      ∑ m ∈ num.support, (if b then polyToInvLaurent ℝ else Polynomial.toLaurent)
        (spEvalChart b (MvPolynomial.monomial m (num.coeff m))) := by
    rw [hns2]; exact map_sum _ _ _
  have hpe : (awayPEquiv b)
      (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨d, hk⟩⟩) =
      spEvalChart b num := awayPEquiv_mk b ⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨d, hk⟩⟩
  rw [hns1, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun m hm => hmon m (num.coeff m) ?_).trans
    (hns3.symm.trans (congr_arg _ hpe.symm))
  simpa [Fin.sum_univ_two] using isHomog_deg hnum_h (MvPolynomial.mem_support_iff.mp hm)

/-. ### Section 4D: Open immersions on `C`, `ℙ¹`, `X = C ×_ℝ ℙ¹` (`IsIntegral`), and `Y = X ×_ℝ 𝔸¹` -/

/-- Uniform product of two open immersions over `Spec ℝ`, identified with `Spec R` via an
`ℝ`-algebra equivalence `RC ⊗[ℝ] RP ≃ₐ[ℝ] R`. -/
def prodOpenImm {XC XP : Scheme.{0}} (gC : XC ⟶ Spec (.of ℝ)) (gP : XP ⟶ Spec (.of ℝ))
    {RC RP R : Type} [CommRing RC] [CommRing RP] [CommRing R]
    [Algebra ℝ RC] [Algebra ℝ RP] [Algebra ℝ R]
    (ιC : Spec (.of RC) ⟶ XC) (ιP : Spec (.of RP) ⟶ XP)
    (hC : ιC ≫ gC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
    (hP : ιP ≫ gP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP)))
    (e : RC ⊗[ℝ] RP ≃ₐ[ℝ] R) :
    Spec (.of R) ⟶ pullback gC gP :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    (pullbackSpecIso ℝ RC RP).inv ≫
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ RP))) gC gP ιC ιP (𝟙 _)
      (by rw [Category.comp_id, hC]) (by rw [Category.comp_id, hP])

lemma prodOpenImm_isOpenImmersion {XC XP : Scheme.{0}}
    (gC : XC ⟶ Spec (.of ℝ)) (gP : XP ⟶ Spec (.of ℝ))
    {RC RP R : Type} [CommRing RC] [CommRing RP] [CommRing R]
    [Algebra ℝ RC] [Algebra ℝ RP] [Algebra ℝ R]
    (ιC : Spec (.of RC) ⟶ XC) (ιP : Spec (.of RP) ⟶ XP)
    [IsOpenImmersion ιC] [IsOpenImmersion ιP]
    (hC : ιC ≫ gC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
    (hP : ιP ≫ gP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP)))
    (e : RC ⊗[ℝ] RP ≃ₐ[ℝ] R) :
    IsOpenImmersion (prodOpenImm gC gP ιC ιP hC hP e) := by
  have : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom),
      by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
        (RingHom.ext e.apply_symm_apply))).trans (Spec.map_id _),
      by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
        (RingHom.ext e.symm_apply_apply))).trans (Spec.map_id _)⟩
  -- Factor `pullback.map` into two pullback-along-one-leg open immersions.
  let m₁ : pullback (ιC ≫ gC) (ιP ≫ gP) ⟶ pullback (ιC ≫ gC) gP :=
    (pullbackSymmetry _ _).hom ≫ (pullbackRightPullbackFstIso gP (ιC ≫ gC) ιP).inv ≫ pullback.snd _ _ ≫ (pullbackSymmetry _ _).hom
  let m₂ : pullback (ιC ≫ gC) gP ⟶ pullback gC gP :=
    (pullbackRightPullbackFstIso gC gP ιC).inv ≫ pullback.snd ιC (pullback.fst gC gP)
  have hfac : pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ RP))) gC gP ιC ιP (𝟙 _)
      (by rw [Category.comp_id, hC]) (by rw [Category.comp_id, hP]) =
      (pullback.congrHom hC.symm hP.symm).hom ≫ m₁ ≫ m₂ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      simp only [Category.assoc, m₁, m₂, pullback.congrHom_hom]
      rw [← pullback.condition, pullbackRightPullbackFstIso_inv_fst_assoc,
        pullbackSymmetry_hom_comp_fst_assoc, pullbackRightPullbackFstIso_inv_snd_snd_assoc,
        pullbackSymmetry_hom_comp_snd_assoc, pullback.lift_fst_assoc, Category.comp_id]
    · rw [pullback.lift_snd]
      simp only [Category.assoc, m₁, m₂, pullback.congrHom_hom]
      rw [pullbackRightPullbackFstIso_inv_snd_snd, pullbackSymmetry_hom_comp_snd,
        ← pullback.condition, pullbackRightPullbackFstIso_inv_fst_assoc,
        pullbackSymmetry_hom_comp_fst_assoc, pullback.lift_snd_assoc, Category.comp_id]
  unfold prodOpenImm
  rw [hfac]
  infer_instance

lemma prodOpenImm_opensRange {XC XP : Scheme.{0}}
    (gC : XC ⟶ Spec (.of ℝ)) (gP : XP ⟶ Spec (.of ℝ))
    {RC RP R : Type} [CommRing RC] [CommRing RP] [CommRing R]
    [Algebra ℝ RC] [Algebra ℝ RP] [Algebra ℝ R]
    (ιC : Spec (.of RC) ⟶ XC) (ιP : Spec (.of RP) ⟶ XP)
    [IsOpenImmersion ιC] [IsOpenImmersion ιP]
    (hC : ιC ≫ gC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
    (hP : ιP ≫ gP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP)))
    (e : RC ⊗[ℝ] RP ≃ₐ[ℝ] R) :
    have := prodOpenImm_isOpenImmersion gC gP ιC ιP hC hP e
    (prodOpenImm gC gP ιC ιP hC hP e).opensRange =
      (pullback.fst gC gP) ⁻¹ᵁ ιC.opensRange ⊓ (pullback.snd gC gP) ⁻¹ᵁ ιP.opensRange := by
  have : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom),
      by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
        (RingHom.ext e.apply_symm_apply))).trans (Spec.map_id _),
      by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
        (RingHom.ext e.symm_apply_apply))).trans (Spec.map_id _)⟩
  ext z
  change z ∈ Set.range (prodOpenImm gC gP ιC ιP hC hP e).base ↔
    (pullback.fst gC gP).base z ∈ Set.range ιC.base ∧
    (pullback.snd gC gP).base z ∈ Set.range ιP.base
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨(Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        (pullbackSpecIso ℝ RC RP).inv ≫ pullback.fst _ _).base w, ?_⟩,
      ⟨(Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        (pullbackSpecIso ℝ RC RP).inv ≫ pullback.snd _ _).base w, ?_⟩⟩
    · change ((Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        (pullbackSpecIso ℝ RC RP).inv ≫ pullback.fst _ _) ≫ ιC).base w =
        (prodOpenImm gC gP ιC ιP hC hP e ≫ pullback.fst gC gP).base w
      have hmf : prodOpenImm gC gP ιC ιP hC hP e ≫ pullback.fst gC gP =
          Spec.map (CommRingCat.ofHom e.toRingHom) ≫
            (pullbackSpecIso ℝ RC RP).inv ≫ pullback.fst _ _ ≫ ιC := by
        simp only [prodOpenImm, Category.assoc, pullback.lift_fst]
      rw [hmf, Category.assoc, Category.assoc]
    · change ((Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        (pullbackSpecIso ℝ RC RP).inv ≫ pullback.snd _ _) ≫ ιP).base w =
        (prodOpenImm gC gP ιC ιP hC hP e ≫ pullback.snd gC gP).base w
      have hms : prodOpenImm gC gP ιC ιP hC hP e ≫ pullback.snd gC gP =
          Spec.map (CommRingCat.ofHom e.toRingHom) ≫
            (pullbackSpecIso ℝ RC RP).inv ≫ pullback.snd _ _ ≫ ιP := by
        simp only [prodOpenImm, Category.assoc, pullback.lift_snd]
      rw [hms, Category.assoc, Category.assoc]
  · rintro ⟨⟨xC, hxC⟩, ⟨xP, hxP⟩⟩
    obtain ⟨z₂, rfl⟩ : z ∈ Set.range (pullback.snd ιC (pullback.fst gC gP)).base := by
      rw [IsOpenImmersion.range_pullbackSnd]; exact ⟨xC, hxC⟩
    let z₂' : (pullback gP (ιC ≫ gC) : Scheme.{0}) :=
      ((pullbackRightPullbackFstIso gC gP ιC).hom ≫ (pullbackSymmetry (ιC ≫ gC) gP).hom).base z₂
    obtain ⟨z₁, hz₁⟩ : z₂' ∈ Set.range (pullback.snd ιP (pullback.fst gP (ιC ≫ gC))).base := by
      rw [IsOpenImmersion.range_pullbackSnd]
      refine ⟨xP, hxP.trans ?_⟩
      change (pullback.snd ιC (pullback.fst gC gP) ≫ pullback.snd gC gP).base z₂ =
        (((pullbackRightPullbackFstIso gC gP ιC).hom ≫ (pullbackSymmetry (ιC ≫ gC) gP).hom) ≫
          pullback.fst gP (ιC ≫ gC)).base z₂
      simp
    let z₀ : (pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℝ RP))) : Scheme.{0}) :=
      ((pullbackRightPullbackFstIso gP (ιC ≫ gC) ιP).hom ≫
        (pullbackSymmetry _ _).hom ≫ (pullback.congrHom hC hP).hom).base z₁
    let w : (Spec (.of R) : Scheme.{0}) :=
      ((pullbackSpecIso ℝ RC RP).hom ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)).base z₀
    refine ⟨w, ?_⟩
    have hw : (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (pullbackSpecIso ℝ RC RP).inv).base w = z₀ := by
      change (((pullbackSpecIso ℝ RC RP).hom ≫
        (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) ≫
        (pullbackSpecIso ℝ RC RP).inv)).base z₀ = z₀
      have he : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom e.toRingHom) = 𝟙 _ := by
        rw [← Spec.map_comp]
        exact (congr_arg Spec.map (CommRingCat.hom_ext
          (RingHom.ext e.symm_apply_apply))).trans (Spec.map_id _)
      rw [he, Category.id_comp, Iso.hom_inv_id]; rfl
    let m₁ : pullback (ιC ≫ gC) (ιP ≫ gP) ⟶ pullback (ιC ≫ gC) gP :=
      (pullbackSymmetry _ _).hom ≫ (pullbackRightPullbackFstIso gP (ιC ≫ gC) ιP).inv ≫
        pullback.snd _ _ ≫ (pullbackSymmetry _ _).hom
    let m₂ : pullback (ιC ≫ gC) gP ⟶ pullback gC gP :=
      (pullbackRightPullbackFstIso gC gP ιC).inv ≫ pullback.snd ιC (pullback.fst gC gP)
    have hfac : pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℝ RP))) gC gP ιC ιP (𝟙 _)
        (by rw [Category.comp_id, hC]) (by rw [Category.comp_id, hP]) =
        (pullback.congrHom hC.symm hP.symm).hom ≫ m₁ ≫ m₂ := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        simp only [Category.assoc, m₁, m₂, pullback.congrHom_hom]
        rw [← pullback.condition, pullbackRightPullbackFstIso_inv_fst_assoc,
          pullbackSymmetry_hom_comp_fst_assoc, pullbackRightPullbackFstIso_inv_snd_snd_assoc,
          pullbackSymmetry_hom_comp_snd_assoc, pullback.lift_fst_assoc, Category.comp_id]
      · rw [pullback.lift_snd]
        simp only [Category.assoc, m₁, m₂, pullback.congrHom_hom]
        rw [pullbackRightPullbackFstIso_inv_snd_snd, pullbackSymmetry_hom_comp_snd,
          ← pullback.condition, pullbackRightPullbackFstIso_inv_fst_assoc,
          pullbackSymmetry_hom_comp_fst_assoc, pullback.lift_snd_assoc, Category.comp_id]
    let pmap := pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ RP))) gC gP ιC ιP (𝟙 _)
      (by rw [Category.comp_id, hC]) (by rw [Category.comp_id, hP])
    have hpbase : (prodOpenImm gC gP ιC ιP hC hP e).base w = pmap.base z₀ := by
      rw [← hw]; rfl
    rw [hpbase, show pmap = (pullback.congrHom hC.symm hP.symm).hom ≫ m₁ ≫ m₂ from hfac]
    have hstep1 : ((pullback.congrHom hC.symm hP.symm).hom ≫ m₁).base z₀ =
        ((pullbackSymmetry gP (ιC ≫ gC)).hom).base z₂' := by
      rw [← hz₁]
      have hmor1 : ((pullbackRightPullbackFstIso gP (ιC ≫ gC) ιP).hom ≫
          (pullbackSymmetry (ιP ≫ gP) (ιC ≫ gC)).hom ≫ (pullback.congrHom hC hP).hom) ≫
          (pullback.congrHom hC.symm hP.symm).hom ≫ m₁ =
          pullback.snd ιP (pullback.fst gP (ιC ≫ gC)) ≫
            (pullbackSymmetry gP (ιC ≫ gC)).hom := by
        have hcg : ∀ {f₁ f₂ : Spec (.of RC) ⟶ Spec (.of ℝ)}
            {g₁ g₂ : Spec (.of RP) ⟶ Spec (.of ℝ)} (e₁ : f₁ = f₂) (e₂ : g₁ = g₂),
            (pullback.congrHom e₁ e₂).hom ≫ (pullback.congrHom e₁.symm e₂.symm).hom = 𝟙 _ := by
          intro _ _ _ _ e₁ e₂; subst e₁; subst e₂
          apply pullback.hom_ext <;>
            simp only [pullback.congrHom_hom, Category.assoc, Category.id_comp, Category.comp_id,
              pullback.lift_fst, pullback.lift_snd]
        rw [Category.assoc, Category.assoc, ← Category.assoc (pullback.congrHom hC hP).hom,
          hcg hC hP, Category.id_comp]
        have hsym1 : (pullbackSymmetry (ιP ≫ gP) (ιC ≫ gC)).hom ≫
            (pullbackSymmetry (ιC ≫ gC) (ιP ≫ gP)).hom = 𝟙 _ := by
          apply pullback.hom_ext <;> simp
        dsimp only [m₁]
        rw [← Category.assoc (pullbackSymmetry (ιP ≫ gP) (ιC ≫ gC)).hom, hsym1,
          Category.id_comp, Iso.hom_inv_id_assoc]
      exact congr_arg (fun φ => φ.base z₁) hmor1
    have hcomp_b : ((pullback.congrHom hC.symm hP.symm).hom ≫ m₁ ≫ m₂).base z₀ =
        m₂.base (((pullback.congrHom hC.symm hP.symm).hom ≫ m₁).base z₀) := rfl
    rw [hcomp_b, hstep1]
    have hmor2 : ((pullbackRightPullbackFstIso gC gP ιC).hom ≫
        (pullbackSymmetry (ιC ≫ gC) gP).hom) ≫
        (pullbackSymmetry gP (ιC ≫ gC)).hom ≫ m₂ =
        pullback.snd ιC (pullback.fst gC gP) := by
      have hsym2 : (pullbackSymmetry (ιC ≫ gC) gP).hom ≫
          (pullbackSymmetry gP (ιC ≫ gC)).hom = 𝟙 _ := by
        apply pullback.hom_ext <;> simp
      dsimp only [m₂]
      rw [Category.assoc, ← Category.assoc (pullbackSymmetry (ιC ≫ gC) gP).hom, hsym2,
        Category.id_comp, Iso.hom_inv_id_assoc]
    exact congr_arg (fun φ => φ.base z₂) hmor2

lemma prodOpenImm_natural {XC XP : Scheme.{0}}
    (gC : XC ⟶ Spec (.of ℝ)) (gP : XP ⟶ Spec (.of ℝ))
    {RC₁ RP₁ R₁ RC₂ RP₂ R₂ : Type}
    [CommRing RC₁] [CommRing RP₁] [CommRing R₁]
    [CommRing RC₂] [CommRing RP₂] [CommRing R₂]
    [Algebra ℝ RC₁] [Algebra ℝ RP₁] [Algebra ℝ R₁]
    [Algebra ℝ RC₂] [Algebra ℝ RP₂] [Algebra ℝ R₂]
    (ιC₁ : Spec (.of RC₁) ⟶ XC) (ιP₁ : Spec (.of RP₁) ⟶ XP)
    (hC₁ : ιC₁ ≫ gC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC₁)))
    (hP₁ : ιP₁ ≫ gP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP₁)))
    (e₁ : RC₁ ⊗[ℝ] RP₁ ≃ₐ[ℝ] R₁)
    (ιC₂ : Spec (.of RC₂) ⟶ XC) (ιP₂ : Spec (.of RP₂) ⟶ XP)
    (hC₂ : ιC₂ ≫ gC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC₂)))
    (hP₂ : ιP₂ ≫ gP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP₂)))
    (e₂ : RC₂ ⊗[ℝ] RP₂ ≃ₐ[ℝ] R₂)
    (φC : RC₁ →ₐ[ℝ] RC₂) (φP : RP₁ →ₐ[ℝ] RP₂) (φ : R₁ →+* R₂)
    (hιC : Spec.map (CommRingCat.ofHom φC.toRingHom) ≫ ιC₁ = ιC₂)
    (hιP : Spec.map (CommRingCat.ofHom φP.toRingHom) ≫ ιP₁ = ιP₂)
    (hφ : ∀ (a : RC₁) (b : RP₁), φ (e₁ (a ⊗ₜ[ℝ] b)) = e₂ (φC a ⊗ₜ[ℝ] φP b)) :
    Spec.map (CommRingCat.ofHom φ) ≫ prodOpenImm gC gP ιC₁ ιP₁ hC₁ hP₁ e₁ =
      prodOpenImm gC gP ιC₂ ιP₂ hC₂ hP₂ e₂ := by
  apply pullback.hom_ext
  · simp only [prodOpenImm, Category.assoc, pullback.lift_fst,
      pullbackSpecIso_inv_fst_assoc, ← hιC, ← Spec.map_comp_assoc]
    congr 2
    apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    change φ (e₁ (a ⊗ₜ[ℝ] 1)) = e₂ (φC a ⊗ₜ[ℝ] 1)
    simpa [map_one] using hφ a 1
  · simp only [prodOpenImm, Category.assoc, pullback.lift_snd,
      pullbackSpecIso_inv_snd_assoc, ← hιP, ← Spec.map_comp_assoc]
    congr 2
    apply CommRingCat.hom_ext; apply RingHom.ext; intro b
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    change φ (e₁ (1 ⊗ₜ[ℝ] b)) = e₂ (1 ⊗ₜ[ℝ] φP b)
    simpa [map_one] using hφ 1 b

lemma prodOpenImm_base {XC XP : Scheme.{0}}
    (gC : XC ⟶ Spec (.of ℝ)) (gP : XP ⟶ Spec (.of ℝ))
    {RC RP R : Type} [CommRing RC] [CommRing RP] [CommRing R]
    [Algebra ℝ RC] [Algebra ℝ RP] [Algebra ℝ R]
    (ιC : Spec (.of RC) ⟶ XC) (ιP : Spec (.of RP) ⟶ XP)
    (hC : ιC ≫ gC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
    (hP : ιP ≫ gP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP)))
    (e : RC ⊗[ℝ] RP ≃ₐ[ℝ] R) :
    prodOpenImm gC gP ιC ιP hC hP e ≫ (pullback.fst gC gP ≫ gC) =
      Spec.map (CommRingCat.ofHom (algebraMap ℝ R)) := by
  simp only [prodOpenImm, Category.assoc, pullback.lift_fst_assoc, hC,
    pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
  exact e.commutes r

/-- Canonical ring isomorphism `R ≃+* Γ(Z, U)` from an open immersion `ι : Spec R ⟶ Z` with
`ι.opensRange = U`, strictly natural under restriction. -/
def sectionsEquivOfOpenImm {Z : Scheme.{0}} {R : Type} [CommRing R]
    (ι : Spec (.of R) ⟶ Z) [IsOpenImmersion ι] (U : Z.Opens) (hU : ι.opensRange = U) :
    R ≃+* Γ(Z, U) :=
  ((Scheme.ΓSpecIso (.of R)).symm.trans ((ι.appIso ⊤).symm.trans
    (Z.presheaf.mapIso (eqToIso (by rw [Scheme.Hom.image_top_eq_opensRange, hU])).op))).commRingCatIsoToRingEquiv

lemma sectionsEquivOfOpenImm_natural {Z : Scheme.{0}} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (ι₁ : Spec (.of R₁) ⟶ Z) [IsOpenImmersion ι₁] (U₁ : Z.Opens) (hU₁ : ι₁.opensRange = U₁)
    (ι₂ : Spec (.of R₂) ⟶ Z) [IsOpenImmersion ι₂] (U₂ : Z.Opens) (hU₂ : ι₂.opensRange = U₂)
    (h : U₂ ≤ U₁) (φ : R₁ →+* R₂) (hι : Spec.map (CommRingCat.ofHom φ) ≫ ι₁ = ι₂) (r : R₁) :
    (Z.presheaf.map (homOfLE h).op).hom (sectionsEquivOfOpenImm ι₁ U₁ hU₁ r) =
      sectionsEquivOfOpenImm ι₂ U₂ hU₂ (φ r) := by
  let g : Spec (.of R₂) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom φ)
  have h1 : (Scheme.ΓSpecIso (.of R₁)).inv ≫ g.appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of R₂)).inv :=
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
  have hle_im : ι₂ ''ᵁ ⊤ ≤ ι₁ ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.image_top_eq_opensRange, hU₁, hU₂]; exact h
  have h2 : (ι₁.appIso ⊤).inv ≫ Z.presheaf.map (homOfLE hle_im).op =
      g.appTop ≫ (ι₂.appIso ⊤).inv := by
    rw [← cancel_mono (ι₂.appIso ⊤).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← cancel_epi (ι₁.appIso ⊤).hom, Iso.hom_inv_id_assoc]
    subst hι
    simp only [Scheme.Hom.appIso_hom', Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.comp_appLE]
    rw [← Category.assoc, Scheme.Hom.map_appLE]
    have hr := Scheme.Hom.comp_appLE g ι₁ (ι₁ ''ᵁ ⊤) (g ⁻¹ᵁ ⊤)
      (fun z _ => ⟨g.base z, trivial, rfl⟩)
    have htop : (g ≫ ι₁).appLE (ι₁ ''ᵁ ⊤) ⊤
        (fun z _ => ⟨g.base z, trivial, rfl⟩) =
        (g ≫ ι₁).appLE (ι₁ ''ᵁ ⊤) (g ⁻¹ᵁ ⊤)
        (fun z _ => ⟨g.base z, trivial, rfl⟩) := by
      congr 1
    exact htop.trans hr
  have hcomm :
      ((Scheme.ΓSpecIso (.of R₁)).inv ≫ (ι₁.appIso ⊤).inv ≫
        Z.presheaf.map (eqToHom (by rw [Scheme.Hom.image_top_eq_opensRange, hU₁])).op) ≫
        Z.presheaf.map (homOfLE h).op =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of R₂)).inv ≫ (ι₂.appIso ⊤).inv ≫
        Z.presheaf.map (eqToHom (by rw [Scheme.Hom.image_top_eq_opensRange, hU₂])).op := by
    have hmap : Z.presheaf.map (eqToHom (by rw [Scheme.Hom.image_top_eq_opensRange, hU₁])).op ≫
        Z.presheaf.map (homOfLE h).op =
        Z.presheaf.map (homOfLE hle_im).op ≫
        Z.presheaf.map (eqToHom (by rw [Scheme.Hom.image_top_eq_opensRange, hU₂])).op := by
      rw [← Functor.map_comp, ← Functor.map_comp]; rfl
    simp only [Category.assoc]
    rw [hmap, ← Category.assoc (ι₁.appIso ⊤).inv, h2, Category.assoc,
      ← Category.assoc (Scheme.ΓSpecIso (.of R₁)).inv, h1, Category.assoc]
  exact congr(($hcomm).hom r)

/-- Open immersions of charts and overlaps into `conicScheme` and `p1Scheme`. -/
def ιCChart (a : Bool) : Spec (.of (ConicAlg ℝ)) ⟶ conicScheme :=
  Spec.map (CommRingCat.ofHom (awayCEquiv a).toRingHom) ≫
    Proj.awayι AC (if a then cX 1 else cX 0) (by cases a <;> exact cX_mem _) (by norm_num)

def ιCOv : Spec (.of (ConicOv ℝ)) ⟶ conicScheme :=
  Spec.map (CommRingCat.ofHom awayCOvEquiv.toRingHom) ≫
    Proj.awayι AC (cX 0 * cX 1) cX_mul_mem (by norm_num)

def ιPChart (b : Bool) : Spec (.of ℝ[X]) ⟶ p1Scheme :=
  Spec.map (CommRingCat.ofHom (awayPEquiv b).toRingHom) ≫
    Proj.awayι AP (if b then pY 1 else pY 0) (by cases b <;> exact pY_mem _) (by norm_num)

def ιPOv : Spec (.of (LaurentPolynomial ℝ)) ⟶ p1Scheme :=
  Spec.map (CommRingCat.ofHom awayPOvEquiv.toRingHom) ≫
    Proj.awayι AP (pY 0 * pY 1) pY_mul_mem (by norm_num)

lemma isIso_spec_ringEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom),
    by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext e.apply_symm_apply))).trans (Spec.map_id _),
    by rw [← Spec.map_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext
      (RingHom.ext e.symm_apply_apply))).trans (Spec.map_id _)⟩

instance (a : Bool) : IsOpenImmersion (ιCChart a) := by have := isIso_spec_ringEquiv (awayCEquiv a); exact IsOpenImmersion.comp _ _
instance : IsOpenImmersion ιCOv := by have := isIso_spec_ringEquiv awayCOvEquiv; exact IsOpenImmersion.comp _ _
instance (b : Bool) : IsOpenImmersion (ιPChart b) := by have := isIso_spec_ringEquiv (awayPEquiv b); exact IsOpenImmersion.comp _ _
instance : IsOpenImmersion ιPOv := by have := isIso_spec_ringEquiv awayPOvEquiv; exact IsOpenImmersion.comp _ _

lemma ιCChart_range (a : Bool) :
    (ιCChart a).opensRange = Proj.basicOpen AC (if a then cX 1 else cX 0) := by
  have := isIso_spec_ringEquiv (awayCEquiv a)
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

lemma ιCOv_range :
    ιCOv.opensRange = Proj.basicOpen AC (cX 0) ⊓ Proj.basicOpen AC (cX 1) := by
  have := isIso_spec_ringEquiv awayCOvEquiv
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
    ((Proj.opensRange_awayι _ _ _ _).trans (Proj.basicOpen_mul AC (cX 0) (cX 1)))

lemma ιPChart_range (b : Bool) :
    (ιPChart b).opensRange = Proj.basicOpen AP (if b then pY 1 else pY 0) := by
  have := isIso_spec_ringEquiv (awayPEquiv b)
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

lemma ιPOv_range :
    ιPOv.opensRange = Proj.basicOpen AP (pY 0) ⊓ Proj.basicOpen AP (pY 1) := by
  have := isIso_spec_ringEquiv awayPOvEquiv
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
    ((Proj.opensRange_awayι _ _ _ _).trans (Proj.basicOpen_mul AP (pY 0) (pY 1)))

lemma ιCChart_fC (a : Bool) :
    ιCChart a ≫ fC = Spec.map (CommRingCat.ofHom (algebraMap ℝ (ConicAlg ℝ))) := by
  simp only [ιCChart, fC, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  change awayCEquiv a (HomogeneousLocalization.mk ⟨0, realToAC0 r, 1, ⟨0, pow_zero _⟩⟩) = _
  rw [awayCEquiv_mk]
  have hr : (realToAC0 r).1 = Ideal.Quotient.mk conicIdeal (MvPolynomial.C r) := rfl
  rw [hr]; cases a <;> simp [scEvalChart,     RingHom.algebraMap_toAlgebra, conicC]

lemma ιCOv_fC :
    ιCOv ≫ fC = Spec.map (CommRingCat.ofHom (algebraMap ℝ (ConicOv ℝ))) := by
  simp only [ιCOv, fC, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  change awayCOvEquiv (HomogeneousLocalization.mk ⟨0, realToAC0 r, 1, ⟨0, pow_zero _⟩⟩) = _
  rw [awayCOvEquiv_mk _ 0 (pow_zero _), pow_zero, mul_one]
  have hr : (realToAC0 r).1 = Ideal.Quotient.mk conicIdeal (MvPolynomial.C r) := rfl
  rw [hr]; simp [scEvalOv, RingHom.algebraMap_toAlgebra]

lemma ιPChart_fP (b : Bool) :
    ιPChart b ≫ fP = Spec.map (CommRingCat.ofHom (algebraMap ℝ ℝ[X])) := by
  simp only [ιPChart, fP, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  change awayPEquiv b (HomogeneousLocalization.mk ⟨0, realToAP0 r, 1, ⟨0, pow_zero _⟩⟩) = _
  have hr : (realToAP0 r).1 = MvPolynomial.C r := rfl
  rw [awayPEquiv_mk, hr]
  cases b <;> simp [spEvalChart, Polynomial.algebraMap_eq]

lemma ιPOv_fP :
    ιPOv ≫ fP = Spec.map (CommRingCat.ofHom (algebraMap ℝ (LaurentPolynomial ℝ))) := by
  simp only [ιPOv, fP, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  change awayPOvEquiv (HomogeneousLocalization.mk ⟨0, realToAP0 r, 1, ⟨0, pow_zero _⟩⟩) = _
  have hr : (realToAP0 r).1 = MvPolynomial.C r := rfl
  rw [awayPOvEquiv_mk _ 0 (pow_zero _), pow_zero, mul_one, hr]
  simp [spEvalOv]

def embedConicAlgHom (a : Bool) : ConicAlg ℝ →ₐ[ℝ] ConicOv ℝ :=
  { (if a then embedConic₁ ℝ else embedConic₀ ℝ) with
    commutes' := fun r => by
      cases a <;> simp [RingHom.algebraMap_toAlgebra,
        embedConic₀, embedConic₁, conicC, Polynomial.toLaurent_C, polyToInvLaurent] }

def embedP1AlgHom (b : Bool) : ℝ[X] →ₐ[ℝ] LaurentPolynomial ℝ :=
  { (if b then polyToInvLaurent ℝ else Polynomial.toLaurent) with
    commutes' := fun r => by
      cases b <;> simp [Polynomial.algebraMap_eq, Polynomial.toLaurent_C, polyToInvLaurent] }

lemma ιCOv_fac (a : Bool) :
    Spec.map (CommRingCat.ofHom (embedConicAlgHom a).toRingHom) ≫ ιCChart a = ιCOv := by
  dsimp only [ιCChart, ιCOv]
  rw [← Spec.map_comp_assoc, show CommRingCat.ofHom (awayCEquiv a).toRingHom ≫
      CommRingCat.ofHom (embedConicAlgHom a).toRingHom =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap AC
        (show (if a then cX 0 else cX 1) ∈ AC 1 by cases a <;> exact cX_mem _)
        (by cases a <;> simp [mul_comm])) ≫
      CommRingCat.ofHom awayCOvEquiv.toRingHom from
    CommRingCat.hom_ext (awayCOv_comp_awayMap a).symm,
    Spec.map_comp_assoc, Proj.SpecMap_awayMap_awayι]

lemma ιPOv_fac (b : Bool) :
    Spec.map (CommRingCat.ofHom (embedP1AlgHom b).toRingHom) ≫ ιPChart b = ιPOv := by
  dsimp only [ιPChart, ιPOv]
  rw [← Spec.map_comp_assoc, show CommRingCat.ofHom (awayPEquiv b).toRingHom ≫
      CommRingCat.ofHom (embedP1AlgHom b).toRingHom =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap AP
        (show (if b then pY 0 else pY 1) ∈ AP 1 by cases b <;> exact pY_mem _)
        (by cases b <;> simp [mul_comm])) ≫
      CommRingCat.ofHom awayPOvEquiv.toRingHom from
    CommRingCat.hom_ext (awayPOv_comp_awayMap b).symm,
    Spec.map_comp_assoc, Proj.SpecMap_awayMap_awayι]

/-- Universal `ℝ`-algebra tensor isomorphisms with `ℝ[X]` and `LaurentPolynomial ℝ`. -/
def tensorPolyEquiv (B : Type) [CommRing B] [Algebra ℝ B] :
    B ⊗[ℝ] ℝ[X] ≃ₐ[ℝ] B[X] := by
  let cAlg : B →ₐ[ℝ] B[X] :=
    { Polynomial.C with commutes' := fun r => by rw [IsScalarTower.algebraMap_apply ℝ B B[X], Polynomial.algebraMap_eq]; rfl }
  let xAlg : ℝ[X] →ₐ[ℝ] B[X] := Polynomial.aeval (X : B[X])
  let fwd : B ⊗[ℝ] ℝ[X] →ₐ[ℝ] B[X] :=
    Algebra.TensorProduct.lift cAlg xAlg (fun _ _ => Commute.all _ _)
  let incL : B →ₐ[ℝ] B ⊗[ℝ] ℝ[X] := Algebra.TensorProduct.includeLeft
  let bwd : B[X] →ₐ[ℝ] B ⊗[ℝ] ℝ[X] :=
    { Polynomial.eval₂RingHom incL.toRingHom ((1 : B) ⊗ₜ[ℝ] X) with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply ℝ B B[X], Polynomial.algebraMap_eq]
        change (Polynomial.eval₂RingHom incL.toRingHom ((1 : B) ⊗ₜ[ℝ] X))
          (Polynomial.C (algebraMap ℝ B r)) = algebraMap ℝ (B ⊗[ℝ] ℝ[X]) r
        rw [coe_eval₂RingHom, eval₂_C]
        simp [incL, Algebra.TensorProduct.algebraMap_apply] }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial]
      have hb1 : bwd (Polynomial.C b * X ^ n) = (b ⊗ₜ[ℝ] (1 : ℝ[X])) * ((1 : B) ⊗ₜ[ℝ] X) ^ n := by
        dsimp only [bwd, AlgHom.coe_mk]
        rw [coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow]; rfl
      change fwd (bwd (Polynomial.C b * X ^ n)) = Polynomial.C b * X ^ n
      rw [hb1, map_mul, map_pow]
      simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul, xAlg, aeval_X]
      rfl
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro b
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply,
        fwd, bwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one, cAlg, AlgHom.coe_mk,
        coe_eval₂RingHom, eval₂_C]
      rfl
    · apply AlgHom.ext; intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [AlgHom.comp_apply, map_add] at hp hq ⊢; rw [hp, hq]
      | monomial n r =>
        rw [← C_mul_X_pow_eq_monomial]
        have hf1 : fwd ((1 : B) ⊗ₜ[ℝ] (Polynomial.C r * X ^ n)) =
            Polynomial.C (algebraMap ℝ B r) * X ^ n := by
          simp [fwd, xAlg]
        have hb1 : bwd (Polynomial.C (algebraMap ℝ B r) * X ^ n) =
            (algebraMap ℝ B r ⊗ₜ[ℝ] (1 : ℝ[X])) * ((1 : B) ⊗ₜ[ℝ] (X ^ n : ℝ[X])) := by
          dsimp only [bwd, AlgHom.coe_mk]
          rw [coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, Algebra.TensorProduct.tmul_pow, one_pow]; rfl
        have hr1 : (algebraMap ℝ B r ⊗ₜ[ℝ] (1 : ℝ[X])) = (1 : B) ⊗ₜ[ℝ] Polynomial.C r := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
            ← Algebra.algebraMap_eq_smul_one, Polynomial.algebraMap_eq]
        change bwd (fwd ((1 : B) ⊗ₜ[ℝ] (Polynomial.C r * X ^ n))) =
          (1 : B) ⊗ₜ[ℝ] (Polynomial.C r * X ^ n)
        rw [hf1, hb1, hr1]
        exact (Algebra.TensorProduct.tmul_mul_tmul (R := ℝ)
          (1 : B) 1 (Polynomial.C r) (X ^ n)).trans (by rw [one_mul])

def tensorLaurentEquiv (B : Type) [CommRing B] [Algebra ℝ B] :
    B ⊗[ℝ] LaurentPolynomial ℝ ≃ₐ[ℝ] LaurentPolynomial B := by
  let bC : B →ₐ[ℝ] LaurentPolynomial B :=
    { LaurentPolynomial.C with
      commutes' := fun r => rfl }
  let tUnit : (B ⊗[ℝ] LaurentPolynomial ℝ)ˣ :=
    ⟨1 ⊗ₜ[ℝ] LaurentPolynomial.T 1, 1 ⊗ₜ[ℝ] LaurentPolynomial.T (-1),
      by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero]; rfl,
      by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero]; rfl⟩
  let lB : LaurentPolynomial ℝ →ₐ[ℝ] LaurentPolynomial B :=
    { AddMonoidAlgebra.liftNCRingHom (LaurentPolynomial.C.comp (algebraMap ℝ B))
        ({ toFun := fun n : Multiplicative ℤ => LaurentPolynomial.T n.toAdd
           map_one' := LaurentPolynomial.T_zero
           map_mul' := fun m n => LaurentPolynomial.T_add m.toAdd n.toAdd } :
          Multiplicative ℤ →* LaurentPolynomial B)
        (fun _ _ => Commute.all _ _) with
      commutes' := fun r =>
        (AddMonoidAlgebra.liftNC_single _ _ 0 r).trans (by simp [LaurentPolynomial.T_zero]) }
  let fwd : B ⊗[ℝ] LaurentPolynomial ℝ →ₐ[ℝ] LaurentPolynomial B :=
    Algebra.TensorProduct.lift bC lB (fun _ _ => Commute.all _ _)
  let bwd : LaurentPolynomial B →ₐ[ℝ] B ⊗[ℝ] LaurentPolynomial ℝ :=
    { AddMonoidAlgebra.liftNCRingHom (Algebra.TensorProduct.includeLeft : B →ₐ[ℝ] B ⊗[ℝ] LaurentPolynomial ℝ).toRingHom
        (MonoidHom.mk (OneHom.mk (fun n : Multiplicative ℤ => ((tUnit ^ n.toAdd : _) : _)) (by simp))
        (fun m n => by dsimp only; rw [toAdd_mul, _root_.zpow_add, Units.val_mul]))
        (fun _ _ => Commute.all _ _) with
      commutes' := fun r =>
        (AddMonoidAlgebra.liftNC_single _ _ 0 (algebraMap ℝ B r)).trans
          (by simp [Algebra.TensorProduct.algebraMap_apply]) }
  have hbC' (b : B) : bwd (LaurentPolynomial.C b) = b ⊗ₜ[ℝ] 1 :=
    (AddMonoidAlgebra.liftNC_single _ _ 0 b).trans
      (by change (b ⊗ₜ[ℝ] (1 : LaurentPolynomial ℝ)) * (tUnit ^ (0 : ℤ)).1 = _
          rw [zpow_zero, Units.val_one, mul_one])
  have hlBT (n : ℤ) : lB (LaurentPolynomial.T n) = LaurentPolynomial.T n :=
    (AddMonoidAlgebra.liftNC_single _ _ n (1 : ℝ)).trans
      (by change LaurentPolynomial.C (algebraMap ℝ B 1) * _ = _; rw [map_one, map_one, one_mul]; rfl)
  have hlBC (r : ℝ) : lB (LaurentPolynomial.C r) = LaurentPolynomial.C (algebraMap ℝ B r) :=
    (AddMonoidAlgebra.liftNC_single _ _ 0 r).trans
      (by change LaurentPolynomial.C (algebraMap ℝ B r) * LaurentPolynomial.T 0 = _
          rw [LaurentPolynomial.T_zero, mul_one])
  have hbwd_T (n : ℤ) : bwd (LaurentPolynomial.T n) = 1 ⊗ₜ[ℝ] LaurentPolynomial.T n := by
    have hpow : (tUnit ^ n : (B ⊗[ℝ] LaurentPolynomial ℝ)ˣ).1 = 1 ⊗ₜ[ℝ] LaurentPolynomial.T n := by
      cases n with
      | ofNat m =>
        induction m with
        | zero => rw [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, Units.val_one, LaurentPolynomial.T_zero]; rfl
        | succ m ih =>
          have hs : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
          rw [hs, _root_.zpow_add, Units.val_mul, zpow_one, ih]
          change (1 ⊗ₜ[ℝ] LaurentPolynomial.T (Int.ofNat m)) * (1 ⊗ₜ[ℝ] LaurentPolynomial.T 1) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add]
      | negSucc m =>
        induction m with
        | zero => simp [tUnit]
        | succ m ih =>
          have hns : Int.negSucc (m + 1) = Int.negSucc m + (-1) := rfl
          rw [hns, _root_.zpow_add, Units.val_mul, ih, _root_.zpow_neg_one]
          change (1 ⊗ₜ[ℝ] LaurentPolynomial.T (Int.negSucc m)) * (1 ⊗ₜ[ℝ] LaurentPolynomial.T (-1)) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add]
    exact (AddMonoidAlgebra.liftNC_single _ _ n (1 : B)).trans
      (by change (1 : B ⊗[ℝ] LaurentPolynomial ℝ) * (tUnit ^ n).1 = _; rw [hpow, one_mul])
  exact AlgEquiv.ofAlgHom fwd bwd (by
    apply AlgHom.ext; intro p
    refine LaurentPolynomial.induction_on' p (fun a b ha hb => by simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at ha hb ⊢; rw [ha, hb]) ?_
    intro n b
    change fwd (bwd (LaurentPolynomial.C b * LaurentPolynomial.T n)) = _
    rw [map_mul, hbC', hbwd_T, map_mul]
    dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
      map_one, mul_one, map_one, one_mul, hlBT]; rfl
  ) (by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro b
      change bwd (fwd (b ⊗ₜ[ℝ] 1)) = b ⊗ₜ[ℝ] 1
      have hfb : fwd (b ⊗ₜ[ℝ] 1) = LaurentPolynomial.C b := by
        dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
      rw [hfb, hbC']
    · apply AlgHom.ext; intro p
      refine LaurentPolynomial.induction_on' p (fun a b ha hb => by simp only [AlgHom.comp_apply, map_add] at ha hb ⊢; rw [ha, hb]) ?_
      intro n r
      change bwd (fwd (1 ⊗ₜ[ℝ] (LaurentPolynomial.C r * LaurentPolynomial.T n))) =
        1 ⊗ₜ[ℝ] (LaurentPolynomial.C r * LaurentPolynomial.T n)
      have hfr : fwd (1 ⊗ₜ[ℝ] (LaurentPolynomial.C r * LaurentPolynomial.T n)) =
          LaurentPolynomial.C (algebraMap ℝ B r) * LaurentPolynomial.T n := by
        dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, map_mul, hlBC, hlBT]
      rw [hfr, map_mul, hbC', hbwd_T,
        Algebra.TensorProduct.tmul_mul_tmul (R := ℝ)
          (algebraMap ℝ B r) 1 1 (LaurentPolynomial.T n),
        mul_one, one_mul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        Algebra.smul_def]; rfl)

/-- Proof of `IsIntegral surfaceX`: covered by 4 nonempty open integral schemes `Spec ((ConicAlg ℝ)[s])`,
all meeting pairwise in the nonempty overlap `Spec (LaurentPolynomial (ConicOv ℝ))`. -/
lemma surfaceX_isIntegral : IsIntegral surfaceX := by
  let ιX (i : Bool × Bool) : Spec (.of (ConicAlg ℝ)[X]) ⟶ surfaceX :=
    prodOpenImm fC fP (ιCChart i.1) (ιPChart i.2) (ιCChart_fC i.1) (ιPChart_fP i.2)
      (tensorPolyEquiv (ConicAlg ℝ))
  have hImmX (i : Bool × Bool) : IsOpenImmersion (ιX i) :=
    prodOpenImm_isOpenImmersion fC fP (ιCChart i.1) (ιPChart i.2) _ _ _
  let ιXOv : Spec (.of (LaurentPolynomial (ConicOv ℝ))) ⟶ surfaceX :=
    prodOpenImm fC fP ιCOv ιPOv ιCOv_fC ιPOv_fP (tensorLaurentEquiv (ConicOv ℝ))
  have hImmOv : IsOpenImmersion ιXOv :=
    prodOpenImm_isOpenImmersion fC fP ιCOv ιPOv _ _ _
  have hcover : ∀ z : surfaceX, ∃ i : Bool × Bool, z ∈ (ιX i).opensRange := by
    intro z
    have hzC : (pullback.fst fC fP).base z ∈ (⊤ : conicScheme.Opens) := trivial
    rw [← conic_cover, TopologicalSpace.Opens.mem_sup] at hzC
    have hzP : (pullback.snd fC fP).base z ∈ (⊤ : p1Scheme.Opens) := trivial
    rw [← p1_cover, TopologicalSpace.Opens.mem_sup] at hzP
    have ha : ∃ a : Bool, (pullback.fst fC fP).base z ∈ (ιCChart a).opensRange := by
      rcases hzC with h | h
      · exact ⟨false, by rwa [ιCChart_range]⟩
      · exact ⟨true, by rwa [ιCChart_range]⟩
    have hb : ∃ b : Bool, (pullback.snd fC fP).base z ∈ (ιPChart b).opensRange := by
      rcases hzP with h | h
      · exact ⟨false, by rwa [ιPChart_range]⟩
      · exact ⟨true, by rwa [ιPChart_range]⟩
    obtain ⟨a, ha⟩ := ha; obtain ⟨b, hb⟩ := hb
    refine ⟨(a, b), ?_⟩
    dsimp only [ιX]; exact (SetLike.ext_iff.mp (prodOpenImm_opensRange fC fP (ιCChart a) (ιPChart b) (ιCChart_fC a) (ιPChart_fP b) (tensorPolyEquiv (ConicAlg ℝ))) z).mpr ⟨ha, hb⟩
  have hOv_sub (i : Bool × Bool) : (ιXOv.opensRange : Set surfaceX) ⊆ (ιX i).opensRange := by
    dsimp only [ιXOv, ιX]; intro z hz
    have hz' := (SetLike.ext_iff.mp (prodOpenImm_opensRange fC fP ιCOv ιPOv ιCOv_fC ιPOv_fP (tensorLaurentEquiv (ConicOv ℝ))) z).mp hz
    refine (SetLike.ext_iff.mp (prodOpenImm_opensRange fC fP (ιCChart i.1) (ιPChart i.2) (ιCChart_fC i.1) (ιPChart_fP i.2) (tensorPolyEquiv (ConicAlg ℝ))) z).mpr ?_
    rcases hz' with ⟨hzC, hzP⟩
    rw [ιCOv_range] at hzC
    rw [ιPOv_range] at hzP
    refine ⟨?_, ?_⟩
    · rw [ιCChart_range]
      cases i.1 <;> [exact hzC.1; exact hzC.2]
    · rw [ιPChart_range]
      cases i.2 <;> [exact hzP.1; exact hzP.2]
  have hOv_ne : (ιXOv.opensRange : Set surfaceX).Nonempty := by
    have : Nontrivial (LaurentPolynomial (ConicOv ℝ)) := inferInstance
    have : Nonempty (Spec (.of (LaurentPolynomial (ConicOv ℝ)))) :=
      PrimeSpectrum.instNonemptyOfNontrivial
    exact ⟨ιXOv.base (Classical.arbitrary _), Classical.arbitrary _, rfl⟩
  have hIrrChart (i : Bool × Bool) : IsPreirreducible ((ιX i).opensRange : Set surfaceX) := by
    have : IsIntegral (Spec (.of (ConicAlg ℝ)[X])) := inferInstance
    have : IrreducibleSpace (Spec (.of (ConicAlg ℝ)[X])) := inferInstance
    simpa only [Scheme.Hom.coe_opensRange, Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (X := Spec (.of (ConicAlg ℝ)[X]))).isPreirreducible.image
        (ιX i).base (ιX i).continuous.continuousOn
  have : IrreducibleSpace surfaceX :=
    { toPreirreducibleSpace := ⟨fun U V hU hV hUV hUnV => by
        obtain ⟨zU, _, hzU⟩ := hUV
        obtain ⟨zV, _, hzV⟩ := hUnV
        obtain ⟨i, hi⟩ := hcover zU
        obtain ⟨j, hj⟩ := hcover zV
        obtain ⟨w, hw⟩ := hOv_ne
        have hUi : ((ιX i).opensRange.1 ∩ U).Nonempty := ⟨zU, hi, hzU⟩
        have hOvi : ((ιX i).opensRange.1 ∩ ιXOv.opensRange.1).Nonempty := ⟨w, hOv_sub i hw, hw⟩
        obtain ⟨p, _, hpU, hpOv⟩ := hIrrChart i U ιXOv.opensRange.1 hU ιXOv.opensRange.2 hUi hOvi
        have hUj : ((ιX j).opensRange.1 ∩ U).Nonempty := ⟨p, hOv_sub j hpOv, hpU⟩
        have hVj : ((ιX j).opensRange.1 ∩ V).Nonempty := ⟨zV, hj, hzV⟩
        obtain ⟨q, _, hqU, hqV⟩ := hIrrChart j U V hU hV hUj hVj
        exact ⟨q, trivial, hqU, hqV⟩⟩
      toNonempty := let ⟨w, _⟩ := hOv_ne; ⟨w⟩ }
  have : IsReduced surfaceX := by
    have : ∀ z : surfaceX, _root_.IsReduced (surfaceX.presheaf.stalk z) := fun z => by
      obtain ⟨i, x, rfl⟩ := hcover z
      have : IsReduced (Spec (.of (ConicAlg ℝ)[X])) := inferInstance
      have : IsIso ((ιX i).stalkMap x) := inferInstance
      let e := (asIso ((ιX i).stalkMap x)).commRingCatIsoToRingEquiv
      refine ⟨fun f ⟨n, hn⟩ => e.injective ?_⟩
      have h0 : e f ^ n = 0 := by rw [← map_pow, hn, map_zero]
      exact (eq_zero_of_pow_eq_zero h0).trans e.map_zero.symm
    exact @isReduced_of_isReduced_stalk surfaceX this
  exact isIntegral_of_irreducibleSpace_of_isReduced surfaceX

/-- Tensor equivalences `(ConicAlg ℝ)[X] ≃ₐ[ℝ] ConicAlg ℝ[X]` and
`(ConicOv ℝ)[X] ≃ₐ[ℝ] ConicOv ℝ[X]` for base-changing from `X` to `Y = X ×_ℝ 𝔸¹_ℝ`. -/
lemma algebraMap_real_conicAlgRX (r : ℝ) :
    algebraMap ℝ (ConicAlg ℝ[X]) r = conicC ℝ[X] (Polynomial.C r) := by
  rw [IsScalarTower.algebraMap_apply ℝ ℝ[X] (ConicAlg ℝ[X]),
    Polynomial.algebraMap_apply, AdjoinRoot.algebraMap_eq']; rfl

lemma algebraMap_real_conicOvRX (r : ℝ) :
    algebraMap ℝ (ConicOv ℝ[X]) r =
      AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C (Polynomial.C r)) := by
  rw [IsScalarTower.algebraMap_apply ℝ ℝ[X] (ConicOv ℝ[X]),
    Polynomial.algebraMap_apply,
    IsScalarTower.algebraMap_apply ℝ[X] (LaurentPolynomial ℝ[X]) (ConicOv ℝ[X]),
    AdjoinRoot.algebraMap_eq]; rfl

def conicAlgPolyEquiv : (ConicAlg ℝ)[X] ≃ₐ[ℝ] ConicAlg ℝ[X] := by
  let cMap : ConicAlg ℝ →+* ConicAlg ℝ[X] :=
    AdjoinRoot.lift (Polynomial.eval₂RingHom ((conicC ℝ[X]).comp Polynomial.C) (conicU ℝ[X]))
      (conicV ℝ[X]) (by
        dsimp only [conicModPoly]; rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow,
          coe_eval₂RingHom, eval₂_X]
        exact (add_comm _ _).trans (conic_rel ℝ[X]))
  let fwd : (ConicAlg ℝ)[X] →ₐ[ℝ] ConicAlg ℝ[X] :=
    { Polynomial.eval₂RingHom cMap (conicC ℝ[X] X) with
      commutes' := fun r => by
        simp [cMap, algebraMap_real_conicAlgRX,
          RingHom.algebraMap_toAlgebra, conicC] }
  let tMap : ℝ[X] →+* (ConicAlg ℝ)[X] := Polynomial.mapRingHom (conicC ℝ)
  let bwd : ConicAlg ℝ[X] →ₐ[ℝ] (ConicAlg ℝ)[X] :=
    { AdjoinRoot.lift (Polynomial.eval₂RingHom tMap (Polynomial.C (conicU ℝ)))
        (Polynomial.C (conicV ℝ)) (by
          dsimp only [conicModPoly]; rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow,
            coe_eval₂RingHom, eval₂_X]
          change Polynomial.C (conicV ℝ) ^ 2 + (Polynomial.C 1 + Polynomial.C (conicU ℝ) ^ 2) = 0
          rw [← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_add, ← Polynomial.C_add]
          exact (congr_arg Polynomial.C ((add_comm _ _).trans (conic_rel ℝ))).trans C_0) with
      commutes' := fun r => by
        simp [tMap, algebraMap_real_conicAlgRX,
          RingHom.algebraMap_toAlgebra, conicC] }
  exact AlgEquiv.ofAlgHom fwd bwd (by
    apply AlgHom.ext; intro x
    exact DFunLike.congr_fun (show fwd.toRingHom.comp bwd.toRingHom = RingHom.id _ from by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
        | monomial n r =>
          simp [fwd, bwd, tMap, cMap, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, conicC]
      · simp [fwd, bwd, cMap, conicU]
    · simp [fwd, bwd, cMap, conicV]) x
  ) (by
    apply AlgHom.ext; intro x
    exact DFunLike.congr_fun (show bwd.toRingHom.comp fwd.toRingHom = RingHom.id _ from by
    apply Polynomial.ringHom_ext'
    · apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro r; simp [fwd, bwd, cMap, tMap, conicC]
        · simp [fwd, bwd, cMap, conicU]
      · simp [fwd, bwd, cMap, conicV]
    · simp [fwd, bwd, tMap, conicC]) x)

def conicOvPolyEquiv : (ConicOv ℝ)[X] ≃ₐ[ℝ] ConicOv ℝ[X] := by
  let lMap : LaurentPolynomial ℝ →+* ConicOv ℝ[X] :=
    AddMonoidAlgebra.liftNCRingHom
      ((AdjoinRoot.of (conicOvModPoly ℝ[X])).comp (LaurentPolynomial.C.comp Polynomial.C))
      (MonoidHom.mk
        (OneHom.mk (fun n : Multiplicative ℤ =>
          AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.T n.toAdd))
          (by rw [toAdd_one, LaurentPolynomial.T_zero, map_one]))
        (fun m n => by dsimp only; rw [toAdd_mul, LaurentPolynomial.T_add, map_mul]))
      (fun _ _ => Commute.all _ _)
  have hlMap_CT (r : ℝ) (n : ℤ) :
      lMap (LaurentPolynomial.C r * LaurentPolynomial.T n) =
        AdjoinRoot.of (conicOvModPoly ℝ[X])
          (LaurentPolynomial.C (Polynomial.C r) * LaurentPolynomial.T n) := by
    rw [← single_eq_CT]
    exact (AddMonoidAlgebra.liftNC_single _ _ n r).trans (by simp [map_mul])
  have hlT1 : lMap (LaurentPolynomial.T 1) = ovU ℝ[X] := by
    simpa [ovU] using hlMap_CT 1 1
  let cMap : ConicOv ℝ →+* ConicOv ℝ[X] :=
    AdjoinRoot.lift lMap (ovV ℝ[X]) (by
      dsimp only [conicOvModPoly]
      rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow, hlT1, add_comm]
      exact ov_rel ℝ[X])
  let fwd : (ConicOv ℝ)[X] →ₐ[ℝ] ConicOv ℝ[X] :=
    { Polynomial.eval₂RingHom cMap (AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X)) with
      commutes' := fun r => by
        have h1 : (Polynomial.eval₂RingHom cMap
            (AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X)))
            (Polynomial.C (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.C r))) =
            AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C (Polynomial.C r)) := by
          rw [coe_eval₂RingHom, eval₂_C, AdjoinRoot.lift_of]
          simpa [LaurentPolynomial.T_zero] using hlMap_CT r 0
        exact h1 }
  let uUnit : ((ConicOv ℝ)[X])ˣ :=
    ⟨Polynomial.C (ovU ℝ), Polynomial.C (ovUInv ℝ),
      by rw [← Polynomial.C_mul, ovU_mul_inv, Polynomial.C_1],
      by rw [← Polynomial.C_mul, mul_comm, ovU_mul_inv, Polynomial.C_1]⟩
  let tMap : ℝ[X] →+* (ConicOv ℝ)[X] :=
    Polynomial.mapRingHom ((AdjoinRoot.of (conicOvModPoly ℝ)).comp LaurentPolynomial.C)
  let lBwd : LaurentPolynomial ℝ[X] →+* (ConicOv ℝ)[X] :=
    AddMonoidAlgebra.liftNCRingHom tMap
      (MonoidHom.mk
        (OneHom.mk (fun n : Multiplicative ℤ => (uUnit ^ n.toAdd).1) (by simp))
        (fun m n => by dsimp only; rw [toAdd_mul, _root_.zpow_add, Units.val_mul]))
      (fun _ _ => Commute.all _ _)
  have hlBwdT (n : ℤ) : lBwd (LaurentPolynomial.T n) =
      Polynomial.C (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n)) := by
    have hpow : (uUnit ^ n).1 =
        Polynomial.C (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n)) := by
      cases n with
      | ofNat m =>
        induction m with
        | zero => simp [LaurentPolynomial.T_zero]
        | succ m ih =>
          have hs : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
          rw [hs, _root_.zpow_add, Units.val_mul, zpow_one, ih]
          change Polynomial.C _ * Polynomial.C (ovU ℝ) = _
          rw [← Polynomial.C_mul, ovU, ← map_mul, ← LaurentPolynomial.T_add]
      | negSucc m =>
        induction m with
        | zero => simp [uUnit, ovUInv]
        | succ m ih =>
          have hns : Int.negSucc (m + 1) = Int.negSucc m + (-1) := rfl
          rw [hns, _root_.zpow_add, Units.val_mul, ih, _root_.zpow_neg_one]
          change Polynomial.C _ * Polynomial.C (ovUInv ℝ) = _
          rw [← Polynomial.C_mul, ovUInv, ← map_mul, ← LaurentPolynomial.T_add]
    exact (AddMonoidAlgebra.liftNC_single _ _ n (1 : ℝ[X])).trans (by simpa using hpow)
  have hlBwdC (p : ℝ[X]) : lBwd (LaurentPolynomial.C p) = tMap p :=
    (AddMonoidAlgebra.liftNC_single _ _ 0 p).trans (by simp)
  have hlBwd_rel : eval₂ lBwd (Polynomial.C (ovV ℝ)) (conicOvModPoly ℝ[X]) = 0 := by
        dsimp only [conicOvModPoly]
        rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow, hlBwdT 1]
        change Polynomial.C (ovV ℝ) ^ 2 + (1 + Polynomial.C (ovU ℝ) ^ 2) = 0
        rw [← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_1, ← Polynomial.C_add,
          ← Polynomial.C_add]
        exact (congr_arg Polynomial.C ((add_comm _ _).trans (ov_rel ℝ))).trans C_0
  let bwd : ConicOv ℝ[X] →ₐ[ℝ] (ConicOv ℝ)[X] :=
    { AdjoinRoot.lift lBwd (Polynomial.C (ovV ℝ)) hlBwd_rel with
      commutes' := fun r => by
        have h1 : lBwd (LaurentPolynomial.C (Polynomial.C r)) =
            Polynomial.C (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.C r)) := by
          rw [hlBwdC]; simp [tMap]
        exact (AdjoinRoot.lift_of hlBwd_rel).trans h1 }
  have hfb : fwd.toRingHom.comp bwd.toRingHom = RingHom.id _ := by
    have hfp (p : ℝ[X]) : fwd (tMap p) = AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C p) := by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
      | monomial k r =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hc : fwd (tMap (Polynomial.C r)) =
            AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C (Polynomial.C r)) := by
          dsimp only [tMap]; rw [Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.comp_apply]
          exact (fwd.commutes r : _)
        have hx : fwd (tMap X) =
            AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X) := by
          change fwd (Polynomial.map _ X) = _
          rw [Polynomial.map_X]
          exact eval₂_X _ _
        rw [hc, hx, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
    have hfT (n : ℤ) : fwd (Polynomial.C (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n))) =
        AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.T n) := by
      have h1 : fwd (Polynomial.C (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n))) =
          cMap (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n)) := eval₂_C _ _
      rw [h1]; exact (AdjoinRoot.lift_of (h := _)).trans (by simpa using hlMap_CT 1 n)
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext; intro q
      refine LaurentPolynomial.induction_on' q
        (fun a b ha hb => by simp only [RingHom.comp_apply, map_add] at ha hb ⊢; rw [ha, hb]) ?_
      intro n p
      change fwd (bwd (AdjoinRoot.of (conicOvModPoly ℝ[X])
        (LaurentPolynomial.C p * LaurentPolynomial.T n))) = _
      have hb1 : bwd (AdjoinRoot.of (conicOvModPoly ℝ[X])
          (LaurentPolynomial.C p * LaurentPolynomial.T n)) =
          tMap p * Polynomial.C (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n)) := by
        have hbo : bwd (AdjoinRoot.of (conicOvModPoly ℝ[X])
            (LaurentPolynomial.C p * LaurentPolynomial.T n)) =
            lBwd (LaurentPolynomial.C p * LaurentPolynomial.T n) :=
          AdjoinRoot.lift_of hlBwd_rel
        rw [hbo, map_mul, hlBwdC, hlBwdT]
      rw [hb1, map_mul, hfp, hfT, ← map_mul (AdjoinRoot.of _)]; rfl
    · change fwd (bwd (ovV ℝ[X])) = ovV ℝ[X]
      have h1 : bwd (ovV ℝ[X]) = Polynomial.C (ovV ℝ) := AdjoinRoot.lift_root hlBwd_rel
      rw [h1]; simp only [fwd, cMap, ovV, AlgHom.coe_mk, coe_eval₂RingHom, eval₂_C, AdjoinRoot.lift_root]
  have hbf : bwd.toRingHom.comp fwd.toRingHom = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext; intro q
        refine LaurentPolynomial.induction_on' q
          (fun a b ha hb => by simp only [RingHom.comp_apply, map_add] at ha hb ⊢; rw [ha, hb]) ?_
        intro n r
        simp only [RingHom.comp_apply, RingHom.id_apply, fwd, coe_eval₂RingHom, eval₂_C]
        rw [AdjoinRoot.lift_of, hlMap_CT]
        have hbo : bwd.toRingHom (AdjoinRoot.of (conicOvModPoly ℝ[X])
            (LaurentPolynomial.C (Polynomial.C r) * LaurentPolynomial.T n)) =
            lBwd (LaurentPolynomial.C (Polynomial.C r) * LaurentPolynomial.T n) :=
          AdjoinRoot.lift_of hlBwd_rel
        rw [hbo, map_mul, hlBwdC, hlBwdT]
        dsimp only [tMap]; rw [Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.comp_apply,
          ← Polynomial.C_mul, ← map_mul]
      · change bwd (fwd (Polynomial.C (ovV ℝ))) = Polynomial.C (ovV ℝ)
        have h1 : fwd (Polynomial.C (ovV ℝ)) = ovV ℝ[X] := by
          simp only [fwd, cMap, ovV, AlgHom.coe_mk, coe_eval₂RingHom, eval₂_C, AdjoinRoot.lift_root]
        rw [h1]
        exact AdjoinRoot.lift_root hlBwd_rel
    · change bwd (fwd X) = X
      have hfx : fwd X = AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X) := eval₂_X _ _
      rw [hfx]
      have h2 : bwd (AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X)) = lBwd (LaurentPolynomial.C X) := AdjoinRoot.lift_of hlBwd_rel
      rw [h2, hlBwdC]; exact Polynomial.map_X _
  exact AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun x => DFunLike.congr_fun hfb x)
    (AlgHom.ext fun x => DFunLike.congr_fun hbf x)

lemma conicPoly_compat (a : Bool) (z : ConicAlg ℝ) (t : ℝ[X]) :
    (if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X])
      (conicAlgPolyEquiv ((tensorPolyEquiv (ConicAlg ℝ)) (z ⊗ₜ[ℝ] t))) =
    conicOvPolyEquiv ((tensorPolyEquiv (ConicOv ℝ)) (embedConicAlgHom a z ⊗ₜ[ℝ] t)) := by
  have hofC (r : ℝ) : conicOvPolyEquiv (Polynomial.C
      (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.C r))) =
      AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C (Polynomial.C r)) :=
    conicOvPolyEquiv.commutes r
  have hpIC {K : Type} [CommRing K] (c : K) :
      polyToInvLaurent K (Polynomial.C c) = LaurentPolynomial.C c := polyToInvLaurent_C c
  have hpIX {K : Type} [CommRing K] :
      polyToInvLaurent K X = LaurentPolynomial.T (-1) := polyToInvLaurent_X
  let lMapOv : LaurentPolynomial ℝ →+* ConicOv ℝ[X] :=
    AddMonoidAlgebra.liftNCRingHom
      ((AdjoinRoot.of (conicOvModPoly ℝ[X])).comp (LaurentPolynomial.C.comp Polynomial.C))
      (MonoidHom.mk
        (OneHom.mk (fun n : Multiplicative ℤ =>
          AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.T n.toAdd))
          (by rw [toAdd_one, LaurentPolynomial.T_zero, map_one]))
        (fun m n => by dsimp only; rw [toAdd_mul, LaurentPolynomial.T_add, map_mul]))
      (fun _ _ => Commute.all _ _)
  have hlOv : (eval₂ lMapOv (ovV ℝ[X])) (conicOvModPoly ℝ) = 0 := by
    have hT1 : lMapOv (LaurentPolynomial.T 1) = ovU ℝ[X] :=
      (AddMonoidAlgebra.liftNC_single _ _ 1 (1 : ℝ)).trans
        (by change (AdjoinRoot.of (conicOvModPoly ℝ[X]))
              (LaurentPolynomial.C (Polynomial.C (1 : ℝ))) *
              AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.T 1) = ovU ℝ[X]
            rw [Polynomial.C_1, map_one, map_one, one_mul]; rfl)
    dsimp only [conicOvModPoly]
    rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow, hT1, add_comm]
    exact ov_rel ℝ[X]
  let cMapOv : ConicOv ℝ →+* ConicOv ℝ[X] := AdjoinRoot.lift lMapOv (ovV ℝ[X]) hlOv
  have hofT (n : ℤ) : conicOvPolyEquiv (Polynomial.C
      (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n))) =
      AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.T n) := by
    change eval₂ cMapOv (AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X))
      (Polynomial.C (AdjoinRoot.of (conicOvModPoly ℝ) (LaurentPolynomial.T n))) = _
    rw [eval₂_C, AdjoinRoot.lift_of hlOv]
    exact (AddMonoidAlgebra.liftNC_single _ _ n (1 : ℝ)).trans
      (by change (AdjoinRoot.of (conicOvModPoly ℝ[X]))
            (LaurentPolynomial.C (Polynomial.C (1 : ℝ))) *
            AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.T n) = _
          rw [Polynomial.C_1, map_one, map_one, one_mul])
  have hofV : conicOvPolyEquiv (Polynomial.C (ovV ℝ)) = ovV ℝ[X] := by
    change eval₂ cMapOv (AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X))
      (Polynomial.C (ovV ℝ)) = ovV ℝ[X]
    rw [eval₂_C]; exact AdjoinRoot.lift_root hlOv
  have hofX : conicOvPolyEquiv X =
      AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X) := by
    change eval₂ cMapOv (AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X)) X = _
    exact eval₂_X cMapOv (AdjoinRoot.of (conicOvModPoly ℝ[X]) (LaurentPolynomial.C X))
  have haC (r : ℝ) : conicAlgPolyEquiv (Polynomial.C (conicC ℝ r)) =
      conicC ℝ[X] (Polynomial.C r) := conicAlgPolyEquiv.commutes r
  let uMapAlg : ℝ[X] →+* ConicAlg ℝ[X] :=
    Polynomial.eval₂RingHom ((conicC ℝ[X]).comp Polynomial.C) (conicU ℝ[X])
  have huAlg : (eval₂ uMapAlg (conicV ℝ[X])) (conicModPoly ℝ) = 0 := by
    dsimp only [conicModPoly, uMapAlg]
    rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_one, map_pow, coe_eval₂RingHom, eval₂_X]
    exact (add_comm _ _).trans (conic_rel ℝ[X])
  let cMapAlg : ConicAlg ℝ →+* ConicAlg ℝ[X] := AdjoinRoot.lift uMapAlg (conicV ℝ[X]) huAlg
  have haU : conicAlgPolyEquiv (Polynomial.C (conicU ℝ)) = conicU ℝ[X] := by
    change eval₂ cMapAlg (conicC ℝ[X] X) (Polynomial.C (conicU ℝ)) = conicU ℝ[X]
    rw [eval₂_C]
    exact (AdjoinRoot.lift_of huAlg).trans (eval₂_X ((conicC ℝ[X]).comp Polynomial.C) (conicU ℝ[X]))
  have haV : conicAlgPolyEquiv (Polynomial.C (conicV ℝ)) = conicV ℝ[X] := by
    change eval₂ cMapAlg (conicC ℝ[X] X) (Polynomial.C (conicV ℝ)) = conicV ℝ[X]
    rw [eval₂_C]; exact AdjoinRoot.lift_root huAlg
  have haX : conicAlgPolyEquiv X = conicC ℝ[X] X := by
    change eval₂ cMapAlg (conicC ℝ[X] X) X = conicC ℝ[X] X
    exact eval₂_X cMapAlg (conicC ℝ[X] X)
  let g₁ : (ConicAlg ℝ)[X] →+* ConicOv ℝ[X] :=
    (if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X]).comp conicAlgPolyEquiv.toRingHom
  let g₂ : (ConicAlg ℝ)[X] →+* ConicOv ℝ[X] :=
    conicOvPolyEquiv.toRingHom.comp (Polynomial.mapRingHom (embedConicAlgHom a).toRingHom)
  have h12 : g₁ = g₂ := by
    apply Polynomial.ringHom_ext'
    · apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro r
          change (if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X])
              (conicAlgPolyEquiv (Polynomial.C (conicC ℝ r))) =
            conicOvPolyEquiv (Polynomial.map (embedConicAlgHom a).toRingHom
              (Polynomial.C (conicC ℝ r)))
          rw [haC, Polynomial.map_C]
          cases a
          · change embedConic₀ ℝ[X] (conicC ℝ[X] (Polynomial.C r)) =
              conicOvPolyEquiv (Polynomial.C (embedConic₀ ℝ (conicC ℝ r)))
            simp only [embedConic₀, conicC, RingHom.comp_apply, AdjoinRoot.lift_of,
              Polynomial.toLaurent_C, hofC]
          · change embedConic₁ ℝ[X] (conicC ℝ[X] (Polynomial.C r)) =
              conicOvPolyEquiv (Polynomial.C (embedConic₁ ℝ (conicC ℝ r)))
            simp only [embedConic₁, conicC, RingHom.comp_apply, AdjoinRoot.lift_of, hpIC, hofC]
        · change (if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X])
              (conicAlgPolyEquiv (Polynomial.C (conicU ℝ))) =
            conicOvPolyEquiv (Polynomial.map (embedConicAlgHom a).toRingHom
              (Polynomial.C (conicU ℝ)))
          rw [haU, Polynomial.map_C]
          cases a
          · change embedConic₀ ℝ[X] (conicU ℝ[X]) =
              conicOvPolyEquiv (Polynomial.C (embedConic₀ ℝ (conicU ℝ)))
            simp only [embedConic₀, conicU, AdjoinRoot.lift_of, RingHom.comp_apply,
              Polynomial.toLaurent_X, hofT]
          · change embedConic₁ ℝ[X] (conicU ℝ[X]) =
              conicOvPolyEquiv (Polynomial.C (embedConic₁ ℝ (conicU ℝ)))
            simp only [embedConic₁, conicU, AdjoinRoot.lift_of, RingHom.comp_apply, hpIX, hofT]
      · change (if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X])
            (conicAlgPolyEquiv (Polynomial.C (conicV ℝ))) =
          conicOvPolyEquiv (Polynomial.map (embedConicAlgHom a).toRingHom
            (Polynomial.C (conicV ℝ)))
        rw [haV, Polynomial.map_C]
        cases a
        · change embedConic₀ ℝ[X] (conicV ℝ[X]) =
            conicOvPolyEquiv (Polynomial.C (embedConic₀ ℝ (conicV ℝ)))
          simp only [embedConic₀, conicV, AdjoinRoot.lift_root, hofV]
        · change embedConic₁ ℝ[X] (conicV ℝ[X]) =
            conicOvPolyEquiv (Polynomial.C (embedConic₁ ℝ (conicV ℝ)))
          simp only [embedConic₁, conicV, AdjoinRoot.lift_root, ovUInv, map_mul, hofV, hofT]
    · change (if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X]) (conicAlgPolyEquiv X) =
        conicOvPolyEquiv (Polynomial.map (embedConicAlgHom a).toRingHom X)
      rw [haX, Polynomial.map_X, hofX]
      cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, conicC, embedConic₀, embedConic₁,
        RingHom.comp_apply, AdjoinRoot.lift_of, Polynomial.toLaurent_C, hpIC]
  have hmap : (tensorPolyEquiv (ConicOv ℝ)) (embedConicAlgHom a z ⊗ₜ[ℝ] t) =
      Polynomial.mapRingHom (embedConicAlgHom a).toRingHom
        ((tensorPolyEquiv (ConicAlg ℝ)) (z ⊗ₜ[ℝ] t)) := by
    induction t using Polynomial.induction_on' with
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial]
      have htp {B : Type} [CommRing B] [Algebra ℝ B] (u : B) :
          tensorPolyEquiv B (u ⊗ₜ[ℝ] (Polynomial.C r * X ^ n)) =
            Polynomial.C (u * algebraMap ℝ B r) * X ^ n := by
        change Polynomial.C u * (Polynomial.aeval (R := ℝ) (X : B[X])) (Polynomial.C r * X ^ n) = _
        rw [map_mul, map_pow, aeval_C, aeval_X, IsScalarTower.algebraMap_apply ℝ B B[X],
          Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
      rw [htp, htp, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_mul (embedConicAlgHom a), (embedConicAlgHom a).commutes]
  rw [hmap]
  exact DFunLike.congr_fun h12 ((tensorPolyEquiv (ConicAlg ℝ)) (z ⊗ₜ[ℝ] t))

def swapMiddleEquiv (RC RP RA : Type) [CommRing RC] [CommRing RP] [CommRing RA]
    [Algebra ℝ RC] [Algebra ℝ RP] [Algebra ℝ RA] :
    (RC ⊗[ℝ] RP) ⊗[ℝ] RA ≃ₐ[ℝ] (RC ⊗[ℝ] RA) ⊗[ℝ] RP :=
  (Algebra.TensorProduct.assoc ℝ ℝ ℝ RC RP RA).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : RC ≃ₐ[ℝ] RC)
      (Algebra.TensorProduct.comm ℝ RP RA)).trans
      (Algebra.TensorProduct.assoc ℝ ℝ ℝ RC RA RP).symm)

lemma swapMiddleEquiv_tmul {RC RP RA : Type} [CommRing RC] [CommRing RP] [CommRing RA]
    [Algebra ℝ RC] [Algebra ℝ RP] [Algebra ℝ RA] (a : RC) (b : RP) (c : RA) :
    swapMiddleEquiv RC RP RA ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c) = (a ⊗ₜ[ℝ] c) ⊗ₜ[ℝ] b := by simp [swapMiddleEquiv]

def eYChart : (ConicAlg ℝ ⊗[ℝ] ℝ[X]) ⊗[ℝ] ℝ[X] ≃ₐ[ℝ] (ConicAlg ℝ[X])[X] :=
  (swapMiddleEquiv _ _ _).trans
    ((Algebra.TensorProduct.congr
      ((tensorPolyEquiv (ConicAlg ℝ)).trans conicAlgPolyEquiv)
      (AlgEquiv.refl : ℝ[X] ≃ₐ[ℝ] ℝ[X])).trans (tensorPolyEquiv (ConicAlg ℝ[X])))

def eYPOv : (ConicAlg ℝ ⊗[ℝ] LaurentPolynomial ℝ) ⊗[ℝ] ℝ[X] ≃ₐ[ℝ]
    LaurentPolynomial (ConicAlg ℝ[X]) :=
  (swapMiddleEquiv _ _ _).trans
    ((Algebra.TensorProduct.congr
      ((tensorPolyEquiv (ConicAlg ℝ)).trans conicAlgPolyEquiv)
      (AlgEquiv.refl : LaurentPolynomial ℝ ≃ₐ[ℝ] LaurentPolynomial ℝ)).trans
      (tensorLaurentEquiv (ConicAlg ℝ[X])))

def eYCOv : (ConicOv ℝ ⊗[ℝ] ℝ[X]) ⊗[ℝ] ℝ[X] ≃ₐ[ℝ] (ConicOv ℝ[X])[X] :=
  (swapMiddleEquiv _ _ _).trans
    ((Algebra.TensorProduct.congr
      ((tensorPolyEquiv (ConicOv ℝ)).trans conicOvPolyEquiv)
      (AlgEquiv.refl : ℝ[X] ≃ₐ[ℝ] ℝ[X])).trans (tensorPolyEquiv (ConicOv ℝ[X])))

def eYFull : (ConicOv ℝ ⊗[ℝ] LaurentPolynomial ℝ) ⊗[ℝ] ℝ[X] ≃ₐ[ℝ]
    LaurentPolynomial (ConicOv ℝ[X]) :=
  (swapMiddleEquiv _ _ _).trans
    ((Algebra.TensorProduct.congr
      ((tensorPolyEquiv (ConicOv ℝ)).trans conicOvPolyEquiv)
      (AlgEquiv.refl : LaurentPolynomial ℝ ≃ₐ[ℝ] LaurentPolynomial ℝ)).trans
      (tensorLaurentEquiv (ConicOv ℝ[X])))

def schemeY : Scheme.{0} := pullback fX (affineLineOver ℝ)

def openY (UC : conicScheme.Opens) (UP : p1Scheme.Opens) : schemeY.Opens :=
  (pullback.fst fX (affineLineOver ℝ)) ⁻¹ᵁ
    ((pullback.fst fC fP) ⁻¹ᵁ UC ⊓ (pullback.snd fC fP) ⁻¹ᵁ UP)

def chartW (i : Bool × Bool) : schemeY.Opens :=
  openY (Proj.basicOpen AC (if i.1 then cX 1 else cX 0))
    (Proj.basicOpen AP (if i.2 then pY 1 else pY 0))

lemma chartW_covers : (⨆ i : Bool × Bool, chartW i) = ⊤ := by
  rw [eq_top_iff]; rintro z _
  rw [TopologicalSpace.Opens.mem_iSup]
  let x := (pullback.fst fX (affineLineOver ℝ)).base z
  have hxC : (pullback.fst fC fP).base x ∈ (⊤ : conicScheme.Opens) := trivial
  rw [← conic_cover, TopologicalSpace.Opens.mem_sup] at hxC
  have hxP : (pullback.snd fC fP).base x ∈ (⊤ : p1Scheme.Opens) := trivial
  rw [← p1_cover, TopologicalSpace.Opens.mem_sup] at hxP
  rcases hxC with hC | hC <;> rcases hxP with hP | hP
  · exact ⟨(false, false), hC, hP⟩
  · exact ⟨(false, true), hC, hP⟩
  · exact ⟨(true, false), hC, hP⟩
  · exact ⟨(true, true), hC, hP⟩

def tripleOpenImmY {RC RP R : Type} [CommRing RC] [CommRing RP] [CommRing R]
    [Algebra ℝ RC] [Algebra ℝ RP] [Algebra ℝ R]
    (ιC : Spec (.of RC) ⟶ conicScheme) (ιP : Spec (.of RP) ⟶ p1Scheme)
    (hC : ιC ≫ fC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
    (hP : ιP ≫ fP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP)))
    (e : (RC ⊗[ℝ] RP) ⊗[ℝ] ℝ[X] ≃ₐ[ℝ] R) :
    Spec (.of R) ⟶ schemeY :=
  prodOpenImm fX (affineLineOver ℝ)
    (prodOpenImm fC fP ιC ιP hC hP (AlgEquiv.refl : RC ⊗[ℝ] RP ≃ₐ[ℝ] RC ⊗[ℝ] RP))
    (𝟙 (Spec (.of ℝ[X])))
    (prodOpenImm_base fC fP ιC ιP hC hP AlgEquiv.refl)
    (Category.id_comp (affineLineOver ℝ))
    e

lemma tripleOpenImmY_isOpenImmersion {RC RP R : Type} [CommRing RC] [CommRing RP] [CommRing R]
    [Algebra ℝ RC] [Algebra ℝ RP] [Algebra ℝ R]
    (ιC : Spec (.of RC) ⟶ conicScheme) (ιP : Spec (.of RP) ⟶ p1Scheme)
    [IsOpenImmersion ιC] [IsOpenImmersion ιP]
    (hC : ιC ≫ fC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
    (hP : ιP ≫ fP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP)))
    (e : (RC ⊗[ℝ] RP) ⊗[ℝ] ℝ[X] ≃ₐ[ℝ] R) :
    IsOpenImmersion (tripleOpenImmY ιC ιP hC hP e) := by
  exact @prodOpenImm_isOpenImmersion _ _ fX (affineLineOver ℝ) _ _ _ _ _ _ _ _ _
    (prodOpenImm fC fP ιC ιP hC hP AlgEquiv.refl) (𝟙 (Spec (.of ℝ[X])))
    (prodOpenImm_isOpenImmersion fC fP ιC ιP hC hP AlgEquiv.refl) inferInstance
    (prodOpenImm_base fC fP ιC ιP hC hP AlgEquiv.refl) (Category.id_comp _) e

lemma tripleOpenImmY_range {RC RP R : Type} [CommRing RC] [CommRing RP] [CommRing R]
    [Algebra ℝ RC] [Algebra ℝ RP] [Algebra ℝ R]
    (ιC : Spec (.of RC) ⟶ conicScheme) (ιP : Spec (.of RP) ⟶ p1Scheme)
    [IsOpenImmersion ιC] [IsOpenImmersion ιP]
    (hC : ιC ≫ fC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC)))
    (hP : ιP ≫ fP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP)))
    (e : (RC ⊗[ℝ] RP) ⊗[ℝ] ℝ[X] ≃ₐ[ℝ] R) :
    have := tripleOpenImmY_isOpenImmersion ιC ιP hC hP e
    (tripleOpenImmY ιC ιP hC hP e).opensRange = openY ιC.opensRange ιP.opensRange := by
  let e0 : RC ⊗[ℝ] RP ≃ₐ[ℝ] RC ⊗[ℝ] RP := AlgEquiv.refl
  have hr1 := @prodOpenImm_opensRange _ _ fX (affineLineOver ℝ) _ _ _ _ _ _ _ _ _
    (prodOpenImm fC fP ιC ιP hC hP e0) (𝟙 (Spec (.of ℝ[X])))
    (prodOpenImm_isOpenImmersion fC fP ιC ιP hC hP e0) inferInstance
    (prodOpenImm_base fC fP ιC ιP hC hP e0) (Category.id_comp _) e
  have hr2 := prodOpenImm_opensRange fC fP ιC ιP hC hP e0
  ext z
  have h1 := SetLike.ext_iff.mp hr1 z
  have h2 := SetLike.ext_iff.mp hr2 ((pullback.fst fX (affineLineOver ℝ)).base z)
  exact h1.trans ⟨fun h => h2.mp h.1, fun h => ⟨h2.mpr h, Set.mem_range_self _⟩⟩

lemma tripleOpenImmY_natural
    {RC₁ RP₁ R₁ RC₂ RP₂ R₂ : Type}
    [CommRing RC₁] [CommRing RP₁] [CommRing R₁]
    [CommRing RC₂] [CommRing RP₂] [CommRing R₂]
    [Algebra ℝ RC₁] [Algebra ℝ RP₁] [Algebra ℝ R₁]
    [Algebra ℝ RC₂] [Algebra ℝ RP₂] [Algebra ℝ R₂]
    (ιC₁ : Spec (.of RC₁) ⟶ conicScheme) (ιP₁ : Spec (.of RP₁) ⟶ p1Scheme)
    (hC₁ : ιC₁ ≫ fC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC₁)))
    (hP₁ : ιP₁ ≫ fP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP₁)))
    (e₁ : (RC₁ ⊗[ℝ] RP₁) ⊗[ℝ] ℝ[X] ≃ₐ[ℝ] R₁)
    (ιC₂ : Spec (.of RC₂) ⟶ conicScheme) (ιP₂ : Spec (.of RP₂) ⟶ p1Scheme)
    (hC₂ : ιC₂ ≫ fC = Spec.map (CommRingCat.ofHom (algebraMap ℝ RC₂)))
    (hP₂ : ιP₂ ≫ fP = Spec.map (CommRingCat.ofHom (algebraMap ℝ RP₂)))
    (e₂ : (RC₂ ⊗[ℝ] RP₂) ⊗[ℝ] ℝ[X] ≃ₐ[ℝ] R₂)
    (φC : RC₁ →ₐ[ℝ] RC₂) (φP : RP₁ →ₐ[ℝ] RP₂) (φ : R₁ →+* R₂)
    (hιC : Spec.map (CommRingCat.ofHom φC.toRingHom) ≫ ιC₁ = ιC₂)
    (hιP : Spec.map (CommRingCat.ofHom φP.toRingHom) ≫ ιP₁ = ιP₂)
    (hφ : ∀ (a : RC₁) (b : RP₁) (c : ℝ[X]),
      φ (e₁ ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c)) = e₂ ((φC a ⊗ₜ[ℝ] φP b) ⊗ₜ[ℝ] c)) :
    Spec.map (CommRingCat.ofHom φ) ≫ tripleOpenImmY ιC₁ ιP₁ hC₁ hP₁ e₁ =
      tripleOpenImmY ιC₂ ιP₂ hC₂ hP₂ e₂ := by
  refine prodOpenImm_natural fX (affineLineOver ℝ) _ _ _ _ e₁ _ _ _ _ e₂
    (Algebra.TensorProduct.map φC φP) (AlgHom.id ℝ ℝ[X]) φ ?_ ?_ ?_
  · exact prodOpenImm_natural fC fP ιC₁ ιP₁ hC₁ hP₁ AlgEquiv.refl ιC₂ ιP₂ hC₂ hP₂ AlgEquiv.refl
      φC φP (Algebra.TensorProduct.map φC φP).toRingHom hιC hιP (fun _ _ => rfl)
  · exact (congr_arg (· ≫ 𝟙 _) (Spec.map_id _)).trans (Category.id_comp _)
  · intro x c
    induction x using TensorProduct.induction_on with
    | zero => simp [TensorProduct.zero_tmul, map_zero]
    | tmul a b => exact hφ a b c
    | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy]

/-- Restrict a ring section of `𝒪_Y` along `U ≤ V`. -/
def resYHom {Y : Scheme.{0}} {U V : Y.Opens} (h : U ≤ V) : Γ(Y, V) →+* Γ(Y, U) :=
  (Y.presheaf.map (homOfLE h).op).hom

abbrev resY {Y : Scheme.{0}} {U V : Y.Opens} (h : U ≤ V) (r : Γ(Y, V)) : Γ(Y, U) :=
  resYHom h r

lemma resY_zero {Y : Scheme.{0}} {U V : Y.Opens} (h : U ≤ V) : resY h (0 : Γ(Y, V)) = 0 :=
  (resYHom h).map_zero
lemma resY_one {Y : Scheme.{0}} {U V : Y.Opens} (h : U ≤ V) : resY h (1 : Γ(Y, V)) = 1 :=
  (resYHom h).map_one
lemma resY_add {Y : Scheme.{0}} {U V : Y.Opens} (h : U ≤ V) (a b : Γ(Y, V)) :
    resY h (a + b) = resY h a + resY h b := (resYHom h).map_add a b
lemma resY_mul {Y : Scheme.{0}} {U V : Y.Opens} (h : U ≤ V) (a b : Γ(Y, V)) :
    resY h (a * b) = resY h a * resY h b := (resYHom h).map_mul a b

lemma resY_id {Y : Scheme.{0}} {U : Y.Opens} (r : Γ(Y, U)) : resY (le_refl U) r = r := by
  change (Y.presheaf.map (𝟙 (Opposite.op U))).hom r = r
  rw [Y.presheaf.map_id]
  rfl

lemma resY_comp {Y : Scheme.{0}} {U₁ U₂ U₃ : Y.Opens} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃)
    (r : Γ(Y, U₃)) :
    resY h₁ (resY h₂ r) = resY (h₁.trans h₂) r := by
  change (Y.presheaf.map (homOfLE h₂).op ≫ Y.presheaf.map (homOfLE h₁).op).hom r = _
  rw [← Y.presheaf.map_comp]
  rfl

/-- General rank-`n` vector-bundle cocycle on an open cover `W : ι → Y.Opens`. -/
structure CocycleData (Y : Scheme.{0}) {ι : Type} (W : ι → Y.Opens) (n : ℕ) where
  covers : ⨆ i, W i = ⊤
  tr : ∀ i j : ι, Matrix (Fin n) (Fin n) Γ(Y, W i ⊓ W j)
  tr_diag : ∀ i : ι, tr i i = 1
  tr_cocycle : ∀ i j k : ι,
    (tr j k).map (resY (show W i ⊓ W j ⊓ W k ≤ W j ⊓ W k from
      le_inf (inf_le_of_left_le inf_le_right) inf_le_right)) *
    (tr i j).map (resY (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W j from inf_le_left)) =
    (tr i k).map (resY (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W k from
      le_inf (inf_le_of_left_le inf_le_left) inf_le_right))

section CocycleModule

variable {Y : Scheme.{0}} {ι : Type} {W : ι → Y.Opens} {n : ℕ}

def IsCompat (D : CocycleData Y W n) (U : Y.Opens)
    (f : ∀ i : ι, Fin n → Γ(Y, W i ⊓ U)) : Prop :=
  ∀ i j : ι, ∀ a : Fin n,
    (∑ b : Fin n, resY (inf_le_left : W i ⊓ W j ⊓ U ≤ W i ⊓ W j) (D.tr i j a b) *
      resY (le_inf (inf_le_of_left_le inf_le_left) inf_le_right : W i ⊓ W j ⊓ U ≤ W i ⊓ U)
        (f i b)) =
    resY (le_inf (inf_le_of_left_le inf_le_right) inf_le_right : W i ⊓ W j ⊓ U ≤ W j ⊓ U)
      (f j a)

/-- Raw carrier type of compatible local vector sections of `D` over `U`. -/
def CocycleSec (D : CocycleData Y W n) (U : Y.Opens) : Type :=
  { f : ∀ i : ι, Fin n → Γ(Y, W i ⊓ U) // IsCompat D U f }

instance (D : CocycleData Y W n) (U : Y.Opens) : AddCommGroup (CocycleSec D U) where
  zero := ⟨0, fun _ _ _ => by simp [map_zero]⟩
  add f g := ⟨f.1 + g.1, fun i j a => by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, f.2 i j a, g.2 i j a]⟩
  neg f := ⟨-f.1, fun i j a => by
    simp only [Pi.neg_apply, map_neg, mul_neg, Finset.sum_neg_distrib, f.2 i j a]⟩
  sub f g := ⟨f.1 - g.1, fun i j a => by
    simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib, f.2 i j a, g.2 i j a]⟩
  nsmul k f := ⟨k • f.1, fun i j a => by
    simp only [Pi.smul_apply, map_nsmul, mul_smul_comm, ← Finset.smul_sum, f.2 i j a]⟩
  zsmul k f := ⟨k • f.1, fun i j a => by
    simp only [Pi.smul_apply, map_zsmul, mul_smul_comm, ← Finset.smul_sum, f.2 i j a]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ k _ := Subtype.ext (succ_nsmul _ k)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' k _ := Subtype.ext (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := Subtype.ext (SubNegMonoid.zsmul_neg' k _)

instance instModuleCocycleSec (D : CocycleData Y W n) (U : Y.Opens) :
    Module Γ(Y, U) (CocycleSec D U) where
  smul r' f :=
    ⟨fun i a => resY inf_le_right r' * f.1 i a, fun i j a => by
      simp only [map_mul, resY_comp]
      calc
        ∑ b : Fin n, resY inf_le_left (D.tr i j a b) *
            (resY inf_le_right r' * resY _ (f.1 i b))
          = resY inf_le_right r' *
              ∑ b : Fin n, resY inf_le_left (D.tr i j a b) * resY _ (f.1 i b) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = resY inf_le_right r' * resY _ (f.1 j a) := by rw [f.2 i j a]⟩
  one_smul f := Subtype.ext (funext fun i => funext fun a => by
    change resY inf_le_right (1 : Γ(Y, U)) * f.1 i a = f.1 i a
    rw [resY_one, one_mul])
  mul_smul r s f := Subtype.ext (funext fun i => funext fun a => by
    change resY inf_le_right (r * s) * f.1 i a =
      resY inf_le_right r * (resY inf_le_right s * f.1 i a)
    rw [resY_mul, mul_assoc])
  smul_zero _ := Subtype.ext (funext fun _ => funext fun _ => mul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => funext fun _ => mul_add _ _ _)
  add_smul r s f := Subtype.ext (funext fun i => funext fun a => by
    change resY inf_le_right (r + s) * f.1 i a =
      resY inf_le_right r * f.1 i a + resY inf_le_right s * f.1 i a
    rw [resY_add, add_mul])
  zero_smul f := Subtype.ext (funext fun i => funext fun a => by
    change resY inf_le_right (0 : Γ(Y, U)) * f.1 i a = 0
    rw [resY_zero, zero_mul])

instance instModuleCocycleSecOp (D : CocycleData Y W n) (U : (Y.Opens)ᵒᵖ) :
    Module (Y.ringCatSheaf.obj.obj U) (CocycleSec D U.unop) :=
  instModuleCocycleSec D U.unop

def cocycleRes (D : CocycleData Y W n) {U V : Y.Opens} (h : V ≤ U)
    (f : CocycleSec D U) : CocycleSec D V :=
  ⟨fun i a => resY (inf_le_inf_left (W i) h) (f.1 i a), fun i j a => by
    have hres := congr_arg (resY (inf_le_inf_left (W i ⊓ W j) h)) (f.2 i j a)
    simpa only [map_sum, map_mul, resY_comp] using hres⟩

def cocyclePresheaf (D : CocycleData Y W n) :
    PresheafOfModules.{0} Y.ringCatSheaf.obj where
  obj U := ModuleCat.of (Y.ringCatSheaf.obj.obj U) (CocycleSec D U.unop)
  map {U V} φ :=
    ModuleCat.ofHom (X := ModuleCat.of (Y.ringCatSheaf.obj.obj U) (CocycleSec D U.unop))
      (Y := (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map φ).hom).obj
        (ModuleCat.of (Y.ringCatSheaf.obj.obj V) (CocycleSec D V.unop)))
      { toFun := fun f : CocycleSec D U.unop => cocycleRes D (leOfHom φ.unop) f
        map_add' := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _)
        map_smul' := fun r (f : CocycleSec D U.unop) =>
          Subtype.ext (funext fun i => funext fun a => by
            refine (resY_mul _ _ _).trans (congr_arg₂ (· * ·) ?_ rfl)
            exact (resY_comp _ _ r).trans (resY_comp _ _ r).symm) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun f =>
    Subtype.ext (funext fun i => funext fun a => resY_id (f.1 i a)))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun f =>
    Subtype.ext (funext fun i => funext fun a => (resY_comp _ _ (f.1 i a)).symm))

/-- Sheaf condition on `Y`: glue each `(i, a)` component using `Y.sheaf`'s `TopCat.Presheaf.IsSheaf`. -/
lemma cocyclePresheaf_isSheaf (D : CocycleData Y W n) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Y) (cocyclePresheaf D).presheaf := by
  change TopCat.Presheaf.IsSheaf (cocyclePresheaf D).presheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ V sf hcompat
  have hY := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing Y.presheaf).mp Y.sheaf.2
  have hsup (A : Y.Opens) : A ⊓ ⨆ k, V k = ⨆ k, A ⊓ V k := inf_iSup_eq A V
  -- For each `(i, a)`, glue `fun k => (sf k).1 i a : Γ(Y, W i ⊓ V k)` onto `W i ⊓ iSup V`.
  have hglue_ia (i : ι) (a : Fin n) :
      ∃! s : Γ(Y, W i ⊓ ⨆ k, V k),
        ∀ k : κ, resY (inf_le_inf_left (W i) (le_iSup V k)) s = (sf k).1 i a := by
    let sfv : ∀ k, CocycleSec D (V k) := sf
    obtain ⟨s, hs, huniq⟩ := hY (fun k => W i ⊓ V k) (fun k => (sfv k).1 i a) (fun k₁ k₂ => by
      have hc : resY (inf_le_inf_left (W i) inf_le_left) ((sfv k₁).1 i a) =
          resY (inf_le_inf_left (W i) inf_le_right) ((sfv k₂).1 i a) :=
        congr_fun (congr_fun (congr_arg Subtype.val (hcompat k₁ k₂)) i) a
      have hl : W i ⊓ V k₁ ⊓ (W i ⊓ V k₂) ≤ W i ⊓ (V k₁ ⊓ V k₂) :=
        le_inf (inf_le_of_left_le inf_le_left) (inf_le_inf inf_le_right inf_le_right)
      have hres := congr_arg (resY hl) hc
      simp only [resY_comp] at hres
      exact hres)
    let s' : Γ(Y, W i ⊓ ⨆ k, V k) := resY (le_of_eq (hsup (W i))) s
    refine ⟨s', fun k => (resY_comp _ _ s).trans (hs k), fun t ht => ?_⟩
    have hts : resY (le_of_eq (hsup (W i)).symm) t = s :=
      huniq _ (fun k => (resY_comp _ _ t).trans (ht k))
    calc
      t = resY (le_of_eq (hsup (W i))) (resY (le_of_eq (hsup (W i)).symm) t) := by
          rw [resY_comp, resY_id]
      _ = s' := by rw [hts]
  let g : ∀ i : ι, Fin n → Γ(Y, W i ⊓ ⨆ k, V k) := fun i a => (hglue_ia i a).choose
  have hg (i : ι) (a : Fin n) (k : κ) :
      resY (inf_le_inf_left (W i) (le_iSup V k)) (g i a) = (sf k).1 i a :=
    (hglue_ia i a).choose_spec.1 k
  have hg_compat : IsCompat D (⨆ k, V k) g := by
    intro i j a
    let sfv : ∀ k, CocycleSec D (V k) := sf
    obtain ⟨_, _, huniq⟩ := hY (fun k => W i ⊓ W j ⊓ V k)
      (fun k => resY (le_inf (inf_le_of_left_le inf_le_right) inf_le_right) ((sfv k).1 j a))
      (fun k₁ k₂ => by
        have hc : resY (inf_le_inf_left (W j) inf_le_left) ((sfv k₁).1 j a) =
            resY (inf_le_inf_left (W j) inf_le_right) ((sfv k₂).1 j a) :=
          congr_fun (congr_fun (congr_arg Subtype.val (hcompat k₁ k₂)) j) a
        have hl : W i ⊓ W j ⊓ V k₁ ⊓ (W i ⊓ W j ⊓ V k₂) ≤ W j ⊓ (V k₁ ⊓ V k₂) :=
          le_inf (inf_le_of_left_le (inf_le_of_left_le inf_le_right))
            (inf_le_inf inf_le_right inf_le_right)
        have hres := congr_arg (resY hl) hc
        simp only [resY_comp] at hres
        exact (resY_comp _ _ _).trans (hres.trans (resY_comp _ _ _).symm))
    set lhs : Γ(Y, W i ⊓ W j ⊓ ⨆ k, V k) :=
      ∑ b : Fin n, resY inf_le_left (D.tr i j a b) * resY _ (g i b)
    set rhs : Γ(Y, W i ⊓ W j ⊓ ⨆ k, V k) := resY _ (g j a)
    have heq_sub : resY (le_of_eq (hsup (W i ⊓ W j)).symm) lhs =
        resY (le_of_eq (hsup (W i ⊓ W j)).symm) rhs := by
      refine (huniq _ (fun k => ?_)).trans (huniq _ (fun k => ?_)).symm
      · change resY _ (resY _ lhs) = _
        simp only [lhs, map_sum, map_mul, resY_comp]
        refine (Finset.sum_congr rfl fun b _ => ?_).trans ((sfv k).2 i j a)
        congr 1
        rw [← hg i b k, resY_comp]
      · change resY _ (resY _ rhs) = _
        simp only [rhs, resY_comp]
        rw [← hg j a k, resY_comp]
    calc
      lhs = resY (le_of_eq (hsup (W i ⊓ W j))) (resY (le_of_eq (hsup (W i ⊓ W j)).symm) lhs) := by
          rw [resY_comp, resY_id]
      _ = rhs := by rw [heq_sub, resY_comp, resY_id]
  refine ⟨⟨g, hg_compat⟩, fun k => Subtype.ext (funext fun i => funext fun a => hg i a k),
    fun t ht => Subtype.ext (funext fun i => funext fun a =>
      (hglue_ia i a).choose_spec.2 (t.1 i a) fun k =>
        congr_fun (congr_fun (congr_arg Subtype.val (ht k)) i) a)⟩

def cocycleModule (D : CocycleData Y W n) : Y.Modules where
  val := cocyclePresheaf D
  isSheaf := cocyclePresheaf_isSheaf D

/-- Trivialization of `(cocycleModule D).restrict (W i₀).ι` as `SheafOfModules.free (Fin n)`. -/
def cocycleRestrictIsoFree (D : CocycleData Y W n) (i₀ : ι) :
    (cocycleModule D).restrict (W i₀).ι ≅ SheafOfModules.free (Fin n) := by
  let Z : Scheme.{0} := (W i₀ : Scheme.{0})
  let M : SheafOfModules.{0} Z.ringCatSheaf := (cocycleModule D).restrict (W i₀).ι
  -- Standard basis sections `e_b ∈ M.sections` on `W i₀`: component `i` is column `b` of `D.tr i₀ i`.
  let eSec (b : Fin n) : M.sections :=
    { val := fun U =>
        let hUW : (W i₀).ι ''ᵁ U.unop ≤ W i₀ := (W i₀).ι_image_le U.unop
        (⟨fun i a =>
            resY (le_inf (inf_le_right.trans hUW) inf_le_left) (D.tr i₀ i a b),
          fun i j a => by
            have hcoc := congr_fun (congr_fun (D.tr_cocycle i₀ i j) a) b
            simp only [Matrix.mul_apply, Matrix.map_apply] at hcoc
            have hle : W i ⊓ W j ⊓ (W i₀).ι ''ᵁ U.unop ≤ W i₀ ⊓ W i ⊓ W j :=
              le_inf (le_inf (inf_le_right.trans hUW) (inf_le_of_left_le inf_le_left))
                (inf_le_of_left_le inf_le_right)
            simpa only [map_sum, map_mul, resY_comp] using congr_arg (resY hle) hcoc⟩ :
          CocycleSec D ((W i₀).ι ''ᵁ U.unop))
      property := fun {U V} φ => Subtype.ext (funext fun i => funext fun a =>
        resY_comp _ _ (D.tr i₀ i a b)) }
  let toM : SheafOfModules.free (R := Z.ringCatSheaf) (Fin n) ⟶ M :=
    M.freeHomEquiv.symm eSec
  -- Coordinate projections `π_b : M ⟶ unit Z.ringCatSheaf` sending `f` on `U` to `f i₀ b`.
  let proj (b : Fin n) : M ⟶ SheafOfModules.unit Z.ringCatSheaf :=
    ⟨{ app := fun U =>
        let hEq : W i₀ ⊓ (W i₀).ι ''ᵁ U.unop = (W i₀).ι ''ᵁ U.unop :=
          inf_eq_right.mpr ((W i₀).ι_image_le U.unop)
        ModuleCat.ofHom (X := M.val.obj U)
          (Y := (SheafOfModules.unit Z.ringCatSheaf).val.obj U)
          { toFun := fun f : CocycleSec D ((W i₀).ι ''ᵁ U.unop) =>
              ((W i₀).ι.appIso U.unop).hom (resY (le_of_eq hEq.symm) (f.1 i₀ b))
            map_add' := fun (f g : CocycleSec D ((W i₀).ι ''ᵁ U.unop)) => by
              change ((W i₀).ι.appIso U.unop).hom (resY _ (f.1 i₀ b + g.1 i₀ b)) = _
              simp only [map_add]; rfl
            map_smul' := fun r (f : CocycleSec D ((W i₀).ι ''ᵁ U.unop)) => by
              let r' : Γ(W i₀, U.unop) := r
              let x' : Γ(Y, (W i₀).ι ''ᵁ U.unop) := resY (le_of_eq hEq.symm) (f.1 i₀ b)
              have h1 : ((W i₀).ι.appIso U.unop).hom
                  (resY (le_of_eq hEq.symm)
                    (resY inf_le_right (((W i₀).ι.appIso U.unop).inv r') * f.1 i₀ b)) =
                  r' * ((W i₀).ι.appIso U.unop).hom x' := by
                refine (congr_arg ((W i₀).ι.appIso U.unop).hom (resY_mul _ _ _)).trans ?_
                refine (map_mul ((W i₀).ι.appIso U.unop).hom.hom _ x').trans (congr_arg₂ (· * ·) ?_ rfl)
                refine (congr_arg ((W i₀).ι.appIso U.unop).hom
                  ((resY_comp _ _ _).trans (resY_id _))).trans ?_
                exact congr(($(Iso.inv_hom_id ((W i₀).ι.appIso U.unop))).hom r')
              exact h1 }
       naturality := fun {U V} φ => ModuleCat.hom_ext (LinearMap.ext
        fun f : CocycleSec D ((W i₀).ι ''ᵁ U.unop) => by
          have hnat := Scheme.Hom.appIso_hom_naturality (W i₀).ι
            (show Opposite.op U.unop ⟶ Opposite.op V.unop from φ)
          have hstep := congr(($hnat).hom (resY (le_of_eq
            (inf_eq_right.mpr ((W i₀).ι_image_le U.unop)).symm) (f.1 i₀ b)))
          change ((W i₀).ι.appIso V.unop).hom (resY _ (resY _ (f.1 i₀ b))) =
            (Z.presheaf.map φ).hom (((W i₀).ι.appIso U.unop).hom (resY _ (f.1 i₀ b)))
          refine (congr_arg ((W i₀).ι.appIso V.unop).hom ?_).trans hstep
          rw [resY_comp]
          exact (resY_comp _ _ (f.1 i₀ b)).symm) }⟩
  -- Build `fromM : M ⟶ free (Fin n)` as `∑ b, proj b ≫ ιFree b`.
  let fromM : M ⟶ SheafOfModules.free (R := Z.ringCatSheaf) (Fin n) :=
    ∑ b : Fin n, proj b ≫ SheafOfModules.ιFree b
  refine { hom := fromM, inv := toM, hom_inv_id := ?_, inv_hom_id := ?_ }
  · -- Check `fromM ≫ toM = 𝟙 M` on every open `U` and every `f : CocycleSec D (ι ''ᵁ U)`.
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ModuleCat.hom_ext (LinearMap.ext fun f : CocycleSec D ((W i₀).ι ''ᵁ U.unop) => ?_)))
    have htoM (b : Fin n) : SheafOfModules.ιFree b ≫ toM = M.unitHomEquiv.symm (eSec b) := by
      rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply toM b]
      simp [toM]
    have hsum : fromM ≫ toM = ∑ b : Fin n, proj b ≫ M.unitHomEquiv.symm (eSec b) := by
      simp only [fromM, Preadditive.sum_comp, Category.assoc, htoM]
    have hsum_app : ((fromM ≫ toM).val.app U).hom f =
        ((∑ b : Fin n, proj b ≫ M.unitHomEquiv.symm (eSec b)).val.app U).hom f := by
      rw [hsum]
    refine hsum_app.trans (Subtype.ext (funext fun i => funext fun a => ?_))
    have happ : (((∑ b : Fin n, proj b ≫ M.unitHomEquiv.symm (eSec b)).val.app U).hom f).1 i a =
        ∑ b : Fin n, (((proj b ≫ M.unitHomEquiv.symm (eSec b)).val.app U).hom f).1 i a := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp; rfl
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact congr_arg₂ (· + ·) rfl ih
    rw [happ]
    have hterm (b : Fin n) :
        (((proj b ≫ M.unitHomEquiv.symm (eSec b)).val.app U).hom f).1 i a =
        resY (le_inf (inf_le_right.trans ((W i₀).ι_image_le U.unop)) inf_le_left)
          (D.tr i₀ i a b) *
        resY (le_inf (inf_le_right.trans ((W i₀).ι_image_le U.unop)) inf_le_right)
          (f.1 i₀ b) := by
      have hhi (x : Γ(Y, (W i₀).ι ''ᵁ U.unop)) :
          ((W i₀).ι.appIso U.unop).inv (((W i₀).ι.appIso U.unop).hom x) = x :=
        congr(($(Iso.hom_inv_id ((W i₀).ι.appIso U.unop))).hom x)
      change resY inf_le_right (((W i₀).ι.appIso U.unop).inv
          (((W i₀).ι.appIso U.unop).hom
            (resY (le_of_eq (inf_eq_right.mpr ((W i₀).ι_image_le U.unop)).symm) (f.1 i₀ b)))) *
        resY (le_inf (inf_le_right.trans ((W i₀).ι_image_le U.unop)) inf_le_left)
          (D.tr i₀ i a b) = _
      rw [hhi, resY_comp, mul_comm]
    simp_rw [hterm]
    have hcompat_f := f.2 i₀ i a
    have hle : W i ⊓ (W i₀).ι ''ᵁ U.unop ≤ W i₀ ⊓ W i ⊓ (W i₀).ι ''ᵁ U.unop :=
      le_inf (le_inf (inf_le_right.trans ((W i₀).ι_image_le U.unop)) inf_le_left) inf_le_right
    have hres := congr_arg (resY hle) hcompat_f
    simp only [map_sum, map_mul, resY_comp, resY_id] at hres
    exact hres
  · -- Check `toM ≫ fromM = 𝟙 (free (Fin n))` via `ιFree c ≫ toM ≫ fromM = ιFree c`.
    let F : SheafOfModules.{0} Z.ringCatSheaf := SheafOfModules.free (Fin n)
    refine F.freeHomEquiv.injective (funext fun c => ?_)
    have hcomp : (SheafOfModules.ιFree c : _ ⟶ F) ≫ (toM ≫ fromM) = SheafOfModules.ιFree c := by
      have htoM : SheafOfModules.ιFree c ≫ toM = M.unitHomEquiv.symm (eSec c) := by
        rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply toM c]; simp [toM]
      rw [← Category.assoc, htoM]
      simp only [fromM, Preadditive.comp_sum, ← Category.assoc]
      have hdelta (b : Fin n) :
          M.unitHomEquiv.symm (eSec c) ≫ proj b = if b = c then 𝟙 _ else 0 := by
        apply (SheafOfModules.unit Z.ringCatSheaf).unitHomEquiv.injective
        apply Subtype.ext; funext U
        have h1 : ((SheafOfModules.unit Z.ringCatSheaf).unitHomEquiv
            (M.unitHomEquiv.symm (eSec c) ≫ proj b)).val U =
            ((W i₀).ι.appIso U.unop).hom
              (resY (le_of_eq (inf_eq_right.mpr ((W i₀).ι_image_le U.unop)).symm)
                (resY (le_inf (inf_le_right.trans ((W i₀).ι_image_le U.unop)) inf_le_left)
                  (D.tr i₀ i₀ b c))) := by
          let ec : M.val.obj U := (eSec c).val U
          change ((proj b).val.app U).hom ((1 : Z.ringCatSheaf.obj.obj U) • ec) = _
          rw [one_smul]; rfl
        rw [h1, resY_comp, congr_fun (congr_fun (D.tr_diag i₀) b) c]
        by_cases hbc : b = c
        · subst hbc; simp only [Matrix.one_apply_eq, map_one, ↓reduceIte]; rfl
        · simp only [Matrix.one_apply_ne hbc, map_zero, if_neg hbc]; rfl
      have hterm (b : Fin n) :
          (M.unitHomEquiv.symm (eSec c) ≫ proj b) ≫ (SheafOfModules.ιFree b : _ ⟶ F) =
          if b = c then SheafOfModules.ιFree b else 0 := by
        rw [hdelta b]
        by_cases hbc : b = c
        · subst hbc; simp only [↓reduceIte]; exact Category.id_comp _
        · simp only [if_neg hbc]; exact Limits.zero_comp
      simp_rw [hterm]
      exact Finset.sum_ite_eq' Finset.univ c (fun b => (SheafOfModules.ιFree b : _ ⟶ F)) |>.trans
        (if_pos (Finset.mem_univ c))
    change F.unitHomEquiv (SheafOfModules.ιFree c ≫ (toM ≫ fromM)) =
      F.unitHomEquiv (SheafOfModules.ιFree c ≫ 𝟙 F)
    rw [hcomp, Category.comp_id]

lemma cocycleModule_isVectorBundle (D : CocycleData Y W n) :
    IsVectorBundle (cocycleModule D) := by
  intro x
  have hx : x ∈ (⊤ : Y.Opens) := trivial
  rw [← D.covers, Opens.mem_iSup] at hx
  obtain ⟨i₀, hi₀⟩ := hx
  exact ⟨W i₀, hi₀, n, ⟨cocycleRestrictIsoFree D i₀⟩⟩

/-- Block-diagonal direct sum of two cocycles represents the biproduct `M₁ ⊞ M₂`. -/
def cocycleSum {n₁ n₂ : ℕ} (D₁ : CocycleData Y W n₁) (D₂ : CocycleData Y W n₂) :
    CocycleData Y W (n₁ + n₂) where
  covers := D₁.covers
  tr i j := Matrix.of fun a b =>
    if ha : a.1 < n₁ then
      if hb : b.1 < n₁ then D₁.tr i j ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
    else
      if hb : b.1 < n₁ then 0 else D₂.tr i j ⟨a.1 - n₁, by omega⟩ ⟨b.1 - n₁, by omega⟩
  tr_diag i := by
    ext a b
    simp only [Matrix.of_apply, D₁.tr_diag, D₂.tr_diag, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  tr_cocycle i j k := by
    ext a c
    have hsplit (f : Fin (n₁ + n₂) → Γ(Y, W i ⊓ W j ⊓ W k)) :
        (∑ b : Fin (n₁ + n₂), f b) =
        (∑ b : Fin n₁, f (Fin.castAdd n₂ b)) + (∑ b : Fin n₂, f (Fin.natAdd n₁ b)) :=
      Fin.sum_univ_add f
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hsplit,
      Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.val_natAdd,
      show ∀ b : Fin n₂, ¬(n₁ + b.1 < n₁) by intro b; omega,
      show ∀ b : Fin n₂, n₁ + b.1 - n₁ = b.1 by intro b; omega]
    by_cases ha : a.1 < n₁ <;> by_cases hc : c.1 < n₁ <;>
      simp only [ha, hc, ↓reduceDIte, map_zero, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
    · simpa only [Matrix.mul_apply, Matrix.map_apply] using
        congr_fun (congr_fun (D₁.tr_cocycle i j k) ⟨a.1, ha⟩) ⟨c.1, hc⟩
    · simpa only [Matrix.mul_apply, Matrix.map_apply] using
        congr_fun (congr_fun (D₂.tr_cocycle i j k) ⟨a.1 - n₁, by omega⟩) ⟨c.1 - n₁, by omega⟩

def cocycleBiprodIso {n₁ n₂ : ℕ} (D₁ : CocycleData Y W n₁) (D₂ : CocycleData Y W n₂) :
    cocycleModule D₁ ⊞ cocycleModule D₂ ≅ cocycleModule (cocycleSum D₁ D₂) := by
  let inl : cocycleModule D₁ ⟶ cocycleModule (cocycleSum D₁ D₂) :=
    ⟨{ app := fun U => ModuleCat.ofHom
        { toFun := fun f =>
            ⟨fun i a => if ha : a.1 < n₁ then f.1 i ⟨a.1, ha⟩ else 0, fun i j a => by
              simp only [cocycleSum, Matrix.of_apply, Fin.sum_univ_add, Fin.val_castAdd,
                Fin.is_lt, ↓reduceDIte, Fin.val_natAdd,
                show ∀ b : Fin n₂, ¬(n₁ + b.1 < n₁) by intro b; omega]
              by_cases ha : a.1 < n₁ <;>
                simp [ha, map_zero, f.2 i j]⟩
          map_add' := fun (f g : CocycleSec D₁ U.unop) =>
            Subtype.ext (funext fun i => funext fun a => by
              change (if ha : a.1 < n₁ then f.1 i ⟨a.1, ha⟩ + g.1 i ⟨a.1, ha⟩ else 0) =
                (if ha : a.1 < n₁ then f.1 i ⟨a.1, ha⟩ else 0) +
                (if ha : a.1 < n₁ then g.1 i ⟨a.1, ha⟩ else 0)
              split_ifs <;> simp)
          map_smul' := fun r f => Subtype.ext (funext fun i => funext fun a => by
            change (if ha : a.1 < n₁ then resY _ (r : Γ(Y, U.unop)) * f.1 i ⟨a.1, ha⟩ else 0) =
              resY _ (r : Γ(Y, U.unop)) * (if ha : a.1 < n₁ then f.1 i ⟨a.1, ha⟩ else 0)
            split_ifs <;> simp) }
       naturality := fun _ => by
        refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (funext fun i => funext fun a => ?_))
        change (if ha : a.1 < n₁ then resY _ (f.1 i ⟨a.1, ha⟩) else 0) =
          resY _ (if ha : a.1 < n₁ then f.1 i ⟨a.1, ha⟩ else 0)
        split_ifs <;> simp [map_zero] }⟩
  let inr : cocycleModule D₂ ⟶ cocycleModule (cocycleSum D₁ D₂) :=
    ⟨{ app := fun U => ModuleCat.ofHom
        { toFun := fun f =>
            ⟨fun i a => if ha : a.1 < n₁ then 0 else f.1 i ⟨a.1 - n₁, by omega⟩, fun i j a => by
              simp only [cocycleSum, Matrix.of_apply, Fin.sum_univ_add, Fin.val_castAdd,
                Fin.is_lt, ↓reduceDIte, Fin.val_natAdd,
                show ∀ b : Fin n₂, ¬(n₁ + b.1 < n₁) by intro b; omega,
                show ∀ b : Fin n₂, n₁ + b.1 - n₁ = b.1 by intro b; omega]
              by_cases ha : a.1 < n₁
              · simp [ha]
              · simp only [ha, ↓reduceDIte, map_zero, mul_zero, Finset.sum_const_zero,
                  zero_add]
                exact f.2 i j ⟨a.1 - n₁, by omega⟩⟩
          map_add' := fun (f g : CocycleSec D₂ U.unop) =>
            Subtype.ext (funext fun i => funext fun a => by
              change (if ha : a.1 < n₁ then 0
                else f.1 i ⟨a.1 - n₁, by omega⟩ + g.1 i ⟨a.1 - n₁, by omega⟩) =
                (if ha : a.1 < n₁ then 0 else f.1 i ⟨a.1 - n₁, by omega⟩) +
                (if ha : a.1 < n₁ then 0 else g.1 i ⟨a.1 - n₁, by omega⟩)
              split_ifs <;> simp)
          map_smul' := fun r f => Subtype.ext (funext fun i => funext fun a => by
            change (if ha : a.1 < n₁ then 0
              else resY _ (r : Γ(Y, U.unop)) * f.1 i ⟨a.1 - n₁, by omega⟩) =
              resY _ (r : Γ(Y, U.unop)) *
                (if ha : a.1 < n₁ then 0 else f.1 i ⟨a.1 - n₁, by omega⟩)
            split_ifs <;> simp) }
       naturality := fun _ => by
        refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (funext fun i => funext fun a => ?_))
        change (if ha : a.1 < n₁ then 0 else resY _ (f.1 i ⟨a.1 - n₁, by omega⟩)) =
          resY _ (if ha : a.1 < n₁ then 0 else f.1 i ⟨a.1 - n₁, by omega⟩)
        split_ifs <;> simp [map_zero] }⟩
  let fst : cocycleModule (cocycleSum D₁ D₂) ⟶ cocycleModule D₁ :=
    ⟨{ app := fun U => ModuleCat.ofHom
        { toFun := fun f =>
            ⟨fun i a => f.1 i (Fin.castAdd n₂ a), fun i j a => by
              have hf := f.2 i j (Fin.castAdd n₂ a)
              simpa [cocycleSum, Fin.sum_univ_add,
                show ∀ b : Fin n₂, ¬(n₁ + b.1 < n₁) by intro b; omega] using hf⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
       naturality := fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }⟩
  let snd : cocycleModule (cocycleSum D₁ D₂) ⟶ cocycleModule D₂ :=
    ⟨{ app := fun U => ModuleCat.ofHom
        { toFun := fun f =>
            ⟨fun i a => f.1 i (Fin.natAdd n₁ a), fun i j a => by
              have hf := f.2 i j (Fin.natAdd n₁ a)
              simpa [cocycleSum, Fin.sum_univ_add,
                show ∀ b : Fin n₂, ¬(n₁ + b.1 < n₁) by intro b; omega,
                show ∀ b : Fin n₂, n₁ + b.1 - n₁ = b.1 by intro b; omega] using hf⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
       naturality := fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }⟩
  refine { hom := biprod.desc inl inr, inv := biprod.lift fst snd,
           hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
        biprod.lift_fst, biprod.lift_snd, Category.id_comp, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd]
    · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ModuleCat.hom_ext (LinearMap.ext fun f => ?_))); exact Subtype.ext (funext fun i => funext fun a => dif_pos a.2)
    · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ModuleCat.hom_ext (LinearMap.ext fun f => ?_))); exact Subtype.ext (funext fun i => funext fun a =>
        dif_neg (show ¬(n₁ + a.1 < n₁) by omega))
    · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ModuleCat.hom_ext (LinearMap.ext fun f => ?_))); exact Subtype.ext (funext fun i => funext fun a => dif_pos a.2)
    · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ModuleCat.hom_ext (LinearMap.ext fun f => ?_))); exact Subtype.ext (funext fun i => funext fun a => by
        change (if ha : n₁ + a.1 < n₁ then 0 else f.1 i ⟨n₁ + a.1 - n₁, by omega⟩) = f.1 i a
        rw [dif_neg (by omega)]; exact congr_arg (f.1 i) (Fin.ext (by dsimp; omega)))
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ModuleCat.hom_ext (LinearMap.ext fun f => ?_)))
    have hsplit : ((biprod.lift fst snd ≫ biprod.desc inl inr).val.app U).hom f =
        ((fst ≫ inl + snd ≫ inr).val.app U).hom f := by rw [biprod.lift_desc]
    refine hsplit.trans (Subtype.ext (funext fun i => funext fun a => ?_))
    let fv : CocycleSec (cocycleSum D₁ D₂) U.unop := f
    change (if ha : a.1 < n₁ then fv.1 i (Fin.castAdd n₂ ⟨a.1, ha⟩) else 0) +
      (if ha : a.1 < n₁ then 0 else fv.1 i (Fin.natAdd n₁ ⟨a.1 - n₁, by omega⟩)) = fv.1 i a
    by_cases ha : a.1 < n₁
    · simp only [ha, ↓reduceDIte, add_zero]; exact congr_arg (fv.1 i) (Fin.ext rfl)
    · simp only [ha, ↓reduceDIte, zero_add]; exact congr_arg (fv.1 i) (Fin.ext (by dsimp; omega))

/-- Construct a morphism `cocycleModule D₁ ⟶ cocycleModule D₂` from local matrices `A i`
intertwining `D₁.tr` and `D₂.tr`. -/
def cocycleHom {n₁ n₂ : ℕ} (D₁ : CocycleData Y W n₁) (D₂ : CocycleData Y W n₂)
    (A : ∀ i : ι, Matrix (Fin n₂) (Fin n₁) Γ(Y, W i))
    (hA : ∀ i j : ι,
      D₂.tr i j * (A i).map (resY inf_le_left) =
      (A j).map (resY inf_le_right) * D₁.tr i j) :
    cocycleModule D₁ ⟶ cocycleModule D₂ :=
  ⟨{ app := fun U => ModuleCat.ofHom
      { toFun := fun f =>
          ⟨fun i a => ∑ b : Fin n₁, resY inf_le_left (A i a b) * f.1 i b, fun i j a => by
            calc
              ∑ c : Fin n₂, resY inf_le_left (D₂.tr i j a c) *
                  resY _ (∑ b : Fin n₁, resY inf_le_left (A i c b) * f.1 i b)
                = ∑ b : Fin n₁,
                    resY inf_le_left ((D₂.tr i j * (A i).map (resY (inf_le_left : W i ⊓ W j ≤ W i))) a b) *
                      resY _ (f.1 i b) := by
                  simp only [map_sum, map_mul, resY_comp, Matrix.mul_apply, Matrix.map_apply,
                    Finset.mul_sum, Finset.sum_mul, mul_assoc]
                  exact Finset.sum_comm
              _ = ∑ b : Fin n₁,
                    resY inf_le_left (((A j).map (resY (inf_le_right : W i ⊓ W j ≤ W j)) * D₁.tr i j) a b) *
                      resY _ (f.1 i b) :=
                  Finset.sum_congr rfl fun b _ =>
                    congr_arg₂ (· * ·)
                      (congr_arg (resY inf_le_left) (congr_fun (congr_fun (hA i j) a) b)) rfl
              _ = ∑ c : Fin n₁, resY _ (A j a c) *
                    (∑ b : Fin n₁, resY inf_le_left (D₁.tr i j c b) * resY _ (f.1 i b)) := by
                  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, resY_comp,
                    Finset.mul_sum, Finset.sum_mul, mul_assoc]
                  exact Finset.sum_comm
              _ = resY _ (∑ c : Fin n₁, resY inf_le_left (A j a c) * f.1 j c) := by
                  simp only [f.2 i j, map_sum, map_mul, resY_comp]⟩
        map_add' := fun (f g : CocycleSec D₁ U.unop) =>
          Subtype.ext (funext fun i => funext fun a => by
            change (∑ b : Fin n₁, resY inf_le_left (A i a b) * (f.1 i b + g.1 i b)) =
              (∑ b : Fin n₁, resY inf_le_left (A i a b) * f.1 i b) +
              (∑ b : Fin n₁, resY inf_le_left (A i a b) * g.1 i b)
            simp only [mul_add, Finset.sum_add_distrib])
        map_smul' := fun r f => Subtype.ext (funext fun i => funext fun a => by
          change (∑ b : Fin n₁, resY inf_le_left (A i a b) *
              (resY inf_le_right (r : Γ(Y, U.unop)) * f.1 i b)) =
            resY inf_le_right (r : Γ(Y, U.unop)) *
              ∑ b : Fin n₁, resY inf_le_left (A i a b) * f.1 i b
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)) }
     naturality := fun _ => by
      refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (funext fun i => funext fun a => ?_))
      change (∑ b : Fin n₁, resY inf_le_left (A i a b) * resY _ (f.1 i b)) =
        resY _ (∑ b : Fin n₁, resY inf_le_left (A i a b) * f.1 i b)
      simp only [map_sum, map_mul, resY_comp] }⟩

/-- Build an isomorphism `cocycleModule D₁ ≅ cocycleModule D₂` from mutually inverse local
intertwining matrices `A, B`. -/
def cocycleIsoOfMatrices {n : ℕ} (D₁ D₂ : CocycleData Y W n)
    (A B : ∀ i : ι, Matrix (Fin n) (Fin n) Γ(Y, W i))
    (hinv : ∀ i : ι, A i * B i = 1 ∧ B i * A i = 1)
    (hA : ∀ i j : ι,
      D₂.tr i j * (A i).map (resY inf_le_left) =
      (A j).map (resY inf_le_right) * D₁.tr i j) :
    cocycleModule D₁ ≅ cocycleModule D₂ := by
  have hB (i j : ι) :
      D₁.tr i j * (B i).map (resY inf_le_left) =
      (B j).map (resY inf_le_right) * D₂.tr i j := by
    have hAi : (A i).map (resY (inf_le_left : W i ⊓ W j ≤ W i)) *
        (B i).map (resY inf_le_left) = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, (hinv i).1, map_one]
    have hBj : (B j).map (resY (inf_le_right : W i ⊓ W j ≤ W j)) *
        (A j).map (resY inf_le_right) = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, (hinv j).2, map_one]
    calc
      D₁.tr i j * (B i).map (resY inf_le_left)
        = (B j).map (resY inf_le_right) *
            ((A j).map (resY inf_le_right) * D₁.tr i j) *
            (B i).map (resY inf_le_left) := by
          simp only [← mul_assoc, hBj, one_mul]
      _ = (B j).map (resY inf_le_right) * D₂.tr i j *
            ((A i).map (resY inf_le_left) * (B i).map (resY inf_le_left)) := by
          rw [← hA i j]; simp only [mul_assoc]
      _ = (B j).map (resY inf_le_right) * D₂.tr i j := by rw [hAi, mul_one]
  refine { hom := cocycleHom D₁ D₂ A hA, inv := cocycleHom D₂ D₁ B hB,
           hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ModuleCat.hom_ext (LinearMap.ext fun f => ?_))); apply Subtype.ext; ext i a
    change (∑ c : Fin n, resY inf_le_left (B i a c) *
        ∑ b : Fin n, resY inf_le_left (A i c b) * f.1 i b) = f.1 i a
    have hBA : ∀ b, (∑ c : Fin n, resY (inf_le_left : W i ⊓ U.unop ≤ W i) (B i a c) *
        resY inf_le_left (A i c b)) = if a = b then 1 else 0 := by
      intro b
      have h1 : (∑ c : Fin n, resY (inf_le_left : W i ⊓ U.unop ≤ W i) (B i a c) *
          resY inf_le_left (A i c b)) =
          resY inf_le_left ((B i * A i) a b) := by
        simp only [Matrix.mul_apply, map_sum, map_mul]
      rw [h1, congr_fun (congr_fun (hinv i).2 a) b, Matrix.one_apply]
      split_ifs <;> simp
    calc
      _ = ∑ b : Fin n, (∑ c : Fin n, resY inf_le_left (B i a c) * resY inf_le_left (A i c b)) *
            f.1 i b := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = f.1 i a := by simp [hBA]
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ModuleCat.hom_ext (LinearMap.ext fun f => ?_))); apply Subtype.ext; ext i a
    change (∑ c : Fin n, resY inf_le_left (A i a c) *
        ∑ b : Fin n, resY inf_le_left (B i c b) * f.1 i b) = f.1 i a
    have hAB : ∀ b, (∑ c : Fin n, resY (inf_le_left : W i ⊓ U.unop ≤ W i) (A i a c) *
        resY inf_le_left (B i c b)) = if a = b then 1 else 0 := by
      intro b
      have h1 : (∑ c : Fin n, resY (inf_le_left : W i ⊓ U.unop ≤ W i) (A i a c) *
          resY inf_le_left (B i c b)) =
          resY inf_le_left ((A i * B i) a b) := by
        simp only [Matrix.mul_apply, map_sum, map_mul]
      rw [h1, congr_fun (congr_fun (hinv i).1 a) b, Matrix.one_apply]
      split_ifs <;> simp
    calc
      _ = ∑ b : Fin n, (∑ c : Fin n, resY inf_le_left (A i a c) * resY inf_le_left (B i c b)) *
            f.1 i b := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = f.1 i a := by simp [hAB]

/-- Canonical basis section `b : Fin n` of `cocycleModule D` over `W i₀`. -/
def basisSec (D : CocycleData Y W n) (i₀ : ι) (b : Fin n) : CocycleSec D (W i₀) :=
  ⟨fun i a => resY (le_inf inf_le_right inf_le_left) (D.tr i₀ i a b), fun i j a => by
    have hcoc := congr_fun (congr_fun (D.tr_cocycle i₀ i j) a) b
    simp only [Matrix.mul_apply, Matrix.map_apply] at hcoc
    have hle : W i ⊓ W j ⊓ W i₀ ≤ W i₀ ⊓ W i ⊓ W j :=
      le_inf (le_inf inf_le_right (inf_le_of_left_le inf_le_left))
        (inf_le_of_left_le inf_le_right)
    simpa only [map_sum, map_mul, resY_comp] using congr_arg (resY hle) hcoc⟩

/-- Extract the local matrix representation `A i : Matrix (Fin n) (Fin n) Γ(Y, W i)` of any
morphism `φ : cocycleModule D₁ ⟶ cocycleModule D₂`, functorially and intertwining `tr`. -/
def matrixOfHom (D₁ D₂ : CocycleData Y W n)
    (φ : cocycleModule D₁ ⟶ cocycleModule D₂) (i : ι) :
    Matrix (Fin n) (Fin n) Γ(Y, W i) :=
  Matrix.of fun a b =>
    resY (le_inf (le_refl (W i)) (le_refl (W i)))
      (((φ.val.app (Opposite.op (W i))).hom (basisSec D₁ i b)).1 i a)

lemma hom_app_on_chart (D₁ D₂ : CocycleData Y W n)
    (φ : cocycleModule D₁ ⟶ cocycleModule D₂) (i : ι) {U : Y.Opens} (hU : U ≤ W i)
    (f : CocycleSec D₁ U) (a : Fin n) :
    (((φ.val.app (Opposite.op U)).hom f).1 i a) =
    ∑ b : Fin n, resY (inf_le_right.trans hU) (matrixOfHom D₁ D₂ φ i a b) * f.1 i b := by
  have hdecomp : f = ∑ b : Fin n,
      (resY (le_inf hU (le_refl U)) (f.1 i b)) •
        cocycleRes D₁ hU (basisSec D₁ i b) := by
    apply Subtype.ext; ext j c
    have hsum : (∑ b : Fin n,
        (resY (le_inf hU (le_refl U)) (f.1 i b)) •
          cocycleRes D₁ hU (basisSec D₁ i b)).1 j c =
        ∑ b : Fin n, resY inf_le_right (resY (le_inf hU (le_refl U)) (f.1 i b)) *
          (cocycleRes D₁ hU (basisSec D₁ i b)).1 j c := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => rfl
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact congr_arg₂ (· + ·) rfl ih
    rw [hsum]
    have hres := congr_arg (resY (le_inf (le_inf (inf_le_right.trans hU) inf_le_left) inf_le_right :
      W j ⊓ U ≤ W i ⊓ W j ⊓ U)) (f.2 i j c)
    simp only [cocycleRes, basisSec, map_sum, map_mul, resY_comp, resY_id] at hres ⊢
    rw [← hres]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hmap_sum : (φ.val.app (Opposite.op U)).hom f =
      ∑ b : Fin n, (φ.val.app (Opposite.op U)).hom
        ((resY (le_inf hU (le_refl U)) (f.1 i b)) •
          cocycleRes D₁ hU (basisSec D₁ i b)) :=
    (congr_arg (φ.val.app (Opposite.op U)).hom hdecomp).trans
      (map_sum (φ.val.app (Opposite.op U)).hom _ _)
  rw [hmap_sum]
  have hsum2 : (∑ b : Fin n, (φ.val.app (Opposite.op U)).hom
      ((resY (le_inf hU (le_refl U)) (f.1 i b)) •
        cocycleRes D₁ hU (basisSec D₁ i b))).1 i a =
      ∑ b : Fin n, ((φ.val.app (Opposite.op U)).hom
        ((resY (le_inf hU (le_refl U)) (f.1 i b)) •
          cocycleRes D₁ hU (basisSec D₁ i b))).1 i a := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => rfl
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact congr_arg₂ (· + ·) rfl ih
  rw [hsum2]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hsmul : (((φ.val.app (Opposite.op U)).hom
      ((resY (le_inf hU (le_refl U)) (f.1 i b)) •
        cocycleRes D₁ hU (basisSec D₁ i b))).1 i a) =
      resY inf_le_right (resY (le_inf hU (le_refl U)) (f.1 i b)) *
        (((φ.val.app (Opposite.op U)).hom (cocycleRes D₁ hU (basisSec D₁ i b))).1 i a) :=
    congr_fun (congr_fun (congr_arg Subtype.val ((φ.val.app (Opposite.op U)).hom.map_smul
      (resY (le_inf hU (le_refl U)) (f.1 i b)) (cocycleRes D₁ hU (basisSec D₁ i b)))) i) a
  have hnat : (((φ.val.app (Opposite.op U)).hom (cocycleRes D₁ hU (basisSec D₁ i b))).1 i a) =
      resY (inf_le_inf_left (W i) hU)
        (((φ.val.app (Opposite.op (W i))).hom (basisSec D₁ i b)).1 i a) :=
    congr((($(φ.val.naturality (homOfLE hU).op) (basisSec D₁ i b))).1 i a)
  refine hsmul.trans ?_
  rw [hnat]
  simp only [matrixOfHom, Matrix.of_apply, resY_comp, resY_id, mul_comm]

lemma matrixOfHom_id (D : CocycleData Y W n) (i : ι) :
    matrixOfHom D D (𝟙 (cocycleModule D)) i = 1 := by
  ext a b
  have hcomp : matrixOfHom D D (𝟙 (cocycleModule D)) i a b =
      resY (le_inf (le_refl (W i)) (le_refl (W i))) (D.tr i i a b) := resY_comp _ _ _
  rw [hcomp, congr_fun (congr_fun (D.tr_diag i) a) b]
  by_cases hab : a = b <;> simp [hab, Matrix.one_apply]

lemma matrixOfHom_comp (D₁ D₂ D₃ : CocycleData Y W n)
    (φ : cocycleModule D₁ ⟶ cocycleModule D₂) (ψ : cocycleModule D₂ ⟶ cocycleModule D₃)
    (i : ι) :
    matrixOfHom D₁ D₃ (φ ≫ ψ) i = matrixOfHom D₂ D₃ ψ i * matrixOfHom D₁ D₂ φ i := by
  ext a b
  have happ := hom_app_on_chart D₂ D₃ ψ i (le_refl (W i))
    ((φ.val.app (Opposite.op (W i))).hom (basisSec D₁ i b)) a
  change resY _ (((ψ.val.app (Opposite.op (W i))).hom
    ((φ.val.app (Opposite.op (W i))).hom (basisSec D₁ i b))).1 i a) = _
  rw [happ]
  simp only [Matrix.mul_apply, map_sum, map_mul, resY_comp, matrixOfHom, Matrix.of_apply]

lemma matrixOfHom_intertwine (D₁ D₂ : CocycleData Y W n)
    (φ : cocycleModule D₁ ⟶ cocycleModule D₂) (i j : ι) :
    D₂.tr i j * (matrixOfHom D₁ D₂ φ i).map (resY inf_le_left) =
    (matrixOfHom D₁ D₂ φ j).map (resY inf_le_right) * D₁.tr i j := by
  ext a b
  let U : Y.Opens := W i ⊓ W j
  let s : CocycleSec D₁ U := cocycleRes D₁ (inf_le_left : U ≤ W i) (basisSec D₁ i b)
  have hφs_compat := ((φ.val.app (Opposite.op U)).hom s).2 i j a
  have hle : U ≤ W i ⊓ W j ⊓ U := le_inf (le_refl U) (le_refl U)
  have h1 := congr_arg (resY hle) hφs_compat
  simp only [map_sum, map_mul, resY_comp, resY_id] at h1
  have hi (c : Fin n) :
      resY (le_inf inf_le_left (le_refl U) : U ≤ W i ⊓ U)
        (((φ.val.app (Opposite.op U)).hom s).1 i c) =
      resY inf_le_left (matrixOfHom D₁ D₂ φ i c b) := by
    have hnat : (((φ.val.app (Opposite.op U)).hom s).1 i c) =
        resY (inf_le_inf_left (W i) (inf_le_left : U ≤ W i))
          (((φ.val.app (Opposite.op (W i))).hom (basisSec D₁ i b)).1 i c) :=
      congr((($(φ.val.naturality (homOfLE (inf_le_left : U ≤ W i)).op)
        (basisSec D₁ i b))).1 i c)
    rw [hnat]
    simp only [matrixOfHom, Matrix.of_apply, resY_comp]
  have hj :
      resY (le_inf inf_le_right (le_refl U) : U ≤ W j ⊓ U)
        (((φ.val.app (Opposite.op U)).hom s).1 j a) =
      ∑ c : Fin n, resY inf_le_right (matrixOfHom D₁ D₂ φ j a c) * D₁.tr i j c b := by
    rw [hom_app_on_chart D₁ D₂ φ j (inf_le_right : U ≤ W j) s a]
    simp only [s, cocycleRes, basisSec, map_sum, map_mul, resY_comp, resY_id]
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rw [← hj, ← h1]
  exact Finset.sum_congr rfl (fun c _ => by rw [hi c])

end CocycleModule

lemma resYHom_comp {Y : Scheme.{0}} {U₁ U₂ U₃ : Y.Opens} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃) :
    (resYHom h₁).comp (resYHom h₂) = resYHom (h₁.trans h₂) :=
  RingHom.ext (resY_comp h₁ h₂)

/-. ### Section 6: Gluing the counterexample bundles `E, F, G` on `Y = X ×_ℝ 𝔸¹_ℝ` -/

def pOvW (a : Bool) : schemeY.Opens :=
  openY (Proj.basicOpen AC (if a then cX 1 else cX 0)) (Proj.basicOpen AP (pY 0 * pY 1))

def cOvW (b : Bool) : schemeY.Opens :=
  openY (Proj.basicOpen AC (cX 0 * cX 1)) (Proj.basicOpen AP (if b then pY 1 else pY 0))

def fullOvW : schemeY.Opens :=
  openY (Proj.basicOpen AC (cX 0 * cX 1)) (Proj.basicOpen AP (pY 0 * pY 1))

lemma openY_mono {UC₁ UC₂ : conicScheme.Opens} {UP₁ UP₂ : p1Scheme.Opens}
    (hC : UC₁ ≤ UC₂) (hP : UP₁ ≤ UP₂) : openY UC₁ UP₁ ≤ openY UC₂ UP₂ :=
  fun _ hz => ⟨hC hz.1, hP hz.2⟩

lemma openY_inf (UC₁ UC₂ : conicScheme.Opens) (UP₁ UP₂ : p1Scheme.Opens) :
    openY UC₁ UP₁ ⊓ openY UC₂ UP₂ = openY (UC₁ ⊓ UC₂) (UP₁ ⊓ UP₂) := by
  ext z; exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨⟨a, c⟩, ⟨b, d⟩⟩,
    fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ => ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩

lemma basicOpenC_inf (a₁ a₂ : Bool) (h : a₁ ≠ a₂) :
    Proj.basicOpen AC (if a₁ then cX 1 else cX 0) ⊓
      Proj.basicOpen AC (if a₂ then cX 1 else cX 0) =
    Proj.basicOpen AC (cX 0 * cX 1) := by
  rw [Proj.basicOpen_mul]
  cases a₁ <;> cases a₂
  · exact absurd rfl h
  · rfl
  · exact inf_comm _ _
  · exact absurd rfl h

lemma basicOpenP_inf (b₁ b₂ : Bool) (h : b₁ ≠ b₂) :
    Proj.basicOpen AP (if b₁ then pY 1 else pY 0) ⊓
      Proj.basicOpen AP (if b₂ then pY 1 else pY 0) =
    Proj.basicOpen AP (pY 0 * pY 1) := by
  rw [Proj.basicOpen_mul]
  cases b₁ <;> cases b₂
  · exact absurd rfl h
  · rfl
  · exact inf_comm _ _
  · exact absurd rfl h

lemma pOvW_le (a b : Bool) : pOvW a ≤ chartW (a, b) :=
  openY_mono le_rfl (by rw [Proj.basicOpen_mul]; cases b <;> [exact inf_le_left; exact inf_le_right])

lemma cOvW_le (a b : Bool) : cOvW b ≤ chartW (a, b) :=
  openY_mono (by rw [Proj.basicOpen_mul]; cases a <;> [exact inf_le_left; exact inf_le_right]) le_rfl

lemma fullOvW_le_pOv (a : Bool) : fullOvW ≤ pOvW a :=
  openY_mono (by rw [Proj.basicOpen_mul]; cases a <;> [exact inf_le_left; exact inf_le_right]) le_rfl

lemma fullOvW_le_cOv (b : Bool) : fullOvW ≤ cOvW b :=
  openY_mono le_rfl (by rw [Proj.basicOpen_mul]; cases b <;> [exact inf_le_left; exact inf_le_right])

lemma chartW_inf_pOv {i j : Bool × Bool} (h1 : i.1 = j.1) (h2 : i.2 ≠ j.2) :
    chartW i ⊓ chartW j = pOvW i.1 := by
  simp only [chartW, pOvW, openY_inf, ← h1, inf_idem, basicOpenP_inf i.2 j.2 h2]

lemma chartW_inf_cOv {i j : Bool × Bool} (h1 : i.1 ≠ j.1) (h2 : i.2 = j.2) :
    chartW i ⊓ chartW j = cOvW i.2 := by
  simp only [chartW, cOvW, openY_inf, ← h2, inf_idem, basicOpenC_inf i.1 j.1 h1]

lemma chartW_inf_full {i j : Bool × Bool} (h1 : i.1 ≠ j.1) (h2 : i.2 ≠ j.2) :
    chartW i ⊓ chartW j = fullOvW := by
  simp only [chartW, fullOvW, openY_inf, basicOpenC_inf i.1 j.1 h1, basicOpenP_inf i.2 j.2 h2]

def ιYChart (i : Bool × Bool) : Spec (.of ChartAlg) ⟶ schemeY :=
  tripleOpenImmY (ιCChart i.1) (ιPChart i.2) (ιCChart_fC i.1) (ιPChart_fP i.2) eYChart

def ιYPOv (a : Bool) : Spec (.of POvAlg) ⟶ schemeY :=
  tripleOpenImmY (ιCChart a) ιPOv (ιCChart_fC a) ιPOv_fP eYPOv

def ιYCOv (b : Bool) : Spec (.of COvAlg) ⟶ schemeY :=
  tripleOpenImmY ιCOv (ιPChart b) ιCOv_fC (ιPChart_fP b) eYCOv

def ιYFull : Spec (.of FullOvAlg) ⟶ schemeY :=
  tripleOpenImmY ιCOv ιPOv ιCOv_fC ιPOv_fP eYFull

instance instOpenImmYChart (i : Bool × Bool) : IsOpenImmersion (ιYChart i) :=
  tripleOpenImmY_isOpenImmersion _ _ _ _ _

instance instOpenImmYPOv (a : Bool) : IsOpenImmersion (ιYPOv a) :=
  tripleOpenImmY_isOpenImmersion _ _ _ _ _

instance instOpenImmYCOv (b : Bool) : IsOpenImmersion (ιYCOv b) :=
  tripleOpenImmY_isOpenImmersion _ _ _ _ _

instance instOpenImmYFull : IsOpenImmersion ιYFull :=
  tripleOpenImmY_isOpenImmersion _ _ _ _ _

lemma ιYChart_range (i : Bool × Bool) : (ιYChart i).opensRange = chartW i :=
  (tripleOpenImmY_range _ _ _ _ _).trans (by rw [ιCChart_range, ιPChart_range]; rfl)

lemma ιYPOv_range (a : Bool) : (ιYPOv a).opensRange = pOvW a :=
  (tripleOpenImmY_range _ _ _ _ _).trans (by rw [ιCChart_range, ιPOv_range, ← Proj.basicOpen_mul]; rfl)

lemma ιYCOv_range (b : Bool) : (ιYCOv b).opensRange = cOvW b :=
  (tripleOpenImmY_range _ _ _ _ _).trans (by rw [ιCOv_range, ιPChart_range, ← Proj.basicOpen_mul]; rfl)

lemma ιYFull_range : ιYFull.opensRange = fullOvW :=
  (tripleOpenImmY_range _ _ _ _ _).trans
    (by rw [ιCOv_range, ιPOv_range, ← Proj.basicOpen_mul, ← Proj.basicOpen_mul]; rfl)

def chartEquiv (i : Bool × Bool) : ChartAlg ≃+* Γ(schemeY, chartW i) :=
  sectionsEquivOfOpenImm (ιYChart i) (chartW i) (ιYChart_range i)

def pOvEquiv (a : Bool) : POvAlg ≃+* Γ(schemeY, pOvW a) :=
  sectionsEquivOfOpenImm (ιYPOv a) (pOvW a) (ιYPOv_range a)

def cOvEquiv (b : Bool) : COvAlg ≃+* Γ(schemeY, cOvW b) :=
  sectionsEquivOfOpenImm (ιYCOv b) (cOvW b) (ιYCOv_range b)

def fullOvEquiv : FullOvAlg ≃+* Γ(schemeY, fullOvW) :=
  sectionsEquivOfOpenImm ιYFull fullOvW ιYFull_range

lemma tensorP1_compat {B : Type} [CommRing B] [Algebra ℝ B] (b : Bool) (w : B) (p : ℝ[X]) :
    (if b then polyToInvLaurent B else Polynomial.toLaurent)
      (tensorPolyEquiv B (w ⊗ₜ[ℝ] p)) =
    tensorLaurentEquiv B (w ⊗ₜ[ℝ] embedP1AlgHom b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [TensorProduct.tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial]
    have hT (b' : Bool) :
        tensorLaurentEquiv B (1 ⊗ₜ[ℝ] (if b' then LaurentPolynomial.T (-1)
          else (LaurentPolynomial.T 1 : LaurentPolynomial ℝ))) =
        if b' then LaurentPolynomial.T (-1) else LaurentPolynomial.T 1 := by
      cases b' <;>
      · dsimp only [Bool.false_eq_true, ↓reduceIte, tensorLaurentEquiv,
          AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul]
        refine (congr_arg (LaurentPolynomial.C (1 : B) * ·)
          ((AddMonoidAlgebra.liftNC_single _ _ _ (1 : ℝ)).trans ?_)).trans
          (by rw [map_one, one_mul])
        change LaurentPolynomial.C (algebraMap ℝ B 1) * _ = _
        rw [map_one, map_one, one_mul]; rfl
    have hC (u : B) : tensorLaurentEquiv B (u ⊗ₜ[ℝ] (1 : LaurentPolynomial ℝ)) =
        LaurentPolynomial.C u := by
      dsimp only [tensorLaurentEquiv, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul]
      have h1L : (tensorLaurentEquiv B) (u ⊗ₜ[ℝ] (LaurentPolynomial.T 0 : LaurentPolynomial ℝ)) =
          LaurentPolynomial.C u := by
        dsimp only [tensorLaurentEquiv, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul]
        refine (congr_arg (LaurentPolynomial.C u * ·)
          ((AddMonoidAlgebra.liftNC_single _ _ 0 (1 : ℝ)).trans ?_)).trans (mul_one _)
        change LaurentPolynomial.C (algebraMap ℝ B 1) * LaurentPolynomial.T 0 = 1
        rw [map_one, map_one, LaurentPolynomial.T_zero, mul_one]
      rwa [LaurentPolynomial.T_zero] at h1L
    have hpow : (w ⊗ₜ[ℝ] embedP1AlgHom b (Polynomial.C r * X ^ n)) =
        ((r • w) ⊗ₜ[ℝ] (1 : LaurentPolynomial ℝ)) *
          (1 ⊗ₜ[ℝ] (if b then LaurentPolynomial.T (-1) else LaurentPolynomial.T 1)) ^ n := by
      have htm := (Algebra.TensorProduct.tmul_mul_tmul (R := ℝ) (r • w) (1 : B)
        (1 : LaurentPolynomial ℝ)
        ((if b then LaurentPolynomial.T (-1) else LaurentPolynomial.T 1) ^ n)).symm
      rw [mul_one, one_mul] at htm
      rw [Algebra.TensorProduct.tmul_pow, one_pow, ← htm, TensorProduct.smul_tmul,
        Algebra.smul_def]
      congr 1
      cases b
      · change Polynomial.toLaurent (Polynomial.C r * X ^ n) =
          algebraMap ℝ (LaurentPolynomial ℝ) r * LaurentPolynomial.T 1 ^ n
        rw [map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]; rfl
      · change polyToInvLaurent ℝ (Polynomial.C r * X ^ n) =
          algebraMap ℝ (LaurentPolynomial ℝ) r * LaurentPolynomial.T (-1) ^ n
        rw [map_mul, map_pow, polyToInvLaurent_C, polyToInvLaurent_X]; rfl
    rw [hpow, map_mul, map_pow, hC, hT]
    have hpoly : tensorPolyEquiv B (w ⊗ₜ[ℝ] (Polynomial.C r * X ^ n)) =
        Polynomial.C (r • w) * X ^ n := by
      change Polynomial.C w * (Polynomial.aeval (R := ℝ) (X : B[X])) (Polynomial.C r * X ^ n) = _
      rw [map_mul, map_pow, aeval_C, aeval_X, IsScalarTower.algebraMap_apply ℝ B B[X],
        Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul, Algebra.smul_def,
        mul_comm (algebraMap ℝ B r)]
    rw [hpoly]
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_pow,
        Polynomial.toLaurent_C, Polynomial.toLaurent_X,
        polyToInvLaurent_C, polyToInvLaurent_X]

lemma tensorPoly_map_compat {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂]
    [Algebra ℝ B₁] [Algebra ℝ B₂] (φ : B₁ →+* B₂) (hφ : ∀ r : ℝ, φ (algebraMap ℝ B₁ r) = algebraMap ℝ B₂ r)
    (w : B₁) (p : ℝ[X]) :
    Polynomial.mapRingHom φ (tensorPolyEquiv B₁ (w ⊗ₜ[ℝ] p)) =
      tensorPolyEquiv B₂ (φ w ⊗ₜ[ℝ] p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [TensorProduct.tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial]
    have htp {B : Type} [CommRing B] [Algebra ℝ B] (u : B) :
        tensorPolyEquiv B (u ⊗ₜ[ℝ] (Polynomial.C r * X ^ n)) =
          Polynomial.C (u * algebraMap ℝ B r) * X ^ n := by
      change Polynomial.C u * (Polynomial.aeval (R := ℝ) (X : B[X])) (Polynomial.C r * X ^ n) = _
      rw [map_mul, map_pow, aeval_C, aeval_X, IsScalarTower.algebraMap_apply ℝ B B[X],
        Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
    rw [htp, htp, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul φ, hφ]

lemma pOvToFull_tensor_compat (a : Bool) (w : ConicAlg ℝ[X]) (q : LaurentPolynomial ℝ) :
    pOvToFull a (tensorLaurentEquiv (ConicAlg ℝ[X]) (w ⊗ₜ[ℝ] q)) =
      tensorLaurentEquiv (ConicOv ℝ[X])
        ((if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X]) w ⊗ₜ[ℝ] q) := by
  set φ : ConicAlg ℝ[X] →+* ConicOv ℝ[X] := if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X]
  have hφ (r : ℝ) : φ (algebraMap ℝ (ConicAlg ℝ[X]) r) = algebraMap ℝ (ConicOv ℝ[X]) r := by
    rw [algebraMap_real_conicAlgRX, algebraMap_real_conicOvRX]
    cases a <;> simp [φ, embedConic₀, embedConic₁, conicC,
      Polynomial.toLaurent_C, polyToInvLaurent_C]
  refine LaurentPolynomial.induction_on' q
    (fun q1 q2 h1 h2 => by simp only [TensorProduct.tmul_add, map_add] at h1 h2 ⊢; rw [h1, h2]) ?_
  intro n r
  have h1 {B : Type} [CommRing B] [Algebra ℝ B] (u : B) :
      tensorLaurentEquiv B (u ⊗ₜ[ℝ] (LaurentPolynomial.C r * LaurentPolynomial.T n)) =
        LaurentPolynomial.C (u * algebraMap ℝ B r) * LaurentPolynomial.T n := by
    dsimp only [tensorLaurentEquiv, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul]
    have hs : LaurentPolynomial.C r * LaurentPolynomial.T n = AddMonoidAlgebra.single n r :=
      (LaurentPolynomial.single_eq_C_mul_T r n).symm
    rw [hs]
    exact (congr_arg (LaurentPolynomial.C u * ·)
      (AddMonoidAlgebra.liftNC_single _ _ n r)).trans
      (by change LaurentPolynomial.C u * (LaurentPolynomial.C (algebraMap ℝ B r) * LaurentPolynomial.T n) = _
          rw [← mul_assoc, ← map_mul])
  rw [h1, h1, map_mul (pOvToFull a), ← hφ, ← map_mul φ]
  have hC (u : ConicAlg ℝ[X]) : pOvToFull a (LaurentPolynomial.C u) =
      LaurentPolynomial.C (φ u) :=
    (AddMonoidAlgebra.liftNC_single _ _ 0 u).trans
      (by change LaurentPolynomial.C (φ u) * LaurentPolynomial.T 0 = _
          rw [LaurentPolynomial.T_zero, mul_one])
  have hT : pOvToFull a (LaurentPolynomial.T n) = LaurentPolynomial.T n :=
    (AddMonoidAlgebra.liftNC_single _ _ n (1 : ConicAlg ℝ[X])).trans
      (by change LaurentPolynomial.C (φ 1) * LaurentPolynomial.T n = _
          rw [map_one, map_one, one_mul])
  rw [hC, hT]

lemma resY_chart_pOv (a b : Bool) {h : pOvW a ≤ chartW (a, b)} (f : ChartAlg) :
    resY h (chartEquiv (a, b) f) = pOvEquiv a (chartToPOv b f) := by
  refine sectionsEquivOfOpenImm_natural (ιYChart (a, b)) (chartW (a, b)) (ιYChart_range (a, b))
    (ιYPOv a) (pOvW a) (ιYPOv_range a) h (chartToPOv b) ?_ f
  refine tripleOpenImmY_natural _ _ _ _ _ _ _ _ _ _
    (AlgHom.id ℝ (ConicAlg ℝ)) (embedP1AlgHom b) (chartToPOv b)
    ((congr_arg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _))
    (ιPOv_fac b) (fun z p t => ?_)
  exact tensorP1_compat b (conicAlgPolyEquiv (tensorPolyEquiv (ConicAlg ℝ) (z ⊗ₜ[ℝ] t))) p

lemma resY_chart_cOv (a b : Bool) {h : cOvW b ≤ chartW (a, b)} (f : ChartAlg) :
    resY h (chartEquiv (a, b) f) = cOvEquiv b (chartToCOv a f) := by
  refine sectionsEquivOfOpenImm_natural (ιYChart (a, b)) (chartW (a, b)) (ιYChart_range (a, b))
    (ιYCOv b) (cOvW b) (ιYCOv_range b) h (chartToCOv a) ?_ f
  refine tripleOpenImmY_natural _ _ _ _ _ _ _ _ _ _
    (embedConicAlgHom a) (AlgHom.id ℝ ℝ[X]) (chartToCOv a)
    (ιCOv_fac a) ((congr_arg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _))
    (fun z p t => ?_)
  have hφ : ∀ r : ℝ, (if a then embedConic₁ ℝ[X] else embedConic₀ ℝ[X])
      (algebraMap ℝ (ConicAlg ℝ[X]) r) = algebraMap ℝ (ConicOv ℝ[X]) r := fun r => by
    cases a <;> simp [algebraMap_real_conicAlgRX, algebraMap_real_conicOvRX,
      embedConic₀, embedConic₁, conicC,
      Polynomial.toLaurent_C, polyToInvLaurent_C]
  have hL : eYChart ((z ⊗ₜ[ℝ] p) ⊗ₜ[ℝ] t) =
      tensorPolyEquiv (ConicAlg ℝ[X])
        (conicAlgPolyEquiv (tensorPolyEquiv (ConicAlg ℝ) (z ⊗ₜ[ℝ] t)) ⊗ₜ[ℝ] p) := rfl
  have hR : eYCOv ((embedConicAlgHom a z ⊗ₜ[ℝ] p) ⊗ₜ[ℝ] t) =
      tensorPolyEquiv (ConicOv ℝ[X])
        (conicOvPolyEquiv (tensorPolyEquiv (ConicOv ℝ) (embedConicAlgHom a z ⊗ₜ[ℝ] t)) ⊗ₜ[ℝ] p) := rfl
  dsimp only [AlgHom.id_apply]; rw [hL, hR]
  exact (tensorPoly_map_compat _ hφ _ p).trans (by rw [conicPoly_compat])

lemma resY_pOv_full (a : Bool) {h : fullOvW ≤ pOvW a} (f : POvAlg) :
    resY h (pOvEquiv a f) = fullOvEquiv (pOvToFull a f) := by
  refine sectionsEquivOfOpenImm_natural (ιYPOv a) (pOvW a) (ιYPOv_range a)
    ιYFull fullOvW ιYFull_range h (pOvToFull a) ?_ f
  refine tripleOpenImmY_natural _ _ _ _ _ _ _ _ _ _
    (embedConicAlgHom a) (AlgHom.id ℝ (LaurentPolynomial ℝ)) (pOvToFull a)
    (ιCOv_fac a) ((congr_arg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _))
    (fun z q t => by
      have hL : eYPOv ((z ⊗ₜ[ℝ] q) ⊗ₜ[ℝ] t) =
          tensorLaurentEquiv (ConicAlg ℝ[X])
            (conicAlgPolyEquiv (tensorPolyEquiv (ConicAlg ℝ) (z ⊗ₜ[ℝ] t)) ⊗ₜ[ℝ] q) := rfl
      have hR : eYFull ((embedConicAlgHom a z ⊗ₜ[ℝ] q) ⊗ₜ[ℝ] t) =
          tensorLaurentEquiv (ConicOv ℝ[X])
            (conicOvPolyEquiv (tensorPolyEquiv (ConicOv ℝ) (embedConicAlgHom a z ⊗ₜ[ℝ] t)) ⊗ₜ[ℝ] q) := rfl
      dsimp only [AlgHom.id_apply]; rw [hL, hR]
      exact (pOvToFull_tensor_compat a _ q).trans (by rw [conicPoly_compat]))

lemma resY_cOv_full (b : Bool) {h : fullOvW ≤ cOvW b} (f : COvAlg) :
    resY h (cOvEquiv b f) = fullOvEquiv (cOvToFull b f) := by
  refine sectionsEquivOfOpenImm_natural (ιYCOv b) (cOvW b) (ιYCOv_range b)
    ιYFull fullOvW ιYFull_range h (cOvToFull b) ?_ f
  refine tripleOpenImmY_natural _ _ _ _ _ _ _ _ _ _
    (AlgHom.id ℝ (ConicOv ℝ)) (embedP1AlgHom b) (cOvToFull b)
    ((congr_arg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _))
    (ιPOv_fac b) (fun z p t => ?_)
  exact tensorP1_compat b (conicOvPolyEquiv (tensorPolyEquiv (ConicOv ℝ) (z ⊗ₜ[ℝ] t))) p

/-- Uniform 4-chart `CocycleData` on `schemeY` from commuting `P¹`- and `C`-transitions. -/
structure YTransData (n : ℕ) where
  tP : Bool → Matrix (Fin n) (Fin n) POvAlg
  tPInv : Bool → Matrix (Fin n) (Fin n) POvAlg
  tC : Matrix (Fin n) (Fin n) COvAlg
  tCInv : Matrix (Fin n) (Fin n) COvAlg
  hP : ∀ a, tP a * tPInv a = 1 ∧ tPInv a * tP a = 1
  hC : tC * tCInv = 1 ∧ tCInv * tC = 1
  hcomm : (tP true).map (pOvToFull true) * tC.map (cOvToFull false) =
    tC.map (cOvToFull true) * (tP false).map (pOvToFull false)

def stepPMat {n : ℕ} (T : YTransData n) (a b₁ b₂ : Bool) : Matrix (Fin n) (Fin n) POvAlg :=
  if b₁ = b₂ then 1 else if b₁ then T.tPInv a else T.tP a

def stepCMat {n : ℕ} (T : YTransData n) (a₁ a₂ : Bool) : Matrix (Fin n) (Fin n) COvAlg :=
  if a₁ = a₂ then 1 else if a₁ then T.tCInv else T.tC

lemma stepPMat_cocycle {n : ℕ} (T : YTransData n) (a b₁ b₂ b₃ : Bool) :
    stepPMat T a b₂ b₃ * stepPMat T a b₁ b₂ = stepPMat T a b₁ b₃ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp [stepPMat, (T.hP a).1, (T.hP a).2]

lemma stepCMat_cocycle {n : ℕ} (T : YTransData n) (a₁ a₂ a₃ : Bool) :
    stepCMat T a₂ a₃ * stepCMat T a₁ a₂ = stepCMat T a₁ a₃ := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;>
    simp [stepCMat, T.hC.1, T.hC.2]

def fullTrMat {n : ℕ} (T : YTransData n) (i j : Bool × Bool) : Matrix (Fin n) (Fin n) FullOvAlg :=
  (stepCMat T i.1 j.1).map (cOvToFull j.2) * (stepPMat T i.1 i.2 j.2).map (pOvToFull i.1)

lemma map_mat_mul {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (A B : Matrix (Fin n) (Fin n) R) : (A * B).map φ = A.map φ * B.map φ :=
  (RingHom.mapMatrix φ).map_mul A B

lemma map_mat_one {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (1 : Matrix (Fin n) (Fin n) R).map φ = 1 :=
  (RingHom.mapMatrix φ).map_one

lemma stepPC_comm {n : ℕ} (T : YTransData n) (a₁ a₂ b₁ b₂ : Bool) :
    (stepPMat T a₂ b₁ b₂).map (pOvToFull a₂) * (stepCMat T a₁ a₂).map (cOvToFull b₁) =
    (stepCMat T a₁ a₂).map (cOvToFull b₂) * (stepPMat T a₁ b₁ b₂).map (pOvToFull a₁) := by
  have hp1 (a : Bool) : (T.tP a).map (pOvToFull a) * (T.tPInv a).map (pOvToFull a) = 1 := by
    rw [← map_mat_mul, (T.hP a).1, map_mat_one]
  have hp2 (a : Bool) : (T.tPInv a).map (pOvToFull a) * (T.tP a).map (pOvToFull a) = 1 := by
    rw [← map_mat_mul, (T.hP a).2, map_mat_one]
  have hc1 (b : Bool) : T.tC.map (cOvToFull b) * T.tCInv.map (cOvToFull b) = 1 := by
    rw [← map_mat_mul, T.hC.1, map_mat_one]
  have hc2 (b : Bool) : T.tCInv.map (cOvToFull b) * T.tC.map (cOvToFull b) = 1 := by
    rw [← map_mat_mul, T.hC.2, map_mat_one]
  have hFT : (T.tPInv true).map (pOvToFull true) * T.tC.map (cOvToFull true) =
      T.tC.map (cOvToFull false) * (T.tPInv false).map (pOvToFull false) := by
    calc
      _ = (T.tPInv true).map (pOvToFull true) *
            (T.tC.map (cOvToFull true) * (T.tP false).map (pOvToFull false)) *
            (T.tPInv false).map (pOvToFull false) := by
          simp only [mul_assoc, hp1, mul_one]
      _ = (T.tPInv true).map (pOvToFull true) *
            (T.tP true).map (pOvToFull true) * T.tC.map (cOvToFull false) *
            (T.tPInv false).map (pOvToFull false) := by
          rw [← T.hcomm]; simp only [mul_assoc]
      _ = _ := by rw [hp2, one_mul]
  have hTF : (T.tP false).map (pOvToFull false) * T.tCInv.map (cOvToFull false) =
      T.tCInv.map (cOvToFull true) * (T.tP true).map (pOvToFull true) := by
    calc
      _ = T.tCInv.map (cOvToFull true) *
            (T.tC.map (cOvToFull true) * (T.tP false).map (pOvToFull false)) *
            T.tCInv.map (cOvToFull false) := by
          simp only [← mul_assoc, hc2, one_mul]
      _ = T.tCInv.map (cOvToFull true) * (T.tP true).map (pOvToFull true) *
            (T.tC.map (cOvToFull false) * T.tCInv.map (cOvToFull false)) := by
          rw [← T.hcomm]; simp only [mul_assoc]
      _ = _ := by rw [hc1, mul_one]
  have hTT : (T.tPInv false).map (pOvToFull false) * T.tCInv.map (cOvToFull true) =
      T.tCInv.map (cOvToFull false) * (T.tPInv true).map (pOvToFull true) := by
    calc
      _ = T.tCInv.map (cOvToFull false) *
            (T.tC.map (cOvToFull false) * (T.tPInv false).map (pOvToFull false)) *
            T.tCInv.map (cOvToFull true) := by
          simp only [← mul_assoc, hc2, one_mul]
      _ = T.tCInv.map (cOvToFull false) * (T.tPInv true).map (pOvToFull true) *
            (T.tC.map (cOvToFull true) * T.tCInv.map (cOvToFull true)) := by
          rw [← hFT]; simp only [mul_assoc]
      _ = _ := by rw [hc1, mul_one]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp only [stepPMat, stepCMat, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      map_mat_one, one_mul, mul_one]
  · exact T.hcomm
  · exact hFT
  · exact hTF
  · exact hTT

lemma fullTrMat_cocycle {n : ℕ} (T : YTransData n) (i j k : Bool × Bool) :
    fullTrMat T j k * fullTrMat T i j = fullTrMat T i k := by
  calc
    fullTrMat T j k * fullTrMat T i j
      = (stepCMat T j.1 k.1).map (cOvToFull k.2) *
          ((stepPMat T j.1 j.2 k.2).map (pOvToFull j.1) *
            (stepCMat T i.1 j.1).map (cOvToFull j.2)) *
          (stepPMat T i.1 i.2 j.2).map (pOvToFull i.1) := by
        simp only [fullTrMat, mul_assoc]
    _ = ((stepCMat T j.1 k.1).map (cOvToFull k.2) *
          (stepCMat T i.1 j.1).map (cOvToFull k.2)) *
          ((stepPMat T i.1 j.2 k.2).map (pOvToFull i.1) *
            (stepPMat T i.1 i.2 j.2).map (pOvToFull i.1)) := by
        rw [stepPC_comm]; simp only [mul_assoc]
    _ = fullTrMat T i k := by
        simp only [← map_mat_mul, stepCMat_cocycle, stepPMat_cocycle, fullTrMat]

def mkYCocycle {n : ℕ} (T : YTransData n) : CocycleData schemeY chartW n where
  covers := chartW_covers
  tr i j :=
    if h1 : i.1 = j.1 then
      if h2 : i.2 = j.2 then 1
      else (stepPMat T i.1 i.2 j.2).map
        ((resYHom (chartW_inf_pOv h1 h2).le).comp (pOvEquiv i.1).toRingHom)
    else
      if h2 : i.2 = j.2 then
        (stepCMat T i.1 j.1).map
          ((resYHom (chartW_inf_cOv h1 h2).le).comp (cOvEquiv i.2).toRingHom)
      else
        (fullTrMat T i j).map
          ((resYHom (chartW_inf_full h1 h2).le).comp fullOvEquiv.toRingHom)
  tr_diag i := by simp
  tr_cocycle i j k := by
    have htr_pOv (u v : Bool × Bool) (a : Bool) (hu : u.1 = a) (hv : v.1 = a)
        (hle : pOvW a ≤ chartW u ⊓ chartW v) :
        (if h1 : u.1 = v.1 then
          if h2 : u.2 = v.2 then (1 : Matrix (Fin n) (Fin n) Γ(schemeY, chartW u ⊓ chartW v))
          else (stepPMat T u.1 u.2 v.2).map
            ((resYHom (chartW_inf_pOv h1 h2).le).comp (pOvEquiv u.1).toRingHom)
        else
          if h2 : u.2 = v.2 then
            (stepCMat T u.1 v.1).map
              ((resYHom (chartW_inf_cOv h1 h2).le).comp (cOvEquiv u.2).toRingHom)
          else
            (fullTrMat T u v).map
              ((resYHom (chartW_inf_full h1 h2).le).comp fullOvEquiv.toRingHom)).map (resYHom hle) =
        (stepPMat T a u.2 v.2).map (pOvEquiv a).toRingHom := by
      subst hu
      rw [dif_pos hv.symm]
      by_cases h2 : u.2 = v.2
      · rw [dif_pos h2, stepPMat, if_pos h2, map_mat_one, map_mat_one]
      · rw [dif_neg h2]; ext r s
        simp only [Matrix.map_apply, RingHom.comp_apply, resY_comp, resY_id]
    have htr_cOv (u v : Bool × Bool) (b : Bool) (hu : u.2 = b) (hv : v.2 = b)
        (hle : cOvW b ≤ chartW u ⊓ chartW v) :
        (if h1 : u.1 = v.1 then
          if h2 : u.2 = v.2 then (1 : Matrix (Fin n) (Fin n) Γ(schemeY, chartW u ⊓ chartW v))
          else (stepPMat T u.1 u.2 v.2).map
            ((resYHom (chartW_inf_pOv h1 h2).le).comp (pOvEquiv u.1).toRingHom)
        else
          if h2 : u.2 = v.2 then
            (stepCMat T u.1 v.1).map
              ((resYHom (chartW_inf_cOv h1 h2).le).comp (cOvEquiv u.2).toRingHom)
          else
            (fullTrMat T u v).map
              ((resYHom (chartW_inf_full h1 h2).le).comp fullOvEquiv.toRingHom)).map (resYHom hle) =
        (stepCMat T u.1 v.1).map (cOvEquiv b).toRingHom := by
      subst hu
      by_cases h1 : u.1 = v.1
      · rw [dif_pos h1, dif_pos hv.symm, stepCMat, if_pos h1, map_mat_one, map_mat_one]
      · rw [dif_neg h1, dif_pos hv.symm]; ext r s
        simp only [Matrix.map_apply, RingHom.comp_apply, resY_comp, resY_id]
    have htr_full (u v : Bool × Bool) (hle : fullOvW ≤ chartW u ⊓ chartW v) :
        (if h1 : u.1 = v.1 then
          if h2 : u.2 = v.2 then (1 : Matrix (Fin n) (Fin n) Γ(schemeY, chartW u ⊓ chartW v))
          else (stepPMat T u.1 u.2 v.2).map
            ((resYHom (chartW_inf_pOv h1 h2).le).comp (pOvEquiv u.1).toRingHom)
        else
          if h2 : u.2 = v.2 then
            (stepCMat T u.1 v.1).map
              ((resYHom (chartW_inf_cOv h1 h2).le).comp (cOvEquiv u.2).toRingHom)
          else
            (fullTrMat T u v).map
              ((resYHom (chartW_inf_full h1 h2).le).comp fullOvEquiv.toRingHom)).map (resYHom hle) =
        (fullTrMat T u v).map fullOvEquiv.toRingHom := by
      by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2
      · simp [h1, h2, fullTrMat, stepCMat, stepPMat]
      · simp only [h1, h2, ↓reduceDIte, fullTrMat, stepCMat, ↓reduceIte, map_mat_one, one_mul]
        refine Matrix.ext fun r s => ?_
        simp only [Matrix.map_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, ← h1]
        exact (resY_comp _ _ _).trans (resY_pOv_full u.1 _)
      · simp only [h1, h2, ↓reduceDIte, fullTrMat, stepPMat, ↓reduceIte, map_mat_one, mul_one]
        refine Matrix.ext fun r s => ?_
        simp only [Matrix.map_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, ← h2]
        exact (resY_comp _ _ _).trans (resY_cOv_full u.2 _)
      · simp only [h1, h2, ↓reduceDIte]; ext r s
        simp only [Matrix.map_apply, RingHom.comp_apply, resY_comp, resY_id]
    have hmap_res {U₁ U₂ U₃ : schemeY.Opens} (h₁ : U₂ ≤ U₁) (h₂ : U₃ ≤ U₂)
        (A : Matrix (Fin n) (Fin n) Γ(schemeY, U₁)) :
        (A.map (resYHom h₁)).map (resYHom h₂) = A.map (resYHom (h₂.trans h₁)) := by
      refine Matrix.ext fun r s => ?_
      exact resY_comp h₂ h₁ (A r s)
    have hpull {U : schemeY.Opens} (heq : chartW i ⊓ chartW j ⊓ chartW k = U)
        {A B : Matrix (Fin n) (Fin n) Γ(schemeY, chartW i ⊓ chartW j ⊓ chartW k)}
        (h : A.map (resYHom heq.ge) = B.map (resYHom heq.ge)) : A = B := by
      refine Matrix.ext fun r s => ?_
      have hrs := congr_arg (resY heq.le) (congr_fun (congr_fun h r) s)
      change resY heq.le (resY heq.ge (A r s)) = resY heq.le (resY heq.ge (B r s)) at hrs
      simpa only [resY_comp, resY_id] using hrs
    by_cases hij : i = j
    · subst hij; simp
    by_cases hjk : j = k
    · subst hjk; simp
    by_cases h1 : i.1 = j.1 ∧ j.1 = k.1
    · have h2ij : i.2 ≠ j.2 := fun h => hij (Prod.ext h1.1 h)
      have heq : chartW i ⊓ chartW j ⊓ chartW k = pOvW i.1 := by
        rw [chartW_inf_pOv h1.1 h2ij, inf_eq_left]
        have hk : k = (i.1, k.2) := Prod.ext (h1.1.trans h1.2).symm rfl
        rw [hk]; exact pOvW_le i.1 k.2
      refine hpull heq ?_
      rw [map_mat_mul]
      simp only [hmap_res]
      rw [htr_pOv j k i.1 h1.1.symm (h1.1.trans h1.2).symm _,
        htr_pOv i j i.1 rfl h1.1.symm _,
        htr_pOv i k i.1 rfl (h1.1.trans h1.2).symm _,
        ← map_mat_mul, stepPMat_cocycle]
    by_cases h2 : i.2 = j.2 ∧ j.2 = k.2
    · have h1ij : i.1 ≠ j.1 := fun h => hij (Prod.ext h h2.1)
      have heq : chartW i ⊓ chartW j ⊓ chartW k = cOvW i.2 := by
        rw [chartW_inf_cOv h1ij h2.1, inf_eq_left]
        have hk : k = (k.1, i.2) := Prod.ext rfl (h2.1.trans h2.2).symm
        rw [hk]; exact cOvW_le k.1 i.2
      refine hpull heq ?_
      rw [map_mat_mul]
      simp only [hmap_res]
      rw [htr_cOv j k i.2 h2.1.symm (h2.1.trans h2.2).symm _,
        htr_cOv i j i.2 rfl h2.1.symm _,
        htr_cOv i k i.2 rfl (h2.1.trans h2.2).symm _,
        ← map_mat_mul, stepCMat_cocycle]
    · have heq : chartW i ⊓ chartW j ⊓ chartW k = fullOvW := by
        rcases i with ⟨a1, b1⟩; rcases j with ⟨a2, b2⟩; rcases k with ⟨a3, b3⟩
        have ha : ¬(a1 = a2 ∧ a2 = a3) := h1
        have hb : ¬(b1 = b2 ∧ b2 = b3) := h2
        simp only [chartW, fullOvW, openY_inf]
        have hC3 : Proj.basicOpen AC (if a1 then cX 1 else cX 0) ⊓
            Proj.basicOpen AC (if a2 then cX 1 else cX 0) ⊓
            Proj.basicOpen AC (if a3 then cX 1 else cX 0) =
            Proj.basicOpen AC (cX 0 * cX 1) := by
          rw [Proj.basicOpen_mul]
          have h10 {α : Type} [SemilatticeInf α] (u v : α) : u ⊓ v ⊓ u = u ⊓ v := by
            rw [inf_comm (u ⊓ v) u, inf_left_idem]
          have h11 {α : Type} [SemilatticeInf α] (u v : α) : u ⊓ v ⊓ v = u ⊓ v := inf_right_idem u v
          cases a1 <;> cases a2 <;> cases a3 <;>
            (first | exact absurd ⟨rfl, rfl⟩ ha
                   | (simp only [Bool.false_eq_true, ↓reduceIte]
                      first | rw [inf_idem] | rw [h10] | rw [h11]
                      try exact inf_comm _ _))
        have hP3 : Proj.basicOpen AP (if b1 then pY 1 else pY 0) ⊓
            Proj.basicOpen AP (if b2 then pY 1 else pY 0) ⊓
            Proj.basicOpen AP (if b3 then pY 1 else pY 0) =
            Proj.basicOpen AP (pY 0 * pY 1) := by
          rw [Proj.basicOpen_mul]
          have h10 {α : Type} [SemilatticeInf α] (u v : α) : u ⊓ v ⊓ u = u ⊓ v := by
            rw [inf_comm (u ⊓ v) u, inf_left_idem]
          have h11 {α : Type} [SemilatticeInf α] (u v : α) : u ⊓ v ⊓ v = u ⊓ v := inf_right_idem u v
          cases b1 <;> cases b2 <;> cases b3 <;>
            (first | exact absurd ⟨rfl, rfl⟩ hb
                   | (simp only [Bool.false_eq_true, ↓reduceIte]
                      first | rw [inf_idem] | rw [h10] | rw [h11]
                      try exact inf_comm _ _))
        rw [hC3, hP3]
      refine hpull heq ?_
      rw [map_mat_mul]
      simp only [hmap_res]
      rw [htr_full j k _, htr_full i j _, htr_full i k _, ← map_mat_mul, fullTrMat_cocycle]

/-- Isomorphism `cocycleModule (mkYCocycle T₁) ≅ cocycleModule (mkYCocycle T₂)` from chart matrices
intertwining `tC` and `tP`. -/
def yCocycleIso {n : ℕ} (T₁ T₂ : YTransData n)
    (Phi Psi : Bool × Bool → Matrix (Fin n) (Fin n) ChartAlg)
    (hinv : ∀ i, Phi i * Psi i = 1 ∧ Psi i * Phi i = 1)
    (hC : ∀ b, T₂.tC * (Phi (false, b)).map (chartToCOv false) =
      (Phi (true, b)).map (chartToCOv true) * T₁.tC)
    (hP : ∀ a, T₂.tP a * (Phi (a, false)).map (chartToPOv false) =
      (Phi (a, true)).map (chartToPOv true) * T₁.tP a) :
    cocycleModule (mkYCocycle T₁) ≅ cocycleModule (mkYCocycle T₂) := by
  have hstepP (a b₁ b₂ : Bool) :
      stepPMat T₂ a b₁ b₂ * (Phi (a, b₁)).map (chartToPOv b₁) =
      (Phi (a, b₂)).map (chartToPOv b₂) * stepPMat T₁ a b₁ b₂ := by
    cases b₁ <;> cases b₂ <;>
      simp only [stepPMat, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, mul_one]
    · exact hP a
    · calc
        T₂.tPInv a * (Phi (a, true)).map (chartToPOv true)
          = T₂.tPInv a * ((Phi (a, true)).map (chartToPOv true) * T₁.tP a) * T₁.tPInv a := by
              simp only [mul_assoc, (T₁.hP a).1, mul_one]
        _ = (T₂.tPInv a * T₂.tP a) * (Phi (a, false)).map (chartToPOv false) * T₁.tPInv a := by
              rw [← hP a]; simp only [mul_assoc]
        _ = _ := by rw [(T₂.hP a).2, one_mul]
  have hstepC (a₁ a₂ b : Bool) :
      stepCMat T₂ a₁ a₂ * (Phi (a₁, b)).map (chartToCOv a₁) =
      (Phi (a₂, b)).map (chartToCOv a₂) * stepCMat T₁ a₁ a₂ := by
    cases a₁ <;> cases a₂ <;>
      simp only [stepCMat, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, mul_one]
    · exact hC b
    · calc
        T₂.tCInv * (Phi (true, b)).map (chartToCOv true)
          = T₂.tCInv * ((Phi (true, b)).map (chartToCOv true) * T₁.tC) * T₁.tCInv := by
              simp only [mul_assoc, T₁.hC.1, mul_one]
        _ = (T₂.tCInv * T₂.tC) * (Phi (false, b)).map (chartToCOv false) * T₁.tCInv := by
              rw [← hC b]; simp only [mul_assoc]
        _ = _ := by rw [T₂.hC.2, one_mul]
  have hchart_full (a b : Bool) :
      (pOvToFull a).comp (chartToPOv b) = (cOvToFull b).comp (chartToCOv a) := by
    apply RingHom.ext; intro f
    apply fullOvEquiv.injective
    have h1 := resY_pOv_full a (h := fullOvW_le_pOv a) (chartToPOv b f)
    have h2 := resY_chart_pOv a b (h := pOvW_le a b) f
    have h3 := resY_cOv_full b (h := fullOvW_le_cOv b) (chartToCOv a f)
    have h4 := resY_chart_cOv a b (h := cOvW_le a b) f
    simp only [RingHom.comp_apply, ← h1, ← h2, ← h3, ← h4, resY_comp]
  have hfull (i j : Bool × Bool) :
      fullTrMat T₂ i j * (Phi i).map ((pOvToFull i.1).comp (chartToPOv i.2)) =
      (Phi j).map ((pOvToFull j.1).comp (chartToPOv j.2)) * fullTrMat T₁ i j := by
    have hP' := congr_arg (Matrix.map · (pOvToFull i.1)) (hstepP i.1 i.2 j.2)
    have hC' := congr_arg (Matrix.map · (cOvToFull j.2)) (hstepC i.1 j.1 j.2)
    simp only [map_mat_mul, Matrix.map_map] at hP' hC'
    change _ * (Phi i).map ((pOvToFull i.1).comp (chartToPOv i.2)) =
      (Phi (i.1, j.2)).map ((pOvToFull i.1).comp (chartToPOv j.2)) * _ at hP'
    change _ * (Phi (i.1, j.2)).map ((cOvToFull j.2).comp (chartToCOv i.1)) =
      (Phi j).map ((cOvToFull j.2).comp (chartToCOv j.1)) * _ at hC'
    rw [← hchart_full i.1 j.2, ← hchart_full j.1 j.2] at hC'
    simp only [fullTrMat, mul_assoc, hP']
    simp only [← mul_assoc, hC']
  refine cocycleIsoOfMatrices (mkYCocycle T₁) (mkYCocycle T₂)
    (fun i => (Phi i).map (chartEquiv i).toRingHom)
    (fun i => (Psi i).map (chartEquiv i).toRingHom)
    (fun i => by simp only [← map_mat_mul, (hinv i).1, (hinv i).2, map_mat_one, and_self])
    (fun i j => ?_)
  rcases i with ⟨a1, b1⟩; rcases j with ⟨a2, b2⟩
  dsimp only [mkYCocycle]
  by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2
  · subst h1; subst h2
    simp only [↓reduceDIte, one_mul, mul_one]
  · subst h1
    simp only [↓reduceDIte, h2]
    have heq := chartW_inf_pOv (i := (a1, b1)) (j := (a1, b2)) rfl h2
    have hL : ((Phi (a1, b1)).map (chartEquiv (a1, b1)).toRingHom).map (resYHom inf_le_left) =
        ((Phi (a1, b1)).map (chartToPOv b1)).map
          ((resYHom heq.le).comp (pOvEquiv a1).toRingHom) := by
      refine Matrix.ext fun r s => ?_
      change resY _ (chartEquiv (a1, b1) _) = resY _ (pOvEquiv a1 (chartToPOv b1 _))
      rw [← resY_chart_pOv a1 b1 (h := pOvW_le a1 b1), resY_comp]
    have hR : ((Phi (a1, b2)).map (chartEquiv (a1, b2)).toRingHom).map (resYHom inf_le_right) =
        ((Phi (a1, b2)).map (chartToPOv b2)).map
          ((resYHom heq.le).comp (pOvEquiv a1).toRingHom) := by
      refine Matrix.ext fun r s => ?_
      change resY _ (chartEquiv (a1, b2) _) = resY _ (pOvEquiv a1 (chartToPOv b2 _))
      rw [← resY_chart_pOv a1 b2 (h := pOvW_le a1 b2), resY_comp]
    rw [hL, hR, ← map_mat_mul, ← map_mat_mul, hstepP]
  · subst h2
    simp only [↓reduceDIte, h1]
    have heq := chartW_inf_cOv (i := (a1, b1)) (j := (a2, b1)) h1 rfl
    have hL : ((Phi (a1, b1)).map (chartEquiv (a1, b1)).toRingHom).map (resYHom inf_le_left) =
        ((Phi (a1, b1)).map (chartToCOv a1)).map
          ((resYHom heq.le).comp (cOvEquiv b1).toRingHom) := by
      refine Matrix.ext fun r s => ?_
      change resY _ (chartEquiv (a1, b1) _) = resY _ (cOvEquiv b1 (chartToCOv a1 _))
      rw [← resY_chart_cOv a1 b1 (h := cOvW_le a1 b1), resY_comp]
    have hR : ((Phi (a2, b1)).map (chartEquiv (a2, b1)).toRingHom).map (resYHom inf_le_right) =
        ((Phi (a2, b1)).map (chartToCOv a2)).map
          ((resYHom heq.le).comp (cOvEquiv b1).toRingHom) := by
      refine Matrix.ext fun r s => ?_
      change resY _ (chartEquiv (a2, b1) _) = resY _ (cOvEquiv b1 (chartToCOv a2 _))
      rw [← resY_chart_cOv a2 b1 (h := cOvW_le a2 b1), resY_comp]
    rw [hL, hR, ← map_mat_mul, ← map_mat_mul, hstepC]
  · simp only [↓reduceDIte, h1, h2]
    have heq := chartW_inf_full (i := (a1, b1)) (j := (a2, b2)) h1 h2
    have hL : ((Phi (a1, b1)).map (chartEquiv (a1, b1)).toRingHom).map (resYHom inf_le_left) =
        ((Phi (a1, b1)).map ((pOvToFull a1).comp (chartToPOv b1))).map
          ((resYHom heq.le).comp fullOvEquiv.toRingHom) := by
      refine Matrix.ext fun r s => ?_
      change resY _ (chartEquiv (a1, b1) _) = resY _ (fullOvEquiv (pOvToFull a1 (chartToPOv b1 _)))
      rw [← resY_pOv_full a1 (h := fullOvW_le_pOv a1),
        ← resY_chart_pOv a1 b1 (h := pOvW_le a1 b1), resY_comp, resY_comp]
    have hR : ((Phi (a2, b2)).map (chartEquiv (a2, b2)).toRingHom).map (resYHom inf_le_right) =
        ((Phi (a2, b2)).map ((pOvToFull a2).comp (chartToPOv b2))).map
          ((resYHom heq.le).comp fullOvEquiv.toRingHom) := by
      refine Matrix.ext fun r s => ?_
      change resY _ (chartEquiv (a2, b2) _) = resY _ (fullOvEquiv (pOvToFull a2 (chartToPOv b2 _)))
      rw [← resY_pOv_full a2 (h := fullOvW_le_pOv a2),
        ← resY_chart_pOv a2 b2 (h := pOvW_le a2 b2), resY_comp, resY_comp]
    rw [hL, hR, ← map_mat_mul, ← map_mat_mul, hfull (a1, b1) (a2, b2)]

def yTransSum {n₁ n₂ : ℕ} (T₁ : YTransData n₁) (T₂ : YTransData n₂) : YTransData (n₁ + n₂) where
  tP a := blockDiagMat (T₁.tP a) (T₂.tP a)
  tPInv a := blockDiagMat (T₁.tPInv a) (T₂.tPInv a)
  tC := blockDiagMat T₁.tC T₂.tC
  tCInv := blockDiagMat T₁.tCInv T₂.tCInv
  hP a := by
    simp only [blockDiagMat_mul, (T₁.hP a).1, (T₁.hP a).2, (T₂.hP a).1, (T₂.hP a).2,
      blockDiagMat_one, and_self]
  hC := by
    simp only [blockDiagMat_mul, T₁.hC.1, T₁.hC.2, T₂.hC.1, T₂.hC.2, blockDiagMat_one, and_self]
  hcomm := by
    simp only [blockDiagMat_map, blockDiagMat_mul, T₁.hcomm, T₂.hcomm]

def yCocycleSumIso {n₁ n₂ : ℕ} (T₁ : YTransData n₁) (T₂ : YTransData n₂) :
    cocycleModule (cocycleSum (mkYCocycle T₁) (mkYCocycle T₂)) ≅
      cocycleModule (mkYCocycle (yTransSum T₁ T₂)) := by
  have htr (i j : Bool × Bool) :
      (mkYCocycle (yTransSum T₁ T₂)).tr i j =
        (cocycleSum (mkYCocycle T₁) (mkYCocycle T₂)).tr i j := by
    have hsp (a b₁ b₂ : Bool) : stepPMat (yTransSum T₁ T₂) a b₁ b₂ =
        blockDiagMat (stepPMat T₁ a b₁ b₂) (stepPMat T₂ a b₁ b₂) := by
      cases b₁ <;> cases b₂ <;> simp [stepPMat, yTransSum, blockDiagMat_one]
    have hsc (a₁ a₂ : Bool) : stepCMat (yTransSum T₁ T₂) a₁ a₂ =
        blockDiagMat (stepCMat T₁ a₁ a₂) (stepCMat T₂ a₁ a₂) := by
      cases a₁ <;> cases a₂ <;> simp [stepCMat, yTransSum, blockDiagMat_one]
    have hft : fullTrMat (yTransSum T₁ T₂) i j =
        blockDiagMat (fullTrMat T₁ i j) (fullTrMat T₂ i j) := by
      simp only [fullTrMat, hsp, hsc, blockDiagMat_map, blockDiagMat_mul]
    refine Matrix.ext fun r s => ?_
    by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
      simp only [mkYCocycle, cocycleSum, h1, h2, ↓reduceDIte, hsp, hsc, hft,
        blockDiagMat, Matrix.of_apply, Matrix.map_apply, Matrix.one_apply] <;>
      (try split_ifs) <;>
      (first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega) | exact RingHom.map_zero _)
  exact cocycleIsoOfMatrices _ _ (fun _ => 1) (fun _ => 1)
    (fun _ => ⟨mul_one 1, mul_one 1⟩)
    (fun i j => by rw [map_mat_one, map_mat_one, mul_one, one_mul, htr])

def transData5 (beta : H[X]) : YTransData 5 where
  tP a := transP5 a alphaPoly beta
  tPInv a := transP5Inv a alphaPoly beta
  tC := transC5
  tCInv := transC5Inv
  hP a := ⟨transP5_mul_inv a alphaPoly beta, transP5Inv_mul a alphaPoly beta⟩
  hC := ⟨transC5_mul_inv, transC5Inv_mul⟩
  hcomm := trans5_comm alphaPoly beta

def transDataF : YTransData 2 where
  tP _ := transP2
  tPInv _ := transP2Inv
  tC := transC2
  tCInv := transC2Inv
  hP _ := ⟨transP2_mul_inv, transP2Inv_mul⟩
  hC := ⟨transC2_mul_inv, transC2Inv_mul⟩
  hcomm := trans2_comm

def bundleE : schemeY.Modules := cocycleModule (mkYCocycle (transData5 betaE))
def bundleF : schemeY.Modules := cocycleModule (mkYCocycle transDataF)
def bundleG : schemeY.Modules := cocycleModule (mkYCocycle (transData5 1))

lemma bundleEF_iso_GF : Nonempty (bundleE ⊞ bundleF ≅ bundleG ⊞ bundleF) := by
  obtain ⟨Phi, Psi, hinv, hC, hP⟩ := exists_7x7_isomorphism
  have hmid : cocycleModule (mkYCocycle (yTransSum (transData5 betaE) transDataF)) ≅
      cocycleModule (mkYCocycle (yTransSum (transData5 1) transDataF)) :=
    yCocycleIso _ _ Phi Psi hinv hC hP
  exact ⟨(cocycleBiprodIso _ _).trans
    ((yCocycleSumIso _ _).trans (hmid.trans
      ((yCocycleSumIso _ _).symm.trans (cocycleBiprodIso _ _).symm)))⟩

lemma pull_intertwine_C (M : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg)
    {D₁ D₂ : YTransData 5} (ψ : cocycleModule (mkYCocycle D₁) ⟶ cocycleModule (mkYCocycle D₂))
    (hM : ∀ i, matrixOfHom (mkYCocycle D₁) (mkYCocycle D₂) ψ i =
      (M i).map (chartEquiv i).toRingHom) (b : Bool) :
    D₂.tC * (M (false, b)).map (chartToCOv false) =
    (M (true, b)).map (chartToCOv true) * D₁.tC := by
  have hint := congr_arg
    (Matrix.map · ((cOvEquiv b).symm.toRingHom.comp
      (resYHom (le_inf (cOvW_le false b) (cOvW_le true b)))))
    (matrixOfHom_intertwine (mkYCocycle D₁) (mkYCocycle D₂) ψ (false, b) (true, b))
  rw [hM (false, b), hM (true, b)] at hint
  have htr (D : YTransData 5) :
      ((mkYCocycle D).tr (false, b) (true, b)).map
        ((cOvEquiv b).symm.toRingHom.comp
          (resYHom (le_inf (cOvW_le false b) (cOvW_le true b)))) = D.tC := by
    refine Matrix.ext fun r s => ?_
    simp only [mkYCocycle, Bool.false_eq_true, ↓reduceDIte, stepCMat, ↓reduceIte,
      Matrix.map_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
    change (cOvEquiv b).symm (resY _ (resY _ (cOvEquiv b (D.tC r s)))) = D.tC r s
    rw [resY_comp, resY_id, RingEquiv.symm_apply_apply]
  have hch (a : Bool) (hle : chartW (false, b) ⊓ chartW (true, b) ≤ chartW (a, b)) :
      (((M (a, b)).map (chartEquiv (a, b)).toRingHom).map (resY hle)).map
        ((cOvEquiv b).symm.toRingHom.comp
          (resYHom (le_inf (cOvW_le false b) (cOvW_le true b)))) =
      (M (a, b)).map (chartToCOv a) := by
    refine Matrix.ext fun r s => ?_
    change (cOvEquiv b).symm (resY _ (resY _ (chartEquiv (a, b) (M (a, b) r s)))) = _
    rw [resY_comp, resY_chart_cOv a b (h := cOvW_le a b), RingEquiv.symm_apply_apply]; rfl
  rw [map_mat_mul, map_mat_mul, htr, htr, hch, hch] at hint
  exact hint

lemma pull_intertwine_P (M : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg)
    {D₁ D₂ : YTransData 5} (ψ : cocycleModule (mkYCocycle D₁) ⟶ cocycleModule (mkYCocycle D₂))
    (hM : ∀ i, matrixOfHom (mkYCocycle D₁) (mkYCocycle D₂) ψ i =
      (M i).map (chartEquiv i).toRingHom) (a : Bool) :
    D₂.tP a * (M (a, false)).map (chartToPOv false) =
    (M (a, true)).map (chartToPOv true) * D₁.tP a := by
  have hint := congr_arg
    (Matrix.map · ((pOvEquiv a).symm.toRingHom.comp
      (resYHom (le_inf (pOvW_le a false) (pOvW_le a true)))))
    (matrixOfHom_intertwine (mkYCocycle D₁) (mkYCocycle D₂) ψ (a, false) (a, true))
  rw [hM (a, false), hM (a, true)] at hint
  have htr (D : YTransData 5) :
      ((mkYCocycle D).tr (a, false) (a, true)).map
        ((pOvEquiv a).symm.toRingHom.comp
          (resYHom (le_inf (pOvW_le a false) (pOvW_le a true)))) = D.tP a := by
    refine Matrix.ext fun r s => ?_
    simp only [mkYCocycle, Bool.false_eq_true, ↓reduceDIte, stepPMat, ↓reduceIte,
      Matrix.map_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
    change (pOvEquiv a).symm (resY _ (resY _ (pOvEquiv a (D.tP a r s)))) = D.tP a r s
    rw [resY_comp, resY_id, RingEquiv.symm_apply_apply]
  have hch (b : Bool) (hle : chartW (a, false) ⊓ chartW (a, true) ≤ chartW (a, b)) :
      (((M (a, b)).map (chartEquiv (a, b)).toRingHom).map (resY hle)).map
        ((pOvEquiv a).symm.toRingHom.comp
          (resYHom (le_inf (pOvW_le a false) (pOvW_le a true)))) =
      (M (a, b)).map (chartToPOv b) := by
    refine Matrix.ext fun r s => ?_
    change (pOvEquiv a).symm (resY _ (resY _ (chartEquiv (a, b) (M (a, b) r s)))) = _
    rw [resY_comp, resY_chart_pOv a b (h := pOvW_le a b), RingEquiv.symm_apply_apply]; rfl
  rw [map_mat_mul, map_mat_mul, htr, htr, hch, hch] at hint
  exact hint

lemma cocycleIso_to_chart_inv {D₁ D₂ : YTransData 5}
    (iso : cocycleModule (mkYCocycle D₁) ≅ cocycleModule (mkYCocycle D₂)) (i : Bool × Bool) :
    ((matrixOfHom (mkYCocycle D₁) (mkYCocycle D₂) iso.hom i).map (chartEquiv i).symm.toRingHom) *
    ((matrixOfHom (mkYCocycle D₂) (mkYCocycle D₁) iso.inv i).map (chartEquiv i).symm.toRingHom) = 1 ∧
    ((matrixOfHom (mkYCocycle D₂) (mkYCocycle D₁) iso.inv i).map (chartEquiv i).symm.toRingHom) *
    ((matrixOfHom (mkYCocycle D₁) (mkYCocycle D₂) iso.hom i).map (chartEquiv i).symm.toRingHom) = 1 := by
  have h1 := (matrixOfHom_comp _ _ _ iso.inv iso.hom i).symm.trans
    ((congr_fun (congr_arg (matrixOfHom _ _) iso.inv_hom_id) i).trans (matrixOfHom_id _ i))
  have h2 := (matrixOfHom_comp _ _ _ iso.hom iso.inv i).symm.trans
    ((congr_fun (congr_arg (matrixOfHom _ _) iso.hom_inv_id) i).trans (matrixOfHom_id _ i))
  refine ⟨?_, ?_⟩
  · simpa only [map_mat_mul, map_mat_one] using
      congr_arg (Matrix.map · (chartEquiv i).symm.toRingHom) h1
  · simpa only [map_mat_mul, map_mat_one] using
      congr_arg (Matrix.map · (chartEquiv i).symm.toRingHom) h2

lemma bundleE_not_iso_G : ¬ Nonempty (bundleE ≅ bundleG) := by
  rintro ⟨iso⟩
  let CE := mkYCocycle (transData5 betaE)
  let CG := mkYCocycle (transData5 1)
  let Phi : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg :=
    fun i => (matrixOfHom CE CG iso.hom i).map (chartEquiv i).symm.toRingHom
  let Psi : Bool × Bool → Matrix (Fin 5) (Fin 5) ChartAlg :=
    fun i => (matrixOfHom CG CE iso.inv i).map (chartEquiv i).symm.toRingHom
  have hPhi (i : Bool × Bool) :
      matrixOfHom CE CG iso.hom i = (Phi i).map (chartEquiv i).toRingHom :=
    Matrix.ext fun _ _ => ((chartEquiv i).apply_symm_apply _).symm
  have hPsi (i : Bool × Bool) :
      matrixOfHom CG CE iso.inv i = (Psi i).map (chartEquiv i).toRingHom :=
    Matrix.ext fun _ _ => ((chartEquiv i).apply_symm_apply _).symm
  exact no_5x5_isomorphism Phi Psi
    (@cocycleIso_to_chart_inv (transData5 betaE) (transData5 1) iso)
    (@pull_intertwine_C Phi (transData5 betaE) (transData5 1) iso.hom hPhi)
    (@pull_intertwine_C Psi (transData5 1) (transData5 betaE) iso.inv hPsi)
    (@pull_intertwine_P Phi (transData5 betaE) (transData5 1) iso.hom hPhi)
    (@pull_intertwine_P Psi (transData5 1) (transData5 betaE) iso.inv hPsi)

end Mo378769Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378769.main) := by
  intro hmain
  exact Mo378769Proof.bundleE_not_iso_G
    (hmain ℝ Mo378769Proof.surfaceX Mo378769Proof.fX
      Mo378769Proof.surfaceX_isProper Mo378769Proof.surfaceX_isIntegral
      Mo378769Proof.bundleE Mo378769Proof.bundleF Mo378769Proof.bundleG
      (Mo378769Proof.cocycleModule_isVectorBundle _)
      (Mo378769Proof.cocycleModule_isVectorBundle _)
      (Mo378769Proof.cocycleModule_isVectorBundle _)
      Mo378769Proof.bundleEF_iso_GF)
