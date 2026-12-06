import OMAStatements.S_mo_324627

namespace OMA.S_mo_324627.Aux
open MvPolynomial

noncomputable def Qf : Forms := X 0 * X 2 - X 1 ^ 2
noncomputable def Kf : Forms := X 3 ^ 3 - X 0 ^ 3 + X 1 * X 2 ^ 2
noncomputable def Ff : Forms := X 4 ^ 4 + X 4 * Kf + Qf ^ 2

lemma Ff_homog : Ff.IsHomogeneous 4 := by
  unfold Ff Kf Qf
  have hX : ∀ i : Fin 5, (X i : Forms).IsHomogeneous 1 := fun i => isHomogeneous_X ℂ i
  have h3 : (X 3 ^ 3 - X 0 ^ 3 + X 1 * X 2 ^ 2 : Forms).IsHomogeneous 3 :=
    IsHomogeneous.add (IsHomogeneous.sub ((hX 3).pow 3) ((hX 0).pow 3)) ((hX 1).mul ((hX 2).pow 2))
  have h2 : (X 0 * X 2 - X 1 ^ 2 : Forms).IsHomogeneous 2 :=
    IsHomogeneous.sub ((hX 0).mul (hX 2)) ((hX 1).pow 2)
  exact IsHomogeneous.add (IsHomogeneous.add ((hX 4).pow 4) ((hX 4).mul h3)) (h2.pow 2)

lemma pd0 (x : Coordinates) : eval x (pderiv 0 Ff) =
    x 4 * (- (3 * x 0 ^ 2)) + 2 * (x 0 * x 2 - x 1 ^ 2) * x 2 := by
  simp [Ff, Kf, Qf, pderiv_X]; ring
lemma pd1 (x : Coordinates) : eval x (pderiv 1 Ff) =
    x 4 * x 2 ^ 2 + 2 * (x 0 * x 2 - x 1 ^ 2) * (-(2 * x 1)) := by
  simp [Ff, Kf, Qf, pderiv_X]; ring
lemma pd2 (x : Coordinates) : eval x (pderiv 2 Ff) =
    x 4 * (2 * x 1 * x 2) + 2 * (x 0 * x 2 - x 1 ^ 2) * x 0 := by
  simp [Ff, Kf, Qf, pderiv_X]; ring
lemma pd3 (x : Coordinates) : eval x (pderiv 3 Ff) = x 4 * (3 * x 3 ^ 2) := by
  simp [Ff, Kf, Qf, pderiv_X]
lemma pd4 (x : Coordinates) : eval x (pderiv 4 Ff) =
    4 * x 4 ^ 3 + (x 3 ^ 3 - x 0 ^ 3 + x 1 * x 2 ^ 2) := by
  simp [Ff, Kf, Qf, pderiv_X]

lemma evF (x : Coordinates) : eval x Ff = x 4 ^ 4 + x 4 * (x 3 ^ 3 - x 0 ^ 3 + x 1 * x 2 ^ 2)
    + (x 0 * x 2 - x 1 ^ 2) ^ 2 := by simp [Ff, Kf, Qf]

lemma alg_core (a b c d w : ℂ)
    (hE : w ^ 4 + w * (d ^ 3 - a ^ 3 + b * c ^ 2) + (a * c - b ^ 2) ^ 2 = 0)
    (h4 : 4 * w ^ 3 + (d ^ 3 - a ^ 3 + b * c ^ 2) = 0)
    (h0 : w * (- (3 * a ^ 2)) + 2 * (a * c - b ^ 2) * c = 0)
    (h1 : w * c ^ 2 + 2 * (a * c - b ^ 2) * (-(2 * b)) = 0)
    (h2 : w * (2 * b * c) + 2 * (a * c - b ^ 2) * a = 0) : w = 0 := by
  by_contra hw
  have hw4 : w ^ 4 ≠ 0 := pow_ne_zero 4 hw
  have hQ2 : (a * c - b ^ 2) ^ 2 = 3 * w ^ 4 := by linear_combination hE - w * h4
  have hb' : w * b * c = - (a * c - b ^ 2) * a := by linear_combination h2 / 2
  have hc' : w * c ^ 2 = 4 * b * (a * c - b ^ 2) := by linear_combination h1
  have ha' : 3 * w * a ^ 2 = 2 * (a * c - b ^ 2) * c := by linear_combination -h0
  have key : w * (c * (a * c + 4 * b ^ 2)) = 0 := by
    linear_combination a * hc' + 4 * b * hb'
  rcases mul_eq_zero.mp key with h | h
  · exact hw h
  rcases mul_eq_zero.mp h with hc | hac
  · subst hc
    have ha2 : w * a ^ 2 = 0 := by linear_combination ha' / 3
    have ha : a = 0 := by
      rcases mul_eq_zero.mp ha2 with h | h
      · exact absurd h hw
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    subst ha
    have : b ^ 3 = 0 := by linear_combination hc' / 4
    have hb : b = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this
    subst hb
    apply hw4; linear_combination -hQ2 / 3
  · have hQb : a * c - b ^ 2 = -5 * b ^ 2 := by linear_combination hac
    have hb0 : b ≠ 0 := by
      intro hb; subst hb; apply hw4; linear_combination -hQ2 / 3 + (a * c) * hQb / 3
    have e1 : w * c = 5 * b * a := by
      have : b * (w * c - 5 * b * a) = 0 := by linear_combination hb' - a * hQb
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb0
      · linear_combination h
    have e2 : 5 * a ^ 2 = -4 * w * b := by
      have : b * (5 * a ^ 2 + 4 * w * b) = 0 := by linear_combination w * hac - a * e1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb0
      · linear_combination h
    have e3 : 6 * w ^ 3 = 125 * b ^ 2 * a := by
      have : b * (6 * w ^ 3 - 125 * b ^ 2 * a) = 0 := by
        linear_combination (-(5:ℂ)/2) * (w * ha' + 2 * (a * c - b ^ 2) * e1 + 10 * b * a * hQb
          - (3 * w ^ 2 / 5) * e2)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb0
      · linear_combination h
    have e4 : 36 * w ^ 5 + 12500 * b ^ 5 = 0 := by
      have : w * (36 * w ^ 5 + 12500 * b ^ 5) = 0 := by
        linear_combination (6 * w ^ 3 + 125 * b ^ 2 * a) * e3 + 3125 * b ^ 4 * e2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hw
      · exact h
    have e5 : 25 * b ^ 4 = 3 * w ^ 4 := by linear_combination hQ2 - (a * c - 6 * b ^ 2) * hQb
    have e6 : 9 * w + 375 * b = 0 := by
      have : w ^ 4 * (9 * w + 375 * b) = 0 := by linear_combination e4 / 4 - 125 * b * e5
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hw4
      · exact h
    have hb2 : b = -3 * w / 125 := by linear_combination e6 / 375
    rw [hb2] at e5
    apply hw4
    linear_combination e5 / (2025 / 244140625 - 3)

def Scur : Set Coordinates :=
  {x | x 4 = 0 ∧ x 0 * x 2 = x 1 ^ 2 ∧ x 3 ^ 3 = x 0 ^ 3 - x 1 * x 2 ^ 2}

lemma sing_eq : singularCone Ff = Scur := by
  ext x
  simp only [singularCone, Scur, Set.mem_ofPred_eq, evF]
  constructor
  · rintro ⟨hE, hD⟩
    have h0 := hD 0; have h1 := hD 1; have h2 := hD 2; have h4 := hD 4
    rw [pd0] at h0; rw [pd1] at h1; rw [pd2] at h2; rw [pd4] at h4
    have hw : x 4 = 0 := alg_core (x 0) (x 1) (x 2) (x 3) (x 4) hE
      (by linear_combination h4) (by linear_combination h0) (by linear_combination h1)
      (by linear_combination h2)
    rw [hw] at hE h4
    refine ⟨hw, ?_, ?_⟩
    · have : (x 0 * x 2 - x 1 ^ 2) ^ 2 = 0 := by linear_combination hE
      linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · linear_combination h4
  · rintro ⟨hw, hq, hk⟩
    refine ⟨by rw [hw]; linear_combination (x 0 * x 2 - x 1 ^ 2 + 0) * hq, fun i => ?_⟩
    have : x 0 * x 2 - x 1 ^ 2 = 0 := by linear_combination hq
    fin_cases i
    · simp only [Fin.zero_eta, pd0, hw, this]; ring
    · simp only [Fin.mk_one, pd1, hw, this]; ring
    · show eval x (pderiv 2 Ff) = 0
      rw [pd2, hw, this]; ring
    · show eval x (pderiv 3 Ff) = 0
      rw [pd3, hw]; ring
    · show eval x (pderiv 4 Ff) = 0
      rw [pd4, hw]; linear_combination hk


def Ugen (q k : Fin 5 → ℂ) : Matrix (Fin 5) (Fin 3) ℂ :=
  Matrix.of fun i c => ![q i, k i, if i = 4 then 1 else 0] c
def Mm : Matrix (Fin 3) (Fin 3) ℂ := !![2, 0, 0; 0, 0, 1; 0, 1, 0]
def qv (x : Coordinates) : Fin 5 → ℂ := ![x 2, -2 * x 1, x 0, 0, 0]
def kv (x : Coordinates) : Fin 5 → ℂ := ![-3 * x 0 ^ 2, x 2 ^ 2, 2 * x 1 * x 2, 3 * x 3 ^ 2, 0]

lemma entry (q k : Fin 5 → ℂ) (a b : Fin 5) :
    (Ugen q k * Mm * (Ugen q k).transpose) a b =
      2 * q a * q b + k a * (if b = 4 then 1 else 0) + (if a = 4 then 1 else 0) * k b := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, Ugen, Mm]; ring

@[simp] lemma pdn2 (i : Fin 5) : pderiv i (2 : Forms) = 0 := by
  rw [← map_ofNat C 2]; exact pderiv_C
@[simp] lemma pdn3 (i : Fin 5) : pderiv i (3 : Forms) = 0 := by
  rw [← map_ofNat C 3]; exact pderiv_C
@[simp] lemma pdn4 (i : Fin 5) : pderiv i (4 : Forms) = 0 := by
  rw [← map_ofNat C 4]; exact pderiv_C

lemma pdF0 : pderiv 0 Ff = (X 4 * (-(3 * X 0 ^ 2)) + 2 * (X 0 * X 2 - X 1 ^ 2) * X 2 : Forms) := by
  simp [Ff, Kf, Qf, pderiv_X]
  try ring

lemma hcol0 (x : Coordinates) (hw : x 4 = 0) (hq : x 0 * x 2 - x 1 ^ 2 = 0) (i : Fin 5) :
    hessianAt Ff x i 0 = (Ugen (qv x) (kv x) * Mm * (Ugen (qv x) (kv x)).transpose) i 0 := by
  rw [entry]
  simp only [hessianAt, Matrix.of_apply, pdF0]
  fin_cases i <;> simp [pderiv_X, qv, kv, hw] <;>
    first | ring1 | linear_combination 2 * hq | linear_combination -2 * hq | linear_combination 4 * hq | linear_combination -4 * hq

lemma pdF1 : pderiv 1 Ff = (X 4 * X 2 ^ 2 + 2 * (X 0 * X 2 - X 1 ^ 2) * (-(2 * X 1)) : Forms) := by
  simp [Ff, Kf, Qf, pderiv_X]
  try ring

lemma hcol1 (x : Coordinates) (hw : x 4 = 0) (hq : x 0 * x 2 - x 1 ^ 2 = 0) (i : Fin 5) :
    hessianAt Ff x i 1 = (Ugen (qv x) (kv x) * Mm * (Ugen (qv x) (kv x)).transpose) i 1 := by
  rw [entry]
  simp only [hessianAt, Matrix.of_apply, pdF1]
  fin_cases i <;> simp [pderiv_X, qv, kv, hw] <;>
    first | ring1 | linear_combination 2 * hq | linear_combination -2 * hq | linear_combination 4 * hq | linear_combination -4 * hq

lemma pdF2 : pderiv 2 Ff = (X 4 * (2 * X 1 * X 2) + 2 * (X 0 * X 2 - X 1 ^ 2) * X 0 : Forms) := by
  simp [Ff, Kf, Qf, pderiv_X]
  try ring

lemma hcol2 (x : Coordinates) (hw : x 4 = 0) (hq : x 0 * x 2 - x 1 ^ 2 = 0) (i : Fin 5) :
    hessianAt Ff x i 2 = (Ugen (qv x) (kv x) * Mm * (Ugen (qv x) (kv x)).transpose) i 2 := by
  rw [entry]
  simp only [hessianAt, Matrix.of_apply, pdF2]
  fin_cases i <;> simp [pderiv_X, qv, kv, hw] <;>
    first | ring1 | linear_combination 2 * hq | linear_combination -2 * hq | linear_combination 4 * hq | linear_combination -4 * hq

lemma pdF3 : pderiv 3 Ff = (X 4 * (3 * X 3 ^ 2) : Forms) := by
  simp [Ff, Kf, Qf, pderiv_X]
  try ring

lemma hcol3 (x : Coordinates) (hw : x 4 = 0) (hq : x 0 * x 2 - x 1 ^ 2 = 0) (i : Fin 5) :
    hessianAt Ff x i 3 = (Ugen (qv x) (kv x) * Mm * (Ugen (qv x) (kv x)).transpose) i 3 := by
  rw [entry]
  simp only [hessianAt, Matrix.of_apply, pdF3]
  fin_cases i <;> simp [pderiv_X, qv, kv, hw] <;>
    first | ring1 | linear_combination 2 * hq | linear_combination -2 * hq | linear_combination 4 * hq | linear_combination -4 * hq

lemma pdF4 : pderiv 4 Ff = (4 * X 4 ^ 3 + (X 3 ^ 3 - X 0 ^ 3 + X 1 * X 2 ^ 2) : Forms) := by
  simp [Ff, Kf, Qf, pderiv_X]
  try ring

lemma hcol4 (x : Coordinates) (hw : x 4 = 0) (hq : x 0 * x 2 - x 1 ^ 2 = 0) (i : Fin 5) :
    hessianAt Ff x i 4 = (Ugen (qv x) (kv x) * Mm * (Ugen (qv x) (kv x)).transpose) i 4 := by
  rw [entry]
  simp only [hessianAt, Matrix.of_apply, pdF4]
  fin_cases i <;> simp [pderiv_X, qv, kv, hw] <;>
    first | ring1 | linear_combination 2 * hq | linear_combination -2 * hq | linear_combination 4 * hq | linear_combination -4 * hq

lemma hess_eq (x : Coordinates) (hw : x 4 = 0) (hq : x 0 * x 2 - x 1 ^ 2 = 0) :
    hessianAt Ff x = Ugen (qv x) (kv x) * Mm * (Ugen (qv x) (kv x)).transpose := by
  ext i j
  fin_cases j
  · exact hcol0 x hw hq i
  · exact hcol1 x hw hq i
  · exact hcol2 x hw hq i
  · exact hcol3 x hw hq i
  · exact hcol4 x hw hq i

lemma det_sub (q k : Fin 5 → ℂ) (i j : Fin 5) (hq4 : q 4 = 0) (hk4 : k 4 = 0)
    (hi : i ≠ 4) (hj : j ≠ 4) :
    ((Ugen q k * Mm * (Ugen q k).transpose).submatrix ![i, j, 4] ![i, j, 4]).det
      = -2 * (q i * k j - q j * k i) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, entry]
  simp [hi, hj, hq4, hk4]
  ring

lemma rank_ge (q k : Fin 5 → ℂ) (i j : Fin 5) (hq4 : q 4 = 0) (hk4 : k 4 = 0)
    (hi : i ≠ 4) (hj : j ≠ 4) (h : q i * k j - q j * k i ≠ 0) :
    3 ≤ (Ugen q k * Mm * (Ugen q k).transpose).rank := by
  have hd := det_sub q k i j hq4 hk4 hi hj
  have h3 : ((Ugen q k * Mm * (Ugen q k).transpose).submatrix ![i, j, 4] ![i, j, 4]).rank = 3 := by
    rw [Matrix.rank_of_det_ne_zero]
    · simp
    · rw [hd]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h)
  have := Matrix.rank_submatrix_le (Ugen q k * Mm * (Ugen q k).transpose) ![i, j, 4] ![i, j, 4]
  omega

lemma rank_le (q k : Fin 5 → ℂ) : (Ugen q k * Mm * (Ugen q k).transpose).rank ≤ 3 := by
  rw [Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

lemma vec_zero (x : Coordinates) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0)
    (h4 : x 4 = 0) : x = 0 := by
  funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

lemma hess_rank (x : Coordinates) (hx : x ∈ Scur) (h0 : x ≠ 0) : (hessianAt Ff x).rank = 3 := by
  obtain ⟨hw, hq, hk⟩ := hx
  rw [hess_eq x hw (by linear_combination hq)]
  refine le_antisymm (rank_le _ _) ?_
  have r := rank_ge (qv x) (kv x)
  simp only [qv, kv] at r
  have p2 : ∀ y : ℂ, y ^ 2 = 0 → y = 0 := fun y h => pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  have p3 : ∀ y : ℂ, y ^ 3 = 0 → y = 0 := fun y h => pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h
  by_cases h3 : x 3 = 0
  · by_cases hA : x 2 * x 2 ^ 2 - (-2 * x 1) * (-3 * x 0 ^ 2) = 0
    · by_cases hB : (-2 * x 1) * (2 * x 1 * x 2) - x 0 * x 2 ^ 2 = 0
      · exfalso; apply h0
        have hB' : x 2 * (x 0 * x 2) = 0 := by linear_combination -hB / 5 + 4 * x 2 * hq / 5
        rcases mul_eq_zero.mp hB' with h2 | h02
        · have h1 : x 1 = 0 := p2 _ (by rw [← hq, h2]; ring)
          have h0' : x 0 = 0 := p3 _ (by rw [h1, h2, h3] at hk; linear_combination -hk)
          exact vec_zero x h0' h1 h2 h3 hw
        · have h1 : x 1 = 0 := p2 _ (by rw [← hq, h02])
          have h2 : x 2 = 0 := p3 _ (by rw [h1] at hA; linear_combination hA)
          have h0' : x 0 = 0 := p3 _ (by rw [h1, h2, h3] at hk; linear_combination -hk)
          exact vec_zero x h0' h1 h2 h3 hw
      · exact r 1 2 (by simp) (by simp) (by decide) (by decide) (by simpa using hB)
    · exact r 0 1 (by simp) (by simp) (by decide) (by decide) (by simpa using hA)
  · have h33 : 3 * x 3 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)
    by_cases h2 : x 2 = 0
    · by_cases h0' : x 0 = 0
      · exfalso
        have h1 : x 1 = 0 := p2 _ (by rw [← hq, h2]; ring)
        exact h3 (p3 _ (by rw [h0', h1, h2] at hk; linear_combination hk))
      · exact r 2 3 (by simp) (by simp) (by decide) (by decide)
          (by simpa using mul_ne_zero h0' h33)
    · exact r 0 3 (by simp) (by simp) (by decide) (by decide)
        (by simpa using mul_ne_zero h2 h33)

open Polynomial in
lemma natDeg_aeval_le (v : Fin 5 → Polynomial (Polynomial ℂ)) (hv : ∀ i, (v i).natDegree ≤ 1)
    (P : Forms) : (MvPolynomial.aeval v P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hc : (algebraMap ℂ (Polynomial (Polynomial ℂ)) (MvPolynomial.coeff d P)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact Polynomial.natDegree_C _
  rw [hc, zero_add]
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  unfold Finsupp.sum
  apply Finset.sum_le_sum
  intro i _
  refine (Polynomial.natDegree_pow_le).trans ?_
  have := hv i
  nlinarith

noncomputable def vsp : Fin 5 → Polynomial (Polynomial ℂ) :=
  ![0, Polynomial.X, 0, 1, Polynomial.C Polynomial.X]

lemma phiF : MvPolynomial.aeval vsp Ff =
    Polynomial.X ^ 4 + Polynomial.C (Polynomial.X ^ 4 + Polynomial.X) := by
  simp [Ff, Kf, Qf, vsp]; ring

lemma f_irred : Irreducible (Polynomial.X ^ 4 + Polynomial.C (Polynomial.X ^ 4 + Polynomial.X) :
    Polynomial (Polynomial ℂ)) := by
  set f : Polynomial (Polynomial ℂ) :=
    Polynomial.X ^ 4 + Polynomial.C (Polynomial.X ^ 4 + Polynomial.X) with hf
  have hm : f.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hd : f.natDegree = 4 := Polynomial.natDegree_X_pow_add_C
  have hP : (Ideal.span {(Polynomial.X : Polynomial ℂ)}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime Polynomial.prime_X
  have hE : f.IsEisensteinAt (Ideal.span {(Polynomial.X : Polynomial ℂ)}) := by
    apply hm.isEisensteinAt_of_mem_of_notMem hP.ne_top
    · intro n hn
      rw [hd] at hn
      rw [Ideal.mem_span_singleton]
      rcases n with _ | n
      · simp only [hf, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
        exact ⟨Polynomial.X ^ 3 + 1, by simp; ring⟩
      · simp only [hf, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_succ]
        have : n + 1 ≠ 4 := by omega
        simp [this]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [hf, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
      rintro ⟨g, hg⟩
      have := congrArg (fun p => Polynomial.coeff p 1) hg
      rw [pow_two, mul_assoc] at this
      simp [Polynomial.coeff_X_mul, Polynomial.coeff_X] at this
  exact hE.irreducible hP hm.isPrimitive (by rw [hd]; norm_num)

lemma vsp_deg (i : Fin 5) : (vsp i).natDegree ≤ 1 := by
  fin_cases i <;> simp [vsp]

lemma unit_of_deg (a b : Forms) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hsum : a.totalDegree + b.totalDegree = 4)
    (hab' : MvPolynomial.aeval vsp Ff = MvPolynomial.aeval vsp a * MvPolynomial.aeval vsp b)
    (hu : IsUnit (MvPolynomial.aeval vsp a)) : IsUnit a := by
  have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hfd : (MvPolynomial.aeval vsp Ff).natDegree = 4 := by
    rw [phiF]; exact Polynomial.natDegree_X_pow_add_C
  have hφa : MvPolynomial.aeval vsp a ≠ 0 := hu.ne_zero
  have hφb : MvPolynomial.aeval vsp b ≠ 0 := by
    intro h; rw [h, mul_zero] at hab'; rw [hab'] at hfd; simp at hfd
  rw [hab', Polynomial.natDegree_mul hφa hφb, h1, zero_add] at hfd
  have := natDeg_aeval_le vsp vsp_deg b
  have ht : a.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ht
  rw [ht] at ha0 ⊢
  have hc : MvPolynomial.coeff 0 a ≠ 0 := by intro h; apply ha0; rw [h, map_zero]
  exact (isUnit_iff_ne_zero.mpr hc).map _

lemma F_irred : Irreducible Ff := by
  have hf := f_irred
  rw [← phiF] at hf
  have hF0 : Ff ≠ 0 := by intro h; rw [h, map_zero] at hf; exact not_irreducible_zero hf
  refine ⟨fun hu => hf.not_isUnit (hu.map _), fun a b hab => ?_⟩
  have hab' := congrArg (MvPolynomial.aeval vsp) hab
  rw [map_mul] at hab'
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hF0 hab
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hF0 hab
  have hsum := MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
  rw [← hab, Ff_homog.totalDegree hF0] at hsum
  rcases hf.isUnit_or_isUnit hab' with hu | hu
  · exact Or.inl (unit_of_deg a b ha0 hb0 hsum.symm hab' hu)
  · rw [mul_comm] at hab'
    exact Or.inr (unit_of_deg b a hb0 ha0 (by omega) hab' hu)


section Prim
open MvPolynomial
abbrev R2 := MvPolynomial (Fin 2) ℂ
noncomputable def gR : R2 := X 0 ^ 6 - X 0 * X 1 ^ 5
noncomputable def mu : Polynomial R2 := Polynomial.X ^ 3 - Polynomial.C gR

lemma mu_monic : mu.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
lemma mu_natDeg : mu.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C

lemma gR_not_mem : gR ∉ (Ideal.span {(X 0 : R2)}) ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨h, hh⟩
  have := congrArg (MvPolynomial.aeval (R := ℂ) ![(Polynomial.X : Polynomial ℂ), 1]) hh
  have := congrArg (fun p => Polynomial.coeff p 1) this
  simp [gR, pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X] at this

lemma mu_irred : Irreducible mu := by
  have hP : (Ideal.span {(X 0 : R2)}).IsPrime := Ideal.isPrime_span_singleton_of_prime (X_prime)
  have hE : mu.IsEisensteinAt (Ideal.span {(X 0 : R2)}) := by
    apply mu_monic.isEisensteinAt_of_mem_of_notMem hP.ne_top
    · intro n hn
      rw [mu_natDeg] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n
      · simp only [mu, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
        exact ⟨-(X 0 ^ 5 - X 1 ^ 5), by simp [gR]; ring⟩
      all_goals simp [mu, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    · simp only [mu, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
      simpa using gR_not_mem
  exact hE.irreducible hP mu_monic.isPrimitive (by rw [mu_natDeg]; norm_num)

lemma mu_prime : Prime mu := mu_irred.prime
end Prim

section Prim2
open MvPolynomial
noncomputable def Phi : Forms →ₐ[ℂ] Polynomial R2 :=
  MvPolynomial.aeval ![Polynomial.C (X 0 ^ 2), Polynomial.C (X 0 * X 1), Polynomial.C (X 1 ^ 2),
    Polynomial.X, 0]

def pt (s t u : ℂ) : Coordinates := ![s ^ 2, s * t, t ^ 2, u, 0]

noncomputable def ev (s t u : ℂ) : Polynomial R2 →+* ℂ :=
  Polynomial.eval₂RingHom (MvPolynomial.eval ![s, t]) u

lemma ev_Phi (s t u : ℂ) (P : Forms) : ev s t u (Phi P) = eval (pt s t u) P := by
  have : (ev s t u).comp (Phi : Forms →+* Polynomial R2) = MvPolynomial.eval (pt s t u) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ev, Phi]
    · intro i; fin_cases i <;> simp [ev, Phi, pt, Polynomial.eval₂_pow]
  exact congrArg (fun f => f P) this

lemma ev_mu (s t u : ℂ) : ev s t u mu = u ^ 3 - (s ^ 6 - s * t ^ 5) := by
  simp [ev, mu, gR, Polynomial.eval₂_pow]

lemma pt_mem (s t u : ℂ) (h : u ^ 3 = s ^ 6 - s * t ^ 5) : pt s t u ∈ Scur := by
  refine ⟨by simp [pt], by simp [pt]; ring, ?_⟩
  simp [pt]; rw [h]; ring

lemma pt_surj (x : Coordinates) (hx : x ∈ Scur) :
    ∃ s t, x = pt s t (x 3) ∧ x 3 ^ 3 = s ^ 6 - s * t ^ 5 := by
  obtain ⟨hw, hq, hk⟩ := hx
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) (n := 2) (by norm_num)
  have key : ∃ t, s * t = x 1 ∧ t ^ 2 = x 2 := by
    by_cases h0 : s = 0
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (x 2) (n := 2) (by norm_num)
      refine ⟨t, ?_, ht⟩
      have : x 1 ^ 2 = 0 := by rw [← hq, ← hs, h0]; ring
      rw [h0, zero_mul, pow_eq_zero_iff (by norm_num) |>.mp this]
    · refine ⟨x 1 / s, by field_simp, ?_⟩
      have : s ^ 2 * x 2 = x 1 ^ 2 := by rw [hs, hq]
      field_simp; first | linear_combination (-3) * this | linear_combination 3 * this | linear_combination (-1) * this
  obtain ⟨t, h1, h2⟩ := key
  refine ⟨s, t, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [pt, hs, h1, h2, hw]
  · rw [hk, ← hs, ← h1, ← h2]; ring

lemma three_roots (c : ℂ) (hc : c ≠ 0) : ∃ u1 u2 u3 : ℂ, u1 ^ 3 = c ∧ u2 ^ 3 = c ∧ u3 ^ 3 = c ∧
    u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 3) (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; apply hc; rw [← hu]; ring
  have hω := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set ω := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have h1 : ω ≠ 1 := hω.ne_one (by norm_num)
  have h2 : ω ^ 2 ≠ 1 := hω.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hω0 : ω ≠ 0 := by intro h; rw [h] at h3; norm_num at h3
  refine ⟨u, ω * u, ω ^ 2 * u, hu, by rw [mul_pow, h3, one_mul, hu],
    by rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, h3, one_pow, one_mul, hu], ?_, ?_, ?_⟩
  · intro h; apply h1; apply mul_right_cancel₀ hu0; linear_combination -h
  · intro h; apply h2; apply mul_right_cancel₀ hu0; linear_combination -h
  · intro h; apply h1; apply mul_right_cancel₀ (mul_ne_zero hω0 hu0); linear_combination -h

lemma quad_zero (a b c u1 u2 u3 : ℂ) (h1 : a + b * u1 + c * u1 ^ 2 = 0)
    (h2 : a + b * u2 + c * u2 ^ 2 = 0) (h3 : a + b * u3 + c * u3 ^ 2 = 0)
    (d12 : u1 ≠ u2) (d13 : u1 ≠ u3) (d23 : u2 ≠ u3) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e12 : b + c * (u1 + u2) = 0 := by
    have : (u1 - u2) * (b + c * (u1 + u2)) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr d12)
  have e13 : b + c * (u1 + u3) = 0 := by
    have : (u1 - u3) * (b + c * (u1 + u3)) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr d13)
  have hc : c = 0 := by
    have : (u2 - u3) * c = 0 := by linear_combination e12 - e13
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr d23)
  subst hc
  have hb : b = 0 := by linear_combination e12
  subst hb
  exact ⟨by linear_combination h1, rfl, rfl⟩
end Prim2

section Prim3
open MvPolynomial

lemma fin2_eta (x : Fin 2 → ℂ) : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl

lemma gR_ne : gR ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![(2:ℂ), 1]) h
  simp [gR] at this; norm_num at this

lemma coeff_vanish (a : R2) (h : ∀ x : Fin 2 → ℂ, x 0 ^ 6 - x 0 * x 1 ^ 5 ≠ 0 → eval x a = 0) :
    a = 0 := by
  have : a * gR = 0 := by
    apply MvPolynomial.funext
    intro x
    by_cases hx : x 0 ^ 6 - x 0 * x 1 ^ 5 = 0
    · simp [gR, hx]
    · simp [h x hx]
  exact (mul_eq_zero.mp this).resolve_right gR_ne

lemma vanish (P : Forms) (h : ∀ s t u : ℂ, u ^ 3 = s ^ 6 - s * t ^ 5 → ev s t u (Phi P) = 0) :
    mu ∣ Phi P := by
  set q := Phi P
  set r := q %ₘ mu with hrdef
  have hr : ∀ s t u : ℂ, u ^ 3 = s ^ 6 - s * t ^ 5 → ev s t u r = 0 := by
    intro s t u hu
    have e := congrArg (ev s t u) (Polynomial.modByMonic_add_div q mu)
    rw [map_add, map_mul, ev_mu, hu, h s t u hu] at e
    simpa using e
  have hmu1 : mu ≠ 1 := by
    intro h1; have := mu_natDeg; rw [h1] at this; simp at this
  have hdeg : r.natDegree < 3 := mu_natDeg ▸ Polynomial.natDegree_modByMonic_lt q mu_monic hmu1
  have hexp : ∀ s t u : ℂ, ev s t u r = eval ![s, t] (r.coeff 0) + eval ![s, t] (r.coeff 1) * u
      + eval ![s, t] (r.coeff 2) * u ^ 2 := by
    intro s t u
    simp only [ev, Polynomial.coe_eval₂RingHom]
    rw [Polynomial.eval₂_eq_sum_range' _ hdeg]
    simp [Finset.sum_range_succ]
  have hc : ∀ x : Fin 2 → ℂ, x 0 ^ 6 - x 0 * x 1 ^ 5 ≠ 0 →
      eval x (r.coeff 0) = 0 ∧ eval x (r.coeff 1) = 0 ∧ eval x (r.coeff 2) = 0 := by
    intro x hx
    obtain ⟨u1, u2, u3, h1, h2, h3, d12, d13, d23⟩ := three_roots _ hx
    have k1 := hr (x 0) (x 1) u1 h1
    have k2 := hr (x 0) (x 1) u2 h2
    have k3 := hr (x 0) (x 1) u3 h3
    rw [hexp, fin2_eta] at k1 k2 k3
    exact quad_zero _ _ _ _ _ _ k1 k2 k3 d12 d13 d23
  have c0 := coeff_vanish _ (fun x hx => (hc x hx).1)
  have c1 := coeff_vanish _ (fun x hx => (hc x hx).2.1)
  have c2 := coeff_vanish _ (fun x hx => (hc x hx).2.2)
  have hr0 : r = 0 := by
    ext n
    rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [c0, c1, c2]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  exact (Polynomial.modByMonic_eq_zero_iff_dvd mu_monic).mp hr0

lemma evalOn_apply (S : Set Coordinates) (P : Forms) (x : S) :
    evaluationOn S P x = eval x.1 P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evaluationOn]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, Pi.mul_apply, hp]; simp [evaluationOn]

lemma ker_iff (P : Forms) :
    P ∈ RingHom.ker (evaluationOn (singularCone Ff)).toRingHom ↔ mu ∣ Phi P := by
  rw [RingHom.mem_ker]
  constructor
  · intro h
    apply vanish
    intro s t u hu
    rw [ev_Phi]
    have hm : pt s t u ∈ singularCone Ff := by rw [sing_eq]; exact pt_mem s t u hu
    have := congrFun h ⟨_, hm⟩
    simpa [evalOn_apply] using this
  · rintro ⟨h, hh⟩
    funext x
    obtain ⟨s, t, hx, hu⟩ := pt_surj x.1 (by rw [← sing_eq]; exact x.2)
    have e := congrArg (ev s t (x.1 3)) hh
    rw [ev_Phi, map_mul, ev_mu, hu, sub_self, zero_mul, ← hx] at e
    simpa [evalOn_apply] using e

lemma ker_prime : (RingHom.ker (evaluationOn (singularCone Ff)).toRingHom).IsPrime := by
  constructor
  · rw [Ne, Ideal.eq_top_iff_one, ker_iff, map_one]
    exact mu_prime.not_dvd_one
  · intro a b hab
    rw [ker_iff, map_mul] at hab
    rw [ker_iff, ker_iff]
    exact mu_prime.dvd_or_dvd hab
end Prim3

section Hilb
open MvPolynomial

def Tc : Type := {p : ℂ × ℂ × ℂ // p.2.2 ^ 3 = p.1 ^ 6 - p.1 * p.2.1 ^ 5}

def ptT (p : Tc) : Coordinates := pt p.1.1 p.1.2.1 p.1.2.2

def mon (i j e : ℕ) : Tc → ℂ := fun p => p.1.1 ^ i * p.1.2.1 ^ j * p.1.2.2 ^ e

noncomputable def V (m : ℕ) : Submodule ℂ (Tc → ℂ) :=
  Submodule.span ℂ {f | ∃ i j e, e < 3 ∧ i + j + 2 * e = 2 * m ∧ f = mon i j e}

lemma mon_mem {m i j e : ℕ} (he : e < 3) (h : i + j + 2 * e = 2 * m) : mon i j e ∈ V m :=
  Submodule.subset_span ⟨i, j, e, he, h, rfl⟩

lemma mulX (a : Fin 5) {m : ℕ} {f : Tc → ℂ} (hf : f ∈ V m) :
    (fun p => ptT p a * f p) ∈ V (m + 1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, e, he, hs, rfl⟩ := hx
    fin_cases a
    · have : (fun p => ptT p 0 * mon i j e p) = mon (i + 2) j e := by
        funext p; simp [ptT, pt, mon]; ring
      simp only [Fin.zero_eta] at this ⊢; rw [this]; exact mon_mem he (by omega)
    · have : (fun p => ptT p 1 * mon i j e p) = mon (i + 1) (j + 1) e := by
        funext p; simp [ptT, pt, mon]; ring
      simp only [Fin.mk_one] at this ⊢; rw [this]; exact mon_mem he (by omega)
    · have : (fun p => ptT p 2 * mon i j e p) = mon i (j + 2) e := by
        funext p; simp [ptT, pt, mon]; ring
      show (fun p => ptT p 2 * mon i j e p) ∈ _
      rw [this]; exact mon_mem he (by omega)
    · show (fun p => ptT p 3 * mon i j e p) ∈ _
      by_cases he2 : e < 2
      · have : (fun p => ptT p 3 * mon i j e p) = mon i j (e + 1) := by
          funext p; simp [ptT, pt, mon]; ring
        rw [this]; exact mon_mem (by omega) (by omega)
      · have he' : e = 2 := by omega
        subst he'
        have : (fun p => ptT p 3 * mon i j 2 p) = mon (i + 6) j 0 - mon (i + 1) (j + 5) 0 := by
          funext p; simp [ptT, pt, mon]
          linear_combination (p.1.1 ^ i * p.1.2.1 ^ j) * p.2
        rw [this]
        exact Submodule.sub_mem _ (mon_mem (by omega) (by omega)) (mon_mem (by omega) (by omega))
    · show (fun p => ptT p 4 * mon i j e p) ∈ _
      have : (fun p => ptT p 4 * mon i j e p) = 0 := by
        funext p; simp [ptT, pt]
      rw [this]; exact Submodule.zero_mem _
  | zero =>
    have : (fun p => ptT p a * (0 : Tc → ℂ) p) = 0 := by funext p; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun p => ptT p a * (x + y) p) = (fun p => ptT p a * x p) + (fun p => ptT p a * y p) := by
      funext p; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : (fun p => ptT p a * (c • x) p) = c • (fun p => ptT p a * x p) := by
      funext p; simp; ring
    rw [this]; exact Submodule.smul_mem _ c hx

lemma powX (a : Fin 5) (b : ℕ) {m : ℕ} {f : Tc → ℂ} (hf : f ∈ V m) :
    (fun p => ptT p a ^ b * f p) ∈ V (m + b) := by
  induction b with
  | zero => simpa using hf
  | succ b ih =>
    have := mulX a ih
    have e : (fun p => ptT p a * (ptT p a ^ b * f p)) = (fun p => ptT p a ^ (b + 1) * f p) := by
      funext p; ring
    rw [e] at this; rwa [← add_assoc]

lemma mono_mem (d : Fin 5 →₀ ℕ) : (fun p => eval (ptT p) (monomial d (1 : ℂ))) ∈ V d.degree := by
  induction d using Finsupp.induction with
  | zero =>
    have : (fun p => eval (ptT p) (monomial (0 : Fin 5 →₀ ℕ) (1 : ℂ))) = mon 0 0 0 := by
      funext p; simp [mon]
    rw [this]; exact mon_mem (by norm_num) (by simp)
  | single_add a b f _ _ ih =>
    have := powX a b ih
    have e : (fun p => eval (ptT p) (monomial (Finsupp.single a b + f) (1 : ℂ)))
        = (fun p => ptT p a ^ b * eval (ptT p) (monomial f (1 : ℂ))) := by
      funext p; rw [monomial_single_add]; simp
    rw [e, map_add, Finsupp.degree_single, add_comm]; exact this
end Hilb

section Hilb2
open MvPolynomial

lemma poly_zero (n : ℕ) (c : Fin n → ℂ) (h : ∀ s : ℂ, s ^ 6 - s ≠ 0 → ∑ i, c i * s ^ (i : ℕ) = 0) :
    ∀ i, c i = 0 := by
  set p : Polynomial ℂ := ∑ i, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) with hp
  have hev : ∀ s, p.eval s = ∑ i, c i * s ^ (i : ℕ) := by
    intro s; simp [hp, Polynomial.eval_finset_sum]
  have hq : (Polynomial.X ^ 6 - Polynomial.X : Polynomial ℂ) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 2) h0; norm_num at this
  have h0 : p * (Polynomial.X ^ 6 - Polynomial.X) = 0 := by
    apply Polynomial.funext; intro s
    by_cases hs : s ^ 6 - s = 0
    · simp [hs]
    · simp [hev, h s hs]
  have hp0 : p = 0 := (mul_eq_zero.mp h0).resolve_right hq
  intro k
  have := congrArg (fun q => Polynomial.coeff q (k : ℕ)) hp0
  simp only [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single k] at this
  · simpa using this
  · intro b _ hb; rw [if_neg]; intro h'; exact hb (Fin.ext h'.symm)
  · simp

lemma sum_apply' {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → Tc → ℂ) (p : Tc) :
    (∑ i, c i • f i) p = ∑ i, c i * f i p := by
  simp [Finset.sum_apply]

noncomputable def bb (m : ℕ) : Fin (2 * m + 1) ⊕ Fin (2 * m - 1) ⊕ Fin (2 * m - 3) → (Tc → ℂ)
  | Sum.inl i => mon i (2 * m - i) 0
  | Sum.inr (Sum.inl i) => mon i (2 * m - 2 - i) 1
  | Sum.inr (Sum.inr i) => mon i (2 * m - 4 - i) 2

lemma bb_li (m : ℕ) : LinearIndependent ℂ (bb m) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ s u : ℂ, u ^ 3 = s ^ 6 - s →
      (∑ i, g (Sum.inl i) * s ^ (i : ℕ)) + (∑ i, g (Sum.inr (Sum.inl i)) * s ^ (i : ℕ)) * u
        + (∑ i, g (Sum.inr (Sum.inr i)) * s ^ (i : ℕ)) * u ^ 2 = 0 := by
    intro s u hu
    have hT : (s, (1 : ℂ), u).2.2 ^ 3 = (s, (1 : ℂ), u).1 ^ 6 - (s, (1 : ℂ), u).1 * (s, (1 : ℂ), u).2.1 ^ 5 := by
      simp [hu]
    have := congrFun hg ⟨(s, 1, u), hT⟩
    erw [sum_apply'] at this
    simp only [Fintype.sum_sum_type, bb, mon] at this
    convert this using 1
    case e'_3 => rfl
    simp only [one_pow, mul_one, pow_zero, pow_one, Finset.sum_mul, mul_assoc]
    ring
  have hall : ∀ s : ℂ, s ^ 6 - s ≠ 0 →
      (∑ i, g (Sum.inl i) * s ^ (i : ℕ)) = 0 ∧ (∑ i, g (Sum.inr (Sum.inl i)) * s ^ (i : ℕ)) = 0 ∧
        (∑ i, g (Sum.inr (Sum.inr i)) * s ^ (i : ℕ)) = 0 := by
    intro s hs
    obtain ⟨u1, u2, u3, h1, h2, h3, d12, d13, d23⟩ := three_roots _ hs
    exact quad_zero _ _ _ _ _ _ (key s u1 h1) (key s u2 h2) (key s u3 h3) d12 d13 d23
  rintro (i | i | i)
  · exact poly_zero _ _ (fun s hs => (hall s hs).1) i
  · exact poly_zero _ _ (fun s hs => (hall s hs).2.1) i
  · exact poly_zero _ _ (fun s hs => (hall s hs).2.2) i

lemma V_eq (m : ℕ) : V m = Submodule.span ℂ (Set.range (bb m)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨i, j, e, he, hs, rfl⟩
    apply Submodule.subset_span
    interval_cases e
    · exact ⟨Sum.inl ⟨i, by omega⟩, by simp only [bb]; congr 1; omega⟩
    · exact ⟨Sum.inr (Sum.inl ⟨i, by omega⟩), by simp only [bb]; congr 1; omega⟩
    · exact ⟨Sum.inr (Sum.inr ⟨i, by omega⟩), by simp only [bb]; congr 1; omega⟩
  · apply Submodule.span_le.mpr
    rintro f ⟨k, rfl⟩
    rcases k with i | i | i
    · exact mon_mem (by norm_num) (by have := i.2; omega)
    · exact mon_mem (by norm_num) (by have := i.2; omega)
    · exact mon_mem (by norm_num) (by have := i.2; omega)

lemma V_finrank (m : ℕ) (hm : 2 ≤ m) : Module.finrank ℂ (V m) = 6 * m - 3 := by
  rw [V_eq, finrank_span_eq_card (bb_li m)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega
end Hilb2

section Final
open MvPolynomial

def piT (p : Tc) : singularCone Ff := ⟨ptT p, by rw [sing_eq]; exact pt_mem _ _ _ p.2⟩

lemma piT_surj : Function.Surjective piT := by
  rintro ⟨x, hx⟩
  rw [sing_eq] at hx
  obtain ⟨s, t, hxe, hu⟩ := pt_surj x hx
  exact ⟨⟨(s, t, x 3), hu⟩, Subtype.ext hxe.symm⟩

noncomputable def rho : (singularCone Ff → ℂ) →ₗ[ℂ] (Tc → ℂ) := LinearMap.funLeft ℂ ℂ piT

noncomputable def Lm (m : ℕ) := (evaluationOn (singularCone Ff)).toLinearMap.comp
  (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ m).subtype

lemma rho_eval (P : Forms) : rho ((evaluationOn (singularCone Ff)) P) = fun p => eval (ptT p) P := by
  funext p
  simp only [rho, LinearMap.funLeft_apply]
  rw [evalOn_apply]; rfl

lemma range_eq (m : ℕ) : LinearMap.range (rho.comp (Lm m)) = V m := by
  apply le_antisymm
  · rintro f ⟨⟨P, hP⟩, rfl⟩
    rw [mem_homogeneousSubmodule] at hP
    simp only [Lm, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [P.as_sum, map_sum, map_sum]
    apply Submodule.sum_mem
    intro d hd
    have hdeg : d.degree = m := by
      by_contra h; exact (mem_support_iff.mp hd) (hP.coeff_eq_zero h)
    rw [show monomial d (coeff d P) = coeff d P • monomial d (1 : ℂ) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
    apply Submodule.smul_mem
    rw [rho_eval, ← hdeg]
    exact mono_mem d
  · apply Submodule.span_le.mpr
    rintro f ⟨i, j, e, he, hs, rfl⟩
    have hH : ((X 0 ^ (i / 2) * X 1 ^ (i % 2) * X 2 ^ (j / 2) * X 3 ^ e : Forms)).IsHomogeneous m := by
      have := (((isHomogeneous_X_pow (R := ℂ) (0 : Fin 5) (i / 2)).mul
        (isHomogeneous_X_pow (R := ℂ) (1 : Fin 5) (i % 2))).mul
        (isHomogeneous_X_pow (R := ℂ) (2 : Fin 5) (j / 2))).mul
        (isHomogeneous_X_pow (R := ℂ) (3 : Fin 5) e)
      have hd : i / 2 + i % 2 + j / 2 + e = m := by omega
      rw [hd] at this; exact this
    refine ⟨⟨_, (mem_homogeneousSubmodule _ _).mpr hH⟩, ?_⟩
    simp only [Lm, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [rho_eval]
    funext p
    obtain ⟨⟨s, t, u⟩, hp⟩ := p
    have hs' : s ^ i = (s ^ 2) ^ (i / 2) * s ^ (i % 2) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have ht' : t ^ j = (t ^ 2) ^ (j / 2) * t ^ (i % 2) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    have e0 : eval (ptT ⟨(s, t, u), hp⟩) (X 0 : Forms) = s ^ 2 := by simp [ptT, pt]
    have e1 : eval (ptT ⟨(s, t, u), hp⟩) (X 1 : Forms) = s * t := by simp [ptT, pt]
    have e2 : eval (ptT ⟨(s, t, u), hp⟩) (X 2 : Forms) = t ^ 2 := by simp [ptT, pt]
    have e3 : eval (ptT ⟨(s, t, u), hp⟩) (X 3 : Forms) = u := by simp [ptT, pt]
    have em : mon i j e ⟨(s, t, u), hp⟩ = s ^ i * t ^ j * u ^ e := rfl
    rw [em, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e0, e1, e2, e3,
      hs', ht', mul_pow]; ring

lemma hilb (m : ℕ) (hm : 2 ≤ m) : hilbertFunction (singularCone Ff) m = 6 * m - 3 := by
  have hinj : Function.Injective rho := LinearMap.funLeft_injective_of_surjective _ _ _ piT_surj
  show Module.finrank ℂ (LinearMap.range (Lm m)) = _
  rw [← V_finrank m hm, ← range_eq m, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective rho hinj (LinearMap.range (Lm m))).finrank_eq
end Final

end OMA.S_mo_324627.Aux

theorem OMA.solution : type_of% @OMA.S_mo_324627.main := by
  open OMA.S_mo_324627 OMA.S_mo_324627.Aux in
  refine ⟨4, Ff, Or.inr rfl, Ff_homog, F_irred, ?_⟩
  refine ⟨ker_prime, ?_, ?_⟩
  · intro x hx h0
    rw [sing_eq] at hx
    exact hess_rank x hx h0
  · refine ⟨6, 4, 2, by norm_num, by norm_num, fun m hm => ?_⟩
    rw [hilb m hm]; omega
