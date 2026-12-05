import OMAStatements.S_arxiv_2609_02409
import Mathlib

open OMA.S_arxiv_2609_02409 PowerSeries

namespace OMA.X_arxiv_2609_02409

section
variable {A : Type} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A]

noncomputable def E (a : PowerSeries A) : PowerSeries A := (exp A).subst a

theorem E_const {a : PowerSeries A} (ha : constantCoeff a = 0) : constantCoeff (E a) = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' ha
  have h1 : E a = (1 : PowerSeries A).subst a + (exp A - 1).subst a := by
    rw [← subst_add hs, add_sub_cancel]; rfl
  rw [h1, map_add]
  have h2 : (1 : PowerSeries A).subst a = 1 := by
    rw [← coe_substAlgHom hs, map_one]
  rw [h2, map_one]
  have h3 := constantCoeff_subst_eq_zero ha (exp A - 1) (by simp [constantCoeff_exp])
  rw [show constantCoeff (subst a (exp A - 1)) = 0 from h3, add_zero]

theorem E_deriv {a : PowerSeries A} (ha : constantCoeff a = 0) :
    d⁄dX A (E a) = E a * d⁄dX A a := by
  unfold E
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' ha), derivative_exp]

theorem E_zero : E (0 : PowerSeries A) = 1 := by
  apply derivative.ext
  · rw [E_deriv (by simp)]; simp
  · rw [E_const (by simp)]; simp

theorem dmul (u v : PowerSeries A) :
    d⁄dX A (u * v) = u * d⁄dX A v + v * d⁄dX A u :=
  Derivation.leibniz _ _ _

theorem E_mul {a b : PowerSeries A} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    E a * E b = E (a + b) := by
  have hab : constantCoeff (a + b) = 0 := by simp [ha, hb]
  have hn : constantCoeff (-(a + b)) = 0 := by simp [ha, hb]
  have k1 : E a * E b * E (-(a + b)) = 1 := by
    apply derivative.ext
    · rw [dmul, dmul, E_deriv ha, E_deriv hb, E_deriv hn, Derivation.map_one_eq_zero, map_neg,
        map_add]
      ring
    · rw [map_mul, map_mul, E_const ha, E_const hb, E_const hn, map_one]; ring
  have k2 : E (a + b) * E (-(a + b)) = 1 := by
    apply derivative.ext
    · rw [dmul, E_deriv hab, E_deriv hn, Derivation.map_one_eq_zero, map_neg]
      ring
    · rw [map_mul, E_const hab, E_const hn, map_one]; ring
  calc E a * E b = E a * E b * (E (a + b) * E (-(a + b))) := by rw [k2, mul_one]
    _ = E (a + b) * (E a * E b * E (-(a + b))) := by ring
    _ = E (a + b) := by rw [k1, mul_one]

theorem E_inv {a : PowerSeries A} (ha : constantCoeff a = 0) : E (-a) = (E a).invOfUnit 1 := by
  have hn : constantCoeff (-a) = 0 := by simp [ha]
  have h : E (-a) * E a = 1 := by rw [E_mul hn ha, neg_add_cancel, E_zero]
  have hm := PowerSeries.mul_invOfUnit (E a) 1 (by rw [E_const ha]; simp)
  calc E (-a) = E (-a) * (E a * (E a).invOfUnit 1) := by rw [hm, mul_one]
    _ = (E (-a) * E a) * (E a).invOfUnit 1 := by ring
    _ = _ := by rw [h, one_mul]

theorem E_sum (s : ℕ → PowerSeries A) (hs : ∀ k, constantCoeff (s k) = 0) (n : ℕ) :
    E (∑ k ∈ Finset.range n, s k) = ∏ k ∈ Finset.range n, E (s k) := by
  induction n with
  | zero => simp [E_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, E_mul _ (hs n)]
    rw [map_sum]; exact Finset.sum_eq_zero fun k _ => hs k

end

theorem shift1 (m : ℕ) (y : Coeff) :
    Polynomial.aeval (y + 1) (Polynomial.bernoulli m) =
      Polynomial.aeval y (Polynomial.bernoulli m) + (m : Coeff) * y ^ (m - 1) := by
  rw [← Polynomial.comp_eq_aeval, ← Polynomial.comp_eq_aeval]
  have h2 : (Polynomial.bernoulli m).comp (y + 1) =
      ((Polynomial.bernoulli m).comp (1 + Polynomial.X)).comp y := by
    rw [Polynomial.comp_assoc]; simp [add_comm]
  rw [h2, Polynomial.bernoulli_comp_one_add_X]
  simp

theorem refl1 (n : ℕ) (hn : n % 2 = 0) (x : Coeff) :
    Polynomial.aeval (-x) (Polynomial.bernoulli (n + 1)) =
      -Polynomial.aeval (x + 1) (Polynomial.bernoulli (n + 1)) := by
  rw [shift1]
  rw [← Polynomial.comp_eq_aeval, ← Polynomial.comp_eq_aeval]
  have h1 : (Polynomial.bernoulli (n + 1)).comp (-x) =
      ((Polynomial.bernoulli (n + 1)).comp (-Polynomial.X)).comp x := by
    rw [Polynomial.comp_assoc]; simp
  have hp : ((-1 : Coeff) ^ (n + 1)) = -1 := by
    rw [pow_succ, Even.neg_one_pow (Nat.even_iff.mpr hn)]; ring
  rw [h1, Polynomial.bernoulli_comp_neg_X]
  simp
  rw [hp]; ring

theorem tele (m d : ℕ) (x : Coeff) :
    Polynomial.aeval (x + (d : Coeff)) (Polynomial.bernoulli m) =
      Polynomial.aeval x (Polynomial.bernoulli m) +
        ∑ k ∈ Finset.range d, (m : Coeff) * (x + k) ^ (m - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, shift1, ih, add_assoc]

theorem gl_const (x : Coeff) : constantCoeff (gammaLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [gammaLog]

theorem sl_const (x : Coeff) : constantCoeff (sLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [sLog]

theorem gl_neg (x : Coeff) : gammaLog (-x) = -gammaLog (x + 1) := by
  ext n
  simp only [gammaLog, coeff_mk, map_neg]
  split_ifs with h
  · rw [refl1 n h.2 x, smul_neg]
  · simp

theorem coef_eq (n : ℕ) (hn : 0 < n) (y : Coeff) :
    (bernoulli n / ((n : ℚ) * (n + 1).factorial)) • ((((n + 1 : ℕ) : Coeff)) * y) =
      (bernoulli n / ((n : ℚ) * n.factorial)) • y := by
  rw [show (((n + 1 : ℕ) : Coeff)) * y = ((n + 1 : ℕ) : ℚ) • y by
    rw [Algebra.smul_def]; simp, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem gl_sum (x : Coeff) (d : ℕ) :
    gammaLog x + gammaLog (-x - d) = -∑ k ∈ Finset.range (d + 1), sLog (x + k) := by
  ext n
  simp only [map_add, map_neg, map_sum, gammaLog, sLog, coeff_mk]
  split_ifs with h
  · have e1 : -x - (d : Coeff) = -(x + d) := by ring
    rw [e1, refl1 n h.2, add_assoc, show (d : Coeff) + 1 = ((d + 1 : ℕ) : Coeff) by push_cast; ring,
      tele, Finset.smul_sum.symm.trans rfl]
    simp only [smul_neg, smul_add, Finset.smul_sum, Nat.add_sub_cancel]
    congr 1
    rw [Finset.sum_congr rfl (s₁ := Finset.range (d + 1)) (fun (k : ℕ) _ => coef_eq n h.1 ((x + (k : Coeff)) ^ n))]
    abel
  · simp

theorem gamma_eq (x : Coeff) : gamma x = E (gammaLog x) := rfl
theorem S_eq (x : Coeff) : seriesS x = E (sLog x) := rfl

end OMA.X_arxiv_2609_02409

open OMA.X_arxiv_2609_02409 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02409.main := by
  intro x d _
  constructor
  · rw [gamma_eq, gamma_eq, gl_neg, E_inv (gl_const _)]
  · rw [gamma_eq, gamma_eq, E_mul (gl_const _) (gl_const _), gl_sum, ← Finset.sum_neg_distrib,
      E_sum _ (fun k => by simp [sl_const])]
    exact Finset.prod_congr rfl fun k _ => by rw [S_eq, E_inv (sl_const _)]
