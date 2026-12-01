import OMAStatements.S_oeis_a180654

/-!
Complete proofs of all three A180654 integrality conjectures.
The proof also covers the alternative compact formulas with an extra X^m.
The normalized logarithm B=log(P)/m has integer-coefficient derivative:
P'/m is integral by the binomial identity, and P has an integral reciprocal.
Induction using (B^r/r!)'=B' B^(r-1)/(r-1)! proves EGF integrality.
Finite diagonal sums then give the three conjectured families.
Credit: 7fff-zip with Codex (gpt-6-astra).
-/

open scoped BigOperators PowerSeries
open PowerSeries Finset OMA.S_oeis_a180654
noncomputable section
namespace OMA.P_oeis_a180654

def e : Subring ℚ := (Int.castRingHom ℚ).range

def i (f : PowerSeries ℚ) : Prop :=
  ∀ n, (n.factorial : ℚ) * coeff n f ∈ e

lemma R (n : ℕ) : (n : ℚ) ∈ e := by
  refine ⟨(n : ℤ), ?_⟩
  simp

lemma S : i (1 : PowerSeries ℚ) := by
  intro n
  cases n <;> simp [coeff_one, e]

lemma s (f : PowerSeries ℚ)
    (h : ∀ n, coeff n f ∈ e) : i f := by
  intro n
  exact e.mul_mem (R n.factorial) (h n)

lemma T {f g : PowerSeries ℚ} (hf : i f) (hg : i g) :
    i (f*g) := by
  intro n
  rw [coeff_mul, Finset.mul_sum]
  apply e.sum_mem
  intro ij hij
  have hn : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
  have V : (n.factorial : ℚ) =
      (n.choose ij.2 : ℚ) * (ij.1.factorial : ℚ) * (ij.2.factorial : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
    rw [hn] at h
    exact_mod_cast h.symm
  rw [V]
  convert e.mul_mem (R (n.choose ij.2)) (e.mul_mem (hf ij.1) (hg ij.2)) using 1
  ring

lemma H {f : PowerSeries ℚ}
    (h0 : constantCoeff f ∈ e) (hd : i (d⁄dX ℚ f)) : i f := by
  intro n
  cases n with
  | zero => simpa using h0
  | succ n =>
    have W := hd n
    rw [coeff_derivative] at W
    convert W using 1
    simp [Nat.factorial_succ]
    ring

lemma v (f : PowerSeries ℚ) (r : ℕ) :
    d⁄dX ℚ (OMA.S_oeis_a180654.dividedPower f (r+1)) = (d⁄dX ℚ f) * OMA.S_oeis_a180654.dividedPower f r := by
  simp only [OMA.S_oeis_a180654.dividedPower, Derivation.leibniz, derivative_C,
    smul_eq_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have V : C (((r+1).factorial : ℚ)⁻¹) * (r+1 : PowerSeries ℚ) = C ((r.factorial : ℚ)⁻¹) := by
    rw [show (r+1 : PowerSeries ℚ) = C ((r+1 : ℕ) : ℚ) by simp, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  calc
    _ = (C (((r+1).factorial : ℚ)⁻¹) * (r+1)) * f^r * d⁄dX ℚ f := by ring
    _ = _ := by rw [V]; ring

lemma K {f : PowerSeries ℚ} (h0 : constantCoeff f = 0)
    (hd : ∀ n, coeff n (d⁄dX ℚ f) ∈ e) (r : ℕ) : i (OMA.S_oeis_a180654.dividedPower f r) := by
  induction r with
  | zero => simpa [OMA.S_oeis_a180654.dividedPower] using S
  | succ r ih =>
    apply H
    · simp [OMA.S_oeis_a180654.dividedPower, h0]
    · rw [v]
      exact T (s _ hd) ih

lemma D :
    (1 + X : PowerSeries ℚ) * (d⁄dX ℚ (PowerSeries.log ℚ)) = 1 := by
  rw [PowerSeries.deriv_log, add_mul, one_mul]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_succ_X_mul, pow_succ]

lemma x (f : PowerSeries ℚ) (hf : constantCoeff f = 1) :
    f * d⁄dX ℚ (PowerSeries.logOf f) = d⁄dX ℚ f := by
  have Y : HasSubst (f-1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have W := congrArg (PowerSeries.substAlgHom Y) D
  simp only [map_mul, map_add, map_one, substAlgHom_X] at W
  rw [show (1 : PowerSeries ℚ) + (f-1) = f by ring] at W
  rw [coe_substAlgHom Y] at W
  rw [PowerSeries.logOf_eq, derivative_subst Y]
  simp only [map_sub, derivative_one, sub_zero]
  rw [← mul_assoc, W, one_mul]

def c (m p : ℕ) : PowerSeries ℤ :=
  mk fun k => if k ≤ m then (m.choose k : ℤ)^p else 0

lemma t (m p : ℕ) : OMA.S_oeis_a180654.binomialSeries m p =
    PowerSeries.map (Int.castRingHom ℚ) (c m p) := by
  ext k
  simp [OMA.S_oeis_a180654.binomialSeries, c, coeff_map]

lemma y (m p : ℕ) : constantCoeff (c m p) = 1 := by
  simp [c, ← coeff_zero_eq_constantCoeff_apply]

lemma q (m p : ℕ) : constantCoeff (OMA.S_oeis_a180654.binomialSeries m p) = 1 := by
  simp [OMA.S_oeis_a180654.binomialSeries, ← coeff_zero_eq_constantCoeff_apply]

lemma E (m p k : ℕ) (hp : 0 < p) :
    coeff k (c m p) = (m.choose k : ℤ)^p := by
  simp only [c, coeff_mk]
  split_ifs with h
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), ne_of_gt hp]

lemma F (m p k : ℕ) (hp : 0 < p) :
    coeff k (OMA.S_oeis_a180654.binomialSeries m p) = (m.choose k : ℚ)^p := by
  simp [t, coeff_map, E m p k hp]

def j (m p : ℕ) : PowerSeries ℤ :=
  mk fun k => ((m-1).choose k : ℤ) * (m.choose (k+1) : ℤ)^(p-1)

lemma G (m p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    d⁄dX ℚ (OMA.S_oeis_a180654.binomialSeries m p) =
      C (m:ℚ) * PowerSeries.map (Int.castRingHom ℚ) (j m p) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hp)
  ext k
  rw [coeff_derivative, F _ _ _ (by omega), coeff_C_mul, coeff_map]
  simp only [j, coeff_mk, Nat.succ_sub_one, map_mul, map_pow,
    map_natCast, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  have V : ((a+1 : ℕ) : ℚ) * (a.choose k : ℚ) =
      ((a+1).choose (k+1) : ℚ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a k
  rw [pow_succ]
  push_cast at V
  linear_combination -((a+1).choose (k+1) : ℚ)^b * V

lemma w (m p : ℕ) : constantCoeff (OMA.S_oeis_a180654.scaledLog m p) = 0 := by
  simp [OMA.S_oeis_a180654.scaledLog, constantCoeff_logOf (q m p)]

lemma u (m p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    ∀ n, coeff n (d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p)) ∈ e := by
  let I := (c m p).invOfUnit 1
  have hi : I * c m p = 1 :=
    invOfUnit_mul _ _ (by simpa using y m p)
  have Z : PowerSeries.map (Int.castRingHom ℚ) I * OMA.S_oeis_a180654.binomialSeries m p = 1 := by
    simpa [t] using congrArg (PowerSeries.map (Int.castRingHom ℚ)) hi
  have a0 : (m:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have V : C ((m:ℚ)⁻¹) * C (m:ℚ) = (1 : PowerSeries ℚ) := by
    rw [← map_mul, inv_mul_cancel₀ a0, map_one]
  have he : OMA.S_oeis_a180654.binomialSeries m p * d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p) =
      PowerSeries.map (Int.castRingHom ℚ) (j m p) := by
    calc
      _ = C ((m:ℚ)⁻¹) * (OMA.S_oeis_a180654.binomialSeries m p * d⁄dX ℚ (PowerSeries.logOf (OMA.S_oeis_a180654.binomialSeries m p))) := by
        simp only [OMA.S_oeis_a180654.scaledLog, Derivation.leibniz, derivative_C, smul_eq_mul]
        ring
      _ = C ((m:ℚ)⁻¹) * d⁄dX ℚ (OMA.S_oeis_a180654.binomialSeries m p) := by
        rw [x _ (q m p)]
      _ = _ := by rw [G m p hm hp, ← mul_assoc, V, one_mul]
  have a1 : d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p) =
      PowerSeries.map (Int.castRingHom ℚ) (I * j m p) := by
    calc
      _ = (PowerSeries.map (Int.castRingHom ℚ) I * OMA.S_oeis_a180654.binomialSeries m p) * d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p) := by
        rw [Z, one_mul]
      _ = _ := by rw [mul_assoc, he, map_mul]
  intro n
  rw [a1, coeff_map]
  exact ⟨coeff n (I * j m p), rfl⟩

lemma A (m p : ℕ) (hp : 0 < m → 0 < p) :
    i (OMA.S_oeis_a180654.dividedPower (OMA.S_oeis_a180654.scaledLog m p) m) := by
  by_cases hm : m = 0
  · subst m
    simpa [OMA.S_oeis_a180654.dividedPower] using S
  · exact K (w m p)
      (u m p (Nat.pos_of_ne_zero hm) (hp (Nat.pos_of_ne_zero hm))) m

lemma o (p : ℕ → ℕ) (hp : ∀ m, 0 < m → 0 < p m) (N : ℕ) :
    OMA.S_oeis_a180654.egfCoefficient p N ∈ e := by
  unfold OMA.S_oeis_a180654.egfCoefficient
  rw [Finset.mul_sum]
  apply e.sum_mem
  intro m _
  exact A m (p m) (hp m) N

theorem J :
    (∀ N, ∃ z : ℤ, OMA.S_oeis_a180654.egfCoefficient (fun _ => 2) N = z) ∧
    (∀ p : ℕ, 1 ≤ p → ∀ N, ∃ z : ℤ, OMA.S_oeis_a180654.egfCoefficient (fun _ => p) N = z) ∧
    (∀ N, ∃ z : ℤ, OMA.S_oeis_a180654.egfCoefficient id N = z) := by
  constructor
  · intro N
    obtain ⟨z,hz⟩ := o (fun _ => 2) (by omega) N
    exact ⟨z,M.symm⟩
  constructor
  · intro p hp N
    obtain ⟨z,hz⟩ := o (fun _ => p) (by omega) N
    exact ⟨z,M.symm⟩
  · intro N
    obtain ⟨z,hz⟩ := o id (by intro m hm; exact hm) N
    exact ⟨z,M.symm⟩

/- The finite diagonal sum is exactly the coefficient of the infinite
formal sum: every omitted summand has zero coefficient in degree N. -/
lemma Q (m p N : ℕ) (h : N < m) :
    coeff N (OMA.S_oeis_a180654.dividedPower (OMA.S_oeis_a180654.scaledLog m p) m) = 0 := by
  rw [OMA.S_oeis_a180654.dividedPower, coeff_C_mul]
  have M : coeff N ((OMA.S_oeis_a180654.scaledLog m p)^m) = 0 := by
    apply coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast h)
      (le_order_pow_of_constantCoeff_eq_zero m (w m p))
  rw [M, mul_zero]

/- The compact OEIS formulas include an additional X^m, absent from the
explicit expansion, PARI program and listed terms. This variant is integral too. -/
def l (p : ℕ → ℕ) (N : ℕ) : ℚ :=
  (N.factorial : ℚ) * ∑ m ∈ range (N+1),
    coeff N (X^m * OMA.S_oeis_a180654.dividedPower (OMA.S_oeis_a180654.scaledLog m (p m)) m)

lemma U (m : ℕ) : i ((X : PowerSeries ℚ)^m) := by
  apply s
  intro n
  rw [coeff_X_pow]
  split_ifs <;> simp

lemma d (p : ℕ → ℕ)
    (hp : ∀ m, 0 < m → 0 < p m) (N : ℕ) : l p N ∈ e := by
  unfold l
  rw [Finset.mul_sum]
  apply e.sum_mem
  intro m _
  exact T (U m) (A m (p m) (hp m)) N

theorem O :
    (∀ N, ∃ z : ℤ, l (fun _ => 2) N = z) ∧
    (∀ p : ℕ, 1 ≤ p → ∀ N, ∃ z : ℤ, l (fun _ => p) N = z) ∧
    (∀ N, ∃ z : ℤ, l id N = z) := by
  constructor
  · intro N
    obtain ⟨z,hz⟩ := d (fun _ => 2) (by omega) N
    exact ⟨z,M.symm⟩
  constructor
  · intro p hp N
    obtain ⟨z,hz⟩ := d (fun _ => p) (by omega) N
    exact ⟨z,M.symm⟩
  · intro N
    obtain ⟨z,hz⟩ := d id (by intro m hm; exact hm) N
    exact ⟨z,M.symm⟩

lemma L (m p N : ℕ) (h : N < m) :
    coeff N (X^m * OMA.S_oeis_a180654.dividedPower (OMA.S_oeis_a180654.scaledLog m p) m) = 0 := by
  rw [coeff_X_pow_mul', if_neg (Nat.not_le.mpr h)]

end OMA.P_oeis_a180654

theorem OMA.solution : type_of% @OMA.S_oeis_a180654.main := by
  exact OMA.P_oeis_a180654.three_conjectures
