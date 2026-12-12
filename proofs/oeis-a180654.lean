import OMAStatements.S_oeis_a180654

open scoped BigOperators PowerSeries
open PowerSeries Finset OMA.S_oeis_a180654
noncomputable section
namespace OMA.P_oeis_a180654

def q0 : Subring ℚ := (Int.castRingHom ℚ).range

def q1 (f : PowerSeries ℚ) : Prop :=
  ∀ n, (n.factorial : ℚ) * coeff n f ∈ q0

lemma q2 (n : ℕ) : (n : ℚ) ∈ q0 := by
  refine ⟨(n : ℤ), ?_⟩
  simp

lemma q3 : q1 (1 : PowerSeries ℚ) := by
  intro n
  cases n <;> simp [coeff_one, q0]

lemma q4 (f : PowerSeries ℚ)
    (h : ∀ n, coeff n f ∈ q0) : q1 f := by
  intro n
  exact q0.mul_mem (q2 n.factorial) (h n)

lemma q5 {f g : PowerSeries ℚ} (hf : q1 f) (hg : q1 g) :
    q1 (f*g) := by
  intro n
  rw [coeff_mul, Finset.mul_sum]
  apply q0.sum_mem
  intro ij hij
  have hn : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
  have hc : (n.factorial : ℚ) =
      (n.choose ij.2 : ℚ) * (ij.1.factorial : ℚ) * (ij.2.factorial : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
    rw [hn] at h
    exact_mod_cast h.symm
  rw [hc]
  convert q0.mul_mem (q2 (n.choose ij.2)) (q0.mul_mem (hf ij.1) (hg ij.2)) using 1
  ring

lemma q6 {f : PowerSeries ℚ}
    (h0 : constantCoeff f ∈ q0) (hd : q1 (d⁄dX ℚ f)) : q1 f := by
  intro n
  cases n with
  | zero => simpa using h0
  | succ n =>
    have hh := hd n
    rw [coeff_derivative] at hh
    convert hh using 1
    simp [Nat.factorial_succ]
    ring

lemma q7 (f : PowerSeries ℚ) (r : ℕ) :
    d⁄dX ℚ (OMA.S_oeis_a180654.dividedPower f (r+1)) = (d⁄dX ℚ f) * OMA.S_oeis_a180654.dividedPower f r := by
  simp only [OMA.S_oeis_a180654.dividedPower, Derivation.leibniz, derivative_C,
    smul_eq_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hc : C (((r+1).factorial : ℚ)⁻¹) * (r+1 : PowerSeries ℚ) = C ((r.factorial : ℚ)⁻¹) := by
    rw [show (r+1 : PowerSeries ℚ) = C ((r+1 : ℕ) : ℚ) by simp, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  calc
    _ = (C (((r+1).factorial : ℚ)⁻¹) * (r+1)) * f^r * d⁄dX ℚ f := by ring
    _ = _ := by rw [hc]; ring

lemma q8 {f : PowerSeries ℚ} (h0 : constantCoeff f = 0)
    (hd : ∀ n, coeff n (d⁄dX ℚ f) ∈ q0) (r : ℕ) : q1 (OMA.S_oeis_a180654.dividedPower f r) := by
  induction r with
  | zero => simpa [OMA.S_oeis_a180654.dividedPower] using q3
  | succ r ih =>
    apply q6
    · simp [OMA.S_oeis_a180654.dividedPower, h0]
    · rw [q7]
      exact q5 (q4 _ hd) ih

lemma q9 :
    (1 + X : PowerSeries ℚ) * (d⁄dX ℚ (PowerSeries.log ℚ)) = 1 := by
  rw [PowerSeries.deriv_log, add_mul, one_mul]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_succ_X_mul, pow_succ]

lemma qa (f : PowerSeries ℚ) (hf : constantCoeff f = 1) :
    f * d⁄dX ℚ (PowerSeries.logOf f) = d⁄dX ℚ f := by
  have hs : HasSubst (f-1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hh := congrArg (PowerSeries.substAlgHom hs) q9
  simp only [map_mul, map_add, map_one, substAlgHom_X] at hh
  rw [show (1 : PowerSeries ℚ) + (f-1) = f by ring] at hh
  rw [coe_substAlgHom hs] at hh
  rw [PowerSeries.logOf_eq, derivative_subst hs]
  simp only [map_sub, derivative_one, sub_zero]
  rw [← mul_assoc, hh, one_mul]

def qb (m p : ℕ) : PowerSeries ℤ :=
  mk fun k => if k ≤ m then (m.choose k : ℤ)^p else 0

lemma qc (m p : ℕ) : OMA.S_oeis_a180654.binomialSeries m p =
    PowerSeries.map (Int.castRingHom ℚ) (qb m p) := by
  ext k
  simp [OMA.S_oeis_a180654.binomialSeries, qb, coeff_map]

lemma qd (m p : ℕ) : constantCoeff (qb m p) = 1 := by
  simp [qb, ← coeff_zero_eq_constantCoeff_apply]

lemma qe (m p : ℕ) : constantCoeff (OMA.S_oeis_a180654.binomialSeries m p) = 1 := by
  simp [OMA.S_oeis_a180654.binomialSeries, ← coeff_zero_eq_constantCoeff_apply]

lemma qf (m p k : ℕ) (hp : 0 < p) :
    coeff k (qb m p) = (m.choose k : ℤ)^p := by
  simp only [qb, coeff_mk]
  split_ifs with h
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), ne_of_gt hp]

lemma qg (m p k : ℕ) (hp : 0 < p) :
    coeff k (OMA.S_oeis_a180654.binomialSeries m p) = (m.choose k : ℚ)^p := by
  simp [qc, coeff_map, qf m p k hp]

def qh (m p : ℕ) : PowerSeries ℤ :=
  mk fun k => ((m-1).choose k : ℤ) * (m.choose (k+1) : ℤ)^(p-1)

lemma qi (m p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    d⁄dX ℚ (OMA.S_oeis_a180654.binomialSeries m p) =
      C (m:ℚ) * PowerSeries.map (Int.castRingHom ℚ) (qh m p) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hp)
  ext k
  rw [coeff_derivative, qg _ _ _ (by omega), coeff_C_mul, coeff_map]
  simp only [qh, coeff_mk, Nat.succ_sub_one, map_mul, map_pow,
    map_natCast, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  have hc : ((a+1 : ℕ) : ℚ) * (a.choose k : ℚ) =
      ((a+1).choose (k+1) : ℚ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a k
  rw [pow_succ]
  push_cast at hc
  linear_combination -((a+1).choose (k+1) : ℚ)^b * hc

lemma qj (m p : ℕ) : constantCoeff (OMA.S_oeis_a180654.scaledLog m p) = 0 := by
  simp [OMA.S_oeis_a180654.scaledLog, constantCoeff_logOf (qe m p)]

lemma qk (m p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    ∀ n, coeff n (d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p)) ∈ q0 := by
  let I := (qb m p).invOfUnit 1
  have hi : I * qb m p = 1 :=
    invOfUnit_mul _ _ (by simpa using qd m p)
  have hiq : PowerSeries.map (Int.castRingHom ℚ) I * OMA.S_oeis_a180654.binomialSeries m p = 1 := by
    simpa [qc] using congrArg (PowerSeries.map (Int.castRingHom ℚ)) hi
  have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hc : C ((m:ℚ)⁻¹) * C (m:ℚ) = (1 : PowerSeries ℚ) := by
    rw [← map_mul, inv_mul_cancel₀ hm', map_one]
  have he : OMA.S_oeis_a180654.binomialSeries m p * d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p) =
      PowerSeries.map (Int.castRingHom ℚ) (qh m p) := by
    calc
      _ = C ((m:ℚ)⁻¹) * (OMA.S_oeis_a180654.binomialSeries m p * d⁄dX ℚ (PowerSeries.logOf (OMA.S_oeis_a180654.binomialSeries m p))) := by
        simp only [OMA.S_oeis_a180654.scaledLog, Derivation.leibniz, derivative_C, smul_eq_mul]
        ring
      _ = C ((m:ℚ)⁻¹) * d⁄dX ℚ (OMA.S_oeis_a180654.binomialSeries m p) := by
        rw [qa _ (qe m p)]
      _ = _ := by rw [qi m p hm hp, ← mul_assoc, hc, one_mul]
  have heq : d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p) =
      PowerSeries.map (Int.castRingHom ℚ) (I * qh m p) := by
    calc
      _ = (PowerSeries.map (Int.castRingHom ℚ) I * OMA.S_oeis_a180654.binomialSeries m p) * d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p) := by
        rw [hiq, one_mul]
      _ = _ := by rw [mul_assoc, he, map_mul]
  intro n
  rw [heq, coeff_map]
  exact ⟨coeff n (I * qh m p), rfl⟩

lemma ql (m p : ℕ) (hp : 0 < m → 0 < p) :
    q1 (OMA.S_oeis_a180654.dividedPower (OMA.S_oeis_a180654.scaledLog m p) m) := by
  by_cases hm : m = 0
  · subst m
    simpa [OMA.S_oeis_a180654.dividedPower] using q3
  · exact q8 (qj m p)
      (qk m p (Nat.pos_of_ne_zero hm) (hp (Nat.pos_of_ne_zero hm))) m

lemma qm (p : ℕ → ℕ) (hp : ∀ m, 0 < m → 0 < p m) (N : ℕ) :
    OMA.S_oeis_a180654.egfCoefficient p N ∈ q0 := by
  unfold OMA.S_oeis_a180654.egfCoefficient
  rw [Finset.mul_sum]
  apply q0.sum_mem
  intro m _
  exact ql m (p m) (hp m) N

theorem three_conjectures :
    (∀ N, ∃ z : ℤ, OMA.S_oeis_a180654.egfCoefficient (fun _ => 2) N = z) ∧
    (∀ p : ℕ, 1 ≤ p → ∀ N, ∃ z : ℤ, OMA.S_oeis_a180654.egfCoefficient (fun _ => p) N = z) ∧
    (∀ N, ∃ z : ℤ, OMA.S_oeis_a180654.egfCoefficient id N = z) := by
  constructor
  · intro N
    obtain ⟨z,hz⟩ := qm (fun _ => 2) (by omega) N
    exact ⟨z,hz.symm⟩
  constructor
  · intro p hp N
    obtain ⟨z,hz⟩ := qm (fun _ => p) (by omega) N
    exact ⟨z,hz.symm⟩
  · intro N
    obtain ⟨z,hz⟩ := qm id (by intro m hm; exact hm) N
    exact ⟨z,hz.symm⟩

end OMA.P_oeis_a180654

theorem OMA.solution : type_of% @OMA.S_oeis_a180654.main := by
  exact OMA.P_oeis_a180654.three_conjectures
