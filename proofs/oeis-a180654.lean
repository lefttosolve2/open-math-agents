import OMAStatements.S_oeis_a180654

/-!
# Proof of A180654 integrality conjectures

We prove that for any exponent sequence `p : ℕ → ℕ` satisfying `1 ≤ p m` for all `m ≥ 1`,
every summand `(N! : ℚ) * coeff N (dividedPower (scaledLog m (p m)) m)` is an integer:
1. For `m ≥ 1, k ≥ 1, p ≥ 1`, `m ∣ k! * C(m, k)^p`.
2. From `P * derivative (logOf P) = derivative P`, strong induction shows
   `m ∣ k! * coeff k (logOf P)` for all `k ≥ 1`, so `k! * coeff k (scaledLog m p) ∈ ℤ`.
3. By induction on `r`, if `G` has zero constant term and integer EGF coefficients, then
   `dividedPower G r` also has integer EGF coefficients.
4. Summing over `m ∈ Finset.range (N + 1)` yields all three conjuncts of `main`.
-/

open scoped BigOperators PowerSeries
open PowerSeries Finset OMA.S_oeis_a180654

private lemma exists_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨za, hza⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨zs, hzs⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs]; push_cast; ring⟩

private lemma constantCoeff_binomialSeries (m p : ℕ) :
    constantCoeff (OMA.S_oeis_a180654.binomialSeries m p) = 1 := by
  unfold OMA.S_oeis_a180654.binomialSeries
  simp [PowerSeries.constantCoeff_mk]

private lemma egf_binomialSeries_int (m p k : ℕ) :
    ∃ d : ℤ, (k.factorial : ℚ) * coeff k (OMA.S_oeis_a180654.binomialSeries m p) = d := by
  unfold OMA.S_oeis_a180654.binomialSeries
  by_cases h : k ≤ m
  · refine ⟨(k.factorial * m.choose k ^ p : ℕ), ?_⟩
    simp [h]
  · refine ⟨0, ?_⟩
    simp [h]

private lemma egf_binomialSeries_dvd (m p k : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    ∃ c : ℤ, (k.factorial : ℚ) * coeff k (OMA.S_oeis_a180654.binomialSeries m p) = (m : ℚ) * c := by
  unfold OMA.S_oeis_a180654.binomialSeries
  by_cases hkm : k ≤ m
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hchoose : (k' + 1) * (m' + 1).choose (k' + 1) = (m' + 1) * m'.choose k' := by
      have h1 := Nat.add_one_mul_choose_eq m' k'
      linarith
    have hfac : (k' + 1).factorial * (m' + 1).choose (k' + 1) =
        (m' + 1) * (k'.factorial * m'.choose k') := by
      rw [Nat.factorial_succ]
      calc (k' + 1) * k'.factorial * (m' + 1).choose (k' + 1)
          = k'.factorial * ((k' + 1) * (m' + 1).choose (k' + 1)) := by ring
        _ = k'.factorial * ((m' + 1) * m'.choose k') := by rw [hchoose]
        _ = (m' + 1) * (k'.factorial * m'.choose k') := by ring
    refine ⟨(k'.factorial * m'.choose k' * (m' + 1).choose (k' + 1) ^ p' : ℕ), ?_⟩
    simp only [coeff_mk, if_pos hkm, pow_succ']
    have hfacQ : ((k' + 1).factorial : ℚ) * ((m' + 1).choose (k' + 1) : ℚ) =
        ((m' + 1 : ℕ) : ℚ) * ((k'.factorial * m'.choose k' : ℕ) : ℚ) := by
      exact_mod_cast hfac
    push_cast
    calc ((k' + 1).factorial : ℚ) *
            (((m' + 1).choose (k' + 1) : ℚ) * ((m' + 1).choose (k' + 1) : ℚ) ^ p')
        = (((k' + 1).factorial : ℚ) * ((m' + 1).choose (k' + 1) : ℚ)) *
            ((m' + 1).choose (k' + 1) : ℚ) ^ p' := by ring
      _ = (((m' + 1 : ℕ) : ℚ) * ((k'.factorial * m'.choose k' : ℕ) : ℚ)) *
            ((m' + 1).choose (k' + 1) : ℚ) ^ p' := by rw [hfacQ]
      _ = ((m' : ℚ) + 1) *
            ((k'.factorial : ℚ) * (m'.choose k' : ℚ) * ((m' + 1).choose (k' + 1) : ℚ) ^ p') := by
          push_cast; ring
  · refine ⟨0, ?_⟩
    simp [hkm]

private lemma one_add_X_mul_deriv_log :
    (1 + X : ℚ⟦X⟧) * d⁄dX ℚ (PowerSeries.log ℚ) = 1 := by
  rw [PowerSeries.deriv_log]
  ext n
  cases n with
  | zero =>
    simp [add_mul]
  | succ n =>
    simp [add_mul, pow_succ]

private lemma mul_derivative_logOf (P : PowerSeries ℚ) (hP : constantCoeff P = 1) :
    P * d⁄dX ℚ (PowerSeries.logOf P) = d⁄dX ℚ P := by
  have hsub : PowerSeries.HasSubst (P - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, map_one, hP, sub_self])
  have hinv : P * (d⁄dX ℚ (PowerSeries.log ℚ)).subst (P - 1) = 1 := by
    have h := congrArg (PowerSeries.substAlgHom hsub) one_add_X_mul_deriv_log
    simp only [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom hsub,
      PowerSeries.subst_X hsub, add_sub_cancel] at h
    exact h
  have hderiv : d⁄dX ℚ (PowerSeries.logOf P) =
      (d⁄dX ℚ (PowerSeries.log ℚ)).subst (P - 1) * d⁄dX ℚ P := by
    rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hsub]
    simp [map_sub]
  rw [hderiv, ← mul_assoc, hinv, one_mul]

private lemma egf_logOf_dvd (m p : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ c : ℤ, (k.factorial : ℚ) *
        coeff k (PowerSeries.logOf (OMA.S_oeis_a180654.binomialSeries m p)) = (m : ℚ) * c := by
  set P := OMA.S_oeis_a180654.binomialSeries m p
  set L := PowerSeries.logOf P
  have hP0 : constantCoeff P = 1 := constantCoeff_binomialSeries m p
  have hdiff : P * d⁄dX ℚ L = d⁄dX ℚ P := mul_derivative_logOf P hP0
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hcoeff := congrArg (coeff n) hdiff
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    have hcoeff_rev :
        ∑ i ∈ range (n + 1), coeff (n - i) P * coeff i (d⁄dX ℚ L) =
          ((n + 1 : ℕ) : ℚ) * coeff (n + 1) P := by
      have hswap :
          ∑ i ∈ range (n + 1), coeff (n - i) P * coeff i (d⁄dX ℚ L) =
            ∑ i ∈ range (n + 1), coeff i P * coeff (n - i) (d⁄dX ℚ L) := by
        rw [← Finset.sum_range_reflect (fun i => coeff i P * coeff (n - i) (d⁄dX ℚ L)) (n + 1)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        simp [Nat.sub_sub_self hin]
      rw [hswap]
      simpa [mul_comm, Nat.cast_add, Nat.cast_one] using hcoeff
    have hsum_split :
        ∑ i ∈ range (n + 1), coeff (n - i) P * coeff i (d⁄dX ℚ L) =
          (∑ i ∈ range n, coeff (n - i) P * (((i + 1 : ℕ) : ℚ) * coeff (i + 1) L)) +
            ((n + 1 : ℕ) : ℚ) * coeff (n + 1) L := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hP0, one_mul,
        PowerSeries.coeff_derivative]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      · push_cast; ring
    rw [hsum_split] at hcoeff_rev
    have hmain :
        ((n + 1).factorial : ℚ) * coeff (n + 1) L =
          ((n + 1).factorial : ℚ) * coeff (n + 1) P -
            ∑ i ∈ range n, (n.choose i : ℚ) * (((n - i).factorial : ℚ) * coeff (n - i) P) *
              (((i + 1).factorial : ℚ) * coeff (i + 1) L) := by
      have hmul := congrArg (fun x : ℚ => (n.factorial : ℚ) * x) hcoeff_rev
      rw [mul_add, Finset.mul_sum] at hmul
      have hfac_n : (n.factorial : ℚ) * ((n + 1 : ℕ) : ℚ) = ((n + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hterm :
          ∑ i ∈ range n, (n.factorial : ℚ) *
              (coeff (n - i) P * (((i + 1 : ℕ) : ℚ) * coeff (i + 1) L)) =
            ∑ i ∈ range n, (n.choose i : ℚ) * (((n - i).factorial : ℚ) * coeff (n - i) P) *
              (((i + 1).factorial : ℚ) * coeff (i + 1) L) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
        have hch : (n.factorial : ℚ) =
            (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hin).symm
        have hfi : (i.factorial : ℚ) * ((i + 1 : ℕ) : ℚ) = ((i + 1).factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        calc (n.factorial : ℚ) * (coeff (n - i) P * (((i + 1 : ℕ) : ℚ) * coeff (i + 1) L))
            = (n.choose i : ℚ) * ((n - i).factorial : ℚ) * coeff (n - i) P *
                (((i.factorial : ℚ) * ((i + 1 : ℕ) : ℚ)) * coeff (i + 1) L) := by
              rw [hch]; ring
          _ = (n.choose i : ℚ) * (((n - i).factorial : ℚ) * coeff (n - i) P) *
                (((i + 1).factorial : ℚ) * coeff (i + 1) L) := by
              rw [hfi]; ring
      rw [hterm] at hmul
      have h1 : (n.factorial : ℚ) * (((n + 1 : ℕ) : ℚ) * coeff (n + 1) L) =
          ((n + 1).factorial : ℚ) * coeff (n + 1) L := by
        rw [← mul_assoc, hfac_n]
      have h2 : (n.factorial : ℚ) * (((n + 1 : ℕ) : ℚ) * coeff (n + 1) P) =
          ((n + 1).factorial : ℚ) * coeff (n + 1) P := by
        rw [← mul_assoc, hfac_n]
      rw [h1, h2] at hmul
      linarith
    obtain ⟨cP, hcP⟩ := egf_binomialSeries_dvd m p (n + 1) hm hp (Nat.succ_pos n)
    have hsum_dvd : ∃ cS : ℤ,
        (∑ i ∈ range n, (n.choose i : ℚ) * (((n - i).factorial : ℚ) * coeff (n - i) P) *
          (((i + 1).factorial : ℚ) * coeff (i + 1) L)) = (m : ℚ) * cS := by
      have hterms : ∀ i ∈ range n, ∃ ci : ℤ,
          (n.choose i : ℚ) * (((n - i).factorial : ℚ) * coeff (n - i) P) *
            (((i + 1).factorial : ℚ) * coeff (i + 1) L) = (m : ℚ) * ci := by
        intro i hi
        have hin : i + 1 < n + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hi)
        obtain ⟨di, hdi⟩ := egf_binomialSeries_int m p (n - i)
        obtain ⟨ci, hci⟩ := ih (i + 1) hin (Nat.succ_pos i)
        refine ⟨(n.choose i : ℤ) * di * ci, ?_⟩
        rw [hdi, hci]
        push_cast
        ring
      choose f hf using hterms
      have hS := exists_int_sum (range n) (fun i => if hi : i ∈ range n then (f i hi : ℚ) else 0)
        (fun i hi => ⟨f i hi, by simp [hi]⟩)
      obtain ⟨cS, hcS⟩ := hS
      refine ⟨cS, ?_⟩
      calc ∑ i ∈ range n, (n.choose i : ℚ) * (((n - i).factorial : ℚ) * coeff (n - i) P) *
              (((i + 1).factorial : ℚ) * coeff (i + 1) L)
          = ∑ i ∈ range n, (m : ℚ) * (if hi : i ∈ range n then (f i hi : ℚ) else 0) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [hi, hf i hi]
        _ = (m : ℚ) * ∑ i ∈ range n, (if hi : i ∈ range n then (f i hi : ℚ) else 0) := by
            rw [Finset.mul_sum]
        _ = (m : ℚ) * cS := by rw [hcS]
    obtain ⟨cS, hcS⟩ := hsum_dvd
    refine ⟨cP - cS, ?_⟩
    rw [hmain, hcP, hcS]
    push_cast
    ring

private lemma constantCoeff_scaledLog (m p : ℕ) :
    constantCoeff (scaledLog m p) = 0 := by
  have hP0 : constantCoeff (OMA.S_oeis_a180654.binomialSeries m p) = 1 :=
    constantCoeff_binomialSeries m p
  simp [scaledLog, PowerSeries.constantCoeff_logOf hP0]

private lemma egf_scaledLog_int (m p : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) (k : ℕ) :
    ∃ z : ℤ, (k.factorial : ℚ) * coeff k (scaledLog m p) = z := by
  cases k with
  | zero =>
    refine ⟨0, ?_⟩
    simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_scaledLog]
  | succ n =>
    obtain ⟨c, hc⟩ := egf_logOf_dvd m p hm hp (n + 1) (Nat.succ_pos n)
    refine ⟨c, ?_⟩
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    simp only [scaledLog, PowerSeries.coeff_C_mul]
    calc ((n + 1).factorial : ℚ) *
            ((m : ℚ)⁻¹ * coeff (n + 1) (PowerSeries.logOf (OMA.S_oeis_a180654.binomialSeries m p)))
        = (m : ℚ)⁻¹ * (((n + 1).factorial : ℚ) *
            coeff (n + 1) (PowerSeries.logOf (OMA.S_oeis_a180654.binomialSeries m p))) := by ring
      _ = (m : ℚ)⁻¹ * ((m : ℚ) * c) := by rw [hc]
      _ = c := by field_simp [hm0]

private lemma derivative_dividedPower (G : PowerSeries ℚ) (r : ℕ) :
    d⁄dX ℚ (dividedPower G (r + 1)) = d⁄dX ℚ G * dividedPower G r := by
  unfold dividedPower
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero,
      add_zero, PowerSeries.derivative_pow]
  have hfac : (((r + 1).factorial : ℚ)⁻¹) * ((r + 1 : ℕ) : ℚ) = (r.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ]
    have hr : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hrf : (r.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hr, hrf]
  calc C (((r + 1).factorial : ℚ)⁻¹) *
          (((r + 1 : ℕ) : PowerSeries ℚ) * G ^ r * d⁄dX ℚ G)
      = C ((((r + 1).factorial : ℚ)⁻¹) * ((r + 1 : ℕ) : ℚ)) * G ^ r * d⁄dX ℚ G := by
        rw [map_mul, map_natCast]; ring
    _ = C ((r.factorial : ℚ)⁻¹) * G ^ r * d⁄dX ℚ G := by rw [hfac]
    _ = d⁄dX ℚ G * (C ((r.factorial : ℚ)⁻¹) * G ^ r) := by ring

private lemma egf_dividedPower_int (G : PowerSeries ℚ)
    (hG0 : constantCoeff G = 0)
    (hG : ∀ k : ℕ, ∃ z : ℤ, (k.factorial : ℚ) * coeff k G = z) :
    ∀ r N : ℕ, ∃ z : ℤ, (N.factorial : ℚ) * coeff N (dividedPower G r) = z := by
  intro r
  induction r with
  | zero =>
    intro N
    cases N with
    | zero => exact ⟨1, by simp [dividedPower]⟩
    | succ n => exact ⟨0, by simp [dividedPower]⟩
  | succ r ih =>
    intro N
    cases N with
    | zero =>
      refine ⟨0, ?_⟩
      simp [dividedPower, PowerSeries.coeff_zero_eq_constantCoeff, hG0]
    | succ n =>
      have hderiv := congrArg (coeff n) (derivative_dividedPower G r)
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hderiv
      have hderiv' :
          ((n + 1 : ℕ) : ℚ) * coeff (n + 1) (dividedPower G (r + 1)) =
            ∑ i ∈ range (n + 1), coeff i (d⁄dX ℚ G) * coeff (n - i) (dividedPower G r) := by
        simpa [mul_comm, Nat.cast_add, Nat.cast_one] using hderiv
      have hfac_n : (n.factorial : ℚ) * ((n + 1 : ℕ) : ℚ) = ((n + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have heq :
          ((n + 1).factorial : ℚ) * coeff (n + 1) (dividedPower G (r + 1)) =
            ∑ i ∈ range (n + 1), (n.choose i : ℚ) *
              (((i + 1).factorial : ℚ) * coeff (i + 1) G) *
              (((n - i).factorial : ℚ) * coeff (n - i) (dividedPower G r)) := by
        calc ((n + 1).factorial : ℚ) * coeff (n + 1) (dividedPower G (r + 1))
            = (n.factorial : ℚ) * (((n + 1 : ℕ) : ℚ) * coeff (n + 1) (dividedPower G (r + 1))) := by
              rw [← mul_assoc, hfac_n]
          _ = (n.factorial : ℚ) *
                ∑ i ∈ range (n + 1), coeff i (d⁄dX ℚ G) * coeff (n - i) (dividedPower G r) := by
              rw [hderiv']
          _ = ∑ i ∈ range (n + 1), (n.factorial : ℚ) *
                ((((i + 1 : ℕ) : ℚ) * coeff (i + 1) G) * coeff (n - i) (dividedPower G r)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [PowerSeries.coeff_derivative]
              push_cast; ring
          _ = ∑ i ∈ range (n + 1), (n.choose i : ℚ) *
                (((i + 1).factorial : ℚ) * coeff (i + 1) G) *
                (((n - i).factorial : ℚ) * coeff (n - i) (dividedPower G r)) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
              have hch : (n.factorial : ℚ) =
                  (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) := by
                exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hin).symm
              have hfi : (i.factorial : ℚ) * ((i + 1 : ℕ) : ℚ) = ((i + 1).factorial : ℚ) := by
                rw [Nat.factorial_succ]; push_cast; ring
              calc (n.factorial : ℚ) *
                      ((((i + 1 : ℕ) : ℚ) * coeff (i + 1) G) * coeff (n - i) (dividedPower G r))
                  = (n.choose i : ℚ) * (((i.factorial : ℚ) * ((i + 1 : ℕ) : ℚ)) * coeff (i + 1) G) *
                      (((n - i).factorial : ℚ) * coeff (n - i) (dividedPower G r)) := by
                    rw [hch]; ring
                _ = (n.choose i : ℚ) * (((i + 1).factorial : ℚ) * coeff (i + 1) G) *
                      (((n - i).factorial : ℚ) * coeff (n - i) (dividedPower G r)) := by
                    rw [hfi]
      rw [heq]
      refine exists_int_sum (range (n + 1)) _ fun i _ => ?_
      obtain ⟨z1, hz1⟩ := hG (i + 1)
      obtain ⟨z2, hz2⟩ := ih (n - i)
      refine ⟨(n.choose i : ℤ) * z1 * z2, ?_⟩
      rw [hz1, hz2]
      push_cast
      ring

private lemma egfCoefficient_int (p : ℕ → ℕ) (hp : ∀ m, 1 ≤ m → 1 ≤ p m) (N : ℕ) :
    ∃ z : ℤ, egfCoefficient p N = z := by
  unfold egfCoefficient
  rw [Finset.mul_sum]
  refine exists_int_sum (range (N + 1)) _ fun m _ => ?_
  cases m with
  | zero =>
    cases N with
    | zero => exact ⟨1, by simp [dividedPower]⟩
    | succ n => exact ⟨0, by simp [dividedPower]⟩
  | succ m' =>
    exact egf_dividedPower_int (scaledLog (m' + 1) (p (m' + 1)))
      (constantCoeff_scaledLog (m' + 1) (p (m' + 1)))
      (egf_scaledLog_int (m' + 1) (p (m' + 1)) (Nat.succ_pos m') (hp (m' + 1) (Nat.succ_pos m')))
      (m' + 1) N

theorem OMA.solution : type_of% @OMA.S_oeis_a180654.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact egfCoefficient_int (fun _ => 2) (fun _ _ => by omega)
  · intro p hp
    exact egfCoefficient_int (fun _ => p) (fun _ _ => hp)
  · exact egfCoefficient_int id (fun _ hm => hm)
