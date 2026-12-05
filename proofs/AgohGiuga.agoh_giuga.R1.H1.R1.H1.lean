import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H1_R1
import Mathlib


/-- Sum of `l`-th powers of the nonzero residues mod a prime `p`. -/
lemma q1 (p : ℕ) [Fact p.Prime] (l : ℕ) :
    (∑ v ∈ Finset.Ioo 0 p, (v : ZMod p) ^ l) = if (p - 1) ∣ l then -1 else 0 := by
  have z11 : (∑ v ∈ Finset.Ioo 0 p, (v : ZMod p) ^ l) = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ l :=
    Finset.sum_bij'
      (fun v hv => Units.mk0 (v : ZMod p) (mt (ZMod.natCast_eq_zero_iff v p).mp
        (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ioo.mp hv).1 (Finset.mem_Ioo.mp hv).2)))
      (fun u _ => (u : ZMod p).val)
      (fun _ _ => Finset.mem_univ _)
      (fun u _ => Finset.mem_Ioo.mpr
        ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr u.ne_zero), ZMod.val_lt _⟩)
      (fun v hv => by simp [ZMod.val_cast_of_lt (Finset.mem_Ioo.mp hv).2])
      (fun u _ => Units.ext (ZMod.natCast_zmod_val _))
      (fun _ _ => rfl)
  rw [z11, FiniteField.sum_pow_units, ZMod.card]

lemma q2 (p n m : ℕ) (hm : m ≠ 0) :
    (∑ i ∈ Finset.Ioo 0 n, (i : ZMod p) ^ m) = ∑ i ∈ Finset.range n, (i : ZMod p) ^ m := by
  apply Finset.sum_subset
  · intro x hx
    exact Finset.mem_range.mpr (Finset.mem_Ioo.mp hx).2
  · intro x hx z32
    have z33 : x = 0 := by
      by_contra h0
      exact z32 (Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero h0, Finset.mem_range.mp hx⟩)
    rw [z33, Nat.cast_zero, zero_pow hm]

lemma q3 (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : m ≠ 0) (t : ℕ) :
    (∑ i ∈ Finset.range (p * t), (i : ZMod p) ^ m) =
      (t : ZMod p) * (if (p - 1) ∣ m then -1 else 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have h : ∀ x ∈ Finset.range p, ((p * t + x : ℕ) : ZMod p) ^ m = (x : ZMod p) ^ m := by
      intro x _
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [Finset.sum_congr rfl h, ← q2 p p m hm, q1 p m]
    push_cast
    ring

/-- Lemma G: the power sum `∑_{0<i<n} i^m` modulo a prime `p ∣ n`. -/
lemma q4 (p : ℕ) [Fact p.Prime] (n m : ℕ) (hm : m ≠ 0) (z2 : p ∣ n) :
    ((∑ i ∈ Finset.Ioo 0 n, i ^ m : ℕ) : ZMod p) =
      ((n / p : ℕ) : ZMod p) * (if (p - 1) ∣ m then -1 else 0) := by
  obtain ⟨t, rfl⟩ := z2
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Nat.mul_div_cancel_left t hp, Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [q2 p (p * t) m hm]
  exact q3 p m hm t

lemma q5 (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (q : ℕ) (hq : q ∈ P) :
    ¬ q ∣ ∏ r ∈ P.erase q, r := by
  intro hd
  obtain ⟨r, hr, z29⟩ := ((hP q hq).prime.dvd_finsetProd_iff (fun r => r)).mp hd
  rw [Finset.mem_erase] at hr
  exact hr.1 (((Nat.prime_dvd_prime_iff_eq (hP q hq) (hP r hr.2)).mp z29).symm)

lemma q6 (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (p : ℕ) (hp : p.Prime)
    (h : p ∣ ∏ r ∈ P, r) : p ∈ P := by
  obtain ⟨r, hr, z28⟩ := (hp.prime.dvd_finsetProd_iff (fun r => r)).mp h
  have z17 : p = r := (Nat.prime_dvd_prime_iff_eq hp (hP r hr)).mp z28
  rw [z17]
  exact hr

lemma q7 (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (p : ℕ) (hp : p.Prime) :
    ¬ p * p ∣ ∏ r ∈ P, r := by
  intro h
  have z0 : p ∈ P := q6 P hP p hp ((dvd_mul_right p p).trans h)
  have z4 : p * ∏ s ∈ P.erase p, s = ∏ s ∈ P, s := Finset.mul_prod_erase P (fun s => s) z0
  rw [← z4] at h
  exact q5 P hP p z0 ((Nat.mul_dvd_mul_iff_left hp.pos).mp h)

lemma q8 (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (n : ℕ)
    (h : n ∣ ∏ r ∈ P, r) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp z27
  exact q7 P hP p hp (z27.trans h)

lemma q9 (P : Finset ℕ) (q : ℕ) (hq : q ∈ P) :
    (q : ℤ) ∣ (∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) - ((∏ s ∈ P.erase q, s : ℕ) : ℤ) := by
  have h2 : (q : ℤ) ∣ ∑ r ∈ P.erase q, ((∏ s ∈ P.erase r, s : ℕ) : ℤ) := by
    apply Finset.dvd_sum
    intro r hr
    rw [Finset.mem_erase] at hr
    exact Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem (fun s => s) (Finset.mem_erase.mpr ⟨hr.1.symm, hq⟩))
  have h3 : ((∏ s ∈ P.erase q, s : ℕ) : ℤ) + ∑ r ∈ P.erase q, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)
      = ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ) :=
    Finset.add_sum_erase P (fun r => ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) hq
  have h4 : (∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) - ((∏ s ∈ P.erase q, s : ℕ) : ℤ)
      = ∑ r ∈ P.erase q, ((∏ s ∈ P.erase r, s : ℕ) : ℤ) := by
    linarith
  rw [h4]
  exact h2

lemma q10 (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (I : ℤ) (q : ℕ) (hq : q ∈ P) :
    ¬ (q : ℤ) ∣ ((∏ r ∈ P, r : ℕ) : ℤ) * I - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ) := by
  intro hd
  have h1 : (q : ℤ) ∣ ((∏ r ∈ P, r : ℕ) : ℤ) * I :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun r => r) hq)) I
  have h2 := q9 P q hq
  have h4 : (q : ℤ) ∣ ((∏ s ∈ P.erase q, s : ℕ) : ℤ) := by
    have e : ((∏ s ∈ P.erase q, s : ℕ) : ℤ) =
        ((∏ r ∈ P, r : ℕ) : ℤ) * I
          - (((∏ r ∈ P, r : ℕ) : ℤ) * I - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ))
          - ((∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) - ((∏ s ∈ P.erase q, s : ℕ) : ℤ)) := by
      ring
    rw [e]
    exact dvd_sub (dvd_sub h1 hd) h2
  exact q5 P hP q hq (Int.natCast_dvd_natCast.mp h4)

lemma q11 (P : Finset ℕ) (I : ℤ) (B : ℚ) (hB : B + ∑ q ∈ P, (1 : ℚ) / q = I)
    (hP : ∀ q ∈ P, q.Prime) :
    B = ((((∏ r ∈ P, r : ℕ) : ℤ) * I - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ) : ℤ) : ℚ)
      / (((∏ r ∈ P, r : ℕ) : ℤ) : ℚ) := by
  have hM : ((∏ r ∈ P, r : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun r hr => (hP r hr).ne_zero))
  have z7 : ∀ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℚ)
      = ((∏ r ∈ P, r : ℕ) : ℚ) * ((1 : ℚ) / r) := by
    intro r hr
    have z30 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hP r hr).ne_zero
    have h1 : ((∏ r ∈ P, r : ℕ) : ℚ) = (r : ℚ) * ((∏ s ∈ P.erase r, s : ℕ) : ℚ) := by
      exact_mod_cast (Finset.mul_prod_erase P (fun s => s) hr).symm
    rw [h1, mul_one_div, mul_div_cancel_left₀ _ z30]
  have z18 : ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℚ)
      = ((∏ r ∈ P, r : ℕ) : ℚ) * ∑ r ∈ P, (1 : ℚ) / r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl z7
  have hA : ((((∏ r ∈ P, r : ℕ) : ℤ) * I - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ) : ℤ) : ℚ)
      = ((∏ r ∈ P, r : ℕ) : ℚ) * B := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    rw [z18]
    linear_combination (-((∏ r ∈ P, r : ℕ) : ℚ)) * hB
  rw [Int.cast_natCast, eq_div_iff hM, hA]
  ring

/-- von Staudt-Clausen consequence: numerator and denominator of `B`. -/
lemma q12 (P : Finset ℕ) (I : ℤ) (B : ℚ) (hB : B + ∑ q ∈ P, (1 : ℚ) / q = I)
    (hP : ∀ q ∈ P, q.Prime) :
    B.num = ((∏ r ∈ P, r : ℕ) : ℤ) * I - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ) ∧
    (B.den : ℤ) = ((∏ r ∈ P, r : ℕ) : ℤ) := by
  have z5 : (0 : ℤ) < ((∏ r ∈ P, r : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (Finset.prod_pos (fun r hr => (hP r hr).pos))
  have z3 : Nat.Coprime
      (((∏ r ∈ P, r : ℕ) : ℤ) * I - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)).natAbs
      (((∏ r ∈ P, r : ℕ) : ℤ)).natAbs := by
    rw [Int.natAbs_natCast, Nat.coprime_prod_right_iff]
    intro q hq
    rw [Nat.coprime_comm, (hP q hq).coprime_iff_not_dvd, ← Int.natCast_dvd]
    exact q10 P hP I q hq
  rw [q11 P I B hB hP]
  exact ⟨Rat.num_div_eq_of_coprime z5 z3, Rat.den_div_eq_of_coprime z5 z3⟩

lemma q13 (P : Finset ℕ) (I : ℤ) (M' p t : ℕ) (hp : p.Prime) (z0 : p ∈ P)
    (z1 : ∏ r ∈ P, r = p * t * M') :
    (((∏ r ∈ P, r : ℕ) : ℤ) * I - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) + (M' : ℤ)
      = ((∏ r ∈ P, r : ℕ) : ℤ) * I
        - ((∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) - ((∏ s ∈ P.erase p, s : ℕ) : ℤ))
        - (M' : ℤ) * ((t : ℤ) - 1) := by
  have z4 : p * ∏ s ∈ P.erase p, s = ∏ s ∈ P, s := Finset.mul_prod_erase P (fun s => s) z0
  have h4 : ∏ s ∈ P.erase p, s = t * M' := by
    have h5 : p * ∏ s ∈ P.erase p, s = p * (t * M') := by
      rw [z4, z1, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp.pos h5
  have z21 : ((∏ s ∈ P.erase p, s : ℕ) : ℤ) = (t : ℤ) * (M' : ℤ) := by
    exact_mod_cast h4
  rw [z21]
  ring

/-- If `p` divides `A + M'` (with `∏ P = p * t * M'`) then `p ∈ P` and `t ≡ 1 (mod p)`. -/
lemma q14 (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (I : ℤ) (M' p t : ℕ) (hp : p.Prime)
    (z1 : ∏ r ∈ P, r = p * t * M')
    (hd : (p : ℤ) ∣ (((∏ r ∈ P, r : ℕ) : ℤ) * I
      - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) + (M' : ℤ)) :
    p ∈ P ∧ (t : ZMod p) = 1 := by
  have z9 : p ∣ ∏ r ∈ P, r := by
    rw [z1, mul_assoc]
    exact dvd_mul_right p _
  have z0 : p ∈ P := q6 P hP p hp z9
  refine ⟨z0, ?_⟩
  have h1 : (p : ℤ) ∣ ((∏ r ∈ P, r : ℕ) : ℤ) * I :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr z9) I
  have h2 := q9 P p z0
  rw [q13 P I M' p t hp z0 z1] at hd
  have h3 : (p : ℤ) ∣ (M' : ℤ) * ((t : ℤ) - 1) := (dvd_sub_right (dvd_sub h1 h2)).mp hd
  have z14 : ¬ (p : ℤ) ∣ (M' : ℤ) := by
    intro h
    obtain ⟨w, hw⟩ := Int.natCast_dvd_natCast.mp h
    apply q7 P hP p hp
    rw [z1, hw]
    exact ⟨t * w, by ring⟩
  have h4 : (p : ℤ) ∣ (t : ℤ) - 1 :=
    ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h3).resolve_left z14
  have h0 : (((t : ℤ) - 1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h4
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_one] at h0
  exact sub_eq_zero.mp h0

lemma q15 (n m : ℕ) (hn0 : n ≠ 0) (hm : m ≠ 0) (P : Finset ℕ) (I z : ℤ)
    (hz : (n : ℤ) * (((∏ r ∈ P, r : ℕ) : ℤ) * I
        - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) + ((∏ r ∈ P, r : ℕ) : ℤ)
      = z * (n : ℤ) ^ 2)
    (hP : ∀ q ∈ P, q.Prime) (hPm : ∀ q ∈ P, (q - 1) ∣ m) :
    n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ m := by
  have z26 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have z8 : n ∣ ∏ r ∈ P, r := by
    apply Int.natCast_dvd_natCast.mp
    exact ⟨z * n - (((∏ r ∈ P, r : ℕ) : ℤ) * I
      - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)), by linear_combination hz⟩
  have z31 : Squarefree n := q8 P hP n z8
  obtain ⟨M', z1⟩ := z8
  have z25 : ((∏ r ∈ P, r : ℕ) : ℤ) = (n : ℤ) * (M' : ℤ) := by
    exact_mod_cast z1
  have z22 : (((∏ r ∈ P, r : ℕ) : ℤ) * I
      - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) + (M' : ℤ) = z * (n : ℤ) := by
    have hh : (n : ℤ) * ((((∏ r ∈ P, r : ℕ) : ℤ) * I
        - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) + (M' : ℤ)) = (n : ℤ) * (z * (n : ℤ)) := by
      linear_combination hz - z25
    exact Int.eq_of_mul_eq_mul_left z26 hh
  have z6 : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ m := by
    intro p hp z2
    have : Fact p.Prime := ⟨hp⟩
    have z10 : ∏ r ∈ P, r = p * (n / p) * M' := by
      rw [Nat.mul_div_cancel' z2]
      exact z1
    have hd : (p : ℤ) ∣ (((∏ r ∈ P, r : ℕ) : ℤ) * I
        - ∑ r ∈ P, ((∏ s ∈ P.erase r, s : ℕ) : ℤ)) + (M' : ℤ) := by
      rw [z22]
      exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr z2) z
    obtain ⟨z0, ht⟩ := q14 P hP I M' p (n / p) hp z10 hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, q4 p n m hm z2,
      if_pos (hPm p z0), ht]
    ring
  have h1 : ∏ p ∈ n.primeFactors, p ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ m :=
    Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => z6 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  rwa [Nat.prod_primeFactors_of_squarefree z31] at h1

lemma q16 (n k : ℕ) (hnk : n = 2 * k + 1) (hk : 1 ≤ k)
    (h : ∃ z : ℤ, (n : ℤ) * (bernoulli' (2 * k)).num + ((bernoulli' (2 * k)).den : ℤ)
      = z * (n : ℤ) ^ 2) :
    n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (2 * k) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  have z24 : bernoulli (2 * k) = bernoulli' (2 * k) :=
    bernoulli_eq_bernoulli'_of_ne_one (by omega)
  rw [z24] at hI
  obtain ⟨z15, z12⟩ := q12 _ I _ hI.symm (fun q hq => (Finset.mem_filter.mp hq).2.1)
  rw [z15, z12] at hz
  exact q15 n (2 * k) (by omega) (by omega) _ I z hz
    (fun q hq => (Finset.mem_filter.mp hq).2.1) (fun q hq => (Finset.mem_filter.mp hq).2.2)

lemma q17 (n : ℕ) (hn : 2 ≤ n) (h2 : 2 ∣ n)
    (h : ∃ z : ℤ, (n : ℤ) * (bernoulli' (n - 1)).num + ((bernoulli' (n - 1)).den : ℤ)
      = z * (n : ℤ) ^ 2) :
    n = 2 := by
  by_contra hne
  obtain ⟨z, hz⟩ := h
  have z16 : Odd (n - 1) := by
    obtain ⟨c, hc⟩ := h2
    exact ⟨c - 1, by omega⟩
  have z23 : bernoulli' (n - 1) = 0 := bernoulli'_eq_zero_of_odd z16 (by omega)
  have z20 : (0 : ℚ).num = 0 := rfl
  have z19 : (0 : ℚ).den = 1 := rfl
  rw [z23, z20, z19, Nat.cast_one] at hz
  have z13 : (n : ℤ) ∣ 1 := ⟨z * n, by linear_combination hz⟩
  have z34 : (n : ℤ) ≤ 1 := Int.le_of_dvd one_pos z13
  omega

lemma q18 : (2 : ℕ) ∣ 1 + ∑ i ∈ Finset.Ioo (0 : ℕ) 2, i ^ (2 - 1) := by
  have hI : Finset.Ioo (0 : ℕ) 2 = {1} := by
    ext x
    simp only [Finset.mem_Ioo, Finset.mem_singleton]
    constructor <;> intro hx <;> omega
  rw [hI, Finset.sum_singleton]
  decide


theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1.H1 := by
  intro n hn h
  have h' : ∃ k : ℤ, (n : ℤ) * (bernoulli' (n - 1)).num + ((bernoulli' (n - 1)).den : ℤ)
      = k * (n : ℤ) ^ 2 := h
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h2 : n = 2 := q17 n hn ⟨r, by omega⟩ h'
    subst h2
    exact q18
  · have z1 : 1 ≤ r := by omega
    have z0 : n - 1 = 2 * r := by omega
    rw [z0] at h' ⊢
    exact q16 n r hr z1 h'
