import OMAStatements.S_mo_213076

open Polynomial

lemma mo213076_binom_plus_ext (y : ℂ) (k : ℕ) :
    (1 + y) ^ k = ∑ m ∈ Finset.range (2 * k + 1), (k.choose m : ℂ) * y ^ m := by
  have hplus : (1 + y) ^ k = ∑ m ∈ Finset.range (k + 1), (k.choose m : ℂ) * y ^ m := by
    rw [add_comm (1 : ℂ) y, add_pow y 1 k]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp
    ring
  rw [hplus]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x hxbig hxnot
    rw [Finset.mem_range] at hxbig hxnot
    have hklt : k < x := by omega
    rw [Nat.choose_eq_zero_of_lt hklt, Nat.cast_zero, zero_mul]

lemma mo213076_binom_minus_ext (y : ℂ) (k : ℕ) :
    (1 - y) ^ k = ∑ m ∈ Finset.range (2 * k + 1), (k.choose m : ℂ) * (-y) ^ m := by
  have hminus : (1 - y) ^ k = ∑ m ∈ Finset.range (k + 1), (k.choose m : ℂ) * (-y) ^ m := by
    rw [show (1 : ℂ) - y = -y + 1 by ring, add_pow (-y) 1 k]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp
    ring
  rw [hminus]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x hxbig hxnot
    rw [Finset.mem_range] at hxbig hxnot
    have hklt : k < x := by omega
    rw [Nat.choose_eq_zero_of_lt hklt, Nat.cast_zero, zero_mul]

lemma mo213076_twice_sum_even_binomial (y : ℂ) (k : ℕ) :
    (2 : ℂ) * (∑ i ∈ Finset.range (k + 1), (k.choose (2 * i) : ℂ) * y ^ (2 * i)) =
      (1 + y) ^ k + (1 - y) ^ k := by
  rw [mo213076_binom_plus_ext y k, mo213076_binom_minus_ext y k]
  rw [← Finset.sum_add_distrib]
  have hcomb :
      (∑ m ∈ Finset.range (2 * k + 1),
          ((k.choose m : ℂ) * y ^ m + (k.choose m : ℂ) * (-y) ^ m)) =
        ∑ m ∈ Finset.range (2 * k + 1), (k.choose m : ℂ) * y ^ m * (1 + (-1 : ℂ) ^ m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [neg_pow]
    ring
  rw [hcomb]
  rw [Finset.mul_sum]
  have hbij :
      (∑ i ∈ Finset.range (k + 1), (2 : ℂ) * ((k.choose (2 * i) : ℂ) * y ^ (2 * i))) =
        ∑ m ∈ (Finset.range (2 * k + 1)).filter Even,
          (k.choose m : ℂ) * y ^ m * (1 + (-1 : ℂ) ^ m) := by
    refine Finset.sum_bij (fun i hi => 2 * i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_range] at hi
      constructor
      · omega
      · exact even_two_mul i
    · intro a₁ ha₁ a₂ ha₂ h
      omega
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_range] at hb
      obtain ⟨hbR, hbE⟩ := hb
      obtain ⟨a, rfl⟩ := even_iff_exists_two_mul.mp hbE
      refine ⟨a, ?_, rfl⟩
      rw [Finset.mem_range]
      omega
    · intro i hi
      have hp : (-1 : ℂ) ^ (2 * i) = 1 := (even_two_mul i).neg_one_pow
      rw [hp]
      ring
  rw [hbij]
  apply Finset.sum_filter_of_ne
  intro m hm hne
  by_contra heven
  have hodd : Odd m := Nat.not_even_iff_odd.mp heven
  have hp : (-1 : ℂ) ^ m = -1 := hodd.neg_one_pow
  apply hne
  rw [hp]
  ring

lemma mo213076_ipow_even (x : ℂ) (i : ℕ) :
    (Complex.I * x) ^ (2 * i) = (-1 : ℂ) ^ i * x ^ (2 * i) := by
  calc
    (Complex.I * x) ^ (2 * i) = ((Complex.I * x) ^ 2) ^ i := by rw [pow_mul]
    _ = (-(x ^ 2)) ^ i := by
        rw [mul_pow, Complex.I_sq]
        ring
    _ = (-1 : ℂ) ^ i * (x ^ 2) ^ i := by rw [neg_pow]
    _ = (-1 : ℂ) ^ i * x ^ (2 * i) := by rw [← pow_mul]

lemma mo213076_alternating_even_binomial (x : ℂ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * x ^ (2 * i)) =
      (1 / 2 : ℂ) * ((1 + Complex.I * x) ^ k + (1 - Complex.I * x) ^ k) := by
  have hpowsum :
      (∑ i ∈ Finset.range (k + 1), (k.choose (2 * i) : ℂ) * (Complex.I * x) ^ (2 * i)) =
        ∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * x ^ (2 * i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mo213076_ipow_even x i]
    ring
  have h2 := mo213076_twice_sum_even_binomial (Complex.I * x) k
  rw [hpowsum] at h2
  calc
    (∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * x ^ (2 * i))
        = (1 / 2 : ℂ) * ((2 : ℂ) * (∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * x ^ (2 * i))) := by
          ring
    _ = (1 / 2 : ℂ) * ((1 + Complex.I * x) ^ k + (1 - Complex.I * x) ^ k) := by rw [h2]

lemma mo213076_binom_one_add (x : ℂ) (m : ℕ) :
    (1 + x) ^ m = ∑ r ∈ Finset.range (m + 1), (m.choose r : ℂ) * x ^ r := by
  rw [add_comm (1 : ℂ) x, add_pow x 1 m]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp
  ring

lemma mo213076_complex_generating_identity (x : ℂ) (k m : ℕ) :
    (∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * (m.choose r : ℂ)) * x ^ (2 * i) * x ^ r) =
      (1 / 2 : ℂ) * ((1 + Complex.I * x) ^ k + (1 - Complex.I * x) ^ k) * (1 + x) ^ m := by
  let A : ℂ := ∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * x ^ (2 * i)
  let B : ℂ := ∑ r ∈ Finset.range (m + 1), (m.choose r : ℂ) * x ^ r
  have hfactor :
      (∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * (m.choose r : ℂ)) * x ^ (2 * i) * x ^ r) =
        A * B := by
    dsimp [A, B]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine Finset.sum_congr rfl fun r hr => ?_
    ring
  have hA : A = (1 / 2 : ℂ) * ((1 + Complex.I * x) ^ k + (1 - Complex.I * x) ^ k) := by
    dsimp [A]
    exact mo213076_alternating_even_binomial x k
  have hB : B = (1 + x) ^ m := by
    dsimp [B]
    exact (mo213076_binom_one_add x m).symm
  rw [hfactor, hA, hB]

theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n _hkn
  apply Polynomial.eq_of_infinite_eval_eq
  have hall : ∀ x : ℂ,
      Polynomial.eval x
          (∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (n - k + 1),
            C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * ((n - k).choose r : ℂ)) * X ^ (2 * i) * X ^ r :
            Polynomial ℂ) =
        Polynomial.eval x
          (C (1 / 2 : ℂ) * ((1 + C Complex.I * X) ^ k + (1 - C Complex.I * X) ^ k) * (1 + X) ^ (n - k) :
            Polynomial ℂ) := by
    intro x
    simpa [Polynomial.eval_finsetSum] using mo213076_complex_generating_identity x k (n - k)
  rw [Set.eq_univ_of_forall hall]
  exact Set.infinite_univ
