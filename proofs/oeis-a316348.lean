import OMAStatements.S_oeis_a316348
import Mathlib

-- Problem: A316348: if k is the least k > 1 with gcd(k, m^k - m) = 1 for m = 2..n, then k^3
-- divides 1^k + 2^k + ... + (k-1)^k.
-- Upstream: formal-conjectures statements/oeis-a316348.lean:0 (declaration OMA.S_oeis_a316348.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. The set defining a(n) is not empty: take primes p > n + 4 with p = 2 (mod 3) and q > p
with q = 3 (mod p - 1) (Dirichlet) and k = p q; then m^k - m is m^3 - m modulo p and is not
divisible by q either, for 2 <= m <= n. So a(n) is in the set, and of its defining property only
gcd(k, 2^k - 2) = 1 is used. It makes k odd, and gcd(k, 2^(k-1) - 1) = 1.

1. Pairing j with k - j: for odd k, j^k + (k - j)^k = k^2 j^(k-1) - C(k,2) k^2 j^(k-2) + k^3 c,
   and C(k,2) k^2 = k^3 (k-1)/2, so j^k + (k - j)^k = k^2 j^(k-1) modulo k^3. Summing over
   j = 1..k-1 gives 2 T = k^2 U modulo k^3, where T is the sum of the j^k and U the sum of the
   j^(k-1).
2. k divides U: in ZMod k, multiplication by the unit 2 permutes the residues, so
   U = 2^(k-1) U, and 2^(k-1) - 1 is a unit.

Hence k^3 divides 2 T, and k is odd.
-/

namespace PowerSumProof

/-- Second-order binomial expansion modulo `x ^ 3`. -/
theorem binom3 (x y : ℤ) (n : ℕ) : ∃ c : ℤ, (x + y) ^ (n + 2) =
    y ^ (n + 2) + ((n : ℤ) + 2) * x * y ^ (n + 1) + ((n + 2).choose 2 : ℤ) * x ^ 2 * y ^ n +
      x ^ 3 * c := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    have h : ((0 + 2).choose 2 : ℤ) = 1 := by norm_num
    rw [h]
    push_cast
    ring
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    have h' : (n + 1 + 2).choose 2 = (n + 2).choose 1 + (n + 2).choose 2 :=
      Nat.choose_succ_succ' (n + 2) 1
    have hch : ((n + 1 + 2).choose 2 : ℤ) = ((n + 2).choose 2 : ℤ) + ((n : ℤ) + 2) := by
      rw [h', Nat.choose_one_right]
      push_cast
      ring
    refine ⟨c * y + ((n + 2).choose 2 : ℤ) * y ^ n + x * c, ?_⟩
    have e : (x + y) ^ (n + 1 + 2) = (x + y) ^ (n + 2) * (x + y) := pow_succ (x + y) (n + 2)
    rw [e, hc, hch]
    push_cast
    ring

/-- For `k = 2 m + 3`: `j ^ k + (k - j) ^ k ≡ k ^ 2 * j ^ (k - 1)` modulo `k ^ 3`. -/
theorem pair (m : ℕ) (j : ℤ) : (2 * (m : ℤ) + 3) ^ 3 ∣
    j ^ (2 * m + 3) + (2 * (m : ℤ) + 3 - j) ^ (2 * m + 3) -
      (2 * (m : ℤ) + 3) ^ 2 * j ^ (2 * m + 2) := by
  obtain ⟨c, hc⟩ := binom3 (2 * (m : ℤ) + 3) (-j) (2 * m + 1)
  have hc' : (2 * (m : ℤ) + 3 + -j) ^ (2 * m + 3) =
      (-j) ^ (2 * m + 3) + (((2 * m + 1 : ℕ) : ℤ) + 2) * (2 * (m : ℤ) + 3) * (-j) ^ (2 * m + 2) +
        ((2 * m + 3).choose 2 : ℤ) * (2 * (m : ℤ) + 3) ^ 2 * (-j) ^ (2 * m + 1) +
        (2 * (m : ℤ) + 3) ^ 3 * c := hc
  have hch : ((2 * m + 3).choose 2 : ℤ) = (2 * (m : ℤ) + 3) * ((m : ℤ) + 1) := by
    have h : (2 * m + 3).choose 2 = (2 * m + 3) * (m + 1) := by
      rw [Nat.choose_two_right]
      have h1 : (2 * m + 3) * (2 * m + 3 - 1) = 2 * ((2 * m + 3) * (m + 1)) := by
        have h2 : 2 * m + 3 - 1 = 2 * (m + 1) := by omega
        rw [h2]
        ring
      rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [h]
    push_cast
    ring
  have e1 : (-j) ^ (2 * m + 3) = -j ^ (2 * m + 3) := Odd.neg_pow ⟨m + 1, by ring⟩ j
  have e2 : (-j) ^ (2 * m + 2) = j ^ (2 * m + 2) := Even.neg_pow ⟨m + 1, by ring⟩ j
  have e3 : (-j) ^ (2 * m + 1) = -j ^ (2 * m + 1) := Odd.neg_pow ⟨m, rfl⟩ j
  have hsub : 2 * (m : ℤ) + 3 - j = 2 * (m : ℤ) + 3 + -j := by ring
  rw [hsub, hc', hch, e1, e2, e3]
  refine ⟨c - ((m : ℤ) + 1) * j ^ (2 * m + 1), ?_⟩
  push_cast
  ring

/-- `k` divides `1 ^ s + ... + (k - 1) ^ s` when `2` and `2 ^ s - 1` are units modulo `k`. -/
theorem sum_dvd (s : ℕ) (hs : 1 ≤ s) (h2 : Nat.Coprime 2 (s + 1))
    (hc : Nat.Coprime (2 ^ s - 1) (s + 1)) : s + 1 ∣ ∑ j ∈ Finset.Ico 1 (s + 1), j ^ s := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hrange : ∑ j ∈ Finset.Ico 1 (s + 1), ((j : ℕ) : ZMod (s + 1)) ^ s =
      ∑ j ∈ Finset.range (s + 1), ((j : ℕ) : ZMod (s + 1)) ^ s := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos s)]
    simp [zero_pow (by omega : s ≠ 0)]
  have hall : ∑ j ∈ Finset.range (s + 1), ((j : ℕ) : ZMod (s + 1)) ^ s =
      ∑ x : ZMod (s + 1), x ^ s := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl (fun x _ => congrArg (· ^ s) (Fin.cast_val_eq_self x))
  rw [hrange, hall]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 (s + 1)).2 h2
  have h1 : ∑ x : ZMod (s + 1), ((u : ZMod (s + 1)) * x) ^ s = ∑ x : ZMod (s + 1), x ^ s :=
    Equiv.sum_comp (Units.mulLeft u) (fun x => x ^ s)
  simp_rw [mul_pow, ← Finset.mul_sum] at h1
  have hv : IsUnit (((2 ^ s - 1 : ℕ)) : ZMod (s + 1)) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have hcast : ((2 ^ s - 1 : ℕ) : ZMod (s + 1)) = (u : ZMod (s + 1)) ^ s - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one, hu]
  have hzero : ((2 ^ s - 1 : ℕ) : ZMod (s + 1)) * ∑ x : ZMod (s + 1), x ^ s = 0 := by
    rw [hcast, sub_mul, h1, one_mul, sub_self]
  exact (hv.mul_right_eq_zero).1 hzero

theorem main_odd (m : ℕ) (h : Nat.Coprime (2 ^ (2 * m + 2) - 1) (2 * m + 3)) :
    (2 * m + 3) ^ 3 ∣ ∑ j ∈ Finset.Ico 1 (2 * m + 3), j ^ (2 * m + 3) := by
  have h2 : Nat.Coprime 2 (2 * m + 3) := by
    rw [Nat.coprime_two_left]
    exact ⟨m + 1, by ring⟩
  have hU : 2 * m + 3 ∣ ∑ j ∈ Finset.Ico 1 (2 * m + 3), j ^ (2 * m + 2) :=
    sum_dvd (2 * m + 2) (by omega) h2 h
  -- reflection
  have hrefl : ∑ j ∈ Finset.Ico 1 (2 * m + 3), (2 * (m : ℤ) + 3 - (j : ℤ)) ^ (2 * m + 3) =
      ∑ j ∈ Finset.Ico 1 (2 * m + 3), (j : ℤ) ^ (2 * m + 3) := by
    have h := Finset.sum_Ico_reflect (fun i : ℕ => (i : ℤ) ^ (2 * m + 3)) 1
      (m := 2 * m + 3) (n := 2 * m + 3) (by omega)
    have e1 : 2 * m + 3 + 1 - (2 * m + 3) = 1 := by omega
    have e2 : 2 * m + 3 + 1 - 1 = 2 * m + 3 := by omega
    rw [e1, e2] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := (Finset.mem_Ico.1 hj).2
    rw [Nat.cast_sub hj'.le]
    push_cast
    ring
  have hsum : (2 * (m : ℤ) + 3) ^ 3 ∣ ∑ j ∈ Finset.Ico 1 (2 * m + 3),
      ((j : ℤ) ^ (2 * m + 3) + (2 * (m : ℤ) + 3 - (j : ℤ)) ^ (2 * m + 3) -
        (2 * (m : ℤ) + 3) ^ 2 * (j : ℤ) ^ (2 * m + 2)) :=
    Finset.dvd_sum (fun j _ => pair m (j : ℤ))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hrefl, ← Finset.mul_sum] at hsum
  obtain ⟨V, hV⟩ := hU
  have hVz : ∑ j ∈ Finset.Ico 1 (2 * m + 3), (j : ℤ) ^ (2 * m + 2) =
      (2 * (m : ℤ) + 3) * (V : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hV
    push_cast at this
    exact this
  rw [hVz] at hsum
  have h2T : (2 * (m : ℤ) + 3) ^ 3 ∣
      2 * ∑ j ∈ Finset.Ico 1 (2 * m + 3), (j : ℤ) ^ (2 * m + 3) := by
    have h3 : (2 * (m : ℤ) + 3) ^ 3 ∣ (2 * (m : ℤ) + 3) ^ 2 * ((2 * (m : ℤ) + 3) * (V : ℤ)) :=
      ⟨V, by ring⟩
    have h4 := dvd_add hsum h3
    have e : ∑ j ∈ Finset.Ico 1 (2 * m + 3), (j : ℤ) ^ (2 * m + 3) +
        ∑ j ∈ Finset.Ico 1 (2 * m + 3), (j : ℤ) ^ (2 * m + 3) -
        (2 * (m : ℤ) + 3) ^ 2 * ((2 * (m : ℤ) + 3) * (V : ℤ)) +
        (2 * (m : ℤ) + 3) ^ 2 * ((2 * (m : ℤ) + 3) * (V : ℤ)) =
        2 * ∑ j ∈ Finset.Ico 1 (2 * m + 3), (j : ℤ) ^ (2 * m + 3) := by ring
    rwa [e] at h4
  have h2Tn : (2 * m + 3) ^ 3 ∣ 2 * ∑ j ∈ Finset.Ico 1 (2 * m + 3), j ^ (2 * m + 3) := by
    have : (((2 * m + 3) ^ 3 : ℕ) : ℤ) ∣
        ((2 * ∑ j ∈ Finset.Ico 1 (2 * m + 3), j ^ (2 * m + 3) : ℕ) : ℤ) := by
      push_cast
      exact h2T
    exact Int.natCast_dvd_natCast.1 this
  have hcop : Nat.Coprime ((2 * m + 3) ^ 3) 2 := (Nat.Coprime.pow_left 3 h2.symm)
  exact hcop.dvd_of_dvd_mul_left h2Tn

theorem main_aux (k : ℕ) (hk1 : 1 < k) (h : Nat.gcd k (2 ^ k - 2) = 1) :
    k ^ 3 ∣ ∑ j ∈ Finset.Ico 1 k, j ^ k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hfac : 2 ^ (k' + 1) - 2 = 2 * (2 ^ k' - 1) := by
    rw [pow_succ]
    omega
  have hodd : (k' + 1) % 2 = 1 := by
    by_contra hcon
    have h2k : 2 ∣ k' + 1 := by omega
    have h2 : 2 ∣ 2 ^ (k' + 1) - 2 := by
      rw [hfac]
      exact dvd_mul_right 2 _
    have := Nat.dvd_gcd h2k h2
    rw [h] at this
    omega
  obtain ⟨m, hm⟩ : ∃ m, k' + 1 = 2 * m + 3 := ⟨(k' + 1 - 3) / 2, by omega⟩
  have hk' : k' = 2 * m + 2 := by omega
  have hcop : Nat.Coprime (2 ^ (2 * m + 2) - 1) (2 * m + 3) := by
    have h1 : Nat.Coprime (k' + 1) (2 ^ (k' + 1) - 2) := h
    rw [hfac] at h1
    have h2 := Nat.Coprime.coprime_dvd_right (dvd_mul_left (2 ^ k' - 1) 2) h1
    rw [hk'] at h2
    exact h2.symm
  rw [hm]
  exact main_odd m hcop

/-- Modulo `p`: `m ^ (p q) = m ^ q = m ^ 3`, and `m ^ 3 = m` forces `m = 0, 1, -1`. -/
theorem not_dvd_p (p q m t : ℕ) (hp : p.Prime) (hq : q = 3 + (p - 1) * t) (hm2 : 2 ≤ m)
    (hmp : m + 1 < p) : ¬ p ∣ m ^ (p * q) - m := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have hle : m ≤ m ^ (p * q) := Nat.le_self_pow (Nat.mul_ne_zero hp.ne_zero (by omega)) m
  have h1 : ((m ^ (p * q) - m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [Nat.cast_sub hle, Nat.cast_pow, sub_eq_zero] at h1
  have hx : (m : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h0)
    omega
  rw [pow_mul, ZMod.pow_card, hq, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow,
    mul_one] at h1
  have h3 : (m : ZMod p) * (((m : ZMod p) - 1) * ((m : ZMod p) + 1)) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hx) with h | h
  · have h' : ((m - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    omega
  · have h' : ((m + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      exact h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    omega

/-- Modulo `q`: `m ^ (p q) = m ^ p`, and `m ^ p = m` gives `m ^ (p - 1) = 1`, hence `m ^ 2 = 1`. -/
theorem not_dvd_q (p q m t : ℕ) (hp : p.Prime) (hqp : q.Prime) (hq : q = 3 + (p - 1) * t)
    (hm2 : 2 ≤ m) (hmq : m + 1 < q) : ¬ q ∣ m ^ (p * q) - m := by
  intro hd
  have : Fact q.Prime := ⟨hqp⟩
  have hle : m ≤ m ^ (p * q) := Nat.le_self_pow (Nat.mul_ne_zero hp.ne_zero hqp.ne_zero) m
  have h1 : ((m ^ (p * q) - m : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [Nat.cast_sub hle, Nat.cast_pow, sub_eq_zero, mul_comm, pow_mul, ZMod.pow_card] at h1
  have hy : (m : ZMod q) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h0)
    omega
  have hp1 : (m : ZMod q) ^ (p - 1) = 1 := by
    have h2 : (m : ZMod q) ^ (p - 1) * (m : ZMod q) = 1 * (m : ZMod q) := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, h1, one_mul]
    exact mul_right_cancel₀ hy h2
  have hf := ZMod.pow_card_sub_one_eq_one hy
  have hq1 : q - 1 = 2 + (p - 1) * t := by omega
  rw [hq1, pow_add, pow_mul, hp1, one_pow, mul_one] at hf
  have h3 : ((m : ZMod q) - 1) * ((m : ZMod q) + 1) = 0 := by linear_combination hf
  rcases mul_eq_zero.1 h3 with h | h
  · have h' : ((m - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    omega
  · have h' : ((m + 1 : ℕ) : ZMod q) = 0 := by
      push_cast
      exact h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    omega

/-- The set defining A316348(n) is not empty: `k = p q` with primes `p > n + 4`, `p ≡ 2 (mod 3)`
and `q > p`, `q ≡ 3 (mod p - 1)` (Dirichlet). -/
theorem exists_k (n : ℕ) :
    ∃ k : ℕ, 1 < k ∧ ∀ m : ℕ, 2 ≤ m → m ≤ n → Nat.gcd k (m ^ k - m) = 1 := by
  obtain ⟨p, hpn, hp, hp3⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (n + 4) (q := 3) (a := 2) (by norm_num) (by norm_num)
  have hp3' : p % 3 = 2 := hp3
  have hcop : Nat.Coprime 3 (p - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  obtain ⟨q, hqp, hq, hq3⟩ :=
    Nat.forall_exists_prime_gt_and_modEq p (q := p - 1) (a := 3) (by omega) hcop
  obtain ⟨t, ht⟩ : p - 1 ∣ q - 3 := (Nat.modEq_iff_dvd' (by omega)).1 hq3.symm
  have hqt : q = 3 + (p - 1) * t := by omega
  refine ⟨p * q, by nlinarith [hp.two_le, hq.two_le], ?_⟩
  intro m hm2 hmn
  have h1 := not_dvd_p p q m t hp hqt hm2 (by omega)
  have h2 := not_dvd_q p q m t hp hq hqt hm2 (by omega)
  exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).2 h1)
    ((Nat.Prime.coprime_iff_not_dvd hq).2 h2)

end PowerSumProof

theorem OMA.solution : type_of% @OMA.S_oeis_a316348.main := by
  intro n hn
  have hmem := Nat.sInf_mem (PowerSumProof.exists_k n)
  obtain ⟨h1, h2⟩ := hmem
  exact ⟨h1, PowerSumProof.main_aux _ h1 (h2 2 le_rfl hn)⟩
