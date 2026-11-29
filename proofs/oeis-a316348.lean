import OMAStatements.S_oeis_a316348
import Mathlib

-- Problem: A316348: if k is the least k > 1 with gcd(k, m^k - m) = 1 for m = 2..n, then k^3
-- divides 1^k + 2^k + ... + (k-1)^k.
-- Upstream: formal-conjectures statements/oeis-a316348.lean:0 (declaration OMA.S_oeis_a316348.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. Only gcd(k, 2^k - 2) = 1 is used (minimality is not needed). It makes k odd, and
gcd(k, 2^(k-1) - 1) = 1.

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

end PowerSumProof

theorem OMA.solution : type_of% @OMA.S_oeis_a316348.main := by
  intro n k hn hk
  obtain ⟨hk1, hgcd⟩ := hk.1
  exact PowerSumProof.main_aux k hk1 (hgcd 2 (Finset.mem_Icc.2 ⟨le_rfl, hn⟩))
