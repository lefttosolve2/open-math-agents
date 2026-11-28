import OMAStatements.S_oeis_a369425

-- Problem: A369425: Expansion of Sum_{n>=1} x^(n*(n+1)/2)*((1+x)/(1-x))^n.
-- Upstream: formal-conjectures statements/oeis-a369425.lean:0 (declaration OMA.S_oeis_a369425.main)
-- Credit: @thtsben2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a369425
open PowerSeries

private noncomputable def q (m : ℕ) : PowerSeries ℤ := ((1 + X) * invOneSub) ^ m

private lemma one_sub_X_mul_invOneSub : (1 - X) * invOneSub = 1 := by
  ext n
  cases n with
  | zero => simp [invOneSub]
  | succ n => simp [invOneSub, sub_mul]

private lemma coeff_q_zero (m : ℕ) : coeff 0 (q m) = 1 := by
  simp [q, invOneSub]

private lemma one_sub_X_mul_q_succ (m : ℕ) : (1 - X) * q (m + 1) = (1 + X) * q m := by
  rw [q, pow_succ', ← mul_assoc, ← q, mul_assoc (1 - X)]
  have h : (1 - X) * ((1 + X) * invOneSub) = 1 + X := by
    calc (1 - X) * ((1 + X) * invOneSub)
        = (1 + X) * ((1 - X) * invOneSub) := by ring
      _ = 1 + X := by rw [one_sub_X_mul_invOneSub, mul_one]
  rw [← mul_assoc (1 - X), h]

private lemma coeff_q_rec (d m : ℕ) (hd : 1 ≤ d) :
    coeff d (q (m + 1)) = coeff d (q m) + coeff (d - 1) (q m) + coeff (d - 1) (q (m + 1)) := by
  have h := congr_arg (coeff d) (one_sub_X_mul_q_succ m)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hX (f : PowerSeries ℤ) : coeff (d + 1) (X * f) = coeff d f := by
    rw [← pow_one X, coeff_X_pow_mul' f 1 (d + 1), if_pos (by omega)]
    simp
  rw [sub_mul, one_mul, add_mul, one_mul, map_sub, map_add, hX, hX] at h
  simp only [Nat.add_sub_cancel]
  linarith

private lemma A142978_zero_right (d : ℕ) (_hd : 1 ≤ d) : A142978 d 0 = 0 := by
  rw [A142978]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [zero_add, Nat.choose_eq_zero_of_lt hi]
  simp

private lemma A142978_one_left (m : ℕ) : A142978 1 m = m := by
  simp [A142978]

private lemma A142978_rec (d m : ℕ) (hd : 1 ≤ d) :
    A142978 (d + 1) (m + 1) = A142978 (d + 1) m + A142978 d m + A142978 d (m + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [A142978, Nat.add_sub_cancel]
  have hdiff : ∑ i ∈ Finset.range (d + 2), ((d + 1).choose i : ℤ) * ((m + 1 + i).choose (d + 2) : ℤ) -
      ∑ i ∈ Finset.range (d + 2), ((d + 1).choose i : ℤ) * ((m + i).choose (d + 2) : ℤ) =
      ∑ i ∈ Finset.range (d + 2), ((d + 1).choose i : ℤ) * ((m + i).choose (d + 1) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hch : (m + 1 + i).choose (d + 2) = (m + i).choose (d + 2) + (m + i).choose (d + 1) := by
      rw [show m + 1 + i = (m + i) + 1 by omega]
      exact (Nat.choose_succ_succ (m + i) (d + 1)).trans (add_comm _ _)
    push_cast [hch]
    ring
  have hsplit : ∑ i ∈ Finset.range (d + 2), ((d + 1).choose i : ℤ) * ((m + i).choose (d + 1) : ℤ) =
      ∑ i ∈ Finset.range (d + 1), (d.choose i : ℤ) * ((m + i).choose (d + 1) : ℤ) +
      ∑ i ∈ Finset.range (d + 1), (d.choose i : ℤ) * ((m + 1 + i).choose (d + 1) : ℤ) := by
    have hsum1 : ∑ i ∈ Finset.range (d + 2), ((d + 1).choose i : ℤ) * ((m + i).choose (d + 1) : ℤ) =
        ∑ i ∈ Finset.range (d + 2),
          ((if i = 0 then (0 : ℤ) else (d.choose (i - 1) : ℤ)) +
           (if i = d + 1 then (0 : ℤ) else (d.choose i : ℤ))) * ((m + i).choose (d + 1) : ℤ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rcases i with _ | i
      · simp
      · by_cases hid : i = d
        · subst hid; simp
        · have hch : (d + 1).choose (i + 1) = d.choose i + d.choose (i + 1) :=
            Nat.choose_succ_succ d i
          have hne : i + 1 ≠ d + 1 := by omega
          simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, hne]
          push_cast [hch]
          ring
    rw [hsum1]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ Finset.range (d + 2),
        (if i = d + 1 then (0 : ℤ) else (d.choose i : ℤ)) * ((m + i).choose (d + 1) : ℤ) =
        ∑ i ∈ Finset.range (d + 1), (d.choose i : ℤ) * ((m + i).choose (d + 1) : ℤ) := by
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
    have h2 : ∑ i ∈ Finset.range (d + 2),
        (if i = 0 then (0 : ℤ) else (d.choose (i - 1) : ℤ)) * ((m + i).choose (d + 1) : ℤ) =
        ∑ i ∈ Finset.range (d + 1), (d.choose i : ℤ) * ((m + 1 + i).choose (d + 1) : ℤ) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [show m + (i + 1) = m + 1 + i by omega]
    rw [h2, h1, add_comm]
  linarith

private lemma two_mul_A142978 (d m : ℕ) (hd : 1 ≤ d) :
    2 * A142978 d m = coeff d (q m) := by
  induction m generalizing d with
  | zero =>
    rw [A142978_zero_right d hd, mul_zero, q, pow_zero]
    have hd0 : d ≠ 0 := by omega
    simp [hd0]
  | succ m ihm =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
    induction d with
    | zero =>
      rw [A142978_one_left, coeff_q_rec 1 m le_rfl, ← ihm 1 le_rfl, A142978_one_left,
        Nat.sub_self, coeff_q_zero, coeff_q_zero]
      push_cast
      ring
    | succ d ihd =>
      rw [A142978_rec (d + 1) m (by omega), coeff_q_rec (d + 2) m (by omega),
        show d + 2 - 1 = d + 1 by omega]
      rw [← ihm (d + 2) (by omega), ← ihm (d + 1) (by omega), ← ihd (by omega)]
      ring

private def tri (m : ℕ) : ℕ := m * (m + 1) / 2

private lemma A003056_eq_iff {k m : ℕ} (_hk : 1 ≤ k) (_hm : 1 ≤ m) :
    A003056 k = m ↔ tri m ≤ k ∧ k < tri (m + 1) := by
  rw [A003056, tri, tri]
  set s := Nat.sqrt (1 + 8 * k)
  have hs1 : s * s ≤ 1 + 8 * k := by simpa [sq] using Nat.sqrt_le' (1 + 8 * k)
  have hs2 : 1 + 8 * k < (s + 1) * (s + 1) := by simpa [sq] using Nat.lt_succ_sqrt' (1 + 8 * k)
  have hm_even : m * (m + 1) = 2 * (m * (m + 1) / 2) :=
    (Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd).symm
  have hm1_even : (m + 1) * (m + 2) = 2 * ((m + 1) * (m + 2) / 2) :=
    (Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd).symm
  have hs_pos : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith
  constructor
  · intro h
    have hle : 2 * m + 1 ≤ s ∧ s ≤ 2 * m + 2 := by omega
    constructor
    · have : (2 * m + 1) * (2 * m + 1) ≤ 1 + 8 * k := le_trans (Nat.mul_le_mul hle.1 hle.1) hs1
      nlinarith
    · have : 1 + 8 * k < (2 * m + 3) * (2 * m + 3) :=
        lt_of_lt_of_le hs2 (Nat.mul_le_mul (by omega) (by omega))
      rw [show m + 1 + 1 = m + 2 by omega]
      nlinarith [hm1_even]
  · rintro ⟨h1, h2⟩
    rw [show m + 1 + 1 = m + 2 by omega] at h2
    have hsq1 : (2 * m + 1) * (2 * m + 1) ≤ 1 + 8 * k := by nlinarith [hm_even]
    have hsq2 : 1 + 8 * k < (2 * m + 3) * (2 * m + 3) := by nlinarith [hm1_even]
    have hs_lo : 2 * m + 1 ≤ s := by
      by_contra h
      have : s + 1 ≤ 2 * m + 1 := by omega
      have : (s + 1) * (s + 1) ≤ (2 * m + 1) * (2 * m + 1) := Nat.mul_le_mul this this
      omega
    have hs_hi : s < 2 * m + 3 := by
      by_contra h
      have : 2 * m + 3 ≤ s := by omega
      have : (2 * m + 3) * (2 * m + 3) ≤ s * s := Nat.mul_le_mul this this
      omega
    omega

private lemma two_mul_b_eq (n : ℕ) :
    2 * b n = ∑ m ∈ Finset.Icc 1 n,
      ∑ k ∈ Finset.Icc (tri m) (min n (tri (m + 1) - 1)), coeff (n - k + 1) (q m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [b]
  have hpart : ∀ k ∈ Finset.Icc 1 n, A003056 k ∈ Finset.Icc 1 n := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    have h1 : 1 ≤ A003056 k := by
      rw [A003056]
      have : 3 ≤ Nat.sqrt (1 + 8 * k) := by
        by_contra h
        have hlt : Nat.sqrt (1 + 8 * k) ≤ 2 := by omega
        have := Nat.lt_succ_sqrt' (1 + 8 * k)
        nlinarith
      omega
    have h2 : A003056 k ≤ n := by
      have := (A003056_eq_iff hk.1 h1).mp rfl
      have htri : A003056 k ≤ tri (A003056 k) := by
        rw [tri]
        have : A003056 k * 2 ≤ A003056 k * (A003056 k + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      omega
    exact ⟨h1, h2⟩
  rw [b, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have hfilt : (Finset.Icc 1 n).filter (fun k => A003056 k = m) =
      Finset.Icc (tri m) (min n (tri (m + 1) - 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, hkm⟩
      have := (A003056_eq_iff hk1 hm.1).mp hkm
      omega
    · rintro ⟨h1, h2⟩
      have htri_pos : 1 ≤ tri m := Nat.div_pos (by nlinarith) (by norm_num)
      have hk1 : 1 ≤ k := le_trans htri_pos h1
      have hkm : A003056 k = m := (A003056_eq_iff hk1 hm.1).mpr ⟨h1, by omega⟩
      exact ⟨⟨hk1, by omega⟩, hkm⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have htri_pos : 1 ≤ tri m := Nat.div_pos (by nlinarith) (by norm_num)
  have hkm : A003056 k = m := (A003056_eq_iff (le_trans htri_pos hk.1) hm.1).mpr ⟨hk.1, by omega⟩
  rw [hkm]
  exact two_mul_A142978 (n - k + 1) m (by omega)

private lemma block_eq_coeff (n m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Icc (tri m) (min n (tri (m + 1) - 1)), coeff (n - k + 1) (q m)) =
      coeff n ((∑ k ∈ Finset.Icc (tri m) (tri (m + 1) - 1), X ^ (k - 1)) * (q m - 1)) := by
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ k ∈ Finset.Icc (tri m) (tri (m + 1) - 1),
      coeff n (X ^ (k - 1) * (q m - 1)) =
        if k ≤ n then coeff (n - k + 1) (q m) else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have htri_pos : 1 ≤ tri m := Nat.div_pos (by nlinarith) (by norm_num)
    have hk1 : 1 ≤ k := le_trans htri_pos hk.1
    rw [coeff_X_pow_mul' (q m - 1) (k - 1) n]
    by_cases hkn : k ≤ n
    · rw [if_pos (by omega), if_pos hkn, map_sub, coeff_one, if_neg (by omega), sub_zero,
        show n - (k - 1) = n - k + 1 by omega]
    · rw [if_neg hkn]
      split_ifs with h1
      · have hkeq : k - 1 = n := by omega
        rw [hkeq, Nat.sub_self, map_sub, coeff_q_zero, coeff_one, if_pos rfl, sub_self]
      · rfl
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun k _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma block_mul_one_sub_X_sq (m : ℕ) (hm : 1 ≤ m) :
    (1 - X ^ 2) * ((∑ k ∈ Finset.Icc (tri m) (tri (m + 1) - 1), X ^ (k - 1)) * (q m - 1)) =
      (1 + X) * (X ^ (tri m - 1) - X ^ (tri (m + 1) - 1)) * (q m - 1) := by
  have htri_le : tri m ≤ tri (m + 1) := by
    rw [tri, tri]
    exact Nat.div_le_div_right (by nlinarith)
  have htri_pos : 1 ≤ tri m := Nat.div_pos (by nlinarith) (by norm_num)
  have hsum_tel : (1 - X) * (∑ k ∈ Finset.Icc (tri m) (tri (m + 1) - 1), X ^ (k - 1)) =
      (X : PowerSeries ℤ) ^ (tri m - 1) - X ^ (tri (m + 1) - 1) := by
    have hIcc : Finset.Icc (tri m) (tri (m + 1) - 1) =
        (Finset.range (tri (m + 1) - tri m)).image (fun j => tri m + j) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨k - tri m, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
    have hpow : (∑ j ∈ Finset.range (tri (m + 1) - tri m), (X : PowerSeries ℤ) ^ (tri m + j - 1)) =
        X ^ (tri m - 1) * ∑ j ∈ Finset.range (tri (m + 1) - tri m), X ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_add, show tri m - 1 + j = tri m + j - 1 by omega]
    rw [hpow, ← mul_assoc, mul_comm (1 - X) (X ^ (tri m - 1)), mul_assoc]
    have hgeom : (1 - X) * (∑ j ∈ Finset.range (tri (m + 1) - tri m), X ^ j) =
        1 - (X : PowerSeries ℤ) ^ (tri (m + 1) - tri m) := by
      rw [← neg_sub (X : PowerSeries ℤ) 1, neg_mul, mul_comm, geom_sum_mul, neg_sub]
    rw [hgeom, mul_sub, mul_one, ← pow_add, show tri m - 1 + (tri (m + 1) - tri m) = tri (m + 1) - 1 by omega]
  calc (1 - X ^ 2) * ((∑ k ∈ Finset.Icc (tri m) (tri (m + 1) - 1), X ^ (k - 1)) * (q m - 1))
      = (1 + X) * ((1 - X) * (∑ k ∈ Finset.Icc (tri m) (tri (m + 1) - 1), X ^ (k - 1))) * (q m - 1) := by
          ring
    _ = (1 + X) * (X ^ (tri m - 1) - X ^ (tri (m + 1) - 1)) * (q m - 1) := by
          rw [hsum_tel]

theorem OMA.solution : type_of% @OMA.S_oeis_a369425.main := by
  intro n hn
  set N := n + 1
  let B := mk (fun k => 2 * b k)
  have hB_diff : coeff n ((1 - X ^ 2) * B) = 2 * b n - 2 * b (n - 2) := by
    rw [sub_mul, one_mul, map_sub, coeff_mk]
    rw [coeff_X_pow_mul' B 2 n]
    split_ifs with h
    · rw [coeff_mk]
    · have h0 : n - 2 = 0 := by omega
      rw [h0]
      simp [b]
  let S (m : ℕ) : PowerSeries ℤ :=
    (∑ k ∈ Finset.Icc (tri m) (tri (m + 1) - 1), X ^ (k - 1)) * (q m - 1)
  have hB_eq : ∀ k ≤ n, coeff k B = coeff k (∑ m ∈ Finset.Icc 1 n, S m) := by
    intro k hk
    rw [coeff_mk, two_mul_b_eq k, map_sum]
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Ioc k n := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 => by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)]
    have hrest : ∑ m ∈ Finset.Ioc k n, coeff k (S m) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Ioc] at hm
      rw [← block_eq_coeff k m (by omega)]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have htri : k < tri m := by
        rw [tri]
        have hm_even : m * (m + 1) = 2 * (m * (m + 1) / 2) :=
          (Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd).symm
        have : 2 * k < m * (m + 1) := by
          have : k + 1 ≤ m := hm.1
          nlinarith
        omega
      omega
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    dsimp only [S]
    exact block_eq_coeff k m hm.1
  have h1X2_B : coeff n ((1 - X ^ 2) * B) = coeff n ((1 - X ^ 2) * ∑ m ∈ Finset.Icc 1 n, S m) := by
    rw [sub_mul, one_mul, map_sub, hB_eq n le_rfl]
    rw [sub_mul, one_mul, map_sub]
    congr 1
    rw [coeff_X_pow_mul' B 2 n, coeff_X_pow_mul' (∑ m ∈ Finset.Icc 1 n, S m) 2 n]
    split_ifs with h
    · exact hB_eq (n - 2) (by omega)
    · rfl
  rw [h1X2_B, Finset.mul_sum] at hB_diff
  have htel : (∑ m ∈ Finset.Icc 1 n, (1 - X ^ 2) * S m) =
      (∑ m ∈ Finset.Icc 1 n, 2 * (X ^ (tri m) * q m)) -
      (1 + X) * X ^ (tri (n + 1) - 1) * (q n - 1) := by
    have hterm : ∀ m ∈ Finset.Icc 1 n, (1 - X ^ 2) * S m =
        (1 + X) * X ^ (tri m - 1) * (q m - 1) -
        (1 + X) * X ^ (tri (m + 1) - 1) * (q m - 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [block_mul_one_sub_X_sq m hm.1]
      ring
    rw [Finset.sum_congr rfl hterm]
    clear hterm hB_diff hB_eq h1X2_B B S
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, tri]
      norm_num
      have h1 : (1 + X) * (q 1 - 1) = 2 * (X * q 1) := by
        have hq1 : (1 - X) * q 1 = 1 + X := by
          simpa [q] using one_sub_X_mul_q_succ 0
        have h1X : (1 - X) * (q 1 - 1) = 2 * X := by
          rw [mul_sub, mul_one, hq1]; ring
        have hq1_sub : q 1 - 1 = 2 * X * invOneSub := by
          calc q 1 - 1 = ((1 - X) * invOneSub) * (q 1 - 1) := by rw [one_sub_X_mul_invOneSub, one_mul]
            _ = invOneSub * ((1 - X) * (q 1 - 1)) := by ring
            _ = 2 * X * invOneSub := by rw [h1X]; ring
        rw [hq1_sub, q, pow_one]
        ring
      rw [h1]
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
      have hstep : (1 + X) * X ^ (tri (n + 1) - 1) * (q (n + 1) - 1) -
          (1 + X) * X ^ (tri (n + 1) - 1) * (q n - 1) =
          2 * (X ^ tri (n + 1) * q (n + 1)) := by
        have hdiff_q : (1 + X) * (q (n + 1) - q n) = 2 * X * q (n + 1) := by
          have hq : (1 - X) * q (n + 1) = (1 + X) * q n := one_sub_X_mul_q_succ n
          have : (1 + X) * q n = q (n + 1) - X * q (n + 1) := by
            rw [← hq, sub_mul, one_mul]
          calc (1 + X) * (q (n + 1) - q n)
              = (1 + X) * q (n + 1) - (1 + X) * q n := by ring
            _ = (1 + X) * q (n + 1) - (q (n + 1) - X * q (n + 1)) := by rw [this]
            _ = 2 * X * q (n + 1) := by ring
        have htri_pos : 1 ≤ tri (n + 1) := Nat.div_pos (by nlinarith) (by norm_num)
        calc (1 + X) * X ^ (tri (n + 1) - 1) * (q (n + 1) - 1) -
              (1 + X) * X ^ (tri (n + 1) - 1) * (q n - 1)
            = X ^ (tri (n + 1) - 1) * ((1 + X) * (q (n + 1) - q n)) := by ring
          _ = X ^ (tri (n + 1) - 1) * (2 * X * q (n + 1)) := by rw [hdiff_q]
          _ = 2 * ((X ^ (tri (n + 1) - 1) * X) * q (n + 1)) := by ring
          _ = 2 * (X ^ tri (n + 1) * q (n + 1)) := by
              rw [← pow_succ, Nat.sub_add_cancel htri_pos]
      rw [← hstep]
      ring
  rw [htel, map_sub, map_sum] at hB_diff
  have htail : coeff n ((1 + X) * X ^ (tri (n + 1) - 1) * (q n - 1)) = 0 := by
    have htri_gt : n < tri (n + 1) - 1 := by
      rw [tri, show n + 1 + 1 = n + 2 by omega]
      have hle : n + 2 ≤ (n + 1) * (n + 2) / 2 :=
        (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
      omega
    rw [mul_comm (1 + X), mul_assoc, coeff_X_pow_mul' _ (tri (n + 1) - 1) n, if_neg (by omega)]
  rw [htail, sub_zero] at hB_diff
  have ha_eq : (∑ m ∈ Finset.Icc 1 n, coeff n (2 * (X ^ tri m * q m))) = 2 * a n := by
    rw [a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2 : coeff n (2 * (X ^ tri m * q m)) = 2 * coeff n (X ^ tri m * q m) := by
      rw [two_mul, map_add, two_mul]
    rw [h2, tri, q]
  linarith
