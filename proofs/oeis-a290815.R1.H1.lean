import OMAReductions.R_oeis_a290815_R1

namespace A290815

open OMA.S_oeis_a290815 (H)
open OMA.R_oeis_a290815_R1 (prod_T_coprime rat_den_dvd_of_mul_int)

def T (m : ℕ) : Finset ℕ := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)

def P (m : ℕ) : ℕ := ∏ k ∈ T m, k

def A (s m : ℕ) : ℕ := ∑ k ∈ T m, (P m / k) ^ s

lemma pow_P_mul_H (s m : ℕ) : (P m : ℚ) ^ s * H s m = (A s m : ℚ) := by
  change (P m : ℚ) ^ s * (∑ k ∈ T m, 1 / (k : ℚ) ^ s) =
    ((∑ k ∈ T m, (P m / k) ^ s : ℕ) : ℚ)
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkD : k ∣ P m := Finset.dvd_prod_of_mem (fun x => x) hk
  have hkpos : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_pow, Nat.cast_div hkD hk0, div_pow, mul_one_div]

lemma P_coprime_prime_pow {m p : ℕ} (hp : p ∣ m) (r : ℕ) :
    Nat.Coprime (P m) (p ^ r) :=
  ((prod_T_coprime m).coprime_dvd_right hp).pow_right r

private lemma dvd_iff_dvd_num_of_mul_eq {q : ℚ} {C a D : ℕ}
    (h : (C : ℚ) * q = (a : ℚ)) (hc : Nat.Coprime D C) :
    D ∣ a ↔ (D : ℤ) ∣ q.num := by
  have hd : q.den ∣ C :=
    rat_den_dvd_of_mul_int (z := (a : ℤ)) (by simpa using h)
  have hdCop := hc.coprime_dvd_right hd
  have hiC : IsCoprime (D : ℤ) (C : ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using hc
  have hiDen : IsCoprime (D : ℤ) (q.den : ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using hdCop
  have heq : (C : ℤ) * q.num = (a : ℤ) * (q.den : ℤ) := by
    have hq : (C : ℚ) * (q.num : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hnum : q * (q.den : ℚ) = (q.num : ℚ) :=
        (eq_div_iff hden).mp (Rat.num_div_den q).symm
      rw [← h, mul_assoc, hnum]
    exact_mod_cast hq
  rw [← Int.ofNat_dvd]
  constructor
  · intro ha
    apply hiC.dvd_of_dvd_mul_right
    rw [mul_comm, heq]
    exact dvd_mul_of_dvd_left ha _
  · intro hnum
    apply hiDen.dvd_of_dvd_mul_right
    rw [← heq]
    exact dvd_mul_of_dvd_right hnum _

lemma dvd_A_iff_dvd_num {D s m : ℕ} (hD : Nat.Coprime D (P m)) :
    D ∣ A s m ↔ (D : ℤ) ∣ (H s m).num :=
  dvd_iff_dvd_num_of_mul_eq (by simpa only [Nat.cast_pow] using pow_P_mul_H s m)
    (hD.pow_right s)

lemma modulus_pow_dvd_A_iff_dvd_num (s m r : ℕ) :
    m ^ r ∣ A s m ↔ (m : ℤ) ^ r ∣ (H s m).num := by
  simpa only [Nat.cast_pow] using
    (dvd_A_iff_dvd_num (s := s) ((prod_T_coprime m).symm.pow_left r))

lemma prime_pow_dvd_A_iff_dvd_num {m p : ℕ} (hp : p ∣ m) (s r : ℕ) :
    p ^ r ∣ A s m ↔ (p : ℤ) ^ r ∣ (H s m).num := by
  simpa only [Nat.cast_pow] using (dvd_A_iff_dvd_num (s := s) (P_coprime_prime_pow hp r).symm)

def Tlt (m : ℕ) : Finset ℕ := (T m).filter (fun k => 2 * k < m)

def B (m : ℕ) : ℕ := ∑ k ∈ Tlt m, (P m / k) ^ 2 * (P m / (m - k)) ^ 2

private lemma reflection_mem_T {m k : ℕ} (hm : 3 ≤ m) (hk : k ∈ T m) :
    m - k ∈ T m := by
  obtain ⟨hk1, hkm, hcop⟩ := OMA.R_oeis_a290815_R1.mem_T_lt_m hm hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    OMA.R_oeis_a290815_R1.coprime_sub_of_coprime (le_of_lt hkm) hcop⟩

lemma dvd_pair_quotient_sum {m k : ℕ} (hm : 3 ≤ m) (hk : k ∈ Tlt m) :
    m ∣ P m / k + P m / (m - k) := by
  have hkT := (Finset.mem_filter.mp hk).1
  have hmkT := reflection_mem_T hm hkT
  obtain ⟨_, hkm, hcop⟩ := OMA.R_oeis_a290815_R1.mem_T_lt_m hm hkT
  have hx : k * (P m / k) = P m :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun x => x) hkT)
  have hy : (m - k) * (P m / (m - k)) = P m :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun x => x) hmkT)
  have hmul : m * (P m / (m - k)) = k * (P m / k + P m / (m - k)) := by
    calc
      m * (P m / (m - k)) = (m - k + k) * (P m / (m - k)) := by
        rw [Nat.sub_add_cancel (le_of_lt hkm)]
      _ = k * (P m / k + P m / (m - k)) := by
        rw [add_mul, mul_add, hx, hy]
  apply hcop.symm.dvd_of_dvd_mul_left
  rw [← hmul]
  exact dvd_mul_right _ _

lemma pair_fourth_modEq {m k : ℕ} (hm : 3 ≤ m) (hk : k ∈ Tlt m) :
    (P m / k) ^ 4 + (P m / (m - k)) ^ 4 ≡
      2 * ((P m / k) ^ 2 * (P m / (m - k)) ^ 2) [MOD m ^ 2] := by
  let x := P m / k
  let y := P m / (m - k)
  have hsq : ((x : ZMod (m ^ 2)) + (y : ZMod (m ^ 2))) ^ 2 = 0 := by
    have hd : m ^ 2 ∣ (x + y) ^ 2 := pow_dvd_pow_of_dvd (dvd_pair_quotient_sum hm hk) 2
    simpa only [Nat.cast_pow, Nat.cast_add] using
      (ZMod.natCast_eq_zero_iff ((x + y) ^ 2) (m ^ 2)).mpr hd
  change x ^ 4 + y ^ 4 ≡ 2 * (x ^ 2 * y ^ 2) [MOD m ^ 2]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  linear_combination ((x : ZMod (m ^ 2)) - (y : ZMod (m ^ 2))) ^ 2 * hsq

lemma A_four_modEq_two_B {m : ℕ} (hm : 3 ≤ m) : A 4 m ≡ 2 * B m [MOD m ^ 2] := by
  have hsplit : A 4 m = ∑ k ∈ Tlt m, ((P m / k) ^ 4 + (P m / (m - k)) ^ 4) := by
    have h := OMA.R_oeis_a290815_R1.sum_split_pair hm (fun k => ↑((P m / k) ^ 4 : ℕ))
    unfold A
    exact_mod_cast h
  rw [hsplit, B, Finset.mul_sum]
  exact Nat.ModEq.sum (fun k hk => pair_fourth_modEq hm hk)

lemma pow_P_mul_half_sum {m : ℕ} (hm : 3 ≤ m) :
    (P m : ℚ) ^ 4 *
      (∑ k ∈ Tlt m, (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)) = (B m : ℚ) := by
  rw [Finset.mul_sum, B, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkT := (Finset.mem_filter.mp hk).1
  have hmkT := reflection_mem_T hm hkT
  obtain ⟨hk1, hkm, _⟩ := OMA.R_oeis_a290815_R1.mem_T_lt_m hm hkT
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk0 : ((m - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkD : k ∣ P m := Finset.dvd_prod_of_mem (fun x => x) hkT
  have hmkD : m - k ∣ P m := Finset.dvd_prod_of_mem (fun x => x) hmkT
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_div hkD hk0, Nat.cast_div hmkD hmk0]
  field_simp [hk0, hmk0]

lemma natural_pairing_identity {m : ℕ} (hm : 3 ≤ m) :
    2 * (P m) ^ 3 * A 1 m + m * (P m) ^ 2 * A 2 m = m ^ 3 * B m := by
  have h1 : (P m : ℚ) * H 1 m = (A 1 m : ℚ) := by
    simpa only [pow_one] using pow_P_mul_H 1 m
  have h2 := pow_P_mul_H 2 m
  have h : 2 * (P m : ℚ) ^ 3 * (A 1 m : ℚ) +
      (m : ℚ) * (P m : ℚ) ^ 2 * (A 2 m : ℚ) = (m : ℚ) ^ 3 * (B m : ℚ) := by
    rw [← h1, ← h2, ← pow_P_mul_half_sum hm]
    calc
      _ = (P m : ℚ) ^ 4 * (2 * H 1 m + (m : ℚ) * H 2 m) := by ring
      _ = _ := by rw [OMA.R_oeis_a290815_R1.pairing_identity hm, mul_left_comm, Tlt, T]
  exact_mod_cast h

def Q (e M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range M, if Nat.Coprime k M then k ^ e else 0

lemma Q_eq_sum_T (e : ℕ) {M : ℕ} (hM : 2 ≤ M) : Q e M = ∑ k ∈ T M, k ^ e := by
  rw [Q, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [T, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor <;> rintro ⟨hk, hc⟩
  · have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hc
      omega
    exact ⟨⟨by omega, by omega⟩, hc⟩
  · have hkM : k ≠ M := by
      rintro rfl
      simp at hc
      omega
    exact ⟨by omega, hc⟩

lemma sum_range_blocks {G : Type*} [AddCommMonoid G] (f : ℕ → G) (a b : ℕ) :
    ∑ k ∈ Finset.range (a * b), f k =
      ∑ j ∈ Finset.range a, ∑ r ∈ Finset.range b, f (j * b + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

lemma add_pow_succ_of_sq_zero {R : Type*} [CommRing R]
    (x t : R) (n : ℕ) (ht : t ^ 2 = 0) :
    (x + t) ^ (n + 1) = x ^ (n + 1) + ((n : R) + 1) * t * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x + t) (n + 1), ih]
    simp only [pow_succ, Nat.cast_succ]
    linear_combination ((n : R) + 1) * x ^ n * ht

lemma mul_add_pow_of_sq_zero {R : Type*} [CommRing R]
    (x t : R) (n : ℕ) (ht : t ^ 2 = 0) :
    t * (x + t) ^ n = t * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x + t) n, ← mul_assoc, ih, pow_succ x n]
    linear_combination x ^ n * ht

lemma odd_power_reflection {M : ℕ} (hM : 2 ≤ M) (n : ℕ) :
    2 * M * Q (2 * n + 1) M ≡ 0 [MOD M ^ 2] := by
  let R := ZMod (M ^ 2)
  let f (k : ℕ) : R :=
    if Nat.Coprime k M then (M : R) * (k : R) ^ (2 * n + 1) else 0
  have hsq : (M : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (M ^ 2) (M ^ 2)).mpr (dvd_refl _)
  have hpoint (k : ℕ) (hk : k ≤ M) : f k + f (M - k) = 0 := by
    by_cases hc : Nat.Coprime k M
    · have hcr := OMA.R_oeis_a290815_R1.coprime_sub_of_coprime hk hc
      have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
      simp only [f, if_pos hc, if_pos hcr, Nat.cast_sub hk, sub_eq_add_neg]
      rw [add_comm (M : R) (-(k : R)), mul_add_pow_of_sq_zero _ _ _ hsq,
        hodd.neg_pow, mul_neg, add_neg_cancel]
    · have hcr : ¬ Nat.Coprime (M - k) M := fun h =>
        hc ((Nat.coprime_self_sub_left hk).mp h)
      simp [f, hc, hcr]
  have hreflect :
      ∑ k ∈ Finset.range (M + 1), f (M - k) = ∑ k ∈ Finset.range (M + 1), f k := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (M + 1)
  have hsum : (∑ k ∈ Finset.range (M + 1), (f k + f (M - k))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact hpoint k (by have := Finset.mem_range.mp hk; omega)
  rw [Finset.sum_add_distrib, hreflect, ← two_mul] at hsum
  have hend : f M = 0 := by
    have hc : ¬ Nat.Coprime M M := by
      simp only [Nat.coprime_self]
      omega
    simp [f, hc]
  rw [Finset.sum_range_succ, hend, add_zero] at hsum
  have hQ : (∑ k ∈ Finset.range M, f k) = (M : R) * (Q (2 * n + 1) M : R) := by
    rw [Q, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hc : Nat.Coprime k M <;> simp [f, hc]
  rw [hQ] at hsum
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact (mul_assoc _ _ _).trans hsum

lemma shifted_block_modEq {M : ℕ} (hM : 2 ≤ M) (n j : ℕ) :
    (∑ k ∈ Finset.range M, if Nat.Coprime k M then (j * M + k) ^ (2 * n + 2) else 0)
      ≡ Q (2 * n + 2) M [MOD M ^ 2] := by
  let R := ZMod (M ^ 2)
  have hsq : (M : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (M ^ 2) (M ^ 2)).mpr (dvd_refl _)
  have hshift : ((j : R) * (M : R)) ^ 2 = 0 := by
    rw [mul_pow, hsq, mul_zero]
  have hpoint (k : ℕ) :
      (if Nat.Coprime k M then (j * M + k) ^ (2 * n + 2) else 0) ≡
        (if Nat.Coprime k M then k ^ (2 * n + 2) else 0) +
          ((n + 1) * j * (2 * M)) * (if Nat.Coprime k M then k ^ (2 * n + 1) else 0)
        [MOD M ^ 2] := by
    by_cases hc : Nat.Coprime k M
    · simp only [if_pos hc]
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [add_comm ((j : R) * (M : R)) (k : R)]
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega,
        add_pow_succ_of_sq_zero _ _ _ hshift]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      ring
    · simp [hc, Nat.ModEq.refl]
  have hblocks := Nat.ModEq.sum (s := Finset.range M) (fun k _ => hpoint k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hblocks
  change _ ≡ Q (2 * n + 2) M + ((n + 1) * j * (2 * M)) * Q (2 * n + 1) M
    [MOD M ^ 2] at hblocks
  have hcorr : ((n + 1) * j * (2 * M)) * Q (2 * n + 1) M ≡ 0 [MOD M ^ 2] := by
    simpa only [mul_assoc, mul_zero] using (odd_power_reflection hM n).mul_left ((n + 1) * j)
  simpa only [add_zero] using hblocks.trans ((Nat.ModEq.refl _).add hcorr)

lemma all_blocks_modEq {M : ℕ} (hM : 2 ≤ M) (n L : ℕ) :
    (∑ k ∈ Finset.range (L * M), if Nat.Coprime k M then k ^ (2 * n + 2) else 0)
      ≡ L * Q (2 * n + 2) M [MOD M ^ 2] := by
  rw [sum_range_blocks]
  have hblocks : (∑ j ∈ Finset.range L,
      ∑ k ∈ Finset.range M,
        if Nat.Coprime (j * M + k) M then (j * M + k) ^ (2 * n + 2) else 0)
      ≡ (∑ _ ∈ Finset.range L, Q (2 * n + 2) M) [MOD M ^ 2] := by
    apply Nat.ModEq.sum
    intro j _
    have hc (k : ℕ) : Nat.Coprime (j * M + k) M ↔ Nat.Coprime k M := by
      rw [add_comm, Nat.coprime_add_mul_right_left]
    simpa only [hc] using shifted_block_modEq hM n j
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] using hblocks

lemma sum_prime_multiples {M l : ℕ} (hl : Nat.Prime l) (hd : ¬ l ∣ M) (e : ℕ) :
    (∑ k ∈ Finset.range (l * M), if Nat.Coprime k M ∧ l ∣ k then k ^ e else 0) =
      l ^ e * Q e M := by
  rw [mul_comm l M, sum_range_blocks, Q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hlM := hl.coprime_iff_not_dvd.mpr hd
  have hc : Nat.Coprime (j * l) M ↔ Nat.Coprime j M := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨And.left, fun h => ⟨h, hlM⟩⟩
  have hj : l ∣ j * l := dvd_mul_left l j
  rw [Finset.sum_eq_single 0]
  · simp only [add_zero, hj, and_true, hc, mul_pow]
    split_ifs <;> simp [mul_comm]
  · intro r hr hr0
    have hnd : ¬ l ∣ j * l + r := by
      intro h
      exact hr0 (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_iff_right hj).mpr h)
        (Finset.mem_range.mp hr))
    simp [hnd]
  · intro h
    exact (h (Finset.mem_range.mpr hl.pos)).elim

private lemma coprime_prime_mul_iff {M l : ℕ} (hl : Nat.Prime l) (k : ℕ) :
    Nat.Coprime k (l * M) ↔ Nat.Coprime k M ∧ ¬ l ∣ k := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (m := l) (n := k),
    hl.coprime_iff_not_dvd, and_comm]

lemma prime_removal_dvd {M l : ℕ} (hM : 2 ≤ M) (hl : Nat.Prime l)
    (hd : l ∣ M) (n : ℕ) :
    Q (2 * n + 2) (l * M) ≡ l * Q (2 * n + 2) M [MOD M ^ 2] := by
  have hc (k : ℕ) : Nat.Coprime k (l * M) ↔ Nat.Coprime k M := by
    rw [coprime_prime_mul_iff hl]
    exact ⟨And.left, fun h => ⟨h, hl.coprime_iff_not_dvd.mp
      ((h.coprime_dvd_right hd).symm)⟩⟩
  change (∑ k ∈ Finset.range (l * M),
    if Nat.Coprime k (l * M) then k ^ (2 * n + 2) else 0) ≡
      l * Q (2 * n + 2) M [MOD M ^ 2]
  simp only [hc]
  exact all_blocks_modEq hM n l

lemma Q_add_prime_multiples {M l : ℕ} (hl : Nat.Prime l) (hd : ¬ l ∣ M) (e : ℕ) :
    Q e (l * M) + l ^ e * Q e M =
      ∑ k ∈ Finset.range (l * M), if Nat.Coprime k M then k ^ e else 0 := by
  rw [← sum_prime_multiples hl hd, Q, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [coprime_prime_mul_iff hl]
  by_cases hc : Nat.Coprime k M <;> by_cases hk : l ∣ k <;> simp [hc, hk]

lemma prime_removal_not_dvd {M l : ℕ} (hM : 2 ≤ M) (hl : Nat.Prime l)
    (hd : ¬ l ∣ M) (n : ℕ) :
    Q (2 * n + 2) (l * M) + l ^ (2 * n + 2) * Q (2 * n + 2) M
      ≡ l * Q (2 * n + 2) M [MOD M ^ 2] := by
  rw [Q_add_prime_multiples hl hd]
  exact all_blocks_modEq hM n l

private lemma prime_power_step {p a c : ℕ} (hp : Nat.Prime p) (ha : 0 < a)
    (hc : c ≤ a * 2) (n : ℕ) :
    Q (2 * n + 2) (p ^ (a + 1)) ≡ p * Q (2 * n + 2) (p ^ a) [MOD p ^ c] := by
  have hM : 2 ≤ p ^ a := hp.two_le.trans (Nat.le_self_pow ha.ne' p)
  have hd : p ∣ p ^ a := dvd_pow_self p ha.ne'
  have h := (prime_removal_dvd hM hp hd n).of_dvd
    (show p ^ c ∣ (p ^ a) ^ 2 by rw [← pow_mul]; exact pow_dvd_pow p hc)
  simpa only [pow_succ'] using h

lemma prime_power_lift {p : ℕ} (hp : Nat.Prime p) (n b : ℕ) :
    Q (2 * n + 2) (p ^ (b + 1)) ≡ p ^ b * Q (2 * n + 2) p [MOD p ^ (b + 1)] := by
  induction b with
  | zero => simp [Nat.ModEq.refl]
  | succ b ih =>
    refine (prime_power_step hp (a := b + 1) (c := b + 2) (by omega) (by omega) n).trans ?_
    simpa only [← mul_assoc, ← pow_succ'] using ih.mul_left' p

lemma prime_power_lift_enhanced {p : ℕ} (hp : Nat.Prime p) (n b : ℕ) :
    Q (2 * n + 2) (p ^ (b + 2)) ≡ p ^ b * Q (2 * n + 2) (p ^ 2) [MOD p ^ (b + 3)] := by
  induction b with
  | zero => simp [Nat.ModEq.refl]
  | succ b ih =>
    refine (prime_power_step hp (a := b + 2) (c := b + 4) (by omega) (by omega) n).trans ?_
    simpa only [← mul_assoc, ← pow_succ'] using ih.mul_left' p

lemma Q_zero_two : Q 0 2 ≡ 1 [MOD 4] := by decide

lemma Q_two_four : Q 2 4 ≡ 2 [MOD 8] := by decide

lemma Q_zero_four : Q 0 4 ≡ 2 [MOD 8] := by decide

lemma Q_zero_three : Q 0 3 ≡ 2 [MOD 3] := by decide

lemma Q_zero_five : Q 0 5 ≡ 4 [MOD 5] := by decide

lemma Q_eighteen_five : Q 18 5 ≡ 20 [MOD 25] := by decide

lemma Q_ninety_eight_twenty_five : Q 98 25 ≡ 100 [MOD 125] := by decide

private lemma pow_modEq_one_of_totient_dvd {k D t : ℕ}
    (hc : Nat.Coprime k D) (ht : D.totient ∣ t) : k ^ t ≡ 1 [MOD D] := by
  obtain ⟨u, rfl⟩ := ht
  simpa only [pow_mul, one_pow] using (Nat.ModEq.pow_totient hc).pow u

lemma A_modEq_pow_P_mul_Q {M D e s : ℕ} (hM : 2 ≤ M)
    (hc : Nat.Coprime (P M) D) (he : D.totient ∣ e + s) :
    A s M ≡ (P M) ^ s * Q e M [MOD D] := by
  rw [Q_eq_sum_T e hM, Finset.mul_sum, A]
  apply Nat.ModEq.sum
  intro k hk
  have hkD : k ∣ P M := Finset.dvd_prod_of_mem (fun x => x) hk
  have hpow := pow_modEq_one_of_totient_dvd (hc.coprime_dvd_left hkD) he
  have hp : (P M) ^ s * k ^ e = (P M / k) ^ s * k ^ (e + s) := by
    calc
      _ = (k * (P M / k)) ^ s * k ^ e := by rw [Nat.mul_div_cancel' hkD]
      _ = _ := by rw [mul_pow, pow_add]; ring
  rw [hp]
  simpa only [mul_one] using (hpow.mul_left ((P M / k) ^ s)).symm

lemma dvd_A_iff_dvd_Q {M D e s : ℕ} (hM : 2 ≤ M)
    (hc : Nat.Coprime (P M) D) (he : D.totient ∣ e + s) :
    D ∣ A s M ↔ D ∣ Q e M := by
  have h := A_modEq_pow_P_mul_Q hM hc he
  have hp := (hc.pow_left s).symm
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  constructor
  · intro hA
    apply Nat.ModEq.cancel_left_of_coprime hp
    simpa only [mul_zero] using h.symm.trans hA
  · intro hQ
    simpa only [mul_zero] using h.trans (hQ.mul_left ((P M) ^ s))

lemma Q_modEq_of_totient_dvd {M d D e f s : ℕ} (hM : 2 ≤ M) (hd : d ∣ D)
    (hc : Nat.Coprime (P M) D)
    (he : D.totient ∣ e + s) (hf : d.totient ∣ f + s) :
    Q e M ≡ Q f M [MOD d] := by
  rw [Q_eq_sum_T e hM, Q_eq_sum_T f hM]
  apply Nat.ModEq.sum
  intro k hk
  have hkD := hc.coprime_dvd_left (Finset.dvd_prod_of_mem (fun x => x) hk)
  have hkd := hkD.coprime_dvd_right hd
  have h := ((pow_modEq_one_of_totient_dvd hkD he).of_dvd hd).trans
    (pow_modEq_one_of_totient_dvd hkd hf).symm
  rw [pow_add, pow_add] at h
  exact Nat.ModEq.cancel_right_of_coprime (hkd.pow_left s).symm h

def e2 (b : ℕ) : ℕ := 2 * (3 * b + 1) + 2

def e4 (b : ℕ) : ℕ := 2 * (3 * b) + 2

lemma totient_eq_succ {D : ℕ} (hD : 0 < D) : ∃ b : ℕ, D.totient = b + 1 := by
  have h := Nat.totient_pos.mpr hD
  cases hphi : D.totient with
  | zero => omega
  | succ b => exact ⟨b, rfl⟩

lemma e2_add_two (b : ℕ) : e2 b + 2 = 6 * (b + 1) := by unfold e2; omega

lemma e4_add_four (b : ℕ) : e4 b + 4 = 6 * (b + 1) := by unfold e4; omega

lemma e2_eq_e4_add_two (b : ℕ) : e2 b = e4 b + 2 := by unfold e2 e4; omega

lemma totient_dvd_e2_add_two {D b : ℕ} (h : D.totient = b + 1) :
    D.totient ∣ e2 b + 2 := by rw [e2_add_two, ← h]; exact dvd_mul_left _ _

lemma totient_dvd_e4_add_four {D b : ℕ} (h : D.totient = b + 1) :
    D.totient ∣ e4 b + 4 := by rw [e4_add_four, ← h]; exact dvd_mul_left _ _

private lemma transfer_Q_base {M p r d e f s a : ℕ}
    (hM : 2 ≤ M) (hp : p ∣ M) (hd : d ∣ p ^ r)
    (he : (p ^ r).totient ∣ e + s) (hf : d.totient ∣ f + s)
    (hbase : Q f M ≡ a [MOD d]) : Q e M ≡ a [MOD d] :=
  (Q_modEq_of_totient_dvd hM hd (P_coprime_prime_pow hp r) he hf).trans hbase

lemma Q_e2_two {r b : ℕ} (h : (2 ^ r).totient = b + 1) (hd : 4 ∣ 2 ^ r) :
    Q (e2 b) 2 ≡ 1 [MOD 4] :=
  transfer_Q_base (p := 2) (by decide) (dvd_refl 2) hd
    (totient_dvd_e2_add_two h) (by decide) Q_zero_two

lemma Q_e4_two {r b : ℕ} (h : (2 ^ r).totient = b + 1) (hd : 4 ∣ 2 ^ r) :
    Q (e4 b) 2 ≡ 1 [MOD 4] :=
  transfer_Q_base (p := 2) (by decide) (dvd_refl 2) hd
    (totient_dvd_e4_add_four h) (by decide) Q_zero_two

lemma Q_e2_four {r b : ℕ} (h : (2 ^ r).totient = b + 1) (hd : 8 ∣ 2 ^ r) :
    Q (e2 b) 4 ≡ 2 [MOD 8] :=
  transfer_Q_base (p := 2) (by decide) (by decide) hd
    (totient_dvd_e2_add_two h) (by decide) Q_two_four

lemma Q_e4_four {r b : ℕ} (h : (2 ^ r).totient = b + 1) (hd : 8 ∣ 2 ^ r) :
    Q (e4 b) 4 ≡ 2 [MOD 8] :=
  transfer_Q_base (p := 2) (by decide) (by decide) hd
    (totient_dvd_e4_add_four h) (by decide) Q_zero_four

lemma Q_e2_three {r b : ℕ} (h : (3 ^ r).totient = b + 1) (hd : 3 ∣ 3 ^ r) :
    Q (e2 b) 3 ≡ 2 [MOD 3] :=
  transfer_Q_base (p := 3) (by decide) (dvd_refl 3) hd
    (totient_dvd_e2_add_two h) (by decide) Q_zero_three

lemma Q_e4_three {r b : ℕ} (h : (3 ^ r).totient = b + 1) (hd : 3 ∣ 3 ^ r) :
    Q (e4 b) 3 ≡ 2 [MOD 3] :=
  transfer_Q_base (p := 3) (by decide) (dvd_refl 3) hd
    (totient_dvd_e4_add_four h) (by decide) Q_zero_three

lemma Q_e4_five {r b : ℕ} (h : (5 ^ r).totient = b + 1) (hd : 5 ∣ 5 ^ r) :
    Q (e4 b) 5 ≡ 4 [MOD 5] :=
  transfer_Q_base (p := 5) (by decide) (dvd_refl 5) hd
    (totient_dvd_e4_add_four h) (by decide) Q_zero_five

lemma Q_e2_five {r b : ℕ} (h : (5 ^ r).totient = b + 1) (hd : 25 ∣ 5 ^ r) :
    Q (e2 b) 5 ≡ 20 [MOD 25] :=
  transfer_Q_base (p := 5) (by decide) (dvd_refl 5) hd
    (totient_dvd_e2_add_two h) (by decide) Q_eighteen_five

lemma Q_e2_twenty_five {r b : ℕ} (h : (5 ^ r).totient = b + 1) (hd : 125 ∣ 5 ^ r) :
    Q (e2 b) 25 ≡ 100 [MOD 125] :=
  transfer_Q_base (p := 5) (by decide) (by decide) hd
    (totient_dvd_e2_add_two h) (by decide) Q_ninety_eight_twenty_five

lemma Q_two_power_residues (a b : ℕ) (h : (2 ^ (a + 2)).totient = b + 1) :
    (Q (e2 b) (2 ^ (a + 1)) ≡ 2 ^ a [MOD 2 ^ (a + 2)]) ∧
    (Q (e4 b) (2 ^ (a + 1)) ≡ 2 ^ a [MOD 2 ^ (a + 2)]) := by
  cases a with
  | zero =>
    exact ⟨Q_e2_two h (by decide), Q_e4_two h (by decide)⟩
  | succ t =>
    have hd : 8 ∣ 2 ^ (t + 3) := pow_dvd_pow 2 (show 3 ≤ t + 3 by omega)
    have scale {v : ℕ} (hv : v ≡ 2 [MOD 8]) :
        2 ^ t * v ≡ 2 ^ (t + 1) [MOD 2 ^ (t + 3)] := by
      rw [pow_succ 2 t, pow_add 2 t 3]
      exact hv.mul_left' (2 ^ t)
    exact ⟨(prime_power_lift_enhanced (p := 2) (by decide) (3 * b + 1) t).trans
        (scale (Q_e2_four h hd)),
      (prime_power_lift_enhanced (p := 2) (by decide) (3 * b) t).trans
        (scale (Q_e4_four h hd))⟩

lemma Q_three_power_residues (a b : ℕ) (h : (3 ^ (a + 1)).totient = b + 1) :
    (Q (e2 b) (3 ^ (a + 1)) ≡ 2 * 3 ^ a [MOD 3 ^ (a + 1)]) ∧
    (Q (e4 b) (3 ^ (a + 1)) ≡ 2 * 3 ^ a [MOD 3 ^ (a + 1)]) := by
  have hd : 3 ∣ 3 ^ (a + 1) := dvd_pow_self 3 (by omega)
  have scale {v : ℕ} (hv : v ≡ 2 [MOD 3]) :
      3 ^ a * v ≡ 2 * 3 ^ a [MOD 3 ^ (a + 1)] := by
    rw [pow_succ, mul_comm 2 (3 ^ a)]
    exact hv.mul_left' (3 ^ a)
  exact ⟨(prime_power_lift (p := 3) (by decide) (3 * b + 1) a).trans
      (scale (Q_e2_three h hd)),
    (prime_power_lift (p := 3) (by decide) (3 * b) a).trans
      (scale (Q_e4_three h hd))⟩

private lemma square_of_odd (l : ℕ) (hl : ¬ 2 ∣ l) : ∃ t : ℕ, l ^ 2 = 1 + 4 * t := by
  let q := l / 2
  have h : l = 2 * q + 1 := by dsimp [q]; omega
  refine ⟨q * (q + 1), ?_⟩
  calc
    l ^ 2 = (2 * q + 1) ^ 2 := congrArg (fun x : ℕ => x ^ 2) h
    _ = _ := by ring

private lemma square_of_not_dvd_three (l : ℕ) (hl : ¬ 3 ∣ l) :
    ∃ t : ℕ, l ^ 2 = 1 + 3 * t := by
  let q := l / 3
  have h : l = 3 * q + 1 ∨ l = 3 * q + 2 := by dsimp [q]; omega
  rcases h with h | h
  · refine ⟨q * (3 * q + 2), ?_⟩
    calc
      l ^ 2 = (3 * q + 1) ^ 2 := congrArg (fun x : ℕ => x ^ 2) h
      _ = _ := by ring
  · refine ⟨q * (3 * q + 4) + 1, ?_⟩
    calc
      l ^ 2 = (3 * q + 2) ^ 2 := congrArg (fun x : ℕ => x ^ 2) h
      _ = _ := by ring

private lemma prime_mul_moment_invariant {M D d b l : ℕ} (hM : 2 ≤ M)
    (hD : D ∣ M ^ 2) (hl : Nat.Prime l)
    (hsquare : ¬ l ∣ M → ∃ t : ℕ, l ^ 2 = 1 + d * t)
    (hy : Q (e4 b) M ≡ Q (e2 b) M [MOD D])
    (hx : d * Q (e2 b) M ≡ 0 [MOD D]) :
    (Q (e4 b) (l * M) ≡ Q (e2 b) (l * M) [MOD D]) ∧
    (d * Q (e2 b) (l * M) ≡ 0 [MOD D]) := by
  have hmul (c : ℕ) : d * (c * Q (e2 b) M) ≡ 0 [MOD D] := by
    simpa only [mul_left_comm d c, mul_zero] using hx.mul_left c
  by_cases hd : l ∣ M
  · have hx' := (prime_removal_dvd hM hl hd (3 * b + 1)).of_dvd hD
    have hy' := (prime_removal_dvd hM hl hd (3 * b)).of_dvd hD
    exact ⟨hy'.trans ((hy.mul_left l).trans hx'.symm), (hx'.mul_left d).trans (hmul l)⟩
  · obtain ⟨t, ht⟩ := hsquare hd
    have hsq : l ^ 2 * Q (e2 b) M ≡ Q (e2 b) M [MOD D] := by
      rw [ht, add_mul, one_mul, mul_comm d t, mul_assoc]
      simpa only [add_zero, mul_zero] using (hx.mul_left t).add_left (Q (e2 b) M)
    have hcorr : l ^ e4 b * Q (e4 b) M ≡ l ^ e2 b * Q (e2 b) M [MOD D] := by
      have hpow : l ^ e2 b = l ^ e4 b * l ^ 2 := by rw [e2_eq_e4_add_two, pow_add]
      rw [hpow, mul_assoc]
      exact (hy.mul_left _).trans (hsq.mul_left _).symm
    have hx' : Q (e2 b) (l * M) + l ^ e2 b * Q (e2 b) M ≡
        l * Q (e2 b) M [MOD D] :=
      (prime_removal_not_dvd hM hl hd (3 * b + 1)).of_dvd hD
    have hy' : Q (e4 b) (l * M) + l ^ e4 b * Q (e4 b) M ≡
        l * Q (e4 b) M [MOD D] :=
      (prime_removal_not_dvd hM hl hd (3 * b)).of_dvd hD
    refine ⟨hcorr.add_right_cancel (hy'.trans ((hy.mul_left l).trans hx'.symm)), ?_⟩
    have htotal := (hx'.mul_left d).trans (hmul l)
    rw [mul_add] at htotal
    exact (hmul (l ^ e2 b)).add_right_cancel (by simpa only [add_zero] using htotal)

private lemma moment_invariant_of_mul {N D d b : ℕ} (hN : 2 ≤ N) (hD : D ∣ N ^ 2)
    (hsquare : ∀ l : ℕ, Nat.Prime l → ¬ l ∣ N → ∃ t : ℕ, l ^ 2 = 1 + d * t)
    (hy : Q (e4 b) N ≡ Q (e2 b) N [MOD D])
    (hx : d * Q (e2 b) N ≡ 0 [MOD D]) (n : ℕ) :
    (Q (e4 b) (N * n) ≡ Q (e2 b) (N * n) [MOD D]) ∧
    (d * Q (e2 b) (N * n) ≡ 0 [MOD D]) := by
  induction n using induction_on_primes with
  | zero => simp [Q, Nat.ModEq.refl]
  | one => simpa only [mul_one] using And.intro hy hx
  | prime_mul l n hl ih =>
    by_cases hn : n = 0
    · subst n
      simp [Q, Nat.ModEq.refl]
    · have hM : 2 ≤ N * n := hN.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))
      have hDM : D ∣ (N * n) ^ 2 := hD.trans (pow_dvd_pow_of_dvd (dvd_mul_right N n) 2)
      have hstep := prime_mul_moment_invariant hM hDM hl
        (fun h => hsquare l hl (fun hN' => h (hN'.trans (dvd_mul_right N n)))) ih.1 ih.2
      simpa only [mul_left_comm N l] using hstep

private lemma euler_moment_transfer {m D b : ℕ} (hm : 2 ≤ m)
    (hc : Nat.Coprime (P m) D) (hphi : D.totient = b + 1)
    (hy : Q (e4 b) m ≡ Q (e2 b) m [MOD D]) (hx : D ∣ A 2 m) : D ∣ A 4 m := by
  have hQ := (dvd_A_iff_dvd_Q hm hc (totient_dvd_e2_add_two hphi)).mp hx
  exact (dvd_A_iff_dvd_Q hm hc (totient_dvd_e4_add_four hphi)).mpr
    (Nat.modEq_zero_iff_dvd.mp (hy.trans (Nat.modEq_zero_iff_dvd.mpr hQ)))

private lemma pow_dvd_square_of_pow_dvd {p a r m : ℕ} (ha : r ≤ a * 2)
    (hd : p ^ a ∣ m) : p ^ r ∣ m ^ 2 :=
  (pow_dvd_pow p ha).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hd 2)

lemma two_power_dvd_A_four {m a : ℕ} (hm : 3 ≤ m) (ha : 1 ≤ a)
    (hd : 2 ^ a ∣ m) (hA : 2 ^ (a + 1) ∣ A 2 m) :
    2 ^ (a + 1) ∣ A 4 m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b, hφ⟩ := totient_eq_succ (pow_pos (by decide : 0 < (2 : ℕ)) (a + 2))
  obtain ⟨hx, hy⟩ := Q_two_power_residues a b hφ
  have hzero : 4 * Q (e2 b) (2 ^ (a + 1)) ≡ 0 [MOD 2 ^ (a + 2)] := by
    apply (hx.mul_left 4).trans
    apply Nat.modEq_zero_iff_dvd.mpr
    change 2 ^ (a + 2) ∣ 2 ^ 2 * 2 ^ a
    rw [← pow_add, add_comm 2 a]
  have hp : 2 ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
  have hY : Q (e4 b) m ≡ Q (e2 b) m [MOD 2 ^ (a + 2)] := by
    obtain ⟨n, rfl⟩ := hd
    exact (moment_invariant_of_mul (N := 2 ^ (a + 1))
      (Nat.le_self_pow (by omega) 2)
      (pow_dvd_square_of_pow_dvd (by omega) (dvd_refl _))
      (fun l hl hnd => square_of_odd l (fun h => by
        have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp h
        apply hnd
        simpa only [← heq] using hp))
      (hy.trans hx.symm) hzero n).1
  exact euler_moment_transfer (by omega) (P_coprime_prime_pow (hp.trans hd) _) hφ hY hA

lemma three_power_dvd_A_four {m a : ℕ} (hm : 3 ≤ m) (ha : 1 ≤ a)
    (hd : 3 ^ a ∣ m) (hA : 3 ^ a ∣ A 2 m) :
    3 ^ a ∣ A 4 m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b, hφ⟩ := totient_eq_succ (pow_pos (by decide : 0 < (3 : ℕ)) (a + 1))
  obtain ⟨hx, hy⟩ := Q_three_power_residues a b hφ
  have hzero : 3 * Q (e2 b) (3 ^ (a + 1)) ≡ 0 [MOD 3 ^ (a + 1)] := by
    apply (hx.mul_left 3).trans
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨2, by rw [pow_succ]; ring⟩
  have hp : 3 ∣ 3 ^ (a + 1) := dvd_pow_self 3 (by omega)
  have hY : Q (e4 b) m ≡ Q (e2 b) m [MOD 3 ^ (a + 1)] := by
    obtain ⟨n, rfl⟩ := hd
    exact (moment_invariant_of_mul (N := 3 ^ (a + 1))
      ((by decide : 2 ≤ 3).trans (Nat.le_self_pow (by omega) 3))
      (pow_dvd_square_of_pow_dvd (by omega) (dvd_refl _))
      (fun l hl hnd => square_of_not_dvd_three l (fun h => by
        have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp h
        apply hnd
        simpa only [← heq] using hp))
      (hy.trans hx.symm) hzero n).1
  exact euler_moment_transfer (by omega) (P_coprime_prime_pow (hp.trans hd) _) hφ hY hA

lemma two_power_dvd_A_four_of_square_dvd {m a : ℕ} (hm : 3 ≤ m) (ha : 1 ≤ a)
    (hd : 2 ^ a ∣ m) (hA : m ^ 2 ∣ A 2 m) :
    2 ^ (a + 1) ∣ A 4 m :=
  two_power_dvd_A_four hm ha hd ((pow_dvd_square_of_pow_dvd (by omega) hd).trans hA)

lemma three_power_dvd_A_four_of_square_dvd {m a : ℕ} (hm : 3 ≤ m) (ha : 1 ≤ a)
    (hd : 3 ^ a ∣ m) (hA : m ^ 2 ∣ A 2 m) :
    3 ^ a ∣ A 4 m :=
  three_power_dvd_A_four hm ha hd ((pow_dvd_square_of_pow_dvd (by omega) hd).trans hA)

lemma Q_five_power_residues (a b : ℕ) (h : (5 ^ (a + 2)).totient = b + 1) :
    (Q (e2 b) (5 ^ (a + 1)) ≡ 4 * 5 ^ (a + 1) [MOD 5 ^ (a + 2)]) ∧
    (Q (e4 b) (5 ^ (a + 1)) ≡ 4 * 5 ^ a [MOD 5 ^ (a + 1)]) := by
  constructor
  · cases a with
    | zero => exact Q_e2_five h (by decide)
    | succ t =>
      have hd : 125 ∣ 5 ^ (t + 3) := pow_dvd_pow 5 (show 3 ≤ t + 3 by omega)
      have hbase := (Q_e2_twenty_five h hd).mul_left' (5 ^ t)
      have hr : 5 ^ t * 100 = 4 * 5 ^ (t + 2) := by rw [pow_add]; ring
      have hs : 5 ^ t * Q (e2 b) 25 ≡ 4 * 5 ^ (t + 2) [MOD 5 ^ (t + 3)] := by
        rw [pow_add 5 t 3, ← hr]
        exact hbase
      exact (prime_power_lift_enhanced (p := 5) (by decide) (3 * b + 1) t).trans hs
  · have hd : 5 ∣ 5 ^ (a + 2) := dvd_pow_self 5 (by omega)
    have hbase := (Q_e4_five h hd).mul_left' (5 ^ a)
    exact (prime_power_lift (p := 5) (by decide) (3 * b) a).trans
      (by simpa only [e4, pow_succ, mul_comm 4 (5 ^ a)] using hbase)

private lemma dvd_of_add_modEq {D x y z : ℕ} (h : x + y ≡ z [MOD D])
    (hy : D ∣ y) (hz : D ∣ z) : D ∣ x := by
  apply Nat.modEq_zero_iff_dvd.mp
  exact (Nat.modEq_zero_iff_dvd.mpr hy).add_right_cancel
    (by simpa only [add_zero] using h.trans (Nat.modEq_zero_iff_dvd.mpr hz))

private lemma prime_removal_sub_modEq {M l : ℕ} (hM : 2 ≤ M) (hl : Nat.Prime l)
    (hd : ¬ l ∣ M) (n : ℕ) :
    Q (2 * n + 2) (l * M) + (l ^ (2 * n + 2) - l) * Q (2 * n + 2) M
      ≡ 0 [MOD M ^ 2] := by
  have hle : l ≤ l ^ (2 * n + 2) := Nat.le_self_pow (by omega) l
  have he : l + (l ^ (2 * n + 2) - l) = l ^ (2 * n + 2) := Nat.add_sub_of_le hle
  have h := prime_removal_not_dvd hM hl hd n
  rw [← he, add_mul, add_left_comm] at h
  exact Nat.ModEq.add_left_cancel' _ (by simpa only [add_zero] using h)

private lemma five_dvd_fourth_multiplier {l a b : ℕ} (hphi : (5 ^ (a + 2)).totient = b + 1)
    (hnot : ¬ 5 ∣ l) (hc : 5 ∣ l ^ e2 b - l) :
    5 ∣ l ^ e4 b - l := by
  have hlD := Nat.prime_five.coprime_pow_of_not_dvd (m := a + 2) hnot
  have h5 : 5 ∣ 5 ^ (a + 2) := dvd_pow_self 5 (by omega)
  have heuler := (pow_modEq_one_of_totient_dvd hlD (totient_dvd_e2_add_two hphi)).of_dvd h5
  have hle2 : l ≤ l ^ e2 b := Nat.le_self_pow (by unfold e2; omega) l
  have hle4 : l ≤ l ^ e4 b := Nat.le_self_pow (by unfold e4; omega) l
  have hx : l ^ e2 b ≡ l [MOD 5] := by
    simpa only [Nat.add_sub_of_le hle2, add_zero] using (Nat.modEq_zero_iff_dvd.mpr hc).add_left l
  rw [pow_add] at heuler
  have hcube : l ^ 3 ≡ 1 [MOD 5] :=
    (by rw [pow_succ']; exact (hx.mul_right (l ^ 2)).symm.trans heuler)
  have hroot : ∀ z : ZMod 5, z ^ 3 = 1 → z = 1 := by decide
  have hl1 : l ≡ 1 [MOD 5] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_one]
    apply hroot
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcube
  have hy := (hl1.pow (e4 b)).trans (by simp only [one_pow]; exact hl1.symm)
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' l
  simpa only [Nat.add_sub_of_le hle4, add_zero] using hy

private lemma five_moment_step {a b M l : ℕ} (hM : 2 ≤ M) (hl : Nat.Prime l)
    (hN : 5 ^ (a + 1) ∣ M) (hphi : (5 ^ (a + 2)).totient = b + 1)
    (hY : 5 ^ a ∣ Q (e4 b) M)
    (hXY : 5 ^ (a + 2) ∣ Q (e2 b) M → 5 ^ (a + 1) ∣ Q (e4 b) M) :
    (5 ^ a ∣ Q (e4 b) (l * M)) ∧
    (5 ^ (a + 2) ∣ Q (e2 b) (l * M) → 5 ^ (a + 1) ∣ Q (e4 b) (l * M)) := by
  have hD := pow_dvd_square_of_pow_dvd (r := a + 2) (by omega) hN
  have hD1 : 5 ^ (a + 1) ∣ 5 ^ (a + 2) := pow_dvd_pow 5 (by omega)
  have hD0 : 5 ^ a ∣ 5 ^ (a + 1) := pow_dvd_pow 5 (by omega)
  have hsmall (h : ¬ l ∣ M) : ¬ 5 ∣ l := fun h5 => by
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hl).mp h5
    exact h (by rw [← heq]; exact (dvd_pow_self 5 (by omega)).trans hN)
  by_cases hd : l ∣ M
  · have hx := (prime_removal_dvd hM hl hd (3 * b + 1)).of_dvd hD
    have hy := (prime_removal_dvd hM hl hd (3 * b)).of_dvd (hD1.trans hD)
    refine ⟨Nat.modEq_zero_iff_dvd.mp ((hy.of_dvd hD0).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hY l))), ?_⟩
    intro hx'
    apply Nat.modEq_zero_iff_dvd.mp
    apply hy.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    by_cases heq : l = 5
    · subst l
      simpa only [e4, pow_succ'] using Nat.mul_dvd_mul_left 5 hY
    · have hcop : Nat.Coprime (5 ^ (a + 2)) l :=
        (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h =>
          heq ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hl).mp h).symm)).pow_left _
      have hprod := Nat.modEq_zero_iff_dvd.mp (hx.symm.trans (Nat.modEq_zero_iff_dvd.mpr hx'))
      exact dvd_mul_of_dvd_right (hXY (hcop.dvd_of_dvd_mul_left hprod)) l
  · let c2 := l ^ e2 b - l
    let c4 := l ^ e4 b - l
    have hx : Q (e2 b) (l * M) + c2 * Q (e2 b) M ≡ 0 [MOD 5 ^ (a + 2)] :=
      (prime_removal_sub_modEq hM hl hd (3 * b + 1)).of_dvd hD
    have hy : Q (e4 b) (l * M) + c4 * Q (e4 b) M ≡ 0 [MOD 5 ^ (a + 1)] :=
      (prime_removal_sub_modEq hM hl hd (3 * b)).of_dvd (hD1.trans hD)
    refine ⟨dvd_of_add_modEq (hy.of_dvd hD0) (dvd_mul_of_dvd_right hY c4) (dvd_zero _), ?_⟩
    intro hx'
    apply dvd_of_add_modEq hy _ (dvd_zero _)
    by_cases hc : 5 ∣ c2
    · have hc4 : 5 ∣ c4 := five_dvd_fourth_multiplier hphi (hsmall hd) hc
      simpa only [pow_succ'] using Nat.mul_dvd_mul hc4 hY
    · have hcop := Nat.prime_five.coprime_pow_of_not_dvd (m := a + 2) hc
      rw [add_comm (Q (e2 b) (l * M))] at hx
      have hprod := dvd_of_add_modEq hx hx' (dvd_zero _)
      exact dvd_mul_of_dvd_right (hXY (hcop.symm.dvd_of_dvd_mul_left hprod)) c4

private lemma five_moment_invariant (a b : ℕ) (hphi : (5 ^ (a + 2)).totient = b + 1)
    (n : ℕ) :
    (5 ^ a ∣ Q (e4 b) (5 ^ (a + 1) * n)) ∧
    (5 ^ (a + 2) ∣ Q (e2 b) (5 ^ (a + 1) * n) →
      5 ^ (a + 1) ∣ Q (e4 b) (5 ^ (a + 1) * n)) := by
  induction n using induction_on_primes with
  | zero => simp [Q]
  | one =>
    simp only [mul_one]
    obtain ⟨hx, hy⟩ := Q_five_power_residues a b hphi
    have hd : 5 ^ a ∣ 5 ^ (a + 1) := pow_dvd_pow 5 (by omega)
    refine ⟨Nat.modEq_zero_iff_dvd.mp ((hy.of_dvd hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))), ?_⟩
    intro h
    have hbad := Nat.modEq_zero_iff_dvd.mp (hx.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
    have hpos : 0 < 5 ^ (a + 1) := pow_pos (by decide) _
    have hle := Nat.le_of_dvd (show 0 < 4 * 5 ^ (a + 1) by omega) hbad
    rw [pow_succ 5 (a + 1)] at hle
    omega
  | prime_mul l n hl ih =>
    by_cases hn : n = 0
    · subst n
      simp [Q]
    · have hM : 2 ≤ 5 ^ (a + 1) * n :=
        (by decide : 2 ≤ 5).trans ((Nat.le_self_pow (by omega) 5).trans
          (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)))
      have hstep := five_moment_step hM hl (dvd_mul_right (5 ^ (a + 1)) n) hphi ih.1 ih.2
      simpa only [mul_left_comm (5 ^ (a + 1)) l] using hstep

lemma five_power_dvd_A_four {m a : ℕ} (hm : 3 ≤ m) (ha : 1 ≤ a)
    (hd : 5 ^ a ∣ m) (hA : 5 ^ (a + 1) ∣ A 2 m) : 5 ^ a ∣ A 4 m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b, hφ⟩ := totient_eq_succ (pow_pos (by decide : 0 < (5 : ℕ)) (a + 2))
  have hp : 5 ∣ m := (dvd_pow_self 5 (by omega)).trans hd
  have hM : 2 ≤ m := by omega
  have hc := P_coprime_prime_pow hp (a + 2)
  have hX := (dvd_A_iff_dvd_Q hM hc (totient_dvd_e2_add_two hφ)).mp hA
  have hY : 5 ^ (a + 1) ∣ Q (e4 b) m := by
    obtain ⟨n, rfl⟩ := hd
    exact (five_moment_invariant a b hφ n).2 hX
  have hd' : 5 ^ (a + 1) ∣ 5 ^ (a + 2) := pow_dvd_pow 5 (by omega)
  have h := (A_modEq_pow_P_mul_Q hM hc (totient_dvd_e4_add_four hφ)).of_dvd hd'
  exact Nat.modEq_zero_iff_dvd.mp (h.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hY _)))

lemma five_power_dvd_A_four_of_square_dvd {m a : ℕ} (hm : 3 ≤ m) (ha : 1 ≤ a)
    (hd : 5 ^ a ∣ m) (hA : m ^ 2 ∣ A 2 m) : 5 ^ a ∣ A 4 m :=
  five_power_dvd_A_four hm ha hd ((pow_dvd_square_of_pow_dvd (by omega) hd).trans hA)

lemma Q_two_mul_modEq {p : ℕ} (hp : ¬ 2 ∣ p) (e : ℕ) :
    Q e (2 * p) ≡ Q e p [MOD p] := by
  unfold Q
  rw [sum_range_blocks, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, zero_mul, one_mul,
    ← Finset.sum_add_distrib]
  apply Nat.ModEq.sum
  intro k _
  have hcop : Nat.Coprime (p + k) p ↔ Nat.Coprime k p := by
    rw [add_comm, Nat.coprime_add_self_left]
  have hpar : (¬ 2 ∣ p + k) ↔ 2 ∣ k := by omega
  have hshift : p + k ≡ k [MOD p] := by
    simpa only [mul_one] using
      (Nat.ModEq.modulus_mul_add : p * 1 + k ≡ k [MOD p])
  simp only [coprime_prime_mul_iff Nat.prime_two, hcop, hpar]
  by_cases hc : Nat.Coprime k p <;> by_cases hk : 2 ∣ k <;>
    simp [hc, hk, Nat.ModEq.refl]
  simpa only [if_pos hc] using hshift.pow e

lemma Q_e4_large_prime_modEq_zero {p a b : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (ha : 1 ≤ a) (hphi : (p ^ a).totient = b + 1) :
    Q (e4 b) p ≡ 0 [MOD p] := by
  have hodd : ¬ 2 ∣ p := fun h => by
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hrem := (prime_removal_not_dvd hp.two_le Nat.prime_two hodd (3 * b)).of_dvd
    (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))
  have hsum := ((Q_two_mul_modEq hodd (e4 b)).symm.add_right
    (2 ^ e4 b * Q (e4 b) p)).trans hrem
  rw [two_mul] at hsum
  have hscale := (Nat.ModEq.add_left_cancel' _ hsum).mul_left 16
  have hc : Nat.Coprime 2 (p ^ a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_right a
  have he := (pow_modEq_one_of_totient_dvd hc (totient_dvd_e4_add_four hphi)).of_dvd
    (dvd_pow_self p (by omega : a ≠ 0))
  have hmul : 2 ^ (e4 b + 4) * Q (e4 b) p = 16 * (2 ^ e4 b * Q (e4 b) p) := by
    rw [pow_add]
    ring
  have he' : Q (e4 b) p ≡ 16 * (2 ^ e4 b * Q (e4 b) p) [MOD p] := by
    simpa only [hmul, one_mul] using (he.mul_right (Q (e4 b) p)).symm
  have hQ : Q (e4 b) p ≡ 16 * Q (e4 b) p [MOD p] := he'.trans hscale
  have h15 : ¬ p ∣ 15 := by
    intro h
    have h' : p ∣ 3 * 5 := h
    rcases hp.dvd_mul.mp h' with h3 | h5
    · have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      omega
    · have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5
      omega
  apply Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr h15)
  apply Nat.ModEq.add_left_cancel' (Q (e4 b) p)
  simpa only [mul_zero, add_zero, show Q (e4 b) p + 15 * Q (e4 b) p =
    16 * Q (e4 b) p by omega] using hQ.symm

private lemma even_power_dvd_Q_of_mul {N D : ℕ} (hN : 2 ≤ N) (hD : D ∣ N ^ 2)
    (n : ℕ) (hQ : D ∣ Q (2 * n + 2) N) (k : ℕ) : D ∣ Q (2 * n + 2) (N * k) := by
  induction k using induction_on_primes with
  | zero => simp [Q]
  | one => simpa only [mul_one] using hQ
  | prime_mul l k hl ih =>
    rw [mul_left_comm N l]
    by_cases hk : k = 0
    · subst k
      simp [Q]
    · have hM : 2 ≤ N * k := hN.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk))
      have hd : D ∣ (N * k) ^ 2 := hD.trans (pow_dvd_pow_of_dvd (dvd_mul_right N k) 2)
      by_cases h : l ∣ N * k
      · have he := (prime_removal_dvd hM hl h n).of_dvd hd
        exact Nat.modEq_zero_iff_dvd.mp (he.trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ih l)))
      · exact dvd_of_add_modEq ((prime_removal_not_dvd hM hl h n).of_dvd hd)
          (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_right ih l)

lemma large_prime_power_dvd_A_four {m p a : ℕ} (hm : 3 ≤ m) (hp : Nat.Prime p)
    (hp7 : 7 ≤ p) (ha : 1 ≤ a) (hd : p ^ a ∣ m) : p ^ a ∣ A 4 m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b, hphi⟩ := totient_eq_succ (pow_pos hp.pos (a + 1))
  have hbase := (Q_e4_large_prime_modEq_zero hp hp7 (by omega) hphi).mul_left' (p ^ a)
  have hlift := prime_power_lift hp (3 * b) a
  have hzero : p ^ (a + 1) ∣ Q (e4 b) (p ^ (a + 1)) :=
    Nat.modEq_zero_iff_dvd.mp (hlift.trans (by simpa only [e4, pow_succ, mul_zero] using hbase))
  have hQ : p ^ (a + 1) ∣ Q (e4 b) m := by
    obtain ⟨k, rfl⟩ := hd
    exact even_power_dvd_Q_of_mul (N := p ^ (a + 1))
      (hp.two_le.trans (Nat.le_self_pow (by omega) p))
      (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) (3 * b) hzero k
  have hc := P_coprime_prime_pow ((dvd_pow_self p (by omega : a + 1 ≠ 0)).trans hd) (a + 1)
  exact (dvd_A_iff_dvd_Q (by omega : 2 ≤ m) hc (totient_dvd_e4_add_four hphi)).mpr hQ

private lemma dvd_B_of_square_dvd_A_two {m : ℕ} (hm : 3 ≤ m) (hA2 : m ^ 2 ∣ A 2 m) :
    m ∣ B m := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd (B m) m).mpr
  intro p a hp hd
  by_cases ha0 : a = 0
  · simp [ha0]
  have ha : 1 ≤ a := by omega
  by_cases hp2 : p = 2
  · subst p
    have hA4 := two_power_dvd_A_four_of_square_dvd hm ha hd hA2
    have hdiv : 2 ^ (a + 1) ∣ m ^ 2 := pow_dvd_square_of_pow_dvd (by omega) hd
    have h := (A_four_modEq_two_B hm).of_dvd hdiv
    have hB := Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hA4))
    rw [pow_succ' 2 a] at hB
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hB
  · have hA4 : p ^ a ∣ A 4 m := by
      by_cases hp3 : p = 3
      · subst p
        exact three_power_dvd_A_four_of_square_dvd hm ha hd hA2
      by_cases hp5 : p = 5
      · subst p
        exact five_power_dvd_A_four_of_square_dvd hm ha hd hA2
      have hp7 : 7 ≤ p := by
        have hpmin := hp.two_le
        by_contra! hlt
        interval_cases p <;> contradiction
      exact large_prime_power_dvd_A_four hm hp hp7 ha hd
    have hdiv : p ^ a ∣ m ^ 2 := pow_dvd_square_of_pow_dvd (by omega) hd
    have h := (A_four_modEq_two_B hm).of_dvd hdiv
    have hB := Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hA4))
    have hcop : Nat.Coprime (p ^ a) 2 :=
      (hp.coprime_iff_not_dvd.mpr
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).pow_left a
    exact hcop.dvd_of_dvd_mul_left hB

end A290815

open A290815 in
theorem OMA.solution : OMA.R_oeis_a290815_R1.H1 := by
  intro m hm h
  have hA1 : m ^ 4 ∣ A 1 m := (modulus_pow_dvd_A_iff_dvd_num 1 m 4).mpr h
  have h3 : (m : ℤ) ^ 3 ∣ (OMA.S_oeis_a290815.H 1 m).num :=
    (pow_dvd_pow (m : ℤ) (by decide : 3 ≤ 4)).trans h
  have hA2 : m ^ 2 ∣ A 2 m :=
    (modulus_pow_dvd_A_iff_dvd_num 2 m 2).mpr
      (OMA.R_oeis_a290815_R1.solve_le_three (e := 3) hm (by decide) (by decide) h3)
  have hB := A290815.dvd_B_of_square_dvd_A_two hm hA2
  have hfirst : m ^ 4 ∣ 2 * (P m) ^ 3 * A 1 m := dvd_mul_of_dvd_right hA1 _
  have hrhs : m ^ 4 ∣ m ^ 3 * B m := by
    rw [pow_succ m 3]
    exact Nat.mul_dvd_mul_left (m ^ 3) hB
  have htotal : m ^ 4 ∣ 2 * (P m) ^ 3 * A 1 m + m * (P m) ^ 2 * A 2 m := by
    rw [natural_pairing_identity hm]
    exact hrhs
  have hsecond := (Nat.dvd_add_iff_right hfirst).mpr htotal
  rw [pow_succ' m 3, mul_assoc] at hsecond
  have hcancel := Nat.dvd_of_mul_dvd_mul_left (show 0 < m by omega) hsecond
  have hc : Nat.Coprime (m ^ 3) ((P m) ^ 2) :=
    ((OMA.R_oeis_a290815_R1.prod_T_coprime m).symm.pow_left 3).pow_right 2
  exact (modulus_pow_dvd_A_iff_dvd_num 2 m 3).mp (hc.dvd_of_dvd_mul_left hcancel)
