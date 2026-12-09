import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Odd primitive abundant numbers below 10^21 with 9 prime factors, v_3(n) = 12, 5 \nmid n, 7 | n

For any odd primitive abundant `n < 10^21` with `n.primeFactors.card = 9`, `3 ^ 12 || n`,
`5 \nmid n`, and `7 | n`, write `n = 3 ^ 12 * m` with `3 \nmid m` and `E = sigma 1 n - 2 * n`.
If `m` were a perfect square then `n ≥ 3^12 * (7 * 11 * 13 * 17 * 19 * 23 * 29 * 31)^2 > 10^21`,
contradiction; hence at least one prime in `m` has odd exponent, so `2 | sigma 1 m` and `E` is even.

We split into two cases:
1. Small excess `E ≤ 86`: a 3,211-node kernel-verified branch-and-bound search combining size,
   abundancy, an 87-bit prefix divisor bitmask, and the residue obstruction
   `sigma 1 b | 2 * b * r + E` proves every surviving branch already has `E` as a subset sum of
   proper divisors of `n`.
2. Large excess `87 ≤ E`: abundancy forces the smallest prime factor `p2` above `7` to lie in
   `{11, 13, 17, 19, 23, 29, 31, 37, 41, 43}`. For all 10 values of `p2`, a kernel-verified
   bitmask + greedy check establishes subset-sum coverage `[87, sigma 1 b4 - b4 - 87]` for
   `b4 = 3 ^ 4 * 7 * p2`. Eight steps of ternary lifting (using `{0, 1, 8} ⊆ subset sums of
   (7 * p2).divisors`) lift coverage to `b0 = 3 ^ 12 * 7 * p2`, with `sigma 1 b0 - b0 ≥ 3.56 * 10^7`
   and `3 * b0 ≤ 4 * (sigma 1 b0 - b0)`. Six dynamic coprime lifts under `n < 10^21` extend coverage
   to the squarefree divisor `b1 = b0 * p3 * p4 * p5 * p6 * p7 * p8 ∣ n`, giving
   `sigma 1 b1 - b1 - 87 ≥ 2.66 * 10^15`. Finally, deficiency of `n / 3` forces
   `E < sigma 1 m < 2.51 * 10^15`, so `E` lies in the covered interval of
   `b1.properDivisors ⊆ n.properDivisors`.
-/

namespace OMA.Erdos470Card9Not5SevenV312

open Finset ArithmeticFunction

private abbrev LIMIT : ℕ := 10 ^ 21
private abbrev B3 : ℕ := 3 ^ 12
private abbrev S3 : ℕ := 797161

/- Section 1: Elementary sigma, subset-sum coverage, ternary lifting, and coprime lifting -/

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    pow_zero] at h
  omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (e + 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [hp1, pow_succ] at h
  omega

private lemma sigma_mul_pred_lt_of_le {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigma 1 (p ^ e) * (b - 1) < p ^ e * b := by
  have h1 := sigma_prime_pow_mul_pred_lt hp e
  have h2 : sigma 1 (p ^ e) * (b - 1) * (p - 1) < p ^ e * b * (p - 1) := by
    have hmul : (b - 1) * p ≤ b * (p - 1) := by
      zify [show 1 ≤ b by omega, show 1 ≤ p by omega]
      nlinarith only [hbp]
    have hstep1 : sigma 1 (p ^ e) * (b - 1) * (p - 1) < p ^ e * p * (b - 1) := by
      have hm := Nat.mul_lt_mul_of_pos_right h1 (show 0 < b - 1 by omega)
      linarith only [hm]
    have hstep2 : p ^ e * p * (b - 1) ≤ p ^ e * b * (p - 1) := by
      calc p ^ e * p * (b - 1) = p ^ e * ((b - 1) * p) := by ring
        _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ hmul
        _ = p ^ e * b * (p - 1) := by ring
    exact lt_of_lt_of_le hstep1 hstep2
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma sigma_odd_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (e : ℕ) :
    sigma 1 (p ^ e) % 2 = (e + 1) % 2 := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : p ^ (e + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hp2, one_pow]; rfl
    rw [hpow]
    omega

private lemma sigma_eq_properSum_add_self (n : ℕ) :
    sigma 1 n = n.properDivisors.sum id + n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    rfl

private lemma deficient_sigma {d : ℕ} (hd0 : d ≠ 0) (hd : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at hd
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd0, Finset.sum_insert hn]
  omega

private lemma pseudoOfExcess {n E : ℕ} (hn : 0 < n) {T : Finset ℕ}
    (hT : T ⊆ n.properDivisors) (hsum : T.sum id = E)
    (hE : sigma 1 n = 2 * n + E) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have h1 := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  have h2 := sigma_eq_properSum_add_self n
  change T.sum (fun d : ℕ => d) = E at hsum
  change sigma 1 n = n.properDivisors.sum (fun d : ℕ => d) + n at h2
  omega

private def Covers (S : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ U → ∃ T ⊆ S, T.sum id = x

private lemma covers_mono {S1 S2 : Finset ℕ} {L U : ℕ} (hsub : S1 ⊆ S2)
    (h : Covers S1 L U) : Covers S2 L U := fun x hx1 hx2 => by
  obtain ⟨T, hT, hsum⟩ := h x hx1 hx2
  exact ⟨T, hT.trans hsub, hsum⟩

private lemma covers_union {S : Finset ℕ} {L1 U1 L2 U2 : ℕ}
    (h1 : Covers S L1 U1) (h2 : Covers S L2 U2) (hgap : L2 ≤ U1 + 1) :
    Covers S L1 U2 := fun x hx1 hx2 => by
  by_cases hx : x ≤ U1
  · exact h1 x hx1 hx
  · exact h2 x (by omega) hx2

private lemma covers_insert {S : Finset ℕ} {L U d : ℕ}
    (h : Covers S L U) (hd : d ∉ S) (hgap : L + d ≤ U + 1) :
    Covers (insert d S) L (U + d) := by
  intro x hx1 hx2
  by_cases hle : x ≤ U
  · obtain ⟨T, hT, hsum⟩ := h x hx1 hle
    exact ⟨T, hT.trans (Finset.subset_insert d S), hsum⟩
  · obtain ⟨T, hT, hsum⟩ := h (x - d) (by omega) (by omega)
    have hdT : d ∉ T := fun hm => hd (hT hm)
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert hdT, hsum]
    simp only [id_eq]
    omega

private lemma covers_symm {S : Finset ℕ} {L U : ℕ}
    (h : Covers S L U) (hmid : S.sum id ≤ 2 * U + 1) :
    Covers S L (S.sum id - L) := by
  intro x hx1 hx2
  by_cases hle : x ≤ U
  · exact h x hx1 hle
  · obtain ⟨T, hTS, hsum⟩ := h (S.sum id - x) (by omega) (by omega)
    refine ⟨S \ T, Finset.sdiff_subset, ?_⟩
    have hdiff := Finset.sum_sdiff (f := id) hTS
    change (S \ T).sum id + T.sum id = S.sum id at hdiff
    omega

private lemma covers_scale_union {S1 S2 : Finset ℕ} {L1 U1 L2 U2 q : ℕ}
    (hdisj : Disjoint S1 (S2.image (q * ·)))
    (h1 : Covers S1 L1 U1) (h2 : Covers S2 L2 U2)
    (hq : 0 < q) (hstep : L1 + q ≤ U1 + 1) (hLU2 : L2 ≤ U2) :
    Covers (S1 ∪ S2.image (q * ·)) (L1 + q * L2) (U1 + q * U2) := by
  intro x hx1 hx2
  have hdiv_le : L2 ≤ (x - L1) / q :=
    (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)
  let z := min U2 ((x - L1) / q)
  have hzL : L2 ≤ z := le_min hLU2 hdiv_le
  have hzU : z ≤ U2 := min_le_left _ _
  have hqz_le : q * z ≤ x - L1 := by
    have h1' : z ≤ (x - L1) / q := min_le_right _ _
    have h2' := Nat.mul_le_mul_left q h1'
    exact h2'.trans (Nat.mul_div_le (x - L1) q)
  let y := x - q * z
  have hyL : L1 ≤ y := by omega
  have hyU : y ≤ U1 := by
    by_cases hmin : U2 ≤ (x - L1) / q
    · have hz_eq : z = U2 := min_eq_left hmin
      dsimp only [y]; rw [hz_eq]; omega
    · have hz_eq : z = (x - L1) / q := min_eq_right (by omega)
      have hrem : x - L1 < q * (z + 1) := by
        rw [hz_eq]
        exact Nat.lt_mul_div_succ (x - L1) hq
      dsimp only [y]
      rw [mul_add, mul_one] at hrem
      omega
  obtain ⟨T1, hT1, hs1⟩ := h1 y hyL hyU
  obtain ⟨T2, hT2, hs2⟩ := h2 z hzL hzU
  have hdisjT : Disjoint T1 (T2.image (q * ·)) :=
    Disjoint.mono hT1 (Finset.image_subset_image hT2) hdisj
  refine ⟨T1 ∪ T2.image (q * ·), Finset.union_subset_union hT1 (Finset.image_subset_image hT2), ?_⟩
  rw [Finset.sum_union hdisjT, hs1,
      Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hq hab)]
  have hsc : ∑ a ∈ T2, id (q * a) = q * T2.sum id := by
    rw [Finset.mul_sum]; simp only [id_eq]
  rw [hsc, hs2]
  omega

private lemma properDivisors_mul_prime_coprime {A q : ℕ} (hq : q.Prime) (hcop : A.Coprime q) :
    (A * q).properDivisors =
      insert A (A.properDivisors ∪ A.properDivisors.image (q * ·)) := by
  by_cases hA0 : A = 0
  · subst hA0; exact absurd (by simpa using hcop) hq.ne_one
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, hlt⟩
    by_cases hqd : q ∣ d
    · obtain ⟨e, rfl⟩ := hqd
      right; right
      have heA : e ∣ A := by
        have h1 : q * e ∣ q * A := by rw [mul_comm q A]; exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h1
      have helt : e < A := by
        have : q * e < q * A := by rw [mul_comm q A]; exact hlt
        exact Nat.lt_of_mul_lt_mul_left this
      exact ⟨e, ⟨heA, helt⟩, rfl⟩
    · have hdA : d ∣ A := ((hq.coprime_iff_not_dvd.mpr hqd).symm).dvd_of_dvd_mul_right hdvd
      have hdle : d ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hdA
      rcases eq_or_lt_of_le hdle with rfl | hdlt
      · left; rfl
      · right; left; exact ⟨hdA, hdlt⟩
  · rintro (rfl | ⟨hdA, hdlt⟩ | ⟨e, ⟨heA, helt⟩, rfl⟩)
    · exact ⟨dvd_mul_right d q, lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hA0) hq.one_lt⟩
    · exact ⟨dvd_mul_of_dvd_left hdA q,
        lt_of_lt_of_le hdlt (Nat.le_mul_of_pos_right A hq.pos)⟩
    · exact ⟨by rw [mul_comm A q]; exact Nat.mul_dvd_mul_left q heA,
        by rw [mul_comm A q]; exact Nat.mul_lt_mul_of_pos_left helt hq.pos⟩

private lemma properDivisors_mul_prime_pow {W q v : ℕ} (hW0 : W ≠ 0) (hq : q.Prime)
    (hv : 1 ≤ v) :
    (W * q ^ (v + 1)).properDivisors =
      W.divisors ∪ (W * q ^ v).properDivisors.image (q * ·) := by
  ext d
  simp only [Nat.mem_properDivisors, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, hlt⟩
    by_cases hqd : q ∣ d
    · obtain ⟨e, rfl⟩ := hqd
      right
      have h1 : q * e ∣ q * (W * q ^ v) := by
        calc q * e ∣ W * q ^ (v + 1) := hdvd
          _ = q * (W * q ^ v) := by rw [pow_succ]; ring
      have he : e ∣ W * q ^ v := (Nat.mul_dvd_mul_iff_left hq.pos).mp h1
      have helt : e < W * q ^ v := by
        have : q * e < q * (W * q ^ v) := by
          calc q * e < W * q ^ (v + 1) := hlt
            _ = q * (W * q ^ v) := by rw [pow_succ]; ring
        exact Nat.lt_of_mul_lt_mul_left this
      exact ⟨e, ⟨he, helt⟩, rfl⟩
    · left
      have hcop_dq : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hqd).symm
      exact ⟨(hcop_dq.pow_right (v + 1)).dvd_of_dvd_mul_right hdvd, hW0⟩
  · rintro (⟨hdW, _⟩ | ⟨e, ⟨he, helt⟩, rfl⟩)
    · refine ⟨dvd_mul_of_dvd_left hdW _, ?_⟩
      have hle : d ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) hdW
      have hq1 : 1 < q ^ (v + 1) := one_lt_pow₀ hq.one_lt (by omega)
      exact lt_of_le_of_lt hle (lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hW0) hq1)
    · refine ⟨?_, ?_⟩
      · calc q * e ∣ q * (W * q ^ v) := Nat.mul_dvd_mul_left q he
          _ = W * q ^ (v + 1) := by rw [pow_succ]; ring
      · calc q * e < q * (W * q ^ v) := Nat.mul_lt_mul_of_pos_left helt hq.pos
          _ = W * q ^ (v + 1) := by rw [pow_succ]; ring

private lemma disjoint_coprime_image {S1 S2 : Finset ℕ} {A q : ℕ} (hq : q.Prime)
    (hcop : A.Coprime q) (h1 : ∀ d ∈ S1, d ∣ A) :
    Disjoint S1 (S2.image (q * ·)) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd2
  have hqA : q ∣ A := dvd_trans (dvd_mul_right q e) (h1 (q * e) hd1)
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqA dvd_rfl)

private lemma lift_three_step {W v : ℕ} (hW0 : W ≠ 0) (h7W : 7 ∣ W) (hcop3 : W.Coprime 3)
    (hv : 1 ≤ v) (hW_sig : sigma 1 W ≤ 400)
    (hcov : Covers (W * 3 ^ v).properDivisors 87 (sigma 1 (W * 3 ^ v) - W * 3 ^ v - 87))
    (hbig : 5000 ≤ sigma 1 (W * 3 ^ v) - W * 3 ^ v) :
    Covers (W * 3 ^ (v + 1)).properDivisors 87 (sigma 1 (W * 3 ^ (v + 1)) - W * 3 ^ (v + 1) - 87) ∧
    5000 ≤ sigma 1 (W * 3 ^ (v + 1)) - W * 3 ^ (v + 1) := by
  have p3 : Nat.Prime 3 := by decide
  set A := W * 3 ^ v
  set SA := sigma 1 A - A
  have hSA87 : SA - 87 + 87 = SA := by omega
  have hsig_next : sigma 1 (W * 3 ^ (v + 1)) - W * 3 ^ (v + 1) = sigma 1 W + 3 * SA := by
    have h1 : sigma 1 (W * 3 ^ (v + 1)) = sigma 1 W * sigma 1 (3 ^ (v + 1)) :=
      isMultiplicative_sigma.map_mul_of_coprime (hcop3.pow_right (v + 1))
    have h2 : sigma 1 A = sigma 1 W * sigma 1 (3 ^ v) :=
      isMultiplicative_sigma.map_mul_of_coprime (hcop3.pow_right v)
    have h3_rec : sigma 1 (3 ^ (v + 1)) = 3 * sigma 1 (3 ^ v) + 1 := by
      rw [sigma_one_apply_prime_pow p3, sigma_one_apply_prime_pow p3,
          Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp_rw [pow_succ']
    have hA_le : A ≤ sigma 1 A := by have := sigma_eq_properSum_add_self A; omega
    have hSA_add : SA + A = sigma 1 A := Nat.sub_add_cancel hA_le
    have hAq_eq : W * 3 ^ (v + 1) = 3 * A := by dsimp only [A]; rw [pow_succ]; ring
    have hAq_le : W * 3 ^ (v + 1) ≤ sigma 1 (W * 3 ^ (v + 1)) := by
      have := sigma_eq_properSum_add_self (W * 3 ^ (v + 1)); omega
    zify [hA_le, hAq_le]
    have hSAz : (SA : ℤ) + (A : ℤ) = (sigma 1 A : ℤ) := by exact_mod_cast hSA_add
    have h1z : (sigma 1 (W * 3 ^ (v + 1)) : ℤ) =
        (sigma 1 W : ℤ) * (3 * (sigma 1 (3 ^ v) : ℤ) + 1) := by
      rw [h1, h3_rec]; push_cast; ring
    have h2z : (sigma 1 A : ℤ) = (sigma 1 W : ℤ) * (sigma 1 (3 ^ v) : ℤ) := by exact_mod_cast h2
    have h3z : (W * 3 ^ (v + 1) : ℤ) = 3 * (A : ℤ) := by exact_mod_cast hAq_eq
    nlinarith only [hSAz, h1z, h2z, h3z]
  have hpart := properDivisors_mul_prime_pow hW0 p3 hv
  have hdisj : Disjoint W.divisors (A.properDivisors.image (3 * ·)) :=
    disjoint_coprime_image p3 hcop3 (fun d hd => (Nat.mem_divisors.mp hd).1)
  have h1W : 1 ∈ W.divisors := Nat.mem_divisors.mpr ⟨one_dvd W, hW0⟩
  have h7W' : 7 ∈ W.divisors := Nat.mem_divisors.mpr ⟨h7W, hW0⟩
  have hcov_scaled : Covers (W * 3 ^ (v + 1)).properDivisors 269 (3 * (SA - 87)) := by
    intro x hx1 hx2
    have hres : ∃ T1 ⊆ W.divisors, T1.sum id ∈ ({0, 1, 8} : Finset ℕ) ∧ (T1.sum id) % 3 = x % 3 := by
      have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · exact ⟨∅, Finset.empty_subset _, by simp, by simp [h0]⟩
      · exact ⟨{1}, Finset.singleton_subset_iff.mpr h1W, by simp, by simp [h1]⟩
      · exact ⟨{1, 7}, by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption,
          by simp, by simp [h2]⟩
    obtain ⟨T1, hT1, hT1mem, hT1mod⟩ := hres
    have hT1le : T1.sum id ≤ 8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT1mem
      rcases hT1mem with h | h | h <;> omega
    set z := (x - T1.sum id) / 3
    have hz_eq : 3 * z + T1.sum id = x := by omega
    have hzL : 87 ≤ z := by omega
    have hzU : z ≤ SA - 87 := by omega
    obtain ⟨T2, hT2, hs2⟩ := hcov z hzL hzU
    have hdisjT : Disjoint T1 (T2.image (3 * ·)) :=
      Disjoint.mono hT1 (Finset.image_subset_image hT2) hdisj
    refine ⟨T1 ∪ T2.image (3 * ·), ?_, ?_⟩
    · rw [hpart]; exact Finset.union_subset_union hT1 (Finset.image_subset_image hT2)
    · rw [Finset.sum_union hdisjT,
          Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hab)]
      have hsc : ∑ a ∈ T2, id (3 * a) = 3 * T2.sum id := by
        rw [Finset.mul_sum]; simp only [id_eq]
      rw [hsc, hs2]
      change T1.sum id + 3 * z = x
      omega
  have hsubA : A.properDivisors ⊆ (W * 3 ^ (v + 1)).properDivisors := by
    intro d hd
    obtain ⟨hdA, hdlt⟩ := Nat.mem_properDivisors.mp hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans hdA ⟨3, by dsimp only [A]; rw [pow_succ]; ring⟩, ?_⟩
    have hAq : W * 3 ^ (v + 1) = A * 3 := by dsimp only [A]; rw [pow_succ]; ring
    rw [hAq]
    exact lt_of_lt_of_le hdlt (Nat.le_mul_of_pos_right A (by decide))
  have hcov0 : Covers (W * 3 ^ (v + 1)).properDivisors 87 (3 * (SA - 87)) :=
    covers_union (covers_mono hsubA hcov) hcov_scaled (by omega)
  have hsum_eq : (W * 3 ^ (v + 1)).properDivisors.sum id = sigma 1 W + 3 * SA := by
    have := sigma_eq_properSum_add_self (W * 3 ^ (v + 1)); omega
  have hmid : (W * 3 ^ (v + 1)).properDivisors.sum id ≤ 2 * (3 * (SA - 87)) + 1 := by
    rw [hsum_eq]; omega
  have hcov_final : Covers (W * 3 ^ (v + 1)).properDivisors 87
      (sigma 1 (W * 3 ^ (v + 1)) - W * 3 ^ (v + 1) - 87) := by
    have h := covers_symm hcov0 hmid
    rw [hsum_eq, ← hsig_next] at h
    exact h
  exact ⟨hcov_final, by rw [hsig_next]; omega⟩

private lemma lift_three_pow {W : ℕ} (hW0 : W ≠ 0) (h7W : 7 ∣ W) (hcop3 : W.Coprime 3)
    (hW_sig : sigma 1 W ≤ 400)
    (hcov4 : Covers (W * 3 ^ 4).properDivisors 87 (sigma 1 (W * 3 ^ 4) - W * 3 ^ 4 - 87))
    (hbig4 : 5000 ≤ sigma 1 (W * 3 ^ 4) - W * 3 ^ 4) :
    ∀ k, Covers (W * 3 ^ (4 + k)).properDivisors 87
      (sigma 1 (W * 3 ^ (4 + k)) - W * 3 ^ (4 + k) - 87) ∧
      5000 ≤ sigma 1 (W * 3 ^ (4 + k)) - W * 3 ^ (4 + k) := by
  intro k
  induction k with
  | zero => simpa using ⟨hcov4, hbig4⟩
  | succ k ih =>
    have heq : 4 + (k + 1) = (4 + k) + 1 := by omega
    rw [heq]
    exact lift_three_step hW0 h7W hcop3 (by omega) hW_sig ih.1 ih.2

private lemma lift_coprime {A q : ℕ} (hq : q.Prime) (hcop : A.Coprime q)
    (hcov : Covers A.properDivisors 87 (sigma 1 A - A - 87))
    (hbig : 35600000 ≤ sigma 1 A - A)
    (hrat : 3 * A ≤ 4 * (sigma 1 A - A))
    (hgap : 87 * (q + 2) ≤ sigma 1 A - A + 1) :
    Covers (A * q).properDivisors 87 (sigma 1 (A * q) - A * q - 87) ∧
    35600000 ≤ sigma 1 (A * q) - A * q ∧
    3 * (A * q) ≤ 4 * (sigma 1 (A * q) - A * q) := by
  set SA := sigma 1 A - A
  have hSA87 : SA - 87 + 87 = SA := by omega
  have hAq_sig : sigma 1 (A * q) - A * q = (q + 1) * SA + A := by
    have h1 : sigma 1 (A * q) = sigma 1 A * sigma 1 q :=
      isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [sigma_one_prime hq] at h1
    have hleA : A ≤ sigma 1 A := by have := sigma_eq_properSum_add_self A; omega
    have hSA_add : SA + A = sigma 1 A := Nat.sub_add_cancel hleA
    zify [hleA, show A * q ≤ sigma 1 (A * q) by
      have := sigma_eq_properSum_add_self (A * q); omega]
    have hSAz : (SA : ℤ) + (A : ℤ) = (sigma 1 A : ℤ) := by exact_mod_cast hSA_add
    have h1z : (sigma 1 (A * q) : ℤ) = (sigma 1 A : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast h1
    nlinarith only [hSAz, h1z]
  have hpart := properDivisors_mul_prime_coprime hq hcop
  have hdisj : Disjoint A.properDivisors (A.properDivisors.image (q * ·)) :=
    disjoint_coprime_image hq hcop (fun d hd => (Nat.mem_properDivisors.mp hd).1)
  have hq2 := hq.two_le
  have hS1_cov : Covers (A.properDivisors ∪ A.properDivisors.image (q * ·))
      (87 + q * 87) ((SA - 87) + q * (SA - 87)) :=
    covers_scale_union hdisj hcov hcov hq.pos (by nlinarith only [hgap, hSA87, hq2]) (by omega)
  have hS1_cov2 : Covers (A.properDivisors ∪ A.properDivisors.image (q * ·))
      87 ((SA - 87) + q * (SA - 87)) :=
    covers_union (covers_mono Finset.subset_union_left hcov) hS1_cov
      (by nlinarith only [hgap, hSA87])
  have hA_nmem : A ∉ A.properDivisors ∪ A.properDivisors.image (q * ·) := by
    simp only [Finset.mem_union, Nat.mem_properDivisors, Finset.mem_image, not_or, not_and,
      not_exists]
    refine ⟨fun _ hlt => lt_irrefl A hlt, fun e _ heq => ?_⟩
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨e, heq.symm⟩ dvd_rfl)
  have hA_le : 87 + A ≤ (SA - 87) + q * (SA - 87) + 1 := by
    nlinarith only [hrat, hbig, hq2, hSA87]
  have hAq_cov0 : Covers (A * q).properDivisors 87 (((SA - 87) + q * (SA - 87)) + A) := by
    rw [hpart]
    exact covers_insert hS1_cov2 hA_nmem hA_le
  have hAq_sum : (A * q).properDivisors.sum id = sigma 1 (A * q) - A * q := by
    have := sigma_eq_properSum_add_self (A * q); omega
  have hmid : (A * q).properDivisors.sum id ≤ 2 * (((SA - 87) + q * (SA - 87)) + A) + 1 := by
    rw [hAq_sum, hAq_sig]
    nlinarith only [hbig, hq2, hSA87]
  have hAq_cov : Covers (A * q).properDivisors 87 (sigma 1 (A * q) - A * q - 87) := by
    have h := covers_symm hAq_cov0 hmid
    rwa [hAq_sum] at h
  refine ⟨hAq_cov, ?_, ?_⟩
  · rw [hAq_sig]; nlinarith only [hbig, hq2]
  · rw [hAq_sig]; nlinarith only [hrat, hq2]

/- Section 2: Bitmask and k=4 base certificates -/

private def addBit (B mask d : ℕ) : ℕ :=
  (mask ||| (mask <<< d)) % (1 <<< (B + 1))

private def maskOfList (B : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => addBit B acc d) 1

private lemma testBit_addBit {B mask d x : ℕ} (hx : x ≤ B) :
    (addBit B mask d).testBit x = (mask.testBit x || (decide (d ≤ x) && mask.testBit (x - d))) := by
  unfold addBit
  rw [Nat.shiftLeft_eq 1 (B + 1), one_mul, Nat.testBit_mod_two_pow]
  have hlt : x < B + 1 := by omega
  simp only [hlt, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]

private lemma maskOfList_sound {B : ℕ} (S : Finset ℕ) (ds : List ℕ)
    (hsub : ∀ d ∈ ds, d ∈ S) (hnd : ds.Nodup) :
    ∀ x ≤ B, (maskOfList B ds).testBit x = true → ∃ T ⊆ S, T.sum id = x := by
  unfold maskOfList
  have hgen : ∀ (l : List ℕ) (A : Finset ℕ) (mask : ℕ),
      A ⊆ S → (∀ d ∈ l, d ∈ S ∧ d ∉ A) → l.Nodup →
      (∀ y ≤ B, mask.testBit y = true → ∃ T ⊆ A, T.sum id = y) →
      ∀ y ≤ B, (l.foldl (fun acc d => addBit B acc d) mask).testBit y = true →
        ∃ T ⊆ S, T.sum id = y := by
    intro l
    induction l with
    | nil =>
      intro A mask hAS _ _ hinv y hy hbit
      obtain ⟨T, hTA, hsum⟩ := hinv y hy hbit
      exact ⟨T, hTA.trans hAS, hsum⟩
    | cons d l' ih =>
      intro A mask hAS hmem hnd' hinv y hy hbit
      simp only [List.foldl_cons] at hbit
      have hd_mem := hmem d (by simp)
      have hnd_cons := List.nodup_cons.mp hnd'
      refine ih (insert d A) (addBit B mask d) (Finset.insert_subset hd_mem.1 hAS) ?_
        hnd_cons.2 ?_ y hy hbit
      · intro e he
        refine ⟨(hmem e (by simp [he])).1, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hnd_cons.1 (h ▸ he), (hmem e (by simp [he])).2⟩
      · intro z hz hbz
        rw [testBit_addBit hz] at hbz
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbz
        rcases hbz with h1 | ⟨hdz, h2⟩
        · obtain ⟨T, hTA, hsum⟩ := hinv z hz h1
          exact ⟨T, hTA.trans (Finset.subset_insert d A), hsum⟩
        · obtain ⟨T, hTA, hsum⟩ := hinv (z - d) (by omega) h2
          have hdT : d ∉ T := fun hm => hd_mem.2 (hTA hm)
          refine ⟨insert d T, Finset.insert_subset_insert d hTA, ?_⟩
          rw [Finset.sum_insert hdT, hsum]
          simp only [id_eq]
          omega
  refine hgen ds ∅ 1 (Finset.empty_subset S) (fun d hd => ⟨hsub d hd, by simp⟩) hnd ?_
  intro y _ hy
  have hy0 : y = 0 := by
    by_contra hne
    have hbit : (1 : ℕ).testBit y = false := by
      cases y with
      | zero => exact absurd rfl hne
      | succ k => simp [Nat.testBit_succ]
    rw [hbit] at hy
    exact Bool.false_ne_true hy
  subst hy0
  exact ⟨∅, Finset.Subset.refl _, by simp⟩

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

private def allBitsRange (mask lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => mask.testBit lo && allBitsRange mask (lo + 1) len

private def foldGreedy (L : ℕ) : List ℕ → ℕ → Option ℕ
  | [], U => some U
  | d :: ds, U => if L + d ≤ U + 1 then foldGreedy L ds (U + d) else none

private lemma allBitsRange_sound (mask lo len : ℕ)
    (h : allBitsRange mask lo len = true) :
    ∀ x, lo ≤ x → x < lo + len → mask.testBit x = true := by
  induction len generalizing lo with
  | zero => intro x _ _; omega
  | succ len ih =>
    intro x hlo hhi
    simp only [allBitsRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 x (by omega) (by omega)

private lemma foldGreedy_sound (S : Finset ℕ) (L : ℕ) :
    ∀ (ds : List ℕ) (A : Finset ℕ) (U U' : ℕ),
      A ⊆ S → (∀ d ∈ ds, d ∈ S ∧ d ∉ A) → ds.Nodup →
      Covers A L U → foldGreedy L ds U = some U' → Covers S L U' := by
  intro ds
  induction ds with
  | nil =>
    intro A U U' hAS _ _ hcov hf
    simp only [foldGreedy, Option.some.injEq] at hf
    subst hf
    exact covers_mono hAS hcov
  | cons d ds' ih =>
    intro A U U' hAS hmem hnd hcov hf
    simp only [foldGreedy] at hf
    split_ifs at hf with hgap
    have hd := hmem d (by simp)
    have hnd' := List.nodup_cons.mp hnd
    exact ih (insert d A) (U + d) U' (Finset.insert_subset hd.1 hAS)
      (fun e he => ⟨(hmem e (by simp [he])).1, by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hnd'.1 (h ▸ he), (hmem e (by simp [he])).2⟩⟩)
      hnd'.2 (covers_insert hcov hd.2 hgap) hf

private def p2List : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def divs4 (p2 : ℕ) : List ℕ :=
  ([1, 3, 9, 27, 81] : List ℕ).flatMap fun c => [c, 7 * c, p2 * c, 7 * p2 * c]

private def checkBase4 (p2 : ℕ) : Bool :=
  let b4 := 7 * p2 * 3 ^ 4
  let sig4 := 8 * (p2 + 1) * 121
  let tot := sig4 - b4
  let pdivs := sortList ((divs4 p2).filter (· < b4))
  let small := pdivs.filter (· ≤ 350)
  let big := pdivs.filter (350 < ·)
  let mask := maskOfList 700 small
  decide (pdivs.Nodup) &&
  pdivs.all (fun d => decide (d < b4 ∧ b4 % d = 0)) &&
  allBitsRange mask 87 614 &&
  match foldGreedy 87 big 700 with
  | none => false
  | some U => decide (tot ≤ 2 * U + 1 ∧ 5000 ≤ tot)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem bases4_ok : p2List.all checkBase4 = true := by decide +kernel

private lemma sigma_three_pow4 : sigma 1 (3 ^ 4) = 121 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide

private lemma sigma_three_pow11 : sigma 1 (3 ^ 11) = 265720 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide

private lemma sigma_three_pow12 : sigma 1 B3 = S3 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide

private lemma checkBase4_sound {p2 : ℕ} (hp2 : p2.Prime) (hp2_mem : p2 ∈ p2List) :
    Covers (7 * p2 * 3 ^ 4).properDivisors 87
      (sigma 1 (7 * p2 * 3 ^ 4) - 7 * p2 * 3 ^ 4 - 87) ∧
    5000 ≤ sigma 1 (7 * p2 * 3 ^ 4) - 7 * p2 * 3 ^ 4 := by
  have hp2_ge : 11 ≤ p2 := by
    simp only [p2List, List.mem_cons, List.not_mem_nil, or_false] at hp2_mem
    rcases hp2_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcop7p : Nat.Coprime 7 p2 := (Nat.coprime_primes (by decide) hp2).mpr (by omega)
  have hcop3 : Nat.Coprime (7 * p2) (3 ^ 4) :=
    ((show Nat.Coprime 7 3 by decide).mul_left
      ((Nat.coprime_primes hp2 (by decide)).mpr (by omega))).pow_right 4
  have hsig_eq : sigma 1 (7 * p2 * 3 ^ 4) = 8 * (p2 + 1) * 121 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop3,
        isMultiplicative_sigma.map_mul_of_coprime hcop7p,
        sigma_one_prime (by decide : Nat.Prime 7), sigma_one_prime hp2, sigma_three_pow4]
  have hck := List.all_eq_true.mp bases4_ok p2 hp2_mem
  simp only [checkBase4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  obtain ⟨⟨⟨hpnd, hpdvd⟩, hbits⟩, hfold⟩ := hck
  set b4 := 7 * p2 * 3 ^ 4
  set pdivs := sortList ((divs4 p2).filter (· < b4))
  set small := pdivs.filter (· ≤ 350)
  set big := pdivs.filter (350 < ·)
  have hsmall_nd : small.Nodup := hpnd.filter _
  have hbig_nd : big.Nodup := hpnd.filter _
  have hmem_prop : ∀ d ∈ pdivs, d ∈ b4.properDivisors := fun d hd => by
    have h1 := hpdvd d hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.2, h1.1⟩
  have hsmall_sub : small.toFinset ⊆ b4.properDivisors := fun d hd =>
    hmem_prop d (List.mem_of_mem_filter (List.mem_toFinset.mp hd))
  have hcov_small : Covers small.toFinset 87 700 := by
    intro x hx1 hx2
    have hbit := allBitsRange_sound (maskOfList 700 small) 87 614 hbits x hx1 (by omega)
    exact maskOfList_sound small.toFinset small (fun d hd => List.mem_toFinset.mpr hd)
      hsmall_nd x hx2 hbit
  cases hfg : foldGreedy 87 big 700 with
  | none => rw [hfg] at hfold; simp at hfold
  | some U =>
    rw [hfg] at hfold
    simp only [decide_eq_true_eq] at hfold
    have hcovU : Covers b4.properDivisors 87 U :=
      foldGreedy_sound b4.properDivisors 87 big small.toFinset 700 U hsmall_sub
        (fun d hd => by
          simp only [big, List.mem_filter, decide_eq_true_eq] at hd
          refine ⟨hmem_prop d hd.1, fun hm => ?_⟩
          have hm' := List.mem_toFinset.mp hm
          simp only [small, List.mem_filter, decide_eq_true_eq] at hm'
          omega)
        hbig_nd hcov_small hfg
    have hsum_eq : b4.properDivisors.sum id = sigma 1 b4 - b4 := by
      have := sigma_eq_properSum_add_self b4; omega
    have hcov := covers_symm hcovU (by rw [hsum_eq, hsig_eq]; exact hfold.1)
    rw [hsum_eq] at hcov
    rw [hsig_eq]
    exact ⟨by rwa [hsig_eq] at hcov, hfold.2⟩

/- Section 3: Prime table, window bounds, and 3,211-node small-excess verifier -/

private def primeAt : ℕ → ℕ
  | 0 => 7 | 1 => 11 | 2 => 13 | 3 => 17 | 4 => 19 | 5 => 23 | 6 => 29 | 7 => 31 | 8 => 37
  | 9 => 41 | 10 => 43 | 11 => 47 | 12 => 53 | 13 => 59 | 14 => 61 | 15 => 67 | 16 => 71 | 17 => 73
  | 18 => 79 | 19 => 83 | 20 => 89 | 21 => 97 | 22 => 101 | 23 => 103 | 24 => 107 | 25 => 109 | 26 => 113
  | 27 => 127 | 28 => 131 | 29 => 137 | 30 => 139 | 31 => 149 | 32 => 151 | 33 => 157 | 34 => 163 | 35 => 167
  | 36 => 173 | 37 => 179 | 38 => 181 | 39 => 191 | 40 => 193 | 41 => 197 | 42 => 199 | 43 => 211 | 44 => 223
  | 45 => 227 | 46 => 229 | 47 => 233 | 48 => 239 | 49 => 241 | 50 => 251 | 51 => 257 | 52 => 263 | 53 => 269
  | 54 => 271 | 55 => 277 | 56 => 281 | 57 => 283 | 58 => 293 | 59 => 307 | 60 => 311 | 61 => 313 | 62 => 317
  | 63 => 331 | 64 => 337 | 65 => 347 | 66 => 349 | 67 => 353 | 68 => 359 | 69 => 367 | 70 => 373 | 71 => 379
  | 72 => 383 | 73 => 389 | 74 => 397 | _ => 401

private def isSmallComp (q : ℕ) : Bool :=
  ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).any fun d => decide (d < q ∧ q % d = 0)

private lemma not_prime_of_isSmallComp {q : ℕ} (h : isSmallComp q = true) : ¬ q.Prime := by
  intro hq
  simp only [isSmallComp, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, hlt, hmod⟩ := h
  have hd1 : d ≠ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
  · exact hd1 h1
  · omega

private def checkGapRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => isSmallComp lo && checkGapRange (lo + 1) len

private lemma checkGapRange_sound (lo len : ℕ) (h : checkGapRange lo len = true) :
    ∀ q, lo ≤ q → q < lo + len → isSmallComp q = true := by
  induction len generalizing lo with
  | zero => intro q _ _; omega
  | succ len ih =>
    intro q hlo hhi
    simp only [checkGapRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 q (by omega) (by omega)

private def checkAllGaps : Bool :=
  (List.range 74).all fun i =>
    let a := primeAt i
    let b := primeAt (i + 1)
    decide (a < b) && checkGapRange (a + 1) (b - a - 1)

set_option maxRecDepth 20000 in
private theorem checkAllGaps_ok : checkAllGaps = true := by decide +kernel

private lemma primeAt_next_of_gt {idx p : ℕ} (hi : idx < 74) (hp : p.Prime)
    (hgt : primeAt idx < p) : primeAt (idx + 1) ≤ p := by
  by_contra! hlt
  have h1 := List.all_eq_true.mp checkAllGaps_ok idx (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact not_prime_of_isSmallComp
    (checkGapRange_sound (primeAt idx + 1) (primeAt (idx + 1) - primeAt idx - 1) h1.2
      p (by omega) (by omega)) hp

set_option maxRecDepth 20000 in
private lemma primeAt_ge_seven : ∀ i ∈ Finset.range 75, 7 ≤ primeAt i := by decide

private def windowProd : ℕ → ℕ → ℕ
  | _, 0 => 1
  | idx, k + 1 => primeAt idx * windowProd (idx + 1) k

private def windowPredProd : ℕ → ℕ → ℕ
  | _, 0 => 1
  | idx, k + 1 => (primeAt idx - 1) * windowPredProd (idx + 1) k

private def prodPow (L : List ℕ) (a : ℕ → ℕ) : ℕ :=
  (L.map fun p => p ^ a p).prod

private def prodSig (L : List ℕ) (a : ℕ → ℕ) : ℕ :=
  (L.map fun p => sigma 1 (p ^ a p)).prod

private lemma prodPow_pos (L : List ℕ) (a : ℕ → ℕ) (hprime : ∀ p ∈ L, p.Prime) :
    0 < prodPow L a := by
  unfold prodPow
  exact List.prod_pos fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact pow_pos (hprime p hp).pos _

private lemma list_ge_window (L : List ℕ) (a : ℕ → ℕ) :
    ∀ idx, L.Pairwise (· < ·) → (∀ p ∈ L, p.Prime) → (∀ p ∈ L, 1 ≤ a p) →
      idx + L.length ≤ 75 → (∀ p, L.head? = some p → primeAt idx ≤ p) →
      windowProd idx L.length ≤ prodPow L a ∧
      (L ≠ [] → prodSig L a * windowPredProd idx L.length < prodPow L a * windowProd idx L.length) := by
  induction L with
  | nil =>
    intro idx _ _ _ _ _
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  | cons p L' ih =>
    intro idx hpair hprime ha hbound hhead
    have hp_prime := hprime p (by simp)
    have hp_ge := hhead p rfl
    have ha_p := ha p (by simp)
    have h7 := primeAt_ge_seven idx (Finset.mem_range.mpr (by simp only [List.length_cons] at hbound; omega))
    have hpow_ge : primeAt idx ≤ p ^ a p := hp_ge.trans (Nat.le_self_pow (by omega) p)
    have hsig_lt : sigma 1 (p ^ a p) * (primeAt idx - 1) < p ^ a p * primeAt idx :=
      sigma_mul_pred_lt_of_le hp_prime (by omega) hp_ge (a p)
    cases L' with
    | nil =>
      refine ⟨by simpa [windowProd, prodPow] using hpow_ge, fun _ => ?_⟩
      simpa [windowProd, windowPredProd, prodPow, prodSig] using hsig_lt
    | cons q L'' =>
      have hpair' := (List.pairwise_cons.mp hpair).2
      have hpq : p < q := (List.pairwise_cons.mp hpair).1 q (by simp)
      have hq_prime := hprime q (by simp)
      have hhead' : ∀ r, (q :: L'').head? = some r → primeAt (idx + 1) ≤ r := by
        intro r hr
        simp only [List.head?_cons, Option.some.injEq] at hr
        subst hr
        exact primeAt_next_of_gt (by simp only [List.length_cons] at hbound; omega)
          hq_prime (lt_of_le_of_lt hp_ge hpq)
      have ⟨hih1, hih2⟩ := ih (idx + 1) hpair' (fun r hr => hprime r (by simp [hr]))
        (fun r hr => ha r (by simp [hr]))
        (by simp only [List.length_cons] at hbound ⊢; omega) hhead'
      have hih2' := hih2 (by simp)
      refine ⟨?_, fun _ => ?_⟩
      · simp only [List.length_cons, windowProd, prodPow, List.map_cons, List.prod_cons]
        exact Nat.mul_le_mul hpow_ge hih1
      · have h1 : prodSig (p :: q :: L'') a * windowPredProd idx (p :: q :: L'').length =
            (sigma 1 (p ^ a p) * (primeAt idx - 1)) *
            (prodSig (q :: L'') a * windowPredProd (idx + 1) (q :: L'').length) := by
          simp only [prodSig, windowPredProd, List.length_cons, List.map_cons, List.prod_cons]; ring
        have h2 : prodPow (p :: q :: L'') a * windowProd idx (p :: q :: L'').length =
            (p ^ a p * primeAt idx) *
            (prodPow (q :: L'') a * windowProd (idx + 1) (q :: L'').length) := by
          simp only [prodPow, windowProd, List.length_cons, List.map_cons, List.prod_cons]; ring
        rw [h1, h2]
        exact Nat.mul_lt_mul_of_lt_of_lt hsig_lt hih2'

private lemma list_get_ge_primeAt (L : List ℕ) :
    ∀ idx, L.Pairwise (· < ·) → (∀ p ∈ L, p.Prime) →
      idx + L.length ≤ 75 → (∀ p, L.head? = some p → primeAt idx ≤ p) →
      ∀ j (hj : j < L.length), primeAt (idx + j) ≤ L[j]'hj := by
  induction L with
  | nil => intro _ _ _ _ _ j hj; simp at hj
  | cons p L' ih =>
    intro idx hpair hprime hbound hhead j hj
    cases j with
    | zero => exact hhead p rfl
    | succ j' =>
      cases L' with
      | nil => simp at hj
      | cons q L'' =>
        have hpair' := (List.pairwise_cons.mp hpair).2
        have hpq : p < q := (List.pairwise_cons.mp hpair).1 q (by simp)
        have hhead' : ∀ r, (q :: L'').head? = some r → primeAt (idx + 1) ≤ r := by
          intro r hr
          simp only [List.head?_cons, Option.some.injEq] at hr
          subst hr
          exact primeAt_next_of_gt (by simp only [List.length_cons] at hbound; omega)
            (hprime q (by simp)) (lt_of_le_of_lt (hhead p rfl) hpq)
        have hres := ih (idx + 1) hpair' (fun r hr => hprime r (by simp [hr]))
          (by simp only [List.length_cons] at hbound ⊢; omega) hhead' j'
          (by simp only [List.length_cons] at hj ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres

private structure Low where
  ds : List ℕ
  bits : ℕ

private def lowAddOne (st : Low) (d : ℕ) : Low :=
  if d ≤ 86 then ⟨d :: st.ds, addBit 86 st.bits d⟩ else st

private def lowAddLayer (z : ℕ) (base st : Low) : Low :=
  base.ds.foldl (fun acc d => lowAddOne acc (d * z)) st

private def lowStages (p : ℕ) (base : Low) : ℕ → ℕ → Low → Low
  | 0, _, st => st
  | e + 1, pe, st =>
    if 86 < pe then st
    else lowStages p base e (pe * p) (lowAddLayer pe base st)

private def lowExtend (p e : ℕ) (base : Low) : Low :=
  if 86 < p then base else lowStages p base e p base

private def lowInit : Low := lowExtend 3 4 ⟨[1], 3⟩

private def bezout : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _, _ => 0
  | k + 1, a, b, x, y =>
    if b = 0 then x else bezout k b (a % b) y (x - (a / b : ℕ) * y)

private def negInv (x m : ℕ) : ℕ := (-(bezout 128 x m 1 0) % (m : ℤ)).toNat

private def residueOut (m lo hi r : ℕ) : Bool :=
  decide (hi < r ∨ r + (hi - r) / m * m < lo)

private def scanE (g m k lo hi bits : ℕ) (useRes : Bool) : ℕ → Bool
  | 0 => true
  | h + 1 =>
    let e := g * (h + 1)
    (decide (e % 2 ≠ 0) || bits.testBit e ||
      (useRes && residueOut m lo hi ((k * (h + 1)) % m))) &&
    scanE g m k lo hi bits useRes h

private def closed (b s lo : ℕ) (low : Low) : Bool :=
  let g := Nat.gcd (2 * b) s
  let m := s / g
  let x := (2 * b) / g
  let hi := (LIMIT - 1) / b
  if 1 < m ∧ hi < lo + m then
    let k := negInv x m
    scanE g m k lo hi low.bits (decide ((x * k + 1) % m = 0)) (86 / g)
  else
    scanE g m 0 lo hi low.bits false (86 / g)

private def checkExps (cont : ℕ → ℕ → Low → Bool) (p mpRem b s : ℕ) (base : Low) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | efuel + 1, e, pa, sa =>
    if LIMIT ≤ b * pa * mpRem then true
    else
      cont (b * pa) (s * sa) (lowExtend p e base) &&
      checkExps cont p mpRem b s base efuel (e + 1) (pa * p) (sa + pa * p)

private def verifySmall : ℕ → ℕ → ℕ → ℕ → ℕ → Low → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, k, idx, b, s, low =>
    if 2 * b ≤ s then true
    else if idx + k > 75 then false
    else
      let mp := windowProd idx k
      let da := windowPredProd idx k
      if LIMIT ≤ b * mp then true
      else if s * mp ≤ 2 * b * da then true
      else if closed b s mp low then true
      else if k == 1 then false
      else
        let p := primeAt idx
        let mpRem := windowProd (idx + 1) (k - 1)
        checkExps (verifySmall fuel (k - 1) (idx + 1)) p mpRem b s low 10 1 p (1 + p) &&
        (if k == 8 then true else verifySmall fuel k (idx + 1) b s low)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem verifySmall_ok : verifySmall 75 8 0 B3 S3 lowInit = true := by decide +kernel

private def LowValid (b : ℕ) (low : Low) : Prop :=
  low.ds.Nodup ∧ (∀ d ∈ low.ds, d ∣ b) ∧
  (∀ x ≤ 86, low.bits.testBit x = true → ∃ T ⊆ low.ds.toFinset, T.sum id = x)

private lemma lowAddOne_valid {B d : ℕ} {st : Low}
    (hst : LowValid B st) (hd : d ∣ B) (hnd : d ∉ st.ds) :
    LowValid B (lowAddOne st d) := by
  unfold lowAddOne
  split_ifs with hle
  · refine ⟨List.nodup_cons.mpr ⟨hnd, hst.1⟩, fun e he => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact hd
      · exact hst.2.1 e he', ?_⟩
    intro x hx hb
    rw [testBit_addBit hx, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hdx, h2⟩
    · obtain ⟨T, hT, hsum⟩ := hst.2.2 x hx h1
      exact ⟨T, hT.trans (by intro a ha; simp [List.mem_toFinset.mp ha]), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := hst.2.2 (x - d) (by omega) h2
      have hdT : d ∉ T := fun hm => hnd (List.mem_toFinset.mp (hT hm))
      refine ⟨insert d T, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp
        · simp [List.mem_toFinset.mp (hT ha')]
      · rw [Finset.sum_insert hdT, hsum]; simp only [id_eq]; omega
  · exact hst

private lemma lowAddLayer_valid {b p e k : ℕ} {base st : Low}
    (hp : p.Prime) (hke : k ≤ e)
    (hbase : LowValid b base)
    (hst : LowValid (b * p ^ e) st)
    (hdisj : ∀ d ∈ base.ds, d * p ^ k ∉ st.ds) :
    LowValid (b * p ^ e) (lowAddLayer (p ^ k) base st) ∧
    (∀ x ∈ (lowAddLayer (p ^ k) base st).ds, x ∈ st.ds ∨ ∃ d ∈ base.ds, x = d * p ^ k) := by
  unfold lowAddLayer
  have hgen : ∀ (ds : List ℕ) (st : Low),
      ds.Nodup → (∀ d ∈ ds, d ∣ b ∧ d * p ^ k ∉ st.ds) →
      LowValid (b * p ^ e) st →
      LowValid (b * p ^ e) (ds.foldl (fun acc d => lowAddOne acc (d * p ^ k)) st) ∧
      (∀ x ∈ (ds.foldl (fun acc d => lowAddOne acc (d * p ^ k)) st).ds,
        x ∈ st.ds ∨ ∃ d ∈ ds, x = d * p ^ k) := by
    intro ds
    induction ds with
    | nil => intro st _ _ hst; exact ⟨hst, fun x hx => Or.inl hx⟩
    | cons d ds' ih =>
      intro st hnd hmem hst
      simp only [List.foldl_cons]
      have hnd' := List.nodup_cons.mp hnd
      have hd := hmem d (by simp)
      have hdv : d * p ^ k ∣ b * p ^ e := Nat.mul_dvd_mul hd.1 (pow_dvd_pow p hke)
      have hst' := lowAddOne_valid hst hdv hd.2
      have hmem' : ∀ d' ∈ ds', d' ∣ b ∧ d' * p ^ k ∉ (lowAddOne st (d * p ^ k)).ds := by
        intro d' hd'
        refine ⟨(hmem d' (by simp [hd'])).1, ?_⟩
        unfold lowAddOne
        split_ifs
        · simp only [List.mem_cons, not_or]
          refine ⟨fun heq => hnd'.1 ((Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) heq) ▸ hd'),
                  (hmem d' (by simp [hd'])).2⟩
        · exact (hmem d' (by simp [hd'])).2
      obtain ⟨hv, hrec⟩ := ih (lowAddOne st (d * p ^ k)) hnd'.2 hmem' hst'
      refine ⟨hv, fun x hx => ?_⟩
      rcases hrec x hx with h1 | ⟨d', hd', rfl⟩
      · unfold lowAddOne at h1
        split_ifs at h1
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact Or.inr ⟨d, by simp, rfl⟩
          · exact Or.inl h2
        · exact Or.inl h1
      · exact Or.inr ⟨d', by simp [hd'], rfl⟩
  exact hgen base.ds st hbase.1 (fun d hd => ⟨hbase.2.1 d hd, hdisj d hd⟩) hst

private lemma lowStages_valid {b p e : ℕ} {base : Low}
    (hp : p.Prime) (hcop : b.Coprime p) (hbase : LowValid b base) :
    ∀ (rem k : ℕ) (st : Low),
      1 ≤ k → k + rem ≤ e + 1 →
      LowValid (b * p ^ e) st →
      (∀ x ∈ st.ds, ¬ p ^ k ∣ x) →
      LowValid (b * p ^ e) (lowStages p base rem (p ^ k) st) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hst _; exact hst
  | succ rem ih =>
    intro k st hk hke hst hndvd
    simp only [lowStages]
    split_ifs with hgt
    · exact hst
    · have hdisj : ∀ d ∈ base.ds, d * p ^ k ∉ st.ds := fun d _ hm =>
        hndvd (d * p ^ k) hm (dvd_mul_left _ _)
      obtain ⟨hst', hmem'⟩ := lowAddLayer_valid hp (by omega) hbase hst hdisj
      have hndvd' : ∀ x ∈ (lowAddLayer (p ^ k) base st).ds, ¬ p ^ (k + 1) ∣ x := by
        intro x hx hdiv
        rcases hmem' x hx with h1 | ⟨d, hd, rfl⟩
        · exact hndvd x h1 (dvd_trans (pow_dvd_pow p (by omega)) hdiv)
        · have h1 : p ^ k * p ∣ p ^ k * d := by
            rw [← pow_succ, mul_comm (p ^ k) d]; exact hdiv
          have hpd : p ∣ d := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp h1
          have hpb : p ∣ b := dvd_trans hpd (hbase.2.1 d hd)
          exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb dvd_rfl)
      have hpow : p ^ k * p = p ^ (k + 1) := (pow_succ p k).symm
      rw [hpow]
      exact ih (k + 1) (lowAddLayer (p ^ k) base st) (by omega) (by omega) hst' hndvd'

private lemma lowExtend_valid {b p e : ℕ} {base : Low}
    (hp : p.Prime) (hcop : b.Coprime p) (hbase : LowValid b base) :
    LowValid (b * p ^ e) (lowExtend p e base) := by
  have hbase_mul : LowValid (b * p ^ e) base :=
    ⟨hbase.1, fun d hd => dvd_mul_of_dvd_left (hbase.2.1 d hd) _, hbase.2.2⟩
  unfold lowExtend
  split_ifs with hgt
  · exact hbase_mul
  · have hndvd : ∀ x ∈ base.ds, ¬ p ^ 1 ∣ x := by
      intro x hx hdiv
      rw [pow_one] at hdiv
      have hpb : p ∣ b := dvd_trans hdiv (hbase.2.1 x hx)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb dvd_rfl)
    simpa [pow_one] using lowStages_valid hp hcop hbase e 1 base le_rfl (by omega) hbase_mul hndvd

private lemma lowInit_valid : LowValid B3 lowInit := by
  have h1 : LowValid 1 ⟨[1], 3⟩ := by
    refine ⟨by decide, fun d hd => by simp at hd; rw [hd], ?_⟩
    intro x hx hb
    have hx' : x ∈ ({0, 1} : Finset ℕ) := by
      have hdec : ∀ y ∈ Finset.range 87, (3 : ℕ).testBit y = true → y ∈ ({0, 1} : Finset ℕ) := by decide
      exact hdec x (Finset.mem_range.mpr (by omega)) hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  have h4 := lowExtend_valid (by decide : Nat.Prime 3) (by decide : Nat.Coprime 1 3) h1 (e := 4)
  refine ⟨h4.1, fun d hd => dvd_trans (h4.2.1 d hd) ?_, h4.2.2⟩
  rw [one_mul]
  exact pow_dvd_pow 3 (by decide : 4 ≤ 12)

private lemma residueOut_sound {m lo hi r x : ℕ} (hm : 0 < m)
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hmod : x % m = r)
    (hout : residueOut m lo hi r = true) : False := by
  simp only [residueOut, decide_eq_true_eq] at hout
  have hrx : r ≤ x := by rw [← hmod]; exact Nat.mod_le x m
  rcases hout with h1 | h2
  · omega
  · have hdiv : x = m * (x / m) + r := by rw [← hmod]; exact (Nat.div_add_mod x m).symm
    have hq : x / m ≤ (hi - r) / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; omega)
    have hq2 : m * (x / m) ≤ (hi - r) / m * m := by
      rw [mul_comm ((hi - r) / m) m]
      exact Nat.mul_le_mul_left m hq
    omega

private lemma closed_sound {b s lo r E : ℕ} {low : Low}
    (hlo : lo ≤ r) (hhi : b * r < LIMIT) (hb0 : 0 < b) (hs0 : 0 < s)
    (hEpos : 0 < E) (hE86 : E ≤ 86) (hE2 : E % 2 = 0)
    (hdvd : s ∣ 2 * b * r + E)
    (hclosed : closed b s lo low = true) :
    low.bits.testBit E = true := by
  set g := Nat.gcd (2 * b) s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hs0
  have hgb : g ∣ 2 * b := Nat.gcd_dvd_left _ _
  have hgs : g ∣ s := Nat.gcd_dvd_right _ _
  have hgE : g ∣ E := by
    have h1 : g ∣ 2 * b * r + E := dvd_trans hgs hdvd
    have h2 : g ∣ 2 * b * r := dvd_mul_of_dvd_left hgb r
    exact (Nat.dvd_add_right h2).mp h1
  obtain ⟨h, hEh⟩ := hgE
  have hh_pos : 1 ≤ h := by
    by_contra! h0
    have h0' : h = 0 := by omega
    rw [h0', mul_zero] at hEh
    omega
  have hh_le : h ≤ 86 / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm]; omega)
  have hr_hi : r ≤ (LIMIT - 1) / b := (Nat.le_div_iff_mul_le hb0).mpr (by rw [mul_comm]; omega)
  have hscan_get : ∀ (m k hi : ℕ) (useRes : Bool) (N : ℕ),
      scanE g m k lo hi low.bits useRes N = true →
      ∀ j, 1 ≤ j → j ≤ N →
        (g * j % 2 ≠ 0) ∨ low.bits.testBit (g * j) = true ∨
        (useRes = true ∧ residueOut m lo hi ((k * j) % m) = true) := by
    intro m k hi useRes N
    induction N with
    | zero => intro _ j hj1 hj2; omega
    | succ N ih =>
      intro hsc j hj1 hj2
      simp only [scanE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsc
      rcases eq_or_lt_of_le hj2 with rfl | hlt
      · rcases hsc.1 with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · exact ih hsc.2 j hj1 (by omega)
  unfold closed at hclosed
  dsimp only at hclosed
  set m := s / g
  set x := (2 * b) / g
  set hi := (LIMIT - 1) / b
  split_ifs at hclosed with hcond
  · have hres := hscan_get m (negInv x m) hi (decide ((x * negInv x m + 1) % m = 0)) (86 / g)
      hclosed h hh_pos hh_le
    rw [← hEh] at hres
    rcases hres with h2 | hbit | ⟨hinv, hout⟩
    · exact absurd hE2 h2
    · exact hbit
    · exfalso
      simp only [decide_eq_true_eq] at hinv
      have hm_pos : 0 < m := by omega
      have hmdvd : m ∣ x * r + h := by
        have h1 : g * m ∣ g * (x * r + h) := by
          have hgm : g * m = s := Nat.mul_div_cancel' hgs
          have hgx : g * x = 2 * b := Nat.mul_div_cancel' hgb
          rw [hgm, mul_add, ← mul_assoc, hgx, ← hEh]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
      have hr_mod : r % m = (negInv x m * h) % m := by
        set k := negInv x m
        have hk1 : m ∣ x * k + 1 := Nat.dvd_of_mod_eq_zero hinv
        have hsum : m ∣ k * (x * r + h) := dvd_mul_of_dvd_right hmdvd k
        have heq : k * (x * r + h) + r = (x * k + 1) * r + k * h := by ring
        have hd1 : m ∣ (x * k + 1) * r := dvd_mul_of_dvd_left hk1 r
        have hmod1 : (k * (x * r + h) + r) % m = r % m := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hsum, zero_add, Nat.mod_mod]
        have hmod2 : ((x * k + 1) * r + k * h) % m = (k * h) % m := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd1, zero_add, Nat.mod_mod]
        rw [← hmod1, heq, hmod2]
      exact residueOut_sound hm_pos hlo hr_hi hr_mod hout
  · have hres := hscan_get m 0 hi false (86 / g) hclosed h hh_pos hh_le
    rw [← hEh] at hres
    rcases hres with h2 | hbit | ⟨hf, _⟩
    · exact absurd hE2 h2
    · exact hbit
    · simp at hf

private lemma checkExps_small_sound {b s p mpRem : ℕ} {base : Low} {cont : ℕ → ℕ → Low → Bool}
    (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) (hsz : b * p ^ e * mpRem < LIMIT) :
    ∀ {efuel j}, 1 ≤ j → j ≤ e →
      checkExps cont p mpRem b s base efuel j (p ^ j) (sigma 1 (p ^ j)) = true →
      cont (b * p ^ e) (s * sigma 1 (p ^ e)) (lowExtend p e base) = true := by
  intro efuel
  induction efuel with
  | zero => intro _ _ _ h; simp [checkExps] at h
  | succ efuel ih =>
    intro j hj hje hck
    simp only [checkExps] at hck
    have hbp : ¬ LIMIT ≤ b * p ^ j * mpRem := by
      have hpow := Nat.pow_le_pow_right hp.pos hje
      have hle := Nat.mul_le_mul_right mpRem (Nat.mul_le_mul_left b hpow)
      omega
    simp only [hbp, ↓reduceIte, Bool.and_eq_true] at hck
    rcases eq_or_lt_of_le hje with rfl | hlt
    · exact hck.1
    · have hpow_next : p ^ j * p = p ^ (j + 1) := (pow_succ p j).symm
      have hsig_next : sigma 1 (p ^ j) + p ^ (j + 1) = sigma 1 (p ^ (j + 1)) := by
        rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
            Finset.sum_range_succ (fun x => p ^ x) (j + 1)]
      have h2 := hck.2
      rw [hpow_next, hsig_next] at h2
      exact ih (by omega) (by omega) h2

private lemma verifySmall_sound (fuel : ℕ) :
    ∀ (k idx b : ℕ) (L : List ℕ) (a : ℕ → ℕ) (low : Low),
      verifySmall fuel k idx b (sigma 1 b) low = true →
      L.length = k → 1 ≤ k → k ≤ 8 →
      L.Pairwise (· < ·) →
      (∀ p ∈ L, p.Prime ∧ b.Coprime p) →
      (∀ p ∈ L, 1 ≤ a p) →
      (∀ p, L.head? = some p → primeAt idx ≤ p) →
      (k = 8 → L.head? = some 7) →
      0 < b → LowValid b low →
      b * prodPow L a < LIMIT →
      (b * prodPow L a).Abundant →
      (∀ d ∈ (b * prodPow L a).properDivisors, d.Deficient) →
      sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a) ≤ 86 →
      (sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a)) % 2 = 0 →
      (b * prodPow L a).Pseudoperfect := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [verifySmall] at h
  | succ fuel ih =>
    intro k idx b L a low hck hlen hk hk8le hpair hpr ha hhead hk8 hb hlow hlim hab hprim hE86 hE2
    set r := prodPow L a
    set n := b * r
    have hcop_br : b.Coprime r := by
      dsimp only [r, prodPow]
      clear ih hck hlen hk hk8le hpair ha hhead hk8 hlow hlim hab hprim hE86 hE2
      induction L with
      | nil => simp
      | cons p L' ihL =>
        rw [List.map_cons, List.prod_cons]
        exact ((hpr p (by simp)).2.pow_right (a p)).mul_right
          (ihL (fun q hq => hpr q (by simp [hq])))
    have hsig_r : sigma 1 r = prodSig L a := by
      dsimp only [r, prodPow, prodSig]
      clear ih hck hlen hk hk8le hhead hk8 hlow hlim hab hprim hE86 hE2 hcop_br
      induction L with
      | nil => simp
      | cons p L' ihL =>
        have hpair' := List.pairwise_cons.mp hpair
        have hp := (hpr p (by simp)).1
        have hcop_p : Nat.Coprime (p ^ a p) (List.map (fun q => q ^ a q) L').prod := by
          refine Nat.Coprime.pow_left (a p) ?_
          have hcop_all : ∀ (qs : List ℕ), (∀ q ∈ qs, p < q ∧ q.Prime) →
              Nat.Coprime p (qs.map (fun q => q ^ a q)).prod := by
            intro qs
            induction qs with
            | nil => intro _; simp
            | cons q qs ihq =>
              intro hq'
              rw [List.map_cons, List.prod_cons]
              have ⟨hlt, hq⟩ := hq' q (by simp)
              have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)
              exact (hcpq.pow_right (a q)).mul_right (ihq (fun x hx => hq' x (by simp [hx])))
          exact hcop_all L' (fun q hq => ⟨hpair'.1 q hq, (hpr q (by simp [hq])).1⟩)
        rw [List.map_cons, List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hcop_p,
            List.map_cons, List.prod_cons,
            ihL hpair'.2 (fun q hq => hpr q (by simp [hq])) (fun q hq => ha q (by simp [hq]))]
    have hsig_n : sigma 1 n = sigma 1 b * prodSig L a := by
      rw [← hsig_r]; exact isMultiplicative_sigma.map_mul_of_coprime hcop_br
    have hLne : L ≠ [] := by intro h; simp [h] at hlen; omega
    have hr_gt1 : 1 < r := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons p L' =>
        have hp := (hpr p (by simp)).1
        have hap := ha p (by simp)
        have hpos' := prodPow_pos L' a (fun q hq => (hpr q (by simp [hq])).1)
        have hp1 : 1 < p ^ a p := one_lt_pow₀ hp.one_lt (by omega)
        dsimp only [r, prodPow]
        dsimp only [prodPow] at hpos'
        rw [List.map_cons, List.prod_cons]
        nlinarith only [hp1, hpos']
    have hb_prop : b ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨dvd_mul_right b r, lt_mul_of_one_lt_right hb hr_gt1⟩
    have hdef_b : sigma 1 b < 2 * b := deficient_sigma hb.ne' (hprim b hb_prop)
    have hnot_def : ¬ 2 * b ≤ sigma 1 b := by omega
    simp only [verifySmall, hnot_def, ↓reduceIte] at hck
    by_cases hidx : idx + k > 75
    · simp [hidx] at hck
    simp only [hidx, ↓reduceIte] at hck
    have ⟨hwin1, hwin2⟩ := list_ge_window L a idx hpair (fun p hp => (hpr p hp).1) ha
      (by omega) hhead
    have hwin2' := hwin2 hLne
    rw [hlen] at hwin1 hwin2'
    by_cases hbr1 : LIMIT ≤ b * windowProd idx k
    · exfalso
      have hmul := Nat.mul_le_mul_left b hwin1
      dsimp only [n, r] at hlim
      omega
    simp only [hbr1, ↓reduceIte] at hck
    have hab_n : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab
    by_cases hbr2 : sigma 1 b * windowProd idx k ≤ 2 * b * windowPredProd idx k
    · exfalso
      have h1 : sigma 1 n * windowPredProd idx k < sigma 1 b * windowProd idx k * r := by
        rw [hsig_n]
        have hs_pos : 0 < sigma 1 b := by have := sigma_eq_properSum_add_self b; omega
        have hm := Nat.mul_lt_mul_of_pos_left hwin2' hs_pos
        linarith only [hm]
      have h2 : sigma 1 b * windowProd idx k * r ≤ 2 * n * windowPredProd idx k := by
        have hm := Nat.mul_le_mul_right r hbr2
        dsimp only [n]; linarith only [hm]
      have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
      omega
    simp only [hbr2, ↓reduceIte] at hck
    set E := sigma 1 n - 2 * n
    have hE_eq : sigma 1 n = 2 * n + E := (Nat.add_sub_cancel' hab_n.le).symm
    have hE_pos : 0 < E := by omega
    have hpseudo_of_bit : low.bits.testBit E = true → n.Pseudoperfect := fun hbit => by
      obtain ⟨T, hT, hsum⟩ := hlow.2.2 E hE86 hbit
      have hsub : T ⊆ n.properDivisors := by
        intro d hd
        have hd_b : d ∣ b := hlow.2.1 d (List.mem_toFinset.mp (hT hd))
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd_b r,
          lt_of_le_of_lt (Nat.le_of_dvd hb hd_b) (lt_mul_of_one_lt_right hb hr_gt1)⟩
      exact pseudoOfExcess (Nat.mul_pos hb (by omega)) hsub hsum hE_eq
    by_cases hcl : closed b (sigma 1 b) (windowProd idx k) low = true
    · have hs_pos : 0 < sigma 1 b := by have := sigma_eq_properSum_add_self b; omega
      have hdvd : sigma 1 b ∣ 2 * b * r + E := by
        have : 2 * b * r + E = sigma 1 b * prodSig L a := by
          dsimp only [n] at hE_eq; rw [← hsig_n]; linarith only [hE_eq]
        rw [this]
        exact dvd_mul_right _ _
      exact hpseudo_of_bit (closed_sound hwin1 hlim hb hs_pos hE_pos hE86 hE2 hdvd hcl)
    simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hck
    by_cases hk1 : k = 1
    · subst hk1; simp at hck
    · have hk1b : (k == 1) = false := beq_false_of_ne hk1
      simp only [hk1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
      cases L with
      | nil => exact absurd rfl hLne
      | cons p L' =>
        have ⟨hp, hcop_p⟩ := hpr p (by simp)
        have hap := ha p (by simp)
        have hp_ge := hhead p rfl
        have hidx74 : idx < 74 := by omega
        rcases eq_or_lt_of_le hp_ge with hpeq | hpgt
        · have hL'_len : L'.length = k - 1 := by simp only [List.length_cons] at hlen; omega
          have hL'_pair := (List.pairwise_cons.mp hpair).2
          have hL'_pr : ∀ q ∈ L', q.Prime ∧ (b * p ^ a p).Coprime q := by
            intro q hq
            have ⟨hq_pr, hq_cb⟩ := hpr q (by simp [hq])
            have hpq : p < q := (List.pairwise_cons.mp hpair).1 q hq
            have hcpq : (p ^ a p).Coprime q :=
              ((Nat.coprime_primes hp hq_pr).mpr (Nat.ne_of_lt hpq)).pow_left (a p)
            exact ⟨hq_pr, hq_cb.mul_left hcpq⟩
          have hL'_a : ∀ q ∈ L', 1 ≤ a q := fun q hq => ha q (by simp [hq])
          have hL'_head : ∀ q, L'.head? = some q → primeAt (idx + 1) ≤ q := by
            intro q hq
            have hq_mem := List.mem_of_head? hq
            have hpq := (List.pairwise_cons.mp hpair).1 q hq_mem
            exact primeAt_next_of_gt hidx74 (hpr q (by simp [hq_mem])).1 (hpeq ▸ hpq)
          have hwin' := (list_ge_window L' a (idx + 1) hL'_pair
            (fun q hq => (hpr q (by simp [hq])).1) hL'_a (by omega) hL'_head).1
          rw [hL'_len] at hwin'
          have hsz : b * p ^ a p * windowProd (idx + 1) (k - 1) < LIMIT := by
            have h1 : b * p ^ a p * windowProd (idx + 1) (k - 1) ≤
                b * (p ^ a p * prodPow L' a) := by
              calc b * p ^ a p * windowProd (idx + 1) (k - 1)
                  ≤ b * p ^ a p * prodPow L' a := Nat.mul_le_mul_left _ hwin'
                _ = b * (p ^ a p * prodPow L' a) := by ring
            have h2 : b * (p ^ a p * prodPow L' a) = n := by
              dsimp only [n, r, prodPow]; rw [List.map_cons, List.prod_cons]
            omega
          have hce : checkExps (verifySmall fuel (k - 1) (idx + 1)) p
              (windowProd (idx + 1) (k - 1)) b (sigma 1 b) low 10 1
              (p ^ 1) (sigma 1 (p ^ 1)) = true := by
            have h0 := hck.1
            rw [hpeq] at h0
            have hs1 : sigma 1 (p ^ 1) = 1 + p := by rw [pow_one, sigma_one_prime hp]; omega
            rw [hs1, pow_one]
            exact h0
          have hv := checkExps_small_sound hp (a p) hap hsz le_rfl hap hce
          have hsig_bp : sigma 1 (b * p ^ a p) = sigma 1 b * sigma 1 (p ^ a p) :=
            isMultiplicative_sigma.map_mul_of_coprime (hcop_p.pow_right (a p))
          rw [← hsig_bp] at hv
          have heq_n : b * p ^ a p * prodPow L' a = n := by
            dsimp only [n, r, prodPow]; rw [List.map_cons, List.prod_cons]; ring
          have hres := ih (k - 1) (idx + 1) (b * p ^ a p) L' a (lowExtend p (a p) low) hv
            hL'_len (by omega) (by omega) hL'_pair hL'_pr hL'_a hL'_head (fun h => by omega)
            (Nat.mul_pos hb (pow_pos hp.pos _)) (lowExtend_valid hp hcop_p hlow)
            (by rw [heq_n]; exact hlim) (by rw [heq_n]; exact hab)
            (by rw [heq_n]; exact hprim) (by rw [heq_n]; exact hE86) (by rw [heq_n]; exact hE2)
          rwa [heq_n] at hres
        · by_cases hk8' : k = 8
          · exfalso
            have h7 := hk8 hk8'
            simp only [List.head?_cons, Option.some.injEq] at h7
            have hge7 := primeAt_ge_seven idx (Finset.mem_range.mpr (by omega))
            omega
          · have hk8b : (k == 8) = false := beq_false_of_ne hk8'
            have hck2 := hck.2
            simp only [hk8b, Bool.false_eq_true, ↓reduceIte] at hck2
            have hp_next := primeAt_next_of_gt hidx74 hp hpgt
            have hhead' : ∀ q, (p :: L').head? = some q → primeAt (idx + 1) ≤ q := by
              intro q hq
              simp only [List.head?_cons, Option.some.injEq] at hq
              subst hq
              exact hp_next
            exact ih k (idx + 1) b (p :: L') a low hck2 hlen hk hk8le hpair hpr ha hhead'
              (fun h => absurd h hk8') hb hlow hlim hab hprim hE86 hE2

private lemma prime_ge_7_of_ne {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : 7 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first
    | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h5
    | exact absurd hp (by decide)

private lemma prime_mem_p2List {p : ℕ} (hp : p.Prime) (hgt : 7 < p) (hle : p ≤ 43) :
    p ∈ p2List := by
  interval_cases p <;> first | decide | exact absurd hp (by decide)

end OMA.Erdos470Card9Not5SevenV312

open Finset ArithmeticFunction OMA.Erdos470Card9Not5SevenV312 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro n hn ho ha hpd h3 hcard h5 h7 hv3
  have hn0 : n ≠ 0 := ha.pos.ne'
  have p3 : Nat.Prime 3 := by decide
  let m := n / B3
  have hm0 : m ≠ 0 := by
    have := Nat.ordCompl_pos 3 hn0
    dsimp only [m, B3]; rw [← hv3]; exact this.ne'
  have hcop3 : Nat.Coprime B3 m := by
    have h1 := Nat.coprime_ordCompl p3 hn0
    dsimp only [m, B3]; rw [← hv3]; exact h1.pow_left _
  have hn_eq : n = B3 * m := by
    have h1 := Nat.ordProj_mul_ordCompl_eq_self n 3
    dsimp only [m, B3]; rw [← hv3]; exact h1.symm
  have hsig_n : sigma 1 n = S3 * sigma 1 m := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop3, sigma_three_pow12]
  have hab_n : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  -- Prime factors of m
  have hpf_m : m.primeFactors = n.primeFactors.erase 3 := by
    have h1 : n.primeFactors = B3.primeFactors ∪ m.primeFactors := by
      rw [hn_eq]; exact Nat.primeFactors_mul (by decide) hm0
    have hB3_pf : B3.primeFactors = {3} := by
      dsimp only [B3]; rw [Nat.primeFactors_pow 3 (by decide), p3.primeFactors]
    have h3m : 3 ∉ m.primeFactors := fun hm => by
      have hd3 : 3 ∣ m := Nat.dvd_of_mem_primeFactors hm
      have hcop3' : Nat.Coprime 3 m := Nat.Coprime.coprime_dvd_left (dvd_pow_self 3 (by decide)) hcop3
      exact p3.not_dvd_one (hcop3'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd3)
    rw [h1, hB3_pf, Finset.singleton_union, Finset.erase_insert h3m]
  have hcard_m : m.primeFactors.card = 8 := by
    rw [hpf_m, Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨p3, h3, hn0⟩), hcard]
  have hall7 : ∀ p ∈ m.primeFactors, 7 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hdn : p ∣ n := hn_eq ▸ dvd_mul_of_dvd_right hdvd B3
    have hnot2 : p ≠ 2 := by
      rintro rfl; exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hdn)
    have hnot3 : p ≠ 3 := by
      rintro rfl
      have hcop3' : Nat.Coprime 3 m := Nat.Coprime.coprime_dvd_left (dvd_pow_self 3 (by decide)) hcop3
      exact p3.not_dvd_one (hcop3'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hnot5 : p ≠ 5 := by rintro rfl; exact h5 hdn
    exact prime_ge_7_of_ne hpp hnot2 hnot3 hnot5
  have h7_m : 7 ∣ m :=
    (show Nat.Coprime 7 B3 by decide).dvd_of_dvd_mul_left (hn_eq ▸ h7)
  let L : List ℕ := m.primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_len : L.length = 8 := by rw [Finset.length_sort, hcard_m]
  have hL_pair : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort m.primeFactors (· ≤ ·)).and hL_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ m.primeFactors := fun p => Finset.mem_sort _
  have hL_toFinset : L.toFinset = m.primeFactors := by ext p; simp [hL_mem]
  have hL_prod : prodPow L m.factorization = m := by
    rw [prodPow, ← List.prod_toFinset _ hL_nodup, hL_toFinset]
    have h1 := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1
  have hL_sig : prodSig L m.factorization = sigma 1 m := by
    rw [prodSig, ← List.prod_toFinset _ hL_nodup, hL_toFinset]
    have h1 : sigma 1 m = m.factorization.prod fun p k => sigma 1 (p ^ k) :=
      isMultiplicative_sigma.multiplicative_factorization _ hm0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1.symm
  have hL_pr : ∀ p ∈ L, p.Prime ∧ B3.Coprime p := fun p hp => by
    have hp' := (hL_mem p).mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hge := hall7 p hp'
    exact ⟨hpp, ((Nat.coprime_primes p3 hpp).mpr (by omega)).pow_left 12⟩
  have hL_a : ∀ p ∈ L, 1 ≤ m.factorization p := fun p hp => by
    have hp' := (hL_mem p).mp hp
    exact (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hm0
      (Nat.dvd_of_mem_primeFactors hp')
  have hL_head7 : L.head? = some 7 := by
    cases hL : L with
    | nil => simp [hL] at hL_len
    | cons x xs =>
      have hx7 : 7 ≤ x := hall7 x ((hL_mem x).mp (by simp [hL]))
      have h7in : 7 ∈ x :: xs := hL ▸ (hL_mem 7).mpr
        (Nat.mem_primeFactors.mpr ⟨by decide, h7_m, hm0⟩)
      rcases List.mem_cons.mp h7in with rfl | hmem
      · rfl
      · exfalso
        have hlt : x < 7 := (List.pairwise_cons.mp (hL ▸ hL_pair)).1 7 hmem
        omega
  -- Prove E is even: if all exponents in m were even, n ≥ B3 * (7*11*13*17*19*23*29*31)^2 > 10^21
  have hE2 : (sigma 1 n - 2 * n) % 2 = 0 := by
    have hsm_even : sigma 1 m % 2 = 0 := by
      by_contra hodd
      have hall_even_exp : ∀ p ∈ L, 2 ≤ m.factorization p := by
        intro p hpL
        have hpp := (hL_pr p hpL).1
        have hp_ge7 := hall7 p ((hL_mem p).mp hpL)
        have hp_odd : p % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
          · have h2p := (Nat.prime_dvd_prime_iff_eq (by decide) hpp).mp (Nat.dvd_of_mod_eq_zero h0)
            omega
          · exact h1
        have hsig_dvd : sigma 1 (p ^ m.factorization p) ∣ sigma 1 m := by
          rw [← hL_sig]; unfold prodSig
          exact List.dvd_prod (List.mem_map.mpr ⟨p, hpL, rfl⟩)
        have hsig_odd : sigma 1 (p ^ m.factorization p) % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (sigma 1 (p ^ m.factorization p)) with h0 | h1
          · exact absurd (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hsig_dvd)) hodd
          · exact h1
        rw [sigma_odd_prime_pow_mod_two hpp hp_odd] at hsig_odd
        have ha1 := hL_a p hpL
        omega
      have hwin_sq : (windowProd 0 8) ^ 2 ≤ m := by
        have hget := list_get_ge_primeAt L 0 hL_pair (fun p hp => (hL_pr p hp).1) (by omega)
          (fun p hp => by rw [hL_head7] at hp; simp at hp; subst hp; decide)
        have hsq : ∀ (xs : List ℕ) (idx : ℕ),
            (∀ j (hj : j < xs.length), primeAt (idx + j) ≤ xs[j]'hj) →
            (∀ p ∈ xs, 1 ≤ p) →
            (∀ p ∈ xs, 2 ≤ m.factorization p) →
            (windowProd idx xs.length) ^ 2 ≤ prodPow xs m.factorization := by
          intro xs
          induction xs with
          | nil => intro _ _ _ _; simp [windowProd, prodPow]
          | cons p xs ih =>
            intro idx hgj h1x h2x
            have hp0 : primeAt idx ≤ p := by
              have h := hgj 0 (Nat.zero_lt_succ _)
              rw [Nat.add_zero] at h
              exact h
            have h1p : 1 ≤ p := h1x p (by simp)
            have h2p : 2 ≤ m.factorization p := h2x p (by simp)
            have hp_sq : primeAt idx ^ 2 ≤ p ^ m.factorization p :=
              (Nat.pow_le_pow_left hp0 2).trans (Nat.pow_le_pow_right h1p h2p)
            have hih := ih (idx + 1)
              (fun j hj => by
                have h := hgj (j + 1) (Nat.succ_lt_succ hj)
                rw [show idx + (j + 1) = idx + 1 + j by omega] at h
                exact h)
              (fun q hq => h1x q (by simp [hq]))
              (fun q hq => h2x q (by simp [hq]))
            rw [List.length_cons, windowProd, mul_pow, prodPow, List.map_cons, List.prod_cons]
            exact Nat.mul_le_mul hp_sq hih
        have hres := hsq L 0 hget (fun p hp => (hL_pr p hp).1.pos) hall_even_exp
        rw [hL_len, hL_prod] at hres
        exact hres
      have hbig_sq : 10 ^ 21 ≤ B3 * (windowProd 0 8) ^ 2 := by decide
      have hle_n : B3 * (windowProd 0 8) ^ 2 ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_left B3 hwin_sq
      clear * - hbig_sq hle_n hn; omega
    rw [hsig_n] at hab_n ⊢
    dsimp only [S3] at hab_n ⊢
    clear * - hsm_even hab_n; omega
  -- Split on E ≤ 86 vs 87 ≤ E
  by_cases hE86 : sigma 1 n - 2 * n ≤ 86
  · -- Case 1: Small excess (3,211-node kernel search)
    have hck := verifySmall_ok
    rw [← sigma_three_pow12] at hck
    have hres := verifySmall_sound 75 8 0 B3 L m.factorization lowInit hck hL_len (by decide)
      (by decide) hL_pair hL_pr hL_a
      (fun p hp => by rw [hL_head7] at hp; simp at hp; subst hp; decide)
      (fun _ => hL_head7) (by decide) lowInit_valid
      (by rw [hL_prod, ← hn_eq]; exact hn)
      (by rw [hL_prod, ← hn_eq]; exact ha)
      (by rw [hL_prod, ← hn_eq]; exact hpd)
      (by rw [hL_prod, ← hn_eq]; exact hE86)
      (by rw [hL_prod, ← hn_eq]; exact hE2)
    rwa [hL_prod, ← hn_eq] at hres
  · -- Case 2: Large excess (87 ≤ E)
    have hE87 : 87 ≤ sigma 1 n - 2 * n := by clear * - hE86; omega
    -- Unpack L = [p1, p2, p3', p4, p5, p6, p7, p8]
    rcases hLeq : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3', _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [hLeq] at hL_len)
    have hp1_eq : p1 = 7 := by
      rw [hLeq] at hL_head7; simp at hL_head7; exact hL_head7
    subst hp1_eq
    have hget_L := list_get_ge_primeAt L 0 hL_pair (fun p hp => (hL_pr p hp).1)
      (by rw [hLeq]; simp)
      (fun p hp => by rw [hL_head7] at hp; simp at hp; subst hp; decide)
    have hL_pair' : [7, p2, p3', p4, p5, p6, p7, p8].Pairwise (· < ·) := hLeq ▸ hL_pair
    have hp_mem : ∀ q ∈ [7, p2, p3', p4, p5, p6, p7, p8],
        q.Prime ∧ B3.Coprime q ∧ 1 ≤ m.factorization q := fun q hq => by
      have hqL : q ∈ L := hLeq ▸ hq
      exact ⟨(hL_pr q hqL).1, (hL_pr q hqL).2, hL_a q hqL⟩
    have hlt_all : 7 < p2 ∧ p2 < p3' ∧ p3' < p4 ∧ p4 < p5 ∧
        p5 < p6 ∧ p6 < p7 ∧ p7 < p8 := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hL_pair'
      exact ⟨hL_pair'.1.1, hL_pair'.2.1.1, hL_pair'.2.2.1.1, hL_pair'.2.2.2.1.1,
        hL_pair'.2.2.2.2.1.1, hL_pair'.2.2.2.2.2.1.1, hL_pair'.2.2.2.2.2.2.1⟩
    have hg1 : 11 ≤ p2 := by have := hget_L 1 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg2 : 13 ≤ p3' := by have := hget_L 2 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg3 : 17 ≤ p4 := by have := hget_L 3 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg4 : 19 ≤ p5 := by have := hget_L 4 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg5 : 23 ≤ p6 := by have := hget_L 5 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg6 : 29 ≤ p7 := by have := hget_L 6 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg7 : 31 ≤ p8 := by have := hget_L 7 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hp2_pr := (hp_mem p2 (by simp)).1
    have hp3_pr := (hp_mem p3' (by simp)).1
    have hp4_pr := (hp_mem p4 (by simp)).1
    have hp5_pr := (hp_mem p5 (by simp)).1
    have hp6_pr := (hp_mem p6 (by simp)).1
    have hp7_pr := (hp_mem p7 (by simp)).1
    have hp8_pr := (hp_mem p8 (by simp)).1
    -- Prove p2 ≤ 43 by abundancy on the tail [p2, p3', p4, p5, p6, p7, p8]
    have hp2_le43 : p2 ≤ 43 := by
      by_contra! hgt43
      have hp2_ge47 : 47 ≤ p2 := by
        by_contra! hlt47
        interval_cases p2 <;> exact absurd hp2_pr (by decide)
      let tail7 := [p2, p3', p4, p5, p6, p7, p8]
      have htail_pair : tail7.Pairwise (· < ·) := (List.pairwise_cons.mp hL_pair').2
      have hwin7 := (list_ge_window tail7 m.factorization 11 htail_pair
        (fun q hq => (hp_mem q (by simp [tail7, hq])).1)
        (fun q hq => (hp_mem q (by simp [tail7, hq])).2.2)
        (by simp [tail7])
        (fun q hq => by simp [tail7] at hq; subst hq; exact hp2_ge47)).2 (by simp [tail7])
      have h7_lt : sigma 1 (7 ^ m.factorization 7) * 6 < 7 ^ m.factorization 7 * 7 :=
        sigma_prime_pow_mul_pred_lt (by decide) _
      have hm_eq : m = 7 ^ m.factorization 7 * prodPow tail7 m.factorization := by
        conv_lhs => rw [← hL_prod, hLeq]
        dsimp only [prodPow, tail7]; simp
      have hsm_eq : sigma 1 m = sigma 1 (7 ^ m.factorization 7) * prodSig tail7 m.factorization := by
        conv_lhs => rw [← hL_sig, hLeq]
        dsimp only [prodSig, tail7]; simp
      have hmul : sigma 1 m * (6 * windowPredProd 11 7) < m * (7 * windowProd 11 7) := by
        conv_lhs => rw [hsm_eq]
        conv_rhs => rw [hm_eq]
        have h1 := Nat.mul_lt_mul_of_lt_of_lt h7_lt hwin7
        dsimp only [tail7] at h1 ⊢
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h1
        linarith only [h1]
      have hratio : S3 * (7 * windowProd 11 7) ≤ 2 * B3 * (6 * windowPredProd 11 7) := by decide
      have hstep1 : S3 * sigma 1 m * (6 * windowPredProd 11 7) < S3 * m * (7 * windowProd 11 7) := by
        have := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < S3)
        linarith only [this]
      have hstep2 : S3 * m * (7 * windowProd 11 7) ≤ 2 * B3 * m * (6 * windowPredProd 11 7) := by
        have := Nat.mul_le_mul_left m hratio
        linarith only [this]
      have hstep3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hstep1 hstep2)
      rw [hsig_n, hn_eq] at hab_n
      dsimp only [B3, S3] at hab_n hstep3
      clear * - hab_n hstep3; omega
    have hp2_mem : p2 ∈ p2List := prime_mem_p2List hp2_pr hlt_all.1 hp2_le43
    -- Base b0 = 7 * p2 * 3 ^ 12 covered by k=4 check + 8 ternary lifts
    have hcop7p2 : Nat.Coprime 7 p2 := (Nat.coprime_primes (by decide) hp2_pr).mpr (by clear * - hg1; omega)
    have hcop_W3 : Nat.Coprime (7 * p2) 3 :=
      (show Nat.Coprime 7 3 by decide).mul_left ((Nat.coprime_primes hp2_pr p3).mpr (by clear * - hg1; omega))
    have hW_sig : sigma 1 (7 * p2) ≤ 400 := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop7p2,
          sigma_one_prime (by decide : Nat.Prime 7), sigma_one_prime hp2_pr]
      clear * - hp2_le43; omega
    obtain ⟨hc4, hb4⟩ := checkBase4_sound hp2_pr hp2_mem
    have hb0_cov0 := (lift_three_pow (Nat.mul_pos (by decide) hp2_pr.pos).ne'
      (dvd_mul_right 7 p2) hcop_W3 hW_sig hc4 hb4 8).1
    set b0 := 7 * p2 * B3
    have hb0_sig : sigma 1 b0 = 8 * (p2 + 1) * S3 := by
      dsimp only [b0]
      rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_W3.pow_right 12),
          isMultiplicative_sigma.map_mul_of_coprime hcop7p2,
          sigma_one_prime (by decide : Nat.Prime 7), sigma_one_prime hp2_pr, sigma_three_pow12]
    have hb0_big : 35600000 ≤ sigma 1 b0 - b0 := by
      rw [hb0_sig]; dsimp only [b0, B3, S3]; clear * - hg1; omega
    have hb0_rat : 3 * b0 ≤ 4 * (sigma 1 b0 - b0) := by
      rw [hb0_sig]; dsimp only [b0, B3, S3]; clear * - hg1 hp2_le43; omega
    have hb0_ge : 40920957 ≤ b0 := by
      dsimp only [b0, B3]; clear * - hg1; omega
    -- Divisibility of squarefree part b1 = b0 * p3' * p4 * p5 * p6 * p7 * p8 ∣ n
    have hfac_dvd : b0 * p3' * p4 * p5 * p6 * p7 * p8 ∣ n := by
      have h1 : 7 * p2 * p3' * p4 * p5 * p6 * p7 * p8 ∣ m := by
        rw [← hL_prod, hLeq]
        dsimp only [prodPow]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have hd (q : ℕ) (hq : q ∈ [7, p2, p3', p4, p5, p6, p7, p8]) : q ∣ q ^ m.factorization q :=
          dvd_pow_self q (by have := (hp_mem q hq).2.2; omega)
        have hmul := Nat.mul_dvd_mul (hd 7 (by simp))
          (Nat.mul_dvd_mul (hd p2 (by simp))
          (Nat.mul_dvd_mul (hd p3' (by simp))
          (Nat.mul_dvd_mul (hd p4 (by simp))
          (Nat.mul_dvd_mul (hd p5 (by simp))
          (Nat.mul_dvd_mul (hd p6 (by simp))
          (Nat.mul_dvd_mul (hd p7 (by simp)) (hd p8 (by simp))))))))
        convert hmul using 1; ring
      rw [hn_eq]
      have hmul := Nat.mul_dvd_mul_left B3 h1
      convert hmul using 1; dsimp only [b0]; ring
    have hle_n : b0 * p3' * p4 * p5 * p6 * p7 * p8 ≤ n := Nat.le_of_dvd ha.pos hfac_dvd
    have hp8_le : p8 ≤ 8725343 := by
      have hlo : B3 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * p8 ≤ b0 * p3' * p4 * p5 * p6 * p7 * p8 := by
        have h1 : B3 * 7 * 11 * 13 * 17 * 19 * 23 * 29 ≤ b0 * p3' * p4 * p5 * p6 * p7 := by
          have heq : b0 * p3' * p4 * p5 * p6 * p7 = B3 * 7 * p2 * p3' * p4 * p5 * p6 * p7 := by
            dsimp only [b0]; ring
          rw [heq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hg1) hg2) hg3) hg4) hg5) hg6
        exact Nat.mul_le_mul_right p8 h1
      have hconst : 114608674661481 ≤ B3 * 7 * 11 * 13 * 17 * 19 * 23 * 29 := by decide
      have hlo2 : 114608674661481 * p8 ≤ n := (Nat.mul_le_mul_right p8 hconst).trans (hlo.trans hle_n)
      clear * - hlo2 hn; omega
    -- Lift b0 through p3', p4, p5, p6, p7, p8 via dynamic lift_coprime
    have hcop_b0 (q : ℕ) (hq : q.Prime) (hgt : p2 < q) : b0.Coprime q := by
      dsimp only [b0]
      exact (((Nat.coprime_primes (by decide) hq).mpr (by clear * - hg1 hgt; omega)).mul_left
        ((Nat.coprime_primes hp2_pr hq).mpr (Nat.ne_of_lt hgt))).mul_left
        (((Nat.coprime_primes p3 hq).mpr (by clear * - hg1 hgt; omega)).pow_left 12)
    have hgap3 : 87 * (p3' + 2) ≤ sigma 1 b0 - b0 + 1 := by
      by_contra! hgt
      have hp3_big : 409194 ≤ p3' := by clear * - hgt hb0_big; omega
      have h1 : 40920957 * 409194 * 409194 * 409194 * 409194 * 409194 * 409194 ≤
          b0 * p3' * p4 * p5 * p6 * p7 * p8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul hb0_ge hp3_big)
          (by clear * - hp3_big hlt_all; omega)) (by clear * - hp3_big hlt_all; omega))
          (by clear * - hp3_big hlt_all; omega)) (by clear * - hp3_big hlt_all; omega))
          (by clear * - hp3_big hlt_all; omega)
      have hbig : LIMIT ≤ 40920957 * 409194 * 409194 * 409194 * 409194 * 409194 * 409194 := by decide
      clear * - h1 hle_n hbig hn; omega
    obtain ⟨hc3, hb3, hr3⟩ := lift_coprime hp3_pr (hcop_b0 p3' hp3_pr hlt_all.2.1)
      hb0_cov0 hb0_big hb0_rat hgap3
    have hb3_ge : 531972441 ≤ b0 * p3' :=
      (by decide : 531972441 ≤ 40920957 * 13).trans (Nat.mul_le_mul hb0_ge hg2)
    have hcop4 : (b0 * p3').Coprime p4 :=
      (hcop_b0 p4 hp4_pr (by clear * - hlt_all; omega)).mul_left
        ((Nat.coprime_primes hp3_pr hp4_pr).mpr (Nat.ne_of_lt hlt_all.2.2.1))
    have hgap4 : 87 * (p4 + 2) ≤ sigma 1 (b0 * p3') - b0 * p3' + 1 := by
      by_contra! hgt
      have hp4_big : 4585968 ≤ p4 := by clear * - hgt hb3_ge hr3; omega
      have h1 : 531972441 * 4585968 * 4585968 * 4585968 * 4585968 * 4585968 ≤
          b0 * p3' * p4 * p5 * p6 * p7 * p8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul hb3_ge hp4_big)
          (by clear * - hp4_big hlt_all; omega)) (by clear * - hp4_big hlt_all; omega))
          (by clear * - hp4_big hlt_all; omega)) (by clear * - hp4_big hlt_all; omega)
      have hbig : LIMIT ≤ 531972441 * 4585968 * 4585968 * 4585968 * 4585968 * 4585968 := by decide
      clear * - h1 hle_n hbig hn; omega
    obtain ⟨hc4', hb4', hr4'⟩ := lift_coprime hp4_pr hcop4 hc3 hb3 hr3 hgap4
    have hb4_ge : 9043531497 ≤ b0 * p3' * p4 :=
      (by decide : 9043531497 ≤ 531972441 * 17).trans (Nat.mul_le_mul hb3_ge hg3)
    have hcop5 : (b0 * p3' * p4).Coprime p5 :=
      ((hcop_b0 p5 hp5_pr (by clear * - hlt_all; omega)).mul_left
        ((Nat.coprime_primes hp3_pr hp5_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp4_pr hp5_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.1))
    obtain ⟨hc5, hb5, hr5⟩ := lift_coprime hp5_pr hcop5 hc4' hb4' hr4'
      (by clear * - hb4_ge hr4' hlt_all hp8_le; omega)
    have hb5_ge : 9043531497 ≤ b0 * p3' * p4 * p5 :=
      hb4_ge.trans (Nat.le_mul_of_pos_right _ hp5_pr.pos)
    have hcop6 : (b0 * p3' * p4 * p5).Coprime p6 :=
      (((hcop_b0 p6 hp6_pr (by clear * - hlt_all; omega)).mul_left
        ((Nat.coprime_primes hp3_pr hp6_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp4_pr hp6_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp5_pr hp6_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.1))
    obtain ⟨hc6, hb6, hr6⟩ := lift_coprime hp6_pr hcop6 hc5 hb5 hr5
      (by clear * - hb5_ge hr5 hlt_all hp8_le; omega)
    have hb6_ge : 9043531497 ≤ b0 * p3' * p4 * p5 * p6 :=
      hb5_ge.trans (Nat.le_mul_of_pos_right _ hp6_pr.pos)
    have hcop7 : (b0 * p3' * p4 * p5 * p6).Coprime p7 :=
      ((((hcop_b0 p7 hp7_pr (by clear * - hlt_all; omega)).mul_left
        ((Nat.coprime_primes hp3_pr hp7_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp4_pr hp7_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp5_pr hp7_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp6_pr hp7_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.1))
    obtain ⟨hc7, hb7, hr7⟩ := lift_coprime hp7_pr hcop7 hc6 hb6 hr6
      (by clear * - hb6_ge hr6 hlt_all hp8_le; omega)
    have hb7_ge : 9043531497 ≤ b0 * p3' * p4 * p5 * p6 * p7 :=
      hb6_ge.trans (Nat.le_mul_of_pos_right _ hp7_pr.pos)
    have hcop8 : (b0 * p3' * p4 * p5 * p6 * p7).Coprime p8 :=
      (((((hcop_b0 p8 hp8_pr (by clear * - hlt_all; omega)).mul_left
        ((Nat.coprime_primes hp3_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp4_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp5_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp6_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp7_pr hp8_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.2))
    obtain ⟨hc8, _, hr8⟩ := lift_coprime hp8_pr hcop8 hc7 hb7 hr7
      (by clear * - hb7_ge hr7 hp8_le; omega)
    set b1 := b0 * p3' * p4 * p5 * p6 * p7 * p8
    have hb1_sub : b1.properDivisors ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨hd1, hdlt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd1 hfac_dvd,
        lt_of_lt_of_le hdlt (Nat.le_of_dvd ha.pos hfac_dvd)⟩
    have hb1_ge : 3552868914505911 ≤ b1 := by
      have heq : b1 = B3 * 7 * p2 * p3' * p4 * p5 * p6 * p7 * p8 := by dsimp only [b1, b0]; ring
      rw [heq]
      have h1 : B3 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 ≤
          B3 * 7 * p2 * p3' * p4 * p5 * p6 * p7 * p8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hg1) hg2) hg3) hg4) hg5) hg6) hg7
      exact (by decide : 3552868914505911 ≤ B3 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31).trans h1
    -- Deficiency of n / 3 gives E < sigma 1 m < 2.51e15 < 2.66e15 ≤ sigma 1 b1 - b1 - 87
    have hdiv3_mem : 3 ^ 11 * m ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · rw [hn_eq]; refine ⟨3, ?_⟩; dsimp only [B3]; ring
      · rw [hn_eq]
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        dsimp only [B3]
        have hlt : 3 ^ 11 < 3 ^ 12 := by decide
        exact Nat.mul_lt_mul_of_pos_right hlt hm_pos
    have hdef3 := deficient_sigma (Nat.mul_pos (by decide : 0 < 3 ^ 11) (Nat.pos_of_ne_zero hm0)).ne'
      (hpd (3 ^ 11 * m) hdiv3_mem)
    have hcop11 : Nat.Coprime (3 ^ 11) m :=
      Nat.Coprime.coprime_dvd_left (pow_dvd_pow 3 (by decide : 11 ≤ 12)) hcop3
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop11, sigma_three_pow11] at hdef3
    have hE_hi : sigma 1 n - 2 * n ≤ sigma 1 b1 - b1 - 87 := by
      have hm_lt : m ≤ 1881676423158920 := by
        rw [hn_eq] at hn; dsimp only [B3] at hn; clear * - hn; omega
      have hE_lt : sigma 1 n - 2 * n < sigma 1 m := by
        have hsm_pos : 0 < sigma 1 m := by
          rw [hsig_n] at hab_n; dsimp only [S3] at hab_n; clear * - hab_n; omega
        rw [hsig_n, hn_eq]; dsimp only [B3, S3]; clear * - hdef3 hsm_pos; omega
      have hsm_lt : sigma 1 m ≤ 2508906618495660 := by
        clear * - hdef3 hm_lt; omega
      clear * - hE_lt hsm_lt hb1_ge hr8; omega
    obtain ⟨T, hT, hsum⟩ := covers_mono hb1_sub hc8 (sigma 1 n - 2 * n) hE87 hE_hi
    exact pseudoOfExcess ha.pos hT hsum (Nat.add_sub_cancel' hab_n.le).symm
