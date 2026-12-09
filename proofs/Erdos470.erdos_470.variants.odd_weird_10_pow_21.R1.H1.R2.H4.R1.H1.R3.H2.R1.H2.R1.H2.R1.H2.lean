import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Odd primitive abundant numbers below 10^21 with 10 prime factors, 3 || n, 5,11 \nmid n, 7,13 | n

For any odd primitive abundant `n < 10^21` with `n.primeFactors.card = 10`, `3 || n`, `7 | n`,
`13 | n`, and `5, 11 \nmid n`, let `E = sigma 1 n - 2 * n`. Since `3 || n` and `n` is odd,
`4 | sigma 1 n` and `2 * n ≡ 2 [MOD 4]`, so `E ≡ 2 [MOD 4]` and `0 < E < n`.

We split into two cases:
1. Small excess `E ≤ 36`: a kernel-verified branch-and-bound search combining size, abundancy,
   primitivity (`p ≥ sigma 1 b / (2 * b - sigma 1 b) + 1`), a 37-bit prefix divisor subset-sum
   bitmask, and the residue obstruction `sigma 1 b | 2 * b * r + E` (checking at most two
   candidates in `[lo, hi]` with odd-divisor, coprimality, discriminant, and prime-power `sigma`
   filters at `k = 2`) proves every surviving branch already has `E` as a subset sum of proper
   divisors of `n`.
2. Large excess `37 ≤ E`: abundancy forces the first four primes after `3` to be one of 16
   explicit tuples `[7, 13, p3, p4]` with `p4 ≤ 43`. Kernel-verified bitmask and greedy
   certificates establish subset-sum coverage `[37, sigma 1 b0 - b0 - 37]` for all 16 five-prime
   bases `b0` and an interval `[lo, lo + q]` inside `[0, 200]` for all 64 four-prime subproducts
   `b0 / q`. Extra-power lifting and prime-power lifting under `n < 10^21` extend coverage to
   `m8 = n / p9 ^ e9`. Finally, if `p9 ≤ 1000` prime-power lifting covers `n.properDivisors`
   directly, while if `1001 ≤ p9` a two-case argument using `m8 ≥ 6 * 10^10` and the deficiency
   of `m8` covers `[37, sigma 1 m8] ∋ E`.
-/

namespace OMA.Erdos470Card10ThreeSevenThirteen

open Finset ArithmeticFunction

private abbrev LIMIT : ℕ := 10 ^ 21

/- Section 1: Elementary sigma, subset-sum coverage, and interval lifting -/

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

private lemma pseudoOfDivisorsSubset {n E : ℕ} (hn : 0 < n) (hEn : E < n)
    {s : Finset ℕ} (hsub : s ⊆ n.divisors)
    (hsum : s.sum id = E) (hsig : sigma 1 n = 2 * n + E) : n.Pseudoperfect := by
  have hprop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem := hsub hd
    rw [Nat.mem_divisors] at hmem
    refine Nat.mem_properDivisors.mpr ⟨hmem.1, ?_⟩
    have hle : d ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  exact pseudoOfExcess hn hprop hsum hsig

private def Covers (S : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ U → ∃ T ⊆ S, T.sum id = x

private lemma covers_mono {S1 S2 : Finset ℕ} {L U : ℕ} (hsub : S1 ⊆ S2)
    (h : Covers S1 L U) : Covers S2 L U := fun x hx1 hx2 => by
  obtain ⟨T, hT, hsum⟩ := h x hx1 hx2
  exact ⟨T, hT.trans hsub, hsum⟩

private lemma covers_subinterval {S : Finset ℕ} {L1 U1 L2 U2 : ℕ}
    (hL : L1 ≤ L2) (hU : U2 ≤ U1) (h : Covers S L1 U1) : Covers S L2 U2 :=
  fun x hx1 hx2 => h x (hL.trans hx1) (hx2.trans hU)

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

private lemma lift_coprime {A q : ℕ} (hq : q.Prime) (hcop : A.Coprime q)
    (hcov : Covers A.properDivisors 37 (sigma 1 A - A - 37))
    (hbig : 73000 ≤ sigma 1 A - A)
    (hrat : A ≤ 2 * (sigma 1 A - A))
    (hgap : 37 * (q + 2) ≤ sigma 1 A - A + 1) :
    Covers (A * q).properDivisors 37 (sigma 1 (A * q) - A * q - 37) ∧
    sigma 1 A - A ≤ sigma 1 (A * q) - A * q ∧
    A * q ≤ 2 * (sigma 1 (A * q) - A * q) := by
  set SA := sigma 1 A - A
  have hSA37 : SA - 37 + 37 = SA := by omega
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
      (37 + q * 37) ((SA - 37) + q * (SA - 37)) :=
    covers_scale_union hdisj hcov hcov hq.pos (by nlinarith only [hgap, hSA37, hq2])
      (by omega)
  have hS1_cov2 : Covers (A.properDivisors ∪ A.properDivisors.image (q * ·))
      37 ((SA - 37) + q * (SA - 37)) :=
    covers_union (covers_mono Finset.subset_union_left hcov) hS1_cov
      (by nlinarith only [hgap, hSA37])
  have hA_nmem : A ∉ A.properDivisors ∪ A.properDivisors.image (q * ·) := by
    simp only [Finset.mem_union, Nat.mem_properDivisors, Finset.mem_image, not_or, not_and,
      not_exists]
    refine ⟨fun _ hlt => lt_irrefl A hlt, fun e _ heq => ?_⟩
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨e, heq.symm⟩ dvd_rfl)
  have hA_le : 37 + A ≤ (SA - 37) + q * (SA - 37) + 1 := by
    nlinarith only [hrat, hbig, hq2, hSA37]
  have hAq_cov0 : Covers (A * q).properDivisors 37 (((SA - 37) + q * (SA - 37)) + A) := by
    rw [hpart]
    exact covers_insert hS1_cov2 hA_nmem hA_le
  have hAq_sum : (A * q).properDivisors.sum id = sigma 1 (A * q) - A * q := by
    have := sigma_eq_properSum_add_self (A * q); omega
  have hmid : (A * q).properDivisors.sum id ≤ 2 * (((SA - 37) + q * (SA - 37)) + A) + 1 := by
    rw [hAq_sum, hAq_sig]
    nlinarith only [hbig, hq2, hSA37]
  have hAq_cov : Covers (A * q).properDivisors 37 (sigma 1 (A * q) - A * q - 37) := by
    have h := covers_symm hAq_cov0 hmid
    rwa [hAq_sum] at h
  refine ⟨hAq_cov, ?_, ?_⟩
  · rw [hAq_sig]; nlinarith only [hbig, hq2]
  · rw [hAq_sig]; nlinarith only [hrat, hq2]

private lemma lift_same_prime {W q v L_W : ℕ} (hW0 : W ≠ 0) (hq : q.Prime) (hcop : W.Coprime q)
    (hq7 : 7 ≤ q) (hv : 1 ≤ v)
    (hcovA : Covers (W * q ^ v).properDivisors 37 (sigma 1 (W * q ^ v) - W * q ^ v - 37))
    (hbigA : 73000 ≤ sigma 1 (W * q ^ v) - W * q ^ v)
    (hratA : W * q ^ v ≤ 2 * (sigma 1 (W * q ^ v) - W * q ^ v))
    (hcovW : Covers W.divisors L_W (L_W + q))
    (hgap : L_W + q * 37 ≤ sigma 1 (W * q ^ v) - W * q ^ v - 37 + 1) :
    Covers (W * q ^ (v + 1)).properDivisors 37 (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) - 37) ∧
    sigma 1 (W * q ^ v) - W * q ^ v ≤ sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) ∧
    W * q ^ (v + 1) ≤ 2 * (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1)) := by
  set A := W * q ^ v
  set SA := sigma 1 A - A
  have hSA37 : SA - 37 + 37 = SA := by omega
  have hsig_next : sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) = sigma 1 W + q * SA := by
    have h1 : sigma 1 (W * q ^ (v + 1)) = sigma 1 W * sigma 1 (q ^ (v + 1)) :=
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (v + 1))
    have h2 : sigma 1 A = sigma 1 W * sigma 1 (q ^ v) :=
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right v)
    have hq_rec : sigma 1 (q ^ (v + 1)) = q * sigma 1 (q ^ v) + 1 := by
      rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
          Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp_rw [pow_succ']
    have hA_le : A ≤ sigma 1 A := by have := sigma_eq_properSum_add_self A; omega
    have hSA_add : SA + A = sigma 1 A := Nat.sub_add_cancel hA_le
    have hAq_eq : W * q ^ (v + 1) = q * A := by dsimp only [A]; rw [pow_succ]; ring
    have hAq_le : W * q ^ (v + 1) ≤ sigma 1 (W * q ^ (v + 1)) := by
      have := sigma_eq_properSum_add_self (W * q ^ (v + 1)); omega
    zify [hA_le, hAq_le]
    have hSAz : (SA : ℤ) + (A : ℤ) = (sigma 1 A : ℤ) := by exact_mod_cast hSA_add
    have h1z : (sigma 1 (W * q ^ (v + 1)) : ℤ) =
        (sigma 1 W : ℤ) * ((q : ℤ) * (sigma 1 (q ^ v) : ℤ) + 1) := by
      rw [h1, hq_rec]; push_cast; ring
    have h2z : (sigma 1 A : ℤ) = (sigma 1 W : ℤ) * (sigma 1 (q ^ v) : ℤ) := by exact_mod_cast h2
    have h3z : (W * q ^ (v + 1) : ℤ) = (q : ℤ) * (A : ℤ) := by exact_mod_cast hAq_eq
    nlinarith only [hSAz, h1z, h2z, h3z]
  have hpart := properDivisors_mul_prime_pow hW0 hq hv
  have hdisj : Disjoint W.divisors (A.properDivisors.image (q * ·)) :=
    disjoint_coprime_image hq hcop (fun d hd => (Nat.mem_divisors.mp hd).1)
  have hscaled : Covers (W * q ^ (v + 1)).properDivisors
      (L_W + q * 37) ((L_W + q) + q * (SA - 37)) := by
    rw [hpart]
    exact covers_scale_union hdisj hcovW hcovA hq.pos (by omega) (by omega)
  have hsubA : A.properDivisors ⊆ (W * q ^ (v + 1)).properDivisors := by
    intro d hd
    obtain ⟨hdA, hdlt⟩ := Nat.mem_properDivisors.mp hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans hdA ⟨q, by dsimp only [A]; rw [pow_succ]; ring⟩, ?_⟩
    have hAq : W * q ^ (v + 1) = A * q := by dsimp only [A]; rw [pow_succ]; ring
    rw [hAq]
    exact lt_of_lt_of_le hdlt (Nat.le_mul_of_pos_right A hq.pos)
  have hcov0 : Covers (W * q ^ (v + 1)).properDivisors 37 ((L_W + q) + q * (SA - 37)) :=
    covers_union (covers_mono hsubA hcovA) hscaled hgap
  have hsigW_le : sigma 1 W ≤ SA := by
    have h1 : (q + 1) * sigma 1 W ≤ sigma 1 A := by
      have hmul : sigma 1 A = sigma 1 W * sigma 1 (q ^ v) :=
        isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right v)
      have hqv : q + 1 ≤ sigma 1 (q ^ v) := by
        rw [sigma_one_apply_prime_pow hq]
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hv
        rw [Finset.sum_range_succ']
        have hsub' : {0} ⊆ Finset.range (u + 1) := by simp
        have hsum' := Finset.sum_le_sum_of_subset (f := fun i => q ^ (i + 1)) hsub'
        simp only [Finset.sum_singleton, zero_add, pow_one, pow_zero] at hsum' ⊢
        omega
      rw [hmul, mul_comm]
      exact Nat.mul_le_mul_left _ hqv
    have hA_le : A ≤ sigma 1 A := by have := sigma_eq_properSum_add_self A; omega
    have hsigA_le : sigma 1 A ≤ 3 * SA := by omega
    nlinarith only [h1, hsigA_le, hq7]
  have hsum_eq : (W * q ^ (v + 1)).properDivisors.sum id = sigma 1 W + q * SA := by
    have := sigma_eq_properSum_add_self (W * q ^ (v + 1)); omega
  have hmid : (W * q ^ (v + 1)).properDivisors.sum id ≤
      2 * ((L_W + q) + q * (SA - 37)) + 1 := by
    rw [hsum_eq]
    nlinarith only [hsigW_le, hbigA, hq7, hSA37]
  have hcov_final : Covers (W * q ^ (v + 1)).properDivisors 37
      (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) - 37) := by
    have h := covers_symm hcov0 hmid
    rw [hsum_eq, ← hsig_next] at h
    exact h
  refine ⟨hcov_final, ?_, ?_⟩
  · rw [hsig_next]; nlinarith only [hbigA, hq7]
  · rw [hsig_next]
    have hAq : W * q ^ (v + 1) = q * A := by dsimp only [A]; rw [pow_succ]; ring
    rw [hAq]
    nlinarith only [hratA]

private lemma lift_prime_pow {A q e : ℕ} (hq : q.Prime) (hcop : A.Coprime q)
    (hq7 : 7 ≤ q) (he : 1 ≤ e)
    (hcov : Covers A.properDivisors 37 (sigma 1 A - A - 37))
    (hbig : 73000 ≤ sigma 1 A - A)
    (hrat : A ≤ 2 * (sigma 1 A - A))
    (hgap : 37 * (q + 2) ≤ sigma 1 A - A + 1) :
    Covers (A * q ^ e).properDivisors 37 (sigma 1 (A * q ^ e) - A * q ^ e - 37) ∧
    sigma 1 A - A ≤ sigma 1 (A * q ^ e) - A * q ^ e ∧
    A * q ^ e ≤ 2 * (sigma 1 (A * q ^ e) - A * q ^ e) := by
  have hA0 : A ≠ 0 := by intro h; subst h; simp at hbig
  have hcovA_div : Covers A.divisors 37 (37 + q) := by
    have hsub : (sigma 1 A - A - 37) + 37 = sigma 1 A - A := by omega
    exact covers_subinterval le_rfl (by nlinarith only [hgap, hbig, hq7, hsub])
      (covers_mono Nat.properDivisors_subset_divisors hcov)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction u with
  | zero =>
    simpa [pow_one] using lift_coprime hq hcop hcov hbig hrat hgap
  | succ u ih =>
    obtain ⟨hcov1, hge1, hrat1⟩ := ih
    have hbig1 : 73000 ≤ sigma 1 (A * q ^ (u + 1)) - A * q ^ (u + 1) := hbig.trans hge1
    have hgap1 : 37 + q * 37 ≤ sigma 1 (A * q ^ (u + 1)) - A * q ^ (u + 1) - 37 + 1 := by
      have hsub : (sigma 1 (A * q ^ (u + 1)) - A * q ^ (u + 1) - 37) + 37 =
          sigma 1 (A * q ^ (u + 1)) - A * q ^ (u + 1) := by omega
      nlinarith only [hgap, hge1, hsub]
    obtain ⟨hcov2, hge2, hrat2⟩ :=
      lift_same_prime hA0 hq hcop hq7 (by omega) hcov1 hbig1 hrat1 hcovA_div hgap1
    exact ⟨hcov2, hge1.trans hge2, hrat2⟩

private lemma lift_extra_powers (m0 : ℕ)
    (hsub_cov : ∀ q, q.Prime → q ∣ m0 → q ≠ 3 →
      7 ≤ q ∧ q ≤ 43 ∧ ∃ W0 L_W, W0 ∣ m0 ∧ W0.Coprime q ∧ L_W ≤ 200 ∧
        Covers W0.divisors L_W (L_W + q)) :
    ∀ (t : ℕ), 0 < t → (∀ q, q.Prime → q ∣ t → q ∣ m0 ∧ q ≠ 3) →
      Covers m0.properDivisors 37 (sigma 1 m0 - m0 - 37) →
      73000 ≤ sigma 1 m0 - m0 →
      m0 ≤ 2 * (sigma 1 m0 - m0) →
      Covers (m0 * t).properDivisors 37 (sigma 1 (m0 * t) - m0 * t - 37) ∧
      73000 ≤ sigma 1 (m0 * t) - m0 * t ∧
      m0 * t ≤ 2 * (sigma 1 (m0 * t) - m0 * t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht0 hprime_dvd hcov0 hbig0 hrat0
    by_cases ht1 : t = 1
    · subst ht1; simpa using ⟨hcov0, hbig0, hrat0⟩
    · obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd ht1
      obtain ⟨t', rfl⟩ := hqt
      have ht'0 : 0 < t' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ht0; omega
      have ht'_lt : t' < q * t' := lt_mul_of_one_lt_left ht'0 hq.one_lt
      have hsub_t' : ∀ r, r.Prime → r ∣ t' → r ∣ m0 ∧ r ≠ 3 := fun r hr hrt =>
        hprime_dvd r hr (dvd_mul_of_dvd_right hrt q)
      obtain ⟨hcov1, hbig1, hrat1⟩ := ih t' ht'_lt ht'0 hsub_t' hcov0 hbig0 hrat0
      have ⟨hqm0, hqne3⟩ := hprime_dvd q hq (dvd_mul_right q t')
      obtain ⟨hq7, hqle, W0, L_W, hW0_dvd, hW0_cop, hLW, hcovW0⟩ := hsub_cov q hq hqm0 hqne3
      have hA0 : m0 * t' ≠ 0 := by
        intro h; rw [h] at hbig1; simp at hbig1
      let v := (m0 * t').factorization q
      let W := (m0 * t') / q ^ v
      have hW0 : W ≠ 0 := (Nat.ordCompl_pos q hA0).ne'
      have hcop : W.Coprime q := (Nat.coprime_ordCompl hq hA0).symm
      have hv1 : 1 ≤ v := hq.factorization_pos_of_dvd hA0 (dvd_mul_of_dvd_left hqm0 t')
      have hA_eq : m0 * t' = W * q ^ v := by
        rw [mul_comm W]; exact (Nat.ordProj_mul_ordCompl_eq_self (m0 * t') q).symm
      have hAq_eq : m0 * (q * t') = W * q ^ (v + 1) := by
        calc m0 * (q * t') = (m0 * t') * q := by ring
          _ = W * q ^ v * q := by rw [hA_eq]
          _ = W * q ^ (v + 1) := by rw [pow_succ]; ring
      have hW0_dvd_W : W0 ∣ W := by
        have h1 : W0 ∣ m0 * t' := dvd_mul_of_dvd_left hW0_dvd t'
        rw [hA_eq] at h1
        exact (hW0_cop.pow_right v).dvd_of_dvd_mul_right h1
      have hcovW : Covers W.divisors L_W (L_W + q) :=
        covers_mono (Nat.divisors_subset_of_dvd hW0 hW0_dvd_W) hcovW0
      rw [hA_eq] at hcov1 hbig1 hrat1
      rw [hAq_eq]
      obtain ⟨hcov2, hge2, hrat2⟩ :=
        lift_same_prime hW0 hq hcop hq7 hv1 hcov1 hbig1 hrat1 hcovW (by omega)
      exact ⟨hcov2, hbig1.trans hge2, hrat2⟩

private lemma lift_last_prime {m p e : ℕ}
    (hp : p.Prime) (hcop : m.Coprime p) (he : 1 ≤ e) (hp1001 : 1001 ≤ p)
    (hm_ge : 6 * 10 ^ 10 ≤ m) (hlim : m * p ^ e < LIMIT)
    (hab : (m * p ^ e).Abundant)
    (hprim : ∀ d ∈ (m * p ^ e).properDivisors, d.Deficient)
    (hcov_m : Covers m.properDivisors 37 (sigma 1 m - m - 37))
    (hE37 : 37 ≤ sigma 1 (m * p ^ e) - 2 * (m * p ^ e)) :
    (m * p ^ e).Pseudoperfect := by
  set n := m * p ^ e
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := Nat.mul_pos hm0 (pow_pos hp.pos e)
  have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hm_prop : m ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, lt_mul_of_one_lt_right hm0 hpe_gt1⟩
  have hdef_m : sigma 1 m < 2 * m := deficient_sigma hm0.ne' (hprim m hm_prop)
  have hab_n : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab
  have hsig_n : sigma 1 n = sigma 1 m * sigma 1 (p ^ e) :=
    isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)
  have hE_lt_sigm : sigma 1 n - 2 * n < sigma 1 m := by
    obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    have hdiv_mem : m * p ^ k ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left m (pow_dvd_pow p (by omega)),
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt (by omega)) hm0⟩
    have hdef_prev := deficient_sigma (Nat.mul_pos hm0 (pow_pos hp.pos k)).ne' (hprim _ hdiv_mem)
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right k)] at hdef_prev
    have hq_rec : sigma 1 (p ^ e) = p * sigma 1 (p ^ k) + 1 := by
      rw [hk, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
          Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp_rw [pow_succ']
    have hn_eq : n = p * (m * p ^ k) := by dsimp only [n]; rw [hk, pow_succ]; ring
    have h1 : sigma 1 n = p * (sigma 1 m * sigma 1 (p ^ k)) + sigma 1 m := by
      rw [hsig_n, hq_rec]; ring
    have hsub : (sigma 1 n - 2 * n) + 2 * n = sigma 1 n := Nat.sub_add_cancel hab_n.le
    have hp_pos := hp.pos
    nlinarith only [h1, hdef_prev, hn_eq, hab_n, hsub, hp_pos]
  have hEn : sigma 1 n - 2 * n < n := by
    have h2 : 2 * m < m * p ^ e := by
      have : 2 < p ^ e := lt_of_lt_of_le (by omega : 2 < p) (Nat.le_self_pow (by omega) p)
      nlinarith only [this, hm0]
    omega
  have hpref : 2 * m * (p - 1) < sigma 1 m * p := by
    have h1 := sigma_prime_pow_mul_pred_lt hp e
    have hs_pos : 0 < sigma 1 m := by have := sigma_eq_properSum_add_self m; omega
    have h2 : 2 * m * (p - 1) * p ^ e < sigma 1 m * p * p ^ e := by
      have hm1 := Nat.mul_lt_mul_of_pos_right hab_n (show 0 < p - 1 by omega)
      have hm2 := Nat.mul_lt_mul_of_pos_left h1 hs_pos
      rw [hsig_n] at hm1
      dsimp only [n] at hm1
      nlinarith only [hm1, hm2]
    exact Nat.lt_of_mul_lt_mul_right h2
  set d := 2 * m - sigma 1 m
  have hdp : d * p < 2 * m := by
    have hds : d + sigma 1 m = 2 * m := Nat.sub_add_cancel hdef_m.le
    have h1 : 2 * m * (p - 1) + 2 * m = 2 * m * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have h2 : d * p + sigma 1 m * p = 2 * m * p := by rw [← add_mul, hds]
    omega
  have hm_lt_2Sm : m < 2 * (sigma 1 m - m) := by
    have h1 : 3 * p ≤ 4 * (p - 1) := by omega
    have h2 : 6 * m * p < 4 * sigma 1 m * p := by
      have hm1 := Nat.mul_le_mul_left (2 * m) h1
      have hm2 := Nat.mul_lt_mul_of_pos_left hpref (by decide : 0 < 4)
      nlinarith only [hm1, hm2]
    have h3 : 6 * m < 4 * sigma 1 m := Nat.lt_of_mul_lt_mul_right h2
    have hm_le : m ≤ sigma 1 m := by have := sigma_eq_properSum_add_self m; omega
    omega
  have hp_le : p ≤ 2 * 10 ^ 10 := by
    have h1 : m * p ≤ n := Nat.mul_le_mul_left m (Nat.le_self_pow (by omega) p)
    have h2 : 6 * 10 ^ 10 * p ≤ m * p := Nat.mul_le_mul_right p hm_ge
    unfold LIMIT at hlim
    omega
  have hSm_big : 3 * 10 ^ 10 ≤ sigma 1 m - m := by
    clear * - hm_ge hm_lt_2Sm; omega
  have hdiv_sub : m.properDivisors ⊆ n.divisors :=
    (Nat.properDivisors_subset_divisors).trans (Nat.divisors_subset_of_dvd hn0.ne' (dvd_mul_right m _))
  have hm_mem_n : m ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right m _, hn0.ne'⟩
  have hp_mem_n : p ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m, hn0.ne'⟩
  have hcov_n : Covers n.divisors 37 (sigma 1 m) := by
    by_cases hcase : d + 74 ≤ p
    · have hp_nmem_m : p ∉ m.properDivisors := fun hm =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_properDivisors.mp hm).1 dvd_rfl)
      have hm_nmem_m : m ∉ m.properDivisors := fun hm =>
        lt_irrefl m (Nat.mem_properDivisors.mp hm).2
      have h1 : Covers (insert p m.properDivisors) 37 (sigma 1 m - m - 37 + p) :=
        covers_insert hcov_m hp_nmem_m (by clear * - hp_le hSm_big; omega)
      have h2 : Covers (insert m m.properDivisors) (m + 37) (sigma 1 m - 37) := by
        intro x hx1 hx2
        obtain ⟨T, hT, hsum⟩ := hcov_m (x - m) (by clear * - hx1; omega)
          (by clear * - hx2 hSm_big; omega)
        have hmT : m ∉ T := fun hm => hm_nmem_m (hT hm)
        refine ⟨insert m T, Finset.insert_subset_insert m hT, ?_⟩
        rw [Finset.sum_insert hmT, hsum]; simp only [id_eq]; omega
      have hp_nmem_m2 : p ∉ insert m m.properDivisors := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun h => ?_, hp_nmem_m⟩
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (h ▸ dvd_rfl) dvd_rfl)
      have h3 : Covers (insert p (insert m m.properDivisors)) (m + 37) (sigma 1 m - 37 + p) :=
        covers_insert h2 hp_nmem_m2 (by clear * - hp_le hSm_big; omega)
      have h1n : Covers n.divisors 37 (sigma 1 m - m - 37 + p) :=
        covers_mono (Finset.insert_subset hp_mem_n hdiv_sub) h1
      have h3n : Covers n.divisors (m + 37) (sigma 1 m - 37 + p) :=
        covers_mono (Finset.insert_subset hp_mem_n (Finset.insert_subset hm_mem_n hdiv_sub)) h3
      have hall := covers_union h1n h3n (by clear * - hcase hdef_m hSm_big; omega)
      exact covers_subinterval le_rfl (by clear * - hp1001 hSm_big; omega) hall
    · have hpl : p < d + 74 := by omega
      have hgap : 37 + p * 37 ≤ (sigma 1 m - m - 37) + 1 := by
        by_contra! hgt
        have hp2 : p * p < 2 * m + 74 * p := by
          have h1 : p * p < p * (d + 74) := Nat.mul_lt_mul_of_pos_left hpl hp.pos
          nlinarith only [h1, hdp]
        have hm_bd : m < 74 * (p + 2) := by
          have h1 : sigma 1 m - m < 37 * (p + 2) := by clear * - hgt hSm_big; omega
          clear * - hm_lt_2Sm h1; omega
        nlinarith only [hp2, hm_bd, hp1001]
      have hdisj : Disjoint m.properDivisors (m.properDivisors.image (p * ·)) :=
        disjoint_coprime_image hp hcop (fun x hx => (Nat.mem_properDivisors.mp hx).1)
      have hsc : Covers (m.properDivisors ∪ m.properDivisors.image (p * ·))
          (37 + p * 37) ((sigma 1 m - m - 37) + p * (sigma 1 m - m - 37)) :=
        covers_scale_union hdisj hcov_m hcov_m hp.pos (by clear * - hp_le hSm_big; omega)
          (by clear * - hSm_big; omega)
      have himg_sub : m.properDivisors.image (p * ·) ⊆ n.divisors := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hyd : y ∣ m := (Nat.mem_properDivisors.mp hy).1
        refine Nat.mem_divisors.mpr ⟨?_, hn0.ne'⟩
        rw [mul_comm p y]
        exact Nat.mul_dvd_mul hyd (dvd_pow_self p (by omega))
      have hun := covers_union (covers_mono hdiv_sub hcov_m)
        (covers_mono (Finset.union_subset hdiv_sub himg_sub) hsc) hgap
      have hhi : sigma 1 m ≤ (sigma 1 m - m - 37) + p * (sigma 1 m - m - 37) := by
        have hm_le : m ≤ sigma 1 m := by have := sigma_eq_properSum_add_self m; omega
        have hSm : (sigma 1 m - m - 37) + 37 = sigma 1 m - m := by clear * - hSm_big; omega
        have hS37 : (sigma 1 m - m) + m = sigma 1 m := Nat.sub_add_cancel hm_le
        nlinarith only [hm_lt_2Sm, hp1001, hSm_big, hSm, hS37]
      exact covers_subinterval le_rfl hhi hun
  obtain ⟨T, hT, hsum⟩ := hcov_n (sigma 1 n - 2 * n) hE37 hE_lt_sigm.le
  exact pseudoOfDivisorsSubset hn0 hEn hT hsum (Nat.add_sub_cancel' hab_n.le).symm

/- Section 2: Bitmask, prime table, window bounds, and 4-prefix certificate -/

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

private def primeAt : ℕ → ℕ
  | 0 => 7 | 1 => 13 | 2 => 17 | 3 => 19 | 4 => 23 | 5 => 29 | 6 => 31 | 7 => 37 | 8 => 41
  | 9 => 43 | 10 => 47 | 11 => 53 | 12 => 59 | 13 => 61 | 14 => 67 | 15 => 71 | 16 => 73 | 17 => 79
  | 18 => 83 | 19 => 89 | 20 => 97 | 21 => 101 | 22 => 103 | 23 => 107 | 24 => 109 | 25 => 113 | 26 => 127
  | 27 => 131 | 28 => 137 | 29 => 139 | 30 => 149 | 31 => 151 | 32 => 157 | 33 => 163 | 34 => 167 | 35 => 173
  | 36 => 179 | 37 => 181 | 38 => 191 | 39 => 193 | 40 => 197 | 41 => 199 | 42 => 211 | 43 => 223 | 44 => 227
  | 45 => 229 | 46 => 233 | 47 => 239 | 48 => 241 | 49 => 251 | 50 => 257 | 51 => 263 | 52 => 269 | 53 => 271
  | 54 => 277 | 55 => 281 | 56 => 283 | 57 => 293 | 58 => 307 | 59 => 311 | 60 => 313 | 61 => 317 | 62 => 331
  | 63 => 337 | 64 => 347 | 65 => 349 | 66 => 353 | 67 => 359 | 68 => 367 | 69 => 373 | 70 => 379 | 71 => 383
  | 72 => 389 | 73 => 397 | 74 => 401 | 75 => 409 | 76 => 419 | 77 => 421 | 78 => 431 | 79 => 433 | 80 => 439
  | 81 => 443 | 82 => 449 | 83 => 457 | 84 => 461 | 85 => 463 | 86 => 467 | 87 => 479 | 88 => 487 | 89 => 491
  | 90 => 499 | 91 => 503 | 92 => 509 | 93 => 521 | 94 => 523 | 95 => 541 | 96 => 547 | 97 => 557 | 98 => 563
  | 99 => 569 | 100 => 571 | 101 => 577 | 102 => 587 | 103 => 593 | 104 => 599 | 105 => 601 | 106 => 607 | 107 => 613
  | 108 => 617 | 109 => 619 | 110 => 631 | 111 => 641 | 112 => 643 | 113 => 647 | 114 => 653 | 115 => 659 | 116 => 661
  | 117 => 673 | 118 => 677 | 119 => 683 | 120 => 691 | 121 => 701 | 122 => 709 | 123 => 719 | 124 => 727 | 125 => 733
  | _ => 739

private def isSmallComp (q : ℕ) : Bool :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ).any fun d => decide (d < q ∧ q % d = 0)

private lemma not_prime_of_isSmallComp {q : ℕ} (h : isSmallComp q = true) : ¬ q.Prime := by
  intro hq
  simp only [isSmallComp, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, hlt, hmod⟩ := h
  have hd1 : d ≠ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
  · exact hd1 h1
  · omega

private def checkGapRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (decide (lo = 11) || isSmallComp lo) && checkGapRange (lo + 1) len

private lemma checkGapRange_sound (lo len : ℕ) (h : checkGapRange lo len = true) :
    ∀ q, lo ≤ q → q < lo + len → q = 11 ∨ isSmallComp q = true := by
  induction len generalizing lo with
  | zero => intro q _ _; omega
  | succ len ih =>
    intro q hlo hhi
    simp only [checkGapRange, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 q (by omega) (by omega)

private def checkAllGaps : Bool :=
  (List.range 125).all fun i =>
    let a := primeAt i
    let b := primeAt (i + 1)
    decide (a < b) && checkGapRange (a + 1) (b - a - 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem checkAllGaps_ok : checkAllGaps = true := by decide +kernel

private lemma primeAt_next_of_gt {idx p : ℕ} (hi : idx < 125) (hp : p.Prime)
    (h11 : p ≠ 11) (hgt : primeAt idx < p) : primeAt (idx + 1) ≤ p := by
  by_contra! hlt
  have h1 := List.all_eq_true.mp checkAllGaps_ok idx (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := checkGapRange_sound (primeAt idx + 1) (primeAt (idx + 1) - primeAt idx - 1) h1.2
    p (by omega) (by omega)
  rcases h2 with rfl | hcomp
  · exact h11 rfl
  · exact not_prime_of_isSmallComp hcomp hp

set_option maxRecDepth 20000 in
private lemma primeAt_ge_seven : ∀ i ∈ Finset.range 126, 7 ≤ primeAt i := by decide

set_option maxRecDepth 20000 in
private lemma primeAt_ge_13 : ∀ i ∈ Finset.Ico 1 126, 13 ≤ primeAt i := by decide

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
    ∀ idx, L.Pairwise (· < ·) → (∀ p ∈ L, p.Prime) → (∀ p ∈ L, p ≠ 11) →
      (∀ p ∈ L, 1 ≤ a p) → idx + L.length ≤ 126 →
      (∀ p, L.head? = some p → primeAt idx ≤ p) →
      windowProd idx L.length ≤ prodPow L a ∧
      (L ≠ [] → prodSig L a * windowPredProd idx L.length < prodPow L a * windowProd idx L.length) := by
  induction L with
  | nil =>
    intro idx _ _ _ _ _ _
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  | cons p L' ih =>
    intro idx hpair hprime hno ha hbound hhead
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
      have hq_no := hno q (by simp)
      have hhead' : ∀ r, (q :: L'').head? = some r → primeAt (idx + 1) ≤ r := by
        intro r hr
        simp only [List.head?_cons, Option.some.injEq] at hr
        subst hr
        exact primeAt_next_of_gt (by simp only [List.length_cons] at hbound; omega)
          hq_prime hq_no (lt_of_le_of_lt hp_ge hpq)
      have ⟨hih1, hih2⟩ := ih (idx + 1) hpair' (fun r hr => hprime r (by simp [hr]))
        (fun r hr => hno r (by simp [hr])) (fun r hr => ha r (by simp [hr]))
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

private lemma list_ge_const (L : List ℕ) (a : ℕ → ℕ) (c : ℕ) (hc : 2 ≤ c)
    (hprime : ∀ p ∈ L, p.Prime) (ha : ∀ p ∈ L, 1 ≤ a p) (hge : ∀ p ∈ L, c ≤ p) :
    c ^ L.length ≤ prodPow L a ∧
    (L ≠ [] → prodSig L a * (c - 1) ^ L.length < prodPow L a * c ^ L.length) := by
  induction L with
  | nil => exact ⟨le_rfl, fun h => absurd rfl h⟩
  | cons p L' ih =>
    have hp := hprime p (by simp)
    have hap := ha p (by simp)
    have hcp := hge p (by simp)
    have hpow_ge : c ≤ p ^ a p := hcp.trans (Nat.le_self_pow (by omega) p)
    have hsig_lt : sigma 1 (p ^ a p) * (c - 1) < p ^ a p * c :=
      sigma_mul_pred_lt_of_le hp hc hcp (a p)
    cases L' with
    | nil =>
      refine ⟨by simpa [prodPow] using hpow_ge, fun _ => ?_⟩
      simpa [prodPow, prodSig] using hsig_lt
    | cons q L'' =>
      have ⟨hih1, hih2⟩ := ih (fun r hr => hprime r (by simp [hr]))
        (fun r hr => ha r (by simp [hr])) (fun r hr => hge r (by simp [hr]))
      have hih2' := hih2 (by simp)
      refine ⟨?_, fun _ => ?_⟩
      · rw [List.length_cons, pow_succ', prodPow, List.map_cons, List.prod_cons]
        exact Nat.mul_le_mul hpow_ge hih1
      · have h1 : prodSig (p :: q :: L'') a * (c - 1) ^ (p :: q :: L'').length =
            (sigma 1 (p ^ a p) * (c - 1)) * (prodSig (q :: L'') a * (c - 1) ^ (q :: L'').length) := by
          simp only [prodSig, List.length_cons, pow_succ', List.map_cons, List.prod_cons]; ring
        have h2 : prodPow (p :: q :: L'') a * c ^ (p :: q :: L'').length =
            (p ^ a p * c) * (prodPow (q :: L'') a * c ^ (q :: L'').length) := by
          simp only [prodPow, List.length_cons, pow_succ', List.map_cons, List.prod_cons]; ring
        rw [h1, h2]
        exact Nat.mul_lt_mul_of_lt_of_lt hsig_lt hih2'

private lemma list_get_ge_primeAt (L : List ℕ) :
    ∀ idx, L.Pairwise (· < ·) → (∀ p ∈ L, p.Prime) → (∀ p ∈ L, p ≠ 11) →
      idx + L.length ≤ 126 → (∀ p, L.head? = some p → primeAt idx ≤ p) →
      ∀ j (hj : j < L.length), primeAt (idx + j) ≤ L[j]'hj := by
  induction L with
  | nil => intro _ _ _ _ _ _ j hj; simp at hj
  | cons p L' ih =>
    intro idx hpair hprime hno hbound hhead j hj
    cases j with
    | zero => exact hhead p rfl
    | succ j' =>
      cases L' with
      | nil => simp at hj
      | cons q L'' =>
        have hpair' := (List.pairwise_cons.mp hpair).2
        have hpq : p < q := (List.pairwise_cons.mp hpair).1 q (by simp)
        have hq_no := hno q (by simp)
        have hhead' : ∀ r, (q :: L'').head? = some r → primeAt (idx + 1) ≤ r := by
          intro r hr
          simp only [List.head?_cons, Option.some.injEq] at hr
          subst hr
          exact primeAt_next_of_gt (by simp only [List.length_cons] at hbound; omega)
            (hprime q (by simp)) hq_no (lt_of_le_of_lt (hhead p rfl) hpq)
        have hres := ih (idx + 1) hpair' (fun r hr => hprime r (by simp [hr]))
          (fun r hr => hno r (by simp [hr]))
          (by simp only [List.length_cons] at hbound ⊢; omega) hhead' j'
          (by simp only [List.length_cons] at hj ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres

private def valid4List : List (List ℕ) :=
  [ [7, 13, 17, 19],
    [7, 13, 17, 23],
    [7, 13, 17, 29],
    [7, 13, 17, 31],
    [7, 13, 17, 37],
    [7, 13, 17, 41],
    [7, 13, 17, 43],
    [7, 13, 19, 23],
    [7, 13, 19, 29],
    [7, 13, 19, 31],
    [7, 13, 19, 37],
    [7, 13, 19, 41],
    [7, 13, 23, 29],
    [7, 13, 23, 31],
    [7, 13, 23, 37],
    [7, 13, 29, 31] ]

private def checkPrefix4 : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, d, idx, num, den, acc =>
    let k := 9 - d
    if idx + k > 126 then false
    else if 2 * num * windowProd idx k ≤ 3 * den * windowPredProd idx k then true
    else if d == 4 then decide (acc.reverse ∈ valid4List)
    else
      let p := primeAt idx
      checkPrefix4 fuel (d + 1) (idx + 1) (num * p) (den * (p - 1)) (p :: acc) &&
      (if d == 0 || d == 1 then true else checkPrefix4 fuel d (idx + 1) num den acc)

private theorem checkPrefix4_ok : checkPrefix4 20 0 0 1 1 [] = true := by decide

private lemma checkPrefix4_sound (fuel : ℕ) :
    ∀ (d idx num den : ℕ) (acc rem : List ℕ) (a : ℕ → ℕ),
      checkPrefix4 fuel d idx num den acc = true →
      d ≤ 4 → rem.length = 9 - d →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime) →
      (∀ p ∈ rem, p ≠ 11) →
      (∀ p ∈ rem, 1 ≤ a p) →
      (∀ p, rem.head? = some p → primeAt idx ≤ p) →
      (d = 0 → rem.head? = some 7 ∧ rem.tail.head? = some 13) →
      (d = 1 → rem.head? = some 13 ∧ 1 ≤ idx) →
      0 < num → 0 < den →
      3 * den * prodPow rem a < 2 * num * prodSig rem a →
      acc.reverse ++ rem.take (4 - d) ∈ valid4List := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [checkPrefix4] at h
  | succ fuel ih =>
    intro d idx num den acc rem a hcheck hd4 hlen hpair hprime hno ha hhead hd0 hd1 hnum hden hab
    simp only [checkPrefix4] at hcheck
    by_cases hidx : idx + (9 - d) > 126
    · simp [hidx] at hcheck
    simp only [hidx, ↓reduceIte] at hcheck
    have hrem_ne : rem ≠ [] := by intro h; simp [h] at hlen; omega
    have ⟨_, hwin2⟩ := list_ge_window rem a idx hpair hprime hno ha (by omega) hhead
    have hwin2' := hwin2 hrem_ne
    rw [hlen] at hwin2'
    by_cases hpr : 2 * num * windowProd idx (9 - d) ≤ 3 * den * windowPredProd idx (9 - d)
    · exfalso
      have h1 : 2 * num * (prodSig rem a * windowPredProd idx (9 - d)) <
          2 * num * (prodPow rem a * windowProd idx (9 - d)) :=
        Nat.mul_lt_mul_of_pos_left hwin2' (by omega)
      have h2 : 2 * num * windowProd idx (9 - d) * prodPow rem a ≤
          3 * den * windowPredProd idx (9 - d) * prodPow rem a :=
        Nat.mul_le_mul_right _ hpr
      have h3 : 2 * num * prodSig rem a * windowPredProd idx (9 - d) <
          3 * den * prodPow rem a * windowPredProd idx (9 - d) := by
        calc 2 * num * prodSig rem a * windowPredProd idx (9 - d)
            = 2 * num * (prodSig rem a * windowPredProd idx (9 - d)) := by ring
          _ < 2 * num * (prodPow rem a * windowProd idx (9 - d)) := h1
          _ = 2 * num * windowProd idx (9 - d) * prodPow rem a := by ring
          _ ≤ 3 * den * windowPredProd idx (9 - d) * prodPow rem a := h2
          _ = 3 * den * prodPow rem a * windowPredProd idx (9 - d) := by ring
      have h4 := Nat.lt_of_mul_lt_mul_right h3
      omega
    simp only [hpr, ↓reduceIte] at hcheck
    by_cases hdeq : d = 4
    · subst hdeq
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hcheck
      simpa using hcheck
    · have hdb : (d == 4) = false := beq_false_of_ne hdeq
      simp only [hdb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      cases rem with
      | nil => exact absurd rfl hrem_ne
      | cons p rem' =>
        have hp_prime := hprime p (by simp)
        have hp_no := hno p (by simp)
        have ha_p := ha p (by simp)
        have hp_ge := hhead p rfl
        have hidx125 : idx < 125 := by omega
        rcases eq_or_lt_of_le hp_ge with hpeq | hpgt
        · have hrem'_len : rem'.length = 9 - (d + 1) := by simp only [List.length_cons] at hlen; omega
          have hrem'_pair := (List.pairwise_cons.mp hpair).2
          have hrem'_prime : ∀ q ∈ rem', q.Prime := fun q hq => hprime q (by simp [hq])
          have hrem'_no : ∀ q ∈ rem', q ≠ 11 := fun q hq => hno q (by simp [hq])
          have hrem'_a : ∀ q ∈ rem', 1 ≤ a q := fun q hq => ha q (by simp [hq])
          have hrem'_head : ∀ q, rem'.head? = some q → primeAt (idx + 1) ≤ q := by
            intro q hq
            have hq_mem := List.mem_of_head? hq
            have hpq := (List.pairwise_cons.mp hpair).1 q hq_mem
            exact primeAt_next_of_gt hidx125 (hrem'_prime q hq_mem) (hrem'_no q hq_mem) (hpeq ▸ hpq)
          have hsig_lt := sigma_prime_pow_mul_pred_lt hp_prime (a p)
          have hab' : 3 * (den * (p - 1)) * prodPow rem' a <
              2 * (num * p) * prodSig rem' a := by
            simp only [prodPow, prodSig, List.map_cons, List.prod_cons] at hab
            have hp1_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
            have h1 : 3 * (den * (p - 1)) * prodPow rem' a * p ^ a p <
                2 * num * (sigma 1 (p ^ a p) * (p - 1)) * prodSig rem' a := by
              have hm := Nat.mul_lt_mul_of_pos_right hab hp1_pos
              dsimp only [prodPow, prodSig]
              linarith only [hm]
            have h2 : 2 * num * (sigma 1 (p ^ a p) * (p - 1)) * prodSig rem' a <
                2 * num * (p ^ a p * p) * prodSig rem' a := by
              have hsp : 0 < prodSig rem' a := by
                have hpos : ∀ q ∈ rem', 0 < sigma 1 (q ^ a q) := fun q hq => by
                  rw [sigma_one_apply_prime_pow (hrem'_prime q hq), Finset.sum_range_succ']
                  simp only [pow_zero]; omega
                exact List.prod_pos fun x hx => by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hpos q hq
              have h3 := Nat.mul_lt_mul_of_pos_left hsig_lt (show 0 < 2 * num by omega)
              exact Nat.mul_lt_mul_of_pos_right h3 hsp
            have h3 : 3 * (den * (p - 1)) * prodPow rem' a * p ^ a p <
                2 * (num * p) * prodSig rem' a * p ^ a p := by
              calc _ < 2 * num * (p ^ a p * p) * prodSig rem' a := lt_trans h1 h2
                _ = 2 * (num * p) * prodSig rem' a * p ^ a p := by ring
            exact Nat.lt_of_mul_lt_mul_right h3
          have hck1 := hcheck.1
          rw [hpeq] at hck1
          have hres := ih (d + 1) (idx + 1) (num * p) (den * (p - 1)) (p :: acc) rem' a hck1
            (by omega) hrem'_len hrem'_pair hrem'_prime hrem'_no hrem'_a hrem'_head
            (fun h => by omega)
            (fun h => ⟨(hd0 (by omega)).2, by omega⟩)
            (Nat.mul_pos hnum hp_prime.pos)
            (Nat.mul_pos hden (by have := hp_prime.two_le; omega)) hab'
          have htake : (p :: rem').take (4 - d) = p :: rem'.take (4 - (d + 1)) := by
            have : 4 - d = (4 - (d + 1)) + 1 := by omega
            rw [this, List.take_succ_cons]
          rw [htake]
          simpa [List.reverse_cons, List.append_assoc] using hres
        · by_cases hd0' : d = 0
          · exfalso
            have h7 := (hd0 hd0').1
            simp only [List.head?_cons, Option.some.injEq] at h7
            have hge7 : 7 ≤ primeAt idx := primeAt_ge_seven idx (Finset.mem_range.mpr (by omega))
            omega
          · by_cases hd1' : d = 1
            · exfalso
              have ⟨h13, hidx1⟩ := hd1 hd1'
              simp only [List.head?_cons, Option.some.injEq] at h13
              have hge13 : 13 ≤ primeAt idx :=
                primeAt_ge_13 idx (Finset.mem_Ico.mpr ⟨hidx1, by omega⟩)
              omega
            · have hdb01 : (d == 0 || d == 1) = false := by
                rw [beq_false_of_ne hd0', beq_false_of_ne hd1']; rfl
              have hck2 := hcheck.2
              simp only [hdb01, Bool.false_eq_true, ↓reduceIte] at hck2
              have hp_next := primeAt_next_of_gt hidx125 hp_prime hp_no hpgt
              have hhead' : ∀ q, (p :: rem').head? = some q → primeAt (idx + 1) ≤ q := by
                intro q hq
                simp only [List.head?_cons, Option.some.injEq] at hq
                subst hq
                exact hp_next
              exact ih d (idx + 1) num den acc (p :: rem') a hck2 hd4 hlen hpair hprime hno ha hhead'
                (fun h => absurd h hd0') (fun h => absurd h hd1') hnum hden hab

/- Section 3: Base and subproduct interval certificates -/

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

private def divList : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let ds := divList ps
    ds ++ ds.map (p * ·)

private def allBitsRange (mask lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => mask.testBit lo && allBitsRange mask (lo + 1) len

private def foldGreedy (L : ℕ) : List ℕ → ℕ → Option ℕ
  | [], U => some U
  | d :: ds, U => if L + d ≤ U + 1 then foldGreedy L ds (U + d) else none

private def checkBase (ps : List ℕ) : Bool :=
  let b0 := ps.prod
  let sig := (ps.map (· + 1)).prod
  let tot := sig - b0
  let pdivs := sortList ((divList ps).filter (· < b0))
  let small := pdivs.filter (· ≤ 150)
  let big := pdivs.filter (150 < ·)
  let mask := maskOfList 300 small
  decide (pdivs.Nodup) &&
  pdivs.all (fun d => decide (d < b0 ∧ b0 % d = 0)) &&
  allBitsRange mask 37 264 &&
  match foldGreedy 37 big 300 with
  | none => false
  | some U => decide (tot ≤ 2 * U + 1 ∧ 73000 ≤ tot ∧ b0 ≤ 2 * tot)

private def checkSub (ps : List ℕ) (q : ℕ) : Bool :=
  let w0 := ps.prod
  let pdivs := sortList ((divList ps).filter (· < w0))
  let small := pdivs.filter (· ≤ 200)
  let mask := maskOfList 200 small
  decide (small.Nodup) &&
  small.all (fun d => decide (d ≤ w0 ∧ w0 % d = 0)) &&
  (List.range 200).any fun lo => decide (lo + q ≤ 200) && allBitsRange mask lo (q + 1)

private def allBaseLists : List (List ℕ) :=
  valid4List.map (3 :: ·)

private def allSubPairs : List (List ℕ × ℕ) :=
  valid4List.flatMap fun v => v.map fun q => (3 :: (v.filter (· ≠ q)), q)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem bases_ok : allBaseLists.all checkBase = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem subs_ok : allSubPairs.all (fun pq => checkSub pq.1 pq.2) = true := by decide +kernel

private theorem valid4_le43 : valid4List.all (fun v => v.all (fun p => decide (7 ≤ p ∧ p ≤ 43))) = true := by
  decide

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

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {xs : List ℕ}, q ∣ xs.prod → ∃ r ∈ xs, q ∣ r
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hq.two_le; omega)
  | x :: xs, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨x, by simp, h1⟩
    · obtain ⟨r, hr, hdr⟩ := prime_dvd_list_prod hq h2
      exact ⟨r, by simp [hr], hdr⟩

private lemma prime_dvd_prodPow {q : ℕ} (hq : q.Prime) {L : List ℕ} {a : ℕ → ℕ}
    (hpr : ∀ p ∈ L, p.Prime) (hdvd : q ∣ prodPow L a) : q ∈ L := by
  unfold prodPow at hdvd
  obtain ⟨x, hx, hqx⟩ := prime_dvd_list_prod hq hdvd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hqp := (Nat.prime_dvd_prime_iff_eq hq (hpr p hp)).mp (hq.dvd_of_dvd_pow hqx)
  rwa [hqp]

private lemma sigma_squarefree_list (ps : List ℕ)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) :
    sigma 1 ps.prod = (ps.map (· + 1)).prod := by
  induction ps with
  | nil => simp
  | cons p ps' ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hp := hpr p (by simp)
    have hcop : Nat.Coprime p ps'.prod := by
      refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
      obtain ⟨q, hq, hdq⟩ := prime_dvd_list_prod hp hd
      have hqp := (Nat.prime_dvd_prime_iff_eq hp (hpr q (by simp [hq]))).mp hdq
      exact hnd'.1 (hqp ▸ hq)
    rw [List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_prime hp, List.map_cons, List.prod_cons,
        ih hnd'.2 (fun q hq => hpr q (by simp [hq]))]

private lemma checkBase_sound (ps : List ℕ)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) (hck : checkBase ps = true) :
    Covers ps.prod.properDivisors 37 (sigma 1 ps.prod - ps.prod - 37) ∧
    73000 ≤ sigma 1 ps.prod - ps.prod ∧
    ps.prod ≤ 2 * (sigma 1 ps.prod - ps.prod) := by
  have hsig_eq : sigma 1 ps.prod = (ps.map (· + 1)).prod := sigma_squarefree_list ps hnd hpr
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  obtain ⟨⟨⟨hpnd, hpdvd⟩, hbits⟩, hfold⟩ := hck
  set b0 := ps.prod
  set pdivs := sortList ((divList ps).filter (· < b0))
  set small := pdivs.filter (· ≤ 150)
  set big := pdivs.filter (150 < ·)
  have hsmall_nd : small.Nodup := hpnd.filter _
  have hbig_nd : big.Nodup := hpnd.filter _
  have hmem_prop : ∀ d ∈ pdivs, d ∈ b0.properDivisors := fun d hd => by
    have h1 := hpdvd d hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.2, h1.1⟩
  have hsmall_sub : small.toFinset ⊆ b0.properDivisors := fun d hd =>
    hmem_prop d (List.mem_of_mem_filter (List.mem_toFinset.mp hd))
  have hcov_small : Covers small.toFinset 37 300 := by
    intro x hx1 hx2
    have hbit := allBitsRange_sound (maskOfList 300 small) 37 264 hbits x hx1 (by omega)
    exact maskOfList_sound small.toFinset small (fun d hd => List.mem_toFinset.mpr hd)
      hsmall_nd x hx2 hbit
  cases hfg : foldGreedy 37 big 300 with
  | none => rw [hfg] at hfold; simp at hfold
  | some U =>
    rw [hfg] at hfold
    simp only [decide_eq_true_eq] at hfold
    have hcovU : Covers b0.properDivisors 37 U :=
      foldGreedy_sound b0.properDivisors 37 big small.toFinset 300 U hsmall_sub
        (fun d hd => by
          simp only [big, List.mem_filter, decide_eq_true_eq] at hd
          refine ⟨hmem_prop d hd.1, fun hm => ?_⟩
          have hm' := List.mem_toFinset.mp hm
          simp only [small, List.mem_filter, decide_eq_true_eq] at hm'
          omega)
        hbig_nd hcov_small hfg
    have hsum_eq : b0.properDivisors.sum id = sigma 1 b0 - b0 := by
      have := sigma_eq_properSum_add_self b0; omega
    have hcov := covers_symm hcovU (by rw [hsum_eq, hsig_eq]; exact hfold.1)
    rw [hsum_eq] at hcov
    rw [hsig_eq]
    exact ⟨by rwa [hsig_eq] at hcov, hfold.2.1, hfold.2.2⟩

private lemma checkSub_sound (ps : List ℕ) (q : ℕ) (hck : checkSub ps q = true)
    (hw0 : ps.prod ≠ 0) :
    ∃ lo ≤ 200, Covers ps.prod.divisors lo (lo + q) := by
  simp only [checkSub, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range] at hck
  obtain ⟨⟨hsnd, hsdvd⟩, lo, hlo200, hloq, hbits⟩ := hck
  set w0 := ps.prod
  set small := (sortList ((divList ps).filter (· < w0))).filter (· ≤ 200)
  refine ⟨lo, by omega, fun x hx1 hx2 => ?_⟩
  have hbit := allBitsRange_sound (maskOfList 200 small) lo (q + 1) hbits x hx1 (by omega)
  exact maskOfList_sound w0.divisors small
    (fun d hd => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hsdvd d hd).2, hw0⟩)
    hsnd x (by omega) hbit

/- Section 4: Small-excess branch-and-bound verifier with primitivity & k=2 candidate killer -/

private structure Low where
  ds : List ℕ
  bits : ℕ

private def lowInit : Low := ⟨[1, 3], 27⟩

private def lowAddOne (st : Low) (d : ℕ) : Low :=
  if d ≤ 36 then ⟨d :: st.ds, addBit 36 st.bits d⟩ else st

private def lowAddLayer (z : ℕ) (base st : Low) : Low :=
  base.ds.foldl (fun acc d => lowAddOne acc (d * z)) st

private def lowStages (p : ℕ) (base : Low) : ℕ → ℕ → Low → Low
  | 0, _, st => st
  | e + 1, pe, st =>
    if 36 < pe then st
    else lowStages p base e (pe * p) (lowAddLayer pe base st)

private def lowExtend (p e : ℕ) (base : Low) : Low :=
  if 36 < p then base else lowStages p base e p base

private def bezout : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _, _ => 0
  | k + 1, a, b, x, y =>
    if b = 0 then x else bezout k b (a % b) y (x - (a / b : ℕ) * y)

private def negInv (x m : ℕ) : ℕ := (-(bezout 128 x m 1 0) % (m : ℤ)).toNat

private def findOddDiv (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, d =>
    if n < d * d * d then 0
    else if n % d = 0 then d
    else findOddDiv n fuel (d + 2)

private lemma findOddDiv_sound (n : ℕ) (hn2 : n % 2 ≠ 0) :
    ∀ (fuel d : ℕ), 3 ≤ d → d % 2 = 1 → (∀ x, 2 ≤ x → x < d → ¬ x ∣ n) →
      (findOddDiv n fuel d = 0 → ∀ x, 2 ≤ x → x * x * x ≤ n → ¬ x ∣ n) ∧
      (∀ q, findOddDiv n fuel d = q → 3 ≤ q → q.Prime ∧ q ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ _ _
    simp only [findOddDiv]
    exact ⟨fun h => by omega, fun q hq h3 => by omega⟩
  | succ fuel ih =>
    intro d hd3 hdodd hnone
    simp only [findOddDiv]
    split_ifs with hlt hdiv
    · refine ⟨fun _ x hx2 hx3 => ?_, fun q hq h3 => by omega⟩
      have hxd : x < d := by
        by_contra! hge
        have h1 : d * d * d ≤ x * x * x :=
          Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
        omega
      exact hnone x hx2 hxd
    · refine ⟨fun h => by omega, fun q hq _ => ?_⟩
      subst hq
      have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdiv
      have hd_pr : d.Prime := by
        rw [Nat.prime_def_lt]
        refine ⟨by omega, fun m hmlt hmd => ?_⟩
        by_contra hm1
        have hm2 : 2 ≤ m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp at hmd; omega
          · omega
        exact hnone m hm2 hmlt (dvd_trans hmd hdn)
      exact ⟨hd_pr, hdn⟩
    · refine ih (d + 2) (by omega) (by omega) ?_
      intro x hx2 hxlt hxn
      by_cases h1 : x < d
      · exact hnone x hx2 h1 hxn
      · by_cases h2 : x = d
        · subst h2; exact hdiv (Nat.mod_eq_zero_of_dvd hxn)
        · have hxeven : 2 ∣ x := by
            have : x = d + 1 := by omega
            omega
          exact hn2 (Nat.mod_eq_zero_of_dvd (dvd_trans hxeven hxn))

private def stripPrime (d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, rem, dpow, sig =>
    if rem % d = 0 then stripPrime d fuel (rem / d) (dpow * d) (sig + dpow * d)
    else sig

private lemma stripPrime_sound {d n : ℕ} (hd : d.Prime) :
    ∀ (fuel rem j : ℕ), 0 < rem → n = rem * d ^ j →
      ∀ sig, stripPrime d fuel rem (d ^ j) (sigma 1 (d ^ j)) = sig → 0 < sig →
        sig ∣ sigma 1 n := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ sig hs hpos; simp [stripPrime] at hs; omega
  | succ fuel ih =>
    intro rem j hrem hn sig hs hpos
    simp only [stripPrime] at hs
    split_ifs at hs with hdiv
    · have hd_dvd : d ∣ rem := Nat.dvd_of_mod_eq_zero hdiv
      have hrem' : rem = d * (rem / d) := (Nat.mul_div_cancel' hd_dvd).symm
      have hpos' : 0 < rem / d := Nat.div_pos (Nat.le_of_dvd hrem hd_dvd) hd.pos
      have hn' : n = (rem / d) * d ^ (j + 1) := by
        calc n = rem * d ^ j := hn
          _ = (d * (rem / d)) * d ^ j := by rw [← hrem']
          _ = (rem / d) * d ^ (j + 1) := by rw [pow_succ]; ring
      have hpow' : d ^ j * d = d ^ (j + 1) := (pow_succ d j).symm
      have hsig' : sigma 1 (d ^ j) + d ^ (j + 1) = sigma 1 (d ^ (j + 1)) := by
        rw [sigma_one_apply_prime_pow hd, sigma_one_apply_prime_pow hd,
            Finset.sum_range_succ (fun x => d ^ x) (j + 1)]
      rw [hpow', hsig'] at hs
      exact ih (rem / d) (j + 1) hpos' hn' sig hs hpos
    · subst hs
      have hcop : rem.Coprime d := (hd.coprime_iff_not_dvd.mpr fun h => hdiv (Nat.mod_eq_zero_of_dvd h)).symm
      rw [hn, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right j)]
      exact dvd_mul_left _ _

private def binSqrt (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then binSqrt n fuel mid hi
      else binSqrt n fuel lo mid

private def candBad (b s E k pmin r0 : ℕ) : Bool :=
  if r0 % 2 == 0 || r0 % 3 == 0 || r0 % 5 == 0 || r0 % 11 == 0 then true
  else if Nat.gcd r0 b != 1 then true
  else if k == 2 then
    let d := findOddDiv r0 1300 3
    let T := (2 * b * r0 + E) / s
    if d == 1 then false
    else if d == 0 then
      if T ≤ r0 + 1 then true
      else
        let S := T - r0 - 1
        if S * S ≤ 4 * r0 then true
        else
          let D := S * S - 4 * r0
          let w := binSqrt D 64 0 S
          decide (w * w < D ∧ D < (w + 1) * (w + 1))
    else if d < pmin then true
    else
      let sig := stripPrime d 40 r0 1 1
      decide (0 < sig ∧ T % sig ≠ 0)
  else false

private lemma candBad_sound {b s E k pmin : ℕ} {L : List ℕ} {a : ℕ → ℕ}
    (hs0 : 0 < s) (hcop_br : b.Coprime (prodPow L a))
    (hsig_r : sigma 1 (prodPow L a) = prodSig L a)
    (hEq : s * prodSig L a = 2 * b * prodPow L a + E)
    (hlen : L.length = k) (hpair : L.Pairwise (· < ·))
    (hpr : ∀ p ∈ L, p.Prime)
    (hno : ∀ p ∈ L, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 11)
    (ha : ∀ p ∈ L, 1 ≤ a p)
    (hpmin : ∀ p ∈ L, pmin ≤ p)
    (hbad : candBad b s E k pmin (prodPow L a) = true) : False := by
  set r0 := prodPow L a
  have hr0_pos : 0 < r0 := prodPow_pos L a hpr
  have hndvd_small : ∀ q, q.Prime → (∀ p ∈ L, p ≠ q) → r0 % q ≠ 0 := by
    intro q hq hneq hmod
    have hqL := prime_dvd_prodPow hq hpr (Nat.dvd_of_mod_eq_zero hmod)
    exact hneq q hqL rfl
  have h2 : r0 % 2 ≠ 0 := hndvd_small 2 (by decide) (fun p hp => (hno p hp).1)
  have h3 : r0 % 3 ≠ 0 := hndvd_small 3 (by decide) (fun p hp => (hno p hp).2.1)
  have h5 : r0 % 5 ≠ 0 := hndvd_small 5 (by decide) (fun p hp => (hno p hp).2.2.1)
  have h11 : r0 % 11 ≠ 0 := hndvd_small 11 (by decide) (fun p hp => (hno p hp).2.2.2)
  have hgcd : Nat.gcd r0 b = 1 := hcop_br.symm.gcd_eq_one
  unfold candBad at hbad
  have hc1 : (r0 % 2 == 0 || r0 % 3 == 0 || r0 % 5 == 0 || r0 % 11 == 0) = false := by
    rw [beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h5, beq_false_of_ne h11]; rfl
  have hc2 : (Nat.gcd r0 b != 1) = false := by rw [hgcd]; rfl
  simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hbad
  by_cases hk2 : k = 2
  · subst hk2
    simp only [beq_self_eq_true, ↓reduceIte] at hbad
    have hT_eq : (2 * b * r0 + E) / s = prodSig L a := by
      rw [← hEq, Nat.mul_div_cancel_left _ hs0]
    rw [hT_eq] at hbad
    rcases hL : L with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩
    all_goals try (simp [hL] at hlen)
    have hp : p.Prime := hpr p (by simp [hL])
    have hq : q.Prime := hpr q (by simp [hL])
    have hpq : p < q := (List.pairwise_cons.mp (hL ▸ hpair)).1 q (by simp)
    have hap : 1 ≤ a p := ha p (by simp [hL])
    have haq : 1 ≤ a q := ha q (by simp [hL])
    have hfd := findOddDiv_sound r0 h2 1300 3 le_rfl (by decide) (fun x hx2 hx3 hxn => by
      have : x = 2 := by omega
      subst this; exact h2 (Nat.mod_eq_zero_of_dvd hxn))
    set d := findOddDiv r0 1300 3
    by_cases hd1 : d = 1
    · simp [hd1] at hbad
    have hd1b : (d == 1) = false := beq_false_of_ne hd1
    simp only [hd1b, Bool.false_eq_true, ↓reduceIte] at hbad
    by_cases hd0 : d = 0
    · simp only [hd0, beq_self_eq_true, ↓reduceIte] at hbad
      have hno_cube := hfd.1 hd0
      have hr0_eq : r0 = p ^ a p * q ^ a q := by
        dsimp only [r0, prodPow]; rw [hL]; simp
      have hp_dvd_r0 : p ∣ r0 := by
        rw [hr0_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      have hr0_lt : r0 < p * p * p := by
        by_contra! hge
        exact hno_cube p hp.two_le hge hp_dvd_r0
      have hap1 : a p = 1 := by
        by_contra hne
        have h2p : 2 ≤ a p := by omega
        have h1 : p * p * p < p ^ a p * q ^ a q := by
          have hpa : p * p ≤ p ^ a p := by rw [← sq]; exact Nat.pow_le_pow_right hp.pos h2p
          have hqa : p < q ^ a q := lt_of_lt_of_le hpq (Nat.le_self_pow (by omega) q)
          have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
          have hm1 := Nat.mul_lt_mul_of_pos_left hqa hpp
          have hm2 := Nat.mul_le_mul_right (q ^ a q) hpa
          omega
        omega
      have haq1 : a q = 1 := by
        by_contra hne
        have h2q : 2 ≤ a q := by omega
        have h1 : p * p * p < p ^ a p * q ^ a q := by
          have hpa : p ≤ p ^ a p := Nat.le_self_pow (by omega) p
          have hqa : p * p < q ^ a q := by
            have hqq : p * p < q * q := Nat.mul_lt_mul_of_lt_of_lt hpq hpq
            have hq2 : q * q ≤ q ^ a q := by rw [← sq]; exact Nat.pow_le_pow_right hq.pos h2q
            omega
          have hm1 := Nat.mul_lt_mul_of_pos_left hqa hp.pos
          have hm2 := Nat.mul_le_mul_right (q ^ a q) hpa
          nlinarith only [hm1, hm2]
        omega
      have hr0_pq : r0 = p * q := by rw [hr0_eq, hap1, haq1, pow_one, pow_one]
      have hT_pq : prodSig L a = (p + 1) * (q + 1) := by
        dsimp only [prodSig]; rw [hL]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          hap1, haq1, pow_one, sigma_one_prime hp, sigma_one_prime hq]
      rw [hT_pq, hr0_pq] at hbad
      have hT_gt : ¬ (p + 1) * (q + 1) ≤ p * q + 1 := by
        have := hp.pos; have := hq.pos; nlinarith only [hp.pos, hq.pos]
      have hS_eq : (p + 1) * (q + 1) - p * q - 1 = p + q := by
        have : (p + 1) * (q + 1) = p * q + p + q + 1 := by ring
        omega
      have hSS_gt : ¬ (p + q) * (p + q) ≤ 4 * (p * q) := by
        have h1 : (p + q) * (p + q) = 4 * (p * q) + (q - p) * (q - p) := by
          zify [hpq.le]; ring
        have h2 : 0 < (q - p) * (q - p) := Nat.mul_pos (by omega) (by omega)
        omega
      have hD_eq : (p + q) * (p + q) - 4 * (p * q) = (q - p) * (q - p) := by
        have h1 : (p + q) * (p + q) = 4 * (p * q) + (q - p) * (q - p) := by
          zify [hpq.le]; ring
        omega
      simp only [hT_gt, ↓reduceIte, hS_eq, hSS_gt, hD_eq, decide_eq_true_eq] at hbad
      set w := binSqrt ((q - p) * (q - p)) 64 0 (p + q)
      have hw1 : w < q - p := by nlinarith only [hbad.1]
      have hw2 : q - p < w + 1 := by nlinarith only [hbad.2]
      omega
    · have hd0b : (d == 0) = false := beq_false_of_ne hd0
      simp only [hd0b, Bool.false_eq_true, ↓reduceIte] at hbad
      have hd3 : 3 ≤ d := by
        have hd_ne2 : d ≠ 2 := by
          intro h2eq
          have hodd_step : ∀ fuel x, 3 ≤ x → x % 2 = 1 → findOddDiv r0 fuel x ≠ 2 := by
            intro fuel
            induction fuel with
            | zero => intro x _ _; simp [findOddDiv]
            | succ fuel ih =>
              intro x hx3 hxodd
              simp only [findOddDiv]
              split_ifs
              · omega
              · omega
              · exact ih (x + 2) (by omega) (by omega)
          exact hodd_step 1300 3 le_rfl (by decide) h2eq
        omega
      have ⟨hd_pr, hd_dvd⟩ := hfd.2 d rfl hd3
      by_cases hdlt : d < pmin
      · have hdL : d ∈ L := prime_dvd_prodPow hd_pr hpr hd_dvd
        have hge := hpmin d hdL
        omega
      · simp only [hdlt, ↓reduceIte, decide_eq_true_eq] at hbad
        have hsig_dvd := stripPrime_sound (n := r0) hd_pr 40 r0 0 hr0_pos (by simp)
          (stripPrime d 40 r0 1 1) (by simp) hbad.1
        rw [hsig_r] at hsig_dvd
        exact hbad.2 (Nat.mod_eq_zero_of_dvd hsig_dvd)
  · have hk2b : (k == 2) = false := beq_false_of_ne hk2
    simp [hk2b] at hbad

private def scanBitsOnly (g bits : ℕ) : ℕ → Bool
  | 0 => true
  | h + 1 =>
    let e := g * (h + 1)
    (decide (e % 4 ≠ 2) || bits.testBit e) && scanBitsOnly g bits h

private def scanERes (b s g m inv_k lo hi k pmin bits : ℕ) : ℕ → Bool
  | 0 => true
  | h + 1 =>
    let e := g * (h + 1)
    (decide (e % 4 ≠ 2) || bits.testBit e ||
      (let rem := (inv_k * (h + 1)) % m
       if hi < rem then true
       else
         let r_hi := rem + ((hi - rem) / m) * m
         if r_hi < lo then true
         else candBad b s e k pmin r_hi &&
           (decide (r_hi < lo + m) || candBad b s e k pmin (r_hi - m)))) &&
    scanERes b s g m inv_k lo hi k pmin bits h

private def closed (b s lo k pmin : ℕ) (low : Low) : Bool :=
  let g := Nat.gcd (2 * b) s
  if scanBitsOnly g low.bits (36 / g) then true
  else
    let m := s / g
    let hi := (LIMIT - 1) / b
    if hi < lo then true
    else if 1 < m ∧ hi < lo + 2 * m then
      let x := (2 * b) / g
      let inv_k := negInv x m
      if (x * inv_k + 1) % m = 0 then
        scanERes b s g m inv_k lo hi k pmin low.bits (36 / g)
      else false
    else false

private def skipTo : ℕ → ℕ → ℕ → ℕ
  | 0, idx, _ => idx
  | fuel + 1, idx, pmin =>
    if idx < 125 ∧ primeAt idx < pmin then skipTo fuel (idx + 1) pmin else idx

private lemma skipTo_sound (p : ℕ) (hp : p.Prime) (h11 : p ≠ 11) (pmin : ℕ) (hpmin : pmin ≤ p) :
    ∀ fuel idx, primeAt idx ≤ p → idx ≤ skipTo fuel idx pmin ∧ primeAt (skipTo fuel idx pmin) ≤ p := by
  intro fuel
  induction fuel with
  | zero => intro idx h; exact ⟨le_rfl, h⟩
  | succ fuel ih =>
    intro idx hle
    simp only [skipTo]
    split_ifs with hcond
    · have hnext := primeAt_next_of_gt hcond.1 hp h11 (lt_of_lt_of_le hcond.2 hpmin)
      have ⟨h1, h2⟩ := ih (idx + 1) hnext
      exact ⟨by omega, h2⟩
    · exact ⟨le_rfl, hle⟩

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
    else if k == 2 then
      let d := 2 * b - s
      let p_prim := s / d + 1
      let p0 := if idx < 126 then primeAt idx else 0
      if p0 ≤ p_prim then
        let lo := p_prim * p_prim
        if LIMIT ≤ b * lo then true
        else if 2 ≤ p_prim ∧ s * lo ≤ 2 * b * (p_prim - 1) * (p_prim - 1) then true
        else closed b s lo 2 p_prim low
      else if idx + 2 > 126 then false
      else
        let mp := windowProd idx 2
        let da := windowPredProd idx 2
        if LIMIT ≤ b * mp then true
        else if s * mp ≤ 2 * b * da then true
        else closed b s mp 2 p0 low
    else if k < 3 then false
    else
      let d := 2 * b - s
      let p_prim := s / d + 1
      let idx' := skipTo 130 idx p_prim
      if idx' + k > 126 then
        if 2 ≤ p_prim ∧ (LIMIT ≤ b * p_prim ^ k ∨ s * p_prim ^ k ≤ 2 * b * (p_prim - 1) ^ k) then true
        else false
      else
        let mp := windowProd idx' k
        let da := windowPredProd idx' k
        if LIMIT ≤ b * mp then true
        else if s * mp ≤ 2 * b * da then true
        else if closed b s mp k (primeAt idx') low then true
        else
          let p := primeAt idx'
          let mpRem := windowProd (idx' + 1) (k - 1)
          checkExps (verifySmall fuel (k - 1) (idx' + 1)) p mpRem b s low 15 1 p (1 + p) &&
          (if k == 9 || k == 8 then true else verifySmall fuel k (idx' + 1) b s low)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
private theorem verifySmall_ok : verifySmall 95 9 0 3 4 lowInit = true := by decide +kernel

private def LowValid (b : ℕ) (low : Low) : Prop :=
  low.ds.Nodup ∧ (∀ d ∈ low.ds, d ∣ b) ∧
  (∀ x ≤ 36, low.bits.testBit x = true → ∃ T ⊆ low.ds.toFinset, T.sum id = x)

private lemma lowInit_valid : LowValid 3 lowInit := by
  refine ⟨by decide, fun d hd => by simp [lowInit] at hd; rcases hd with rfl | rfl <;> decide, ?_⟩
  intro x hx hb
  have hx' : x ∈ ({0, 1, 3, 4} : Finset ℕ) := by
    have hdec : ∀ y ∈ Finset.range 37, (27 : ℕ).testBit y = true → y ∈ ({0, 1, 3, 4} : Finset ℕ) := by decide
    exact hdec x (Finset.mem_range.mpr (by omega)) hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp [lowInit], by simp⟩
  · exact ⟨{3}, by simp [lowInit], by simp⟩
  · exact ⟨{1, 3}, by simp [lowInit], by simp⟩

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

private lemma closed_sound {b s lo k pmin E : ℕ} {L : List ℕ} {a : ℕ → ℕ} {low : Low}
    (hlo : lo ≤ prodPow L a) (hhi : b * prodPow L a < LIMIT)
    (hb0 : 0 < b) (hs0 : 0 < s)
    (hcop_br : b.Coprime (prodPow L a))
    (hsig_r : sigma 1 (prodPow L a) = prodSig L a)
    (hE36 : E ≤ 36) (hE4 : E % 4 = 2)
    (hEq : s * prodSig L a = 2 * b * prodPow L a + E)
    (hlen : L.length = k) (hpair : L.Pairwise (· < ·))
    (hpr : ∀ p ∈ L, p.Prime)
    (hno : ∀ p ∈ L, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 11)
    (ha : ∀ p ∈ L, 1 ≤ a p)
    (hpmin : ∀ p ∈ L, pmin ≤ p)
    (hclosed : closed b s lo k pmin low = true) :
    low.bits.testBit E = true := by
  set r := prodPow L a
  have hdvd : s ∣ 2 * b * r + E := ⟨prodSig L a, hEq.symm⟩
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
  have hh_le : h ≤ 36 / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm]; omega)
  have hr_hi : r ≤ (LIMIT - 1) / b := (Nat.le_div_iff_mul_le hb0).mpr (by rw [mul_comm]; omega)
  unfold closed at hclosed
  dsimp only at hclosed
  change (if scanBitsOnly g low.bits (36 / g) = true then true else _) = true at hclosed
  by_cases hbits_only : scanBitsOnly g low.bits (36 / g) = true
  · have hget : ∀ N, scanBitsOnly g low.bits N = true →
        ∀ j, 1 ≤ j → j ≤ N → (g * j % 4 ≠ 2) ∨ low.bits.testBit (g * j) = true := by
      intro N
      induction N with
      | zero => intro _ j _ _; omega
      | succ N ih =>
        intro hsc j hj1 hj2
        simp only [scanBitsOnly, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsc
        rcases eq_or_lt_of_le hj2 with rfl | hlt
        · exact hsc.1
        · exact ih hsc.2 j hj1 (by omega)
    have hres := hget (36 / g) hbits_only h hh_pos hh_le
    rw [← hEh] at hres
    rcases hres with h4 | hbit
    · exact absurd hE4 h4
    · exact hbit
  rw [if_neg hbits_only] at hclosed
  set m := s / g
  set hi := (LIMIT - 1) / b
  change (if hi < lo then true else _) = true at hclosed
  have hnot_hilo : ¬ hi < lo := by omega
  rw [if_neg hnot_hilo] at hclosed
  split_ifs at hclosed with hcond hinv
  · set x := (2 * b) / g
    set inv_k := negInv x m
    have hget : ∀ N, scanERes b s g m inv_k lo hi k pmin low.bits N = true →
        ∀ j, 1 ≤ j → j ≤ N →
          (g * j % 4 ≠ 2) ∨ low.bits.testBit (g * j) = true ∨
          (let rem := (inv_k * j) % m
           hi < rem ∨
           (let r_hi := rem + ((hi - rem) / m) * m
            r_hi < lo ∨
            (candBad b s (g * j) k pmin r_hi = true ∧
              (r_hi < lo + m ∨ candBad b s (g * j) k pmin (r_hi - m) = true)))) := by
      intro N
      induction N with
      | zero => intro _ j _ _; omega
      | succ N ih =>
        intro hsc j hj1 hj2
        simp only [scanERes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsc
        rcases eq_or_lt_of_le hj2 with rfl | hlt
        · rcases hsc.1 with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · right; right
            dsimp only at h3 ⊢
            split_ifs at h3 with hc1 hc2
            · exact Or.inl hc1
            · exact Or.inr (Or.inl hc2)
            · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3
              exact Or.inr (Or.inr h3)
        · exact ih hsc.2 j hj1 (by omega)
    have hres := hget (36 / g) hclosed h hh_pos hh_le
    rw [← hEh] at hres
    rcases hres with h4 | hbit | hcand
    · exact absurd hE4 h4
    · exact hbit
    · exfalso
      have hm_pos : 0 < m := by omega
      have hmdvd : m ∣ x * r + h := by
        have h1 : g * m ∣ g * (x * r + h) := by
          have hgm : g * m = s := Nat.mul_div_cancel' hgs
          have hgx : g * x = 2 * b := Nat.mul_div_cancel' hgb
          rw [hgm, mul_add, ← mul_assoc, hgx, ← hEh]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
      have hr_mod : r % m = (inv_k * h) % m := by
        have hk1 : m ∣ x * inv_k + 1 := Nat.dvd_of_mod_eq_zero hinv
        have hsum : m ∣ inv_k * (x * r + h) := dvd_mul_of_dvd_right hmdvd inv_k
        have heq : inv_k * (x * r + h) + r = (x * inv_k + 1) * r + inv_k * h := by ring
        have hd1 : m ∣ (x * inv_k + 1) * r := dvd_mul_of_dvd_left hk1 r
        have hmod1 : (inv_k * (x * r + h) + r) % m = r % m := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hsum, zero_add, Nat.mod_mod]
        have hmod2 : ((x * inv_k + 1) * r + inv_k * h) % m = (inv_k * h) % m := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd1, zero_add, Nat.mod_mod]
        rw [← hmod1, heq, hmod2]
      set rem := (inv_k * h) % m
      set r_hi := rem + ((hi - rem) / m) * m
      have hrem_le_r : rem ≤ r := by rw [← hr_mod]; exact Nat.mod_le r m
      have hdiv_r : r = m * (r / m) + rem := by rw [← hr_mod]; exact (Nat.div_add_mod r m).symm
      have hq_le : r / m ≤ (hi - rem) / m :=
        (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; omega)
      have hr_le_rhi : r ≤ r_hi := by
        have h1 : m * (r / m) ≤ (hi - rem) / m * m := by
          rw [mul_comm ((hi - rem) / m) m]
          exact Nat.mul_le_mul_left m hq_le
        dsimp only [r_hi]; omega
      have hrhi_le_hi : r_hi ≤ hi := by
        have h1 : (hi - rem) / m * m ≤ hi - rem := Nat.div_mul_le_self (hi - rem) m
        dsimp only [r_hi]; omega
      rcases hcand with hhi_lt | hrhi_lt | ⟨hbad_hi, hbad_lo⟩
      · omega
      · omega
      · have hq_diff : (hi - rem) / m - r / m < 2 := by
          by_contra! hge2
          have h1 : 2 * m ≤ ((hi - rem) / m - r / m) * m :=
            Nat.mul_le_mul_right m hge2
          have h2 : ((hi - rem) / m - r / m) * m + (r / m) * m = (hi - rem) / m * m := by
            rw [← add_mul, Nat.sub_add_cancel hq_le]
          have h3 : r_hi = rem + (hi - rem) / m * m := rfl
          have h4 : r = rem + (r / m) * m := by linarith only [hdiv_r]
          omega
        change candBad b s E k pmin r_hi = true at hbad_hi
        change r_hi < lo + m ∨ candBad b s E k pmin (r_hi - m) = true at hbad_lo
        rcases eq_or_ne (r / m) ((hi - rem) / m) with hqeq | hqne
        · have hr_eq : r = r_hi := by dsimp only [r_hi]; rw [← hqeq]; linarith only [hdiv_r]
          rw [← hr_eq] at hbad_hi
          exact candBad_sound hs0 hcop_br hsig_r hEq hlen hpair hpr hno ha hpmin hbad_hi
        · have hq1 : (hi - rem) / m = r / m + 1 := by omega
          have hr_eq : r_hi = r + m := by
            dsimp only [r_hi]; rw [hq1, add_mul, one_mul]; linarith only [hdiv_r]
          rcases hbad_lo with hltm | hbad_sub
          · omega
          · have hsub_eq : r_hi - m = r := by omega
            rw [hsub_eq] at hbad_sub
            exact candBad_sound hs0 hcop_br hsig_r hEq hlen hpair hpr hno ha hpmin hbad_sub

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
      L.length = k → 2 ≤ k → k ≤ 9 →
      L.Pairwise (· < ·) →
      (∀ p ∈ L, p.Prime ∧ b.Coprime p) →
      (∀ p ∈ L, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 11) →
      (∀ p ∈ L, 1 ≤ a p) →
      (∀ p, L.head? = some p → primeAt idx ≤ p) →
      (k = 9 → L.head? = some 7 ∧ L.tail.head? = some 13) →
      (k = 8 → L.head? = some 13 ∧ 1 ≤ idx) →
      0 < b → LowValid b low →
      b * prodPow L a < LIMIT →
      (b * prodPow L a).Abundant →
      (∀ d ∈ (b * prodPow L a).properDivisors, d.Deficient) →
      sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a) ≤ 36 →
      (sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a)) % 4 = 2 →
      (b * prodPow L a).Pseudoperfect := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [verifySmall] at h
  | succ fuel ih =>
    intro k idx b L a low hck hlen hk hk9le hpair hpr hno ha hhead hk9 hk8 hb hlow hlim hab hprim hE36 hE4
    set r := prodPow L a
    set n := b * r
    have hcop_br : b.Coprime r := by
      dsimp only [r, prodPow]
      clear ih hck hlen hk hk9le hpair hno ha hhead hk9 hk8 hlow hlim hab hprim hE36 hE4
      induction L with
      | nil => simp
      | cons p L' ihL =>
        rw [List.map_cons, List.prod_cons]
        exact ((hpr p (by simp)).2.pow_right (a p)).mul_right
          (ihL (fun q hq => hpr q (by simp [hq])))
    have hsig_r : sigma 1 r = prodSig L a := by
      dsimp only [r, prodPow, prodSig]
      clear ih hck hlen hk hk9le hno hhead hk9 hk8 hlow hlim hab hprim hE36 hE4 hcop_br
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
    have hab_n : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab
    have hs_pos : 0 < sigma 1 b := by have := sigma_eq_properSum_add_self b; omega
    set E := sigma 1 n - 2 * n
    have hE_eq : sigma 1 n = 2 * n + E := (Nat.add_sub_cancel' hab_n.le).symm
    have hEq_s : sigma 1 b * prodSig L a = 2 * b * r + E := by
      dsimp only [n] at hE_eq; rw [← hsig_n]; linarith only [hE_eq]
    have hpseudo_of_bit : low.bits.testBit E = true → n.Pseudoperfect := fun hbit => by
      obtain ⟨T, hT, hsum⟩ := hlow.2.2 E hE36 hbit
      have hsub : T ⊆ n.properDivisors := by
        intro d hd
        have hd_b : d ∣ b := hlow.2.1 d (List.mem_toFinset.mp (hT hd))
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd_b r,
          lt_of_le_of_lt (Nat.le_of_dvd hb hd_b) (lt_mul_of_one_lt_right hb hr_gt1)⟩
      exact pseudoOfExcess (Nat.mul_pos hb (by omega)) hsub hsum hE_eq
    -- Primitivity bound: for every p ∈ L, p_prim ≤ p
    set d_def := 2 * b - sigma 1 b
    set p_prim := sigma 1 b / d_def + 1
    have hd_pos : 0 < d_def := by omega
    have hds : d_def + sigma 1 b = 2 * b := Nat.sub_add_cancel hdef_b.le
    have hall_prim : ∀ p ∈ L, p_prim ≤ p := by
      intro p hpL
      have ⟨hp_pr, hp_cop⟩ := hpr p hpL
      have hp_dvd_r : p ∣ r := by
        have hex : ∀ (xs : List ℕ), p ∈ xs → (∀ x ∈ xs, 1 ≤ a x) → p ∣ prodPow xs a := by
          intro xs
          induction xs with
          | nil => intro hm; simp at hm
          | cons x xs ihx =>
            intro hm hax
            dsimp only [prodPow]; rw [List.map_cons, List.prod_cons]
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact dvd_mul_of_dvd_left (dvd_pow_self p (by have := hax p (by simp); omega)) _
            · exact dvd_mul_of_dvd_right (ihx hm' fun y hy => hax y (by simp [hy])) _
        exact hex L hpL ha
      have hp_lt_r : p < r := by
        -- Since L.length ≥ 2, there is another prime q ∈ L with q ≠ p, so p * q ∣ r
        have hex_q : ∃ q ∈ L, q ≠ p := by
          cases L with
          | nil => simp at hlen; omega
          | cons x xs =>
            cases xs with
            | nil => simp at hlen; omega
            | cons y ys =>
              by_cases hxp : x = p
              · refine ⟨y, by simp, fun hyp => ?_⟩
                have hlt := (List.pairwise_cons.mp hpair).1 y (by simp)
                omega
              · exact ⟨x, by simp, hxp⟩
        obtain ⟨q, hqL, hqne⟩ := hex_q
        have hq_pr := (hpr q hqL).1
        have hq_dvd_r : q ∣ r := by
          have hex : ∀ (xs : List ℕ), q ∈ xs → (∀ x ∈ xs, 1 ≤ a x) → q ∣ prodPow xs a := by
            intro xs
            induction xs with
            | nil => intro hm; simp at hm
            | cons x xs ihx =>
              intro hm hax
              dsimp only [prodPow]; rw [List.map_cons, List.prod_cons]
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact dvd_mul_of_dvd_left (dvd_pow_self q (by have := hax q (by simp); omega)) _
              · exact dvd_mul_of_dvd_right (ihx hm' fun y hy => hax y (by simp [hy])) _
          exact hex L hqL ha
        have hpq_dvd : p * q ∣ r :=
          ((Nat.coprime_primes hp_pr hq_pr).mpr (Ne.symm hqne)).mul_dvd_of_dvd_of_dvd hp_dvd_r hq_dvd_r
        have hle := Nat.le_of_dvd (prodPow_pos L a fun x hx => (hpr x hx).1) hpq_dvd
        have hq2 := hq_pr.two_le
        have hp_pos := hp_pr.pos
        nlinarith only [hle, hq2, hp_pos]
      have hbp_prop : b * p ∈ n.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left b hp_dvd_r,
          Nat.mul_lt_mul_of_pos_left hp_lt_r hb⟩
      have hbp_def := deficient_sigma (Nat.mul_pos hb hp_pr.pos).ne' (hprim (b * p) hbp_prop)
      rw [isMultiplicative_sigma.map_mul_of_coprime hp_cop, sigma_one_prime hp_pr] at hbp_def
      have hmul : sigma 1 b < d_def * p := by
        have h2 : d_def * p + sigma 1 b * p = 2 * b * p := by rw [← add_mul, hds]
        nlinarith only [hbp_def, h2]
      have hdiv_lt : sigma 1 b / d_def < p :=
        (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm]; exact hmul)
      omega
    have hall_ge_of_head : ∀ idx0, (∀ p, L.head? = some p → primeAt idx0 ≤ p) →
        ∀ p ∈ L, primeAt idx0 ≤ p := by
      intro idx0 hh0 p hpL
      cases hLe : L with
      | nil => simp [hLe] at hpL
      | cons x xs =>
        have hx0 := hh0 x (by simp [hLe])
        rcases List.mem_cons.mp (hLe ▸ hpL) with rfl | hmem
        · exact hx0
        · have hlt := (List.pairwise_cons.mp (hLe ▸ hpair)).1 p hmem
          omega
    simp only [verifySmall, hnot_def, ↓reduceIte] at hck
    by_cases hk2 : k = 2
    · subst hk2
      simp only [beq_self_eq_true, ↓reduceIte] at hck
      set p0 := if idx < 126 then primeAt idx else 0
      change (if p0 ≤ p_prim then
        if LIMIT ≤ b * (p_prim * p_prim) then true
        else if 2 ≤ p_prim ∧ sigma 1 b * (p_prim * p_prim) ≤ 2 * b * (p_prim - 1) * (p_prim - 1) then true
        else closed b (sigma 1 b) (p_prim * p_prim) 2 p_prim low
      else if idx + 2 > 126 then false
      else if LIMIT ≤ b * windowProd idx 2 then true
      else if sigma 1 b * windowProd idx 2 ≤ 2 * b * windowPredProd idx 2 then true
      else closed b (sigma 1 b) (windowProd idx 2) 2 p0 low) = true at hck
      by_cases hpp : p0 ≤ p_prim
      · rw [if_pos hpp] at hck
        have hlo_p : p_prim * p_prim ≤ r := by
          rcases hL2 : L with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
          all_goals try (simp [hL2] at hlen)
          have hx := hall_prim x (by simp [hL2])
          have hy := hall_prim y (by simp [hL2])
          have hax := ha x (by simp [hL2])
          have hay := ha y (by simp [hL2])
          have h1 : p_prim ≤ x ^ a x := hx.trans (Nat.le_self_pow (by omega) x)
          have h2 : p_prim ≤ y ^ a y := hy.trans (Nat.le_self_pow (by omega) y)
          dsimp only [r, prodPow]; rw [hL2]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          exact Nat.mul_le_mul h1 h2
        by_cases hlim2 : LIMIT ≤ b * (p_prim * p_prim)
        · exfalso
          have := Nat.mul_le_mul_left b hlo_p
          dsimp only [n] at hlim; omega
        rw [if_neg hlim2] at hck
        by_cases hab2 : 2 ≤ p_prim ∧ sigma 1 b * (p_prim * p_prim) ≤ 2 * b * (p_prim - 1) * (p_prim - 1)
        · exfalso
          have ⟨_, hconst2⟩ := list_ge_const L a p_prim hab2.1 (fun p hp => (hpr p hp).1) ha hall_prim
          have hc2 := hconst2 hLne
          rw [hlen, sq, sq] at hc2
          have h1 : sigma 1 n * ((p_prim - 1) * (p_prim - 1)) < sigma 1 b * (p_prim * p_prim) * r := by
            rw [hsig_n]
            have hm := Nat.mul_lt_mul_of_pos_left hc2 hs_pos
            linarith only [hm]
          have h2 : sigma 1 b * (p_prim * p_prim) * r ≤ 2 * n * ((p_prim - 1) * (p_prim - 1)) := by
            have hm := Nat.mul_le_mul_right r hab2.2
            dsimp only [n]; linarith only [hm]
          have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
          omega
        rw [if_neg hab2] at hck
        exact hpseudo_of_bit (closed_sound hlo_p hlim hb hs_pos hcop_br hsig_r hE36 hE4 hEq_s
          hlen hpair (fun p hp => (hpr p hp).1) hno ha hall_prim hck)
      · rw [if_neg hpp] at hck
        by_cases hidx2 : idx + 2 > 126
        · rw [if_pos hidx2] at hck; simp at hck
        rw [if_neg hidx2] at hck
        have hidx126 : idx < 126 := by omega
        have hp0_eq : p0 = primeAt idx := if_pos hidx126
        have ⟨hwin1, hwin2⟩ := list_ge_window L a idx hpair (fun p hp => (hpr p hp).1)
          (fun p hp => (hno p hp).2.2.2) ha (by omega) hhead
        have hwin2' := hwin2 hLne
        rw [hlen] at hwin1 hwin2'
        by_cases hbr1 : LIMIT ≤ b * windowProd idx 2
        · exfalso
          have := Nat.mul_le_mul_left b hwin1
          dsimp only [n, r] at hlim; omega
        rw [if_neg hbr1] at hck
        by_cases hbr2 : sigma 1 b * windowProd idx 2 ≤ 2 * b * windowPredProd idx 2
        · exfalso
          have h1 : sigma 1 n * windowPredProd idx 2 < sigma 1 b * windowProd idx 2 * r := by
            rw [hsig_n]
            have hm := Nat.mul_lt_mul_of_pos_left hwin2' hs_pos
            linarith only [hm]
          have h2 : sigma 1 b * windowProd idx 2 * r ≤ 2 * n * windowPredProd idx 2 := by
            have hm := Nat.mul_le_mul_right r hbr2
            dsimp only [n]; linarith only [hm]
          have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
          omega
        rw [if_neg hbr2] at hck
        have hall_p0 : ∀ p ∈ L, p0 ≤ p := by rw [hp0_eq]; exact hall_ge_of_head idx hhead
        exact hpseudo_of_bit (closed_sound hwin1 hlim hb hs_pos hcop_br hsig_r hE36 hE4 hEq_s
          hlen hpair (fun p hp => (hpr p hp).1) hno ha hall_p0 hck)
    · have hk2b : (k == 2) = false := beq_false_of_ne hk2
      have hk3 : ¬ k < 3 := by omega
      simp only [hk2b, Bool.false_eq_true, hk3, ↓reduceIte] at hck
      set idx' := skipTo 130 idx p_prim
      have hidx_le : idx ≤ idx' ∧ (∀ p, L.head? = some p → primeAt idx' ≤ p) := by
        cases hLe : L with
        | nil => exact absurd hLe hLne
        | cons x xs =>
          have hx_pr := (hpr x (by simp [hLe])).1
          have hx11 := (hno x (by simp [hLe])).2.2.2
          have hx_prim := hall_prim x (by simp [hLe])
          have hx_idx := hhead x (by simp [hLe])
          have ⟨h1, h2⟩ := skipTo_sound x hx_pr hx11 p_prim hx_prim 130 idx hx_idx
          refine ⟨h1, fun p hp => ?_⟩
          simp only [List.head?_cons, Option.some.injEq] at hp
          subst hp; exact h2
      by_cases hidx' : idx' + k > 126
      · simp only [hidx', ↓reduceIte] at hck
        change (if 2 ≤ p_prim ∧ (LIMIT ≤ b * p_prim ^ k ∨ sigma 1 b * p_prim ^ k ≤ 2 * b * (p_prim - 1) ^ k) then true else false) = true at hck
        split_ifs at hck with hfb
        · exfalso
          have ⟨hc1, hc2⟩ := list_ge_const L a p_prim hfb.1 (fun p hp => (hpr p hp).1) ha hall_prim
          have hc2' := hc2 hLne
          rw [hlen] at hc1 hc2'
          rcases hfb.2 with hsz | habp
          · have := Nat.mul_le_mul_left b hc1
            dsimp only [n, r] at hlim; omega
          · have h1 : sigma 1 n * (p_prim - 1) ^ k < sigma 1 b * p_prim ^ k * r := by
              rw [hsig_n]
              have hm := Nat.mul_lt_mul_of_pos_left hc2' hs_pos
              linarith only [hm]
            have h2 : sigma 1 b * p_prim ^ k * r ≤ 2 * n * (p_prim - 1) ^ k := by
              have hm := Nat.mul_le_mul_right r habp
              dsimp only [n]; linarith only [hm]
            have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
            omega
      simp only [hidx', ↓reduceIte] at hck
      have ⟨hwin1, hwin2⟩ := list_ge_window L a idx' hpair (fun p hp => (hpr p hp).1)
        (fun p hp => (hno p hp).2.2.2) ha (by omega) hidx_le.2
      have hwin2' := hwin2 hLne
      rw [hlen] at hwin1 hwin2'
      by_cases hbr1 : LIMIT ≤ b * windowProd idx' k
      · exfalso
        have := Nat.mul_le_mul_left b hwin1
        dsimp only [n, r] at hlim; omega
      simp only [hbr1, ↓reduceIte] at hck
      by_cases hbr2 : sigma 1 b * windowProd idx' k ≤ 2 * b * windowPredProd idx' k
      · exfalso
        have h1 : sigma 1 n * windowPredProd idx' k < sigma 1 b * windowProd idx' k * r := by
          rw [hsig_n]
          have hm := Nat.mul_lt_mul_of_pos_left hwin2' hs_pos
          linarith only [hm]
        have h2 : sigma 1 b * windowProd idx' k * r ≤ 2 * n * windowPredProd idx' k := by
          have hm := Nat.mul_le_mul_right r hbr2
          dsimp only [n]; linarith only [hm]
        have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
        omega
      simp only [hbr2, ↓reduceIte] at hck
      by_cases hcl : closed b (sigma 1 b) (windowProd idx' k) k (primeAt idx') low = true
      · exact hpseudo_of_bit (closed_sound hwin1 hlim hb hs_pos hcop_br hsig_r hE36 hE4 hEq_s
          hlen hpair (fun p hp => (hpr p hp).1) hno ha (hall_ge_of_head idx' hidx_le.2) hcl)
      simp only [hcl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
      cases L with
      | nil => exact absurd rfl hLne
      | cons p L' =>
        have ⟨hp, hcop_p⟩ := hpr p (by simp)
        have hp_no := hno p (by simp)
        have hap := ha p (by simp)
        have hp_ge := hidx_le.2 p rfl
        have hidx125 : idx' < 125 := by omega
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
          have hL'_no : ∀ q ∈ L', q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 11 := fun q hq => hno q (by simp [hq])
          have hL'_a : ∀ q ∈ L', 1 ≤ a q := fun q hq => ha q (by simp [hq])
          have hL'_head : ∀ q, L'.head? = some q → primeAt (idx' + 1) ≤ q := by
            intro q hq
            have hq_mem := List.mem_of_head? hq
            have hpq := (List.pairwise_cons.mp hpair).1 q hq_mem
            exact primeAt_next_of_gt hidx125 (hpr q (by simp [hq_mem])).1
              (hL'_no q hq_mem).2.2.2 (hpeq ▸ hpq)
          have hwin' := (list_ge_window L' a (idx' + 1) hL'_pair
            (fun q hq => (hpr q (by simp [hq])).1) (fun q hq => (hL'_no q hq).2.2.2)
            hL'_a (by omega) hL'_head).1
          rw [hL'_len] at hwin'
          have hsz : b * p ^ a p * windowProd (idx' + 1) (k - 1) < LIMIT := by
            have h1 : b * p ^ a p * windowProd (idx' + 1) (k - 1) ≤
                b * (p ^ a p * prodPow L' a) := by
              calc b * p ^ a p * windowProd (idx' + 1) (k - 1)
                  ≤ b * p ^ a p * prodPow L' a := Nat.mul_le_mul_left _ hwin'
                _ = b * (p ^ a p * prodPow L' a) := by ring
            have h2 : b * (p ^ a p * prodPow L' a) = n := by
              dsimp only [n, r, prodPow]; rw [List.map_cons, List.prod_cons]
            omega
          have hce : checkExps (verifySmall fuel (k - 1) (idx' + 1)) p
              (windowProd (idx' + 1) (k - 1)) b (sigma 1 b) low 15 1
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
          have hres := ih (k - 1) (idx' + 1) (b * p ^ a p) L' a (lowExtend p (a p) low) hv
            hL'_len (by omega) (by omega) hL'_pair hL'_pr hL'_no hL'_a hL'_head
            (fun h => by omega)
            (fun h => ⟨(hk9 (by omega)).2, by omega⟩)
            (Nat.mul_pos hb (pow_pos hp.pos _)) (lowExtend_valid hp hcop_p hlow)
            (by rw [heq_n]; exact hlim) (by rw [heq_n]; exact hab)
            (by rw [heq_n]; exact hprim) (by rw [heq_n]; exact hE36) (by rw [heq_n]; exact hE4)
          rwa [heq_n] at hres
        · by_cases hk9' : k = 9
          · exfalso
            have h7 := (hk9 hk9').1
            simp only [List.head?_cons, Option.some.injEq] at h7
            have hge7 := primeAt_ge_seven idx' (Finset.mem_range.mpr (by omega))
            omega
          · by_cases hk8' : k = 8
            · exfalso
              have ⟨h13, hidx1⟩ := hk8 hk8'
              simp only [List.head?_cons, Option.some.injEq] at h13
              have hge13 := primeAt_ge_13 idx' (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              omega
            · have hk98b : (k == 9 || k == 8) = false := by
                rw [beq_false_of_ne hk9', beq_false_of_ne hk8']; rfl
              have hck2 := hck.2
              simp only [hk98b, Bool.false_eq_true, ↓reduceIte] at hck2
              have hp_next := primeAt_next_of_gt hidx125 hp hp_no.2.2.2 hpgt
              have hhead' : ∀ q, (p :: L').head? = some q → primeAt (idx' + 1) ≤ q := by
                intro q hq
                simp only [List.head?_cons, Option.some.injEq] at hq
                subst hq
                exact hp_next
              exact ih k (idx' + 1) b (p :: L') a low hck2 hlen hk hk9le hpair hpr hno ha hhead'
                (fun h => absurd h hk9') (fun h => absurd h hk8') hb hlow hlim hab hprim hE36 hE4

/- Section 5: List and prime helpers -/

private lemma pairwise_lt_cons_of_lt_head {a b : ℕ} {xs : List ℕ}
    (hab : a < b) (hxs : (b :: xs).Pairwise (· < ·)) :
    (a :: b :: xs).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_, hxs⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hab
  · exact lt_trans hab ((List.pairwise_cons.mp hxs).1 x hx')

private lemma mul_filter_ne_prod {q : ℕ} :
    ∀ {xs : List ℕ}, xs.Nodup → q ∈ xs → q * (xs.filter (· ≠ q)).prod = xs.prod
  | [], _, hq => by simp at hq
  | x :: xs, hnd, hq => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.filter_cons, List.prod_cons]
    by_cases hxq : x = q
    · subst hxq
      have hfil : xs.filter (· ≠ x) = xs :=
        List.filter_eq_self.mpr fun y hy => decide_eq_true (fun h => hnd'.1 (h ▸ hy))
      rw [if_neg (by simp), hfil]
    · have hq' : q ∈ xs := (List.mem_cons.mp hq).resolve_left (Ne.symm hxq)
      have ih := mul_filter_ne_prod hnd'.2 hq'
      simp only [hxq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.prod_cons]
      rw [← mul_assoc, mul_comm q x, mul_assoc, ih]

private lemma prime_ge_7_of_ne {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : 7 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first
    | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h5
    | exact absurd hp (by decide)

private lemma prime_ge_13_of_gt_7 {p : ℕ} (hp : p.Prime)
    (hgt : 7 < p) (h11 : p ≠ 11) : 13 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first
    | exact absurd rfl h11 | exact absurd hp (by decide)

end OMA.Erdos470Card10ThreeSevenThirteen

open Finset ArithmeticFunction OMA.Erdos470Card10ThreeSevenThirteen in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn ho ha hpd h3 hcard h9 h5 h7 h11 h13
  have hn0 : n ≠ 0 := ha.pos.ne'
  have p3 : Nat.Prime 3 := by decide
  obtain ⟨m3, rfl⟩ := h3
  have hm30 : m3 ≠ 0 := fun h => hn0 (by simp [h])
  have hcop3 : Nat.Coprime 3 m3 :=
    p3.coprime_iff_not_dvd.mpr fun h => h9 (by obtain ⟨k, rfl⟩ := h; exact ⟨k, by ring⟩)
  have hsig_3m : sigma 1 (3 * m3) = 4 * sigma 1 m3 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop3, sigma_one_prime p3]
  have hab_n : 2 * (3 * m3) < sigma 1 (3 * m3) := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  have hE4 : (sigma 1 (3 * m3) - 2 * (3 * m3)) % 4 = 2 := by
    obtain ⟨k, hk⟩ := ho
    rw [hsig_3m] at hab_n ⊢
    clear * - hk hab_n
    omega
  -- Prime factors of m3
  have hpf_m3 : m3.primeFactors = (3 * m3).primeFactors.erase 3 := by
    have h1 : (3 * m3).primeFactors = (3 : ℕ).primeFactors ∪ m3.primeFactors :=
      Nat.primeFactors_mul (by decide) hm30
    have h3m : 3 ∉ m3.primeFactors := fun hm =>
      p3.not_dvd_one (hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hm))
    rw [h1, p3.primeFactors, Finset.singleton_union, Finset.erase_insert h3m]
  have hcard_m3 : m3.primeFactors.card = 9 := by
    rw [hpf_m3, Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨p3, dvd_mul_right 3 m3, hn0⟩), hcard]
  have hall_no : ∀ p ∈ m3.primeFactors, 7 ≤ p ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 11 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hdn : p ∣ 3 * m3 := dvd_mul_of_dvd_right hdvd 3
    have hnot2 : p ≠ 2 := by
      rintro rfl; exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hdn)
    have hnot3 : p ≠ 3 := by
      rintro rfl; exact p3.not_dvd_one (hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hnot5 : p ≠ 5 := by rintro rfl; exact h5 hdn
    have hnot11 : p ≠ 11 := by rintro rfl; exact h11 hdn
    exact ⟨prime_ge_7_of_ne hpp hnot2 hnot3 hnot5, hnot2, hnot3, hnot5, hnot11⟩
  have h7_m3 : 7 ∣ m3 := (show Nat.Coprime 7 3 by decide).dvd_of_dvd_mul_left h7
  have h13_m3 : 13 ∣ m3 := (show Nat.Coprime 13 3 by decide).dvd_of_dvd_mul_left h13
  let L : List ℕ := m3.primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_len : L.length = 9 := by rw [Finset.length_sort, hcard_m3]
  have hL_pair : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort m3.primeFactors (· ≤ ·)).and hL_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ m3.primeFactors := fun p => Finset.mem_sort _
  have hL_toFinset : L.toFinset = m3.primeFactors := by ext p; simp [hL_mem]
  have hL_prod : prodPow L m3.factorization = m3 := by
    rw [prodPow, ← List.prod_toFinset _ hL_nodup, hL_toFinset]
    have h1 := Nat.prod_factorization_pow_eq_self hm30
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1
  have hL_sig : prodSig L m3.factorization = sigma 1 m3 := by
    rw [prodSig, ← List.prod_toFinset _ hL_nodup, hL_toFinset]
    have h1 : sigma 1 m3 = m3.factorization.prod fun p k => sigma 1 (p ^ k) :=
      isMultiplicative_sigma.multiplicative_factorization _ hm30
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1.symm
  have hL_pr : ∀ p ∈ L, p.Prime ∧ Nat.Coprime 3 p := fun p hp => by
    have hp' := (hL_mem p).mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hge := (hall_no p hp').1
    exact ⟨hpp, (Nat.coprime_primes p3 hpp).mpr (by omega)⟩
  have hL_no : ∀ p ∈ L, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 11 := fun p hp => (hall_no p ((hL_mem p).mp hp)).2
  have hL_a : ∀ p ∈ L, 1 ≤ m3.factorization p := fun p hp => by
    have hp' := (hL_mem p).mp hp
    exact (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hm30
      (Nat.dvd_of_mem_primeFactors hp')
  have hL_head7_13 : L.head? = some 7 ∧ L.tail.head? = some 13 := by
    cases hL : L with
    | nil => simp [hL] at hL_len
    | cons x xs =>
      have hx7 : 7 ≤ x := (hall_no x ((hL_mem x).mp (by simp [hL]))).1
      have h7in : 7 ∈ x :: xs := hL ▸ (hL_mem 7).mpr
        (Nat.mem_primeFactors.mpr ⟨by decide, h7_m3, hm30⟩)
      have hx_eq : x = 7 := by
        rcases List.mem_cons.mp h7in with rfl | hmem
        · rfl
        · exfalso
          have hlt : x < 7 := (List.pairwise_cons.mp (hL ▸ hL_pair)).1 7 hmem
          omega
      subst hx_eq
      refine ⟨rfl, ?_⟩
      cases hxs : xs with
      | nil => simp [hL, hxs] at hL_len
      | cons y ys =>
        have hpair' := List.pairwise_cons.mp (hxs ▸ (hL ▸ hL_pair))
        have h7y : 7 < y := hpair'.1 y (by simp)
        have hy_pr := (hL_pr y (by simp [hL, hxs])).1
        have hy_no := hL_no y (by simp [hL, hxs])
        have hy13 : 13 ≤ y := prime_ge_13_of_gt_7 hy_pr h7y hy_no.2.2.2
        have h13in : 13 ∈ 7 :: y :: ys := hxs ▸ (hL ▸ (hL_mem 13).mpr
          (Nat.mem_primeFactors.mpr ⟨by decide, h13_m3, hm30⟩))
        rcases List.mem_cons.mp h13in with h1 | h2
        · omega
        · rcases List.mem_cons.mp h2 with rfl | hmem
          · rfl
          · exfalso
            have hlt : y < 13 := (List.pairwise_cons.mp hpair'.2).1 13 hmem
            omega
  -- Split on E ≤ 36 vs 37 ≤ E
  by_cases hE36 : sigma 1 (3 * m3) - 2 * (3 * m3) ≤ 36
  · -- Case 1: Small excess
    have hsig3 : sigma 1 3 = 4 := by rw [sigma_one_prime p3]
    have hck := verifySmall_ok
    rw [← hsig3] at hck
    have hres := verifySmall_sound 95 9 0 3 L m3.factorization lowInit hck hL_len (by decide)
      (by decide) hL_pair hL_pr hL_no hL_a
      (fun p hp => by rw [hL_head7_13.1] at hp; simp at hp; subst hp; decide)
      (fun _ => hL_head7_13) (fun h => by omega) (by decide) lowInit_valid
      (by rw [hL_prod]; exact hn)
      (by rw [hL_prod]; exact ha)
      (by rw [hL_prod]; exact hpd)
      (by rw [hL_prod]; exact hE36)
      (by rw [hL_prod]; exact hE4)
    rwa [hL_prod] at hres
  · -- Case 2: Large excess (37 ≤ E)
    have hE37 : 37 ≤ sigma 1 (3 * m3) - 2 * (3 * m3) := by clear * - hE36; omega
    have h3m_lt_2s : 3 * prodPow L m3.factorization < 2 * prodSig L m3.factorization := by
      rw [hL_prod, hL_sig]
      rw [hsig_3m] at hab_n
      clear * - hab_n; omega
    have hpref4 : L.take 4 ∈ valid4List := by
      have h := checkPrefix4_sound 20 0 0 1 1 [] L m3.factorization checkPrefix4_ok (by decide)
        hL_len hL_pair (fun p hp => (hL_pr p hp).1) (fun p hp => (hL_no p hp).2.2.2) hL_a
        (fun p hp => by rw [hL_head7_13.1] at hp; simp at hp; subst hp; decide)
        (fun _ => hL_head7_13) (fun h => by omega) (by decide) (by decide)
        (by simpa using h3m_lt_2s)
      simpa using h
    -- Unpack L = [p1, p2, p3', p4, p5, p6, p7, p8, p9]
    rcases hLeq : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3', _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [hLeq] at hL_len)
    have hget_L := list_get_ge_primeAt L 0 hL_pair (fun p hp => (hL_pr p hp).1)
      (fun p hp => (hL_no p hp).2.2.2) (by rw [hLeq]; simp)
      (fun p hp => by rw [hL_head7_13.1] at hp; simp at hp; subst hp; decide)
    have hv4 : [p1, p2, p3', p4] ∈ valid4List := by simpa [hLeq] using hpref4
    have hL_pair' : [p1, p2, p3', p4, p5, p6, p7, p8, p9].Pairwise (· < ·) := hLeq ▸ hL_pair
    have hp_mem : ∀ q ∈ [p1, p2, p3', p4, p5, p6, p7, p8, p9],
        q.Prime ∧ Nat.Coprime 3 q ∧ 1 ≤ m3.factorization q := fun q hq => by
      have hqL : q ∈ L := hLeq ▸ hq
      exact ⟨(hL_pr q hqL).1, (hL_pr q hqL).2, hL_a q hqL⟩
    have hlt_all : p1 < p2 ∧ p2 < p3' ∧ p3' < p4 ∧ p4 < p5 ∧
        p5 < p6 ∧ p6 < p7 ∧ p7 < p8 ∧ p8 < p9 := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hL_pair'
      exact ⟨hL_pair'.1.1, hL_pair'.2.1.1, hL_pair'.2.2.1.1, hL_pair'.2.2.2.1.1,
        hL_pair'.2.2.2.2.1.1, hL_pair'.2.2.2.2.2.1.1, hL_pair'.2.2.2.2.2.2.1.1,
        hL_pair'.2.2.2.2.2.2.2.1⟩
    have hg0 : 7 ≤ p1 := by have := hget_L 0 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg1 : 13 ≤ p2 := by have := hget_L 1 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg2 : 17 ≤ p3' := by have := hget_L 2 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg3 : 19 ≤ p4 := by have := hget_L 3 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg4 : 23 ≤ p5 := by have := hget_L 4 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg5 : 29 ≤ p6 := by have := hget_L 5 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg6 : 31 ≤ p7 := by have := hget_L 6 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg7 : 37 ≤ p8 := by have := hget_L 7 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hp5_pr := (hp_mem p5 (by simp)).1
    have hp6_pr := (hp_mem p6 (by simp)).1
    have hp7_pr := (hp_mem p7 (by simp)).1
    have hp8_pr := (hp_mem p8 (by simp)).1
    have hp9_pr := (hp_mem p9 (by simp)).1
    -- Base b0 = 3 * p1 * p2 * p3' * p4
    let v4 : List ℕ := [p1, p2, p3', p4]
    let b0list : List ℕ := 3 :: v4
    have hv4_pair : v4.Pairwise (· < ·) := by
      have htake4 : L.take 4 = v4 := by simp [hLeq, v4]
      rw [← htake4]
      exact hL_pair.take
    have hv4_nd : v4.Nodup := hv4_pair.imp Nat.ne_of_lt
    have hb0_nd : b0list.Nodup :=
      (pairwise_lt_cons_of_lt_head (by clear * - hg0; omega) hv4_pair).imp Nat.ne_of_lt
    have hb0_pr : ∀ q ∈ b0list, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact p3
      · exact (hp_mem q (List.mem_append_left [p5, p6, p7, p8, p9] hq')).1
    have hb0_ck : checkBase b0list = true := by
      have hall := List.all_eq_true.mp bases_ok
      exact hall b0list (List.mem_map.mpr ⟨v4, hv4, rfl⟩)
    obtain ⟨hb0_cov, hb0_big, hb0_rat⟩ := checkBase_sound b0list hb0_nd hb0_pr hb0_ck
    set b0 := b0list.prod
    have hb0_eq : b0 = 3 * p1 * p2 * p3' * p4 := by
      dsimp only [b0, b0list, v4]; simp only [List.prod_cons, List.prod_nil, mul_one]; ring
    have hb0_ge : 88179 ≤ b0 := by
      rw [hb0_eq]
      have h1 : 3 * 7 * 13 * 17 * 19 ≤ 3 * p1 * p2 * p3' * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hg0)
          hg1) hg2) hg3
      exact (by decide : 88179 ≤ 3 * 7 * 13 * 17 * 19).trans h1
    -- Subproducts of b0 for lift_extra_powers
    have hb0_sub_cov : ∀ q, q.Prime → q ∣ b0 → q ≠ 3 →
        7 ≤ q ∧ q ≤ 43 ∧ ∃ W0 L_W, W0 ∣ b0 ∧ W0.Coprime q ∧ L_W ≤ 200 ∧
          Covers W0.divisors L_W (L_W + q) := by
      intro q hq hqb0 hq3
      have hqv4 : q ∈ v4 := by
        obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq hqb0
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq p3).mp hqr) hq3
        · have hr_pr : r.Prime := (hp_mem r (List.mem_append_left [p5, p6, p7, p8, p9] hr')).1
          rw [(Nat.prime_dvd_prime_iff_eq hq hr_pr).mp hqr]
          exact hr'
      have hq_bds : 7 ≤ q ∧ q ≤ 43 := by
        have h1 := List.all_eq_true.mp valid4_le43 v4 hv4
        exact decide_eq_true_eq.mp (List.all_eq_true.mp h1 q hqv4)
      let wlist := 3 :: v4.filter (· ≠ q)
      have hw_ck : checkSub wlist q = true := by
        have hall := List.all_eq_true.mp subs_ok
        exact hall (wlist, q) (List.mem_flatMap.mpr ⟨v4, hv4, List.mem_map.mpr ⟨q, hqv4, rfl⟩⟩)
      have hw_pos : 0 < wlist.prod := by
        refine List.prod_pos fun r hr => ?_
        simp only [wlist, List.mem_cons, List.mem_filter] at hr
        rcases hr with rfl | ⟨hr4, _⟩
        · decide
        · exact (hb0_pr r (by simp [b0list, hr4])).pos
      obtain ⟨lo, hlo200, hw_cov⟩ := checkSub_sound wlist q hw_ck hw_pos.ne'
      have hw_dvd : wlist.prod ∣ b0 := by
        refine ⟨q, ?_⟩
        have hmul := mul_filter_ne_prod hv4_nd hqv4
        change (3 :: v4).prod = (3 :: v4.filter (· ≠ q)).prod * q
        rw [List.prod_cons (a := 3), List.prod_cons (a := 3), ← hmul]
        ring
      have hw_cop : wlist.prod.Coprime q := by
        have hcop_all : ∀ (xs : List ℕ), (∀ r ∈ xs, r.Prime ∧ r ≠ q) → xs.prod.Coprime q := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons r xs ihx =>
            intro hxs
            rw [List.prod_cons]
            have ⟨hr, hrne⟩ := hxs r (by simp)
            exact ((Nat.coprime_primes hr hq).mpr hrne).mul_left
              (ihx fun y hy => hxs y (by simp [hy]))
        refine hcop_all wlist fun r hr => ?_
        simp only [wlist, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hr
        rcases hr with rfl | ⟨hr4, hrne⟩
        · exact ⟨p3, Ne.symm hq3⟩
        · exact ⟨hb0_pr r (by simp [b0list, hr4]), hrne⟩
      exact ⟨hq_bds.1, hq_bds.2, wlist.prod, lo, hw_dvd, hw_cop, hlo200, hw_cov⟩
    -- Lift b0 -> m4 = 3 * p1^e1 * p2^e2 * p3'^e3 * p4^e4
    let m4 := 3 * (p1 ^ m3.factorization p1 * p2 ^ m3.factorization p2 *
      p3' ^ m3.factorization p3' * p4 ^ m3.factorization p4)
    let t0 := p1 ^ (m3.factorization p1 - 1) * p2 ^ (m3.factorization p2 - 1) *
      p3' ^ (m3.factorization p3' - 1) * p4 ^ (m3.factorization p4 - 1)
    have hpow_fac (q : ℕ) (hq : q ∈ [p1, p2, p3', p4, p5, p6, p7, p8, p9]) :
        q * q ^ (m3.factorization q - 1) = q ^ m3.factorization q := by
      have h1 := (hp_mem q hq).2.2
      rw [← pow_succ', Nat.sub_add_cancel h1]
    have hm4_eq : m4 = b0 * t0 := by
      dsimp only [m4, t0]
      rw [hb0_eq]
      calc 3 * (p1 ^ m3.factorization p1 * p2 ^ m3.factorization p2 *
            p3' ^ m3.factorization p3' * p4 ^ m3.factorization p4)
          = 3 * ((p1 * p1 ^ (m3.factorization p1 - 1)) * (p2 * p2 ^ (m3.factorization p2 - 1)) *
            (p3' * p3' ^ (m3.factorization p3' - 1)) * (p4 * p4 ^ (m3.factorization p4 - 1))) := by
            rw [hpow_fac p1 (by simp), hpow_fac p2 (by simp), hpow_fac p3' (by simp),
                hpow_fac p4 (by simp)]
        _ = 3 * p1 * p2 * p3' * p4 *
            (p1 ^ (m3.factorization p1 - 1) * p2 ^ (m3.factorization p2 - 1) *
            p3' ^ (m3.factorization p3' - 1) * p4 ^ (m3.factorization p4 - 1)) := by ring
    have ht0_pos : 0 < t0 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (pow_pos (hp_mem p1 (by simp)).1.pos _)
        (pow_pos (hp_mem p2 (by simp)).1.pos _))
        (pow_pos (hp_mem p3' (by simp)).1.pos _))
        (pow_pos (hp_mem p4 (by simp)).1.pos _)
    have ht0_pr : ∀ q, q.Prime → q ∣ t0 → q ∣ b0 ∧ q ≠ 3 := by
      intro q hq hqt
      have hdiv_pow (r k : ℕ) (hr : r.Prime) (h : q ∣ r ^ k) : q = r :=
        (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
      dsimp only [t0] at hqt
      repeat' (rcases hq.dvd_mul.mp hqt with hqt | hqt)
      · have hqeq := hdiv_pow p1 _ (hp_mem p1 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hb0_eq]; exact ⟨3 * p2 * p3' * p4, by ring⟩, by clear * - hg0; omega⟩
      · have hqeq := hdiv_pow p2 _ (hp_mem p2 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hb0_eq]; exact ⟨3 * p1 * p3' * p4, by ring⟩, by clear * - hg1; omega⟩
      · have hqeq := hdiv_pow p3' _ (hp_mem p3' (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hb0_eq]; exact ⟨3 * p1 * p2 * p4, by ring⟩, by clear * - hg2; omega⟩
      · have hqeq := hdiv_pow p4 _ (hp_mem p4 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hb0_eq]; exact ⟨3 * p1 * p2 * p3', by ring⟩, by clear * - hg3; omega⟩
    have hm4_spec : Covers m4.properDivisors 37 (sigma 1 m4 - m4 - 37) ∧
        73000 ≤ sigma 1 m4 - m4 ∧ m4 ≤ 2 * (sigma 1 m4 - m4) := by
      rw [hm4_eq]
      exact lift_extra_powers b0 hb0_sub_cov t0 ht0_pos ht0_pr hb0_cov hb0_big hb0_rat
    obtain ⟨hc4, hb4, hr4⟩ := hm4_spec
    have hm4_ge : 88179 ≤ m4 := hb0_ge.trans (by rw [hm4_eq]; exact Nat.le_mul_of_pos_right b0 ht0_pos)
    -- Product factorization of 3 * m3
    set e5 := m3.factorization p5
    set e6 := m3.factorization p6
    set e7 := m3.factorization p7
    set e8 := m3.factorization p8
    set e9 := m3.factorization p9
    have he5 : 1 ≤ e5 := (hp_mem p5 (by simp)).2.2
    have he6 : 1 ≤ e6 := (hp_mem p6 (by simp)).2.2
    have he7 : 1 ≤ e7 := (hp_mem p7 (by simp)).2.2
    have he8 : 1 ≤ e8 := (hp_mem p8 (by simp)).2.2
    have he9 : 1 ≤ e9 := (hp_mem p9 (by simp)).2.2
    have hn_fac : 3 * m3 = m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      have h1 := hL_prod
      rw [hLeq] at h1
      simp only [prodPow, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
      conv_lhs => rw [← h1]
      dsimp only [m4, e5, e6, e7, e8, e9]
      ring
    have hcop_m4 (q : ℕ) (hq : q.Prime) (hgt : p4 < q) : m4.Coprime q := by
      have hcp (r : ℕ) (hr : r.Prime) (hlt : r < q) (k : ℕ) : (r ^ k).Coprime q :=
        ((Nat.coprime_primes hr hq).mpr (Nat.ne_of_lt hlt)).pow_left k
      dsimp only [m4]
      exact ((Nat.coprime_primes p3 hq).mpr (by clear * - hg3 hgt; omega)).mul_left <|
        (((hcp p1 (hp_mem p1 (by simp)).1 (by clear * - hlt_all hgt; omega) _).mul_left
          (hcp p2 (hp_mem p2 (by simp)).1 (by clear * - hlt_all hgt; omega) _)).mul_left
          (hcp p3' (hp_mem p3' (by simp)).1 (by clear * - hlt_all hgt; omega) _)).mul_left
          (hcp p4 (hp_mem p4 (by simp)).1 hgt _)
    -- Lift m4 -> m5 = m4 * p5 ^ e5
    have hgap5 : 37 * (p5 + 2) ≤ sigma 1 m4 - m4 + 1 := by
      by_contra! hgt
      have hp5_big : 1972 ≤ p5 := by clear * - hgt hb4; omega
      have hle_n : m4 * p5 * p6 * p7 * p8 * p9 ≤ 3 * m3 := by
        rw [hn_fac]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
          (Nat.le_self_pow (by omega) p5)) (Nat.le_self_pow (by omega) p6))
          (Nat.le_self_pow (by omega) p7)) (Nat.le_self_pow (by omega) p8))
          (Nat.le_self_pow (by omega) p9)
      have h1 : 88179 * 1972 * 1972 * 1972 * 1972 * 1972 ≤ m4 * p5 * p6 * p7 * p8 * p9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm4_ge hp5_big)
          (by clear * - hp5_big hlt_all; omega)) (by clear * - hp5_big hlt_all; omega))
          (by clear * - hp5_big hlt_all; omega)) (by clear * - hp5_big hlt_all; omega)
      have hbig : LIMIT ≤ 88179 * 1972 * 1972 * 1972 * 1972 * 1972 := by decide
      clear * - hle_n h1 hbig hn; omega
    obtain ⟨hc5, hge5, hr5⟩ := lift_prime_pow hp5_pr (hcop_m4 p5 hp5_pr hlt_all.2.2.2.1)
      (by clear * - hg4; omega) he5 hc4 hb4 hr4 hgap5
    have hb5 : 73000 ≤ sigma 1 (m4 * p5 ^ e5) - m4 * p5 ^ e5 := hb4.trans hge5
    set m5 := m4 * p5 ^ e5
    have hm5_ge : 2028117 ≤ m5 := by
      have h1 : 88179 * 23 ≤ m4 * p5 ^ e5 :=
        Nat.mul_le_mul hm4_ge (hg4.trans (Nat.le_self_pow (by omega) p5))
      exact (by decide : 2028117 ≤ 88179 * 23).trans h1
    -- Lift m5 -> m6 = m5 * p6 ^ e6
    have hcop_m56 : m5.Coprime p6 :=
      (hcop_m4 p6 hp6_pr (by clear * - hlt_all; omega)).mul_left
        (((Nat.coprime_primes hp5_pr hp6_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.1)).pow_left e5)
    have hgap6 : 37 * (p6 + 2) ≤ sigma 1 m5 - m5 + 1 := by
      by_contra! hgt
      have hp6_big : 27405 ≤ p6 := by clear * - hgt hm5_ge hr5; omega
      have hle_n : m5 * p6 * p7 * p8 * p9 ≤ 3 * m3 := by
        rw [hn_fac]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
          (Nat.le_self_pow (by omega) p6)) (Nat.le_self_pow (by omega) p7))
          (Nat.le_self_pow (by omega) p8)) (Nat.le_self_pow (by omega) p9)
      have h1 : 2028117 * 27405 * 27405 * 27405 * 27405 ≤ m5 * p6 * p7 * p8 * p9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm5_ge hp6_big)
          (by clear * - hp6_big hlt_all; omega)) (by clear * - hp6_big hlt_all; omega))
          (by clear * - hp6_big hlt_all; omega)
      have hbig : LIMIT ≤ 2028117 * 27405 * 27405 * 27405 * 27405 := by decide
      clear * - hle_n h1 hbig hn; omega
    obtain ⟨hc6, hge6, hr6⟩ := lift_prime_pow hp6_pr hcop_m56
      (by clear * - hg5; omega) he6 hc5 hb5 hr5 hgap6
    have hb6 : 73000 ≤ sigma 1 (m5 * p6 ^ e6) - m5 * p6 ^ e6 := hb5.trans hge6
    set m6 := m5 * p6 ^ e6
    have hm6_ge : 58815393 ≤ m6 := by
      have h1 : 2028117 * 29 ≤ m5 * p6 ^ e6 :=
        Nat.mul_le_mul hm5_ge (hg5.trans (Nat.le_self_pow (by omega) p6))
      exact (by decide : 58815393 ≤ 2028117 * 29).trans h1
    -- Lift m6 -> m7 = m6 * p7 ^ e7
    have hcop_m67 : m6.Coprime p7 :=
      ((hcop_m4 p7 hp7_pr (by clear * - hlt_all; omega)).mul_left
        (((Nat.coprime_primes hp5_pr hp7_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega))).pow_left e5)).mul_left
        (((Nat.coprime_primes hp6_pr hp7_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.1)).pow_left e6)
    have hgap7 : 37 * (p7 + 2) ≤ sigma 1 m6 - m6 + 1 := by
      by_contra! hgt
      have hp7_big : 794801 ≤ p7 := by clear * - hgt hm6_ge hr6; omega
      have hle_n : m6 * p7 * p8 * p9 ≤ 3 * m3 := by
        rw [hn_fac]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
          (Nat.le_self_pow (by omega) p7)) (Nat.le_self_pow (by omega) p8))
          (Nat.le_self_pow (by omega) p9)
      have h1 : 58815393 * 794801 * 794801 * 794801 ≤ m6 * p7 * p8 * p9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm6_ge hp7_big)
          (by clear * - hp7_big hlt_all; omega)) (by clear * - hp7_big hlt_all; omega)
      have hbig : LIMIT ≤ 58815393 * 794801 * 794801 * 794801 := by decide
      clear * - hle_n h1 hbig hn; omega
    obtain ⟨hc7, hge7, hr7⟩ := lift_prime_pow hp7_pr hcop_m67
      (by clear * - hg6; omega) he7 hc6 hb6 hr6 hgap7
    have hb7 : 73000 ≤ sigma 1 (m6 * p7 ^ e7) - m6 * p7 ^ e7 := hb6.trans hge7
    set m7 := m6 * p7 ^ e7
    have hm7_ge : 1823277183 ≤ m7 := by
      have h1 : 58815393 * 31 ≤ m6 * p7 ^ e7 :=
        Nat.mul_le_mul hm6_ge (hg6.trans (Nat.le_self_pow (by omega) p7))
      exact (by decide : 1823277183 ≤ 58815393 * 31).trans h1
    -- Lift m7 -> m8 = m7 * p8 ^ e8
    have hcop_m78 : m7.Coprime p8 :=
      (((hcop_m4 p8 hp8_pr (by clear * - hlt_all; omega)).mul_left
        (((Nat.coprime_primes hp5_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega))).pow_left e5)).mul_left
        (((Nat.coprime_primes hp6_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega))).pow_left e6)).mul_left
        (((Nat.coprime_primes hp7_pr hp8_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.2.1)).pow_left e7)
    have hgap8 : 37 * (p8 + 2) ≤ sigma 1 m7 - m7 + 1 := by
      by_contra! hgt
      have hp8_big : 24638879 ≤ p8 := by clear * - hgt hm7_ge hr7; omega
      have hle_n : m7 * p8 * p9 ≤ 3 * m3 := by
        rw [hn_fac]
        exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.le_self_pow (by omega) p8))
          (Nat.le_self_pow (by omega) p9)
      have h1 : 1823277183 * 24638879 * 24638879 ≤ m7 * p8 * p9 :=
        Nat.mul_le_mul (Nat.mul_le_mul hm7_ge hp8_big) (by clear * - hp8_big hlt_all; omega)
      have hbig : LIMIT ≤ 1823277183 * 24638879 * 24638879 := by decide
      clear * - hle_n h1 hbig hn; omega
    obtain ⟨hc8, hge8, hr8⟩ := lift_prime_pow hp8_pr hcop_m78
      (by clear * - hg7; omega) he8 hc7 hb7 hr7 hgap8
    have hb8 : 73000 ≤ sigma 1 (m7 * p8 ^ e8) - m7 * p8 ^ e8 := hb7.trans hge8
    set m8 := m7 * p8 ^ e8
    have hm8_ge : 6 * 10 ^ 10 ≤ m8 := by
      have h1 : 1823277183 * 37 ≤ m7 * p8 ^ e8 :=
        Nat.mul_le_mul hm7_ge (hg7.trans (Nat.le_self_pow (by omega) p8))
      exact (by decide : 6 * 10 ^ 10 ≤ 1823277183 * 37).trans h1
    have hcop_m89 : m8.Coprime p9 :=
      ((((hcop_m4 p9 hp9_pr (by clear * - hlt_all; omega)).mul_left
        (((Nat.coprime_primes hp5_pr hp9_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega))).pow_left e5)).mul_left
        (((Nat.coprime_primes hp6_pr hp9_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega))).pow_left e6)).mul_left
        (((Nat.coprime_primes hp7_pr hp9_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega))).pow_left e7)).mul_left
        (((Nat.coprime_primes hp8_pr hp9_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.2.2)).pow_left e8)
    rw [hn_fac] at hn ha hpd hE37 hab_n ⊢
    by_cases hp9 : p9 ≤ 1000
    · -- Subcase 2a: p9 ≤ 1000, lift_prime_pow directly to n
      have hgap9 : 37 * (p9 + 2) ≤ sigma 1 m8 - m8 + 1 := by clear * - hp9 hb8; omega
      obtain ⟨hcn, _, _⟩ := lift_prime_pow hp9_pr hcop_m89
        (by clear * - hg7 hlt_all; omega) he9 hc8 hb8 hr8 hgap9
      have hn_ge : 6 * 10 ^ 10 ≤ m8 * p9 ^ e9 :=
        hm8_ge.trans (Nat.le_mul_of_pos_right m8 (pow_pos hp9_pr.pos e9))
      have hE_hi : sigma 1 (m8 * p9 ^ e9) - 2 * (m8 * p9 ^ e9) ≤
          sigma 1 (m8 * p9 ^ e9) - m8 * p9 ^ e9 - 37 := by
        clear * - hn_ge hab_n; omega
      obtain ⟨T, hT, hsum⟩ := hcn (sigma 1 (m8 * p9 ^ e9) - 2 * (m8 * p9 ^ e9)) hE37 hE_hi
      exact pseudoOfExcess (by clear * - hn_ge; omega) hT hsum (Nat.add_sub_cancel' hab_n.le).symm
    · -- Subcase 2b: 1001 ≤ p9, apply lift_last_prime
      exact lift_last_prime hp9_pr hcop_m89 he9 (by clear * - hp9; omega) hm8_ge hn ha hpd hc8 hE37
