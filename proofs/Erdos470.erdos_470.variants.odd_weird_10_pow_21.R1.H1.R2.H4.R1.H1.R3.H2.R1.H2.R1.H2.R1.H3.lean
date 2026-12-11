import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Odd primitive abundant numbers below 10^21 with 10 prime factors, 3 || n, 5,11,13 \nmid n, 7,17 | n

For any odd primitive abundant `n < 10^21` with `n.primeFactors.card = 10`, `3 || n`, `7 | n`,
`17 | n`, and `5, 11, 13 \nmid n`, let `E = sigma 1 n - 2 * n`. Since `3 || n` and `n` is odd,
`4 | sigma 1 n` and `2 * n ≡ 2 [MOD 4]`, so `E ≡ 2 [MOD 4]` and `0 < E < n`.

We split into two cases:
1. Small excess `E ≤ 66`: a 4293-node kernel-verified branch-and-bound search combining size,
   abundancy, a 67-bit prefix divisor subset-sum bitmask, and the residue obstruction
   `sigma 1 b | 2 * b * r + E` proves every surviving branch already has `E` as a subset sum of
   proper divisors of `n`.
2. Large excess `67 ≤ E`: abundancy forces the first five primes after `3` to be one of 13
   explicit tuples `[7, 17, p3, p4, p5]` with `p5 ≤ 43`. Kernel-verified bitmask and greedy
   certificates establish subset-sum coverage `[67, sigma 1 b0 - b0 - 67]` for all 13 six-prime
   bases `b0` and `[191, 234]` for all 65 five-prime subproducts `b0 / q`. Extra-power lifting
   and prime-power lifting under `n < 10^21` extend coverage to `m8 = n / p9 ^ e9`. Finally,
   if `p9 ≤ 1000` prime-power lifting covers `n.properDivisors` directly, while if `1001 ≤ p9`
   a two-case argument using `m8 ≥ 10^11` and the deficiency of `m8` covers `[67, sigma 1 m8] ∋ E`.
-/

namespace OMA.Erdos470Card10ThreeSevenSeventeen

open Finset ArithmeticFunction

private abbrev LIMIT : ℕ := 10 ^ 21

/- Section 1: Elementary sigma, subset-sum coverage, bitmask soundness, and interval lifting -/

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
    (hcov : Covers A.properDivisors 67 (sigma 1 A - A - 67))
    (hbig : 3770000 ≤ sigma 1 A - A)
    (hrat : A ≤ 2 * (sigma 1 A - A))
    (hgap : 67 * (q + 2) ≤ sigma 1 A - A + 1) :
    Covers (A * q).properDivisors 67 (sigma 1 (A * q) - A * q - 67) ∧
    sigma 1 A - A ≤ sigma 1 (A * q) - A * q ∧
    A * q ≤ 2 * (sigma 1 (A * q) - A * q) := by
  set SA := sigma 1 A - A
  have hSA67 : SA - 67 + 67 = SA := by omega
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
      (67 + q * 67) ((SA - 67) + q * (SA - 67)) :=
    covers_scale_union hdisj hcov hcov hq.pos (by nlinarith only [hgap, hSA67, hq2])
      (by omega)
  have hS1_cov2 : Covers (A.properDivisors ∪ A.properDivisors.image (q * ·))
      67 ((SA - 67) + q * (SA - 67)) :=
    covers_union (covers_mono Finset.subset_union_left hcov) hS1_cov
      (by nlinarith only [hgap, hSA67])
  have hA_nmem : A ∉ A.properDivisors ∪ A.properDivisors.image (q * ·) := by
    simp only [Finset.mem_union, Nat.mem_properDivisors, Finset.mem_image, not_or, not_and,
      not_exists]
    refine ⟨fun _ hlt => lt_irrefl A hlt, fun e _ heq => ?_⟩
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨e, heq.symm⟩ dvd_rfl)
  have hA_le : 67 + A ≤ (SA - 67) + q * (SA - 67) + 1 := by
    nlinarith only [hrat, hbig, hq2, hSA67]
  have hAq_cov0 : Covers (A * q).properDivisors 67 (((SA - 67) + q * (SA - 67)) + A) := by
    rw [hpart]
    exact covers_insert hS1_cov2 hA_nmem hA_le
  have hAq_sum : (A * q).properDivisors.sum id = sigma 1 (A * q) - A * q := by
    have := sigma_eq_properSum_add_self (A * q); omega
  have hmid : (A * q).properDivisors.sum id ≤ 2 * (((SA - 67) + q * (SA - 67)) + A) + 1 := by
    rw [hAq_sum, hAq_sig]
    nlinarith only [hbig, hq2, hSA67]
  have hAq_cov : Covers (A * q).properDivisors 67 (sigma 1 (A * q) - A * q - 67) := by
    have h := covers_symm hAq_cov0 hmid
    rwa [hAq_sum] at h
  refine ⟨hAq_cov, ?_, ?_⟩
  · rw [hAq_sig]; nlinarith only [hbig, hq2]
  · rw [hAq_sig]; nlinarith only [hrat, hq2]

private lemma lift_same_prime {W q v L_W : ℕ} (hW0 : W ≠ 0) (hq : q.Prime) (hcop : W.Coprime q)
    (hq7 : 7 ≤ q) (hv : 1 ≤ v)
    (hcovA : Covers (W * q ^ v).properDivisors 67 (sigma 1 (W * q ^ v) - W * q ^ v - 67))
    (hbigA : 3770000 ≤ sigma 1 (W * q ^ v) - W * q ^ v)
    (hratA : W * q ^ v ≤ 2 * (sigma 1 (W * q ^ v) - W * q ^ v))
    (hcovW : Covers W.divisors L_W (L_W + q))
    (hgap : L_W + q * 67 ≤ sigma 1 (W * q ^ v) - W * q ^ v - 67 + 1) :
    Covers (W * q ^ (v + 1)).properDivisors 67 (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) - 67) ∧
    sigma 1 (W * q ^ v) - W * q ^ v ≤ sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) ∧
    W * q ^ (v + 1) ≤ 2 * (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1)) := by
  set A := W * q ^ v
  set SA := sigma 1 A - A
  have hSA67 : SA - 67 + 67 = SA := by omega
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
      (L_W + q * 67) ((L_W + q) + q * (SA - 67)) := by
    rw [hpart]
    exact covers_scale_union hdisj hcovW hcovA hq.pos (by omega) (by omega)
  have hsubA : A.properDivisors ⊆ (W * q ^ (v + 1)).properDivisors := by
    intro d hd
    obtain ⟨hdA, hdlt⟩ := Nat.mem_properDivisors.mp hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans hdA ⟨q, by dsimp only [A]; rw [pow_succ]; ring⟩, ?_⟩
    have hAq : W * q ^ (v + 1) = A * q := by dsimp only [A]; rw [pow_succ]; ring
    rw [hAq]
    exact lt_of_lt_of_le hdlt (Nat.le_mul_of_pos_right A hq.pos)
  have hcov0 : Covers (W * q ^ (v + 1)).properDivisors 67 ((L_W + q) + q * (SA - 67)) :=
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
      2 * ((L_W + q) + q * (SA - 67)) + 1 := by
    rw [hsum_eq]
    nlinarith only [hsigW_le, hbigA, hq7, hSA67]
  have hcov_final : Covers (W * q ^ (v + 1)).properDivisors 67
      (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) - 67) := by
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
    (hcov : Covers A.properDivisors 67 (sigma 1 A - A - 67))
    (hbig : 3770000 ≤ sigma 1 A - A)
    (hrat : A ≤ 2 * (sigma 1 A - A))
    (hgap : 67 * (q + 2) ≤ sigma 1 A - A + 1) :
    Covers (A * q ^ e).properDivisors 67 (sigma 1 (A * q ^ e) - A * q ^ e - 67) ∧
    sigma 1 A - A ≤ sigma 1 (A * q ^ e) - A * q ^ e ∧
    A * q ^ e ≤ 2 * (sigma 1 (A * q ^ e) - A * q ^ e) := by
  have hA0 : A ≠ 0 := by intro h; subst h; simp at hbig
  have hcovA_div : Covers A.divisors 67 (67 + q) := by
    have hsub : (sigma 1 A - A - 67) + 67 = sigma 1 A - A := by omega
    exact covers_subinterval le_rfl (by nlinarith only [hgap, hbig, hq7, hsub])
      (covers_mono Nat.properDivisors_subset_divisors hcov)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction u with
  | zero =>
    simpa [pow_one] using lift_coprime hq hcop hcov hbig hrat hgap
  | succ u ih =>
    obtain ⟨hcov1, hge1, hrat1⟩ := ih
    have hbig1 : 3770000 ≤ sigma 1 (A * q ^ (u + 1)) - A * q ^ (u + 1) := hbig.trans hge1
    have hgap1 : 67 + q * 67 ≤ sigma 1 (A * q ^ (u + 1)) - A * q ^ (u + 1) - 67 + 1 := by
      have hsub : (sigma 1 (A * q ^ (u + 1)) - A * q ^ (u + 1) - 67) + 67 =
          sigma 1 (A * q ^ (u + 1)) - A * q ^ (u + 1) := by omega
      nlinarith only [hgap, hge1, hsub]
    obtain ⟨hcov2, hge2, hrat2⟩ :=
      lift_same_prime hA0 hq hcop hq7 (by omega) hcov1 hbig1 hrat1 hcovA_div hgap1
    exact ⟨hcov2, hge1.trans hge2, hrat2⟩

private lemma lift_extra_powers (m0 : ℕ)
    (hsub_cov : ∀ q, q.Prime → q ∣ m0 → q ≠ 3 →
      7 ≤ q ∧ q ≤ 43 ∧ ∃ W0, W0 ∣ m0 ∧ W0.Coprime q ∧ Covers W0.divisors 191 234) :
    ∀ (t : ℕ), 0 < t → (∀ q, q.Prime → q ∣ t → q ∣ m0 ∧ q ≠ 3) →
      Covers m0.properDivisors 67 (sigma 1 m0 - m0 - 67) →
      3770000 ≤ sigma 1 m0 - m0 →
      m0 ≤ 2 * (sigma 1 m0 - m0) →
      Covers (m0 * t).properDivisors 67 (sigma 1 (m0 * t) - m0 * t - 67) ∧
      3770000 ≤ sigma 1 (m0 * t) - m0 * t ∧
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
      obtain ⟨hq7, hqle, W0, hW0_dvd, hW0_cop, hcovW0⟩ := hsub_cov q hq hqm0 hqne3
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
      have hcovW : Covers W.divisors 191 (191 + q) :=
        covers_subinterval le_rfl (by omega)
          (covers_mono (Nat.divisors_subset_of_dvd hW0 hW0_dvd_W) hcovW0)
      rw [hA_eq] at hcov1 hbig1 hrat1
      rw [hAq_eq]
      obtain ⟨hcov2, hge2, hrat2⟩ :=
        lift_same_prime hW0 hq hcop hq7 hv1 hcov1 hbig1 hrat1 hcovW (by omega)
      exact ⟨hcov2, hbig1.trans hge2, hrat2⟩

private lemma lift_last_prime {m p e : ℕ}
    (hp : p.Prime) (hcop : m.Coprime p) (he : 1 ≤ e) (hp1001 : 1001 ≤ p)
    (hm_ge : 10 ^ 11 ≤ m) (hlim : m * p ^ e < LIMIT)
    (hab : (m * p ^ e).Abundant)
    (hprim : ∀ d ∈ (m * p ^ e).properDivisors, d.Deficient)
    (hcov_m : Covers m.properDivisors 67 (sigma 1 m - m - 67))
    (hE67 : 67 ≤ sigma 1 (m * p ^ e) - 2 * (m * p ^ e)) :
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
  have hp_le : p ≤ 10 ^ 10 := by
    have h1 : m * p ≤ n := Nat.mul_le_mul_left m (Nat.le_self_pow (by omega) p)
    have h2 : 10 ^ 11 * p ≤ m * p := Nat.mul_le_mul_right p hm_ge
    unfold LIMIT at hlim
    omega
  have hSm_big : 5 * 10 ^ 10 ≤ sigma 1 m - m := by
    clear * - hm_ge hm_lt_2Sm; omega
  have hdiv_sub : m.properDivisors ⊆ n.divisors :=
    (Nat.properDivisors_subset_divisors).trans (Nat.divisors_subset_of_dvd hn0.ne' (dvd_mul_right m _))
  have hm_mem_n : m ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right m _, hn0.ne'⟩
  have hp_mem_n : p ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m, hn0.ne'⟩
  have hcov_n : Covers n.divisors 67 (sigma 1 m) := by
    by_cases hcase : d + 134 ≤ p
    · have hp_nmem_m : p ∉ m.properDivisors := fun hm =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_properDivisors.mp hm).1 dvd_rfl)
      have hm_nmem_m : m ∉ m.properDivisors := fun hm =>
        lt_irrefl m (Nat.mem_properDivisors.mp hm).2
      have h1 : Covers (insert p m.properDivisors) 67 (sigma 1 m - m - 67 + p) :=
        covers_insert hcov_m hp_nmem_m (by clear * - hp_le hSm_big; omega)
      have h2 : Covers (insert m m.properDivisors) (m + 67) (sigma 1 m - 67) := by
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
      have h3 : Covers (insert p (insert m m.properDivisors)) (m + 67) (sigma 1 m - 67 + p) :=
        covers_insert h2 hp_nmem_m2 (by clear * - hp_le hSm_big; omega)
      have h1n : Covers n.divisors 67 (sigma 1 m - m - 67 + p) :=
        covers_mono (Finset.insert_subset hp_mem_n hdiv_sub) h1
      have h3n : Covers n.divisors (m + 67) (sigma 1 m - 67 + p) :=
        covers_mono (Finset.insert_subset hp_mem_n (Finset.insert_subset hm_mem_n hdiv_sub)) h3
      have hall := covers_union h1n h3n (by clear * - hcase hdef_m hSm_big; omega)
      exact covers_subinterval le_rfl (by clear * - hp1001 hSm_big; omega) hall
    · have hpl : p < d + 134 := by omega
      have hgap : 67 + p * 67 ≤ (sigma 1 m - m - 67) + 1 := by
        by_contra! hgt
        have hp2 : p * p < 2 * m + 134 * p := by
          have h1 : p * p < p * (d + 134) := Nat.mul_lt_mul_of_pos_left hpl hp.pos
          nlinarith only [h1, hdp]
        have hm_bd : m < 134 * (p + 2) := by
          have h1 : sigma 1 m - m < 67 * (p + 2) := by clear * - hgt hSm_big; omega
          clear * - hm_lt_2Sm h1; omega
        nlinarith only [hp2, hm_bd, hp1001]
      have hdisj : Disjoint m.properDivisors (m.properDivisors.image (p * ·)) :=
        disjoint_coprime_image hp hcop (fun x hx => (Nat.mem_properDivisors.mp hx).1)
      have hsc : Covers (m.properDivisors ∪ m.properDivisors.image (p * ·))
          (67 + p * 67) ((sigma 1 m - m - 67) + p * (sigma 1 m - m - 67)) :=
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
      have hhi : sigma 1 m ≤ (sigma 1 m - m - 67) + p * (sigma 1 m - m - 67) := by
        have hm_le : m ≤ sigma 1 m := by have := sigma_eq_properSum_add_self m; omega
        have hSm : (sigma 1 m - m - 67) + 67 = sigma 1 m - m := by clear * - hSm_big; omega
        have hS67 : (sigma 1 m - m) + m = sigma 1 m := Nat.sub_add_cancel hm_le
        nlinarith only [hm_lt_2Sm, hp1001, hSm_big, hSm, hS67]
      exact covers_subinterval le_rfl hhi hun
  obtain ⟨T, hT, hsum⟩ := hcov_n (sigma 1 n - 2 * n) hE67 hE_lt_sigm.le
  exact pseudoOfDivisorsSubset hn0 hEn hT hsum (Nat.add_sub_cancel' hab_n.le).symm

/- Section 2: Bitmask, prime table, window bounds, and 5-prefix certificate -/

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
  | 0 => 7    | 1 => 17   | 2 => 19   | 3 => 23   | 4 => 29
  | 5 => 31   | 6 => 37   | 7 => 41   | 8 => 43   | 9 => 47
  | 10 => 53  | 11 => 59  | 12 => 61  | 13 => 67  | 14 => 71
  | 15 => 73  | 16 => 79  | 17 => 83  | 18 => 89  | 19 => 97
  | 20 => 101 | 21 => 103 | 22 => 107 | 23 => 109 | 24 => 113
  | _ => 127

set_option maxRecDepth 20000 in
private lemma primeAt_next_of_gt {idx p : ℕ} (hi : idx < 24) (hp : p.Prime)
    (h11 : p ≠ 11) (h13 : p ≠ 13) (hgt : primeAt idx < p) : primeAt (idx + 1) ≤ p := by
  by_contra! hlt
  have hchk : ∀ i ∈ Finset.range 24, ∀ q ∈ Finset.Ioo (primeAt i) (primeAt (i + 1)),
      q ≠ 11 → q ≠ 13 → ¬ q.Prime := by decide
  exact hchk idx (Finset.mem_range.mpr hi) p (Finset.mem_Ioo.mpr ⟨hgt, hlt⟩) h11 h13 hp

private lemma primeAt_ge_seven : ∀ i ∈ Finset.range 25, 7 ≤ primeAt i := by decide
private lemma primeAt_ge_17 : ∀ i ∈ Finset.Ico 1 25, 17 ≤ primeAt i := by decide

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
    ∀ idx, L.Pairwise (· < ·) → (∀ p ∈ L, p.Prime) → (∀ p ∈ L, p ≠ 11 ∧ p ≠ 13) →
      (∀ p ∈ L, 1 ≤ a p) → idx + L.length ≤ 25 →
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
          hq_prime hq_no.1 hq_no.2 (lt_of_le_of_lt hp_ge hpq)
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

private lemma list_get_ge_primeAt (L : List ℕ) :
    ∀ idx, L.Pairwise (· < ·) → (∀ p ∈ L, p.Prime) → (∀ p ∈ L, p ≠ 11 ∧ p ≠ 13) →
      idx + L.length ≤ 25 → (∀ p, L.head? = some p → primeAt idx ≤ p) →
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
            (hprime q (by simp)) hq_no.1 hq_no.2 (lt_of_le_of_lt (hhead p rfl) hpq)
        have hres := ih (idx + 1) hpair' (fun r hr => hprime r (by simp [hr]))
          (fun r hr => hno r (by simp [hr]))
          (by simp only [List.length_cons] at hbound ⊢; omega) hhead' j'
          (by simp only [List.length_cons] at hj ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres

private def valid5List : List (List ℕ) :=
  [ [7, 17, 19, 23, 29],
    [7, 17, 19, 23, 31],
    [7, 17, 19, 23, 37],
    [7, 17, 19, 23, 41],
    [7, 17, 19, 23, 43],
    [7, 17, 19, 29, 31],
    [7, 17, 19, 29, 37],
    [7, 17, 19, 29, 41],
    [7, 17, 19, 31, 37],
    [7, 17, 19, 31, 41],
    [7, 17, 23, 29, 31],
    [7, 17, 23, 29, 37],
    [7, 17, 23, 31, 37] ]

private def checkPrefix5 : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, d, idx, num, den, acc =>
    let k := 9 - d
    if idx + k > 25 then false
    else if 2 * num * windowProd idx k ≤ 3 * den * windowPredProd idx k then true
    else if d == 5 then decide (acc.reverse ∈ valid5List)
    else
      let p := primeAt idx
      checkPrefix5 fuel (d + 1) (idx + 1) (num * p) (den * (p - 1)) (p :: acc) &&
      (if d == 0 || d == 1 then true else checkPrefix5 fuel d (idx + 1) num den acc)

private theorem checkPrefix5_ok : checkPrefix5 20 0 0 1 1 [] = true := by decide

private lemma checkPrefix5_sound (fuel : ℕ) :
    ∀ (d idx num den : ℕ) (acc rem : List ℕ) (a : ℕ → ℕ),
      checkPrefix5 fuel d idx num den acc = true →
      d ≤ 5 → rem.length = 9 - d →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime) →
      (∀ p ∈ rem, p ≠ 11 ∧ p ≠ 13) →
      (∀ p ∈ rem, 1 ≤ a p) →
      (∀ p, rem.head? = some p → primeAt idx ≤ p) →
      (d = 0 → rem.head? = some 7 ∧ rem.tail.head? = some 17) →
      (d = 1 → rem.head? = some 17 ∧ 1 ≤ idx) →
      0 < num → 0 < den →
      3 * den * prodPow rem a < 2 * num * prodSig rem a →
      acc.reverse ++ rem.take (5 - d) ∈ valid5List := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [checkPrefix5] at h
  | succ fuel ih =>
    intro d idx num den acc rem a hcheck hd5 hlen hpair hprime hno ha hhead hd0 hd1 hnum hden hab
    simp only [checkPrefix5] at hcheck
    by_cases hidx : idx + (9 - d) > 25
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
    by_cases hdeq : d = 5
    · subst hdeq
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hcheck
      simpa using hcheck
    · have hdb : (d == 5) = false := beq_false_of_ne hdeq
      simp only [hdb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      cases rem with
      | nil => exact absurd rfl hrem_ne
      | cons p rem' =>
        have hp_prime := hprime p (by simp)
        have hp_no := hno p (by simp)
        have ha_p := ha p (by simp)
        have hp_ge := hhead p rfl
        have hidx24 : idx < 24 := by omega
        rcases eq_or_lt_of_le hp_ge with hpeq | hpgt
        · have hrem'_len : rem'.length = 9 - (d + 1) := by simp only [List.length_cons] at hlen; omega
          have hrem'_pair := (List.pairwise_cons.mp hpair).2
          have hrem'_prime : ∀ q ∈ rem', q.Prime := fun q hq => hprime q (by simp [hq])
          have hrem'_no : ∀ q ∈ rem', q ≠ 11 ∧ q ≠ 13 := fun q hq => hno q (by simp [hq])
          have hrem'_a : ∀ q ∈ rem', 1 ≤ a q := fun q hq => ha q (by simp [hq])
          have hrem'_head : ∀ q, rem'.head? = some q → primeAt (idx + 1) ≤ q := by
            intro q hq
            have hq_mem := List.mem_of_head? hq
            have hpq := (List.pairwise_cons.mp hpair).1 q hq_mem
            exact primeAt_next_of_gt hidx24 (hrem'_prime q hq_mem) (hrem'_no q hq_mem).1
              (hrem'_no q hq_mem).2 (hpeq ▸ hpq)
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
          have htake : (p :: rem').take (5 - d) = p :: rem'.take (5 - (d + 1)) := by
            have : 5 - d = (5 - (d + 1)) + 1 := by omega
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
              have ⟨h17, hidx1⟩ := hd1 hd1'
              simp only [List.head?_cons, Option.some.injEq] at h17
              have hge17 : 17 ≤ primeAt idx :=
                primeAt_ge_17 idx (Finset.mem_Ico.mpr ⟨hidx1, by omega⟩)
              omega
            · have hdb01 : (d == 0 || d == 1) = false := by
                rw [beq_false_of_ne hd0', beq_false_of_ne hd1']; rfl
              have hck2 := hcheck.2
              simp only [hdb01, Bool.false_eq_true, ↓reduceIte] at hck2
              have hp_next := primeAt_next_of_gt hidx24 hp_prime hp_no.1 hp_no.2 hpgt
              have hhead' : ∀ q, (p :: rem').head? = some q → primeAt (idx + 1) ≤ q := by
                intro q hq
                simp only [List.head?_cons, Option.some.injEq] at hq
                subst hq
                exact hp_next
              exact ih d (idx + 1) num den acc (p :: rem') a hck2 hd5 hlen hpair hprime hno ha hhead'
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
  let small := pdivs.filter (· ≤ 200)
  let big := pdivs.filter (200 < ·)
  let mask := maskOfList 600 small
  decide (pdivs.Nodup) &&
  pdivs.all (fun d => decide (d < b0 ∧ b0 % d = 0)) &&
  allBitsRange mask 67 534 &&
  match foldGreedy 67 big 600 with
  | none => false
  | some U => decide (tot ≤ 2 * U + 1 ∧ 3770000 ≤ tot ∧ b0 ≤ 2 * tot)

private def checkSub (ps : List ℕ) : Bool :=
  let w0 := ps.prod
  let pdivs := sortList ((divList ps).filter (· < w0))
  let small := pdivs.filter (· ≤ 234)
  let mask := maskOfList 234 small
  decide (small.Nodup) &&
  small.all (fun d => decide (d ≤ w0 ∧ w0 % d = 0)) &&
  allBitsRange mask 191 44

private def allBaseLists : List (List ℕ) :=
  valid5List.map (3 :: ·)

private def allSubLists : List (List ℕ) :=
  valid5List.flatMap fun v => v.map fun p => 3 :: (v.filter (· ≠ p))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem bases_ok : allBaseLists.all checkBase = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem subs_ok : allSubLists.all checkSub = true := by decide

private theorem valid5_le43 : valid5List.all (fun v => v.all (fun p => decide (7 ≤ p ∧ p ≤ 43))) = true := by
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
    Covers ps.prod.properDivisors 67 (sigma 1 ps.prod - ps.prod - 67) ∧
    3770000 ≤ sigma 1 ps.prod - ps.prod ∧
    ps.prod ≤ 2 * (sigma 1 ps.prod - ps.prod) := by
  have hsig_eq : sigma 1 ps.prod = (ps.map (· + 1)).prod := sigma_squarefree_list ps hnd hpr
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  obtain ⟨⟨⟨hpnd, hpdvd⟩, hbits⟩, hfold⟩ := hck
  set b0 := ps.prod
  set pdivs := sortList ((divList ps).filter (· < b0))
  set small := pdivs.filter (· ≤ 200)
  set big := pdivs.filter (200 < ·)
  have hsmall_nd : small.Nodup := hpnd.filter _
  have hbig_nd : big.Nodup := hpnd.filter _
  have hmem_prop : ∀ d ∈ pdivs, d ∈ b0.properDivisors := fun d hd => by
    have h1 := hpdvd d hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.2, h1.1⟩
  have hsmall_sub : small.toFinset ⊆ b0.properDivisors := fun d hd =>
    hmem_prop d (List.mem_of_mem_filter (List.mem_toFinset.mp hd))
  have hcov_small : Covers small.toFinset 67 600 := by
    intro x hx1 hx2
    have hbit := allBitsRange_sound (maskOfList 600 small) 67 534 hbits x hx1 (by omega)
    exact maskOfList_sound small.toFinset small (fun d hd => List.mem_toFinset.mpr hd)
      hsmall_nd x hx2 hbit
  cases hfg : foldGreedy 67 big 600 with
  | none => rw [hfg] at hfold; simp at hfold
  | some U =>
    rw [hfg] at hfold
    simp only [decide_eq_true_eq] at hfold
    have hcovU : Covers b0.properDivisors 67 U :=
      foldGreedy_sound b0.properDivisors 67 big small.toFinset 600 U hsmall_sub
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

private lemma checkSub_sound (ps : List ℕ) (hck : checkSub ps = true)
    (hw0 : ps.prod ≠ 0) :
    Covers ps.prod.divisors 191 234 := by
  simp only [checkSub, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  obtain ⟨⟨hsnd, hsdvd⟩, hbits⟩ := hck
  set w0 := ps.prod
  set small := (sortList ((divList ps).filter (· < w0))).filter (· ≤ 234)
  intro x hx1 hx2
  have hbit := allBitsRange_sound (maskOfList 234 small) 191 44 hbits x hx1 (by omega)
  exact maskOfList_sound w0.divisors small
    (fun d hd => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hsdvd d hd).2, hw0⟩)
    hsnd x (by omega) hbit

/- Section 4: Small-excess branch-and-bound verifier -/

private structure Low where
  ds : List ℕ
  bits : ℕ

private def lowInit : Low := ⟨[1, 3], 27⟩

private def lowAddOne (st : Low) (d : ℕ) : Low :=
  if d ≤ 66 then ⟨d :: st.ds, addBit 66 st.bits d⟩ else st

private def lowAddLayer (z : ℕ) (base st : Low) : Low :=
  base.ds.foldl (fun acc d => lowAddOne acc (d * z)) st

private def lowStages (p : ℕ) (base : Low) : ℕ → ℕ → Low → Low
  | 0, _, st => st
  | e + 1, pe, st =>
    if 66 < pe then st
    else lowStages p base e (pe * p) (lowAddLayer pe base st)

private def lowExtend (p e : ℕ) (base : Low) : Low :=
  if 66 < p then base else lowStages p base e p base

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
    (decide (e % 4 ≠ 2) || bits.testBit e ||
      (useRes && residueOut m lo hi ((k * (h + 1)) % m))) &&
    scanE g m k lo hi bits useRes h

private def closed (b s lo : ℕ) (low : Low) : Bool :=
  let g := Nat.gcd (2 * b) s
  let m := s / g
  let x := (2 * b) / g
  let hi := (LIMIT - 1) / b
  if 1 < m ∧ hi < lo + m then
    let k := negInv x m
    scanE g m k lo hi low.bits (decide ((x * k + 1) % m = 0)) (66 / g)
  else
    scanE g m 0 lo hi low.bits false (66 / g)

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
    else if idx + k > 25 then false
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
        checkExps (verifySmall fuel (k - 1) (idx + 1)) p mpRem b s low 15 1 p (1 + p) &&
        (if k == 9 || k == 8 then true else verifySmall fuel k (idx + 1) b s low)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem verifySmall_ok : verifySmall 30 9 0 3 4 lowInit = true := by decide

private def LowValid (b : ℕ) (low : Low) : Prop :=
  low.ds.Nodup ∧ (∀ d ∈ low.ds, d ∣ b) ∧
  (∀ x ≤ 66, low.bits.testBit x = true → ∃ T ⊆ low.ds.toFinset, T.sum id = x)

private lemma lowInit_valid : LowValid 3 lowInit := by
  refine ⟨by decide, fun d hd => by simp [lowInit] at hd; rcases hd with rfl | rfl <;> decide, ?_⟩
  intro x hx hb
  have hx' : x ∈ ({0, 1, 3, 4} : Finset ℕ) := by
    have hdec : ∀ y ∈ Finset.range 67, (27 : ℕ).testBit y = true → y ∈ ({0, 1, 3, 4} : Finset ℕ) := by decide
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
    (hE66 : E ≤ 66) (hE4 : E % 4 = 2)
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
  have hh_le : h ≤ 66 / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm]; omega)
  have hr_hi : r ≤ (LIMIT - 1) / b := (Nat.le_div_iff_mul_le hb0).mpr (by rw [mul_comm]; omega)
  have hscan_get : ∀ (m k hi : ℕ) (useRes : Bool) (N : ℕ),
      scanE g m k lo hi low.bits useRes N = true →
      ∀ j, 1 ≤ j → j ≤ N →
        (g * j % 4 ≠ 2) ∨ low.bits.testBit (g * j) = true ∨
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
  · have hres := hscan_get m (negInv x m) hi (decide ((x * negInv x m + 1) % m = 0)) (66 / g)
      hclosed h hh_pos hh_le
    rw [← hEh] at hres
    rcases hres with h4 | hbit | ⟨hinv, hout⟩
    · exact absurd hE4 h4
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
  · have hres := hscan_get m 0 hi false (66 / g) hclosed h hh_pos hh_le
    rw [← hEh] at hres
    rcases hres with h4 | hbit | ⟨hf, _⟩
    · exact absurd hE4 h4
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
      L.length = k → 1 ≤ k → k ≤ 9 →
      L.Pairwise (· < ·) →
      (∀ p ∈ L, p.Prime ∧ b.Coprime p) →
      (∀ p ∈ L, p ≠ 11 ∧ p ≠ 13) →
      (∀ p ∈ L, 1 ≤ a p) →
      (∀ p, L.head? = some p → primeAt idx ≤ p) →
      (k = 9 → L.head? = some 7 ∧ L.tail.head? = some 17) →
      (k = 8 → L.head? = some 17 ∧ 1 ≤ idx) →
      0 < b → LowValid b low →
      b * prodPow L a < LIMIT →
      (b * prodPow L a).Abundant →
      (∀ d ∈ (b * prodPow L a).properDivisors, d.Deficient) →
      sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a) ≤ 66 →
      (sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a)) % 4 = 2 →
      (b * prodPow L a).Pseudoperfect := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [verifySmall] at h
  | succ fuel ih =>
    intro k idx b L a low hck hlen hk hk9le hpair hpr hno ha hhead hk9 hk8 hb hlow hlim hab hprim hE66 hE4
    set r := prodPow L a
    set n := b * r
    have hcop_br : b.Coprime r := by
      dsimp only [r, prodPow]
      clear ih hck hlen hk hk9le hpair hno ha hhead hk9 hk8 hlow hlim hab hprim hE66 hE4
      induction L with
      | nil => simp
      | cons p L' ihL =>
        rw [List.map_cons, List.prod_cons]
        exact ((hpr p (by simp)).2.pow_right (a p)).mul_right
          (ihL (fun q hq => hpr q (by simp [hq])))
    have hsig_r : sigma 1 r = prodSig L a := by
      dsimp only [r, prodPow, prodSig]
      clear ih hck hlen hk hk9le hno hhead hk9 hk8 hlow hlim hab hprim hE66 hE4 hcop_br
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
    by_cases hidx : idx + k > 25
    · simp [hidx] at hck
    simp only [hidx, ↓reduceIte] at hck
    have ⟨hwin1, hwin2⟩ := list_ge_window L a idx hpair (fun p hp => (hpr p hp).1) hno ha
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
    have hpseudo_of_bit : low.bits.testBit E = true → n.Pseudoperfect := fun hbit => by
      obtain ⟨T, hT, hsum⟩ := hlow.2.2 E hE66 hbit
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
      exact hpseudo_of_bit (closed_sound hwin1 hlim hb hs_pos hE66 hE4 hdvd hcl)
    simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hck
    by_cases hk1 : k = 1
    · subst hk1; simp at hck
    · have hk1b : (k == 1) = false := beq_false_of_ne hk1
      simp only [hk1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
      cases L with
      | nil => exact absurd rfl hLne
      | cons p L' =>
        have ⟨hp, hcop_p⟩ := hpr p (by simp)
        have hp_no := hno p (by simp)
        have hap := ha p (by simp)
        have hp_ge := hhead p rfl
        have hidx24 : idx < 24 := by omega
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
          have hL'_no : ∀ q ∈ L', q ≠ 11 ∧ q ≠ 13 := fun q hq => hno q (by simp [hq])
          have hL'_a : ∀ q ∈ L', 1 ≤ a q := fun q hq => ha q (by simp [hq])
          have hL'_head : ∀ q, L'.head? = some q → primeAt (idx + 1) ≤ q := by
            intro q hq
            have hq_mem := List.mem_of_head? hq
            have hpq := (List.pairwise_cons.mp hpair).1 q hq_mem
            exact primeAt_next_of_gt hidx24 (hpr q (by simp [hq_mem])).1
              (hL'_no q hq_mem).1 (hL'_no q hq_mem).2 (hpeq ▸ hpq)
          have hwin' := (list_ge_window L' a (idx + 1) hL'_pair
            (fun q hq => (hpr q (by simp [hq])).1) hL'_no hL'_a (by omega) hL'_head).1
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
              (windowProd (idx + 1) (k - 1)) b (sigma 1 b) low 15 1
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
            hL'_len (by omega) (by omega) hL'_pair hL'_pr hL'_no hL'_a hL'_head
            (fun h => by omega)
            (fun h => ⟨(hk9 (by omega)).2, by omega⟩)
            (Nat.mul_pos hb (pow_pos hp.pos _)) (lowExtend_valid hp hcop_p hlow)
            (by rw [heq_n]; exact hlim) (by rw [heq_n]; exact hab)
            (by rw [heq_n]; exact hprim) (by rw [heq_n]; exact hE66) (by rw [heq_n]; exact hE4)
          rwa [heq_n] at hres
        · by_cases hk9' : k = 9
          · exfalso
            have h7 := (hk9 hk9').1
            simp only [List.head?_cons, Option.some.injEq] at h7
            have hge7 := primeAt_ge_seven idx (Finset.mem_range.mpr (by omega))
            omega
          · by_cases hk8' : k = 8
            · exfalso
              have ⟨h17, hidx1⟩ := hk8 hk8'
              simp only [List.head?_cons, Option.some.injEq] at h17
              have hge17 := primeAt_ge_17 idx (Finset.mem_Ico.mpr ⟨hidx1, by omega⟩)
              omega
            · have hk98b : (k == 9 || k == 8) = false := by
                rw [beq_false_of_ne hk9', beq_false_of_ne hk8']; rfl
              have hck2 := hck.2
              simp only [hk98b, Bool.false_eq_true, ↓reduceIte] at hck2
              have hp_next := primeAt_next_of_gt hidx24 hp hp_no.1 hp_no.2 hpgt
              have hhead' : ∀ q, (p :: L').head? = some q → primeAt (idx + 1) ≤ q := by
                intro q hq
                simp only [List.head?_cons, Option.some.injEq] at hq
                subst hq
                exact hp_next
              exact ih k (idx + 1) b (p :: L') a low hck2 hlen hk hk9le hpair hpr hno ha hhead'
                (fun h => absurd h hk9') (fun h => absurd h hk8') hb hlow hlim hab hprim hE66 hE4

/- Section 5: List helpers -/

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

private lemma prime_ge_17_of_gt_7 {p : ℕ} (hp : p.Prime)
    (hgt : 7 < p) (h11 : p ≠ 11) (h13 : p ≠ 13) : 17 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first
    | exact absurd rfl h11 | exact absurd rfl h13 | exact absurd hp (by decide)

end OMA.Erdos470Card10ThreeSevenSeventeen

open Finset ArithmeticFunction OMA.Erdos470Card10ThreeSevenSeventeen in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro n hn ho ha hpd h3 hcard h9 h5 h7 h11 h13 h17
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
  have hall_no : ∀ p ∈ m3.primeFactors, 7 ≤ p ∧ p ≠ 11 ∧ p ≠ 13 := by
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
    have hnot13 : p ≠ 13 := by rintro rfl; exact h13 hdn
    exact ⟨prime_ge_7_of_ne hpp hnot2 hnot3 hnot5, hnot11, hnot13⟩
  have h7_m3 : 7 ∣ m3 := (show Nat.Coprime 7 3 by decide).dvd_of_dvd_mul_left h7
  have h17_m3 : 17 ∣ m3 := (show Nat.Coprime 17 3 by decide).dvd_of_dvd_mul_left h17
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
  have hL_no : ∀ p ∈ L, p ≠ 11 ∧ p ≠ 13 := fun p hp => (hall_no p ((hL_mem p).mp hp)).2
  have hL_a : ∀ p ∈ L, 1 ≤ m3.factorization p := fun p hp => by
    have hp' := (hL_mem p).mp hp
    exact (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hm30
      (Nat.dvd_of_mem_primeFactors hp')
  have hL_head7_17 : L.head? = some 7 ∧ L.tail.head? = some 17 := by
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
        have hy17 : 17 ≤ y := prime_ge_17_of_gt_7 hy_pr h7y hy_no.1 hy_no.2
        have h17in : 17 ∈ 7 :: y :: ys := hxs ▸ (hL ▸ (hL_mem 17).mpr
          (Nat.mem_primeFactors.mpr ⟨by decide, h17_m3, hm30⟩))
        rcases List.mem_cons.mp h17in with h1 | h2
        · omega
        · rcases List.mem_cons.mp h2 with rfl | hmem
          · rfl
          · exfalso
            have hlt : y < 17 := (List.pairwise_cons.mp hpair'.2).1 17 hmem
            omega
  -- Split on E ≤ 66 vs 67 ≤ E
  by_cases hE66 : sigma 1 (3 * m3) - 2 * (3 * m3) ≤ 66
  · -- Case 1: Small excess
    have hsig3 : sigma 1 3 = 4 := by rw [sigma_one_prime p3]
    have hck := verifySmall_ok
    rw [← hsig3] at hck
    have hres := verifySmall_sound 30 9 0 3 L m3.factorization lowInit hck hL_len (by decide)
      (by decide) hL_pair hL_pr hL_no hL_a
      (fun p hp => by rw [hL_head7_17.1] at hp; simp at hp; subst hp; decide)
      (fun _ => hL_head7_17) (fun h => by omega) (by decide) lowInit_valid
      (by rw [hL_prod]; exact hn)
      (by rw [hL_prod]; exact ha)
      (by rw [hL_prod]; exact hpd)
      (by rw [hL_prod]; exact hE66)
      (by rw [hL_prod]; exact hE4)
    rwa [hL_prod] at hres
  · -- Case 2: Large excess (67 ≤ E)
    have hE67 : 67 ≤ sigma 1 (3 * m3) - 2 * (3 * m3) := by clear * - hE66; omega
    have h3m_lt_2s : 3 * prodPow L m3.factorization < 2 * prodSig L m3.factorization := by
      rw [hL_prod, hL_sig]
      rw [hsig_3m] at hab_n
      clear * - hab_n; omega
    have hpref5 : L.take 5 ∈ valid5List := by
      have h := checkPrefix5_sound 20 0 0 1 1 [] L m3.factorization checkPrefix5_ok (by decide)
        hL_len hL_pair (fun p hp => (hL_pr p hp).1) hL_no hL_a
        (fun p hp => by rw [hL_head7_17.1] at hp; simp at hp; subst hp; decide)
        (fun _ => hL_head7_17) (fun h => by omega) (by decide) (by decide)
        (by simpa using h3m_lt_2s)
      simpa using h
    -- Unpack L = [p1, p2, p3', p4, p5, p6, p7, p8, p9]
    rcases hLeq : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3', _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [hLeq] at hL_len)
    have hget_L := list_get_ge_primeAt L 0 hL_pair (fun p hp => (hL_pr p hp).1) hL_no
      (by rw [hLeq]; simp)
      (fun p hp => by rw [hL_head7_17.1] at hp; simp at hp; subst hp; decide)
    have hv5 : [p1, p2, p3', p4, p5] ∈ valid5List := by simpa [hLeq] using hpref5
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
    have hg1 : 17 ≤ p2 := by have := hget_L 1 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg2 : 19 ≤ p3' := by have := hget_L 2 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg3 : 23 ≤ p4 := by have := hget_L 3 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg4 : 29 ≤ p5 := by have := hget_L 4 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg5 : 31 ≤ p6 := by have := hget_L 5 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg6 : 37 ≤ p7 := by have := hget_L 6 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hg7 : 41 ≤ p8 := by have := hget_L 7 (by simp [hLeq]); simpa [hLeq, primeAt] using this
    have hp6_pr := (hp_mem p6 (by simp)).1
    have hp7_pr := (hp_mem p7 (by simp)).1
    have hp8_pr := (hp_mem p8 (by simp)).1
    have hp9_pr := (hp_mem p9 (by simp)).1
    -- Base b0 = 3 * p1 * p2 * p3' * p4 * p5
    let v5 : List ℕ := [p1, p2, p3', p4, p5]
    let b0list : List ℕ := 3 :: v5
    have hv5_pair : v5.Pairwise (· < ·) := by
      have htake5 : L.take 5 = v5 := by simp [hLeq, v5]
      rw [← htake5]
      exact hL_pair.take
    have hv5_nd : v5.Nodup := hv5_pair.imp Nat.ne_of_lt
    have hb0_nd : b0list.Nodup :=
      (pairwise_lt_cons_of_lt_head (by clear * - hg0; omega) hv5_pair).imp Nat.ne_of_lt
    have hb0_pr : ∀ q ∈ b0list, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact p3
      · exact (hp_mem q (List.mem_append_left [p6, p7, p8, p9] hq')).1
    have hb0_ck : checkBase b0list = true := by
      have hall := List.all_eq_true.mp bases_ok
      exact hall b0list (List.mem_map.mpr ⟨v5, hv5, rfl⟩)
    obtain ⟨hb0_cov, hb0_big, hb0_rat⟩ := checkBase_sound b0list hb0_nd hb0_pr hb0_ck
    set b0 := b0list.prod
    have hb0_eq : b0 = 3 * p1 * p2 * p3' * p4 * p5 := by
      dsimp only [b0, b0list, v5]; simp only [List.prod_cons, List.prod_nil, mul_one]; ring
    have hb0_ge : 4524261 ≤ b0 := by
      rw [hb0_eq]
      have h1 : 3 * 7 * 17 * 19 * 23 * 29 ≤ 3 * p1 * p2 * p3' * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hg0)
          hg1) hg2) hg3) hg4
      exact (by decide : 4524261 ≤ 3 * 7 * 17 * 19 * 23 * 29).trans h1
    -- Subproducts of b0 for lift_extra_powers
    have hb0_sub_cov : ∀ q, q.Prime → q ∣ b0 → q ≠ 3 →
        7 ≤ q ∧ q ≤ 43 ∧ ∃ W0, W0 ∣ b0 ∧ W0.Coprime q ∧ Covers W0.divisors 191 234 := by
      intro q hq hqb0 hq3
      have hqv5 : q ∈ v5 := by
        obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq hqb0
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq p3).mp hqr) hq3
        · have hr_pr : r.Prime := (hp_mem r (List.mem_append_left [p6, p7, p8, p9] hr')).1
          rw [(Nat.prime_dvd_prime_iff_eq hq hr_pr).mp hqr]
          exact hr'
      have hq_bds : 7 ≤ q ∧ q ≤ 43 := by
        have h1 := List.all_eq_true.mp valid5_le43 v5 hv5
        exact decide_eq_true_eq.mp (List.all_eq_true.mp h1 q hqv5)
      let wlist := 3 :: v5.filter (· ≠ q)
      have hw_ck : checkSub wlist = true := by
        have hall := List.all_eq_true.mp subs_ok
        exact hall wlist (List.mem_flatMap.mpr ⟨v5, hv5, List.mem_map.mpr ⟨q, hqv5, rfl⟩⟩)
      have hw_pos : 0 < wlist.prod := by
        refine List.prod_pos fun r hr => ?_
        simp only [wlist, List.mem_cons, List.mem_filter] at hr
        rcases hr with rfl | ⟨hr5, _⟩
        · decide
        · exact (hb0_pr r (by simp [b0list, hr5])).pos
      have hw_cov := checkSub_sound wlist hw_ck hw_pos.ne'
      have hw_dvd : wlist.prod ∣ b0 := by
        refine ⟨q, ?_⟩
        have hmul := mul_filter_ne_prod hv5_nd hqv5
        change (3 :: v5).prod = (3 :: v5.filter (· ≠ q)).prod * q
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
        rcases hr with rfl | ⟨hr5, hrne⟩
        · exact ⟨p3, Ne.symm hq3⟩
        · exact ⟨hb0_pr r (by simp [b0list, hr5]), hrne⟩
      exact ⟨hq_bds.1, hq_bds.2, wlist.prod, hw_dvd, hw_cop, hw_cov⟩
    -- Lift b0 -> m5 = 3 * p1^e1 * p2^e2 * p3'^e3 * p4^e4 * p5^e5
    let m5 := 3 * (p1 ^ m3.factorization p1 * p2 ^ m3.factorization p2 *
      p3' ^ m3.factorization p3' * p4 ^ m3.factorization p4 * p5 ^ m3.factorization p5)
    let t0 := p1 ^ (m3.factorization p1 - 1) * p2 ^ (m3.factorization p2 - 1) *
      p3' ^ (m3.factorization p3' - 1) * p4 ^ (m3.factorization p4 - 1) *
      p5 ^ (m3.factorization p5 - 1)
    have hpow_fac (q : ℕ) (hq : q ∈ [p1, p2, p3', p4, p5, p6, p7, p8, p9]) :
        q * q ^ (m3.factorization q - 1) = q ^ m3.factorization q := by
      have h1 := (hp_mem q hq).2.2
      rw [← pow_succ', Nat.sub_add_cancel h1]
    have hm5_eq : m5 = b0 * t0 := by
      dsimp only [m5, t0]
      rw [hb0_eq]
      calc 3 * (p1 ^ m3.factorization p1 * p2 ^ m3.factorization p2 *
            p3' ^ m3.factorization p3' * p4 ^ m3.factorization p4 * p5 ^ m3.factorization p5)
          = 3 * ((p1 * p1 ^ (m3.factorization p1 - 1)) * (p2 * p2 ^ (m3.factorization p2 - 1)) *
            (p3' * p3' ^ (m3.factorization p3' - 1)) * (p4 * p4 ^ (m3.factorization p4 - 1)) *
            (p5 * p5 ^ (m3.factorization p5 - 1))) := by
            rw [hpow_fac p1 (by simp), hpow_fac p2 (by simp), hpow_fac p3' (by simp),
                hpow_fac p4 (by simp), hpow_fac p5 (by simp)]
        _ = 3 * p1 * p2 * p3' * p4 * p5 *
            (p1 ^ (m3.factorization p1 - 1) * p2 ^ (m3.factorization p2 - 1) *
            p3' ^ (m3.factorization p3' - 1) * p4 ^ (m3.factorization p4 - 1) *
            p5 ^ (m3.factorization p5 - 1)) := by ring
    have ht0_pos : 0 < t0 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (pow_pos (hp_mem p1 (by simp)).1.pos _)
        (pow_pos (hp_mem p2 (by simp)).1.pos _))
        (pow_pos (hp_mem p3' (by simp)).1.pos _))
        (pow_pos (hp_mem p4 (by simp)).1.pos _))
        (pow_pos (hp_mem p5 (by simp)).1.pos _)
    have ht0_pr : ∀ q, q.Prime → q ∣ t0 → q ∣ b0 ∧ q ≠ 3 := by
      intro q hq hqt
      have hdiv_pow (r k : ℕ) (hr : r.Prime) (h : q ∣ r ^ k) : q = r :=
        (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
      dsimp only [t0] at hqt
      repeat' (rcases hq.dvd_mul.mp hqt with hqt | hqt)
      · have hqeq := hdiv_pow p1 _ (hp_mem p1 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hb0_eq]; exact ⟨3 * p2 * p3' * p4 * p5, by ring⟩, by clear * - hg0; omega⟩
      · have hqeq := hdiv_pow p2 _ (hp_mem p2 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hb0_eq]; exact ⟨3 * p1 * p3' * p4 * p5, by ring⟩, by clear * - hg1; omega⟩
      · have hqeq := hdiv_pow p3' _ (hp_mem p3' (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hb0_eq]; exact ⟨3 * p1 * p2 * p4 * p5, by ring⟩, by clear * - hg2; omega⟩
      · have hqeq := hdiv_pow p4 _ (hp_mem p4 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hb0_eq]; exact ⟨3 * p1 * p2 * p3' * p5, by ring⟩, by clear * - hg3; omega⟩
      · have hqeq := hdiv_pow p5 _ (hp_mem p5 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hb0_eq]; exact ⟨3 * p1 * p2 * p3' * p4, by ring⟩, by clear * - hg4; omega⟩
    have hm5_spec : Covers m5.properDivisors 67 (sigma 1 m5 - m5 - 67) ∧
        3770000 ≤ sigma 1 m5 - m5 ∧ m5 ≤ 2 * (sigma 1 m5 - m5) := by
      rw [hm5_eq]
      exact lift_extra_powers b0 hb0_sub_cov t0 ht0_pos ht0_pr hb0_cov hb0_big hb0_rat
    obtain ⟨hc5, hb5, hr5⟩ := hm5_spec
    have hm5_ge : 4524261 ≤ m5 := hb0_ge.trans (by rw [hm5_eq]; exact Nat.le_mul_of_pos_right b0 ht0_pos)
    -- Product factorization of 3 * m3
    set e6 := m3.factorization p6
    set e7 := m3.factorization p7
    set e8 := m3.factorization p8
    set e9 := m3.factorization p9
    have he6 : 1 ≤ e6 := (hp_mem p6 (by simp)).2.2
    have he7 : 1 ≤ e7 := (hp_mem p7 (by simp)).2.2
    have he8 : 1 ≤ e8 := (hp_mem p8 (by simp)).2.2
    have he9 : 1 ≤ e9 := (hp_mem p9 (by simp)).2.2
    have hn_fac : 3 * m3 = m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      have h1 := hL_prod
      rw [hLeq] at h1
      simp only [prodPow, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
      conv_lhs => rw [← h1]
      dsimp only [m5, e6, e7, e8, e9]
      ring
    have hcop_m5 (q : ℕ) (hq : q.Prime) (hgt : p5 < q) : m5.Coprime q := by
      have hcp (r : ℕ) (hr : r.Prime) (hlt : r < q) (k : ℕ) : (r ^ k).Coprime q :=
        ((Nat.coprime_primes hr hq).mpr (Nat.ne_of_lt hlt)).pow_left k
      dsimp only [m5]
      exact ((Nat.coprime_primes p3 hq).mpr (by clear * - hg4 hgt; omega)).mul_left <|
        ((((hcp p1 (hp_mem p1 (by simp)).1 (by clear * - hlt_all hgt; omega) _).mul_left
          (hcp p2 (hp_mem p2 (by simp)).1 (by clear * - hlt_all hgt; omega) _)).mul_left
          (hcp p3' (hp_mem p3' (by simp)).1 (by clear * - hlt_all hgt; omega) _)).mul_left
          (hcp p4 (hp_mem p4 (by simp)).1 (by clear * - hlt_all hgt; omega) _)).mul_left
          (hcp p5 (hp_mem p5 (by simp)).1 hgt _)
    -- Lift m5 -> m6 = m5 * p6 ^ e6
    have hgap6 : 67 * (p6 + 2) ≤ sigma 1 m5 - m5 + 1 := by
      by_contra! hgt
      have hp6_big : 56267 ≤ p6 := by clear * - hgt hb5; omega
      have hle_n : m5 * p6 * p7 * p8 * p9 ≤ 3 * m3 := by
        rw [hn_fac]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
          (Nat.le_self_pow (by omega) p6)) (Nat.le_self_pow (by omega) p7))
          (Nat.le_self_pow (by omega) p8)) (Nat.le_self_pow (by omega) p9)
      have h1 : 4524261 * 56267 * 56267 * 56267 * 56267 ≤ m5 * p6 * p7 * p8 * p9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm5_ge hp6_big)
          (by clear * - hp6_big hlt_all; omega)) (by clear * - hp6_big hlt_all; omega))
          (by clear * - hp6_big hlt_all; omega)
      have hbig : LIMIT ≤ 4524261 * 56267 * 56267 * 56267 * 56267 := by decide
      clear * - hle_n h1 hbig hn; omega
    obtain ⟨hc6, hge6, hr6⟩ := lift_prime_pow hp6_pr (hcop_m5 p6 hp6_pr hlt_all.2.2.2.2.1)
      (by clear * - hg5; omega) he6 hc5 hb5 hr5 hgap6
    have hb6 : 3770000 ≤ sigma 1 (m5 * p6 ^ e6) - m5 * p6 ^ e6 := hb5.trans hge6
    set m6 := m5 * p6 ^ e6
    have hm6_ge : 140252091 ≤ m6 := by
      have h1 : 4524261 * 31 ≤ m5 * p6 ^ e6 :=
        Nat.mul_le_mul hm5_ge (hg5.trans (Nat.le_self_pow (by omega) p6))
      exact (by decide : 140252091 ≤ 4524261 * 31).trans h1
    -- Lift m6 -> m7 = m6 * p7 ^ e7
    have hcop_m67 : m6.Coprime p7 :=
      (hcop_m5 p7 hp7_pr (by clear * - hlt_all; omega)).mul_left
        (((Nat.coprime_primes hp6_pr hp7_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.1)).pow_left e6)
    have hgap7 : 67 * (p7 + 2) ≤ sigma 1 m6 - m6 + 1 := by
      by_contra! hgt
      have hp7_big : 1046656 ≤ p7 := by clear * - hgt hm6_ge hr6; omega
      have hle_n : m6 * p7 * p8 * p9 ≤ 3 * m3 := by
        rw [hn_fac]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
          (Nat.le_self_pow (by omega) p7)) (Nat.le_self_pow (by omega) p8))
          (Nat.le_self_pow (by omega) p9)
      have h1 : 140252091 * 1046656 * 1046656 * 1046656 ≤ m6 * p7 * p8 * p9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm6_ge hp7_big)
          (by clear * - hp7_big hlt_all; omega)) (by clear * - hp7_big hlt_all; omega)
      have hbig : LIMIT ≤ 140252091 * 1046656 * 1046656 * 1046656 := by decide
      clear * - hle_n h1 hbig hn; omega
    obtain ⟨hc7, hge7, hr7⟩ := lift_prime_pow hp7_pr hcop_m67
      (by clear * - hg6; omega) he7 hc6 hb6 hr6 hgap7
    have hb7 : 3770000 ≤ sigma 1 (m6 * p7 ^ e7) - m6 * p7 ^ e7 := hb6.trans hge7
    set m7 := m6 * p7 ^ e7
    have hm7_ge : 5189327367 ≤ m7 := by
      have h1 : 140252091 * 37 ≤ m6 * p7 ^ e7 :=
        Nat.mul_le_mul hm6_ge (hg6.trans (Nat.le_self_pow (by omega) p7))
      exact (by decide : 5189327367 ≤ 140252091 * 37).trans h1
    -- Lift m7 -> m8 = m7 * p8 ^ e8
    have hcop_m78 : m7.Coprime p8 :=
      ((hcop_m5 p8 hp8_pr (by clear * - hlt_all; omega)).mul_left
        (((Nat.coprime_primes hp6_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega))).pow_left e6)).mul_left
        (((Nat.coprime_primes hp7_pr hp8_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.2.1)).pow_left e7)
    have hgap8 : 67 * (p8 + 2) ≤ sigma 1 m7 - m7 + 1 := by
      by_contra! hgt
      have hp8_big : 38726322 ≤ p8 := by clear * - hgt hm7_ge hr7; omega
      have hle_n : m7 * p8 * p9 ≤ 3 * m3 := by
        rw [hn_fac]
        exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.le_self_pow (by omega) p8))
          (Nat.le_self_pow (by omega) p9)
      have h1 : 5189327367 * 38726322 * 38726322 ≤ m7 * p8 * p9 :=
        Nat.mul_le_mul (Nat.mul_le_mul hm7_ge hp8_big) (by clear * - hp8_big hlt_all; omega)
      have hbig : LIMIT ≤ 5189327367 * 38726322 * 38726322 := by decide
      clear * - hle_n h1 hbig hn; omega
    obtain ⟨hc8, hge8, hr8⟩ := lift_prime_pow hp8_pr hcop_m78
      (by clear * - hg7; omega) he8 hc7 hb7 hr7 hgap8
    have hb8 : 3770000 ≤ sigma 1 (m7 * p8 ^ e8) - m7 * p8 ^ e8 := hb7.trans hge8
    set m8 := m7 * p8 ^ e8
    have hm8_ge : 10 ^ 11 ≤ m8 := by
      have h1 : 5189327367 * 41 ≤ m7 * p8 ^ e8 :=
        Nat.mul_le_mul hm7_ge (hg7.trans (Nat.le_self_pow (by omega) p8))
      exact (by decide : 10 ^ 11 ≤ 5189327367 * 41).trans h1
    have hcop_m89 : m8.Coprime p9 :=
      (((hcop_m5 p9 hp9_pr (by clear * - hlt_all; omega)).mul_left
        (((Nat.coprime_primes hp6_pr hp9_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega))).pow_left e6)).mul_left
        (((Nat.coprime_primes hp7_pr hp9_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega))).pow_left e7)).mul_left
        (((Nat.coprime_primes hp8_pr hp9_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.2.2)).pow_left e8)
    rw [hn_fac] at hn ha hpd hE67 hab_n ⊢
    by_cases hp9 : p9 ≤ 1000
    · -- Subcase 2a: p9 ≤ 1000, lift_prime_pow directly to n
      have hgap9 : 67 * (p9 + 2) ≤ sigma 1 m8 - m8 + 1 := by clear * - hp9 hb8; omega
      obtain ⟨hcn, _, _⟩ := lift_prime_pow hp9_pr hcop_m89
        (by clear * - hg7 hlt_all; omega) he9 hc8 hb8 hr8 hgap9
      have hn_ge : 10 ^ 11 ≤ m8 * p9 ^ e9 :=
        hm8_ge.trans (Nat.le_mul_of_pos_right m8 (pow_pos hp9_pr.pos e9))
      have hE_hi : sigma 1 (m8 * p9 ^ e9) - 2 * (m8 * p9 ^ e9) ≤
          sigma 1 (m8 * p9 ^ e9) - m8 * p9 ^ e9 - 67 := by
        clear * - hn_ge hab_n; omega
      obtain ⟨T, hT, hsum⟩ := hcn (sigma 1 (m8 * p9 ^ e9) - 2 * (m8 * p9 ^ e9)) hE67 hE_hi
      exact pseudoOfExcess (by clear * - hn_ge; omega) hT hsum (Nat.add_sub_cancel' hab_n.le).symm
    · -- Subcase 2b: 1001 ≤ p9, apply lift_last_prime
      exact lift_last_prime hp9_pr hcop_m89 he9 (by clear * - hp9; omega) hm8_ge hn ha hpd hc8 hE67
