import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Odd primitive abundant numbers below 10^21 with 10 prime factors, 3 || n, 5,11,13,17 \nmid n, 7 | n

For any odd primitive abundant `n < 10^21` with `n.primeFactors.card = 10`, `3 || n`, `7 | n`,
and `5, 11, 13, 17 \nmid n`, abundancy forces `7 ^ 2 | n`. Let `E = sigma 1 n - 2 * n`. Since
`3 || n` and `n` is odd, `E ≡ 2 [MOD 4]`.

We split into two cases:
1. Small excess `E ≤ 18`: if `E = 10` then `{3, 7}` is an excess witness; otherwise
   `E ∈ {2, 6, 14, 18}`, which is refuted by a 610-node kernel-verified pure-GCD branch-and-bound.
2. Large excess `19 ≤ E`: five elementary abundancy inequalities force the four smallest prime
   factors above `7` to be `19, 23, 29, 31` and the largest prime factor to be `≤ 107`.
   Kernel-verified bitmask and greedy certificates establish subset-sum coverage
   `[19, sigma 1 b0 - b0 - 19]` for `b0 = 3 * 7^2 * 19 * 23 * 29 * 31` and `[86, 193]` for its
   five coprime subproducts. Coprime and same-prime interval lifting extend coverage directly to
   `n.properDivisors`, which contains `E`.
-/

namespace OMA.Erdos470Card10ThreeSeven

open Finset ArithmeticFunction

private abbrev LIMIT : ℕ := 10 ^ 21

/- Section 1: Basic arithmetic and interval-coverage lemmas -/

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    pow_zero] at h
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
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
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

private lemma lift_coprime {A q : ℕ} (hq : q.Prime) (hcop : A.Coprime q) (hqle : q ≤ 107)
    (hcov : Covers A.properDivisors 19 (sigma 1 A - A - 19))
    (hbig : 47000000 ≤ sigma 1 A - A)
    (hrat : A ≤ 2 * (sigma 1 A - A)) :
    Covers (A * q).properDivisors 19 (sigma 1 (A * q) - A * q - 19) ∧
    47000000 ≤ sigma 1 (A * q) - A * q ∧
    A * q ≤ 2 * (sigma 1 (A * q) - A * q) := by
  have hA0 : A ≠ 0 := by
    intro h; subst h; simp at hbig
  set SA := sigma 1 A - A
  have hSA19 : SA - 19 + 19 = SA := by omega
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
  have hS1_cov : Covers (A.properDivisors ∪ A.properDivisors.image (q * ·))
      (19 + q * 19) ((SA - 19) + q * (SA - 19)) :=
    covers_scale_union hdisj hcov hcov hq.pos (by omega) (by omega)
  have hS1_cov2 : Covers (A.properDivisors ∪ A.properDivisors.image (q * ·))
      19 ((SA - 19) + q * (SA - 19)) :=
    covers_union (covers_mono Finset.subset_union_left hcov) hS1_cov
      (by nlinarith only [hbig, hqle, hSA19])
  have hA_nmem : A ∉ A.properDivisors ∪ A.properDivisors.image (q * ·) := by
    simp only [Finset.mem_union, Nat.mem_properDivisors, Finset.mem_image, not_or, not_and,
      not_exists]
    refine ⟨fun _ hlt => lt_irrefl A hlt, fun e _ heq => ?_⟩
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨e, heq.symm⟩ dvd_rfl)
  have hA_le : 19 + A ≤ (SA - 19) + q * (SA - 19) + 1 := by
    have hq2 := hq.two_le
    nlinarith only [hrat, hbig, hq2, hSA19]
  have hAq_cov0 : Covers (A * q).properDivisors 19 (((SA - 19) + q * (SA - 19)) + A) := by
    rw [hpart]
    exact covers_insert hS1_cov2 hA_nmem hA_le
  have hAq_sum : (A * q).properDivisors.sum id = sigma 1 (A * q) - A * q := by
    have := sigma_eq_properSum_add_self (A * q); omega
  have hmid : (A * q).properDivisors.sum id ≤ 2 * (((SA - 19) + q * (SA - 19)) + A) + 1 := by
    rw [hAq_sum, hAq_sig]
    have hq2 := hq.two_le
    nlinarith only [hbig, hq2, hSA19]
  have hAq_cov : Covers (A * q).properDivisors 19 (sigma 1 (A * q) - A * q - 19) := by
    have h := covers_symm hAq_cov0 hmid
    rwa [hAq_sum] at h
  refine ⟨hAq_cov, ?_, ?_⟩
  · rw [hAq_sig]; have := hq.two_le; nlinarith only [hbig, this]
  · rw [hAq_sig]; have := hq.two_le; nlinarith only [hrat, this]

private lemma lift_same_prime {W q v : ℕ} (hW0 : W ≠ 0) (hq : q.Prime) (hcop : W.Coprime q)
    (hq7 : 7 ≤ q) (hqle : q ≤ 107) (hv : 1 ≤ v)
    (hcovA : Covers (W * q ^ v).properDivisors 19 (sigma 1 (W * q ^ v) - W * q ^ v - 19))
    (hbigA : 47000000 ≤ sigma 1 (W * q ^ v) - W * q ^ v)
    (hratA : W * q ^ v ≤ 2 * (sigma 1 (W * q ^ v) - W * q ^ v))
    (hcovW : Covers W.divisors 86 193) :
    Covers (W * q ^ (v + 1)).properDivisors 19 (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) - 19) ∧
    47000000 ≤ sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) ∧
    W * q ^ (v + 1) ≤ 2 * (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1)) := by
  set A := W * q ^ v
  set SA := sigma 1 A - A
  have hSA19 : SA - 19 + 19 = SA := by omega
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
  have hcovW' : Covers W.divisors 86 (86 + q) :=
    covers_subinterval le_rfl (by omega) hcovW
  have hscaled : Covers (W * q ^ (v + 1)).properDivisors
      (86 + q * 19) ((86 + q) + q * (SA - 19)) := by
    rw [hpart]
    exact covers_scale_union hdisj hcovW' hcovA hq.pos (by omega) (by omega)
  have hsubA : A.properDivisors ⊆ (W * q ^ (v + 1)).properDivisors := by
    intro d hd
    obtain ⟨hdA, hdlt⟩ := Nat.mem_properDivisors.mp hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans hdA ⟨q, by dsimp only [A]; rw [pow_succ]; ring⟩, ?_⟩
    have hAq : W * q ^ (v + 1) = A * q := by dsimp only [A]; rw [pow_succ]; ring
    rw [hAq]
    exact lt_of_lt_of_le hdlt (Nat.le_mul_of_pos_right A hq.pos)
  have hcov0 : Covers (W * q ^ (v + 1)).properDivisors 19 ((86 + q) + q * (SA - 19)) :=
    covers_union (covers_mono hsubA hcovA) hscaled (by nlinarith only [hbigA, hqle, hSA19])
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
      2 * ((86 + q) + q * (SA - 19)) + 1 := by
    rw [hsum_eq]
    nlinarith only [hsigW_le, hbigA, hq7, hSA19]
  have hcov_final : Covers (W * q ^ (v + 1)).properDivisors 19
      (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) - 19) := by
    have h := covers_symm hcov0 hmid
    rw [hsum_eq, ← hsig_next] at h
    exact h
  refine ⟨hcov_final, ?_, ?_⟩
  · rw [hsig_next]; nlinarith only [hbigA, hq7]
  · rw [hsig_next]
    have hAq : W * q ^ (v + 1) = q * A := by dsimp only [A]; rw [pow_succ]; ring
    rw [hAq]
    nlinarith only [hratA]

private lemma lift_extra_powers (m0 : ℕ)
    (hsub_cov : ∀ q, q.Prime → q ∣ m0 → q ≠ 3 →
      7 ≤ q ∧ q ≤ 107 ∧ ∃ W0, W0 ∣ m0 ∧ W0.Coprime q ∧ Covers W0.divisors 86 193) :
    ∀ (t : ℕ), 0 < t → (∀ q, q.Prime → q ∣ t → q ∣ m0 ∧ q ≠ 3) →
      Covers m0.properDivisors 19 (sigma 1 m0 - m0 - 19) →
      47000000 ≤ sigma 1 m0 - m0 →
      m0 ≤ 2 * (sigma 1 m0 - m0) →
      Covers (m0 * t).properDivisors 19 (sigma 1 (m0 * t) - m0 * t - 19) ∧
      47000000 ≤ sigma 1 (m0 * t) - m0 * t ∧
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
      have hcovW : Covers W.divisors 86 193 :=
        covers_mono (Nat.divisors_subset_of_dvd hW0 hW0_dvd_W) hcovW0
      rw [hA_eq] at hcov1 hbig1 hrat1
      rw [hAq_eq]
      exact lift_same_prime hW0 hq hcop hq7 hqle hv1 hcov1 hbig1 hrat1 hcovW

/- Section 2: Bitmask and base/subproduct certificates -/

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

private def divListPow : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divListPow rest
    (List.range (e + 1)).flatMap fun k => ds.map (p ^ k * ·)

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

private abbrev BASE_VAL : ℕ := 3 * 7 ^ 2 * 19 * 23 * 29 * 31
private abbrev BASE_SIG : ℕ := 4 * 57 * 20 * 24 * 30 * 32

private def baseFac : List (ℕ × ℕ) :=
  [(3, 1), (7, 2), (19, 1), (23, 1), (29, 1), (31, 1)]

private def checkBase : Bool :=
  let b0 := BASE_VAL
  let tot := BASE_SIG - b0
  let pdivs := sortList ((divListPow baseFac).filter (· < b0))
  let small := pdivs.filter (· ≤ 300)
  let big := pdivs.filter (300 < ·)
  let mask := maskOfList 600 small
  decide (pdivs.Nodup) &&
  pdivs.all (fun d => decide (d < b0 ∧ b0 % d = 0)) &&
  allBitsRange mask 19 582 &&
  match foldGreedy 19 big 600 with
  | none => false
  | some U => decide (tot ≤ 2 * U + 1 ∧ 47000000 ≤ tot ∧ b0 ≤ 2 * tot)

private def checkSub (fac : List (ℕ × ℕ)) (w0 : ℕ) : Bool :=
  let small := sortList ((divListPow fac).filter (· ≤ 200))
  let mask := maskOfList 200 small
  decide (small.Nodup) &&
  small.all (fun d => decide (d ≤ w0 ∧ w0 % d = 0)) &&
  allBitsRange mask 86 108

private def subList7 : List (ℕ × ℕ) := [(3, 1), (19, 1), (23, 1), (29, 1), (31, 1)]
private def subList19 : List (ℕ × ℕ) := [(3, 1), (7, 2), (23, 1), (29, 1), (31, 1)]
private def subList23 : List (ℕ × ℕ) := [(3, 1), (7, 2), (19, 1), (29, 1), (31, 1)]
private def subList29 : List (ℕ × ℕ) := [(3, 1), (7, 2), (19, 1), (23, 1), (31, 1)]
private def subList31 : List (ℕ × ℕ) := [(3, 1), (7, 2), (19, 1), (23, 1), (29, 1)]

set_option maxRecDepth 20000 in
private theorem checkBase_ok : checkBase = true := by decide

private theorem checkSubs_ok :
    checkSub subList7 (3 * 19 * 23 * 29 * 31) = true ∧
    checkSub subList19 (3 * 7 ^ 2 * 23 * 29 * 31) = true ∧
    checkSub subList23 (3 * 7 ^ 2 * 19 * 29 * 31) = true ∧
    checkSub subList29 (3 * 7 ^ 2 * 19 * 23 * 31) = true ∧
    checkSub subList31 (3 * 7 ^ 2 * 19 * 23 * 29) = true := by decide

private lemma sigma_base_val : sigma 1 BASE_VAL = BASE_SIG := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p29 : Nat.Prime 29 := by decide
  have p31 : Nat.Prime 31 := by decide
  have h7sq : sigma 1 (7 ^ 2) = 57 := by
    rw [sigma_one_apply_prime_pow p7]; decide
  dsimp only [BASE_VAL, BASE_SIG]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      sigma_one_prime p3, h7sq, sigma_one_prime p19, sigma_one_prime p23,
      sigma_one_prime p29, sigma_one_prime p31]

private lemma base_cov_spec :
    Covers BASE_VAL.properDivisors 19 (sigma 1 BASE_VAL - BASE_VAL - 19) ∧
    47000000 ≤ sigma 1 BASE_VAL - BASE_VAL ∧
    BASE_VAL ≤ 2 * (sigma 1 BASE_VAL - BASE_VAL) := by
  have hck := checkBase_ok
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  obtain ⟨⟨⟨hpnd, hpdvd⟩, hbits⟩, hfold⟩ := hck
  set pdivs := sortList ((divListPow baseFac).filter (· < BASE_VAL))
  set small := pdivs.filter (· ≤ 300)
  set big := pdivs.filter (300 < ·)
  have hsmall_nd : small.Nodup := hpnd.filter _
  have hbig_nd : big.Nodup := hpnd.filter _
  have hmem_prop : ∀ d ∈ pdivs, d ∈ BASE_VAL.properDivisors := fun d hd => by
    have h1 := hpdvd d hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.2, h1.1⟩
  have hsmall_sub : small.toFinset ⊆ BASE_VAL.properDivisors := fun d hd =>
    hmem_prop d (List.mem_of_mem_filter (List.mem_toFinset.mp hd))
  have hcov_small : Covers small.toFinset 19 600 := by
    intro x hx1 hx2
    have hbit := allBitsRange_sound (maskOfList 600 small) 19 582 hbits x hx1 (by omega)
    exact maskOfList_sound small.toFinset small (fun d hd => List.mem_toFinset.mpr hd)
      hsmall_nd x hx2 hbit
  cases hfg : foldGreedy 19 big 600 with
  | none => rw [hfg] at hfold; simp at hfold
  | some U =>
    rw [hfg] at hfold
    simp only [decide_eq_true_eq] at hfold
    have hcovU : Covers BASE_VAL.properDivisors 19 U :=
      foldGreedy_sound BASE_VAL.properDivisors 19 big small.toFinset 600 U hsmall_sub
        (fun d hd => by
          simp only [big, List.mem_filter, decide_eq_true_eq] at hd
          refine ⟨hmem_prop d hd.1, fun hm => ?_⟩
          have hm' := List.mem_toFinset.mp hm
          simp only [small, List.mem_filter, decide_eq_true_eq] at hm'
          omega)
        hbig_nd hcov_small hfg
    have hsum_eq : BASE_VAL.properDivisors.sum id = sigma 1 BASE_VAL - BASE_VAL := by
      have := sigma_eq_properSum_add_self BASE_VAL; omega
    have hcov := covers_symm hcovU (by rw [hsum_eq, sigma_base_val]; exact hfold.1)
    rw [hsum_eq] at hcov
    rw [sigma_base_val] at hcov ⊢
    exact ⟨hcov, hfold.2.1, hfold.2.2⟩

private lemma checkSub_sound (fac : List (ℕ × ℕ)) (w0 : ℕ) (hw0 : w0 ≠ 0)
    (hck : checkSub fac w0 = true) :
    Covers w0.divisors 86 193 := by
  simp only [checkSub, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  obtain ⟨⟨hsnd, hsdvd⟩, hbits⟩ := hck
  set small := sortList ((divListPow fac).filter (· ≤ 200))
  intro x hx1 hx2
  have hbit := allBitsRange_sound (maskOfList 200 small) 86 108 hbits x hx1 (by omega)
  exact maskOfList_sound w0.divisors small
    (fun d hd => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hsdvd d hd).2, hw0⟩)
    hsnd x (by omega) hbit

/- Section 3: Prime table, window bounds, and exact prime bounds -/

private def primeAt : ℕ → ℕ
  | 0 => 19 | 1 => 23 | 2 => 29 | 3 => 31 | 4 => 37
  | 5 => 41 | 6 => 43 | 7 => 47 | 8 => 53 | 9 => 59
  | 10 => 61 | 11 => 67 | _ => 71

private lemma primeAt_next_of_gt {idx p : ℕ} (hi : idx < 11) (hp : p.Prime)
    (hgt : primeAt idx < p) : primeAt (idx + 1) ≤ p := by
  by_contra! hlt
  have hchk : ∀ i ∈ Finset.range 11, ∀ q ∈ Finset.Ioo (primeAt i) (primeAt (i + 1)), ¬ q.Prime := by
    decide
  exact hchk idx (Finset.mem_range.mpr hi) p (Finset.mem_Ioo.mpr ⟨hgt, hlt⟩) hp

private lemma primeAt_ge_19 : ∀ i ∈ Finset.range 12, 19 ≤ primeAt i := by decide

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

private lemma windowProd_pos (idx k : ℕ) (h : idx + k ≤ 12) : 0 < windowProd idx k := by
  induction k generalizing idx with
  | zero => simp [windowProd]
  | succ k ih =>
    simp only [windowProd]
    have h1 := primeAt_ge_19 idx (Finset.mem_range.mpr (by omega))
    exact Nat.mul_pos (by omega) (ih (idx + 1) (by omega))

private lemma list_ge_window (L : List ℕ) (a : ℕ → ℕ) :
    ∀ idx, L.Pairwise (· < ·) → (∀ p ∈ L, p.Prime) → (∀ p ∈ L, 1 ≤ a p) →
      idx + L.length ≤ 12 → (∀ p, L.head? = some p → primeAt idx ≤ p) →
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
    have h19 := primeAt_ge_19 idx (Finset.mem_range.mpr (by simp only [List.length_cons] at hbound; omega))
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

private lemma prime_ge_19_of_ne {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (h11 : p ≠ 11) (h13 : p ≠ 13) (h17 : p ≠ 17) : 19 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first
    | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h5
    | exact absurd rfl h7 | exact absurd rfl h11 | exact absurd rfl h13
    | exact absurd rfl h17 | exact absurd hp (by decide)

private lemma prime_ge_of_gt_19 {p : ℕ} (hp : p.Prime) (h : 19 < p) : 23 ≤ p := by
  by_contra! hlt; interval_cases p <;> exact absurd hp (by decide)

private lemma prime_ge_of_gt_23 {p : ℕ} (hp : p.Prime) (h : 23 < p) : 29 ≤ p := by
  by_contra! hlt; interval_cases p <;> exact absurd hp (by decide)

private lemma prime_ge_of_gt_29 {p : ℕ} (hp : p.Prime) (h : 29 < p) : 31 ≤ p := by
  by_contra! hlt; interval_cases p; exact absurd hp (by decide)

private lemma prime_ge_of_gt_31 {p : ℕ} (hp : p.Prime) (h : 31 < p) : 37 ≤ p := by
  by_contra! hlt; interval_cases p <;> exact absurd hp (by decide)

private lemma prime_ge_of_gt_37 {p : ℕ} (hp : p.Prime) (h : 37 < p) : 41 ≤ p := by
  by_contra! hlt; interval_cases p <;> exact absurd hp (by decide)

private lemma prime_ge_of_gt_41 {p : ℕ} (hp : p.Prime) (h : 41 < p) : 43 ≤ p := by
  by_contra! hlt; interval_cases p; exact absurd hp (by decide)

private lemma prime_ge_of_gt_43 {p : ℕ} (hp : p.Prime) (h : 43 < p) : 47 ≤ p := by
  by_contra! hlt; interval_cases p <;> exact absurd hp (by decide)

private lemma prime_ge_of_gt_47 {p : ℕ} (hp : p.Prime) (h : 47 < p) : 53 ≤ p := by
  by_contra! hlt; interval_cases p <;> exact absurd hp (by decide)

private lemma prime_le_107_of_lt_109 {p : ℕ} (hp : p.Prime) (h : p < 109) : p ≤ 107 := by
  by_contra! hgt
  have : p = 108 := by omega
  subst this
  exact absurd hp (by decide)

private lemma prod8_contradiction {p1 p2 p3 p4 p5 p6 p7 p8 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ}
    {a : ℕ → ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h1 : 2 ≤ b1 ∧ b1 ≤ p1) (h2 : 2 ≤ b2 ∧ b2 ≤ p2) (h3 : 2 ≤ b3 ∧ b3 ≤ p3) (h4 : 2 ≤ b4 ∧ b4 ≤ p4)
    (h5 : 2 ≤ b5 ∧ b5 ≤ p5) (h6 : 2 ≤ b6 ∧ b6 ≤ p6) (h7 : 2 ≤ b7 ∧ b7 ≤ p7) (h8 : 2 ≤ b8 ∧ b8 ≤ p8)
    (hab : 9 * prodPow [p1, p2, p3, p4, p5, p6, p7, p8] a <
      7 * prodSig [p1, p2, p3, p4, p5, p6, p7, p8] a)
    (harith : 7 * (b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8) ≤
      9 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1) * (b8 - 1))) :
    False := by
  have s1 := sigma_mul_pred_lt_of_le hp1 h1.1 h1.2 (a p1)
  have s2 := sigma_mul_pred_lt_of_le hp2 h2.1 h2.2 (a p2)
  have s3 := sigma_mul_pred_lt_of_le hp3 h3.1 h3.2 (a p3)
  have s4 := sigma_mul_pred_lt_of_le hp4 h4.1 h4.2 (a p4)
  have s5 := sigma_mul_pred_lt_of_le hp5 h5.1 h5.2 (a p5)
  have s6 := sigma_mul_pred_lt_of_le hp6 h6.1 h6.2 (a p6)
  have s7 := sigma_mul_pred_lt_of_le hp7 h7.1 h7.2 (a p7)
  have s8 := sigma_mul_pred_lt_of_le hp8 h8.1 h8.2 (a p8)
  have hmul := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt s1 s2)
      (Nat.mul_lt_mul_of_lt_of_lt s3 s4))
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt s5 s6)
      (Nat.mul_lt_mul_of_lt_of_lt s7 s8))
  set P := prodPow [p1, p2, p3, p4, p5, p6, p7, p8] a
  set S := prodSig [p1, p2, p3, p4, p5, p6, p7, p8] a
  have hprod : S * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1) * (b8 - 1)) <
      P * (b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8) := by
    dsimp only [P, S, prodPow, prodSig]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith only [hmul]
  have hmul1 : 7 * S * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1) * (b8 - 1)) <
      7 * P * (b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8) := by
    have := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 7)
    linarith only [this]
  have hmul2 : 7 * P * (b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8) ≤
      9 * P * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1) * (b8 - 1)) := by
    have := Nat.mul_le_mul_left P harith
    linarith only [this]
  have hlt := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hmul1 hmul2)
  omega

/- Section 4: Pure-GCD small-excess refutation (E in {2, 6, 14, 18}) -/

private def gcdKills (b s : ℕ) : Bool :=
  let g := Nat.gcd (2 * b) s
  (2 % g != 0) && (6 % g != 0) && (14 % g != 0) && (18 % g != 0)

private def checkExps (cont : ℕ → ℕ → Bool) (p mpRem b s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | efuel + 1, pe, se =>
    if LIMIT ≤ b * pe * mpRem then true
    else cont (b * pe) (s * se) && checkExps cont p mpRem b s efuel (pe * p) (se + pe * p)

private def verifySmall : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, k, idx, b, s =>
    if k == 0 then
      let E := s - 2 * b
      (E != 2) && (E != 6) && (E != 14) && (E != 18)
    else if 2 * b ≤ s then true
    else if gcdKills b s then true
    else if idx + k > 12 then false
    else
      let wp := windowProd idx k
      if LIMIT ≤ b * wp then true
      else
        let wpp := windowPredProd idx k
        if s * wp ≤ 2 * b * wpp then true
        else
          let p := primeAt idx
          let mpRem := windowProd (idx + 1) (k - 1)
          checkExps (verifySmall fuel (k - 1) (idx + 1)) p mpRem b s 15 p (1 + p) &&
          verifySmall fuel k (idx + 1) b s

private def verifyE7 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, se7 =>
    if LIMIT ≤ 3 * pe7 * windowProd 0 8 then true
    else verifySmall 20 8 0 (3 * pe7) (4 * se7) &&
         verifyE7 fuel (pe7 * 7) (se7 + pe7 * 7)

private theorem verifyE7_ok : verifyE7 15 49 57 = true := by decide

private lemma checkExps_sound {b s p mpRem : ℕ} {cont : ℕ → ℕ → Bool}
    (hp : p.Prime) (e : ℕ) (hsz : b * p ^ e * mpRem < LIMIT) :
    ∀ {efuel j}, j ≤ e →
      checkExps cont p mpRem b s efuel (p ^ j) (sigma 1 (p ^ j)) = true →
      cont (b * p ^ e) (s * sigma 1 (p ^ e)) = true := by
  intro efuel
  induction efuel with
  | zero => intro _ _ h; simp [checkExps] at h
  | succ efuel ih =>
    intro j hje hck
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
      exact ih (by omega) h2

private lemma verifySmall_sound (fuel : ℕ) :
    ∀ (k idx b : ℕ) (L : List ℕ) (a : ℕ → ℕ),
      verifySmall fuel k idx b (sigma 1 b) = true →
      L.length = k →
      L.Pairwise (· < ·) →
      (∀ p ∈ L, p.Prime ∧ b.Coprime p) →
      (∀ p ∈ L, 1 ≤ a p) →
      (∀ p, L.head? = some p → primeAt idx ≤ p) →
      0 < b →
      b * prodPow L a < LIMIT →
      (b * prodPow L a).Abundant →
      (∀ d ∈ (b * prodPow L a).properDivisors, d.Deficient) →
      (sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a) = 2 ∨
       sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a) = 6 ∨
       sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a) = 14 ∨
       sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a) = 18) →
      False := by
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [verifySmall] at h
  | succ fuel ih =>
    intro k idx b L a hck hlen hpair hpr ha hhead hb hlim hab hprim hE
    set r := prodPow L a
    set n := b * r
    have hcop_br : b.Coprime r := by
      dsimp only [r, prodPow]
      clear ih hck hlen hpair ha hhead hlim hab hprim hE
      induction L with
      | nil => simp
      | cons p L' ihL =>
        rw [List.map_cons, List.prod_cons]
        exact ((hpr p (by simp)).2.pow_right (a p)).mul_right
          (ihL (fun q hq => hpr q (by simp [hq])))
    have hsig_r : sigma 1 r = prodSig L a := by
      dsimp only [r, prodPow, prodSig]
      clear ih hck hlen hhead hlim hab hprim hE hcop_br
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
    have hab_n : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab
    by_cases hk0 : k = 0
    · subst hk0
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hlen
      subst hLnil
      have hr1 : r = 1 := by simp [r, prodPow]
      have hn_eq : n = b := by simp [n, hr1]
      rw [hn_eq] at hE
      simp only [verifySmall, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
        ne_eq] at hck
      rcases hE with hE' | hE' | hE' | hE'
      · exact hck.1.1.1 hE'
      · exact hck.1.1.2 hE'
      · exact hck.1.2 hE'
      · exact hck.2 hE'
    · have hk0b : (k == 0) = false := beq_false_of_ne hk0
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
      simp only [verifySmall, hk0b, Bool.false_eq_true, hnot_def, ↓reduceIte] at hck
      by_cases hgk : gcdKills b (sigma 1 b) = true
      · set g := Nat.gcd (2 * b) (sigma 1 b)
        have hgb : g ∣ 2 * b := Nat.gcd_dvd_left _ _
        have hgs : g ∣ sigma 1 b := Nat.gcd_dvd_right _ _
        have hgE : g ∣ sigma 1 n - 2 * n := by
          have h1 : g ∣ sigma 1 n := dvd_trans hgs (hsig_n ▸ dvd_mul_right _ _)
          have h2 : g ∣ 2 * n := by
            have : 2 * n = 2 * b * r := by dsimp only [n]; ring
            rw [this]; exact dvd_mul_of_dvd_left hgb r
          exact (Nat.dvd_add_right h2).mp (by rwa [Nat.add_sub_cancel' hab_n.le])
        simp only [gcdKills, Bool.and_eq_true, bne_iff_ne, ne_eq] at hgk
        have hmod0 : (sigma 1 n - 2 * n) % g = 0 := Nat.mod_eq_zero_of_dvd hgE
        rcases hE with hE' | hE' | hE' | hE'
        · rw [hE'] at hmod0; exact hgk.1.1.1 hmod0
        · rw [hE'] at hmod0; exact hgk.1.1.2 hmod0
        · rw [hE'] at hmod0; exact hgk.1.2 hmod0
        · rw [hE'] at hmod0; exact hgk.2 hmod0
      simp only [hgk, Bool.false_eq_true, ↓reduceIte] at hck
      by_cases hidx : idx + k > 12
      · simp [hidx] at hck
      simp only [hidx, ↓reduceIte] at hck
      have ⟨hwin1, hwin2⟩ := list_ge_window L a idx hpair (fun p hp => (hpr p hp).1) ha
        (by omega) hhead
      have hwin2' := hwin2 hLne
      rw [hlen] at hwin1 hwin2'
      by_cases hbr1 : LIMIT ≤ b * windowProd idx k
      · have hmul := Nat.mul_le_mul_left b hwin1
        dsimp only [n, r] at hlim
        omega
      simp only [hbr1, ↓reduceIte] at hck
      by_cases hbr2 : sigma 1 b * windowProd idx k ≤ 2 * b * windowPredProd idx k
      · have h1 : sigma 1 n * windowPredProd idx k < sigma 1 b * windowProd idx k * r := by
          rw [hsig_n]
          have hs_pos : 0 < sigma 1 b := by have := sigma_eq_properSum_add_self b; omega
          have hm := Nat.mul_lt_mul_of_pos_left hwin2' hs_pos
          linarith only [hm]
        have h2 : sigma 1 b * windowProd idx k * r ≤ 2 * n * windowPredProd idx k := by
          have hm := Nat.mul_le_mul_right r hbr2
          dsimp only [n]; linarith only [hm]
        have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
        omega
      simp only [hbr2, ↓reduceIte, Bool.and_eq_true] at hck
      cases L with
      | nil => exact absurd rfl hLne
      | cons p L' =>
        have ⟨hp, hcop_p⟩ := hpr p (by simp)
        have hap := ha p (by simp)
        have hp_ge := hhead p rfl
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
            cases L' with
            | nil => simp at hq
            | cons q' L'' =>
              have hidx11 : idx < 11 := by simp only [List.length_cons] at hlen; omega
              have hq_mem := List.mem_of_head? hq
              have hpq := (List.pairwise_cons.mp hpair).1 q hq_mem
              exact primeAt_next_of_gt hidx11 (hpr q (by simp [hq_mem])).1 (hpeq ▸ hpq)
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
              (windowProd (idx + 1) (k - 1)) b (sigma 1 b) 15
              (p ^ 1) (sigma 1 (p ^ 1)) = true := by
            have h0 := hck.1
            rw [hpeq] at h0
            have hs1 : sigma 1 (p ^ 1) = 1 + p := by rw [pow_one, sigma_one_prime hp]; omega
            rw [hs1, pow_one]
            exact h0
          have hv := checkExps_sound hp (a p) hsz hap hce
          have hsig_bp : sigma 1 (b * p ^ a p) = sigma 1 b * sigma 1 (p ^ a p) :=
            isMultiplicative_sigma.map_mul_of_coprime (hcop_p.pow_right (a p))
          rw [← hsig_bp] at hv
          have heq_n : b * p ^ a p * prodPow L' a = n := by
            dsimp only [n, r, prodPow]; rw [List.map_cons, List.prod_cons]; ring
          exact ih (k - 1) (idx + 1) (b * p ^ a p) L' a hv hL'_len hL'_pair hL'_pr hL'_a hL'_head
            (Nat.mul_pos hb (pow_pos hp.pos _))
            (by rw [heq_n]; exact hlim) (by rw [heq_n]; exact hab)
            (by rw [heq_n]; exact hprim) (by rw [heq_n]; exact hE)
        · have hidx11 : idx < 11 := by
            by_contra! h11
            have hck2 := hck.2
            cases fuel with
            | zero => simp [verifySmall] at hck2
            | succ f =>
              have hgt12 : idx + 1 + k > 12 := by simp only [List.length_cons] at hlen; omega
              simp only [verifySmall, hk0b, Bool.false_eq_true, hnot_def, hgk, hgt12,
                ↓reduceIte] at hck2
          have hp_next := primeAt_next_of_gt hidx11 hp hpgt
          have hhead' : ∀ q, (p :: L').head? = some q → primeAt (idx + 1) ≤ q := by
            intro q hq
            simp only [List.head?_cons, Option.some.injEq] at hq
            subst hq
            exact hp_next
          exact ih k (idx + 1) b (p :: L') a hck.2 hlen hpair hpr ha hhead' hb hlim hab hprim hE

private lemma verifyE7_sound (e7 : ℕ) (hsz : 3 * 7 ^ e7 * windowProd 0 8 < LIMIT) :
    ∀ {fuel j}, j ≤ e7 →
      verifyE7 fuel (7 ^ j) (sigma 1 (7 ^ j)) = true →
      verifySmall 20 8 0 (3 * 7 ^ e7) (4 * sigma 1 (7 ^ e7)) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [verifyE7] at h
  | succ fuel ih =>
    intro j hje hck
    simp only [verifyE7] at hck
    have h7 : Nat.Prime 7 := by decide
    have hbp : ¬ LIMIT ≤ 3 * 7 ^ j * windowProd 0 8 := by
      have hpow := Nat.pow_le_pow_right h7.pos hje
      have hle := Nat.mul_le_mul_right (windowProd 0 8) (Nat.mul_le_mul_left 3 hpow)
      omega
    simp only [hbp, ↓reduceIte, Bool.and_eq_true] at hck
    rcases eq_or_lt_of_le hje with rfl | hlt
    · exact hck.1
    · have hpow_next : 7 ^ j * 7 = 7 ^ (j + 1) := (pow_succ 7 j).symm
      have hsig_next : sigma 1 (7 ^ j) + 7 ^ (j + 1) = sigma 1 (7 ^ (j + 1)) := by
        rw [sigma_one_apply_prime_pow h7, sigma_one_apply_prime_pow h7,
            Finset.sum_range_succ (fun x => 7 ^ x) (j + 1)]
      have h2 := hck.2
      rw [hpow_next, hsig_next] at h2
      exact ih (by omega) h2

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

end OMA.Erdos470Card10ThreeSeven

open Finset ArithmeticFunction OMA.Erdos470Card10ThreeSeven in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1.H3 := by
  intro n hn ho ha hpd h3 hcard h9 h5 h7 h11 h13 h17
  have hn0 : n ≠ 0 := ha.pos.ne'
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  obtain ⟨n3, rfl⟩ := h3
  have hn30 : n3 ≠ 0 := fun h => hn0 (by simp [h])
  have hcop3 : Nat.Coprime 3 n3 :=
    p3.coprime_iff_not_dvd.mpr fun h => h9 (by obtain ⟨k, rfl⟩ := h; exact ⟨k, by ring⟩)
  have h7_n3 : 7 ∣ n3 := (show Nat.Coprime 7 3 by decide).dvd_of_dvd_mul_left h7
  let e7 := n3.factorization 7
  let m := n3 / 7 ^ e7
  have he7_pos : 1 ≤ e7 := p7.factorization_pos_of_dvd hn30 h7_n3
  have hm0 : m ≠ 0 := (Nat.ordCompl_pos 7 hn30).ne'
  have hcop7m : m.Coprime 7 := (Nat.coprime_ordCompl p7 hn30).symm
  have hn3_eq : n3 = 7 ^ e7 * m := (Nat.ordProj_mul_ordCompl_eq_self n3 7).symm
  have hcop3m : Nat.Coprime 3 m := hcop3.coprime_dvd_right (hn3_eq ▸ dvd_mul_left m _)
  have hcop37 : Nat.Coprime 3 (7 ^ e7) := (show Nat.Coprime 3 7 by decide).pow_right e7
  have hcop37_m : (3 * 7 ^ e7).Coprime m := hcop3m.mul_left (hcop7m.symm.pow_left e7)
  have hn_eq : 3 * n3 = 3 * 7 ^ e7 * m := by rw [hn3_eq]; ring
  have hsig_n : sigma 1 (3 * n3) = 4 * sigma 1 (7 ^ e7) * sigma 1 m := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop37_m,
        isMultiplicative_sigma.map_mul_of_coprime hcop37, sigma_one_prime p3]
  have hab_n : 2 * (3 * n3) < sigma 1 (3 * n3) := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  have hE4 : (sigma 1 (3 * n3) - 2 * (3 * n3)) % 4 = 2 := by
    obtain ⟨k, hk⟩ := ho
    rw [hsig_n, mul_assoc 4] at hab_n ⊢
    clear * - hk hab_n
    omega
  -- Prime factors of m
  have hpf_n3 : n3.primeFactors = (3 * n3).primeFactors.erase 3 := by
    have h1 : (3 * n3).primeFactors = (3 : ℕ).primeFactors ∪ n3.primeFactors :=
      Nat.primeFactors_mul (by decide) hn30
    have h3m : 3 ∉ n3.primeFactors := fun hm =>
      p3.not_dvd_one (hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hm))
    rw [h1, p3.primeFactors, Finset.singleton_union, Finset.erase_insert h3m]
  have hpf_m : m.primeFactors = n3.primeFactors.erase 7 := by
    have h1 : n3.primeFactors = (7 ^ e7).primeFactors ∪ m.primeFactors := by
      conv_lhs => rw [hn3_eq]
      exact Nat.primeFactors_mul (pow_pos p7.pos _).ne' hm0
    have h7m : 7 ∉ m.primeFactors := fun hm =>
      p7.not_dvd_one (hcop7m.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hm) dvd_rfl)
    rw [h1, Nat.primeFactors_pow _ (by clear * - he7_pos; omega), p7.primeFactors,
        Finset.singleton_union, Finset.erase_insert h7m]
  have hcard_n3 : n3.primeFactors.card = 9 := by
    rw [hpf_n3, Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨p3, dvd_mul_right 3 n3, hn0⟩), hcard]
  have hcard_m : m.primeFactors.card = 8 := by
    rw [hpf_m, Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨p7, h7_n3, hn30⟩), hcard_n3]
  have hall19 : ∀ p ∈ m.primeFactors, 19 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hdn : p ∣ 3 * n3 := dvd_mul_of_dvd_right (hn3_eq ▸ dvd_mul_of_dvd_right hdvd _) 3
    have hnot2 : p ≠ 2 := by
      rintro rfl; exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hdn)
    have hnot3 : p ≠ 3 := by
      rintro rfl; exact p3.not_dvd_one (hcop3m.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hnot5 : p ≠ 5 := by rintro rfl; exact h5 hdn
    have hnot7 : p ≠ 7 := by
      rintro rfl; exact p7.not_dvd_one (hcop7m.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
    have hnot11 : p ≠ 11 := by rintro rfl; exact h11 hdn
    have hnot13 : p ≠ 13 := by rintro rfl; exact h13 hdn
    have hnot17 : p ≠ 17 := by rintro rfl; exact h17 hdn
    exact prime_ge_19_of_ne hpp hnot2 hnot3 hnot5 hnot7 hnot11 hnot13 hnot17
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
  have hL_pr : ∀ p ∈ L, p.Prime ∧ (3 * 7 ^ e7).Coprime p := fun p hp => by
    have hp' := (hL_mem p).mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hge := hall19 p hp'
    exact ⟨hpp, ((Nat.coprime_primes p3 hpp).mpr (by clear * - hge; omega)).mul_left
      (((Nat.coprime_primes p7 hpp).mpr (by clear * - hge; omega)).pow_left e7)⟩
  have hL_a : ∀ p ∈ L, 1 ≤ m.factorization p := fun p hp => by
    have hp' := (hL_mem p).mp hp
    exact (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hm0
      (Nat.dvd_of_mem_primeFactors hp')
  have hL_head : ∀ p, L.head? = some p → primeAt 0 ≤ p := fun p hp => by
    have hmem := (hL_mem p).mp (List.mem_of_head? hp)
    exact hall19 p hmem
  -- Step A: prove 2 ≤ e7
  have he7_ge2 : 2 ≤ e7 := by
    by_contra! hlt
    have he7_1 : e7 = 1 := by clear * - he7_pos hlt; omega
    have hwin := (list_ge_window L m.factorization 0 hL_pair (fun p hp => (hL_pr p hp).1)
      hL_a (by clear * - hL_len; omega) hL_head).2 (by intro h; simp [h] at hL_len)
    rw [hL_len, hL_prod, hL_sig] at hwin
    have hsig7 : sigma 1 (7 ^ e7) = 8 := by rw [he7_1, pow_one, sigma_one_prime p7]
    have hab1 : 21 * m < 16 * sigma 1 m := by
      rw [hsig_n, hn_eq, he7_1, pow_one, sigma_one_prime p7] at hab_n
      clear * - hab_n; omega
    have harith : 16 * windowProd 0 8 ≤ 21 * windowPredProd 0 8 := by decide
    have h1 : 16 * sigma 1 m * windowPredProd 0 8 < 16 * m * windowProd 0 8 := by
      have := Nat.mul_lt_mul_of_pos_left hwin (by decide : 0 < 16)
      linarith only [this]
    have h2 : 16 * m * windowProd 0 8 ≤ 21 * m * windowPredProd 0 8 := by
      have := Nat.mul_le_mul_left m harith
      linarith only [this]
    have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
    clear * - hab1 h3; omega
  -- Split on E ≤ 18 vs 19 ≤ E
  by_cases hE18 : sigma 1 (3 * n3) - 2 * (3 * n3) ≤ 18
  · -- Case 1: E ≤ 18
    have hEcases : sigma 1 (3 * n3) - 2 * (3 * n3) = 10 ∨
        (sigma 1 (3 * n3) - 2 * (3 * n3) = 2 ∨ sigma 1 (3 * n3) - 2 * (3 * n3) = 6 ∨
         sigma 1 (3 * n3) - 2 * (3 * n3) = 14 ∨ sigma 1 (3 * n3) - 2 * (3 * n3) = 18) := by
      clear * - hE18 hE4; omega
    rcases hEcases with hE10 | hEbad
    · -- E = 10: {3, 7} ⊆ (3 * n3).properDivisors sums to 10
      have hge147 : 147 ≤ 3 * n3 := by
        have h7_49 : 49 ≤ 7 ^ e7 := (show 49 = 7 ^ 2 by decide) ▸ Nat.pow_le_pow_right p7.pos he7_ge2
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        rw [hn_eq]; nlinarith only [h7_49, hm_pos]
      have hsub10 : ({3, 7} : Finset ℕ) ⊆ (3 * n3).properDivisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right 3 n3, by clear * - hge147; omega⟩
        · exact Nat.mem_properDivisors.mpr ⟨h7, by clear * - hge147; omega⟩
      have hsum10 : ({3, 7} : Finset ℕ).sum id = 10 := by decide
      exact pseudoOfExcess (Nat.pos_of_ne_zero hn0) hsub10 hsum10
        (by rw [← hE10]; exact (Nat.add_sub_cancel' hab_n.le).symm)
    · -- E in {2, 6, 14, 18}: refuted by pure-GCD branch-and-bound
      exfalso
      have hwin1 := (list_ge_window L m.factorization 0 hL_pair (fun p hp => (hL_pr p hp).1)
        hL_a (by clear * - hL_len; omega) hL_head).1
      rw [hL_len, hL_prod] at hwin1
      have hsz : 3 * 7 ^ e7 * windowProd 0 8 < LIMIT := by
        have hmul := Nat.mul_le_mul_left (3 * 7 ^ e7) hwin1
        rw [← hn_eq] at hmul
        exact lt_of_le_of_lt hmul hn
      have h7sq_sig : sigma 1 (7 ^ 2) = 57 := by rw [sigma_one_apply_prime_pow p7]; decide
      have hv0 : verifyE7 15 (7 ^ 2) (sigma 1 (7 ^ 2)) = true := by
        rw [h7sq_sig]; exact verifyE7_ok
      have hv := verifyE7_sound e7 hsz he7_ge2 hv0
      have hsig_37 : sigma 1 (3 * 7 ^ e7) = 4 * sigma 1 (7 ^ e7) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop37, sigma_one_prime p3]
      rw [← hsig_37] at hv
      have hprod_eq : 3 * 7 ^ e7 * prodPow L m.factorization = 3 * n3 := by
        rw [hL_prod, hn_eq]
      exact verifySmall_sound 20 8 0 (3 * 7 ^ e7) L m.factorization hv hL_len hL_pair hL_pr hL_a
        hL_head (Nat.mul_pos (by decide) (pow_pos p7.pos _))
        (by rw [hprod_eq]; exact hn) (by rw [hprod_eq]; exact ha)
        (by rw [hprod_eq]; exact hpd) (by rw [hprod_eq]; exact hEbad)
  · -- Case 2: 19 ≤ E
    have hE19 : 19 ≤ sigma 1 (3 * n3) - 2 * (3 * n3) := by clear * - hE18; omega
    -- Bound 9 * prodPow L a < 7 * prodSig L a
    have h9_7 : 9 * prodPow L m.factorization < 7 * prodSig L m.factorization := by
      rw [hL_prod, hL_sig]
      have h7lt : sigma 1 (7 ^ e7) * 6 < 7 ^ e7 * 7 := sigma_prime_pow_mul_pred_lt p7 e7
      have hm_sig_pos : 0 < sigma 1 m := by have := sigma_eq_properSum_add_self m; omega
      have h1 : 2 * (3 * 7 ^ e7 * m) * 6 < 4 * (sigma 1 (7 ^ e7) * 6) * sigma 1 m := by
        rw [hsig_n, hn_eq] at hab_n
        have := Nat.mul_lt_mul_of_pos_right hab_n (by decide : 0 < 6)
        linarith only [this]
      have h2 : 4 * (sigma 1 (7 ^ e7) * 6) * sigma 1 m < 4 * (7 ^ e7 * 7) * sigma 1 m := by
        have := Nat.mul_lt_mul_of_pos_left h7lt (by decide : 0 < 4)
        exact Nat.mul_lt_mul_of_pos_right this hm_sig_pos
      have h3 : 9 * m * (4 * 7 ^ e7) < 7 * sigma 1 m * (4 * 7 ^ e7) := by
        have := lt_trans h1 h2
        linarith only [this]
      exact Nat.lt_of_mul_lt_mul_right h3
    -- Unpack L = [p1, p2, p3', p4, p5, p6, p7', p8]
    rcases hLeq : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3', _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7', _ | ⟨p8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [hLeq] at hL_len)
    have hL_pair' : [p1, p2, p3', p4, p5, p6, p7', p8].Pairwise (· < ·) := hLeq ▸ hL_pair
    have hlt_all : p1 < p2 ∧ p2 < p3' ∧ p3' < p4 ∧ p4 < p5 ∧ p5 < p6 ∧ p6 < p7' ∧ p7' < p8 := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hL_pair'
      exact ⟨hL_pair'.1.1, hL_pair'.2.1.1, hL_pair'.2.2.1.1, hL_pair'.2.2.2.1.1,
        hL_pair'.2.2.2.2.1.1, hL_pair'.2.2.2.2.2.1.1, hL_pair'.2.2.2.2.2.2.1⟩
    have hp_mem : ∀ q ∈ [p1, p2, p3', p4, p5, p6, p7', p8],
        q.Prime ∧ (3 * 7 ^ e7).Coprime q ∧ 1 ≤ m.factorization q := fun q hq => by
      have hqL : q ∈ L := hLeq ▸ hq
      exact ⟨(hL_pr q hqL).1, (hL_pr q hqL).2, hL_a q hqL⟩
    have hp1_pr := (hp_mem p1 (by simp)).1
    have hp2_pr := (hp_mem p2 (by simp)).1
    have hp3_pr := (hp_mem p3' (by simp)).1
    have hp4_pr := (hp_mem p4 (by simp)).1
    have hp5_pr := (hp_mem p5 (by simp)).1
    have hp6_pr := (hp_mem p6 (by simp)).1
    have hp7_pr := (hp_mem p7' (by simp)).1
    have hp8_pr := (hp_mem p8 (by simp)).1
    rw [hLeq] at h9_7
    -- Deduce p1 = 19, p2 = 23, p3' = 29, p4 = 31, and p8 ≤ 107
    have hp1_ge : 19 ≤ p1 := hL_head p1 (by simp [hLeq])
    have hp1_eq : p1 = 19 := by
      by_contra hne
      have g1 : 23 ≤ p1 := prime_ge_of_gt_19 hp1_pr (by clear * - hp1_ge hne; omega)
      have g2 : 29 ≤ p2 := prime_ge_of_gt_23 hp2_pr (by clear * - g1 hlt_all; omega)
      have g3 : 31 ≤ p3' := prime_ge_of_gt_29 hp3_pr (by clear * - g2 hlt_all; omega)
      have g4 : 37 ≤ p4 := prime_ge_of_gt_31 hp4_pr (by clear * - g3 hlt_all; omega)
      have g5 : 41 ≤ p5 := prime_ge_of_gt_37 hp5_pr (by clear * - g4 hlt_all; omega)
      have g6 : 43 ≤ p6 := prime_ge_of_gt_41 hp6_pr (by clear * - g5 hlt_all; omega)
      have g7 : 47 ≤ p7' := prime_ge_of_gt_43 hp7_pr (by clear * - g6 hlt_all; omega)
      have g8 : 53 ≤ p8 := prime_ge_of_gt_47 hp8_pr (by clear * - g7 hlt_all; omega)
      exact prod8_contradiction hp1_pr hp2_pr hp3_pr hp4_pr hp5_pr hp6_pr hp7_pr hp8_pr
        ⟨by decide, g1⟩ ⟨by decide, g2⟩ ⟨by decide, g3⟩ ⟨by decide, g4⟩
        ⟨by decide, g5⟩ ⟨by decide, g6⟩ ⟨by decide, g7⟩ ⟨by decide, g8⟩ h9_7 (by decide)
    have hp2_ge : 23 ≤ p2 := prime_ge_of_gt_19 hp2_pr (by clear * - hp1_eq hlt_all; omega)
    have hp2_eq : p2 = 23 := by
      by_contra hne
      have g2 : 29 ≤ p2 := prime_ge_of_gt_23 hp2_pr (by clear * - hp2_ge hne; omega)
      have g3 : 31 ≤ p3' := prime_ge_of_gt_29 hp3_pr (by clear * - g2 hlt_all; omega)
      have g4 : 37 ≤ p4 := prime_ge_of_gt_31 hp4_pr (by clear * - g3 hlt_all; omega)
      have g5 : 41 ≤ p5 := prime_ge_of_gt_37 hp5_pr (by clear * - g4 hlt_all; omega)
      have g6 : 43 ≤ p6 := prime_ge_of_gt_41 hp6_pr (by clear * - g5 hlt_all; omega)
      have g7 : 47 ≤ p7' := prime_ge_of_gt_43 hp7_pr (by clear * - g6 hlt_all; omega)
      have g8 : 53 ≤ p8 := prime_ge_of_gt_47 hp8_pr (by clear * - g7 hlt_all; omega)
      exact prod8_contradiction hp1_pr hp2_pr hp3_pr hp4_pr hp5_pr hp6_pr hp7_pr hp8_pr
        ⟨by decide, hp1_ge⟩ ⟨by decide, g2⟩ ⟨by decide, g3⟩ ⟨by decide, g4⟩
        ⟨by decide, g5⟩ ⟨by decide, g6⟩ ⟨by decide, g7⟩ ⟨by decide, g8⟩ h9_7 (by decide)
    have hp3_ge : 29 ≤ p3' := prime_ge_of_gt_23 hp3_pr (by clear * - hp2_eq hlt_all; omega)
    have hp3_eq : p3' = 29 := by
      by_contra hne
      have g3 : 31 ≤ p3' := prime_ge_of_gt_29 hp3_pr (by clear * - hp3_ge hne; omega)
      have g4 : 37 ≤ p4 := prime_ge_of_gt_31 hp4_pr (by clear * - g3 hlt_all; omega)
      have g5 : 41 ≤ p5 := prime_ge_of_gt_37 hp5_pr (by clear * - g4 hlt_all; omega)
      have g6 : 43 ≤ p6 := prime_ge_of_gt_41 hp6_pr (by clear * - g5 hlt_all; omega)
      have g7 : 47 ≤ p7' := prime_ge_of_gt_43 hp7_pr (by clear * - g6 hlt_all; omega)
      have g8 : 53 ≤ p8 := prime_ge_of_gt_47 hp8_pr (by clear * - g7 hlt_all; omega)
      exact prod8_contradiction hp1_pr hp2_pr hp3_pr hp4_pr hp5_pr hp6_pr hp7_pr hp8_pr
        ⟨by decide, hp1_ge⟩ ⟨by decide, hp2_ge⟩ ⟨by decide, g3⟩ ⟨by decide, g4⟩
        ⟨by decide, g5⟩ ⟨by decide, g6⟩ ⟨by decide, g7⟩ ⟨by decide, g8⟩ h9_7 (by decide)
    have hp4_ge : 31 ≤ p4 := prime_ge_of_gt_29 hp4_pr (by clear * - hp3_eq hlt_all; omega)
    have hp4_eq : p4 = 31 := by
      by_contra hne
      have g4 : 37 ≤ p4 := prime_ge_of_gt_31 hp4_pr (by clear * - hp4_ge hne; omega)
      have g5 : 41 ≤ p5 := prime_ge_of_gt_37 hp5_pr (by clear * - g4 hlt_all; omega)
      have g6 : 43 ≤ p6 := prime_ge_of_gt_41 hp6_pr (by clear * - g5 hlt_all; omega)
      have g7 : 47 ≤ p7' := prime_ge_of_gt_43 hp7_pr (by clear * - g6 hlt_all; omega)
      have g8 : 53 ≤ p8 := prime_ge_of_gt_47 hp8_pr (by clear * - g7 hlt_all; omega)
      exact prod8_contradiction hp1_pr hp2_pr hp3_pr hp4_pr hp5_pr hp6_pr hp7_pr hp8_pr
        ⟨by decide, hp1_ge⟩ ⟨by decide, hp2_ge⟩ ⟨by decide, hp3_ge⟩ ⟨by decide, g4⟩
        ⟨by decide, g5⟩ ⟨by decide, g6⟩ ⟨by decide, g7⟩ ⟨by decide, g8⟩ h9_7 (by decide)
    have hp5_ge : 37 ≤ p5 := prime_ge_of_gt_31 hp5_pr (by clear * - hp4_eq hlt_all; omega)
    have hp6_ge : 41 ≤ p6 := prime_ge_of_gt_37 hp6_pr (by clear * - hp5_ge hlt_all; omega)
    have hp7_ge : 43 ≤ p7' := prime_ge_of_gt_41 hp7_pr (by clear * - hp6_ge hlt_all; omega)
    have hp8_le : p8 ≤ 107 := by
      refine prime_le_107_of_lt_109 hp8_pr ?_
      by_contra! g8
      exact prod8_contradiction hp1_pr hp2_pr hp3_pr hp4_pr hp5_pr hp6_pr hp7_pr hp8_pr
        ⟨by decide, hp1_ge⟩ ⟨by decide, hp2_ge⟩ ⟨by decide, hp3_ge⟩ ⟨by decide, hp4_ge⟩
        ⟨by decide, hp5_ge⟩ ⟨by decide, hp6_ge⟩ ⟨by decide, hp7_ge⟩ ⟨by decide, g8⟩ h9_7 (by decide)
    subst hp1_eq hp2_eq hp3_eq hp4_eq
    -- Lift BASE_VAL -> m0 = BASE_VAL * p5 * p6 * p7' * p8
    obtain ⟨hb0_cov, hb0_big, hb0_rat⟩ := base_cov_spec
    have hcop_base (q : ℕ) (hq : q.Prime) (hq37 : 37 ≤ q) : BASE_VAL.Coprime q := by
      have hcp (r : ℕ) (hr : r.Prime) (hlt : r < q) : r.Coprime q :=
        (Nat.coprime_primes hr hq).mpr (Nat.ne_of_lt hlt)
      dsimp only [BASE_VAL]
      exact (((((hcp 3 p3 (by clear * - hq37; omega)).mul_left
        ((hcp 7 p7 (by clear * - hq37; omega)).pow_left 2)).mul_left
        (hcp 19 (by decide) (by clear * - hq37; omega))).mul_left
        (hcp 23 (by decide) (by clear * - hq37; omega))).mul_left
        (hcp 29 (by decide) (by clear * - hq37; omega))).mul_left
        (hcp 31 (by decide) (by clear * - hq37; omega))
    obtain ⟨hc5, hb5, hr5⟩ := lift_coprime hp5_pr (hcop_base p5 hp5_pr hp5_ge)
      (by clear * - hlt_all hp8_le; omega) hb0_cov hb0_big hb0_rat
    have hcop56 : (BASE_VAL * p5).Coprime p6 :=
      (hcop_base p6 hp6_pr (by clear * - hp6_ge; omega)).mul_left
        ((Nat.coprime_primes hp5_pr hp6_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.1))
    obtain ⟨hc6, hb6, hr6⟩ := lift_coprime hp6_pr hcop56
      (by clear * - hlt_all hp8_le; omega) hc5 hb5 hr5
    have hcop67 : (BASE_VAL * p5 * p6).Coprime p7' :=
      ((hcop_base p7' hp7_pr (by clear * - hp7_ge; omega)).mul_left
        ((Nat.coprime_primes hp5_pr hp7_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp6_pr hp7_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.1))
    obtain ⟨hc7, hb7, hr7⟩ := lift_coprime hp7_pr hcop67
      (by clear * - hlt_all hp8_le; omega) hc6 hb6 hr6
    have hcop78 : (BASE_VAL * p5 * p6 * p7').Coprime p8 :=
      (((hcop_base p8 hp8_pr (by clear * - hp7_ge hlt_all; omega)).mul_left
        ((Nat.coprime_primes hp5_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp6_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp7_pr hp8_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.2))
    obtain ⟨hc8, hb8, hr8⟩ := lift_coprime hp8_pr hcop78 hp8_le hc7 hb7 hr7
    set m0 := BASE_VAL * p5 * p6 * p7' * p8
    have hm0_list : m0 = ([3, 7, 7, 19, 23, 29, 31, p5, p6, p7', p8] : List ℕ).prod := by
      dsimp only [m0, BASE_VAL]; simp only [List.prod_cons, List.prod_nil, mul_one]; ring
    -- Subproduct coverage for every prime q | m0, q ≠ 3
    have hm0_sub_cov : ∀ q, q.Prime → q ∣ m0 → q ≠ 3 →
        7 ≤ q ∧ q ≤ 107 ∧ ∃ W0, W0 ∣ m0 ∧ W0.Coprime q ∧ Covers W0.divisors 86 193 := by
      intro q hq hqm0 hq3
      obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq (hm0_list ▸ hqm0)
      have hsub_all := checkSubs_ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr5 | hr6 | hr7 | hr8
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq p3).mp hqr) hq3
      · have hq7 : q = 7 := (Nat.prime_dvd_prime_iff_eq hq p7).mp hqr
        subst hq7
        refine ⟨by decide, by decide, 3 * 19 * 23 * 29 * 31, ?_, by decide,
          checkSub_sound subList7 _ (by decide) hsub_all.1⟩
        exact ⟨7 ^ 2 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩
      · have hq7 : q = 7 := (Nat.prime_dvd_prime_iff_eq hq p7).mp hqr
        subst hq7
        refine ⟨by decide, by decide, 3 * 19 * 23 * 29 * 31, ?_, by decide,
          checkSub_sound subList7 _ (by decide) hsub_all.1⟩
        exact ⟨7 ^ 2 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩
      · have hq19 : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqr
        subst hq19
        refine ⟨by decide, by decide, 3 * 7 ^ 2 * 23 * 29 * 31, ?_, by decide,
          checkSub_sound subList19 _ (by decide) hsub_all.2.1⟩
        exact ⟨19 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩
      · have hq23 : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqr
        subst hq23
        refine ⟨by decide, by decide, 3 * 7 ^ 2 * 19 * 29 * 31, ?_, by decide,
          checkSub_sound subList23 _ (by decide) hsub_all.2.2.1⟩
        exact ⟨23 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩
      · have hq29 : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqr
        subst hq29
        refine ⟨by decide, by decide, 3 * 7 ^ 2 * 19 * 23 * 31, ?_, by decide,
          checkSub_sound subList29 _ (by decide) hsub_all.2.2.2.1⟩
        exact ⟨29 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩
      · have hq31 : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqr
        subst hq31
        refine ⟨by decide, by decide, 3 * 7 ^ 2 * 19 * 23 * 29, ?_, by decide,
          checkSub_sound subList31 _ (by decide) hsub_all.2.2.2.2⟩
        exact ⟨31 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩
      · rw [hr5] at hqr
        have hqeq : q = p5 := (Nat.prime_dvd_prime_iff_eq hq hp5_pr).mp hqr
        rw [hqeq]
        refine ⟨by clear * - hp5_ge; omega, by clear * - hlt_all hp8_le; omega, BASE_VAL,
          ⟨p5 * p6 * p7' * p8, by dsimp only [m0]; ring⟩, hcop_base p5 hp5_pr hp5_ge,
          covers_subinterval (by decide) (by clear * - hb0_big; omega)
            (covers_mono Nat.properDivisors_subset_divisors hb0_cov)⟩
      · rw [hr6] at hqr
        have hqeq : q = p6 := (Nat.prime_dvd_prime_iff_eq hq hp6_pr).mp hqr
        rw [hqeq]
        refine ⟨by clear * - hp6_ge; omega, by clear * - hlt_all hp8_le; omega, BASE_VAL,
          ⟨p5 * p6 * p7' * p8, by dsimp only [m0]; ring⟩,
          hcop_base p6 hp6_pr (by clear * - hp6_ge; omega),
          covers_subinterval (by decide) (by clear * - hb0_big; omega)
            (covers_mono Nat.properDivisors_subset_divisors hb0_cov)⟩
      · rw [hr7] at hqr
        have hqeq : q = p7' := (Nat.prime_dvd_prime_iff_eq hq hp7_pr).mp hqr
        rw [hqeq]
        refine ⟨by clear * - hp7_ge; omega, by clear * - hlt_all hp8_le; omega, BASE_VAL,
          ⟨p5 * p6 * p7' * p8, by dsimp only [m0]; ring⟩,
          hcop_base p7' hp7_pr (by clear * - hp7_ge; omega),
          covers_subinterval (by decide) (by clear * - hb0_big; omega)
            (covers_mono Nat.properDivisors_subset_divisors hb0_cov)⟩
      · rw [hr8] at hqr
        have hqeq : q = p8 := (Nat.prime_dvd_prime_iff_eq hq hp8_pr).mp hqr
        rw [hqeq]
        refine ⟨by clear * - hp7_ge hlt_all; omega, hp8_le, BASE_VAL,
          ⟨p5 * p6 * p7' * p8, by dsimp only [m0]; ring⟩,
          hcop_base p8 hp8_pr (by clear * - hp7_ge hlt_all; omega),
          covers_subinterval (by decide) (by clear * - hb0_big; omega)
            (covers_mono Nat.properDivisors_subset_divisors hb0_cov)⟩
    -- Write 3 * n3 = m0 * t and lift through extra prime powers
    let t := 7 ^ (e7 - 2) * 19 ^ (m.factorization 19 - 1) * 23 ^ (m.factorization 23 - 1) *
      29 ^ (m.factorization 29 - 1) * 31 ^ (m.factorization 31 - 1) *
      p5 ^ (m.factorization p5 - 1) * p6 ^ (m.factorization p6 - 1) *
      p7' ^ (m.factorization p7' - 1) * p8 ^ (m.factorization p8 - 1)
    have hn_eq_m0t : 3 * n3 = m0 * t := by
      have hm_eq := hL_prod
      rw [hLeq] at hm_eq
      simp only [prodPow, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hm_eq
      have hpow (q : ℕ) (hq : q ∈ [19, 23, 29, 31, p5, p6, p7', p8]) :
          q * q ^ (m.factorization q - 1) = q ^ m.factorization q := by
        have h1 := (hp_mem q hq).2.2
        rw [← pow_succ', Nat.sub_add_cancel h1]
      have hpow7 : 7 ^ 2 * 7 ^ (e7 - 2) = 7 ^ e7 := by
        rw [← pow_add, Nat.add_sub_cancel' he7_ge2]
      conv_lhs => rw [hn_eq, ← hm_eq]
      dsimp only [m0, BASE_VAL, t]
      calc 3 * 7 ^ e7 * (19 ^ m.factorization 19 * (23 ^ m.factorization 23 *
            (29 ^ m.factorization 29 * (31 ^ m.factorization 31 *
            (p5 ^ m.factorization p5 * (p6 ^ m.factorization p6 *
            (p7' ^ m.factorization p7' * p8 ^ m.factorization p8)))))))
          = 3 * (7 ^ 2 * 7 ^ (e7 - 2)) *
            ((19 * 19 ^ (m.factorization 19 - 1)) * ((23 * 23 ^ (m.factorization 23 - 1)) *
            ((29 * 29 ^ (m.factorization 29 - 1)) * ((31 * 31 ^ (m.factorization 31 - 1)) *
            ((p5 * p5 ^ (m.factorization p5 - 1)) * ((p6 * p6 ^ (m.factorization p6 - 1)) *
            ((p7' * p7' ^ (m.factorization p7' - 1)) * (p8 * p8 ^ (m.factorization p8 - 1))))))))) := by
            rw [hpow7, hpow 19 (by simp), hpow 23 (by simp), hpow 29 (by simp), hpow 31 (by simp),
                hpow p5 (by simp), hpow p6 (by simp), hpow p7' (by simp), hpow p8 (by simp)]
        _ = _ := by ring
    have ht_pos : 0 < t :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (pow_pos p7.pos _) (pow_pos (by decide : 0 < 19) _))
          (pow_pos (by decide : 0 < 23) _))
          (pow_pos (by decide : 0 < 29) _))
          (pow_pos (by decide : 0 < 31) _))
          (pow_pos hp5_pr.pos _))
          (pow_pos hp6_pr.pos _))
          (pow_pos hp7_pr.pos _))
          (pow_pos hp8_pr.pos _)
    have ht_pr : ∀ q, q.Prime → q ∣ t → q ∣ m0 ∧ q ≠ 3 := by
      intro q hq hqt
      have hdiv_pow (r k : ℕ) (hr : r.Prime) (h : q ∣ r ^ k) : q = r :=
        (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
      dsimp only [t] at hqt
      repeat' (rcases hq.dvd_mul.mp hqt with hqt | hqt)
      · rw [hdiv_pow 7 _ p7 hqt]
        exact ⟨⟨3 * 7 * 19 * 23 * 29 * 31 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩, by decide⟩
      · rw [hdiv_pow 19 _ (by decide) hqt]
        exact ⟨⟨3 * 7 ^ 2 * 23 * 29 * 31 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩, by decide⟩
      · rw [hdiv_pow 23 _ (by decide) hqt]
        exact ⟨⟨3 * 7 ^ 2 * 19 * 29 * 31 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩, by decide⟩
      · rw [hdiv_pow 29 _ (by decide) hqt]
        exact ⟨⟨3 * 7 ^ 2 * 19 * 23 * 31 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩, by decide⟩
      · rw [hdiv_pow 31 _ (by decide) hqt]
        exact ⟨⟨3 * 7 ^ 2 * 19 * 23 * 29 * p5 * p6 * p7' * p8, by dsimp only [m0, BASE_VAL]; ring⟩, by decide⟩
      · rw [hdiv_pow p5 _ hp5_pr hqt]
        exact ⟨⟨BASE_VAL * p6 * p7' * p8, by dsimp only [m0]; ring⟩, by clear * - hp5_ge; omega⟩
      · rw [hdiv_pow p6 _ hp6_pr hqt]
        exact ⟨⟨BASE_VAL * p5 * p7' * p8, by dsimp only [m0]; ring⟩, by clear * - hp6_ge; omega⟩
      · rw [hdiv_pow p7' _ hp7_pr hqt]
        exact ⟨⟨BASE_VAL * p5 * p6 * p8, by dsimp only [m0]; ring⟩, by clear * - hp7_ge; omega⟩
      · rw [hdiv_pow p8 _ hp8_pr hqt]
        exact ⟨⟨BASE_VAL * p5 * p6 * p7', by dsimp only [m0]; ring⟩, by clear * - hp7_ge hlt_all; omega⟩
    have hcov_n : Covers (3 * n3).properDivisors 19 (sigma 1 (3 * n3) - 3 * n3 - 19) := by
      rw [hn_eq_m0t]
      exact (lift_extra_powers m0 hm0_sub_cov t ht_pos ht_pr hc8 hb8 hr8).1
    have hn_ge19 : 19 ≤ 3 * n3 := by
      rw [hn_eq_m0t]
      have h1 : BASE_VAL ≤ m0 := by
        dsimp only [m0]
        have hpos : 0 < p5 * p6 * p7' * p8 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp5_pr.pos hp6_pr.pos) hp7_pr.pos) hp8_pr.pos
        calc BASE_VAL = BASE_VAL * 1 := (mul_one _).symm
          _ ≤ BASE_VAL * (p5 * p6 * p7' * p8) := Nat.mul_le_mul_left _ hpos
          _ = BASE_VAL * p5 * p6 * p7' * p8 := by ring
      have h2 : m0 ≤ m0 * t := Nat.le_mul_of_pos_right m0 ht_pos
      have h3 : 19 ≤ BASE_VAL := by decide
      exact h3.trans (h1.trans h2)
    obtain ⟨T, hT, hsum⟩ := hcov_n (sigma 1 (3 * n3) - 2 * (3 * n3)) hE19
      (by clear * - hab_n hn_ge19; omega)
    exact pseudoOfExcess (Nat.pos_of_ne_zero hn0) hT hsum (Nat.add_sub_cancel' hab_n.le).symm
