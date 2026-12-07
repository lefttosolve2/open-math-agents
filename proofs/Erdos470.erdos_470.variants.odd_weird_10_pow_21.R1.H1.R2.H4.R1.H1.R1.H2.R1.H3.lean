import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1

namespace OMA.P_Erdos470_H2R1H3

open Finset ArithmeticFunction
open scoped BigOperators

private def LIMIT : ℕ := 10 ^ 21

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  induction e with
  | zero =>
    simp only [pow_zero, sigma_one_apply, Nat.divisors_one, sum_singleton, one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp]
    have h1 : (sigma 1 (p ^ e) * (p - 1) + 1) * p ≤ p ^ e * p * p :=
      Nat.mul_le_mul_right p ih
    have h2 : sigma 1 (p ^ e) * p * (p - 1) + p = (sigma 1 (p ^ e) * (p - 1) + 1) * p := by ring
    have hp1 : 1 ≤ p := hp.pos
    rw [add_mul, one_mul, pow_succ]
    omega

private lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

private lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p)
    (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]

private lemma sigma_nine : sigma 1 9 = 13 := by
  have h := (powSum_eq_sigma Nat.prime_three 2).symm
  exact h

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

private lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma excess_lt_sigma_ordCompl3 {n : ℕ} (hn0 : n ≠ 0) (hk : 1 ≤ n.factorization 3)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set k := n.factorization 3
  set u := ordCompl[3] n
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hn_eq : n = 3 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hcop : Nat.Coprime (3 ^ k) u := (Nat.coprime_ordCompl h3 hn0).pow_left k
  have hcop1 : Nat.Coprime (3 ^ (k - 1)) u := (Nat.coprime_ordCompl h3 hn0).pow_left (k - 1)
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_pdiv : m ∈ n.properDivisors := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig3 : sigma 1 (3 ^ k) = 1 + 3 * sigma 1 (3 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    rw [sigma_prime_pow_succ h3]
    ring
  have hsn : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 m := by
    rw [hsn, hsm, hsig3]; ring
  have hsu_pos : 1 ≤ sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hu0)
  omega

-- Subset-sum interval coverage (Stage 1: Dense n for excess >= 66)
private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C)) (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1) (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), ← Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hy : y = T - C
      · dsimp [z]; rw [hy]; omega
      · have hy' : y = (x - C) / p := by
          have := min_choice (T - C) ((x - C) / p)
          omega
        have hrem : (x - C) < p * ((x - C) / p) + p := by
          have := Nat.lt_div_mul_add hp_pos (a := x - C)
          linarith
        have hp_le_pc : p ≤ p * C := Nat.le_mul_of_pos_right p hC
        dsimp [z]; rw [hy']
        omega
    have hz_lo : C ≤ z := by dsimp [z]; omega
    obtain ⟨t, ht, hts⟩ := hcovD z hz_lo hz_hi
    obtain ⟨u, hu, hus⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t (u.image (p * ·)) :=
      Disjoint.mono ht (Finset.image_subset_image hu) hdisj
    refine ⟨t ∪ u.image (p * ·), Finset.union_subset (ht.trans Finset.subset_union_left)
      ((Finset.image_subset_image hu).trans Finset.subset_union_right), ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hus]
    dsimp [z]; omega

private lemma covered_mul_extend {m p C S SA : ℕ} {D A : Finset ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA : ∀ d ∈ A, d ∣ m ∧ d < m ∧ ¬ p ∣ d) (hSA : ∑ d ∈ A, d = SA)
    (hcovA : Covered A C (SA - C)) (hstep : (p + 2) * C ≤ SA + 1) (hSA_le : SA ≤ S) :
    ∀ e, ∃ (E : Finset ℕ) (T : ℕ), (∀ d ∈ E, d ∣ m * p ^ e ∧ d < m * p ^ e) ∧
      ∑ d ∈ E, d = T ∧ S + p * (SA * ∑ i ∈ Finset.range e, p ^ i) ≤ T ∧
      Covered E C (T - C) := by
  intro e
  induction e with
  | zero =>
    refine ⟨D, S, ?_, hS, by simp, hcovD⟩
    intro d hd
    have h := hD d hd
    exact ⟨by simpa using h.1, by simpa using h.2⟩
  | succ e ih =>
    obtain ⟨E, T, hE, hsumE, hT_lb, hcovE⟩ := ih
    have hp_pos := hp.pos
    have hT_ge : 2 * C ≤ T := hS_ge.trans (le_trans (Nat.le_add_right S _) hT_lb)
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxA hxE
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxE
      exact (hA _ hxA).2.2 ⟨y, rfl⟩
    have hsum_img : ∑ d ∈ E.image (p * ·), d = p * T := by
      have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
      rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), ← Finset.mul_sum, hsumE]
    have hsumU : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * T := by
      rw [Finset.sum_union hdisj, hSA, hsum_img]
    have hcovU := covered_mul_add hp.two_le hC hdisj hSA hsumE hcovA hcovE hstep hT_ge
    refine ⟨A ∪ E.image (p * ·), SA + p * T, ?_, hsumU, ?_, hcovU⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdE
      · obtain ⟨hd1, hd2, _⟩ := hA d hdA
        have hp_le : 1 ≤ p ^ (e + 1) := Nat.one_le_pow (e + 1) p hp_pos
        exact ⟨hd1.trans (dvd_mul_right _ _), hd2.trans_le (Nat.le_mul_of_pos_right m hp_le)⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdE
        obtain ⟨hy1, hy2⟩ := hE y hy
        rw [pow_succ', mul_left_comm]
        exact ⟨Nat.mul_dvd_mul_left p hy1, Nat.mul_lt_mul_of_pos_left hy2 hp_pos⟩
    · have hp_ge_s : S + p * SA ≤ SA + p * S := by
        have h1 : S - SA ≤ p * (S - SA) := Nat.le_mul_of_pos_left _ hp_pos
        have h2 : p * S = p * (S - SA) + p * SA := by
          conv_lhs => rw [← Nat.sub_add_cancel hSA_le, mul_add]
        omega
      have hmul : p * (S + p * (SA * ∑ i ∈ Finset.range e, p ^ i)) ≤ p * T :=
        Nat.mul_le_mul_left p hT_lb
      have hsum_id : ∑ i ∈ Finset.range (e + 1), p ^ i =
          1 + p * ∑ i ∈ Finset.range e, p ^ i := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        simp_rw [pow_succ', add_comm]
      rw [hsum_id]
      calc S + p * (SA * (1 + p * ∑ i ∈ Finset.range e, p ^ i))
          = S + p * SA + p * (p * (SA * ∑ i ∈ Finset.range e, p ^ i)) := by ring
        _ ≤ SA + p * S + p * (p * (SA * ∑ i ∈ Finset.range e, p ^ i)) :=
          Nat.add_le_add_right hp_ge_s _
        _ = SA + p * (S + p * (SA * ∑ i ∈ Finset.range e, p ^ i)) := by ring
        _ ≤ SA + p * T := Nat.add_le_add_left hmul SA

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private lemma subsetSum_of_testBit :
    ∀ {ds : List ℕ} {x : ℕ}, ds.Nodup → (subsetMask ds).testBit x = true →
      ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x
  | [], x, _, h => by
    simp only [subsetMask, Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq] at h
    subst h
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, h => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

private def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

private inductive Grow (P : Finset ℕ) : Finset ℕ → Prop
  | start : Grow P P
  | insert {D : Finset ℕ} {d : ℕ} : Grow P D → d ∉ D →
      132 + d ≤ (∑ x ∈ D, x) + 1 → Grow P (insert d D)

private lemma Grow.covered {P D : Finset ℕ} (h : Grow P D)
    (hP : Covered P 66 ((∑ x ∈ P, x) - 66)) :
    Covered D 66 ((∑ x ∈ D, x) - 66) := by
  induction h with
  | start => exact hP
  | @insert D d hD hd hb ih =>
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - 66 = (∑ x ∈ D, x) - 66 + d by omega]
    exact subsetSumIntervalInsert hd ih (by omega)

private lemma checkGreedy_grow {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy 66 (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow P D → Grow P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy 66 (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_grow hnext hnd' hdisj' (h.insert hd hchk.1)
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [heq] at hg

private def baseNumber (a : ℕ) (xs : List ℕ) : ℕ := 3 ^ a * xs.prod

private def baseDivs (a : ℕ) (xs : List ℕ) : List ℕ :=
  let seed := (List.range (a + 1)).map (3 ^ ·)
  let ds := xs.foldl (fun acc p => acc.flatMap fun x => [x, x * p]) seed
  insSort (ds.filter (· < baseNumber a xs))

private def checkBase (a : ℕ) (xs : List ℕ) (k : ℕ) : Bool :=
  let ds := baseDivs a xs
  let pref := ds.take k
  let S := ds.sum
  strictlyInc ds &&
  ds.all (fun d => baseNumber a xs % d == 0 && decide (d < baseNumber a xs)) &&
  pref.all (fun d => decide (d ≤ 200)) &&
  decide (10000 ≤ S) &&
  decide (2 * baseNumber a xs + 198 ≤ 3 * S) &&
  decide (132 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 66 (pref.sum - 66) &&
  checkGreedy 66 pref.sum (ds.drop k)

private def Extendable (P : Finset ℕ) (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ Grow P D ∧
    10000 ≤ ∑ d ∈ D, d ∧ 2 * m + 198 ≤ 3 * ∑ d ∈ D, d

private lemma baseSeed {a k : ℕ} {xs : List ℕ} (hchk : checkBase a xs k = true) :
    ∃ P : Finset ℕ, (∀ d ∈ P, d ≤ 200) ∧
      Covered P 66 ((∑ d ∈ P, d) - 66) ∧ Extendable P (baseNumber a xs) := by
  set ds := baseDivs a xs with hds
  set pref := ds.take k with hpref
  set rest := ds.drop k with hrest
  simp only [checkBase, ← hds, ← hpref, ← hrest, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsmall⟩, hsum⟩, hratio⟩, _⟩, hbits⟩, hgreedy⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop k ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hsumP : ∑ d ∈ pref.toFinset, d = pref.sum := by simpa using List.sum_toFinset id hpnd
  have hsumD : ∑ d ∈ ds.toFinset, d = ds.sum := by simpa using List.sum_toFinset id hnd
  refine ⟨pref.toFinset, fun d hd => hsmall d (List.mem_toFinset.mp hd), ?_, ds.toFinset,
    ?_, ?_, hsumD.symm ▸ hsum, hsumD.symm ▸ hratio⟩
  · rw [hsumP]
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro d hd
    have h := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsplit, List.toFinset_append]
    exact checkGreedy_grow (by rwa [hsumP]) hrnd hdisj .start

private lemma scale_sum {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ D.image (p * ·), d = p * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

private lemma grow_union_of_small {P D E : Finset ℕ} (hD : Grow P D)
    (hsmall : ∀ d ∈ E, 132 + d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E) := by
  induction E using Finset.induction_on with
  | empty => simpa using hD
  | @insert d E _ ih =>
    have hg := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx))
    have hd := hsmall d (Finset.mem_insert_self d E)
    have hsum := Finset.sum_le_sum_of_subset (f := id) (Finset.subset_union_left (s₁ := D) (s₂ := E))
    change (∑ x ∈ D, x) ≤ ∑ x ∈ D ∪ E, x at hsum
    rw [Finset.union_insert]
    by_cases hm : d ∈ D ∪ E
    · simpa [Finset.insert_eq_of_mem hm] using hg
    · exact hg.insert hm (by omega)

private lemma grow_union_image {P D E : Finset ℕ} {p : ℕ} (hp : 0 < p) (hD : Grow P D)
    (hE : Grow P E) (hsmall : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E.image (p * ·)) := by
  induction hE with
  | start =>
    apply grow_union_of_small hD
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact hsmall x hx
  | @insert E d _ _ hstep ih =>
    rw [Finset.image_insert, Finset.union_insert]
    by_cases hd : p * d ∈ D ∪ E.image (p * ·)
    · simpa [Finset.insert_eq_of_mem hd] using ih
    · apply ih.insert hd
      have hsum := Finset.sum_le_sum_of_subset (f := id)
        (Finset.subset_union_right (s₁ := D) (s₂ := E.image (p * ·)))
      change (∑ x ∈ E.image (p * ·), x) ≤ ∑ x ∈ D ∪ E.image (p * ·), x at hsum
      rw [scale_sum hp] at hsum
      have hb := Nat.mul_le_mul_left p hstep
      linarith only [hb, hsum, hp]

private lemma extend_once {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp43 : p ≤ 43)
    (hP : ∀ d ∈ P, d ≤ 200) (hm : Extendable P m) : Extendable P (m * p) := by
  obtain ⟨D, hD, hg, hS, hmass⟩ := hm
  have hs : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have hpd := Nat.mul_le_mul hp43 (hP d hd)
    omega
  let E := D ∪ D.image (p * ·)
  have hSE0 := Finset.sum_le_sum_of_subset (f := id) (show D ⊆ E from Finset.subset_union_left)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D, x) ≤ ∑ x ∈ E, x at hSE0
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp] at hSE
  refine ⟨E, ?_, grow_union_image hp hg hg hs, hS.trans hSE0, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hd)
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_mul_of_dvd_left h1 _, h2.trans_le (Nat.le_mul_of_pos_right m hp)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hx)
      rw [mul_comm p x]
      exact Nat.mem_properDivisors.mpr
        ⟨mul_dvd_mul h1 dvd_rfl, Nat.mul_lt_mul_of_pos_right h2 hp⟩
  · have hpm := Nat.mul_le_mul_left p hmass
    nlinarith only [hpm, hSE, hp]

private lemma extend_pow {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp43 : p ≤ 43)
    (hP : ∀ d ∈ P, d ≤ 200) (hm : Extendable P m) (k : ℕ) :
    Extendable P (m * p ^ k) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend_once hp hp43 hP ih

private lemma pow_eq_one_mul {p e : ℕ} (h : 1 ≤ e) : p ^ e = p * p ^ (e - 1) := by
  conv_lhs => rw [show e = (e - 1) + 1 by omega]
  rw [pow_succ']

private abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
private abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

private lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

private structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

private lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant

private structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

private lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos
  rw [h.eq_mul] at hh
  exact Nat.pos_of_mul_pos_right hh

private lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

private lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

private lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
    Rest n (m * p ^ n.factorization p) ps := by
  have hpair := List.pairwise_cons.mp h.sorted
  refine ⟨hpair.2, fun q hq => h.prime q (by simp [hq]), fun q hq => h.odd q (by simp [hq]),
    fun q hq => h.exp q (by simp [hq]), ?_, ?_⟩
  · intro q hq hd
    have hqP := h.prime q (by simp [hq])
    rcases hqP.dvd_mul.mp hd with hqm | hqp
    · exact h.free q (by simp [hq]) hqm
    · have he := (Nat.prime_dvd_prime_iff_eq hqP (h.prime p (by simp))).mp
        (hqP.dvd_of_dvd_pow hqp)
      exact (hpair.1 q hq).ne he.symm
  · simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h.eq_mul

private lemma Rest.pushList {n m : ℕ} {xs ps : List ℕ} (h : Rest n m (xs ++ ps)) :
    Rest n (m * numProd n xs) ps := by
  induction xs generalizing m with
  | nil => simpa [numProd] using h
  | cons p xs ih =>
    change Rest n m (p :: (xs ++ ps)) at h
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using ih h.push

private lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
    sigma 1 n = sigma 1 m * sigProd n ps := by
  have hnd := h.sorted.imp Nat.ne_of_lt
  have hc : m.Coprime (numProd n ps) := by
    change m.Coprime ((ps.map fun p => p ^ n.factorization p).prod)
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (((h.prime p hmem).coprime_iff_not_dvd.mpr (h.free p hmem)).symm).pow_right _
  conv_lhs => rw [h.eq_mul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact congrArg (sigma 1 m * ·) (sigma_list_prod hnd h.prime _)

private lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

private lemma Rest.all_ge_head {n m p b : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hb : b ≤ p) : ∀ q ∈ p :: ps, b ≤ q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hb
  · exact hb.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le

private lemma Rest.floor_push {n m m₀ p lo : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hm : m₀ ≤ m) (hlo : lo ≤ p) : m₀ * lo ≤ m * p ^ n.factorization p := by
  have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by
    have := h.exp p (by simp); omega) p
  exact Nat.mul_le_mul hm (hlo.trans hpow)

private lemma extendFixed {n m : ℕ} {A : Finset ℕ} {xs ps : List ℕ}
    (h : Rest n m (xs ++ ps)) (hsmall : ∀ d ∈ A, d ≤ 200)
    (hbound : ∀ p ∈ xs, p ≤ 43) (hm : Extendable A (m * xs.prod)) :
    Extendable A (m * numProd n xs) := by
  induction xs generalizing m with
  | nil => simpa [numProd] using hm
  | cons p xs ih =>
    change Rest n m (p :: (xs ++ ps)) at h
    have he := h.exp p (by simp)
    have hg := extend_pow (h.prime p (by simp)).pos (hbound p (by simp)) hsmall hm
      (n.factorization p - 1)
    have heq : m * (p :: xs).prod * p ^ (n.factorization p - 1) =
        (m * p ^ n.factorization p) * xs.prod := by
      rw [List.prod_cons, pow_eq_one_mul he]
      ac_rfl
    rw [heq] at hg
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using
      ih h.push (fun q hq => hbound q (by simp [hq])) hg

private def Dense (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
    2 * m + 198 ≤ 3 * ∑ d ∈ D, d ∧
    Covered D 66 ((∑ d ∈ D, d) - 66)

private lemma Extendable.dense {P : Finset ℕ} {m : ℕ} (h : Extendable P m)
    (hP : Covered P 66 ((∑ d ∈ P, d) - 66)) : Dense m := by
  obtain ⟨D, hD, hGrow, _, hmass⟩ := h
  exact ⟨D, hD, hmass, hGrow.covered hP⟩

private lemma dense_arith {m p S : ℕ} (hstep : (p + 1) * 198 ≤ 2 * m)
    (hmass : 2 * m + 198 ≤ 3 * S) :
    (p + 2) * 66 ≤ S + 1 ∧ 2 * 66 ≤ S := by
  have h : 3 * ((p + 2) * 66) ≤ 3 * S := calc
    3 * ((p + 2) * 66) = (p + 1) * 198 + 198 := by ring
    _ ≤ 2 * m + 198 := Nat.add_le_add_right hstep _
    _ ≤ _ := hmass
  have hS := Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
  exact ⟨hS.trans (Nat.le_succ _), (Nat.mul_le_mul_right 66 (Nat.le_add_left 2 p)).trans hS⟩

private lemma Dense.liftPow {m p e : ℕ} (hm : Dense m) (hp : p.Prime)
    (hfree : ¬ p ∣ m) (hstep : (p + 1) * 198 ≤ 2 * m) : Dense (m * p ^ e) := by
  obtain ⟨D, hD, hmass, hcov⟩ := hm
  let S := ∑ d ∈ D, d
  change 2 * m + 198 ≤ 3 * S at hmass
  obtain ⟨hstep', hS⟩ := dense_arith hstep hmass
  have hdvd : ∀ d ∈ D, d ∣ m ∧ d < m := fun _ hd => Nat.mem_properDivisors.mp (hD hd)
  have haux : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ p ∣ d := by
    intro d hd
    obtain ⟨h1, h2⟩ := hdvd d hd
    exact ⟨h1, h2, fun hh => hfree (hh.trans h1)⟩
  obtain ⟨E, T, hE, hsum, hT, hcover⟩ := covered_mul_extend
    (D := D) (A := D) (S := S) (SA := S) hp (by decide : 1 ≤ 66)
    hdvd rfl hcov hS haux rfl hcov hstep' le_rfl e
  refine ⟨E, fun d hd => Nat.mem_properDivisors.mpr (hE d hd), ?_, by rwa [hsum]⟩
  rw [hsum]
  have hmul := Nat.mul_le_mul_left (p ^ e) (show 2 * m + 198 ≤ 3 * S from hmass)
  cases e with
  | zero =>
    simp only [pow_zero, mul_one] at hT ⊢
    omega
  | succ e' =>
    have hterm : p ^ e' ≤ ∑ i ∈ Finset.range (e' + 1), p ^ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e'))
    have hpe_le : S * p ^ (e' + 1) ≤ T := by
      calc S * p ^ (e' + 1) = p * (S * p ^ e') := by rw [pow_succ']; ring
        _ ≤ p * (S * ∑ i ∈ Finset.range (e' + 1), p ^ i) :=
          Nat.mul_le_mul_left p (Nat.mul_le_mul_left S hterm)
        _ ≤ S + p * (S * ∑ i ∈ Finset.range (e' + 1), p ^ i) := Nat.le_add_left _ _
        _ ≤ T := hT
    have hpos : 1 ≤ p ^ (e' + 1) := Nat.one_le_pow (e' + 1) p hp.pos
    have h198 : 198 ≤ 198 * p ^ (e' + 1) := Nat.le_mul_of_pos_right 198 hpos
    have hmul' : 2 * (m * p ^ (e' + 1)) + 198 * p ^ (e' + 1) ≤ 3 * (S * p ^ (e' + 1)) := by
      calc 2 * (m * p ^ (e' + 1)) + 198 * p ^ (e' + 1) = p ^ (e' + 1) * (2 * m + 198) := by ring
        _ ≤ p ^ (e' + 1) * (3 * S) := hmul
        _ = 3 * (S * p ^ (e' + 1)) := by ring
    omega

private lemma Dense.toPseudo {n : ℕ} (hd : Dense n) (h : Problem n) (h3 : 1 ≤ n.factorization 3)
    (hex : 66 ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨D, hD, hmass, hcov⟩ := hd
  change 2 * n + 198 ≤ 3 * ∑ d ∈ D, d at hmass
  let u := ordCompl[3] n
  have heq : n = 3 ^ n.factorization 3 * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu : 0 < u := by
    have hn := h.abundant.pos
    rw [heq] at hn
    exact Nat.pos_of_mul_pos_left hn
  have hup : 3 ≤ 3 ^ n.factorization 3 := Nat.le_self_pow (by omega) 3
  have hge : 3 * u ≤ n := heq ▸ Nat.mul_le_mul_right u hup
  have hu_dvd : u ∣ n := ⟨3 ^ n.factorization 3, by rw [mul_comm, ← heq]⟩
  have hu_lt : u < n := by omega
  have hu_def : sigma 1 u < 2 * u := sigma_deficient h.primitive hu_dvd hu_lt
  have hlt := excess_lt_sigma_ordCompl3 h.abundant.pos.ne' h3 h.primitive
  change sigma 1 n - 2 * n < sigma 1 u at hlt
  obtain ⟨E, hE, hsum⟩ := hcov _ hex (by omega)
  exact pseudoperfect_of_excess_subset h.abundant (hE.trans hD) hsum

private def oddAtLeast (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p

private lemma oddAtLeast_ge (x : ℕ) : x ≤ oddAtLeast x := by unfold oddAtLeast; split <;> omega
private lemma oddAtLeast_le {x p : ℕ} (hle : x ≤ p) (hp : Odd p) : oddAtLeast x ≤ p := by
  obtain ⟨a, ha⟩ := hp; unfold oddAtLeast; split <;> omega
private lemma oddAtLeast_odd (x : ℕ) : Odd (oddAtLeast x) := by
  refine ⟨x / 2, ?_⟩; unfold oddAtLeast; split <;> omega

private def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if p < d * d then true
    else if p % d = 0 then false
    else trial p fuel (d + 2)

private lemma trial_of_prime {p : ℕ} (hp : p.Prime) (fuel d : ℕ) (hd : 2 ≤ d) :
    trial p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [trial]
    split
    · rfl
    · rename_i h
      rw [if_neg]
      · exact ih (d + 2) (by omega)
      · intro hmod
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · omega
        · subst d; have := hp.two_le; nlinarith

private def isPrimeB (p : ℕ) : Bool := trial p 12 3

private lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true :=
  trial_of_prime hp _ _ (by decide)

private def advanceFloor : ℕ → ℕ → ℕ
  | 0, p => p
  | k + 1, p => if p < 197 && !isPrimeB p then advanceFloor k (p + 2) else p

private lemma advanceFloor_ge (k p : ℕ) : p ≤ advanceFloor k p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih => rw [advanceFloor]; split <;> [exact (Nat.le_add_right p 2).trans (ih _); exact le_rfl]

private lemma advanceFloor_le (k : ℕ) {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hP : q.Prime) (hle : p ≤ q) : advanceFloor k p ≤ q := by
  induction k generalizing p with
  | zero => exact hle
  | succ k ih =>
    rw [advanceFloor]
    split
    · rename_i ht
      have hn : p ≠ q := by
        intro he; subst q; simp [isPrimeB_of_prime hP] at ht
      have hodd : Odd (p + 2) := by obtain ⟨a, ha⟩ := hp; exact ⟨a + 1, by omega⟩
      exact ih hodd (oddGap hp hq (lt_of_le_of_ne hle hn))
    · exact hle

private def primeFloor (p : ℕ) : ℕ := advanceFloor 12 (oddAtLeast p)

private lemma primeFloor_ge (p : ℕ) : p ≤ primeFloor p :=
  (oddAtLeast_ge p).trans (advanceFloor_ge _ _)

private lemma primeFloor_le {p q : ℕ} (hq : q.Prime) (ho : Odd q) (hle : p ≤ q) :
    primeFloor p ≤ q :=
  advanceFloor_le _ (oddAtLeast_odd _) ho hq (oddAtLeast_le hle ho)

private def sharpBounds : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | k + 1, lo =>
    let p := primeFloor lo
    let t := sharpBounds k (p + 2)
    (p * t.1, (p - 1) * t.2)

private lemma sharpDen_pos (k : ℕ) {lo : ℕ} (hlo : 2 ≤ lo) :
    0 < (sharpBounds k lo).2 := by
  induction k generalizing lo with
  | zero => simp [sharpBounds]
  | succ k ih =>
    have hh := hlo.trans (primeFloor_ge lo)
    exact Nat.mul_pos (by omega) (ih (by omega))

private lemma Rest.sharpBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo0 : 1 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p) :
    (OMA.P_Erdos470_H2R1H3.sharpBounds ps.length lo).1 ≤ numProd n ps ∧
      sigProd n ps * (OMA.P_Erdos470_H2R1H3.sharpBounds ps.length lo).2 ≤
        numProd n ps * (OMA.P_Erdos470_H2R1H3.sharpBounds ps.length lo).1 := by
  induction ps generalizing lo m with
  | nil => simp [OMA.P_Erdos470_H2R1H3.sharpBounds, numProd, sigProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    let b := primeFloor lo
    have hb0 : 1 ≤ b := hlo0.trans (primeFloor_ge lo)
    have hle : b ≤ p := primeFloor_le hp (h.odd p (by simp)) (hlo p (by simp))
    obtain ⟨hN, hR⟩ := ih h.push (by omega : 1 ≤ b + 2) (h.lower_next hle)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    have hratio := (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hcross : p * (b - 1) ≤ b * (p - 1) := by
      zify [hb0, show 1 ≤ p by omega]
      nlinarith only [show (b : ℤ) ≤ p by exact_mod_cast hle]
    have hs : sigma 1 (p ^ n.factorization p) * (b - 1) ≤ p ^ n.factorization p * b := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc sigma 1 (p ^ n.factorization p) * (b - 1) * (p - 1) =
          (sigma 1 (p ^ n.factorization p) * (p - 1)) * (b - 1) := by ring
        _ ≤ (p ^ n.factorization p * p) * (b - 1) := Nat.mul_le_mul_right _ hratio
        _ ≤ p ^ n.factorization p * b * (p - 1) := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (p ^ n.factorization p) hcross
    refine ⟨Nat.mul_le_mul (hle.trans hpow) hN, ?_⟩
    simp only [List.length_cons, OMA.P_Erdos470_H2R1H3.sharpBounds]
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps *
          ((b - 1) * (OMA.P_Erdos470_H2R1H3.sharpBounds ps.length (b + 2)).2) =
        (sigma 1 (p ^ n.factorization p) * (b - 1)) *
          (sigProd n ps * (OMA.P_Erdos470_H2R1H3.sharpBounds ps.length (b + 2)).2) := by ring
      _ ≤ (p ^ n.factorization p * b) *
          (numProd n ps * (OMA.P_Erdos470_H2R1H3.sharpBounds ps.length (b + 2)).1) :=
        Nat.mul_le_mul hs hR
      _ = p ^ n.factorization p * numProd n ps *
          (b * (OMA.P_Erdos470_H2R1H3.sharpBounds ps.length (b + 2)).1) := by ring

private def Ratio (m a b : ℕ) : Prop := sigma 1 m * b ≤ m * a

private lemma Ratio.push {n m p a b : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hr : Ratio m a b) : Ratio (m * p ^ n.factorization p) (a * p) (b * (p - 1)) := by
  unfold Ratio at hr ⊢
  rw [h.sigma_mul_head, powSum_eq_sigma (h.prime p (by simp))]
  have hh := Nat.mul_le_mul hr
    (sigma_prime_pow_mul_pred_lt (h.prime p (by simp)) (n.factorization p)).le
  convert hh using 1 <;> ring

private lemma Ratio.excludes {n m a b lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hr : Ratio m a b) (hb : 0 < b) (hlo0 : 2 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hc : a * (sharpBounds ps.length lo).1 ≤ 2 * b * (sharpBounds ps.length lo).2) :
    False := by
  have hTail := (h.sharpBounds (by omega : 1 ≤ lo) hlo).2
  have h1 := Nat.mul_le_mul (show sigma 1 m * b ≤ m * a from hr) hTail
  have hw : sigma 1 n * (b * (sharpBounds ps.length lo).2) ≤
      n * (a * (sharpBounds ps.length lo).1) := by
    rw [h.sigma_eq]
    conv_rhs => rw [h.eq_mul]
    convert h1 using 1 <;> ring
  have h2 := Nat.mul_le_mul_left n hc
  have ht := Nat.mul_lt_mul_of_pos_right P.abund (Nat.mul_pos hb (sharpDen_pos ps.length hlo0))
  have h2' : n * (2 * b * (sharpBounds ps.length lo).2) =
      2 * n * (b * (sharpBounds ps.length lo).2) := by ring
  rw [h2'] at h2
  exact (not_lt_of_ge (hw.trans h2)) ht

private def sharpSizeCovered : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, lo, m =>
    let b := (2 * m) / 198
    let p := primeFloor lo
    decide (2 ≤ b) && decide (LIMIT ≤ m * (sharpBounds (k + 1) b).1) &&
      sharpSizeCovered k (p + 2) (m * p)

private lemma cap_lift {b m p : ℕ} (hb : b = 2 * m / 198) (hp : p < b) :
    (p + 1) * 198 ≤ 2 * m := by
  have hdiv := Nat.mul_div_le (2 * m) 198
  omega

private lemma sharpSizeCovered_sound {n m m0 lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hm : Dense m) (hm0 : m0 ≤ m) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hc : sharpSizeCovered ps.length lo m0 = true) : Dense n := by
  induction ps generalizing m m0 lo with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    rwa [he]
  | cons p ps ih =>
    simp only [List.length_cons, sharpSizeCovered, Bool.and_eq_true, decide_eq_true_eq] at hc
    set b := 2 * m0 / 198 with hb
    set q := primeFloor lo
    have hqp : q ≤ p := primeFloor_le (h.prime p (by simp)) (h.odd p (by simp)) (hlo p (by simp))
    have hpb : p < b := by
      by_contra! hle
      have hb0 : 1 ≤ b := by have := hc.1.1; omega
      obtain ⟨hN, _⟩ := h.sharpBounds hb0 (h.all_ge_head hle)
      exact (not_le_of_gt P.size) (hc.1.2.trans (h.eq_mul ▸ Nat.mul_le_mul hm0 hN))
    have hstep := (cap_lift hb hpb).trans (Nat.mul_le_mul_left 2 hm0)
    exact ih h.push (hm.liftPow (h.prime p (by simp)) (h.free p (by simp)) hstep)
      (h.floor_push hm0 hqp) (h.lower_next hqp) hc.2

private lemma firstDense9 {n : ℕ} {xs ps : List ℕ} (h : Rest n 9 (xs ++ ps))
    (hbound : ∀ p ∈ xs, p ≤ 43) (hc : checkBase 2 xs 10 = true) :
    Dense (9 * numProd n xs) := by
  obtain ⟨A, hsmall, hcover, hbase⟩ := baseSeed hc
  change Extendable A (9 * xs.prod) at hbase
  exact (extendFixed h hsmall hbound hbase).dense hcover

private lemma cover_pair {n p4 p5 p6 : ℕ} {qs : List ℕ} (P : Problem n)
    (h : Rest n 9 (11 :: p4 :: p5 :: p6 :: qs)) (hlen : qs.length = 5)
    (hp4_43 : p4 ≤ 43) (hp5_43 : p5 ≤ 43)
    (hbase : checkBase 2 [11, p4, p5] 10 = true)
    (hm_ge : 9 * 11 * p4 * p5 ≤ 9 * numProd n [11, p4, p5])
    (hb : 0 < 9 * 10 * (p4 - 1) * (p5 - 1))
    (hc_b : 2 ≤ 2 * (9 * 11 * p4 * p5) / 198)
    (htest : (13 * 11 * p4 * p5) * (sharpBounds 6 (2 * (9 * 11 * p4 * p5) / 198)).1 ≤
      2 * (9 * 10 * (p4 - 1) * (p5 - 1)) * (sharpBounds 6 (2 * (9 * 11 * p4 * p5) / 198)).2)
    (hp6_min : p5 + 2 ≤ p6)
    (hsc : sharpSizeCovered 5 (p5 + 2 + 2) (9 * 11 * p4 * p5 * (p5 + 2)) = true) :
    Dense n := by
  let m4 := 9 * numProd n [11, p4, p5]
  have hRest4 : Rest n m4 (p6 :: qs) := by simpa only [m4] using h.pushList (xs := [11, p4, p5])
  have hmD : Dense m4 := firstDense9 (xs := [11, p4, p5]) (ps := p6 :: qs) h
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with rfl | rfl | rfl <;> [decide; exact hp4_43; exact hp5_43])
    hbase
  have hR0 : Ratio 9 13 9 := by simp [Ratio, sigma_nine]
  have hR4 : Ratio m4 (13 * 11 * p4 * p5) (9 * (11 - 1) * (p4 - 1) * (p5 - 1)) := by
    simpa [m4, numProd, mul_assoc] using (((hR0.push h).push h.push).push h.push.push)
  set b := 2 * (9 * 11 * p4 * p5) / 198
  have hp6_lt : p6 < b := by
    by_contra! hge
    exact hR4.excludes P hRest4 hb (by omega) (hRest4.all_ge_head hge)
      (by simpa [hlen] using htest)
  have hstep : (p6 + 1) * 198 ≤ 2 * m4 := (cap_lift rfl hp6_lt).trans (Nat.mul_le_mul_left 2 hm_ge)
  have hD5 : Dense (m4 * p6 ^ n.factorization p6) :=
    hmD.liftPow (hRest4.prime p6 (by simp)) (hRest4.free p6 (by simp)) hstep
  have hm5_ge : 9 * 11 * p4 * p5 * (p5 + 2) ≤ m4 * p6 ^ n.factorization p6 := by
    have hfp6 : 1 ≤ n.factorization p6 := hRest4.exp p6 (by simp)
    have hp6_pow : p5 + 2 ≤ p6 ^ n.factorization p6 :=
      hp6_min.trans (Nat.le_self_pow (by omega) p6)
    exact Nat.mul_le_mul hm_ge hp6_pow
  exact sharpSizeCovered_sound P hRest4.push hD5 hm5_ge (hRest4.lower_next hp6_min)
    (by simpa [hlen] using hsc)

private lemma cover_19_23 {n p6 : ℕ} {qs : List ℕ} (P : Problem n)
    (h : Rest n 9 (11 :: 19 :: 23 :: p6 :: qs)) (hlen : qs.length = 5)
    (hp6 : p6 = 29 ∨ p6 = 31 ∨ p6 = 37) : Dense n := by
  have helper : ∀ q, q ≤ 43 → checkBase 2 [11, 19, 23, q] 10 = true →
      sharpSizeCovered 5 (q + 2) (9 * 11 * 19 * 23 * q) = true → p6 = q → Dense n := by
    intro q hq43 hbase hsc hp6q
    subst q
    let m5 := 9 * numProd n [11, 19, 23, p6]
    have hRest5 : Rest n m5 qs := by
      simpa only [m5] using h.pushList (xs := [11, 19, 23, p6])
    have hmD : Dense m5 := firstDense9 (xs := [11, 19, 23, p6]) (ps := qs) h
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl <;> first | decide | exact hq43)
      hbase
    have h4exp := fun x (hx : x ∈ [11, 19, 23, p6]) => h.exp x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> tauto)
    have hm5_ge : 9 * 11 * 19 * 23 * p6 ≤ m5 := by
      have h1 : 11 ≤ 11 ^ n.factorization 11 := Nat.le_self_pow (by have := h4exp 11 (by simp); omega) 11
      have h2 : 19 ≤ 19 ^ n.factorization 19 := Nat.le_self_pow (by have := h4exp 19 (by simp); omega) 19
      have h3 : 23 ≤ 23 ^ n.factorization 23 := Nat.le_self_pow (by have := h4exp 23 (by simp); omega) 23
      have h4 : p6 ≤ p6 ^ n.factorization p6 := Nat.le_self_pow (by have := h4exp p6 (by simp); omega) p6
      change 9 * 11 * 19 * 23 * p6 ≤ 9 * (11 ^ n.factorization 11 * (19 ^ n.factorization 19 *
        (23 ^ n.factorization 23 * (p6 ^ n.factorization p6 * 1))))
      have hm_eq : 9 * 11 * 19 * 23 * p6 = 9 * (11 * (19 * (23 * (p6 * 1)))) := by ring
      rw [hm_eq]
      exact Nat.mul_le_mul_left 9 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2
        (Nat.mul_le_mul h3 (Nat.mul_le_mul_right 1 h4))))
    exact sharpSizeCovered_sound P hRest5 hmD hm5_ge
      (h.push.push.push.lower_next (p := p6) (lo := p6) le_rfl)
      (by simpa [hlen] using hsc)
  rcases hp6 with rfl | rfl | rfl
  · exact helper 29 (by decide) (by decide +kernel) (by decide +kernel) rfl
  · exact helper 31 (by decide) (by decide +kernel) (by decide +kernel) rfl
  · exact helper 37 (by decide) (by decide +kernel) (by decide +kernel) rfl

-- Enumerating the 10 valid (p4, p5) pairs
private lemma pair_cases {n p4 p5 p6 : ℕ} {qs : List ℕ} (P : Problem n)
    (h : Rest n 9 (11 :: p4 :: p5 :: p6 :: qs)) (hlen : qs.length = 5) :
    (p4 = 13 ∧ (p5 = 17 ∨ p5 = 19 ∨ p5 = 23 ∨ p5 = 29 ∨ p5 = 31)) ∨
    (p4 = 17 ∧ (p5 = 19 ∨ p5 = 23 ∨ p5 = 29)) ∨
    (p4 = 19 ∧ (p5 = 23 ∨ p5 = 29)) := by
  have hR0 : Ratio 9 13 9 := by simp [Ratio, sigma_nine]
  have hR1 : Ratio (9 * 11 ^ n.factorization 11) (13 * 11) (9 * 10) := by
    simpa using hR0.push h
  have hp4_lt : p4 < 23 := by
    by_contra! hge
    exact hR1.excludes P h.push (by decide) (by decide : 2 ≤ 23) (h.push.all_ge_head hge)
      (by simpa [hlen] using (by decide +kernel :
        (13 * 11) * (sharpBounds 8 23).1 ≤ 2 * (9 * 10) * (sharpBounds 8 23).2))
  have hp4_lo : 13 ≤ p4 := by
    have := h.lower_next (lo := 11) le_rfl p4 (by simp)
    exact this
  obtain ⟨t4, ht4⟩ := h.odd p4 (by simp)
  have hp4_p := h.prime p4 (by simp)
  have hp4_cases : p4 = 13 ∨ p4 = 17 ∨ p4 = 19 := by
    have hh : p4 = 13 ∨ p4 = 15 ∨ p4 = 17 ∨ p4 = 19 ∨ p4 = 21 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact ((by decide : ¬ Nat.Prime 15) hp4_p).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact ((by decide : ¬ Nat.Prime 21) hp4_p).elim
  have hp5_lo : p4 + 2 ≤ p5 := h.push.lower_next le_rfl p5 (by simp)
  have hp5_odd := h.odd p5 (by simp)
  obtain ⟨t5, ht5⟩ := hp5_odd
  have hp5_p := h.prime p5 (by simp)
  rcases hp4_cases with rfl | rfl | rfl
  · have hp5_lt : p5 < 37 := by
      by_contra! hge
      exact (hR1.push h.push).excludes P h.push.push (by decide) (by decide : 2 ≤ 37)
        (h.push.push.all_ge_head hge) (by simpa [hlen] using (by decide +kernel :
          (13 * 11 * 13) * (sharpBounds 7 37).1 ≤ 2 * (9 * 10 * 12) * (sharpBounds 7 37).2))
    have hh : p5 = 15 ∨ p5 = 17 ∨ p5 = 19 ∨ p5 = 21 ∨ p5 = 23 ∨ p5 = 25 ∨ p5 = 27 ∨ p5 = 29 ∨ p5 = 31 ∨ p5 = 33 ∨ p5 = 35 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((by decide : ¬ Nat.Prime 15) hp5_p).elim
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ((by decide : ¬ Nat.Prime 21) hp5_p).elim
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ((by decide : ¬ Nat.Prime 25) hp5_p).elim
    · exact ((by decide : ¬ Nat.Prime 27) hp5_p).elim
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    · exact ((by decide : ¬ Nat.Prime 33) hp5_p).elim
    · exact ((by decide : ¬ Nat.Prime 35) hp5_p).elim
  · have hp5_lt : p5 < 31 := by
      by_contra! hge
      exact (hR1.push h.push).excludes P h.push.push (by decide) (by decide : 2 ≤ 31)
        (h.push.push.all_ge_head hge) (by simpa [hlen] using (by decide +kernel :
          (13 * 11 * 17) * (sharpBounds 7 31).1 ≤ 2 * (9 * 10 * 16) * (sharpBounds 7 31).2))
    have hh : p5 = 19 ∨ p5 = 21 ∨ p5 = 23 ∨ p5 = 25 ∨ p5 = 27 ∨ p5 = 29 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact ((by decide : ¬ Nat.Prime 21) hp5_p).elim
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · exact ((by decide : ¬ Nat.Prime 25) hp5_p).elim
    · exact ((by decide : ¬ Nat.Prime 27) hp5_p).elim
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
  · have hp5_lt : p5 < 31 := by
      by_contra! hge
      exact (hR1.push h.push).excludes P h.push.push (by decide) (by decide : 2 ≤ 31)
        (h.push.push.all_ge_head hge) (by simpa [hlen] using (by decide +kernel :
          (13 * 11 * 19) * (sharpBounds 7 31).1 ≤ 2 * (9 * 10 * 18) * (sharpBounds 7 31).2))
    have hh : p5 = 21 ∨ p5 = 23 ∨ p5 = 25 ∨ p5 = 27 ∨ p5 = 29 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · exact ((by decide : ¬ Nat.Prime 21) hp5_p).elim
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact ((by decide : ¬ Nat.Prime 25) hp5_p).elim
    · exact ((by decide : ¬ Nat.Prime 27) hp5_p).elim
    · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)

-- Stage 2: Evenness of excess and p4 = 13 small excess
private def oddNum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, lo => lo * oddNum k (lo + 2)

private def oddDen : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, lo => (lo - 1) * oddDen k (lo + 2)

private def oddList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, lo => lo :: oddList k (lo + 2)

private lemma oddList_prod (k lo : ℕ) : (oddList k lo).prod = oddNum k lo := by
  induction k generalizing lo with
  | zero => simp [oddList, oddNum]
  | succ k ih => simp [oddList, oddNum, ih]

private lemma oddList_den_prod (k lo : ℕ) : ((oddList k lo).map (· - 1)).prod = oddDen k lo := by
  induction k generalizing lo with
  | zero => simp [oddList, oddDen]
  | succ k ih => simp [oddList, oddDen, ih]

private lemma oddList_ge {k lo q : ℕ} (hq : q ∈ oddList k lo) : lo ≤ q := by
  induction k generalizing lo with
  | zero => simp [oddList] at hq
  | succ k ih =>
    simp only [oddList, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact le_rfl
    · exact (Nat.le_add_right lo 2).trans (ih hq')

private lemma oddList_forall₂ {k lo : ℕ} {tail : List ℕ} (hlo_odd : Odd lo)
    (hlen : tail.length = k) (hpw : tail.Pairwise (· < ·))
    (hmem : ∀ p ∈ tail, lo ≤ p ∧ Odd p) :
    List.Forall₂ (· ≤ ·) (oddList k lo) tail := by
  induction tail generalizing k lo with
  | nil => cases hlen; simp [oddList]
  | cons p tail' ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      simp only [oddList]
      have hp := hmem p (by simp)
      refine .cons hp.1 (ih (by obtain ⟨t, ht⟩ := hlo_odd; exact ⟨t + 1, by omega⟩)
        (by simpa using hlen : tail'.length = k') (List.pairwise_cons.mp hpw).2 ?_)
      intro q hq
      have hq_mem := hmem q (by simp [hq])
      have hpq := (List.pairwise_cons.mp hpw).1 q hq
      exact ⟨(oddGap hp.2 hq_mem.2 hpq).trans' (Nat.add_le_add_right hp.1 2), hq_mem.2⟩

private lemma prod_forall₂_le_self {qs tail : List ℕ} (h : List.Forall₂ (· ≤ ·) qs tail) :
    qs.prod ≤ tail.prod := by
  induction h with
  | nil => simp
  | cons hqp _ ih =>
    simp only [List.prod_cons]
    exact Nat.mul_le_mul hqp ih

private lemma prod_forall₂_ratio {qs tail : List ℕ} (h : List.Forall₂ (· ≤ ·) qs tail)
    (hq2 : ∀ q ∈ qs, 2 ≤ q) :
    tail.prod * (qs.map (· - 1)).prod ≤ qs.prod * (tail.map (· - 1)).prod := by
  induction h with
  | nil => simp
  | @cons q p qs tail hqp _ ih =>
    have hq : 2 ≤ q := hq2 q (by simp)
    have ih' := ih (fun x hx => hq2 x (by simp [hx]))
    have h1 : p * (q - 1) ≤ q * (p - 1) := by
      have hp1 : p * (q - 1) + p = p * q := by
        calc p * (q - 1) + p = p * ((q - 1) + 1) := by ring
          _ = p * q := by congr 1; omega
      have hq1 : q * (p - 1) + q = q * p := by
        calc q * (p - 1) + q = q * ((p - 1) + 1) := by ring
          _ = q * p := by congr 1; omega
      have hcomm : p * q = q * p := Nat.mul_comm p q
      omega
    simp only [List.map_cons, List.prod_cons]
    calc p * tail.prod * ((q - 1) * (qs.map (· - 1)).prod)
        = (p * (q - 1)) * (tail.prod * (qs.map (· - 1)).prod) := by ring
      _ ≤ (q * (p - 1)) * (qs.prod * (tail.map (· - 1)).prod) := Nat.mul_le_mul h1 ih'
      _ = q * qs.prod * ((p - 1) * (tail.map (· - 1)).prod) := by ring

private lemma tail_prod_le_numProd {n : ℕ} {ps : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime ∧ p ∣ n) (hn : n ≠ 0) : ps.prod ≤ numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [List.prod_cons, numProd, List.map_cons]
    have hfp : 1 ≤ n.factorization p :=
      (hp p (by simp)).1.factorization_pos_of_dvd hn (hp p (by simp)).2
    have hpow : p ≤ p ^ n.factorization p := Nat.le_self_pow (by omega) p
    exact Nat.mul_le_mul hpow (ih fun q hq => hp q (by simp [hq]))

private lemma sigProd_mul_pred_le {n : ℕ} {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) :
    sigProd n ps * (ps.map (· - 1)).prod ≤ numProd n ps * ps.prod := by
  induction ps with
  | nil => simp [sigProd, numProd]
  | cons p ps ih =>
    simp only [sigProd, numProd, List.map_cons, List.prod_cons]
    have hp1 := sigma_prime_pow_mul_pred_lt (hp p (by simp)) (n.factorization p)
    have ih' := ih (fun q hq => hp q (by simp [hq]))
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps * ((p - 1) * (ps.map (· - 1)).prod)
        = (sigma 1 (p ^ n.factorization p) * (p - 1)) * (sigProd n ps * (ps.map (· - 1)).prod) := by ring
      _ ≤ (p ^ n.factorization p * p) * (numProd n ps * ps.prod) := Nat.mul_le_mul hp1.le ih'
      _ = p ^ n.factorization p * numProd n ps * (p * ps.prod) := by ring


private lemma sigma_odd_prime_odd_pow_even {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : e % 2 = 1) :
    2 ∣ sigma 1 (p ^ e) := by
  have hmod : ∀ m : ℕ, (∑ i ∈ Finset.range (2 * m + 2), p ^ i) % 2 = 0 := by
    intro m
    induction m with
    | zero =>
      obtain ⟨t, rfl⟩ := hodd
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
      omega
    | succ m ih =>
      have hsplit : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by ring
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      have h1 : 2 ∣ ∑ i ∈ Finset.range (2 * m + 2), p ^ i := Nat.dvd_of_mod_eq_zero ih
      have h2 : 2 ∣ p ^ (2 * m + 2) + p ^ (2 * m + 2 + 1) := by
        have : p ^ (2 * m + 2) + p ^ (2 * m + 2 + 1) = p ^ (2 * m + 2) * (1 + p) := by
          rw [pow_succ]; ring
        rw [this]
        obtain ⟨t, rfl⟩ := hodd
        exact dvd_mul_of_dvd_right ⟨t + 1, by ring⟩ _
      exact Nat.mod_eq_zero_of_dvd (dvd_add h1 h2)
  rw [sigma_one_apply_prime_pow hp, show e + 1 = 2 * (e / 2) + 2 by omega]
  exact Nat.dvd_of_mod_eq_zero (hmod (e / 2))

private lemma even_excess {n : ℕ} {tail8 : List ℕ} (P : Problem n) (ho : Odd n)
    (hsort : n.primeFactors.sort = 3 :: 11 :: tail8) (hlen : tail8.length = 8)
    (h : Rest n 9 (11 :: tail8)) : (sigma 1 n - 2 * n) % 2 = 0 := by
  have hn0 : n ≠ 0 := P.abundant.pos.ne'
  have htail : Rest n (9 * 11 ^ n.factorization 11) tail8 := h.push
  have hf2 : List.Forall₂ (· ≤ ·) (oddList 8 13) tail8 :=
    oddList_forall₂ (by decide : Odd 13) hlen htail.sorted
      (fun p hp => ⟨h.lower_next (lo := 11) le_rfl p hp, htail.odd p hp⟩)
  have hodd_le : oddNum 8 13 ≤ tail8.prod := by
    rw [← oddList_prod 8 13]
    exact prod_forall₂_le_self hf2
  have hprod_eq : ∏ p ∈ n.primeFactors, p = 3 * 11 * tail8.prod := by
    have h1 := List.prod_toFinset id (Finset.sort_nodup n.primeFactors (· ≤ ·))
    rw [Finset.sort_toFinset] at h1
    simp only [List.map_id, id_eq, hsort, List.prod_cons] at h1
    rw [mul_assoc]
    exact h1
  have hlim : LIMIT < (3 * 11 * oddNum 8 13) ^ 2 := by decide +kernel
  have hnot_all_even : ∃ p ∈ n.primeFactors, n.factorization p % 2 = 1 := by
    by_contra! hall
    have hsq : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hfp := hpP.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
      have hnot1 : n.factorization p % 2 ≠ 1 := hall p hp
      omega
    have hdvd : (∏ p ∈ n.primeFactors, p) ^ 2 ∣ n := by
      conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hn0]
      rw [← Finset.prod_pow]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      exact Nat.pow_dvd_pow p (hsq p hp)
    have hle : (3 * 11 * oddNum 8 13) ^ 2 ≤ n := by
      have h1 : 3 * 11 * oddNum 8 13 ≤ ∏ p ∈ n.primeFactors, p := by
        rw [hprod_eq]
        exact Nat.mul_le_mul_left _ hodd_le
      have h2 := Nat.pow_le_pow_left h1 2
      exact h2.trans (Nat.le_of_dvd P.abundant.pos hdvd)
    have := P.size
    omega
  obtain ⟨p, hp, hmod⟩ := hnot_all_even
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hpOdd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have h2p := sigma_odd_prime_odd_pow_even hpP hpOdd hmod
  have hpdvd : sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
    conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hn0]
    change sigma 1 (p ^ n.factorization p) ∣ sigma 1 (∏ q ∈ n.primeFactors, q ^ n.factorization q)
    rw [sigma_prod_coprime]
    · exact Finset.dvd_prod_of_mem _ hp
    · intro a ha b hb hab
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
  have h2sig : 2 ∣ sigma 1 n := h2p.trans hpdvd
  omega

private def small13Divs : List ℕ := [1, 3, 9, 13, 39]

private lemma small13Pseudo {n : ℕ} (P : Problem n) (hd : 117 ∣ n)
    (hσ : 13 ∣ sigma 1 n) (he : sigma 1 n - 2 * n < 66) : n.Pseudoperfect := by
  let e := sigma 1 n - 2 * n
  have hE : 13 ∣ e := Nat.dvd_sub hσ (dvd_mul_of_dvd_right
    ((show 13 ∣ 117 by decide).trans hd) 2)
  have he0 : 1 ≤ e := by have := P.abund; omega
  have htab : (List.range' 1 65).all (fun x =>
      decide (x % 13 ≠ 0) || (subsetMask small13Divs).testBit x) = true := by decide +kernel
  have her : e ∈ List.range' 1 65 := List.mem_range'_1.mpr ⟨he0, he⟩
  have hb := List.all_eq_true.mp htab e her
  simp only [Nat.mod_eq_zero_of_dvd hE, ne_eq, not_true_eq_false, decide_false,
    Bool.false_or] at hb
  have hnd : small13Divs.Nodup := by decide
  have hdivs : small13Divs.all (fun d => decide (d ∣ 117 ∧ d < 117)) = true := by decide +kernel
  obtain ⟨A, hA, hsum⟩ := subsetSum_of_testBit hnd hb
  refine pseudoperfect_of_excess_subset P.abundant (t := A) ?_ hsum
  intro d h
  have hy := of_decide_eq_true (List.all_eq_true.mp hdivs d (List.mem_toFinset.mp (hA h)))
  exact Nat.mem_properDivisors.mpr ⟨hy.1.trans hd, hy.2.trans_le (Nat.le_of_dvd P.abundant.pos hd)⟩

-- Stage 3: Small-excess search engine for p4 in {17, 19}
private lemma numProd_gt_one {n : ℕ} {ps : List ℕ} (hne : ps ≠ [])
    (hp : ∀ p ∈ ps, p.Prime ∧ p ∣ n) (hn : n ≠ 0) : 1 < numProd n ps := by
  obtain _ | ⟨p, ps'⟩ := ps
  · exact absurd rfl hne
  · have hpP := (hp p (by simp)).1
    have hpd := (hp p (by simp)).2
    have hfp := hpP.factorization_pos_of_dvd hn hpd
    have hp_pow : 1 < p ^ n.factorization p := one_lt_pow₀ hpP.one_lt (by omega)
    have hpos : 0 < numProd n ps' := numProd_pos fun q hq => (hp q (by simp [hq])).1
    simp only [numProd, List.map_cons, List.prod_cons]
    nlinarith

private lemma smallBasePseudo {n m : ℕ} (P : Problem n) (hd : m ∣ n)
    (ds holes : List ℕ) (hnd : ds.Nodup)
    (hdivs : ds.all (fun d => decide (d ∣ m ∧ d < m)) = true)
    (htab : (List.range' 1 65).all (fun e =>
      (e % 2 != 0) || decide (e ∈ holes) || (subsetMask ds).testBit e) = true)
    (heven : (sigma 1 n - 2 * n) % 2 = 0) (he : sigma 1 n - 2 * n < 66) :
    n.Pseudoperfect ∨ sigma 1 n - 2 * n ∈ holes := by
  let e := sigma 1 n - 2 * n
  have he0 : 1 ≤ e := by have := P.abund; omega
  have her : e ∈ List.range' 1 65 := List.mem_range'_1.mpr ⟨he0, he⟩
  have hb := List.all_eq_true.mp htab e her
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
  rcases hb with (hne | hhole) | hbit
  · exact absurd heven hne
  · exact Or.inr hhole
  · apply Or.inl
    obtain ⟨A, hA, hsum⟩ := subsetSum_of_testBit hnd hbit
    refine pseudoperfect_of_excess_subset P.abundant (t := A) ?_ hsum
    intro d h
    have hy := of_decide_eq_true (List.all_eq_true.mp hdivs d (List.mem_toFinset.mp (hA h)))
    exact Nat.mem_properDivisors.mpr ⟨hy.1.trans hd, hy.2.trans_le (Nat.le_of_dvd P.abundant.pos hd)⟩

private def dead (k lo m sig : ℕ) : Bool :=
  let N := oddNum k lo
  decide (LIMIT ≤ m * N) || decide (sig * N ≤ 2 * m * oddDen k lo)

private lemma dead_sound {n m sig k lo : ℕ} {tail : List ℕ}
    (hn0 : n ≠ 0) (hn_lt : n < LIMIT) (ha : 2 * n < sigma 1 n)
    (heq : n = m * numProd n tail) (hsig : sigma 1 n = sig * sigProd n tail)
    (hlo : 3 ≤ lo) (hlo_odd : Odd lo)
    (hlen : tail.length = k) (hpw : tail.Pairwise (· < ·))
    (hmem : ∀ p ∈ tail, p.Prime ∧ p ∣ n ∧ lo ≤ p ∧ Odd p)
    (hdead : dead k lo m sig = true) : False := by
  set qs := oddList k lo
  have hf2 : List.Forall₂ (· ≤ ·) qs tail :=
    oddList_forall₂ hlo_odd hlen hpw (fun p hp => ⟨(hmem p hp).2.2.1, (hmem p hp).2.2.2⟩)
  have hqs_ge : ∀ q ∈ qs, 3 ≤ q := fun q hq => hlo.trans (oddList_ge hq)
  have hqs_le_tail : qs.prod ≤ tail.prod := prod_forall₂_le_self hf2
  have htail_le_num : tail.prod ≤ numProd n tail :=
    tail_prod_le_numProd (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩) hn0
  have hoddNum_le : oddNum k lo ≤ numProd n tail := by
    rw [← oddList_prod k lo]
    exact hqs_le_tail.trans htail_le_num
  simp only [dead, Bool.or_eq_true, decide_eq_true_eq] at hdead
  rcases hdead with hlim | hrat
  · have hlim' : LIMIT ≤ m * numProd n tail := hlim.trans (Nat.mul_le_mul_left m hoddNum_le)
    omega
  · have hq2 : ∀ q ∈ qs, 2 ≤ q := fun q hq => by have := hqs_ge q hq; omega
    have hqprod_le : tail.prod * oddDen k lo ≤ oddNum k lo * (tail.map (· - 1)).prod := by
      rw [← oddList_prod k lo, ← oddList_den_prod k lo]
      exact prod_forall₂_ratio hf2 hq2
    have htail_sig : sigProd n tail * (tail.map (· - 1)).prod ≤ numProd n tail * tail.prod :=
      sigProd_mul_pred_le (fun p hp => (hmem p hp).1)
    have htail_pos : 0 < (tail.map (· - 1)).prod := by
      refine List.prod_pos fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have := (hmem p hp).2.2.1
      omega
    have hqs_pos : 0 < oddDen k lo := by
      rw [← oddList_den_prod]
      refine List.prod_pos fun x hx => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have := hqs_ge q hq
      omega
    have h1 : sigma 1 n * (tail.map (· - 1)).prod ≤ sig * (numProd n tail * tail.prod) := by
      rw [hsig, mul_assoc]
      exact Nat.mul_le_mul_left sig htail_sig
    have h2 : sigma 1 n * (tail.map (· - 1)).prod * oddDen k lo ≤
        sig * (numProd n tail * (tail.prod * oddDen k lo)) := by
      calc sigma 1 n * (tail.map (· - 1)).prod * oddDen k lo
          ≤ sig * (numProd n tail * tail.prod) * oddDen k lo := Nat.mul_le_mul_right _ h1
        _ = sig * (numProd n tail * (tail.prod * oddDen k lo)) := by ring
    have h3 : sig * (numProd n tail * (tail.prod * oddDen k lo)) ≤
        sig * (numProd n tail * (oddNum k lo * (tail.map (· - 1)).prod)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqprod_le)
    have h4 : sig * (numProd n tail * (oddNum k lo * (tail.map (· - 1)).prod)) =
        (sig * oddNum k lo) * (numProd n tail * (tail.map (· - 1)).prod) := by ring
    have h5 : (sig * oddNum k lo) * (numProd n tail * (tail.map (· - 1)).prod) ≤
        (2 * m * oddDen k lo) * (numProd n tail * (tail.map (· - 1)).prod) :=
      Nat.mul_le_mul_right _ hrat
    have h6 : (2 * m * oddDen k lo) * (numProd n tail * (tail.map (· - 1)).prod) =
        2 * n * (tail.map (· - 1)).prod * oddDen k lo := by
      conv_rhs => rw [heq]
      ring
    have hcomb : sigma 1 n * (tail.map (· - 1)).prod * oddDen k lo ≤
        2 * n * (tail.map (· - 1)).prod * oddDen k lo := by
      linarith
    have hlt_mul : 2 * n * (tail.map (· - 1)).prod * oddDen k lo <
        sigma 1 n * (tail.map (· - 1)).prod * oddDen k lo :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ha htail_pos) hqs_pos
    omega

private def hasDivOdd (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 => if n < d * d then false else (n % d == 0) || hasDivOdd n (d + 2) fuel

private lemma hasDivOdd_sound {n d fuel : ℕ} (hd : 3 ≤ d)
    (hdiv : hasDivOdd n d fuel = true) : ¬ n.Prime := by
  induction fuel generalizing d with
  | zero => simp [hasDivOdd] at hdiv
  | succ fuel ih =>
    simp only [hasDivOdd] at hdiv
    by_cases hlt : n < d * d
    · rw [if_pos hlt] at hdiv; simp at hdiv
    · rw [if_neg hlt] at hdiv
      simp only [Bool.or_eq_true, beq_iff_eq] at hdiv
      rcases hdiv with hmod | hrec
      · intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
        · omega
        · nlinarith
      · exact ih (by omega) hrec

private def checkEq1 (m sig g lo ex : ℕ) : Bool :=
  decide (ex < sig) && ((sig - ex) % g == 0) &&
  let q := (sig - ex) / g
  decide (lo ≤ q) && decide (m * q < LIMIT) && decide (q % 2 == 1)

private def checkPowLast (m sig : ℕ) (exs : List ℕ) (p Q S : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if LIMIT ≤ m * Q then true
    else
      let okThis :=
        if sig * S ≤ 2 * m * Q then true
        else !(exs.any (fun e => sig * S == 2 * m * Q + e))
      okThis && checkPowLast m sig exs p (Q * p) (S * p + 1) fuel

private def scanLastA2 (m sig g : ℕ) (exs : List ℕ) (p : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if LIMIT ≤ m * p * p || 2 * m ≤ p * g then true
    else
      let okThis :=
        if hasDivOdd p 3 25 then true
        else checkPowLast m sig exs p (p * p) (1 + p + p * p) 20
      okThis && scanLastA2 m sig g exs (p + 2) fuel

private def checkLast (lo m sig : ℕ) (exs : List ℕ) : Bool :=
  if 2 * m ≤ sig then true
  else
    let g := 2 * m - sig
    !(exs.any (checkEq1 m sig g lo)) && scanLastA2 m sig g exs lo 130

private lemma checkPowLast_sound {n m sig : ℕ} {exs : List ℕ} {p : ℕ}
    (hp : p.Prime) (hn_lt : n < LIMIT) (ha : 2 * n < sigma 1 n)
    (heq : n = m * p ^ n.factorization p)
    (hsig : sigma 1 n = sig * sigma 1 (p ^ n.factorization p))
    (hex : sigma 1 n - 2 * n ∈ exs)
    (Q S step : ℕ) (hstep_le : step ≤ n.factorization p)
    (hQ : Q = p ^ step) (hS : S = powSum p step) (fuel : ℕ)
    (hchk : checkPowLast m sig exs p Q S fuel = true) : False := by
  induction fuel generalizing Q S step with
  | zero => simp [checkPowLast] at hchk
  | succ fuel ih =>
    simp only [checkPowLast] at hchk
    by_cases hlim : LIMIT ≤ m * Q
    · have hpow_le : Q ≤ p ^ n.factorization p := by rw [hQ]; exact Nat.pow_le_pow_right hp.pos hstep_le
      have hge : m * Q ≤ n := heq ▸ Nat.mul_le_mul_left m hpow_le
      omega
    · rw [if_neg hlim] at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hok, hnext⟩ := hchk
      by_cases hlast : step = n.factorization p
      · have hn_eq : m * Q = n := by rw [hQ, hlast]; exact heq.symm
        have hsig_eq : sig * S = sigma 1 n := by rw [hS, hlast, powSum_eq_sigma hp]; exact hsig.symm
        split_ifs at hok with hle
        · rw [mul_assoc, hn_eq, hsig_eq] at hle; omega
        · simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hok
          have hne := hok (sigma 1 n - 2 * n) hex
          rw [mul_assoc, hn_eq, hsig_eq] at hne
          omega
      · exact ih (Q * p) (S * p + 1) (step + 1) (by omega) (by rw [hQ, pow_succ]) (by rw [hS]; rfl) hnext

private lemma scanLastA2_sound {n m sig g q : ℕ} {exs : List ℕ}
    (hg : g = 2 * m - sig) (hm : sig < 2 * m)
    (hq : q.Prime) (hq_odd : Odd q) (h2 : 2 ≤ n.factorization q)
    (hn_lt : n < LIMIT) (ha : 2 * n < sigma 1 n)
    (heq : n = m * q ^ n.factorization q)
    (hsig : sigma 1 n = sig * sigma 1 (q ^ n.factorization q))
    (hex : sigma 1 n - 2 * n ∈ exs) :
    ∀ {fuel lo : ℕ}, Odd lo → lo ≤ q → scanLastA2 m sig g exs lo fuel = true → False
  | 0, _, _, _, hc => by simp [scanLastA2] at hc
  | fuel + 1, lo, hlo_odd, hlo, hc => by
    simp only [scanLastA2] at hc
    by_cases hlim : (decide (LIMIT ≤ m * lo * lo) || decide (2 * m ≤ lo * g)) = true
    · rcases Bool.or_eq_true _ _ |>.mp hlim with hsz | hrt
      · have hsz' := of_decide_eq_true hsz
        have hqq : lo * lo ≤ q ^ n.factorization q :=
          (Nat.mul_le_mul hlo hlo).trans ((sq q).symm ▸ Nat.pow_le_pow_right hq.pos h2)
        have hle : m * lo * lo ≤ n := by rw [heq, mul_assoc]; exact Nat.mul_le_mul_left m hqq
        omega
      · have hrt' := of_decide_eq_true hrt
        have hpred := sigma_prime_pow_mul_pred_lt hq (n.factorization q)
        have hsig_lt : 2 * (m * q ^ n.factorization q) * (q - 1) <
            (sig * sigma 1 (q ^ n.factorization q)) * (q - 1) := by
          rw [← heq, ← hsig]
          exact Nat.mul_lt_mul_of_pos_right ha (by have := hq.two_le; omega)
        have hsig_le2 : (sig * sigma 1 (q ^ n.factorization q)) * (q - 1) <
            sig * (q ^ n.factorization q * q) := by
          rw [mul_assoc]
          exact Nat.mul_lt_mul_of_pos_left hpred
            (Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hsig; linarith [ha, hsig])
        have h2m_lt : 2 * m * (q - 1) < sig * q := by
          have hc1 : 2 * m * (q - 1) * q ^ n.factorization q < sig * q * q ^ n.factorization q := by
            linarith
          exact Nat.lt_of_mul_lt_mul_right hc1
        have hqg : q * g < 2 * m := by
          have hq2 := hq.two_le
          zify [hm.le, show 1 ≤ q by omega, hg] at h2m_lt ⊢
          nlinarith
        have hlog : lo * g < 2 * m := (Nat.mul_le_mul_right g hlo).trans_lt hqg
        omega
    · rw [if_neg hlim] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hok, hnext⟩ := hc
      by_cases heqp : lo = q
      · subst lo
        split_ifs at hok with hd
        · exact hasDivOdd_sound (by decide) hd hq
        · have hS2 : 1 + q + q * q = powSum q 2 := by simp [powSum]; ring
          exact checkPowLast_sound hq hn_lt ha heq hsig hex (q * q) (1 + q + q * q) 2 h2
            (sq q).symm hS2 20 hok
      · exact scanLastA2_sound hg hm hq hq_odd h2 hn_lt ha heq hsig hex
          (by obtain ⟨t, rfl⟩ := hlo_odd; exact ⟨t + 1, by omega⟩) (oddGap hlo_odd hq_odd (lt_of_le_of_ne hlo heqp)) hnext

private lemma checkLast_sound {n m sig lo q : ℕ} {exs : List ℕ}
    (hn_lt : n < LIMIT) (ha : 2 * n < sigma 1 n) (hq : q.Prime) (hq_odd : Odd q)
    (hlo_odd : Odd lo) (hlo : lo ≤ q) (hm : sig < 2 * m)
    (heq : n = m * q ^ n.factorization q)
    (hsig : sigma 1 n = sig * sigma 1 (q ^ n.factorization q))
    (hfp : 1 ≤ n.factorization q)
    (hex : sigma 1 n - 2 * n ∈ exs)
    (hchk : checkLast lo m sig exs = true) : False := by
  simp only [checkLast] at hchk
  split_ifs at hchk with hm_ge
  · omega
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hchk
  obtain ⟨hno1, ha2⟩ := hchk
  set g := 2 * m - sig
  by_cases h1 : n.factorization q = 1
  · have hn1 : n = m * q := by simpa [h1] using heq
    have hs1 : sigma 1 n = sig * (q + 1) := by
      have hsq : sigma 1 (q ^ 1) = q + 1 := by
        rw [sigma_one_apply_prime_pow hq]
        simp [Finset.sum_range_succ]
        ring
      rw [h1, hsq] at hsig
      exact hsig
    set ex := sigma 1 n - 2 * n
    have hbal : sig * (q + 1) = 2 * m * q + ex := by
      have : sigma 1 n = 2 * n + ex := by omega
      rw [hs1, hn1] at this; linarith
    have hgq : g * q + ex = sig := by
      have h1' : sig * q + sig = 2 * m * q + ex := by linarith
      have hg_def : g + sig = 2 * m := by dsimp [g]; omega
      zify at hg_def h1' ⊢
      nlinarith
    have hlt_ex : ex < sig := by
      have hg1 : 1 ≤ g := by omega
      have hq1 : 1 ≤ q := hq.pos
      nlinarith
    have hmod_g : (sig - ex) % g = 0 := by
      have hsub : sig - ex = g * q := by omega
      rw [hsub, Nat.mul_comm]; exact Nat.mul_mod_left q g
    have hdiv_g : (sig - ex) / g = q := by
      have hsub : sig - ex = g * q := by omega
      rw [hsub, Nat.mul_comm]; exact Nat.mul_div_left q (by omega : 0 < g)
    have hchk1 : checkEq1 m sig g lo ex = true := by
      simp only [checkEq1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨hlt_ex, hmod_g⟩, ⟨⟨by simpa [hdiv_g] using hlo,
        by simpa [hdiv_g, ← hn1] using hn_lt⟩, by simpa [hdiv_g] using Nat.odd_iff.mp hq_odd⟩⟩
    exact absurd hchk1 (by simp [hno1 ex hex])
  · exact scanLastA2_sound rfl hm hq hq_odd (by omega) hn_lt ha heq hsig hex hlo_odd hlo ha2

private def filterExs (xs exs : List ℕ) (sig : ℕ) : List ℕ :=
  exs.filter fun e =>
    (sig % 9 != 0 || e % 9 == 0) &&
    (sig % 3 != 0 || e % 3 == 0) &&
    (sig % 4 != 0 || e % 4 == 2) &&
    !(xs.any (fun r => sig % r == 0 && e % r != 0))

private lemma filterExs_mem {n : ℕ} {xs exs : List ℕ} {sig : ℕ}
    (hn9 : 9 ∣ n) (ho : Odd n) (ha : 2 * n < sigma 1 n)
    (hsig_dvd : sig ∣ sigma 1 n) (hxs_dvd : ∀ r ∈ xs, r ∣ n)
    (hex : sigma 1 n - 2 * n ∈ exs) : sigma 1 n - 2 * n ∈ filterExs xs exs sig := by
  rw [filterExs, List.mem_filter]
  refine ⟨hex, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_false]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · by_cases h9 : sig % 9 = 0
    · right
      have hd9 : 9 ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero h9).trans hsig_dvd
      have hsub : 9 ∣ sigma 1 n - 2 * n := Nat.dvd_sub hd9 (dvd_mul_of_dvd_right hn9 2)
      exact Nat.mod_eq_zero_of_dvd hsub
    · left; exact h9
  · by_cases h3 : sig % 3 = 0
    · right
      have hd3 : 3 ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero h3).trans hsig_dvd
      have hsub : 3 ∣ sigma 1 n - 2 * n := Nat.dvd_sub hd3 (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 9) hn9) 2)
      exact Nat.mod_eq_zero_of_dvd hsub
    · left; exact h3
  · by_cases h4 : sig % 4 = 0
    · right
      have hd4 : 4 ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero h4).trans hsig_dvd
      obtain ⟨u, hu⟩ := hd4
      obtain ⟨v, hv⟩ := ho
      omega
    · left; exact h4
  · intro r hr
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, not_not]
    intro hr_sig
    have hdr : r ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hr_sig).trans hsig_dvd
    have hrn : r ∣ n := hxs_dvd r hr
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdr (dvd_mul_of_dvd_right hrn 2))

private def checkPow (tailCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (xs exs : List ℕ) (p m sig mpRest Q S : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if LIMIT ≤ m * Q * mpRest then true
    else if 2 * m * Q ≤ sig * S then true
    else
      let okHere := tailCheck (p :: xs) exs (p + 2) (m * Q) (sig * S)
      okHere && checkPow tailCheck xs exs p m sig mpRest (Q * p) (S * p + 1) fuel

private def scanPrimes (tailCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (xs exs : List ℕ) (k p m sig : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if dead k p m sig then true
    else
      let okThis :=
        if hasDivOdd p 3 25 then true
        else checkPow tailCheck xs exs p m sig (oddNum (k - 1) (p + 2)) p (p + 1) 15
      okThis && scanPrimes tailCheck xs exs k (p + 2) m sig fuel

private def checkTail : ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ _ _ _ => false
  | k + 1 => fun xs exs lo m sig =>
    if 2 * m ≤ sig then true
    else
      let exs' := filterExs xs exs sig
      if exs'.isEmpty then true
      else if k == 0 then checkLast lo m sig exs'
      else scanPrimes (checkTail k) xs exs' (k + 1) lo m sig 520

private lemma checkPow_sound {tailCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool}
    {n m sig k p e : ℕ} {xs exs tail' : List ℕ} {fuel : ℕ}
    (hk2 : 2 ≤ k) (hp : p.Prime) (hpOdd : Odd p) (hpe : 1 ≤ e) (heq_e : e = n.factorization p)
    (hn0 : n ≠ 0) (hn_lt : n < LIMIT)
    (hodd_tail : ∀ q ∈ tail', q.Prime ∧ q ∣ n ∧ p + 2 ≤ q ∧ Odd q)
    (hpw' : tail'.Pairwise (· < ·)) (hlen' : tail'.length = k - 1)
    (hprod_eq : n = m * p ^ e * numProd n tail')
    (hsig_eq : sigma 1 n = sig * sigma 1 (p ^ e) * sigProd n tail')
    (hm_dvd : m ∣ n) (hcop_mp : Nat.Coprime m p)
    (hcop_tail : ∀ q ∈ tail', Nat.Coprime q m)
    (hsig_m : sig = sigma 1 m) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (htail_sound : ∀ m' sig' xs',
      tailCheck xs' exs (p + 2) m' sig' = true →
      m' * numProd n tail' = n →
      sig' * sigProd n tail' = sigma 1 n →
      m' ∣ n → (∀ q ∈ tail', Nat.Coprime q m') → sig' = sigma 1 m' →
      (∀ r ∈ xs', r ∣ n) → False)
    (hxs_dvd : ∀ r ∈ xs, r ∣ n)
    (Q S step : ℕ) (hstep : 1 ≤ step) (hstep_le : step ≤ e)
    (hQ : Q = p ^ step) (hS : S = powSum p step)
    (hpow : checkPow tailCheck xs exs p m sig (oddNum (k - 1) (p + 2)) Q S fuel = true) : False := by
  induction fuel generalizing Q S step with
  | zero => simp [checkPow] at hpow
  | succ fuel ih =>
    simp only [checkPow] at hpow
    have htail_ne : tail' ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen'; omega
    have hodd_le_num : oddNum (k - 1) (p + 2) ≤ numProd n tail' := by
      have hp2_odd : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hpOdd; exact ⟨t + 1, by omega⟩
      have hf2 := oddList_forall₂ hp2_odd hlen' hpw'
        (fun q hq => ⟨(hodd_tail q hq).2.2.1, (hodd_tail q hq).2.2.2⟩)
      rw [← oddList_prod (k - 1) (p + 2)]
      exact (prod_forall₂_le_self hf2).trans
        (tail_prod_le_numProd (fun q hq => ⟨(hodd_tail q hq).1, (hodd_tail q hq).2.1⟩) hn0)
    have hpow_le : Q ≤ p ^ e := by rw [hQ]; exact Nat.pow_le_pow_right hp.pos hstep_le
    split_ifs at hpow with hlim hab
    · have hn_ge : m * Q * oddNum (k - 1) (p + 2) ≤ n := by
        rw [hprod_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left m hpow_le) hodd_le_num
      exact absurd hlim (hn_ge.trans_lt hn_lt).not_ge
    · have hmd : m * Q ∣ n := by
        have hq_dvd : Q ∣ p ^ e := by rw [hQ]; exact Nat.pow_dvd_pow p hstep_le
        have hmp_dvd : m * p ^ e ∣ n := ⟨numProd n tail', hprod_eq⟩
        exact (Nat.mul_dvd_mul_left m hq_dvd).trans hmp_dvd
      have hgt1 : 1 < numProd n tail' := numProd_gt_one htail_ne
        (fun q hq => ⟨(hodd_tail q hq).1, (hodd_tail q hq).2.1⟩) hn0
      have hmpos : 0 < m * Q := by
        have : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (Nat.pos_of_ne_zero hn0)
        rw [hQ]; exact Nat.mul_pos this (pow_pos hp.pos step)
      have hlt_n : m * Q < n := by
        calc m * Q < m * Q * numProd n tail' := lt_mul_of_one_lt_right hmpos hgt1
          _ ≤ m * p ^ e * numProd n tail' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m hpow_le)
          _ = n := hprod_eq.symm
      have hcopQ : Nat.Coprime m Q := by rw [hQ]; exact hcop_mp.pow_right step
      have hsig_mq : sigma 1 (m * Q) = sig * S := by
        rw [isMultiplicative_sigma.map_mul_of_coprime hcopQ, ← hsig_m, hQ, hS, powSum_eq_sigma hp]
      have hdef_mq := sigma_deficient hdef hmd hlt_n
      rw [mul_assoc] at hab
      omega
    · simp only [Bool.and_eq_true] at hpow
      obtain ⟨hok, hnext⟩ := hpow
      by_cases hlast : step = e
      · have hSe : S = sigma 1 (p ^ e) := by rw [hS, hlast, powSum_eq_sigma hp]
        have hm'dvd : m * Q ∣ n := ⟨numProd n tail', by rw [hQ, hlast]; exact hprod_eq⟩
        have hcop_tail' : ∀ q ∈ tail', Nat.Coprime q (m * Q) := by
          intro q hq
          have hqp : p < q := by have := (hodd_tail q hq).2.2.1; omega
          have hcop_pq : Nat.Coprime q p := (Nat.coprime_primes (hodd_tail q hq).1 hp).mpr hqp.ne'
          rw [hQ, hlast]
          exact (hcop_tail q hq).mul_right (hcop_pq.pow_right _)
        have hsig_m' : sig * S = sigma 1 (m * Q) := by
          have hcopQ : Nat.Coprime m Q := by rw [hQ]; exact hcop_mp.pow_right step
          rw [isMultiplicative_sigma.map_mul_of_coprime hcopQ, ← hsig_m, hSe, hQ, hlast]
        have hxs_dvd' : ∀ r ∈ p :: xs, r ∣ n := by
          intro r hr
          rcases List.mem_cons.mp hr with hr_eq | hr'
          · rw [hr_eq]
            have hpdvd : p ∣ p ^ e := by simpa only [pow_one] using Nat.pow_dvd_pow p hpe
            have hmpe : p ^ e ∣ n := by
              rw [hprod_eq]
              exact dvd_mul_of_dvd_left (dvd_mul_left (p ^ e) m) (numProd n tail')
            exact hpdvd.trans hmpe
          · exact hxs_dvd r hr'
        exact htail_sound (m * Q) (sig * S) (p :: xs) hok
          (by rw [hQ, hlast]; exact hprod_eq.symm)
          (by rw [hSe]; exact hsig_eq.symm)
          hm'dvd hcop_tail' hsig_m' hxs_dvd'
      · exact ih (Q * p) (S * p + 1) (step + 1) (by omega) (by omega)
          (by rw [hQ, pow_succ]) (by rw [hS]; rfl) hnext

private lemma checkTail_sound :
    ∀ k {n m sig lo : ℕ} {xs exs tail : List ℕ},
    tail.length = k → 1 ≤ k → tail.Pairwise (· < ·) →
    n ≠ 0 → n < LIMIT → 2 * n < sigma 1 n → Odd n → 9 ∣ n →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    sigma 1 n - 2 * n ∈ exs →
    (∀ r ∈ xs, r ∣ n) →
    3 ≤ lo → Odd lo →
    (∀ p ∈ tail, p.Prime ∧ p ∣ n ∧ lo ≤ p ∧ Odd p) →
    m * numProd n tail = n → sig * sigProd n tail = sigma 1 n →
    m ∣ n → (∀ q ∈ tail, Nat.Coprime q m) → sig = sigma 1 m →
    checkTail k xs exs lo m sig = true → False
  | 0, _, _, _, _, _, _, _, hlen, hk1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | k + 1, n, m, sig, lo, xs, exs, tail, hlen, hk1, hpw, hn0, hn_lt, ha, ho, hn9, hdef,
      hex, hxs_dvd, hlo3, hlo_odd, hmem, heq, hsig, hm_dvd, hcop, hsig_m, hchk => by
    simp only [checkTail] at hchk
    split_ifs at hchk with hm_ge hemp hk_zero
    · have hne : tail ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen; omega
      have hgt1 : 1 < numProd n tail := numProd_gt_one hne (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩) hn0
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (Nat.pos_of_ne_zero hn0)
      have hmlt : m < n := by rw [← heq]; exact lt_mul_of_one_lt_right hmpos hgt1
      have hd := sigma_deficient hdef hm_dvd hmlt
      omega
    · have hsig_dvd : sig ∣ sigma 1 n := ⟨sigProd n tail, hsig.symm⟩
      have hex' := filterExs_mem hn9 ho ha hsig_dvd hxs_dvd hex
      rw [List.isEmpty_iff.mp hemp] at hex'
      simp at hex'
    · have hsig_dvd : sig ∣ sigma 1 n := ⟨sigProd n tail, hsig.symm⟩
      have hex' := filterExs_mem hn9 ho ha hsig_dvd hxs_dvd hex
      have hk0 : k = 0 := beq_iff_eq.mp hk_zero
      subst hk0
      obtain _ | ⟨q, _ | _⟩ := tail
      · simp at hlen
      · have hq := (hmem q (by simp)).1
        have hqdvd := (hmem q (by simp)).2.1
        have hqodd := (hmem q (by simp)).2.2.2
        have hqlo := (hmem q (by simp)).2.2.1
        have hfp : 1 ≤ n.factorization q := hq.factorization_pos_of_dvd hn0 hqdvd
        have heq1 : n = m * q ^ n.factorization q := by simpa [numProd] using heq.symm
        have hsig1 : sigma 1 n = sig * sigma 1 (q ^ n.factorization q) := by simpa [sigProd] using hsig.symm
        exact checkLast_sound hn_lt ha hq hqodd hlo_odd hqlo (by omega) heq1 hsig1 hfp hex' hchk
      · simp at hlen
    · have hk1' : 1 ≤ k := by
        have hne0 : k ≠ 0 := fun h0 => by simp [h0] at hk_zero
        omega
      have hsig_dvd : sig ∣ sigma 1 n := ⟨sigProd n tail, hsig.symm⟩
      have hex' := filterExs_mem hn9 ho ha hsig_dvd hxs_dvd hex
      set exs' := filterExs xs exs sig
      obtain _ | ⟨p, tail'⟩ := tail
      · simp at hlen
      have hscan : ∀ {fuel lo' : ℕ}, 3 ≤ lo' → Odd lo' →
          (∀ q ∈ p :: tail', lo' ≤ q) →
          scanPrimes (checkTail k) xs exs' (k + 1) lo' m sig fuel = true → False := by
        intro fuel
        induction fuel with
        | zero => intro _ _ _ _ hc; simp [scanPrimes] at hc
        | succ fuel ih =>
          intro lo' hlo'3 hlo'_odd hlo'_all hc
          simp only [scanPrimes] at hc
          by_cases hdead : dead (k + 1) lo' m sig = true
          · exact dead_sound hn0 hn_lt ha heq.symm hsig.symm hlo'3 hlo'_odd hlen hpw
              (fun q hq => ⟨(hmem q hq).1, (hmem q hq).2.1, hlo'_all q hq, (hmem q hq).2.2.2⟩) hdead
          · rw [if_neg hdead] at hc
            simp only [Bool.and_eq_true] at hc
            obtain ⟨hok, hnext⟩ := hc
            by_cases heqp : lo' = p
            · subst lo'
              have hpP := (hmem p (by simp)).1
              have hpdvd := (hmem p (by simp)).2.1
              have hpOdd := (hmem p (by simp)).2.2.2
              split_ifs at hok with hdiv
              · exact hasDivOdd_sound (by decide) hdiv hpP
              · have hfp : 1 ≤ n.factorization p := hpP.factorization_pos_of_dvd hn0 hpdvd
                have hlen' : tail'.length = (k + 1) - 1 := by simpa using hlen
                have hpw' : tail'.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
                have hodd_tail' : ∀ q ∈ tail', q.Prime ∧ q ∣ n ∧ p + 2 ≤ q ∧ Odd q := by
                  intro q hq
                  have hm' := hmem q (by simp [hq])
                  have hpq := oddGap hpOdd hm'.2.2.2 ((List.pairwise_cons.mp hpw).1 q hq)
                  exact ⟨hm'.1, hm'.2.1, hpq, hm'.2.2.2⟩
                have hprod_eq' : n = m * p ^ n.factorization p * numProd n tail' := by
                  simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using heq.symm
                have hsig_eq' : sigma 1 n = sig * sigma 1 (p ^ n.factorization p) * sigProd n tail' := by
                  simpa only [sigProd, List.map_cons, List.prod_cons, mul_assoc] using hsig.symm
                have hcop_mp : Nat.Coprime m p := (hcop p (by simp)).symm
                have hcop_tail' : ∀ q ∈ tail', Nat.Coprime q m := fun q hq => hcop q (by simp [hq])
                have htail_ih : ∀ m' sig' xs',
                    checkTail k xs' exs' (p + 2) m' sig' = true →
                    m' * numProd n tail' = n → sig' * sigProd n tail' = sigma 1 n →
                    m' ∣ n → (∀ q ∈ tail', Nat.Coprime q m') → sig' = sigma 1 m' →
                    (∀ r ∈ xs', r ∣ n) → False := by
                  intro m' sig' xs' hc' hm' hs' hdvd' hcop' hsm' hxsd'
                  exact checkTail_sound k (by simpa using hlen') hk1' hpw' hn0 hn_lt ha ho hn9 hdef hex' hxsd'
                    (by omega) (by obtain ⟨t, rfl⟩ := hpOdd; exact ⟨t + 1, by omega⟩) hodd_tail'
                    hm' hs' hdvd' hcop' hsm' hc'
                exact checkPow_sound (by omega : 2 ≤ k + 1) hpP hpOdd hfp rfl hn0 hn_lt hodd_tail' hpw' hlen' hprod_eq' hsig_eq'
                  hm_dvd hcop_mp hcop_tail' hsig_m hdef htail_ih hxs_dvd p (p + 1) 1 (by omega) hfp
                  (by simp) (by simp [powSum]) hok
            · have hpOdd := (hmem p (by simp)).2.2.2
              have hlo2_all : ∀ q ∈ p :: tail', lo' + 2 ≤ q := by
                intro q hq
                have hqp : p ≤ q := by
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · exact le_rfl
                  · exact ((List.pairwise_cons.mp hpw).1 q hq').le
                have hlo_lt_p : lo' < p := lt_of_le_of_ne (hlo'_all p (by simp)) heqp
                exact (oddGap hlo'_odd hpOdd hlo_lt_p).trans hqp
              exact ih (by omega) (by obtain ⟨t, rfl⟩ := hlo'_odd; exact ⟨t + 1, by omega⟩)
                hlo2_all hnext
      exact hscan hlo3 hlo_odd (fun q hq => (hmem q hq).2.2.1) hchk

private def checkFixed (p m0 sig0 mRest : ℕ) (cont : ℕ → ℕ → Bool) (Q S : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if LIMIT ≤ m0 * Q * mRest then true
    else if 2 * (m0 * Q) ≤ sig0 * S then true
    else cont (m0 * Q) (sig0 * S) && checkFixed p m0 sig0 mRest cont (Q * p) (S * p + 1) fuel

private lemma checkFixed_sound {n m0 sig0 p mRest : ℕ} {ps_tail : List ℕ}
    (hp : p.Prime) (hpe : 1 ≤ n.factorization p)
    (hn0 : n ≠ 0) (hn_lt : n < LIMIT) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hm0_dvd : m0 ∣ n) (hsig0 : sig0 = sigma 1 m0)
    (hcop_p : Nat.Coprime m0 p) (hcop_tail : ∀ q ∈ ps_tail, Nat.Coprime q m0)
    (hprod_eq : n = m0 * p ^ n.factorization p * numProd n ps_tail)
    (hsig_eq : sigma 1 n = sig0 * sigma 1 (p ^ n.factorization p) * sigProd n ps_tail)
    (hne : ps_tail ≠ []) (hpr_tail : ∀ q ∈ ps_tail, q.Prime ∧ q ∣ n ∧ p < q)
    (hmRest_le : mRest ≤ numProd n ps_tail)
    (cont : ℕ → ℕ → Bool)
    (hcont : ∀ m1 sig1, cont m1 sig1 = true →
      m1 * numProd n ps_tail = n → sig1 * sigProd n ps_tail = sigma 1 n →
      m1 ∣ n → (∀ q ∈ ps_tail, Nat.Coprime q m1) → sig1 = sigma 1 m1 → False)
    (Q S step : ℕ) (hstep : 1 ≤ step) (hstep_le : step ≤ n.factorization p)
    (hQ : Q = p ^ step) (hS : S = powSum p step) (fuel : ℕ)
    (hchk : checkFixed p m0 sig0 mRest cont Q S fuel = true) : False := by
  induction fuel generalizing Q S step with
  | zero => simp [checkFixed] at hchk
  | succ fuel ih =>
    simp only [checkFixed] at hchk
    have hpow_le : Q ≤ p ^ n.factorization p := by rw [hQ]; exact Nat.pow_le_pow_right hp.pos hstep_le
    split_ifs at hchk with hlim hab
    · have hge : m0 * Q * mRest ≤ n := by
        rw [hprod_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left m0 hpow_le) hmRest_le
      omega
    · have hmd : m0 * Q ∣ n := by
        have hq_dvd : Q ∣ p ^ n.factorization p := by rw [hQ]; exact Nat.pow_dvd_pow p hstep_le
        exact (Nat.mul_dvd_mul_left m0 hq_dvd).trans ⟨numProd n ps_tail, hprod_eq⟩
      have hgt1 : 1 < numProd n ps_tail := numProd_gt_one hne
        (fun q hq => ⟨(hpr_tail q hq).1, (hpr_tail q hq).2.1⟩) hn0
      have hmpos : 0 < m0 * Q := by
        have : 0 < m0 := Nat.pos_of_dvd_of_pos hm0_dvd (Nat.pos_of_ne_zero hn0)
        rw [hQ]; exact Nat.mul_pos this (pow_pos hp.pos step)
      have hlt_n : m0 * Q < n := by
        calc m0 * Q < m0 * Q * numProd n ps_tail := lt_mul_of_one_lt_right hmpos hgt1
          _ ≤ m0 * p ^ n.factorization p * numProd n ps_tail := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m0 hpow_le)
          _ = n := hprod_eq.symm
      have hcopQ : Nat.Coprime m0 Q := by rw [hQ]; exact hcop_p.pow_right step
      have hsig_mq : sigma 1 (m0 * Q) = sig0 * S := by
        rw [isMultiplicative_sigma.map_mul_of_coprime hcopQ, ← hsig0, hQ, hS, powSum_eq_sigma hp]
      have hdef_mq := sigma_deficient hdef hmd hlt_n
      omega
    · simp only [Bool.and_eq_true] at hchk
      obtain ⟨hok, hnext⟩ := hchk
      by_cases hlast : step = n.factorization p
      · have hSe : S = sigma 1 (p ^ n.factorization p) := by rw [hS, hlast, powSum_eq_sigma hp]
        have hm1_dvd : m0 * Q ∣ n := ⟨numProd n ps_tail, by rw [hQ, hlast]; exact hprod_eq⟩
        have hcop_tail1 : ∀ q ∈ ps_tail, Nat.Coprime q (m0 * Q) := by
          intro q hq
          have hcop_pq : Nat.Coprime q p := (Nat.coprime_primes (hpr_tail q hq).1 hp).mpr (hpr_tail q hq).2.2.ne'
          rw [hQ, hlast]; exact (hcop_tail q hq).mul_right (hcop_pq.pow_right _)
        have hsig_m1 : sig0 * S = sigma 1 (m0 * Q) := by
          have hcopQ : Nat.Coprime m0 Q := by rw [hQ]; exact hcop_p.pow_right step
          rw [isMultiplicative_sigma.map_mul_of_coprime hcopQ, ← hsig0, hSe, hQ, hlast]
        exact hcont (m0 * Q) (sig0 * S) hok
          (by rw [hQ, hlast]; exact hprod_eq.symm)
          (by rw [hSe]; exact hsig_eq.symm)
          hm1_dvd hcop_tail1 hsig_m1
      · exact ih (Q * p) (S * p + 1) (step + 1) (by omega) (by omega)
          (by rw [hQ, pow_succ]) (by rw [hS]; rfl) hnext

private def checkPair (p4 p5 : ℕ) (holes : List ℕ) : Bool :=
  let mRest6 := oddNum 6 (p5 + 2)
  checkFixed 11 9 13 (p4 * p5 * mRest6) (fun m1 sig1 =>
    checkFixed p4 m1 sig1 (p5 * mRest6) (fun m2 sig2 =>
      checkFixed p5 m2 sig2 mRest6 (fun m3 sig3 =>
        checkTail 6 [11, p4, p5] holes (p5 + 2) m3 sig3)
      p5 (p5 + 1) 15)
    p4 (p4 + 1) 15)
  11 12 15

private lemma checkPair_sound {n p4 p5 p6 : ℕ} {qs holes : List ℕ} (P : Problem n)
    (ho : Odd n) (hn9 : 9 ∣ n)
    (h : Rest n 9 (11 :: p4 :: p5 :: p6 :: qs)) (hlen : qs.length = 5)
    (hex : sigma 1 n - 2 * n ∈ holes) (hchk : checkPair p4 p5 holes = true) : False := by
  have hn0 : n ≠ 0 := P.abundant.pos.ne'
  have hlen6 : (p6 :: qs).length = 6 := by simp [hlen]
  have h11 := h.prime 11 (by simp)
  have hp4 := h.prime p4 (by simp)
  have hp5 := h.prime p5 (by simp)
  have he11 := h.exp 11 (by simp)
  have hep4 := h.exp p4 (by simp)
  have hep5 := h.exp p5 (by simp)
  have hq_dvd_n : ∀ {ps_tail : List ℕ} {m_cur : ℕ}, Rest n m_cur ps_tail → ∀ q ∈ ps_tail, q ∣ n := by
    intro ps_tail m_cur hr q hq
    have hfp := hr.exp q hq
    have hq_pow : q ∣ q ^ n.factorization q := by simpa only [pow_one] using Nat.pow_dvd_pow q hfp
    have hd_tail : q ^ n.factorization q ∣ numProd n ps_tail :=
      List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact (hq_pow.trans hd_tail).trans ⟨m_cur, by rw [mul_comm, ← hr.eq_mul]⟩
  have htail6 := h.push.push.push
  have hf2 : List.Forall₂ (· ≤ ·) (oddList 6 (p5 + 2)) (p6 :: qs) :=
    oddList_forall₂ (by obtain ⟨t, rfl⟩ := h.odd p5 (by simp); exact ⟨t + 1, by omega⟩)
      hlen6 htail6.sorted (fun q hq => ⟨h.push.push.lower_next le_rfl q hq, htail6.odd q hq⟩)
  have hmRest6 : oddNum 6 (p5 + 2) ≤ numProd n (p6 :: qs) := by
    rw [← oddList_prod 6 (p5 + 2)]
    exact (prod_forall₂_le_self hf2).trans
      (tail_prod_le_numProd (fun q hq => ⟨htail6.prime q hq, hq_dvd_n htail6 q hq⟩) hn0)
  have hp4_pow : p4 ≤ p4 ^ n.factorization p4 := Nat.le_self_pow (by omega) p4
  have hp5_pow : p5 ≤ p5 ^ n.factorization p5 := Nat.le_self_pow (by omega) p5
  have hmRest1 : p4 * p5 * oddNum 6 (p5 + 2) ≤ numProd n (p4 :: p5 :: p6 :: qs) := by
    simp only [numProd, List.map_cons, List.prod_cons, mul_assoc]
    exact Nat.mul_le_mul hp4_pow (Nat.mul_le_mul hp5_pow hmRest6)
  have hmRest2 : p5 * oddNum 6 (p5 + 2) ≤ numProd n (p5 :: p6 :: qs) := by
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul hp5_pow hmRest6
  have hnum_cons : ∀ a l, numProd n (a :: l) = a ^ n.factorization a * numProd n l := fun _ _ => rfl
  have hsig_cons : ∀ a l, sigProd n (a :: l) = sigma 1 (a ^ n.factorization a) * sigProd n l := fun _ _ => rfl
  have hn_prod0 : n = 9 * 11 ^ n.factorization 11 * numProd n (p4 :: p5 :: p6 :: qs) := by
    have he := h.eq_mul; rw [hnum_cons, ← mul_assoc] at he; exact he
  have hsig_prod0 : sigma 1 n = 13 * sigma 1 (11 ^ n.factorization 11) * sigProd n (p4 :: p5 :: p6 :: qs) := by
    have hs := h.sigma_eq; rw [sigma_nine, hsig_cons, ← mul_assoc] at hs; exact hs
  have hpr1 : ∀ q ∈ p4 :: p5 :: p6 :: qs, q.Prime ∧ q ∣ n ∧ 11 < q := by
    intro q hq
    exact ⟨h.prime q (by simp [hq]), hq_dvd_n h q (by simp [hq]),
      (List.pairwise_cons.mp h.sorted).1 q (by simp [hq])⟩
  have hcop9_tail : ∀ q ∈ p4 :: p5 :: p6 :: qs, Nat.Coprime q 9 := by
    intro q hq
    exact ((h.prime q (by simp [hq])).coprime_iff_not_dvd.mpr (h.free q (by simp [hq])))
  have hcop9_11 : Nat.Coprime 9 11 := by decide
  dsimp only [checkPair] at hchk
  refine checkFixed_sound h11 he11 hn0 P.size P.primitive h.m_dvd sigma_nine.symm hcop9_11 hcop9_tail
    hn_prod0 hsig_prod0 (by simp) hpr1 hmRest1 _ (fun m1 sig1 hc1 hm1 hs1 hm1d hcop1 hsig1 => ?_)
    11 12 1 (by omega) he11 (by simp) (by simp [powSum]) 15 hchk
  have hn_prod1 : n = m1 * p4 ^ n.factorization p4 * numProd n (p5 :: p6 :: qs) := by
    have he := hm1.symm; rw [hnum_cons, ← mul_assoc] at he; exact he
  have hsig_prod1 : sigma 1 n = sig1 * sigma 1 (p4 ^ n.factorization p4) * sigProd n (p5 :: p6 :: qs) := by
    have hs := hs1.symm; rw [hsig_cons, ← mul_assoc] at hs; exact hs
  have hpr2 : ∀ q ∈ p5 :: p6 :: qs, q.Prime ∧ q ∣ n ∧ p4 < q := by
    intro q hq
    exact ⟨h.prime q (by simp [hq]), hq_dvd_n h q (by simp [hq]),
      (List.pairwise_cons.mp h.push.sorted).1 q (by simp [hq])⟩
  refine checkFixed_sound hp4 hep4 hn0 P.size P.primitive hm1d hsig1 (hcop1 p4 (by simp)).symm
    (fun q hq => hcop1 q (by simp [hq])) hn_prod1 hsig_prod1 (by simp) hpr2 hmRest2 _
    (fun m2 sig2 hc2 hm2 hs2 hm2d hcop2 hsig2 => ?_)
    p4 (p4 + 1) 1 (by omega) hep4 (by simp) (by simp [powSum]) 15 hc1
  have hn_prod2 : n = m2 * p5 ^ n.factorization p5 * numProd n (p6 :: qs) := by
    have he := hm2.symm; rw [hnum_cons, ← mul_assoc] at he; exact he
  have hsig_prod2 : sigma 1 n = sig2 * sigma 1 (p5 ^ n.factorization p5) * sigProd n (p6 :: qs) := by
    have hs := hs2.symm; rw [hsig_cons, ← mul_assoc] at hs; exact hs
  have hpr3 : ∀ q ∈ p6 :: qs, q.Prime ∧ q ∣ n ∧ p5 < q := by
    intro q hq
    exact ⟨htail6.prime q hq, hq_dvd_n htail6 q hq,
      (List.pairwise_cons.mp h.push.push.sorted).1 q hq⟩
  refine checkFixed_sound hp5 hep5 hn0 P.size P.primitive hm2d hsig2 (hcop2 p5 (by simp)).symm
    (fun q hq => hcop2 q (by simp [hq])) hn_prod2 hsig_prod2 (by simp) hpr3 hmRest6 _
    (fun m3 sig3 hc3 hm3 hs3 hm3d hcop3 hsig3 => ?_)
    p5 (p5 + 1) 1 (by omega) hep5 (by simp) (by simp [powSum]) 15 hc2
  have hodd52 : Odd (p5 + 2) := by obtain ⟨t, rfl⟩ := h.odd p5 (by simp); exact ⟨t + 1, by omega⟩
  have hp5_lo3 : 3 ≤ p5 + 2 := by have := hp5.two_le; omega
  have hmem6 : ∀ q ∈ p6 :: qs, q.Prime ∧ q ∣ n ∧ p5 + 2 ≤ q ∧ Odd q := by
    intro q hq
    exact ⟨htail6.prime q hq, hq_dvd_n htail6 q hq, h.push.push.lower_next le_rfl q hq, htail6.odd q hq⟩
  have hxs_dvd : ∀ r ∈ [11, p4, p5], r ∣ n := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact hq_dvd_n h _ (by simp)
  exact checkTail_sound 6 hlen6 (by decide : 1 ≤ 6) htail6.sorted hn0 P.size P.abund ho hn9 P.primitive
    hex hxs_dvd hp5_lo3 hodd52 hmem6 hm3 hs3 hm3d hcop3 hsig3 hc3

private lemma check_17_19 : checkPair 17 19 [2, 6, 8, 16] = true := by decide +kernel
private lemma check_17_23 : checkPair 17 23 [2, 6, 8, 16, 22, 58] = true := by decide +kernel
private lemma check_17_29 : checkPair 17 29 [2, 6, 8, 16, 22] = true := by decide +kernel
private lemma check_19_23 : checkPair 19 23 [2, 6, 8, 16, 18, 50] = true := by decide +kernel
private lemma check_19_29 : checkPair 19 29 [2, 6, 8, 16, 18, 26] = true := by decide +kernel

private lemma close_17_or_19 {n p4 p5 p6 : ℕ} {qs : List ℕ} (P : Problem n)
    (ho : Odd n) (hn9 : 9 ∣ n) (heven : (sigma 1 n - 2 * n) % 2 = 0) (helt : sigma 1 n - 2 * n < 66)
    (h : Rest n 9 (11 :: p4 :: p5 :: p6 :: qs)) (hlen : qs.length = 5)
    (hp45 : (p4 = 17 ∧ (p5 = 19 ∨ p5 = 23 ∨ p5 = 29)) ∨ (p4 = 19 ∧ (p5 = 23 ∨ p5 = 29))) :
    n.Pseudoperfect := by
  have hdvd_pair : 9 * 11 * p4 * p5 ∣ n := by
    have h11_pow : 11 ∣ 11 ^ n.factorization 11 := by simpa only [pow_one] using Nat.pow_dvd_pow 11 (h.exp 11 (by simp))
    have hp4_pow : p4 ∣ p4 ^ n.factorization p4 := by simpa only [pow_one] using Nat.pow_dvd_pow p4 (h.exp p4 (by simp))
    have hp5_pow : p5 ∣ p5 ^ n.factorization p5 := by simpa only [pow_one] using Nat.pow_dvd_pow p5 (h.exp p5 (by simp))
    have hmul : 9 * 11 * p4 * p5 ∣ 9 * numProd n [11, p4, p5] := by
      simp only [numProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have ha : 9 * 11 * p4 * p5 = 9 * (11 * (p4 * p5)) := by ring
      rw [ha]
      exact Nat.mul_dvd_mul_left 9 (Nat.mul_dvd_mul h11_pow (Nat.mul_dvd_mul hp4_pow hp5_pow))
    exact hmul.trans (h.pushList (xs := [11, p4, p5])).m_dvd
  have handle : ∀ a b holes, p4 = a → p5 = b →
      (baseDivs 2 [11, a, b]).Nodup →
      (baseDivs 2 [11, a, b]).all (fun d => decide (d ∣ 9 * 11 * a * b ∧ d < 9 * 11 * a * b)) = true →
      (List.range' 1 65).all (fun e => (e % 2 != 0) || decide (e ∈ holes) ||
        (subsetMask ((baseDivs 2 [11, a, b]).filter (· < 66))).testBit e) = true →
      checkPair a b holes = true → n.Pseudoperfect := by
    intro a b holes hpa hpb hnd hdivs htab hchk
    subst a; subst b
    have hndf : ((baseDivs 2 [11, p4, p5]).filter (· < 66)).Nodup := hnd.filter _
    have hdivf : ((baseDivs 2 [11, p4, p5]).filter (· < 66)).all
        (fun d => decide (d ∣ 9 * 11 * p4 * p5 ∧ d < 9 * 11 * p4 * p5)) = true := by
      rw [List.all_eq_true]
      intro d hd
      rw [List.mem_filter] at hd
      exact List.all_eq_true.mp hdivs d hd.1
    rcases smallBasePseudo P hdvd_pair _ holes hndf hdivf htab heven helt with hp | hhole
    · exact hp
    · exact False.elim (checkPair_sound P ho hn9 h hlen hhole hchk)
  rcases hp45 with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact handle 17 19 [2, 6, 8, 16] rfl rfl (strictlyInc_nodup (by decide +kernel)) (by decide +kernel) (by decide +kernel) check_17_19
  · exact handle 17 23 [2, 6, 8, 16, 22, 58] rfl rfl (strictlyInc_nodup (by decide +kernel)) (by decide +kernel) (by decide +kernel) check_17_23
  · exact handle 17 29 [2, 6, 8, 16, 22] rfl rfl (strictlyInc_nodup (by decide +kernel)) (by decide +kernel) (by decide +kernel) check_17_29
  · exact handle 19 23 [2, 6, 8, 16, 18, 50] rfl rfl (strictlyInc_nodup (by decide +kernel)) (by decide +kernel) (by decide +kernel) check_19_23
  · exact handle 19 29 [2, 6, 8, 16, 18, 26] rfl rfl (strictlyInc_nodup (by decide +kernel)) (by decide +kernel) (by decide +kernel) check_19_29

private lemma sorted_3_11 {n : ℕ} (ho : Odd n) (hn : n ≠ 0) (h3 : n.factorization 3 = 2)
    (hn5 : ¬ 5 ∣ n) (hn7 : ¬ 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ tail8, n.primeFactors.sort = 3 :: 11 :: tail8 := by
  have h3dvd : 3 ∣ n := (by decide : 3 ∣ 9).trans (by simpa [h3] using Nat.ordProj_dvd n 3)
  have hm3 : 3 ∈ n.primeFactors.sort := (Finset.mem_sort (r := (· ≤ ·))).mpr
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn⟩)
  have hm11 : 11 ∈ n.primeFactors.sort := (Finset.mem_sort (r := (· ≤ ·))).mpr
    (Nat.mem_primeFactors.mpr ⟨by decide, h11, hn⟩)
  cases hs : n.primeFactors.sort with
  | nil => simp [hs] at hm3
  | cons a rest =>
    have haP : a ∈ n.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs])
    have haPrime := Nat.prime_of_mem_primeFactors haP
    have haOdd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors haP)
    have hsort : (a :: rest).Pairwise (· < ·) :=
      hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
    have ha3 : a = 3 := by
      rw [hs] at hm3
      rcases List.mem_cons.mp hm3 with he | hm
      · exact he.symm
      · have hle := (List.pairwise_cons.mp hsort).1 3 hm
        have := haPrime.two_le; obtain ⟨t, rfl⟩ := haOdd; omega
    subst a
    cases rest with
    | nil => rw [hs] at hm11; simp at hm11
    | cons b tail8 =>
      refine ⟨tail8, ?_⟩
      have hbP : b ∈ n.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs])
      have hbPrime := Nat.prime_of_mem_primeFactors hbP
      have hbdvd := Nat.dvd_of_mem_primeFactors hbP
      have hbOdd := ho.of_dvd_nat hbdvd
      have hsort' : (3 :: b :: tail8).Pairwise (· < ·) :=
        hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
      have hb3 : 3 < b := (List.pairwise_cons.mp hsort').1 b (by simp)
      have hb11 : b ≤ 11 := by
        rw [hs] at hm11
        rcases List.mem_cons.mp hm11 with h1 | h2
        · omega
        · rcases List.mem_cons.mp h2 with h2' | h3'
          · exact h2'.symm.le
          · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hsort').2).1 11 h3').le
      have hb_cases : b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 := by
        obtain ⟨t, rfl⟩ := hbOdd; omega
      rcases hb_cases with rfl | rfl | rfl | rfl
      · exact absurd hbdvd hn5
      · exact absurd hbdvd hn7
      · exact ((by decide : ¬ Nat.Prime 9) hbPrime).elim
      · rfl

private lemma initialRest9 {n : ℕ} {tail8 : List ℕ} (P : Problem n) (ho : Odd n)
    (h3 : n.factorization 3 = 2) (hs : n.primeFactors.sort = 3 :: 11 :: tail8) :
    Rest n 9 (11 :: tail8) := by
  have hsort : (3 :: 11 :: tail8).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hpair := List.pairwise_cons.mp hsort
  have hmem (p : ℕ) (hp : p ∈ 11 :: tail8) : p ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hs]
    exact List.mem_cons_of_mem _ hp
  refine ⟨hpair.2, fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp),
    fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem p hp)), ?_, ?_, ?_⟩
  · intro p hp
    have hq := hmem p hp
    exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      P.abundant.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
  · intro p hp hd
    have hpp := Nat.prime_of_mem_primeFactors (hmem p hp)
    have h' := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp
      (hpp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hd))
    exact (hpair.1 p hp).ne h'.symm
  · have he := Nat.prod_primeFactors_pow_factorization P.abundant.pos.ne'
    rw [← Finset.sort_toFinset n.primeFactors (· ≤ ·),
      List.prod_toFinset _ (Finset.sort_nodup n.primeFactors (· ≤ ·)), hs] at he
    simp only [List.prod_cons, numProd, List.map_cons, h3, show (3 : ℕ) ^ 2 = 9 by decide] at he ⊢
    exact he

theorem h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.H3 := by
  intro n hn ho ha hprim hcard h3 hn5 hn7 h11
  have P : Problem n := ⟨hn, ha, hprim⟩
  obtain ⟨tail8, hsort⟩ := sorted_3_11 ho ha.pos.ne' h3 hn5 hn7 h11
  have hlen0 : n.primeFactors.sort.length = 10 := by simpa using hcard
  rw [hsort] at hlen0
  have hlen8 : tail8.length = 8 := by simp only [List.length_cons] at hlen0; omega
  have h := initialRest9 P ho h3 hsort
  obtain _ | ⟨p4, tail7⟩ := tail8
  · simp at hlen8
  obtain _ | ⟨p5, tail6⟩ := tail7
  · simp at hlen8
  obtain _ | ⟨p6, qs⟩ := tail6
  · simp at hlen8
  have hlen5 : qs.length = 5 := by simp only [List.length_cons] at hlen8; omega
  have hpairs := pair_cases P h hlen5
  have hm_ge : ∀ a b, p4 = a → p5 = b → 9 * 11 * a * b ≤ 9 * numProd n [11, a, b] := by
    intro a b ha_eq hb_eq
    subst a; subst b
    have h1 : 11 ≤ 11 ^ n.factorization 11 := Nat.le_self_pow (by have := h.exp 11 (by simp); omega) 11
    have h2 : p4 ≤ p4 ^ n.factorization p4 := Nat.le_self_pow (by have := h.exp p4 (by simp); omega) p4
    have h3' : p5 ≤ p5 ^ n.factorization p5 := Nat.le_self_pow (by have := h.exp p5 (by simp); omega) p5
    simp only [numProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hx : 9 * 11 * p4 * p5 = 9 * (11 * (p4 * p5)) := by ring
    rw [hx]
    exact Nat.mul_le_mul_left 9 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3'))
  have hdense : Dense n := by
    rcases hpairs with ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact cover_pair P h hlen5 (by decide) (by decide) (by decide +kernel) (hm_ge 13 17 rfl rfl)
        (by decide) (by decide) (by decide +kernel) (h.push.push.lower_next le_rfl p6 (by simp)) (by decide +kernel)
    · exact cover_pair P h hlen5 (by decide) (by decide) (by decide +kernel) (hm_ge 13 19 rfl rfl)
        (by decide) (by decide) (by decide +kernel) (h.push.push.lower_next le_rfl p6 (by simp)) (by decide +kernel)
    · exact cover_pair P h hlen5 (by decide) (by decide) (by decide +kernel) (hm_ge 13 23 rfl rfl)
        (by decide) (by decide) (by decide +kernel) (h.push.push.lower_next le_rfl p6 (by simp)) (by decide +kernel)
    · exact cover_pair P h hlen5 (by decide) (by decide) (by decide +kernel) (hm_ge 13 29 rfl rfl)
        (by decide) (by decide) (by decide +kernel) (h.push.push.lower_next le_rfl p6 (by simp)) (by decide +kernel)
    · exact cover_pair P h hlen5 (by decide) (by decide) (by decide +kernel) (hm_ge 13 31 rfl rfl)
        (by decide) (by decide) (by decide +kernel) (h.push.push.lower_next le_rfl p6 (by simp)) (by decide +kernel)
    · exact cover_pair P h hlen5 (by decide) (by decide) (by decide +kernel) (hm_ge 17 19 rfl rfl)
        (by decide) (by decide) (by decide +kernel) (h.push.push.lower_next le_rfl p6 (by simp)) (by decide +kernel)
    · exact cover_pair P h hlen5 (by decide) (by decide) (by decide +kernel) (hm_ge 17 23 rfl rfl)
        (by decide) (by decide) (by decide +kernel) (h.push.push.lower_next le_rfl p6 (by simp)) (by decide +kernel)
    · exact cover_pair P h hlen5 (by decide) (by decide) (by decide +kernel) (hm_ge 17 29 rfl rfl)
        (by decide) (by decide) (by decide +kernel) (h.push.push.lower_next le_rfl p6 (by simp)) (by decide +kernel)
    · have hR0 : Ratio 9 13 9 := by simp [Ratio, sigma_nine]
      have hR4 : Ratio (9 * numProd n [11, 19, 23]) (13 * 11 * 19 * 23) (9 * 10 * 18 * 22) := by
        simpa [numProd, mul_assoc] using (((hR0.push h).push h.push).push h.push.push)
      have hp6_lt : p6 < 41 := by
        by_contra! hge
        exact hR4.excludes P (h.pushList (xs := [11, 19, 23])) (by decide) (by decide : 2 ≤ 41)
          ((h.pushList (xs := [11, 19, 23])).all_ge_head hge)
          (by simpa [hlen5] using (by decide +kernel :
            (13 * 11 * 19 * 23) * (sharpBounds 6 41).1 ≤ 2 * (9 * 10 * 18 * 22) * (sharpBounds 6 41).2))
      have hp6_lo : 25 ≤ p6 := h.push.push.lower_next le_rfl p6 (by simp)
      have hp6_odd := h.odd p6 (by simp)
      have hp6_p := h.prime p6 (by simp)
      have hp6_cases : p6 = 29 ∨ p6 = 31 ∨ p6 = 37 := by
        obtain ⟨t, ht⟩ := hp6_odd
        have hh : p6 = 25 ∨ p6 = 27 ∨ p6 = 29 ∨ p6 = 31 ∨ p6 = 33 ∨ p6 = 35 ∨ p6 = 37 ∨ p6 = 39 := by omega
        rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ((by decide : ¬ Nat.Prime 25) hp6_p).elim
        · exact ((by decide : ¬ Nat.Prime 27) hp6_p).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact ((by decide : ¬ Nat.Prime 33) hp6_p).elim
        · exact ((by decide : ¬ Nat.Prime 35) hp6_p).elim
        · exact Or.inr (Or.inr rfl)
        · exact ((by decide : ¬ Nat.Prime 39) hp6_p).elim
      exact cover_19_23 P h hlen5 hp6_cases
    · exact cover_pair P h hlen5 (by decide) (by decide) (by decide +kernel) (hm_ge 19 29 rfl rfl)
        (by decide) (by decide) (by decide +kernel) (h.push.push.lower_next le_rfl p6 (by simp)) (by decide +kernel)
  by_cases he : 66 ≤ sigma 1 n - 2 * n
  · exact hdense.toPseudo P (by omega) he
  have helt : sigma 1 n - 2 * n < 66 := by omega
  have hn9 : 9 ∣ n := by
    have := Nat.ordProj_dvd n 3
    simpa [h3] using this
  rcases hpairs with ⟨rfl, _⟩ | hp45
  · have h13_dvd : 13 ∣ n := by
      have h13p : 13 ∣ 13 ^ n.factorization 13 := by simpa only [pow_one] using Nat.pow_dvd_pow 13 (h.exp 13 (by simp))
      exact (dvd_mul_of_dvd_left h13p _).trans (h.push.eq_mul ▸ dvd_mul_left _ _)
    have h117 : 117 ∣ n := (show Nat.Coprime 9 13 by decide).mul_dvd_of_dvd_of_dvd hn9 h13_dvd
    have hsig13 : 13 ∣ sigma 1 n := by rw [h.sigma_eq, sigma_nine]; exact dvd_mul_right 13 _
    exact small13Pseudo P h117 hsig13 helt
  · have heven := even_excess P ho hsort hlen8 h
    exact close_17_or_19 P ho hn9 heven helt h hlen5 hp45

end OMA.P_Erdos470_H2R1H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.H3 :=
  OMA.P_Erdos470_H2R1H3.h3_proof
