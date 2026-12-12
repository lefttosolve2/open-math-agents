import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1

/-!
# Vacuity of odd primitive abundant numbers below 10^21 with 9 prime factors, not 5 | n, 7 | n, and v_3(n) = 16

Every odd primitive abundant number n < 10^21 with 9 distinct prime factors, not 5 | n, 7 | n,
and n.factorization 3 = 16 is vacuously pseudoperfect (no such n exists).
Writing n = 3^16 * m with m = 7^b * p3^e3 * ... * p9^e9 <= MMAX = floor((10^21 - 1) / 3^16),
a kernel-verified branch-and-bound with 2- and 3-variable (n/3)-deficiency AM-GM pruning,
B/A prime jumps, and O(1) last-prime interval elimination (using n.Abundant + (n/3).Deficient)
refutes every branch in ~22s under default heartbeats.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H2
-- Credit: @para1lel

namespace Erdos470Card9Not5Div7V3Eq16

open Finset ArithmeticFunction

private abbrev A16 : ℕ := 43046721
private abbrev A16_2 : ℕ := 86093442
private abbrev S16 : ℕ := 64570081
private abbrev A15_2 : ℕ := 28697814
private abbrev S15 : ℕ := 21523360
private abbrev MMAX : ℕ := 23230573125418

/- Part 1: Basic arithmetic, powSum, AM-GM, and list product helpers -/

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private lemma sigma_three_pow_identity (e : ℕ) :
    2 * sigma 1 (3 ^ e) + 1 = 3 ^ (e + 1) := by
  have hsum : 2 * (∑ i ∈ Finset.range (e + 1), (3 : ℕ) ^ i) + 1 = 3 ^ (e + 1) := by
    induction e with
    | zero => decide
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ' 3 (k + 1)]
      linarith only [ih]
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  exact hsum

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  unfold Nat.Abundant at ha
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_3_16 : sigma 1 (3 ^ 16) = S16 := by
  have h := sigma_three_pow_identity 16
  have h3 : (3 : ℕ) ^ (16 + 1) = 129140163 := by norm_num
  rw [h3] at h
  generalize sigma 1 (3 ^ 16) = X at h ⊢
  dsimp [S16]; omega

private lemma sigma_3_15 : sigma 1 (3 ^ 15) = S15 := by
  have h := sigma_three_pow_identity 15
  have h3 : (3 : ℕ) ^ (15 + 1) = 43046721 := by norm_num
  rw [h3] at h
  generalize sigma 1 (3 ^ 15) = X at h ⊢
  dsimp [S15]; omega

private def powSum (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p ^ i

private lemma powSum_zero (p : ℕ) : powSum p 0 = 1 := by simp [powSum]
private lemma powSum_one (p : ℕ) : powSum p 1 = 1 + p := by simp [powSum, Finset.sum_range_succ]
private lemma powSum_succ (p e : ℕ) : powSum p (e + 1) = powSum p e + p ^ (e + 1) := by
  simp [powSum, Finset.sum_range_succ]

private lemma powSum_mul_sub_one (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * powSum p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [powSum_zero]; omega
  | succ k ih =>
    rw [powSum_succ, mul_add]
    have h1 : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have hp1 : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ (k + 1) + p ^ (k + 1) = (p - 1 + 1) * p ^ (k + 1) := by ring
        _ = p * p ^ (k + 1) := by rw [hp1]
        _ = p ^ (k + 1 + 1) := (pow_succ' p (k + 1)).symm
    omega

private lemma powSum_ge_one_add_mul (p e : ℕ) (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * powSum p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h1 : p ^ k + p ^ (k + 1) ≤ powSum p (k + 1) := by
    rw [powSum_succ]
    cases k with
    | zero => simp [powSum_zero]
    | succ j => rw [powSum_succ]; omega
  have h2 := Nat.mul_le_mul_left p h1
  calc (p + 1) * p ^ (k + 1) = p * (p ^ k + p ^ (k + 1)) := by rw [pow_succ']; ring
    _ ≤ p * powSum p (k + 1) := h2

private lemma powSum_ceiling {r p e : ℕ} (hr : 2 ≤ r) (hrp : r ≤ p) :
    (r - 1) * powSum p e < r * p ^ e := by
  have hp : 2 ≤ p := le_trans hr hrp
  have h1 := powSum_mul_sub_one p e hp
  have h2 : (r - 1) * (p - 1) * powSum p e < r * (p - 1) * p ^ e := by
    have h3 : (p - 1) * powSum p e < p * p ^ e := by rw [← pow_succ']; omega
    have h4 : (r - 1) * ((p - 1) * powSum p e) < (r - 1) * (p * p ^ e) :=
      Nat.mul_lt_mul_of_pos_left h3 (by omega)
    have h5 : (r - 1) * p ≤ r * (p - 1) := by
      have h5' : (r - 1) * p + p = r * p := by
        have : r - 1 + 1 = r := by omega
        calc (r - 1) * p + p = (r - 1 + 1) * p := by ring
          _ = r * p := by rw [this]
      have h5'' : r * (p - 1) + r = r * p := by
        have : p - 1 + 1 = p := by omega
        calc r * (p - 1) + r = r * (p - 1 + 1) := by ring
          _ = r * p := by rw [this]
      omega
    have h6 : (r - 1) * p * p ^ e ≤ r * (p - 1) * p ^ e := Nat.mul_le_mul_right _ h5
    calc (r - 1) * (p - 1) * powSum p e = (r - 1) * ((p - 1) * powSum p e) := by ring
      _ < (r - 1) * (p * p ^ e) := h4
      _ = (r - 1) * p * p ^ e := by ring
      _ ≤ r * (p - 1) * p ^ e := h6
  have h2' : (p - 1) * ((r - 1) * powSum p e) < (p - 1) * (r * p ^ e) := by
    calc (p - 1) * ((r - 1) * powSum p e) = (r - 1) * (p - 1) * powSum p e := by ring
      _ < r * (p - 1) * p ^ e := h2
      _ = (p - 1) * (r * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h2'

private lemma amgm2 (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma amgm3 (a b c : ℕ) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  zify
  have h1 : 0 ≤ ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) := by
    positivity
  have h2 : 0 ≤ (a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 + (c : ℤ) * ((a : ℤ) - b) ^ 2 := by
    positivity
  linarith

private def prodVal (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun x => x.1 ^ x.2).prod
private def sigVal (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun x => powSum x.1 x.2).prod

private lemma prodVal_cons (x : ℕ × ℕ) (tl : List (ℕ × ℕ)) :
    prodVal (x :: tl) = x.1 ^ x.2 * prodVal tl := rfl

private lemma sigVal_cons (x : ℕ × ℕ) (tl : List (ℕ × ℕ)) :
    sigVal (x :: tl) = powSum x.1 x.2 * sigVal tl := rfl

private lemma prodVal_pos {fs : List (ℕ × ℕ)} (h : ∀ x ∈ fs, 1 ≤ x.1) : 0 < prodVal fs := by
  induction fs with
  | nil => simp [prodVal]
  | cons x tl ih =>
    rw [prodVal_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)) _) (ih fun y hy => h y (by simp [hy]))

private lemma coprime_of_lt_primes {A : ℕ} {fs : List (ℕ × ℕ)}
    (hcop : ∀ x ∈ fs, Nat.Coprime A x.1) : Nat.Coprime A (prodVal fs) := by
  induction fs with
  | nil => simp [prodVal]
  | cons x tl ih =>
    rw [prodVal_cons]
    exact Nat.Coprime.mul_right ((hcop x (by simp)).pow_right x.2)
      (ih fun y hy => hcop y (by simp [hy]))

private lemma sigVal_eq_sigma_prodVal :
    ∀ {pref : List (ℕ × ℕ)},
      pref.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ pref, x.1.Prime) →
      sigVal pref = sigma 1 (prodVal pref)
  | [], _, _ => by simp [sigVal, prodVal]
  | x :: tl, hpw, hpr => by
    rw [sigVal_cons, prodVal_cons]
    have hxp : x.1.Prime := hpr x (by simp)
    have hcop_tl : Nat.Coprime (x.1 ^ x.2) (prodVal tl) := by
      apply Nat.Coprime.pow_left
      have hlt_all := (List.pairwise_cons.mp hpw).1
      have hpr_tl : ∀ y ∈ tl, y.1.Prime := fun y hy => hpr y (by simp [hy])
      clear hpw hpr
      induction tl with
      | nil => simp [prodVal]
      | cons y tl' iht =>
        rw [prodVal_cons]
        apply Nat.Coprime.mul_right
        · apply Nat.Coprime.pow_right
          exact (Nat.coprime_primes hxp (hpr_tl y (by simp))).mpr (ne_of_lt (hlt_all y (by simp)))
        · exact iht (fun z hz => hlt_all z (by simp [hz]))
            (fun z hz => hpr_tl z (by simp [hz]))
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_tl,
      sigma_one_apply_prime_pow hxp,
      sigVal_eq_sigma_prodVal (List.pairwise_cons.mp hpw).2 (fun y hy => hpr y (by simp [hy]))]
    rfl

/- Part 2: Complete prime list and ceiling/product bounds -/

private def primesSmall : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
   281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383]

private def noPrimeBetween (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun i => !decide (Nat.Prime (lo + i))

private def primesComplete : List ℕ → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
    decide (p < q) && noPrimeBetween (p + 1) q && primesComplete (q :: rest)

private lemma primesComplete_tail {p : ℕ} {ps : List ℕ}
    (h : primesComplete (p :: ps) = true) : primesComplete ps = true := by
  cases ps with
  | nil => rfl
  | cons q rest => simp only [primesComplete, Bool.and_eq_true] at h; exact h.2

private lemma next_prime_ge {p q r : ℕ} {rest : List ℕ}
    (hcomp : primesComplete (p :: q :: rest) = true) (hr : r.Prime) (hpr : p < r) :
    q ≤ r := by
  simp only [primesComplete, Bool.and_eq_true, decide_eq_true_eq] at hcomp
  by_contra! hlt
  have hnb := List.all_eq_true.mp hcomp.1.2 (r - (p + 1)) (List.mem_range.mpr (by omega))
  have heq : p + 1 + (r - (p + 1)) = r := by omega
  rw [heq] at hnb
  simp [hr] at hnb

private lemma tail_bound_of_complete :
    ∀ {ps qs : List ℕ},
      primesComplete ps = true →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime) →
      (∀ a ∈ ps.head?, ∀ b ∈ qs.head?, a ≤ b) →
      qs.length ≤ ps.length →
      List.Forall₂ (· ≤ ·) (ps.take qs.length) qs
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | p :: ps, q :: qs, hcomp, hpw, hpr, hhead, hlen => by
    simp only [List.length_cons, List.take_succ_cons]
    have hpq : p ≤ q := hhead p rfl q rfl
    apply List.Forall₂.cons hpq
    apply tail_bound_of_complete (primesComplete_tail hcomp) (List.pairwise_cons.mp hpw).2
      (fun r hr => hpr r (by simp [hr]))
    · intro a ha b hb
      cases ps with
      | nil => simp at ha
      | cons p' ps' =>
        cases qs with
        | nil => simp at hb
        | cons q' qs' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
          subst ha; subst hb
          have hqq' : q < q' := (List.pairwise_cons.mp hpw).1 q' (by simp)
          exact next_prime_ge hcomp (hpr q' (by simp)) (lt_of_le_of_lt hpq hqq')
    · simp only [List.length_cons] at hlen; omega

private lemma prod_le_prodVal :
    ∀ {rs : List ℕ} {fs : List (ℕ × ℕ)},
      List.Forall₂ (· ≤ ·) rs (fs.map Prod.fst) →
      (∀ x ∈ fs, 1 ≤ x.2) →
      rs.prod ≤ prodVal fs
  | [], [], _, _ => by simp [prodVal]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rs, x :: fs, h, he => by
    simp only [List.map_cons, List.forall₂_cons] at h
    rw [List.prod_cons, prodVal_cons]
    have hx : r ≤ x.1 ^ x.2 := h.1.trans (Nat.le_self_pow (by have := he x (by simp); omega) x.1)
    exact Nat.mul_le_mul hx (prod_le_prodVal h.2 fun y hy => he y (by simp [hy]))

private lemma ceiling_list_lt :
    ∀ {rs : List ℕ} {fs : List (ℕ × ℕ)},
      rs ≠ [] →
      (∀ r ∈ rs, 2 ≤ r) →
      List.Forall₂ (· ≤ ·) rs (fs.map Prod.fst) →
      (rs.map (· - 1)).prod * sigVal fs < rs.prod * prodVal fs
  | [], _, hne, _, _ => absurd rfl hne
  | r :: rs', fs, _, hr, h => by
    cases fs with
    | nil => simp at h
    | cons x fs' =>
      simp only [List.map_cons, List.forall₂_cons] at h
      simp only [List.map_cons, List.prod_cons, sigVal_cons, prodVal_cons]
      have hstep : (r - 1) * powSum x.1 x.2 < r * x.1 ^ x.2 :=
        powSum_ceiling (hr r (by simp)) h.1
      cases rs' with
      | nil =>
        cases fs' with
        | nil => simpa [sigVal, prodVal] using hstep
        | cons _ _ => simp at h
      | cons r' rs'' =>
        have hih := ceiling_list_lt (by simp) (fun y hy => hr y (by simp [hy])) h.2
        calc ((r - 1) * ((r' :: rs'').map (· - 1)).prod) * (powSum x.1 x.2 * sigVal fs')
            = ((r - 1) * powSum x.1 x.2) * (((r' :: rs'').map (· - 1)).prod * sigVal fs') := by ring
          _ < (r * x.1 ^ x.2) * ((r' :: rs'').prod * prodVal fs') :=
            Nat.mul_lt_mul_of_lt_of_lt hstep hih
          _ = (r * (r' :: rs'').prod) * (x.1 ^ x.2 * prodVal fs') := by ring

private lemma primesSmall_complete : primesComplete primesSmall = true := by decide +kernel
private lemma primesSmall_ge2 : ∀ p ∈ primesSmall, 2 ≤ p := by decide

/- Part 3: Certified kernel branch-and-bound with AM-GM pruning and O(1) k=1 elimination -/

private def prodTake : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, p :: rest => p * prodTake k rest

private lemma prodTake_zero_of_lt : ∀ k ps, ps.length < k → prodTake k ps = 0
  | 0, _, h => by omega
  | _ + 1, [], _ => rfl
  | k + 1, p :: rest, h => by
    simp only [prodTake, prodTake_zero_of_lt k rest (by simp only [List.length_cons] at h; omega), mul_zero]

private lemma prodTake_eq : ∀ k ps, k ≤ ps.length → prodTake k ps = (ps.take k).prod
  | 0, _, _ => by simp [prodTake]
  | _ + 1, [], h => by simp at h
  | k + 1, p :: rest, h => by
    simp only [prodTake, List.take_succ_cons, List.prod_cons]
    rw [prodTake_eq k rest (by simp only [List.length_cons] at h; omega)]

private def ratioLoop : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, num, den => decide (num ≤ den)
  | _ + 1, [], _, _ => false
  | k + 1, p :: rest, num, den => ratioLoop k rest (num * p) (den * (p - 1))

private lemma ratioLoop_spec :
    ∀ k ps num den, ratioLoop k ps num den = true →
      k ≤ ps.length ∧ num * (ps.take k).prod ≤ den * ((ps.take k).map (· - 1)).prod
  | 0, _, num, den, h => by simpa [ratioLoop] using h
  | _ + 1, [], _, _, h => by simp [ratioLoop] at h
  | k + 1, p :: rest, num, den, h => by
    obtain ⟨hlen, hle⟩ := ratioLoop_spec k rest (num * p) (den * (p - 1)) h
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    simp only [List.take_succ_cons, List.map_cons, List.prod_cons]
    calc num * (p * (rest.take k).prod) = (num * p) * (rest.take k).prod := by ring
      _ ≤ (den * (p - 1)) * ((rest.take k).map (· - 1)).prod := hle
      _ = den * ((p - 1) * ((rest.take k).map (· - 1)).prod) := by ring

private def dropLt : ℕ → List ℕ → List ℕ
  | _, [] => []
  | lb, p :: rest => if decide (p < lb) then dropLt lb rest else p :: rest

private lemma dropLt_spec (lb q : ℕ) (hq : q.Prime) (hlb : lb ≤ q) :
    ∀ ps : List ℕ, primesComplete ps = true → (∀ a ∈ ps.head?, a ≤ q) →
      primesComplete (dropLt lb ps) = true ∧ (∀ a ∈ (dropLt lb ps).head?, a ≤ q)
  | [], _, _ => ⟨rfl, fun _ h => by simp [dropLt] at h⟩
  | p :: rest, hcomp, hhead => by
    unfold dropLt
    by_cases hlt : p < lb
    · simp only [hlt, decide_true, ↓reduceIte]
      apply dropLt_spec lb q hq hlb rest (primesComplete_tail hcomp)
      intro a ha
      cases rest with
      | nil => simp at ha
      | cons r rest' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact next_prime_ge hcomp hq (lt_of_lt_of_le hlt hlb)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hcomp, hhead⟩

private lemma dropLt_ge2 (lb : ℕ) :
    ∀ ps : List ℕ, (∀ p ∈ ps, 2 ≤ p) → ∀ p ∈ dropLt lb ps, 2 ≤ p
  | [], _ => fun _ h => by simp [dropLt] at h
  | p :: rest, h => by
    unfold dropLt
    split_ifs
    · exact dropLt_ge2 lb rest (fun q hq => h q (by simp [hq]))
    · exact h

private def lbPruned (k lb P_m S_m : ℕ) : Bool :=
  if decide (lb ≤ 1) then false
  else
    decide (MMAX < P_m * lb ^ k) ||
    decide (S16 * S_m * lb ^ k ≤ A16_2 * P_m * (lb - 1) ^ k)

private lemma lb_pow_le_prodVal {lb : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, (∀ x ∈ fs, lb ≤ x.1 ∧ 1 ≤ x.2) → lb ^ fs.length ≤ prodVal fs
  | [], _ => by simp [prodVal]
  | x :: tl, h => by
    simp only [List.length_cons, pow_succ', prodVal_cons]
    have hx := h x (by simp)
    have h1 : lb ≤ x.1 ^ x.2 := hx.1.trans (Nat.le_self_pow (by omega) x.1)
    exact Nat.mul_le_mul h1 (lb_pow_le_prodVal fun y hy => h y (by simp [hy]))

private lemma lbPruned_sound {k lb P_m S_m : ℕ} {fs : List (ℕ × ℕ)}
    (hk : 1 ≤ k) (hpr : lbPruned k lb P_m S_m = true) (hlen : fs.length = k)
    (hlb : ∀ x ∈ fs, lb ≤ x.1 ∧ 1 ≤ x.2)
    (hhi : P_m * prodVal fs ≤ MMAX)
    (hab : A16_2 * (P_m * prodVal fs) < S16 * (S_m * sigVal fs)) : False := by
  unfold lbPruned at hpr
  by_cases h1 : lb ≤ 1
  · simp [h1] at hpr
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hpr
    have hlb2 : 2 ≤ lb := by omega
    rcases hpr with hprod | hrat
    · have hpow : lb ^ k ≤ prodVal fs := by rw [← hlen]; exact lb_pow_le_prodVal hlb
      have hmul : P_m * lb ^ k ≤ P_m * prodVal fs := Nat.mul_le_mul_left P_m hpow
      omega
    · have hceil : ∀ l : List (ℕ × ℕ), l ≠ [] → (∀ x ∈ l, lb ≤ x.1 ∧ 1 ≤ x.2) →
          (lb - 1) ^ l.length * sigVal l < lb ^ l.length * prodVal l := by
        intro l
        induction l with
        | nil => intro hne; exact absurd rfl hne
        | cons x tl ih =>
          intro _ hl
          have hx := hl x (by simp)
          simp only [List.length_cons, pow_succ', sigVal_cons, prodVal_cons]
          have hstep : (lb - 1) * powSum x.1 x.2 < lb * x.1 ^ x.2 := powSum_ceiling hlb2 hx.1
          cases tl with
          | nil => simpa [sigVal, prodVal] using hstep
          | cons y tl' =>
            have hih := ih (by simp) (fun z hz => hl z (by simp [hz]))
            calc ((lb - 1) * (lb - 1) ^ (y :: tl').length) * (powSum x.1 x.2 * sigVal (y :: tl'))
                = ((lb - 1) * powSum x.1 x.2) * ((lb - 1) ^ (y :: tl').length * sigVal (y :: tl')) := by ring
              _ < (lb * x.1 ^ x.2) * (lb ^ (y :: tl').length * prodVal (y :: tl')) :=
                Nat.mul_lt_mul_of_lt_of_lt hstep hih
              _ = (lb * lb ^ (y :: tl').length) * (x.1 ^ x.2 * prodVal (y :: tl')) := by ring
      have hne : fs ≠ [] := by intro h0; simp [h0] at hlen; omega
      have hc := hceil fs hne hlb
      rw [hlen] at hc
      have hS_pos : 0 < S16 * S_m := by
        by_contra! h0; have : S16 * S_m = 0 := by omega
        have h1' : S16 * (S_m * sigVal fs) = (S16 * S_m) * sigVal fs := by ring
        rw [h1', this, zero_mul] at hab; omega
      have hmul1 : (S16 * S_m) * ((lb - 1) ^ k * sigVal fs) < (S16 * S_m) * (lb ^ k * prodVal fs) :=
        Nat.mul_lt_mul_of_pos_left hc hS_pos
      have hmul2 : (S16 * S_m * lb ^ k) * prodVal fs ≤ (A16_2 * P_m * (lb - 1) ^ k) * prodVal fs :=
        Nat.mul_le_mul_right _ hrat
      have hmul3 : (lb - 1) ^ k * (S16 * (S_m * sigVal fs)) < (lb - 1) ^ k * (A16_2 * (P_m * prodVal fs)) := by
        calc (lb - 1) ^ k * (S16 * (S_m * sigVal fs)) = (S16 * S_m) * ((lb - 1) ^ k * sigVal fs) := by ring
          _ < (S16 * S_m) * (lb ^ k * prodVal fs) := hmul1
          _ = (S16 * S_m * lb ^ k) * prodVal fs := by ring
          _ ≤ (A16_2 * P_m * (lb - 1) ^ k) * prodVal fs := hmul2
          _ = (lb - 1) ^ k * (A16_2 * (P_m * prodVal fs)) := by ring
      have := Nat.lt_of_mul_lt_mul_left hmul3
      omega

private def amgmPruned (k P_m S_m : ℕ) : Bool :=
  if decide (k = 2) then
    if decide (A15_2 * P_m ≤ S15 * S_m) then true
    else
      let D0 := A15_2 * P_m - S15 * S_m
      let B := 2 * S15 * S_m
      decide (MMAX * (D0 * D0) < P_m * (B * B))
  else if decide (k = 3) then
    if decide (A15_2 * P_m ≤ S15 * S_m) then true
    else
      let D0 := A15_2 * P_m - S15 * S_m
      let B := 3 * S15 * S_m
      decide (MMAX * (D0 * D0 * D0) < P_m * (B * B * B))
  else false

private lemma amgmPruned_sound {k P_m S_m : ℕ} {fs : List (ℕ × ℕ)}
    (hpr : amgmPruned k P_m S_m = true) (hlen : fs.length = k)
    (hfac : ∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2)
    (hhi : P_m * prodVal fs ≤ MMAX)
    (hdef3 : S15 * (S_m * sigVal fs) < A15_2 * (P_m * prodVal fs)) : False := by
  unfold amgmPruned at hpr
  by_cases hk2 : k = 2
  · subst hk2
    simp only [decide_true, ↓reduceIte] at hpr
    rcases fs with _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩ <;> simp at hlen
    have hx1 := hfac x1 (by simp)
    have hx2 := hfac x2 (by simp)
    simp only [prodVal, sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhi hdef3
    set Q := x1.1 * x2.1
    have hQ_pos : 0 < Q := Nat.mul_pos hx1.1.pos hx2.1.pos
    have hP_pos : 0 < x1.1 ^ x1.2 * x2.1 ^ x2.2 := Nat.mul_pos (pow_pos hx1.1.pos _) (pow_pos hx2.1.pos _)
    have hQ_le : Q ≤ x1.1 ^ x1.2 * x2.1 ^ x2.2 :=
      Nat.mul_le_mul (Nat.le_self_pow (by omega) x1.1) (Nat.le_self_pow (by omega) x2.1)
    have hmul_ps : ((x1.1 + 1) * (x2.1 + 1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) ≤
        Q * (powSum x1.1 x1.2 * powSum x2.1 x2.2) := by
      have h1 := powSum_ge_one_add_mul x1.1 x1.2 hx1.2
      have h2 := powSum_ge_one_add_mul x2.1 x2.2 hx2.2
      calc ((x1.1 + 1) * (x2.1 + 1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2)
          = ((x1.1 + 1) * x1.1 ^ x1.2) * ((x2.1 + 1) * x2.1 ^ x2.2) := by ring
        _ ≤ (x1.1 * powSum x1.1 x1.2) * (x2.1 * powSum x2.1 x2.2) := Nat.mul_le_mul h1 h2
        _ = Q * (powSum x1.1 x1.2 * powSum x2.1 x2.2) := by dsimp [Q]; ring
    have hstrict : (S15 * S_m) * (Q + (x1.1 + x2.1)) < (A15_2 * P_m) * Q := by
      have hadd : Q + (x1.1 + x2.1) ≤ (x1.1 + 1) * (x2.1 + 1) := by dsimp [Q]; nlinarith
      have h1 : (S15 * S_m) * (Q + (x1.1 + x2.1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) <
          (A15_2 * P_m) * Q * (x1.1 ^ x1.2 * x2.1 ^ x2.2) := by
        calc (S15 * S_m) * (Q + (x1.1 + x2.1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2)
            ≤ (S15 * S_m) * ((x1.1 + 1) * (x2.1 + 1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hadd)
          _ = (S15 * S_m) * (((x1.1 + 1) * (x2.1 + 1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2)) := by ring
          _ ≤ (S15 * S_m) * (Q * (powSum x1.1 x1.2 * powSum x2.1 x2.2)) := Nat.mul_le_mul_left _ hmul_ps
          _ = Q * (S15 * (S_m * (powSum x1.1 x1.2 * powSum x2.1 x2.2))) := by ring
          _ < Q * (A15_2 * (P_m * (x1.1 ^ x1.2 * x2.1 ^ x2.2))) := Nat.mul_lt_mul_of_pos_left hdef3 hQ_pos
          _ = (A15_2 * P_m) * Q * (x1.1 ^ x1.2 * x2.1 ^ x2.2) := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    by_cases hD0 : A15_2 * P_m ≤ S15 * S_m
    · have : (A15_2 * P_m) * Q ≤ (S15 * S_m) * Q := Nat.mul_le_mul_right Q hD0
      have : (S15 * S_m) * Q ≤ (S15 * S_m) * (Q + (x1.1 + x2.1)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      omega
    · simp only [hD0, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpr
      set D0 := A15_2 * P_m - S15 * S_m
      have hlin : (S15 * S_m) * (x1.1 + x2.1) < D0 * Q := by
        have h1 : D0 * Q + (S15 * S_m) * Q = (A15_2 * P_m) * Q := by
          dsimp [D0]; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [mul_add] at hstrict; omega
      have ha2 := amgm2 x1.1 x2.1
      have hsq : ((S15 * S_m) * (x1.1 + x2.1)) ^ 2 < (D0 * Q) ^ 2 := Nat.pow_lt_pow_left hlin (by decide)
      have hB : (2 * S15 * S_m) * (2 * S15 * S_m) * Q < (D0 * D0) * (Q * Q) := by
        calc (2 * S15 * S_m) * (2 * S15 * S_m) * Q
            = (S15 * S_m) ^ 2 * (4 * (x1.1 * x2.1)) := by dsimp [Q]; ring
          _ ≤ (S15 * S_m) ^ 2 * (x1.1 + x2.1) ^ 2 := Nat.mul_le_mul_left _ ha2
          _ = ((S15 * S_m) * (x1.1 + x2.1)) ^ 2 := (mul_pow _ _ 2).symm
          _ < (D0 * Q) ^ 2 := hsq
          _ = (D0 * D0) * (Q * Q) := by ring
      have hB1 : (2 * S15 * S_m) * (2 * S15 * S_m) < (D0 * D0) * Q := by
        have h1 : (2 * S15 * S_m) * (2 * S15 * S_m) * Q < ((D0 * D0) * Q) * Q := by
          calc _ < (D0 * D0) * (Q * Q) := hB
            _ = ((D0 * D0) * Q) * Q := by ring
        exact Nat.lt_of_mul_lt_mul_right h1
      have hP_le : P_m * Q ≤ MMAX := le_trans (Nat.mul_le_mul_left P_m hQ_le) hhi
      have hP_pos' : 0 < P_m := by
        by_contra! h0; have : P_m = 0 := by omega
        rw [this, zero_mul, mul_zero] at hdef3; omega
      have hfin : P_m * ((2 * S15 * S_m) * (2 * S15 * S_m)) < MMAX * (D0 * D0) := by
        calc P_m * ((2 * S15 * S_m) * (2 * S15 * S_m))
            < P_m * ((D0 * D0) * Q) := Nat.mul_lt_mul_of_pos_left hB1 hP_pos'
          _ = (P_m * Q) * (D0 * D0) := by ring
          _ ≤ MMAX * (D0 * D0) := Nat.mul_le_mul_right _ hP_le
      omega
  · simp only [hk2, decide_false, Bool.false_eq_true, ↓reduceIte] at hpr
    by_cases hk3 : k = 3
    · subst hk3
      simp only [decide_true, ↓reduceIte] at hpr
      rcases fs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩ <;> simp at hlen
      have hx1 := hfac x1 (by simp)
      have hx2 := hfac x2 (by simp)
      have hx3 := hfac x3 (by simp)
      simp only [prodVal, sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhi hdef3
      set Q := x1.1 * x2.1 * x3.1
      set S3 := x2.1 * x3.1 + x1.1 * x3.1 + x1.1 * x2.1
      have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos hx1.1.pos hx2.1.pos) hx3.1.pos
      have hQ_le : Q ≤ x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2) := by
        have h1 := Nat.mul_le_mul (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx1.2) x1.1)
          (Nat.mul_le_mul (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx2.2) x2.1) (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx3.2) x3.1))
        simpa [Q, mul_assoc] using h1
      have hmul_ps : ((x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1)) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) ≤
          Q * (powSum x1.1 x1.2 * (powSum x2.1 x2.2 * powSum x3.1 x3.2)) := by
        have h1 := powSum_ge_one_add_mul x1.1 x1.2 hx1.2
        have h2 := powSum_ge_one_add_mul x2.1 x2.2 hx2.2
        have h3 := powSum_ge_one_add_mul x3.1 x3.2 hx3.2
        calc ((x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1)) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2))
            = ((x1.1 + 1) * x1.1 ^ x1.2) * (((x2.1 + 1) * x2.1 ^ x2.2) * ((x3.1 + 1) * x3.1 ^ x3.2)) := by ring
          _ ≤ (x1.1 * powSum x1.1 x1.2) * ((x2.1 * powSum x2.1 x2.2) * (x3.1 * powSum x3.1 x3.2)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
          _ = Q * (powSum x1.1 x1.2 * (powSum x2.1 x2.2 * powSum x3.1 x3.2)) := by dsimp [Q]; ring
      have hstrict : (S15 * S_m) * (Q + S3) < (A15_2 * P_m) * Q := by
        have hadd : Q + S3 ≤ (x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1) := by dsimp [Q, S3]; nlinarith
        have h1 : (S15 * S_m) * (Q + S3) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) <
            (A15_2 * P_m) * Q * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) := by
          calc (S15 * S_m) * (Q + S3) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2))
              ≤ (S15 * S_m) * ((x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1)) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hadd)
            _ = (S15 * S_m) * (((x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1)) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2))) := by ring
            _ ≤ (S15 * S_m) * (Q * (powSum x1.1 x1.2 * (powSum x2.1 x2.2 * powSum x3.1 x3.2))) :=
              Nat.mul_le_mul_left _ hmul_ps
            _ = Q * (S15 * (S_m * (powSum x1.1 x1.2 * (powSum x2.1 x2.2 * powSum x3.1 x3.2)))) := by ring
            _ < Q * (A15_2 * (P_m * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)))) :=
              Nat.mul_lt_mul_of_pos_left hdef3 hQ_pos
            _ = (A15_2 * P_m) * Q * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) := by ring
        exact Nat.lt_of_mul_lt_mul_right h1
      by_cases hD0 : A15_2 * P_m ≤ S15 * S_m
      · have : (A15_2 * P_m) * Q ≤ (S15 * S_m) * Q := Nat.mul_le_mul_right Q hD0
        have : (S15 * S_m) * Q ≤ (S15 * S_m) * (Q + S3) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        omega
      · simp only [hD0, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpr
        set D0 := A15_2 * P_m - S15 * S_m
        have hlin : (S15 * S_m) * S3 < D0 * Q := by
          have h1 : D0 * Q + (S15 * S_m) * Q = (A15_2 * P_m) * Q := by
            dsimp [D0]; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          rw [mul_add] at hstrict; omega
        have ha3 := amgm3 (x2.1 * x3.1) (x1.1 * x3.1) (x1.1 * x2.1)
        have hcb : ((S15 * S_m) * S3) ^ 3 < (D0 * Q) ^ 3 := Nat.pow_lt_pow_left hlin (by decide)
        have hB : (3 * S15 * S_m) * (3 * S15 * S_m) * (3 * S15 * S_m) * Q ^ 2 < (D0 * D0 * D0) * (Q * Q ^ 2) := by
          calc (3 * S15 * S_m) * (3 * S15 * S_m) * (3 * S15 * S_m) * Q ^ 2
              = (S15 * S_m) ^ 3 * (27 * ((x2.1 * x3.1) * (x1.1 * x3.1) * (x1.1 * x2.1))) := by dsimp [Q]; ring
            _ ≤ (S15 * S_m) ^ 3 * S3 ^ 3 := Nat.mul_le_mul_left _ ha3
            _ = ((S15 * S_m) * S3) ^ 3 := (mul_pow _ _ 3).symm
            _ < (D0 * Q) ^ 3 := hcb
            _ = (D0 * D0 * D0) * (Q * Q ^ 2) := by ring
        have hB1 : (3 * S15 * S_m) * (3 * S15 * S_m) * (3 * S15 * S_m) < (D0 * D0 * D0) * Q := by
          have h1 : (3 * S15 * S_m) * (3 * S15 * S_m) * (3 * S15 * S_m) * Q ^ 2 < ((D0 * D0 * D0) * Q) * Q ^ 2 := by
            calc _ < (D0 * D0 * D0) * (Q * Q ^ 2) := hB
              _ = ((D0 * D0 * D0) * Q) * Q ^ 2 := by ring
          exact Nat.lt_of_mul_lt_mul_right h1
        have hP_le : P_m * Q ≤ MMAX := le_trans (Nat.mul_le_mul_left P_m hQ_le) hhi
        have hP_pos' : 0 < P_m := by
          by_contra! h0; have : P_m = 0 := by omega
          rw [this, zero_mul, mul_zero] at hdef3; omega
        have hfin : P_m * ((3 * S15 * S_m) * (3 * S15 * S_m) * (3 * S15 * S_m)) < MMAX * (D0 * D0 * D0) := by
          calc P_m * ((3 * S15 * S_m) * (3 * S15 * S_m) * (3 * S15 * S_m))
              < P_m * ((D0 * D0 * D0) * Q) := Nat.mul_lt_mul_of_pos_left hB1 hP_pos'
            _ = (P_m * Q) * (D0 * D0 * D0) := by ring
            _ ≤ MMAX * (D0 * D0 * D0) := Nat.mul_le_mul_right _ hP_le
        omega
    · simp [hk3] at hpr

private def isCompositeSmall (p : ℕ) : Bool :=
  (p > 2 && p % 2 == 0) || (p > 3 && p % 3 == 0) || (p > 13 && p % 13 == 0)

private lemma not_prime_of_isCompositeSmall {p : ℕ} (h : isCompositeSmall p = true) (hp : p.Prime) : False := by
  unfold isCompositeSmall at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (⟨hgt, hmod⟩ | ⟨hgt, hmod⟩) | ⟨hgt, hmod⟩
  · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def checkK1 (P_m S_m minP : ℕ) : Bool :=
  if decide (A16_2 * P_m ≤ S16 * S_m) then true
  else
    let D1 := A16_2 * P_m - S16 * S_m
    let D0 := A15_2 * P_m - S15 * S_m
    let pLo := max minP ((S15 * S_m) / D0 + 1)
    let pHi1 := min ((S16 * S_m - 1) / D1) (MMAX / P_m)
    let okE1 :=
      if decide (pHi1 < pLo) then true
      else if decide (pLo = pHi1) then isCompositeSmall pLo
      else false
    let okE2 :=
      decide (MMAX < P_m * pLo * pLo) || decide (S16 * S_m ≤ D1 * (pLo - 1))
    okE1 && okE2

private lemma checkK1_sound {P_m S_m minP p9 e9 : ℕ}
    (hPpos : 0 < P_m) (hchk : checkK1 P_m S_m minP = true)
    (hdef : S16 * S_m < A16_2 * P_m) (hpr : p9.Prime) (he9 : 1 ≤ e9)
    (hmin : minP ≤ p9) (hhi : P_m * p9 ^ e9 ≤ MMAX)
    (hab : A16_2 * (P_m * p9 ^ e9) < S16 * (S_m * powSum p9 e9))
    (hdef3 : S15 * (S_m * powSum p9 e9) < A15_2 * (P_m * p9 ^ e9)) : False := by
  unfold checkK1 at hchk
  have hnot : decide (A16_2 * P_m ≤ S16 * S_m) = false := decide_eq_false (by omega)
  rw [hnot, if_neg Bool.false_ne_true] at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hokE1, hokE2⟩
  set D1 := A16_2 * P_m - S16 * S_m
  set D0 := A15_2 * P_m - S15 * S_m
  have hD1_pos : 0 < D1 := by dsimp [D1]; omega
  have hD0_lt : S15 * S_m < A15_2 * P_m := by dsimp [S15, A15_2, S16, A16_2] at hdef ⊢; omega
  have hD0_pos : 0 < D0 := by dsimp [D0]; omega
  set pLo := max minP ((S15 * S_m) / D0 + 1)
  have hpLo_le : pLo ≤ p9 := by
    apply max_le hmin
    have hge := powSum_ge_one_add_mul p9 e9 he9
    have hmul : (S15 * S_m) * ((p9 + 1) * p9 ^ e9) < (A15_2 * P_m) * (p9 * p9 ^ e9) := by
      calc (S15 * S_m) * ((p9 + 1) * p9 ^ e9) ≤ (S15 * S_m) * (p9 * powSum p9 e9) := Nat.mul_le_mul_left _ hge
        _ = p9 * (S15 * (S_m * powSum p9 e9)) := by ring
        _ < p9 * (A15_2 * (P_m * p9 ^ e9)) := Nat.mul_lt_mul_of_pos_left hdef3 hpr.pos
        _ = (A15_2 * P_m) * (p9 * p9 ^ e9) := by ring
    have hlt1 : (S15 * S_m) * (p9 + 1) < (A15_2 * P_m) * p9 := by
      have h1 : ((S15 * S_m) * (p9 + 1)) * p9 ^ e9 < ((A15_2 * P_m) * p9) * p9 ^ e9 := by
        calc ((S15 * S_m) * (p9 + 1)) * p9 ^ e9 = (S15 * S_m) * ((p9 + 1) * p9 ^ e9) := by ring
          _ < (A15_2 * P_m) * (p9 * p9 ^ e9) := hmul
          _ = ((A15_2 * P_m) * p9) * p9 ^ e9 := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hlt2 : S15 * S_m < D0 * p9 := by
      have h1 : (S15 * S_m) * (p9 + 1) = (S15 * S_m) * p9 + S15 * S_m := by ring
      have h2 : D0 * p9 + (S15 * S_m) * p9 = (A15_2 * P_m) * p9 := by
        dsimp [D0]; rw [← Nat.add_mul, Nat.sub_add_cancel hD0_lt.le]
      omega
    have hdiv : (S15 * S_m) / D0 < p9 :=
      (Nat.div_lt_iff_lt_mul hD0_pos).mpr (mul_comm p9 D0 ▸ hlt2)
    omega
  by_cases he1 : e9 = 1
  · subst he1
    rw [powSum_one, pow_one] at hab
    rw [pow_one] at hhi
    have hD1_p9 : D1 * p9 < S16 * S_m := by
      have h1 : S16 * (S_m * (1 + p9)) = S16 * S_m + (S16 * S_m) * p9 := by ring
      have h2 : D1 * p9 + (S16 * S_m) * p9 = A16_2 * (P_m * p9) := by
        dsimp [D1]; calc (A16_2 * P_m - S16 * S_m) * p9 + (S16 * S_m) * p9
            = (A16_2 * P_m - S16 * S_m + S16 * S_m) * p9 := (Nat.add_mul _ _ _).symm
          _ = (A16_2 * P_m) * p9 := by rw [Nat.sub_add_cancel hdef.le]
          _ = A16_2 * (P_m * p9) := by ring
      omega
    have hp9_le1 : p9 ≤ (S16 * S_m - 1) / D1 := by
      rw [Nat.le_div_iff_mul_le hD1_pos]; rw [mul_comm]; omega
    have hp9_le2 : p9 ≤ MMAX / P_m := by
      rw [Nat.le_div_iff_mul_le hPpos]; rw [mul_comm]; exact hhi
    have hp9_le_hi : p9 ≤ min ((S16 * S_m - 1) / D1) (MMAX / P_m) := le_min hp9_le1 hp9_le2
    set pHi1 := min ((S16 * S_m - 1) / D1) (MMAX / P_m)
    have hnot_lt : ¬ pHi1 < pLo := by omega
    simp only [hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hokE1
    by_cases heq : pLo = pHi1
    · simp only [heq, decide_true, ↓reduceIte] at hokE1
      have hp9_eq : p9 = pHi1 := by omega
      rw [← hp9_eq] at hokE1
      exact not_prime_of_isCompositeSmall hokE1 hpr
    · simp [heq] at hokE1
  · have he2 : 2 ≤ e9 := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hokE2
    rcases hokE2 with hprod | hrat
    · have hsq : pLo * pLo ≤ p9 ^ e9 := by
        calc pLo * pLo ≤ p9 * p9 := Nat.mul_le_mul hpLo_le hpLo_le
          _ = p9 ^ 2 := by ring
          _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hpr.pos he2
      have hmul : P_m * pLo * pLo ≤ P_m * p9 ^ e9 := by rw [mul_assoc]; exact Nat.mul_le_mul_left P_m hsq
      omega
    · have hceil : (p9 - 1) * powSum p9 e9 < p9 * p9 ^ e9 := powSum_ceiling hpr.two_le le_rfl
      have hS_pos : 0 < S16 * S_m := by
        by_contra! h0; have : S16 * S_m = 0 := by omega
        have h1 : S16 * (S_m * powSum p9 e9) = (S16 * S_m) * powSum p9 e9 := by ring
        rw [h1, this, zero_mul] at hab; omega
      have h1 : A16_2 * P_m * (p9 - 1) * p9 ^ e9 < S16 * S_m * p9 * p9 ^ e9 := by
        have hm1 : (p9 - 1) * (A16_2 * (P_m * p9 ^ e9)) < (p9 - 1) * (S16 * (S_m * powSum p9 e9)) :=
          Nat.mul_lt_mul_of_pos_left hab (by have := hpr.two_le; omega)
        have hm2 : (S16 * S_m) * ((p9 - 1) * powSum p9 e9) < (S16 * S_m) * (p9 * p9 ^ e9) :=
          Nat.mul_lt_mul_of_pos_left hceil hS_pos
        calc A16_2 * P_m * (p9 - 1) * p9 ^ e9 = (p9 - 1) * (A16_2 * (P_m * p9 ^ e9)) := by ring
          _ < (p9 - 1) * (S16 * (S_m * powSum p9 e9)) := hm1
          _ = (S16 * S_m) * ((p9 - 1) * powSum p9 e9) := by ring
          _ < (S16 * S_m) * (p9 * p9 ^ e9) := hm2
          _ = S16 * S_m * p9 * p9 ^ e9 := by ring
      have h2 : A16_2 * P_m * (p9 - 1) < S16 * S_m * p9 := Nat.lt_of_mul_lt_mul_right h1
      have h3 : D1 * (p9 - 1) < S16 * S_m := by
        have hp1 : p9 = (p9 - 1) + 1 := by have := hpr.two_le; omega
        have hmul : D1 * (p9 - 1) + (S16 * S_m) * (p9 - 1) = (A16_2 * P_m) * (p9 - 1) := by
          dsimp [D1]; rw [← Nat.add_mul, Nat.sub_add_cancel hdef.le]
        have hSp : (S16 * S_m) * p9 = (S16 * S_m) * (p9 - 1) + S16 * S_m := by rw [← mul_add_one, ← hp1]
        omega
      have h4 : D1 * (pLo - 1) ≤ D1 * (p9 - 1) := Nat.mul_le_mul_left D1 (by omega)
      omega

private def powLoop (step : List ℕ → ℕ → ℕ → Bool) (rest : List ℕ) (P_m S_m p mpr pe se : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if mpr != 0 && decide (MMAX < P_m * pe * mpr) then true
    else
      let okHere :=
        if decide (S16 * (S_m * se) < A16_2 * (P_m * pe)) then
          step rest (P_m * pe) (S_m * se)
        else true
      okHere && powLoop step rest P_m S_m p mpr (pe * p) (se + pe * p) fuel

private lemma powLoop_extract {step : List ℕ → ℕ → ℕ → Bool} {rest : List ℕ} {P_m S_m p mpr : ℕ}
    (hp : 1 ≤ p) :
    ∀ (fuel e0 : ℕ), 1 ≤ e0 →
      powLoop step rest P_m S_m p mpr (p ^ e0) (powSum p e0) fuel = true →
      ∀ t : ℕ,
        mpr ≠ 0 →
        P_m * p ^ (e0 + t) * mpr ≤ MMAX →
        S16 * (S_m * powSum p (e0 + t)) < A16_2 * (P_m * p ^ (e0 + t)) →
        step rest (P_m * p ^ (e0 + t)) (S_m * powSum p (e0 + t)) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [powLoop] at h
  | succ fuel ih =>
    intro e0 he0 h t hmpr hhi hdef
    unfold powLoop at h
    by_cases hpr : (mpr != 0 && decide (MMAX < P_m * p ^ e0 * mpr)) = true
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpr
      have hpow : p ^ e0 ≤ p ^ (e0 + t) := Nat.pow_le_pow_right hp (Nat.le_add_right e0 t)
      have : P_m * p ^ e0 * mpr ≤ P_m * p ^ (e0 + t) * mpr :=
        Nat.mul_le_mul_right mpr (Nat.mul_le_mul_left P_m hpow)
      omega
    · rw [if_neg hpr] at h
      simp only [Bool.and_eq_true] at h
      cases t with
      | zero =>
        simp only [Nat.add_zero] at hdef ⊢
        have h1 := h.1
        simp [hdef] at h1
        exact h1
      | succ t' =>
        have hstep : p ^ e0 * p = p ^ (e0 + 1) := (pow_succ p e0).symm
        have h2 := h.2
        rw [hstep, ← powSum_succ] at h2
        have het : e0 + (t' + 1) = (e0 + 1) + t' := by omega
        rw [het] at hhi hdef ⊢
        exact ih (e0 + 1) (by omega) h2 t' hmpr hhi hdef

private def dfsGo (step : List ℕ → ℕ → ℕ → Bool) (k2 P_m S_m : ℕ) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    let mp := p * prodTake (k2 - 1) rest
    if mp != 0 && decide (MMAX < P_m * mp) then true
    else if ratioLoop k2 (p :: rest) (S16 * S_m) (A16_2 * P_m) then true
    else
      let mpr := prodTake (k2 - 1) rest
      powLoop step rest P_m S_m p mpr p (1 + p) 12 && dfsGo step k2 P_m S_m rest

private def dfs : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, ps, P_m, S_m =>
    match ps with
    | [] => false
    | p :: _ => checkK1 P_m S_m p
  | k' + 2, ps, P_m, S_m =>
    if decide (A16_2 * P_m ≤ S16 * S_m) then true
    else if amgmPruned (k' + 2) P_m S_m then true
    else
      let diff := A16_2 * P_m - S16 * S_m
      let minOk := (S16 * S_m) / diff + 1
      if lbPruned (k' + 2) minOk P_m S_m then true
      else dfsGo (dfs (k' + 1)) (k' + 2) P_m S_m (dropLt minOk ps)

private def checkSeven (p7 s7 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let mp := prodTake 7 primesSmall
    if mp != 0 && decide (MMAX < p7 * mp) then true
    else dfs 7 primesSmall p7 s7 && checkSeven (p7 * 7) (s7 + p7 * 7) fuel

private lemma checkSeven_ok : checkSeven 7 8 8 = true := by decide +kernel

private lemma dfs_sound :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (ps : List ℕ) (P_m S_m : ℕ) (fs : List (ℕ × ℕ)),
        0 < P_m →
        primesComplete ps = true →
        (∀ q ∈ ps, 2 ≤ q) →
        dfs k ps P_m S_m = true →
        fs.length = k →
        fs.Pairwise (fun x y => x.1 < y.1) →
        (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2) →
        (∀ a ∈ ps.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b) →
        S16 * S_m < A16_2 * P_m →
        P_m * prodVal fs ≤ MMAX →
        (∀ pref suf, fs = pref ++ suf → suf ≠ [] → S16 * (S_m * sigVal pref) < A16_2 * (P_m * prodVal pref)) →
        A16_2 * (P_m * prodVal fs) < S16 * (S_m * sigVal fs) →
        S15 * (S_m * sigVal fs) < A15_2 * (P_m * prodVal fs) →
        False := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
    cases k' with
    | zero =>
      intro _ ps P_m S_m fs hPpos _ _ hdfs hlen _ hfac hhead hdef hhi _ hab hdef3
      cases fs with
      | nil => simp at hlen
      | cons x tl =>
        cases tl with
        | cons _ _ => simp at hlen
        | nil =>
          cases ps with
          | nil => simp [dfs] at hdfs
          | cons p rest =>
            simp only [dfs] at hdfs
            have hxf := hfac x (by simp)
            have hmin : p ≤ x.1 := hhead p rfl x.1 rfl
            simp only [prodVal, sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhi hab hdef3
            exact checkK1_sound hPpos hdfs hdef hxf.1 hxf.2 hmin hhi hab hdef3
    | succ k'' =>
      intro _ ps P_m S_m fs hPpos hcomp hge2 hdfs hlen hpw hfac hhead hdef hhi hdef_pref hab hdef3
      unfold dfs at hdfs
      have hnot : decide (A16_2 * P_m ≤ S16 * S_m) = false := decide_eq_false (by omega)
      rw [hnot, if_neg Bool.false_ne_true] at hdfs
      by_cases hamgm : amgmPruned (k'' + 2) P_m S_m = true
      · exact amgmPruned_sound hamgm hlen hfac hhi hdef3
      · rw [if_neg hamgm] at hdfs
        dsimp only at hdfs
        set diff := A16_2 * P_m - S16 * S_m
        set minOk := (S16 * S_m) / diff + 1
        have hmin_all : ∀ x ∈ fs, minOk ≤ x.1 := by
          cases fs with
          | nil => simp at hlen
          | cons x0 tl =>
            have htl_ne : tl ≠ [] := by intro h0; simp [h0] at hlen
            have hdef0 := hdef_pref [x0] tl rfl htl_ne
            have hx0 := hfac x0 (by simp)
            simp only [sigVal, prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hdef0
            have hge := powSum_ge_one_add_mul x0.1 x0.2 hx0.2
            have hmul : (S16 * S_m) * ((x0.1 + 1) * x0.1 ^ x0.2) < (A16_2 * P_m) * (x0.1 * x0.1 ^ x0.2) := by
              calc (S16 * S_m) * ((x0.1 + 1) * x0.1 ^ x0.2) ≤ (S16 * S_m) * (x0.1 * powSum x0.1 x0.2) := Nat.mul_le_mul_left _ hge
                _ = x0.1 * (S16 * (S_m * powSum x0.1 x0.2)) := by ring
                _ < x0.1 * (A16_2 * (P_m * x0.1 ^ x0.2)) := Nat.mul_lt_mul_of_pos_left hdef0 hx0.1.pos
                _ = (A16_2 * P_m) * (x0.1 * x0.1 ^ x0.2) := by ring
            have hlt1 : (S16 * S_m) * (x0.1 + 1) < (A16_2 * P_m) * x0.1 := by
              have h1 : ((S16 * S_m) * (x0.1 + 1)) * x0.1 ^ x0.2 < ((A16_2 * P_m) * x0.1) * x0.1 ^ x0.2 := by
                calc ((S16 * S_m) * (x0.1 + 1)) * x0.1 ^ x0.2 = (S16 * S_m) * ((x0.1 + 1) * x0.1 ^ x0.2) := by ring
                  _ < (A16_2 * P_m) * (x0.1 * x0.1 ^ x0.2) := hmul
                  _ = ((A16_2 * P_m) * x0.1) * x0.1 ^ x0.2 := by ring
              exact Nat.lt_of_mul_lt_mul_right h1
            have hlt : S16 * S_m < diff * x0.1 := by
              have h1 : (S16 * S_m) * (x0.1 + 1) = (S16 * S_m) * x0.1 + S16 * S_m := by ring
              have h2 : diff * x0.1 + (S16 * S_m) * x0.1 = (A16_2 * P_m) * x0.1 := by
                dsimp [diff]; rw [← Nat.add_mul, Nat.sub_add_cancel hdef.le]
              omega
            have hmin0 : minOk ≤ x0.1 := by
              have hdiv : (S16 * S_m) / diff < x0.1 :=
                (Nat.div_lt_iff_lt_mul (by dsimp [diff]; omega)).mpr (mul_comm x0.1 diff ▸ hlt)
              dsimp [minOk]; omega
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact hmin0
            · exact le_of_lt (lt_of_le_of_lt hmin0 ((List.pairwise_cons.mp hpw).1 x hmem))
        by_cases hlb : lbPruned (k'' + 2) minOk P_m S_m = true
        · exact lbPruned_sound (by omega) hlb hlen (fun x hx => ⟨hmin_all x hx, (hfac x hx).2⟩) hhi hab
        · rw [if_neg hlb] at hdfs
          cases fs with
          | nil => simp at hlen
          | cons x0 tl =>
            have htl_len : tl.length = k'' + 1 := by simp only [List.length_cons] at hlen; omega
            have hx0 := hfac x0 (by simp)
            obtain ⟨hcomp', hhead0⟩ := dropLt_spec minOk x0.1 hx0.1 (hmin_all x0 (by simp))
              ps hcomp (fun a ha => hhead a ha x0.1 rfl)
            have hge2' : ∀ q ∈ dropLt minOk ps, 2 ≤ q := dropLt_ge2 minOk ps hge2
            have hhead' : ∀ a ∈ (dropLt minOk ps).head?, ∀ b ∈ ((x0 :: tl).map Prod.fst).head?, a ≤ b := by
              intro a ha b hb
              simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              subst hb; exact hhead0 a ha
            generalize dropLt minOk ps = ps' at hcomp' hge2' hhead' hdfs
            clear hcomp hge2 hhead hhead0 hlb hnot hamgm
            induction ps' with
            | nil => simp [dfsGo] at hdfs
            | cons p rest ihp =>
              unfold dfsGo at hdfs
              dsimp only at hdfs
              have hpw_fst : ((x0 :: tl).map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hpw
              have hsub1 : k'' + 2 - 1 = k'' + 1 := by omega
              by_cases hpr1 : (p * prodTake (k'' + 2 - 1) rest != 0 && decide (MMAX < P_m * (p * prodTake (k'' + 2 - 1) rest))) = true
              · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpr1
                have hlen_ps : k'' + 2 ≤ (p :: rest).length := by
                  by_contra! hlt
                  have hz := prodTake_zero_of_lt (k'' + 1) rest (by simp only [List.length_cons] at hlt; omega)
                  rw [hsub1, hz, mul_zero] at hpr1
                  exact hpr1.1 rfl
                have hfa := tail_bound_of_complete hcomp' hpw_fst
                  (fun q hq => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact (hfac y hy).1)
                  hhead' (by simp only [List.length_map, List.length_cons] at hlen_ps ⊢; omega)
                have hmp_eq : p * prodTake (k'' + 2 - 1) rest = ((p :: rest).take (k'' + 2)).prod := by
                  rw [hsub1, prodTake_eq (k'' + 1) rest (by simp only [List.length_cons] at hlen_ps; omega)]; rfl
                have hle_prod : ((p :: rest).take (k'' + 2)).prod ≤ prodVal (x0 :: tl) := by
                  have hfa' : List.Forall₂ (· ≤ ·) ((p :: rest).take (k'' + 2)) ((x0 :: tl).map Prod.fst) := by
                    simpa only [List.length_map, List.length_cons, htl_len] using hfa
                  exact prod_le_prodVal hfa' (fun y hy => (hfac y hy).2)
                rw [hmp_eq] at hpr1
                have hmul := Nat.mul_le_mul_left P_m hle_prod
                omega
              · rw [if_neg hpr1] at hdfs
                by_cases hpr2 : ratioLoop (k'' + 2) (p :: rest) (S16 * S_m) (A16_2 * P_m) = true
                · obtain ⟨hlen_ps, hrat⟩ := ratioLoop_spec (k'' + 2) (p :: rest) (S16 * S_m) (A16_2 * P_m) hpr2
                  have hfa := tail_bound_of_complete hcomp' hpw_fst
                    (fun q hq => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact (hfac y hy).1)
                    hhead' (by simp only [List.length_map, List.length_cons] at hlen_ps ⊢; omega)
                  have hfa' : List.Forall₂ (· ≤ ·) ((p :: rest).take (k'' + 2)) ((x0 :: tl).map Prod.fst) := by
                    simpa only [List.length_map, List.length_cons, htl_len] using hfa
                  set rs := (p :: rest).take (k'' + 2)
                  have hrs_ne : rs ≠ [] := by intro h0; have := congrArg List.length h0; simp [rs] at this
                  have hrs_ge2 : ∀ r ∈ rs, 2 ≤ r := fun r hr => hge2' r (List.mem_of_mem_take hr)
                  have hceil := ceiling_list_lt hrs_ne hrs_ge2 hfa'
                  have hS_pos : 0 < S16 * S_m := by
                    by_contra! h0; have : S16 * S_m = 0 := by omega
                    have h1 : S16 * (S_m * sigVal (x0 :: tl)) = (S16 * S_m) * sigVal (x0 :: tl) := by ring
                    rw [h1, this, zero_mul] at hab; omega
                  have h1 : (S16 * S_m) * ((rs.map (· - 1)).prod * sigVal (x0 :: tl)) <
                      (S16 * S_m) * (rs.prod * prodVal (x0 :: tl)) := Nat.mul_lt_mul_of_pos_left hceil hS_pos
                  have h2 : (S16 * S_m * rs.prod) * prodVal (x0 :: tl) ≤
                      (A16_2 * P_m * (rs.map (· - 1)).prod) * prodVal (x0 :: tl) := Nat.mul_le_mul_right _ hrat
                  have h3 : (rs.map (· - 1)).prod * (S16 * (S_m * sigVal (x0 :: tl))) <
                      (rs.map (· - 1)).prod * (A16_2 * (P_m * prodVal (x0 :: tl))) := by
                    calc (rs.map (· - 1)).prod * (S16 * (S_m * sigVal (x0 :: tl)))
                        = (S16 * S_m) * ((rs.map (· - 1)).prod * sigVal (x0 :: tl)) := by ring
                      _ < (S16 * S_m) * (rs.prod * prodVal (x0 :: tl)) := h1
                      _ = (S16 * S_m * rs.prod) * prodVal (x0 :: tl) := by ring
                      _ ≤ (A16_2 * P_m * (rs.map (· - 1)).prod) * prodVal (x0 :: tl) := h2
                      _ = (rs.map (· - 1)).prod * (A16_2 * (P_m * prodVal (x0 :: tl))) := by ring
                  have := Nat.lt_of_mul_lt_mul_left h3
                  omega
                · rw [if_neg hpr2] at hdfs
                  simp only [Bool.and_eq_true] at hdfs
                  have hpx0 : p ≤ x0.1 := hhead' p rfl x0.1 rfl
                  by_cases heq : p = x0.1
                  · subst heq
                    have htl_ne : tl ≠ [] := by intro h0; simp [h0] at hlen
                    have hdef0 := hdef_pref [x0] tl rfl htl_ne
                    simp only [sigVal, prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hdef0
                    have hhead_tl : ∀ a ∈ rest.head?, ∀ b ∈ (tl.map Prod.fst).head?, a ≤ b := by
                      intro a ha b hb
                      cases rest with
                      | nil => simp at ha
                      | cons r rest' =>
                        cases tl with
                        | nil => simp at hb
                        | cons y tl' =>
                          simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
                          subst ha; subst hb
                          exact next_prime_ge hcomp' (hfac y (by simp)).1 ((List.pairwise_cons.mp hpw).1 y (by simp))
                    have hmpr_ne : prodTake (k'' + 2 - 1) rest ≠ 0 := by
                      intro hz
                      have hfalse_loop : ∀ f pe se, powLoop (dfs (k'' + 1)) rest P_m S_m x0.1 0 pe se f = false := by
                        intro f
                        induction f with
                        | zero => intro _ _; rfl
                        | succ f' ihf => intro pe se; unfold powLoop; simp [ihf]
                      rw [hz, hfalse_loop] at hdfs
                      exact Bool.false_ne_true hdfs.1
                    have hlen_rest : k'' + 1 ≤ rest.length := by
                      by_contra! hlt
                      have hz := prodTake_zero_of_lt (k'' + 1) rest hlt
                      rw [hsub1] at hmpr_ne; exact hmpr_ne hz
                    have hfa_tl := tail_bound_of_complete (primesComplete_tail hcomp')
                      (List.pairwise_map.mpr (List.pairwise_cons.mp hpw).2)
                      (fun q hq => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact (hfac y (by simp [hy])).1)
                      hhead_tl (by simp only [List.length_map]; omega)
                    have hmpr_le : prodTake (k'' + 2 - 1) rest ≤ prodVal tl := by
                      rw [hsub1, prodTake_eq (k'' + 1) rest hlen_rest]
                      have hfa' : List.Forall₂ (· ≤ ·) (rest.take (k'' + 1)) (tl.map Prod.fst) := by
                        simpa only [List.length_map, htl_len] using hfa_tl
                      exact prod_le_prodVal hfa' (fun y hy => (hfac y (by simp [hy])).2)
                    have hhi_mpr : P_m * x0.1 ^ x0.2 * prodTake (k'' + 2 - 1) rest ≤ MMAX := by
                      rw [prodVal_cons] at hhi
                      calc P_m * x0.1 ^ x0.2 * prodTake (k'' + 2 - 1) rest
                          ≤ P_m * x0.1 ^ x0.2 * prodVal tl := Nat.mul_le_mul_left _ hmpr_le
                        _ = P_m * (x0.1 ^ x0.2 * prodVal tl) := by ring
                        _ ≤ MMAX := hhi
                    have he0_split : x0.2 = 1 + (x0.2 - 1) := by have := hx0.2; omega
                    have hstep := powLoop_extract hx0.1.pos 12 1 le_rfl
                      (by simpa only [pow_one, powSum_one] using hdfs.1) (x0.2 - 1) hmpr_ne
                      (by simpa only [← he0_split] using hhi_mpr)
                      (by simpa only [← he0_split] using hdef0)
                    rw [← he0_split] at hstep
                    apply ih (by omega) rest (P_m * x0.1 ^ x0.2) (S_m * powSum x0.1 x0.2) tl
                      (Nat.mul_pos hPpos (pow_pos hx0.1.pos _)) (primesComplete_tail hcomp')
                      (fun q hq => hge2' q (by simp [hq])) hstep htl_len
                      (List.pairwise_cons.mp hpw).2 (fun y hy => hfac y (by simp [hy]))
                      hhead_tl hdef0
                    · rw [prodVal_cons] at hhi; simpa only [mul_assoc] using hhi
                    · intro pref suf hsp hsuf
                      have h := hdef_pref (x0 :: pref) suf (by simp [hsp]) hsuf
                      rw [sigVal_cons, prodVal_cons] at h; simpa only [mul_assoc] using h
                    · rw [sigVal_cons, prodVal_cons] at hab; simpa only [mul_assoc] using hab
                    · rw [sigVal_cons, prodVal_cons] at hdef3; simpa only [mul_assoc] using hdef3
                  · have hhead_rest : ∀ a ∈ rest.head?, ∀ b ∈ ((x0 :: tl).map Prod.fst).head?, a ≤ b := by
                      intro a ha b hb
                      cases rest with
                      | nil => simp at ha
                      | cons r rest' =>
                        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
                        subst ha; subst hb
                        exact next_prime_ge hcomp' hx0.1 (by omega)
                    exact ihp (primesComplete_tail hcomp') (fun q hq => hge2' q (by simp [hq])) hhead_rest hdfs.2

private lemma checkSeven_sound :
    ∀ fuel b0 : ℕ, 1 ≤ b0 →
      checkSeven (7 ^ b0) (powSum 7 b0) fuel = true →
      ∀ (t : ℕ) (fs : List (ℕ × ℕ)),
        fs.length = 7 →
        fs.Pairwise (fun x y => x.1 < y.1) →
        (∀ x ∈ fs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2) →
        S16 * powSum 7 (b0 + t) < A16_2 * 7 ^ (b0 + t) →
        7 ^ (b0 + t) * prodVal fs ≤ MMAX →
        (∀ pref suf, fs = pref ++ suf → suf ≠ [] →
          S16 * (powSum 7 (b0 + t) * sigVal pref) < A16_2 * (7 ^ (b0 + t) * prodVal pref)) →
        A16_2 * (7 ^ (b0 + t) * prodVal fs) < S16 * (powSum 7 (b0 + t) * sigVal fs) →
        S15 * (powSum 7 (b0 + t) * sigVal fs) < A15_2 * (7 ^ (b0 + t) * prodVal fs) →
        False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [checkSeven] at h
  | succ fuel ih =>
    intro b0 hb0 h t fs hlen hpw hfac hdef0 hhi hdef_pref hab hdef3
    unfold checkSeven at h
    dsimp only at h
    have hhead : ∀ a ∈ primesSmall.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b := by
      intro a ha b hb
      cases fs with
      | nil => simp at hlen
      | cons x tl =>
        simp only [primesSmall, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
        subst ha; subst hb
        exact (hfac x (by simp)).2.1
    by_cases hpr : (prodTake 7 primesSmall != 0 && decide (MMAX < 7 ^ b0 * prodTake 7 primesSmall)) = true
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpr
      have hfa := tail_bound_of_complete primesSmall_complete (List.pairwise_map.mpr hpw)
        (fun q hq => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact (hfac y hy).1)
        hhead (by rw [List.length_map, hlen]; decide)
      have hmp : prodTake 7 primesSmall ≤ prodVal fs := by
        rw [prodTake_eq 7 primesSmall (by decide)]
        have hfa' : List.Forall₂ (· ≤ ·) (primesSmall.take 7) (fs.map Prod.fst) := by simpa [hlen] using hfa
        exact prod_le_prodVal hfa' (fun y hy => (hfac y hy).2.2)
      have h7le : 7 ^ b0 ≤ 7 ^ (b0 + t) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right b0 t)
      have hmul : 7 ^ b0 * prodTake 7 primesSmall ≤ 7 ^ (b0 + t) * prodVal fs := Nat.mul_le_mul h7le hmp
      omega
    · rw [if_neg hpr] at h
      simp only [Bool.and_eq_true] at h
      cases t with
      | zero =>
        simp only [Nat.add_zero] at hdef0 hhi hdef_pref hab hdef3
        exact dfs_sound 7 (by decide) primesSmall (7 ^ b0) (powSum 7 b0) fs
          (pow_pos (by decide : 0 < 7) b0) primesSmall_complete primesSmall_ge2 h.1 hlen hpw
          (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2⟩) hhead hdef0 hhi hdef_pref hab hdef3
      | succ t' =>
        have hstep : 7 ^ b0 * 7 = 7 ^ (b0 + 1) := (pow_succ 7 b0).symm
        have h2 := h.2
        rw [hstep, ← powSum_succ] at h2
        have hbt : b0 + (t' + 1) = (b0 + 1) + t' := by omega
        rw [hbt] at hdef0 hhi hdef_pref hab hdef3
        exact ih (b0 + 1) (by omega) h2 t' fs hlen hpw hfac hdef0 hhi hdef_pref hab hdef3

/- Part 4: Main theorem -/

private lemma main_solution (n : ℕ) (hbound : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 9) (hnot5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (he3 : n.factorization 3 = 16) : n.Pseudoperfect := by
  exfalso
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  set ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 9 := by simpa [ps, Finset.length_sort] using hcard
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 5 := by
    intro p hp
    have hpf : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hdvd := Nat.dvd_of_mem_primeFactors hpf
    refine ⟨hpr, hdvd, ?_, ?_⟩
    · intro h2; subst h2
      obtain ⟨k, hk⟩ := ho
      obtain ⟨t, ht⟩ := hdvd
      omega
    · intro h5; subst h5; exact hnot5 hdvd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, hps_eq⟩ :
      ∃ p1 p2 p3 p4 p5 p6 p7 p8 p9, ps = [p1, p2, p3, p4, p5, p6, p7, p8, p9] := by
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hps_len
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, rfl⟩
  rw [hps_eq] at hps_pw hps_mem
  have h3_in : 3 ∈ [p1, p2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq, Finset.mem_sort]; exact Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩
  have h7_in : 7 ∈ [p1, p2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq, Finset.mem_sort]; exact Nat.mem_primeFactors.mpr ⟨hp7, h7, hn0⟩
  have hp1_eq : p1 = 3 := by
    have h1 := hps_mem p1 (by simp)
    have h1ge3 : 3 ≤ p1 := by have := h1.1.two_le; omega
    have h1le3 : p1 ≤ 3 := by
      rcases List.mem_cons.mp h3_in with rfl | hrest
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hps_pw).1 3 hrest)
    omega
  subst hp1_eq
  have hpw2 : [p2, p3, p4, p5, p6, p7, p8, p9].Pairwise (· < ·) := (List.pairwise_cons.mp hps_pw).2
  have hp2_eq : p2 = 7 := by
    have h2 := hps_mem p2 (by simp)
    have h2gt3 : 3 < p2 := (List.pairwise_cons.mp hps_pw).1 p2 (by simp)
    have h2ge7 : 7 ≤ p2 := by
      by_contra! hlt
      have hpr := h2.1
      have hne5 := h2.2.2.2
      interval_cases p2 <;> first | exact absurd hpr (by decide) | exact absurd rfl hne5
    have h2le7 : p2 ≤ 7 := by
      have h7' : 7 ∈ [p2, p3, p4, p5, p6, p7, p8, p9] := by simpa using h7_in
      rcases List.mem_cons.mp h7' with rfl | hrest
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw2).1 7 hrest)
    omega
  subst hp2_eq
  have hpw3 : [p3, p4, p5, p6, p7, p8, p9].Pairwise (· < ·) := (List.pairwise_cons.mp hpw2).2
  have hp3_ge11 : 11 ≤ p3 := by
    have h3m := hps_mem p3 (by simp)
    have h3gt7 : 7 < p3 := (List.pairwise_cons.mp hpw2).1 p3 (by simp)
    by_contra! hlt
    have hpr := h3m.1
    interval_cases p3 <;> exact absurd hpr (by decide)
  set b := n.factorization 7
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp7, h7, hn0⟩))
  set tail7 : List (ℕ × ℕ) :=
    [(p3, n.factorization p3), (p4, n.factorization p4), (p5, n.factorization p5),
     (p6, n.factorization p6), (p7, n.factorization p7), (p8, n.factorization p8),
     (p9, n.factorization p9)]
  have htail7_pw : tail7.Pairwise (fun x y => x.1 < y.1) := by
    simpa [tail7, List.pairwise_map] using hpw3
  have htail7_fac : ∀ x ∈ tail7, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 := by
    intro x hx
    have hxm : x.1 ∈ [p3, p4, p5, p6, p7, p8, p9] ∧ x.2 = n.factorization x.1 := by
      simp only [tail7, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hm := hps_mem x.1 (by simp [hxm.1])
    have hge11 : 11 ≤ x.1 := by
      rcases List.mem_cons.mp hxm.1 with h1 | h2
      · rw [h1]; exact hp3_ge11
      · exact le_of_lt (lt_of_le_of_lt hp3_ge11 ((List.pairwise_cons.mp hpw3).1 x.1 h2))
    have hpos : 1 ≤ x.2 := by
      rw [hxm.2]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hm.1, hm.2.1, hn0⟩))
    exact ⟨hm.1, hge11, hpos⟩
  set m := 7 ^ b * prodVal tail7
  have hn_eq : n = 3 ^ 16 * m := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod] at hprod
    have hsup : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [hsup] at hprod
    have hpf_eq : n.primeFactors = ({3, 7, p3, p4, p5, p6, p7, p8, p9} : Finset ℕ) := by
      ext q
      rw [← Finset.mem_sort (· ≤ ·)]
      change q ∈ ps ↔ _
      rw [hps_eq]
      simp
    rw [hpf_eq] at hprod
    have hnd : ([3, 7, p3, p4, p5, p6, p7, p8, p9] : List ℕ).Nodup := hps_pw.imp ne_of_lt
    have hlist_prod : ∏ p ∈ ({3, 7, p3, p4, p5, p6, p7, p8, p9} : Finset ℕ), p ^ n.factorization p =
        ([3, 7, p3, p4, p5, p6, p7, p8, p9].map fun p => p ^ n.factorization p).prod := by
      have hto : ({3, 7, p3, p4, p5, p6, p7, p8, p9} : Finset ℕ) =
          ([3, 7, p3, p4, p5, p6, p7, p8, p9] : List ℕ).toFinset := by simp
      rw [hto, List.prod_toFinset _ hnd]
    rw [hlist_prod] at hprod
    rw [← hprod]
    dsimp [m, tail7, prodVal, b]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, he3]
    ring
  have hcop_7_t7 : Nat.Coprime (7 ^ b) (prodVal tail7) := by
    apply coprime_of_lt_primes
    intro x hx
    have h11 := (htail7_fac x hx).2.1
    exact ((Nat.coprime_primes hp7 (htail7_fac x hx).1).mpr (by omega)).pow_left b
  have hcop_3_m : Nat.Coprime 3 m := by
    dsimp [m]
    apply Nat.Coprime.mul_right
    · exact (by decide : Nat.Coprime 3 7).pow_right b
    · apply coprime_of_lt_primes
      intro x hx
      have h11 := (htail7_fac x hx).2.1
      exact (Nat.coprime_primes hp3 (htail7_fac x hx).1).mpr (by omega)
  have hsig_m : sigma 1 m = powSum 7 b * sigVal tail7 := by
    dsimp [m]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_7_t7,
      sigma_one_apply_prime_pow hp7,
      ← sigVal_eq_sigma_prodVal htail7_pw (fun x hx => (htail7_fac x hx).1)]
    rfl
  have hm_hi : 7 ^ b * prodVal tail7 ≤ MMAX := by
    change m ≤ MMAX
    by_contra! hgt
    have h1 : 10 ^ 21 ≤ 3 ^ 16 * (MMAX + 1) := by norm_num
    have h2 : 3 ^ 16 * (MMAX + 1) ≤ 3 ^ 16 * m := Nat.mul_le_mul_left _ hgt
    rw [← hn_eq] at h2
    exact absurd (lt_of_le_of_lt (h1.trans h2) hbound) (lt_irrefl _)
  have hab_m : A16_2 * (7 ^ b * prodVal tail7) < S16 * (powSum 7 b * sigVal tail7) := by
    have hab : 2 * n < sigma 1 n := abundant_sigma ha
    have hsig_n : sigma 1 n = S16 * (powSum 7 b * sigVal tail7) := by
      rw [hn_eq, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 16),
        sigma_3_16, hsig_m]
    have h2n : 2 * n = A16_2 * (7 ^ b * prodVal tail7) := by
      rw [hn_eq, ← mul_assoc]
      exact congrArg (· * (7 ^ b * prodVal tail7)) (by norm_num [A16_2])
    rwa [h2n, hsig_n] at hab
  have hdef3_m : S15 * (powSum 7 b * sigVal tail7) < A15_2 * (7 ^ b * prodVal tail7) := by
    have hm_pos : 0 < m :=
      Nat.mul_pos (pow_pos (by decide : 0 < 7) b) (prodVal_pos fun x hx => (htail7_fac x hx).1.pos)
    have hd_mem : 3 ^ 15 * m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨3, by rw [hn_eq]; ring⟩, ?_⟩
      have hlt : 3 ^ 15 * m < 3 * (3 ^ 15 * m) := by nlinarith only [hm_pos]
      have heq : 3 * (3 ^ 15 * m) = n := by rw [hn_eq]; ring
      rwa [heq] at hlt
    have hdef := deficient_sigma (Nat.mul_pos (pow_pos (by decide : 0 < 3) 15) hm_pos).ne' (hprim _ hd_mem)
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 15),
      sigma_3_15, hsig_m] at hdef
    have h2d : 2 * (3 ^ 15 * m) = A15_2 * (7 ^ b * prodVal tail7) := by
      rw [← mul_assoc]
      exact congrArg (· * (7 ^ b * prodVal tail7)) (by norm_num [A15_2])
    rwa [h2d] at hdef
  have hdef_pref : ∀ pref suf, tail7 = pref ++ suf → suf ≠ [] →
      S16 * (powSum 7 b * sigVal pref) < A16_2 * (7 ^ b * prodVal pref) := by
    intro pref suf hsp hsuf
    set d := 3 ^ 16 * (7 ^ b * prodVal pref)
    have hd_pos : 0 < d :=
      Nat.mul_pos (pow_pos (by decide : 0 < 3) 16)
        (Nat.mul_pos (pow_pos (by decide : 0 < 7) b)
          (prodVal_pos fun y hy => (htail7_fac y (by rw [hsp]; exact List.mem_append_left _ hy)).1.pos))
    have hsuf_gt1 : 1 < prodVal suf := by
      cases suf with
      | nil => exact absurd rfl hsuf
      | cons x tl =>
        rw [prodVal_cons]
        have hxf := htail7_fac x (by rw [hsp]; simp)
        have hx11 : 11 ≤ x.1 ^ x.2 := hxf.2.1.trans (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hxf.2.2) x.1)
        have htl_pos : 1 ≤ prodVal tl :=
          prodVal_pos fun y hy => (htail7_fac y (by rw [hsp]; simp [hy])).1.pos
        nlinarith only [hx11, htl_pos]
    have hd_mem : d ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      have hn_sp : n = d * prodVal suf := by
        rw [hn_eq]; dsimp [m, d]
        rw [hsp]; simp [prodVal, List.map_append, List.prod_append, mul_assoc]
      exact ⟨⟨prodVal suf, hn_sp⟩, by rw [hn_sp]; nlinarith only [hd_pos, hsuf_gt1]⟩
    have hdef := deficient_sigma hd_pos.ne' (hprim d hd_mem)
    have hcop_7_pref : Nat.Coprime (7 ^ b) (prodVal pref) := by
      apply hcop_7_t7.coprime_dvd_right
      rw [hsp]; simp only [prodVal, List.map_append, List.prod_append]; exact dvd_mul_right _ _
    have hcop_3_pref : Nat.Coprime (3 ^ 16) (7 ^ b * prodVal pref) := by
      apply (hcop_3_m.pow_left 16).coprime_dvd_right
      dsimp [m]; rw [hsp]; simp only [prodVal, List.map_append, List.prod_append]
      exact ⟨prodVal suf, by dsimp [prodVal]; ring⟩
    have hpref_pw : pref.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp (hsp ▸ htail7_pw)).1
    have hsig_d : sigma 1 d = S16 * (powSum 7 b * sigVal pref) := by
      change sigma 1 (3 ^ 16 * (7 ^ b * prodVal pref)) = _
      rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_3_pref,
        sigma_3_16,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_7_pref,
        sigma_one_apply_prime_pow hp7,
        ← sigVal_eq_sigma_prodVal hpref_pw
          (fun y hy => (htail7_fac y (by rw [hsp]; exact List.mem_append_left _ hy)).1)]
      rfl
    have h2d : 2 * d = A16_2 * (7 ^ b * prodVal pref) := by
      change 2 * (3 ^ 16 * (7 ^ b * prodVal pref)) = _
      rw [← mul_assoc]
      exact congrArg (· * (7 ^ b * prodVal pref)) (by norm_num [A16_2])
    rwa [hsig_d, h2d] at hdef
  have hdef0 : S16 * powSum 7 b < A16_2 * 7 ^ b := by
    have h := hdef_pref [] tail7 rfl (by simp [tail7])
    simpa [sigVal, prodVal] using h
  have hb_split : b = 1 + (b - 1) := (Nat.add_sub_of_le hb).symm
  rw [hb_split] at hdef0 hm_hi hdef_pref hab_m hdef3_m
  exact checkSeven_sound 8 1 le_rfl
    (by simpa only [pow_one, powSum_one] using checkSeven_ok)
    (b - 1) tail7 (by simp [tail7]) htail7_pw htail7_fac hdef0 hm_hi hdef_pref hab_m hdef3_m

end Erdos470Card9Not5Div7V3Eq16

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro n hbound ho ha hprim h3 hcard hnot5 h7 he3
  exact Erdos470Card9Not5Div7V3Eq16.main_solution n hbound ho ha hprim h3 hcard hnot5 h7 he3
