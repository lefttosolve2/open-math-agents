import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1

/-!
# Odd primitive abundant numbers below 10^21 with 9 prime factors, 5 | n, not 7 | n, and v_3(n) = 16

We prove that no such number exists (vacuity). Writing n = 3^16 * m with gcd(3, m) = 1,
m = 5^b * p3^e3 * ... * p9^e9 <= floor((10^21 - 1) / 3^16) = 23230573125418,
abundance of n gives sigma(3^16) * sigma(m) > 2 * 3^16 * m, deficiency of n / 3 = 3^15 * m
gives sigma(3^15) * sigma(m) < 2 * 3^15 * m, and deficiency of every proper prefix 3^16 * d
gives sigma(3^16) * sigma(d) < 2 * 3^16 * d. A small (~2893-node) kernel-verified branch-and-bound
over the 6-prime prefix 5^b * p3^e3 * ... * p8^e8 with O(1) interval elimination of p9 closes
all branches.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H2
-- Credit: @para1lel

namespace Erdos470Card9V3Eq16

open Finset ArithmeticFunction

private abbrev MMAX : ℕ := 23230573125418
private abbrev S16 : ℕ := 64570081
private abbrev A16_2 : ℕ := 86093442
private abbrev S15 : ℕ := 21523360
private abbrev A15_2 : ℕ := 28697814

private def powSum (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p ^ i

private lemma powSum_zero (p : ℕ) : powSum p 0 = 1 := by simp [powSum]

private lemma powSum_one (p : ℕ) : powSum p 1 = 1 + p := by
  simp [powSum, Finset.sum_range_succ]

private lemma powSum_succ (p e : ℕ) : powSum p (e + 1) = powSum p e + p ^ (e + 1) := by
  simp [powSum, Finset.sum_range_succ]

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  induction e with
  | zero => simp [powSum_zero]
  | succ k ih => rw [powSum_succ]; omega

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

private lemma powSum_lower {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * powSum p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hpk : p ^ k ≤ powSum p k := by
    cases k with
    | zero => simp [powSum_zero]
    | succ j => rw [powSum_succ]; omega
  have hsum : p ^ k + p ^ (k + 1) ≤ powSum p (k + 1) := by
    rw [powSum_succ]; omega
  have hmul := Nat.mul_le_mul_left p hsum
  calc (p + 1) * p ^ (k + 1) = p * (p ^ k + p ^ (k + 1)) := by rw [pow_succ']; ring
    _ ≤ p * powSum p (k + 1) := hmul

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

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

private lemma sigVal_pos : ∀ fs : List (ℕ × ℕ), 0 < sigVal fs
  | [] => by simp [sigVal]
  | x :: tl => by rw [sigVal_cons]; exact Nat.mul_pos (powSum_pos x.1 x.2) (sigVal_pos tl)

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
  | cons q rest =>
    simp only [primesComplete, Bool.and_eq_true] at h
    exact h.2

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

/- Part 2: Kernel-verified branch-and-bound checker -/

private def primesSmall : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private lemma primesSmall_complete : primesComplete primesSmall = true := by decide +kernel

private lemma primesSmall_ge2 : ∀ q ∈ primesSmall, 2 ≤ q := by decide

private def minProdAcc : ℕ → List ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | _ + 1, [], _ => 0
  | k + 1, p :: rest, acc => minProdAcc k rest (acc * p)

private lemma minProdAcc_zero_of_lt : ∀ k ps acc, ps.length < k → minProdAcc k ps acc = 0
  | 0, _, _, h => by omega
  | _ + 1, [], _, _ => rfl
  | k + 1, _ :: rest, acc, h =>
    minProdAcc_zero_of_lt k rest _ (by simp only [List.length_cons] at h; omega)

private lemma minProdAcc_eq : ∀ k ps acc, k ≤ ps.length → minProdAcc k ps acc = acc * (ps.take k).prod
  | 0, _, acc, _ => by simp [minProdAcc]
  | _ + 1, [], _, h => by simp at h
  | k + 1, p :: rest, acc, h => by
    simp only [minProdAcc, List.take_succ_cons, List.prod_cons]
    rw [minProdAcc_eq k rest (acc * p) (by simp only [List.length_cons] at h; omega), mul_assoc]

private def ceilDenAcc : ℕ → List ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | _ + 1, [], _ => 0
  | k + 1, p :: rest, acc => ceilDenAcc k rest (acc * (p - 1))

private lemma ceilDenAcc_eq : ∀ k ps acc, k ≤ ps.length →
    ceilDenAcc k ps acc = acc * ((ps.take k).map (· - 1)).prod
  | 0, _, acc, _ => by simp [ceilDenAcc]
  | _ + 1, [], _, h => by simp at h
  | k + 1, p :: rest, acc, h => by
    simp only [ceilDenAcc, List.take_succ_cons, List.map_cons, List.prod_cons]
    rw [ceilDenAcc_eq k rest (acc * (p - 1)) (by simp only [List.length_cons] at h; omega), mul_assoc]

private def checkLeaf (pLo P sigP : ℕ) : Bool :=
  if A16_2 * P ≤ S16 * sigP then true
  else if A15_2 * P ≤ S15 * sigP then true
  else
    let G := A16_2 * P - S16 * sigP
    let G15 := A15_2 * P - S15 * sigP
    let pHi := min (MMAX / P) ((A16_2 * P - 1) / G)
    let lo := max pLo ((S15 * sigP) / G15 + 1)
    decide (pHi < lo)

private lemma checkLeaf_sound {pLo P sigP p9 e9 : ℕ}
    (hleaf : checkLeaf pLo P sigP = true)
    (hP : 1 ≤ P) (hpLo : pLo ≤ p9) (hp9 : 2 ≤ p9) (he9 : 1 ≤ e9)
    (hhi : P * p9 ^ e9 ≤ MMAX)
    (hdefP : S16 * sigP < A16_2 * P)
    (hab : A16_2 * (P * p9 ^ e9) < S16 * (sigP * powSum p9 e9))
    (hdef15 : S15 * (sigP * powSum p9 e9) < A15_2 * (P * p9 ^ e9)) : False := by
  unfold checkLeaf at hleaf
  rw [if_neg (not_le_of_gt hdefP)] at hleaf
  -- From hdef15 and powSum_lower: S15 * sigP * (p9 + 1) < A15_2 * P * p9
  have h15_p9 : S15 * sigP * (p9 + 1) < A15_2 * P * p9 := by
    have hlow := powSum_lower (p := p9) he9
    have h1 : (S15 * sigP * (p9 + 1)) * p9 ^ e9 ≤ (S15 * (sigP * powSum p9 e9)) * p9 := by
      have := Nat.mul_le_mul_left (S15 * sigP) hlow
      calc (S15 * sigP * (p9 + 1)) * p9 ^ e9 = (S15 * sigP) * ((p9 + 1) * p9 ^ e9) := by ring
        _ ≤ (S15 * sigP) * (p9 * powSum p9 e9) := this
        _ = (S15 * (sigP * powSum p9 e9)) * p9 := by ring
    have h2 : (S15 * (sigP * powSum p9 e9)) * p9 < (A15_2 * (P * p9 ^ e9)) * p9 :=
      Nat.mul_lt_mul_of_pos_right hdef15 (by omega)
    have h3 : (S15 * sigP * (p9 + 1)) * p9 ^ e9 < (A15_2 * P * p9) * p9 ^ e9 := by
      calc (S15 * sigP * (p9 + 1)) * p9 ^ e9 < (A15_2 * (P * p9 ^ e9)) * p9 := lt_of_le_of_lt h1 h2
        _ = (A15_2 * P * p9) * p9 ^ e9 := by ring
    exact Nat.lt_of_mul_lt_mul_right h3
  have hG15_pos : S15 * sigP < A15_2 * P := by
    by_contra! hge
    have h1 : A15_2 * P * p9 ≤ S15 * sigP * p9 := Nat.mul_le_mul_right p9 hge
    have h2 : S15 * sigP * p9 ≤ S15 * sigP * (p9 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [if_neg (not_le_of_gt hG15_pos)] at hleaf
  dsimp only at hleaf
  simp only [decide_eq_true_eq] at hleaf
  -- Bound p9 <= MMAX / P
  have hp9_mmax : p9 ≤ MMAX / P := by
    have h1 : P * p9 ≤ MMAX :=
      (Nat.mul_le_mul_left P (Nat.le_self_pow (by omega) p9)).trans hhi
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1)
  -- From hab and powSum_ceiling: (A16_2 * P - S16 * sigP) * p9 < A16_2 * P
  have hG_bound : (A16_2 * P - S16 * sigP) * p9 < A16_2 * P := by
    have hceil := powSum_ceiling hp9 (le_refl p9) (e := e9)
    have h1 : (A16_2 * P * (p9 - 1)) * p9 ^ e9 < (S16 * sigP * p9) * p9 ^ e9 := by
      have ha1 : (A16_2 * (P * p9 ^ e9)) * (p9 - 1) < (S16 * (sigP * powSum p9 e9)) * (p9 - 1) :=
        Nat.mul_lt_mul_of_pos_right hab (by omega)
      have ha2 : (S16 * sigP) * ((p9 - 1) * powSum p9 e9) < (S16 * sigP) * (p9 * p9 ^ e9) := by
        have hpos : 0 < S16 * sigP := by
          have : 0 < sigP := by
            by_contra! h0
            have hs0 : sigP = 0 := by omega
            rw [hs0] at hab; simp at hab
          positivity
        exact Nat.mul_lt_mul_of_pos_left hceil hpos
      calc (A16_2 * P * (p9 - 1)) * p9 ^ e9 = (A16_2 * (P * p9 ^ e9)) * (p9 - 1) := by ring
        _ < (S16 * (sigP * powSum p9 e9)) * (p9 - 1) := ha1
        _ = (S16 * sigP) * ((p9 - 1) * powSum p9 e9) := by ring
        _ < (S16 * sigP) * (p9 * p9 ^ e9) := ha2
        _ = (S16 * sigP * p9) * p9 ^ e9 := by ring
    have h2 : A16_2 * P * (p9 - 1) < S16 * sigP * p9 := Nat.lt_of_mul_lt_mul_right h1
    have h3 : A16_2 * P * (p9 - 1) + A16_2 * P = A16_2 * P * p9 := by
      have hp1 : p9 - 1 + 1 = p9 := by omega
      calc A16_2 * P * (p9 - 1) + A16_2 * P = A16_2 * P * (p9 - 1 + 1) := by ring
        _ = A16_2 * P * p9 := by rw [hp1]
    have h4 : (A16_2 * P - S16 * sigP) * p9 + S16 * sigP * p9 = A16_2 * P * p9 := by
      rw [← add_mul, Nat.sub_add_cancel hdefP.le]
    omega
  have hp9_hi2 : p9 ≤ (A16_2 * P - 1) / (A16_2 * P - S16 * sigP) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hp9_lo2 : (S15 * sigP) / (A15_2 * P - S15 * sigP) + 1 ≤ p9 := by
    have h1 : S15 * sigP < (A15_2 * P - S15 * sigP) * p9 := by
      have h2 : (A15_2 * P - S15 * sigP) * p9 + S15 * sigP * p9 = A15_2 * P * p9 := by
        rw [← add_mul, Nat.sub_add_cancel hG15_pos.le]
      have h3 : S15 * sigP * (p9 + 1) = S15 * sigP * p9 + S15 * sigP := by ring
      omega
    have hlt : (S15 * sigP) / (A15_2 * P - S15 * sigP) < p9 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm p9]; exact h1)
    omega
  omega

private lemma powSum_ratio_mono {p e0 : ℕ} (hp : 1 ≤ p) :
    ∀ d, powSum p e0 * p ^ (e0 + d) ≤ powSum p (e0 + d) * p ^ e0
  | 0 => by simp
  | d + 1 => by
    have ihd := powSum_ratio_mono (e0 := e0) hp d
    have hrec : ∀ m, powSum p (m + 1) = 1 + p * powSum p m := by
      intro m
      induction m with
      | zero => simp [powSum_zero, powSum_one]
      | succ t iht =>
        calc powSum p (t + 2)
            = powSum p (t + 1) + p ^ (t + 2) := powSum_succ p (t + 1)
          _ = (1 + p * powSum p t) + p * p ^ (t + 1) := by rw [iht, pow_succ']
          _ = 1 + p * (powSum p t + p ^ (t + 1)) := by ring
          _ = 1 + p * powSum p (t + 1) := by rw [powSum_succ p t]
    rw [show e0 + (d + 1) = e0 + d + 1 by omega, pow_succ, hrec (e0 + d)]
    have h1 : powSum p e0 * (p ^ (e0 + d) * p) ≤ p * powSum p (e0 + d) * p ^ e0 := by
      calc powSum p e0 * (p ^ (e0 + d) * p) = powSum p e0 * p ^ (e0 + d) * p := by ring
        _ ≤ powSum p (e0 + d) * p ^ e0 * p := Nat.mul_le_mul_right p ihd
        _ = p * powSum p (e0 + d) * p ^ e0 := by ring
    calc powSum p e0 * (p ^ (e0 + d) * p) ≤ p * powSum p (e0 + d) * p ^ e0 := h1
      _ ≤ 1 * p ^ e0 + p * powSum p (e0 + d) * p ^ e0 := Nat.le_add_left _ _
      _ = (1 + p * powSum p (e0 + d)) * p ^ e0 := by ring

private def checkPow (cont : ℕ → ℕ → Bool) (p P sigP remMin pe se : ℕ) : ℕ → Bool
  | 0 =>
    decide (MMAX < P * pe * remMin) || decide (A16_2 * (P * pe) ≤ S16 * (sigP * se))
  | fuel + 1 =>
    if MMAX < P * pe * remMin then true
    else if A16_2 * (P * pe) ≤ S16 * (sigP * se) then true
    else cont (P * pe) (sigP * se) && checkPow cont p P sigP remMin (pe * p) (se + pe * p) fuel

private lemma checkPow_extract {cont : ℕ → ℕ → Bool} {p P sigP remMin : ℕ}
    (hp : 1 ≤ p) :
    ∀ (fuel e0 : ℕ), 1 ≤ e0 →
      checkPow cont p P sigP remMin (p ^ e0) (powSum p e0) fuel = true →
      ∀ t : ℕ,
        P * p ^ (e0 + t) * remMin ≤ MMAX →
        S16 * (sigP * powSum p (e0 + t)) < A16_2 * (P * p ^ (e0 + t)) →
        cont (P * p ^ (e0 + t)) (sigP * powSum p (e0 + t)) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro e0 _ h t hhi hdef
    unfold checkPow at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    have hpow : p ^ e0 ≤ p ^ (e0 + t) := Nat.pow_le_pow_right hp (Nat.le_add_right e0 t)
    rcases h with h1 | h2
    · have : P * p ^ e0 * remMin ≤ P * p ^ (e0 + t) * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left P hpow)
      omega
    · have hmon := powSum_ratio_mono hp (e0 := e0) t
      have hmul1 : (A16_2 * (P * p ^ e0)) * p ^ (e0 + t) ≤ (S16 * (sigP * powSum p e0)) * p ^ (e0 + t) :=
        Nat.mul_le_mul_right _ h2
      have hmul2 : (S16 * sigP) * (powSum p e0 * p ^ (e0 + t)) ≤ (S16 * sigP) * (powSum p (e0 + t) * p ^ e0) :=
        Nat.mul_le_mul_left _ hmon
      have hmul3 : (A16_2 * (P * p ^ (e0 + t))) * p ^ e0 ≤ (S16 * (sigP * powSum p (e0 + t))) * p ^ e0 := by
        calc (A16_2 * (P * p ^ (e0 + t))) * p ^ e0
            = (A16_2 * (P * p ^ e0)) * p ^ (e0 + t) := by ring
          _ ≤ (S16 * (sigP * powSum p e0)) * p ^ (e0 + t) := hmul1
          _ = (S16 * sigP) * (powSum p e0 * p ^ (e0 + t)) := by ring
          _ ≤ (S16 * sigP) * (powSum p (e0 + t) * p ^ e0) := hmul2
          _ = (S16 * (sigP * powSum p (e0 + t))) * p ^ e0 := by ring
      have := Nat.le_of_mul_le_mul_right hmul3 (pow_pos hp e0)
      omega
  | succ fuel ih =>
    intro e0 he0 h t hhi hdef
    unfold checkPow at h
    by_cases h1 : MMAX < P * p ^ e0 * remMin
    · have hpow : p ^ e0 ≤ p ^ (e0 + t) := Nat.pow_le_pow_right hp (Nat.le_add_right e0 t)
      have : P * p ^ e0 * remMin ≤ P * p ^ (e0 + t) * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left P hpow)
      omega
    · rw [if_neg h1] at h
      by_cases h2 : A16_2 * (P * p ^ e0) ≤ S16 * (sigP * powSum p e0)
      · have hmon := powSum_ratio_mono hp (e0 := e0) t
        have hmul1 : (A16_2 * (P * p ^ e0)) * p ^ (e0 + t) ≤ (S16 * (sigP * powSum p e0)) * p ^ (e0 + t) :=
          Nat.mul_le_mul_right _ h2
        have hmul2 : (S16 * sigP) * (powSum p e0 * p ^ (e0 + t)) ≤ (S16 * sigP) * (powSum p (e0 + t) * p ^ e0) :=
          Nat.mul_le_mul_left _ hmon
        have hmul3 : (A16_2 * (P * p ^ (e0 + t))) * p ^ e0 ≤ (S16 * (sigP * powSum p (e0 + t))) * p ^ e0 := by
          calc (A16_2 * (P * p ^ (e0 + t))) * p ^ e0
              = (A16_2 * (P * p ^ e0)) * p ^ (e0 + t) := by ring
            _ ≤ (S16 * (sigP * powSum p e0)) * p ^ (e0 + t) := hmul1
            _ = (S16 * sigP) * (powSum p e0 * p ^ (e0 + t)) := by ring
            _ ≤ (S16 * sigP) * (powSum p (e0 + t) * p ^ e0) := hmul2
            _ = (S16 * (sigP * powSum p (e0 + t))) * p ^ e0 := by ring
        have := Nat.le_of_mul_le_mul_right hmul3 (pow_pos hp e0)
        omega
      · rw [if_neg h2, Bool.and_eq_true] at h
        cases t with
        | zero => simpa using h.1
        | succ t' =>
          have hstep : p ^ e0 * p = p ^ (e0 + 1) := (pow_succ p e0).symm
          have hright := h.2
          rw [hstep, ← powSum_succ] at hright
          have heq : e0 + (t' + 1) = (e0 + 1) + t' := by omega
          rw [heq] at hhi hdef ⊢
          exact ih (e0 + 1) (by omega) hright t' hhi hdef

private def checkList (k : ℕ) (cont : List ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | p :: rest, P, sigP =>
    let mp := minProdAcc k (p :: rest) P
    if mp != 0 && decide (MMAX < mp) then true
    else
      let nr := minProdAcc k (p :: rest) 1
      let dr := ceilDenAcc k (p :: rest) 1
      if nr != 0 && decide (S16 * sigP * nr ≤ A16_2 * P * dr) then true
      else
        let remMin := minProdAcc (k - 1) rest 1
        if remMin == 0 then false
        else
          checkPow (fun P1 s1 => cont rest P1 s1) p P sigP remMin p (1 + p) 6 &&
          checkList k cont rest P sigP

private def checkSearch : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, [], _, _ => false
  | 1, p :: _, P, sigP => checkLeaf p P sigP
  | k + 2, ps, P, sigP => checkList (k + 2) (checkSearch (k + 1)) ps P sigP

private lemma checkSearch_sound :
    ∀ (k : ℕ) (ps : List ℕ) (P sigP : ℕ) (fs : List (ℕ × ℕ)),
      1 ≤ P →
      primesComplete ps = true →
      (∀ q ∈ ps, 2 ≤ q) →
      checkSearch (k + 1) ps P sigP = true →
      fs.length = k + 1 →
      fs.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2) →
      (∀ a ∈ ps.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b) →
      P * prodVal fs ≤ MMAX →
      S16 * sigP < A16_2 * P →
      (∀ pref suf, fs = pref ++ suf → suf ≠ [] →
        S16 * (sigP * sigVal pref) < A16_2 * (P * prodVal pref)) →
      A16_2 * (P * prodVal fs) < S16 * (sigP * sigVal fs) →
      S15 * (sigP * sigVal fs) < A15_2 * (P * prodVal fs) →
      False := by
  intro k
  induction k with
  | zero =>
    intro ps P sigP fs hP _ _ hchk hlen _ hfac hhead hhi hdefP _ hab hdef15
    cases ps with
    | nil => simp [checkSearch] at hchk
    | cons p rest =>
      cases fs with
      | nil => simp at hlen
      | cons x tl =>
        cases tl with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [checkSearch] at hchk
          have hx_ge : p ≤ x.1 := hhead p rfl x.1 rfl
          have hxf := hfac x (by simp)
          simp only [prodVal, sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhi hab hdef15
          exact checkLeaf_sound hchk hP hx_ge hxf.1.two_le hxf.2 hhi hdefP hab hdef15
  | succ k ihk =>
    intro ps P sigP fs hP hcomp hps2 hchk hlen hpw hfac hhead hhi hdefP hdef_pref hab hdef15
    unfold checkSearch at hchk
    induction ps with
    | nil => simp [checkList] at hchk
    | cons p rest ih =>
      unfold checkList at hchk
      dsimp only at hchk
      by_cases hpr : (minProdAcc (k + 2) (p :: rest) P != 0 &&
          decide (MMAX < minProdAcc (k + 2) (p :: rest) P)) = true
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpr
        have hpslen : k + 2 ≤ (p :: rest).length := by
          by_contra! hlt
          exact hpr.1 (minProdAcc_zero_of_lt (k + 2) (p :: rest) P hlt)
        rw [minProdAcc_eq (k + 2) (p :: rest) P hpslen] at hpr
        have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
        have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
          intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
        have hfa := tail_bound_of_complete hcomp hpw' hpr' hhead
          (by simp only [List.length_map, hlen]; exact hpslen)
        rw [List.length_map, hlen, show k + 1 + 1 = k + 2 by omega] at hfa
        have hprod := prod_le_prodVal hfa (fun x hx => (hfac x hx).2)
        have := Nat.mul_le_mul_left P hprod
        omega
      · rw [if_neg hpr] at hchk
        by_cases hceil : (minProdAcc (k + 2) (p :: rest) 1 != 0 &&
            decide (S16 * sigP * minProdAcc (k + 2) (p :: rest) 1 ≤
              A16_2 * P * ceilDenAcc (k + 2) (p :: rest) 1)) = true
        · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hceil
          have hpslen : k + 2 ≤ (p :: rest).length := by
            by_contra! hlt
            exact hceil.1 (minProdAcc_zero_of_lt (k + 2) (p :: rest) 1 hlt)
          rw [minProdAcc_eq (k + 2) (p :: rest) 1 hpslen,
            ceilDenAcc_eq (k + 2) (p :: rest) 1 hpslen, one_mul, one_mul] at hceil
          have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
          have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
            intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
          have hfa := tail_bound_of_complete hcomp hpw' hpr' hhead
            (by simp only [List.length_map, hlen]; exact hpslen)
          rw [List.length_map, hlen, show k + 1 + 1 = k + 2 by omega] at hfa
          have hne : ((p :: rest).take (k + 2)) ≠ [] := by simp
          have hge2 : ∀ q ∈ (p :: rest).take (k + 2), 2 ≤ q :=
            fun q hq => hps2 q (List.mem_of_mem_take hq)
          have hlt := ceiling_list_lt hne hge2 hfa
          set nr := ((p :: rest).take (k + 2)).prod
          set dr := (((p :: rest).take (k + 2)).map (· - 1)).prod
          have hsigP_pos : 0 < sigP := by
            by_contra! h0
            have hs0 : sigP = 0 := by omega
            rw [hs0] at hab; simp at hab
          have h1 : (S16 * sigP) * (dr * sigVal fs) < (S16 * sigP) * (nr * prodVal fs) :=
            Nat.mul_lt_mul_of_pos_left hlt (by positivity)
          have h2 : (S16 * sigP * nr) * prodVal fs ≤ (A16_2 * P * dr) * prodVal fs :=
            Nat.mul_le_mul_right _ hceil.2
          have h3 : (S16 * (sigP * sigVal fs)) * dr < (A16_2 * (P * prodVal fs)) * dr := by
            calc (S16 * (sigP * sigVal fs)) * dr = (S16 * sigP) * (dr * sigVal fs) := by ring
              _ < (S16 * sigP) * (nr * prodVal fs) := h1
              _ = (S16 * sigP * nr) * prodVal fs := by ring
              _ ≤ (A16_2 * P * dr) * prodVal fs := h2
              _ = (A16_2 * (P * prodVal fs)) * dr := by ring
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        · rw [if_neg hceil] at hchk
          have hsubk : k + 2 - 1 = k + 1 := by omega
          rw [hsubk] at hchk
          have hrm_ne : minProdAcc (k + 1) rest 1 ≠ 0 := by
            intro h0; simp [h0] at hchk
          rw [if_neg (by simp [hrm_ne]), Bool.and_eq_true] at hchk
          cases fs with
          | nil => simp at hlen
          | cons x tail =>
            have htail_len : tail.length = k + 1 := by simpa using hlen
            have hx_ge : p ≤ x.1 := hhead p rfl x.1 rfl
            by_cases hx_eq : x.1 = p
            · have hrest_len : k + 1 ≤ rest.length := by
                by_contra! hlt
                exact hrm_ne (minProdAcc_zero_of_lt (k + 1) rest 1 hlt)
              have htail_head : ∀ a ∈ rest.head?, ∀ b ∈ (tail.map Prod.fst).head?, a ≤ b := by
                intro a ha b hb
                cases rest with
                | nil => simp at ha
                | cons p' rest' =>
                  cases tail with
                  | nil => simp at hb
                  | cons y tail' =>
                    simp only [List.head?_cons, List.map_cons, Option.mem_def, Option.some.injEq] at ha hb
                    subst ha; subst hb
                    have hlt : x.1 < y.1 := (List.pairwise_cons.mp hpw).1 y (by simp)
                    rw [hx_eq] at hlt
                    exact next_prime_ge hcomp (hfac y (by simp)).1 hlt
              have hremMin_le : minProdAcc (k + 1) rest 1 ≤ prodVal tail := by
                rw [minProdAcc_eq (k + 1) rest 1 hrest_len, one_mul]
                have hpw' : (tail.map Prod.fst).Pairwise (· < ·) := by
                  rw [List.pairwise_map]; exact (List.pairwise_cons.mp hpw).2
                have hpr' : ∀ q ∈ tail.map Prod.fst, q.Prime := by
                  intro q hq; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
                  exact (hfac y (by simp [hy])).1
                have hfa := tail_bound_of_complete (primesComplete_tail hcomp) hpw' hpr' htail_head
                  (by simp only [List.length_map, htail_len]; exact hrest_len)
                rw [List.length_map, htail_len] at hfa
                exact prod_le_prodVal hfa (fun y hy => (hfac y (by simp [hy])).2)
              have hxe : 1 ≤ x.2 := (hfac x (by simp)).2
              have hp_pos : 1 ≤ p := (hx_eq ▸ (hfac x (by simp)).1).pos
              have hPpe_hi : P * p ^ (1 + (x.2 - 1)) * minProdAcc (k + 1) rest 1 ≤ MMAX := by
                have h1e : 1 + (x.2 - 1) = x.2 := by omega
                rw [h1e, ← hx_eq]
                have h1 : P * x.1 ^ x.2 * minProdAcc (k + 1) rest 1 ≤ P * x.1 ^ x.2 * prodVal tail :=
                  Nat.mul_le_mul_left _ hremMin_le
                have h2 : P * x.1 ^ x.2 * prodVal tail = P * prodVal (x :: tail) := by
                  rw [prodVal_cons]; ring
                exact (h1.trans_eq h2).trans hhi
              have htail_ne : tail ≠ [] := by intro h0; simp [h0] at htail_len
              have hPpe_def : S16 * (sigP * powSum p (1 + (x.2 - 1))) < A16_2 * (P * p ^ (1 + (x.2 - 1))) := by
                have h1e : 1 + (x.2 - 1) = x.2 := by omega
                rw [h1e, ← hx_eq]
                simpa [sigVal, prodVal] using hdef_pref [x] tail rfl htail_ne
              have hcp : checkPow (fun P1 s1 => checkSearch (k + 1) rest P1 s1) p P sigP
                  (minProdAcc (k + 1) rest 1) (p ^ 1) (powSum p 1) 6 = true := by
                simpa only [pow_one, powSum_one] using hchk.1
              have hnxt := checkPow_extract hp_pos 6 1 (by omega) hcp (x.2 - 1) hPpe_hi hPpe_def
              have h1e : 1 + (x.2 - 1) = x.2 := by omega
              rw [h1e] at hnxt hPpe_def
              exact ihk rest (P * p ^ x.2) (sigP * powSum p x.2) tail
                (Nat.mul_pos hP (pow_pos hp_pos _))
                (primesComplete_tail hcomp) (fun q hq => hps2 q (by simp [hq]))
                hnxt htail_len (List.pairwise_cons.mp hpw).2
                (fun y hy => hfac y (by simp [hy])) htail_head
                (by rw [mul_assoc, ← hx_eq, ← prodVal_cons]; exact hhi)
                hPpe_def
                (fun pref suf hts hsuf => by
                  have h := hdef_pref (x :: pref) suf (by rw [List.cons_append, hts]) hsuf
                  rw [sigVal_cons, prodVal_cons, hx_eq] at h
                  simpa only [mul_assoc] using h)
                (by rw [mul_assoc, mul_assoc, ← hx_eq, ← prodVal_cons, ← sigVal_cons]; exact hab)
                (by rw [mul_assoc, mul_assoc, ← hx_eq, ← prodVal_cons, ← sigVal_cons]; exact hdef15)
            · have hlt : p < x.1 := lt_of_le_of_ne hx_ge (Ne.symm hx_eq)
              cases rest with
              | nil => simp [checkList] at hchk
              | cons p' rest' =>
                have hp'le : p' ≤ x.1 := next_prime_ge hcomp (hfac x (by simp)).1 hlt
                exact ih (primesComplete_tail hcomp) (fun q hq => hps2 q (by simp [hq]))
                  (fun a ha b hb => by
                    simp only [List.head?_cons, List.map_cons, Option.mem_def, Option.some.injEq] at ha hb
                    subst ha; subst hb; exact hp'le) hchk.2

private def checkFivePow (bPow bSig : ℕ) : ℕ → Bool
  | 0 =>
    let mp := minProdAcc 7 primesSmall bPow
    mp != 0 && decide (MMAX < mp)
  | fuel + 1 =>
    let mp := minProdAcc 7 primesSmall bPow
    if mp != 0 && decide (MMAX < mp) then true
    else checkSearch 7 primesSmall bPow bSig && checkFivePow (bPow * 5) (bSig + bPow * 5) fuel

private lemma checkFivePow_true : checkFivePow 5 6 8 = true := by decide +kernel

private lemma checkFivePow_sound :
    ∀ (fuel b0 : ℕ), 1 ≤ b0 →
      checkFivePow (5 ^ b0) (powSum 5 b0) fuel = true →
      ∀ (t : ℕ) (fs : List (ℕ × ℕ)),
        fs.length = 7 →
        fs.Pairwise (fun x y => x.1 < y.1) →
        (∀ x ∈ fs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2) →
        5 ^ (b0 + t) * prodVal fs ≤ MMAX →
        S16 * powSum 5 (b0 + t) < A16_2 * 5 ^ (b0 + t) →
        (∀ pref suf, fs = pref ++ suf → suf ≠ [] →
          S16 * (powSum 5 (b0 + t) * sigVal pref) < A16_2 * (5 ^ (b0 + t) * prodVal pref)) →
        A16_2 * (5 ^ (b0 + t) * prodVal fs) < S16 * (powSum 5 (b0 + t) * sigVal fs) →
        S15 * (powSum 5 (b0 + t) * sigVal fs) < A15_2 * (5 ^ (b0 + t) * prodVal fs) →
        False := by
  intro fuel
  induction fuel with
  | zero =>
    intro b0 _ h t fs hlen hpw hfac hhi _ _ _ _
    unfold checkFivePow at h
    dsimp only at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    have hpslen : 7 ≤ primesSmall.length := by decide
    rw [minProdAcc_eq 7 primesSmall (5 ^ b0) hpslen] at h
    have hhead : ∀ a ∈ primesSmall.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b := by
      intro a ha b hb
      have ha11 : a = 11 := by simp [primesSmall] at ha; exact ha.symm
      subst ha11
      cases fs with
      | nil => simp at hb
      | cons x tl =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb; exact (hfac x (by simp)).2.1
    have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
    have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
      intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
    have hfa := tail_bound_of_complete primesSmall_complete hpw' hpr' hhead
      (by simp only [List.length_map, hlen]; exact hpslen)
    rw [List.length_map, hlen] at hfa
    have hprod := prod_le_prodVal hfa (fun x hx => (hfac x hx).2.2)
    have hpow : 5 ^ b0 ≤ 5 ^ (b0 + t) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right b0 t)
    have h1 : 5 ^ b0 * (primesSmall.take 7).prod ≤ 5 ^ (b0 + t) * prodVal fs :=
      Nat.mul_le_mul hpow hprod
    omega
  | succ fuel ih =>
    intro b0 hb0 h t fs hlen hpw hfac hhi hdef5 hdef_pref hab hdef15
    unfold checkFivePow at h
    dsimp only at h
    have hhead : ∀ a ∈ primesSmall.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b := by
      intro a ha b hb
      have ha11 : a = 11 := by simp [primesSmall] at ha; exact ha.symm
      subst ha11
      cases fs with
      | nil => simp at hb
      | cons x tl =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb; exact (hfac x (by simp)).2.1
    by_cases hpr : (minProdAcc 7 primesSmall (5 ^ b0) != 0 &&
        decide (MMAX < minProdAcc 7 primesSmall (5 ^ b0))) = true
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpr
      have hpslen : 7 ≤ primesSmall.length := by decide
      rw [minProdAcc_eq 7 primesSmall (5 ^ b0) hpslen] at hpr
      have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
      have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
        intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
      have hfa := tail_bound_of_complete primesSmall_complete hpw' hpr' hhead
        (by simp only [List.length_map, hlen]; exact hpslen)
      rw [List.length_map, hlen] at hfa
      have hprod := prod_le_prodVal hfa (fun x hx => (hfac x hx).2.2)
      have hpow : 5 ^ b0 ≤ 5 ^ (b0 + t) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right b0 t)
      have h1 : 5 ^ b0 * (primesSmall.take 7).prod ≤ 5 ^ (b0 + t) * prodVal fs :=
        Nat.mul_le_mul hpow hprod
      omega
    · rw [if_neg hpr, Bool.and_eq_true] at h
      cases t with
      | zero =>
        simp only [Nat.add_zero] at hhi hdef5 hdef_pref hab hdef15
        exact checkSearch_sound 6 primesSmall (5 ^ b0) (powSum 5 b0) fs
          (pow_pos (by decide : 0 < 5) b0) primesSmall_complete primesSmall_ge2 h.1 hlen hpw
          (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2⟩) hhead hhi hdef5 hdef_pref hab hdef15
      | succ t' =>
        have hstep : 5 ^ b0 * 5 = 5 ^ (b0 + 1) := (pow_succ 5 b0).symm
        have h2 := h.2
        rw [hstep, ← powSum_succ] at h2
        have hbt : b0 + (t' + 1) = (b0 + 1) + t' := by omega
        rw [hbt] at hhi hdef5 hdef_pref hab hdef15
        exact ih (b0 + 1) (by omega) h2 t' fs hlen hpw hfac hhi hdef5 hdef_pref hab hdef15

private lemma sigma_3_16 : sigma 1 (3 ^ 16) = S16 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide +kernel

private lemma sigma_3_15 : sigma 1 (3 ^ 15) = S15 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide +kernel

/- Part 3: Main theorem -/

private lemma main_solution (n : ℕ) (hbound : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 9) (h5 : 5 ∣ n)
    (hnot7 : ¬ 7 ∣ n) (he3 : n.factorization 3 = 16) : n.Pseudoperfect := by
  exfalso
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  set ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 9 := by simpa [ps, Finset.length_sort] using hcard
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 7 := by
    intro p hp
    have hmem := (Finset.mem_sort _).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    refine ⟨hpr, hdvd, ?_, ?_⟩
    · rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hdvd)
    · rintro rfl; exact hnot7 hdvd
  rcases hps_eq : ps with _ | ⟨q1, _ | ⟨q2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hps_eq] at hps_len
  rw [hps_eq] at hps_pw hps_mem
  have h3_in : 3 ∈ [q1, q2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq]; exact (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩)
  have h5_in : 5 ∈ [q1, q2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq]; exact (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩)
  have hq1_eq : q1 = 3 := by
    have hq1p := hps_mem q1 (by simp)
    have hq1_ge3 : 3 ≤ q1 := by have := hq1p.1.two_le; omega
    have hq1_le3 : q1 ≤ 3 := by
      rcases List.mem_cons.mp h3_in with rfl | htl
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hps_pw).1 3 htl)
    omega
  subst hq1_eq
  have hpw2 := (List.pairwise_cons.mp hps_pw).2
  have hq2_eq : q2 = 5 := by
    have h3_lt_q2 : 3 < q2 := (List.pairwise_cons.mp hps_pw).1 q2 (by simp)
    have hq2p := hps_mem q2 (by simp)
    have hq2_ge5 : 5 ≤ q2 := by
      by_contra! hlt; interval_cases q2; norm_num at hq2p
    have hq2_le5 : q2 ≤ 5 := by
      rcases List.mem_cons.mp h5_in with h | htl
      · omega
      · rcases List.mem_cons.mp htl with rfl | htl2
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw2).1 5 htl2)
    omega
  subst hq2_eq
  have hpw3 := (List.pairwise_cons.mp hpw2).2
  have hp3_ge11 : 11 ≤ p3 := by
    have h5_lt : 5 < p3 := (List.pairwise_cons.mp hpw2).1 p3 (by simp)
    have hp3p := hps_mem p3 (by simp)
    by_contra! hlt
    interval_cases p3 <;> first | omega | (have := hp3p.1; norm_num at this)
  set b := n.factorization 5
  have hb : 1 ≤ b := hp5.factorization_pos_of_dvd hn0 h5
  set tail7 : List (ℕ × ℕ) :=
    [(p3, n.factorization p3), (p4, n.factorization p4), (p5, n.factorization p5),
     (p6, n.factorization p6), (p7, n.factorization p7), (p8, n.factorization p8),
     (p9, n.factorization p9)]
  have htail7_pw : tail7.Pairwise (fun x y => x.1 < y.1) := by
    simpa [tail7, List.pairwise_map] using hpw3
  have htail7_fac : ∀ x ∈ tail7, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 := by
    have hpw_u := hpw3
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw_u
    have hcheck : ∀ q, q ∈ [p3, p4, p5, p6, p7, p8, p9] → 11 ≤ q →
        q.Prime ∧ 11 ≤ q ∧ 1 ≤ n.factorization q := by
      intro q hq h11
      have hm := hps_mem q (by simp [hq])
      exact ⟨hm.1, h11, hm.1.factorization_pos_of_dvd hn0 hm.2.1⟩
    intro x hx
    simp only [tail7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcheck p3 (by simp) (by omega)
    · exact hcheck p4 (by simp) (by omega)
    · exact hcheck p5 (by simp) (by omega)
    · exact hcheck p6 (by simp) (by omega)
    · exact hcheck p7 (by simp) (by omega)
    · exact hcheck p8 (by simp) (by omega)
    · exact hcheck p9 (by simp) (by omega)
  set m := 5 ^ b * prodVal tail7
  have hn_eq : n = 3 ^ 16 * m := by
    have hprod := (Nat.prod_primeFactors_pow_factorization hn0).symm
    have hnodup : ps.Nodup := Finset.sort_nodup _ _
    have h1 : (ps.map fun p => p ^ n.factorization p).prod = n := by
      rw [← List.prod_toFinset _ hnodup, Finset.sort_toFinset]
      exact hprod
    rw [hps_eq] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, he3, mul_one] at h1
    dsimp [m, tail7, prodVal, b]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  have hcop_5_t7 : Nat.Coprime (5 ^ b) (prodVal tail7) := by
    apply coprime_of_lt_primes
    intro x hx
    have hxf := htail7_fac x hx
    exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
  have hcop_3_m : Nat.Coprime 3 m := by
    dsimp [m]
    apply Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 5).pow_right b)
    apply coprime_of_lt_primes
    intro x hx
    have hxf := htail7_fac x hx
    exact (Nat.coprime_primes hp3 hxf.1).mpr (by omega)
  have hsig_m : sigma 1 m = powSum 5 b * sigVal tail7 := by
    rw [show m = 5 ^ b * prodVal tail7 from rfl,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_5_t7,
      sigma_one_apply_prime_pow hp5,
      sigVal_eq_sigma_prodVal htail7_pw (fun x hx => (htail7_fac x hx).1)]
    rfl
  have hm_hi : m ≤ MMAX := by
    by_contra! hgt
    have h1 : 3 ^ 16 * (MMAX + 1) ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul_left _ hgt
    have h2 : 10 ^ 21 ≤ 3 ^ 16 * (MMAX + 1) := by decide +kernel
    exact not_lt_of_ge (h2.trans h1) hbound
  have hab_m : A16_2 * m < S16 * (powSum 5 b * sigVal tail7) := by
    have hAb : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
    rw [hn_eq, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 16),
      sigma_3_16, hsig_m] at hAb
    have h2eq : 2 * (3 ^ 16 * m) = A16_2 * m := by norm_num; ring
    rw [h2eq] at hAb
    exact hAb
  have hdef15_m : S15 * (powSum 5 b * sigVal tail7) < A15_2 * m := by
    have hm_pos : 0 < m :=
      Nat.mul_pos (pow_pos (by decide : 0 < 5) b) (prodVal_pos fun x hx => (htail7_fac x hx).1.pos)
    have hd_mem : 3 ^ 15 * m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨3, by rw [hn_eq]; ring⟩, ?_⟩
      have hlt : 3 ^ 15 * m < 3 * (3 ^ 15 * m) := by nlinarith only [hm_pos]
      have heq : 3 * (3 ^ 15 * m) = n := by rw [hn_eq]; ring
      rwa [heq] at hlt
    have hdef := deficient_sigma (Nat.mul_pos (pow_pos (by decide : 0 < 3) 15) hm_pos).ne' (hprim _ hd_mem)
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 15),
      sigma_3_15, hsig_m] at hdef
    have h2eq : 2 * (3 ^ 15 * m) = A15_2 * m := by norm_num; ring
    rw [h2eq] at hdef
    exact hdef
  have hdef_pref : ∀ pref suf, tail7 = pref ++ suf → suf ≠ [] →
      S16 * (powSum 5 b * sigVal pref) < A16_2 * (5 ^ b * prodVal pref) := by
    intro pref suf hsplit hsuf_ne
    set d := 3 ^ 16 * (5 ^ b * prodVal pref)
    have hprod_split : prodVal tail7 = prodVal pref * prodVal suf := by
      rw [hsplit]; simp [prodVal, List.map_append, List.prod_append]
    have hd_dvd : d ∣ n := ⟨prodVal suf, by rw [hn_eq]; dsimp [d, m]; rw [hprod_split]; ring⟩
    have hsuf_gt1 : 1 < prodVal suf := by
      obtain ⟨y, tl, hy⟩ := List.exists_cons_of_ne_nil hsuf_ne
      rw [hy, prodVal_cons]
      have hyf := htail7_fac y (by rw [hsplit, hy]; simp)
      have h2 : 2 ≤ y.1 ^ y.2 := hyf.1.two_le.trans (Nat.le_self_pow (by omega) y.1)
      have htl : 1 ≤ prodVal tl := prodVal_pos fun z hz => (htail7_fac z (by rw [hsplit, hy]; simp [hz])).1.pos
      nlinarith only [h2, htl]
    have hd_pos : 0 < d := by
      have hp_pos := prodVal_pos (fs := pref) fun z hz => (htail7_fac z (by rw [hsplit]; exact List.mem_append_left _ hz)).1.pos
      dsimp [d]; exact Nat.mul_pos (pow_pos (by decide : 0 < 3) 16) (Nat.mul_pos (pow_pos (by decide : 0 < 5) b) hp_pos)
    have hd_lt : d < n := by
      have hnd : n = d * prodVal suf := by rw [hn_eq]; dsimp [d, m]; rw [hprod_split]; ring
      rw [hnd]; nlinarith only [hd_pos, hsuf_gt1]
    have hdef_d := deficient_sigma hd_pos.ne' (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
    have hcop_5_p : Nat.Coprime (5 ^ b) (prodVal pref) := by
      apply coprime_of_lt_primes
      intro x hx
      have hxf := htail7_fac x (by rw [hsplit]; exact List.mem_append_left _ hx)
      exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
    have hcop_3_p : Nat.Coprime (3 ^ 16) (5 ^ b * prodVal pref) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 5).pow_right b)
      apply coprime_of_lt_primes
      intro x hx
      have hxf := htail7_fac x (by rw [hsplit]; exact List.mem_append_left _ hx)
      exact (Nat.coprime_primes hp3 hxf.1).mpr (by omega)
    have hpw_pref : pref.Pairwise (fun x y => x.1 < y.1) := by
      rw [hsplit, List.pairwise_append] at htail7_pw; exact htail7_pw.1
    have hpr_pref : ∀ x ∈ pref, x.1.Prime := fun x hx => (htail7_fac x (by rw [hsplit]; exact List.mem_append_left _ hx)).1
    rw [show d = 3 ^ 16 * (5 ^ b * prodVal pref) from rfl,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_3_p,
      sigma_3_16,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_5_p,
      sigma_one_apply_prime_pow hp5,
      ← sigVal_eq_sigma_prodVal hpw_pref hpr_pref] at hdef_d
    have h2eq : 2 * (3 ^ 16 * (5 ^ b * prodVal pref)) = A16_2 * (5 ^ b * prodVal pref) := by norm_num; ring
    rw [h2eq] at hdef_d
    exact hdef_d
  have hdef5 : S16 * powSum 5 b < A16_2 * 5 ^ b := by
    have h := hdef_pref [] tail7 rfl (by simp [tail7])
    simpa [prodVal, sigVal] using h
  dsimp only [m] at hm_hi hab_m hdef15_m
  have hb_split : b = 1 + (b - 1) := by omega
  rw [hb_split] at hm_hi hdef5 hdef_pref hab_m hdef15_m
  exact checkFivePow_sound 8 1 le_rfl (by simpa only [pow_one, powSum_one] using checkFivePow_true)
    (b - 1) tail7 (by simp [tail7]) htail7_pw htail7_fac hm_hi hdef5 hdef_pref hab_m hdef15_m

end Erdos470Card9V3Eq16

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro n hbound ho ha hprim h3 hcard h5 hnot7 he3
  exact Erdos470Card9V3Eq16.main_solution n hbound ho ha hprim h3 hcard h5 hnot7 he3
