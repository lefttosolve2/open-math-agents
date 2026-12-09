import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2

/-!
# Primitive odd abundant numbers below 10^21 with 7 prime factors and 3^22 dividing n

No odd primitive abundant integer below 10^21 has 7 distinct prime factors and
3-adic valuation at least 22.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2
-- Credit: @para1lel

namespace Erdos470H1Proof

open Finset ArithmeticFunction

private def M_LO : ℕ := 31381059609
private def M_HI : ℕ := 31866355453

private def primesList : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
   347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
   433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
   619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
   727, 733, 739, 743]

/- Part 1: Prime list completeness -/

private def hasFactorFrom (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then false
    else if n % d == 0 then true
    else hasFactorFrom n (d + 1) fuel

private lemma not_prime_of_hasFactorFrom {n d fuel : ℕ} (hd : 2 ≤ d)
    (h : hasFactorFrom n d fuel = true) : ¬ n.Prime := by
  induction fuel generalizing d with
  | zero => simp [hasFactorFrom] at h
  | succ fuel ih =>
    unfold hasFactorFrom at h
    by_cases hlt : n < d * d
    · simp [hlt] at h
    · by_cases hmod : n % d = 0
      · intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
        · omega
        · nlinarith
      · simp [hlt, hmod] at h
        exact ih (by omega) h

private def allComposite (k : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => hasFactorFrom k 2 k && allComposite (k + 1) len

private lemma not_prime_of_allComposite {k len q : ℕ}
    (h : allComposite k len = true) (hlo : k ≤ q) (hhi : q < k + len) : ¬ q.Prime := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
    unfold allComposite at h
    rw [Bool.and_eq_true] at h
    by_cases hq : q = k
    · subst hq
      exact not_prime_of_hasFactorFrom (by omega) h.1
    · exact ih h.2 (by omega) (by omega)

private def primesComplete : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    decide (a < b) && allComposite (a + 1) (b - a - 1) && primesComplete (b :: rest)

private lemma primesComplete_tail {a : ℕ} {rest : List ℕ}
    (h : primesComplete (a :: rest) = true) : primesComplete rest = true := by
  cases rest with
  | nil => rfl
  | cons b tl =>
    simp only [primesComplete, Bool.and_eq_true] at h
    exact h.2

private lemma next_prime_ge {a b q : ℕ} {tl : List ℕ}
    (hc : primesComplete (a :: b :: tl) = true) (hq : q.Prime) (hgt : a < q) : b ≤ q := by
  unfold primesComplete at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  by_contra! hlt
  exact not_prime_of_allComposite hc.1.2 (by omega) (by omega) hq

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
  | p :: ps', q :: qs', hc, hpw, hpr, hhead, hlen => by
    simp only [List.length_cons, List.take_succ_cons]
    refine List.Forall₂.cons (hhead p rfl q rfl) ?_
    cases qs' with
    | nil => simp
    | cons q' qs'' =>
      cases ps' with
      | nil => simp at hlen
      | cons p' ps'' =>
        have hlt : q < q' := (List.pairwise_cons.mp hpw).1 q' (by simp)
        have hpq' : p < q' := lt_of_le_of_lt (hhead p rfl q rfl) hlt
        have hq'p : q'.Prime := hpr q' (by simp)
        have hp'q' : p' ≤ q' := next_prime_ge hc hq'p hpq'
        exact tail_bound_of_complete (primesComplete_tail hc)
          (List.pairwise_cons.mp hpw).2
          (fun x hx => hpr x (List.mem_cons_of_mem _ hx))
          (fun a ha b hb => by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
            subst ha; subst hb; exact hp'q')
          (by simpa using hlen)

private lemma primesList_complete : primesComplete primesList = true := by
  decide +kernel

private lemma primesList_ge_five : primesList.all (fun p => decide (5 ≤ p)) = true := by
  decide +kernel

private lemma primesList_odd : primesList.all (fun p => p % 2 == 1) = true := by
  decide +kernel

/- Part 2: Pure natural-number branch-and-bound checker and soundness -/

private def checkPowersLast (p B S pe spe : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m := B * pe
    if M_HI < m then true
    else
      if M_LO ≤ m && 3 * S * spe == 4 * (m + 1) then false
      else
        let pe' := pe * p
        checkPowersLast p B S pe' (spe + pe') fuel

private def checkHighPow (p B S D : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if M_HI < B * (p * p) || 4 * B ≤ D * p then true
    else
      let ok := if p % 3 == 0 then true else checkPowersLast p B S (p * p) (1 + p + p * p) 16
      ok && checkHighPow (p + 2) B S D fuel

private def checkLast (pMin B S : ℕ) : Bool :=
  let D := 4 * B - 3 * S
  if D == 0 || 4 * B ≤ D * pMin then true
  else
    let num := 3 * S - 4
    let ok1 :=
      if num % D == 0 then
        let p := num / D
        p < pMin || B * p < M_LO || M_HI < B * p
      else true
    ok1 && checkHighPow pMin B S D 250

private def minProdAcc : ℕ → List ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | _ + 1, [], _ => 0
  | k + 1, p :: rest, acc => minProdAcc k rest (acc * p)

private def ceilCheck : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, lhs, rhs => decide (lhs ≤ rhs)
  | _ + 1, [], _, _ => false
  | k + 1, p :: rest, lhs, rhs => ceilCheck k rest (lhs * p) (rhs * (p - 1))

private def canPrune (rem : ℕ) (ps : List ℕ) (B S : ℕ) : Bool :=
  let mp := minProdAcc rem ps B
  (mp != 0 && decide (M_HI < mp)) || ceilCheck rem ps (3 * S) (4 * B)

private def checkPowersStep (nextCheck : ℕ → ℕ → Bool) (p B S remMin pe spe : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let newB := B * pe
    if M_HI < newB * remMin then true
    else
      let newS := S * spe
      if 4 * newB < 3 * newS then true
      else
        nextCheck newB newS &&
        let pe' := pe * p
        checkPowersStep nextCheck p B S remMin pe' (spe + pe') fuel

private def checkList (rem : ℕ) (nextStep : List ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | p :: rest, B, S =>
    if canPrune rem (p :: rest) B S then true
    else
      let remMin := minProdAcc (rem - 1) rest 1
      if remMin == 0 then false
      else
        checkPowersStep (nextStep rest) p B S remMin p (1 + p) 16 &&
        checkList rem nextStep rest B S

private def checkSearch : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, [], _, _ => false
  | 1, pMin :: _, B, S => checkLast pMin B S
  | rem + 2, ps, B, S => checkList (rem + 2) (checkSearch (rem + 1)) ps B S

private def powSum (p e : ℕ) : ℕ :=
  ∑ i ∈ range (e + 1), p ^ i

private lemma powSum_zero (p : ℕ) : powSum p 0 = 1 := by
  simp [powSum]

private lemma powSum_succ (p e : ℕ) : powSum p (e + 1) = powSum p e + p ^ (e + 1) := by
  simp [powSum, Finset.sum_range_succ]

private lemma powSum_one (p : ℕ) : powSum p 1 = 1 + p := by
  simp [powSum, Finset.sum_range_succ]

private lemma powSum_two (p : ℕ) : powSum p 2 = 1 + p + p * p := by
  simp [powSum, Finset.sum_range_succ, pow_two]

private lemma powSum_pos (p e : ℕ) : 1 ≤ powSum p e := by
  induction e with
  | zero => simp [powSum_zero]
  | succ e ih => rw [powSum_succ]; omega

private lemma powSum_mul_sub_one (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * powSum p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp [powSum_zero]
    omega
  | succ e ih =>
    rw [powSum_succ, mul_add]
    have hmul : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 1 + 1) := by
      have hp1 : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1)
          = (p - 1 + 1) * p ^ (e + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [hp1]
        _ = p ^ (e + 1 + 1) := (pow_succ' p (e + 1)).symm
    omega

private lemma powSum_ceiling {r q e : ℕ} (hr : 2 ≤ r) (hrq : r ≤ q) :
    (r - 1) * powSum q e < r * q ^ e := by
  have h1 : (q - 1) * powSum q e + 1 = q ^ (e + 1) := powSum_mul_sub_one q e (by omega)
  have h2 : (r - 1) * q ≤ r * (q - 1) := by
    have : (r - 1) * q + q = r * q := by
      have hr1 : r - 1 + 1 = r := by omega
      calc (r - 1) * q + q = (r - 1 + 1) * q := by ring
        _ = r * q := by rw [hr1]
    have : r * (q - 1) + r = r * q := by
      have hq1 : q - 1 + 1 = q := by omega
      calc r * (q - 1) + r = r * (q - 1 + 1) := by ring
        _ = r * q := by rw [hq1]
    omega
  have hlt : (q - 1) * powSum q e < q * q ^ e := by
    rw [pow_succ'] at h1
    omega
  have h3 : r * ((q - 1) * powSum q e) < r * (q * q ^ e) :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have h4 : ((r - 1) * q) * powSum q e ≤ (r * (q - 1)) * powSum q e :=
    Nat.mul_le_mul_right _ h2
  have h5 : ((r - 1) * powSum q e) * q < (r * q ^ e) * q := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma checkPowersLast_sound {p B S fuel : ℕ} (hp : 1 ≤ p) :
    ∀ {e : ℕ},
      checkPowersLast p B S (p ^ e) (powSum p e) fuel = true →
      ∀ k : ℕ,
        ¬ (M_LO ≤ B * p ^ (e + k) ∧ B * p ^ (e + k) ≤ M_HI ∧
            3 * S * powSum p (e + k) = 4 * (B * p ^ (e + k) + 1)) := by
  induction fuel with
  | zero =>
    intro e h
    simp [checkPowersLast] at h
  | succ fuel ih =>
    intro e h k ⟨hlo, hhi, heq⟩
    unfold checkPowersLast at h
    dsimp only at h
    by_cases hgt : M_HI < B * p ^ e
    · have hpow : p ^ e ≤ p ^ (e + k) := Nat.pow_le_pow_right hp (Nat.le_add_right e k)
      have := Nat.mul_le_mul_left B hpow
      omega
    · by_cases hhit : M_LO ≤ B * p ^ e ∧ 3 * S * powSum p e = 4 * (B * p ^ e + 1)
      · simp [hgt, hhit.1, hhit.2] at h
      · have hcond : (decide (M_LO ≤ B * p ^ e) && (3 * S * powSum p e == 4 * (B * p ^ e + 1))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
          by_cases h1 : M_LO ≤ B * p ^ e
          · exact Or.inr (fun h2 => hhit ⟨h1, h2⟩)
          · exact Or.inl h1
        rw [if_neg hgt, if_neg (by simp [hcond])] at h
        cases k with
        | zero =>
          simp only [Nat.add_zero] at hlo hhi heq
          exact hhit ⟨hlo, heq⟩
        | succ k' =>
          have hstep : p ^ e * p = p ^ (e + 1) := (pow_succ p e).symm
          rw [hstep, ← powSum_succ] at h
          have hek : e + (k' + 1) = (e + 1) + k' := by omega
          rw [hek] at hlo hhi heq
          exact ih h k' ⟨hlo, hhi, heq⟩

private lemma last_prime_bound {B S p e : ℕ} (hp : 2 ≤ p)
    (hSB : 3 * S < 4 * B) (heq : 3 * S * powSum p e = 4 * (B * p ^ e + 1)) :
    (4 * B - 3 * S) * p < 4 * B := by
  have h1 : (p - 1) * powSum p e < p * p ^ e := by
    have h := powSum_mul_sub_one p e (by omega)
    rw [pow_succ'] at h
    omega
  have h2 : 4 * (B * p ^ e) * (p - 1) < 3 * S * (p * p ^ e) := by
    have hlt1 : 4 * (B * p ^ e) * (p - 1) < (4 * (B * p ^ e + 1)) * (p - 1) := by
      have : 0 < p - 1 := by omega
      nlinarith
    have hlt2 : 3 * S * ((p - 1) * powSum p e) ≤ 3 * S * (p * p ^ e) :=
      Nat.mul_le_mul_left _ h1.le
    have hmul : (4 * (B * p ^ e + 1)) * (p - 1) = 3 * S * ((p - 1) * powSum p e) := by
      rw [← heq]; ring
    omega
  have h3 : (4 * B * (p - 1)) * p ^ e < (3 * S * p) * p ^ e := by
    calc (4 * B * (p - 1)) * p ^ e = 4 * (B * p ^ e) * (p - 1) := by ring
      _ < 3 * S * (p * p ^ e) := h2
      _ = (3 * S * p) * p ^ e := by ring
  have h4 : 4 * B * (p - 1) < 3 * S * p := Nat.lt_of_mul_lt_mul_right h3
  have h5 : (4 * B - 3 * S) * p + 3 * S * p = 4 * B * p := by
    rw [← add_mul, Nat.sub_add_cancel hSB.le]
  have h6 : 4 * B * (p - 1) + 4 * B = 4 * B * p := by
    have hp1 : p - 1 + 1 = p := by omega
    calc 4 * B * (p - 1) + 4 * B = 4 * B * (p - 1 + 1) := by ring
      _ = 4 * B * p := by rw [hp1]
  omega

private lemma checkHighPow_sound {B S D fuel : ℕ} (hD : D = 4 * B - 3 * S) (hSB : 3 * S < 4 * B) :
    ∀ {p0 : ℕ},
      p0 % 2 = 1 →
      checkHighPow p0 B S D fuel = true →
      ∀ p e : ℕ, p0 ≤ p → p.Prime → p ≠ 2 → p ≠ 3 → 2 ≤ e →
        ¬ (M_LO ≤ B * p ^ e ∧ B * p ^ e ≤ M_HI ∧
            3 * S * powSum p e = 4 * (B * p ^ e + 1)) := by
  induction fuel with
  | zero =>
    intro p0 _ h
    simp [checkHighPow] at h
  | succ fuel ih =>
    intro p0 hodd h p e hge hp hne2 hne3 he ⟨hlo, hhi, heq⟩
    have hDp : D * p < 4 * B := by
      rw [hD]
      exact last_prime_bound hp.two_le hSB heq
    have hpp : B * (p * p) ≤ M_HI := by
      have hsq : p * p ≤ p ^ e := by
        rw [← pow_two]
        exact Nat.pow_le_pow_right hp.pos he
      exact (Nat.mul_le_mul_left B hsq).trans hhi
    unfold checkHighPow at h
    have hnotstop : ¬ (M_HI < B * (p0 * p0) ∨ 4 * B ≤ D * p0) := by
      rintro (h1 | h2)
      · have : B * (p0 * p0) ≤ B * (p * p) :=
          Nat.mul_le_mul_left B (Nat.mul_le_mul hge hge)
        omega
      · have : D * p0 ≤ D * p := Nat.mul_le_mul_left D hge
        omega
    have hcond : (decide (M_HI < B * (p0 * p0)) || decide (4 * B ≤ D * p0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun h1 => hnotstop (Or.inl h1), fun h2 => hnotstop (Or.inr h2)⟩
    rw [if_neg (by simp [hcond])] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    by_cases hpeq : p = p0
    · subst hpeq
      have hmod3 : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 h3p with h1 | h3
        · omega
        · exact hne3 h3.symm
      have hok : checkPowersLast p B S (p * p) (1 + p + p * p) 16 = true := by
        have h1 := h.1
        rw [if_neg (by simp [hmod3])] at h1
        exact h1
      have hp2 : p * p = p ^ 2 := (pow_two p).symm
      have hs2 : 1 + p + p * p = powSum p 2 := (powSum_two p).symm
      rw [hs2, hp2] at hok
      have he2 : e = 2 + (e - 2) := by omega
      rw [he2] at hlo hhi heq
      exact checkPowersLast_sound hp.pos hok (e - 2) ⟨hlo, hhi, heq⟩
    · have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd'
        · exact absurd rfl hne2
        · exact hodd'
      exact ih (by omega) h.2 p e (by omega) hp hne2 hne3 he ⟨hlo, hhi, heq⟩

private lemma checkLast_sound {pMin B S : ℕ}
    (hodd : pMin % 2 = 1) (hB : 1 < B) (hSB : 3 * S ≤ 4 * B)
    (hchk : checkLast pMin B S = true) :
    ∀ p e : ℕ, pMin ≤ p → p.Prime → p ≠ 2 → p ≠ 3 → 1 ≤ e →
      ¬ (M_LO ≤ B * p ^ e ∧ B * p ^ e ≤ M_HI ∧
          3 * S * powSum p e = 4 * (B * p ^ e + 1)) := by
  intro p e hge hp hne2 hne3 he ⟨hlo, hhi, heq⟩
  have hSBlt : 3 * S < 4 * B := by
    by_contra! hge'
    have hEq : 3 * S = 4 * B := le_antisymm hSB hge'
    have hps : p ^ e + 1 ≤ powSum p e := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [powSum_succ]
      have := powSum_pos p e'
      omega
    have hmul : 4 * B * (p ^ e + 1) ≤ 3 * S * powSum p e := by
      rw [hEq]
      exact Nat.mul_le_mul_left (4 * B) hps
    nlinarith
  have hDp : (4 * B - 3 * S) * p < 4 * B := last_prime_bound hp.two_le hSBlt heq
  have hDpMin : (4 * B - 3 * S) * pMin < 4 * B :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hge) hDp
  have hDpos : 0 < 4 * B - 3 * S := by omega
  unfold checkLast at hchk
  dsimp only at hchk
  have hcond : ((4 * B - 3 * S == 0) || decide (4 * B ≤ (4 * B - 3 * S) * pMin)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨hDpos.ne', not_le_of_gt hDpMin⟩
  rw [hcond] at hchk
  rw [if_neg (by decide)] at hchk
  rw [Bool.and_eq_true] at hchk
  by_cases he1 : e = 1
  · subst he1
    rw [pow_one] at hlo hhi heq
    rw [powSum_one] at heq
    set D := 4 * B - 3 * S
    have hDmul : D * p = 3 * S - 4 := by
      have h1 : D * p + 3 * S * p = 4 * B * p := by
        rw [← add_mul, Nat.sub_add_cancel hSBlt.le]
      have h2 : 3 * S * (1 + p) = 3 * S + 3 * S * p := by ring
      have h3 : 4 * (B * p + 1) = 4 * B * p + 4 := by ring
      omega
    have hmod : (3 * S - 4) % D = 0 := by
      rw [← hDmul, Nat.mul_mod_right]
    have hdiv : (3 * S - 4) / D = p := by
      rw [← hDmul, Nat.mul_div_right p hDpos]
    have hok1 := hchk.1
    simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv, Bool.or_eq_true, decide_eq_true_eq] at hok1
    omega
  · exact checkHighPow_sound rfl hSBlt hodd hchk.2 p e hge hp hne2 hne3 (by omega) ⟨hlo, hhi, heq⟩

private def prodVal (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => x.1 ^ x.2).prod

private def sigVal (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => powSum x.1 x.2).prod

private lemma prodVal_cons (x : ℕ × ℕ) (fs : List (ℕ × ℕ)) :
    prodVal (x :: fs) = x.1 ^ x.2 * prodVal fs := by
  simp [prodVal]

private lemma sigVal_cons (x : ℕ × ℕ) (fs : List (ℕ × ℕ)) :
    sigVal (x :: fs) = powSum x.1 x.2 * sigVal fs := by
  simp [sigVal]

private lemma prodVal_pos {fs : List (ℕ × ℕ)} (h : ∀ x ∈ fs, 1 ≤ x.1) : 0 < prodVal fs := by
  induction fs with
  | nil => simp [prodVal]
  | cons x tl ih =>
    rw [prodVal_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)) _) (ih fun y hy => h y (by simp [hy]))

private lemma minProdAcc_eq :
    ∀ (k : ℕ) (ps : List ℕ) (acc : ℕ),
      k ≤ ps.length → minProdAcc k ps acc = acc * (ps.take k).prod
  | 0, _, acc, _ => by simp [minProdAcc]
  | k + 1, [], acc, h => by simp at h
  | k + 1, p :: rest, acc, h => by
    simp only [minProdAcc, List.take_succ_cons, List.prod_cons]
    rw [minProdAcc_eq k rest (acc * p) (by simpa using h)]
    ring

private lemma minProdAcc_zero_of_lt :
    ∀ (k : ℕ) (ps : List ℕ) (acc : ℕ),
      ps.length < k → minProdAcc k ps acc = 0
  | 0, _, _, h => by omega
  | _ + 1, [], _, _ => rfl
  | k + 1, _ :: rest, acc, h => minProdAcc_zero_of_lt k rest _ (by simpa using h)

private lemma ceilCheck_eq :
    ∀ (k : ℕ) (ps : List ℕ) (lhs rhs : ℕ),
      ceilCheck k ps lhs rhs = true →
      k ≤ ps.length ∧ lhs * (ps.take k).prod ≤ rhs * ((ps.take k).map (· - 1)).prod
  | 0, _, lhs, rhs, h => by
    simp only [ceilCheck, decide_eq_true_eq] at h
    exact ⟨Nat.zero_le _, by simpa using h⟩
  | _ + 1, [], _, _, h => by simp [ceilCheck] at h
  | k + 1, p :: rest, lhs, rhs, h => by
    unfold ceilCheck at h
    obtain ⟨hlen, hle⟩ := ceilCheck_eq k rest (lhs * p) (rhs * (p - 1)) h
    refine ⟨by simpa using Nat.succ_le_succ hlen, ?_⟩
    simp only [List.take_succ_cons, List.prod_cons, List.map_cons]
    calc lhs * (p * (rest.take k).prod) = lhs * p * (rest.take k).prod := by ring
      _ ≤ rhs * (p - 1) * ((rest.take k).map (· - 1)).prod := hle
      _ = rhs * ((p - 1) * ((rest.take k).map (· - 1)).prod) := by ring

private lemma prod_le_prodVal {rs : List ℕ} {fs : List (ℕ × ℕ)}
    (h : List.Forall₂ (· ≤ ·) rs (fs.map Prod.fst))
    (he : ∀ x ∈ fs, 1 ≤ x.2) :
    rs.prod ≤ prodVal fs := by
  induction rs generalizing fs with
  | nil =>
    cases fs with
    | nil => simp [prodVal]
    | cons _ _ => simp at h
  | cons r rs' ih =>
    cases fs with
    | nil => simp at h
    | cons x fs' =>
      simp only [List.map_cons, List.forall₂_cons] at h
      simp only [List.prod_cons, prodVal_cons]
      have hx1 : r ≤ x.1 ^ x.2 :=
        h.1.trans (Nat.le_self_pow (by have := he x (by simp); omega) x.1)
      exact Nat.mul_le_mul hx1 (ih h.2 fun y hy => he y (by simp [hy]))

private lemma ceiling_prod_lt {rs : List ℕ} {fs : List (ℕ × ℕ)}
    (hne : rs ≠ [])
    (hr : ∀ r ∈ rs, 2 ≤ r)
    (h : List.Forall₂ (· ≤ ·) rs (fs.map Prod.fst)) :
    (rs.map (· - 1)).prod * sigVal fs < rs.prod * prodVal fs := by
  induction rs generalizing fs with
  | nil => exact absurd rfl hne
  | cons r rs' ih =>
    cases fs with
    | nil => simp at h
    | cons x fs' =>
      simp only [List.map_cons, List.forall₂_cons] at h
      simp only [List.map_cons, List.prod_cons, sigVal_cons, prodVal_cons]
      have hr2 : 2 ≤ r := hr r (by simp)
      have hstep : (r - 1) * powSum x.1 x.2 < r * x.1 ^ x.2 := powSum_ceiling hr2 h.1
      cases rs' with
      | nil =>
        cases fs' with
        | nil => simpa [sigVal, prodVal] using hstep
        | cons _ _ => simp at h
      | cons r' rs'' =>
        have hih := ih (by simp) (fun y hy => hr y (by simp [hy])) h.2
        calc ((r - 1) * ((r' :: rs'').map (· - 1)).prod) * (powSum x.1 x.2 * sigVal fs')
            = ((r - 1) * powSum x.1 x.2) * (((r' :: rs'').map (· - 1)).prod * sigVal fs') := by ring
          _ < (r * x.1 ^ x.2) * ((r' :: rs'').prod * prodVal fs') :=
            Nat.mul_lt_mul_of_lt_of_lt hstep hih
          _ = (r * (r' :: rs'').prod) * (x.1 ^ x.2 * prodVal fs') := by ring

private def ValidTail (B S : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  fs.Pairwise (fun x y => x.1 < y.1) ∧
  (∀ x ∈ fs, x.1.Prime ∧ x.1 ≠ 2 ∧ x.1 ≠ 3 ∧ 1 ≤ x.2) ∧
  M_LO ≤ B * prodVal fs ∧
  B * prodVal fs ≤ M_HI ∧
  3 * (S * sigVal fs) = 4 * (B * prodVal fs + 1) ∧
  (∀ pref suf, fs = pref ++ suf → pref ≠ [] → suf ≠ [] →
    3 * (S * sigVal pref) ≤ 4 * (B * prodVal pref))

private lemma canPrune_sound {rem B S : ℕ} {ps : List ℕ} {fs : List (ℕ × ℕ)}
    (hrem : 1 ≤ rem) (hS : 1 ≤ S)
    (hcomp : primesComplete ps = true)
    (hge2 : ∀ r ∈ ps, 2 ≤ r)
    (hpr : canPrune rem ps B S = true)
    (hlen : fs.length = rem)
    (hhead : ∀ a ∈ ps.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b)
    (hv : ValidTail B S fs) : False := by
  obtain ⟨hpw, hfac, _, hhi, heq, _⟩ := hv
  have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hpw
  have hprim : ∀ q ∈ fs.map Prod.fst, q.Prime := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact (hfac x hx).1
  unfold canPrune at hpr
  dsimp only at hpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpr
  rcases hpr with ⟨hmp0, hmpHi⟩ | hceil
  · have hpslen : rem ≤ ps.length := by
      by_contra! hlt
      exact hmp0 (minProdAcc_zero_of_lt rem ps B hlt)
    rw [minProdAcc_eq rem ps B hpslen] at hmpHi
    have hfa := tail_bound_of_complete hcomp hpw' hprim hhead (by simp [hlen, hpslen])
    rw [List.length_map, hlen] at hfa
    have hprod := prod_le_prodVal hfa (fun x hx => (hfac x hx).2.2.2)
    have := Nat.mul_le_mul_left B hprod
    omega
  · obtain ⟨hpslen, hcle⟩ := ceilCheck_eq rem ps (3 * S) (4 * B) hceil
    have hfa := tail_bound_of_complete hcomp hpw' hprim hhead (by simp [hlen, hpslen])
    rw [List.length_map, hlen] at hfa
    have hrs_ne : ps.take rem ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp [Nat.min_eq_left hpslen] at this
      omega
    have hrs_ge2 : ∀ r ∈ ps.take rem, 2 ≤ r := fun r hr => hge2 r (List.mem_of_mem_take hr)
    have hlt := ceiling_prod_lt hrs_ne hrs_ge2 hfa
    have hmul : (3 * S) * (((ps.take rem).map (· - 1)).prod * sigVal fs) <
        (3 * S) * ((ps.take rem).prod * prodVal fs) :=
      Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have hmul2 : (3 * S * (ps.take rem).prod) * prodVal fs ≤
        (4 * B * ((ps.take rem).map (· - 1)).prod) * prodVal fs :=
      Nat.mul_le_mul_right _ hcle
    have hfin : (3 * (S * sigVal fs)) * ((ps.take rem).map (· - 1)).prod <
        (4 * (B * prodVal fs)) * ((ps.take rem).map (· - 1)).prod := by
      calc (3 * (S * sigVal fs)) * ((ps.take rem).map (· - 1)).prod
          = (3 * S) * (((ps.take rem).map (· - 1)).prod * sigVal fs) := by ring
        _ < (3 * S) * ((ps.take rem).prod * prodVal fs) := hmul
        _ = (3 * S * (ps.take rem).prod) * prodVal fs := by ring
        _ ≤ (4 * B * ((ps.take rem).map (· - 1)).prod) * prodVal fs := hmul2
        _ = (4 * (B * prodVal fs)) * ((ps.take rem).map (· - 1)).prod := by ring
    have hstrict := Nat.lt_of_mul_lt_mul_right hfin
    omega

private lemma validTail_step {B S p e : ℕ} {tail : List (ℕ × ℕ)}
    (hv : ValidTail B S ((p, e) :: tail)) :
    ValidTail (B * p ^ e) (S * powSum p e) tail := by
  obtain ⟨hpw, hfac, hlo, hhi, heq, hpref⟩ := hv
  refine ⟨(List.pairwise_cons.mp hpw).2, fun x hx => hfac x (by simp [hx]), ?_, ?_, ?_, ?_⟩
  · rw [prodVal_cons] at hlo; rwa [mul_assoc]
  · rw [prodVal_cons] at hhi; rwa [mul_assoc]
  · rw [prodVal_cons, sigVal_cons] at heq
    simpa only [mul_assoc] using heq
  · intro pref suf hts hpn hsn
    have hfull : (p, e) :: tail = ((p, e) :: pref) ++ suf := by
      rw [List.cons_append, hts]
    have hres := hpref ((p, e) :: pref) suf hfull (by simp) hsn
    rw [sigVal_cons, prodVal_cons] at hres
    simpa only [mul_assoc] using hres

private lemma checkPowersStep_extract {nextCheck : ℕ → ℕ → Bool} {p B S remMin : ℕ}
    (hp : 1 ≤ p) (hB : 1 ≤ B) :
    ∀ (fuel e0 : ℕ), 1 ≤ e0 →
      checkPowersStep nextCheck p B S remMin (p ^ e0) (powSum p e0) fuel = true →
      ∀ k : ℕ,
        B * p ^ (e0 + k) * remMin ≤ M_HI →
        3 * (S * powSum p (e0 + k)) ≤ 4 * (B * p ^ (e0 + k)) →
        nextCheck (B * p ^ (e0 + k)) (S * powSum p (e0 + k)) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [checkPowersStep] at h
  | succ fuel ihf =>
    intro e0 he0 h k hhi' hle'
    unfold checkPowersStep at h
    dsimp only at h
    by_cases h1 : M_HI < B * p ^ e0 * remMin
    · have hpow : p ^ e0 ≤ p ^ (e0 + k) :=
        Nat.pow_le_pow_right hp (Nat.le_add_right e0 k)
      have := Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left B hpow)
      omega
    · by_cases h2 : 4 * (B * p ^ e0) < 3 * (S * powSum p e0)
      · have hmono : powSum p e0 * p ^ (e0 + k) ≤ powSum p (e0 + k) * p ^ e0 := by
          rw [pow_add]
          have hsub : ∀ t : ℕ, powSum p e0 * p ^ t ≤ powSum p (e0 + t) := by
            intro t
            induction t with
            | zero => simp
            | succ k' ihk =>
              have hek : e0 + (k' + 1) = (e0 + k') + 1 := by omega
              rw [hek, pow_succ, ← mul_assoc, powSum_succ]
              have hrec : ∀ m, powSum p m * p + 1 = powSum p (m + 1) := by
                intro m
                induction m with
                | zero => simp [powSum_zero, powSum_one]; ring
                | succ m ihm =>
                  rw [powSum_succ, add_mul, powSum_succ, ← pow_succ]
                  omega
              have hmul := hrec (e0 + k')
              rw [powSum_succ] at hmul
              exact (Nat.mul_le_mul_right p ihk).trans (by omega)
          calc powSum p e0 * (p ^ e0 * p ^ k) = (powSum p e0 * p ^ k) * p ^ e0 := by ring
            _ ≤ powSum p (e0 + k) * p ^ e0 := Nat.mul_le_mul_right _ (hsub k)
        have hpos : 0 < B * p ^ (e0 + k) := Nat.mul_pos hB (pow_pos hp _)
        have h1' : 4 * (B * p ^ e0) * (B * p ^ (e0 + k)) <
            3 * (S * powSum p e0) * (B * p ^ (e0 + k)) :=
          Nat.mul_lt_mul_of_pos_right h2 hpos
        have h2' : 3 * (S * powSum p e0) * (B * p ^ (e0 + k)) ≤
            3 * (S * powSum p (e0 + k)) * (B * p ^ e0) := by
          have := Nat.mul_le_mul_left (3 * S * B) hmono
          nlinarith
        have h3' : 3 * (S * powSum p (e0 + k)) * (B * p ^ e0) ≤
            4 * (B * p ^ (e0 + k)) * (B * p ^ e0) :=
          Nat.mul_le_mul_right _ hle'
        nlinarith
      · rw [if_neg h1, if_neg h2, Bool.and_eq_true] at h
        cases k with
        | zero => simpa using h.1
        | succ k' =>
          have hpow1 : p ^ e0 * p = p ^ (e0 + 1) := (pow_succ p e0).symm
          rw [hpow1, ← powSum_succ] at h
          have hek : e0 + (k' + 1) = (e0 + 1) + k' := by omega
          rw [hek] at hhi' hle' ⊢
          exact ihf (e0 + 1) (by omega) h.2 k' hhi' hle'

private lemma checkSearch_sound :
    ∀ (rem : ℕ) (ps : List ℕ) (B S : ℕ) (fs : List (ℕ × ℕ)),
      1 ≤ rem →
      1 ≤ B →
      1 ≤ S →
      (rem = 1 → 1 < B ∧ 3 * S ≤ 4 * B) →
      primesComplete ps = true →
      (∀ r ∈ ps, 2 ≤ r ∧ r % 2 = 1) →
      checkSearch rem ps B S = true →
      fs.length = rem →
      (∀ a ∈ ps.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b) →
      ValidTail B S fs → False
  | 0, _, _, _, _, hrem, _, _, _, _, _, _, _, _, _ => by omega
  | 1, [], _, _, _, _, _, _, _, _, _, hchk, _, _, _ => by simp [checkSearch] at hchk
  | 1, pMin :: _, B, S, fs, _, _, _, hB1, _, hps, hchk, hlen, hhead, hv => by
    cases fs with
    | nil => simp at hlen
    | cons x tl =>
      cases tl with
      | cons _ _ => simp at hlen
      | nil =>
        obtain ⟨_, hfac, hlo, hhi, heq, _⟩ := hv
        have hx := hfac x (by simp)
        have hge : pMin ≤ x.1 := hhead pMin rfl x.1 rfl
        have h1B : 1 < B ∧ 3 * S ≤ 4 * B := hB1 rfl
        simp only [prodVal, sigVal, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one] at hlo hhi heq
        rw [← mul_assoc] at heq
        exact checkLast_sound (hps pMin (by simp)).2 h1B.1 h1B.2 hchk x.1 x.2 hge
          hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 ⟨hlo, hhi, heq⟩
  | rem + 2, ps, B, S, fs, _, hB, hS, _, hcomp, hps, hchk, hlen, hhead, hv => by
    unfold checkSearch at hchk
    induction ps with
    | nil => simp [checkList] at hchk
    | cons p rest ih =>
      unfold checkList at hchk
      by_cases hpr : canPrune (rem + 2) (p :: rest) B S = true
      · exact canPrune_sound (by omega) hS hcomp (fun r hr => (hps r hr).1) hpr hlen hhead hv
      · rw [if_neg hpr] at hchk
        dsimp only at hchk
        have hrm_ne : minProdAcc (rem + 1) rest 1 ≠ 0 := by
          intro h0
          simp [h0] at hchk
        rw [if_neg (by simp [hrm_ne]), Bool.and_eq_true] at hchk
        cases fs with
        | nil => simp at hlen
        | cons x tail =>
          have htail_len : tail.length = rem + 1 := by simpa using hlen
          have htail_ne : tail ≠ [] := by
            intro h0; simp [h0] at htail_len
          have hx_ge : p ≤ x.1 := hhead p rfl x.1 rfl
          by_cases hx_eq : x.1 = p
          · have hp_ge2 : 2 ≤ p := (hps p (by simp)).1
            have hrest_len : rem + 1 ≤ rest.length := by
              by_contra! hlt
              exact hrm_ne (minProdAcc_zero_of_lt (rem + 1) rest 1 hlt)
            have hrest_ne : rest ≠ [] := by
              intro h0; simp [h0] at hrest_len
            obtain ⟨p', rest', rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
            have htail_head : ∀ a ∈ (p' :: rest').head?, ∀ b ∈ (tail.map Prod.fst).head?, a ≤ b := by
              intro a ha b hb
              cases tail with
              | nil => exact absurd rfl htail_ne
              | cons y tail' =>
                simp only [List.head?_cons, List.map_cons, Option.mem_def, Option.some.injEq] at ha hb
                subst ha; subst hb
                have hlt : x.1 < y.1 := (List.pairwise_cons.mp hv.1).1 y (by simp)
                rw [hx_eq] at hlt
                exact next_prime_ge hcomp (hv.2.1 y (by simp)).1 hlt
            have hfa_tail : List.Forall₂ (· ≤ ·) ((p' :: rest').take (rem + 1)) (tail.map Prod.fst) := by
              have hpw' : (tail.map Prod.fst).Pairwise (· < ·) := by
                rw [List.pairwise_map]
                exact (List.pairwise_cons.mp hv.1).2
              have hpr' : ∀ q ∈ tail.map Prod.fst, q.Prime := by
                intro q hq
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
                exact (hv.2.1 y (by simp [hy])).1
              have h := tail_bound_of_complete (primesComplete_tail hcomp) hpw' hpr' htail_head
                (by simp only [List.length_map, htail_len]; exact hrest_len)
              simpa [htail_len] using h
            have hremMin_le : minProdAcc (rem + 1) (p' :: rest') 1 ≤ prodVal tail := by
              rw [minProdAcc_eq (rem + 1) (p' :: rest') 1 hrest_len, one_mul]
              exact prod_le_prodVal hfa_tail (fun y hy => (hv.2.1 y (by simp [hy])).2.2.2)
            have hxe : 1 ≤ x.2 := (hv.2.1 x (by simp)).2.2.2
            have hBpe_hi : B * p ^ (1 + (x.2 - 1)) * minProdAcc (rem + 1) (p' :: rest') 1 ≤ M_HI := by
              have h1e : 1 + (x.2 - 1) = x.2 := by omega
              rw [h1e, ← hx_eq]
              have h1 : B * x.1 ^ x.2 * minProdAcc (rem + 1) (p' :: rest') 1 ≤
                  B * x.1 ^ x.2 * prodVal tail :=
                Nat.mul_le_mul_left _ hremMin_le
              have h2 : B * x.1 ^ x.2 * prodVal tail = B * prodVal (x :: tail) := by
                rw [prodVal_cons]; ring
              exact (h1.trans_eq h2).trans hv.2.2.2.1
            have hBpe_le : 3 * (S * powSum p (1 + (x.2 - 1))) ≤ 4 * (B * p ^ (1 + (x.2 - 1))) := by
              have h1e : 1 + (x.2 - 1) = x.2 := by omega
              rw [h1e, ← hx_eq]
              have hpref := hv.2.2.2.2.2 [x] tail rfl (by simp) htail_ne
              simpa [sigVal, prodVal] using hpref
            have hcp : checkPowersStep (checkSearch (rem + 1) (p' :: rest')) p B S
                (minProdAcc (rem + 1) (p' :: rest') 1) (p ^ 1) (powSum p 1) 16 = true := by
              have hsub : rem + 2 - 1 = rem + 1 := by omega
              have h1 := hchk.1
              rw [hsub] at h1
              simpa only [pow_one, powSum_one] using h1
            have hnxt := checkPowersStep_extract (by omega) hB 16 1 (by omega) hcp (x.2 - 1) hBpe_hi hBpe_le
            have h1e : 1 + (x.2 - 1) = x.2 := by omega
            rw [h1e] at hnxt hBpe_le
            have hv' : ValidTail (B * p ^ x.2) (S * powSum p x.2) tail := by
              have hxeq : x = (p, x.2) := Prod.ext hx_eq rfl
              rw [hxeq] at hv
              exact validTail_step hv
            have hB' : 1 < B * p ^ x.2 := by
              have : 2 ≤ p ^ x.2 := le_trans hp_ge2 (Nat.le_self_pow (by omega) p)
              nlinarith
            have hS' : 1 ≤ S * powSum p x.2 := Nat.mul_pos hS (powSum_pos p x.2)
            exact checkSearch_sound (rem + 1) (p' :: rest') (B * p ^ x.2) (S * powSum p x.2) tail
              (by omega) (by omega) hS' (fun _ => ⟨hB', hBpe_le⟩)
              (primesComplete_tail hcomp) (fun r hr => hps r (by simp [hr]))
              hnxt htail_len htail_head hv'
          · have hlt : p < x.1 := lt_of_le_of_ne hx_ge (Ne.symm hx_eq)
            cases rest with
            | nil => simp [checkList] at hchk
            | cons p' rest' =>
              have hp'le : p' ≤ x.1 := next_prime_ge hcomp (hv.2.1 x (by simp)).1 hlt
              exact ih (primesComplete_tail hcomp) (fun r hr => hps r (by simp [hr]))
                (fun a ha b hb => by
                  simp only [List.head?_cons, List.map_cons, Option.mem_def, Option.some.injEq] at ha hb
                  subst ha; subst hb; exact hp'le) hchk.2

/- Part 3: Reduction from primitive abundance at 22 ≤ factorization 3 -/

private lemma sort_pairwise_lt (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort s)

private lemma sigma_three_power (k : ℕ) :
    2 * sigma 1 (3 ^ k) + 1 = 3 ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  induction k with
  | zero => norm_num
  | succ k ih =>
    change 2 * (∑ i ∈ range (k + 1 + 1), (3 : ℕ) ^ i) + 1 = 3 ^ (k + 1 + 1)
    rw [Finset.sum_range_succ, pow_succ (3 : ℕ) (k + 1)]
    omega

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private lemma even_powSum_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ powSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by omega, powSum_one]
    obtain ⟨t, rfl⟩ := hp
    exact ⟨t + 1, by ring⟩
  | succ k ih =>
    set t := 2 * k + 1
    have heq : 2 * (k + 1) + 1 = t + 1 + 1 := by omega
    rw [heq, powSum_succ, powSum_succ]
    obtain ⟨m, hm⟩ := ih
    obtain ⟨a, ha⟩ := (hp.pow : Odd (p ^ (t + 1)))
    obtain ⟨b, hb⟩ := (hp.pow : Odd (p ^ (t + 1 + 1)))
    refine ⟨m + a + b + 1, ?_⟩
    omega

private lemma prodVal_of_primeFactors {m : ℕ} (hm : m ≠ 0) :
    prodVal ((m.primeFactors.sort (· ≤ ·)).map fun p => (p, m.factorization p)) = m := by
  unfold prodVal
  rw [List.map_map]
  have hnodup : (m.primeFactors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  rw [← List.prod_toFinset _ hnodup, Finset.sort_toFinset]
  exact (Nat.prod_primeFactors_pow_factorization hm).symm

private lemma sigVal_of_primeFactors {m : ℕ} (hm : m ≠ 0) :
    sigVal ((m.primeFactors.sort (· ≤ ·)).map fun p => (p, m.factorization p)) = sigma 1 m := by
  unfold sigVal
  rw [List.map_map]
  have hnodup : (m.primeFactors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  rw [← List.prod_toFinset _ hnodup, Finset.sort_toFinset]
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
  apply Finset.prod_congr rfl
  intro p _
  simp [powSum]

private lemma prod_ge_min_six {l : List ℕ} (hl : l.length = 6)
    (hpw : l.Pairwise (· < ·)) (hpr : ∀ p ∈ l, p.Prime ∧ 5 ≤ p) :
    1616615 ≤ l.prod ∧ ∀ a ∈ l, 85085 * a ≤ l.prod := by
  rcases l with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  have hlt12 : p1 < p2 := (List.pairwise_cons.mp hpw).1 p2 (by simp)
  have hlt23 : p2 < p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 p3 (by simp)
  have hlt34 : p3 < p4 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 p4 (by simp)
  have hlt45 : p4 < p5 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hpw).2).2).2).1 p5 (by simp)
  have hlt56 : p5 < p6 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).2).1 p6 (by simp)
  have hp1 : 5 ≤ p1 := (hpr p1 (by simp)).2
  have hp2 : 7 ≤ p2 := by
    have hprime := (hpr p2 (by simp)).1
    by_contra! h; interval_cases p2 <;> first | omega | norm_num at hprime
  have hp3 : 11 ≤ p3 := by
    have hprime := (hpr p3 (by simp)).1
    by_contra! h; interval_cases p3 <;> first | omega | norm_num at hprime
  have hp4 : 13 ≤ p4 := by
    have hprime := (hpr p4 (by simp)).1
    by_contra! h; interval_cases p4 <;> first | omega | norm_num at hprime
  have hp5 : 17 ≤ p5 := by
    have hprime := (hpr p5 (by simp)).1
    by_contra! h; interval_cases p5 <;> first | omega | norm_num at hprime
  have hp6 : 19 ≤ p6 := by
    have hprime := (hpr p6 (by simp)).1
    by_contra! h; interval_cases p6 <;> first | omega | norm_num at hprime
  have hprod : [p1, p2, p3, p4, p5, p6].prod = p1 * p2 * p3 * p4 * p5 * p6 := by
    simp [mul_assoc]
  rw [hprod]
  have h5 : 85085 ≤ p1 * p2 * p3 * p4 * p5 := by
    have h12 : 35 ≤ p1 * p2 := Nat.mul_le_mul hp1 hp2
    have h123 : 385 ≤ p1 * p2 * p3 := Nat.mul_le_mul h12 hp3
    have h1234 : 5005 ≤ p1 * p2 * p3 * p4 := Nat.mul_le_mul h123 hp4
    exact Nat.mul_le_mul h1234 hp5
  constructor
  · exact Nat.mul_le_mul h5 hp6
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha | ha | ha | ha | ha
    · rw [ha]
      have hle : p1 * p2 * p3 * p4 * p5 ≤ p2 * p3 * p4 * p5 * p6 := by
        calc p1 * p2 * p3 * p4 * p5 = (p2 * p3 * p4 * p5) * p1 := by ring
          _ ≤ (p2 * p3 * p4 * p5) * p6 := Nat.mul_le_mul_left _ (by omega)
          _ = p2 * p3 * p4 * p5 * p6 := by ring
      calc 85085 * p1 ≤ (p2 * p3 * p4 * p5 * p6) * p1 := Nat.mul_le_mul_right _ (h5.trans hle)
        _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
    · rw [ha]
      have hle : p1 * p2 * p3 * p4 * p5 ≤ p1 * p3 * p4 * p5 * p6 := by
        calc p1 * p2 * p3 * p4 * p5 = (p1 * p3 * p4 * p5) * p2 := by ring
          _ ≤ (p1 * p3 * p4 * p5) * p6 := Nat.mul_le_mul_left _ (by omega)
          _ = p1 * p3 * p4 * p5 * p6 := by ring
      calc 85085 * p2 ≤ (p1 * p3 * p4 * p5 * p6) * p2 := Nat.mul_le_mul_right _ (h5.trans hle)
        _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
    · rw [ha]
      have hle : p1 * p2 * p3 * p4 * p5 ≤ p1 * p2 * p4 * p5 * p6 := by
        calc p1 * p2 * p3 * p4 * p5 = (p1 * p2 * p4 * p5) * p3 := by ring
          _ ≤ (p1 * p2 * p4 * p5) * p6 := Nat.mul_le_mul_left _ (by omega)
          _ = p1 * p2 * p4 * p5 * p6 := by ring
      calc 85085 * p3 ≤ (p1 * p2 * p4 * p5 * p6) * p3 := Nat.mul_le_mul_right _ (h5.trans hle)
        _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
    · rw [ha]
      have hle : p1 * p2 * p3 * p4 * p5 ≤ p1 * p2 * p3 * p5 * p6 := by
        calc p1 * p2 * p3 * p4 * p5 = (p1 * p2 * p3 * p5) * p4 := by ring
          _ ≤ (p1 * p2 * p3 * p5) * p6 := Nat.mul_le_mul_left _ (by omega)
          _ = p1 * p2 * p3 * p5 * p6 := by ring
      calc 85085 * p4 ≤ (p1 * p2 * p3 * p5 * p6) * p4 := Nat.mul_le_mul_right _ (h5.trans hle)
        _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
    · rw [ha]
      have hle : p1 * p2 * p3 * p4 * p5 ≤ p1 * p2 * p3 * p4 * p6 := by
        calc p1 * p2 * p3 * p4 * p5 = (p1 * p2 * p3 * p4) * p5 := by ring
          _ ≤ (p1 * p2 * p3 * p4) * p6 := Nat.mul_le_mul_left _ (by omega)
          _ = p1 * p2 * p3 * p4 * p6 := by ring
      calc 85085 * p5 ≤ (p1 * p2 * p3 * p4 * p6) * p5 := Nat.mul_le_mul_right _ (h5.trans hle)
        _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
    · rw [ha]
      exact Nat.mul_le_mul_right p6 h5

private lemma four_dvd_sigma_of_six_primes {m : ℕ} (hm : m ≠ 0) (hodd : Odd m)
    (h3 : ¬ 3 ∣ m) (hcard : m.primeFactors.card = 6) (hhi : m ≤ M_HI) :
    4 ∣ sigma 1 m := by
  set ps := m.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 6 := by
    simpa [ps, Finset.length_sort] using hcard
  have hps_pw : ps.Pairwise (· < ·) := sort_pairwise_lt m.primeFactors
  have hps_pr : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hmem : p ∈ m.primeFactors := (Finset.mem_sort _).mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
    have hne3 : p ≠ 3 := by
      rintro rfl; exact h3 hdvd
    have h5 : 5 ≤ p := by
      by_contra! hlt
      interval_cases p <;> norm_num at hprime <;> omega
    exact ⟨hprime, h5⟩
  set oddExp := m.primeFactors.filter fun p => Odd (m.factorization p)
  have htwo : 2 ≤ oddExp.card := by
    by_contra! hlt
    obtain ⟨hmin6, hmin5⟩ := prod_ge_min_six hps_len hps_pw hps_pr
    have hrad : ps.prod = ∏ p ∈ m.primeFactors, p := by
      dsimp only [ps]
      rw [← List.map_id (m.primeFactors.sort (· ≤ ·)),
        ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      rfl
    have hfac_eq : m = (∏ p ∈ m.primeFactors, p) *
        (∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1)) := by
      rw [← Finset.prod_mul_distrib]
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm]
      apply Finset.prod_congr rfl
      intro p hp
      have hpos : 1 ≤ m.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm
          (Nat.dvd_of_mem_primeFactors hp)
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    have hextra : 85085 ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) := by
      by_cases h0 : oddExp.card = 0
      · have hle : ∏ p ∈ m.primeFactors, p ≤
            ∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) := by
          apply Finset.prod_le_prod'
          intro p hp
          have hpos : 1 ≤ m.factorization p :=
            (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm
              (Nat.dvd_of_mem_primeFactors hp)
          have hnotodd : ¬ Odd (m.factorization p) := by
            intro ho
            have : p ∈ oddExp := Finset.mem_filter.mpr ⟨hp, ho⟩
            have := Finset.card_pos.mpr ⟨p, this⟩
            omega
          have h2 : 2 ≤ m.factorization p := by
            obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnotodd
            omega
          exact Nat.le_self_pow (by omega) p
        rw [← hrad] at hle
        omega
      · have h1 : oddExp.card = 1 := by omega
        obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp h1
        have hqmem : q ∈ m.primeFactors := by
          have : q ∈ oddExp := by rw [hqeq]; simp
          exact (Finset.mem_filter.mp this).1
        have hqps : q ∈ ps := (Finset.mem_sort _).mpr hqmem
        have hle : ∏ p ∈ m.primeFactors.erase q, p ≤
            ∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) := by
          calc ∏ p ∈ m.primeFactors.erase q, p
              ≤ ∏ p ∈ m.primeFactors.erase q, p ^ (m.factorization p - 1) := by
                apply Finset.prod_le_prod'
                intro p hp
                have hpm : p ∈ m.primeFactors := Finset.mem_of_mem_erase hp
                have hpne : p ≠ q := Finset.ne_of_mem_erase hp
                have hpos : 1 ≤ m.factorization p :=
                  (Nat.prime_of_mem_primeFactors hpm).factorization_pos_of_dvd hm
                    (Nat.dvd_of_mem_primeFactors hpm)
                have hnotodd : ¬ Odd (m.factorization p) := by
                  intro ho
                  have : p ∈ oddExp := Finset.mem_filter.mpr ⟨hpm, ho⟩
                  rw [hqeq, Finset.mem_singleton] at this
                  exact hpne this
                have h2 : 2 ≤ m.factorization p := by
                  obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnotodd
                  omega
                exact Nat.le_self_pow (by omega) p
            _ ≤ (∏ p ∈ m.primeFactors.erase q, p ^ (m.factorization p - 1)) *
                  q ^ (m.factorization q - 1) :=
                Nat.le_mul_of_pos_right _ (pow_pos (Nat.prime_of_mem_primeFactors hqmem).pos _)
            _ = ∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) := by
                rw [mul_comm]
                exact Finset.mul_prod_erase m.primeFactors
                  (fun p => p ^ (m.factorization p - 1)) hqmem
        have hmulq : (∏ p ∈ m.primeFactors.erase q, p) * q = ps.prod := by
          rw [hrad, mul_comm]
          exact Finset.mul_prod_erase m.primeFactors (fun p => p) hqmem
        have hq5 := hmin5 q hqps
        have hqpos : 0 < q := (Nat.prime_of_mem_primeFactors hqmem).pos
        have h85 : 85085 ≤ ∏ p ∈ m.primeFactors.erase q, p := by
          nlinarith
        exact h85.trans hle
    rw [← hrad] at hfac_eq
    have : 1616615 * 85085 ≤ m := by
      rw [hfac_eq]
      exact Nat.mul_le_mul hmin6 hextra
    unfold M_HI at hhi
    omega
  obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < oddExp.card)
  have hp1m := (Finset.mem_filter.mp hp1).1
  have hp1o := (Finset.mem_filter.mp hp1).2
  have hp2m := (Finset.mem_filter.mp hp2).1
  have hp2o := (Finset.mem_filter.mp hp2).2
  have hodd1 : Odd p1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp1m
    rcases hpr.eq_two_or_odd with rfl | ho
    · exact absurd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp1m))
        (Nat.not_even_iff_odd.mpr hodd)
    · exact Nat.odd_iff.mpr ho
  have hodd2 : Odd p2 := by
    have hpr := Nat.prime_of_mem_primeFactors hp2m
    rcases hpr.eq_two_or_odd with rfl | ho
    · exact absurd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp2m))
        (Nat.not_even_iff_odd.mpr hodd)
    · exact Nat.odd_iff.mpr ho
  have hdvd1 : 2 ∣ powSum p1 (m.factorization p1) := even_powSum_of_odd hodd1 hp1o
  have hdvd2 : 2 ∣ powSum p2 (m.factorization p2) := even_powSum_of_odd hodd2 hp2o
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
  have hpair : ({p1, p2} : Finset ℕ) ⊆ m.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hprod_dvd : (∏ p ∈ ({p1, p2} : Finset ℕ), ∑ i ∈ range (m.factorization p + 1), p ^ (i * 1)) ∣
      (∏ p ∈ m.primeFactors, ∑ i ∈ range (m.factorization p + 1), p ^ (i * 1)) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hpair
  have h4 : 4 ∣ ∏ p ∈ ({p1, p2} : Finset ℕ), ∑ i ∈ range (m.factorization p + 1), p ^ (i * 1) := by
    rw [Finset.prod_pair hne]
    simp only [mul_one]
    change 2 * 2 ∣ powSum p1 (m.factorization p1) * powSum p2 (m.factorization p2)
    exact mul_dvd_mul hdvd1 hdvd2
  exact h4.trans hprod_dvd

private lemma proper_divisor_bound {n m d : ℕ}
    (hnm : n = 3 ^ 22 * m) (hm0 : m ≠ 0) (hm_hi : m ≤ M_HI)
    (hm_odd : Odd m) (h3_ndvd_m : ¬ 3 ∣ m) (hcop : Nat.Coprime 3 m)
    (hprim : ∀ x ∈ n.properDivisors, x.Deficient)
    (hd : d ∣ m) (hlt : d < m) : 3 * sigma 1 d ≤ 4 * d := by
  have hd0 : d ≠ 0 := by
    rintro rfl; simp at hd; exact hm0 hd
  have hcop_d : Nat.Coprime 3 d := hcop.coprime_dvd_right hd
  have hq_ge5 : 5 ≤ m / d := by
    have hq1 : 1 < m / d := by
      have hdm := Nat.mul_div_cancel' hd
      by_contra! hle
      have : m ≤ d := by nlinarith
      omega
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : m / d ≠ 1)
    have hqm : q ∣ m := hqd.trans (Nat.div_dvd_of_dvd hd)
    have hqne2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hqm)
    have hqne3 : q ≠ 3 := by
      rintro rfl; exact h3_ndvd_m hqm
    have hq5 : 5 ≤ q := by
      by_contra! hqlt
      interval_cases q <;> norm_num at hqp <;> omega
    exact hq5.trans (Nat.le_of_dvd (by omega) hqd)
  have h5d : 5 * d ≤ m := by
    have := Nat.mul_le_mul_right d hq_ge5
    rwa [Nat.div_mul_cancel hd] at this
  have hd_mem : d ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnm]
    exact ⟨hd.trans (dvd_mul_left m _), by
      have : m < 3 ^ 22 * m := by nlinarith
      omega⟩
  have h3d_mem : 3 ^ 22 * d ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnm]
    exact ⟨mul_dvd_mul_left _ hd, Nat.mul_lt_mul_of_pos_left hlt (by positivity)⟩
  have hsd : sigma 1 d < 2 * d := deficient_sigma hd0 (hprim d hd_mem)
  have hs3d : sigma 1 (3 ^ 22 * d) < 2 * (3 ^ 22 * d) :=
    deficient_sigma (by positivity) (hprim _ h3d_mem)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_d.pow_left 22)] at hs3d
  have hsig22 : 2 * sigma 1 (3 ^ 22) + 1 = 3 ^ 23 := sigma_three_power 22
  have h1 : (2 * sigma 1 (3 ^ 22) + 1) * sigma 1 d = 3 ^ 23 * sigma 1 d :=
    congrArg (· * sigma 1 d) hsig22
  have hsd_lt : sigma 1 d < 3 ^ 22 := by
    unfold M_HI at hm_hi
    have h322 : (3 : ℕ) ^ 22 = 31381059609 := by norm_num
    omega
  have h323 : (3 : ℕ) ^ 23 = 3 * 3 ^ 22 := by rw [pow_succ']
  have h2 : 3 ^ 22 * (3 * sigma 1 d) < 3 ^ 22 * (4 * d + 1) := by
    nlinarith only [h1, hs3d, hsd_lt, h323]
  have h3 : 3 * sigma 1 d < 4 * d + 1 := Nat.lt_of_mul_lt_mul_left h2
  omega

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
          have hne : x.1 ≠ y.1 := ne_of_lt (hlt_all y (by simp))
          exact (Nat.coprime_primes hxp (hpr_tl y (by simp))).mpr hne
        · exact iht (fun z hz => hlt_all z (by simp [hz]))
            (fun z hz => hpr_tl z (by simp [hz]))
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_tl,
      sigma_one_apply_prime_pow hxp,
      sigVal_eq_sigma_prodVal (List.pairwise_cons.mp hpw).2 (fun y hy => hpr y (by simp [hy]))]
    rfl

private theorem checkSearch_ok : checkSearch 6 primesList 1 1 = true := by
  decide +kernel

private lemma main_false (n : ℕ) (hbound : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (_h3 : 3 ∣ n) (hcard : n.primeFactors.card = 7) (h22 : 22 ≤ n.factorization 3) : False := by
  have hn0 : n ≠ 0 := ha.pos.ne'
  have p3 : Nat.Prime 3 := by decide
  set a := n.factorization 3
  set m := n / 3 ^ a
  have hm_pos : 0 < m := Nat.ordCompl_pos 3 hn0
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hcop : Nat.Coprime 3 m := Nat.coprime_ordCompl p3 hn0
  have hnm : n = 3 ^ a * m := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have h3a_split : 3 ^ a = 3 * 3 ^ (a - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hprev_eq : n = 3 * (3 ^ (a - 1) * m) := by
    rw [hnm, h3a_split]; ring
  have hprev_mem : 3 ^ (a - 1) * m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hprev_eq]
    have hpos : 0 < 3 ^ (a - 1) * m := by positivity
    exact ⟨dvd_mul_left _ 3, by omega⟩
  have hprev_def : sigma 1 (3 ^ (a - 1) * m) < 2 * (3 ^ (a - 1) * m) :=
    deficient_sigma (by positivity) (hprim _ hprev_mem)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (a - 1))] at hprev_def
  have hAb : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  rw [hnm, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left a)] at hAb
  have hsig_a : 2 * sigma 1 (3 ^ a) + 1 = 3 ^ (a + 1) := sigma_three_power a
  have hsig_prev : 2 * sigma 1 (3 ^ (a - 1)) + 1 = 3 ^ a := by
    have := sigma_three_power (a - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have h4m_lt : 4 * m < 3 * sigma 1 m := by
    by_contra! hle
    have h1 : (2 * sigma 1 (3 ^ a) + 1) * sigma 1 m = 3 ^ (a + 1) * sigma 1 m :=
      congrArg (· * sigma 1 m) hsig_a
    rw [pow_succ'] at h1
    have h2 : 3 ^ a * (3 * sigma 1 m) ≤ 3 ^ a * (4 * m) := Nat.mul_le_mul_left _ hle
    nlinarith only [hAb, h1, h2]
  set k := 3 * sigma 1 m - 4 * m
  have hk_pos : 1 ≤ k := by omega
  have hk_eq : 3 * sigma 1 m = 4 * m + k := by omega
  have hk_bound : (3 ^ a - 1) * k < 4 * m := by
    have h1 : (2 * sigma 1 (3 ^ (a - 1)) + 1) * sigma 1 m = 3 ^ a * sigma 1 m :=
      congrArg (· * sigma 1 m) hsig_prev
    have h2 : 6 * (sigma 1 (3 ^ (a - 1)) * sigma 1 m) < 12 * (3 ^ (a - 1) * m) := by
      linarith only [hprev_def]
    have hsub1 : (3 ^ a - 1) * sigma 1 m + sigma 1 m = 3 ^ a * sigma 1 m := by
      calc (3 ^ a - 1) * sigma 1 m + sigma 1 m
          = (3 ^ a - 1 + 1) * sigma 1 m := by ring
        _ = 3 ^ a * sigma 1 m := by rw [Nat.sub_add_cancel (Nat.one_le_pow a 3 (by decide))]
    have h4 : (3 ^ a - 1) * (3 * sigma 1 m) < 4 * 3 ^ a * m := by
      nlinarith only [h1, h2, h3a_split, hsub1]
    rw [hk_eq, mul_add] at h4
    have h5 : (3 ^ a - 1) * (4 * m) + 4 * m = 4 * 3 ^ a * m := by
      calc (3 ^ a - 1) * (4 * m) + 4 * m
          = (3 ^ a - 1 + 1) * (4 * m) := by ring
        _ = 3 ^ a * (4 * m) := by rw [Nat.sub_add_cancel (Nat.one_le_pow a 3 (by decide))]
        _ = 4 * 3 ^ a * m := by ring
    omega
  have ha_eq : a = 22 := by
    by_contra hne
    have h23 : 23 ≤ a := by omega
    have hpow : 3 ^ 23 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) h23
    have h1 : 3 ^ a * (3 ^ a - 1) < 4 * n := by
      have := Nat.mul_lt_mul_of_pos_left hk_bound (pow_pos (by decide : 0 < 3) a)
      have hge1 : 3 ^ a * (3 ^ a - 1) ≤ 3 ^ a * ((3 ^ a - 1) * k) := by
        rw [← mul_assoc]
        exact Nat.le_mul_of_pos_right _ hk_pos
      rw [hnm]
      linarith
    have h2 : 3 ^ 23 * (3 ^ 23 - 1) ≤ 3 ^ a * (3 ^ a - 1) :=
      Nat.mul_le_mul hpow (Nat.sub_le_sub_right hpow 1)
    norm_num at h2 hbound
    omega
  rw [ha_eq] at hnm hk_bound
  have hm_hi : m ≤ M_HI := by
    rw [hnm] at hbound
    unfold M_HI
    norm_num at hbound
    omega
  have hm_odd : Odd m := by
    have h3odd : Odd (3 ^ 22) := (by decide : Odd 3).pow
    rw [hnm, Nat.odd_mul] at ho
    exact ho.2
  have h3_ndvd_m : ¬ 3 ∣ m := fun hd => by
    have := Nat.dvd_gcd dvd_rfl hd
    rw [hcop.gcd_eq_one] at this
    omega
  have hm_card : m.primeFactors.card = 6 := by
    have hpf : n.primeFactors = insert 3 m.primeFactors := by
      rw [hnm, Nat.primeFactors_mul (by norm_num) hm0,
        Nat.primeFactors_prime_pow (by decide : 22 ≠ 0) p3]
      simp
    have h3not : 3 ∉ m.primeFactors := fun hm3 =>
      h3_ndvd_m (Nat.dvd_of_mem_primeFactors hm3)
    rw [hpf, Finset.card_insert_of_notMem h3not] at hcard
    omega
  have h4sig : 4 ∣ sigma 1 m := four_dvd_sigma_of_six_primes hm0 hm_odd h3_ndvd_m hm_card hm_hi
  have h4k : 4 ∣ k := by
    obtain ⟨t, ht⟩ := h4sig
    exact ⟨3 * t - m, by omega⟩
  have hk_eq4 : k = 4 := by
    obtain ⟨u, hu⟩ := h4k
    have hu_pos : 1 ≤ u := by omega
    have hu_lt : u < 2 := by
      by_contra! hu2
      have hk8 : 8 ≤ k := by omega
      have h1 : (3 ^ 22 - 1) * 8 ≤ (3 ^ 22 - 1) * k := Nat.mul_le_mul_left _ hk8
      unfold M_HI at hm_hi
      norm_num at h1 hk_bound hm_hi
      omega
    omega
  have hm_lo : M_LO ≤ m := by
    rw [hk_eq4] at hk_bound
    unfold M_LO
    norm_num at hk_bound
    omega
  have hsig_eq : 3 * sigma 1 m = 4 * (m + 1) := by
    rw [hk_eq4] at hk_eq; omega
  set ps := m.primeFactors.sort (· ≤ ·)
  set fs := ps.map fun p => (p, m.factorization p)
  have hfs_len : fs.length = 6 := by
    simp [fs, ps, Finset.length_sort, hm_card]
  have hfs_fst : fs.map Prod.fst = ps := by
    simp [fs, Function.comp_def]
  have hfs_prod : prodVal fs = m := prodVal_of_primeFactors hm0
  have hfs_sig : sigVal fs = sigma 1 m := sigVal_of_primeFactors hm0
  have hfs_pw : fs.Pairwise (fun x y => x.1 < y.1) := by
    rw [List.pairwise_map]
    exact sort_pairwise_lt m.primeFactors
  have hfs_fac : ∀ x ∈ fs, x.1.Prime ∧ x.1 ≠ 2 ∧ x.1 ≠ 3 ∧ 1 ≤ x.2 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hmem : p ∈ m.primeFactors := (Finset.mem_sort _).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hdvd)
    have hne3 : p ≠ 3 := by
      rintro rfl; exact h3_ndvd_m hdvd
    exact ⟨hpr, hne2, hne3, hpr.factorization_pos_of_dvd hm0 hdvd⟩
  have hfs_valid : ValidTail 1 1 fs := by
    refine ⟨hfs_pw, hfs_fac, ?_, ?_, ?_, ?_⟩
    · simpa [hfs_prod] using hm_lo
    · simpa [hfs_prod] using hm_hi
    · simpa [hfs_prod, hfs_sig] using hsig_eq
    · intro pref suf hsplit _ hsn
      simp only [one_mul]
      have hd_eq : prodVal pref * prodVal suf = m := by
        rw [← hfs_prod, hsplit]
        simp [prodVal, List.map_append, List.prod_append]
      have hd_dvd : prodVal pref ∣ m := ⟨prodVal suf, hd_eq.symm⟩
      have hsuf_gt1 : 1 < prodVal suf := by
        obtain ⟨y, suf', hy⟩ := List.exists_cons_of_ne_nil hsn
        rw [hy, prodVal_cons]
        have hy_mem : y ∈ fs := by rw [hsplit, hy]; simp
        have hyf := hfs_fac y hy_mem
        have hpy : 2 ≤ y.1 ^ y.2 := le_trans hyf.1.two_le (Nat.le_self_pow (by omega) y.1)
        have hsuf'_pos : 0 < prodVal suf' :=
          prodVal_pos (fun z hz => (hfs_fac z (by rw [hsplit, hy]; simp [hz])).1.pos)
        nlinarith only [hpy, hsuf'_pos]
      have hpref_pos : 0 < prodVal pref :=
        prodVal_pos (fun z hz => (hfs_fac z (by rw [hsplit]; simp [hz])).1.pos)
      have hd_lt : prodVal pref < m := by nlinarith only [hd_eq, hsuf_gt1, hpref_pos]
      have hpw_pref : pref.Pairwise (fun x y => x.1 < y.1) := by
        rw [hsplit, List.pairwise_append] at hfs_pw
        exact hfs_pw.1
      have hpr_pref : ∀ x ∈ pref, x.1.Prime :=
        fun x hx => (hfs_fac x (by rw [hsplit]; simp [hx])).1
      rw [sigVal_eq_sigma_prodVal hpw_pref hpr_pref]
      exact proper_divisor_bound hnm hm0 hm_hi hm_odd h3_ndvd_m hcop hprim hd_dvd hd_lt
  have hhead : ∀ a ∈ primesList.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b := by
    intro a ha b hb
    have ha5 : a = 5 := by
      simp [primesList] at ha
      exact ha.symm
    subst ha5
    rw [hfs_fst] at hb
    have hb_mem : b ∈ ps := List.mem_of_head? hb
    have hmem : b ∈ m.primeFactors := (Finset.mem_sort _).mp hb_mem
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    have hne2 : b ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hdvd)
    have hne3 : b ≠ 3 := by
      rintro rfl; exact h3_ndvd_m hdvd
    by_contra! hlt
    interval_cases b <;> norm_num at hpr <;> omega
  have hps_props : ∀ r ∈ primesList, 2 ≤ r ∧ r % 2 = 1 := by
    intro r hr
    have h5 := List.all_eq_true.mp primesList_ge_five r hr
    have ho' := List.all_eq_true.mp primesList_odd r hr
    simp only [decide_eq_true_eq] at h5
    simp only [beq_iff_eq] at ho'
    exact ⟨by omega, ho'⟩
  exact checkSearch_sound 6 primesList 1 1 fs (by omega) (by omega) (by omega)
    (fun h => by omega) primesList_complete hps_props checkSearch_ok hfs_len hhead hfs_valid

end Erdos470H1Proof

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2.H1 := by
  intro n hbound ho ha hprim h3 hcard h22
  exact False.elim (Erdos470H1Proof.main_false n hbound ho ha hprim h3 hcard h22)
