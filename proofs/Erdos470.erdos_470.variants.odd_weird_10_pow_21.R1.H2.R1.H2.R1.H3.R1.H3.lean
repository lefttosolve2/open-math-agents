import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OddWeird11

open Finset ArithmeticFunction

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ a) * (p - 1) + 1 = p ^ (a + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (a + 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [hp1] at h
  exact h

theorem sigma_mul_prod_pred_lt (n : ℕ) (hn : 2 ≤ n) :
    ArithmeticFunction.sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) <
      n * ∏ p ∈ n.primeFactors, p := by
  have hn0 : n ≠ 0 := by omega
  have hσ : ArithmeticFunction.sigma 1 n =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0, Finsupp.prod,
      Nat.support_factorization]
  have hnprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  calc ArithmeticFunction.sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1)
      = ∏ p ∈ n.primeFactors,
          (ArithmeticFunction.sigma 1 (p ^ n.factorization p) * (p - 1)) := by
        rw [hσ, Finset.prod_mul_distrib]
    _ < ∏ p ∈ n.primeFactors, (p ^ n.factorization p * p) := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          have h2 : 2 ≤ p ^ (n.factorization p + 1) :=
            le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
          omega
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          rw [pow_succ] at h
          omega
        · exact hne
    _ = n * ∏ p ∈ n.primeFactors, p := by
        rw [Finset.prod_mul_distrib, ← hnprod]

def LIMIT : ℕ := 1000000000000000000000

def primes144 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
   379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
   487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
   607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
   727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839]

def isComp (k : ℕ) : Bool :=
  (decide (2 < k) && k % 2 == 0) ||
  (decide (3 < k) && k % 3 == 0) ||
  (decide (5 < k) && k % 5 == 0) ||
  (decide (7 < k) && k % 7 == 0) ||
  (decide (11 < k) && k % 11 == 0) ||
  (decide (13 < k) && k % 13 == 0) ||
  (decide (17 < k) && k % 17 == 0) ||
  (decide (19 < k) && k % 19 == 0) ||
  (decide (23 < k) && k % 23 == 0) ||
  (decide (29 < k) && k % 29 == 0)

lemma not_prime_of_isComp {k : ℕ} (h : isComp k = true) : ¬ k.Prime := by
  intro hp
  have hdvd_not : ∀ d, 2 ≤ d → d < k → k % d = 0 → False := by
    intro d hd2 hdk hmod
    have hd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega
  simp only [isComp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((((((((⟨h2, m2⟩ | ⟨h3, m3⟩) | ⟨h5, m5⟩) | ⟨h7, m7⟩) | ⟨h11, m11⟩) |
    ⟨h13, m13⟩) | ⟨h17, m17⟩) | ⟨h19, m19⟩) | ⟨h23, m23⟩) | ⟨h29, m29⟩)
  · exact hdvd_not 2 (by omega) h2 m2
  · exact hdvd_not 3 (by omega) h3 m3
  · exact hdvd_not 5 (by omega) h5 m5
  · exact hdvd_not 7 (by omega) h7 m7
  · exact hdvd_not 11 (by omega) h11 m11
  · exact hdvd_not 13 (by omega) h13 m13
  · exact hdvd_not 17 (by omega) h17 m17
  · exact hdvd_not 19 (by omega) h19 m19
  · exact hdvd_not 23 (by omega) h23 m23
  · exact hdvd_not 29 (by omega) h29 m29

def allCompBetween (a b : ℕ) : Bool :=
  (List.range' (a + 1) (b - a - 1)).all isComp

def chainOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && allCompBetween a b && chainOk (b :: rest)

set_option maxRecDepth 8000 in
theorem primes144_chainOk : chainOk primes144 = true := by decide +kernel

set_option maxRecDepth 8000 in
theorem primes144_ge_two : ∀ q ∈ primes144, 2 ≤ q := by decide

set_option maxRecDepth 8000 in
theorem primes144_odd : ∀ q ∈ primes144, Odd q := by
  intro q hq
  have h : primes144.all (fun x => x % 2 == 1) = true := by decide
  have hm := List.all_eq_true.mp h q hq
  rw [Nat.odd_iff]
  simpa using hm

lemma allCompBetween_spec {a b p : ℕ} (h : allCompBetween a b = true)
    (hp : p.Prime) (hgt : a < p) : b ≤ p := by
  by_contra hlt
  have hlt' : p < b := Nat.lt_of_not_ge hlt
  have hmem : p ∈ List.range' (a + 1) (b - a - 1) := by
    rw [List.mem_range']
    exact ⟨p - (a + 1), by omega, by omega⟩
  have hcomp : isComp p = true := (List.all_eq_true.mp h) p hmem
  exact not_prime_of_isComp hcomp hp

lemma forall2_ge_of_chainOk : ∀ {qs ps : List ℕ},
    chainOk qs = true →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, p.Prime) →
    ps.length ≤ qs.length →
    (∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p) →
    List.Forall₂ (· ≤ ·) (qs.take ps.length) ps
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | q :: qs', p :: ps', hch, hpw, hpr, hlen, hhd => by
    simp only [List.length_cons, List.take_succ_cons]
    refine List.Forall₂.cons (hhd q p rfl rfl) ?_
    cases ps' with
    | nil => simp
    | cons p2 ps'' =>
      cases qs' with
      | nil => simp at hlen
      | cons q2 qs'' =>
        simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
        apply forall2_ge_of_chainOk hch.2 (List.pairwise_cons.mp hpw).2
          (fun x hx => hpr x (by simp [hx])) (by simp at hlen ⊢; omega)
        intro q' p' hq' hp'
        simp only [List.head?_cons, Option.some.injEq] at hq' hp'
        subst hq'; subst hp'
        have hqp : q ≤ p := hhd q p rfl rfl
        have hpp2 : p < p2 := (List.pairwise_cons.mp hpw).1 p2 (by simp)
        exact allCompBetween_spec hch.1.2 (hpr p2 (by simp)) (lt_of_le_of_lt hqp hpp2)

lemma prod_pred_le_of_forall2 : ∀ {as bs : List ℕ},
    List.Forall₂ (· ≤ ·) as bs →
    (∀ a ∈ as, 2 ≤ a) →
    bs.prod * (as.map (· - 1)).prod ≤ (bs.map (· - 1)).prod * as.prod
  | [], [], _, _ => by simp
  | a :: as, b :: bs, List.Forall₂.cons hab hrest, ha2 => by
    have ha : 2 ≤ a := ha2 a (by simp)
    have hb : 2 ≤ b := le_trans ha hab
    have hstep : b * (a - 1) ≤ (b - 1) * a := by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
      nlinarith
    have ih := prod_pred_le_of_forall2 hrest (fun x hx => ha2 x (by simp [hx]))
    simp only [List.map_cons, List.prod_cons]
    calc (b * bs.prod) * ((a - 1) * (as.map (· - 1)).prod)
        = (b * (a - 1)) * (bs.prod * (as.map (· - 1)).prod) := by ring
      _ ≤ ((b - 1) * a) * ((bs.map (· - 1)).prod * as.prod) :=
          Nat.mul_le_mul hstep ih
      _ = ((b - 1) * (bs.map (· - 1)).prod) * (a * as.prod) := by ring

lemma prod_le_of_forall2 : ∀ {as bs : List ℕ},
    List.Forall₂ (· ≤ ·) as bs → as.prod ≤ bs.prod
  | [], [], _ => by simp
  | _ :: _, _ :: _, List.Forall₂.cons hab hrest => by
    simp only [List.prod_cons]
    exact Nat.mul_le_mul hab (prod_le_of_forall2 hrest)

def tailNum (qs : List ℕ) (r : ℕ) : ℕ := (qs.take r).prod
def tailDen (qs : List ℕ) (r : ℕ) : ℕ := ((qs.take r).map (· - 1)).prod

def enumPrefixes6 (rem : ℕ) (qs acc : List ℕ) (num den : ℕ) : Option (List (List ℕ)) :=
  match rem, qs with
  | 0, _ =>
    if qs.length < 5 then none
    else if num * tailNum qs 5 ≤ den * tailDen qs 5 then some []
    else some [acc.reverse]
  | _ + 1, [] => none
  | r + 1, q :: qs' =>
    if (q :: qs').length < r + 6 then none
    else if num * tailNum (q :: qs') (r + 6) ≤ den * tailDen (q :: qs') (r + 6) then
      some []
    else
      match enumPrefixes6 r qs' (q :: acc) (num * q) (den * (q - 1)),
            enumPrefixes6 (r + 1) qs' acc num den with
      | some l1, some l2 => some (l1 ++ l2)
      | _, _ => none

def primes22 : List ℕ := primes144.take 22

theorem primes22_chainOk : chainOk primes22 = true := by decide

theorem primes22_ge_two : ∀ q ∈ primes22, 2 ≤ q := by decide

def validPrefixes6 : List (List ℕ) :=
  (enumPrefixes6 6 primes22 [] 1 2).getD []

theorem enumPrefixes6_isSome : (enumPrefixes6 6 primes22 [] 1 2).isSome = true := by decide

theorem validPrefixes6_eq : enumPrefixes6 6 primes22 [] 1 2 = some validPrefixes6 := by
  unfold validPrefixes6
  have h := enumPrefixes6_isSome
  cases hEq : enumPrefixes6 6 primes22 [] 1 2 with
  | none => simp [hEq] at h
  | some xs => rfl

lemma enumPrefixes6_prune_contra {qs ps : List ℕ} {num den r : ℕ}
    (hch : chainOk qs = true) (hq2 : ∀ q ∈ qs, 2 ≤ q)
    (hlen : ps.length = r) (hr : r ≤ qs.length)
    (hpw : ps.Pairwise (· < ·)) (hpr : ∀ p ∈ ps, p.Prime)
    (hhd : ∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p)
    (hineq : den * (ps.map (· - 1)).prod < num * ps.prod)
    (hprune : num * tailNum qs r ≤ den * tailDen qs r) : False := by
  have hlen_le : ps.length ≤ qs.length := by omega
  have hf2 := forall2_ge_of_chainOk hch hpw hpr hlen_le hhd
  have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => hq2 x (List.mem_of_mem_take hx))
  rw [hlen] at hpp
  have hden_pos : 0 < tailDen qs r := by
    unfold tailDen
    apply List.prod_pos
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy2 := hq2 y (List.mem_of_mem_take hy)
    omega
  have hmul2 : num * ps.prod * tailDen qs r ≤ num * (ps.map (· - 1)).prod * tailNum qs r := by
    calc num * ps.prod * tailDen qs r = num * (ps.prod * tailDen qs r) := by ring
      _ ≤ num * ((ps.map (· - 1)).prod * tailNum qs r) := Nat.mul_le_mul_left num hpp
      _ = num * (ps.map (· - 1)).prod * tailNum qs r := by ring
  have hmul3 : num * (ps.map (· - 1)).prod * tailNum qs r ≤
      den * (ps.map (· - 1)).prod * tailDen qs r := by
    calc num * (ps.map (· - 1)).prod * tailNum qs r
        = (ps.map (· - 1)).prod * (num * tailNum qs r) := by ring
      _ ≤ (ps.map (· - 1)).prod * (den * tailDen qs r) := Nat.mul_le_mul_left _ hprune
      _ = den * (ps.map (· - 1)).prod * tailDen qs r := by ring
  have hmul4 : den * (ps.map (· - 1)).prod * tailDen qs r < num * ps.prod * tailDen qs r :=
    Nat.mul_lt_mul_of_pos_right hineq hden_pos
  omega

lemma enumPrefixes6_sound : ∀ {qs : List ℕ} {rem : ℕ} {acc ps : List ℕ} {num den : ℕ}
    {res : List (List ℕ)},
    enumPrefixes6 rem qs acc num den = some res →
    chainOk qs = true →
    (∀ q ∈ qs, 2 ≤ q) →
    ps.length = rem + 5 →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, p.Prime) →
    (∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p) →
    den * (ps.map (· - 1)).prod < num * ps.prod →
    acc.reverse ++ ps.take rem ∈ res := by
  intro qs
  induction qs with
  | nil =>
    intro rem acc ps num den res henum _ _ hlen
    cases rem with
    | zero => simp [enumPrefixes6] at henum
    | succ r => simp [enumPrefixes6] at henum
  | cons q qs' ih =>
    intro rem acc ps num den res henum hch hq2 hlen hpw hpr hhd hineq
    cases rem with
    | zero =>
      unfold enumPrefixes6 at henum
      by_cases hshort : (q :: qs').length < 5
      · rw [if_pos hshort] at henum; simp at henum
      · rw [if_neg hshort] at henum
        by_cases hprune : num * tailNum (q :: qs') 5 ≤ den * tailDen (q :: qs') 5
        · exact absurd (enumPrefixes6_prune_contra hch hq2 (by omega) (by omega) hpw hpr hhd hineq hprune) id
        · rw [if_neg hprune, Option.some.injEq] at henum
          subst henum
          simp
    | succ r =>
      unfold enumPrefixes6 at henum
      by_cases hshort : (q :: qs').length < r + 6
      · rw [if_pos hshort] at henum; simp at henum
      · rw [if_neg hshort] at henum
        by_cases hprune : num * tailNum (q :: qs') (r + 6) ≤ den * tailDen (q :: qs') (r + 6)
        · exact absurd (enumPrefixes6_prune_contra hch hq2 (by omega) (by omega) hpw hpr hhd hineq hprune) id
        · rw [if_neg hprune] at henum
          cases h1 : enumPrefixes6 r qs' (q :: acc) (num * q) (den * (q - 1)) with
          | none => simp [h1] at henum
          | some l1 =>
            cases h2 : enumPrefixes6 (r + 1) qs' acc num den with
            | none => simp [h1, h2] at henum
            | some l2 =>
              simp only [h1, h2, Option.some.injEq] at henum
              subst henum
              cases ps with
              | nil => simp at hlen
              | cons p ps' =>
                have hqp : q ≤ p := hhd q p rfl rfl
                have hq2' : ∀ x ∈ qs', 2 ≤ x := fun x hx => hq2 x (by simp [hx])
                have hch' : chainOk qs' = true := by
                  cases qs' with
                  | nil => rfl
                  | cons q2 qs'' =>
                    simp only [chainOk, Bool.and_eq_true] at hch
                    exact hch.2
                by_cases hpeq : p = q
                · subst p
                  have hhd' : ∀ a b, qs'.head? = some a → ps'.head? = some b → a ≤ b := by
                    intro a b ha hb
                    cases qs' with
                    | nil => simp at ha
                    | cons q2 qs'' =>
                      simp only [List.head?_cons, Option.some.injEq] at ha
                      subst ha
                      cases ps' with
                      | nil => simp at hb
                      | cons p2 ps'' =>
                        simp only [List.head?_cons, Option.some.injEq] at hb
                        subst hb
                        simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                        exact allCompBetween_spec hch.1.2 (hpr p2 (by simp))
                          ((List.pairwise_cons.mp hpw).1 p2 (by simp))
                  have hineq' : (den * (q - 1)) * (ps'.map (· - 1)).prod < (num * q) * ps'.prod := by
                    simp only [List.map_cons, List.prod_cons] at hineq
                    linarith
                  have hmem1 := ih h1 hch' hq2' (by simp at hlen; omega)
                    (List.pairwise_cons.mp hpw).2 (fun x hx => hpr x (by simp [hx])) hhd' hineq'
                  have heq : acc.reverse ++ (q :: ps').take (r + 1) = (q :: acc).reverse ++ ps'.take r := by
                    simp [List.reverse_cons, List.append_assoc]
                  rw [heq]
                  exact List.mem_append_left _ hmem1
                · have hqlt : q < p := lt_of_le_of_ne hqp (Ne.symm hpeq)
                  have hhd' : ∀ a b, qs'.head? = some a → (p :: ps').head? = some b → a ≤ b := by
                    intro a b ha hb
                    cases qs' with
                    | nil => simp at ha
                    | cons q2 qs'' =>
                      simp only [List.head?_cons, Option.some.injEq] at ha hb
                      subst ha; subst hb
                      simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                      exact allCompBetween_spec hch.1.2 (hpr p (by simp)) hqlt
                  have hmem2 := ih h2 hch' hq2' hlen hpw hpr hhd' hineq
                  exact List.mem_append_right _ hmem2

lemma sort_primeFactors_spec {n : ℕ} :
    let ps := n.primeFactors.sort (· ≤ ·)
    ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime) ∧ ps.length = n.primeFactors.card ∧
    ps.prod = ∏ p ∈ n.primeFactors, p ∧
    (ps.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
  intro ps
  have hle : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
  have hnd : ps.Nodup := Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hlt : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have h1 := hle i j hi hj hij
    have hne : ps[i] ≠ ps[j] := by
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      simp at this
      omega
    exact lt_of_le_of_ne h1 hne
  have hpr : ∀ p ∈ ps, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hlen : ps.length = n.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hto : ps.toFinset = n.primeFactors := by
    ext p
    simp [ps]
  have hprod : ps.prod = ∏ p ∈ n.primeFactors, p := by
    rw [← hto, List.prod_toFinset _ hnd]
    simp
  have hpred : (ps.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← hto]
    have h1 : ∀ (l : List ℕ), l.Nodup → (l.map (· - 1)).prod = ∏ x ∈ l.toFinset, (x - 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hl
        rw [List.map_cons, List.prod_cons, List.toFinset_cons,
          Finset.prod_insert (by simpa using hna), ih hnd']
    exact h1 ps hnd
  exact ⟨hlt, hpr, hlen, hprod, hpred⟩

theorem classify_support_eleven {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : ¬ 3 ∣ n) (hcard : n.primeFactors.card = 11) :
    (n.primeFactors.sort (· ≤ ·)).take 6 ∈ validPrefixes6 := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp at hcard
  have hsig : 2 * n < ArithmeticFunction.sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hub := sigma_mul_prod_pred_lt n hn2
  have hpos_pred : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hmul : 2 * n * ∏ p ∈ n.primeFactors, (p - 1) < n * ∏ p ∈ n.primeFactors, p := by
    calc 2 * n * ∏ p ∈ n.primeFactors, (p - 1)
        < ArithmeticFunction.sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) :=
          Nat.mul_lt_mul_of_pos_right hsig hpos_pred
      _ < n * ∏ p ∈ n.primeFactors, p := hub
  have hineq : 2 * ∏ p ∈ n.primeFactors, (p - 1) < ∏ p ∈ n.primeFactors, p := by
    have hn_pos : 0 < n := by omega
    have hmul' : n * (2 * ∏ p ∈ n.primeFactors, (p - 1)) < n * ∏ p ∈ n.primeFactors, p := by
      linarith
    exact (Nat.mul_lt_mul_left hn_pos).mp hmul'
  set ps := n.primeFactors.sort (· ≤ ·)
  obtain ⟨hpw, hpr, hlen, hprod, hpred⟩ := sort_primeFactors_spec (n := n)
  have hineq_l : 2 * (ps.map (· - 1)).prod < 1 * ps.prod := by
    rw [one_mul, hprod, hpred]
    exact hineq
  have hhd : ∀ q p, primes22.head? = some q → ps.head? = some p → q ≤ p := by
    intro q p hq hp
    have hq5 : q = 5 := by
      have : primes22.head? = some 5 := by decide
      rw [this] at hq
      exact (Option.some.inj hq).symm
    subst hq5
    have hpmem : p ∈ ps := List.mem_of_head? hp
    have hpp : p.Prime := hpr p hpmem
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hpmem)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpdvd)
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpdvd
    have := hpp.two_le
    by_contra hlt5
    interval_cases p <;> simp_all <;> norm_num at hpp
  have hmem := enumPrefixes6_sound validPrefixes6_eq primes22_chainOk primes22_ge_two
    (by change ps.length = 6 + 5; rw [hlen, hcard]) hpw hpr hhd hineq_l
  simpa using hmem


def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

lemma cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d; simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && tightlySorted (b :: rest)

lemma tightlySorted_pairwise : ∀ {ds : List ℕ}, tightlySorted ds = true → ds.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := tightlySorted_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

def ratioFiveOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b ≤ 5 * a) && ratioFiveOk (b :: rest)

lemma ratioFive_window_mul : ∀ {ds : List ℕ} {a last M r' : ℕ},
    ratioFiveOk ds = true →
    ds.head? = some a →
    ds.getLast? = some last →
    a * r' ≤ M → M ≤ last * r' →
    ∃ d ∈ ds, M ≤ d * r' ∧ d * r' ≤ 5 * M := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ _ hh; simp at hh
  | cons x xs ih =>
    intro a last M r' hr hh hl hlo hhi
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases xs with
    | nil =>
      simp at hl
      subst hl
      exact ⟨x, by simp, by omega, by omega⟩
    | cons y ys =>
      simp only [ratioFiveOk, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases hMy : M ≤ y * r'
      · refine ⟨y, by simp, hMy, ?_⟩
        calc y * r' ≤ (5 * x) * r' := Nat.mul_le_mul_right r' hr.1
          _ = 5 * (x * r') := by ring
          _ ≤ 5 * M := Nat.mul_le_mul_left 5 hlo
      · have hyM : y * r' ≤ M := by omega
        have hl' : (y :: ys).getLast? = some last := by simpa using hl
        obtain ⟨d, hd, h1, h2⟩ := ih hr.2 rfl hl' hyM hhi
        exact ⟨d, by simp [hd], h1, h2⟩

def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

def sqfDivs : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let ds := sqfDivs ps
    sortList (ds ++ ds.map (· * p))

def gap5Ok (H : List ℕ) (C : ℕ) : Bool :=
  (List.range (C + 1)).all (fun d => decide (d ≤ 5 + (H.filter (fun x => decide (x < d))).sum))

def smallCovOk (H : List ℕ) (C : ℕ) (bad : List ℕ) : Bool :=
  let bits := subsetBits H
  (List.range C).all (fun E => E % 4 != 2 || bad.contains E || bits.testBit E)

def checkCore (ps : List ℕ) (C : ℕ) (bad : List ℕ) : Bool :=
  let u := ps.prod
  let L := sqfDivs ps
  let P := L.dropLast
  let H := P.take 12
  let T := P.drop 12
  tightlySorted L &&
  decide (L.length = 2 ^ ps.length) &&
  L.all (fun d => decide (u % d = 0)) &&
  decide (L.head? = some 1) &&
  decide (L.getLast? = some u) &&
  ratioFiveOk L &&
  decide (2 * C ≤ H.sum) &&
  bitIntervalOk H C (H.sum - C) &&
  growIntervalOk C (H.sum - C) T &&
  decide (3 * u ≤ 5 * P.sum) &&
  gap5Ok H C &&
  smallCovOk H C bad

structure CoreCert (u C : ℕ) (bad : List ℕ) : Prop where
  u_ge : 1616615 ≤ u
  C_le : C ≤ 82
  s_ge : 3 * u ≤ 5 * (∑ d ∈ u.properDivisors, d)
  covered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)
  gap5_small : ∀ d ≤ C, d ≤ 5 + ∑ x ∈ u.properDivisors.filter (· < d), x
  small_cov : ∀ E < C, E % 4 = 2 → E ∉ bad → ∃ t ⊆ u.properDivisors, ∑ d ∈ t, d = E
  window : ∀ M r', 0 < r' → r' ≤ M → M ≤ u * r' → ∃ d, d ∣ u ∧ M ≤ d * r' ∧ d * r' ≤ 5 * M

lemma coprime_list_prod_right {p : ℕ} : ∀ {ps : List ℕ},
    (∀ q ∈ ps, Nat.Coprime p q) → Nat.Coprime p ps.prod
  | [], _ => Nat.coprime_one_right p
  | q :: qs, h => by
    rw [List.prod_cons]
    exact (h q (by simp)).mul_right (coprime_list_prod_right (fun r hr => h r (by simp [hr])))

lemma card_divisors_sqf : ∀ {ps : List ℕ},
    ps.Pairwise (· ≠ ·) → (∀ p ∈ ps, p.Prime) → ps.prod.divisors.card = 2 ^ ps.length
  | [], _, _ => by simp
  | p :: ps, hpw, hpr => by
    have hp : p.Prime := hpr p (by simp)
    have hcop : Nat.Coprime p ps.prod := by
      apply coprime_list_prod_right
      intro q hq
      have hq' := hpr q (by simp [hq])
      have hne := (List.pairwise_cons.mp hpw).1 q hq
      exact (Nat.coprime_primes hp hq').mpr hne
    rw [List.prod_cons, List.length_cons, pow_succ', hcop.card_divisors_mul,
      Nat.Prime.divisors hp, Finset.card_pair hp.ne_one.symm,
      card_divisors_sqf (List.pairwise_cons.mp hpw).2 (fun q hq => hpr q (by simp [hq]))]

lemma list_sum_eq_toFinset_sum : ∀ {L : List ℕ}, L.Nodup → L.sum = ∑ d ∈ L.toFinset, d
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      list_sum_eq_toFinset_sum hnd']

lemma coreCert_of_check {ps : List ℕ} {C : ℕ} {bad : List ℕ}
    (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ p ∈ ps, p.Prime)
    (hu_ge : 1616615 ≤ ps.prod) (hC_le : C ≤ 82)
    (hchk : checkCore ps C bad = true) : CoreCert ps.prod C bad := by
  set u := ps.prod
  set L := sqfDivs ps
  set P := L.dropLast
  set H := P.take 12
  set T := P.drop 12
  simp only [checkCore, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsort, hlen⟩, hdiv⟩, hhead⟩, hlast⟩, hrat⟩, h2C⟩, hbit⟩, hgrow⟩, hsge⟩, hgap5⟩, hscov⟩
  change tightlySorted L = true at hsort
  change L.length = 2 ^ ps.length at hlen
  change L.all (fun d => decide (u % d = 0)) = true at hdiv
  change L.head? = some 1 at hhead
  change L.getLast? = some u at hlast
  change ratioFiveOk L = true at hrat
  change 2 * C ≤ H.sum at h2C
  change bitIntervalOk H C (H.sum - C) = true at hbit
  change growIntervalOk C (H.sum - C) T = true at hgrow
  change 3 * u ≤ 5 * P.sum at hsge
  change gap5Ok H C = true at hgap5
  change smallCovOk H C bad = true at hscov
  have hu_pos : 0 < u := by omega
  have hu0 : u ≠ 0 := by omega
  have hnd : L.Nodup := tightlySorted_nodup hsort
  have hLsub : L.toFinset ⊆ u.divisors := by
    intro d hd
    have hdL : d ∈ L := List.mem_toFinset.mp hd
    have hdvd : u % d = 0 := by simpa using (List.all_eq_true.mp hdiv) d hdL
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdvd, by omega⟩
  have hcard_eq : u.divisors.card = L.toFinset.card := by
    rw [card_divisors_sqf hpw hpr, List.toFinset_card_of_nodup hnd, hlen]
  have hLeq : L.toFinset = u.divisors :=
    Finset.eq_of_subset_of_card_le hLsub hcard_eq.le
  have hLne : L ≠ [] := by
    intro he
    rw [he] at hhead
    simp at hhead
  have hLsplit : L = P ++ [u] := by
    have h1 := List.dropLast_append_getLast hLne
    have h2 : L.getLast hLne = u := by
      have := List.getLast?_eq_getLast_of_ne_nil hLne
      rw [hlast] at this
      exact (Option.some.inj this).symm
    rw [← h2]
    exact h1.symm
  have hPnd : P.Nodup := by
    have hnd' := hnd
    rw [hLsplit] at hnd'
    exact (List.nodup_append.mp hnd').1
  have hu_not_P : u ∉ P := by
    have hnd' := hnd
    rw [hLsplit] at hnd'
    intro hmem
    exact (List.nodup_append.mp hnd').2.2 u hmem u (by simp) rfl
  have hPeq : P.toFinset = u.properDivisors := by
    have h1 : u.properDivisors = u.divisors.erase u := by
      ext d
      simp only [Nat.mem_properDivisors, Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, hlt⟩; exact ⟨Nat.ne_of_lt hlt, hd, hu0⟩
      · rintro ⟨hne, hd, _⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hu_pos hd) hne⟩
    rw [h1, ← hLeq, hLsplit]
    ext d
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
    constructor
    · intro hd; exact ⟨fun h => hu_not_P (h ▸ hd), Or.inl hd⟩
    · rintro ⟨hne, hd | rfl⟩
      · exact hd
      · exact absurd rfl hne
  have hPsum : ∑ d ∈ u.properDivisors, d = P.sum := by
    rw [← hPeq, list_sum_eq_toFinset_sum hPnd]
  have hHT : H ++ T = P := List.take_append_drop 12 P
  have hHnd : H.Nodup := by
    rw [← hHT] at hPnd
    exact (List.nodup_append.mp hPnd).1
  have hHsub : H.toFinset ⊆ u.properDivisors := by
    rw [← hPeq, ← hHT]
    intro x hx
    simp only [List.mem_toFinset, List.mem_append] at hx ⊢
    exact Or.inl hx
  have hcovH : Covered H.toFinset C (H.sum - C) := cover_of_bitIntervalOk hHnd hbit
  have hcovP : Covered (H ++ T).toFinset C (H.sum - C + T.sum) :=
    cover_of_growIntervalOk (hHT.symm ▸ hPnd) hcovH hgrow
  have hsumHT : H.sum + T.sum = P.sum := by
    rw [← List.sum_append, hHT]
  have hcov_final : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hPsum, ← hPeq]
    rw [hHT] at hcovP
    rwa [show H.sum - C + T.sum = P.sum - C by omega] at hcovP
  refine ⟨hu_ge, hC_le, by rw [hPsum]; exact hsge, hcov_final, ?_, ?_, ?_⟩
  · intro d hdC
    have hdmem : d ∈ List.range (C + 1) := List.mem_range.mpr (by omega)
    have hdg : d ≤ 5 + (H.filter (fun x => decide (x < d))).sum := by
      simpa [gap5Ok] using (List.all_eq_true.mp hgap5) d hdmem
    have hfnd : (H.filter (fun x => decide (x < d))).Nodup := hHnd.filter _
    have hfsum : (H.filter (fun x => decide (x < d))).sum =
        ∑ x ∈ (H.filter (fun x => decide (x < d))).toFinset, x :=
      list_sum_eq_toFinset_sum hfnd
    have hfsub : (H.filter (fun x => decide (x < d))).toFinset ⊆ u.properDivisors.filter (· < d) := by
      intro x hx
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
      exact Finset.mem_filter.mpr ⟨hHsub (List.mem_toFinset.mpr hx.1), hx.2⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfsub
    omega
  · intro E hEC hE4 hEnbad
    have hEmem : E ∈ List.range C := List.mem_range.mpr hEC
    have hsc := (List.all_eq_true.mp hscov) E hEmem
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq] at hsc
    rcases hsc with (h1 | h2) | h3
    · exact absurd hE4 h1
    · exact absurd h2 hEnbad
    · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hHnd h3
      exact ⟨t, ht.trans hHsub, hsum⟩
  · intro M r' _ hM1 hMu
    obtain ⟨d, hdL, h1, h2⟩ := ratioFive_window_mul hrat hhead hlast (by simpa using hM1) hMu
    have hdvd : d ∣ u := Nat.dvd_of_mem_divisors (hLeq ▸ List.mem_toFinset.mpr hdL)
    exact ⟨d, hdvd, h1, h2⟩


def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x

lemma gapUpTo_five {u a C : ℕ} (hu : 1616615 ≤ u) (hC : C ≤ 82)
    (hua : u ∣ a) (ha_pos : 0 < a) (hodd : Odd a) (h3 : ¬ 3 ∣ a)
    (hgap_u : ∀ d ≤ C, d ≤ 5 + ∑ x ∈ u.properDivisors.filter (· < d), x)
    (hs : 3 * a ≤ 5 * (∑ d ∈ a.properDivisors, d))
    (hcov : Covered a.properDivisors C ((∑ d ∈ a.properDivisors, d) - C)) :
    GapUpTo a 5 := by
  intro d hd
  set s := ∑ x ∈ a.properDivisors, x
  have ha_ge : 1616615 ≤ a := le_trans hu (Nat.le_of_dvd ha_pos hua)
  have hda : d ∣ a := (Nat.mem_properDivisors.mp hd).1
  have hd_le_div5 : 5 * d ≤ a := by
    obtain ⟨k, hk⟩ := hda
    have hk_gt1 : 1 < k := by
      by_contra hk1
      have : k = 0 ∨ k = 1 := by omega
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      rcases this with rfl | rfl <;> simp at hk <;> omega
    have hk2 : ¬ 2 ∣ k := fun h2 => (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (hk ▸ dvd_mul_of_dvd_right h2 d))
    have hk3 : ¬ 3 ∣ k := fun h3k => h3 (hk ▸ dvd_mul_of_dvd_right h3k d)
    have hk5 : 5 ≤ k := by
      by_contra hlt5
      interval_cases k <;> simp_all
    calc 5 * d ≤ k * d := Nat.mul_le_mul_right d hk5
      _ = a := by rw [mul_comm, ← hk]
  by_cases hdC : C < d
  · have hlo : C ≤ d - 1 := by omega
    have hhi : d - 1 ≤ s - C := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (d - 1) hlo hhi
    have htsub : t ⊆ a.properDivisors.filter (· < d) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨ht hx, ?_⟩
      have hxle : x ≤ ∑ y ∈ t, y := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) htsub
    omega
  · have hu_sub : u.properDivisors ⊆ a.properDivisors := by
      intro x hx
      obtain ⟨hxu, hxlt⟩ := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨hxu.trans hua, lt_of_lt_of_le hxlt (Nat.le_of_dvd ha_pos hua)⟩
    have hsub : u.properDivisors.filter (· < d) ⊆ a.properDivisors.filter (· < d) :=
      Finset.filter_subset_filter _ hu_sub
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    have hgu := hgap_u d (by omega)
    omega

lemma cover_of_fresh_finset_steps {D E : Finset ℕ} {C : ℕ}
    (hcover : Covered D C ((∑ x ∈ D, x) - C))
    (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hE : E = ∅
    · subst hE
      simpa using hcover
    · obtain ⟨d, hdE, hmax⟩ := Finset.exists_max_image E id (Finset.nonempty_iff_ne_empty.mpr hE)
      let E' := E.erase d
      have hsub : E' ⊂ E := Finset.erase_ssubset hdE
      have hdis' : Disjoint D E' := hdis.mono_right (Finset.erase_subset d E)
      have hfilter_eq : ∀ y ∈ E', E'.filter (· < y) = E.filter (· < y) := by
        intro y hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨⟨_, hz⟩, hzy⟩; exact ⟨hz, hzy⟩
        · rintro ⟨hz, hzy⟩
          have hzd : z ≠ d := by
            have hyE : y ∈ E := Finset.mem_of_mem_erase hy
            have := hmax y hyE
            simp at this
            omega
          exact ⟨⟨hzd, hz⟩, hzy⟩
      have hstep' : ∀ y ∈ E', y + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E'.filter (· < y), x) + 1 := by
        intro y hy
        rw [hfilter_eq y hy]
        exact hstep y (Finset.mem_of_mem_erase hy)
      have hcov' := ih E' hsub hdis' hstep'
      have hflt_d : E.filter (· < d) = E' := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨hz, hzd⟩; exact ⟨Nat.ne_of_lt hzd, hz⟩
        · rintro ⟨hne, hz⟩
          have := hmax z hz
          simp at this
          exact ⟨hz, lt_of_le_of_ne this hne⟩
      have hsd := hstep d hdE
      rw [hflt_d] at hsd
      have hd_not : d ∉ D ∪ E' := by
        simp only [Finset.mem_union, Finset.mem_erase, not_or, E']
        exact ⟨Finset.disjoint_right.mp hdis hdE, fun h => h.1 rfl⟩
      have hsumE : ∑ x ∈ E, x = d + ∑ x ∈ E', x := by
        have := Finset.add_sum_erase E (fun x : ℕ => x) hdE
        change d + ∑ x ∈ E', x = ∑ x ∈ E, x at this
        omega
      have hstep_ins : C + d ≤ ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + 1 := by omega
      have hins := subsetSumIntervalInsert hd_not hcov' hstep_ins
      have hunion : insert d (D ∪ E') = D ∪ E := by
        rw [← Finset.union_insert, Finset.insert_erase hdE]
      rw [hunion] at hins
      rw [hsumE]
      have heq_end : ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + d =
          ((∑ x ∈ D, x) + (d + ∑ x ∈ E', x)) - C := by omega
      rwa [heq_end] at hins

lemma cover_raise_existing_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound : q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let u := ordCompl[q] n
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn.ne').ne'
  have hqu : ¬ q ∣ u := Nat.not_dvd_ordCompl hq hn.ne'
  have ha_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
  have hnq_eq : u * q ^ n.factorization q = n := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors :=
    (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ n.factorization q := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha_pos
    have hult : u < n := by
      rw [← hnq_eq]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu_pos
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (hnq_eq ▸ dvd_mul_right u _), (Nat.le_of_dvd hu_pos hdu).trans_lt hult⟩
  have hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr
            ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    rw [← hIsum] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ u.divisors, x) + 1 at hbound
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

lemma cover_mul_fresh_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound1 : q * G + 2 * C ≤ (∑ d ∈ n.properDivisors, d) + 1)
    (hbound2 : n + 2 * C ≤ (q + 1) * (∑ d ∈ n.properDivisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let D := n.properDivisors
  let M := D.image (q * ·)
  have hDisDM : Disjoint D M := by
    apply Finset.disjoint_left.mpr
    intro x hx hxM
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxM
    exact hqn ((dvd_mul_right q y).trans (Nat.mem_properDivisors.mp hx).1)
  have hstepM : ∀ d ∈ M, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ M.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hfilt : (D.filter (· < w)).image (q * ·) ⊆ M.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y, hyD, rfl⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfilt
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ D, x) + 1 at hbound1
    change q * w ≤ q * G + q * ∑ x ∈ D.filter (· < w), x at hgw
    omega
  have hcov1 := cover_of_fresh_finset_steps hcover hDisDM hstepM
  have hsumM : ∑ x ∈ M, x = q * ∑ x ∈ D, x := by
    unfold M
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
  rw [hsumM] at hcov1
  have hn_not : n ∉ D ∪ M := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h => lt_irrefl n (Nat.mem_properDivisors.mp h).2, fun h => ?_⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact hqn ⟨y, hy.symm⟩
  have hstep_n : C + n ≤ ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + 1 := by
    change n + 2 * C ≤ (q + 1) * (∑ x ∈ D, x) + 1 at hbound2
    have : (q + 1) * (∑ x ∈ D, x) = (∑ x ∈ D, x) + q * ∑ x ∈ D, x := by ring
    omega
  have hcov2 := subsetSumIntervalInsert hn_not hcov1 hstep_n
  have hunion : insert n (D ∪ M) = (n * q).properDivisors := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, D, M]
    constructor
    · rintro (hx | ⟨hd, hlt⟩ | ⟨y, ⟨hy, hylt⟩, rfl⟩)
      · subst x; exact ⟨dvd_mul_right n q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn⟩
      · exact ⟨hd.trans (dvd_mul_right n q), hlt.trans (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn)⟩
      · exact ⟨mul_comm n q ▸ mul_dvd_mul_left q hy, mul_comm n q ▸ Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
    · rintro ⟨hdvd, hlt⟩
      by_cases hqx : q ∣ x
      · obtain ⟨y, rfl⟩ := hqx
        refine Or.inr (Or.inr ⟨y, ⟨?_, ?_⟩, rfl⟩)
        · exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (mul_comm n q ▸ hdvd)
        · exact (Nat.mul_lt_mul_left hq.pos).mp (mul_comm n q ▸ hlt)
      · have hcop := (hq.coprime_iff_not_dvd.mpr hqx).symm
        have hxn : x ∣ n := hcop.dvd_of_dvd_mul_right hdvd
        rcases eq_or_lt_of_le (Nat.le_of_dvd hn hxn) with hx | hxlt
        · exact Or.inl hx
        · exact Or.inr (Or.inl ⟨hxn, hxlt⟩)
  have hsum_eq : ∑ d ∈ (n * q).properDivisors, d = (∑ x ∈ D, x) + q * ∑ x ∈ D, x + n := by
    rw [← hunion, Finset.sum_insert hn_not, Finset.sum_union hDisDM, hsumM]
    ring
  rw [hunion] at hcov2
  have heq_hi : ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + n =
      (∑ d ∈ (n * q).properDivisors, d) - C := by
    rw [hsum_eq]
    omega
  rwa [heq_hi] at hcov2

lemma properDivisors_sum_mul_prime_ge {a q : ℕ} (hq : q.Prime) :
    q * (∑ d ∈ a.properDivisors, d) ≤ ∑ d ∈ (a * q).properDivisors, d := by
  have himg : a.properDivisors.image (q * ·) ⊆ (a * q).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm a q]
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left q hdvd, Nat.mul_lt_mul_of_pos_left hlt hq.pos⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) himg
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
  exact hle

theorem cover_mul_smooth {u m C : ℕ} {bad : List ℕ} (hc : CoreCert u C bad)
    (hu_odd : Odd u) (hu3 : ¬ 3 ∣ u) (hu_sqf : Squarefree u)
    (hu_p61 : ∀ p, p.Prime → p ∣ u → p ≤ 61)
    (hm : 0 < m) (hprimes : ∀ q, q.Prime → q ∣ m → 5 ≤ q ∧ q ≤ 173000) :
    3 * (u * m) ≤ 5 * (∑ d ∈ (u * m).properDivisors, d) ∧
    Covered (u * m).properDivisors C ((∑ d ∈ (u * m).properDivisors, d) - C) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simpa using ⟨hc.s_ge, hc.covered⟩
    · set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm1
      have hqm : q ∣ m := Nat.minFac_dvd m
      set k := m / q
      have hqk_eq : q * k = m := Nat.mul_div_cancel' hqm
      have hk : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hkz, mul_zero] at hqk_eq
        exact hm.ne' hqk_eq.symm
      have hk_lt : k < m := by
        have := hq.one_lt
        rw [← hqk_eq]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right this hk
      have ⟨hq5, hq173000⟩ := hprimes q hq hqm
      have hprimes_k : ∀ p, p.Prime → p ∣ k → 5 ≤ p ∧ p ≤ 173000 :=
        fun p hp hpk => hprimes p hp (hqk_eq ▸ dvd_mul_of_dvd_right hpk q)
      obtain ⟨hs_a, hcov_a⟩ := ih k hk_lt hk hprimes_k
      set a := u * k
      have ha_pos : 0 < a := Nat.mul_pos (by have := hc.u_ge; omega) hk
      have ha_ge : 1616615 ≤ a := le_trans hc.u_ge (Nat.le_mul_of_pos_right u hk)
      have ha_odd : Odd a := by
        refine hu_odd.mul ?_
        rw [Nat.odd_iff]
        by_contra h2
        have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
        have := (hprimes_k 2 Nat.prime_two h2k).1
        omega
      have ha3 : ¬ 3 ∣ a := by
        intro h3a
        rcases Nat.prime_three.dvd_mul.mp h3a with h | h
        · exact hu3 h
        · have := (hprimes_k 3 Nat.prime_three h).1; omega
      have hgap : GapUpTo a 5 :=
        gapUpTo_five hc.u_ge hc.C_le (dvd_mul_right u k) ha_pos ha_odd ha3 hc.gap5_small hs_a hcov_a
      have haq_eq : u * m = a * q := by rw [← hqk_eq]; ring
      rw [haq_eq]
      have hs_aq : 3 * (a * q) ≤ 5 * ∑ d ∈ (a * q).properDivisors, d := by
        have hge := properDivisors_sum_mul_prime_ge (a := a) hq
        calc 3 * (a * q) = q * (3 * a) := by ring
          _ ≤ q * (5 * ∑ d ∈ a.properDivisors, d) := Nat.mul_le_mul_left q hs_a
          _ = 5 * (q * ∑ d ∈ a.properDivisors, d) := by ring
          _ ≤ 5 * ∑ d ∈ (a * q).properDivisors, d := Nat.mul_le_mul_left 5 hge
      refine ⟨hs_aq, ?_⟩
      by_cases hqa : q ∣ a
      · apply cover_raise_existing_prime ha_pos hq hqa hgap hcov_a
        have hu_dvd_a : u ∣ a := dvd_mul_right u k
        have hord_dvd : ordCompl[q] u ∣ ordCompl[q] a :=
          Nat.ordCompl_dvd_ordCompl_of_dvd hu_dvd_a q
        have hord_pos : 0 < ordCompl[q] a :=
          Nat.pos_of_ne_zero (Nat.ordCompl_pos q ha_pos.ne').ne'
        have hself_le : ordCompl[q] a ≤ ∑ d ∈ (ordCompl[q] a).divisors, d :=
          Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
            (Nat.mem_divisors_self _ hord_pos.ne')
        have hord_le : ordCompl[q] u ≤ ordCompl[q] a := Nat.le_of_dvd hord_pos hord_dvd
        have hC := hc.C_le
        have hu_ge := hc.u_ge
        by_cases hqu : q ∣ u
        · have hq61 : q ≤ 61 := hu_p61 q hq hqu
          have hval : u.factorization q ≤ 1 := by
            by_contra hgt
            have hsq : q * q ∣ u := by
              rw [← sq]
              exact (Nat.Prime.pow_dvd_iff_le_factorization hq (by omega)).mpr (by omega)
            exact hq.ne_one (Nat.isUnit_iff.mp (hu_sqf q hsq))
          have hproj : u = q ^ u.factorization q * ordCompl[q] u :=
            (Nat.ordProj_mul_ordCompl_eq_self u q).symm
          have hle_q : q ^ u.factorization q ≤ q := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hval with h0 | h1
            · rw [h0, pow_zero]; omega
            · rw [h1, pow_one]
          have hord_u_ge : 1616615 ≤ q * ordCompl[q] u := by
            calc 1616615 ≤ u := hu_ge
              _ = q ^ u.factorization q * ordCompl[q] u := hproj
              _ ≤ q * ordCompl[q] u := Nat.mul_le_mul_right _ hle_q
          nlinarith
        · have hval0 : u.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqu
          have hord_u_eq : ordCompl[q] u = u := by
            show u / q ^ u.factorization q = u
            rw [hval0, pow_zero, Nat.div_one]
          nlinarith
      · apply cover_mul_fresh_prime ha_pos hq hqa hgap hcov_a
        · have hC := hc.C_le; omega
        · have hC := hc.C_le; nlinarith



lemma smooth_prefix_divisor {r M : ℕ} (hr : 0 < r) (hM : 1 ≤ M)
    (hprimes : ∀ p, p.Prime → p ∣ r → p ≤ 173000) :
    ∃ r', r' ∣ r ∧ r' ≤ M ∧ (r' = r ∨ M < 173000 * r') := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨1, dvd_refl 1, hM, Or.inl rfl⟩
    · set p := r.minFac
      have hp : p.Prime := Nat.minFac_prime hr1
      have hpr : p ∣ r := Nat.minFac_dvd r
      set k := r / p
      have hpk : p * k = r := Nat.mul_div_cancel' hpr
      have hk : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hkz, mul_zero] at hpk
        exact hr.ne' hpk.symm
      have hk_lt : k < r := by
        rw [← hpk]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
      have hp227 : p ≤ 173000 := hprimes p hp hpr
      obtain ⟨r', hr'k, hr'le, hor⟩ :=
        ih k hk_lt hk (fun q hq hqk => hprimes q hq (hpk ▸ dvd_mul_of_dvd_right hqk p))
      rcases hor with rfl | hgt
      · by_cases hfit : r ≤ M
        · exact ⟨r, dvd_refl r, hfit, Or.inl rfl⟩
        · refine ⟨k, hpk ▸ dvd_mul_left k p, hr'le, Or.inr ?_⟩
          calc M < r := by omega
            _ = p * k := hpk.symm
            _ ≤ 173000 * k := Nat.mul_le_mul_right k hp227
      · exact ⟨r', hpk ▸ dvd_mul_of_dvd_right hr'k p, hr'le, Or.inr hgt⟩

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  omega

theorem pseudoperfect_of_excess_ge_C {n w u r q e C : ℕ}
    (hn_eq : n = w * q ^ e) (hw_eq : w = u * r)
    (hq : q.Prime) (hqw : ¬ q ∣ w) (hq41 : 41 ≤ q) (he : 1 ≤ e)
    (hu : 1616615 ≤ u) (hr : 0 < r) (hC : C ≤ 82)
    (hwin_mul : ∀ M r', 0 < r' → r' ≤ M → M ≤ u * r' → ∃ d, d ∣ u ∧ M ≤ d * r' ∧ d * r' ≤ 5 * M)
    (hprimes_r : ∀ p, p.Prime → p ∣ r → p ≤ 173000)
    (h2sig : 2 ∣ ∑ d ∈ w.divisors, d)
    (hs_ge : 3 * w ≤ 5 * (∑ d ∈ w.properDivisors, d))
    (hcov : Covered w.properDivisors C ((∑ d ∈ w.properDivisors, d) - C))
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_ge : C ≤ ∑ d ∈ n.divisors, d - 2 * n) :
    n.Pseudoperfect := by
  have hw_pos : 0 < w := by rw [hw_eq]; exact Nat.mul_pos (by omega) hr
  have hw_ge : 1616615 ≤ w := by rw [hw_eq]; exact le_trans hu (Nat.le_mul_of_pos_right u hr)
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hw_pos hqe_pos
  have hw_lt_n : w < n := by
    rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqe_gt1 hw_pos
  have hw_dvd_n : w ∣ n := hn_eq ▸ dvd_mul_right w (q ^ e)
  have hw_pdiv : w ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hw_dvd_n, hw_lt_n⟩
  have hw_sub : w.properDivisors ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hd1.trans hw_dvd_n, hd2.trans hw_lt_n⟩
  set s := ∑ d ∈ w.properDivisors, d
  set sw := ∑ d ∈ w.divisors, d
  have hsw_eq : sw = s + w := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hw_def : sw < 2 * w := by
    have hd := hprim w hw_pdiv
    unfold Nat.Deficient at hd
    omega
  set D := 2 * w - sw
  have hD_even : 2 ∣ D := by
    obtain ⟨k, hk⟩ := h2sig
    exact ⟨w - k, by omega⟩
  have hD_ge2 : 2 ≤ D := by
    obtain ⟨k, hk⟩ := hD_even
    omega
  set m := w * q ^ (e - 1)
  have hm_mul : m * q = n := by
    rw [hn_eq]
    have : q ^ (e - 1) * q = q ^ e := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    calc w * q ^ (e - 1) * q = w * (q ^ (e - 1) * q) := by ring
      _ = w * q ^ e := by rw [this]
  have hm_pdiv : m ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨q, hm_mul.symm⟩, ?_⟩
    have hm_pos : 0 < m := Nat.mul_pos hw_pos (pow_pos hq.pos _)
    rw [← hm_mul]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm_pos
  have hcop_wq : Nat.Coprime w (q ^ e) :=
    ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
  have hcop_wqe1 : Nat.Coprime w (q ^ (e - 1)) :=
    ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right (e - 1)
  have hsig_n : ∑ d ∈ n.divisors, d = sw * sigma 1 (q ^ e) := by
    dsimp only [sw]
    rw [← sigma_one_apply, ← sigma_one_apply, hn_eq,
      isMultiplicative_sigma.map_mul_of_coprime hcop_wq]
  have hsig_m : ∑ d ∈ m.divisors, d = sw * sigma 1 (q ^ (e - 1)) := by
    dsimp only [sw]
    rw [← sigma_one_apply, ← sigma_one_apply]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_wqe1
  have hsig_q_rec : sigma 1 (q ^ e) = 1 + q * sigma 1 (q ^ (e - 1)) := by
    have he1 : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
    conv_lhs => rw [he1]
    rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
      Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
  have hsig_split : ∑ d ∈ n.divisors, d = sw + q * ∑ d ∈ m.divisors, d := by
    rw [hsig_n, hsig_m, hsig_q_rec]
    ring
  have hm_def : ∑ d ∈ m.divisors, d < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    have hmt : ∑ d ∈ m.divisors, d = ∑ d ∈ m.properDivisors, d + m :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    omega
  have hm_even : 2 ∣ ∑ d ∈ m.divisors, d := by
    rw [hsig_m]
    exact dvd_mul_of_dvd_left h2sig _
  have hm_gap : 2 ≤ 2 * m - ∑ d ∈ m.divisors, d := by
    obtain ⟨k, hk⟩ := hm_even
    omega
  set E := ∑ d ∈ n.divisors, d - 2 * n
  have hE_ub : E + 2 * q ≤ sw := by
    have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    have h2n : 2 * n = q * (2 * m) := by rw [← hm_mul]; ring
    have hq2 : 2 * q + q * ∑ d ∈ m.divisors, d ≤ q * (2 * m) := by
      have h1 : q * (2 + ∑ d ∈ m.divisors, d) ≤ q * (2 * m) := Nat.mul_le_mul_left q (by omega)
      linarith only [h1]
    dsimp only [E]
    rw [hsig_split, h2n] at hab ⊢
    omega
  have hDq : D * q < 2 * w := by
    have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    rw [hsig_n, hn_eq] at hab
    have hqp1 := sigma_prime_pow_mul_pred_add_one hq e
    have hmul : 2 * w * q ^ e * (q - 1) < sw * (sigma 1 (q ^ e) * (q - 1)) := by
      have h1 : 2 * (w * q ^ e) * (q - 1) < sw * sigma 1 (q ^ e) * (q - 1) :=
        Nat.mul_lt_mul_of_pos_right hab (by have := hq.two_le; omega)
      linarith only [h1]
    have hlt2 : 2 * w * (q - 1) * q ^ e < sw * q * q ^ e := by
      calc 2 * w * (q - 1) * q ^ e = 2 * w * q ^ e * (q - 1) := by ring
        _ < sw * (sigma 1 (q ^ e) * (q - 1)) := hmul
        _ ≤ sw * q ^ (e + 1) := Nat.mul_le_mul_left sw (by omega)
        _ = sw * q * q ^ e := by rw [pow_succ]; ring
    have hlt3 : 2 * w * (q - 1) < sw * q := (Nat.mul_lt_mul_right hqe_pos).mp hlt2
    have hq1 : 1 ≤ q := hq.one_lt.le
    dsimp only [D]
    zify [hq1, hw_def.le] at hlt3 ⊢
    nlinarith only [hlt3]
  by_cases h1 : E ≤ s - C
  · obtain ⟨t, ht, hsum⟩ := hcov E hE_ge h1
    exact pseudoperfect_of_excess_subset ha (ht.trans hw_sub) hsum
  by_cases h2 : w + C ≤ E
  · have hlo : C ≤ E - w := by omega
    have hhi : E - w ≤ s - C := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (E - w) hlo hhi
    have hw_not_t : w ∉ t := fun hm => lt_irrefl w (Nat.mem_properDivisors.mp (ht hm)).2
    refine pseudoperfect_of_excess_subset ha
      (Finset.insert_subset hw_pdiv (ht.trans hw_sub)) ?_
    rw [Finset.sum_insert hw_not_t, hsum]
    omega
  by_cases h3a : s - 2 * C + 1 < q
  · have h4q : 2 * w < 4 * q := by omega
    have hD2 : D = 2 := by
      have : D < 4 := by nlinarith only [hDq, h4q]
      obtain ⟨k, hk⟩ := hD_even
      omega
    have hE_small : E < 4 * C := by omega
    omega
  by_cases h3b : D + 2 * C ≤ q
  · have hq_not : q ∉ w.properDivisors := fun hm => hqw (Nat.mem_properDivisors.mp hm).1
    have hq_pdiv : q ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) w, ?_⟩
      have hq_le_qe : q ≤ q ^ e := by
        simpa only [pow_one] using Nat.pow_le_pow_right hq.pos he
      have hw1 : 1 < w := by omega
      calc q ≤ q ^ e := hq_le_qe
        _ = 1 * q ^ e := (one_mul _).symm
        _ < w * q ^ e := Nat.mul_lt_mul_of_pos_right hw1 hqe_pos
        _ = n := hn_eq.symm
    have hcov_q := subsetSumIntervalInsert hq_not hcov (by omega)
    obtain ⟨t, ht, hsum⟩ := hcov_q E hE_ge (by omega)
    exact pseudoperfect_of_excess_subset ha
      (ht.trans (Finset.insert_subset hq_pdiv hw_sub)) hsum
  · have h41D : 41 * D < 2 * w := by nlinarith only [hDq, hq41]
    have h2q_le_w : 2 * q ≤ w := by omega
    obtain ⟨r', hr'r, hr'le, hor⟩ := smooth_prefix_divisor hr (by omega : 1 ≤ 2 * q) hprimes_r
    have hr'pos : 0 < r' := Nat.pos_of_dvd_of_pos hr'r hr
    have h2q_le_ur' : 2 * q ≤ u * r' := by
      rcases hor with rfl | hgt
      · rwa [← hw_eq]
      · calc 2 * q ≤ 173000 * r' := by omega
          _ ≤ u * r' := Nat.mul_le_mul_right r' (by omega)
    obtain ⟨u', hu'u, hlo_d, hhi_d⟩ := hwin_mul (2 * q) r' hr'pos hr'le h2q_le_ur'
    set d' := u' * r'
    have hd'w : d' ∣ w := hw_eq ▸ mul_dvd_mul hu'u hr'r
    set v := w / d'
    have hvd' : v * d' = w := Nat.div_mul_cancel hd'w
    set x := q * v
    have hx_not : x ∉ w.properDivisors := fun hm =>
      hqw ((dvd_mul_right q v).trans (Nat.mem_properDivisors.mp hm).1)
    have hx_pdiv : x ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · rw [hn_eq]
        have hv_dvd : v ∣ w := ⟨d', hvd'.symm⟩
        have hq_dvd : q ∣ q ^ e := dvd_pow_self q (by omega)
        dsimp only [x]
        rw [mul_comm q v]
        exact mul_dvd_mul hv_dvd hq_dvd
      · have hx_lt_w : x < w := by
          have hv_pos : 0 < v := by
            by_contra hv0
            have hvz : v = 0 := Nat.eq_zero_of_not_pos hv0
            rw [hvz, zero_mul] at hvd'
            omega
          calc x = q * v := rfl
            _ < d' * v := Nat.mul_lt_mul_of_pos_right (by omega) hv_pos
            _ = w := by rw [mul_comm, hvd']
        exact hx_lt_w.trans hw_lt_n
    have h2x_le_w : 2 * x ≤ w := by
      calc 2 * x = (2 * q) * v := by ring
        _ ≤ d' * v := Nat.mul_le_mul_right v hlo_d
        _ = w := by rw [mul_comm, hvd']
    have hw_le_10x : w ≤ 10 * x := by
      calc w = d' * v := by rw [mul_comm, hvd']
        _ ≤ (5 * (2 * q)) * v := Nat.mul_le_mul_right v hhi_d
        _ = 10 * x := by ring
    have hcov_x := subsetSumIntervalInsert hx_not hcov (by omega)
    obtain ⟨t, ht, hsum⟩ := hcov_x E hE_ge (by omega)
    exact pseudoperfect_of_excess_subset ha
      (ht.trans (Finset.insert_subset hx_pdiv hw_sub)) hsum


lemma pseudoperfect_of_E50_dvd25 {n : ℕ}
    (ha : n.Abundant) (hn100 : 100 < n)
    (hE : ∑ d ∈ n.divisors, d - 2 * n = 50)
    (h25 : 25 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h1317 : 13 ∣ n ∨ 17 ∣ n) :
    n.Pseudoperfect := by
  rcases h1317 with h13 | h17
  · refine pseudoperfect_of_excess_subset ha (t := ({1, 11, 13, 25} : Finset ℕ)) ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h11, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h13, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h25, by linarith⟩
    · rw [hE]; decide
  · refine pseudoperfect_of_excess_subset ha (t := ({1, 7, 17, 25} : Finset ℕ)) ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h7, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h17, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h25, by linarith⟩
    · rw [hE]; decide

def isPrimeSmallAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeSmallAux n (d + 2) fuel

def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else isPrimeSmallAux n 5 10

lemma isPrimeSmallAux_sound : ∀ {fuel n d : ℕ},
    n.Prime → 2 ≤ d → isPrimeSmallAux n d fuel = true
  | 0, _, _, _, _ => rfl
  | fuel + 1, n, d, hn, hd => by
    simp only [isPrimeSmallAux]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hn.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith
    · exact isPrimeSmallAux_sound hn (by omega)

lemma isPrimeFast_of_prime {p : ℕ} (hp : p.Prime) : isPrimeFast p = true := by
  simp only [isPrimeFast]
  split_ifs with h1 h2 h3
  · have := hp.two_le; omega
  · rfl
  · exfalso
    simp only [Bool.or_eq_true, beq_iff_eq] at h2 h3
    rcases h3 with h3a | h3b
    · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h3a
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
      exact h2 (Or.inl this.symm)
    · have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3b
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
      exact h2 (Or.inr this.symm)
  · exact isPrimeSmallAux_sound hp (by omega)

abbrev nle (a b : ℕ) : Bool := Nat.ble a b
abbrev nlt (a b : ℕ) : Bool := Nat.ble (a + 1) b
abbrev neq (a b : ℕ) : Bool := Nat.beq a b

@[simp] lemma nle_eq_true (a b : ℕ) : nle a b = true ↔ a ≤ b := by simp [nle, Nat.ble_eq]
@[simp] lemma nlt_eq_true (a b : ℕ) : nlt a b = true ↔ a < b := by simp [nlt, Nat.ble_eq]
@[simp] lemma neq_eq_true (a b : ℕ) : neq a b = true ↔ a = b := by simp [neq, Nat.beq_eq]
@[simp] lemma nle_eq_false (a b : ℕ) : nle a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, nle_eq_true]; omega
@[simp] lemma nlt_eq_false (a b : ℕ) : nlt a b = false ↔ b ≤ a := by
  rw [← Bool.not_eq_true, nlt_eq_true]; omega
@[simp] lemma neq_eq_false (a b : ℕ) : neq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, neq_eq_true]

def primes734 : List ℕ := [
   5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
   563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
   677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821,
   823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
   967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
   1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231,
   1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399,
   1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531,
   1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667,
   1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831,
   1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997,
   1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137,
   2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297,
   2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441,
   2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633,
   2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753,
   2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917,
   2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089,
   3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271,
   3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449,
   3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583,
   3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739,
   3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917,
   3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079,
   4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243,
   4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423,
   4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597,
   4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783,
   4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951,
   4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101,
   5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297,
   5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471,
   5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573]

def hasSmallDiv (k : ℕ) : Bool :=
  (neq (k % 2) 0 && nlt 2 k) || (neq (k % 3) 0 && nlt 3 k) ||
  (neq (k % 5) 0 && nlt 5 k) || (neq (k % 7) 0 && nlt 7 k) ||
  (neq (k % 11) 0 && nlt 11 k) || (neq (k % 13) 0 && nlt 13 k) ||
  (neq (k % 17) 0 && nlt 17 k) || (neq (k % 19) 0 && nlt 19 k) ||
  (neq (k % 23) 0 && nlt 23 k) || (neq (k % 29) 0 && nlt 29 k) ||
  (neq (k % 31) 0 && nlt 31 k) || (neq (k % 37) 0 && nlt 37 k) ||
  (neq (k % 41) 0 && nlt 41 k) || (neq (k % 43) 0 && nlt 43 k) ||
  (neq (k % 47) 0 && nlt 47 k) || (neq (k % 53) 0 && nlt 53 k) ||
  (neq (k % 59) 0 && nlt 59 k) || (neq (k % 61) 0 && nlt 61 k) ||
  (neq (k % 67) 0 && nlt 67 k) || (neq (k % 71) 0 && nlt 71 k) ||
  (neq (k % 73) 0 && nlt 73 k)

def allCompGap (a b : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if nle b a then true
    else hasSmallDiv a && allCompGap (a + 1) b fuel

def chainSmall : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => nlt a b && allCompGap (a + 1) b (b - a) && chainSmall (b :: rest)

set_option maxRecDepth 8000 in
theorem primes734_chain : chainSmall primes734 = true := by decide +kernel

theorem primes734_head : primes734.head? = some 5 := by decide
theorem primes734_last : primes734.getLastD 0 = 5573 := by decide +kernel
theorem primes734_le_5573 : ∀ x ∈ primes734, x ≤ 5573 := by decide +kernel

lemma not_prime_of_hasSmallDiv {k : ℕ} (h : hasSmallDiv k = true) : ¬ k.Prime := by
  intro hp
  have aux : ∀ d, 2 ≤ d → k % d = 0 → d < k → False := by
    intro d hd2 hmod hlt
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega
  simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, neq_eq_true, nlt_eq_true] at h
  rcases h with ((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals exact aux _ (by omega) h.1 h.2

lemma allCompGap_sound : ∀ {fuel a b p : ℕ},
    allCompGap a b fuel = true → b - a ≤ fuel → a ≤ p → p < b → p.Prime → False
  | 0, _, _, _, _, hfuel, _, _, _ => by omega
  | fuel + 1, a, b, p, hchk, hfuel, hap, hpb, hp => by
    simp only [allCompGap] at hchk
    split_ifs at hchk with hba
    · simp only [nle_eq_true] at hba; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hpa : p = a
      · subst hpa; exact not_prime_of_hasSmallDiv hchk.1 hp
      · exact allCompGap_sound hchk.2 (by omega) (by omega) hpb hp

lemma chainSmall_pairwise : ∀ {l : List ℕ}, chainSmall l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [chainSmall, Bool.and_eq_true, nlt_eq_true] at h
    have ih := chainSmall_pairwise h.2
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1.1
    · exact lt_trans h.1.1 ((List.pairwise_cons.mp ih).1 x hx')

lemma chainSmall_mem : ∀ {l : List ℕ} {a p : ℕ},
    chainSmall (a :: l) = true → a ≤ p → p ≤ (a :: l).getLastD 0 → p.Prime → p ∈ a :: l
  | [], a, p, _, hap, hpa, _ => by
    simp at hpa
    have : p = a := by omega
    simp [this]
  | b :: rest, a, p, hch, hap, hlast, hp => by
    simp only [chainSmall, Bool.and_eq_true, nlt_eq_true] at hch
    by_cases hpa : p = a
    · simp [hpa]
    · by_cases hpb : p < b
      · exfalso
        exact allCompGap_sound hch.1.2 (by omega) (by omega) hpb hp
      · have hlast' : (a :: b :: rest).getLastD 0 = (b :: rest).getLastD 0 := rfl
        rw [hlast'] at hlast
        exact List.mem_cons_of_mem a (chainSmall_mem hch.2 (by omega) hlast hp)

lemma primes734_pairwise : primes734.Pairwise (· < ·) := chainSmall_pairwise primes734_chain

lemma mem_primes734_of_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hhi : p ≤ 5573) :
    p ∈ primes734 := by
  have hcons : primes734 = 5 :: primes734.tail := by
    cases h : primes734 with
    | nil => have hh := primes734_head; rw [h] at hh; simp at hh
    | cons a as =>
      have hh := primes734_head; rw [h] at hh; simp at hh; subst hh; rfl
  rw [hcons]
  apply chainSmall_mem (hcons ▸ primes734_chain) h5 _ hp
  rw [← hcons, primes734_last]
  exact hhi

lemma pairwise_dropWhile {l : List ℕ} {pred : ℕ → Bool}
    (hpw : l.Pairwise (· < ·)) : (l.dropWhile pred).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.dropWhile]
    split
    · exact ih (List.pairwise_cons.mp hpw).2
    · exact hpw

lemma mem_dropWhile_of_gt {l : List ℕ} {c p : ℕ}
    (hpw : l.Pairwise (· < ·)) (hmem : p ∈ l) (hgt : c < p) :
    p ∈ l.dropWhile (fun x => nle x c) := by
  induction l with
  | nil => simp at hmem
  | cons a as ih =>
    simp only [List.dropWhile]
    split
    · rename_i hle
      simp only [nle_eq_true] at hle
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · exact ih (List.pairwise_cons.mp hpw).2 hmem'
    · exact hmem

def skipTo (lo : ℕ) : List ℕ → List ℕ
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    if nlt h lo then skipTo lo rest
    else a :: b :: c :: d :: e :: f :: g :: h :: rest
  | xs => xs

lemma mem_of_mem_skipTo {lo x : ℕ} : ∀ {xs : List ℕ}, x ∈ skipTo lo xs → x ∈ xs
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, hx => by
    simp only [skipTo] at hx
    split_ifs at hx
    · have ih := mem_of_mem_skipTo hx
      simp [ih]
    · exact hx
  | [], hx => hx
  | [_], hx => hx
  | [_, _], hx => hx
  | [_, _, _], hx => hx
  | [_, _, _, _], hx => hx
  | [_, _, _, _, _], hx => hx
  | [_, _, _, _, _, _], hx => hx
  | [_, _, _, _, _, _, _], hx => hx

lemma pairwise_skipTo {lo : ℕ} : ∀ {xs : List ℕ},
    xs.Pairwise (· < ·) → (skipTo lo xs).Pairwise (· < ·)
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, hpw => by
    simp only [skipTo]
    split_ifs
    · have hpw1 := (List.pairwise_cons.mp hpw).2
      have hpw2 := (List.pairwise_cons.mp hpw1).2
      have hpw3 := (List.pairwise_cons.mp hpw2).2
      have hpw4 := (List.pairwise_cons.mp hpw3).2
      have hpw5 := (List.pairwise_cons.mp hpw4).2
      have hpw6 := (List.pairwise_cons.mp hpw5).2
      have hpw7 := (List.pairwise_cons.mp hpw6).2
      have hpw8 := (List.pairwise_cons.mp hpw7).2
      exact pairwise_skipTo hpw8
    · exact hpw
  | [], hpw => hpw
  | [_], hpw => hpw
  | [_, _], hpw => hpw
  | [_, _, _], hpw => hpw
  | [_, _, _, _], hpw => hpw
  | [_, _, _, _, _], hpw => hpw
  | [_, _, _, _, _, _], hpw => hpw
  | [_, _, _, _, _, _, _], hpw => hpw

lemma mem_skipTo {lo p : ℕ} : ∀ {xs : List ℕ},
    xs.Pairwise (· < ·) → p ∈ xs → lo ≤ p → p ∈ skipTo lo xs
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, hpw, hmem, hlo => by
    simp only [skipTo]
    split_ifs with hh
    · simp only [nlt_eq_true] at hh
      have hpw1 := List.pairwise_cons.mp hpw
      have hpw2 := List.pairwise_cons.mp hpw1.2
      have hpw3 := List.pairwise_cons.mp hpw2.2
      have hpw4 := List.pairwise_cons.mp hpw3.2
      have hpw5 := List.pairwise_cons.mp hpw4.2
      have hpw6 := List.pairwise_cons.mp hpw5.2
      have hpw7 := List.pairwise_cons.mp hpw6.2
      have hpw8 := List.pairwise_cons.mp hpw7.2
      have hmem_rest : p ∈ rest := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
        · have := hpw1.1 h (by simp); omega
        · have := hpw2.1 h (by simp); omega
        · have := hpw3.1 h (by simp); omega
        · have := hpw4.1 h (by simp); omega
        · have := hpw5.1 h (by simp); omega
        · have := hpw6.1 h (by simp); omega
        · have := hpw7.1 h (by simp); omega
        · omega
        · exact hr
      exact mem_skipTo hpw8.2 hmem_rest hlo
    · exact hmem
  | [], _, hmem, _ => hmem
  | [_], _, hmem, _ => hmem
  | [_, _], _, hmem, _ => hmem
  | [_, _, _], _, hmem, _ => hmem
  | [_, _, _, _], _, hmem, _ => hmem
  | [_, _, _, _, _], _, hmem, _ => hmem
  | [_, _, _, _, _, _], _, hmem, _ => hmem
  | [_, _, _, _, _, _, _], _, hmem, _ => hmem

def fast8 (n : ℕ) : Bool :=
  !neq (n % 2) 0 && !neq (n % 3) 0 && !neq (n % 5) 0 && !neq (n % 7) 0 &&
  !neq (n % 11) 0 && !neq (n % 13) 0 && !neq (n % 17) 0 && !neq (n % 19) 0 && !neq (n % 23) 0

lemma fast8_of_prime {p : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) : fast8 p = true := by
  have nd : ∀ d, 2 ≤ d → d < p → p % d ≠ 0 := by
    intro d hd2 hdp h0
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega
  simp only [fast8, Bool.and_eq_true, Bool.not_eq_true', neq_eq_false]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨nd 2 (by omega) (by omega), nd 3 (by omega) (by omega)⟩,
    nd 5 (by omega) (by omega)⟩, nd 7 (by omega) (by omega)⟩,
    nd 11 (by omega) (by omega)⟩, nd 13 (by omega) (by omega)⟩,
    nd 17 (by omega) (by omega)⟩, nd 19 (by omega) (by omega)⟩,
    nd 23 (by omega) (by omega)⟩

def checkE2Range (w s D E q : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if nle LIMIT (w * q * q) then true
    else if nle (2 * w) (D * q) then true
    else
      let Ac := 2 * w - D * q
      let rhs := s + E * (q - 1)
      if neq (rhs % (Ac * q * q)) 0 then false
      else checkE2Range w s D E (q + 1) fuel

def checkLeaf (w s p9 p10_min E : ℕ) : Bool :=
  if nle (2 * w) s then true
  else
    let D := 2 * w - s
    if nle (2 * w) (D * p10_min) then true
    else
      let e1Bad :=
        nlt E s && neq ((s - E) % D) 0 &&
          let q := (s - E) / D
          nlt p9 q && nlt (w * q) LIMIT && fast8 q
      if e1Bad then false
      else if nle LIMIT (w * p10_min * p10_min) then true
      else
        let num := 2 * w * p10_min * p10_min - s
        let den := D * p10_min * p10_min + E
        let lo := max p10_min ((num + den - 1) / den)
        checkE2Range w s D E lo 30

def forbOk : List ℕ → ℕ → Bool
  | [], _ => true
  | q :: qs, sp => if neq (sp % q) 0 then false else forbOk qs sp

lemma forbOk_eq_true {forb : List ℕ} {sp : ℕ} :
    forbOk forb sp = true ↔ ∀ q ∈ forb, sp % q ≠ 0 := by
  induction forb with
  | nil => simp [forbOk]
  | cons q qs ih =>
    simp only [forbOk, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · simp only [neq_eq_true] at h; simp [h]
    · simp only [neq_eq_true] at h; simp [h, ih]

def checkP9ExpLoop (v sv p9 E : ℕ) (forb : List ℕ) (max5 pw sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if nle LIMIT (v * pw * (p9 + 2)) then true
    else
      let w := v * pw
      let sw := sv * sp
      if nle (2 * w) sw then true
      else
        let okCur :=
          if forbOk forb sp &&
             (neq (E % p9) 0 || !neq (sv % p9) 0) &&
             (neq max5 0 || !neq (sw % max5) 0) &&
             nlt (2 * w * (p9 + 1)) (sw * (p9 + 2)) then
            checkLeaf w sw p9 (p9 + 2) E
          else true
        if !okCur then false
        else checkP9ExpLoop v sv p9 E forb max5 (pw * p9) (sp * p9 + 1) fuel

def checkP9ListOnly1 (v sv Dv lo b E : ℕ) (dynForb : List ℕ) (max5 : ℕ) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    if nlt p lo then checkP9ListOnly1 v sv Dv lo b E dynForb max5 rest
    else if nlt b p || nle LIMIT (v * p * (p + 2)) then true
    else
      let okCur :=
        if forbOk dynForb (p + 1) then
          let sw := sv * (p + 1)
          if neq max5 0 || !neq (sw % max5) 0 then
            let D := Dv * p - sv
            if nlt 0 D && nlt E sw && neq ((sw - E) % D) 0 then
              let q := (sw - E) / D
              !(nlt p q && nlt (v * p * q) LIMIT && fast8 q)
            else true
          else true
        else true
      if !okCur then false
      else checkP9ListOnly1 v sv Dv lo b E dynForb max5 rest

def checkP9ListGen (v sv lo b E : ℕ) (forb : List ℕ) (max5 : ℕ) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    if nlt p lo then checkP9ListGen v sv lo b E forb max5 rest
    else if nlt b p || nle LIMIT (v * p * (p + 2)) then true
    else
      if checkP9ExpLoop v sv p E forb max5 p (p + 1) 16 then
        checkP9ListGen v sv lo b E forb max5 rest
      else false

def checkLeaf9 (p9only1 p9gen : List ℕ) (v sv p9_min E : ℕ) (forb0 dynForb : List ℕ) (max5 : ℕ) : Bool :=
  if nle (2 * v) sv then true
  else
    let Dv := 2 * v - sv
    let lo := max p9_min (sv / Dv + 1)
    let b1 := (4 * v - 1) / Dv
    let b2 := (LIMIT - 1) / (v * lo)
    let b := min b1 b2
    if nlt b lo then true
    else if nle LIMIT (v * lo * lo * (lo + 2)) then
      checkP9ListOnly1 v sv Dv lo b E dynForb max5 (skipTo lo p9only1)
    else
      checkP9ListGen v sv lo b E (forb0 ++ dynForb) max5 (skipTo lo p9gen)

def tailProd : List ℕ → ℕ → ℕ
  | _, 0 => 1
  | [], _ => 1
  | p :: ps, k + 1 => p * tailProd ps k

def tailPred : List ℕ → ℕ → ℕ
  | _, 0 => 1
  | [], _ => 1
  | p :: ps, k + 1 => (p - 1) * tailPred ps k

def hasLen : List ℕ → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | _ :: xs, k + 1 => hasLen xs k

lemma hasLen_eq_true : ∀ {xs : List ℕ} {k : ℕ}, hasLen xs k = true ↔ k ≤ xs.length
  | _, 0 => by simp [hasLen]
  | [], _ + 1 => by simp [hasLen]
  | _ :: xs, k + 1 => by simp [hasLen, hasLen_eq_true]

def listProd : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * listProd ps

def listPred : List ℕ → ℕ
  | [] => 1
  | p :: ps => (p - 1) * listPred ps

lemma listProd_eq : ∀ (l : List ℕ), listProd l = l.prod
  | [] => rfl
  | p :: ps => by simp [listProd, listProd_eq ps]

lemma listPred_eq : ∀ (l : List ℕ), listPred l = (l.map (· - 1)).prod
  | [] => rfl
  | p :: ps => by simp [listPred, listPred_eq ps]

lemma tailProd_eq : ∀ (l : List ℕ) (k : ℕ), tailProd l k = (l.take k).prod
  | _, 0 => by simp [tailProd]
  | [], _ + 1 => rfl
  | p :: ps, k + 1 => by simp [tailProd, tailProd_eq ps k]

lemma tailPred_eq : ∀ (l : List ℕ) (k : ℕ), tailPred l k = ((l.take k).map (· - 1)).prod
  | _, 0 => by simp [tailPred]
  | [], _ + 1 => rfl
  | p :: ps, k + 1 => by simp [tailPred, tailPred_eq ps k]

def dfsExpLoop (w s p E : ℕ) (forb0 dynForb : List ℕ) (max5 rmp rmd pw sp : ℕ)
    (cont : ℕ → ℕ → List ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if nle LIMIT (w * pw * rmp) then true
    else
      let nw := w * pw
      let ns := s * sp
      if nle (2 * nw) ns then true
      else
        let ok :=
          if forbOk forb0 sp && forbOk dynForb sp && (neq max5 0 || !neq (ns % max5) 0) &&
             nlt (2 * nw * rmd) (ns * rmp) then
            cont nw ns dynForb max5
          else true
        if !ok then false
        else dfsExpLoop w s p E forb0 dynForb max5 rmp rmd (pw * p) (sp * p + 1) cont fuel

def dfsStep (k : ℕ) (w s E : ℕ) (forb0 dynForb : List ℕ) (max5 : ℕ)
    (nextFn : List ℕ → ℕ → ℕ → List ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    if !hasLen rest k then false
    else
      let rmp := tailProd rest k
      let rmd := tailPred rest k
      let mp := p * rmp
      let md := (p - 1) * rmd
      if nle LIMIT (w * mp) || nle (s * mp) (2 * w * md) then true
      else
        let pForb := !neq (E % p) 0
        let ok :=
          if pForb && neq (s % p) 0 then true
          else
            let newDyn := if pForb then p :: dynForb else dynForb
            dfsExpLoop w s p E forb0 newDyn max5 rmp rmd p (p + 1) (nextFn rest) 16
        if !ok then false
        else dfsStep k w s E forb0 dynForb max5 nextFn rest

def dfsP8 (p9only1 p9gen avail : List ℕ) (w s E : ℕ) (forb0 dynForb : List ℕ) (max5 : ℕ) : Bool :=
  dfsStep 2 w s E forb0 dynForb max5
    (fun rest nw ns fb m5 =>
      match rest with
      | [] => false
      | pMin :: _ => checkLeaf9 p9only1 p9gen nw ns pMin E forb0 fb m5)
    avail

def dfsP7 (p9only1 p9gen avail : List ℕ) (w s E : ℕ) (forb0 dynForb : List ℕ) (max5 : ℕ) : Bool :=
  dfsStep 3 w s E forb0 dynForb max5 (fun rest nw ns fb m5 => dfsP8 p9only1 p9gen rest nw ns E forb0 fb m5) avail

def dfsP6 (p9only1 p9gen avail : List ℕ) (w s E : ℕ) (forb0 dynForb : List ℕ) (max5 : ℕ) : Bool :=
  dfsStep 4 w s E forb0 dynForb max5 (fun rest nw ns fb m5 => dfsP7 p9only1 p9gen rest nw ns E forb0 fb m5) avail

def dfsFixedExp (w s p E : ℕ) (forb0 : List ℕ) (max5 rmp rmd pw sp e : ℕ)
    (isFirst : Bool) (cont : ℕ → ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if isFirst && neq E 50 && nle 2 e then true
    else if nle LIMIT (w * pw * rmp) then true
    else
      let nw := w * pw
      let ns := s * sp
      if nle (2 * nw) ns then true
      else
        let m5 := if isFirst && neq E 10 && nle 2 e then 25 else max5
        let ok :=
          if forbOk forb0 sp && (neq m5 0 || !neq (ns % m5) 0) &&
             nlt (2 * nw * rmd) (ns * rmp) then
            cont nw ns m5
          else true
        if !ok then false
        else dfsFixedExp w s p E forb0 max5 rmp rmd (pw * p) (sp * p + 1) (e + 1) isFirst cont fuel

def dfsFixed (p9only1 p9gen : List ℕ) : List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → Bool → Bool
  | [], avail, w, s, E, forb0, max5, _ => dfsP6 p9only1 p9gen avail w s E forb0 [] max5
  | p :: rest, avail, w, s, E, forb0, max5, isFirst =>
    let pForb := !neq (E % p) 0
    if pForb && neq (s % p) 0 then true
    else
      let rmp := listProd rest * tailProd avail 5
      let rmd := listPred rest * tailPred avail 5
      dfsFixedExp w s p E forb0 max5 rmp rmd p (p + 1) 1 isFirst
        (fun nw ns m5 => dfsFixed p9only1 p9gen rest avail nw ns E forb0 m5 false) 16

def checkCoreE (ps : List ℕ) (E : ℕ) : Bool :=
  let lastP := ps.getLastD 0
  let avail := primes144.dropWhile (fun x => nle x lastP)
  let forb0 := ps.filter (fun q => !neq (E % q) 0)
  let p9gen := primes734.dropWhile (fun x => nle x lastP)
  let p9only1 := p9gen.filter (fun p => forbOk forb0 (p + 1))
  dfsFixed p9only1 p9gen ps avail 1 1 E forb0 0 true

lemma sigma_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [← pow_one p, sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, Nat.add_comm]

lemma sigma_prime_pow_succ {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ (k + 1)) = sigma 1 (p ^ k) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp only [pow_succ]

lemma checkE2Range_sound : ∀ {fuel w s D E q_cur q e : ℕ},
    checkE2Range w s D E q_cur fuel = true →
    1 ≤ q → 2 ≤ e → q_cur ≤ q →
    w * q ^ e < LIMIT →
    D * q < 2 * w →
    (2 * w - D * q) * q ^ e = s + E * (q - 1) →
    False
  | 0, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _ => by simp [checkE2Range] at hchk
  | fuel + 1, w, s, D, E, q_cur, q, e, hchk, hq1, he, hle, hlim, hDq, heq => by
    simp only [checkE2Range] at hchk
    split_ifs at hchk with h1 h2 h3
    · simp only [nle_eq_true] at h1
      have hq2 : q_cur * q_cur ≤ q ^ e := by
        calc q_cur * q_cur ≤ q * q := Nat.mul_le_mul hle hle
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
      have : w * q_cur * q_cur ≤ w * q ^ e := by
        calc w * q_cur * q_cur = w * (q_cur * q_cur) := by ring
          _ ≤ w * q ^ e := Nat.mul_le_mul_left w hq2
      omega
    · simp only [nle_eq_true] at h2
      have : D * q_cur ≤ D * q := Nat.mul_le_mul_left D hle
      omega
    · simp only [neq_eq_true] at h3
      by_cases hqq : q = q_cur
      · subst hqq
        have hq2_dvd : q * q ∣ q ^ e := by
          rw [← sq]
          exact pow_dvd_pow q he
        have hdvd : (2 * w - D * q) * q * q ∣ s + E * (q - 1) := by
          rw [← heq, mul_assoc]
          exact mul_dvd_mul_left (2 * w - D * q) hq2_dvd
        have hmod : (s + E * (q - 1)) % ((2 * w - D * q) * q * q) = 0 :=
          Nat.mod_eq_zero_of_dvd hdvd
        exact h3 hmod
      · exact checkE2Range_sound hchk hq1 he (by omega) hlim hDq heq

lemma key_e2_eq {w s q qe E : ℕ}
    (hq1 : 1 ≤ q) (hs : s ≤ 2 * w) (hDq : (2 * w - s) * q ≤ 2 * w)
    (h1 : s * (qe * q) = (2 * w * qe + E) * (q - 1) + s) :
    (2 * w - (2 * w - s) * q) * qe = s + E * (q - 1) := by
  zify [hq1, hs, hDq] at h1 ⊢
  ring_nf at h1 ⊢
  linarith

lemma lo_bound_e2 {w s D p2 q E : ℕ}
    (hDql : D * q ≤ 2 * w) (hs_le : s ≤ 2 * w * p2)
    (h1 : (2 * w - D * q) * p2 ≤ s + E * (q - 1))
    (h2 : E * (q - 1) ≤ E * q) :
    2 * w * p2 - s ≤ (D * p2 + E) * q := by
  zify [hDql, hs_le] at h1 h2 ⊢
  ring_nf at h1 h2 ⊢
  linarith

lemma checkLeaf_sound {n w p9 p10_min q e E : ℕ}
    (hchk : checkLeaf w (sigma 1 w) p9 p10_min E = true)
    (hn_eq : n = w * q ^ e) (hn_lim : n < LIMIT)
    (_hw_pos : 0 < w) (hq : q.Prime) (hqw : ¬ q ∣ w) (he : 1 ≤ e)
    (hp9q : p9 < q) (hp10q : p10_min ≤ q) (hp10_ge2 : 29 ≤ p10_min) (hE_pos : 0 < E)
    (hw_def : sigma 1 w < 2 * w)
    (hsig_n : sigma 1 n = 2 * n + E) : False := by
  set s := sigma 1 w
  have hcop : Nat.Coprime w (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
  have hsn : sigma 1 n = s * sigma 1 (q ^ e) := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hq1_lt : 2 * w * (q - 1) < s * q := by
    have h1 : 2 * w * q ^ e < s * sigma 1 (q ^ e) := by rw [← hsn, hsig_n, hn_eq]; linarith
    have hqp := sigma_prime_pow_mul_pred_add_one hq e
    have h2 : 2 * w * (q - 1) * q ^ e < s * q * q ^ e := by
      calc 2 * w * (q - 1) * q ^ e = (2 * w * q ^ e) * (q - 1) := by ring
        _ < (s * sigma 1 (q ^ e)) * (q - 1) := Nat.mul_lt_mul_of_pos_right h1 (by have := hq.two_le; omega)
        _ = s * (sigma 1 (q ^ e) * (q - 1)) := by ring
        _ ≤ s * q ^ (e + 1) := Nat.mul_le_mul_left s (by omega)
        _ = s * q * q ^ e := by rw [pow_succ]; ring
    exact (Nat.mul_lt_mul_right hqe_pos).mp h2
  have hp10_gt : 2 * w * (p10_min - 1) < s * p10_min := by
    have hstep : q * (p10_min - 1) ≤ (q - 1) * p10_min := by
      zify [show 1 ≤ p10_min by omega, show 1 ≤ q by omega]
      nlinarith
    have h1 : 2 * w * (p10_min - 1) * q < s * p10_min * q := by
      calc 2 * w * (p10_min - 1) * q = 2 * w * (q * (p10_min - 1)) := by ring
        _ ≤ 2 * w * ((q - 1) * p10_min) := Nat.mul_le_mul_left (2 * w) hstep
        _ = (2 * w * (q - 1)) * p10_min := by ring
        _ < (s * q) * p10_min := Nat.mul_lt_mul_of_pos_right hq1_lt (by omega)
        _ = s * p10_min * q := by ring
    exact (Nat.mul_lt_mul_right hq.pos).mp h1
  set D := 2 * w - s
  have hD_pos : 0 < D := by omega
  have hDp10 : D * p10_min < 2 * w := by
    dsimp only [D]
    zify [show 1 ≤ p10_min by omega, hw_def.le] at hp10_gt ⊢
    nlinarith
  simp only [checkLeaf] at hchk
  rw [if_neg (by simp only [nle_eq_true]; omega), if_neg (by simp only [nle_eq_true]; change ¬ 2 * w ≤ D * p10_min; omega)] at hchk
  have hDq : D * q < 2 * w := by
    dsimp only [D]
    zify [show 1 ≤ q by omega, hw_def.le] at hq1_lt ⊢
    nlinarith
  by_cases he1 : e = 1
  · subst he1
    have hsq1 : sigma 1 (q ^ 1) = q + 1 := by
      rw [pow_one, sigma_prime_pow_one hq]
    rw [hsn, hsq1, hn_eq, pow_one] at hsig_n
    have hDq_eq : D * q + E = s := by
      dsimp only [D]
      zify [hw_def.le] at hsig_n ⊢
      nlinarith
    have hsE : E < s := by nlinarith
    have hdiv_eq : (s - E) / D = q := by
      have : s - E = q * D := by rw [mul_comm q D]; omega
      rw [this, Nat.mul_div_cancel _ hD_pos]
    have hmod_eq : (s - E) % D = 0 := by
      have : s - E = q * D := by rw [mul_comm q D]; omega
      rw [this, Nat.mul_mod_left]
    have hwq : w * q < LIMIT := by simpa [hn_eq] using hn_lim
    have hqfast : fast8 q = true := fast8_of_prime hq (by omega)
    have he1Bad : (nlt E s && neq ((s - E) % D) 0 &&
        (nlt p9 ((s - E) / D) && nlt (w * ((s - E) / D)) LIMIT &&
          fast8 ((s - E) / D))) = true := by
      simp [hsE, hmod_eq, hdiv_eq, hp9q, hwq, hqfast]
    change (if (nlt E s && neq ((s - E) % D) 0 &&
        (nlt p9 ((s - E) / D) && nlt (w * ((s - E) / D)) LIMIT &&
          fast8 ((s - E) / D))) then false else _) = true at hchk
    rw [if_pos he1Bad] at hchk
    simp at hchk
  · have he2 : 2 ≤ e := by omega
    have hlim2 : w * p10_min * p10_min < LIMIT := by
      have h1 : p10_min * p10_min ≤ q ^ e := by
        calc p10_min * p10_min ≤ q * q := Nat.mul_le_mul hp10q hp10q
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he2
      have h2 : w * p10_min * p10_min ≤ n := by
        rw [hn_eq]
        calc w * p10_min * p10_min = w * (p10_min * p10_min) := by ring
          _ ≤ w * q ^ e := Nat.mul_le_mul_left w h1
      omega
    split_ifs at hchk with hb1 hb2
    · simp only [nle_eq_true] at hb2; omega
    · have hqp := sigma_prime_pow_mul_pred_add_one hq e
      have hkey : (2 * w - D * q) * q ^ e = s + E * (q - 1) := by
        have h1 : s * (q ^ e * q) = (2 * w * q ^ e + E) * (q - 1) + s := by
          have : s * (sigma 1 (q ^ e) * (q - 1) + 1) = s * q ^ (e + 1) :=
            congrArg (s * ·) hqp
          have hmul_eq : s * (sigma 1 (q ^ e) * (q - 1)) = (2 * w * q ^ e + E) * (q - 1) := by
            rw [← mul_assoc, ← hsn, hsig_n, hn_eq]; ring
          rw [pow_succ] at this
          linarith
        exact key_e2_eq hq.one_lt.le hw_def.le hDq.le h1
      have hlo_le : max p10_min
          ((2 * w * p10_min * p10_min - s + (D * p10_min * p10_min + E) - 1) /
            (D * p10_min * p10_min + E)) ≤ q := by
        apply max_le hp10q
        set num := 2 * w * p10_min * p10_min - s
        set den := D * p10_min * p10_min + E
        have hden_pos : 0 < den := by positivity
        have hbound : num ≤ den * q := by
          have hp2_le : p10_min * p10_min ≤ q ^ e := by
            calc p10_min * p10_min ≤ q * q := Nat.mul_le_mul hp10q hp10q
              _ = q ^ 2 := (sq q).symm
              _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he2
          have h1 : (2 * w - D * q) * (p10_min * p10_min) ≤ s + E * (q - 1) := by
            rw [← hkey]
            exact Nat.mul_le_mul_left _ hp2_le
          have h2 : E * (q - 1) ≤ E * q := Nat.mul_le_mul_left E (Nat.sub_le q 1)
          have hs_le : s ≤ 2 * w * (p10_min * p10_min) := by
            have hp2_pos : 1 ≤ p10_min * p10_min := Nat.mul_pos (by omega) (by omega)
            calc s ≤ 2 * w := hw_def.le
              _ = 2 * w * 1 := (mul_one _).symm
              _ ≤ 2 * w * (p10_min * p10_min) := Nat.mul_le_mul_left (2 * w) hp2_pos
          have h3 := lo_bound_e2 hDq.le hs_le h1 h2
          simpa [num, den, mul_assoc] using h3
        have hdiv : (num + den - 1) / den ≤ q := by
          have : num + den - 1 < (q + 1) * den := by
            rw [add_mul, one_mul, mul_comm q den]
            omega
          have := (Nat.div_lt_iff_lt_mul hden_pos).mpr this
          omega
        exact hdiv
      exact checkE2Range_sound hchk hq.one_lt.le he2 hlo_le (hn_eq ▸ hn_lim) hDq hkey

lemma max5_ok_of_dvd_sigma {n d max5 : ℕ}
    (hmax5 : max5 = 0 ∨ ¬ max5 ∣ sigma 1 n)
    (hdvd : d ∣ sigma 1 n) : (neq max5 0 || !neq (d % max5) 0) = true := by
  rcases hmax5 with rfl | hndvd
  · simp
  · simp only [Bool.or_eq_true, neq_eq_true, Bool.not_eq_true', neq_eq_false]
    right
    intro h0
    exact hndvd ((Nat.dvd_of_mod_eq_zero h0).trans hdvd)

lemma checkP9ExpLoop_sound : ∀ {fuel k pw sp v n p9 e9 q eq E max5 : ℕ} {forb : List ℕ},
    checkP9ExpLoop v (sigma 1 v) p9 E forb max5 pw sp fuel = true →
    p9.Prime → q.Prime → 29 ≤ p9 → p9 < q → Odd p9 → Odd q →
    1 ≤ e9 → 1 ≤ eq → 0 < v → ¬ p9 ∣ v → ¬ q ∣ v → 0 < E →
    k ≤ e9 → pw = p9 ^ k → sp = sigma 1 (p9 ^ k) →
    n = v * p9 ^ e9 * q ^ eq → n < LIMIT →
    (max5 = 0 ∨ ¬ max5 ∣ sigma 1 n) →
    (∀ r ∈ forb, ¬ r ∣ sigma 1 (p9 ^ e9)) →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    sigma 1 n = 2 * n + E →
    False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp [checkP9ExpLoop] at hchk
  | fuel + 1, k, pw, sp, v, n, p9, e9, q, eq, E, max5, forb,
      hchk, hp9, hq, hp9_29, hp9q, hp9_odd, hq_odd, he9, heq, hv_pos, hp9v, hqv, hE,
      hke, hpw, hsp, hn_eq, hn_lim, hmax5, hforb, hprim, hsig_n => by
    simp only [checkP9ExpLoop] at hchk
    have hp9_2_le_q : p9 + 2 ≤ q := by
      have h1 := Nat.odd_iff.mp hp9_odd
      have h2 := Nat.odd_iff.mp hq_odd
      omega
    have hpw_le : pw ≤ p9 ^ e9 := by rw [hpw]; exact Nat.pow_le_pow_right hp9.pos hke
    have hqe_ge : p9 + 2 ≤ q ^ eq := le_trans hp9_2_le_q (Nat.le_self_pow (by omega) q)
    have hlim_cur : v * pw * (p9 + 2) < LIMIT := by
      have h1 : v * pw * (p9 + 2) ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left v hpw_le) hqe_ge
      omega
    rw [if_neg (by simp only [nle_eq_true]; omega)] at hchk
    have hcop_vp9 : Nat.Coprime v (p9 ^ k) :=
      ((hp9.coprime_iff_not_dvd.mpr hp9v).symm).pow_right k
    have hsig_wk : sigma 1 (v * p9 ^ k) = sigma 1 v * sigma 1 (p9 ^ k) :=
      isMultiplicative_sigma.map_mul_of_coprime hcop_vp9
    have hwk_pdiv : v * p9 ^ k ∈ n.properDivisors := by
      have hdvd : v * p9 ^ k ∣ n := by
        rw [hn_eq]
        exact (mul_dvd_mul_left v (pow_dvd_pow p9 hke)).trans (dvd_mul_right _ _)
      have hlt : v * p9 ^ k < n := by
        rw [hn_eq]
        have h1 : v * p9 ^ k ≤ v * p9 ^ e9 := Nat.mul_le_mul_left v (Nat.pow_le_pow_right hp9.pos hke)
        have h2 : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
        have h3 : v * p9 ^ e9 < v * p9 ^ e9 * q ^ eq := by
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos hv_pos (pow_pos hp9.pos _))
        omega
      exact Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
    have hwk_def : sigma 1 v * sp < 2 * (v * pw) := by
      rw [hpw, hsp, ← hsig_wk]
      have hd := hprim _ hwk_pdiv
      unfold Nat.Deficient at hd
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    rw [if_neg (by simp only [nle_eq_true]; omega)] at hchk
    by_cases hkeq : k = e9
    · subst hkeq
      set w := v * p9 ^ k
      have hcop_wq : Nat.Coprime w (q ^ eq) := by
        apply Nat.Coprime.pow_right
        apply Nat.Coprime.mul_left
        · exact (hq.coprime_iff_not_dvd.mpr hqv).symm
        · exact ((Nat.coprime_primes hp9 hq).mpr (Nat.ne_of_lt hp9q)).pow_left k
      have hsw_dvd : sigma 1 w ∣ sigma 1 n := by
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_wq]
        exact dvd_mul_right _ _
      have hm5_ok : (neq max5 0 || !neq (sigma 1 w % max5) 0) = true :=
        max5_ok_of_dvd_sigma hmax5 hsw_dvd
      have hforb_ok : forbOk forb (sigma 1 (p9 ^ k)) = true := by
        rw [forbOk_eq_true]
        intro r hr h0
        exact hforb r hr (Nat.dvd_of_mod_eq_zero h0)
      have hp9_sv : (neq (E % p9) 0 || !neq (sigma 1 v % p9) 0) = true := by
        by_cases hEp9 : E % p9 = 0
        · simp [hEp9]
        · simp only [Bool.or_eq_true, neq_eq_true, Bool.not_eq_true', neq_eq_false]
          right
          intro hmod0
          have hdvd_sv : p9 ∣ sigma 1 v := Nat.dvd_of_mod_eq_zero hmod0
          have hdvd_sn : p9 ∣ sigma 1 n :=
            hdvd_sv.trans ((hsig_wk ▸ dvd_mul_right (sigma 1 v) _).trans hsw_dvd)
          rw [hsig_n] at hdvd_sn
          have hdvd_2n : p9 ∣ 2 * n := by
            rw [hn_eq]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_pow_self p9 (by omega)) v) _) 2
          have hdvd_E : p9 ∣ E := (Nat.dvd_add_right hdvd_2n).mp hdvd_sn
          exact hEp9 (Nat.mod_eq_zero_of_dvd hdvd_E)
      have hab_p9 : 2 * w * (p9 + 1) < sigma 1 w * (p9 + 2) := by
        have hsn : sigma 1 n = sigma 1 w * sigma 1 (q ^ eq) := by
          rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_wq]
        have h1 : 2 * w * q ^ eq < sigma 1 w * sigma 1 (q ^ eq) := by
          rw [← hsn, hsig_n, hn_eq]; linarith
        have hqp := sigma_prime_pow_mul_pred_add_one hq eq
        have hq1_lt : 2 * w * (q - 1) < sigma 1 w * q := by
          have h2 : 2 * w * (q - 1) * q ^ eq < sigma 1 w * q * q ^ eq := by
            calc 2 * w * (q - 1) * q ^ eq = (2 * w * q ^ eq) * (q - 1) := by ring
              _ < (sigma 1 w * sigma 1 (q ^ eq)) * (q - 1) :=
                  Nat.mul_lt_mul_of_pos_right h1 (by have := hq.two_le; omega)
              _ = sigma 1 w * (sigma 1 (q ^ eq) * (q - 1)) := by ring
              _ ≤ sigma 1 w * q ^ (eq + 1) := Nat.mul_le_mul_left _ (by omega)
              _ = sigma 1 w * q * q ^ eq := by rw [pow_succ]; ring
          exact (Nat.mul_lt_mul_right (pow_pos hq.pos eq)).mp h2
        have hstep : q * (p9 + 1) ≤ (q - 1) * (p9 + 2) := by
          have hq1 : 1 ≤ q := hq.one_lt.le
          zify [hq1]
          nlinarith
        have h3 : 2 * w * (p9 + 1) * q < sigma 1 w * (p9 + 2) * q := by
          calc 2 * w * (p9 + 1) * q = 2 * w * (q * (p9 + 1)) := by ring
            _ ≤ 2 * w * ((q - 1) * (p9 + 2)) := Nat.mul_le_mul_left (2 * w) hstep
            _ = (2 * w * (q - 1)) * (p9 + 2) := by ring
            _ < (sigma 1 w * q) * (p9 + 2) := Nat.mul_lt_mul_of_pos_right hq1_lt (by omega)
            _ = sigma 1 w * (p9 + 2) * q := by ring
        exact (Nat.mul_lt_mul_right hq.pos).mp h3
      have hcond : (forbOk forb sp && (neq (E % p9) 0 || !neq (sigma 1 v % p9) 0) &&
          (neq max5 0 || !neq ((sigma 1 v * sp) % max5) 0) &&
          nlt (2 * (v * pw) * (p9 + 1)) (sigma 1 v * sp * (p9 + 2))) = true := by
        rw [hpw, hsp, ← hsig_wk]
        change (forbOk forb (sigma 1 (p9 ^ k)) && (neq (E % p9) 0 || !neq (sigma 1 v % p9) 0) &&
          (neq max5 0 || !neq (sigma 1 w % max5) 0) &&
          nlt (2 * w * (p9 + 1)) (sigma 1 w * (p9 + 2))) = true
        simp [hab_p9, hm5_ok, hforb_ok, hp9_sv]
      rw [if_pos hcond] at hchk
      have hleaf : checkLeaf w (sigma 1 w) p9 (p9 + 2) E = true := by
        rw [hpw, hsp, ← hsig_wk] at hchk
        change (if !checkLeaf w (sigma 1 w) p9 (p9 + 2) E then false else _) = true at hchk
        cases hl : checkLeaf w (sigma 1 w) p9 (p9 + 2) E with
        | false => simp [hl] at hchk
        | true => rfl
      have hqw' : ¬ q ∣ w := by
        intro hd
        rcases hq.dvd_mul.mp hd with h1 | h2
        · exact hqv h1
        · have := hq.dvd_of_dvd_pow h2
          have := (Nat.prime_dvd_prime_iff_eq hq hp9).mp this
          omega
      have hw_def' : sigma 1 w < 2 * w := by
        rw [hpw, hsp, ← hsig_wk] at hwk_def; exact hwk_def
      exact checkLeaf_sound hleaf hn_eq hn_lim (Nat.mul_pos hv_pos (pow_pos hp9.pos k))
        hq hqw' heq hp9q hp9_2_le_q (by omega) hE hw_def' hsig_n
    · have hnext : checkP9ExpLoop v (sigma 1 v) p9 E forb max5 (pw * p9) (sp * p9 + 1) fuel = true := by
        split_ifs at hchk <;> simp_all
      exact checkP9ExpLoop_sound (k := k + 1) hnext hp9 hq hp9_29 hp9q hp9_odd hq_odd he9 heq hv_pos hp9v hqv hE
        (by omega) (by rw [hpw, pow_succ]) (by rw [hsp, sigma_prime_pow_succ hp9])
        hn_eq hn_lim hmax5 hforb hprim hsig_n

lemma checkP9ListOnly1_exists_gt {v sv Dv lo b E max5 : ℕ} {dynForb : List ℕ} :
    ∀ {xs : List ℕ},
    checkP9ListOnly1 v sv Dv lo b E dynForb max5 xs = true →
    ∃ p_stop ∈ xs, b < p_stop ∨ LIMIT ≤ v * p_stop * (p_stop + 2)
  | [], h => by simp [checkP9ListOnly1] at h
  | p :: rest, h => by
    simp only [checkP9ListOnly1] at h
    by_cases h1 : p < lo
    · rw [if_pos (by simp [h1])] at h
      obtain ⟨ps, hps, hc⟩ := checkP9ListOnly1_exists_gt h
      exact ⟨ps, List.mem_cons_of_mem p hps, hc⟩
    · rw [if_neg (by simp [h1])] at h
      by_cases h2 : b < p ∨ LIMIT ≤ v * p * (p + 2)
      · exact ⟨p, List.mem_cons_self, h2⟩
      · have h2' : ¬ (nlt b p || nle LIMIT (v * p * (p + 2))) = true := by
          simp only [Bool.or_eq_true, nlt_eq_true, nle_eq_true]; exact h2
        rw [if_neg h2'] at h
        have hnext : checkP9ListOnly1 v sv Dv lo b E dynForb max5 rest = true := by
          revert h
          generalize (if forbOk dynForb (p + 1) then
            if neq max5 0 || !neq ((sv * (p + 1)) % max5) 0 then
              if nlt 0 (Dv * p - sv) && nlt E (sv * (p + 1)) && neq ((sv * (p + 1) - E) % (Dv * p - sv)) 0 then
                !(nlt p ((sv * (p + 1) - E) / (Dv * p - sv)) && nlt (v * p * ((sv * (p + 1) - E) / (Dv * p - sv))) LIMIT && fast8 ((sv * (p + 1) - E) / (Dv * p - sv)))
              else true
            else true
          else true) = ok
          intro h
          cases ok <;> simp_all
        obtain ⟨ps, hps, hc⟩ := checkP9ListOnly1_exists_gt hnext
        exact ⟨ps, List.mem_cons_of_mem p hps, hc⟩

lemma checkP9ListGen_exists_gt {v sv lo b E max5 : ℕ} {forb : List ℕ} :
    ∀ {xs : List ℕ},
    checkP9ListGen v sv lo b E forb max5 xs = true →
    ∃ p_stop ∈ xs, b < p_stop ∨ LIMIT ≤ v * p_stop * (p_stop + 2)
  | [], h => by simp [checkP9ListGen] at h
  | p :: rest, h => by
    simp only [checkP9ListGen] at h
    by_cases h1 : p < lo
    · rw [if_pos (by simp [h1])] at h
      obtain ⟨ps, hps, hc⟩ := checkP9ListGen_exists_gt h
      exact ⟨ps, List.mem_cons_of_mem p hps, hc⟩
    · rw [if_neg (by simp [h1])] at h
      by_cases h2 : b < p ∨ LIMIT ≤ v * p * (p + 2)
      · exact ⟨p, List.mem_cons_self, h2⟩
      · have h2' : ¬ (nlt b p || nle LIMIT (v * p * (p + 2))) = true := by
          simp only [Bool.or_eq_true, nlt_eq_true, nle_eq_true]; exact h2
        rw [if_neg h2'] at h
        have hnext : checkP9ListGen v sv lo b E forb max5 rest = true := by
          cases hc : checkP9ExpLoop v sv p E forb max5 p (p + 1) 16 with
          | false => simp [hc] at h
          | true => simpa [hc] using h
        obtain ⟨ps, hps, hc⟩ := checkP9ListGen_exists_gt hnext
        exact ⟨ps, List.mem_cons_of_mem p hps, hc⟩

lemma checkP9ListOnly1_mem_sound {v n lo b p9 q E max5 : ℕ} {dynForb : List ℕ} :
    ∀ {xs : List ℕ},
    checkP9ListOnly1 v (sigma 1 v) (2 * v - sigma 1 v) lo b E dynForb max5 xs = true →
    xs.Pairwise (· < ·) → p9 ∈ xs → lo ≤ p9 → p9 ≤ b → sigma 1 v < 2 * v →
    p9.Prime → q.Prime → 29 ≤ p9 → p9 < q → Odd p9 → Odd q →
    0 < v → ¬ p9 ∣ v → ¬ q ∣ v → 0 < E →
    n = v * p9 * q → n < LIMIT →
    (max5 = 0 ∨ ¬ max5 ∣ sigma 1 n) →
    (∀ r ∈ dynForb, ¬ r ∣ sigma 1 p9) →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    sigma 1 n = 2 * n + E →
    False
  | [], _, _, hmem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hmem
  | p :: rest, hchk, hpw, hmem, hlo, hpb, hv_def, hp9, hq, hp9_29, hp9q, hp9_odd, hq_odd,
      hv_pos, hp9v, hqv, hE, hn_eq, hn_lim, hmax5, hforb, hprim, hsig_n => by
    simp only [checkP9ListOnly1] at hchk
    have hp9_2_le_q : p9 + 2 ≤ q := by
      have h1 := Nat.odd_iff.mp hp9_odd
      have h2 := Nat.odd_iff.mp hq_odd
      omega
    have hlim_p9 : v * p9 * (p9 + 2) < LIMIT := by
      have : v * p9 * (p9 + 2) ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul_left (v * p9) hp9_2_le_q
      omega
    by_cases hp_lt : p < lo
    · rw [if_pos (by simp [hp_lt])] at hchk
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · exact checkP9ListOnly1_mem_sound hchk (List.pairwise_cons.mp hpw).2 hmem' hlo hpb hv_def
          hp9 hq hp9_29 hp9q hp9_odd hq_odd hv_pos hp9v hqv hE hn_eq hn_lim hmax5 hforb hprim hsig_n
    · rw [if_neg (by simp [hp_lt])] at hchk
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hstop_neg : ¬ (nlt b p9 || nle LIMIT (v * p9 * (p9 + 2))) = true := by
          simp only [Bool.or_eq_true, nlt_eq_true, nle_eq_true, not_or]
          exact ⟨by omega, by omega⟩
        rw [if_neg hstop_neg] at hchk
        have hforb_ok : forbOk dynForb (p9 + 1) = true := by
          rw [forbOk_eq_true]
          intro r hr h0
          have h1 := hforb r hr
          rw [sigma_prime_pow_one hp9] at h1
          exact h1 (Nat.dvd_of_mod_eq_zero h0)
        set w := v * p9
        have hcop_vp : Nat.Coprime v p9 := (hp9.coprime_iff_not_dvd.mpr hp9v).symm
        have hsig_w : sigma 1 w = sigma 1 v * (p9 + 1) := by
          dsimp only [w]
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop_vp, sigma_prime_pow_one hp9]
        have hcop_wq : Nat.Coprime w q := by
          apply Nat.Coprime.mul_left
          · exact (hq.coprime_iff_not_dvd.mpr hqv).symm
          · exact (Nat.coprime_primes hp9 hq).mpr (Nat.ne_of_lt hp9q)
        have hsw_dvd : sigma 1 w ∣ sigma 1 n := by
          rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_wq]
          exact dvd_mul_right _ _
        have hm5_ok : (neq max5 0 || !neq ((sigma 1 v * (p9 + 1)) % max5) 0) = true := by
          rw [← hsig_w]; exact max5_ok_of_dvd_sigma hmax5 hsw_dvd
        have hw_pdiv : w ∈ n.properDivisors := by
          refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right _ _, ?_⟩
          rw [hn_eq]
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.mul_pos hv_pos hp9.pos)
        have hw_def : sigma 1 w < 2 * w := by
          have hd := hprim w hw_pdiv
          unfold Nat.Deficient at hd
          rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
          omega
        set D := (2 * v - sigma 1 v) * p9 - sigma 1 v
        have hD_eq : D = 2 * w - sigma 1 w := by
          dsimp only [D, w]
          rw [hsig_w]
          have h1 : sigma 1 v * (p9 + 1) ≤ 2 * (v * p9) := by rw [← hsig_w]; exact hw_def.le
          have h2 : sigma 1 v ≤ (2 * v - sigma 1 v) * p9 := by zify [hv_def.le] at h1 ⊢; nlinarith
          zify [hv_def.le, h1, h2]
          ring
        have hD_pos : 0 < D := by rw [hD_eq]; omega
        have hsn : sigma 1 n = sigma 1 w * (q + 1) := by
          rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_wq, sigma_prime_pow_one hq]
        rw [hsn, hn_eq] at hsig_n
        have hDq_eq : D * q + E = sigma 1 w := by
          rw [hD_eq]
          zify [hw_def.le] at hsig_n ⊢
          nlinarith
        have hsw_gt_E : E < sigma 1 w := by nlinarith
        have hmod_eq : (sigma 1 w - E) % D = 0 := by
          have : sigma 1 w - E = q * D := by rw [mul_comm q D]; omega
          rw [this, Nat.mul_mod_left]
        have hdiv_eq : (sigma 1 w - E) / D = q := by
          have : sigma 1 w - E = q * D := by rw [mul_comm q D]; omega
          rw [this, Nat.mul_div_cancel _ hD_pos]
        have hvpq_lt : v * p9 * q < LIMIT := hn_eq ▸ hn_lim
        have hq8 : fast8 q = true := fast8_of_prime hq (by omega)
        have hcond : (nlt 0 D && nlt E (sigma 1 v * (p9 + 1)) &&
            neq ((sigma 1 v * (p9 + 1) - E) % D) 0) = true := by
          rw [← hsig_w]; simp [hsw_gt_E, hmod_eq]; omega
        have hok_false : (if forbOk dynForb (p9 + 1) then
            if neq max5 0 || !neq ((sigma 1 v * (p9 + 1)) % max5) 0 then
              if nlt 0 D && nlt E (sigma 1 v * (p9 + 1)) && neq ((sigma 1 v * (p9 + 1) - E) % D) 0 then
                !(nlt p9 ((sigma 1 v * (p9 + 1) - E) / D) &&
                  nlt (w * ((sigma 1 v * (p9 + 1) - E) / D)) LIMIT &&
                  fast8 ((sigma 1 v * (p9 + 1) - E) / D))
              else true
            else true
          else true) = false := by
          rw [if_pos hforb_ok, if_pos hm5_ok, if_pos hcond, ← hsig_w, hdiv_eq]
          simp [w, hp9q, hvpq_lt, hq8]
        rw [hok_false] at hchk
        simp at hchk
      · have hp_lt_p9 : p < p9 := (List.pairwise_cons.mp hpw).1 p9 hmem'
        have hlim_p : v * p * (p + 2) < LIMIT := by
          have : v * p * (p + 2) ≤ v * p9 * (p9 + 2) := by gcongr <;> omega
          omega
        have hstop_neg : ¬ (nlt b p || nle LIMIT (v * p * (p + 2))) = true := by
          simp only [Bool.or_eq_true, nlt_eq_true, nle_eq_true, not_or]
          exact ⟨by omega, by omega⟩
        rw [if_neg hstop_neg] at hchk
        have hnext : checkP9ListOnly1 v (sigma 1 v) (2 * v - sigma 1 v) lo b E dynForb max5 rest = true := by
          split_ifs at hchk <;> simp_all
        exact checkP9ListOnly1_mem_sound hnext (List.pairwise_cons.mp hpw).2 hmem' hlo hpb hv_def
          hp9 hq hp9_29 hp9q hp9_odd hq_odd hv_pos hp9v hqv hE hn_eq hn_lim hmax5 hforb hprim hsig_n

lemma checkP9ListGen_mem_sound {v n lo b p9 e9 q eq E max5 : ℕ} {forb : List ℕ} :
    ∀ {xs : List ℕ},
    checkP9ListGen v (sigma 1 v) lo b E forb max5 xs = true →
    xs.Pairwise (· < ·) → p9 ∈ xs → lo ≤ p9 → p9 ≤ b →
    p9.Prime → q.Prime → 29 ≤ p9 → p9 < q → Odd p9 → Odd q →
    1 ≤ e9 → 1 ≤ eq → 0 < v → ¬ p9 ∣ v → ¬ q ∣ v → 0 < E →
    n = v * p9 ^ e9 * q ^ eq → n < LIMIT →
    (max5 = 0 ∨ ¬ max5 ∣ sigma 1 n) →
    (∀ r ∈ forb, ¬ r ∣ sigma 1 (p9 ^ e9)) →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    sigma 1 n = 2 * n + E →
    False
  | [], _, _, hmem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hmem
  | p :: rest, hchk, hpw, hmem, hlo, hpb, hp9, hq, hp9_29, hp9q, hp9_odd, hq_odd,
      he9, heq, hv_pos, hp9v, hqv, hE, hn_eq, hn_lim, hmax5, hforb, hprim, hsig_n => by
    simp only [checkP9ListGen] at hchk
    have hp9_2_le_q : p9 + 2 ≤ q := by
      have h1 := Nat.odd_iff.mp hp9_odd
      have h2 := Nat.odd_iff.mp hq_odd
      omega
    have hlim_p9 : v * p9 * (p9 + 2) < LIMIT := by
      have h1 : v * p9 * (p9 + 2) ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left v (Nat.le_self_pow (by omega) p9))
          (le_trans hp9_2_le_q (Nat.le_self_pow (by omega) q))
      omega
    by_cases hp_lt : p < lo
    · rw [if_pos (by simp [hp_lt])] at hchk
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · exact checkP9ListGen_mem_sound hchk (List.pairwise_cons.mp hpw).2 hmem' hlo hpb
          hp9 hq hp9_29 hp9q hp9_odd hq_odd he9 heq hv_pos hp9v hqv hE hn_eq hn_lim hmax5 hforb hprim hsig_n
    · rw [if_neg (by simp [hp_lt])] at hchk
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hstop_neg : ¬ (nlt b p9 || nle LIMIT (v * p9 * (p9 + 2))) = true := by
          simp only [Bool.or_eq_true, nlt_eq_true, nle_eq_true, not_or]
          exact ⟨by omega, by omega⟩
        rw [if_neg hstop_neg] at hchk
        have hexp_ok : checkP9ExpLoop v (sigma 1 v) p9 E forb max5 p9 (p9 + 1) 16 = true := by
          cases hexp : checkP9ExpLoop v (sigma 1 v) p9 E forb max5 p9 (p9 + 1) 16 with
          | false => simp [hexp] at hchk
          | true => rfl
        exact checkP9ExpLoop_sound hexp_ok hp9 hq hp9_29 hp9q hp9_odd hq_odd he9 heq hv_pos hp9v hqv hE
          he9 (by simp) (by rw [pow_one, sigma_prime_pow_one hp9])
          hn_eq hn_lim hmax5 hforb hprim hsig_n
      · have hp_lt_p9 : p < p9 := (List.pairwise_cons.mp hpw).1 p9 hmem'
        have hlim_p : v * p * (p + 2) < LIMIT := by
          have : v * p * (p + 2) ≤ v * p9 * (p9 + 2) := by gcongr <;> omega
          omega
        have hstop_neg : ¬ (nlt b p || nle LIMIT (v * p * (p + 2))) = true := by
          simp only [Bool.or_eq_true, nlt_eq_true, nle_eq_true, not_or]
          exact ⟨by omega, by omega⟩
        rw [if_neg hstop_neg] at hchk
        have hnext : checkP9ListGen v (sigma 1 v) lo b E forb max5 rest = true := by
          split_ifs at hchk <;> simp_all
        exact checkP9ListGen_mem_sound hnext (List.pairwise_cons.mp hpw).2 hmem' hlo hpb
          hp9 hq hp9_29 hp9q hp9_odd hq_odd he9 heq hv_pos hp9v hqv hE hn_eq hn_lim hmax5 hforb hprim hsig_n

lemma checkLeaf9_sound {p9only1 p9gen : List ℕ} {v n p9_min p9 e9 q eq E max5 : ℕ}
    {forb0 dynForb : List ℕ}
    (hchk : checkLeaf9 p9only1 p9gen v (sigma 1 v) p9_min E forb0 dynForb max5 = true)
    (hp9only1_pw : p9only1.Pairwise (· < ·)) (hp9gen_pw : p9gen.Pairwise (· < ·))
    (hp9only1_le : ∀ x ∈ p9only1, x ≤ 5573) (hp9gen_le : ∀ x ∈ p9gen, x ≤ 5573)
    (hp9gen_mem : p9 ≤ 5573 → p9 ∈ p9gen)
    (hp9only1_mem : p9 ≤ 5573 → forbOk forb0 (p9 + 1) = true → p9 ∈ p9only1)
    (hp9 : p9.Prime) (hq : q.Prime) (hp9_29 : 29 ≤ p9) (hp9_le : p9_min ≤ p9) (hp9q : p9 < q)
    (hp9_min_odd : Odd p9_min) (hp9_odd : Odd p9) (hq_odd : Odd q)
    (he9 : 1 ≤ e9) (heq : 1 ≤ eq) (hv_pos : 0 < v) (hp9v : ¬ p9 ∣ v) (hqv : ¬ q ∣ v)
    (hE : 0 < E) (hn_eq : n = v * p9 ^ e9 * q ^ eq) (hn_lim : n < LIMIT)
    (hmax5 : max5 = 0 ∨ ¬ max5 ∣ sigma 1 n)
    (hforb0 : ∀ r ∈ forb0, ¬ r ∣ sigma 1 (p9 ^ e9))
    (hdynForb : ∀ r ∈ dynForb, ¬ r ∣ sigma 1 (p9 ^ e9))
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E) : False := by
  have hv_pdiv : v ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ (dvd_mul_right v _).trans (dvd_mul_right _ _), ?_⟩
    rw [hn_eq]
    have h1 : 1 < p9 ^ e9 := one_lt_pow₀ hp9.one_lt (by omega)
    have h2 : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
    have h3 : 1 < p9 ^ e9 * q ^ eq := by nlinarith
    calc v = v * 1 := (mul_one v).symm
      _ < v * (p9 ^ e9 * q ^ eq) := Nat.mul_lt_mul_of_pos_left h3 hv_pos
      _ = v * p9 ^ e9 * q ^ eq := by ring
  have hv_def : sigma 1 v < 2 * v := by
    have hd := hprim v hv_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  simp only [checkLeaf9] at hchk
  rw [if_neg (by simp only [nle_eq_true]; omega)] at hchk
  set D := 2 * v - sigma 1 v
  have hD_pos : 0 < D := by omega
  have hp9_le_b1 : p9 ≤ (4 * v - 1) / D := by
    have hcop_v_pq : Nat.Coprime v (p9 ^ e9 * q ^ eq) :=
      (((hp9.coprime_iff_not_dvd.mpr hp9v).symm).pow_right e9).mul_right
        (((hq.coprime_iff_not_dvd.mpr hqv).symm).pow_right eq)
    have hcop_pq : Nat.Coprime (p9 ^ e9) (q ^ eq) :=
      ((Nat.coprime_primes hp9 hq).mpr (Nat.ne_of_lt hp9q)).pow e9 eq
    have hsn : sigma 1 n = sigma 1 v * (sigma 1 (p9 ^ e9) * sigma 1 (q ^ eq)) := by
      rw [hn_eq, mul_assoc, isMultiplicative_sigma.map_mul_of_coprime hcop_v_pq,
        isMultiplicative_sigma.map_mul_of_coprime hcop_pq]
    have h1 : 2 * v * (p9 ^ e9 * q ^ eq) < sigma 1 v * (sigma 1 (p9 ^ e9) * sigma 1 (q ^ eq)) := by
      rw [← hsn, hsig_n, hn_eq]; linarith
    have hp9_id := sigma_prime_pow_mul_pred_add_one hp9 e9
    have hq_id := sigma_prime_pow_mul_pred_add_one hq eq
    have h2 : 2 * v * (p9 - 1) * (q - 1) * (p9 ^ e9 * q ^ eq) <
        sigma 1 v * p9 * q * (p9 ^ e9 * q ^ eq) := by
      have hp9_pos1 : 0 < (p9 - 1) * (q - 1) :=
        Nat.mul_pos (by have := hp9.two_le; omega) (by have := hq.two_le; omega)
      calc 2 * v * (p9 - 1) * (q - 1) * (p9 ^ e9 * q ^ eq)
          = (2 * v * (p9 ^ e9 * q ^ eq)) * ((p9 - 1) * (q - 1)) := by ring
        _ < (sigma 1 v * (sigma 1 (p9 ^ e9) * sigma 1 (q ^ eq))) * ((p9 - 1) * (q - 1)) :=
            Nat.mul_lt_mul_of_pos_right h1 hp9_pos1
        _ = sigma 1 v * ((sigma 1 (p9 ^ e9) * (p9 - 1)) * (sigma 1 (q ^ eq) * (q - 1))) := by ring
        _ ≤ sigma 1 v * (p9 ^ (e9 + 1) * q ^ (eq + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = sigma 1 v * p9 * q * (p9 ^ e9 * q ^ eq) := by rw [pow_succ, pow_succ]; ring
    have h3 : 2 * v * (p9 - 1) * (q - 1) < sigma 1 v * p9 * q :=
      (Nat.mul_lt_mul_right (Nat.mul_pos (pow_pos hp9.pos e9) (pow_pos hq.pos eq))).mp h2
    have hq_step : q * (p9 - 1) ≤ (q - 1) * p9 := by
      have hp9_1 : 1 ≤ p9 := hp9.one_lt.le
      have hq_1 : 1 ≤ q := hq.one_lt.le
      zify [hp9_1, hq_1]
      nlinarith
    have h4 : 2 * v * (p9 - 1) * (p9 - 1) < sigma 1 v * p9 * p9 := by
      have h5 : 2 * v * (p9 - 1) * (p9 - 1) * q < sigma 1 v * p9 * p9 * q := by
        calc 2 * v * (p9 - 1) * (p9 - 1) * q = 2 * v * (p9 - 1) * (q * (p9 - 1)) := by ring
          _ ≤ 2 * v * (p9 - 1) * ((q - 1) * p9) := Nat.mul_le_mul_left _ hq_step
          _ = (2 * v * (p9 - 1) * (q - 1)) * p9 := by ring
          _ < (sigma 1 v * p9 * q) * p9 := Nat.mul_lt_mul_of_pos_right h3 hp9.pos
          _ = sigma 1 v * p9 * p9 * q := by ring
      exact (Nat.mul_lt_mul_right hq.pos).mp h5
    have hDp9 : D * p9 < 4 * v := by
      have hDp9_sq : D * p9 * p9 < 4 * v * p9 := by
        have hp9_1 : 1 ≤ p9 := hp9.one_lt.le
        have hsv_le : sigma 1 v ≤ 2 * v := hv_def.le
        dsimp only [D]
        zify [hp9_1, hsv_le] at h4 ⊢
        nlinarith
      exact (Nat.mul_lt_mul_right hp9.pos).mp hDp9_sq
    exact (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; omega)
  have hlo_le_p9 : max p9_min (sigma 1 v / D + 1) ≤ p9 := by
    apply max_le hp9_le
    have hw_pdiv : v * p9 ^ e9 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right _ _, ?_⟩
      rw [hn_eq]
      have h2 : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos hv_pos (pow_pos hp9.pos _))
    have hw_def : sigma 1 (v * p9 ^ e9) < 2 * (v * p9 ^ e9) := by
      have hd := hprim _ hw_pdiv
      unfold Nat.Deficient at hd
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    have hcop_vp9 : Nat.Coprime v (p9 ^ e9) :=
      ((hp9.coprime_iff_not_dvd.mpr hp9v).symm).pow_right e9
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_vp9] at hw_def
    have hsig_p9_ge : p9 ^ (e9 - 1) * (p9 + 1) ≤ sigma 1 (p9 ^ e9) := by
      rw [sigma_one_apply_prime_pow hp9]
      have h1 : p9 ^ (e9 - 1) * (p9 + 1) = p9 ^ (e9 - 1) + p9 ^ e9 := by
        have : p9 ^ (e9 - 1) * p9 = p9 ^ e9 := by rw [← pow_succ, Nat.sub_add_cancel he9]
        linarith
      rw [h1]
      have hsub : ({e9 - 1, e9} : Finset ℕ) ⊆ Finset.range (e9 + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hsum := Finset.sum_le_sum_of_subset (f := fun i => p9 ^ i) hsub
      rw [Finset.sum_pair (by omega : e9 - 1 ≠ e9)] at hsum
      exact hsum
    have hlt_pow : sigma 1 v * (p9 + 1) * p9 ^ (e9 - 1) < 2 * v * p9 * p9 ^ (e9 - 1) := by
      have hpeq : p9 * p9 ^ (e9 - 1) = p9 ^ e9 := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he9]
      calc sigma 1 v * (p9 + 1) * p9 ^ (e9 - 1)
          = sigma 1 v * (p9 ^ (e9 - 1) * (p9 + 1)) := by ring
        _ ≤ sigma 1 v * sigma 1 (p9 ^ e9) := Nat.mul_le_mul_left _ hsig_p9_ge
        _ < 2 * (v * p9 ^ e9) := hw_def
        _ = 2 * v * (p9 * p9 ^ (e9 - 1)) := by rw [hpeq]; ring
        _ = 2 * v * p9 * p9 ^ (e9 - 1) := by ring
    have hlt_p9 : sigma 1 v * (p9 + 1) < 2 * v * p9 :=
      (Nat.mul_lt_mul_right (pow_pos hp9.pos (e9 - 1))).mp hlt_pow
    have hDp9_gt : sigma 1 v < D * p9 := by
      dsimp only [D]
      zify [hv_def.le] at hlt_p9 ⊢
      nlinarith
    have hdiv_lt : sigma 1 v / D < p9 := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm]; exact hDp9_gt)
    omega
  set lo := max p9_min (sigma 1 v / D + 1)
  have hlo_pos : 0 < lo := by
    have : 0 < p9_min := by have := Nat.odd_iff.mp hp9_min_odd; omega
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hp9_le_b2 : p9 ≤ (LIMIT - 1) / (v * lo) := by
    have hmul : v * lo * p9 ≤ n := by
      rw [hn_eq]
      have h1 : lo ≤ p9 ^ e9 := le_trans hlo_le_p9 (Nat.le_self_pow (by omega) p9)
      have h2 : p9 ≤ q ^ eq := le_trans hp9q.le (Nat.le_self_pow (by omega) q)
      calc v * lo * p9 ≤ v * p9 ^ e9 * p9 :=
            Nat.mul_le_mul_right p9 (Nat.mul_le_mul_left v h1)
        _ ≤ v * p9 ^ e9 * q ^ eq := Nat.mul_le_mul_left _ h2
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos hv_pos hlo_pos)).mpr (by rw [mul_comm]; omega)
  set b := min ((4 * v - 1) / D) ((LIMIT - 1) / (v * lo))
  have hp9_le_b : p9 ≤ b := le_min hp9_le_b1 hp9_le_b2
  rw [if_neg (by simp only [nlt_eq_true]; omega)] at hchk
  have hp9_2_le_q : p9 + 2 ≤ q := by
    have h1 := Nat.odd_iff.mp hp9_odd
    have h2 := Nat.odd_iff.mp hq_odd
    omega
  have hlim_p9 : v * p9 * (p9 + 2) < LIMIT := by
    have h1 : v * p9 * (p9 + 2) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left v (Nat.le_self_pow (by omega) p9))
        (le_trans hp9_2_le_q (Nat.le_self_pow (by omega) q))
    omega
  split_ifs at hchk with honly
  · simp only [nle_eq_true] at honly
    have hge_lim : LIMIT ≤ v * p9 * p9 * (p9 + 2) := by
      have hle1 : v * lo * lo * (lo + 2) ≤ v * p9 * p9 * (p9 + 2) := by gcongr <;> omega
      omega
    have he9_eq1 : e9 = 1 := by
      by_contra hne1
      have he9_ge2 : 2 ≤ e9 := by omega
      have h1 : p9 * p9 ≤ p9 ^ e9 := by
        rw [← sq]; exact Nat.le_of_dvd (pow_pos hp9.pos _) (pow_dvd_pow p9 he9_ge2)
      have h2 : v * p9 * p9 * (p9 + 2) ≤ n := by
        rw [hn_eq]
        have h3 : v * p9 * p9 ≤ v * p9 ^ e9 := by
          calc v * p9 * p9 = v * (p9 * p9) := by ring
            _ ≤ v * p9 ^ e9 := Nat.mul_le_mul_left v h1
        exact Nat.mul_le_mul h3 (le_trans hp9_2_le_q (Nat.le_self_pow (by omega) q))
      omega
    subst he9_eq1
    have heq_eq1 : eq = 1 := by
      by_contra hne1
      have heq_ge2 : 2 ≤ eq := by omega
      have h1 : (p9 + 2) * (p9 + 2) ≤ q ^ eq := by
        calc (p9 + 2) * (p9 + 2) ≤ q * q := Nat.mul_le_mul hp9_2_le_q hp9_2_le_q
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ eq := Nat.pow_le_pow_right hq.pos heq_ge2
      have h2 : v * p9 * p9 * (p9 + 2) ≤ n := by
        rw [hn_eq, pow_one]
        calc v * p9 * p9 * (p9 + 2) = v * p9 * (p9 * (p9 + 2)) := by ring
          _ ≤ v * p9 * ((p9 + 2) * (p9 + 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          _ ≤ v * p9 * q ^ eq := Nat.mul_le_mul_left _ h1
      omega
    subst heq_eq1
    obtain ⟨p_stop, hp_stop_mem, hp_stop_cond⟩ := checkP9ListOnly1_exists_gt hchk
    have hp_stop_le : p_stop ≤ 5573 := hp9only1_le p_stop (mem_of_mem_skipTo hp_stop_mem)
    have hp9_le_5573 : p9 ≤ 5573 := by
      rcases hp_stop_cond with hgt_b | hge_lim_s
      · omega
      · by_contra hgt
        have hle_s : p_stop ≤ p9 := by omega
        have : v * p_stop * (p_stop + 2) ≤ v * p9 * (p9 + 2) := by gcongr
        omega
    have hforb0_ok : forbOk forb0 (p9 + 1) = true := by
      rw [forbOk_eq_true]
      intro r hr h0
      have h1 := hforb0 r hr
      rw [pow_one, sigma_prime_pow_one hp9] at h1
      exact h1 (Nat.dvd_of_mod_eq_zero h0)
    have hp9_in_skip : p9 ∈ skipTo lo p9only1 :=
      mem_skipTo hp9only1_pw (hp9only1_mem hp9_le_5573 hforb0_ok) hlo_le_p9
    exact checkP9ListOnly1_mem_sound hchk (pairwise_skipTo hp9only1_pw) hp9_in_skip hlo_le_p9 hp9_le_b
      hv_def hp9 hq hp9_29 hp9q hp9_odd hq_odd hv_pos hp9v hqv hE (by simpa using hn_eq) hn_lim
      hmax5 (fun r hr => by simpa using hdynForb r hr) hprim hsig_n
  · obtain ⟨p_stop, hp_stop_mem, hp_stop_cond⟩ := checkP9ListGen_exists_gt hchk
    have hp_stop_le : p_stop ≤ 5573 := hp9gen_le p_stop (mem_of_mem_skipTo hp_stop_mem)
    have hp9_le_5573 : p9 ≤ 5573 := by
      rcases hp_stop_cond with hgt_b | hge_lim_s
      · omega
      · by_contra hgt
        have hle_s : p_stop ≤ p9 := by omega
        have : v * p_stop * (p_stop + 2) ≤ v * p9 * (p9 + 2) := by gcongr
        omega
    have hp9_in_skip : p9 ∈ skipTo lo p9gen :=
      mem_skipTo hp9gen_pw (hp9gen_mem hp9_le_5573) hlo_le_p9
    have hforb_all : ∀ r ∈ forb0 ++ dynForb, ¬ r ∣ sigma 1 (p9 ^ e9) := by
      intro r hr
      rcases List.mem_append.mp hr with hr0 | hrd
      · exact hforb0 r hr0
      · exact hdynForb r hrd
    exact checkP9ListGen_mem_sound hchk (pairwise_skipTo hp9gen_pw) hp9_in_skip hlo_le_p9 hp9_le_b
      hp9 hq hp9_29 hp9q hp9_odd hq_odd he9 heq hv_pos hp9v hqv hE hn_eq hn_lim
      hmax5 hforb_all hprim hsig_n

lemma not_dvd_sigma_pp_of_excess {n p r E : ℕ} (hn0 : n ≠ 0)
    (hp : p.Prime) (hr : r.Prime) (hrn : r ∣ n) (hrE : ¬ r ∣ E)
    (hsig : sigma 1 n = 2 * n + E) :
    ¬ r ∣ sigma 1 (p ^ n.factorization p) := by
  intro hdvd
  have hpp_dvd : sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
    have hcop : Nat.Coprime (p ^ n.factorization p) (ordCompl[p] n) :=
      (Nat.coprime_ordCompl hp hn0).pow_left _
    have hmul : sigma 1 n = sigma 1 (p ^ n.factorization p) * sigma 1 (ordCompl[p] n) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
      exact isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hmul]; exact dvd_mul_right _ _
  have hr_sn : r ∣ sigma 1 n := hdvd.trans hpp_dvd
  rw [hsig] at hr_sn
  exact hrE ((Nat.dvd_add_right (dvd_mul_of_dvd_right hrn 2)).mp hr_sn)

lemma tail_abundancy_bound {w n : ℕ} {tail : List ℕ}
    (hn_eq : n = w * (tail.map (fun p => p ^ n.factorization p)).prod)
    (hcop : Nat.Coprime w (tail.map (fun p => p ^ n.factorization p)).prod)
    (hpr : ∀ p ∈ tail, p.Prime) (hnd : tail.Nodup)
    (hsig_gt : 2 * n < sigma 1 n) :
    2 * w * (tail.map (· - 1)).prod < sigma 1 w * tail.prod := by
  set P := (tail.map (fun p => p ^ n.factorization p)).prod
  have hP_pos : 0 < P := by
    apply List.prod_pos
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact pow_pos (hpr p hp).pos _
  have hsn : sigma 1 n = sigma 1 w * sigma 1 P := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsig_P : sigma 1 P * (tail.map (· - 1)).prod ≤ P * tail.prod := by
    have aux : ∀ (l : List ℕ), (∀ p ∈ l, p.Prime) → l.Nodup →
        sigma 1 (l.map (fun p => p ^ n.factorization p)).prod * (l.map (· - 1)).prod ≤
          (l.map (fun p => p ^ n.factorization p)).prod * l.prod := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons p ps ih =>
        intro hpr' hnd'
        rw [List.nodup_cons] at hnd'
        have hp : p.Prime := hpr' p (by simp)
        have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr' q (by simp [hq])
        have hcop_p : Nat.Coprime (p ^ n.factorization p) (ps.map (fun q => q ^ n.factorization q)).prod := by
          apply coprime_list_prod_right
          intro x hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          have hne : p ≠ q := fun h => hnd'.1 (h ▸ hq)
          exact ((Nat.coprime_primes hp (hps_pr q hq)).mpr hne).pow _ _
        simp only [List.map_cons, List.prod_cons]
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_p]
        have h1 : sigma 1 (p ^ n.factorization p) * (p - 1) ≤ p ^ n.factorization p * p := by
          have := sigma_prime_pow_mul_pred_add_one hp (n.factorization p)
          rw [pow_succ] at this
          omega
        have h2 := ih hps_pr hnd'.2
        calc sigma 1 (p ^ n.factorization p) * sigma 1 (ps.map (fun q => q ^ n.factorization q)).prod *
              ((p - 1) * (ps.map (· - 1)).prod)
            = (sigma 1 (p ^ n.factorization p) * (p - 1)) *
              (sigma 1 (ps.map (fun q => q ^ n.factorization q)).prod * (ps.map (· - 1)).prod) := by ring
          _ ≤ (p ^ n.factorization p * p) *
              ((ps.map (fun q => q ^ n.factorization q)).prod * ps.prod) := Nat.mul_le_mul h1 h2
          _ = p ^ n.factorization p * (ps.map (fun q => q ^ n.factorization q)).prod * (p * ps.prod) := by ring
    exact aux tail hpr hnd
  have hpred_pos : 0 < (tail.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := (hpr p hp).two_le; omega
  have h1 : 2 * w * (tail.map (· - 1)).prod * P < sigma 1 w * tail.prod * P := by
    calc 2 * w * (tail.map (· - 1)).prod * P = (2 * (w * P)) * (tail.map (· - 1)).prod := by ring
      _ < (sigma 1 w * sigma 1 P) * (tail.map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right (by rw [← hsn, ← hn_eq]; exact hsig_gt) hpred_pos
      _ = sigma 1 w * (sigma 1 P * (tail.map (· - 1)).prod) := by ring
      _ ≤ sigma 1 w * (P * tail.prod) := Nat.mul_le_mul_left _ hsig_P
      _ = sigma 1 w * tail.prod * P := by ring
  exact (Nat.mul_lt_mul_right hP_pos).mp h1

lemma tail_abundancy_vs_chain {w : ℕ} {avail tail : List ℕ}
    (hch : chainOk avail = true) (hq2 : ∀ q ∈ avail, 2 ≤ q)
    (hpw : tail.Pairwise (· < ·)) (hpr : ∀ p ∈ tail, p.Prime)
    (hlen : tail.length ≤ avail.length)
    (hhd : ∀ q p, avail.head? = some q → tail.head? = some p → q ≤ p)
    (hbound : 2 * w * (tail.map (· - 1)).prod < sigma 1 w * tail.prod) :
    2 * w * tailPred avail tail.length < sigma 1 w * tailProd avail tail.length := by
  rw [tailPred_eq, tailProd_eq]
  have hf2 := forall2_ge_of_chainOk hch hpw hpr hlen hhd
  have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => hq2 x (List.mem_of_mem_take hx))
  have hpred_av_pos : 0 < ((avail.take tail.length).map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hq2 y (List.mem_of_mem_take hy); omega
  have hpred_t_pos : 0 < (tail.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := (hpr y hy).two_le; omega
  have h1 : 2 * w * (tail.map (· - 1)).prod * ((avail.take tail.length).map (· - 1)).prod <
      sigma 1 w * tail.prod * ((avail.take tail.length).map (· - 1)).prod :=
    Nat.mul_lt_mul_of_pos_right hbound hpred_av_pos
  have h2 : sigma 1 w * tail.prod * ((avail.take tail.length).map (· - 1)).prod ≤
      sigma 1 w * (avail.take tail.length).prod * (tail.map (· - 1)).prod := by
    calc sigma 1 w * tail.prod * ((avail.take tail.length).map (· - 1)).prod
        = sigma 1 w * (tail.prod * ((avail.take tail.length).map (· - 1)).prod) := by ring
      _ ≤ sigma 1 w * ((tail.map (· - 1)).prod * (avail.take tail.length).prod) :=
          Nat.mul_le_mul_left _ hpp
      _ = sigma 1 w * (avail.take tail.length).prod * (tail.map (· - 1)).prod := by ring
  have h3 : (tail.map (· - 1)).prod * (2 * w * ((avail.take tail.length).map (· - 1)).prod) <
      (tail.map (· - 1)).prod * (sigma 1 w * (avail.take tail.length).prod) := by linarith
  exact (Nat.mul_lt_mul_left hpred_t_pos).mp h3

lemma list_prod_le_map_pow {n : ℕ} : ∀ {l : List ℕ},
    (∀ p ∈ l, 1 ≤ n.factorization p) →
    l.prod ≤ (l.map (fun p => p ^ n.factorization p)).prod
  | [], _ => le_rfl
  | p :: ps, hexp => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p ≤ p ^ n.factorization p := Nat.le_self_pow (by have := hexp p (by simp); omega) p
    exact Nat.mul_le_mul hp (list_prod_le_map_pow (fun q hq => hexp q (by simp [hq])))

lemma dfsExpLoop_sound : ∀ {fuel k pw sp w n p E max5 rmp rmd : ℕ}
    {forb0 dynForb : List ℕ} {cont : ℕ → ℕ → List ℕ → ℕ → Bool},
    dfsExpLoop w (sigma 1 w) p E forb0 dynForb max5 rmp rmd pw sp cont fuel = true →
    p.Prime → 1 ≤ n.factorization p → k ≤ n.factorization p →
    pw = p ^ k → sp = sigma 1 (p ^ k) →
    ¬ p ∣ w → 0 < w →
    w * p ^ n.factorization p * rmp < LIMIT →
    (∀ d, d ∣ n → d < n → sigma 1 d < 2 * d) →
    w * p ^ n.factorization p ∣ n → w * p ^ n.factorization p < n →
    (max5 = 0 ∨ ¬ max5 ∣ sigma 1 n) →
    (sigma 1 (w * p ^ n.factorization p) ∣ sigma 1 n) →
    (∀ r ∈ forb0, ¬ r ∣ sigma 1 (p ^ n.factorization p)) →
    (∀ r ∈ dynForb, ¬ r ∣ sigma 1 (p ^ n.factorization p)) →
    2 * (w * p ^ n.factorization p) * rmd < sigma 1 (w * p ^ n.factorization p) * rmp →
    (cont (w * p ^ n.factorization p) (sigma 1 (w * p ^ n.factorization p)) dynForb max5 = true → False) →
    False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp [dfsExpLoop] at hchk
  | fuel + 1, k, pw, sp, w, n, p, E, max5, rmp, rmd, forb0, dynForb, cont,
      hchk, hp, he1, hke, hpw, hsp, hpw_ndvd, hw_pos, hlim, hdef, hdvd_n, hlt_n,
      hmax5, hsig_dvd, hforb0, hdynForb, hab, hcont => by
    simp only [dfsExpLoop] at hchk
    have hpw_le : pw ≤ p ^ n.factorization p := by rw [hpw]; exact Nat.pow_le_pow_right hp.pos hke
    have hlim_cur : w * pw * rmp < LIMIT := by
      have : w * pw * rmp ≤ w * p ^ n.factorization p * rmp :=
        Nat.mul_le_mul_right rmp (Nat.mul_le_mul_left w hpw_le)
      omega
    rw [if_neg (by simp only [nle_eq_true]; omega)] at hchk
    have hcop_wp : Nat.Coprime w (p ^ k) :=
      ((hp.coprime_iff_not_dvd.mpr hpw_ndvd).symm).pow_right k
    have hsig_wk : sigma 1 (w * p ^ k) = sigma 1 w * sigma 1 (p ^ k) :=
      isMultiplicative_sigma.map_mul_of_coprime hcop_wp
    have hwk_dvd : w * p ^ k ∣ n :=
      (mul_dvd_mul_left w (pow_dvd_pow p hke)).trans hdvd_n
    have hwk_lt : w * p ^ k < n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hke)) hlt_n
    have hwk_def : sigma 1 w * sp < 2 * (w * pw) := by
      rw [hpw, hsp, ← hsig_wk]
      exact hdef _ hwk_dvd hwk_lt
    rw [if_neg (by simp only [nle_eq_true]; omega)] at hchk
    by_cases hkeq : k = n.factorization p
    · subst hkeq
      have hm5_ok : (neq max5 0 || !neq ((sigma 1 w * sp) % max5) 0) = true := by
        rw [hsp, ← hsig_wk]
        exact max5_ok_of_dvd_sigma hmax5 hsig_dvd
      have hforb0_ok : forbOk forb0 sp = true := by
        rw [hsp, forbOk_eq_true]
        intro r hr h0
        exact hforb0 r hr (Nat.dvd_of_mod_eq_zero h0)
      have hdyn_ok : forbOk dynForb sp = true := by
        rw [hsp, forbOk_eq_true]
        intro r hr h0
        exact hdynForb r hr (Nat.dvd_of_mod_eq_zero h0)
      have hab' : 2 * (w * pw) * rmd < sigma 1 w * sp * rmp := by
        rw [hpw, hsp, ← hsig_wk]; exact hab
      have hcond : (forbOk forb0 sp && forbOk dynForb sp &&
          (neq max5 0 || !neq ((sigma 1 w * sp) % max5) 0) &&
          nlt (2 * (w * pw) * rmd) (sigma 1 w * sp * rmp)) = true := by
        simp [hm5_ok, hforb0_ok, hdyn_ok, hab']
      rw [if_pos hcond] at hchk
      have hct : cont (w * pw) (sigma 1 w * sp) dynForb max5 = true := by
        cases hc : cont (w * pw) (sigma 1 w * sp) dynForb max5 with
        | false => simp [hc] at hchk
        | true => rfl
      rw [hpw, hsp, ← hsig_wk] at hct
      exact hcont hct
    · have hnext : dfsExpLoop w (sigma 1 w) p E forb0 dynForb max5 rmp rmd (pw * p) (sp * p + 1) cont fuel = true := by
        split_ifs at hchk <;> simp_all
      exact dfsExpLoop_sound (k := k + 1) hnext hp he1 (by omega)
        (by rw [hpw, pow_succ]) (by rw [hsp, sigma_prime_pow_succ hp])
        hpw_ndvd hw_pos hlim hdef hdvd_n hlt_n hmax5 hsig_dvd hforb0 hdynForb hab hcont

lemma dfsStep_sound : ∀ {avail : List ℕ} {k w n E max5 : ℕ} {forb0 dynForb tail : List ℕ}
    {nextFn : List ℕ → ℕ → ℕ → List ℕ → ℕ → Bool},
    dfsStep k w (sigma 1 w) E forb0 dynForb max5 nextFn avail = true →
    chainOk avail = true → (∀ q ∈ avail, 2 ≤ q) → (∀ q ∈ avail, Odd q) →
    1 ≤ k → tail.length = k + 1 →
    tail.Pairwise (· < ·) → (∀ p ∈ tail, p.Prime) →
    (∀ q p, avail.head? = some q → tail.head? = some p → q ≤ p) →
    0 < w → n ≠ 0 → 0 < E → n < LIMIT →
    n = w * (tail.map (fun p => p ^ n.factorization p)).prod →
    (∀ p ∈ tail, 1 ≤ n.factorization p) →
    (∀ p ∈ tail, ¬ p ∣ w) →
    (∀ d, d ∣ n → d < n → sigma 1 d < 2 * d) →
    (max5 = 0 ∨ ¬ max5 ∣ sigma 1 n) →
    (∀ r ∈ forb0, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E) →
    (∀ r ∈ dynForb, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E) →
    sigma 1 n = 2 * n + E →
    (∀ p tail' rest newDyn,
      tail = p :: tail' →
      chainOk rest = true → (∀ q ∈ rest, 2 ≤ q) → (∀ q ∈ rest, Odd q) →
      (∀ q r, rest.head? = some q → tail'.head? = some r → q ≤ r) →
      (∀ r ∈ newDyn, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E) →
      nextFn rest (w * p ^ n.factorization p) (sigma 1 (w * p ^ n.factorization p)) newDyn max5 = true → False) →
    False
  | [], _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp [dfsStep] at hchk
  | q :: rest, k, w, n, E, max5, forb0, dynForb, tail, nextFn,
      hchk, hch, hq2, hodd_av, hk1, hlen, hpw, hpr, hhd, hw_pos, hn0, hE, hn_lim, hn_eq,
      hexp, hndvd, hdef, hmax5, hforb0, hdynForb, hsig_n, hnext_fn => by
    simp only [dfsStep] at hchk
    by_cases hlen_r : rest.length < k
    · have hhl : hasLen rest k = false := by
        rw [← Bool.not_eq_true, hasLen_eq_true]; omega
      simp [hhl] at hchk
    · have hhl : hasLen rest k = true := hasLen_eq_true.mpr (by omega)
      simp only [hhl, Bool.not_true, Bool.false_eq_true, ite_false] at hchk
      have hcop_wt : Nat.Coprime w (tail.map (fun p => p ^ n.factorization p)).prod := by
        apply coprime_list_prod_right
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (((hpr p hp).coprime_iff_not_dvd.mpr (hndvd p hp)).symm).pow_right _
      have hsig_gt : 2 * n < sigma 1 n := by omega
      have htail_ab := tail_abundancy_vs_chain hch hq2 hpw hpr (by simp; omega) hhd
        (tail_abundancy_bound hn_eq hcop_wt hpr (hpw.imp Nat.ne_of_lt) hsig_gt)
      have hmp_eq : q * tailProd rest k = tailProd (q :: rest) (k + 1) := rfl
      have hmd_eq : (q - 1) * tailPred rest k = tailPred (q :: rest) (k + 1) := rfl
      rw [hlen] at htail_ab
      have hlim_q : w * tailProd (q :: rest) (k + 1) < LIMIT := by
        rw [tailProd_eq, ← hlen]
        have hf2 := forall2_ge_of_chainOk hch hpw hpr (by simp; omega) hhd
        have h1 := le_trans (prod_le_of_forall2 hf2) (list_prod_le_map_pow hexp)
        have h2 : w * ((q :: rest).take tail.length).prod ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul_left w h1
        omega
      have hprune_neg : ¬ (nle LIMIT (w * (q * tailProd rest k)) ||
          nle (sigma 1 w * (q * tailProd rest k)) (2 * w * ((q - 1) * tailPred rest k))) = true := by
        simp only [Bool.or_eq_true, nle_eq_true, not_or]
        rw [hmp_eq, hmd_eq]
        exact ⟨by omega, by omega⟩
      rw [if_neg hprune_neg] at hchk
      cases tail with
      | nil => simp at hlen
      | cons p tail' =>
        have hqp : q ≤ p := hhd q p rfl rfl
        have hch' : chainOk rest = true := by
          cases rest with
          | nil => rfl
          | cons q2 rest' =>
            simp only [chainOk, Bool.and_eq_true] at hch
            exact hch.2
        have hq2' : ∀ x ∈ rest, 2 ≤ x := fun x hx => hq2 x (by simp [hx])
        have hodd_av' : ∀ x ∈ rest, Odd x := fun x hx => hodd_av x (by simp [hx])
        by_cases hpeq : p = q
        · subst p
          have hq_pr : q.Prime := hpr q (by simp)
          have hq_dvd_n : q ∣ n := by
            rw [hn_eq, List.map_cons, List.prod_cons]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self q (by have := hexp q (by simp); omega)) _) w
          have hsw_dvd_sn : sigma 1 w ∣ sigma 1 n := by
            rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_wt]
            exact dvd_mul_right _ _
          have hq_sv_ok : ¬ (!neq (E % q) 0 && neq (sigma 1 w % q) 0) = true := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', neq_eq_false, neq_eq_true, not_and]
            intro hEq hmod0
            have hdvd_sn : q ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hmod0).trans hsw_dvd_sn
            rw [hsig_n] at hdvd_sn
            have hqE : q ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right hq_dvd_n 2)).mp hdvd_sn
            exact hEq (Nat.mod_eq_zero_of_dvd hqE)
          rw [if_neg hq_sv_ok] at hchk
          set newDyn := if !neq (E % q) 0 then q :: dynForb else dynForb
          have hnewDyn : ∀ r ∈ newDyn, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E := by
            intro r hr
            dsimp only [newDyn] at hr
            split_ifs at hr with hEq
            · rcases List.mem_cons.mp hr with rfl | hr'
              · exact ⟨hq_pr, hq_dvd_n, fun hd => by simp [Nat.mod_eq_zero_of_dvd hd] at hEq⟩
              · exact hdynForb r hr'
            · exact hdynForb r hr
          have hhd' : ∀ a b, rest.head? = some a → tail'.head? = some b → a ≤ b := by
            intro a b ha hb
            cases rest with
            | nil => simp at ha
            | cons q2 rest' =>
              simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
              cases tail' with
              | nil => simp at hb
              | cons p2 tail'' =>
                simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
                simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                exact allCompBetween_spec hch.1.2 (hpr p2 (by simp))
                  ((List.pairwise_cons.mp hpw).1 p2 (by simp))
          have hexp_ok : dfsExpLoop w (sigma 1 w) q E forb0 newDyn max5 (tailProd rest k) (tailPred rest k)
              q (q + 1) (nextFn rest) 16 = true := by
            cases he : dfsExpLoop w (sigma 1 w) q E forb0 newDyn max5 (tailProd rest k) (tailPred rest k)
                q (q + 1) (nextFn rest) 16 with
            | false => simp [he] at hchk
            | true => rfl
          have ht'_len : tail'.length = k := by simp at hlen; omega
          have ht'_pw : tail'.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
          have ht'_pr : ∀ x ∈ tail', x.Prime := fun x hx => hpr x (by simp [hx])
          have ht'_exp : ∀ x ∈ tail', 1 ≤ n.factorization x := fun x hx => hexp x (by simp [hx])
          have hn_eq' : n = (w * q ^ n.factorization q) *
              (tail'.map (fun x => x ^ n.factorization x)).prod := by
            conv_lhs => rw [hn_eq]
            simp only [List.map_cons, List.prod_cons, mul_assoc]
          have hcop_wq_t' : Nat.Coprime (w * q ^ n.factorization q)
              (tail'.map (fun x => x ^ n.factorization x)).prod := by
            apply coprime_list_prod_right
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            apply Nat.Coprime.pow_right
            apply Nat.Coprime.mul_left
            · exact ((ht'_pr y hy).coprime_iff_not_dvd.mpr (hndvd y (by simp [hy]))).symm
            · exact ((Nat.coprime_primes hq_pr (ht'_pr y hy)).mpr
                (Nat.ne_of_lt ((List.pairwise_cons.mp hpw).1 y hy))).pow_left _
          have hlim_wq : w * q ^ n.factorization q * tailProd rest k < LIMIT := by
            rw [tailProd_eq, ← ht'_len]
            have hf2 := forall2_ge_of_chainOk hch' ht'_pw ht'_pr (by omega) hhd'
            have h1 := le_trans (prod_le_of_forall2 hf2) (list_prod_le_map_pow ht'_exp)
            have h2 : w * q ^ n.factorization q * (rest.take tail'.length).prod ≤ n := by
              conv_rhs => rw [hn_eq']
              exact Nat.mul_le_mul_left _ h1
            omega
          have hlt_wq : w * q ^ n.factorization q < n := by
            have hgt1 : 1 < (tail'.map (fun x => x ^ n.factorization x)).prod := by
              cases tail' with
              | nil => simp at ht'_len; omega
              | cons y ys =>
                have hy_gt1 : 1 < y ^ n.factorization y :=
                  one_lt_pow₀ (ht'_pr y (by simp)).one_lt (by have := ht'_exp y (by simp); omega)
                have hys_pos : 1 ≤ (ys.map (fun x => x ^ n.factorization x)).prod := by
                  apply Nat.pos_of_ne_zero
                  exact List.prod_ne_zero (fun h0 => by
                    obtain ⟨z, hz, hz0⟩ := List.mem_map.mp h0
                    exact (pow_pos (ht'_pr z (by simp [hz])).pos _).ne' hz0)
                simp only [List.map_cons, List.prod_cons]
                nlinarith
            conv_rhs => rw [hn_eq']
            simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hgt1
              (Nat.mul_pos hw_pos (pow_pos hq_pr.pos _))
          have hab_wq : 2 * (w * q ^ n.factorization q) * tailPred rest k <
              sigma 1 (w * q ^ n.factorization q) * tailProd rest k := by
            rw [← ht'_len]
            exact tail_abundancy_vs_chain hch' hq2' ht'_pw ht'_pr (by omega) hhd'
              (tail_abundancy_bound hn_eq' hcop_wq_t' ht'_pr (ht'_pw.imp Nat.ne_of_lt) hsig_gt)
          have hsig_wq_dvd : sigma 1 (w * q ^ n.factorization q) ∣ sigma 1 n := by
            have hsn : sigma 1 n = sigma 1 (w * q ^ n.factorization q) *
                sigma 1 (tail'.map (fun x => x ^ n.factorization x)).prod := by
              conv_lhs => rw [hn_eq']
              exact isMultiplicative_sigma.map_mul_of_coprime hcop_wq_t'
            rw [hsn]
            exact dvd_mul_right _ _
          have hdvd_wq : w * q ^ n.factorization q ∣ n := by
            conv_rhs => rw [hn_eq']
            exact dvd_mul_right _ _
          have hforb0_q : ∀ r ∈ forb0, ¬ r ∣ sigma 1 (q ^ n.factorization q) := by
            intro r hr
            obtain ⟨hrp, hrn, hrE⟩ := hforb0 r hr
            exact not_dvd_sigma_pp_of_excess hn0 hq_pr hrp hrn hrE hsig_n
          have hdyn_q : ∀ r ∈ newDyn, ¬ r ∣ sigma 1 (q ^ n.factorization q) := by
            intro r hr
            obtain ⟨hrp, hrn, hrE⟩ := hnewDyn r hr
            exact not_dvd_sigma_pp_of_excess hn0 hq_pr hrp hrn hrE hsig_n
          exact dfsExpLoop_sound (k := 1) hexp_ok hq_pr (hexp q (by simp)) (hexp q (by simp))
            (by simp) (by rw [pow_one, sigma_prime_pow_one hq_pr])
            (hndvd q (by simp)) hw_pos hlim_wq hdef hdvd_wq hlt_wq
            hmax5 hsig_wq_dvd hforb0_q hdyn_q hab_wq
            (fun h => hnext_fn q tail' rest newDyn rfl hch' hq2' hodd_av' hhd' hnewDyn h)
        · have hqlt : q < p := lt_of_le_of_ne hqp (Ne.symm hpeq)
          have hhd' : ∀ a b, rest.head? = some a → (p :: tail').head? = some b → a ≤ b := by
            intro a b ha hb
            cases rest with
            | nil => simp at ha
            | cons q2 rest' =>
              simp only [List.head?_cons, Option.some.injEq] at ha hb
              subst ha; subst hb
              simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
              exact allCompBetween_spec hch.1.2 (hpr p (by simp)) hqlt
          have hnext : dfsStep k w (sigma 1 w) E forb0 dynForb max5 nextFn rest = true := by
            revert hchk
            generalize (if (!neq (E % q) 0) && neq (sigma 1 w % q) 0 then true else
              dfsExpLoop w (sigma 1 w) q E forb0 (if !neq (E % q) 0 then q :: dynForb else dynForb) max5
                (tailProd rest k) (tailPred rest k) q (q + 1) (nextFn rest) 16) = ok
            intro hchk
            cases ok with
            | false => simp at hchk
            | true => simpa using hchk
          exact dfsStep_sound hnext hch' hq2' hodd_av' hk1 hlen hpw hpr hhd' hw_pos hn0 hE hn_lim hn_eq
            hexp hndvd hdef hmax5 hforb0 hdynForb hsig_n hnext_fn

lemma dfsP8_sound {p9only1 p9gen avail : List ℕ} {w n E max5 : ℕ} {forb0 dynForb tail : List ℕ}
    (hchk : dfsP8 p9only1 p9gen avail w (sigma 1 w) E forb0 dynForb max5 = true)
    (hp9only1_pw : p9only1.Pairwise (· < ·)) (hp9gen_pw : p9gen.Pairwise (· < ·))
    (hp9only1_le : ∀ x ∈ p9only1, x ≤ 5573) (hp9gen_le : ∀ x ∈ p9gen, x ≤ 5573)
    (hp9gen_mem : ∀ p ∈ tail, p ≤ 5573 → p ∈ p9gen)
    (hp9only1_mem : ∀ p ∈ tail, p ≤ 5573 → forbOk forb0 (p + 1) = true → p ∈ p9only1)
    (hch : chainOk avail = true) (hq2 : ∀ q ∈ avail, 2 ≤ q) (hodd_av : ∀ q ∈ avail, Odd q)
    (hlen : tail.length = 3) (hpw : tail.Pairwise (· < ·)) (hpr : ∀ p ∈ tail, p.Prime)
    (hodd_t : ∀ p ∈ tail, Odd p) (hhd_23 : ∀ p ∈ tail, 23 ≤ p)
    (hhd : ∀ q p, avail.head? = some q → tail.head? = some p → q ≤ p)
    (hw_pos : 0 < w) (hn0 : n ≠ 0) (hE : 0 < E) (hn_lim : n < LIMIT)
    (hn_eq : n = w * (tail.map (fun p => p ^ n.factorization p)).prod)
    (hexp : ∀ p ∈ tail, 1 ≤ n.factorization p) (hndvd : ∀ p ∈ tail, ¬ p ∣ w)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hmax5 : max5 = 0 ∨ ¬ max5 ∣ sigma 1 n)
    (hforb0 : ∀ r ∈ forb0, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E)
    (hdynForb : ∀ r ∈ dynForb, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E)
    (hsig_n : sigma 1 n = 2 * n + E) : False := by
  have hdef : ∀ d, d ∣ n → d < n → sigma 1 d < 2 * d := by
    intro d hd1 hd2
    have hd := hprim d (Nat.mem_properDivisors.mpr ⟨hd1, hd2⟩)
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  apply dfsStep_sound hchk hch hq2 hodd_av (by omega) hlen hpw hpr hhd hw_pos hn0 hE hn_lim hn_eq
    hexp hndvd hdef hmax5 hforb0 hdynForb hsig_n
  intro p8 tail' rest newDyn hteq hch' hq2' hodd_av' hhd' hnf hnext
  subst hteq
  rcases tail' with _ | ⟨p9, _ | ⟨q, _ | ⟨_, _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · cases rest with
    | nil => simp at hnext
    | cons p9_min rest' =>
      have hp8_pr : p8.Prime := hpr p8 (by simp)
      have hp9_pr : p9.Prime := hpr p9 (by simp)
      have hq_pr : q.Prime := hpr q (by simp)
      have hp8_lt_p9 : p8 < p9 := (List.pairwise_cons.mp hpw).1 p9 (by simp)
      have hp8_lt_q : p8 < q := (List.pairwise_cons.mp hpw).1 q (by simp)
      have hp9_lt_q : p9 < q := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 q (by simp)
      have hp9_ndvd_v : ¬ p9 ∣ w * p8 ^ n.factorization p8 := by
        intro hd
        rcases hp9_pr.dvd_mul.mp hd with h1 | h2
        · exact hndvd p9 (by simp) h1
        · have := (Nat.prime_dvd_prime_iff_eq hp9_pr hp8_pr).mp (hp9_pr.dvd_of_dvd_pow h2)
          omega
      have hq_ndvd_v : ¬ q ∣ w * p8 ^ n.factorization p8 := by
        intro hd
        rcases hq_pr.dvd_mul.mp hd with h1 | h2
        · exact hndvd q (by simp) h1
        · have := (Nat.prime_dvd_prime_iff_eq hq_pr hp8_pr).mp (hq_pr.dvd_of_dvd_pow h2)
          omega
      have hn_eq' : n = (w * p8 ^ n.factorization p8) * p9 ^ n.factorization p9 * q ^ n.factorization q := by
        conv_lhs => rw [hn_eq]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        ring
      have hforb0_9 : ∀ r ∈ forb0, ¬ r ∣ sigma 1 (p9 ^ n.factorization p9) := by
        intro r hr
        obtain ⟨hrp, hrn, hrE⟩ := hforb0 r hr
        exact not_dvd_sigma_pp_of_excess hn0 hp9_pr hrp hrn hrE hsig_n
      have hdyn_9 : ∀ r ∈ newDyn, ¬ r ∣ sigma 1 (p9 ^ n.factorization p9) := by
        intro r hr
        obtain ⟨hrp, hrn, hrE⟩ := hnf r hr
        exact not_dvd_sigma_pp_of_excess hn0 hp9_pr hrp hrn hrE hsig_n
      have hp9_29 : 29 ≤ p9 := by
        have hp8_23 : 23 ≤ p8 := hhd_23 p8 (by simp)
        by_contra hlt29
        interval_cases p9 <;> first | omega | (revert hp9_pr; decide)
      exact checkLeaf9_sound hnext hp9only1_pw hp9gen_pw hp9only1_le hp9gen_le
        (hp9gen_mem p9 (by simp)) (hp9only1_mem p9 (by simp))
        hp9_pr hq_pr hp9_29 (hhd' p9_min p9 rfl rfl) hp9_lt_q
        (hodd_av' p9_min (by simp)) (hodd_t p9 (by simp)) (hodd_t q (by simp))
        (hexp p9 (by simp)) (hexp q (by simp)) (Nat.mul_pos hw_pos (pow_pos hp8_pr.pos _))
        hp9_ndvd_v hq_ndvd_v hE hn_eq' hn_lim hmax5 hforb0_9 hdyn_9 hprim hsig_n
  · simp at hlen

lemma dfsP7_sound {p9only1 p9gen avail : List ℕ} {w n E max5 : ℕ} {forb0 dynForb tail : List ℕ}
    (hchk : dfsP7 p9only1 p9gen avail w (sigma 1 w) E forb0 dynForb max5 = true)
    (hp9only1_pw : p9only1.Pairwise (· < ·)) (hp9gen_pw : p9gen.Pairwise (· < ·))
    (hp9only1_le : ∀ x ∈ p9only1, x ≤ 5573) (hp9gen_le : ∀ x ∈ p9gen, x ≤ 5573)
    (hp9gen_mem : ∀ p ∈ tail, p ≤ 5573 → p ∈ p9gen)
    (hp9only1_mem : ∀ p ∈ tail, p ≤ 5573 → forbOk forb0 (p + 1) = true → p ∈ p9only1)
    (hch : chainOk avail = true) (hq2 : ∀ q ∈ avail, 2 ≤ q) (hodd_av : ∀ q ∈ avail, Odd q)
    (hlen : tail.length = 4) (hpw : tail.Pairwise (· < ·)) (hpr : ∀ p ∈ tail, p.Prime)
    (hodd_t : ∀ p ∈ tail, Odd p) (hhd_23 : ∀ p ∈ tail, 23 ≤ p)
    (hhd : ∀ q p, avail.head? = some q → tail.head? = some p → q ≤ p)
    (hw_pos : 0 < w) (hn0 : n ≠ 0) (hE : 0 < E) (hn_lim : n < LIMIT)
    (hn_eq : n = w * (tail.map (fun p => p ^ n.factorization p)).prod)
    (hexp : ∀ p ∈ tail, 1 ≤ n.factorization p) (hndvd : ∀ p ∈ tail, ¬ p ∣ w)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hmax5 : max5 = 0 ∨ ¬ max5 ∣ sigma 1 n)
    (hforb0 : ∀ r ∈ forb0, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E)
    (hdynForb : ∀ r ∈ dynForb, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E)
    (hsig_n : sigma 1 n = 2 * n + E) : False := by
  have hdef : ∀ d, d ∣ n → d < n → sigma 1 d < 2 * d := by
    intro d hd1 hd2
    have hd := hprim d (Nat.mem_properDivisors.mpr ⟨hd1, hd2⟩)
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  apply dfsStep_sound hchk hch hq2 hodd_av (by omega) hlen hpw hpr hhd hw_pos hn0 hE hn_lim hn_eq
    hexp hndvd hdef hmax5 hforb0 hdynForb hsig_n
  intro p7 tail' rest newDyn hteq hch' hq2' hodd_av' hhd' hnf hnext
  subst hteq
  have hp7_pr : p7.Prime := hpr p7 (by simp)
  have hndvd' : ∀ p ∈ tail', ¬ p ∣ w * p7 ^ n.factorization p7 := by
    intro p hp hd
    rcases (hpr p (by simp [hp])).dvd_mul.mp hd with h1 | h2
    · exact hndvd p (by simp [hp]) h1
    · have := (Nat.prime_dvd_prime_iff_eq (hpr p (by simp [hp])) hp7_pr).mp
        ((hpr p (by simp [hp])).dvd_of_dvd_pow h2)
      have := (List.pairwise_cons.mp hpw).1 p hp
      omega
  have hn_eq' : n = (w * p7 ^ n.factorization p7) * (tail'.map (fun p => p ^ n.factorization p)).prod := by
    conv_lhs => rw [hn_eq]
    simp only [List.map_cons, List.prod_cons, mul_assoc]
  exact dfsP8_sound hnext hp9only1_pw hp9gen_pw hp9only1_le hp9gen_le
    (fun p hp => hp9gen_mem p (by simp [hp])) (fun p hp => hp9only1_mem p (by simp [hp]))
    hch' hq2' hodd_av' (by simp at hlen; omega)
    (List.pairwise_cons.mp hpw).2 (fun p hp => hpr p (by simp [hp]))
    (fun p hp => hodd_t p (by simp [hp])) (fun p hp => hhd_23 p (by simp [hp])) hhd'
    (Nat.mul_pos hw_pos (pow_pos hp7_pr.pos _)) hn0 hE hn_lim hn_eq'
    (fun p hp => hexp p (by simp [hp])) hndvd' hprim hmax5 hforb0 hnf hsig_n

lemma dfsP6_sound {p9only1 p9gen avail : List ℕ} {w n E max5 : ℕ} {forb0 dynForb tail : List ℕ}
    (hchk : dfsP6 p9only1 p9gen avail w (sigma 1 w) E forb0 dynForb max5 = true)
    (hp9only1_pw : p9only1.Pairwise (· < ·)) (hp9gen_pw : p9gen.Pairwise (· < ·))
    (hp9only1_le : ∀ x ∈ p9only1, x ≤ 5573) (hp9gen_le : ∀ x ∈ p9gen, x ≤ 5573)
    (hp9gen_mem : ∀ p ∈ tail, p ≤ 5573 → p ∈ p9gen)
    (hp9only1_mem : ∀ p ∈ tail, p ≤ 5573 → forbOk forb0 (p + 1) = true → p ∈ p9only1)
    (hch : chainOk avail = true) (hq2 : ∀ q ∈ avail, 2 ≤ q) (hodd_av : ∀ q ∈ avail, Odd q)
    (hlen : tail.length = 5) (hpw : tail.Pairwise (· < ·)) (hpr : ∀ p ∈ tail, p.Prime)
    (hodd_t : ∀ p ∈ tail, Odd p) (hhd_23 : ∀ p ∈ tail, 23 ≤ p)
    (hhd : ∀ q p, avail.head? = some q → tail.head? = some p → q ≤ p)
    (hw_pos : 0 < w) (hn0 : n ≠ 0) (hE : 0 < E) (hn_lim : n < LIMIT)
    (hn_eq : n = w * (tail.map (fun p => p ^ n.factorization p)).prod)
    (hexp : ∀ p ∈ tail, 1 ≤ n.factorization p) (hndvd : ∀ p ∈ tail, ¬ p ∣ w)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hmax5 : max5 = 0 ∨ ¬ max5 ∣ sigma 1 n)
    (hforb0 : ∀ r ∈ forb0, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E)
    (hdynForb : ∀ r ∈ dynForb, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E)
    (hsig_n : sigma 1 n = 2 * n + E) : False := by
  have hdef : ∀ d, d ∣ n → d < n → sigma 1 d < 2 * d := by
    intro d hd1 hd2
    have hd := hprim d (Nat.mem_properDivisors.mpr ⟨hd1, hd2⟩)
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  apply dfsStep_sound hchk hch hq2 hodd_av (by omega) hlen hpw hpr hhd hw_pos hn0 hE hn_lim hn_eq
    hexp hndvd hdef hmax5 hforb0 hdynForb hsig_n
  intro p6 tail' rest newDyn hteq hch' hq2' hodd_av' hhd' hnf hnext
  subst hteq
  have hp6_pr : p6.Prime := hpr p6 (by simp)
  have hndvd' : ∀ p ∈ tail', ¬ p ∣ w * p6 ^ n.factorization p6 := by
    intro p hp hd
    rcases (hpr p (by simp [hp])).dvd_mul.mp hd with h1 | h2
    · exact hndvd p (by simp [hp]) h1
    · have := (Nat.prime_dvd_prime_iff_eq (hpr p (by simp [hp])) hp6_pr).mp
        ((hpr p (by simp [hp])).dvd_of_dvd_pow h2)
      have := (List.pairwise_cons.mp hpw).1 p hp
      omega
  have hn_eq' : n = (w * p6 ^ n.factorization p6) * (tail'.map (fun p => p ^ n.factorization p)).prod := by
    conv_lhs => rw [hn_eq]
    simp only [List.map_cons, List.prod_cons, mul_assoc]
  exact dfsP7_sound hnext hp9only1_pw hp9gen_pw hp9only1_le hp9gen_le
    (fun p hp => hp9gen_mem p (by simp [hp])) (fun p hp => hp9only1_mem p (by simp [hp]))
    hch' hq2' hodd_av' (by simp at hlen; omega)
    (List.pairwise_cons.mp hpw).2 (fun p hp => hpr p (by simp [hp]))
    (fun p hp => hodd_t p (by simp [hp])) (fun p hp => hhd_23 p (by simp [hp])) hhd'
    (Nat.mul_pos hw_pos (pow_pos hp6_pr.pos _)) hn0 hE hn_lim hn_eq'
    (fun p hp => hexp p (by simp [hp])) hndvd' hprim hmax5 hforb0 hnf hsig_n

lemma dfsFixedExp_sound : ∀ {fuel k pw sp w n p E max5 rmp rmd : ℕ}
    {isFirst : Bool} {forb0 : List ℕ} {cont : ℕ → ℕ → ℕ → Bool},
    dfsFixedExp w (sigma 1 w) p E forb0 max5 rmp rmd pw sp k isFirst cont fuel = true →
    p.Prime → 1 ≤ n.factorization p → k ≤ n.factorization p →
    pw = p ^ k → sp = sigma 1 (p ^ k) →
    ¬ p ∣ w → 0 < w →
    (isFirst = true → E = 50 → n.factorization p < 2) →
    (isFirst = true → p = 5) →
    w * p ^ n.factorization p * rmp < LIMIT →
    (∀ d, d ∣ n → d < n → sigma 1 d < 2 * d) →
    w * p ^ n.factorization p ∣ n → w * p ^ n.factorization p < n →
    (max5 = 0 ∨ ¬ max5 ∣ sigma 1 n) →
    (sigma 1 (w * p ^ n.factorization p) ∣ sigma 1 n) →
    (∀ r ∈ forb0, ¬ r ∣ sigma 1 (p ^ n.factorization p)) →
    2 * (w * p ^ n.factorization p) * rmd < sigma 1 (w * p ^ n.factorization p) * rmp →
    sigma 1 n = 2 * n + E →
    (∀ m5, (m5 = 0 ∨ ¬ m5 ∣ sigma 1 n) →
      cont (w * p ^ n.factorization p) (sigma 1 (w * p ^ n.factorization p)) m5 = true → False) →
    False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp [dfsFixedExp] at hchk
  | fuel + 1, k, pw, sp, w, n, p, E, max5, rmp, rmd, isFirst, forb0, cont,
      hchk, hp, he1, hke, hpw, hsp, hpw_ndvd, hw_pos, hE50, hp5, hlim, hdef, hdvd_n, hlt_n,
      hmax5, hsig_dvd, hforb0, hab, hsig_n, hcont => by
    simp only [dfsFixedExp] at hchk
    have hE50_neg : ¬ (isFirst && neq E 50 && nle 2 k) = true := by
      simp only [Bool.and_eq_true, neq_eq_true, nle_eq_true, not_and]
      intro h1 h2
      have := hE50 h1.1 h1.2
      omega
    rw [if_neg hE50_neg] at hchk
    have hpw_le : pw ≤ p ^ n.factorization p := by rw [hpw]; exact Nat.pow_le_pow_right hp.pos hke
    have hlim_cur : w * pw * rmp < LIMIT := by
      have : w * pw * rmp ≤ w * p ^ n.factorization p * rmp :=
        Nat.mul_le_mul_right rmp (Nat.mul_le_mul_left w hpw_le)
      omega
    rw [if_neg (by simp only [nle_eq_true]; omega)] at hchk
    have hcop_wp : Nat.Coprime w (p ^ k) :=
      ((hp.coprime_iff_not_dvd.mpr hpw_ndvd).symm).pow_right k
    have hsig_wk : sigma 1 (w * p ^ k) = sigma 1 w * sigma 1 (p ^ k) :=
      isMultiplicative_sigma.map_mul_of_coprime hcop_wp
    have hwk_dvd : w * p ^ k ∣ n :=
      (mul_dvd_mul_left w (pow_dvd_pow p hke)).trans hdvd_n
    have hwk_lt : w * p ^ k < n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hke)) hlt_n
    have hwk_def : sigma 1 w * sp < 2 * (w * pw) := by
      rw [hpw, hsp, ← hsig_wk]
      exact hdef _ hwk_dvd hwk_lt
    rw [if_neg (by simp only [nle_eq_true]; omega)] at hchk
    by_cases hkeq : k = n.factorization p
    · subst hkeq
      set m5 := if isFirst && neq E 10 && nle 2 (n.factorization p) then 25 else max5
      have hm5_prop : m5 = 0 ∨ ¬ m5 ∣ sigma 1 n := by
        dsimp only [m5]
        split_ifs with h10
        · right
          simp only [Bool.and_eq_true, neq_eq_true, nle_eq_true] at h10
          have hp5' : p = 5 := hp5 h10.1.1
          have h25n : 25 ∣ n := by
            have h1 : 5 ^ 2 ∣ p ^ n.factorization p := by
              have hge2 : 2 ≤ n.factorization 5 := hp5' ▸ h10.2
              rw [hp5']
              exact pow_dvd_pow 5 hge2
            exact h1.trans ((dvd_mul_left _ w).trans hdvd_n)
          intro h25s
          rw [hsig_n, h10.1.2] at h25s
          have h25_10 : 25 ∣ 10 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h25n 2)).mp h25s
          omega
        · exact hmax5
      have hm5_ok : (neq m5 0 || !neq ((sigma 1 w * sp) % m5) 0) = true := by
        rw [hsp, ← hsig_wk]
        exact max5_ok_of_dvd_sigma hm5_prop hsig_dvd
      have hforb0_ok : forbOk forb0 sp = true := by
        rw [hsp, forbOk_eq_true]
        intro r hr h0
        exact hforb0 r hr (Nat.dvd_of_mod_eq_zero h0)
      have hab' : 2 * (w * pw) * rmd < sigma 1 w * sp * rmp := by
        rw [hpw, hsp, ← hsig_wk]; exact hab
      have hcond : (forbOk forb0 sp && (neq m5 0 || !neq ((sigma 1 w * sp) % m5) 0) &&
          nlt (2 * (w * pw) * rmd) (sigma 1 w * sp * rmp)) = true := by
        simp [hm5_ok, hforb0_ok, hab']
      change (if !(if forbOk forb0 sp && (neq m5 0 || !neq ((sigma 1 w * sp) % m5) 0) &&
          nlt (2 * (w * pw) * rmd) (sigma 1 w * sp * rmp) then
          cont (w * pw) (sigma 1 w * sp) m5 else true) then false else _) = true at hchk
      rw [if_pos hcond] at hchk
      have hct : cont (w * pw) (sigma 1 w * sp) m5 = true := by
        cases hc : cont (w * pw) (sigma 1 w * sp) m5 with
        | false => simp [hc] at hchk
        | true => rfl
      rw [hpw, hsp, ← hsig_wk] at hct
      exact hcont m5 hm5_prop hct
    · have hnext : dfsFixedExp w (sigma 1 w) p E forb0 max5 rmp rmd (pw * p) (sp * p + 1) (k + 1) isFirst cont fuel = true := by
        split_ifs at hchk <;> simp_all
      exact dfsFixedExp_sound (k := k + 1) hnext hp he1 (by omega)
        (by rw [hpw, pow_succ]) (by rw [hsp, sigma_prime_pow_succ hp])
        hpw_ndvd hw_pos hE50 hp5 hlim hdef hdvd_n hlt_n hmax5 hsig_dvd hforb0 hab hsig_n hcont

lemma dfsFixed_sound : ∀ {p9only1 p9gen fixed avail tail : List ℕ} {w n E max5 : ℕ}
    {forb0 : List ℕ} {isFirst : Bool},
    dfsFixed p9only1 p9gen fixed avail w (sigma 1 w) E forb0 max5 isFirst = true →
    p9only1.Pairwise (· < ·) → p9gen.Pairwise (· < ·) →
    (∀ x ∈ p9only1, x ≤ 5573) → (∀ x ∈ p9gen, x ≤ 5573) →
    (∀ p ∈ tail, p ≤ 5573 → p ∈ p9gen) →
    (∀ p ∈ tail, p ≤ 5573 → forbOk forb0 (p + 1) = true → p ∈ p9only1) →
    chainOk avail = true → (∀ q ∈ avail, 2 ≤ q) → (∀ q ∈ avail, Odd q) → 5 ≤ avail.length →
    tail.length = 5 →
    (fixed ++ tail).Pairwise (· < ·) → (∀ p ∈ fixed ++ tail, p.Prime) →
    (∀ p ∈ tail, Odd p) → (∀ p ∈ tail, 23 ≤ p) →
    (∀ q p, avail.head? = some q → tail.head? = some p → q ≤ p) →
    (isFirst = true → E = 50 → n.factorization 5 < 2) →
    (isFirst = true → fixed.head? = some 5) →
    0 < w → n ≠ 0 → 0 < E → n < LIMIT →
    n = w * ((fixed ++ tail).map (fun p => p ^ n.factorization p)).prod →
    (∀ p ∈ fixed ++ tail, 1 ≤ n.factorization p) →
    (∀ p ∈ fixed ++ tail, ¬ p ∣ w) →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    (max5 = 0 ∨ ¬ max5 ∣ sigma 1 n) →
    (∀ r ∈ forb0, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E) →
    sigma 1 n = 2 * n + E →
    False
  | p9only1, p9gen, [], avail, tail, w, n, E, max5, forb0, isFirst,
      hchk, hp9only1_pw, hp9gen_pw, hp9only1_le, hp9gen_le, hp9gen_mem, hp9only1_mem,
      hch, hq2, hodd_av, _, hlen, hpw, hpr, hodd_t, hhd_23, hhd, _, _,
      hw_pos, hn0, hE, hn_lim, hn_eq, hexp, hndvd, hprim, hmax5, hforb0, hsig_n => by
    simp only [dfsFixed] at hchk
    simp only [List.nil_append] at hpw hpr hn_eq hexp hndvd
    exact dfsP6_sound hchk hp9only1_pw hp9gen_pw hp9only1_le hp9gen_le hp9gen_mem hp9only1_mem
      hch hq2 hodd_av hlen hpw hpr hodd_t hhd_23 hhd hw_pos hn0 hE hn_lim
      hn_eq hexp hndvd hprim hmax5 hforb0 (by simp) hsig_n
  | p9only1, p9gen, p :: rest, avail, tail, w, n, E, max5, forb0, isFirst,
      hchk, hp9only1_pw, hp9gen_pw, hp9only1_le, hp9gen_le, hp9gen_mem, hp9only1_mem,
      hch, hq2, hodd_av, hav5, hlen, hpw, hpr, hodd_t, hhd_23, hhd, hE50, hhd5,
      hw_pos, hn0, hE, hn_lim, hn_eq, hexp, hndvd, hprim, hmax5, hforb0, hsig_n => by
    simp only [dfsFixed] at hchk
    have hp_pr : p.Prime := hpr p (by simp)
    have hcop_wt : Nat.Coprime w (((p :: rest) ++ tail).map (fun x => x ^ n.factorization x)).prod := by
      apply coprime_list_prod_right
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (((hpr y hy).coprime_iff_not_dvd.mpr (hndvd y hy)).symm).pow_right _
    have hp_dvd_n : p ∣ n := by
      rw [hn_eq, List.cons_append, List.map_cons, List.prod_cons]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p (by have := hexp p (by simp); omega)) _) w
    have hsw_dvd_sn : sigma 1 w ∣ sigma 1 n := by
      rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_wt]
      exact dvd_mul_right _ _
    have hp_sv_ok : ¬ (!neq (E % p) 0 && neq (sigma 1 w % p) 0) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', neq_eq_false, neq_eq_true, not_and]
      intro hEp hmod0
      have hdvd_sn : p ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hmod0).trans hsw_dvd_sn
      rw [hsig_n] at hdvd_sn
      have hpE : p ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right hp_dvd_n 2)).mp hdvd_sn
      exact hEp (Nat.mod_eq_zero_of_dvd hpE)
    rw [if_neg hp_sv_ok] at hchk
    have hdef : ∀ d, d ∣ n → d < n → sigma 1 d < 2 * d := by
      intro d hd1 hd2
      have hd := hprim d (Nat.mem_properDivisors.mpr ⟨hd1, hd2⟩)
      unfold Nat.Deficient at hd
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    have hrmp_eq : listProd rest * tailProd avail 5 = rest.prod * (avail.take 5).prod := by
      rw [listProd_eq, tailProd_eq]
    have hrmd_eq : listPred rest * tailPred avail 5 =
        (rest.map (· - 1)).prod * ((avail.take 5).map (· - 1)).prod := by
      rw [listPred_eq, tailPred_eq]
    have hn_eq' : n = (w * p ^ n.factorization p) *
        ((rest ++ tail).map (fun x => x ^ n.factorization x)).prod := by
      conv_lhs => rw [hn_eq]
      simp only [List.cons_append, List.map_cons, List.prod_cons, mul_assoc]
    have hrt_pw : (rest ++ tail).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hrt_pr : ∀ x ∈ rest ++ tail, x.Prime := fun x hx => hpr x (by simp [hx])
    have hrt_exp : ∀ x ∈ rest ++ tail, 1 ≤ n.factorization x := fun x hx => hexp x (by simp [hx])
    have hrt_ndvd : ∀ x ∈ rest ++ tail, ¬ x ∣ w * p ^ n.factorization p := by
      intro x hx hd
      rcases (hrt_pr x hx).dvd_mul.mp hd with h1 | h2
      · exact hndvd x (by simp [hx]) h1
      · have := (Nat.prime_dvd_prime_iff_eq (hrt_pr x hx) hp_pr).mp ((hrt_pr x hx).dvd_of_dvd_pow h2)
        have := (List.pairwise_cons.mp hpw).1 x hx
        omega
    have hcop_wp_rt : Nat.Coprime (w * p ^ n.factorization p)
        ((rest ++ tail).map (fun x => x ^ n.factorization x)).prod := by
      apply coprime_list_prod_right
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (((hrt_pr y hy).coprime_iff_not_dvd.mpr (hrt_ndvd y hy)).symm).pow_right _
    have htail_pw : tail.Pairwise (· < ·) := (List.pairwise_append.mp hrt_pw).2.1
    have htail_pr : ∀ x ∈ tail, x.Prime := fun x hx => hrt_pr x (by simp [hx])
    have hf2 := forall2_ge_of_chainOk hch htail_pw htail_pr (by omega) hhd
    have hlim_wp : w * p ^ n.factorization p * (listProd rest * tailProd avail 5) < LIMIT := by
      rw [hrmp_eq]
      have h1 : (avail.take 5).prod ≤ tail.prod := by rw [← hlen]; exact prod_le_of_forall2 hf2
      have h2 : rest.prod * tail.prod = (rest ++ tail).prod := (List.prod_append).symm
      have h3 : (rest ++ tail).prod ≤ ((rest ++ tail).map (fun x => x ^ n.factorization x)).prod :=
        list_prod_le_map_pow hrt_exp
      have h4 : w * p ^ n.factorization p * (rest.prod * (avail.take 5).prod) ≤ n := by
        conv_rhs => rw [hn_eq']
        exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left rest.prod h1) (h2 ▸ h3))
      omega
    have hlt_wp : w * p ^ n.factorization p < n := by
      have hgt1 : 1 < ((rest ++ tail).map (fun x => x ^ n.factorization x)).prod := by
        cases hrt : rest ++ tail with
        | nil =>
          have : (rest ++ tail).length = 0 := by rw [hrt]; rfl
          rw [List.length_append, hlen] at this; omega
        | cons y ys =>
          have hy_mem : y ∈ rest ++ tail := by rw [hrt]; simp
          have hy_gt1 : 1 < y ^ n.factorization y :=
            one_lt_pow₀ (hrt_pr y hy_mem).one_lt (by have := hrt_exp y hy_mem; omega)
          have hys_pos : 1 ≤ (ys.map (fun x => x ^ n.factorization x)).prod := by
            apply Nat.pos_of_ne_zero
            exact List.prod_ne_zero (fun h0 => by
              obtain ⟨z, hz, hz0⟩ := List.mem_map.mp h0
              have hz_mem : z ∈ rest ++ tail := by rw [hrt]; simp [hz]
              exact (pow_pos (hrt_pr z hz_mem).pos _).ne' hz0)
          simp only [List.map_cons, List.prod_cons]
          nlinarith
      conv_rhs => rw [hn_eq']
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hgt1
        (Nat.mul_pos hw_pos (pow_pos hp_pr.pos _))
    have hab_wp : 2 * (w * p ^ n.factorization p) *
        (listPred rest * tailPred avail 5) <
        sigma 1 (w * p ^ n.factorization p) *
        (listProd rest * tailProd avail 5) := by
      rw [hrmp_eq, hrmd_eq]
      have hab_rt := tail_abundancy_bound hn_eq' hcop_wp_rt hrt_pr (hrt_pw.imp Nat.ne_of_lt) (by omega)
      rw [List.map_append, List.prod_append, List.prod_append] at hab_rt
      have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => hq2 x (List.mem_of_mem_take hx))
      rw [hlen] at hpp
      have hpred_av_pos : 0 < ((avail.take 5).map (· - 1)).prod := by
        apply List.prod_pos
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have := hq2 y (List.mem_of_mem_take hy); omega
      have hpred_t_pos : 0 < (tail.map (· - 1)).prod := by
        apply List.prod_pos
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have := (htail_pr y hy).two_le; omega
      have h1 : 2 * (w * p ^ n.factorization p) * ((rest.map (· - 1)).prod * (tail.map (· - 1)).prod) *
          ((avail.take 5).map (· - 1)).prod <
          sigma 1 (w * p ^ n.factorization p) * (rest.prod * tail.prod) *
          ((avail.take 5).map (· - 1)).prod :=
        Nat.mul_lt_mul_of_pos_right hab_rt hpred_av_pos
      have h2 : sigma 1 (w * p ^ n.factorization p) * (rest.prod * tail.prod) *
          ((avail.take 5).map (· - 1)).prod ≤
          sigma 1 (w * p ^ n.factorization p) * (rest.prod * (avail.take 5).prod) *
          (tail.map (· - 1)).prod := by
        calc sigma 1 (w * p ^ n.factorization p) * (rest.prod * tail.prod) * ((avail.take 5).map (· - 1)).prod
            = sigma 1 (w * p ^ n.factorization p) * rest.prod * (tail.prod * ((avail.take 5).map (· - 1)).prod) := by ring
          _ ≤ sigma 1 (w * p ^ n.factorization p) * rest.prod * ((tail.map (· - 1)).prod * (avail.take 5).prod) :=
              Nat.mul_le_mul_left _ hpp
          _ = sigma 1 (w * p ^ n.factorization p) * (rest.prod * (avail.take 5).prod) * (tail.map (· - 1)).prod := by ring
      have h3 : (tail.map (· - 1)).prod * (2 * (w * p ^ n.factorization p) *
            ((rest.map (· - 1)).prod * ((avail.take 5).map (· - 1)).prod)) <
          (tail.map (· - 1)).prod * (sigma 1 (w * p ^ n.factorization p) *
            (rest.prod * (avail.take 5).prod)) := by linarith
      exact (Nat.mul_lt_mul_left hpred_t_pos).mp h3
    have hsig_wp_dvd : sigma 1 (w * p ^ n.factorization p) ∣ sigma 1 n := by
      have hsn : sigma 1 n = sigma 1 (w * p ^ n.factorization p) *
          sigma 1 ((rest ++ tail).map (fun x => x ^ n.factorization x)).prod := by
        conv_lhs => rw [hn_eq']
        exact isMultiplicative_sigma.map_mul_of_coprime hcop_wp_rt
      rw [hsn]
      exact dvd_mul_right _ _
    have hdvd_wp : w * p ^ n.factorization p ∣ n := by
      conv_rhs => rw [hn_eq']
      exact dvd_mul_right _ _
    have hforb0_p : ∀ r ∈ forb0, ¬ r ∣ sigma 1 (p ^ n.factorization p) := by
      intro r hr
      obtain ⟨hrp, hrn, hrE⟩ := hforb0 r hr
      exact not_dvd_sigma_pp_of_excess hn0 hp_pr hrp hrn hrE hsig_n
    have hp5 : isFirst = true → p = 5 := by
      intro hf
      have := hhd5 hf
      simp only [List.head?_cons, Option.some.injEq] at this
      exact this
    have hE50' : isFirst = true → E = 50 → n.factorization p < 2 := by
      intro hf he50
      rw [hp5 hf]
      exact hE50 hf he50
    exact dfsFixedExp_sound (k := 1) hchk hp_pr (hexp p (by simp)) (hexp p (by simp))
      (by simp) (by rw [pow_one, sigma_prime_pow_one hp_pr])
      (hndvd p (by simp)) hw_pos hE50' hp5 hlim_wp hdef hdvd_wp hlt_wp
      hmax5 hsig_wp_dvd hforb0_p hab_wp hsig_n
      (fun m5 hm5 hnext =>
        dfsFixed_sound hnext hp9only1_pw hp9gen_pw hp9only1_le hp9gen_le hp9gen_mem hp9only1_mem
          hch hq2 hodd_av hav5 hlen hrt_pw hrt_pr hodd_t hhd_23 hhd
          (by intro h; simp at h) (by intro h; simp at h)
          (Nat.mul_pos hw_pos (pow_pos hp_pr.pos _)) hn0 hE hn_lim hn_eq'
          hrt_exp hrt_ndvd hprim hm5 hforb0 hsig_n)


def coreSpecs : List (List ℕ × ℕ × List ℕ) :=
  [([5, 7, 11, 13, 17, 19], 16, [2, 10]),
   ([5, 7, 11, 13, 17, 23], 51, [2, 10, 50]),
   ([5, 7, 11, 13, 17, 29], 45, [2, 10]),
   ([5, 7, 11, 13, 17, 31], 28, [2, 10]),
   ([5, 7, 11, 13, 17, 37], 40, [2, 10]),
   ([5, 7, 11, 13, 17, 41], 51, [2, 10, 50]),
   ([5, 7, 11, 13, 17, 43], 46, [2, 10]),
   ([5, 7, 11, 13, 17, 47], 51, [2, 10, 50]),
   ([5, 7, 11, 13, 17, 53], 51, [2, 10, 50]),
   ([5, 7, 11, 13, 17, 59], 51, [2, 10, 50]),
   ([5, 7, 11, 13, 17, 61], 51, [2, 10, 50]),
   ([5, 7, 11, 13, 19, 23], 58, [2, 10, 22]),
   ([5, 7, 11, 13, 19, 29], 58, [2, 10, 22]),
   ([5, 7, 11, 13, 19, 31], 35, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 19, 37], 35, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 19, 41], 35, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 19, 43], 35, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 19, 47], 58, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 19, 53], 58, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 19, 59], 58, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 23, 29], 39, [2, 10, 22, 38]),
   ([5, 7, 11, 13, 23, 31], 34, [2, 10, 22]),
   ([5, 7, 11, 13, 23, 37], 34, [2, 10, 22]),
   ([5, 7, 11, 13, 23, 41], 51, [2, 10, 22, 38, 50]),
   ([5, 7, 11, 13, 23, 43], 46, [2, 10, 22, 38]),
   ([5, 7, 11, 13, 23, 47], 58, [2, 10, 22, 38, 50]),
   ([5, 7, 11, 13, 29, 31], 34, [2, 10, 22]),
   ([5, 7, 11, 13, 29, 37], 40, [2, 10, 22]),
   ([5, 7, 11, 13, 29, 41], 45, [2, 10, 22, 38]),
   ([5, 7, 11, 13, 29, 43], 40, [2, 10, 22, 38]),
   ([5, 7, 11, 13, 31, 37], 35, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 31, 41], 35, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 31, 43], 35, [2, 10, 22, 34]),
   ([5, 7, 11, 13, 37, 41], 40, [2, 10, 22, 34]),
   ([5, 7, 11, 17, 19, 23], 22, [2, 10, 14]),
   ([5, 7, 11, 17, 19, 29], 51, [2, 10, 14, 50]),
   ([5, 7, 11, 17, 19, 31], 46, [2, 10, 14]),
   ([5, 7, 11, 17, 19, 37], 40, [2, 10, 14]),
   ([5, 7, 11, 17, 19, 41], 51, [2, 10, 14, 50]),
   ([5, 7, 11, 17, 19, 43], 46, [2, 10, 14]),
   ([5, 7, 11, 17, 23, 29], 51, [2, 10, 14, 26, 38, 50]),
   ([5, 7, 11, 17, 23, 31], 28, [2, 10, 14, 26]),
   ([5, 7, 11, 17, 23, 37], 33, [2, 10, 14, 26]),
   ([5, 7, 11, 17, 23, 41], 51, [2, 10, 14, 26, 38, 50]),
   ([5, 7, 11, 17, 29, 31], 28, [2, 10, 14, 26]),
   ([5, 7, 11, 17, 29, 37], 40, [2, 10, 14, 26]),
   ([5, 7, 11, 17, 31, 37], 28, [2, 10, 14, 26]),
   ([5, 7, 11, 19, 23, 29], 45, [2, 10, 14, 22]),
   ([5, 7, 11, 19, 23, 31], 46, [2, 10, 14, 22]),
   ([5, 7, 11, 19, 23, 37], 34, [2, 10, 14, 22]),
   ([5, 7, 11, 19, 23, 41], 46, [2, 10, 14, 22]),
   ([5, 7, 11, 19, 29, 31], 34, [2, 10, 14, 22]),
   ([5, 7, 11, 19, 29, 37], 40, [2, 10, 14, 22]),
   ([5, 7, 11, 23, 29, 31], 34, [2, 10, 14, 22, 26]),
   ([5, 7, 13, 17, 19, 23], 70, [2, 10, 34]),
   ([5, 7, 13, 17, 19, 29], 64, [2, 10]),
   ([5, 7, 13, 17, 19, 31], 47, [2, 10, 34, 46]),
   ([5, 7, 13, 17, 19, 37], 47, [2, 10, 34, 46]),
   ([5, 7, 13, 17, 19, 41], 70, [2, 10, 34]),
   ([5, 7, 13, 17, 23, 29], 69, [2, 10, 62]),
   ([5, 7, 13, 17, 23, 31], 35, [2, 10, 34]),
   ([5, 7, 13, 17, 23, 37], 70, [2, 10, 34]),
   ([5, 7, 13, 17, 29, 31], 76, [2, 10]),
   ([5, 7, 13, 19, 23, 29], 82, [2, 10, 22, 46]),
   ([5, 7, 13, 19, 23, 31], 47, [2, 10, 22, 34, 46]),
   ([5, 7, 13, 19, 29, 31], 47, [2, 10, 22, 46]),
   ([5, 7, 17, 19, 23, 29], 69, [2, 10, 14, 38]),
   ([5, 11, 13, 17, 19, 23], 64, [2, 10, 26, 62])]

theorem coreSpecs_fst_eq : coreSpecs.map Prod.fst = validPrefixes6 := by decide

def checkCoreSpecMeta (x : List ℕ × ℕ × List ℕ) : Bool :=
  let ps := x.1
  let C := x.2.1
  let bad := x.2.2
  checkCore ps C bad &&
  decide (1616615 ≤ ps.prod) &&
  decide (C ≤ 82) &&
  decide (ps.length = 6) &&
  decide (ps.head? = some 5) &&
  tightlySorted ps &&
  ps.all (fun p => decide (5 ≤ p) && decide (p ≤ 61) && isPrimeFast p) &&
  (!bad.contains 50 || (ps.contains 7 && ps.contains 11 && (ps.contains 13 || ps.contains 17))) &&
  decide (19 ≤ ps.getLastD 0) &&
  decide (5 ≤ (primes144.dropWhile (· ≤ ps.getLastD 0)).length)

theorem coreSpecs_drop68 : coreSpecs.drop 68 = [] := by decide

set_option maxRecDepth 8000 in
theorem coreSpecs_meta0 : ((coreSpecs.drop 0).take 17).all checkCoreSpecMeta = true := by decide +kernel
set_option maxRecDepth 8000 in
theorem coreSpecs_meta1 : ((coreSpecs.drop 17).take 17).all checkCoreSpecMeta = true := by decide +kernel
set_option maxRecDepth 8000 in
theorem coreSpecs_meta2 : ((coreSpecs.drop 34).take 17).all checkCoreSpecMeta = true := by decide +kernel
set_option maxRecDepth 8000 in
theorem coreSpecs_meta3 : ((coreSpecs.drop 51).take 17).all checkCoreSpecMeta = true := by decide +kernel

lemma mem_take_drop_of_getElem {α : Type*} {L : List α} {k m i : ℕ}
    (hi : i < L.length) (hlo : k ≤ i) (hhi : i < k + m) :
    L[i] ∈ (L.drop k).take m := by
  have h1 : i - k < (L.drop k).length := by simp; omega
  have h2 : i - k < ((L.drop k).take m).length := by simp; omega
  have heq : ((L.drop k).take m)[i - k]'h2 = L[i] := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [← heq]
  exact List.getElem_mem h2

theorem coreSpecs_metaAll {x : List ℕ × ℕ × List ℕ} (hx : x ∈ coreSpecs) :
    checkCoreSpecMeta x = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlen : coreSpecs.length ≤ 68 := by
    have h := congrArg List.length coreSpecs_drop68
    simp at h
    omega
  by_cases h0 : i < 17
  · exact List.all_eq_true.mp coreSpecs_meta0 _ (mem_take_drop_of_getElem hi (by omega) h0)
  by_cases h1 : i < 34
  · exact List.all_eq_true.mp coreSpecs_meta1 _ (mem_take_drop_of_getElem hi (by omega) h1)
  by_cases h2 : i < 51
  · exact List.all_eq_true.mp coreSpecs_meta2 _ (mem_take_drop_of_getElem hi (by omega) h2)
  · exact List.all_eq_true.mp coreSpecs_meta3 _ (mem_take_drop_of_getElem hi (by omega) (by omega))

def checkCoreDFS (x : List ℕ × ℕ × List ℕ) : Bool :=
  x.2.2.all (fun E => checkCoreE x.1 E)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coreSpecs_dfs_0_E2 : checkCoreE [5, 7, 11, 13, 17, 19] 2 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem coreSpecs_dfs_0_E10 : checkCoreE [5, 7, 11, 13, 17, 19] 10 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coreSpecs_dfs_1_E2 : checkCoreE [5, 7, 11, 13, 17, 23] 2 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem coreSpecs_dfs_1_E10 : checkCoreE [5, 7, 11, 13, 17, 23] 10 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coreSpecs_dfs_1_E50 : checkCoreE [5, 7, 11, 13, 17, 23] 50 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coreSpecs_dfs_c1 : ((coreSpecs.drop 2).take 22).all checkCoreDFS = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coreSpecs_dfs_c2 : ((coreSpecs.drop 24).take 22).all checkCoreDFS = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coreSpecs_dfs_c3 : ((coreSpecs.drop 46).take 22).all checkCoreDFS = true := by decide +kernel

theorem coreSpecs_dfsAll {x : List ℕ × ℕ × List ℕ} (hx : x ∈ coreSpecs) :
    checkCoreDFS x = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlen : coreSpecs.length ≤ 68 := by
    have h := congrArg List.length coreSpecs_drop68
    simp at h
    omega
  by_cases hi0 : i = 0
  · subst hi0
    change ([2, 10] : List ℕ).all (fun E => checkCoreE [5, 7, 11, 13, 17, 19] E) = true
    simp [coreSpecs_dfs_0_E2, coreSpecs_dfs_0_E10]
  by_cases hi1 : i = 1
  · subst hi1
    change ([2, 10, 50] : List ℕ).all (fun E => checkCoreE [5, 7, 11, 13, 17, 23] E) = true
    simp [coreSpecs_dfs_1_E2, coreSpecs_dfs_1_E10, coreSpecs_dfs_1_E50]
  by_cases h1 : i < 24
  · exact List.all_eq_true.mp coreSpecs_dfs_c1 _ (mem_take_drop_of_getElem hi (by omega) h1)
  by_cases h2 : i < 46
  · exact List.all_eq_true.mp coreSpecs_dfs_c2 _ (mem_take_drop_of_getElem hi (by omega) h2)
  · exact List.all_eq_true.mp coreSpecs_dfs_c3 _ (mem_take_drop_of_getElem hi (by omega) (by omega))


lemma sigma_prime_pow_even_of_odd_exp {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    2 ∣ sigma 1 (p ^ (2 * k + 1)) := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, pow_one, sigma_prime_pow_one hp]
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨m + 1, by omega⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [h1, sigma_prime_pow_succ hp, sigma_prime_pow_succ hp]
    obtain ⟨a, ha⟩ := ih
    obtain ⟨m, rfl⟩ := hp_odd
    refine ⟨a * (2 * m + 1) * (2 * m + 1) + m + 1, ?_⟩
    rw [ha]
    ring

lemma two_dvd_sigma_of_odd_exp {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hp_odd : Odd p)
    (hodd_exp : ¬ 2 ∣ m.factorization p) : 2 ∣ ∑ d ∈ m.divisors, d := by
  have hk : m.factorization p = 2 * (m.factorization p / 2) + 1 := by omega
  have h2p : 2 ∣ sigma 1 (p ^ m.factorization p) :=
    hk ▸ sigma_prime_pow_even_of_odd_exp hp hp_odd
  have hcop : Nat.Coprime (p ^ m.factorization p) (ordCompl[p] m) :=
    (Nat.coprime_ordCompl hp hm0).pow_left _
  have hsm : sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [← sigma_one_apply, hsm]
  exact dvd_mul_of_dvd_left h2p _

lemma four_dvd_sigma_of_two_odd_exps {n p1 p2 : ℕ} (hn0 : n ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2)
    (ho1 : Odd p1) (ho2 : Odd p2)
    (he1 : ¬ 2 ∣ n.factorization p1) (he2 : ¬ 2 ∣ n.factorization p2) :
    4 ∣ ∑ d ∈ n.divisors, d := by
  set a1 := n.factorization p1
  set a2 := n.factorization p2
  have h2p1 : 2 ∣ sigma 1 (p1 ^ a1) := by
    have hk : a1 = 2 * (a1 / 2) + 1 := by omega
    exact hk ▸ sigma_prime_pow_even_of_odd_exp hp1 ho1
  have h2p2 : 2 ∣ sigma 1 (p2 ^ a2) := by
    have hk : a2 = 2 * (a2 / 2) + 1 := by omega
    exact hk ▸ sigma_prime_pow_even_of_odd_exp hp2 ho2
  have hcop12 : Nat.Coprime (p1 ^ a1) (p2 ^ a2) :=
    ((Nat.coprime_primes hp1 hp2).mpr hne).pow _ _
  have hdvd12 : p1 ^ a1 * p2 ^ a2 ∣ n :=
    hcop12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p1) (Nat.ordProj_dvd n p2)
  set rem := n / (p1 ^ a1 * p2 ^ a2)
  have hmul : p1 ^ a1 * p2 ^ a2 * rem = n :=
    Nat.mul_div_cancel' hdvd12
  have hcop_rem : Nat.Coprime (p1 ^ a1 * p2 ^ a2) rem := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.pow_left
      apply hp1.coprime_iff_not_dvd.mpr
      intro hdiv
      have hpow : p1 ^ (a1 + 1) ∣ n := by
        rw [pow_succ, ← hmul]
        calc p1 ^ a1 * p1 ∣ p1 ^ a1 * rem := mul_dvd_mul_left _ hdiv
          _ ∣ (p1 ^ a1 * p2 ^ a2) * rem := mul_dvd_mul_right (dvd_mul_right _ _) _
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp1 hn0).mp hpow
      omega
    · apply Nat.Coprime.pow_left
      apply hp2.coprime_iff_not_dvd.mpr
      intro hdiv
      have hpow : p2 ^ (a2 + 1) ∣ n := by
        rw [pow_succ, ← hmul]
        calc p2 ^ a2 * p2 ∣ p2 ^ a2 * rem := mul_dvd_mul_left _ hdiv
          _ ∣ (p1 ^ a1 * p2 ^ a2) * rem := mul_dvd_mul_right (dvd_mul_left _ _) _
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hn0).mp hpow
      omega
  have hsn : sigma 1 n = sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 rem := by
    conv_lhs => rw [← hmul]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_rem,
      isMultiplicative_sigma.map_mul_of_coprime hcop12]
  rw [← sigma_one_apply, hsn]
  exact (mul_dvd_mul h2p1 h2p2).trans (dvd_mul_right _ _)

lemma core_squarefree {ps : List ℕ} (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ p ∈ ps, p.Prime) :
    Squarefree ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : p.Prime := hpr p (by simp)
    have hcop : Nat.Coprime p ps.prod :=
      coprime_list_prod_right (fun q hq =>
        (Nat.coprime_primes hp (hpr q (by simp [hq]))).mpr ((List.pairwise_cons.mp hpw).1 q hq))
    rw [List.prod_cons]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih (List.pairwise_cons.mp hpw).2
      (fun q hq => hpr q (by simp [hq]))⟩

lemma list_prod_dvd_of_prime_dvd {w : ℕ} : ∀ {l : List ℕ},
    l.Pairwise (· ≠ ·) → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, p ∣ w) → l.prod ∣ w
  | [], _, _, _ => one_dvd w
  | p :: ps, hpw, hpr, hdvd => by
    have hp : p.Prime := hpr p (by simp)
    have hcop : Nat.Coprime p ps.prod :=
      coprime_list_prod_right (fun q hq =>
        (Nat.coprime_primes hp (hpr q (by simp [hq]))).mpr ((List.pairwise_cons.mp hpw).1 q hq))
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (by simp))
      (list_prod_dvd_of_prime_dvd (List.pairwise_cons.mp hpw).2
        (fun q hq => hpr q (by simp [hq])) (fun q hq => hdvd q (by simp [hq])))


lemma mem_of_mem_dropWhile {α : Type*} {p : α → Bool} : ∀ {l : List α} {x : α},
    x ∈ l.dropWhile p → x ∈ l
  | [], _, h => h
  | a :: as, x, h => by
    simp only [List.dropWhile] at h
    cases hpa : p a with
    | true =>
      rw [hpa] at h
      exact List.mem_cons_of_mem a (mem_of_mem_dropWhile h)
    | false =>
      rw [hpa] at h
      exact h

lemma forall2_take {α β : Type*} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β} (k : ℕ),
    List.Forall₂ R l1 l2 → List.Forall₂ R (l1.take k) (l2.take k)
  | _, _, 0, _ => by simp
  | [], [], _ + 1, _ => by simp
  | _ :: _, _ :: _, k + 1, List.Forall₂.cons h1 h2 => List.Forall₂.cons h1 (forall2_take k h2)

lemma forall2_getElem {α β : Type*} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β},
    List.Forall₂ R l1 l2 → ∀ (i : ℕ) (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]
  | [], [], _, _, h1, _ => by simp at h1
  | a :: as, b :: bs, List.Forall₂.cons hab hrest, 0, _, _ => hab
  | a :: as, b :: bs, List.Forall₂.cons _ hrest, i + 1, h1, h2 =>
    forall2_getElem hrest i (by simp at h1; omega) (by simp at h2; omega)

lemma chainOk_dropWhile {p : ℕ → Bool} : ∀ {l : List ℕ},
    chainOk l = true → chainOk (l.dropWhile p) = true
  | [], _ => rfl
  | [a], _ => by
    simp only [List.dropWhile]
    cases p a <;> rfl
  | a :: b :: rest, h => by
    simp only [List.dropWhile]
    cases p a with
    | true =>
      simp only [chainOk, Bool.and_eq_true] at h
      exact chainOk_dropWhile h.2
    | false => exact h

lemma head_dropWhile_ge {l : List ℕ} {lastP q p : ℕ}
    (hch : chainOk l = true) (hlast : lastP ∈ l)
    (hp : p.Prime) (hgt : lastP < p)
    (hhd : (l.dropWhile (· ≤ lastP)).head? = some q) : q ≤ p := by
  induction l with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hlast
      subst hlast
      simp [List.dropWhile] at hhd
    | cons b rest' =>
      simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
      rcases List.mem_cons.mp hlast with rfl | hmem
      · have hdw : (lastP :: b :: rest').dropWhile (· ≤ lastP) = (b :: rest').dropWhile (· ≤ lastP) := by
          simp [List.dropWhile]
        rw [hdw] at hhd
        have hb_gt : ¬ decide (b ≤ lastP) = true := by simp; omega
        have hdw2 : (b :: rest').dropWhile (· ≤ lastP) = b :: rest' := by
          simp [List.dropWhile, hb_gt]
        rw [hdw2, List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        exact allCompBetween_spec hch.1.2 hp hgt
      · have ha_lt : a < lastP := by
          have hpw : (a :: b :: rest').Pairwise (· < ·) := by
            have aux : ∀ {xs : List ℕ}, chainOk xs = true → xs.Pairwise (· < ·) := by
              intro xs
              induction xs with
              | nil => intro _; exact .nil
              | cons x xs' ihx =>
                cases xs' with
                | nil => intro _; exact .cons (by simp) .nil
                | cons y ys =>
                  intro hxy
                  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hxy
                  have hpw' := ihx hxy.2
                  refine .cons ?_ hpw'
                  intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact hxy.1.1
                  · exact hxy.1.1.trans ((List.pairwise_cons.mp hpw').1 z hz')
            exact aux (by simp [chainOk, hch.1.1, hch.1.2, hch.2])
          exact (List.pairwise_cons.mp hpw).1 lastP hmem
        have hdw : (a :: b :: rest').dropWhile (· ≤ lastP) = (b :: rest').dropWhile (· ≤ lastP) := by
          simp [List.dropWhile, ha_lt.le]
        rw [hdw] at hhd
        exact ih hch.2 hmem hhd

lemma prod_map_eq_finset_prod_of_nodup {l : List ℕ} {g : ℕ → ℕ} (hnd : l.Nodup) :
    (l.map g).prod = ∏ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hna), ih hnd']

lemma primes144_contains_61 : ∀ p, p.Prime → 5 ≤ p → p ≤ 61 → p ∈ primes144 := by
  intro p hp h5 h61
  interval_cases p <;> first | decide | (exfalso; revert hp; decide)

lemma prod_erase_ge_take10 {ps : List ℕ} {p : ℕ}
    (hlen : ps.length = 11) (hpw : ps.Pairwise (· < ·)) (hpr : ∀ x ∈ ps, x.Prime)
    (hpmem : p ∈ ps) :
    (ps.take 10).prod ≤ ∏ x ∈ ps.toFinset.erase p, x := by
  have hnd : ps.Nodup := hpw.imp Nat.ne_of_lt
  have hprod_all : ps.prod = ∏ x ∈ ps.toFinset, x := by
    rw [List.prod_toFinset _ hnd]; simp
  have hps_split : ps = ps.take 10 ++ [ps[10]] := by
    have h1 := List.take_append_drop 10 ps
    have hdrop : ps.drop 10 = [ps[10]] := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; omega
      subst hi0
      simp
    rw [← hdrop, h1]
  have hp_le_last : p ≤ ps[10] := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpmem
    by_cases h10 : i = 10
    · subst h10; exact le_refl _
    · exact (List.pairwise_iff_getElem.mp hpw i 10 hi (by omega) (by omega)).le
  have hmul_eq : p * ∏ x ∈ ps.toFinset.erase p, x = (ps.take 10).prod * ps[10] := by
    have h1 := Finset.mul_prod_erase ps.toFinset (fun x => x) (List.mem_toFinset.mpr hpmem)
    rw [h1, ← hprod_all]
    conv_lhs => rw [hps_split, List.prod_append, List.prod_singleton]
  have hp_pos : 0 < p := (hpr p hpmem).pos
  have hle : p * (ps.take 10).prod ≤ p * ∏ x ∈ ps.toFinset.erase p, x := by
    rw [hmul_eq, mul_comm p]
    exact Nat.mul_le_mul_left _ hp_le_last
  exact Nat.le_of_mul_le_mul_left hle hp_pos

set_option maxRecDepth 2000 in
theorem odd_weird_eleven :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 11 → n.Pseudoperfect := by
  intro n hn ho ha hprim h3 hcard
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  set ps := n.primeFactors.sort (· ≤ ·)
  obtain ⟨hpw, hpr, hlen_card, _, _⟩ := sort_primeFactors_spec (n := n)
  change ps.Pairwise (· < ·) at hpw
  change ∀ p ∈ ps, p.Prime at hpr
  change ps.length = n.primeFactors.card at hlen_card
  have hlen : ps.length = 11 := by rw [hlen_card, hcard]
  have hnd : ps.Nodup := hpw.imp Nat.ne_of_lt
  have hP6_mem_vp : ps.take 6 ∈ validPrefixes6 := classify_support_eleven ho ha h3 hcard
  rw [← coreSpecs_fst_eq] at hP6_mem_vp
  obtain ⟨spec, hspec_mem, hspec_fst⟩ := List.mem_map.mp hP6_mem_vp
  rcases spec with ⟨P6, C, bad⟩
  simp only at hspec_fst
  have hmeta := coreSpecs_metaAll hspec_mem
  have hdfs_ok := coreSpecs_dfsAll hspec_mem
  simp only [checkCoreSpecMeta, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk_core, hu_ge⟩, hC_le⟩, hP6_len⟩, hP6_hd5⟩, hP6_sort⟩, hP6_range⟩, h50_cond⟩, hlast19⟩, hav_len⟩
  have hmem_pf : ∀ x, x ∈ ps ↔ x ∈ n.primeFactors := fun x => Finset.mem_sort (· ≤ ·)
  have hps_ge5 : ∀ p ∈ ps, 5 ≤ p := by
    intro p hp
    have hpp := hpr p hp
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors ((hmem_pf p).mp hp)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpdvd)
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpdvd
    have := hpp.two_le
    by_contra hlt5
    interval_cases p <;> simp_all <;> norm_num at hpp
  have hps_odd : ∀ p ∈ ps, Odd p := by
    intro p hp
    have hpp := hpr p hp
    have h5 := hps_ge5 p hp
    exact hpp.odd_of_ne_two (by omega)
  have hhd_22 : ∀ q p, primes22.head? = some q → ps.head? = some p → q ≤ p := by
    intro q p hq hp
    have hq5 : q = 5 := by
      have : primes22.head? = some 5 := by decide
      rw [this] at hq
      exact (Option.some.inj hq).symm
    subst hq5
    exact hps_ge5 p (List.mem_of_head? hp)
  have hlen22 : ps.length ≤ primes22.length := by rw [hlen]; decide
  have hf2_11 := forall2_ge_of_chainOk primes22_chainOk hpw hpr hlen22 hhd_22
  have htake9_prod_ge : 33426748355 ≤ (ps.take 9).prod := by
    have h1 : List.Forall₂ (· ≤ ·) ((primes22.take 11).take 9) (ps.take 9) := by
      rw [← hlen]; exact forall2_take 9 hf2_11
    have h2 := prod_le_of_forall2 h1
    have h3 : ((primes22.take 11).take 9).prod = 33426748355 := by decide
    omega
  have htake10_prod_ge : 1236789689135 ≤ (ps.take 10).prod := by
    have h1 : List.Forall₂ (· ≤ ·) ((primes22.take 11).take 10) (ps.take 10) := by
      rw [← hlen]; exact forall2_take 10 hf2_11
    have h2 := prod_le_of_forall2 h1
    have h3 : ((primes22.take 11).take 10).prod = 1236789689135 := by decide
    omega
  set q := ps[10]
  have hq_mem : q ∈ ps := List.getElem_mem (by omega)
  have hq : q.Prime := hpr q hq_mem
  have hq41 : 41 ≤ q := by
    have h2 := forall2_getElem hf2_11 10 (by simp [hlen]; decide) (by omega)
    have h3 : (primes22.take ps.length)[10]'(by simp [hlen]; decide) = 41 := by
      have h30 : (primes22.take 11)[10]'(by decide) = 41 := by decide
      simpa only [hlen] using h30
    omega
  set P10 := ps.take 10
  have hps_eq_P10_q : ps = P10 ++ [q] := by
    have h1 := List.take_append_drop 10 ps
    have hdrop : ps.drop 10 = [q] := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; omega
      subst hi0
      simp [q]
    rw [← hdrop, h1]
  have hP10_le_173000 : ∀ p ∈ P10, 5 ≤ p ∧ p ≤ 173000 := by
    intro p hp
    refine ⟨hps_ge5 p (List.mem_of_mem_take hp), ?_⟩
    have hp9_lt_q : ps[9] < q := List.pairwise_iff_getElem.mp hpw 9 10 (by omega) (by omega) (by omega)
    have hp_le_p9 : p ≤ ps[9] := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi10 : i < 10 := by simp [P10, hlen] at hi; omega
      rw [List.getElem_take]
      by_cases hi9 : i = 9
      · subst hi9; exact le_refl _
      · exact (List.pairwise_iff_getElem.mp hpw i 9 (by omega) (by omega) (by omega)).le
    have hps_dvd_n : ps.prod ∣ n :=
      list_prod_dvd_of_prime_dvd (hpw.imp Nat.ne_of_lt) hpr
        (fun x hx => Nat.dvd_of_mem_primeFactors ((hmem_pf x).mp hx))
    have hps_le_n : ps.prod ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hps_dvd_n
    have hps_split9 : ps.prod = (ps.take 9).prod * ps[9] * q := by
      have h1 : ps = ps.take 9 ++ [ps[9], q] := by
        have htd := List.take_append_drop 9 ps
        have hdrop : ps.drop 9 = [ps[9], q] := by
          apply List.ext_getElem (by simp [hlen])
          intro i hi1 hi2
          have hi_lt : i < 2 := by simp at hi2; omega
          interval_cases i <;> simp [q]
        rw [← hdrop, htd]
      conv_lhs => rw [h1, List.prod_append, List.prod_cons, List.prod_singleton]
      ring
    have hsq_lt : 33426748355 * ps[9] * ps[9] < 10 ^ 21 := by
      have h1 : 33426748355 * ps[9] * ps[9] ≤ (ps.take 9).prod * ps[9] * q := by
        calc 33426748355 * ps[9] * ps[9] ≤ (ps.take 9).prod * ps[9] * ps[9] :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htake9_prod_ge)
          _ ≤ (ps.take 9).prod * ps[9] * q := Nat.mul_le_mul_left _ hp9_lt_q.le
      rw [← hps_split9] at h1
      omega
    by_contra hgt
    have : 173000 ≤ ps[9] := by omega
    nlinarith
  -- Split n = w * q ^ e
  set e := n.factorization q
  set w := ordCompl[q] n
  have he : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf q).mp hq_mem))
  have hn_eq : n = w * q ^ e := by
    rw [mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have hqw : ¬ q ∣ w := Nat.not_dvd_ordCompl hq hn0
  have hw_pos : 0 < w := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn0).ne'
  have hw0 : w ≠ 0 := hw_pos.ne'
  have hP10_lt_q : ∀ p ∈ P10, p < q := by
    rw [hps_eq_P10_q] at hpw
    exact fun p hp => (List.pairwise_append.mp hpw).2.2 p hp q (by simp)
  have hpf_w : w.primeFactors = P10.toFinset := by
    ext x
    simp only [Nat.mem_primeFactors, ne_eq, hw0, not_false_eq_true, and_true, List.mem_toFinset]
    constructor
    · rintro ⟨hx, hxw⟩
      have hxn : x ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hx, hxw.trans (hn_eq ▸ dvd_mul_right w (q ^ e)), hn0⟩
      have hxmem := (hmem_pf x).mpr hxn
      rw [hps_eq_P10_q] at hxmem
      simp only [List.mem_append, List.mem_singleton] at hxmem
      rcases hxmem with h1 | rfl
      · exact h1
      · exact absurd hxw hqw
    · intro hxP10
      have hx := hpr x (List.mem_of_mem_take hxP10)
      have hxn : x ∣ n := Nat.dvd_of_mem_primeFactors ((hmem_pf x).mp (List.mem_of_mem_take hxP10))
      rw [hn_eq] at hxn
      have hcop_xq : Nat.Coprime x (q ^ e) :=
        ((Nat.coprime_primes hx hq).mpr (Nat.ne_of_lt (hP10_lt_q x hxP10))).pow_right e
      exact ⟨hx, hcop_xq.dvd_of_dvd_mul_right hxn⟩
  have hprimes_w : ∀ p, p.Prime → p ∣ w → 5 ≤ p ∧ p ≤ 173000 := by
    intro p hp hpw'
    have hmem_w : p ∈ w.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpw', hw0⟩
    rw [hpf_w, List.mem_toFinset] at hmem_w
    exact hP10_le_173000 p hmem_w
  -- Prove 2 | sigma 1 w
  have h2sig_w : 2 ∣ ∑ d ∈ w.divisors, d := by
    by_contra hnot2
    have hall_even : ∀ p ∈ P10, 2 ∣ w.factorization p := by
      intro p hp
      by_contra hodd_e
      have hp_odd : Odd p := hps_odd p (List.mem_of_mem_take hp)
      have hp_pr : p.Prime := hpr p (List.mem_of_mem_take hp)
      have h2w := two_dvd_sigma_of_odd_exp hw0 hp_pr hp_odd hodd_e
      exact hnot2 h2w
    have hsq_dvd : P10.prod * P10.prod ∣ w := by
      have hP10_nd : P10.Nodup := by
        rw [hps_eq_P10_q] at hnd; exact (List.nodup_append.mp hnd).1
      have h1 : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p.Prime) →
          (∀ p ∈ l, p * p ∣ w) → l.prod * l.prod ∣ w := by
        intro l hlnd hlpr hldvd
        induction l with
        | nil => simp
        | cons a as ih =>
          obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hlnd
          have ha : a.Prime := hlpr a (by simp)
          have hcop : Nat.Coprime (a * a) (as.prod * as.prod) := by
            apply Nat.Coprime.mul_left <;> apply Nat.Coprime.mul_right <;>
            · apply coprime_list_prod_right
              intro b hb
              exact (Nat.coprime_primes ha (hlpr b (by simp [hb]))).mpr (fun h => hna (h ▸ hb))
          have hd := hcop.mul_dvd_of_dvd_of_dvd (hldvd a (by simp))
            (ih hnd' (fun b hb => hlpr b (by simp [hb])) (fun b hb => hldvd b (by simp [hb])))
          simpa [List.prod_cons, mul_assoc, mul_left_comm, mul_comm] using hd
      apply h1 P10 hP10_nd (fun p hp => hpr p (List.mem_of_mem_take hp))
      intro p hp
      have hp_pr : p.Prime := hpr p (List.mem_of_mem_take hp)
      have hpmem : p ∈ w.primeFactors := by rw [hpf_w, List.mem_toFinset]; exact hp
      have hpos : 1 ≤ w.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpmem)
      obtain ⟨k, hk⟩ := hall_even p hp
      have hge2 : 2 ≤ w.factorization p := by omega
      rw [← sq]
      exact (Nat.Prime.pow_dvd_iff_le_factorization hp_pr hw0).mpr hge2
    have hw_le_n : w ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (hn_eq ▸ dvd_mul_right w _)
    have hsq_le : P10.prod * P10.prod ≤ w := Nat.le_of_dvd hw_pos hsq_dvd
    have : 1236789689135 * 1236789689135 ≤ n := by nlinarith
    omega
  -- Prove 4 | sigma 1 n, hence E % 4 = 2
  have h4sig_n : 4 ∣ ∑ d ∈ n.divisors, d := by
    by_contra hnot4
    have hatmost1 : ∀ p1 ∈ ps, ∀ p2 ∈ ps, ¬ 2 ∣ n.factorization p1 → ¬ 2 ∣ n.factorization p2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 ho1 ho2
      by_contra hne
      exact hnot4 (four_dvd_sigma_of_two_odd_exps hn0 (hpr p1 hp1) (hpr p2 hp2) hne
        (hps_odd p1 hp1) (hps_odd p2 hp2) ho1 ho2)
    have hex_erase : ∃ p0 ∈ ps, ∀ p ∈ ps.toFinset.erase p0, 2 ∣ n.factorization p := by
      by_cases hex : ∃ p0 ∈ ps, ¬ 2 ∣ n.factorization p0
      · obtain ⟨p0, hp0, ho0⟩ := hex
        refine ⟨p0, hp0, fun p hp => ?_⟩
        obtain ⟨hne, hpmem⟩ := Finset.mem_erase.mp hp
        have hpmem' := List.mem_toFinset.mp hpmem
        by_contra hodd
        exact hne (hatmost1 p hpmem' p0 hp0 hodd ho0)
      · refine ⟨q, hq_mem, fun p hp => ?_⟩
        have hpmem' := List.mem_toFinset.mp (Finset.mem_of_mem_erase hp)
        by_contra hodd
        exact hex ⟨p, hpmem', hodd⟩
    obtain ⟨p0, hp0, heven_rest⟩ := hex_erase
    have hsq_dvd : (∏ x ∈ ps.toFinset.erase p0, x) ^ 2 ∣ n := by
      have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ^ 2 ∣ n) → (∏ x ∈ s, x) ^ 2 ∣ n := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _ _; simp
        | insert a s' ha ih =>
          intro hspr hsdvd
          rw [Finset.prod_insert ha, mul_pow]
          have hap : a.Prime := hspr a (Finset.mem_insert_self a s')
          have hcop : Nat.Coprime (a ^ 2) ((∏ x ∈ s', x) ^ 2) := by
            apply Nat.Coprime.pow
            apply Nat.Coprime.prod_right
            intro b hb
            exact (Nat.coprime_primes hap (hspr b (Finset.mem_insert_of_mem hb))).mpr (fun h => ha (h ▸ hb))
          exact hcop.mul_dvd_of_dvd_of_dvd (hsdvd a (Finset.mem_insert_self a s'))
            (ih (fun b hb => hspr b (Finset.mem_insert_of_mem hb))
              (fun b hb => hsdvd b (Finset.mem_insert_of_mem hb)))
      apply haux (ps.toFinset.erase p0)
      · intro p hp; exact hpr p (List.mem_toFinset.mp (Finset.mem_of_mem_erase hp))
      · intro p hp
        have hpmem' := List.mem_toFinset.mp (Finset.mem_of_mem_erase hp)
        have hpp := hpr p hpmem'
        have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf p).mp hpmem'))
        obtain ⟨k, hk⟩ := heven_rest p hp
        exact (Nat.Prime.pow_dvd_iff_le_factorization hpp hn0).mpr (by omega)
    have hprod_ge := le_trans htake10_prod_ge (prod_erase_ge_take10 hlen hpw hpr hp0)
    have hsq_le : (∏ x ∈ ps.toFinset.erase p0, x) ^ 2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hsq_dvd
    have : 1236789689135 ^ 2 ≤ n := le_trans (Nat.pow_le_pow_left hprod_ge 2) hsq_le
    omega
  have hE_mod4 : (∑ d ∈ n.divisors, d - 2 * n) % 4 = 2 := by
    have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    obtain ⟨k, hk⟩ := h4sig_n
    obtain ⟨m, hm⟩ := ho
    omega
  -- Build CoreCert for u = P6.prod
  have hP6_pr : ∀ p ∈ P6, p.Prime := fun p hp => hpr p (List.mem_of_mem_take (hspec_fst ▸ hp))
  have hP6_pw_lt : P6.Pairwise (· < ·) := tightlySorted_pairwise hP6_sort
  have hP6_pw_ne : P6.Pairwise (· ≠ ·) := hP6_pw_lt.imp Nat.ne_of_lt
  have hc : CoreCert P6.prod C bad := coreCert_of_check hP6_pw_ne hP6_pr hu_ge hC_le hchk_core
  set u := P6.prod
  have hu_dvd_w : u ∣ w := by
    apply list_prod_dvd_of_prime_dvd hP6_pw_ne hP6_pr
    intro p hp
    have hp_P10 : p ∈ P10 := by
      have hP6_eq : P6 = P10.take 6 := by
        dsimp only [P10]
        rw [List.take_take]
        simpa using hspec_fst
      exact List.mem_of_mem_take (hP6_eq ▸ hp)
    exact Nat.dvd_of_mem_primeFactors (hpf_w ▸ List.mem_toFinset.mpr hp_P10)
  have hu_odd : Odd u := by
    have aux : ∀ l : List ℕ, (∀ p ∈ l, Odd p) → Odd l.prod := by
      intro l hl
      induction l with
      | nil => exact odd_one
      | cons a as ih => rw [List.prod_cons]; exact (hl a (by simp)).mul (ih (fun b hb => hl b (by simp [hb])))
    exact aux P6 (fun p hp => hps_odd p (List.mem_of_mem_take (hspec_fst ▸ hp)))
  have hu3 : ¬ 3 ∣ u := fun h => h3 (h.trans (hu_dvd_w.trans (hn_eq ▸ dvd_mul_right w _)))
  have hu_sqf : Squarefree u := core_squarefree hP6_pw_ne hP6_pr
  have hu_p61 : ∀ p, p.Prime → p ∣ u → p ≤ 61 := by
    intro p hp hpu
    have hmem_P6 : p ∈ P6 := by
      have aux : ∀ l : List ℕ, (∀ x ∈ l, x.Prime) → p ∣ l.prod → p ∈ l := by
        intro l hl hd
        induction l with
        | nil => exact absurd (Nat.dvd_one.mp hd) hp.ne_one
        | cons a as ih =>
          rw [List.prod_cons] at hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hp (hl a (by simp))).mp h1
            simp [this]
          · exact List.mem_cons_of_mem a (ih (fun b hb => hl b (by simp [hb])) h2)
      exact aux P6 hP6_pr hpu
    have hr := hP6_range p hmem_P6
    exact hr.1.2
  -- Lift coverage to w
  set r := w / u
  have hw_eq : w = u * r := (Nat.mul_div_cancel' hu_dvd_w).symm
  have hr_pos : 0 < r := by
    by_contra hr0
    have hrz : r = 0 := Nat.eq_zero_of_not_pos hr0
    rw [hrz, mul_zero] at hw_eq
    omega
  have hprimes_r : ∀ p, p.Prime → p ∣ r → 5 ≤ p ∧ p ≤ 173000 :=
    fun p hp hpr' => hprimes_w p hp (hw_eq ▸ dvd_mul_of_dvd_right hpr' u)
  obtain ⟨hs_w, hcov_w⟩ := cover_mul_smooth hc hu_odd hu3 hu_sqf hu_p61 hr_pos hprimes_r
  rw [← hw_eq] at hs_w hcov_w
  set E := ∑ d ∈ n.divisors, d - 2 * n
  by_cases hEC : C ≤ E
  · exact pseudoperfect_of_excess_ge_C hn_eq hw_eq hq hqw hq41 he hc.u_ge hr_pos hc.C_le
      hc.window (fun p hp hpr' => (hprimes_r p hp hpr').2) h2sig_w hs_w hcov_w ha hprim hEC
  · by_cases hEbad : E ∈ bad
    · by_cases h50_25 : E = 50 ∧ 25 ∣ n
      · have h50_ps : 7 ∈ P6 ∧ 11 ∈ P6 ∧ (13 ∈ P6 ∨ 17 ∈ P6) := by
          rcases h50_cond with hnot50 | hcond
          · exfalso
            have : 50 ∈ bad := h50_25.1 ▸ hEbad
            simp [this] at hnot50
          · exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
        have hdvd_of_P6 : ∀ p ∈ P6, p ∣ n := fun p hp =>
          Nat.dvd_of_mem_primeFactors ((hmem_pf p).mp (List.mem_of_mem_take (hspec_fst ▸ hp)))
        have hn100 : 100 < n := by
          have : u ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (hu_dvd_w.trans (hn_eq ▸ dvd_mul_right w _))
          omega
        exact pseudoperfect_of_E50_dvd25 ha hn100 h50_25.1 h50_25.2
          (hdvd_of_P6 7 h50_ps.1) (hdvd_of_P6 11 h50_ps.2.1)
          (h50_ps.2.2.imp (hdvd_of_P6 13) (hdvd_of_P6 17))
      · exfalso
        have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
        have hsig_eq : sigma 1 n = 2 * n + E := by
          rw [sigma_one_apply]; dsimp only [E]; omega
        have hE_pos : 0 < E := by dsimp only [E]; omega
        have hchk_E : checkCoreE P6 E = true := List.all_eq_true.mp hdfs_ok E hEbad
        set tail := ps.drop 6
        have hps_split : P6 ++ tail = ps := by rw [hspec_fst]; exact List.take_append_drop 6 ps
        have htail_len : tail.length = 5 := by simp [tail, hlen]
        have hn_fac : n = 1 * ((P6 ++ tail).map (fun p => p ^ n.factorization p)).prod := by
          rw [one_mul, hps_split, prod_map_eq_finset_prod_of_nodup hnd]
          have hto : ps.toFinset = n.primeFactors := by ext x; simp [ps]
          rw [hto]
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
          rw [Finsupp.prod, Nat.support_factorization]
        set lastP := P6.getLastD 0
        have hP6_ne : P6 ≠ [] := by intro h; rw [h] at hP6_len; simp at hP6_len
        have hlast_mem_P6 : lastP ∈ P6 := by
          have aux : ∀ l : List ℕ, l ≠ [] → l.getLastD 0 ∈ l := by
            intro l hl
            induction l with
            | nil => exact absurd rfl hl
            | cons a as ih =>
              cases as with
              | nil => simp [List.getLastD]
              | cons b bs =>
                simp only [List.getLastD]
                exact List.mem_cons_of_mem a (ih (by simp))
          exact aux P6 hP6_ne
        have hlast_mem_144 : lastP ∈ primes144 :=
          primes144_contains_61 lastP (hP6_pr lastP hlast_mem_P6)
            (hP6_range lastP hlast_mem_P6).1.1 (hP6_range lastP hlast_mem_P6).1.2
        set avail := primes144.dropWhile (fun x => nle x lastP)
        have hav_eq : avail = primes144.dropWhile (· ≤ lastP) := by
          dsimp only [avail]
          congr 1; funext x; exact Bool.eq_iff_iff.mpr (by simp)
        have hav_ch : chainOk avail = true := hav_eq ▸ chainOk_dropWhile primes144_chainOk
        have hav_ge2 : ∀ x ∈ avail, 2 ≤ x := fun x hx => primes144_ge_two x (mem_of_mem_dropWhile (hav_eq ▸ hx))
        have hav_odd : ∀ x ∈ avail, Odd x := fun x hx => primes144_odd x (mem_of_mem_dropWhile (hav_eq ▸ hx))
        have hhd_av : ∀ q' p', avail.head? = some q' → tail.head? = some p' → q' ≤ p' := by
          intro q' p' hq' hp'
          have hp'_mem : p' ∈ tail := List.mem_of_head? hp'
          have hlast_lt_p' : lastP < p' := by
            rw [← hps_split] at hpw
            exact (List.pairwise_append.mp hpw).2.2 lastP hlast_mem_P6 p' hp'_mem
          exact head_dropWhile_ge primes144_chainOk hlast_mem_144
            (hpr p' (List.mem_of_mem_drop hp'_mem)) hlast_lt_p' (hav_eq ▸ hq')
        set forb0 := P6.filter (fun q => !neq (E % q) 0)
        have hforb0 : ∀ r ∈ forb0, r.Prime ∧ r ∣ n ∧ ¬ r ∣ E := by
          intro r hr
          simp only [forb0, List.mem_filter, Bool.not_eq_true', neq_eq_false] at hr
          refine ⟨hP6_pr r hr.1, ?_, fun hd => hr.2 (Nat.mod_eq_zero_of_dvd hd)⟩
          exact Nat.dvd_of_mem_primeFactors ((hmem_pf r).mp (List.mem_of_mem_take (hspec_fst ▸ hr.1)))
        set p9gen := primes734.dropWhile (fun x => nle x lastP)
        set p9only1 := p9gen.filter (fun p => forbOk forb0 (p + 1))
        have hp9gen_pw : p9gen.Pairwise (· < ·) := pairwise_dropWhile primes734_pairwise
        have hp9only1_pw : p9only1.Pairwise (· < ·) := hp9gen_pw.filter _
        have hp9gen_le : ∀ x ∈ p9gen, x ≤ 5573 := fun x hx => primes734_le_5573 x (mem_of_mem_dropWhile hx)
        have hp9only1_le : ∀ x ∈ p9only1, x ≤ 5573 := fun x hx => hp9gen_le x (List.mem_of_mem_filter hx)
        have hp9gen_mem : ∀ p ∈ tail, p ≤ 5573 → p ∈ p9gen := by
          intro p hp hle5573
          have hlast_lt : lastP < p := by
            rw [← hps_split] at hpw
            exact (List.pairwise_append.mp hpw).2.2 lastP hlast_mem_P6 p hp
          have hp_pr := hpr p (List.mem_of_mem_drop hp)
          have hp_in_734 : p ∈ primes734 := mem_primes734_of_prime hp_pr (by omega) hle5573
          exact mem_dropWhile_of_gt primes734_pairwise hp_in_734 hlast_lt
        have hp9only1_mem : ∀ p ∈ tail, p ≤ 5573 → forbOk forb0 (p + 1) = true → p ∈ p9only1 := by
          intro p hp hle5573 hfb
          exact List.mem_filter.mpr ⟨hp9gen_mem p hp hle5573, hfb⟩
        have hE50_lt2 : true = true → E = 50 → n.factorization 5 < 2 := by
          intro _ he50
          by_contra hge2
          have h25 : 25 ∣ n := by
            have : 5 ^ 2 ∣ n := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mpr (by omega)
            simpa using this
          exact h50_25 ⟨he50, h25⟩
        have hn_lim_lit : n < LIMIT := by change n < 10 ^ 21; exact hn
        exact dfsFixed_sound (w := 1) (n := n) (max5 := 0) (forb0 := forb0) (isFirst := true)
          (by simpa [checkCoreE, lastP, avail, forb0, p9gen, p9only1] using hchk_E)
          hp9only1_pw hp9gen_pw hp9only1_le hp9gen_le hp9gen_mem hp9only1_mem
          hav_ch hav_ge2 hav_odd (hav_eq ▸ hav_len) htail_len
          (hps_split.symm ▸ hpw) (hps_split.symm ▸ hpr)
          (fun p hp => hps_odd p (List.mem_of_mem_drop hp))
          (fun p hp => by
            have hlast_lt : lastP < p := by
              rw [← hps_split] at hpw
              exact (List.pairwise_append.mp hpw).2.2 lastP hlast_mem_P6 p hp
            have hpp := hpr p (List.mem_of_mem_drop hp)
            by_contra hlt23
            interval_cases p <;> first | omega | (revert hpp; decide))
          hhd_av hE50_lt2 (fun _ => hP6_hd5)
          (by omega) hn0 hE_pos hn_lim_lit hn_fac
          (fun p hp => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf p).mp (hps_split ▸ hp))))
          (fun p hp => by intro hd; exact (hpr p (hps_split ▸ hp)).ne_one (Nat.dvd_one.mp hd))
          hprim (Or.inl rfl) hforb0 hsig_eq
    · obtain ⟨t, ht, hsum⟩ := hc.small_cov E (by omega) hE_mod4 hEbad
      have hu_lt_n : u < n := by
        have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
        have hw_lt_n : w < n := by
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqe_gt1 hw_pos
        exact lt_of_le_of_lt (Nat.le_of_dvd hw_pos hu_dvd_w) hw_lt_n
      have hu_dvd_n : u ∣ n := hu_dvd_w.trans (hn_eq ▸ dvd_mul_right w (q ^ e))
      have hu_sub_n : u.properDivisors ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hd1.trans hu_dvd_n, hd2.trans hu_lt_n⟩
      exact pseudoperfect_of_excess_subset ha (ht.trans hu_sub_n) hsum

end OddWeird11

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OddWeird11.odd_weird_eleven
