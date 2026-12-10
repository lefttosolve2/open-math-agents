import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open Finset

/- The eight primes forced by the factors 547 and 9661. -/
private def forced : Finset ℕ := {5, 19, 23, 137, 151, 547, 4831, 9661}

/- The five smallest primes still allowed after those eight and 2, 3, 139. -/
private def spare : Finset ℕ := {7, 11, 13, 17, 29}

private lemma prime547 : Nat.Prime 547 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, fun m hm hs => ?_⟩
  have : Nat.sqrt 547 = 23 := by norm_num
  rw [this] at hs
  interval_cases m <;> decide
private lemma prime9661 : Nat.Prime 9661 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, fun m hm hs => ?_⟩
  have : Nat.sqrt 9661 = 98 := by norm_num
  rw [this] at hs
  interval_cases m <;> decide
private lemma prime4831 : Nat.Prime 4831 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, fun m hm hs => ?_⟩
  have : Nat.sqrt 4831 = 69 := by norm_num
  rw [this] at hs
  interval_cases m <;> decide
private lemma prime151 : Nat.Prime 151 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, fun m hm hs => ?_⟩
  have : Nat.sqrt 151 = 12 := by norm_num
  rw [this] at hs
  interval_cases m <;> decide
private lemma prime137 : Nat.Prime 137 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, fun m hm hs => ?_⟩
  have : Nat.sqrt 137 = 11 := by norm_num
  rw [this] at hs
  interval_cases m <;> decide
private lemma prime23 : Nat.Prime 23 := by decide
private lemma prime19 : Nat.Prime 19 := by decide
private lemma prime5 : Nat.Prime 5 := by decide

private lemma dvd547 : 547 ∣ 2188 := by decide
private lemma dvd9661 : 9661 ∣ 19322 := by decide
private lemma dvd137 : 137 ∣ 547 + 1 := by decide
private lemma dvd4831 : 4831 ∣ 9661 + 1 := by decide
private lemma dvd23 : 23 ∣ 137 + 1 := by decide
private lemma dvd151 : 151 ∣ 4831 + 1 := by decide
private lemma dvd19 : 19 ∣ 151 + 1 := by decide
private lemma dvd5 : 5 ∣ 19 + 1 := by decide

private lemma ne547 : 547 ≠ 2 ∧ 547 ≠ 3 ∧ 547 ≠ 139 := by decide
private lemma ne9661 : 9661 ≠ 2 ∧ 9661 ≠ 3 ∧ 9661 ≠ 139 := by decide
private lemma ne137 : 137 ≠ 2 ∧ 137 ≠ 3 ∧ 137 ≠ 139 := by decide
private lemma ne4831 : 4831 ≠ 2 ∧ 4831 ≠ 3 ∧ 4831 ≠ 139 := by decide
private lemma ne151 : 151 ≠ 2 ∧ 151 ≠ 3 ∧ 151 ≠ 139 := by decide
private lemma ne23 : 23 ≠ 2 ∧ 23 ≠ 3 ∧ 23 ≠ 139 := by decide
private lemma ne19 : 19 ≠ 2 ∧ 19 ≠ 3 ∧ 19 ≠ 139 := by decide
private lemma ne5 : 5 ≠ 2 ∧ 5 ≠ 3 ∧ 5 ≠ 139 := by decide

private lemma dvd_closed_547 (a : ℕ) : 547 ∣ (1 + 2 ^ a) * 2188 * 19322 :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd547 (1 + 2 ^ a)) 19322

private lemma dvd_closed_9661 (a : ℕ) : 9661 ∣ (1 + 2 ^ a) * 2188 * 19322 :=
  dvd_mul_of_dvd_right dvd9661 ((1 + 2 ^ a) * 2188)

private lemma dvd_from_eq {q u c : ℕ} (hu : u = c) (hd : q ∣ c) : q ∣ u := by
  rw [hu]; exact hd

private lemma not_two_core : ¬ 2 ∣ 3 ^ 7 * 139 ^ 2 := by decide
private lemma pos21 : 0 < 21 := by decide
private lemma two_gt_one : 1 < 2 := by decide
private lemma not_21_le_20 : ¬ 21 ≤ 20 := by decide
private lemma forced_card : forced.card = 8 := by decide
private lemma spare_card : spare.card = 5 := by decide
private lemma thirteen_sub_eight : 13 - 8 = 5 := by decide
private lemma pos5 : 0 < 5 := by decide
private lemma three_dvd : 3 ∣ 3 ^ 7 * 139 ^ 2 := by decide
private lemma mem5 : (5 : ℕ) ∈ forced := by decide
private lemma mem19 : (19 : ℕ) ∈ forced := by decide
private lemma mem23f : (23 : ℕ) ∈ forced := by decide
private lemma mem7 : (7 : ℕ) ∈ spare := by decide
private lemma mem11 : (11 : ℕ) ∈ spare := by decide
private lemma mem13 : (13 : ℕ) ∈ spare := by decide
private lemma mem17 : (17 : ℕ) ∈ spare := by decide
private lemma mem29 : (29 : ℕ) ∈ spare := by decide
private lemma thirty_mul_le (p : ℕ) (hp : p ≤ 29) : 30 * p ≤ (p + 1) * 29 := by omega

private lemma mem_of_dvd_prod {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hS : ∀ q ∈ S, q.Prime) (hd : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq
  subst heq
  exact hq

private lemma not_dvd_core {a q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (h139 : q ≠ 139) :
    ¬ q ∣ 2 ^ (a + 1) * (3 ^ 7 * 139 ^ 2) := by
  intro hd
  rcases (hq.dvd_mul).mp hd with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  · rcases (hq.dvd_mul).mp h with h | h
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h))
    · exact h139 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h))

private lemma prime_below (p : ℕ) (hp : p.Prime) (hlt : p < 31) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
  interval_cases p <;> first | decide +kernel | exact absurd hp (by decide +kernel)

private lemma prime3 : Nat.Prime 3 := by decide
private lemma prime139 : Nat.Prime 139 := by decide
private lemma dvd139 : 139 ∣ 3 ^ 7 * 139 ^ 2 := by decide

private lemma primeFactors_core (a : ℕ) (ha : 0 < a) :
    (2 ^ a * (3 ^ 7 * 139 ^ 2)).primeFactors = {2, 3, 139} := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (by decide))]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨hp, hd⟩
    rcases (hp.dvd_mul).mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · rcases (hp.dvd_mul).mp h with h | h
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp prime3).mp (hp.dvd_of_dvd_pow h)))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp prime139).mp (hp.dvd_of_dvd_pow h)))
  · intro hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _⟩
    · exact ⟨prime3, dvd_mul_of_dvd_right three_dvd _⟩
    · exact ⟨prime139, dvd_mul_of_dvd_right dvd139 _⟩

private lemma val_pow_ne {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    padicValNat p (q ^ n) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [padicValNat.pow, padicValNat.eq_zero_of_not_dvd]
  · simp
  · intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)

private lemma factorization_core (a : ℕ) (ha : 0 < a) :
    let b := 2 ^ a * (3 ^ 7 * 139 ^ 2)
    b.factorization 2 = a ∧ b.factorization 3 = 7 ∧ b.factorization 139 = 2 := by
  dsimp
  have hb : 2 ^ a * (3 ^ 7 * 139 ^ 2) = 2 ^ a * 3 ^ 7 * 139 ^ 2 := by rw [mul_assoc]
  have h2 : padicValNat 2 (2 ^ a * 3 ^ 7 * 139 ^ 2) = a := by
    haveI : Fact (2).Prime := ⟨Nat.prime_two⟩
    rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)) (by decide),
      padicValNat.mul (pow_ne_zero _ (by decide)) (by decide),
      padicValNat.prime_pow, val_pow_ne Nat.prime_two (by decide) (by decide),
      val_pow_ne Nat.prime_two (by decide) (by decide)]
    simp
  have h3 : padicValNat 3 (2 ^ a * 3 ^ 7 * 139 ^ 2) = 7 := by
    haveI : Fact (3).Prime := ⟨by decide⟩
    rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)) (by decide),
      padicValNat.mul (pow_ne_zero _ (by decide)) (by decide),
      val_pow_ne (by decide) Nat.prime_two (by decide), padicValNat.prime_pow,
      val_pow_ne (by decide) (by decide) (by decide)]
  have h139 : padicValNat 139 (2 ^ a * 3 ^ 7 * 139 ^ 2) = 2 := by
    haveI : Fact (139).Prime := ⟨by decide⟩
    rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)) (by decide),
      padicValNat.mul (pow_ne_zero _ (by decide)) (by decide),
      val_pow_ne (by decide) Nat.prime_two (by decide),
      val_pow_ne (by decide) (by decide) (by decide), padicValNat.prime_pow]
  have hc : 3 ^ 7 * 139 ^ 2 = 42255027 := by decide
  rw [← hc]
  rw [hb]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.factorization_def _ Nat.prime_two]
    exact h2
  · rw [Nat.factorization_def _ (by decide)]
    exact h3
  · rw [Nat.factorization_def _ (by decide)]
    exact h139

private lemma u_form (a : ℕ) (ha : 0 < a) :
    let b := 2 ^ a * (3 ^ 7 * 139 ^ 2)
    ∏ q ∈ b.primeFactors, (1 + q ^ (b.factorization q)) = (1 + 2 ^ a) * 2188 * 19322 := by
  dsimp
  have hc : 3 ^ 7 * 139 ^ 2 = 42255027 := by decide
  rw [← hc]
  rw [primeFactors_core a ha]
  have hfac := factorization_core a ha
  rw [show ({2, 3, 139} : Finset ℕ) = insert 2 (insert 3 {139}) by decide]
  rw [prod_insert (by decide : 2 ∉ insert 3 ({139} : Finset ℕ)),
    prod_insert (by decide : 3 ∉ ({139} : Finset ℕ)), prod_singleton]
  simp only [hfac.1, hfac.2.1, hfac.2.2]
  have h1 : 1 + 3 ^ 7 = 2188 := by decide
  have h2 : 1 + 139 ^ 2 = 19322 := by decide
  rw [h1, h2]
  exact (mul_assoc (1 + 2 ^ a) 2188 19322).symm

private lemma ratio_step (n : ℕ) :
    (2 : ℚ) ^ (n + 1) / (1 + 2 ^ n) ≤ 2 ^ (n + 2) / (1 + 2 ^ (n + 1)) := by
  have h1 : 0 < 1 + (2 : ℚ) ^ n := by positivity
  have h2 : 0 < 1 + (2 : ℚ) ^ (n + 1) := by positivity
  rw [div_le_div_iff₀ h1 h2]
  set x : ℚ := (2 : ℚ) ^ n
  have hx1 : (2 : ℚ) ^ (n + 1) = 2 * x := by
    dsimp [x]; rw [pow_succ, mul_comm]
  have hx2 : (2 : ℚ) ^ (n + 2) = 4 * x := by
    calc
      (2 : ℚ) ^ (n + 2) = 2 ^ (n + 1) * 2 := by rw [pow_succ, mul_comm]
      _ = (2 * x) * 2 := by rw [hx1]
      _ = 4 * x := by ring
  rw [hx1, hx2]
  nlinarith [show (0 : ℚ) ≤ x by positivity]

private lemma ratio_mono (k : ℕ) :
    (2 ^ 21 : ℚ) / (1 + 2 ^ 20) ≤ (2 : ℚ) ^ (20 + k + 1) / (1 + (2 : ℚ) ^ (20 + k)) := by
  induction k with
  | zero => norm_num
  | succ k ih => exact ih.trans (ratio_step (20 + k))

set_option maxHeartbeats 200000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1.H1 := by
  intro a S
  dsimp
  intro ha hsplit hS hEq
  generalize hB : 2 ^ a * (3 ^ 7 * 139 ^ 2) = b at hS hEq
  generalize hU : (∏ q ∈ b.primeFactors, (1 + q ^ (b.factorization q))) = u at hEq
  have ha0 : 0 < a := lt_of_lt_of_le pos5 ha
  have hu : u = (1 + 2 ^ a) * 2188 * 19322 := by
    rw [← hU, ← hB]
    exact u_form a ha0
  have hb2 : 2 * b = 2 ^ (a + 1) * (3 ^ 7 * 139 ^ 2) := by
    rw [← hB, ← mul_assoc, mul_comm 2 (2 ^ a), ← pow_succ]
  have core (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (h139 : q ≠ 139)
      (hql : q ∣ u * ∏ p ∈ S, (1 + p)) : q ∈ S := by
    have hright : q ∣ 2 * b * ∏ p ∈ S, p := by
      rw [← hEq]
      exact hql
    have hnot : ¬ q ∣ 2 * b := by
      rw [hb2]
      exact not_dvd_core (a := a) hq h2 h3 h139
    exact mem_of_dvd_prod hq (fun p hp => (hS p hp).1)
      (((hq.dvd_mul).mp hright).resolve_left hnot)
  have h547 : 547 ∈ S :=
    core 547 prime547 ne547.1 ne547.2.1 ne547.2.2
      (dvd_mul_of_dvd_left (dvd_from_eq hu (dvd_closed_547 a)) _)
  have h9661 : 9661 ∈ S :=
    core 9661 prime9661 ne9661.1 ne9661.2.1 ne9661.2.2
      (dvd_mul_of_dvd_left (dvd_from_eq hu (dvd_closed_9661 a)) _)
  have pull (q r : ℕ) (hq : q ∈ S) (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3) (h139 : r ≠ 139)
      (hd : r ∣ q + 1) : r ∈ S := by
    have hd' : r ∣ 1 + q := by rwa [add_comm] at hd
    exact core r hr h2 h3 h139
      (dvd_mul_of_dvd_right (dvd_trans hd' (dvd_prod_of_mem (fun p => 1 + p) hq)) _)
  have h137 : 137 ∈ S := pull 547 137 h547 prime137 ne137.1 ne137.2.1 ne137.2.2 dvd137
  have h4831 : 4831 ∈ S :=
    pull 9661 4831 h9661 prime4831 ne4831.1 ne4831.2.1 ne4831.2.2 dvd4831
  have h23 : 23 ∈ S := pull 137 23 h137 prime23 ne23.1 ne23.2.1 ne23.2.2 dvd23
  have h151 : 151 ∈ S :=
    pull 4831 151 h4831 prime151 ne151.1 ne151.2.1 ne151.2.2 dvd151
  have h19 : 19 ∈ S := pull 151 19 h151 prime19 ne19.1 ne19.2.1 ne19.2.2 dvd19
  have h5 : 5 ∈ S := pull 19 5 h19 prime5 ne5.1 ne5.2.1 ne5.2.2 dvd5
  have hforced : forced ⊆ S := by
    intro p hp
    simp only [forced, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5
    · exact h19
    · exact h23
    · exact h137
    · exact h151
    · exact h547
    · exact h4831
    · exact h9661
  have hforcedProd : ∏ p ∈ forced, (1 + p) = 1545573558783836160 := by decide
  have two_adic (hlt : a < 20) : False := by
    have hchunk : 2 ^ 21 ∣ 2188 * 19322 * ∏ p ∈ forced, (1 + p) := by
      have h8 : 8 ∣ 2188 * 19322 := by decide
      have h18 : 2 ^ 18 ∣ ∏ p ∈ forced, (1 + p) := by rw [hforcedProd]; decide
      rw [show 2 ^ 21 = 8 * 2 ^ 18 by decide]
      exact mul_dvd_mul h8 h18
    let extra := S \ forced
    have hunion : forced ∪ extra = S := by simpa [extra] using union_sdiff_of_subset hforced
    have hdisj : Disjoint forced extra := by
      simpa [extra] using (disjoint_sdiff : Disjoint forced (S \ forced))
    have hprodS : ∏ p ∈ S, (1 + p) = (∏ p ∈ forced, (1 + p)) * ∏ p ∈ extra, (1 + p) := by
      simpa [hunion] using prod_union (f := fun p : ℕ => 1 + p) hdisj
    have hleft : 2 ^ 21 ∣ u * ∏ p ∈ S, (1 + p) := by
      rw [hu, hprodS]
      have hassoc : (1 + 2 ^ a) * 2188 * 19322 *
            ((∏ p ∈ forced, (1 + p)) * ∏ p ∈ extra, (1 + p)) =
          (1 + 2 ^ a) * (∏ p ∈ extra, (1 + p)) *
            (2188 * 19322 * ∏ p ∈ forced, (1 + p)) := by
        ac_rfl
      rw [hassoc]
      exact dvd_mul_of_dvd_right hchunk _
    have hodd : ¬ 2 ∣ 3 ^ 7 * 139 ^ 2 * ∏ p ∈ S, p := by
      intro hd
      rcases (Nat.prime_two.dvd_mul).mp hd with h | h
      · exact not_two_core h
      · obtain ⟨p, hp, hp2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
        have heq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp hp2
        apply (hS p hp).2
        rw [← heq, ← hB]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') _
    have hcop : Nat.Coprime (2 ^ 21) (3 ^ 7 * 139 ^ 2 * ∏ p ∈ S, p) := by
      rw [Nat.coprime_pow_left_iff pos21]
      exact (Nat.prime_two.coprime_iff_not_dvd).2 hodd
    have hright : 2 ^ 21 ∣ 2 ^ (a + 1) * ((3 ^ 7 * 139 ^ 2) * ∏ p ∈ S, p) := by
      have base : 2 ^ 21 ∣ (2 * b) * ∏ p ∈ S, p := by
        rw [← hEq]
        exact hleft
      rw [hb2, mul_assoc] at base
      exact base
    have hpow : 2 ^ 21 ∣ 2 ^ (a + 1) := Nat.Coprime.dvd_of_dvd_mul_right hcop hright
    have hle : 21 ≤ a + 1 := (Nat.pow_dvd_pow_iff_le_right two_gt_one).mp hpow
    exact not_21_le_20 (hle.trans (Nat.succ_le_of_lt hlt))
  rcases hsplit with hlt | hcard
  · exact two_adic hlt
  · by_cases h20 : 20 ≤ a
    · let extra := S \ forced
      have hunion : forced ∪ extra = S := by simpa [extra] using union_sdiff_of_subset hforced
      have hdisj : Disjoint forced extra := by
        simpa [extra] using (disjoint_sdiff : Disjoint forced (S \ forced))
      have hcardE : extra.card ≤ 5 := by
        have hraw : card (S \ forced) = card S - card (forced ∩ S) := card_sdiff
        have hinter : forced ∩ S = forced := inter_eq_left.mpr hforced
        have hsub : card extra = card S - 8 := by simpa [extra, hinter, forced_card] using hraw
        rw [hsub, ← thirteen_sub_eight]
        exact Nat.sub_le_sub_right hcard 8
      have hge (p : ℕ) (hp : p ∈ spare) : (32 / 31 : ℚ) ≤ (p + 1) / p := by
        have hp29 : p ≤ 29 := by
          simp only [spare, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
        have hp0 : (0 : ℚ) < p := by
          exact_mod_cast (Nat.pos_of_ne_zero (by
            intro hz
            simp [spare, hz] at hp))
        have h30 : (30 : ℚ) / 29 ≤ (p + 1) / p := by
          rw [div_le_div_iff₀ (by norm_num) hp0]
          exact_mod_cast thirty_mul_le p hp29
        exact (by norm_num : (32 : ℚ) / 31 ≤ 30 / 29).trans h30
      have hprod_le : ∏ p ∈ extra, ((p + 1 : ℚ) / p) ≤
          ∏ p ∈ spare, ((p + 1 : ℚ) / p) := by
        let A := extra ∩ spare
        let B := extra \ spare
        have hAB : A ∪ B = extra := by
          ext q
          constructor
          · intro hq
            rcases mem_union.mp hq with hA | hB
            · exact mem_of_mem_inter_left hA
            · exact (mem_sdiff.mp hB).1
          · intro hq
            by_cases hs : q ∈ spare
            · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hq, hs⟩))
            · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hq, hs⟩))
        have hABdisj : Disjoint A B := by
          rw [disjoint_left]
          intro q hq hB
          exact (mem_sdiff.mp hB).2 (mem_of_mem_inter_right hq)
        have hBge (p : ℕ) (hp : p ∈ B) : 31 ≤ p := by
          have hpS : p ∈ S := (mem_sdiff.mp (mem_sdiff.mp hp).1).1
          have hpP : p.Prime := (hS p hpS).1
          by_contra hlt
          have hmem := prime_below p hpP (not_le.mp hlt)
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hS _ hpS).2 (by rw [← hB]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') _)
          · exact (hS _ hpS).2 (by rw [← hB]; exact dvd_mul_of_dvd_right three_dvd _)
          · exact (mem_sdiff.mp (mem_sdiff.mp hp).1).2 mem5
          · exact (mem_sdiff.mp hp).2 mem7
          · exact (mem_sdiff.mp hp).2 mem11
          · exact (mem_sdiff.mp hp).2 mem13
          · exact (mem_sdiff.mp hp).2 mem17
          · exact (mem_sdiff.mp (mem_sdiff.mp hp).1).2 mem19
          · exact (mem_sdiff.mp (mem_sdiff.mp hp).1).2 mem23f
          · exact (mem_sdiff.mp hp).2 mem29
        have hBprod : ∏ p ∈ B, ((p + 1 : ℚ) / p) ≤ (32 / 31 : ℚ) ^ B.card := by
          rw [← prod_const]
          refine prod_le_prod (fun _ _ => by positivity) ?_
          intro p hp
          have hp0 : (0 : ℚ) < p := by
            exact_mod_cast (hS p ((mem_sdiff.mp (mem_sdiff.mp hp).1).1)).1.pos
          have h31 : (31 : ℚ) ≤ p := by exact_mod_cast hBge p hp
          rw [div_le_div_iff₀ hp0 (by norm_num)]
          nlinarith
        have hcardB : B.card ≤ card (spare \ A) := by
          have hcardU : card (A ∪ B) = card A + card B := card_union_of_disjoint hABdisj
          rw [hAB] at hcardU
          have hdiffCard : card (spare \ A) = card spare - card (A ∩ spare) := card_sdiff
          have hinter : A ∩ spare = A := inter_eq_left.mpr inter_subset_right
          rw [hinter] at hdiffCard
          have hBcard : card extra - card A = card B := by
            rw [hcardU, Nat.add_sub_cancel_left]
          rw [hdiffCard, spare_card, ← hBcard]
          exact Nat.sub_le_sub_right hcardE (card A)
        have hmiss : (32 / 31 : ℚ) ^ card (spare \ A) ≤ ∏ p ∈ spare \ A, ((p + 1 : ℚ) / p) := by
          rw [← prod_const]
          refine prod_le_prod (fun _ _ => by positivity) ?_
          intro p hp
          exact hge p (mem_sdiff.mp hp).1
        have hsplit : ∏ p ∈ extra, ((p + 1 : ℚ) / p) =
            (∏ p ∈ A, ((p + 1 : ℚ) / p)) * ∏ p ∈ B, ((p + 1 : ℚ) / p) := by
          rw [← hAB, prod_union hABdisj]
        have hspareProd : ∏ p ∈ spare, ((p + 1 : ℚ) / p) =
            (∏ p ∈ A, ((p + 1 : ℚ) / p)) * ∏ p ∈ spare \ A, ((p + 1 : ℚ) / p) := by
          have hAu : A ∪ (spare \ A) = spare := by
            ext p
            constructor
            · intro hp
              rcases mem_union.mp hp with hA | hD
              · exact mem_of_mem_inter_right hA
              · exact (mem_sdiff.mp hD).1
            · intro hs
              by_cases hA : p ∈ A
              · exact mem_union.mpr (Or.inl hA)
              · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hs, hA⟩))
          have hAd : Disjoint A (spare \ A) := disjoint_sdiff
          have hdiff : (A ∪ (spare \ A)) \ A = spare \ A := by
            ext p
            constructor
            · intro hp
              rcases mem_sdiff.mp hp with ⟨hU, hnA⟩
              rcases mem_union.mp hU with hA | hD
              · exact absurd hA hnA
              · exact hD
            · intro hD
              exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr hD), (mem_sdiff.mp hD).2⟩
          rw [← hAu, prod_union hAd, hdiff]
        have hApos : 0 ≤ ∏ p ∈ A, ((p + 1 : ℚ) / p) := by positivity
        have hpow : (32 / 31 : ℚ) ^ B.card ≤ (32 / 31) ^ card (spare \ A) :=
          pow_le_pow_right₀ (by norm_num) hcardB
        calc
          ∏ p ∈ extra, ((p + 1 : ℚ) / p)
              = (∏ p ∈ A, ((p + 1 : ℚ) / p)) * ∏ p ∈ B, ((p + 1 : ℚ) / p) := hsplit
          _ ≤ (∏ p ∈ A, ((p + 1 : ℚ) / p)) * (32 / 31 : ℚ) ^ B.card :=
                mul_le_mul_of_nonneg_left hBprod hApos
          _ ≤ (∏ p ∈ A, ((p + 1 : ℚ) / p)) * (32 / 31 : ℚ) ^ card (spare \ A) :=
                mul_le_mul_of_nonneg_left hpow hApos
          _ ≤ (∏ p ∈ A, ((p + 1 : ℚ) / p)) * ∏ p ∈ spare \ A, ((p + 1 : ℚ) / p) :=
                mul_le_mul_of_nonneg_left hmiss hApos
          _ = ∏ p ∈ spare, ((p + 1 : ℚ) / p) := hspareProd.symm
      have hforcedR :
          (∏ p ∈ forced, ((p + 1 : ℚ) / p)) * (∏ p ∈ spare, ((p + 1 : ℚ) / p)) <
          (2 ^ 21 : ℚ) / (1 + 2 ^ 20) * ((2187 * 19321 : ℚ) / (2188 * 19322)) := by
        have hf : forced = insert 5 (insert 19 (insert 23 (insert 137
            (insert 151 (insert 547 (insert 4831 {9661})))))) := by decide
        have hs : spare = insert 7 (insert 11 (insert 13 (insert 17 {29}))) := by decide
        rw [hf, hs]
        repeat rw [prod_insert (by decide)]
        rw [prod_singleton, prod_singleton]
        norm_num
      have hbound : ∏ p ∈ S, ((p + 1 : ℚ) / p) <
          (2 : ℚ) ^ (a + 1) / (1 + (2 : ℚ) ^ a) * ((2187 * 19321 : ℚ) / (2188 * 19322)) := by
        have hsplit : ∏ p ∈ S, ((p + 1 : ℚ) / p) =
            (∏ p ∈ forced, ((p + 1 : ℚ) / p)) * ∏ p ∈ extra, ((p + 1 : ℚ) / p) := by
          rw [← hunion, prod_union hdisj]
        have hpos : 0 < ∏ p ∈ forced, ((p + 1 : ℚ) / p) := by
          refine Finset.prod_pos ?_
          intro p hp
          have hp0 : (0 : ℚ) < p := by
            have : 0 < p := by
              simp only [forced, mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact_mod_cast this
          exact div_pos (by linarith) hp0
        have hle := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hpos)
        have hk : 20 + (a - 20) = a := by
          rw [Nat.add_comm]
          exact Nat.sub_add_cancel h20
        have hmono' : (2 ^ 21 : ℚ) / (1 + 2 ^ 20) ≤
            (2 : ℚ) ^ (a + 1) / (1 + (2 : ℚ) ^ a) := by
          simpa [hk] using ratio_mono (a - 20)
        have hconst : 0 < (2187 * 19321 : ℚ) / (2188 * 19322) := by norm_num
        calc
          ∏ p ∈ S, ((p + 1 : ℚ) / p)
              = (∏ p ∈ forced, ((p + 1 : ℚ) / p)) * ∏ p ∈ extra, ((p + 1 : ℚ) / p) := hsplit
          _ ≤ (∏ p ∈ forced, ((p + 1 : ℚ) / p)) * ∏ p ∈ spare, ((p + 1 : ℚ) / p) := hle
          _ < (2 ^ 21 : ℚ) / (1 + 2 ^ 20) * ((2187 * 19321 : ℚ) / (2188 * 19322)) := hforcedR
          _ ≤ (2 : ℚ) ^ (a + 1) / (1 + (2 : ℚ) ^ a) * ((2187 * 19321 : ℚ) / (2188 * 19322)) :=
                mul_le_mul_of_nonneg_right hmono' (le_of_lt hconst)
      have hrhs : ((2 * b : ℕ) : ℚ) / u =
          (2 : ℚ) ^ (a + 1) / (1 + (2 : ℚ) ^ a) * ((2187 * 19321 : ℚ) / (2188 * 19322)) := by
        rw [hu, hb2, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
        norm_num
        field_simp
        ring
      have hratio : ∏ p ∈ S, ((1 + (p : ℚ)) / p) = ((2 * b : ℕ) : ℚ) / u := by
        have h : (u : ℚ) * ∏ p ∈ S, (1 + (p : ℚ)) =
            ((2 * b : ℕ) : ℚ) * ∏ p ∈ S, (p : ℚ) := by
          have h0 := congrArg (Nat.cast (R := ℚ)) hEq
          simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using h0
        have hu0 : (u : ℚ) ≠ 0 := by
          rw [hu]
          positivity
        have hp0 : ∏ p ∈ S, (p : ℚ) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr ?_
          intro p hp
          exact_mod_cast (hS p hp).1.ne_zero
        rw [prod_div_distrib, div_eq_div_iff hp0 hu0, mul_comm (∏ p ∈ S, (1 + (p : ℚ)))]
        exact h
      have hcomm : ∏ p ∈ S, ((p + 1 : ℚ) / p) = ∏ p ∈ S, ((1 + (p : ℚ)) / p) := by
        refine prod_congr rfl fun _ _ => ?_
        rw [add_comm]
      have heq := hratio.trans hrhs
      rw [hcomm] at hbound
      exact hbound.ne heq
    · exact two_adic (not_le.mp h20)
