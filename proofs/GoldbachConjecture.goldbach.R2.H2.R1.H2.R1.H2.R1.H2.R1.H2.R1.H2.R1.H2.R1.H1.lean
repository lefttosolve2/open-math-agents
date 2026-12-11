import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves the finite `D <= 91` bounds via direct pattern-matched totient reciprocals and the infinite
`D > 91` bound via `∏ (1 + 1/(p(p-1)))` and rational telescoping `B(u) = (2u - 2)/(2u - 3)`.
-/

namespace AuxEulerProductTotientBound

open Finset
open scoped BigOperators

def phiOdd46 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 6 | 5 => 10 | 6 => 12 | 7 => 8 | 8 => 16
  | 9 => 18 | 10 => 12 | 11 => 22 | 12 => 20 | 13 => 18 | 14 => 28 | 15 => 30 | 16 => 20
  | 17 => 24 | 18 => 36 | 19 => 24 | 20 => 40 | 21 => 42 | 22 => 24 | 23 => 46 | 24 => 42
  | 25 => 32 | 26 => 52 | 27 => 40 | 28 => 36 | 29 => 58 | 30 => 60 | 31 => 36 | 32 => 48
  | 33 => 66 | 34 => 44 | 35 => 70 | 36 => 72 | 37 => 40 | 38 => 60 | 39 => 78 | 40 => 54
  | 41 => 82 | 42 => 64 | 43 => 56 | 44 => 88 | 45 => 72 | _ => 1

lemma totient_odd_eq_phiOdd46 {j : ℕ} (hj : j < 46) :
    Nat.totient (2 * j + 1) = phiOdd46 j := by
  interval_cases j <;> decide

noncomputable def termP : ℕ → ℝ
  | 0 => 1 / 1 | 1 => 1 / 6 | 2 => 1 / 20 | 3 => 1 / 42 | 4 => 0 | 5 => 1 / 110
  | 6 => 1 / 156 | 7 => 1 / 120 | 8 => 1 / 272 | 9 => 1 / 342 | 10 => 1 / 252 | 11 => 1 / 506
  | 12 => 0 | 13 => 0 | 14 => 1 / 812 | 15 => 1 / 930 | 16 => 1 / 660 | 17 => 1 / 840
  | 18 => 1 / 1332 | 19 => 1 / 936 | 20 => 1 / 1640 | 21 => 1 / 1806 | 22 => 0 | 23 => 1 / 2162
  | 24 => 0 | 25 => 1 / 1632 | 26 => 1 / 2756 | 27 => 1 / 2200 | 28 => 1 / 2052 | 29 => 1 / 3422
  | 30 => 1 / 3660 | 31 => 0 | 32 => 1 / 3120 | 33 => 1 / 4422 | 34 => 1 / 3036 | 35 => 1 / 4970
  | 36 => 1 / 5256 | 37 => 0 | 38 => 1 / 4620 | 39 => 1 / 6162 | 40 => 0 | 41 => 1 / 6806
  | 42 => 1 / 5440 | 43 => 1 / 4872 | 44 => 1 / 7832 | 45 => 1 / 6552
  | _ => 0

lemma termP_nonneg (j : ℕ) : 0 ≤ termP j := by
  by_cases hj : j < 46
  · interval_cases j <;> norm_num [termP]
  · have hge : 46 ≤ j := by omega
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 46 := ⟨j - 46, by omega⟩
    simp [termP]

lemma termP_eq_inv {j : ℕ} (hj : j < 46)
    (hbad : ¬ (j = 4 ∨ j = 12 ∨ j = 13 ∨ j = 22 ∨ j = 24 ∨ j = 31 ∨ j = 37 ∨ j = 40)) :
    1 / (((2 * j + 1 : ℕ) : ℝ) * (Nat.totient (2 * j + 1) : ℝ)) = termP j := by
  rw [totient_odd_eq_phiOdd46 hj]
  interval_cases j <;> simp_all [termP, phiOdd46] <;> norm_num

lemma sum_range33_tight : (∑ j ∈ Finset.range 33, termP j) ≤ 12882 / 10000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, termP]
  norm_num

lemma sum_range33_le : (∑ j ∈ Finset.range 33, termP j) ≤ 1289 / 1000 :=
  sum_range33_tight.trans (by norm_num)

lemma sum_range46_le : (∑ j ∈ Finset.range 46, termP j) ≤ 1291 / 1000 := by
  iterate 13 rw [Finset.sum_range_succ]
  have h33 := sum_range33_tight
  have htail :
      termP 33 + termP 34 + termP 35 + termP 36 + termP 37 + termP 38 + termP 39 +
        termP 40 + termP 41 + termP 42 + termP 43 + termP 44 + termP 45 ≤ 25 / 10000 := by
    dsimp [termP]
    norm_num
  linarith

lemma finite_D_le_sum_range {D m : ℕ} (hm46 : m ≤ 46) (hDm : D ≤ 2 * m) :
    (∑ e ∈ (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e),
      1 / ((e : ℝ) * (Nat.totient e : ℝ))) ≤
    ∑ j ∈ Finset.range m, termP j := by
  set ED := (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e)
  have hinj : ∀ j1 ∈ Finset.range m, ∀ j2 ∈ Finset.range m,
      2 * j1 + 1 = 2 * j2 + 1 → j1 = j2 := by
    intro j1 _ j2 _ h; omega
  have hsub : ED ⊆ (Finset.range m).image (fun j => 2 * j + 1) := by
    intro e he
    simp only [ED, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at he ⊢
    rcases he with ⟨⟨_, heD⟩, ⟨j, rfl⟩, _⟩
    exact ⟨j, by omega, rfl⟩
  have h1 :
      (∑ e ∈ ED, 1 / ((e : ℝ) * (Nat.totient e : ℝ))) =
      ∑ e ∈ ED, termP (e / 2) := by
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [ED, Finset.mem_filter, Finset.mem_Icc] at he
    rcases he with ⟨⟨_, heD⟩, ⟨j, rfl⟩, hsq⟩
    have hj46 : j < 46 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    rw [hdiv]
    have hbad : ¬ (j = 4 ∨ j = 12 ∨ j = 13 ∨ j = 22 ∨ j = 24 ∨ j = 31 ∨ j = 37 ∨ j = 40) := by
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact absurd (Nat.isUnit_iff.mp (hsq 3 (by decide))) (by decide)
      · exact absurd (Nat.isUnit_iff.mp (hsq 5 (by decide))) (by decide)
      · exact absurd (Nat.isUnit_iff.mp (hsq 3 (by decide))) (by decide)
      · exact absurd (Nat.isUnit_iff.mp (hsq 3 (by decide))) (by decide)
      · exact absurd (Nat.isUnit_iff.mp (hsq 7 (by decide))) (by decide)
      · exact absurd (Nat.isUnit_iff.mp (hsq 3 (by decide))) (by decide)
      · exact absurd (Nat.isUnit_iff.mp (hsq 5 (by decide))) (by decide)
      · exact absurd (Nat.isUnit_iff.mp (hsq 3 (by decide))) (by decide)
    exact termP_eq_inv hj46 hbad
  rw [h1]
  have h2 :
      (∑ j ∈ Finset.range m, termP j) =
      ∑ e ∈ (Finset.range m).image (fun j => 2 * j + 1), termP (e / 2) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdiv : (2 * j + 1) / 2 = j := by omega
    rw [hdiv]
  rw [h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => termP_nonneg (e / 2)

lemma coprime_prime_div_of_squarefree {d q : ℕ} (hd : Squarefree d) (hqp : q.Prime) (hq : q ∣ d) :
    Nat.Coprime q (d / q) := by
  have hmul : q * (d / q) = d := Nat.mul_div_cancel' hq
  refine hqp.coprime_iff_not_dvd.mpr fun h2 => ?_
  obtain ⟨c, hc⟩ := h2
  have hsq_dvd : q * q ∣ d := ⟨c, by rw [← hmul, hc]; ring⟩
  exact hqp.ne_one (Nat.isUnit_iff.mp (hd q hsq_dvd))

lemma squarefree_div_of_dvd {d q : ℕ} (hd : Squarefree d) (hq : q ∣ d) :
    Squarefree (d / q) := by
  have hmul : q * (d / q) = d := Nat.mul_div_cancel' hq
  rw [← hmul] at hd
  exact hd.of_mul_right

lemma prod_and_totient_of_squarefree :
    ∀ e : ℕ, 1 ≤ e → Squarefree e →
      (∏ p ∈ e.primeFactors, p) = e ∧ (∏ p ∈ e.primeFactors, (p - 1)) = Nat.totient e := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro he1 hsq
    have he_ne0 : e ≠ 0 := Nat.ne_of_gt he1
    by_cases he_eq1 : e = 1
    · subst he_eq1
      simp
    · have he2 : 2 ≤ e := by omega
      set p := e.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ e := Nat.minFac_dvd e
      set r := e / p
      have hmul : p * r = e := Nat.mul_div_cancel' hpd
      have hr_lt : r < e := Nat.div_lt_self he1 hp.one_lt
      have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd he1 hpd) hp.pos
      have hcop : Nat.Coprime p r := coprime_prime_div_of_squarefree hsq hp hpd
      have hsq_r : Squarefree r := squarefree_div_of_dvd hsq hpd
      obtain ⟨ih_p, ih_t⟩ := ih r hr_lt hr1 hsq_r
      have hpf_eq : e.primeFactors = insert p r.primeFactors := by
        ext q
        simp only [Finset.mem_insert, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hqp, hqe, _⟩
          rw [← hmul] at hqe
          rcases hqp.dvd_mul.mp hqe with hqp_p | hqr
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hqp_p)
          · exact Or.inr ⟨hqp, hqr, Nat.ne_of_gt hr1⟩
        · rintro (rfl | ⟨hqp, hqr, _⟩)
          · exact ⟨hp, hpd, he_ne0⟩
          · exact ⟨hqp, hqr.trans ⟨p, by rw [mul_comm, hmul]⟩, he_ne0⟩
      have hp_not_mem : p ∉ r.primeFactors := by
        simp only [Nat.mem_primeFactors]
        rintro ⟨_, hpr, _⟩
        have hg : p ∣ Nat.gcd p r := Nat.dvd_gcd (dvd_refl p) hpr
        rw [hcop.gcd_eq_one] at hg
        exact hp.not_dvd_one hg
      rw [hpf_eq, Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem, ih_p, ih_t, hmul]
      refine ⟨rfl, ?_⟩
      rw [← hmul, Nat.totient_mul hcop, Nat.totient_prime hp]

lemma prod_one_add_eq_powerset (s : Finset ℕ) (f : ℕ → ℝ) :
    (∏ x ∈ s, (1 + f x)) = ∑ t ∈ s.powerset, ∏ x ∈ t, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · have hinj : ∀ t1 ∈ s.powerset, ∀ t2 ∈ s.powerset, insert a t1 = insert a t2 → t1 = t2 := by
        intro t1 ht1 t2 ht2 heq
        have ha1 : a ∉ t1 := fun h => ha (Finset.mem_powerset.mp ht1 h)
        have ha2 : a ∉ t2 := fun h => ha (Finset.mem_powerset.mp ht2 h)
        have h1 : (insert a t1).erase a = t1 := Finset.erase_insert ha1
        have h2 : (insert a t2).erase a = t2 := Finset.erase_insert ha2
        rw [← h1, ← h2, heq]
      rw [Finset.sum_image hinj]
      have hmul :
          ∑ t ∈ s.powerset, ∏ x ∈ insert a t, f x =
          f a * ∑ t ∈ s.powerset, ∏ x ∈ t, f x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        exact Finset.prod_insert hat
      rw [hmul]
      ring
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_powerset, Finset.mem_image] at ht1 ht2
      rcases ht2 with ⟨u, _, rfl⟩
      exact ha (ht1 (Finset.mem_insert_self a u))

lemma prod_le_of_subset_real {s t : Finset ℕ} {g : ℕ → ℝ}
    (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ g x) :
    (∏ x ∈ s, g x) ≤ ∏ x ∈ t, g x := by
  classical
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hs_nn : 0 ≤ ∏ x ∈ s, g x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (h1 x (hst hx))
  have hdiff_ge1 : 1 ≤ ∏ x ∈ t \ s, g x := by
    refine Finset.prod_induction _ (fun y : ℝ => 1 ≤ y) (fun a b ha hb => by nlinarith) le_rfl ?_
    intro x hx
    exact h1 x (Finset.mem_sdiff.mp hx).1
  nlinarith

noncomputable def B (u : ℝ) : ℝ := (2 * u - 2) / (2 * u - 3)

lemma B_pos {u : ℝ} (hu : 3 ≤ u) : 0 < B u := by
  unfold B
  have h1 : 0 < 2 * u - 2 := by linarith
  have h2 : 0 < 2 * u - 3 := by linarith
  positivity

lemma one_le_B {u : ℝ} (hu : 3 ≤ u) : 1 ≤ B u := by
  unfold B
  have h2 : 0 < 2 * u - 3 := by linarith
  rw [le_div_iff₀ h2]
  linarith

lemma step_rat_prod {k : ℕ} (hk : 5 ≤ k) :
    1 + 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ B ((k : ℝ) - 2) / B (k : ℝ) := by
  have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_lhs : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have h1 : 1 + 1 / ((k : ℝ) * ((k : ℝ) - 1)) =
      ((k : ℝ) * ((k : ℝ) - 1) + 1) / ((k : ℝ) * ((k : ℝ) - 1)) :=
    one_add_div hd_lhs.ne'
  have hd_b1 : (0 : ℝ) < 2 * ((k : ℝ) - 2) - 3 := by linarith
  have hd_b2 : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
  have hd_b3 : (0 : ℝ) < 2 * (k : ℝ) - 2 := by linarith
  have h2 : B ((k : ℝ) - 2) / B (k : ℝ) =
      ((2 * ((k : ℝ) - 2) - 2) * (2 * (k : ℝ) - 3)) /
        ((2 * ((k : ℝ) - 2) - 3) * (2 * (k : ℝ) - 2)) := by
    unfold B
    field_simp [hd_b1.ne', hd_b2.ne', hd_b3.ne']
  have hd_rhs : (0 : ℝ) < (2 * ((k : ℝ) - 2) - 3) * (2 * (k : ℝ) - 2) :=
    mul_pos hd_b1 hd_b3
  rw [h1, h2, div_le_div_iff₀ hd_lhs hd_rhs]
  nlinarith

lemma prod_B_ratio_le (m : ℕ) :
    (∏ j ∈ Finset.range m, B ((2 * j + 29 : ℕ) : ℝ) / B ((2 * j + 31 : ℕ) : ℝ)) ≤ 56 / 55 := by
  have htel : ∀ n : ℕ,
      (∏ j ∈ Finset.range n, B ((2 * j + 29 : ℕ) : ℝ) / B ((2 * j + 31 : ℕ) : ℝ)) =
      B 29 / B ((2 * n + 29 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      simp
      have hpos : 0 < B 29 := B_pos (by norm_num)
      exact (div_self hpos.ne').symm
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have hsub : 2 * (n + 1) + 29 = 2 * n + 31 := by omega
      rw [hsub]
      have ha : (3 : ℝ) ≤ ((2 * n + 29 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * n + 29)
      have hb : (3 : ℝ) ≤ ((2 * n + 31 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * n + 31)
      have h1 : (B ((2 * n + 29 : ℕ) : ℝ)) ≠ 0 := (B_pos ha).ne'
      have h2 : (B ((2 * n + 31 : ℕ) : ℝ)) ≠ 0 := (B_pos hb).ne'
      field_simp [h1, h2]
  rw [htel m]
  have hB29 : B 29 = 56 / 55 := by unfold B; norm_num
  rw [hB29]
  have hge1 : 1 ≤ B ((2 * m + 29 : ℕ) : ℝ) := by
    refine one_le_B ?_
    have : (29 : ℝ) ≤ ((2 * m + 29 : ℕ) : ℝ) := by exact_mod_cast (by omega : 29 ≤ 2 * m + 29)
    linarith
  have hpos : 0 < B ((2 * m + 29 : ℕ) : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  linarith

lemma sum_le_131_div_100 (D : ℕ) :
    (∑ e ∈ (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e),
      1 / ((e : ℝ) * (Nat.totient e : ℝ))) ≤ 131 / 100 := by
  classical
  set ED := (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e)
  set PD := (Finset.Icc 3 D).filter Nat.Prime
  let f (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))
  have hrew_e : ∀ e ∈ ED,
      1 / ((e : ℝ) * (Nat.totient e : ℝ)) = ∏ p ∈ e.primeFactors, f p := by
    intro e he
    simp only [ED, Finset.mem_filter, Finset.mem_Icc] at he
    obtain ⟨hp_eq, ht_eq⟩ := prod_and_totient_of_squarefree e he.1.1 he.2.2
    have hcast_e : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← hp_eq]
      rw [Nat.cast_prod]
    have hcast_t : (Nat.totient e : ℝ) = ∏ p ∈ e.primeFactors, ((p : ℝ) - 1) := by
      rw [← ht_eq, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := (Nat.mem_primeFactors.mp hp).1
      rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
    rw [hcast_e, hcast_t, ← Finset.prod_mul_distrib]
    simp only [f, one_div, Finset.prod_inv_distrib]
  have hinj_pf : ∀ e1 ∈ ED, ∀ e2 ∈ ED, e1.primeFactors = e2.primeFactors → e1 = e2 := by
    intro e1 he1 e2 he2 heq
    simp only [ED, Finset.mem_filter, Finset.mem_Icc] at he1 he2
    obtain ⟨h1, _⟩ := prod_and_totient_of_squarefree e1 he1.1.1 he1.2.2
    obtain ⟨h2, _⟩ := prod_and_totient_of_squarefree e2 he2.1.1 he2.2.2
    rw [← h1, ← h2, heq]
  have himg_sub : ED.image Nat.primeFactors ⊆ PD.powerset := by
    intro t ht
    simp only [ED, Finset.mem_image, Finset.mem_powerset, Finset.mem_filter,
      Finset.mem_Icc] at ht ⊢
    rcases ht with ⟨e, ⟨⟨he1, heD⟩, hodd_e, _⟩, rfl⟩
    intro p hp
    simp only [Nat.mem_primeFactors] at hp
    rcases hp with ⟨hpp, hpe, _⟩
    have hp_le : p ≤ D := (Nat.le_of_dvd he1 hpe).trans heD
    have hp3 : 3 ≤ p := by
      have hp2 := hpp.two_le
      by_contra hlt3
      have hp_eq2 : p = 2 := by omega
      rcases hodd_e with ⟨k, hk⟩
      rcases hpe with ⟨c, hc⟩
      rw [hp_eq2] at hc
      omega
    simp only [PD, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp3, hp_le⟩, hpp⟩
  have hle_prod :
      (∑ e ∈ ED, 1 / ((e : ℝ) * (Nat.totient e : ℝ))) ≤ ∏ p ∈ PD, (1 + f p) := by
    have himg_eq :
        (∑ e ∈ ED, ∏ p ∈ e.primeFactors, f p) =
        ∑ t ∈ ED.image Nat.primeFactors, ∏ p ∈ t, f p :=
      (Finset.sum_image (f := fun t => ∏ p ∈ t, f p) hinj_pf).symm
    rw [Finset.sum_congr rfl hrew_e, himg_eq, prod_one_add_eq_powerset]
    refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun t ht _ => ?_
    refine Finset.prod_nonneg fun p hp => ?_
    have hpPD := Finset.mem_powerset.mp ht hp
    simp only [PD, Finset.mem_filter, Finset.mem_Icc] at hpPD
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPD.1.1
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    dsimp [f]
    positivity
  refine hle_prod.trans ?_
  rw [← Finset.prod_filter_mul_prod_filter_not PD (fun p => p ≤ 29)]
  set P9 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29}
  have hsub_lo : PD.filter (fun p => p ≤ 29) ⊆ P9 := by
    intro p hp
    simp only [PD, P9, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨⟨⟨hp3, _⟩, hpp⟩, hp29⟩
    interval_cases p <;> first | decide | exact absurd hpp (by decide)
  have hprod_lo :
      (∏ p ∈ PD.filter (fun p => p ≤ 29), (1 + f p)) ≤ ∏ p ∈ P9, (1 + f p) := by
    refine prod_le_of_subset_real hsub_lo fun p hp => ?_
    simp only [P9, Finset.mem_insert, Finset.mem_singleton] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by rcases hp with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hfp : 0 ≤ f p := by dsimp [f]; positivity
    linarith
  have hinj_hi : ∀ j1 ∈ Finset.range D, ∀ j2 ∈ Finset.range D,
      2 * j1 + 31 = 2 * j2 + 31 → j1 = j2 := by
    intro j1 _ j2 _ h; omega
  have hsub_hi : PD.filter (fun p => ¬ p ≤ 29) ⊆ (Finset.range D).image (fun j => 2 * j + 31) := by
    intro p hp
    simp only [PD, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range,
      not_le] at hp ⊢
    rcases hp with ⟨⟨⟨_, hpD⟩, hpp⟩, hp30⟩
    have hodd_p : Odd p := hpp.odd_of_ne_two (by omega)
    rcases hodd_p with ⟨k, rfl⟩
    exact ⟨k - 15, by omega, by omega⟩
  have hprod_hi :
      (∏ p ∈ PD.filter (fun p => ¬ p ≤ 29), (1 + f p)) ≤ 56 / 55 := by
    have h1 :
        (∏ p ∈ PD.filter (fun p => ¬ p ≤ 29), (1 + f p)) ≤
        ∏ p ∈ (Finset.range D).image (fun j => 2 * j + 31), (1 + f p) := by
      refine prod_le_of_subset_real hsub_hi fun p hp => ?_
      simp only [Finset.mem_image, Finset.mem_range] at hp
      rcases hp with ⟨j, _, rfl⟩
      have hp3 : (3 : ℝ) ≤ ((2 * j + 31 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ 2 * j + 31)
      have hpm1 : (0 : ℝ) < ((2 * j + 31 : ℕ) : ℝ) - 1 := by linarith
      have hfp : 0 ≤ f (2 * j + 31) := by dsimp [f]; positivity
      linarith
    refine h1.trans ?_
    rw [Finset.prod_image hinj_hi]
    have h2 :
        (∏ j ∈ Finset.range D, (1 + f (2 * j + 31))) ≤
        ∏ j ∈ Finset.range D, B ((2 * j + 29 : ℕ) : ℝ) / B ((2 * j + 31 : ℕ) : ℝ) := by
      refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · have hp3 : (3 : ℝ) ≤ ((2 * j + 31 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 3 ≤ 2 * j + 31)
        have hpm1 : (0 : ℝ) < ((2 * j + 31 : ℕ) : ℝ) - 1 := by linarith
        have hfp : 0 ≤ f (2 * j + 31) := by dsimp [f]; positivity
        linarith
      · have hs := step_rat_prod (k := 2 * j + 31) (by omega)
        have hsub_cast : ((2 * j + 31 : ℕ) : ℝ) - 2 = ((2 * j + 29 : ℕ) : ℝ) := by
          push_cast; ring
        rwa [hsub_cast] at hs
    exact h2.trans (prod_B_ratio_le D)
  have hhi_nn : 0 ≤ ∏ p ∈ PD.filter (fun p => ¬ p ≤ 29), (1 + f p) := by
    refine Finset.prod_nonneg fun p hp => ?_
    simp only [PD, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1.1
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hfp : 0 ≤ f p := by dsimp [f]; positivity
    linarith
  have hP9_nn : 0 ≤ ∏ p ∈ P9, (1 + f p) := by
    refine Finset.prod_nonneg fun p hp => ?_
    simp only [P9, Finset.mem_insert, Finset.mem_singleton] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by rcases hp with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hfp : 0 ≤ f p := by dsimp [f]; positivity
    linarith
  have hmul_le :
      (∏ p ∈ PD.filter (fun p => p ≤ 29), (1 + f p)) *
        (∏ p ∈ PD.filter (fun p => ¬ p ≤ 29), (1 + f p)) ≤
      (∏ p ∈ P9, (1 + f p)) * (56 / 55) :=
    mul_le_mul hprod_lo hprod_hi hhi_nn hP9_nn
  have hP9_val : (∏ p ∈ P9, (1 + f p)) * (56 / 55) ≤ 131 / 100 := by
    dsimp [P9, f]
    norm_num
  exact hmul_le.trans hP9_val

end AuxEulerProductTotientBound

open Finset AuxEulerProductTotientBound in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D
  split_ifs with h66 h91
  · exact (finite_D_le_sum_range (m := 33) (by omega) h66).trans sum_range33_le
  · exact (finite_D_le_sum_range (m := 46) (by omega) (by omega)).trans sum_range46_le
  · exact sum_le_131_div_100 D
