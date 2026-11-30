import OMAStatements.S_oeis_a357385
import Mathlib

-- Problem: A357385: a(n) = A071626(n+1) - A071626(n).
-- Credit: @KiranMohan-92

section Proof

private abbrev f (k p : ℕ) : ℕ := k.factorial.factorization p

private abbrev primesUpTo (k : ℕ) : Finset ℕ := (Finset.range (k + 1)).filter Nat.Prime

private def vfuel (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, k => k / p + vfuel p t (k / p)

private lemma support_fact_eq (k : ℕ) :
    k.factorial.factorization.support = primesUpTo k := by
  ext p
  simp only [Finsupp.mem_support_iff, primesUpTo, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hp)
    have hdvd : p ∣ k.factorial := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hp)
    exact ⟨Nat.lt_succ_of_le ((hprime.dvd_factorial).mp hdvd), hprime⟩
  · rintro ⟨hplt, hprime⟩
    have hdvd : p ∣ k.factorial := (hprime.dvd_factorial).mpr (Nat.lt_succ_iff.mp hplt)
    exact Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, Nat.factorial_ne_zero k⟩)

private lemma dcount_eq (k : ℕ) :
    OMA.S_oeis_a357385.dcount k = ((primesUpTo k).image (f k)).card := by
  unfold OMA.S_oeis_a357385.dcount f
  rw [support_fact_eq]

private lemma f_succ (k p : ℕ) :
    f (k + 1) p = (k + 1).factorization p + f k p := by
  unfold f
  rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
  rfl

private lemma f_rec {p : ℕ} (hp : p.Prime) : ∀ k : ℕ, f k p = k / p + f (k / p) p := by
  intro k
  induction k with
  | zero =>
    simp [f]
  | succ k ih =>
    rw [f_succ, ih]
    by_cases hdvd : p ∣ k + 1
    · rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hq
        · exact Nat.pos_of_ne_zero hq0
      have hdiv1 : (k + 1) / p = q := by
        rw [hq, Nat.mul_div_right q hp.pos]
      have hdiv0 : k / p = q - 1 := by
        apply Nat.div_eq_of_lt_le
        · have : (q - 1) * p + p = p * q := by
            calc (q - 1) * p + p = (q - 1 + 1) * p := by ring
            _ = q * p := by rw [Nat.sub_add_cancel hq_pos]
            _ = p * q := mul_comm q p
          have hp2 := hp.two_le
          omega
        · have : (q - 1 + 1) * p = p * q := by
            rw [Nat.sub_add_cancel hq_pos, mul_comm]
          omega
      have hfac_pq : (k + 1).factorization p = 1 + q.factorization p := by
        rw [hq, Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hq_pos)]
        simp [hp.factorization_self]
      have hfq := f_succ (q - 1) p
      rw [Nat.sub_add_cancel hq_pos] at hfq
      rw [hdiv1, hdiv0, hfac_pq, hfq]
      omega
    · have hfac0 : (k + 1).factorization p = 0 := by
        by_contra hne
        exact hdvd (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne))
      have hdiv_eq : (k + 1) / p = k / p := by
        apply Nat.div_eq_of_lt_le
        · exact le_trans (Nat.div_mul_le_self k p) (Nat.le_succ k)
        · have hlt0 : k < k / p * p + p := Nat.lt_div_mul_add hp.pos
          have hmul_eq : (k / p + 1) * p = k / p * p + p := by ring
          have hne_mul : k + 1 ≠ (k / p + 1) * p := by
            intro heq
            apply hdvd
            exact ⟨k / p + 1, by rw [heq, mul_comm]⟩
          omega
      rw [hfac0, hdiv_eq]
      omega

private lemma f_eq_vfuel {p : ℕ} (hp : p.Prime) :
    ∀ t k : ℕ, k ≤ t → f k p = vfuel p t k := by
  intro t
  induction t with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [f, vfuel]
  | succ t ih =>
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk_ne
    · rw [vfuel, Nat.zero_div, zero_add, ← ih 0 (Nat.zero_le t)]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
      have hdiv_lt : k / p < k := Nat.div_lt_self hk_pos hp.one_lt
      rw [f_rec hp, vfuel, ih (k / p) (by omega)]

private lemma dcount_eq_vfuel (k : ℕ) :
    OMA.S_oeis_a357385.dcount k =
      ((primesUpTo k).image (fun p => vfuel p k k)).card := by
  rw [dcount_eq]
  congr 1
  apply Finset.image_congr
  intro p hp
  exact f_eq_vfuel (Finset.mem_filter.mp hp).2 k k (le_refl k)

private lemma f_mono {p q : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≤ p) :
    ∀ a b : ℕ, b ≤ a → f b p ≤ f a q := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hba
    by_cases hbp : b < p
    · rw [f_rec hp, Nat.div_eq_of_lt hbp]
      simp [f]
    · have hbp' : p ≤ b := Nat.le_of_not_lt hbp
      have haq_lt : a / q < a := Nat.div_lt_self (lt_of_lt_of_le hp.pos (le_trans hbp' hba)) hq.one_lt
      have hdiv_le : b / p ≤ a / q :=
        le_trans (Nat.div_le_div_left hqp hq.pos) (Nat.div_le_div_right hba)
      rw [f_rec hp, f_rec hq]
      have hrec := ih (a / q) haq_lt (b / p) hdiv_le
      omega

private lemma prime_gap_two {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpr : p < r) :
    p + 2 ≤ r := by
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · omega
  rcases hr.eq_two_or_odd with rfl | hr_odd
  · omega
  omega

private lemma mul_le_of_two_primes_dvd {m p r : ℕ} (hm : 0 < m) (hp : p.Prime) (hr : r.Prime)
    (hpr : p < r) (hpm : p ∣ m) (hrm : r ∣ m) : p * r ≤ m := by
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr (ne_of_lt hpr)
  exact Nat.le_of_dvd hm (hcop.mul_dvd_of_dvd_of_dvd hpm hrm)

private lemma f_lt_of_lt {n p q r : ℕ} (hq : q.Prime) (hp : p.Prime) (hr : r.Prime)
    (hqp : q < p) (hpr : p < r) (hpm : p ∣ n + 1) (hrm : r ∣ n + 1) :
    f (n + 1) p < f n q := by
  have hp3 : 3 ≤ p := by
    have := hq.two_le
    omega
  have hpr2 : p + 2 ≤ r := prime_gap_two hp hr hp3 hpr
  have hm_ge : p * (p + 2) ≤ n + 1 :=
    le_trans (Nat.mul_le_mul_left p hpr2) (mul_le_of_two_primes_dvd (Nat.succ_pos n) hp hr hpr hpm hrm)
  have hdiv_step : (n + 1) / p + 1 ≤ n / q := by
    rw [Nat.le_div_iff_mul_le hq.pos]
    have hmul : p * ((n + 1) / p) ≤ n + 1 := Nat.mul_div_le (n + 1) p
    have h1 : p * (((n + 1) / p + 1) * q) ≤ p * n := by
      nlinarith
    exact le_of_mul_le_mul_left h1 hp.pos
  rw [f_rec hp, f_rec hq]
  have hrec := f_mono hq hp (le_of_lt hqp) (n / q) ((n + 1) / p) (by omega)
  omega

private lemma f_lt_of_gt {n p q r : ℕ} (hn : 9 ≤ n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hpr : p < r) (hpm : p ∣ n + 1) (hrm : r ∣ n + 1) :
    f (n + 1) q < f n p := by
  have hdiv_step : (n + 1) / q + 1 ≤ n / p := by
    rw [Nat.le_div_iff_mul_le hp.pos]
    have hmul : q * ((n + 1) / q) ≤ n + 1 := Nat.mul_div_le (n + 1) q
    have h1 : q * (((n + 1) / q + 1) * p) ≤ q * n := by
      rcases eq_or_lt_of_le hp.two_le with h2 | hp3
      · subst h2
        nlinarith
      · have hp3' : 3 ≤ p := hp3
        have hpq2 : p + 2 ≤ q := prime_gap_two hp hq hp3' hpq
        have hpr2 : p + 2 ≤ r := prime_gap_two hp hr hp3' hpr
        have hm_ge : p * (p + 2) ≤ n + 1 :=
          le_trans (Nat.mul_le_mul_left p hpr2)
            (mul_le_of_two_primes_dvd (Nat.succ_pos n) hp hr hpr hpm hrm)
        have hprod : 2 * (p * (p + 2) - (p + 1)) ≤ (q - p) * (n + 1 - (p + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.sub_le_sub_right hm_ge (p + 1))
        have h_le1 : p + 1 ≤ p * (p + 2) := by nlinarith
        have h_le2 : p + 1 ≤ n + 1 := le_trans h_le1 hm_ge
        zify [le_of_lt hpq, h_le1, h_le2] at hprod ⊢
        nlinarith
    exact le_of_mul_le_mul_left h1 hq.pos
  rw [f_rec hq, f_rec hp]
  have hrec := f_mono hp hq (le_of_lt hpq) (n / p) ((n + 1) / q) (by omega)
  omega

private lemma card_image_diff_one {S : Finset ℕ} {g₁ g₂ : ℕ → ℕ} (p₀ : ℕ)
    (heq : ∀ q ∈ S, q ≠ p₀ → g₁ q = g₂ q) :
    ((S.image g₁).card : ℤ) - (S.image g₂).card ∈ ({-1, 0, 1} : Finset ℤ) := by
  by_cases hp₀ : p₀ ∈ S
  · let R := S.erase p₀
    have hS : S = insert p₀ R := (Finset.insert_erase hp₀).symm
    have hR_img : R.image g₁ = R.image g₂ := by
      apply Finset.image_congr
      intro x hx
      exact heq x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
    rw [hS, Finset.image_insert, Finset.image_insert, ← hR_img]
    have h1 := Finset.card_insert_le (g₁ p₀) (R.image g₁)
    have h2 : (R.image g₁).card ≤ (insert (g₁ p₀) (R.image g₁)).card :=
      Finset.card_le_card (Finset.subset_insert _ _)
    have h3 := Finset.card_insert_le (g₂ p₀) (R.image g₁)
    have h4 : (R.image g₁).card ≤ (insert (g₂ p₀) (R.image g₁)).card :=
      Finset.card_le_card (Finset.subset_insert _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have himg : S.image g₁ = S.image g₂ := by
      apply Finset.image_congr
      intro x hx
      exact heq x hx (fun h => hp₀ (h ▸ hx))
    rw [himg]
    simp

end Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357385.main := by
  intro n
  by_cases hn9 : n < 9
  · rw [dcount_eq_vfuel (n + 1), dcount_eq_vfuel n]
    interval_cases n <;> decide
  · have hn9' : 9 ≤ n := Nat.le_of_not_lt hn9
    rw [dcount_eq (n + 1), dcount_eq n]
    by_cases hm_prime : (n + 1).Prime
    · have hP : primesUpTo (n + 1) = insert (n + 1) (primesUpTo n) := by
        ext q
        simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hq, hqp⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hqp⟩
        · rintro (rfl | ⟨hlt, hqp⟩)
          · exact ⟨Nat.lt_succ_self (n + 1), hm_prime⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hqp⟩
      have heq : ∀ q ∈ primesUpTo n, f (n + 1) q = f n q := by
        intro q hq
        simp only [primesUpTo, Finset.mem_filter, Finset.mem_range] at hq
        rw [f_succ]
        have hndvd : ¬ q ∣ n + 1 := by
          intro hdvd
          rcases hm_prime.eq_one_or_self_of_dvd q hdvd with rfl | rfl
          · exact Nat.not_prime_one hq.2
          · omega
        have hfac0 : (n + 1).factorization q = 0 := by
          by_contra hne
          exact hndvd (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne))
        omega
      have himg : (primesUpTo n).image (f (n + 1)) = (primesUpTo n).image (f n) :=
        Finset.image_congr (fun x hx => heq x hx)
      rw [hP, Finset.image_insert, himg]
      have h1 := Finset.card_insert_le (f (n + 1) (n + 1)) ((primesUpTo n).image (f n))
      have h2 : ((primesUpTo n).image (f n)).card ≤
          (insert (f (n + 1) (n + 1)) ((primesUpTo n).image (f n))).card :=
        Finset.card_le_card (Finset.subset_insert _ _)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · have hP : primesUpTo (n + 1) = primesUpTo n := by
        ext q
        simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hq, hqp⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hlt
          · exact absurd hqp hm_prime
          · exact ⟨hlt, hqp⟩
        · rintro ⟨hlt, hqp⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hqp⟩
      rw [hP]
      let P := primesUpTo n
      let D := (n + 1).primeFactors
      have hD_sub : D ⊆ P := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_le : p ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hp_dvd
        have hp_ne : p ≠ n + 1 := fun h => hm_prime (h ▸ hp_prime)
        simp only [P, primesUpTo, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hp_prime⟩
      by_cases hD1 : D.card ≤ 1
      · apply card_image_diff_one (n + 1).minFac
        intro q hq hq_ne
        rw [f_succ]
        have hfac0 : (n + 1).factorization q = 0 := by
          by_contra hne
          have hqD : q ∈ D := Finsupp.mem_support_iff.mpr hne
          have hm_Mem : (n + 1).minFac ∈ D := by
            have hm_ne1 : n + 1 ≠ 1 := by omega
            exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm_ne1, Nat.minFac_dvd (n + 1), by omega⟩
          have := Finset.card_le_one.mp hD1 q hqD (n + 1).minFac hm_Mem
          exact hq_ne this
        omega
      · have hD_gt1 : 1 < D.card := Nat.lt_of_not_le hD1
        have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
        let r := D.max' hD_ne
        have hrD : r ∈ D := Finset.max'_mem D hD_ne
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hrD
        have hr_dvd : r ∣ n + 1 := Nat.dvd_of_mem_primeFactors hrD
        let L := D.erase r
        let Q := P \ L
        have hL_sub : L ⊆ P := Finset.Subset.trans (Finset.erase_subset r D) hD_sub
        have hP_union : P = L ∪ Q := (Finset.union_sdiff_of_subset hL_sub).symm
        have hL_sep : ∀ p ∈ L, ∀ q ∈ P, p ≠ q →
            f (n + 1) p ≠ f (n + 1) q ∧ f n p ≠ f n q := by
          intro p hpL q hqP hpq_ne
          have hpD : p ∈ D := Finset.mem_of_mem_erase hpL
          have hp_ne_r : p ≠ r := Finset.ne_of_mem_erase hpL
          have hp_lt_r : p < r := lt_of_le_of_ne (Finset.le_max' D p hpD) hp_ne_r
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpD
          have hp_dvd : p ∣ n + 1 := Nat.dvd_of_mem_primeFactors hpD
          have hq_prime : q.Prime := (Finset.mem_filter.mp hqP).2
          have hfp_le : f n p ≤ f (n + 1) p := by rw [f_succ]; omega
          have hfq_le : f n q ≤ f (n + 1) q := by rw [f_succ]; omega
          rcases lt_trichotomy q p with hqp | rfl | hpq
          · have hlt := f_lt_of_lt hq_prime hp_prime hr_prime hqp hp_lt_r hp_dvd hr_dvd
            omega
          · exact absurd rfl hpq_ne
          · have hlt := f_lt_of_gt hn9' hp_prime hq_prime hr_prime hpq hp_lt_r hp_dvd hr_dvd
            omega
        have hinj_m : Set.InjOn (f (n + 1)) L := by
          intro p₁ hp₁ p₂ hp₂ heq
          by_contra hne
          exact (hL_sep p₁ hp₁ p₂ (hL_sub hp₂) hne).1 heq
        have hinj_n : Set.InjOn (f n) L := by
          intro p₁ hp₁ p₂ hp₂ heq
          by_contra hne
          exact (hL_sep p₁ hp₁ p₂ (hL_sub hp₂) hne).2 heq
        have hdisj_m : Disjoint (L.image (f (n + 1))) (Q.image (f (n + 1))) := by
          rw [Finset.disjoint_left]
          intro y hp hq
          rcases Finset.mem_image.mp hp with ⟨p, hpL, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨q, hqQ, heq⟩
          have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hqQ).2 (h ▸ hpL)
          exact (hL_sep p hpL q (Finset.mem_sdiff.mp hqQ).1 hpq).1 heq.symm
        have hdisj_n : Disjoint (L.image (f n)) (Q.image (f n)) := by
          rw [Finset.disjoint_left]
          intro y hp hq
          rcases Finset.mem_image.mp hp with ⟨p, hpL, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨q, hqQ, heq⟩
          have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hqQ).2 (h ▸ hpL)
          exact (hL_sep p hpL q (Finset.mem_sdiff.mp hqQ).1 hpq).2 heq.symm
        have hcard_m : (P.image (f (n + 1))).card = L.card + (Q.image (f (n + 1))).card := by
          rw [hP_union, Finset.image_union, Finset.card_union_of_disjoint hdisj_m,
            Finset.card_image_of_injOn hinj_m]
        have hcard_n : (P.image (f n)).card = L.card + (Q.image (f n)).card := by
          rw [hP_union, Finset.image_union, Finset.card_union_of_disjoint hdisj_n,
            Finset.card_image_of_injOn hinj_n]
        rw [hcard_m, hcard_n]
        have hsub : ((L.card + (Q.image (f (n + 1))).card : ℕ) : ℤ) -
            ((L.card + (Q.image (f n)).card : ℕ) : ℤ) =
            ((Q.image (f (n + 1))).card : ℤ) - (Q.image (f n)).card := by omega
        rw [hsub]
        apply card_image_diff_one r
        intro q hqQ hqr
        rw [f_succ]
        have hfac0 : (n + 1).factorization q = 0 := by
          by_contra hne
          have hqD : q ∈ D := Finsupp.mem_support_iff.mpr hne
          have hqL : q ∈ L := Finset.mem_erase.mpr ⟨hqr, hqD⟩
          exact (Finset.mem_sdiff.mp hqQ).2 hqL
        omega
