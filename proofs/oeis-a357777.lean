-- Adapted from lefttosolve2/open-math-agents proofs/oeis-a381420.lean (Apache-2.0), author @xor2k
import OMAStatements.S_oeis_a357777

namespace OMA.S_oeis_a357777

private noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

private noncomputable def S (k : ℕ) : ℕ := (terms k).sum

private theorem b_zero : b 0 = 2 := rfl

private theorem terms_succ (k : ℕ) : terms (k + 1) = b (k + 1) :: terms k := rfl

private theorem S_succ (k : ℕ) : S (k + 1) = b (k + 1) + S k := by
  unfold S; rw [terms_succ, List.sum_cons]

private theorem candidate_le {k x : ℕ} (hx : 0 < x) (hf : x ∉ terms k)
    (hg : 1 < Nat.gcd x (b k)) (hw : Nat.gcd x (S k) = 1) :
    b (k + 1) ≤ x := Nat.sInf_le (s := {y | 0 < y ∧ y ∉ terms k ∧
      1 < Nat.gcd y ((terms k).headD 0) ∧ Nat.gcd y (terms k).sum = 1}) ⟨hx, hf, hg, hw⟩

private theorem step_exists {k : ℕ} (hk : 1 < b k) (hc : Nat.Coprime (b k) (S k)) :
    ∃ x : ℕ, 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x (b k) ∧ Nat.gcd x (S k) = 1 := by
  obtain ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {x | x ∈ terms k}) (List.finite_toSet _))
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show b k ≠ 1 by omega)
  have hlt : B + 1 < q ^ (B + 1) := Nat.lt_pow_self hq.one_lt
  refine ⟨q ^ (B + 1), pow_pos hq.pos _, ?_, ?_, ?_⟩
  · intro hm
    have : q ^ (B + 1) ≤ B := hB hm
    omega
  · have h1 : q ∣ Nat.gcd (q ^ (B + 1)) (b k) :=
      Nat.dvd_gcd (dvd_pow_self q (by omega)) hd
    have h2 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) h1
    exact lt_of_lt_of_le hq.one_lt h2
  · exact Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_left hd hc)

private theorem step_aux (k : ℕ) (hk : 1 < b k) (hc : Nat.Coprime (b k) (S k)) :
    0 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧
    1 < Nat.gcd (b (k + 1)) (b k) ∧ Nat.gcd (b (k + 1)) (S k) = 1 :=
  Nat.sInf_mem (s := {y | 0 < y ∧ y ∉ terms k ∧
      1 < Nat.gcd y (b k) ∧ Nat.gcd y (S k) = 1}) (step_exists hk hc)

private theorem inv (k : ℕ) : 1 < b k ∧ Nat.Coprime (b k) (S k) := by
  induction k with
  | zero =>
    have h : S 0 = 3 := rfl
    rw [b_zero, h]; exact ⟨by decide, by decide⟩
  | succ k ih =>
    have h := step_aux k ih.1 ih.2
    refine ⟨?_, ?_⟩
    · have := Nat.le_of_dvd h.1 (Nat.gcd_dvd_left (b (k + 1)) (b k))
      omega
    · rw [S_succ]
      exact Nat.coprime_self_add_right.mpr h.2.2.2

private theorem step (k : ℕ) : 0 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧
    1 < Nat.gcd (b (k + 1)) (b k) ∧ Nat.gcd (b (k + 1)) (S k) = 1 :=
  step_aux k (inv k).1 (inv k).2

private theorem history (k x : ℕ) : x ∈ terms k ↔ x = 1 ∨ ∃ i ≤ k, b i = x := by
  induction k with
  | zero => simp [terms, b_zero, eq_comm, or_comm]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases e : i = k + 1
        · exact Or.inl (e ▸ h.symm)
        · exact Or.inr (Or.inr ⟨i, by omega, h⟩)

private theorem b_injective : Function.Injective b := by
  have aux : ∀ i j, i < j → b i ≠ b j := by
    intro i j hlt he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step k).2.1 ((history _ _).2 (Or.inr ⟨i, by omega, he⟩))
  intro i j h
  by_contra e
  rcases lt_or_gt_of_ne e with hlt | hlt
  · exact aux i j hlt h
  · exact aux j i hlt h.symm

private theorem eventually_gt (x : ℕ) : ∃ K : ℕ, ∀ k > K, x < b k := by
  have hf := (Set.finite_Iic x).preimage b_injective.injOn
  obtain ⟨K, hK⟩ := hf.bddAbove
  exact ⟨K, fun k hk => lt_of_not_ge fun h => (not_le_of_gt hk) (hK h)⟩

private theorem gcd_gt {q x y : ℕ} (hq : q.Prime) (hx : q ∣ x) (hy : q ∣ y)
    (hpos : 0 < y) : 1 < Nat.gcd x y :=
  hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x hpos) (Nat.dvd_gcd hx hy))

private theorem no_common {q k : ℕ} (hq : q.Prime) (h1 : q ∣ b k) (h2 : q ∣ S k) : False :=
  Nat.not_coprime_of_dvd_of_dvd hq.one_lt h1 h2 (inv k).2

private theorem recurrent_prime :
    ∃ q : ℕ, q.Prime ∧ ∀ B : ℕ, ∃ k : ℕ, B < b k ∧ q ∣ b k := by
  by_contra h
  have h' : ∀ q : ℕ, q.Prime → ∃ B : ℕ, ∀ i, q ∣ b i → b i ≤ B := by
    intro q hq
    by_contra h2
    apply h
    refine ⟨q, hq, fun B => ?_⟩
    by_contra h3
    exact h2 ⟨B, fun i hi => le_of_not_gt fun hg => h3 ⟨i, hg, hi⟩⟩
  have bounded (L : ℕ) : ∃ B : ℕ, ∀ p ≤ L, p.Prime → ∀ i, p ∣ b i → b i ≤ B := by
    induction L with
    | zero => exact ⟨0, by intro p hp hprime; have := hprime.two_le; omega⟩
    | succ L ih =>
      obtain ⟨B, hB⟩ := ih
      by_cases hp : (L + 1).Prime
      · obtain ⟨C, hC⟩ := h' (L + 1) hp
        refine ⟨max B C, ?_⟩
        intro p hpL hprime i hi
        by_cases he : p = L + 1
        · subst p
          exact (hC i hi).trans (le_max_right _ _)
        · exact (hB p (by omega) hprime i hi).trans (le_max_left _ _)
      · exact ⟨B, fun p hpL hprime => hB p (by
          have : p ≠ L + 1 := fun he => hp (he ▸ hprime)
          omega) hprime⟩
  obtain ⟨B, hB⟩ := h' 2 Nat.prime_two
  obtain ⟨C, hC⟩ := bounded B
  obtain ⟨K, hK⟩ := eventually_gt (max B C)
  have hodd : ∀ k > K, b k % 2 = 1 := by
    intro k hk
    by_contra he
    have h1 := hB k (by omega)
    have h2 := hK k hk
    omega
  have oddstep : ∀ k > K, S k % 2 = 1 → (b (k + 1)).Prime ∧ b (k + 1) ∣ b k := by
    intro k hk hs
    have hk1 := (inv k).1
    have hr : (b k).minFac.Prime := Nat.minFac_prime (by omega)
    have hrd : (b k).minFac ∣ b k := Nat.minFac_dvd _
    have hrB : B < (b k).minFac := by
      by_contra hle
      have h1 := hC _ (le_of_not_gt hle) hr k hrd
      have h2 := hK k hk
      omega
    have hle : b (k + 1) ≤ 2 * (b k).minFac := by
      have := hr.pos
      apply candidate_le (by omega)
      · intro hm
        rcases (history _ _).mp hm with he | ⟨i, _, he⟩
        · omega
        · have := hB i (he ▸ dvd_mul_right 2 _)
          omega
      · exact gcd_gt hr (dvd_mul_left _ _) hrd (by omega)
      · refine Nat.Coprime.mul_left ?_ ?_
        · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
        · exact (Nat.Prime.coprime_iff_not_dvd hr).mpr (fun hd => no_common hr hrd hd)
    obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd (show
      Nat.gcd (b (k + 1)) (b k) ≠ 1 by have := (step k).2.2.1; omega)
    have hlk := hlg.trans (Nat.gcd_dvd_right _ _)
    have hls := hlg.trans (Nat.gcd_dvd_left _ _)
    have hrl : (b k).minFac ≤ l := Nat.minFac_le_of_dvd hl.two_le hlk
    obtain ⟨c, hc⟩ := hls
    have ho := hodd (k + 1) (by omega)
    have hc2 : c ≤ 2 := Nat.le_of_mul_le_mul_left
      (show l * c ≤ l * 2 by omega) hl.pos
    have hc1 : c = 1 := by
      have h0 : c ≠ 0 := by
        intro e; rw [e, mul_zero] at hc; omega
      have h2 : c ≠ 2 := by
        intro e; rw [e] at hc; omega
      omega
    rw [hc1, mul_one] at hc
    rw [hc]; exact ⟨hl, hlk⟩
  have flip : ∀ k, K ≤ k → S (k + 1) % 2 = (S k + 1) % 2 := by
    intro k hk
    have := hodd (k + 1) (by omega)
    rw [S_succ]; omega
  obtain ⟨D, hD⟩ := (Set.Finite.bddAbove (s := {y | y ∈ terms (K + 3)}) (List.finite_toSet _))
  obtain ⟨K2, hK2⟩ := eventually_gt D
  have dec : ∀ k > K + K2, S k % 2 = 1 → S (k + 2) % 2 = 1 ∧ b (k + 3) < b (k + 1) := by
    intro k hk hs
    have hs1 := flip k (by omega)
    have hs2 := flip (k + 1) (by omega)
    have hs2' : S (k + 2) % 2 = 1 := by
      rw [show k + 1 + 1 = k + 2 by omega] at hs2; omega
    refine ⟨hs2', ?_⟩
    have hp := (oddstep k (by omega) hs).1
    have hl := oddstep (k + 2) (by omega) hs2'
    rw [show k + 2 + 1 = k + 3 by omega] at hl
    have hpD : D < b (k + 1) := hK2 _ (by omega)
    have hsq : b (k + 1) < b (k + 1) ^ 2 := by
      have := hp.one_lt
      rw [pow_two]; exact (Nat.lt_mul_iff_one_lt_left hp.pos).mpr this
    have hle : b (k + 2) ≤ b (k + 1) ^ 2 := by
      show b (k + 1 + 1) ≤ b (k + 1) ^ 2
      apply candidate_le (pow_pos hp.pos _)
      · intro hm
        rcases (history _ _).mp hm with he | ⟨i, hi, he⟩
        · have := hp.one_lt; omega
        · have hiK : K + 3 < i := by
            by_contra hle
            have : b i ≤ D := hD ((history _ _).mpr (Or.inr ⟨i, le_of_not_gt hle, rfl⟩))
            omega
          have hne : i ≠ k + 1 := by
            intro e; rw [e] at he; omega
          have hnp : ¬ (b i).Prime := by
            rw [he]; exact Nat.Prime.not_prime_pow le_rfl
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          have hj1 : S (j + 1) % 2 ≠ 1 := fun hh =>
            hnp (oddstep (j + 1) (by omega) hh).1
          have hj0 : S j % 2 = 1 := by
            have := flip j (by omega)
            omega
          have hq := (oddstep j (by omega) hj0).1
          have hg : 1 < Nat.gcd (b (j + 2)) (b (j + 1)) := (step (j + 1)).2.2.1
          have hqd : b (j + 1) ∣ b (j + 2) := by
            rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right (b (j + 2)) (b (j + 1))) with e | e
            · omega
            · exact e ▸ Nat.gcd_dvd_left _ _
          rw [he] at hqd
          have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
          have := b_injective e
          omega
      · exact gcd_gt hp (dvd_pow_self _ (by decide)) dvd_rfl hp.pos
      · exact Nat.Coprime.pow_left _ (inv (k + 1)).2
    have hpd : b (k + 1) ∣ b (k + 2) := by
      have hg : 1 < Nat.gcd (b (k + 2)) (b (k + 1)) := (step (k + 1)).2.2.1
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (b (k + 2)) (b (k + 1))) with e | e
      · omega
      · exact e ▸ Nat.gcd_dvd_left _ _
    have hne : b (k + 1) ≠ b (k + 3) := fun e => by
      have := b_injective e; omega
    have hmul : b (k + 1) * b (k + 3) ∣ b (k + 2) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hl.1).mpr hne) hpd hl.2
    have h1 := (Nat.le_of_dvd (step (k + 1)).1 hmul).trans hle
    rw [pow_two] at h1
    have h2 := Nat.le_of_mul_le_mul_left h1 hp.pos
    omega
  obtain ⟨k0, hk0, hs0⟩ : ∃ k0 > K + K2, S k0 % 2 = 1 := by
    by_cases hs : S (K + K2 + 1) % 2 = 1
    · exact ⟨_, by omega, hs⟩
    · have := flip (K + K2 + 1) (by omega)
      exact ⟨K + K2 + 1 + 1, by omega, by omega⟩
  have chain : ∀ n, S (k0 + 2 * n) % 2 = 1 ∧ b (k0 + 2 * n + 1) + n ≤ b (k0 + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using hs0, by simp⟩
    | succ n ih =>
      have h := dec (k0 + 2 * n) (by omega) ih.1
      rw [show k0 + 2 * (n + 1) = k0 + 2 * n + 2 by omega]
      refine ⟨h.1, ?_⟩
      rw [show k0 + 2 * n + 2 + 1 = k0 + 2 * n + 3 by omega]
      have := h.2
      have := ih.2
      omega
  have h1 := (chain (b (k0 + 1) + 1)).2
  omega

private theorem appears_of {x : ℕ} (hx : 1 < x)
    (h : ∀ B : ℕ, ∃ k : ℕ, B < b k ∧ ∀ q : ℕ, q.Prime → q ∣ x → q ∣ b k) :
    ∃ i, b i = x := by
  by_contra hmiss
  obtain ⟨K, hK⟩ := eventually_gt x
  obtain ⟨C, hC⟩ := (Set.Finite.bddAbove (s := {y | y ∈ terms K}) (List.finite_toSet _))
  obtain ⟨k, hk, hq⟩ := h C
  have hkK : K < k := by
    by_contra hle
    have : b k ≤ C := hC ((history _ _).mpr (Or.inr ⟨k, le_of_not_gt hle, rfl⟩))
    omega
  have hle : b (k + 1) ≤ x := by
    apply candidate_le (by omega)
    · intro hm
      rcases (history _ _).mp hm with he | ⟨i, _, he⟩
      · omega
      · exact hmiss ⟨i, he⟩
    · obtain ⟨q, hqp, hqx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
      exact gcd_gt hqp hqx (hq q hqp hqx) (by have := (inv k).1; omega)
    · exact Nat.coprime_of_dvd fun q hqp hqx hqs => no_common hqp (hq q hqp hqx) hqs
  exact (not_le_of_gt (hK (k + 1) (by omega))) hle

private def P (T : Finset ℕ) : Prop := ∀ B : ℕ, ∃ k : ℕ, B < b k ∧ (b k).primeFactors = T

private theorem extend {T : Finset ℕ} {t x : ℕ} (hT : P T) (ht : t.Prime) (htT : t ∉ T)
    (hx : 1 < x) (hf : x.primeFactors = insert t T) : ∃ i, b i = x := by
  by_contra hmiss
  have unused : ∀ k, x ∉ terms k := by
    intro k hm
    rcases (history _ _).mp hm with he | ⟨i, _, he⟩
    · omega
    · exact hmiss ⟨i, he⟩
  obtain ⟨K, hK⟩ := eventually_gt x
  obtain ⟨C, hC⟩ := (Set.Finite.bddAbove (s := {y | y ∈ terms (K + 1)}) (List.finite_toSet _))
  obtain ⟨k, hk, hkf⟩ := hT (max C x)
  have hkK : K + 1 < k := by
    by_contra hle
    have : b k ≤ C := hC ((history _ _).mpr (Or.inr ⟨k, le_of_not_gt hle, rfl⟩))
    omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have inT : ∀ q ∈ T, q.Prime ∧ q ∣ b (m + 1) ∧ q ∣ x := by
    intro q hq
    have h1 := Nat.mem_primeFactors.mp (hkf.symm ▸ hq : q ∈ (b (m + 1)).primeFactors)
    have h2 := Nat.mem_primeFactors.mp
      (hf.symm ▸ Finset.mem_insert_of_mem hq : q ∈ x.primeFactors)
    exact ⟨h1.1, h1.2.1, h2.2.1⟩
  have ofx : ∀ q, q.Prime → q ∣ x → q = t ∨ q ∈ T := by
    intro q hq hd
    have : q ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩
    rw [hf] at this
    exact Finset.mem_insert.mp this
  have common : ∀ j, 1 < Nat.gcd (b (m + 1)) j → ∃ r ∈ T, r.Prime ∧ r ∣ j := by
    intro j hj
    obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (show
      Nat.gcd (b (m + 1)) j ≠ 1 by omega)
    have h1 := hrg.trans (Nat.gcd_dvd_left _ _)
    have h0 := (step m).1
    refine ⟨r, ?_, hr, hrg.trans (Nat.gcd_dvd_right _ _)⟩
    rw [← hkf]
    exact Nat.mem_primeFactors.mpr ⟨hr, h1, by omega⟩
  have htS : t ∣ S (m + 1) := by
    by_contra hts
    have hle : b (m + 1 + 1) ≤ x := by
      apply candidate_le (by omega) (unused _)
      · have h1 := (inv (m + 1)).1
        obtain ⟨r, hrT, hr, hrb⟩ := common (b (m + 1)) (by rw [Nat.gcd_self]; exact h1)
        exact gcd_gt hr (inT r hrT).2.2 hrb (by omega)
      · refine Nat.coprime_of_dvd fun q hq hqx hqs => ?_
        rcases ofx q hq hqx with e | e
        · exact hts (e ▸ hqs)
        · exact no_common hq (inT q e).2.1 hqs
    exact (not_le_of_gt (hK (m + 1 + 1) (by omega))) hle
  have hle : b (m + 1) ≤ x := by
    apply candidate_le (by omega) (unused _)
    · obtain ⟨r, hrT, hr, hrb⟩ := common (b m) (step m).2.2.1
      have := (inv m).1
      exact gcd_gt hr (inT r hrT).2.2 hrb (by omega)
    · refine Nat.coprime_of_dvd fun q hq hqx hqs => ?_
      rcases ofx q hq hqx with e | e
      · subst e
        rw [S_succ] at htS
        have hd : q ∣ b (m + 1) := (Nat.dvd_add_left hqs).mp htS
        apply htT
        rw [← hkf]
        have h0 := (step m).1
        exact Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩
      · apply no_common hq (inT q e).2.1
        rw [S_succ]
        exact Nat.dvd_add (inT q e).2.1 hqs
  omega

private theorem large_power {T : Finset ℕ} (hne : T.Nonempty) (hp : ∀ p ∈ T, p.Prime)
    (B : ℕ) : ∃ x : ℕ, B < x ∧ 1 < x ∧ x.primeFactors = T := by
  have h1 : 1 < ∏ p ∈ T, p := by
    obtain ⟨q, hq⟩ := hne
    have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p h => (hp p h).pos
    exact (hp q hq).one_lt.trans_le (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (fun p => p) hq))
  have h2 : B + 1 < (∏ p ∈ T, p) ^ (B + 1) := Nat.lt_pow_self h1
  refine ⟨(∏ p ∈ T, p) ^ (B + 1), by omega, by omega, ?_⟩
  rw [Nat.primeFactors_pow _ (by omega : B + 1 ≠ 0), Nat.primeFactors_prod hp]

private theorem appears {x : ℕ} (hx : 1 < x) : ∃ i, b i = x := by
  obtain ⟨q, hq, hr⟩ := recurrent_prime
  have base : P {q} := by
    intro B
    obtain ⟨y, hyB, hy1, hyf⟩ := large_power (T := {q}) (Finset.singleton_nonempty q)
      (fun p h => (Finset.mem_singleton.mp h) ▸ hq) B
    have : ∃ i, b i = y := by
      apply appears_of hy1
      intro C
      obtain ⟨k, hk, hd⟩ := hr C
      refine ⟨k, hk, fun p hp hpy => ?_⟩
      have : p ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpy, by omega⟩
      rw [hyf, Finset.mem_singleton] at this
      exact this ▸ hd
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by omega, by rw [hi, hyf]⟩
  have all : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → P (insert q U) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simpa using base
    | @insert t U _ ih =>
      intro hU
      have hU' : ∀ p ∈ U, p.Prime := fun p h => hU p (Finset.mem_insert_of_mem h)
      have ht := hU t (Finset.mem_insert_self _ _)
      have hP := ih hU'
      rw [Finset.insert_comm]
      by_cases htm : t ∈ insert q U
      · rwa [Finset.insert_eq_of_mem htm]
      · intro B
        obtain ⟨y, hyB, hy1, hyf⟩ := large_power (T := insert t (insert q U))
          (Finset.insert_nonempty _ _) (fun p h => by
            rcases Finset.mem_insert.mp h with e | h
            · exact e ▸ ht
            rcases Finset.mem_insert.mp h with e | h
            · exact e ▸ hq
            exact hU' p h) B
        obtain ⟨i, hi⟩ := extend hP ht htm hy1 hyf
        exact ⟨i, by omega, by rw [hi, hyf]⟩
  apply appears_of hx
  intro B
  obtain ⟨k, hk, hkf⟩ := all x.primeFactors (fun p h => Nat.prime_of_mem_primeFactors h) B
  refine ⟨k, hk, fun p hp hpx => ?_⟩
  have : p ∈ (b k).primeFactors := by
    rw [hkf]
    exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hpx, by omega⟩)
  exact Nat.dvd_of_mem_primeFactors this

private theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

private theorem reverse_first (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons, List.getD_append, ih]
    simp [terms_length]

private theorem reverse_get {i k : ℕ} (h : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = b i := by
  induction k with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons]
    by_cases hi : i ≤ k
    · rw [List.getD_append _ _ _ _ (by simp [terms_length]; omega), ih hi]
    · have he : i = k + 1 := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp [terms_length])]
      rw [List.length_reverse, terms_length, show k + 1 + 1 = k + 2 by omega, Nat.sub_self]
      rfl

private theorem a_one : a 1 = 1 := by
  simpa [a] using reverse_first 1

private theorem a_shift (i : ℕ) : a (i + 2) = b i := by
  unfold a
  rw [if_neg (by omega : i + 2 ≠ 0)]
  exact reverse_get (by omega)

theorem bij : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have split (n : ℕ) (hn : 1 ≤ n) : n = 1 ∨ ∃ i, n = i + 2 := by
    by_cases he : n = 1
    · exact Or.inl he
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases split n hn with rfl | ⟨i, rfl⟩
    · rw [a_one]; exact le_refl 1
    · rw [a_shift]; exact (inv i).1.le
  · intro n hn m hm he
    rcases split n hn with rfl | ⟨i, rfl⟩ <;>
      rcases split m hm with rfl | ⟨j, rfl⟩
    · rfl
    · rw [a_one, a_shift] at he
      have := (inv j).1
      omega
    · rw [a_one, a_shift] at he
      have := (inv i).1
      omega
    · rw [a_shift, a_shift] at he
      rw [b_injective he]
  · intro x hx
    change 1 ≤ x at hx
    by_cases he : x = 1
    · subst x
      exact ⟨1, le_refl 1, a_one⟩
    · obtain ⟨i, hi⟩ := appears (show 1 < x by omega)
      exact ⟨i + 2, by change 1 ≤ i + 2; omega, (a_shift i).trans hi⟩

end OMA.S_oeis_a357777

open OMA.S_oeis_a357777

theorem OMA.solution : type_of% @OMA.S_oeis_a357777.main := by
  exact OMA.S_oeis_a357777.bij
