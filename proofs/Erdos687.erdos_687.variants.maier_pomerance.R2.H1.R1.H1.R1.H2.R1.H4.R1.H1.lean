import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Proof of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H4.R1.H1
-- Credit: @carterleffen

/-!
# Individual upper sieve bound on squarefree arithmetic progressions

Proves `H1` of the Section 10 aligned-bin reduction using Selberg's upper bound
sieve at level `D = floor(m^(3/4))` combined with Mertens' lower bound
`prod_{p <= m} (1 - 1/p) >= c / log m`.
-/

namespace H4R1H1
open Finset Real
open scoped Classical

lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

noncomputable def CM : ℝ := Real.log 4 + 1 + primePowerConst

lemma CM_pos : 0 < CM := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := primePowerConst_nonneg
  unfold CM
  linarith

lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ CM := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold CM; constructor <;> linarith

lemma primesLE_eq_range_filter (N : ℕ) :
    Nat.primesLE N = (Finset.range (N + 1)).filter Nat.Prime := by
  ext p
  simp [Nat.mem_primesLE]

lemma sum_Ioc_sub_prev (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma sum_log_div_p_Ioc_ge {A B : ℕ} (hAB : A ≤ B) :
    Real.log B - Real.log A - 2 * CM ≤
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log p / p := by
  have hsplit : Nat.primesLE B = Nat.primesLE A ∪ (Finset.Ioc A B).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hpB, hpp⟩
      by_cases hpA : p ≤ A
      · exact Or.inl ⟨hpA, hpp⟩
      · exact Or.inr ⟨⟨by omega, hpB⟩, hpp⟩
    · rintro (⟨hpA, hpp⟩ | ⟨⟨_, hpB⟩, hpp⟩)
      · exact ⟨hpA.trans hAB, hpp⟩
      · exact ⟨hpB, hpp⟩
  have hdisj : Disjoint (Nat.primesLE A) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hA hI
    have := (Nat.mem_primesLE.mp hA).1
    have := (mem_Ioc.mp (mem_filter.mp hI).1).1
    omega
  have hsum : ∑ p ∈ Nat.primesLE B, Real.log p / p =
      (∑ p ∈ Nat.primesLE A, Real.log p / p) +
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log p / p := by
    rw [hsplit, Finset.sum_union hdisj]
  have hA := (abs_le.mp (abs_sum_log_div_sub_log_le_nat A)).2
  have hB := (abs_le.mp (abs_sum_log_div_sub_log_le_nat B)).1
  linarith

/-- Discrete Abel summation bound for bounded error sequences weighted by a nonneg antitone `f`. -/
lemma abel_error_sum_le {E f : ℕ → ℝ} {C : ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hE : ∀ n, A ≤ n → n ≤ B → |E n| ≤ C)
    (hf_nn : ∀ n, A ≤ n → n ≤ B → 0 ≤ f n)
    (hf_anti : ∀ n, A ≤ n → n < B → f (n + 1) ≤ f n) :
    ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * C * f A := by
  have htel : ∀ m, A ≤ m →
      ∑ n ∈ Finset.Ioc A m, (E n - E (n - 1)) * f n =
        E m * f m - E A * f A + ∑ n ∈ Finset.Ico A m, E n * (f n - f (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ihj =>
      have hIoc : Finset.Ioc A (j + 1) = insert (j + 1) (Finset.Ioc A j) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ihj]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel B hAB]
  have hsum_le : ∑ n ∈ Finset.Ico A B, E n * (f n - f (n + 1)) ≤
      ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' := mem_Ico.mp hn
    have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn'.1 hn'.2)
    have hEn : E n ≤ C := (abs_le.mp (hE n hn'.1 hn'.2.le)).2
    exact mul_le_mul_of_nonneg_right hEn hdiff
  have htelesc : ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) = C * (f A - f B) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsub : ∀ m, A ≤ m → ∑ n ∈ Finset.Ico A m, (f n - f (n + 1)) = f A - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ihj =>
        have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ihj]
        ring
    exact hsub B hAB
  have h1 : E B * f B ≤ C * f B :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hE B hAB le_rfl)).2 (hf_nn B hAB le_rfl)
  have h2 : -E A * f A ≤ C * f A := by
    have := (abs_le.mp (hE A le_rfl hAB)).1
    have := hf_nn A le_rfl hAB
    nlinarith
  linarith

lemma sum_primes_Ioc_weighted_eq {f : ℕ → ℝ} {A B : ℕ} :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p =
      ∑ n ∈ Finset.Ioc A B,
        ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
         (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have hstep : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hpn, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    · simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hpp⟩
        refine ⟨?_, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact absurd hpp hp
        · omega
      · rintro ⟨hpn, hpp⟩
        exact ⟨by omega, hpp⟩
  rw [hstep]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert hnot, add_sub_cancel_right]
  · simp

lemma sum_inv_p_mul_log_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log p) ≤
      1 / Real.log A - 1 / Real.log B + 2 * CM / (Real.log A) ^ 2 := by
  let f : ℕ → ℝ := fun n => 1 / (Real.log n) ^ 2
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log p) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      1 / Real.log A - 1 / Real.log B := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (-(1 / Real.log n) - -(1 / Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by linarith)
      have hmono : Real.log (n - 1 : ℕ) ≤ Real.log n := Real.log_le_log (by linarith) hle_n
      dsimp [f]
      have hrhs : -(1 / Real.log n) - -(1 / Real.log (n - 1 : ℕ)) =
          (Real.log n - Real.log (n - 1 : ℕ)) / (Real.log (n - 1 : ℕ) * Real.log n) := by
        field_simp; ring
      rw [hrhs, mul_one_div]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmono) (mul_pos hl1 hl2) (by nlinarith)
    have htel := sum_Ioc_sub_prev (fun n => -(1 / Real.log (n : ℝ))) hAB
    linarith
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / (Real.log A) ^ 2 := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n _ _ => by dsimp [f]; positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hl1) (by nlinarith))
    have heq : 2 * CM * f A = 2 * CM / (Real.log A) ^ 2 := by dsimp [f]; ring
    linarith
  linarith

lemma sum_inv_p_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A := by
  let f : ℕ → ℝ := fun n => 1 / Real.log n
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      Real.log (Real.log B / Real.log A) := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hrat_pos : 0 < Real.log n / Real.log (n - 1 : ℕ) := div_pos hl2 hl1
      have h1 : 1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ ≤
          Real.log (Real.log n / Real.log (n - 1 : ℕ)) := by
        have h := Real.add_one_le_exp (-Real.log (Real.log n / Real.log (n - 1 : ℕ)))
        rw [Real.exp_neg, Real.exp_log hrat_pos] at h
        linarith
      rw [Real.log_div hl2.ne' hl1.ne'] at h1
      dsimp [f]
      have heq : (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log n) =
          1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ := by
        field_simp
      rwa [heq]
    have htel := sum_Ioc_sub_prev (fun n => Real.log (Real.log (n : ℝ))) hAB
    have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    rw [Real.log_div hlB.ne' hlA.ne']
    exact hle.trans_eq htel
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / Real.log A := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n hn _ => by
        dsimp [f]
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one hl1 hle)
    have heq : 2 * CM * f A = 2 * CM / Real.log A := by dsimp [f]; ring
    linarith
  linarith


lemma one_sub_inv_inv_le_exp_sharp {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have h1sub_pos : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have hmul : 1 ≤ (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) := by
    have hdiff : (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) - 1 =
        ((p : ℝ) - 2) / (p : ℝ) ^ 3 := by
      field_simp [hp_pos.ne']; ring
    have hnn : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) ^ 3 := div_nonneg (by linarith) (pow_nonneg hp_pos.le 3)
    linarith
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + (p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹ :=
    (inv_le_iff_one_le_mul₀ h1sub_pos).mpr (by linarith)
  exact h1.trans (by linarith [Real.add_one_le_exp ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹)])

lemma sum_inv_sq_Ioc_le (B : ℕ) :
    ∑ p ∈ (Finset.Ioc 2 B).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have hsub : (Finset.Ioc 2 B).filter Nat.Prime ⊆ Finset.Ioc 1 B := by
    intro p hp
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨by omega, h.2⟩
  have h1 : ∑ p ∈ (Finset.Ioc 2 B).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ioc 1 B, ((n : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ n ∈ Finset.Ioc 1 B, ((n : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ioc 1 B, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn2 : 2 ≤ n := (mem_Ioc.mp hn).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnm1_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have heq : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ = ((n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹ := by
      rw [hcast]; field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]; ring
    rw [heq]
    apply inv_anti₀ (mul_pos hn_pos hnm1_pos)
    rw [hcast]
    nlinarith
  have h3 : ∑ n ∈ Finset.Ioc 1 B, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) ≤ 1 := by
    rcases le_or_gt 1 B with h1B | hB0
    · have htel := sum_Ioc_sub_prev (fun k : ℕ => -((k : ℝ)⁻¹)) h1B
      have heq : ∑ n ∈ Finset.Ioc 1 B, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
          ∑ n ∈ Finset.Ioc 1 B, (-((n : ℝ)⁻¹) - -(((n - 1 : ℕ) : ℝ)⁻¹)) := by
        apply Finset.sum_congr rfl; intro n _; ring
      rw [heq, htel]
      norm_num
    · have hempty : Finset.Ioc 1 B = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]; norm_num
  linarith

noncomputable def mertensConst : ℝ := Real.log 2 / (2 * Real.exp (2 * CM / Real.log 2 + 2))

lemma mertensConst_pos : 0 < mertensConst := by
  unfold mertensConst
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

lemma mertens_euler_lower (m : ℕ) (hm : 2 ≤ m) :
    mertensConst / Real.log m ≤ ∏ p ∈ Nat.primesLE m, (1 - (p : ℝ)⁻¹) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  let Qdiff := (Finset.Ioc 2 m).filter Nat.Prime
  have hsplit : Nat.primesLE m = insert 2 Qdiff := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc, Qdiff]
    constructor
    · rintro ⟨hpm, hp⟩
      rcases eq_or_lt_of_le hp.two_le with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hgt, hpm⟩, hp⟩
    · rintro (rfl | ⟨⟨_, hpm⟩, hp⟩)
      · exact ⟨hm, Nat.prime_two⟩
      · exact ⟨hpm, hp⟩
  have h2not : (2 : ℕ) ∉ Qdiff := by
    simp [Qdiff]
  have hprod_eq : ∏ p ∈ Nat.primesLE m, (1 - (p : ℝ)⁻¹) =
      (1 / 2 : ℝ) * ∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹) := by
    rw [hsplit, Finset.prod_insert h2not]
    norm_num
  have hQdiff_pos : 0 < ∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have hinv_le : (∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹))⁻¹ ≤
      Real.exp (∑ p ∈ Qdiff, ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹)) := by
    rw [← Finset.prod_inv_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      exact one_sub_inv_inv_le_exp_sharp (mem_filter.mp hp).2.two_le
  have hsum_bound : ∑ p ∈ Qdiff, ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) ≤
      Real.log (Real.log m / Real.log 2) + (2 * CM / Real.log 2 + 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := sum_inv_p_Ioc_le (A := 2) (B := m) le_rfl hm
    have h2 := sum_inv_sq_Ioc_le m
    dsimp [Qdiff]
    linarith
  have hexp_bound : (∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹))⁻¹ ≤
      (Real.log m / Real.log 2) * Real.exp (2 * CM / Real.log 2 + 2) := by
    calc
      _ ≤ Real.exp (Real.log (Real.log m / Real.log 2) + (2 * CM / Real.log 2 + 2)) :=
        hinv_le.trans (Real.exp_le_exp.mpr hsum_bound)
      _ = Real.exp (Real.log (Real.log m / Real.log 2)) * Real.exp (2 * CM / Real.log 2 + 2) :=
        Real.exp_add _ _
      _ = (Real.log m / Real.log 2) * Real.exp (2 * CM / Real.log 2 + 2) := by
        rw [Real.exp_log (div_pos hlogm hlog2)]
  have hlow : (Real.log 2 / (Real.exp (2 * CM / Real.log 2 + 2) * Real.log m)) ≤
      ∏ p ∈ Qdiff, (1 - (p : ℝ)⁻¹) := by
    have hinv := inv_anti₀ (inv_pos.mpr hQdiff_pos) hexp_bound
    rw [inv_inv] at hinv
    calc
      Real.log 2 / (Real.exp (2 * CM / Real.log 2 + 2) * Real.log m) =
          ((Real.log m / Real.log 2) * Real.exp (2 * CM / Real.log 2 + 2))⁻¹ := by
        field_simp [hlog2.ne', hlogm.ne']
      _ ≤ _ := hinv
  rw [hprod_eq]
  unfold mertensConst
  have heq : Real.log 2 / (2 * Real.exp (2 * CM / Real.log 2 + 2)) / Real.log m =
      (1 / 2 : ℝ) * (Real.log 2 / (Real.exp (2 * CM / Real.log 2 + 2) * Real.log m)) := by
    field_simp [hlog2.ne', hlogm.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_left hlow (by norm_num)


/- ### Part 2: CRT and interval congruence counts -/

lemma crt_prime_finset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℕ) :
    ∃ r : ℕ, ∀ n : ℕ, (∀ p ∈ S, n ≡ a p [MOD p]) ↔ n ≡ r [MOD ∏ p ∈ S, p] := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n => ?_⟩
    simp [Nat.modEq_one]
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨r0, hr0⟩ := ih hs
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    let cr := Nat.chineseRemainder hcop (a p) r0
    refine ⟨cr.val, fun n => ?_⟩
    rw [Finset.prod_insert hps, Nat.modEq_and_modEq_iff_modEq_mul hcop |>.symm]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans cr.property.1.symm, ((hr0 n).mp h2).trans cr.property.2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans cr.property.1, (hr0 n).mpr (h2.trans cr.property.2)⟩

lemma crt_squarefree {d : ℕ} (hd : Squarefree d) (a : ℕ → ℕ) :
    ∃ r : ℕ, ∀ n : ℕ, (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ↔ n ≡ r [MOD d] := by
  obtain ⟨r, hr⟩ := crt_prime_finset d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) a
  rw [Nat.prod_primeFactors_of_squarefree hd] at hr
  exact ⟨r, hr⟩

lemma card_Icc_modEq_error (Y M r : ℕ) (hM : 0 < M) :
    |(((Finset.Icc 1 Y).filter (fun n => n ≡ r [MOD M])).card : ℝ) - (Y : ℝ) / (M : ℝ)| ≤ 1 := by
  let r0 := r % M
  have hr0_lt : r0 < M := Nat.mod_lt r hM
  have hfilt : (Finset.Icc 1 Y).filter (fun n => n ≡ r [MOD M]) =
      (Finset.Icc 1 Y).filter (fun n => n % M = r0) := by
    apply Finset.filter_congr; intro n _; rfl
  rw [hfilt]
  have hM_rpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiv_lo : ((Y / M : ℕ) : ℝ) ≤ (Y : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_rpos]
    exact_mod_cast Nat.div_mul_le_self Y M
  have hdiv_hi : (Y : ℝ) / (M : ℝ) < ((Y / M : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hM_rpos]
    have h := Nat.lt_div_mul_add (a := Y) hM
    have h' : (Y : ℝ) < ((Y / M : ℕ) : ℝ) * M + M := by exact_mod_cast h
    linarith
  by_cases hr0 : r0 = 0
  · have hcard : ((Finset.Icc 1 Y).filter (fun n => n % M = r0)).card = Y / M := by
      have heq : (Finset.Icc 1 Y).filter (fun n => n % M = r0) =
          (Finset.Icc 1 (Y / M)).image (fun j => M * j) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, hr0]
        constructor
        · rintro ⟨⟨hn1, hnY⟩, hmod⟩
          refine ⟨n / M, ⟨?_, Nat.div_le_div_right hnY⟩, ?_⟩
          · exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)) hM
          · have hdm := Nat.div_add_mod n M
            rw [hmod, add_zero] at hdm
            exact hdm
        · rintro ⟨j, ⟨hj1, hjY⟩, rfl⟩
          refine ⟨⟨by nlinarith, ?_⟩, Nat.mul_mod_right M j⟩
          calc M * j ≤ M * (Y / M) := Nat.mul_le_mul_left M hjY
            _ ≤ Y := Nat.mul_div_le Y M
      rw [heq, Finset.card_image_of_injective _ (fun j1 j2 h => Nat.eq_of_mul_eq_mul_left hM h),
        Nat.card_Icc]
      exact Nat.add_sub_cancel _ _
    rw [hcard, abs_le]
    constructor <;> linarith
  · have hr0_pos : 0 < r0 := Nat.pos_of_ne_zero hr0
    let k := if r0 ≤ Y % M then Y / M + 1 else Y / M
    have hcard : ((Finset.Icc 1 Y).filter (fun n => n % M = r0)).card = k := by
      have heq : (Finset.Icc 1 Y).filter (fun n => n % M = r0) =
          (Finset.range k).image (fun j => M * j + r0) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨hn1, hnY⟩, hmod⟩
          refine ⟨n / M, ?_, by have := Nat.div_add_mod n M; omega⟩
          have hq := Nat.div_add_mod n M
          have hY := Nat.div_add_mod Y M
          have hdiv_le : n / M ≤ Y / M := Nat.div_le_div_right hnY
          dsimp [k]
          split_ifs with hle
          · exact Nat.lt_succ_of_le hdiv_le
          · rcases lt_or_eq_of_le hdiv_le with hlt | heq
            · exact hlt
            · exfalso
              rw [heq, hmod] at hq
              omega
        · rintro ⟨j, hj, rfl⟩
          refine ⟨⟨by omega, ?_⟩, ?_⟩
          · have hY := Nat.div_add_mod Y M
            dsimp [k] at hj
            split_ifs at hj with hle
            · have : M * j ≤ M * (Y / M) := Nat.mul_le_mul_left M (by omega)
              omega
            · have hle1 : M * (j + 1) ≤ M * (Y / M) := Nat.mul_le_mul_left M (by omega)
              have hexp : M * (j + 1) = M * j + M := by ring
              omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt]
      rw [heq, Finset.card_image_of_injective _ (fun j1 j2 h => by
        have : M * j1 = M * j2 := by omega
        exact Nat.eq_of_mul_eq_mul_left hM this), Finset.card_range]
    rw [hcard]
    have hk_bounds : ((Y / M : ℕ) : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ ((Y / M : ℕ) : ℝ) + 1 := by
      dsimp [k]
      split_ifs
      · push_cast; constructor <;> linarith
      · constructor <;> linarith
    rw [abs_le]
    constructor <;> linarith

/- ### Part 3: Selberg upper bound sieve -/

lemma totient_eq_prod_sub_one_of_squarefree {k : ℕ} (hk : Squarefree k) :
    k.totient = ∏ p ∈ k.primeFactors, (p - 1) := by
  have hk0 : k ≠ 0 := hk.ne_zero
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hk0
  | one => simp
  | prime_pow p e hp he =>
    have he1 : e = 1 := by
      by_contra hne
      have hge2 : 2 ≤ e := by omega
      have : p * p ∣ p ^ e := by
        rw [← pow_two]; exact pow_dvd_pow p hge2
      exact hp.not_isUnit (hk p this)
    subst he1
    simp [Nat.totient_prime hp, hp.primeFactors]
  | coprime a b ha hb hcop iha ihb =>
    have hsqa : Squarefree a := hk.squarefree_of_dvd (dvd_mul_right a b)
    have hsqb : Squarefree b := hk.squarefree_of_dvd (dvd_mul_left b a)
    rw [Nat.totient_mul hcop, iha hsqa hsqa.ne_zero, ihb hsqb hsqb.ne_zero,
      Nat.primeFactors_mul hsqa.ne_zero hsqb.ne_zero,
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]

lemma sum_inv_totient_divisors_of_squarefree {k : ℕ} (hk : Squarefree k) :
    ∑ s ∈ k.divisors, ((s.totient : ℝ))⁻¹ = (k : ℝ) / (k.totient : ℝ) := by
  have hk0 : k ≠ 0 := hk.ne_zero
  have hphi_pos : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk0)
  rw [eq_div_iff hphi_pos.ne', Finset.sum_mul]
  have hsum : ∑ s ∈ k.divisors, ((s.totient : ℝ))⁻¹ * (k.totient : ℝ) =
      ∑ s ∈ k.divisors, ((k / s).totient : ℝ) := by
    apply Finset.sum_congr rfl
    intro s hs
    have hsd : s ∣ k := Nat.dvd_of_mem_divisors hs
    have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hsd (Nat.pos_of_ne_zero hk0)
    have hcop : s.Coprime (k / s) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 : p ∣ s := hpd.trans (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ k / s := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpp : p * p ∣ k := by
        have := mul_dvd_mul hp1 hp2
        rwa [Nat.mul_div_cancel' hsd] at this
      exact hp.not_isUnit (hk p hpp)
    have htm : (k.totient : ℝ) = (s.totient : ℝ) * ((k / s).totient : ℝ) := by
      have h := Nat.totient_mul hcop
      rw [Nat.mul_div_cancel' hsd] at h
      exact_mod_cast h
    have hsphi_ne : (s.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs_pos).ne'
    rw [htm, inv_mul_cancel_left₀ hsphi_ne]
  rw [hsum, ← Nat.cast_sum]
  have hbij : ∑ s ∈ k.divisors, (k / s).totient = ∑ t ∈ k.divisors, t.totient := by
    apply Finset.sum_nbij (fun s => k / s)
    · intro s hs; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hs), hk0⟩
    · intro s1 hs1 s2 hs2 heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs1)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs2)
      have hd_pos : 0 < k / s1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
        (Nat.dvd_of_mem_divisors hs1)) (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hs1) (Nat.pos_of_ne_zero hk0))
      dsimp at heq
      rw [← heq] at h2
      exact Nat.eq_of_mul_eq_mul_right hd_pos (h1.trans h2.symm)
    · intro t ht
      refine ⟨k / t, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ht), hk0⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors ht) hk0
    · intro _ _; rfl
  rw [hbij, Nat.sum_totient]

lemma moebius_mul_of_squarefree_mul {k r : ℕ} (hkr : Squarefree (k * r)) :
    (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius (k * r) : ℝ) =
      (ArithmeticFunction.moebius k : ℝ) := by
  have hcop : k.Coprime r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact hp.not_isUnit (hkr p (mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _))
      (hpd.trans (Nat.gcd_dvd_right _ _))))
  have hmul : ArithmeticFunction.moebius (k * r) =
      ArithmeticFunction.moebius k * ArithmeticFunction.moebius r :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hsqr : Squarefree r := hkr.squarefree_of_dvd (dvd_mul_left r k)
  have hmu_sq : (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius r : ℝ) = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsqr]
    push_cast
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hmul]
  push_cast
  calc
    (ArithmeticFunction.moebius r : ℝ) * ((ArithmeticFunction.moebius k : ℝ) *
        (ArithmeticFunction.moebius r : ℝ)) =
      (ArithmeticFunction.moebius k : ℝ) *
        ((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius r : ℝ)) := by ring
    _ = (ArithmeticFunction.moebius k : ℝ) := by rw [hmu_sq, mul_one]

lemma selberg_G_ge_harmonic (D : ℕ) (hD : 1 ≤ D) :
    ∑ n ∈ Finset.Icc 1 D, (n : ℝ)⁻¹ ≤
      ∑ k ∈ (Finset.Icc 1 D).filter Squarefree, ((k.totient : ℝ))⁻¹ := by
  let Kset := (Finset.Icc 1 D).filter Squarefree
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_mem : ∀ n ∈ Finset.Icc 1 D, rad n ∈ Kset := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnD : n ≤ D := (mem_Icc.mp hn).2
    have hsq : Squarefree (rad n) := by
      dsimp [rad]
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p hp q hq hpq
        change IsRelPrime p q
        rw [← Nat.coprime_iff_isRelPrime]
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq
      · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).squarefree
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hpos : 0 < rad n := Nat.pos_of_dvd_of_pos hdvd (by omega)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd (by omega) hdvd).trans hnD⟩, hsq⟩
  have hfiber : ∑ n ∈ Finset.Icc 1 D, (n : ℝ)⁻¹ =
      ∑ k ∈ Kset, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => rad n = k), (n : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  rw [hfiber]
  apply Finset.sum_le_sum
  intro k hk
  have hk_sq : Squarefree k := (mem_filter.mp hk).2
  have hk_pos : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
  have hgeom : ∀ p : ℕ, p.Prime →
      ∑ e ∈ Finset.range (D + 1), ((p : ℝ) ^ e)⁻¹ ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := by
      have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      linarith
    have h1sub : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    have heq : ∑ e ∈ Finset.range (D + 1), ((p : ℝ) ^ e)⁻¹ =
        ∑ e ∈ Finset.range (D + 1), ((p : ℝ)⁻¹) ^ e := by
      apply Finset.sum_congr rfl; intro e _; rw [inv_pow]
    rw [heq, geom_sum_eq hp_inv_lt1.ne]
    rw [show ((p : ℝ)⁻¹ ^ (D + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
        (-(1 - (p : ℝ)⁻¹ ^ (D + 1))) / (-(1 - (p : ℝ)⁻¹)) by ring, neg_div_neg_eq]
    conv_rhs => rw [inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ h1sub.le
    have : 0 ≤ (p : ℝ)⁻¹ ^ (D + 1) := by positivity
    linarith
  have hprod_ge : ∑ n ∈ (Finset.Icc 1 D).filter (fun n => rad n = k), (n : ℝ)⁻¹ ≤
      (k : ℝ)⁻¹ * ∏ p ∈ k.primeFactors, ∑ e ∈ Finset.range (D + 1), ((p : ℝ) ^ e)⁻¹ := by
    rw [Finset.prod_sum, Finset.mul_sum]
    let B := k.primeFactors.pi (fun _ => Finset.range (D + 1))
    let g : ℕ → (∀ p ∈ k.primeFactors, ℕ) := fun n p _ => n.factorization p - 1
    have hmaps : ∀ n ∈ (Finset.Icc 1 D).filter (fun n => rad n = k), g n ∈ B := by
      intro n hn
      simp only [B, Finset.mem_pi, Finset.mem_range]
      intro p hp
      have hnI := mem_Icc.mp (mem_filter.mp hn).1
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hpow : p ^ (n.factorization p) ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have hlt : n.factorization p < p ^ (n.factorization p) :=
        Nat.lt_pow_self hp_pr.one_lt
      dsimp [g]; omega
    have hinj : Set.InjOn g ((Finset.Icc 1 D).filter (fun n => rad n = k)) := by
      intro n1 hn1 n2 hn2 hgf
      have h1I := mem_Icc.mp (mem_filter.mp hn1).1
      have h2I := mem_Icc.mp (mem_filter.mp hn2).1
      have hr1 : rad n1 = k := (mem_filter.mp hn1).2
      have hr2 : rad n2 = k := (mem_filter.mp hn2).2
      have hpf1 : n1.primeFactors = k.primeFactors := by
        rw [← hr1]; dsimp [rad]
        rw [Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
      have hpf2 : n2.primeFactors = k.primeFactors := by
        rw [← hr2]; dsimp [rad]
        rw [Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro p
      by_cases hp : p ∈ k.primeFactors
      · have h1pos : 0 < n1.factorization p := by
          have : p ∈ n1.primeFactors := hpf1 ▸ hp
          exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors this) (by omega)
            (Nat.dvd_of_mem_primeFactors this)
        have h2pos : 0 < n2.factorization p := by
          have : p ∈ n2.primeFactors := hpf2 ▸ hp
          exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors this) (by omega)
            (Nat.dvd_of_mem_primeFactors this)
        have hpeq := congrFun (congrFun hgf p) hp
        dsimp [g] at hpeq
        omega
      · have h1z : n1.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization, hpf1]; exact hp
        have h2z : n2.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization, hpf2]; exact hp
        omega
    have hval : ∀ n ∈ (Finset.Icc 1 D).filter (fun n => rad n = k),
        (n : ℝ)⁻¹ = (k : ℝ)⁻¹ * ∏ p ∈ k.primeFactors.attach, ((p.val : ℝ) ^ g n p.val p.property)⁻¹ := by
      intro n hn
      have hnI := mem_Icc.mp (mem_filter.mp hn).1
      have hr : rad n = k := (mem_filter.mp hn).2
      have hpf : n.primeFactors = k.primeFactors := by
        rw [← hr]; dsimp [rad]
        rw [Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
      have hfact : n = k * ∏ p ∈ k.primeFactors.attach, p.val ^ (g n p.val p.property) := by
        have h0 := (Nat.prod_factorization_pow_eq_self (show n ≠ 0 by omega)).symm
        rw [Finsupp.prod, Nat.support_factorization, hpf] at h0
        have hk_eq : k = ∏ p ∈ k.primeFactors.attach, p.val := by
          rw [Finset.prod_attach k.primeFactors (fun p => p), Nat.prod_primeFactors_of_squarefree hk_sq]
        have hrhs : k * ∏ p ∈ k.primeFactors.attach, p.val ^ (g n p.val p.property) =
            ∏ p ∈ k.primeFactors.attach, (p.val * p.val ^ (g n p.val p.property)) := by
          rw [Finset.prod_mul_distrib, ← hk_eq]
        calc
          n = ∏ p ∈ k.primeFactors, p ^ n.factorization p := h0
          _ = ∏ p ∈ k.primeFactors.attach, p.val ^ n.factorization p.val :=
            (Finset.prod_attach k.primeFactors (fun p => p ^ n.factorization p)).symm
          _ = ∏ p ∈ k.primeFactors.attach, (p.val * p.val ^ (g n p.val p.property)) := by
            apply Finset.prod_congr rfl
            intro p _
            have hp_mem : p.val ∈ n.primeFactors := by rw [hpf]; exact p.property
            have hpos : 1 ≤ n.factorization p.val :=
              Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_mem) (by omega)
                (Nat.dvd_of_mem_primeFactors hp_mem)
            dsimp [g]
            rw [← pow_succ', Nat.sub_add_cancel hpos]
          _ = k * ∏ p ∈ k.primeFactors.attach, p.val ^ (g n p.val p.property) := hrhs.symm
      conv_lhs => rw [hfact, Nat.cast_mul, Nat.cast_prod, mul_inv, ← Finset.prod_inv_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro p _
      rw [Nat.cast_pow]
    classical
    let F := (Finset.Icc 1 D).filter (fun n => rad n = k)
    let B' := B.filter (fun f => ∃ n ∈ F, g n = f)
    calc
      ∑ n ∈ F, (n : ℝ)⁻¹
          = ∑ f ∈ B', (k : ℝ)⁻¹ * ∏ p ∈ k.primeFactors.attach, ((p.val : ℝ) ^ f p.val p.property)⁻¹ := by
        apply Finset.sum_nbij g
        · intro n hn
          exact mem_filter.mpr ⟨hmaps n hn, ⟨n, hn, rfl⟩⟩
        · exact hinj
        · intro f hf
          obtain ⟨n, hn, rfl⟩ := (mem_filter.mp hf).2
          exact ⟨n, hn, rfl⟩
        · exact hval
      _ ≤ ∑ f ∈ B, (k : ℝ)⁻¹ * ∏ p ∈ k.primeFactors.attach, ((p.val : ℝ) ^ f p.val p.property)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B)
          (fun _ _ _ => by positivity)
  have hphi_eq : (k : ℝ)⁻¹ * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = ((k.totient : ℝ))⁻¹ := by
    have hk_prod : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hk_sq]
    have hphi_prod : (k.totient : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
      rw [totient_eq_prod_sub_one_of_squarefree hk_sq, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [hk_prod, hphi_prod, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
  calc
    ∑ n ∈ (Finset.Icc 1 D).filter (fun n => rad n = k), (n : ℝ)⁻¹
        ≤ (k : ℝ)⁻¹ * ∏ p ∈ k.primeFactors, ∑ e ∈ Finset.range (D + 1), ((p : ℝ) ^ e)⁻¹ := hprod_ge
    _ ≤ (k : ℝ)⁻¹ * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.prod_le_prod
      · intro _ _; exact Finset.sum_nonneg (fun _ _ => by positivity)
      · intro p hp; exact hgeom p (Nat.prime_of_mem_primeFactors hp)
    _ = ((k.totient : ℝ))⁻¹ := hphi_eq

lemma harmonic_ge_log (D : ℕ) (hD : 1 ≤ D) :
    Real.log (D : ℝ) ≤ ∑ n ∈ Finset.Icc 1 D, (n : ℝ)⁻¹ := by
  have h1 : Real.log ((D + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 D, (n : ℝ)⁻¹ := by
    have htel := sum_Ioc_sub_prev (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ)) (show 0 ≤ D by omega)
    have hI : Finset.Ioc 0 D = Finset.Icc 1 D := by ext n; simp; omega
    rw [hI] at htel
    simp only [zero_add, Nat.cast_one, Real.log_one, sub_zero] at htel
    rw [← htel]
    apply Finset.sum_le_sum
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsub : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn1
    rw [hsub, ← Real.log_div (by positivity) hn_pos.ne']
    have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + (n : ℝ)⁻¹ := by
      push_cast; field_simp [hn_pos.ne']
    rw [hdiv]
    exact Real.log_le_sub_one_of_pos (by positivity) |>.trans_eq (by ring)
  exact (Real.log_le_log (by exact_mod_cast hD) (by exact_mod_cast Nat.le_succ D)).trans h1

noncomputable def selbergK (D : ℕ) : Finset ℕ := (Finset.Icc 1 D).filter Squarefree

noncomputable def selbergG (D : ℕ) : ℝ := ∑ l ∈ selbergK D, ((l.totient : ℝ))⁻¹

noncomputable def selbergZ (D : ℕ) (l : ℕ) : ℝ :=
  if l ∈ selbergK D then (ArithmeticFunction.moebius l : ℝ) / (selbergG D * (l.totient : ℝ)) else 0

noncomputable def selbergLam (D : ℕ) (k : ℕ) : ℝ :=
  (k : ℝ) * ∑ r ∈ (Finset.Icc 1 D).filter (fun r => k * r ∈ selbergK D),
    (ArithmeticFunction.moebius r : ℝ) * selbergZ D (k * r)

lemma one_mem_selbergK {D : ℕ} (hD : 1 ≤ D) : 1 ∈ selbergK D :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hD⟩, squarefree_one⟩

lemma selbergG_pos {D : ℕ} (hD : 1 ≤ D) : 0 < selbergG D := by
  have h1 : (1 : ℝ) ≤ selbergG D := by
    unfold selbergG
    have hmem := one_mem_selbergK hD
    have := Finset.single_le_sum (f := fun l : ℕ => ((l.totient : ℝ))⁻¹)
      (fun _ _ => by positivity) hmem
    simpa using this
  linarith

lemma coprime_of_squarefree_mul {k r : ℕ} (hsq : Squarefree (k * r)) : k.Coprime r := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact hp.not_isUnit (hsq p (mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _))
    (hpd.trans (Nat.gcd_dvd_right _ _))))

lemma gcd_mul_eq_of_dvd_of_coprime {s r k : ℕ} (hs : s ∣ k) (hcop : k.Coprime r) :
    (s * r).gcd k = s := by
  apply Nat.dvd_antisymm
  · have hcr : ((s * r).gcd k).Coprime r :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right (s * r) k) hcop
    exact hcr.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (s * r) k)
  · exact Nat.dvd_gcd (dvd_mul_right s r) hs

lemma selbergLam_one {D : ℕ} (hD : 1 ≤ D) : selbergLam D 1 = 1 := by
  have hG_pos := selbergG_pos hD
  unfold selbergLam
  rw [Nat.cast_one, one_mul]
  have hfilt : (Finset.Icc 1 D).filter (fun r => 1 * r ∈ selbergK D) = selbergK D := by
    ext r; simp only [one_mul, mem_filter, selbergK]; tauto
  rw [hfilt]
  have hterm : ∑ r ∈ selbergK D, (ArithmeticFunction.moebius r : ℝ) * selbergZ D (1 * r) =
      ∑ r ∈ selbergK D, ((r.totient : ℝ))⁻¹ / selbergG D := by
    apply Finset.sum_congr rfl
    intro r hr
    simp only [one_mul, selbergZ, hr, ite_true]
    have hsq : Squarefree r := (mem_filter.mp hr).2
    have hmu_sq : (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius r : ℝ) = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hphi_ne : (r.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hr).1).1).ne'
    field_simp [hG_pos.ne', hphi_ne]
    linarith
  rw [hterm, ← Finset.sum_div]
  exact div_self hG_pos.ne'

lemma selbergLam_abs_le_one {D : ℕ} (hD : 1 ≤ D) {k : ℕ} (hk : k ∈ selbergK D) :
    |selbergLam D k| ≤ 1 := by
  have hG_pos := selbergG_pos hD
  have hk_sq : Squarefree k := (mem_filter.mp hk).2
  have hk_pos : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
  have hk_phi_pos : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk_pos
  let Rk := (Finset.Icc 1 D).filter (fun r => k * r ∈ selbergK D)
  have hlam_eq : selbergLam D k = (ArithmeticFunction.moebius k : ℝ) *
      ((k : ℝ) / (selbergG D * (k.totient : ℝ))) * ∑ r ∈ Rk, ((r.totient : ℝ))⁻¹ := by
    unfold selbergLam
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hkr_mem : k * r ∈ selbergK D := (mem_filter.mp hr).2
    have hkr_sq : Squarefree (k * r) := (mem_filter.mp hkr_mem).2
    have hcop : k.Coprime r := coprime_of_squarefree_mul hkr_sq
    have hphi_mul : ((k * r).totient : ℝ) = (k.totient : ℝ) * (r.totient : ℝ) := by
      exact_mod_cast Nat.totient_mul hcop
    have hmu := moebius_mul_of_squarefree_mul hkr_sq
    simp only [selbergZ, hkr_mem, ite_true, hphi_mul]
    have hr_pos : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hr_phi_ne : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
    calc
      (k : ℝ) * ((ArithmeticFunction.moebius r : ℝ) *
          ((ArithmeticFunction.moebius (k * r) : ℝ) / (selbergG D * ((k.totient : ℝ) * (r.totient : ℝ))))) =
        ((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius (k * r) : ℝ)) *
          ((k : ℝ) / (selbergG D * (k.totient : ℝ))) * ((r.totient : ℝ))⁻¹ := by
        field_simp [hG_pos.ne', hk_phi_pos.ne', hr_phi_ne]
      _ = (ArithmeticFunction.moebius k : ℝ) * ((k : ℝ) / (selbergG D * (k.totient : ℝ))) *
          ((r.totient : ℝ))⁻¹ := by rw [hmu]
  rw [hlam_eq, abs_mul, abs_mul]
  have hmu_abs : |(ArithmeticFunction.moebius k : ℝ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hk_sq]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [hmu_abs, one_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
  have hprod_le_G : ((k : ℝ) / (k.totient : ℝ)) * ∑ r ∈ Rk, ((r.totient : ℝ))⁻¹ ≤ selbergG D := by
    rw [← sum_inv_totient_divisors_of_squarefree hk_sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    let P := k.divisors ×ˢ Rk
    let prodMap : ℕ × ℕ → ℕ := fun sr => sr.1 * sr.2
    have hmaps : ∀ sr ∈ P, prodMap sr ∈ selbergK D := by
      rintro ⟨s, r⟩ hsr
      obtain ⟨hs, hr⟩ := mem_product.mp hsr
      have hsd : s ∣ k := Nat.dvd_of_mem_divisors hs
      have hkr_mem : k * r ∈ selbergK D := (mem_filter.mp hr).2
      have hkr_sq : Squarefree (k * r) := (mem_filter.mp hkr_mem).2
      have hkr_le : k * r ≤ D := (mem_Icc.mp (mem_filter.mp hkr_mem).1).2
      have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hsd hk_pos
      have hr_pos : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs_pos hr_pos,
        (Nat.mul_le_mul_right r (Nat.le_of_dvd hk_pos hsd)).trans hkr_le⟩,
        hkr_sq.squarefree_of_dvd (mul_dvd_mul_right hsd r)⟩
    have hinj : Set.InjOn prodMap P := by
      rintro ⟨s1, r1⟩ h1 ⟨s2, r2⟩ h2 heq
      obtain ⟨hs1, hr1⟩ := mem_product.mp h1
      obtain ⟨hs2, hr2⟩ := mem_product.mp h2
      dsimp at hs1 hr1 hs2 hr2
      have hcop1 : k.Coprime r1 := coprime_of_squarefree_mul (mem_filter.mp (mem_filter.mp hr1).2).2
      have hcop2 : k.Coprime r2 := coprime_of_squarefree_mul (mem_filter.mp (mem_filter.mp hr2).2).2
      have hs1_eq := gcd_mul_eq_of_dvd_of_coprime (Nat.dvd_of_mem_divisors hs1) hcop1
      have hs2_eq := gcd_mul_eq_of_dvd_of_coprime (Nat.dvd_of_mem_divisors hs2) hcop2
      dsimp [prodMap] at heq
      have hs_eq : s1 = s2 := by rw [← hs1_eq, heq, hs2_eq]
      subst hs_eq
      have hs_pos : 0 < s1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hs1) hk_pos
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hs_pos heq)
    have hterm : ∀ sr ∈ P, ((sr.1.totient : ℝ))⁻¹ * ((sr.2.totient : ℝ))⁻¹ =
        (((prodMap sr).totient : ℝ))⁻¹ := by
      rintro ⟨s, r⟩ hsr
      obtain ⟨hs, hr⟩ := mem_product.mp hsr
      have hcop_kr : k.Coprime r := coprime_of_squarefree_mul (mem_filter.mp (mem_filter.mp hr).2).2
      have hcop_sr : s.Coprime r := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hs) hcop_kr
      dsimp [prodMap]
      rw [Nat.totient_mul hcop_sr, Nat.cast_mul, mul_inv]
    calc
      ∑ sr ∈ P, ((sr.1.totient : ℝ))⁻¹ * ((sr.2.totient : ℝ))⁻¹
          = ∑ sr ∈ P, (((prodMap sr).totient : ℝ))⁻¹ := Finset.sum_congr rfl hterm
      _ = ∑ n ∈ P.image prodMap, ((n.totient : ℝ))⁻¹ :=
        (Finset.sum_image (f := fun n : ℕ => ((n.totient : ℝ))⁻¹) hinj).symm
      _ ≤ ∑ n ∈ selbergK D, ((n.totient : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => by positivity)
  calc
    (k : ℝ) / (selbergG D * (k.totient : ℝ)) * ∑ r ∈ Rk, ((r.totient : ℝ))⁻¹
        = (((k : ℝ) / (k.totient : ℝ)) * ∑ r ∈ Rk, ((r.totient : ℝ))⁻¹) / selbergG D := by ring
    _ ≤ selbergG D / selbergG D := div_le_div_of_nonneg_right hprod_le_G hG_pos.le
    _ = 1 := div_self hG_pos.ne'

lemma selbergLam_diag {D : ℕ} {l : ℕ} (hl : l ∈ selbergK D) :
    ∑ k ∈ (selbergK D).filter (fun k => l ∣ k), selbergLam D k / (k : ℝ) = selbergZ D l := by
  have hl_pos : 0 < l := (mem_Icc.mp (mem_filter.mp hl).1).1
  have hstep1 : ∑ k ∈ (selbergK D).filter (fun k => l ∣ k), selbergLam D k / (k : ℝ) =
      ∑ k ∈ (selbergK D).filter (fun k => l ∣ k),
        ∑ r ∈ (Finset.Icc 1 D).filter (fun r => k * r ∈ selbergK D),
          (ArithmeticFunction.moebius r : ℝ) * selbergZ D (k * r) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1).1
    unfold selbergLam
    rw [mul_div_cancel_left₀ _ hk_pos.ne']
  rw [hstep1]
  have hreidx : ∑ k ∈ (selbergK D).filter (fun k => l ∣ k),
        ∑ r ∈ (Finset.Icc 1 D).filter (fun r => k * r ∈ selbergK D),
          (ArithmeticFunction.moebius r : ℝ) * selbergZ D (k * r) =
      ∑ n ∈ (selbergK D).filter (fun n => l ∣ n),
        selbergZ D n * ∑ r ∈ (n / l).divisors, (ArithmeticFunction.moebius r : ℝ) := by
    rw [Finset.sum_sigma']
    have hcomm : ∑ x ∈ ((selbergK D).filter (fun n => l ∣ n)).sigma (fun n => (n / l).divisors),
          selbergZ D x.1 * (ArithmeticFunction.moebius x.2 : ℝ) =
        ∑ n ∈ (selbergK D).filter (fun n => l ∣ n),
          selbergZ D n * ∑ r ∈ (n / l).divisors, (ArithmeticFunction.moebius r : ℝ) := by
      symm
      simp_rw [Finset.mul_sum]
      exact Finset.sum_sigma' _ _ _
    rw [← hcomm]
    apply Finset.sum_nbij (fun kr => ⟨kr.1 * kr.2, kr.2⟩)
    · rintro ⟨k, r⟩ hkr
      simp only [mem_sigma, mem_filter] at hkr ⊢
      obtain ⟨⟨hkK, hlk⟩, ⟨hrI, hkrK⟩⟩ := hkr
      refine ⟨⟨hkrK, dvd_mul_of_dvd_left hlk r⟩, ?_⟩
      rw [Nat.mem_divisors]
      refine ⟨⟨k / l, ?_⟩, ?_⟩
      · have hkl := Nat.mul_div_cancel' hlk
        have h1 : l * (r * (k / l)) = k * r := by rw [← mul_assoc, mul_comm l r, mul_assoc, hkl, mul_comm]
        exact Nat.eq_of_mul_eq_mul_left hl_pos (by rw [Nat.mul_div_cancel' (dvd_mul_of_dvd_left hlk r), h1])
      · exact (Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hkrK).1).1 (dvd_mul_of_dvd_left hlk r)) hl_pos).ne'
    · rintro ⟨k1, r1⟩ h1 ⟨k2, r2⟩ h2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hmul, rfl⟩ := heq
      simp only [Finset.mem_coe, mem_sigma, mem_filter] at h1
      have hr1_pos : 0 < r1 := (mem_Icc.mp h1.2.1).1
      exact Sigma.ext (Nat.eq_of_mul_eq_mul_right hr1_pos hmul) HEq.rfl
    · rintro ⟨n, r⟩ hnr
      simp only [Finset.mem_coe, mem_sigma, mem_filter, Nat.mem_divisors] at hnr
      obtain ⟨⟨hnK, hln⟩, ⟨hr_dvd, hnl_ne⟩⟩ := hnr
      have hn_pos : 0 < n := (mem_Icc.mp (mem_filter.mp hnK).1).1
      have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (Nat.pos_of_ne_zero hnl_ne)
      have hr_dvd_n : r ∣ n := hr_dvd.trans (Nat.div_dvd_of_dvd hln)
      refine ⟨⟨n / r, r⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_sigma, mem_filter]
        have hnr_eq : n / r * r = n := Nat.div_mul_cancel hr_dvd_n
        have hlnr : l ∣ n / r := by
          obtain ⟨t, ht⟩ := hr_dvd
          refine ⟨t, ?_⟩
          apply Nat.eq_of_mul_eq_mul_right hr_pos
          rw [hnr_eq, mul_assoc, mul_comm t r, ← ht, Nat.mul_div_cancel' hln]
        refine ⟨⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hr_dvd_n) hr_pos,
          (Nat.div_le_self n r).trans (mem_Icc.mp (mem_filter.mp hnK).1).2⟩,
          (mem_filter.mp hnK).2.squarefree_of_dvd (Nat.div_dvd_of_dvd hr_dvd_n)⟩, hlnr⟩,
          ⟨mem_Icc.mpr ⟨hr_pos, (Nat.le_of_dvd hn_pos hr_dvd_n).trans (mem_Icc.mp (mem_filter.mp hnK).1).2⟩,
           by rwa [hnr_eq]⟩⟩
      · exact Sigma.ext (Nat.div_mul_cancel hr_dvd_n) HEq.rfl
    · rintro ⟨k, r⟩ _; ring
  rw [hreidx]
  have hmob : ∀ n ∈ (selbergK D).filter (fun n => l ∣ n),
      selbergZ D n * ∑ r ∈ (n / l).divisors, (ArithmeticFunction.moebius r : ℝ) =
      if n = l then selbergZ D l else 0 := by
    intro n hn
    have hln : l ∣ n := (mem_filter.mp hn).2
    have hn_pos : 0 < n := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
    have hnl_pos : 0 < n / l := Nat.div_pos (Nat.le_of_dvd hn_pos hln) hl_pos
    have hsum_mu : (∑ r ∈ (n / l).divisors, (ArithmeticFunction.moebius r : ℝ)) =
        if n / l = 1 then 1 else 0 := by
      have h1 : (∑ r ∈ (n / l).divisors, ArithmeticFunction.moebius r) =
          (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (n / l) := by
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
          (f := fun r s => ArithmeticFunction.moebius r * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) s)]
        apply Finset.sum_congr rfl
        intro r hr
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hr) hnl_pos
        have hq_pos : 0 < (n / l) / r := Nat.div_pos (Nat.le_of_dvd hnl_pos (Nat.dvd_of_mem_divisors hr)) hr_pos
        simp [ArithmeticFunction.zeta_apply, hq_pos.ne']
      rw [ArithmeticFunction.moebius_mul_coe_zeta] at h1
      have h2 : (∑ r ∈ (n / l).divisors, (ArithmeticFunction.moebius r : ℝ)) =
          ((∑ r ∈ (n / l).divisors, ArithmeticFunction.moebius r : ℤ) : ℝ) := by push_cast; rfl
      rw [h2, h1]
      by_cases hq1 : n / l = 1
      · simp [hq1]
      · simp [hq1]
    rw [hsum_mu]
    have hiff : n / l = 1 ↔ n = l := by
      constructor
      · intro h1; have := Nat.mul_div_cancel' hln; rw [h1, mul_one] at this; exact this.symm
      · intro h1; rw [h1, Nat.div_self hl_pos]
    by_cases heq : n = l
    · subst heq; simp [Nat.div_self hl_pos]
    · simp [heq, mt hiff.mp heq]
  rw [Finset.sum_congr rfl hmob, Finset.sum_ite_eq']
  simp [mem_filter.mpr ⟨hl, dvd_refl l⟩]

lemma selbergLam_quad {D : ℕ} (hD : 1 ≤ D) :
    ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D, selbergLam D k1 * selbergLam D k2 / (Nat.lcm k1 k2 : ℝ) =
      (selbergG D)⁻¹ := by
  have hG_pos := selbergG_pos hD
  have hstep1 : ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D,
        selbergLam D k1 * selbergLam D k2 / (Nat.lcm k1 k2 : ℝ) =
      ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D,
        ∑ l ∈ (selbergK D).filter (fun l => l ∣ k1 ∧ l ∣ k2),
          (l.totient : ℝ) * (selbergLam D k1 / (k1 : ℝ)) * (selbergLam D k2 / (k2 : ℝ)) := by
    apply Finset.sum_congr rfl; intro k1 hk1
    apply Finset.sum_congr rfl; intro k2 hk2
    have hk1_pos : 0 < k1 := (mem_Icc.mp (mem_filter.mp hk1).1).1
    have hk2_pos : 0 < k2 := (mem_Icc.mp (mem_filter.mp hk2).1).1
    have hgcd_eq : (selbergK D).filter (fun l => l ∣ k1 ∧ l ∣ k2) = (Nat.gcd k1 k2).divisors := by
      ext l
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, selbergK]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left k2 hk1_pos).ne'⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos h1 hk1_pos
        exact ⟨⟨mem_Icc.mpr ⟨hl_pos, (Nat.le_of_dvd hk1_pos h1).trans
          (mem_Icc.mp (mem_filter.mp hk1).1).2⟩, (mem_filter.mp hk1).2.squarefree_of_dvd h1⟩, h1, h2⟩
    rw [hgcd_eq, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    have hgl : (Nat.gcd k1 k2 : ℝ) * (Nat.lcm k1 k2 : ℝ) = (k1 : ℝ) * (k2 : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm k1 k2
    have hlcm_ne : (Nat.lcm k1 k2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hk1_pos hk2_pos).ne'
    have hk1_ne : (k1 : ℝ) ≠ 0 := by exact_mod_cast hk1_pos.ne'
    have hk2_ne : (k2 : ℝ) ≠ 0 := by exact_mod_cast hk2_pos.ne'
    have hgcd_eq_div : (Nat.gcd k1 k2 : ℝ) = (k1 : ℝ) * (k2 : ℝ) / (Nat.lcm k1 k2 : ℝ) := by
      rw [eq_div_iff hlcm_ne]; exact hgl
    rw [hgcd_eq_div]
    field_simp [hlcm_ne, hk1_ne, hk2_ne]
  rw [hstep1]
  have hswap : ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D,
        ∑ l ∈ (selbergK D).filter (fun l => l ∣ k1 ∧ l ∣ k2),
          (l.totient : ℝ) * (selbergLam D k1 / (k1 : ℝ)) * (selbergLam D k2 / (k2 : ℝ)) =
      ∑ l ∈ selbergK D, (l.totient : ℝ) *
        (∑ k1 ∈ (selbergK D).filter (fun k => l ∣ k), selbergLam D k1 / (k1 : ℝ)) *
        (∑ k2 ∈ (selbergK D).filter (fun k => l ∣ k), selbergLam D k2 / (k2 : ℝ)) := by
    have h1 : ∀ k1 k2, ∑ l ∈ (selbergK D).filter (fun l => l ∣ k1 ∧ l ∣ k2),
          (l.totient : ℝ) * (selbergLam D k1 / (k1 : ℝ)) * (selbergLam D k2 / (k2 : ℝ)) =
        ∑ l ∈ selbergK D, if l ∣ k1 ∧ l ∣ k2 then
          (l.totient : ℝ) * (selbergLam D k1 / (k1 : ℝ)) * (selbergLam D k2 / (k2 : ℝ)) else 0 := fun k1 k2 =>
      Finset.sum_filter _ _
    simp_rw [h1]
    have hswap1 : ∀ k1 ∈ selbergK D,
        ∑ k2 ∈ selbergK D, ∑ l ∈ selbergK D,
          (if l ∣ k1 ∧ l ∣ k2 then (l.totient : ℝ) * (selbergLam D k1 / (k1 : ℝ)) * (selbergLam D k2 / (k2 : ℝ)) else 0) =
        ∑ l ∈ selbergK D, ∑ k2 ∈ selbergK D,
          (if l ∣ k1 ∧ l ∣ k2 then (l.totient : ℝ) * (selbergLam D k1 / (k1 : ℝ)) * (selbergLam D k2 / (k2 : ℝ)) else 0) :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    have hstepA : ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D,
          (if l ∣ k1 ∧ l ∣ k2 then (l.totient : ℝ) * (selbergLam D k1 / (k1 : ℝ)) * (selbergLam D k2 / (k2 : ℝ)) else 0) =
        ∑ k1 ∈ (selbergK D).filter (fun k => l ∣ k), ∑ k2 ∈ (selbergK D).filter (fun k => l ∣ k),
          (l.totient : ℝ) * (selbergLam D k1 / (k1 : ℝ)) * (selbergLam D k2 / (k2 : ℝ)) := by
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k1 _
      by_cases h1 : l ∣ k1
      · simp [h1, Finset.sum_filter]
      · simp [h1]
    rw [hstepA]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap]
  have hterm : ∑ l ∈ selbergK D, (l.totient : ℝ) *
        (∑ k1 ∈ (selbergK D).filter (fun k => l ∣ k), selbergLam D k1 / (k1 : ℝ)) *
        (∑ k2 ∈ (selbergK D).filter (fun k => l ∣ k), selbergLam D k2 / (k2 : ℝ)) =
      ∑ l ∈ selbergK D, ((l.totient : ℝ))⁻¹ / (selbergG D) ^ 2 := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [selbergLam_diag hl]
    simp only [selbergZ, hl, ite_true]
    have hsq : Squarefree l := (mem_filter.mp hl).2
    have hmu_sq : (ArithmeticFunction.moebius l : ℝ) * (ArithmeticFunction.moebius l : ℝ) = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hphi_ne : (l.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hl).1).1).ne'
    calc
      (l.totient : ℝ) * ((ArithmeticFunction.moebius l : ℝ) / (selbergG D * (l.totient : ℝ))) *
          ((ArithmeticFunction.moebius l : ℝ) / (selbergG D * (l.totient : ℝ))) =
        ((ArithmeticFunction.moebius l : ℝ) * (ArithmeticFunction.moebius l : ℝ)) *
          (((l.totient : ℝ))⁻¹ / (selbergG D) ^ 2) := by
        field_simp [hG_pos.ne', hphi_ne]
      _ = ((l.totient : ℝ))⁻¹ / (selbergG D) ^ 2 := by rw [hmu_sq, one_mul]
  rw [hterm, ← Finset.sum_div]
  change selbergG D / (selbergG D) ^ 2 = (selbergG D)⁻¹
  field_simp [hG_pos.ne']

lemma selberg_level_arith {m : ℕ} (hm : 100 ≤ m) :
    let D := ⌊(m : ℝ) ^ (3 / 4 : ℝ)⌋₊
    (m : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) ∧ 1 ≤ D ∧ (D : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) ∧
    D < m ∧ Real.log (m : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
  intro D
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm100 : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hD_ge_sqrt : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) := by
    have hm14 : (3 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (81 : ℝ) ≤ (m : ℝ) := by linarith
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h3 : (81 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
        rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hm12 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hmul : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hlt := Nat.lt_floor_add_one ((m : ℝ) ^ (3 / 4 : ℝ))
    have hge2 : 2 * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by nlinarith
    linarith
  have hD_pos : 1 ≤ D := by
    have : (1 : ℝ) ≤ (D : ℝ) := (Real.one_le_rpow (by linarith) (by norm_num)).trans hD_ge_sqrt
    exact_mod_cast this
  have hD_le_rpow : (D : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hm_pos.le _)
  have hD_lt_m : D < m := by
    have h1 : (m : ℝ) ^ (3 / 4 : ℝ) < (m : ℝ) := by
      nth_rw 2 [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    exact_mod_cast hD_le_rpow.trans_lt h1
  have hlog_le : Real.log (m : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : Real.log ((m : ℝ) ^ (1 / 2 : ℝ)) ≤ (m : ℝ) ^ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos _)
    rw [Real.log_rpow hm_pos] at h1
    linarith
  exact ⟨hD_ge_sqrt, hD_pos, hD_le_rpow, hD_lt_m, hlog_le⟩

lemma selberg_sieve_upper {m Y d : ℕ} (a : ℕ → ℕ)
    (hm : 100 ≤ m) (hd : Squarefree d)
    (hd_ge : ∀ p ∈ d.primeFactors, m ≤ p) (hJ : (m : ℝ) ^ 2 ≤ (Y : ℝ) / (d : ℝ)) :
    (((Finset.Icc 1 Y).filter fun n =>
      (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧
      ∀ p ∈ (Finset.range m).filter Nat.Prime, ¬ (n ≡ a p [MOD p])).card : ℝ) ≤
    4 * ((Y : ℝ) / (d : ℝ)) / Real.log (m : ℝ) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm100 : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  let D := ⌊(m : ℝ) ^ (3 / 4 : ℝ)⌋₊
  obtain ⟨hD_ge_sqrt, hD_pos, hD_le_rpow, hD_lt_m, hlog_le⟩ := selberg_level_arith hm
  have hG_ge_logD : Real.log (D : ℝ) ≤ selbergG D :=
    (harmonic_ge_log D hD_pos).trans (selberg_G_ge_harmonic D hD_pos)
  have hlogD_ge : (1 / 2 : ℝ) * Real.log (m : ℝ) ≤ Real.log (D : ℝ) := by
    calc
      (1 / 2 : ℝ) * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ (1 / 2 : ℝ)) := (Real.log_rpow hm_pos _).symm
      _ ≤ Real.log (D : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hm_pos _) hD_ge_sqrt
  have hG_pos : 0 < selbergG D := selbergG_pos hD_pos
  let Aset := (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ d.primeFactors, n ≡ a p [MOD p])
  let Sset := (Finset.Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧
    ∀ p ∈ (Finset.range m).filter Nat.Prime, ¬ (n ≡ a p [MOD p])
  let hit : ℕ → ℕ → Prop := fun n k => ∀ p ∈ k.primeFactors, n ≡ a p [MOD p]
  have hS_sub_A : Sset ⊆ Aset := fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
  have hS_weight : ∀ n ∈ Sset, (∑ k ∈ (selbergK D).filter (fun k => hit n k), selbergLam D k) ^ 2 = 1 := by
    intro n hn
    have hfilt1 : (selbergK D).filter (fun k => hit n k) = {1} := by
      ext k
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hkK, hhit⟩
        by_contra hk1
        have hk_pos : 0 < k := (mem_Icc.mp (mem_filter.mp hkK).1).1
        have hk_le : k ≤ D := (mem_Icc.mp (mem_filter.mp hkK).1).2
        obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hk1
        have hp_pf : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, hk_pos.ne'⟩
        have hp_lt : p < m := (Nat.le_of_dvd hk_pos hp_dvd).trans_lt (hk_le.trans_lt hD_lt_m)
        exact (mem_filter.mp hn).2.2 p (mem_filter.mpr ⟨mem_range.mpr hp_lt, hp_pr⟩) (hhit p hp_pf)
      · rintro rfl
        refine ⟨one_mem_selbergK hD_pos, fun p hp => ?_⟩
        simp at hp
    rw [hfilt1, Finset.sum_singleton, selbergLam_one hD_pos, one_pow]
  have hcard_le : (Sset.card : ℝ) ≤
      ∑ n ∈ Aset, (∑ k ∈ (selbergK D).filter (fun k => hit n k), selbergLam D k) ^ 2 := by
    calc
      (Sset.card : ℝ) = ∑ _n ∈ Sset, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ n ∈ Sset, (∑ k ∈ (selbergK D).filter (fun k => hit n k), selbergLam D k) ^ 2 :=
        Finset.sum_congr rfl (fun n hn => (hS_weight n hn).symm)
      _ ≤ ∑ n ∈ Aset, (∑ k ∈ (selbergK D).filter (fun k => hit n k), selbergLam D k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub_A (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ n ∈ Aset, (∑ k ∈ (selbergK D).filter (fun k => hit n k), selbergLam D k) ^ 2 =
      ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D, selbergLam D k1 * selbergLam D k2 *
        ((Aset.filter (fun n => hit n (Nat.lcm k1 k2))).card : ℝ) := by
    have hsq_eq : ∀ n ∈ Aset, (∑ k ∈ (selbergK D).filter (fun k => hit n k), selbergLam D k) ^ 2 =
        ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D,
          if hit n (Nat.lcm k1 k2) then selbergLam D k1 * selbergLam D k2 else 0 := by
      intro n _
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k1 hk1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k2 hk2
      have hk1_pos : 0 < k1 := (mem_Icc.mp (mem_filter.mp hk1).1).1
      have hk2_pos : 0 < k2 := (mem_Icc.mp (mem_filter.mp hk2).1).1
      have hlcm_hit : hit n (Nat.lcm k1 k2) ↔ hit n k1 ∧ hit n k2 := by
        dsimp [hit]
        constructor
        · intro h
          refine ⟨fun p hp => h p ?_, fun p hp => h p ?_⟩
          · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_lcm_left k1 k2),
              (Nat.lcm_pos hk1_pos hk2_pos).ne'⟩
          · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_lcm_right k1 k2),
              (Nat.lcm_pos hk1_pos hk2_pos).ne'⟩
        · rintro ⟨h1, h2⟩ p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hdvd := Nat.dvd_of_mem_primeFactors hp
          rcases hpr.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd_mul k1 k2)) with hd1 | hd2
          · exact h1 p (Nat.mem_primeFactors.mpr ⟨hpr, hd1, hk1_pos.ne'⟩)
          · exact h2 p (Nat.mem_primeFactors.mpr ⟨hpr, hd2, hk2_pos.ne'⟩)
      by_cases h1 : hit n k1 <;> by_cases h2 : hit n k2 <;> simp [h1, h2, hlcm_hit]
    rw [Finset.sum_congr rfl hsq_eq, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k2 _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcount_err : ∀ k1 ∈ selbergK D, ∀ k2 ∈ selbergK D,
      |((Aset.filter (fun n => hit n (Nat.lcm k1 k2))).card : ℝ) -
        (Y : ℝ) / ((d : ℝ) * (Nat.lcm k1 k2 : ℝ))| ≤ 1 := by
    intro k1 hk1 k2 hk2
    have hk1_sq : Squarefree k1 := (mem_filter.mp hk1).2
    have hk2_sq : Squarefree k2 := (mem_filter.mp hk2).2
    have hk1_pos : 0 < k1 := (mem_Icc.mp (mem_filter.mp hk1).1).1
    have hk2_pos : 0 < k2 := (mem_Icc.mp (mem_filter.mp hk2).1).1
    have hlcm_pos : 0 < Nat.lcm k1 k2 := Nat.lcm_pos hk1_pos hk2_pos
    have hlcm_sq : Squarefree (Nat.lcm k1 k2) := by
      intro x hx
      by_contra hnu
      obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (fun h => hnu (isUnit_iff_eq_one.mpr h))
      have hpp : p ^ 2 ∣ Nat.lcm k1 k2 := by
        rw [pow_two]; exact (mul_dvd_mul hpx hpx).trans hx
      have hord : 2 ≤ (Nat.lcm k1 k2).factorization p :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp hlcm_pos.ne').mp hpp
      rw [Nat.factorization_lcm hk1_pos.ne' hk2_pos.ne', Finsupp.sup_apply] at hord
      rcases le_max_iff.mp hord with h1 | h2
      · have : p * p ∣ k1 := by
          rw [← pow_two]; exact (Nat.Prime.pow_dvd_iff_le_factorization hp hk1_pos.ne').mpr h1
        exact hp.not_isUnit (hk1_sq p this)
      · have : p * p ∣ k2 := by
          rw [← pow_two]; exact (Nat.Prime.pow_dvd_iff_le_factorization hp hk2_pos.ne').mpr h2
        exact hp.not_isUnit (hk2_sq p this)
    have hcop_dl : d.Coprime (Nat.lcm k1 k2) := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp_d : p ∣ d := hpd.trans (Nat.gcd_dvd_left _ _)
      have hp_l : p ∣ Nat.lcm k1 k2 := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpm : m ≤ p := hd_ge p (Nat.mem_primeFactors.mpr ⟨hp, hp_d, hd_pos.ne'⟩)
      rcases hp.dvd_mul.mp (hp_l.trans (Nat.lcm_dvd_mul k1 k2)) with hp1 | hp2
      · have := (Nat.le_of_dvd hk1_pos hp1).trans (mem_Icc.mp (mem_filter.mp hk1).1).2; omega
      · have := (Nat.le_of_dvd hk2_pos hp2).trans (mem_Icc.mp (mem_filter.mp hk2).1).2; omega
    have hsq_dl : Squarefree (d * Nat.lcm k1 k2) :=
      (Nat.squarefree_mul hcop_dl).mpr ⟨hd, hlcm_sq⟩
    obtain ⟨r_dl, hr_dl⟩ := crt_squarefree hsq_dl a
    have hfilt_eq : Aset.filter (fun n => hit n (Nat.lcm k1 k2)) =
        (Finset.Icc 1 Y).filter (fun n => n ≡ r_dl [MOD d * Nat.lcm k1 k2]) := by
      ext n
      simp only [Aset, hit, mem_filter]
      rw [← hr_dl n, Nat.primeFactors_mul hd_pos.ne' hlcm_pos.ne']
      simp only [Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun p hp => hp.elim (h2 p) (h3 p)⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun p hp => h2 p (Or.inl hp)⟩, fun p hp => h2 p (Or.inr hp)⟩
    rw [hfilt_eq]
    simpa [Nat.cast_mul] using card_Icc_modEq_error Y (d * Nat.lcm k1 k2) r_dl (Nat.mul_pos hd_pos hlcm_pos)
  have hmain_bound : (Sset.card : ℝ) ≤ ((Y : ℝ) / (d : ℝ)) / selbergG D + (D : ℝ) ^ 2 := by
    have h1 : ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D, selbergLam D k1 * selbergLam D k2 *
          ((Aset.filter (fun n => hit n (Nat.lcm k1 k2))).card : ℝ) ≤
        ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D,
          (selbergLam D k1 * selbergLam D k2 * ((Y : ℝ) / ((d : ℝ) * (Nat.lcm k1 k2 : ℝ))) +
            |selbergLam D k1 * selbergLam D k2|) := by
      apply Finset.sum_le_sum; intro k1 hk1
      apply Finset.sum_le_sum; intro k2 hk2
      have herr := hcount_err k1 hk1 k2 hk2
      have hle : selbergLam D k1 * selbergLam D k2 *
            (((Aset.filter (fun n => hit n (Nat.lcm k1 k2))).card : ℝ) -
              (Y : ℝ) / ((d : ℝ) * (Nat.lcm k1 k2 : ℝ))) ≤
          |selbergLam D k1 * selbergLam D k2| := by
        calc
          _ ≤ |selbergLam D k1 * selbergLam D k2 *
                (((Aset.filter (fun n => hit n (Nat.lcm k1 k2))).card : ℝ) -
                  (Y : ℝ) / ((d : ℝ) * (Nat.lcm k1 k2 : ℝ)))| := le_abs_self _
          _ = |selbergLam D k1 * selbergLam D k2| *
                |(((Aset.filter (fun n => hit n (Nat.lcm k1 k2))).card : ℝ) -
                  (Y : ℝ) / ((d : ℝ) * (Nat.lcm k1 k2 : ℝ)))| := abs_mul _ _
          _ ≤ |selbergLam D k1 * selbergLam D k2| * 1 := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
          _ = |selbergLam D k1 * selbergLam D k2| := mul_one _
      linarith
    have hsplit : ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D,
          (selbergLam D k1 * selbergLam D k2 * ((Y : ℝ) / ((d : ℝ) * (Nat.lcm k1 k2 : ℝ))) +
            |selbergLam D k1 * selbergLam D k2|) =
        ((Y : ℝ) / (d : ℝ)) * (∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D,
          selbergLam D k1 * selbergLam D k2 / (Nat.lcm k1 k2 : ℝ)) +
        ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D, |selbergLam D k1 * selbergLam D k2| := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k2 _
      ring
    have hrem_le : ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D, |selbergLam D k1 * selbergLam D k2| ≤ (D : ℝ) ^ 2 := by
      have hKcard : ((selbergK D).card : ℝ) ≤ (D : ℝ) := by
        have hsub : selbergK D ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        have : (selbergK D).card ≤ D := by omega
        exact_mod_cast this
      calc
        ∑ k1 ∈ selbergK D, ∑ k2 ∈ selbergK D, |selbergLam D k1 * selbergLam D k2|
            ≤ ∑ _k1 ∈ selbergK D, ∑ _k2 ∈ selbergK D, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro k1 hk1
          apply Finset.sum_le_sum; intro k2 hk2
          rw [abs_mul]
          have h1 := selbergLam_abs_le_one hD_pos hk1
          have h2 := selbergLam_abs_le_one hD_pos hk2
          nlinarith [abs_nonneg (selbergLam D k1), abs_nonneg (selbergLam D k2)]
        _ = ((selbergK D).card : ℝ) * ((selbergK D).card : ℝ) := by simp
        _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul hKcard hKcard (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (D : ℝ) ^ 2 := (sq _).symm
    have hcomb := hcard_le.trans (hexpand.symm ▸ h1)
    rw [hsplit, selbergLam_quad hD_pos] at hcomb
    rw [div_eq_mul_inv ((Y : ℝ) / (d : ℝ)) (selbergG D)]
    linarith
  have hterm1 : ((Y : ℝ) / (d : ℝ)) / selbergG D ≤ 2 * ((Y : ℝ) / (d : ℝ)) / Real.log (m : ℝ) := by
    have hG2 : (1 / 2 : ℝ) * Real.log (m : ℝ) ≤ selbergG D := hlogD_ge.trans hG_ge_logD
    calc
      ((Y : ℝ) / (d : ℝ)) / selbergG D ≤ ((Y : ℝ) / (d : ℝ)) / ((1 / 2 : ℝ) * Real.log (m : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hG2
      _ = 2 * ((Y : ℝ) / (d : ℝ)) / Real.log (m : ℝ) := by ring
  have hterm2 : (D : ℝ) ^ 2 ≤ 2 * ((Y : ℝ) / (d : ℝ)) / Real.log (m : ℝ) := by
    have hD2 : (D : ℝ) ^ 2 ≤ (m : ℝ) ^ (3 / 2 : ℝ) := by
      calc
        (D : ℝ) ^ 2 ≤ ((m : ℝ) ^ (3 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_rpow 2
        _ = (m : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    rw [le_div_iff₀ hlogm]
    calc
      (D : ℝ) ^ 2 * Real.log (m : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ) * (2 * (m : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hD2 hlog_le hlogm.le (Real.rpow_nonneg hm_pos.le _)
      _ = 2 * ((m : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * (m : ℝ) ^ 2 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      _ ≤ 2 * ((Y : ℝ) / (d : ℝ)) := by linarith
  calc
    (Sset.card : ℝ) ≤ ((Y : ℝ) / (d : ℝ)) / selbergG D + (D : ℝ) ^ 2 := hmain_bound
    _ ≤ 2 * ((Y : ℝ) / (d : ℝ)) / Real.log (m : ℝ) +
        2 * ((Y : ℝ) / (d : ℝ)) / Real.log (m : ℝ) := add_le_add hterm1 hterm2
    _ = 4 * ((Y : ℝ) / (d : ℝ)) / Real.log (m : ℝ) := by ring

end H4R1H1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  refine ⟨4 / H4R1H1.mertensConst, div_pos (by norm_num) H4R1H1.mertensConst_pos, 100, by norm_num, ?_⟩
  intro m hm_pr hm100 Y d a _hY hd hd_ge hJ
  have hsel := H4R1H1.selberg_sieve_upper a hm100 hd hd_ge hJ
  have hmer := H4R1H1.mertens_euler_lower m hm_pr.two_le
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm_pr.one_lt)
  have hinv_log : (1 : ℝ) / Real.log (m : ℝ) ≤
      (1 / H4R1H1.mertensConst) * ∏ p ∈ Nat.primesLE m, (1 - (p : ℝ)⁻¹) := by
    have hmc := H4R1H1.mertensConst_pos
    calc
      (1 : ℝ) / Real.log (m : ℝ) = (1 / H4R1H1.mertensConst) * (H4R1H1.mertensConst / Real.log (m : ℝ)) := by
        field_simp [hmc.ne', hlogm.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hmer (by positivity)
  calc
    _ ≤ 4 * ((Y : ℝ) / (d : ℝ)) / Real.log (m : ℝ) := hsel
    _ = 4 * ((Y : ℝ) / (d : ℝ)) * (1 / Real.log (m : ℝ)) := by ring
    _ ≤ 4 * ((Y : ℝ) / (d : ℝ)) * ((1 / H4R1H1.mertensConst) * ∏ p ∈ Nat.primesLE m, (1 - (p : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left hinv_log (by positivity)
    _ = (4 / H4R1H1.mertensConst) * ((Y : ℝ) / (d : ℝ)) * ∏ p ∈ Nat.primesLE m, (1 - (p : ℝ)⁻¹) := by ring
