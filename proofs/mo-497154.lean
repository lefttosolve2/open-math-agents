import OMAStatements.S_mo_497154
import Mathlib

open OMA.S_mo_497154

section Helpers

private lemma count_dvd_Icc (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun n => d ∣ n)).card = x / d := by
  have hbij :
      ((Finset.Icc 1 x).filter (fun n => d ∣ n)).card = (Finset.Icc 1 (x / d)).card := by
    refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      rcases hn with ⟨⟨h1, hx⟩, ⟨k, rfl⟩⟩
      have hk1 : 1 ≤ k := by
        by_contra h
        push_neg at h
        interval_cases k
        omega
      rw [Nat.mul_div_cancel_left k hd]
      exact ⟨hk1, (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hx)⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter] at ha hb
      rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      · have := (Nat.le_div_iff_mul_le hd).1 hk.2
        linarith
  rw [hbij]
  simp

private lemma pp_primeFactors (n : ℕ) (hn : n ≠ 0) :
    (pp n).primeFactors = n.primeFactors.filter (fun p => 2 ≤ n.factorization p) := by
  unfold pp
  set S := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
  have hprod_ne : (∏ p ∈ S, p ^ n.factorization p) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have hp' : p.Prime := (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hp).1).1
    exact pow_ne_zero _ hp'.ne_zero
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq_prime, hq_dvd, _⟩
    obtain ⟨p, hpS, hqp⟩ := (hq_prime.prime.dvd_finset_prod_iff _).1 hq_dvd
    have hp_prime : p.Prime := (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hpS).1).1
    have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).1 (hq_prime.dvd_of_dvd_pow hqp)
    subst hq_eq
    exact hpS
  · intro hqS
    have hq_prime : q.Prime := (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hqS).1).1
    have hq_exp : 2 ≤ n.factorization q := (Finset.mem_filter.1 hqS).2
    refine ⟨hq_prime, ?_, hprod_ne⟩
    have h1 : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    exact h1.trans (Finset.dvd_prod_of_mem _ hqS)

private lemma sqf_primeFactors (n : ℕ) (hn : n ≠ 0) :
    (sqf n).primeFactors = n.primeFactors.filter (fun p => n.factorization p = 1) := by
  unfold sqf
  exact Nat.primeFactors_prod fun p hp => (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hp).1).1

private lemma card_pp_add_card_sqf (n : ℕ) (hn : n ≠ 0) :
    (pp n).primeFactors.card + (sqf n).primeFactors.card = n.primeFactors.card := by
  rw [pp_primeFactors n hn, sqf_primeFactors n hn]
  have hdisj : Disjoint
      (n.primeFactors.filter (fun p => 2 ≤ n.factorization p))
      (n.primeFactors.filter (fun p => n.factorization p = 1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hp
    have hpos : 1 ≤ n.factorization p := by
      have := (Nat.mem_primeFactors.1 hp).1.dvd_iff_one_le_factorization hn
      exact this.1 (Nat.mem_primeFactors.1 hp).2.1
    by_cases h2 : 2 ≤ n.factorization p
    · exact Or.inl ⟨hp, h2⟩
    · exact Or.inr ⟨hp, by omega⟩

private lemma sum_inv_sq_le_one (x : ℕ) :
    ∑ p ∈ Finset.Icc 2 x, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
  have hle :
      ∑ p ∈ Finset.Icc 2 x, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ p ∈ Finset.Icc 2 x, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.1 hp).1
    have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hcast]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    rw [div_sub_div _ _ hp1.ne' hp0.ne']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine hle.trans ?_
  by_cases hx : x < 2
  · have hemp : Finset.Icc 2 x = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · have htel : ∀ n : ℕ, 2 ≤ n →
        ∑ p ∈ Finset.Icc 2 n, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) =
        1 - (1 : ℝ) / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ihk =>
        by_cases hk : k = 1
        · subst hk
          norm_num
        · have hk2 : 2 ≤ k := by omega
          have hsub : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext j
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hsub, Finset.sum_insert (by simp), ihk hk2]
          have : k + 1 - 1 = k := by omega
          rw [this]
          ring
    rw [htel x (by omega)]
    have : (0 : ℝ) ≤ (1 : ℝ) / (x : ℝ) := by positivity
    linarith

private lemma sum_pp_card_le (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ) ≤ (x : ℝ) := by
  have h1 : ∀ n ∈ Finset.Icc 1 x,
      ((pp n).primeFactors.card : ℝ) ≤
      ∑ p ∈ Finset.Icc 2 x, if p ^ 2 ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnx : n ≤ x := (Finset.mem_Icc.1 hn).2
    have hn0 : n ≠ 0 := by omega
    rw [pp_primeFactors n hn0]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hp_prime : p.Prime := (Nat.mem_primeFactors.1 hp.1).1
      have hp_dvd : p ∣ n := (Nat.mem_primeFactors.1 hp.1).2.1
      have hp2_dvd : p ^ 2 ∣ n := (hp_prime.pow_dvd_iff_le_factorization hn0).2 hp.2
      have hp_le : p ≤ x := (Nat.le_of_dvd (by omega) hp_dvd).trans hnx
      exact ⟨⟨hp_prime.two_le, hp_le⟩, hp2_dvd⟩)
  calc
    ∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 x, ∑ p ∈ Finset.Icc 2 x, if p ^ 2 ∣ n then (1 : ℝ) else 0 :=
        Finset.sum_le_sum h1
    _ = ∑ p ∈ Finset.Icc 2 x, ∑ n ∈ Finset.Icc 1 x, if p ^ 2 ∣ n then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ Finset.Icc 2 x, ((x / p ^ 2 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hp2 : 2 ≤ p := (Finset.mem_Icc.1 hp).1
        rw [count_dvd_Icc x (p ^ 2) (by positivity)]
    _ ≤ ∑ p ∈ Finset.Icc 2 x, (x : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mul_one_div]
        have hdiv : ((x / p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) / ((p ^ 2 : ℕ) : ℝ) :=
          Nat.cast_div_le
        simpa [Nat.cast_pow] using hdiv
    _ = (x : ℝ) * ∑ p ∈ Finset.Icc 2 x, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (x : ℝ) * 1 := by
        gcongr
        exact sum_inv_sq_le_one x
    _ = (x : ℝ) := mul_one _

private lemma exists_prime_finset_sum_inv_ge (M : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ M ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
  have hharm : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ))
      Filter.atTop Filter.atTop := by
    have h0 := Real.tendsto_sum_range_one_div_nat_succ_atTop
    refine h0.congr fun N => ?_
    have hbij : ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢
        omega
      · intro a _ b _ hab; omega
      · intro b hb
        simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢
        exact ⟨b - 1, by omega, by omega⟩
      · intro n _; simp
    simpa [Nat.cast_add, Nat.cast_one] using hbij
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.1 hharm (Real.exp (2 * max M 0))).exists
  let P := (Finset.Icc 2 N).filter Nat.Prime
  refine ⟨P, fun p hp => (Finset.mem_filter.1 hp).2, ?_⟩
  have hprod_eq : ∀ n ∈ Finset.Icc 1 N, ∏ p ∈ P, p ^ n.factorization p = n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.1 hn).2
    have hn0 : n ≠ 0 := by omega
    have hsub : n.primeFactors ⊆ P := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      have hp' := Nat.mem_primeFactors.1 hp
      exact ⟨⟨hp'.1.two_le, (Nat.le_of_dvd (by omega) hp'.2.1).trans hnN⟩, hp'.1⟩
    rw [← Finset.prod_subset hsub]
    · exact (Nat.prod_primeFactors_pow_factorization hn0).symm
    · intro p _ hpnot
      have h0 : n.factorization p = 0 := by
        by_contra hne
        exact hpnot (Nat.mem_primeFactors.2 ⟨(Finset.mem_filter.1 ‹_›).2,
          (Nat.Prime.dvd_iff_one_le_factorization (Finset.mem_filter.1 ‹_›).2 hn0).2 (by omega), hn0⟩)
      simp [h0]
  have hprod_le :
      ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ k := by
    rw [Finset.prod_sum]
    let φ : ℕ → ∀ a ∈ P, ℕ := fun n a _ => n.factorization a
    have hmem : ∀ n ∈ Finset.Icc 1 N, φ n ∈ P.pi (fun _ => Finset.range (N + 1)) := by
      intro n hn
      simp only [Finset.mem_pi, Finset.mem_range, φ]
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.1 hp).2
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.1 hn).2
      have hpow : p ^ n.factorization p ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have hlt : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
      have h2p : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
        Nat.pow_le_pow_left hp_prime.two_le _
      omega
    have hinj : Set.InjOn φ (Finset.Icc 1 N : Set ℕ) := by
      intro a ha b hb hab
      rw [← hprod_eq a ha, ← hprod_eq b hb]
      refine Finset.prod_congr rfl fun p hp => ?_
      have := congr_fun (congr_fun hab p) hp
      simp only [φ] at this
      rw [this]
    have hval : ∀ n ∈ Finset.Icc 1 N,
        ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p.1 p.2) = (1 : ℝ) / (n : ℝ) := by
      intro n hn
      simp only [φ, one_div, inv_pow]
      rw [Finset.prod_inv_distrib]
      have hcast : (∏ x ∈ P.attach, ((x.1 : ℝ) ^ n.factorization x.1)) = (n : ℝ) := by
        rw [Finset.prod_attach P (fun p => (p : ℝ) ^ n.factorization p)]
        exact_mod_cast hprod_eq n hn
      rw [hcast]
    calc
      ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 N, ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p.1 p.2) := by
          refine Finset.sum_congr rfl fun n hn => (hval n hn).symm
      _ = ∑ f ∈ (Finset.Icc 1 N).image φ,
            ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
          rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (N + 1)),
            ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro f hf
            rcases Finset.mem_image.1 hf with ⟨n, hn, rfl⟩
            exact hmem n hn
          · intro f _ _
            exact Finset.prod_nonneg fun p _ => by positivity
  have hterm : ∀ p ∈ P,
      ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤ Real.exp (2 / (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    set r : ℝ := 1 / (p : ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hr_half : r ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hr1 : r < 1 := by linarith
    have hgeom : ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne]
      have hrewrite : (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]
        ring
      rw [hrewrite]
      gcongr
      have : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
      linarith
    have h12 : 1 / (1 - r) ≤ 1 + 2 * r := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hexp : 1 + 2 * r ≤ Real.exp (2 * r) := by
      linarith [Real.add_one_le_exp (2 * r)]
    have h2r : 2 * r = 2 / (p : ℝ) := by simp [r]; ring
    linarith [h2r ▸ hexp]
  have hprod_exp :
      ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤
      Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
    calc
      ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ k
        ≤ ∏ p ∈ P, Real.exp (2 / (p : ℝ)) := by
          refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => by positivity) hterm
      _ = Real.exp (∑ p ∈ P, 2 / (p : ℝ)) := (Real.exp_sum P _).symm
      _ = Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
  have hexp_le : Real.exp (2 * max M 0) ≤ Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :=
    hN.trans (hprod_le.trans hprod_exp)
  have hmul_le : 2 * max M 0 ≤ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := Real.exp_le_exp.1 hexp_le
  linarith [le_max_left M 0]

private noncomputable def omegaS (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, if p ∣ n then (1 : ℝ) else 0

private lemma omegaS_le_primeFactors_card (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (n : ℕ) (hn : n ≠ 0) :
    omegaS S n ≤ (n.primeFactors.card : ℝ) := by
  unfold omegaS
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card (by
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.2 ⟨hS p hp.1, hp.2, hn⟩)

private lemma sum_omegaS_variance_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (x : ℕ) :
    let μ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
    ∑ n ∈ Finset.Icc 1 x, (omegaS S n - μ) ^ 2 ≤ (x : ℝ) * μ + 2 * μ * (S.card : ℝ) := by
  intro μ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun p _ => by positivity
  have hsum1_ge :
      (x : ℝ) * μ - (S.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 x, omegaS S n := by
    have hswap : ∑ n ∈ Finset.Icc 1 x, omegaS S n = ∑ p ∈ S, ((x / p : ℕ) : ℝ) := by
      unfold omegaS
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [count_dvd_Icc x p (hS p hp).pos]
    rw [hswap]
    have hlb : ∑ p ∈ S, ((x : ℝ) / (p : ℝ) - 1) ≤ ∑ p ∈ S, ((x / p : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
      have hdiv_lt : (x : ℝ) / (p : ℝ) < ((x / p : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hp0]
        have hlt : x < p * (x / p + 1) := by
          have := Nat.div_add_mod x p
          have hmod := Nat.mod_lt x (hS p hp).pos
          nlinarith
        have hlt' : (x : ℝ) < (p : ℝ) * (((x / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
        linarith
      linarith
    have heq : ∑ p ∈ S, ((x : ℝ) / (p : ℝ) - 1) = (x : ℝ) * μ - (S.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hsum2_le :
      ∑ n ∈ Finset.Icc 1 x, (omegaS S n) ^ 2 ≤ (x : ℝ) * μ + (x : ℝ) * μ ^ 2 := by
    have hexpand : ∀ n : ℕ,
        (omegaS S n) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
      intro n
      unfold omegaS
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp_all
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ S,
        ∑ n ∈ Finset.Icc 1 x, ∑ q ∈ S, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
        (x : ℝ) / (p : ℝ) + ∑ q ∈ S, (x : ℝ) / ((p : ℝ) * (q : ℝ)) := by
      intro p hp
      rw [Finset.sum_comm]
      have hsplit :
          ∑ q ∈ S, ∑ n ∈ Finset.Icc 1 x, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
          ∑ q ∈ S, (if q = p then (x : ℝ) / (p : ℝ) else (x : ℝ) / ((p : ℝ) * (q : ℝ))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        by_cases hqp : q = p
        · subst hqp
          simp only [and_self, ↓reduceIte]
          rw [count_dvd_Icc x q (hS q hq).pos]
          exact Nat.cast_div_le
        · simp only [hqp, ↓reduceIte]
          have hcop : Nat.Coprime p q := (Nat.coprime_primes (hS p hp) (hS q hq)).2 (Ne.symm hqp)
          have hfilt : (Finset.Icc 1 x).filter (fun n => p ∣ n ∧ q ∣ n) =
              (Finset.Icc 1 x).filter (fun n => p * q ∣ n) := by
            ext n
            simp only [Finset.mem_filter, hcop.mul_dvd_of_dvd_of_dvd]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩,
                   fun ⟨h1, h2⟩ => ⟨h1, (dvd_mul_right p q).trans h2, (dvd_mul_left q p).trans h2⟩⟩
          rw [hfilt, count_dvd_Icc x (p * q) (Nat.mul_pos (hS p hp).pos (hS q hq).pos)]
          have hdiv : ((x / (p * q) : ℕ) : ℝ) ≤ (x : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
          simpa [Nat.cast_mul] using hdiv
      refine hsplit.trans ?_
      have hle2 :
          ∑ q ∈ S, (if q = p then (x : ℝ) / (p : ℝ) else (x : ℝ) / ((p : ℝ) * (q : ℝ))) ≤
          ∑ q ∈ S, ((if q = p then (x : ℝ) / (p : ℝ) else 0) + (x : ℝ) / ((p : ℝ) * (q : ℝ))) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hnn : (0 : ℝ) ≤ (x : ℝ) / ((p : ℝ) * (q : ℝ)) := by positivity
        split_ifs <;> linarith
      refine hle2.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' S p]
      simp [hp]
    calc
      ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 x, ∑ q ∈ S, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)
        ≤ ∑ p ∈ S, ((x : ℝ) / (p : ℝ) + ∑ q ∈ S, (x : ℝ) / ((p : ℝ) * (q : ℝ))) :=
          Finset.sum_le_sum hinner
      _ = (∑ p ∈ S, (x : ℝ) / (p : ℝ)) + ∑ p ∈ S, ∑ q ∈ S, (x : ℝ) / ((p : ℝ) * (q : ℝ)) :=
          Finset.sum_add_distrib
      _ = (x : ℝ) * μ + (x : ℝ) * μ ^ 2 := by
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
  have hcard : ((Finset.Icc 1 x).card : ℝ) = (x : ℝ) := by
    rw [Nat.card_Icc]
    simp
  have hexp_var :
      ∑ n ∈ Finset.Icc 1 x, (omegaS S n - μ) ^ 2 =
      (∑ n ∈ Finset.Icc 1 x, (omegaS S n) ^ 2) -
      2 * μ * (∑ n ∈ Finset.Icc 1 x, omegaS S n) + (x : ℝ) * μ ^ 2 := by
    have h1 : ∀ n ∈ Finset.Icc 1 x,
        (omegaS S n - μ) ^ 2 = (omegaS S n) ^ 2 - 2 * μ * omegaS S n + μ ^ 2 := by
      intro n _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hexp_var]
  nlinarith

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_497154.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS_prime, hμ_ge⟩ := exists_prime_finset_sum_inv_ge (max 1 (16 / ε))
  set μ : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hμ1 : 1 ≤ μ := (le_max_left 1 (16 / ε)).trans hμ_ge
  have hμ0 : 0 < μ := by linarith
  have h8μ : 8 / μ ≤ ε / 2 := by
    have h16 : 16 / ε ≤ μ := (le_max_right 1 (16 / ε)).trans hμ_ge
    rw [div_le_iff₀ hε] at h16
    rw [div_le_div_iff₀ hμ0 (by norm_num)]
    linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((1 + 8 * (S.card : ℝ) / μ) / (ε / 2))
  refine ⟨max 2 N0, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := (le_max_left 2 N0).trans hx
  have hxN0 : N0 ≤ x := (le_max_right 2 N0).trans hx
  have hx0 : (0 : ℝ) < (x : ℝ) := by positivity
  have hcnt_le : (cnt x : ℝ) / (x : ℝ) ≤ 1 := by
    rw [div_le_one hx0]
    have h1 : cnt x ≤ (Finset.Icc 2 x).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 2 x).card = x - 1 := by rw [Nat.card_Icc]; omega
    have h3 : cnt x ≤ x := by omega
    exact_mod_cast h3
  -- Define the two bad sets in Icc 1 x
  set K : ℝ := μ / 4
  have hK0 : 0 < K := by positivity
  let bad1 : Finset ℕ := (Finset.Icc 1 x).filter (fun n => K ≤ ((pp n).primeFactors.card : ℝ))
  let bad2 : Finset ℕ := (Finset.Icc 1 x).filter (fun n => omegaS S n ≤ μ / 2)
  -- Markov bound on bad1
  have hbad1 : (bad1.card : ℝ) ≤ (x : ℝ) / K := by
    rw [le_div_iff₀ hK0]
    calc
      (bad1.card : ℝ) * K = ∑ _n ∈ bad1, K := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ bad1, ((pp n).primeFactors.card : ℝ) :=
        Finset.sum_le_sum fun n hn => (Finset.mem_filter.1 hn).2
      _ ≤ ∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ (x : ℝ) := sum_pp_card_le x
  -- Chebyshev bound on bad2
  have hbad2 : (bad2.card : ℝ) ≤ 4 * (x : ℝ) / μ + 8 * (S.card : ℝ) / μ := by
    have hvar := sum_omegaS_variance_le S hS_prime x
    have hcheb : (bad2.card : ℝ) * (μ / 2) ^ 2 ≤ (x : ℝ) * μ + 2 * μ * (S.card : ℝ) := by
      calc
        (bad2.card : ℝ) * (μ / 2) ^ 2 = ∑ _n ∈ bad2, (μ / 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ bad2, (omegaS S n - μ) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hle : omegaS S n ≤ μ / 2 := (Finset.mem_filter.1 hn).2
          nlinarith
        _ ≤ ∑ n ∈ Finset.Icc 1 x, (omegaS S n - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ (x : ℝ) * μ + 2 * μ * (S.card : ℝ) := hvar
    have hsq_pos : 0 < (μ / 2) ^ 2 := by positivity
    have hdiv : (bad2.card : ℝ) ≤ ((x : ℝ) * μ + 2 * μ * (S.card : ℝ)) / (μ / 2) ^ 2 :=
      (le_div_iff₀ hsq_pos).2 hcheb
    have hsimp : ((x : ℝ) * μ + 2 * μ * (S.card : ℝ)) / (μ / 2) ^ 2 =
        4 * (x : ℝ) / μ + 8 * (S.card : ℝ) / μ := by
      field_simp [hμ0.ne']
      ring
    linarith
  -- Every n ∈ Icc 2 x outside bad1 ∪ bad2 is counted in cnt x
  have hgood_cover :
      (Finset.Icc 2 x).filter (fun n => ¬ ((pp n).primeFactors.card < (sqf n).primeFactors.card)) ⊆
      bad1 ∪ bad2 := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn2, hnx⟩, hnot⟩
    rw [Finset.mem_union]
    by_contra hneither
    push_neg at hneither
    have hn1 : n ∈ Finset.Icc 1 x := Finset.mem_Icc.2 ⟨by omega, hnx⟩
    have h1 : ((pp n).primeFactors.card : ℝ) < K := by
      by_contra hge
      push_neg at hge
      exact hneither.1 (Finset.mem_filter.2 ⟨hn1, hge⟩)
    have h2 : μ / 2 < omegaS S n := by
      by_contra hle
      push_neg at hle
      exact hneither.2 (Finset.mem_filter.2 ⟨hn1, hle⟩)
    have hω_le := omegaS_le_primeFactors_card S hS_prime n (by omega)
    have hsum : ((pp n).primeFactors.card : ℝ) + ((sqf n).primeFactors.card : ℝ) =
        (n.primeFactors.card : ℝ) := by
      exact_mod_cast card_pp_add_card_sqf n (by omega)
    have hlt_real : ((pp n).primeFactors.card : ℝ) < ((sqf n).primeFactors.card : ℝ) := by
      dsimp only [K] at h1
      linarith
    have hlt_nat : (pp n).primeFactors.card < (sqf n).primeFactors.card := by
      exact_mod_cast hlt_real
    exact hnot hlt_nat
  have hcard_split :
      cnt x + ((Finset.Icc 2 x).filter
        (fun n => ¬ ((pp n).primeFactors.card < (sqf n).primeFactors.card))).card = x - 1 := by
    unfold cnt
    have hdisj : Disjoint
        ((Finset.Icc 2 x).filter (fun n => (pp n).primeFactors.card < (sqf n).primeFactors.card))
        ((Finset.Icc 2 x).filter (fun n => ¬ ((pp n).primeFactors.card < (sqf n).primeFactors.card))) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq, Nat.card_Icc]
    omega
  have hbad_card :
      ((Finset.Icc 2 x).filter
        (fun n => ¬ ((pp n).primeFactors.card < (sqf n).primeFactors.card))).card ≤
      bad1.card + bad2.card :=
    (Finset.card_le_card hgood_cover).trans (Finset.card_union_le bad1 bad2)
  have hcnt_ge : (x : ℝ) - 1 - (bad1.card : ℝ) - (bad2.card : ℝ) ≤ (cnt x : ℝ) := by
    have hnat : x - 1 ≤ cnt x + bad1.card + bad2.card := by omega
    have hreal : ((x - 1 : ℕ) : ℝ) ≤ (cnt x : ℝ) + (bad1.card : ℝ) + (bad2.card : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one] at hreal
    linarith
  have h1_sub : 1 - (cnt x : ℝ) / (x : ℝ) ≤
      8 / μ + (1 + 8 * (S.card : ℝ) / μ) / (x : ℝ) := by
    have hstep1 : 1 - (cnt x : ℝ) / (x : ℝ) ≤
        (1 + (bad1.card : ℝ) + (bad2.card : ℝ)) / (x : ℝ) := by
      rw [show 1 - (cnt x : ℝ) / (x : ℝ) = ((x : ℝ) - (cnt x : ℝ)) / (x : ℝ) by
        field_simp [hx0.ne']]
      gcongr
      linarith
    have hK_eq : (x : ℝ) / K = 4 * (x : ℝ) / μ := by
      dsimp only [K]
      field_simp [hμ0.ne']
    have hstep2 :
        (1 + (bad1.card : ℝ) + (bad2.card : ℝ)) / (x : ℝ) ≤
        (1 + 4 * (x : ℝ) / μ + (4 * (x : ℝ) / μ + 8 * (S.card : ℝ) / μ)) / (x : ℝ) := by
      gcongr
      linarith
    have hstep3 :
        (1 + 4 * (x : ℝ) / μ + (4 * (x : ℝ) / μ + 8 * (S.card : ℝ) / μ)) / (x : ℝ) =
        8 / μ + (1 + 8 * (S.card : ℝ) / μ) / (x : ℝ) := by
      field_simp [hx0.ne', hμ0.ne']
      ring
    linarith
  have htail : (1 + 8 * (S.card : ℝ) / μ) / (x : ℝ) < ε / 2 := by
    have hN0_le : (N0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxN0
    have hgt : (1 + 8 * (S.card : ℝ) / μ) / (ε / 2) < (x : ℝ) := hN0.trans_le hN0_le
    rw [div_lt_iff₀ (by positivity)] at hgt
    rw [div_lt_iff₀ hx0]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
