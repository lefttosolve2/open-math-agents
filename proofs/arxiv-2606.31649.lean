import OMAStatements.S_arxiv_2606_31649

namespace OMA.P_arxiv_2606_31649

open OMA.S_arxiv_2606_31649 Finset
open scoped BigOperators

private lemma sum_inv_sqrt_le (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
      have hm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hden_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by
        linarith [Real.sqrt_nonneg (m : ℝ)]
      have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      rw [div_le_iff₀ hm1_pos]
      nlinarith
    linarith

private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hsf : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  exact Nat.prod_primeFactors_of_squarefree hsf

private lemma mult_eq_prod_primeFactors {F : ArithmeticFunction ℝ}
    (hF : F.IsMultiplicative) {n : ℕ} (hsf : Squarefree n) :
    F n = ∏ p ∈ n.primeFactors, F p := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsf
  have hcop : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → F (∏ p ∈ S, p) = ∏ p ∈ S, F p := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro _; simp [hF.1]
    | cons p S hpS ih =>
      intro hprimes
      rw [Finset.prod_cons, Finset.prod_cons]
      have hp : p.Prime := hprimes p (Finset.mem_cons_self p S)
      have hcop_p : Nat.Coprime p (∏ q ∈ S, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_prime : q.Prime := hprimes q (Finset.mem_cons_of_mem hq)
        exact (Nat.coprime_primes hp hq_prime).mpr (fun h => hpS (h ▸ hq))
      rw [hF.2 hcop_p, ih fun q hq => hprimes q (Finset.mem_cons_of_mem hq)]
  have hres := hcop n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
  rwa [hprod] at hres

theorem solution : type_of% @OMA.S_arxiv_2606_31649.main := by
  classical
  intro F hF_mult hF_nn hF_sf c₀ hc₀ hFp x z hx hz
  have hz_pos : 0 < z := by linarith
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hrankin : ∑ n ∈ smoothRange x z, F n ≤
      (∑ n ∈ smoothRange x z, F n * Real.sqrt (n : ℝ)) / Real.sqrt z := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnz : z ≤ (n : ℝ) := by
      dsimp only [smoothRange] at hn
      exact (Finset.mem_filter.mp hn).2.1
    have hsqrt_le : Real.sqrt z ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hnz
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hz_pos)]
    exact mul_le_mul_of_nonneg_left hsqrt_le (hF_nn n)
  refine hrankin.trans ?_
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg z)
  let P : Finset ℕ := (Finset.range (⌊Real.log x⌋₊ + 1)).filter Nat.Prime
  let sfRange : Finset ℕ := (smoothRange x z).filter Squarefree
  have hfilter_eq : ∑ n ∈ smoothRange x z, F n * Real.sqrt (n : ℝ) =
      ∑ n ∈ sfRange, F n * Real.sqrt (n : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (smoothRange x z) Squarefree]
    have hzero : ∑ n ∈ (smoothRange x z).filter (fun n => ¬ Squarefree n),
        F n * Real.sqrt (n : ℝ) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [hF_sf n (Finset.mem_filter.mp hn).2, zero_mul]
    rw [hzero, add_zero]
  rw [hfilter_eq]
  -- Map n ↦ n.primeFactors injectively from sfRange into P.powerset
  have hmaps : ∀ n ∈ sfRange, n.primeFactors ∈ P.powerset := by
    intro n hn
    rw [Finset.mem_powerset]
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hn_sm : n ∈ smoothRange x z := (Finset.mem_filter.mp hn).1
    have hp_le : (p : ℝ) ≤ Real.log x := (Finset.mem_filter.mp hn_sm).2.2.2 p hp_prime hp_dvd
    have hp_nat : p ≤ ⌊Real.log x⌋₊ := Nat.le_floor hp_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩
  have hinj : Set.InjOn Nat.primeFactors (sfRange : Set ℕ) := by
    intro a ha b hb hab
    have hsf_a : Squarefree a := (Finset.mem_filter.mp ha).2
    have hsf_b : Squarefree b := (Finset.mem_filter.mp hb).2
    rw [← Nat.prod_primeFactors_of_squarefree hsf_a, ← Nat.prod_primeFactors_of_squarefree hsf_b, hab]
  have hterm_eq : ∀ n ∈ sfRange,
      F n * Real.sqrt (n : ℝ) = ∏ p ∈ n.primeFactors, (F p * Real.sqrt (p : ℝ)) := by
    intro n hn
    have hsf : Squarefree n := (Finset.mem_filter.mp hn).2
    rw [mult_eq_prod_primeFactors hF_mult hsf, Finset.prod_mul_distrib]
    congr 1
    have hprod_eq : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
    rw [hprod_eq]
    have hsqrt_prod : ∀ S : Finset ℕ, Real.sqrt (∏ p ∈ S, (p : ℝ)) = ∏ p ∈ S, Real.sqrt (p : ℝ) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons p S hpS ih =>
        rw [Finset.prod_cons, Finset.prod_cons, Real.sqrt_mul (Nat.cast_nonneg p), ih]
    exact hsqrt_prod n.primeFactors
  have hsum_le_powerset : ∑ n ∈ sfRange, F n * Real.sqrt (n : ℝ) ≤
      ∑ S ∈ P.powerset, ∏ p ∈ S, (F p * Real.sqrt (p : ℝ)) := by
    rw [Finset.sum_congr rfl hterm_eq]
    rw [← Finset.sum_image (f := fun S => ∏ p ∈ S, (F p * Real.sqrt (p : ℝ))) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ =>
      Finset.prod_nonneg fun p _ => mul_nonneg (hF_nn p) (Real.sqrt_nonneg _))
    intro S hS
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hS
    exact hmaps n hn
  have hpowerset_eq : ∑ S ∈ P.powerset, ∏ p ∈ S, (F p * Real.sqrt (p : ℝ)) =
      ∏ p ∈ P, (1 + F p * Real.sqrt (p : ℝ)) := by
    have h := Finset.prod_add_one (s := P) (f := fun p => F p * Real.sqrt (p : ℝ))
    simpa only [add_comm] using h.symm
  have hprod_le_exp : ∏ p ∈ P, (1 + F p * Real.sqrt (p : ℝ)) ≤
      Real.exp (∑ p ∈ P, F p * Real.sqrt (p : ℝ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => by
      have := hF_nn p
      positivity) fun p _ => ?_
    linarith [Real.add_one_le_exp (F p * Real.sqrt (p : ℝ))]
  have hexp_bound : ∑ p ∈ P, F p * Real.sqrt (p : ℝ) ≤ 2 * c₀ * Real.sqrt (Real.log x) := by
    have h1 : ∑ p ∈ P, F p * Real.sqrt (p : ℝ) ≤ ∑ p ∈ P, c₀ * (1 / Real.sqrt (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
      have hle : F p * Real.sqrt (p : ℝ) ≤ (c₀ / (p : ℝ)) * Real.sqrt (p : ℝ) :=
        mul_le_mul_of_nonneg_right (hFp p hp_prime) (Real.sqrt_nonneg _)
      have heq : (c₀ / (p : ℝ)) * Real.sqrt (p : ℝ) = c₀ * (1 / Real.sqrt (p : ℝ)) := by
        have hsp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
        field_simp [hp_pos.ne', hsp]
        exact hsq
      rwa [heq] at hle
    have h2 : ∑ p ∈ P, c₀ * (1 / Real.sqrt (p : ℝ)) = c₀ * ∑ p ∈ P, (1 / Real.sqrt (p : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    have hP_sub : P ⊆ Finset.Icc 1 ⌊Real.log x⌋₊ := by
      intro p hp
      have ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      exact ⟨hpr.pos, by omega⟩
    have h3 : ∑ p ∈ P, (1 : ℝ) / Real.sqrt (p : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 ⌊Real.log x⌋₊, (1 : ℝ) / Real.sqrt (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun k _ _ => by positivity
    have h4 : Real.sqrt (⌊Real.log x⌋₊ : ℝ) ≤ Real.sqrt (Real.log x) :=
      Real.sqrt_le_sqrt (Nat.floor_le hlogx_nonneg)
    have h5 := sum_inv_sqrt_le ⌊Real.log x⌋₊
    nlinarith
  exact hsum_le_powerset.trans (hpowerset_eq.le.trans (hprod_le_exp.trans (Real.exp_le_exp.mpr hexp_bound)))

end OMA.P_arxiv_2606_31649

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_31649.main :=
  OMA.P_arxiv_2606_31649.solution
