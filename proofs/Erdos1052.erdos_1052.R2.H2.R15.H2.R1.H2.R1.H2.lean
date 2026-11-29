import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1

/-! Bounded-length products of unitary divisor ratios have finite level sets. -/

set_option maxHeartbeats 800000 in
private lemma tupleBound (m : ℕ) (r : ℚ) :
    ∃ B : ℕ, ∀ f : Fin (m+1) → ℕ, (∀ i, 0 < f i) →
      (∏ i, (1 + 1 / (f i : ℚ))) = r → f 0 ≤ B := by
  classical
  let T : Set (Fin (m+1) → ℕ) :=
    {f | (∀ i, 0 < f i) ∧ (∏ i, (1 + 1 / (f i : ℚ))) = r}
  have hT : IsAntichain (· ≤ ·) T := by
    intro f hf g hg hne hle
    obtain ⟨i, hi⟩ : ∃ i, f i < g i := by
      by_contra! h
      exact hne (le_antisymm hle h)
    have hpos (j) : (0 : ℚ) < f j := by exact_mod_cast hf.1 j
    have gpos (j) : (0 : ℚ) < g j := by exact_mod_cast hg.1 j
    have hlt : (∏ j, (1 + 1 / (g j : ℚ))) < ∏ j, (1 + 1 / (f j : ℚ)) := by
      apply Finset.prod_lt_prod
      · intro j _
        exact add_pos (by decide) (one_div_pos.mpr (gpos j))
      · intro j _
        exact add_le_add le_rfl (one_div_le_one_div_of_le (hpos j) (show (f j : ℚ) ≤ (g j : ℚ) by exact_mod_cast hle j))
      · exact ⟨i, Finset.mem_univ _, add_lt_add_of_le_of_lt le_rfl
          (one_div_lt_one_div_of_lt (hpos i) (show (f i : ℚ) < (g i : ℚ) by exact_mod_cast hi))⟩
    rw [hg.2, hf.2] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨B, hb⟩ := ((WellQuasiOrderedLE.finite_of_isAntichain hT).image
    (fun f => f 0)).bddAbove
  exact ⟨B, fun f hp he => hb ⟨f, ⟨hp, he⟩, rfl⟩⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1.H2 := by
  classical
  intro c N oc _
  let d := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hd : 0 < d := Finset.prod_pos fun _ _ => by positivity
  let r : ℚ := 2*c/d
  choose B hB using fun m => tupleBound m r
  refine ⟨(Finset.range (N+1)).sup B, ?_⟩
  intro k _ hk b u S _ _ hp he hN
  let x := 2^(2*k)
  have hx : 0 < x := pow_pos (by decide) _
  have hc := oc.pos
  have hodd : ¬ 2 ∣ c := by obtain ⟨a, ha⟩ := oc; omega
  have hmem : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hu : u = (1+x)*d := by
    dsimp only [u,b,d,x]
    rw [Nat.primeFactors_mul (by positivity) hc.ne',
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Finset.singleton_union,
      Finset.prod_insert hmem, Nat.factorization_mul (by positivity) hc.ne',
      Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hn : 2 ≠ q := fun h => hmem (h ▸ hq)
    simp only [Finsupp.single_eq_of_ne hn.symm, zero_add]
  let e := S.orderIsoOfFin rfl
  let f : Fin (S.card+1) → ℕ := Fin.cons x fun i => (e i : ℕ)
  have hf : ∀ i, 0 < f i := Fin.cases hx fun i => (hp _ (e i).2).1.pos
  have hrat : (∏ i, (1 + 1 / (f i : ℚ))) = r := by
    rw [Fin.prod_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    have hre : (∏ i, (1 + 1 / ((e i).val : ℚ))) = ∏ p : S, (1 + 1 / (p.val : ℚ)) :=
      e.toEquiv.prod_comp (fun p : S => 1 + 1 / (p.val : ℚ))
    rw [hre,
      Finset.prod_coe_sort S (fun p : ℕ => 1 + 1 / (p : ℚ))]
    have hfac (p : ℕ) (h : 0 < p) : 1 + 1 / (p : ℚ) = (1+p)/p := by
      have : (p : ℚ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
      ring
    rw [hfac x hx, Finset.prod_congr rfl (fun p h => hfac p (hp p h).1.pos),
      Finset.prod_div_distrib]
    have hprod : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p h => (hp p h).1.pos
    rw [hu] at he
    change (1+x)*d*(∏ p ∈ S, (1+p)) = 2*(x*c)*∏ p ∈ S, p at he
    have eqQ : (1+(x : ℚ))*d*(∏ p ∈ S, (1+(p : ℚ))) =
        2*(x*(c : ℚ))*∏ p ∈ S, (p : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n : ℚ)) he
    have hden : (∏ p ∈ S, (p : ℚ)) ≠ 0 := by
      rw [← Nat.cast_prod]
      exact_mod_cast hprod.ne'
    dsimp only [r]
    field_simp [hden, show (x : ℚ) ≠ 0 by exact_mod_cast hx.ne',
      show (d : ℚ) ≠ 0 by exact_mod_cast hd.ne']
    linarith only [eqQ]
  have hb := hB S.card f hf hrat
  change x ≤ B S.card at hb
  exact (show k ≤ x from (show k ≤ 2*k by omega).trans
    (Nat.le_of_lt Nat.lt_two_pow_self)).trans
    (hb.trans (Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega))))
