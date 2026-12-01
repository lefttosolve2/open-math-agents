import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1_H2_R1

/-!
# Bounding `u` on bounded-cardinality supports via unit-fraction shift finiteness

Splitting `b = 2 ^ a * c` at the prime `2` writes the unitary divisor sum `u = (1 + 2 ^ a) * D`.
The balance equation then forces the multiset `2 ^ a ::ₘ S.val` to solve
`D * ∏ x ∈ L, (1 + x) = (2 * c) * ∏ x ∈ L, x` with `L.card ≤ K + 1`. By induction on `L.card`,
the solution set is finite, uniformly bounding `2 ^ a` and hence `u`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  have hbinom : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (m + 1) ^ n ≤ m ^ n + (2 ^ n - 1) * m ^ (n - 1) := by
    intro n m hn hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    rw [add_comm 1 k, Nat.add_sub_cancel]
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow_le : m ^ k ≤ m ^ (k + 1) := Nat.pow_le_pow_right hm (Nat.le_succ k)
      have h2k : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have h2kk : 1 ≤ 2 ^ (k + 1 + 1) := Nat.one_le_two_pow
      calc
        (m + 1) ^ (k + 1 + 1) = (m + 1) ^ (k + 1) * (m + 1) := pow_succ _ _
        _ ≤ (m ^ (k + 1) + (2 ^ (k + 1) - 1) * m ^ k) * (m + 1) :=
            Nat.mul_le_mul_right (m + 1) ih
        _ = m ^ (k + 1) * m + m ^ (k + 1) + (2 ^ (k + 1) - 1) * (m ^ k * m) +
            (2 ^ (k + 1) - 1) * m ^ k := by ring
        _ ≤ m ^ (k + 1 + 1) + m ^ (k + 1) + (2 ^ (k + 1) - 1) * m ^ (k + 1) +
            (2 ^ (k + 1) - 1) * m ^ (k + 1) := by
            have e1 : m ^ (k + 1) * m = m ^ (k + 1 + 1) := (pow_succ m (k + 1)).symm
            have e2 : m ^ k * m = m ^ (k + 1) := (pow_succ m k).symm
            rw [e1, e2]
            gcongr
        _ = m ^ (k + 1 + 1) + (2 * (2 ^ (k + 1) - 1) + 1) * m ^ (k + 1) := by ring
        _ = m ^ (k + 1 + 1) + (2 ^ (k + 1 + 1) - 1) * m ^ (k + 1) := by
            congr 2
            rw [pow_succ' 2 (k + 1)]
            omega
  have hmset_le : ∀ (L : Multiset ℕ) (m : ℕ), (∀ x ∈ L, m ≤ x) →
      (L.map (fun x => 1 + x)).prod * m ^ L.card ≤ L.prod * (m + 1) ^ L.card := by
    intro L m hm
    induction L using Multiset.induction_on with
    | empty => simp
    | @cons a L ih =>
      have ha : m ≤ a := hm a (Multiset.mem_cons_self a L)
      have hL : ∀ x ∈ L, m ≤ x := fun x hx => hm x (Multiset.mem_cons_of_mem hx)
      have ih' := ih hL
      have hstep : (1 + a) * m ≤ a * (m + 1) := by nlinarith
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons,
        pow_succ, pow_succ]
      calc
        (1 + a) * (L.map (fun x => 1 + x)).prod * (m ^ L.card * m)
            = ((1 + a) * m) * ((L.map (fun x => 1 + x)).prod * m ^ L.card) := by ring
        _ ≤ (a * (m + 1)) * (L.prod * (m + 1) ^ L.card) := Nat.mul_le_mul hstep ih'
        _ = a * L.prod * ((m + 1) ^ L.card * (m + 1)) := by ring
  have hmset_le_base : ∀ L : Multiset ℕ, L.prod ≤ (L.map (fun x => 1 + x)).prod := by
    intro L
    induction L using Multiset.induction_on with
    | empty => simp
    | @cons a L ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
      exact Nat.mul_le_mul (by omega) ih
  have hmset_lt : ∀ L : Multiset ℕ, L ≠ 0 → (∀ x ∈ L, 0 < x) →
      L.prod < (L.map (fun x => 1 + x)).prod := by
    intro L hne hpos
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hL : a ::ₘ L.erase a = L := Multiset.cons_erase ha
    have hpos_erase : 0 < (L.erase a).prod :=
      Multiset.prod_pos (fun x hx => hpos x (Multiset.mem_of_mem_erase hx))
    have hle_erase : (L.erase a).prod ≤ ((L.erase a).map (fun x => 1 + x)).prod :=
      hmset_le_base (L.erase a)
    rw [← hL, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    nlinarith
  have hfin_sol : ∀ k A B : ℕ, 0 < A → 0 < B →
      {L : Multiset ℕ | L.card ≤ k ∧ (∀ x ∈ L, 0 < x) ∧
        A * (L.map (fun x => 1 + x)).prod = B * L.prod}.Finite := by
    intro k
    induction k with
    | zero =>
      intro A B _ _
      apply (Set.finite_singleton (0 : Multiset ℕ)).subset
      intro L ⟨hcard, _, _⟩
      exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    | succ k ih =>
      intro A B hA hB
      let bound : ℕ := A * (2 ^ (k + 1) - 1)
      have hfin_union :
          ((Set.singleton (0 : Multiset ℕ)) ∪
            ⋃ m ∈ Set.Icc 1 bound, (fun L' => m ::ₘ L') ''
              {L' : Multiset ℕ | L'.card ≤ k ∧ (∀ x ∈ L', 0 < x) ∧
                (A * (1 + m)) * (L'.map (fun x => 1 + x)).prod = (B * m) * L'.prod}).Finite := by
        refine (Set.finite_singleton _).union ((Set.finite_Icc 1 bound).biUnion fun m hm => ?_)
        have hm1 : 1 ≤ m := (Set.mem_Icc.mp hm).1
        exact (ih (A * (1 + m)) (B * m) (by positivity) (Nat.mul_pos hB hm1)).image _
      apply hfin_union.subset
      intro L ⟨hcard, hpos, heq⟩
      by_cases hzero : L = 0
      · exact Or.inl hzero
      · right
        have hlt_prod : L.prod < (L.map (fun x => 1 + x)).prod := hmset_lt L hzero hpos
        have hpos_prod : 0 < L.prod := Multiset.prod_pos hpos
        have hAB : A < B := by nlinarith
        have hne_fs : L.toFinset.Nonempty := by
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hzero
          exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
        let m := L.toFinset.min' hne_fs
        have hmL : m ∈ L := Multiset.mem_toFinset.mp (Finset.min'_mem L.toFinset hne_fs)
        have hm_pos : 0 < m := hpos m hmL
        have hm_le : ∀ x ∈ L, m ≤ x := fun x hx =>
          Finset.min'_le L.toFinset x (Multiset.mem_toFinset.mpr hx)
        have hn1 : 1 ≤ L.card := by
          have : 0 < L.card := Multiset.card_pos.mpr hzero
          omega
        have hcomb : B * m ^ L.card * L.prod ≤ A * (m + 1) ^ L.card * L.prod := by
          calc
            B * m ^ L.card * L.prod = (B * L.prod) * m ^ L.card := by ring
            _ = (A * (L.map (fun x => 1 + x)).prod) * m ^ L.card := by rw [heq]
            _ = A * ((L.map (fun x => 1 + x)).prod * m ^ L.card) := by ring
            _ ≤ A * (L.prod * (m + 1) ^ L.card) :=
                Nat.mul_le_mul_left A (hmset_le L m hm_le)
            _ = A * (m + 1) ^ L.card * L.prod := by ring
        have hpow_step : B * m ^ L.card ≤ A * (m + 1) ^ L.card :=
          Nat.le_of_mul_le_mul_right hcomb hpos_prod
        have hbin := hbinom L.card m hn1 hm_pos
        have hBpow : (A + 1) * m ^ L.card ≤ A * (m ^ L.card + (2 ^ L.card - 1) * m ^ (L.card - 1)) := by
          calc
            (A + 1) * m ^ L.card ≤ B * m ^ L.card := Nat.mul_le_mul_right _ hAB
            _ ≤ A * (m + 1) ^ L.card := hpow_step
            _ ≤ A * (m ^ L.card + (2 ^ L.card - 1) * m ^ (L.card - 1)) :=
                Nat.mul_le_mul_left A hbin
        have hcancel : m ^ L.card ≤ A * (2 ^ L.card - 1) * m ^ (L.card - 1) := by
          rw [add_mul, one_mul, mul_add, ← mul_assoc] at hBpow
          omega
        have hpow_mul : m * m ^ (L.card - 1) ≤ (A * (2 ^ L.card - 1)) * m ^ (L.card - 1) := by
          rwa [← pow_succ' m (L.card - 1), Nat.sub_add_cancel hn1]
        have hm_ub_L : m ≤ A * (2 ^ L.card - 1) :=
          Nat.le_of_mul_le_mul_right hpow_mul (Nat.pow_pos hm_pos)
        have h2pow_le : 2 ^ L.card - 1 ≤ 2 ^ (k + 1) - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hcard) 1
        have hm_ub : m ≤ bound := hm_ub_L.trans (Nat.mul_le_mul_left A h2pow_le)
        refine Set.mem_iUnion₂.mpr ⟨m, ⟨hm_pos, hm_ub⟩, L.erase m, ?_, Multiset.cons_erase hmL⟩
        refine ⟨?_, fun x hx => hpos x (Multiset.mem_of_mem_erase hx), ?_⟩
        · rw [Multiset.card_erase_of_mem hmL, Nat.pred_eq_sub_one]
          omega
        · have hL := Multiset.cons_erase hmL
          rw [← hL, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at heq
          linear_combination heq
  intro c hc _ K
  let D : ℕ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hD_pos : 0 < D := Finset.prod_pos (fun q _ => by positivity)
  have hc_pos : 0 < c := hc.pos
  have h2_ndvd_c : ¬ 2 ∣ c := by
    obtain ⟨r, rfl⟩ := hc
    omega
  have h2c_cop : (2 : ℕ).Coprime c :=
    Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_c
  let F_sol : Set (Multiset ℕ) :=
    {L : Multiset ℕ | L.card ≤ K + 1 ∧ (∀ x ∈ L, 0 < x) ∧
      D * (L.map (fun x => 1 + x)).prod = (2 * c) * L.prod}
  have hF_fin : F_sol.Finite := hfin_sol (K + 1) D (2 * c) hD_pos (by omega)
  let X : Set ℕ := ⋃ L ∈ F_sol, (L.toFinset : Set ℕ)
  have hX_fin : X.Finite := hF_fin.biUnion (fun L _ => L.toFinset.finite_toSet)
  obtain ⟨M, hM⟩ := hX_fin.bddAbove
  refine ⟨(1 + M) * D, ?_⟩
  intro a S b u ha _ _ _ hbal hSK
  have ha_pos : 0 < a := by omega
  have h2a_cop_c : (2 ^ a).Coprime c := h2c_cop.pow_left a
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp [b]
    rw [h2a_cop_c.primeFactors_mul, Nat.primeFactors_pow _ ha_pos.ne',
      Nat.prime_two.primeFactors, Finset.singleton_union]
  have h2_not_c : 2 ∉ c.primeFactors := by
    intro hmem
    exact h2_ndvd_c (Nat.dvd_of_mem_primeFactors hmem)
  have hb_fact2 : b.factorization 2 = a := by
    dsimp [b]
    rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hc_pos.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd h2_ndvd_c]
    simp
  have hu_eq : u = (1 + 2 ^ a) * D := by
    dsimp [u]
    rw [hb_pf, Finset.prod_insert h2_not_c, hb_fact2]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hq2 : q ≠ 2 := fun hq2 => h2_not_c (hq2 ▸ hq)
    have hq_not_2a : ¬ q ∣ 2 ^ a := by
      intro hdiv
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hdiv))
    dsimp [b]
    rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hc_pos.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hq_not_2a, zero_add]
  let L : Multiset ℕ := 2 ^ a ::ₘ S.val
  have hL_mem : L ∈ F_sol := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [L, Multiset.card_cons, Finset.card_val]
      omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hxS
      · exact pow_pos (by decide) a
      · have hxmem : x ∈ S := hxS
        have := (Finset.mem_Icc.mp ( ‹S ⊆ Finset.Icc 3 u› hxmem )).1
        omega
    · simp only [L, Multiset.map_cons, Multiset.prod_cons]
      have hS1 : (S.val.map (fun x => 1 + x)).prod = ∏ q ∈ S, (1 + q) := rfl
      have hS2 : S.val.prod = ∏ q ∈ S, q := by
        simp only [Finset.prod_eq_multiset_prod, Multiset.map_id']
      rw [hS1, hS2]
      rw [hu_eq] at hbal
      dsimp [b] at hbal
      linear_combination hbal
  have h2a_le : 2 ^ a ≤ M := by
    apply hM
    refine Set.mem_iUnion₂.mpr ⟨L, hL_mem, ?_⟩
    exact Multiset.mem_toFinset.mpr (Multiset.mem_cons_self _ _)
  rw [hu_eq]
  exact Nat.mul_le_mul_right D (Nat.add_le_add_left h2a_le 1)
