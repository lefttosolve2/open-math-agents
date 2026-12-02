import OMAStatements.S_mo_336335

-- Problem: Counting points on the intersection of a box and a lattice
-- Upstream: formal-conjectures statements/mo-336335.lean:0 (declaration OMA.S_mo_336335.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336335.main) := by
  intro h
  obtain ⟨C, P, hC, hbound⟩ := h 2
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * C)
  obtain ⟨p0, hp0_ge, hp0_prime⟩ := Nat.exists_infinite_primes (max P N0)
  obtain ⟨p1, hp1_ge, hp1_prime⟩ := Nat.exists_infinite_primes (p0 + 1)
  have hp0_ne_p1 : p0 ≠ p1 := by omega
  have hcop : IsCoprime (p0 : ℤ) (p1 : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp0_prime hp1_prime).mpr hp0_ne_p1)
  obtain ⟨v, u, hbez⟩ := hcop
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![(p0 : ℤ), -u; (p1 : ℤ), v]
  let p : Fin 2 → ℕ := ![p0, p1]
  let N : Fin 2 → ℕ := fun i => match i with
    | ⟨0, _⟩ => N0
    | ⟨1, _⟩ => 0
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_two_of]
    linarith
  have hdet_ne : A.det ≠ 0 := by
    rw [hdet]
    norm_num
  have hp_cond : ∀ i : Fin 2, (p i).Prime ∧ P ≤ p i := by
    intro i
    fin_cases i
    · exact ⟨hp0_prime, le_trans (le_max_left P N0) hp0_ge⟩
    · exact ⟨hp1_prime, show P ≤ p1 by omega⟩
  have hp_inj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  obtain ⟨σ, hσ⟩ := hbound A p N hdet_ne hp_cond hp_inj
  have hcard : N0 + 1 ≤ Nat.card (OMA.S_mo_336335.Points A p N) := by
    classical
    unfold OMA.S_mo_336335.Points
    rw [Nat.card_eq_fintype_card]
    let f : Fin (N0 + 1) →
        {x : (i : Fin 2) → Fin (N i + 1) // ∀ i, (p i : ℤ) ∣ ∑ j, A i j * ((x j).val : ℤ)} :=
      fun k =>
        ⟨fun i => match i with
          | ⟨0, _⟩ => k
          | ⟨1, _⟩ => ⟨0, Nat.zero_lt_one⟩,
        by
          intro i
          fin_cases i
          · refine ⟨(k.val : ℤ), ?_⟩
            simp [A, p, Fin.sum_univ_two]
          · refine ⟨(k.val : ℤ), ?_⟩
            simp [A, p, Fin.sum_univ_two]⟩
    have hf : Function.Injective f := by
      intro k1 k2 hEq
      have h0 := congr_fun (congr_arg Subtype.val hEq) 0
      simpa [f] using h0
    have hle := Fintype.card_le_of_injective f hf
    simpa using hle
  have hcard_real : (N0 : ℝ) + 1 ≤ (Nat.card (OMA.S_mo_336335.Points A p N) : ℝ) := by
    exact_mod_cast hcard
  have hp_ge_N0 : ∀ i : Fin 2, (N0 : ℝ) ≤ (p i : ℝ) := by
    intro i
    fin_cases i
    · exact_mod_cast (le_trans (le_max_right P N0) hp0_ge)
    · exact_mod_cast (show N0 ≤ p1 by omega)
  have hp_pos : ∀ i : Fin 2, (0 : ℝ) < (p i : ℝ) := by
    intro i
    fin_cases i
    · exact_mod_cast hp0_prime.pos
    · exact_mod_cast hp1_prime.pos
  have hdiv_le : (N0 : ℝ) / (p (σ 0) : ℝ) ≤ 1 :=
    (div_le_one (hp_pos (σ 0))).mpr (hp_ge_N0 (σ 0))
  have hprod_le : (∏ i : Fin 2, ((N i : ℝ) / (p (σ i) : ℝ) + 1)) ≤ 2 := by
    rw [Fin.prod_univ_two]
    simp [N]
    linarith
  have hdet_abs : (A.det.natAbs : ℝ) = 1 := by
    rw [hdet]
    norm_num
  rw [hdet_abs] at hσ
  nlinarith
