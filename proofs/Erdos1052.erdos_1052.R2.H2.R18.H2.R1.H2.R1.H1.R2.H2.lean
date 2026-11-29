import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H1_R2

/-! Bounded products of positive denominator factors bound the binary exponent. -/
private lemma tupleBound (k : ℕ) (r : ℚ) :
    ∃ M : ℕ, ∀ (a : ℕ) (x : Fin k → ℕ), (∀ i, 0 < x i) →
      (1 + 1 / (2 : ℚ)^a) * (∏ i, (1 + 1 / (x i : ℚ))) = r → a ≤ M := by
  classical
  by_contra! bad
  choose a x xpos eq large using bad
  obtain ⟨g, mono⟩ := wellQuasiOrdered_le.exists_monotone_subseq x
  let n := a (g 0) + 1
  have grow : a (g 0) < a (g n) :=
    lt_trans (lt_of_lt_of_le (Nat.lt_succ_self _) (g.strictMono.le_apply (x := n))) (large _)
  have binary : 1 + 1 / (2 : ℚ)^a (g n) < 1 + 1 / (2 : ℚ)^a (g 0) := by
    apply add_lt_add_right
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) grow)
  have prodLe : (∏ i, (1 + 1 / (x (g n) i : ℚ))) ≤ ∏ i, (1 + 1 / (x (g 0) i : ℚ)) := by
    apply Finset.prod_le_prod
    · intros
      positivity
    · intro i _
      apply add_le_add_right
      apply one_div_le_one_div_of_le
      · exact_mod_cast xpos (g 0) i
      · exact_mod_cast mono 0 n (Nat.zero_le _) i
  have prodPos : 0 < ∏ i, (1 + 1 / (x (g n) i : ℚ)) :=
    Finset.prod_pos fun _ _ => by positivity
  have h := mul_lt_mul_of_pos_right binary prodPos
  have h' := mul_le_mul_of_nonneg_left prodLe (show 0 ≤ 1 + 1 / (2 : ℚ)^a (g 0) by positivity)
  exact (lt_irrefl r) (by simpa only [eq] using h.trans_le h')

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  intro A D K hA _hD
  choose B hB using fun k => tupleBound k ((D : ℚ) / A)
  refine ⟨(Finset.range (K+1)).sup B, ?_⟩
  intro a T card balance pos
  let e := T.orderIsoOfFin rfl
  apply le_trans _ (Finset.le_sup (f := B) (Finset.mem_range.mpr (Nat.lt_succ_of_le card)))
  apply hB T.card a (fun i => (e i).val) (fun i => pos _ (e i).property)
  erw [Fintype.prod_equiv e.toEquiv (fun i => 1 + 1 / ((e i).val : ℚ)) (fun p : T => 1 + 1 / (p.val : ℚ)) (fun _ => rfl),
    Finset.prod_finset_coe (fun p : ℕ => 1 + 1 / (p : ℚ)) T]
  have ratio (p : ℕ) (hp : 0 < p) : 1 + 1 / (p : ℚ) = (1 + p) / p := by
    have : (p : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [Finset.prod_congr rfl (fun p hp => ratio p (pos p hp)), Finset.prod_div_distrib]
  have hp : (∏ p ∈ T, (p : ℚ)) ≠ 0 := (Finset.prod_pos fun p hp => by exact_mod_cast pos p hp).ne'
  have ha : (A : ℚ) ≠ 0 := by positivity
  have hb : (A : ℚ) * (2^a + 1) * (∏ p ∈ T, (1 + (p : ℚ))) =
    D * 2^a * (∏ p ∈ T, (p : ℚ)) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
        Nat.cast_prod] using congrArg (fun z : ℕ => (z : ℚ)) balance
  field_simp
  linarith only [hb]
