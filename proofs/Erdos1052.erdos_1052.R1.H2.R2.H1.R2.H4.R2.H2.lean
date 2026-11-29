import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2
-- Credit: @stephentaylor-com
--
-- Proof. Write t = 2^-a > 0, X = prod over R and Y = prod over S. Every factor is at least 1, so
-- X, Y ≥ 1, and (1 + t) X Y = 2 gives X Y < 2, hence Y ≤ X Y < 2. Finally prod (1 + p) equals
-- (prod p) * Y over S, which is less than 2 * prod p.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2.H2 := by
  intro n hn S R ha h
  have ht : (0 : ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hX : (1 : ℚ) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) := by
    calc (1 : ℚ) = ∏ _q ∈ R, (1 : ℚ) := by simp
      _ ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun q _ => by
          have : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
          linarith)
  have hY : (1 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    calc (1 : ℚ) = ∏ _p ∈ S, (1 : ℚ) := by simp
      _ ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by
          have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
          linarith)
  set X := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) with hXdef
  set Y := ∏ p ∈ S, (1 + (p : ℚ)⁻¹) with hYdef
  set t := ((2 : ℚ) ^ padicValNat 2 n)⁻¹ with htdef
  have hXY : X * Y < 2 := by nlinarith [mul_le_mul hX hY zero_le_one (by linarith)]
  have hY2 : Y < 2 := by nlinarith
  have hprod_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      exact_mod_cast this)
  have hcast : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) = (∏ p ∈ S, (p : ℚ)) * Y := by
    push_cast
    rw [hYdef, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp0 : (p : ℚ) ≠ 0 := by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      exact_mod_cast this.ne'
    rw [mul_add, mul_one, mul_inv_cancel₀ hp0]
    ring
  refine ⟨hXY, hY2, ?_⟩
  have hlt : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    rw [hcast]
    push_cast
    nlinarith
  exact_mod_cast hlt
