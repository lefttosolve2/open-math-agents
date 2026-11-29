import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2.H2
-- Credit: @dogaozden
-- The 2-factor exceeds 1 and the other two factors are at least 1, so their product is below 2,
-- hence so is the S-factor; clearing the denominators prod_S p gives the integer inequality.

theorem ocq_one_le_prod (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (1 : ℚ) ≤ ∏ i ∈ s, (1 + f i) := by
  have h := Finset.prod_le_prod (s := s) (f := fun _ => (1 : ℚ)) (g := fun i => 1 + f i)
    (fun _ _ => zero_le_one) (fun i hi => by have := hf i hi; linarith)
  simpa using h

theorem ocq_aux (A B C : ℚ) (hA : 1 < A) (hB : 1 ≤ B) (hC : 1 ≤ C) (h : A * B * C = 2) :
    B * C < 2 ∧ C < 2 := by
  have hBC : 1 ≤ B * C := by nlinarith
  have h1 : 1 * (B * C) < A * (B * C) := mul_lt_mul_of_pos_right hA (by linarith)
  have h2 : A * (B * C) = 2 := by rw [← h]; ring
  refine ⟨by linarith, ?_⟩
  have h3 : C ≤ B * C := by nlinarith
  linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H2 := by
  intro n hn S R ha h
  have hA : (1 : ℚ) < 1 + ((2 : ℚ) ^ n.factorization 2)⁻¹ := by
    have : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
    linarith
  have hB := ocq_one_le_prod R (fun q => ((q : ℚ) ^ n.factorization q)⁻¹) (fun _ _ => by positivity)
  have hC := ocq_one_le_prod S (fun p => (p : ℚ)⁻¹) (fun _ _ => by positivity)
  obtain ⟨h1, h2⟩ := ocq_aux _ _ _ hA hB hC h
  refine ⟨h1, h2, ?_⟩
  have hpos : ∀ p ∈ S, (p : ℚ) ≠ 0 := by
    intro p hp
    have hp' : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp').ne_zero
  have hP : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := by
    apply Finset.prod_pos
    intro p hp
    have hp' : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp').pos
  have e : (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) = (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) * ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [add_mul, one_mul, inv_mul_cancel₀ (hpos p hp)]
    push_cast
    ring
  have key : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    push_cast
    push_cast at e
    rw [e]
    nlinarith
  exact_mod_cast key
