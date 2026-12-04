import OMAReductions.R_Erdos307_erdos_307_R1

/-! Proof of H1 for Erdos307.erdos_307.R1. -/

private lemma sum_inv_eq_div_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, (p : ℚ)⁻¹) =
      ((∑ p ∈ P, ∏ r ∈ P.erase p, r : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) := by
  have hprod_ne : ((∏ p ∈ P, p : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).pos)
    exact_mod_cast hpos.ne'
  rw [eq_div_iff hprod_ne, Finset.sum_mul, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
  have hmul : p * ∏ r ∈ P.erase p, r = ∏ r ∈ P, r := Finset.mul_prod_erase P id hp
  have hmul_q : (p : ℚ) * ((∏ r ∈ P.erase p, r : ℕ) : ℚ) = ((∏ r ∈ P, r : ℕ) : ℚ) := by
    exact_mod_cast hmul
  rw [← hmul_q, inv_mul_cancel_left₀ hp_ne]

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R1.H1 := by
  rintro ⟨P, Q, -, -, hP, hQ, heq⟩
  refine ⟨P, Q, hP, hQ, ?_⟩
  rw [sum_inv_eq_div_prod hP, sum_inv_eq_div_prod hQ, div_mul_div_comm]
  have hPpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hQpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos (fun q hq => (hQ q hq).pos)
  have hden_ne : ((∏ p ∈ P, p : ℕ) : ℚ) * ((∏ q ∈ Q, q : ℕ) : ℚ) ≠ 0 := by
    have : 0 < (∏ p ∈ P, p) * (∏ q ∈ Q, q) := Nat.mul_pos hPpos hQpos
    exact_mod_cast this.ne'
  rw [eq_div_iff hden_ne, one_mul]
  exact_mod_cast heq
