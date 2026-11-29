import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1
-- Credit: @ChristFollower873461
-- H1 := ∀ (a c σ : ℕ) (S : Finset ℕ),     (∀ p ∈ S, p.Prime ∧ Odd p) →     ((2^a+1)*σ)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p) →     ∀ p ∈ S, p ∣ 2^a+1 ∨ p ∣ σ ∨ ∃ t ∈ S, p < t ∧ p ∣ 1+t

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1.H1 := by
  intro a c σ S hp hbal p hS
  have hpr := (hp p hS).1
  have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hS) (2*(2^a*c))
  change p ∣ (2*(2^a*c))*(∏ v ∈ S, v) at hd
  rw [← hbal] at hd
  rcases hpr.dvd_mul.mp hd with h | h
  · exact (hpr.dvd_mul.mp h).elim Or.inl (fun h => Or.inr (Or.inl h))
  obtain ⟨t,ht,hd⟩ := (hpr.prime.dvd_finsetProd_iff _).mp h
  refine Or.inr (Or.inr ⟨t,ht,?_,hd⟩)
  have hle := Nat.le_of_dvd (by omega : 0 < 1+t) hd
  have hne : p ≠ t := by
    rintro rfl
    exact hpr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr hd)
  obtain ⟨k,hk⟩ := (hp p hS).2
  obtain ⟨j,hj⟩ := (hp t ht).2
  omega
