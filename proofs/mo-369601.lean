import OMAStatements.S_mo_369601
open OMA.S_mo_369601
namespace OMAAux_S_mo_369601

theorem main_aux : ¬ (∀ (n : ℕ), 0 < n → ∀ (a b : Fin n → Fin n),
    (∀ i j, a i = a j → b i = b j → i = j) →
    ∃ c : ℚ, young a b * young a b = c • young a b) := by
  intro h
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → Fin 4, a = ![0,0,1,1] := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → Fin 4, b = ![0,1,0,2] := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := h 4 (by norm_num) a b (by rw [ha, hb]; decide)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Equiv.Perm (Fin 4)), S = Finset.univ.filter (fun g => ∀ i, a (g i) = a i) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Equiv.Perm (Fin 4)), T = Finset.univ.filter (fun g => ∀ i, b (g i) = b i) := ⟨_, rfl⟩
  have key : young a b = ∑ p ∈ S ×ˢ T, MonoidAlgebra.single (p.1 * p.2) ((((Equiv.Perm.sign p.2 : ℤˣ) : ℤ)) : ℚ) := by
    unfold young
    rw [← hS, ← hT, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [MonoidAlgebra.single_mul_single, one_mul]
  have h1 : ∀ k, (young a b).coeff k
      = (((∑ p ∈ S ×ˢ T, if p.1 * p.2 = k then ((Equiv.Perm.sign p.2 : ℤˣ) : ℤ) else 0) : ℤ) : ℚ) := by
    intro k
    rw [key, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, apply_ite (fun z : ℤ => (z:ℚ)), Int.cast_zero]
  have h2 : ∀ k, (young a b * young a b).coeff k
      = (((∑ p ∈ S ×ˢ T, ∑ q ∈ S ×ˢ T, if p.1 * p.2 * (q.1 * q.2) = k then
          ((Equiv.Perm.sign p.2 : ℤˣ) : ℤ) * ((Equiv.Perm.sign q.2 : ℤˣ) : ℤ) else 0) : ℤ) : ℚ) := by
    intro k
    rw [key, Finset.sum_mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      apply_ite (fun z : ℤ => (z:ℚ)), Int.cast_zero, Int.cast_mul]
  obtain ⟨k, hk⟩ : ∃ k : Equiv.Perm (Fin 4), k = Equiv.swap 0 3 * Equiv.swap 1 2 := ⟨_, rfl⟩
  have e1 : (∑ p ∈ S ×ˢ T, if p.1 * p.2 = k then ((Equiv.Perm.sign p.2 : ℤˣ) : ℤ) else 0) = 0 := by
    rw [hS, hT, ha, hb, hk]; decide
  have e2 : (∑ p ∈ S ×ˢ T, ∑ q ∈ S ×ˢ T, if p.1 * p.2 * (q.1 * q.2) = k then
      ((Equiv.Perm.sign p.2 : ℤˣ) : ℤ) * ((Equiv.Perm.sign q.2 : ℤˣ) : ℤ) else 0) = 1 := by
    rw [hS, hT, ha, hb, hk]; decide
  have h3 := congrArg (fun z => z.coeff k) hc
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply] at h3
  rw [h1, h2, e1, e2] at h3
  simp at h3
end OMAAux_S_mo_369601

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369601.main) := by exact @OMAAux_S_mo_369601.main_aux
