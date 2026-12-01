import OMAStatements.S_mo_457882
import Mathlib

namespace OMA.MO457882

open Matrix

variable {p : ℕ} [Fact p.Prime]

/-- Upper elementary matrix. -/
noncomputable def E (t : ℤ_[p]) : SpecialLinearGroup (Fin 2) ℤ_[p] :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Lower elementary matrix. -/
noncomputable def L (t : ℤ_[p]) : SpecialLinearGroup (Fin 2) ℤ_[p] :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

lemma E_coe (t : ℤ_[p]) : (E t : Matrix (Fin 2) (Fin 2) ℤ_[p]) = !![1, t; 0, 1] := rfl

lemma L_coe (t : ℤ_[p]) : (L t : Matrix (Fin 2) (Fin 2) ℤ_[p]) = !![1, 0; t, 1] := rfl

lemma E_mul (s t : ℤ_[p]) : E s * E t = E (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.coe_mul, E_coe, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma L_mul (s t : ℤ_[p]) : L s * L t = L (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.coe_mul, L_coe, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma E_pow (t : ℤ_[p]) (n : ℕ) : E t ^ n = E ((n : ℤ_[p]) * t) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [E_coe]
  | succ k ih => rw [pow_succ, ih, E_mul]; congr 1; push_cast; ring

lemma L_pow (t : ℤ_[p]) (n : ℕ) : L t ^ n = L ((n : ℤ_[p]) * t) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [L_coe]
  | succ k ih => rw [pow_succ, ih, L_mul]; congr 1; push_cast; ring

lemma exists_inv_card {n : ℕ} (hn : ¬ p ∣ n) : ∃ u : ℤ_[p], (n : ℤ_[p]) * u = 1 := by
  have hp : p.Prime := Fact.out
  have h1 : ‖(n : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  obtain ⟨u, hu⟩ := (PadicInt.isUnit_iff.2 h1)
  exact ⟨((u⁻¹ : (ℤ_[p])ˣ) : ℤ_[p]), by rw [← hu]; simp⟩

section core

variable {H : Type} [Group H] [Finite H] (f : SpecialLinearGroup (Fin 2) ℤ_[p] →* H)
  (hH : ¬ p ∣ Nat.card H)

include hH

lemma f_E (t : ℤ_[p]) : f (E t) = 1 := by
  obtain ⟨u, hu⟩ := exists_inv_card hH
  have : E t = E (u * t) ^ (Nat.card H) := by
    rw [E_pow]; congr 1; rw [← mul_assoc, hu, one_mul]
  rw [this, map_pow, pow_card_eq_one']

lemma f_L (t : ℤ_[p]) : f (L t) = 1 := by
  obtain ⟨u, hu⟩ := exists_inv_card hH
  have : L t = L (u * t) ^ (Nat.card H) := by
    rw [L_pow]; congr 1; rw [← mul_assoc, hu, one_mul]
  rw [this, map_pow, pow_card_eq_one']

lemma f_of_unit (g : SpecialLinearGroup (Fin 2) ℤ_[p]) (hc : IsUnit (g 1 0)) : f g = 1 := by
  obtain ⟨ci, hci⟩ := hc.exists_right_inv
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hg : g = E ((g 0 0 - 1) * ci) * L (g 1 0) * E ((g 1 1 - 1) * ci) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [SpecialLinearGroup.coe_mul, E_coe, L_coe, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (-(g 0 0 - 1)) * hci
    · simp [SpecialLinearGroup.coe_mul, E_coe, L_coe, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (-ci) * hdet - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * ci) * hci
    · simp [SpecialLinearGroup.coe_mul, E_coe, L_coe, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [SpecialLinearGroup.coe_mul, E_coe, L_coe, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (-(g 1 1 - 1)) * hci
  rw [hg, map_mul, map_mul, f_E f hH, f_L f hH, f_E f hH]
  simp

lemma f_all (g : SpecialLinearGroup (Fin 2) ℤ_[p]) : f g = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hu : IsUnit (g 0 0 * g 1 1 + (-(g 0 1) * g 1 0)) := by
    have : g 0 0 * g 1 1 + (-(g 0 1) * g 1 0) = 1 := by linear_combination hdet
    rw [this]; exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
  · -- g 0 0 is a unit: multiply by L 1
    have ha : IsUnit (g 0 0) := isUnit_of_mul_isUnit_left h
    by_cases hc : IsUnit (g 1 0)
    · exact f_of_unit f hH g hc
    · have hc' : IsUnit ((L (1 : ℤ_[p]) * g) 1 0) := by
        have e : (L (1 : ℤ_[p]) * g) 1 0 = g 0 0 + g 1 0 := by
          simp [SpecialLinearGroup.coe_mul, L_coe, Matrix.mul_apply, Fin.sum_univ_two]
        rw [e]
        by_contra hcon
        have hmem : g 0 0 + g 1 0 ∈ IsLocalRing.maximalIdeal ℤ_[p] := hcon
        have hmem2 : g 1 0 ∈ IsLocalRing.maximalIdeal ℤ_[p] := hc
        have : g 0 0 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
          have := Ideal.sub_mem _ hmem hmem2
          simpa using this
        exact this ha
      have h2 := f_of_unit f hH (L (1 : ℤ_[p]) * g) hc'
      rw [map_mul, f_L f hH, one_mul] at h2
      exact h2
  · have hc : IsUnit (g 1 0) := isUnit_of_mul_isUnit_right h
    exact f_of_unit f hH g hc

end core

lemma core_psl (H : Type) [Group H] [Finite H]
    (f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p] →* H)
    (hH : ¬ p ∣ Nat.card H) (x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p]) : f x = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact f_all (f.comp (QuotientGroup.mk' _)) hH g

end OMA.MO457882

open OMA.MO457882 in
theorem OMA.solution : type_of% @OMA.S_mo_457882.main := by
  intro p _
  refine ⟨?_, ?_⟩
  · rintro ⟨H, _, _, f, hf, hH, K, -, hK⟩
    apply hK
    have hsub : Subsingleton H := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      rw [core_psl H f hH x, core_psl H f hH y]
    infer_instance
  · intro N hN hfin hidx
    have hH : ¬ p ∣ Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p] ⧸ N) := hidx
    rw [eq_top_iff]
    intro x _
    have := core_psl _ (QuotientGroup.mk' N) hH x
    exact (QuotientGroup.eq_one_iff x).1 this
