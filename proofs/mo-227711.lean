import OMAStatements.S_mo_227711
import Mathlib

open OMA.S_mo_227711 in
theorem OMA.aux227711a : ∀ v ∈ signs 5, ∀ w ∈ signs 5,
    (!![1, 1, 1, -1, -1; 1, 1, -1, 1, -1; 1, -1, 1, 1, -1; 1, -1, -1, -1, 1; -1, 1, 1, 1, -1] : Matrix (Fin 5) (Fin 5) ℤ).mulVec v =
    (!![1, 1, 1, -1, -1; 1, 1, -1, 1, -1; 1, -1, 1, 1, -1; 1, -1, -1, -1, 1; -1, 1, 1, 1, -1] : Matrix (Fin 5) (Fin 5) ℤ).mulVec w → v = w := by
  decide

open OMA.S_mo_227711 in
theorem OMA.aux227711b {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hinj : ∀ v ∈ signs n, ∀ w ∈ signs n, M.mulVec v = M.mulVec w → v = w) :
    entropy M = n := by
  have hcard : (signs n).card = 2 ^ n := by
    unfold signs
    rw [Fintype.card_piFinset]
    simp
  have himg : ((signs n).image M.mulVec).card = 2 ^ n := by
    rw [Finset.card_image_of_injOn (fun v hv w hw h => hinj v hv w hw h), hcard]
  have hp : ∀ y ∈ (signs n).image M.mulVec, prob M y = 1 / 2 ^ n := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    unfold prob
    have : ((signs n).filter fun w => M.mulVec w = M.mulVec v).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨v, ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, h⟩
        exact hinj w hw v hv h
      · rintro rfl
        exact ⟨hv, rfl⟩
    rw [this]
    simp
  unfold entropy
  rw [Finset.sum_congr rfl (fun y hy => by rw [hp y hy]), Finset.sum_const, himg]
  rw [nsmul_eq_mul, one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  field_simp

open OMA.S_mo_227711 in
theorem OMA.solution : type_of% @OMA.S_mo_227711.main := by
  refine ⟨?_, ?_⟩
  · intro n M _ hdet
    apply OMA.aux227711b
    intro v _ w _ h
    have key : ∀ u : Fin n → ℤ, M.adjugate.mulVec (M.mulVec u) = M.det • u := by
      intro u
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : M.det • v = M.det • w := by rw [← key, ← key, h]
    exact smul_right_injective _ hdet h2
  · refine ⟨!![1, 1, 1, -1, -1; 1, 1, -1, 1, -1; 1, -1, 1, 1, -1; 1, -1, -1, -1, 1; -1, 1, 1, 1, -1],
      ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨![1, 1, 1, 1, 2], by decide, by decide⟩
    · exact_mod_cast OMA.aux227711b _ OMA.aux227711a

