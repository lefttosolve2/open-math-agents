import OMAStatements.S_mo_227711

-- Problem: Finding discrete entropy via differential entropy
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_227711.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS227711

open OMA.S_mo_227711

lemma card_signs (n : ℕ) : (signs n).card = 2 ^ n := by
  have h2 : ({-1, 1} : Finset ℤ).card = 2 := by decide
  unfold signs
  rw [Fintype.card_piFinset]
  simp [h2]

lemma mem_signs {n : ℕ} {v : Fin n → ℤ} (hv : v ∈ signs n) (i : Fin n) :
    v i = -1 ∨ v i = 1 := by
  unfold signs at hv
  have := Fintype.mem_piFinset.mp hv i
  simpa using this

lemma entropy_of_inj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hinj : Set.InjOn M.mulVec (signs n : Set (Fin n → ℤ))) : entropy M = n := by
  have hprob : ∀ y ∈ (signs n).image M.mulVec, prob M y = 1 / 2 ^ n := by
    intro y hy
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hy
    unfold prob
    have hc : (Finset.filter (fun v => M.mulVec v = M.mulVec v0) (signs n)) = {v0} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, he⟩
        exact hinj (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hv0) he
      · rintro rfl
        exact ⟨hv0, rfl⟩
    rw [hc]
    simp
  have hlog : Real.logb 2 (1 / 2 ^ n) = -(n : ℝ) := by
    rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    simp
  have hs : ∑ y ∈ (signs n).image M.mulVec, prob M y * Real.logb 2 (prob M y)
      = ∑ y ∈ (signs n).image M.mulVec, (1 / 2 ^ n : ℝ) * Real.logb 2 (1 / 2 ^ n) :=
    Finset.sum_congr rfl (fun y hy => by rw [hprob y hy])
  unfold entropy
  rw [hs, Finset.sum_const, Finset.card_image_of_injOn hinj, card_signs, hlog, nsmul_eq_mul]
  push_cast
  field_simp

lemma inj_of_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : M.det ≠ 0) :
    Function.Injective M.mulVec := by
  intro v w hvw
  have h0 : M.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero h h0)

def W : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 1, 1, 1, -1; 1, -1, 1, 1, -1; 1, 1, -1, 1, -1; 1, 1, 1, -1, -1; -1, 1, 1, 1, -1]

lemma W_sign : IsSign W := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [W]

lemma W_det : W.det = 0 := by
  refine Matrix.det_zero_of_row_eq (i := 0) (j := 4) (by decide) ?_
  funext j
  fin_cases j <;> rfl

lemma W_inj : Set.InjOn W.mulVec (signs 5 : Set (Fin 5 → ℤ)) := by
  intro v hv w hw he
  have a0 := mem_signs (Finset.mem_coe.mp hv) 0
  have a4 := mem_signs (Finset.mem_coe.mp hv) 4
  have b0 := mem_signs (Finset.mem_coe.mp hw) 0
  have b4 := mem_signs (Finset.mem_coe.mp hw) 4
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  have e2 := congrFun he 2
  have e3 := congrFun he 3
  simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at e0 e1 e2 e3
  have h0 : v 0 = w 0 := by omega
  have h1 : v 1 = w 1 := by omega
  have h2 : v 2 = w 2 := by omega
  have h3 : v 3 = w 3 := by omega
  have h4 : v 4 = w 4 := by omega
  funext i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4

end LTS227711

theorem OMA.solution : type_of% @OMA.S_mo_227711.main := by
  refine ⟨fun n M _ hdet => ?_, LTS227711.W, LTS227711.W_sign, LTS227711.W_det, ?_⟩
  · exact LTS227711.entropy_of_inj M ((LTS227711.inj_of_det M hdet).injOn)
  · exact_mod_cast LTS227711.entropy_of_inj LTS227711.W LTS227711.W_inj
