import OMAStatements.S_mo_226067

open Filter Topology

namespace OMA.B5226067

lemma chi_two (χ : DirichletCharacter ℂ 4) : χ 2 = 0 := by
  haveI : Fact (1 < 4) := ⟨by norm_num⟩
  have h : χ 2 * χ 2 = 0 := by
    rw [← map_mul]
    have : (2 : ZMod 4) * 2 = 0 := by decide
    rw [this, MulChar.map_zero]
  exact mul_self_eq_zero.mp h

lemma chi_odd (χ : DirichletCharacter ℂ 4) (h : χ (-1) = -1) (i : ℕ) :
    χ ((2 * i + 1 : ℕ) : ZMod 4) = (-1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : ((2 * (i + 1) + 1 : ℕ) : ZMod 4) = (-1) * ((2 * i + 1 : ℕ) : ZMod 4) := by
      push_cast
      have : (4 : ZMod 4) = 0 := by decide
      linear_combination (i + 1 : ZMod 4) * this
    rw [e, map_mul, h, ih]
    ring

lemma chi_even (χ : DirichletCharacter ℂ 4) (i : ℕ) :
    χ ((2 * i : ℕ) : ZMod 4) = 0 := by
  have : ((2 * i : ℕ) : ZMod 4) = 2 * (i : ZMod 4) := by push_cast; rfl
  rw [this, map_mul, chi_two, zero_mul]

noncomputable def S (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * i + 1)

lemma partial_even (χ : DirichletCharacter ℂ 4) (h : χ (-1) = -1) (k : ℕ) :
    OMA.S_mo_226067.partialL χ (2 * k) = ((S k : ℝ) : ℂ) := by
  induction k with
  | zero => simp [OMA.S_mo_226067.partialL, S]
  | succ k ih =>
    unfold OMA.S_mo_226067.partialL at ih ⊢
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, chi_even χ k, chi_odd χ h k]
    simp only [S, Finset.sum_range_succ]
    push_cast
    simp

lemma partial_odd (χ : DirichletCharacter ℂ 4) (h : χ (-1) = -1) (k : ℕ) :
    OMA.S_mo_226067.partialL χ (2 * k + 1) = ((S k : ℝ) : ℂ) := by
  have := partial_even χ h k
  unfold OMA.S_mo_226067.partialL at this ⊢
  rw [Finset.sum_range_succ, this, chi_even χ k]
  simp

lemma partial_eq (χ : DirichletCharacter ℂ 4) (h : χ (-1) = -1) (N : ℕ) :
    OMA.S_mo_226067.partialL χ N = ((S (N / 2) : ℝ) : ℂ) := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rw [partial_even χ h]; congr 3; omega
  · rw [partial_odd χ h]; congr 3; omega

lemma tends (χ : DirichletCharacter ℂ 4) (h : χ (-1) = -1) :
    Tendsto (OMA.S_mo_226067.partialL χ) atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
  have h1 : Tendsto S atTop (𝓝 (Real.pi / 4)) := by
    exact Real.tendsto_sum_pi_div_four
  have h2 : Tendsto (fun N : ℕ => S (N / 2)) atTop (𝓝 (Real.pi / 4)) :=
    h1.comp (Nat.tendsto_div_const_atTop (by norm_num))
  have h3 := (Complex.continuous_ofReal.tendsto _).comp h2
  have : OMA.S_mo_226067.partialL χ = (fun N : ℕ => ((S (N / 2) : ℝ) : ℂ)) := by
    funext N; exact partial_eq χ h N
  rw [this]
  exact h3

end OMA.B5226067

theorem OMA.solution : type_of% @OMA.S_mo_226067.main := by
  intro χ h
  refine ⟨OMA.B5226067.tends χ h, fun hc => ?_⟩
  have e := tendsto_nhds_unique (OMA.B5226067.tends χ h) hc
  have e' : Real.pi / 4 = Real.pi / (2 * Real.sqrt 2) := by exact_mod_cast e
  have hp := Real.pi_pos
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp at e'
  nlinarith
