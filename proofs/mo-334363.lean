import OMAStatements.S_mo_334363
import Mathlib

-- Problem: mo-334363
-- Upstream: https://mathoverflow.net/questions/334363
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux334363
open OMA.S_mo_334363

noncomputable def w (η : ℝ) : ℝ := (1 + η ^ 2) ^ 2
noncomputable def w1 (η : ℝ) : ℝ := 4 * η * (1 + η ^ 2)

theorem hw (η : ℝ) : HasDerivAt w (w1 η) η := by
  have h : HasDerivAt w (((2:ℕ):ℝ) * (1 + η ^ 2) ^ (2 - 1) * (((2:ℕ):ℝ) * η ^ (2 - 1))) η :=
    ((hasDerivAt_pow 2 η).const_add 1).pow 2
  exact h.congr_deriv (by unfold w1; norm_num; ring)

theorem hw1 (η : ℝ) : HasDerivAt w1 (4 + 12 * η ^ 2) η := by
  have h : HasDerivAt w1 (4 * 1 * (1 + η ^ 2) + 4 * η * (((2:ℕ):ℝ) * η ^ (2 - 1))) η :=
    ((hasDerivAt_id η).const_mul 4).mul ((hasDerivAt_pow 2 η).const_add 1)
  exact h.congr_deriv (by norm_num; ring)

theorem hD {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (k : ℕ) (hk : k < 4) (η : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f η) η := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv k (by exact_mod_cast hk)) η).hasDerivAt

theorem key {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    deriv (deriv (fun η => w η * iteratedDeriv 2 f η)) = L f := by
  have h1 : deriv (fun η => w η * iteratedDeriv 2 f η) =
      fun η => w1 η * iteratedDeriv 2 f η + w η * iteratedDeriv 3 f η := by
    funext η
    exact ((hw η).mul (hD hf 2 (by norm_num) η)).deriv
  rw [h1]
  funext η
  have h : HasDerivAt (fun η => w1 η * iteratedDeriv 2 f η + w η * iteratedDeriv 3 f η)
      ((4 + 12 * η ^ 2) * iteratedDeriv 2 f η + w1 η * iteratedDeriv 3 f η +
        (w1 η * iteratedDeriv 3 f η + w η * iteratedDeriv 4 f η)) η :=
    ((hw1 η).mul (hD hf 2 (by norm_num) η)).add ((hw η).mul (hD hf 3 (by norm_num) η))
  rw [h.deriv, L, w, w1]; ring

theorem wpos (η : ℝ) : 0 < w η := by unfold w; positivity

theorem part1 (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) :
    (∀ η, L f η = 0) ↔
      ∃ A B : ℝ, ∀ η, iteratedDeriv 2 f η = (A * η + B) / (1 + η ^ 2) ^ 2 := by
  set g := fun η => w η * iteratedDeriv 2 f η with hg
  have hgd : ∀ η, HasDerivAt g (w1 η * iteratedDeriv 2 f η + w η * iteratedDeriv 3 f η) η :=
    fun η => (hw η).mul (hD hf 2 (by norm_num) η)
  have hg' : deriv g = fun η => w1 η * iteratedDeriv 2 f η + w η * iteratedDeriv 3 f η := by
    funext η; exact (hgd η).deriv
  have hg'd : Differentiable ℝ (deriv g) := by
    rw [hg']
    intro η
    exact (((hw1 η).mul (hD hf 2 (by norm_num) η)).add
      ((hw η).mul (hD hf 3 (by norm_num) η))).differentiableAt
  have hgdiff : Differentiable ℝ g := fun η => (hgd η).differentiableAt
  constructor
  · intro hL
    have h2 : ∀ η, deriv (deriv g) η = 0 := by intro η; rw [key hf]; exact hL η
    have hc : ∀ x, deriv g x = deriv g 0 := fun x => is_const_of_deriv_eq_zero hg'd h2 x 0
    set A := deriv g 0
    have hlin : ∀ x, g x - A * x = g 0 - A * 0 := by
      intro x
      refine is_const_of_deriv_eq_zero (f := fun x => g x - A * x) ?_ ?_ x 0
      · exact hgdiff.sub ((differentiable_id).const_mul A)
      · intro y
        have h : HasDerivAt (fun x => g x - A * x) (deriv g y - A * 1) y :=
          (hgdiff y).hasDerivAt.sub ((hasDerivAt_id y).const_mul A)
        rw [h.deriv, hc y]; ring
    refine ⟨A, g 0, fun η => ?_⟩
    have := hlin η
    simp only [mul_zero, sub_zero] at this
    have hw0 := (wpos η).ne'
    rw [eq_div_iff (by unfold w at hw0; exact hw0)]
    have e : g η = w η * iteratedDeriv 2 f η := rfl
    unfold w at e
    linarith
  · rintro ⟨A, B, h⟩
    have hgl : g = fun η => A * η + B := by
      funext η
      simp only [hg, h η]
      have hw0 := (wpos η).ne'
      unfold w at hw0 ⊢
      field_simp
    intro η
    rw [← key hf, ← hg, hgl]
    have : deriv (fun η : ℝ => A * η + B) = fun _ => A := by
      funext x
      have h : HasDerivAt (fun η : ℝ => A * η + B) (A * 1) x :=
        ((hasDerivAt_id x).const_mul A).add_const B
      rw [h.deriv, mul_one]
    rw [this]; simp

noncomputable def f0 (η : ℝ) : ℝ := 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2))

theorem hf0 (η : ℝ) : HasDerivAt f0 (4 / Real.pi / (1 + η ^ 2) ^ 2) η := by
  have hne : (1 + η ^ 2) ≠ 0 := by positivity
  have h : HasDerivAt f0 (2 / Real.pi * (1 / (1 + η ^ 2) +
      (1 * (1 + η ^ 2) - η * (((2:ℕ):ℝ) * η ^ (2 - 1))) / (1 + η ^ 2) ^ 2)) η :=
    ((Real.hasDerivAt_arctan η).add ((hasDerivAt_id η).div
      ((hasDerivAt_pow 2 η).const_add 1) hne)).const_mul (2 / Real.pi)
  refine h.congr_deriv ?_
  have hpi := Real.pi_pos.ne'
  field_simp
  ring

theorem hf1 (η : ℝ) : HasDerivAt (fun η => 4 / Real.pi / (1 + η ^ 2) ^ 2)
    (-16 * η / Real.pi / (1 + η ^ 2) ^ 3) η := by
  have hne : (1 + η ^ 2) ^ 2 ≠ 0 := by positivity
  have h : HasDerivAt (fun η => 4 / Real.pi / (1 + η ^ 2) ^ 2)
      ((0 * (1 + η ^ 2) ^ 2 - 4 / Real.pi * (((2:ℕ):ℝ) * (1 + η ^ 2) ^ (2 - 1) *
        (((2:ℕ):ℝ) * η ^ (2 - 1)))) / ((1 + η ^ 2) ^ 2) ^ 2) η :=
    (hasDerivAt_const η (4 / Real.pi)).div (((hasDerivAt_pow 2 η).const_add 1).pow 2) hne
  refine h.congr_deriv ?_
  have hne1 : (1 + η ^ 2) ≠ 0 := by positivity
  have hpi := Real.pi_pos.ne'
  field_simp
  ring

theorem d2f0 : iteratedDeriv 2 f0 = fun η => -16 * η / Real.pi / (1 + η ^ 2) ^ 3 := by
  have e1 : deriv f0 = fun η => 4 / Real.pi / (1 + η ^ 2) ^ 2 := by
    funext η; exact (hf0 η).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, e1]
  funext η; exact (hf1 η).deriv

theorem cf0 : ContDiff ℝ 4 f0 := by
  unfold f0
  refine contDiff_const.mul (Real.contDiff_arctan.add ?_)
  exact contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) (fun x => by positivity)

end OMA.Aux334363

open OMA.Aux334363 OMA.S_mo_334363 in
theorem OMA.solution : type_of% @OMA.S_mo_334363.main := by
  refine ⟨part1, ?_⟩
  intro hL
  have hL' : ∀ η, L f0 η = 0 := hL
  obtain ⟨A, B, h⟩ := (part1 f0 cf0).1 hL'
  rw [d2f0] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hpi := Real.pi_pos
  norm_num at h0 h1 h2
  field_simp at h1 h2
  rw [← h0] at h1 h2
  nlinarith
