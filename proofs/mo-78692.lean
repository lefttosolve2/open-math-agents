import OMAStatements.S_mo_78692
import Mathlib

/-!
Disproof. Take d = 3, n = 2. Given H and points p with H(p) nonzero, let a, c be the first
coordinates of p 0 and p 1, and F = (X0 - a X2)^2 (X0 - c X2), a nonzero cubic form. Its affine
chart (x - a)^2 (x - c) vanishes at both points and is singular along the whole line x = a, so the
singular point p 0 is not isolated, and Listed fails there.
-/

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78692.main) := by
  intro h
  obtain ⟨H, ⟨p, hp⟩, hall⟩ := h 3 2 (by norm_num)
  let F : MvPolynomial (Fin 3) ℂ :=
    (X 0 - C (p 0 0) * X 2) ^ 2 * (X 0 - C (p 1 0) * X 2)
  have hL1 : ∀ a : ℂ, (X 0 - C a * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := fun a =>
    (isHomogeneous_X ℂ 0).sub ((isHomogeneous_X ℂ 2).C_mul a)
  have hF : F.IsHomogeneous 3 := ((hL1 (p 0 0)).pow 2).mul (hL1 (p 1 0))
  have hF0 : F ≠ 0 := by
    intro h0
    have := congrArg (eval ![1, 0, 0]) h0
    simp [F] at this
  have e0 : (Fin.insertNth (α := fun _ => MvPolynomial (Fin 2) ℂ) (2 : Fin 3) 1 X) 0 = X 0 := rfl
  have e2 : (Fin.insertNth (α := fun _ => MvPolynomial (Fin 2) ℂ) (2 : Fin 3) 1 X) 2 = 1 :=
    Fin.insertNth_apply_same _ _ _
  have hP : OMA.S_mo_78692.chart 2 F =
      (X 0 - C (p 0 0)) ^ 2 * (X 0 - C (p 1 0)) := by
    simp only [OMA.S_mo_78692.chart, F, map_mul, map_pow, map_sub, bind₁_X_right, bind₁_C_right,
      e0, e2, mul_one]
  have hS : ∀ z : Fin 2 → ℂ, z 0 = p 0 0 → OMA.S_mo_78692.Singular
      ((X 0 - C (p 0 0)) ^ 2 * (X 0 - C (p 1 0))) z := by
    intro z hz
    refine ⟨by simp [hz], fun i => ?_⟩
    simp [Derivation.leibniz, Derivation.leibniz_pow, hz]
  have hvan : ∀ i, eval (p i) (OMA.S_mo_78692.chart 2 F) = 0 := by
    intro i
    rw [hP]
    fin_cases i <;> simp
  have hL := hall p hp F hF hF0 hvan 2 (p 0) (by rw [hP]; exact hS _ rfl)
  rw [hP] at hL
  have ht : Filter.Tendsto (fun t : ℂ => p 0 + t • (Pi.single 1 1 : Fin 2 → ℂ)) (nhds 0)
      (nhds (p 0)) := by
    have := (show Continuous (fun t : ℂ => p 0 + t • (Pi.single 1 1 : Fin 2 → ℂ)) by
      fun_prop).tendsto 0
    simpa using this
  have h2 := ht.eventually hL.1
  obtain ⟨t, ht1, ht2⟩ :=
    ((h2.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and eventually_mem_nhdsWithin).exists
  have h3 := congrFun (ht1 (hS _ (by simp))) 1
  simp at h3
  exact ht2 h3
