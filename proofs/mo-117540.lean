import OMAStatements.S_mo_117540
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, h1, h2⟩
  have h3 : Odd 3 := ⟨1, by norm_num⟩
  have hmono : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow h3
  have hsurj : Function.Surjective (fun x : ℝ => x ^ 3) := by
    intro y
    rcases le_total 0 y with hy | hy
    · exact ⟨y ^ (((3 : ℕ) : ℝ)⁻¹), Real.rpow_inv_natCast_pow hy (by norm_num)⟩
    · refine ⟨-((-y) ^ (((3 : ℕ) : ℝ)⁻¹)), ?_⟩
      show (-((-y) ^ (((3 : ℕ) : ℝ)⁻¹))) ^ 3 = y
      rw [h3.neg_pow, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]
      ring
  let h : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective _ hmono hsurj).toHomeomorph
  have hid : P (ContinuousMap.id ℝ) := by
    refine (h2 (ContinuousMap.id ℝ) ?_).2 ?_
    · exact contDiff_id
    · intro x
      have hd : deriv (⇑(ContinuousMap.id ℝ)) x = 1 := by
        show deriv (fun y : ℝ => y) x = 1
        simp
      rw [hd]
      exact one_ne_zero
  have hcomp := (h1 (ContinuousMap.id ℝ) h).2 hid
  have hfun : (⇑((⟨h, h.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ))) =
      fun x : ℝ => x ^ 3 := by
    ext x
    rfl
  have hsm : ContDiff ℝ ⊤ (⇑((⟨h, h.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ))) := by
    rw [hfun]
    exact contDiff_id.pow 3
  have hne := (h2 _ hsm).1 hcomp 0
  rw [hfun] at hne
  simp at hne
