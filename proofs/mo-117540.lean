import OMAStatements.S_mo_117540
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, hinv, hsmooth⟩
  have hmono : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)
  have hbot : Filter.Tendsto (fun x : ℝ => x ^ 3) Filter.atBot Filter.atBot := by
    have := Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_pow_atTop (α := ℝ) (n := 3) three_ne_zero).comp Filter.tendsto_neg_atBot_atTop)
    refine this.congr fun x => ?_
    simp only [Function.comp_apply]; ring
  have hsurj : Function.Surjective (fun x : ℝ => x ^ 3) :=
    (continuous_pow 3).surjective (Filter.tendsto_pow_atTop three_ne_zero) hbot
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) hmono hsurj
  let h : ℝ ≃ₜ ℝ := e.toHomeomorph
  have hfun : (⇑((⟨h, h.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ)) : ℝ → ℝ) =
      fun x => x ^ 3 := by
    funext x; rfl
  have h1 := hinv (ContinuousMap.id ℝ) h
  have h2 := hsmooth (ContinuousMap.id ℝ) contDiff_id
  have h3 := hsmooth ((⟨h, h.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ))
    (by rw [hfun]; exact contDiff_id.pow 3)
  rw [hfun] at h3
  have hid : P (ContinuousMap.id ℝ) := h2.mpr (fun x => by simp)
  have := h3.mp (h1.mpr hid) 0
  simp at this
