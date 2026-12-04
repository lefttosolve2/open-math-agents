import OMAStatements.S_mo_364934
import Mathlib

/-!
Two classes are equal exactly when the sequences agree along the ultrafilter. If they agree, the
termwise distance is eventually 0, and otherwise, the filter being an ultrafilter, it is
eventually 1. Constant sequences with different values never agree, and the identity sequence
agrees with no constant sequence because the ultrafilter is finer than the cofinite filter.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364934.main := by
  intro u hu
  have hd0 : ∀ {α : Type} (x y : α), x = y → OMA.S_mo_364934.discreteDist x y = 0 := by
    intro α x y h
    unfold OMA.S_mo_364934.discreteDist
    exact if_pos h
  have hd1 : ∀ {α : Type} (x y : α), x ≠ y → OMA.S_mo_364934.discreteDist x y = 1 := by
    intro α x y h
    unfold OMA.S_mo_364934.discreteDist
    exact if_neg h
  have hsound : ∀ x y : ℕ → ℕ, x =ᶠ[(u : Filter ℕ)] y →
      OMA.S_mo_364934.point u x = OMA.S_mo_364934.point u y :=
    fun x y h => Quotient.sound h
  have hexact : ∀ x y : ℕ → ℕ, OMA.S_mo_364934.point u x = OMA.S_mo_364934.point u y →
      x =ᶠ[(u : Filter ℕ)] y :=
    fun x y h => Quotient.exact h
  refine ⟨fun x y => ?_, fun a b => ?_, ?_⟩
  · by_cases h : x =ᶠ[(u : Filter ℕ)] y
    · rw [hd0 _ _ (hsound x y h)]
      exact Filter.Tendsto.congr'
        (Filter.Eventually.mono h fun n hn => (hd0 (x n) (y n) hn).symm) tendsto_const_nhds
    · have h' : ∀ᶠ n in (u : Filter ℕ), ¬ x n = y n := Ultrafilter.eventually_not.mpr h
      rw [hd1 _ _ (fun he => h (hexact x y he))]
      exact Filter.Tendsto.congr'
        (Filter.Eventually.mono h' fun n hn => (hd1 (x n) (y n) hn).symm) tendsto_const_nhds
  · by_cases hab : a = b
    · rw [hd0 _ _ (congrArg (fun c : ℕ => OMA.S_mo_364934.point u (fun _ => c)) hab),
        hd0 a b hab]
    · have hne : OMA.S_mo_364934.point u (fun _ => a) ≠ OMA.S_mo_364934.point u (fun _ => b) := by
        intro he
        obtain ⟨n, hn⟩ := Filter.Eventually.exists (hexact _ _ he)
        exact hab hn
      rw [hd1 _ _ hne, hd1 a b hab]
  · refine ⟨OMA.S_mo_364934.point u id, fun a => hd1 _ _ fun he => ?_⟩
    have h1 : ∀ᶠ n in (u : Filter ℕ), id n = a := hexact _ _ he
    have h2 : ∀ᶠ n in (u : Filter ℕ), n ≠ a :=
      Filter.Eventually.filter_mono hu (Filter.eventually_cofinite_ne a)
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact hn2 hn1
