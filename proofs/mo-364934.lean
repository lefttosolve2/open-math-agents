import OMAStatements.S_mo_364934
import Mathlib

open Filter OMA.S_mo_364934

private theorem point_eq_iff (u : Ultrafilter ℕ) (x y : ℕ → ℕ) :
    point u x = point u y ↔ x =ᶠ[(u : Filter ℕ)] y :=
  ⟨Quotient.exact, @Quotient.sound _ (seqSetoid u) _ _⟩

theorem OMA.solution : type_of% @OMA.S_mo_364934.main := by
  classical
  intro u hu
  refine ⟨?_, ?_, ⟨point u id, ?_⟩⟩
  · intro x y
    by_cases h : point u x = point u y
    · have he := (point_eq_iff u x y).mp h
      rw [show discreteDist (point u x) (point u y) = 0 by simp [discreteDist, h]]
      exact tendsto_const_nhds.congr' (he.mono fun n hn => by simp [discreteDist, hn])
    · have hn : ∀ᶠ n in (u : Filter ℕ), x n ≠ y n := by
        have he : ¬ x =ᶠ[(u : Filter ℕ)] y := fun hy => h ((point_eq_iff u x y).mpr hy)
        exact u.eventually_not.2 he
      rw [show discreteDist (point u x) (point u y) = 1 by simp [discreteDist, h]]
      exact tendsto_const_nhds.congr' (hn.mono fun n hn' => by simp [discreteDist, hn'])
  · intro a b
    have he : point u (fun _ => a) = point u (fun _ => b) ↔ a = b := by
      rw [point_eq_iff]
      exact eventually_const
    simp [discreteDist, he]
  · intro a
    have hne : point u id ≠ point u (fun _ => a) := by
      intro heq
      have he := (point_eq_iff u id (fun _ => a)).mp heq
      have hn := le_cofinite_iff_eventually_ne.mp hu a
      exact ((he.and hn).exists.elim fun _ h => h.2 h.1)
    simp [discreteDist, hne]
