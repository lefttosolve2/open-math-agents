import OMAStatements.S_mo_383422
import Mathlib
open OMA.S_mo_383422

theorem OMA.solution : type_of% @OMA.S_mo_383422.main := by
  have conn {A : Type} [TopologicalSpace A] [PathConnectedSpace A] (f : A → V) (h : Continuous f) :
      IsPathConnected (Set.range f) := by simpa using isPathConnected_univ.image h
  refine ⟨fun a b => ⟨⟨(1, b, 0), by simp [fib, F]⟩, (1, b + 1, 0), by simp [F]⟩,
    fun a b hab p hp => by by_contra! hn; simp_all [fib, F], fun a b => ?_,
    ⟨⟨(0, 1, 0), by simp [fib, F], one_ne_zero⟩, fun p hp => by simp [F, fib, hp, mul_comm]⟩⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [show fib 0 0 = Set.range (fun q : ℂ × ℂ => ((0 : ℂ), q.1, q.2)) ∪ Set.range (fun q : ℂ × ℂ => (q.1, (0 : ℂ), q.2)) by
        ext ⟨y, w, z⟩; simp [fib, F, Prod.ext_iff]; tauto]
      exact (conn _ (by fun_prop)).union (conn _ (by fun_prop)) ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ))
      rw [show fib 0 b = Set.range (fun q : ({0}ᶜ : Set ℂ) × ℂ => (q.1.1, b / q.1.1 ^ 2, q.2)) by
        ext ⟨y, w, z⟩
        refine ⟨fun h => ?_, ?_⟩
        · have hy : y ≠ 0 := by rintro rfl; simp_all [fib, F]
          exact ⟨(⟨y, hy⟩, z), by simp [fib, F] at h; simp [← h, hy]⟩
        · rintro ⟨⟨⟨t, ht : t ≠ 0⟩, s⟩, e⟩
          simp_all [← e, fib, F]
          field_simp]
      exact conn _ (by fun_prop (disch := exact fun q => pow_ne_zero _ q.1.2))
  · rw [show fib a b = Set.range (fun q : ℂ × ℂ => (q.1, q.2, (b - q.1 ^ 2 * q.2) / a)) by
      ext ⟨y, w, z⟩
      refine ⟨fun h => ⟨(y, w), ?_⟩, ?_⟩
      · simp [← show _ = b from h, F, ha]
      · rintro ⟨⟨t, u⟩, e⟩
        simp [← e, fib, F]; field_simp; ring]
    exact conn _ (by fun_prop)
