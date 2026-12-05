import OMAStatements.S_mo_485601
import Mathlib
open scoped RealInnerProductSpace
 theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by
  intro V _ _ _ d hdd
  dsimp only
  have dd (x : V) : d (d x) = 0 := by
    simpa using LinearMap.congr_fun hdd x
  have harmonic (x : V) : (d.comp d.adjoint + d.adjoint.comp d) x = 0 ↔ d x = 0 ∧ d.adjoint x = 0 := by
    constructor
    · intro hx
      have e : inner ℝ (d.adjoint x) (d.adjoint x) + inner ℝ (d x) (d x) = 0 := by
        calc
          _ = inner ℝ x (d (d.adjoint x)) + inner ℝ x (d.adjoint (d x)) := by
            rw [LinearMap.adjoint_inner_left d (d.adjoint x) x,
              LinearMap.adjoint_inner_right d x (d x)]
          _ = inner ℝ x ((d.comp d.adjoint + d.adjoint.comp d) x) := by
            simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_right]
          _ = 0 := by rw [hx, inner_zero_right]
      have a := @real_inner_self_nonneg V _ _ (d x)
      have b := @real_inner_self_nonneg V _ _ (d.adjoint x)
      constructor
      · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        linarith
      · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        linarith
    · rintro ⟨h, h'⟩
      simp [LinearMap.comp_apply, h, h']
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp [LinearMap.comp_apply, dd]
  · intro z hz
    simp [LinearMap.comp_apply, hz]
  · intro z hz
    obtain ⟨a, ha, h, hh, he⟩ := (LinearMap.range d).exists_add_mem_mem_orthogonal z
    obtain ⟨y, rfl⟩ := ha
    have dh : d h = 0 := by
      have := congrArg d he
      simp only [map_add, dd, zero_add, hz] at this
      exact this.symm
    have ah : d.adjoint h = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [LinearMap.adjoint_inner_left]
      exact ((Submodule.mem_orthogonal' _ _).mp hh) _ ⟨d.adjoint h, rfl⟩
    refine ⟨h, ⟨(harmonic h).mpr ⟨dh, ah⟩, y, ?_⟩, ?_⟩
    · simpa [add_comm] using he
    · rintro k ⟨hk, w, hw⟩
      obtain ⟨dk, ak⟩ := (harmonic k).mp hk
      have diff : k - h = d (y-w) := by
        rw [map_sub]
        have e : d y + h = k + d w := he.symm.trans hw
        exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using e.symm)
      have adj : d.adjoint (k-h) = 0 := by simp [ak, ah]
      have zero : k-h = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        calc
          inner ℝ (k-h) (k-h) = inner ℝ (k-h) (d (y-w)) := by rw [← diff]
          _ = inner ℝ (d.adjoint (k-h)) (y-w) := (LinearMap.adjoint_inner_left d _ _).symm
          _ = 0 := by rw [adj, inner_zero_left]
      exact sub_eq_zero.mp zero
