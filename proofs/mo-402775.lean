import OMAStatements.S_mo_402775
import Mathlib

open scoped BigOperators
open OMA.S_mo_402775

theorem OMA.solution : type_of% @OMA.S_mo_402775.main := by
  constructor
  · intro G M _ _ S
    constructor
    · intro g hg x hx
      exact (hg x).mpr hx
    constructor
    · intro H hH g hg x
      constructor
      · intro hx
        have hi := hH g⁻¹ (H.inv_mem hg) (g • x) hx
        simpa [smul_smul] using hi
      · intro hx
        exact hH g hg x hx
    · constructor
      · rintro ⟨H, hpres, hcov⟩
        intro x hx y hy
        obtain ⟨g, hg, hxy⟩ := hcov x hx y hy
        have gst : g ∈ setStabilizer S := by
          intro z
          constructor
          · intro hz
            have hi := hpres g⁻¹ (H.inv_mem hg) (g • z) hz
            simpa [smul_smul] using hi
          · intro hz
            exact hpres g hg z hz
        exact ⟨g, gst, hxy⟩
      · intro hcov
        exact ⟨setStabilizer S, (by
          intro g hg x hx
          exact (hg x).mpr hx), hcov⟩
  constructor
  · intro G M N _ _ _ h f hf b
    let H : Subgroup G :=
      { carrier := {g | g • b = b}
        one_mem' := by simp
        mul_mem' := by
          intro a c ha hc
          change (a * c) • b = b
          change a • b = b at ha
          change c • b = b at hc
          rw [mul_smul, hc, ha]
        inv_mem' := by
          intro a ha
          change a • b = b at ha
          change a⁻¹ • b = b
          have hh := congrArg (fun z => a⁻¹ • z) ha
          simpa [smul_smul] using hh.symm }
    refine ⟨H, ?_, ?_⟩
    · intro g hg x hx
      change f x = b at hx
      change f (g • x) = b
      rw [hf, hx, hg]
    · intro x hx y hy
      obtain ⟨g, hgy⟩ := h x y
      refine ⟨g, ?_, hgy⟩
      change g • b = b
      have he := hf g x
      rw [hgy] at he
      change f x = b at hx
      change f y = b at hy
      rw [hx, hy] at he
      exact he.symm
  · rintro ⟨H, hp, hc⟩
    obtain ⟨g, hg, hgy⟩ := hc (1 / 2 : ℝ) (by norm_num) (1 / 4 : ℝ) (by norm_num)
    have hgval : g = -(1 / 4 : ℝ) := by linarith
    have hbad := hp g hg (1 / 8 : ℝ) (by norm_num)
    rw [hgval] at hbad
    norm_num at hbad
