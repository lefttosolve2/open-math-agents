import OMAStatements.S_mo_100146
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_100146 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_100146.main := by
  constructor
  · intro G _ g hg hz
    let i := LinearMap.toSpanSingleton ℤ G g
    have hi : Function.Injective i := by
      apply (injective_iff_map_eq_zero i).mpr
      intro n hn
      change n • g = 0 at hn
      have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn
      simpa [hg] using hd
    obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℚ).extension_property i hi
      (LinearMap.toSpanSingleton ℤ ℚ 1)
    have hfg : f g = 1 := by
      have h := DFunLike.congr_fun hf 1
      simpa [i] using h
    have h := congrArg (LinearMap.mul' ℤ ℚ ∘ₗ TensorProduct.map f f) hz
    simpa [hfg] using h
  · have h2 : (2 : ℤ) • (1 : ZMod 4) = 2 := by decide
    have h4 : (4 : ℤ) • (1 : ZMod 4) = 0 := by decide
    calc
      (2 : ZMod 4) ⊗ₜ[ℤ] (2 : ZMod 4) =
          ((2 : ℤ) • (1 : ZMod 4)) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ZMod 4)) := by rw [h2]
      _ = (4 : ℤ) • ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 4)) := by
        rw [smul_tmul_smul]
        rfl
      _ = 0 := by rw [smul_tmul', h4, zero_tmul]
