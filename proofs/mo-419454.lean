import OMAStatements.S_mo_419454
import Mathlib

open OMA.S_mo_419454

theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  have hn : Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) = 13 := by
    simp [Zsqrtd.norm]
  have h1 : Zsqrtd.norm (1 : GaussianInt) = 1 := Zsqrtd.norm_one
  refine ⟨?_, hn, ?_⟩
  · unfold I
    rw [Ideal.mem_span_singleton]
    have : (⟨2, 3⟩ : GaussianInt) - 1 = ⟨1, 3⟩ := by
      ext <;> simp
    rw [this]
  · unfold I
    rw [Ideal.mem_span_singleton, hn, h1]
    rintro ⟨c, hc⟩
    have h12 : ((13 : ℤ) : GaussianInt) - ((1 : ℤ) : GaussianInt) = ((12 : ℤ) : GaussianInt) := by
      push_cast; norm_num
    rw [h12] at hc
    have := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast] at this
    have h10 : Zsqrtd.norm (⟨1, 3⟩ : GaussianInt) = 10 := by
      simp [Zsqrtd.norm]
    rw [h10] at this
    omega
