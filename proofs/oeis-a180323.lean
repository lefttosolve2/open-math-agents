import OMAStatements.S_oeis_a180323
import Mathlib

namespace OMA.A180323proof
open OMA.S_oeis_a180323

theorem thm : type_of% @OMA.S_oeis_a180323.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [A, B, C, pow_succ] <;> norm_num
  · intro h; have := congrArg Zsqrtd.re h; simp [A] at this
  · intro h; have := congrArg Zsqrtd.re h; simp [B] at this
  · intro h; have := congrArg Zsqrtd.re h; simp [C] at this

end OMA.A180323proof

theorem OMA.solution : type_of% @OMA.S_oeis_a180323.main := OMA.A180323proof.thm
