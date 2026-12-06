import OMAStatements.S_mo_77463
import Mathlib.Tactic

open OMA.S_mo_77463
open scoped BigOperators
open AddChar

private theorem dft_convolution (n : ℕ) [NeZero n] (a b : ZMod n → ℂ)
    (k : ZMod n) :
    ZMod.dft (fun t => ∑ s : ZMod n, a s * b (t - s)) k =
      ZMod.dft a k * ZMod.dft b k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  symm
  refine Fintype.sum_equiv (Equiv.addLeft s) _ _ ?_
  intro t
  change ZMod.stdAddChar (-(s * k)) * a s * (ZMod.stdAddChar (-(t * k)) * b t) =
    ZMod.stdAddChar (-((s+t) * k)) * (a s * b (s+t-s))
  rw [add_sub_cancel_left]
  have h : ZMod.stdAddChar (-((s + t) * k)) =
      ZMod.stdAddChar (-(s * k)) * ZMod.stdAddChar (-(t * k)) := by
    rw [← map_add_eq_mul]
    congr 1
    ring
  rw [h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_77463.main := by
  intro n r s hn a b
  constructor
  · funext ij uv
    simp [spectrum2, timeOuter, frequencyKronecker, OMA.S_mo_77463.spectrum, ZMod.dft_const_mul,
      ZMod.dft_mul_const]
  · funext ij k
    exact dft_convolution n (a ij.1) (b ij.2) k
