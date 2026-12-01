import OMAStatements.S_mo_77463

/-!
# Inverting the product on the frequency grid and its diagonal

Source: https://mathoverflow.net/questions/77463
Credit: @pq321
-/

namespace FourierProducts
open OMA.S_mo_77463
variable {N : ℕ} [NeZero N]

private lemma transform_circular (a b : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (circular a b) k = ZMod.dft a k * ZMod.dft b k := by
  simp only [ZMod.dft_apply, circular, smul_eq_mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Fintype.sum_equiv (Equiv.subRight s)
  intro t
  change ZMod.stdAddChar (-(t*k)) * (a s * b (t-s)) =
    ZMod.stdAddChar (-(s*k)) * a s * (ZMod.stdAddChar (-((t-s)*k)) * b (t-s))
  have h : -(t*k) = -(s*k) + -((t-s)*k) := by ring
  rw [h, AddChar.map_add_eq_mul]
  ring

theorem result : type_of% @OMA.S_mo_77463.main := by
  intro N inst I J a b
  constructor
  · intro i j s t
    let A := ZMod.dft (a i)
    let B := ZMod.dft (b j)
    change ZMod.dft.symm (fun p => ZMod.dft.symm (fun q => A p * B q) t) s = _
    have h (p : ZMod N) : ZMod.dft.symm (fun q => A p * B q) = fun y => A p * b j y := by
      apply ZMod.dft.injective
      rw [LinearEquiv.apply_symm_apply, ZMod.dft_const_mul]
    simp_rw [h]
    have h' : ZMod.dft.symm (fun p => A p * b j t) = fun x => a i x * b j t := by
      apply ZMod.dft.injective
      rw [LinearEquiv.apply_symm_apply, ZMod.dft_mul_const]
    exact congrFun h' s
  · intro i j
    apply ZMod.dft.injective
    rw [LinearEquiv.apply_symm_apply]
    funext k
    exact (transform_circular (a i) (b j) k).symm

end FourierProducts

theorem OMA.solution : type_of% @OMA.S_mo_77463.main :=
  FourierProducts.result
