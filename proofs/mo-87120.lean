import OMAStatements.S_mo_87120
import Mathlib

theorem OMA.S_mo_87120.kill_left (m k : ℕ) (x : TensorProduct ℤ (ZMod m) (ZMod k)) :
    ((m : ℕ) : ℤ) • x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.smul_tmul']
    have : ((m : ℕ) : ℤ) • a = 0 := by
      rw [zsmul_eq_mul]; simp
    rw [this, TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

theorem OMA.S_mo_87120.kill_right (m k : ℕ) (x : TensorProduct ℤ (ZMod m) (ZMod k)) :
    ((k : ℕ) : ℤ) • x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    have : ((k : ℕ) : ℤ) • b = 0 := by
      rw [zsmul_eq_mul]; simp
    rw [this, TensorProduct.tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_87120.main := by
  intro p q hp hq hpq
  refine ⟨fun n => ⟨fun x y => ?_⟩, ?_⟩
  · have hc : IsCoprime ((p ^ n : ℕ) : ℤ) ((q ^ n : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.pow n n ((Nat.coprime_primes hp.out hq.out).mpr hpq)
    obtain ⟨u, v, huv⟩ := hc
    have key : ∀ z : TensorProduct ℤ (ZMod (p ^ n)) (ZMod (q ^ n)), z = 0 := by
      intro z
      calc z = (1 : ℤ) • z := (one_smul _ _).symm
        _ = u • (((p ^ n : ℕ) : ℤ) • z) + v • (((q ^ n : ℕ) : ℤ) • z) := by
          rw [← huv, add_smul, mul_smul, mul_smul]
        _ = 0 := by
          rw [OMA.S_mo_87120.kill_left, OMA.S_mo_87120.kill_right]; simp
    rw [key x, key y]
  · let f : ℤ →ₗ[ℤ] ℤ_[q] := Algebra.linearMap ℤ ℤ_[q]
    have hf : Function.Injective f := by
      intro a b h
      simpa [f] using h
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := ℤ_[p]) f hf
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton (TensorProduct ℤ ℤ_[p] ℤ) := hinj.subsingleton
    have h2 : Subsingleton ℤ_[p] := (TensorProduct.rid ℤ ℤ_[p]).symm.injective.subsingleton
    exact (not_subsingleton ℤ_[p]) h2
