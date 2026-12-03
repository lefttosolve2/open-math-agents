import OMAStatements.S_mo_87120
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace D8PadicTensor
open TensorProduct

theorem finite_zero (m n : ℕ) (hcop : m.Coprime n) :
    Subsingleton (TensorProduct ℤ (ZMod m) (ZMod n)) := by
  have hpure (x : ZMod m) (y : ZMod n) : x ⊗ₜ[ℤ] y = 0 := by
    obtain ⟨a, b, hab⟩ := hcop.isCoprime
    have hmx : (m : ℤ) • x = 0 := by simp [zsmul_eq_mul]
    have hny : (n : ℤ) • y = 0 := by simp [zsmul_eq_mul]
    have hm : (m : ℤ) • (x ⊗ₜ[ℤ] y) = 0 := by
      rw [TensorProduct.smul_tmul', hmx, TensorProduct.zero_tmul]
    have hn : (n : ℤ) • (x ⊗ₜ[ℤ] y) = 0 := by
      rw [← TensorProduct.tmul_smul, hny, TensorProduct.tmul_zero]
    have hz : (1 : ℤ) • (x ⊗ₜ[ℤ] y) = 0 := by
      rw [← hab, add_smul, mul_smul, mul_smul, hm, hn, smul_zero, smul_zero, add_zero]
    simpa using hz
  have hzero (z : TensorProduct ℤ (ZMod m) (ZMod n)) : z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y => exact hpure x y
    | add x y hx hy => rw [hx, hy, zero_add]
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

theorem infinite_nonzero (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Nontrivial (TensorProduct ℤ ℤ_[p] ℤ_[q]) := by
  letI : Module.Flat ℤ ℤ_[p] := inferInstance
  let f : ℤ_[p] →ₐ[ℤ] TensorProduct ℤ ℤ_[p] ℤ_[q] := Algebra.TensorProduct.includeLeft
  have hi : Function.Injective f := Algebra.TensorProduct.includeLeft_injective
    (R := ℤ) (S := ℤ) (A := ℤ_[p]) (B := ℤ_[q]) (by exact Int.cast_injective)
  refine ⟨⟨f 0, f 1, ?_⟩⟩
  intro h
  exact zero_ne_one (hi h)

theorem full_target (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    (∀ n : ℕ, Subsingleton (TensorProduct ℤ (ZMod (p ^ n)) (ZMod (q ^ n)))) ∧
      Nontrivial (TensorProduct ℤ ℤ_[p] ℤ_[q]) := by
  exact ⟨fun n => finite_zero _ _ (Nat.coprime_pow_primes n n Fact.out Fact.out hpq),
    infinite_nonzero p q⟩

end D8PadicTensor

/-- The finite stages vanish while the p-adic tensor product remains nonzero. -/
theorem OMA.solution : type_of% @OMA.S_mo_87120.main := by
  intro p q hp hq hpq
  exact D8PadicTensor.full_target p q hpq
