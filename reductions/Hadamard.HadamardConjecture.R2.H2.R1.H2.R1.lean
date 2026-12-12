import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1

/-! Single-frequency test for prime-length Goethals–Seidel sequences.
See Djokovic and Kotsireas, arXiv:1801.07627, Lemma 2 for the spectral identity.
At a prime length, rationality and the diagonal determine all other coefficients
from one exact spectral value. -/

namespace OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → ∀ z : ℂ, IsPrimitiveRoot z p →
    ∀ f : ZMod p → ℚ, (∑ k, (f k : ℂ) * z^k.val) = (f 0 : ℂ) →
      ∀ k, k ≠ 0 → f k = 0

def H2 : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 23 ≤ p → p % 4 = 3 →
    ¬ IsPrimePow (4*p-1) → ¬ IsPrimePow (2*p-1) →
    ∃ z : ℂ, IsPrimitiveRoot z p ∧
    ∃ a b c d : ZMod p → Bool,
      let s := fun u : Bool => if u then (1 : ℂ) else -1
      let E := fun u : ZMod p → Bool =>
        (∑ t : ZMod p, s (u t) * z^(-t).val) * (∑ t : ZMod p, s (u t) * z^t.val)
      E a + E b + E c + E d = 4*(p : ℂ)

lemma spectrum {p : ℕ} [NeZero p] {z : ℂ} (hz : IsPrimitiveRoot z p)
    (u : ZMod p → ℚ) :
    (∑ k : ZMod p, ((∑ t, u t * u (t+k) : ℚ) : ℂ) * z^k.val) =
      (∑ t, (u t : ℂ) * z^(-t).val) * (∑ t, (u t : ℂ) * z^t.val) := by
  simp only [Rat.cast_sum, Rat.cast_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft t)]
  refine sum_congr rfl fun k _ => ?_
  have e : z^(-t).val * z^(t+k).val = z^k.val := by
    rw [← pow_add, ← pow_mod_orderOf z, hz.eq_orderOf.symm, ← ZMod.val_add, neg_add_cancel_left]
  change _ = (u t : ℂ) * z^(-t).val * ((u (t+k) : ℂ) * z^(t+k).val)
  rw [← e]
  ring

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2_H2_R1.H2 := by
  intro recover build p inst hp hl hm h₁ h₂
  obtain ⟨z, hz, a, b, c, d, he⟩ := build p hp hl hm h₁ h₂
  let s := fun u : Bool => if u then (1 : ℚ) else -1
  let A := fun (u : ZMod p → Bool) (k : ZMod p) => ∑ t, s (u t) * s (u (t+k))
  let f := fun k => A a k + A b k + A c k + A d k
  have diag (u : ZMod p → Bool) : A u 0 = (p : ℚ) := by
    have sq (v : Bool) : s v * s v = 1 := by cases v <;> norm_num [s]
    simp [A, sq, ZMod.card]
  have f0 : f 0 = 4*(p : ℚ) := by simp only [f, diag]; ring
  have spec : (∑ k, (f k : ℂ) * z^k.val) = (f 0 : ℂ) := by
    rw [f0]
    simp only [f, A, Rat.cast_add, add_mul, sum_add_distrib]
    rw [spectrum hz (fun t => s (a t)), spectrum hz (fun t => s (b t)),
      spectrum hz (fun t => s (c t)), spectrum hz (fun t => s (d t))]
    simpa [s, apply_ite (Rat.cast : ℚ → ℂ)] using he
  have sign (u : ZMod p → Bool) (t : ZMod p) : (s (u t) : ℝ) ∈ ({1,-1} : Finset ℝ) := by
    cases h : u t <;> simp [s]
  refine ⟨fun t => s (a t), fun t => s (b t), fun t => s (c t), fun t => s (d t),
    sign a, sign b, sign c, sign d, fun k => ?_⟩
  have e : f k = if k = 0 then 4*(p : ℚ) else 0 := by
    split
    · subst k; exact f0
    · exact recover p hp z hz f spec k (by assumption)
  simpa [f, A, sum_add_distrib, apply_ite (Rat.cast : ℚ → ℝ)] using
    congrArg (Rat.cast : ℚ → ℝ) e

end OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1
