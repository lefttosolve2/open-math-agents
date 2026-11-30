import OMAStatements.S_mo_77782
import Mathlib

/-!
Proof for MathOverflow 77782: the radical filtration is a chain of the required kind.

Let `J` be the Jacobson radical of the finite-dimensional algebra `A`. It is nilpotent; let `m` be
the least exponent with `J ^ m = 0` and take `I i = J ^ i` for `i ≤ m`.

* The chain is strictly decreasing: if `J ^ (i + 1) = J ^ i` then `J ^ i = J ^ m = 0`, against
  the minimality of `m`.
* The first layer `A ⊃ J` is a heredity layer: in `A / J` the ideal `⊤` is idempotent, free
  (hence projective) and, since the Jacobson radical of `A / J` is zero, `⊤ * rad * ⊤ = 0`.
* For `i ≥ 1`, `J ^ i * J ^ i ≤ J ^ i * J = J ^ (i + 1)`, so the layer squares to zero.
-/

namespace OMA.P77782
open OMA.S_mo_77782

lemma top_mul_top {R : Type*} [Ring R] : (⊤ : Ideal R) * ⊤ = ⊤ := by
  refine le_antisymm le_top (fun x _ => ?_)
  simpa using Ideal.mul_mem_mul (Submodule.mem_top : x ∈ (⊤ : Ideal R))
    (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R))

lemma heredity_top {A : Type*} [Ring A] (K : Ideal A) [K.IsTwoSided] (hK : K = Ring.jacobson A) :
    Heredity ((⊤ : Ideal A).map (Ideal.Quotient.mk K)) := by
  rw [Ideal.map_top]
  refine ⟨?_, top_mul_top, ?_, ?_⟩
  · infer_instance
  · exact Module.Projective.of_equiv (Submodule.topEquiv (R := A ⧸ K) (M := A ⧸ K)).symm
  · have hj : Ring.jacobson (A ⧸ K) = ⊥ := by
      rw [Ring.jacobson_quotient_of_le (le_of_eq hK)]
      rw [← hK]
      refine eq_bot_iff.mpr (fun x hx => ?_)
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      simp only [Submodule.mem_bot]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
    rw [hj, Ideal.mul_bot, Ideal.bot_mul]

theorem sol : ∀ (k A : Type*) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A],
    ∃ (n : ℕ) (I : ℕ → Ideal A) (twoSided : ∀ i, (I i).IsTwoSided),
      I 0 = ⊤ ∧ I n = ⊥ ∧ ∀ i < n, I (i + 1) < I i ∧
        @Layer A _ (I i) (I (i + 1)) (twoSided (i + 1)) := by
  intro k A _ _ _ _
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  set J := Ring.jacobson A with hJ
  have hnil : ∃ m : ℕ, J ^ m = ⊥ := by
    obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    exact ⟨m, by rw [hm]; rfl⟩
  classical
  let m := Nat.find hnil
  have hm : J ^ m = ⊥ := Nat.find_spec hnil
  have hmin : ∀ i < m, J ^ i ≠ ⊥ := fun i hi => Nat.find_min hnil hi
  refine ⟨m, fun i => J ^ i, fun i => inferInstance, by simp, hm, ?_⟩
  intro i hi
  have hstep : ∀ j, J ^ (j + 1) = J ^ j → ∀ t, J ^ (j + t) = J ^ j := by
    intro j hj t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc, Submodule.pow_succ, ih, ← Submodule.pow_succ, hj]
  refine ⟨lt_of_le_of_ne (Ideal.pow_le_pow_right (by omega)) ?_, ?_⟩
  · intro heq
    have := hstep i heq (m - i)
    rw [Nat.add_sub_cancel' hi.le, hm] at this
    exact hmin i hi this.symm
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · left
      have h0 : J ^ 0 = ⊤ := by rw [Submodule.pow_zero, Ideal.one_eq_top]
      show Heredity ((J ^ 0).map (Ideal.Quotient.mk (J ^ (0 + 1))))
      rw [h0]
      exact heredity_top (J ^ (0 + 1)) (by rw [zero_add, Submodule.pow_one])
    · right
      show J ^ i * J ^ i ≤ J ^ (i + 1)
      have h1 : J ^ i ≤ J := by
        calc J ^ i ≤ J ^ 1 := Ideal.pow_le_pow_right (by omega)
          _ = J := Submodule.pow_one J
      calc J ^ i * J ^ i ≤ J ^ i * J := Ideal.mul_mono_right h1
        _ = J ^ (i + 1) := by rw [Submodule.pow_succ]

end OMA.P77782

theorem OMA.solution : type_of% @OMA.S_mo_77782.main := OMA.P77782.sol
