import OMAStatements.S_mo_417741
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Disproof of `mo-417741`

We disprove the statement by taking `Γ = Equiv.Perm (Fin 2)` and `n = 1`.
Any homomorphism `Γ →* GL (Fin 1) K` is determined by a square root of `1` in `K`.
In `GaloisField 2 k` (characteristic 2), the only square root of `1` is `1`, so there is
a unique homomorphism and `P(2^k) = 1` for all `k ≥ 1`, forcing `P = 1`.
In `GaloisField 3 1` (characteristic 3), `-1 ≠ 1` gives at least two distinct homomorphisms
(the trivial homomorphism and the sign homomorphism), contradicting `P(3) = 1`.
-/

private lemma card_hom_char_two (k : ℕ) (hk : 0 < k) :
    Nat.card (Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 2 k)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero k := ⟨hk.ne'⟩
  have hsub : Subsingleton (Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 2 k)) := by
    have hall : ∀ (f : Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 2 k))
        (σ : Equiv.Perm (Fin 2)), f σ = 1 := by
      intro f σ
      have hsq : σ ^ 2 = 1 := by
        revert σ
        decide
      have hf2 : (f σ) ^ 2 = 1 := by
        rw [← map_pow, hsq, map_one]
      have hu2 : (f σ).1 0 0 * (f σ).1 0 0 = 1 := by
        have h00 := congrArg (fun M : GL (Fin 1) (GaloisField 2 k) => M.1 0 0) hf2
        simpa [sq, Matrix.mul_apply] using h00
      have h2zero : (2 : GaloisField 2 k) = 0 := CharP.cast_eq_zero (GaloisField 2 k) 2
      have hsubsq : ((f σ).1 0 0 - 1) * ((f σ).1 0 0 - 1) = 0 := by
        have : ((f σ).1 0 0 - 1) * ((f σ).1 0 0 - 1) =
            ((f σ).1 0 0 * (f σ).1 0 0 - 1) - 2 * ((f σ).1 0 0 - 1) := by ring
        rw [this, hu2, h2zero]
        ring
      have hu1 : (f σ).1 0 0 = 1 := sub_eq_zero.mp (mul_self_eq_zero.mp hsubsq)
      apply Units.ext
      ext i j
      fin_cases i
      fin_cases j
      simpa using hu1
    refine ⟨fun f g => ?_⟩
    ext σ
    rw [hall f σ, hall g σ]
  have : Unique (Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 2 k)) :=
    Unique.mk' (Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 2 k))
  exact Nat.card_unique

private lemma two_le_card_hom_char_three :
    2 ≤ Nat.card (Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 3 1)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let φ : Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 3 1) :=
    (Units.map (Int.castRingHom (Matrix (Fin 1) (Fin 1) (GaloisField 3 1))).toMonoidHom).comp
      Equiv.Perm.sign
  have hne : φ ≠ 1 := by
    intro heq
    have hval := congrArg (fun f : Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 3 1) =>
      (f (Equiv.swap (0 : Fin 2) 1)).1 0 0) heq
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
      Equiv.Perm.sign_swap (by decide)
    have hneg : (-1 : GaloisField 3 1) = 1 := by
      simpa [φ, hsign] using hval
    have h2 : (2 : GaloisField 3 1) = 0 := by
      have : (2 : GaloisField 3 1) = 1 - (-1) := by ring
      rw [this, hneg, sub_self]
    have h3 : (2 : ℕ) ≡ 0 [MOD 3] := by
      have := (CharP.cast_eq_zero_iff (GaloisField 3 1) 3 2).mp (by simpa using h2)
      exact Nat.modEq_zero_iff_dvd.mpr this
    norm_num [Nat.ModEq] at h3
  have : Nontrivial (Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 3 1)) := ⟨⟨φ, 1, hne⟩⟩
  have : Finite (Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 3 1)) :=
    Finite.of_injective _ DFunLike.coe_injective
  exact Finite.one_lt_card

private lemma eq_C_one_of_eval_two_pow (P : Polynomial ℚ)
    (h : ∀ k : ℕ, 0 < k → P.eval ((2 : ℚ) ^ k) = 1) : P = Polynomial.C 1 := by
  set Q : Polynomial ℚ := P - Polynomial.C 1
  by_contra hne
  have hQ : Q ≠ 0 := sub_ne_zero.mpr hne
  let f : ℕ → ℚ := fun k => (2 : ℚ) ^ (k + 1)
  have hf_inj : Function.Injective f := by
    refine StrictMono.injective ?_
    intro a b hab
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (Nat.add_lt_add_right hab 1)
  let S : Finset ℚ := (Finset.range (Q.natDegree + 1)).image f
  have hScard : S.card = Q.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hSsub : S ⊆ Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    simp [Q, f, h (k + 1) (Nat.succ_pos k)]
  have hle : S.card ≤ Q.natDegree :=
    (Finset.card_le_card hSsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q))
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417741.main) := by
  intro h
  obtain ⟨P, hP⟩ := h (Equiv.Perm (Fin 2)) 1 (by omega)
  have h2 : ∀ k : ℕ, 0 < k → P.eval ((2 : ℚ) ^ k) = 1 := by
    intro k hk
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2k := hP 2 k hk
    rw [card_hom_char_two k hk, Nat.cast_one] at h2k
    simpa using h2k.symm
  have hP1 : P = Polynomial.C 1 := eq_C_one_of_eval_two_pow P h2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 := hP 3 1 (by omega)
  rw [hP1, Polynomial.eval_C] at h3
  have hge : (2 : ℚ) ≤ (Nat.card (Equiv.Perm (Fin 2) →* GL (Fin 1) (GaloisField 3 1)) : ℚ) := by
    exact_mod_cast two_le_card_hom_char_three
  linarith
