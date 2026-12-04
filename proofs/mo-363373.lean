import OMAStatements.S_mo_363373
import Mathlib

-- Problem: A lattice with Monster group symmetries
-- Upstream: formal-conjectures statements/mo-363373.lean:0 (declaration OMA.S_mo_363373.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`A₅` contains the 5-cycle `finRotate 5`. Any `g ∈ GL₃(ℤ)` with `g⁵ = 1` is trivial: over `ℚ`,
`Φ₅` is irreducible of degree 4 and so coprime to the degree-3 characteristic polynomial `χ`;
from `u Φ₅ + v χ = 1` and Cayley–Hamilton, `Φ₅(M)` is invertible, while
`Φ₅(M)(M - 1) = M⁵ - 1 = 0`. Hence an injective hom `A₅ → GL₃(ℤ)` would send the 5-cycle to `1`.
-/

namespace OMA.MO363373
open Polynomial

lemma rat_order5 (M : Matrix (Fin 3) (Fin 3) ℚ) (hM : M ^ 5 = 1) : M = 1 := by
  have hirr : Irreducible (cyclotomic 5 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have hdeg : (cyclotomic 5 ℚ).natDegree = 4 := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_prime (by norm_num)
  have hχ : M.charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hndvd : ¬ cyclotomic 5 ℚ ∣ M.charpoly := by
    intro h
    have h1 := Polynomial.natDegree_le_of_dvd h (Matrix.charpoly_monic M).ne_zero
    omega
  have hcop : IsCoprime (cyclotomic 5 ℚ) M.charpoly := hirr.coprime_iff_not_dvd.2 hndvd
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : aeval M u * aeval M (cyclotomic 5 ℚ) = 1 := by
    have := congrArg (aeval M) huv
    simpa [map_add, map_mul, Matrix.aeval_self_charpoly] using this
  have hfact : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : aeval M (cyclotomic 5 ℚ) * (M - 1) = 0 := by
    have := congrArg (aeval M) (cyclotomic_prime_mul_X_sub_one ℚ 5)
    simp only [map_mul, map_sub, aeval_X, map_one, map_pow] at this
    rw [this, hM, sub_self]
  have h3 : M - 1 = 0 := by
    calc M - 1 = (aeval M u * aeval M (cyclotomic 5 ℚ)) * (M - 1) := by rw [h1, one_mul]
      _ = aeval M u * (aeval M (cyclotomic 5 ℚ) * (M - 1)) := by rw [mul_assoc]
      _ = 0 := by rw [h2, mul_zero]
  exact sub_eq_zero.1 h3

lemma gl_order5 (g : Matrix.GeneralLinearGroup (Fin 3) ℤ) (hg : g ^ 5 = 1) : g = 1 := by
  set M : Matrix (Fin 3) (Fin 3) ℚ := (Int.castRingHom ℚ).mapMatrix (g : Matrix (Fin 3) (Fin 3) ℤ)
    with hMdef
  have hM : M ^ 5 = 1 := by
    rw [hMdef, ← map_pow, ← Units.val_pow_eq_pow_val, hg, Units.val_one, map_one]
  have h1 := rat_order5 M hM
  apply Units.ext
  rw [Units.val_one]
  have hinj : Function.Injective ((Int.castRingHom ℚ).mapMatrix : Matrix (Fin 3) (Fin 3) ℤ → _) := by
    intro A B hAB
    ext i j
    have := congrFun (congrFun hAB i) j
    simpa using this
  apply hinj
  rw [← hMdef, h1, map_one]

theorem solution_main' : type_of% @OMA.S_mo_363373.main := by
  rintro ⟨f, hf⟩
  have hmem : finRotate 5 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]
    norm_num
  set σ : alternatingGroup (Fin 5) := ⟨finRotate 5, hmem⟩ with hσ
  have hpow : σ ^ 5 = 1 := by
    apply Subtype.ext
    simp only [hσ, SubgroupClass.coe_pow, OneMemClass.coe_one]
    decide
  have hne : σ ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    simp only [hσ, OneMemClass.coe_one] at this
    revert this
    decide
  have h1 : f σ ^ 5 = 1 := by rw [← map_pow, hpow, map_one]
  have h2 := gl_order5 (f σ) h1
  exact hne (hf (by rw [h2, map_one]))

end OMA.MO363373

theorem OMA.solution : type_of% @OMA.S_mo_363373.main := OMA.MO363373.solution_main'
