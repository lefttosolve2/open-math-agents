import OMAStatements.S_mo_69806
import Mathlib

open MvPolynomial

namespace OMA.Aux69806

theorem part1 (K : Type*) [Field K] [CharP K 3] (v : Fin 3 → K) (hv : v ≠ 0) :
    ¬ (eval v (OMA.S_mo_69806.F K) = 0 ∧ ∀ i, eval v (pderiv i (OMA.S_mo_69806.F K)) = 0) := by
  rintro ⟨_, hd⟩
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  simp [OMA.S_mo_69806.F] at h0 h1 h2
  have e2 : v 2 ^ 3 = 0 := by linear_combination h0 - (v 1 * v 0 ^ 2) * h3
  have e0 : v 0 ^ 3 = 0 := by linear_combination h1 - (v 2 * v 1 ^ 2) * h3
  have e1 : v 1 ^ 3 = 0 := by linear_combination h2 - (v 0 * v 2 ^ 2) * h3
  apply hv
  funext i
  fin_cases i
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp e0
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp e1
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp e2

theorem xmono (a b c : ℕ) :
    (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) (ZMod 3)) =
      monomial (OMA.S_mo_69806.mono a b c) 1 := by
  simp only [OMA.S_mo_69806.mono, X_pow_eq_monomial, monomial_mul, mul_one]

theorem mono_eq_iff (a b c x y z : ℕ) :
    OMA.S_mo_69806.mono a b c = OMA.S_mo_69806.mono x y z ↔ a = x ∧ b = y ∧ c = z := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    simp [OMA.S_mo_69806.mono] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem F2 : OMA.S_mo_69806.F (ZMod 3) ^ 2 =
    monomial (OMA.S_mo_69806.mono 6 2 0) 1 + monomial (OMA.S_mo_69806.mono 0 6 2) 1 +
    monomial (OMA.S_mo_69806.mono 2 0 6) 1 + monomial (OMA.S_mo_69806.mono 3 4 1) 1 +
    monomial (OMA.S_mo_69806.mono 3 4 1) 1 + monomial (OMA.S_mo_69806.mono 1 3 4) 1 +
    monomial (OMA.S_mo_69806.mono 1 3 4) 1 + monomial (OMA.S_mo_69806.mono 4 1 3) 1 +
    monomial (OMA.S_mo_69806.mono 4 1 3) 1 := by
  simp only [← xmono]
  simp only [OMA.S_mo_69806.F]
  ring

theorem part2 : ∀ u ∈ OMA.S_mo_69806.interior, ∀ w ∈ OMA.S_mo_69806.interior,
    coeff (OMA.S_mo_69806.mono (3 * u.1 - w.1) (3 * u.2.1 - w.2.1) (3 * u.2.2 - w.2.2))
      (OMA.S_mo_69806.F (ZMod 3) ^ 2) = 0 := by
  intro u hu w hw
  simp only [OMA.S_mo_69806.interior, List.mem_cons, List.not_mem_nil, or_false] at hu hw
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp only [F2, coeff_add, coeff_monomial, mono_eq_iff] <;> norm_num

end OMA.Aux69806

theorem OMA.solution : type_of% @OMA.S_mo_69806.main :=
  ⟨fun K _ _ v hv => OMA.Aux69806.part1 K v hv, OMA.Aux69806.part2⟩
