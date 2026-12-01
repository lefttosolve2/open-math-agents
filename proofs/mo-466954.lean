import OMAStatements.S_mo_466954
import Mathlib

open Polynomial

private lemma getI {L : Type*} [Field L] [CharZero L]
    (h : (X ^ 4 - C ((3:L)^2)).Splits) : ∃ i : L, i ^ 2 = -1 := by
  have e : X ^ 4 - C ((3:L)^2) = (X ^ 2 - C (3:L)) * (X ^ 2 - C (-3:L)) := by rw [map_pow, map_neg]; ring
  rw [e, splits_mul (X_pow_sub_C_ne_zero (by decide) _) (X_pow_sub_C_ne_zero (by decide) _)] at h
  obtain ⟨a, ha⟩ := h.1.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide)]; decide)
  obtain ⟨b, hb⟩ := h.2.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide)]; decide)
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha hb
  refine ⟨b / a, ?_⟩
  rw [div_pow, ha, hb]; norm_num

private lemma nz3 : ∀ a : ZMod 3, a^2+1 ≠ 0 := by decide

private lemma contraI [Fact (Nat.Prime 3)] {L : Type*} [Field L] [Algebra ℤ_[3] L]
    {i : L} (hi : i^2 = -1) (P : Ideal (integralClosure ℤ_[3] L)) (hP : P.IsMaximal)
    (s : Function.Surjective fun x : ℤ_[3] => Ideal.Quotient.mk P (algebraMap ℤ_[3] (integralClosure ℤ_[3] L) x)) : False := by
  let O := integralClosure ℤ_[3] L
  have ii : IsIntegral ℤ_[3] i := IsIntegral.of_pow (n := 2) (by decide) (by rw [hi]; exact isIntegral_one.neg)
  let j : O := ⟨i, ii⟩
  have hj : j^2 + 1 = 0 := by apply Subtype.ext; change i^2 + 1 = 0; rw [hi]; ring
  let q := Ideal.Quotient.mk P
  obtain ⟨t, ht⟩ := s (q j)
  let g := q.comp (algebraMap ℤ_[3] O)
  change g t = q j at ht
  have hz : g (t^2+1) = 0 := by rw [map_add, map_pow, map_one, ht, ← map_pow, ← map_one q, ← map_add, hj, map_zero]
  have hu : IsUnit (t^2 + 1) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_pow, map_one]
    exact nz3 _
  letI : P.IsMaximal := hP
  exact (hu.map g).ne_zero hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466954.main) := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let f : ℚ_[3][X] := X^4 - C ((3:ℚ_[3])^2)
  let L := f.SplittingField
  have hs := SplittingField.splits f
  have hs' : (X^4 - C ((3:L)^2)).Splits := by
    convert hs using 1
    simp [f, L, map_ofNat]
  obtain ⟨i, hi⟩ := getI hs'
  letI : Algebra ℤ_[3] L := ((algebraMap ℚ_[3] L).comp (algebraMap ℤ_[3] ℚ_[3])).toAlgebra
  obtain ⟨P, hp, s⟩ := h 3 2 (by decide)
  exact contraI hi P hp s
