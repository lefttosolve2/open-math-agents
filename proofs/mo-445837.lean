import OMAStatements.S_mo_445837
import Mathlib

/-!
# Two opposite points and the anti-resolvent

The Eisenstein and Gauss lemma pattern is adapted from the proof of
mo-348251 and Mathlib's Abel–Ruffini archive. The two opposite points
give nonisomorphic fields for the displayed quartic, as witnessed by
a real place. For the usual quartic, separate the universal sign-orbit
identity from the extra local conditions needed for discriminants.
-/

namespace OMA.S_mo_445837
open Polynomial

lemma cub : Irreducible (cubic.map (Int.castRingHom ℚ)) := by
  have hm : cubic.Monic := by unfold cubic; monicity!
  have hd : cubic.natDegree = 3 := by unfold cubic; compute_degree!
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive,
    hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have e := (mem_roots hm.ne_zero).mp hr
  simp [IsRoot,cubic] at e
  have h := congrArg (Int.cast : ℤ → ZMod 2) e
  push_cast at h
  revert h
  generalize (r : ZMod 2) = x
  fin_cases x <;> decide

lemma lower (a b : ℤ) (ha : 3 ∣ a) (hb : 3 ∣ b) (i : ℕ) (hi : i < 4) :
    (3:ℤ) ∣ (quart a b).coeff i := by
  simp only [quart,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
  interval_cases i <;> norm_num [ha,hb]

lemma irr (a b : ℤ) (ha : 3 ∣ a) (hb : 3 ∣ b) : Irreducible (poly a b) := by
  have hm : (quart a b).Monic := by unfold quart; monicity!
  have hd : (quart a b).natDegree = 4 := by unfold quart; compute_degree!
  unfold poly
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive]
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(3:ℤ)})
  · rw [Ideal.span_singleton_prime (by norm_num)]
    exact Int.prime_three
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [Ideal.mem_span_singleton]
    rw [degree_eq_natDegree hm.ne_zero,hd] at hn
    exact lower a b ha hb n (by exact_mod_cast hn)
  · rw [degree_eq_natDegree hm.ne_zero,hd]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [quart]
  · exact hm.isPrimitive

end OMA.S_mo_445837

namespace OMA.S_mo_445837
open Polynomial

lemma sep : IsEmpty (AdjoinRoot (poly 24 0) ≃ₐ[ℚ] AdjoinRoot (poly (-24) 0)) := by
  let f := fun t : ℝ => t^4-24*t^2+12
  have h : (0:ℝ) ∈ Set.Icc (f 1) (f 0) := by norm_num [f]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    (show ContinuousOn f (Set.Icc 0 1) by unfold f; fun_prop) h
  have root : eval₂ (algebraMap ℚ ℝ) x (poly (-24) 0) = 0 := by
    rw [eval₂_eq_eval_map]
    norm_num [poly,quart]
    unfold f at hx
    linarith
  refine ⟨fun e => ?_⟩
  let h := (AdjoinRoot.lift (algebraMap ℚ ℝ) x root).comp e.toAlgHom.toRingHom
  have z := AdjoinRoot.eval₂_root (poly 24 0)
  rw [eval₂_eq_eval_map] at z
  norm_num [poly,quart] at z
  have zh := congrArg h z
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at zh
  generalize h (AdjoinRoot.root (poly 24 0)) = y at zh
  nlinarith [sq_nonneg y, sq_nonneg (y^2)]

end OMA.S_mo_445837

open OMA.S_mo_445837 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_445837.main := by
  refine ⟨cub,by norm_num,?_,irr _ _ (by decide) (by decide),irr _ _ (by decide) (by decide),
    sep,?_,⟨irr _ _ (by decide) (by decide),lower _ _ (by decide) (by decide),?_⟩,
    ?_,by decide,by decide⟩
  · intro G _ P
    rw [sub_neg_eq_add,two_nsmul]
  · intro x r s t
    constructor
    · unfold anti
      ring
    · unfold fourDisc
      ring
  · norm_num [quart]
  · intro u
    simp only [cubic,eval_add,eval_sub,eval_pow,eval_C,eval_mul,eval_X]
    ring
