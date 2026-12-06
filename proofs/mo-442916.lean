import OMAStatements.S_mo_442916
import Mathlib

open OMA.S_mo_442916 Polynomial

private noncomputable def shift (a b : ℂ) (v : V) : V := H a v - b • v

private lemma thick (a : ℂ) (v : V) : ∃ u, shift a a (shift a a v) = E u := by
  let z := shift a a v
  refine ⟨(2 * z.1.derivative + 2 * v.2.derivative, 2 * z.2.derivative), ?_⟩
  change shift a a z = _
  have hz : z.2 = 2 * (X * v.2.derivative) := by simp [z, shift, H, Polynomial.smul_eq_C_mul]
  apply Prod.ext
  · simp [shift, H, E, Polynomial.smul_eq_C_mul, hz] <;> ring
  · simp [shift, H, E, Polynomial.smul_eq_C_mul] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_442916.main := by
  have hc : Polynomial.C (2 : ℂ) = 2 := map_ofNat _ _
  refine ⟨?_, ?_, ?_⟩
  · intro hi
    exact Polynomial.not_finite (Module.Finite.of_surjective (LinearMap.fst ℂ P P) LinearMap.fst_surjective)
  · intro a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (constructor <;> intro x y <;> apply Prod.ext <;> simp [E, F, H, Polynomial.smul_eq_C_mul, Polynomial.derivative_mul] <;> ring)
    all_goals try (intro v; apply Prod.ext <;> simp [E, F, H, Polynomial.smul_eq_C_mul, Polynomial.derivative_mul, hc] <;> ring)
    refine ⟨(0, 1), (1, 0), ?_, ?_, ?_⟩
    · intro he
      exact (one_ne_zero : (1 : P) ≠ 0) (congrArg Prod.fst he)
    · apply Prod.ext <;> simp [H, Polynomial.smul_eq_C_mul]
    · apply Prod.ext <;> simp [H, Polynomial.smul_eq_C_mul]
  · intro a b T he _ hh
    have hs (v : V) : T (shift a a v) = shift b a (T v) := by simp [shift, hh]
    obtain ⟨v, hv⟩ := T.surjective ((0, 1) : V)
    obtain ⟨u, hu⟩ := thick a v
    have h := congrArg (fun x : V => T x) hu
    change T (shift a a (shift a a v)) = T (E u) at h
    rw [hs, hs, hv, he] at h
    have k := congrArg (fun x : V => x.2.eval 0) h
    simp [shift, H, E, Polynomial.smul_eq_C_mul, Polynomial.derivative_mul] at k
    apply sub_eq_zero.mp
    apply mul_self_eq_zero.mp
    linear_combination k
