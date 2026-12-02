import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1
import Mathlib

-- Authors: Peiwei Wu and Qian Peng, with OpenAI Codex.
-- The coefficient of X at a simple root z is the product of all z-r for r distinct from z.

namespace OMA.CasasSimpleRoots
open Polynomial

lemma nonzeroConstant {K : Type} [Field K] (z : K) (t : Multiset K) (hz : z ∉ t) :
    ((t.map (fun r => X + C (z-r))).prod : K[X]).coeff 0 ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hza : z ≠ a := fun h => hz (by simp [h])
    have hzt : z ∉ t := fun h => hz (Multiset.mem_cons_of_mem h)
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]
    exact mul_ne_zero (by simpa using sub_ne_zero.mpr hza)
      (by simpa only [← Polynomial.coeff_zero_eq_eval_zero] using ih hzt)

lemma firstCoefficient {K : Type} [Field K] (z : K) (s : Multiset K)
    (hs : s.Nodup) (hz : z ∈ s) :
    ((s.map (fun r => X + C (z-r))).prod : K[X]).coeff 1 ≠ 0 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
  simp only [Multiset.map_cons, Multiset.prod_cons, sub_self, map_zero, add_zero]
  rw [show (1 : ℕ) = 0 + 1 by rfl, Polynomial.coeff_X_mul]
  exact nonzeroConstant z t (Multiset.nodup_cons.mp hs).1

end OMA.CasasSimpleRoots

open Polynomial

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1.H2 := by
  intro K _ _ s _ hzero hab hs
  obtain ⟨a, ha, b, hb, ha0, _, _⟩ := hab
  have hc : 1 < s.card := by
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hzero
    have ha' : a ∈ t := (Multiset.mem_cons.mp ha).resolve_left ha0
    simpa using Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha'⟩
  refine ⟨1, hc, ?_, fun z hz _ => OMA.CasasSimpleRoots.firstCoefficient z s hs hz⟩
  simpa [sub_eq_add_neg] using OMA.CasasSimpleRoots.firstCoefficient 0 s hs hzero
