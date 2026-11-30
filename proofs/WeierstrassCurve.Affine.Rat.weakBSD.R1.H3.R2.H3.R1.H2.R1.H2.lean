import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1
import Mathlib

open Filter WeierstrassCurve
open scoped Topology
-- Reflection argument adapted from weakBSD.R1.H3.R1.H3.R4.H2.R1 (Apache-2.0).
lemma reflection_parity (G : ℂ → ℂ) (r a : ℕ)
    (hfun : ∀ᶠ z in 𝓝 (1 : ℂ), G (2 - z) = (-1 : ℂ)^r * G z) (hn : iteratedDeriv a G 1 ≠ 0) :
    r % 2 = a % 2 := by
  have hfg : (fun z => G (2-z)) =ᶠ[𝓝 (1 : ℂ)] (fun z => (-1 : ℂ)^r * G z) := hfun
  have h := hfg.iteratedDeriv_eq a
  change iteratedDeriv a (fun z => G (2-z)) 1 = iteratedDeriv a (fun z => (-1 : ℂ)^r * G z) 1 at h
  rw [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field] at h
  norm_num only [show (2:ℂ)-1 = 1 by norm_num, smul_eq_mul] at h
  have hs := mul_right_cancel₀ hn h
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two r] at hs
  have hr : r%2 < 2 := Nat.mod_lt _ (by decide)
  have ha : a%2 < 2 := Nat.mod_lt _ (by decide)
  by_contra hh
  rcases (show (r%2=0 ∧ a%2=1) ∨ (r%2=1 ∧ a%2=0) by omega) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> norm_num [h1,h2] at hs

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1.H2 := by
  intro G r a hG ho hf
  rw [hG.meromorphicOrderAt_eq] at ho
  have ha : analyticOrderAt G 1 = a := by
    exact ENat.map_natCast_inj.mp ho
  exact reflection_parity G r a hf ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hG).mp ha).2
