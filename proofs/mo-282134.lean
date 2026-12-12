import OMAStatements.S_mo_282134
import Mathlib

/-!
For the first family take `N = 1`: the given isogeny has degree prime to `l`, so its
`l`-adic valuation is `0`, the valuation of `1`. For the quotient family take `N = m` and
compose the given isogeny with `q i`: degrees multiply, the first factor has valuation `0`
(and is nonzero since `l` does not divide it), so the valuation is that of `m`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_282134.main := by
  intro C _ ι A B degree h
  refine ⟨⟨1, rfl, ?_⟩, ?_⟩
  · intro i l hl
    obtain ⟨f, hf⟩ := h i l hl
    have h0 : (degree f).factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd hf
    refine ⟨f, ?_, ?_⟩
    · rw [h0]
      simp
    · rw [h0]
      simp
  · intro B' hmul m hm q hq
    refine ⟨m, rfl, ?_⟩
    intro i l hl
    obtain ⟨f, hf⟩ := h i l hl
    have hne : degree f ≠ 0 := by
      intro h0
      exact hf (h0 ▸ dvd_zero l)
    have h0 : (degree f).factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd hf
    have hfac : (degree (f ≫ q i)).factorization l = m.factorization l := by
      rw [hmul, hq, Nat.factorization_mul hne hm.ne', Finsupp.add_apply, h0, zero_add]
    refine ⟨f ≫ q i, hfac, ?_⟩
    rw [hfac]
    exact Nat.ordProj_dvd m l
