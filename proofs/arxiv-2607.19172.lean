import OMAStatements.S_arxiv_2607_19172
import Mathlib

/-!
Evaluate the membership conditions at the unit. If A composed with left multiplication by 1 is a
left multiplication, then A is left multiplication by some a, and evaluating at 1 again identifies
the other multiplier, which gives the nucleus identity. The centraliser condition says that
A (b * x) = b * A x, so A is right multiplication by A 1. The center case combines the two.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19172.main := by
  intro F S _ _ _ h A
  have hL : ∀ a b : S, OMA.S_arxiv_2607_19172.leftMul h a b = a * b := fun _ _ => rfl
  have h1 : (∀ b, A.comp (OMA.S_arxiv_2607_19172.leftMul h b)
      ∈ Set.range (OMA.S_arxiv_2607_19172.leftMul h)) ↔
      ∃ a, A = OMA.S_arxiv_2607_19172.leftMul h a ∧ ∀ b c, a * (b * c) = (a * b) * c := by
    constructor
    · intro hl
      obtain ⟨a, ha⟩ := hl 1
      have hA : ∀ x, A x = a * x := by
        intro x
        have e := DFunLike.congr_fun ha x
        rw [LinearMap.comp_apply, hL, hL, one_mul] at e
        exact e.symm
      refine ⟨a, LinearMap.ext fun x => (hA x).trans (hL a x).symm, fun b c => ?_⟩
      obtain ⟨d, hd⟩ := hl b
      have hd' : ∀ x, d * x = a * (b * x) := by
        intro x
        have e := DFunLike.congr_fun hd x
        rw [LinearMap.comp_apply, hL, hL, hA] at e
        exact e
      have hdab : d = a * b := by
        have e := hd' 1
        rw [mul_one, mul_one] at e
        exact e
      rw [← hdab]
      exact (hd' c).symm
    · rintro ⟨a, rfl, hassoc⟩ b
      exact ⟨a * b, LinearMap.ext fun x => (hassoc b x).symm⟩
  have h2 : (∀ b, (OMA.S_arxiv_2607_19172.leftMul h b).comp A ∈ Set.range (OMA.S_arxiv_2607_19172.leftMul h)) ↔
      ∃ a, A = OMA.S_arxiv_2607_19172.leftMul h a ∧ ∀ b c, b * (a * c) = (b * a) * c := by
    constructor
    · intro hm
      have key : ∀ b, ∃ d, ∀ x, d * x = b * A x := by
        intro b
        obtain ⟨d, hd⟩ := hm b
        refine ⟨d, fun x => ?_⟩
        have e := DFunLike.congr_fun hd x
        rw [LinearMap.comp_apply, hL, hL] at e
        exact e
      obtain ⟨d1, hd1⟩ := key 1
      have hd1a : d1 = A 1 := by
        have e := hd1 1
        rw [mul_one, one_mul] at e
        exact e
      have hA : ∀ x, A x = A 1 * x := by
        intro x
        have e := hd1 x
        rw [one_mul, hd1a] at e
        exact e.symm
      refine ⟨A 1, LinearMap.ext fun x => (hA x).trans (hL (A 1) x).symm, fun b c => ?_⟩
      obtain ⟨d, hd⟩ := key b
      have hdb : d = b * A 1 := by
        have e := hd 1
        rw [mul_one] at e
        exact e
      rw [← hdb, ← hA c]
      exact (hd c).symm
    · rintro ⟨a, rfl, hassoc⟩ b
      exact ⟨b * a, LinearMap.ext fun x => (hassoc b x).symm⟩
  have h3 : (∀ b, A.comp (OMA.S_arxiv_2607_19172.leftMul h b) = (OMA.S_arxiv_2607_19172.leftMul h b).comp A) ↔
      ∃ a, (∀ b, A b = b * a) ∧ ∀ b c, b * (c * a) = (b * c) * a := by
    constructor
    · intro hr
      have hr' : ∀ b x, A (b * x) = b * A x := by
        intro b x
        have e := DFunLike.congr_fun (hr b) x
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hL, hL] at e
        exact e
      have hA : ∀ b, A b = b * A 1 := by
        intro b
        have e := hr' b 1
        rw [mul_one] at e
        exact e
      refine ⟨A 1, hA, fun b c => ?_⟩
      rw [← hA c, ← hr' b c, hA (b * c)]
    · rintro ⟨a, hA, hassoc⟩ b
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hL, hL, hA, hA, hassoc]
  have h4 : ((∀ b, A.comp (OMA.S_arxiv_2607_19172.leftMul h b) ∈ Set.range (OMA.S_arxiv_2607_19172.leftMul h)) ∧
      (∀ b, A.comp (OMA.S_arxiv_2607_19172.leftMul h b) = (OMA.S_arxiv_2607_19172.leftMul h b).comp A)) ↔
      ∃ a, A = OMA.S_arxiv_2607_19172.leftMul h a ∧ (∀ b, a * b = b * a) ∧
        (∀ b c, a * (b * c) = (a * b) * c) ∧
        (∀ b c, b * (a * c) = (b * a) * c) ∧
        (∀ b c, b * (c * a) = (b * c) * a) := by
    constructor
    · rintro ⟨hl, hr⟩
      obtain ⟨a, hAa, hass1⟩ := h1.mp hl
      obtain ⟨a', hA', hass3⟩ := h3.mp hr
      have hAx : ∀ x, A x = a * x := fun x => by rw [hAa, hL]
      have haa : a' = a := by
        have e1 := hA' 1
        have e2 := hAx 1
        rw [one_mul] at e1
        rw [mul_one] at e2
        exact e1.symm.trans e2
      have hcomm : ∀ b, a * b = b * a := fun b => by rw [← hAx b, hA' b, haa]
      have hass3' : ∀ b c, b * (c * a) = (b * c) * a := by
        rw [← haa]
        exact hass3
      have hass2 : ∀ b c, b * (a * c) = (b * a) * c := by
        intro b c
        rw [hcomm c, hass3' b c, ← hcomm (b * c), hass1 b c, hcomm b]
      exact ⟨a, hAa, hcomm, hass1, hass2, hass3'⟩
    · rintro ⟨a, hAa, hcomm, hass1, _, hass3⟩
      refine ⟨h1.mpr ⟨a, hAa, hass1⟩, h3.mpr ⟨a, fun b => ?_, hass3⟩⟩
      rw [hAa, hL, hcomm]
  exact ⟨h1, h2, h3, h4⟩
