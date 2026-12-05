import OMAStatements.S_arxiv_2607_19172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19172.main := by
  intro F S _ _ _ h A
  have hL : ∀ a x, OMA.S_arxiv_2607_19172.leftMul h a x = a * x := fun _ _ => rfl
  have key1 : (∀ b, A.comp (OMA.S_arxiv_2607_19172.leftMul h b) ∈
      Set.range (OMA.S_arxiv_2607_19172.leftMul h)) ↔
      ∃ a, A = OMA.S_arxiv_2607_19172.leftMul h a ∧ ∀ b c, a * (b * c) = (a * b) * c := by
    constructor
    · intro hl
      obtain ⟨a, ha⟩ := hl 1
      have hA : ∀ x, A x = a * x := by
        intro x
        have := LinearMap.congr_fun ha x
        simpa [hL] using this.symm
      refine ⟨a, LinearMap.ext hA, ?_⟩
      intro b c
      obtain ⟨d, hd⟩ := hl b
      have h1 := LinearMap.congr_fun hd 1
      have h2 := LinearMap.congr_fun hd c
      simp only [hL, LinearMap.comp_apply, hA, mul_one] at h1 h2
      rw [← h2, h1]
    · rintro ⟨a, rfl, ha⟩ b
      exact ⟨a * b, LinearMap.ext fun x => by simp [hL, ha]⟩
  have key2 : (∀ b, (OMA.S_arxiv_2607_19172.leftMul h b).comp A ∈
      Set.range (OMA.S_arxiv_2607_19172.leftMul h)) ↔
      ∃ a, A = OMA.S_arxiv_2607_19172.leftMul h a ∧ ∀ b c, b * (a * c) = (b * a) * c := by
    constructor
    · intro hm
      obtain ⟨a, ha⟩ := hm 1
      have hA : ∀ x, A x = a * x := by
        intro x
        have := LinearMap.congr_fun ha x
        simpa [hL] using this.symm
      refine ⟨a, LinearMap.ext hA, ?_⟩
      intro b c
      obtain ⟨d, hd⟩ := hm b
      have h1 := LinearMap.congr_fun hd 1
      have h2 := LinearMap.congr_fun hd c
      simp only [hL, LinearMap.comp_apply, hA, mul_one] at h1 h2
      rw [← h2, h1]
    · rintro ⟨a, rfl, ha⟩ b
      exact ⟨b * a, LinearMap.ext fun x => by simp [hL, ha]⟩
  have key3 : (∀ b, A.comp (OMA.S_arxiv_2607_19172.leftMul h b) =
      (OMA.S_arxiv_2607_19172.leftMul h b).comp A) ↔
      ∃ a, (∀ b, A b = b * a) ∧ ∀ b c, b * (c * a) = (b * c) * a := by
    constructor
    · intro hr
      have hr' : ∀ b x, A (b * x) = b * A x := fun b x => LinearMap.congr_fun (hr b) x
      have hA : ∀ b, A b = b * A 1 := fun b => by simpa using hr' b 1
      refine ⟨A 1, hA, fun b c => ?_⟩
      calc b * (c * A 1) = b * A c := by rw [← hA c]
        _ = A (b * c) := (hr' b c).symm
        _ = (b * c) * A 1 := hA (b * c)
    · rintro ⟨a, hA, h3⟩ b
      ext x
      simp only [LinearMap.comp_apply, hL, hA, h3]
  intro L C left middle right
  refine ⟨key1, key2, key3, ?_⟩
  constructor
  · rintro ⟨hl, hr⟩
    obtain ⟨a, hAa, h1⟩ := key1.mp hl
    obtain ⟨a', hA', h3⟩ := key3.mp hr
    have hA : ∀ x, A x = a * x := fun x => by rw [hAa, hL]
    have haa : a' = a := by
      have := hA' 1
      rw [hA, mul_one, one_mul] at this
      exact this.symm
    subst haa
    have hc : ∀ b, a' * b = b * a' := fun b => by rw [← hA, hA']
    refine ⟨a', hAa, hc, h1, ?_, h3⟩
    intro b c
    calc b * (a' * c) = b * (c * a') := by rw [hc c]
      _ = (b * c) * a' := h3 b c
      _ = a' * (b * c) := (hc _).symm
      _ = (a' * b) * c := h1 b c
      _ = (b * a') * c := by rw [hc b]
  · rintro ⟨a, hAa, hc, h1, h2, h3⟩
    exact ⟨key1.mpr ⟨a, hAa, h1⟩, key3.mpr ⟨a, fun b => by rw [hAa, hL, hc], h3⟩⟩
