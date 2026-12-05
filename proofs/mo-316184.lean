import OMAStatements.S_mo_316184
import Mathlib
open OMA.S_mo_316184
private theorem isolate (height : Ordinal) (hh : 0 < height) :
    ∃ lo hi : SignExpansion, lo.length = height ∧ hi.length = height ∧
      SignLT lo zeroExpansion ∧ SignLT zeroExpansion hi ∧
      ∀ s : SignExpansion, s.length < height →
        (SignLT lo s ∧ SignLT s hi ↔ s = zeroExpansion) := by
  classical
  let lo : SignExpansion := ⟨height, fun i => decide (0 < i.val)⟩
  let hi : SignExpansion := ⟨height, fun i => decide (i.val = 0)⟩
  have hl : SignLT lo zeroExpansion := by
    refine ⟨0, by simp, ?_⟩
    simp [digit, lo, zeroExpansion, hh]
  have hr : SignLT zeroExpansion hi := by
    refine ⟨0, by simp, ?_⟩
    simp [digit, hi, zeroExpansion, hh]
  refine ⟨lo, hi, rfl, rfl, hl, hr, ?_⟩
  intro s hs
  constructor
  · rintro ⟨hls, hsr⟩
    by_cases hz : s.length = 0
    · cases s with
      | mk len signs =>
        change len = 0 at hz
        subst len
        congr
        funext i
        exact (not_lt_zero i.property).elim
    · have hp : 0 < s.length := pos_iff_ne_zero.mpr hz
      cases hsig : s.signs ⟨0, hp⟩
      · rcases hls with ⟨i, he, hi'⟩
        by_cases h0 : i = 0
        · subst i
          simp [digit, lo, hh, hp, hsig] at hi'
        · have hip : 0 < i := pos_iff_ne_zero.mpr h0
          by_cases hil : i < s.length
          · have hih := hil.trans hs
            simp [digit, lo, hih, hip, hil] at hi'
            split at hi' <;> omega
          · have hle : s.length ≤ i := le_of_not_gt hil
            rcases hle.eq_or_lt with heq | hlt
            · subst i
              simp [digit, lo, hs, hp] at hi'
            · have hh' := he s.length hlt
              simp [digit, lo, hs, hp] at hh'
      · rcases hsr with ⟨i, he, hi'⟩
        by_cases h0 : i = 0
        · subst i
          simp [digit, hi, hh, hp, hsig] at hi'
        · by_cases hil : i < s.length
          · have hih := hil.trans hs
            simp [digit, hi, hih, h0, hil] at hi'
            split at hi' <;> omega
          · have hle : s.length ≤ i := le_of_not_gt hil
            rcases hle.eq_or_lt with heq | hlt
            · subst i
              simp [digit, hi, hs, hz] at hi'
            · have hh' := he s.length hlt
              simp [digit, hi, hs, hz] at hh'
  · rintro rfl
    exact ⟨hl, hr⟩
theorem OMA.solution : type_of% @OMA.S_mo_316184.main := by
  intro old height hh hbound hord
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    refine ⟨a, ?_, ?_⟩
    · intro j hj
      simp [digit, ordinalExpansion, hj, hj.trans ha]
    · simp [digit, ordinalExpansion, ha]
  · intro h
    exact (lt_irrefl height) (hbound _ h)
  · obtain ⟨lo, hi, hl, hr, hlo, hhi, h⟩ := isolate height hh
    exact ⟨lo, hi, fun hm => (lt_irrefl height) (hl ▸ hbound _ hm),
      fun hm => (lt_irrefl height) (hr ▸ hbound _ hm), hlo, hhi,
      fun s hm => h s (hbound s hm)⟩
