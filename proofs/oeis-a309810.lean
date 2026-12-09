import OMAStatements.S_oeis_a309810

open OMA.S_oeis_a309810
open scoped BigOperators

private def squareResidues : Finset (ZMod 120) :=
  {0, 1, 4, 9, 16, 24, 25, 36, 40, 49, 60, 64, 76, 81, 84, 96, 100, 105}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem squareResidues_complete : ∀ t : ZMod 120, t * t ∈ squareResidues := by
  decide

private def oppositeCandidates (e : ZMod 120) : Finset (ZMod 120) :=
  squareResidues.filter fun x => 2 * e - x ∈ squareResidues

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem oppositeCandidates_card :
    ∀ e : ZMod 120, e ∈ squareResidues → (oppositeCandidates e).card ≤ 6 := by
  decide

private theorem mem_squareResidues {a : ZMod 120} (ha : IsSquare a) : a ∈ squareResidues := by
  obtain ⟨r, rfl⟩ := ha
  exact squareResidues_complete r

theorem OMA.solution : type_of% @OMA.S_oeis_a309810.main := by
  refine ⟨120, by decide, by decide, ?_⟩
  rintro ⟨x, s, hinj, hsquares, hr, hc, hd, ha⟩
  have r0 := hr (0 : Fin 3)
  have r1 := hr (1 : Fin 3)
  have r2 := hr (2 : Fin 3)
  have c1 := hc (1 : Fin 3)
  simp only [Fin.sum_univ_three] at r0 r1 r2 c1 hd ha
  change x (0, 2) + x (1, 1) + x (2, 0) = s at ha
  let e := x (1, 1)
  have hcenter : s = 3 * e := by
    dsimp [e]
    linear_combination r0 + r2 - c1 - hd - ha
  have hopp (i j : Fin 3) : 2 * e - x (i, j) = x (2 - i, 2 - j) := by
    fin_cases i <;> fin_cases j
    · change 2 * e - x (0, 0) = x (2, 2)
      dsimp [e] at hcenter ⊢
      linear_combination -hd - hcenter
    · change 2 * e - x (0, 1) = x (2, 1)
      dsimp [e] at hcenter ⊢
      linear_combination -c1 - hcenter
    · change 2 * e - x (0, 2) = x (2, 0)
      dsimp [e] at hcenter ⊢
      linear_combination -ha - hcenter
    · change 2 * e - x (1, 0) = x (1, 2)
      dsimp [e] at hcenter ⊢
      linear_combination -r1 - hcenter
    · change 2 * e - e = e
      ring
    · change 2 * e - x (1, 2) = x (1, 0)
      dsimp [e] at hcenter ⊢
      linear_combination -r1 - hcenter
    · change 2 * e - x (2, 0) = x (0, 2)
      dsimp [e] at hcenter ⊢
      linear_combination -ha - hcenter
    · change 2 * e - x (2, 1) = x (0, 1)
      dsimp [e] at hcenter ⊢
      linear_combination -c1 - hcenter
    · change 2 * e - x (2, 2) = x (0, 0)
      dsimp [e] at hcenter ⊢
      linear_combination -hd - hcenter
  have himage : Finset.univ.image x ⊆ oppositeCandidates e := by
    intro a haImage
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp haImage
    refine Finset.mem_filter.mpr ⟨mem_squareResidues (hsquares (i, j)), ?_⟩
    rw [hopp]
    exact mem_squareResidues (hsquares (2 - i, 2 - j))
  have hcard : (Finset.univ.image x).card = 9 := by
    rw [Finset.card_image_of_injective _ hinj]
    decide
  have hle := Finset.card_le_card himage
  rw [hcard] at hle
  have hbound := oppositeCandidates_card e (mem_squareResidues (hsquares (1, 1)))
  omega
