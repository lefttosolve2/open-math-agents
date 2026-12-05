import OMAStatements.S_arxiv_2307_00416
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  classical
  intro R _ _ I
  let t : ℕ := OMA.S_arxiv_2307_00416.thickness I
  have ht : I.radical ^ t ≤ I := by
    exact Nat.find_spec (OMA.S_arxiv_2307_00416.thickness._proof_2 I)
  have hbound : ∀ P : {P : Ideal R // P.IsMaximal},
      OMA.S_arxiv_2307_00416.localThickness I P ≤ t := by
    intro P
    letI : P.val.IsPrime := P.property.isPrime
    let J := I.map (algebraMap R (Localization.AtPrime P.val))
    have hmap : J.radical ^ t ≤ J := by
      rw [← IsLocalization.map_radical (P.val.primeCompl) (Localization.AtPrime P.val) I]
      rw [← Ideal.map_pow]
      exact Ideal.map_mono ht
    change Nat.find _ ≤ t
    exact Nat.find_min' (OMA.S_arxiv_2307_00416.thickness._proof_2 J) hmap
  let n : ℕ := ⨆ P : {P : Ideal R // P.IsMaximal},
    OMA.S_arxiv_2307_00416.localThickness I P
  have hbdd : BddAbove (Set.range (fun P : {P : Ideal R // P.IsMaximal} =>
      OMA.S_arxiv_2307_00416.localThickness I P)) := by
    refine ⟨t, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact hbound P
  have hn : ∀ P : {P : Ideal R // P.IsMaximal},
      OMA.S_arxiv_2307_00416.localThickness I P ≤ n := by
    intro P
    exact le_ciSup hbdd P
  have hglobal : I.radical ^ n ≤ I := by
    apply Ideal.le_of_localization_maximal
    intro P hP
    letI : P.IsPrime := hP.isPrime
    let J := I.map (algebraMap R (Localization.AtPrime P))
    have hl : J.radical ^ (OMA.S_arxiv_2307_00416.localThickness I ⟨P, hP⟩) ≤ J := by
      change J.radical ^ Nat.find _ ≤ J
      exact Nat.find_spec (OMA.S_arxiv_2307_00416.thickness._proof_2 J)
    have hp : J.radical ^ n ≤ J.radical ^
        (OMA.S_arxiv_2307_00416.localThickness I ⟨P, hP⟩) := by
      exact Ideal.pow_le_pow_right (hn ⟨P, hP⟩)
    have hloc : J.radical ^ n ≤ J := hp.trans hl
    rw [Ideal.map_pow]
    rw [IsLocalization.map_radical P.primeCompl (Localization.AtPrime P) I]
    exact hloc
  have hle : t ≤ n := Nat.find_min' (OMA.S_arxiv_2307_00416.thickness._proof_2 I) hglobal
  have hnt : n ≤ t := by
    by_cases h : Nonempty {P : Ideal R // P.IsMaximal}
    · letI := h
      dsimp [n]
      exact ciSup_le hbound
    · have hi : IsEmpty {P : Ideal R // P.IsMaximal} := not_nonempty_iff.mp h
      letI := hi
      simp [n]
  exact le_antisymm hle hnt
