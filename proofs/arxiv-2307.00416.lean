import OMAStatements.S_arxiv_2307_00416

namespace OMA.X_arxiv_2307_00416
open OMA.S_arxiv_2307_00416

lemma bound_iff {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (n : ℕ) :
    thickness I ≤ n ↔ I.radical ^ n ≤ I := by
  classical
  constructor
  · intro h
    exact (Ideal.pow_le_pow_right h).trans (Nat.find_spec (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing))
  · intro hn
    unfold thickness
    exact Nat.find_min' _ hn

end OMA.X_arxiv_2307_00416

open OMA.S_arxiv_2307_00416 OMA.X_arxiv_2307_00416

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  intro R _ _ I
  letI (P : {P : Ideal R // P.IsMaximal}) : P.val.IsPrime := P.property.isPrime
  have hlocal (P : {P : Ideal R // P.IsMaximal}) (n : ℕ) :
      localThickness I P ≤ n ↔
      (I.radical ^ n).map (algebraMap R (Localization.AtPrime P.val)) ≤ I.map (algebraMap R (Localization.AtPrime P.val)) := by
    letI : P.val.IsPrime := P.property.isPrime
    rw [Ideal.map_pow, IsLocalization.map_radical P.val.primeCompl (Localization.AtPrime P.val)]
    exact bound_iff _ _
  have hb (P : {P : Ideal R // P.IsMaximal}) : localThickness I P ≤ thickness I :=
    (hlocal P _).mpr (Ideal.map_mono ((bound_iff I _).mp le_rfl))
  refine le_antisymm ((bound_iff I _).mpr ?_) (ciSup_le' hb)
  apply Ideal.le_of_localization_maximal
  intro P hP
  apply (hlocal ⟨P,hP⟩ _).mp
  exact le_ciSup ⟨thickness I,Set.forall_mem_range.2 hb⟩ ⟨P,hP⟩
