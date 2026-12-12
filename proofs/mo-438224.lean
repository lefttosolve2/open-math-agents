import OMAStatements.S_mo_438224
open OMA.S_mo_438224
theorem OMA.solution : type_of% @OMA.S_mo_438224.main := by
  classical
  intro W P R V m n Φ
  have candidate (A : (i : Fin m) → (Fin (n i) → W) → W) :
      IsALM R V n Φ A ↔ ∀ i x, A i x ∉ ⋃ q, mismatch R V (Φ i) x q :=
    ⟨fun h i x hw => by
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hw
      exact hq (h i x q), fun h i x q => by
      by_contra hq
      exact h i x (Set.mem_iUnion.mpr ⟨q,hq⟩)⟩
  have obstruction : (¬ ∃ A, IsALM R V n Φ A) ↔
      ∃ i x, (⋃ q, mismatch R V (Φ i) x q) = Set.univ := by
    constructor
    · intro h
      by_contra hn
      have e (i : Fin m) (x : Fin (n i) → W) :
          ∃ w, w ∉ ⋃ q, mismatch R V (Φ i) x q := by
        by_contra hnone
        push_neg at hnone
        exact hn ⟨i, x, Set.eq_univ_of_forall hnone⟩
      exact h ⟨fun i x => (e i x).choose, (candidate _).2 (fun i x => (e i x).choose_spec)⟩
    · rintro ⟨i,x,h⟩ ⟨A,hA⟩
      exact (candidate _).1 hA i x (h ▸ Set.mem_univ _)
  refine ⟨candidate, obstruction, ?_⟩
  intro inst
  rw [obstruction]
  constructor
  · rintro ⟨i,x,h⟩
    have e (w : W) : ∃ q, w ∈ mismatch R V (Φ i) x q :=
      Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp h w)
    let f (w : W) := (e w).choose
    refine ⟨i,x,Finset.univ.image f,Finset.card_image_le.trans_eq Finset.card_univ,Set.eq_univ_of_forall ?_⟩
    intro w
    exact Set.mem_iUnion.mpr ⟨f w, Set.mem_iUnion.mpr
      ⟨Finset.mem_image_of_mem f (Finset.mem_univ w), (e w).choose_spec⟩⟩
  · rintro ⟨i,x,s,_,h⟩
    refine ⟨i,x,Set.eq_univ_of_forall ?_⟩
    intro w
    obtain ⟨q,_,hq⟩ := Set.mem_iUnion₂.mp (h ▸ Set.mem_univ _)
    exact Set.mem_iUnion.2 ⟨q,hq⟩
