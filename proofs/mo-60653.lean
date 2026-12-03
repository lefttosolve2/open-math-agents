import OMAStatements.S_mo_60653

open Finset OMA.S_mo_60653

private theorem admissible_iff_rope (l b n : ℕ) (T : Finset (Vertex l b)) :
    rope n T ↔ ∃ W ∈ admissible l b n, T ⊆ W := by
  classical
  constructor
  · rintro ⟨W, hT, H, hsub, hc, hsize⟩
    refine ⟨W, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩, hT⟩
    have hV := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hV
    exact ⟨hV.trans (Nat.add_le_add_right hsize 1), hc.mono hsub⟩
  · rintro ⟨W, hW, hT⟩
    have ⟨hsize, hconnected⟩ := (mem_filter.mp hW).2
    obtain ⟨H, hH, htree⟩ := hconnected.exists_isTree_le
    let := Fintype.ofFinite H.edgeSet
    have hh := htree.card_edgeFinset
    have hCard : Nat.card (↥(W : Set (Vertex l b))) = W.card := by
      change Nat.card (↥W) = W.card
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hCard] at hh
    exact ⟨W, hT, H, hH, htree.connected, by omega⟩

private theorem count (l b k n : ℕ) : (successes l b k n).card = formula l b k n := by
  classical
  let A := admissible l b n
  have hup : successes l b k n = A.biUnion fun W => W.powersetCard k := by
    ext T
    simp only [successes, mem_filter, mem_powersetCard, subset_univ, true_and, mem_biUnion]
    rw [admissible_iff_rope]
    constructor
    · rintro ⟨hcard, W, hW, hTW⟩
      exact ⟨W, hW, hTW, hcard⟩
    · rintro ⟨W, hW, hTW, hcard⟩
      exact ⟨hcard, W, hW, hTW⟩
  have inter (s : Finset (Finset (Vertex l b))) (hs : s.Nonempty) :
      s.inf' hs (fun W => W.powersetCard k) = (s.inf' hs id).powersetCard k := by
    ext T
    simp only [mem_inf', mem_powersetCard, subset_iff]
    constructor
    · intro h
      obtain ⟨W, hW⟩ := hs
      exact ⟨fun x hx U hU => (h U hU).1 hx, (h W hW).2⟩
    · rintro ⟨hsub, hk⟩ W hW
      exact ⟨fun _ hx => hsub hx W hW, hk⟩
  rw [hup, inclusion_exclusion_card_biUnion, formula]
  congr 1
  funext t
  rw [inter, card_powersetCard]

theorem OMA.solution : type_of% @OMA.S_mo_60653.main := by
  refine ⟨admissible_iff_rope, count, ?_⟩
  intro l b k n hk
  refine ⟨Nat.choose_pos hk, ?_⟩
  unfold probability
  exact congrArg (fun z : ℤ => (z : ℚ) / ((l*b).choose k : ℚ)) (count l b k n)
