import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2

-- Step SumnerUniversalTournamentConjecture.sumner_conjecture.R2.H1: hypothesis H1 of reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R2
-- Credit: @dogaozden

/-- In a tournament-like relation on 2n - 2 points some point has at least n - 1 successors. -/
theorem OMA.SumnerStar.exists_big {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (n : ℕ) (hn : 2 ≤ n) (hV : Fintype.card V = 2 * n - 2)
    (hirr : ∀ v, ¬ r v v) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u)) :
    ∃ v, n - 1 ≤ (Finset.univ.filter (fun w => r v w)).card := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hV' : Fintype.card V = 2 * k + 2 := by rw [hV]; omega
  set A := (Finset.univ : Finset (V × V)).filter (fun p => r p.1 p.2) with hAdef
  set B := (Finset.univ : Finset (V × V)).filter (fun p => r p.2 p.1) with hBdef
  have hAsum : A.card = ∑ v : V, (Finset.univ.filter (fun w => r v w)).card := by
    simp only [hAdef, Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hAle : A.card ≤ (2 * k + 2) * k := by
    rw [hAsum]
    calc ∑ v : V, (Finset.univ.filter (fun w => r v w)).card ≤ ∑ _v : V, k :=
          Finset.sum_le_sum (fun v _ => by have := hcon v; omega)
      _ = (2 * k + 2) * k := by rw [Finset.sum_const, Finset.card_univ, hV', smul_eq_mul]
  have hBA : B.card = A.card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ <;> intro p <;> simp [hAdef, hBdef]
  have hU : A ∪ B = (Finset.univ : Finset V).offDiag := by
    ext ⟨u, v⟩
    simp only [hAdef, hBdef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    constructor
    · rintro (h | h) <;> intro huv <;> subst huv <;> exact hirr _ h
    · intro huv
      by_cases h : r u v
      · exact Or.inl h
      · exact Or.inr (by have := htot u v huv; tauto)
  have hD : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [hAdef, hBdef, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    by_cases huv : u = v
    · subst huv; exact hirr _ h1
    · exact (htot u v huv).1 h1 h2
  have hcard := Finset.card_union_add_card_inter A B
  rw [hU, Finset.disjoint_iff_inter_eq_empty.1 hD, Finset.card_empty, add_zero,
    Finset.offDiag_card, Finset.card_univ, hV', hBA] at hcard
  have h2 : (2 * k + 2) * (2 * k + 2) - (2 * k + 2) = (2 * k + 2) * (2 * k + 1) :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [h2] at hcard
  nlinarith

/-- A star with centre c and n - 1 leaves maps injectively onto a point v and n - 1 of its
successors. -/
theorem OMA.SumnerStar.star_map {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] (r : V → V → Prop) [DecidableRel r] (n : ℕ) (hW : Fintype.card W = n)
    (c : W) (v : V) (hirr : ¬ r v v) (hbig : n - 1 ≤ (Finset.univ.filter (fun w => r v w)).card) :
    ∃ f : W → V, Function.Injective f ∧ f c = v ∧ ∀ x, x ≠ c → r v (f x) := by
  have hE : ((Finset.univ : Finset W).erase c).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hW]
  obtain ⟨g⟩ : Nonempty (((Finset.univ : Finset W).erase c) ↪
      (Finset.univ.filter (fun w => r v w))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; omega)
  have hmem : ∀ x : W, x ≠ c → x ∈ (Finset.univ : Finset W).erase c := fun x hx => by simp [hx]
  have hval : ∀ x (hx : x ≠ c), r v (g ⟨x, hmem x hx⟩ : V) := fun x hx => by
    have := (g ⟨x, hmem x hx⟩).2
    exact (Finset.mem_filter.1 this).2
  refine ⟨fun x => if h : x = c then v else (g ⟨x, hmem x h⟩ : V), ?_, by simp, ?_⟩
  · intro a b hab
    by_cases ha : a = c <;> by_cases hb : b = c
    · rw [ha, hb]
    · simp only [dif_pos ha, dif_neg hb] at hab
      have hvb := hval b hb
      rw [← hab] at hvb
      exact absurd hvb hirr
    · simp only [dif_neg ha, dif_pos hb] at hab
      have hva := hval a ha
      rw [hab] at hva
      exact absurd hva hirr
    · simp only [dif_neg ha, dif_neg hb] at hab
      have := g.injective (Subtype.ext hab)
      simpa using congrArg Subtype.val this
  · intro x hx
    simp only [dif_neg hx]
    exact hval x hx

open SumnerUniversalTournamentConjecture in
theorem OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2.H1_holds : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2.H1 := by
  intro n hn W _ _ D _ hW _ hs V _ _ G _ hV hG
  obtain ⟨c, hc | hc⟩ := hs
  · obtain ⟨v, hv⟩ := OMA.SumnerStar.exists_big G.Adj n hn hV hG.1 hG.2
    obtain ⟨f, hf, hfc, hfx⟩ := OMA.SumnerStar.star_map G.Adj n hW c v (hG.1 v) hv
    refine ⟨⟨f, fun {a b} hab => ?_⟩, hf⟩
    obtain ⟨rfl, hb⟩ := (hc a b).1 hab
    rw [hfc]
    exact hfx b hb
  · obtain ⟨v, hv⟩ := OMA.SumnerStar.exists_big (fun a b => G.Adj b a) n hn hV hG.1
      (fun u w huw => hG.2 w u (Ne.symm huw))
    obtain ⟨f, hf, hfc, hfx⟩ := OMA.SumnerStar.star_map (fun a b => G.Adj b a) n hW c v (hG.1 v) hv
    refine ⟨⟨f, fun {a b} hab => ?_⟩, hf⟩
    obtain ⟨rfl, ha⟩ := (hc a b).1 hab
    rw [hfc]
    exact hfx a ha
