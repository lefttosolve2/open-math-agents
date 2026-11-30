import OMAReductions.R_VizingConjecture_vizing_conjecture_R2

/- Vizing's inequality when one factor is edgeless. A dominating set of
   the product must dominate every fiber separately. All finite vertex
   types, including empty types, are retained. -/

open SimpleGraph
open scoped BigOperators

namespace VizingEdgelessCertificate

/-- Uniform lower bounds on the fibers give a lower bound on the whole set. -/
lemma card_mul_le_card_of_fibers {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : Finset ι) (f : ι → κ) (m : ℕ)
    (h : ∀ k : κ, m ≤ (D.filter (fun i => f i = k)).card) :
    Fintype.card κ * m ≤ D.card := by
  calc
    Fintype.card κ * m = ∑ k : κ, m := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ ∑ k : κ, (D.filter (fun i => f i = k)).card :=
      Finset.sum_le_sum (fun k _ => h k)
    _ = D.card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        (Finset.sum_fiberwise D f (fun _ => (1 : ℕ)))

/-- If the first factor is edgeless, every first-coordinate fiber
contains a dominating set of the second factor. -/
lemma lower_bound_of_left_edgeless
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (hG : ∀ a a', ¬ G.Adj a a') :
    Fintype.card α * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  have hfiber (a : α) :
      H.dominationNumber ≤ (D.filter (fun p => p.1 = a)).card := by
    let F : Finset (α × β) := D.filter (fun p => p.1 = a)
    have hdom : H.IsDominating (F.image Prod.snd : Finset β) := by
      intro b
      rcases hD (a, b) with hab | ⟨⟨c, d⟩, hcd, hadj⟩
      · left
        change b ∈ F.image Prod.snd
        exact Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_filter.mpr ⟨hab, rfl⟩, rfl⟩
      · rw [boxProd_adj] at hadj
        rcases hadj with ⟨hac, _⟩ | ⟨hbd, hac⟩
        · exact (hG a c hac).elim
        · right
          refine ⟨d, ?_, hbd⟩
          change d ∈ F.image Prod.snd
          exact Finset.mem_image.mpr
            ⟨(c, d), Finset.mem_filter.mpr ⟨hcd, hac.symm⟩, rfl⟩
    exact (dominationNumber_le_of_isDominating H (F.image Prod.snd) hdom).trans
      Finset.card_image_le
  calc
    Fintype.card α * H.dominationNumber ≤ D.card :=
      card_mul_le_card_of_fibers D Prod.fst H.dominationNumber hfiber
    _ = (G □ H).dominationNumber := hcard

/-- If the second factor is edgeless, every second-coordinate fiber
contains a dominating set of the first factor. -/
lemma lower_bound_of_right_edgeless
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (hH : ∀ b b', ¬ H.Adj b b') :
    Fintype.card β * G.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  have hfiber (b : β) :
      G.dominationNumber ≤ (D.filter (fun p => p.2 = b)).card := by
    let F : Finset (α × β) := D.filter (fun p => p.2 = b)
    have hdom : G.IsDominating (F.image Prod.fst : Finset α) := by
      intro a
      rcases hD (a, b) with hab | ⟨⟨c, d⟩, hcd, hadj⟩
      · left
        change a ∈ F.image Prod.fst
        exact Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_filter.mpr ⟨hab, rfl⟩, rfl⟩
      · rw [boxProd_adj] at hadj
        rcases hadj with ⟨hac, hbd⟩ | ⟨hbd, _⟩
        · right
          refine ⟨c, ?_, hac⟩
          change c ∈ F.image Prod.fst
          exact Finset.mem_image.mpr
            ⟨(c, d), Finset.mem_filter.mpr ⟨hcd, hbd.symm⟩, rfl⟩
        · exact (hH b d hbd).elim
    exact (dominationNumber_le_of_isDominating G (F.image Prod.fst) hdom).trans
      Finset.card_image_le
  calc
    Fintype.card β * G.dominationNumber ≤ D.card :=
      card_mul_le_card_of_fibers D Prod.snd G.dominationNumber hfiber
    _ = (G □ H).dominationNumber := hcard

end VizingEdgelessCertificate

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R2.H1 := by
  intro α β _ _ _ _ G H hedge
  have hGcard : G.dominationNumber ≤ Fintype.card α := by
    simpa only [Finset.card_univ] using
      (SimpleGraph.dominationNumber_le_of_isDominating G Finset.univ
        (fun v => Or.inl (Finset.mem_univ v)))
  have hHcard : H.dominationNumber ≤ Fintype.card β := by
    simpa only [Finset.card_univ] using
      (SimpleGraph.dominationNumber_le_of_isDominating H Finset.univ
        (fun v => Or.inl (Finset.mem_univ v)))
  rcases hedge with hG | hH
  · exact (Nat.mul_le_mul_right H.dominationNumber hGcard).trans
      (VizingEdgelessCertificate.lower_bound_of_left_edgeless G H hG)
  · calc
      G.dominationNumber * H.dominationNumber ≤ G.dominationNumber * Fintype.card β :=
        Nat.mul_le_mul_left G.dominationNumber hHcard
      _ = Fintype.card β * G.dominationNumber := Nat.mul_comm _ _
      _ ≤ (G □ H).dominationNumber :=
        VizingEdgelessCertificate.lower_bound_of_right_edgeless G H hH
