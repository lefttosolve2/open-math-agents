import OMAReductions.R_arxiv_2611_07082_R1

-- Reduction arxiv-2611.07082.R1.H2.R1 of step arxiv-2611.07082.R1.H2
-- Credit: @para1lel

/-!
Split the largest color class of a 3-colorable graph between the two sides of
its bisection, keeping the other two classes on opposite sides. Each part then
spans at most one quarter of its squared size. The gap to the conjectured
constant also covers graphs that can be made 3-colorable by deleting at most
`n² / 1000` edges.
-/

namespace OMA.R_arxiv_2611_07082_R1_H2_R1

open Finset OMA.S_arxiv_2611_07082

private theorem two_color_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B C : Finset (Fin n)) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) : edgesIn G (B ∪ C) ≤ B.card * C.card := by
  classical
  let pair (p : Fin n × Fin n) := s(p.1,p.2)
  have h : G.edgeFinset.filter (fun s => ∀ v ∈ s, v ∈ B ∪ C) ⊆ (B ×ˢ C).image pair := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hin⟩ := mem_filter.mp he
      have adj := G.mem_edgeFinset.mp hxy
      have hx := mem_union.mp (hin x (Sym2.mem_iff.mpr (Or.inl rfl)))
      have hy := mem_union.mp (hin y (Sym2.mem_iff.mpr (Or.inr rfl)))
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (hB _ hx _ hy adj).elim
      · exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩
      · exact mem_image.mpr ⟨(y,x), mem_product.mpr ⟨hy,hx⟩, Sym2.eq_swap⟩
      · exact (hC _ hx _ hy adj).elim
  exact ((card_le_card h).trans card_image_le).trans_eq (card_product B C)

private theorem part_sizes {n : ℕ} (B C K : Finset (Fin n))
    (bc : Disjoint B C) (bk : Disjoint B K) (ck : Disjoint C K)
    (cover : B ∪ C ∪ K = univ) (bmax : B.card ≤ K.card) (cmax : C.card ≤ K.card) :
    ∃ U ⊆ K, (B ∪ U).card = n / 2 ∧ (B ∪ U)ᶜ = C ∪ (K \ U) := by
  have bd (s : Finset (Fin n)) : s.card ≤ n := by simpa using card_le_card (subset_univ s)
  have bk' := card_union_of_disjoint bk
  have ck' := card_union_of_disjoint ck
  have bn := bd (B ∪ K)
  have cn := bd (C ∪ K)
  have split : Disjoint (B ∪ C) K := disjoint_union_left.mpr ⟨bk, ck⟩
  have cards : B.card + C.card + K.card = n := by
    rw [← card_union_of_disjoint bc, ← card_union_of_disjoint split, cover]
    simp
  obtain ⟨U, subU, sizeU⟩ := exists_subset_card_eq (s := K) (n := n / 2 - B.card) (by omega)
  refine ⟨U, subU, ?_, ?_⟩
  · rw [card_union_of_disjoint (bk.mono_right subU), sizeU]
    omega
  · ext v
    have allv : v ∈ B ∪ C ∪ K := by rw [cover]; exact mem_univ _
    simp only [mem_compl, mem_union, mem_sdiff] at allv ⊢
    have vb (hv : v ∈ B) : v ∉ C := disjoint_left.mp bc hv
    have vk (hv : v ∈ B) : v ∉ K := disjoint_left.mp bk hv
    have vc (hv : v ∈ C) : v ∉ K := disjoint_left.mp ck hv
    have vu (hv : v ∈ U) : v ∈ K := subU hv
    tauto

private theorem three_partition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcol : G.Colorable 3) : ∃ (A : Finset (Fin n)),
      A.card = n / 2 ∧ 4 * edgesIn G A ≤ A.card ^ 2 ∧ 4 * edgesIn G Aᶜ ≤ Aᶜ.card ^ 2 := by
  classical
  obtain ⟨col⟩ := hcol
  let F (c : Fin 3) : Finset (Fin n) := univ.filter (fun v => col v = c)
  have memF (c : Fin 3) (v : Fin n) : v ∈ F c ↔ col v = c := by simp [F]
  obtain ⟨c, _, maxc⟩ := exists_max_image (univ : Finset (Fin 3)) (fun c => (F c).card) ⟨0, mem_univ _⟩
  let i := c + 1
  let j := c + 2
  have inj : i ≠ j ∧ i ≠ c ∧ j ≠ c := by
    change c + 1 ≠ c + 2 ∧ c + 1 ≠ c ∧ c + 2 ≠ c
    exact (by decide : ∀ c : Fin 3, c + 1 ≠ c + 2 ∧ c + 1 ≠ c ∧ c + 2 ≠ c) c
  have both (x y : Fin 3) (hne : x ≠ y) : Disjoint (F x) (F y) := by
    refine disjoint_left.mpr fun v hx hy => hne ?_
    exact ((memF x v).mp hx).symm.trans ((memF y v).mp hy)
  have covered : F i ∪ F j ∪ F c = univ := by
    ext v
    simp only [mem_union, memF, mem_univ, iff_true]
    have cases : ∀ c d : Fin 3, (d = c + 1 ∨ d = c + 2) ∨ d = c := by decide
    exact cases c (col v)
  obtain ⟨U, hU, sizeA, complA⟩ := part_sizes (F i) (F j) (F c)
    (both _ _ inj.1) (both _ _ inj.2.1) (both _ _ inj.2.2) covered
    (maxc i (mem_univ _)) (maxc j (mem_univ _))
  have indep (c : Fin 3) (Q : Finset (Fin n)) (hq : Q ⊆ F c) :
      ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y := by
    intro x hx y hy h
    exact col.valid h (((memF c x).mp (hq hx)).trans ((memF c y).mp (hq hy)).symm)
  have pol (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
  refine ⟨F i ∪ U, sizeA, ?_, ?_⟩
  · rw [card_union_of_disjoint ((both _ _ inj.2.1).mono_right hU)]
    exact (Nat.mul_le_mul_left _ (two_color_bound G _ _ (indep i _ Subset.rfl) (indep c _ hU))).trans (pol _ _)
  · rw [complA, card_union_of_disjoint ((both _ _ inj.2.2).mono_right sdiff_subset)]
    exact (Nat.mul_le_mul_left _ (two_color_bound G _ _ (indep j _ Subset.rfl) (indep c _ sdiff_subset))).trans (pol _ _)

private def CloseToThree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
    H.Colorable 3 ∧ 1000 * (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2

private def Good {n : ℕ} (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∃ A : Finset (Fin n), A.card ≤ Aᶜ.card + 1 ∧ Aᶜ.card ≤ A.card + 1 ∧
    (edgesIn G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
    (edgesIn G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2

private theorem edge_count_add {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (A : Finset (Fin n)) :
    edgesIn G A ≤ edgesIn H A + (G.edgeFinset \ H.edgeFinset).card := by
  classical
  let EH := H.edgeFinset.filter fun s => ∀ v ∈ s, v ∈ A
  let M := G.edgeFinset \ H.edgeFinset
  have hsub : G.edgeFinset.filter (fun s => ∀ v ∈ s, v ∈ A) ⊆ EH ∪ M := by
    intro e he
    obtain ⟨heG, heA⟩ := mem_filter.mp he
    by_cases heH : e ∈ H.edgeFinset
    · exact mem_union_left _ (mem_filter.mpr ⟨heH, heA⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨heG, heH⟩)
  exact (card_le_card hsub).trans (card_union_le EH M)

private theorem close_case {n : ℕ} (hn : 100 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (close : CloseToThree G) : Good ε G := by
  obtain ⟨H, _, hcol, close⟩ := close
  obtain ⟨A, hs, hA, hB⟩ := three_partition H hcol
  have ht : Aᶜ.card = n - n / 2 := by rw [card_compl, Fintype.card_fin, hs]
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hnear : (1000 : ℝ) * (G.edgeFinset \ H.edgeFinset).card ≤ (n : ℝ) ^ 2 := by exact_mod_cast close
  have bound (B : Finset (Fin n)) (hB : 2 * B.card ≤ n + 1)
      (heB : 4 * edgesIn H B ≤ B.card ^ 2) :
      (edgesIn G B : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
    have bsize : (2 : ℝ) * B.card ≤ (n : ℝ) + 1 := by exact_mod_cast hB
    have small : (B.card : ℝ) ≤ 101 * n / 200 := by linarith
    have sqr : (B.card : ℝ) ^ 2 ≤ (101 * (n : ℝ) / 200) ^ 2 := by gcongr
    have heBR : (4 : ℝ) * edgesIn H B ≤ (B.card : ℝ) ^ 2 := by exact_mod_cast heB
    have hadd : (edgesIn G B : ℝ) ≤ edgesIn H B + (G.edgeFinset \ H.edgeFinset).card := by
      exact_mod_cast edge_count_add G H B
    nlinarith [mul_nonneg hε.le (sq_nonneg (n : ℝ)), sq_nonneg (n : ℝ)]
  exact ⟨A, by omega, by omega, bound A (by omega) hA, bound Aᶜ (by omega) hB⟩

/-- Graphs that are 4-colorable and far from being 3-colorable by edge deletion. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], G.CliqueFree 4 → ¬ G.CliqueFree 3 → G.Colorable 4 →
    ¬ CloseToThree G → Good ε G

/-- Graphs with chromatic number greater than four and far from being 3-colorable. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], G.CliqueFree 4 → ¬ G.CliqueFree 3 → ¬ G.Colorable 4 →
    ¬ CloseToThree G → Good ε G

theorem main : H1 → H2 → OMA.R_arxiv_2611_07082_R1.H2 := by
  classical
  intro h₁ h₂ ε hε
  obtain ⟨N₁, four⟩ := h₁ ε hε
  obtain ⟨N₂, higher⟩ := h₂ ε hε
  refine ⟨max 100 (max N₁ N₂), fun n hn G _ kfour _ tri => ?_⟩
  change Good ε G
  by_cases close : CloseToThree G
  · exact close_case (by omega) ε hε G close
  by_cases color : G.Colorable 4
  · exact four n (by omega) G kfour tri color close
  · exact higher n (by omega) G kfour tri color close

end OMA.R_arxiv_2611_07082_R1_H2_R1
