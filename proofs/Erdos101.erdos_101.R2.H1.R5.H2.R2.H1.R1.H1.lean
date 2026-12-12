import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R2_H1_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles

-- Count short intervals separately at each left endpoint. For the long ones,
-- sum the number of incident cuts, with ties counted by point multiplicity.
private lemma one_cut {α β : Type} [Fintype α] (x : α → ℝ)
    (F : Finset β) (u v : β → α) (h : ∀ e ∈ F, x (u e) < x (v e))
    (inj : Set.InjOn (fun e => (u e,v e)) F)
    (δ : ℝ) (hδ : 0 < δ) (hn : 0 < (Fintype.card α : ℝ))
    (hd : δ * (Fintype.card α : ℝ) ^ 2 ≤ F.card) :
    ∃ t : ℝ, ∃ T : Finset β, T ⊆ F ∧ δ ^ 2 / 8 * (Fintype.card α : ℝ) ^ 2 ≤ T.card ∧
      ∀ e ∈ T, x (u e) < t ∧ t ≤ x (v e) := by
  classical
  let n : ℝ := Fintype.card α
  let I (e : β) := univ.filter fun w => x (u e) < x w ∧ x w ≤ x (v e)
  let B := F.filter fun e => ((I e).card : ℝ) < δ / 2 * n
  let A (p : α) := B.filter fun e => u e = p
  have ha (p : α) : ((A p).card : ℝ) ≤ δ / 2 * n := by
    rcases (A p).eq_empty_or_nonempty with hh | hh
    · rw [hh, card_empty, Nat.cast_zero]; positivity
    obtain ⟨e,he,hmax⟩ := (A p).exists_max_image (fun f => x (v f)) hh
    obtain ⟨heB,hp⟩ := mem_filter.mp he
    have hc : (A p).card ≤ (I e).card := by
      apply card_le_card_of_injOn v
      · intro f hf
        obtain ⟨hfB,huf⟩ := mem_filter.mp hf
        exact mem_filter.mpr ⟨mem_univ _, by rw [hp, ← huf]; exact h f (mem_filter.mp hfB).1,
          hmax f hf⟩
      intro f hf g hg heq
      obtain ⟨hfB,huf⟩ := mem_filter.mp hf
      obtain ⟨hgB,hug⟩ := mem_filter.mp hg
      exact inj (mem_filter.mp hfB).1 (mem_filter.mp hgB).1 (Prod.ext (huf.trans hug.symm) heq)
    exact le_trans (Nat.cast_le.mpr hc) (mem_filter.mp heB).2.le
  have hb : (B.card : ℝ) ≤ δ / 2 * n ^ 2 := by
    have he : ∑ p, (A p).card = B.card := by
      simpa only [filter_true_of_mem (fun i _ => mem_univ (u i))] using
        sum_card_fiberwise_eq_card_filter B univ u
    calc
      _ = ∑ p, ((A p).card : ℝ) := by rw [← Nat.cast_sum, he]
      _ ≤ ∑ _p : α, δ / 2 * n := sum_le_sum fun p _ => ha p
      _ = _ := by simp [n]; ring
  let G := F \ B
  have hg : δ / 2 * n ^ 2 ≤ (G.card : ℝ) := by
    have eq : (G.card : ℝ) + B.card = F.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show B ⊆ F from filter_subset _ _)
    change δ * n ^ 2 ≤ _ at hd
    linarith
  let C (w : α) := G.filter fun e => w ∈ I e
  have hl : δ / 2 * n ^ 2 * (δ / 2 * n) ≤ ∑ w, ((C w).card : ℝ) := by
    calc
      _ ≤ (G.card : ℝ) * (δ / 2 * n) := mul_le_mul_of_nonneg_right hg (by positivity)
      _ = ∑ _e ∈ G, δ / 2 * n := by simp
      _ ≤ ∑ e ∈ G, ((I e).card : ℝ) := by
        apply sum_le_sum
        intro e he
        obtain ⟨hf,hb'⟩ := mem_sdiff.mp he
        exact le_of_not_gt fun hlt => hb' (mem_filter.mpr ⟨hf,hlt⟩)
      _ = _ := by
        simp only [C, ← sum_boole]
        rw [sum_comm]
        simp [I]
  have hw : ∃ w, δ ^ 2 / 8 * n ^ 2 ≤ ((C w).card : ℝ) := by
    by_contra! hsmall
    have hu : (∑ w, ((C w).card : ℝ)) ≤ n * (δ ^ 2 / 8 * n ^ 2) := by
      simpa [n] using sum_le_sum (s := univ) (fun w _ => (hsmall w).le)
    have hp : 0 < δ ^ 2 * n ^ 3 := by positivity
    linarith
  obtain ⟨w,hw⟩ := hw
  refine ⟨x w, C w, ?_, hw, ?_⟩
  · intro e he
    exact (mem_sdiff.mp (mem_filter.mp he).1).1
  intro e he
  exact (mem_filter.mp (mem_filter.mp he).2).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R2_H1_R1.H1 := by
  classical
  intro δ hδ
  refine ⟨(δ ^ 2 / 8) ^ 2 / 8, by positivity, 1, ?_⟩
  intro S hs _ F hd hf ho
  let x (p : S) := (p : ℝ²) 0
  have hn : 0 < (Fintype.card S : ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast hs
  have h₁ : Set.InjOn (fun e : S × S × S => (e.1,e.2.2)) F := by
    rintro ⟨a,b,c⟩ ha ⟨p,q,r⟩ hp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [hd.inj₁ ha hp]
  obtain ⟨a,U,hU,hu,ha⟩ := one_cut x F Prod.fst (fun e => e.2.2)
    (fun e he => (ho e he).1) h₁ δ hδ hn (by simpa only [Fintype.card_coe] using hf)
  have h₂ : Set.InjOn (fun e : S × S × S => (e.2.2,e.2.1)) U := by
    rintro ⟨a,b,c⟩ he ⟨p,q,r⟩ hp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [hd.inj₀ (hU he) (hU hp)]
  obtain ⟨b,T,hT,ht,hb⟩ := one_cut x U (fun e => e.2.2) (fun e => e.2.1)
    (fun e he => (ho e (hU he)).2) h₂ _ (by positivity) hn hu
  refine ⟨a,b,T,Subset.trans hT hU,by simpa only [Fintype.card_coe] using ht,?_⟩
  intro e he
  exact ⟨(ha e (hT he)).1,(ha e (hT he)).2,hb e he⟩
