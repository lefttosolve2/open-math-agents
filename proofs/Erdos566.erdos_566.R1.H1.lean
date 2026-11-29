import OMAReductions.R_Erdos566_erdos_566_R1

-- Step Erdos566.erdos_566.R1.H1: hypothesis H1 of reduction Erdos566.erdos_566.R1
-- Credit: @rubencampanacho

open SimpleGraph
open scoped Classical

private lemma card_ordered_edges_eq_ncard {n : ℕ} (H : SimpleGraph (Fin n)) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card =
      H.edgeSet.ncard := by
  have hfin : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
  rw [hfin]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    rw [mem_edgeFinset]
    exact hp'.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have h₁ := (Finset.mem_filter.mp hp₁).2
    have h₂ := (Finset.mem_filter.mp hp₂).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exfalso
      rw [ha, hb] at h₁
      exact lt_asymm h₁.1 h₂.1
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := he
      have hne : u ≠ v := H.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩

private lemma card_induced_ordered_edges_eq_ncard {p : ℕ} (G : SimpleGraph (Fin p))
    (S : Finset (Fin p)) :
    ((S ×ˢ S).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).card =
      (G.induce (S : Set (Fin p))).edgeSet.ncard := by
  have hfin : (G.induce (S : Set (Fin p))).edgeSet.ncard =
      (G.induce (S : Set (Fin p))).edgeFinset.card := by
    rw [← Set.ncard_coe_finset (G.induce (S : Set (Fin p))).edgeFinset, coe_edgeFinset]
  rw [hfin]
  refine Finset.card_bij
    (fun e he => s(⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1⟩,
                   ⟨e.2, (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2⟩))
    ?_ ?_ ?_
  · intro e he
    have hcond := (Finset.mem_filter.mp he).2
    rw [mem_edgeFinset]
    exact hcond.2
  · intro e₁ he₁ e₂ he₂ heq
    have h₁ := (Finset.mem_filter.mp he₁).2
    have h₂ := (Finset.mem_filter.mp he₂).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
    · exfalso
      have ha' : e₁.1 = e₂.2 := congrArg Subtype.val ha
      have hb' : e₁.2 = e₂.1 := congrArg Subtype.val hb
      rw [ha', hb'] at h₁
      exact lt_asymm h₁.1 h₂.1
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.1 v.1 := he
      have hne : u.1 ≠ v.1 := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u.1, v.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨u.2, v.2⟩, hlt, hadj⟩, ?_⟩
        rfl
      · refine ⟨(v.1, u.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨v.2, u.2⟩, hgt, hadj.symm⟩, ?_⟩
        exact Sym2.eq_swap

theorem OMA.solution : OMA.R_Erdos566_erdos_566_R1.H1 := by
  intro hH2 p G hsparse
  have hsparse' : ∀ S : Finset (Fin p), 2 ≤ S.card →
      ((S ×ˢ S).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).card ≤ 2 * S.card - 3 := by
    intro S hS
    rw [card_induced_ordered_edges_eq_ncard G S]
    exact hsparse S hS
  obtain ⟨C₀, hC₀_ge, hC₀⟩ := hH2 p G hsparse'
  refine ⟨(C₀ : ℝ), by exact_mod_cast (by omega : 0 < C₀), ?_⟩
  intro n H inst hdeg
  have hiso : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := by
    intro v
    have hpos : 0 < (H.neighborFinset v).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (mem_neighborFinset H v w).mp hw⟩
  clear hdeg inst
  have hm : (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card =
      H.edgeSet.ncard := card_ordered_edges_eq_ncard H
  have hram : graphRamsey G H ≤
      C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card := by
    apply Nat.sInf_le
    intro C
    rcases hC₀ n H hiso C with ⟨f, hfinj, hfadj⟩ | ⟨g, hginj, hgadj⟩
    · left
      exact ⟨{ toHom := { toFun := f, map_rel' := fun hadj => hfadj _ _ hadj }, injective' := hfinj }⟩
    · right
      exact ⟨{
        toHom := {
          toFun := g
          map_rel' := fun hadj => ⟨fun heq => H.ne_of_adj hadj (hginj heq), hgadj _ _ hadj⟩
        }
        injective' := hginj
      }⟩
  rw [hm] at hram
  exact_mod_cast hram
