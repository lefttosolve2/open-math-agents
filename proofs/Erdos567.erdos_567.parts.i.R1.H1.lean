import OMAReductions.R_Erdos567_erdos_567_parts_i_R1

-- Step Erdos567.erdos_567.parts.i.R1.H1: hypothesis H1 of reduction Erdos567.erdos_567.parts.i.R1
-- Credit: @rubencampanacho

open SimpleGraph

private lemma hypercube3_adj_cases {x y : Fin 3 → Bool} (h : (hypercube 3).Adj x y) :
    (y 0 = !(x 0) ∧ y 1 = x 1 ∧ y 2 = x 2) ∨
    (y 0 = x 0 ∧ y 1 = !(x 1) ∧ y 2 = x 2) ∨
    (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = !(x 2)) := by
  rw [hypercube_adj] at h
  have hsum : (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
      (if x 2 ≠ y 2 then 1 else 0) = 1 := by
    have heq : (Finset.univ.filter (fun i : Fin 3 => x i ≠ y i)).card =
        (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
        (if x 2 ≠ y 2 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]
    omega
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> simp_all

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

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_i_R1.H1 := by
  intro hH2
  obtain ⟨C₀, hC₀_ge, hC₀⟩ := hH2
  refine ⟨(C₀ : ℝ), by exact_mod_cast (by omega : 0 < C₀), ?_⟩
  intro n H inst hdeg
  have hiso : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := by
    intro v
    have hpos : 0 < (H.neighborFinset v).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (mem_neighborFinset H v w).mp hw⟩
  clear hdeg inst
  have hm : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card =
      H.edgeSet.ncard := card_ordered_edges_eq_ncard H
  have hram : graphRamsey Erdos567.Q3 H ≤
      C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
    apply Nat.sInf_le
    intro C
    rcases hC₀ n H hiso C with ⟨v, hvinj, hvadj⟩ | ⟨g, hginj, hgadj⟩
    · left
      refine ⟨{
        toHom := {
          toFun := fun x => v (x 0) (x 1) (x 2)
          map_rel' := by
            intro x y hadj
            rcases hypercube3_adj_cases hadj with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
            · rw [h0, h1, h2]; exact (hvadj (x 0) (x 1) (x 2)).1
            · rw [h0, h1, h2]; exact (hvadj (x 0) (x 1) (x 2)).2.1
            · rw [h0, h1, h2]; exact (hvadj (x 0) (x 1) (x 2)).2.2
        }
        injective' := by
          intro x y hxy
          have ht := @hvinj (x 0, x 1, x 2) (y 0, y 1, y 2) hxy
          ext i
          fin_cases i
          · exact congrArg Prod.fst ht
          · exact congrArg (fun t => t.2.1) ht
          · exact congrArg (fun t => t.2.2) ht
      }⟩
    · right
      refine ⟨{
        toHom := {
          toFun := g
          map_rel' := by
            intro u w hadj
            exact ⟨fun heq => H.ne_of_adj hadj (hginj heq), hgadj u w hadj⟩
        }
        injective' := hginj
      }⟩
  rw [hm] at hram
  exact_mod_cast hram
