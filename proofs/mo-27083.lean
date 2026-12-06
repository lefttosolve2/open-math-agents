import OMAStatements.S_mo_27083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_27083.main := by
  intro V _ _ G v hconn
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have endpoints_mem : ∀ {a b : V} (p : G.Walk a b) {x y : V},
      s(x, y) ∈ p.edges → x ∈ p.support ∧ y ∈ p.support := by
    intro a b p
    induction p with
    | nil =>
        intro x y h
        simp at h
    | @cons u z b hAdj p ih =>
        intro x y hxy
        have hu : u ∈ (SimpleGraph.Walk.cons hAdj p).support := by
          simp
        have hz : z ∈ (SimpleGraph.Walk.cons hAdj p).support := by
          simp
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
        rcases hxy with hxy | hxy
        · rcases Sym2.eq_iff.mp hxy with h | h
          · rcases h with ⟨rfl, rfl⟩
            exact ⟨hu, hz⟩
          · rcases h with ⟨rfl, rfl⟩
            exact ⟨hz, hu⟩
        · have hp := ih hxy
          constructor
          · simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            exact Or.inr hp.1
          · simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            exact Or.inr hp.2
  have exists_cross : ∀ {a b : V} (w : G.Walk v v) (p : G.Walk a b),
      a ∈ w.support → b ∉ w.support →
      ∃ x y : V, G.Adj x y ∧ x ∈ w.support ∧ y ∉ w.support := by
    intro a b w p
    induction p with
    | nil =>
        intro ha hb
        exact (hb ha).elim
    | @cons u z b hAdj p ih =>
        intro ha hb
        by_cases hz : z ∈ w.support
        · exact ih hz hb
        · exact ⟨u, z, hAdj, ha, hz⟩
  have split_walk : ∀ {a b : V} (p : G.Walk a b) {x : V},
      x ∈ p.support → ∃ (q : G.Walk a x) (r : G.Walk x b),
        q.append r = p := by
    intro a b p
    induction p with
    | nil =>
        intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst x
        exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.nil, by simp⟩
    | @cons u z b hAdj p ih =>
        intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.cons hAdj p, by simp⟩
        · obtain ⟨q, r, hqr⟩ := ih hx
          refine ⟨SimpleGraph.Walk.cons hAdj q, r, ?_⟩
          rw [SimpleGraph.Walk.cons_append, hqr]
  have build : ∀ n : ℕ, ∀ w : G.Walk v v,
      (∀ e : Sym2 V, e ∈ G.edgeSet →
        w.edges.count e = 0 ∨ w.edges.count e = 2) →
      (G.edgeFinset.filter (fun e => w.edges.count e = 0)).card = n →
      ∃ w' : G.Walk v v, ∀ e : Sym2 V, e ∈ G.edgeSet →
        w'.edges.count e = 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro w hgood hn
        by_cases hzeroCard :
            (G.edgeFinset.filter (fun e => w.edges.count e = 0)).card = 0
        · refine ⟨w, ?_⟩
          intro e he
          have henot : e ∉ G.edgeFinset.filter (fun e => w.edges.count e = 0) := by
            rw [Finset.card_eq_zero.mp hzeroCard]
            simp
          have hne : w.edges.count e ≠ 0 := by
            intro hcount
            apply henot
            exact Finset.mem_filter.mpr ⟨by simpa using he, hcount⟩
          rcases hgood e he with h0 | h2
          · exact (hne h0).elim
          · exact h2
        · have hpos : 0 < (G.edgeFinset.filter (fun e => w.edges.count e = 0)).card :=
            Nat.pos_of_ne_zero hzeroCard
          obtain ⟨e, heFilter⟩ := Finset.card_pos.mp hpos
          have heEdge : e ∈ G.edgeSet := by
            have he' := (Finset.mem_filter.mp heFilter).1
            simpa using he'
          have heZero : w.edges.count e = 0 := (Finset.mem_filter.mp heFilter).2
          have next : ∃ x y : V, G.Adj x y ∧ x ∈ w.support ∧
              w.edges.count s(x, y) = 0 := by
            induction e using Sym2.ind with
            | _ x y =>
                have hxy : G.Adj x y := G.mem_edgeSet.mp heEdge
                by_cases hx : x ∈ w.support
                · exact ⟨x, y, hxy, hx, heZero⟩
                by_cases hy : y ∈ w.support
                · refine ⟨y, x, hxy.symm, hy, ?_⟩
                  simpa only [Sym2.eq_swap] using heZero
                · obtain ⟨p⟩ := hconn.preconnected v x
                  obtain ⟨a, b, hab, ha, hb⟩ :=
                    exists_cross w p w.start_mem_support hx
                  have habZero : w.edges.count s(a, b) = 0 := by
                    by_contra hne
                    have hmem : s(a, b) ∈ w.edges := by
                      by_contra hnot
                      exact hne (List.count_eq_zero.mpr hnot)
                    exact hb (endpoints_mem w hmem).2
                  exact ⟨a, b, hab, ha, habZero⟩
          obtain ⟨x, y, hxy, hx, hxyZero⟩ := next
          have hxyEdge : s(x, y) ∈ G.edgeSet := G.mem_edgeSet.mpr hxy
          let d : G.Walk x x :=
            SimpleGraph.Walk.cons hxy
              (SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil)
          obtain ⟨q, r, hqr⟩ := split_walk w hx
          let w₁ : G.Walk v v := q.append (d.append r)
          have hcount (e : Sym2 V) :
              w₁.edges.count e = w.edges.count e + d.edges.count e := by
            have hde := congrArg (fun z : G.Walk v v => z.edges.count e) hqr
            simp only [SimpleGraph.Walk.edges_append, List.count_append] at hde
            simp only [w₁, SimpleGraph.Walk.edges_append, List.count_append]
            omega
          have hedges : d.edges = [s(x, y), s(x, y)] := by
            simp [d]
          have hdSame : d.edges.count s(x, y) = 2 := by
            rw [hedges]
            simp
          have hdOther {e : Sym2 V} (he : e ≠ s(x, y)) :
              d.edges.count e = 0 := by
            have he' : s(x, y) ≠ e := Ne.symm he
            rw [hedges]
            simp [he']
          have hnewSame : w₁.edges.count s(x, y) = 2 := by
            calc
              w₁.edges.count s(x, y) =
                  w.edges.count s(x, y) + d.edges.count s(x, y) := hcount _
              _ = 2 := by simp only [hxyZero, hdSame, Nat.zero_add]
          have hnewOther {e : Sym2 V} (he : e ≠ s(x, y)) :
              w₁.edges.count e = w.edges.count e := by
            calc
              w₁.edges.count e = w.edges.count e + d.edges.count e := hcount e
              _ = w.edges.count e := by rw [hdOther he, Nat.add_zero]
          have hgood₁ : ∀ e : Sym2 V, e ∈ G.edgeSet →
              w₁.edges.count e = 0 ∨ w₁.edges.count e = 2 := by
            intro e he
            by_cases hee : e = s(x, y)
            · subst e
              exact Or.inr hnewSame
            · rw [hnewOther hee]
              exact hgood e he
          have hmemOld : s(x, y) ∈
              G.edgeFinset.filter (fun e => w.edges.count e = 0) := by
            exact Finset.mem_filter.mpr ⟨by simpa using hxyEdge, hxyZero⟩
          have hfilter :
              G.edgeFinset.filter (fun e => w₁.edges.count e = 0) =
                (G.edgeFinset.filter (fun e => w.edges.count e = 0)).erase s(x, y) := by
            ext e
            by_cases he : e = s(x, y)
            · subst e
              simp [hnewSame]
            · have hnew := hnewOther he
              simp only [Finset.mem_filter, Finset.mem_erase, hnew]
              constructor
              · intro h
                exact ⟨he, h⟩
              · intro h
                exact h.2
          have hlt : (G.edgeFinset.filter (fun e => w₁.edges.count e = 0)).card < n := by
            have holdPos : 0 < (G.edgeFinset.filter (fun e => w.edges.count e = 0)).card :=
              Finset.card_pos.mpr ⟨s(x, y), hmemOld⟩
            rw [hfilter, Finset.card_erase_of_mem hmemOld]
            omega
          obtain ⟨w₂, hw₂⟩ := ih _ hlt w₁ hgood₁ rfl
          exact ⟨w₂, hw₂⟩
  refine build _ (SimpleGraph.Walk.nil : G.Walk v v) ?_ rfl
  intro e _
  simp
