import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1

-- Credit: @dogaozden

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs in
theorem OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1.H1_holds : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1.H1 := by
  intro V _ _ _ G _ k hl ho _ hsym
  classical
  let S : SimpleGraph V := SimpleGraph.fromRel G.Adj
  have hSadj : ∀ u v, S.Adj u v ↔ G.Adj u v := by
    intro u v
    simp only [S, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact hsym _ _ h
    · intro h
      exact ⟨fun e => hl u (e ▸ h), Or.inl h⟩
  have hdeg : ∀ v, S.degree v = k := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← ho v]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset, hSadj]
  have hsum := S.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hn : k + 1 ≤ Fintype.card V := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have : (Finset.univ.filter (fun w => G.Adj v w)) ⊆ Finset.univ.erase v := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_erase.2 ⟨fun e => hl v (e ▸ hw), Finset.mem_univ _⟩
    have := Finset.card_le_card this
    rw [ho v, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
    have : 0 < Fintype.card V := Fintype.card_pos
    omega
  have hcard : (k + 1).choose 2 ≤ S.edgeFinset.card := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    apply Nat.div_le_of_le_mul
    rw [← hsum]
    exact Nat.mul_le_mul_right k hn
  let e : Fin ((k + 1).choose 2) → Sym2 V :=
    fun j => (S.edgeFinset.equivFin.symm (Fin.castLE hcard j) : Sym2 V)
  have he_inj : Function.Injective e := by
    intro i j hij
    have := S.edgeFinset.equivFin.symm.injective (Subtype.ext hij)
    exact Fin.castLE_injective hcard this
  have he_mem : ∀ j, e j ∈ S.edgeSet := by
    intro j
    have := (S.edgeFinset.equivFin.symm (Fin.castLE hcard j)).2
    exact SimpleGraph.mem_edgeFinset.1 this
  let p : Fin ((k + 1).choose 2) → V × V := fun j => Quot.out (e j)
  have hp : ∀ j, s((p j).1, (p j).2) = e j := fun j => Quot.out_eq (e j)
  have hpadj : ∀ j, G.Adj (p j).1 (p j).2 := by
    intro j
    have := he_mem j
    rw [← hp j, SimpleGraph.mem_edgeSet, hSadj] at this
    exact this
  refine ⟨fun _ => 2, fun j => ![(p j).1, (p j).2], fun j => ?_, fun i j hij => ?_⟩
  · refine ⟨le_rfl, ?_, ?_⟩
    · intro a b hab
      have hne : (p j).1 ≠ (p j).2 := fun h => hl _ (h ▸ hpadj j)
      fin_cases a <;> fin_cases b <;> simp_all
    · intro a
      fin_cases a
      · exact hpadj j
      · exact hsym _ _ (hpadj j)
  · rw [Set.disjoint_left]
    rintro ⟨x, y⟩ hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    apply hij
    apply he_inj
    rw [← hp i, ← hp j]
    have r0 : finRotate 2 0 = 1 := by decide
    have r1 : finRotate 2 1 = 0 := by decide
    rw [Sym2.eq_iff]
    fin_cases a <;> fin_cases b <;> simp [r0, r1] at ha hb <;> grind
