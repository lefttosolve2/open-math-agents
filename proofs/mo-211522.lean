import OMAStatements.S_mo_211522
import Mathlib

open OMA.S_mo_211522

/-- Generic counterexample: the complete graph K4 (planar, 4 vertices, 6 edges, each edge its own
generator). The 4 triangle labels are the relators, so every edge lies on a relator cycle. The two
Hamiltonian 4-cycles 0-1-2-3-0 and 0-1-3-2-0 cover all 6 edges, but their labels have a strictly
smaller normal closure: the homomorphism to Z/2 sending generators 0 and 5 to 1 kills both
4-cycle labels but not the triangle 0-1-2. -/
abbrev K4g : LGraph 6 where
  V := Fin 4
  E := Fin 6
  src := ![0, 0, 0, 1, 1, 2]
  tgt := ![1, 2, 3, 2, 3, 3]
  lab := id

abbrev triL : Fin 4 → List (K4g.E × Bool) :=
  ![[(0, true), (3, true), (1, false)], [(0, true), (4, true), (2, false)],
    [(1, true), (5, true), (2, false)], [(3, true), (5, true), (4, false)]]

abbrev ham1 : List (K4g.E × Bool) := [(0, true), (3, true), (5, true), (2, false)]
abbrev ham2 : List (K4g.E × Bool) := [(0, true), (4, true), (5, false), (1, false)]

def phi211 : FreeGroup (Fin 6) →* Multiplicative (ZMod 2) :=
  FreeGroup.lift (fun i : Fin 6 => if i = 0 ∨ i = 5 then Multiplicative.ofAdd (1 : ZMod 2) else 1)

lemma cyc_tri (j : Fin 4) : K4g.IsCycle (triL j) := by
  unfold LGraph.IsCycle LGraph.start LGraph.finish
  fin_cases j <;> simp [K4g, triL, List.Chain', List.isChain_cons_cons]

lemma cyc_h1 : K4g.IsCycle ham1 := by
  unfold LGraph.IsCycle LGraph.start LGraph.finish
  simp [K4g, ham1, List.Chain', List.isChain_cons_cons]

lemma cyc_h2 : K4g.IsCycle ham2 := by
  unfold LGraph.IsCycle LGraph.start LGraph.finish
  simp [K4g, ham2, List.Chain', List.isChain_cons_cons]

lemma phi_h1 : phi211 (K4g.label ham1) = 1 := by
  simp [LGraph.label, ham1, K4g, phi211]
  decide

lemma phi_h2 : phi211 (K4g.label ham2) = 1 := by
  simp [LGraph.label, ham2, K4g, phi211]

lemma phi_t0 : phi211 (K4g.label (triL 0)) ≠ 1 := by
  simp [LGraph.label, triL, K4g, phi211]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro h
  have := h 6 4 (fun j => K4g.label (triL j)) K4g (fun i => ⟨triL i, cyc_tri i, rfl⟩)
    ({ham1, ham2} : Set (List (K4g.E × Bool))) (by
      intro c hc
      rcases hc with rfl | rfl
      · exact cyc_h1
      · exact cyc_h2) (by
      intro e
      change Fin 6 at e
      fin_cases e
      · exact ⟨ham1, by simp, by simp [ham1, ham2]⟩
      · exact ⟨ham2, by simp, by simp [ham1, ham2]⟩
      · exact ⟨ham1, by simp, by simp [ham1, ham2]⟩
      · exact ⟨ham1, by simp, by simp [ham1, ham2]⟩
      · exact ⟨ham2, by simp, by simp [ham1, ham2]⟩
      · exact ⟨ham1, by simp, by simp [ham1, ham2]⟩)
  have hle : Subgroup.normalClosure (K4g.label '' {ham1, ham2}) ≤ phi211.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨c, hc, rfl⟩
    rcases hc with rfl | rfl
    · exact phi_h1
    · exact phi_h2
  have hmem : K4g.label (triL 0) ∈ Subgroup.normalClosure (Set.range (fun j => K4g.label (triL j))) :=
    Subgroup.subset_normalClosure ⟨0, rfl⟩
  rw [← this] at hmem
  exact phi_t0 (hle hmem)
