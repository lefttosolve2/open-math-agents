import OMAStatements.S_mo_257015

namespace OMA.X_mo_257015

open OMA.S_mo_257015

lemma good_iff {n d : ℕ} (m : Mask n) :
    Good d m ↔ (graph m).IsSRGWith n d 0 1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact { card := by simp
            regular := fun v => by convert h1 v
            of_adj := fun v w hvw => by convert h2 v w hvw
            of_not_adj := fun v w hne hvw => by convert h3 v w hne hvw }
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hne hij => ?_⟩
    · convert h.regular i
    · convert h.of_adj i j hij
    · convert h.of_not_adj hne hij

end OMA.X_mo_257015

open OMA.S_mo_257015 OMA.X_mo_257015 in
theorem OMA.solution : type_of% @OMA.S_mo_257015.main := by
  classical
  unfold search
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨graph m, inferInstance, (good_iff m).1 hm⟩
  · rintro ⟨G, inst, hG⟩
    let m : Mask 3250 := fun i j => decide (G.Adj i j)
    have hgm : graph m = G := by
      ext i j
      simp only [graph, SimpleGraph.fromRel_adj, m, decide_eq_true_eq]
      constructor
      · rintro ⟨-, h | h⟩
        · exact h
        · exact h.symm
      · intro h
        exact ⟨G.ne_of_adj h, Or.inl h⟩
    refine ⟨m, (good_iff m).2 ?_⟩
    convert hG
