import OMAStatements.S_mo_166074

-- Problem: S(3,5) = 3 for unavoidable induced subgraphs (MathOverflow 166074)
-- Upstream: formal-conjectures statements/mo-166074.lean (declaration OMA.S_mo_166074.main)
-- Credit: @yhay81
-- Upper bound: the empty graph, the triangle and the path 0-1-2; a finite check over the ten
-- edges of a graph on five vertices. Lower bound: the complete and the empty graph force the
-- triangle and the empty graph into the family, and the 5-cycle avoids both.

namespace OMA.P166074

/-- The path `0 - 1 - 2` with centre `1`. -/
def P : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun a b => a = 1 ∨ b = 1

/-- The 5-cycle. -/
def C : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b => b = a + 1

instance : DecidableRel C.Adj := fun a b => by
  unfold C; simp only [SimpleGraph.fromRel_adj]; infer_instance

/-- The adjacency matrix of a graph on five vertices, given by its ten edges. -/
def M (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool) : Fin 5 → Fin 5 → Bool :=
  ![![false, b01, b02, b03, b04], ![b01, false, b12, b13, b14], ![b02, b12, false, b23, b24],
    ![b03, b13, b23, false, b34], ![b04, b14, b24, b34, false]]

theorem key : ∀ b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool,
    ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((M b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 a b = false ∧
          M b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 a c = false ∧
          M b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 b c = false) ∨
        (M b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 a b = true ∧
          M b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 a c = true ∧
          M b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 b c = true) ∨
        (M b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 a b = true ∧
          M b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 b c = true ∧
          M b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 a c = false)) := by
  decide +kernel

theorem emb {H : SimpleGraph (Fin 3)} {G : SimpleGraph (Fin 5)} (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ i j : Fin 3, G.Adj (![a, b, c] i) (![a, b, c] j) ↔ H.Adj i j) :
    Nonempty (H ↪g G) := by
  refine ⟨{ toFun := ![a, b, c], inj' := ?_, map_rel_iff' := fun {i j} => h i j }⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

end OMA.P166074

open OMA.P166074 in
theorem OMA.solution : type_of% @OMA.S_mo_166074.main := by
  constructor
  · refine ⟨![⊥, ⊤, P], fun G => ?_⟩
    classical
    have hM : ∀ i j, M (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
        (decide (G.Adj 0 4)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
        (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4)) i j = decide (G.Adj i j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [M] <;> exact G.adj_comm _ _
    obtain ⟨a, b, c, hab, hac, hbc, h⟩ := key (decide (G.Adj 0 1)) (decide (G.Adj 0 2))
      (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
    simp only [hM, decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨0, emb a b c hab hac hbc fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, G.adj_comm]
    · refine ⟨1, emb a b c hab hac hbc fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, G.adj_comm]
    · refine ⟨2, emb a b c hab hac hbc fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [P, h1, h2, h3, G.adj_comm]
  · rintro t ⟨H, hH⟩
    by_contra ht
    push Not at ht
    obtain ⟨i, ⟨f⟩⟩ := hH ⊤
    obtain ⟨j, ⟨g⟩⟩ := hH ⊥
    obtain ⟨k, ⟨e⟩⟩ := hH C
    have hi : ∀ u v : Fin 3, u ≠ v → (H i).Adj u v := fun u v huv => by
      rw [← f.map_adj_iff]; simpa using f.injective.ne huv
    have hj : ∀ u v : Fin 3, ¬ (H j).Adj u v := fun u v => by
      rw [← g.map_adj_iff]; simp
    have hij : i ≠ j := by
      rintro rfl; exact hj 0 1 (hi 0 1 (by decide))
    have hk : k = i ∨ k = j := by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have := i.isLt; have := j.isLt; have := k.isLt
      rcases (by omega : k.val = i.val ∨ k.val = j.val) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have tri : ∀ x y z : Fin 5, C.Adj x y → C.Adj x z → C.Adj y z → False := by decide
    have ind : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
        ¬ C.Adj x y → ¬ C.Adj x z → ¬ C.Adj y z → False := by decide
    rcases hk with rfl | rfl
    · exact tri (e 0) (e 1) (e 2) (e.map_adj_iff.2 (hi 0 1 (by decide)))
        (e.map_adj_iff.2 (hi 0 2 (by decide))) (e.map_adj_iff.2 (hi 1 2 (by decide)))
    · exact ind (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (fun h => hj 0 1 (e.map_adj_iff.1 h))
        (fun h => hj 0 2 (e.map_adj_iff.1 h)) (fun h => hj 1 2 (e.map_adj_iff.1 h))
