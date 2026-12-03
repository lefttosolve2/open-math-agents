import OMAStatements.S_mo_291380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291380.main := by
  intro m hm
  let z : Fin m := ⟨0, hm⟩
  let r : Fin m ⊕ Fin m → Fin m ⊕ Fin m → Prop := fun u v =>
    (∃ i j, u = .inl i ∧ v = .inl j) ∨ (u = .inl z ∧ v = .inr z) ∨
      (∃ i j : Fin m, u = .inr i ∧ v = .inr j ∧ j.val = i.val + 1)
  let φ : Fin m ⊕ Fin m → ℕ := Sum.elim (fun _ => 0) (fun j => j.val + 1)
  let G : SimpleGraph (Fin m ⊕ Fin m) := SimpleGraph.fromRel r
  have hadj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (r u v ∨ r v u) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  have hlip : ∀ u v, G.Adj u v → φ v ≤ φ u + 1 := by
    intro u v h
    rcases ((hadj u v).mp h).2 with
      (⟨i, j, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩) |
      (⟨i, j, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩)
    all_goals simp [φ, z]
    all_goals omega
  have hwalk : ∀ u v (p : G.Walk u v), φ v ≤ φ u + p.length := by
    intro u v p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  have hreach : ∀ w, G.Reachable (.inl z) w := by
    intro w
    rcases w with i | j
    · by_cases hi : i = z
      · rw [hi]
      · exact SimpleGraph.Adj.reachable ((hadj _ _).mpr ⟨by simpa [eq_comm] using hi,
          Or.inl (Or.inl ⟨z, i, rfl, rfl⟩)⟩)
    · obtain ⟨k, hk⟩ := j
      induction k with
      | zero =>
        exact SimpleGraph.Adj.reachable ((hadj _ _).mpr ⟨by simp,
          Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
      | succ k ih =>
        have hk' : k < m := by omega
        refine (ih hk').trans (SimpleGraph.Adj.reachable ((hadj _ _).mpr ⟨by simp, ?_⟩))
        exact Or.inl (Or.inr (Or.inr ⟨⟨k, hk'⟩, ⟨k + 1, hk⟩, rfl, rfl, rfl⟩))
  have hconn : G.Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨_, hreach⟩
  have hdist : ∀ u v, φ v ≤ φ u + G.dist u v := by
    intro u v
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    rw [← hp]
    exact hwalk u v p
  refine ⟨G, hconn, ?_, ?_⟩
  · intro i j hij
    exact (hadj _ _).mpr ⟨by simpa using hij, Or.inl (Or.inl ⟨i, j, rfl, rfl⟩)⟩
  · have hlow : ∀ i j : Fin m, j.val + 1 ≤ G.dist (.inl i) (.inr j) := by
      intro i j
      have := hdist (.inl i) (.inr j)
      simpa [φ] using this
    have hS : ∑ i : Fin m, ∑ j : Fin m, (j.val + 1) ≤
        ∑ u : Fin m ⊕ Fin m, ∑ v : Fin m ⊕ Fin m, G.dist u v := by
      rw [Fintype.sum_sum_type]
      calc ∑ i : Fin m, ∑ j : Fin m, (j.val + 1)
          ≤ ∑ i : Fin m, ∑ v : Fin m ⊕ Fin m, G.dist (.inl i) v := by
            apply Finset.sum_le_sum
            intro i _
            rw [Fintype.sum_sum_type]
            calc ∑ j : Fin m, (j.val + 1) ≤ ∑ j : Fin m, G.dist (.inl i) (.inr j) :=
                  Finset.sum_le_sum (fun j _ => hlow i j)
              _ ≤ _ := Nat.le_add_left _ _
        _ ≤ _ := Nat.le_add_right _ _
    have hgauss : ∑ j : Fin m, (j.val + 1) = ∑ k ∈ Finset.range m, (k + 1) :=
      Fin.sum_univ_eq_sum_range (fun k => k + 1) m
    have h2 := Finset.sum_range_id_mul_two m
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hgauss,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hS
    have hm1 : m * (m - 1) + m = m * m := by
      cases m with
      | zero => omega
      | succ n => simp; ring
    nlinarith
