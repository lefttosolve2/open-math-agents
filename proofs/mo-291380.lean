import OMAStatements.S_mo_291380

namespace OMA.X_mo_291380

def adjRel (m : ℕ) : Fin m ⊕ Fin m → Fin m ⊕ Fin m → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr j => i.val = 0 ∧ j.val = 0
  | .inr i, .inl j => i.val = 0 ∧ j.val = 0
  | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val

def G (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj := adjRel m
  symm := ⟨fun u v h => by
    cases u with
    | inl i => cases v with
      | inl j => exact fun e => h e.symm
      | inr j => exact ⟨h.2, h.1⟩
    | inr i => cases v with
      | inl j => exact ⟨h.2, h.1⟩
      | inr j => exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl i => exact h rfl
    | inr i => simp only [adjRel] at h; omega⟩

def hn {m : ℕ} : Fin m ⊕ Fin m → ℕ
  | .inl _ => 0
  | .inr j => j.val + 1

theorem hn_adj {m : ℕ} {u v : Fin m ⊕ Fin m} (h : (G m).Adj u v) : hn v ≤ hn u + 1 := by
  cases u with
  | inl i => cases v with
    | inl j => simp [hn]
    | inr j =>
      have h' : i.val = 0 ∧ j.val = 0 := h
      simp only [hn]; omega
  | inr i => cases v with
    | inl j => simp [hn]
    | inr j =>
      have h' : i.val + 1 = j.val ∨ j.val + 1 = i.val := h
      simp only [hn]; omega

theorem hn_walk {m : ℕ} {u v : Fin m ⊕ Fin m} (p : (G m).Walk u v) :
    hn v ≤ hn u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := hn_adj h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem reach_inr (m : ℕ) (hm : 0 < m) :
    ∀ k (hk : k < m), (G m).Reachable (.inl ⟨0, hm⟩) (.inr ⟨k, hk⟩)
  | 0, hk => SimpleGraph.Adj.reachable (by simp [G, adjRel])
  | k + 1, hk => (reach_inr m hm k (by omega)).trans
      (SimpleGraph.Adj.reachable (by simp [G, adjRel]))

theorem reach_all (m : ℕ) (hm : 0 < m) (u : Fin m ⊕ Fin m) :
    (G m).Reachable (.inl ⟨0, hm⟩) u := by
  cases u with
  | inl i =>
    by_cases h : (⟨0, hm⟩ : Fin m) = i
    · subst h; rfl
    · exact SimpleGraph.Adj.reachable (by simpa [G, adjRel] using h)
  | inr j => exact reach_inr m hm j.val j.isLt

theorem conn (m : ℕ) (hm : 0 < m) : (G m).Connected := by
  have : Nonempty (Fin m ⊕ Fin m) := ⟨.inl ⟨0, hm⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro u v
  exact (reach_all m hm u).symm.trans (reach_all m hm v)

theorem dist_ge (m : ℕ) (hm : 0 < m) (u v : Fin m ⊕ Fin m) :
    hn v ≤ hn u + (G m).dist u v := by
  obtain ⟨p, hp⟩ := (conn m hm).exists_walk_length_eq_dist u v
  have := hn_walk p
  omega

theorem gauss (m : ℕ) : 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

end OMA.X_mo_291380

open OMA.X_mo_291380 in
theorem OMA.solution : type_of% @OMA.S_mo_291380.main := by
  intro m hm
  refine ⟨G m, conn m hm, fun i j hij => hij, ?_⟩
  have key : ∀ i j : Fin m, j.val + 1 ≤ (G m).dist (.inl i) (.inr j) ∧
      j.val + 1 ≤ (G m).dist (.inr j) (.inl i) := by
    intro i j
    have h1 := dist_ge m hm (.inl i) (.inr j)
    have h2 : (G m).dist (.inr j) (.inl i) = (G m).dist (.inl i) (.inr j) :=
      SimpleGraph.dist_comm
    simp only [hn] at h1
    omega
  have hS : ∑ j : Fin m, (j.val + 1) = ∑ j ∈ Finset.range m, (j + 1) :=
    Fin.sum_univ_eq_sum_range (fun j => j + 1) m
  have hlow : 2 * (m * ∑ j : Fin m, (j.val + 1)) ≤
      ∑ u : Fin m ⊕ Fin m, ∑ v : Fin m ⊕ Fin m, (G m).dist u v := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type]
    have A : m * ∑ j : Fin m, (j.val + 1) ≤
        ∑ i : Fin m, ∑ j : Fin m, (G m).dist (.inl i) (.inr j) := by
      have : ∑ i : Fin m, ∑ j : Fin m, (j.val + 1) ≤
          ∑ i : Fin m, ∑ j : Fin m, (G m).dist (.inl i) (.inr j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (key i j).1
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
    have B : m * ∑ j : Fin m, (j.val + 1) ≤
        ∑ j : Fin m, ∑ i : Fin m, (G m).dist (.inr j) (.inl i) := by
      have : ∑ j : Fin m, ∑ i : Fin m, (j.val + 1) ≤
          ∑ j : Fin m, ∑ i : Fin m, (G m).dist (.inr j) (.inl i) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => (key i j).2
      have e : ∑ j : Fin m, ∑ i : Fin m, (j.val + 1) = m * ∑ j : Fin m, (j.val + 1) := by
        rw [Finset.mul_sum]; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
      omega
    have C : ∑ i : Fin m, ∑ j : Fin m, (G m).dist (.inl i) (.inr j) ≤
        ∑ i : Fin m, (∑ i' : Fin m, (G m).dist (.inl i) (.inl i') +
          ∑ j : Fin m, (G m).dist (.inl i) (.inr j)) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left _ _
    have D : ∑ j : Fin m, ∑ i : Fin m, (G m).dist (.inr j) (.inl i) ≤
        ∑ j : Fin m, (∑ i : Fin m, (G m).dist (.inr j) (.inl i) +
          ∑ j' : Fin m, (G m).dist (.inr j) (.inr j')) :=
      Finset.sum_le_sum fun j _ => Nat.le_add_right _ _
    omega
  have g := gauss m
  rw [← hS] at g
  nlinarith
