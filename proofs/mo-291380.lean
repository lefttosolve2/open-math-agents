import OMAStatements.S_mo_291380

open OMA.S_mo_291380

namespace OMA.P_mo_291380

open scoped BigOperators

def ht (m : ℕ) : Fin m ⊕ Fin m → ℕ
  | .inl _ => 0
  | .inr j => j.val + 1

def G (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) :=
  SimpleGraph.fromRel (fun u v => ht m u ≤ ht m v + 1 ∧ ht m v ≤ ht m u + 1)

theorem adj_iff (m : ℕ) (u v : Fin m ⊕ Fin m) :
    (G m).Adj u v ↔ u ≠ v ∧ ht m u ≤ ht m v + 1 ∧ ht m v ≤ ht m u + 1 := by
  unfold G
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact ⟨h, a, b⟩
    · exact ⟨h, b, a⟩
  · rintro ⟨h, a, b⟩
    exact ⟨h, Or.inl ⟨a, b⟩⟩

theorem walk_bound (m : ℕ) : ∀ (u v : Fin m ⊕ Fin m) (p : (G m).Walk u v),
    ht m v ≤ ht m u + p.length := by
  intro u v p
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have := ((adj_iff m _ _).mp hadj).2.2
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem reach (m : ℕ) (hm : 0 < m) : ∀ w : Fin m ⊕ Fin m,
    (G m).Reachable (Sum.inl ⟨0, hm⟩) w := by
  have hr : ∀ (j : ℕ) (hj : j < m), (G m).Reachable (Sum.inl ⟨0, hm⟩) (Sum.inr ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      apply SimpleGraph.Adj.reachable
      rw [adj_iff]
      refine ⟨by simp, ?_, ?_⟩ <;> simp [ht]
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      apply SimpleGraph.Adj.reachable
      rw [adj_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have := congrArg Fin.val (Sum.inr.inj h)
        simp at this
      · simp [ht]
      · simp [ht]
  rintro (i | ⟨j, hj⟩)
  · by_cases h : (⟨0, hm⟩ : Fin m) = i
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      rw [adj_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro h'
        exact h (Sum.inl.inj h')
      · simp [ht]
      · simp [ht]
  · exact hr j hj

theorem conn (m : ℕ) (hm : 0 < m) : (G m).Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨_, reach m hm⟩

theorem gauss (m : ℕ) : m * m ≤ 2 * ∑ j ∈ Finset.range m, (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    nlinarith

end OMA.P_mo_291380

theorem OMA.solution : type_of% @OMA.S_mo_291380.main := by
  intro m hm
  refine ⟨OMA.P_mo_291380.G m, OMA.P_mo_291380.conn m hm, ?_, ?_⟩
  · intro i j hij
    rw [OMA.P_mo_291380.adj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hij (Sum.inl.inj h)
    · simp [OMA.P_mo_291380.ht]
    · simp [OMA.P_mo_291380.ht]
  · have hd : ∀ (i j : Fin m), j.val + 1 ≤ (OMA.P_mo_291380.G m).dist (Sum.inl i) (Sum.inr j) := by
      intro i j
      obtain ⟨p, hp⟩ := (OMA.P_mo_291380.conn m hm).exists_walk_length_eq_dist (Sum.inl i) (Sum.inr j)
      have := OMA.P_mo_291380.walk_bound m _ _ p
      simp only [OMA.P_mo_291380.ht] at this
      omega
    have hg := OMA.P_mo_291380.gauss m
    have h1 : ∑ i : Fin m, ∑ j : Fin m, (j.val + 1) = m * ∑ j ∈ Finset.range m, (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) m]
      simp
    have h2 : ∑ i : Fin m, ∑ j : Fin m, (j.val + 1) ≤
        ∑ u : Fin m ⊕ Fin m, ∑ v : Fin m ⊕ Fin m, (OMA.P_mo_291380.G m).dist u v := by
      rw [Fintype.sum_sum_type]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Fintype.sum_sum_type]
      refine le_trans ?_ (Nat.le_add_left _ _)
      exact Finset.sum_le_sum fun j _ => hd i j
    have h3 : m * (2 * m) ^ 2 ≤ 8 * (m * ∑ j ∈ Finset.range m, (j + 1)) := by
      have : m * (m * m) ≤ m * (2 * ∑ j ∈ Finset.range m, (j + 1)) := Nat.mul_le_mul_left m hg
      nlinarith
    rw [← h1] at h3
    exact le_trans h3 (Nat.mul_le_mul_left 8 h2)
