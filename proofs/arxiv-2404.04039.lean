import OMAStatements.S_arxiv_2404_04039

open SimpleGraph OMA.S_arxiv_2404_04039

namespace OMA.P_arxiv_2404_04039

private def adj1b (u v : Fin 7) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 4) || (a == 0 && b == 5) ||
  (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 3 && b == 4) || (a == 4 && b == 5) ||
  (a == 0 && b == 6) || (a == 1 && b == 6) || (a == 2 && b == 6) || (a == 3 && b == 6) || (a == 4 && b == 6)

private def adj2b (u v : Fin 7) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 4) || (a == 0 && b == 5) ||
  (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 3 && b == 4) || (a == 4 && b == 5) ||
  (a == 0 && b == 6) || (a == 1 && b == 6) || (a == 3 && b == 6) || (a == 4 && b == 6) || (a == 5 && b == 6)

private def G1 : SimpleGraph (Fin 7) where
  Adj u v := adj1b u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 7, adj1b u v = true → adj1b v u = true := by decide
    exact fun u v huv => h u v huv⟩
  loopless := ⟨by
    have h : ∀ u : Fin 7, ¬ (adj1b u u = true) := by decide
    exact h⟩

private def G2 : SimpleGraph (Fin 7) where
  Adj u v := adj2b u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 7, adj2b u v = true → adj2b v u = true := by decide
    exact fun u v huv => h u v huv⟩
  loopless := ⟨by
    have h : ∀ u : Fin 7, ¬ (adj2b u u = true) := by decide
    exact h⟩

private instance : DecidableRel G1.Adj := fun u v => inferInstanceAs (Decidable (adj1b u v = true))
private instance : DecidableRel G2.Adj := fun u v => inferInstanceAs (Decidable (adj2b u v = true))

private def d1 : Fin 7 → Fin 7 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 2 | 0, 4 => 1 | 0, 5 => 1 | 0, 6 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 2 | 1, 5 => 2 | 1, 6 => 1
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 3 | 2, 6 => 1
  | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, 6 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 1
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 3 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 2
  | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 1 | 6, 3 => 1 | 6, 4 => 1 | 6, 5 => 2 | 6, 6 => 0

private def d2 : Fin 7 → Fin 7 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 2 | 0, 4 => 1 | 0, 5 => 1 | 0, 6 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 2 | 1, 5 => 2 | 1, 6 => 1
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 3 | 2, 6 => 2
  | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, 6 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 1
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 3 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 1
  | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 2 | 6, 3 => 1 | 6, 4 => 1 | 6, 5 => 1 | 6, 6 => 0

/-- Generic certificate proving `G.Reachable` and `G.dist = d` from 1-Lipschitz + step property. -/
private lemma dist_eq_of_cert {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → Fin n → ℕ)
    (h0 : ∀ u v, d u v = 0 → u = v)
    (hdiag : ∀ u, d u u = 0)
    (hlip : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (hstep : ∀ u v, 0 < d u v → ∃ w, G.Adj u w ∧ d w v + 1 = d u v) :
    (∀ u v, G.Reachable u v) ∧ (∀ u v, G.dist u v = d u v) := by
  have hwalk : ∀ k u v, d u v = k → ∃ p : G.Walk u v, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro u v h
      have huv := h0 u v h
      subst huv
      exact ⟨Walk.nil, rfl⟩
    | succ k ih =>
      intro u v h
      obtain ⟨w, hadj, hw⟩ := hstep u v (by omega)
      obtain ⟨p, hp⟩ := ih w v (by omega)
      exact ⟨Walk.cons hadj p, by simp [hp]⟩
  have hreach : ∀ u v, G.Reachable u v := fun u v =>
    let ⟨p, _⟩ := hwalk (d u v) u v rfl
    ⟨p⟩
  have hle_walk : ∀ {u v}, ∀ p : G.Walk u v, d u v ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp [hdiag]
    | @cons a b c hadj q ih =>
      have h1 := hlip a b c hadj
      simp only [Walk.length_cons]
      omega
  refine ⟨hreach, fun u v => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hwalk (d u v) u v rfl
    exact hp ▸ G.dist_le p
  · obtain ⟨p, hp⟩ := (hreach u v).exists_walk_length_eq_dist
    rw [← hp]
    exact hle_walk p

private lemma G1_cert : (∀ u v, G1.Reachable u v) ∧ (∀ u v, G1.dist u v = d1 u v) :=
  dist_eq_of_cert G1 d1 (by decide) (by decide) (by decide) (by decide)

private lemma G2_cert : (∀ u v, G2.Reachable u v) ∧ (∀ u v, G2.dist u v = d2 u v) :=
  dist_eq_of_cert G2 d2 (by decide) (by decide) (by decide) (by decide)

private lemma G1_connected : G1.Connected := ⟨G1_cert.1⟩
private lemma G2_connected : G2.Connected := ⟨G2_cert.1⟩

private lemma boundary_G1 : boundarySet G1 = {v : Fin 7 | v ≠ 6} := by
  ext v
  simp only [boundarySet, Set.mem_ofPred_eq, IsBoundaryVertex, G1_cert.2]
  revert v; decide

private lemma boundary_G2 : boundarySet G2 = {v : Fin 7 | v ≠ 6} := by
  ext v
  simp only [boundarySet, Set.mem_ofPred_eq, IsBoundaryVertex, G2_cert.2]
  revert v; decide

private lemma boundary_dist_eq :
    ∀ x ∈ boundarySet G1, ∀ y ∈ boundarySet G1, G1.dist x y = G2.dist x y := by
  intro x hx y hy
  rw [boundary_G1, Set.mem_ofPred_eq] at hx hy
  rw [G1_cert.2, G2_cert.2]
  revert x y hx hy; decide

private lemma not_iso : ¬ Nonempty (G1 ≃g G2) := by
  rintro ⟨e⟩
  have hdeg5 : G1.degree 5 = 2 := by decide
  have hdeg_e5 : G2.degree (e 5) = 2 := by
    rw [← hdeg5]
    exact e.degree_eq 5
  have he5 : e 5 = 2 := by
    have huniq : ∀ v : Fin 7, G2.degree v = 2 → v = 2 := by decide
    exact huniq (e 5) hdeg_e5
  have h50 : G2.Adj 2 (e 0) := by
    rw [← he5]; exact e.map_rel_iff.mpr (by decide : G1.Adj 5 0)
  have h54 : G2.Adj 2 (e 4) := by
    rw [← he5]; exact e.map_rel_iff.mpr (by decide : G1.Adj 5 4)
  have h04 : G2.Adj (e 0) (e 4) := e.map_rel_iff.mpr (by decide : G1.Adj 0 4)
  have hno_tri : ∀ u v : Fin 7, G2.Adj 2 u → G2.Adj 2 v → ¬ G2.Adj u v := by decide
  exact hno_tri (e 0) (e 4) h50 h54 h04

end OMA.P_arxiv_2404_04039

open OMA.P_arxiv_2404_04039 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2404_04039.main) := by
  intro h
  have hiso := h 7 (by norm_num) G1 G2 G1_connected G2_connected
    (by rw [boundary_G1, boundary_G2]) boundary_dist_eq
  exact not_iso hiso
