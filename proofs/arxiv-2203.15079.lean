import OMAStatements.S_arxiv_2203_15079

namespace OMA.P_arxiv_2203_15079
open OMA.S_arxiv_2203_15079

private def walkEdges {V : Type} {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → List (V × V)
  | _, _, .nil => []
  | u, _, .cons (v := w) _ p => (u, w) :: walkEdges p

private lemma walkEdges_adj {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ e ∈ walkEdges p, G.Adj e.1 e.2 := by
  induction p with
  | nil => simp [walkEdges]
  | cons h p ih =>
    intro e he
    simp only [walkEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact h
    · exact ih e he

private lemma walkEdges_sum {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ((walkEdges p).map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum =
      vertexDivisor u - vertexDivisor v := by
  induction p with
  | nil => simp [walkEdges]
  | cons _ p ih =>
    simp only [walkEdges, List.map_cons, List.sum_cons, ih]
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

theorem solution : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), G.Connected → ∀ D : V → ℤ,
    (∑ v, D v) = 0 →
    ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
      (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = D := by
  intro V _ _ G hconn D hsum
  obtain ⟨v₀⟩ := hconn.nonempty
  have hpath : ∀ v : V, ∃ l : List (V × V),
      (∀ e ∈ l, G.Adj e.1 e.2) ∧
      (l.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum =
        vertexDivisor v - vertexDivisor v₀ := by
    intro v
    obtain ⟨p⟩ := hconn v v₀
    exact ⟨walkEdges p, walkEdges_adj p, walkEdges_sum p⟩
  have hscaled : ∀ (v : V) (c : ℤ), ∃ l : List (V × V),
      (∀ e ∈ l, G.Adj e.1 e.2) ∧
      (l.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum =
        c • (vertexDivisor v - vertexDivisor v₀) := by
    intro v c
    obtain ⟨l, hl_adj, hl_sum⟩ := hpath v
    have hnat : ∀ (n : ℕ) (l' : List (V × V)),
        (∀ e ∈ l', G.Adj e.1 e.2) →
        ∃ r : List (V × V), (∀ e ∈ r, G.Adj e.1 e.2) ∧
          (r.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum =
            (n : ℤ) • (l'.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum := by
      intro n l' hl'
      induction n with
      | zero => exact ⟨[], by simp, by simp⟩
      | succ m ih =>
        obtain ⟨r, hr_adj, hr_sum⟩ := ih
        refine ⟨l' ++ r, fun e he => ?_, ?_⟩
        · rcases List.mem_append.mp he with h | h
          · exact hl' e h
          · exact hr_adj e h
        · rw [List.map_append, List.sum_append, hr_sum, Nat.cast_succ, add_smul, one_smul, add_comm]
    rcases le_or_gt 0 c with hnn | hneg
    · obtain ⟨r, hr_adj, hr_sum⟩ := hnat c.toNat l hl_adj
      refine ⟨r, hr_adj, ?_⟩
      rw [hr_sum, hl_sum, Int.toNat_of_nonneg hnn]
    · let lrev := l.map Prod.swap
      have hlrev_adj : ∀ e ∈ lrev, G.Adj e.1 e.2 := by
        intro e he
        rcases List.mem_map.mp he with ⟨⟨a, b⟩, hab, rfl⟩
        exact (hl_adj (a, b) hab).symm
      have hlrev_sum : (lrev.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum =
          -(vertexDivisor v - vertexDivisor v₀) := by
        rw [← hl_sum]
        simp only [lrev, List.map_map]
        have hneg_map : ∀ xs : List (V × V),
            (xs.map ((fun e : V × V => vertexDivisor e.1 - vertexDivisor e.2) ∘ Prod.swap)).sum =
            -(xs.map (fun e : V × V => vertexDivisor e.1 - vertexDivisor e.2)).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons e xs ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, ih]
            ext x; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
        exact hneg_map l
      obtain ⟨r, hr_adj, hr_sum⟩ := hnat (-c).toNat lrev hlrev_adj
      refine ⟨r, hr_adj, ?_⟩
      rw [hr_sum, hlrev_sum, Int.toNat_of_nonneg (by omega), smul_neg, neg_smul, neg_neg]
  choose fl hfl_adj hfl_sum using fun v => hscaled v (D v)
  have hfinset : ∀ s : Finset V, ∃ edges : List (V × V),
      (∀ e ∈ edges, G.Adj e.1 e.2) ∧
      (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum =
        ∑ v ∈ s, D v • (vertexDivisor v - vertexDivisor v₀) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨edges, hadj, hsum_s⟩ := ih
      refine ⟨fl a ++ edges, fun e he => ?_, ?_⟩
      · rcases List.mem_append.mp he with h | h
        · exact hfl_adj a e h
        · exact hadj e h
      · rw [List.map_append, List.sum_append, hfl_sum a, hsum_s, Finset.sum_insert ha]
  obtain ⟨edges, hadj, heq⟩ := hfinset Finset.univ
  refine ⟨edges, hadj, ?_⟩
  rw [heq]
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vertexDivisor]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro v _ hvx
    simp [Pi.single_eq_of_ne (Ne.symm hvx)]
  · intro hx; exact absurd (Finset.mem_univ x) hx

end OMA.P_arxiv_2203_15079

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := OMA.P_arxiv_2203_15079.solution
