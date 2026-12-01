import OMAStatements.S_arxiv_2203_15079

open OMA.S_arxiv_2203_15079

private def edgeSums {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    AddSubmonoid (V → ℤ) where
  carrier := {D | ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
    (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = D}
  zero_mem' := ⟨[], by simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨es, hes, rfl⟩ ⟨fs, hfs, rfl⟩
    refine ⟨es ++ fs, ?_, by simp⟩
    intro e he
    exact (List.mem_append.mp he).elim (hes e) (hfs e)

private lemma diffMem {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (h : G.Reachable u v) :
    vertexDivisor u - vertexDivisor v ∈ edgeSums G := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => simpa using (edgeSums G).zero_mem
  | @tail a b _ hab ih =>
    have he : vertexDivisor a - vertexDivisor b ∈ edgeSums G :=
      ⟨[(a, b)], by simpa, by simp⟩
    simpa only [sub_add_sub_cancel] using (edgeSums G).add_mem ih he

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hG D hD
  let s : V := hG.nonempty.some
  have hterm (v : V) : D v • (vertexDivisor v - vertexDivisor s) ∈ edgeSums G := by
    cases D v with
    | ofNat n =>
      change (n : ℤ) • (vertexDivisor v - vertexDivisor s) ∈ edgeSums G
      rw [natCast_zsmul]
      exact (edgeSums G).nsmul_mem (diffMem (hG v s)) n
    | negSucc n =>
      change (-((n + 1 : ℕ) : ℤ)) • (vertexDivisor v - vertexDivisor s) ∈ edgeSums G
      rw [neg_smul, natCast_zsmul, ← smul_neg, neg_sub]
      exact (edgeSums G).nsmul_mem (diffMem (hG s v)) (n + 1)
  have hsum := (edgeSums G).sum_mem (fun v (_ : v ∈ Finset.univ) => hterm v)
  have heq : (∑ v, D v • (vertexDivisor v - vertexDivisor s)) = D := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hD, zero_smul, sub_zero]
    funext w
    simp [vertexDivisor, Finset.sum_apply, Pi.single_apply, smul_ite,
      eq_comm (a := w)]
  change D ∈ edgeSums G
  rwa [heq] at hsum
