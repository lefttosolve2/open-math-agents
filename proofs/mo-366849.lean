import OMAStatements.S_mo_366849

open OMA.S_mo_366849

private theorem fiberCard {m n : ℕ} (f : Fin m → Fin n) :
    (∑ i : Fin n, Fintype.card {h // f h = i}) = m := by
  classical
  rw [← Fintype.card_sigma]
  simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv f)

theorem OMA.solution : type_of% @OMA.S_mo_366849.main := by
  intro g b
  classical
  let B := 12 * g + 6 * b
  have bounds (G : RibbonGraph g b) :
      G.halfEdges ≤ B ∧ G.vertices ≤ B ∧ G.edges ≤ B := by
    have hv : 3 * G.vertices ≤ G.halfEdges := by
      calc
        3 * G.vertices = ∑ _ : Fin G.vertices, (3 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin G.vertices, Fintype.card {h // G.vertex h = i} :=
          Finset.sum_le_sum (fun i _ => G.degree i)
        _ = G.halfEdges := fiberCard G.vertex
    have he : G.halfEdges = 2 * G.edges := by
      calc
        G.halfEdges = ∑ i : Fin G.edges, Fintype.card {h // G.edge h = i} :=
          (fiberCard G.edge).symm
        _ = ∑ _ : Fin G.edges, (2 : ℕ) := Finset.sum_congr rfl (fun i _ => G.edgeSize i)
        _ = 2 * G.edges := by simp [Nat.mul_comm]
    have hχ := G.euler
    dsimp [B]
    omega
  let Code :=
    Σ h : Fin (B + 1), Σ v : Fin (B + 1), Σ e : Fin (B + 1),
      (Fin h.val → Fin v.val) × (Fin h.val → Fin e.val) ×
      (Fin h.val → Fin b) × Equiv.Perm (Fin h.val) × Equiv.Perm (Fin h.val)
  have : Fintype Code := by dsimp [Code]; infer_instance
  let encode (G : RibbonGraph g b) : Code :=
    ⟨⟨G.halfEdges, by have := (bounds G).1; omega⟩,
     ⟨G.vertices, by have := (bounds G).2.1; omega⟩,
     ⟨G.edges, by have := (bounds G).2.2; omega⟩,
     G.vertex, G.edge, G.boundary, G.rotate, G.exchange⟩
  refine Finite.of_injective encode ?_
  intro G G' h
  have hm := congrArg (fun c : Code => c.1.val) h
  have hv := congrArg (fun c : Code => c.2.1.val) h
  have he := congrArg (fun c : Code => c.2.2.1.val) h
  cases G with
  | mk m v e vertex edge boundary rotate exchange degree edgeSize euler boundarySurj inv free edgeOk rotOk boundaryOk conn =>
    cases G' with
    | mk m' v' e' vertex' edge' boundary' rotate' exchange' degree' edgeSize' euler' boundarySurj' inv' free' edgeOk' rotOk' boundaryOk' conn' =>
      change m = m' at hm
      change v = v' at hv
      change e = e' at he
      subst m'
      subst v'
      subst e'
      simpa [encode, Code, heq_iff_eq] using h
