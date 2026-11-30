import OMAStatements.S_arxiv_2309_12248

namespace OMA.S_arxiv_2309_12248

/-
Two overlapping wheels form an eight-vertex circuit. Attaching a K₄ along a
rim edge gives the target circuit. The attachment is a 2-split, but moving the
K₄ to the smaller wheel before gluing the two wheels balances the top split.
-/

private def edge (x y : Fin 10) : Edge 10 := (min x y, max x y)

private def wheel (rim : List (Fin 10)) : Graph 10 :=
  ⟨insert 0 rim.toFinset,
    (rim.map (edge 0)).toFinset ∪
      ((rim.zip (rim.drop 1 ++ rim.take 1)).map fun p => edge p.1 p.2).toFinset⟩

private def completeGraph (S : Finset (Fin 10)) : Graph 10 :=
  ⟨S, (S ×ˢ S).filter fun e => e.1 < e.2⟩

private def result (L R : Graph 10) (e : Edge 10) : Graph 10 :=
  ⟨L.vertices ∪ R.vertices, (L.edges ∪ R.edges).erase e⟩

private def smallWheel : Graph 10 := wheel [1, 2, 3, 4]
private def largeWheel : Graph 10 := wheel [1, 2, 3, 5, 6, 7]
private def gadget : Graph 10 := completeGraph {3, 4, 8, 9}
private def leftAlt : Graph 10 := result smallWheel gadget (edge 3 4)
private def core : Graph 10 := result smallWheel largeWheel (edge 0 1)
private def counterexample : Graph 10 := result core gadget (edge 3 4)

private def vertexList (G : Graph 10) : List (Fin 10) :=
  (List.finRange 10).filter fun v => decide (v ∈ G.vertices)

private def edgeList (G : Graph 10) : List (Edge 10) :=
  ((List.finRange 10).flatMap fun u => (List.finRange 10).map fun v => (u, v)).filter
    fun e => decide (e ∈ G.edges)

private def countInternal (E : List (Edge 10)) (L : List (Fin 10)) : ℕ :=
  (E.filter fun e => decide (e.1 ∈ L ∧ e.2 ∈ L)).length

private def smallSubsetsOK (V : List (Fin 10)) (E : List (Edge 10)) : Bool :=
  V.sublists.all fun S =>
    decide (2 ≤ S.length → S.length < V.length → countInternal E S ≤ 2 * S.length - 3)

private def checkCircuit (G : Graph 10) : Bool :=
  decide (4 ≤ G.vertices.card) &&
  (edgeList G).all (fun e => decide (e.1 < e.2 ∧ endpoints e ⊆ G.vertices)) &&
  decide (G.edges.card = 2 * G.vertices.card - 2) &&
  smallSubsetsOK (vertexList G) (edgeList G)

private theorem vertexList_spec (G : Graph 10) (v : Fin 10) :
    v ∈ vertexList G ↔ v ∈ G.vertices := by
  simp [vertexList]

private theorem edgeList_spec (G : Graph 10) (e : Edge 10) :
    e ∈ edgeList G ↔ e ∈ G.edges := by
  obtain ⟨u,v⟩ := e
  simp [edgeList]

private theorem circuit_of_check {G : Graph 10} (h : checkCircuit G = true) : Circuit G := by
  have hV : (vertexList G).Nodup := (List.nodup_finRange _).filter _
  have hVG : (vertexList G).toFinset = G.vertices := by ext v; simp [vertexList_spec]
  simp only [checkCircuit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hmin, hEdges⟩, hcard⟩, hsparsity⟩ := h
  refine ⟨hmin, fun e he => hEdges e ((edgeList_spec G e).mpr he), hcard, ?_⟩
  intro S hS htwo hne
  let L := (vertexList G).filter fun v => decide (v ∈ S)
  have hsub : List.Sublist L (vertexList G) := List.filter_sublist
  have hnL := hV.sublist hsub
  have hLS : L.toFinset = S := by
    ext v
    simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, vertexList_spec]
    exact ⟨And.right, fun hv => ⟨(Finset.mem_powerset.mp hS) hv, hv⟩⟩
  have hlen : L.length = S.card := by rw [← hLS, List.toFinset_card_of_nodup hnL]
  have hlenG : (vertexList G).length = G.vertices.card := by
    rw [← hVG, List.toFinset_card_of_nodup hV]
  have hlen_lt : L.length < (vertexList G).length := by
    rw [hlen, hlenG]
    exact Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.mem_powerset.mp hS) hne)
  have hcheck := (List.all_eq_true.mp hsparsity) L (List.mem_sublists.mpr hsub)
  have hbound : 2 ≤ L.length → L.length < (vertexList G).length →
      countInternal (edgeList G) L ≤ 2 * L.length - 3 := of_decide_eq_true hcheck
  have hM := hbound (by rw [hlen]; exact htwo) hlen_lt
  rw [hlen] at hM
  refine le_trans ?_ hM
  let F := (edgeList G).filter fun e => decide (e.1 ∈ L ∧ e.2 ∈ L)
  have hF : F.toFinset = inducedEdges G S := by
    ext e
    simp only [F, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, edgeList_spec,
      inducedEdges, Finset.mem_filter, endpoints, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [← hLS]
    simp
  rw [← hF]
  change F.toFinset.card ≤ F.length
  exact List.toFinset_card_le F

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem hG : Circuit counterexample := by
  apply circuit_of_check
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem hcore : Circuit core := by
  apply circuit_of_check
  decide +kernel

private theorem hsmallWheel : Circuit smallWheel := by
  apply circuit_of_check
  decide +kernel

private theorem hgadget : Circuit gadget := by
  apply circuit_of_check
  decide +kernel

private theorem hlargeWheel : Circuit largeWheel := by
  apply circuit_of_check
  decide +kernel

private theorem hleftAlt : Circuit leftAlt := by
  apply circuit_of_check
  decide +kernel

private def givenTwoSplit : Decomposition counterexample where
  left := core
  right := gadget
  eliminated := edge 3 4
  left_circuit := hcore
  right_circuit := hgadget
  left_smaller := by decide
  right_smaller := by decide
  shared := by decide
  union_vertices := rfl
  resultant := rfl

private def alternative : Decomposition counterexample where
  left := leftAlt
  right := largeWheel
  eliminated := edge 0 1
  left_circuit := hleftAlt
  right_circuit := hlargeWheel
  left_smaller := by decide
  right_smaller := by decide
  shared := by decide
  union_vertices := by decide
  resultant := by decide

private def decompCore : Decomposition core where
  left := smallWheel
  right := largeWheel
  eliminated := edge 0 1
  left_circuit := hsmallWheel
  right_circuit := hlargeWheel
  left_smaller := by decide
  right_smaller := by decide
  shared := by decide
  union_vertices := rfl
  resultant := rfl

private def decompAltLeft : Decomposition leftAlt where
  left := smallWheel
  right := gadget
  eliminated := edge 3 4
  left_circuit := hsmallWheel
  right_circuit := hgadget
  left_smaller := by decide
  right_smaller := by decide
  shared := by decide
  union_vertices := rfl
  resultant := rfl

private theorem gadgetTree : HasCRTree gadget := .leaf hgadget (by decide)

private theorem smallWheelTree : HasCRTree smallWheel := by
  let A := completeGraph {0, 1, 2, 3}
  let B := completeGraph {0, 1, 3, 4}
  have hA : Circuit A := circuit_of_check (by decide)
  have hB : Circuit B := circuit_of_check (by decide)
  exact .split hsmallWheel
    ⟨A, B, edge 1 3, hA, hB, by decide, by decide, by decide, by decide, by decide⟩
    (.leaf hA (show A.vertices.card = 4 by decide)) (.leaf hB (show B.vertices.card = 4 by decide))

private theorem largeWheelTree : HasCRTree largeWheel := by
  let A := wheel [1, 3, 5, 6, 7]
  let B := wheel [1, 5, 6, 7]
  let C := completeGraph {0, 1, 2, 3}
  let D := completeGraph {0, 1, 3, 5}
  let E := completeGraph {0, 1, 5, 6}
  let F := completeGraph {0, 1, 6, 7}
  have hA : Circuit A := circuit_of_check (by decide)
  have hB : Circuit B := circuit_of_check (by decide)
  have hC : Circuit C := circuit_of_check (by decide)
  have hD : Circuit D := circuit_of_check (by decide)
  have hE : Circuit E := circuit_of_check (by decide)
  have hF : Circuit F := circuit_of_check (by decide)
  have treeB : HasCRTree B := .split hB
    ⟨E, F, edge 1 6, hE, hF, by decide, by decide, by decide, by decide, by decide⟩
    (.leaf hE (show E.vertices.card = 4 by decide)) (.leaf hF (show F.vertices.card = 4 by decide))
  have treeA : HasCRTree A := .split hA
    ⟨D, B, edge 1 5, hD, hB, by decide, by decide, by decide, by decide, by decide⟩
    (.leaf hD (show D.vertices.card = 4 by decide)) treeB
  exact .split hlargeWheel
    ⟨C, A, edge 1 3, hC, hA, by decide, by decide, by decide, by decide, by decide⟩
    (.leaf hC (show C.vertices.card = 4 by decide)) treeA

private def advance (cut : Finset (Fin 10)) (R : Finset (Fin 10)) : Finset (Fin 10) :=
  R ∪ (Finset.univ \ cut).filter (fun v => ∃ u ∈ R, edge u v ∈ counterexample.edges)

private def reach (cut : Finset (Fin 10)) (root : Fin 10) :
    ℕ → Finset (Fin 10)
  | 0 => {root}
  | k+1 => advance cut (reach cut root k)

private def cutRoot (cut : Finset (Fin 10)) : Fin 10 :=
  if 0 ∉ cut then 0 else if 1 ∉ cut then 1 else 2

private theorem cutRoot_out (e : Edge 10) : cutRoot (endpoints e) ∉ endpoints e := by
  obtain ⟨u, v⟩ := e
  fin_cases u <;> fin_cases v <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem reach_large (e : Edge 10) :
    6 ≤ (reach (endpoints e) (cutRoot (endpoints e)) 6).card := by
  obtain ⟨u, v⟩ := e
  fin_cases u <;> fin_cases v <;> decide +kernel

private theorem edge_endpoints (u v : Fin 10) : endpoints (edge u v) = {u, v} := by
  rcases le_total u v with h | h
  · simp [edge, endpoints, min_eq_left h, max_eq_right h]
  · simp only [edge, endpoints, min_eq_right h, max_eq_left h]
    exact Finset.pair_comm _ _

private theorem edges_stay_in_sides (D : Decomposition counterexample) (e : Edge 10)
    (he : e ∈ counterexample.edges) :
    endpoints e ⊆ D.left.vertices ∨ endpoints e ⊆ D.right.vertices := by
  have hmem : e ∈ D.left.edges ∪ D.right.edges :=
    (Finset.mem_erase.mp (D.resultant.symm ▸ he)).2
  rcases Finset.mem_union.mp hmem with hl | hr
  · exact Or.inl (D.left_circuit.2.1 e hl).2
  · exact Or.inr (D.right_circuit.2.1 e hr).2

private theorem reach_in_side {S T cut : Finset (Fin 10)} {root : Fin 10}
    (hinter : S ∩ T = cut) (hroot : root ∈ S) (hout : root ∉ cut)
    (hcover : ∀ e ∈ counterexample.edges, endpoints e ⊆ S ∨ endpoints e ⊆ T)
    (k : ℕ) : reach cut root k ⊆ S \ cut := by
  induction k with
  | zero =>
    intro v hv
    have hv' : v = root := Finset.mem_singleton.mp hv
    exact hv'.symm ▸ Finset.mem_sdiff.mpr ⟨hroot, hout⟩
  | succ k ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with hold | hnew
    · exact ih hold
    · obtain ⟨hvout, u, hu, he⟩ := Finset.mem_filter.mp hnew
      obtain ⟨hus, huout⟩ := Finset.mem_sdiff.mp (ih hu)
      have hut : u ∉ T := fun h => huout (hinter ▸ Finset.mem_inter.mpr ⟨hus, h⟩)
      have hmem : endpoints (edge u v) ⊆ S ∨ endpoints (edge u v) ⊆ T :=
        hcover _ he
      rw [edge_endpoints] at hmem
      rcases hmem with hS | hT
      · exact Finset.mem_sdiff.mpr ⟨hS (by simp), (Finset.mem_sdiff.mp hvout).2⟩
      · exact (hut (hT (by simp))).elim

private theorem side_size {S cut : Finset (Fin 10)} (e : Edge 10)
    (he : e.1 < e.2) (hecut : endpoints e = cut) (hcutS : cut ⊆ S)
    (h : reach cut (cutRoot cut) 6 ⊆ S \ cut) : 8 ≤ S.card := by
  have h6 : 6 ≤ (S \ cut).card := by
    subst cut
    exact (reach_large e).trans (Finset.card_le_card h)
  have h2 : cut.card = 2 := by
    subst cut
    simp [endpoints, he.ne]
  have := Finset.card_sdiff_add_card_eq_card hcutS
  omega

private theorem two_split_lower_bound (D : Decomposition counterexample)
    (hD : IsTwoSplit D) : 14 ≤ PeakVariables D := by
  let cut := endpoints D.eliminated
  let root := cutRoot cut
  have hout : root ∉ cut := cutRoot_out D.eliminated
  have hgverts : counterexample.vertices = Finset.univ := by decide
  have hroot : root ∈ D.left.vertices ∪ D.right.vertices := by
    rw [D.union_vertices, hgverts]
    exact Finset.mem_univ _
  obtain ⟨hel, her⟩ := Finset.mem_inter.mp D.shared
  obtain ⟨he, hL⟩ := D.left_circuit.2.1 D.eliminated hel
  obtain ⟨_, hR⟩ := D.right_circuit.2.1 D.eliminated her
  rcases Finset.mem_union.mp hroot with hl | hr
  · have hreach := reach_in_side hD hl hout (edges_stay_in_sides D) 6
    have hcard := side_size D.eliminated he rfl hL hreach
    have heq := D.left_circuit.2.2.1
    exact (show 14 ≤ D.left.edges.card by omega).trans (le_max_left _ _)
  · have hs : D.right.vertices ∩ D.left.vertices = cut :=
      (Finset.inter_comm _ _).trans hD
    have hreach := reach_in_side hs hr hout (fun e he => (edges_stay_in_sides D e he).symm) 6
    have hcard := side_size D.eliminated he rfl hR hreach
    have heq := D.right_circuit.2.2.1
    exact (show 14 ≤ D.right.edges.card by omega).trans (le_max_right _ _)

theorem ten_vertex_counterexample : ¬ TwoSplitsMinimizePeak := by
  intro h
  have leftAltTree : HasCRTree leftAlt := .split hleftAlt decompAltLeft smallWheelTree gadgetTree
  have coreTree : HasCRTree core := .split hcore decompCore smallWheelTree largeWheelTree
  have hc : Completes givenTwoSplit := ⟨coreTree, gadgetTree⟩
  have ha : Completes alternative := ⟨leftAltTree, largeWheelTree⟩
  obtain ⟨D, hD, _, hopt⟩ := h 10 counterexample hG ⟨givenTwoSplit, by unfold IsTwoSplit; decide, hc⟩
  have h12 : PeakVariables alternative = 12 := by decide
  have hle := (two_split_lower_bound D hD).trans (hopt alternative ha)
  omega

end OMA.S_arxiv_2309_12248

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_12248.main) := by
  exact OMA.S_arxiv_2309_12248.ten_vertex_counterexample
