import OMAStatements.S_mo_137246

open OMA.S_mo_137246

private def revL : Dart 3 → Dart 3
  | (⟨0, _⟩, ⟨0, _⟩) => (1, 0)
  | (⟨0, _⟩, ⟨1, _⟩) => (1, 3)
  | (⟨0, _⟩, ⟨2, _⟩) => (2, 0)
  | (⟨0, _⟩, ⟨3, _⟩) => (2, 3)
  | (⟨1, _⟩, ⟨0, _⟩) => (0, 0)
  | (⟨1, _⟩, ⟨1, _⟩) => (2, 2)
  | (⟨1, _⟩, ⟨2, _⟩) => (2, 1)
  | (⟨1, _⟩, ⟨3, _⟩) => (0, 1)
  | (⟨2, _⟩, ⟨0, _⟩) => (0, 2)
  | (⟨2, _⟩, ⟨1, _⟩) => (1, 2)
  | (⟨2, _⟩, ⟨2, _⟩) => (1, 1)
  | (⟨2, _⟩, ⟨3, _⟩) => (0, 3)

private def boundL : Fin 5 → List (Dart 3)
  | ⟨0, _⟩ => [(0, 0), (1, 1), (2, 3)]
  | ⟨1, _⟩ => [(0, 1), (1, 0)]
  | ⟨2, _⟩ => [(0, 2), (2, 1), (1, 3)]
  | ⟨3, _⟩ => [(0, 3), (2, 0)]
  | ⟨4, _⟩ => [(1, 2), (2, 2)]

private def circL : List (Dart 3) :=
  [(0, 0), (1, 2), (2, 3), (0, 1), (1, 1), (2, 0)]

private def L_graph : PlaneCircuit 3 where
  reverse := revL
  boundary := boundL
  circuit := circL

private def revK : Dart 9 → Dart 9
  | (⟨0, _⟩, ⟨0, _⟩) => (3, 2)
  | (⟨0, _⟩, ⟨1, _⟩) => (3, 1)
  | (⟨0, _⟩, ⟨2, _⟩) => (8, 0)
  | (⟨0, _⟩, ⟨3, _⟩) => (6, 0)
  | (⟨1, _⟩, ⟨0, _⟩) => (4, 2)
  | (⟨1, _⟩, ⟨1, _⟩) => (6, 1)
  | (⟨1, _⟩, ⟨2, _⟩) => (8, 3)
  | (⟨1, _⟩, ⟨3, _⟩) => (5, 2)
  | (⟨2, _⟩, ⟨0, _⟩) => (5, 1)
  | (⟨2, _⟩, ⟨1, _⟩) => (7, 1)
  | (⟨2, _⟩, ⟨2, _⟩) => (7, 0)
  | (⟨2, _⟩, ⟨3, _⟩) => (4, 3)
  | (⟨3, _⟩, ⟨0, _⟩) => (8, 1)
  | (⟨3, _⟩, ⟨1, _⟩) => (0, 1)
  | (⟨3, _⟩, ⟨2, _⟩) => (0, 0)
  | (⟨3, _⟩, ⟨3, _⟩) => (6, 3)
  | (⟨4, _⟩, ⟨0, _⟩) => (7, 3)
  | (⟨4, _⟩, ⟨1, _⟩) => (6, 2)
  | (⟨4, _⟩, ⟨2, _⟩) => (1, 0)
  | (⟨4, _⟩, ⟨3, _⟩) => (2, 3)
  | (⟨5, _⟩, ⟨0, _⟩) => (7, 2)
  | (⟨5, _⟩, ⟨1, _⟩) => (2, 0)
  | (⟨5, _⟩, ⟨2, _⟩) => (1, 3)
  | (⟨5, _⟩, ⟨3, _⟩) => (8, 2)
  | (⟨6, _⟩, ⟨0, _⟩) => (0, 3)
  | (⟨6, _⟩, ⟨1, _⟩) => (1, 1)
  | (⟨6, _⟩, ⟨2, _⟩) => (4, 1)
  | (⟨6, _⟩, ⟨3, _⟩) => (3, 3)
  | (⟨7, _⟩, ⟨0, _⟩) => (2, 2)
  | (⟨7, _⟩, ⟨1, _⟩) => (2, 1)
  | (⟨7, _⟩, ⟨2, _⟩) => (5, 0)
  | (⟨7, _⟩, ⟨3, _⟩) => (4, 0)
  | (⟨8, _⟩, ⟨0, _⟩) => (0, 2)
  | (⟨8, _⟩, ⟨1, _⟩) => (3, 0)
  | (⟨8, _⟩, ⟨2, _⟩) => (5, 3)
  | (⟨8, _⟩, ⟨3, _⟩) => (1, 2)

private def boundK : Fin 11 → List (Dart 9)
  | ⟨0, _⟩ => [(0, 0), (3, 3), (6, 0)]
  | ⟨1, _⟩ => [(0, 1), (3, 2)]
  | ⟨2, _⟩ => [(0, 2), (8, 1), (3, 1)]
  | ⟨3, _⟩ => [(0, 3), (6, 1), (1, 2), (8, 0)]
  | ⟨4, _⟩ => [(1, 0), (4, 3), (2, 0), (5, 2)]
  | ⟨5, _⟩ => [(1, 1), (6, 2), (4, 2)]
  | ⟨6, _⟩ => [(1, 3), (5, 3), (8, 3)]
  | ⟨7, _⟩ => [(2, 1), (7, 2), (5, 1)]
  | ⟨8, _⟩ => [(2, 2), (7, 1)]
  | ⟨9, _⟩ => [(2, 3), (4, 0), (7, 0)]
  | ⟨10, _⟩ => [(3, 0), (8, 2), (5, 0), (7, 3), (4, 1), (6, 3)]

private def circK : List (Dart 9) :=
  [(1, 3), (5, 0), (7, 0), (2, 0), (5, 3), (8, 0), (0, 0), (3, 0), (8, 3),
   (1, 0), (4, 0), (7, 1), (2, 3), (4, 1), (6, 0), (0, 1), (3, 3), (6, 1)]

private def K_graph : PlaneCircuit 9 where
  reverse := revK
  boundary := boundK
  circuit := circK

private def shiftK : Fin 9 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 0

private def fMap : DartMap 9 3 where
  vertex x := ⟨x.1 / 3, by omega⟩
  port d := d.2 + shiftK d.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137246.main) := by
  intro hmain
  have hK : K_graph.IsPlaneEuler := by
    refine ⟨by decide, ?_, ?_, ?_, rfl, ?_⟩
    · dsimp [PlaneCircuit.follows]
      decide
    · refine ⟨by decide, ?_⟩
      rw [Finset.eq_univ_iff_forall]
      simp only [List.mem_toFinset]
      decide
    · refine ⟨by decide, ?_⟩
      rw [Finset.eq_univ_iff_forall]
      simp only [List.mem_toFinset]
      decide
    · dsimp [PlaneCircuit.edgeOnFace]
      decide
  have hL : L_graph.IsPlaneEuler := by
    refine ⟨by decide, ?_, ?_, ?_, rfl, ?_⟩
    · dsimp [PlaneCircuit.follows]
      decide
    · refine ⟨by decide, ?_⟩
      rw [Finset.eq_univ_iff_forall]
      simp only [List.mem_toFinset]
      decide
    · refine ⟨by decide, ?_⟩
      rw [Finset.eq_univ_iff_forall]
      simp only [List.mem_toFinset]
      decide
    · dsimp [PlaneCircuit.edgeOnFace]
      decide
  have hHom : fMap.IsHom K_graph L_graph := by
    dsimp [DartMap.IsHom]
    decide
  have hSurj : Function.Surjective fMap.vertex := by
    intro y
    fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨6, rfl⟩
  have hImg : (K_graph.faceVertices ⟨4, by decide⟩).image fMap.vertex =
      L_graph.faceVertices ⟨1, by decide⟩ := by
    ext y
    simp only [Finset.mem_image, PlaneCircuit.faceVertices, List.mem_toFinset]
    fin_cases y <;> decide
  have hfour : fourCommonVertices K_graph :=
    hmain K_graph L_graph hK hL 3 rfl fMap hHom hSurj rfl
      2 2 ⟨1, by decide⟩ ⟨4, by decide⟩
      (by decide) (by decide) hImg (by decide)
  obtain ⟨F, H, hne, hcard⟩ := hfour
  have hsmall : ∀ (G : Fin 11), G ≠ ⟨3, by decide⟩ → G ≠ ⟨4, by decide⟩ →
      G ≠ ⟨10, by decide⟩ → (K_graph.faceVertices G).card ≤ 3 := by
    intro G h3 h4 h10
    fin_cases G
    · decide
    · decide
    · decide
    · exact absurd rfl h3
    · exact absurd rfl h4
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact absurd rfl h10
  have hFbig : F = ⟨3, by decide⟩ ∨ F = ⟨4, by decide⟩ ∨ F = ⟨10, by decide⟩ := by
    by_contra hnot
    push_neg at hnot
    have h1 := hsmall F hnot.1 hnot.2.1 hnot.2.2
    have h2 : (K_graph.faceVertices F ∩ K_graph.faceVertices H).card ≤
        (K_graph.faceVertices F).card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hHbig : H = ⟨3, by decide⟩ ∨ H = ⟨4, by decide⟩ ∨ H = ⟨10, by decide⟩ := by
    by_contra hnot
    push_neg at hnot
    have h1 := hsmall H hnot.1 hnot.2.1 hnot.2.2
    have h2 : (K_graph.faceVertices F ∩ K_graph.faceVertices H).card ≤
        (K_graph.faceVertices H).card := Finset.card_le_card Finset.inter_subset_right
    omega
  rcases hFbig with hF3 | hF4 | hF10 <;> rcases hHbig with hH3 | hH4 | hH10
  · exact hne (hF3.trans hH3.symm)
  · rw [hF3, hH4] at hcard; exact absurd hcard (by decide)
  · rw [hF3, hH10] at hcard; exact absurd hcard (by decide)
  · rw [hF4, hH3] at hcard; exact absurd hcard (by decide)
  · exact hne (hF4.trans hH4.symm)
  · rw [hF4, hH10] at hcard; exact absurd hcard (by decide)
  · rw [hF10, hH3] at hcard; exact absurd hcard (by decide)
  · rw [hF10, hH4] at hcard; exact absurd hcard (by decide)
  · exact hne (hF10.trans hH10.symm)
