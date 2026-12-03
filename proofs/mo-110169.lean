import OMAStatements.S_mo_110169

namespace OMA.S_mo_110169

private theorem wrenchOrientation (p : Site) :
    (speyerRises p ↔ fortressRises p) ∧
    (level p ≠ level (p.1 + 1, p.2 + 1) ↔ ¬ fortressRises p) := by
  rcases p with ⟨i, j⟩
  unfold speyerRises fortressRises level
  dsimp only
  omega

private theorem edgeFaces_agree (e : Edge) :
    edgeFaces fortressRises e = edgeFaces speyerRises e := by
  rcases e with ⟨p, dir⟩
  cases dir <;> simp [edgeFaces, (wrenchOrientation p).1]

private theorem edgeVertices_agree (e : Edge) :
    edgeVertices fortressRises e = edgeVertices speyerRises e := by
  rcases e with ⟨p, dir⟩
  cases dir <;> simp [edgeVertices, (wrenchOrientation p).1,
    (wrenchOrientation (p.1 - 1, p.2)).1]

private theorem abs_mod_two (a : ℤ) : |a| % 2 = a % 2 := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_neg ha]
    omega

private theorem distance_mod_two (c p : Site) :
    distance c p % 2 = (p.1 - c.1 + (p.2 - c.2)) % 2 := by
  unfold distance
  rw [Int.add_emod, abs_mod_two, abs_mod_two, ← Int.add_emod]

private theorem keepFace_iff {n : ℤ} {c p : Site}
    (hparity : (n + c.1 + c.2) % 2 = 0) :
    keepFace n c p ↔ p ∈ speyerClosed n c := by
  change keepFace n c p ↔ level p < n - distance c p
  constructor
  · unfold keepFace level
    omega
  · intro h
    have hmod := distance_mod_two c p
    unfold level at h
    unfold keepFace
    omega

private theorem incident_bounds {rises : Site → Prop} [DecidablePred rises]
    {p : Site} {e : Edge} (h : p ∈ edgeFaces rises e) :
    e.1.1 ≤ p.1 ∧ p.1 ≤ e.1.1 + 1 ∧ e.1.2 ≤ p.2 ∧ p.2 ≤ e.1.2 + 1 := by
  rcases p with ⟨x, y⟩
  rcases e with ⟨⟨i, j⟩, dir⟩
  cases dir with
  | horizontal =>
      simp [edgeFaces] at h
      dsimp only
      omega
  | vertical =>
      simp [edgeFaces] at h
      dsimp only
      omega
  | diagonal =>
      by_cases hRises : rises (i, j) <;> simp [edgeFaces, hRises] at h <;>
        dsimp only <;> omega

private theorem mem_window_of_bounds {n : ℤ} {c p a : Site} (h : keepFace n c p)
    (hx₁ : a.1 ≤ p.1) (hx₂ : p.1 ≤ a.1 + 1)
    (hy₁ : a.2 ≤ p.2) (hy₂ : p.2 ≤ a.2 + 1) : a ∈ window n c := by
  have hd : distance c p ≤ n - 1 := by
    unfold keepFace at h
    omega
  unfold distance at hd
  have hx := abs_le'.mp (show |p.1 - c.1| ≤ n - 1 by
    have := abs_nonneg (p.2 - c.2)
    omega)
  have hy := abs_le'.mp (show |p.2 - c.2| ≤ n - 1 by
    have := abs_nonneg (p.1 - c.1)
    omega)
  simp only [window, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  omega

private theorem mem_incidentCandidates {p : Site} {e : Edge}
    (h : p ∈ edgeFaces fortressRises e) : e ∈ incidentCandidates p := by
  have hb := incident_bounds h
  rcases p with ⟨x, y⟩
  rcases e with ⟨⟨i, j⟩, dir⟩
  dsimp only at hb
  simp [incidentCandidates]
  omega

private theorem fortressClosed_iff {n : ℤ} {c p : Site}
    (hparity : (n + c.1 + c.2) % 2 = 0) :
    p ∈ fortressClosed n c ↔ p ∈ speyerClosed n c := by
  rw [fortressClosed, Finset.mem_filter, ← keepFace_iff hparity]
  exact and_iff_right_of_imp fun hp => mem_window_of_bounds hp
    le_rfl (by omega) le_rfl (by omega)

private theorem fortressEdges_iff {n : ℤ} {c : Site} {e : Edge}
    (hparity : (n + c.1 + c.2) % 2 = 0) :
    e ∈ fortressEdges n c ↔ e ∈ speyerEdges n c := by
  rw [fortressEdges, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
  simp only [Finset.mem_univ, and_true, Finset.Nonempty, Finset.mem_filter, speyerEdges,
    Set.mem_ofPred_eq, edgeFaces_agree]
  constructor
  · rintro ⟨_, p, hp, hkeep⟩
    exact ⟨p, hp, (keepFace_iff hparity).mp hkeep⟩
  · rintro ⟨p, hp, hclosed⟩
    have hkeep := (keepFace_iff hparity).mpr hclosed
    rw [← edgeFaces_agree e] at hp
    obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := incident_bounds hp
    exact ⟨mem_window_of_bounds hkeep hx₁ hx₂ hy₁ hy₂, p, edgeFaces_agree e ▸ hp, hkeep⟩

private theorem fortressOpen_iff {n : ℤ} {c p : Site}
    (hparity : (n + c.1 + c.2) % 2 = 0) :
    p ∈ fortressOpen n c ↔ p ∈ (speyerShape n c).openFaces := by
  rw [fortressOpen, Finset.mem_filter, Finset.mem_biUnion]
  simp only [Finset.Nonempty, Finset.mem_filter, fortressEdges_iff hparity,
    speyerShape, Set.mem_ofPred_eq, edgeFaces_agree]
  constructor
  · rintro ⟨⟨e, he, hp⟩, f, _, hpf, hf⟩
    exact ⟨⟨e, he, hp⟩, ⟨f, hf, hpf⟩⟩
  · rintro ⟨⟨e, he, hp⟩, f, hf, hpf⟩
    exact ⟨⟨e, he, hp⟩, f, mem_incidentCandidates (edgeFaces_agree f ▸ hpf), hpf, hf⟩

end OMA.S_mo_110169

open OMA.S_mo_110169 in
theorem OMA.solution : type_of% @OMA.S_mo_110169.main := by
  refine ⟨wrenchOrientation, ?_⟩
  intro n c hparity _
  have he : (↑(fortressEdges n c) : Set Edge) = speyerEdges n c :=
    Set.ext fun _ => fortressEdges_iff hparity
  have hv : (↑((fortressEdges n c).biUnion (edgeVertices fortressRises)) : Set Vertex) =
      (speyerShape n c).vertices := by
    ext v
    simp [speyerShape, fortressEdges_iff hparity, edgeVertices_agree]
  have hc : (↑(fortressClosed n c) : Set Site) = speyerClosed n c :=
    Set.ext fun _ => fortressClosed_iff hparity
  have ho : (↑(fortressOpen n c) : Set Site) = (speyerShape n c).openFaces :=
    Set.ext fun _ => fortressOpen_iff hparity
  unfold fortressShape speyerShape at *
  rw [he, hv, hc, ho, funext edgeFaces_agree, funext edgeVertices_agree]
