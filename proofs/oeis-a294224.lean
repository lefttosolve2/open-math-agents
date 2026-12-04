import OMAStatements.S_oeis_a294224

namespace OMA.X_oeis_a294224

open OMA.S_oeis_a294224

lemma spokes_card (f : Face) (z : ℕ) (hz : z ∉ f) :
    (spokes f z).card = f.card := by
  apply Finset.card_image_iff.mpr
  intro x hx y _ hxy
  have hxz : x ≠ z := by
    rintro rfl
    exact hz hx
  change ({z, x} : Face) = {z, y} at hxy
  have hxmem : x ∈ ({z, y} : Face) := by rw [← hxy]; simp
  simpa [hxz] using hxmem

lemma move_balance {K L : Mesh} (h : Move K L) :
    L.edges.card + 3 * K.vertices.card = K.edges.card + 3 * L.vertices.card := by
  cases h with
  | split f z hf h3 hv hz fresh =>
    change (K.edges ∪ spokes f z).card + 3 * K.vertices.card =
      K.edges.card + 3 * (insert z K.vertices).card
    have hzf : z ∉ f := fun h => hz (hv h)
    rw [Finset.card_union_of_disjoint fresh, spokes_card f z hzf, h3,
      Finset.card_insert_of_notMem hz]
    omega
  | flip d e hd he hs ht hdisj hadj =>
    change (insert e (K.edges.erase d)).card + 3 * K.vertices.card =
      K.edges.card + 3 * K.vertices.card
    have hne : e ∉ K.edges.erase d := fun h => he (Finset.mem_of_mem_erase h)
    have hpos : 0 < K.edges.card := Finset.card_pos.mpr ⟨d, hd⟩
    rw [Finset.card_insert_of_notMem hne, Finset.card_erase_of_mem hd]
    omega

lemma sphere_balance {K : Mesh} (h : Sphere K) : K.edges.card + 6 = 3 * K.vertices.card := by
  induction h with
  | tetra v hv => norm_num [tetrahedron, Finset.card_powersetCard, Nat.choose_two_right, hv]
  | forward _ step ih =>
    have hm := move_balance step
    omega
  | backward _ step _ ih =>
    have hm := move_balance step
    omega

lemma has_spanning_mesh (n : ℕ) (hn : 4 ≤ n) :
    ∃ K, Sphere K ∧ K.vertices = Finset.range n ∧
      K.edges ⊆ (Finset.range n).powersetCard 2 ∧ ({0, 1, n - 1} : Face) ∈ K.faces := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨tetrahedron (Finset.range 4), .tetra _ (by simp), rfl,
      Finset.Subset.refl _, by decide⟩
  | succ k hk ih =>
    obtain ⟨K, hSphere, hVertices, hEdges, hFace⟩ := ih
    let f : Face := {0, 1, k - 1}
    have hzero : 0 ≠ k - 1 := by omega
    have hone : 1 ≠ k - 1 := by omega
    have h3 : f.card = 3 := by
      simp [f, hzero, hone, Finset.card_insert_of_notMem]
    have hf : f ⊆ K.vertices := by
      rw [hVertices]
      intro x hx
      have : x = 0 ∨ x = 1 ∨ x = k - 1 := by simpa [f] using hx
      simp only [Finset.mem_range]
      rcases this with rfl | rfl | rfl <;> omega
    have hz : k ∉ K.vertices := by simp [hVertices]
    have hFresh : Disjoint K.edges (spokes f k) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he hsp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hsp
      have hm := (Finset.mem_powersetCard.mp (hEdges he)).1
        (show k ∈ ({k, x} : Face) by simp)
      simp at hm
    refine ⟨splitFace K f k, .forward hSphere (.split K f k hFace h3 hf hz hFresh),
      ?_, ?_, ?_⟩
    · change insert k K.vertices = Finset.range (k + 1)
      rw [hVertices, Finset.range_add_one]
    · intro e he
      change e ∈ K.edges ∪ spokes f k at he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp (hEdges he)
        exact Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.range_mono (by omega)), hc⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        have hxk : x < k := by simpa [hVertices] using hf hx
        have hne : k ≠ x := by omega
        refine Finset.mem_powersetCard.mpr ⟨?_, by simp [hne, Finset.card_insert_of_notMem]⟩
        intro y hy
        have : y = k ∨ y = x := by simpa using hy
        simp only [Finset.mem_range]
        rcases this with rfl | rfl <;> omega
    · change ({0, 1, k + 1 - 1} : Face) ∈ K.faces.erase f ∪ cone f k
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨({0, 1} : Face), ?_, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, by decide⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [f]
      · ext x
        simp only [Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_singleton]
        tauto

lemma choose_balance (k : ℕ) :
    (k + 1).choose 2 + 3 * (4 + k) = (4 + k).choose 2 + 6 := by
  have h2 := Nat.choose_succ_succ' (k + 1) 1
  have h3 := Nat.choose_succ_succ' (k + 2) 1
  have h4 := Nat.choose_succ_succ' (k + 3) 1
  simp only [Nat.choose_one_right] at h2 h3 h4
  change (k + 2).choose 2 = k + 1 + (k + 1).choose 2 at h2
  change (k + 3).choose 2 = k + 2 + (k + 2).choose 2 at h3
  change (k + 4).choose 2 = k + 3 + (k + 3).choose 2 at h4
  rw [Nat.add_comm 4 k]
  omega

theorem skewness (n : ℕ) (hn : 3 < n) :
    IsGreatest {len : ℕ | ∃ g ⊆ (Finset.range n).powersetCard 2,
      ∃ k, IsLeast (deletionCounts (Finset.range n) g) k ∧ len = k + 1}
      (1 + (n - 4) * ((n - 4) + 1) / 2) := by
  obtain ⟨K, hK, hVertices, hEdges, _⟩ := has_spanning_mesh n hn
  let G := (Finset.range n).powersetCard 2
  let k₀ := (n - 4) * ((n - 4) + 1) / 2
  have hG : G.card = n.choose 2 := by simp [G, Finset.card_powersetCard]
  have hbalance := sphere_balance hK
  rw [hVertices, Finset.card_range] at hbalance
  have hchoose : k₀ + 3 * n = G.card + 6 := by
    have heq : 4 + (n - 4) = n := by omega
    have hc := choose_balance (n - 4)
    rw [heq, Nat.choose_two_right (n - 4 + 1), Nat.add_sub_cancel, Nat.mul_comm] at hc
    simpa [hG, k₀] using hc
  have hk₀ : (G \ K.edges).card = k₀ := by
    rw [Finset.card_sdiff_of_subset hEdges]
    change G.card - K.edges.card = k₀
    omega
  refine ⟨?_, ?_⟩
  · refine ⟨G, Finset.Subset.refl _, k₀, ⟨?_, ?_⟩, by omega⟩
    · exact ⟨K.edges, hEdges, ⟨K, hK, hVertices, Finset.Subset.refl _⟩, hk₀⟩
    · intro s hs
      obtain ⟨e, he, ⟨J, hj, hJVertices, hJEdges⟩, hcard⟩ := hs
      have hb := sphere_balance hj
      rw [hJVertices, Finset.card_range] at hb
      have hl := Finset.card_le_card hJEdges
      rw [Finset.card_sdiff_of_subset he] at hcard
      omega
  · intro len hlen
    obtain ⟨g, hg, k, hk, rfl⟩ := hlen
    have hp : planar (Finset.range n) (g ∩ K.edges) :=
      ⟨K, hK, hVertices, Finset.inter_subset_right⟩
    have hmin : k ≤ (g \ (g ∩ K.edges)).card :=
      hk.2 ⟨g ∩ K.edges, Finset.inter_subset_left, hp, rfl⟩
    rw [Finset.sdiff_inter_self_left] at hmin
    have hcard : (g \ K.edges).card ≤ (G \ K.edges).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff hg (Finset.Subset.refl _))
    omega

end OMA.X_oeis_a294224

theorem OMA.solution : type_of% @OMA.S_oeis_a294224.main :=
  OMA.X_oeis_a294224.skewness
