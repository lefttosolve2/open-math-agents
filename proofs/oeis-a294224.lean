import OMAStatements.S_oeis_a294224

namespace OMA.S_oeis_a294224.Pf

open OMA.S_oeis_a294224

lemma spokes_card (f : Face) (z : ℕ) (hz : z ∉ f) : (spokes f z).card = f.card := by
  unfold spokes
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have hab' : ({z, a} : Finset ℕ) = {z, b} := hab
  have hmem : a ∈ ({z, b} : Finset ℕ) := by
    rw [← hab']
    simp
  rcases Finset.mem_insert.mp hmem with h | h
  · exact (hz (by rw [← h]; exact ha)).elim
  · exact Finset.mem_singleton.mp h

lemma move_card {K L : Mesh} (h : Move K L) :
    L.edges.card + 3 * K.vertices.card = K.edges.card + 3 * L.vertices.card := by
  cases h with
  | split f z hf h3 hv hz fresh =>
    simp only [splitFace]
    rw [Finset.card_union_of_disjoint fresh, Finset.card_insert_of_notMem hz,
      spokes_card f z (fun h => hz (hv h)), h3]
    ring
  | flip d e hd he hs ht disj adj =>
    simp only [flipEdge]
    have he' : e ∉ K.edges.erase d := fun h => he (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem he', Finset.card_erase_of_mem hd]
    have := Finset.card_pos.mpr ⟨d, hd⟩
    omega

lemma sphere_card {K : Mesh} (h : Sphere K) : K.edges.card + 6 = 3 * K.vertices.card := by
  induction h with
  | tetra v hv =>
    simp only [tetrahedron, Finset.card_powersetCard, hv]
    decide
  | forward h step ih =>
    have := move_card step
    omega
  | backward h step valid ih =>
    have := move_card step
    omega

def chain : ℕ → Mesh
  | 0 => tetrahedron (Finset.range 4)
  | m + 1 => splitFace (chain m) {0, 1, m + 3} (m + 4)

lemma chain_spec (m : ℕ) :
    Sphere (chain m) ∧ (chain m).vertices = Finset.range (m + 4) ∧
      ({0, 1, m + 3} : Finset ℕ) ∈ (chain m).faces ∧
      ∀ e ∈ (chain m).edges, e ⊆ Finset.range (m + 4) ∧ e.card = 2 := by
  induction m with
  | zero =>
    refine ⟨Sphere.tetra _ (by simp), rfl, ?_, ?_⟩
    · show ({0, 1, 3} : Finset ℕ) ∈ (Finset.range 4).powersetCard 3
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_eq_three.mpr ⟨0, 1, 3, by omega, by omega, by omega, rfl⟩⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    · intro e he
      exact Finset.mem_powersetCard.mp he
  | succ m ih =>
    obtain ⟨hS, hV, hF, hE⟩ := ih
    have h3 : ({0, 1, m + 3} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.mpr ⟨0, 1, m + 3, by omega, by omega, by omega, rfl⟩
    have hv : ({0, 1, m + 3} : Finset ℕ) ⊆ (chain m).vertices := by
      rw [hV]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    have hz : m + 4 ∉ (chain m).vertices := by
      rw [hV]
      simp
    have fresh : Disjoint (chain m).edges (spokes {0, 1, m + 3} (m + 4)) := by
      rw [Finset.disjoint_left]
      intro e he he'
      unfold spokes at he'
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he'
      have := (hE _ he).1 (Finset.mem_insert_self (m + 4) {x})
      simp at this
    refine ⟨Sphere.forward hS (Move.split _ _ _ hF h3 hv hz fresh), ?_, ?_, ?_⟩
    · show insert (m + 4) (chain m).vertices = Finset.range (m + 1 + 4)
      rw [hV]
      ext x
      simp only [Finset.mem_insert, Finset.mem_range]
      constructor <;> intro h <;> omega
    · show ({0, 1, m + 1 + 3} : Finset ℕ) ∈
        (chain m).faces.erase {0, 1, m + 3} ∪ cone {0, 1, m + 3} (m + 4)
      apply Finset.mem_union_right
      unfold cone
      refine Finset.mem_image.mpr ⟨{0, 1}, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        constructor
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          omega
        · exact Finset.card_pair_eq_two_iff.mpr (by omega)
      · ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> intro h <;> omega
    · intro e he
      change e ∈ (chain m).edges ∪ spokes {0, 1, m + 3} (m + 4) at he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨h1, h2⟩ := hE e he
        refine ⟨fun x hx => ?_, h2⟩
        have := h1 hx
        simp only [Finset.mem_range] at this ⊢
        omega
      · unfold spokes at he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        show ({m + 4, x} : Finset ℕ) ⊆ _ ∧ ({m + 4, x} : Finset ℕ).card = 2
        refine ⟨?_, ?_⟩
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          simp only [Finset.mem_range]
          omega
        · rw [Finset.card_pair_eq_two_iff]
          omega

end OMA.S_oeis_a294224.Pf

open OMA.S_oeis_a294224 OMA.S_oeis_a294224.Pf

theorem OMA.solution : type_of% @OMA.S_oeis_a294224.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  obtain ⟨hS, hV, -, hE⟩ := chain_spec m
  have hcard := sphere_card hS
  rw [hV, Finset.card_range] at hcard
  have hGcard : ((Finset.range (m + 4)).powersetCard 2).card = (m + 4).choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_range]
  have hsub : (chain m).edges ⊆ (Finset.range (m + 4)).powersetCard 2 :=
    fun e he => Finset.mem_powersetCard.mpr (hE e he)
  have planar_le : ∀ e, planar (Finset.range (m + 4)) e → e.card + 6 ≤ 3 * (m + 4) := by
    rintro e ⟨K, hK, hKv, heK⟩
    have h1 := sphere_card hK
    rw [hKv, Finset.card_range] at h1
    have h2 := Finset.card_le_card heK
    omega
  have hch : (m + 4).choose 2 = (m * (m + 1) + 6 * m + 12) / 2 := by
    rw [Nat.choose_two_right]
    have h41 : m + 4 - 1 = m + 3 := by omega
    rw [h41]
    congr 1
    ring
  have hsd : ((Finset.range (m + 4)).powersetCard 2 \ (chain m).edges).card
      = (m + 4).choose 2 - (chain m).edges.card := by
    rw [Finset.card_sdiff_of_subset hsub, hGcard]
  constructor
  · refine ⟨(Finset.range (m + 4)).powersetCard 2, subset_rfl,
      ((Finset.range (m + 4)).powersetCard 2 \ (chain m).edges).card, ⟨?_, ?_⟩, ?_⟩
    · exact ⟨(chain m).edges, hsub, ⟨chain m, hS, hV, subset_rfl⟩, rfl⟩
    · rintro s ⟨e, -, hp, rfl⟩
      have h1 := planar_le e hp
      have h2 := Finset.card_le_card_sdiff_add_card
        (s := (Finset.range (m + 4)).powersetCard 2) (t := e)
      rw [hGcard] at h2
      rw [hsd]
      omega
    · rw [hsd, hch]
      simp only [Nat.add_sub_cancel]
      generalize m * (m + 1) = t at *
      omega
  · rintro len ⟨g, hg, k, ⟨-, hkmin⟩, rfl⟩
    have hk : k ≤ (g \ (g ∩ (chain m).edges)).card :=
      hkmin ⟨g ∩ (chain m).edges, Finset.inter_subset_left,
        ⟨chain m, hS, hV, Finset.inter_subset_right⟩, rfl⟩
    have h2 : g \ (g ∩ (chain m).edges) ⊆ (Finset.range (m + 4)).powersetCard 2 \ (chain m).edges := by
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hg hx.1, fun h => hx.2 (Finset.mem_inter.mpr ⟨hx.1, h⟩)⟩
    have h3 := Finset.card_le_card h2
    rw [hsd, hch] at h3
    simp only [Nat.add_sub_cancel]
    generalize m * (m + 1) = t at *
    omega
