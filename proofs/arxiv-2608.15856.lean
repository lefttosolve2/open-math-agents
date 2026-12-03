import OMAStatements.S_arxiv_2608_15856

namespace OMA.X_arxiv_2608_15856

open DirectSum Finset

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable (G : ℕ → Submodule k A) [GradedRing G]

private def positiveIdeal : Ideal A := RingHom.ker (GradedRing.projZeroRingHom G)

private lemma homogeneous_generators [IsNoetherian A A] :
    ∃ s : Finset A, Submodule.span A (s : Set A) = positiveIdeal G ∧
      ∀ a ∈ s, ∃ d : ℕ, 0 < d ∧ a ∈ G d := by
  classical
  let I : Ideal A := positiveIdeal G
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian (I : Submodule A A)
  let pieces (a : A) :=
    (decompose G a).support.image (fun n => (decompose G a n : A))
  let s := t.biUnion pieces
  have memI (a : A) (ha : a ∈ t) : a ∈ I := by
    rw [← ht]
    exact Submodule.subset_span ha
  have hdeg (a : A) (ha : a ∈ s) : ∃ d : ℕ, 0 < d ∧ a ∈ G d := by
    obtain ⟨b,hbt,hbp⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hbp
    refine ⟨d,?_ ,(decompose G b d).2⟩
    by_contra! hdz
    obtain rfl : d = 0 := by omega
    have hk : (decompose G b 0 : A) = 0 := RingHom.mem_ker.mp (memI b hbt)
    exact (DFinsupp.mem_support_iff.mp hd) (Subtype.ext hk)
  refine ⟨s, le_antisymm (Submodule.span_le.mpr ?_) ?_, hdeg⟩
  · intro a ha
    obtain ⟨d,hd,had⟩ := hdeg a ha
    exact RingHom.mem_ker.mpr (decompose_of_mem_ne G had hd.ne')
  · change (I : Submodule A A) ≤ _
    rw [← ht]
    apply Submodule.span_le.mpr
    intro b hb
    rw [← sum_support_decompose G b]
    apply Submodule.sum_mem
    intro n hn
    exact Submodule.subset_span
      (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩)

private lemma component_combination {s : Finset A}
    (hspan : Submodule.span A (s : Set A) = positiveIdeal G)
    (degree : ↥s → ℕ) (hg : ∀ g : ↥s, g.1 ∈ G (degree g))
    {n : ℕ} (hn : 0 < n) {a : A} (ha : a ∈ G n) :
    ∃ c : ↥s → A,
      a = ∑ g : ↥s, if degree g ≤ n then
        (decompose G (c g) (n-degree g) : A) * g.1 else 0 := by
  have hI : a ∈ positiveIdeal G :=
    RingHom.mem_ker.mpr (decompose_of_mem_ne G ha hn.ne')
  rw [← hspan] at hI
  obtain ⟨c,hc⟩ := Submodule.mem_span_finset'.mp hI
  refine ⟨c,?_⟩
  calc
    a = GradedAlgebra.proj G n a := (decompose_of_mem_same G ha).symm
    _ = ∑ g : ↥s, GradedAlgebra.proj G n (c g * g.1) := by
      rw [← map_sum]
      congr 1
      exact hc.symm
    _ = _ := Finset.sum_congr rfl fun g _ =>
      coe_decompose_mul_of_right_mem G n (hg g)

private lemma adjoin_of_homogeneous_generators {s : Finset A}
    (hspan : Submodule.span A (s : Set A) = positiveIdeal G)
    (degree : ↥s → ℕ) (hpos : ∀ g, 0 < degree g)
    (hg : ∀ g : ↥s, g.1 ∈ G (degree g))
    (hzero : (G 0 : Set A) = Set.range (algebraMap k A)) :
    Algebra.adjoin k (s : Set A) = ⊤ := by
  classical
  let B := Algebra.adjoin k (s : Set A)
  have homogeneous (n : ℕ) : ∀ a ∈ G n, a ∈ B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      rcases eq_or_ne n 0 with rfl | hn
      · have ha' : a ∈ Set.range (algebraMap k A) := hzero ▸ ha
        obtain ⟨r,rfl⟩ := ha'
        exact B.algebraMap_mem r
      · obtain ⟨c,hc⟩ := component_combination G hspan degree hg (Nat.pos_of_ne_zero hn) ha
        rw [hc]
        apply Subalgebra.sum_mem
        intro g _
        split_ifs with he
        · apply B.mul_mem
          · exact ih _ (Nat.sub_lt (Nat.pos_of_ne_zero hn) (hpos g)) _ (decompose G (c g) _).2
          · exact Algebra.subset_adjoin g.2
        · exact B.zero_mem
  apply le_antisymm le_top
  intro a _
  rw [← sum_support_decompose G a]
  exact Subalgebra.sum_mem B (fun n _ => homogeneous n _ (decompose G a n).2)

private lemma graded_pieces_fg {s : Finset A}
    (hspan : Submodule.span A (s : Set A) = positiveIdeal G)
    (degree : ↥s → ℕ) (hpos : ∀ g, 0 < degree g)
    (hg : ∀ g : ↥s, g.1 ∈ G (degree g))
    (hzero : (G 0 : Set A) = Set.range (algebraMap k A))
    (n : ℕ) : (G n).FG := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · suffices he : G 0 = Submodule.span k {(1 : A)} by
        rw [he]
        exact Submodule.fg_span_singleton _
      ext a
      change a ∈ (G 0 : Set A) ↔ _
      rw [hzero, Submodule.mem_span_singleton]
      simp [Algebra.smul_def]
    · let Q (g : ↥s) : Submodule k A :=
        if degree g ≤ n then (G (n-degree g)).map (LinearMap.mulRight k g.1) else ⊥
      have hQ : (⨆ g, Q g).FG := by
        apply Submodule.fg_iSup
        intro g
        unfold Q
        split_ifs with he
        · exact (ih _ (Nat.sub_lt (Nat.pos_of_ne_zero hn) (hpos g))).map _
        · exact Submodule.fg_bot
      have he : (⨆ g, Q g) = G n := by
        apply le_antisymm
        · apply iSup_le
          intro g
          unfold Q
          split_ifs with hg'
          · rintro _ ⟨x,hx,rfl⟩
            rw [LinearMap.mulRight_apply, ← Nat.sub_add_cancel hg']
            exact SetLike.mul_mem_graded hx (hg g)
          · exact bot_le
        · intro a ha
          obtain ⟨c,hc⟩ := component_combination G hspan degree hg (Nat.pos_of_ne_zero hn) ha
          rw [hc]
          apply Submodule.sum_mem
          intro g _
          apply Submodule.mem_iSup_of_mem g
          unfold Q
          split_ifs
          · exact ⟨_, (decompose G (c g) _).2, rfl⟩
          · exact Submodule.zero_mem _
      rwa [he] at hQ

end OMA.X_arxiv_2608_15856

open OMA.X_arxiv_2608_15856 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := by
  intro k A _ _ _ G _ _ hzero
  classical
  obtain ⟨s,hspan,hdeg⟩ := homogeneous_generators G
  choose degree hpos hg using
    (fun g : ↥s => hdeg g.1 g.2)
  exact ⟨⟨⟨s, adjoin_of_homogeneous_generators G hspan degree hpos hg hzero⟩⟩,
    fun n => (Submodule.fg_iff_finiteDimensional _).mp (graded_pieces_fg G hspan degree hpos hg hzero n)⟩
