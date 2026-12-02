import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H3.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H3.R2.H2.R1
-- Credit: @joffewilliam
-- The triples form a linear tripartite system, so the triangle removal lemma gives cubically many
-- triangles in its shadow. Each triangle is a compatible anchor for the triple on its far side, and
-- averaging shows that many triples have linearly many anchors.

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles Sum3
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2_H2_R1.H1 := by
  intro η hη
  have hε : (0 : ℝ) < η / 9 := div_pos hη (by norm_num)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = triangleRemovalBound (η / 9) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact triangleRemovalBound_pos hε
  refine ⟨13 * δ, mul_pos (by norm_num) hδ, 1, ?_⟩
  intro V B _ _ E a b h hN haE hab hah hbh hbig
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := hN
    exact_mod_cast this
  obtain ⟨t, ht⟩ : ∃ t : Finset (V × V × V),
      t = Finset.univ.image (fun e : B => (a e, b e, h e)) := ⟨_, rfl⟩
  have mem : ∀ x y z, (x, y, z) ∈ t → ∃ e : B, a e = x ∧ b e = y ∧ h e = z := by
    intro x y z hm
    rw [ht] at hm
    obtain ⟨e, _, he⟩ := Finset.mem_image.1 hm
    simp only [Prod.mk.injEq] at he
    exact ⟨e, he.1, he.2.1, he.2.2⟩
  have hdis : ExplicitDisjoint t := by
    constructor
    · intro x y z x' h1 h2
      obtain ⟨e, a1, b1, c1⟩ := mem _ _ _ h1
      obtain ⟨f, a2, b2, c2⟩ := mem _ _ _ h2
      have ef : e = f := hbh (Prod.ext (b1.trans b2.symm) (c1.trans c2.symm))
      rw [← a1, ← a2, ef]
    · intro x y z y' h1 h2
      obtain ⟨e, a1, b1, c1⟩ := mem _ _ _ h1
      obtain ⟨f, a2, b2, c2⟩ := mem _ _ _ h2
      have ef : e = f := hah (Prod.ext (a1.trans a2.symm) (c1.trans c2.symm))
      rw [← b1, ← b2, ef]
    · intro x y z z' h1 h2
      obtain ⟨e, a1, b1, c1⟩ := mem _ _ _ h1
      obtain ⟨f, a2, b2, c2⟩ := mem _ _ _ h2
      have ef : e = f := hab (Prod.ext (a1.trans a2.symm) (b1.trans b2.symm))
      rw [← c1, ← c2, ef]
  have htcard : t.card = Fintype.card B := by
    rw [ht, Finset.card_image_of_injective, Finset.card_univ]
    intro e f ef
    exact hab (Prod.ext (congrArg (fun z : V × V × V => z.1) ef)
      (congrArg (fun z : V × V × V => z.2.1) ef))
  have hfar : (graph t).FarFromTriangleFree (η / 9 : ℝ) := by
    haveI := hdis
    refine farFromTriangleFree t ?_
    rw [htcard]
    have e : η / 9 * (((Fintype.card V + Fintype.card V + Fintype.card V) ^ 2 : ℕ) : ℝ)
        = η * (Fintype.card V : ℝ) ^ 2 := by
      push_cast
      ring
    rw [e]
    exact hbig
  have hcl := hfar.le_card_cliqueFinset
  rw [← hδdef] at hcl
  obtain ⟨Tri, hTri⟩ : ∃ Tri : Finset (V × V × V), Tri = Finset.univ.filter (fun q =>
      (∃ z, (q.1, q.2.1, z) ∈ t) ∧ (∃ y, (q.1, y, q.2.2) ∈ t) ∧ (∃ x, (x, q.2.1, q.2.2) ∈ t)) :=
    ⟨_, rfl⟩
  have hcliq : ((graph t).cliqueFinset 3).card ≤ Tri.card := by
    have hsub : (graph t).cliqueFinset 3 ⊆ Tri.image (fun q =>
        ({in₀ q.1, in₁ q.2.1, in₂ q.2.2} : Finset (V ⊕ V ⊕ V))) := by
      intro s hs
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := hs
      have make : ∀ x y z : V, (graph t).Adj (in₀ x) (in₁ y) → (graph t).Adj (in₀ x) (in₂ z) →
          (graph t).Adj (in₁ y) (in₂ z) →
          ({u, v, w} : Finset (V ⊕ V ⊕ V)) = {in₀ x, in₁ y, in₂ z} →
          ({u, v, w} : Finset (V ⊕ V ⊕ V)) ∈ Tri.image (fun q =>
            ({in₀ q.1, in₁ q.2.1, in₂ q.2.2} : Finset (V ⊕ V ⊕ V))) := by
        intro x y z h1 h2 h3 e
        refine Finset.mem_image.2 ⟨(x, y, z), ?_, e.symm⟩
        rw [hTri]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Graph.in₀₁_iff.1 h1, Graph.in₀₂_iff.1 h2,
          Graph.in₁₂_iff.1 h3⟩
      have kind : ∀ p q : V ⊕ V ⊕ V, (graph t).Adj p q →
          (∃ x y, p = in₀ x ∧ q = in₁ y) ∨ (∃ x y, p = in₁ y ∧ q = in₀ x)
          ∨ (∃ x z, p = in₀ x ∧ q = in₂ z) ∨ (∃ x z, p = in₂ z ∧ q = in₀ x)
          ∨ (∃ y z, p = in₁ y ∧ q = in₂ z) ∨ (∃ y z, p = in₂ z ∧ q = in₁ y) := by
        intro p q hpq
        change Rel t p q at hpq
        cases hpq with
        | in₀₁ _ => exact Or.inl ⟨_, _, rfl, rfl⟩
        | in₁₀ _ => exact Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)
        | in₀₂ _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))
        | in₂₀ _ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)))
        | in₁₂ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))))
        | in₂₁ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))))
      have ne01 : ∀ x y : V, (in₀ x : V ⊕ V ⊕ V) ≠ in₁ y := fun x y h => by
        simp [in₀, in₁] at h
      have ne02 : ∀ x z : V, (in₀ x : V ⊕ V ⊕ V) ≠ in₂ z := fun x z h => by
        simp [in₀, in₂] at h
      have ne12 : ∀ y z : V, (in₁ y : V ⊕ V ⊕ V) ≠ in₂ z := fun y z h => by
        simp [in₁, in₂] at h
      have n00 : ∀ x x' : V, ¬ (graph t).Adj (in₀ x) (in₀ x') := fun _ _ => Graph.not_in₀₀
      have n11 : ∀ y y' : V, ¬ (graph t).Adj (in₁ y) (in₁ y') := fun _ _ => Graph.not_in₁₁
      have n22 : ∀ z z' : V, ¬ (graph t).Adj (in₂ z) (in₂ z') := fun _ _ => Graph.not_in₂₂
      have part : ∀ p : V ⊕ V ⊕ V, (∃ x, p = in₀ x) ∨ (∃ y, p = in₁ y) ∨ (∃ z, p = in₂ z) := by
        intro p
        rcases p with x | y | z
        · exact Or.inl ⟨x, rfl⟩
        · exact Or.inr (Or.inl ⟨y, rfl⟩)
        · exact Or.inr (Or.inr ⟨z, rfl⟩)
      rcases part u with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
        rcases part v with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
        rcases part w with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
        first
          | exact absurd huv (n00 _ _)
          | exact absurd huv (n11 _ _)
          | exact absurd huv (n22 _ _)
          | exact absurd huw (n00 _ _)
          | exact absurd huw (n11 _ _)
          | exact absurd huw (n22 _ _)
          | exact absurd hvw (n00 _ _)
          | exact absurd hvw (n11 _ _)
          | exact absurd hvw (n22 _ _)
          | exact make p q r huv huw hvw rfl
          | exact make p r q huw huv hvw.symm (by
              ext s
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto)
          | exact make q p r huv.symm hvw huw (by
              ext s
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto)
          | exact make r p q huw.symm hvw.symm huv (by
              ext s
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto)
          | exact make q r p hvw huv.symm huw.symm (by
              ext s
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto)
          | exact make r q p hvw.symm huw.symm huv.symm (by
              ext s
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : B → ℕ, cnt = fun e => (Finset.univ.filter (fun p : ↥E =>
      (∃ j, a j = p.val ∧ b j = b e) ∧ (∃ j, a j = p.val ∧ h j = h e))).card := ⟨_, rfl⟩
  have hTrisum : Tri.card ≤ ∑ e : B, cnt e := by
    obtain ⟨R, hR⟩ : ∃ R : Finset (B × ↥E), R = Finset.univ.filter (fun z : B × ↥E =>
        (∃ j, a j = z.2.val ∧ b j = b z.1) ∧ (∃ j, a j = z.2.val ∧ h j = h z.1)) := ⟨_, rfl⟩
    have hsub : Tri ⊆ R.image (fun z => (z.2.val, b z.1, h z.1)) := by
      intro q hq
      rw [hTri] at hq
      obtain ⟨_, ⟨z', h1⟩, ⟨y', h2⟩, ⟨x', h3⟩⟩ := Finset.mem_filter.1 hq
      obtain ⟨e, _, eb, eh⟩ := mem _ _ _ h3
      obtain ⟨j, ja, jb, _⟩ := mem _ _ _ h1
      obtain ⟨k, ka, _, kh⟩ := mem _ _ _ h2
      have hxE : q.1 ∈ E := by
        rw [← ja]
        exact haE j
      refine Finset.mem_image.2 ⟨(e, ⟨q.1, hxE⟩), ?_, ?_⟩
      · rw [hR]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j, ja, jb.trans eb.symm⟩,
          ⟨k, ka, kh.trans eh.symm⟩⟩
      · show (q.1, b e, h e) = q
        rw [eb, eh]
    have hRsum : R.card = ∑ e : B, cnt e := by
      rw [hR, Finset.card_filter, Fintype.sum_prod_type, hcnt]
      exact Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
    exact hRsum ▸ (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcntn : ∀ e, cnt e ≤ Fintype.card V := by
    intro e
    rw [hcnt]
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_coe]
    exact Finset.card_le_univ E
  have hBn : (Fintype.card B : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h1 : Fintype.card B ≤ Fintype.card (V × V) :=
      Fintype.card_le_of_injective (fun e => (a e, b e)) hab
    rw [Fintype.card_prod] at h1
    rw [pow_two]
    exact_mod_cast h1
  obtain ⟨D, hD⟩ : ∃ D : Finset B, D = Finset.univ.filter (fun e =>
      13 * δ * (Fintype.card V : ℝ) ≤ (cnt e : ℝ)) := ⟨_, rfl⟩
  have hsum : ∑ e : B, (cnt e : ℝ)
      ≤ (D.card : ℝ) * (Fintype.card V : ℝ)
        + (Fintype.card B : ℝ) * (13 * δ * (Fintype.card V : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e => 13 * δ * (Fintype.card V : ℝ) ≤ (cnt e : ℝ)) (fun e => (cnt e : ℝ)), ← hD]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_card_nsmul D _ (Fintype.card V : ℝ) fun e _ => by
        exact_mod_cast hcntn e).trans_eq ?_
      rw [nsmul_eq_mul]
    · refine (Finset.sum_le_card_nsmul _ _ (13 * δ * (Fintype.card V : ℝ)) fun e he =>
        le_of_lt (not_le.1 (Finset.mem_filter.1 he).2)).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (mul_nonneg (by norm_num) hδ.le) hn.le)
      exact_mod_cast Finset.card_le_univ _
  have hlow : 27 * δ * (Fintype.card V : ℝ) ^ 3 ≤ ∑ e : B, (cnt e : ℝ) := by
    have h1 : (((graph t).cliqueFinset 3).card : ℝ) ≤ ∑ e : B, (cnt e : ℝ) := by
      exact_mod_cast hcliq.trans hTrisum
    have e : δ * (Fintype.card (V ⊕ V ⊕ V) : ℝ) ^ 3 = 27 * δ * (Fintype.card V : ℝ) ^ 3 := by
      rw [Fintype.card_sum, Fintype.card_sum]
      push_cast
      ring
    rw [← e]
    exact hcl.trans h1
  have hDbig : 13 * δ * (Fintype.card V : ℝ) ^ 2 ≤ (D.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hBn
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13) hδ.le) hn.le)
    have h2 : (14 * δ * (Fintype.card V : ℝ) ^ 2) * (Fintype.card V : ℝ)
        ≤ (D.card : ℝ) * (Fintype.card V : ℝ) := by
      have h3 := hlow.trans hsum
      nlinarith [h1, h3]
    have h4 := le_of_mul_le_mul_right h2 hn
    have h5 : 0 ≤ δ * (Fintype.card V : ℝ) ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
    linarith
  refine ⟨D, hDbig, fun e he => ?_⟩
  rw [hD] at he
  have h := (Finset.mem_filter.1 he).2
  rw [hcnt] at h
  exact h
