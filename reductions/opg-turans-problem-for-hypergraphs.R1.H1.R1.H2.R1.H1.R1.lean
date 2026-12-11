import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1

/-!
# ex(10, K4^(3)) <= 75 from the two extremal families on 9 vertices

A computer enumeration (vertex extension with canonical forms) finds exactly two
tetrahedron-free 3-graphs with 54 triples on 9 vertices, up to isomorphism: Turan's
3+3+3 construction `G0` and one more family `G1`, both 18-regular. A family with at
least 76 triples on 10 vertices has a vertex `y` of degree at most 22 (degree sum
3|F|), so the triples avoiding `y` form a tetrahedron-free family with at least 54
triples on 9 vertices: a copy of `G0` or `G1` (H1). The triples through `y` then form
a graph on the other 9 vertices none of whose triangles completes a triple of the
copy to a tetrahedron, and such a graph has at most 21 edges (H2 for `G0`, H3 for
`G1`; checked by branch and bound and by a SAT solver). Hence at most 54 + 21 = 75.

Credit: @AscentSB
-/

namespace OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1_H1_R1

/-- Classification: a tetrahedron-free family of at least 54 triples avoiding a vertex
`y` of `Fin 10` is, after a permutation sending `y` to `9`, one of the two families. -/
def H1 : Prop :=
  ∀ (y : Fin 10) (G : Finset (Finset (Fin 10))),
    (∀ e ∈ G, e.card = 3 ∧ y ∉ e) →
    (∀ K : Finset (Fin 10), K.card = 4 → ¬ K.powersetCard 3 ⊆ G) →
    54 ≤ G.card →
    ∃ σ : Equiv.Perm (Fin 10), σ y = 9 ∧
      (G.image (fun e => e.image σ) =
        ({{0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 6}, {0, 3, 7},
          {0, 3, 8}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 5, 6}, {0, 5, 7}, {0, 5, 8}, {0, 6, 7},
          {0, 6, 8}, {0, 7, 8}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 6}, {1, 3, 7}, {1, 3, 8},
          {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 6, 7}, {1, 6, 8},
          {1, 7, 8}, {2, 3, 6}, {2, 3, 7}, {2, 3, 8}, {2, 4, 6}, {2, 4, 7}, {2, 4, 8}, {2, 5, 6},
          {2, 5, 7}, {2, 5, 8}, {2, 6, 7}, {2, 6, 8}, {2, 7, 8}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8},
          {3, 5, 6}, {3, 5, 7}, {3, 5, 8}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}} : Finset (Finset (Fin 10))) ∨
       G.image (fun e => e.image σ) =
        ({{0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 2, 6}, {0, 3, 7},
          {0, 3, 8}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 5, 6}, {0, 5, 7}, {0, 5, 8}, {0, 6, 7},
          {0, 6, 8}, {0, 7, 8}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 3, 7}, {1, 3, 8},
          {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 6, 7}, {1, 6, 8},
          {1, 7, 8}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 4, 7}, {2, 4, 8}, {2, 5, 7}, {2, 5, 8},
          {2, 6, 7}, {2, 6, 8}, {2, 7, 8}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8}, {3, 5, 6}, {3, 5, 7},
          {3, 5, 8}, {3, 6, 7}, {3, 6, 8}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}} : Finset (Finset (Fin 10))))

/-- Link bound over Turan's construction `G0` on `0, ..., 8`: at most 21 triples
through `9`. -/
def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 10)),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin 10), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    F.filter (fun e => (9 : Fin 10) ∉ e) =
      ({{0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 6}, {0, 3, 7},
          {0, 3, 8}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 5, 6}, {0, 5, 7}, {0, 5, 8}, {0, 6, 7},
          {0, 6, 8}, {0, 7, 8}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 6}, {1, 3, 7}, {1, 3, 8},
          {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 6, 7}, {1, 6, 8},
          {1, 7, 8}, {2, 3, 6}, {2, 3, 7}, {2, 3, 8}, {2, 4, 6}, {2, 4, 7}, {2, 4, 8}, {2, 5, 6},
          {2, 5, 7}, {2, 5, 8}, {2, 6, 7}, {2, 6, 8}, {2, 7, 8}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8},
          {3, 5, 6}, {3, 5, 7}, {3, 5, 8}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}} : Finset (Finset (Fin 10))) →
    (F.filter (fun e => (9 : Fin 10) ∈ e)).card ≤ 21

/-- Link bound over the second extremal family `G1` on `0, ..., 8`: at most 21 triples
through `9`. -/
def H3 : Prop :=
  ∀ F : Finset (Finset (Fin 10)),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin 10), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    F.filter (fun e => (9 : Fin 10) ∉ e) =
      ({{0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 2, 6}, {0, 3, 7},
          {0, 3, 8}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 5, 6}, {0, 5, 7}, {0, 5, 8}, {0, 6, 7},
          {0, 6, 8}, {0, 7, 8}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 3, 7}, {1, 3, 8},
          {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 6, 7}, {1, 6, 8},
          {1, 7, 8}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 4, 7}, {2, 4, 8}, {2, 5, 7}, {2, 5, 8},
          {2, 6, 7}, {2, 6, 8}, {2, 7, 8}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8}, {3, 5, 6}, {3, 5, 7},
          {3, 5, 8}, {3, 6, 7}, {3, 6, 8}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}} : Finset (Finset (Fin 10))) →
    (F.filter (fun e => (9 : Fin 10) ∈ e)).card ≤ 21

/-- Degree sum: every triple is counted once at each of its 3 vertices. -/
lemma degree_sum (F : Finset (Finset (Fin 10))) (hF : ∀ e ∈ F, e.card = 3) :
    ∑ y : Fin 10, (F.filter (fun e => y ∈ e)).card = 3 * F.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ e ∈ F, (∑ y : Fin 10, if y ∈ e then 1 else 0) = 3 := by
    intro e he
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter, hF e he]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Some vertex has degree at most the average. -/
lemma exists_low_degree (F : Finset (Finset (Fin 10))) (hF : ∀ e ∈ F, e.card = 3) :
    ∃ y : Fin 10, 10 * (F.filter (fun e => y ∈ e)).card ≤ 3 * F.card := by
  by_contra hcon
  push Not at hcon
  have hlt : ∑ _y : Fin 10, 3 * F.card < ∑ y : Fin 10, 10 * (F.filter (fun e => y ∈ e)).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun y _ => hcon y)
  have hmul : ∑ y : Fin 10, 10 * (F.filter (fun e => y ∈ e)).card =
      10 * ∑ y : Fin 10, (F.filter (fun e => y ∈ e)).card := (Finset.mul_sum _ _ _).symm
  rw [hmul, degree_sum F hF] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

/-- Relabelling a family of sets by a permutation. -/
lemma image_image_injective (σ : Equiv.Perm (Fin 10)) :
    Function.Injective (fun e : Finset (Fin 10) => e.image σ) := by
  intro a b h
  have := congrArg (fun e : Finset (Fin 10) => e.image σ.symm) h
  simpa [Finset.image_image] using this

/-- Relabelling preserves tetrahedron-freeness. -/
lemma free_image (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10)))
    (hfree : ∀ K : Finset (Fin 10), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    ∀ K : Finset (Fin 10), K.card = 4 →
      ¬ K.powersetCard 3 ⊆ F.image (fun e => e.image σ) := by
  intro K hK hsub
  apply hfree (K.image σ.symm) (by rw [Finset.card_image_of_injective _ σ.symm.injective, hK])
  intro t ht
  rw [Finset.mem_powersetCard] at ht
  have ht' : t.image σ ∈ K.powersetCard 3 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, by rw [Finset.card_image_of_injective _ σ.injective, ht.2]⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (ht.1 hz)
    simpa using hw
  obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp (hsub ht')
  rwa [← image_image_injective σ hEq]

theorem main : H1 → H2 → H3 → OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 F hF hfree
  by_contra hbig
  push Not at hbig
  obtain ⟨y, hy⟩ := exists_low_degree F hF
  set G := F.filter (fun e => y ∉ e) with hG
  have hsplit : (F.filter (fun e => y ∈ e)).card + G.card = F.card := by
    rw [hG]
    exact Finset.card_filter_add_card_filter_not (s := F) (p := fun e => y ∈ e)
  have hGcard : 54 ≤ G.card := by omega
  have hGsub : G ⊆ F := Finset.filter_subset _ _
  obtain ⟨σ, hσ, hcases⟩ := h1 y G
    (fun e he => ⟨hF e (hGsub he), (Finset.mem_filter.mp he).2⟩)
    (fun K hK hsub => hfree K hK (hsub.trans hGsub)) hGcard
  set F' := F.image (fun e => e.image σ) with hF'
  have hinj := image_image_injective σ
  have hmem9 : ∀ e : Finset (Fin 10), (9 : Fin 10) ∈ e.image σ ↔ y ∈ e := by
    intro e
    rw [← hσ, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, hzy⟩
      rwa [σ.injective hzy] at hz
    · intro h
      exact ⟨y, h, rfl⟩
  have hF'3 : ∀ e ∈ F', e.card = 3 := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ σ.injective, hF d hd]
  have hF'free := free_image σ F hfree
  have hout : F'.filter (fun e => (9 : Fin 10) ∉ e) = G.image (fun e => e.image σ) := by
    rw [hF', hG, Finset.filter_image]
    congr 1
    ext e
    simp [hmem9]
  have hin : (F'.filter (fun e => (9 : Fin 10) ∈ e)).card = (F.filter (fun e => y ∈ e)).card := by
    rw [hF', Finset.filter_image]
    rw [Finset.card_image_of_injective _ hinj]
    congr 1
    ext e
    simp [hmem9]
  have hGimg : (G.image (fun e => e.image σ)).card = G.card :=
    Finset.card_image_of_injective _ hinj
  rcases hcases with hc | hc
  · have hlink := h2 F' hF'3 hF'free (hout.trans hc)
    rw [hc] at hGimg
    have h54 : G.card = 54 := by
      rw [← hGimg]
      set_option maxRecDepth 100000 in decide
    omega
  · have hlink := h3 F' hF'3 hF'free (hout.trans hc)
    rw [hc] at hGimg
    have h54 : G.card = 54 := by
      rw [← hGimg]
      set_option maxRecDepth 100000 in decide
    omega

end OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1_H1_R1
