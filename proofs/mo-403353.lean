import OMAStatements.S_mo_403353
import Mathlib

/-!
Double counting incidences gives n + (sum of degrees) = (sum of weights) + (number of edges m).
Since every weight is at least the degree, each weight is at most n and m is at most n. Vertices
of degree at most one carry at least two units of excess weight, and vertices of degree at least
two inject into pairs of edges (two edges meet in at most one vertex), which gives the vertex
bound. A labeled hypergraph is the same as an admissible pair (edge table, bounded weights).
Permutations act on these pairs, compatibly with relabel; the unlabeled objects at a vertex count
are the orbits, and Burnside's lemma gives their number times v! as the sum of fixed counts.
-/

set_option maxHeartbeats 1000000 in
open Classical OMA.S_mo_403353 in
theorem OMA.solution : type_of% @OMA.S_mo_403353.main := by
  intro n
  have bounds : ∀ (v : ℕ) (E : EdgeFamily v) (w : Fin v → ℕ), admissible E w → phi E w = n →
      v ≤ vertexBound n ∧ ∀ x, w x ≤ n := by
    intro v E w hadm hphi
    obtain ⟨hw, hlin⟩ := hadm
    have hcard2 : ∀ e ∈ E, 2 ≤ e.card := fun e he => by
      have := (hlin e he e he).2 rfl
      rwa [Finset.inter_self] at this
    have hdeg : ∀ x, degree E x ≤ w x := fun x => le_trans (le_max_left _ _) (hw x)
    have h3 : ∀ x, 3 ≤ w x := fun x => le_trans (le_max_right _ _) (hw x)
    have hdc : ∑ x, degree E x = ∑ e ∈ E, e.card := by
      unfold degree
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp
    have hsub : ∑ e ∈ E, (e.card - 1) + E.card = ∑ e ∈ E, e.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e he => Nat.sub_add_cancel (le_trans (by norm_num) (hcard2 e he))
    have hWD : ∑ x, degree E x ≤ ∑ x, w x := Finset.sum_le_sum fun x _ => hdeg x
    have hphi' : n + ∑ x, degree E x = ∑ x, w x + E.card := by
      unfold phi at hphi
      omega
    have hwx : ∀ x, w x ≤ n := by
      intro x
      have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ x)
      have h2 := Finset.add_sum_erase Finset.univ (degree E) (Finset.mem_univ x)
      have h3' : ∑ y ∈ Finset.univ.erase x, degree E y ≤ ∑ y ∈ Finset.univ.erase x, w y :=
        Finset.sum_le_sum fun y _ => hdeg y
      have h4 : degree E x ≤ E.card := Finset.card_filter_le _ _
      omega
    have hS1 : 2 * (Finset.univ.filter fun x => degree E x ≤ 1).card ≤ n - E.card := by
      have : ∑ x, (degree E x + if degree E x ≤ 1 then 2 else 0) ≤ ∑ x, w x :=
        Finset.sum_le_sum fun x _ => by
          have := h3 x
          have := hdeg x
          split_ifs <;> omega
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at this
      omega
    have hS2 : (Finset.univ.filter fun x => ¬ degree E x ≤ 1).card ≤ E.card.choose 2 := by
      rw [← Finset.card_powersetCard]
      have hex : ∀ x, ¬ degree E x ≤ 1 → ∃ t ⊆ E.filter (fun e => x ∈ e), t.card = 2 :=
        fun x hx => Finset.exists_subset_card_eq (by unfold degree at hx; omega)
      let pick : Fin v → Finset (Finset (Fin v)) := fun x =>
        if h : ¬ degree E x ≤ 1 then Classical.choose (hex x h) else ∅
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        have hsx := Classical.choose_spec (hex x hx.2)
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        simp only [pick, dif_pos hx.2]
        exact ⟨hsx.1.trans (Finset.filter_subset _ _), hsx.2⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        by_contra hne
        have hsx := Classical.choose_spec (hex x hx.2)
        have hsy := Classical.choose_spec (hex y hy.2)
        simp only [pick, dif_pos hx.2, dif_pos hy.2] at hxy
        obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.1 hsx.2
        have ha : a ∈ Classical.choose (hex x hx.2) := by rw [hab']; simp
        have hb : b ∈ Classical.choose (hex x hx.2) := by rw [hab']; simp
        have hax := Finset.mem_filter.1 (hsx.1 ha)
        have hbx := Finset.mem_filter.1 (hsx.1 hb)
        rw [hxy] at ha hb
        have hay := Finset.mem_filter.1 (hsy.1 ha)
        have hby := Finset.mem_filter.1 (hsy.1 hb)
        exact hab ((hlin a hax.1 b hbx.1).1 (Finset.one_lt_card.2
          ⟨x, Finset.mem_inter.2 ⟨hax.2, hbx.2⟩, y, Finset.mem_inter.2 ⟨hay.2, hby.2⟩, hne⟩))
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x : Fin v => degree E x ≤ 1)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have hmn : E.card ≤ n := by omega
    have hch := Nat.choose_le_choose 2 hmn
    refine ⟨?_, hwx⟩
    unfold vertexBound
    omega
  obtain ⟨mkH, hmkV, hmkE⟩ : ∃ mkH : ∀ v, EdgeFamily v → Hypergraph (Fin v),
      (∀ v E, (mkH v E).vertexSet = Set.univ) ∧
      (∀ v E, (mkH v E).edgeSet =
        (fun e : Finset (Fin v) => (e : Set (Fin v))) '' (E : Set (Finset (Fin v)))) :=
    ⟨fun v E => ⟨Set.univ, (fun e : Finset (Fin v) => (e : Set (Fin v))) '' (E : Set (Finset (Fin v))),
      fun _ _ => Set.subset_univ _⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  have edges_mk : ∀ v (E : EdgeFamily v), edges (mkH v E) = E := by
    intro v E
    ext e
    unfold edges
    rw [Finset.mem_filter, hmkE]
    simp
  have mk_edges : ∀ v (H : Hypergraph (Fin v)), H.vertexSet = Set.univ → mkH v (edges H) = H := by
    intro v H hH
    apply Hypergraph.ext
    · rw [hmkV, hH]
    · ext s
      rw [hmkE]
      constructor
      · rintro ⟨e, he, rfl⟩
        have he' : e ∈ edges H := he
        unfold edges at he'
        exact (Finset.mem_filter.1 he').2
      · intro hs
        refine ⟨s.toFinset, ?_, Set.coe_toFinset s⟩
        have : s.toFinset ∈ edges H := by
          unfold edges
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Set.coe_toFinset]; exact hs⟩
        exact this
  obtain ⟨good, hgood⟩ : ∃ good : ∀ v, EdgeFamily v × (Fin v → Fin (n + 1)) → Prop,
      ∀ v d, good v d ↔
        (admissible d.1 (fun x => (d.2 x : ℕ)) ∧ phi d.1 (fun x => (d.2 x : ℕ)) = n) :=
    ⟨fun _ d => admissible d.1 (fun x => (d.2 x : ℕ)) ∧ phi d.1 (fun x => (d.2 x : ℕ)) = n,
      fun _ _ => Iff.rfl⟩
  have bnd : ∀ v (G : Labeled n v), v ≤ vertexBound n ∧ ∀ x, G.1.weight x ≤ n :=
    fun v G => bounds v _ _ G.2.2.1 G.2.2.2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ∀ v, Labeled n v ≃ {d // good v d}, ∀ v d,
      ((Φ v).symm d).1 = ⟨mkH v d.1.1, fun x => (d.1.2 x : ℕ)⟩ :=
    ⟨fun v =>
      { toFun := fun G => ⟨(edges G.1.graph,
          fun x => ⟨G.1.weight x, Nat.lt_succ_of_le ((bnd v G).2 x)⟩),
          (hgood v _).2 ⟨G.2.2.1, G.2.2.2⟩⟩
        invFun := fun d => ⟨⟨mkH v d.1.1, fun x => d.1.2 x⟩, hmkV v d.1.1, by
          have := (hgood v d.1).1 d.2
          rw [← edges_mk v d.1.1] at this
          exact this⟩
        left_inv := fun G => by
          apply Subtype.ext
          show (⟨mkH v (edges G.1.graph), fun x => G.1.weight x⟩ : Weighted v) = G.1
          rw [mk_edges v _ G.2.1]
        right_inv := fun d => by
          apply Subtype.ext
          apply Prod.ext
          · exact edges_mk v d.1.1
          · rfl }, fun _ _ => rfl⟩
  have ginv : ∀ v (σ : Equiv.Perm (Fin v)) (E : EdgeFamily v) (w : Fin v → ℕ),
      admissible E w → phi E w = n →
      admissible (E.image (fun e => e.map σ.toEmbedding)) (fun x => w (σ.symm x)) ∧
      phi (E.image (fun e => e.map σ.toEmbedding)) (fun x => w (σ.symm x)) = n := by
    intro v σ E w hadm hphi
    have hinj : Function.Injective (fun e : Finset (Fin v) => e.map σ.toEmbedding) :=
      Finset.map_injective _
    have hdeg : ∀ x, degree (E.image (fun e => e.map σ.toEmbedding)) x = degree E (σ.symm x) := by
      intro x
      unfold degree
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      refine Finset.card_equiv (Equiv.refl _) fun e => ?_
      simp only [Finset.mem_filter, Equiv.refl_apply, Finset.mem_map_equiv]
    refine ⟨⟨fun x => ?_, ?_⟩, ?_⟩
    · rw [hdeg]
      exact hadm.1 (σ.symm x)
    · intro e' he' f' hf'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hf'
      show 2 ≤ (e.map σ.toEmbedding ∩ f.map σ.toEmbedding).card ↔
        e.map σ.toEmbedding = f.map σ.toEmbedding
      rw [← Finset.map_inter, Finset.card_map, Finset.map_inj]
      exact hadm.2 e he f hf
    · simp only [phi] at hphi ⊢
      rw [Equiv.sum_comp σ.symm w, Finset.sum_image (fun a _ b _ h => hinj h)]
      simp only [Finset.card_map]
      exact hphi
  have perv : ∀ v, Finite {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)} ∧
      Nat.card {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)} *
        v.factorial = ∑ σ : Equiv.Perm (Fin v), fixedCount n v σ := by
    intro v
    let _ : MulAction (Equiv.Perm (Fin v)) {d // good v d} :=
      { smul := fun σ d => ⟨(d.1.1.image (fun e => e.map σ.toEmbedding), fun x => d.1.2 (σ.symm x)),
          (hgood v _).2 (ginv v σ d.1.1 _ ((hgood v d.1).1 d.2).1 ((hgood v d.1).1 d.2).2)⟩
        one_smul := fun d => by
          have hmap1 : ∀ e : Finset (Fin v), e.map (1 : Equiv.Perm (Fin v)).toEmbedding = e :=
            fun e => Finset.map_refl
          apply Subtype.ext
          apply Prod.ext
          · show d.1.1.image (fun e => e.map (1 : Equiv.Perm (Fin v)).toEmbedding) = d.1.1
            simp only [hmap1, Finset.image_id']
          · rfl
        mul_smul := fun σ τ d => by
          apply Subtype.ext
          apply Prod.ext
          · show d.1.1.image (fun e => e.map (σ * τ).toEmbedding) =
              (d.1.1.image (fun e => e.map τ.toEmbedding)).image (fun e => e.map σ.toEmbedding)
            rw [Finset.image_image]
            apply Finset.image_congr
            intro e _
            show e.map (σ * τ).toEmbedding = (e.map τ.toEmbedding).map σ.toEmbedding
            rw [Finset.map_map]
            rfl
          · rfl }
    have hK : ∀ (σ : Equiv.Perm (Fin v)) d,
        ((Φ v).symm (σ • d)).1 = relabel ((Φ v).symm d).1 σ := by
      intro σ d
      rw [hΦ, hΦ]
      show (⟨mkH v (d.1.1.image (fun e => e.map σ.toEmbedding)), fun x => (d.1.2 (σ.symm x) : ℕ)⟩ :
        Weighted v) = ⟨(mkH v d.1.1).image σ, fun x => (d.1.2 (σ.symm x) : ℕ)⟩
      congr 1
      apply Hypergraph.ext
      · rw [hmkV, Hypergraph.image_vertexSet, hmkV, Set.image_univ_of_surjective σ.surjective]
      · rw [hmkE, Hypergraph.image_edgeSet, hmkE]
        ext s
        simp
    have hF' : ∀ d, Set.range (relabel ((Φ v).symm d).1) =
        Set.range (fun τ : Equiv.Perm (Fin v) => ((Φ v).symm (τ • d)).1) :=
      fun d => congrArg Set.range (funext fun τ => (hK τ d).symm)
    have hR : ∀ (σ : Equiv.Perm (Fin v)) d,
        Set.range (fun τ : Equiv.Perm (Fin v) => ((Φ v).symm (τ • σ • d)).1) =
          Set.range (fun τ : Equiv.Perm (Fin v) => ((Φ v).symm (τ • d)).1) := by
      intro σ d
      ext X
      constructor
      · rintro ⟨τ, rfl⟩
        refine ⟨τ * σ, ?_⟩
        show ((Φ v).symm ((τ * σ) • d)).1 = ((Φ v).symm (τ • σ • d)).1
        rw [mul_smul]
      · rintro ⟨τ, rfl⟩
        refine ⟨τ * σ⁻¹, ?_⟩
        show ((Φ v).symm ((τ * σ⁻¹) • σ • d)).1 = ((Φ v).symm (τ • d)).1
        rw [← mul_smul, inv_mul_cancel_right]
    have hfix : ∀ σ : Equiv.Perm (Fin v),
        Fintype.card (MulAction.fixedBy {d // good v d} σ) = fixedCount n v σ := by
      intro σ
      rw [← Set.toFinset_card]
      unfold fixedCount
      refine Finset.card_bij' (fun d _ => d.1)
        (fun d hd => ⟨d, (hgood v d).2 ⟨(Finset.mem_filter.1 hd).2.1, (Finset.mem_filter.1 hd).2.2.1⟩⟩)
        ?_ ?_ ?_ ?_
      · intro d hd
        rw [Set.mem_toFinset, MulAction.mem_fixedBy] at hd
        have h1 : d.1.1.image (fun e => e.map σ.toEmbedding) = d.1.1 :=
          congrArg (fun d : {d // good v d} => d.1.1) hd
        have h2 : (fun x => d.1.2 (σ.symm x)) = d.1.2 :=
          congrArg (fun d : {d // good v d} => d.1.2) hd
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ((hgood v d.1).1 d.2).1, ((hgood v d.1).1 d.2).2, h1, fun x => ?_⟩
        have := congrFun h2 (σ x)
        simp only [Equiv.symm_apply_apply] at this
        exact this.symm
      · intro d hd
        rw [Set.mem_toFinset, MulAction.mem_fixedBy]
        obtain ⟨-, -, -, h1, h2⟩ := Finset.mem_filter.1 hd
        apply Subtype.ext
        apply Prod.ext
        · exact h1
        · funext x
          have := h2 (σ.symm x)
          simp only [Equiv.apply_symm_apply] at this
          exact this.symm
      · intro d _
        rfl
      · intro d _
        rfl
    let Fq : Quotient (MulAction.orbitRel (Equiv.Perm (Fin v)) {d // good v d}) → Set (Weighted v) :=
      Quotient.lift (fun d => Set.range (fun τ : Equiv.Perm (Fin v) => ((Φ v).symm (τ • d)).1))
        (fun a b hab => by
          obtain ⟨σ, rfl⟩ := hab
          exact hR σ b)
    have hFinj : Function.Injective Fq := by
      intro a b hab
      obtain ⟨a, rfl⟩ := Quotient.exists_rep a
      obtain ⟨b, rfl⟩ := Quotient.exists_rep b
      apply Quotient.sound
      have h : Set.range (fun τ : Equiv.Perm (Fin v) => ((Φ v).symm (τ • a)).1) =
          Set.range (fun τ : Equiv.Perm (Fin v) => ((Φ v).symm (τ • b)).1) := hab
      have hmem : ((Φ v).symm ((1 : Equiv.Perm (Fin v)) • a)).1 ∈
          Set.range (fun τ : Equiv.Perm (Fin v) => ((Φ v).symm (τ • b)).1) := by
        rw [← h]
        exact ⟨1, rfl⟩
      obtain ⟨τ, hτ⟩ := hmem
      rw [one_smul] at hτ
      exact ⟨τ, (Φ v).symm.injective (Subtype.ext hτ)⟩
    have hrange : ∀ C : Set (Weighted v),
        (∃ G : Labeled n v, C = Set.range (relabel G.val)) ↔ C ∈ Set.range Fq := by
      intro C
      constructor
      · rintro ⟨G, rfl⟩
        refine ⟨Quotient.mk _ (Φ v G), ?_⟩
        show Set.range (fun τ : Equiv.Perm (Fin v) => ((Φ v).symm (τ • Φ v G)).1) =
          Set.range (relabel G.val)
        rw [← hF', (Φ v).symm_apply_apply]
      · rintro ⟨q, rfl⟩
        obtain ⟨d, rfl⟩ := Quotient.exists_rep q
        refine ⟨(Φ v).symm d, ?_⟩
        show Set.range (fun τ : Equiv.Perm (Fin v) => ((Φ v).symm (τ • d)).1) =
          Set.range (relabel ((Φ v).symm d).1)
        rw [hF']
    have e1 : {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)} ≃
        Quotient (MulAction.orbitRel (Equiv.Perm (Fin v)) {d // good v d}) :=
      (Equiv.subtypeEquivRight hrange).trans (Equiv.ofInjective Fq hFinj).symm
    refine ⟨Finite.of_equiv _ e1.symm, ?_⟩
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card]
    have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin v))
      {d // good v d}
    rw [Fintype.card_perm, Fintype.card_fin] at hB
    rw [← hB]
    exact Finset.sum_congr rfl fun σ _ => hfix σ
  have labeled : ∀ v, Nat.card (Labeled n v) = fixedCount n v (Equiv.refl _) := by
    intro v
    rw [Nat.card_congr (Φ v), Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold fixedCount
    refine Finset.card_equiv (Equiv.refl _) fun d => ?_
    simp [hgood]
  have hfin : ∀ v, Finite {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)} :=
    fun v => (perv v).1
  let e2 : Unlabeled n ≃ Σ v : Fin (vertexBound n + 1),
      {C : Set (Weighted v.val) // ∃ G : Labeled n v.val, C = Set.range (relabel G.val)} :=
    { toFun := fun x => ⟨⟨x.1, Nat.lt_succ_of_le (by
          obtain ⟨_, G, _⟩ := x.2
          exact (bnd _ G).1)⟩, x.2⟩
      invFun := fun y => ⟨y.1.val, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨⟨Finite.of_equiv _ e2.symm, ?_⟩,
    fun v => ⟨⟨Finite.of_equiv _ (Φ v).symm, labeled v⟩, fun G => bnd v G⟩⟩
  rw [Nat.card_congr e2, Nat.card_sigma]
  unfold countFormula
  rw [Fin.sum_univ_eq_sum_range (fun v => Nat.card
    {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)}) (vertexBound n + 1)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← (perv v).2, Nat.mul_div_cancel _ (Nat.factorial_pos v)]
