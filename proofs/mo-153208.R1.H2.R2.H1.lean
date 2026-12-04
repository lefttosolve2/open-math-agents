import OMAReductions.R_mo_153208_R1_H2_R2

namespace OMA.P_mo_153208_R1_H2_R2_H1

open OMA.S_mo_153208 OMA.R_mo_153208_R1_H2_R2

private def hasEdge {k : ℕ} (es : List (Fin k × Fin k)) (u v : Fin k) : Bool :=
  (u != v) && es.any (fun p => (u == p.1 && v == p.2) || (u == p.2 && v == p.1))

private def finGraph {k : ℕ} (es : List (Fin k × Fin k)) : SimpleGraph (Fin k) where
  Adj u v := hasEdge es u v = true
  symm := ⟨by
    intro u v h
    simp only [hasEdge, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h ⊢
    rcases h with ⟨hne, p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, p, hp, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, p, hp, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    intro u h
    simp only [hasEdge, bne_self_eq_false, Bool.false_and, Bool.false_eq_true] at h⟩

private instance {k : ℕ} (es : List (Fin k × Fin k)) : DecidableRel (finGraph es).Adj :=
  fun u v => inferInstanceAs (Decidable (hasEdge es u v = true))

private def embedGraph {n k : ℕ} (L : Fin k → Fin n) (G₀ : SimpleGraph (Fin k)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ i j : Fin k, L i = u ∧ L j = v ∧ G₀.Adj i j
  symm := ⟨by
    rintro u v ⟨hne, i, j, rfl, rfl, h⟩
    exact ⟨hne.symm, j, i, rfl, rfl, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma embedGraph_adj_iff {n k : ℕ} {L : Fin k → Fin n} (hL : Function.Injective L)
    (G₀ : SimpleGraph (Fin k)) (i j : Fin k) :
    (embedGraph L G₀).Adj (L i) (L j) ↔ G₀.Adj i j := by
  constructor
  · rintro ⟨_, i', j', hi, hj, h⟩
    rw [← hL hi, ← hL hj]
    exact h
  · intro h
    exact ⟨fun heq => G₀.ne_of_adj h (hL heq), i, j, rfl, rfl, h⟩

private lemma sub_iff_iso_of_ncard_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hcard : G.edgeSet.ncard = H.edgeSet.ncard) :
    Sub G H ↔ Nonempty (G ≃g H) := by
  classical
  constructor
  · rintro ⟨f, hinj⟩
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective f hinj.bijective_of_finite
    have hmap : Set.MapsTo (Sym2.map e) G.edgeSet H.edgeSet := by
      intro x hx
      induction x using Sym2.ind with
      | _ u v => exact f.map_rel' hx
    have himg_sub : Sym2.map e '' G.edgeSet ⊆ H.edgeSet := Set.image_subset_iff.2 hmap
    have himg_card : (Sym2.map e '' G.edgeSet).ncard = H.edgeSet.ncard := by
      rw [Set.ncard_image_of_injective _ (Sym2.map.injective e.injective), hcard]
    have himg_eq : Sym2.map e '' G.edgeSet = H.edgeSet :=
      Set.eq_of_subset_of_ncard_le himg_sub himg_card.ge (Set.toFinite _)
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro u v
    constructor
    · intro huv
      have hmem : s(e u, e v) ∈ Sym2.map e '' G.edgeSet := by rw [himg_eq]; exact huv
      rcases hmem with ⟨x, hx, hxeq⟩
      have h2 : s(u, v) = x := Sym2.map.injective e.injective hxeq.symm
      change s(u, v) ∈ G.edgeSet
      rwa [h2]
    · intro huv
      exact f.map_rel' huv
  · rintro ⟨e⟩
    exact ⟨e.toHom, e.injective⟩

private lemma iso_of_list_bij {n k : ℕ} {G H : SimpleGraph (Fin n)}
    (L₁ L₂ : Fin k → Fin n) (h₁ : Function.Injective L₁) (h₂ : Function.Injective L₂)
    (hG : ∀ u v, G.Adj u v → (∃ i, L₁ i = u) ∧ (∃ j, L₁ j = v))
    (hH : ∀ u v, H.Adj u v → (∃ i, L₂ i = u) ∧ (∃ j, L₂ j = v))
    (hadj : ∀ i j : Fin k, G.Adj (L₁ i) (L₁ j) ↔ H.Adj (L₂ i) (L₂ j)) :
    Nonempty (G ≃g H) := by
  classical
  let S₁ : Finset (Fin n) := Finset.univ.image L₁
  let S₂ : Finset (Fin n) := Finset.univ.image L₂
  have hc1 : S₁.card = k := by rw [Finset.card_image_of_injective _ h₁, Finset.card_fin]
  have hc2 : S₂.card = k := by rw [Finset.card_image_of_injective _ h₂, Finset.card_fin]
  let e1 : Fin k ≃ {x : Fin n // x ∈ S₁} :=
    Equiv.ofBijective (fun i => ⟨L₁ i, Finset.mem_image_of_mem L₁ (Finset.mem_univ i)⟩)
      ⟨fun i j hij => h₁ (congrArg Subtype.val hij),
       fun ⟨x, hx⟩ => by rcases Finset.mem_image.1 hx with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩
  let e2 : Fin k ≃ {x : Fin n // x ∈ S₂} :=
    Equiv.ofBijective (fun i => ⟨L₂ i, Finset.mem_image_of_mem L₂ (Finset.mem_univ i)⟩)
      ⟨fun i j hij => h₂ (congrArg Subtype.val hij),
       fun ⟨x, hx⟩ => by rcases Finset.mem_image.1 hx with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩
  have hcomp_card : Fintype.card {x : Fin n // x ∉ S₁} = Fintype.card {x : Fin n // x ∉ S₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hc1, hc2]
  let ec : {x : Fin n // x ∉ S₁} ≃ {x : Fin n // x ∉ S₂} := Fintype.equivOfCardEq hcomp_card
  let e : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans
      ((Equiv.sumCongr (e1.symm.trans e2) ec).trans (Equiv.sumCompl (· ∈ S₂)))
  have he_L : ∀ i : Fin k, e (L₁ i) = L₂ i := by
    intro i
    have hmem : L₁ i ∈ S₁ := Finset.mem_image_of_mem L₁ (Finset.mem_univ i)
    have h1eq : e1.symm ⟨L₁ i, hmem⟩ = i := e1.symm_apply_apply i
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
      Equiv.sumCongr_apply, Sum.map_inl, h1eq, Equiv.sumCompl_apply_inl]
    rfl
  have he_mem : ∀ x : Fin n, e x ∈ S₂ ↔ x ∈ S₁ := by
    intro x
    by_cases hx : x ∈ S₁
    · simp only [hx, iff_true]
      rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
      rw [he_L i]
      exact Finset.mem_image_of_mem L₂ (Finset.mem_univ i)
    · simp only [hx, iff_false]
      simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      exact (ec ⟨x, hx⟩).2
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  constructor
  · intro huv
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hH (e u) (e v) huv
    have huS : u ∈ S₁ := (he_mem u).1 (hi ▸ Finset.mem_image_of_mem L₂ (Finset.mem_univ i))
    have hvS : v ∈ S₁ := (he_mem v).1 (hj ▸ Finset.mem_image_of_mem L₂ (Finset.mem_univ j))
    rcases Finset.mem_image.1 huS with ⟨i', _, rfl⟩
    rcases Finset.mem_image.1 hvS with ⟨j', _, rfl⟩
    rw [he_L i', he_L j'] at huv
    exact (hadj i' j').2 huv
  · intro huv
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hG u v huv
    rw [he_L i, he_L j]
    exact (hadj i j).1 huv

private lemma embedGraph_iso_of_perm {n k : ℕ} {L₁ L₂ : Fin k → Fin n}
    (h₁ : Function.Injective L₁) (h₂ : Function.Injective L₂)
    {G₁ G₂ : SimpleGraph (Fin k)} (f : Fin k → Fin k) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin k, G₁.Adj (f i) (f j) ↔ G₂.Adj i j) :
    Nonempty (embedGraph L₁ G₁ ≃g embedGraph L₂ G₂) := by
  have hfbij : Function.Bijective f := hf.bijective_of_finite
  refine iso_of_list_bij (L₁ ∘ f) L₂ (h₁.comp hf) h₂ ?_ ?_ ?_
  · rintro u v ⟨_, i, j, rfl, rfl, _⟩
    obtain ⟨i', rfl⟩ := hfbij.2 i
    obtain ⟨j', rfl⟩ := hfbij.2 j
    exact ⟨⟨i', rfl⟩, ⟨j', rfl⟩⟩
  · rintro u v ⟨_, i, j, rfl, rfl, _⟩
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · intro i j
    simp only [Function.comp_apply, embedGraph_adj_iff h₁, embedGraph_adj_iff h₂]
    exact hadj i j

private lemma embedGraph_ncard {n k : ℕ} {L : Fin k → Fin n} (hL : Function.Injective L)
    (G₀ : SimpleGraph (Fin k)) [DecidableRel G₀.Adj] :
    (embedGraph L G₀).edgeSet.ncard = G₀.edgeFinset.card := by
  classical
  have hset : (embedGraph L G₀).edgeSet = Sym2.map L '' G₀.edgeSet := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_image]
      constructor
      · rintro ⟨_, i, j, rfl, rfl, hij⟩
        exact ⟨s(i, j), hij, rfl⟩
      · rintro ⟨y, hy, hyq⟩
        induction y using Sym2.ind with
        | _ i j =>
          have h1 : s(L i, L j) = s(u, v) := hyq
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (embedGraph_adj_iff hL G₀ i j).2 hy
          · exact (embedGraph_adj_iff hL G₀ j i).2 hy.symm
  rw [hset, Set.ncard_image_of_injective _ (Sym2.map.injective hL),
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma embedGraph_sub {n k : ℕ} {L : Fin k → Fin n} (hL : Function.Injective L)
    {G₁ G₂ : SimpleGraph (Fin k)} (hle : ∀ i j, G₁.Adj i j → G₂.Adj i j) :
    Sub (embedGraph L G₁) (embedGraph L G₂) := by
  refine ⟨⟨id, fun {a b} ⟨hne, i, j, hi, hj, h⟩ => ⟨hne, i, j, hi, hj, hle i j h⟩⟩,
    Function.injective_id⟩

-- Invariants
private noncomputable def sumDegSq {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical exact ∑ v : Fin n, (G.degree v) ^ 2

private def hasTriangle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a b c : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c

private instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Decidable (hasTriangle G) := by
  unfold hasTriangle; infer_instance

private def hasDegGe {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop := by
  classical exact ∃ v : Fin n, d ≤ G.degree v

private def hasAdjDegTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical exact ∃ u v : Fin n, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2

private lemma degree_iso_eq {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) (v : Fin n)
    [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (e v))] :
    G.degree v = H.degree (e v) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
  · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact e.map_rel_iff.2 hw
  · intro w₁ _ w₂ _ h; exact e.injective h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact e.map_rel_iff.1 (by simpa using hw)

private lemma sumDegSq_congr {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    sumDegSq G = sumDegSq H := by
  classical
  unfold sumDegSq
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
  rw [degree_iso_eq e v]
  rfl

private lemma hasTriangle_congr {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    hasTriangle G ↔ hasTriangle H := by
  constructor
  · rintro ⟨a, b, c, h1, h2, h3⟩
    exact ⟨e a, e b, e c, e.map_rel_iff.2 h1, e.map_rel_iff.2 h2, e.map_rel_iff.2 h3⟩
  · rintro ⟨a, b, c, h1, h2, h3⟩
    exact ⟨e.symm a, e.symm b, e.symm c,
      e.symm.map_rel_iff.2 h1, e.symm.map_rel_iff.2 h2, e.symm.map_rel_iff.2 h3⟩

private lemma hasDegGe_congr {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) (d : ℕ) :
    hasDegGe G d ↔ hasDegGe H d := by
  classical
  have hdeg : ∀ v : Fin n, G.degree v = H.degree (e v) := fun v => degree_iso_eq e v
  constructor
  · rintro ⟨v, hv⟩; exact ⟨e v, hdeg v ▸ hv⟩
  · rintro ⟨v, hv⟩; exact ⟨e.symm v, by rw [hdeg, e.apply_symm_apply]; exact hv⟩

private lemma hasAdjDegTwo_congr {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    hasAdjDegTwo G ↔ hasAdjDegTwo H := by
  classical
  have hdeg : ∀ v : Fin n, G.degree v = H.degree (e v) := fun v => degree_iso_eq e v
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩
    exact ⟨e u, e v, e.map_rel_iff.2 huv, hdeg u ▸ hu, hdeg v ▸ hv⟩
  · rintro ⟨u, v, huv, hu, hv⟩
    refine ⟨e.symm u, e.symm v, e.symm.map_rel_iff.2 huv, ?_, ?_⟩
    · rw [hdeg, e.apply_symm_apply]; exact hu
    · rw [hdeg, e.apply_symm_apply]; exact hv

private lemma embedGraph_degree {n k : ℕ} {L : Fin k → Fin n} (hL : Function.Injective L)
    (G₀ : SimpleGraph (Fin k)) [DecidableRel G₀.Adj]
    [∀ v, Fintype ((embedGraph L G₀).neighborSet v)] :
    (∀ i : Fin k, (embedGraph L G₀).degree (L i) = G₀.degree i) ∧
    (∀ v : Fin n, (∀ i : Fin k, L i ≠ v) → (embedGraph L G₀).degree v = 0) := by
  constructor
  · intro i
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun w hw => ?_) ?_ ?_ ?_
    · have hadj : (embedGraph L G₀).Adj (L i) w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
      exact hadj.2.choose_spec.choose
    · intro w hw
      have hadj : (embedGraph L G₀).Adj (L i) w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
      have hw' : L (hadj.2.choose_spec.choose) = w := hadj.2.choose_spec.choose_spec.2.1
      rw [SimpleGraph.mem_neighborFinset, ← embedGraph_adj_iff hL G₀, hw']
      exact hadj
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : (embedGraph L G₀).Adj (L i) w₁ := (SimpleGraph.mem_neighborFinset _ _ _).1 hw₁
      have h2 : (embedGraph L G₀).Adj (L i) w₂ := (SimpleGraph.mem_neighborFinset _ _ _).1 hw₂
      rw [← h1.2.choose_spec.choose_spec.2.1, ← h2.2.choose_spec.choose_spec.2.1, heq]
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      refine ⟨L j, (SimpleGraph.mem_neighborFinset _ _ _).2 ((embedGraph_adj_iff hL G₀ i j).2 hj), ?_⟩
      have h1 : (embedGraph L G₀).Adj (L i) (L j) := (embedGraph_adj_iff hL G₀ i j).2 hj
      exact hL h1.2.choose_spec.choose_spec.2.1
  · intro v hv
    simp only [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rcases hw with ⟨_, i, _, hi, _, _⟩
    exact hv i hi

private lemma embedGraph_invariants {n k : ℕ} {L : Fin k → Fin n} (hL : Function.Injective L)
    (G₀ : SimpleGraph (Fin k)) [DecidableRel G₀.Adj] :
    sumDegSq (embedGraph L G₀) = (∑ i : Fin k, (G₀.degree i) ^ 2) ∧
    (hasTriangle (embedGraph L G₀) ↔ hasTriangle G₀) ∧
    (∀ d : ℕ, 1 ≤ d → (hasDegGe (embedGraph L G₀) d ↔ ∃ i : Fin k, d ≤ G₀.degree i)) ∧
    (hasAdjDegTwo (embedGraph L G₀) ↔ ∃ i j : Fin k, G₀.Adj i j ∧ G₀.degree i = 2 ∧ G₀.degree j = 2) := by
  classical
  obtain ⟨hd_in', hd_out'⟩ := embedGraph_degree hL G₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sumDegSq
    have hsplit : (∑ v : Fin n, ((embedGraph L G₀).degree v) ^ 2) =
        ∑ v ∈ Finset.univ.image L, ((embedGraph L G₀).degree v) ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      have hnot : ∀ i : Fin k, L i ≠ v := fun i hi => hv (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
      rw [hd_out' v hnot]; simp
    rw [hsplit, Finset.sum_image (fun i _ j _ h => hL h)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hd_in' i]
  · constructor
    · rintro ⟨a, b, c, h1, h2, h3⟩
      rcases h1 with ⟨_, i, j, rfl, rfl, hij⟩
      rcases h2 with ⟨_, j', l, hj, rfl, hjl⟩
      rw [hL hj] at hjl
      exact ⟨i, j, l, hij, hjl, (embedGraph_adj_iff hL G₀ i l).1 h3⟩
    · rintro ⟨i, j, l, h1, h2, h3⟩
      exact ⟨L i, L j, L l, (embedGraph_adj_iff hL G₀ i j).2 h1,
        (embedGraph_adj_iff hL G₀ j l).2 h2, (embedGraph_adj_iff hL G₀ i l).2 h3⟩
  · intro d hd1
    constructor
    · rintro ⟨v, hv⟩
      by_cases hmem : ∃ i : Fin k, L i = v
      · rcases hmem with ⟨i, rfl⟩
        exact ⟨i, hd_in' i ▸ hv⟩
      · push Not at hmem
        rw [hd_out' v hmem] at hv
        omega
    · rintro ⟨i, hi⟩
      exact ⟨L i, (hd_in' i).symm ▸ hi⟩
  · constructor
    · rintro ⟨u, v, huv, hu, hv⟩
      rcases huv with ⟨_, i, j, rfl, rfl, hij⟩
      exact ⟨i, j, hij, hd_in' i ▸ hu, hd_in' j ▸ hv⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      exact ⟨L i, L j, (embedGraph_adj_iff hL G₀ i j).2 hij,
        (hd_in' i).symm ▸ hi, (hd_in' j).symm ▸ hj⟩

-- Injection extension helpers
private lemma exists_inj_covering {n k : ℕ} (hkn : k ≤ n) (S : Finset (Fin n)) (hSk : S.card ≤ k) :
    ∃ L : Fin k → Fin n, Function.Injective L ∧ ∀ x ∈ S, ∃ i : Fin k, L i = x := by
  classical
  have hcomp : k - S.card ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hcomp
  have hdisj : Disjoint S P := Finset.disjoint_left.2 fun x hx hP =>
    (Finset.mem_compl.1 (hPsub hP)) hx
  have hcard : (S ∪ P).card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hPcard]; omega
  let e : Fin k ≃ {x : Fin n // x ∈ S ∪ P} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  refine ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h), fun x hx => ?_⟩
  have hmem : x ∈ S ∪ P := Finset.mem_union_left P hx
  exact ⟨e.symm ⟨x, hmem⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hmem⟩)⟩

private lemma exists_inj_extending {n m k : ℕ} (hmk : m + 2 ≤ k) (hkn : k ≤ n)
    (L₀ : Fin m → Fin n) (hL₀ : Function.Injective L₀) (u v : Fin n) :
    ∃ L : Fin k → Fin n, Function.Injective L ∧
      (∀ i : Fin m, L ⟨i.val, by omega⟩ = L₀ i) ∧
      (∃ i : Fin k, L i = u) ∧ (∃ j : Fin k, L j = v) := by
  classical
  let A : Finset (Fin n) := Finset.univ.image L₀
  have hA : A.card = m := by rw [Finset.card_image_of_injective _ hL₀, Finset.card_fin]
  let R : Finset (Fin n) := ({u, v} : Finset (Fin n)) \ A
  have hR_le : R.card ≤ 2 :=
    (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_le_two)
  have hAR_disj : Disjoint A R := Finset.disjoint_sdiff
  have hAR_card : (A ∪ R).card = m + R.card := by
    rw [Finset.card_union_of_disjoint hAR_disj, hA]
  have hcomp : k - m - R.card ≤ (A ∪ R)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hAR_card]; omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hcomp
  have hRP_disj : Disjoint R P := Finset.disjoint_left.2 fun x hx hP =>
    (Finset.mem_compl.1 (hPsub hP)) (Finset.mem_union_right A hx)
  have hAP_disj : Disjoint A P := Finset.disjoint_left.2 fun x hx hP =>
    (Finset.mem_compl.1 (hPsub hP)) (Finset.mem_union_left R hx)
  let E : Finset (Fin n) := R ∪ P
  have hAE_disj : Disjoint A E := Finset.disjoint_union_right.2 ⟨hAR_disj, hAP_disj⟩
  have hE_card : E.card = k - m := by
    rw [Finset.card_union_of_disjoint hRP_disj, hPcard]; omega
  let eE : Fin (k - m) ≃ {x : Fin n // x ∈ E} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE_card])).symm
  let L : Fin k → Fin n := fun i =>
    if h : i.val < m then L₀ ⟨i.val, h⟩ else (eE ⟨i.val - m, by omega⟩).1
  have hL_inj : Function.Injective L := by
    intro i j hij
    dsimp only [L] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (by simpa using congrArg Fin.val (hL₀ hij))
    · exfalso
      have h1 : L₀ ⟨i.val, hi⟩ ∈ A := Finset.mem_image_of_mem L₀ (Finset.mem_univ _)
      have h2 : (eE ⟨j.val - m, by omega⟩).1 ∈ E := (eE _).2
      rw [hij] at h1
      exact Finset.disjoint_left.1 hAE_disj h1 h2
    · exfalso
      have h1 : L₀ ⟨j.val, hj⟩ ∈ A := Finset.mem_image_of_mem L₀ (Finset.mem_univ _)
      have h2 : (eE ⟨i.val - m, by omega⟩).1 ∈ E := (eE _).2
      rw [← hij] at h1
      exact Finset.disjoint_left.1 hAE_disj h1 h2
    · have hsub := congrArg Fin.val (eE.injective (Subtype.ext hij))
      dsimp at hsub
      exact Fin.ext (by omega)
  have hL_ext : ∀ i : Fin m, L ⟨i.val, by omega⟩ = L₀ i := by
    intro i; dsimp only [L]; rw [dif_pos i.isLt]
  have hhit : ∀ x ∈ ({u, v} : Finset (Fin n)), ∃ i : Fin k, L i = x := by
    intro x hx
    by_cases hxA : x ∈ A
    · rcases Finset.mem_image.1 hxA with ⟨i, _, rfl⟩
      exact ⟨⟨i.val, by omega⟩, hL_ext i⟩
    · have hxE : x ∈ E := Finset.mem_union_left P (Finset.mem_sdiff.2 ⟨hx, hxA⟩)
      set j := eE.symm ⟨x, hxE⟩
      refine ⟨⟨m + j.val, by omega⟩, ?_⟩
      dsimp only [L]
      rw [dif_neg (by omega)]
      have hidx : (⟨m + j.val - m, by omega⟩ : Fin (k - m)) = j := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact congrArg Subtype.val (eE.apply_symm_apply ⟨x, hxE⟩)
  exact ⟨L, hL_inj, hL_ext, hhit u (by simp), hhit v (by simp)⟩

private def singleEdge {n : ℕ} (u v : Fin n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  symm := ⟨by rintro _ _ ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exact ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩; exact ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma sub_to_add_edge {n : ℕ} {B K : SimpleGraph (Fin n)}
    (hcard : K.edgeSet.ncard = B.edgeSet.ncard + 1) (hsub : Sub B K) :
    ∃ u v : Fin n, u ≠ v ∧ ¬ B.Adj u v ∧ Nonempty (K ≃g (B ⊔ singleEdge u v)) := by
  classical
  obtain ⟨f, hinj⟩ := hsub
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f hinj.bijective_of_finite
  let K' : SimpleGraph (Fin n) := SimpleGraph.comap e K
  have hiso : K' ≃g K := { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
  have hBK' : B.edgeFinset ⊆ K'.edgeFinset := by
    intro x hx
    rw [SimpleGraph.mem_edgeFinset] at hx ⊢
    induction x using Sym2.ind with
    | _ a b => exact f.map_rel' hx
  have hcK' : K'.edgeFinset.card = B.edgeFinset.card + 1 := by
    have h1 : K'.edgeSet.ncard = K.edgeSet.ncard := Set.ncard_congr' hiso.mapEdgeSet
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
    simpa only [SimpleGraph.coe_edgeFinset, h1] using hcard
  have hdiff_card : (K'.edgeFinset \ B.edgeFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hBK', hcK']; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hdiff_card
  induction x using Sym2.ind with
  | _ u v =>
    have hmem : s(u, v) ∈ K'.edgeFinset \ B.edgeFinset := by rw [hx]; simp
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at hmem
    have huv : u ≠ v := K'.ne_of_adj hmem.1
    refine ⟨u, v, huv, hmem.2, ?_⟩
    have hK'_eq : K' = B ⊔ singleEdge u v := by
      ext a b
      simp only [SimpleGraph.sup_adj, singleEdge]
      constructor
      · intro hab
        by_cases hB : B.Adj a b
        · exact Or.inl hB
        · right
          have hmem' : s(a, b) ∈ K'.edgeFinset \ B.edgeFinset := by
            rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
            exact ⟨hab, hB⟩
          rw [hx, Finset.mem_singleton, Sym2.eq_iff] at hmem'
          exact ⟨K'.ne_of_adj hab, hmem'⟩
      · rintro (hB | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact f.map_rel' hB
        · exact hmem.1
        · exact hmem.1.symm
    exact ⟨hiso.symm.trans (by rw [hK'_eq])⟩

private lemma ext_bound_of_finite_types {n m : ℕ} {B : SimpleGraph (Fin n)}
    (R : Fin m → SimpleGraph (Fin n))
    (hcover : ∀ K : SimpleGraph (Fin n),
      K.edgeSet.ncard = B.edgeSet.ncard + 1 → Sub B K →
      ∃ t : Fin m, Nonempty (K ≃g R t)) :
    ¬ (∃ family : Fin (m + 1) → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = B.edgeSet.ncard + 1 ∧ Sub B (family index)) := by
  rintro ⟨family, hpair, hfam⟩
  have hex : ∀ i : Fin (m + 1), ∃ t : Fin m, Nonempty (family i ≃g R t) :=
    fun i => hcover (family i) (hfam i).1 (hfam i).2
  choose cls hcls using hex
  have hlt : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt cls hlt
  obtain ⟨ei⟩ := hcls i
  obtain ⟨ej⟩ := hcls j
  have hcomb : Nonempty (family i ≃g family j) := ⟨ei.trans ((heq ▸ ej).symm)⟩
  have hsub : Sub (family i) (family j) :=
    (sub_iff_iso_of_ncard_eq ((hfam i).1.trans (hfam j).1.symm)).2 hcomb
  exact hpair hij hsub

private lemma extensions_iso_iff {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) (size : ℕ) :
    (∃ family : Fin size → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = G.edgeSet.ncard + 1 ∧ Sub G (family index)) ↔
    (∃ family : Fin size → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = H.edgeSet.ncard + 1 ∧ Sub H (family index)) := by
  have hcard : G.edgeSet.ncard = H.edgeSet.ncard := Set.ncard_congr' e.mapEdgeSet
  constructor
  · rintro ⟨fam, hp, hf⟩
    refine ⟨fam, hp, fun i => ⟨by rw [← hcard]; exact (hf i).1,
      (subIso e (.refl : fam i ≃g fam i)).1 (hf i).2⟩⟩
  · rintro ⟨fam, hp, hf⟩
    refine ⟨fam, hp, fun i => ⟨by rw [hcard]; exact (hf i).1,
      (subIso e (.refl : fam i ≃g fam i)).2 (hf i).2⟩⟩

-- Canonical edge lists on Fin 5 and Fin 6
private def es1_5 : List (Fin 5 × Fin 5) := [(0, 1)]
private def esP3_5 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2)]
private def es2K2_5 : List (Fin 5 × Fin 5) := [(0, 1), (2, 3)]
private def esK3_5 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (0, 2)]
private def esK13_5 : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3)]
private def esP4_5 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 3)]
private def esP3K2_5 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (3, 4)]

private def esK14_5 : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4)]
private def esPaw_5 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (0, 2), (0, 3)]
private def esC4_5 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 3), (0, 3)]
private def esT4_5 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 3), (1, 4)]
private def esP5_5 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 3), (3, 4)]
private def esK3K2_5 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (0, 2), (3, 4)]

private def es1_6 : List (Fin 6 × Fin 6) := [(0, 1)]
private def esP3_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2)]
private def es2K2_6 : List (Fin 6 × Fin 6) := [(0, 1), (2, 3)]
private def esK3_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (0, 2)]
private def esK13_6 : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (0, 3)]
private def esP4_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3)]
private def esP3K2_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (3, 4)]
private def es3K2_6 : List (Fin 6 × Fin 6) := [(0, 1), (2, 3), (4, 5)]

private def esPaw_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (0, 2), (0, 3)]
private def esC4_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (0, 3)]
private def esT4_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (1, 4)]
private def esP5_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (3, 4)]
private def esK3K2_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (0, 2), (3, 4)]
private def esP4K2_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (4, 5)]
private def esK13K2_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (3, 4), (1, 5)]
private def esP3K2_e05_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (3, 4), (0, 5)]
private def esP3P3_6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (3, 4), (3, 5)]

-- Computable isomorphism check on Fin k
private def isGraphIsoMap {k : ℕ} (es₁ es₂ : List (Fin k × Fin k)) (f : Fin k → Fin k) : Bool :=
  (List.finRange k).all (fun i => (List.finRange k).all (fun j =>
    (f i != f j || i == j) && (hasEdge es₁ (f i) (f j) == hasEdge es₂ i j)))

private lemma iso_of_isGraphIsoMap {n k : ℕ} {L₁ L₂ : Fin k → Fin n}
    (h₁ : Function.Injective L₁) (h₂ : Function.Injective L₂)
    (es₁ es₂ : List (Fin k × Fin k)) (f : Fin k → Fin k)
    (hok : isGraphIsoMap es₁ es₂ f = true) :
    Nonempty (embedGraph L₁ (finGraph es₁) ≃g embedGraph L₂ (finGraph es₂)) := by
  have hall : ∀ i j : Fin k, (f i ≠ f j ∨ i = j) ∧ hasEdge es₁ (f i) (f j) = hasEdge es₂ i j := by
    intro i j
    have h1 := List.all_eq_true.1 hok i (List.mem_finRange i)
    have h2 := List.all_eq_true.1 h1 j (List.mem_finRange j)
    simpa [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] using h2
  refine embedGraph_iso_of_perm h₁ h₂ f ?_ ?_
  · intro i j hij
    rcases (hall i j).1 with hne | heq
    · exact absurd hij hne
    · exact heq
  · intro i j
    change hasEdge es₁ (f i) (f j) = true ↔ hasEdge es₂ i j = true
    rw [(hall i j).2]

-- Computable vertex ordering helper from a prefix of Fin k
private def completeOrder {k : ℕ} (pref : List (Fin k)) : Fin k → Fin k :=
  let rest := (List.finRange k).filter (fun v => !(pref.contains v))
  let full := pref ++ rest
  fun i => full.getD i.val i

private def adjListOf {k : ℕ} (es : List (Fin k × Fin k)) (v : Fin k) : List (Fin k) :=
  (List.finRange k).filter (fun w => hasEdge es v w)

private def order1 {k : ℕ} (e : Fin k × Fin k) : Fin k → Fin k :=
  completeOrder [e.1, e.2]

private def classify2 {k : ℕ} (es : List (Fin k × Fin k)) : Fin 2 × (Fin k → Fin k) :=
  let d2 := (List.finRange k).filter (fun v => (adjListOf es v).length == 2)
  match d2 with
  | v :: _ =>
    let nbrs := adjListOf es v
    (0, completeOrder [nbrs.getD 0 v, v, nbrs.getD 1 v])
  | [] =>
    match es with
    | [p, q] => (1, completeOrder [p.1, p.2, q.1, q.2])
    | _ => (1, id)

private def classify3 {k : ℕ} (es : List (Fin k × Fin k)) : Fin 5 × (Fin k → Fin k) :=
  let d3 := (List.finRange k).filter (fun v => (adjListOf es v).length == 3)
  let d2 := (List.finRange k).filter (fun v => (adjListOf es v).length == 2)
  let d1 := (List.finRange k).filter (fun v => (adjListOf es v).length == 1)
  match d3 with
  | v :: _ => (1, completeOrder (v :: adjListOf es v))
  | [] =>
    if d2.length == 3 then (0, completeOrder d2)
    else if d2.length == 2 then
      match d2 with
      | u :: v :: _ =>
        let a := ((adjListOf es u).filter (fun w => w != v)).getD 0 u
        let b := ((adjListOf es v).filter (fun w => w != u)).getD 0 v
        (2, completeOrder [a, u, v, b])
      | _ => (2, id)
    else if d2.length == 1 then
      match d2 with
      | v :: _ =>
        let nbrs := adjListOf es v
        let a := nbrs.getD 0 v
        let b := nbrs.getD 1 v
        let others := d1.filter (fun w => w != a && w != b)
        (3, completeOrder ([a, v, b] ++ others))
      | _ => (3, id)
    else
      match es with
      | [p, q, r] => (4, completeOrder [p.1, p.2, q.1, q.2, r.1, r.2])
      | _ => (4, id)

private def rep2_5 : Fin 2 → List (Fin 5 × Fin 5)
  | 0 => esP3_5
  | 1 => es2K2_5

private def rep2_6 : Fin 2 → List (Fin 6 × Fin 6)
  | 0 => esP3_6
  | 1 => es2K2_6

private def rep3_5 : Fin 5 → List (Fin 5 × Fin 5)
  | 0 => esK3_5
  | 1 => esK13_5
  | 2 => esP4_5
  | 3 => esP3K2_5
  | 4 => esP3K2_5

private def rep3_6 : Fin 5 → List (Fin 6 × Fin 6)
  | 0 => esK3_6
  | 1 => esK13_6
  | 2 => esP4_6
  | 3 => esP3K2_6
  | 4 => es3K2_6

-- All-pairs / all-triples kernel-checked classifiers on Fin 5 and Fin 6
private def allPairs (k : ℕ) : List (Fin k × Fin k) :=
  ((List.finRange k).flatMap fun i =>
    ((List.finRange k).filter (fun j => i < j)).map fun j => (i, j))

private lemma mem_allPairs {k : ℕ} {i j : Fin k} (hlt : i < j) : (i, j) ∈ allPairs k := by
  simp only [allPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨i, j, hlt, rfl, rfl⟩

private lemma check_cls1_5 : (allPairs 5).all (fun e => isGraphIsoMap [e] es1_5 (order1 e)) = true := by
  decide +kernel

private lemma check_cls1_6 : (allPairs 6).all (fun e => isGraphIsoMap [e] es1_6 (order1 e)) = true := by
  decide +kernel

private lemma check_cls2_5 :
    (allPairs 5).all (fun e₁ => (allPairs 5).all (fun e₂ =>
      if e₁ == e₂ then true else
        let res := classify2 [e₁, e₂]
        isGraphIsoMap [e₁, e₂] (rep2_5 res.1) res.2)) = true := by
  decide +kernel

private lemma check_cls2_6 :
    (allPairs 6).all (fun e₁ => (allPairs 6).all (fun e₂ =>
      if e₁ == e₂ then true else
        let res := classify2 [e₁, e₂]
        isGraphIsoMap [e₁, e₂] (rep2_6 res.1) res.2)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_cls3_5 :
    (allPairs 5).all (fun e₁ => (allPairs 5).all (fun e₂ => (allPairs 5).all (fun e₃ =>
      if e₁ == e₂ || e₁ == e₃ || e₂ == e₃ then true else
        let res := classify3 [e₁, e₂, e₃]
        (res.1.val < 4) && isGraphIsoMap [e₁, e₂, e₃] (rep3_5 res.1) res.2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private lemma check_cls3_6 :
    (allPairs 6).all (fun e₁ => (allPairs 6).all (fun e₂ => (allPairs 6).all (fun e₃ =>
      if e₁ == e₂ || e₁ == e₃ || e₂ == e₃ then true else
        let res := classify3 [e₁, e₂, e₃]
        isGraphIsoMap [e₁, e₂, e₃] (rep3_6 res.1) res.2))) = true := by
  decide +kernel

-- Helper: lift a graph G on Fin n with c <= 3 edges to finGraph of c ordered pairs on Fin k
private lemma graph_eq_embed_finGraph {n k : ℕ} (hkn : k ≤ n) (G : SimpleGraph (Fin n))
    (hc : 2 * G.edgeSet.ncard ≤ k) :
    ∃ (L : Fin k → Fin n) (es : List (Fin k × Fin k)),
      Function.Injective L ∧ es.length = G.edgeSet.ncard ∧
      (∀ p ∈ es, p.1 < p.2) ∧ es.Nodup ∧ G = embedGraph L (finGraph es) := by
  classical
  let S : Finset (Fin n) := G.edgeFinset.biUnion (fun e => e.toFinset)
  have hScard : S.card ≤ 2 * G.edgeFinset.card := by
    calc
      S.card ≤ ∑ e ∈ G.edgeFinset, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ G.edgeFinset, 2 := Finset.sum_le_sum fun e _ => by
            induction e using Sym2.ind with
            | _ a b =>
              rw [Sym2.toFinset_mk_eq]
              exact Finset.card_le_two
      _ = 2 * G.edgeFinset.card := by simp [mul_comm]
  have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  obtain ⟨L, hL_inj, hL_cov⟩ := exists_inj_covering hkn S (by omega)
  let G₀ : SimpleGraph (Fin k) := SimpleGraph.comap L G
  have hG_eq : G = embedGraph L G₀ := by
    ext u v
    constructor
    · intro huv
      have hemem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 huv
      have huS : u ∈ S := Finset.mem_biUnion.2 ⟨s(u, v), hemem, by simp⟩
      have hvS : v ∈ S := Finset.mem_biUnion.2 ⟨s(u, v), hemem, by simp⟩
      obtain ⟨i, rfl⟩ := hL_cov u huS
      obtain ⟨j, rfl⟩ := hL_cov v hvS
      exact ⟨G.ne_of_adj huv, i, j, rfl, rfl, huv⟩
    · rintro ⟨_, i, j, rfl, rfl, h⟩
      exact h
  let edgePairs : Finset (Fin k × Fin k) :=
    Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ G₀.Adj p.1 p.2)
  let es : List (Fin k × Fin k) := edgePairs.toList
  have hG₀_eq : G₀ = finGraph es := by
    ext i j
    change G₀.Adj i j ↔ hasEdge es i j = true
    simp only [hasEdge, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
      beq_iff_eq, es, Finset.mem_toList, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hij
      have hne : i ≠ j := G₀.ne_of_adj hij
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(i, j), ⟨hlt, hij⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(j, i), ⟨hgt, hij.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨_, p, ⟨_, hp⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hp
      · exact hp.symm
  have hcard_es : edgePairs.card = G₀.edgeFinset.card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact SimpleGraph.mem_edgeFinset.2 hp.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; have := hp₁.2.1; have := hp₂.2.1; rw [h1, h2] at *; exact lt_asymm ‹_› ‹_›
    · intro x hx
      rw [SimpleGraph.mem_edgeFinset] at hx
      induction x using Sym2.ind with
      | _ i j =>
        have hne : i ≠ j := G₀.ne_of_adj hx
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hx⟩, rfl⟩
        · exact ⟨(j, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, hx.symm⟩, Sym2.eq_swap⟩
  have hnc0 : G.edgeSet.ncard = G₀.edgeFinset.card := by
    conv_lhs => rw [hG_eq]
    exact embedGraph_ncard hL_inj G₀
  refine ⟨L, es, hL_inj, ?_, ?_, Finset.nodup_toList _, ?_⟩
  · rw [Finset.length_toList, hcard_es, hnc0]
  · intro p hp; rw [Finset.mem_toList, Finset.mem_filter] at hp; exact hp.2.1
  · rwa [← hG₀_eq]

-- Extension witness tables for g2K2, gK3, gP3K2 (n=5), gP4 (n>=6)
private def extWitness_2K2_5 (i j : Fin 5) : Fin 2 × (Fin 5 → Fin 5) :=
  let (t, l) : Fin 2 × List (Fin 5) := match i.val, j.val with
    | 0, 2 => (0, [1, 0, 2, 3, 4])
    | 0, 3 => (0, [1, 0, 3, 2, 4])
    | 0, 4 => (1, [1, 0, 4, 2, 3])
    | 1, 2 => (0, [0, 1, 2, 3, 4])
    | 1, 3 => (0, [0, 1, 3, 2, 4])
    | 1, 4 => (1, [0, 1, 4, 2, 3])
    | 2, 4 => (1, [3, 2, 4, 0, 1])
    | 3, 4 => (1, [2, 3, 4, 0, 1])
    | _, _ => (0, [0, 1, 2, 3, 4])
  (t, fun x => l.getD x.val x)

private def extWitness_2K2_6 (i j : Fin 6) : Fin 3 × (Fin 6 → Fin 6) :=
  let (t, l) : Fin 3 × List (Fin 6) := match i.val, j.val with
    | 0, 2 => (0, [1, 0, 2, 3, 4, 5])
    | 0, 3 => (0, [1, 0, 3, 2, 4, 5])
    | 0, 4 => (1, [1, 0, 4, 2, 3, 5])
    | 0, 5 => (1, [1, 0, 5, 2, 3, 4])
    | 1, 2 => (0, [0, 1, 2, 3, 4, 5])
    | 1, 3 => (0, [0, 1, 3, 2, 4, 5])
    | 1, 4 => (1, [0, 1, 4, 2, 3, 5])
    | 1, 5 => (1, [0, 1, 5, 2, 3, 4])
    | 2, 4 => (1, [3, 2, 4, 0, 1, 5])
    | 2, 5 => (1, [3, 2, 5, 0, 1, 4])
    | 3, 4 => (1, [2, 3, 4, 0, 1, 5])
    | 3, 5 => (1, [2, 3, 5, 0, 1, 4])
    | 4, 5 => (2, [0, 1, 2, 3, 4, 5])
    | _, _ => (0, [0, 1, 2, 3, 4, 5])
  (t, fun x => l.getD x.val x)

private def extWitness_K3_5 (i j : Fin 5) : Fin 2 × (Fin 5 → Fin 5) :=
  let (t, l) : Fin 2 × List (Fin 5) := match i.val, j.val with
    | 0, 3 => (0, [0, 1, 2, 3, 4])
    | 0, 4 => (0, [0, 1, 2, 4, 3])
    | 1, 3 => (0, [1, 0, 2, 3, 4])
    | 1, 4 => (0, [1, 0, 2, 4, 3])
    | 2, 3 => (0, [2, 0, 1, 3, 4])
    | 2, 4 => (0, [2, 0, 1, 4, 3])
    | 3, 4 => (1, [0, 1, 2, 3, 4])
    | _, _ => (0, [0, 1, 2, 3, 4])
  (t, fun x => l.getD x.val x)

private def extWitness_P3K2_5 (i j : Fin 5) : Fin 3 × (Fin 5 → Fin 5) :=
  let (t, l) : Fin 3 × List (Fin 5) := match i.val, j.val with
    | 0, 2 => (0, [0, 1, 2, 3, 4])
    | 0, 3 => (2, [2, 1, 0, 3, 4])
    | 0, 4 => (2, [2, 1, 0, 4, 3])
    | 1, 3 => (1, [0, 1, 3, 4, 2])
    | 1, 4 => (1, [0, 1, 4, 3, 2])
    | 2, 3 => (2, [0, 1, 2, 3, 4])
    | 2, 4 => (2, [0, 1, 2, 4, 3])
    | _, _ => (0, [0, 1, 2, 3, 4])
  (t, fun x => l.getD x.val x)

private def extWitness_P4_6 (i j : Fin 6) : Fin 5 × (Fin 6 → Fin 6) :=
  let (t, l) : Fin 5 × List (Fin 6) := match i.val, j.val with
    | 0, 2 => (1, [2, 0, 1, 3, 4, 5])
    | 0, 3 => (0, [0, 1, 2, 3, 4, 5])
    | 0, 4 => (3, [4, 0, 1, 2, 3, 5])
    | 0, 5 => (3, [5, 0, 1, 2, 3, 4])
    | 1, 3 => (1, [1, 2, 3, 0, 4, 5])
    | 1, 4 => (2, [0, 1, 2, 3, 4, 5])
    | 1, 5 => (2, [0, 1, 2, 3, 5, 4])
    | 2, 4 => (2, [3, 2, 1, 0, 4, 5])
    | 2, 5 => (2, [3, 2, 1, 0, 5, 4])
    | 3, 4 => (3, [0, 1, 2, 3, 4, 5])
    | 3, 5 => (3, [0, 1, 2, 3, 5, 4])
    | 4, 5 => (4, [0, 1, 2, 3, 4, 5])
    | _, _ => (0, [0, 1, 2, 3, 4, 5])
  (t, fun x => l.getD x.val x)

private def extReps_2K2_5 : Fin 2 → List (Fin 5 × Fin 5)
  | 0 => esP4_5
  | 1 => esP3K2_5

private def extReps_2K2_6 : Fin 3 → List (Fin 6 × Fin 6)
  | 0 => esP4_6
  | 1 => esP3K2_6
  | 2 => es3K2_6

private def extReps_K3_5 : Fin 2 → List (Fin 5 × Fin 5)
  | 0 => esPaw_5
  | 1 => esK3K2_5

private def extReps_P3K2_5 : Fin 3 → List (Fin 5 × Fin 5)
  | 0 => esK3K2_5
  | 1 => esT4_5
  | 2 => esP5_5

private def extReps_P4_6 : Fin 5 → List (Fin 6 × Fin 6)
  | 0 => esC4_6
  | 1 => esPaw_6
  | 2 => esT4_6
  | 3 => esP5_6
  | 4 => esP4K2_6

private lemma check_ext_2K2_5 :
    (allPairs 5).all (fun p => if hasEdge es2K2_5 p.1 p.2 then true else
      let res := extWitness_2K2_5 p.1 p.2
      isGraphIsoMap (p :: es2K2_5) (extReps_2K2_5 res.1) res.2) = true := by
  decide +kernel

private lemma check_ext_2K2_6 :
    (allPairs 6).all (fun p => if hasEdge es2K2_6 p.1 p.2 then true else
      let res := extWitness_2K2_6 p.1 p.2
      isGraphIsoMap (p :: es2K2_6) (extReps_2K2_6 res.1) res.2) = true := by
  decide +kernel

private lemma check_ext_K3_5 :
    (allPairs 5).all (fun p => if hasEdge esK3_5 p.1 p.2 then true else
      let res := extWitness_K3_5 p.1 p.2
      isGraphIsoMap (p :: esK3_5) (extReps_K3_5 res.1) res.2) = true := by
  decide +kernel

private lemma check_ext_P3K2_5 :
    (allPairs 5).all (fun p => if hasEdge esP3K2_5 p.1 p.2 then true else
      let res := extWitness_P3K2_5 p.1 p.2
      isGraphIsoMap (p :: esP3K2_5) (extReps_P3K2_5 res.1) res.2) = true := by
  decide +kernel

private lemma check_ext_P4_6 :
    (allPairs 6).all (fun p => if hasEdge esP4_6 p.1 p.2 then true else
      let res := extWitness_P4_6 p.1 p.2
      isGraphIsoMap (p :: esP4_6) (extReps_P4_6 res.1) res.2) = true := by
  decide +kernel

-- Helper to connect B ⊔ singleEdge u v to embedGraph L (finGraph ((i, j) :: esB))
private lemma sup_singleEdge_eq_embed {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (esB : List (Fin k × Fin k)) (hB_supp : ∀ p ∈ esB, p.1.val < m ∧ p.2.val < m)
    (L : Fin k → Fin n) (hL_inj : Function.Injective L)
    (hL_ext : ∀ i : Fin m, L ⟨i.val, by omega⟩ = Fin.castLE (by omega) i)
    {u v : Fin n} (i j : Fin k) (hi : L i = u) (hj : L j = v) :
    embedGraph (Fin.castLE hkn) (finGraph esB) ⊔ singleEdge u v =
      embedGraph L (finGraph ((i, j) :: esB)) := by
  have hL_eq : ∀ a : Fin k, a.val < m → L a = Fin.castLE hkn a := by
    intro a ha
    have h1 := hL_ext ⟨a.val, ha⟩
    simpa [Fin.castLE] using h1
  ext a b
  simp only [SimpleGraph.sup_adj, singleEdge, embedGraph, finGraph, hasEdge, Bool.and_eq_true,
    bne_iff_ne, List.any_cons, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨hne, x, y, rfl, rfl, _, p, hp, hxy⟩ | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · have hps := hB_supp p hp
      have hxm : x.val < m := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hym : y.val < m := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      refine ⟨hne, x, y, hL_eq x hxm, hL_eq y hym, ?_, Or.inr ⟨p, hp, hxy⟩⟩
      intro heq; subst heq; exact hne rfl
    · refine ⟨hne, i, j, hi, hj, ?_, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      intro heq; subst heq; exact hne (hi.symm.trans hj)
    · refine ⟨hne, j, i, hj, hi, ?_, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
      intro heq; subst heq; exact hne (hj.symm.trans hi)
  · rintro ⟨hne, x, y, rfl, rfl, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨p, hp, hxy⟩⟩
    · right; exact ⟨hne, Or.inl ⟨hi, hj⟩⟩
    · right; exact ⟨hne, Or.inr ⟨hj, hi⟩⟩
    · left
      have hps := hB_supp p hp
      have hxm : x.val < m := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hym : y.val < m := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      refine ⟨hne, x, y, (hL_eq x hxm).symm, (hL_eq y hym).symm, ?_, p, hp, hxy⟩
      intro heq; subst heq; exact hne rfl

-- Helper: distinct invariants imply ¬ Sub when edge counts are equal
private lemma not_sub_of_sumDegSq_ne {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = H.edgeSet.ncard) (h : sumDegSq G ≠ sumDegSq H) : ¬ Sub G H := by
  intro hs
  obtain ⟨e⟩ := (sub_iff_iso_of_ncard_eq hc).1 hs
  exact h (sumDegSq_congr e)

private lemma not_sub_of_triangle_ne {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = H.edgeSet.ncard) (hG : hasTriangle G) (hH : ¬ hasTriangle H) :
    ¬ Sub G H := by
  intro hs
  obtain ⟨e⟩ := (sub_iff_iso_of_ncard_eq hc).1 hs
  exact hH ((hasTriangle_congr e).1 hG)

private lemma not_sub_of_degGe_ne {n : ℕ} {G H : SimpleGraph (Fin n)} {d : ℕ}
    (hc : G.edgeSet.ncard = H.edgeSet.ncard) (hG : hasDegGe G d) (hH : ¬ hasDegGe H d) :
    ¬ Sub G H := by
  intro hs
  obtain ⟨e⟩ := (sub_iff_iso_of_ncard_eq hc).1 hs
  exact hH ((hasDegGe_congr e d).1 hG)

private lemma not_sub_of_adjDegTwo_ne {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = H.edgeSet.ncard) (hG : hasAdjDegTwo G) (hH : ¬ hasAdjDegTwo H) :
    ¬ Sub G H := by
  intro hs
  obtain ⟨e⟩ := (sub_iff_iso_of_ncard_eq hc).1 hs
  exact hH ((hasAdjDegTwo_congr e).1 hG)

-- Canonical embeddings into Fin n (n >= 5 or n >= 6)
private def E5 {n : ℕ} (hn : 5 ≤ n) (es : List (Fin 5 × Fin 5)) : SimpleGraph (Fin n) :=
  embedGraph (Fin.castLE hn) (finGraph es)

private def E6 {n : ℕ} (hn : 6 ≤ n) (es : List (Fin 6 × Fin 6)) : SimpleGraph (Fin n) :=
  embedGraph (Fin.castLE hn) (finGraph es)

private lemma castLE_inj {k n : ℕ} (h : k ≤ n) : Function.Injective (Fin.castLE h) :=
  Fin.castLE_injective h

-- Existence of extension families
private lemma ext_exist_P3_4 {n : ℕ} (hn : 5 ≤ n) :
    ∃ family : Fin 4 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = (E5 hn esP3_5).edgeSet.ncard + 1 ∧
        Sub (E5 hn esP3_5) (family index) := by
  let fam : Fin 4 → List (Fin 5 × Fin 5)
    | 0 => esK3_5
    | 1 => [(0, 1), (1, 2), (1, 3)]
    | 2 => esP4_5
    | 3 => esP3K2_5
  refine ⟨fun i => E5 hn (fam i), ?_, ?_⟩
  · have hcards : ∀ i : Fin 4, (E5 hn (fam i)).edgeSet.ncard = 3 := by
      intro i
      rw [E5, embedGraph_ncard (castLE_inj hn)]
      fin_cases i <;> decide +kernel
    intro i j hij
    have hc : (E5 hn (fam i)).edgeSet.ncard = (E5 hn (fam j)).edgeSet.ncard := by
      rw [hcards i, hcards j]
    have hinv_i := embedGraph_invariants (castLE_inj hn) (finGraph (fam i))
    have hinv_j := embedGraph_invariants (castLE_inj hn) (finGraph (fam j))
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    all_goals
      dsimp only [E5] at hc ⊢
      first
      | exact not_sub_of_sumDegSq_ne hc (by rw [hinv_i.1, hinv_j.1]; decide +kernel)
      | exact not_sub_of_triangle_ne hc (hinv_i.2.1.2 (by decide +kernel))
          (fun h => absurd (hinv_j.2.1.1 h) (by decide +kernel))
      | exact fun hs =>
          let ⟨e⟩ := (sub_iff_iso_of_ncard_eq hc).1 hs
          absurd (hinv_i.2.1.1 ((hasTriangle_congr e.symm).1 (hinv_j.2.1.2 (by decide +kernel))))
            (by decide +kernel)
  · intro i
    dsimp only [E5]
    constructor
    · rw [embedGraph_ncard (castLE_inj hn), embedGraph_ncard (castLE_inj hn)]
      fin_cases i <;> decide +kernel
    · refine embedGraph_sub (castLE_inj hn) ?_
      fin_cases i <;> decide +kernel

private lemma ext_exist_K13_3 {n : ℕ} (hn : 5 ≤ n) :
    ∃ family : Fin 3 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = (E5 hn esK13_5).edgeSet.ncard + 1 ∧
        Sub (E5 hn esK13_5) (family index) := by
  let fam : Fin 3 → List (Fin 5 × Fin 5)
    | 0 => esK14_5
    | 1 => [(0, 1), (0, 2), (0, 3), (1, 2)]
    | 2 => [(0, 1), (0, 2), (0, 3), (3, 4)]
  refine ⟨fun i => E5 hn (fam i), ?_, ?_⟩
  · have hcards : ∀ i : Fin 3, (E5 hn (fam i)).edgeSet.ncard = 4 := by
      intro i; rw [E5, embedGraph_ncard (castLE_inj hn)]; fin_cases i <;> decide +kernel
    intro i j hij
    have hc : (E5 hn (fam i)).edgeSet.ncard = (E5 hn (fam j)).edgeSet.ncard := by
      rw [hcards i, hcards j]
    have hinv_i := embedGraph_invariants (castLE_inj hn) (finGraph (fam i))
    have hinv_j := embedGraph_invariants (castLE_inj hn) (finGraph (fam j))
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    all_goals
      dsimp only [E5] at hc ⊢
      exact not_sub_of_sumDegSq_ne hc (by rw [hinv_i.1, hinv_j.1]; decide +kernel)
  · intro i
    dsimp only [E5]
    constructor
    · rw [embedGraph_ncard (castLE_inj hn), embedGraph_ncard (castLE_inj hn)]
      fin_cases i <;> decide +kernel
    · refine embedGraph_sub (castLE_inj hn) ?_
      fin_cases i <;> decide +kernel

private lemma ext_exist_P4_4 {n : ℕ} (hn : 5 ≤ n) :
    ∃ family : Fin 4 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = (E5 hn esP4_5).edgeSet.ncard + 1 ∧
        Sub (E5 hn esP4_5) (family index) := by
  let fam : Fin 4 → List (Fin 5 × Fin 5)
    | 0 => [(0, 1), (1, 2), (2, 3), (0, 2)]
    | 1 => esC4_5
    | 2 => esT4_5
    | 3 => esP5_5
  refine ⟨fun i => E5 hn (fam i), ?_, ?_⟩
  · have hcards : ∀ i : Fin 4, (E5 hn (fam i)).edgeSet.ncard = 4 := by
      intro i; rw [E5, embedGraph_ncard (castLE_inj hn)]; fin_cases i <;> decide +kernel
    intro i j hij
    have hc : (E5 hn (fam i)).edgeSet.ncard = (E5 hn (fam j)).edgeSet.ncard := by
      rw [hcards i, hcards j]
    have hinv_i := embedGraph_invariants (castLE_inj hn) (finGraph (fam i))
    have hinv_j := embedGraph_invariants (castLE_inj hn) (finGraph (fam j))
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    all_goals
      dsimp only [E5] at hc ⊢
      first
      | exact not_sub_of_sumDegSq_ne hc (by rw [hinv_i.1, hinv_j.1]; decide +kernel)
      | exact not_sub_of_degGe_ne (d := 3) hc
          ((hinv_i.2.2.1 3 (by omega)).2 (by decide +kernel))
          (fun h => absurd ((hinv_j.2.2.1 3 (by omega)).1 h) (by decide +kernel))
      | exact fun hs =>
          let ⟨e⟩ := (sub_iff_iso_of_ncard_eq hc).1 hs
          absurd ((hinv_i.2.2.1 3 (by omega)).1 ((hasDegGe_congr e.symm 3).1
              ((hinv_j.2.2.1 3 (by omega)).2 (by decide +kernel)))) (by decide +kernel)
  · intro i
    dsimp only [E5]
    constructor
    · rw [embedGraph_ncard (castLE_inj hn), embedGraph_ncard (castLE_inj hn)]
      fin_cases i <;> decide +kernel
    · refine embedGraph_sub (castLE_inj hn) ?_
      fin_cases i <;> decide +kernel

private lemma ext_exist_P3K2_6 {n : ℕ} (hn : 6 ≤ n) :
    ∃ family : Fin 6 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = (E6 hn esP3K2_6).edgeSet.ncard + 1 ∧
        Sub (E6 hn esP3K2_6) (family index) := by
  let fam : Fin 6 → List (Fin 6 × Fin 6)
    | 0 => [(0, 1), (1, 2), (3, 4), (1, 3)]
    | 1 => esK3K2_6
    | 2 => [(0, 1), (1, 2), (3, 4), (0, 3)]
    | 3 => esK13K2_6
    | 4 => esP3K2_e05_6
    | 5 => esP3P3_6
  refine ⟨fun i => E6 hn (fam i), ?_, ?_⟩
  · have hcards : ∀ i : Fin 6, (E6 hn (fam i)).edgeSet.ncard = 4 := by
      intro i; rw [E6, embedGraph_ncard (castLE_inj hn)]; fin_cases i <;> decide +kernel
    intro i j hij
    have hc : (E6 hn (fam i)).edgeSet.ncard = (E6 hn (fam j)).edgeSet.ncard := by
      rw [hcards i, hcards j]
    have hinv_i := embedGraph_invariants (castLE_inj hn) (finGraph (fam i))
    have hinv_j := embedGraph_invariants (castLE_inj hn) (finGraph (fam j))
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    all_goals
      dsimp only [E6] at hc ⊢
      first
      | exact not_sub_of_sumDegSq_ne hc (by rw [hinv_i.1, hinv_j.1]; decide +kernel)
      | exact not_sub_of_triangle_ne hc (hinv_i.2.1.2 (by decide +kernel))
          (fun h => absurd (hinv_j.2.1.1 h) (by decide +kernel))
      | exact fun hs =>
          let ⟨e⟩ := (sub_iff_iso_of_ncard_eq hc).1 hs
          absurd (hinv_i.2.1.1 ((hasTriangle_congr e.symm).1 (hinv_j.2.1.2 (by decide +kernel))))
            (by decide +kernel)
      | exact not_sub_of_degGe_ne (d := 3) hc
          ((hinv_i.2.2.1 3 (by omega)).2 (by decide +kernel))
          (fun h => absurd ((hinv_j.2.2.1 3 (by omega)).1 h) (by decide +kernel))
      | exact fun hs =>
          let ⟨e⟩ := (sub_iff_iso_of_ncard_eq hc).1 hs
          absurd ((hinv_i.2.2.1 3 (by omega)).1 ((hasDegGe_congr e.symm 3).1
              ((hinv_j.2.2.1 3 (by omega)).2 (by decide +kernel)))) (by decide +kernel)
      | exact not_sub_of_adjDegTwo_ne hc (hinv_i.2.2.2.2 (by decide +kernel))
          (fun h => absurd (hinv_j.2.2.2.1 h) (by decide +kernel))
      | exact fun hs =>
          let ⟨e⟩ := (sub_iff_iso_of_ncard_eq hc).1 hs
          absurd (hinv_i.2.2.2.1 ((hasAdjDegTwo_congr e.symm).1 (hinv_j.2.2.2.2 (by decide +kernel))))
            (by decide +kernel)
  · intro i
    dsimp only [E6]
    constructor
    · rw [embedGraph_ncard (castLE_inj hn), embedGraph_ncard (castLE_inj hn)]
      fin_cases i <;> decide +kernel
    · refine embedGraph_sub (castLE_inj hn) ?_
      fin_cases i <;> decide +kernel

-- Upper bounds on extensions
private def isoOfEq {α : Type*} {G H : SimpleGraph α} (h : G = H) : G ≃g H :=
  h ▸ SimpleGraph.Iso.refl

private lemma finGraph_cons_swap {k : ℕ} (u v : Fin k) (es : List (Fin k × Fin k)) :
    finGraph ((u, v) :: es) = finGraph ((v, u) :: es) := by
  ext a b
  simp only [finGraph, hasEdge, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
    List.mem_cons, Bool.or_eq_true, beq_iff_eq]
  constructor <;> rintro ⟨hne, p, rfl | hp, h⟩
  · exact ⟨hne, (v, u), Or.inl rfl, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  · exact ⟨hne, p, Or.inr hp, h⟩
  · exact ⟨hne, (u, v), Or.inl rfl, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  · exact ⟨hne, p, Or.inr hp, h⟩

private lemma ext_not_2K2_4 {n : ℕ} (hn : 5 ≤ n) :
    ¬ (∃ family : Fin 4 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = (E5 hn es2K2_5).edgeSet.ncard + 1 ∧
        Sub (E5 hn es2K2_5) (family index)) := by
  by_cases hn5 : n = 5
  · subst hn5
    intro ⟨fam, hp, hf⟩
    have h3 : ¬ (∃ family : Fin 3 → SimpleGraph (Fin 5),
        Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
        ∀ index, (family index).edgeSet.ncard = (E5 le_rfl es2K2_5).edgeSet.ncard + 1 ∧
          Sub (E5 le_rfl es2K2_5) (family index)) := by
      apply ext_bound_of_finite_types (fun t : Fin 2 => E5 le_rfl (extReps_2K2_5 t))
      intro K hcard hsub
      obtain ⟨u, v, huv, hnot, ⟨eK⟩⟩ := sub_to_add_edge hcard hsub
      have hsup : E5 le_rfl es2K2_5 ⊔ singleEdge u v = E5 le_rfl ((u, v) :: es2K2_5) := by
        simpa [E5] using sup_singleEdge_eq_embed (k := 5) (m := 5) le_rfl le_rfl es2K2_5
          (by decide) (Fin.castLE le_rfl) (castLE_inj le_rfl) (fun _ => rfl) u v rfl rfl
      have hne_adj : hasEdge es2K2_5 u v = false := by
        by_contra htrue
        have ht : hasEdge es2K2_5 u v = true := Bool.eq_true_of_not_eq_false htrue
        exact hnot ((embedGraph_adj_iff (castLE_inj le_rfl) (finGraph es2K2_5) u v).2 ht)
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hchk := List.all_eq_true.1 check_ext_2K2_5 (u, v) (mem_allPairs hlt)
        rw [hne_adj] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        obtain ⟨e2⟩ := iso_of_isGraphIsoMap (castLE_inj le_rfl) (castLE_inj le_rfl) _ _ _ hchk
        exact ⟨(extWitness_2K2_5 u v).1, ⟨eK.trans ((isoOfEq hsup).trans e2)⟩⟩
      · have hne_adj' : hasEdge es2K2_5 v u = false := by
          by_contra htrue
          have ht : hasEdge es2K2_5 v u = true := Bool.eq_true_of_not_eq_false htrue
          exact hnot (((embedGraph_adj_iff (castLE_inj le_rfl) (finGraph es2K2_5) v u).2 ht).symm)
        have hchk := List.all_eq_true.1 check_ext_2K2_5 (v, u) (mem_allPairs hgt)
        rw [hne_adj'] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        have hswap : E5 le_rfl ((u, v) :: es2K2_5) = E5 le_rfl ((v, u) :: es2K2_5) :=
          congrArg (embedGraph (Fin.castLE le_rfl)) (finGraph_cons_swap u v es2K2_5)
        obtain ⟨e2⟩ := iso_of_isGraphIsoMap (castLE_inj le_rfl) (castLE_inj le_rfl) _ _ _ hchk
        exact ⟨(extWitness_2K2_5 v u).1, ⟨eK.trans ((isoOfEq (hsup.trans hswap)).trans e2)⟩⟩
    exact h3 ⟨fun i => fam ⟨i.val, by omega⟩,
      fun i j hij => hp (by intro h; exact hij (Fin.ext (by simpa using congrArg Fin.val h))),
      fun i => hf ⟨i.val, by omega⟩⟩
  · have hn6 : 6 ≤ n := by omega
    have hE_eq : E5 hn es2K2_5 = E6 hn6 es2K2_6 := by
      ext a b
      simp only [E5, E6, embedGraph, finGraph, hasEdge, Bool.and_eq_true, bne_iff_ne,
        List.any_eq_true, Bool.or_eq_true, beq_iff_eq, es2K2_5, es2K2_6]
      constructor
      · rintro ⟨hne, i, j, rfl, rfl, hij, p, hp, hxy⟩
        refine ⟨hne, Fin.castLE (by omega) i, Fin.castLE (by omega) j, rfl, rfl,
          fun h => hij (Fin.castLE_injective _ h), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨(0, 1), by simp, by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
        · exact ⟨(2, 3), by simp, by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      · rintro ⟨hne, i, j, rfl, rfl, hij, p, hp, hxy⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hne, 0, 1, rfl, rfl, by decide, (0, 1), by simp, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 1, 0, rfl, rfl, by decide, (0, 1), by simp, Or.inr ⟨rfl, rfl⟩⟩
        · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hne, 2, 3, rfl, rfl, by decide, (2, 3), by simp, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 3, 2, rfl, rfl, by decide, (2, 3), by simp, Or.inr ⟨rfl, rfl⟩⟩
    rw [hE_eq]
    apply ext_bound_of_finite_types (fun t : Fin 3 => E6 hn6 (extReps_2K2_6 t))
    intro K hcard hsub
    obtain ⟨u, v, huv, hnot, ⟨eK⟩⟩ := sub_to_add_edge hcard hsub
    obtain ⟨L, hL_inj, hL_ext, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
      exists_inj_extending (n := n) (m := 4) (k := 6) (by omega) hn6
        (Fin.castLE (by omega)) (castLE_inj _) u v
    have hsup := sup_singleEdge_eq_embed (k := 6) (m := 4) (by omega) hn6 es2K2_6
      (by decide) L hL_inj hL_ext i j hi hj
    have hij_ne : i ≠ j := fun h => huv (by rw [← hi, ← hj, h])
    have hne_adj : hasEdge es2K2_6 i j = false := by
      by_contra htrue
      have ht : hasEdge es2K2_6 i j = true := Bool.eq_true_of_not_eq_false htrue
      have hadj : (embedGraph L (finGraph es2K2_6)).Adj u v := by
        rw [← hi, ← hj]; exact (embedGraph_adj_iff hL_inj _ i j).2 ht
      have hB_eq : embedGraph L (finGraph es2K2_6) = E6 hn6 es2K2_6 := by
        ext a b
        have := sup_singleEdge_eq_embed (k := 6) (m := 4) (by omega) hn6 es2K2_6
          (by decide) L hL_inj hL_ext 0 0 rfl rfl
        simp only [E6, embedGraph, finGraph, hasEdge, Bool.and_eq_true, bne_iff_ne,
          List.any_eq_true, Bool.or_eq_true, beq_iff_eq, es2K2_6, List.mem_cons,
          List.not_mem_nil, or_false]
        have hL0 : L 0 = Fin.castLE hn6 0 := hL_ext 0
        have hL1 : L 1 = Fin.castLE hn6 1 := hL_ext 1
        have hL2 : L 2 = Fin.castLE hn6 2 := hL_ext 2
        have hL3 : L 3 = Fin.castLE hn6 3 := hL_ext 3
        constructor
        · rintro ⟨hne, x, y, rfl, rfl, _, p, rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 0, 1, hL0.symm, hL1.symm, by decide, (0, 1), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 1, 0, hL1.symm, hL0.symm, by decide, (0, 1), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 2, 3, hL2.symm, hL3.symm, by decide, (2, 3), Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 3, 2, hL3.symm, hL2.symm, by decide, (2, 3), Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨hne, x, y, rfl, rfl, _, p, rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 0, 1, hL0, hL1, by decide, (0, 1), Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 1, 0, hL1, hL0, by decide, (0, 1), Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 2, 3, hL2, hL3, by decide, (2, 3), Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hne, 3, 2, hL3, hL2, by decide, (2, 3), Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩
      rw [hB_eq] at hadj
      exact hnot hadj
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · have hchk := List.all_eq_true.1 check_ext_2K2_6 (i, j) (mem_allPairs hlt)
      rw [hne_adj] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      obtain ⟨e2⟩ := iso_of_isGraphIsoMap hL_inj (castLE_inj hn6) _ _ _ hchk
      exact ⟨(extWitness_2K2_6 i j).1, ⟨eK.trans ((isoOfEq hsup).trans e2)⟩⟩
    · have hne_adj' : hasEdge es2K2_6 j i = false := by
        by_contra htrue
        have ht : hasEdge es2K2_6 j i = true := Bool.eq_true_of_not_eq_false htrue
        have : hasEdge es2K2_6 i j = true := (finGraph es2K2_6).symm.symm j i ht
        rw [hne_adj] at this; exact Bool.noConfusion this
      have hchk := List.all_eq_true.1 check_ext_2K2_6 (j, i) (mem_allPairs hgt)
      rw [hne_adj'] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hswap : embedGraph L (finGraph ((i, j) :: es2K2_6)) =
          embedGraph L (finGraph ((j, i) :: es2K2_6)) :=
        congrArg (embedGraph L) (finGraph_cons_swap i j es2K2_6)
      obtain ⟨e2⟩ := iso_of_isGraphIsoMap hL_inj (castLE_inj hn6) _ _ _ hchk
      exact ⟨(extWitness_2K2_6 j i).1, ⟨eK.trans ((isoOfEq (hsup.trans hswap)).trans e2)⟩⟩

private lemma ext_not_K3_3 {n : ℕ} (hn : 5 ≤ n) :
    ¬ (∃ family : Fin 3 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = (E5 hn esK3_5).edgeSet.ncard + 1 ∧
        Sub (E5 hn esK3_5) (family index)) := by
  apply ext_bound_of_finite_types (fun t : Fin 2 => E5 hn (extReps_K3_5 t))
  intro K hcard hsub
  obtain ⟨u, v, huv, hnot, ⟨eK⟩⟩ := sub_to_add_edge hcard hsub
  obtain ⟨L, hL_inj, hL_ext, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    exists_inj_extending (n := n) (m := 3) (k := 5) (by omega) hn
      (Fin.castLE (by omega)) (castLE_inj _) u v
  have hsup := sup_singleEdge_eq_embed (k := 5) (m := 3) (by omega) hn esK3_5
    (by decide) L hL_inj hL_ext i j hi hj
  have hij_ne : i ≠ j := fun h => huv (by rw [← hi, ← hj, h])
  have hne_adj : hasEdge esK3_5 i j = false := by
    by_contra htrue
    have ht : hasEdge esK3_5 i j = true := Bool.eq_true_of_not_eq_false htrue
    have hadj : (embedGraph L (finGraph esK3_5)).Adj u v := by
      rw [← hi, ← hj]; exact (embedGraph_adj_iff hL_inj _ i j).2 ht
    have hL_eq : ∀ a : Fin 5, a.val < 3 → L a = Fin.castLE hn a := fun a ha => by
      simpa [Fin.castLE] using hL_ext ⟨a.val, ha⟩
    have hB_eq : embedGraph L (finGraph esK3_5) = E5 hn esK3_5 := by
      ext a b
      simp only [E5, embedGraph, finGraph, hasEdge, Bool.and_eq_true, bne_iff_ne,
        List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
      have hps_all : ∀ q ∈ esK3_5, q.1.val < 3 ∧ q.2.val < 3 := by decide
      constructor
      · rintro ⟨hne, x, y, rfl, rfl, hxy, p, hp, hpxy⟩
        have hps := hps_all p hp
        have hxm : x.val < 3 := by rcases hpxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hym : y.val < 3 := by rcases hpxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        exact ⟨hne, x, y, (hL_eq x hxm).symm, (hL_eq y hym).symm, hxy, p, hp, hpxy⟩
      · rintro ⟨hne, x, y, rfl, rfl, hxy, p, hp, hpxy⟩
        have hps := hps_all p hp
        have hxm : x.val < 3 := by rcases hpxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hym : y.val < 3 := by rcases hpxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        exact ⟨hne, x, y, hL_eq x hxm, hL_eq y hym, hxy, p, hp, hpxy⟩
    rw [hB_eq] at hadj; exact hnot hadj
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · have hchk := List.all_eq_true.1 check_ext_K3_5 (i, j) (mem_allPairs hlt)
    rw [hne_adj] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨e2⟩ := iso_of_isGraphIsoMap hL_inj (castLE_inj hn) _ _ _ hchk
    exact ⟨(extWitness_K3_5 i j).1, ⟨eK.trans ((isoOfEq hsup).trans e2)⟩⟩
  · have hne_adj' : hasEdge esK3_5 j i = false := by
      by_contra htrue
      have ht : hasEdge esK3_5 j i = true := Bool.eq_true_of_not_eq_false htrue
      have : hasEdge esK3_5 i j = true := (finGraph esK3_5).symm.symm j i ht
      rw [hne_adj] at this; exact Bool.noConfusion this
    have hchk := List.all_eq_true.1 check_ext_K3_5 (j, i) (mem_allPairs hgt)
    rw [hne_adj'] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hswap : embedGraph L (finGraph ((i, j) :: esK3_5)) =
        embedGraph L (finGraph ((j, i) :: esK3_5)) :=
      congrArg (embedGraph L) (finGraph_cons_swap i j esK3_5)
    obtain ⟨e2⟩ := iso_of_isGraphIsoMap hL_inj (castLE_inj hn) _ _ _ hchk
    exact ⟨(extWitness_K3_5 j i).1, ⟨eK.trans ((isoOfEq (hsup.trans hswap)).trans e2)⟩⟩

private lemma ext_not_P3K2_4_of_eq5 :
    ¬ (∃ family : Fin 4 → SimpleGraph (Fin 5),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = (E5 le_rfl esP3K2_5).edgeSet.ncard + 1 ∧
        Sub (E5 le_rfl esP3K2_5) (family index)) := by
  apply ext_bound_of_finite_types (fun t : Fin 3 => E5 le_rfl (extReps_P3K2_5 t))
  intro K hcard hsub
  obtain ⟨u, v, huv, hnot, ⟨eK⟩⟩ := sub_to_add_edge hcard hsub
  have hsup : E5 le_rfl esP3K2_5 ⊔ singleEdge u v = E5 le_rfl ((u, v) :: esP3K2_5) := by
    simpa [E5] using sup_singleEdge_eq_embed (k := 5) (m := 5) le_rfl le_rfl esP3K2_5
      (by decide) (Fin.castLE le_rfl) (castLE_inj le_rfl) (fun _ => rfl) u v rfl rfl
  have hne_adj : hasEdge esP3K2_5 u v = false := by
    by_contra htrue
    have ht : hasEdge esP3K2_5 u v = true := Bool.eq_true_of_not_eq_false htrue
    exact hnot ((embedGraph_adj_iff (castLE_inj le_rfl) (finGraph esP3K2_5) u v).2 ht)
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have hchk := List.all_eq_true.1 check_ext_P3K2_5 (u, v) (mem_allPairs hlt)
    rw [hne_adj] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨e2⟩ := iso_of_isGraphIsoMap (castLE_inj le_rfl) (castLE_inj le_rfl) _ _ _ hchk
    exact ⟨(extWitness_P3K2_5 u v).1, ⟨eK.trans ((isoOfEq hsup).trans e2)⟩⟩
  · have hne_adj' : hasEdge esP3K2_5 v u = false := by
      by_contra htrue
      have ht : hasEdge esP3K2_5 v u = true := Bool.eq_true_of_not_eq_false htrue
      exact hnot (((embedGraph_adj_iff (castLE_inj le_rfl) (finGraph esP3K2_5) v u).2 ht).symm)
    have hchk := List.all_eq_true.1 check_ext_P3K2_5 (v, u) (mem_allPairs hgt)
    rw [hne_adj'] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hswap : E5 le_rfl ((u, v) :: esP3K2_5) = E5 le_rfl ((v, u) :: esP3K2_5) :=
      congrArg (embedGraph (Fin.castLE le_rfl)) (finGraph_cons_swap u v esP3K2_5)
    obtain ⟨e2⟩ := iso_of_isGraphIsoMap (castLE_inj le_rfl) (castLE_inj le_rfl) _ _ _ hchk
    exact ⟨(extWitness_P3K2_5 v u).1, ⟨eK.trans ((isoOfEq (hsup.trans hswap)).trans e2)⟩⟩

private lemma ext_not_P4_6 {n : ℕ} (hn : 6 ≤ n) :
    ¬ (∃ family : Fin 6 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = (E6 hn esP4_6).edgeSet.ncard + 1 ∧
        Sub (E6 hn esP4_6) (family index)) := by
  apply ext_bound_of_finite_types (fun t : Fin 5 => E6 hn (extReps_P4_6 t))
  intro K hcard hsub
  obtain ⟨u, v, huv, hnot, ⟨eK⟩⟩ := sub_to_add_edge hcard hsub
  obtain ⟨L, hL_inj, hL_ext, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    exists_inj_extending (n := n) (m := 4) (k := 6) (by omega) hn
      (Fin.castLE (by omega)) (castLE_inj _) u v
  have hsup := sup_singleEdge_eq_embed (k := 6) (m := 4) (by omega) hn esP4_6
    (by decide) L hL_inj hL_ext i j hi hj
  have hij_ne : i ≠ j := fun h => huv (by rw [← hi, ← hj, h])
  have hne_adj : hasEdge esP4_6 i j = false := by
    by_contra htrue
    have ht : hasEdge esP4_6 i j = true := Bool.eq_true_of_not_eq_false htrue
    have hadj : (embedGraph L (finGraph esP4_6)).Adj u v := by
      rw [← hi, ← hj]; exact (embedGraph_adj_iff hL_inj _ i j).2 ht
    have hL_eq : ∀ a : Fin 6, a.val < 4 → L a = Fin.castLE hn a := fun a ha => by
      simpa [Fin.castLE] using hL_ext ⟨a.val, ha⟩
    have hB_eq : embedGraph L (finGraph esP4_6) = E6 hn esP4_6 := by
      ext a b
      simp only [E6, embedGraph, finGraph, hasEdge, Bool.and_eq_true, bne_iff_ne,
        List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
      have hps_all : ∀ q ∈ esP4_6, q.1.val < 4 ∧ q.2.val < 4 := by decide
      constructor
      · rintro ⟨hne, x, y, rfl, rfl, hxy, p, hp, hpxy⟩
        have hps := hps_all p hp
        have hxm : x.val < 4 := by rcases hpxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hym : y.val < 4 := by rcases hpxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        exact ⟨hne, x, y, (hL_eq x hxm).symm, (hL_eq y hym).symm, hxy, p, hp, hpxy⟩
      · rintro ⟨hne, x, y, rfl, rfl, hxy, p, hp, hpxy⟩
        have hps := hps_all p hp
        have hxm : x.val < 4 := by rcases hpxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hym : y.val < 4 := by rcases hpxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        exact ⟨hne, x, y, hL_eq x hxm, hL_eq y hym, hxy, p, hp, hpxy⟩
    rw [hB_eq] at hadj; exact hnot hadj
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · have hchk := List.all_eq_true.1 check_ext_P4_6 (i, j) (mem_allPairs hlt)
    rw [hne_adj] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨e2⟩ := iso_of_isGraphIsoMap hL_inj (castLE_inj hn) _ _ _ hchk
    exact ⟨(extWitness_P4_6 i j).1, ⟨eK.trans ((isoOfEq hsup).trans e2)⟩⟩
  · have hne_adj' : hasEdge esP4_6 j i = false := by
      by_contra htrue
      have ht : hasEdge esP4_6 j i = true := Bool.eq_true_of_not_eq_false htrue
      have : hasEdge esP4_6 i j = true := (finGraph esP4_6).symm.symm j i ht
      rw [hne_adj] at this; exact Bool.noConfusion this
    have hchk := List.all_eq_true.1 check_ext_P4_6 (j, i) (mem_allPairs hgt)
    rw [hne_adj'] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hswap : embedGraph L (finGraph ((i, j) :: esP4_6)) =
        embedGraph L (finGraph ((j, i) :: esP4_6)) :=
      congrArg (embedGraph L) (finGraph_cons_swap i j esP4_6)
    obtain ⟨e2⟩ := iso_of_isGraphIsoMap hL_inj (castLE_inj hn) _ _ _ hchk
    exact ⟨(extWitness_P4_6 j i).1, ⟨eK.trans ((isoOfEq (hsup.trans hswap)).trans e2)⟩⟩

-- Classification lemmas for edge count 0, 1, 2, 3
private lemma classify_0 {n : ℕ} {G : SimpleGraph (Fin n)} (h0 : G.edgeSet.ncard = 0) :
    G = ⊥ := by
  have hemp : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 h0
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  have : s(u, v) ∈ G.edgeSet := huv
  rw [hemp] at this
  exact this

private lemma classify_1 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)} (h1 : G.edgeSet.ncard = 1) :
    Nonempty (G ≃g E5 hn es1_5) := by
  obtain ⟨L, es, hL, hlen, hlt, _, rfl⟩ := graph_eq_embed_finGraph hn G (by omega)
  rw [h1] at hlen
  rcases es with _ | ⟨e, _ | _⟩
  · simp at hlen
  · have hchk := List.all_eq_true.1 check_cls1_5 e (mem_allPairs (hlt e (by simp)))
    exact iso_of_isGraphIsoMap hL (castLE_inj hn) [e] es1_5 (order1 e) hchk
  · simp at hlen

private lemma classify_2 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)} (h2 : G.edgeSet.ncard = 2) :
    Nonempty (G ≃g E5 hn esP3_5) ∨ Nonempty (G ≃g E5 hn es2K2_5) := by
  obtain ⟨L, es, hL, hlen, hlt, hnd, rfl⟩ := graph_eq_embed_finGraph hn G (by omega)
  rw [h2] at hlen
  rcases es with _ | ⟨e₁, _ | ⟨e₂, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · have hne : e₁ ≠ e₂ := by simp only [List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
    have h1 := List.all_eq_true.1 check_cls2_5 e₁ (mem_allPairs (hlt e₁ (by simp)))
    have hchk := List.all_eq_true.1 h1 e₂ (mem_allPairs (hlt e₂ (by simp)))
    simp only [beq_iff_eq, hne, ↓reduceIte] at hchk
    have hiso := iso_of_isGraphIsoMap hL (castLE_inj hn) [e₁, e₂] _ _ hchk
    generalize (classify2 [e₁, e₂]).1 = t at hiso
    fin_cases t
    · exact Or.inl hiso
    · exact Or.inr hiso
  · simp at hlen

private lemma classify_3_eq5 {G : SimpleGraph (Fin 5)} (h3 : G.edgeSet.ncard = 3) :
    Nonempty (G ≃g E5 le_rfl esK3_5) ∨ Nonempty (G ≃g E5 le_rfl esK13_5) ∨
    Nonempty (G ≃g E5 le_rfl esP4_5) ∨ Nonempty (G ≃g E5 le_rfl esP3K2_5) := by
  classical
  let edgePairs : Finset (Fin 5 × Fin 5) :=
    Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let es : List (Fin 5 × Fin 5) := edgePairs.toList
  have hG_eq : G = embedGraph (Fin.castLE le_rfl) (finGraph es) := by
    ext i j
    simp only [embedGraph, finGraph, hasEdge, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq, es, Finset.mem_toList, edgePairs, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.castLE_rfl, id_eq]
    constructor
    · intro hij
      have hne := G.ne_of_adj hij
      refine ⟨hne, i, j, rfl, rfl, hne, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(i, j), ⟨hlt, hij⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(j, i), ⟨hgt, hij.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨_, _, _, rfl, rfl, _, p, ⟨_, hp⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hp
      · exact hp.symm
  have hcard_es : es.length = 3 := by
    rw [Finset.length_toList]
    have hbij : edgePairs.card = G.edgeFinset.card := by
      refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_filter] at hp; exact SimpleGraph.mem_edgeFinset.2 hp.2.2
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_filter] at hp₁ hp₂; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; have hlt2 := hp₂.2.1; rw [← h1, ← h2] at hlt2; exact lt_asymm hp₁.2.1 hlt2
      · intro x hx
        rw [SimpleGraph.mem_edgeFinset] at hx
        induction x using Sym2.ind with
        | _ i j =>
          rcases lt_or_gt_of_ne (G.ne_of_adj hx) with hlt | hgt
          · exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hx⟩, rfl⟩
          · exact ⟨(j, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, hx.symm⟩, Sym2.eq_swap⟩
    rw [hbij, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, h3]
  have hnd : es.Nodup := Finset.nodup_toList _
  have hlt : ∀ p ∈ es, p.1 < p.2 := fun p hp => by
    rw [Finset.mem_toList, Finset.mem_filter] at hp; exact hp.2.1
  rcases hes : es with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, _ | _⟩⟩⟩ <;> try (rw [hes] at hcard_es; simp at hcard_es)
  rw [hes] at hG_eq hnd hlt
  have h12 : e₁ ≠ e₂ := by simp at hnd; exact hnd.1.1
  have h13 : e₁ ≠ e₃ := by simp at hnd; exact hnd.1.2
  have h23 : e₂ ≠ e₃ := by simp at hnd; exact hnd.2
  have c1 := List.all_eq_true.1 check_cls3_5 e₁ (mem_allPairs (hlt e₁ (by simp)))
  have c2 := List.all_eq_true.1 c1 e₂ (mem_allPairs (hlt e₂ (by simp)))
  have hchk := List.all_eq_true.1 c2 e₃ (mem_allPairs (hlt e₃ (by simp)))
  simp only [Bool.or_eq_true, beq_iff_eq, h12, h13, h23, or_self, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hiso := iso_of_isGraphIsoMap (castLE_inj le_rfl) (castLE_inj le_rfl) [e₁, e₂, e₃] _ _ hchk.2
  rw [← hG_eq] at hiso
  have hlt4 : ((classify3 [e₁, e₂, e₃]).1 : Fin 5).val < 4 := hchk.1
  generalize ht : (classify3 [e₁, e₂, e₃]).1 = t
  rw [ht] at hiso hlt4
  fin_cases t
  · exact Or.inl hiso
  · exact Or.inr (Or.inl hiso)
  · exact Or.inr (Or.inr (Or.inl hiso))
  · exact Or.inr (Or.inr (Or.inr hiso))
  · simp at hlt4

private lemma classify_3_ge6 {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)} (h3 : G.edgeSet.ncard = 3) :
    Nonempty (G ≃g E6 hn esK3_6) ∨ Nonempty (G ≃g E6 hn esK13_6) ∨
    Nonempty (G ≃g E6 hn esP4_6) ∨ Nonempty (G ≃g E6 hn esP3K2_6) ∨
    Nonempty (G ≃g E6 hn es3K2_6) := by
  obtain ⟨L, es, hL, hlen, hlt, hnd, rfl⟩ := graph_eq_embed_finGraph hn G (by omega)
  rw [h3] at hlen
  rcases es with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have h12 : e₁ ≠ e₂ := by simp at hnd; exact hnd.1.1
    have h13 : e₁ ≠ e₃ := by simp at hnd; exact hnd.1.2
    have h23 : e₂ ≠ e₃ := by simp at hnd; exact hnd.2
    have c1 := List.all_eq_true.1 check_cls3_6 e₁ (mem_allPairs (hlt e₁ (by simp)))
    have c2 := List.all_eq_true.1 c1 e₂ (mem_allPairs (hlt e₂ (by simp)))
    have hchk := List.all_eq_true.1 c2 e₃ (mem_allPairs (hlt e₃ (by simp)))
    simp only [Bool.or_eq_true, beq_iff_eq, h12, h13, h23, or_self, ↓reduceIte] at hchk
    have hiso := iso_of_isGraphIsoMap hL (castLE_inj hn) [e₁, e₂, e₃] _ _ hchk
    generalize (classify3 [e₁, e₂, e₃]).1 = t at hiso
    fin_cases t
    · exact Or.inl hiso
    · exact Or.inr (Or.inl hiso)
    · exact Or.inr (Or.inr (Or.inl hiso))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hiso)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hiso)))
  · simp at hlen

-- Probe helpers for separating 3-edge classes
private lemma sub_P3_iff_deg2 {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) :
    Sub (E5 hn esP3_5) G ↔ ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c := by
  constructor
  · rintro ⟨f, hinj⟩
    refine ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩,
      fun h => by have := congrArg Fin.val (hinj h); simp at this,
      fun h => by have := congrArg Fin.val (hinj h); simp at this,
      fun h => by have := congrArg Fin.val (hinj h); simp at this, ?_, ?_⟩
    · exact f.map_rel' ((embedGraph_adj_iff (castLE_inj hn) (finGraph esP3_5) 0 1).2 (by decide))
    · exact f.map_rel' ((embedGraph_adj_iff (castLE_inj hn) (finGraph esP3_5) 1 2).2 (by decide))
  · rintro ⟨a, b, c, hab, hbc, hac, h1, h2⟩
    let S : Finset (Fin n) := {a, b, c}
    have hSc : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hcomp : n - 3 ≤ Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hSc]
    let eC : Fin (n - 3) ≃ {x : Fin n // x ∉ S} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hSc])).symm
    let f : Fin n → Fin n := fun i =>
      if i.val = 0 then a
      else if i.val = 1 then b
      else if i.val = 2 then c
      else (eC ⟨i.val - 3, by omega⟩).1
    have hfinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij with h1i h1j h2j h3j h2i h1j' h2j' h3j' h3i h1j'' h2j'' h3j''
      all_goals
        first
        | exact Fin.ext (by omega)
        | (exfalso; first | exact hab hij | exact hab hij.symm | exact hac hij | exact hac hij.symm | exact hbc hij | exact hbc hij.symm)
        | (exfalso; have hm := (eC ⟨i.val - 3, by omega⟩).2; rw [hij] at hm;
            exact hm (by simp only [S, Finset.mem_insert, Finset.mem_singleton]; tauto))
        | (exfalso; have hm := (eC ⟨j.val - 3, by omega⟩).2; rw [← hij] at hm;
            exact hm (by simp only [S, Finset.mem_insert, Finset.mem_singleton]; tauto))
        | (have hsub := congrArg Fin.val (eC.injective (Subtype.ext hij));
            dsimp at hsub; exact Fin.ext (by omega))
    refine ⟨⟨f, ?_⟩, hfinj⟩
    intro u v huv
    rcases huv with ⟨_, x, y, rfl, rfl, hxy⟩
    change hasEdge esP3_5 x y = true at hxy
    have hxy_cases : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) :=
      (by decide : ∀ x y : Fin 5, hasEdge esP3_5 x y = true →
        (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) x y hxy
    rcases hxy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [f] using h1
    · simpa [f] using h1.symm
    · simpa [f] using h2
    · simpa [f] using h2.symm

private lemma sub_2K2_iff_disj {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) :
    Sub (E5 hn es2K2_5) G ↔
      ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ G.Adj a b ∧ G.Adj c d := by
  constructor
  · rintro ⟨f, hinj⟩
    refine ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩,
      fun h => by have := congrArg Fin.val (hinj h); simp at this,
      fun h => by have := congrArg Fin.val (hinj h); simp at this,
      fun h => by have := congrArg Fin.val (hinj h); simp at this,
      fun h => by have := congrArg Fin.val (hinj h); simp at this,
      fun h => by have := congrArg Fin.val (hinj h); simp at this,
      fun h => by have := congrArg Fin.val (hinj h); simp at this, ?_, ?_⟩
    · exact f.map_rel' ((embedGraph_adj_iff (castLE_inj hn) (finGraph es2K2_5) 0 1).2 (by decide))
    · exact f.map_rel' ((embedGraph_adj_iff (castLE_inj hn) (finGraph es2K2_5) 2 3).2 (by decide))
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2⟩
    let S : Finset (Fin n) := {a, b, c, d}
    have hSc : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_pair hcd]
    let eC : Fin (n - 4) ≃ {x : Fin n // x ∉ S} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hSc])).symm
    let f : Fin n → Fin n := fun i =>
      if i.val = 0 then a
      else if i.val = 1 then b
      else if i.val = 2 then c
      else if i.val = 3 then d
      else (eC ⟨i.val - 4, by omega⟩).1
    have hfinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij
      all_goals
        first
        | exact Fin.ext (by omega)
        | (exfalso; first
            | exact hab hij | exact hab hij.symm | exact hac hij | exact hac hij.symm
            | exact had hij | exact had hij.symm | exact hbc hij | exact hbc hij.symm
            | exact hbd hij | exact hbd hij.symm | exact hcd hij | exact hcd hij.symm)
        | (exfalso; have hm := (eC ⟨i.val - 4, by omega⟩).2; rw [hij] at hm;
            exact hm (by simp only [S, Finset.mem_insert, Finset.mem_singleton]; tauto))
        | (exfalso; have hm := (eC ⟨j.val - 4, by omega⟩).2; rw [← hij] at hm;
            exact hm (by simp only [S, Finset.mem_insert, Finset.mem_singleton]; tauto))
        | (have hsub := congrArg Fin.val (eC.injective (Subtype.ext hij));
            dsimp at hsub; exact Fin.ext (by omega))
    refine ⟨⟨f, ?_⟩, hfinj⟩
    intro u v huv
    rcases huv with ⟨_, x, y, rfl, rfl, hxy⟩
    change hasEdge es2K2_5 x y = true at hxy
    have hxy_cases : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) :=
      (by decide : ∀ x y : Fin 5, hasEdge es2K2_5 x y = true →
        (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)) x y hxy
    rcases hxy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [f] using h1
    · simpa [f] using h1.symm
    · simpa [f] using h2
    · simpa [f] using h2.symm

-- Helper: E5 and E6 coincide for graphs supported on {0..4}
private lemma E5_eq_E6 {n : ℕ} (hn6 : 6 ≤ n) (es5 : List (Fin 5 × Fin 5))
    (es6 : List (Fin 6 × Fin 6))
    (hmatch : ∀ i j : Fin 5, hasEdge es5 i j = hasEdge es6 (Fin.castLE (by decide : 5 ≤ 6) i) (Fin.castLE (by decide : 5 ≤ 6) j))
    (hsupp : ∀ i j : Fin 6, hasEdge es6 i j = true → i.val < 5 ∧ j.val < 5) :
    E5 (by omega) es5 = E6 hn6 es6 := by
  ext u v
  simp only [E5, E6, embedGraph, finGraph]
  constructor
  · rintro ⟨hne, i, j, rfl, rfl, hij⟩
    exact ⟨hne, Fin.castLE (by decide : 5 ≤ 6) i, Fin.castLE (by decide : 5 ≤ 6) j, rfl, rfl, by rw [← hmatch]; exact hij⟩
  · rintro ⟨hne, i, j, rfl, rfl, hij⟩
    have hs := hsupp i j hij
    refine ⟨hne, ⟨i.val, hs.1⟩, ⟨j.val, hs.2⟩, rfl, rfl, ?_⟩
    rw [hmatch]
    exact hij

private lemma not_sub_2K2_K3 {n : ℕ} (hn : 5 ≤ n) : ¬ Sub (E5 hn es2K2_5) (E5 hn esK3_5) := by
  rw [sub_2K2_iff_disj hn]
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ⟨_, x, y, rfl, rfl, h1⟩, ⟨_, z, w, rfl, rfl, h2⟩⟩
  change hasEdge esK3_5 x y = true at h1
  change hasEdge esK3_5 z w = true at h2
  have h1' : x.val < 3 ∧ y.val < 3 :=
    (by decide : ∀ u v : Fin 5, hasEdge esK3_5 u v = true → u.val < 3 ∧ v.val < 3) x y h1
  have h2' : z.val < 3 ∧ w.val < 3 :=
    (by decide : ∀ u v : Fin 5, hasEdge esK3_5 u v = true → u.val < 3 ∧ v.val < 3) z w h2
  have hne1 : x ≠ y := fun h => hab (by rw [h])
  have hne2 : x ≠ z := fun h => hac (by rw [h])
  have hne3 : x ≠ w := fun h => had (by rw [h])
  have hne4 : y ≠ z := fun h => hbc (by rw [h])
  have hne5 : y ≠ w := fun h => hbd (by rw [h])
  have hne6 : z ≠ w := fun h => hcd (by rw [h])
  omega

private lemma not_sub_2K2_K13 {n : ℕ} (hn : 5 ≤ n) : ¬ Sub (E5 hn es2K2_5) (E5 hn esK13_5) := by
  rw [sub_2K2_iff_disj hn]
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ⟨_, x, y, rfl, rfl, h1⟩, ⟨_, z, w, rfl, rfl, h2⟩⟩
  change hasEdge esK13_5 x y = true at h1
  change hasEdge esK13_5 z w = true at h2
  have h1' : x = 0 ∨ y = 0 :=
    (by decide : ∀ u v : Fin 5, hasEdge esK13_5 u v = true → u = 0 ∨ v = 0) x y h1
  have h2' : z = 0 ∨ w = 0 :=
    (by decide : ∀ u v : Fin 5, hasEdge esK13_5 u v = true → u = 0 ∨ v = 0) z w h2
  rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
  · exact hac rfl
  · exact had rfl
  · exact hbc rfl
  · exact hbd rfl

private lemma not_sub_P3_3K2 {n : ℕ} (hn : 6 ≤ n) : ¬ Sub (E5 (by omega) esP3_5) (E6 hn es3K2_6) := by
  rw [sub_P3_iff_deg2 (by omega)]
  rintro ⟨a, b, c, hab, hbc, hac, ⟨_, x, y, rfl, rfl, h1⟩, ⟨_, y', z, hy, rfl, h2⟩⟩
  have hyy' : y = y' := castLE_inj hn hy.symm
  subst hyy'
  change hasEdge es3K2_6 x y = true at h1
  change hasEdge es3K2_6 y z = true at h2
  have hxz : x = z :=
    (by decide : ∀ u v w : Fin 6, hasEdge es3K2_6 u v = true → hasEdge es3K2_6 v w = true → u = w) x y z h1 h2
  exact hac (by rw [hxz])

theorem main_proof : OMA.R_mo_153208_R1_H2_R2.H1 := by
  intro n hn G H extensions hcard hle3 hprobes hexts
  dsimp only [extensions] at hexts
  have hcases : G.edgeSet.ncard = 0 ∨ G.edgeSet.ncard = 1 ∨ G.edgeSet.ncard = 2 ∨ G.edgeSet.ncard = 3 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hG := classify_0 h0
    have hH := classify_0 (hcard.symm.trans h0)
    rw [hG, hH]
    exact ⟨SimpleGraph.Iso.refl⟩
  · obtain ⟨eG⟩ := classify_1 hn h1
    obtain ⟨eH⟩ := classify_1 hn (hcard.symm.trans h1)
    exact ⟨eG.trans eH.symm⟩
  · rcases classify_2 hn h2 with hG | hG <;>
    rcases classify_2 hn (hcard.symm.trans h2) with hH | hH <;>
    rcases hG with ⟨eG⟩ <;> rcases hH with ⟨eH⟩
    · exact ⟨eG.trans eH.symm⟩
    · exfalso
      have h4G := (extensions_iso_iff eG 4).2 (ext_exist_P3_4 hn)
      have h4H := (hexts 4).1 h4G
      exact ext_not_2K2_4 hn ((extensions_iso_iff eH 4).1 h4H)
    · exfalso
      have h4H := (extensions_iso_iff eH 4).2 (ext_exist_P3_4 hn)
      have h4G := (hexts 4).2 h4H
      exact ext_not_2K2_4 hn ((extensions_iso_iff eG 4).1 h4G)
    · exact ⟨eG.trans eH.symm⟩
  · have hP3_card : (E5 hn esP3_5).edgeSet.ncard < G.edgeSet.ncard := by
      rw [h3, E5, embedGraph_ncard (castLE_inj hn)]; decide +kernel
    have h2K2_card : (E5 hn es2K2_5).edgeSet.ncard < G.edgeSet.ncard := by
      rw [h3, E5, embedGraph_ncard (castLE_inj hn)]; decide +kernel
    have hpP3 : Sub (E5 hn esP3_5) G ↔ Sub (E5 hn esP3_5) H := hprobes _ hP3_card
    have hp2K2 : Sub (E5 hn es2K2_5) G ↔ Sub (E5 hn es2K2_5) H := hprobes _ h2K2_card
    have hsub_P3_K3 : Sub (E5 hn esP3_5) (E5 hn esK3_5) :=
      embedGraph_sub (castLE_inj hn) (by decide)
    have hsub_P3_K13 : Sub (E5 hn esP3_5) (E5 hn esK13_5) := by
      rw [sub_P3_iff_deg2 hn]
      refine ⟨Fin.castLE hn 1, Fin.castLE hn 0, Fin.castLE hn 2,
        by intro h; have := congrArg Fin.val h; simp at this,
        by intro h; have := congrArg Fin.val h; simp at this,
        by intro h; have := congrArg Fin.val h; simp at this,
        (embedGraph_adj_iff (castLE_inj hn) _ 1 0).2 (by decide),
        (embedGraph_adj_iff (castLE_inj hn) _ 0 2).2 (by decide)⟩
    have hsub_P3_P4 : Sub (E5 hn esP3_5) (E5 hn esP4_5) :=
      embedGraph_sub (castLE_inj hn) (by decide)
    have hsub_P3_P3K2 : Sub (E5 hn esP3_5) (E5 hn esP3K2_5) :=
      embedGraph_sub (castLE_inj hn) (by decide)
    have hsub_2K2_P4 : Sub (E5 hn es2K2_5) (E5 hn esP4_5) :=
      embedGraph_sub (castLE_inj hn) (by decide)
    have hsub_2K2_P3K2 : Sub (E5 hn es2K2_5) (E5 hn esP3K2_5) := by
      rw [sub_2K2_iff_disj hn]
      refine ⟨Fin.castLE hn 0, Fin.castLE hn 1, Fin.castLE hn 3, Fin.castLE hn 4,
        by intro h; have := congrArg Fin.val h; simp at this,
        by intro h; have := congrArg Fin.val h; simp at this,
        by intro h; have := congrArg Fin.val h; simp at this,
        by intro h; have := congrArg Fin.val h; simp at this,
        by intro h; have := congrArg Fin.val h; simp at this,
        by intro h; have := congrArg Fin.val h; simp at this,
        (embedGraph_adj_iff (castLE_inj hn) _ 0 1).2 (by decide),
        (embedGraph_adj_iff (castLE_inj hn) _ 3 4).2 (by decide)⟩
    by_cases hn5 : n = 5
    · subst hn5
      rcases classify_3_eq5 h3 with hG | hG | hG | hG <;>
      rcases classify_3_eq5 (hcard.symm.trans h3) with hH | hH | hH | hH <;>
      rcases hG with ⟨eG⟩ <;> rcases hH with ⟨eH⟩
      · exact ⟨eG.trans eH.symm⟩
      · exfalso
        have h3H := (extensions_iso_iff eH 3).2 (ext_exist_K13_3 le_rfl)
        exact ext_not_K3_3 le_rfl ((extensions_iso_iff eG 3).1 ((hexts 3).2 h3H))
      · exfalso
        exact not_sub_2K2_K3 le_rfl ((subIso (.refl : _ ≃g _) eG).1 (hp2K2.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_2K2_P4)))
      · exfalso
        exact not_sub_2K2_K3 le_rfl ((subIso (.refl : _ ≃g _) eG).1 (hp2K2.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_2K2_P3K2)))
      · exfalso
        have h3G := (extensions_iso_iff eG 3).2 (ext_exist_K13_3 le_rfl)
        exact ext_not_K3_3 le_rfl ((extensions_iso_iff eH 3).1 ((hexts 3).1 h3G))
      · exact ⟨eG.trans eH.symm⟩
      · exfalso
        exact not_sub_2K2_K13 le_rfl ((subIso (.refl : _ ≃g _) eG).1 (hp2K2.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_2K2_P4)))
      · exfalso
        exact not_sub_2K2_K13 le_rfl ((subIso (.refl : _ ≃g _) eG).1 (hp2K2.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_2K2_P3K2)))
      · exfalso
        exact not_sub_2K2_K3 le_rfl ((subIso (.refl : _ ≃g _) eH).1 (hp2K2.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_2K2_P4)))
      · exfalso
        exact not_sub_2K2_K13 le_rfl ((subIso (.refl : _ ≃g _) eH).1 (hp2K2.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_2K2_P4)))
      · exact ⟨eG.trans eH.symm⟩
      · exfalso
        have h4G := (extensions_iso_iff eG 4).2 (ext_exist_P4_4 le_rfl)
        exact ext_not_P3K2_4_of_eq5 ((extensions_iso_iff eH 4).1 ((hexts 4).1 h4G))
      · exfalso
        exact not_sub_2K2_K3 le_rfl ((subIso (.refl : _ ≃g _) eH).1 (hp2K2.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_2K2_P3K2)))
      · exfalso
        exact not_sub_2K2_K13 le_rfl ((subIso (.refl : _ ≃g _) eH).1 (hp2K2.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_2K2_P3K2)))
      · exfalso
        have h4H := (extensions_iso_iff eH 4).2 (ext_exist_P4_4 le_rfl)
        exact ext_not_P3K2_4_of_eq5 ((extensions_iso_iff eG 4).1 ((hexts 4).2 h4H))
      · exact ⟨eG.trans eH.symm⟩
    · have hn6 : 6 ≤ n := by omega
      have hK3_eq : E5 hn esK3_5 = E6 hn6 esK3_6 := E5_eq_E6 hn6 esK3_5 esK3_6 (by decide) (by decide)
      have hK13_eq : E5 hn esK13_5 = E6 hn6 esK13_6 := E5_eq_E6 hn6 esK13_5 esK13_6 (by decide) (by decide)
      have hP4_eq : E5 hn esP4_5 = E6 hn6 esP4_6 := E5_eq_E6 hn6 esP4_5 esP4_6 (by decide) (by decide)
      have hP3K2_eq : E5 hn esP3K2_5 = E6 hn6 esP3K2_6 := E5_eq_E6 hn6 esP3K2_5 esP3K2_6 (by decide) (by decide)
      rcases classify_3_ge6 hn6 h3 with hG | hG | hG | hG | hG <;>
      rcases classify_3_ge6 hn6 (hcard.symm.trans h3) with hH | hH | hH | hH | hH <;>
      rcases hG with ⟨eG⟩ <;> rcases hH with ⟨eH⟩
      · exact ⟨eG.trans eH.symm⟩
      · exfalso
        rw [← hK3_eq] at eG; rw [← hK13_eq] at eH
        have h3H := (extensions_iso_iff eH 3).2 (ext_exist_K13_3 hn)
        exact ext_not_K3_3 hn ((extensions_iso_iff eG 3).1 ((hexts 3).2 h3H))
      · exfalso
        rw [← hK3_eq] at eG; rw [← hP4_eq] at eH
        exact not_sub_2K2_K3 hn ((subIso (.refl : _ ≃g _) eG).1 (hp2K2.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_2K2_P4)))
      · exfalso
        rw [← hK3_eq] at eG; rw [← hP3K2_eq] at eH
        exact not_sub_2K2_K3 hn ((subIso (.refl : _ ≃g _) eG).1 (hp2K2.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_2K2_P3K2)))
      · exfalso
        rw [← hK3_eq] at eG
        exact not_sub_P3_3K2 hn6 ((subIso (.refl : _ ≃g _) eH).1 (hpP3.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_P3_K3)))
      · exfalso
        rw [← hK13_eq] at eG; rw [← hK3_eq] at eH
        have h3G := (extensions_iso_iff eG 3).2 (ext_exist_K13_3 hn)
        exact ext_not_K3_3 hn ((extensions_iso_iff eH 3).1 ((hexts 3).1 h3G))
      · exact ⟨eG.trans eH.symm⟩
      · exfalso
        rw [← hK13_eq] at eG; rw [← hP4_eq] at eH
        exact not_sub_2K2_K13 hn ((subIso (.refl : _ ≃g _) eG).1 (hp2K2.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_2K2_P4)))
      · exfalso
        rw [← hK13_eq] at eG; rw [← hP3K2_eq] at eH
        exact not_sub_2K2_K13 hn ((subIso (.refl : _ ≃g _) eG).1 (hp2K2.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_2K2_P3K2)))
      · exfalso
        rw [← hK13_eq] at eG
        exact not_sub_P3_3K2 hn6 ((subIso (.refl : _ ≃g _) eH).1 (hpP3.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_P3_K13)))
      · exfalso
        rw [← hP4_eq] at eG; rw [← hK3_eq] at eH
        exact not_sub_2K2_K3 hn ((subIso (.refl : _ ≃g _) eH).1 (hp2K2.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_2K2_P4)))
      · exfalso
        rw [← hP4_eq] at eG; rw [← hK13_eq] at eH
        exact not_sub_2K2_K13 hn ((subIso (.refl : _ ≃g _) eH).1 (hp2K2.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_2K2_P4)))
      · exact ⟨eG.trans eH.symm⟩
      · exfalso
        have h6H := (extensions_iso_iff eH 6).2 (ext_exist_P3K2_6 hn6)
        exact ext_not_P4_6 hn6 ((extensions_iso_iff eG 6).1 ((hexts 6).2 h6H))
      · exfalso
        rw [← hP4_eq] at eG
        exact not_sub_P3_3K2 hn6 ((subIso (.refl : _ ≃g _) eH).1 (hpP3.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_P3_P4)))
      · exfalso
        rw [← hP3K2_eq] at eG; rw [← hK3_eq] at eH
        exact not_sub_2K2_K3 hn ((subIso (.refl : _ ≃g _) eH).1 (hp2K2.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_2K2_P3K2)))
      · exfalso
        rw [← hP3K2_eq] at eG; rw [← hK13_eq] at eH
        exact not_sub_2K2_K13 hn ((subIso (.refl : _ ≃g _) eH).1 (hp2K2.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_2K2_P3K2)))
      · exfalso
        have h6G := (extensions_iso_iff eG 6).2 (ext_exist_P3K2_6 hn6)
        exact ext_not_P4_6 hn6 ((extensions_iso_iff eH 6).1 ((hexts 6).1 h6G))
      · exact ⟨eG.trans eH.symm⟩
      · exfalso
        rw [← hP3K2_eq] at eG
        exact not_sub_P3_3K2 hn6 ((subIso (.refl : _ ≃g _) eH).1 (hpP3.1 ((subIso (.refl : _ ≃g _) eG).2 hsub_P3_P3K2)))
      · exfalso
        rw [← hK3_eq] at eH
        exact not_sub_P3_3K2 hn6 ((subIso (.refl : _ ≃g _) eG).1 (hpP3.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_P3_K3)))
      · exfalso
        rw [← hK13_eq] at eH
        exact not_sub_P3_3K2 hn6 ((subIso (.refl : _ ≃g _) eG).1 (hpP3.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_P3_K13)))
      · exfalso
        rw [← hP4_eq] at eH
        exact not_sub_P3_3K2 hn6 ((subIso (.refl : _ ≃g _) eG).1 (hpP3.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_P3_P4)))
      · exfalso
        rw [← hP3K2_eq] at eH
        exact not_sub_P3_3K2 hn6 ((subIso (.refl : _ ≃g _) eG).1 (hpP3.2 ((subIso (.refl : _ ≃g _) eH).2 hsub_P3_P3K2)))
      · exact ⟨eG.trans eH.symm⟩

end OMA.P_mo_153208_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mo_153208_R1_H2_R2.H1 :=
  OMA.P_mo_153208_R1_H2_R2_H1.main_proof

