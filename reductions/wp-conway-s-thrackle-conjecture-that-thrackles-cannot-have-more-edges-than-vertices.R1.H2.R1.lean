import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1

-- Reduction wp-conway-s-thrackle-conjecture-that-thrackles-cannot-have-more-edges-than-vertices.R1.H2.R1 of step wp-conway-s-thrackle-conjecture-that-thrackles-cannot-have-more-edges-than-vertices.R1.H2
-- Credit: @Matrikzin
-- uses note #565147

namespace OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1

open OMA.S_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected → IsThrackle G → G.edgeSet.ncard = n + 1 →
    ¬ ∃ u : Fin n, (G.neighborSet u).ncard = 4 ∧
      ∀ v : Fin n, v ≠ u → (G.neighborSet v).ncard = 2

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected → IsThrackle G → G.edgeSet.ncard = n + 1 →
    ¬ ∃ u w : Fin n, u ≠ w ∧ (G.neighborSet u).ncard = 3 ∧ (G.neighborSet w).ncard = 3 ∧
      ∀ v : Fin n, v ≠ u → v ≠ w → (G.neighborSet v).ncard = 2

lemma isThrackle_mono {V : Type} {G' G : SimpleGraph V} (hle : G' ≤ G) (hT : IsThrackle G) :
    IsThrackle G' := by
  obtain ⟨pos, curve, hpos, harc, havoids, hmeet, hcross⟩ := hT
  have hsub : G'.edgeSet ⊆ G.edgeSet := by
    intro e he
    induction e using Sym2.ind
    exact hle he
  refine ⟨pos, curve, hpos, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact harc u v (hle huv)
  · intro u v huv w hw
    exact havoids u v (hle huv) w hw
  · intro e he f hf hne w hwe hwf
    exact hmeet e (hsub he) f (hsub hf) hne w hwe hwf
  · intro e he f hf hdisj
    exact hcross e (hsub he) f (hsub hf) hdisj

lemma isThrackle_comap {V W : Type} {G : SimpleGraph W} (f : V ↪ W) (hT : IsThrackle G) :
    IsThrackle (G.comap f) := by
  obtain ⟨pos, curve, hpos, harc, havoids, hmeet, hcross⟩ := hT
  have liftEdge : ∀ e : Sym2 V, e ∈ (G.comap f).edgeSet → Sym2.map f e ∈ G.edgeSet := by
    intro e he
    induction e using Sym2.ind
    exact he
  refine ⟨pos ∘ f, curve ∘ Sym2.map f, hpos.comp f.injective, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    change IsArcBetween (curve (Sym2.map f s(u, v))) (pos (f u)) (pos (f v))
    rw [Sym2.map_pair_eq]
    exact harc (f u) (f v) huv
  · intro u v huv w hw
    change pos (f w) ∈ curve (Sym2.map f s(u, v)) at hw
    rw [Sym2.map_pair_eq] at hw
    exact (havoids (f u) (f v) huv (f w) hw).imp (fun h => f.injective h) (fun h => f.injective h)
  · intro e he e' he' hne w hwe hwe'
    exact hmeet (Sym2.map f e) (liftEdge e he) (Sym2.map f e') (liftEdge e' he')
      (f.sym2Map.injective.ne hne) (f w)
      (Sym2.mem_map.mpr ⟨w, hwe, rfl⟩) (Sym2.mem_map.mpr ⟨w, hwe', rfl⟩)
  · intro e he e' he' hdisj
    apply hcross (Sym2.map f e) (liftEdge e he) (Sym2.map f e') (liftEdge e' he')
    intro z hze hze'
    obtain ⟨w, hwe, rfl⟩ := Sym2.mem_map.mp hze
    obtain ⟨w', hwe', hw'⟩ := Sym2.mem_map.mp hze'
    exact hdisj w hwe (f.injective hw'.symm ▸ hwe')

lemma image_sym2Map_comap_edgeSet {V W : Type} (G : SimpleGraph W) (f : V ↪ W) :
    f.sym2Map '' (G.comap f).edgeSet = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ Set.range f} := by
  ext e
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      change f.sym2Map s(u, v) ∈ {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ Set.range f}
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_pair_eq, Set.mem_setOf_eq,
        SimpleGraph.mem_edgeSet, Sym2.mem_iff]
      refine ⟨he₀, ?_⟩
      rintro x (rfl | rfl)
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
  · intro he
    rcases he with ⟨heG, hrange⟩
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨u, rfl⟩ := hrange a (Sym2.mem_mk_left a b)
      obtain ⟨v, rfl⟩ := hrange b (Sym2.mem_mk_right (f u) b)
      refine ⟨s(u, v), heG, ?_⟩
      simp [Function.Embedding.sym2Map_apply]

lemma ncard_comap_edgeSet {V W : Type} [Finite W] (G : SimpleGraph W) (f : V ↪ W) :
    (G.comap f).edgeSet.ncard = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ Set.range f}.ncard := by
  rw [← image_sym2Map_comap_edgeSet G f, Set.ncard_image_of_injective _ f.sym2Map.injective]

lemma exists_thrackle_ncard_eq_succ {n : ℕ} :
    ∀ k : ℕ, ∀ G : SimpleGraph (Fin n),
      IsThrackle G → G.edgeSet.ncard = n + 1 + k →
      ∃ G' : SimpleGraph (Fin n), IsThrackle G' ∧ G'.edgeSet.ncard = n + 1
  | 0, G, hT, hcard => ⟨G, hT, by omega⟩
  | k + 1, G, hT, hcard => by
    have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e₀, he₀⟩ := hne
    let G₁ : SimpleGraph (Fin n) := G.deleteEdges ({e₀} : Set (Sym2 (Fin n)))
    have hT₁ : IsThrackle G₁ := isThrackle_mono (G.deleteEdges_le _) hT
    have hcard₁ : G₁.edgeSet.ncard = n + 1 + k := by
      have hed : G₁.edgeSet = G.edgeSet \ {e₀} := G.edgeSet_deleteEdges {e₀}
      rw [hed, Set.ncard_sdiff_singleton_of_mem he₀]
      omega
    exact exists_thrackle_ncard_eq_succ k G₁ hT₁ hcard₁

lemma classify_excess_two {n : ℕ} (d : Fin n → ℕ)
    (hd : ∀ v : Fin n, 2 ≤ d v) (hsum : ∑ v : Fin n, d v = 2 * n + 2) :
    (∃ u : Fin n, d u = 4 ∧ ∀ v : Fin n, v ≠ u → d v = 2) ∨
    (∃ u w : Fin n, u ≠ w ∧ d u = 3 ∧ d w = 3 ∧
      ∀ v : Fin n, v ≠ u → v ≠ w → d v = 2) := by
  have hadd : (∑ v : Fin n, (d v - 2)) + n * 2 = ∑ v : Fin n, d v := by
    have h1 : ∑ v : Fin n, ((d v - 2) + 2) = ∑ v : Fin n, d v :=
      Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hd v))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    exact h1
  have hex : ∑ v : Fin n, (d v - 2) = 2 := by omega
  by_cases hbig : ∃ u : Fin n, 4 ≤ d u
  · left
    obtain ⟨u, hu⟩ := hbig
    have hdu_le : d u - 2 ≤ ∑ x : Fin n, (d x - 2) :=
      Finset.single_le_sum (f := fun x => d x - 2) (fun x _ => Nat.zero_le _) (Finset.mem_univ u)
    have hdu : d u = 4 := by omega
    refine ⟨u, hdu, ?_⟩
    intro v hvu
    have hpair : ∑ x ∈ ({u, v} : Finset (Fin n)), (d x - 2) ≤ ∑ x : Fin n, (d x - 2) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hvu.symm] at hpair
    have hdv := hd v
    omega
  · right
    push_neg at hbig
    let S : Finset (Fin n) := Finset.univ.filter (fun v => d v = 3)
    have hcard : S.card = 2 := by
      have hc : ∑ v : Fin n, (d v - 2) = S.card := by
        have hite : ∀ v : Fin n, d v - 2 = if d v = 3 then 1 else 0 := by
          intro v
          have := hd v
          have := hbig v
          split_ifs <;> omega
        simp_rw [hite]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    obtain ⟨u, w, huw, hS⟩ := Finset.card_eq_two.mp hcard
    have hu_mem : u ∈ S := by rw [hS]; simp
    have hw_mem : w ∈ S := by rw [hS]; simp
    refine ⟨u, w, huw, (Finset.mem_filter.mp hu_mem).2, (Finset.mem_filter.mp hw_mem).2, ?_⟩
    intro v hvu hvw
    have hv_not : v ∉ S := by
      rw [hS]
      simp [hvu, hvw]
    have hv_ne3 : d v ≠ 3 := fun h3 => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3⟩)
    have := hd v
    have := hbig v
    omega

lemma no_fin_counterexample (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, ¬ ∃ G : SimpleGraph (Fin n), IsThrackle G ∧ n < G.edgeSet.ncard := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨G₀, hT₀, hgt₀⟩
    obtain ⟨G, hT, hcard⟩ :=
      exists_thrackle_ncard_eq_succ (G₀.edgeSet.ncard - (n + 1)) G₀ hT₀ (by omega)
    classical
    have hn_pos : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      have hemp : G.edgeSet = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ a _ => exact Fin.elim0 a
      rw [hemp, Set.ncard_empty] at hcard
      omega
    have hdeg_eq : ∀ v : Fin n, (G.neighborSet v).ncard = G.degree v := by
      intro v
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree]
    have hedge_eq : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    have hmin_deg : ∀ v : Fin n, 2 ≤ G.degree v := by
      intro v₀
      by_contra hlt
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let emb : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb v₀
      let G' : SimpleGraph (Fin m) := G.comap emb
      have hT' : IsThrackle G' := isThrackle_comap emb hT
      have hset : {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ Set.range emb} = G.edgeSet \ G.incidenceSet v₀ := by
        ext e
        constructor
        · rintro ⟨he, hall⟩
          refine ⟨he, fun hv₀ => ?_⟩
          have hv₀_mem : v₀ ∈ e := hv₀.2
          obtain ⟨y, hy⟩ := hall v₀ hv₀_mem
          exact Fin.succAbove_ne v₀ y hy
        · rintro ⟨he, hnot⟩
          refine ⟨he, fun x hx => ?_⟩
          have hxv : x ≠ v₀ := fun h => hnot ⟨he, h ▸ hx⟩
          exact Fin.exists_succAbove_eq hxv
      have hdiff_coe :
          G.edgeSet \ G.incidenceSet v₀ =
            ((G.edgeFinset \ G.incidenceFinset v₀ : Finset (Sym2 (Fin (m + 1)))) :
              Set (Sym2 (Fin (m + 1)))) := by
        rw [Finset.coe_sdiff, G.coe_edgeFinset, G.coe_incidenceFinset]
      have hdiff_card : (G.edgeSet \ G.incidenceSet v₀).ncard + G.degree v₀ = G.edgeSet.ncard := by
        rw [hdiff_coe, Set.ncard_coe_finset, hedge_eq, ← G.card_incidenceFinset_eq_degree v₀]
        exact Finset.card_sdiff_add_card_eq_card (G.incidenceFinset_subset v₀)
      have hcard' : G'.edgeSet.ncard + G.degree v₀ = m + 2 := by
        rw [ncard_comap_edgeSet G emb, hset]
        omega
      have hm_lt : m < G'.edgeSet.ncard := by omega
      exact ih m (Nat.lt_succ_self m) ⟨G', hT', hm_lt⟩
    have hconn : G.Connected := by
      letI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      refine ⟨?_⟩
      intro u w
      by_contra hnr
      let S : Finset (Fin n) := Finset.univ.filter (fun x => G.Reachable u x)
      let T : Finset (Fin n) := Finset.univ.filter (fun x => ¬ G.Reachable u x)
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
      have hwT : w ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnr⟩
      have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
      have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨w, hwT⟩
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro x hxS hxT
        exact (Finset.mem_filter.mp hxT).2 (Finset.mem_filter.mp hxS).2
      have hunion : S ∪ T = Finset.univ := by
        ext x
        simp only [Finset.mem_union, S, T, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em (G.Reachable u x)
      have hsum_ST : S.card + T.card = n := by
        have hc := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
        exact hc.symm
      let eS : Fin S.card ≃ {x // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let embS : Fin S.card ↪ Fin n := eS.toEmbedding.trans (Function.Embedding.subtype _)
      let eT : Fin T.card ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
      let embT : Fin T.card ↪ Fin n := eT.toEmbedding.trans (Function.Embedding.subtype _)
      have hrS : Set.range embS = (S : Set (Fin n)) := by
        ext x
        simp only [embS, Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
          Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eS i).2, fun hx => ⟨eS.symm ⟨x, hx⟩, by simp⟩⟩
      have hrT : Set.range embT = (T : Set (Fin n)) := by
        ext x
        simp only [embT, Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
          Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eT i).2, fun hx => ⟨eT.symm ⟨x, hx⟩, by simp⟩⟩
      have hsub_edges :
          G.edgeSet ⊆
            {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ Set.range embS} ∪
            {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ Set.range embT} := by
        intro e he
        rw [hrS, hrT]
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := he
          by_cases ha : G.Reachable u a
          · left
            refine ⟨he, ?_⟩
            intro x hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ha⟩)
            · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ha.trans hadj.reachable⟩)
          · right
            refine ⟨he, ?_⟩
            intro x hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ha⟩)
            · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩)
              intro hb
              exact ha (hb.trans hadj.symm.reachable)
      have hleS : (G.comap embS).edgeSet.ncard ≤ S.card := by
        by_contra hgt
        exact ih S.card (by omega) ⟨G.comap embS, isThrackle_comap embS hT, by omega⟩
      have hleT : (G.comap embT).edgeSet.ncard ≤ T.card := by
        by_contra hgt
        exact ih T.card (by omega) ⟨G.comap embT, isThrackle_comap embT hT, by omega⟩
      have hub1 := Set.ncard_le_ncard hsub_edges (Set.toFinite _)
      have hub2 := Set.ncard_union_le
        {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ Set.range embS}
        {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ Set.range embT}
      rw [← ncard_comap_edgeSet G embS, ← ncard_comap_edgeSet G embT] at hub2
      omega
    have hsum_deg : ∑ v : Fin n, G.degree v = 2 * n + 2 := by
      rw [G.sum_degrees_eq_twice_card_edges, ← hedge_eq, hcard]
      ring
    rcases classify_excess_two (fun v => G.degree v) hmin_deg hsum_deg with
      ⟨u, hdu, hrest⟩ | ⟨u, w, huw, hdu, hdw, hrest⟩
    · exact h1 n G hconn hT hcard ⟨u, by rw [hdeg_eq]; exact hdu,
        fun v hv => by rw [hdeg_eq]; exact hrest v hv⟩
    · exact h2 n G hconn hT hcard ⟨u, w, huw, by rw [hdeg_eq]; exact hdu,
        by rw [hdeg_eq]; exact hdw, fun v hvu hvw => by rw [hdeg_eq]; exact hrest v hvu hvw⟩

theorem main :
    H1 → H2 →
    OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1.H2 := by
  intro h1 h2 V _ G hT _
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set n := Fintype.card V
  have hcardV : Nat.card V = n := Nat.card_eq_fintype_card
  rw [hcardV]
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin n) := G.comap e.toEmbedding
  have hT' : IsThrackle G' := isThrackle_comap e.toEmbedding hT
  have hcard_eq : G'.edgeSet.ncard = G.edgeSet.ncard := by
    rw [ncard_comap_edgeSet G e.toEmbedding]
    congr 1
    ext ed
    simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro _ x _
    exact ⟨e.symm x, by simp⟩
  rw [← hcard_eq]
  by_contra hgt
  exact no_fin_counterexample h1 h2 n ⟨G', hT', by omega⟩

end OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1
