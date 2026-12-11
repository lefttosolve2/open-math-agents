import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R3

/-!
We prove the universal-vertex case by labeling nonincident edges first, then
labeling the edges of the spanning star in the order of the partial vertex
sums. Comparing the center with another vertex pairs their edges at common
neighbors. The remaining cases have one or two nonneighbors at the chosen
vertex.

The high-degree case and the labeling construction are from Zelealem B. Yilma,
*Antimagic Properties of Graphs with Large Maximum Degree*, Journal of Graph
Theory 72 (2013), 367–373, doi:10.1002/jgt.21664.
-/

namespace OMA.R_hartsfield_ringel_antimagic_conjecture_R3_H1_R1

open SimpleGraph OMA.S_hartsfield_ringel_antimagic_conjecture

private theorem ranked {α β : Type} [LinearOrder β] (S : Finset α) (key : α → β)
    (hk : Function.Injective key) :
    ∃ rank : S ≃ Fin S.card, ∀ a b : S, key a < key b → rank a < rank b := by
  classical
  let T := S.image key
  let e : S ≃ T := Equiv.ofBijective (fun a => ⟨key a, Finset.mem_image_of_mem _ a.property⟩)
    ⟨fun a b he => Subtype.ext (hk (congrArg Subtype.val he)), by
      rintro ⟨b, hb⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨⟨a, ha⟩, rfl⟩⟩
  have hcard : T.card = S.card := Finset.card_image_of_injective S hk
  let o := T.orderIsoOfFin hcard
  exact ⟨e.trans o.symm.toEquiv, fun a b hab => o.symm.strictMono hab⟩

private theorem incidence_as_neighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.incidenceFinset v = (G.neighborFinset v).map (Sym2.mkEmbedding v) := by
  ext e
  refine Sym2.inductionOn e ?_
  intro a b
  simp only [mem_incidenceFinset, mk'_mem_incidenceSet_iff, Finset.mem_map,
    mem_neighborFinset, Sym2.mkEmbedding_apply]
  constructor
  · rintro ⟨h, rfl | rfl⟩
    · exact ⟨b, h, rfl⟩
    · exact ⟨a, h.symm, Sym2.eq_swap⟩
  · rintro ⟨w, h, he⟩
    have he' : (v, w) = (a, b) ∨ (v, w) = (b, a) := Sym2.mk_eq_mk_iff.mp he
    rcases he' with he' | he' <;> cases he'
    · exact ⟨h, Or.inl rfl⟩
    · exact ⟨h.symm, Or.inr rfl⟩

private theorem universal_antimagic {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n) (hc : G.IsUniversal c)
    (hne : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)))) : Antimagic G := by
  classical
  let S := G.neighborFinset c
  let E := G.edgeFinset \ G.incidenceFinset c
  let k := Fintype.equivFin E
  let low (e : Sym2 (Fin n)) : ℕ := if he : e ∈ E then (k ⟨e, he⟩).val + 1 else 0
  let W (v : Fin n) := ∑ e ∈ G.incidenceFinset v, low e
  let key (v : Fin n) : ℕ ×ₗ Fin n := toLex (W v, v)
  have key_inj : Function.Injective key := fun _ _ eq => congrArg (fun p => (ofLex p).2) eq
  obtain ⟨rank, rank_lt⟩ := ranked S key key_inj
  let star := G.incidenceFinset c
  have hs : star = S.map (Sym2.mkEmbedding c) := incidence_as_neighbors G c
  let mapStar : S ≃ star := Equiv.ofBijective
    (fun v => ⟨s(c, v.val), hs.symm ▸ Finset.mem_map.mpr ⟨v.val, v.property, rfl⟩⟩)
    ⟨fun a b he => Subtype.ext ((Sym2.mkEmbedding c).injective (congrArg Subtype.val he)), by
      rintro ⟨e, he⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hs ▸ he)
      exact ⟨⟨v, hv⟩, rfl⟩⟩
  have star_val (v : S) : (mapStar v).val = s(c, v.val) := rfl
  let label (e : Sym2 (Fin n)) : ℕ := if he : e ∈ star then
      E.card + (rank (mapStar.symm ⟨e, he⟩)).val + 1 else low e
  have star_label {v : Fin n} (hv : v ∈ S) :
      label s(c, v) = E.card + (rank ⟨v, hv⟩).val + 1 := by
    let x : S := ⟨v, hv⟩
    have he : (mapStar x).val ∈ star := (mapStar x).property
    have eq : (mapStar x : Sym2 (Fin n)) = s(c, v) := star_val x
    have hmem : s(c, v) ∈ star := eq ▸ he
    rw [show label s(c, v) = E.card + (rank (mapStar.symm ⟨s(c, v), hmem⟩)).val + 1 from
      dif_pos hmem]
    rw [show (⟨s(c, v), hmem⟩ : star) = mapStar x from Subtype.ext eq.symm,
      mapStar.symm_apply_apply]
  have partition : E.card + S.card = G.edgeFinset.card := by
    have h := Finset.card_sdiff_add_card_eq_card (G.incidenceFinset_subset (v := c))
    simpa only [E, star, hs, Finset.card_map] using h
  have low_val (e : Sym2 (Fin n)) (he : e ∈ E) : low e = (k ⟨e, he⟩).val + 1 := dif_pos he
  have low_le (e : Sym2 (Fin n)) : low e ≤ E.card := by
    by_cases he : e ∈ E
    · rw [low_val e he]
      have h := (k ⟨e, he⟩).isLt
      simpa using h
    · simp [low, he]
  have star_pos {v : Fin n} (hv : v ∈ S) : E.card < label s(c, v) := by
    rw [star_label hv]
    omega
  have off_label {e : Sym2 (Fin n)} (he : e ∉ star) : label e = low e := dif_neg he
  refine ⟨label, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    have he' : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
    by_cases h : e ∈ star
    · have hlt := (rank (mapStar.symm ⟨e, h⟩)).isLt
      change 1 ≤ label e ∧ label e ≤ G.edgeFinset.card
      rw [show label e = E.card + (rank (mapStar.symm ⟨e, h⟩)).val + 1 from dif_pos h]
      omega
    · have hoff : e ∈ E := Finset.mem_sdiff.mpr ⟨he', h⟩
      change 1 ≤ label e ∧ label e ≤ G.edgeFinset.card
      rw [off_label h, low_val e hoff]
      have hlt : (k ⟨e, hoff⟩).val < E.card := by simpa using (k ⟨e, hoff⟩).isLt
      omega
  · intro e he f hf eq
    have he' : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
    have hf' : f ∈ G.edgeFinset := mem_edgeFinset.mpr hf
    by_cases a : e ∈ star <;> by_cases b : f ∈ star
    · simp only [label, dif_pos a, dif_pos b] at eq
      have heq : rank (mapStar.symm ⟨e, a⟩) = rank (mapStar.symm ⟨f, b⟩) := Fin.ext (by omega)
      exact congrArg Subtype.val (mapStar.symm.injective (rank.injective heq))
    · have h := low_le f
      simp only [label, dif_pos a, dif_neg b] at eq
      omega
    · have h := low_le e
      simp only [label, dif_neg a, dif_pos b] at eq
      omega
    · have h1 : e ∈ E := Finset.mem_sdiff.mpr ⟨he', a⟩
      have h2 : f ∈ E := Finset.mem_sdiff.mpr ⟨hf', b⟩
      rw [off_label a, off_label b, low_val e h1, low_val f h2] at eq
      have heq : k ⟨e, h1⟩ = k ⟨f, h2⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (k.injective heq)
  · intro j hj
    change 1 ≤ j ∧ j ≤ G.edgeFinset.card at hj
    by_cases h : j ≤ E.card
    · let i : Fin (Fintype.card E) := ⟨j - 1, by rw [Fintype.card_coe]; omega⟩
      let e := k.symm i
      obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp e.property
      refine ⟨e.val, mem_edgeFinset.mp he, ?_⟩
      rw [off_label hn, low_val e.val e.property, k.apply_symm_apply]
      change j - 1 + 1 = j
      omega
    · let i : Fin S.card := ⟨j - E.card - 1, by omega⟩
      let v := rank.symm i
      let e := mapStar v
      have he := G.incidenceFinset_subset (v := c) e.property
      refine ⟨e.val, mem_edgeFinset.mp he, ?_⟩
      rw [star_val v, star_label v.property]
      change E.card + (rank (rank.symm i)).val + 1 = j
      rw [rank.apply_symm_apply]
      change E.card + (j - E.card - 1) + 1 = j
      omega
  let total (v : Fin n) := ∑ e ∈ G.incidenceFinset v, label e
  have sum_neighbors (v : Fin n) (f : Sym2 (Fin n) → ℕ) :
      ∑ e ∈ G.incidenceFinset v, f e = ∑ w ∈ G.neighborFinset v, f s(v, w) := by
    rw [incidence_as_neighbors G v, Finset.sum_map]
    rfl
  have spoke (v : Fin n) (hv : v ≠ c) : v ∈ S :=
    (G.mem_neighborFinset c v).mpr (hc hv.symm)
  have no_star {v w : Fin n} (hv : v ≠ c) (hw : w ≠ c) : s(v, w) ∉ star := by
    simp [star, mk'_mem_incidenceSet_iff, Ne.symm hv, Ne.symm hw]
  have spoke_mem (v : Fin n) (hv : v ≠ c) : c ∈ G.neighborFinset v :=
    (G.mem_neighborFinset v c).mpr (hc hv.symm).symm
  have outer_total (v : Fin n) (hv : v ≠ c) : total v = W v + label s(c, v) := by
    unfold total W
    rw [sum_neighbors, sum_neighbors]
    rw [← Finset.sum_erase_add _ (fun w => label s(v, w)) (spoke_mem v hv)]
    rw [← Finset.sum_erase_add _ (fun w => low s(v, w)) (spoke_mem v hv)]
    have hzero : low s(v, c) = 0 := by
      have he := (mapStar ⟨v, spoke v hv⟩).property
      rw [star_val] at he
      rw [Sym2.eq_swap] at he
      exact dif_neg (fun h => (Finset.mem_sdiff.mp h).2 he)
    have heq : (∑ w ∈ (G.neighborFinset v).erase c, label s(v, w)) =
        ∑ w ∈ (G.neighborFinset v).erase c, low s(v, w) := by
      exact Finset.sum_congr rfl fun w hw => off_label (no_star hv (Finset.mem_erase.mp hw).1)
    rw [hzero, Nat.add_zero, heq, Sym2.eq_swap]
  have ctr_gt (v : Fin n) (hv : v ≠ c) : total v < total c := by
    rw [outer_total v hv]
    unfold total W
    rw [sum_neighbors, sum_neighbors]
    rw [← Finset.sum_erase_add _ _ (spoke_mem v hv),
      ← Finset.sum_erase_add _ _ (spoke v hv)]
    have hzero : low s(v, c) = 0 := by
      have he := (mapStar ⟨v, spoke v hv⟩).property
      rw [star_val] at he
      rw [Sym2.eq_swap] at he
      exact dif_neg (fun h => (Finset.mem_sdiff.mp h).2 he)
    rw [hzero, Nat.add_zero]
    apply Nat.add_lt_add_right
    let A := (G.neighborFinset v).erase c
    let B := (G.neighborFinset c).erase v
    have sub : A ⊆ B := by
      intro w hw
      obtain ⟨hwc, hwv⟩ := Finset.mem_erase.mp hw
      exact Finset.mem_erase.mpr ⟨fun eq => G.notMem_neighborFinset_self v (eq ▸ hwv), spoke w hwc⟩
    have comp (w : Fin n) (hw : w ∈ A) : low s(v, w) < label s(c, w) :=
      (low_le _).trans_lt (star_pos (spoke w (Finset.mem_erase.mp hw).1))
    by_cases hA : A.Nonempty
    · exact (Finset.sum_lt_sum_of_nonempty hA comp).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    · have eA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      have hn : 3 ≤ n := by
        by_contra! h
        have hcard : 2 ≤ Fintype.card (Fin n) := Fintype.one_lt_card_iff_nontrivial.mpr
          ⟨⟨v, c, hv⟩⟩
        rw [Fintype.card_fin] at hcard
        obtain rfl : n = 2 := by omega
        have top : G = ⊤ := by
          apply eq_top_iff_forall_ne_adj.mpr
          intro i j hij
          fin_cases c <;> fin_cases i <;> fin_cases j <;> first
          | exact (hij rfl).elim
          | exact hc (by decide)
          | exact (hc (by decide)).symm
        apply hne
        rw [top]
        exact ⟨SimpleGraph.Iso.refl⟩
      have cardB : B.card = n - 2 := by
        dsimp [B]
        rw [show G.neighborFinset c = Finset.univ.erase c from (G.neighborFinset_eq_erase_univ c).mpr hc]
        rw [Finset.card_erase_of_mem (by simp [hv]), Finset.card_erase_of_mem (Finset.mem_univ c)]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hpos : 0 < label s(c, w) := (Nat.zero_le _).trans_lt (star_pos (Finset.mem_erase.mp hw).2)
      change (∑ w ∈ A, low s(v, w)) < ∑ w ∈ B, label s(c, w)
      rw [eA, Finset.sum_empty]
      exact hpos.trans_le (Finset.single_le_sum (f := fun w => label s(c, w)) (fun _ _ => Nat.zero_le _) hw)
  intro u v huv
  change total u ≠ total v
  by_cases hu : u = c
  · subst u
    exact (ctr_gt v huv.symm).ne.symm
  by_cases hv : v = c
  · subst v
    exact (ctr_gt u huv).ne
  rw [outer_total u hu, outer_total v hv, star_label (spoke u hu), star_label (spoke v hv)]
  have hk : key u ≠ key v := fun eq => huv (key_inj eq)
  rcases lt_or_gt_of_ne hk with h | h
  · have hW : W u ≤ W v := by
      rcases Prod.Lex.toLex_lt_toLex.mp h with h' | ⟨h', _⟩ <;> omega
    have hr := rank_lt ⟨u, spoke u hu⟩ ⟨v, spoke v hv⟩ h
    change (rank ⟨u, spoke u hu⟩).val < (rank ⟨v, spoke v hv⟩).val at hr
    omega
  · have hW : W v ≤ W u := by
      rcases Prod.Lex.toLex_lt_toLex.mp h with h' | ⟨h', _⟩ <;> omega
    have hr := rank_lt ⟨v, spoke v hv⟩ ⟨u, spoke u hu⟩ h
    change (rank ⟨v, spoke v hv⟩).val < (rank ⟨u, spoke u hu⟩).val at hr
    omega

/-- Labeling a connected graph with exactly one nonneighbor at the center. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n),
    G.Connected → ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
      G.degree c + 2 = n → Antimagic G

/-- Labeling a connected graph with exactly two nonneighbors at the center. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n),
    G.Connected → ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
      G.degree c + 3 = n → Antimagic G

theorem main : H1 → H2 → OMA.R_hartsfield_ringel_antimagic_conjecture_R3.H1 := by
  intro one two n G _ hG hne ⟨c, hc⟩
  have hlt := G.degree_lt_card_verts c
  rw [Fintype.card_fin] at hlt
  by_cases h : G.degree c + 1 = n
  · apply universal_antimagic G c _ hne
    apply (G.degree_eq_card_sub_one c).mp
    rw [Fintype.card_fin]
    omega
  by_cases h' : G.degree c + 2 = n
  · exact one n G c hG hne h'
  · exact two n G c hG hne (by omega)

end OMA.R_hartsfield_ringel_antimagic_conjecture_R3_H1_R1
