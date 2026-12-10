import OMAReductions.R_arxiv_2503_08406_R1_H2_R1
import Mathlib

/-!
# The clique-dominated range for uniform triple systems

This is the clique-side implication of Péter Frankl's theorem for 3-uniform
families, *On the maximum number of edges in a hypergraph with given matching
number* (arXiv:1205.6847). It discharges the named dense-range step of the
Frankl–Wang resilient-hypergraph reduction (arXiv:2503.08406).
The host's step does not assume resilience.

The proof uses shifting, the trace on the first 3s+2 vertices, and three-block
averaging. The compression, trace-lifting, link, and cone estimates reuse
@andrewleber's public Erdős 1020 reduction R1.H2.R1.H2.R2. The induction base
uses the mathlib Erdős–Ko–Rado theorem. The host's range split is due to
@joe-salamy-2.

For a canonical matching leaving zero and a least spare, restrict to three
matching blocks and the two spare vertices. A local trace with four disjoint
edges, or an exchange improving the spare or either matching cost, is
impossible. A finite certificate branches on those exclusions. Its leaves
bound missing triples against present pairs by their number of incident
blocks. Each of the 2,800 ordered-vertex configurations is checked by kernel
reduction. The encoding tables below are data; completeness, the interpretation
of the bit masks, the geometric exclusions and the averaging are proved.
-/

/-- The finite matching predicate of the formal-conjectures hypergraph library. -/
def Finset.franklMatchingOfSize {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset V)).Pairwise Disjoint

section
/-! The compression, trace and cone lemmas below are adapted from @andrewleber,
OMA Erdős 1020, reduction R1.H2.R1.H2.R2. -/

namespace FranklCliqueRange.Compression

open Finset

variable {α : Type*} [DecidableEq α]

private theorem swap_edge {i j : α} (hij : i ≠ j) {e : Finset α}
    (hi : i ∈ e) (hj : j ∉ e) :
    e.map (Equiv.swap i j).toEmbedding = (e ⊔ {j}) \ {i} := by
  ext x
  rw [mem_map_equiv]
  by_cases hxi : x = i
  · subst x; simp [hj]
  by_cases hxj : x = j
  · subst x; simp [hi, hij.symm]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]

private theorem swap_fixes {i j : α} {e : Finset α} (hi : i ∉ e) (hj : j ∉ e) :
    e.map (Equiv.swap i j).toEmbedding = e := by
  ext x
  rw [mem_map_equiv]
  by_cases hxi : x = i
  · subst x; simp [hi, hj]
  by_cases hxj : x = j
  · subst x; simp [hi, hj]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- A matching in the shifted family pulls back by the identity or by a single
transposition of the whole matching. No uniformity hypothesis is required. -/
theorem matching_of_shift {F : Finset (Finset α)} {i j : α} (hij : i ≠ j) {k : ℕ}
    (hm : Finset.franklMatchingOfSize (UV.compression {i} {j} F) k) :
    Finset.franklMatchingOfSize F k := by
  classical
  obtain ⟨M, hM, hcard, hdis⟩ := hm
  by_cases hMF : M ⊆ F
  · exact ⟨M, hMF, hcard, hdis⟩
  obtain ⟨e, he, hef⟩ := Finset.not_subset.1 hMF
  have hie : i ∈ e := singleton_subset_iff.1 (UV.le_of_mem_compression_of_notMem (hM he) hef)
  have hje : j ∉ e := disjoint_singleton_left.1 (UV.disjoint_of_mem_compression_of_notMem (hM he) hef)
  let σ := (Equiv.swap i j).finsetCongr
  have hσ (s : Finset α) (hs : s ∈ M) : σ s ∈ F := by
    change s.map (Equiv.swap i j).toEmbedding ∈ F
    by_cases hse : s = e
    · subst s
      rw [swap_edge hij hie hje]
      exact UV.sup_sdiff_mem_of_mem_compression_of_notMem (hM he) hef
    have his : i ∉ s := fun hit => disjoint_left.1 (hdis hs he hse) hit hie
    by_cases hjs : j ∈ s
    · rw [Equiv.swap_comm i j, swap_edge hij.symm hjs his]
      exact UV.sup_sdiff_mem_of_mem_compression (hM hs)
        (singleton_subset_iff.2 hjs) (disjoint_singleton_left.2 his)
    · rw [swap_fixes his hjs]
      by_contra hsf
      exact his (singleton_subset_iff.1 (UV.le_of_mem_compression_of_notMem (hM hs) hsf))
  refine ⟨M.map σ.toEmbedding, ?_, (card_map _).trans hcard, ?_⟩
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hs
    exact hσ a ha
  · intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hs
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ht
    exact (Finset.disjoint_map _).2 (hdis ha hb fun hab => hst (congrArg σ hab))

private lemma compress_edge {i j : α} {e : Finset α} (hij : i ≠ j)
    (hi : i ∉ e) (hj : j ∈ e) :
    UV.compress {i} {j} e = insert i (e.erase j) := by
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.2 hi) (singleton_subset_iff.2 hj)]
  ext x
  by_cases he : x = i
  · subst x; simp [hij]
  · simp [he, and_comm]

private theorem shift_weight_lt {n : ℕ} {F : Finset (Finset (Fin n))} {i j : Fin n}
    (hij : i < j) (hchange : UV.compression {i} {j} F ≠ F) :
    (∑ e ∈ UV.compression {i} {j} F, ∑ v ∈ e, v.val) < (∑ e ∈ F, ∑ v ∈ e, v.val) := by
  classical
  let c := UV.compress ({i} : Finset _) {j}
  have split : {e ∈ F | c e ∈ F} ∪ {e ∈ F | c e ∉ F} = F := filter_union_filter_not_eq _ _
  have hmoved : {e ∈ F | c e ∉ F}.Nonempty := by
    contrapose! hchange
    unfold UV.compression
    change {e ∈ F | c e ∈ F} ∪ {e ∈ F.image c | e ∉ F} = F
    rw [filter_image, hchange, image_empty, union_empty]
    simpa only [hchange, union_empty] using split
  rw [UV.compression, sum_union UV.compress_disjoint]
  conv_rhs => rw [← split]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  apply sum_lt_sum_of_nonempty hmoved
  intro e he
  have hne : c e ≠ e := by
    intro hh
    apply (mem_filter.1 he).2
    rw [hh]
    exact (mem_filter.1 he).1
  have hh : Disjoint ({i} : Finset _) e ∧ ({j} : Finset _) ≤ e := by
    by_contra hh
    exact hne (if_neg hh)
  have hi := disjoint_singleton_left.1 hh.1
  have hj := singleton_subset_iff.1 hh.2
  rw [compress_edge hij.ne hi hj, sum_insert (fun h => hi (mem_erase.1 h).2)]
  have hsum := Finset.sum_erase_add e Fin.val hj
  have : i.val < j.val := hij
  omega

/-- An arbitrary uniform matching-free family can be replaced by a shifted
one on the same vertices with the same number of edges. -/
theorem shifted_model {n r k : ℕ} (F : Finset (Finset (Fin n)))
    (hs : (F : Set (Finset (Fin n))).Sized r) (hm : ¬F.franklMatchingOfSize k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧
      (G : Set (Finset (Fin n))).Sized r ∧ ¬G.franklMatchingOfSize k ∧ (∀ i j : Fin n, i < j → ∀ e ∈ G, j ∈ e → i ∉ e → insert i (e.erase j) ∈ G) := by
  classical
  by_cases hstable : ∀ i j : Fin n, i < j → UV.compression {i} {j} F = F
  · refine ⟨F, rfl, hs, hm, fun i j hij e he hj hi => ?_⟩
    have hx := UV.compress_mem_compression (u := ({i} : Finset _)) (v := {j}) he
    rwa [hstable i j hij, compress_edge hij.ne hi hj] at hx
  · push Not at hstable
    obtain ⟨i,j,hij,hd⟩ := hstable
    obtain ⟨G,hG,hGr,hGm,hGs⟩ := shifted_model (UV.compression {i} {j} F)
      (hs.uvCompression (show ({i} : Finset _).card = ({j} : Finset _).card by simp))
      (fun h => hm (matching_of_shift hij.ne h))
    exact ⟨G, hG.trans (UV.card_compression _ _ _), hGr, hGm, hGs⟩
termination_by (∑ e ∈ F, ∑ v ∈ e, v.val)
decreasing_by exact shift_weight_lt hij hd

private lemma mem_support {n k : ℕ} {a : Fin k → Finset (Fin n)} {v : Fin n} :
    v ∈ (univ.biUnion a) ↔ ∃ i, v ∈ a i := by simp

private lemma collision_bound {n r k : ℕ} {a : Fin k → Finset (Fin n)}
    (hsize : ∀ i, (a i).card = r) {i j : Fin k} (hij : i ≠ j) {v : Fin n}
    (hi : v ∈ a i) (hj : v ∈ a j) : ((univ.biUnion a)).card < r * k := by
  classical
  let b := Function.update a i ((a i).erase v)
  have hsub : (univ.biUnion a) ⊆ (univ.biUnion b) := by
    intro x hx
    obtain ⟨s, hs⟩ := mem_support.1 hx
    apply mem_support.2
    by_cases hsi : s = i
    · subst s
      by_cases hxv : x = v
      · exact ⟨j, by simpa [b, hij.symm, hxv] using hj⟩
      · exact ⟨i, by simpa [b, hxv] using hs⟩
    · exact ⟨s, by simpa [b, hsi] using hs⟩
  have hlt : (∑ s, (b s).card) < ∑ s : Fin k, r := by
    apply sum_lt_sum
    · intro s _
      by_cases hsi : s = i
      · subst s; simp [b, card_erase_of_mem hi, hsize]
      · simp [b, hsi, hsize]
    · exact ⟨i, mem_univ _, by simpa [b, ← hsize i] using card_erase_lt_of_mem hi⟩
  have h := (card_le_card hsub).trans (card_biUnion_le (s := univ) (t := b))
  exact h.trans_lt (by simpa [Nat.mul_comm] using hlt)

private lemma improve {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    {a : Fin k → Finset (Fin n)} (ha : ∀ i, a i ∈ F) (hr : ∀ i, (a i).card = r)
    (hsep : (∀ i j, i ≠ j → ∀ v ∈ a i, v ∈ a j → r*k-1 ≤ v.val)) {i j : Fin k} (hij : i ≠ j) {v : Fin n}
    (hi : v ∈ a i) (hj : v ∈ a j) :
    ∃ b : Fin k → Finset (Fin n), (∀ s, b s ∈ F) ∧ (∀ i j, i ≠ j → ∀ v ∈ b i, v ∈ b j → r*k-1 ≤ v.val) ∧
      ((univ.biUnion a)).card < ((univ.biUnion b)).card := by
  classical
  have hsmall := collision_bound hr hij hi hj
  have hlarge := hsep i j hij v hi hj
  have hnot : ¬Iic v ⊆ (univ.biUnion a) := by
    intro hsub
    have hcount := card_le_card hsub
    rw [Fin.card_Iic] at hcount
    omega
  obtain ⟨u, huv, hu⟩ := Finset.not_subset.1 hnot
  have hv : v ∈ (univ.biUnion a) := mem_support.2 ⟨i, hi⟩
  have huv' : u < v := lt_of_le_of_ne (mem_Iic.1 huv) (fun he => hu (he ▸ hv))
  have hau (s) : u ∉ a s := fun hh => hu (mem_support.2 ⟨s, hh⟩)
  let b := Function.update a i (insert u ((a i).erase v))
  have hback (s x) (hx : x ∈ b s) (hxu : x ≠ u) : x ∈ a s := by
    by_cases he : s = i
    · subst s
      exact (mem_erase.1 (show x ∈ (a i).erase v by simpa [b, hxu] using hx)).2
    · simpa [b, he] using hx
  have only (s) (hx : u ∈ b s) : s = i := by
    by_contra hsi
    exact hau s (by simpa [b, hsi] using hx)
  refine ⟨b, fun s => ?_, ?_, ?_⟩
  · by_cases he : s = i
    · subst s; simpa [b] using hs u v huv' (a i) (ha i) hi (hau i)
    · simpa [b, he] using ha s
  · intro s t hst x hxs hxt
    have hxu : x ≠ u := fun eh => by
      subst x
      exact hst ((only s hxs).trans (only t hxt).symm)
    exact hsep s t hst x (hback s x hxs hxu) (hback t x hxt hxu)
  · have hsub : insert u ((univ.biUnion a)) ⊆ (univ.biUnion b) := by
      intro x hx
      apply mem_support.2
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨i, by simp [b]⟩
      obtain ⟨s, hs'⟩ := mem_support.1 hx
      by_cases hsi : s = i
      · subst s
        by_cases hxv : x = v
        · exact ⟨j, by simpa [b, hij.symm, hxv] using hj⟩
        · exact ⟨i, by simp [b, hxv, hs']⟩
      · exact ⟨s, by simpa [b, hsi] using hs'⟩
    simpa [card_insert_of_notMem hu] using card_le_card hsub

/-- To detect a k-matching in a shifted r-uniform family, it suffices that the
k edges have pairwise disjoint traces on vertices 0 through rk−2. -/
theorem matching_of_separated {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r)
    (a : Fin k → Finset (Fin n)) (ha : ∀ i, a i ∈ F) (hsep : (∀ i j, i ≠ j → ∀ v ∈ a i, v ∈ a j → r*k-1 ≤ v.val)) :
    F.franklMatchingOfSize k := by
  classical
  let U := univ.filter fun b : Fin k → Finset (Fin n) => (∀ i, b i ∈ F) ∧ (∀ i j, i ≠ j → ∀ v ∈ b i, v ∈ b j → r*k-1 ≤ v.val)
  have hau : a ∈ U := mem_filter.2 ⟨mem_univ _, ha, hsep⟩
  obtain ⟨b, hb, hmax⟩ := exists_max_image U (fun b => ((univ.biUnion b)).card) ⟨a, hau⟩
  obtain ⟨hbF,hbSep⟩ := (mem_filter.1 hb).2
  have hdis : Pairwise (fun i j => Disjoint (b i) (b j)) := by
    intro i j hij
    rw [disjoint_left]
    intro x hxi hxj
    obtain ⟨c, hc, hcs, hlt⟩ := improve hs hbF (fun i => hsize (hbF i)) hbSep hij hxi hxj
    exact hlt.not_ge (hmax c (mem_filter.2 ⟨mem_univ _, hc, hcs⟩))
  have hinj : Function.Injective b := by
    intro i j he
    by_contra hij
    have hd : Disjoint (b i) (b j) := hdis hij
    rw [he, disjoint_self] at hd
    have hh := hsize (hbF j)
    simp [show b j = ∅ from hd] at hh
    omega
  refine ⟨univ.image b, ?_, by simp [card_image_of_injective _ hinj], ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    exact hbF i
  · intro s hs' t ht hst
    obtain ⟨i, _, rfl⟩ := mem_image.1 hs'
    obtain ⟨j, _, rfl⟩ := mem_image.1 ht
    exact hdis (fun he => hst (congrArg b he))

theorem indexed_matching {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hm : F.franklMatchingOfSize k) :
    ∃ a : Fin k → Finset (Fin n), (∀ i, a i ∈ F) ∧ Pairwise (fun i j => Disjoint (a i) (a j)) := by
  obtain ⟨M, hM, hcard, hdis⟩ := hm
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (↑M : Type) = k by simpa using hcard)).symm
  refine ⟨fun i => (e i).val, fun i => hM (e i).prop, fun i j hij => ?_⟩
  exact hdis (e i).prop (e j).prop (fun he => hij (e.injective (Subtype.ext he)))

theorem no_matching_traces {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r) (hm : ¬F.franklMatchingOfSize k)
    (w : Fin n) (hw : w.val = r*k-1) :
    ¬(F.image fun e => e ∩ Iio w).franklMatchingOfSize k := by
  intro ht
  obtain ⟨t, htF, hd⟩ := indexed_matching ht
  have hpre (i) := mem_image.1 (htF i)
  choose a ha hat using hpre
  apply hm (matching_of_separated hs hsize hr a ha ?_)
  intro i j hij v hi hj
  by_contra! hlow
  have hv : v ∈ Iio w := mem_Iio.2 (show v.val < w.val by omega)
  exact disjoint_left.1 (hd hij) (hat i ▸ mem_inter.2 ⟨hi, hv⟩) (hat j ▸ mem_inter.2 ⟨hj, hv⟩)

theorem trace_nonempty {n r k : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hr : 0 < r) (hm : ¬F.franklMatchingOfSize k)
    (w : Fin n) (hw : w.val = r*k-1) {e : Finset (Fin n)} (he : e ∈ F) :
    (e ∩ Iio w).Nonempty := by
  by_contra h0
  apply hm (matching_of_separated hs hsize hr (fun _ => e) (fun _ => he) ?_)
  intro _ _ _ v hv _
  by_contra! hlow
  exact h0 ⟨v, mem_inter.2 ⟨hv, mem_Iio.2 (show v.val < w.val by omega)⟩⟩

/-- Count the possible tails separately for every distinct trace. -/
theorem trace_weight {n r : ℕ} (F : Finset (Finset (Fin n)))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (B : Finset (Fin n)) :
    F.card ≤ ∑ t ∈ F.image (· ∩ B), (n - B.card).choose (r - t.card) := by
  classical
  conv_lhs => rw [card_eq_sum_card_image (· ∩ B) F]
  apply sum_le_sum
  intro t _
  let fiber := F.filter (fun e => e ∩ B = t)
  have hm : ∀ e ∈ fiber, e \ B ∈ Bᶜ.powersetCard (r - t.card) := by
    intro e he
    obtain ⟨heF, het⟩ := mem_filter.1 he
    apply mem_powersetCard.2
    refine ⟨fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, ?_⟩
    have hh := card_sdiff_add_card_inter e B
    rw [het, hsize heF] at hh
    omega
  have hinj : Set.InjOn (fun e => e \ B) (fiber : Set (Finset (Fin n))) := by
    intro e he f hf hef
    have hte := (mem_filter.1 he).2
    have htf := (mem_filter.1 hf).2
    change e \ B = f \ B at hef
    rw [← sdiff_union_inter e B, ← sdiff_union_inter f B, hef, hte, htf]
  calc
    fiber.card = (fiber.image fun e => e \ B).card := (card_image_of_injOn hinj).symm
    _ ≤ (Bᶜ.powersetCard (r - t.card)).card := card_le_card (image_subset_iff.2 hm)
    _ = _ := by simp [card_compl]

theorem link_bound {n r : ℕ} (F : Finset (Finset (Fin n)))
    (hs : (F : Set (Finset (Fin n))).Sized r) (v : Fin n) :
    (F.filter (fun e => v ∈ e)).card ≤ (n-1).choose (r-1) := by
  classical
  let B := (univ : Finset (Fin n)).erase v
  have hu : ∀ e ∈ F.filter (fun e => v ∈ e), e.erase v ∈ B.powersetCard (r-1) := by
    intro e he
    obtain ⟨heF, hv⟩ := mem_filter.1 he
    exact mem_powersetCard.2 ⟨fun x hx => mem_erase.2 ⟨(mem_erase.1 hx).1, mem_univ _⟩,
      (card_erase_of_mem hv).trans (by rw [hs heF])⟩
  have hi : Set.InjOn (fun e : Finset (Fin n) => e.erase v) (↑(F.filter fun e => v ∈ e) : Set _) := by
    intro e he f hf h
    exact (insert_erase (mem_filter.1 he).2).symm.trans
      ((congrArg (insert v) h).trans (insert_erase (mem_filter.1 hf).2))
  have hh := card_le_card_of_injOn (s := F.filter (fun e => v ∈ e))
    (t := B.powersetCard (r-1)) (fun e : Finset (Fin n) => e.erase v) (fun _ he => hu _ he) hi
  simpa [B] using hh

/-- Tracing a shifted family on an initial segment preserves shifts within that segment. -/
theorem trace_shift {n : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (w : Fin n) {t : Finset (Fin n)} (ht : t ∈ F.image (· ∩ Iio w))
    {i j : Fin n} (hi : i ∈ Iio w) (hij : i < j) (hj : j ∈ t) (hit : i ∉ t) :
    insert i (t.erase j) ∈ F.image (· ∩ Iio w) := by
  obtain ⟨e,he,rfl⟩ := mem_image.1 ht
  have hne : i ∉ e := fun h => hit (mem_inter.2 ⟨h,hi⟩)
  refine mem_image.2 ⟨_, hs i j hij e he (mem_inter.1 hj).1 hne, ?_⟩
  ext x
  by_cases hx : x = i
  · subst x; simp [hi]
  · simp [hx, and_assoc, and_left_comm, and_comm]

/-- Replacing an outside point by an inside point extends any trace of size below r. -/
theorem trace_extend {n r : ℕ} {F : Finset (Finset (Fin n))} (hs : (∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (w : Fin n)
    {t : Finset (Fin n)} (ht : t ∈ F.image (· ∩ Iio w)) (hsmall : t.card < r)
    {i : Fin n} (hi : i ∈ Iio w) (hit : i ∉ t) :
    insert i t ∈ F.image (· ∩ Iio w) := by
  obtain ⟨e,he,rfl⟩ := mem_image.1 ht
  have hne : i ∉ e := fun h => hit (mem_inter.2 ⟨h,hi⟩)
  have hsub : ¬e ⊆ Iio w := fun h => by
    rw [inter_eq_left.2 h, hsize he] at hsmall
    exact hsmall.false
  obtain ⟨j,hj,hjw⟩ := not_subset.1 hsub
  have hij : i < j := (mem_Iio.1 hi).trans_le (le_of_not_gt (fun h => hjw (mem_Iio.2 h)))
  refine mem_image.2 ⟨_, hs i j hij e he hj hne, ?_⟩
  ext x
  by_cases hx : x = i
  · subst x; simp [hi]
  by_cases hxj : x = j
  · subst x; simp [hx, hjw]
  · simp [hx, hxj]




private lemma choose_window_lower (q t d : ℕ) :
    q.choose (d+1) + t * q.choose d ≤ (q+t).choose (d+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ q t, Nat.choose_succ_succ' (q+t) d, Nat.succ_mul t]
    have h := Nat.choose_le_choose d (Nat.le_add_right q t)
    omega

private lemma choose_window_upper (q t d D : ℕ) (h : q+t ≤ D+1) :
    (q+t).choose (d+1) ≤ q.choose (d+1) + t * D.choose d := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : q+t ≤ D := by omega
    have ih' := ih (by omega)
    have hmono := Nat.choose_le_choose d ht
    rw [Nat.add_succ q t, Nat.choose_succ_succ' (q+t) d, Nat.succ_mul t]
    omega

/-- Among subsets of size d, each misses one of d+1 disjoint blocks of t vertices. -/
private lemma choose_cover_blocks (q t e : ℕ) (ht : (e+2)*t ≤ q+t) :
    (q+t).choose (e+1) ≤ (e+2) * q.choose (e+1) := by
  cases hD : q+t with
  | zero => simp
  | succ D =>
    have hw := choose_window_upper q t e D (by omega)
    rw [hD] at hw ht
    have hm := Nat.mul_le_mul_right (D.choose e) ht
    rw [Nat.add_one_mul_choose_eq] at hm
    have hw' := Nat.mul_le_mul_left (e+2) hw
    rw [Nat.mul_add, ← Nat.mul_assoc] at hw'
    have hsplit : (e+2) * (D+1).choose (e+1) =
        (e+1) * (D+1).choose (e+1) + (D+1).choose (e+1) := Nat.succ_mul _ _
    rw [hsplit] at hw'
    rw [Nat.mul_comm ((D+1).choose (e+1)) (e+1)] at hm
    omega

lemma choose_cone_arithmetic (r n k : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hn : r*k ≤ n) :
    max ((r*(k-1)-1).choose r) ((n-1).choose r - (n-k+1).choose r) +
      (n-1).choose (r-1) ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) := by
  obtain ⟨e,rfl⟩ : ∃ e, r = e+2 := ⟨r-2, by omega⟩
  obtain ⟨s,rfl⟩ : ∃ s, k = s+2 := ⟨k-2, by omega⟩
  have hnpos : 0 < n := by nlinarith
  obtain ⟨D,rfl⟩ : ∃ D, n = D+1 := ⟨n-1, by omega⟩
  let d := e+1
  let q := (e+2)*s + d
  let b := D-s
  have hsD : s+1 ≤ D := by nlinarith
  have hb : b+s = D := by dsimp [b]; omega
  have hrewrite : D+1-(s+2)+1 = b := by dsimp [b]; omega
  have hq : (e+2)*(s+2-1)-1 = q := by
    rw [show s+2-1 = s+1 by omega]
    dsimp [q,d]
    rw [Nat.mul_add]
    omega
  have hbig : (e+2)*(s+2)-1 = q+(e+2) := by
    dsimp [q,d]
    rw [Nat.mul_add]
    omega
  rw [hq, hbig, hrewrite, Nat.add_sub_cancel, show e+2-1 = d from rfl]
  have hbD : b ≤ D := by omega
  have hmon := Nat.choose_le_choose (e+2) hbD
  have hpas := Nat.choose_succ_succ' D d
  change (D+1).choose (e+2) = D.choose d + D.choose (e+2) at hpas
  by_cases hstar : q.choose (e+2) ≤ D.choose (e+2) - b.choose (e+2)
  · rw [max_eq_right hstar]
    apply le_max_of_le_right
    omega
  · rw [max_eq_left (by omega : D.choose (e+2) - b.choose (e+2) ≤ q.choose (e+2))]
    apply le_max_of_le_left
    have hratio : q.choose (e+2) = s * q.choose d := by
      have hx := Nat.choose_succ_right_eq q d
      have hqd : q-d = (e+2)*s := by dsimp [q]; omega
      rw [hqd] at hx
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < e+2)
      calc
        q.choose (e+2) * (e+2) = q.choose d * ((e+2)*s) := hx
        _ = s * q.choose d * (e+2) := by ac_rfl
    have hbq : b ≤ q := by
      by_contra! h
      have hm := Nat.mul_le_mul_left s (Nat.choose_le_choose d h.le)
      have hw := choose_window_lower b s d
      rw [hb] at hw
      change b.choose (e+2) + s * b.choose d ≤ D.choose (e+2) at hw
      omega
    have hlink : D.choose d ≤ (e+2)*q.choose d := by
      by_cases hsmall : D ≤ q
      · have hmono := Nat.choose_le_choose d hsmall
        exact hmono.trans (Nat.le_mul_of_pos_left _ (by omega))
      · have hsub : q+(D-q) = D := by omega
        have hts : D-q ≤ s := by omega
        have hm := Nat.mul_le_mul_left (e+1) hts
        have hqt : (e+2)*(D-q) ≤ q+(D-q) := by
          dsimp [q,d] at hm ⊢
          nlinarith only [hm, Nat.zero_le s, Nat.zero_le e]
        simpa only [hsub] using choose_cover_blocks q (D-q) e hqt
    exact (Nat.add_le_add_left hlink _).trans (choose_window_lower q (e+2) d)


end FranklCliqueRange.Compression
end


section
namespace FranklCliqueRange

abbrev poly (a b c x : ℤ) := a*x^2+b*x+c

abbrev quadOK (a b c : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ c ∧ (0 ≤ b ∨
    let k := (-b)/(2*a)
    0 ≤ poly a b c k ∧ 0 ≤ poly a b c (k+1) ∧
    2*a*k+b ≤ 0 ∧ 0 ≤ 2*a*(k+1)+b)

lemma quadOK_valid {a b c x : ℤ} (h : quadOK a b c) (hx : 0 ≤ x) :
    0 ≤ poly a b c x := by
  obtain ⟨ha,hc,hb|h⟩ := h
  · dsimp [poly]; positivity
  let k := (-b)/(2*a)
  obtain ⟨hk,hnext,hl,hr⟩ := h
  change 0 ≤ poly a b c k at hk
  change 0 ≤ poly a b c (k+1) at hnext
  change 2*a*k+b ≤ 0 at hl
  change 0 ≤ 2*a*(k+1)+b at hr
  by_cases hle : x ≤ k
  · have hm : 0 ≤ -(a*(x+k)+b) := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hle)]
    dsimp [poly] at *
    nlinarith only [hk, mul_nonneg (sub_nonneg.mpr hle) hm]
  · have hge : k+1 ≤ x := by omega
    have hm : 0 ≤ a*(x+(k+1))+b := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hge)]
    dsimp [poly] at *
    nlinarith only [hnext,mul_nonneg (sub_nonneg.mpr hge) hm]

abbrev localDiff (a b c p q s t : ℤ) :=
  2*a+(s-1)*b+(s-1)*(s-2)*c-t*(2*p+(s-1)*q)
abbrev starSurplus (s t : ℤ) := 3*t^2+(15*s+6)*t-8*s^2-12*s-4

/-- The five counts are missing triples of widths 1,2,3 followed by
present pairs of widths 1,2. This test is independent of s and of t. -/
abbrev countsOK (a b c p q : ℤ) : Prop :=
  let A := 2*c-q
  let B := 2*b+10*c-2*p-7*q
  let C := 4*a+6*b+12*c-8*p-12*q
  quadOK A B C ∧ quadOK (2*A+1) (2*B-2*q+8) (2*C-4*p-6*q+15) ∧
    q ≤ 18 ∧ 2*p+3*q ≤ 81 ∧
    ∀ i : Fin 9, 0 ≤ localDiff a b c p q 3 (i:ℕ) + max 0 (starSurplus 3 (i:ℕ))

lemma countsOK_valid {a b c p q s t : ℤ} (h : countsOK a b c p q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 3 ≤ s) (ht : 0 ≤ t) :
    0 ≤ localDiff a b c p q s t + max 0 (starSurplus s t) := by
  obtain ⟨h1,h2,hq18,h81,hsmall⟩ := h
  by_cases heq : s = 3
  · subst s
    by_cases hle : t ≤ 8
    · let i : Fin 9 := ⟨t.toNat,by omega⟩
      have hcast : ((i:ℕ):ℤ) = t := by dsimp [i]; omega
      simpa only [hcast] using hsmall i
    have hh := hsmall (8 : Fin 9)
    norm_num [localDiff,starSurplus] at hh
    have hpos : 0 ≤ (t-8)*(3*(t+8)+51-(2*p+2*q)) := by
      apply mul_nonneg <;> omega
    have hmax := le_max_right (0:ℤ) (starSurplus 3 t)
    dsimp [localDiff,starSurplus] at *
    nlinarith only [hh,hpos,hmax]
  have hs4 : 0 ≤ s-4 := by omega
  have hE : 0 ≤ 2*p+(s-1)*q := by nlinarith [mul_nonneg (by omega : 0 ≤ s-1) hq]
  by_cases hlow : 2*t ≤ s
  · have hpoly := quadOK_valid h1 hs4
    have hrem := mul_nonneg (sub_nonneg.mpr hlow) hE
    have hmax := le_max_left (0:ℤ) (starSurplus s t)
    dsimp [poly,localDiff] at *
    nlinarith only [hpoly,hrem,hmax]
  · have hh := quadOK_valid h2 hs4
    have z : 0 ≤ 2*t-s-1 := by omega
    have slope : 0 ≤ 18*s+9-(2*p+(s-1)*q) := by
      nlinarith [mul_nonneg hs4 (by omega : 0 ≤ 18-q)]
    have hmax := le_max_right (0:ℤ) (starSurplus s t)
    dsimp [poly,localDiff,starSurplus] at *
    nlinarith only [hh,hmax,mul_nonneg slope z,sq_nonneg (2*t-s-1)]

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

def localCount {α β : Type*} [DecidableEq β] (E : Finset α) (touch : α → Finset β)
    (T : Finset β) (w : ℕ) : ℕ :=
  ((E.filter fun x => (touch x).card = w).filter (fun x => touch x ⊆ T)).card

lemma sum_localCount {α β : Type*} [DecidableEq β] (E : Finset α) (touch : α → Finset β)
    (B : Finset β) (hB : ∀ x ∈ E, touch x ⊆ B) {w : ℕ} (hw : w ≤ 3) :
    ∑ T ∈ B.powersetCard 3, localCount E touch T w =
      (E.filter fun x => (touch x).card=w).card * (B.card-w).choose (3-w) := by
  classical
  let Ew := E.filter fun x => (touch x).card=w
  change (∑ T ∈ B.powersetCard 3, (Ew.filter (fun x => touch x ⊆ T)).card) = _
  simp_rw [card_filter (fun x => touch x ⊆ _) Ew]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ Ew, (B.card-w).choose (3-w) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hxe,hxw⟩ := mem_filter.mp hx
      rw [← card_filter]
      simpa only [hxw] using card_filter_powersetCard_subset (touch x) B 3 (hB x hxe) (hxw.trans_le hw)
    _ = _ := by simp [Ew]

private lemma three_choose (v : ℕ) :
    (v+3).choose 3 * 6 = (v+1)*(v+2)*(v+3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (v+3) 3
  simp [Nat.descFactorial,Nat.factorial] at h
  nlinarith

/-- Summing the local widths over all three-block restrictions gives the
same total coefficient for every pair or triple that meets 1 to 3 blocks. -/
lemma sum_weighted_counts {α β : Type*} [DecidableEq β] (E : Finset α) (touch : α → Finset β)
    (B : Finset β) (s : ℕ) (hs : 3 ≤ s) (hb : B.card=s)
    (hB : ∀ x ∈ E, touch x ⊆ B) (hsize : ∀ x ∈ E, (touch x).card ∈ Icc 1 3) :
    (∑ T ∈ B.powersetCard 3, (2*(localCount E touch T 1 : ℤ) +
      ((s:ℤ)-1)*(localCount E touch T 2 : ℤ) +
      ((s:ℤ)-1)*((s:ℤ)-2)*(localCount E touch T 3 : ℤ))) =
      ((s:ℤ)-1)*((s:ℤ)-2)*E.card := by
  classical
  let e := fun k => (E.filter fun x => (touch x).card=k).card
  have sumk (k : ℕ) (hk : k ≤ 3) : (∑ T ∈ B.powersetCard 3, (localCount E touch T k : ℤ)) =
      (e k : ℤ) * (((s-k).choose (3-k) : ℕ):ℤ) := by
    exact_mod_cast (hb ▸ sum_localCount E touch B hB hk)
  have split : e 1 + e 2 + e 3 = E.card := by
    dsimp [e]
    simp only [card_filter, ← sum_add_distrib]
    rw [show E.card = ∑ _x ∈ E, (1:ℕ) by simp]
    apply sum_congr rfl
    intro x hx
    have h := mem_Icc.mp (hsize x hx)
    have : (touch x).card = 1 ∨ (touch x).card = 2 ∨ (touch x).card = 3 := by omega
    rcases this with h|h|h <;> simp [h]
  have splitZ : (e 1 : ℤ)+e 2+e 3 = E.card := by exact_mod_cast split
  have h2 : 2*((s-1).choose 2 : ℤ) = ((s:ℤ)-1)*((s:ℤ)-2) := by
    obtain ⟨v,rfl⟩ : ∃ v, s=v+3 := ⟨s-3,by omega⟩
    have h := Nat.descFactorial_eq_factorial_mul_choose (v+2) 2
    simp [Nat.descFactorial,Nat.factorial] at h
    zify at h
    push_cast at *
    norm_num
    nlinarith
  simp only [sum_add_distrib, ← mul_sum, sumk 1 (by decide),sumk 2 (by decide),sumk 3 (by decide)]
  simp only [show 3-1=2 by decide,show 3-2=1 by decide,show 3-3=0 by decide,
    Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rw [Nat.cast_sub (by omega : 2 ≤ s)]
  push_cast
  linear_combination (e 1 : ℤ)*h2 + ((s:ℤ)-1)*((s:ℤ)-2)*splitZ

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

def blockWeight {α β : Type*} [DecidableEq β] (E : Finset α)
    (touch : α → Finset β) (T : Finset β) (s : ℕ) : ℤ :=
  2 * (localCount E touch T 1 : ℤ) + ((s:ℤ)-1) * (localCount E touch T 2 : ℤ) +
  ((s:ℤ)-1)*((s:ℤ)-2) * (localCount E touch T 3 : ℤ)

/-- Average the local inequalities over three matching blocks. Missing
triples and present pairs have the same incidence multiplicity. -/
lemma aggregate_local {α β : Type*} [DecidableEq β] (M P : Finset α) (touch : α → Finset β)
    (B : Finset β) (s t : ℕ) (hs : 3 ≤ s) (hB : B.card=s)
    (hM : ∀ x ∈ M, touch x ⊆ B) (hP : ∀ x ∈ P, touch x ⊆ B)
    (wM : ∀ x ∈ M, (touch x).card ∈ Icc 1 3)
    (wP : ∀ x ∈ P, (touch x).card ∈ Icc 1 3)
    (hloc : ∀ T ∈ B.powersetCard 3,
      0 ≤ blockWeight M touch T s - t*blockWeight P touch T s + max 0 (starSurplus s t)) :
    0 ≤ 6*((M.card:ℤ) - t*P.card) + s*max 0 (starSurplus s t) := by
  have h := sum_nonneg hloc
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  rw [show ∑ T ∈ B.powersetCard 3, blockWeight M touch T s =
      ((s:ℤ)-1)*((s:ℤ)-2)*M.card from sum_weighted_counts M touch B s hs hB hM wM,
    show ∑ T ∈ B.powersetCard 3, blockWeight P touch T s =
      ((s:ℤ)-1)*((s:ℤ)-2)*P.card from sum_weighted_counts P touch B s hs hB hP wP,
    sum_const,card_powersetCard,hB,nsmul_eq_mul] at h
  have hc : 6*(s.choose 3 : ℤ) = (s:ℤ)*((s:ℤ)-1)*((s:ℤ)-2) := by
    obtain ⟨u,rfl⟩ : ∃ u, s=u+3 := ⟨s-3,by omega⟩
    have eq := Nat.descFactorial_eq_factorial_mul_choose (u+3) 3
    simp [Nat.descFactorial,Nat.factorial] at eq
    zify at eq
    push_cast at *
    nlinarith
  apply nonneg_of_mul_nonneg_right (a := ((s:ℤ)-1)*((s:ℤ)-2)) _ (by
    have : (0:ℤ) < s-2 := by omega
    have : (0:ℤ) < s-1 := by omega
    positivity)
  have heq := congrArg (fun x : ℤ => x * max 0 (starSurplus s t)) hc
  nlinarith only [h,heq]

private lemma choose_three_shift (x : ℕ) :
    6 * ((x+2).choose 3 : ℤ) = (x:ℤ)*(x+1)*(x+2) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose (x+2) 3
  simp [Nat.descFactorial,Nat.factorial] at eq
  rw [mul_assoc]
  exact_mod_cast eq.symm

lemma compare_extremals (s t : ℕ) :
    6*(((3*s+2+t).choose 3 : ℤ)-((2*s+2+t).choose 3 : ℤ)-((3*s+2).choose 3 : ℤ)) =
      s*starSurplus s t := by
  have ha := choose_three_shift (3*s+t)
  have hb := choose_three_shift (2*s+t)
  have hc := choose_three_shift (3*s)
  rw [show 3*s+t+2=3*s+2+t by omega] at ha
  rw [show 2*s+t+2=2*s+2+t by omega] at hb
  push_cast at *
  dsimp [starSurplus]
  linear_combination ha-hb-hc

lemma bound_of_deficit {s t M P T : ℕ} (hparts : M+T=(3*s+2).choose 3)
    (h : 0 ≤ 6*((M:ℤ)-t*P)+s*max 0 (starSurplus s t)) :
    T+t*P ≤ max ((3*s+2).choose 3) ((3*s+2+t).choose 3-(2*s+2+t).choose 3) := by
  have hs := compare_extremals s t
  have hle := Nat.choose_le_choose 3 (show 2*s+2+t ≤ 3*s+2+t by omega)
  have hpZ : (M:ℤ)+T = ((3*s+2).choose 3 : ℤ) := by exact_mod_cast hparts
  have hd : (((3*s+2+t).choose 3-(2*s+2+t).choose 3 : ℕ):ℤ) =
      ((3*s+2+t).choose 3:ℤ) - ((2*s+2+t).choose 3:ℤ) := Nat.cast_sub hle
  by_cases h0 : starSurplus s t ≤ 0
  · rw [max_eq_left h0] at h
    apply le_trans _ (le_max_left _ _)
    zify
    nlinarith only [h,hpZ]
  · rw [max_eq_right (by omega)] at h
    apply le_trans _ (le_max_right _ _)
    exact_mod_cast (show (T:ℤ)+t*P ≤ (((3*s+2+t).choose 3-(2*s+2+t).choose 3:ℕ):ℤ) by
      nlinarith only [h,hs,hpZ,hd])

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

def touches {α : Type*} [DecidableEq α] (M : Finset (Finset α)) (e : Finset α) :=
  M.filter fun b => ¬ Disjoint e b

def sites (M : Finset (Finset ℕ)) (d : ℕ) := insert 0 (insert d (M.biUnion id))

lemma touches_le_card {α : Type*} [DecidableEq α] (M : Finset (Finset α)) (e : Finset α)
    (hp : (M : Set (Finset α)).PairwiseDisjoint id) : (touches M e).card ≤ e.card := by
  classical
  have witness (b) (hb : b ∈ touches M e) : ∃ x, x ∈ e ∧ x ∈ b :=
    Finset.not_disjoint_iff.mp (mem_filter.mp hb).2
  choose pick hpick using witness
  rw [← card_attach (s := touches M e)]
  apply Finset.card_le_card_of_injOn (fun b : {b // b ∈ touches M e} => pick b.val b.prop)
    (s := (touches M e).attach) (t := e)
  · exact fun b _ => (hpick b.val b.prop).1
  · intro b _ c _ h
    apply Subtype.ext
    by_contra hne
    have hh := hp (mem_filter.mp b.prop).1 (mem_filter.mp c.prop).1 hne
    have heq : pick b.val b.prop = pick c.val c.prop := h
    exact disjoint_left.mp hh (hpick b.val b.prop).2 (heq.symm ▸ (hpick c.val c.prop).2)

lemma touch_restrict {M T : Finset (Finset ℕ)} (hT : T ⊆ M)
    (hp : (M : Set (Finset ℕ)).PairwiseDisjoint id) (d : ℕ)
    (hs : ∀ b ∈ M, 0 ∉ b ∧ d ∉ b) {e : Finset ℕ} (he : e ⊆ sites M d) :
    touches M e ⊆ T ↔ e ⊆ sites T d := by
  constructor
  · intro ht x hx
    have h := he hx
    simp only [sites,mem_insert,mem_biUnion,id_eq] at h ⊢
    rcases h with h|h|⟨b,hb,hx'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨b,ht (mem_filter.mpr ⟨hb,Finset.not_disjoint_iff.mpr ⟨x,hx,hx'⟩⟩),hx'⟩)
  · intro ht b hb
    obtain ⟨hb,hmeet⟩ := mem_filter.mp hb
    obtain ⟨x,hx,hxb⟩ := Finset.not_disjoint_iff.mp hmeet
    have h := ht hx
    simp only [sites,mem_insert,mem_biUnion,id_eq] at h
    rcases h with rfl|rfl|⟨c,hc,hxc⟩
    · exact ((hs _ hb).1 hxb).elim
    · exact ((hs _ hb).2 hxb).elim
    · by_contra hn
      have hbc : b ≠ c := fun hh => hn (hh ▸ hc)
      exact disjoint_left.mp (hp hb (hT hc) hbc) hxb hxc

lemma touches_restrict_eq {M T : Finset (Finset ℕ)} {e : Finset ℕ} (hT : T ⊆ M)
    (he : touches M e ⊆ T) : touches M e = touches T e := by
  ext b
  constructor
  · intro hb
    exact mem_filter.mpr ⟨he hb,(mem_filter.mp hb).2⟩
  · intro hb
    exact mem_filter.mpr ⟨hT (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩

lemma sites_card {M : Finset (Finset ℕ)} (d : ℕ) (hd : d≠0)
    (hs : ∀ b ∈ M, 0∉b ∧ d∉b) (ht : ∀ b ∈ M, b.card=3)
    (hp : (M : Set (Finset ℕ)).PairwiseDisjoint id) : (sites M d).card=3*M.card+2 := by
  have h0 : 0 ∉ M.biUnion id := by
    simpa using (fun b hb => (hs b hb).1 : ∀ b ∈ M, 0 ∉ b)
  have hD : d ∉ M.biUnion id := by
    simpa using (fun b hb => (hs b hb).2 : ∀ b ∈ M, d ∉ b)
  simp only [sites,card_insert_of_notMem (by simp [hd.symm,h0] : 0 ∉ insert d (M.biUnion id)),
    card_insert_of_notMem hD,card_biUnion hp,id_eq]
  rw [sum_congr rfl ht]
  simp [Nat.mul_comm]

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

/-- Complete disjoint traces to equal-sized disjoint traces inside the available vertices. -/
theorem complete_matching {α ι : Type*} [Fintype ι] [DecidableEq α]
    (G : Finset α → Prop) (W : Finset α) (r : ℕ) (hr : Fintype.card ι * r ≤ W.card)
    (extend : ∀ e, G e → e.card < r → ∀ x ∈ W, x ∉ e → G (insert x e))
    (a : ι → Finset α) (ha : ∀ i, G (a i) ∧ a i ⊆ W ∧ (a i).card ≤ r)
    (hd : Pairwise (fun i j => Disjoint (a i) (a j))) :
    ∃ b : ι → Finset α, (∀ i, G (b i) ∧ a i ⊆ b i ∧ b i ⊆ W ∧ (b i).card = r) ∧
      Pairwise (fun i j => Disjoint (b i) (b j)) := by
  classical
  let Good (b : ι → Finset α) := (∀ i, G (b i) ∧ a i ⊆ b i ∧ b i ⊆ W ∧ (b i).card ≤ r) ∧
    Pairwise (fun i j => Disjoint (b i) (b j))
  let S := (Fintype.piFinset (fun _ : ι => W.powerset)).filter Good
  have haS : a ∈ S := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_powerset.mpr (ha i).2.1),fun i => ⟨(ha i).1,Subset.rfl,(ha i).2⟩,hd⟩
  obtain ⟨b,hb,hm⟩ := S.exists_max_image (fun b => ∑ i, (b i).card) ⟨a,haS⟩
  obtain ⟨hbG,hbd⟩ := (mem_filter.mp hb).2
  suffices full : ∀ i, (b i).card = r by
    exact ⟨b,fun i => ⟨(hbG i).1,(hbG i).2.1,(hbG i).2.2.1,full i⟩,hbd⟩
  intro k
  apply le_antisymm (hbG k).2.2.2
  by_contra! hk
  have hsum : (∑ i, (b i).card) < ∑ _ : ι, r :=
    sum_lt_sum (fun i _ => (hbG i).2.2.2) ⟨k,mem_univ _,hk⟩
  have hu : (univ.biUnion b).card < W.card :=
    card_biUnion_le.trans_lt (hsum.trans_le (by simpa using hr))
  obtain ⟨x,hx,hxu⟩ := exists_mem_notMem_of_card_lt_card hu
  have hxb (i) : x ∉ b i := fun h => hxu (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  let c := Function.update b k (insert x (b k))
  have hck : c k = insert x (b k) := Function.update_self ..
  have hci {j} (hj : j ≠ k) : c j = b j := Function.update_of_ne hj ..
  have hcG : Good c := by
    constructor
    · intro i
      by_cases hi : i=k
      · subst i
        rw [hck]
        exact ⟨extend _ (hbG k).1 hk x hx (hxb _),
          (hbG k).2.1.trans (subset_insert _ _),insert_subset hx (hbG k).2.2.1,
          by rw [card_insert_of_notMem (hxb _)]; omega⟩
      · rw [hci hi]
        exact hbG i
    · intro i j hij
      by_cases hi : i=k
      · subst i
        rw [hck,hci hij.symm,Finset.disjoint_insert_left]
        exact ⟨hxb _, hbd hij⟩
      · rw [hci hi]
        by_cases hj : j=k
        · subst j
          rw [hck,Finset.disjoint_insert_right]
          exact ⟨hxb _,hbd hij⟩
        · rw [hci hj]
          exact hbd hij
  have hlt : (∑ i, (b i).card) < ∑ i, (c i).card := by
    apply sum_lt_sum
    · intro i _
      by_cases hi : i=k
      · subst i
        rw [hck,card_insert_of_notMem (hxb _)]
        omega
      · rw [hci hi]
    · exact ⟨k,mem_univ _,by rw [hck,card_insert_of_notMem (hxb _)]; omega⟩
  exact (not_lt_of_ge (hm c (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_powerset.mpr (hcG.1 i).2.2.1),hcG⟩))) hlt

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

structure Blocks (B : Finset ℕ) (G : Finset ℕ → Prop) (s d : ℕ) (M : Finset (Finset ℕ)) : Prop where
  pos : 0 < d
  count : M.card = s
  belongs : ∀ e ∈ M, G e
  sized : ∀ e ∈ M, e.card = 3
  avoid : ∀ e ∈ M, 0 ∉ e ∧ d ∉ e
  matching : (M : Set (Finset ℕ)).PairwiseDisjoint id
  cover : sites M d = B

def blockCost (M : Finset (Finset ℕ)) (k : ℕ) :=
  ∑ e ∈ M, ((e.sort (· ≤ ·))[k]?).getD 0

def Optimal (B : Finset ℕ) (G : Finset ℕ → Prop) (s d : ℕ) (M : Finset (Finset ℕ)) : Prop :=
  ∀ z N, Blocks B G s z N → d ≤ z ∧ (z = d → blockCost M 0 ≤ blockCost N 0 ∧
    (blockCost N 0 = blockCost M 0 → blockCost M 1 ≤ blockCost N 1))

theorem optimal_exists {B : Finset ℕ} {G : Finset ℕ → Prop} {s : ℕ}
    (hex : ∃ d M, Blocks B G s d M) : ∃ d M, Blocks B G s d M ∧ Optimal B G s d M := by
  classical
  let d := Nat.find hex
  have hd : ∃ M, Blocks B G s d M := Nat.find_spec hex
  have h0 : ∃ a, ∃ M, Blocks B G s d M ∧ blockCost M 0 = a := by
    obtain ⟨M,hM⟩ := hd
    exact ⟨_,M,hM,rfl⟩
  let a := Nat.find h0
  obtain ⟨M,hM,ha⟩ : ∃ M, Blocks B G s d M ∧ blockCost M 0 = a := Nat.find_spec h0
  have h1 : ∃ b, ∃ N, Blocks B G s d N ∧ blockCost N 0 = a ∧ blockCost N 1 = b :=
    ⟨_,M,hM,ha,rfl⟩
  obtain ⟨N,hN,hn0,hn1⟩ := Nat.find_spec h1
  refine ⟨d,N,hN,?_⟩
  intro z L hL
  refine ⟨Nat.find_min' hex ⟨L,hL⟩,?_⟩
  rintro rfl
  rw [hn0,hn1]
  exact ⟨Nat.find_min' h0 ⟨L,hL,rfl⟩,fun h => Nat.find_min' h1 ⟨L,hL,h,rfl⟩⟩

/-- A matching that avoids two named vertices can be completed to a partition
of the other vertices, preserving every chosen trace. -/
theorem blocks_of_avoiding {B : Finset ℕ} {G : Finset ℕ → Prop} {s z : ℕ}
    (hB : B.card=3*s+2) (hz : 0<z) (h0 : 0∈B) (hzB : z∈B)
    (extend : ∀ e, G e → e.card < 3 → ∀ x ∈ B, x ∉ e → G (insert x e))
    (a : Fin s → Finset ℕ) (ha : ∀ i, G (a i) ∧ a i ⊆ B ∧ (a i).card ≤ 3 ∧
      0 ∉ a i ∧ z ∉ a i) (hd : Pairwise (fun i j => Disjoint (a i) (a j))) :
    ∃ M, Blocks B G s z M := by
  classical
  let W := (B.erase 0).erase z
  have hzs : z∈B.erase 0 := mem_erase.mpr ⟨hz.ne',hzB⟩
  have hw : W.card = 3*s := by simp only [W,card_erase_of_mem hzs,card_erase_of_mem h0,hB]; omega
  have hWB : W⊆B := (erase_subset ..).trans (erase_subset ..)
  obtain ⟨b,hb,hdis⟩ := complete_matching G W 3 (by simp [hw,Nat.mul_comm])
    (fun e he hc x hx hnot => extend e he hc x (hWB hx) hnot) a (fun i => ⟨(ha i).1,by
      intro x hx
      exact mem_erase.mpr ⟨fun he => (ha i).2.2.2.2 (he ▸ hx),
        mem_erase.mpr ⟨fun he => (ha i).2.2.2.1 (he ▸ hx),(ha i).2.1 hx⟩⟩,(ha i).2.2.1⟩) hd
  let M := univ.image b
  have hinj : Function.Injective b := by
    intro i j he
    by_contra hn
    have hh : Disjoint (b i) (b j) := hdis hn
    rw [he,disjoint_self] at hh
    have hc := (hb j).2.2.2
    simp [hh] at hc
  have hm : M.card=s := by simp [M,card_image_of_injective _ hinj]
  have hmem (e) (he : e ∈ M) : G e ∧ e ⊆ W ∧ e.card=3 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨(hb i).1,(hb i).2.2⟩
  have avoid (e) (he : e∈M) : 0∉e ∧ z∉e := by
    have hs := (hmem _ he).2.1
    exact ⟨fun hx => (mem_erase.mp (mem_erase.mp (hs hx)).2).1 rfl,
      fun hx => (mem_erase.mp (hs hx)).1 rfl⟩
  have dis : (M : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro e he g hg hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    exact hdis (fun h => hne (congrArg b h))
  refine ⟨M,hz,hm,fun e he => (hmem e he).1,fun e he => (hmem e he).2.2,avoid,dis,?_⟩
  apply eq_of_subset_of_card_le
  · apply insert_subset h0 (insert_subset hzB ?_)
    exact biUnion_subset.mpr fun e he => (hmem e he).2.1.trans hWB
  · rw [sites_card z hz.ne' avoid (fun e he => (hmem e he).2.2) dis,hm,hB]

end FranklCliqueRange
end


section
namespace FranklCliqueRange

/-- Each clause lists edges which cannot all occur in the trace family.
The child index selects the proof for the case when that edge is absent. -/
def clause : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k+1, v => if v = 0 then [] else
      (v%256-1, (v/256)%65536) :: clause k (v/16777216)

structure Rules where
  forced : ℕ → Bool
  bad : List ℕ → Bool
  above : ℕ → ℕ
  paid : ℕ → Bool

def removeAbove (U X : ℕ) := U ^^^ (U &&& X)

def verify (R : Rules) (nodes : Array ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | depth+1,j,U =>
    let w := nodes[j]?.getD 0
    if w=0 then R.paid U else
      let C := clause 4 w
      R.bad (C.map Prod.fst) &&
        C.all (fun (i,k) => R.forced i || verify R nodes depth k (removeAbove U (R.above i)))

theorem verify_sound {R : Rules} {nodes : Array ℕ} {H : ℕ → Prop} {goal : Prop}
    (forced : ∀ i, R.forced i = true → H i)
    (bad : ∀ C, R.bad C = true → ∃ i ∈ C, ¬ H i)
    (above : ∀ i j, (R.above i).testBit j = true → H j → H i)
    (paid : ∀ U, R.paid U = true → (∀ i, H i → U.testBit i = true) → goal)
    {depth j U : ℕ} (h : verify R nodes depth j U = true)
    (encloses : ∀ i, H i → U.testBit i = true) : goal := by
  induction depth generalizing j U with
  | zero => simp [verify] at h
  | succ depth ih =>
    simp only [verify] at h
    split at h
    · exact paid U h encloses
    · obtain ⟨hbad,hall⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨i,hi,hn⟩ := bad _ hbad
      obtain ⟨⟨i',k⟩,hmem,heq⟩ := List.mem_map.mp hi
      change i'=i at heq
      subst i'
      have hc := List.all_eq_true.mp hall _ hmem
      rcases Bool.or_eq_true_iff.mp hc with hfixed|hchild
      · exact (hn (forced i hfixed)).elim
      · apply ih hchild
        intro m hm
        have no : (R.above i).testBit m = false := by
          cases he : (R.above i).testBit m with
          | false => rfl
          | true => exact (hn (above i m he hm)).elim
        simp [removeAbove,Nat.testBit_xor,Nat.testBit_and,encloses m hm,no]

end FranklCliqueRange
end


section
namespace FranklCliqueRange

def edgeMasks : Array ℕ := #[
  3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18,
  19, 20, 21, 22, 24, 25, 26, 28, 33, 34, 35, 36,
  37, 38, 40, 41, 42, 44, 48, 49, 50, 52, 56, 65,
  66, 67, 68, 69, 70, 72, 73, 74, 76, 80, 81, 82,
  84, 88, 96, 97, 98, 100, 104, 112, 129, 130, 131, 132,
  133, 134, 136, 137, 138, 140, 144, 145, 146, 148, 152, 160,
  161, 162, 164, 168, 176, 192, 193, 194, 196, 200, 208, 224,
  257, 258, 259, 260, 261, 262, 264, 265, 266, 268, 272, 273,
  274, 276, 280, 288, 289, 290, 292, 296, 304, 320, 321, 322,
  324, 328, 336, 352, 384, 385, 386, 388, 392, 400, 416, 448,
  513, 514, 515, 516, 517, 518, 520, 521, 522, 524, 528, 529,
  530, 532, 536, 544, 545, 546, 548, 552, 560, 576, 577, 578,
  580, 584, 592, 608, 640, 641, 642, 644, 648, 656, 672, 704,
  768, 769, 770, 772, 776, 784, 800, 832, 896, 1025, 1026, 1027,
  1028, 1029, 1030, 1032, 1033, 1034, 1036, 1040, 1041, 1042, 1044, 1048,
  1056, 1057, 1058, 1060, 1064, 1072, 1088, 1089, 1090, 1092, 1096, 1104,
  1120, 1152, 1153, 1154, 1156, 1160, 1168, 1184, 1216, 1280, 1281, 1282,
  1284, 1288, 1296, 1312, 1344, 1408, 1536, 1537, 1538, 1540, 1544, 1552,
  1568, 1600, 1664, 1792]

def edgePoints : Array (List ℕ) := #[
  [0,1], [0,2], [1,2], [0,1,2], [0,3], [1,3],
  [0,1,3], [2,3], [0,2,3], [1,2,3], [0,4], [1,4],
  [0,1,4], [2,4], [0,2,4], [1,2,4], [3,4], [0,3,4],
  [1,3,4], [2,3,4], [0,5], [1,5], [0,1,5], [2,5],
  [0,2,5], [1,2,5], [3,5], [0,3,5], [1,3,5], [2,3,5],
  [4,5], [0,4,5], [1,4,5], [2,4,5], [3,4,5], [0,6],
  [1,6], [0,1,6], [2,6], [0,2,6], [1,2,6], [3,6],
  [0,3,6], [1,3,6], [2,3,6], [4,6], [0,4,6], [1,4,6],
  [2,4,6], [3,4,6], [5,6], [0,5,6], [1,5,6], [2,5,6],
  [3,5,6], [4,5,6], [0,7], [1,7], [0,1,7], [2,7],
  [0,2,7], [1,2,7], [3,7], [0,3,7], [1,3,7], [2,3,7],
  [4,7], [0,4,7], [1,4,7], [2,4,7], [3,4,7], [5,7],
  [0,5,7], [1,5,7], [2,5,7], [3,5,7], [4,5,7], [6,7],
  [0,6,7], [1,6,7], [2,6,7], [3,6,7], [4,6,7], [5,6,7],
  [0,8], [1,8], [0,1,8], [2,8], [0,2,8], [1,2,8],
  [3,8], [0,3,8], [1,3,8], [2,3,8], [4,8], [0,4,8],
  [1,4,8], [2,4,8], [3,4,8], [5,8], [0,5,8], [1,5,8],
  [2,5,8], [3,5,8], [4,5,8], [6,8], [0,6,8], [1,6,8],
  [2,6,8], [3,6,8], [4,6,8], [5,6,8], [7,8], [0,7,8],
  [1,7,8], [2,7,8], [3,7,8], [4,7,8], [5,7,8], [6,7,8],
  [0,9], [1,9], [0,1,9], [2,9], [0,2,9], [1,2,9],
  [3,9], [0,3,9], [1,3,9], [2,3,9], [4,9], [0,4,9],
  [1,4,9], [2,4,9], [3,4,9], [5,9], [0,5,9], [1,5,9],
  [2,5,9], [3,5,9], [4,5,9], [6,9], [0,6,9], [1,6,9],
  [2,6,9], [3,6,9], [4,6,9], [5,6,9], [7,9], [0,7,9],
  [1,7,9], [2,7,9], [3,7,9], [4,7,9], [5,7,9], [6,7,9],
  [8,9], [0,8,9], [1,8,9], [2,8,9], [3,8,9], [4,8,9],
  [5,8,9], [6,8,9], [7,8,9], [0,10], [1,10], [0,1,10],
  [2,10], [0,2,10], [1,2,10], [3,10], [0,3,10], [1,3,10],
  [2,3,10], [4,10], [0,4,10], [1,4,10], [2,4,10], [3,4,10],
  [5,10], [0,5,10], [1,5,10], [2,5,10], [3,5,10], [4,5,10],
  [6,10], [0,6,10], [1,6,10], [2,6,10], [3,6,10], [4,6,10],
  [5,6,10], [7,10], [0,7,10], [1,7,10], [2,7,10], [3,7,10],
  [4,7,10], [5,7,10], [6,7,10], [8,10], [0,8,10], [1,8,10],
  [2,8,10], [3,8,10], [4,8,10], [5,8,10], [6,8,10], [7,8,10],
  [9,10], [0,9,10], [1,9,10], [2,9,10], [3,9,10], [4,9,10],
  [5,9,10], [6,9,10], [7,9,10], [8,9,10]]

def aboveMasks : Array ℕ := #[
  0x4020204108960101020844b01020844b020844b04225844b12cb7, 0x4020204108960101020844b01020844b020844b04225844b12cb6, 0x4020204108940101020844a01020844a020844a04225044a128a4, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x4020204108960101020844b01020844b020844b04225844b12cb0, 0x4020204108940101020844a01020844a020844a04225044a128a0, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff7, 0x40202041089001010208448010208448020844804224044812080,
  0xfffffffffffff7ffffffffffbffffffffbffffffbffffdfffbfefb6, 0xff7fbfbf7deed5fdfdfbef76afdfbef76afbef76af7bb5776adaaa4, 0x4020204108960101020844b01020844b020844b04225844b12c00, 0x4020204108940101020844a01020844a020844a04225044a12800,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffcb7, 0x40202041089001010208448010208448020844804224044812000, 0xfffffffffffff7ffffffffffbffffffffbffffffbffffdfffbfecb6, 0xff7fbfbf7deed5fdfdfbef76afdfbef76afbef76af7bb5776ada8a4,
  0x40202041088001010208440010208440020844004220044010000, 0xffffffffffff97fffffffffcbfffffffcbfffffcbfffe5ffcbf2cb0, 0xff7fbfbf7dee95fdfdfbef74afdfbef74afbef74af7ba5774ad28a0, 0xfe7f3f3e79cc91f9f9f3ce648f9f3ce648f3ce648e7324664892080,
  0x4020204108960101020844b01020844b020844b04225844b00000, 0x4020204108940101020844a01020844a020844a04225044a00000, 0xffffffffffffffffffffffffffffffffffffffffffffffffff12cb7, 0x40202041089001010208448010208448020844804224044800000,
  0xfffffffffffff7ffffffffffbffffffffbffffffbffffdfffb12cb6, 0xff7fbfbf7deed5fdfdfbef76afdfbef76afbef76af7bb5776a128a4, 0x40202041088001010208440010208440020844004220044000000, 0xffffffffffff97fffffffffcbfffffffcbfffffcbfffe5ffcb12cb0,
  0xff7fbfbf7dee95fdfdfbef74afdfbef74afbef74af7ba5774a128a0, 0xfe7f3f3e79cc91f9f9f3ce648f9f3ce648f3ce648e7324664812080, 0x40202041080001010208400010208400020840004200040000000, 0xfffffffffff897ffffffffc4bffffffc4bffffc4bffe25fc4b12c00,
  0xff7fbfbf7de895fdfdfbef44afdfbef44afbef44af7a25744a12800, 0xfe7f3f3e79c891f9f9f3ce448f9f3ce448f3ce448e7224644812000, 0xfc7e3e3c718881f1f1e38c440f1e38c440e38c440c6220444010000, 0x4020204108960101020844b01020844b020844b04225800000000,
  0x4020204108940101020844a01020844a020844a04225000000000, 0xffffffffffffffffffffffffffffffffffffffffffffff844b12cb7, 0x40202041089001010208448010208448020844804224000000000, 0xfffffffffffff7ffffffffffbffffffffbffffffbffffd844b12cb6,
  0xff7fbfbf7deed5fdfdfbef76afdfbef76afbef76af7bb5044a128a4, 0x40202041088001010208440010208440020844004220000000000, 0xffffffffffff97fffffffffcbfffffffcbfffffcbfffe5844b12cb0, 0xff7fbfbf7dee95fdfdfbef74afdfbef74afbef74af7ba5044a128a0,
  0xfe7f3f3e79cc91f9f9f3ce648f9f3ce648f3ce648e7324044812080, 0x40202041080001010208400010208400020840004200000000000, 0xfffffffffff897ffffffffc4bffffffc4bffffc4bffe25844b12c00, 0xff7fbfbf7de895fdfdfbef44afdfbef44afbef44af7a25044a12800,
  0xfe7f3f3e79c891f9f9f3ce448f9f3ce448f3ce448e7224044812000, 0xfc7e3e3c718881f1f1e38c440f1e38c440e38c440c6220044010000, 0x40202041000001010208000010208000020800004000000000000, 0xffffffffff0897fffffff844bfffff844bfff844bfc225844b00000,
  0xff7fbfbf7d0895fdfdfbe844afdfbe844afbe844af4225044a00000, 0xfe7f3f3e790891f9f9f3c8448f9f3c8448f3c8448e4224044800000, 0xfc7e3e3c710881f1f1e388440f1e388440e388440c4220044000000, 0xf87c3c38610801e1e1c308400e1c308400c30840084200040000000,
  0x4020204108960101020844b01020844b020844b00000000000000, 0x4020204108940101020844a01020844a020844a00000000000000, 0xfffffffffffffffffffffffffffffffffffffffff04225844b12cb7, 0x40202041089001010208448010208448020844800000000000000,
  0xfffffffffffff7ffffffffffbffffffffbffffffb04225844b12cb6, 0xff7fbfbf7deed5fdfdfbef76afdfbef76afbef76a04225044a128a4, 0x40202041088001010208440010208440020844000000000000000, 0xffffffffffff97fffffffffcbfffffffcbfffffcb04225844b12cb0,
  0xff7fbfbf7dee95fdfdfbef74afdfbef74afbef74a04225044a128a0, 0xfe7f3f3e79cc91f9f9f3ce648f9f3ce648f3ce64804224044812080, 0x40202041080001010208400010208400020840000000000000000, 0xfffffffffff897ffffffffc4bffffffc4bffffc4b04225844b12c00,
  0xff7fbfbf7de895fdfdfbef44afdfbef44afbef44a04225044a12800, 0xfe7f3f3e79c891f9f9f3ce448f9f3ce448f3ce44804224044812000, 0xfc7e3e3c718881f1f1e38c440f1e38c440e38c44004220044010000, 0x40202041000001010208000010208000020800000000000000000,
  0xffffffffff0897fffffff844bfffff844bfff844b04225844b00000, 0xff7fbfbf7d0895fdfdfbe844afdfbe844afbe844a04225044a00000, 0xfe7f3f3e790891f9f9f3c8448f9f3c8448f3c844804224044800000, 0xfc7e3e3c710881f1f1e388440f1e388440e38844004220044000000,
  0xf87c3c38610801e1e1c308400e1c308400c30840004200040000000, 0x40202040000001010200000010200000020000000000000000000, 0xffffffffc10897fffffe0844bfffe0844bfe0844b04225800000000, 0xff7fbfbf410895fdfdfa0844afdfa0844afa0844a04225000000000,
  0xfe7f3f3e410891f9f9f208448f9f208448f20844804224000000000, 0xfc7e3e3c410881f1f1e208440f1e208440e20844004220000000000, 0xf87c3c38410801e1e1c208400e1c208400c20840004200000000000, 0xf0783830410001c1c18208000c18208000820800004000000000000,
  0x4020204108960101020844b01020844b000000000000000000000, 0x4020204108940101020844a01020844a000000000000000000000, 0xffffffffffffffffffffffffffffffffff020844b04225844b12cb7, 0x40202041089001010208448010208448000000000000000000000,
  0xfffffffffffff7ffffffffffbffffffffb020844b04225844b12cb6, 0xff7fbfbf7deed5fdfdfbef76afdfbef76a020844a04225044a128a4, 0x40202041088001010208440010208440000000000000000000000, 0xffffffffffff97fffffffffcbfffffffcb020844b04225844b12cb0,
  0xff7fbfbf7dee95fdfdfbef74afdfbef74a020844a04225044a128a0, 0xfe7f3f3e79cc91f9f9f3ce648f9f3ce648020844804224044812080, 0x40202041080001010208400010208400000000000000000000000, 0xfffffffffff897ffffffffc4bffffffc4b020844b04225844b12c00,
  0xff7fbfbf7de895fdfdfbef44afdfbef44a020844a04225044a12800, 0xfe7f3f3e79c891f9f9f3ce448f9f3ce448020844804224044812000, 0xfc7e3e3c718881f1f1e38c440f1e38c440020844004220044010000, 0x40202041000001010208000010208000000000000000000000000,
  0xffffffffff0897fffffff844bfffff844b020844b04225844b00000, 0xff7fbfbf7d0895fdfdfbe844afdfbe844a020844a04225044a00000, 0xfe7f3f3e790891f9f9f3c8448f9f3c8448020844804224044800000, 0xfc7e3e3c710881f1f1e388440f1e388440020844004220044000000,
  0xf87c3c38610801e1e1c308400e1c308400020840004200040000000, 0x40202040000001010200000010200000000000000000000000000, 0xffffffffc10897fffffe0844bfffe0844b020844b04225800000000, 0xff7fbfbf410895fdfdfa0844afdfa0844a020844a04225000000000,
  0xfe7f3f3e410891f9f9f208448f9f208448020844804224000000000, 0xfc7e3e3c410881f1f1e208440f1e208440020844004220000000000, 0xf87c3c38410801e1e1c208400e1c208400020840004200000000000, 0xf0783830410001c1c18208000c18208000020800004000000000000,
  0x40202000000001010000000010000000000000000000000000000, 0xffffffe0410897ffff020844bff020844b020844b00000000000000, 0xff7fbfa0410895fdfd020844afd020844a020844a00000000000000, 0xfe7f3f20410891f9f90208448f90208448020844800000000000000,
  0xfc7e3e20410881f1f10208440f10208440020844000000000000000, 0xf87c3c20410801e1e10208400e10208400020840000000000000000, 0xf0783820410001c1c10208000c10208000020800000000000000000, 0xe070302040000181810200000810200000020000000000000000000,
  0x4020204108960101020844b000000000000000000000000000000, 0x4020204108940101020844a000000000000000000000000000000, 0xfffffffffffffffffffffffff01020844b020844b04225844b12cb7, 0x40202041089001010208448000000000000000000000000000000,
  0xfffffffffffff7ffffffffffb01020844b020844b04225844b12cb6, 0xff7fbfbf7deed5fdfdfbef76a01020844a020844a04225044a128a4, 0x40202041088001010208440000000000000000000000000000000, 0xffffffffffff97fffffffffcb01020844b020844b04225844b12cb0,
  0xff7fbfbf7dee95fdfdfbef74a01020844a020844a04225044a128a0, 0xfe7f3f3e79cc91f9f9f3ce648010208448020844804224044812080, 0x40202041080001010208400000000000000000000000000000000, 0xfffffffffff897ffffffffc4b01020844b020844b04225844b12c00,
  0xff7fbfbf7de895fdfdfbef44a01020844a020844a04225044a12800, 0xfe7f3f3e79c891f9f9f3ce448010208448020844804224044812000, 0xfc7e3e3c718881f1f1e38c440010208440020844004220044010000, 0x40202041000001010208000000000000000000000000000000000,
  0xffffffffff0897fffffff844b01020844b020844b04225844b00000, 0xff7fbfbf7d0895fdfdfbe844a01020844a020844a04225044a00000, 0xfe7f3f3e790891f9f9f3c8448010208448020844804224044800000, 0xfc7e3e3c710881f1f1e388440010208440020844004220044000000,
  0xf87c3c38610801e1e1c308400010208400020840004200040000000, 0x40202040000001010200000000000000000000000000000000000, 0xffffffffc10897fffffe0844b01020844b020844b04225800000000, 0xff7fbfbf410895fdfdfa0844a01020844a020844a04225000000000,
  0xfe7f3f3e410891f9f9f208448010208448020844804224000000000, 0xfc7e3e3c410881f1f1e208440010208440020844004220000000000, 0xf87c3c38410801e1e1c208400010208400020840004200000000000, 0xf0783830410001c1c18208000010208000020800004000000000000,
  0x40202000000001010000000000000000000000000000000000000, 0xffffffe0410897ffff020844b01020844b020844b00000000000000, 0xff7fbfa0410895fdfd020844a01020844a020844a00000000000000, 0xfe7f3f20410891f9f90208448010208448020844800000000000000,
  0xfc7e3e20410881f1f10208440010208440020844000000000000000, 0xf87c3c20410801e1e10208400010208400020840000000000000000, 0xf0783820410001c1c10208000010208000020800000000000000000, 0xe070302040000181810200000010200000020000000000000000000,
  0x40200000000001000000000000000000000000000000000000000, 0xffffe020410897ff01020844b01020844b000000000000000000000, 0xff7fa020410895fd01020844a01020844a000000000000000000000, 0xfe7f2020410891f9010208448010208448000000000000000000000,
  0xfc7e2020410881f1010208440010208440000000000000000000000, 0xf87c2020410801e1010208400010208400000000000000000000000, 0xf0782020410001c1010208000010208000000000000000000000000, 0xe070202040000181010200000010200000000000000000000000000,
  0xc060202000000101010000000010000000000000000000000000000, 0x40202041089600000000000000000000000000000000000000000, 0x40202041089400000000000000000000000000000000000000000, 0xfffffffffffffe0101020844b01020844b020844b04225844b12cb7,
  0x40202041089000000000000000000000000000000000000000000, 0xfffffffffffff60101020844b01020844b020844b04225844b12cb6, 0xff7fbfbf7deed40101020844a01020844a020844a04225044a128a4, 0x40202041088000000000000000000000000000000000000000000,
  0xffffffffffff960101020844b01020844b020844b04225844b12cb0, 0xff7fbfbf7dee940101020844a01020844a020844a04225044a128a0, 0xfe7f3f3e79cc9001010208448010208448020844804224044812080, 0x40202041080000000000000000000000000000000000000000000,
  0xfffffffffff8960101020844b01020844b020844b04225844b12c00, 0xff7fbfbf7de8940101020844a01020844a020844a04225044a12800, 0xfe7f3f3e79c89001010208448010208448020844804224044812000, 0xfc7e3e3c71888001010208440010208440020844004220044010000,
  0x40202041000000000000000000000000000000000000000000000, 0xffffffffff08960101020844b01020844b020844b04225844b00000, 0xff7fbfbf7d08940101020844a01020844a020844a04225044a00000, 0xfe7f3f3e79089001010208448010208448020844804224044800000,
  0xfc7e3e3c71088001010208440010208440020844004220044000000, 0xf87c3c3861080001010208400010208400020840004200040000000, 0x40202040000000000000000000000000000000000000000000000, 0xffffffffc108960101020844b01020844b020844b04225800000000,
  0xff7fbfbf4108940101020844a01020844a020844a04225000000000, 0xfe7f3f3e41089001010208448010208448020844804224000000000, 0xfc7e3e3c41088001010208440010208440020844004220000000000, 0xf87c3c3841080001010208400010208400020840004200000000000,
  0xf078383041000001010208000010208000020800004000000000000, 0x40202000000000000000000000000000000000000000000000000, 0xffffffe04108960101020844b01020844b020844b00000000000000, 0xff7fbfa04108940101020844a01020844a020844a00000000000000,
  0xfe7f3f2041089001010208448010208448020844800000000000000, 0xfc7e3e2041088001010208440010208440020844000000000000000, 0xf87c3c2041080001010208400010208400020840000000000000000, 0xf078382041000001010208000010208000020800000000000000000,
  0xe070302040000001010200000010200000020000000000000000000, 0x40200000000000000000000000000000000000000000000000000, 0xffffe0204108960101020844b01020844b000000000000000000000, 0xff7fa0204108940101020844a01020844a000000000000000000000,
  0xfe7f202041089001010208448010208448000000000000000000000, 0xfc7e202041088001010208440010208440000000000000000000000, 0xf87c202041080001010208400010208400000000000000000000000, 0xf078202041000001010208000010208000000000000000000000000,
  0xe070202040000001010200000010200000000000000000000000000, 0xc060202000000001010000000010000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000000, 0xffc020204108960101020844b000000000000000000000000000000,
  0xff4020204108940101020844a000000000000000000000000000000, 0xfe40202041089001010208448000000000000000000000000000000, 0xfc40202041088001010208440000000000000000000000000000000, 0xf840202041080001010208400000000000000000000000000000000,
  0xf040202041000001010208000000000000000000000000000000000, 0xe040202040000001010200000000000000000000000000000000000, 0xc040202000000001010000000000000000000000000000000000000, 0x8040200000000001000000000000000000000000000000000000000]

def proofNodes : Array ℕ := #[
  0x0, 0x7800008d0000af000001, 0x1b300008c000078, 0x7800008c0000b3000001, 0xb3000392000077,
  0x780000b400008b000001, 0xb4000591000077, 0x780000870000b8000001, 0xb3000792000077, 0xb4000791000077,
  0xb300008c000078, 0x770000930000af000001, 0xbb3000092000077, 0x770000920000b3000001, 0xdb8000092000076,
  0x770000b4000091000001, 0x770000870000be000001, 0xbe00108c000076, 0xb8000092000076, 0xb3000092000077,
  0x940000760000af000001, 0x14b3000094000075, 0x760000920000b8000001, 0x760000b9000091000001, 0x7600008c0000be000001,
  0x940000750000b3000001, 0x19b8000093000075, 0x930000750000b8000001, 0xba000075000091000001, 0x8d0000750000be000001,
  0xb8000093000075, 0x940000b4000074000001, 0x930000b9000074000001, 0xba000092000074000001, 0x8d0000bf000074000001,
  0xb9000093000074, 0x7000009a0000af000001, 0x24b3000099000070, 0x700000990000b3000001, 0x26b800009900006f,
  0x700000b4000098000001, 0x700000870000c5000001, 0xc500298c00006f, 0xb800009900006f, 0x24b3000092000077,
  0x6f0000990000b8000001, 0x6f0000b9000098000001, 0x6f00008c0000c5000001, 0x690000920000c5000001, 0x26b8000092000076,
  0xba00006e000098000001, 0x8d00006e0000c5000001, 0xaf000093000077, 0x690000990000be000001, 0x690000bf000098000001,
  0xc500008c00006f, 0x540000a20000af000001, 0x38b30000a1000054, 0x540000a10000b3000001, 0x3ab80000a1000053,
  0x540000b40000a0000001, 0x540000870000cd000001, 0xcd003d8c000053, 0xb80000a1000053, 0x540000630000d6000001,
  0xd6004068000053, 0xb30000a1000054, 0x530000a10000b8000001, 0x530000b90000a0000001, 0x5300008c0000cd000001,
  0x380000990000cd000001, 0x530000680000d6000001, 0xcd00478c000053, 0xba0000520000a0000001, 0xba00009800496e,
  0x8d0000520000cd000001, 0xc500008d004b6e, 0x690000520000d6000001, 0xc5004d92000069, 0xba000091000075,
  0xbe00008d000075, 0xbe000099000069, 0xaf00008d000078, 0x4d0000a10000be000001, 0x4d0000bf0000a0000001,
  0x4d0000920000cd000001, 0x4d00006e0000d6000001, 0xcd00569200004d, 0xbe0000a100004d, 0xc500568c00006f,
  0xb4000094000074, 0xc5000087000070, 0xd6000068000053, 0xb3000094000075, 0xb3000099000070,
  0xaf000094000076, 0x380000a10000c5000001, 0xbe0000a100604d, 0x380000c60000a0000001, 0xbf0000a000624d,
  0xcd00009200464d, 0xbe0000a100464d, 0x380000750000d6000001, 0xd600006e00664d, 0xc50000a1000038,
  0xd6000063000054, 0xb200008c000078, 0x7800008c0000b2000002, 0x6bb300008c000078, 0xb4000090000077,
  0x780000870000b7000002, 0x6ebd000087000077, 0xb2000092000077, 0xb7000092000076, 0x770000b4000090000002,
  0xb4007291000077, 0x770000870000bd000002, 0xbd00748c000076, 0xb2000094000075, 0x760000920000b7000002,
  0x77b8000092000076, 0x760000b9000090000002, 0xb9007991000076, 0xbe00008c000076, 0x7600008c0000bd007b02,
  0xb7000093000075, 0x930000750000b7000002, 0x7eb8000093000075, 0xba000075000090000002, 0xba008091000075,
  0x8d0000750000bd005002, 0x940000b4000073000002, 0xb4000094008374, 0x930000b9000073000002, 0xb9000093008574,
  0xba000092000073000002, 0xba000092008774, 0x8d0000bf000073000002, 0xbf00008d008974, 0xb9000093008974,
  0xb9000093000073, 0xb2000099000070, 0xb700009900006f, 0x700000b4000097000002, 0xb4008f98000070,
  0x700000870000c4000002, 0xc400918c00006f, 0x6f0000990000b7000002, 0x93b800009900006f, 0x6f0000b9000097000002,
  0xb900959800006f, 0x6f00008c0000c4003702, 0x93b8000092000076, 0xba00006e000097000002, 0xba00999800006e,
  0xc500008d00006e, 0x8d00006e0000c4009b02, 0xae000093000077, 0x690000990000bd005102, 0x690000bf000097000002,
  0xbf009f98000069, 0xc5000092000069, 0x690000920000c400a102, 0x690000990000bd000002, 0xa3b8000092000076,
  0xb9000093009f74, 0x690000920000c4003702, 0xc400008c00006f, 0xb20000a1000054, 0xb70000a1000053,
  0xb900009f000053, 0x540000b400009f00aa02, 0x540000870000cc000002, 0xcc00ac8c000053, 0x540000630000d5000002,
  0xd500ae68000053, 0x530000a10000b7000002, 0xb0b80000a1000053, 0xb900009700006f, 0x530000b900009f00b202,
  0x5300008c0000cc00a702, 0x530000680000d5000002, 0xcc00b58c000053, 0xba00005200009f000002, 0xba00009700b76e,
  0x8d0000520000cc000002, 0xc400008d00b96e, 0x690000520000d5000002, 0xc400bb92000069, 0xae00008d000078,
  0xbd000099000069, 0x4d0000a10000bd00be02, 0xbf000097000069, 0x4d0000bf00009f00c002, 0xc4000092000069,
  0x4d0000920000cc00c202, 0x4d00006e0000d5000002, 0xcc00c49200004d, 0xc400c48c00006f, 0xb4000094000073,
  0xc4000087000070, 0xd5000068000053, 0x380000a10000c4000002, 0xbd0000a100ca4d, 0x380000c600009f000002,
  0xbf00009f00cc4d, 0x380000990000cc000002, 0xcc00009200ce4d, 0x380000750000d5000002, 0xd500006e00d04d,
  0xd5000063000054, 0x7800008b0000b2000005, 0xb200d391000077, 0xb3000090000077, 0x780000860000b7000005,
  0xb200d691000077, 0xb7000091000076, 0x770000b3000090000005, 0xd9b8000090000076, 0xbd00008b000076,
  0xae000094000076, 0x760000910000b7000005, 0xb700dd92000076, 0x760000b8000090000005, 0xb800df92000076,
  0x7600008b0000bd000005, 0xbd00e18c000076, 0xbe00e18c000076, 0xb7000093000074, 0x930000740000b7007d05,
  0xba000074000090000005, 0xba00e692000074, 0xbd00008d000075, 0x8d0000740000bd00e805, 0x940000b3000073000005,
  0xeab8000093000073, 0x930000b8000073001e05, 0xba000091000073000005, 0xba00ed92000073, 0x8d0000be000073005005,
  0xae00009a000070, 0xb700009800006f, 0x700000b3000097000005, 0xf2b800009700006f, 0xc400008b00006f,
  0x6f0000980000b7008e05, 0x6f0000b8000097002b05, 0x6f00008b0000c4000005, 0xc400f78c00006f, 0x690000910000c4000005,
  0xc500f98c00006f, 0xba00006d000097000005, 0xba00009700fb6e, 0x8d00006d0000c4000005, 0xc400008d00fd6e,
  0xba00009800fb6e, 0xc500008d00f96e, 0xab000093000077, 0x690000980000bd00be05, 0x690000be000097005105,
  0xc400f992000069, 0xc500f992000069, 0xae0000a2000054, 0xb70000a0000053, 0x540000b300009f000005,
  0x108b800009f000053, 0xcc00008b000053, 0xd5000067000053, 0xb20000a0000054, 0x530000a00000b700f105,
  0xb800009700006f, 0x530000b800009f010e05, 0x5300008b0000cc000005, 0xcc01108c000053, 0x380000980000cc000005,
  0xcd01128c000053, 0xba00005100009f000005, 0xba00009701146d, 0x8d0000510000cc000005, 0xc400008d01166d,
  0x690000510000d5000005, 0xc4011891000069, 0xba000090000074, 0xbd00008d000074, 0xbd000098000069,
  0xab00008d000078, 0x4d0000a00000bd000005, 0xbd000098011e69, 0x4d0000be00009f000005, 0xbe000097012069,
  0x4d0000910000cc000005, 0xcc01229200004d, 0xcd01129200004d, 0x4d00006d0000d5000005, 0xcc01259100004d,
  0xbd0000a000004d, 0x380000a00000c4000005, 0xbd0000a001284d, 0x380000c500009f000005, 0xbe00009f012a4d,
  0xcc00009101124d, 0xbd0000a001124d, 0x380000740000d5000005, 0xd500006d012e4d, 0xc40000a0000038,
  0xae00008b000078, 0xb200008b000078, 0xaf000090000077, 0xb7000086000078, 0xae000091000077,
  0xb2000091000077, 0x770000af00009000000b, 0x137b3000090000077, 0xbd000086000077, 0xae000094000074,
  0x750000910000b7007d0b, 0x750000b8000090001e0b, 0x7500008b0000bd00e80b, 0x7500008b0000bd00500b, 0xb2000094000074,
  0x920000740000b700e40b, 0xb900007400009000230b, 0x8c0000740000bd011b0b, 0xbf00008d000074, 0x8c0000740000bd01430b,
  0x940000af00007300000b, 0x145b3000094000073, 0xb8000093000073, 0x920000b800007301470b, 0xb9000091000073008c0b,
  0xbe00008d000073, 0x8c0000be000073014a0b, 0xbf00008d000073, 0x8c0000be000073014c0b, 0xae000098000070,
  0xb2000098000070, 0x700000af00009700000b, 0x150b3000097000070, 0xc4000086000070, 0x6e0000980000b700f10b,
  0x6e0000b8000097010e0b, 0x6e00008b0000c400f40b, 0x680000910000c400000b, 0xbd000098015669, 0x6e0000980000b7008e0b,
  0xb900006d00009700b20b, 0x8c00006d0000c400a70b, 0xbe000099015669, 0x6e0000980000b7002b0b, 0xb900009800006f,
  0xb900006d000097015d0b, 0x680000980000bd00000b, 0xbd000098015f69, 0x680000be00009700000b, 0xbe000097016169,
  0xc4000091015669, 0xbd000099015f69, 0xbf000097016169, 0xc4000092015669, 0xbe000099015f69,
  0xbf000098015f69, 0xc5000092015669, 0xae0000a0000054, 0x540000af00009f00000b, 0x16bb300009f000054,
  0xcc000086000054, 0xd5000062000054, 0x520000a00000b700000b, 0xb7000098016f6e, 0x520000b800009f00000b,
  0xb800009701716e, 0x5200008b0000cc00000b, 0xc400008b01736e, 0x370000980000cc00000b, 0xbd000098017568,
  0xcc00008b000052, 0xb70000a0000052, 0xb7000091000075, 0xb900005100009f00000b, 0xb9000097017a6d,
  0x8c0000510000cc00000b, 0xc400008c017c6d, 0x680000510000d500000b, 0xc4017e91000068, 0xb9000090000074,
  0xbd00008c000074, 0xbd000098000068, 0x4c0000a00000bd00000b, 0xbd000098018368, 0x4c0000be00009f00000b,
  0xbe000097018568, 0x4c0000910000cc00000b, 0xc4000091018768, 0x4c00006d0000d500000b, 0xcc01899100004c,
  0xbd0000a000004c, 0xb8000092000073, 0xc400008b00006e, 0xb7000092000074, 0xb700009800006e,
  0x370000a00000c400000b, 0xbd0000a001904c, 0x370000c500009f00000b, 0xbe00009f01924c, 0xcc00009101754c,
  0xbd0000a001754c, 0x370000740000d500000b, 0xd500006d01964c, 0xc40000a0000037, 0xd5000067000052,
  0xae000086000078, 0xaf00008a000078, 0xb300008a000078, 0xae000091000076, 0xb2000091000075,
  0x760000af000090000015, 0x19fb3000090000075, 0xbd000086000075, 0xae000093000074, 0x750000b3000090000015,
  0x1a3b8000090000075, 0xbd00008b000075, 0xb2000092000074, 0xb4000074000090000015, 0x1a7b9000090000074,
  0x870000740000bd000015, 0xbd01a98c000074, 0x930000af000073000015, 0x1abb3000092000073, 0x920000b3000073000015,
  0x1adb8000092000073, 0xb4000091000073000015, 0x1afb9000091000073, 0x870000be000073000015, 0xbe01b18c000073,
  0xae00009800006f, 0xb200009800006e, 0x6f0000af000097000015, 0x1b5b300009700006e, 0xc400008600006e,
  0x6e0000b3000097000015, 0x1b8b800009700006e, 0xb400006d000097000015, 0x1bab900009700006d, 0x8700006d0000c4000015,
  0xc401bc8c00006d, 0x1bab9000090000074, 0x630000910000c4000015, 0xbd00009801bf68, 0x630000980000bd000015,
  0xbd00009801c168, 0x630000be000097000015, 0xbe00009701c368, 0xc400009101bf68, 0xae0000a0000053,
  0xb20000a0000052, 0xaf00009700006f, 0x1c8b300009f000052, 0xcc000086000052, 0xd5000062000052,
  0xab000092000076, 0x520000b300009f000015, 0xb300009701cd6e, 0xb400005100009f000015, 0xb400009701cf6d,
  0x870000510000cc000015, 0xc400008701d16d, 0x630000510000d5000015, 0xd501d368000051, 0xb4000090000074,
  0xbd000087000074, 0xbd000098000063, 0x470000a00000bd000015, 0xbd0000a001d84c, 0x470000be00009f000015,
  0xbe00009f01da4c, 0x470000910000cc000015, 0xcc00009101dc4c, 0x320000980000cc000015, 0xc40000a001de37,
  0x4700006d0000d5000015, 0xd500006d01e04c, 0xbd0000a0000047, 0xbe00009f000047, 0xcc000091000047,
  0xd500006d000047, 0xc40000a0000032, 0xae000086000077, 0xae00008b000076, 0xaf00008a000076,
  0xb200008b000075, 0xaf000090000076, 0xb7000086000075, 0xae00008d000074, 0x7500008b0000b2000024,
  0xb201ee91000075, 0xb3000090000075, 0x750000860000b7000024, 0xb701f191000075, 0xb8000090000075,
  0xb200008c000074, 0x1a6bd00008c000074, 0x18ebd000087000074, 0x8d0000af000073000024, 0x1f7b300008c000073,
  0x8c0000b3000073000024, 0xb301f992000073, 0xb400008b000073000024, 0xb401fb91000073, 0x870000b8000073000024,
  0xb801fd92000073, 0xb901fd91000073, 0xb300008c000073, 0xae000098000069, 0xb2000098000068,
  0x1c8b3000097000068, 0xc4000086000068, 0xb200009801826e, 0x680000b3000097000024, 0xb300009702066e,
  0x680000860000c4000024, 0xc4020891000068, 0xb4000067000097000024, 0xb4000097020a6d, 0x870000670000c4000024,
  0xc4000087020c6d, 0xb700009801d76e, 0x630000b8000097000024, 0xb8000097020f6e, 0x6300008b0000c4000024,
  0xc4021191000063, 0xb9000097020f6d, 0xc400008c02116d, 0xae0000a000004d, 0xb20000a000004c,
  0xaf00009f000053, 0x217b300009f00004c, 0xcc00008600004c, 0xd500006200004c, 0xb2000098018b68,
  0x4c0000b300009f000024, 0xb3000097021c68, 0x4c0000860000cc000024, 0xc4000086021e68, 0xb4000097000067,
  0xc4000087000067, 0xd5000063000051, 0xb700009801e263, 0x470000b800009f000024, 0xb8000097022463,
  0x4700008b0000cc000024, 0xc400008b022663, 0x470000670000d5000024, 0xd502286d000047, 0xaf00008d000073,
  0xc4000082000069, 0xc500009f000032, 0xcc000098000032, 0xd5000074000032, 0xc40000a0000023,
  0xae000086000070, 0xae00008b00006f, 0xaf00008a00006f, 0xb200008b00006e, 0xb300008a00006e,
  0xaf02349700006f, 0xb700008600006e, 0xae00008d00006d, 0x6e0000180000b2000096, 0x6e00008b00000c0238c3,
  0x239c400008b00006e, 0xb200008b023a75, 0x6e00008b0000b2023b39, 0xb2023c9800006e, 0x6e00000e00008a0000c3,
  0x4c00006d00000c023ed4, 0x6e0000b300008a023f39, 0xb300008a024075, 0xb302419700006e, 0x6e00000e0000b7000096,
  0x4c00006d00000c0243d4, 0x244c400008600006e, 0xb7000086024575, 0x6e0000860000b7024639, 0xb702479800006e,
  0x6e0000b800000c000096, 0x6e0000860000b7024939, 0xb200008b024a75, 0xb8024b9700006e, 0xb200008c00006d,
  0x1b00006d0000b2000096, 0x8c00006d00000c024ec3, 0x24fc400008c00006d, 0x8c00006d0000b2025039, 0xb200008c025174,
  0x1100006d00008a0000c3, 0xb400006d00008a025339, 0xb400008a025474, 0xb402559700006d, 0x1100006d0000b7000096,
  0x257c400008700006d, 0x8700006d0000b7025839, 0xb7000087025974, 0xb900006d00000c000096, 0x8700006d0000b7025b39,
  0xb300008c025c73, 0xb300008c00006c, 0xaf00008d025e73, 0x8c00000e00006c0000c3, 0x8c0000b300006c026039,
  0xb300008c026173, 0x1100008b00006c0000c3, 0xb400008b00006c026339, 0xb400008b026473, 0x110000b800006c000096,
  0x870000b800006c026639, 0xb8000087026773, 0xb900000e00006c000096, 0x870000b800006c026939, 0xb300008c026a73,
  0xae000091000069, 0xb2000091000068, 0xb3000090000068, 0xaf026e97000069, 0xbd000086000068,
  0x1b0000910000b2000072, 0x6800009100000c0271c3, 0x272c4000091000068, 0xb2000091027375, 0x680000910000b2027439,
  0xb2027598000068, 0x6800000e0000900000c3, 0x680000b3000090027739, 0xb3000090027875, 0xb3027997000068,
  0x6800000e0000bd000096, 0x27bc4000086000068, 0xbd000086027c75, 0x680000860000bd027d39, 0xbd027e98000068,
  0x680000be00000c000096, 0x6300008b0000bd028039, 0xb7000091028175, 0xbe028297000068, 0x920000180000b2000072,
  0x6800009100000c0284c3, 0x285c400008b00006e, 0x680000910000b2028639, 0xb2000092028774, 0x110000670000900000c3,
  0xb4000067000090028939, 0xb4000090028a74, 0xb4028b97000067, 0x110000670000bd000096, 0x28dc4000087000067,
  0x870000670000bd028e39, 0xbd000087028f74, 0x8c0000be00000c000072, 0x6300008b0000bd029139, 0xb8000092029273,
  0x6800009100000c0000c3, 0x680000910000b2029439, 0xb3000092029573, 0xb4000091028a73, 0x1100008b0000bd000072,
  0x6300008b0000bd029839, 0xbe000087029973, 0xab00008c00006f, 0x110000910000b7000072, 0x29cc4000091000063,
  0xb7000091029d75, 0x630000910000b7029e39, 0xb7029f98000063, 0x110000b8000090000072, 0x630000b800009002a139,
  0xb800009002a275, 0xb802a397000063, 0x298c400008b000063, 0xbd00008b02a575, 0x6300008b0000bd02a639,
  0xbd02a798000063, 0xb7000091029975, 0xbe02a997000063, 0x9200000e0000b7000072, 0x6800009100000c02abc3,
  0x2acc400008b00006e, 0x630000910000b702ad39, 0xb700009202ae74, 0xb900000e000090000072, 0x630000b800009002b039,
  0xb300008c02b173, 0x8c00000e0000bd000072, 0x2b3c4000086000068, 0x6300008b0000bd02b439, 0xbd00008c02b574,
  0x920000b800000c000072, 0x630000910000b702b739, 0xb800009202b873, 0xb900009100000c000072, 0x630000910000b702ba39,
  0xb900009102bb73, 0xbe00008c029273, 0xae0000a0000038, 0xb20000a0000037, 0xaf00009f00004d,
  0x2c0b300009f000037, 0xcc000086000037, 0xd5000062000037, 0xb20000a001984c, 0x370000b300009f000039,
  0xb300009f02c54c, 0x370000860000cc000039, 0xcc00008602c74c, 0xb400009f00004b, 0xcc00008700004b,
  0xd500006300004b, 0xb70000a0000047, 0xb800009f000047, 0xcc00008b000047, 0xd5000067000047,
  0xd500005e00004d, 0xb70000a0000032, 0xb800009f000032, 0xcc00008b000032, 0xd5000067000032,
  0xae000086000054, 0xae00008b000053, 0xaf00008a000053, 0xb200008b000052, 0x232b300008a000052,
  0xb7000086000052, 0xae00008d000051, 0x5200008b0000b2000055, 0x2dccc00008b000052, 0xb200008b02dd6e,
  0x520000b300008a000055, 0xb302df9f000052, 0xb300008a02e06e, 0x520000860000b7000055, 0x2e2cc000086000052,
  0xb700008602e36e, 0xb802e29f000052, 0xb200008b02e56e, 0xb200008c000051, 0xae00008d02e76d,
  0xb200008c02706d, 0xb400009f000051, 0xb400008a02ea6d, 0x870000510000b7000055, 0xb700008702ec6d,
  0xaf00008d00006c, 0xb400008b00006c, 0xb800008700006c, 0xb300008c000050, 0xae00009100004d,
  0xb200009100004c, 0xaf000090000069, 0x2f4b300009000004c, 0xbd00008600004c, 0xcc00009100004c,
  0xb200009102f768, 0xb300009f00004c, 0xb300009002f968, 0xbd000086021968, 0xbe00009f00004c,
  0xb700009102fc63, 0xb4000090000067, 0xbd000087000067, 0xb400008a00006d, 0xb700008700006d,
  0xab000087000070, 0xb700009101e463, 0xb800009002cd63, 0xbd00008b02ce63, 0xb700009101e363,
  0xbd000082000069, 0xab00008d00006e, 0xae000098000038, 0xb2000098000037, 0xaf00009000004d,
  0x30bb3000097000037, 0xc4000086000037, 0xd5000046000037, 0xcc000098000037, 0xb2000091030f4c,
  0xb300009f000037, 0xb300009003114c, 0xbd00008602c24c, 0xb7000091000047, 0xb400009000004b,
  0xbd00008700004b, 0xb8000090000047, 0xbd00008b000047, 0xb7000098000032, 0xb8000097000032,
  0xc400008b000032, 0xd500004b000032, 0xd5000042000038, 0xae000062000054, 0xae000067000053,
  0xaf000066000053, 0xab000087000054, 0xb7000062000052, 0xab00008c000053, 0xae000069000051,
  0xb300008a000052, 0xab00008d000052, 0xb2000068000051, 0x680000510000b2000079, 0xb203288c000051,
  0xb2032991000068, 0xb400008a000051, 0xb7000087000051, 0xb7032c91000063, 0xb8000090000063,
  0xaf00008d000050, 0xae00006d00004d, 0xb200006d00004c, 0xbd00006200004c, 0x4c00006d0000b2000079,
  0xb203338c00006d, 0xb203349100004c, 0xb300009000004c, 0xbd00008b000063, 0xb7000091000063,
  0xab000068000053, 0xb7030191000047, 0xb2000067000052, 0xae000074000038, 0xb2000074000037,
  0xaf00006c00004d, 0xaf033e97000038, 0xc4000062000037, 0xcc000046000037, 0xb200006d030a4c,
  0xb3000097000037, 0xb300006c03434c, 0xb400006c00004b, 0xbd00006300004b, 0xbd000067000047,
  0xb4000066000051, 0xab000063000054, 0xb700006d000047, 0xb800006c000047, 0xc4000067000032,
  0xbd00005e00004d, 0xab000087000077, 0xab00008c000076, 0xab00008d000075, 0xb7000074000032,
  0xb8000073000032, 0xbd000098000023, 0xcc00004b000032, 0xcc000042000038, 0xab000087000078,
  0x81000062000054, 0x8a00005e000053, 0x82000066000053, 0x81000067000053, 0x85000067000052,
  0x86000066000052, 0x8a000062000052, 0x81000069000051, 0xa200004c0000030000bc, 0x52000067000085035fa6,
  0x360b2000067000052, 0x52000086000066035fa6, 0x362b3000066000052, 0x363b7000086000052, 0x5200006200008a035fa6,
  0x365b300008a000052, 0x366b7000062000052, 0x365b200008b000052, 0x85000068000051, 0x9a0000680000030000bc,
  0x68000051000085036aa6, 0x36bb2000068000051, 0x770000870000030000bc, 0x87000051000066036da6, 0x36eb4000066000051,
  0x36fb7000087000051, 0x7600000800008a0000bc, 0x371a200004b0000060000bc, 0x3729b0000630000030000bc, 0x6300005100008a0373a6,
  0x374b400008a000051, 0x375b7000063000051, 0x7600008c0000030000bc, 0x6300005100008a0377a6, 0x378b200008c000051,
  0x86000068000050, 0x68000086000050036aa6, 0x37bbd000086000068, 0x37cb3000068000050, 0x87000067000050036da6,
  0x37eb4000067000050, 0x37fb8000087000050, 0x380bd000087000067, 0x7600008b0000060000bc, 0x3829b0000630000030000bc,
  0x6300008b0000500383a6, 0x384b8000063000050, 0x385b400008b000050, 0x386bd00008b000063, 0x6300008b0000500377a6,
  0x388bd000086000068, 0x389b300008c000050, 0x8100006d00004d, 0x8500006d00004c, 0x8600006c00004c,
  0x9000006200004c, 0x4c00006d000085035fa6, 0x38fb200006d00004c, 0x770000860000060000bc, 0x391a200004c0000030000bc,
  0x4c00008600006c0392a6, 0x393bd00008600004c, 0x394b300006c00004c, 0x3719b0000620000060000bc, 0x396a200004c0000030000bc,
  0x4c0000620000900397a6, 0x398bd00006200004c, 0x399b300009000004c, 0x47000067000090035fa6, 0x39bb200009100004c,
  0x4c00006d000085036aa6, 0x39db2000067000052, 0x8700004b00006c036da6, 0x39fb400006c00004b, 0x3a0b800008700006c,
  0x3a1bd00008700004b, 0x6300004b0000900373a6, 0x3a3b400009000004b, 0x3a4b8000090000063, 0x3a5bd00006300004b,
  0x470000670000900377a6, 0x3a7b200008b00006e, 0x39fb4000066000051, 0x3a9b700008700006d, 0x470000670000900383a6,
  0x3abb400008a00006d, 0x3acb7000091000063, 0x7e000068000053, 0x9a0000670000060000bc, 0x3afa30000470000030000bc,
  0x4700006d00008a03b0a6, 0x3b1b400008a00006d, 0x3b2b700006d000047, 0x382a30000470000030000bc, 0x4700008b00006c03b4a6,
  0x3b5b800006c000047, 0x3b6b400008b00006c, 0x3b7bd00008b000047, 0x4700006700009003b0a6, 0x3b9b8000090000047,
  0x3bab4000090000067, 0x3bbbd000067000047, 0x4700006700009003b4a6, 0x3bdb400008a00006d, 0x3beb7000091000047,
  0x4700006d00008a036aa6, 0x3c0b2000067000052, 0x4700008b00006c0377a6, 0x3c2bd000086000068, 0x3c3b300008c00006c,
  0x47000067000090036aa6, 0x3c5bd00006200004c, 0x3c6b3000090000068, 0x3c0b200008b00006e, 0x4700006d00008a0377a6,
  0x3c9b200008c00006d, 0x3c5b2000091000068, 0x81000074000038, 0x85000074000037, 0x86000073000037,
  0x97000062000037, 0x9f000046000037, 0x38cb2000074000037, 0xb3000073000037, 0x8600006c03d24c,
  0x9000006203434c, 0x8a00006d000047, 0x8700006c00004b, 0x9000006300004b, 0x90000067000047,
  0x87000066000051, 0x8a000063000051, 0x7e000063000054, 0x8b00006c000047, 0x97000067000032,
  0x8a000074000032, 0x82000069000050, 0x9000005e00004d, 0x7e000069000052, 0x8b000073000032,
  0x9f00004b000032, 0x90000074000023, 0x9f000042000038]

def diagramRows1 : List ℕ := [
  0x11353db0052, 0x1136fda0052, 0x11376d90052, 0x11377d80052, 0x11393d10052, 0x1139ad00052,
  0x1139bcf0052, 0x113a2c80052, 0x113a3c70052, 0x113a4c00052, 0x11d52db0052, 0x11d6eda0052,
  0x11d75d90052, 0x11d77d70052, 0x11d92d10052, 0x11d99d00052, 0x11d9bce0052, 0x11da1c80052,
  0x11da3c60052, 0x11da4bf0052, 0x12151db000a, 0x1216dda000a, 0x12174d9000a, 0x12177d6000a,
  0x12191d1000a, 0x12198d0000a, 0x1219bcd000a, 0x121a0c8000a, 0x121a3c5000a, 0x121a4be000a,
  0x12250db000a, 0x1226cda000a, 0x12273d9000a, 0x12277d50069, 0x12290d1000a, 0x12297d0000a,
  0x1229bcc000a, 0x1229fc8000a, 0x122a3c4000a, 0x122a4bd000a, 0x12c4cdb0052, 0x12c68da0052,
  0x12c75d80034, 0x12c76d70034, 0x12c8cd10052, 0x12c99cf0034, 0x12c9ace0034, 0x12ca1c70034,
  0x12ca2c60034, 0x12ca4b90052, 0x1304bdb000a, 0x13067da000a, 0x13074d80013, 0x13076d60013,
  0x1308bd1000a, 0x13098cf0013, 0x1309acd0013, 0x130a0c70013, 0x130a2c50013, 0x130a4b8000a,
  0x1314adb000a, 0x13166da000a, 0x13173d80013, 0x13176d50069, 0x1318ad1000a, 0x13197cf0013,
  0x1319acc0013, 0x1319fc70013, 0x131a2c40013, 0x131a4b7000a, 0x13546db000a, 0x13562da000a,
  0x13574d70012, 0x13575d60012, 0x13586d1000a, 0x13598ce0012, 0x13599cd0012, 0x135a0c60012,
  0x135a1c50012, 0x135a4b3000a, 0x13645db000a, 0x13661da000a, 0x13673d70012, 0x13675d5005c,
  0x13685d1000a, 0x13697ce0012, 0x13699cc0012, 0x1369fc60012, 0x136a1c40012, 0x136a4b2000a,
  0x13741db0052, 0x1375dda0052, 0x13773d60068, 0x13774d50067, 0x13781d10052, 0x13797cd0065,
  0x13798cc0064, 0x1379fc50063, 0x137a0c40061, 0x137a4ae0052, 0x14168d90052, 0x1416ed80034,
  0x1416fd70012, 0x1418cd00052, 0x14192cf0034, 0x14193ce005f, 0x141a1c0005f, 0x141a2bf0034,
  0x141a3b90052, 0x14567d9000a, 0x1456dd80013, 0x1456fd6005e, 0x1458bd0000a, 0x14591cf0013,
  0x14593cd005d, 0x145a0c0005d, 0x145a2be0013, 0x145a3b8000a, 0x14666d9000a, 0x1466cd80013,
  0x1466fd5005c, 0x1468ad0000a, 0x14690cf0013, 0x14693cc005b, 0x1469fc0005a, 0x146a2bd0013,
  0x146a3b7000a, 0x14a62d9000a, 0x14a6dd70012, 0x14a6ed6002b, 0x14a86d0000a, 0x14a91ce0012,
  0x14a92cd001e, 0x14aa0bf001e, 0x14aa1be0012, 0x14aa3b3000a, 0x14b61d9000a, 0x14b6cd70012,
  0x14b6ed50059, 0x14b85d0000a, 0x14b90ce0012, 0x14b92cc0037, 0x14b9fbf0023, 0x14ba1bd0012,
  0x14ba3b2000a, 0x14c5dd90052, 0x14c6cd60058, 0x14c6dd50057, 0x14c81d00052, 0x14c90cd0046,
  0x14c91cc0055, 0x14c9fbe0054, 0x14ca0bd0053, 0x14ca3ae0052, 0x15062d80013, 0x15067d70012,
  0x15068d60051, 0x15086cf0013, 0x1508bce0012, 0x1508ccd0050, 0x150a0b9004f, 0x150a1b80012,
  0x150a2b30013, 0x15161d80013, 0x15166d70012, 0x15168d5004e, 0x15185cf0013, 0x1518ace0012,
  0x1518ccc004c, 0x1519fb9004a, 0x151a1b70012, 0x151a2b20013, 0x1525dd80034, 0x15266d6003f,
  0x15267d50048, 0x15281cf0034, 0x1528acd0046, 0x1528bcc0045, 0x1529fb80044, 0x152a0b70043,
  0x152a2ae0034, 0x1535dd70012, 0x15361d60042, 0x15362d50041, 0x15381ce0012, 0x15385cd003f,
  0x15386cc003e, 0x1539fb3003c, 0x153a0b2003b, 0x153a1ae0039, 0x15d8cc8000a, 0x15d92c70013,
  0x15d93c60012, 0x15d99c00012, 0x15d9abf0013, 0x15d9bb9000a, 0x1618bc80013, 0x16191c70012,
  0x16193c5001e, 0x16198c0001e, 0x1619abe0012, 0x1619bb80013, 0x1628ac80013, 0x16290c70012,
  0x16293c40037, 0x16297c00023, 0x1629abd0012, 0x1629bb70013, 0x16686c80013, 0x16691c60030,
  0x16692c50030, 0x16698bf0035, 0x16699be0035, 0x1669bb30013, 0x16785c80013, 0x16790c60030,
  0x16792c40030, 0x16797bf0036, 0x16799bd0035, 0x1679bb20013, 0x16881c8000a, 0x16890c50030,
  0x16891c40030, 0x16897be0036, 0x16898bd0035, 0x1689bae0034, 0x16c86c70012, 0x16c8bc60030,
  0x16c8cc50030, 0x16c98b90032, 0x16c99b8002d, 0x16c9ab30031, 0x16d85c70012, 0x16d8ac60030,
  0x16d8cc40033, 0x16d97b90032, 0x16d99b7002d, 0x16d9ab20031, 0x16e81c70013, 0x16e8ac50030,
  0x16e8bc4002f, 0x16e97b8002e, 0x16e98b7002d, 0x16e9aae002c, 0x16f81c60012, 0x16f85c5002b,
  0x16f86c4002a, 0x16f97b30028, 0x16f98b20027, 0x16f99ae0025, 0x17386c00023, 0x1738bbf0022,
  0x1738cbe0022, 0x17391b90021, 0x17392b80020, 0x17393b3001f, 0x17485c0001e, 0x1748abf001d,
  0x1748cbd001d, 0x17490b9001c, 0x17492b7001b, 0x17493b2001a, 0x17581c00012, 0x1758abe0018,
  0x1758bbd0018, 0x17590b80017, 0x17591b70016, 0x17593ae0015, 0x17681bf0013, 0x17685be0012,
  0x17686bd0011, 0x17690b3000f, 0x17691b2000e, 0x17692ae000c, 0x17781b9000a, 0x17785b80009,
  0x17786b70008, 0x1778ab30006, 0x1778bb20004, 0x1778cae0002]

def diagramRows2 : List ℕ := [
  0x21253db0052, 0x2126fda0052, 0x21276d90052, 0x21277d80052, 0x21293d10052, 0x2129ad00052,
  0x2129bcf0052, 0x212a2c80052, 0x212a3c70052, 0x212a4c00052, 0x21c52db0052, 0x21c6eda0052,
  0x21c75d90052, 0x21c77d70052, 0x21c92d10052, 0x21c99d00052, 0x21c9bce0052, 0x21ca1c80052,
  0x21ca3c60052, 0x21ca4bf0052, 0x22051db0052, 0x2206dda0052, 0x22074d90052, 0x22077d6000a,
  0x22091d10052, 0x22098d00052, 0x2209bcd0052, 0x220a0c80052, 0x220a3c50052, 0x220a4be0052,
  0x2224fdb0052, 0x2226bda0052, 0x22272d90052, 0x22277d400d2, 0x2228fd10052, 0x22296d00052,
  0x2229bcb006a, 0x2229ec80052, 0x222a3c3006a, 0x222a4bc006a, 0x22b4cdb0052, 0x22b68da0052,
  0x22b75d80034, 0x22b76d70034, 0x22b8cd10052, 0x22b99cf0034, 0x22b9ace0034, 0x22ba1c70034,
  0x22ba2c60034, 0x22ba4b90052, 0x22f4bdb0052, 0x22f67da0052, 0x22f74d80034, 0x22f76d60013,
  0x22f8bd10052, 0x22f98cf0034, 0x22f9acd0034, 0x22fa0c70034, 0x22fa2c50034, 0x22fa4b80052,
  0x23149db0052, 0x23165da0052, 0x23172d80034, 0x23176d400d2, 0x23189d10052, 0x23196cf0034,
  0x2319acb0070, 0x2319ec70034, 0x231a2c30070, 0x231a4b6006a, 0x23446db0052, 0x23462da0052,
  0x23474d70012, 0x23475d60012, 0x23486d10052, 0x23498ce0012, 0x23499cd0012, 0x234a0c60012,
  0x234a1c50012, 0x234a4b30052, 0x23644db0052, 0x23660da0052, 0x23672d70012, 0x23675d400c9,
  0x23684d10052, 0x23696ce0012, 0x23699cb0071, 0x2369ec60012, 0x236a1c30071, 0x236a4b1006a,
  0x23740db0052, 0x2375cda0052, 0x23772d60068, 0x23774d400d1, 0x23780d10052, 0x23796cd0068,
  0x23798cb00cf, 0x2379ec500cd, 0x237a0c300cb, 0x237a4ad00bd, 0x24068d90052, 0x2406ed80034,
  0x2406fd70012, 0x2408cd00052, 0x24092cf0034, 0x24093ce005f, 0x240a1c0005f, 0x240a2bf0034,
  0x240a3b90052, 0x24467d90052, 0x2446dd80034, 0x2446fd6005e, 0x2448bd00052, 0x24491cf0034,
  0x24493cd005d, 0x244a0c0005d, 0x244a2be0034, 0x244a3b80052, 0x24665d90052, 0x2466bd80034,
  0x2466fd400c9, 0x24689d00052, 0x2468fcf0034, 0x24693cb00c8, 0x2469ec000c7, 0x246a2bc0070,
  0x246a3b6006a, 0x24962d90052, 0x2496dd70012, 0x2496ed6002b, 0x24986d00052, 0x24991ce0012,
  0x24992cd001e, 0x249a0bf001e, 0x249a1be0012, 0x249a3b30052, 0x24b60d90052, 0x24b6bd70012,
  0x24b6ed400c6, 0x24b84d00052, 0x24b8fce0012, 0x24b92cb00a7, 0x24b9ebf008c, 0x24ba1bc0071,
  0x24ba3b1006a, 0x24c5cd90052, 0x24c6bd60058, 0x24c6dd400c5, 0x24c80d00052, 0x24c8fcd0058,
  0x24c91cb00c3, 0x24c9ebe00c1, 0x24ca0bc00bf, 0x24ca3ad00bd, 0x24f62d80034, 0x24f67d70012,
  0x24f68d60051, 0x24f86cf0034, 0x24f8bce0012, 0x24f8ccd0050, 0x24fa0b9004f, 0x24fa1b80012,
  0x24fa2b30034, 0x25160d80034, 0x25165d70012, 0x25168d400bc, 0x25184cf0034, 0x25189ce0012,
  0x2518ccb00ba, 0x2519eb900b8, 0x251a1b60071, 0x251a2b10070, 0x2525cd80034, 0x25265d6003f,
  0x25267d400b6, 0x25280cf0034, 0x25289cd003f, 0x2528bcb00b4, 0x2529eb800b3, 0x252a0b600b1,
  0x252a2ad009d, 0x2535cd70012, 0x25360d60042, 0x25362d400af, 0x25380ce0012, 0x25384cd0042,
  0x25386cb00ad, 0x2539eb300ab, 0x253a0b100a9, 0x253a1ad00a8, 0x25c8cc80052, 0x25c92c70034,
  0x25c93c6005f, 0x25c99c0005f, 0x25c9abf0034, 0x25c9bb90052, 0x2608bc80052, 0x26091c70034,
  0x26093c5005d, 0x26098c0005d, 0x2609abe0034, 0x2609bb80052, 0x26289c80052, 0x2628fc70034,
  0x26293c300a7, 0x26296c0008c, 0x2629abc0071, 0x2629bb60070, 0x26586c80052, 0x26591c60012,
  0x26592c5001e, 0x26598bf001e, 0x26599be0012, 0x2659bb30052, 0x26784c80052, 0x2678fc60012,
  0x26792c300a6, 0x26796bf00a5, 0x26799bc00a4, 0x2679bb10070, 0x26880c80052, 0x2688fc50051,
  0x26891c300a2, 0x26896be00a0, 0x26898bc009e, 0x2689bad009d, 0x26b86c70034, 0x26b8bc60012,
  0x26b8cc50050, 0x26b98b9004f, 0x26b99b80012, 0x26b9ab30034, 0x26d84c70034, 0x26d89c60012,
  0x26d8cc3009c, 0x26d96b9009a, 0x26d99b60098, 0x26d9ab10071, 0x26e80c70034, 0x26e89c5002b,
  0x26e8bc30097, 0x26e96b80096, 0x26e98b60094, 0x26e9aad0070, 0x26f80c60012, 0x26f84c5005e,
  0x26f86c30092, 0x26f96b30090, 0x26f98b1008e, 0x26f99ad008d, 0x27286c0008c, 0x2728bbf008b,
  0x2728cbe008a, 0x27291b90088, 0x27292b80086, 0x27293b30084, 0x27484c0005d, 0x27489bf001e,
  0x2748cbc0082, 0x2748fb90081, 0x27492b6007f, 0x27493b1007d, 0x27580c0005f, 0x27589be0012,
  0x2758bbc007c, 0x2758fb8007a, 0x27591b60078, 0x27593ad0076, 0x27680bf0034, 0x27684be0013,
  0x27686bc0075, 0x2768fb30073, 0x27691b10071, 0x27692ad0070, 0x27780b90052, 0x27784b8000a,
  0x27786b6006f, 0x27789b3006d, 0x2778bb1006c, 0x2778cad006a]

def diagramRows3 : List ℕ := [
  0x30f53db0052, 0x30f6fda0052, 0x30f76d90052, 0x30f77d80052, 0x30f93d10052, 0x30f9ad00052,
  0x30f9bcf0052, 0x30fa2c80052, 0x30fa3c70052, 0x30fa4c00052, 0x31952db0052, 0x3196eda0052,
  0x31975d90052, 0x31977d70052, 0x31992d10052, 0x31999d00052, 0x3199bce0052, 0x319a1c80052,
  0x319a3c60052, 0x319a4bf0052, 0x32050db0052, 0x3206cda0052, 0x32073d90052, 0x32077d50069,
  0x32090d10052, 0x32097d00052, 0x3209bcc0052, 0x3209fc80052, 0x320a3c40052, 0x320a4bd0052,
  0x3214fdb0052, 0x3216bda0052, 0x32172d90052, 0x32177d400d2, 0x3218fd10052, 0x32196d00052,
  0x3219bcb00bd, 0x3219ec80052, 0x321a3c300bd, 0x321a4bc00bd, 0x3284cdb0052, 0x32868da0052,
  0x32875d80034, 0x32876d70034, 0x3288cd10052, 0x32899cf0034, 0x3289ace0034, 0x328a1c70034,
  0x328a2c60034, 0x328a4b90052, 0x32f4adb0052, 0x32f66da0052, 0x32f73d80034, 0x32f76d50069,
  0x32f8ad10052, 0x32f97cf0034, 0x32f9acc0034, 0x32f9fc70034, 0x32fa2c40034, 0x32fa4b70052,
  0x33049db0052, 0x33065da0052, 0x33072d80034, 0x33076d400d2, 0x33089d10052, 0x33096cf0034,
  0x3309acb009d, 0x3309ec70034, 0x330a2c3009d, 0x330a4b600bd, 0x33445db0052, 0x33461da0052,
  0x33473d70012, 0x33475d5005c, 0x33485d10052, 0x33497ce0012, 0x33499cc0012, 0x3349fc60012,
  0x334a1c40012, 0x334a4b20052, 0x33544db0052, 0x33560da0052, 0x33572d70012, 0x33575d400c9,
  0x33584d10052, 0x33596ce0012, 0x33599cb0071, 0x3359ec60012, 0x335a1c30071, 0x335a4b100bd,
  0x3373ddb0052, 0x33759da0052, 0x33772d50130, 0x33773d4012f, 0x3377dd10052, 0x33796cc012d,
  0x33797cb012c, 0x3379ec4012b, 0x3379fc30129, 0x337a4aa011d, 0x33d68d90052, 0x33d6ed80034,
  0x33d6fd70012, 0x33d8cd00052, 0x33d92cf0034, 0x33d93ce005f, 0x33da1c0005f, 0x33da2bf0034,
  0x33da3b90052, 0x34466d90052, 0x3446cd80034, 0x3446fd50069, 0x3448ad00052, 0x34490cf0034,
  0x34493cc005b, 0x3449fc0005a, 0x344a2bd0034, 0x344a3b70052, 0x34565d90052, 0x3456bd80034,
  0x3456fd400d2, 0x34589d00052, 0x3458fcf0034, 0x34593cb00c8, 0x3459ec000c7, 0x345a2bc009d,
  0x345a3b600bd, 0x34961d90052, 0x3496cd70012, 0x3496ed5005c, 0x34985d00052, 0x34990ce0012,
  0x34992cc0037, 0x3499fbf0023, 0x349a1bd0012, 0x349a3b20052, 0x34a60d90052, 0x34a6bd70012,
  0x34a6ed400c9, 0x34a84d00052, 0x34a8fce0012, 0x34a92cb00a7, 0x34a9ebf008c, 0x34aa1bc0071,
  0x34aa3b100bd, 0x34c59d90052, 0x34c6bd50127, 0x34c6cd40126, 0x34c7dd00052, 0x34c8fcc0124,
  0x34c90cb0123, 0x34c9ebd0121, 0x34c9fbc011f, 0x34ca3aa011d, 0x34f61d80034, 0x34f66d70012,
  0x34f68d5011c, 0x34f85cf0034, 0x34f8ace0012, 0x34f8ccc011b, 0x34f9fb9011a, 0x34fa1b70012,
  0x34fa2b20034, 0x35060d80034, 0x35065d70012, 0x35068d40119, 0x35084cf0034, 0x35089ce0012,
  0x3508ccb0117, 0x3509eb90115, 0x350a1b60071, 0x350a2b1009d, 0x35259d80034, 0x35265d50107,
  0x35266d4010a, 0x3527dcf0034, 0x35289cc0113, 0x3528acb0111, 0x3529eb7010f, 0x3529fb6010d,
  0x352a2aa0101, 0x35359d70012, 0x35360d5010c, 0x35361d4010b, 0x3537dce0012, 0x35384cc0107,
  0x35385cb010a, 0x3539eb20109, 0x3539fb10107, 0x353a1aa0106, 0x3598cc80052, 0x35992c70034,
  0x35993c6005f, 0x35999c0005f, 0x3599abf0034, 0x3599bb90052, 0x3608ac80052, 0x36090c70034,
  0x36093c4005b, 0x36097c0005a, 0x3609abd0034, 0x3609bb70052, 0x36189c80052, 0x3618fc70034,
  0x36193c300c8, 0x36196c000c7, 0x3619abc009d, 0x3619bb600bd, 0x36585c80052, 0x36590c60012,
  0x36592c40037, 0x36597bf0023, 0x36599bd0012, 0x3659bb20052, 0x36684c80052, 0x3668fc60012,
  0x36692c300a7, 0x36696bf008c, 0x36699bc0071, 0x3669bb100bd, 0x3687dc80052, 0x3688fc40105,
  0x36890c30104, 0x36896bd0103, 0x36897bc0102, 0x3689baa0101, 0x36b85c70034, 0x36b8ac60012,
  0x36b8cc40100, 0x36b97b900ff, 0x36b99b70012, 0x36b9ab20034, 0x36c84c70034, 0x36c89c60012,
  0x36c8cc300fe, 0x36c96b900fc, 0x36c99b60071, 0x36c9ab1009d, 0x36e7dc70034, 0x36e89c400fa,
  0x36e8ac300f8, 0x36e96b700f6, 0x36e97b600f5, 0x36e9aaa009d, 0x36f7dc60012, 0x36f84c400f1,
  0x36f85c300f4, 0x36f96b200f3, 0x36f97b100f1, 0x36f99aa00f0, 0x37285c000c7, 0x3728abf008c,
  0x3728cbd00ef, 0x37290b900ee, 0x37292b700ec, 0x37293b200eb, 0x37384c0005a, 0x37389bf0023,
  0x3738cbc00e9, 0x3738fb900e7, 0x37392b600e5, 0x37393b100e4, 0x3757dc0005f, 0x37589bd00e3,
  0x3758abc00e2, 0x3758fb700e0, 0x37590b600de, 0x37593aa00dc, 0x3767dbf0034, 0x37684bd00d8,
  0x37685bc00db, 0x3768fb200da, 0x37690b100d8, 0x37692aa009d, 0x3777db90052, 0x37784b700d5,
  0x37785b600d7, 0x37789b200d5, 0x3778ab100d4, 0x3778caa00bd]

def diagramRows4 : List ℕ := [
  0x40953db0052, 0x4096fda0052, 0x40976d90052, 0x40977d80052, 0x40993d10052, 0x4099ad00052,
  0x4099bcf0052, 0x409a2c80052, 0x409a3c70052, 0x409a4c00052, 0x41951db0052, 0x4196dda0052,
  0x41974d90052, 0x41977d6000a, 0x41991d10052, 0x41998d00052, 0x4199bcd0052, 0x419a0c80052,
  0x419a3c50052, 0x419a4be0052, 0x41c50db0052, 0x41c6cda0052, 0x41c73d90052, 0x41c77d50069,
  0x41c90d10052, 0x41c97d00052, 0x41c9bcc0052, 0x41c9fc80052, 0x41ca3c40052, 0x41ca4bd0052,
  0x41d4fdb0052, 0x41d6bda0052, 0x41d72d90052, 0x41d77d400d2, 0x41d8fd10052, 0x41d96d00052,
  0x41d9bcb00bd, 0x41d9ec80052, 0x41da3c300bd, 0x41da4bc00bd, 0x4284bdb0052, 0x42867da0052,
  0x42874d80034, 0x42876d60013, 0x4288bd10052, 0x42898cf0034, 0x4289acd0034, 0x428a0c70034,
  0x428a2c50034, 0x428a4b80052, 0x42b4adb0052, 0x42b66da0052, 0x42b73d80034, 0x42b76d50069,
  0x42b8ad10052, 0x42b97cf0034, 0x42b9acc0034, 0x42b9fc70034, 0x42ba2c40034, 0x42ba4b70052,
  0x42c49db0052, 0x42c65da0052, 0x42c72d80034, 0x42c76d400d2, 0x42c89d10052, 0x42c96cf0034,
  0x42c9acb009d, 0x42c9ec70034, 0x42ca2c3009d, 0x42ca4b600bd, 0x43441db0052, 0x4345dda0052,
  0x43473d60179, 0x43474d50179, 0x43481d10052, 0x43497cd0179, 0x43498cc0179, 0x4349fc50179,
  0x434a0c40179, 0x434a4ae0052, 0x43540db0052, 0x4355cda0052, 0x43572d60179, 0x43574d40199,
  0x43580d10052, 0x43596cd0179, 0x43598cb0179, 0x4359ec50179, 0x435a0c30179, 0x435a4ad00bd,
  0x4363ddb0052, 0x43659da0052, 0x43672d50198, 0x43673d40197, 0x4367dd10052, 0x43696cc0195,
  0x43697cb0194, 0x4369ec40193, 0x4369fc30191, 0x436a4aa011d, 0x43d67d90052, 0x43d6dd80034,
  0x43d6fd6005e, 0x43d8bd00052, 0x43d91cf0034, 0x43d93cd005d, 0x43da0c0005d, 0x43da2be0034,
  0x43da3b80052, 0x44066d90052, 0x4406cd80034, 0x4406fd50069, 0x4408ad00052, 0x44090cf0034,
  0x44093cc005b, 0x4409fc0005a, 0x440a2bd0034, 0x440a3b70052, 0x44165d90052, 0x4416bd80034,
  0x4416fd400d2, 0x44189d00052, 0x4418fcf0034, 0x44193cb00c8, 0x4419ec000c7, 0x441a2bc009d,
  0x441a3b600bd, 0x4495dd90052, 0x4496cd60179, 0x4496dd5018f, 0x44981d00052, 0x44990cd0179,
  0x44991cc018e, 0x4499fbe018e, 0x449a0bd0179, 0x449a3ae0052, 0x44a5cd90052, 0x44a6bd60179,
  0x44a6dd4018d, 0x44a80d00052, 0x44a8fcd0179, 0x44a91cb018d, 0x44a9ebe018c, 0x44aa0bc0179,
  0x44aa3ad00bd, 0x44b59d90052, 0x44b6bd5018b, 0x44b6cd4018a, 0x44b7dd00052, 0x44b8fcc0176,
  0x44b90cb0188, 0x44b9ebd0186, 0x44b9fbc0184, 0x44ba3aa011d, 0x44f5dd80034, 0x44f66d60179,
  0x44f67d50182, 0x44f81cf0034, 0x44f8acd0179, 0x44f8bcc0181, 0x44f9fb80180, 0x44fa0b70179,
  0x44fa2ae0034, 0x4505cd80034, 0x45065d60179, 0x45067d4017f, 0x45080cf0034, 0x45089cd0179,
  0x4508bcb017d, 0x4509eb8017b, 0x450a0b60179, 0x450a2ad009d, 0x45159d80034, 0x45165d50178,
  0x45166d40177, 0x4517dcf0034, 0x45189cc0176, 0x4518acb0174, 0x4519eb70172, 0x4519fb60170,
  0x451a2aa0101, 0x45359d60042, 0x4535cd5010c, 0x4535dd4016e, 0x4537dcd0042, 0x45380cc010c,
  0x45381cb016d, 0x4539eae016c, 0x4539fad010c, 0x453a0aa016a, 0x4598bc80052, 0x45991c70034,
  0x45993c5005d, 0x45998c0005d, 0x4599abe0034, 0x4599bb80052, 0x45c8ac80052, 0x45c90c70034,
  0x45c93c4005b, 0x45c97c0005a, 0x45c9abd0034, 0x45c9bb70052, 0x45d89c80052, 0x45d8fc70034,
  0x45d93c300c8, 0x45d96c000c7, 0x45d9abc009d, 0x45d9bb600bd, 0x46581c80052, 0x46590c5015b,
  0x46591c40169, 0x46597be0168, 0x46598bd0167, 0x4659bae0052, 0x46680c80052, 0x4668fc5015b,
  0x46691c30166, 0x46696be0165, 0x46698bc0164, 0x4669bad00bd, 0x4677dc80052, 0x4678fc40157,
  0x46790c30163, 0x46796bd0162, 0x46797bc0160, 0x4679baa011d, 0x46b81c70034, 0x46b8ac5015b,
  0x46b8bc40157, 0x46b97b8015e, 0x46b98b7015c, 0x46b9aae0034, 0x46c80c70034, 0x46c89c5015b,
  0x46c8bc3015a, 0x46c96b80159, 0x46c98b60158, 0x46c9aad009d, 0x46d7dc70034, 0x46d89c40157,
  0x46d8ac30155, 0x46d96b70154, 0x46d97b60153, 0x46d9aaa0101, 0x46f7dc5005e, 0x46f80c4014f,
  0x46f81c30152, 0x46f96ae0151, 0x46f97ad014f, 0x46f98aa014e, 0x47281c000c7, 0x4728abe014d,
  0x4728bbd014b, 0x47290b80149, 0x47291b70148, 0x47293ae0146, 0x47380c0005a, 0x47389be0144,
  0x4738bbc0142, 0x4738fb80141, 0x47391b60140, 0x47393ad013f, 0x4747dc0005d, 0x47489bd013e,
  0x4748abc013d, 0x4748fb7013c, 0x47490b6013b, 0x47493aa013a, 0x4767dbe0013, 0x47680bd0136,
  0x47681bc0139, 0x4768fae0138, 0x47690ad0136, 0x47691aa0135, 0x4777db8000a, 0x47780b70132,
  0x47781b60134, 0x47789ae0133, 0x4778aad0132, 0x4778baa0131]

def diagramRows5 : List ℕ := [
  0x50952db0052, 0x5096eda0052, 0x50975d90052, 0x50977d70052, 0x50992d10052, 0x50999d00052,
  0x5099bce0052, 0x509a1c80052, 0x509a3c60052, 0x509a4bf0052, 0x50f51db0052, 0x50f6dda0052,
  0x50f74d90052, 0x50f77d6000a, 0x50f91d10052, 0x50f98d00052, 0x50f9bcd0052, 0x50fa0c80052,
  0x50fa3c50052, 0x50fa4be0052, 0x51250db0052, 0x5126cda0052, 0x51273d90052, 0x51277d50069,
  0x51290d10052, 0x51297d00052, 0x5129bcc0052, 0x5129fc80052, 0x512a3c40052, 0x512a4bd0052,
  0x5134fdb0052, 0x5136bda0052, 0x51372d90052, 0x51377d400d2, 0x5138fd10052, 0x51396d00052,
  0x5139bcb00bd, 0x5139ec80052, 0x513a3c300bd, 0x513a4bc00bd, 0x52846db0052, 0x52862da0052,
  0x52874d70012, 0x52875d60012, 0x52886d10052, 0x52898ce0012, 0x52899cd0012, 0x528a0c60012,
  0x528a1c50012, 0x528a4b30052, 0x52b45db0052, 0x52b61da0052, 0x52b73d70012, 0x52b75d5005c,
  0x52b85d10052, 0x52b97ce0012, 0x52b99cc0012, 0x52b9fc60012, 0x52ba1c40012, 0x52ba4b20052,
  0x52c44db0052, 0x52c60da0052, 0x52c72d70012, 0x52c75d400c9, 0x52c84d10052, 0x52c96ce0012,
  0x52c99cb0071, 0x52c9ec60012, 0x52ca1c30071, 0x52ca4b100bd, 0x52f41db0052, 0x52f5dda0052,
  0x52f73d60179, 0x52f74d50179, 0x52f81d10052, 0x52f97cd0179, 0x52f98cc0179, 0x52f9fc50179,
  0x52fa0c40179, 0x52fa4ae0052, 0x53040db0052, 0x5305cda0052, 0x53072d60179, 0x53074d40199,
  0x53080d10052, 0x53096cd0179, 0x53098cb0179, 0x5309ec50179, 0x530a0c30179, 0x530a4ad00bd,
  0x5313ddb0052, 0x53159da0052, 0x53172d501e6, 0x53173d401e5, 0x5317dd10052, 0x53196cc01e2,
  0x53197cb01e4, 0x5319ec401e3, 0x5319fc301e2, 0x531a4aa011d, 0x53d62d90052, 0x53d6dd70012,
  0x53d6ed6002b, 0x53d86d00052, 0x53d91ce0012, 0x53d92cd001e, 0x53da0bf001e, 0x53da1be0012,
  0x53da3b30052, 0x54061d90052, 0x5406cd70012, 0x5406ed5005c, 0x54085d00052, 0x54090ce0012,
  0x54092cc0037, 0x5409fbf0023, 0x540a1bd0012, 0x540a3b20052, 0x54160d90052, 0x5416bd70012,
  0x5416ed400c9, 0x54184d00052, 0x5418fce0012, 0x54192cb00a7, 0x5419ebf008c, 0x541a1bc0071,
  0x541a3b100bd, 0x5445dd90052, 0x5446cd60179, 0x5446dd5018f, 0x54481d00052, 0x54490cd0179,
  0x54491cc018e, 0x5449fbe018e, 0x544a0bd0179, 0x544a3ae0052, 0x5455cd90052, 0x5456bd60179,
  0x5456dd40199, 0x54580d00052, 0x5458fcd0179, 0x54591cb018d, 0x5459ebe018c, 0x545a0bc0179,
  0x545a3ad00bd, 0x54659d90052, 0x5466bd501e2, 0x5466cd401e1, 0x5467dd00052, 0x5468fcc01df,
  0x54690cb01dd, 0x5469ebd01db, 0x5469fbc01d9, 0x546a3aa011d, 0x54f5dd70012, 0x54f61d60179,
  0x54f62d501d7, 0x54f81ce0012, 0x54f85cd0179, 0x54f86cc01d6, 0x54f9fb301d5, 0x54fa0b2019e,
  0x54fa1ae019d, 0x5505cd70012, 0x55060d60179, 0x55062d401d4, 0x55080ce0012, 0x55084cd0179,
  0x55086cb01d2, 0x5509eb301d0, 0x550a0b1019e, 0x550a1ad019d, 0x55159d70012, 0x55160d50178,
  0x55161d40199, 0x5517dce0012, 0x55184cc0178, 0x55185cb0177, 0x5519eb201ce, 0x5519fb10178,
  0x551a1aa01cc, 0x55259d6003f, 0x5525cd50107, 0x5525dd401cb, 0x5527dcd003f, 0x55280cc0107,
  0x55281cb01ca, 0x5529eae01c9, 0x5529fad01c7, 0x552a0aa01c6, 0x55986c80052, 0x55991c60012,
  0x55992c5001e, 0x55998bf001e, 0x55999be0012, 0x5599bb30052, 0x55c85c80052, 0x55c90c60012,
  0x55c92c40037, 0x55c97bf0023, 0x55c99bd0012, 0x55c9bb20052, 0x55d84c80052, 0x55d8fc60012,
  0x55d92c300a7, 0x55d96bf008c, 0x55d99bc0071, 0x55d9bb100bd, 0x56081c80052, 0x56090c50179,
  0x56091c4018e, 0x56097be018e, 0x56098bd0179, 0x5609bae0052, 0x56180c80052, 0x5618fc50179,
  0x56191c3018d, 0x56196be018c, 0x56198bc0179, 0x5619bad00bd, 0x5627dc80052, 0x5628fc401c0,
  0x56290c301c5, 0x56296bd01c4, 0x56297bc01c2, 0x5629baa011d, 0x56b81c60012, 0x56b85c50179,
  0x56b86c401c0, 0x56b97b301be, 0x56b98b20179, 0x56b99ae019e, 0x56c80c60012, 0x56c84c50179,
  0x56c86c301bd, 0x56c96b301bb, 0x56c98b10179, 0x56c99ad019e, 0x56d7dc60012, 0x56d84c4018f,
  0x56d85c3018d, 0x56d96b201b9, 0x56d97b1018f, 0x56d99aa019d, 0x56e7dc5002b, 0x56e80c400f1,
  0x56e81c301b7, 0x56e96ae01b6, 0x56e97ad01b4, 0x56e98aa01b3, 0x57281bf008c, 0x57285be018c,
  0x57286bd01b2, 0x57290b301b0, 0x57291b201ae, 0x57292ae01ac, 0x57380bf0023, 0x57384be018e,
  0x57386bc01aa, 0x5738fb301a8, 0x57391b1018e, 0x57392ad01a6, 0x5747dbf001e, 0x57484bd0179,
  0x57485bc01a5, 0x5748fb201a4, 0x57490b10179, 0x57492aa01a2, 0x5757dbe0012, 0x57580bd00d8,
  0x57581bc01a1, 0x5758fae01a0, 0x57590ad019e, 0x57591aa019d, 0x5777db3019a, 0x57780b2019c,
  0x57781b10132, 0x57784ae019b, 0x57785ad0131, 0x57786aa019a]

def diagramRows6 : List ℕ := [
  0x6094cdb0052, 0x60968da0052, 0x60975d80034, 0x60976d70034, 0x6098cd10052, 0x60999cf0034,
  0x6099ace0034, 0x609a1c70034, 0x609a2c60034, 0x609a4b90052, 0x60f4bdb0052, 0x60f67da0052,
  0x60f74d80034, 0x60f76d60013, 0x60f8bd10052, 0x60f98cf0034, 0x60f9acd0034, 0x60fa0c70034,
  0x60fa2c50034, 0x60fa4b80052, 0x6124adb0052, 0x61266da0052, 0x61273d80034, 0x61276d50069,
  0x6128ad10052, 0x61297cf0034, 0x6129acc0034, 0x6129fc70034, 0x612a2c40034, 0x612a4b70052,
  0x61349db0052, 0x61365da0052, 0x61372d80034, 0x61376d400d2, 0x61389d10052, 0x61396cf0034,
  0x6139acb009d, 0x6139ec70034, 0x613a2c3009d, 0x613a4b600bd, 0x61946db0052, 0x61962da0052,
  0x61974d70012, 0x61975d60012, 0x61986d10052, 0x61998ce0012, 0x61999cd0012, 0x619a0c60012,
  0x619a1c50012, 0x619a4b30052, 0x61c45db0052, 0x61c61da0052, 0x61c73d70012, 0x61c75d5005c,
  0x61c85d10052, 0x61c97ce0012, 0x61c99cc0012, 0x61c9fc60012, 0x61ca1c40012, 0x61ca4b20052,
  0x61d44db0052, 0x61d60da0052, 0x61d72d70012, 0x61d75d400c9, 0x61d84d10052, 0x61d96ce0012,
  0x61d99cb0071, 0x61d9ec60012, 0x61da1c30071, 0x61da4b100bd, 0x62041db0052, 0x6205dda0052,
  0x62073d60179, 0x62074d50179, 0x62081d10052, 0x62097cd0179, 0x62098cc0179, 0x6209fc50179,
  0x620a0c40179, 0x620a4ae0052, 0x62140db0052, 0x6215cda0052, 0x62172d60179, 0x62174d40199,
  0x62180d10052, 0x62196cd0179, 0x62198cb0179, 0x6219ec50179, 0x621a0c30179, 0x621a4ad00bd,
  0x6223ddb0052, 0x62259da0052, 0x62272d5022f, 0x62273d4022e, 0x6227dd10052, 0x62296cc01e6,
  0x62297cb022d, 0x6229ec4022c, 0x6229fc301e6, 0x622a4aa011d, 0x63d62d80034, 0x63d67d70012,
  0x63d68d60051, 0x63d86cf0034, 0x63d8bce0012, 0x63d8ccd0050, 0x63da0b9004f, 0x63da1b80012,
  0x63da2b30034, 0x64061d80034, 0x64066d70012, 0x64068d5011c, 0x64085cf0034, 0x6408ace0012,
  0x6408ccc011b, 0x6409fb9011a, 0x640a1b70012, 0x640a2b20034, 0x64160d80034, 0x64165d70012,
  0x64168d4021a, 0x64184cf0034, 0x64189ce0012, 0x6418ccb022b, 0x6419eb9022a, 0x641a1b60071,
  0x641a2b1009d, 0x6445dd80034, 0x64466d60179, 0x64467d50182, 0x64481cf0034, 0x6448acd0179,
  0x6448bcc0181, 0x6449fb80180, 0x644a0b70179, 0x644a2ae0034, 0x6455cd80034, 0x64565d60179,
  0x64567d40204, 0x64580cf0034, 0x64589cd0179, 0x6458bcb0204, 0x6459eb80200, 0x645a0b60179,
  0x645a2ad009d, 0x64659d80034, 0x64665d501e2, 0x64666d40229, 0x6467dcf0034, 0x64689cc01e2,
  0x6468acb0227, 0x6469eb70225, 0x6469fb60223, 0x646a2aa0101, 0x6495dd70012, 0x64961d60179,
  0x64962d501d7, 0x64981ce0012, 0x64985cd0179, 0x64986cc01d6, 0x6499fb301d5, 0x649a0b2019e,
  0x649a1ae01cc, 0x64a5cd70012, 0x64a60d60179, 0x64a62d40222, 0x64a80ce0012, 0x64a84cd0179,
  0x64a86cb0221, 0x64a9eb30220, 0x64aa0b1019e, 0x64aa1ad01cc, 0x64b59d70012, 0x64b60d5018b,
  0x64b61d40219, 0x64b7dce0012, 0x64b84cc018b, 0x64b85cb021f, 0x64b9eb2021d, 0x64b9fb1021b,
  0x64ba1aa01cc, 0x64c59d60058, 0x64c5cd50127, 0x64c5dd4021a, 0x64c7dcd0058, 0x64c80cc0127,
  0x64c81cb0219, 0x64c9eae0218, 0x64c9fad0216, 0x64ca0aa0215, 0x65986c70034, 0x6598bc60012,
  0x6598cc50050, 0x65998b9004f, 0x65999b80012, 0x6599ab30034, 0x65c85c70034, 0x65c8ac60012,
  0x65c8cc4011b, 0x65c97b9011a, 0x65c99b70012, 0x65c9ab20034, 0x65d84c70034, 0x65d89c60012,
  0x65d8cc30204, 0x65d96b90200, 0x65d99b60071, 0x65d9ab1009d, 0x66081c70034, 0x6608ac50179,
  0x6608bc40181, 0x66097b80180, 0x66098b70179, 0x6609aae0034, 0x66180c70034, 0x66189c50179,
  0x6618bc30214, 0x66196b80213, 0x66198b60179, 0x6619aad009d, 0x6627dc70034, 0x66289c401d7,
  0x6628ac30212, 0x66296b70210, 0x66297b6020e, 0x6629aaa0101, 0x66581c60012, 0x66585c50179,
  0x66586c401d6, 0x66597b301d5, 0x66598b2019e, 0x66599ae01cc, 0x66680c60012, 0x66684c50179,
  0x66686c3020d, 0x66696b3020b, 0x66698b1019e, 0x66699ad01cc, 0x6677dc60012, 0x66784c40182,
  0x66785c30209, 0x66796b20207, 0x66797b10205, 0x66799aa01cc, 0x6687dc50051, 0x66880c4011c,
  0x66881c30204, 0x66896ae0203, 0x66897ad0202, 0x66898aa0201, 0x67281b90200, 0x67285b801ff,
  0x67286b701fe, 0x6728ab301fc, 0x6728bb201fa, 0x6728cae01f8, 0x67380b901f4, 0x67384b80180,
  0x67386b601f6, 0x67389b301d5, 0x6738bb101f5, 0x6738cad01f4, 0x6747db901ea, 0x67484b701f3,
  0x67485b601f2, 0x67489b201f0, 0x6748ab101ef, 0x6748caa01ed, 0x6757db801e8, 0x67580b701ea,
  0x67581b601ec, 0x67589ae01eb, 0x6758aad01ea, 0x6758baa01e8, 0x6767db301e7, 0x67680b201e9,
  0x67681b101e8, 0x67684ae01e9, 0x67685ad01e8, 0x67686aa01e7]

def diagramRows7 : List ℕ := [
  0x70937db0052, 0x70968d90052, 0x7096ed80034, 0x7096fd70012, 0x7098cd00052, 0x70992cf0034,
  0x70993ce005f, 0x709a1c0005f, 0x709a2bf0034, 0x709a3b90052, 0x70f36db0052, 0x70f67d90052,
  0x70f6dd80034, 0x70f6fd6005e, 0x70f8bd00052, 0x70f91cf0034, 0x70f93cd005d, 0x70fa0c0005d,
  0x70fa2be0034, 0x70fa3b80052, 0x71235db0052, 0x71266d90052, 0x7126cd80034, 0x7126fd50069,
  0x7128ad00052, 0x71290cf0034, 0x71293cc005b, 0x7129fc0005a, 0x712a2bd0034, 0x712a3b70052,
  0x71334db0052, 0x71365d90052, 0x7136bd80034, 0x7136fd400d2, 0x71389d00052, 0x7138fcf0034,
  0x71393cb00c8, 0x7139ec000c7, 0x713a2bc009d, 0x713a3b600bd, 0x71931db0052, 0x71962d90052,
  0x7196dd70012, 0x7196ed6002b, 0x71986d00052, 0x71991ce0012, 0x71992cd001e, 0x719a0bf001e,
  0x719a1be0012, 0x719a3b30052, 0x71c30db0052, 0x71c61d90052, 0x71c6cd70012, 0x71c6ed5005c,
  0x71c85d00052, 0x71c90ce0012, 0x71c92cc0037, 0x71c9fbf0023, 0x71ca1bd0012, 0x71ca3b20052,
  0x71d2fdb0052, 0x71d60d90052, 0x71d6bd70012, 0x71d6ed400c9, 0x71d84d00052, 0x71d8fce0012,
  0x71d92cb00a7, 0x71d9ebf008c, 0x71da1bc0071, 0x71da3b100bd, 0x7202cdb0052, 0x7205dd90052,
  0x7206cd60179, 0x7206dd5018f, 0x72081d00052, 0x72090cd0179, 0x72091cc018e, 0x7209fbe018e,
  0x720a0bd0179, 0x720a3ae0052, 0x7212bdb0052, 0x7215cd90052, 0x7216bd60179, 0x7216dd40199,
  0x72180d00052, 0x7218fcd0179, 0x72191cb018d, 0x7219ebe018c, 0x721a0bc0179, 0x721a3ad00bd,
  0x72228db0052, 0x72259d90052, 0x7226bd5022f, 0x7226cd402d4, 0x7227dd00052, 0x7228fcc022f,
  0x72290cb02d3, 0x7229ebd02d2, 0x7229fbc02d1, 0x722a3aa011d, 0x72862d80034, 0x72867d70012,
  0x72868d60051, 0x72886cf0034, 0x7288bce0012, 0x7288ccd0050, 0x728a0b9004f, 0x728a1b80012,
  0x728a2b30034, 0x72b61d80034, 0x72b66d70012, 0x72b68d5011c, 0x72b85cf0034, 0x72b8ace0012,
  0x72b8ccc011b, 0x72b9fb9011a, 0x72ba1b70012, 0x72ba2b20034, 0x72c60d80034, 0x72c65d70012,
  0x72c68d402d0, 0x72c84cf0034, 0x72c89ce0012, 0x72c8ccb022b, 0x72c9eb9022a, 0x72ca1b60071,
  0x72ca2b1009d, 0x72f5dd80034, 0x72f66d60179, 0x72f67d50182, 0x72f81cf0034, 0x72f8acd0179,
  0x72f8bcc0181, 0x72f9fb80180, 0x72fa0b70179, 0x72fa2ae0034, 0x7305cd80034, 0x73065d60179,
  0x73067d4021a, 0x73080cf0034, 0x73089cd0179, 0x7308bcb0204, 0x7309eb80200, 0x730a0b60179,
  0x730a2ad009d, 0x73159d80034, 0x73165d501e6, 0x73166d402cf, 0x7317dcf0034, 0x73189cc01e6,
  0x7318acb02ce, 0x7319eb702cd, 0x7319fb602cc, 0x731a2aa0101, 0x7345dd70012, 0x73461d60179,
  0x73462d501d7, 0x73481ce0012, 0x73485cd0179, 0x73486cc01d6, 0x7349fb301d5, 0x734a0b2019e,
  0x734a1ae01cc, 0x7355cd70012, 0x73560d60179, 0x73562d402cb, 0x73580ce0012, 0x73584cd0179,
  0x73586cb02ca, 0x7359eb302c9, 0x735a0b1019e, 0x735a1ad01cc, 0x73659d70012, 0x73660d50198,
  0x73661d402c2, 0x7367dce0012, 0x73684cc0198, 0x73685cb02c8, 0x7369eb202c6, 0x7369fb102c4,
  0x736a1aa01cc, 0x73759d60068, 0x7375cd50130, 0x7375dd402c3, 0x7377dcd0068, 0x73780cc0130,
  0x73781cb02c2, 0x7379eae02c1, 0x7379fad02bf, 0x737a0aa02be, 0x75986c00230, 0x7598bbf0231,
  0x7598cbe0233, 0x75991b90233, 0x75992b80231, 0x75993b30230, 0x75c85c00231, 0x75c8abf0233,
  0x75c8cbd024d, 0x75c90b9024d, 0x75c92b70233, 0x75c93b20231, 0x75d84c00231, 0x75d89bf0233,
  0x75d8cbc0270, 0x75d8fb9025e, 0x75d92b60233, 0x75d93b10231, 0x76081c00231, 0x7608abe0293,
  0x7608bbd02bd, 0x76090b802bc, 0x76091b702b9, 0x76093ae0231, 0x76180c00231, 0x76189be0293,
  0x7618bbc02b6, 0x7618fb802b2, 0x76191b602af, 0x76193ad0231, 0x7627dc00230, 0x76289bd02aa,
  0x7628abc02a8, 0x7628fb702a4, 0x76290b602a0, 0x76293aa029b, 0x76581bf0233, 0x76585be0293,
  0x76586bd029a, 0x76590b30297, 0x76591b20296, 0x76592ae0233, 0x76680bf0233, 0x76684be0293,
  0x76686bc0290, 0x7668fb3028c, 0x76691b10288, 0x76692ad0233, 0x7677dbf0231, 0x76784bd0283,
  0x76785bc027f, 0x7678fb2027a, 0x76790b10276, 0x76792aa0231, 0x7687dbe0233, 0x76880bd026d,
  0x76881bc0270, 0x7688fae026f, 0x76890ad026d, 0x76891aa026c, 0x76b81b9025e, 0x76b85b8026b,
  0x76b86b70268, 0x76b8ab30265, 0x76b8bb20262, 0x76b8cae025f, 0x76c80b9024d, 0x76c84b8025d,
  0x76c86b6025a, 0x76c89b30256, 0x76c8bb10252, 0x76c8cad024d, 0x76d7db90233, 0x76d84b7024c,
  0x76d85b60248, 0x76d89b20242, 0x76d8ab1023d, 0x76d8caa0237, 0x76e7db80231, 0x76e80b70233,
  0x76e81b60236, 0x76e89ae0235, 0x76e8aad0233, 0x76e8baa0231, 0x76f7db30230, 0x76f80b20232,
  0x76f81b10231, 0x76f84ae0232, 0x76f85ad0231, 0x76f86aa0230]

def diagramRows8 : List ℕ := [
  0x80937da0052, 0x8094cd90052, 0x80952d80034, 0x80953d70012, 0x8098cc80052, 0x80992c70034,
  0x80993c6005f, 0x80999c0005f, 0x8099abf0034, 0x8099bb90052, 0x80f36da0052, 0x80f4bd90052,
  0x80f51d80034, 0x80f53d60042, 0x80f8bc80052, 0x80f91c70034, 0x80f93c5005d, 0x80f98c0005d,
  0x80f9abe0034, 0x80f9bb80052, 0x81235da0052, 0x8124ad90052, 0x81250d80034, 0x81253d5010c,
  0x8128ac80052, 0x81290c70034, 0x81293c4005b, 0x81297c0005a, 0x8129abd0034, 0x8129bb70052,
  0x81334da0052, 0x81349d90052, 0x8134fd80034, 0x81353d4031d, 0x81389c80052, 0x8138fc70034,
  0x81393c300c8, 0x81396c000c7, 0x8139abc009d, 0x8139bb600bd, 0x81931da0052, 0x81946d90052,
  0x81951d70012, 0x81952d6003f, 0x81986c80052, 0x81991c60012, 0x81992c5001e, 0x81998bf001e,
  0x81999be0012, 0x8199bb30052, 0x81c30da0052, 0x81c45d90052, 0x81c50d70012, 0x81c52d50107,
  0x81c85c80052, 0x81c90c60012, 0x81c92c40037, 0x81c97bf0023, 0x81c99bd0012, 0x81c9bb20052,
  0x81d2fda0052, 0x81d44d90052, 0x81d4fd70012, 0x81d52d4031d, 0x81d84c80052, 0x81d8fc60012,
  0x81d92c300a7, 0x81d96bf008c, 0x81d99bc0071, 0x81d9bb100bd, 0x8202cda0052, 0x82041d90052,
  0x82050d60179, 0x82051d50178, 0x82081c80052, 0x82090c50179, 0x82091c4018e, 0x82097be018e,
  0x82098bd0179, 0x8209bae0052, 0x8212bda0052, 0x82140d90052, 0x8214fd60179, 0x82151d4030e,
  0x82180c80052, 0x8218fc50179, 0x82191c3018d, 0x82196be018c, 0x82198bc0179, 0x8219bad00bd,
  0x82228da0052, 0x8223dd90052, 0x8224fd5022f, 0x82250d4031c, 0x8227dc80052, 0x8228fc40319,
  0x82290c3031b, 0x82296bd031a, 0x82297bc0319, 0x8229baa011d, 0x82846d80034, 0x8284bd70012,
  0x8284cd60058, 0x82886c70034, 0x8288bc60012, 0x8288cc50050, 0x82898b9004f, 0x82899b80012,
  0x8289ab30034, 0x82b45d80034, 0x82b4ad70012, 0x82b4cd50127, 0x82b85c70034, 0x82b8ac60012,
  0x82b8cc4011b, 0x82b97b9011a, 0x82b99b70012, 0x82b9ab20034, 0x82c44d80034, 0x82c49d70012,
  0x82c4cd4030e, 0x82c84c70034, 0x82c89c60012, 0x82c8cc3022b, 0x82c96b9022a, 0x82c99b60071,
  0x82c9ab1009d, 0x82f41d80034, 0x82f4ad60179, 0x82f4bd5018b, 0x82f81c70034, 0x82f8ac50179,
  0x82f8bc40181, 0x82f97b80180, 0x82f98b70179, 0x82f9aae0034, 0x83040d80034, 0x83049d60179,
  0x8304bd4021a, 0x83080c70034, 0x83089c50179, 0x8308bc30204, 0x83096b80200, 0x83098b60179,
  0x8309aad009d, 0x8313dd80034, 0x83149d501e6, 0x8314ad402d4, 0x8317dc70034, 0x83189c40314,
  0x8318ac30318, 0x83196b70317, 0x83197b60314, 0x8319aaa0101, 0x83441d70012, 0x83445d60179,
  0x83446d501e2, 0x83481c60012, 0x83485c50179, 0x83486c401d6, 0x83497b301d5, 0x83498b2019e,
  0x83499ae01cc, 0x83540d70012, 0x83544d60179, 0x83546d402cf, 0x83580c60012, 0x83584c50179,
  0x83586c30316, 0x83596b30315, 0x83598b1019e, 0x83599ad01cc, 0x8363dd70012, 0x83644d50198,
  0x83645d402c3, 0x8367dc60012, 0x83684c40314, 0x83685c30313, 0x83696b20312, 0x83697b10310,
  0x83699aa01cc, 0x8373dd60068, 0x83740d50130, 0x83741d4030e, 0x8377dc50179, 0x83780c4030a,
  0x83781c3030d, 0x83796ae030c, 0x83797ad030a, 0x83798aa0309, 0x83d86c00302, 0x83d8bbf029b,
  0x83d8cbe0308, 0x83d91b90308, 0x83d92b8029b, 0x83d93b30302, 0x84085c00302, 0x8408abf029b,
  0x8408cbd0237, 0x84090b90237, 0x84092b7029b, 0x84093b20302, 0x84184c00302, 0x84189bf029b,
  0x8418cbc0307, 0x8418fb902ee, 0x84192b6029b, 0x84193b10302, 0x84481c00302, 0x8448abe0233,
  0x8448bbd024d, 0x84490b8024d, 0x84491b70233, 0x84493ae0302, 0x84580c00302, 0x84589be0233,
  0x8458bbc0270, 0x8458fb8025e, 0x84591b60233, 0x84593ad0302, 0x8467dc00302, 0x84689bd0306,
  0x8468abc0305, 0x8468fb70304, 0x84690b60303, 0x84693aa0302, 0x84981bf029b, 0x84985be0233,
  0x84986bd0301, 0x84990b30300, 0x84991b20233, 0x84992ae029b, 0x84a80bf029b, 0x84a84be0233,
  0x84a86bc02ff, 0x84a8fb302fe, 0x84a91b10233, 0x84a92ad029b, 0x84b7dbf029b, 0x84b84bd02fd,
  0x84b85bc02fb, 0x84b8fb202fa, 0x84b90b102f8, 0x84b92aa029b, 0x84c7dbe0233, 0x84c80bd02f3,
  0x84c81bc02f6, 0x84c8fae02f5, 0x84c90ad02f3, 0x84c91aa02f2, 0x84f81b902f1, 0x84f85b8025e,
  0x84f86b702f0, 0x84f8ab302ef, 0x84f8bb2025e, 0x84f8cae02ee, 0x85080b902e7, 0x85084b8025e,
  0x85086b602ed, 0x85089b302eb, 0x8508bb102e9, 0x8508cad02e8, 0x8517db902d8, 0x85184b702e6,
  0x85185b602e4, 0x85189b202e1, 0x8518ab102de, 0x8518caa02db, 0x8527db802d6, 0x85280b702d8,
  0x85281b602da, 0x85289ae02d9, 0x8528aad02d8, 0x8528baa02d6, 0x8537db302d5, 0x85380b202d7,
  0x85381b102d6, 0x85384ae02d7, 0x85385ad02d6, 0x85386aa02d5]

def diagramRows9 : List ℕ := [
  0x90937d10052, 0x9094cd00052, 0x90952cf0034, 0x90953ce0012, 0x90968c80052, 0x9096ec70034,
  0x9096fc60012, 0x90975c0005f, 0x90976bf0034, 0x90977b90052, 0x90f36d10052, 0x90f4bd00052,
  0x90f51cf0034, 0x90f53cd0042, 0x90f67c80052, 0x90f6dc70034, 0x90f6fc5005e, 0x90f74c0005d,
  0x90f76be0013, 0x90f77b8000a, 0x91235d10052, 0x9124ad00052, 0x91250cf0034, 0x91253cc010c,
  0x91266c80052, 0x9126cc70034, 0x9126fc4014f, 0x91273c0005a, 0x91276bd0136, 0x91277b70132,
  0x91334d10052, 0x91349d00052, 0x9134fcf0034, 0x91353cb0355, 0x91365c80052, 0x9136bc70034,
  0x9136fc3031e, 0x91372c000c7, 0x91376bc031e, 0x91377b6031e, 0x91931d10052, 0x91946d00052,
  0x91951ce0012, 0x91952cd003f, 0x91962c80052, 0x9196dc60012, 0x9196ec5002b, 0x91974bf001e,
  0x91975be0012, 0x91977b30356, 0x91c30d10052, 0x91c45d00052, 0x91c50ce0012, 0x91c52cc0107,
  0x91c61c80052, 0x91c6cc60012, 0x91c6ec400f1, 0x91c73bf0023, 0x91c75bd00d8, 0x91c77b2019a,
  0x91d2fd10052, 0x91d44d00052, 0x91d4fce0012, 0x91d52cb0355, 0x91d60c80052, 0x91d6bc60012,
  0x91d6ec3031f, 0x91d72bf008c, 0x91d75bc031f, 0x91d77b1031e, 0x9202cd10052, 0x92041d00052,
  0x92050cd0179, 0x92051cc0178, 0x9205dc80052, 0x9206cc50179, 0x9206dc4018f, 0x92073be018e,
  0x92074bd0179, 0x92077ae031e, 0x9212bd10052, 0x92140d00052, 0x9214fcd0179, 0x92151cb0341,
  0x9215cc80052, 0x9216bc50179, 0x9216dc3033b, 0x92172be018c, 0x92174bc033b, 0x92177ad031e,
  0x92228d10052, 0x9223dd00052, 0x9224fcc022f, 0x92250cb0354, 0x92259c80052, 0x9226bc40353,
  0x9226cc3034c, 0x92272bd0352, 0x92273bc0351, 0x92277aa0349, 0x92846cf0034, 0x9284bce0012,
  0x9284ccd0058, 0x92862c70034, 0x92867c60012, 0x92868c50051, 0x92874b90350, 0x92875b8034f,
  0x92876b3034e, 0x92b45cf0034, 0x92b4ace0012, 0x92b4ccc0127, 0x92b61c70034, 0x92b66c60012,
  0x92b68c4011c, 0x92b73b901ed, 0x92b75b701e8, 0x92b76b201e7, 0x92c44cf0034, 0x92c49ce0012,
  0x92c4ccb0341, 0x92c60c70034, 0x92c65c60012, 0x92c68c3034d, 0x92c72b9022a, 0x92c75b6031f,
  0x92c76b1031e, 0x92f41cf0034, 0x92f4acd0179, 0x92f4bcc018b, 0x92f5dc70034, 0x92f66c50179,
  0x92f67c40182, 0x92f73b801f4, 0x92f74b701ea, 0x92f76ae031e, 0x93040cf0034, 0x93049cd0179,
  0x9304bcb0332, 0x9305cc70034, 0x93065c50179, 0x93067c30332, 0x93072b80200, 0x93074b6033b,
  0x93076ad031e, 0x9313dcf0034, 0x93149cc01e6, 0x9314acb034c, 0x93159c70034, 0x93165c40319,
  0x93166c30347, 0x93172b7034b, 0x93173b6034a, 0x93176aa0349, 0x93441ce0012, 0x93445cd0179,
  0x93446cc01e2, 0x9345dc60012, 0x93461c50179, 0x93462c401d7, 0x93473b30348, 0x93474b2033b,
  0x93475ae031f, 0x93540ce0012, 0x93544cd0179, 0x93546cb0347, 0x9355cc60012, 0x93560c50179,
  0x93562c30346, 0x93572b30345, 0x93574b1033b, 0x93575ad031f, 0x9363dce0012, 0x93644cc0198,
  0x93645cb0340, 0x93659c60012, 0x93660c4030a, 0x93661c3030d, 0x93672b20344, 0x93673b10342,
  0x93675aa0339, 0x9373dcd0068, 0x93740cc0130, 0x93741cb0341, 0x93759c50179, 0x9375cc40309,
  0x9375dc30340, 0x93772ae033f, 0x93773ad033d, 0x93774aa033c, 0x93d62c00302, 0x93d67bf029b,
  0x93d68be0233, 0x93d6db90308, 0x93d6eb8029b, 0x93d6fb30302, 0x94061c00302, 0x94066bf029b,
  0x94068bd026c, 0x9406cb90237, 0x9406eb70231, 0x9406fb20230, 0x94160c00302, 0x94165bf029b,
  0x94168bc0332, 0x9416bb902ee, 0x9416eb6033b, 0x9416fb1031f, 0x9445dc00302, 0x94466be0233,
  0x94467bd026d, 0x9446cb8024d, 0x9446db70233, 0x9446fae031f, 0x9455cc00302, 0x94565be0233,
  0x94567bc0270, 0x9456bb8025e, 0x9456db60236, 0x9456fad031f, 0x94659c00302, 0x94665bd0314,
  0x94666bc0318, 0x9466bb70317, 0x9466cb6033a, 0x9466faa0339, 0x9495dbf029b, 0x94961be0233,
  0x94962bd0338, 0x9496cb30300, 0x9496db20234, 0x9496eae0232, 0x94a5cbf029b, 0x94a60be0233,
  0x94a62bc0337, 0x94a6bb30315, 0x94a6db10233, 0x94a6ead0231, 0x94b59bf029b, 0x94b60bd02f3,
  0x94b61bc02f6, 0x94b6bb20336, 0x94b6cb10335, 0x94b6eaa031f, 0x94c59be0233, 0x94c5cbd02f2,
  0x94c5dbc0332, 0x94c6bae030b, 0x94c6cad0331, 0x94c6daa0330, 0x94f5db9032f, 0x94f61b802f1,
  0x94f62b7032e, 0x94f66b302fe, 0x94f67b2026e, 0x94f68ae02f4, 0x9505cb902db, 0x95060b802e7,
  0x95062b6032d, 0x95065b3032b, 0x95067b1032a, 0x95068ad0327, 0x95159b90326, 0x95160b702d8,
  0x95161b602da, 0x95165b20325, 0x95166b102d8, 0x95168aa0324, 0x95259b80323, 0x9525cb702d6,
  0x9525db60322, 0x95265ae02d7, 0x95266ad02d6, 0x95267aa031f, 0x95359b30321, 0x9535cb202d5,
  0x9535db1031f, 0x95360ae0320, 0x95361ad031f, 0x95362aa031e]

def diagramRows10 : List ℕ := [
  0xa0937a403db, 0xa094ca303db, 0xa0952a203db, 0xa0953a103db, 0xa09689b03db, 0xa096e9a03db,
  0xa096f9903db, 0xa09759303db, 0xa09769203db, 0xa09778c03db, 0xa0f36a403db, 0xa0f4ba303db,
  0xa0f51a203db, 0xa0f53a003db, 0xa0f679b03db, 0xa0f6d9a03db, 0xa0f6f9803db, 0xa0f749303db,
  0xa0f769103db, 0xa0f778b03db, 0xa1235a40357, 0xa124aa30357, 0xa1250a20357, 0xa12539f0357,
  0xa12669b0357, 0xa126c9a0357, 0xa126f970357, 0xa1273930357, 0xa1276900357, 0xa12778a0357,
  0xa1334a40357, 0xa1349a30357, 0xa134fa20357, 0xa13539e03e5, 0xa13659b0357, 0xa136b9a0357,
  0xa136f960357, 0xa1372930357, 0xa13768f0357, 0xa1377890357, 0xa1931a403db, 0xa1946a303db,
  0xa1951a103ae, 0xa1952a003ae, 0xa19629b03db, 0xa196d9903ae, 0xa196e9803ae, 0xa19749203ae,
  0xa19759103ae, 0xa19778603db, 0xa1c30a40357, 0xa1c45a30357, 0xa1c50a1035a, 0xa1c529f035a,
  0xa1c619b0357, 0xa1c6c99035a, 0xa1c6e97035a, 0xa1c7392035a, 0xa1c7590035a, 0xa1c77850357,
  0xa1d2fa40357, 0xa1d44a30357, 0xa1d4fa1035a, 0xa1d529e03e5, 0xa1d609b0357, 0xa1d6b99035a,
  0xa1d6e96035a, 0xa1d7292035a, 0xa1d758f035a, 0xa1d77840357, 0xa202ca40357, 0xa2041a30357,
  0xa2050a0035b, 0xa20519f035b, 0xa205d9b0357, 0xa206c98035b, 0xa206d97035b, 0xa207391035b,
  0xa207490035b, 0xa2077810357, 0xa212ba40357, 0xa2140a30357, 0xa214fa0035b, 0xa21519e03d0,
  0xa215c9b0357, 0xa216b98035b, 0xa216d96035b, 0xa217291035b, 0xa21748f035b, 0xa2177800357,
  0xa2228a403db, 0xa223da303db, 0xa224f9f03e4, 0xa22509e03e3, 0xa22599b03db, 0xa226b9703de,
  0xa226c9603dd, 0xa22729003e2, 0xa22738f03de, 0xa22777d03db, 0xa2846a203db, 0xa284ba103ae,
  0xa284ca0035b, 0xa28629a03db, 0xa28679903ae, 0xa28689803e1, 0xa28748c03e1, 0xa28758b03ae,
  0xa28768603db, 0xa2b45a20357, 0xa2b4aa1035a, 0xa2b4c9f038b, 0xa2b619a0357, 0xa2b6699035a,
  0xa2b6897035e, 0xa2b738c035e, 0xa2b758a035a, 0xa2b76850357, 0xa2c44a20357, 0xa2c49a1035a,
  0xa2c4c9e03d0, 0xa2c609a0357, 0xa2c6599035a, 0xa2c689603e0, 0xa2c728c03df, 0xa2c7589035a,
  0xa2c76840357, 0xa2f41a20357, 0xa2f4aa0035b, 0xa2f4b9f038c, 0xa2f5d9a0357, 0xa2f6698035b,
  0xa2f67970369, 0xa2f738b0369, 0xa2f748a035b, 0xa2f76810357, 0xa3040a20357, 0xa3049a0035b,
  0xa304b9e038e, 0xa305c9a0357, 0xa306598035b, 0xa306796038e, 0xa30728b037a, 0xa307489035b,
  0xa3076800357, 0xa313da203db, 0xa31499f03de, 0xa314a9e03dd, 0xa31599a03db, 0xa31659703d5,
  0xa31669603d8, 0xa31728a03dc, 0xa31738903d5, 0xa31767d03db, 0xa3441a1035a, 0xa3445a0035b,
  0xa34469f03d5, 0xa345d99035a, 0xa346198035b, 0xa34629703da, 0xa34738603d9, 0xa347485035b,
  0xa347581035a, 0xa3540a1035a, 0xa3544a0035b, 0xa35469e03d8, 0xa355c99035a, 0xa356098035b,
  0xa35629603d7, 0xa35728603d6, 0xa357484035b, 0xa357580035a, 0xa363da103ae, 0xa36449f03cd,
  0xa36459e03cf, 0xa36599903ae, 0xa36609703d5, 0xa36619603d4, 0xa36728503d3, 0xa36738403d1,
  0xa36757d03ae, 0xa373da0035b, 0xa37409f03cc, 0xa37419e03d0, 0xa375998035b, 0xa375c9703cd,
  0xa375d9603cf, 0xa37728103ce, 0xa37738003cd, 0xa37747d03cc, 0xa3d62930357, 0xa3d6792035a,
  0xa3d6891035b, 0xa3d6d8c035b, 0xa3d6e8b035a, 0xa3d6f860357, 0xa406193035a, 0xa406692035b,
  0xa4068900369, 0xa406c8c0369, 0xa406e8a035b, 0xa406f85035a, 0xa416093035a, 0xa416592035b,
  0xa41688f038e, 0xa416b8c037a, 0xa416e89035b, 0xa416f84035a, 0xa445d93035a, 0xa44669103a8,
  0xa44679003cb, 0xa446c8b03ca, 0xa446d8a03c8, 0xa446f81035a, 0xa455c93035a, 0xa45659103a8,
  0xa45678f03c7, 0xa456b8b03c4, 0xa456d8903c1, 0xa456f80035a, 0xa4659930357, 0xa46659003bf,
  0xa46668f03bc, 0xa466b8a03b8, 0xa466c8903b3, 0xa466f7d03ae, 0xa495d92035b, 0xa49619103a8,
  0xa49629003ad, 0xa496c8603aa, 0xa496d85039e, 0xa496e81035b, 0xa4a5c92035b, 0xa4a609103a8,
  0xa4a628f03a6, 0xa4a6b8603a2, 0xa4a6d84039e, 0xa4a6e80035b, 0xa4b5992035a, 0xa4b6090039c,
  0xa4b618f039a, 0xa4b6b850395, 0xa4b6c840390, 0xa4b6e7d035a, 0xa4c5991035b, 0xa4c5c90038c,
  0xa4c5d8f038e, 0xa4c6b81038d, 0xa4c6c80038c, 0xa4c6d7d038b, 0xa4f5d8c037a, 0xa4f618b038a,
  0xa4f628a0387, 0xa4f66860381, 0xa4f6785037d, 0xa4f6881037a, 0xa505c8c0369, 0xa50608b0379,
  0xa5062890376, 0xa5065860370, 0xa506784036c, 0xa5068800369, 0xa51598c035b, 0xa51608a0368,
  0xa5161890367, 0xa5165850364, 0xa5166840361, 0xa51687d035e, 0xa52598b035a, 0xa525c8a035b,
  0xa525d89035d, 0xa526581035c, 0xa526680035b, 0xa52677d035a, 0xa5359860357, 0xa535c850359,
  0xa535d840358, 0xa5360810359, 0xa5361800358, 0xa53627d0357]

end FranklCliqueRange
end


section
namespace FranklCliqueRange

structure Diagram where
  spare : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
deriving DecidableEq,Repr

def Diagram.ids (D : Diagram) := [D.i,D.j,D.k]
def pts (i : ℕ) : List ℕ := edgePoints[i]?.getD []
def emask (i : ℕ) : ℕ := edgeMasks[i]?.getD 0
def leCoords : List ℕ → List ℕ → Bool
  | [],[] => true
  | a::as,b::bs => decide (a≤b) && leCoords as bs
  | _,_ => false

def Diagram.forced (D : Diagram) (i : ℕ) : Bool :=
  D.ids.any fun b =>
    let mid := ((pts b)[1]?).getD 11
    leCoords (pts i) (pts b) ||
      leCoords (pts i) [0,min D.spare mid,max D.spare mid]

def profile (C : List ℕ) (k : ℕ) : List ℕ :=
  (C.map (fun i => ((pts i)[k]?).getD 11)).insertionSort (· ≤ ·)

def Diagram.better (D : Diagram) (C : List ℕ) : Bool :=
  let a := profile C 0
  let b := profile D.ids 0
  let c := profile C 1
  let e := profile D.ids 1
  (a != b && leCoords a b) || (a == b && c != e && leCoords c e)

def Diagram.bad (D : Diagram) (C : List ℕ) : Bool :=
  let M := C.map emask
  C.all (· < 220) && decide (M.Pairwise (fun m n => m &&& n = 0)) &&
    (C.length == 4 || (C.length == 3 && C.all (fun i => (pts i).length == 3) &&
      match (List.range 11).filter (fun p => !(M.any (fun m => m.testBit p))) with
      | [0,z] => decide (z<D.spare) || (z==D.spare && D.better C)
      | _ => false))

def Diagram.width (D : Diagram) (i : ℕ) : ℕ :=
  D.ids.countP (fun j => emask i &&& emask j != 0)

def Diagram.layer (D : Diagram) (U : ℕ) (k w : ℕ) (present : Bool) : ℕ :=
  (List.range 220).countP fun i => (pts i).length==k && D.width i==w && U.testBit i==present

def Diagram.paid (D : Diagram) (U : ℕ) : Bool :=
  decide (countsOK (D.layer U 3 1 false) (D.layer U 3 2 false)
    (D.layer U 3 3 false) (D.layer U 2 1 true) (D.layer U 2 2 true))

def Diagram.rules (D : Diagram) : Rules :=
  ⟨D.forced,D.bad,fun i => aboveMasks[i]?.getD 0,D.paid⟩

def unpack (key : ℕ) : Diagram :=
  ⟨key/16777216,key/65536%256,key/256%256,key%256⟩

def rowCheck (v : ℕ) : Bool :=
  verify (unpack (v/65536)).rules proofNodes 8 (v%65536) (2^220-1)

end FranklCliqueRange
end


section
namespace FranklCliqueRange

def available (d : ℕ) : List ℕ := (List.range 220).filter fun i =>
  (pts i).length == 3 && !(emask i).testBit 0 && !(emask i).testBit d

def completing (d a b : ℕ) : ℕ :=
  let m := 2047 ^^^ (1 ||| (1 <<< d) ||| emask a ||| emask b)
  edgeMasks.toList.idxOf m

def pack (D : Diagram) := ((D.spare*256+D.i)*256+D.j)*256+D.k

def diagramKeys (d : ℕ) : List ℕ :=
  let A := available d
  A.flatMap fun a => A.filterMap fun b =>
    let c := completing d a b
    if a < b ∧ emask a &&& emask b = 0 ∧ b < c ∧ c < 220 then some (pack ⟨d,a,b,c⟩) else none

lemma key_mem {d a b c : ℕ} (ha : a ∈ available d) (hb : b ∈ available d)
    (hab : a < b) (hd : emask a &&& emask b = 0)
    (hc : c = completing d a b) (hbc : b < c) (hbound : c < 220) :
    pack ⟨d,a,b,c⟩ ∈ diagramKeys d := by
  subst c
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_filterMap.mpr ⟨b,hb,?_⟩⟩
  simp [hab,hd,hbc,hbound]

lemma unpack_pack (D : Diagram) (hi : D.i<256) (hj : D.j<256) (hk : D.k<256) :
    unpack (pack D) = D := by
  obtain ⟨d,i,j,k⟩ := D
  simp only [unpack,pack,Diagram.mk.injEq] at *
  omega

end FranklCliqueRange
end


section
namespace FranklCliqueRange

def rowsFor : ℕ → List ℕ
  | 1 => diagramRows1
  | 2 => diagramRows2
  | 3 => diagramRows3
  | 4 => diagramRows4
  | 5 => diagramRows5
  | 6 => diagramRows6
  | 7 => diagramRows7
  | 8 => diagramRows8
  | 9 => diagramRows9
  | 10 => diagramRows10
  | _ => []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows1 : diagramKeys 1 = (rowsFor 1).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows2 : diagramKeys 2 = (rowsFor 2).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows3 : diagramKeys 3 = (rowsFor 3).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows4 : diagramKeys 4 = (rowsFor 4).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows5 : diagramKeys 5 = (rowsFor 5).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows6 : diagramKeys 6 = (rowsFor 6).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows7 : diagramKeys 7 = (rowsFor 7).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows8 : diagramKeys 8 = (rowsFor 8).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows9 : diagramKeys 9 = (rowsFor 9).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem coversRows10 : diagramKeys 10 = (rowsFor 10).map (· / 65536) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
theorem keys_covered {d : ℕ} (hd₀ : 1 ≤ d) (hd₁ : d ≤ 10) :
    diagramKeys d = (rowsFor d).map (· / 65536) := by
  interval_cases d
  · exact coversRows1
  · exact coversRows2
  · exact coversRows3
  · exact coversRows4
  · exact coversRows5
  · exact coversRows6
  · exact coversRows7
  · exact coversRows8
  · exact coversRows9
  · exact coversRows10

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

def greatestExtra (j : ℕ) : ℕ :=
  if (pts j).contains 10 then (if (pts j).contains 9 then 8 else 9) else 10
def widened (j : ℕ) := (greatestExtra j :: pts j).insertionSort (· ≤ ·)

def impliesCode (i j : ℕ) :=
  leCoords (pts i) (pts j) ||
    ((pts i).length == 3 && (pts j).length == 2 && leCoords (pts i) (widened j))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem implications_checked : (List.range 220).all (fun i => (List.range 220).all
    (fun j => !(aboveMasks[i]?.getD 0).testBit j || impliesCode i j)) = true := by decide +kernel

lemma implies_of_bit {i j : ℕ} (hi : i < 220) (hj : j < 220)
    (h : (aboveMasks[i]?.getD 0).testBit j = true) : impliesCode i j = true := by
  have hr := List.all_eq_true.mp (List.all_eq_true.mp implications_checked i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simpa only [h,Bool.not_true,Bool.false_or] using hr

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

def edgeNat (i : ℕ) : Finset ℕ := (pts i).toFinset

def encodeList (L : List ℕ) : ℕ := L.foldr (fun i m => 2^i ||| m) 0

lemma encodeList_spec (L : List ℕ) (i : ℕ) :
    (encodeList L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [encodeList]
  | cons a l ih =>
    simp only [encodeList,List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,List.mem_cons] at *
    tauto

theorem point_spec : ∀ i : Fin 220,
    (pts i).Pairwise (· < ·) ∧ (edgeNat i).card = (pts i).length ∧
    edgeNat i ⊆ range 11 ∧ emask i = encodeList (pts i) ∧
    ((pts i).length = 2 ∨ (pts i).length = 3) := by decide +kernel

theorem widening_spec : ∀ j : Fin 220, (pts j).length = 2 →
    (widened j).Pairwise (· < ·) ∧ (widened j).toFinset = insert (greatestExtra j) (edgeNat j) ∧
      greatestExtra j < 11 ∧ greatestExtra j ∉ edgeNat j := by decide +kernel

lemma bit_iff_mem {i : ℕ} (h : i<220) {x : ℕ} : (emask i).testBit x = true ↔ x ∈ edgeNat i := by
  rw [(point_spec ⟨i,h⟩).2.2.2.1,encodeList_spec]
  simp [edgeNat]

lemma bits_disjoint {i j : ℕ} (hi : i<220) (hj : j<220) :
    emask i &&& emask j = 0 ↔ Disjoint (edgeNat i) (edgeNat j) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h x hx hx'
    have nh := congrArg (fun m : ℕ => m.testBit x) h
    simp [Nat.testBit_and,(bit_iff_mem hi).mpr hx,(bit_iff_mem hj).mpr hx'] at nh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff]
    by_cases hx : (emask i).testBit x
    · right
      simpa using (fun he => h ((bit_iff_mem hi).mp hx) ((bit_iff_mem hj).mp he))
    · left
      simpa using hx

theorem nat_edge_universe : (range 220).image edgeNat =
    (range 11).powersetCard 2 ∪ (range 11).powersetCard 3 := by decide +kernel

theorem nat_edge_distinct : ((range 220).image edgeNat).card = (range 220).card := by decide +kernel

lemma nat_edge_injective : Set.InjOn edgeNat ↑(range 220) := card_image_iff.mp nat_edge_distinct

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange


set_option maxRecDepth 5000 in
private theorem emask_index : ∀ i : Fin 220, edgeMasks.toList.idxOf (emask i) = i.val := by decide +kernel

set_option maxRecDepth 5000 in
private theorem complement_logic : ∀ o z d a b : Bool,
    (z = true → o = true) → (d = true → o = true) → (a = true → o = true) → (b = true → o = true) →
    (o && !z && !d && !a && !b) = (o ^^ (z || d || a || b)) := by decide +kernel

set_option maxRecDepth 5000 in
private lemma complete_id {d a b c : ℕ} (hd : d<11) (ha : a<220) (hb : b<220) (hc : c<220)
    (hcomp : ∀ x, x ∈ edgeNat c ↔ x<11 ∧ x≠0 ∧ x≠d ∧ x∉edgeNat a ∧ x∉edgeNat b) :
    c = completing d a b := by
  have hmask : emask c = 2047 ^^^ (1 ||| (1 <<< d) ||| emask a ||| emask b) := by
    apply Nat.eq_of_testBit_eq
    intro x
    have bit (j) (hj : j<220) : (emask j).testBit x = decide (x ∈ edgeNat j) :=
      Bool.eq_iff_iff.mpr (by simpa using (bit_iff_mem hj (x:=x)))
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,
      show (2047 : ℕ) = 2^11-1 by decide,Nat.testBit_two_pow_sub_one,
      show 1 <<< d = 2^d by simp [Nat.shiftLeft_eq],Nat.testBit_two_pow,
      show (1 : ℕ) = 2^0 by rfl,Nat.testBit_two_pow,bit a ha,bit b hb,bit c hc]
    have hca := hcomp x
    have hxA : x∈edgeNat a → x<11 := fun h => mem_range.mp ((point_spec ⟨a,ha⟩).2.2.1 h)
    have hxB : x∈edgeNat b → x<11 := fun h => mem_range.mp ((point_spec ⟨b,hb⟩).2.2.1 h)
    refine Eq.trans ?_ (complement_logic _ _ _ _ _ ?_ ?_ ?_ ?_)
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
      exact hca.trans (by simp only [ne_eq,eq_comm,and_assoc])
    · simp only [decide_eq_true_eq]
      omega
    · simp only [decide_eq_true_eq]
      omega
    · simpa only [decide_eq_true_eq] using hxA
    · simpa only [decide_eq_true_eq] using hxB
  unfold completing
  rw [← hmask]
  exact (emask_index ⟨c,hc⟩).symm

set_option maxRecDepth 5000 in
lemma row_for_partition {d a b c : ℕ} (hd₀ : 0<d) (hd₁ : d<11)
    (ha : a<220) (hb : b<220) (hc : c<220) (hab : a<b) (hbc : b<c)
    (hta : (edgeNat a).card=3) (htb : (edgeNat b).card=3)
    (haa : 0∉edgeNat a ∧ d∉edgeNat a) (hbb : 0∉edgeNat b ∧ d∉edgeNat b)
    (hdis : Disjoint (edgeNat a) (edgeNat b))
    (hcomp : ∀ x, x ∈ edgeNat c ↔ x<11 ∧ x≠0 ∧ x≠d ∧ x∉edgeNat a ∧ x∉edgeNat b) :
    ∃ v ∈ rowsFor d, unpack (v/65536) = ⟨d,a,b,c⟩ := by
  have avail (i) (hi : i<220) (h3 : (edgeNat i).card=3) (h0 : 0∉edgeNat i) (hz : d∉edgeNat i) :
      i ∈ available d := by
    have hlen := (point_spec ⟨i,hi⟩).2.1.symm.trans h3
    have hf (x) (hn : x ∉ edgeNat i) : (emask i).testBit x = false := by
      cases hh : (emask i).testBit x with
      | false => rfl
      | true => exact (hn ((bit_iff_mem hi).mp hh)).elim
    simp only [available,List.mem_filter,List.mem_range,hi,hlen,hf _ h0,hf _ hz]
    decide
  have hk := key_mem (avail _ ha hta haa.1 haa.2) (avail _ hb htb hbb.1 hbb.2) hab
    ((bits_disjoint ha hb).mpr hdis) (complete_id hd₁ ha hb hc hcomp) hbc hc
  rw [keys_covered hd₀ (by omega)] at hk
  obtain ⟨v,hv,hkey⟩ := List.mem_map.mp hk
  exact ⟨v,hv,by rw [show v/65536 = pack ⟨d,a,b,c⟩ from hkey]; exact unpack_pack _ (show a < 256 by omega) (show b < 256 by omega) (show c < 256 by omega)⟩

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

lemma Blocks.subset_ground {B G s d M} (h : Blocks B G s d M) {e : Finset ℕ} (he : e ∈ M) : e ⊆ B := by
  rw [← h.cover]
  exact fun _ hx => mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨e,he,hx⟩))

lemma Blocks.spare_mem {B G s d M} (h : Blocks B G s d M) : d ∈ B := by
  rw [← h.cover]
  exact mem_insert_of_mem (mem_insert_self ..)

structure Represents (P : Finset (Finset ℕ)) (d : ℕ) (D : Diagram) : Prop where
  spare : D.spare=d
  bounded : ∀ i ∈ D.ids, i < 220
  distinct : (D.ids.map edgeNat).Nodup
  allBlocks : (D.ids.map edgeNat).toFinset=P
  row : ∃ v ∈ rowsFor D.spare, unpack (v/65536) = D

theorem represent_partition {G d P} (h : Blocks (range 11) G 3 d P) : ∃ D, Represents P d D := by
  classical
  let I := (range 220).filter fun i => edgeNat i ∈ P
  have him : I.image edgeNat = P := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    · intro he
      have hu : e ∈ (range 220).image edgeNat := by
        rw [nat_edge_universe]
        exact mem_union_right _ (mem_powersetCard.mpr ⟨h.subset_ground he,h.sized _ he⟩)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩
  have inj : Set.InjOn edgeNat ↑I := nat_edge_injective.mono (filter_subset ..)
  have hc : I.card=3 := by rw [← card_image_of_injOn inj,him,h.count]
  obtain ⟨a,b,c,hsort⟩ := List.length_eq_three.mp ((I.length_sort (· ≤ ·)).trans hc)
  have hI : I={a,b,c} := by simpa using congrArg List.toFinset hsort
  have hs := I.sortedLT_sort
  rw [hsort] at hs
  have hh : a<b ∧ a<c ∧ b<c := by simpa [List.pairwise_cons,and_assoc] using hs.pairwise
  have hai : a∈I := by simp [hI]
  have hbi : b∈I := by simp [hI]
  have hci : c∈I := by simp [hI]
  have info (j) (hj : j∈I) : j<220 ∧ edgeNat j∈P :=
    ⟨mem_range.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
  obtain ⟨ha,haP⟩ := info _ hai
  obtain ⟨hb,hbP⟩ := info _ hbi
  obtain ⟨hc,hcP⟩ := info _ hci
  have hset : P = {edgeNat a,edgeNat b,edgeNat c} := by rw [← him,hI]; simp
  have dis {i j : ℕ} (hi : i∈I) (hj : j∈I) (hn : i≠j) : Disjoint (edgeNat i) (edgeNat j) :=
    h.matching (info i hi).2 (info j hj).2 (fun he => hn (inj hi hj he))
  have hcomp (x : ℕ) : x∈edgeNat c ↔ x<11 ∧ x≠0 ∧ x≠d ∧ x∉edgeNat a ∧ x∉edgeNat b := by
    constructor
    · intro hx
      exact ⟨mem_range.mp (h.subset_ground hcP hx),fun he => (h.avoid _ hcP).1 (he ▸ hx),
        fun he => (h.avoid _ hcP).2 (he ▸ hx),disjoint_left.mp (dis hci hai hh.2.1.ne') hx,
        disjoint_left.mp (dis hci hbi hh.2.2.ne') hx⟩
    · rintro ⟨hx,h0,hz,hxa,hxb⟩
      have hxB : x ∈ sites P d := h.cover ▸ mem_range.mpr hx
      simp [sites,hset,h0,hz,hxa,hxb] at hxB
      exact hxB
  let D : Diagram := ⟨d,a,b,c⟩
  refine ⟨D,rfl,?_,?_,?_,row_for_partition h.pos (mem_range.mp h.spare_mem) ha hb hc hh.1 hh.2.2
    (h.sized _ haP) (h.sized _ hbP) (h.avoid _ haP) (h.avoid _ hbP) (dis hai hbi hh.1.ne) hcomp⟩
  · intro i hi
    exact (info _ (by simpa [D,Diagram.ids,hI] using hi)).1
  · apply List.Nodup.map_on (fun x hx y hy he => inj (by simpa [D,Diagram.ids,hI] using hx)
      (by simpa [D,Diagram.ids,hI] using hy) he)
    simp [D,Diagram.ids,hh.1.ne,hh.2.1.ne,hh.2.2.ne]
  · simp [D,Diagram.ids,hset]

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

variable {α : Type*} [LinearOrder α]

def LeftClosed (G : Finset α → Prop) : Prop :=
  ∀ ⦃e⦄, G e → ∀ ⦃x y⦄, x < y → y ∈ e → x ∉ e → G (insert x (e.erase y))

private lemma shift_down_prefix {G : Finset α → Prop} (hs : LeftClosed G)
    {xs ys : List α} (cmp : List.Forall₂ (· ≤ ·) xs ys)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (A : Finset α) (hA : ∀ z ∈ A, ∀ x ∈ xs, z < x)
    (H : G (A ∪ ys.toFinset)) : G (A ∪ xs.toFinset) := by
  induction cmp generalizing A with
  | nil => simpa using H
  | @cons x y xs ys hxy hrest ih =>
    obtain ⟨hxs,hx⟩ := List.pairwise_cons.mp hx
    obtain ⟨hys,hy⟩ := List.pairwise_cons.mp hy
    have hAx : x ∉ A := fun h => (lt_irrefl x) (hA x h x (.head _))
    have hAy : y ∉ A := fun h => (not_lt_of_ge hxy) (hA y h x (.head _))
    have hyt : y ∉ ys := fun h => (lt_irrefl y) (hys y h)
    have hxt : x ∉ ys := fun h => (not_lt_of_ge hxy) (hys x h)
    have hnew : G (insert x A ∪ ys.toFinset) := by
      rcases hxy.eq_or_lt with rfl|hlt
      · simpa [Finset.union_insert,Finset.insert_union] using H
      · have swap := hs H hlt (by simp) (by simp [hlt.ne,hAx,hxt])
        convert swap using 1
        ext z
        by_cases hz : z = y <;> simp_all [Finset.mem_union,Finset.mem_insert]
    have ht := ih hx hy (insert x A) (by
      intro z hz a ha
      rcases mem_insert.mp hz with rfl|hz
      · exact hxs _ ha
      · exact hA _ hz _ (List.mem_cons_of_mem _ ha)) hnew
    simpa [Finset.union_insert,Finset.insert_union] using ht

lemma shift_down {G : Finset α → Prop} (hs : LeftClosed G)
    {xs ys : List α} (cmp : List.Forall₂ (· ≤ ·) xs ys)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (h : G ys.toFinset) : G xs.toFinset := by
  simpa using shift_down_prefix hs cmp hx hy ∅ (by simp) (by simpa using h)

lemma forall₂_le_of_leCoords {xs ys : List ℕ} (h : leCoords xs ys = true) :
    List.Forall₂ (· ≤ ·) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [leCoords]
  | cons x xs ih =>
    cases ys with
    | nil => simp [leCoords] at h
    | cons y ys =>
      obtain ⟨hxy,hrest⟩ := Bool.and_eq_true_iff.mp h
      exact .cons (of_decide_eq_true hxy) (ih hrest)

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

noncomputable def placement (U : Finset ℕ) {m : ℕ} (h : U.card=m) (i : ℕ) : ℕ :=
  if hi : i < m then U.orderEmbOfFin h ⟨i,hi⟩ else U.sup id+i+1

lemma placement_mono (U : Finset ℕ) {m : ℕ} (h : U.card=m) : StrictMono (placement U h) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases hn : i + 1 < m
  · have hi : i < m := by omega
    simp only [placement,dif_pos hi,dif_pos hn]
    exact (U.orderEmbOfFin h).strictMono (by simp)
  · by_cases hi : i < m
    · simp only [placement,dif_pos hi,dif_neg hn]
      have hb := U.orderEmbOfFin_mem h ⟨i,hi⟩
      have hmax : U.orderEmbOfFin h ⟨i,hi⟩ ≤ U.sup id := le_sup (f := id) hb
      omega
    · simp [placement,hi,hn]

noncomputable def placeEmb (U : Finset ℕ) {m : ℕ} (h : U.card=m) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (placement U h) (placement_mono U h)

lemma placement_range (U : Finset ℕ) {m : ℕ} (h : U.card=m) :
    (range m).map (placeEmb U h).toEmbedding = U := by
  refine Eq.trans ?_ (U.map_orderEmbOfFin_univ h)
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨⟨i,mem_range.mp hi⟩,mem_univ _,by simp [placeEmb,placement,mem_range.mp hi]⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨i.val,mem_range.mpr i.isLt,by simp [placeEmb,placement,i.isLt]⟩

def pull (f : ℕ ↪o ℕ) (m : ℕ) (e : Finset ℕ) : Finset ℕ :=
  (range m).filter fun i => f i ∈ e

lemma pull_map (f : ℕ ↪o ℕ) {m : ℕ} {e : Finset ℕ} (he : e ⊆ range m) :
    pull f m (e.map f.toEmbedding) = e := by
  ext x
  simp [pull]
  exact fun hx => mem_range.mp (he hx)

lemma map_pull (f : ℕ ↪o ℕ) {m : ℕ} {e : Finset ℕ} (he : e ⊆ (range m).map f.toEmbedding) :
    (pull f m e).map f.toEmbedding = e := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (he hx)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩

lemma placement_zero (U : Finset ℕ) {m : ℕ} (h : U.card=m) (h0 : 0 ∈ U) : placeEmb U h 0 = 0 := by
  rw [← placement_range U h] at h0
  obtain ⟨i,_,hi⟩ := mem_map.mp h0
  have hm := (placeEmb U h).monotone (Nat.zero_le i)
  change placeEmb U h i = 0 at hi
  omega

lemma pull_shift {G : Finset ℕ → Prop} (hs : LeftClosed G) (f : ℕ ↪o ℕ) :
    LeftClosed (fun e => G (e.map f.toEmbedding)) := by
  intro e he i j hij hj hi
  have h := hs he (f.strictMono hij) (mem_map.mpr ⟨j,hj,rfl⟩) (by simpa using hi)
  simpa [map_insert,map_erase] using h

end FranklCliqueRange
end


section
namespace FranklCliqueRange


set_option maxRecDepth 5000 in
noncomputable def familyMask (G : Finset ℕ → Prop) : ℕ := by
  classical
  exact encodeList ((List.range 220).filter fun i => decide (G (edgeNat i)))

set_option maxRecDepth 5000 in
lemma familyMask_spec {G : Finset ℕ → Prop} {i : ℕ} :
    (familyMask G).testBit i = true ↔ i < 220 ∧ G (edgeNat i) := by
  classical
  simp [familyMask,encodeList_spec]

set_option maxRecDepth 5000 in
lemma familyMask_bounded {G : Finset ℕ → Prop} {i : ℕ} (h : (familyMask G).testBit i = true) :
    (2^220-1 : ℕ).testBit i = true := by
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (familyMask_spec.mp h).1

set_option maxRecDepth 5000 in
lemma familyMask_closed {G : Finset ℕ → Prop} (hs : LeftClosed G)
    (extend : ∀ e, G e → e.card = 2 → ∀ x < 11, x ∉ e → G (insert x e))
    (i j : ℕ) (himp : (aboveMasks[i]?.getD 0).testBit j = true)
    (hj : (familyMask G).testBit j = true) : (familyMask G).testBit i = true := by
  obtain ⟨hj,hG⟩ := familyMask_spec.mp hj
  have hi : i < 220 := by
    by_contra! h
    have hsize : aboveMasks.size = 220 := by decide
    simp [Array.getElem?_eq_none (by omega : aboveMasks.size ≤ i)] at himp
  refine familyMask_spec.mpr ⟨hi,?_⟩
  have imp := implies_of_bit hi hj himp
  simp only [impliesCode,Bool.or_eq_true,Bool.and_eq_true_iff,beq_iff_eq] at imp
  rcases imp with h|⟨⟨_,hlen⟩,h⟩
  · exact shift_down hs (forall₂_le_of_leCoords h) (point_spec ⟨i,hi⟩).1
      (point_spec ⟨j,hj⟩).1 hG
  · obtain ⟨hpair,hw,hx,hn⟩ := widening_spec ⟨j,hj⟩ hlen
    have hc : (edgeNat j).card = 2 := (point_spec ⟨j,hj⟩).2.1.trans hlen
    exact shift_down hs (forall₂_le_of_leCoords h) (point_spec ⟨i,hi⟩).1 hpair
      (hw ▸ extend _ hG hc _ hx hn)

set_option maxRecDepth 5000 in
def auxPoints (D : Diagram) (b : ℕ) : List ℕ :=
  let mid := ((pts b)[1]?).getD 11
  [0,min D.spare mid,max D.spare mid]

set_option maxRecDepth 5000 in
lemma familyMask_fixed {D : Diagram} {G : Finset ℕ → Prop} (hs : LeftClosed G)
    (bases : ∀ b ∈ D.ids, b < 220 ∧ (pts b).length = 3 ∧ G (edgeNat b))
    (aux : ∀ b ∈ D.ids, (auxPoints D b).Pairwise (· < ·) ∧ G (auxPoints D b).toFinset)
    (i : ℕ) (h : D.forced i = true) : (familyMask G).testBit i = true := by
  obtain ⟨b,hb,how⟩ := List.any_eq_true.mp h
  obtain ⟨hbnd,hlen,hG⟩ := bases b hb
  change (leCoords (pts i) (pts b) || leCoords (pts i) (auxPoints D b)) = true at how
  have lift {xs : List ℕ} (hc : leCoords (pts i) xs = true) (hlen : xs.length = 3)
      (hxs : xs.Pairwise (· < ·)) (hxG : G xs.toFinset) : (familyMask G).testBit i = true := by
    have hcomp := forall₂_le_of_leCoords hc
    have hi : i<220 := by
      by_contra! hn
      have hsize : edgePoints.size = 220 := by decide
      have he := hcomp.length_eq
      simp [pts,Array.getElem?_eq_none (by omega : edgePoints.size ≤ i),hlen] at he
    exact familyMask_spec.mpr ⟨hi,shift_down hs hcomp (point_spec ⟨i,hi⟩).1 hxs hxG⟩
  rcases Bool.or_eq_true_iff.mp how with h|h
  · exact lift h hlen (point_spec ⟨b,hbnd⟩).1 hG
  · exact lift h rfl (aux b hb).1 (aux b hb).2

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange


set_option maxRecDepth 5000 in
def physicalWidth (B : List (Finset ℕ)) (e : Finset ℕ) :=
  B.countP (fun b => decide (¬ Disjoint e b))

set_option maxRecDepth 5000 in
lemma physical_width_eq {D : Diagram} {i : ℕ} (hi : i < 220) (hb : ∀ j ∈ D.ids, j < 220) :
    D.width i = physicalWidth (D.ids.map edgeNat) (edgeNat i) := by
  unfold Diagram.width physicalWidth
  rw [List.countP_map]
  apply List.countP_congr
  intro j hj
  simp [bits_disjoint hi (hb j hj)]

set_option maxRecDepth 5000 in
noncomputable def physicalLayer (B : List (Finset ℕ)) (G : Finset ℕ → Prop)
    (k w : ℕ) (present : Bool) : ℕ := by
  classical
  exact (((range 11).powersetCard k).filter fun e =>
    physicalWidth B e = w ∧ decide (G e) = present).card

set_option maxRecDepth 5000 in
lemma physical_layer_eq {D : Diagram} (hb : ∀ j ∈ D.ids, j < 220) (G : Finset ℕ → Prop)
    {k : ℕ} (hk : k=2 ∨ k=3) (w : ℕ) (present : Bool) :
    D.layer (familyMask G) k w present = physicalLayer (D.ids.map edgeNat) G k w present := by
  classical
  let pred := fun i => (pts i).length==k && D.width i==w && (familyMask G).testBit i==present
  let L := (List.range 220).filter pred
  have hmemBits (i : ℕ) (hi : i<220) : (familyMask G).testBit i = decide (G (edgeNat i)) := by
    apply Bool.eq_iff_iff.mpr
    simp [familyMask_spec,hi]
  have hmem (i : ℕ) : i ∈ L ↔ i<220 ∧ (edgeNat i).card=k ∧
      physicalWidth (D.ids.map edgeNat) (edgeNat i)=w ∧ decide (G (edgeNat i))=present := by
    simp only [L,List.mem_filter,List.mem_range,pred,Bool.and_eq_true_iff,beq_iff_eq]
    by_cases hi : i<220
    · rw [(point_spec ⟨i,hi⟩).2.1,physical_width_eq hi hb,hmemBits i hi]
      tauto
    · simp [hi]
  have heq : L.toFinset.image edgeNat =
      ((range 11).powersetCard k).filter (fun e => physicalWidth (D.ids.map edgeNat) e=w ∧
        decide (G e)=present) := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      obtain ⟨hi,hcard,hw,hp⟩ := (hmem i).mp (List.mem_toFinset.mp hi)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(point_spec ⟨i,hi⟩).2.2.1,hcard⟩,hw,hp⟩
    · intro he
      obtain ⟨hpot,hw,hp⟩ := mem_filter.mp he
      have hu : e ∈ (range 220).image edgeNat := by
        rw [nat_edge_universe]
        rcases hk with rfl|rfl
        · exact mem_union_left _ hpot
        · exact mem_union_right _ hpot
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨i,List.mem_toFinset.mpr ((hmem i).mpr
        ⟨mem_range.mp hi,(mem_powersetCard.mp hpot).2,hw,hp⟩),rfl⟩
  have hsub : ↑L.toFinset ⊆ (↑(range 220) : Set ℕ) :=
    fun i hi => mem_range.mpr ((hmem i).mp (List.mem_toFinset.mp hi)).1
  change (List.range 220).countP pred = _
  rw [List.countP_eq_length_filter]
  calc
    L.length = L.toFinset.card := (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm
    _ = (L.toFinset.image edgeNat).card := (card_image_of_injOn (nat_edge_injective.mono hsub)).symm
    _ = _ := congrArg card heq

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

lemma width_on_set (L : List (Finset ℕ)) (hn : L.Nodup) (e : Finset ℕ) :
    physicalWidth L e = (touches L.toFinset e).card := by
  rw [physicalWidth,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext x
  simp [touches]

lemma width_under_map (f : ℕ ↪o ℕ) (L : List (Finset ℕ)) (e : Finset ℕ) :
    physicalWidth (L.map (Finset.map f.toEmbedding)) (e.map f.toEmbedding) = physicalWidth L e := by
  simp [physicalWidth,List.countP_map,Function.comp_def,Finset.disjoint_map]

noncomputable def groundLayer (B : Finset ℕ) (G : Finset ℕ → Prop) (k : ℕ) (p : Bool) := by
  classical
  exact (B.powersetCard k).filter fun e => decide (G e)=p

def restriction (G : Finset ℕ → Prop) (f : ℕ ↪o ℕ) (e : Finset ℕ) :=
  e ⊆ range 11 ∧ G (e.map f.toEmbedding)

lemma section_count {M T : Finset (Finset ℕ)} {d : ℕ} (hT : T ⊆ M)
    (hD : (M : Set (Finset ℕ)).PairwiseDisjoint id) (hsp : ∀ b ∈ M, 0∉b ∧ d∉b)
    (f : ℕ ↪o ℕ) (hf : (range 11).map f.toEmbedding = sites T d)
    (L : List (Finset ℕ)) (hn : L.Nodup) (hL : (L.map (Finset.map f.toEmbedding)).toFinset = T)
    (G : Finset ℕ → Prop) (k w : ℕ) (p : Bool) :
    physicalLayer L (restriction G f) k w p =
      localCount (groundLayer (sites M d) G k p) (touches M) T w := by
  classical
  let src := ((range 11).powersetCard k).filter fun e =>
    physicalWidth L e = w ∧ decide (restriction G f e)=p
  let dst := ((groundLayer (sites M d) G k p).filter (fun e => (touches M e).card=w)).filter
    (fun e => touches M e ⊆ T)
  have hsub : sites T d ⊆ sites M d := by
    apply insert_subset_insert 0 (insert_subset_insert d ?_)
    exact fun x hx => by
      obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨b,hT hb,hx⟩
  have width (e : Finset ℕ) : physicalWidth L e = (touches T (e.map f.toEmbedding)).card := by
    rw [← width_under_map f,← hL,width_on_set]
    exact hn.map (Finset.map_injective f.toEmbedding)
  have hp (e : Finset ℕ) (he : e⊆range 11) : decide (restriction G f e) = decide (G (e.map f.toEmbedding)) := by
    simp [restriction,he]
  have image_eq : src.image (Finset.map f.toEmbedding) = dst := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨hge,hwe,hpe⟩ := mem_filter.mp he
      obtain ⟨hes,hek⟩ := mem_powersetCard.mp hge
      have hm : e.map f.toEmbedding ⊆ sites T d := hf ▸ Finset.map_subset_map.mpr hes
      have htouch := (touch_restrict hT hD d hsp (hm.trans hsub)).mpr hm
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hm.trans hsub,by simpa using hek⟩,hp e hes ▸ hpe⟩,?_⟩,htouch⟩
      rw [touches_restrict_eq hT htouch,← width]
      exact hwe
    · intro hx
      obtain ⟨hx,htouch⟩ := mem_filter.mp hx
      obtain ⟨hx,hw⟩ := mem_filter.mp hx
      obtain ⟨hpot,hpresent⟩ := mem_filter.mp hx
      obtain ⟨hxB,hxc⟩ := mem_powersetCard.mp hpot
      have hr := (touch_restrict hT hD d hsp hxB).mp htouch
      have hlocal : x∈((range 11).map f.toEmbedding).powersetCard k := by
        rw [hf]
        exact mem_powersetCard.mpr ⟨hr,hxc⟩
      rw [powersetCard_map] at hlocal
      obtain ⟨e,he,rfl⟩ := mem_map.mp hlocal
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,(width e).trans ((congrArg card (touches_restrict_eq hT htouch)).symm.trans hw),by rw [hp _ (mem_powersetCard.mp he).1]; exact hpresent⟩,rfl⟩
  exact (card_image_of_injective src (Finset.map_injective f.toEmbedding)).symm.trans (congrArg card image_eq)

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

structure LocalCopy (T : Finset (Finset ℕ)) (d : ℕ) (G : Finset ℕ → Prop) where
  f : ℕ ↪o ℕ
  D : Diagram
  P : Finset (Finset ℕ)
  fzero : f 0 = 0
  fspare : f D.spare = d
  fsupport : (range 11).map f.toEmbedding = sites T d
  partition : Blocks (range 11) (restriction G f) 3 D.spare P
  represents : Represents P D.spare D
  blocks_back : ((D.ids.map edgeNat).map (Finset.map f.toEmbedding)).toFinset=T

theorem local_copy_exists {B G s d M} (H : Blocks B G s d M) {T : Finset (Finset ℕ)}
    (hT : T⊆M) (ht : T.card=3) : Nonempty (LocalCopy T d G) := by
  classical
  let U := sites T d
  have hU : U.card = 11 := by
    rw [sites_card d H.pos.ne' (fun e he => H.avoid e (hT he)) (fun e he => H.sized e (hT he))
      (fun _ hi _ hj h => H.matching (hT hi) (hT hj) h),ht]
  let f := placeEmb U hU
  have hf : (range 11).map f.toEmbedding=U := placement_range U hU
  have hf0 : f 0=0 := placement_zero U hU (mem_insert_self ..)
  have hzmem : d ∈ (range 11).map f.toEmbedding := hf ▸ mem_insert_of_mem (mem_insert_self ..)
  obtain ⟨z,hz,hfz⟩ := mem_map.mp hzmem
  change f z=d at hfz
  have hz0 : 0<z := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact H.pos.ne (hf0.symm.trans hfz)
  let P := T.image (pull f 11)
  have hb (e) (he : e∈T) : e ⊆ (range 11).map f.toEmbedding := by
    rw [hf]
    exact fun _ hx => mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨_,he,hx⟩))
  have hinj : Set.InjOn (pull f 11) ↑T := by
    intro a ha b hb' hh
    rw [← map_pull f (hb a ha),← map_pull f (hb b hb'),hh]
  have hP : P.card=3 := (card_image_of_injOn hinj).trans ht
  have hlocal (e) (he : e∈P) : restriction G f e ∧ e.card=3 ∧ 0∉e ∧ z∉e := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    have heq := map_pull f (hb _ hg)
    have hne := H.avoid _ (hT hg)
    refine ⟨⟨filter_subset ..,by rw [heq]; exact H.belongs _ (hT hg)⟩,?_,?_,?_⟩
    · rw [← card_map f.toEmbedding,heq]
      exact H.sized _ (hT hg)
    · intro h
      exact hne.1 (hf0 ▸ (mem_filter.mp h).2)
    · intro h
      exact hne.2 (hfz ▸ (mem_filter.mp h).2)
  have hdis : (P : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro e he g hg hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hg
    apply (Finset.disjoint_map f.toEmbedding).mp
    simp only [id_eq,map_pull f (hb _ ha),map_pull f (hb _ hb')]
    exact H.matching (hT ha) (hT hb') (fun h => hne (congrArg _ h))
  have hblocks : Blocks (range 11) (restriction G f) 3 z P := by
    refine ⟨hz0,hP,fun e he => (hlocal e he).1,fun e he => (hlocal e he).2.1,
      fun e he => (hlocal e he).2.2,hdis,?_⟩
    apply eq_of_subset_of_card_le
    · apply insert_subset (by simp) (insert_subset hz ?_)
      exact biUnion_subset.mpr fun e he => (hlocal e he).1.1
    · rw [sites_card z hz0.ne' (fun e he => (hlocal e he).2.2) (fun e he => (hlocal e he).2.1) hdis,hP]
      decide
  obtain ⟨D,hD⟩ := represent_partition hblocks
  refine ⟨f,D,P,hf0,hD.spare ▸ hfz,hf,hD.spare ▸ hblocks,hD.spare ▸ hD,?_⟩
  have hback : ((D.ids.map edgeNat).map (Finset.map f.toEmbedding)).toFinset =
      (D.ids.map edgeNat).toFinset.image (Finset.map f.toEmbedding) := by ext; simp
  rw [hback,hD.allBlocks,Finset.image_image]
  ext e
  constructor
  · intro he
    obtain ⟨g,hg,heq⟩ := mem_image.mp he
    rw [← heq]
    change (pull f 11 g).map f.toEmbedding ∈ T
    rwa [map_pull f (hb g hg)]
  · intro he
    exact mem_image.mpr ⟨e,he,map_pull f (hb e he)⟩

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

/-- Adjoin only triples through zero with another point below the least spare.
A matching that uses a new triple supplies a partition with a smaller spare. -/
def augment (G : Finset ℕ → Prop) (d : ℕ) (e : Finset ℕ) : Prop :=
  G e ∨ (e.card = 3 ∧ 0 ∈ e ∧ ∃ x ∈ e, 0 < x ∧ x < d)

lemma augment_shifted {G : Finset ℕ → Prop} {d : ℕ} (hs : LeftClosed G) : LeftClosed (augment G d) := by
  intro e hg i j hij hj hi
  rcases hg with hg|⟨hc,h0,x,hx,hx0,hxd⟩
  · exact Or.inl (hs hg hij hj hi)
  · right
    have hi0 : i ≠ 0 := fun h => hi (h ▸ h0)
    have hj0 : j ≠ 0 := by omega
    refine ⟨?_,mem_insert_of_mem (mem_erase.mpr ⟨hj0.symm,h0⟩),?_⟩
    · rw [card_insert_of_notMem (by simp [hi]),card_erase_of_mem hj,hc]
    · by_cases hxj : x=j
      · exact ⟨i,mem_insert_self ..,Nat.pos_of_ne_zero hi0,by omega⟩
      · exact ⟨x,mem_insert_of_mem (mem_erase.mpr ⟨hxj,hx⟩),hx0,hxd⟩

lemma augment_extend {G : Finset ℕ → Prop} {B : Finset ℕ} {d : ℕ}
    (extend : ∀ e, G e → e.card < 3 → ∀ x ∈ B, x ∉ e → G (insert x e))
    (e) (h : augment G d e) (hc : e.card<3) (x) (hx : x∈B) (hn : x∉e) :
    augment G d (insert x e) := by
  rcases h with hg|⟨h,_,_⟩
  · exact Or.inl (extend e hg hc _ hx hn)
  · omega

lemma optimal_aug {G : Finset ℕ → Prop} {B : Finset ℕ} {s d : ℕ} {M : Finset (Finset ℕ)}
    (h : Optimal B G s d M) : Optimal B (augment G d) s d M := by
  intro z N hN
  apply h z N
  refine { hN with belongs := ?_ }
  intro e he
  exact (hN.belongs e he).elim id (fun hx => ((hN.avoid e he).1 hx.2.1).elim)

theorem no_aug_matching {G : Finset ℕ → Prop} {B : Finset ℕ} {s d : ℕ} {M : Finset (Finset ℕ)}
    (hB : B.card = 3*s+2) (h0 : 0∈B)
    (below : ∀ x < d, x ∈ B) (ground : ∀ e, G e → e ⊆ B ∧ e.card ≤ 3)
    (extend : ∀ e, G e → e.card < 3 → ∀ x ∈ B, x ∉ e → G (insert x e))
    (hopt : Optimal B G s d M)
    (hno : ∀ a : Fin (s+1) → Finset ℕ, (∀ i, G (a i)) →
      ¬Pairwise (fun i j => Disjoint (a i) (a j)))
    (a : Fin (s+1) → Finset ℕ) (ha : ∀ i, augment G d (a i))
    (hdis : Pairwise (fun i j => Disjoint (a i) (a j))) : False := by
  classical
  by_cases hall : ∀ i, G (a i)
  · exact hno a hall hdis
  push Not at hall
  obtain ⟨k,hk⟩ := hall
  obtain ⟨_,hak,x,hx,hx0,hxd⟩ := (ha k).resolve_left hk
  let b := fun i : Fin s => a (k.succAbove i)
  have avoid (i : Fin s) : 0 ∉ b i ∧ x ∉ b i := by
    have hd := hdis (Fin.succAbove_ne k i)
    exact ⟨fun h => disjoint_left.mp hd h hak,fun h => disjoint_left.mp hd h hx⟩
  have hb (i : Fin s) : G (b i) ∧ b i ⊆ B ∧ (b i).card ≤ 3 ∧ 0 ∉ b i ∧ x ∉ b i := by
    have hg : G (b i) := (ha (k.succAbove i)).elim id (fun h => ((avoid i).1 h.2.1).elim)
    exact ⟨hg,(ground _ hg).1,(ground _ hg).2,avoid i⟩
  obtain ⟨N,hN⟩ := blocks_of_avoiding hB hx0 h0 (below _ hxd) extend b hb
    (fun _ _ h => hdis (Fin.succAbove_right_injective.ne h))
  exact hxd.not_ge (hopt x N hN).1

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

lemma restriction_shifted {G : Finset ℕ → Prop} (hs : LeftClosed G) (f : ℕ ↪o ℕ) :
    LeftClosed (restriction G f) := by
  intro e he i j hij hj hi
  refine ⟨insert_subset (mem_range.mpr (hij.trans (mem_range.mp (he.1 hj))))
    ((erase_subset ..).trans he.1),?_⟩
  exact pull_shift hs f he.2 hij hj hi

lemma LocalCopy.base_info {T d G} (q : LocalCopy T d G) {b : ℕ} (hb : b∈q.D.ids) :
    b<220 ∧ (pts b).length=3 ∧ restriction G q.f (edgeNat b) := by
  have hi := q.represents.bounded b hb
  have he : edgeNat b ∈ q.P := q.represents.allBlocks ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)
  exact ⟨hi,(point_spec ⟨b,hi⟩).2.1.symm.trans (q.partition.sized _ he),q.partition.belongs _ he⟩

lemma auxiliary_triples {T d G} (q : LocalCopy T d (augment G d)) (hs : LeftClosed G)
    (b : ℕ) (hb : b ∈ q.D.ids) :
    (auxPoints q.D b).Pairwise (· < ·) ∧ restriction (augment G d) q.f (auxPoints q.D b).toFinset := by
  obtain ⟨hi,hlen,hg⟩ := q.base_info hb
  obtain ⟨a,v,c,he⟩ := List.length_eq_three.mp hlen
  have hpts := (point_spec ⟨b,hi⟩).1
  rw [he] at hpts
  have hlt : a<v ∧ a<c ∧ v<c := by simpa [and_assoc] using hpts
  have hm : edgeNat b ∈ q.P := q.represents.allBlocks ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have heS : edgeNat b={a,v,c} := by simp [edgeNat,he]
  obtain ⟨h0,hz⟩ := q.partition.avoid _ hm
  have hav : 0<v := by omega
  have hsp := q.partition.pos
  have hne : v ≠ q.D.spare := fun h => hz (by simp [heS,← h])
  have hv11 : v<11 := mem_range.mp (hg.1 (by simp [heS]))
  have hz11 : q.D.spare < 11 := mem_range.mp q.partition.spare_mem
  have haux : auxPoints q.D b=[0,min q.D.spare v,max q.D.spare v] := by simp [auxPoints,he]
  rw [haux]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_right h.le,max_eq_left h.le]
    refine ⟨by simp [hav,h,hsp],?_,Or.inr ⟨?_,?_,q.f v,?_,?_,?_⟩⟩
    · simp [insert_subset,hv11,hz11]
    · simp [Finset.card_insert_of_notMem,h.ne,hav.ne,hsp.ne]
    · exact mem_map.mpr ⟨0,by simp,q.fzero⟩
    · exact mem_map.mpr ⟨v,by simp,rfl⟩
    · exact q.fzero ▸ q.f.strictMono hav
    · exact (q.f.strictMono h).trans_eq q.fspare
  · rw [min_eq_left h.le,max_eq_right h.le]
    have hsort : [0,q.D.spare,v].Pairwise (· < ·) := by simp [hsp,h,hav]
    refine ⟨hsort,?_⟩
    apply shift_down (restriction_shifted (augment_shifted hs) q.f) (ys := [a,v,c])
      (.cons (Nat.zero_le _) (.cons h.le (.cons hlt.2.2.le .nil))) hsort hpts
    simpa [edgeNat,he] using hg

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

lemma outside_disjoint {M T : Finset (Finset ℕ)} (d : ℕ) (ht : T⊆M)
    (hm : (M : Set (Finset ℕ)).PairwiseDisjoint id) (hs : ∀ b ∈ M, 0∉b ∧ d∉b)
    {b : Finset ℕ} (hb : b ∈ M \ T) : Disjoint b (sites T d) := by
  obtain ⟨hbM,hbT⟩ := mem_sdiff.mp hb
  apply disjoint_left.mpr
  intro x hxb hxs
  simp only [sites,mem_insert,mem_biUnion,id_eq] at hxs
  rcases hxs with rfl|rfl|⟨c,hc,hxc⟩
  · exact (hs b hbM).1 hxb
  · exact (hs b hbM).2 hxb
  · exact disjoint_left.mp (hm hbM (ht hc) (fun he => hbT (he ▸ hc))) hxb hxc

lemma splice_matching {G B s d M} (H : Blocks B G s d M) {T A : Finset (Finset ℕ)} (ht : T⊆M)
    (hA : (A : Set (Finset ℕ)).PairwiseDisjoint id) (ha : ∀ e∈A, e ⊆ sites T d) :
    Disjoint (M \ T) A ∧ (((M \ T) ∪ A : Finset _) : Set (Finset ℕ)).PairwiseDisjoint id := by
  have cross {b e} (hb : b∈M \ T) (he : e∈A) : Disjoint b e :=
    (outside_disjoint d ht H.matching H.avoid hb).mono_right (ha e he)
  refine ⟨disjoint_left.mpr (fun b hb he => ?_),?_⟩
  · have hz := disjoint_self.mp (cross hb he)
    have hh := H.sized b (mem_sdiff.mp hb).1
    simp [hz] at hh
  · rw [coe_union,Set.pairwiseDisjoint_union]
    exact ⟨fun _ hi _ hj hne => H.matching (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hne,hA,fun _ hb _ he _ => cross hb he⟩

lemma indexed_of_matching {α : Type*} [DecidableEq α] {r : ℕ} {A : Finset (Finset α)}
    (hc : A.card=r) (hd : (A : Set (Finset α)).PairwiseDisjoint id) :
    ∃ a : Fin r → Finset α, (∀ i, a i ∈ A) ∧ Pairwise (fun i j => Disjoint (a i) (a j)) := by
  classical
  let f := (Fintype.equivFinOfCardEq (show Fintype.card (↑A : Type _) = r by simpa using hc)).symm
  exact ⟨fun i => (f i).val,fun i => (f i).prop,fun _ _ hn =>
    hd (f _).prop (f _).prop (fun h => hn (f.injective (Subtype.ext h)))⟩

theorem four_forbidden {G B s d M} (H : Blocks B G s d M) {T A : Finset (Finset ℕ)}
    (ht : T⊆M) (hct : T.card=3) (hca : A.card=4)
    (hd : (A : Set (Finset ℕ)).PairwiseDisjoint id) (ha : ∀ e∈A, e⊆sites T d ∧ G e)
    (hno : ∀ a : Fin (s+1) → Finset ℕ, (∀ i, G (a i)) →
      ¬Pairwise (fun i j => Disjoint (a i) (a j))) : False := by
  obtain ⟨hsep,hmat⟩ := splice_matching H ht hd fun e he => (ha e he).1
  have hs : 3 ≤ s := hct ▸ H.count ▸ card_le_card ht
  have hcard : ((M \ T) ∪ A).card = s+1 := by
    rw [card_union_of_disjoint hsep,card_sdiff_of_subset ht,H.count,hct,hca]
    omega
  obtain ⟨a,hmem,hdis⟩ := indexed_of_matching hcard hmat
  apply hno a _ hdis
  intro i
  rcases mem_union.mp (hmem i) with hh|hh
  · exact H.belongs _ (mem_sdiff.mp hh).1
  · exact (ha _ hh).2

end FranklCliqueRange
end


section
namespace FranklCliqueRange

def rankAt (i k : ℕ) := ((pts i)[k]?).getD 11

def positionCost (f : ℕ → ℕ) (C : List ℕ) (k : ℕ) := (C.map fun i => f (rankAt i k)).sum

lemma profile_sum (f : ℕ → ℕ) (C : List ℕ) (k : ℕ) :
    ((profile C k).map f).sum = positionCost f C k := by
  have hp := (List.perm_insertionSort (· ≤ ·) (C.map fun i => rankAt i k)).map f
  simpa [profile,rankAt,positionCost,Function.comp_def] using hp.sum_eq

private lemma mapped_cost_mono {f : ℕ → ℕ} (hf : StrictMono f) {l r : List ℕ}
    (h : List.Forall₂ (· ≤ ·) l r) :
    (l.map f).sum ≤ (r.map f).sum ∧ ((l.map f).sum = (r.map f).sum → l = r) := by
  induction h with
  | nil => simp
  | @cons a b as bs hab _ ih =>
    have hfab := hf.monotone hab
    obtain ⟨hle,he⟩ := ih
    simp only [List.map_cons,List.sum_cons,List.cons.injEq]
    exact ⟨by omega,fun h => ⟨hf.injective (by omega),he (by omega)⟩⟩

private lemma profile_improve {f : ℕ → ℕ} (hf : StrictMono f) {C B : List ℕ} {k : ℕ}
    (h : leCoords (profile C k) (profile B k) = true) (hne : profile C k ≠ profile B k) :
    positionCost f C k < positionCost f B k := by
  rw [← profile_sum,← profile_sum]
  obtain ⟨hle,he⟩ := mapped_cost_mono hf (forall₂_le_of_leCoords h)
  exact lt_of_le_of_ne hle (fun h => hne (he h))

theorem better_improves {D : Diagram} {C : List ℕ} {f : ℕ → ℕ} (hf : StrictMono f)
    (h : D.better C = true) :
    positionCost f C 0 < positionCost f D.ids 0 ∨
    positionCost f C 0 = positionCost f D.ids 0 ∧ positionCost f C 1 < positionCost f D.ids 1 := by
  simp only [Diagram.better,Bool.or_eq_true,Bool.and_eq_true_iff,bne_iff_ne,beq_iff_eq] at h
  rcases h with ⟨hn,hl⟩|⟨⟨he,hn⟩,hl⟩
  · exact Or.inl (profile_improve hf hl hn)
  · right
    exact ⟨by rw [← profile_sum, he,profile_sum],profile_improve hf hl hn⟩

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange


set_option maxRecDepth 5000 in
def coordCost (f : ℕ → ℕ) (C : List (Finset ℕ)) (k : ℕ) :=
  (C.map fun e => f (((e.sort (· ≤ ·))[k]?).getD 11)).sum

set_option maxRecDepth 5000 in
lemma cost_on_edges (f : ℕ → ℕ) (C : List ℕ) (hc : ∀ i ∈ C, i < 220) (k : ℕ) :
    coordCost f (C.map edgeNat) k = positionCost f C k := by
  unfold coordCost positionCost
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have h := (point_spec ⟨i,hc i hi⟩).1
  have hsort : (edgeNat i).sort (· ≤ ·) = pts i := by
    apply (List.toFinset_sort _ (h.imp fun hh => ne_of_lt hh)).mpr
    exact h.imp fun hh => le_of_lt hh
  simp [rankAt,hsort]

set_option maxRecDepth 5000 in
def uncovered (C : List (Finset ℕ)) := (range 11).filter fun x => ∀ e ∈ C, x ∉ e

set_option maxRecDepth 5000 in
lemma leftover_spec {C : List ℕ} (hc : ∀ i ∈ C, i < 220) :
    ((List.range 11).filter (fun p => !((C.map emask).any (fun m => m.testBit p)))).toFinset =
    uncovered (C.map edgeNat) := by
  ext x
  simp only [List.mem_toFinset,List.mem_filter,List.mem_range,Bool.not_eq_true',
    uncovered,Finset.mem_filter,Finset.mem_range,List.any_eq_false,List.mem_map]
  constructor
  · rintro ⟨hx,hn⟩
    refine ⟨hx,?_⟩
    rintro e ⟨i,hi,rfl⟩ he
    have hh := hn _ ⟨i,hi,rfl⟩
    exact hh ((bit_iff_mem (hc i hi)).mpr he)
  · rintro ⟨hx,hn⟩
    refine ⟨hx,?_⟩
    rintro m ⟨i,hi,rfl⟩
    exact fun h => hn _ ⟨i,hi,rfl⟩ ((bit_iff_mem (hc i hi)).mp h)

set_option maxRecDepth 5000 in
/-- The geometric exclusions are a four-edge matching, a smaller spare vertex,
or a decrease of one of the two ordered matching costs. -/
theorem diagram_excludes {G : Finset ℕ → Prop} {D : Diagram} {f : ℕ → ℕ} (hf : StrictMono f)
    (hbase : ∀ i ∈ D.ids, i < 220)
    (noFour : ∀ C : List (Finset ℕ), (∀ e ∈ C, G e) → C.Pairwise Disjoint → C.length ≠ 4)
    (minimal : ∀ C : List (Finset ℕ), (∀ e ∈ C, G e ∧ e.card = 3) → C.Pairwise Disjoint →
      C.length = 3 → ∀ z, 0 < z → uncovered C = {0,z} →
      D.spare ≤ z ∧ (D.spare = z → ¬(coordCost f C 0 < coordCost f (D.ids.map edgeNat) 0 ∨
        coordCost f C 0 = coordCost f (D.ids.map edgeNat) 0 ∧
        coordCost f C 1 < coordCost f (D.ids.map edgeNat) 1)))
    (C : List ℕ) (bad : D.bad C = true) : ∃ i ∈ C, ¬ (familyMask G).testBit i = true := by
  by_contra! hG
  simp only [Diagram.bad,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at bad
  obtain ⟨⟨hbound,hdis⟩,hshape⟩ := bad
  have hc (i) (hi : i ∈ C) : i<220 := of_decide_eq_true (List.all_eq_true.mp hbound i hi)
  have hp : (C.map edgeNat).Pairwise Disjoint := by
    apply List.pairwise_map.mpr
    exact (List.pairwise_map.mp hdis).imp_of_mem fun hi hj hd => (bits_disjoint (hc _ hi) (hc _ hj)).mp hd
  have hall : ∀ e ∈ C.map edgeNat, G e := by
    rintro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact (familyMask_spec.mp (hG i hi)).2
  rcases hshape with h|⟨⟨hlen,ht⟩,hz⟩
  · exact noFour _ hall hp (by simpa using h)
  · have hcards : ∀ e ∈ C.map edgeNat, G e ∧ e.card=3 := by
      intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact ⟨hall _ he,(point_spec ⟨i,hc i hi⟩).2.1.trans (beq_iff_eq.mp (List.all_eq_true.mp ht i hi))⟩
    split at hz
    next z heq =>
      have hlu := leftover_spec hc
      rw [heq] at hlu
      have hnd := (show (List.range 11).Nodup from List.nodup_range).filter (fun p => !((C.map emask).any (fun m => m.testBit p)))
      rw [heq] at hnd
      have hz0 : 0 < z := Nat.pos_of_ne_zero (fun h => by simp [h] at hnd)
      have hm := minimal _ hcards hp (by simpa using hlen) z hz0 (by simpa using hlu.symm)
      simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true_iff,beq_iff_eq] at hz
      rcases hz with hlt|⟨heq',hbetter⟩
      · omega
      · apply hm.2 heq'.symm
        simpa only [cost_on_edges f _ hc,cost_on_edges f _ hbase] using (better_improves hf hbetter)
    next => contradiction

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

theorem alternate_partition {G B s d M} (H : Blocks B G s d M) (ho : Optimal B G s d M)
    {T A : Finset (Finset ℕ)} (ht : T⊆M) (hct : T.card=3) (hca : A.card=3)
    (hd : (A : Set (Finset ℕ)).PairwiseDisjoint id) (ha : ∀ e∈A, e⊆sites T d ∧ G e ∧ e.card=3)
    (z : ℕ) (hz : 0<z) (hzU : z∈sites T d) (havoid : ∀ e∈A, 0∉e ∧ z∉e) :
    d≤z ∧ (d=z → ¬(blockCost A 0 < blockCost T 0 ∨
      blockCost A 0 = blockCost T 0 ∧ blockCost A 1 < blockCost T 1)) := by
  obtain ⟨hsep,hmat⟩ := splice_matching H ht hd fun e he => (ha e he).1
  let N := (M \ T) ∪ A
  have hU : sites T d ⊆ B := by
    rw [← H.cover]
    apply insert_subset_insert 0 (insert_subset_insert d ?_)
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨b,ht hb,hx⟩
  have hcount : N.card=s := by
    have hle : 3 ≤ s := hct ▸ H.count ▸ card_le_card ht
    dsimp [N]
    rw [card_union_of_disjoint hsep,card_sdiff_of_subset ht,H.count,hca,hct]
    omega
  have member (e) (he : e∈N) : G e ∧ e.card=3 ∧ e⊆B ∧ 0∉e ∧ z∉e := by
    rcases mem_union.mp he with he|he
    · have heM := (mem_sdiff.mp he).1
      exact ⟨H.belongs e heM,H.sized e heM,by
        rw [← H.cover]
        exact fun _ hx => mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨_,heM,hx⟩)),
        (H.avoid e heM).1,fun hx => disjoint_left.mp (outside_disjoint d ht H.matching H.avoid he) hx hzU⟩
    · exact ⟨(ha e he).2.1,(ha e he).2.2,(ha e he).1.trans hU,havoid e he⟩
  have sized (e) (he : e∈N) := (member e he).2.1
  have avoid (e) (he : e∈N) := (member e he).2.2.2
  have hn : Blocks B G s z N := by
    refine ⟨hz,hcount,fun e he => (member e he).1,sized,avoid,hmat,?_⟩
    apply eq_of_subset_of_card_le
    · apply insert_subset (hU (mem_insert_self ..)) (insert_subset (hU hzU) ?_)
      exact biUnion_subset.mpr fun e he => (member e he).2.2.1
    · rw [sites_card z hz.ne' avoid sized hmat,hcount,← H.cover,
        sites_card d H.pos.ne' H.avoid H.sized H.matching,H.count]
  obtain ⟨hm,hw⟩ := ho z N hn
  refine ⟨hm,fun he => ?_⟩
  have hk (k : ℕ) : blockCost M k = blockCost (M\T) k + blockCost T k := by
    unfold blockCost
    exact (sum_sdiff ht).symm
  have hnk (k : ℕ) : blockCost N k = blockCost (M\T) k + blockCost A k := sum_union hsep
  obtain ⟨hmin,hmid⟩ := hw he.symm
  rw [hk,hnk] at hmin
  rw [hk,hnk,hk 1,hnk 1] at hmid
  omega

lemma cost_of_mapped (f : ℕ ↪o ℕ) (C : List (Finset ℕ)) (hn : C.Nodup) (k : ℕ)
    (hc : ∀ e∈C, k<e.card) :
    blockCost (C.map (Finset.map f.toEmbedding)).toFinset k = coordCost f C k := by
  unfold blockCost coordCost
  rw [List.sum_toFinset _ (hn.map (Finset.map_injective f.toEmbedding)),List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have hs : (e.sort (· ≤ ·)).map f = (e.map f.toEmbedding).sort (· ≤ ·) :=
    Finset.map_sort _ _ _ _ (fun _ _ _ _ => f.le_iff_le.symm)
  have hk : k < (e.sort (· ≤ ·)).length := by simpa using hc e he
  simp [Function.comp_def,← hs,List.getElem?_eq_getElem hk]

end FranklCliqueRange
end


section
namespace FranklCliqueRange

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows1 : diagramRows1.all rowCheck = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows2 : diagramRows2.all rowCheck = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows3 : diagramRows3.all rowCheck = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows4 : diagramRows4.all rowCheck = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows5 : diagramRows5.all rowCheck = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows6 : diagramRows6.all rowCheck = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows7 : diagramRows7.all rowCheck = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows8 : diagramRows8.all rowCheck = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows9 : diagramRows9.all rowCheck = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem verifiedRows10 : diagramRows10.all rowCheck = true := by decide +kernel

end FranklCliqueRange
end


section
namespace FranklCliqueRange

abbrev score (D : Diagram) (V : ℕ) (s t : ℤ) :=
  localDiff (D.layer V 3 1 false) (D.layer V 3 2 false) (D.layer V 3 3 false)
    (D.layer V 2 1 true) (D.layer V 2 2 true) s t

lemma score_of_enclosure {D : Diagram} {U V : ℕ} {s t : ℤ} (hs : 3 ≤ s) (ht : 0 ≤ t)
    (hpaid : D.paid U = true) (hsub : ∀ i, V.testBit i = true → U.testBit i = true) :
    0 ≤ score D V s t + max 0 (starSurplus s t) := by
  have hp (w : ℕ) : D.layer V 2 w true ≤ D.layer U 2 w true := by
    apply List.countP_mono_left
    intro i _ hi
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at *
    exact ⟨hi.1,hsub i hi.2⟩
  have hm (w : ℕ) : D.layer U 3 w false ≤ D.layer V 3 w false := by
    apply List.countP_mono_left
    intro i _ hi
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at *
    refine ⟨hi.1,?_⟩
    cases h : V.testBit i with
    | false => rfl
    | true => exact (Bool.noConfusion ((hsub i h).symm.trans hi.2))
  have ok := of_decide_eq_true hpaid
  have hv := countsOK_valid ok (by positivity) (by positivity) hs ht
  have c1 : 0 ≤ s-1 := by omega
  have c2 : 0 ≤ s-2 := by omega
  have hl (w) : (D.layer U 3 w false : ℤ) ≤ D.layer V 3 w false := by exact_mod_cast hm w
  have hq (w) : (D.layer V 2 w true : ℤ) ≤ D.layer U 2 w true := by exact_mod_cast hp w
  dsimp [score,localDiff] at *
  nlinarith only [hv,hl 1,mul_le_mul_of_nonneg_left (hl 2) c1,
    mul_le_mul_of_nonneg_left (hl 3) (mul_nonneg c1 c2),
    mul_le_mul_of_nonneg_left (hq 1) ht, mul_le_mul_of_nonneg_left (hq 2) (mul_nonneg ht c1)]

set_option maxRecDepth 10000 in
theorem row_score {v V : ℕ} (hrow : rowCheck v = true) (s t : ℤ) (hs : 3 ≤ s) (ht : 0 ≤ t)
    (bounded : ∀ i, V.testBit i = true → (2^220-1 : ℕ).testBit i = true)
    (fixed : ∀ i, (unpack (v/65536)).forced i = true → V.testBit i = true)
    (absent : ∀ C, (unpack (v/65536)).bad C = true → ∃ i ∈ C, ¬ V.testBit i = true)
    (closed : ∀ i j, (aboveMasks[i]?.getD 0).testBit j = true →
        V.testBit j = true → V.testBit i = true) :
    0 ≤ score (unpack (v/65536)) V s t + max 0 (starSurplus s t) :=
  verify_sound (R := (unpack (v/65536)).rules) (nodes := proofNodes) (H := fun i => V.testBit i = true)
    (depth := 8) (j := v%65536) (U := 2^220-1) fixed absent closed
    (fun _ hp he => score_of_enclosure hs ht hp he) hrow bounded

end FranklCliqueRange
end


section
namespace FranklCliqueRange

theorem every_row_checked {d v : ℕ} (hd₀ : 0 < d) (hd₁ : d < 11) (hv : v ∈ rowsFor d) :
    rowCheck v = true := by
  have h : (rowsFor d).all rowCheck = true := by
    interval_cases d
    · exact verifiedRows1
    · exact verifiedRows2
    · exact verifiedRows3
    · exact verifiedRows4
    · exact verifiedRows5
    · exact verifiedRows6
    · exact verifiedRows7
    · exact verifiedRows8
    · exact verifiedRows9
    · exact verifiedRows10
  exact List.all_eq_true.mp h _ hv

end FranklCliqueRange
end


section
namespace FranklCliqueRange

structure LocalConditions (D : Diagram) (G : Finset ℕ → Prop) (f : ℕ → ℕ) : Prop where
  shifted : LeftClosed G
  extend : ∀ e, G e → e.card=2 → ∀ x<11, x∉e → G (insert x e)
  bases : ∀ b ∈ D.ids, b<220 ∧ (pts b).length=3 ∧ G (edgeNat b)
  aux : ∀ b ∈ D.ids, (auxPoints D b).Pairwise (· < ·) ∧ G (auxPoints D b).toFinset
  noFour : ∀ C : List (Finset ℕ), (∀ e ∈ C, G e) → C.Pairwise Disjoint → C.length≠4
  minimum : ∀ C : List (Finset ℕ), (∀ e ∈ C, G e ∧ e.card=3) → C.Pairwise Disjoint →
    C.length=3 → ∀ z, 0 < z → uncovered C = {0,z} → D.spare ≤ z ∧ (D.spare=z →
      ¬(coordCost f C 0 < coordCost f (D.ids.map edgeNat) 0 ∨
      coordCost f C 0 = coordCost f (D.ids.map edgeNat) 0 ∧
      coordCost f C 1 < coordCost f (D.ids.map edgeNat) 1))

theorem local_weight_inequality {D : Diagram} {G : Finset ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f)
    (hd₀ : 0 < D.spare) (hd₁ : D.spare < 11)
    (hrow : ∃ v ∈ rowsFor D.spare, unpack (v/65536)=D) (H : LocalConditions D G f)
    {s t : ℤ} (hs : 3 ≤ s) (ht : 0 ≤ t) :
    0 ≤ localDiff (physicalLayer (D.ids.map edgeNat) G 3 1 false)
      (physicalLayer (D.ids.map edgeNat) G 3 2 false) (physicalLayer (D.ids.map edgeNat) G 3 3 false)
      (physicalLayer (D.ids.map edgeNat) G 2 1 true) (physicalLayer (D.ids.map edgeNat) G 2 2 true)
      s t + max 0 (starSurplus s t) := by
  obtain ⟨v,hv,hr⟩ := hrow
  have hb (j) (hj : j∈D.ids) := (H.bases _ hj).1
  have h := row_score (V := familyMask G) (every_row_checked hd₀ hd₁ hv) s t hs ht
    (fun _ => familyMask_bounded) (hr ▸ familyMask_fixed H.shifted H.bases H.aux)
    (hr ▸ diagram_excludes hf hb H.noFour H.minimum) (familyMask_closed H.shifted H.extend)
  rw [hr] at h
  simpa only [score,physical_layer_eq hb G (Or.inr rfl : (3:ℕ)=2 ∨ 3=3),
    physical_layer_eq hb G (Or.inl rfl : (2:ℕ)=2 ∨ 2=3)] using h

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

private lemma matching_toFinset {L : List (Finset ℕ)} (hd : L.Pairwise Disjoint) :
    (L.toFinset : Set (Finset ℕ)).PairwiseDisjoint id := by
  induction hd with
  | nil => simp
  | @cons a l h _ ih =>
    intro x hx y hy hxy
    change x ∈ (a::l).toFinset at hx
    change y ∈ (a::l).toFinset at hy
    simp only [List.mem_toFinset,List.mem_cons] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact (hxy rfl).elim
    · exact h _ hy
    · exact (h _ hx).symm
    · exact ih (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) hxy

private lemma nodup_matching {L : List (Finset ℕ)} (hd : L.Pairwise Disjoint)
    (he : ∀ e∈L,e.Nonempty) : L.Nodup := by
  apply hd.imp_of_mem
  intro a b ha _ hh eq
  subst b
  exact (he _ ha).ne_empty (disjoint_self.mp hh)

def transported (f : ℕ ↪o ℕ) (C : List (Finset ℕ)) := (C.map (Finset.map f.toEmbedding)).toFinset

private theorem mapped_matching (f : ℕ ↪o ℕ) {C : List (Finset ℕ)} (hd : C.Pairwise Disjoint) :
    ((transported f C : Finset _) : Set (Finset ℕ)).PairwiseDisjoint id :=
  matching_toFinset (List.pairwise_map.mpr (hd.imp fun hh => (Finset.disjoint_map _).mpr hh))

private theorem transport_iff {f : ℕ ↪o ℕ} {C : List (Finset ℕ)} {g : Finset ℕ} :
    g∈transported f C ↔ ∃ e∈C, e.map f.toEmbedding=g := by simp [transported]

lemma four_local {B G s d M T} (H : Blocks B G s d M) (ht : T⊆M) (htc : T.card=3)
    (q : LocalCopy T d G) (nonempty : ∀ e, G e → e.Nonempty)
    (hno : ∀ a : Fin (s+1) → Finset ℕ, (∀ i, G (a i)) → ¬Pairwise (fun i j => Disjoint (a i) (a j)))
    (C : List (Finset ℕ)) (hc : ∀ e∈C, restriction G q.f e) (hd : C.Pairwise Disjoint) :
    C.length ≠ 4 := by
  intro h4
  have hn := nodup_matching hd (fun e he => by simpa only [Finset.map_nonempty] using nonempty _ (hc e he).2)
  have hcard : (transported q.f C).card=4 := by
    rw [transported,List.toFinset_card_of_nodup (hn.map (Finset.map_injective q.f.toEmbedding)),List.length_map,h4]
  apply four_forbidden H ht htc hcard (mapped_matching _ hd) _ hno
  intro e he
  obtain ⟨g,hg,rfl⟩ := transport_iff.mp he
  exact ⟨q.fsupport ▸ Finset.map_subset_map.mpr (hc g hg).1, (hc g hg).2⟩

lemma minimum_local {B G s d M T} (H : Blocks B G s d M) (ho : Optimal B G s d M)
    (ht : T⊆M) (htc : T.card=3) (q : LocalCopy T d G)
    (C : List (Finset ℕ)) (hc : ∀ e∈C, restriction G q.f e ∧ e.card=3)
    (hd : C.Pairwise Disjoint) (h3 : C.length=3) (z : ℕ) (hz : 0<z) (hu : uncovered C={0,z}) :
    q.D.spare ≤ z ∧ (q.D.spare=z →
      ¬(coordCost q.f C 0 < coordCost q.f (q.D.ids.map edgeNat) 0 ∨
      coordCost q.f C 0 = coordCost q.f (q.D.ids.map edgeNat) 0 ∧
      coordCost q.f C 1 < coordCost q.f (q.D.ids.map edgeNat) 1)) := by
  have hn := nodup_matching hd (fun e he => card_pos.mp (by rw [(hc e he).2]; decide))
  have hcard : (transported q.f C).card=3 := by
    rw [transported,List.toFinset_card_of_nodup (hn.map (Finset.map_injective q.f.toEmbedding)),List.length_map,h3]
  have hzU : z∈uncovered C := by rw [hu]; simp
  have h0U : 0∈uncovered C := by rw [hu]; simp
  have hpz : 0 < q.f z := q.fzero ▸ q.f.strictMono hz
  have hfz : q.f z ∈ sites T d := q.fsupport ▸ mem_map.mpr ⟨z,(mem_filter.mp hzU).1,rfl⟩
  have hloc : ∀ e∈transported q.f C,e⊆sites T d ∧ G e ∧ e.card=3 := by
    intro e he
    obtain ⟨g,hg,rfl⟩ := transport_iff.mp he
    exact ⟨q.fsupport ▸ Finset.map_subset_map.mpr (hc g hg).1.1,(hc g hg).1.2,by simpa using (hc g hg).2⟩
  have avoid (e) (he : e ∈ transported q.f C) : 0∉e ∧ q.f z∉e := by
    obtain ⟨g,hg,rfl⟩ := transport_iff.mp he
    have h0g := (mem_filter.mp h0U).2 g hg
    have hzg := (mem_filter.mp hzU).2 g hg
    exact ⟨q.fzero ▸ (by simpa using h0g : q.f 0 ∉ g.map q.f.toEmbedding),by simpa using hzg⟩
  obtain ⟨hsmall,hbetter⟩ := alternate_partition H ho ht htc hcard (mapped_matching _ hd) hloc
    (q.f z) hpz hfz avoid
  refine ⟨q.f.le_iff_le.mp (q.fspare.le.trans hsmall),fun heq => ?_⟩
  have hev : d=q.f z := q.fspare.symm.trans (congrArg q.f heq)
  have hmin := hbetter hev
  have costA (k : ℕ) (hk : k<3) : blockCost (transported q.f C) k=coordCost q.f C k :=
    cost_of_mapped q.f C hn k (fun e he => (hc e he).2 ▸ hk)
  have costT (k : ℕ) (hk : k<3) : blockCost T k=coordCost q.f (q.D.ids.map edgeNat) k := by
    refine (congrArg (fun S => blockCost S k) q.blocks_back.symm).trans ?_
    apply cost_of_mapped q.f _ q.represents.distinct
    intro e he
    have hp : e∈q.P := q.represents.allBlocks ▸ List.mem_toFinset.mpr he
    rw [q.partition.sized _ hp]
    exact hk
  simpa only [costA 0 (by decide),costA 1 (by decide),costT 0 (by decide),costT 1 (by decide)] using hmin

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

lemma present_touches {G B s d M} (H : Blocks B G s d M)
    (hno : ∀ a : Fin (s+1) → Finset ℕ, (∀ i, G (a i)) → ¬Pairwise (fun i j => Disjoint (a i) (a j)))
    {e : Finset ℕ} (he : G e) : 0 < (touches M e).card := by
  classical
  by_contra! h
  have hem : touches M e=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hd (b) (hb : b∈M) : Disjoint e b := by
    by_contra hn
    have hh : b∈touches M e := mem_filter.mpr ⟨hb,hn⟩
    rw [hem] at hh
    exact notMem_empty _ hh
  have hen : e∉M := by
    intro hh
    have hz := disjoint_self.mp (hd e hh)
    have hc := H.sized e hh
    simp [hz] at hc
  have hs : (insert e M).card=s+1 := by rw [card_insert_of_notMem hen,H.count]
  have hp : ((insert e M : Finset _) : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro a ha b hb hne
    rcases mem_insert.mp ha with hae|haM <;> rcases mem_insert.mp hb with hbe|hbM
    · exact (hne (hae.trans hbe.symm)).elim
    · exact hae ▸ hd _ hbM
    · exact hbe ▸ (hd _ haM).symm
    · exact H.matching haM hbM hne
  obtain ⟨a,ha,hdis⟩ := indexed_of_matching hs hp
  exact hno a (fun i => (mem_insert.mp (ha i)).elim (fun hh => hh ▸ he) (H.belongs _)) hdis

lemma triple_touches {G B s d M} (H : Blocks B G s d M) {e : Finset ℕ} (he : e⊆B) (hc : e.card=3) :
    0 < (touches M e).card := by
  by_contra! hn
  have hh : touches M e ⊆ ∅ := by rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)]
  have hsub := (touch_restrict (T := ∅) (empty_subset M) H.matching d H.avoid (H.cover ▸ he)).mp hh
  have hle := card_le_card hsub
  simp [sites,H.pos.ne,hc] at hle

lemma no_third_pair_layer (B : Finset ℕ) (G : Finset ℕ → Prop) (M T : Finset (Finset ℕ))
    (hM : (M : Set (Finset ℕ)).PairwiseDisjoint id) :
    localCount (groundLayer B G 2 true) (touches M) T 3 = 0 := by
  classical
  suffices no : ((groundLayer B G 2 true).filter (fun e => (touches M e).card=3))=∅ by
    simp [localCount,no]
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hh,hw⟩ := mem_filter.mp he
  have hc := (mem_powersetCard.mp (mem_filter.mp hh).1).2
  have hle := touches_le_card M e hM
  omega

lemma ground_complement (B : Finset ℕ) (G : Finset ℕ → Prop) (k : ℕ) :
    (groundLayer B G k false).card+(groundLayer B G k true).card=B.card.choose k := by
  classical
  have h := (B.powersetCard k).card_filter_add_card_filter_not (fun e => G e)
  simpa [groundLayer,add_comm] using h

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

theorem trace_card_bound {B : Finset ℕ} {G : Finset ℕ → Prop} {s d : ℕ} {M : Finset (Finset ℕ)}
    (H : Blocks B G s d M) (ho : Optimal B G s d M) (hs : 3 ≤ s) (t : ℕ)
    (hbelow : ∀ x<d,x∈B) (hsize : ∀ e, G e → e⊆B ∧ 0<e.card ∧ e.card≤3)
    (hshift : LeftClosed G)
    (extend : ∀ e, G e → e.card < 3 → ∀ x ∈ B, x ∉ e → G (insert x e))
    (hno : ∀ a : Fin (s+1) → Finset ℕ, (∀ i, G (a i)) → ¬Pairwise (fun i j => Disjoint (a i) (a j))) :
    (groundLayer B G 3 true).card+t*(groundLayer B G 2 true).card ≤
      max ((3*s+2).choose 3) ((3*s+2+t).choose 3-(2*s+2+t).choose 3) := by
  classical
  let A := augment G d
  let U := sites M d
  have hU : U=B := H.cover
  have hcU : U.card=3*s+2 := (sites_card d H.pos.ne' H.avoid H.sized H.matching).trans (by rw [H.count])
  have hcB : B.card=3*s+2 := hU ▸ hcU
  have H' : Blocks B A s d M := {H with belongs := fun e he => Or.inl (H.belongs e he)}
  have O' : Optimal B A s d M := optimal_aug ho
  have noA := no_aug_matching hcB (hU ▸ mem_insert_self ..) hbelow
    (fun e he => ⟨(hsize e he).1,(hsize e he).2.2⟩) extend ho hno
  have hnA (e) (he : A e) : e.Nonempty := by
    apply card_pos.mp
    rcases he with h|⟨h,_,_⟩
    · exact (hsize e h).2.1
    · omega
  let miss := groundLayer U A 3 false
  let pairs := groundLayer U A 2 true
  have widthsM (e) (he : e∈miss) : (touches M e).card ∈ Icc 1 3 := by
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    exact mem_Icc.mpr ⟨triple_touches H (hU ▸ hsub) hc,(touches_le_card M e H.matching).trans_eq hc⟩
  have widthsP (e) (he : e∈pairs) : (touches M e).card ∈ Icc 1 3 := by
    obtain ⟨hpot,hg⟩ := mem_filter.mp he
    have hc := (mem_powersetCard.mp hpot).2
    exact mem_Icc.mpr ⟨present_touches H' noA (of_decide_eq_true hg),
      (touches_le_card M e H.matching).trans (by omega)⟩
  have hlocal (T) (hT : T∈M.powersetCard 3) :
      0 ≤ blockWeight miss (touches M) T s - t*blockWeight pairs (touches M) T s + max 0 (starSurplus s t) := by
    obtain ⟨ht,htc⟩ := mem_powersetCard.mp hT
    obtain ⟨q⟩ := local_copy_exists H' ht htc
    have subB : sites T d ⊆ B := by
      rw [← H.cover]
      apply insert_subset_insert 0 (insert_subset_insert d ?_)
      intro x hx
      obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨_,ht hb,hx⟩
    have lcond : LocalConditions q.D (restriction A q.f) q.f := by
      refine ⟨restriction_shifted (augment_shifted hshift) _,?_,fun _ hb => q.base_info hb,
        auxiliary_triples q hshift,four_local H' ht htc q hnA noA,minimum_local H' O' ht htc q⟩
      intro e he hc x hx hn
      have hxB := subB (q.fsupport ▸ mem_map.mpr ⟨x,mem_range.mpr hx,rfl⟩)
      refine ⟨insert_subset (mem_range.mpr hx) he.1,?_⟩
      rw [map_insert]
      exact augment_extend extend _ he.2 (by simpa [hc]) _ hxB (by simpa using hn)
    have score := local_weight_inequality q.f.strictMono q.partition.pos (mem_range.mp q.partition.spare_mem)
      q.represents.row lcond (s := (s:ℤ)) (t := (t:ℤ)) (by exact_mod_cast hs) (by positivity)
    have counts := section_count ht H.matching H.avoid q.f q.fsupport _ q.represents.distinct q.blocks_back A
    simp only [counts] at score
    have noP : localCount pairs (touches M) T 3=0 := no_third_pair_layer U A M T H.matching
    simpa only [blockWeight,noP,Nat.cast_zero,mul_zero,add_zero,localDiff,miss,pairs,U] using score
  have hdef := aggregate_local miss pairs (touches M) M s t hs H.count
    (fun _ _ => filter_subset ..) (fun _ _ => filter_subset ..) widthsM widthsP hlocal
  have hparts := ground_complement U A 3
  rw [hcU] at hparts
  have hbound := bound_of_deficit (P := pairs.card) hparts hdef
  have sub (k) : groundLayer B G k true ⊆ groundLayer U A k true := by
    intro e he
    obtain ⟨hh,hg⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hU ▸ hh,decide_eq_true (show A e from Or.inl (of_decide_eq_true hg))⟩
  exact (Nat.add_le_add (card_le_card (sub 3)) (Nat.mul_le_mul_left t (card_le_card (sub 2)))).trans hbound

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

theorem avoiding_core {B : Finset ℕ} {G : Finset ℕ → Prop} {s : ℕ}
    (hB : B.card=3*s+2) (h0 : 0∈B)
    (extend : ∀ e, G e → e.card<3 → ∀ x∈B, x∉e → G (insert x e))
    (a : Fin s → Finset ℕ) (ha : ∀ i, G (a i) ∧ a i ⊆ B ∧ (a i).card≤3 ∧ 0∉a i)
    (hd : Pairwise (fun i j => Disjoint (a i) (a j))) :
    ∃ d M, Blocks B G s d M ∧ Optimal B G s d M := by
  apply optimal_exists
  have hu : (univ.biUnion a).card ≤ 3*s := by
    apply card_biUnion_le.trans
    calc
      (∑ i, (a i).card) ≤ ∑ _ : Fin s, 3 := sum_le_sum (fun i _ => (ha i).2.2.1)
      _ = 3*s := by simp [Nat.mul_comm]
  have hlt : (insert 0 (univ.biUnion a)).card < B.card := by
    have h := card_insert_le 0 (univ.biUnion a)
    omega
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hns : z≠0 ∧ z ∉ univ.biUnion a := by simpa only [mem_insert,not_or] using hzn
  have hz0 := Nat.pos_of_ne_zero hns.1
  obtain ⟨M,hM⟩ := blocks_of_avoiding hB hz0 h0 hz extend a (fun i => ⟨(ha i).1,(ha i).2.1,
    (ha i).2.2.1,(ha i).2.2.2,fun h => hns.2 (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)⟩) hd
  exact ⟨z,M,hM⟩

lemma no_singleton_of_avoid {G : Finset ℕ → Prop} {s : ℕ} (hs : LeftClosed G)
    (hn : ∀ a : Fin (s+1) → Finset ℕ, (∀ i, G (a i)) → ¬Pairwise (fun i j => Disjoint (a i) (a j)))
    (a : Fin s → Finset ℕ) (ha : ∀ i, G (a i) ∧ 0∉a i)
    (hd : Pairwise (fun i j => Disjoint (a i) (a j))) {e} (he : G e) : e.card ≠ 1 := by
  intro hh
  obtain ⟨x,rfl⟩ := card_eq_one.mp hh
  have hz : G {0} := by
    by_cases hx : x=0
    · simpa [hx] using he
    · simpa using hs he (Nat.pos_of_ne_zero hx) (mem_singleton_self x) (by simp [Ne.symm hx])
  apply hn (Fin.cons {0} a) (Fin.cases hz (fun i => (ha i).1))
  intro i j hne
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hne rfl).elim
  · simpa using (ha _).2
  · simpa using (ha _).2
  · exact hd (fun h => hne (congrArg Fin.succ h))

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

def labelled {n : ℕ} (T : Finset (Finset (Fin n))) (e : Finset ℕ) : Prop :=
  ∃ v∈T, v.map Fin.valEmbedding=e

lemma label_mem {n : ℕ} {T : Finset (Finset (Fin n))} {v : Finset (Fin n)} :
    labelled T (v.map Fin.valEmbedding) ↔ v∈T := by
  constructor
  · rintro ⟨u,hu,h⟩
    exact (Finset.map_injective _ h) ▸ hu
  · exact fun h => ⟨_,h,rfl⟩

lemma label_ground {n : ℕ} {T : Finset (Finset (Fin n))} {w : Fin n}
    (hs : ∀ v∈T, v ⊆ Iio w ∧ 0<v.card ∧ v.card≤3)
    {e : Finset ℕ} (he : labelled T e) : e⊆range w.val ∧ 0<e.card ∧ e.card≤3 := by
  obtain ⟨v,hv,rfl⟩ := he
  refine ⟨?_,by simpa only [card_map] using (hs v hv).2⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact mem_range.mpr (show i<w from mem_Iio.mp ((hs v hv).1 hi))

lemma label_shift {n : ℕ} {T : Finset (Finset (Fin n))} {w : Fin n}
    (ground : ∀ v∈T, v ⊆ Iio w)
    (shift : ∀ v∈T, ∀ i j : Fin n, i∈Iio w → i<j → j∈v → i∉v → insert i (v.erase j) ∈ T) :
    LeftClosed (labelled T) := by
  rintro e ⟨v,hv,rfl⟩ i j hij hj hi
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
  let a : Fin n := ⟨i,hij.trans b.isLt⟩
  have hab : a<b := hij
  have haw : a∈Iio w := mem_Iio.mpr (hab.trans (mem_Iio.mp (ground v hv hb)))
  have ha : a∉v := fun h => hi (mem_map.mpr ⟨a,h,rfl⟩)
  exact ⟨_,shift v hv a b haw hab hb ha,by simp [map_insert,map_erase,a]⟩

lemma label_extend {n : ℕ} {T : Finset (Finset (Fin n))} {w : Fin n}
    (ext : ∀ v∈T, v.card<3 → ∀ a ∈ Iio w, a∉v → insert a v ∈ T) :
    ∀ e, labelled T e → e.card<3 → ∀ x ∈ range w.val, x∉e → labelled T (insert x e) := by
  rintro e ⟨v,hv,rfl⟩ hsize x hx hn
  let a : Fin n := ⟨x,(mem_range.mp hx).trans w.isLt⟩
  have haw : a∈Iio w := mem_Iio.mpr (show a.val<w.val from mem_range.mp hx)
  have ha : a∉v := fun h => hn (mem_map.mpr ⟨a,h,rfl⟩)
  exact ⟨_,ext v hv (by simpa using hsize) _ haw ha,by simp [a]⟩

lemma family_of_indexed {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {r : ℕ}
    (a : Fin r → Finset α) (ha : ∀ i, a i ∈ T) (non : ∀ i, (a i).Nonempty)
    (hd : Pairwise (fun i j => Disjoint (a i) (a j))) : T.franklMatchingOfSize r := by
  classical
  have inj : Function.Injective a := by
    intro i j hij
    by_contra hn
    have h : Disjoint (a i) (a j) := hd hn
    rw [hij,disjoint_self] at h
    exact (non j).ne_empty h
  refine ⟨univ.image a,fun e h => ?_,by simp [card_image_of_injective _ inj],?_⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ha i
  · intro e he g hg hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    exact hd (fun h => hne (congrArg a h))

lemma label_no_matching {n r : ℕ} {T : Finset (Finset (Fin n))}
    (h : ¬T.franklMatchingOfSize r) (hpos : ∀ e∈T,e.Nonempty)
    (a : Fin r → Finset ℕ) (ha : ∀ i, labelled T (a i)) :
    ¬Pairwise (fun i j => Disjoint (a i) (a j)) := by
  classical
  choose b hb he using ha
  intro hd
  apply h (family_of_indexed b hb (fun i => hpos _ (hb i)) ?_)
  intro i j hn
  exact (Finset.disjoint_map Fin.valEmbedding).mp (he i ▸ he j ▸ hd hn)

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

lemma labelled_count {n : ℕ} (T : Finset (Finset (Fin n))) (w : Fin n)
    (ground : ∀ v∈T, v ⊆ Iio w) (k : ℕ) :
    (groundLayer (range w.val) (labelled T) k true).card = (T.filter (fun e => e.card=k)).card := by
  classical
  have him : (T.filter (fun e => e.card=k)).image (Finset.map Fin.valEmbedding) =
      groundLayer (range w.val) (labelled T) k true := by
    ext e
    constructor
    · intro he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      obtain ⟨hv,hk⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by simpa using hk⟩,decide_eq_true (label_mem.mpr hv)⟩
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact mem_range.mpr (show j<w from mem_Iio.mp (ground _ hv hj))
    · intro he
      obtain ⟨hpot,hg⟩ := mem_filter.mp he
      obtain ⟨v,hv,rfl⟩ := of_decide_eq_true hg
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,by simpa using (mem_powersetCard.mp hpot).2⟩,rfl⟩
  rw [← him,card_image_of_injective _ (Finset.map_injective Fin.valEmbedding)]

lemma trace_weight_counts {n : ℕ} (T : Finset (Finset (Fin n))) (w : Fin n)
    (ground : ∀ v∈T, v⊆Iio w ∧ 2≤v.card ∧ v.card≤3) (t : ℕ) :
    (∑ e∈T,t.choose (3-e.card)) = (groundLayer (range w.val) (labelled T) 3 true).card +
      t*(groundLayer (range w.val) (labelled T) 2 true).card := by
  classical
  rw [labelled_count T w (fun e h => (ground e h).1),labelled_count T w (fun e h => (ground e h).1)]
  simp only [card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hh := (ground e he).2
  have hh' : e.card=2 ∨ e.card=3 := by omega
  rcases hh' with h|h <;> simp [h]

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

private def roundEight : Fin 7 → Finset (Finset (Fin 8))
  | 0 => {{7,0},{1,6},{2,5},{3,4}}
  | 1 => {{7,1},{2,0},{3,6},{4,5}}
  | 2 => {{7,2},{3,1},{4,0},{5,6}}
  | 3 => {{7,3},{4,2},{5,1},{6,0}}
  | 4 => {{7,4},{5,3},{6,2},{0,1}}
  | 5 => {{7,5},{6,4},{0,3},{1,2}}
  | 6 => {{7,6},{0,5},{1,4},{2,3}}

private theorem rounds_cover : univ.biUnion roundEight = (univ : Finset (Fin 8)).powersetCard 2 := by decide +kernel
private theorem rounds_matching : ∀ i : Fin 7, ∀ e ∈ roundEight i, ∀ g ∈ roundEight i, e ≠ g → Disjoint e g := by decide +kernel

/-- Seven one-factors of the eight-vertex complete graph cover the trace pairs. -/
theorem pair_count_eight {α : Type*} [LinearOrder α] (B : Finset α) (hB : B.card = 8)
    (P : Finset (Finset α)) (hP : P ⊆ B.powersetCard 2)
    (hm : ∀ M ⊆ P, (M : Set (Finset α)).PairwiseDisjoint id → M.card ≤ 2) : P.card ≤ 14 := by
  classical
  let f := (B.orderEmbOfFin hB).toEmbedding
  let R := fun i => (roundEight i).image (Finset.map f)
  have hcover : P ⊆ univ.biUnion R := by
    intro e he
    have hb := hP he
    rw [← B.map_orderEmbOfFin_univ hB, Finset.powersetCard_map] at hb
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
    rw [← rounds_cover] at ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hi⟩
  have hrows (i : Fin 7) : (P ∩ R i).card ≤ 2 := by
    apply hm _ inter_subset_left
    intro e he g hg hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_inter.mp he).2
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_inter.mp hg).2
    apply (Finset.disjoint_map f).mpr
    exact rounds_matching i _ hu _ hv (fun h => hne (congrArg (Finset.map f) h))
  have hPC : P ⊆ univ.biUnion (fun i => P ∩ R i) := by
    intro e he
    obtain ⟨i,hi,hR⟩ := mem_biUnion.mp (hcover he)
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨he,hR⟩⟩
  calc
    P.card ≤ _ := (card_le_card hPC).trans card_biUnion_le
    _ ≤ ∑ _ : Fin 7, 2 := sum_le_sum fun i _ => hrows i
    _ = 14 := by simp

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

private lemma difference_two (t : ℕ) :
    (t+8).choose 3 - (t+6).choose 3 = (t+6)^2 := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (t+8) 3
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (t+6) 3
  simp [Nat.descFactorial,Nat.factorial] at h1 h2
  have hle := Nat.choose_le_choose 3 (show t+6≤t+8 by omega)
  zify [hle] at *
  nlinarith

theorem two_blocks (B : Finset ℕ) (G : Finset ℕ → Prop) (hB : B.card=8) (t : ℕ) (ht : 6≤t)
    (hno : ∀ a : Fin 3 → Finset ℕ, (∀ i, G (a i)) → ¬Pairwise (fun i j => Disjoint (a i) (a j))) :
    (groundLayer B G 3 true).card+t*(groundLayer B G 2 true).card ≤
      max ((3*2+2).choose 3) ((3*2+2+t).choose 3-(2*2+2+t).choose 3) := by
  classical
  have h3 : (groundLayer B G 3 true).card ≤ 56 := by
    calc
      _ ≤ (B.powersetCard 3).card := card_le_card (filter_subset ..)
      _ = 56 := by rw [card_powersetCard,hB]; decide
  have h2 := pair_count_eight B hB (groundLayer B G 2 true) (filter_subset ..) (by
    intro M hm hdis
    by_contra! hc
    obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show 3≤M.card by omega)
    obtain ⟨a,ham,hda⟩ := indexed_of_matching ha
      (fun _ hi _ hj hn => hdis (hA hi) (hA hj) hn)
    exact hno a (fun i => of_decide_eq_true (mem_filter.mp (hm (hA (ham i)))).2) hda)
  apply le_trans _ (le_max_right _ _)
  rw [show 3*2+2+t=t+8 by omega,show 2*2+2+t=t+6 by omega,difference_two]
  have hmul := Nat.mul_le_mul_left t h2
  nlinarith [Nat.mul_le_mul_right t ht]

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

theorem shifted_avoiding_bound {n s : ℕ} (hs : 2 ≤ s) (hn : 3*s+3 ≤ n) (hgap : 12 ≤ n-s)
    (F : Finset (Finset (Fin n))) (size : (F : Set (Finset (Fin n))).Sized 3)
    (hmatch : ¬F.franklMatchingOfSize (s+1))
    (shift : ∀ i j : Fin n, i<j → ∀ e∈F, j∈e → i∉e → insert i (e.erase j)∈F)
    (u : Fin n) (hu : u.val=0)
    (avoid : (F.filter fun e => u∉e).franklMatchingOfSize s) :
    F.card ≤ max ((3*s+2).choose 3) (n.choose 3-(n-s).choose 3) := by
  classical
  let w : Fin n := ⟨3*s+2,by omega⟩
  have hw : w.val=3*(s+1)-1 := by dsimp [w]; omega
  let T := F.image (· ∩ Iio w)
  let B := range w.val
  let G := labelled T
  let t := n-w.val
  have hBw : B.card=3*s+2 := card_range _
  have h0 : 0 ∈ B := mem_range.mpr (by dsimp [w]; omega)
  have facts (v) (hv : v∈T) : v⊆Iio w ∧ 0<v.card ∧ v.card≤3 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact ⟨inter_subset_right,(Compression.trace_nonempty shift size (by decide) hmatch w hw he).card_pos,
      (card_le_card inter_subset_left).trans_eq (size he)⟩
  have gnd (e) (he : G e) := label_ground facts he
  have ls : LeftClosed G := label_shift (fun e he => (facts e he).1)
    (fun _ h _ _ hi hij hj hn => Compression.trace_shift shift w h hi hij hj hn)
  have lexp := label_extend (w := w) (T := T)
    (fun _ h hsmall _ hi hn => Compression.trace_extend shift size w h hsmall hi hn)
  have no := label_no_matching (Compression.no_matching_traces shift size (by decide) hmatch w hw)
    (fun e he => card_pos.mp (facts e he).2.1)
  obtain ⟨a,ha,had⟩ := Compression.indexed_matching avoid
  let b := fun i => ((a i) ∩ Iio w).map Fin.valEmbedding
  have hb (i) : G (b i) ∧ b i ⊆ B ∧ (b i).card≤3 ∧ 0∉b i := by
    have hF := mem_filter.mp (ha i)
    have hG : G (b i) := label_mem.mpr (mem_image.mpr ⟨_,hF.1,rfl⟩)
    refine ⟨hG,(gnd _ hG).1,(gnd _ hG).2.2,?_⟩
    intro hx
    obtain ⟨j,hj,hj0⟩ := mem_map.mp hx
    have hju : j=u := Fin.ext ((show j.val=0 from hj0).trans hu.symm)
    exact hF.2 (hju ▸ (mem_inter.mp hj).1)
  have hdis : Pairwise (fun i j => Disjoint (b i) (b j)) := by
    intro i j hn
    exact (Finset.disjoint_map _).mpr ((had hn).mono inter_subset_left inter_subset_left)
  have nons (e) (he : e∈T) : 2≤e.card := by
    have hk := no_singleton_of_avoid ls no b (fun i => ⟨(hb i).1,(hb i).2.2.2⟩) hdis (label_mem.mpr he)
    rw [card_map] at hk
    have hpos := (facts e he).2.1
    omega
  have hcnt := trace_weight_counts T w (fun e he => ⟨(facts e he).1,nons e he,(facts e he).2.2⟩) t
  have hwt := Compression.trace_weight F size (Iio w)
  rw [Fin.card_Iio] at hwt
  have hsum : F.card ≤ (groundLayer B G 3 true).card+t*(groundLayer B G 2 true).card := hwt.trans_eq hcnt
  apply hsum.trans
  have hnt : 3*s+2+t=n := by dsimp [t,w]; omega
  have hst : 2*s+2+t=n-s := by omega
  rw [← hnt,show 3*s+2+t-s=2*s+2+t by omega]
  by_cases htwo : s=2
  · subst s
    exact two_blocks B G hBw t (by dsimp [t,w]; omega) no
  · obtain ⟨d,M,hM,hopt⟩ := avoiding_core hBw h0 lexp b hb hdis
    exact trace_card_bound hM hopt (by omega) t (fun x hx => mem_range.mpr
      (hx.trans (mem_range.mp hM.spare_mem))) (fun e he => gnd e he) ls lexp no

end FranklCliqueRange
end


section
namespace FranklCliqueRange

private lemma choose_three (a : ℕ) :
    6 * ((a+2).choose 3 : ℤ) = (a:ℤ)*(a+1)*(a+2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (a+2) 3
  have e : (a+2).descFactorial 3 = a*(a+1)*(a+2) := by
    simp [Nat.descFactorial]
    <;> ring
  rw [e] at h
  norm_num [Nat.factorial] at h
  exact_mod_cast h.symm

/-- In the dense branch the number of outside vertices is at most half
the matching number. In particular the host's lower order forces s ≥ 4. -/
lemma dense_parameters {n s : ℕ} (hs : 2 ≤ s) (hn : 3*s+4 ≤ n)
    (h : n.choose 3 - (n-s).choose 3 ≤ (3*s+2).choose 3) :
    2 * (n-(3*s+2)) ≤ s ∧ 4 ≤ s := by
  let t := n-(3*s+2)
  have ht : 2 ≤ t := by dsimp [t]; omega
  have narrow : 2*t ≤ s := by
    by_contra bad
    let u : ℤ := 2*(t:ℤ) - s - 1
    have hu : 0 ≤ u := by dsimp [u]; omega
    have hp : 0 < (s:ℤ)*(((s:ℤ)-1)*(s+1)+u*(36*s+18+3*u)) := by
      have h1 : 0 < (s:ℤ)-1 := by omega
      positivity
    have ha := choose_three (3*s+t)
    have hb := choose_three (2*s+t)
    have hc := choose_three (3*s)
    rw [show 3*s+t+2 = n by dsimp [t]; omega] at ha
    rw [show 2*s+t+2 = n-s by dsimp [t]; omega] at hb
    have hnz : (n.choose 3 : ℤ) ≤ ((n-s).choose 3 : ℤ) + ((3*s+2).choose 3 : ℤ) := by omega
    push_cast at ha hb hc
    have eq : 24*((n.choose 3 : ℤ) - ((n-s).choose 3 : ℤ) - ((3*s+2).choose 3 : ℤ)) =
        (s:ℤ)*(((s:ℤ)-1)*(s+1)+u*(36*s+18+3*u)) := by
      dsimp [u]
      linear_combination 4*ha - 4*hb - 4*hc
    omega
  exact ⟨narrow, by omega⟩

end FranklCliqueRange
end


section
open Finset

namespace FranklCliqueRange

private theorem one_matching {n : ℕ} (hn : 6≤ n) (F : Finset (Finset (Fin n)))
    (size : (F : Set (Finset (Fin n))).Sized 3) (hno : ¬F.franklMatchingOfSize 2) :
    F.card ≤ max ((3*1+2).choose 3) (n.choose 3-(n-1).choose 3) := by
  have inter : (F : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb hd
    have hab : a≠b := by
      intro h
      subst b
      have hz := disjoint_self.mp hd
      have hh := size ha
      simp [hz] at hh
    apply hno
    refine ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),by simp [hab],?_⟩
    intro e he g hg hne
    simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at he hg
    rcases he with rfl|rfl <;> rcases hg with rfl|rfl <;> first | exact hd | exact hd.symm | exact (hne rfl).elim
  have ekr := Finset.erdos_ko_rado inter size (by omega)
  apply le_trans ekr (le_max_of_le_right ?_)
  obtain ⟨u,rfl⟩ : ∃ u,n=u+1 := ⟨n-1,by omega⟩
  simp [Nat.choose_succ_succ]

private lemma delete_relabel {n s : ℕ} (u : Fin n) (F : Finset (Finset (Fin n)))
    (hs : (F : Set (Finset (Fin n))).Sized 3) (hn : ¬(F.filter fun e => u∉e).franklMatchingOfSize (s+1))
    (ih : ∀ L : Finset (Finset (Fin (n-1))), (L : Set (Finset (Fin (n-1)))).Sized 3 →
      ¬L.franklMatchingOfSize (s+1) → L.card ≤ max ((3*s+2).choose 3) ((n-1).choose 3-((n-1)-s).choose 3)) :
    (F.filter fun e => u∉e).card ≤ max ((3*s+2).choose 3) ((n-1).choose 3-((n-1)-s).choose 3) := by
  classical
  let B := univ.erase u
  let f := (B.orderEmbOfFin (by simp [B] : B.card=n-1)).toEmbedding
  have hmap : univ.map f = B := B.map_orderEmbOfFin_univ _
  have hC : (F.filter fun e => u∉e) ⊆ B.powersetCard 3 := by
    intro e he
    obtain ⟨he,hu⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨fun h => hu (h ▸ hx),mem_univ _⟩,hs he⟩
  rw [← hmap,powersetCard_map] at hC
  obtain ⟨L,hL,hmapL⟩ := subset_map_iff.mp hC
  have hln : ¬L.franklMatchingOfSize (s+1) := by
    rintro ⟨A,hA,hcard,hdis⟩
    apply hn
    rw [hmapL]
    refine ⟨A.map (mapEmbedding f).toEmbedding,map_subset_map.mpr hA,(card_map _).trans hcard,?_⟩
    intro a ha b hb hn'
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    exact (disjoint_map f).mpr (hdis hx hy (fun h => hn' (h ▸ rfl)))
  rw [hmapL,card_map]
  exact ih L (fun e he => (mem_powersetCard.mp (hL he)).2) hln

/-- The matching bound for triples in the range used by the reduction.
The difference n−s is preserved when one vertex and one matching edge are deleted. -/
theorem uniform_bound (s : ℕ) : ∀ n, 1≤ s → 3*s+3≤ n → 12≤ n-s →
    ∀ F : Finset (Finset (Fin n)), (F : Set (Finset (Fin n))).Sized 3 → ¬F.franklMatchingOfSize (s+1) →
    F.card ≤ max ((3*s+2).choose 3) (n.choose 3-(n-s).choose 3) := by
  classical
  induction s with
  | zero => intro n hs; omega
  | succ s ih =>
    intro n _ hn hgap F size hno
    by_cases hz : s=0
    · subst s
      exact one_matching (by omega) F size hno
    obtain ⟨G,hcard,hsize,hnom,hshift⟩ := Compression.shifted_model F size hno
    rw [← hcard]
    let u : Fin n := ⟨0,by omega⟩
    by_cases ha : (G.filter fun e => u∉e).franklMatchingOfSize (s+1)
    · exact shifted_avoiding_bound (by omega) hn hgap G hsize hnom hshift u rfl ha
    have hdel := delete_relabel u G hsize ha (ih (n-1) (by omega) (by omega) (by omega))
    have hcone := Compression.choose_cone_arithmetic 3 n (s+2) (by decide) (by omega) (by omega)
    rw [show 3*(s+2-1)-1=3*s+2 by omega,show 3*(s+2)-1=3*(s+1)+2 by omega,
      show n-(s+2)+1=n-(s+1) by omega] at hcone
    have hlink := Compression.link_bound G hsize u
    have hsum := G.card_filter_add_card_filter_not (fun e => u∈e)
    rw [show n-1-s=n-(s+1) by omega] at hdel
    exact (hsum ▸ Nat.add_le_add hlink hdel).trans (by simpa only [Nat.add_comm] using hcone)

open OMA.S_arxiv_2503_08406 in
theorem original_clique_bound : OMA.R_arxiv_2503_08406_R1_H2_R1.H1 := by
  intro n s F hs hn hbranch hsize hm
  have h4 := (dense_parameters hs hn hbranch).2
  have hno : ¬F.franklMatchingOfSize (s+1) := by
    rintro ⟨A,hA,hcard,hdis⟩
    have hh := hm.2 (show A.card ∈ {m : ℕ | ∃ N, IsMatching F N ∧ N.card=m} from
      ⟨A,⟨hA,fun _ ha _ hb h => hdis ha hb h⟩,rfl⟩)
    omega
  simpa only [max_eq_left hbranch] using uniform_bound s n (by omega) (by omega) (by omega) F hsize hno

end FranklCliqueRange

theorem OMA.solution : OMA.R_arxiv_2503_08406_R1_H2_R1.H1 := FranklCliqueRange.original_clique_bound
end
