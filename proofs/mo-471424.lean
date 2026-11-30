import OMAStatements.S_mo_471424

/-!
# Counting edge colorings with few edges

Count colorings by prescribing the entire color class of a distinguished edge.
It can be a singleton, or can be paired with any edge disjoint from it.
The degree estimates below supply enough such choices.

Source: https://mathoverflow.net/questions/471424
-/
namespace FewEdges

open Finset
variable {V : Type*} [DecidableEq V]

private abbrev Edges (V : Type*) := Finset (Finset V)

private def Col (E : Edges V) (k : ℕ) :=
  {c : E → Fin k // ∀ a b, a ≠ b → c a = c b → Disjoint a.val b.val}

private noncomputable instance (E : Edges V) (k : ℕ) : Fintype (Col E k) := by
  classical
  unfold Col
  infer_instance

private noncomputable def count (E : Edges V) (k : ℕ) := Fintype.card (Col E k)

private def extend {E B : Edges V} {k : ℕ}
    (hd : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a b)
    (j : Fin (k+1)) (c : Col (E \ B) k) : Col E (k+1) := by
  classical
  let f (a : E) : Fin (k+1) :=
    if h : a.val ∈ B then j else j.succAbove (c.val ⟨a.val, mem_sdiff.mpr ⟨a.property,h⟩⟩)
  refine ⟨f, fun a b hab hc => ?_⟩
  by_cases ha : a.val ∈ B <;> by_cases hb : b.val ∈ B
  · exact hd _ ha _ hb (fun h => hab (Subtype.ext h))
  · simp [f,ha,hb, Fin.ne_succAbove] at hc
  · simp [f,ha,hb, Fin.succAbove_ne] at hc
  · simp only [f, dif_neg ha, dif_neg hb, Fin.succAbove_right_inj] at hc
    exact c.property _ _ (fun h => hab (Subtype.ext (congrArg (fun z : (E \ B : Edges V) => z.val) h))) hc

private theorem extend_in {E B : Edges V} {k} {hd} {j : Fin (k+1)} {c : Col (E \ B) k}
    (a : E) (ha : a.val ∈ B) : (extend hd j c).val a = j := by
  simp [extend, ha]

private theorem extend_color_iff {E B : Edges V} {k} {hd} {j : Fin (k+1)} {c : Col (E \ B) k}
    (a : E) : (extend hd j c).val a = j ↔ a.val ∈ B := by
  by_cases ha : a.val ∈ B <;> simp [extend, ha, Fin.succAbove_ne]

private theorem extend_injective {E B : Edges V} {k} {hd} (j : Fin (k+1)) :
    Function.Injective (extend (E := E) (B := B) hd j) := by
  intro c d h
  apply Subtype.ext
  funext a
  obtain ⟨ha,hb⟩ := mem_sdiff.mp a.property
  have he := congrArg (fun z : Col E (k+1) => z.val ⟨a.val,ha⟩) h
  simpa [extend, hb] using he

private theorem count_classes (E : Edges V) (e : Finset V) (he : e ∈ E)
    (A : Finset (Edges V)) (k : ℕ)
    (hA : ∀ B ∈ A, B ⊆ E ∧ e ∈ B ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a b) :
    (k+1) * (∑ B ∈ A, count (E \ B) k) ≤ count E (k+1) := by
  classical
  let domain := (j : Fin (k+1)) × ((B : A) × Col (E \ B.val) k)
  let f (z : domain) : Col E (k+1) := extend (hA _ z.2.1.property).2.2 z.1 z.2.2
  have hf : Function.Injective f := by
    rintro ⟨i, ⟨⟨B,hB⟩,c⟩⟩ ⟨j, ⟨⟨D,hD⟩,d⟩⟩ h
    change extend _ i c = extend _ j d at h
    have heq := congrArg (fun z : Col E (k+1) => z.val ⟨e,he⟩) h
    rw [extend_in _ (hA _ hB).2.1, extend_in _ (hA _ hD).2.1] at heq
    subst j
    have hBD : B = D := by
      ext a
      by_cases ha : a ∈ E
      · have hx := congrArg (fun z : Col E (k+1) => z.val ⟨a,ha⟩) h
        exact (extend_color_iff (c := c) (hd := (hA _ hB).2.2) (j := i) ⟨a,ha⟩).symm.trans
          ((by rw [hx] : (extend _ i c).val ⟨a,ha⟩ = i ↔ (extend _ i d).val ⟨a,ha⟩ = i).trans
            (extend_color_iff _))
      · exact iff_of_false (fun h => ha ((hA _ hB).1 h)) (fun h => ha ((hA _ hD).1 h))
    subst D
    have := extend_injective (hd := (hA _ hB).2.2) i h
    subst d
    rfl
  have h := Fintype.card_le_of_injective _ hf
  rw [← Finset.sum_attach A (fun B => count (E \ B) k)]
  simpa [domain, Fintype.card_sigma, count] using h

private abbrev star (E : Edges V) (v : V) := E.filter (v ∈ ·)
private abbrev deg (E : Edges V) (v : V) := (star E v).card
private abbrev verts (E : Edges V) := E.biUnion id
private abbrev Two (E : Edges V) := ∀ e ∈ E, e.card = 2

private lemma other {e : Finset V} {v : V} (hc : e.card = 2) (hv : v ∈ e) :
    ∃ w, v ≠ w ∧ e = {v,w} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,Finset.pair_comm _ _⟩

private lemma eq_pair {e : Finset V} {v w : V} (hc : e.card = 2) (hv : v ∈ e)
    (hw : w ∈ e) (hne : v ≠ w) : e = {v,w} := by
  obtain ⟨z, -, rfl⟩ := other hc hv
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with h | rfl
  · exact (hne h.symm).elim
  · rfl

private lemma star_overlap (E : Edges V) (ht : Two E) {v w : V} (hne : v ≠ w) :
    star E v ∩ star E w ⊆ {{v,w}} := by
  intro e h
  obtain ⟨h₁,h₂⟩ := mem_inter.mp h
  exact mem_singleton.mpr (eq_pair (ht _ (mem_filter.mp h₁).1)
    (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 hne)

private lemma deg_add_le (E : Edges V) (ht : Two E) {v w : V} (hne : v ≠ w) :
    deg E v + deg E w ≤ E.card + 1 := by
  have hi := card_le_card (star_overlap E ht hne)
  have hu : star E v ∪ star E w ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
  have h := card_union_add_card_inter (star E v) (star E w)
  simp only [card_singleton] at hi
  have := card_le_card hu
  unfold deg
  omega

private lemma vert_mem {E : Edges V} {e : Finset V} (he : e ∈ E) {v : V} (hv : v ∈ e) :
    v ∈ verts E := mem_biUnion.mpr ⟨e,he,hv⟩

private lemma sum_deg (E : Edges V) (ht : Two E) : ∑ v ∈ verts E, deg E v = 2 * E.card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h (e : Finset V) (he : e ∈ E) :
      (∑ v ∈ verts E, if v ∈ e then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    have hfilter : (verts E).filter (· ∈ e) = e := by
      ext v
      simp only [mem_filter, and_iff_right_iff_imp]
      exact vert_mem he
    rw [hfilter, ht e he]
  rw [sum_congr rfl h]
  simp [Nat.mul_comm]

private abbrev neigh (E : Edges V) (v : V) := (verts E).filter (fun w => w ≠ v ∧ {v,w} ∈ E)

private lemma card_neigh (E : Edges V) (ht : Two E) (v : V) : (neigh E v).card = deg E v := by
  classical
  let f (w : V) : Finset V := {v,w}
  have him : (neigh E v).image f = star E v := by
    ext e
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hw).2.2, by simp [f]⟩
    · intro h
      obtain ⟨he,hv⟩ := mem_filter.mp h
      obtain ⟨w,hvw,rfl⟩ := other (ht _ he) hv
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨vert_mem he (by simp),hvw.symm,he⟩,rfl⟩
  unfold deg
  rw [← him]
  apply (card_image_of_injOn _).symm
  intro w hw z hz h
  have hwv := (mem_filter.mp (show w ∈ neigh E v from hw)).2.1
  have h' : w ∈ f z := h ▸ (show w ∈ f w by simp [f])
  simpa [f, hwv] using h'

private lemma deg_lt_vertices (E : Edges V) (ht : Two E) {v : V} (hv : v ∈ verts E) :
    deg E v < (verts E).card := by
  rw [← card_neigh E ht]
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have : v ∈ neigh E v := h.symm ▸ hv
  exact (mem_filter.mp this).2.1 rfl

private lemma many_partners (E : Edges V) (ht : Two E) {u v : V} (huv : u ≠ v)
    (he : {u,v} ∈ E) :
    E.card + 1 = (E.filter (Disjoint {u,v})).card + (deg E u + deg E v) := by
  classical
  have hi : star E u ∩ star E v = {{u,v}} := by
    apply Subset.antisymm (star_overlap E ht huv)
    simp [he]
  have hj : E.filter (Disjoint {u,v}) = E \ (star E u ∪ star E v) := by
    ext a
    simp [Finset.disjoint_left]
    tauto
  have hu : star E u ∪ star E v ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [hj, card_sdiff_of_subset hu]
  have H := card_union_add_card_inter (star E u) (star E v)
  rw [hi,card_singleton] at H
  have := card_le_card hu
  unfold deg
  omega

/-- Apart from the complete graphs on four and five vertices, some edge has
at least s disjoint partners when all degrees are strictly below k. -/
private lemma light (E : Edges V) (ht : Two E) (k s : ℕ) (hs : 0 < s)
    (hsk : s + 2 ≤ k) (hm : E.card = k+s) (hmax : ∀ v, deg E v < k) :
    (∃ e ∈ E, s ≤ (E.filter (Disjoint e)).card) ∨
      (k = 4 ∧ s = 2 ∧ (verts E).card = 4) ∨
      (k = 6 ∧ s = 4 ∧ (verts E).card = 5) := by
  classical
  by_contra! hn
  obtain ⟨hn,h4,h5⟩ := hn
  have hW : (verts E).Nonempty := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by rw [ht _ he]; decide)
    exact ⟨v, vert_mem he hv⟩
  obtain ⟨u,hu,hmin⟩ := (verts E).exists_min_image (deg E) hW
  let d := deg E u
  let W := verts E
  let N := neigh E u
  have hN : N.card = d := card_neigh E ht u
  have hds : 0 < d := by
    obtain ⟨e,he,hu'⟩ := mem_biUnion.mp hu
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he,hu'⟩⟩
  have hNW : N ⊆ W := filter_subset _ _
  obtain ⟨v,hv,hsmall⟩ := N.exists_min_image (deg E) (card_pos.mp (by omega))
  let b := deg E v
  have huv : u ≠ v := (mem_filter.mp hv).2.1.symm
  have he : {u,v} ∈ E := (mem_filter.mp hv).2.2
  have hadd := many_partners E ht huv he
  have hbad := hn _ he
  have hk : k+2 ≤ d+b := by dsimp [d,b]; omega
  have hbW : b < W.card := deg_lt_vertices E ht (hNW hv)
  have hdW : d < W.card := deg_lt_vertices E ht hu
  have hd3 : 3 ≤ d := by have hb : b < k := hmax v; omega
  have hsum (S : Finset V) (z : ℕ) (hz : ∀ x ∈ S, z ≤ deg E x) :
      S.card * z ≤ ∑ x ∈ S, deg E x := by
    simpa using (sum_le_sum hz)
  have htot : ∑ x ∈ W, deg E x = 2*(k+s) := by rw [sum_deg E ht,hm]
  have hdegall := hsum W d hmin
  have hdegn := hsum N b hsmall
  have hdego := hsum (W \ N) d (fun x hx => hmin x (mem_sdiff.mp hx).1)
  have hsplit := Finset.sum_sdiff hNW (f := deg E)
  have hcounts := Finset.card_sdiff_add_card_eq_card hNW
  have htotal : N.card*b + (W \ N).card*d ≤ 2*(k+s) := by omega
  have hdecomp : W.card*d = N.card*d + (W \ N).card*d := by
    rw [← Nat.add_mul, Nat.add_comm, hcounts]
  have H : W.card*d + d*b ≤ 2*(k+s) + d*d := by
    rw [hN] at htotal hdecomp; omega
  have h1 := Nat.mul_le_mul_right d (show k+3 ≤ d+W.card by omega)
  have h2 := Nat.mul_le_mul_right d hk
  have Hk : 2*k ≤ 3*d := by
    by_contra! h
    have hprod := Nat.mul_le_mul (show 3*d+1 ≤ 2*k by omega) (show d-2 ≤ d-2 by rfl)
    have hsub : d-2+2 = d := by omega
    nlinarith [Nat.mul_sub_left_distrib (2*k) d 2, Nat.mul_sub_left_distrib (3*d+1) d 2,
      Nat.sub_add_cancel (show 2 ≤ d by omega),
      congrArg (fun t : ℕ => (2*k)*t) hsub, congrArg (fun t : ℕ => (3*d+1)*t) hsub]
  have h3 := Nat.mul_le_mul_right d (show d+1 ≤ W.card by omega)
  have hd4 : d ≤ 4 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left d (show 5 ≤ d by omega)]
  have hfinal : (k = 4 ∧ s = 2 ∧ W.card = 4) ∨ (k = 6 ∧ s = 4 ∧ W.card = 5) := by
    rcases (show d = 3 ∨ d = 4 by omega) with hd | hd <;>
      rw [hd] at Hk hdegall hdW <;> omega
  exact hfinal.elim (fun h => h4 h.1 h.2.1 h.2.2) (fun h => h5 h.1 h.2.1 h.2.2)

private lemma base_count (E : Edges V) (k : ℕ) (hm : E.card = k) :
    k.factorial ≤ count E k := by
  classical
  let e : E ≃ Fin k := Fintype.equivOfCardEq (by simpa using hm)
  let f (p : Equiv.Perm (Fin k)) : Col E k :=
    ⟨fun a => p (e a), fun a b hab h => (hab (e.injective (p.injective h))).elim⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Equiv.ext
    intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    exact congrArg (fun z : Col E k => z.val a) h
  simpa [count, Fintype.card_perm] using Fintype.card_le_of_injective f hf

private lemma choices (E F : Edges V) (e : Finset V) (he : e ∈ E) (k : ℕ)
    (hF : ∀ f ∈ F, f ∈ E ∧ e ≠ f ∧ Disjoint e f) :
    (k+1) * (count (E \ {e}) k + ∑ f ∈ F, count (E \ {e,f}) k) ≤ count E (k+1) := by
  classical
  let g (f : Finset V) : Edges V := {e,f}
  have hinj : Set.InjOn g F := by
    intro a ha b hb h
    have := h ▸ (show a ∈ g a by simp [g])
    simpa [g, (hF a ha).2.1.symm] using (show a ∈ g b from this)
  have hnot : {e} ∉ F.image g := by
    intro h
    obtain ⟨f,hf,heq⟩ := mem_image.mp h
    have hmem : f ∈ ({e} : Edges V) := heq ▸ (show f ∈ g f by simp [g])
    exact (hF f hf).2.1 (mem_singleton.mp hmem).symm
  let A := insert {e} (F.image g)
  have hA : ∀ B ∈ A, B ⊆ E ∧ e ∈ B ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a b := by
    intro B hB
    obtain hB | hB := mem_insert.mp hB
    · subst B
      simp [he]
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hB
      obtain ⟨hfE,hne,hd⟩ := hF _ hf
      refine ⟨?_, by simp [g], ?_⟩
      · exact insert_subset he (singleton_subset_iff.mpr hfE)
      · simp [g,hd,hd.symm]
  have h := count_classes E e he A k hA
  rw [show A = insert {e} (F.image g) from rfl, sum_insert hnot, sum_image hinj] at h
  exact h

private lemma star_partners (E : Edges V) (ht : Two E) (v : V) {e : Finset V}
    (he : e ∈ E) (hv : v ∉ e) :
    deg E v ≤ ((star E v).filter (Disjoint e)).card + 2 := by
  classical
  let S := star E v
  let F := S.filter (Disjoint e)
  have hsubset : S \ F ⊆ e.image (fun w => {v,w}) := by
    intro a ha
    obtain ⟨has,haf⟩ := mem_sdiff.mp ha
    have hnd : ¬ Disjoint e a := fun h => haf (mem_filter.mpr ⟨has,h⟩)
    obtain ⟨w,hwe,hwa⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨haE,hva⟩ := mem_filter.mp has
    exact mem_image.mpr ⟨w,hwe,(eq_pair (ht _ haE) hva hwa (fun h => hv (h ▸ hwe))).symm⟩
  have hle := (card_le_card hsubset).trans card_image_le
  have hcard := card_sdiff_add_card_eq_card (show F ⊆ S from filter_subset _ _)
  change S.card ≤ F.card + 2
  rw [ht _ he] at hle
  omega

private lemma deg_mono {E D : Edges V} (h : D ⊆ E) (v : V) : deg D v ≤ deg E v :=
  card_le_card (filter_subset_filter _ h)

private lemma deg_decreases {E D : Edges V} (h : D ⊆ E) {f} (hf : f ∈ E) (hfd : f ∉ D)
    {v : V} (hv : v ∈ f) : deg D v < deg E v := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _ h, fun he => ?_⟩
  have hf' : f ∈ star D v := he.symm ▸ (show f ∈ star E v from mem_filter.mpr ⟨hf,hv⟩)
  exact hfd (mem_filter.mp hf').1

/-- Transfer separately distinguishable colorings of a complete graph, together
with their color permutations, to a complete graph on an arbitrary vertex set. -/
private lemma certificates (E : Edges V) (ht : Two E) {n m k r : ℕ}
    (hw : (verts E).card = n) (hm : E.card = m) (hc : n.choose 2 = m)
    (p : Fin m → Finset (Fin n)) (hp : Function.Injective p) (hp2 : ∀ i, (p i).card = 2)
    (c : Fin r → Fin m → Fin k)
    (hproper : ∀ z i j, i ≠ j → c z i = c z j → Disjoint (p i) (p j))
    (hsurj : ∀ z, Function.Surjective (c z))
    (hsep : ∀ z z', z ≠ z' → ∃ i j, c z i = c z j ∧ c z' i ≠ c z' j) :
    k.factorial * r ≤ count E k := by
  classical
  let W := verts E
  have hsub : E ⊆ W.powersetCard 2 := fun a ha => mem_powersetCard.mpr ⟨fun _ hv => vert_mem ha hv, ht _ ha⟩
  have hall : E = W.powersetCard 2 := eq_of_subset_of_card_le hsub (by
    rw [card_powersetCard, hm]; change (verts E).card.choose 2 ≤ m; rw [hw,hc])
  let v : Fin n ≃ W := Fintype.equivOfCardEq (by simpa [W] using hw.symm)
  let emb : Fin n ↪ V := v.toEmbedding.trans (Function.Embedding.subtype _)
  let f (i : Fin m) : E := ⟨(p i).map emb, by
    rw [hall]
    refine mem_powersetCard.mpr ⟨?_, by simp [hp2]⟩
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
    exact (v j).property⟩
  have hfi : Function.Injective f := fun _ _ h =>
    hp (Finset.map_injective _ (congrArg (fun a : E => a.val) h))
  let g : Fin m ≃ E := Equiv.ofBijective f
    ⟨hfi,(Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,by simpa using hm.symm⟩ |>.2⟩
  let make (t : Equiv.Perm (Fin k) × Fin r) : Col E k := by
    refine ⟨fun a => t.1 (c t.2 (g.symm a)), ?_⟩
    intro a b hab heq
    obtain ⟨i,rfl⟩ := g.surjective a
    obtain ⟨j,rfl⟩ := g.surjective b
    have hcol : c t.2 i = c t.2 j := by simpa using t.1.injective heq
    have hdis := hproper t.2 i j (fun h => hab (congrArg g h)) hcol
    change Disjoint ((p i).map emb) ((p j).map emb)
    rw [Finset.disjoint_left] at hdis ⊢
    intro x hx hy
    obtain ⟨y,hy₁,rfl⟩ := mem_map.mp hx
    obtain ⟨z,hz,hez⟩ := mem_map.mp hy
    exact hdis hy₁ (emb.injective hez ▸ hz)
  have hmake : Function.Injective make := by
    rintro ⟨a,z⟩ ⟨b,z'⟩ h
    have hh (i : Fin m) : a (c z i) = b (c z' i) := by
      simpa [make] using congrArg (fun b : Col E k => b.val (g i)) h
    have hz : z = z' := by
      by_contra hn
      obtain ⟨i,j,hij,hne⟩ := hsep _ _ hn
      exact hne (b.injective ((hh i).symm.trans ((congrArg a hij).trans (hh j))))
    subst z'
    congr 1
    apply Equiv.ext
    intro y
    obtain ⟨i,rfl⟩ := hsurj z y
    exact hh i
  simpa [count, Fintype.card_perm] using Fintype.card_le_of_injective make hmake

private def edges4 : Fin 6 → Finset (Fin 4) :=
  ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]

private def patterns4 : Fin 2 → Fin 6 → Fin 4 :=
  ![![0,1,2,3,1,0],
    ![0,1,2,2,3,0]]

private lemma small4 (E : Edges V) (ht : Two E) (hw : (verts E).card = 4)
    (hm : E.card = 6) : (4 : ℕ).factorial * (4-2).descFactorial 2 ≤ count E 4 := by
  change (4 : ℕ).factorial * 2 ≤ _
  exact certificates E ht hw hm (by decide) edges4
    (by unfold Function.Injective edges4; decide) (by decide) patterns4
    (by decide) (by unfold Function.Surjective; decide) (by decide)

private def edges5 : Fin 10 → Finset (Fin 5) :=
  ![{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}]

private def patterns5 : Fin 24 → Fin 10 → Fin 6 :=
  ![![0,1,2,3,3,1,2,0,4,5],
    ![0,1,2,3,4,1,2,0,5,4],
    ![0,1,2,3,3,1,4,0,2,5],
    ![0,1,2,3,4,1,5,0,2,4],
    ![0,1,2,3,2,3,1,0,4,5],
    ![0,1,2,3,2,4,1,0,4,5],
    ![0,1,2,3,3,4,1,0,2,5],
    ![0,1,2,3,4,3,1,0,2,5],
    ![0,1,2,3,4,5,1,0,2,4],
    ![0,1,2,3,3,4,1,0,4,5],
    ![0,1,2,3,4,3,1,0,5,4],
    ![0,1,2,3,4,5,1,0,5,4],
    ![0,1,2,3,2,3,4,0,5,1],
    ![0,1,2,3,2,4,5,0,4,1],
    ![0,1,2,3,3,4,2,0,5,1],
    ![0,1,2,3,4,3,2,0,5,1],
    ![0,1,2,3,4,5,2,0,5,1],
    ![0,1,2,3,3,4,5,0,2,1],
    ![0,1,2,3,4,3,5,0,2,1],
    ![0,1,2,3,3,4,5,0,4,1],
    ![0,1,2,3,3,4,2,0,4,5],
    ![0,1,2,3,4,3,2,0,5,4],
    ![0,1,2,3,4,5,2,0,5,4],
    ![0,1,2,3,4,3,5,0,2,4]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
private lemma small5 (E : Edges V) (ht : Two E) (hw : (verts E).card = 5)
    (hm : E.card = 10) : (6 : ℕ).factorial * (6-2).descFactorial 4 ≤ count E 6 := by
  change (6 : ℕ).factorial * 24 ≤ _
  exact certificates E ht hw hm (by decide) edges5
    (by unfold Function.Injective edges5; decide) (by decide) patterns5
    (by decide) (by unfold Function.Surjective; decide) (by decide)

private lemma lower (k : ℕ) (E : Edges V) (ht : Two E) (s : ℕ) (hs : s ≤ k-2)
    (hm : E.card = k+s) (hmax : ∀ v, deg E v ≤ k) :
    k.factorial * (k-2).descFactorial s ≤ count E k := by
  classical
  induction k generalizing E s with
  | zero =>
    have hz : s = 0 := by omega
    subst s
    simpa using base_count E 0 hm
  | succ k ih =>
    cases s with
    | zero => simpa using base_count E (k+1) (by simpa using hm)
    | succ s =>
      have hk : 2 ≤ k := by omega
      have hs' : s ≤ k-2 := by omega
      have key : k+1-2 = (k-2)+1 := by omega
      have subcard (e f : Finset V) (he : e ∈ E) (hf : f ∈ E) (hne : e ≠ f) :
          (E \ {e,f}).card = k+s := by
        rw [card_sdiff_of_subset (insert_subset he (singleton_subset_iff.mpr hf)),
          Finset.card_pair hne,hm]
        omega
      by_cases heavy : ∃ u, deg E u = k+1
      · obtain ⟨u,hu⟩ := heavy
        obtain ⟨e,he,heu⟩ : ∃ e ∈ E, u ∉ e := by
          by_contra! hall
          have heq : star E u = E := filter_eq_self.mpr hall
          have : deg E u = E.card := congrArg Finset.card heq
          omega
        let F := (star E u).filter (Disjoint e)
        have properties (f : Finset V) (hf : f ∈ F) : f ∈ E ∧ e ≠ f ∧ Disjoint e f := by
          obtain ⟨ha,hd⟩ := mem_filter.mp hf
          obtain ⟨hfE,hfu⟩ := mem_filter.mp ha
          exact ⟨hfE,fun h => heu (h ▸ hfu),hd⟩
        have hn := star_partners E ht u he heu
        have hFcard : k+1-2 ≤ F.card := by change deg E u ≤ F.card+2 at hn; omega
        have hcount (f) (hf : f ∈ F) :
            k.factorial * (k-2).descFactorial s ≤ count (E \ {e,f}) k := by
          obtain ⟨hfE,hne,-⟩ := properties f hf
          apply ih _ (fun a ha => ht a (mem_sdiff.mp ha).1) s hs' (subcard _ _ he hfE hne)
          intro w
          by_cases hw : u = w
          · subst w
            have hx := deg_decreases (sdiff_subset (s := E) (t := {e,f})) hfE
              (by simp : f ∉ E \ {e,f}) (mem_filter.mp (mem_filter.mp hf).1).2
            omega
          · have hx := deg_add_le E ht hw
            have hh := deg_mono (sdiff_subset (s := E) (t := {e,f})) w
            omega
        have hsum := sum_le_sum hcount
        simp only [sum_const, Nat.nsmul_eq_mul] at hsum
        have hchoices := choices E F e he k properties
        rw [Nat.factorial_succ, key, Nat.succ_descFactorial_succ]
        calc
          _ = (k+1) * ((k+1-2)*(k.factorial*(k-2).descFactorial s)) := by rw [key]; ring
          _ ≤ _ := (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hFcard).trans
            (hsum.trans (Nat.le_add_left _ _)))).trans hchoices
      · have hsmall (v) : deg E v < k+1 := Nat.lt_of_le_of_ne (hmax v) (fun h => heavy ⟨v,h⟩)
        rcases light E ht (k+1) (s+1) (by omega) (by omega) hm hsmall with hL | h4 | h5
        · obtain ⟨e,he,hlen⟩ := hL
          let F := E.filter (Disjoint e)
          have propF (f : Finset V) (hf : f ∈ F) : f ∈ E ∧ e ≠ f ∧ Disjoint e f := by
            obtain ⟨hf,hd⟩ := mem_filter.mp hf
            refine ⟨hf,?_,hd⟩
            rintro rfl
            have hz : e = ∅ := (Finset.disjoint_self_iff_empty _).mp hd
            have ht' := ht e he
            simp [hz] at ht'
          have hcount (f) (hf : f ∈ F) :
              k.factorial * (k-2).descFactorial s ≤ count (E \ {e,f}) k := by
            obtain ⟨hfE,hne,-⟩ := propF f hf
            exact ih _ (fun a ha => ht _ (mem_sdiff.mp ha).1) s hs' (subcard _ _ he hfE hne)
              (fun w => (deg_mono sdiff_subset w).trans (by have := hsmall w; omega))
          have hsingle : k.factorial * (k-2).descFactorial (s+1) ≤ count (E \ {e}) k := by
            by_cases ha : s+1 ≤ k-2
            · apply ih _ (fun a h => ht _ (mem_sdiff.mp h).1) _ ha
              · rw [card_sdiff_of_subset (singleton_subset_iff.mpr he),card_singleton,hm]; omega
              · intro w
                exact (deg_mono sdiff_subset w).trans (by have := hsmall w; omega)
            · rw [Nat.descFactorial_of_lt (by omega), Nat.mul_zero]; exact Nat.zero_le _
          have hsum := sum_le_sum hcount
          simp only [sum_const, Nat.nsmul_eq_mul] at hsum
          have hLcard : s+1 ≤ F.card := hlen
          have hsum' := (Nat.mul_le_mul_right _ hLcard).trans hsum
          have hch := choices E F e he k propF
          have hp : (k-2).descFactorial (s+1) + (s+1)*(k-2).descFactorial s =
              (k+1-2).descFactorial (s+1) := by
            rw [key,Nat.succ_descFactorial_succ,Nat.descFactorial_succ]
            rw [← Nat.add_mul]; congr 1; omega
          calc
            _ = (k+1)*(k.factorial*(k-2).descFactorial (s+1) +
                (s+1)*(k.factorial*(k-2).descFactorial s)) := by
                    rw [← hp,Nat.factorial_succ]; ring
            _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.add_le_add hsingle hsum')).trans hch
        · obtain ⟨hk4,hs2,hw⟩ := h4
          rw [hk4,hs2]; exact small4 E ht hw (by omega)
        · obtain ⟨hk6,hs4,hw⟩ := h5
          rw [hk6,hs4]; exact small5 E ht hw (by omega)

end FewEdges

open FewEdges Finset in
theorem OMA.solution : type_of% @OMA.S_mo_471424.main := by
  classical
  intro k s hs hsk V _ G hm hcolor
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite G.edgeSet
  let ends (e : G.edgeSet) := e.val.toFinset
  have hinj : Function.Injective ends := by
    intro a b h
    apply Subtype.ext
    apply Sym2.ext
    intro v
    simpa [ends] using (show v ∈ ends a ↔ v ∈ ends b by rw [h])
  let E := Finset.univ.image ends
  let g : G.edgeSet ≃ E := Equiv.ofBijective (fun e => ⟨ends e,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), by
      intro a
      obtain ⟨e,_,he⟩ := mem_image.mp a.property
      exact ⟨e,Subtype.ext he⟩⟩
  have hval (a : E) : (g.symm a).val.toFinset = a.val := congrArg Subtype.val (g.apply_symm_apply a)
  have htwo : Two E := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
  have hcard : E.card = k+s := by
    rw [← hm]
    have h := Fintype.card_congr g
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simpa using h.symm
  obtain ⟨base⟩ := hcolor
  have hmax (v : V) : deg E v ≤ k := by
    let embed (a : star E v) : E := ⟨a.val,(mem_filter.mp a.property).1⟩
    let f (a : star E v) : Fin k := base (g.symm (embed a))
    have hv (a : star E v) : v ∈ (g.symm (embed a)).val := by
      rw [← Sym2.mem_toFinset, hval]
      exact (mem_filter.mp a.property).2
    have hf : Function.Injective f := by
      intro a b heq
      by_contra h
      apply base.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_,v,hv a,hv b⟩) heq
      intro hx
      exact h (Subtype.ext (congrArg (fun z : E => z.val) (g.symm.injective hx)))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hmain := lower k E htwo s hsk hcard hmax
  let f (c : Col E k) : G.lineGraph.Coloring (Fin k) := SimpleGraph.Coloring.mk
    (fun e => c.val (g e)) (by
      intro a b hab heq
      obtain ⟨hab,v,hva,hvb⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hab
      have hd := c.property (g a) (g b) (fun h => hab (g.injective h)) heq
      exact Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr hva) (Sym2.mem_toFinset.mpr hvb))
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    funext x
    obtain ⟨e,rfl⟩ := g.surjective x
    exact congrArg (fun z : G.lineGraph.Coloring (Fin k) => z e) h
  exact hmain.trans (by simpa [count,OMA.S_mo_471424.numEdgeColorings,Nat.card_eq_fintype_card]
    using Nat.card_le_card_of_injective f hf)
