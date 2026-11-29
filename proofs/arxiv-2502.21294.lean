import OMAStatements.S_arxiv_2502_21294

open scoped BigOperators

namespace Arxiv250221294

universe u

section BasicComplex

abbrev GFaces {V : Type} (G : SimpleGraph V) (size : ℕ) :=
  {s : Finset V // s.card = size ∧ G.IsClique (s : Set V)}

lemma isClique_subset {V : Type} {G : SimpleGraph V} {s t : Finset V}
    (ht : G.IsClique (t : Set V)) (hsub : s ⊆ t) : G.IsClique (s : Set V) :=
  fun _ hx _ hy hne => ht (hsub hx) (hsub hy) hne

def signPos (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (s : Finset V) (v : V) : K :=
  (-1 : K) ^ (s.filter (fun w => w < v)).card

lemma signPos_mul_self (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (s : Finset V) (v : V) :
    signPos K s v * signPos K s v = 1 := by
  unfold signPos
  rw [← mul_pow]
  simp

lemma signPos_insert_self (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (s : Finset V) (v : V) :
    signPos K (insert v s) v = signPos K s v := by
  unfold signPos
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hw, hlt⟩
    · exact (lt_irrefl _ hlt).elim
    · exact ⟨hw, hlt⟩
  · rintro ⟨hw, hlt⟩
    exact ⟨Or.inr hw, hlt⟩

lemma signPos_erase_self (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (s : Finset V) (v : V) :
    signPos K (s.erase v) v = signPos K s v := by
  unfold signPos
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hw⟩, hlt⟩
    exact ⟨hw, hlt⟩
  · rintro ⟨hw, hlt⟩
    exact ⟨⟨ne_of_lt hlt, hw⟩, hlt⟩

lemma signPos_insert_of_lt (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (s : Finset V) {u v : V} (hlt : u < v) (hu : u ∉ s) :
    signPos K (insert u s) v = - signPos K s v := by
  unfold signPos
  have hfilt : (insert u s).filter (fun w => w < v) = insert u (s.filter (fun w => w < v)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hw, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hw, h⟩
    · rintro (rfl | ⟨hw, h⟩)
      · exact ⟨Or.inl rfl, hlt⟩
      · exact ⟨Or.inr hw, h⟩
  rw [hfilt, Finset.card_insert_of_notMem]
  · rw [pow_succ]; ring
  · simp [hu]

lemma signPos_insert_of_gt (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (s : Finset V) {u v : V} (hgt : v < u) (hu : u ∉ s) :
    signPos K (insert u s) v = signPos K s v := by
  unfold signPos
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hw, h⟩
    · exact (lt_asymm hgt h).elim
    · exact ⟨hw, h⟩
  · rintro ⟨hw, h⟩
    exact ⟨Or.inr hw, h⟩

lemma signPos_swap (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (s : Finset V) {u v : V} (huv : u ≠ v) (hu : u ∉ s) (hv : v ∉ s) :
    signPos K (insert u s) v * signPos K s u =
      - (signPos K (insert v s) u * signPos K s v) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · rw [signPos_insert_of_lt K s hlt hu, signPos_insert_of_gt K s hlt hv]
    ring
  · rw [signPos_insert_of_gt K s hgt hu, signPos_insert_of_lt K s hgt hv]
    ring

noncomputable def gBoundary (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (size : ℕ) : Matrix (GFaces G size) (GFaces G (size + 1)) K := by
  classical
  exact fun a b =>
    if a.val ⊆ b.val then
      ∑ v ∈ b.val.filter (fun v => v ∉ a.val),
        (-1 : K) ^ (b.val.filter (fun w => w < v)).card
    else 0

noncomputable def gDiff (K : Type u) [Field K] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (m : ℕ) :
    (GFaces G (m + 1) → K) →ₗ[K] (GFaces G m → K) := by
  classical
  letI := Fintype.ofFinite (GFaces G (m + 1))
  exact (gBoundary K G m).mulVecLin

noncomputable def gBetti (K : Type u) [Field K] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  letI := Fintype.ofFinite (GFaces G k)
  letI := Fintype.ofFinite (GFaces G (k + 1))
  letI := Fintype.ofFinite (GFaces G (k + 1 + 1))
  exact Nat.card (GFaces G (k + 1)) -
    (gBoundary K G k).rank - (gBoundary K G (k + 1)).rank

lemma gBetti_eq_reducedBetti (K : Type u) [Field K] {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) :
    gBetti K G k = OMA.S_arxiv_2502_21294.reducedBetti K G k :=
  rfl

lemma gBetti_eq_card_sub_finrank_range (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (k : ℕ) :
    gBetti K G k =
      Nat.card (GFaces G (k + 1)) -
        Module.finrank K (gDiff K G k).range -
        Module.finrank K (gDiff K G (k + 1)).range :=
  rfl

lemma gDiff_apply (K : Type u) [Field K] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (m : ℕ) [inst : Fintype (GFaces G (m + 1))]
    (f : GFaces G (m + 1) → K) (a : GFaces G m) :
    gDiff K G m f a = ∑ b : GFaces G (m + 1), gBoundary K G m a b * f b := by
  unfold gDiff
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  congr 1
  exact Subsingleton.elim _ _

lemma gBoundary_of_not_subset (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) {m : ℕ} (a : GFaces G m) (b : GFaces G (m + 1))
    (h : ¬ a.val ⊆ b.val) :
    gBoundary K G m a b = 0 := by
  unfold gBoundary
  simp [h]

lemma gBoundary_of_insert (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) {m : ℕ} (a : GFaces G m) (b : GFaces G (m + 1))
    {v : V} (hv : v ∉ a.val) (hb : b.val = insert v a.val) :
    gBoundary K G m a b = signPos K a.val v := by
  have hsub : a.val ⊆ b.val := by rw [hb]; exact Finset.subset_insert v a.val
  have hfilt : ∀ [DecidablePred (fun x => x ∉ a.val)],
      b.val.filter (fun x => x ∉ a.val) = {v} := by
    intro _
    ext x
    simp only [hb, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hx, hna⟩
      · rfl
      · exact (hna hx).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hv⟩
  unfold gBoundary
  simp only [hsub, ↓reduceIte, hfilt, Finset.sum_singleton]
  rw [← signPos_insert_self K a.val v, ← hb]
  unfold signPos
  congr 1

lemma subset_face_exists_insert {V : Type} [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {a : GFaces G m} {b : GFaces G (m + 1)} (hsub : a.val ⊆ b.val) :
    ∃ v : V, v ∉ a.val ∧ b.val = insert v a.val := by
  have hcard : (b.val \ a.val).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, b.prop.1, a.prop.1]
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hvmem : v ∈ b.val \ a.val := by rw [hv]; exact Finset.mem_singleton_self v
  rw [Finset.mem_sdiff] at hvmem
  refine ⟨v, hvmem.2, ?_⟩
  ext x
  simp only [Finset.mem_insert]
  constructor
  · intro hx
    by_cases hxa : x ∈ a.val
    · exact Or.inr hxa
    · have : x ∈ b.val \ a.val := Finset.mem_sdiff.mpr ⟨hx, hxa⟩
      rw [hv, Finset.mem_singleton] at this
      exact Or.inl this
  · rintro (rfl | hx)
    · exact hvmem.1
    · exact hsub hx

lemma gBoundary_mul_gBoundary_sum_zero (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (m : ℕ)
    [Fintype (GFaces G (m + 1))]
    (a : GFaces G m) (c : GFaces G (m + 2)) :
    ∑ b : GFaces G (m + 1), gBoundary K G m a b * gBoundary K G (m + 1) b c = 0 := by
  by_cases hsub : a.val ⊆ c.val
  · have hcard : (c.val \ a.val).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, c.prop.1, a.prop.1]
      omega
    obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard
    have hxmem : x ∈ c.val ∧ x ∉ a.val := by
      have : x ∈ c.val \ a.val := by rw [hpair]; simp
      exact Finset.mem_sdiff.mp this
    have hymem : y ∈ c.val ∧ y ∉ a.val := by
      have : y ∈ c.val \ a.val := by rw [hpair]; simp
      exact Finset.mem_sdiff.mp this
    have hc_eq : c.val = insert x (insert y a.val) := by
      ext z
      simp only [Finset.mem_insert]
      constructor
      · intro hz
        by_cases hza : z ∈ a.val
        · exact Or.inr (Or.inr hza)
        · have : z ∈ c.val \ a.val := Finset.mem_sdiff.mpr ⟨hz, hza⟩
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | hza)
        · exact hxmem.1
        · exact hymem.1
        · exact hsub hza
    have hsub1 : insert x a.val ⊆ c.val := by
      intro z hz
      rw [hc_eq]
      simp only [Finset.mem_insert] at hz ⊢
      rcases hz with rfl | hza
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hza)
    have hsub2 : insert y a.val ⊆ c.val := by
      intro z hz
      rw [hc_eq]
      simp only [Finset.mem_insert] at hz ⊢
      rcases hz with rfl | hza
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hza)
    let b1 : GFaces G (m + 1) := ⟨insert x a.val,
      by rw [Finset.card_insert_of_notMem hxmem.2, a.prop.1], isClique_subset c.prop.2 hsub1⟩
    let b2 : GFaces G (m + 1) := ⟨insert y a.val,
      by rw [Finset.card_insert_of_notMem hymem.2, a.prop.1], isClique_subset c.prop.2 hsub2⟩
    have hb12 : b1 ≠ b2 := by
      intro heq
      have hval : insert x a.val = insert y a.val := congrArg Subtype.val heq
      have : x ∈ insert y a.val := by rw [← hval]; exact Finset.mem_insert_self x a.val
      simp only [Finset.mem_insert] at this
      rcases this with rfl | hxa
      · exact hxy rfl
      · exact hxmem.2 hxa
    have honly : ∀ b : GFaces G (m + 1), b ∉ ({b1, b2} : Finset (GFaces G (m + 1))) →
        gBoundary K G m a b * gBoundary K G (m + 1) b c = 0 := by
      intro b hb
      by_cases hab : a.val ⊆ b.val
      · by_cases hbc : b.val ⊆ c.val
        · obtain ⟨z, hza, hbz⟩ := subset_face_exists_insert hab
          have hzc : z ∈ c.val := hbc (by rw [hbz]; exact Finset.mem_insert_self z a.val)
          have hzs : z ∈ c.val \ a.val := Finset.mem_sdiff.mpr ⟨hzc, hza⟩
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hzs
          exfalso
          apply hb
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hzs with rfl | rfl
          · exact Or.inl (Subtype.ext hbz)
          · exact Or.inr (Subtype.ext hbz)
        · rw [gBoundary_of_not_subset K G b c hbc, mul_zero]
      · rw [gBoundary_of_not_subset K G a b hab, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({b1, b2} : Finset _)) (fun b _ hb => honly b hb)]
    rw [Finset.sum_pair hb12]
    have h1 : gBoundary K G m a b1 = signPos K a.val x :=
      gBoundary_of_insert K G a b1 hxmem.2 rfl
    have h2 : gBoundary K G m a b2 = signPos K a.val y :=
      gBoundary_of_insert K G a b2 hymem.2 rfl
    have hyb1 : y ∉ b1.val := by
      change y ∉ insert x a.val
      simp [Ne.symm hxy, hymem.2]
    have hxb2 : x ∉ b2.val := by
      change x ∉ insert y a.val
      simp [hxy, hxmem.2]
    have h3 : gBoundary K G (m + 1) b1 c = signPos K (insert x a.val) y :=
      gBoundary_of_insert K G b1 c hyb1 (by rw [hc_eq, Finset.insert_comm])
    have h4 : gBoundary K G (m + 1) b2 c = signPos K (insert y a.val) x :=
      gBoundary_of_insert K G b2 c hxb2 hc_eq
    rw [h1, h2, h3, h4]
    have hswap := signPos_swap K a.val hxy hxmem.2 hymem.2
    linear_combination hswap
  · apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a.val ⊆ b.val
    · have hbc : ¬ b.val ⊆ c.val := fun hbc => hsub (hab.trans hbc)
      rw [gBoundary_of_not_subset K G b c hbc, mul_zero]
    · rw [gBoundary_of_not_subset K G a b hab, zero_mul]

lemma gDiff_comp_gDiff (K : Type u) [Field K] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (m : ℕ) :
    (gDiff K G m).comp (gDiff K G (m + 1)) = 0 := by
  classical
  have : Fintype (GFaces G (m + 1)) := Fintype.ofFinite _
  have : Fintype (GFaces G (m + 2)) := Fintype.ofFinite _
  apply LinearMap.ext
  intro f
  ext a
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  rw [gDiff_apply K G m]
  simp_rw [gDiff_apply K G (m + 1)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  have hfactor :
      ∑ b : GFaces G (m + 1), gBoundary K G m a b * (gBoundary K G (m + 1) b c * f c) =
      (∑ b : GFaces G (m + 1), gBoundary K G m a b * gBoundary K G (m + 1) b c) * f c := by
    rw [Finset.sum_mul]
    congr 1
    ext b
    ring
  rw [hfactor, gBoundary_mul_gBoundary_sum_zero K G m a c, zero_mul]

lemma gDiff_range_le_ker (K : Type u) [Field K] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (m : ℕ) :
    (gDiff K G (m + 1)).range ≤ (gDiff K G m).ker := by
  rintro _ ⟨f, rfl⟩
  rw [LinearMap.mem_ker]
  have h := LinearMap.congr_fun (gDiff_comp_gDiff K G m) f
  simpa using h

lemma gBetti_finrank_range_add_le (K : Type u) [Field K] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (k : ℕ) :
    Module.finrank K (gDiff K G k).range + Module.finrank K (gDiff K G (k + 1)).range ≤
      Nat.card (GFaces G (k + 1)) := by
  classical
  have : Fintype (GFaces G (k + 1)) := Fintype.ofFinite _
  have hrk := LinearMap.finrank_range_add_finrank_ker (gDiff K G k)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hrk
  have hle : Module.finrank K (gDiff K G (k + 1)).range ≤
      Module.finrank K (gDiff K G k).ker :=
    Submodule.finrank_mono (gDiff_range_le_ker K G k)
  omega

lemma gBetti_eq_finrank_ker_sub_range (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (k : ℕ) :
    gBetti K G k =
      Module.finrank K (gDiff K G k).ker - Module.finrank K (gDiff K G (k + 1)).range := by
  classical
  have : Fintype (GFaces G (k + 1)) := Fintype.ofFinite _
  rw [gBetti_eq_card_sub_finrank_range]
  have hrk := LinearMap.finrank_range_add_finrank_ker (gDiff K G k)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hrk
  omega

lemma gBetti_eq_zero_of_ker_le_range (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (k : ℕ)
    (h : (gDiff K G k).ker ≤ (gDiff K G (k + 1)).range) :
    gBetti K G k = 0 := by
  rw [gBetti_eq_finrank_ker_sub_range]
  have hle : Module.finrank K (gDiff K G k).ker ≤
      Module.finrank K (gDiff K G (k + 1)).range :=
    Submodule.finrank_mono h
  omega

end BasicComplex

section OrderIsoInvariance

lemma gBetti_congr_orderIso (K : Type u) [Field K] {V W : Type}
    [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (e : V ≃o W) (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) (k : ℕ) :
    gBetti K G k = gBetti K H k := by
  classical
  have hmapClique : ∀ (s : Finset V), G.IsClique (s : Set V) ↔
      H.IsClique ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    intro s
    constructor
    · intro hs a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h => hab (by rw [h])
      exact (he x y).mp (hs hx hy hxy)
    · intro hs x hx y hy hxy
      have h1 : e x ∈ ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
        rw [Finset.mem_coe, Finset.mem_map]
        exact ⟨x, Finset.mem_coe.mp hx, rfl⟩
      have h2 : e y ∈ ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
        rw [Finset.mem_coe, Finset.mem_map]
        exact ⟨y, Finset.mem_coe.mp hy, rfl⟩
      have hne : e x ≠ e y := fun h => hxy (e.injective h)
      exact (he x y).mpr (hs h1 h2 hne)
  let faceEquiv : ∀ m : ℕ, GFaces G m ≃ GFaces H m := fun m =>
    { toFun := fun a => ⟨a.val.map e.toEquiv.toEmbedding,
        by rw [Finset.card_map, a.prop.1], (hmapClique a.val).mp a.prop.2⟩
      invFun := fun b => ⟨b.val.map e.symm.toEquiv.toEmbedding,
        by rw [Finset.card_map, b.prop.1], by
          apply (hmapClique _).mpr
          have hcomp : (b.val.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = b.val := by
            ext w; simp
          rw [hcomp]
          exact b.prop.2⟩
      left_inv := fun a => by ext x; simp
      right_inv := fun b => by ext w; simp }
  have hbnd : ∀ (m : ℕ) (a : GFaces G m) (b : GFaces G (m + 1)),
      gBoundary K H m (faceEquiv m a) (faceEquiv (m + 1) b) = gBoundary K G m a b := by
    intro m a b
    by_cases hsub : a.val ⊆ b.val
    · obtain ⟨v, hva, hbv⟩ := subset_face_exists_insert hsub
      have hev : e v ∉ (faceEquiv m a).val := by
        change e v ∉ a.val.map e.toEquiv.toEmbedding
        simp [hva]
      have heb : (faceEquiv (m + 1) b).val = insert (e v) (faceEquiv m a).val := by
        change b.val.map e.toEquiv.toEmbedding = insert (e v) (a.val.map e.toEquiv.toEmbedding)
        rw [hbv, Finset.map_insert]
        rfl
      rw [gBoundary_of_insert K G a b hva hbv, gBoundary_of_insert K H _ _ hev heb]
      unfold signPos
      congr 1
      have hfilt : (a.val.map e.toEquiv.toEmbedding).filter (fun w => w < e v) =
          (a.val.filter (fun w => w < v)).map e.toEquiv.toEmbedding := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
          exact ⟨x, ⟨hx, (e.lt_iff_lt).mp hlt⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, (e.lt_iff_lt).mpr hlt⟩
      change ((a.val.map e.toEquiv.toEmbedding).filter (fun w => w < e v)).card = _
      rw [hfilt, Finset.card_map]
    · have hnsub : ¬ (faceEquiv m a).val ⊆ (faceEquiv (m + 1) b).val := by
        intro h
        apply hsub
        intro x hx
        have h1 : e x ∈ (faceEquiv (m + 1) b).val := h (by
          change e x ∈ a.val.map e.toEquiv.toEmbedding; simp [hx])
        change e x ∈ b.val.map e.toEquiv.toEmbedding at h1
        simpa using h1
      rw [gBoundary_of_not_subset K G a b hsub, gBoundary_of_not_subset K H _ _ hnsub]
  have hrank : ∀ m : ℕ,
      Module.finrank K (gDiff K G m).range = Module.finrank K (gDiff K H m).range := by
    intro m
    have : Fintype (GFaces G (m + 1)) := Fintype.ofFinite _
    have : Fintype (GFaces H (m + 1)) := Fintype.ofFinite _
    let φm : (GFaces G m → K) ≃ₗ[K] (GFaces H m → K) :=
      LinearEquiv.funCongrLeft K K (faceEquiv m).symm
    let φm1 : (GFaces G (m + 1) → K) ≃ₗ[K] (GFaces H (m + 1) → K) :=
      LinearEquiv.funCongrLeft K K (faceEquiv (m + 1)).symm
    have hcomm : (gDiff K H m).comp φm1.toLinearMap = φm.toLinearMap.comp (gDiff K G m) := by
      apply LinearMap.ext
      intro f
      ext a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, φm, φm1,
        LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
      rw [gDiff_apply K H m, gDiff_apply K G m]
      rw [← Equiv.sum_comp (faceEquiv (m + 1))]
      congr 1
      ext b
      change gBoundary K H m a (faceEquiv (m + 1) b) *
          f ((faceEquiv (m + 1)).symm (faceEquiv (m + 1) b)) =
        gBoundary K G m ((faceEquiv m).symm a) b * f b
      rw [Equiv.symm_apply_apply]
      have ha : a = faceEquiv m ((faceEquiv m).symm a) := (Equiv.apply_symm_apply _ _).symm
      conv_lhs => rw [ha]
      rw [hbnd m ((faceEquiv m).symm a) b]
    have hr1 : ((gDiff K H m).comp φm1.toLinearMap).range = (gDiff K H m).range := by
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    have hr2 : (φm.toLinearMap.comp (gDiff K G m)).range =
        (gDiff K G m).range.map φm.toLinearMap := by
      rw [LinearMap.range_comp]
    have hfin : Module.finrank K ↥((gDiff K G m).range.map φm.toLinearMap) =
        Module.finrank K ↥(gDiff K G m).range := by
      rw [← LinearMap.range_domRestrict]
      exact LinearMap.finrank_range_of_inj
        (fun x y hxy => Subtype.ext (φm.injective hxy))
    rw [← hfin, ← hr2, ← hcomm, hr1]
  rw [gBetti_eq_card_sub_finrank_range, gBetti_eq_card_sub_finrank_range]
  rw [Nat.card_congr (faceEquiv (k + 1)), hrank k, hrank (k + 1)]

lemma gBetti_induce_congr (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G₁ G₂ : SimpleGraph V)
    (s t : Set V) [Fintype s] [Fintype t]
    (hs : s = t) (hadj : ∀ x ∈ s, ∀ y ∈ s, G₁.Adj x y ↔ G₂.Adj x y) (k : ℕ) :
    gBetti K (G₁.induce s) k = gBetti K (G₂.induce t) k := by
  let e : s ≃o t :=
    { toFun := fun x => ⟨x.1, hs ▸ x.2⟩
      invFun := fun y => ⟨y.1, hs.symm ▸ y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro x y; rfl }
  exact gBetti_congr_orderIso K (G₁.induce s) (G₂.induce t) e
    (fun x y => hadj x.1 x.2 y.1 y.2) k

lemma gBetti_induce_induce (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (s : Set V) [Fintype s] (t : Set s) [Fintype t] (u : Set V) [Fintype u]
    (hu : ∀ x : V, x ∈ u ↔ ∃ h : x ∈ s, (⟨x, h⟩ : s) ∈ t) (k : ℕ) :
    gBetti K ((G.induce s).induce t) k = gBetti K (G.induce u) k := by
  let e : t ≃o u :=
    { toFun := fun x => ⟨x.1.1, (hu x.1.1).mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, ((hu y.1).mp y.2).1⟩, ((hu y.1).mp y.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro x y; rfl }
  exact gBetti_congr_orderIso K ((G.induce s).induce t) (G.induce u) e
    (fun _ _ => Iff.rfl) k

end OrderIsoInvariance

section BaseCasesAndCone

lemma gBetti_eq_zero_of_isEmpty (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    gBetti K G k = 0 := by
  classical
  have : Fintype (GFaces G (k + 1)) := Fintype.ofFinite _
  rw [gBetti_eq_card_sub_finrank_range]
  have : IsEmpty (GFaces G (k + 1)) := ⟨fun a => by
    have hpos : 0 < a.val.card := by rw [a.prop.1]; omega
    obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
    exact IsEmpty.false v⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  simp

lemma gFaces_one_card (V : Type) [Fintype V] (G : SimpleGraph V) :
    Nat.card (GFaces G 1) = Fintype.card V := by
  let e : V ≃ GFaces G 1 :=
    { toFun := fun v => ⟨{v}, Finset.card_singleton v, by simp [SimpleGraph.isClique_iff]⟩
      invFun := fun a => (Finset.card_eq_one.mp a.prop.1).choose
      left_inv := fun v => by
        have h := (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec
        exact (Finset.singleton_injective h).symm
      right_inv := fun a => by
        apply Subtype.ext
        exact (Finset.card_eq_one.mp a.prop.1).choose_spec.symm }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]

lemma gFaces_zero_card (V : Type) [Fintype V] (G : SimpleGraph V) :
    Nat.card (GFaces G 0) = 1 := by
  have huniq : Unique (GFaces G 0) :=
    { default := ⟨∅, Finset.card_empty, by simp⟩
      uniq := fun a => Subtype.ext (Finset.card_eq_zero.mp a.prop.1) }
  exact Nat.card_unique

lemma gDiff_zero_finrank_range_pos (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ Module.finrank K (gDiff K G 0).range := by
  classical
  have : Fintype (GFaces G 1) := Fintype.ofFinite _
  obtain ⟨v⟩ := ‹Nonempty V›
  let b : GFaces G 1 := ⟨{v}, Finset.card_singleton v, by simp [SimpleGraph.isClique_iff]⟩
  let a : GFaces G 0 := ⟨∅, Finset.card_empty, by simp⟩
  let eb : GFaces G 1 → K := Pi.single b (1 : K)
  have hne : gDiff K G 0 eb ≠ 0 := by
    intro h0
    have ha := congrFun h0 a
    rw [Pi.zero_apply, gDiff_apply K G 0] at ha
    have hsum : ∑ x : GFaces G 1, gBoundary K G 0 a x * eb x = gBoundary K G 0 a b := by
      rw [Finset.sum_eq_single b]
      · simp [eb]
      · intro x _ hxb; simp [eb, Pi.single_eq_of_ne hxb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    rw [hsum] at ha
    have hbval : b.val = insert v a.val := by simp [a, b]
    rw [gBoundary_of_insert K G a b (Finset.notMem_empty v) hbval] at ha
    simp [signPos, a] at ha
  have hnt : Nontrivial (gDiff K G 0).range :=
    ⟨⟨⟨gDiff K G 0 eb, LinearMap.mem_range_self _ _⟩, 0,
      fun h => hne (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

lemma gBetti_zero_le (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] [Nonempty V] (G : SimpleGraph V) :
    gBetti K G 0 ≤ Fintype.card V - 1 := by
  rw [gBetti_eq_card_sub_finrank_range, gFaces_one_card]
  have hpos := gDiff_zero_finrank_range_pos K G
  omega

lemma gBetti_zero_eq_card_sub_one_of_edgeless (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] [Nonempty V] (G : SimpleGraph V)
    (hedge : ∀ x y : V, ¬ G.Adj x y) :
    gBetti K G 0 = Fintype.card V - 1 := by
  classical
  have : Fintype (GFaces G 0) := Fintype.ofFinite _
  have : Fintype (GFaces G 2) := Fintype.ofFinite _
  rw [gBetti_eq_card_sub_finrank_range, gFaces_one_card]
  have hr0_ge := gDiff_zero_finrank_range_pos K G
  have hr0_le : Module.finrank K (gDiff K G 0).range ≤ 1 := by
    calc Module.finrank K (gDiff K G 0).range
        ≤ Module.finrank K (GFaces G 0 → K) := Submodule.finrank_le _
      _ = Fintype.card (GFaces G 0) := Module.finrank_fintype_fun_eq_card K
      _ = Nat.card (GFaces G 0) := (Nat.card_eq_fintype_card).symm
      _ = 1 := gFaces_zero_card V G
  have : IsEmpty (GFaces G 2) := ⟨fun a => by
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp a.prop.1
    have hx : x ∈ (a.val : Set V) := by rw [heq]; simp
    have hy : y ∈ (a.val : Set V) := by rw [heq]; simp
    exact hedge x y (a.prop.2 hx hy hxy)⟩
  have hr1 : Module.finrank K (gDiff K G 1).range = 0 := by
    have hle := LinearMap.finrank_range_add_finrank_ker (gDiff K G 1)
    have hcard : Module.finrank K (GFaces G 2 → K) = 0 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]
    change Module.finrank K (gDiff K G 1).range + Module.finrank K (gDiff K G 1).ker =
      Module.finrank K (GFaces G 2 → K) at hle
    omega
  change Fintype.card V - Module.finrank K (gDiff K G 0).range -
    Module.finrank K (gDiff K G 1).range = Fintype.card V - 1
  omega

lemma gBetti_zero_eq_zero_of_adj_cover (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {a b : V} (hab : G.Adj a b) (hcov : ∀ x : V, G.Adj x a ∨ G.Adj x b) :
    gBetti K G 0 = 0 := by
  classical
  have : Fintype (GFaces G 1) := Fintype.ofFinite _
  have : Fintype (GFaces G 2) := Fintype.ofFinite _
  apply gBetti_eq_zero_of_ker_le_range
  let vFace : V → GFaces G 1 := fun x =>
    ⟨{x}, Finset.card_singleton x, by simp [SimpleGraph.isClique_iff]⟩
  have hsingle_diff : ∀ x y : V, G.Adj x y →
      (Pi.single (vFace x) (1 : K) : GFaces G 1 → K) - Pi.single (vFace y) (1 : K) ∈
        (gDiff K G 1).range := by
    intro x y hxy
    have hne : x ≠ y := G.ne_of_adj hxy
    let eFace : GFaces G 2 := ⟨{x, y}, Finset.card_pair hne, by
      intro p hp q hq hpq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact (hpq rfl).elim
      · exact hxy
      · exact hxy.symm
      · exact (hpq rfl).elim⟩
    have hval : ∀ z : GFaces G 1,
        gDiff K G 1 (Pi.single eFace (1 : K) : GFaces G 2 → K) z =
          if z = vFace x then signPos K ({x} : Finset V) y
          else if z = vFace y then signPos K ({y} : Finset V) x
          else 0 := by
      intro z
      rw [gDiff_apply K G 1]
      rw [Finset.sum_eq_single eFace]
      · rw [Pi.single_eq_same, mul_one]
        by_cases hzx : z = vFace x
        · subst hzx
          simp only [↓reduceIte]
          exact gBoundary_of_insert K G (vFace x) eFace
            (by simp [vFace, Ne.symm hne]) (by simp [vFace, eFace, Finset.pair_comm])
        · by_cases hzy : z = vFace y
          · subst hzy
            simp only [hzx, ↓reduceIte]
            exact gBoundary_of_insert K G (vFace y) eFace
              (by simp [vFace, hne]) (by simp [vFace, eFace])
          · simp only [hzx, hzy, ↓reduceIte]
            apply gBoundary_of_not_subset
            intro hsub
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp z.prop.1
            have hwmem : w ∈ eFace.val := hsub (by rw [hw]; simp)
            simp only [eFace, Finset.mem_insert, Finset.mem_singleton] at hwmem
            rcases hwmem with rfl | rfl
            · exact hzx (Subtype.ext hw)
            · exact hzy (Subtype.ext hw)
      · intro w _ hwe; simp [Pi.single_eq_of_ne hwe]
      · intro h; exact (h (Finset.mem_univ eFace)).elim
    have hne_v : vFace x ≠ vFace y := fun h =>
      hne (Finset.singleton_injective (congrArg Subtype.val h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨- (Pi.single eFace (1 : K) : GFaces G 2 → K), ?_⟩
      ext z
      rw [map_neg, Pi.neg_apply, hval z]
      have h1 : signPos K ({x} : Finset V) y = -1 := by
        unfold signPos
        have : ({x} : Finset V).filter (fun w => w < y) = {x} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; exact hlt
        rw [this]; simp
      have h2 : signPos K ({y} : Finset V) x = 1 := by
        unfold signPos
        have : ({y} : Finset V).filter (fun w => w < x) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and, not_lt]
          rintro rfl; exact le_of_lt hlt
        rw [this]; simp
      rw [h1, h2]
      by_cases hzx : z = vFace x
      · subst hzx; simp [hne_v]
      · by_cases hzy : z = vFace y
        · subst hzy; simp [Ne.symm hne_v]
        · simp [hzx, hzy]
    · refine ⟨(Pi.single eFace (1 : K) : GFaces G 2 → K), ?_⟩
      ext z
      rw [hval z]
      have h1 : signPos K ({x} : Finset V) y = 1 := by
        unfold signPos
        have : ({x} : Finset V).filter (fun w => w < y) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and, not_lt]
          rintro rfl; exact le_of_lt hgt
        rw [this]; simp
      have h2 : signPos K ({y} : Finset V) x = -1 := by
        unfold signPos
        have : ({y} : Finset V).filter (fun w => w < x) = {y} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; exact hgt
        rw [this]; simp
      rw [h1, h2]
      by_cases hzx : z = vFace x
      · subst hzx; simp [hne_v]
      · by_cases hzy : z = vFace y
        · subst hzy; simp [Ne.symm hne_v]
        · simp [hzx, hzy]
  have hall_diff : ∀ x : V,
      (Pi.single (vFace x) (1 : K) : GFaces G 1 → K) - Pi.single (vFace a) (1 : K) ∈
        (gDiff K G 1).range := by
    intro x
    rcases hcov x with hxa | hxb
    · exact hsingle_diff x a hxa
    · have h1 := hsingle_diff x b hxb
      have h2 := hsingle_diff b a hab.symm
      have heq : (Pi.single (vFace x) (1 : K) : GFaces G 1 → K) - Pi.single (vFace a) (1 : K) =
          ((Pi.single (vFace x) (1 : K) : GFaces G 1 → K) - Pi.single (vFace b) (1 : K)) +
          ((Pi.single (vFace b) (1 : K) : GFaces G 1 → K) - Pi.single (vFace a) (1 : K)) := by
        abel
      rw [heq]
      exact Submodule.add_mem _ h1 h2
  intro f hf
  rw [LinearMap.mem_ker] at hf
  let emptyFace : GFaces G 0 := ⟨∅, Finset.card_empty, by simp⟩
  have hsum_zero : ∑ x : GFaces G 1, f x = 0 := by
    have h0 := congrFun hf emptyFace
    rw [Pi.zero_apply, gDiff_apply K G 0] at h0
    rw [← h0]
    congr 1
    ext x
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp x.prop.1
    have hx : x.val = insert v emptyFace.val := by simp [hv, emptyFace]
    rw [gBoundary_of_insert K G emptyFace x (Finset.notMem_empty v) hx]
    simp [signPos, emptyFace]
  have hdecomp : f = ∑ x : GFaces G 1,
      f x • ((Pi.single x (1 : K) : GFaces G 1 → K) - Pi.single (vFace a) (1 : K)) := by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ x : GFaces G 1, f x * (Pi.single x (1 : K) : GFaces G 1 → K) z = f z := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro x _ hxz; simp [Pi.single_eq_of_ne (Ne.symm hxz)]
      · intro h; exact (h (Finset.mem_univ z)).elim
    have h2 : ∑ x : GFaces G 1, f x * (Pi.single (vFace a) (1 : K) : GFaces G 1 → K) z = 0 := by
      rw [← Finset.sum_mul, hsum_zero, zero_mul]
    rw [h1, h2, sub_zero]
  rw [hdecomp]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.smul_mem
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp x.prop.1
  have hx : x = vFace v := Subtype.ext hv
  rw [hx]
  exact hall_diff v

lemma gBetti_eq_zero_of_universal (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {v : V} (hv : ∀ x : V, x ≠ v → G.Adj v x) (k : ℕ) :
    gBetti K G k = 0 := by
  classical
  have : Fintype (GFaces G k) := Fintype.ofFinite _
  have : Fintype (GFaces G (k + 1)) := Fintype.ofFinite _
  have : Fintype (GFaces G (k + 2)) := Fintype.ofFinite _
  apply gBetti_eq_zero_of_ker_le_range
  let hMap : ∀ m : ℕ, (GFaces G m → K) →ₗ[K] (GFaces G (m + 1) → K) := fun m =>
    { toFun := fun f b =>
        if hvb : v ∈ b.val then
          signPos K b.val v * f ⟨b.val.erase v,
            by rw [Finset.card_erase_of_mem hvb, b.prop.1]; omega,
            isClique_subset b.prop.2 (Finset.erase_subset v b.val)⟩
        else 0
      map_add' := fun f g => by
        ext b
        by_cases hvb : v ∈ b.val <;> simp [hvb, mul_add]
      map_smul' := fun c f => by
        ext b
        by_cases hvb : v ∈ b.val <;> simp [hvb]; ring }
  have hhom : ∀ f : GFaces G (k + 1) → K,
      gDiff K G (k + 1) (hMap (k + 1) f) + hMap k (gDiff K G k f) = f := by
    intro f
    ext a
    simp only [Pi.add_apply]
    by_cases hva : v ∈ a.val
    · let a0 : GFaces G k := ⟨a.val.erase v,
        by rw [Finset.card_erase_of_mem hva, a.prop.1]; omega,
        isClique_subset a.prop.2 (Finset.erase_subset v a.val)⟩
      have hterm2 : hMap k (gDiff K G k f) a =
          signPos K a.val v * ∑ c : GFaces G (k + 1), gBoundary K G k a0 c * f c := by
        simp only [hMap, LinearMap.coe_mk, AddHom.coe_mk, hva, ↓reduceDIte]
        rw [gDiff_apply K G k]
      have hterm1 : gDiff K G (k + 1) (hMap (k + 1) f) a =
          ∑ b : GFaces G (k + 2), gBoundary K G (k + 1) a b * hMap (k + 1) f b := by
        rw [gDiff_apply K G (k + 1)]
      rw [hterm1, hterm2, Finset.mul_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hself : signPos K a.val v * (gBoundary K G k a0 a * f a) = f a := by
        have hins : a.val = insert v a0.val := (Finset.insert_erase hva).symm
        rw [gBoundary_of_insert K G a0 a (Finset.notMem_erase v a.val) hins]
        rw [show signPos K a0.val v = signPos K a.val v from signPos_erase_self K a.val v]
        rw [← mul_assoc, signPos_mul_self, one_mul]
      rw [hself]
      suffices hcancel :
          (∑ b : GFaces G (k + 2), gBoundary K G (k + 1) a b * hMap (k + 1) f b) +
          ∑ c ∈ Finset.univ.erase a, signPos K a.val v * (gBoundary K G k a0 c * f c) = 0 by
        linear_combination hcancel
      let B : Finset (GFaces G (k + 2)) := Finset.univ.filter (fun b => a.val ⊆ b.val)
      let C : Finset (GFaces G (k + 1)) :=
        (Finset.univ.erase a).filter (fun c => a0.val ⊆ c.val)
      have hsumB : ∑ b : GFaces G (k + 2), gBoundary K G (k + 1) a b * hMap (k + 1) f b =
          ∑ b ∈ B, gBoundary K G (k + 1) a b * hMap (k + 1) f b := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        intro b _ hb
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [gBoundary_of_not_subset K G a b hb, zero_mul]
      have hsumC : ∑ c ∈ Finset.univ.erase a, signPos K a.val v * (gBoundary K G k a0 c * f c) =
          ∑ c ∈ C, signPos K a.val v * (gBoundary K G k a0 c * f c) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun c => a0.val ⊆ c.val) (Finset.univ.erase a))]
        intro c hc hnc
        simp only [Finset.mem_filter, hc, true_and] at hnc
        rw [gBoundary_of_not_subset K G a0 c hnc, zero_mul, mul_zero]
      rw [hsumB, hsumC]
      have hbij : ∑ b ∈ B, gBoundary K G (k + 1) a b * hMap (k + 1) f b =
          ∑ c ∈ C, - (signPos K a.val v * (gBoundary K G k a0 c * f c)) := by
        refine Finset.sum_bij (fun b hb => ⟨b.val.erase v, by
          have hab : a.val ⊆ b.val := (Finset.mem_filter.mp hb).2
          have hvb : v ∈ b.val := hab hva
          exact ⟨by rw [Finset.card_erase_of_mem hvb, b.prop.1]; omega,
            isClique_subset b.prop.2 (Finset.erase_subset v b.val)⟩⟩) ?_ ?_ ?_ ?_
        · intro b hb
          have hab : a.val ⊆ b.val := (Finset.mem_filter.mp hb).2
          simp only [C, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro heq
            have : v ∈ b.val.erase v := by
              rw [show b.val.erase v = a.val from congrArg Subtype.val heq]
              exact hva
            exact Finset.notMem_erase v b.val this
          · exact Finset.erase_subset_erase v hab
        · intro b1 hb1 b2 hb2 heq
          have hab1 : a.val ⊆ b1.val := (Finset.mem_filter.mp hb1).2
          have hab2 : a.val ⊆ b2.val := (Finset.mem_filter.mp hb2).2
          have hval : b1.val.erase v = b2.val.erase v := congrArg Subtype.val heq
          apply Subtype.ext
          rw [← Finset.insert_erase (hab1 hva), ← Finset.insert_erase (hab2 hva), hval]
        · intro c hc
          simp only [C, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hc
          rcases hc with ⟨hca, ha0c⟩
          have hvc : v ∉ c.val := by
            intro hvc
            apply hca
            apply Subtype.ext
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              by_cases hxv : x = v
              · rw [hxv]; exact hvc
              · exact ha0c (Finset.mem_erase.mpr ⟨hxv, hx⟩)
            · rw [c.prop.1, a.prop.1]
          let b : GFaces G (k + 2) := ⟨insert v c.val, by
            refine ⟨by rw [Finset.card_insert_of_notMem hvc, c.prop.1], ?_⟩
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact (hxy rfl).elim
            · exact hv y (Ne.symm hxy)
            · exact (hv x hxy).symm
            · exact c.prop.2 hx hy hxy⟩
          refine ⟨b, ?_, ?_⟩
          · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            intro x hx
            by_cases hxv : x = v
            · rw [hxv]; exact Finset.mem_insert_self v c.val
            · exact Finset.mem_insert_of_mem (ha0c (Finset.mem_erase.mpr ⟨hxv, hx⟩))
          · apply Subtype.ext
            exact Finset.erase_insert hvc
        · intro b hb
          have hab : a.val ⊆ b.val := (Finset.mem_filter.mp hb).2
          have hvb : v ∈ b.val := hab hva
          obtain ⟨x, hxa, hbx⟩ := subset_face_exists_insert hab
          have hxv : x ≠ v := fun h => hxa (h ▸ hva)
          have hxa0 : x ∉ a0.val := fun h => hxa (Finset.erase_subset v a.val h)
          have hva0 : v ∉ a0.val := Finset.notMem_erase v a.val
          have ha_eq : a.val = insert v a0.val := (Finset.insert_erase hva).symm
          have hbe_eq : b.val.erase v = insert x a0.val := by
            rw [hbx, Finset.erase_insert_of_ne hxv]
          let b0 : GFaces G (k + 1) := ⟨b.val.erase v,
            by rw [Finset.card_erase_of_mem hvb, b.prop.1]; omega,
            isClique_subset b.prop.2 (Finset.erase_subset v b.val)⟩
          simp only [hMap, LinearMap.coe_mk, AddHom.coe_mk, hvb, ↓reduceDIte]
          rw [gBoundary_of_insert K G a b hxa hbx]
          have hcb : gBoundary K G k a0 b0 = signPos K a0.val x :=
            gBoundary_of_insert K G a0 b0 hxa0 hbe_eq
          change signPos K a.val x * (signPos K b.val v * f b0) =
            -(signPos K a.val v * (gBoundary K G k a0 b0 * f b0))
          rw [hcb]
          have hs1 : signPos K b.val v = signPos K (insert x a0.val) v := by
            rw [← signPos_erase_self K b.val v, hbe_eq]
          have hs2 : signPos K a.val v = signPos K a0.val v :=
            (signPos_erase_self K a.val v).symm
          rw [hs1, hs2, ha_eq]
          have hswap := signPos_swap K a0.val hxv hxa0 hva0
          have hmul : signPos K (insert v a0.val) x * signPos K (insert x a0.val) v =
              - (signPos K a0.val v * signPos K a0.val x) := by
            have hsqA := signPos_mul_self K (insert x a0.val) v
            have hsqv := signPos_mul_self K a0.val v
            linear_combination
              (signPos K (insert x a0.val) v * signPos K a0.val v) * hswap
              - signPos K a0.val x * signPos K a0.val v * hsqA
              - signPos K (insert x a0.val) v * signPos K (insert v a0.val) x * hsqv
          rw [← mul_assoc, ← mul_assoc, hmul]
          ring
      rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
    · have hterm2 : hMap k (gDiff K G k f) a = 0 := by
        simp [hMap, hva]
      rw [hterm2, add_zero, gDiff_apply K G (k + 1)]
      let b0 : GFaces G (k + 2) := ⟨insert v a.val, by
        refine ⟨by rw [Finset.card_insert_of_notMem hva, a.prop.1], ?_⟩
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · exact hv y (Ne.symm hxy)
        · exact (hv x hxy).symm
        · exact a.prop.2 hx hy hxy⟩
      rw [Finset.sum_eq_single b0]
      · have hvb0 : v ∈ b0.val := Finset.mem_insert_self v a.val
        simp only [hMap, LinearMap.coe_mk, AddHom.coe_mk, hvb0, ↓reduceDIte]
        rw [gBoundary_of_insert K G a b0 hva rfl]
        have heq : (⟨b0.val.erase v,
          by rw [Finset.card_erase_of_mem hvb0, b0.prop.1]; omega,
          isClique_subset b0.prop.2 (Finset.erase_subset v b0.val)⟩ :
          GFaces G (k + 1)) = a := Subtype.ext (Finset.erase_insert hva)
        rw [heq]
        have hs : signPos K b0.val v = signPos K a.val v := signPos_insert_self K a.val v
        rw [hs, ← mul_assoc, signPos_mul_self, one_mul]
      · intro b _ hbb0
        by_cases hab : a.val ⊆ b.val
        · by_cases hvb : v ∈ b.val
          · exfalso
            apply hbb0
            apply Subtype.ext
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              by_cases hxv : x = v
              · rw [hxv]; exact Finset.mem_insert_self v a.val
              · obtain ⟨w, hwa, hbw⟩ := subset_face_exists_insert hab
                have hvw : v = w := by
                  rw [hbw, Finset.mem_insert] at hvb
                  exact hvb.resolve_right hva
                rw [hbw, ← hvw] at hx
                exact hx
            · rw [b.prop.1, b0.prop.1]
          · simp [hMap, hvb]
        · rw [gBoundary_of_not_subset K G a b hab, zero_mul]
      · intro h; exact (h (Finset.mem_univ b0)).elim
  intro f hf
  rw [LinearMap.mem_ker] at hf
  refine ⟨hMap (k + 1) f, ?_⟩
  have h := hhom f
  rw [hf, map_zero, add_zero] at h
  exact h

end BaseCasesAndCone

section VertexDeletionAndTwins

lemma signPos_map_subtype (K : Type u) [Field K] {V : Type} [LinearOrder V]
    {p : V → Prop} (s : Finset {x : V // p x}) (x : {x : V // p x}) :
    signPos K (s.map (Function.Embedding.subtype p)) x.1 = signPos K s x := by
  unfold signPos
  congr 1
  have hfilt : (s.map (Function.Embedding.subtype p)).filter (fun w => w < x.1) =
      (s.filter (fun w => w < x)).map (Function.Embedding.subtype p) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
      exact ⟨y, ⟨hy, hlt⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hlt⟩
  rw [hfilt, Finset.card_map]

lemma finrank_eq_finrank_map_add_finrank_inf_ker {K : Type u} [Field K]
    {E F : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F] (f : E →ₗ[K] F) (S : Submodule K E) :
    Module.finrank K ↥(S.map f) + Module.finrank K ↥(S ⊓ f.ker) = Module.finrank K ↥S := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hrk
  have hmap : (f.ker.comap S.subtype).map S.subtype = S ⊓ f.ker := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨y, hy⟩, hyk, rfl⟩
      exact ⟨hy, hyk⟩
    · rintro ⟨hxS, hxk⟩
      exact ⟨⟨x, hxS⟩, hxk, rfl⟩
  have hker : Module.finrank K ↥(f.ker.comap S.subtype) = Module.finrank K ↥(S ⊓ f.ker) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  rw [hker] at hrk
  exact hrk

lemma finrank_map_eq_of_inj {K : Type u} [Field K]
    {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {f : E →ₗ[K] F}
    (hf : Function.Injective f) (S : Submodule K E) :
    Module.finrank K ↥(S.map f) = Module.finrank K ↥S := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (fun x y hxy => Subtype.ext (hf hxy))

lemma finrank_range_prod_conj {K : Type u} [Field K]
    {A B A1 B1 A2 B2 : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup A1] [Module K A1] [AddCommGroup B1] [Module K B1] [FiniteDimensional K B1]
    [AddCommGroup A2] [Module K A2] [AddCommGroup B2] [Module K B2] [FiniteDimensional K B2]
    (f : A →ₗ[K] B) (f1 : A1 →ₗ[K] B1) (f2 : A2 →ₗ[K] B2)
    (eA : (A1 × A2) ≃ₗ[K] A) (eB : (B1 × B2) ≃ₗ[K] B)
    (hcomm : f.comp eA.toLinearMap = eB.toLinearMap.comp (f1.prodMap f2)) :
    Module.finrank K ↥f.range =
      Module.finrank K ↥f1.range + Module.finrank K ↥f2.range := by
  have hr1 : (f.comp eA.toLinearMap).range = f.range := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hr2 : (eB.toLinearMap.comp (f1.prodMap f2)).range =
      (f1.prodMap f2).range.map eB.toLinearMap := by
    rw [LinearMap.range_comp]
  rw [← hr1, hcomm, hr2, finrank_map_eq_of_inj eB.injective, LinearMap.range_prodMap]
  let eqv : ↥(f1.range.prod f2.range) ≃ₗ[K] (↥f1.range × ↥f2.range) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearEquiv.finrank_eq eqv, Module.finrank_prod]

private noncomputable def delInclFace {V : Type} (G : SimpleGraph V) (v : V) (m : ℕ)
    (a : GFaces (G.induce {x : V | x ≠ v}) m) : GFaces G m :=
  ⟨a.val.map (Function.Embedding.subtype _),
    by rw [Finset.card_map, a.prop.1],
    by
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coe_subtype] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      have hne : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
      exact a.prop.2 hx' hy' hne⟩

private noncomputable def delToFace {V : Type} (G : SimpleGraph V) (v : V) (m : ℕ)
    (a : GFaces G m) (hv : v ∉ a.val) : GFaces (G.induce {x : V | x ≠ v}) m := by
  classical
  refine ⟨a.val.subtype (fun x => x ≠ v), ?_, ?_⟩
  · rw [Finset.card_subtype]
    have hfilt : a.val.filter (fun x => x ≠ v) = a.val := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx hxv
      exact hv (hxv ▸ hx)
    rw [hfilt, a.prop.1]
  · intro x hx y hy hxy
    have hx' : x.1 ∈ (a.val : Set V) := (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))
    have hy' : y.1 ∈ (a.val : Set V) := (Finset.mem_subtype.mp (Finset.mem_coe.mp hy))
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    exact a.prop.2 hx' hy' hne

private lemma delInclFace_notMem {V : Type} (G : SimpleGraph V) (v : V) (m : ℕ)
    (a : GFaces (G.induce {x : V | x ≠ v}) m) :
    v ∉ (delInclFace G v m a).val := by
  intro hv
  simp only [delInclFace, Finset.mem_map, Function.Embedding.coe_subtype] at hv
  rcases hv with ⟨⟨x, hxv⟩, _, hx⟩
  exact hxv hx

private lemma delToFace_delInclFace {V : Type} (G : SimpleGraph V) (v : V) (m : ℕ)
    (a : GFaces (G.induce {x : V | x ≠ v}) m) :
    delToFace G v m (delInclFace G v m a) (delInclFace_notMem G v m a) = a := by
  apply Subtype.ext
  ext x
  have hxv : x.1 ≠ v := x.2
  simp [delToFace, delInclFace, hxv]

private lemma delInclFace_delToFace {V : Type} (G : SimpleGraph V) (v : V) (m : ℕ)
    (a : GFaces G m) (hv : v ∉ a.val) :
    delInclFace G v m (delToFace G v m a hv) = a := by
  apply Subtype.ext
  ext x
  simp only [delInclFace, delToFace, Finset.mem_map, Finset.mem_subtype,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
  · intro hx
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    exact ⟨⟨x, hxv⟩, hx, rfl⟩

private lemma gBoundary_delInclFace (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) {m : ℕ}
    (a : GFaces (G.induce {x : V | x ≠ v}) m)
    (b : GFaces (G.induce {x : V | x ≠ v}) (m + 1)) :
    gBoundary K G m (delInclFace G v m a) (delInclFace G v (m + 1) b) =
      gBoundary K (G.induce {x : V | x ≠ v}) m a b := by
  by_cases hsub : a.val ⊆ b.val
  · obtain ⟨x, hxa, hbx⟩ := subset_face_exists_insert hsub
    have hx' : x.1 ∉ (delInclFace G v m a).val := by
      simp [delInclFace, hxa]
    have hb' : (delInclFace G v (m + 1) b).val = insert x.1 (delInclFace G v m a).val := by
      change b.val.map (Function.Embedding.subtype _) =
        insert x.1 (a.val.map (Function.Embedding.subtype _))
      rw [hbx, Finset.map_insert]
      rfl
    rw [gBoundary_of_insert K G _ _ hx' hb', gBoundary_of_insert K _ a b hxa hbx]
    exact signPos_map_subtype K a.val x
  · have hnsub : ¬ (delInclFace G v m a).val ⊆ (delInclFace G v (m + 1) b).val := by
      intro h
      apply hsub
      intro x hx
      have hxv : x.1 ≠ v := x.2
      have h1 : x.1 ∈ (delInclFace G v (m + 1) b).val := h (by simp [delInclFace, hx, hxv])
      have h2 := h1
      simp only [delInclFace, Finset.mem_map, Function.Embedding.coe_subtype] at h2
      rcases h2 with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    rw [gBoundary_of_not_subset K G _ _ hnsub, gBoundary_of_not_subset K _ a b hsub]

private noncomputable def linkInsertFace {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (v w : V) (hw : ∀ x, G.Adj w x ↔ G.Adj v x) (m : ℕ)
    (τ : GFaces (G.induce {x : V | G.Adj v x}) m) : GFaces G (m + 1) :=
  ⟨insert w (τ.val.map (Function.Embedding.subtype _)),
    by
      have hwn : w ∉ τ.val.map (Function.Embedding.subtype _) := by
        intro hmem
        simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hmem
        rcases hmem with ⟨⟨x, hx⟩, _, hxw⟩
        subst hxw
        exact G.loopless.irrefl x ((hw x).mpr hx)
      rw [Finset.card_insert_of_notMem hwn, Finset.card_map, τ.prop.1],
    by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, Function.Embedding.coe_subtype] at hx hy
      rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
      · exact (hxy rfl).elim
      · exact (hw y'.1).mpr y'.2
      · exact ((hw x'.1).mpr x'.2).symm
      · exact τ.prop.2 hx' hy' (fun h => hxy (congrArg Subtype.val h))⟩

private noncomputable def eraseToLinkFace {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (v w : V) (hw : ∀ x, G.Adj w x ↔ G.Adj v x) (m : ℕ)
    (b : GFaces G (m + 1)) (hwb : w ∈ b.val) : GFaces (G.induce {x : V | G.Adj v x}) m := by
  classical
  refine ⟨(b.val.erase w).subtype (fun x => G.Adj v x), ?_, ?_⟩
  · rw [Finset.card_subtype]
    have hfilt : (b.val.erase w).filter (fun x => G.Adj v x) = b.val.erase w := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, and_iff_left_iff_imp]
      rintro ⟨hxw, hxb⟩
      exact (hw x).mp (b.prop.2 hwb hxb (Ne.symm hxw))
    rw [hfilt, Finset.card_erase_of_mem hwb, b.prop.1]
    omega
  · intro x hx y hy hxy
    have hx' : x.1 ∈ (b.val : Set V) :=
      Finset.erase_subset w b.val (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))
    have hy' : y.1 ∈ (b.val : Set V) :=
      Finset.erase_subset w b.val (Finset.mem_subtype.mp (Finset.mem_coe.mp hy))
    exact b.prop.2 hx' hy' (fun h => hxy (Subtype.ext h))

private lemma linkInsertFace_mem {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (v w : V) (hw : ∀ x, G.Adj w x ↔ G.Adj v x) (m : ℕ)
    (τ : GFaces (G.induce {x : V | G.Adj v x}) m) :
    w ∈ (linkInsertFace G v w hw m τ).val :=
  Finset.mem_insert_self w _

private lemma eraseToLinkFace_linkInsertFace {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (v w : V) (hw : ∀ x, G.Adj w x ↔ G.Adj v x) (m : ℕ)
    (τ : GFaces (G.induce {x : V | G.Adj v x}) m) :
    eraseToLinkFace G v w hw m (linkInsertFace G v w hw m τ)
      (linkInsertFace_mem G v w hw m τ) = τ := by
  apply Subtype.ext
  ext x
  simp only [eraseToLinkFace, linkInsertFace, Finset.mem_subtype, Finset.mem_erase,
    Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨hne, rfl | ⟨y, hy, hyx⟩⟩
    · exact (hne rfl).elim
    · rwa [Subtype.ext hyx.symm]
  · intro hx
    refine ⟨?_, Or.inr ⟨x, hx, rfl⟩⟩
    intro hxw
    have h1 : G.Adj w x.1 := (hw x.1).mpr x.2
    rw [hxw] at h1
    exact G.loopless.irrefl w h1

private lemma linkInsertFace_eraseToLinkFace {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (v w : V) (hw : ∀ x, G.Adj w x ↔ G.Adj v x) (m : ℕ)
    (b : GFaces G (m + 1)) (hwb : w ∈ b.val) :
    linkInsertFace G v w hw m (eraseToLinkFace G v w hw m b hwb) = b := by
  apply Subtype.ext
  ext x
  simp only [linkInsertFace, eraseToLinkFace, Finset.mem_insert, Finset.mem_map,
    Finset.mem_subtype, Finset.mem_erase, Function.Embedding.coe_subtype]
  constructor
  · rintro (rfl | ⟨y, ⟨_, hyb⟩, rfl⟩)
    · exact hwb
    · exact hyb
  · intro hxb
    by_cases hxw : x = w
    · exact Or.inl hxw
    · exact Or.inr ⟨⟨x, (hw x).mp (b.prop.2 hwb hxb (Ne.symm hxw))⟩, ⟨hxw, hxb⟩, rfl⟩

private noncomputable def iDelMap (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ) :
    (GFaces (G.induce {x : V | x ≠ v}) (m + 1) → K) →ₗ[K] (GFaces G (m + 1) → K) :=
  { toFun := fun f b =>
      if hv : v ∈ b.val then 0 else f (delToFace G v (m + 1) b hv)
    map_add' := fun f g => by
      ext b; by_cases hv : v ∈ b.val <;> simp [hv]
    map_smul' := fun c f => by
      ext b; by_cases hv : v ∈ b.val <;> simp [hv] }

private noncomputable def rDelMap (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ) :
    (GFaces G (m + 1) → K) →ₗ[K] (GFaces (G.induce {x : V | x ≠ v}) (m + 1) → K) :=
  { toFun := fun f a => f (delInclFace G v (m + 1) a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private noncomputable def pLinkMap (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ) :
    (GFaces G (m + 1) → K) →ₗ[K] (GFaces (G.induce {x : V | G.Adj v x}) m → K) :=
  { toFun := fun f τ =>
      signPos K (linkInsertFace G v v (fun _ => Iff.rfl) m τ).val v *
        f (linkInsertFace G v v (fun _ => Iff.rfl) m τ)
    map_add' := fun f g => by ext τ; simp [mul_add]
    map_smul' := fun c f => by ext τ; simp; ring }

private noncomputable def sLinkMap (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v w : V) (hw : ∀ x, G.Adj w x ↔ G.Adj v x) (m : ℕ) :
    (GFaces (G.induce {x : V | G.Adj v x}) m → K) →ₗ[K] (GFaces G (m + 1) → K) :=
  { toFun := fun g b =>
      if hwb : w ∈ b.val then
        signPos K b.val w * g (eraseToLinkFace G v w hw m b hwb)
      else 0
    map_add' := fun f g => by
      ext b; by_cases hwb : w ∈ b.val <;> simp [hwb, mul_add]
    map_smul' := fun c f => by
      ext b; by_cases hwb : w ∈ b.val <;> simp [hwb]; ring }

private lemma rDelMap_comp_iDelMap (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ)
    (f : GFaces (G.induce {x : V | x ≠ v}) (m + 1) → K) :
    rDelMap K G v m (iDelMap K G v m f) = f := by
  ext a
  simp only [rDelMap, iDelMap, LinearMap.coe_mk, AddHom.coe_mk,
    delInclFace_notMem, ↓reduceDIte, delToFace_delInclFace]

private lemma iDelMap_injective (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ) :
    Function.Injective (iDelMap K G v m) := by
  intro f g hfg
  have h := congrArg (rDelMap K G v m) hfg
  rwa [rDelMap_comp_iDelMap, rDelMap_comp_iDelMap] at h

private lemma pLinkMap_sLinkMap_self (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ)
    (g : GFaces (G.induce {x : V | G.Adj v x}) m → K) :
    pLinkMap K G v m (sLinkMap K G v v (fun _ => Iff.rfl) m g) = g := by
  ext τ
  simp only [pLinkMap, sLinkMap, LinearMap.coe_mk, AddHom.coe_mk,
    linkInsertFace_mem, ↓reduceDIte, eraseToLinkFace_linkInsertFace]
  rw [← mul_assoc, signPos_mul_self, one_mul]

private lemma pLinkMap_surjective (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ) :
    Function.Surjective (pLinkMap K G v m) :=
  fun g => ⟨sLinkMap K G v v (fun _ => Iff.rfl) m g, pLinkMap_sLinkMap_self K G v m g⟩

private lemma pLinkMap_comp_iDelMap (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ)
    (f : GFaces (G.induce {x : V | x ≠ v}) (m + 1) → K) :
    pLinkMap K G v m (iDelMap K G v m f) = 0 := by
  ext τ
  have hmem : v ∈ (linkInsertFace G v v (fun _ => Iff.rfl) m τ).val :=
    linkInsertFace_mem G v v (fun _ => Iff.rfl) m τ
  simp [pLinkMap, iDelMap, hmem]

private lemma iDelMap_rDelMap_of_pLinkMap_eq_zero (K : Type u) [Field K] {V : Type}
    [LinearOrder V] (G : SimpleGraph V) (v : V) (m : ℕ)
    {f : GFaces G (m + 1) → K} (hf : pLinkMap K G v m f = 0) :
    iDelMap K G v m (rDelMap K G v m f) = f := by
  ext b
  by_cases hvb : v ∈ b.val
  · simp only [iDelMap, LinearMap.coe_mk, AddHom.coe_mk, hvb, ↓reduceDIte]
    have h0 := congrFun hf (eraseToLinkFace G v v (fun _ => Iff.rfl) m b hvb)
    simp only [pLinkMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      linkInsertFace_eraseToLinkFace] at h0
    have hmul := congrArg (fun t => signPos K b.val v * t) h0
    rw [← mul_assoc, signPos_mul_self, one_mul, mul_zero] at hmul
    exact hmul.symm
  · simp only [iDelMap, rDelMap, LinearMap.coe_mk, AddHom.coe_mk, hvb, ↓reduceDIte,
      delInclFace_delToFace]

private lemma ker_pLinkMap_eq_range_iDelMap (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ) :
    (pLinkMap K G v m).ker = (iDelMap K G v m).range := by
  ext f
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hf
    exact ⟨rDelMap K G v m f, iDelMap_rDelMap_of_pLinkMap_eq_zero K G v m hf⟩
  · rintro ⟨g, rfl⟩
    exact pLinkMap_comp_iDelMap K G v m g

private lemma gDiff_comp_iDelMap (K : Type u) [Field K] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (v : V) [Fintype ({x : V | x ≠ v} : Set V)] (m : ℕ) :
    (gDiff K G (m + 1)).comp (iDelMap K G v (m + 1)) =
      (iDelMap K G v m).comp (gDiff K (G.induce {x : V | x ≠ v}) (m + 1)) := by
  classical
  have : Fintype (GFaces G (m + 2)) := Fintype.ofFinite _
  have : Fintype (GFaces (G.induce {x : V | x ≠ v}) (m + 2)) := Fintype.ofFinite _
  apply LinearMap.ext
  intro f
  ext a
  simp only [LinearMap.comp_apply]
  rw [gDiff_apply K G (m + 1)]
  by_cases hva : v ∈ a.val
  · simp only [iDelMap, LinearMap.coe_mk, AddHom.coe_mk, hva, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a.val ⊆ b.val
    · have hvb : v ∈ b.val := hab hva
      simp [hvb]
    · rw [gBoundary_of_not_subset K G a b hab, zero_mul]
  · simp only [iDelMap, LinearMap.coe_mk, AddHom.coe_mk, hva, ↓reduceDIte]
    rw [gDiff_apply K (G.induce {x : V | x ≠ v}) (m + 1)]
    let B : Finset (GFaces G (m + 2)) := Finset.univ.filter (fun b => v ∉ b.val)
    have hsumB :
        ∑ b : GFaces G (m + 2), gBoundary K G (m + 1) a b *
          (if hv : v ∈ b.val then 0 else f (delToFace G v (m + 2) b hv)) =
        ∑ b ∈ B, gBoundary K G (m + 1) a b *
          (if hv : v ∈ b.val then 0 else f (delToFace G v (m + 2) b hv)) := by
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      intro b _ hb
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
      simp [hb]
    rw [hsumB]
    symm
    refine Finset.sum_bij (fun b' _ => delInclFace G v (m + 2) b') ?_ ?_ ?_ ?_
    · intro b' _
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact delInclFace_notMem G v (m + 2) b'
    · intro b1 _ b2 _ heq
      have : delToFace G v (m + 2) (delInclFace G v (m + 2) b1) (delInclFace_notMem G v (m + 2) b1) =
          delToFace G v (m + 2) (delInclFace G v (m + 2) b2) (delInclFace_notMem G v (m + 2) b2) := by
        congr 1
      rwa [delToFace_delInclFace, delToFace_delInclFace] at this
    · intro b hb
      have hvb : v ∉ b.val := (Finset.mem_filter.mp hb).2
      exact ⟨delToFace G v (m + 2) b hvb, Finset.mem_univ _, delInclFace_delToFace G v (m + 2) b hvb⟩
    · intro b' _
      simp only [delInclFace_notMem, ↓reduceDIte, delToFace_delInclFace]
      conv_rhs => rw [← delInclFace_delToFace G v (m + 1) a hva]
      rw [gBoundary_delInclFace]

private lemma pLinkMap_comp_gDiff (K : Type u) [Field K] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (v : V) [Fintype ({x : V | G.Adj v x} : Set V)] (m : ℕ) :
    (pLinkMap K G v m).comp (gDiff K G (m + 1)) =
      - ((gDiff K (G.induce {x : V | G.Adj v x}) m).comp (pLinkMap K G v (m + 1))) := by
  classical
  have : Fintype (GFaces G (m + 2)) := Fintype.ofFinite _
  have : Fintype (GFaces (G.induce {x : V | G.Adj v x}) (m + 1)) := Fintype.ofFinite _
  apply LinearMap.ext
  intro f
  ext τ
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply]
  let a := linkInsertFace G v v (fun _ => Iff.rfl) m τ
  simp only [pLinkMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [gDiff_apply K G (m + 1), gDiff_apply K (G.induce {x : V | G.Adj v x}) m]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  let B : Finset (GFaces G (m + 2)) := Finset.univ.filter (fun b => a.val ⊆ b.val)
  let R : Finset (GFaces (G.induce {x : V | G.Adj v x}) (m + 1)) :=
    Finset.univ.filter (fun ρ => τ.val ⊆ ρ.val)
  have hsumB :
      ∑ b : GFaces G (m + 2), signPos K a.val v * (gBoundary K G (m + 1) a b * f b) =
      ∑ b ∈ B, signPos K a.val v * (gBoundary K G (m + 1) a b * f b) := by
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    intro b _ hb
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [gBoundary_of_not_subset K G a b hb, zero_mul, mul_zero]
  have hsumR :
      ∑ ρ : GFaces (G.induce {x : V | G.Adj v x}) (m + 1),
        -(gBoundary K (G.induce {x : V | G.Adj v x}) m τ ρ *
          (signPos K (linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ).val v *
            f (linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ))) =
      ∑ ρ ∈ R,
        -(gBoundary K (G.induce {x : V | G.Adj v x}) m τ ρ *
          (signPos K (linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ).val v *
            f (linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ))) := by
    rw [← Finset.sum_subset (Finset.subset_univ R)]
    intro ρ _ hρ
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    rw [gBoundary_of_not_subset K _ τ ρ hρ, zero_mul, neg_zero]
  rw [hsumB, hsumR]
  symm
  refine Finset.sum_bij (fun ρ _ => linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    have hsub : τ.val ⊆ ρ.val := (Finset.mem_filter.mp hρ).2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx
    simp only [a, linkInsertFace, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coe_subtype] at hx ⊢
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hsub hy, rfl⟩
  · intro ρ1 _ ρ2 _ heq
    have : eraseToLinkFace G v v (fun _ => Iff.rfl) (m + 1)
        (linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ1)
        (linkInsertFace_mem G v v (fun _ => Iff.rfl) (m + 1) ρ1) =
        eraseToLinkFace G v v (fun _ => Iff.rfl) (m + 1)
        (linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ2)
        (linkInsertFace_mem G v v (fun _ => Iff.rfl) (m + 1) ρ2) := by
      congr 1
    rwa [eraseToLinkFace_linkInsertFace, eraseToLinkFace_linkInsertFace] at this
  · intro b hb
    have hab : a.val ⊆ b.val := (Finset.mem_filter.mp hb).2
    have hvb : v ∈ b.val := hab (linkInsertFace_mem G v v (fun _ => Iff.rfl) m τ)
    refine ⟨eraseToLinkFace G v v (fun _ => Iff.rfl) (m + 1) b hvb, ?_,
      linkInsertFace_eraseToLinkFace G v v (fun _ => Iff.rfl) (m + 1) b hvb⟩
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    simp only [eraseToLinkFace, Finset.mem_subtype, Finset.mem_erase]
    refine ⟨(G.ne_of_adj y.2).symm, hab ?_⟩
    simp only [a, linkInsertFace, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coe_subtype]
    exact Or.inr ⟨y, hy, rfl⟩
  · intro ρ hρ
    have hsub : τ.val ⊆ ρ.val := (Finset.mem_filter.mp hρ).2
    obtain ⟨x, hxτ, hρx⟩ := subset_face_exists_insert hsub
    let s : Finset V := τ.val.map (Function.Embedding.subtype _)
    have hvs : v ∉ s := by
      intro hv
      simp only [s, Finset.mem_map, Function.Embedding.coe_subtype] at hv
      rcases hv with ⟨⟨y, hy⟩, _, hyv⟩
      have h1 : G.Adj v y := hy
      change y = v at hyv
      rw [hyv] at h1
      exact G.loopless.irrefl v h1
    have hxs : x.1 ∉ s := by
      intro hx
      simp only [s, Finset.mem_map, Function.Embedding.coe_subtype] at hx
      rcases hx with ⟨y, hy, hyx⟩
      exact hxτ (Subtype.ext hyx ▸ hy)
    have hxv : x.1 ≠ v := (G.ne_of_adj x.2).symm
    have hxa : x.1 ∉ a.val := by
      simp only [a, linkInsertFace, Finset.mem_insert, not_or]
      exact ⟨hxv, hxs⟩
    have hρ_val : (linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ).val = insert x.1 a.val := by
      change insert v (ρ.val.map (Function.Embedding.subtype _)) = insert x.1 (insert v s)
      rw [hρx, Finset.map_insert, Finset.insert_comm]
      rfl
    rw [gBoundary_of_insert K _ τ ρ hxτ hρx]
    rw [gBoundary_of_insert K G a _ hxa hρ_val]
    have hs1 : signPos K τ.val x = signPos K s x.1 := (signPos_map_subtype K τ.val x).symm
    have hs2 : signPos K (linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ).val v =
        signPos K (insert x.1 s) v := by
      rw [hρ_val]
      change signPos K (insert x.1 (insert v s)) v = signPos K (insert x.1 s) v
      rw [Finset.insert_comm, signPos_insert_self]
    have hs3 : signPos K a.val v = signPos K s v := signPos_insert_self K s v
    have hs4 : signPos K a.val x.1 = signPos K (insert v s) x.1 := rfl
    rw [hs1, hs2, hs3, hs4]
    have hswap := signPos_swap K s hxv hxs hvs
    linear_combination - hswap * f (linkInsertFace G v v (fun _ => Iff.rfl) (m + 1) ρ)

lemma gBetti_le_del_add_link (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (v : V)
    [Fintype ({x : V | x ≠ v} : Set V)] [Fintype ({x : V | G.Adj v x} : Set V)] (m : ℕ) :
    gBetti K G (m + 1) ≤
      gBetti K (G.induce {x : V | x ≠ v}) (m + 1) +
      gBetti K (G.induce {x : V | G.Adj v x}) m := by
  classical
  have : Fintype (GFaces G (m + 2)) := Fintype.ofFinite _
  have : Fintype (GFaces (G.induce {x : V | x ≠ v}) (m + 2)) := Fintype.ofFinite _
  have : Fintype (GFaces (G.induce {x : V | G.Adj v x}) (m + 1)) := Fintype.ofFinite _
  let G' := G.induce {x : V | x ≠ v}
  let L := G.induce {x : V | G.Adj v x}
  let ZG := (gDiff K G (m + 1)).ker
  let BG := (gDiff K G (m + 1 + 1)).range
  let ZG' := (gDiff K G' (m + 1)).ker
  let BG' := (gDiff K G' (m + 1 + 1)).range
  let ZL := (gDiff K L m).ker
  let BL := (gDiff K L (m + 1)).range
  let p := pLinkMap K G v (m + 1)
  let i := iDelMap K G v (m + 1)
  have hBG_le : Module.finrank K ↥BG ≤ Module.finrank K ↥ZG :=
    Submodule.finrank_mono (gDiff_range_le_ker K G (m + 1))
  have hBG'_le : Module.finrank K ↥BG' ≤ Module.finrank K ↥ZG' :=
    Submodule.finrank_mono (gDiff_range_le_ker K G' (m + 1))
  have hBL_le : Module.finrank K ↥BL ≤ Module.finrank K ↥ZL :=
    Submodule.finrank_mono (gDiff_range_le_ker K L m)
  -- 1. Rank-nullity on ZG
  have hZG_rk := finrank_eq_finrank_map_add_finrank_inf_ker p ZG
  have hZG_map_le : ZG.map p ≤ ZL := by
    rintro _ ⟨z, hz, rfl⟩
    change gDiff K G (m + 1) z = 0 at hz
    change gDiff K L m (p z) = 0
    have hcomm := LinearMap.congr_fun (pLinkMap_comp_gDiff K G v m) z
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, hz, map_zero] at hcomm
    exact neg_eq_zero.mp hcomm.symm
  have hZG_inf : ZG ⊓ p.ker = ZG'.map i := by
    rw [show p.ker = i.range from ker_pLinkMap_eq_range_iDelMap K G v (m + 1)]
    ext z
    simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨hz, x, rfl⟩
      refine ⟨x, ?_, rfl⟩
      change gDiff K G (m + 1) (iDelMap K G v (m + 1) x) = 0 at hz
      change gDiff K G' (m + 1) x = 0
      have hcomm := LinearMap.congr_fun (gDiff_comp_iDelMap K G v m) x
      simp only [LinearMap.comp_apply, hz] at hcomm
      exact iDelMap_injective K G v m (by rw [← hcomm, map_zero])
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, x, rfl⟩
      change gDiff K G' (m + 1) x = 0 at hx
      change gDiff K G (m + 1) (iDelMap K G v (m + 1) x) = 0
      have hcomm := LinearMap.congr_fun (gDiff_comp_iDelMap K G v m) x
      simp only [LinearMap.comp_apply] at hcomm
      rw [show gDiff K (G.induce {x : V | x ≠ v}) (m + 1) x = 0 from hx, map_zero] at hcomm
      exact hcomm
  have hZG_le : Module.finrank K ↥ZG ≤ Module.finrank K ↥ZL + Module.finrank K ↥ZG' := by
    have h1 : Module.finrank K ↥(ZG.map p) ≤ Module.finrank K ↥ZL :=
      Submodule.finrank_mono hZG_map_le
    have h2 : Module.finrank K ↥(ZG ⊓ p.ker) = Module.finrank K ↥ZG' := by
      rw [hZG_inf, finrank_map_eq_of_inj (iDelMap_injective K G v (m + 1))]
    omega
  -- 2. Rank-nullity on BG
  have hBG_rk := finrank_eq_finrank_map_add_finrank_inf_ker p BG
  have hBG_map_eq : BG.map p = BL := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range, BG, BL]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨- pLinkMap K G v (m + 2) y, ?_⟩
      have hcomm := LinearMap.congr_fun (pLinkMap_comp_gDiff K G v (m + 1)) y
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hcomm
      rw [map_neg, ← hcomm]
    · rintro ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := pLinkMap_surjective K G v (m + 2) (-u)
      refine ⟨gDiff K G (m + 1 + 1) y, ⟨y, rfl⟩, ?_⟩
      have hcomm := LinearMap.congr_fun (pLinkMap_comp_gDiff K G v (m + 1)) y
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, hy, map_neg, neg_neg] at hcomm
      exact hcomm
  have hBG'_map_le : BG'.map i ≤ BG ⊓ p.ker := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨iDelMap K G v (m + 2) y, ?_⟩
      exact LinearMap.congr_fun (gDiff_comp_iDelMap K G v (m + 1)) y
    · change p (i (gDiff K G' (m + 1 + 1) y)) = 0
      exact pLinkMap_comp_iDelMap K G v (m + 1) _
  have hBG_ge : Module.finrank K ↥BL + Module.finrank K ↥BG' ≤ Module.finrank K ↥BG := by
    have h1 : Module.finrank K ↥(BG.map p) = Module.finrank K ↥BL := by rw [hBG_map_eq]
    have h2 : Module.finrank K ↥BG' ≤ Module.finrank K ↥(BG ⊓ p.ker) := by
      rw [← finrank_map_eq_of_inj (iDelMap_injective K G v (m + 1))]
      exact Submodule.finrank_mono hBG'_map_le
    omega
  rw [gBetti_eq_finrank_ker_sub_range, gBetti_eq_finrank_ker_sub_range,
    gBetti_eq_finrank_ker_sub_range]
  change Module.finrank K ↥ZG - Module.finrank K ↥BG ≤
    (Module.finrank K ↥ZG' - Module.finrank K ↥BG') +
    (Module.finrank K ↥ZL - Module.finrank K ↥BL)
  omega

private noncomputable def inclLinkInG (K : Type u) [Field K] {V : Type} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (m : ℕ)
    (g : GFaces (G.induce {x : V | G.Adj v x}) (m + 1) → K)
    (a : GFaces G (m + 1)) : K := by
  classical
  exact if ha : ∀ x ∈ a.val, G.Adj v x then
    g ⟨a.val.subtype (fun x => G.Adj v x),
      by
        rw [Finset.card_subtype]
        have hfilt : a.val.filter (fun x => G.Adj v x) = a.val := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact ha x
        rw [hfilt, a.prop.1],
      by
        intro x hx y hy hxy
        exact a.prop.2 (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))
          (Finset.mem_subtype.mp (Finset.mem_coe.mp hy)) (fun h => hxy (Subtype.ext h))⟩
  else 0

private lemma gDiff_sLinkMap (K : Type u) [Field K] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (v w : V) (hw : ∀ x, G.Adj w x ↔ G.Adj v x)
    [Fintype ({x : V | G.Adj v x} : Set V)] (m : ℕ)
    (g : GFaces (G.induce {x : V | G.Adj v x}) (m + 1) → K) :
    gDiff K G (m + 1) (sLinkMap K G v w hw (m + 1) g) =
      inclLinkInG K G v m g -
        sLinkMap K G v w hw m (gDiff K (G.induce {x : V | G.Adj v x}) m g) := by
  classical
  have : Fintype (GFaces G (m + 2)) := Fintype.ofFinite _
  have : Fintype (GFaces (G.induce {x : V | G.Adj v x}) (m + 1)) := Fintype.ofFinite _
  ext a
  simp only [Pi.sub_apply]
  rw [gDiff_apply K G (m + 1)]
  by_cases hwa : w ∈ a.val
  · have hnotall : ¬ ∀ x ∈ a.val, G.Adj v x := fun h =>
      G.loopless.irrefl w ((hw w).mpr (h w hwa))
    have hincl0 : inclLinkInG K G v m g a = 0 := by
      unfold inclLinkInG; simp [hnotall]
    rw [hincl0, zero_sub]
    let τ := eraseToLinkFace G v w hw m a hwa
    have ha_eq : a = linkInsertFace G v w hw m τ :=
      (linkInsertFace_eraseToLinkFace G v w hw m a hwa).symm
    simp only [sLinkMap, LinearMap.coe_mk, AddHom.coe_mk, hwa, ↓reduceDIte]
    rw [gDiff_apply K (G.induce {x : V | G.Adj v x}) m, Finset.mul_sum, ← Finset.sum_neg_distrib]
    let B : Finset (GFaces G (m + 2)) := Finset.univ.filter (fun b => a.val ⊆ b.val)
    let R : Finset (GFaces (G.induce {x : V | G.Adj v x}) (m + 1)) :=
      Finset.univ.filter (fun ρ => τ.val ⊆ ρ.val)
    have hsumB :
        ∑ b : GFaces G (m + 2), gBoundary K G (m + 1) a b *
          (if hwb : w ∈ b.val then signPos K b.val w * g (eraseToLinkFace G v w hw (m + 1) b hwb)
            else 0) =
        ∑ b ∈ B, gBoundary K G (m + 1) a b *
          (if hwb : w ∈ b.val then signPos K b.val w * g (eraseToLinkFace G v w hw (m + 1) b hwb)
            else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      intro b _ hb
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [gBoundary_of_not_subset K G a b hb, zero_mul]
    have hsumR :
        ∑ ρ : GFaces (G.induce {x : V | G.Adj v x}) (m + 1),
          -(signPos K a.val w * (gBoundary K (G.induce {x : V | G.Adj v x}) m τ ρ * g ρ)) =
        ∑ ρ ∈ R,
          -(signPos K a.val w * (gBoundary K (G.induce {x : V | G.Adj v x}) m τ ρ * g ρ)) := by
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      intro ρ _ hρ
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      rw [gBoundary_of_not_subset K _ τ ρ hρ, zero_mul, mul_zero, neg_zero]
    rw [hsumB, hsumR]
    symm
    refine Finset.sum_bij (fun ρ _ => linkInsertFace G v w hw (m + 1) ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      have hsub : τ.val ⊆ ρ.val := (Finset.mem_filter.mp hρ).2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      rw [ha_eq] at hx
      simp only [linkInsertFace, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coe_subtype] at hx ⊢
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, hsub hy, rfl⟩
    · intro ρ1 _ ρ2 _ heq
      have : eraseToLinkFace G v w hw (m + 1)
          (linkInsertFace G v w hw (m + 1) ρ1)
          (linkInsertFace_mem G v w hw (m + 1) ρ1) =
          eraseToLinkFace G v w hw (m + 1)
          (linkInsertFace G v w hw (m + 1) ρ2)
          (linkInsertFace_mem G v w hw (m + 1) ρ2) := by
        congr 1
      rwa [eraseToLinkFace_linkInsertFace, eraseToLinkFace_linkInsertFace] at this
    · intro b hb
      have hab : a.val ⊆ b.val := (Finset.mem_filter.mp hb).2
      have hwb : w ∈ b.val := hab hwa
      refine ⟨eraseToLinkFace G v w hw (m + 1) b hwb, ?_,
        linkInsertFace_eraseToLinkFace G v w hw (m + 1) b hwb⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy
      simp only [eraseToLinkFace, Finset.mem_subtype, Finset.mem_erase]
      refine ⟨(G.ne_of_adj ((hw y.1).mpr y.2)).symm, hab ?_⟩
      rw [ha_eq]
      simp only [linkInsertFace, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coe_subtype]
      exact Or.inr ⟨y, hy, rfl⟩
    · intro ρ hρ
      have hsub : τ.val ⊆ ρ.val := (Finset.mem_filter.mp hρ).2
      obtain ⟨x, hxτ, hρx⟩ := subset_face_exists_insert hsub
      let s : Finset V := τ.val.map (Function.Embedding.subtype _)
      have hws : w ∉ s := by
        intro hmem
        simp only [s, Finset.mem_map, Function.Embedding.coe_subtype] at hmem
        rcases hmem with ⟨⟨y, hy⟩, _, hyw⟩
        have h1 : G.Adj w y := (hw y).mpr hy
        change y = w at hyw
        rw [hyw] at h1
        exact G.loopless.irrefl w h1
      have hxs : x.1 ∉ s := by
        intro hx
        simp only [s, Finset.mem_map, Function.Embedding.coe_subtype] at hx
        rcases hx with ⟨y, hy, hyx⟩
        exact hxτ (Subtype.ext hyx ▸ hy)
      have hxw : x.1 ≠ w := (G.ne_of_adj ((hw x.1).mpr x.2)).symm
      have ha_val : a.val = insert w s := congrArg Subtype.val ha_eq
      have hxa : x.1 ∉ a.val := by
        rw [ha_val, Finset.mem_insert, not_or]
        exact ⟨hxw, hxs⟩
      have hρ_val : (linkInsertFace G v w hw (m + 1) ρ).val = insert x.1 a.val := by
        rw [ha_val]
        change insert w (ρ.val.map (Function.Embedding.subtype _)) = insert x.1 (insert w s)
        rw [hρx, Finset.map_insert, Finset.insert_comm]
        rfl
      simp only [linkInsertFace_mem, ↓reduceDIte, eraseToLinkFace_linkInsertFace]
      rw [gBoundary_of_insert K _ τ ρ hxτ hρx]
      rw [gBoundary_of_insert K G a _ hxa hρ_val]
      have hs1 : signPos K τ.val x = signPos K s x.1 := (signPos_map_subtype K τ.val x).symm
      have hs2 : signPos K (linkInsertFace G v w hw (m + 1) ρ).val w =
          signPos K (insert x.1 s) w := by
        rw [hρ_val, ha_val, Finset.insert_comm, signPos_insert_self]
      have hs3 : signPos K a.val w = signPos K s w := by rw [ha_val, signPos_insert_self]
      have hs4 : signPos K a.val x.1 = signPos K (insert w s) x.1 := by rw [ha_val]
      rw [hs1, hs2, hs3, hs4]
      have hswap := signPos_swap K s hxw hxs hws
      have hmul : signPos K (insert w s) x.1 * signPos K (insert x.1 s) w =
          - (signPos K s w * signPos K s x.1) := by
        have hsqA := signPos_mul_self K (insert x.1 s) w
        have hsqw := signPos_mul_self K s w
        linear_combination
          (signPos K (insert x.1 s) w * signPos K s w) * hswap
          - signPos K s x.1 * signPos K s w * hsqA
          - signPos K (insert x.1 s) w * signPos K (insert w s) x.1 * hsqw
      linear_combination - hmul * g ρ
  · -- Case w ∉ a
    have hs0 : sLinkMap K G v w hw m (gDiff K (G.induce {x : V | G.Adj v x}) m g) a = 0 := by
      simp only [sLinkMap, LinearMap.coe_mk, AddHom.coe_mk, hwa, ↓reduceDIte]
    rw [hs0, sub_zero]
    by_cases hall : ∀ x ∈ a.val, G.Adj v x
    · let aL : GFaces (G.induce {x : V | G.Adj v x}) (m + 1) :=
        ⟨a.val.subtype (fun x => G.Adj v x),
          by
            rw [Finset.card_subtype]
            have hfilt : a.val.filter (fun x => G.Adj v x) = a.val := by
              ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hall x
            rw [hfilt, a.prop.1],
          by
            intro x hx y hy hxy
            exact a.prop.2 (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))
              (Finset.mem_subtype.mp (Finset.mem_coe.mp hy)) (fun h => hxy (Subtype.ext h))⟩
      have hincl : inclLinkInG K G v m g a = g aL := by
        unfold inclLinkInG
        rw [dif_pos hall]
      rw [hincl]
      let b0 : GFaces G (m + 2) := linkInsertFace G v w hw (m + 1) aL
      have hb0_val : b0.val = insert w a.val := by
        ext x
        simp only [b0, linkInsertFace, aL, Finset.mem_insert, Finset.mem_map,
          Finset.mem_subtype, Function.Embedding.coe_subtype]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr hy
        · rintro (rfl | hx)
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨x, hall x hx⟩, hx, rfl⟩
      rw [Finset.sum_eq_single b0]
      · have hwb0 : w ∈ b0.val := linkInsertFace_mem G v w hw (m + 1) aL
        simp only [sLinkMap, LinearMap.coe_mk, AddHom.coe_mk, hwb0, ↓reduceDIte,
          b0, eraseToLinkFace_linkInsertFace]
        rw [gBoundary_of_insert K G a b0 hwa hb0_val]
        have hs : signPos K b0.val w = signPos K a.val w := by
          rw [hb0_val, signPos_insert_self]
        rw [hs, ← mul_assoc, signPos_mul_self, one_mul]
      · intro b _ hbb0
        by_cases hab : a.val ⊆ b.val
        · by_cases hwb : w ∈ b.val
          · exfalso
            apply hbb0
            apply Subtype.ext
            obtain ⟨x, hxa, hbx⟩ := subset_face_exists_insert hab
            have hwx : w = x := by
              rw [hbx, Finset.mem_insert] at hwb
              exact hwb.resolve_right hwa
            rw [hbx, ← hwx, hb0_val]
          · simp [sLinkMap, hwb]
        · rw [gBoundary_of_not_subset K G a b hab, zero_mul]
      · intro h; exact (h (Finset.mem_univ b0)).elim
    · have hincl : inclLinkInG K G v m g a = 0 := by
        unfold inclLinkInG; simp [hall]
      rw [hincl]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hab : a.val ⊆ b.val
      · by_cases hwb : w ∈ b.val
        · exfalso
          apply hall
          intro x hx
          have hxw : x ≠ w := fun h => hwa (h ▸ hx)
          exact (hw x).mp (b.prop.2 hwb (hab hx) (Ne.symm hxw))
        · simp [sLinkMap, hwb]
      · rw [gBoundary_of_not_subset K G a b hab, zero_mul]

lemma gBetti_eq_del_add_link_of_twin (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (u v : V)
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (htwin : ∀ x, G.Adj u x ↔ G.Adj v x)
    [Fintype ({x : V | x ≠ v} : Set V)] [Fintype ({x : V | G.Adj v x} : Set V)] (m : ℕ) :
    gBetti K G (m + 1) =
      gBetti K (G.induce {x : V | x ≠ v}) (m + 1) +
      gBetti K (G.induce {x : V | G.Adj v x}) m := by
  classical
  let G' := G.induce {x : V | x ≠ v}
  let L := G.induce {x : V | G.Adj v x}
  let σ : ∀ n : ℕ, (GFaces L n → K) →ₗ[K] (GFaces G (n + 1) → K) := fun n =>
    sLinkMap K G v v (fun _ => Iff.rfl) n - sLinkMap K G v u htwin n
  have hpσ : ∀ n : ℕ, ∀ g : GFaces L n → K, pLinkMap K G v n (σ n g) = g := by
    intro n g
    simp only [σ, LinearMap.sub_apply, map_sub]
    rw [pLinkMap_sLinkMap_self]
    have h0 : pLinkMap K G v n (sLinkMap K G v u htwin n g) = 0 := by
      ext τ
      have hun : u ∉ (linkInsertFace G v v (fun _ => Iff.rfl) n τ).val := by
        intro hu
        simp only [linkInsertFace, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coe_subtype] at hu
        rcases hu with heq | ⟨⟨y, hy⟩, _, hyu⟩
        · exact huv heq
        · subst hyu
          exact hnadj hy.symm
      simp [pLinkMap, sLinkMap, hun]
    rw [h0, sub_zero]
  have hdσ : ∀ n : ℕ, (gDiff K G (n + 1)).comp (σ (n + 1)) =
      - ((σ n).comp (gDiff K L n)) := by
    intro n
    apply LinearMap.ext
    intro g
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, σ, LinearMap.sub_apply, map_sub]
    rw [gDiff_sLinkMap K G v v (fun _ => Iff.rfl) n g,
      gDiff_sLinkMap K G v u htwin n g]
    abel
  let Φ : ∀ n : ℕ,
      ((GFaces G' (n + 1) → K) × (GFaces L n → K)) ≃ₗ[K] (GFaces G (n + 1) → K) := fun n =>
    { toFun := fun xy => iDelMap K G v n xy.1 + σ n xy.2
      invFun := fun z => (rDelMap K G v n (z - σ n (pLinkMap K G v n z)), pLinkMap K G v n z)
      map_add' := fun x y => by simp [map_add]; abel
      map_smul' := fun c x => by simp [map_smul]
      left_inv := fun xy => by
        ext
        · simp only [map_add, pLinkMap_comp_iDelMap, zero_add, hpσ, add_sub_cancel_right,
            rDelMap_comp_iDelMap]
        · simp only [map_add, pLinkMap_comp_iDelMap, zero_add, hpσ]
      right_inv := fun z => by
        dsimp only
        have hker : pLinkMap K G v n (z - σ n (pLinkMap K G v n z)) = 0 := by
          rw [map_sub, hpσ, sub_self]
        rw [iDelMap_rDelMap_of_pLinkMap_eq_zero K G v n hker, sub_add_cancel] }
  have hcomm : ∀ n : ℕ,
      (gDiff K G (n + 1)).comp (Φ (n + 1)).toLinearMap =
        (Φ n).toLinearMap.comp ((gDiff K G' (n + 1)).prodMap (- gDiff K L n)) := by
    intro n
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply,
      LinearMap.neg_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    have h1 := LinearMap.congr_fun (gDiff_comp_iDelMap K G v n) x
    have h2 := LinearMap.congr_fun (hdσ n) y
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h1 h2
    rw [h1, h2, map_neg]
  have hrank : ∀ n : ℕ,
      Module.finrank K ↥(gDiff K G (n + 1)).range =
        Module.finrank K ↥(gDiff K G' (n + 1)).range +
        Module.finrank K ↥(gDiff K L n).range := by
    intro n
    have : Fintype (GFaces G' (n + 1)) := Fintype.ofFinite _
    have : Fintype (GFaces L n) := Fintype.ofFinite _
    have h := finrank_range_prod_conj (gDiff K G (n + 1)) (gDiff K G' (n + 1)) (- gDiff K L n)
      (Φ (n + 1)) (Φ n) (hcomm n)
    rw [LinearMap.range_neg] at h
    exact h
  have hcard : Nat.card (GFaces G (m + 2)) =
      Nat.card (GFaces G' (m + 2)) + Nat.card (GFaces L (m + 1)) := by
    have : Fintype (GFaces G (m + 2)) := Fintype.ofFinite _
    have : Fintype (GFaces G' (m + 2)) := Fintype.ofFinite _
    have : Fintype (GFaces L (m + 1)) := Fintype.ofFinite _
    have hfin := LinearEquiv.finrank_eq (Φ (m + 1))
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hfin
    exact hfin.symm
  have hr1 := hrank m
  have hr2 : Module.finrank K ↥(gDiff K G (m + 2)).range =
      Module.finrank K ↥(gDiff K G' (m + 2)).range +
      Module.finrank K ↥(gDiff K L (m + 1)).range := hrank (m + 1)
  have hleG' : Module.finrank K ↥(gDiff K G' (m + 1)).range +
      Module.finrank K ↥(gDiff K G' (m + 2)).range ≤ Nat.card (GFaces G' (m + 2)) :=
    gBetti_finrank_range_add_le K G' (m + 1)
  have hleL : Module.finrank K ↥(gDiff K L m).range +
      Module.finrank K ↥(gDiff K L (m + 1)).range ≤ Nat.card (GFaces L (m + 1)) :=
    gBetti_finrank_range_add_le K L m
  rw [gBetti_eq_card_sub_finrank_range, gBetti_eq_card_sub_finrank_range,
    gBetti_eq_card_sub_finrank_range]
  change Nat.card (GFaces G (m + 2)) - Module.finrank K ↥(gDiff K G (m + 1)).range -
      Module.finrank K ↥(gDiff K G (m + 2)).range =
    (Nat.card (GFaces G' (m + 2)) - Module.finrank K ↥(gDiff K G' (m + 1)).range -
      Module.finrank K ↥(gDiff K G' (m + 2)).range) +
    (Nat.card (GFaces L (m + 1)) - Module.finrank K ↥(gDiff K L m).range -
      Module.finrank K ↥(gDiff K L (m + 1)).range)
  omega

end VertexDeletionAndTwins

section ZykovSymmetrization

lemma gBetti_strip_twins (K : Type u) [Field K] (m : ℕ) :
    ∀ (n : ℕ) {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      (S : Finset V) (v : V) [Fintype ({x : V | x ∉ S.erase v} : Set V)]
      [Fintype ({x : V | G.Adj v x} : Set V)],
      S.card = n → v ∈ S → (∀ x ∈ S, ∀ w : V, G.Adj x w ↔ G.Adj v w) →
      gBetti K G (m + 1) =
        gBetti K (G.induce {x : V | x ∉ S.erase v}) (m + 1) +
        (S.card - 1) * gBetti K (G.induce {x : V | G.Adj v x}) m := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G S v _ _ hcard hv _
    exact (Finset.ne_empty_of_mem hv (Finset.card_eq_zero.mp hcard)).elim
  | succ n ih =>
    intro V _ _ G S v _ _ hcard hv htwin
    classical
    cases n with
    | zero =>
      have hSv : S = {v} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
        rw [hx] at hv ⊢
        rw [Finset.mem_singleton.mp hv]
      have hkeep : gBetti K G (m + 1) = gBetti K (G.induce {x : V | x ∉ S.erase v}) (m + 1) := by
        let e : V ≃o ({x : V | x ∉ S.erase v} : Set V) :=
          { toFun := fun x => ⟨x, by simp [hSv]⟩
            invFun := fun y => y.1
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := by intro _ _; rfl }
        exact gBetti_congr_orderIso K G _ e (fun _ _ => Iff.rfl) (m + 1)
      rw [hcard, hkeep]
      simp
    | succ n' =>
      have herase_pos : 0 < (S.erase v).card := by
        rw [Finset.card_erase_of_mem hv, hcard]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp herase_pos
      have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
      have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
      have htwin_vy : ∀ w : V, G.Adj v w ↔ G.Adj y w := fun w => (htwin y hyS w).symm
      have hnadj_vy : ¬ G.Adj v y := by
        intro h
        exact G.loopless.irrefl y ((htwin_vy y).mp h)
      have hsplit := gBetti_eq_del_add_link_of_twin K G v y (Ne.symm hyv) hnadj_vy htwin_vy m
      have hlink_eq : gBetti K (G.induce {x : V | G.Adj y x}) m =
          gBetti K (G.induce {x : V | G.Adj v x}) m := by
        apply gBetti_induce_congr
        · ext x; exact (htwin_vy x).symm
        · intro _ _ _ _; exact Iff.rfl
      let V' := ({x : V | x ≠ y} : Set V)
      let G' : SimpleGraph V' := G.induce {x : V | x ≠ y}
      let v' : V' := ⟨v, Ne.symm hyv⟩
      let S' : Finset V' := (S.erase y).subtype (fun x => x ≠ y)
      have hS'_card : S'.card = n' + 1 := by
        rw [Finset.card_subtype]
        have hfilt : (S.erase y).filter (fun x => x ≠ y) = S.erase y := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, and_iff_left_iff_imp]
          exact fun h => h.1
        rw [hfilt, Finset.card_erase_of_mem hyS, hcard]
        omega
      have hv'S' : v' ∈ S' := by
        simp [S', v', Ne.symm hyv, hv]
      have htwin' : ∀ x ∈ S', ∀ w : V', G'.Adj x w ↔ G'.Adj v' w := by
        intro x hx w
        have hxS : x.1 ∈ S := (Finset.mem_erase.mp (Finset.mem_subtype.mp hx)).2
        exact htwin x.1 hxS w.1
      have hih := ih G' S' v' hS'_card hv'S' htwin'
      have hkeep_eq : gBetti K (G'.induce {x : V' | x ∉ S'.erase v'}) (m + 1) =
          gBetti K (G.induce {x : V | x ∉ S.erase v}) (m + 1) := by
        apply gBetti_induce_induce
        intro x
        simp only [Set.mem_ofPred_eq, S', v', Finset.mem_erase, Finset.mem_subtype]
        constructor
        · intro h
          by_cases hxy : x = y
          · exact (h (by rw [hxy]; exact ⟨hyv, hyS⟩)).elim
          · refine ⟨hxy, ?_⟩
            rintro ⟨hne, _, hxS⟩
            exact h ⟨fun hxv => hne (Subtype.ext hxv), hxS⟩
        · rintro ⟨hxy, hnot⟩ ⟨hxv, hxS⟩
          exact hnot ⟨fun h => hxv (congrArg Subtype.val h), hxy, hxS⟩
      have hlink'_eq : gBetti K (G'.induce {x : V' | G'.Adj v' x}) m =
          gBetti K (G.induce {x : V | G.Adj v x}) m := by
        apply gBetti_induce_induce
        intro x
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h
          have hxy : x ≠ y := fun hxy => hnadj_vy (hxy ▸ h)
          exact ⟨hxy, h⟩
        · rintro ⟨_, h⟩
          exact h
      rw [hsplit, hlink_eq]
      have hG'_eq : gBetti K (G.induce {x : V | x ≠ y}) (m + 1) =
          gBetti K (G.induce {x : V | x ∉ S.erase v}) (m + 1) +
          (S'.card - 1) * gBetti K (G.induce {x : V | G.Adj v x}) m := by
        change gBetti K G' (m + 1) = _
        rw [hih]
        exact congrArg₂ (· + ·) (by convert hkeep_eq) (congrArg _ (by convert hlink'_eq))
      rw [hG'_eq, hS'_card, hcard]
      have : n' + 1 + 1 - 1 = (n' + 1 - 1) + 1 := by omega
      rw [this, add_mul, one_mul]
      omega

def IsCompleteMultipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x y : V, ¬ G.Adj x y → ∀ z : V, G.Adj x z ↔ G.Adj y z

noncomputable def nbhd {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => G.Adj x y)

lemma mem_nbhd {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) :
    y ∈ nbhd G x ↔ G.Adj x y := by
  unfold nbhd
  simp

noncomputable def numClasses {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.image (nbhd G)).card

noncomputable def twinClass {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => nbhd G x = nbhd G u)

lemma mem_twinClass {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) :
    x ∈ twinClass G u ↔ nbhd G x = nbhd G u := by
  unfold twinClass
  simp

noncomputable def replaceTwinClass {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) :
    SimpleGraph V := by
  classical
  exact SimpleGraph.comap (fun x => if x ∈ twinClass G u then v else x) G

lemma replaceTwinClass_adj {V : Type} [Fintype V] (G : SimpleGraph V) (u v x y : V)
    [Decidable (x ∈ twinClass G u)] [Decidable (y ∈ twinClass G u)] :
    (replaceTwinClass G u v).Adj x y ↔
      G.Adj (if x ∈ twinClass G u then v else x) (if y ∈ twinClass G u then v else y) := by
  unfold replaceTwinClass
  simp only [SimpleGraph.comap_adj]
  by_cases hx : x ∈ twinClass G u <;> by_cases hy : y ∈ twinClass G u <;> simp [hx, hy]

private lemma card_image_le_of_fiber {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (T : Finset α) (h1 : α → β) (h2 : α → γ)
    (href : ∀ a ∈ T, ∀ b ∈ T, h1 a = h1 b → h2 a = h2 b) :
    (T.image h2).card ≤ (T.image h1).card := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨a0, ha0⟩ := hT
    let φ : β → γ := fun b =>
      if h : ∃ a ∈ T, h1 a = b then h2 h.choose else h2 a0
    have hsub : T.image h2 ⊆ (T.image h1).image φ := by
      intro c hc
      obtain ⟨a, haT, rfl⟩ := Finset.mem_image.mp hc
      refine Finset.mem_image.mpr ⟨h1 a, Finset.mem_image_of_mem h1 haT, ?_⟩
      have hex : ∃ x ∈ T, h1 x = h1 a := ⟨a, haT, rfl⟩
      simp only [φ, dif_pos hex]
      exact href hex.choose hex.choose_spec.1 a haT hex.choose_spec.2
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp

private lemma numClasses_replaceTwinClass_lt {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) (huv_nbhd : nbhd G u ≠ nbhd G v) :
    numClasses (replaceTwinClass G u v) < numClasses G := by
  classical
  let Cu := twinClass G u
  let G0 := replaceTwinClass G u v
  let f : V → V := fun x => if x ∈ Cu then v else x
  have hmemCu : ∀ x : V, x ∈ Cu ↔ nbhd G x = nbhd G u := mem_twinClass G u
  have hG0_adj : ∀ x y : V, G0.Adj x y ↔ G.Adj (f x) (f y) :=
    fun x y => replaceTwinClass_adj G u v x y
  have hf_eq : ∀ x y : V, nbhd G x = nbhd G y → nbhd G0 x = nbhd G0 y := by
    intro x y hxy
    ext z
    rw [mem_nbhd, mem_nbhd, hG0_adj, hG0_adj]
    by_cases hx : x ∈ Cu
    · have hy : y ∈ Cu := (hmemCu y).mpr (hxy.symm.trans ((hmemCu x).mp hx))
      simp [f, hx, hy]
    · have hy : y ∉ Cu := fun hy => hx ((hmemCu x).mpr (hxy.trans ((hmemCu y).mp hy)))
      simp only [f, hx, hy, ↓reduceIte]
      rw [← mem_nbhd, ← mem_nbhd, hxy]
  have hfu : f u = v := by simp [f, hmemCu]
  have hfv : f v = v := by
    have hv : v ∉ Cu := by rw [hmemCu]; exact Ne.symm huv_nbhd
    simp [f]
  have hG0_uv : nbhd G0 u = nbhd G0 v := by
    ext z
    rw [mem_nbhd, mem_nbhd, hG0_adj, hG0_adj, hfu, hfv]
  let T : Finset V := Finset.univ.filter (fun x => nbhd G x ≠ nbhd G u)
  have hvT : v ∈ T := by simp [T, Ne.symm huv_nbhd]
  have himg_sub : Finset.univ.image (nbhd G0) ⊆ T.image (nbhd G0) := by
    intro s hs
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
    by_cases hx : nbhd G x = nbhd G u
    · refine Finset.mem_image.mpr ⟨v, hvT, ?_⟩
      exact ((hf_eq x u hx).trans hG0_uv).symm
    · exact Finset.mem_image.mpr ⟨x, by simp [T, hx], rfl⟩
  have hle1 : (Finset.univ.image (nbhd G0)).card ≤ (T.image (nbhd G0)).card :=
    Finset.card_le_card himg_sub
  have hle2 : (T.image (nbhd G0)).card ≤ (T.image (nbhd G)).card :=
    card_image_le_of_fiber T (nbhd G) (nbhd G0) (fun a _ b _ h => hf_eq a b h)
  have hlt3 : (T.image (nbhd G)).card < (Finset.univ.image (nbhd G)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · exact Finset.image_subset_image (Finset.subset_univ T)
    · intro heq
      have hmem : nbhd G u ∈ Finset.univ.image (nbhd G) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ u)
      rw [← heq] at hmem
      obtain ⟨x, hxT, hxu⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_filter.mp hxT).2 hxu
  unfold numClasses
  change (Finset.univ.image (nbhd G0)).card < (Finset.univ.image (nbhd G)).card
  omega

private lemma replaceTwinClass_betti (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (u v : V)
    (hnadj : ¬ G.Adj u v) (huv_nbhd : nbhd G u ≠ nbhd G v) (m : ℕ)
    [Fintype ({x : V | x ∉ twinClass G u ∪ (twinClass G v).erase v} : Set V)]
    [Fintype ({x : V | G.Adj v x} : Set V)] :
    gBetti K (replaceTwinClass G u v) (m + 1) =
      gBetti K (G.induce {x : V | x ∉ twinClass G u ∪ (twinClass G v).erase v}) (m + 1) +
      ((twinClass G u).card + (twinClass G v).card - 1) *
        gBetti K (G.induce {x : V | G.Adj v x}) m := by
  classical
  let Cu := twinClass G u
  let Cv := twinClass G v
  let G0 := replaceTwinClass G u v
  let f : V → V := fun x => if x ∈ Cu then v else x
  have hG0_adj : ∀ x y : V, G0.Adj x y ↔ G.Adj (f x) (f y) :=
    fun x y => replaceTwinClass_adj G u v x y
  have hmemCu : ∀ x : V, x ∈ Cu ↔ nbhd G x = nbhd G u := mem_twinClass G u
  have hmemCv : ∀ x : V, x ∈ Cv ↔ nbhd G x = nbhd G v := mem_twinClass G v
  have hdisj : Disjoint Cu Cv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact huv_nbhd (((hmemCu x).mp hxu).symm.trans ((hmemCv x).mp hxv))
  have hv_not_Cu : v ∉ Cu := by rw [hmemCu]; exact Ne.symm huv_nbhd
  have hv_Cv : v ∈ Cv := (hmemCv v).mpr rfl
  have hno_Cu_v : ∀ x ∈ Cu, ¬ G.Adj v x := by
    intro x hx hvx
    have hx' : v ∈ nbhd G x := (mem_nbhd G x v).mpr hvx.symm
    rw [(hmemCu x).mp hx, mem_nbhd] at hx'
    exact hnadj hx'
  have hfv : f v = v := by simp [f]
  have htwin0 : ∀ x ∈ Cu ∪ Cv, ∀ w : V, G0.Adj x w ↔ G0.Adj v w := by
    intro x hx w
    rw [hG0_adj, hG0_adj, hfv]
    rcases Finset.mem_union.mp hx with hxu | hxv
    · simp [f, hxu]
    · have hxnot : x ∉ Cu := Finset.disjoint_right.mp hdisj hxv
      simp only [f, hxnot, ↓reduceIte]
      rw [← mem_nbhd, ← mem_nbhd, (hmemCv x).mp hxv]
  have hv_union : v ∈ Cu ∪ Cv := Finset.mem_union_right _ hv_Cv
  have hstrip := gBetti_strip_twins K m (Cu ∪ Cv).card G0 (Cu ∪ Cv) v rfl hv_union htwin0
  rw [Finset.card_union_of_disjoint hdisj] at hstrip
  have hkeep_eq : gBetti K (G0.induce {x : V | x ∉ (Cu ∪ Cv).erase v}) (m + 1) =
      gBetti K (G.induce {x : V | x ∉ Cu ∪ Cv.erase v}) (m + 1) := by
    apply gBetti_induce_congr
    · ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro h (hxu | ⟨hxv, hxCv⟩)
        · exact h ⟨fun hxv => hv_not_Cu (hxv ▸ hxu), Or.inl hxu⟩
        · exact h ⟨hxv, Or.inr hxCv⟩
      · rintro h ⟨hxv, hxu | hxCv⟩
        · exact h (Or.inl hxu)
        · exact h (Or.inr ⟨hxv, hxCv⟩)
    · intro x hx y hy
      have hx' : x ∉ Cu := fun hxu => hx (by
        simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun hxv => hv_not_Cu (hxv ▸ hxu), Or.inl hxu⟩)
      have hy' : y ∉ Cu := fun hyu => hy (by
        simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun hyv => hv_not_Cu (hyv ▸ hyu), Or.inl hyu⟩)
      rw [hG0_adj]
      simp [f, hx', hy']
  have hlink_eq : gBetti K (G0.induce {x : V | G0.Adj v x}) m =
      gBetti K (G.induce {x : V | G.Adj v x}) m := by
    apply gBetti_induce_congr
    · ext x
      simp only [Set.mem_ofPred_eq]
      rw [hG0_adj, hfv]
      by_cases hxu : x ∈ Cu
      · simp only [f, hxu, ↓reduceIte]
        exact ⟨fun h => (G.loopless.irrefl v h).elim, fun h => (hno_Cu_v x hxu h).elim⟩
      · simp [f, hxu]
    · intro x hx y hy
      have hx' : x ∉ Cu := by
        intro hxu
        change G0.Adj v x at hx
        rw [hG0_adj, hfv] at hx
        simp only [f, hxu, ↓reduceIte] at hx
        exact G.loopless.irrefl v hx
      have hy' : y ∉ Cu := by
        intro hyu
        change G0.Adj v y at hy
        rw [hG0_adj, hfv] at hy
        simp only [f, hyu, ↓reduceIte] at hy
        exact G.loopless.irrefl v hy
      rw [hG0_adj]
      simp [f, hx', hy']
  change gBetti K G0 (m + 1) =
    gBetti K (G.induce {x : V | x ∉ Cu ∪ Cv.erase v}) (m + 1) +
    (Cu.card + Cv.card - 1) * gBetti K (G.induce {x : V | G.Adj v x}) m
  rw [hstrip, hkeep_eq, hlink_eq]

private lemma zykov_step (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (m : ℕ)
    (hnot : ¬ IsCompleteMultipartite G) :
    ∃ G' : SimpleGraph V, numClasses G' < numClasses G ∧
      gBetti K G (m + 1) ≤ gBetti K G' (m + 1) := by
  classical
  unfold IsCompleteMultipartite at hnot
  push Not at hnot
  obtain ⟨u, v, hnadj, z, hne_z⟩ := hnot
  have huv_nbhd : nbhd G u ≠ nbhd G v := by
    intro heq
    have hz : z ∈ nbhd G u ↔ z ∈ nbhd G v := by rw [heq]
    rw [mem_nbhd, mem_nbhd] at hz
    rcases hne_z with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hz.mp h1)
    · exact h1 (hz.mpr h2)
  let Cu := twinClass G u
  let Cv := twinClass G v
  have hmemCu : ∀ x : V, x ∈ Cu ↔ nbhd G x = nbhd G u := mem_twinClass G u
  have hmemCv : ∀ x : V, x ∈ Cv ↔ nbhd G x = nbhd G v := mem_twinClass G v
  have huCu : u ∈ Cu := (hmemCu u).mpr rfl
  have hvCv : v ∈ Cv := (hmemCv v).mpr rfl
  have hdisj : Disjoint Cu Cv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact huv_nbhd (((hmemCu x).mp hxu).symm.trans ((hmemCv x).mp hxv))
  have hno_Cu_v : ∀ x ∈ Cu, ¬ G.Adj v x := by
    intro x hx hvx
    have hx' : v ∈ nbhd G x := (mem_nbhd G x v).mpr hvx.symm
    rw [(hmemCu x).mp hx, mem_nbhd] at hx'
    exact hnadj hx'
  have hno_Cv_u : ∀ x ∈ Cv, ¬ G.Adj u x := by
    intro x hx hux
    have hx' : u ∈ nbhd G x := (mem_nbhd G x u).mpr hux.symm
    rw [(hmemCv x).mp hx, mem_nbhd] at hx'
    exact hnadj hx'.symm
  have htwin_u : ∀ x ∈ Cu, ∀ w : V, G.Adj x w ↔ G.Adj u w := by
    intro x hx w; rw [← mem_nbhd, ← mem_nbhd, (hmemCu x).mp hx]
  have htwin_v : ∀ x ∈ Cv, ∀ w : V, G.Adj x w ↔ G.Adj v w := by
    intro x hx w; rw [← mem_nbhd, ← mem_nbhd, (hmemCv x).mp hx]
  let sA : Set V := {x : V | x ∉ Cu.erase u}
  let s11 : Set V := {x : V | x ∉ Cu.erase u ∪ Cv.erase v}
  let s01 : Set V := {x : V | x ∉ Cu ∪ Cv.erase v}
  let s10 : Set V := {x : V | x ∉ Cv ∪ Cu.erase u}
  have hG_strip1 := gBetti_strip_twins K m Cu.card G Cu u rfl huCu htwin_u
  let CvA : Finset sA := Cv.subtype (fun x => x ∉ Cu.erase u)
  have hvA_mem : v ∈ sA := by
    simp only [sA, Set.mem_ofPred_eq, Finset.mem_erase, not_and]
    intro _ hvCu
    exact Finset.disjoint_left.mp hdisj hvCu hvCv
  let vA : sA := ⟨v, hvA_mem⟩
  have hCvA_card : CvA.card = Cv.card := by
    rw [Finset.card_subtype]
    have hfilt : Cv.filter (fun x => x ∉ Cu.erase u) = Cv := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp, Finset.mem_erase, not_and]
      intro hxCv _ hxCu
      exact Finset.disjoint_left.mp hdisj hxCu hxCv
    rw [hfilt]
  have hvACvA : vA ∈ CvA := by simp [CvA, vA, hvCv]
  have htwin_vA : ∀ x ∈ CvA, ∀ w : sA, (G.induce sA).Adj x w ↔ (G.induce sA).Adj vA w := by
    intro x hx w
    exact htwin_v x.1 (Finset.mem_subtype.mp hx) w.1
  have hGA_strip := gBetti_strip_twins K m CvA.card (G.induce sA) CvA vA rfl hvACvA htwin_vA
  have hH11_eq : gBetti K ((G.induce sA).induce {x : sA | x ∉ CvA.erase vA}) (m + 1) =
      gBetti K (G.induce s11) (m + 1) := by
    apply gBetti_induce_induce
    intro x
    simp only [s11, sA, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_erase, CvA, vA,
      Finset.mem_subtype]
    constructor
    · intro h
      have hx1 : ¬ (x ≠ u ∧ x ∈ Cu) := fun h1 => h (Or.inl h1)
      refine ⟨hx1, ?_⟩
      rintro ⟨hne, hxCv⟩
      exact h (Or.inr ⟨fun hxv => hne (Subtype.ext hxv), hxCv⟩)
    · rintro ⟨hx1, hx2⟩ (h1 | ⟨hxv, hxCv⟩)
      · exact hx1 h1
      · exact hx2 ⟨fun h => hxv (congrArg Subtype.val h), hxCv⟩
  have hLvA_eq : gBetti K ((G.induce sA).induce {x : sA | (G.induce sA).Adj vA x}) m =
      gBetti K (G.induce {x : V | G.Adj v x}) m := by
    apply gBetti_induce_induce
    intro x
    simp only [sA, Set.mem_ofPred_eq, Finset.mem_erase]
    constructor
    · intro hvx
      refine ⟨fun ⟨_, hxCu⟩ => hno_Cu_v x hxCu hvx, hvx⟩
    · rintro ⟨_, hvx⟩
      exact hvx
  have hG_eq : gBetti K G (m + 1) =
      gBetti K (G.induce s11) (m + 1) +
      (Cu.card - 1) * gBetti K (G.induce {x : V | G.Adj u x}) m +
      (Cv.card - 1) * gBetti K (G.induce {x : V | G.Adj v x}) m := by
    have hGA_eq : gBetti K (G.induce sA) (m + 1) =
        gBetti K (G.induce s11) (m + 1) +
        (Cv.card - 1) * gBetti K (G.induce {x : V | G.Adj v x}) m := by
      rw [hGA_strip, hCvA_card]
      exact congrArg₂ (· + ·) (by convert hH11_eq) (congrArg _ (by convert hLvA_eq))
    rw [hG_strip1]
    have hstrip_sA : gBetti K (G.induce {x : V | x ∉ Cu.erase u}) (m + 1) =
        gBetti K (G.induce sA) (m + 1) := by convert rfl
    rw [hstrip_sA, hGA_eq]
    omega
  have hu11_mem : u ∈ s11 := by
    simp only [s11, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_erase, not_or, not_and]
    exact ⟨fun h => (h rfl).elim, fun _ huCv => Finset.disjoint_left.mp hdisj huCu huCv⟩
  have hv11_mem : v ∈ s11 := by
    simp only [s11, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_erase, not_or, not_and]
    exact ⟨fun _ hvCu => Finset.disjoint_left.mp hdisj hvCu hvCv, fun h => (h rfl).elim⟩
  let u11 : s11 := ⟨u, hu11_mem⟩
  let v11 : s11 := ⟨v, hv11_mem⟩
  have hdel_u := gBetti_le_del_add_link K (G.induce s11) u11 m
  have hdel_v := gBetti_le_del_add_link K (G.induce s11) v11 m
  have h01_eq : gBetti K ((G.induce s11).induce {x : s11 | x ≠ u11}) (m + 1) =
      gBetti K (G.induce s01) (m + 1) := by
    apply gBetti_induce_induce
    intro x
    simp only [s01, s11, u11, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_erase]
    constructor
    · intro h
      have hx1 : ¬ ((x ≠ u ∧ x ∈ Cu) ∨ (x ≠ v ∧ x ∈ Cv)) := by
        rintro (⟨_, hxCu⟩ | hx2)
        · exact h (Or.inl hxCu)
        · exact h (Or.inr hx2)
      refine ⟨hx1, fun hxu => h (Or.inl ?_)⟩
      have hxu' : x = u := congrArg Subtype.val hxu
      rw [hxu']
      exact huCu
    · rintro ⟨hx1, hne⟩ (hxCu | hx2)
      · by_cases hxu : x = u
        · exact hne (Subtype.ext hxu)
        · exact hx1 (Or.inl ⟨hxu, hxCu⟩)
      · exact hx1 (Or.inr hx2)
  have h10_eq : gBetti K ((G.induce s11).induce {x : s11 | x ≠ v11}) (m + 1) =
      gBetti K (G.induce s10) (m + 1) := by
    apply gBetti_induce_induce
    intro x
    simp only [s10, s11, v11, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_erase]
    constructor
    · intro h
      have hx1 : ¬ ((x ≠ u ∧ x ∈ Cu) ∨ (x ≠ v ∧ x ∈ Cv)) := by
        rintro (hx1 | ⟨_, hxCv⟩)
        · exact h (Or.inr hx1)
        · exact h (Or.inl hxCv)
      refine ⟨hx1, fun hxv => h (Or.inl ?_)⟩
      have hxv' : x = v := congrArg Subtype.val hxv
      rw [hxv']
      exact hvCv
    · rintro ⟨hx1, hne⟩ (hxCv | hx2)
      · by_cases hxv : x = v
        · exact hne (Subtype.ext hxv)
        · exact hx1 (Or.inr ⟨hxv, hxCv⟩)
      · exact hx1 (Or.inl hx2)
  have hLu11_eq : gBetti K ((G.induce s11).induce {x : s11 | (G.induce s11).Adj u11 x}) m =
      gBetti K (G.induce {x : V | G.Adj u x}) m := by
    apply gBetti_induce_induce
    intro x
    simp only [s11, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_erase]
    constructor
    · intro hux
      refine ⟨?_, hux⟩
      rintro (⟨_, hxCu⟩ | ⟨_, hxCv⟩)
      · have h1 : x ∈ nbhd G u := (mem_nbhd G u x).mpr hux
        rw [← (hmemCu x).mp hxCu, mem_nbhd] at h1
        exact G.loopless.irrefl x h1
      · exact hno_Cv_u x hxCv hux
    · rintro ⟨_, hux⟩
      exact hux
  have hLv11_eq : gBetti K ((G.induce s11).induce {x : s11 | (G.induce s11).Adj v11 x}) m =
      gBetti K (G.induce {x : V | G.Adj v x}) m := by
    apply gBetti_induce_induce
    intro x
    simp only [s11, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_erase]
    constructor
    · intro hvx
      refine ⟨?_, hvx⟩
      rintro (⟨_, hxCu⟩ | ⟨_, hxCv⟩)
      · exact hno_Cu_v x hxCu hvx
      · have h1 : x ∈ nbhd G v := (mem_nbhd G v x).mpr hvx
        rw [← (hmemCv x).mp hxCv, mem_nbhd] at h1
        exact G.loopless.irrefl x h1
    · rintro ⟨_, hvx⟩
      exact hvx
  rw [h01_eq, hLu11_eq] at hdel_u
  rw [h10_eq, hLv11_eq] at hdel_v
  let G0 := replaceTwinClass G u v
  let G1 := replaceTwinClass G v u
  have hG0_lt : numClasses G0 < numClasses G := numClasses_replaceTwinClass_lt G u v huv_nbhd
  have hG1_lt : numClasses G1 < numClasses G :=
    numClasses_replaceTwinClass_lt G v u (Ne.symm huv_nbhd)
  have hG0_eq : gBetti K G0 (m + 1) =
      gBetti K (G.induce s01) (m + 1) +
      (Cu.card + Cv.card - 1) * gBetti K (G.induce {x : V | G.Adj v x}) m :=
    replaceTwinClass_betti K G u v hnadj huv_nbhd m
  have hG1_eq : gBetti K G1 (m + 1) =
      gBetti K (G.induce s10) (m + 1) +
      (Cv.card + Cu.card - 1) * gBetti K (G.induce {x : V | G.Adj u x}) m :=
    replaceTwinClass_betti K G v u (fun h => hnadj h.symm) (Ne.symm huv_nbhd) m
  have hCu_pos : 1 ≤ Cu.card := Finset.card_pos.mpr ⟨u, huCu⟩
  have hCv_pos : 1 ≤ Cv.card := Finset.card_pos.mpr ⟨v, hvCv⟩
  rcases Nat.le_total (gBetti K (G.induce {x : V | G.Adj u x}) m)
      (gBetti K (G.induce {x : V | G.Adj v x}) m) with hle | hle
  · refine ⟨G0, hG0_lt, ?_⟩
    have hmul : Cu.card * gBetti K (G.induce {x : V | G.Adj u x}) m ≤
        Cu.card * gBetti K (G.induce {x : V | G.Adj v x}) m :=
      Nat.mul_le_mul_left Cu.card hle
    have hsplit_a : (Cu.card - 1) * gBetti K (G.induce {x : V | G.Adj u x}) m +
        gBetti K (G.induce {x : V | G.Adj u x}) m =
        Cu.card * gBetti K (G.induce {x : V | G.Adj u x}) m := by
      have : Cu.card = (Cu.card - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    have hsplit_ab : Cu.card * gBetti K (G.induce {x : V | G.Adj v x}) m +
        (Cv.card - 1) * gBetti K (G.induce {x : V | G.Adj v x}) m =
        (Cu.card + Cv.card - 1) * gBetti K (G.induce {x : V | G.Adj v x}) m := by
      rw [← add_mul]
      congr 1
      omega
    omega
  · refine ⟨G1, hG1_lt, ?_⟩
    have hmul : Cv.card * gBetti K (G.induce {x : V | G.Adj v x}) m ≤
        Cv.card * gBetti K (G.induce {x : V | G.Adj u x}) m :=
      Nat.mul_le_mul_left Cv.card hle
    have hsplit_b : (Cv.card - 1) * gBetti K (G.induce {x : V | G.Adj v x}) m +
        gBetti K (G.induce {x : V | G.Adj v x}) m =
        Cv.card * gBetti K (G.induce {x : V | G.Adj v x}) m := by
      have : Cv.card = (Cv.card - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    have hsplit_ba : (Cu.card - 1) * gBetti K (G.induce {x : V | G.Adj u x}) m +
        Cv.card * gBetti K (G.induce {x : V | G.Adj u x}) m =
        (Cv.card + Cu.card - 1) * gBetti K (G.induce {x : V | G.Adj u x}) m := by
      rw [← add_mul]
      congr 1
      omega
    omega

lemma exists_completeMultipartite_ge (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (m : ℕ) :
    ∀ (c : ℕ) (G : SimpleGraph V), numClasses G ≤ c →
      ∃ H : SimpleGraph V, IsCompleteMultipartite H ∧
        gBetti K G (m + 1) ≤ gBetti K H (m + 1) := by
  intro c
  induction c with
  | zero =>
    intro G hle
    by_cases hcm : IsCompleteMultipartite G
    · exact ⟨G, hcm, le_rfl⟩
    · obtain ⟨G', hlt, _⟩ := zykov_step K G m hcm
      omega
  | succ c ih =>
    intro G hle
    by_cases hcm : IsCompleteMultipartite G
    · exact ⟨G, hcm, le_rfl⟩
    · obtain ⟨G', hlt, hbetti⟩ := zykov_step K G m hcm
      obtain ⟨H, hHcm, hHle⟩ := ih G' (by omega)
      exact ⟨H, hHcm, hbetti.trans hHle⟩

end ZykovSymmetrization

section MultipartiteAndTuran

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h

lemma gBetti_completeMultipartite_succ (K : Type u) [Field K] {V : Type}
    [Fintype V] [LinearOrder V] (H : SimpleGraph V) (hcm : IsCompleteMultipartite H)
    (v : V) [Fintype ({x : V | H.Adj v x} : Set V)] (k : ℕ) :
    gBetti K H (k + 1) =
      ((by classical exact (Finset.univ.filter (fun x : V => ¬ H.Adj v x)).card) - 1) *
        gBetti K (H.induce {x : V | H.Adj v x}) k := by
  classical
  let S : Finset V := Finset.univ.filter (fun x : V => ¬ H.Adj v x)
  have hvS : v ∈ S := by simp [S]
  have htwin : ∀ x ∈ S, ∀ w : V, H.Adj x w ↔ H.Adj v w := by
    intro x hx w
    have hnadj : ¬ H.Adj v x := (Finset.mem_filter.mp hx).2
    exact (hcm v x hnadj w).symm
  have hstrip := gBetti_strip_twins K k S.card H S v rfl hvS htwin
  have hcone : gBetti K (H.induce {x : V | x ∉ S.erase v}) (k + 1) = 0 := by
    let v0 : ({x : V | x ∉ S.erase v} : Set V) := ⟨v, by simp⟩
    apply gBetti_eq_zero_of_universal K (H.induce {x : V | x ∉ S.erase v}) (v := v0)
    intro x hxv
    by_contra hnadj
    have hxv' : x.1 ≠ v := fun h => hxv (Subtype.ext h)
    have hxS : x.1 ∈ S := by simp [S]; exact hnadj
    exact x.2 (Finset.mem_erase.mpr ⟨hxv', hxS⟩)
  rw [hstrip, hcone, zero_add]

lemma gBetti_completeMultipartite_prod (K : Type u) [Field K] :
    ∀ (k : ℕ) {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V),
      IsCompleteMultipartite H →
      gBetti K H k = 0 ∨
        ∃ parts : Fin (k + 1) → ℕ,
          (∑ i, parts i = Fintype.card V) ∧ gBetti K H k = ∏ i, (parts i - 1) := by
  intro k
  induction k with
  | zero =>
    intro V _ _ H hcm
    by_cases hne : Nonempty V
    · by_cases hadj : ∃ a b : V, H.Adj a b
      · left
        obtain ⟨a, b, hab⟩ := hadj
        apply gBetti_zero_eq_zero_of_adj_cover K H hab
        intro x
        by_cases hxa : H.Adj x a
        · exact Or.inl hxa
        · right
          exact (hcm x a hxa b).mpr hab
      · right
        push Not at hadj
        refine ⟨fun _ => Fintype.card V, by simp, ?_⟩
        simp only [Finset.prod_const, Finset.card_fin, Nat.zero_add, pow_one]
        exact gBetti_zero_eq_card_sub_one_of_edgeless K H hadj
    · left
      have : IsEmpty V := not_nonempty_iff.mp hne
      exact gBetti_eq_zero_of_isEmpty K H 0
  | succ k ih =>
    intro V _ _ H hcm
    classical
    by_cases hne : Nonempty V
    · obtain ⟨v⟩ := hne
      let Hrest := H.induce {x : V | H.Adj v x}
      have hcm_rest : IsCompleteMultipartite Hrest := by
        intro x y hxy z
        exact hcm x.1 y.1 hxy z.1
      have hstep := gBetti_completeMultipartite_succ K H hcm v k
      let S : Finset V := Finset.univ.filter (fun x : V => ¬ H.Adj v x)
      rcases ih Hrest hcm_rest with h0 | ⟨parts', hsum', hprod'⟩
      · left
        rw [hstep, h0, mul_zero]
      · right
        refine ⟨Fin.cons S.card parts', ?_, ?_⟩
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, hsum']
          have hcard_rest : Fintype.card ({x : V | H.Adj v x} : Set V) =
              (Finset.univ.filter (fun x : V => H.Adj v x)).card := by
            rw [Fintype.card_subtype]
            congr 1
          rw [hcard_rest]
          have hcompl := card_filter_add_card_filter_not (Finset.univ : Finset V) (fun x : V => H.Adj v x)
          rw [Finset.card_univ] at hcompl
          dsimp only [S]
          omega
        · rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hstep, hprod']
    · left
      have : IsEmpty V := not_nonempty_iff.mp hne
      exact gBetti_eq_zero_of_isEmpty K H (k + 1)

private lemma prod_le_balanced_aux (c : ℕ) (hc : 0 < c) (M : ℕ) :
    ∀ (pot : ℕ) (g : Fin c → ℕ),
      (∑ i, g i = M) → (∑ i, g i ^ 2 ≤ pot) →
      ∏ i, g i ≤ (M / c + 1) ^ (M % c) * (M / c) ^ (c - M % c) := by
  intro pot
  induction pot with
  | zero =>
    intro g hsum hpot
    have hg0 : ∀ i, g i = 0 := by
      intro i
      have hle : g i ^ 2 ≤ ∑ j, g j ^ 2 :=
        Finset.single_le_sum (f := fun j => g j ^ 2) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      have hsq0 : g i ^ 2 = 0 := by omega
      by_contra hne
      have : 1 ≤ g i := by omega
      nlinarith
    have hM0 : M = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero (fun i _ => hg0 i)
    subst hM0
    have hprod0 : ∏ i : Fin c, g i = 0 := by
      obtain ⟨i0⟩ : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hc
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (hg0 i0)
    rw [hprod0]
    exact Nat.zero_le _
  | succ pot ih =>
    intro g hsum hpot
    by_cases hgap : ∃ i j : Fin c, g i + 2 ≤ g j
    · obtain ⟨i, j, hij_le⟩ := hgap
      have hij : i ≠ j := by intro h; subst h; omega
      let g' : Fin c → ℕ := Function.update (Function.update g i (g i + 1)) j (g j - 1)
      have hgi' : g' i = g i + 1 := by simp [g', hij]
      have hgj' : g' j = g j - 1 := by simp [g']
      have hg_other : ∀ t : Fin c, t ≠ i → t ≠ j → g' t = g t := by
        intro t hti htj; simp [g', hti, htj]
      have hsum_split : ∀ (f : Fin c → ℕ),
          ∑ t : Fin c, f t = f i + f j + ∑ t ∈ (Finset.univ.erase i).erase j, f t := by
        intro f
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hj_mem]
        omega
      have hsum' : ∑ t, g' t = M := by
        rw [hsum_split g', ← hsum, hsum_split g, hgi', hgj']
        have hrest : ∑ t ∈ (Finset.univ.erase i).erase j, g' t =
            ∑ t ∈ (Finset.univ.erase i).erase j, g t := by
          apply Finset.sum_congr rfl
          intro t ht
          have htj : t ≠ j := (Finset.mem_erase.mp ht).1
          have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          exact hg_other t hti htj
        rw [hrest]
        omega
      have hpot' : ∑ t, g' t ^ 2 ≤ pot := by
        have hlt : ∑ t, g' t ^ 2 < ∑ t, g t ^ 2 := by
          rw [hsum_split (fun t => g' t ^ 2), hsum_split (fun t => g t ^ 2)]
          have hrest : ∑ t ∈ (Finset.univ.erase i).erase j, g' t ^ 2 =
              ∑ t ∈ (Finset.univ.erase i).erase j, g t ^ 2 := by
            apply Finset.sum_congr rfl
            intro t ht
            have htj : t ≠ j := (Finset.mem_erase.mp ht).1
            have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            rw [hg_other t hti htj]
          rw [hrest, hgi', hgj']
          have hpair : (g i + 1) ^ 2 + (g j - 1) ^ 2 < g i ^ 2 + g j ^ 2 := by
            zify [show 1 ≤ g j by omega]
            nlinarith
          omega
        omega
      have hprod_le : ∏ t, g t ≤ ∏ t, g' t := by
        have hprod_split : ∀ (f : Fin c → ℕ),
            ∏ t : Fin c, f t = (f i * f j) * ∏ t ∈ (Finset.univ.erase i).erase j, f t := by
          intro f
          have hj_mem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ hj_mem, mul_assoc]
        rw [hprod_split g, hprod_split g', hgi', hgj']
        have hrest : ∏ t ∈ (Finset.univ.erase i).erase j, g' t =
            ∏ t ∈ (Finset.univ.erase i).erase j, g t := by
          apply Finset.prod_congr rfl
          intro t ht
          have htj : t ≠ j := (Finset.mem_erase.mp ht).1
          have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          rw [hg_other t hti htj]
        rw [hrest]
        apply Nat.mul_le_mul_right
        zify [show 1 ≤ g j by omega]
        nlinarith
      exact hprod_le.trans (ih g' hsum' hpot')
    · push Not at hgap
      have hbal : ∀ i j : Fin c, g j ≤ g i + 1 := fun i j => by
        have := hgap i j; omega
      let q := M / c
      have hmod : c * q + M % c = M := Nat.div_add_mod M c
      have hrem_lt : M % c < c := Nat.mod_lt M hc
      have hrange : ∀ i : Fin c, g i = q ∨ g i = q + 1 := by
        intro i
        have hle : g i ≤ q + 1 := by
          by_contra hgt
          have hge2 : q + 2 ≤ g i := by omega
          have hall : ∀ j : Fin c, q + 1 ≤ g j := fun j => by
            have := hbal j i; omega
          have hsum_ge : c * (q + 1) ≤ ∑ j : Fin c, g j := by
            calc c * (q + 1) = ∑ _j : Fin c, (q + 1) := by simp
              _ ≤ ∑ j : Fin c, g j := Finset.sum_le_sum (fun j _ => hall j)
          rw [hsum] at hsum_ge
          nlinarith
        have hge : q ≤ g i := by
          by_contra hlt
          have hle_m1 : g i + 1 ≤ q := by omega
          have hall : ∀ j : Fin c, g j ≤ q := fun j => by
            have := hbal i j; omega
          have hsum_lt : ∑ j : Fin c, g j < c * q := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hrest : ∑ j ∈ Finset.univ.erase i, g j ≤ (c - 1) * q := by
              calc ∑ j ∈ Finset.univ.erase i, g j
                  ≤ ∑ _j ∈ Finset.univ.erase i, q := Finset.sum_le_sum (fun j _ => hall j)
                _ = (c - 1) * q := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                    Finset.card_fin, smul_eq_mul]
            have hc1 : c * q = q + (c - 1) * q := by
              have : c = 1 + (c - 1) := by omega
              conv_lhs => rw [this, add_mul, one_mul]
            omega
          rw [hsum] at hsum_lt
          omega
        omega
      let S : Finset (Fin c) := Finset.univ.filter (fun i => g i = q + 1)
      have hScard_le : S.card ≤ c := by
        calc S.card ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = c := Finset.card_fin c
      have hsum_S : ∑ i : Fin c, g i = c * q + S.card := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => g i = q + 1)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i => g i = q + 1), g i = S.card * (q + 1) := by
          calc ∑ i ∈ S, g i = ∑ _i ∈ S, (q + 1) :=
                Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
            _ = S.card * (q + 1) := by rw [Finset.sum_const, smul_eq_mul]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ g i = q + 1), g i = (c - S.card) * q := by
          have hcard_not : (Finset.univ.filter (fun i => ¬ g i = q + 1)).card = c - S.card := by
            have := card_filter_add_card_filter_not (Finset.univ : Finset (Fin c)) (fun i => g i = q + 1)
            rw [Finset.card_fin] at this
            dsimp only [S]
            omega
          calc ∑ i ∈ Finset.univ.filter (fun i => ¬ g i = q + 1), g i
              = ∑ _i ∈ Finset.univ.filter (fun i => ¬ g i = q + 1), q :=
                Finset.sum_congr rfl (fun i hi => by
                  have hne := (Finset.mem_filter.mp hi).2
                  exact (hrange i).resolve_right hne)
            _ = (c - S.card) * q := by rw [Finset.sum_const, hcard_not, smul_eq_mul]
        rw [h1, h2]
        have hc_split : c * q = S.card * q + (c - S.card) * q := by
          rw [← add_mul, Nat.add_sub_cancel' hScard_le]
        rw [hc_split, mul_add, mul_one]
        omega
      have hScard_eq : S.card = M % c := by
        rw [hsum] at hsum_S
        omega
      have hprod_eq : ∏ i : Fin c, g i = (q + 1) ^ S.card * q ^ (c - S.card) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => g i = q + 1)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i => g i = q + 1), g i = (q + 1) ^ S.card := by
          calc ∏ i ∈ S, g i = ∏ _i ∈ S, (q + 1) :=
                Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
            _ = (q + 1) ^ S.card := by rw [Finset.prod_const]
        have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ g i = q + 1), g i = q ^ (c - S.card) := by
          have hcard_not : (Finset.univ.filter (fun i => ¬ g i = q + 1)).card = c - S.card := by
            have := card_filter_add_card_filter_not (Finset.univ : Finset (Fin c)) (fun i => g i = q + 1)
            rw [Finset.card_fin] at this
            dsimp only [S]
            omega
          calc ∏ i ∈ Finset.univ.filter (fun i => ¬ g i = q + 1), g i
              = ∏ _i ∈ Finset.univ.filter (fun i => ¬ g i = q + 1), q :=
                Finset.prod_congr rfl (fun i hi => by
                  have hne := (Finset.mem_filter.mp hi).2
                  exact (hrange i).resolve_right hne)
            _ = q ^ (c - S.card) := by rw [Finset.prod_const, hcard_not]
        rw [h1, h2]
      rw [hprod_eq, hScard_eq]

lemma prod_sub_one_le_turan (n k : ℕ) (parts : Fin (k + 1) → ℕ)
    (hsum : ∑ i, parts i = n) :
    ∏ i, (parts i - 1) ≤
      ((n + k) / (k + 1) - 1) ^ (n % (k + 1)) *
      (n / (k + 1) - 1) ^ ((k + 1) - n % (k + 1)) := by
  by_cases hzero : ∃ i : Fin (k + 1), parts i ≤ 1
  · obtain ⟨i, hi⟩ := hzero
    have h0 : ∏ j : Fin (k + 1), (parts j - 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by omega)
    rw [h0]
    exact Nat.zero_le _
  · push Not at hzero
    have hge1 : ∀ i : Fin (k + 1), 1 ≤ parts i := fun i => by have := hzero i; omega
    have hn_ge : k + 1 ≤ n := by
      rw [← hsum]
      calc k + 1 = ∑ _i : Fin (k + 1), 1 := by simp
        _ ≤ ∑ i : Fin (k + 1), parts i := Finset.sum_le_sum (fun i _ => hge1 i)
    let M := n - (k + 1)
    let g : Fin (k + 1) → ℕ := fun i => parts i - 1
    have hg_sum : ∑ i, g i = M := by
      have hadd : (∑ i : Fin (k + 1), g i) + (k + 1) = ∑ i : Fin (k + 1), parts i := by
        calc (∑ i : Fin (k + 1), g i) + (k + 1)
            = (∑ i : Fin (k + 1), (parts i - 1)) + ∑ _i : Fin (k + 1), 1 := by simp [g]
          _ = ∑ i : Fin (k + 1), ((parts i - 1) + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin (k + 1), parts i :=
              Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hge1 i))
      omega
    have hk_pos : 0 < k + 1 := by omega
    have hbal := prod_le_balanced_aux (k + 1) hk_pos M (∑ i, g i ^ 2) g hg_sum le_rfl
    have hM_eq : n = M + (k + 1) := by omega
    have hdiv : M / (k + 1) = n / (k + 1) - 1 := by
      rw [hM_eq, Nat.add_div_right M hk_pos, Nat.add_sub_cancel]
    have hmod : M % (k + 1) = n % (k + 1) := by
      rw [hM_eq, Nat.add_mod_right]
    rw [hdiv, hmod] at hbal
    by_cases hrem : n % (k + 1) = 0
    · simp only [hrem, pow_zero, one_mul] at hbal ⊢
      exact hbal
    · have hceil : (n + k) / (k + 1) - 1 = n / (k + 1) - 1 + 1 := by
        have h1 := Nat.div_add_mod n (k + 1)
        have hlt := Nat.mod_lt n hk_pos
        have hpos : 1 ≤ n % (k + 1) := by omega
        have hge_div : 1 ≤ n / (k + 1) := by
          rw [Nat.le_div_iff_mul_le hk_pos]
          omega
        have hrew : n + k = (k + 1) * (n / (k + 1) + 1) + (n % (k + 1) - 1) := by
          rw [mul_add, mul_one]; omega
        have hrem_lt : n % (k + 1) - 1 < k + 1 := by omega
        have hq : (n + k) / (k + 1) = n / (k + 1) + 1 := by
          rw [hrew, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
        omega
      rw [hceil]
      exact hbal

end MultipartiteAndTuran

end Arxiv250221294

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_21294.main := by
  intro K _ n hn G k
  dsimp only
  rw [← Arxiv250221294.gBetti_eq_reducedBetti]
  cases k with
  | zero =>
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hle := Arxiv250221294.gBetti_zero_le K G
    have hmod1 : n % 1 = 0 := Nat.mod_one n
    simpa [Fintype.card_fin, hmod1] using hle
  | succ m =>
    obtain ⟨H, hcm, hle⟩ := Arxiv250221294.exists_completeMultipartite_ge K m
      (Arxiv250221294.numClasses G) G le_rfl
    rcases Arxiv250221294.gBetti_completeMultipartite_prod K (m + 1) H hcm with h0 | ⟨parts, hsum, hprod⟩
    · rw [h0] at hle
      exact hle.trans (Nat.zero_le _)
    · rw [Fintype.card_fin] at hsum
      exact hle.trans (hprod.le.trans (Arxiv250221294.prod_sub_one_le_turan n (m + 1) parts hsum))

