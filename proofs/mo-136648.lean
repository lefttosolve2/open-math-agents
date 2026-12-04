import OMAStatements.S_mo_136648

open Set SimpleGraph
open scoped BigOperators

namespace OMA.X_mo_136648

open OMA.S_mo_136648

variable {k : ℕ} {d : Fin k → ℕ}

lemma level_root : level (root d) = 0 := rfl

lemma level_zero_iff (v : Vertex d) : level v = 0 ↔ v = root d := by
  cases v <;> simp [level, root]

lemma level_le (v : Vertex d) : level v ≤ k := by
  cases v with
  | inl u => simp [level]
  | inr v => exact v.1.isLt

lemma dist_iso {G J : Graph d} (e : G ≃g J) (hc : G.Connected) (u v : Vertex d) :
    J.dist (e u) (e v) = G.dist u v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := (e.connected_iff.mp hc).exists_walk_length_eq_dist (e u) (e v)
  have h₁ := J.dist_le (p.map e.toHom)
  have h₂ := G.dist_le (q.map e.symm.toHom)
  rw [Walk.length_map, hp] at h₁
  exact le_antisymm h₁ (by simpa [hq] using h₂)

lemma conditions_iso {G J : Graph d} (e : G ≃g J) {trees : Bool} {cap : Option ℕ}
    (hg : graphConditions trees cap G) : graphConditions trees cap J := by
  obtain ⟨hc, hd, ht, hbound⟩ := hg
  have hj := e.connected_iff.mp hc
  have hDiam : J.diam = G.diam := by
    have hG := connected_iff_ediam_ne_top.mp hc
    have hJ := connected_iff_ediam_ne_top.mp hj
    obtain ⟨u, v, h⟩ := exists_dist_eq_diam (G := J)
    obtain ⟨a, b, h'⟩ := exists_dist_eq_diam (G := G)
    apply le_antisymm
    · rw [← h]
      simpa using (dist_iso e.symm hj u v).symm.trans_le (dist_le_diam hG)
    · rw [← h', ← dist_iso e hc]
      exact dist_le_diam hJ
  refine ⟨hj, hDiam.trans hd, fun h => e.isTree_iff.mp (ht h), fun c hc' j => ?_⟩
  have he := Set.ncard_congr' (e.symm.mapNeighborSet j)
  exact he.trans_le (hbound c hc' (e.symm j))

lemma profile_iso {G J : Graph d} (e : G ≃g J) (hc : G.Connected) (r : Vertex d) :
    profile d G r ↔ profile d J (e r) := by
  unfold profile
  have h (i : Fin k) : {v : Vertex d | G.dist r v = i.val + 1}.ncard =
      {v : Vertex d | J.dist (e r) v = i.val + 1}.ncard :=
    Set.ncard_congr' (e.toEquiv.subtypeEquiv (fun v => by simp [dist_iso e hc]))
  simp_rw [h]

lemma fixed_iff_dist {G : Graph d} (hc : G.Connected) :
    fixedLayers d G ↔ ∀ v : Vertex d, G.dist (root d) v = level v := by
  constructor
  · rintro ⟨hstep, hpred⟩ v
    have hwalk {u v : Vertex d} (p : G.Walk u v) : level v ≤ level u + p.length := by
      induction p with
      | nil => simp
      | cons h p ih =>
        have hs := hstep _ _ h.symm
        simp only [Walk.length_cons]
        omega
    have hex (v : Vertex d) : ∃ p : G.Walk (root d) v, p.length = level v := by
      generalize hn : level v = n
      induction n using Nat.strong_induction_on generalizing v with
      | h n ih =>
        by_cases hv : v = root d
        · subst v
          exact ⟨Walk.nil, hn⟩
        · obtain ⟨u, ha, hlu⟩ := hpred v hv
          obtain ⟨p, hp⟩ := ih (level u) (by omega) u rfl
          exact ⟨p.concat ha.symm, by simp [Walk.concat_eq_append, hp, hlu, hn]⟩
    obtain ⟨p, hp⟩ := hex v
    obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist (root d) v
    refine le_antisymm ((G.dist_le p).trans_eq hp) ?_
    simpa only [level_root, zero_add, hq] using hwalk q
  · intro h
    have hstep {u v : Vertex d} (huv : G.Adj u v) :
        G.dist (root d) u ≤ G.dist (root d) v + 1 := by
      have ht := hc.dist_triangle (u := root d) (v := v) (w := u)
      rwa [dist_eq_one_iff_adj.mpr huv.symm] at ht
    refine ⟨fun u v huv => by simpa only [h] using hstep huv, fun v hv => ?_⟩
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v (root d)
    cases p with
    | nil => exact (hv rfl).elim
    | @cons v u _ ha q =>
      have hu : G.dist (root d) u ≤ q.length := by rw [dist_comm]; exact G.dist_le q
      have hvu := hstep ha
      simp only [Walk.length_cons, dist_comm (u := v) (v := root d), h] at hp hu hvu
      exact ⟨u, ha, by omega⟩

noncomputable def indexDist (G : Graph d) (hc : G.Connected) (hd : G.diam = k)
    (r v : Vertex d) : Fin (k + 1) :=
  ⟨G.dist r v, Nat.lt_succ_of_le ((dist_le_diam (connected_iff_ediam_ne_top.mp hc)).trans_eq hd)⟩

def indexLevel (v : Vertex d) : Fin (k + 1) := ⟨level v, Nat.lt_succ_of_le (level_le v)⟩

abbrev distanceFiber (G : Graph d) (r : Vertex d) (n : ℕ) := {v : Vertex d // G.dist r v = n}

abbrev levelFiber (d : Fin k → ℕ) (n : ℕ) := {v : Vertex d // level v = n}

lemma card_dist_zero {G : Graph d} (hc : G.Connected) (r : Vertex d) :
    Nat.card (distanceFiber G r 0) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun u v => Subtype.ext ?_⟩, ⟨⟨r, G.dist_self⟩⟩⟩
  exact ((hc.dist_eq_zero_iff).mp u.2).symm.trans ((hc.dist_eq_zero_iff).mp v.2)

lemma card_level_zero (d : Fin k → ℕ) : Nat.card (levelFiber d 0) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun u v => Subtype.ext ?_⟩, ⟨⟨root d, level_root⟩⟩⟩
  exact ((level_zero_iff _).mp u.2).trans ((level_zero_iff _).mp v.2).symm

noncomputable def levelFiberEquiv (d : Fin k → ℕ) (i : Fin k) : Fin (d i) ≃ levelFiber d (i.val + 1) :=
  Equiv.ofBijective (fun j => ⟨Sum.inr ⟨i, j⟩, rfl⟩) (by
    constructor
    · intro a b hab
      simpa using congrArg Subtype.val hab
    · rintro ⟨u | ⟨j, a⟩, hu⟩
      · simp [level] at hu
      · have hji : j = i := Fin.ext (Nat.add_right_cancel hu)
        subst j
        exact ⟨a, rfl⟩)

lemma card_level_succ (d : Fin k → ℕ) (i : Fin k) :
    Nat.card (levelFiber d (i.val + 1)) = d i :=
  (Nat.card_congr (levelFiberEquiv d i).symm).trans (Nat.card_fin _)

lemma fixed_profile {G : Graph d} (hc : G.Connected) (hf : fixedLayers d G) :
    profile d G (root d) := by
  intro i
  have heq : {v : Vertex d | G.dist (root d) v = i.val + 1} =
      {v : Vertex d | level v = i.val + 1} := by simp_rw [(fixed_iff_dist hc).mp hf]
  rw [heq]
  exact card_level_succ d i

def Matching {A B I : Type*} (f : A → I) (g : B → I) :=
  {p : A ≃ B // ∀ x, f x = g (p x)}

def matchingEquiv {A B I : Type*} (f : A → I) (g : B → I) :
    Matching f g ≃ (∀ i : I, {a // f a = i} ≃ {b // g b = i}) where
  toFun p i := p.val.subtypeEquiv (fun a => by rw [← p.property a])
  invFun e :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
      fun a => ((e (f a)) ⟨a, rfl⟩).property.symm⟩
  left_inv p := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv e := by
    funext i
    apply Equiv.ext
    rintro ⟨a, rfl⟩
    rfl

lemma equiv_card_factorial {A B : Type*} [Finite A] [Finite B] (h : Nat.card A = Nat.card B) :
    Nat.card (A ≃ B) = (Nat.card B).factorial := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  have e : A ≃ B := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)
  rw [Nat.card_congr (Equiv.equivCongr e (Equiv.refl B))]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

abbrev layerLabel (G : Graph d) (r : Vertex d) :=
  {p : Equiv.Perm (Vertex d) // ∀ v, G.dist r v = level (p v)}

def index_eq_level {G : Graph d} (hc : G.Connected) (hd : G.diam = k) (r : Vertex d) :
    layerLabel G r ≃ Matching (indexDist G hc hd r) (indexLevel (d := d)) :=
  Equiv.subtypeEquivRight (fun p => by
    exact ⟨fun h v => Fin.ext (h v), fun h v => congrArg Fin.val (h v)⟩)

lemma card_layerLabel {G : Graph d} (hc : G.Connected) (hd : G.diam = k) {r : Vertex d}
    (hp : profile d G r) :
    Nat.card (layerLabel G r) = ∏ i : Fin k, (d i).factorial := by
  classical
  let f := indexDist G hc hd r
  let g := indexLevel (d := d)
  have hf (i : Fin (k + 1)) : {v // f v = i} ≃ distanceFiber G r i.val :=
    Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)
  have hg (i : Fin (k + 1)) : {v // g v = i} ≃ levelFiber d i.val :=
    Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)
  have hFact (i : Fin (k + 1)) :
      Nat.card ({v // f v = i} ≃ {v // g v = i}) = (Nat.card (levelFiber d i.val)).factorial := by
    rw [Nat.card_congr (Equiv.equivCongr (hf i) (hg i))]
    apply equiv_card_factorial
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.val_zero, card_dist_zero hc, card_level_zero]
    · rw [Fin.val_succ, card_level_succ]
      exact hp j
  rw [Nat.card_congr (index_eq_level hc hd r), Nat.card_congr (matchingEquiv f g), Nat.card_pi]
  simp_rw [hFact]
  rw [Fin.prod_univ_succ, Fin.val_zero, card_level_zero, Nat.factorial_one, one_mul]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Fin.val_succ, card_level_succ]


abbrev RootedIso (rooted : Bool) (G J : Graph d) :=
  {e : G ≃g J // rooted = true → e (root d) = root d}

abbrev Eligible (rooted : Bool) (G : Graph d) :=
  {r : Vertex d // (rooted = true → r = root d) ∧ profile d G r}

abbrev Layered (rooted : Bool) (G : Graph d) :=
  {J : Graph d // J ∈ isoClass d rooted G ∧ fixedLayers d J}

abbrev LabelChoice (rooted : Bool) (G : Graph d) :=
  Σ r : Eligible rooted G, layerLabel G r.val

abbrev IsoChoice (rooted : Bool) (G : Graph d) :=
  Σ J : Layered rooted G, RootedIso rooted G J.val

def rootedSymm {rooted : Bool} {G J : Graph d} (e : RootedIso rooted G J) :
    RootedIso rooted J G :=
  ⟨e.val.symm, fun h => e.val.toEquiv.symm_apply_eq.mpr (e.property h).symm⟩

def rootedTrans {rooted : Bool} {G J H : Graph d} (e : RootedIso rooted G J)
    (f : RootedIso rooted J H) : RootedIso rooted G H :=
  ⟨e.val.trans f.val, fun h => (congrArg f.val (e.property h)).trans (f.property h)⟩

lemma layerLabel_root {G : Graph d} {r : Vertex d} (p : layerLabel G r) :
    p.val r = root d :=
  (level_zero_iff _).mp ((p.property r).symm.trans G.dist_self)

lemma labelChoice_injective (rooted : Bool) (G : Graph d) :
    Function.Injective (fun x : LabelChoice rooted G => x.2.val) := by
  intro x y h
  change x.2.val = y.2.val at h
  have hr : x.1 = y.1 := Subtype.ext (x.2.val.injective (by
    rw [layerLabel_root x.2, h, layerLabel_root y.2]))
  cases x with
  | mk r p =>
    cases y with
    | mk s q =>
      change r = s at hr
      subst s
      exact congrArg (Sigma.mk r) (Subtype.ext h)

lemma map_eq_target {G J : Graph d} (e : G ≃g J) : G.map e.toEquiv = J := by
  apply SimpleGraph.ext
  funext x y
  obtain ⟨u, rfl⟩ := e.toEquiv.surjective x
  obtain ⟨v, rfl⟩ := e.toEquiv.surjective y
  exact propext ((map_adj_apply (f := e.toEquiv.toEmbedding)).trans e.map_adj_iff.symm)

lemma isoChoice_injective (rooted : Bool) (G : Graph d) :
    Function.Injective (fun x : IsoChoice rooted G => x.2.val.toEquiv) := by
  intro x y hp
  have hj : x.1 = y.1 := Subtype.ext ((map_eq_target x.2.val).symm.trans
    ((congrArg (fun p : Equiv.Perm (Vertex d) => G.map p) hp).trans (map_eq_target y.2.val)))
  cases x with
  | mk J e =>
    cases y with
    | mk H f =>
      change J = H at hj
      subst H
      apply congrArg (Sigma.mk J)
      exact Subtype.ext (RelIso.ext (fun u => congrFun (congrArg Equiv.toFun hp) u))

def labelToIso {rooted : Bool} {G : Graph d} (hc : G.Connected) (x : LabelChoice rooted G) :
    IsoChoice rooted G := by
  let p := x.2.val
  let e := Iso.map p G
  have hr : e x.1.val = root d := layerLabel_root x.2
  have he : RootedIso rooted G (G.map p) :=
    ⟨e, fun h => (congrArg e (x.1.property.1 h).symm).trans hr⟩
  have hfix : fixedLayers d (G.map p) := by
    apply (fixed_iff_dist (e.connected_iff.mp hc)).mpr
    intro v
    obtain ⟨u, rfl⟩ := p.surjective v
    change (G.map p).dist (root d) (e u) = level (p u)
    rw [← hr, dist_iso e hc]
    exact x.2.property u
  exact ⟨⟨G.map p, ⟨he.val, he.property⟩, hfix⟩, he⟩

def isoToLabel {rooted : Bool} {G : Graph d} (hc : G.Connected) (x : IsoChoice rooted G) :
    LabelChoice rooted G := by
  let e := x.2.val
  let r := e.symm (root d)
  have hr : e r = root d := e.toEquiv.apply_symm_apply _
  have hp : profile d G r := by
    apply (profile_iso e hc r).mpr
    rw [hr]
    exact fixed_profile (e.connected_iff.mp hc) x.1.property.2
  have hrfix : rooted = true → r = root d :=
    fun h => e.toEquiv.symm_apply_eq.mpr (x.2.property h).symm
  have hlabel : layerLabel G r := ⟨e.toEquiv, fun v => by
    rw [← dist_iso e hc, hr, (fixed_iff_dist (e.connected_iff.mp hc)).mp x.1.property.2]
    rfl⟩
  exact ⟨⟨r, hrfix, hp⟩, hlabel⟩

def labelIsoEquiv {rooted : Bool} {G : Graph d} (hc : G.Connected) :
    LabelChoice rooted G ≃ IsoChoice rooted G where
  toFun := labelToIso hc
  invFun := isoToLabel hc
  left_inv _ := labelChoice_injective rooted G rfl
  right_inv _ := isoChoice_injective rooted G rfl

def autPermEquiv {rooted : Bool} (G : Graph d) :
    {p : Equiv.Perm (Vertex d) | (rooted = true → p (root d) = root d) ∧
      ∀ u v, G.Adj (p u) (p v) ↔ G.Adj u v} ≃ RootedIso rooted G G where
  toFun p := ⟨⟨p.val, p.property.2 _ _⟩, p.property.1⟩
  invFun e := ⟨e.val.toEquiv, e.property, fun _ _ => e.val.map_adj_iff⟩
  left_inv _ := rfl
  right_inv _ := rfl

def autIsoEquiv {rooted : Bool} {G J : Graph d} (e : RootedIso rooted G J) :
    RootedIso rooted J J ≃ RootedIso rooted G J where
  toFun a := rootedTrans e a
  invFun j := rootedTrans (rootedSymm e) j
  left_inv a := Subtype.ext (RelIso.ext fun u => by
    change a.val (e.val (e.val.symm u)) = a.val u
    simp)
  right_inv j := Subtype.ext (RelIso.ext fun u => by
    change j.val (e.val.symm (e.val u)) = j.val u
    simp)

lemma card_iso {rooted : Bool} {G J : Graph d} (e : RootedIso rooted G J) :
    Nat.card (RootedIso rooted G J) = automorphisms d rooted J := by
  rw [Nat.card_congr (autIsoEquiv e).symm, Nat.card_congr (autPermEquiv J).symm]
  rfl

def eligibleEquiv {rooted : Bool} {G J : Graph d} (hc : G.Connected) (e : RootedIso rooted G J) :
    Eligible rooted G ≃ Eligible rooted J :=
  e.val.toEquiv.subtypeEquiv fun r => and_congr
    ⟨fun hr h => (congrArg e.val (hr h)).trans (e.property h),
      fun hr h => e.val.injective ((hr h).trans (e.property h).symm)⟩
    (profile_iso e.val hc r)

lemma eligible_card_denominator {rooted : Bool} {G : Graph d} (h : Nonempty (Eligible rooted G)) :
    (Nat.card (Eligible rooted G) : ℚ) =
      if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ) := by
  split_ifs with hr
  · have hs : Subsingleton (Eligible rooted G) := ⟨fun i j =>
      Subtype.ext ((i.property.1 hr).trans (j.property.1 hr).symm)⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hs, h⟩]
    norm_num
  · have he : Eligible rooted G ≃ {v : Vertex d | profile d G v} :=
      Equiv.subtypeEquivRight (fun v => by simp [hr])
    rw [Nat.card_congr he, Nat.card_coe_set_eq]

lemma count_labels (rooted : Bool) {G : Graph d} (hc : G.Connected) (hd : G.diam = k) :
    Nat.card (IsoChoice rooted G) =
      Nat.card (Eligible rooted G) * ∏ i : Fin k, (d i).factorial := by
  classical
  rw [Nat.card_congr (labelIsoEquiv hc).symm, Nat.card_sigma]
  simp_rw [fun r : Eligible rooted G => card_layerLabel hc hd r.property.2]
  simp [Nat.card_eq_fintype_card]

lemma iso_class_equal {rooted : Bool} {G J : Graph d} :
    isoClass d rooted G = isoClass d rooted J ↔ J ∈ isoClass d rooted G := by
  constructor
  · intro h
    rw [h]
    exact ⟨RelIso.refl _, fun _ => rfl⟩
  · rintro ⟨e, h⟩
    let er : RootedIso rooted G J := ⟨e, h⟩
    ext H
    constructor
    · rintro ⟨f, hf⟩
      let fr : RootedIso rooted J H := rootedTrans (rootedSymm er) ⟨f, hf⟩
      exact ⟨fr.val, fr.property⟩
    · rintro ⟨f, hf⟩
      let fr : RootedIso rooted G H := rootedTrans er ⟨f, hf⟩
      exact ⟨fr.val, fr.property⟩


noncomputable def goodGraphs (d : Fin k → ℕ) (trees : Bool) (cap : Option ℕ) : Finset (Graph d) := by
  classical
  exact Finset.univ.filter (fun G => graphConditions trees cap G ∧ fixedLayers d G)

lemma mem_goodGraphs {trees : Bool} {cap : Option ℕ} {G : Graph d} :
    G ∈ goodGraphs d trees cap ↔ graphConditions trees cap G ∧ fixedLayers d G := by
  classical
  simp [goodGraphs]

noncomputable def weight (d : Fin k → ℕ) (rooted : Bool) (G : Graph d) : ℚ :=
  (automorphisms d rooted G : ℚ) /
    (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ))

lemma root_witness {rooted trees : Bool} {cap : Option ℕ} {G : Graph d}
    (hG : G ∈ goodGraphs d trees cap) : Nonempty (Eligible rooted G) := by
  have h := mem_goodGraphs.mp hG
  exact ⟨⟨root d, fun _ => rfl, fixed_profile h.1.1 h.2⟩⟩

lemma classes_image (d : Fin k → ℕ) (rooted trees : Bool) (cap : Option ℕ) :
    (isoClass d rooted '' {G : Graph d | graphConditions trees cap G ∧
      ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G r}) =
    (↑((goodGraphs d trees cap).image (isoClass d rooted)) : Set (Set (Graph d))) := by
  classical
  ext A
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨G, ⟨hG, r, hr, hp⟩, hA⟩
    have hpos : 0 < Nat.card (layerLabel G r) := by
      rw [card_layerLabel hG.1 hG.2.1 hp]
      exact Finset.prod_pos (fun i _ => Nat.factorial_pos _)
    obtain ⟨lab⟩ := (Nat.card_pos_iff.mp hpos).1
    let pair : IsoChoice rooted G := labelToIso hG.1 ⟨⟨r, hr, hp⟩, lab⟩
    have hJ := conditions_iso pair.2.val hG
    exact ⟨pair.1.val, mem_goodGraphs.mpr ⟨hJ, pair.1.property.2⟩,
      (iso_class_equal.mpr pair.1.property.1).symm.trans hA⟩
  · rintro ⟨G, hG, hA⟩
    obtain ⟨r⟩ := root_witness (rooted := rooted) hG
    exact ⟨G, ⟨(mem_goodGraphs.mp hG).1, r.val, r.property⟩, hA⟩

noncomputable def classFiber (d : Fin k → ℕ) (rooted trees : Bool) (cap : Option ℕ)
    (A : Set (Graph d)) : Finset (Graph d) := by
  classical
  exact (goodGraphs d trees cap).filter (fun G => isoClass d rooted G = A)

lemma classFiber_iff {G J : Graph d} {rooted trees : Bool} {cap : Option ℕ}
    (hG : graphConditions trees cap G) :
    J ∈ classFiber d rooted trees cap (isoClass d rooted G) ↔
      J ∈ isoClass d rooted G ∧ fixedLayers d J := by
  classical
  simp only [classFiber, Finset.mem_filter, mem_goodGraphs]
  constructor
  · rintro ⟨hJ, heq⟩
    exact ⟨iso_class_equal.mp heq.symm, hJ.2⟩
  · rintro ⟨h, hf⟩
    obtain ⟨e, he⟩ := h
    exact ⟨⟨conditions_iso e hG, hf⟩, (iso_class_equal.mpr ⟨e, he⟩).symm⟩

lemma count_fiber_aut {rooted trees : Bool} {cap : Option ℕ} {G : Graph d}
    (hG : graphConditions trees cap G) :
    ∑ J ∈ classFiber d rooted trees cap (isoClass d rooted G), automorphisms d rooted J =
      Nat.card (IsoChoice rooted G) := by
  classical
  let F := classFiber d rooted trees cap (isoClass d rooted G)
  let e : (F : Set (Graph d)) ≃ Layered rooted G :=
    Equiv.subtypeEquivRight (fun _ => classFiber_iff hG)
  let : Fintype (Layered rooted G) := Fintype.ofFinite _
  let : ∀ J : Layered rooted G, Finite (RootedIso rooted G J.val) :=
    fun _ => Finite.of_injective (fun j => j.val.toEquiv)
      (fun _ _ hj => Subtype.ext (RelIso.ext (fun v => congrFun (congrArg Equiv.toFun hj) v)))
  change ∑ J ∈ F, automorphisms d rooted J = _
  rw [← Finset.sum_coe_sort, Nat.card_sigma]
  apply Fintype.sum_equiv e
  intro J
  obtain ⟨f, hf⟩ := (e J).property.1
  exact (card_iso ⟨f, hf⟩).symm

lemma weighted_fiber {rooted trees : Bool} {cap : Option ℕ} {G : Graph d}
    (hG : G ∈ goodGraphs d trees cap) :
    ∑ J ∈ classFiber d rooted trees cap (isoClass d rooted G), weight d rooted J =
      ∏ i : Fin k, ((d i).factorial : ℚ) := by
  classical
  have hgc := (mem_goodGraphs.mp hG).1
  have hn : 0 < Nat.card (Eligible rooted G) := by
    have : Nonempty (Eligible rooted G) := root_witness hG
    exact Nat.card_pos
  calc
    _ = ∑ J ∈ classFiber d rooted trees cap (isoClass d rooted G),
        (automorphisms d rooted J : ℚ) / (Nat.card (Eligible rooted G) : ℚ) := by
      apply Finset.sum_congr rfl
      intro J hJ
      obtain ⟨e, he⟩ := ((classFiber_iff hgc).mp hJ).1
      have hrJ : Nonempty (Eligible rooted J) := by
        have hmem : J ∈ goodGraphs d trees cap := by
          simpa only [classFiber, Finset.mem_filter] using And.left (Finset.mem_filter.mp hJ)
        exact root_witness hmem
      unfold weight
      rw [← eligible_card_denominator hrJ, ← Nat.card_congr (eligibleEquiv hgc.1 ⟨e, he⟩)]
    _ = ∏ i : Fin k, ((d i).factorial : ℚ) := by
      rw [← Finset.sum_div, ← Nat.cast_sum, count_fiber_aut hgc, count_labels rooted hgc.1 hgc.2.1]
      push_cast
      rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')]

lemma graph_count (d : Fin k → ℕ) (rooted trees : Bool) (cap : Option ℕ) :
    (classCount d rooted trees cap : ℚ) = labeledSum d rooted trees cap := by
  classical
  let S := goodGraphs d trees cap
  let T := S.image (isoClass d rooted)
  let f := weight d rooted
  let U : ℚ := ∏ i : Fin k, ((d i).factorial : ℚ)
  have hU : U ≠ 0 := ne_of_gt (Finset.prod_pos (fun _ _ => by positivity))
  have hClass : classCount d rooted trees cap = T.card := by
    unfold classCount
    rw [classes_image]
    exact Set.ncard_coe_finset T
  have hSum : labeledSum d rooted trees cap = (∑ J ∈ S, f J) / U := by
    unfold labeledSum
    simp only [S, goodGraphs, Finset.sum_filter, U, f, weight]
  rw [hClass, hSum]
  apply (eq_div_iff hU).mpr
  calc
    (T.card : ℚ) * U = ∑ A ∈ T, U := by simp
    _ = ∑ A ∈ T, ∑ J ∈ classFiber d rooted trees cap A, f J := by
      apply Finset.sum_congr rfl
      intro A hA
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hA
      exact (weighted_fiber hG).symm
    _ = ∑ J ∈ S, f J := Finset.sum_fiberwise_of_maps_to
      (fun J hJ => Finset.mem_image_of_mem (isoClass d rooted) hJ) f

end OMA.X_mo_136648

theorem OMA.solution : type_of% @OMA.S_mo_136648.main := by
  intro k d c
  exact ⟨OMA.X_mo_136648.graph_count d true true none,
    OMA.X_mo_136648.graph_count d true true (some c),
    OMA.X_mo_136648.graph_count d false false none⟩
