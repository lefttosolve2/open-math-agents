import OMAStatements.S_mo_260319

-- Problem: mo-260319 (statement written in this run, statements/mo-260319.lean)
-- Credit: @julianibarz

namespace OMA.MO260319

variable {V : Type*}

noncomputable def componentCount (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

def constantSpace (G : SimpleGraph V) : Submodule ℚ (V → ℚ) where
  carrier := {f | ∀ ⦃u v⦄, G.Adj u v → f u = f v}
  add_mem' := by
    intro f g hf hg u v huv
    exact congrArg₂ (· + ·) (hf huv) (hg huv)
  zero_mem' := by
    change ∀ ⦃u v : V⦄, G.Adj u v → (0 : V → ℚ) u = (0 : V → ℚ) v
    intro u v h
    rfl
  smul_mem' := by
    intro a f hf u v huv
    exact congrArg (a * ·) (hf huv)

lemma constant_reachable {G : SimpleGraph V} (f : constantSpace G) {u v : V}
    (h : G.Reachable u v) : f.val u = f.val v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (f.property h).trans ih

-- A function constant on edges is freely specified by one value per component.
lemma componentCount_eq_finrank [Fintype V] (G : SimpleGraph V) :
    componentCount G = Module.finrank ℚ (constantSpace G) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let e : (G.ConnectedComponent → ℚ) ≃ₗ[ℚ] constantSpace G :=
    { toFun := fun f => ⟨fun v => f (G.connectedComponentMk v),
        fun _ _ h => congrArg f (SimpleGraph.ConnectedComponent.sound h.reachable)⟩
      invFun := fun f => Quot.lift f.val (fun _ _ h => constant_reachable f h)
      left_inv := by
        intro f
        funext C
        induction C using SimpleGraph.ConnectedComponent.ind with
        | h v => rfl
      right_inv := by intro f; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he := e.finrank_eq
  simpa [componentCount, Nat.card_eq_fintype_card, Module.finrank_pi] using he

lemma constantSpace_anti {G H : SimpleGraph V} (h : G ≤ H) :
    constantSpace H ≤ constantSpace G := fun _ hf _ _ he => hf (h he)

lemma constantSpace_sup (G H : SimpleGraph V) :
    constantSpace (G ⊔ H) = constantSpace G ⊓ constantSpace H := by
  ext f
  constructor
  · intro hf
    exact ⟨constantSpace_anti le_sup_left hf, constantSpace_anti le_sup_right hf⟩
  · rintro ⟨hg, hh⟩ u v (he | he)
    · exact hg he
    · exact hh he

lemma constantSpace_dim_eq [Fintype V] (G H : SimpleGraph V) :
    componentCount G + componentCount H =
      Module.finrank ℚ ↥(constantSpace G ⊔ constantSpace H) + componentCount (G ⊔ H) := by
  rw [componentCount_eq_finrank G, componentCount_eq_finrank H,
    componentCount_eq_finrank (G ⊔ H), constantSpace_sup G H]
  exact (Submodule.finrank_sup_add_finrank_inf_eq (constantSpace G) (constantSpace H)).symm

-- Adding edges imposes linear equations on functions on the vertex set.
lemma componentCount_supermodular [Fintype V] (G H : SimpleGraph V) :
    componentCount G + componentCount H ≤ componentCount (G ⊓ H) + componentCount (G ⊔ H) := by
  rw [constantSpace_dim_eq G H, componentCount_eq_finrank (G ⊓ H)]
  have hle : constantSpace G ⊔ constantSpace H ≤ constantSpace (G ⊓ H) :=
    sup_le (constantSpace_anti inf_le_left) (constantSpace_anti inf_le_right)
  exact Nat.add_le_add_right (Submodule.finrank_mono hle) _

-- Keep the deleted vertices as isolates so all graphs use the same vertex type.
def prune (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ S ∧ v ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma prune_anti (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) :
    prune G T ≤ prune G S := fun _ _ he =>
  ⟨he.1, fun hm => he.2.1 (h hm), fun hm => he.2.2 (h hm)⟩

noncomputable def removedCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  componentCount (G.induce ((S : Set V)ᶜ))

lemma componentCount_prune [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    componentCount (prune G S) = removedCount G S + S.card := by
  classical
  let I := (S : Set V)ᶜ
  let _ : Fintype ↥I := Fintype.ofFinite _
  let H := G.induce I
  let e : constantSpace (prune G S) ≃ₗ[ℚ] constantSpace H × (↥S → ℚ) :=
    { toFun := fun f =>
        (⟨fun x => f.val x, fun u v h => f.property ⟨h, u.property, v.property⟩⟩,
        fun x => f.val x)
      invFun := fun f =>
        ⟨fun x => if hx : x ∈ S then f.2 ⟨x, hx⟩ else f.1.val ⟨x, hx⟩,
          by
            intro u v h
            change G.Adj u v ∧ u ∉ S ∧ v ∉ S at h
            simp only [dif_neg h.2.1, dif_neg h.2.2]
            exact f.1.property (show H.Adj ⟨u, h.2.1⟩ ⟨v, h.2.2⟩ from h.1)⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        change (if hx : x ∈ S then f.val x else f.val x) = f.val x
        by_cases hx : x ∈ S <;> simp [hx]
      right_inv := by
        intro f
        apply Prod.ext
        · apply Subtype.ext
          funext x
          exact dif_neg x.property
        · funext x
          exact dif_pos x.property
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [componentCount_eq_finrank, e.finrank_eq, Module.finrank_prod,
    ← componentCount_eq_finrank, Module.finrank_pi]
  simp [removedCount, H, I]

lemma count_of_separates [Fintype V] (G : SimpleGraph V) (P : V → Prop)
    (u v : V) (hu : P u) (hv : ¬ P v)
    (h : ∀ ⦃x y⦄, G.Adj x y → (P x ↔ P y)) :
    2 ≤ componentCount G := by
  have preserve {x y : V} (hr : G.Reachable x y) : P x → P y := by
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact id
    | cons he _ ih => exact fun hx => ih ((h he).mp hx)
  have hn : G.connectedComponentMk u ≠ G.connectedComponentMk v :=
    fun he => hv (preserve (SimpleGraph.ConnectedComponent.exact he) hu)
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [componentCount, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨_, _, hn⟩⟩

lemma reachable_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ ⦃u v⦄, G.Adj u v → H.Reachable (f u) (f v)) {x y : V}
    (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons he _ ih => exact (hf he).trans ih

section

variable [DecidableEq V]

def Cut (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, removedCount G (S.erase v) < removedCount G S

def Essential (G : SimpleGraph V) (S : Finset V) (a : V) : Prop :=
  ∃ u v : V, u ∉ S ∧ v ∉ S ∧ G.Adj a u ∧ G.Adj a v ∧ ¬ (prune G S).Reachable u v

lemma reachable_induce_iff (G : SimpleGraph V) (S : Finset V) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) :
    (G.induce ((S : Set V)ᶜ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔
      (prune G S).Reachable u v := by
  constructor
  · intro hr
    refine reachable_map (G := G.induce ((S : Set V)ᶜ)) Subtype.val (fun x y he => ?_) hr
    exact (show (prune G S).Adj x.val y.val from ⟨he, x.property, y.property⟩).reachable
  · intro hr
    let f (x : V) : ↥((S : Set V)ᶜ) :=
      if hx : x ∈ S then ⟨u, hu⟩ else ⟨x, hx⟩
    have hm := reachable_map f (G := prune G S) (H := G.induce ((S : Set V)ᶜ))
      (fun x y he => by
        change G.Adj x y ∧ x ∉ S ∧ y ∉ S at he
        have hh : (G.induce ((S : Set V)ᶜ)).Adj ⟨x, he.2.1⟩ ⟨y, he.2.2⟩ := he.1
        simpa [f, he.2.1, he.2.2] using hh.reachable) hr
    simpa [f, hu, hv] using hm

lemma reach_erase_of_not_essential (G : SimpleGraph V) (S : Finset V) {a u v : V}
    (ha : a ∈ S) (hu : u ∉ S) (hv : v ∉ S) (hno : ¬ Essential G S a)
    (h : (prune G (S.erase a)).Reachable u v) : (prune G S).Reachable u v := by
  classical
  have old_mem {x : V} (hx : x ∉ S.erase a) (hne : x ≠ a) : x ∉ S :=
    fun hs => hx (Finset.mem_erase.mpr ⟨hne, hs⟩)
  by_cases hex : ∃ b, b ∉ S ∧ G.Adj a b
  · obtain ⟨b, hb, hab⟩ := hex
    let f (x : V) := if x = a then b else x
    have hf : ∀ ⦃x y⦄, (prune G (S.erase a)).Adj x y →
        (prune G S).Reachable (f x) (f y) := by
      intro x y he
      change G.Adj x y ∧ x ∉ S.erase a ∧ y ∉ S.erase a at he
      by_cases hx : x = a
      · subst x
        have hy := he.1.ne.symm
        have hr : (prune G S).Reachable b y := by
          by_contra hn
          exact hno ⟨b, y, hb, old_mem he.2.2 hy, hab, he.1, hn⟩
        simpa [f, hy] using hr
      · by_cases hy : y = a
        · subst y
          have hr : (prune G S).Reachable b x := by
            by_contra hn
            exact hno ⟨b, x, hb, old_mem he.2.1 hx, hab, he.1.symm, hn⟩
          simpa [f, hx] using hr.symm
        · have hh : (prune G S).Adj x y := ⟨he.1, old_mem he.2.1 hx, old_mem he.2.2 hy⟩
          simpa [f, hx, hy] using hh.reachable
    have hua : u ≠ a := fun hh => hu (hh.symm ▸ ha)
    have hva : v ≠ a := fun hh => hv (hh.symm ▸ ha)
    simpa [f, hua, hva] using reachable_map f hf h
  · refine reachable_map id (fun x y he => ?_) h
    change G.Adj x y ∧ x ∉ S.erase a ∧ y ∉ S.erase a at he
    have hx : x ≠ a := by
      intro hx
      subst x
      exact hex ⟨y, old_mem he.2.2 he.1.ne.symm, he.1⟩
    have hy : y ≠ a := by
      intro hy
      subst y
      exact hex ⟨x, old_mem he.2.1 he.1.ne, he.1.symm⟩
    exact (show (prune G S).Adj x y from
      ⟨he.1, old_mem he.2.1 hx, old_mem he.2.2 hy⟩).reachable

-- Restoring a vertex decreases the count exactly when it merges two components.
lemma essential_iff [Fintype V] (G : SimpleGraph V) (S : Finset V) {a : V} (ha : a ∈ S) :
    Essential G S a ↔ removedCount G (S.erase a) < removedCount G S := by
  classical
  let A := G.induce ((S : Set V)ᶜ)
  let B := G.induce (((S.erase a : Finset V) : Set V)ᶜ)
  let j : A →g B := (G.induceHomOfLE
    (s := (S : Set V)ᶜ) (s' := ((S.erase a : Finset V) : Set V)ᶜ)
    (fun _ hx h => hx (Finset.mem_of_mem_erase h))).toHom
  let f := SimpleGraph.ConnectedComponent.map j
  let _ : Fintype A.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype B.ConnectedComponent := Fintype.ofFinite _
  change Essential G S a ↔ componentCount B < componentCount A
  simp only [componentCount, Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨u, v, hu, hv, hau, hav, hn⟩
    let x : ↥((S : Set V)ᶜ) := ⟨u, hu⟩
    let y : ↥((S : Set V)ᶜ) := ⟨v, hv⟩
    let z : ↥(((S.erase a : Finset V) : Set V)ᶜ) := ⟨a, Finset.notMem_erase a S⟩
    have hzx : B.Adj z (j x) := hau
    have hzy : B.Adj z (j y) := hav
    have hs : Function.Surjective f := by
      intro C
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h w =>
        by_cases hw : w.val ∈ S
        · have hwa : w.val = a := by
            by_contra hne
            exact w.property (Finset.mem_erase.mpr ⟨hne, hw⟩)
          have hwz : w = z := Subtype.ext hwa
          subst w
          exact ⟨A.connectedComponentMk x, SimpleGraph.ConnectedComponent.sound hzx.symm.reachable⟩
        · exact ⟨A.connectedComponentMk ⟨w.val, hw⟩,
            congrArg B.connectedComponentMk (Subtype.ext rfl)⟩
    have hnxy : A.connectedComponentMk x ≠ A.connectedComponentMk y := by
      intro he
      exact hn ((reachable_induce_iff G S hu hv).1 (SimpleGraph.ConnectedComponent.exact he))
    have hfxy : f (A.connectedComponentMk x) = f (A.connectedComponentMk y) :=
      SimpleGraph.ConnectedComponent.sound (hzx.symm.reachable.trans hzy.reachable)
    exact Fintype.card_lt_of_surjective_not_injective f hs (fun hi => hnxy (hi hfxy))
  · intro hlt
    by_contra hno
    have hinj : Function.Injective f := by
      intro C D
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        induction D using SimpleGraph.ConnectedComponent.ind with
        | h y =>
          intro he
          have hr : B.Reachable (j x) (j y) := SimpleGraph.ConnectedComponent.exact he
          have hnew := (reachable_induce_iff G (S.erase a) (j x).property (j y).property).1 hr
          have hold := reach_erase_of_not_essential G S ha x.property y.property hno hnew
          exact SimpleGraph.ConnectedComponent.sound
            ((reachable_induce_iff G S x.property y.property).2 hold)
    exact (not_lt_of_ge (Fintype.card_le_of_injective f hinj)) hlt

lemma cut_iff [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Cut G S ↔ ∀ a ∈ S, Essential G S a :=
  ⟨fun h a ha => (essential_iff G S ha).2 (h a ha),
    fun h a ha => (essential_iff G S ha).1 (h a ha)⟩

lemma count_bound [Fintype V] (G : SimpleGraph V)
    (h : ∀ S, Cut G S → removedCount G S = S.card + 1) (S : Finset V) :
    removedCount G S ≤ S.card + 1 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hc : Cut G S
    · exact (h S hc).le
    · change ¬ (∀ a ∈ S, removedCount G (S.erase a) < removedCount G S) at hc
      obtain ⟨a, hna⟩ := not_forall.mp hc
      have ha : a ∈ S := by
        by_contra hn
        exact hna (fun hm => (hn hm).elim)
      have hn : ¬ removedCount G (S.erase a) < removedCount G S := fun ht => hna (fun _ => ht)
      have hsmall := ih (S.erase a) (Finset.erase_ssubset ha)
      have hcard := Finset.card_erase_of_mem ha
      omega

lemma cut_of_tight [Fintype V] (G : SimpleGraph V)
    (hb : ∀ S, removedCount G S ≤ S.card + 1) {S : Finset V}
    (ht : removedCount G S = S.card + 1) : Cut G S := by
  intro a ha
  have h := hb (S.erase a)
  have he := Finset.card_erase_of_mem ha
  have hp := Finset.card_pos.mpr ⟨a, ha⟩
  omega

end

lemma isolated_reachable_eq {G : SimpleGraph V} {u v : V}
    (hi : ∀ w, ¬ G.Adj u w) (h : G.Reachable u v) : u = v := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons he p => exact (hi _ he).elim

section

variable [DecidableEq V]

lemma prune_inf (G : SimpleGraph V) (S T : Finset V) :
    prune G S ⊓ prune G T = prune G (S ∪ T) := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  change (G.Adj u v ∧ u ∉ S ∧ v ∉ S) ∧ (G.Adj u v ∧ u ∉ T ∧ v ∉ T) ↔
    G.Adj u v ∧ u ∉ S ∪ T ∧ v ∉ S ∪ T
  simp only [Finset.mem_union]
  tauto

lemma prune_sup_same_side (G : SimpleGraph V) (P : V → Prop)
    (hP : ∀ ⦃u v⦄, G.Adj u v → ¬ (P u ∧ P v)) {S T : Finset V}
    (hS : ∀ v ∈ S, P v) (hT : ∀ v ∈ T, P v) :
    prune G S ⊔ prune G T = prune G (S ∩ T) := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  change (G.Adj u v ∧ u ∉ S ∧ v ∉ S) ∨ (G.Adj u v ∧ u ∉ T ∧ v ∉ T) ↔
    G.Adj u v ∧ u ∉ S ∩ T ∧ v ∉ S ∩ T
  simp only [Finset.mem_inter]
  by_cases he : G.Adj u v
  · have hn₁ : ¬ (u ∈ S ∧ v ∈ T) := fun h => hP he ⟨hS u h.1, hT v h.2⟩
    have hn₂ : ¬ (u ∈ T ∧ v ∈ S) := fun h => hP he ⟨hT u h.1, hS v h.2⟩
    tauto
  · tauto

variable [Fintype V]

-- For deletions on one side, the graph join and meet reverse intersection and union.
lemma cut_inter_same_side (G : SimpleGraph V)
    (h : ∀ S, Cut G S → removedCount G S = S.card + 1) (P : V → Prop)
    (hP : ∀ ⦃u v⦄, G.Adj u v → ¬ (P u ∧ P v)) {S T : Finset V}
    (hS : ∀ v ∈ S, P v) (hT : ∀ v ∈ T, P v) (hs : Cut G S) (ht : Cut G T) :
    Cut G (S ∩ T) := by
  have hb := count_bound G h
  have hi := hb (S ∩ T)
  have hu := hb (S ∪ T)
  have hcard := Finset.card_union_add_card_inter S T
  have hm := componentCount_supermodular (prune G S) (prune G T)
  simp only [prune_inf, prune_sup_same_side G P hP hS hT,
    componentCount_prune, h S hs, h T ht] at hm
  apply cut_of_tight G hb
  omega

lemma shrink_essential (G : SimpleGraph V) (a : V) (R : Finset V) :
    a ∈ R → Essential G R a → ∃ C : Finset V, C ⊆ R ∧ Cut G C ∧ a ∈ C := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro ha he
    by_cases hR : Cut G R
    · exact ⟨R, fun _ hx => hx, hR, ha⟩
    · rw [cut_iff] at hR
      obtain ⟨b, hno⟩ := not_forall.mp hR
      have hb : b ∈ R := by
        by_contra hn
        exact hno (fun hm => (hn hm).elim)
      have hnb : ¬ Essential G R b := fun h => hno (fun _ => h)
      have hab : a ≠ b := by
        intro e
        subst b
        exact hnb he
      obtain ⟨u, v, hu, hv, hau, hav, hnr⟩ := he
      have hsmall : Essential G (R.erase b) a :=
        ⟨u, v, fun h => hu (Finset.mem_of_mem_erase h),
          fun h => hv (Finset.mem_of_mem_erase h), hau, hav,
          fun hr => hnr (reach_erase_of_not_essential G R hb hu hv hnb hr)⟩
      obtain ⟨C, hC, hc, haC⟩ := ih (R.erase b) (Finset.erase_ssubset hb)
        (Finset.mem_erase.mpr ⟨hab, ha⟩) hsmall
      exact ⟨C, fun _ hx => Finset.mem_of_mem_erase (hC hx), hc, haC⟩

lemma cut_projection (G : SimpleGraph V)
    (h : ∀ S, Cut G S → removedCount G S = S.card + 1)
    (P : V → Prop) [DecidablePred P]
    (hop : ∀ ⦃x y⦄, G.Adj x y → (P x ↔ ¬ P y))
    (S : Finset V) (hs : Cut G S) : Cut G (S.filter P) := by
  classical
  apply (cut_iff G _).mpr
  intro a ha
  obtain ⟨haS, haP⟩ := Finset.mem_filter.mp ha
  obtain ⟨u, v, hu, hv, hau, hav, hnr⟩ := (cut_iff G S).mp hs a haS
  have huP : ¬ P u := (hop hau).mp haP
  have hvP : ¬ P v := (hop hav).mp haP
  have huv : u ≠ v := by
    intro he
    subst v
    exact hnr (SimpleGraph.Reachable.refl _)
  let A : Finset V := Finset.univ.filter P
  have memA (x : V) : x ∈ A ↔ P x := by simp [A]
  have haA := (memA a).mpr haP
  have iso {R : Finset V} {w : V} (hwP : ¬ P w)
      (hn : ∀ x, P x → x ∉ R → ¬ G.Adj w x) :
      ∀ x, ¬ (prune G R).Adj w x := by
    intro x he
    have hxP := (hop he.1.symm).mpr hwP
    exact hn x hxP he.2.2 he.1
  have noReachA : ¬ (prune G A).Reachable u v := by
    intro hr
    apply huv
    apply isolated_reachable_eq (iso huP ?_) hr
    exact fun x hxP hxA => (hxA ((memA x).mpr hxP)).elim
  have original : ∃ C : Finset V, C ⊆ A ∧ Cut G C ∧ a ∈ C :=
    shrink_essential G a A haA
      ⟨u, v, fun he => huP ((memA u).mp he), fun he => hvP ((memA v).mp he),
        hau, hav, noReachA⟩
  have avoid (z : V) (hzS : z ∉ S) :
      ∃ C : Finset V, C ⊆ A ∧ Cut G C ∧ a ∈ C ∧ z ∉ C := by
    have haz : a ≠ z := fun e => hzS (e ▸ haS)
    let R := A.erase z
    have nz : ¬ (G.Adj z u ∧ G.Adj z v) := by
      rintro ⟨hzu, hzv⟩
      have e₁ : (prune G S).Adj u z := ⟨hzu.symm, hu, hzS⟩
      have e₂ : (prune G S).Adj z v := ⟨hzv, hzS, hv⟩
      exact hnr (e₁.reachable.trans e₂.reachable)
    have onlyZ {x : V} (hx : P x) (hxR : x ∉ R) : x = z := by
      by_contra hxz
      exact hxR (Finset.mem_erase.mpr ⟨hxz, (memA x).mpr hx⟩)
    have hr : ¬ (prune G R).Reachable u v := by
      intro hreach
      by_cases hzu : G.Adj z u
      · have hzv : ¬ G.Adj z v := fun he => nz ⟨hzu, he⟩
        apply huv
        symm
        apply isolated_reachable_eq (iso hvP ?_) hreach.symm
        intro x hx hxR he
        have heq := onlyZ hx hxR
        exact hzv (heq ▸ he.symm)
      · apply huv
        apply isolated_reachable_eq (iso huP ?_) hreach
        intro x hx hxR he
        have heq := onlyZ hx hxR
        exact hzu (heq ▸ he.symm)
    obtain ⟨C, hC, hc, haC⟩ := shrink_essential G a R (Finset.mem_erase.mpr ⟨haz, haA⟩)
      ⟨u, v, fun he => huP ((memA u).mp (Finset.mem_of_mem_erase he)),
        fun he => hvP ((memA v).mp (Finset.mem_of_mem_erase he)), hau, hav, hr⟩
    exact ⟨C, fun _ hx => Finset.mem_of_mem_erase (hC hx), hc, haC,
      fun hzC => (Finset.mem_erase.mp (hC hzC)).1 rfl⟩
  -- Intersect a minimum cut on this side with a cut avoiding any unwanted vertex.
  let Allowed (k : ℕ) := ∃ C : Finset V, C ⊆ A ∧ Cut G C ∧ a ∈ C ∧ C.card = k
  have hex : ∃ k, Allowed k := by
    obtain ⟨C, hC, hc, haC⟩ := original
    exact ⟨C.card, C, hC, hc, haC, rfl⟩
  obtain ⟨C, hC, hc, haC, hcard⟩ := Nat.find_spec hex
  have hCS : C ⊆ S.filter P := by
    intro z hz
    have hzP := (memA z).mp (hC hz)
    refine Finset.mem_filter.mpr ⟨?_, hzP⟩
    by_contra hzS
    obtain ⟨D, hD, hd, haD, hzD⟩ := avoid z hzS
    have hcd := cut_inter_same_side G h P
      (fun _ _ he hh => (hop he).mp hh.1 hh.2)
      (fun x hx => (memA x).mp (hC hx)) (fun x hx => (memA x).mp (hD hx)) hc hd
    have hlt : (C ∩ D).card < C.card := by
      have hsub : C ∩ D ⊆ C := fun _ hx => (Finset.mem_inter.mp hx).1
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun he => hzD (Finset.mem_inter.mp (he.symm ▸ hz)).2⟩
    have hfound : Allowed (C ∩ D).card :=
      ⟨C ∩ D, fun _ hx => hC (Finset.mem_inter.mp hx).1,
        hcd, Finset.mem_inter.mpr ⟨haC, haD⟩, rfl⟩
    have hmin := Nat.find_min' hex hfound
    omega
  obtain ⟨x, y, hx, hy, hax, hay, hnx⟩ := (cut_iff G C).mp hc a haC
  refine ⟨x, y, ?_, ?_, hax, hay, fun hr => hnx (SimpleGraph.Reachable.mono (prune_anti G hCS) hr)⟩
  · intro hm
    exact (hop hax).mp haP (Finset.mem_filter.mp hm).2
  · intro hm
    exact (hop hay).mp haP (Finset.mem_filter.mp hm).2

end

-- Functions split across a partition whose crossing edges only join deleted vertices.
lemma split_prune_space (G : SimpleGraph V) (S : Finset V)
    (P : V → Prop) [DecidablePred P]
    (hcross : ∀ ⦃x y⦄, G.Adj x y → P x → ¬ P y → x ∈ S ∧ y ∈ S) :
    let A := S.filter P
    let B := S.filter (fun x => ¬ P x)
    (∀ ⦃x y⦄, (prune G A ⊔ prune G B).Adj x y → (P x ↔ P y)) ∧
      constantSpace (prune G A) ⊔ constantSpace (prune G B) = constantSpace (prune G S) := by
  intro A B
  have sameA {x y : V} (he : (prune G A).Adj x y) : P x ↔ P y := by
    constructor
    · intro hx
      by_contra hy
      exact he.2.1 (Finset.mem_filter.mpr ⟨(hcross he.1 hx hy).1, hx⟩)
    · intro hy
      by_contra hx
      exact he.2.2 (Finset.mem_filter.mpr ⟨(hcross he.1.symm hy hx).1, hy⟩)
  have sameB {x y : V} (he : (prune G B).Adj x y) : P x ↔ P y := by
    constructor
    · intro hx
      by_contra hy
      exact he.2.2 (Finset.mem_filter.mpr ⟨(hcross he.1 hx hy).2, hy⟩)
    · intro hy
      by_contra hx
      exact he.2.1 (Finset.mem_filter.mpr ⟨(hcross he.1.symm hy hx).2, hx⟩)
  refine ⟨fun _ _ he => he.elim sameA sameB, le_antisymm ?_ ?_⟩
  · exact sup_le (constantSpace_anti (prune_anti G (Finset.filter_subset _ _)))
      (constantSpace_anti (prune_anti G (Finset.filter_subset _ _)))
  · intro f hf
    let fA (x : V) := if P x then f x else 0
    let fB (x : V) := if P x then 0 else f x
    have hA : fA ∈ constantSpace (prune G A) := by
      intro x y he
      by_cases hx : P x
      · have hy := (sameA he).mp hx
        have e : (prune G S).Adj x y :=
          ⟨he.1, fun h => he.2.1 (Finset.mem_filter.mpr ⟨h, hx⟩),
            fun h => he.2.2 (Finset.mem_filter.mpr ⟨h, hy⟩)⟩
        simpa [fA, hx, hy] using hf e
      · have hy : ¬ P y := fun h => hx ((sameA he).mpr h)
        simp [fA, hx, hy]
    have hB : fB ∈ constantSpace (prune G B) := by
      intro x y he
      by_cases hx : P x
      · simp [fB, hx, (sameB he).mp hx]
      · have hy : ¬ P y := fun h => hx ((sameB he).mpr h)
        have e : (prune G S).Adj x y :=
          ⟨he.1, fun h => he.2.1 (Finset.mem_filter.mpr ⟨h, hx⟩),
            fun h => he.2.2 (Finset.mem_filter.mpr ⟨h, hy⟩)⟩
        simpa [fB, hx, hy] using hf e
    refine Submodule.mem_sup.mpr ⟨fA, hA, fB, hB, ?_⟩
    funext x
    change fA x + fB x = f x
    by_cases hx : P x <;> simp [fA, fB, hx]

section

variable [DecidableEq V] [Fintype V]

-- Edges internal to a tight deletion are dispensable for connectivity.
lemma prune_union_count_le_one (G : SimpleGraph V)
    (hb : ∀ S, removedCount G S ≤ S.card + 1) {S X Y : Finset V}
    (hs : removedCount G S = S.card + 1)
    (hX : X ⊆ S) (hY : Y ⊆ S) (hXY : Disjoint X Y) :
    componentCount (prune G X ⊔ prune G Y) ≤ 1 := by
  classical
  let H := prune G X ⊔ prune G Y
  change componentCount H ≤ 1
  by_contra! hn
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcard : 1 < Fintype.card H.ConnectedComponent := by
    simpa [componentCount, Nat.card_eq_fintype_card] using hn
  let _ : Nontrivial H.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨C, D, hCD⟩ := exists_pair_ne H.ConnectedComponent
  have rep : ∀ K : H.ConnectedComponent, ∃ u, H.connectedComponentMk u = K := by
    intro K
    induction K using SimpleGraph.ConnectedComponent.ind with
    | h u => exact ⟨u, rfl⟩
  obtain ⟨u, rfl⟩ := rep C
  obtain ⟨v, rfl⟩ := rep D
  let P (x : V) := H.Reachable u x
  have hPu : P u := SimpleGraph.Reachable.refl _
  have hPv : ¬ P v := fun h => hCD (SimpleGraph.ConnectedComponent.sound h)
  have hcross {x y : V} (he : G.Adj x y) (hx : P x) (hy : ¬ P y) :
      x ∈ S ∧ y ∈ S := by
    have noH : ¬ H.Adj x y := fun hh => hy (hx.trans hh.reachable)
    have noX : ¬ (x ∉ X ∧ y ∉ X) := fun hh => noH (Or.inl ⟨he, hh⟩)
    have noY : ¬ (x ∉ Y ∧ y ∉ Y) := fun hh => noH (Or.inr ⟨he, hh⟩)
    have hdX : ¬ (x ∈ X ∧ x ∈ Y) := fun h => (Finset.disjoint_left.mp hXY) h.1 h.2
    have hdY : ¬ (y ∈ X ∧ y ∈ Y) := fun h => (Finset.disjoint_left.mp hXY) h.1 h.2
    constructor
    · by_contra h
      have hxX : x ∉ X := fun hxX => h (hX hxX)
      have hxY : x ∉ Y := fun hxY => h (hY hxY)
      tauto
    · by_contra h
      have hyX : y ∉ X := fun hyX => h (hX hyX)
      have hyY : y ∉ Y := fun hyY => h (hY hyY)
      tauto
  let A := S.filter P
  let B := S.filter (fun x => ¬ P x)
  have hsplit : (∀ ⦃x y⦄, (prune G A ⊔ prune G B).Adj x y → (P x ↔ P y)) ∧
      constantSpace (prune G A) ⊔ constantSpace (prune G B) = constantSpace (prune G S) :=
    split_prune_space G S P (fun _ _ he hx hy => hcross he hx hy)
  have htwo := count_of_separates (prune G A ⊔ prune G B) P u v hPu hPv hsplit.1
  have he := constantSpace_dim_eq (prune G A) (prune G B)
  rw [hsplit.2, ← componentCount_eq_finrank] at he
  simp only [componentCount_prune] at he
  have hsum : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
  have hBa := hb A
  have hBb := hb B
  omega

lemma cut_inter_bipartition (G : SimpleGraph V)
    (h : ∀ S, Cut G S → removedCount G S = S.card + 1)
    (P : V → Prop) [DecidablePred P]
    (hop : ∀ ⦃x y⦄, G.Adj x y → (P x ↔ ¬ P y))
    (S T : Finset V) (hs : Cut G S) (ht : Cut G T) :
    Cut G (S ∩ T) := by
  let U := S ∩ T
  let X := U.filter P
  let Y := U.filter (fun x => ¬ P x)
  have hop' {x y : V} (he : G.Adj x y) : ¬ P x ↔ ¬ ¬ P y := not_congr (hop he)
  have hX : Cut G X := by
    have he : X = S.filter P ∩ T.filter P := by
      ext x
      simp only [X, U, Finset.mem_filter, Finset.mem_inter]
      tauto
    rw [he]
    exact cut_inter_same_side G h P (fun _ _ he hh => (hop he).mp hh.1 hh.2)
      (fun _ hx => (Finset.mem_filter.mp hx).2) (fun _ hx => (Finset.mem_filter.mp hx).2)
      (cut_projection G h P hop S hs) (cut_projection G h P hop T ht)
  have hY : Cut G Y := by
    have he : Y = S.filter (fun x => ¬ P x) ∩ T.filter (fun x => ¬ P x) := by
      ext x
      simp only [Y, U, Finset.mem_filter, Finset.mem_inter]
      tauto
    rw [he]
    exact cut_inter_same_side G h (fun x => ¬ P x)
      (fun _ _ he hh => (hop' he).mp hh.1 hh.2)
      (fun _ hx => (Finset.mem_filter.mp hx).2) (fun _ hx => (Finset.mem_filter.mp hx).2)
      (cut_projection G h (fun x => ¬ P x) (fun _ _ he => hop' he) S hs)
      (cut_projection G h (fun x => ¬ P x) (fun _ _ he => hop' he) T ht)
  have hd : Disjoint X Y := Finset.disjoint_left.mpr (fun _ hx hy =>
    (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2)
  have hXY : X ∪ Y = U := by
    ext x
    simp only [X, Y, Finset.mem_filter, Finset.mem_union]
    tauto
  have hsub {F : Finset V} (hF : F ⊆ U) : F ⊆ S :=
    fun _ hx => (Finset.mem_inter.mp (hF hx)).1
  have hb := count_bound G h
  have hle : componentCount (prune G X ⊔ prune G Y) ≤ 1 :=
    prune_union_count_le_one G hb (h S hs)
      (hsub (Finset.filter_subset P U)) (hsub (Finset.filter_subset (fun x => ¬ P x) U)) hd
  have hm := componentCount_supermodular (prune G X) (prune G Y)
  simp only [prune_inf, hXY, componentCount_prune, h X hX, h Y hY] at hm
  have hsum : X.card + Y.card = U.card := Finset.card_filter_add_card_filter_not _
  have hU := hb U
  apply cut_of_tight G hb
  change removedCount G U = U.card + 1
  omega

end

end OMA.MO260319

theorem OMA.solution : type_of% @OMA.S_mo_260319.main := by
  classical
  intro n G hcolor h S T hs ht
  obtain ⟨C⟩ := hcolor
  let P (x : Fin n) := C x = 0
  have hop : ∀ ⦃x y⦄, G.Adj x y → (P x ↔ ¬ P y) := by
    intro x y he
    have hne : C x ≠ C y := C.valid he
    have vals (i : Fin 2) : i = 0 ∨ i = 1 := by
      fin_cases i <;> simp
    rcases vals (C x) with hx | hx <;> rcases vals (C y) with hy | hy <;>
      simp_all [P]
  exact OMA.MO260319.cut_inter_bipartition G h P hop S T hs ht

