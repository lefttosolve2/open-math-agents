import OMAStatements.S_mo_309225

open Set Topology

namespace OMA.S_mo_309225

theorem open_over_exhaustion
    {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (A : ℕ → Set X) (hA : FinalExhaustion A)
    (p : E → X) (hp : IsLocalHomeomorph p) (V : Set E)
    (hV : ∀ n, IsOpen ((Subtype.val : (p ⁻¹' A n) → E) ⁻¹' V)) : IsOpen V := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨W, hW, hzW, hpinj⟩ := hp.isLocallyInjective z
  have hIm : IsOpen (p '' (V ∩ W)) := by
    apply hA.2.2.2
    intro n
    obtain ⟨O, hO, heq⟩ := isOpen_induced_iff.mp (hV n)
    have hOW : IsOpen (p '' (O ∩ W)) := hp.isOpenMap _ (hO.inter hW)
    refine isOpen_induced_iff.mpr ⟨_, hOW, ?_⟩
    ext y
    constructor
    · rintro ⟨t, ⟨htO, htW⟩, hty⟩
      have htn : t ∈ p ⁻¹' A n := by simp [mem_preimage, hty, y.property]
      have htV : (⟨t, htn⟩ : p ⁻¹' A n) ∈ (Subtype.val : (p ⁻¹' A n) → E) ⁻¹' V := by
        rw [← heq]
        exact htO
      exact ⟨t, ⟨htV, htW⟩, hty⟩
    · rintro ⟨t, ⟨htV, htW⟩, hty⟩
      have htn : t ∈ p ⁻¹' A n := by simp [mem_preimage, hty, y.property]
      have htO : (⟨t, htn⟩ : p ⁻¹' A n) ∈ (Subtype.val : (p ⁻¹' A n) → E) ⁻¹' O := by
        rw [heq]
        exact htV
      exact ⟨t, ⟨htO, htW⟩, hty⟩
  apply mem_nhds_iff.mpr
  refine ⟨(p ⁻¹' (p '' (V ∩ W))) ∩ W, ?_, (hIm.preimage hp.continuous).inter hW, ?_⟩
  · rintro t ⟨ht, htW⟩
    obtain ⟨s, ⟨hsV, hsW⟩, hst⟩ := ht
    exact (hpinj hsW htW hst) ▸ hsV
  · exact ⟨⟨z, ⟨hz, hzW⟩, rfl⟩, hzW⟩

theorem reconstruct
    {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
    (A : ℕ → Set X) (hA : FinalExhaustion A)
    (p : E → X) (q : F → X) (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q)
    (φ : ∀ n, (p ⁻¹' A n) ≃ₜ (q ⁻¹' A n))
    (over : ∀ n (z : p ⁻¹' A n), q (φ n z).val = p z.val)
    (compat : ∀ i j (z : p ⁻¹' A i) (w : p ⁻¹' A j),
      z.val = w.val → (φ i z).val = (φ j w).val) :
    ∃! e : E ≃ₜ F, ∀ n (z : p ⁻¹' A n), e z.val = (φ n z).val := by
  classical
  choose stage mem_stage using hA.2.2.1
  let f (z : E) : F := (φ (stage (p z)) ⟨z, mem_stage (p z)⟩).val
  have hf (n) (z : p ⁻¹' A n) : f z.val = (φ n z).val :=
    compat _ _ _ _ rfl
  have hf_over (z : E) : q (f z) = p z := over _ _
  have hinj : Function.Injective f := by
    intro z w h
    have hbase : p z = p w := (hf_over z).symm.trans ((congrArg q h).trans (hf_over w))
    let n := stage (p z)
    let z' : p ⁻¹' A n := ⟨z, mem_stage (p z)⟩
    let w' : p ⁻¹' A n := ⟨w, by
      change p w ∈ A (stage (p z))
      rw [← hbase]
      exact mem_stage (p z)⟩
    have he : φ n z' = φ n w' := Subtype.ext ((hf n z').symm.trans (h.trans (hf n w')))
    exact congrArg Subtype.val ((φ n).injective he)
  have hsurj : Function.Surjective f := by
    intro y
    let n := stage (q y)
    let y' : q ⁻¹' A n := ⟨y, mem_stage (q y)⟩
    refine ⟨((φ n).symm y').val, ?_⟩
    rw [hf, (φ n).apply_symm_apply]
  let e : E ≃ F := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hcont : Continuous e := by
    apply continuous_def.mpr
    intro U hU
    apply open_over_exhaustion A hA p hp
    intro n
    have h := hU.preimage (continuous_subtype_val.comp (φ n).continuous)
    convert h using 1
    ext z
    change (f z.val ∈ U) ↔ (φ n z).val ∈ U
    rw [hf]
  have hsym (n) (y : q ⁻¹' A n) : e.symm y.val = ((φ n).symm y).val := by
    apply e.injective
    rw [e.apply_symm_apply]
    change y.val = f ((φ n).symm y).val
    rw [hf, (φ n).apply_symm_apply]
  have hInv : Continuous e.symm := by
    apply continuous_def.mpr
    intro U hU
    apply open_over_exhaustion A hA q hq
    intro n
    have h := hU.preimage (continuous_subtype_val.comp (φ n).symm.continuous)
    convert h using 1
    ext z
    change (e.symm z.val ∈ U) ↔ ((φ n).symm z).val ∈ U
    rw [hsym]
  let H : E ≃ₜ F := ⟨e, hcont, hInv⟩
  refine ⟨H, hf, ?_⟩
  intro g hg
  ext z
  exact (hg _ ⟨z, mem_stage (p z)⟩).trans (hf _ ⟨z, mem_stage (p z)⟩).symm

/-- Each side point forces its corresponding tip into any neighborhood. -/
private inductive Node (B : Type)
  | origin
  | side (n : ℕ) (b : Bool)
  | tip (n : ℕ) (b : B)

private def Node.OpenWith {B : Type} (label : ℕ → Bool → B) (U : Set (Node B)) : Prop :=
  (Node.origin ∈ U → ∃ N : ℕ, ∀ n ≥ N, ∀ b, Node.side n b ∈ U) ∧
  ∀ n b, Node.side n b ∈ U → Node.tip n (label n b) ∈ U

private abbrev Node.topologyWith {B : Type} (label : ℕ → Bool → B) : TopologicalSpace (Node B) where
  IsOpen := Node.OpenWith label
  isOpen_univ := ⟨fun _ => ⟨0, fun _ _ _ => trivial⟩, fun _ _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV
    refine ⟨?_, fun n b h => ⟨hU.2 n b h.1, hV.2 n b h.2⟩⟩
    intro h
    obtain ⟨N, hN⟩ := hU.1 h.1
    obtain ⟨M, hM⟩ := hV.1 h.2
    exact ⟨max N M, fun n hn b =>
      ⟨hN n ((le_max_left N M).trans hn) b, hM n ((le_max_right N M).trans hn) b⟩⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨?_, ?_⟩
    · rintro ⟨U, hU, h⟩
      obtain ⟨N, hN⟩ := (hS U hU).1 h
      exact ⟨N, fun n hn b => ⟨U, hU, hN n hn b⟩⟩
    · rintro n b ⟨U, hU, h⟩
      exact ⟨U, hU, (hS U hU).2 n b h⟩

private abbrev Node.Open {B : Type} (label : Bool → B) := Node.OpenWith (fun _ => label)

private abbrev Node.topology {B : Type} (label : Bool → B) :=
  Node.topologyWith (fun _ => label)

private def Stage {B : Type} (k : ℕ) : Set (Node B) := fun z =>
  match z with
  | .origin | .side .. => True
  | .tip n _ => n < k

private def originAt {B : Type} {k : ℕ} : Stage (B := B) k := ⟨.origin, trivial⟩
private def sideAt {B : Type} {k : ℕ} (n : ℕ) (b : Bool) : Stage (B := B) k :=
  ⟨.side n b, trivial⟩
private def tipAt {B : Type} {k n : ℕ} (h : n < k) (b : B) : Stage (B := B) k :=
  ⟨.tip n b, h⟩

private theorem stage_open {B : Type} (label : Bool → B) (k : ℕ)
    (U : Set (Stage (B := B) k)) :
    letI := Node.topology label
    IsOpen U ↔
      (originAt ∈ U → ∃ N : ℕ, ∀ n ≥ N, ∀ b, sideAt n b ∈ U) ∧
      ∀ n b (h : n < k), sideAt n b ∈ U → tipAt h (label b) ∈ U := by
  let := Node.topology label
  constructor
  · intro hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    change Node.Open label V at hV
    exact ⟨hV.1, fun n b _ => hV.2 n b⟩
  · intro hU
    let V : Set (Node B) := fun z => ∀ hz : z ∈ Stage k, (⟨z, hz⟩ : Stage k) ∈ U
    refine isOpen_induced_iff.mpr ⟨V, ?_, ?_⟩
    · change Node.Open label V
      exact ⟨fun h => by
        obtain ⟨N, hN⟩ := hU.1 (h trivial)
        exact ⟨N, fun n hn b _ => hN n hn b⟩,
        fun n b h hn => hU.2 n b hn (h trivial)⟩
    · ext z
      exact ⟨fun h => h z.property, fun h _ => h⟩

private theorem stage_final {B : Type} (label : Bool → B) :
    letI := Node.topology label
    FinalExhaustion (Stage (B := B)) := by
  let := Node.topology label
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    constructor
    change Node.Open label (Stage k)ᶜ
    exact ⟨fun h => False.elim (h trivial), fun _ _ h => False.elim (h trivial)⟩
  · intro i j hij z hz
    cases z with
    | origin => trivial
    | side => trivial
    | tip n b => exact Nat.lt_of_lt_of_le hz hij
  · intro z
    cases z with
    | origin => exact ⟨0, trivial⟩
    | side => exact ⟨0, trivial⟩
    | tip n b => exact ⟨n + 1, Nat.lt_succ_self n⟩
  · intro U hU
    change Node.Open label U
    refine ⟨(stage_open label 0 _).mp (hU 0) |>.1, ?_⟩
    intro n b hn
    exact ((stage_open label (n + 1) _).mp (hU (n + 1))).2 n b (Nat.lt_succ_self _) hn

private def project : Node Bool → Node Unit
  | .origin => .origin
  | .side n b => .side n b
  | .tip n _ => .tip n ()

private instance : TopologicalSpace (Node Bool) := Node.topology id
private instance : TopologicalSpace (Node Unit) := Node.topology (fun _ => ())

private theorem project_continuous : Continuous project := by
  apply continuous_def.mpr
  intro U hU
  change Node.Open (fun _ => ()) U at hU
  change Node.Open id (project ⁻¹' U)
  exact ⟨hU.1, hU.2⟩

private theorem preimage_stage (k : ℕ) : project ⁻¹' Stage k = Stage k := by
  ext z
  cases z <;> rfl

private def stageProject (k : ℕ) : Stage (B := Bool) k → Stage (B := Unit) k :=
  fun ⟨z, hz⟩ => ⟨project z, by cases z <;> exact hz⟩

private theorem stageProject_continuous (k : ℕ) : Continuous (stageProject k) :=
  (project_continuous.comp continuous_subtype_val).subtype_mk _

private theorem stageProject_open (k : ℕ) : IsOpenMap (stageProject k) := by
  intro U hU
  apply (stage_open (fun _ => ()) k _).mpr
  have h := (stage_open id k U).mp hU
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, hz⟩, hmem, heq⟩
    cases z with
    | origin =>
      obtain ⟨N, hN⟩ := h.1 hmem
      exact ⟨N, fun n hn b => ⟨sideAt n b, hN n hn b, rfl⟩⟩
    | side n b => cases heq
    | tip n b => cases heq
  · rintro n b hn ⟨⟨z, hz⟩, hmem, heq⟩
    cases z with
    | origin => cases heq
    | side m c =>
      have hEq : Node.side m c = Node.side n b := congrArg Subtype.val heq
      cases hEq
      exact ⟨tipAt hn b, h.2 n b hn hmem, rfl⟩
    | tip m c => cases heq

private theorem stageProject_local (k : ℕ) : IsLocalHomeomorph (stageProject k) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  suffices ∀ z : Stage (B := Bool) k, ∃ U : Set (Stage (B := Bool) k),
      IsOpen U ∧ z ∈ U ∧ Set.InjOn (stageProject k) U by
    intro z
    obtain ⟨U, hU, hz, hinj⟩ := this z
    exact ⟨U, hU.mem_nhds hz, .of_continuous_injective_isOpenMap
      ((stageProject_continuous k).comp continuous_subtype_val)
      (Set.injOn_iff_injective.mp hinj)
      ((stageProject_open k).comp hU.isOpenMap_subtype_val)⟩
  rintro ⟨z, hz⟩
  cases z with
  | origin =>
    let U : Set (Stage (B := Bool) k) := fun z =>
      match z.val with
      | .origin => True
      | .side n _ => k ≤ n
      | .tip .. => False
    refine ⟨U, (stage_open id k U).mpr ⟨fun _ => ⟨k, fun _ hn _ => hn⟩,
      fun n _ hn h => False.elim (Nat.not_le_of_gt hn h)⟩, trivial, ?_⟩
    rintro ⟨s, hs⟩ hsu ⟨t, ht⟩ htu he
    have hv : project s = project t := congrArg Subtype.val he
    apply Subtype.ext
    cases s <;> cases t <;> (first | exact False.elim hsu | exact False.elim htu |
      simp_all [project])
  | side n b =>
    let U : Set (Stage (B := Bool) k) := fun z =>
      z.val = .side n b ∨ z.val = .tip n b
    refine ⟨U, (stage_open id k U).mpr ⟨?_, ?_⟩, Or.inl rfl, ?_⟩
    · intro h
      rcases h with h | h <;> cases h
    · rintro m c _ (h | h)
      · have he : Node.side m c = Node.side n b := h
        cases he
        exact Or.inr rfl
      · change Node.side m c = Node.tip n b at h
        cases h
    · intro s hs t ht he
      apply Subtype.ext
      have hv : project s.val = project t.val := congrArg Subtype.val he
      rcases hs with (hs : s.val = .side n b) | (hs : s.val = .tip n b) <;>
        rcases ht with (ht : t.val = .side n b) | (ht : t.val = .tip n b) <;>
        rw [hs, ht] at hv ⊢ <;> first | rfl | cases hv
  | tip n b =>
    let U : Set (Stage (B := Bool) k) := fun z => z.val = .tip n b
    refine ⟨U, (stage_open id k U).mpr ⟨?_, ?_⟩, rfl, ?_⟩
    · intro h
      change Node.origin = Node.tip n b at h
      cases h
    · intro m c _ h
      change Node.side m c = Node.tip n b at h
      cases h
    · intro s hs t ht _
      exact Subtype.ext (hs.trans ht.symm)

private def stageCast (k : ℕ) : (project ⁻¹' Stage k) ≃ₜ Stage (B := Bool) k :=
  Homeomorph.setCongr (preimage_stage k)

private theorem restricted_local (k : ℕ) :
    IsLocalHomeomorph (restrictProjection project (Stage k)) :=
  (stageProject_local k).comp (stageCast k).isLocalHomeomorph

private theorem no_global {F : Type*} [TopologicalSpace F] (q : F → Node Unit)
    (hq : IsLocalHomeomorph q)
    (h : ∀ k, ∃ e : (project ⁻¹' Stage k) ≃ₜ (q ⁻¹' Stage k),
      Over project q (Stage k) e) : False := by
  obtain ⟨e₀, he₀⟩ := h 0
  let z₀ : project ⁻¹' Stage 0 := ⟨.origin, trivial⟩
  let y₀ := (e₀ z₀).val
  obtain ⟨W, hW, hy₀, hinj⟩ := hq.isLocallyInjective y₀
  have hopen : IsOpen (q '' W) := hq.isOpenMap _ hW
  change Node.Open (fun _ => ()) (q '' W) at hopen
  have horigin : Node.origin ∈ q '' W := ⟨y₀, hy₀, he₀ z₀⟩
  obtain ⟨n, hn⟩ := hopen.1 horigin
  obtain ⟨e, he⟩ := h (n + 1)
  let g := (stageCast (n + 1)).symm.trans e
  have hg (z : Stage (B := Bool) (n + 1)) : q (g z).val = project z.val := by
    exact he ((stageCast (n + 1)).symm z)
  let U : Set (Stage (B := Bool) (n + 1)) :=
    (fun z => (g z).val) ⁻¹' W
  have hU : IsOpen U :=
    hW.preimage (continuous_subtype_val.comp g.continuous)
  have hside (b : Bool) : sideAt n b ∈ U := by
    obtain ⟨y, hy, heq⟩ := hn n le_rfl b
    let y' : q ⁻¹' Stage (n + 1) := ⟨y, by rw [mem_preimage, heq]; trivial⟩
    let z := g.symm y'
    have hgz : g z = y' := g.apply_symm_apply y'
    have hpz : project z.val = Node.side n b := (hg z).symm.trans
      ((congrArg (fun t => q t.val) hgz).trans heq)
    have hz : z = sideAt n b := by
      apply Subtype.ext
      change z.val = Node.side n b
      cases hzv : z.val with
      | origin => rw [hzv, project] at hpz; cases hpz
      | side m c =>
        rw [hzv, project] at hpz
        simpa only [Node.side.injEq] using hpz
      | tip m c => rw [hzv, project] at hpz; cases hpz
    rw [← hz]
    change (g z).val ∈ W
    rw [hgz]
    exact hy
  let t (b : Bool) : Stage (B := Bool) (n + 1) := tipAt (Nat.lt_succ_self n) b
  have ht (b : Bool) : (g (t b)).val ∈ W :=
    ((stage_open id (n + 1) U).mp hU).2 n b (Nat.lt_succ_self n) (hside b)
  have hsame : q (g (t false)).val = q (g (t true)).val :=
    (hg (t false)).trans (hg (t true)).symm
  have heq : t false = t true :=
    g.injective (Subtype.ext (hinj (ht false) (ht true) hsame))
  have hv := congrArg Subtype.val heq
  change Node.tip n false = Node.tip n true at hv
  cases hv

private def tipLabel (k n : ℕ) (b : Bool) : Bool :=
  if n = k then b else false

private def collapse (k : ℕ) : Node Bool → Node Bool
  | .origin => .origin
  | .side n b => .side n b
  | .tip n b => .tip n (tipLabel k n b)

private theorem collapse_continuous (k : ℕ) :
    Continuous[Node.topology id, Node.topologyWith (tipLabel k)] (collapse k) := by
  apply continuous_def.mpr
  intro U hU
  change Node.OpenWith (tipLabel k) U at hU
  change Node.Open id (collapse k ⁻¹' U)
  exact hU

/-- An étale target can keep the two tips of any one chosen index distinct. -/
private theorem target_local (k : ℕ) :
    letI := Node.topologyWith (tipLabel k)
    IsLocalHomeomorph project := by
  let := Node.topologyWith (tipLabel k)
  have hc : Continuous project := by
    apply continuous_def.mpr
    intro U hU
    change Node.Open (fun _ => ()) U at hU
    change Node.OpenWith (tipLabel k) (project ⁻¹' U)
    exact hU
  have ho : IsOpenMap project := by
    intro U hU
    change Node.OpenWith (tipLabel k) U at hU
    change Node.Open (fun _ => ()) (project '' U)
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, hEq⟩
      cases z with
      | origin =>
        obtain ⟨N, hN⟩ := hU.1 hz
        exact ⟨N, fun n hn b => ⟨.side n b, hN n hn b, rfl⟩⟩
      | side n b => cases hEq
      | tip n b => cases hEq
    · rintro n b ⟨z, hz, hEq⟩
      cases z with
      | origin => cases hEq
      | side m c =>
        change Node.side m c = Node.side n b at hEq
        cases hEq
        exact ⟨.tip n (tipLabel k n b), hU.2 n b hz, rfl⟩
      | tip m c => cases hEq
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  suffices ∀ z : Node Bool, ∃ U : Set (Node Bool),
      IsOpen U ∧ z ∈ U ∧ Set.InjOn project U by
    intro z
    obtain ⟨U, hU, hz, hinj⟩ := this z
    exact ⟨U, hU.mem_nhds hz, .of_continuous_injective_isOpenMap
      (hc.comp continuous_subtype_val) (Set.injOn_iff_injective.mp hinj)
      (ho.comp hU.isOpenMap_subtype_val)⟩
  intro z
  cases z with
  | origin =>
    let U : Set (Node Bool) := fun z => match z with
      | .origin => True
      | .side n _ => k < n
      | .tip n b => k < n ∧ b = false
    refine ⟨U, ?_, trivial, ?_⟩
    · change Node.OpenWith (tipLabel k) U
      refine ⟨fun _ => ⟨k + 1, fun _ hn _ => hn⟩, fun n b hn => ⟨hn, ?_⟩⟩
      exact if_neg (Nat.ne_of_gt hn)
    · intro x hx y hy hxy
      cases x <;> cases y <;> simp_all [U, project]
      rename_i n a m b
      change k < m ∧ a = false at hx
      change k < m ∧ b = false at hy
      exact hx.2.trans hy.2.symm
  | side n b =>
    let U : Set (Node Bool) := {Node.side n b, Node.tip n (tipLabel k n b)}
    refine ⟨U, ?_, Or.inl rfl, ?_⟩
    · change Node.OpenWith (tipLabel k) U
      refine ⟨by simp [U], ?_⟩
      intro m c h
      rcases (show Node.side m c = Node.side n b ∨
          Node.side m c = Node.tip n (tipLabel k n b) from h) with h | h
      · cases h
        exact Or.inr rfl
      · cases h
    · intro x hx y hy hxy
      simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [project]
  | tip n b =>
    refine ⟨{Node.tip n b}, ?_, rfl, ?_⟩
    · change Node.OpenWith (tipLabel k) {Node.tip n b}
      refine ⟨fun h => ?_, fun _ _ h => ?_⟩
      · cases Set.mem_singleton_iff.mp h
      · cases Set.mem_singleton_iff.mp h
    · intro x hx y hy _
      exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm

private theorem no_universal {F : Type*} [TopologicalSpace F] (q : F → Node Unit)
    (f : Node Bool → F) (hq : IsLocalHomeomorph q)
    (h : UniversalCocone project q f) : False := by
  obtain ⟨W, hW, hz, hinj⟩ := hq.isLocallyInjective (f Node.origin)
  have hopen : IsOpen (f ⁻¹' W) := hW.preimage h.1.1
  change Node.Open id (f ⁻¹' W) at hopen
  obtain ⟨n, hn⟩ := hopen.1 hz
  have htip (b : Bool) : f (Node.tip n b) ∈ W := hopen.2 n b (hn n le_rfl b)
  have heq : f (.tip n false) = f (.tip n true) :=
    hinj (htip false) (htip true) ((h.1.2 (.tip n false)).trans (h.1.2 (.tip n true)).symm)
  have hm : @MapOver _ _ _ (Node.topology id) (Node.topologyWith (tipLabel n))
      project project (collapse n) := by
    refine ⟨collapse_continuous n, ?_⟩
    intro z
    cases z <;> rfl
  obtain ⟨g, ⟨_, hg⟩, _⟩ := @h.2 (Node Bool) (Node.topologyWith (tipLabel n))
    project (target_local n) (collapse n) hm
  have hbad : collapse n (.tip n false) = collapse n (.tip n true) :=
    (hg _).symm.trans ((congrArg g heq).trans (hg _))
  simp [collapse, tipLabel] at hbad

end OMA.S_mo_309225

open OMA.S_mo_309225

theorem OMA.solution : type_of% @OMA.S_mo_309225.main := by
  refine ⟨@reconstruct, ?_⟩
  refine ⟨Node Unit, Node Bool, inferInstance, inferInstance, Stage, project,
    stage_final (fun _ => ()), ?_, project_continuous, restricted_local, ?_, ?_⟩
  · simpa only [preimage_stage] using stage_final (B := Bool) id
  · rintro ⟨F, tF, q, hq, h⟩
    exact no_global q hq h
  · rintro ⟨F, tF, q, f, hq, h⟩
    exact no_universal q f hq h
