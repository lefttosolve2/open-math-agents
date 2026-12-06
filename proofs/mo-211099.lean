import OMAStatements.S_mo_211099

namespace OMA.S_mo_211099

variable {G : Type*} {X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

lemma smul_mem_E (g : G) : (fun x : X => g • x) ∈ envelopingSemigroup G X :=
  subset_closure ⟨g, rfl⟩

lemma comp_smul_mem_E {p : X → X} (hp : p ∈ envelopingSemigroup G X) (g : G) :
    p ∘ (fun x : X => g • x) ∈ envelopingSemigroup G X := by
  have hc : Continuous (fun r : X → X => r ∘ (fun x : X => g • x)) :=
    continuous_pi fun x => continuous_apply _
  have := closure_subset_preimage_closure_image (s := Set.range fun (h : G) (x : X) => h • x) hc hp
  refine closure_mono ?_ this
  rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
  exact ⟨h * g, by funext x; simp [mul_smul]⟩

lemma comp_mem_E {p q : X → X} (hp : p ∈ envelopingSemigroup G X) (hpc : Continuous p)
    (hq : q ∈ envelopingSemigroup G X) : p ∘ q ∈ envelopingSemigroup G X := by
  have hc : Continuous (fun r : X → X => p ∘ r) :=
    continuous_pi fun x => hpc.comp (continuous_apply _)
  have := closure_subset_preimage_closure_image (s := Set.range fun (h : G) (x : X) => h • x) hc hq
  have h2 : closure ((fun r : X → X => p ∘ r) '' Set.range fun (h : G) (x : X) => h • x)
      ⊆ envelopingSemigroup G X := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact comp_smul_mem_E hp h
  exact h2 this

lemma isCompact_E [CompactSpace X] : IsCompact (envelopingSemigroup G X) :=
  isClosed_closure.isCompact

end OMA.S_mo_211099


namespace OMA.S_mo_211099

variable {G : Type*} {X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

lemma distal_of_left_inv [CompactSpace X] [T2Space X]
    (hinv : ∀ p ∈ envelopingSemigroup G X, ∃ r ∈ envelopingSemigroup G X, r ∘ p = id)
    (x y : X) (hxy : x ≠ y) (p : X → X) (hp : p ∈ envelopingSemigroup G X) : p x ≠ p y := by
  obtain ⟨r, -, hr⟩ := hinv p hp
  intro h
  apply hxy
  have h1 := congrFun hr x
  have h2 := congrFun hr y
  simp only [Function.comp, id] at h1 h2
  rw [← h1, ← h2, h]

/-- right multiplication image `E ∘ p` is compact -/
lemma isCompact_E_comp [CompactSpace X] (p : X → X) :
    IsCompact ((fun r : X → X => r ∘ p) '' envelopingSemigroup G X) :=
  (isCompact_E (G := G)).image (continuous_pi fun _ => continuous_apply _)

end OMA.S_mo_211099


namespace OMA.S_mo_211099

variable {G : Type*} {X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

def IsLI (G : Type*) [Group G] [MulAction G X] (L : Set (X → X)) : Prop :=
  L.Nonempty ∧ IsClosed L ∧ L ⊆ envelopingSemigroup G X ∧
    ∀ e ∈ envelopingSemigroup G X, ∀ q ∈ L, e ∘ q ∈ L

lemma exists_minimal_LI [CompactSpace X] [T2Space X]
    (hW : ∀ p ∈ envelopingSemigroup G X, Continuous p)
    (p : X → X) (hp : p ∈ envelopingSemigroup G X) :
    ∃ L : Set (X → X), L ⊆ (fun r : X → X => r ∘ p) '' envelopingSemigroup G X ∧
      Minimal (IsLI (X := X) G) L := by
  set S : Set (Set (X → X)) := {L | IsLI G L ∧ L ⊆ (fun r : X → X => r ∘ p) '' envelopingSemigroup G X}
  have hI : (fun r : X → X => r ∘ p) '' envelopingSemigroup G X ∈ S := by
    refine ⟨⟨⟨_, ⟨_, smul_mem_E (1 : G), rfl⟩⟩, (isCompact_E_comp (G := G) p).isClosed, ?_, ?_⟩, le_rfl⟩
    · rintro _ ⟨r, hr, rfl⟩; exact comp_mem_E hr (hW r hr) hp
    · rintro e he _ ⟨r, hr, rfl⟩; exact ⟨e ∘ r, comp_mem_E he (hW e he) hr, rfl⟩
  have hH : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hc hcne
    refine ⟨⋂₀ c, ⟨⟨?_, isClosed_sInter fun L hL => (hcS hL).1.2.1, ?_, ?_⟩, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
    · have : Nonempty c := hcne.to_subtype
      have hd : DirectedOn (· ⊇ ·) c := by
        intro a ha b hb
        by_cases hab : a = b
        · exact ⟨a, ha, le_rfl, hab ▸ le_rfl⟩
        · rcases hc ha hb hab with h | h
          · exact ⟨a, ha, le_rfl, h⟩
          · exact ⟨b, hb, h, le_rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hd (fun U hU => (hcS hU).1.1)
        (fun U hU => (hcS hU).1.2.1.isCompact) (fun U hU => (hcS hU).1.2.1)
    · obtain ⟨L, hL⟩ := hcne; exact (Set.sInter_subset_of_mem hL).trans (hcS hL).1.2.2.1
    · intro e he q hq L hL; exact (hcS hL).1.2.2.2 e he q (hq L hL)
    · obtain ⟨L, hL⟩ := hcne; exact (Set.sInter_subset_of_mem hL).trans (hcS hL).2
  obtain ⟨m, -, hmmin⟩ := zorn_superset_nonempty S hH _ hI
  refine ⟨m, hmmin.prop.2, hmmin.prop.1, fun L hL hLm => ?_⟩
  exact hmmin.2 ⟨hL, hLm.trans hmmin.prop.2⟩ hLm

end OMA.S_mo_211099


namespace OMA.S_mo_211099

variable {G : Type*} {X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

lemma exists_idem_LI [CompactSpace X] [T2Space X] {L : Set (X → X)} (hL : IsLI G L) :
    ∃ v ∈ L, v ∘ v = v := by
  let _ : TopologicalSpace (Function.End X) := (inferInstance : TopologicalSpace (X → X))
  have : T2Space (Function.End X) := (inferInstance : T2Space (X → X))
  obtain ⟨m, hm, hmm⟩ := exists_idempotent_in_compact_subsemigroup (M := Function.End X)
    (fun r => (continuous_pi fun x => continuous_apply (r x) : Continuous fun f : X → X => f ∘ r))
    (L : Set (Function.End X)) hL.1 hL.2.1.isCompact
    (fun x hx y hy => hL.2.2.2 x (hL.2.2.1 hx) y hy)
  exact ⟨m, hm, hmm⟩

end OMA.S_mo_211099


namespace OMA.S_mo_211099

variable {G : Type*} {X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

/-- If the image of a continuous idempotent is `G`-invariant, minimality forces it to be `id`. -/
lemma idem_eq_id_of_invariant [CompactSpace X] [T2Space X]
    (hmin : ∀ x : X, Dense (MulAction.orbit G x))
    {v : X → X} (hvc : Continuous v) (hvv : v ∘ v = v)
    (hinv : ∀ (g : G) (x : X), v (g • v x) = g • v x) : v = id := by
  have hcl : IsClosed (Set.range v) := (isCompact_range hvc).isClosed
  funext x
  by_cases hX : Nonempty X
  · obtain ⟨y⟩ := hX
    have hsub : MulAction.orbit G (v y) ⊆ Set.range v := by
      rintro _ ⟨g, rfl⟩
      exact ⟨g • v y, hinv g y⟩
    have : x ∈ Set.range v := by
      have := (hmin (v y)).closure_eq ▸ (Set.mem_univ x)
      exact hcl.closure_subset_iff.mpr hsub this
    obtain ⟨z, rfl⟩ := this
    exact congrFun hvv z
  · exact absurd ⟨x⟩ hX

/-- In a minimal closed left ideal `L`, `L = E ∘ q` for every `q ∈ L`. -/
lemma LI_eq_comp [CompactSpace X] [T2Space X]
    (hW : ∀ p ∈ envelopingSemigroup G X, Continuous p)
    {L : Set (X → X)} (hL : Minimal (IsLI (X := X) G) L) {q : X → X} (hq : q ∈ L) :
    ∀ v ∈ L, ∃ r ∈ envelopingSemigroup G X, r ∘ q = v := by
  have hqE : q ∈ envelopingSemigroup G X := hL.prop.2.2.1 hq
  set L' := (fun r : X → X => r ∘ q) '' envelopingSemigroup G X
  have hL' : IsLI G L' := by
    refine ⟨⟨_, ⟨_, smul_mem_E (1 : G), rfl⟩⟩, (isCompact_E_comp (G := G) q).isClosed, ?_, ?_⟩
    · rintro _ ⟨r, hr, rfl⟩; exact comp_mem_E hr (hW r hr) hqE
    · rintro e he _ ⟨r, hr, rfl⟩; exact ⟨e ∘ r, comp_mem_E he (hW e he) hr, rfl⟩
  have hsub : L' ⊆ L := by
    rintro _ ⟨r, hr, rfl⟩; exact hL.prop.2.2.2 r hr q hq
  have := hL.2 hL' hsub
  intro v hv
  exact this hv

open Filter in
lemma no_order [CompactSpace X]
    (hW : ∀ p ∈ envelopingSemigroup G X, Continuous p)
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (g : ℕ → X → X) (hg : ∀ n, g n ∈ envelopingSemigroup G X) (z : ℕ → X)
    (h1 : ∀ n m, n ≤ m → g n (z m) ∈ A) (h2 : ∀ n m, m < n → g n (z m) ∈ B) : False := by
  obtain ⟨zs, -, hzs⟩ := (isCompact_univ (X := X)).exists_mapClusterPt (f := atTop) (u := z)
    (by simp)
  obtain ⟨p, hpE, hp⟩ := (isCompact_E (G := G) (X := X)).exists_mapClusterPt (f := atTop) (u := g)
    (by simpa using (⟨0, fun n _ => hg n⟩ : ∃ a : ℕ, ∀ b, a ≤ b → g b ∈ envelopingSemigroup G X))
  have hpc := hW p hpE
  have hA1 : ∀ n, g n zs ∈ A := by
    intro n
    have := hzs.continuousAt_comp (hW _ (hg n)).continuousAt
    exact hA.mem_of_mapClusterPt this (eventually_atTop.2 ⟨n, fun m hm => h1 n m hm⟩)
  have hA2 : p zs ∈ A := by
    have := hp.continuousAt_comp (continuous_apply zs).continuousAt
    exact hA.mem_of_mapClusterPt this (Eventually.of_forall hA1)
  have hB1 : ∀ m, p (z m) ∈ B := by
    intro m
    have := hp.continuousAt_comp (continuous_apply (z m)).continuousAt
    exact hB.mem_of_mapClusterPt this (eventually_atTop.2 ⟨m+1, fun n hn => h2 n m hn⟩)
  have hB2 : p zs ∈ B := by
    have := hzs.continuousAt_comp hpc.continuousAt
    exact hB.mem_of_mapClusterPt this (Eventually.of_forall hB1)
  exact hAB.ne_of_mem hA2 hB2 rfl


lemma step [CompactSpace X] [ContinuousConstSMul G X]
    (hmin : ∀ x : X, Dense (MulAction.orbit G x))
    {p : X → X} (hp : p ∈ envelopingSemigroup G X) {UA UB : Set X} (hUB : IsOpen UB)
    (hpUB : ∀ x, p x ∈ UB) {a : X} (ha : a ∈ UA)
    (O F : Set X) (hO : IsOpen O) (hOne : O.Nonempty) (hF : F.Finite) :
    ∃ g ∈ envelopingSemigroup G X, ∃ w ∈ O, g w ∈ UA ∧ ∀ f ∈ F, g f ∈ UB := by
  obtain ⟨o, ho⟩ := hOne
  have hcov : (Set.univ : Set X) ⊆ ⋃ k : G, (fun x => k • x) ⁻¹' O := by
    intro t _
    obtain ⟨_, hk, ⟨k, rfl⟩⟩ := (hmin t).inter_open_nonempty O hO ⟨o, ho⟩
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover _
    (fun k => hO.preimage (continuous_const_smul k)) hcov
  set S : Set X := ⋃ k ∈ K, (fun x => k⁻¹ • x) '' F
  have hS : S.Finite := Set.Finite.biUnion K.finite_toSet fun k _ => hF.image _
  have hN : IsOpen {f : X → X | ∀ s ∈ S, f s ∈ UB} := by
    have : {f : X → X | ∀ s ∈ S, f s ∈ UB} = ⋂ s ∈ S, (fun f : X → X => f s) ⁻¹' UB := by
      ext f; simp
    rw [this]
    exact hS.isOpen_biInter fun s _ => hUB.preimage (continuous_apply s)
  obtain ⟨_, hqN, ⟨q, rfl⟩⟩ := mem_closure_iff.1 hp _ hN (fun s _ => hpUB s)
  have : q⁻¹ • a ∈ ⋃ k ∈ K, (fun x => k • x) ⁻¹' O := hK (Set.mem_univ _)
  simp only [Set.mem_iUnion, Set.mem_preimage] at this
  obtain ⟨k, hkK, hk⟩ := this
  refine ⟨fun x => (q * k⁻¹) • x, smul_mem_E _, k • q⁻¹ • a, hk, ?_, ?_⟩
  · simp [mul_smul]; exact ha
  · intro f hf
    have := hqN (k⁻¹ • f) (Set.mem_biUnion hkK ⟨f, hf, rfl⟩)
    simpa [mul_smul] using this

lemma surj_E [CompactSpace X] [T2Space X] [ContinuousConstSMul G X]
    (hmin : ∀ x : X, Dense (MulAction.orbit G x))
    (hW : ∀ p ∈ envelopingSemigroup G X, Continuous p)
    (p : X → X) (hp : p ∈ envelopingSemigroup G X) : Function.Surjective p := by
  by_contra hns
  obtain ⟨a, ha⟩ : ∃ a, a ∉ Set.range p := by
    simpa [Function.Surjective, Set.mem_range] using hns
  have hR : IsClosed (Set.range p) := (isCompact_range (hW p hp)).isClosed
  obtain ⟨C1, hC1, hC1c, hC1s⟩ := exists_mem_nhds_isClosed_subset (hR.isOpen_compl.mem_nhds ha)
  obtain ⟨C2, hC2, hC2c, hC2s⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hC1)
  have hpUB : ∀ x, p x ∈ C1ᶜ := fun x hx => hC1s hx ⟨x, rfl⟩
  have key : ∀ O F : Set X, ∃ g : X → X, ∃ w : X, (IsOpen O ∧ O.Nonempty ∧ F.Finite →
      g ∈ envelopingSemigroup G X ∧ w ∈ O ∧ g w ∈ interior C2 ∧ ∀ f ∈ F, g f ∈ C1ᶜ) := by
    intro O F
    by_cases hc : IsOpen O ∧ O.Nonempty ∧ F.Finite
    · obtain ⟨g, hg, w, hw, h1, h2⟩ :=
        step hmin hp hC1c.isOpen_compl hpUB (mem_interior_iff_mem_nhds.2 hC2) O F hc.1 hc.2.1 hc.2.2
      exact ⟨g, w, fun _ => ⟨hg, hw, h1, h2⟩⟩
    · exact ⟨id, a, fun h => absurd h hc⟩
  choose gs ws hall using key
  have hgs : ∀ O F, IsOpen O → O.Nonempty → F.Finite → gs O F ∈ envelopingSemigroup G X :=
    fun O F h1 h2 h3 => (hall O F ⟨h1, h2, h3⟩).1
  have hws : ∀ O F, IsOpen O → O.Nonempty → F.Finite → ws O F ∈ O :=
    fun O F h1 h2 h3 => (hall O F ⟨h1, h2, h3⟩).2.1
  have hgw : ∀ O F, IsOpen O → O.Nonempty → F.Finite → gs O F (ws O F) ∈ interior C2 :=
    fun O F h1 h2 h3 => (hall O F ⟨h1, h2, h3⟩).2.2.1
  have hgF : ∀ O F, IsOpen O → O.Nonempty → F.Finite → ∀ f ∈ F, gs O F f ∈ C1ᶜ :=
    fun O F h1 h2 h3 => (hall O F ⟨h1, h2, h3⟩).2.2.2
  let st : ℕ → Set X × Set X := fun n => Nat.rec (Set.univ, ∅)
    (fun _ s => (s.1 ∩ (gs s.1 s.2) ⁻¹' interior C2, insert (ws s.1 s.2) s.2)) n
  have hst0 : st 0 = (Set.univ, ∅) := rfl
  have hstS : ∀ n, st (n+1) = ((st n).1 ∩ (gs (st n).1 (st n).2) ⁻¹' interior C2,
      insert (ws (st n).1 (st n).2) (st n).2) := fun n => rfl
  set g : ℕ → X → X := fun n => gs (st n).1 (st n).2
  set z : ℕ → X := fun n => ws (st n).1 (st n).2
  have inv : ∀ n, IsOpen (st n).1 ∧ (st n).1.Nonempty ∧ (st n).2.Finite ∧
      g n ∈ envelopingSemigroup G X ∧ z n ∈ (st n).1 ∧ g n (z n) ∈ interior C2 ∧
      ∀ f ∈ (st n).2, g n f ∈ C1ᶜ := by
    intro n
    have base : ∀ n, IsOpen (st n).1 ∧ (st n).1.Nonempty ∧ (st n).2.Finite := by
      intro n
      induction n with
      | zero => rw [hst0]; exact ⟨isOpen_univ, ⟨a, trivial⟩, Set.finite_empty⟩
      | succ n ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        rw [hstS]
        refine ⟨h1.inter (isOpen_interior.preimage (hW _ (hgs _ _ h1 h2 h3))),
          ⟨_, hws _ _ h1 h2 h3, hgw _ _ h1 h2 h3⟩, h3.insert _⟩
    obtain ⟨h1, h2, h3⟩ := base n
    exact ⟨h1, h2, h3, hgs _ _ h1 h2 h3, hws _ _ h1 h2 h3, hgw _ _ h1 h2 h3, hgF _ _ h1 h2 h3⟩
  have anti : ∀ n m, n ≤ m → (st m).1 ⊆ (st n).1 := by
    intro n m hnm
    induction hnm with
    | refl => exact le_rfl
    | step _ ih => rw [hstS]; exact Set.inter_subset_left.trans ih
  have memF : ∀ m n, m < n → z m ∈ (st n).2 := by
    intro m n hmn
    induction hmn with
    | refl => rw [hstS]; exact Set.mem_insert _ _
    | step _ ih => rw [hstS]; exact Set.mem_insert_of_mem _ ih
  have hd : Disjoint C2 (interior C1)ᶜ :=
    Set.disjoint_left.2 fun x hx hx' => hx' (hC2s hx)
  have hgE : ∀ n, g n ∈ envelopingSemigroup G X := fun n => (inv n).2.2.2.1
  have hA : ∀ n m, n ≤ m → g n (z m) ∈ C2 := by
    intro n m hnm
    rcases hnm.lt_or_eq with h | h
    · have h' : z m ∈ (st (n+1)).1 := anti (n+1) m h (inv m).2.2.2.2.1
      rw [hstS] at h'
      exact interior_subset h'.2
    · subst h; exact interior_subset (inv n).2.2.2.2.2.1
  have hB : ∀ n m, m < n → g n (z m) ∈ (interior C1)ᶜ := by
    intro n m hmn h
    exact (inv n).2.2.2.2.2.2 _ (memF m n hmn) (interior_subset h)
  exact no_order hW hC2c isOpen_interior.isClosed_compl hd g hgE z hA hB

lemma core [CompactSpace X] [T2Space X] [ContinuousConstSMul G X]
    (hmin : ∀ x : X, Dense (MulAction.orbit G x))
    (hW : ∀ p ∈ envelopingSemigroup G X, Continuous p)
    {L : Set (X → X)} (hL : Minimal (IsLI (X := X) G) L) {v : X → X} (hv : v ∈ L)
    (hvv : v ∘ v = v) : v = id := by
  have hs := surj_E hmin hW v (hL.prop.2.2.1 hv)
  funext t
  obtain ⟨s, rfl⟩ := hs t
  exact congrFun hvv s

lemma left_inv [CompactSpace X] [T2Space X] [ContinuousConstSMul G X]
    (hmin : ∀ x : X, Dense (MulAction.orbit G x))
    (hW : ∀ p ∈ envelopingSemigroup G X, Continuous p)
    (p : X → X) (hp : p ∈ envelopingSemigroup G X) :
    ∃ r ∈ envelopingSemigroup G X, r ∘ p = id := by
  obtain ⟨L, hLsub, hLmin⟩ := exists_minimal_LI hW p hp
  obtain ⟨v, hv, hvv⟩ := exists_idem_LI hLmin.prop
  obtain ⟨r, hr, rfl⟩ := hLsub hv
  exact ⟨r, hr, core hmin hW hLmin hv hvv⟩

end OMA.S_mo_211099

theorem OMA.solution : type_of% @OMA.S_mo_211099.main := by
  intro G X _ _ _ _ _ _ hmin hW x y hxy p hp
  exact OMA.S_mo_211099.distal_of_left_inv (OMA.S_mo_211099.left_inv hmin hW) x y hxy p hp
