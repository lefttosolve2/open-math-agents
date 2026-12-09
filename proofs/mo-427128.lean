import OMAStatements.S_mo_427128

/-!
# Disproof of MathOverflow 427128: Do topoi have injective hulls?

We disprove the statement that every Grothendieck topos admits an essential embedding into an
injective Grothendieck topos.

## Proof outline
1. Construct the atomless complete Boolean algebra `CohenBA` (regular-open subsets of the binary
   tree `List Bool`), and its localic Grothendieck topos `Sh(CohenBA)`.
2. Show that every injective Grothendieck topos `I` is a retract of a presheaf topos `Psh(C)`
   along the sheafification embedding, hence its frame of subterminal sheaves `M = ClosedDownset J`
   is spatial.
3. For any essential embedding `f : Sh(CohenBA) → I` into an injective topos `I`, the induced
   frame homomorphism `h : M → CohenBA` is surjective. Any point `φ` of `M` whose prime `p` lies
   above `z₀ = sSup (h⁻¹ ⊥)` must satisfy `h p = ⊤` (otherwise `φ` descends to a point of
   `CohenBA`, contradicting atomlessness).
4. Using `CutSubframe p = { m : M | m ≤ p ∨ m = ⊤ }` and essentiality of `f`, every `p` with
   `h p = ⊤` satisfies `∀ m < ⊤, m ≤ p`. Separating `⊤ ≰ z₀` produces a prime `p₁ < ⊤` with
   `h p₁ = ⊤`, and picking `⊥ < b < ⊤` in `CohenBA` produces a second prime `p₂` separating `p₁`
   from `(mb ⊓ p₁) ⊔ z₀`, yielding `p₁ ≤ p₂` and `φ₂ p₁ ∧ ¬ φ₂ p₂`, contradiction.
-/

namespace DisproofMO427128

open CategoryTheory Opposite Limits
open OMA.S_mo_427128

/-! ### Section 1: The Cohen atomless complete Boolean algebra -/

abbrev BitStr := List Bool

def negSet (S : Set BitStr) : Set BitStr :=
  { u | ∀ w, u <+: w → w ∉ S }

def regCl (S : Set BitStr) : Set BitStr :=
  negSet (negSet S)

lemma mem_regCl_iff {S : Set BitStr} {u : BitStr} :
    u ∈ regCl S ↔ ∀ v, u <+: v → ∃ w, v <+: w ∧ w ∈ S := by
  constructor
  · intro hu v hv
    by_contra h
    push Not at h
    exact hu v hv h
  · intro hu v hv hneg
    obtain ⟨w, hvw, hw⟩ := hu v hv
    exact hneg w hvw hw

lemma subset_regCl_of_upward {S : Set BitStr} (hS : ∀ ⦃u v⦄, u <+: v → u ∈ S → v ∈ S) :
    S ⊆ regCl S := by
  intro u hu
  rw [mem_regCl_iff]
  exact fun v hv => ⟨v, List.prefix_refl v, hS hv hu⟩

lemma regCl_upward (S : Set BitStr) ⦃u v : BitStr⦄ (huv : u <+: v) (hu : u ∈ regCl S) :
    v ∈ regCl S := by
  rw [mem_regCl_iff] at hu ⊢
  exact fun w hvw => hu w (huv.trans hvw)

lemma regCl_mono {S T : Set BitStr} (h : S ⊆ T) : regCl S ⊆ regCl T := by
  intro u hu
  rw [mem_regCl_iff] at hu ⊢
  intro v hv
  obtain ⟨w, hvw, hw⟩ := hu v hv
  exact ⟨w, hvw, h hw⟩

lemma regCl_idem (S : Set BitStr) : regCl (regCl S) = regCl S := by
  apply Set.Subset.antisymm
  · intro u hu
    rw [mem_regCl_iff] at hu ⊢
    intro v hv
    obtain ⟨w, hvw, hw⟩ := hu v hv
    rw [mem_regCl_iff] at hw
    obtain ⟨z, hwz, hz⟩ := hw w (List.prefix_refl w)
    exact ⟨z, hvw.trans hwz, hz⟩
  · exact subset_regCl_of_upward (regCl_upward S)

lemma negSet_regCl_of_upward {S : Set BitStr} (hS : ∀ ⦃u v⦄, u <+: v → u ∈ S → v ∈ S) :
    regCl (negSet S) = negSet S := by
  apply Set.Subset.antisymm
  · intro u hu w huw hw
    rw [mem_regCl_iff] at hu
    obtain ⟨z, hwz, hz⟩ := hu w huw
    exact hz z (List.prefix_refl z) (hS hwz hw)
  · intro u hu
    rw [mem_regCl_iff]
    exact fun v hv => ⟨v, List.prefix_refl v, fun w hvw => hu w (hv.trans hvw)⟩

structure CohenBA where
  carrier : Set BitStr
  reg : regCl carrier = carrier

lemma CohenBA.ext {a b : CohenBA} (h : a.carrier = b.carrier) : a = b := by
  cases a; cases b; cases h; rfl

lemma CohenBA.upward (a : CohenBA) ⦃u v : BitStr⦄ (huv : u <+: v) (hu : u ∈ a.carrier) :
    v ∈ a.carrier := by
  rw [← a.reg] at hu ⊢
  exact regCl_upward a.carrier huv hu

def CohenBA.compl (a : CohenBA) : CohenBA where
  carrier := negSet a.carrier
  reg := negSet_regCl_of_upward a.upward

instance : CompleteLattice CohenBA where
  le a b := a.carrier ⊆ b.carrier
  le_refl _ := Set.Subset.refl _
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := CohenBA.ext (Set.Subset.antisymm h1 h2)
  bot := ⟨∅, by
    ext u
    simp only [mem_regCl_iff, Set.mem_empty_iff_false, and_false, exists_false, iff_false]
    intro h; exact h u (List.prefix_refl u)⟩
  bot_le _ := Set.empty_subset _
  top := ⟨Set.univ, by
    ext u
    simp only [mem_regCl_iff, Set.mem_univ, and_true, iff_true]
    exact fun v _ => ⟨v, List.prefix_refl v⟩⟩
  le_top _ := Set.subset_univ _
  inf a b := ⟨a.carrier ∩ b.carrier, by
    apply Set.Subset.antisymm
    · intro u hu
      exact ⟨a.reg ▸ regCl_mono Set.inter_subset_left hu,
             b.reg ▸ regCl_mono Set.inter_subset_right hu⟩
    · exact subset_regCl_of_upward fun _ _ huv ⟨h1, h2⟩ => ⟨a.upward huv h1, b.upward huv h2⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2
  sup a b := ⟨regCl (a.carrier ∪ b.carrier), regCl_idem _⟩
  le_sup_left a b := by
    calc a.carrier = regCl a.carrier := a.reg.symm
      _ ⊆ regCl (a.carrier ∪ b.carrier) := regCl_mono Set.subset_union_left
  le_sup_right a b := by
    calc b.carrier = regCl b.carrier := b.reg.symm
      _ ⊆ regCl (a.carrier ∪ b.carrier) := regCl_mono Set.subset_union_right
  sup_le a b c ha hb := by
    calc regCl (a.carrier ∪ b.carrier)
        ⊆ regCl c.carrier := regCl_mono (Set.union_subset ha hb)
      _ = c.carrier := c.reg
  sInf 𝒜 := ⟨⋂ a ∈ 𝒜, a.carrier, by
    apply Set.Subset.antisymm
    · intro u hu
      simp only [Set.mem_iInter]
      intro a ha
      have hsub : (⋂ b ∈ 𝒜, b.carrier) ⊆ a.carrier := Set.biInter_subset_of_mem ha
      exact a.reg ▸ regCl_mono hsub hu
    · exact subset_regCl_of_upward fun _ _ huv hu => by
        simp only [Set.mem_iInter] at hu ⊢
        exact fun a ha => a.upward huv (hu a ha)⟩
  isGLB_sInf 𝒜 :=
    ⟨fun _ ha => Set.biInter_subset_of_mem ha,
     fun _ h u hu => by
       simp only [Set.mem_iInter]
       exact fun a ha => h ha hu⟩
  sSup 𝒜 := ⟨regCl (⋃ a ∈ 𝒜, a.carrier), regCl_idem _⟩
  isLUB_sSup 𝒜 :=
    ⟨fun a ha => by
       change a.carrier ⊆ regCl (⋃ b ∈ 𝒜, b.carrier)
       rw [← a.reg]
       exact regCl_mono (Set.subset_biUnion_of_mem ha),
     fun b h => by
       change regCl (⋃ a ∈ 𝒜, a.carrier) ⊆ b.carrier
       calc regCl (⋃ a ∈ 𝒜, a.carrier)
           ⊆ regCl b.carrier := regCl_mono (Set.iUnion₂_subset h)
         _ = b.carrier := b.reg⟩

noncomputable instance : Order.Frame CohenBA :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a 𝒜 => by
        intro u ⟨hua, hu⟩
        rw [← (⨆ b ∈ 𝒜, a ⊓ b).reg, mem_regCl_iff]
        change u ∈ regCl (⋃ b ∈ 𝒜, b.carrier) at hu
        rw [mem_regCl_iff] at hu
        intro v huv
        obtain ⟨w, hvw, hw⟩ := hu v huv
        simp only [Set.mem_iUnion, exists_prop] at hw
        obtain ⟨b, hb, hwb⟩ := hw
        have hle : a ⊓ b ≤ ⨆ c ∈ 𝒜, a ⊓ c := le_biSup (fun c => a ⊓ c) hb
        exact ⟨w, hvw, hle ⟨a.upward (huv.trans hvw) hua, hwb⟩⟩ }

lemma CohenBA.inf_compl (a : CohenBA) : a ⊓ a.compl = ⊥ := by
  apply CohenBA.ext
  ext u
  change u ∈ a.carrier ∩ negSet a.carrier ↔ u ∈ (∅ : Set BitStr)
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  intro ⟨hu1, hu2⟩
  exact hu2 u (List.prefix_refl u) hu1

lemma CohenBA.sup_compl (a : CohenBA) : a ⊔ a.compl = ⊤ := by
  apply CohenBA.ext
  ext u
  change u ∈ regCl (a.carrier ∪ negSet a.carrier) ↔ u ∈ (Set.univ : Set BitStr)
  simp only [Set.mem_univ, iff_true, mem_regCl_iff]
  intro v _
  by_cases h : ∃ w, v <+: w ∧ w ∈ a.carrier
  · obtain ⟨w, hvw, hw⟩ := h
    exact ⟨w, hvw, Or.inl hw⟩
  · push Not at h
    exact ⟨v, List.prefix_refl v, Or.inr h⟩

lemma CohenBA.bot_lt_top : (⊥ : CohenBA) < ⊤ := by
  refine lt_of_le_of_ne bot_le ?_
  intro h
  have hmem : ([] : BitStr) ∈ (⊤ : CohenBA).carrier := Set.mem_univ []
  rw [← h] at hmem
  exact hmem

lemma CohenBA.atomless (a : CohenBA) (ha : a ≠ ⊥) :
    ∃ b : CohenBA, ⊥ < b ∧ b < a := by
  have hne : a.carrier.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact ha (CohenBA.ext h)
  obtain ⟨u, hu⟩ := hne
  let S0 : Set BitStr := { w | (u ++ [false]) <+: w }
  let b : CohenBA := ⟨regCl S0, regCl_idem S0⟩
  have huf : u ++ [false] ∈ b.carrier := by
    apply subset_regCl_of_upward (S := S0)
    · intro _ _ hxy hx; exact hx.trans hxy
    · exact List.prefix_refl _
  have hb_pos : ⊥ < b := by
    refine lt_of_le_of_ne bot_le ?_
    intro h
    rw [← h] at huf
    exact huf
  have hb_le : b ≤ a := by
    change regCl S0 ⊆ a.carrier
    calc regCl S0
        ⊆ regCl a.carrier := regCl_mono fun _ hw =>
          a.upward ((List.prefix_append u [false]).trans hw) hu
      _ = a.carrier := a.reg
  have hut : u ++ [true] ∈ a.carrier := a.upward (List.prefix_append u [true]) hu
  have hut_not : u ++ [true] ∉ b.carrier := by
    intro hmem
    rw [mem_regCl_iff] at hmem
    obtain ⟨w, hw1, hw2⟩ := hmem (u ++ [true]) (List.prefix_refl _)
    obtain ⟨t1, ht1⟩ := hw1
    obtain ⟨t2, ht2⟩ := hw2
    have heq : (u ++ [true]) ++ t1 = (u ++ [false]) ++ t2 := ht1.trans ht2.symm
    simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
      List.nil_append, List.cons.injEq] at heq
    exact Bool.false_ne_true heq.1.symm
  refine ⟨b, hb_pos, lt_of_le_of_ne hb_le ?_⟩
  intro h
  exact hut_not (h ▸ hut)

/-! ### Section 2: Canonical Grothendieck topology on a frame -/

def FrameTopo (N : Type) [Order.Frame N] : GrothendieckTopology N where
  sieves n := { R : Sieve n | n ≤ sSup { m : N | ∃ h : m ≤ n, R.arrows (homOfLE h) } }
  top_mem' n := le_sSup ⟨le_rfl, trivial⟩
  pullback_stable' {n m} R f hR := by
    change n ≤ sSup { k : N | ∃ h : k ≤ n, R.arrows (homOfLE h) } at hR
    change m ≤ sSup { k : N | ∃ h : k ≤ m, (R.pullback f).arrows (homOfLE h) }
    have hmn : m ≤ n := leOfHom f
    calc m = m ⊓ n := (inf_eq_left.mpr hmn).symm
      _ ≤ m ⊓ sSup { k : N | ∃ h : k ≤ n, R.arrows (homOfLE h) } := inf_le_inf_left m hR
      _ = ⨆ k ∈ { k : N | ∃ h : k ≤ n, R.arrows (homOfLE h) }, m ⊓ k := inf_sSup_eq
      _ ≤ sSup { k : N | ∃ h : k ≤ m, (R.pullback f).arrows (homOfLE h) } := by
        refine iSup₂_le ?_
        rintro k ⟨hkn, hkR⟩
        refine le_sSup ⟨inf_le_left, ?_⟩
        change R.arrows (homOfLE inf_le_left ≫ f)
        have hcomp : (homOfLE inf_le_left ≫ f : m ⊓ k ⟶ n) =
            homOfLE inf_le_right ≫ homOfLE hkn := rfl
        rw [hcomp]
        exact R.downward_closed hkR _
  transitive' {n} R hR S hS := by
    change n ≤ sSup { m : N | ∃ h : m ≤ n, R.arrows (homOfLE h) } at hR
    change n ≤ sSup { k : N | ∃ h : k ≤ n, S.arrows (homOfLE h) }
    refine hR.trans (sSup_le ?_)
    rintro m ⟨hmn, hmR⟩
    have hmS : m ≤ sSup { k : N | ∃ h : k ≤ m, (S.pullback (homOfLE hmn)).arrows (homOfLE h) } :=
      hS hmR
    refine hmS.trans (sSup_le ?_)
    rintro k ⟨hkm, hkS⟩
    exact le_sSup ⟨hkm.trans hmn, hkS⟩

abbrev FrameSite (N : Type) [Order.Frame N] : Site :=
  ⟨N, FrameTopo N⟩

/-! ### Section 3: Closed downsets and subterminal sheaves -/

structure ClosedDownset {D : Type} [SmallCategory D] (K : GrothendieckTopology D) where
  carrier : Set D
  down : ∀ ⦃c d : D⦄, (c ⟶ d) → d ∈ carrier → c ∈ carrier
  closed : ∀ (d : D) (R : Sieve d), R ∈ K d →
    (∀ ⦃c : D⦄ (f : c ⟶ d), R.arrows f → c ∈ carrier) → d ∈ carrier

lemma ClosedDownset.ext {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
    {S T : ClosedDownset K} (h : S.carrier = T.carrier) : S = T := by
  cases S; cases T; cases h; rfl

def sieveOf {D : Type} [SmallCategory D] (U : Set D)
    (hU : ∀ ⦃c d : D⦄, (c ⟶ d) → d ∈ U → c ∈ U) (d : D) : Sieve d where
  arrows {c} _ := c ∈ U
  downward_closed := fun hc g => hU g hc

def clK {D : Type} [SmallCategory D] (K : GrothendieckTopology D) (U : Set D)
    (hU : ∀ ⦃c d : D⦄, (c ⟶ d) → d ∈ U → c ∈ U) : ClosedDownset K where
  carrier := { d : D | sieveOf U hU d ∈ K d }
  down := fun {c d} f hd => by
    change sieveOf U hU c ∈ K c
    have hpb : (sieveOf U hU d).pullback f = sieveOf U hU c := by
      ext _ _; rfl
    rw [← hpb]
    exact K.pullback_stable f hd
  closed := fun d R hR hcov => by
    change sieveOf U hU d ∈ K d
    refine K.transitive hR (sieveOf U hU d) ?_
    intro c f hf
    have hpb : (sieveOf U hU d).pullback f = sieveOf U hU c := by
      ext _ _; rfl
    rw [hpb]
    exact hcov f hf

lemma subset_clK {D : Type} [SmallCategory D] (K : GrothendieckTopology D) (U : Set D)
    (hU : ∀ ⦃c d : D⦄, (c ⟶ d) → d ∈ U → c ∈ U) : U ⊆ (clK K U hU).carrier := by
  intro d hd
  change sieveOf U hU d ∈ K d
  have htop : sieveOf U hU d = ⊤ := by
    ext c f
    simp only [Sieve.top_apply, iff_true]
    exact hU f hd
  rw [htop]
  exact K.top_mem d

lemma clK_le_of_subset {D : Type} [SmallCategory D] {K : GrothendieckTopology D} (U : Set D)
    (hU : ∀ ⦃c d : D⦄, (c ⟶ d) → d ∈ U → c ∈ U) (T : ClosedDownset K) (h : U ⊆ T.carrier) :
    (clK K U hU).carrier ⊆ T.carrier := by
  intro d hd
  exact T.closed d (sieveOf U hU d) hd (fun _ _ hc => h hc)

lemma union_down {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
    (𝒜 : Set (ClosedDownset K)) :
    ∀ ⦃c d : D⦄, (c ⟶ d) → d ∈ (⋃ S ∈ 𝒜, S.carrier) → c ∈ (⋃ S ∈ 𝒜, S.carrier) := by
  intro c d f hd
  simp only [Set.mem_iUnion, exists_prop] at hd ⊢
  obtain ⟨S, hS, hdS⟩ := hd
  exact ⟨S, hS, S.down f hdS⟩

instance {D : Type} [SmallCategory D] (K : GrothendieckTopology D) :
    CompleteLattice (ClosedDownset K) where
  le S T := S.carrier ⊆ T.carrier
  le_refl _ := Set.Subset.refl _
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := ClosedDownset.ext (Set.Subset.antisymm h1 h2)
  bot := clK K ∅ (fun _ _ _ h => h.elim)
  bot_le T := clK_le_of_subset ∅ _ T (Set.empty_subset _)
  top := ⟨Set.univ, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  le_top _ := Set.subset_univ _
  inf S T := ⟨S.carrier ∩ T.carrier,
    fun _ _ f ⟨h1, h2⟩ => ⟨S.down f h1, T.down f h2⟩,
    fun d R hR hcov => ⟨S.closed d R hR (fun _ f hf => (hcov f hf).1),
                        T.closed d R hR (fun _ f hf => (hcov f hf).2)⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2
  sup S T := clK K (S.carrier ∪ T.carrier)
    (fun _ _ f h => h.elim (fun h1 => Or.inl (S.down f h1)) (fun h2 => Or.inr (T.down f h2)))
  le_sup_left S T := Set.subset_union_left.trans (subset_clK K _ _)
  le_sup_right S T := Set.subset_union_right.trans (subset_clK K _ _)
  sup_le S T U hS hT := clK_le_of_subset _ _ U (Set.union_subset hS hT)
  sInf 𝒜 := ⟨⋂ S ∈ 𝒜, S.carrier,
    fun _ _ f hd => by
      simp only [Set.mem_iInter] at hd ⊢
      exact fun S hS => S.down f (hd S hS),
    fun d R hR hcov => by
      simp only [Set.mem_iInter]
      exact fun S hS => S.closed d R hR (fun _ f hf => by
        have := hcov f hf
        simp only [Set.mem_iInter] at this
        exact this S hS)⟩
  isGLB_sInf 𝒜 :=
    ⟨fun _ hS => Set.biInter_subset_of_mem hS,
     fun _ h d hd => by
       simp only [Set.mem_iInter]
       exact fun S hS => h hS hd⟩
  sSup 𝒜 := clK K (⋃ S ∈ 𝒜, S.carrier) (union_down 𝒜)
  isLUB_sSup 𝒜 :=
    ⟨fun _ hS => (Set.subset_biUnion_of_mem hS).trans (subset_clK K _ _),
     fun T h => clK_le_of_subset _ _ T (Set.iUnion₂_subset h)⟩

noncomputable instance {D : Type} [SmallCategory D] (K : GrothendieckTopology D) :
    Order.Frame (ClosedDownset K) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun S 𝒜 => by
        intro d ⟨hdS, hdSup⟩
        change sieveOf _ _ d ∈ K d
        have hS : sieveOf S.carrier S.down d ∈ K d := by
          have htop : sieveOf S.carrier S.down d = ⊤ := by
            ext c f
            simp only [Sieve.top_apply, iff_true]
            exact S.down f hdS
          rw [htop]
          exact K.top_mem d
        have hInter : sieveOf S.carrier S.down d ⊓
            sieveOf (⋃ T ∈ 𝒜, T.carrier) (union_down 𝒜) d ∈ K d :=
          K.intersection_covering hS hdSup
        refine K.superset_covering ?_ hInter
        intro c f ⟨hcS, hcU⟩
        simp only [sieveOf, Set.mem_iUnion, exists_prop] at hcU ⊢
        obtain ⟨T, hT, hcT⟩ := hcU
        refine ⟨S ⊓ T, ?_, hcS, hcT⟩
        exact ⟨T, by simp [hT]⟩ }

lemma bot_sSup_carrier {D : Type} [SmallCategory D]
    (𝒜 : Set (ClosedDownset (⊥ : GrothendieckTopology D))) :
    (sSup 𝒜).carrier = ⋃ S ∈ 𝒜, S.carrier := by
  ext d
  change sieveOf (⋃ S ∈ 𝒜, S.carrier) (union_down 𝒜) d ∈ (⊥ : GrothendieckTopology D) d ↔ _
  rw [GrothendieckTopology.bot_covering]
  constructor
  · intro htop
    have h1 : (sieveOf (⋃ S ∈ 𝒜, S.carrier) (union_down 𝒜) d).arrows (𝟙 d) := by
      rw [htop]; trivial
    exact h1
  · intro hd
    ext c f
    simp only [Sieve.top_apply, iff_true]
    exact union_down 𝒜 f hd

/-- Subterminal presheaf associated to a closed downset. -/
def subtermPre {D : Type} [SmallCategory D] (K : GrothendieckTopology D) (S : ClosedDownset K) :
    Dᵒᵖ ⥤ Type where
  obj d := PLift (d.unop ∈ S.carrier)
  map f := TypeCat.ofHom fun h => ⟨S.down f.unop h.down⟩
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

lemma isSheaf_subtermPre {D : Type} [SmallCategory D] (K : GrothendieckTopology D)
    (S : ClosedDownset K) : Presheaf.IsSheaf K (subtermPre K S) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro d R hR x _
  have hd : d ∈ S.carrier := S.closed d R hR (fun _ f hf => (x f hf).down)
  refine ⟨⟨hd⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩

def subtermSheaf {D : Type} [SmallCategory D] (K : GrothendieckTopology D)
    (S : ClosedDownset K) : Sheaf K Type :=
  ⟨subtermPre K S, isSheaf_subtermPre K S⟩

def IsSubtermSheaf {D : Type} [SmallCategory D] {K : GrothendieckTopology D} (Q : Sheaf K Type) :
    Prop :=
  ∀ d : D, Subsingleton (Q.obj.obj (op d))

lemma isSubtermSheaf_subtermSheaf {D : Type} [SmallCategory D] (K : GrothendieckTopology D)
    (S : ClosedDownset K) : IsSubtermSheaf (subtermSheaf K S) :=
  fun _ => ⟨fun x y => by cases x; cases y; rfl⟩

lemma subtermSheaf_hom_nonempty_iff {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
    {S T : ClosedDownset K} :
    Nonempty (subtermSheaf K S ⟶ subtermSheaf K T) ↔ S ≤ T := by
  constructor
  · rintro ⟨φ⟩ d hd
    exact (φ.hom.app (op d) ⟨hd⟩).down
  · intro hST
    refine ⟨⟨{ app := fun _ => TypeCat.ofHom fun h => ⟨hST h.down⟩,
               naturality := fun _ _ _ => by ext _; rfl }⟩⟩

lemma subtermSheaf_eq_of_iso {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
    {S T : ClosedDownset K} (e : subtermSheaf K S ≅ subtermSheaf K T) : S = T :=
  le_antisymm (subtermSheaf_hom_nonempty_iff.mp ⟨e.hom⟩)
    (subtermSheaf_hom_nonempty_iff.mp ⟨e.inv⟩)

def closedDownsetOfSubterm {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
    (Q : Sheaf K Type) (hQ : IsSubtermSheaf Q) : ClosedDownset K where
  carrier := { d : D | Nonempty (Q.obj.obj (op d)) }
  down := fun {_ _} f ⟨x⟩ => ⟨Q.obj.map f.op x⟩
  closed := fun d R hR hcov => by
    have hsh : Presieve.IsSheaf K Q.obj := (isSheaf_iff_isSheaf_of_type K Q.obj).mp Q.property
    let fam : Presieve.FamilyOfElements Q.obj (R : Presieve d) :=
      fun _ f hf => Classical.choice (hcov f hf)
    have hcomp : fam.Compatible := fun _ _ _ _ _ _ _ _ _ _ => (hQ _).elim _ _
    obtain ⟨t, _, _⟩ := hsh R hR fam hcomp
    exact ⟨t⟩

noncomputable def subtermSheafIso {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
    (Q : Sheaf K Type) (hQ : IsSubtermSheaf Q) :
    Q ≅ subtermSheaf K (closedDownsetOfSubterm Q hQ) where
  hom := ⟨{ app := fun _ => TypeCat.ofHom fun x => ⟨⟨x⟩⟩,
            naturality := fun _ _ _ => by ext _; rfl }⟩
  inv := ⟨{ app := fun _ => TypeCat.ofHom fun h => Classical.choice h.down,
            naturality := fun _ _ _ => by ext _; exact (hQ _).elim _ _ }⟩
  hom_inv_id := by
    apply Sheaf.hom_ext
    ext d _
    exact (hQ d.unop).elim _ _
  inv_hom_id := by
    apply Sheaf.hom_ext
    ext _ _
    rfl

lemma isSubtermSheaf_iff_subsingleton_hom {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
    (Q : Sheaf K Type) :
    IsSubtermSheaf Q ↔ ∀ W : Sheaf K Type, Subsingleton (W ⟶ Q) := by
  constructor
  · intro hQ W
    refine ⟨fun _ _ => ?_⟩
    apply Sheaf.hom_ext
    ext d _
    exact (hQ d.unop).elim _ _
  · intro h d
    let adj := sheafificationAdjunction K Type
    have h1 : Subsingleton ((presheafToSheaf K Type).obj (yoneda.obj d) ⟶ Q) :=
      h ((presheafToSheaf K Type).obj (yoneda.obj d))
    have h2 : Subsingleton (yoneda.obj d ⟶ Q.obj) :=
      ⟨fun x y => (adj.homEquiv (yoneda.obj d) Q).symm.injective (h1.elim _ _)⟩
    exact ⟨fun x y => (yonedaEquiv (F := Q.obj) (X := d)).symm.injective (h2.elim _ _)⟩

lemma isSubtermSheaf_dir_obj {C D : Type} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeomMor (Sheaf J Type) (Sheaf K Type))
    (Q : Sheaf J Type) (hQ : IsSubtermSheaf Q) :
    IsSubtermSheaf (f.dir.obj Q) := by
  rw [isSubtermSheaf_iff_subsingleton_hom] at hQ ⊢
  intro W
  have := hQ (f.inv.obj W)
  exact (f.adj.homEquiv W Q).symm.subsingleton

lemma isSubtermSheaf_inv_obj {C D : Type} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeomMor (Sheaf J Type) (Sheaf K Type))
    (P : Sheaf K Type) (hP : IsSubtermSheaf P) :
    IsSubtermSheaf (f.inv.obj P) := by
  rw [isSubtermSheaf_iff_subsingleton_hom] at hP ⊢
  have : PreservesFiniteLimits f.inv := f.preservesFiniteLimits
  intro Z
  refine ⟨fun u v => ?_⟩
  let cone := limit.cone (pair P P)
  have hlim : IsLimit (f.inv.mapCone cone) := isLimitOfPreserves f.inv (limit.isLimit _)
  have hfst_eq_snd :
      cone.π.app ⟨WalkingPair.left⟩ = cone.π.app ⟨WalkingPair.right⟩ :=
    (hP cone.pt).elim _ _
  let cZ : Cone (pair P P ⋙ f.inv) :=
    { pt := Z,
      π :=
        { app := fun j => match j with
            | ⟨WalkingPair.left⟩ => u
            | ⟨WalkingPair.right⟩ => v,
          naturality := fun j1 j2 g => by
            cases j1 with | mk j1 =>
            cases j2 with | mk j2 =>
            have heq : j1 = j2 := Discrete.eq_of_hom g
            subst heq
            have hg : g = 𝟙 (Discrete.mk j1) := Subsingleton.elim _ _
            rw [hg]
            cases j1 <;> simp } }
  let w : Z ⟶ (f.inv.mapCone cone).pt := hlim.lift cZ
  have hw1 : w ≫ f.inv.map (cone.π.app ⟨WalkingPair.left⟩) = u := hlim.fac cZ ⟨WalkingPair.left⟩
  have hw2 : w ≫ f.inv.map (cone.π.app ⟨WalkingPair.right⟩) = v := hlim.fac cZ ⟨WalkingPair.right⟩
  exact hw1.symm.trans ((congr_arg (fun m => w ≫ f.inv.map m) hfst_eq_snd).trans hw2)

/-- Representable subterminal closed downset in `FrameTopo N`. -/
def repDownset {N : Type} [Order.Frame N] (n : N) : ClosedDownset (FrameTopo N) where
  carrier := { m : N | m ≤ n }
  down := fun _ _ f hm => (leOfHom f).trans hm
  closed := fun _ _ hR hcov => hR.trans (sSup_le fun _ ⟨hkm, hkR⟩ => hcov (homOfLE hkm) hkR)

lemma closedDownset_frameTopo_eq_repDownset {N : Type} [Order.Frame N]
    (S : ClosedDownset (FrameTopo N)) :
    S = repDownset (sSup S.carrier) := by
  apply ClosedDownset.ext
  ext m
  change m ∈ S.carrier ↔ m ≤ sSup S.carrier
  constructor
  · exact le_sSup
  · intro hm
    refine S.closed m (sieveOf S.carrier S.down m) ?_ (fun _ _ hc => hc)
    change m ≤ sSup { k : N | ∃ _ : k ≤ m, k ∈ S.carrier }
    calc m = m ⊓ sSup S.carrier := (inf_eq_left.mpr hm).symm
      _ = ⨆ k ∈ S.carrier, m ⊓ k := inf_sSup_eq
      _ ≤ sSup { k : N | ∃ _ : k ≤ m, k ∈ S.carrier } :=
        iSup₂_le fun _ hk => le_sSup ⟨inf_le_left, S.down (homOfLE inf_le_right) hk⟩

abbrev repSheaf {N : Type} [Order.Frame N] (n : N) : Sheaf (FrameTopo N) Type :=
  subtermSheaf (FrameTopo N) (repDownset n)

def repSheafHomEquiv {N : Type} [Order.Frame N] (n : N) (X : Sheaf (FrameTopo N) Type) :
    (repSheaf n ⟶ X) ≃ X.obj.obj (op n) where
  toFun φ := φ.hom.app (op n) ⟨le_rfl⟩
  invFun x :=
    ⟨{ app := fun _ => TypeCat.ofHom fun h => X.obj.map (homOfLE h.down).op x,
       naturality := fun _ m2 g => by
         ext h
         change X.obj.map (homOfLE ((leOfHom g.unop).trans h.down)).op x =
           X.obj.map g (X.obj.map (homOfLE h.down).op x)
         have : (homOfLE ((leOfHom g.unop).trans h.down) : m2.unop ⟶ n) =
             g.unop ≫ homOfLE h.down := rfl
         rw [this, op_comp, X.obj.map_comp]
         rfl }⟩
  left_inv φ := by
    apply Sheaf.hom_ext
    ext _ h
    have hnat := ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE h.down).op) ⟨le_rfl⟩
    exact hnat.symm
  right_inv x := by
    change X.obj.map (𝟙 (op n)) x = x
    simp

def repSheafInc {N : Type} [Order.Frame N] {m n : N} (hmn : m ≤ n) :
    repSheaf m ⟶ repSheaf n :=
  ⟨{ app := fun _ => TypeCat.ofHom fun hk => ⟨hk.down.trans hmn⟩,
     naturality := fun _ _ _ => by ext _; rfl }⟩

lemma repSheafHomEquiv_natural {N : Type} [Order.Frame N] {m n : N} (hmn : m ≤ n)
    {X Y : Sheaf (FrameTopo N) Type} (φ : repSheaf n ⟶ X) (ψ : X ⟶ Y) :
    repSheafHomEquiv m X (repSheafInc hmn ≫ φ) =
      X.obj.map (homOfLE hmn).op (repSheafHomEquiv n X φ) ∧
    repSheafHomEquiv n Y (φ ≫ ψ) = ψ.hom.app (op n) (repSheafHomEquiv n X φ) := by
  constructor
  · exact ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE hmn).op) ⟨le_rfl⟩
  · rfl

/-! ### Section 4: Geometric morphism induced by a frame homomorphism -/

structure MyFrameHom (N M : Type) [Order.Frame N] [Order.Frame M] where
  toFun : N → M
  map_top' : toFun ⊤ = ⊤
  map_inf' : ∀ a b : N, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_sSup' : ∀ S : Set N, toFun (sSup S) = sSup (toFun '' S)

lemma MyFrameHom.mono {N M : Type} [Order.Frame N] [Order.Frame M] (α : MyFrameHom N M)
    {a b : N} (h : a ≤ b) : α.toFun a ≤ α.toFun b := by
  have : α.toFun a = α.toFun a ⊓ α.toFun b := by
    rw [← α.map_inf', inf_eq_left.mpr h]
  rw [this]
  exact inf_le_right

lemma MyFrameHom.map_sup {N M : Type} [Order.Frame N] [Order.Frame M] (α : MyFrameHom N M)
    (a b : N) : α.toFun (a ⊔ b) = α.toFun a ⊔ α.toFun b := by
  have := α.map_sSup' {a, b}
  simpa [sSup_pair, Set.image_pair] using this

section GeomOfFrameHom

variable {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
variable {N : Type} [Order.Frame N] (α : MyFrameHom N (ClosedDownset K))

/-- Sections of a presheaf `P` over a closed downset `S`. -/
structure SectionOver (P : Dᵒᵖ ⥤ Type) (S : ClosedDownset K) where
  val : ∀ d : D, d ∈ S.carrier → P.obj (op d)
  nat : ∀ ⦃c d : D⦄ (f : c ⟶ d) (hd : d ∈ S.carrier),
    P.map f.op (val d hd) = val c (S.down f hd)

lemma SectionOver.ext {P : Dᵒᵖ ⥤ Type} {S : ClosedDownset K}
    {s t : SectionOver P S} (h : ∀ d hd, s.val d hd = t.val d hd) : s = t := by
  cases s; cases t; congr 1; funext d hd; exact h d hd

def preDir : (Dᵒᵖ ⥤ Type) ⥤ (Nᵒᵖ ⥤ Type) where
  obj P :=
    { obj := fun n => SectionOver P (α.toFun n.unop),
      map := fun {_ _} g => TypeCat.ofHom fun s =>
        ⟨fun d hd => s.val d (α.mono (leOfHom g.unop) hd),
         fun _ _ f hd => s.nat f (α.mono (leOfHom g.unop) hd)⟩,
      map_id := fun _ => by ext _; apply SectionOver.ext; intro _ _; rfl,
      map_comp := fun _ _ => by ext _; apply SectionOver.ext; intro _ _; rfl }
  map φ :=
    { app := fun _ => TypeCat.ofHom fun s =>
        ⟨fun d hd => φ.app (op d) (s.val d hd),
         fun _ d f hd => by
           have hnat := ConcreteCategory.congr_hom (φ.naturality f.op) (s.val d hd)
           change _ = φ.app _ (s.val _ _)
           rw [← s.nat f hd]
           exact hnat.symm⟩,
      naturality := fun _ _ _ => by ext _; apply SectionOver.ext; intro _ _; rfl }
  map_id _ := by ext _ _; apply SectionOver.ext; intro _ _; rfl
  map_comp _ _ := by ext _ _; apply SectionOver.ext; intro _ _; rfl

lemma isSheaf_preDir (Y : Sheaf K Type) :
    Presheaf.IsSheaf (FrameTopo N) ((preDir α).obj Y.obj) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro n R hR x hx
  have hY : Presieve.IsSheaf K Y.obj := (isSheaf_iff_isSheaf_of_type K Y.obj).mp Y.property
  let Mset : Set N := { m : N | ∃ h : m ≤ n, R.arrows (homOfLE h) }
  have hn_eq : n = sSup Mset :=
    le_antisymm hR (sSup_le fun _ ⟨hmn, _⟩ => hmn)
  let U : Set D := ⋃ m ∈ Mset, (α.toFun m).carrier
  have hU_down : ∀ ⦃c d : D⦄, (c ⟶ d) → d ∈ U → c ∈ U := by
    intro _ _ f hd
    simp only [U, Set.mem_iUnion, exists_prop] at hd ⊢
    obtain ⟨m, hm, hdm⟩ := hd
    exact ⟨m, hm, (α.toFun m).down f hdm⟩
  have hαn : α.toFun n = clK K U hU_down := by
    have h1 : α.toFun n = sSup (α.toFun '' Mset) := by rw [← α.map_sSup', ← hn_eq]
    rw [h1]
    apply ClosedDownset.ext
    have hUeq : (⋃ S ∈ α.toFun '' Mset, S.carrier) = U := by
      ext d; simp [U]
    change { d : D | sieveOf (⋃ S ∈ α.toFun '' Mset, S.carrier) _ d ∈ K d } =
      { d : D | sieveOf U hU_down d ∈ K d }
    ext d
    have hs : sieveOf (⋃ S ∈ α.toFun '' Mset, S.carrier) (union_down (α.toFun '' Mset)) d =
        sieveOf U hU_down d := by
      ext c _
      change c ∈ (⋃ S ∈ α.toFun '' Mset, S.carrier) ↔ c ∈ U
      rw [hUeq]
    change sieveOf _ _ d ∈ K d ↔ sieveOf U hU_down d ∈ K d
    rw [hs]
  have hagree : ∀ (m1 m2 : N) (hm1 : m1 ≤ n) (hR1 : R.arrows (homOfLE hm1))
      (hm2 : m2 ≤ n) (hR2 : R.arrows (homOfLE hm2)) (d : D)
      (hd1 : d ∈ (α.toFun m1).carrier) (hd2 : d ∈ (α.toFun m2).carrier),
      (x (homOfLE hm1) hR1).val d hd1 = (x (homOfLE hm2) hR2).val d hd2 := by
    intro m1 m2 hm1 hR1 hm2 hR2 d hd1 hd2
    have hcomp := hx (homOfLE (inf_le_left : m1 ⊓ m2 ≤ m1))
      (homOfLE (inf_le_right : m1 ⊓ m2 ≤ m2)) hR1 hR2 rfl
    have hd12 : d ∈ (α.toFun (m1 ⊓ m2)).carrier := by
      rw [α.map_inf']; exact ⟨hd1, hd2⟩
    exact congr_arg (fun s : SectionOver Y.obj (α.toFun (m1 ⊓ m2)) => s.val d hd12) hcomp
  have hval : ∀ d : D, d ∈ (α.toFun n).carrier →
      ∃! y : Y.obj.obj (op d),
        ∀ (m : N) (hmn : m ≤ n) (hmR : R.arrows (homOfLE hmn))
          {c : D} (f : c ⟶ d) (hc : c ∈ (α.toFun m).carrier),
          Y.obj.map f.op y = (x (homOfLE hmn) hmR).val c hc := by
    intro d hd
    have hSd : sieveOf U hU_down d ∈ K d := by
      rw [hαn] at hd; exact hd
    have hU_mem : ∀ {c : D}, c ∈ U →
        ∃ m : N, (∃ h : m ≤ n, R.arrows (homOfLE h)) ∧ c ∈ (α.toFun m).carrier := by
      intro c hc
      simpa [U, Mset] using hc
    let fam : Presieve.FamilyOfElements Y.obj (sieveOf U hU_down d : Presieve d) :=
      fun c _ hc =>
        have hc' := hU_mem hc
        let m := Classical.choose hc'
        let hm := Classical.choose_spec hc'
        (x (homOfLE hm.1.1) hm.1.2).val c hm.2
    have hfam_comp : fam.Compatible := by
      intro c1 c2 b g1 g2 f1 f2 hf1 hf2 _
      have hc1 := hU_mem hf1
      have hc2 := hU_mem hf2
      let m1 := Classical.choose hc1
      let hm1 := Classical.choose_spec hc1
      let m2 := Classical.choose hc2
      let hm2 := Classical.choose_spec hc2
      change Y.obj.map g1.op ((x (homOfLE hm1.1.1) hm1.1.2).val c1 hm1.2) =
        Y.obj.map g2.op ((x (homOfLE hm2.1.1) hm2.1.2).val c2 hm2.2)
      rw [(x (homOfLE hm1.1.1) hm1.1.2).nat g1 hm1.2,
          (x (homOfLE hm2.1.1) hm2.1.2).nat g2 hm2.2]
      exact hagree m1 m2 hm1.1.1 hm1.1.2 hm2.1.1 hm2.1.2 b _ _
    obtain ⟨y, hy, hy_uniq⟩ := hY (sieveOf U hU_down d) hSd fam hfam_comp
    refine ⟨y, ?_, ?_⟩
    · intro m hmn hmR c f hc
      have hcU : c ∈ U := by
        simp only [U, Mset, Set.mem_iUnion, exists_prop]
        exact ⟨m, ⟨hmn, hmR⟩, hc⟩
      have h1 := hy f hcU
      have hc' := hU_mem hcU
      let m0 := Classical.choose hc'
      let hm0 := Classical.choose_spec hc'
      exact h1.trans (hagree m0 m hm0.1.1 hm0.1.2 hmn hmR c hm0.2 hc)
    · intro y' hy'
      refine hy_uniq y' fun c f hcU => ?_
      have hc' := hU_mem hcU
      let m0 := Classical.choose hc'
      let hm0 := Classical.choose_spec hc'
      exact hy' m0 hm0.1.1 hm0.1.2 f hm0.2
  let s : SectionOver Y.obj (α.toFun n) :=
    { val := fun d hd => Classical.choose (hval d hd).exists,
      nat := fun c d f hd => by
        have hc := (α.toFun n).down f hd
        have hy := Classical.choose_spec (hval d hd).exists
        refine (hval c hc).unique ?_ (Classical.choose_spec (hval c hc).exists)
        intro m hmn hmR _ g hb
        have hcomp : Y.obj.map g.op (Y.obj.map f.op (Classical.choose (hval d hd).exists)) =
            Y.obj.map (g ≫ f).op (Classical.choose (hval d hd).exists) := by
          rw [op_comp, Y.obj.map_comp]; rfl
        rw [hcomp]
        exact hy m hmn hmR (g ≫ f) hb }
  refine ⟨s, ?_, ?_⟩
  · intro m f hf
    apply SectionOver.ext
    intro d hd
    have hmn : m ≤ n := leOfHom f
    have hfeq : f = homOfLE hmn := rfl
    have h1 := Classical.choose_spec (hval d (α.mono hmn hd)).exists m hmn (hfeq ▸ hf) (𝟙 d) hd
    rw [op_id, Y.obj.map_id] at h1
    exact h1
  · intro t ht
    apply SectionOver.ext
    intro d hd
    refine (hval d hd).unique ?_ (Classical.choose_spec (hval d hd).exists)
    intro m hmn hmR c f hc
    have htm := congr_arg (fun z : SectionOver Y.obj (α.toFun m) => z.val c hc)
      (ht (homOfLE hmn) hmR)
    rw [← htm]
    exact t.nat f hd

def dirOfFrameHom : Sheaf K Type ⥤ Sheaf (FrameTopo N) Type where
  obj Y := ⟨(preDir α).obj Y.obj, isSheaf_preDir α Y⟩
  map φ := ⟨(preDir α).map φ.hom⟩
  map_id _ := by apply Sheaf.hom_ext; exact (preDir α).map_id _
  map_comp _ _ := by apply Sheaf.hom_ext; exact (preDir α).map_comp _ _

/-- Equivalence relation defining the filtered colimit stalk `(preInv α F)(d)`. -/
def PreInvRel (F : Nᵒᵖ ⥤ Type) (d : D)
    (p q : Σ n : { n : N // d ∈ (α.toFun n).carrier }, F.obj (op n.1)) : Prop :=
  ∃ (m : N), d ∈ (α.toFun m).carrier ∧
    ∃ (h1 : m ≤ p.1.1) (h2 : m ≤ q.1.1),
      F.map (homOfLE h1).op p.2 = F.map (homOfLE h2).op q.2

def preInvSetoid (F : Nᵒᵖ ⥤ Type) (d : D) :
    Setoid (Σ n : { n : N // d ∈ (α.toFun n).carrier }, F.obj (op n.1)) where
  r := PreInvRel α F d
  iseqv :=
    { refl := fun p => ⟨p.1.1, p.1.2, le_rfl, le_rfl, rfl⟩,
      symm := fun ⟨m, hm, h1, h2, heq⟩ => ⟨m, hm, h2, h1, heq.symm⟩,
      trans := fun {p q r} ⟨m1, hm1, h1p, h1q, heq1⟩ ⟨m2, hm2, h2q, h2r, heq2⟩ => by
        refine ⟨m1 ⊓ m2, by rw [α.map_inf']; exact ⟨hm1, hm2⟩,
          inf_le_left.trans h1p, inf_le_right.trans h2r, ?_⟩
        have hcomp1 : (homOfLE (inf_le_left.trans h1p) : m1 ⊓ m2 ⟶ p.1.1) =
            homOfLE inf_le_left ≫ homOfLE h1p := rfl
        have hcomp2 : (homOfLE (inf_le_left.trans h1q) : m1 ⊓ m2 ⟶ q.1.1) =
            homOfLE inf_le_left ≫ homOfLE h1q := rfl
        have hcomp3 : (homOfLE (inf_le_right.trans h2q) : m1 ⊓ m2 ⟶ q.1.1) =
            homOfLE inf_le_right ≫ homOfLE h2q := rfl
        have hcomp4 : (homOfLE (inf_le_right.trans h2r) : m1 ⊓ m2 ⟶ r.1.1) =
            homOfLE inf_le_right ≫ homOfLE h2r := rfl
        calc F.map (homOfLE (inf_le_left.trans h1p)).op p.2
            = F.map (homOfLE inf_le_left).op (F.map (homOfLE h1p).op p.2) := by
              rw [hcomp1, op_comp, F.map_comp]; rfl
          _ = F.map (homOfLE inf_le_left).op (F.map (homOfLE h1q).op q.2) := by rw [heq1]
          _ = F.map (homOfLE (inf_le_left.trans h1q)).op q.2 := by
              rw [hcomp2, op_comp, F.map_comp]; rfl
          _ = F.map (homOfLE (inf_le_right.trans h2q)).op q.2 := rfl
          _ = F.map (homOfLE inf_le_right).op (F.map (homOfLE h2q).op q.2) := by
              rw [hcomp3, op_comp, F.map_comp]; rfl
          _ = F.map (homOfLE inf_le_right).op (F.map (homOfLE h2r).op r.2) := by rw [heq2]
          _ = F.map (homOfLE (inf_le_right.trans h2r)).op r.2 := by
              rw [hcomp4, op_comp, F.map_comp]; rfl }

abbrev PreInvObj (F : Nᵒᵖ ⥤ Type) (d : D) : Type :=
  Quotient (preInvSetoid α F d)

def preInv : (Nᵒᵖ ⥤ Type) ⥤ (Dᵒᵖ ⥤ Type) where
  obj F :=
    { obj := fun d => PreInvObj α F d.unop,
      map := fun {_ d2} g => TypeCat.ofHom (Quotient.lift
        (fun p => Quotient.mk (preInvSetoid α F d2.unop)
          ⟨⟨p.1.1, (α.toFun p.1.1).down g.unop p.1.2⟩, p.2⟩)
        (fun _ _ ⟨m, hm, h1, h2, heq⟩ => Quotient.sound
          ⟨m, (α.toFun m).down g.unop hm, h1, h2, heq⟩)),
      map_id := fun _ => by
        ext q
        refine Quotient.inductionOn q fun _ => rfl,
      map_comp := fun _ _ => by
        ext q
        refine Quotient.inductionOn q fun _ => rfl }
  map φ :=
    { app := fun d => TypeCat.ofHom (Quotient.lift
        (fun p => Quotient.mk (preInvSetoid α _ d.unop) ⟨p.1, φ.app (op p.1.1) p.2⟩)
        (fun p q ⟨m, hm, h1, h2, heq⟩ => Quotient.sound ⟨m, hm, h1, h2, by
          have hn1 := ConcreteCategory.congr_hom (φ.naturality (homOfLE h1).op) p.2
          have hn2 := ConcreteCategory.congr_hom (φ.naturality (homOfLE h2).op) q.2
          exact hn1.symm.trans ((congr_arg (φ.app (op m)) heq).trans hn2)⟩)),
      naturality := fun _ _ _ => by
        ext q
        refine Quotient.inductionOn q fun _ => rfl }
  map_id _ := by
    ext _ q
    refine Quotient.inductionOn q fun _ => rfl
  map_comp _ _ := by
    ext _ q
    refine Quotient.inductionOn q fun _ => rfl

def preInvAdj : preInv α ⊣ preDir α :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F P =>
        { toFun := fun Φ =>
            { app := fun n => TypeCat.ofHom fun x =>
                ⟨fun d hd => Φ.app (op d) (Quotient.mk _ ⟨⟨n.unop, hd⟩, x⟩),
                 fun _ _ f hd => by
                   have hnat := ConcreteCategory.congr_hom (Φ.naturality f.op)
                     (Quotient.mk _ ⟨⟨n.unop, hd⟩, x⟩)
                   exact hnat.symm⟩,
              naturality := fun n1 n2 g => by
                ext x
                apply SectionOver.ext
                intro d hd
                change Φ.app (op d) _ = Φ.app (op d) _
                congr 1
                refine Quotient.sound ⟨n2.unop, hd, le_rfl, leOfHom g.unop, ?_⟩
                change F.map (𝟙 n2) (F.map g x) = F.map g x
                simp },
          invFun := fun Ψ =>
            { app := fun d => TypeCat.ofHom (Quotient.lift
                (fun p => (Ψ.app (op p.1.1) p.2).val d.unop p.1.2)
                (fun p q ⟨m, hm, h1, h2, heq⟩ => by
                  have hn1 := congr_arg (fun s : SectionOver P (α.toFun m) => s.val d.unop hm)
                    (ConcreteCategory.congr_hom (Ψ.naturality (homOfLE h1).op) p.2)
                  have hn2 := congr_arg (fun s : SectionOver P (α.toFun m) => s.val d.unop hm)
                    (ConcreteCategory.congr_hom (Ψ.naturality (homOfLE h2).op) q.2)
                  calc (Ψ.app (op p.1.1) p.2).val d.unop p.1.2
                      = (Ψ.app (op m) (F.map (homOfLE h1).op p.2)).val d.unop hm := hn1.symm
                    _ = (Ψ.app (op m) (F.map (homOfLE h2).op q.2)).val d.unop hm := by rw [heq]
                    _ = (Ψ.app (op q.1.1) q.2).val d.unop q.1.2 := hn2)),
              naturality := fun _ _ f => by
                ext q
                refine Quotient.inductionOn q fun p =>
                  ((Ψ.app (op p.1.1) p.2).nat f.unop p.1.2).symm },
          left_inv := fun _ => by
            ext _ q
            refine Quotient.inductionOn q fun _ => rfl,
          right_inv := fun _ => by
            ext _ _
            apply SectionOver.ext
            intro _ _
            rfl },
      homEquiv_naturality_left_symm := fun _ _ => by
        ext _ q
        refine Quotient.inductionOn q fun _ => rfl,
      homEquiv_naturality_right := fun _ _ => by
        ext _ _
        apply SectionOver.ext
        intro _ _
        rfl }

lemma preservesTerminal_preInv_eval (d : D) :
    PreservesLimitsOfShape (Discrete PEmpty.{1})
      (preInv α ⋙ (evaluation Dᵒᵖ Type).obj (op d)) := by
  refine ⟨fun {G} => ⟨fun {c} hc => ?_⟩⟩
  have huniq : ∀ n : N, Unique (c.pt.obj (op n)) := fun n => by
    have hlim : IsLimit (((evaluation Nᵒᵖ Type).obj (op n)).mapCone c) :=
      isLimitOfPreserves ((evaluation Nᵒᵖ Type).obj (op n)) hc
    have hbij := (Types.isLimit_iff_bijective_sectionOfCone _).mp ⟨hlim⟩
    haveI : Unique (G ⋙ (evaluation Nᵒᵖ Type).obj (op n)).sections :=
      { default := ⟨fun ⟨x⟩ => x.elim, fun {x} _ _ => x.as.elim⟩,
        uniq := fun _ => Subtype.ext (funext fun ⟨x⟩ => x.elim) }
    exact Equiv.unique (Equiv.ofBijective _ hbij)
  have htop_mem : d ∈ (α.toFun ⊤).carrier := by rw [α.map_top']; trivial
  have hpt_uniq : Unique (PreInvObj α c.pt d) :=
    { default := Quotient.mk _ ⟨⟨⊤, htop_mem⟩, (huniq ⊤).default⟩,
      uniq := fun q => Quotient.inductionOn q fun p => Quotient.sound
        ⟨p.1.1, p.1.2, le_rfl, le_top,
          ((huniq p.1.1).uniq _).trans ((huniq p.1.1).uniq _).symm⟩ }
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  have hsec_uniq : Unique (G ⋙ preInv α ⋙ (evaluation Dᵒᵖ Type).obj (op d)).sections :=
    { default := ⟨fun ⟨x⟩ => x.elim, fun {x} _ _ => x.as.elim⟩,
      uniq := fun _ => Subtype.ext (funext fun ⟨x⟩ => x.elim) }
  exact ⟨fun _ _ _ => (hpt_uniq.uniq _).trans (hpt_uniq.uniq _).symm,
         fun _ => ⟨hpt_uniq.default, (hsec_uniq.uniq _).trans (hsec_uniq.uniq _).symm⟩⟩

lemma preservesPullback_preInv_eval_cospan (d : D) {X Y Z : Nᵒᵖ ⥤ Type} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PreservesLimit (cospan f g) (preInv α ⋙ (evaluation Dᵒᵖ Type).obj (op d)) := by
  refine ⟨fun {c} hc => ?_⟩
  have hcond_c : c.π.app .left ≫ f = c.π.app .right ≫ g :=
    (c.w WalkingCospan.Hom.inl).trans (c.w WalkingCospan.Hom.inr).symm
  let pc : PullbackCone f g := PullbackCone.mk (c.π.app .left) (c.π.app .right) hcond_c
  have hpc : IsLimit pc :=
    IsLimit.ofIsoLimit hc (Cone.ext (Iso.refl _) fun j => by
      rcases j with _ | (_ | _)
      · change c.π.app .one = 𝟙 c.pt ≫ c.π.app .left ≫ f
        rw [Category.id_comp]
        exact (c.w WalkingCospan.Hom.inl).symm
      · change c.π.app .left = 𝟙 c.pt ≫ c.π.app .left
        exact (Category.id_comp _).symm
      · change c.π.app .right = 𝟙 c.pt ≫ c.π.app .right
        exact (Category.id_comp _).symm)
  have hobj : ∀ n : N, Function.Bijective
      (PullbackCone.toPullbackObj (PullbackCone.mk (pc.fst.app (op n)) (pc.snd.app (op n))
        (congr_arg (fun η : pc.pt ⟶ Z => η.app (op n)) pc.condition))) := fun n => by
    have hlim : IsLimit (((evaluation Nᵒᵖ Type).obj (op n)).mapCone pc) :=
      isLimitOfPreserves ((evaluation Nᵒᵖ Type).obj (op n)) hpc
    let evCone : PullbackCone (f.app (op n)) (g.app (op n)) :=
      PullbackCone.mk (pc.fst.app (op n)) (pc.snd.app (op n))
        (congr_arg (fun η : pc.pt ⟶ Z => η.app (op n)) pc.condition)
    let isoDiag : cospan f g ⋙ (evaluation Nᵒᵖ Type).obj (op n) ≅
        cospan (f.app (op n)) (g.app (op n)) :=
      NatIso.ofComponents
        (fun j => by rcases j with _ | (_ | _) <;> exact Iso.refl _)
        (by
          rintro X Y (h : WalkingCospan.Hom X Y)
          cases h with
          | id _ => simp
          | term j => cases j <;> simp)
    have hlim' : IsLimit ((Cone.postcompose isoDiag.hom).obj
        (((evaluation Nᵒᵖ Type).obj (op n)).mapCone pc)) :=
      (IsLimit.postcomposeHomEquiv isoDiag _).symm hlim
    have hev : IsLimit evCone :=
      IsLimit.ofIsoLimit hlim' (Cone.ext (Iso.refl _) fun j => by
        rcases j with _ | (_ | _)
        · change (pc.fst ≫ f).app (op n) ≫ 𝟙 _ = 𝟙 _ ≫ pc.fst.app (op n) ≫ f.app (op n)
          simp
        · change pc.fst.app (op n) ≫ 𝟙 _ = 𝟙 _ ≫ pc.fst.app (op n)
          simp
        · change pc.snd.app (op n) ≫ 𝟙 _ = 𝟙 _ ≫ pc.snd.app (op n)
          simp)
    exact PullbackCone.isLimitEquivBijective evCone hev
  let F := preInv α ⋙ (evaluation Dᵒᵖ Type).obj (op d)
  let mc : PullbackCone (F.map f) (F.map g) :=
    PullbackCone.mk (F.map pc.fst) (F.map pc.snd)
      (by rw [← F.map_comp, ← F.map_comp, pc.condition])
  have hbij : Function.Bijective mc.toPullbackObj := by
    constructor
    · intro q1 q2 hq
      refine Quotient.inductionOn₂ q1 q2 (fun p1 p2 hq => ?_) hq
      have hfst : F.map pc.fst (Quotient.mk _ p1) = F.map pc.fst (Quotient.mk _ p2) :=
        congr_arg (fun z => z.1.1) hq
      have hsnd : F.map pc.snd (Quotient.mk _ p1) = F.map pc.snd (Quotient.mk _ p2) :=
        congr_arg (fun z => z.1.2) hq
      obtain ⟨m1, hm1, h1a, h1b, heq1⟩ := Quotient.exact hfst
      obtain ⟨m2, hm2, h2a, h2b, heq2⟩ := Quotient.exact hsnd
      let m := m1 ⊓ m2
      have hm : d ∈ (α.toFun m).carrier := by rw [α.map_inf']; exact ⟨hm1, hm2⟩
      have ha : m ≤ p1.1.1 := inf_le_left.trans h1a
      have hb : m ≤ p2.1.1 := inf_le_left.trans h1b
      refine Quotient.sound ⟨m, hm, ha, hb, ?_⟩
      apply (hobj m).1
      apply Subtype.ext
      apply Prod.ext
      · have hn1a := ConcreteCategory.congr_hom (pc.fst.naturality (homOfLE ha).op) p1.2
        have hn1b := ConcreteCategory.congr_hom (pc.fst.naturality (homOfLE hb).op) p2.2
        change (pc.pt.map (homOfLE ha).op ≫ pc.fst.app (op m)) p1.2 =
          (pc.pt.map (homOfLE hb).op ≫ pc.fst.app (op m)) p2.2
        rw [hn1a, hn1b]
        have hc1 : (homOfLE ha : m ⟶ p1.1.1) = homOfLE inf_le_left ≫ homOfLE h1a := rfl
        have hc2 : (homOfLE hb : m ⟶ p2.1.1) = homOfLE inf_le_left ≫ homOfLE h1b := rfl
        calc X.map (homOfLE ha).op (pc.fst.app (op p1.1.1) p1.2)
            = X.map (homOfLE inf_le_left).op
                (X.map (homOfLE h1a).op (pc.fst.app (op p1.1.1) p1.2)) := by
              rw [hc1, op_comp, X.map_comp]; rfl
          _ = X.map (homOfLE inf_le_left).op
                (X.map (homOfLE h1b).op (pc.fst.app (op p2.1.1) p2.2)) := by rw [heq1]
          _ = X.map (homOfLE hb).op (pc.fst.app (op p2.1.1) p2.2) := by
              rw [hc2, op_comp, X.map_comp]; rfl
      · have hn2a := ConcreteCategory.congr_hom (pc.snd.naturality (homOfLE ha).op) p1.2
        have hn2b := ConcreteCategory.congr_hom (pc.snd.naturality (homOfLE hb).op) p2.2
        change (pc.pt.map (homOfLE ha).op ≫ pc.snd.app (op m)) p1.2 =
          (pc.pt.map (homOfLE hb).op ≫ pc.snd.app (op m)) p2.2
        rw [hn2a, hn2b]
        have hc1 : (homOfLE ha : m ⟶ p1.1.1) = homOfLE inf_le_right ≫ homOfLE h2a := rfl
        have hc2 : (homOfLE hb : m ⟶ p2.1.1) = homOfLE inf_le_right ≫ homOfLE h2b := rfl
        calc Y.map (homOfLE ha).op (pc.snd.app (op p1.1.1) p1.2)
            = Y.map (homOfLE inf_le_right).op
                (Y.map (homOfLE h2a).op (pc.snd.app (op p1.1.1) p1.2)) := by
              rw [hc1, op_comp, Y.map_comp]; rfl
          _ = Y.map (homOfLE inf_le_right).op
                (Y.map (homOfLE h2b).op (pc.snd.app (op p2.1.1) p2.2)) := by rw [heq2]
          _ = Y.map (homOfLE hb).op (pc.snd.app (op p2.1.1) p2.2) := by
              rw [hc2, op_comp, Y.map_comp]; rfl
    · rintro ⟨⟨qx, qy⟩, hxy⟩
      refine Quotient.inductionOn₂ qx qy (fun px py hxy => ?_) hxy
      obtain ⟨m, hm, hx, hy, heq⟩ := Quotient.exact hxy
      have hcond : f.app (op m) (X.map (homOfLE hx).op px.2) =
          g.app (op m) (Y.map (homOfLE hy).op py.2) := by
        have hnf := ConcreteCategory.congr_hom (f.naturality (homOfLE hx).op) px.2
        have hng := ConcreteCategory.congr_hom (g.naturality (homOfLE hy).op) py.2
        change (X.map (homOfLE hx).op ≫ f.app (op m)) px.2 =
          (Y.map (homOfLE hy).op ≫ g.app (op m)) py.2
        rw [hnf, hng]
        exact heq
      obtain ⟨w, hw⟩ :=
        (hobj m).2 ⟨⟨X.map (homOfLE hx).op px.2, Y.map (homOfLE hy).op py.2⟩, hcond⟩
      refine ⟨Quotient.mk _ ⟨⟨m, hm⟩, w⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · refine Quotient.sound ⟨m, hm, le_rfl, hx, ?_⟩
        have h1 : pc.fst.app (op m) w = X.map (homOfLE hx).op px.2 :=
          congr_arg (fun z => z.1.1) hw
        change X.map (𝟙 (op m)) (pc.fst.app (op m) w) = X.map (homOfLE hx).op px.2
        rw [X.map_id]
        exact h1
      · refine Quotient.sound ⟨m, hm, le_rfl, hy, ?_⟩
        have h2 : pc.snd.app (op m) w = Y.map (homOfLE hy).op py.2 :=
          congr_arg (fun z => z.1.2) hw
        change Y.map (𝟙 (op m)) (pc.snd.app (op m) w) = Y.map (homOfLE hy).op py.2
        rw [Y.map_id]
        exact h2
  have hmc : IsLimit mc := (PullbackCone.isLimitEquivBijective mc).symm hbij
  let isoDiagF : cospan (F.map f) (F.map g) ≅ cospan f g ⋙ F :=
    NatIso.ofComponents
      (fun j => by rcases j with _ | (_ | _) <;> exact Iso.refl _)
      (by
        rintro X Y (h : WalkingCospan.Hom X Y)
        cases h with
        | id _ => simp
        | term j => cases j <;> simp)
  have hmc' : IsLimit ((Cone.postcompose isoDiagF.hom).obj mc) :=
    (IsLimit.postcomposeHomEquiv isoDiagF mc).symm hmc
  refine ⟨IsLimit.ofIsoLimit hmc' (Cone.ext (Iso.refl _) fun j => by
    rcases j with _ | (_ | _)
    · change (F.map pc.fst ≫ F.map f) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (c.π.app .one)
      rw [Category.comp_id, Category.id_comp, ← F.map_comp]
      exact congr_arg F.map (c.w WalkingCospan.Hom.inl)
    · change F.map pc.fst ≫ 𝟙 _ = 𝟙 _ ≫ F.map (c.π.app .left)
      rw [Category.comp_id, Category.id_comp]; rfl
    · change F.map pc.snd ≫ 𝟙 _ = 𝟙 _ ≫ F.map (c.π.app .right)
      rw [Category.comp_id, Category.id_comp]; rfl)⟩

lemma preservesPullbacks_preInv_eval (d : D) :
    PreservesLimitsOfShape WalkingCospan (preInv α ⋙ (evaluation Dᵒᵖ Type).obj (op d)) :=
  ⟨fun {G} =>
    have := preservesPullback_preInv_eval_cospan α d (G.map WalkingCospan.Hom.inl)
      (G.map WalkingCospan.Hom.inr)
    preservesLimit_of_iso_diagram (preInv α ⋙ (evaluation Dᵒᵖ Type).obj (op d))
      (diagramIsoCospan G).symm⟩

lemma preservesFiniteLimits_preInv : PreservesFiniteLimits (preInv α) := by
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (preInv α) :=
    preservesLimitsOfShape_of_evaluation (preInv α) _ fun d =>
      preservesTerminal_preInv_eval α d.unop
  have : PreservesLimitsOfShape WalkingCospan (preInv α) :=
    preservesLimitsOfShape_of_evaluation (preInv α) _ fun d =>
      preservesPullbacks_preInv_eval α d.unop
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks (preInv α)

noncomputable def geomOfFrameHom : GeomMor (Sheaf K Type) (Sheaf (FrameTopo N) Type) where
  inv := sheafToPresheaf (FrameTopo N) Type ⋙ preInv α ⋙ presheafToSheaf K Type
  dir := dirOfFrameHom α
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := fun F Y =>
        ((sheafificationAdjunction K Type).homEquiv ((preInv α).obj F.obj) Y).trans
          (((preInvAdj α).homEquiv F.obj Y.obj).trans
            ((fullyFaithfulSheafToPresheaf (FrameTopo N) Type).homEquiv (X := F)
              (Y := (dirOfFrameHom α).obj Y)).symm),
      homEquiv_naturality_left_symm := fun {F1 F2 Y} φ ψ => by
        change ((sheafificationAdjunction K Type).homEquiv ((preInv α).obj F1.obj) Y).symm
            (((preInvAdj α).homEquiv F1.obj Y.obj).symm (φ.hom ≫ ψ.hom)) =
          (presheafToSheaf K Type).map ((preInv α).map φ.hom) ≫
            ((sheafificationAdjunction K Type).homEquiv ((preInv α).obj F2.obj) Y).symm
              (((preInvAdj α).homEquiv F2.obj Y.obj).symm ψ.hom)
        rw [(preInvAdj α).homEquiv_naturality_left_symm φ.hom ψ.hom]
        exact (sheafificationAdjunction K Type).homEquiv_naturality_left_symm
          ((preInv α).map φ.hom) (((preInvAdj α).homEquiv F2.obj Y.obj).symm ψ.hom),
      homEquiv_naturality_right := fun {F Y1 Y2} Φ ψ => by
        apply Sheaf.hom_ext
        change ((preInvAdj α).homEquiv F.obj Y2.obj)
            (((sheafificationAdjunction K Type).homEquiv ((preInv α).obj F.obj) Y2) (Φ ≫ ψ)) =
          ((preInvAdj α).homEquiv F.obj Y1.obj)
            (((sheafificationAdjunction K Type).homEquiv ((preInv α).obj F.obj) Y1) Φ) ≫
            (preDir α).map ψ.hom
        have h1 : ((sheafificationAdjunction K Type).homEquiv ((preInv α).obj F.obj) Y2) (Φ ≫ ψ) =
            ((sheafificationAdjunction K Type).homEquiv ((preInv α).obj F.obj) Y1) Φ ≫ ψ.hom :=
          (sheafificationAdjunction K Type).homEquiv_naturality_right Φ ψ
        rw [h1]
        exact (preInvAdj α).homEquiv_naturality_right _ ψ.hom }
  preservesFiniteLimits :=
    have : PreservesFiniteLimits (preInv α) := preservesFiniteLimits_preInv α
    Limits.comp_preservesFiniteLimits _ _

noncomputable def preInv_repSheaf_iso (n : N) :
    (preInv α).obj (repSheaf n).obj ≅ (subtermSheaf K (α.toFun n)).obj where
  hom :=
    { app := fun _ => TypeCat.ofHom (Quotient.lift
        (fun p => ⟨α.mono p.2.down p.1.2⟩)
        (fun _ _ _ => rfl)),
      naturality := fun _ _ _ => by ext q; refine Quotient.inductionOn q fun _ => rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun h => Quotient.mk _ ⟨⟨n, h.down⟩, ⟨le_rfl⟩⟩,
      naturality := fun _ _ _ => by ext _; rfl }
  hom_inv_id := by
    ext _ q
    refine Quotient.inductionOn q fun p => Quotient.sound
      ⟨p.1.1, p.1.2, p.2.down, le_rfl, rfl⟩
  inv_hom_id := by
    ext _ _; rfl

noncomputable def geomOfFrameHom_inv_repSheaf_iso (n : N) :
    (geomOfFrameHom α).inv.obj (repSheaf n) ≅ subtermSheaf K (α.toFun n) :=
  ((presheafToSheaf K Type).mapIso (preInv_repSheaf_iso α n)) ≪≫
    asIso ((sheafificationAdjunction K Type).counit.app (subtermSheaf K (α.toFun n)))

end GeomOfFrameHom

/-! ### Section 5: Induced frame homomorphisms, essentiality, and spatiality -/

def inducedFrameHom {C D : Type} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeomMor (Sheaf J Type) (Sheaf K Type)) :
    MyFrameHom (ClosedDownset K) (ClosedDownset J) where
  toFun S := closedDownsetOfSubterm (f.inv.obj (subtermSheaf K S))
    (isSubtermSheaf_inv_obj f (subtermSheaf K S) (isSubtermSheaf_subtermSheaf K S))
  map_top' := by
    have : PreservesFiniteLimits f.inv := f.preservesFiniteLimits
    apply ClosedDownset.ext
    ext c
    change Nonempty ((f.inv.obj (subtermSheaf K ⊤)).obj.obj (op c)) ↔ c ∈ (Set.univ : Set C)
    simp only [Set.mem_univ, iff_true]
    let topS : Sheaf K Type := subtermSheaf K ⊤
    have hterm : IsTerminal topS :=
      IsTerminal.ofUniqueHom
        (fun Z => (⟨{ app := fun _ => TypeCat.ofHom fun _ => ⟨trivial⟩,
                      naturality := fun _ _ _ => by ext _; rfl }⟩ : Z ⟶ topS))
        (fun _ _ => by apply Sheaf.hom_ext; ext _ _; rfl)
    have hterm' : IsLimit (f.inv.mapCone (asEmptyCone topS)) := isLimitOfPreserves f.inv hterm
    let W := subtermSheaf J ⊤
    let cW : Cone (Functor.empty (Sheaf K Type) ⋙ f.inv) :=
      { pt := W,
        π := { app := fun ⟨x⟩ => x.elim, naturality := fun ⟨x⟩ _ _ => x.elim } }
    let φ : W ⟶ f.inv.obj topS := hterm'.lift cW
    exact ⟨φ.hom.app (op c) ⟨trivial⟩⟩
  map_inf' S T := by
    have : PreservesFiniteLimits f.inv := f.preservesFiniteLimits
    let fS := closedDownsetOfSubterm (f.inv.obj (subtermSheaf K S))
      (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K S))
    let fT := closedDownsetOfSubterm (f.inv.obj (subtermSheaf K T))
      (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K T))
    have hmono : ∀ {A B : ClosedDownset K}, A ≤ B →
        closedDownsetOfSubterm (f.inv.obj (subtermSheaf K A))
          (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K A)) ≤
        closedDownsetOfSubterm (f.inv.obj (subtermSheaf K B))
          (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K B)) := by
      intro A B hAB
      obtain ⟨m⟩ := subtermSheaf_hom_nonempty_iff.mpr hAB
      intro c ⟨x⟩
      exact ⟨(f.inv.map m).hom.app (op c) x⟩
    refine le_antisymm (le_inf (hmono inf_le_left) (hmono inf_le_right)) ?_
    let pL : subtermSheaf K (S ⊓ T) ⟶ subtermSheaf K S :=
      ⟨{ app := fun _ => TypeCat.ofHom fun h => ⟨h.down.1⟩,
         naturality := fun _ _ _ => by ext _; rfl }⟩
    let pR : subtermSheaf K (S ⊓ T) ⟶ subtermSheaf K T :=
      ⟨{ app := fun _ => TypeCat.ofHom fun h => ⟨h.down.2⟩,
         naturality := fun _ _ _ => by ext _; rfl }⟩
    let fan := BinaryFan.mk pL pR
    have hfan : IsLimit fan := BinaryFan.isLimitMk
      (fun t =>
        let m : t.pt ⟶ subtermSheaf K (S ⊓ T) :=
          ⟨{ app := fun d => TypeCat.ofHom fun x =>
               PLift.up ⟨(t.fst.hom.app d x).down, (t.snd.hom.app d x).down⟩,
             naturality := fun _ _ _ => by ext _; rfl }⟩
        m)
      (fun _ => by apply Sheaf.hom_ext; ext _ _; rfl)
      (fun _ => by apply Sheaf.hom_ext; ext _ _; rfl)
      (fun _ _ _ _ => by apply Sheaf.hom_ext; ext _ _; rfl)
    have hlim' : IsLimit (f.inv.mapCone fan) := isLimitOfPreserves f.inv hfan
    let eS := (subtermSheafIso (f.inv.obj (subtermSheaf K S))
      (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K S))).inv
    let eT := (subtermSheafIso (f.inv.obj (subtermSheaf K T))
      (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K T))).inv
    let qL : subtermSheaf J (fS ⊓ fT) ⟶ f.inv.obj (subtermSheaf K S) :=
      (⟨{ app := fun _ => TypeCat.ofHom fun h => ⟨h.down.1⟩,
          naturality := fun _ _ _ => by ext _; rfl }⟩ :
        subtermSheaf J (fS ⊓ fT) ⟶ subtermSheaf J fS) ≫ eS
    let qR : subtermSheaf J (fS ⊓ fT) ⟶ f.inv.obj (subtermSheaf K T) :=
      (⟨{ app := fun _ => TypeCat.ofHom fun h => ⟨h.down.2⟩,
          naturality := fun _ _ _ => by ext _; rfl }⟩ :
        subtermSheaf J (fS ⊓ fT) ⟶ subtermSheaf J fT) ≫ eT
    let cJ : Cone (pair (subtermSheaf K S) (subtermSheaf K T) ⋙ f.inv) :=
      { pt := subtermSheaf J (fS ⊓ fT),
        π :=
          { app := fun j => match j with
              | ⟨WalkingPair.left⟩ => qL
              | ⟨WalkingPair.right⟩ => qR,
            naturality := fun j1 j2 g => by
              cases j1 with | mk j1 =>
              cases j2 with | mk j2 =>
              have heq : j1 = j2 := Discrete.eq_of_hom g
              subst heq
              have hg : g = 𝟙 (Discrete.mk j1) := Subsingleton.elim _ _
              rw [hg]
              cases j1 <;> simp } }
    let lift : subtermSheaf J (fS ⊓ fT) ⟶ f.inv.obj (subtermSheaf K (S ⊓ T)) :=
      hlim'.lift cJ
    intro c hc
    exact ⟨lift.hom.app (op c) ⟨hc⟩⟩
  map_sSup' 𝒜 := by
    let F := fun S => closedDownsetOfSubterm (f.inv.obj (subtermSheaf K S))
      (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K S))
    have hle_iff : ∀ (A : ClosedDownset K) (B : ClosedDownset J),
        F A ≤ B ↔ A ≤ closedDownsetOfSubterm (f.dir.obj (subtermSheaf J B))
          (isSubtermSheaf_dir_obj f _ (isSubtermSheaf_subtermSheaf J B)) := by
      intro A B
      have eA := subtermSheafIso (f.inv.obj (subtermSheaf K A))
        (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K A))
      have eB := subtermSheafIso (f.dir.obj (subtermSheaf J B))
        (isSubtermSheaf_dir_obj f _ (isSubtermSheaf_subtermSheaf J B))
      rw [← subtermSheaf_hom_nonempty_iff, ← subtermSheaf_hom_nonempty_iff]
      constructor
      · rintro ⟨φ⟩
        exact ⟨(f.adj.homEquiv (subtermSheaf K A) (subtermSheaf J B)) (eA.hom ≫ φ) ≫ eB.hom⟩
      · rintro ⟨ψ⟩
        exact ⟨eA.inv ≫ (f.adj.homEquiv (subtermSheaf K A) (subtermSheaf J B)).symm (ψ ≫ eB.inv)⟩
    apply le_antisymm
    · rw [hle_iff]
      refine sSup_le fun A hA => ?_
      rw [← hle_iff]
      exact le_sSup (Set.mem_image_of_mem _ hA)
    · refine sSup_le ?_
      rintro _ ⟨A, hA, rfl⟩
      rw [hle_iff]
      have h1 : F (sSup 𝒜) ≤ F (sSup 𝒜) := le_rfl
      rw [hle_iff] at h1
      exact (le_sSup hA).trans h1

lemma inducedFrameHom_surjective_of_embedding {C D : Type} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeomMor (Sheaf J Type) (Sheaf K Type)) (hf : IsEmbedding f) :
    Function.Surjective (inducedFrameHom f).toFun := by
  have : f.dir.Full := hf.1
  have : f.dir.Faithful := hf.2
  intro B
  let S := closedDownsetOfSubterm (f.dir.obj (subtermSheaf J B))
    (isSubtermSheaf_dir_obj f _ (isSubtermSheaf_subtermSheaf J B))
  refine ⟨S, ?_⟩
  have e1 : subtermSheaf J ((inducedFrameHom f).toFun S) ≅ f.inv.obj (subtermSheaf K S) :=
    (subtermSheafIso (f.inv.obj (subtermSheaf K S))
      (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K S))).symm
  have e2 : f.inv.obj (subtermSheaf K S) ≅ f.inv.obj (f.dir.obj (subtermSheaf J B)) :=
    f.inv.mapIso (subtermSheafIso (f.dir.obj (subtermSheaf J B))
      (isSubtermSheaf_dir_obj f _ (isSubtermSheaf_subtermSheaf J B))).symm
  have e3 : f.inv.obj (f.dir.obj (subtermSheaf J B)) ≅ subtermSheaf J B :=
    asIso (f.adj.counit.app (subtermSheaf J B))
  exact subtermSheaf_eq_of_iso (e1 ≪≫ e2 ≪≫ e3)

lemma inducedFrameHom_comp {C1 C2 C3 : Type} [SmallCategory C1] [SmallCategory C2]
    [SmallCategory C3] {J1 : GrothendieckTopology C1} {J2 : GrothendieckTopology C2}
    {J3 : GrothendieckTopology C3}
    (g : GeomMor (Sheaf J2 Type) (Sheaf J3 Type))
    (f : GeomMor (Sheaf J1 Type) (Sheaf J2 Type)) (S : ClosedDownset J3) :
    (inducedFrameHom (g.comp f)).toFun S =
      (inducedFrameHom f).toFun ((inducedFrameHom g).toFun S) := by
  have e1 : subtermSheaf J1 ((inducedFrameHom (g.comp f)).toFun S) ≅
      f.inv.obj (g.inv.obj (subtermSheaf J3 S)) :=
    (subtermSheafIso (f.inv.obj (g.inv.obj (subtermSheaf J3 S)))
      (isSubtermSheaf_inv_obj (g.comp f) _ (isSubtermSheaf_subtermSheaf J3 S))).symm
  have e2 : f.inv.obj (g.inv.obj (subtermSheaf J3 S)) ≅
      f.inv.obj (subtermSheaf J2 ((inducedFrameHom g).toFun S)) :=
    f.inv.mapIso (subtermSheafIso (g.inv.obj (subtermSheaf J3 S))
      (isSubtermSheaf_inv_obj g _ (isSubtermSheaf_subtermSheaf J3 S)))
  have e3 : f.inv.obj (subtermSheaf J2 ((inducedFrameHom g).toFun S)) ≅
      subtermSheaf J1 ((inducedFrameHom f).toFun ((inducedFrameHom g).toFun S)) :=
    subtermSheafIso _ (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf J2 _))
  exact subtermSheaf_eq_of_iso (e1 ≪≫ e2 ≪≫ e3)

lemma inducedFrameHom_congr_iso {C D : Type} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {f1 f2 : GeomMor (Sheaf J Type) (Sheaf K Type)} (e : f1.inv ≅ f2.inv)
    (S : ClosedDownset K) :
    (inducedFrameHom f1).toFun S = (inducedFrameHom f2).toFun S := by
  have e1 := (subtermSheafIso (f1.inv.obj (subtermSheaf K S))
    (isSubtermSheaf_inv_obj f1 _ (isSubtermSheaf_subtermSheaf K S))).symm
  have e2 := e.app (subtermSheaf K S)
  have e3 := subtermSheafIso (f2.inv.obj (subtermSheaf K S))
    (isSubtermSheaf_inv_obj f2 _ (isSubtermSheaf_subtermSheaf K S))
  exact subtermSheaf_eq_of_iso (e1 ≪≫ e2 ≪≫ e3)

/-- Frame equivalence `ClosedDownset (FrameTopo B) ≃ B`. -/
def frameTopoClosedEquiv {B : Type} [Order.Frame B] :
    MyFrameHom (ClosedDownset (FrameTopo B)) B where
  toFun S := sSup S.carrier
  map_top' := by change sSup (Set.univ : Set B) = ⊤; exact sSup_univ
  map_inf' S T := by
    have hS := closedDownset_frameTopo_eq_repDownset S
    have hT := closedDownset_frameTopo_eq_repDownset T
    have hST : (S ⊓ T).carrier = { m : B | m ≤ sSup S.carrier ⊓ sSup T.carrier } := by
      ext m
      change m ∈ S.carrier ∧ m ∈ T.carrier ↔ m ≤ sSup S.carrier ⊓ sSup T.carrier
      have hmS : m ∈ S.carrier ↔ m ≤ sSup S.carrier := by (conv_lhs => rw [hS]); rfl
      have hmT : m ∈ T.carrier ↔ m ≤ sSup T.carrier := by (conv_lhs => rw [hT]); rfl
      rw [hmS, hmT]
      exact le_inf_iff.symm
    change sSup (S ⊓ T).carrier = sSup S.carrier ⊓ sSup T.carrier
    rw [hST]
    exact le_antisymm (sSup_le fun _ h => h) (le_sSup le_rfl)
  map_sSup' 𝒜 := by
    apply le_antisymm
    · refine sSup_le fun m hm => ?_
      have hsub : (sSup 𝒜 : ClosedDownset (FrameTopo B)) ≤
          repDownset (sSup ((fun S : ClosedDownset (FrameTopo B) => sSup S.carrier) '' 𝒜)) := by
        refine sSup_le ?_
        intro S hS _ hx
        exact (le_sSup hx).trans (le_sSup (Set.mem_image_of_mem _ hS))
      exact hsub hm
    · refine sSup_le ?_
      rintro _ ⟨S, hS, rfl⟩
      exact sSup_le_sSup (le_sSup hS : S.carrier ⊆ (sSup 𝒜).carrier)

/-- For `f : Sh(B) → Sh(K)` and `α : N → ClosedDownset K`, if `h ∘ α : N → B` is surjective,
then `(geomOfFrameHom α).comp f` is an embedding. -/
lemma isEmbedding_geomOfFrameHom_comp {B D N : Type} [Order.Frame B] [SmallCategory D]
    [Order.Frame N] {K : GrothendieckTopology D}
    (f : GeomMor (Sheaf (FrameTopo B) Type) (Sheaf K Type))
    (α : MyFrameHom N (ClosedDownset K))
    (hsurj : Function.Surjective
      (fun n : N => sSup ((inducedFrameHom f).toFun (α.toFun n)).carrier)) :
    IsEmbedding ((geomOfFrameHom α).comp f) := by
  let h : N → B := fun n => sSup ((inducedFrameHom f).toFun (α.toFun n)).carrier
  have h_inf : ∀ n1 n2 : N, h (n1 ⊓ n2) = h n1 ⊓ h n2 := by
    intro n1 n2
    change frameTopoClosedEquiv.toFun ((inducedFrameHom f).toFun (α.toFun (n1 ⊓ n2))) =
      frameTopoClosedEquiv.toFun ((inducedFrameHom f).toFun (α.toFun n1)) ⊓
        frameTopoClosedEquiv.toFun ((inducedFrameHom f).toFun (α.toFun n2))
    rw [α.map_inf', (inducedFrameHom f).map_inf', frameTopoClosedEquiv.map_inf']
  have h_mono : ∀ {n1 n2 : N}, n1 ≤ n2 → h n1 ≤ h n2 := by
    intro n1 n2 hle
    have := h_inf n1 n2
    rw [inf_eq_left.mpr hle] at this
    rw [this]; exact inf_le_right
  let isoObj (n : N) : f.inv.obj (subtermSheaf K (α.toFun n)) ≅ repSheaf (h n) :=
    subtermSheafIso _ (isSubtermSheaf_inv_obj f _ (isSubtermSheaf_subtermSheaf K (α.toFun n))) ≪≫
      eqToIso (congr_arg (subtermSheaf (FrameTopo B))
        (closedDownset_frameTopo_eq_repDownset _))
  let sectionToHom (X : Sheaf (FrameTopo B) Type) (n : N)
      (s : SectionOver (f.dir.obj X).obj (α.toFun n)) :
      subtermSheaf K (α.toFun n) ⟶ f.dir.obj X :=
    ⟨{ app := fun d => TypeCat.ofHom fun hd => s.val d.unop hd.down,
       naturality := fun _ _ g => by ext hd; exact (s.nat g.unop hd.down).symm }⟩
  let sectionEquiv (X : Sheaf (FrameTopo B) Type) (n : N) :
      ((dirOfFrameHom α).obj (f.dir.obj X)).obj.obj (op n) ≃ X.obj.obj (op (h n)) :=
    { toFun := fun s =>
        repSheafHomEquiv (h n) X ((isoObj n).inv ≫ (f.adj.homEquiv _ X).symm (sectionToHom X n s)),
      invFun := fun x =>
        let φ : subtermSheaf K (α.toFun n) ⟶ f.dir.obj X :=
          (f.adj.homEquiv _ X) ((isoObj n).hom ≫ (repSheafHomEquiv (h n) X).symm x)
        ⟨fun d hd => φ.hom.app (op d) ⟨hd⟩,
         fun _ _ g hd => by
           have hnat := ConcreteCategory.congr_hom (φ.hom.naturality g.op) ⟨hd⟩
           exact hnat.symm⟩,
      left_inv := fun s => by
        apply SectionOver.ext
        intro d hd
        simp only [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
        rfl,
      right_inv := fun x => by
        have hEq : sectionToHom X n
            ⟨fun d hd => (((f.adj.homEquiv (subtermSheaf K (α.toFun n)) X)
                ((isoObj n).hom ≫ (repSheafHomEquiv (h n) X).symm x)).hom.app (op d)) ⟨hd⟩,
             fun _ _ g hd => (ConcreteCategory.congr_hom
                (((f.adj.homEquiv (subtermSheaf K (α.toFun n)) X)
                  ((isoObj n).hom ≫ (repSheafHomEquiv (h n) X).symm x)).hom.naturality g.op)
                ⟨hd⟩).symm⟩ =
              (f.adj.homEquiv (subtermSheaf K (α.toFun n)) X)
                ((isoObj n).hom ≫ (repSheafHomEquiv (h n) X).symm x) := by
          apply Sheaf.hom_ext; ext _ _; rfl
        dsimp only
        rw [hEq, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply] }
  have hsec_map_X : ∀ {X Y : Sheaf (FrameTopo B) Type} (ψ : X ⟶ Y) (n : N) (s),
      sectionEquiv Y n (((dirOfFrameHom α).map (f.dir.map ψ)).hom.app (op n) s) =
        ψ.hom.app (op (h n)) (sectionEquiv X n s) := by
    intro X Y ψ n s
    have hcomp : sectionToHom Y n (((dirOfFrameHom α).map (f.dir.map ψ)).hom.app (op n) s) =
        sectionToHom X n s ≫ f.dir.map ψ := by
      apply Sheaf.hom_ext; ext _ _; rfl
    change repSheafHomEquiv (h n) Y ((isoObj n).inv ≫
        (f.adj.homEquiv _ Y).symm (sectionToHom Y n
          (((dirOfFrameHom α).map (f.dir.map ψ)).hom.app (op n) s))) =
      ψ.hom.app (op (h n)) (repSheafHomEquiv (h n) X ((isoObj n).inv ≫
        (f.adj.homEquiv _ X).symm (sectionToHom X n s)))
    rw [hcomp, f.adj.homEquiv_naturality_right_symm, ← Category.assoc]
    rfl
  have hsec_nat_n : ∀ (X : Sheaf (FrameTopo B) Type) {n1 n2 : N} (hle : n1 ≤ n2) (s),
      sectionEquiv X n1 (((dirOfFrameHom α).obj (f.dir.obj X)).obj.map (homOfLE hle).op s) =
        X.obj.map (homOfLE (h_mono hle)).op (sectionEquiv X n2 s) := by
    intro X n1 n2 hle s
    let incK : subtermSheaf K (α.toFun n1) ⟶ subtermSheaf K (α.toFun n2) :=
      ⟨{ app := fun _ => TypeCat.ofHom fun hd => ⟨α.mono hle hd.down⟩,
         naturality := fun _ _ _ => by ext _; rfl }⟩
    have hsq : (isoObj n1).inv ≫ f.inv.map incK = repSheafInc (h_mono hle) ≫ (isoObj n2).inv := by
      apply Sheaf.hom_ext
      ext d _
      exact (isSubtermSheaf_inv_obj f _
        (isSubtermSheaf_subtermSheaf K (α.toFun n2)) d.unop).elim _ _
    have hcomp : sectionToHom X n1
        (((dirOfFrameHom α).obj (f.dir.obj X)).obj.map (homOfLE hle).op s) =
        incK ≫ sectionToHom X n2 s := by
      apply Sheaf.hom_ext; ext _ _; rfl
    change repSheafHomEquiv (h n1) X ((isoObj n1).inv ≫
        (f.adj.homEquiv _ X).symm (sectionToHom X n1
          (((dirOfFrameHom α).obj (f.dir.obj X)).obj.map (homOfLE hle).op s))) =
      X.obj.map (homOfLE (h_mono hle)).op (repSheafHomEquiv (h n2) X ((isoObj n2).inv ≫
        (f.adj.homEquiv _ X).symm (sectionToHom X n2 s)))
    rw [hcomp, f.adj.homEquiv_naturality_left_symm, ← Category.assoc, hsq, Category.assoc]
    exact (repSheafHomEquiv_natural (h_mono hle) _ (𝟙 X)).1
  have hfaith : (((geomOfFrameHom α).comp f).dir).Faithful :=
    ⟨fun {X Y} ψ1 ψ2 hψ => by
      apply Sheaf.hom_ext
      ext b x
      cases b with | op b =>
      obtain ⟨n, hn⟩ := hsurj b
      subst hn
      let s := (sectionEquiv X n).symm x
      have h1 := hsec_map_X ψ1 n s
      have h2 := hsec_map_X ψ2 n s
      have h3 : ((dirOfFrameHom α).map (f.dir.map ψ1)).hom.app (op n) s =
          ((dirOfFrameHom α).map (f.dir.map ψ2)).hom.app (op n) s := by
        change (((geomOfFrameHom α).comp f).dir.map ψ1).hom.app (op n) s =
          (((geomOfFrameHom α).comp f).dir.map ψ2).hom.app (op n) s
        rw [hψ]
      rw [h3] at h1
      have := h1.symm.trans h2
      simpa [s] using this⟩
  have hfull : (((geomOfFrameHom α).comp f).dir).Full :=
    ⟨fun {X Y} Φ => by
      let θ (n : N) (x : X.obj.obj (op (h n))) : Y.obj.obj (op (h n)) :=
        sectionEquiv Y n (Φ.hom.app (op n) ((sectionEquiv X n).symm x))
      have hθ_nat : ∀ (n1 n2 : N) (hle : h n1 ≤ h n2) (x : X.obj.obj (op (h n2))),
          Y.obj.map (homOfLE hle).op (θ n2 x) = θ n1 (X.obj.map (homOfLE hle).op x) := by
        intro n1 n2 hle x
        have h12 : h (n1 ⊓ n2) = h n1 := by rw [h_inf, inf_eq_left.mpr hle]
        have hstep : ∀ {m k : N} (hmk : m ≤ k) (y : X.obj.obj (op (h k))),
            Y.obj.map (homOfLE (h_mono hmk)).op (θ k y) =
              θ m (X.obj.map (homOfLE (h_mono hmk)).op y) := by
          intro m k hmk y
          dsimp only [θ]
          let s0 : (((geomOfFrameHom α).comp f).dir.obj X).obj.obj (op k) :=
            (sectionEquiv X k).symm y
          rw [← hsec_nat_n Y hmk (Φ.hom.app (op k) s0)]
          have hnatΦ := ConcreteCategory.congr_hom (Φ.hom.naturality (homOfLE hmk).op) s0
          change sectionEquiv Y m ((Φ.hom.app (op k) ≫
            (((geomOfFrameHom α).comp f).dir.obj Y).obj.map (homOfLE hmk).op) s0) = _
          rw [← hnatΦ]
          change sectionEquiv Y m (Φ.hom.app (op m)
            ((((dirOfFrameHom α).obj (f.dir.obj X)).obj.map (homOfLE hmk).op) s0)) = _
          congr 2
          apply (sectionEquiv X m).injective
          rw [hsec_nat_n X hmk s0, Equiv.apply_symm_apply]
          exact ((sectionEquiv X m).apply_symm_apply _).symm
        have hstep1 := hstep (inf_le_left : n1 ⊓ n2 ≤ n1) (X.obj.map (homOfLE hle).op x)
        have hstep2 := hstep (inf_le_right : n1 ⊓ n2 ≤ n2) x
        have hXeq : X.obj.map (homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1))).op
              (X.obj.map (homOfLE hle).op x) =
            X.obj.map (homOfLE (h_mono (inf_le_right : n1 ⊓ n2 ≤ n2))).op x := by
          have : (homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1)) : h (n1 ⊓ n2) ⟶ h n1) ≫
              homOfLE hle = homOfLE (h_mono (inf_le_right : n1 ⊓ n2 ≤ n2)) := rfl
          rw [← this, op_comp, X.obj.map_comp]; rfl
        have hYeq : Y.obj.map (homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1))).op
              (Y.obj.map (homOfLE hle).op (θ n2 x)) =
            Y.obj.map (homOfLE (h_mono (inf_le_right : n1 ⊓ n2 ≤ n2))).op (θ n2 x) := by
          have : (homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1)) : h (n1 ⊓ n2) ⟶ h n1) ≫
              homOfLE hle = homOfLE (h_mono (inf_le_right : n1 ⊓ n2 ≤ n2)) := rfl
          rw [← this, op_comp, Y.obj.map_comp]; rfl
        have hcomb : Y.obj.map (homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1))).op
              (Y.obj.map (homOfLE hle).op (θ n2 x)) =
            Y.obj.map (homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1))).op
              (θ n1 (X.obj.map (homOfLE hle).op x)) := by
          rw [hYeq, hstep2, ← hXeq, ← hstep1]
        have hiso : ∀ (z1 z2 : Y.obj.obj (op (h n1))),
            Y.obj.map (homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1))).op z1 =
            Y.obj.map (homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1))).op z2 → z1 = z2 := by
          intro z1 z2 hz
          have := congr_arg (Y.obj.map (homOfLE (le_of_eq h12.symm)).op) hz
          have hcomp : (homOfLE (le_of_eq h12.symm) : h n1 ⟶ h (n1 ⊓ n2)) ≫
              homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1)) = 𝟙 (h n1) := rfl
          have hact : ∀ z, Y.obj.map (homOfLE (le_of_eq h12.symm)).op
              (Y.obj.map (homOfLE (h_mono (inf_le_left : n1 ⊓ n2 ≤ n1))).op z) = z := fun z => by
            change (Y.obj.map (homOfLE (h_mono inf_le_left)).op ≫
              Y.obj.map (homOfLE (le_of_eq h12.symm)).op) z = z
            rw [← Y.obj.map_comp, ← op_comp, hcomp, op_id, Y.obj.map_id]; rfl
          rw [hact z1, hact z2] at this
          exact this
        exact hiso _ _ hcomb
      let pick (b : B) : N := Classical.choose (hsurj b)
      have hpick (b : B) : h (pick b) = b := Classical.choose_spec (hsurj b)
      let ψ : X ⟶ Y :=
        ⟨{ app := fun b => TypeCat.ofHom fun x =>
             Y.obj.map (eqToHom (congr_arg op (hpick b.unop)))
               (θ (pick b.unop) (X.obj.map (eqToHom (congr_arg op (hpick b.unop).symm)) x)),
           naturality := fun b1 b2 g => by
             cases b1 with | op b1 =>
             cases b2 with | op b2 =>
             ext x
             have hle : h (pick b2) ≤ h (pick b1) := by
               rw [hpick, hpick]; exact leOfHom g.unop
             have hnat := hθ_nat (pick b2) (pick b1) hle
               (X.obj.map (eqToHom (congr_arg op (hpick b1).symm)) x)
             have hX : X.obj.map (homOfLE hle).op
                   (X.obj.map (eqToHom (congr_arg op (hpick b1).symm)) x) =
                 X.obj.map (eqToHom (congr_arg op (hpick b2).symm)) (X.obj.map g x) := by
               change (X.obj.map _ ≫ X.obj.map _) x = (X.obj.map _ ≫ X.obj.map _) x
               rw [← X.obj.map_comp, ← X.obj.map_comp]
               have heqm : eqToHom (congr_arg op (hpick b1).symm) ≫ (homOfLE hle).op =
                   g ≫ eqToHom (congr_arg op (hpick b2).symm) := by
                 apply Subsingleton.elim
               rw [heqm]
             have hY : ∀ y, Y.obj.map g (Y.obj.map (eqToHom (congr_arg op (hpick b1))) y) =
                 Y.obj.map (eqToHom (congr_arg op (hpick b2)))
                   (Y.obj.map (homOfLE hle).op y) := fun y => by
               change (Y.obj.map _ ≫ Y.obj.map _) y = (Y.obj.map _ ≫ Y.obj.map _) y
               rw [← Y.obj.map_comp, ← Y.obj.map_comp]
               have heqm : eqToHom (congr_arg op (hpick b1)) ≫ g =
                   (homOfLE hle).op ≫ eqToHom (congr_arg op (hpick b2)) := by
                 apply Subsingleton.elim
               rw [heqm]
             change Y.obj.map (eqToHom _) (θ (pick b2) _) =
               Y.obj.map g (Y.obj.map (eqToHom _) _)
             rw [hY, hnat, hX]
             rfl }⟩
      refine ⟨ψ, ?_⟩
      apply Sheaf.hom_ext
      ext n s
      cases n with | op n =>
      let s' : ((dirOfFrameHom α).obj (f.dir.obj X)).obj.obj (op n) := s
      apply (sectionEquiv Y n).injective
      change sectionEquiv Y n (((dirOfFrameHom α).map (f.dir.map ψ)).hom.app (op n) s') =
        sectionEquiv Y n (Φ.hom.app (op n) s')
      rw [hsec_map_X ψ n s']
      have hle : h n ≤ h (pick (h n)) := le_of_eq (hpick (h n)).symm
      have hnat := hθ_nat n (pick (h n)) hle
        (X.obj.map (eqToHom (congr_arg op (hpick (h n)).symm)) (sectionEquiv X n s'))
      have hX : X.obj.map (homOfLE hle).op
            (X.obj.map (eqToHom (congr_arg op (hpick (h n)).symm))
              (sectionEquiv X n s')) =
          sectionEquiv X n s' := by
        change (X.obj.map _ ≫ X.obj.map _) _ = _
        rw [← X.obj.map_comp]
        have : eqToHom (congr_arg op (hpick (h n)).symm) ≫ (homOfLE hle).op =
            𝟙 (op (h n)) := Subsingleton.elim _ _
        rw [this, X.obj.map_id]; rfl
      have hY : ∀ y, Y.obj.map (eqToHom (congr_arg op (hpick (h n)))) y =
          Y.obj.map (homOfLE hle).op y := fun y => by
        have : eqToHom (congr_arg op (hpick (h n))) = (homOfLE hle).op :=
          Subsingleton.elim _ _
        rw [this]
      change Y.obj.map (eqToHom _) (θ (pick (h n)) _) = sectionEquiv Y n (Φ.hom.app (op n) s')
      rw [hY, hnat, hX]
      dsimp only [θ]
      rw [Equiv.symm_apply_apply]⟩
  exact ⟨hfull, hfaith⟩

/-- If `geomOfFrameHom α` is an embedding, then `α : N → ClosedDownset K` is surjective. -/
lemma frameHom_surjective_of_geomOfFrameHom_embedding {D N : Type} [SmallCategory D]
    [Order.Frame N] {K : GrothendieckTopology D}
    (α : MyFrameHom N (ClosedDownset K))
    (hEmb : IsEmbedding (geomOfFrameHom α)) :
    Function.Surjective α.toFun := by
  have hsurj := inducedFrameHom_surjective_of_embedding (geomOfFrameHom α) hEmb
  intro S
  obtain ⟨T, hT⟩ := hsurj S
  let n : N := sSup T.carrier
  have hTn : T = repDownset n := closedDownset_frameTopo_eq_repDownset T
  refine ⟨n, ?_⟩
  rw [← hT, hTn]
  have e1 : subtermSheaf K (α.toFun n) ≅ (geomOfFrameHom α).inv.obj (repSheaf n) :=
    (geomOfFrameHom_inv_repSheaf_iso α n).symm
  have e2 : (geomOfFrameHom α).inv.obj (repSheaf n) ≅
      subtermSheaf K ((inducedFrameHom (geomOfFrameHom α)).toFun (repDownset n)) :=
    subtermSheafIso _ (isSubtermSheaf_inv_obj (geomOfFrameHom α) _
      (isSubtermSheaf_subtermSheaf (FrameTopo N) (repDownset n)))
  exact subtermSheaf_eq_of_iso (e1 ≪≫ e2)

/-- A frame homomorphism `φ : M → Prop` (point of a frame). -/
structure FramePoint (M : Type) [Order.Frame M] where
  toFun : M → Prop
  map_top' : toFun ⊤
  map_inf' : ∀ a b : M, toFun (a ⊓ b) ↔ toFun a ∧ toFun b
  map_sSup' : ∀ S : Set M, toFun (sSup S) ↔ ∃ a ∈ S, toFun a

lemma FramePoint.map_bot {M : Type} [Order.Frame M] (φ : FramePoint M) : ¬ φ.toFun ⊥ := by
  have := φ.map_sSup' ∅
  simpa using this

lemma FramePoint.mono {M : Type} [Order.Frame M] (φ : FramePoint M) {a b : M}
    (hab : a ≤ b) (ha : φ.toFun a) : φ.toFun b := by
  have h : φ.toFun (a ⊓ b) := by rwa [inf_eq_left.mpr hab]
  exact ((φ.map_inf' a b).mp h).2

/-- Every injective Grothendieck topos has a spatial frame of subterminals `ClosedDownset i.J`. -/
lemma injective_topos_spatial (i : Site) (hi : IsInjective i) :
    ∀ S1 S2 : ClosedDownset i.J, ¬ (S1 ≤ S2) →
      ∃ φ : FramePoint (ClosedDownset i.J), φ.toFun S1 ∧ ¬ φ.toFun S2 := by
  let b : Site := ⟨i.C, ⊥⟩
  let e : GeomMor (ToposCat i) (ToposCat b) :=
    { inv := (sheafBotEquivalence (C := i.C) (A := Type)).functor ⋙ presheafToSheaf i.J Type,
      dir := sheafToPresheaf i.J Type ⋙ (sheafBotEquivalence (C := i.C) (A := Type)).inverse,
      adj := (sheafBotEquivalence (C := i.C) (A := Type)).toAdjunction.comp
        (sheafificationAdjunction i.J Type),
      preservesFiniteLimits := Limits.comp_preservesFiniteLimits _ _ }
  have he : IsEmbedding e := by
    have : (sheafToPresheaf i.J Type).Full := (fullyFaithfulSheafToPresheaf i.J Type).full
    have : (sheafToPresheaf i.J Type).Faithful := (fullyFaithfulSheafToPresheaf i.J Type).faithful
    exact ⟨inferInstance, inferInstance⟩
  let idMor : GeomMor (ToposCat i) (ToposCat i) :=
    { inv := 𝟭 (ToposCat i),
      dir := 𝟭 (ToposCat i),
      adj := Adjunction.id,
      preservesFiniteLimits := inferInstance }
  obtain ⟨r, ⟨hr⟩⟩ := hi i b e he idMor
  have hret : ∀ S : ClosedDownset i.J,
      (inducedFrameHom e).toFun ((inducedFrameHom r).toFun S) = S := by
    intro S
    have h1 := inducedFrameHom_comp r e S
    have h2 := inducedFrameHom_congr_iso hr S
    have h3 : (inducedFrameHom idMor).toFun S = S :=
      subtermSheaf_eq_of_iso (subtermSheafIso (subtermSheaf i.J S)
        (isSubtermSheaf_subtermSheaf i.J S)).symm
    rw [← h1, h2, h3]
  intro S1 S2 hnot
  have hnot_r : ¬ ((inducedFrameHom r).toFun S1 ≤ (inducedFrameHom r).toFun S2) := by
    intro hle
    have := (inducedFrameHom e).mono hle
    rw [hret S1, hret S2] at this
    exact hnot this
  have hdiff : ∃ d : i.C, d ∈ ((inducedFrameHom r).toFun S1).carrier ∧
      d ∉ ((inducedFrameHom r).toFun S2).carrier := by
    by_contra h
    push Not at h
    exact hnot_r h
  obtain ⟨d, hd1, hd2⟩ := hdiff
  refine ⟨{
    toFun := fun S => d ∈ ((inducedFrameHom r).toFun S).carrier,
    map_top' := by rw [(inducedFrameHom r).map_top']; trivial,
    map_inf' := fun A B => by rw [(inducedFrameHom r).map_inf']; rfl,
    map_sSup' := fun 𝒜 => by
      rw [(inducedFrameHom r).map_sSup', bot_sSup_carrier]
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hdA⟩; exact ⟨A, hA, hdA⟩
      · rintro ⟨A, hA, hdA⟩; exact ⟨(inducedFrameHom r).toFun A, ⟨A, hA, rfl⟩, hdA⟩
  }, hd1, hd2⟩

/-! ### Section 6: Frame-theoretic contradiction and `OMA.disproof` -/

/-- Claim A: The atomless complete Boolean algebra `CohenBA` has no points. -/
lemma cohenBA_no_point (ψ : FramePoint CohenBA) : False := by
  let s : CohenBA := sSup { x : CohenBA | ¬ ψ.toFun x }
  have hs : ¬ ψ.toFun s := by
    intro h
    obtain ⟨x, hx, hψx⟩ := (ψ.map_sSup' _).mp h
    exact hx hψx
  have hsc : ψ.toFun s.compl := by
    have htop : ψ.toFun (s ⊔ s.compl) := by rw [CohenBA.sup_compl]; exact ψ.map_top'
    have hsup : s ⊔ s.compl = sSup {s, s.compl} := sSup_pair.symm
    rw [hsup, ψ.map_sSup'] at htop
    obtain ⟨x, hx, hψx⟩ := htop
    rcases hx with rfl | rfl
    · exact (hs hψx).elim
    · exact hψx
  have hsc_ne : s.compl ≠ ⊥ := by
    intro h
    rw [h] at hsc
    exact ψ.map_bot hsc
  obtain ⟨y, hy_pos, hy_lt⟩ := CohenBA.atomless s.compl hsc_ne
  let z : CohenBA := s.compl ⊓ y.compl
  have hz_pos : z ≠ ⊥ := by
    intro hz
    have hle : s.compl ≤ y := by
      calc s.compl = s.compl ⊓ ⊤ := (inf_top_eq _).symm
        _ = s.compl ⊓ (y ⊔ y.compl) := by rw [CohenBA.sup_compl]
        _ = (s.compl ⊓ y) ⊔ (s.compl ⊓ y.compl) := inf_sup_left _ _ _
        _ = (s.compl ⊓ y) ⊔ ⊥ := by rw [show s.compl ⊓ y.compl = ⊥ from hz]
        _ = s.compl ⊓ y := sup_bot_eq _
        _ ≤ y := inf_le_right
    exact not_le_of_gt hy_lt hle
  have hyz : y ⊓ z = ⊥ := by
    calc y ⊓ (s.compl ⊓ y.compl) = s.compl ⊓ (y ⊓ y.compl) := by ac_rfl
      _ = s.compl ⊓ ⊥ := by rw [CohenBA.inf_compl]
      _ = ⊥ := inf_bot_eq _
  have hnot_both : ¬ (ψ.toFun y ∧ ψ.toFun z) := by
    rw [← ψ.map_inf', hyz]
    exact ψ.map_bot
  by_cases hy : ψ.toFun y
  · have hnz : ¬ ψ.toFun z := fun hz => hnot_both ⟨hy, hz⟩
    have hz_le_s : z ≤ s := le_sSup hnz
    have hz_bot : z ≤ ⊥ := by
      calc z ≤ s ⊓ s.compl := le_inf hz_le_s inf_le_left
        _ = ⊥ := CohenBA.inf_compl s
    exact hz_pos (le_antisymm hz_bot bot_le)
  · have hy_le_s : y ≤ s := le_sSup hy
    have hy_bot : y ≤ ⊥ := by
      calc y ≤ s ⊓ s.compl := le_inf hy_le_s (le_of_lt hy_lt)
        _ = ⊥ := CohenBA.inf_compl s
    exact (ne_of_gt hy_pos) (le_antisymm hy_bot bot_le)

/-- Claim B: Any point `φ` of `M` whose prime `p` lies above `z₀ = sSup (h⁻¹ ⊥)`
satisfies `h p = ⊤`. -/
lemma frameHom_map_prime_eq_top {M : Type} [Order.Frame M]
    (h : MyFrameHom M CohenBA) (hsurj : Function.Surjective h.toFun)
    (φ : FramePoint M)
    (hz : sSup { z : M | h.toFun z = ⊥ } ≤ sSup { m : M | ¬ φ.toFun m }) :
    h.toFun (sSup { m : M | ¬ φ.toFun m }) = ⊤ := by
  let p : M := sSup { m : M | ¬ φ.toFun m }
  have hp_not : ¬ φ.toFun p := by
    intro hφ
    obtain ⟨m, hm, hφm⟩ := (φ.map_sSup' _).mp hφ
    exact hm hφm
  have hle_p_iff : ∀ m : M, m ≤ p ↔ ¬ φ.toFun m := fun m =>
    ⟨fun hmp hφm => hp_not (φ.mono hmp hφm), fun hnm => le_sSup hnm⟩
  by_contra hne
  have hlt : h.toFun p < ⊤ := lt_of_le_of_ne le_top hne
  let ψ : FramePoint CohenBA :=
    { toFun := fun b => ∃ m : M, h.toFun m ≤ b ∧ φ.toFun m,
      map_top' := ⟨⊤, le_top, φ.map_top'⟩,
      map_inf' := fun b1 b2 => by
        constructor
        · rintro ⟨m, hm, hφm⟩
          exact ⟨⟨m, hm.trans inf_le_left, hφm⟩, ⟨m, hm.trans inf_le_right, hφm⟩⟩
        · rintro ⟨⟨m1, hm1, hφ1⟩, ⟨m2, hm2, hφ2⟩⟩
          exact ⟨m1 ⊓ m2, by rw [h.map_inf']; exact inf_le_inf hm1 hm2,
                 (φ.map_inf' m1 m2).mpr ⟨hφ1, hφ2⟩⟩,
      map_sSup' := fun ℬ => by
        constructor
        · rintro ⟨m, hm, hφm⟩
          let pickB (b : CohenBA) : M := Classical.choose (hsurj b)
          have hpickB (b : CohenBA) : h.toFun (pickB b) = b := Classical.choose_spec (hsurj b)
          let u : M := sSup (pickB '' ℬ)
          have hhu : h.toFun u = sSup ℬ := by
            rw [h.map_sSup']
            congr 1
            ext b
            simp only [Set.mem_image]
            constructor
            · rintro ⟨_, ⟨b', hb', rfl⟩, rfl⟩; rwa [hpickB]
            · intro hb; exact ⟨pickB b, ⟨b, hb, rfl⟩, hpickB b⟩
          have hφu : φ.toFun u := by
            by_contra hnu
            have hup : u ≤ p := (hle_p_iff u).mpr hnu
            obtain ⟨w, hw⟩ := hsurj (h.toFun u).compl
            have hmw : h.toFun (m ⊓ w) = ⊥ := by
              refine le_antisymm ?_ bot_le
              rw [h.map_inf', hw]
              calc h.toFun m ⊓ (h.toFun u).compl
                  ≤ h.toFun u ⊓ (h.toFun u).compl := inf_le_inf_right _ (hhu ▸ hm)
                _ = ⊥ := CohenBA.inf_compl _
            have hmw_le_p : m ⊓ w ≤ p :=
              (le_sSup (s := { z : M | h.toFun z = ⊥ }) hmw).trans hz
            have hnmw : ¬ φ.toFun (m ⊓ w) := (hle_p_iff _).mp hmw_le_p
            have hnw : ¬ φ.toFun w := fun hφw => hnmw ((φ.map_inf' m w).mpr ⟨hφm, hφw⟩)
            have hwp : w ≤ p := (hle_p_iff w).mpr hnw
            have huw_top : h.toFun (u ⊔ w) = ⊤ := by
              rw [h.map_sup, hw, CohenBA.sup_compl]
            have htop_le : ⊤ ≤ h.toFun p := by
              rw [← huw_top]
              exact h.mono (sup_le hup hwp)
            exact not_le_of_gt hlt htop_le
          obtain ⟨_, ⟨b, hb, rfl⟩, hφb⟩ := (φ.map_sSup' _).mp hφu
          exact ⟨b, hb, pickB b, le_of_eq (hpickB b), hφb⟩
        · rintro ⟨b, hb, m, hm, hφm⟩
          exact ⟨m, hm.trans (le_sSup hb), hφm⟩ }
  exact cohenBA_no_point ψ

/-- Subframe `{ m : M | m ≤ p ∨ m = ⊤ }` of a frame `M`. -/
def CutSubframe {M : Type} [Order.Frame M] (p : M) : Type :=
  { m : M // m ≤ p ∨ m = ⊤ }

instance {M : Type} [Order.Frame M] (p : M) : CompleteLattice (CutSubframe p) where
  le a b := a.1 ≤ b.1
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  bot := ⟨⊥, Or.inl bot_le⟩
  bot_le _ := bot_le
  top := ⟨⊤, Or.inr rfl⟩
  le_top _ := le_top
  inf a b := ⟨a.1 ⊓ b.1, by
    rcases a.2 with ha | ha
    · exact Or.inl (inf_le_left.trans ha)
    · rcases b.2 with hb | hb
      · exact Or.inl (inf_le_right.trans hb)
      · exact Or.inr (by rw [ha, hb, inf_top_eq])⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  sup a b := ⟨a.1 ⊔ b.1, by
    rcases a.2 with ha | ha
    · rcases b.2 with hb | hb
      · exact Or.inl (sup_le ha hb)
      · exact Or.inr (by rw [hb, sup_top_eq])
    · exact Or.inr (by rw [ha, top_sup_eq])⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  sInf 𝒜 := ⟨sInf (Subtype.val '' 𝒜), by
    by_cases h : ∀ a ∈ 𝒜, a.1 = ⊤
    · refine Or.inr (le_antisymm le_top (le_sInf ?_))
      rintro _ ⟨a, ha, rfl⟩
      exact le_of_eq (h a ha).symm
    · push Not at h
      obtain ⟨a, ha, hne⟩ := h
      have hap : a.1 ≤ p := a.2.resolve_right hne
      exact Or.inl ((sInf_le (Set.mem_image_of_mem _ ha)).trans hap)⟩
  isGLB_sInf 𝒜 :=
    ⟨fun _ ha => sInf_le (Set.mem_image_of_mem _ ha),
     fun _ h => le_sInf (by rintro _ ⟨a, ha, rfl⟩; exact h ha)⟩
  sSup 𝒜 := ⟨sSup (Subtype.val '' 𝒜), by
    by_cases h : ∃ a ∈ 𝒜, a.1 = ⊤
    · obtain ⟨a, ha, hat⟩ := h
      have hle : a.1 ≤ sSup (Subtype.val '' 𝒜) := le_sSup (Set.mem_image_of_mem Subtype.val ha)
      rw [hat] at hle
      exact Or.inr (le_antisymm le_top hle)
    · push Not at h
      refine Or.inl (sSup_le ?_)
      rintro _ ⟨a, ha, rfl⟩
      exact a.2.resolve_right (h a ha)⟩
  isLUB_sSup 𝒜 :=
    ⟨fun _ ha => le_sSup (Set.mem_image_of_mem _ ha),
     fun _ h => sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact h ha)⟩

noncomputable instance {M : Type} [Order.Frame M] (p : M) : Order.Frame (CutSubframe p) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a 𝒜 => by
        change a.1 ⊓ sSup (Subtype.val '' 𝒜) ≤ (⨆ b ∈ 𝒜, a ⊓ b).1
        rw [inf_sSup_eq]
        refine iSup₂_le ?_
        rintro _ ⟨b, hb, rfl⟩
        exact (le_biSup (fun c => a ⊓ c) hb : a ⊓ b ≤ ⨆ c ∈ 𝒜, a ⊓ c) }

def cutSubframeHom {M : Type} [Order.Frame M] (p : M) : MyFrameHom (CutSubframe p) M where
  toFun a := a.1
  map_top' := rfl
  map_inf' _ _ := rfl
  map_sSup' _ := rfl

/-- Claim D: Main disproof of Question 2 of MO 427128. -/
theorem disproof_mo_427128 :
    ¬ (∀ x : Site, ∃ (i : Site) (f : GeomMor (ToposCat x) (ToposCat i)),
        IsInjective i ∧ IsEssentialEmbedding f) := by
  intro hall
  obtain ⟨i, f, hi, hf_emb, hf_ess⟩ := hall (FrameSite CohenBA)
  let M := ClosedDownset i.J
  let h : MyFrameHom M CohenBA :=
    { toFun := fun S => sSup ((inducedFrameHom f).toFun S).carrier,
      map_top' := by
        change frameTopoClosedEquiv.toFun ((inducedFrameHom f).toFun ⊤) = ⊤
        rw [(inducedFrameHom f).map_top', frameTopoClosedEquiv.map_top'],
      map_inf' := fun S T => by
        change frameTopoClosedEquiv.toFun ((inducedFrameHom f).toFun (S ⊓ T)) =
          frameTopoClosedEquiv.toFun ((inducedFrameHom f).toFun S) ⊓
            frameTopoClosedEquiv.toFun ((inducedFrameHom f).toFun T)
        rw [(inducedFrameHom f).map_inf', frameTopoClosedEquiv.map_inf'],
      map_sSup' := fun 𝒜 => by
        change frameTopoClosedEquiv.toFun ((inducedFrameHom f).toFun (sSup 𝒜)) =
          sSup ((fun S => frameTopoClosedEquiv.toFun ((inducedFrameHom f).toFun S)) '' 𝒜)
        rw [(inducedFrameHom f).map_sSup', frameTopoClosedEquiv.map_sSup', Set.image_image] }
  have hsurj : Function.Surjective h.toFun := by
    intro b
    obtain ⟨S, hS⟩ := inducedFrameHom_surjective_of_embedding f hf_emb (repDownset b)
    refine ⟨S, ?_⟩
    change sSup ((inducedFrameHom f).toFun S).carrier = b
    rw [hS]
    change sSup { m : CohenBA | m ≤ b } = b
    have hb : b ∈ { m : CohenBA | m ≤ b } := show b ≤ b from le_rfl
    exact le_antisymm (sSup_le fun _ hx => hx) (le_sSup hb)
  have hcoatom : ∀ p : M, h.toFun p = ⊤ → ∀ m : M, m < ⊤ → m ≤ p := by
    intro p hp m hm
    let α := cutSubframeHom p
    have hα_surj : Function.Surjective (fun n : CutSubframe p => h.toFun (α.toFun n)) := by
      intro b
      obtain ⟨x, hx⟩ := hsurj b
      refine ⟨⟨x ⊓ p, Or.inl inf_le_right⟩, ?_⟩
      change h.toFun (x ⊓ p) = b
      rw [h.map_inf', hx, hp, inf_top_eq]
    have hcomp_emb : IsEmbedding ((geomOfFrameHom α).comp f) :=
      isEmbedding_geomOfFrameHom_comp f α hα_surj
    have hg_emb : IsEmbedding (geomOfFrameHom α) :=
      (hf_ess (FrameSite (CutSubframe p)) (geomOfFrameHom α)).mpr hcomp_emb
    have hsurj_α : Function.Surjective α.toFun :=
      frameHom_surjective_of_geomOfFrameHom_embedding α hg_emb
    obtain ⟨⟨m', hm'⟩, heq⟩ := hsurj_α m
    change m' = m at heq
    subst heq
    exact hm'.resolve_right (ne_of_lt hm)
  have hspatial := injective_topos_spatial i hi
  let z0 : M := sSup { z : M | h.toFun z = ⊥ }
  have hz0 : h.toFun z0 = ⊥ := by
    rw [h.map_sSup']
    exact le_antisymm (sSup_le fun _ ⟨_, hz, heq⟩ => heq ▸ le_of_eq hz) bot_le
  have htop_not_le_z0 : ¬ ((⊤ : M) ≤ z0) := by
    intro hle
    have : (⊤ : CohenBA) ≤ ⊥ := by
      calc (⊤ : CohenBA) = h.toFun ⊤ := h.map_top'.symm
        _ ≤ h.toFun z0 := h.mono hle
        _ = ⊥ := hz0
    exact not_le_of_gt CohenBA.bot_lt_top this
  obtain ⟨φ1, _, hφ1_z0⟩ := hspatial ⊤ z0 htop_not_le_z0
  let p1 : M := sSup { m : M | ¬ φ1.toFun m }
  have hz0_le_p1 : z0 ≤ p1 := le_sSup hφ1_z0
  have hp1_lt_top : p1 < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro htop
    have hnot : ¬ φ1.toFun p1 := fun h1 => by
      obtain ⟨m, hm, hφm⟩ := (φ1.map_sSup' _).mp h1
      exact hm hφm
    rw [htop] at hnot
    exact hnot φ1.map_top'
  have hp1_top : h.toFun p1 = ⊤ := frameHom_map_prime_eq_top h hsurj φ1 hz0_le_p1
  obtain ⟨b, _, hb_lt⟩ := CohenBA.atomless ⊤ (ne_of_gt CohenBA.bot_lt_top)
  obtain ⟨mb, hmb⟩ := hsurj b
  let q : M := (mb ⊓ p1) ⊔ z0
  have hq : h.toFun q = b := by
    rw [h.map_sup, h.map_inf', hmb, hp1_top, hz0, inf_top_eq, sup_bot_eq]
  have hp1_not_le_q : ¬ (p1 ≤ q) := by
    intro hle
    have : (⊤ : CohenBA) ≤ b := by
      calc (⊤ : CohenBA) = h.toFun p1 := hp1_top.symm
        _ ≤ h.toFun q := h.mono hle
        _ = b := hq
    exact not_le_of_gt hb_lt this
  obtain ⟨φ2, hφ2_p1, hφ2_q⟩ := hspatial p1 q hp1_not_le_q
  let p2 : M := sSup { m : M | ¬ φ2.toFun m }
  have hz0_le_p2 : z0 ≤ p2 := le_sup_right.trans (le_sSup hφ2_q)
  have hp2_top : h.toFun p2 = ⊤ := frameHom_map_prime_eq_top h hsurj φ2 hz0_le_p2
  have hp1_le_p2 : p1 ≤ p2 := hcoatom p2 hp2_top p1 hp1_lt_top
  have hφ2_p2 : φ2.toFun p2 := φ2.mono hp1_le_p2 hφ2_p1
  obtain ⟨m, hm, hφm⟩ := (φ2.map_sSup' _).mp hφ2_p2
  exact hm hφm

end DisproofMO427128

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427128.main) :=
  DisproofMO427128.disproof_mo_427128
