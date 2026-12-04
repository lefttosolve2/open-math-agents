import OMAStatements.S_mo_69655

open OMA.S_mo_69655

open Set Topology

lemma mo_one {X : Type*} [TopologicalSpace X] {s : Set X} :
    SigmaBorel 1 s ↔ IsOpen s := by rw [SigmaBorel]; simp

lemma mo_build {X : Type*} [TopologicalSpace X] {a : Ordinal.{0}}
    (ha : 1 < a) {f : ℕ → Set X}
    (hf : ∀ n, ∃ b : Set.Ioo 0 a, SigmaBorel b.1 (f n)ᶜ) :
    SigmaBorel a (⋃ n, f n) := by
  rw [SigmaBorel, if_pos ha]
  exact ⟨f, hf, rfl⟩

lemma mo_gdelta_compl {X : Type*} [TopologicalSpace X] {a : Ordinal.{0}}
    (ha : 1 < a) {s : Set X} (hs : IsGδ s) : SigmaBorel a sᶜ := by
  obtain ⟨f, hf, rfl⟩ := hs.eq_iInter_nat
  rw [compl_iInter]
  exact mo_build ha (fun n => ⟨⟨1, zero_lt_one, ha⟩, mo_one.mpr (by simpa only [compl_compl] using hf n)⟩)

lemma mo_mono {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {a b : Ordinal.{0}} (hab : a ≤ b) {s : Set X} (hs : SigmaBorel a s) :
    SigmaBorel b s := by
  by_cases hb : 1 < b
  · rw [SigmaBorel] at hs
    split at hs
    · obtain ⟨f, hf, rfl⟩ := hs
      exact mo_build hb (fun n => by
        obtain ⟨c, hc⟩ := hf n
        exact ⟨⟨c.1, c.2.1, c.2.2.trans_le hab⟩, hc⟩)
    · have h := mo_gdelta_compl hb hs.isClosed_compl.isGδ
      rwa [compl_compl] at h
  · rw [SigmaBorel, if_neg hb]
    rwa [SigmaBorel, if_neg (fun h => hb (h.trans_le hab))] at hs

lemma mo_iUnion {X : Type*} [TopologicalSpace X] {a : Ordinal.{0}}
    {s : ℕ → Set X} (hs : ∀ n, SigmaBorel a (s n)) : SigmaBorel a (⋃ n, s n) := by
  classical
  by_cases ha : 1 < a
  · have hh (n : ℕ) : ∃ f : ℕ → Set X,
        (∀ k, ∃ b : Set.Ioo 0 a, SigmaBorel b.1 (f k)ᶜ) ∧ s n = ⋃ k, f k := by
      have h := hs n
      rwa [SigmaBorel, if_pos ha] at h
    choose f hf he using hh
    have e : (⋃ n, s n) = ⋃ k : ℕ, f k.unpair.1 k.unpair.2 := by
      ext x
      simp only [mem_iUnion, he]
      exact ⟨fun ⟨i, j, h⟩ => ⟨Nat.pair i j, by simpa only [Nat.unpair_pair] using h⟩,
        fun ⟨k, h⟩ => ⟨k.unpair.1, k.unpair.2, h⟩⟩
    rw [e]
    exact mo_build ha (fun k => hf k.unpair.1 k.unpair.2)
  · rw [SigmaBorel, if_neg ha]
    exact isOpen_iUnion (fun n => by
      have h := hs n
      rwa [SigmaBorel, if_neg ha] at h)

lemma mo_union {X : Type*} [TopologicalSpace X] {a : Ordinal.{0}}
    {s t : Set X} (hs : SigmaBorel a s) (ht : SigmaBorel a t) : SigmaBorel a (s ∪ t) := by
  classical
  have e : s ∪ t = ⋃ n : ℕ, if n = 0 then s else t := by
    ext x
    simp only [mem_union, mem_iUnion]
    exact ⟨fun h => h.elim (fun h => ⟨0, by simpa using h⟩)
      (fun h => ⟨1, by simpa using h⟩), fun ⟨n, h⟩ => by split at h <;> tauto⟩
  rw [e]
  exact mo_iUnion (fun n => by split <;> assumption)

lemma mo_inter {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {a : Ordinal.{0}} {s t : Set X} (hs : SigmaBorel a s) (ht : SigmaBorel a t) :
    SigmaBorel a (s ∩ t) := by
  by_cases ha : 1 < a
  · rw [SigmaBorel, if_pos ha] at hs ht
    obtain ⟨f, hf, rfl⟩ := hs
    obtain ⟨g, hg, rfl⟩ := ht
    have e : (⋃ n, f n) ∩ (⋃ n, g n) =
        ⋃ k : ℕ, f k.unpair.1 ∩ g k.unpair.2 := by
      ext x
      simp only [mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨Nat.pair i j, by simpa using And.intro hi hj⟩,
        fun ⟨k, hi, hj⟩ => ⟨⟨k.unpair.1, hi⟩, ⟨k.unpair.2, hj⟩⟩⟩
    rw [e]
    refine mo_build ha (fun k => ?_)
    obtain ⟨b, hb⟩ := hf k.unpair.1
    obtain ⟨c, hc⟩ := hg k.unpair.2
    refine ⟨⟨max b.1 c.1, b.2.1.trans_le (le_max_left _ _),
      max_lt b.2.2 c.2.2⟩, ?_⟩
    rw [compl_inter]
    exact mo_union (mo_mono (le_max_left _ _) hb) (mo_mono (le_max_right _ _) hc)
  · rw [SigmaBorel, if_neg ha] at hs ht ⊢
    exact hs.inter ht

lemma mo_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : Continuous p) (a : Ordinal.{0}) {s : Set Y}
    (hs : SigmaBorel a s) : SigmaBorel a (p ⁻¹' s) := by
  induction a using WellFoundedLT.induction generalizing s with
  | _ a ih =>
    rw [SigmaBorel] at hs ⊢
    split at hs
    · rename_i h
      rw [if_pos h]
      obtain ⟨f, hf, rfl⟩ := hs
      refine ⟨fun n => p ⁻¹' f n, ?_, preimage_iUnion⟩
      intro n
      obtain ⟨b, hb⟩ := hf n
      exact ⟨b, ih b.1 b.2.2 hb⟩
    · rename_i h
      rw [if_neg h]
      exact hs.preimage hp

lemma mo_lift {X : Type*} [TopologicalSpace X] {P : Set X}
    (a : Ordinal.{0}) {s : Set P} (hs : SigmaBorel a s) :
    ∃ t : Set X, SigmaBorel a t ∧ Subtype.val ⁻¹' t = s := by
  classical
  induction a using WellFoundedLT.induction generalizing s with
  | _ a ih =>
    rw [SigmaBorel] at hs
    split at hs
    · rename_i h
      obtain ⟨f, hf, rfl⟩ := hs
      choose b hb using hf
      choose g hg he using fun n => ih (b n).1 (b n).2.2 (hb n)
      refine ⟨⋃ n, (g n)ᶜ, mo_build h (fun n => ⟨b n, by simpa using hg n⟩), ?_⟩
      rw [preimage_iUnion]
      congr 1
      funext n
      rw [preimage_compl, he, compl_compl]
    · rename_i h
      obtain ⟨t, ht, he⟩ := isOpen_induced_iff.mp hs
      exact ⟨t, by rwa [SigmaBorel, if_neg h], he⟩

lemma mo_piece {X : Type*} [TopologicalSpace X] {a : Ordinal.{0}}
    (ha : 1 < a) {s : Set X} (hs : ∃ b : Set.Ioo 0 a, SigmaBorel b.1 sᶜ) :
    SigmaBorel a s := by
  simpa only [iUnion_const] using mo_build ha (f := fun _ => s) (fun _ => hs)

lemma mo_finite {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {a : Ordinal.{0}} (ha : 1 < a) {s : ℕ → Set X} (hs : ∀ i, SigmaBorel a (s i))
    (L : Finset ℕ) : SigmaBorel a (⋂ i ∈ L, s i) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    have h : SigmaBorel a (Set.univ : Set X) :=
      mo_mono ha.le (mo_one.mpr isOpen_univ)
    simpa using h
  | @insert i L hi ih =>
    have e : (⋂ j ∈ insert i L, s j) = s i ∩ (⋂ j ∈ L, s j) := by
      ext x
      simp only [mem_iInter, Finset.mem_insert, mem_inter_iff]
      exact ⟨fun h => ⟨h i (Or.inl rfl), fun j hj => h j (Or.inr hj)⟩,
        fun ⟨h, H⟩ j hj => hj.elim (fun e => e ▸ h) (H j)⟩
    rw [e]
    exact mo_inter (hs i) ih

lemma mo_partition {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {a : Ordinal.{0}} (ha : 1 < a) {s t : Set X}
    (hs : SigmaBorel a s) (ht : SigmaBorel a t) (cover : s ∪ t = univ) :
    ∃ d : Set X, DeltaBorel a d ∧ d ⊆ s ∧ dᶜ ⊆ t := by
  classical
  rw [SigmaBorel, if_pos ha] at hs ht
  obtain ⟨f, hf, rfl⟩ := hs
  obtain ⟨g, hg, rfl⟩ := ht
  -- Assign each point to the first side whose sequence contains it.
  let d := ⋃ n, f n ∩ (⋂ i ∈ Finset.range n, (g i)ᶜ)
  let e := ⋃ n, g n ∩ (⋂ i ∈ Finset.range (n+1), (f i)ᶜ)
  have he : e = dᶜ := by
    ext x
    change x ∈ e ↔ x ∉ d
    simp only [e, d, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
    constructor
    · rintro ⟨n, hn, Hn⟩ ⟨m, hm, Hm⟩
      by_cases h : m ≤ n
      · exact Hn m (by omega) hm
      · exact Hm n (by omega) hn
    · intro hx
      have ex : ∃ n, x ∈ f n ∨ x ∈ g n := by
        have h : x ∈ (⋃ n, f n) ∪ (⋃ n, g n) := by rw [cover]; trivial
        simp only [mem_union, mem_iUnion] at h
        exact h.elim (fun ⟨n, hn⟩ => ⟨n, Or.inl hn⟩)
          (fun ⟨n, hn⟩ => ⟨n, Or.inr hn⟩)
      have hn := Nat.find_spec ex
      have hmin := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
      have hnf : x ∉ f (Nat.find ex) :=
        fun h => hx ⟨_, h, fun i hi hg => hmin i hi (Or.inr hg)⟩
      refine ⟨Nat.find ex, hn.resolve_left hnf, fun i hi h => ?_⟩
      by_cases hil : i < Nat.find ex
      · exact hmin i hil (Or.inl h)
      · have hEq : i = Nat.find ex := by omega
        exact hnf (hEq ▸ h)
  refine ⟨d, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact mo_iUnion (fun n => mo_inter (mo_piece ha (hf n))
      (mo_finite ha (fun i => by
        obtain ⟨b, hb⟩ := hg i
        exact mo_mono b.2.2.le hb) _))
  · rw [← he]
    exact mo_iUnion (fun n => mo_inter (mo_piece ha (hg n))
      (mo_finite ha (fun i => by
        obtain ⟨b, hb⟩ := hf i
        exact mo_mono b.2.2.le hb) _))
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n, hn.1⟩
  · rw [← he]
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n, hn.1⟩

lemma mo_extend {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {P : Set X} {a : Ordinal.{0}} (ha : 1 < a) (hP : SigmaBorel a Pᶜ)
    {s : Set P} (hs : DeltaBorel a s) :
    ∃ t : Set X, DeltaBorel a t ∧ Subtype.val ⁻¹' t = s := by
  obtain ⟨A, hA, eA⟩ := mo_lift a hs.1
  obtain ⟨B, hB, eB⟩ := mo_lift a hs.2
  have hc : (A ∪ Pᶜ) ∪ B = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    by_cases h : x ∈ P
    · by_cases hx : (⟨x, h⟩ : P) ∈ s
      · exact Or.inl (Or.inl (show (⟨x, h⟩ : P) ∈ Subtype.val ⁻¹' A from eA ▸ hx))
      · exact Or.inr (show (⟨x, h⟩ : P) ∈ Subtype.val ⁻¹' B from eB ▸ hx)
    · exact Or.inl (Or.inr h)
  obtain ⟨t, ht, h₁, h₂⟩ := mo_partition ha (mo_union hA hP) hB hc
  refine ⟨t, ht, ?_⟩
  ext x
  constructor
  · intro hx
    have hh := h₁ hx
    rcases hh with hh | hh
    · have h : x ∈ Subtype.val ⁻¹' A := hh
      rwa [eA] at h
    · exact (hh x.property).elim
  · intro hx
    by_contra hn
    have h : x ∈ Subtype.val ⁻¹' B := h₂ hn
    rw [eB] at h
    exact h hx

def mo_cylinder (i j : ℕ) : Set (ℕ → Bool) :=
  {x | x (Nat.pair i j) = true}

lemma mo_cylinder_open (i j : ℕ) : IsOpen (mo_cylinder i j) := by
  change IsOpen ((fun x : ℕ → Bool => x (Nat.pair i j)) ⁻¹' ({true} : Set Bool))
  exact (isOpen_discrete _).preimage (continuous_apply (Nat.pair i j))

lemma mo_baire_cantor :
    ∃ P : Set (ℕ → Bool), IsGδ P ∧
      ∃ q : P → (ℕ → ℕ), Continuous q ∧ Function.Surjective q := by
  classical
  -- Each row of the binary sequence has exactly one true entry.
  let P : Set (ℕ → Bool) := {x | ∀ i, ∃! j, x (Nat.pair i j) = true}
  let V (i j k : ℕ) : Set (ℕ → Bool) :=
    if j = k then univ else (mo_cylinder i j ∩ mo_cylinder i k)ᶜ
  have hv (i j k : ℕ) : IsClosed (V i j k) := by
    dsimp [V]
    split
    · exact isClosed_univ
    · exact ((mo_cylinder_open i j).inter (mo_cylinder_open i k)).isClosed_compl
  refine ⟨P, ?_, ?_⟩
  · have e : P = (⋂ i, ⋃ j, mo_cylinder i j) ∩ (⋂ i, ⋂ j, ⋂ k, V i j k) := by
      ext x
      simp only [P, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
      constructor
      · intro h
        refine ⟨fun i => (h i).exists, fun i j k => ?_⟩
        by_cases hjk : j = k
        · simp [V, hjk]
        · simp only [V, if_neg hjk, mem_compl_iff, mem_inter_iff]
          rintro ⟨hj, hk⟩
          obtain ⟨l, hl, H⟩ := h i
          exact hjk ((H j hj).trans (H k hk).symm)
      · rintro ⟨h, H⟩ i
        obtain ⟨j, hj⟩ := h i
        refine ⟨j, hj, fun k hk => ?_⟩
        by_contra hn
        have hbad := H i k j
        simp only [V, if_neg hn, mem_compl_iff, mem_inter_iff] at hbad
        exact hbad ⟨hk, hj⟩
    rw [e]
    exact (IsGδ.iInter (fun i => (isOpen_iUnion (mo_cylinder_open i)).isGδ)).inter
      ((isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (hv i j)))).isGδ)
  · let q : P → ℕ → ℕ := fun x i => (x.property i).exists.choose
    have hq (x : P) (i j : ℕ) : q x i = j ↔ x.val (Nat.pair i j) = true := by
      have ex : ∃ k, x.val (Nat.pair i k) = true := (x.property i).exists
      have h := ex.choose_spec
      constructor
      · rintro rfl
        exact h
      · intro hj
        obtain ⟨k, hk, H⟩ := x.property i
        exact (H _ h).trans (H _ hj).symm
    refine ⟨q, continuous_pi (fun i => ?_), ?_⟩
    · rw [continuous_def]
      intro s hs
      have eq : (fun x : P => q x i) ⁻¹' s =
          ⋃ j ∈ s, Subtype.val ⁻¹' mo_cylinder i j := by
        ext x
        simp only [mem_preimage, mem_iUnion]
        exact ⟨fun h => ⟨q x i, h, (hq x i _).mp rfl⟩,
          fun ⟨j, hj, h⟩ => (hq x i j).mpr h ▸ hj⟩
      rw [eq]
      exact isOpen_iUnion (fun j => isOpen_iUnion (fun _ =>
        (mo_cylinder_open i j).preimage continuous_subtype_val))
    · intro z
      let x : ℕ → Bool := fun n => decide (n.unpair.2 = z n.unpair.1)
      have h (i j : ℕ) : x (Nat.pair i j) = true ↔ j = z i := by
        simp [x]
      have hx : x ∈ P := fun i =>
        ⟨z i, (h i _).mpr rfl, fun j hj => (h i j).mp hj⟩
      refine ⟨⟨x, hx⟩, funext fun i => ?_⟩
      exact (hq ⟨x, hx⟩ i (z i)).mpr ((h i _).mpr rfl)

lemma mo_delta_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : Continuous p) {a : Ordinal.{0}} {s : Set Y}
    (hs : DeltaBorel a s) : DeltaBorel a (p ⁻¹' s) :=
  ⟨mo_preimage hp a hs.1, mo_preimage hp a hs.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_69655.main := by
  classical
  intro X _ _ _ Y _ _ a ha _ h
  obtain ⟨U, hU⟩ := h
  obtain ⟨hU, hu⟩ := hU
  have he : DeltaBorel a (∅ : Set X) :=
    ⟨mo_mono ha.le (mo_one.mpr isOpen_empty),
      mo_mono ha.le (mo_one.mpr (by simp))⟩
  obtain ⟨y₀, _⟩ := hu ∅ he
  let : Nonempty Y := ⟨y₀⟩
  obtain ⟨g, hg, gs⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
  obtain ⟨k, _, hk, ki⟩ :=
    (isClosed_univ : IsClosed (univ : Set X)).exists_nat_bool_injection_of_not_countable
      Set.not_countable_univ
  have ck := hk.isClosedEmbedding ki
  let H := ck.isEmbedding.toHomeomorph
  obtain ⟨P, hP, q, hq, qs⟩ := mo_baire_cantor
  let d : Set P := (fun x : P => (g (q x), k x.val)) ⁻¹' Uᶜ
  have hd : DeltaBorel a d := by
    refine mo_delta_preimage ((hg.comp hq).prodMk (hk.comp continuous_subtype_val)) ?_
    exact ⟨hU.2, by simpa only [compl_compl] using hU.1⟩
  obtain ⟨t, ht, et⟩ := mo_extend ha (mo_gdelta_compl ha hP) hd
  have hr : DeltaBorel a (H.symm ⁻¹' t) := mo_delta_preimage H.symm.continuous ht
  obtain ⟨s, hs, es⟩ := mo_extend ha (mo_gdelta_compl ha ck.isClosed_range.isGδ) hr
  obtain ⟨y, hy⟩ := hu s hs
  obtain ⟨x, hx⟩ := (gs.comp qs) y
  have hkx : k x.val ∈ s ↔ x ∈ d := by
    have e₁ : H x.val ∈ (Subtype.val ⁻¹' s : Set (range k)) ↔
        H x.val ∈ H.symm ⁻¹' t := by rw [es]
    have e₂ : x ∈ Subtype.val ⁻¹' t ↔ x ∈ d := by rw [et]
    exact (show k x.val ∈ s ↔ x.val ∈ t from by
      change k x.val ∈ s ↔ H.symm (H x.val) ∈ t at e₁
      simpa only [Homeomorph.symm_apply_apply] using e₁).trans e₂
  have hn : x ∈ d ↔ (y, k x.val) ∉ U := by
    change (g (q x), k x.val) ∉ U ↔ (y, k x.val) ∉ U
    rw [show g (q x) = y from hx]
  have hm : k x.val ∈ s ↔ (y, k x.val) ∈ U := by
    change k x.val ∈ s ↔ k x.val ∈ {z | (y, z) ∈ U}
    rw [hy]
  tauto
