import OMAStatements.S_mo_145135

open Set
open OMA.S_mo_145135
universe u
namespace Counter145135

abbrev W := (Ordinal.omega 1 : Ordinal.{u}).ToType

lemma w_order : OmegaOneOrder W.{u} := by
  constructor
  · rw [← not_countable_iff, ← Cardinal.mk_le_aleph0_iff]
    simp [Ordinal.card_omega, Cardinal.aleph0_lt_aleph_one.not_ge]
  · intro a
    have h := Cardinal.mk_Iio_lt a (by simp)
    change Countable (Iio a)
    rw [← Cardinal.mk_le_aleph0_iff]
    simpa [Ordinal.card_omega] using h

lemma ic_count {X : Type u} [LinearOrder X] (h : OmegaOneOrder X) (x : X) : (Iic x).Countable := by
  rw [← Iio_union_right]
  exact (h.2 x).union (countable_singleton x)

lemma strict_bound {X : Type u} [LinearOrder X] (h : OmegaOneOrder X)
    {s : Set X} (hs : s.Countable) : ∃ a, s ⊆ Iio a := by
  classical
  by_contra hn
  have he : (⋃ x : s, Iic x.val) = (univ : Set X) := by
    apply eq_univ_of_forall
    intro a
    by_contra ha
    apply hn
    refine ⟨a, fun x hx => lt_of_not_ge ?_⟩
    exact fun hh => ha (mem_iUnion.2 ⟨⟨x,hx⟩, hh⟩)
  have hs' : Countable s := hs
  apply not_countable_iff.mpr h.1
  rw [← countable_univ_iff, ← he]
  exact countable_iUnion fun x => ic_count h x.val

lemma finite_global {X : Type u} [LinearOrder X] (h : OmegaOneOrder X) {s : Set X}
    (hs : ∀ a : X, (s ∩ Iio a).Finite) : s.Finite := by
  by_contra hn
  obtain ⟨t, hts, hct, hit⟩ := Set.Infinite.exists_subset_countable_infinite hn
  obtain ⟨a, ha⟩ := strict_bound h hct
  exact hit ((hs a).subset (subset_inter hts ha))

section
variable {X : Type u}

def dd (s : Set X) (f g : X → ℕ) : Set X := {x | x ∈ s ∧ f x ≠ g x}
def ff (s : Set X) (f : X → ℕ) (k : ℕ) : Set X := {x | x ∈ s ∧ f x = k}

lemma dd_sym (s : Set X) (f g : X → ℕ) : dd s f g = dd s g f := by
  ext x
  simp [dd, ne_comm]

lemma ff_le {s : Set X} {f : X → ℕ} (h : ∀ k, (ff s f k).Finite) (k : ℕ) :
    {x | x ∈ s ∧ f x ≤ k}.Finite := by
  apply ((finite_Iic k).biUnion (fun j _ => h j)).subset
  intro x hx
  exact mem_iUnion₂.2 ⟨f x, hx.2, hx.1, rfl⟩

lemma glue (s : ℕ → Set X) (f : ℕ → X → ℕ)
    (hf : ∀ n k, (ff (s n) (f n) k).Finite)
    (hc : ∀ n m, (dd (s n ∩ s m) (f n) (f m)).Finite) :
    ∃ g : X → ℕ, (∀ k, (ff (⋃ n, s n) g k).Finite) ∧
      ∀ m, (dd (s m) g (f m)).Finite := by
  classical
  let i (x : X) (hx : ∃ n, x ∈ s n) := Nat.find hx
  let g (x : X) := if hx : ∃ n, x ∈ s n then max (i x hx) (f (i x hx) x) else 0
  refine ⟨g, ?_, ?_⟩
  · intro k
    apply ((finite_Iic k).biUnion (fun n _ => ff_le (hf n) k)).subset
    intro x hx
    have h : ∃ n, x ∈ s n := mem_iUnion.1 hx.1
    have e : max (i x h) (f (i x h) x) = k := by simpa [g, h] using hx.2
    exact mem_iUnion₂.2 ⟨i x h, (le_max_left _ _).trans_eq e, Nat.find_spec h,
      (le_max_right _ _).trans_eq e⟩
  · intro m
    apply ((finite_Iic m).biUnion (fun n _ => (ff_le (hf n) n).union (hc n m))).subset
    intro x hx
    have h : ∃ n, x ∈ s n := ⟨m, hx.1⟩
    have hi : x ∈ s (i x h) := Nat.find_spec h
    refine mem_iUnion₂.2 ⟨i x h, Nat.find_min' h hx.1, ?_⟩
    by_cases hl : f (i x h) x ≤ i x h
    · exact Or.inl ⟨hi, hl⟩
    · have he : g x = f (i x h) x := by simp [g, h, max_eq_right (le_of_not_ge hl)]
      exact Or.inr ⟨⟨hi,hx.1⟩, he ▸ hx.2⟩

variable [LinearOrder X]

lemma glueBelow (a : X) (ha : (Iio a).Countable) (f : Iio a → X → ℕ)
    (hf : ∀ b k, (ff (Iic b.val) (f b) k).Finite)
    (hc : ∀ b c, (dd (Iic b.val ∩ Iic c.val) (f b) (f c)).Finite) :
    ∃ g : X → ℕ, (∀ k, (ff (Iic a) g k).Finite) ∧
      ∀ b, (dd (Iic b.val) g (f b)).Finite := by
  classical
  let hcount : Countable (Iio a) := ha
  by_cases hh : Nonempty (Iio a)
  · obtain ⟨q, hq⟩ := exists_surjective_nat (Iio a)
    obtain ⟨g, hg, hd⟩ := glue (fun n => Iic (q n).val) (f ∘ q)
      (fun n => hf (q n)) (fun n m => hc (q n) (q m))
    refine ⟨g, fun k => ((hg k).union (finite_singleton a)).subset ?_, ?_⟩
    · intro x hx
      rcases lt_or_eq_of_le hx.1 with hl | he
      · obtain ⟨n, hn⟩ := hq ⟨x, hl⟩
        exact Or.inl ⟨mem_iUnion.2 ⟨n, by rw [hn]; exact le_rfl⟩, hx.2⟩
      · exact Or.inr he
    · intro b
      obtain ⟨n, rfl⟩ := hq b
      exact hd n
  · refine ⟨fun _ => 0, fun k => (finite_singleton a).subset ?_, fun b => (hh ⟨b⟩).elim⟩
    intro x hx
    exact (lt_or_eq_of_le hx.1).resolve_left (fun h => hh ⟨⟨x,h⟩⟩)

lemma seq_exists [WellFoundedLT X] (h : OmegaOneOrder X) :
    ∃ f : X → X → ℕ, (∀ a k, (ff (Iic a) (f a) k).Finite) ∧
      ∀ a b, b < a → (dd (Iic b) (f a) (f b)).Finite := by
  classical
  let P (a : X) (f : Iio a → X → ℕ) (g : X → ℕ) :=
    (∀ k, (ff (Iic a) g k).Finite) ∧ ∀ b, (dd (Iic b.val) g (f b)).Finite
  let step (a : X) (f : ∀ b < a, X → ℕ) : X → ℕ :=
    if he : ∃ g, P a (fun b => f b.val b.property) g then he.choose else fun _ => 0
  let F : X → X → ℕ := wellFounded_lt.fix step
  have hF : ∀ a, P a (fun b => F b.val) (F a) := by
    intro a
    apply wellFounded_lt.induction a
    intro a ih
    have he : ∃ g, P a (fun b => F b.val) g := by
      apply glueBelow a (h.2 a)
      · exact fun b => (ih b.val (mem_Iio.mp b.property)).1
      · intro b c
        rcases lt_trichotomy b.val c.val with hbc | he | hcb
        · rw [inter_eq_left.mpr (Iic_subset_Iic.mpr hbc.le), dd_sym]
          exact (ih c.val (mem_Iio.mp c.property)).2 ⟨b.val, hbc⟩
        · rw [he]
          simp [dd]
        · rw [inter_eq_right.mpr (Iic_subset_Iic.mpr hcb.le)]
          exact (ih b.val (mem_Iio.mp b.property)).2 ⟨c.val, hcb⟩
    have eq : F a = step a (fun b _ => F b) := wellFounded_lt.fix_eq step a
    rw [eq]
    simpa only [step, dif_pos he] using he.choose_spec
  exact ⟨F, fun a => (hF a).1, fun a b hab => (hF a).2 ⟨b,hab⟩⟩

lemma no_global (h : OmegaOneOrder X) (f : X → X → ℕ)
    (hf : ∀ a k, (ff (Iic a) (f a) k).Finite)
    (g : X → ℕ) (hg : ∀ a, (dd (Iio a) g (f a)).Finite) : False := by
  apply not_countable_iff.mpr h.1
  apply Set.Countable.of_preimage_singleton (f := g)
  intro k
  apply Finite.countable
  apply finite_global h
  intro a
  apply ((hf a k).union (hg a)).subset
  intro x hx
  have he : g x = k := hx.1
  by_cases hh : g x = f a x
  · exact Or.inl ⟨le_of_lt hx.2, hh.symm.trans he⟩
  · exact Or.inr ⟨hx.2, hh⟩
end

section
variable {Y : Type u}

def fd (s a b : Set Y) : Set Y := {x | x ∈ s ∧ ¬ (x ∈ a ↔ x ∈ b)}

lemma fd_diff (s a b : Set Y) : fd s a b = Diff a b ∩ s := by
  classical
  ext x
  simp only [fd, Diff, mem_ofPred_eq, mem_inter_iff, mem_union, mem_sdiff]
  tauto

lemma fd_sym (s a b : Set Y) : fd s a b = fd s b a := by
  ext x
  simp only [fd, mem_ofPred_eq]
  tauto

lemma fd_swap {s a b : Set Y} (h : (fd s a b).Finite) : (fd s b a).Finite := by
  rwa [fd_sym]

lemma fd_mono {s t a b : Set Y} (h : (fd t a b).Finite) (hs : s ⊆ t) : (fd s a b).Finite :=
  h.subset fun _ hx => ⟨hs hx.1, hx.2⟩

lemma fd_trans {s a b c : Set Y} (hab : (fd s a b).Finite) (hbc : (fd s b c).Finite) :
    (fd s a c).Finite := by
  classical
  apply (hab.union hbc).subset
  intro x hx
  have h₁ := hx.1
  have h₂ := hx.2
  change (_ ∧ ¬ (_ ↔ _)) ∨ (_ ∧ ¬ (_ ↔ _))
  tauto

lemma fd_clip (s a b : Set Y) : fd s (a ∩ s) b = fd s a b := by
  ext x
  simp only [fd, mem_ofPred_eq, mem_inter_iff]
  tauto

lemma ideal_countable : PIdeal {s : Set Y | s.Countable} := by
  refine ⟨fun _ h => h, fun _ h => h.countable, fun a b h hs => Set.Countable.mono h hs,
    fun a ha b hb => Set.Countable.union ha hb, ?_⟩
  intro s hs
  exact ⟨⋃ n, s n, countable_iUnion hs, fun n => finite_empty.subset (by
    intro x hx
    exact hx.2 (mem_iUnion.2 ⟨n,hx.1⟩))⟩

variable [LinearOrder Y]

def bt (B : Y → Set Y) : Set (Node Y) :=
  {n | n.2 ⊆ Iio n.1 ∧ (fd (Iio n.1) n.2 (B n.1)).Finite}

lemma fd_base {B : Y → Set Y}
    (hC : ∀ a b, a ≤ b → (fd (Iio a) (B a) (B b)).Finite) (a b : Y) :
    (fd (Iio a ∩ Iio b) (B a) (B b)).Finite := by
  rcases le_total a b with h | h
  · exact fd_mono (hC _ _ h) inter_subset_left
  · exact fd_mono (fd_swap (hC _ _ h)) inter_subset_right

lemma bt_tree (B : Y → Set Y) (hB : ∀ a, B a ⊆ Iio a)
    (hC : ∀ a b, a ≤ b → (fd (Iio a) (B a) (B b)).Finite) :
    OMA.S_mo_145135.BinaryTree (bt B) := by
  refine ⟨fun n hn => hn.1, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨B a, hB a, by simp [fd]⟩
  · intro m hm n hn
    refine ⟨hn.2 ▸ inter_subset_right, ?_⟩
    rw [hn.2, fd_clip]
    exact fd_trans (fd_mono hm.2 (Iio_subset_Iio hn.1)) (fd_swap (hC _ _ hn.1))
  · intro m hm n hn
    rw [← fd_diff]
    exact fd_trans (fd_mono hm.2 inter_subset_left)
      (fd_trans (fd_base hC _ _) (fd_mono (fd_swap hn.2) inter_subset_right))
  · intro a s t hs ht hd
    refine ⟨ht, fd_trans ?_ hs.2⟩
    rw [fd_sym, fd_diff]
    exact hd.subset inter_subset_left

lemma no_handbook (hY : OmegaOneOrder Y) (B : Y → Set Y)
    (hC : ∀ a b, a ≤ b → (fd (Iio a) (B a) (B b)).Finite)
    (hn : ¬ HasBranch (bt B)) : ¬ HandbookClaim.{u} := by
  classical
  intro H
  let J : Set (Set Y) := {s | s.Countable}
  choose q hq using (fun a : J => strict_bound hY (show (a : Set Y).Countable from a.property))
  let f (a : J) (x : (a : Set Y)) : ℕ := if x.val ∈ B (q a) then 1 else 0
  have hf : Coherent f := by
    intro a b
    apply (fd_base hC (q a) (q b)).subset
    rintro x ⟨ha, hb, he⟩
    refine ⟨⟨hq a ha, hq b hb⟩, ?_⟩
    intro hh
    exact he (by simp only [f, hh])
  rcases H Y J ideal_countable f hf with ⟨D, hD, hfin⟩ | ⟨g, hg⟩
  · obtain ⟨s, hsub, hcount, hinf⟩ := Set.Infinite.exists_subset_countable_infinite
      (show D.Infinite from fun h => hD h.countable)
    let a : J := ⟨s, hcount⟩
    apply hinf
    apply ((hfin a 0).union (hfin a 1)).subset
    intro x hx
    by_cases hh : x ∈ B (q a)
    · exact Or.inr ⟨hsub hx, hx, by simp [f, hh]⟩
    · exact Or.inl ⟨hsub hx, hx, by simp [f, hh]⟩
  · apply hn
    let b : Set Y := {x | g x = 1}
    refine ⟨b, fun a => ⟨inter_subset_right, ?_⟩⟩
    rw [fd_clip]
    let s : J := ⟨Iio a, hY.2 a⟩
    have hle : a ≤ q s := le_of_not_gt fun hlt =>
      lt_irrefl _ (mem_Iio.mp (hq s (mem_Iio.mpr hlt)))
    apply ((hg s).union (hC _ _ hle)).subset
    intro x hx
    by_cases he : g x = f s ⟨x,hx.1⟩
    · right
      refine ⟨hx.1, ?_⟩
      intro hc
      apply hx.2
      have eq : x ∈ b ↔ x ∈ B (q s) := by simp [b, he, f]
      exact eq.trans hc.symm
    · exact Or.inl ⟨hx.1, he⟩
end

abbrev L (X : Type u) := Lex (X × ℕ)
def p {X : Type u} (a : X) (n : ℕ) : L X := toLex (a,n)

lemma p_lt {X : Type u} [LinearOrder X] (a b : X) (n m : ℕ) :
    p a n < p b m ↔ a < b ∨ a = b ∧ n < m := Prod.Lex.lt_iff

lemma l_order {X : Type u} [LinearOrder X] (h : OmegaOneOrder X) :
    OmegaOneOrder (L X) := by
  constructor
  · have hu : Uncountable X := h.1
    have hp : Function.Injective (fun a : X => p a 0) :=
      fun _ _ eq => congrArg (fun q => (ofLex q).1) eq
    exact hp.uncountable
  · intro a
    apply (((ic_count h (ofLex a).1).prod (countable_univ : (univ : Set ℕ).Countable)).image toLex).mono
    intro x hx
    refine ⟨ofLex x, ⟨?_, trivial⟩, rfl⟩
    exact ((p_lt _ _ _ _).mp hx).elim le_of_lt (fun he => he.1.le)

section
variable {X : Type u} [LinearOrder X]

def bs (f : X → X → ℕ) (a : L X) : Set (L X) :=
  {z | z < a ∧ (ofLex z).2 = f (ofLex a).1 (ofLex z).1 + 1}

lemma bs_coh (f : X → X → ℕ) (hc : ∀ a b, b < a → (dd (Iic b) (f a) (f b)).Finite)
    (a b : L X) (hab : a ≤ b) : (fd (Iio a) (bs f a) (bs f b)).Finite := by
  classical
  let x := (ofLex a).1
  let y := (ofLex b).1
  have hxy : x ≤ y := le_of_not_gt fun h => not_lt_of_ge hab ((p_lt _ _ _ _).2 (Or.inl h))
  have hh : (dd (Iic x) (f y) (f x)).Finite := by
    rcases lt_or_eq_of_le hxy with h | h
    · exact hc _ _ h
    · rw [← h]
      simp [dd]
  apply ((hh.image (fun z => p z (f x z + 1))).union
      (hh.image (fun z => p z (f y z + 1)))).subset
  intro z hz
  have hza : z < a := hz.1
  have hzb : z < b := hza.trans_le hab
  have hn : ¬ ((ofLex z).2 = f x (ofLex z).1 + 1 ↔ (ofLex z).2 = f y (ofLex z).1 + 1) := by
    simpa [bs, hza, hzb, x, y] using hz.2
  have hd : (ofLex z).1 ∈ dd (Iic x) (f y) (f x) := by
    refine ⟨((p_lt _ _ _ _).1 hza).elim le_of_lt (fun h => h.1.le), ?_⟩
    intro he
    exact hn (by rw [he])
  by_cases he : (ofLex z).2 = f x (ofLex z).1 + 1
  · exact Or.inl ⟨_, hd, by simp [p, ← he]⟩
  · have he' : (ofLex z).2 = f y (ofLex z).1 + 1 := by tauto
    exact Or.inr ⟨_, hd, by simp [p, ← he']⟩

lemma branch_decode (f : X → X → ℕ) (b : Set (L X))
    (hb : ∀ a : X, (fd (Iio (p a 0)) b (bs f (p a 0))).Finite) :
    ∃ g : X → ℕ, ∀ a, (dd (Iio a) g (f a)).Finite := by
  classical
  let g (x : X) := if h : ∃! n : ℕ, p x (n+1) ∈ b then h.choose else 0
  refine ⟨g, fun a => ((hb a).image (fun z => (ofLex z).1)).subset ?_⟩
  intro x hx
  have hxa : x < a := hx.1
  by_contra hn
  have hmem (n : ℕ) : p x (n+1) ∈ b ↔ n = f a x := by
    have hl : p x (n+1) < p a 0 := (p_lt _ _ _ _).2 (Or.inl hxa)
    have he : p x (n+1) ∈ b ↔ p x (n+1) ∈ bs f (p a 0) := by
      by_contra hh
      exact hn ⟨p x (n+1), ⟨hl, hh⟩, rfl⟩
    rw [he]
    change (_ ∧ n + 1 = f a x + 1) ↔ _
    simp [hl]
  have hu : ∃! n : ℕ, p x (n+1) ∈ b := ⟨f a x, (hmem _).2 rfl, fun n h => (hmem n).1 h⟩
  apply hx.2
  simp only [g, dif_pos hu]
  exact (hmem _).1 hu.choose_spec.1

def marked (f : X → X → ℕ) (a : X) : Node (L X) :=
  (p a 1, insert (p a 0) (bs f (p a 1)))

lemma no_suslin (h : OmegaOneOrder X) (f : X → X → ℕ) : ¬ Suslin (bt (bs f)) := by
  classical
  intro hs
  have hmem : ∀ a, marked f a ∈ bt (bs f) := by
    intro a
    refine ⟨?_, (finite_singleton (p a 0)).subset ?_⟩
    · intro z hz
      rcases (mem_insert_iff.mp hz) with rfl | hz
      · exact (p_lt _ _ _ _).2 (Or.inr ⟨rfl, Nat.zero_lt_one⟩)
      · exact hz.1
    · intro z hz
      by_contra hn
      apply hz.2
      change z ∈ insert (p a 0) (bs f (p a 1)) ↔ z ∈ bs f (p a 1)
      have hh : z ≠ p a 0 := fun he => hn (mem_singleton_iff.mpr he)
      simp [hh]
  let A := range (marked f)
  have hA : A.Countable := hs.2 A (range_subset_iff.mpr hmem) (by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hne he
    have hab : b < a := by
      have hneq : b ≠ a := fun e => hne (by rw [e])
      apply lt_of_le_of_ne _ hneq
      exact le_of_not_gt fun hh => not_lt_of_ge he.1 ((p_lt _ _ _ _).2 (Or.inl hh))
    have hp : p b 0 ∈ (marked f b).2 := mem_insert _ _
    have hm : p b 0 ∈ (marked f a).2 := by rw [he.2] at hp; exact hp.1
    change p b 0 ∈ insert (p a 0) (bs f (p a 1)) at hm
    rcases mem_insert_iff.mp hm with heq | hm
    · exact hab.ne (congrArg (fun z => (ofLex z).1) heq)
    · exact Nat.zero_ne_add_one _ hm.2)
  have hc : Countable A := hA
  apply not_countable_iff.mpr h.1
  apply Function.Injective.countable (f := fun a : X => (⟨marked f a, mem_range_self a⟩ : A))
  intro a b he
  exact congrArg (fun z : A => (ofLex z.val.1).1) he
end

lemma conclusion : ¬ HandbookClaim.{u} ∧ ¬ BranchClaim.{u} ∧ ¬ SuslinClaim.{u} := by
  obtain ⟨f, hf, hc⟩ := seq_exists w_order.{u}
  have hL := l_order w_order.{u}
  have hT := bt_tree (bs f) (fun _ _ hz => hz.1) (bs_coh f hc)
  have hN : ¬ HasBranch (bt (bs f)) := by
    rintro ⟨b, hb⟩
    have he (a : W.{u}) := (hb (p a 0)).2
    simp only [fd_clip] at he
    obtain ⟨g, hg⟩ := branch_decode f b he
    exact no_global w_order f hf g hg
  exact ⟨no_handbook hL _ (bs_coh f hc) hN,
    fun H => hN (H _ hL _ hT), fun H => (H _ hL _ hT).elim (no_suslin w_order f) hN⟩
end Counter145135

theorem OMA.solution : type_of% @OMA.S_mo_145135.main := by
  obtain ⟨hH, hB, hS⟩ := Counter145135.conclusion
  exact ⟨fun _ => hH, fun _ => hB, hS⟩
