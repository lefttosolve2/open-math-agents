import OMAStatements.S_mo_145135

open OMA.S_mo_145135 Set Cardinal Function Prod.Lex
open scoped Cardinal

namespace OMA.P_mo_145135

universe u

abbrev A := (Cardinal.aleph (1 : Ordinal.{u})).ord.ToType
abbrev X := A.{u} ×ₗ ℕ

instance : Uncountable A.{u} := by
  rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_ord_toType]
  exact Cardinal.aleph0_lt_aleph_one

theorem initial (a : A) : (Iio a).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply Cardinal.lt_aleph_one_iff.mp
  exact Cardinal.mk_Iio_toType_ord_lt a

theorem initialClosed (a : A) : (Iic a).Countable :=
  ((initial a).union (countable_singleton a)).mono (by
    intro x hx
    exact (lt_or_eq_of_le (mem_Iic.mp hx)).imp mem_Iio.mpr mem_singleton_iff.mpr)

theorem bound (s : Set A) (hs : s.Countable) : ∃ a : A, ∀ x ∈ s, x < a := by
  classical
  by_contra! h
  letI : Countable s := hs.to_subtype
  have hc := countable_iUnion (fun a : s => initialClosed a.1)
  apply not_countable_univ (α := A)
  exact hc.mono (fun x _ => by
    obtain ⟨a, ha, hxa⟩ := h x
    exact mem_iUnion.2 ⟨⟨a, ha⟩, hxa⟩)

theorem locallyFinite (s : Set A) (hs : ∀ a : A, (s ∩ Iio a).Finite) : s.Finite := by
  by_contra h
  obtain ⟨t, hts, htc, hti⟩ := Infinite.exists_subset_countable_infinite h
  obtain ⟨a, ha⟩ := bound t htc
  exact hti ((hs a).subset (fun x hx => ⟨hts hx, ha x hx⟩))

noncomputable def enum (a : A) : ℕ → A :=
  ((initialClosed a).exists_eq_range ⟨a, mem_Iic.mpr le_rfl⟩).choose

theorem enum_range (a : A) : Iic a = range (enum a) :=
  ((initialClosed a).exists_eq_range ⟨a, mem_Iic.mpr le_rfl⟩).choose_spec

theorem enum_exists {a x : A} (hx : x < a) :
    ∃ n, x ≤ enum a n ∧ enum a n < a := by
  have h : x ∈ Iic a := hx.le
  rw [enum_range] at h
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, le_rfl, hx⟩

noncomputable def layer {a x : A} (hx : x < a) : ℕ := by
  classical
  exact Nat.find (enum_exists hx)

theorem layer_spec {a x : A} (hx : x < a) :
    x ≤ enum a (layer hx) ∧ enum a (layer hx) < a := by
  classical
  exact Nat.find_spec (enum_exists hx)

theorem layer_le {a x : A} (hx : x < a) {n : ℕ}
    (hn : x ≤ enum a n ∧ enum a n < a) : layer hx ≤ n := by
  classical
  exact Nat.find_min' (enum_exists hx) hn

noncomputable def e : A.{u} → A.{u} → ℕ :=
  wellFounded_lt.fix fun a prev x => by
    classical
    exact if h : x < a then max (layer h) (prev _ (layer_spec h).2 x) else 0

theorem e_eq {a x : A} (hx : x < a) :
    e a x = max (layer hx) (e (enum a (layer hx)) x) := by
  classical
  unfold e
  rw [WellFounded.fix_eq, dif_pos hx]

theorem e_fibers (a : A) : ∀ k : ℕ, {x | x < a ∧ e a x ≤ k}.Finite := by
  induction a using (wellFounded_lt (α := A)).induction with
  | h a ih =>
    intro k
    classical
    refine ((finite_le_nat k).biUnion (t := fun n =>
      if enum a n < a then {x | x < enum a n ∧ e (enum a n) x ≤ k} ∪ {enum a n}
      else ∅) (fun n _ => ?_)).subset ?_
    · split_ifs with h
      · exact (ih _ h k).union (finite_singleton _)
      · exact finite_empty
    · rintro x ⟨hx, hk⟩
      rw [e_eq hx, max_le_iff] at hk
      obtain ⟨hl, ha⟩ := layer_spec hx
      apply mem_iUnion₂.2
      refine ⟨layer hx, hk.1, ?_⟩
      rw [if_pos ha]
      exact (lt_or_eq_of_le hl).imp (fun h => ⟨h, hk.2⟩) (fun h => h)

theorem e_coherent (a : A) : ∀ b : A, b < a → {x | x < b ∧ e a x ≠ e b x}.Finite := by
  induction a using (wellFounded_lt (α := A)).induction with
  | h a ih =>
    intro b hb
    classical
    have hm : b ∈ Iic a := hb.le
    rw [enum_range] at hm
    obtain ⟨m, hm⟩ := hm
    have hd : ∀ c < a, {x | x < b ∧ x < c ∧ e c x ≠ e b x}.Finite := by
      intro c hc
      rcases lt_trichotomy c b with h | rfl | h
      · exact (ih b hb c h).subset (fun x hx => ⟨hx.2.1, hx.2.2.symm⟩)
      · simpa
      · exact (ih c hc b h).subset (fun x hx => ⟨hx.1, hx.2.2⟩)
    refine ((finite_le_nat m).biUnion (t := fun n =>
      if enum a n < a then
        ({x | x < b ∧ x < enum a n ∧ e (enum a n) x ≠ e b x} ∪
          {x | x < enum a n ∧ e (enum a n) x ≤ m}) ∪ {enum a n}
      else ∅) (fun n _ => ?_)).subset ?_
    · split_ifs with h
      · exact ((hd _ h).union (e_fibers _ m)).union (finite_singleton _)
      · exact finite_empty
    · rintro x ⟨hx, hne⟩
      have hxa := hx.trans hb
      have hn := layer_le hxa ⟨hm ▸ hx.le, hm ▸ hb⟩
      obtain ⟨hl, ha⟩ := layer_spec hxa
      refine mem_iUnion₂.2 ⟨layer hxa, hn, ?_⟩
      rw [if_pos ha]
      rcases lt_or_eq_of_le hl with hlt | heq
      · by_cases he : e (enum a (layer hxa)) x = e b x
        ·
          exact Or.inl (Or.inr ⟨hlt, by rw [e_eq hxa, ← he] at hne; omega⟩)
        · exact Or.inl (Or.inl ⟨hx, hlt, he⟩)
      · exact Or.inr heq

def Near {Y : Type*} (c s t : Set Y) : Prop := (Diff s t ∩ c).Finite

theorem near_refl {Y : Type*} (c s : Set Y) : Near c s s := by
  simp [Near, Diff]

theorem near_symm {Y : Type*} {c s t : Set Y} (h : Near c s t) : Near c t s := by
  simpa [Near, Diff, union_comm] using h

theorem near_trans {Y : Type*} {c s t r : Set Y}
    (h : Near c s t) (h' : Near c t r) : Near c s r :=
  (h.union h').subset (by simp only [subset_def, Diff, mem_union, mem_sdiff, mem_inter_iff]; tauto)

theorem near_mono {Y : Type*} {c d s t : Set Y}
    (h : Near d s t) (hc : c ⊆ d) : Near c s t :=
  h.subset (fun _ hx => ⟨hx.1, hc hx.2⟩)

theorem near_cut {Y : Type*} {c d s : Set Y} (h : c ⊆ d) : Near c (s ∩ d) s :=
  finite_empty.subset (by simp only [subset_def, Diff, mem_union, mem_sdiff, mem_inter_iff,
    mem_empty_iff_false] ; intro x hx; have hd : x ∈ c → x ∈ d := fun hx => h hx; tauto)

def R (a : A) : Set X := {p | (ofLex p).1 < a}
def G (a : A) : Set X := {p | (ofLex p).2 = e a (ofLex p).1}

theorem graph_near (a b : A) : Near (R a ∩ R b) (G a) (G b) := by
  have h : {x | x < a ∧ x < b ∧ e a x ≠ e b x}.Finite := by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact (e_coherent b a hab).subset (fun x hx => ⟨hx.1, hx.2.2.symm⟩)
    · simp
    · exact (e_coherent a b hab).subset (fun x hx => ⟨hx.2.1, hx.2.2⟩)
  refine ((h.image (fun x => toLex (x, e a x))).union
    (h.image (fun x => toLex (x, e b x)))).subset ?_
  intro p hp
  rcases Prod.exists.mp (show ∃ x : A × ℕ, toLex x = p from ⟨ofLex p, rfl⟩) with ⟨x, k, rfl⟩
  obtain ⟨hd, hxa, hxb⟩ := hp
  change (k = e a x ∧ k ≠ e b x) ∨ (k = e b x ∧ k ≠ e a x) at hd
  rcases hd with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
  · exact Or.inl ⟨x, ⟨hxa, hxb, hne⟩, rfl⟩
  · exact Or.inr ⟨x, ⟨hxa, hxb, hne.symm⟩, rfl⟩

theorem cut_subset {p : X} {a : A} (h : (ofLex p).1 < a) : Iio p ⊆ R a :=
  fun _ hx => ((Prod.Lex.lt_iff.mp (mem_Iio.mp hx)).elim
    (fun hlt => hlt.le) (fun he => he.1.le)).trans_lt h

theorem above (a : A) : ∃ b : A, a < b := by
  obtain ⟨b, hb⟩ := bound {a} (countable_singleton _)
  exact ⟨b, hb a (mem_singleton _)⟩

theorem graph_column (a : A) (k : ℕ) :
    (G a ∩ R a ∩ {p | (ofLex p).2 = k}).Finite := by
  refine ((e_fibers a k).image (fun x => toLex (x,k))).subset ?_
  rintro p ⟨⟨hg, hr⟩, hk⟩
  exact ⟨(ofLex p).1, ⟨hr, (hg.symm.trans hk).le⟩, by
    change toLex ((ofLex p).1, k) = p
    rw [← show (ofLex p).2 = k from hk]
    exact toLex_ofLex p⟩

theorem impossible (b : Set X) (h : ∀ a : A, Near (R a) b (G a)) : False := by
  let col (k : ℕ) : Set A := {x | toLex (x,k) ∈ b}
  have hc (k : ℕ) : (col k).Finite := by
    apply locallyFinite
    intro a
    refine (((h a).union (graph_column a k)).image (fun p => (ofLex p).1)).subset ?_
    rintro x ⟨hx, ha⟩
    refine ⟨toLex (x,k), ?_, rfl⟩
    by_cases hg : toLex (x,k) ∈ G a
    · exact Or.inr ⟨⟨hg, ha⟩, rfl⟩
    · exact Or.inl ⟨Or.inl ⟨hx, hg⟩, ha⟩
  let rows := ⋃ k, col k
  have hrows : rows.Countable := countable_iUnion (fun k => (hc k).countable)
  have hmiss : rowsᶜ.Finite := by
    apply locallyFinite
    intro a
    refine ((h a).image (fun p => (ofLex p).1)).subset ?_
    rintro x ⟨hx, ha⟩
    exact ⟨toLex (x, e a x), ⟨Or.inr ⟨rfl,
      fun hb => hx (mem_iUnion.2 ⟨e a x, hb⟩)⟩, ha⟩, rfl⟩
  apply not_countable_univ (α := A)
  simpa using hrows.union hmiss.countable

def T : Set (Node X) :=
  {p | p.2 ⊆ Iio p.1 ∧ ∀ a : A, (ofLex p.1).1 < a → Near (Iio p.1) p.2 (G a)}

theorem tree : OMA.S_mo_145135.BinaryTree T := by
  refine ⟨fun n hn => hn.1, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨b, hb⟩ := above (ofLex p).1
    refine ⟨G b ∩ Iio p, inter_subset_right, fun a ha => ?_⟩
    exact near_trans (near_cut Subset.rfl)
      (near_mono (graph_near b a) (fun _ hx => ⟨cut_subset hb hx, cut_subset ha hx⟩))
  · rintro m hm n ⟨hle, heq⟩
    have hsub : Iio n.1 ⊆ Iio m.1 := Iio_subset_Iio hle
    refine ⟨heq ▸ inter_subset_right, fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := above (ofLex m.1).1
    have hn : (ofLex n.1).1 < b :=
      ((Prod.Lex.le_iff.mp hle).elim (fun ht => ht.le) (fun he => he.1.le)).trans_lt hb
    rw [heq]
    exact near_trans (near_cut Subset.rfl) (near_trans
      (near_mono (hm.2 b hb) hsub)
      (near_mono (graph_near b a) (fun _ hx => ⟨cut_subset hn hx, cut_subset ha hx⟩)))
  · intro m hm n hn
    obtain ⟨b, hb⟩ := above (max (ofLex m.1).1 (ofLex n.1).1)
    rw [max_lt_iff] at hb
    exact near_trans (near_mono (hm.2 b hb.1) inter_subset_left)
      (near_symm (near_mono (hn.2 b hb.2) inter_subset_right))
  · intro p s t hs ht hd
    exact ⟨ht, fun a ha => near_trans (near_symm (hd.inter_of_left _)) (hs.2 a ha)⟩

theorem R_cut (a : A) : Iio (toLex (a, (0 : ℕ))) = R a := by
  ext p
  simp [R, Prod.Lex.lt_iff]

theorem branchless : ¬ HasBranch T := by
  rintro ⟨b, hb⟩
  apply impossible b
  intro a
  obtain ⟨c, hc⟩ := above a
  have h := (hb (toLex (a,0))).2 c hc
  rw [R_cut] at h
  exact near_trans (near_symm (near_cut Subset.rfl))
    (near_trans h (near_mono (graph_near c a) (fun _ hx => ⟨hx.trans hc, hx⟩)))

theorem initialX (p : X) : (Iio p).Countable :=
  ((initialClosed (ofLex p).1).prod (countable_univ (α := ℕ))).mono (fun q hq => by
    refine ⟨?_, trivial⟩
    exact (Prod.Lex.lt_iff.mp (mem_Iio.mp hq)).elim
      (fun h => mem_Iic.mpr h.le) (fun h => mem_Iic.mpr h.1.le))

instance : Uncountable X.{u} :=
  (show Injective (fun a : A => toLex (a, (0 : ℕ))) from
    fun a b h => congrArg (fun p : X => (ofLex p).1) h).uncountable

theorem notBranch : ¬ BranchClaim.{u} :=
  fun h => branchless (h X ⟨inferInstance, initialX⟩ T tree)

noncomputable def marker (a : A) : Node X :=
  let p := toLex (a, (1 : ℕ))
  let c := (above a).choose
  (p, insert (toLex (a,0)) ((G c ∩ Iio p) \ {q | (ofLex q).2 = 0}))

theorem marker_column (a : A) (p : X) (hp : (ofLex p).2 = 0) :
    p ∈ (marker a).2 ↔ p = toLex (a,0) := by
  simp [marker, hp]

theorem marker_mem (a : A) : marker a ∈ T := by
  have hp : toLex (a, (0 : ℕ)) ∈ Iio (toLex (a, (1 : ℕ))) :=
    mem_Iio.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by change 0 < (1 : ℕ); decide⟩))
  have hc := (above a).choose_spec
  refine ⟨insert_subset hp (sdiff_subset.trans inter_subset_right), fun b hb => ?_⟩
  apply near_trans (t := G (above a).choose)
  · apply near_trans (t := G (above a).choose ∩ Iio (toLex (a,1)))
    · refine ((graph_column (above a).choose 0).insert (toLex (a,0))).subset ?_
      intro q hq
      change (q ∈ Diff (insert (toLex (a,0))
        ((G (above a).choose ∩ Iio (toLex (a,1))) \ {p | (ofLex p).2 = 0}))
        (G (above a).choose ∩ Iio (toLex (a,1))) ∩ Iio (toLex (a,1))) at hq
      have hr := cut_subset hc hq.2
      simp only [Diff, mem_inter_iff, mem_union, mem_sdiff, mem_insert_iff, mem_setOf_eq] at hq ⊢
      tauto
    · exact near_cut Subset.rfl
  · exact near_mono (graph_near _ _) (fun _ h => ⟨cut_subset hc h, cut_subset hb h⟩)

theorem notSuslin : ¬ SuslinClaim.{u} := by
  intro h
  rcases h X ⟨inferInstance, initialX⟩ T tree with hs | hb
  · have hct := hs.2 (range marker) (range_subset_iff.2 marker_mem) (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne ⟨_, he⟩
      have hp : toLex (b, (0 : ℕ)) ∈ (marker b).2 := (marker_column b _ rfl).2 rfl
      rw [he] at hp
      have hba := (marker_column a _ rfl).1 hp.1
      exact hne (congrArg marker (congrArg (fun p : X => (ofLex p).1) hba).symm))
    have hall := hct.image (fun n => (ofLex n.1).1)
    exact not_countable_univ (α := A) (hall.mono (fun x _ => mem_image_of_mem _ (mem_range_self x)))
  · exact branchless hb

def J : Set (Set X) := {s | s.Countable}

theorem ideal : PIdeal J := by
  refine ⟨fun _ h => h, fun _ h => h.countable, fun _ _ h hs => hs.mono h,
    fun _ ha _ hb => ha.union hb, ?_⟩
  intro s hs
  exact ⟨⋃ n, s n, countable_iUnion hs, fun n =>
    by simpa [sdiff_eq_empty.mpr (subset_iUnion s n)] using (finite_empty (α := X))⟩

theorem covered (s : J) : ∃ a : A, (s : Set X) ⊆ R a := by
  obtain ⟨a, ha⟩ := bound _ (s.property.image (fun p => (ofLex p).1))
  exact ⟨a, fun x hx => ha _ ⟨x, hx, rfl⟩⟩

noncomputable def f (s : J) (x : {p // p ∈ (s : Set X)}) : ℕ := by
  classical
  exact if x.1 ∈ G (covered s).choose then 1 else 0

theorem f_one (s : J) (x : X) (hx : x ∈ (s : Set X)) :
    f s ⟨x,hx⟩ = 1 ↔ x ∈ G (covered s).choose := by
  classical
  by_cases h : x ∈ G (covered s).choose <;> simp [f, h]

theorem f_values (s : J) (x : X) (hx : x ∈ (s : Set X)) :
    f s ⟨x,hx⟩ = 0 ∨ f s ⟨x,hx⟩ = 1 := by
  classical
  by_cases h : x ∈ G (covered s).choose <;> simp [f, h]

theorem notHandbook : ¬ HandbookClaim.{u} := by
  intro h
  have hf : Coherent f := by
    intro s t
    refine (graph_near (covered s).choose (covered t).choose).subset ?_
    rintro x ⟨hx, hy, hne⟩
    refine ⟨?_, (covered s).choose_spec hx, (covered t).choose_spec hy⟩
    have hs := f_one s x hx
    have ht := f_one t x hy
    simp only [Diff, mem_union, mem_sdiff]
    rcases f_values s x hx with h | h <;> rcases f_values t x hy with h' | h' <;> grind
  rcases h X J ideal f hf with ⟨D, hD, hd⟩ | ⟨g, hg⟩
  · have hi : D.Infinite := fun ht => hD ht.countable
    obtain ⟨s, hs, hsc, hsi⟩ := hi.exists_subset_countable_infinite
    let S : J := ⟨s,hsc⟩
    apply hsi
    refine ((hd S 0).union (hd S 1)).subset ?_
    intro x hx
    exact (f_values S x hx).imp (fun h => ⟨hs hx, hx, h⟩) (fun h => ⟨hs hx, hx, h⟩)
  · apply impossible {x | g x = 1}
    intro a
    have hr : (R a).Countable :=
      R_cut a ▸ initialX (toLex (a,0))
    let s : J := ⟨R a, hr⟩
    apply near_trans (t := G (covered s).choose)
    · refine (hg s).subset ?_
      rintro x ⟨hd, hx⟩
      refine ⟨hx, ?_⟩
      have hf := f_one s x hx
      simp only [Diff, mem_union, mem_sdiff, mem_setOf_eq] at hd
      grind
    · exact near_mono (graph_near _ _) (fun _ hx => ⟨(covered s).choose_spec hx, hx⟩)

end OMA.P_mo_145135

open OMA.P_mo_145135

theorem OMA.solution : type_of% @OMA.S_mo_145135.main :=
  ⟨fun _ => notHandbook, fun _ => notBranch, notSuslin⟩
