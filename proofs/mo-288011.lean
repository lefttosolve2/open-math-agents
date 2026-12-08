import OMAStatements.S_mo_288011

-- Crux. For every natural stage n, every code x in stage n over the Quine
-- atoms, and every set T of codes closed under decoded membership, if x is
-- in T and every code in T is different from each Quine atom, then x belongs
-- to stage n of the same construction started with the pure codes alone.

-- The countermodel starts with a copy of infinity and a set of Quine atoms.
-- The pure construction determines the bound used to index the atoms by its
-- power set. Cantor's theorem then rules out a bijection with a well-founded set.

open scoped FirstOrder
open FirstOrder OMA.S_mo_288011

namespace OMA
namespace QuineModel

noncomputable section

private abbrev Raw := ZFSet.{0}

-- The empty ambient set marks an ordinary node. A Quine atom is unmarked
-- and has itself as its sole decoded member.
private def contents (x : Raw) : Raw := by
  classical
  exact if (∅ : Raw) ∈ x then x \ {∅} else {x}

-- A singleton containing a Quine atom represents that atom itself.
private def pack (s : Raw) : Raw := by
  classical
  let a := ZFSet.sUnion s
  exact if s = {a} ∧ (∅ : Raw) ∉ a then a else insert ∅ s

private theorem contents_tagged {x : Raw} (h : (∅ : Raw) ∈ x) :
    contents x = x \ {∅} := by
  simp [contents, h]

private theorem contents_untagged {x : Raw} (h : (∅ : Raw) ∉ x) :
    contents x = {x} := by
  simp [contents, h]

private theorem contents_pack {s : Raw} (hs : (∅ : Raw) ∉ s) :
    contents (pack s) = s := by
  classical
  dsimp [pack]
  split
  · rename_i h
    rw [contents_untagged h.2]
    exact h.1.symm
  · rw [contents_tagged (by simp)]
    ext x
    by_cases hx : x = (∅ : Raw)
    · subst x
      simp [hs]
    · simp [hx]

private theorem pack_ne_empty {s : Raw} (hs : (∅ : Raw) ∉ s) : pack s ≠ ∅ := by
  intro h
  apply hs
  rw [← contents_pack hs, h, contents_untagged (ZFSet.notMem_empty _)]
  simp

private theorem pack_contents_tagged {x : Raw} (hx : (∅ : Raw) ∈ x)
    (hc : ∀ y ∈ contents x, (∅ : Raw) ∈ y) : pack (contents x) = x := by
  classical
  dsimp [pack]
  split
  · rename_i h
    have he := congrArg (fun q : Raw => ZFSet.sUnion (contents x) ∈ q) h.1
    exact (h.2 (hc _ (he.mpr (ZFSet.mem_singleton.2 rfl)))).elim
  · rw [contents_tagged hx]
    ext y
    by_cases h : y = (∅ : Raw)
    · subst y
      simp [hx]
    · simp [h]

private theorem pack_contents_untagged {x : Raw} (hx : (∅ : Raw) ∉ x) :
    pack (contents x) = x := by
  classical
  simp [contents_untagged hx, pack, hx]

-- Removing the tag from each nonzero finite ordinal shifts the internal
-- ordinals down by one, so the ambient ordinal one codes the internal empty set.
private def omegaCode : Raw := Ordinal.omega0.toZFSet

private def base : Raw := (insert omegaCode omegaCode).sep ((∅ : Raw) ∈ ·)

private theorem zero_mem_omega : (∅ : Raw) ∈ omegaCode := by
  rw [← Ordinal.toZFSet_zero]
  exact Ordinal.toZFSet_mem_toZFSet_iff.2 Ordinal.omega0_pos

private theorem omega_in_base : omegaCode ∈ base := by
  simp [base, zero_mem_omega]

private theorem base_tagged {x : Raw} (hx : x ∈ base) :
    (∅ : Raw) ∈ x := (ZFSet.mem_sep.1 hx).2

private theorem base_contents {x : Raw} (hx : x ∈ base) : contents x ⊆ base := by
  rw [contents_tagged (base_tagged hx)]
  intro y hy
  obtain ⟨hy, hn⟩ := ZFSet.mem_sdiff.1 hy
  have hy' : y ∈ omegaCode := by
    rcases ZFSet.mem_insert_iff.1 (ZFSet.mem_sep.1 hx).1 with rfl | h
    · exact hy
    · exact (ZFSet.isOrdinal_toZFSet _).mem_trans hy h
  obtain ⟨o, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy'
  have ho : 0 < o := by
    apply pos_of_ne_zero
    intro e
    subst o
    exact hn (by simp)
  apply ZFSet.mem_sep.2
  refine ⟨by simp [hy'], ?_⟩
  rw [← Ordinal.toZFSet_zero]
  exact Ordinal.toZFSet_mem_toZFSet_iff.2 ho

private def grow (s : Raw) : Raw :=
  s ∪ ZFSet.range (fun a : s.powerset => pack a.val)

private def level (seed : Raw) : ℕ → Raw
  | 0 => seed
  | n + 1 => grow (level seed n)

private def pureBound : Raw := ZFSet.iUnion (level base)

private def atomCode (s : Raw) : Raw := {ZFSet.pair ∅ s}

private theorem atomCode_injective : Function.Injective atomCode :=
  fun _ _ h => (ZFSet.pair_inj.1 (ZFSet.singleton_inj.1 h)).2

private theorem atom_untagged (s : Raw) : (∅ : Raw) ∉ atomCode s := by
  simp only [atomCode, ZFSet.mem_singleton]
  intro h
  have hp : ({(∅ : Raw)} : Raw) ∈ ZFSet.pair ∅ s := by simp [ZFSet.pair]
  rw [← h] at hp
  exact ZFSet.notMem_empty _ hp

private theorem atom_ne_empty (s : Raw) : atomCode s ≠ ∅ := by
  intro h
  have hp : ZFSet.pair ∅ s ∈ atomCode s := by simp [atomCode]
  rw [h] at hp
  exact ZFSet.notMem_empty _ hp

private def atoms : Raw := ZFSet.range (fun s : pureBound.powerset => atomCode s.val)

private def seed : Raw := base ∪ atoms

private theorem level_valid : ∀ n x, x ∈ level seed n →
    x ≠ ∅ ∧ contents x ⊆ level seed n ∧ pack (contents x) = x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rcases ZFSet.mem_union.1 hx with hb | ha
    · refine ⟨?_, fun _ hy => ZFSet.mem_union.2 (Or.inl (base_contents hb hy)), ?_⟩
      · intro h
        exact ZFSet.notMem_empty _ (h ▸ base_tagged hb)
      · exact pack_contents_tagged (base_tagged hb) fun _ h => base_tagged (base_contents hb h)
    · obtain ⟨s, rfl⟩ := ZFSet.mem_range.1 ha
      refine ⟨atom_ne_empty _, ?_, pack_contents_untagged (atom_untagged _)⟩
      rw [contents_untagged (atom_untagged _)]
      intro y hy
      rwa [ZFSet.mem_singleton.1 hy]
  | succ n ih =>
    intro x hx
    rcases ZFSet.mem_union.1 hx with hx | hx
    · obtain ⟨hn, hy, hp⟩ := ih _ hx
      exact ⟨hn, fun _ hz => ZFSet.mem_union.2 (Or.inl (hy hz)), hp⟩
    · obtain ⟨s, rfl⟩ := ZFSet.mem_range.1 hx
      have hs : s.val ⊆ level seed n := ZFSet.mem_powerset.1 s.property
      have hzero : (∅ : Raw) ∉ s.val := fun h => (ih _ (hs h)).1 rfl
      rw [contents_pack hzero]
      exact ⟨pack_ne_empty hzero, fun _ h => ZFSet.mem_union.2 (Or.inl (hs h)), rfl⟩

private theorem pure_stage_of_closed (T : Set Raw)
    (hclosed : ∀ x ∈ T, ∀ y ∈ contents x, y ∈ T)
    (hfree : ∀ x ∈ T, x ∉ atoms) :
    ∀ n x, x ∈ level seed n → x ∈ T → x ∈ level base n := by
  intro n
  induction n with
  | zero =>
    intro x hx ht
    exact (ZFSet.mem_union.1 hx).resolve_right (hfree x ht)
  | succ n ih =>
    intro x hx ht
    rcases ZFSet.mem_union.1 hx with hx | hx
    · exact ZFSet.mem_union.2 (Or.inl (ih x hx ht))
    · obtain ⟨s, rfl⟩ := ZFSet.mem_range.1 hx
      have hsub := ZFSet.mem_powerset.1 s.property
      have hzero : (∅ : Raw) ∉ s.val :=
        fun h => (level_valid n _ (hsub h)).1 rfl
      have hs : s.val ⊆ level base n := by
        intro y hy
        apply ih y (ZFSet.mem_powerset.1 s.property hy)
        exact hclosed _ ht y (by rwa [contents_pack hzero])
      exact ZFSet.mem_union.2 (Or.inr (ZFSet.mem_range.2
          ⟨⟨s.val, ZFSet.mem_powerset.2 hs⟩, rfl⟩))

private def carrier : Raw := ZFSet.iUnion (level seed)

private abbrev Model := ↥carrier

private def m (x y : Model) : Prop := x.val ∈ contents y.val

private theorem model_stage (x : Model) : ∃ n, x.val ∈ level seed n :=
  ZFSet.mem_iUnion.1 x.property

private def atStage {n : ℕ} (x : Raw) (h : x ∈ level seed n) : Model :=
  ⟨x, ZFSet.mem_iUnion.2 ⟨n, h⟩⟩

private def ofBase (x : Raw) (h : x ∈ base) : Model :=
  atStage (n := 0) x (ZFSet.mem_union.2 (Or.inl h))

private instance : Nonempty Model := ⟨ofBase _ omega_in_base⟩

private theorem level_step {n : ℕ} : level seed n ⊆ level seed (n + 1) :=
  fun _ h => ZFSet.mem_union.2 (Or.inl h)

private theorem level_mono {n k : ℕ} (h : n ≤ k) : level seed n ⊆ level seed k := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun _ hx => level_step (ih hx)

private theorem pack_stage {n : ℕ} {s : Raw} (hs : s ⊆ level seed n) :
    pack s ∈ level seed (n + 1) :=
  ZFSet.mem_union.2 (Or.inr (ZFSet.mem_range.2 ⟨⟨s, ZFSet.mem_powerset.2 hs⟩, rfl⟩))

private theorem realize_contents {n : ℕ} {s : Raw} (hs : s ⊆ level seed n) :
    ∃ x : Model, contents x.val = s := by
  refine ⟨atStage _ (pack_stage hs), contents_pack ?_⟩
  exact fun h => (level_valid n _ (hs h)).1 rfl

private theorem member_code_closed {x : Model} {z : Raw} (h : z ∈ contents x.val) :
    z ∈ carrier := by
  obtain ⟨n, hx⟩ := model_stage x
  exact ZFSet.mem_iUnion.2 ⟨n, (level_valid n _ hx).2.1 h⟩

private theorem model_ext (x y : Model) (h : ∀ z : Model, m z x ↔ m z y) : x = y := by
  obtain ⟨n, hx⟩ := model_stage x
  obtain ⟨k, hy⟩ := model_stage y
  apply Subtype.ext
  rw [← (level_valid n _ hx).2.2, ← (level_valid k _ hy).2.2]
  congr 1
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    exact (h ⟨z, member_code_closed hz⟩).1 hz
  · intro hz
    exact (h ⟨z, member_code_closed hz⟩).2 hz

private theorem model_comprehension {n : ℕ} (P : Model → Prop)
    (h : ∀ x : Model, P x → x.val ∈ level seed n) :
    ∃ a : Model, ∀ z : Model, m z a ↔ P z := by
  let s := (level seed n).sep (fun z => ∃ x : Model, x.val = z ∧ P x)
  obtain ⟨a, ha⟩ := realize_contents (s := s) (fun _ hz => (ZFSet.mem_sep.1 hz).1)
  use a
  intro z
  change z.val ∈ contents a.val ↔ P z
  rw [ha, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, x, hx, hp⟩
    exact (Subtype.ext hx : x = z) ▸ hp
  · exact fun hp => ⟨h z hp, z, rfl, hp⟩

private theorem model_empty : ∃ a : Model, ∀ z : Model, ¬ m z a := by
  obtain ⟨a, ha⟩ := realize_contents (n := 0) (ZFSet.empty_subset _)
  refine ⟨a, fun z hz => ZFSet.notMem_empty z.val ?_⟩
  change z.val ∈ contents a.val at hz
  rwa [ha] at hz

private theorem model_pair (x y : Model) :
    ∃ p : Model, ∀ z : Model, m z p ↔ z = x ∨ z = y := by
  obtain ⟨n, hn⟩ := model_stage x
  obtain ⟨k, hk⟩ := model_stage y
  apply model_comprehension (n := max n k)
  rintro z (rfl | rfl)
  · exact level_mono (le_max_left _ _) hn
  · exact level_mono (le_max_right _ _) hk

private theorem model_union (a : Model) :
    ∃ u : Model, ∀ z : Model, m z u ↔ ∃ b : Model, m b a ∧ m z b := by
  obtain ⟨n, hn⟩ := model_stage a
  apply model_comprehension (n := n)
  rintro z ⟨b, hb, hz⟩
  exact (level_valid n _ ((level_valid n _ hn).2.1 hb)).2.1 hz

private theorem model_power (a : Model) :
    ∃ p : Model, ∀ y : Model, m y p ↔ ∀ z : Model, m z y → m z a := by
  obtain ⟨n, hn⟩ := model_stage a
  apply model_comprehension (n := n + 1)
  intro y hy
  obtain ⟨k, hk⟩ := model_stage y
  rw [← (level_valid k _ hk).2.2]
  apply pack_stage
  intro z hz
  exact (level_valid n _ hn).2.1 (hy ⟨z, member_code_closed hz⟩ hz)

private theorem model_sep (a : Model) (P : Model → Prop) :
    ∃ b : Model, ∀ z : Model, m z b ↔ m z a ∧ P z := by
  obtain ⟨n, hn⟩ := model_stage a
  exact model_comprehension _ (fun _ h => (level_valid n _ hn).2.1 h.1)

private theorem omega_first_mem : Ordinal.toZFSet (1 : Ordinal.{0}) ∈ omegaCode :=
  Ordinal.toZFSet_mem_toZFSet_iff.2 Ordinal.one_lt_omega0

private theorem ordinal_first : Ordinal.toZFSet (1 : Ordinal.{0}) = ({∅} : Raw) := by
  simpa using Ordinal.toZFSet_add_one (0 : Ordinal.{0})

private theorem model_infinity :
    ∃ a : Model, (∃ e : Model, m e a ∧ ∀ z : Model, ¬ m z e) ∧
      (∀ x : Model, m x a → ∃ y : Model, m y a ∧
        ∀ z : Model, m z y ↔ m z x ∨ z = x) := by
  let a := ofBase _ omega_in_base
  have ha : contents a.val = omegaCode \ {∅} := contents_tagged zero_mem_omega
  refine ⟨a, ?_, ?_⟩
  · have he : ({∅} : Raw) ∈ base := by
      exact ZFSet.mem_sep.2 ⟨ZFSet.mem_insert_of_mem _ (ordinal_first ▸ omega_first_mem), by simp⟩
    refine ⟨ofBase _ he, ?_, ?_⟩
    · change ({∅} : Raw) ∈ contents a.val
      rw [ha]
      refine ZFSet.mem_sdiff.2 ⟨ordinal_first ▸ omega_first_mem, ?_⟩
      intro h
      exact ZFSet.notMem_empty _ ((ZFSet.mem_singleton.1 h) ▸ (ZFSet.mem_singleton.2 rfl))
    · intro z
      change z.val ∉ contents ({∅} : Raw)
      rw [contents_tagged (by simp)]
      simp
  · intro x hx
    have hx' : x.val ∈ omegaCode := by
      change x.val ∈ contents a.val at hx
      rw [ha] at hx
      exact (ZFSet.mem_sdiff.1 hx).1
    have hxt := base_tagged (base_contents omega_in_base hx)
    have hy' : insert x.val x.val ∈ omegaCode := by
      obtain ⟨o, ho, ho'⟩ := Ordinal.mem_toZFSet_iff.1 hx'
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 ho
      rw [← ho', ← Ordinal.toZFSet_add_one]
      exact Ordinal.toZFSet_mem_toZFSet_iff.2 (by simpa using Ordinal.natCast_lt_omega0 (k + 1))
    have hyt : (∅ : Raw) ∈ insert x.val x.val := ZFSet.mem_insert_of_mem _ hxt
    have hy : insert x.val x.val ∈ base := ZFSet.mem_sep.2 ⟨by simp [hy'], hyt⟩
    refine ⟨ofBase _ hy, ?_, ?_⟩
    · change insert x.val x.val ∈ contents a.val
      rw [ha]
      refine ZFSet.mem_sdiff.2 ⟨hy', ?_⟩
      intro h
      exact ZFSet.notMem_empty _ ((ZFSet.mem_singleton.1 h) ▸ hyt)
    · intro z
      change z.val ∈ contents (insert x.val x.val) ↔ z.val ∈ contents x.val ∨ z = x
      rw [contents_tagged hyt, contents_tagged hxt]
      have hz : z.val ≠ (∅ : Raw) := by
        obtain ⟨n, hn⟩ := model_stage z
        exact (level_valid n _ hn).1
      simp only [ZFSet.mem_sdiff, ZFSet.mem_singleton, hz, not_false_eq_true, and_true,
        ZFSet.mem_insert_iff, Subtype.ext_iff]
      exact or_comm

private def modelWF (a : Model) : Prop :=
  ∃ t : Model, m a t ∧
    (∀ s : Model, m s t → ∀ z : Model, m z s → m z t) ∧
    (∀ s : Model, ((∀ z : Model, m z s → m z t) ∧ ¬ (∀ z : Model, ¬ m z s)) →
      ∃ q : Model, m q s ∧ ∀ z : Model, m z s → ¬ m z q)

private theorem container_no_loop {t x : Model}
    (hr : ∀ s : Model, ((∀ z : Model, m z s → m z t) ∧ ¬ (∀ z : Model, ¬ m z s)) →
      ∃ q : Model, m q s ∧ ∀ z : Model, m z s → ¬ m z q)
    (hx : m x t) : ¬ m x x := by
  intro hl
  obtain ⟨s, hs⟩ := model_pair x x
  have hxs := (hs x).2 (Or.inl rfl)
  obtain ⟨q, hq, hmin⟩ := hr s ⟨fun z hz => ((hs z).1 hz).elim
    (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hx), fun he => he _ hxs⟩
  have e := ((hs q).1 hq).elim id id
  exact hmin x hxs (e.symm ▸ hl)

private theorem atom_loops {x : Model} (hx : x.val ∈ atoms) : m x x := by
  obtain ⟨s, hs⟩ := ZFSet.mem_range.1 hx
  change x.val ∈ contents x.val
  rw [← hs, contents_untagged (atom_untagged _)]
  exact ZFSet.mem_singleton.2 rfl

private theorem wf_children_in_bound {b : Model} (hb : modelWF b) :
    contents b.val ⊆ pureBound := by
  obtain ⟨t, ht, htrans, hreg⟩ := hb
  let T : Set Raw := {x | x ∈ contents t.val}
  have hclosed : ∀ x ∈ T, ∀ y ∈ contents x, y ∈ T := by
    intro x hx y hy
    let u : Model := ⟨x, member_code_closed (show x ∈ contents t.val from hx)⟩
    let v : Model := ⟨y, member_code_closed (x := u) hy⟩
    exact htrans u hx v hy
  have hfree : ∀ x ∈ T, x ∉ atoms := by
    intro x hx ha
    let u : Model := ⟨x, member_code_closed (show x ∈ contents t.val from hx)⟩
    exact container_no_loop hreg (x := u) hx (atom_loops ha)
  intro x hx
  let u : Model := ⟨x, member_code_closed hx⟩
  obtain ⟨n, hn⟩ := model_stage u
  exact ZFSet.mem_iUnion.2 ⟨n, pure_stage_of_closed T hclosed hfree n x hn (htrans b ht u hx)⟩

private def atom (s : pureBound.powerset) : Model :=
  atStage (n := 0) (atomCode s.val) (ZFSet.mem_union.2 (Or.inr (ZFSet.mem_range_self s)))

private theorem no_atom_injection {b : Model} (hb : modelWF b)
    (f : pureBound.powerset → Model) (hf : ∀ x, m (f x) b) (hi : Function.Injective f) :
    False := by
  let g : pureBound.powerset → pureBound :=
    fun x => ⟨(f x).val, wf_children_in_bound hb (hf x)⟩
  have hg : Function.Injective g := by
    intro x y e
    exact hi (Subtype.ext (congrArg (fun z : ↥pureBound => z.val) e))
  have hcard := Cardinal.mk_le_of_injective hg
  rw [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, Cardinal.lift_le,
    ZFSet.card_powerset] at hcard
  exact (not_le_of_gt (Cardinal.cantor pureBound.card)) hcard

private instance : setLanguage.Structure Model where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {_} r => match r with
    | .mem => fun v => m (v 0) (v 1)

open Language.BoundedFormula

private theorem realize_member {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {x y : Fin n} : (member x y).Realize v xs ↔ m (xs x) (xs y) := Iff.rfl

private theorem realize_equal {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {x y : Fin n} : (equal x y).Realize v xs ↔ xs x = xs y := Iff.rfl

private theorem realize_subset {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {a b : Fin n} : (subset a b).Realize v xs ↔ ∀ z : Model, m z (xs a) → m z (xs b) := by
  simp only [subset, realize_all, realize_imp, realize_member, Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_empty {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {a : Fin n} : (isEmpty a).Realize v xs ↔ ∀ z : Model, ¬ m z (xs a) := by
  simp only [isEmpty, realize_all, realize_not, realize_member, Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_unordered {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {p a b : Fin n} : (unorderedPair p a b).Realize v xs ↔
    ∀ z : Model, m z (xs p) ↔ z = xs a ∨ z = xs b := by
  simp only [unorderedPair, realize_all, realize_iff, realize_sup, realize_member, realize_equal,
    Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_successor {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {p a : Fin n} : (successor p a).Realize v xs ↔
    ∀ z : Model, m z (xs p) ↔ m z (xs a) ∨ z = xs a := by
  simp only [successor, realize_all, realize_iff, realize_sup, realize_member, realize_equal,
    Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_minimal {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {a : Fin n} : (hasMinimalMember a).Realize v xs ↔
    ∃ q : Model, m q (xs a) ∧ ∀ z : Model, m z (xs a) → ¬ m z q := by
  simp only [hasMinimalMember, realize_all, realize_ex, realize_inf, realize_imp, realize_not,
    realize_member, Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_wf {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {a : Fin n} : (wellFoundedSet a).Realize v xs ↔ modelWF (xs a) := by
  simp only [wellFoundedSet, modelWF, realize_all, realize_ex, realize_inf, realize_imp, realize_not,
    realize_member, realize_subset, realize_empty, realize_minimal, Fin.snoc_last, Fin.snoc_castSucc,
    and_assoc]

private def pairCode (p a b : Model) : Prop :=
  ∃ s t : Model, (∀ z : Model, m z s ↔ z = a ∨ z = a) ∧
    (∀ z : Model, m z t ↔ z = a ∨ z = b) ∧
    (∀ z : Model, m z p ↔ z = s ∨ z = t)

private theorem realize_ordered {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {p a b : Fin n} : (orderedPair p a b).Realize v xs ↔ pairCode (xs p) (xs a) (xs b) := by
  simp only [orderedPair, pairCode, realize_ex, realize_inf, realize_unordered,
    Fin.snoc_last, Fin.snoc_castSucc, and_assoc]

private def graph (f a b : Model) : Prop := ∃ p : Model, m p f ∧ pairCode p a b

private theorem realize_graph {n : ℕ} {v : Empty → Model} {xs : Fin n → Model}
    {f a b : Fin n} : (graphValue f a b).Realize v xs ↔ graph (xs f) (xs a) (xs b) := by
  simp only [graphValue, graph, realize_ex, realize_inf, realize_member, realize_ordered,
    Fin.snoc_last, Fin.snoc_castSucc]

private theorem realized_bijection_parts {v : Empty → Model} {xs : Fin 3 → Model}
    (h : bijection.Realize v xs) :
    (∀ x : Model, m x (xs 0) → ∃ y : Model, m y (xs 1) ∧ graph (xs 2) x y) ∧
    (∀ y : Model, m y (xs 1) → ∃ x : Model, m x (xs 0) ∧ graph (xs 2) x y ∧
      ∀ z : Model, graph (xs 2) z y → z = x) := by
  simp only [bijection, realize_all, realize_ex, realize_imp, realize_inf,
    realize_member, realize_graph, realize_equal, and_assoc] at h
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy, _⟩ := h.2.1 x hx
    exact ⟨y, hy, hxy⟩
  · exact h.2.2

private theorem holds_separation (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) :
    Model ⊨ separation n φ := by
  simp only [Language.Sentence.Realize, separation, realize_alls, realize_all, realize_ex,
    realize_iff, realize_inf, realize_member, Fin.snoc_last]
  intro xs a
  obtain ⟨b, hb⟩ := model_sep a (fun z => φ.Realize (Fin.snoc xs z))
  refine ⟨b, fun z => ?_⟩
  have hval :
      (Sum.elim (default : Empty → Model)
          ((Fin.snoc (Fin.snoc (Fin.snoc xs a) b) z) ∘ Fin.castAdd 0) ∘
          (Sum.inr ∘ Fin.snoc (fun i : Fin n => i.castAdd 3) (Fin.last (n + 2)))) =
        Fin.snoc xs z := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Function.comp_def]
    · simp [Function.comp_def]
      exact Fin.snoc_castSucc (α := fun _ => Model) a xs j
  have hidx : (Fin.last n).castAdd 2 = (Fin.last n).castSucc.castSucc := rfl
  have hzero (g : Fin 0 → Model) :
      Language.BoundedFormula.Realize φ (Fin.snoc xs z) g ↔ φ.Realize (Fin.snoc xs z) := by
    rw [Subsingleton.elim g default]
    rfl
  rw [realize_relabel, hval, hidx, hzero]
  simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hb z

private instance : Model ⊨ zermeloWithoutFoundation where
  realize_of_mem := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | ⟨n, φ, rfl⟩
    · simp only [Language.Sentence.Realize, Language.Formula.Realize, extensionality,
        realize_all, realize_iff, realize_imp, realize_member, realize_equal]
      exact model_ext
    · simp only [Language.Sentence.Realize, Language.Formula.Realize, emptySet,
        realize_ex, realize_empty]
      exact model_empty
    · simp only [Language.Sentence.Realize, Language.Formula.Realize, pairing,
        realize_all, realize_ex, realize_unordered]
      exact model_pair
    · simp only [Language.Sentence.Realize, Language.Formula.Realize, union,
        realize_all, realize_ex, realize_inf, realize_iff, realize_member]
      exact model_union
    · simp only [Language.Sentence.Realize, Language.Formula.Realize, powerSet,
        realize_all, realize_ex, realize_subset, realize_iff, realize_member]
      exact model_power
    · simp only [Language.Sentence.Realize, Language.Formula.Realize, infinity,
        realize_all, realize_ex, realize_inf, realize_imp, realize_member, realize_empty,
        realize_successor]
      exact model_infinity
    · exact holds_separation n φ

private theorem fails_target : ¬ Model ⊨ everyIllFoundedSetHasWellFoundedCopy := by
  intro h
  simp only [Language.Sentence.Realize, Language.Formula.Realize,
    everyIllFoundedSetHasWellFoundedCopy, realize_all, realize_ex, realize_inf,
    realize_imp, realize_not, realize_wf] at h
  obtain ⟨a, ha⟩ := realize_contents (n := 0) (s := atoms)
    (fun _ hx => ZFSet.mem_union.2 (Or.inr hx))
  have hatom : ∀ s : pureBound.powerset, m (atom s) a := by
    intro s
    change atomCode s.val ∈ contents a.val
    rw [ha]
    exact ZFSet.mem_range_self s
  have hainj : Function.Injective atom := by
    intro s t e
    exact Subtype.ext (atomCode_injective (congrArg Subtype.val e))
  have hwa : ¬ modelWF a := fun hw => no_atom_injection hw atom hatom hainj
  obtain ⟨b, hwb, f, hf⟩ := h a hwa
  obtain ⟨htotal, hpre⟩ := realized_bijection_parts hf
  have hchoose : ∀ s : pureBound.powerset, ∃ y : Model, m y b ∧ graph f (atom s) y :=
    fun s => htotal _ (hatom s)
  choose g hg using hchoose
  apply no_atom_injection hwb g (fun s => (hg s).1)
  intro s t e
  obtain ⟨x, _, _, hx⟩ := hpre (g s) (hg s).1
  apply hainj
  have hs := hx _ (hg s).2
  have ht : graph f (atom t) (g s) := by rw [e]; exact (hg t).2
  exact hs.trans (hx _ ht).symm

private theorem countermodel :
    (zermeloWithoutFoundation ∪ {everyIllFoundedSetHasWellFoundedCopy.not}).IsSatisfiable := by
  have hmodel : Model ⊨ zermeloWithoutFoundation ∪ {everyIllFoundedSetHasWellFoundedCopy.not} :=
    Language.Theory.model_union_iff.2
      ⟨inferInstance, Language.Theory.model_singleton_iff.2
        ((Language.Sentence.realize_not Model).2 fails_target)⟩
  exact @Language.Theory.Model.isSatisfiable setLanguage _ Model inferInstance inferInstance hmodel

end

end QuineModel
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288011.main) := by
  intro h
  exact (FirstOrder.Language.Theory.models_iff_not_satisfiable
    OMA.S_mo_288011.everyIllFoundedSetHasWellFoundedCopy).1 h OMA.QuineModel.countermodel
