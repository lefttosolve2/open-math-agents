import OMAStatements.S_mo_145135

namespace OMA.S_mo_145135

open Set
open scoped Cardinal Ordinal
universe u

private def fiber {X : Type u} [LinearOrder X]
    (a : X) (f : X → ℕ) (k : ℕ) : Set X :=
  {x | x ≤ a ∧ f x = k}

private def disagreement {X : Type u} [LinearOrder X]
    (a b : X) (f g : X → ℕ) : Set X :=
  {x | x ≤ a ∧ x ≤ b ∧ f x ≠ g x}

section Construction

variable {X : Type u} [LinearOrder X]

private noncomputable def cut (h : OmegaOneOrder X) (a : X) (n : ℕ) : X := by
  classical
  exact if he : (Iio a).Nonempty then
    (Classical.choose ((h.2 a).exists_surjective he) n).1
  else a

private theorem cut_lt (h : OmegaOneOrder X) {a x : X} (hx : x < a) (n : ℕ) :
    cut h a n < a := by
  have he : (Iio a).Nonempty := ⟨x, hx⟩
  simp only [cut, dif_pos he]
  exact (Classical.choose ((h.2 a).exists_surjective he) n).2

private theorem cut_covers (h : OmegaOneOrder X) {a x : X} (hx : x < a) :
    ∃ n, x ≤ cut h a n := by
  have he : (Iio a).Nonempty := ⟨x, hx⟩
  obtain ⟨n, hn⟩ := Classical.choose_spec ((h.2 a).exists_surjective he) ⟨x, hx⟩
  exact ⟨n, by simp [cut, dif_pos he, hn]⟩

private noncomputable def firstCut (h : OmegaOneOrder X) {a x : X} (hx : x < a) : ℕ :=
  Nat.find (cut_covers h hx)

private theorem le_firstCut (h : OmegaOneOrder X) {a x : X} (hx : x < a) :
    x ≤ cut h a (firstCut h hx) :=
  Nat.find_spec (cut_covers h hx)

variable [WellFoundedLT X]

-- Use the first earlier level containing x. Raising its value to the
-- enumeration index keeps each fiber confined to finitely many levels.
private noncomputable def localMaps (h : OmegaOneOrder X) : X → X → ℕ :=
  wellFounded_lt.fix fun a previous x =>
    if hx : x < a then
      let n := firstCut h hx
      max n (previous (cut h a n) (cut_lt h hx n) x)
    else 0

private theorem localMaps_eq (h : OmegaOneOrder X) (a x : X) :
    localMaps h a x = if hx : x < a then
      max (firstCut h hx) (localMaps h (cut h a (firstCut h hx)) x)
      else 0 := by
  conv_lhs =>
    unfold localMaps
    rw [WellFounded.fix_eq]
  rfl

omit [WellFoundedLT X] in
private theorem finite_low {a : X} {f : X → ℕ} (hf : ∀ k, (fiber a f k).Finite)
    (n : ℕ) : {x | x ≤ a ∧ f x ≤ n}.Finite := by
  refine (finite_iUnion (fun i : Fin (n + 1) => hf i.val)).subset ?_
  intro x hx
  exact mem_iUnion.mpr ⟨⟨f x, Nat.lt_succ_of_le hx.2⟩, hx.1, rfl⟩

private theorem localMaps_good (h : OmegaOneOrder X) (a : X) :
    (∀ k, (fiber a (localMaps h a) k).Finite) ∧
    (∀ b < a, (disagreement b a (localMaps h b) (localMaps h a)).Finite) := by
  refine (wellFounded_lt (α := X)).induction
    (C := fun a => (∀ k, (fiber a (localMaps h a) k).Finite) ∧
      (∀ b < a, (disagreement b a (localMaps h b) (localMaps h a)).Finite)) a ?_
  intro a ih
  classical
  ·
    constructor
    · intro k
      by_cases he : (Iio a).Nonempty
      · obtain ⟨y, hy⟩ := he
        refine ((finite_iUnion (fun i : Fin (k + 1) =>
          finite_low (ih (cut h a i.val) (cut_lt h hy i.val)).1 k)).union
          (finite_singleton a)).subset ?_
        intro x hx
        by_cases hxa : x < a
        · have hk := hx.2
          rw [localMaps_eq, dif_pos hxa] at hk
          have hi : firstCut h hxa ≤ k := by
            rw [← hk]
            exact le_max_left _ _
          have hv : localMaps h (cut h a (firstCut h hxa)) x ≤ k := by
            rw [← hk]
            exact le_max_right _ _
          exact Or.inl (mem_iUnion.mpr
            ⟨⟨firstCut h hxa, Nat.lt_succ_of_le hi⟩, le_firstCut h hxa, hv⟩)
        · exact Or.inr (le_antisymm hx.1 (le_of_not_gt hxa))
      · refine (finite_singleton a).subset ?_
        intro x hx
        exact le_antisymm hx.1 (le_of_not_gt (fun hxa => he ⟨x, hxa⟩))
    · intro b hb
      obtain ⟨N, hN⟩ := cut_covers h hb
      have symmetric : ∀ c < a,
          (disagreement b c (localMaps h b) (localMaps h c)).Finite := by
        intro c hc
        rcases lt_trichotomy b c with hbc | rfl | hcb
        · exact (ih c hc).2 b hbc
        · simp [disagreement]
        · refine ((ih b hb).2 c hcb).subset ?_
          intro x hx
          exact ⟨hx.2.1, hx.1, Ne.symm hx.2.2⟩
      refine (finite_iUnion (fun i : Fin (N + 1) =>
        (symmetric (cut h a i.val) (cut_lt h hb i.val)).union
          (finite_low (ih (cut h a i.val) (cut_lt h hb i.val)).1 i.val))).subset ?_
      intro x hx
      have hxa := hx.1.trans_lt hb
      have hi : firstCut h hxa ≤ N := Nat.find_min' (cut_covers h hxa) (hx.1.trans hN)
      refine mem_iUnion.mpr ⟨⟨firstCut h hxa, Nat.lt_succ_of_le hi⟩, ?_⟩
      have hc := le_firstCut h hxa
      by_cases hxc : localMaps h b x = localMaps h (cut h a (firstCut h hxa)) x
      · right
        refine ⟨hc, le_of_lt ?_⟩
        by_contra! hle
        apply hx.2.2
        rw [localMaps_eq h a x, dif_pos hxa, max_eq_right hle, hxc]
      · exact Or.inl ⟨hx.1, hc, hxc⟩

private theorem localMaps_coherent (h : OmegaOneOrder X) (a b : X) :
    (disagreement a b (localMaps h a) (localMaps h b)).Finite := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (localMaps_good h b).2 a hab
  · simp [disagreement]
  · refine ((localMaps_good h a).2 b hba).subset ?_
    intro x hx
    exact ⟨hx.2.1, hx.1, Ne.symm hx.2.2⟩

end Construction

section Graphs

variable {X : Type u} [LinearOrder X]

private theorem countable_closed (h : OmegaOneOrder X) (a : X) : (Iic a).Countable :=
  ((h.2 a).insert a).mono fun _ hx =>
    (lt_or_eq_of_le hx).elim (fun hlt => Or.inr hlt) Or.inl

private theorem strictBound (h : OmegaOneOrder X) {s : Set X} (hs : s.Countable) :
    ∃ a : X, ∀ x ∈ s, x < a := by
  by_contra! hno
  have : Countable s := hs
  have : Uncountable X := h.1
  apply not_countable (α := X)
  apply countable_univ_iff.mp
  refine (countable_iUnion (fun a : s => countable_closed h a.val)).mono ?_
  intro x _
  obtain ⟨a, ha, hax⟩ := hno x
  exact mem_iUnion.mpr ⟨⟨a, ha⟩, hax⟩

private abbrev Grid (X : Type u) := X ×ₗ ℕ

private def point (x : X) (k : ℕ) : Grid X := toLex (x, k)

private theorem row_le {p q : Grid X} (hpq : p < q) :
    (ofLex p).1 ≤ (ofLex q).1 :=
  (Prod.Lex.toLex_lt_toLex'.mp hpq).1

private theorem point_lt {x y : X} (h : x < y) (k l : ℕ) :
    point x k < point y l :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

private theorem grid_omega (h : OmegaOneOrder X) : OmegaOneOrder (Grid X) := by
  constructor
  · have : Uncountable X := h.1
    exact Function.Injective.uncountable (f := fun x => point x 0)
      (fun _ _ he => congrArg (fun p : Grid X => (ofLex p).1) he)
  · intro p
    refine (((countable_closed h (ofLex p).1).prod countable_univ).image toLex).mono ?_
    intro q hq
    exact ⟨ofLex q, ⟨row_le hq, mem_univ _⟩, rfl⟩

variable [WellFoundedLT X]

private def graphAt (h : OmegaOneOrder X) (p : Grid X) : Set (Grid X) :=
  {q | q < p ∧ (ofLex q).2 = localMaps h (ofLex p).1 (ofLex q).1}

private theorem graphAt_subset (h : OmegaOneOrder X) (p : Grid X) :
    graphAt h p ⊆ Iio p := fun _ hq => hq.1

private theorem graphAt_coherent (h : OmegaOneOrder X) (p q : Grid X) :
    (Diff (graphAt h p) (graphAt h q) ∩ (Iio p ∩ Iio q)).Finite := by
  let fp := localMaps h (ofLex p).1
  let fq := localMaps h (ofLex q).1
  have hd := localMaps_coherent h (ofLex p).1 (ofLex q).1
  refine ((hd.image (fun x => point x (fp x))).union
    (hd.image (fun x => point x (fq x)))).subset ?_
  intro z hz
  have hp : z < p := hz.2.1
  have hq : z < q := hz.2.2
  rcases hz.1 with ⟨hmp, hnq⟩ | ⟨hmq, hnp⟩
  · left
    refine ⟨(ofLex z).1, ⟨row_le hp, row_le hq, ?_⟩, ?_⟩
    · intro hv
      exact hnq ⟨hq, hmp.2.trans hv⟩
    · change toLex ((ofLex z).1, localMaps h (ofLex p).1 (ofLex z).1) = z
      rw [← hmp.2]
      rfl
  · right
    refine ⟨(ofLex z).1, ⟨row_le hp, row_le hq, ?_⟩, ?_⟩
    · intro hv
      exact hnp ⟨hp, hmq.2.trans hv.symm⟩
    · change toLex ((ofLex z).1, localMaps h (ofLex q).1 (ofLex z).1) = z
      rw [← hmq.2]
      rfl

omit [WellFoundedLT X] in
private noncomputable def decode (B : Set (Grid X)) (x : X) : ℕ := by
  classical
  exact if he : ∃ k, point x k ∈ B then Nat.find he else 0

omit [WellFoundedLT X] [LinearOrder X] in
private theorem decode_eq {B : Set (Grid X)} {x : X} {v : ℕ}
    (hu : ∀ k, point x k ∈ B ↔ k = v) : decode B x = v := by
  classical
  have he : ∃ k, point x k ∈ B := ⟨v, (hu v).2 rfl⟩
  rw [decode, dif_pos he]
  exact (hu _).1 (Nat.find_spec he)

omit [WellFoundedLT X] in
private theorem finite_decode_bad {B S U : Set (Grid X)} {a : X} {f : X → ℕ}
    (hc : ∀ x ≤ a, ∀ k, point x k ∈ U)
    (hg : ∀ x ≤ a, ∀ k, point x k ∈ S ↔ k = f x)
    (hd : (Diff B S ∩ U).Finite) :
    {x | x ≤ a ∧ decode B x ≠ f x}.Finite := by
  refine (hd.image (fun p => (ofLex p).1)).subset ?_
  intro x hx
  by_contra hno
  apply hx.2
  apply decode_eq
  intro k
  rw [← hg x hx.1 k]
  constructor
  · intro hk
    by_contra hks
    exact hno ⟨point x k, ⟨Or.inl ⟨hk, hks⟩, hc x hx.1 k⟩, rfl⟩
  · intro hk
    by_contra hkb
    exact hno ⟨point x k, ⟨Or.inr ⟨hk, hkb⟩, hc x hx.1 k⟩, rfl⟩

private theorem noApprox (h : OmegaOneOrder X) (B : Set (Grid X)) :
    ¬ ∀ p : Grid X, (Diff B (graphAt h p) ∩ Iio p).Finite := by
  intro hB
  -- An infinite fiber would already have infinitely many points in a
  -- bounded initial segment, where decoding is finite-to-one up to errors.
  have finiteFiber (k : ℕ) : {x : X | decode B x = k}.Finite := by
    by_contra hf
    let s : Set X := {x | decode B x = k}
    let e := (show s.Infinite from hf).natEmbedding s
    let g : ℕ → X := fun n => (e n).val
    have hginj : Function.Injective g := fun _ _ he => e.injective (Subtype.ext he)
    obtain ⟨a, ha⟩ := strictBound h (countable_range g)
    obtain ⟨b, hb⟩ := strictBound h (countable_singleton a)
    have hab : a < b := hb a (mem_singleton a)
    let p := point b 0
    have hc : ∀ x ≤ a, ∀ k, point x k ∈ Iio p :=
      fun x hx k => point_lt (hx.trans_lt hab) k 0
    have hg : ∀ x ≤ a, ∀ k,
        point x k ∈ graphAt h p ↔ k = localMaps h b x := fun x hx k =>
      and_iff_right (hc x hx k)
    have hbad := finite_decode_bad hc hg (hB p)
    have hfiber := (localMaps_good h b).1 k
    have hr : (range g).Finite := (hbad.union hfiber).subset fun x hx => by
      obtain ⟨n, rfl⟩ := hx
      have hga : g n ≤ a := (ha _ (mem_range_self n)).le
      by_cases he : decode B (g n) = localMaps h b (g n)
      · exact Or.inr ⟨hga.trans hab.le, he.symm.trans (e n).2⟩
      · exact Or.inl ⟨hga, he⟩
    exact (infinite_range_of_injective hginj) hr
  have : Uncountable X := h.1
  apply not_countable (α := X)
  exact countable_univ_iff.mp ((countable_iUnion fun k => (finiteFiber k).countable).mono
    (fun x _ => mem_iUnion.mpr ⟨decode B x, rfl⟩))

end Graphs

private theorem diff_chain {Y : Type u} (A B C : Set Y) :
    Diff A C ⊆ Diff A B ∪ Diff B C := by
  intro x hx
  simp only [Diff, mem_union, mem_sdiff] at *
  tauto

private theorem diff_trim {Y : Type u} (A B U : Set Y) :
    Diff (A ∩ U) (B ∩ U) = Diff A B ∩ U := by
  ext x
  simp only [Diff, mem_union, mem_sdiff, mem_inter_iff]
  tauto

section Counterexamples

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

private def graphTree (h : OmegaOneOrder X) : Set (Node (Grid X)) :=
  {n | n.2 ⊆ Iio n.1 ∧ (Diff n.2 (graphAt h n.1)).Finite}

private theorem graphNode (h : OmegaOneOrder X) (p : Grid X) :
    (p, graphAt h p) ∈ graphTree h :=
  ⟨graphAt_subset h p, by simp [Diff]⟩

private theorem graphTree_spec (h : OmegaOneOrder X) : BinaryTree (graphTree h) := by
  refine ⟨fun _ hn => hn.1, fun p => ⟨_, graphNode h p⟩, ?_, ?_, ?_⟩
  · rintro ⟨p, A⟩ hp ⟨q, B⟩ ⟨hpq, hB⟩
    change B = A ∩ Iio q at hB
    subst B
    refine ⟨inter_subset_right, ?_⟩
    have hd₁ : (Diff (A ∩ Iio q) (graphAt h p ∩ Iio q)).Finite := by
      rw [diff_trim]
      exact hp.2.subset inter_subset_left
    have hd₂ : (Diff (graphAt h p ∩ Iio q) (graphAt h q)).Finite := by
      have he : graphAt h q ∩ Iio q = graphAt h q :=
        inter_eq_left.mpr (graphAt_subset h q)
      rw [← he, diff_trim]
      exact (graphAt_coherent h p q).subset fun x hx =>
        ⟨hx.1, hx.2.trans_le hpq, hx.2⟩
    exact (hd₁.union hd₂).subset (diff_chain _ _ _)
  · rintro ⟨p, A⟩ hp ⟨q, B⟩ hq
    have hc := graphAt_coherent h p q
    have hB : (Diff (graphAt h q) B).Finite := by
      simpa only [Diff, union_comm] using hq.2
    refine ((hp.2.union hc).union hB).subset ?_
    intro x hx
    rcases diff_chain A (graphAt h p) B hx.1 with ha | hrest
    · exact Or.inl (Or.inl ha)
    rcases diff_chain (graphAt h p) (graphAt h q) B hrest with hb | hb
    · exact Or.inl (Or.inr ⟨hb, hx.2⟩)
    · exact Or.inr hb
  · intro p A B hp hB hd
    have hswap : (Diff B A).Finite := by
      simpa only [Diff, union_comm] using hd
    exact ⟨hB, (hswap.union hp.2).subset (diff_chain _ _ _)⟩

private theorem graphTree_noBranch (h : OmegaOneOrder X) :
    ¬ HasBranch (graphTree h) := by
  rintro ⟨B, hB⟩
  apply noApprox h B
  intro p
  have hm := (hB p).2
  change (Diff (B ∩ Iio p) (graphAt h p)).Finite at hm
  have he : graphAt h p ∩ Iio p = graphAt h p :=
    inter_eq_left.mpr (graphAt_subset h p)
  rw [← diff_trim, he]
  exact hm

private theorem graphTree_notSuslin (h : OmegaOneOrder X) :
    ¬ Suslin (graphTree h) := by
  classical
  have hex (x : X) : ∃ y, x < y := by
    obtain ⟨y, hy⟩ := strictBound h (countable_singleton x)
    exact ⟨y, hy x (mem_singleton x)⟩
  let next x := Classical.choose (hex x)
  have hnext (x : X) : x < next x := Classical.choose_spec (hex x)
  let height x := point (next x) 0
  let node x : Node (Grid X) := (height x, graphAt h (height x))
  let maps x := localMaps h (next x)
  -- At comparable nodes with the same value, a later occurrence gives
  -- a strictly larger count in that fiber.
  let color x := (maps x x, (fiber x (maps x) (maps x x)).ncard)
  have full (x z : X) (hz : z ≤ x) (k : ℕ) : point z k ∈ Iio (height x) :=
    point_lt (hz.trans_lt (hnext x)) k 0
  have memGraph (x z : X) (hz : z ≤ x) (k : ℕ) :
      point z k ∈ (node x).2 ↔ k = maps x z :=
    and_iff_right (full x z hz k)
  have comparable (x y : X) (hxy : x < y) (hc : color x = color y) :
      ¬ (Extends (node x) (node y) ∨ Extends (node y) (node x)) := by
    intro he
    have agree (z : X) (hz : z ≤ x) : maps x z = maps y z := by
      have hm : point z (maps x z) ∈ (node x).2 := (memGraph x z hz _).2 rfl
      apply (memGraph y z (hz.trans hxy.le) _).1
      rcases he with hExt | hExt
      · rw [hExt.2]
        exact ⟨hm, full y z (hz.trans hxy.le) _⟩
      · rw [hExt.2] at hm
        exact hm.1
    have hk : maps x x = maps y y := congrArg Prod.fst hc
    have hn : (fiber x (maps x) (maps x x)).ncard =
        (fiber y (maps y) (maps y y)).ncard := congrArg Prod.snd hc
    have hs : fiber x (maps x) (maps x x) ⊂ fiber y (maps y) (maps y y) := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        exact ⟨hz.1.trans hxy.le, (agree z hz.1).symm.trans (hz.2.trans hk)⟩
      · intro heq
        have hy : y ∈ fiber y (maps y) (maps y y) := ⟨le_rfl, rfl⟩
        rw [← heq] at hy
        exact (not_le_of_gt hxy) hy.1
    have hfinite : (fiber y (maps y) (maps y y)).Finite :=
      ((localMaps_good h (next y)).1 _).subset
        fun _ hz => ⟨hz.1.trans (hnext y).le, hz.2⟩
    exact (ne_of_lt (ncard_lt_ncard hs hfinite)) hn
  have hColor : ∃ c : ℕ × ℕ, ¬ {x | color x = c}.Countable := by
    by_contra! hc
    have : Uncountable X := h.1
    apply not_countable (α := X)
    exact countable_univ_iff.mp ((countable_iUnion hc).mono
      (fun x _ => mem_iUnion.mpr ⟨color x, rfl⟩))
  obtain ⟨c, hc⟩ := hColor
  let C := {x | color x = c}
  have antic (x y : C) (hxy : x.val ≠ y.val) :
      ¬ (Extends (node x) (node y) ∨ Extends (node y) (node x)) := by
    rcases lt_or_gt_of_ne hxy with hl | hl
    · exact comparable x y hl (x.2.trans y.2.symm)
    · exact fun he => comparable y x hl (y.2.trans x.2.symm) he.symm
  intro hs
  have hA := hs.2 (node '' C) (by
    rintro _ ⟨x, _, rfl⟩
    exact graphNode h (height x)) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne he
    exact antic ⟨x, hx⟩ ⟨y, hy⟩ (fun hxy => hne (congrArg node hxy)) (Or.inl he))
  have : Countable (node '' C) := hA
  apply hc
  exact Function.Injective.countable
    (f := fun x : C => (⟨node x, mem_image_of_mem node x.2⟩ : node '' C)) (by
      intro x y heq
      apply Subtype.ext
      by_contra hxy
      have he : node x = node y := congrArg Subtype.val heq
      apply antic x y hxy
      left
      rw [← he]
      exact ⟨le_rfl, (inter_eq_left.mpr (graphAt_subset h (height x))).symm⟩)

private noncomputable def bit (B : Set (Grid X)) (x : Grid X) : ℕ := by
  classical
  exact if x ∈ B then 1 else 0

omit [WellFoundedLT X] [LinearOrder X] in
private theorem bit_one {B : Set (Grid X)} {x : Grid X} : bit B x = 1 ↔ x ∈ B := by
  classical
  by_cases hx : x ∈ B <;> simp [bit, hx]

private theorem handbook_counterexample (h : OmegaOneOrder X) :
    ¬ HandbookClaim.{u} := by
  classical
  intro handbook
  let J : Set (Set (Grid X)) := {a | a.Countable}
  have hJ : PIdeal J := by
    refine ⟨fun _ ha => ha, fun _ ha => ha.countable, fun _ _ hab hb =>
      (show Set.Countable _ from hb).mono hab, fun _ ha _ hb => Set.Countable.union ha hb, ?_⟩
    intro s hs
    refine ⟨⋃ n, s n, countable_iUnion hs, fun n => ?_⟩
    exact finite_empty.subset (sdiff_eq_empty.mpr (subset_iUnion s n)).le
  have hbound (a : J) : ∃ p : Grid X, (a : Set (Grid X)) ⊆ Iio p :=
    strictBound (grid_omega h) a.2
  let level (a : J) := Classical.choose (hbound a)
  have below (a : J) : (a : Set (Grid X)) ⊆ Iio (level a) :=
    Classical.choose_spec (hbound a)
  let f (a : J) (x : {x // x ∈ (a : Set (Grid X))}) :=
    bit (graphAt h (level a)) x.val
  have hf : Coherent f := by
    intro a b
    refine (graphAt_coherent h (level a) (level b)).subset ?_
    rintro x ⟨ha, hb, hne⟩
    refine ⟨?_, below a ha, below b hb⟩
    by_cases hxa : x ∈ graphAt h (level a) <;> by_cases hxb : x ∈ graphAt h (level b)
    · exact False.elim (hne (by simp [f, bit, hxa, hxb]))
    · exact Or.inl ⟨hxa, hxb⟩
    · exact Or.inr ⟨hxb, hxa⟩
    · exact False.elim (hne (by simp [f, bit, hxa, hxb]))
  rcases handbook (Grid X) J hJ f hf with ⟨D, hD, hfin⟩ | ⟨g, hg⟩
  · have hDi : D.Infinite := fun hd => hD hd.countable
    let e := hDi.natEmbedding D
    let v : ℕ → Grid X := fun n => (e n).val
    have hv : Function.Injective v := fun _ _ he => e.injective (Subtype.ext he)
    let a : J := ⟨range v, countable_range v⟩
    apply infinite_range_of_injective hv
    refine ((hfin a 0).union (hfin a 1)).subset ?_
    rintro x ⟨n, rfl⟩
    have hna : v n ∈ (a : Set (Grid X)) := mem_range_self n
    have hnD : v n ∈ D := (e n).2
    by_cases hm : v n ∈ graphAt h (level a)
    · exact Or.inr ⟨hnD, hna, by simp [f, bit, hm]⟩
    · exact Or.inl ⟨hnD, hna, by simp [f, bit, hm]⟩
  · let B : Set (Grid X) := {x | g x = 1}
    apply noApprox h B
    intro p
    let a : J := ⟨Iio p, (grid_omega h).2 p⟩
    have he : (Diff B (graphAt h (level a)) ∩ Iio p).Finite := by
      refine (hg a).subset ?_
      intro x hx
      refine ⟨hx.2, ?_⟩
      intro he
      have hb : x ∈ B ↔ x ∈ graphAt h (level a) := by
        change g x = 1 ↔ x ∈ graphAt h (level a)
        rw [he]
        exact bit_one
      rcases hx.1 with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
      · exact hb₂ (hb.mp hb₁)
      · exact hb₂ (hb.mpr hb₁)
    refine (he.union (graphAt_coherent h (level a) p)).subset ?_
    intro x hx
    rcases diff_chain B (graphAt h (level a)) (graphAt h p) hx.1 with hd | hd
    · exact Or.inl ⟨hd, hx.2⟩
    · exact Or.inr ⟨hd, below a hx.2, hx.2⟩

end Counterexamples

private theorem omegaOne : OmegaOneOrder (ω₁ : Ordinal.{u}).ToType := by
  rw [← Cardinal.ord_aleph]
  constructor
  · apply Cardinal.aleph0_lt_mk_iff.mp
    simpa only [Cardinal.mk_toType, Cardinal.card_ord] using
      (Cardinal.aleph0_lt_aleph_one : (ℵ₀ : Cardinal.{u}) < ℵ₁)
  · intro a
    have hlt := Cardinal.mk_Iio_lt a (by simp [Cardinal.mk_toType])
    exact Cardinal.le_aleph0_iff_set_countable.mp
      (Cardinal.lt_aleph_one_iff.mp (by
        simpa only [Cardinal.mk_toType, Cardinal.card_ord] using hlt))

end OMA.S_mo_145135

open OMA.S_mo_145135

theorem OMA.solution : type_of% @OMA.S_mo_145135.main := by
  refine ⟨fun _ => handbook_counterexample omegaOne, fun _ branch => ?_, fun dichotomy => ?_⟩
  · exact graphTree_noBranch omegaOne
      (branch _ (grid_omega omegaOne) _ (graphTree_spec omegaOne))
  · rcases dichotomy _ (grid_omega omegaOne) _ (graphTree_spec omegaOne) with hs | hb
    · exact graphTree_notSuslin omegaOne hs
    · exact graphTree_noBranch omegaOne hb
