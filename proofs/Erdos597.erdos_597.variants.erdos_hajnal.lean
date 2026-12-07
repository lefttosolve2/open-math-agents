import FormalConjectures.ErdosProblems.«597»

open Set Ordinal Cardinal
universe u
namespace EH597

private abbrev W := (ω₁ : Ordinal.{u}).ToType
private abbrev V := (ω : Ordinal.{u}).ToType

private lemma w_big : ¬ (univ : Set W.{u}).Countable := by
  rw [← le_aleph0_iff_set_countable, mk_univ, mk_toType, card_omega]
  exact not_le.2 aleph0_lt_aleph_one

private lemma w_iic (x : W) : (Iic x).Countable := by
  have h : (Iio x).Countable := le_aleph0_iff_set_countable.1 <| lt_aleph_one_iff.1 <| by simpa [W] using mk_Iio_lt x (by simp [W])
  simpa only [Iio_insert] using h.insert x

private instance : Countable V.{u} := mk_le_aleph0_iff.1 (by simp [V])

private lemma big_diff {α : Type*} {X T : Set α} (hX : ¬ X.Countable) (hT : T.Countable) : ¬ (X \ T).Countable :=
  fun h => hX <| (h.union hT).mono fun x hx => by by_cases ht : x ∈ T <;> simp [hx, ht]

private lemma thin {α β : Type*} (X : Set α) (hX : ¬ X.Countable) (F : α → Finset β) :
    ∃ (Y : Set α) (r : Finset β), Y ⊆ X ∧ ¬ Y.Countable ∧ ∀ b ∉ r, {x ∈ Y | b ∈ F x}.Countable := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ¬ {x ∈ X | (F x).card = n}.Countable := by
    by_contra! h; exact hX <| (countable_iUnion h).mono (by intro a ha; exact mem_iUnion.2 ⟨(F a).card, ha, rfl⟩)
  let U := {x ∈ X | (F x).card = n}
  let P (k : ℕ) := ∃ r : Finset β, r.card = k ∧ ¬ {x ∈ U | r ⊆ F x}.Countable
  obtain ⟨r, hr, hY⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le n) ⟨∅, rfl, by simpa [U] using hn⟩
  refine ⟨_, r, fun _ hx => hx.1.1, hY, fun b hb => by_contra fun H => ?_⟩
  let T := {x ∈ U | insert b r ⊆ F x}
  have ht : ¬ T.Countable := fun h => H (h.mono (by intro _ hx; exact ⟨hx.1.1, Finset.insert_subset_iff.2 ⟨hx.2, hx.1.2⟩⟩))
  obtain ⟨x, hx⟩ : T.Nonempty := nonempty_iff_ne_empty.2 fun h => ht (h ▸ countable_empty)
  exact Nat.findGreatest_is_greatest (P := P) (by rw [Finset.card_insert_of_notMem hb, hr]; omega)
    ((Finset.card_le_card hx.2).trans_eq hx.1.2) ⟨_, rfl, ht⟩

private lemma pick {D : Type*} [LinearOrder D] [WellFoundedLT D] (hc : ∀ d : D, (Iio d).Countable) {α : Type*}
    (X : D → Set α) (hX : ∀ d, ¬ (X d).Countable) (B : D → α → D → Set α) (hB : ∀ i a, a ∈ X i → ∀ j, (B i a j).Countable) :
    ∃ f : D → α, (∀ i, f i ∈ X i) ∧ ∀ i j, i < j → f j ∉ B i (f i) j := by
  classical
  have step (j : D) (g : ∀ i, i < j → X i) : ∃ x : X j, ∀ i (h : i < j), x.1 ∉ B i (g i h).1 j := by
    have : Countable (Iio j) := hc j
    have hT : (⋃ i : Iio j, B i.1 (g i.1 i.2).1 j).Countable := countable_iUnion fun i => hB _ _ (g _ i.2).2 _
    obtain ⟨x, hx, hn⟩ := not_subset.1 fun h => hX j (hT.mono h)
    exact ⟨⟨x, hx⟩, fun i hi hm => hn (mem_iUnion.2 ⟨⟨i, hi⟩, hm⟩)⟩
  let f : (j : D) → X j := wellFounded_lt.fix fun j g => (step j g).choose
  refine ⟨fun j => (f j).1, fun j => (f j).2, fun i j hij => ?_⟩
  have heq : f j = (step j fun i _ => f i).choose := WellFounded.fix_eq ..
  exact show (f j).1 ∉ B i (f i).1 j from by nth_rw 1 [heq]; exact (step j fun i _ => f i).choose_spec i hij

private lemma emb_big {X : Set W.{u}} (hX : ¬ X.Countable) : ∃ f : W.{u} → W.{u}, StrictMono f ∧ ∀ x, f x ∈ X := by
  have h : typeLT W ≤ typeLT X := ((type_toType _).trans (ord_aleph 1).symm).trans_le <|
    ord_le.2 (by simpa only [card_type, aleph_one_le_iff, lt_iff_not_ge, le_aleph0_iff_set_countable] using hX)
  obtain ⟨e⟩ := type_le_iff'.1 h
  exact ⟨fun x => (e x).1, fun _ _ h => e.map_rel_iff.2 h, fun x => (e x).2⟩

private lemma emb_inf {X : Set W.{u}} (hX : X.Infinite) : ∃ f : V.{u} → W.{u}, StrictMono f ∧ ∀ x, f x ∈ X := by
  have := hX.to_subtype
  obtain ⟨e⟩ := type_le_iff'.1 (show typeLT V.{u} ≤ typeLT X by rw [type_toType, ← ord_aleph0, ord_le, card_type]; exact aleph0_le_mk _)
  exact ⟨fun x => (e x).1, fun _ _ h => e.map_rel_iff.2 h, fun x => (e x).2⟩

private abbrev Edge := W.{u} → W.{u} → W.{u} → W.{u} → Prop

private lemma rectangle (E : Edge.{u}) (hsym : ∀ i a j b, E i a j b → E j b i a) (hloop : ∀ i a, ¬ E i a i a)
    (hn : ∀ i a j b k c, E i a j b → E i a k c → ¬ E j b k c) :
    ∃ (f : V.{u} → W.{u}) (c : V.{u} → W.{u} → W.{u}), StrictMono f ∧ (∀ i, StrictMono (c i)) ∧ ∀ i a j b, ¬ E (f i) (c i a) (f j) (c j b) := by
  classical
  by_contra h
  have row (i : W.{u}) : ∃ X : Set W.{u}, ¬ X.Countable ∧ ∀ a ∈ X, {b ∈ X | E i a i b}.Countable := by
    by_cases hex : ∃ t, ¬ {b | E i t i b}.Countable
    · obtain ⟨t, ht⟩ := hex
      exact ⟨{b | E i t i b}, ht, fun a ha => countable_empty.mono fun b hb => (hn i t i a i b ha hb.1 hb.2).elim⟩
    · push Not at hex; exact ⟨univ, w_big, fun a _ => (hex a).mono fun _ h => h.2⟩
  choose X hX hrow using row
  have hD (i a : W.{u}) : {j | ¬ {b ∈ X j | E i a j b}.Countable}.Finite := by_contra fun hi => by
    obtain ⟨f, hf, hmem⟩ := emb_inf hi
    choose c hc hm using fun j : V.{u} => emb_big (X := {b ∈ X (f j) | E i a (f j) b}) (hmem j)
    exact h ⟨f, c, hf, hc, fun j b k d => hn _ _ _ _ _ _ (hm j b).2 (hm k d).2⟩
  let F (i a : W.{u}) := (hD i a).toFinset
  choose Y r hYX hY hr using fun i : W.{u} => thin (X i) (hX i) (F i)
  obtain ⟨f, hf, hfree⟩ : ∃ f : V.{u} → W.{u}, StrictMono f ∧ ∀ i j, i ≠ j → f j ∉ r (f i) := by
    obtain ⟨Z, s, _, hZ, hrare⟩ := thin univ w_big r
    let U := Z \ (↑s : Set W)
    have hU : ¬ U.Countable := big_diff hZ s.finite_toSet.countable
    let B (a : W.{u}) := Iic a ∪ (↑(r a) : Set W) ∪ {x ∈ Z | a ∈ r x}
    obtain ⟨f, hf, hb⟩ := pick (D := V.{u}) (fun _ => to_countable _) (fun _ => U) (fun _ => hU)
      (fun _ a _ => B a) (fun _ a ha _ => ((w_iic a).union (r a).finite_toSet.countable).union (hrare a ha.2))
    refine ⟨f, fun i j hij => lt_of_not_ge fun hle => hb i j hij (.inl (.inl hle)), fun i j hij hm => ?_⟩
    exact (lt_or_gt_of_ne hij).elim (fun hl => hb i j hl (.inl (.inr hm))) fun hl => hb j i hl (.inr ⟨(hf i).1, hm⟩)
  let T (i j : V.{u}) := if i = j then (∅ : Set W.{u}) else {a ∈ Y (f i) | f j ∈ F (f i) a}
  have ht (i j : V.{u}) : (T i j).Countable := by
    by_cases he : i = j <;> [simp [T, he]; simpa [T, he] using hr (f i) (f j) (hfree i j he)]
  let U (i : V.{u}) := Y (f i) \ ⋃ j, T i j
  have hlex (d : W.{u} ×ₗ V.{u}) : (Iio d).Countable :=
    Set.Countable.mono (by intro e he; exact ⟨ofLex e, ⟨(Prod.Lex.lt_iff.1 he).elim le_of_lt fun h => h.1.le, trivial⟩, rfl⟩)
      (((w_iic (ofLex d).1).prod (countable_univ (α := V.{u}))).image toLex)
  have hsp (i : V.{u}) (a : W.{u}) (ha : a ∈ U i) (j : V.{u}) : {b ∈ U j | E (f i) a (f j) b}.Countable := by
    have hsub (j : V.{u}) : U j ⊆ X (f j) := fun _ hb => hYX _ hb.1
    refine Set.Countable.mono (by intro _ hb; exact ⟨hsub _ hb.1, hb.2⟩) (?_ : {b ∈ X (f j) | E (f i) a (f j) b}.Countable)
    by_cases he : i = j
    · subst j; exact hrow _ _ (hsub _ ha)
    · exact by_contra fun H => ha.2 (mem_iUnion.2 ⟨j, by simpa [T, F, he] using And.intro ha.1 ((hD ..).mem_toFinset.2 H)⟩)
  obtain ⟨c, hc, hb⟩ := pick hlex (fun d => U (ofLex d).2) (fun d => big_diff (hY _) (countable_iUnion (ht _)))
    (fun d a e => Iic a ∪ {b ∈ U (ofLex e).2 | E (f (ofLex d).2) a (f (ofLex e).2) b})
    (fun d a ha e => (w_iic a).union (hsp _ _ ha _))
  refine h ⟨f, fun i a => c (toLex (a, i)), hf,
    fun i a b hab => lt_of_not_ge fun hn => hb _ _ (Prod.Lex.toLex_lt_toLex.2 (.inl hab)) (.inl hn), fun i a j b he => ?_⟩
  rcases lt_trichotomy (toLex (a, i)) (toLex (b, j)) with h1 | h1 | h1
  · exact hb _ _ h1 (.inr ⟨hc _, he⟩)
  · obtain rfl : j = i := (congrArg (fun x => (ofLex x).2) h1).symm
    obtain rfl : b = a := (congrArg (fun x => (ofLex x).1) h1).symm
    exact hloop _ _ he
  · exact hb _ _ h1 (.inr ⟨hc _, hsym _ _ _ _ he⟩)

end EH597

open Set Ordinal Cardinal EH597 in
theorem OMA.solution : type_of% @Erdos597.erdos_597.variants.erdos_hajnal := by
  classical
  intro red blue hcomp
  by_cases hex : ∃ s, blue.IsClique s ∧ #s = 3
  · exact .inr hex
  left
  let A := (ω₁ ^ 2).ToType
  obtain ⟨e⟩ := Ordinal.type_eq.1 (show typeLT (W ×ₗ W) = typeLT A by
    change type (Prod.Lex (α := W) (β := W) (· < ·) (· < ·)) = _
    rw [type_prod_lex, type_toType, type_toType]; simp [pow_two])
  let loc (i a : W) : A := e (toLex (i, a))
  obtain ⟨f, c, hf, hc, hnone⟩ := rectangle (fun i a j b => blue.Adj (loc i a) (loc j b))
    (fun _ _ _ _ h => h.symm) (fun _ _ h => h.ne rfl) fun i a j b k c hx hy hz => hex <| by
      let F : Finset A := {loc i a, loc j b, loc k c}
      refine ⟨(F : Set A), fun a ha b hb hab => ?_, by simp [F, hx.ne, hy.ne, hz.ne]⟩
      simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact hx | exact hx.symm | exact hy | exact hy.symm | exact hz | exact hz.symm | exact (hab rfl).elim
  let g (x : V ×ₗ W) : A := loc (f (ofLex x).1) (c (ofLex x).1 (ofLex x).2)
  have hg : StrictMono g := fun x y h => e.map_rel_iff.2 <| Prod.Lex.toLex_lt_toLex.2 <|
    (Prod.Lex.lt_iff.1 h).elim (fun h => .inl (hf h)) fun ⟨he, h⟩ => .inr ⟨congrArg f he, by simp only [he]; exact hc _ h⟩
  refine ⟨range g, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    exact (show (red ⊔ blue).Adj (g x) (g y) by rw [hcomp.sup_eq_top]; exact hne).resolve_right (hnone _ _ _ _)
  · rw [← (hg.orderIso g).toRelIsoLT.ordinalType_congr]
    change type (Prod.Lex (α := V) (β := W) (· < ·) (· < ·)) = _
    rw [type_prod_lex, type_toType, type_toType]
