import OMAReductions.R_Erdos1169_erdos_1169_variants_finite_blue_target_R1

/-!
# Proof of Erdos1169.erdos_1169.variants.finite_blue_target.R1.H2

Specializes Hajnal's free transversal lemma (Lemma 3 of A. Hajnal, A Negative Partition
Relation, Proc. Natl. Acad. Sci. USA 68 (1971), 142-144) to countable families below
a height bound in `omega_1`.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1169.erdos_1169.variants.hajnal_under_ch.lean (via LTS Wiki)
namespace HajnalTransversal

open Set

variable {A : Type*} [LinearOrder A]

def OnePerColumn (X : Set (A × A)) : Prop :=
  X.InjOn Prod.snd

def DoubleLimit (Y : Set (A × A)) (μ : A) : Prop :=
  (Iio μ).Nonempty ∧ ∀ b < μ, ∃ c, b < c ∧ c < μ ∧
    ∀ a < μ, ∃ t, a < t ∧ t < μ ∧ (t, c) ∈ Y

def FreeFor (F : A × A → Set (A × A)) (X : Set (A × A)) : Prop :=
  ∀ ⦃p q⦄, p ∈ X → q ∈ X → p ∉ F q

private theorem finiteBound {μ b : A} (hb : b < μ) {s : Set A} (hs : s.Finite) :
    ∃ t, b ≤ t ∧ t < μ ∧ ∀ x ∈ s, x < μ → x ≤ t := by
  let S := insert b (s ∩ Iio μ)
  have hS : S.Finite := (hs.subset inter_subset_left).insert b
  obtain ⟨t, ht⟩ := hS.exists_maximal (show S.Nonempty from ⟨b, mem_insert _ _⟩)
  refine ⟨t, le_of_not_gt fun h => not_lt_of_ge (ht.2 (mem_insert _ _) h.le) h,
    ?_, fun x hx hxμ => le_of_not_gt fun h =>
      not_lt_of_ge (ht.2 (mem_insert_of_mem _ ⟨hx, hxμ⟩) h.le) h⟩
  rcases ht.1 with rfl | ht'
  · exact hb
  · exact ht'.2

omit [LinearOrder A] in
private theorem finiteForbidden {ι : Type*} [Finite ι] (F : A × A → Set (A × A))
    (hF : ∀ p, OnePerColumn (F p)) (q : ι → A × A) (c : A) :
    {t | ∃ i, (t, c) ∈ F (q i)}.Finite := by
  have h : ∀ i, ({t | (t, c) ∈ F (q i)} : Set A).Finite := by
    intro i
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact congrArg Prod.fst (hF (q i) hx hy rfl)
  simpa only [← Set.ofPred_exists] using Set.finite_iUnion h

theorem restrict_doubleLimit (F : A × A → Set (A × A))
    (hF : ∀ p, OnePerColumn (F p)) {ι : Type*} [Finite ι] (q : ι → A × A)
    {Y : Set (A × A)} {b μ : A} (hY : DoubleLimit Y μ) (hb : b < μ) :
    DoubleLimit {p ∈ Y | b < p.1 ∧ b < p.2 ∧ ∀ i, p ∉ F (q i)} μ := by
  refine ⟨hY.1, fun u hu => ?_⟩
  obtain ⟨c, huc, hcμ, hcol⟩ := hY.2 (max u b) (max_lt hu hb)
  refine ⟨c, (le_max_left _ _).trans_lt huc, hcμ, fun a ha => ?_⟩
  obtain ⟨w, hwab, hwμ, hw⟩ := finiteBound (max_lt ha hb) (finiteForbidden F hF q c)
  obtain ⟨t, hwt, htμ, hty⟩ := hcol w hwμ
  refine ⟨t, (le_max_left _ _).trans hwab |>.trans_lt hwt, htμ, hty,
    (le_max_right _ _).trans hwab |>.trans_lt hwt, (le_max_right _ _).trans_lt huc, ?_⟩
  exact fun i ht => not_lt_of_ge (hw t ⟨i, ht⟩ htμ) hwt

theorem top_ladder (F : A × A → Set (A × A)) (hF : ∀ p, OnePerColumn (F p))
    {μ : A} (e : ℕ → A) (he : ∀ n, e n < μ) (Y : ℕ → Set (A × A))
    (hY : ∀ n, DoubleLimit (Y n) μ) :
    ∃ p : ℕ → A × A,
      (∀ n, p n ∈ Y n ∧ e n < (p n).2 ∧ (p n).2 < (p n).1 ∧ (p n).1 < μ) ∧
      StrictMono (fun n => (p n).2) ∧
      ∀ i j, i < j → p j ∉ F (p i) := by
  classical
  let Below := {p : A × A // p.2 < μ}
  let spec (n : ℕ) (prev : ∀ i < n, Below) (p : Below) : Prop :=
    p.1 ∈ Y n ∧ e n < p.1.2 ∧ p.1.2 < p.1.1 ∧ p.1.1 < μ ∧
      ∀ (i : ℕ) (hi : i < n), (prev i hi).1.2 < p.1.2 ∧ p.1 ∉ F (prev i hi).1
  have hpick (n : ℕ) (prev : ∀ i < n, Below) : ∃ p, spec n prev p := by
    let prevCol : Fin n → A := fun i => (prev i i.2).1.2
    obtain ⟨b, hen, hbμ, hb⟩ := finiteBound (he n) (Set.finite_range prevCol)
    let q : Fin n → A × A := fun i => (prev i i.2).1
    have hR := restrict_doubleLimit F hF q (hY n) hbμ
    obtain ⟨c, hbc, hcμ, hcol⟩ := hR.2 b hbμ
    obtain ⟨t, hct, htμ, htY, _, _, htF⟩ := hcol c hcμ
    refine ⟨⟨(t, c), hcμ⟩, htY, hen.trans_lt hbc, hct, htμ, fun i hi => ⟨?_, htF ⟨i, hi⟩⟩⟩
    exact (hb _ ⟨⟨i, hi⟩, rfl⟩ (prev i hi).2).trans_lt hbc
  let step (n : ℕ) (prev : ∀ i < n, Below) : Below := (hpick n prev).choose
  let p : ℕ → Below := Nat.lt_wfRel.wf.fix step
  have hp (n : ℕ) : spec n (fun i _ => p i) (p n) := by
    have h : p n = step n (fun i _ => p i) := WellFounded.fix_eq _ _ _
    rw [h]
    exact (hpick n (fun i _ => p i)).choose_spec
  exact ⟨fun n => (p n).1, fun n => ⟨(hp n).1, (hp n).2.1, (hp n).2.2.1, (hp n).2.2.2.1⟩,
    fun _ _ h => ((hp _).2.2.2.2 _ h).1, fun _ _ h => ((hp _).2.2.2.2 _ h).2⟩

private theorem doubleLimit_mono {Y Z : Set (A × A)} {μ : A} (h : DoubleLimit Y μ)
    (hYZ : Y ⊆ Z) : DoubleLimit Z μ := by
  refine ⟨h.1, fun b hb => ?_⟩
  obtain ⟨c, hbc, hcμ, hc⟩ := h.2 b hb
  refine ⟨c, hbc, hcμ, fun a ha => ?_⟩
  obtain ⟨t, hat, htμ, ht⟩ := hc a ha
  exact ⟨t, hat, htμ, hYZ ht⟩

private theorem restrict_finite (F : A × A → Set (A × A))
    (hF : ∀ p, OnePerColumn (F p)) {ι : Type*} [Finite ι] (q : ι → A × A)
    (f : ι → A) {Y : Set (A × A)} {μ : A} (hY : DoubleLimit Y μ) (hf : ∀ i, f i < μ) :
    DoubleLimit {p ∈ Y | ∀ i, f i < p.1 ∧ f i < p.2 ∧ p ∉ F (q i)} μ := by
  refine ⟨hY.1, fun u hu => ?_⟩
  obtain ⟨w, _, hwμ, hw⟩ := finiteBound hu (Set.finite_range f)
  have hR := restrict_doubleLimit F hF q hY hwμ
  have hsubset : {p ∈ Y | w < p.1 ∧ w < p.2 ∧ ∀ i, p ∉ F (q i)} ⊆
      {p ∈ Y | ∀ i, f i < p.1 ∧ f i < p.2 ∧ p ∉ F (q i)} := by
    rintro p ⟨hp, h1, h2, h3⟩
    exact ⟨hp, fun i => ⟨(hw _ ⟨i, rfl⟩ (hf i)).trans_lt h1,
      (hw _ ⟨i, rfl⟩ (hf i)).trans_lt h2, h3 i⟩⟩
  exact (doubleLimit_mono hR hsubset).2 u hu

omit [LinearOrder A] in
private theorem combine (F : A × A → Set (A × A)) {ι : Type*} (X : ι → Set (A × A))
    (hX : ∀ i, OnePerColumn (X i) ∧ FreeFor F (X i))
    (hCross : ∀ i j, i ≠ j → ∀ p ∈ X i, ∀ q ∈ X j, p.2 ≠ q.2 ∧ p ∉ F q) :
    OnePerColumn (⋃ i, X i) ∧ FreeFor F (⋃ i, X i) := by
  constructor
  · intro p hp q hq heq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    by_cases hij : i = j
    · subst j
      exact (hX i).1 hi hj heq
    · exact ((hCross i j hij p hi q hj).1 heq).elim
  · intro p q hp hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    by_cases hij : i = j
    · subst j
      exact (hX i).2 hi hj
    · exact (hCross i j hij p hi q hj).2

universe v

theorem exists_transversal [WellFoundedLT A] (hCount : ∀ μ : A, (Iio μ).Countable)
    (F : A × A → Set (A × A)) (hF : ∀ p, OnePerColumn (F p))
    (hDir : ∀ p q, p ∈ F q → p.1 < q.1 ∧ q.2 < p.2) (μ : A) :
    ∀ {ι : Type v} [Countable ι] (Y : ι → Set (A × A)) (tag : ι → A),
      (∀ i, tag i ≤ μ) → (∀ i, DoubleLimit (Y i) (tag i)) →
      (∀ i, ∀ p ∈ Y i, p.1 < tag i ∧ p.2 < tag i) →
      ∃ X : Set (A × A), X ⊆ ⋃ i, Y i ∧ OnePerColumn X ∧ FreeFor F X ∧
        ∀ i, (X ∩ Y i).Nonempty := by
  classical
  induction μ using WellFounded.induction (wellFounded_lt (α := A)) with
  | h μ ih =>
    intro ι hι Y tag htag hY hBelow
    by_cases hNonempty : (Iio μ).Nonempty
    · by_cases hAbove : ∀ b < μ, ∃ c, b < c ∧ c < μ
      · let : Countable (Iio μ) := hCount μ
        let : Nonempty (Iio μ) := hNonempty.to_subtype
        obtain ⟨e, he⟩ := exists_surjective_nat (Iio μ)
        let T := {i : ι // tag i = μ}
        obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat (Option T)
        let topDemand (n : ℕ) : Set (A × A) :=
          (enumerate n).elim Set.univ (fun i => Y i)
        have hTopDemand n : DoubleLimit (topDemand n) μ := by
          unfold topDemand
          cases enumerate n with
          | none =>
            refine ⟨hNonempty, fun b hb => ?_⟩
            obtain ⟨c, hbc, hcμ⟩ := hAbove b hb
            refine ⟨c, hbc, hcμ, fun a ha => ?_⟩
            obtain ⟨t, hat, htμ⟩ := hAbove a ha
            exact ⟨t, hat, htμ, Set.mem_univ _⟩
          | some i => simpa only [Option.elim_some, ← i.2] using hY i
        obtain ⟨p, hp, hpmono, hpavoid⟩ :=
          top_ladder F hF (fun n => (e n).1) (fun n => (e n).2) topDemand hTopDemand
        let f (n : ℕ) := (p n).2
        have hf n : f n < μ := (hp n).2.2.1.trans (hp n).2.2.2
        have hmono : StrictMono f := hpmono
        have hCover {t : A} (ht : t < μ) : ∃ n, t ≤ f n := by
          obtain ⟨n, hn⟩ := he ⟨t, ht⟩
          have hn' : (e n).1 = t := congrArg Subtype.val hn
          exact ⟨n, hn' ▸ (hp n).2.1.le⟩
        let gap (n : ℕ) := {i : ι // tag i ≤ f n ∧ ∀ k < n, f k < tag i}
        let gapDemand (n : ℕ) (i : gap n) : Set (A × A) :=
          {q ∈ Y i | ∀ k : Fin n, f k < q.1 ∧ f k < q.2 ∧ q ∉ F (p k)}
        have hGap (n : ℕ) := ih (f n) (hf n) (gapDemand n) (fun i => tag i)
          (fun i => i.2.1) (fun i => restrict_finite F hF (fun k : Fin n => p k)
            (fun k : Fin n => f k) (hY i) (fun k => i.2.2 k k.2))
          (fun i q hq => hBelow i q hq.1)
        choose X hXsub hXone hXfree hXhit using hGap
        have hXlow {n : ℕ} {q : A × A} (hq : q ∈ X n) :
            q.1 < f n ∧ q.2 < f n := by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hXsub n hq)
          obtain ⟨h1, h2⟩ := hBelow i q hi.1
          exact ⟨h1.trans_le i.2.1, h2.trans_le i.2.1⟩
        have hXhigh {n k : ℕ} {q : A × A} (hq : q ∈ X n) (hkn : k < n) :
            f k < q.1 ∧ f k < q.2 ∧ q ∉ F (p k) := by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hXsub n hq)
          exact hi.2 ⟨k, hkn⟩
        let part : Option ℕ → Set (A × A) := fun o => o.elim (Set.range p) X
        have hpart (o : Option ℕ) : OnePerColumn (part o) ∧ FreeFor F (part o) := by
          cases o with
          | none =>
            constructor
            · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
              exact congrArg p (hmono.injective hij)
            · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hij
              have hji : f j < f i := (hDir _ _ hij).2
              exact hpavoid j i (hmono.lt_iff_lt.mp hji) hij
          | some n => exact ⟨hXone n, hXfree n⟩
        have hLadderGap {n k : ℕ} {q : A × A} (hq : q ∈ X n) :
            q.2 ≠ f k ∧ q ∉ F (p k) ∧ p k ∉ F q := by
          rcases lt_or_ge k n with hkn | hnk
          · obtain ⟨_, hc, havoid⟩ := hXhigh hq hkn
            exact ⟨hc.ne', havoid, fun h => hc.not_gt (hDir _ _ h).2⟩
          · obtain ⟨hh, hc⟩ := hXlow hq
            have hnk' : f n ≤ f k := hmono.monotone hnk
            exact ⟨(hc.trans_le hnk').ne, fun h => (hc.trans_le hnk').not_gt (hDir _ _ h).2,
              fun h => (hh.trans (hnk'.trans_lt (hp k).2.2.1)).not_gt (hDir _ _ h).1⟩
        have hcross (o o' : Option ℕ) (hne : o ≠ o') (q : A × A) (hq : q ∈ part o)
            (r : A × A) (hr : r ∈ part o') : q.2 ≠ r.2 ∧ q ∉ F r := by
          cases o with
          | none =>
            cases o' with
            | none => exact (hne rfl).elim
            | some n =>
              obtain ⟨k, rfl⟩ := hq
              exact ⟨(hLadderGap hr).1.symm, (hLadderGap hr).2.2⟩
          | some n =>
            cases o' with
            | none =>
              obtain ⟨k, rfl⟩ := hr
              exact ⟨(hLadderGap hq).1, (hLadderGap hq).2.1⟩
            | some m =>
              rcases lt_or_gt_of_ne (fun h => hne (congrArg some h)) with hnm | hmn
              · have hcols := (hXlow hq).2.trans (hXhigh hr hnm).2.1
                exact ⟨hcols.ne, fun h => hcols.not_gt (hDir _ _ h).2⟩
              · have hcols := (hXlow hr).2.trans (hXhigh hq hmn).2.1
                have hrows := (hXlow hr).1.trans (hXhigh hq hmn).1
                exact ⟨hcols.ne', fun h => hrows.not_gt (hDir _ _ h).1⟩
        let U := ⋃ o, part o
        let X' := U ∩ ⋃ i, Y i
        obtain ⟨hUone, hUfree⟩ := combine F part hpart hcross
        refine ⟨X', inter_subset_right, hUone.mono inter_subset_left,
          fun _ _ hq hr => hUfree hq.1 hr.1, fun i => ?_⟩
        rcases lt_or_eq_of_le (htag i) with hi | hi
        · let n := Nat.find (hCover hi)
          let j : gap n := ⟨i, Nat.find_spec (hCover hi), fun k hk =>
            lt_of_not_ge (fun h => not_le_of_gt hk (Nat.find_min' (hCover hi) h))⟩
          obtain ⟨q, hq, hqY⟩ := hXhit n j
          exact ⟨q, ⟨Set.mem_iUnion_of_mem (some n) hq, Set.mem_iUnion_of_mem i hqY.1⟩, hqY.1⟩
        · obtain ⟨n, hn⟩ := henumerate (some ⟨i, hi⟩)
          have hpi : p n ∈ Y i := by simpa only [topDemand, hn, Option.elim_some] using (hp n).1
          exact ⟨p n, ⟨Set.mem_iUnion_of_mem none ⟨n, rfl⟩, Set.mem_iUnion_of_mem i hpi⟩, hpi⟩
      · push Not at hAbove
        obtain ⟨b, hb, hmax⟩ := hAbove
        have hbound i : tag i ≤ b := by
          rcases lt_or_eq_of_le (htag i) with hlt | heq
          · exact le_of_not_gt fun h => hlt.not_ge (hmax _ h)
          · exact (hY i).2 b (heq.symm ▸ hb) |>.elim fun c ⟨hbc, hc, _⟩ =>
              ((show c < μ from heq ▸ hc).not_ge (hmax c hbc)).elim
        exact ih b hb Y tag hbound hY hBelow
    · refine ⟨∅, empty_subset _, Set.injOn_empty _, by simp [FreeFor], fun i => ?_⟩
      obtain ⟨a, ha⟩ := (hY i).1
      exact (hNonempty ⟨a, ha.trans_le (htag i)⟩).elim


end HajnalTransversal

open Cardinal Ordinal in
private theorem countable_below_W (b : (Ordinal.omega.{0} (1 : Ordinal.{0})).ToType) :
    (Set.Iio b).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have h := Cardinal.mk_Iio_lt b (by
    change (Cardinal.mk (Ordinal.omega.{0} (1 : Ordinal.{0})).ToType).ord =
      typeLT (Ordinal.omega.{0} (1 : Ordinal.{0})).ToType
    rw [Cardinal.mk_toType, Ordinal.card_omega, Cardinal.ord_aleph, Ordinal.type_toType])
  simpa only [Cardinal.mk_toType, Ordinal.card_omega] using h

theorem OMA.solution : OMA.R_Erdos1169_erdos_1169_variants_finite_blue_target_R1.H2 := by
  intro F hF hDir μ ι hι Y tag htag hY hBelow
  have : Countable ι := hι
  exact HajnalTransversal.exists_transversal countable_below_W F hF hDir μ Y tag htag hY hBelow
