import OMAStatements.S_mo_464376

open Classical
open OMA.S_mo_464376

namespace Mo464376Proof

/-! ### Section 1. Countable piecewise-linear group of order-automorphisms of `ℚ` -/

private def tentFun (a b x y r : ℚ) : ℚ :=
  if r ≤ a then r
  else if r ≤ x then a + (y - a) / (x - a) * (r - a)
  else if r ≤ b then y + (b - y) / (b - x) * (r - x)
  else r

private lemma tentFun_strictMono {a b x y : ℚ}
    (hax : a < x) (hxb : x < b) (hay : a < y) (hyb : y < b) :
    StrictMono (tentFun a b x y) := by
  intro r s hrs
  have hs1 : 0 < (y - a) / (x - a) := div_pos (sub_pos.mpr hay) (sub_pos.mpr hax)
  have hs2 : 0 < (b - y) / (b - x) := div_pos (sub_pos.mpr hyb) (sub_pos.mpr hxb)
  have hmid_gt_a : ∀ t : ℚ, a < t → a < a + (y - a) / (x - a) * (t - a) := fun t ht => by
    linarith [mul_pos hs1 (sub_pos.mpr ht)]
  have hmid_le_y : ∀ t : ℚ, t ≤ x → a + (y - a) / (x - a) * (t - a) ≤ y := fun t ht => by
    have hle : (y - a) / (x - a) * (t - a) ≤ (y - a) / (x - a) * (x - a) :=
      mul_le_mul_of_nonneg_left (by linarith) hs1.le
    have hxeq : (y - a) / (x - a) * (x - a) = y - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hax.ne')
    linarith
  have hhi_gt_y : ∀ t : ℚ, x < t → y < y + (b - y) / (b - x) * (t - x) := fun t ht => by
    linarith [mul_pos hs2 (sub_pos.mpr ht)]
  have hhi_le_b : ∀ t : ℚ, t ≤ b → y + (b - y) / (b - x) * (t - x) ≤ b := fun t ht => by
    have hle : (b - y) / (b - x) * (t - x) ≤ (b - y) / (b - x) * (b - x) :=
      mul_le_mul_of_nonneg_left (by linarith) hs2.le
    have hbeq : (b - y) / (b - x) * (b - x) = b - y := div_mul_cancel₀ _ (sub_ne_zero.mpr hxb.ne')
    linarith
  unfold tentFun
  by_cases hra : r ≤ a
  · rw [if_pos hra]
    by_cases hsa : s ≤ a
    · rw [if_pos hsa]; exact hrs
    · rw [if_neg hsa]
      have has : a < s := lt_of_not_ge hsa
      by_cases hsx : s ≤ x
      · rw [if_pos hsx]; exact lt_of_le_of_lt hra (hmid_gt_a s has)
      · rw [if_neg hsx]
        by_cases hsb : s ≤ b
        · rw [if_pos hsb]; linarith [hhi_gt_y s (lt_of_not_ge hsx)]
        · rw [if_neg hsb]; exact hrs
  · rw [if_neg hra]
    have har : a < r := lt_of_not_ge hra
    have hsa : ¬ s ≤ a := not_le.mpr (har.trans hrs)
    rw [if_neg hsa]
    by_cases hrx : r ≤ x
    · rw [if_pos hrx]
      by_cases hsx : s ≤ x
      · rw [if_pos hsx]
        have : (y - a) / (x - a) * (r - a) < (y - a) / (x - a) * (s - a) :=
          mul_lt_mul_of_pos_left (by linarith) hs1
        linarith
      · rw [if_neg hsx]
        by_cases hsb : s ≤ b
        · rw [if_pos hsb]
          exact lt_of_le_of_lt (hmid_le_y r hrx) (hhi_gt_y s (lt_of_not_ge hsx))
        · rw [if_neg hsb]; linarith [hmid_le_y r hrx]
    · rw [if_neg hrx]
      have hxr : x < r := lt_of_not_ge hrx
      have hsx : ¬ s ≤ x := not_le.mpr (hxr.trans hrs)
      rw [if_neg hsx]
      by_cases hrb : r ≤ b
      · rw [if_pos hrb]
        by_cases hsb : s ≤ b
        · rw [if_pos hsb]
          have : (b - y) / (b - x) * (r - x) < (b - y) / (b - x) * (s - x) :=
            mul_lt_mul_of_pos_left (by linarith) hs2
          linarith
        · rw [if_neg hsb]; linarith [hhi_le_b r hrb]
      · rw [if_neg hrb, if_neg (not_le.mpr ((lt_of_not_ge hrb).trans hrs))]; exact hrs

private lemma tentFun_leftInv {a b x y : ℚ}
    (hax : a < x) (hxb : x < b) (hay : a < y) (hyb : y < b) (r : ℚ) :
    tentFun a b y x (tentFun a b x y r) = r := by
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hax.ne'
  have hya : y - a ≠ 0 := sub_ne_zero.mpr hay.ne'
  have hbx : b - x ≠ 0 := sub_ne_zero.mpr hxb.ne'
  have hby : b - y ≠ 0 := sub_ne_zero.mpr hyb.ne'
  have hs1 : 0 < (y - a) / (x - a) := div_pos (sub_pos.mpr hay) (sub_pos.mpr hax)
  have hs2 : 0 < (b - y) / (b - x) := div_pos (sub_pos.mpr hyb) (sub_pos.mpr hxb)
  by_cases hra : r ≤ a
  · simp [tentFun, hra]
  · have har : a < r := lt_of_not_ge hra
    by_cases hrx : r ≤ x
    · set w := a + (y - a) / (x - a) * (r - a)
      have htr : tentFun a b x y r = w := by simp [tentFun, hra, hrx, w]
      have hwa : ¬ w ≤ a := not_le.mpr (by linarith [mul_pos hs1 (sub_pos.mpr har)])
      have hwy : w ≤ y := by
        have h1 : (y - a) / (x - a) * (r - a) ≤ (y - a) / (x - a) * (x - a) :=
          mul_le_mul_of_nonneg_left (by linarith) hs1.le
        rw [div_mul_cancel₀ _ hxa] at h1
        linarith
      rw [htr]; unfold tentFun; rw [if_neg hwa, if_pos hwy]
      dsimp only [w]; field_simp; ring
    · have hxr : x < r := lt_of_not_ge hrx
      by_cases hrb : r ≤ b
      · set w := y + (b - y) / (b - x) * (r - x)
        have htr : tentFun a b x y r = w := by simp [tentFun, hra, hrx, hrb, w]
        have hwy : ¬ w ≤ y := not_le.mpr (by linarith [mul_pos hs2 (sub_pos.mpr hxr)])
        have hwa : ¬ w ≤ a := not_le.mpr (hay.trans (lt_of_not_ge hwy))
        have hwb : w ≤ b := by
          have h1 : (b - y) / (b - x) * (r - x) ≤ (b - y) / (b - x) * (b - x) :=
            mul_le_mul_of_nonneg_left (by linarith) hs2.le
          rw [div_mul_cancel₀ _ hbx] at h1
          linarith
        rw [htr]; unfold tentFun; rw [if_neg hwa, if_neg hwy, if_pos hwb]
        dsimp only [w]; field_simp; ring
      · have hbr : b < r := lt_of_not_ge hrb
        have htr : tentFun a b x y r = r := by simp [tentFun, hra, hrx, hrb]
        rw [htr]; unfold tentFun
        rw [if_neg hra, if_neg (not_le.mpr (hyb.trans hbr)), if_neg hrb]

private def tentIso {a b x y : ℚ}
    (hax : a < x) (hxb : x < b) (hay : a < y) (hyb : y < b) : ℚ ≃o ℚ where
  toFun := tentFun a b x y
  invFun := tentFun a b y x
  left_inv := tentFun_leftInv hax hxb hay hyb
  right_inv := tentFun_leftInv hay hyb hax hxb
  map_rel_iff' := (tentFun_strictMono hax hxb hay hyb).le_iff_le

private abbrev TentParam : Type 0 :=
  {t : ℚ × ℚ × ℚ × ℚ // t.1 < t.2.2.1 ∧ t.2.2.1 < t.2.1 ∧ t.1 < t.2.2.2 ∧ t.2.2.2 < t.2.1}

private lemma countable_tentParam : Countable TentParam := inferInstance

private def tentSet : Set (ℚ ≃o ℚ) :=
  Set.range fun t : TentParam => tentIso t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

private def Gpl : Subgroup (ℚ ≃o ℚ) := Subgroup.closure tentSet

private instance countable_Gpl : Countable Gpl := by
  have h1 : tentSet.Countable := Set.countable_range _
  let gen : Set (ℚ ≃o ℚ) := tentSet ∪ Inv.inv '' tentSet
  have _ : Countable gen := (h1.union (h1.image Inv.inv)).to_subtype
  let evalList : List gen → ℚ ≃o ℚ := fun l => (l.map Subtype.val).prod
  have hpinv : ∀ l : List (ℚ ≃o ℚ), (l.reverse.map Inv.inv).prod = l.prod⁻¹ := fun l => by
    induction l with
    | nil => simp
    | cons h t ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, ih]; simp [mul_inv_rev]
  have hsub : (Gpl : Set (ℚ ≃o ℚ)) ⊆ Set.range evalList := fun g hg =>
    Subgroup.closure_induction
      (fun z hz => ⟨[⟨z, Or.inl hz⟩], by simp [evalList]⟩)
      ⟨[], by simp [evalList]⟩
      (fun u v _ _ ⟨lu, hlu⟩ ⟨lv, hlv⟩ =>
        ⟨lu ++ lv, by simp only [evalList, List.map_append, List.prod_append, hlu, hlv]⟩)
      (fun u _ ⟨lu, hlu⟩ => by
        have hmem : ∀ e : gen, e.1⁻¹ ∈ gen := fun e =>
          e.2.elim (fun h => Or.inr ⟨e.1, h, rfl⟩)
            (fun ⟨w, hw, he⟩ => Or.inl (by rw [← he, inv_inv]; exact hw))
        refine ⟨lu.reverse.map fun e => ⟨e.1⁻¹, hmem e⟩, ?_⟩
        have hmap : ((lu.reverse.map fun e : gen => (⟨e.1⁻¹, hmem e⟩ : gen)).map Subtype.val) =
            (lu.map Subtype.val).reverse.map Inv.inv := by
          simp [List.map_reverse, Function.comp_def]
        simp only [evalList, hmap, hpinv, hlu])
      hg
  exact ((Set.countable_range evalList).mono hsub).to_subtype

private lemma exists_gpl_move (F Bad : Finset ℚ) (x : ℚ) (hx : x ∉ F) :
    ∃ (g : Gpl) (y : ℚ),
      (∀ f ∈ F, (g.1 : ℚ ≃o ℚ) f = f) ∧ (g.1 : ℚ ≃o ℚ) x = y ∧ y ∉ Bad := by
  let loSet : Finset ℚ := insert (x - 1) (F.filter (· < x))
  let hiSet : Finset ℚ := insert (x + 1) (F.filter (x < ·))
  let a : ℚ := loSet.max' (Finset.insert_nonempty _ _)
  let b : ℚ := hiSet.min' (Finset.insert_nonempty _ _)
  have hax : a < x := by
    have hmem : a ∈ loSet := Finset.max'_mem loSet _
    rcases Finset.mem_insert.mp hmem with heq | hf
    · linarith
    · exact (Finset.mem_filter.mp hf).2
  have hxb : x < b := by
    have hmem : b ∈ hiSet := Finset.min'_mem hiSet _
    rcases Finset.mem_insert.mp hmem with heq | hf
    · linarith
    · exact (Finset.mem_filter.mp hf).2
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite (hax.trans hxb)
  obtain ⟨y, hyI, hyBad⟩ := (hinf.sdiff Bad.finite_toSet).nonempty
  let tp : TentParam := ⟨(a, b, x, y), hax, hxb, hyI.1, hyI.2⟩
  let g : Gpl := ⟨tentIso hax hxb hyI.1 hyI.2, Subgroup.subset_closure ⟨tp, rfl⟩⟩
  refine ⟨g, y, ?_, ?_, hyBad⟩
  · intro f hf
    have hne : f ≠ x := fun h => hx (h ▸ hf)
    change tentFun a b x y f = f
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfa : f ≤ a :=
        Finset.le_max' loSet f (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hf, hlt⟩))
      simp [tentFun, hfa]
    · have hbf : b ≤ f :=
        Finset.min'_le hiSet f (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hf, hgt⟩))
      unfold tentFun
      rw [if_neg (not_le.mpr ((hax.trans hxb).trans_le hbf)),
        if_neg (not_le.mpr (hxb.trans_le hbf))]
      by_cases hfb : f ≤ b
      · have hfeq : f = b := le_antisymm hfb hbf
        rw [if_pos hfb, hfeq, div_mul_cancel₀ _ (sub_ne_zero.mpr hxb.ne')]; ring
      · rw [if_neg hfb]
  · change tentFun a b x y x = y
    unfold tentFun
    rw [if_neg (not_le.mpr hax), if_pos le_rfl, div_mul_cancel₀ _ (sub_ne_zero.mpr hax.ne')]
    ring

/-! ### Section 2. Finite von Neumann ordinals, `ZFSet` helpers, and abstract forcing -/

private noncomputable def zfImage (f : ZFSet.{0} → ZFSet.{0}) (a : ZFSet.{0}) : ZFSet.{0} :=
  @ZFSet.image f (Classical.allZFSetDefinable fun v => f (v 0)) a

private lemma mem_zfImage {f : ZFSet.{0} → ZFSet.{0}} {a y : ZFSet.{0}} :
    y ∈ zfImage f a ↔ ∃ x ∈ a, f x = y :=
  @ZFSet.mem_image f (Classical.allZFSetDefinable fun v => f (v 0)) a y

private def natOrd : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (natOrd n) (natOrd n)

private lemma natOrd_one : natOrd 1 = oneOrd := by
  ext z; simp [natOrd, oneOrd]

private lemma natOrd_two : natOrd 2 = twoOrd := by
  ext z; simp [natOrd, twoOrd, oneOrd, or_comm]

private lemma rank_natOrd (n : ℕ) : (natOrd n).rank = (n : Ordinal.{0}) := by
  induction n with
  | zero => simp [natOrd]
  | succ n ih =>
    simp only [natOrd, ZFSet.rank_insert, ih, Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    exact max_eq_left le_self_add

private lemma natOrd_injective : Function.Injective natOrd := by
  intro m n h
  have hr : (m : Ordinal.{0}) = (n : Ordinal.{0}) := by
    rw [← rank_natOrd m, ← rank_natOrd n, h]
  exact Nat.cast_injective hr

private lemma mem_natOrd_iff {n : ℕ} {x : ZFSet.{0}} :
    x ∈ natOrd n ↔ ∃ k < n, x = natOrd k := by
  induction n with
  | zero => simp [natOrd]
  | succ n ih =>
    simp only [natOrd, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inr ⟨k, hlt, rfl⟩
      · exact Or.inl rfl

private lemma rank_lt_of_pair_mem_left {a b τ : ZFSet.{0}} (h : ZFSet.pair a b ∈ τ) :
    a.rank < τ.rank := by
  have h1 : a.rank < ({a} : ZFSet.{0}).rank := ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)
  have h2 : ({a} : ZFSet.{0}).rank < (ZFSet.pair a b).rank :=
    ZFSet.rank_lt_of_mem (by simp [ZFSet.pair])
  exact (h1.trans h2).trans (ZFSet.rank_lt_of_mem h)

private lemma rank_lt_of_pair_mem_right {a b τ : ZFSet.{0}} (h : ZFSet.pair a b ∈ τ) :
    b.rank < τ.rank := by
  have h1 : b.rank < ({a, b} : ZFSet.{0}).rank := ZFSet.rank_lt_of_mem (by simp)
  have h2 : ({a, b} : ZFSet.{0}).rank < (ZFSet.pair a b).rank :=
    ZFSet.rank_lt_of_mem (by simp [ZFSet.pair])
  exact (h1.trans h2).trans (ZFSet.rank_lt_of_mem h)

private lemma snoc_mem_set {n : ℕ} {S : Set ZFSet.{0}} {ρ : Fin n → ZFSet.{0}} {x : ZFSet.{0}}
    (hρ : ∀ i, ρ i ∈ S) (hx : x ∈ S) (i : Fin (n + 1)) :
    (Fin.snoc ρ x : Fin (n + 1) → ZFSet.{0}) i ∈ S :=
  Fin.lastCases (by simpa using hx) (fun j => by simpa using hρ j) i

private lemma wfRec_eq {α : Type*}
    (F : ∀ x : ZFSet.{0}, (∀ y : ZFSet.{0}, y.rank < x.rank → α) → α) (x : ZFSet.{0}) :
    (InvImage.wf ZFSet.rank wellFounded_lt).fix F x =
      F x (fun y _ => (InvImage.wf ZFSet.rank wellFounded_lt).fix F y) :=
  WellFounded.fix_eq _ F x

private structure FPoset where
  Cond : Type 0
  le : Cond → Cond → Prop
  one : Cond
  enc : Cond → ZFSet.{0}
  enc_inj : Function.Injective enc
  le_refl : ∀ p : Cond, le p p
  le_trans : ∀ {p q r : Cond}, le p q → le q r → le p r
  le_one : ∀ p : Cond, le p one
  cnt : Countable Cond

private def FCompat (P : FPoset) (p q : P.Cond) : Prop :=
  ∃ r : P.Cond, P.le r p ∧ P.le r q

private def FDense (P : FPoset) (D : Set P.Cond) : Prop :=
  ∀ p : P.Cond, ∃ q ∈ D, P.le q p

private def IsFFilter (P : FPoset) (F : Set P.Cond) : Prop :=
  P.one ∈ F ∧
  (∀ {p q : P.Cond}, p ∈ F → P.le p q → q ∈ F) ∧
  (∀ {p q : P.Cond}, p ∈ F → q ∈ F → ∃ r ∈ F, P.le r p ∧ P.le r q)

private lemma exists_generic_filter (P : FPoset) (fam : Set (Set P.Cond))
    (hcnt : fam.Countable) (hdense : ∀ D ∈ fam, FDense P D) :
    ∃ F : Set P.Cond, IsFFilter P F ∧ ∀ D ∈ fam, ∃ p ∈ F, p ∈ D := by
  by_cases hne : fam.Nonempty
  · obtain ⟨enum, henum⟩ := hcnt.exists_eq_range hne
    have hD : ∀ n : ℕ, FDense P (enum n) := fun n =>
      hdense (enum n) (henum ▸ Set.mem_range_self n)
    let seq : ℕ → P.Cond := fun n =>
      Nat.rec P.one (fun k prev => (hD k prev).choose) n
    have hseq_step : ∀ k : ℕ, P.le (seq (k + 1)) (seq k) := fun k =>
      (hD k (seq k)).choose_spec.2
    have hseq_mem : ∀ k : ℕ, seq (k + 1) ∈ enum k := fun k =>
      (hD k (seq k)).choose_spec.1
    have hseq_anti : ∀ {i j : ℕ}, i ≤ j → P.le (seq j) (seq i) := by
      intro i j hij
      induction hij with
      | refl => exact P.le_refl _
      | @step m _ ih => exact P.le_trans (hseq_step m) ih
    let F : Set P.Cond := {p | ∃ k : ℕ, P.le (seq k) p}
    refine ⟨F, ⟨⟨0, P.le_refl P.one⟩, ?_, ?_⟩, ?_⟩
    · rintro p q ⟨k, hk⟩ hpq; exact ⟨k, P.le_trans hk hpq⟩
    · rintro p q ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
      refine ⟨seq (max k₁ k₂), ⟨max k₁ k₂, P.le_refl _⟩,
        P.le_trans (hseq_anti (le_max_left k₁ k₂)) hk₁,
        P.le_trans (hseq_anti (le_max_right k₁ k₂)) hk₂⟩
    · intro D hDmem
      rw [henum] at hDmem
      obtain ⟨k, rfl⟩ := hDmem
      exact ⟨seq (k + 1), ⟨k + 1, P.le_refl _⟩, hseq_mem k⟩
  · have hemp : fam = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨{p | P.le P.one p}, ⟨P.le_refl _, fun h1 h2 => P.le_trans h1 h2,
      fun h1 h2 => ⟨P.one, P.le_refl _, h1, h2⟩⟩, by simp [hemp]⟩

private def fEq (P : FPoset) (p : P.Cond) (a b : ZFSet.{0}) : Prop :=
  (∀ a' : ZFSet.{0}, ∀ qa : P.Cond, (ha : ZFSet.pair a' (P.enc qa) ∈ a) →
    ∀ r : P.Cond, P.le r p → P.le r qa →
      ∃ s : P.Cond, P.le s r ∧ ∃ b' : ZFSet.{0}, ∃ qb : P.Cond,
        ∃ (_hb : ZFSet.pair b' (P.enc qb) ∈ b), P.le s qb ∧ fEq P s a' b') ∧
  (∀ b' : ZFSet.{0}, ∀ qb : P.Cond, (hb : ZFSet.pair b' (P.enc qb) ∈ b) →
    ∀ r : P.Cond, P.le r p → P.le r qb →
      ∃ s : P.Cond, P.le s r ∧ ∃ a' : ZFSet.{0}, ∃ qa : P.Cond,
        ∃ (_ha : ZFSet.pair a' (P.enc qa) ∈ a), P.le s qa ∧ fEq P s a' b')
termination_by max a.rank b.rank
decreasing_by
  · exact max_lt ((rank_lt_of_pair_mem_left ha).trans_le (le_max_left a.rank b.rank))
      ((rank_lt_of_pair_mem_left _hb).trans_le (le_max_right a.rank b.rank))
  · exact max_lt ((rank_lt_of_pair_mem_left _ha).trans_le (le_max_left a.rank b.rank))
      ((rank_lt_of_pair_mem_left hb).trans_le (le_max_right a.rank b.rank))

private def fMem (P : FPoset) (p : P.Cond) (a b : ZFSet.{0}) : Prop :=
  ∀ r : P.Cond, P.le r p →
    ∃ s : P.Cond, P.le s r ∧ ∃ b' : ZFSet.{0}, ∃ qb : P.Cond,
      ZFSet.pair b' (P.enc qb) ∈ b ∧ P.le s qb ∧ fEq P s a b'

private lemma fEq_mono {P : FPoset} {p q : P.Cond} {a b : ZFSet.{0}}
    (hpq : P.le q p) (h : fEq P p a b) : fEq P q a b := by
  rw [fEq] at h ⊢
  exact ⟨fun a' qa ha r hrq hra => h.1 a' qa ha r (P.le_trans hrq hpq) hra,
    fun b' qb hb r hrq hrb => h.2 b' qb hb r (P.le_trans hrq hpq) hrb⟩

private lemma fMem_mono {P : FPoset} {p q : P.Cond} {a b : ZFSet.{0}}
    (hpq : P.le q p) (h : fMem P p a b) : fMem P q a b :=
  fun r hrq => h r (P.le_trans hrq hpq)

private lemma fEq_dense {P : FPoset} {p : P.Cond} {a b : ZFSet.{0}}
    (h : ∀ r : P.Cond, P.le r p → ∃ s : P.Cond, P.le s r ∧ fEq P s a b) :
    fEq P p a b := by
  rw [fEq]
  refine ⟨fun a' qa ha r hrp hra => ?_, fun b' qb hb r hrp hrb => ?_⟩
  · obtain ⟨s, hsr, hs⟩ := h r hrp
    rw [fEq] at hs
    obtain ⟨t, hts, rest⟩ := hs.1 a' qa ha s (P.le_refl s) (P.le_trans hsr hra)
    exact ⟨t, P.le_trans hts hsr, rest⟩
  · obtain ⟨s, hsr, hs⟩ := h r hrp
    rw [fEq] at hs
    obtain ⟨t, hts, rest⟩ := hs.2 b' qb hb s (P.le_refl s) (P.le_trans hsr hrb)
    exact ⟨t, P.le_trans hts hsr, rest⟩

private lemma fMem_dense {P : FPoset} {p : P.Cond} {a b : ZFSet.{0}}
    (h : ∀ r : P.Cond, P.le r p → ∃ s : P.Cond, P.le s r ∧ fMem P s a b) :
    fMem P p a b := by
  intro r hrp
  obtain ⟨s, hsr, hs⟩ := h r hrp
  obtain ⟨t, hts, rest⟩ := hs s (P.le_refl s)
  exact ⟨t, P.le_trans hts hsr, rest⟩

private lemma fEq_refl (P : FPoset) (p : P.Cond) (a : ZFSet.{0}) : fEq P p a a := by
  rw [fEq]
  refine ⟨fun a' qa ha r _ hra => ⟨r, P.le_refl r, a', qa, ha, hra, fEq_refl P r a'⟩,
    fun a' qa ha r _ hra => ⟨r, P.le_refl r, a', qa, ha, hra, fEq_refl P r a'⟩⟩
termination_by a.rank
decreasing_by
  · exact rank_lt_of_pair_mem_left ha
  · exact rank_lt_of_pair_mem_left ha

private lemma fEq_symm {P : FPoset} {p : P.Cond} {a b : ZFSet.{0}} (h : fEq P p a b) :
    fEq P p b a := by
  rw [fEq] at h ⊢
  refine ⟨fun b' qb hb r hrp hrb => ?_, fun a' qa ha r hrp hra => ?_⟩
  · obtain ⟨s, hsr, a', qa, ha, hsa, heq⟩ := h.2 b' qb hb r hrp hrb
    exact ⟨s, hsr, a', qa, ha, hsa, fEq_symm heq⟩
  · obtain ⟨s, hsr, b', qb, hb, hsb, heq⟩ := h.1 a' qa ha r hrp hra
    exact ⟨s, hsr, b', qb, hb, hsb, fEq_symm heq⟩
termination_by max a.rank b.rank
decreasing_by
  · exact max_lt ((rank_lt_of_pair_mem_left ha).trans_le (le_max_left _ _))
      ((rank_lt_of_pair_mem_left hb).trans_le (le_max_right _ _))
  · exact max_lt ((rank_lt_of_pair_mem_left ha).trans_le (le_max_left _ _))
      ((rank_lt_of_pair_mem_left hb).trans_le (le_max_right _ _))

private lemma fEq_trans {P : FPoset} {p : P.Cond} {a b c : ZFSet.{0}}
    (hab : fEq P p a b) (hbc : fEq P p b c) : fEq P p a c := by
  rw [fEq] at hab hbc ⊢
  refine ⟨fun a' qa ha r hrp hra => ?_, fun c' qc hc r hrp hrc => ?_⟩
  · obtain ⟨s₁, hs₁r, b', qb, hb, hs₁b, h1⟩ := hab.1 a' qa ha r hrp hra
    obtain ⟨s₂, hs₂s₁, c', qc, hc, hs₂c, h2⟩ :=
      hbc.1 b' qb hb s₁ (P.le_trans hs₁r hrp) hs₁b
    exact ⟨s₂, P.le_trans hs₂s₁ hs₁r, c', qc, hc, hs₂c,
      fEq_trans (fEq_mono hs₂s₁ h1) h2⟩
  · obtain ⟨s₁, hs₁r, b', qb, hb, hs₁b, h2⟩ := hbc.2 c' qc hc r hrp hrc
    obtain ⟨s₂, hs₂s₁, a', qa, ha, hs₂a, h1⟩ :=
      hab.2 b' qb hb s₁ (P.le_trans hs₁r hrp) hs₁b
    exact ⟨s₂, P.le_trans hs₂s₁ hs₁r, a', qa, ha, hs₂a,
      fEq_trans h1 (fEq_mono hs₂s₁ h2)⟩
termination_by max (max a.rank b.rank) c.rank
decreasing_by
  · exact max_lt
      (max_lt
        ((rank_lt_of_pair_mem_left ha).trans_le
          ((le_max_left a.rank b.rank).trans (le_max_left (max a.rank b.rank) c.rank)))
        ((rank_lt_of_pair_mem_left hb).trans_le
          ((le_max_right a.rank b.rank).trans (le_max_left (max a.rank b.rank) c.rank))))
      ((rank_lt_of_pair_mem_left hc).trans_le (le_max_right (max a.rank b.rank) c.rank))
  · exact max_lt
      (max_lt
        ((rank_lt_of_pair_mem_left ha).trans_le
          ((le_max_left a.rank b.rank).trans (le_max_left (max a.rank b.rank) c.rank)))
        ((rank_lt_of_pair_mem_left hb).trans_le
          ((le_max_right a.rank b.rank).trans (le_max_left (max a.rank b.rank) c.rank))))
      ((rank_lt_of_pair_mem_left hc).trans_le (le_max_right (max a.rank b.rank) c.rank))

private lemma fMem_congr {P : FPoset} {p : P.Cond} {a₁ a₂ b₁ b₂ : ZFSet.{0}}
    (ha : fEq P p a₁ a₂) (hb : fEq P p b₁ b₂) (hm : fMem P p a₁ b₁) :
    fMem P p a₂ b₂ := by
  intro r hrp
  obtain ⟨s₁, hs₁r, c₁, qc₁, hc₁, hs₁c, h1⟩ := hm r hrp
  rw [fEq] at hb
  obtain ⟨s₂, hs₂s₁, c₂, qc₂, hc₂, hs₂c, h2⟩ :=
    hb.1 c₁ qc₁ hc₁ s₁ (P.le_trans hs₁r hrp) hs₁c
  have hs₂p : P.le s₂ p := P.le_trans hs₂s₁ (P.le_trans hs₁r hrp)
  exact ⟨s₂, P.le_trans hs₂s₁ hs₁r, c₂, qc₂, hc₂, hs₂c,
    fEq_trans (fEq_symm (fEq_mono hs₂p ha)) (fEq_trans (fEq_mono hs₂s₁ h1) h2)⟩

private lemma fMem_of_pair {P : FPoset} {p q : P.Cond} {a b : ZFSet.{0}}
    (hmem : ZFSet.pair a (P.enc q) ∈ b) (hpq : P.le p q) : fMem P p a b :=
  fun r hrp => ⟨r, P.le_refl r, a, q, hmem, P.le_trans hrp hpq, fEq_refl P r a⟩

private def Force (P : FPoset) (cls : ZFSet.{0} → Prop) :
    {n : ℕ} → Formula n → P.Cond → (Fin n → ZFSet.{0}) → Prop
  | _, .mem i j, p, ρ => fMem P p (ρ i) (ρ j)
  | _, .eq i j, p, ρ => fEq P p (ρ i) (ρ j)
  | _, .bot, _, _ => False
  | _, .imp φ ψ, p, ρ =>
      ∀ r : P.Cond, P.le r p → Force P cls φ r ρ →
        ∃ s : P.Cond, P.le s r ∧ Force P cls ψ s ρ
  | _, .all φ, p, ρ =>
      ∀ σ : ZFSet.{0}, cls σ → ∀ r : P.Cond, P.le r p →
        ∃ s : P.Cond, P.le s r ∧ Force P cls φ s (Fin.snoc ρ σ)

private lemma Force_mono {P : FPoset} {cls : ZFSet.{0} → Prop}
    {n : ℕ} {φ : Formula n} {p q : P.Cond} {ρ : Fin n → ZFSet.{0}}
    (hpq : P.le q p) (h : Force P cls φ p ρ) : Force P cls φ q ρ := by
  cases φ with
  | mem i j => exact fMem_mono hpq h
  | eq i j => exact fEq_mono hpq h
  | bot => exact h
  | imp ψ χ => exact fun r hrq hr => h r (P.le_trans hrq hpq) hr
  | all ψ => exact fun σ hσ r hrq => h σ hσ r (P.le_trans hrq hpq)

private lemma Force_dense {P : FPoset} {cls : ZFSet.{0} → Prop}
    {n : ℕ} {φ : Formula n} {p : P.Cond} {ρ : Fin n → ZFSet.{0}}
    (h : ∀ r : P.Cond, P.le r p → ∃ s : P.Cond, P.le s r ∧ Force P cls φ s ρ) :
    Force P cls φ p ρ := by
  cases φ with
  | mem i j => exact fMem_dense h
  | eq i j => exact fEq_dense h
  | bot => obtain ⟨_, _, hf⟩ := h p (P.le_refl p); exact hf
  | imp ψ χ =>
    intro r hrp hψ
    obtain ⟨s, hsr, hs⟩ := h r hrp
    obtain ⟨t, hts, hχ⟩ := hs s (P.le_refl s) (Force_mono hsr hψ)
    exact ⟨t, P.le_trans hts hsr, hχ⟩
  | all ψ =>
    intro σ hσ r hrp
    obtain ⟨s, hsr, hs⟩ := h r hrp
    obtain ⟨t, hts, ht⟩ := hs σ hσ s (P.le_refl s)
    exact ⟨t, P.le_trans hts hsr, ht⟩

private structure FAut (P : FPoset) where
  toEquiv : P.Cond ≃ P.Cond
  map_le : ∀ {p q : P.Cond}, P.le (toEquiv p) (toEquiv q) ↔ P.le p q

private def FAut.symm {P : FPoset} (α : FAut P) : FAut P where
  toEquiv := α.toEquiv.symm
  map_le := fun {p q} => by
    rw [← α.map_le, α.toEquiv.apply_symm_apply, α.toEquiv.apply_symm_apply]

private noncomputable def actStep (P : FPoset) (α : FAut P)
    (rec : ZFSet.{0} → ZFSet.{0}) (z : ZFSet.{0}) : ZFSet.{0} :=
  if h : ∃ σ : ZFSet.{0}, ∃ q : P.Cond, z = ZFSet.pair σ (P.enc q) then
    {ZFSet.pair (rec h.choose) (P.enc (α.toEquiv h.choose_spec.choose))}
  else ∅

private noncomputable def actName (P : FPoset) (α : FAut P) : ZFSet.{0} → ZFSet.{0} :=
  (InvImage.wf ZFSet.rank wellFounded_lt).fix fun τ ih =>
    ZFSet.sUnion (zfImage (fun z =>
      if h : ∃ σ : ZFSet.{0}, ∃ q : P.Cond, z = ZFSet.pair σ (P.enc q) then
        if hr : h.choose.rank < τ.rank then
          {ZFSet.pair (ih h.choose hr) (P.enc (α.toEquiv h.choose_spec.choose))}
        else ∅
      else ∅) τ)

private lemma mem_actName_iff (P : FPoset) (α : FAut P) (τ w : ZFSet.{0}) :
    w ∈ actName P α τ ↔
      ∃ σ : ZFSet.{0}, ∃ q : P.Cond,
        ZFSet.pair σ (P.enc q) ∈ τ ∧
        w = ZFSet.pair (actName P α σ) (P.enc (α.toEquiv q)) := by
  conv_lhs => rw [actName, wfRec_eq]
  simp only [ZFSet.mem_sUnion, mem_zfImage]
  constructor
  · rintro ⟨u, ⟨z, hz, rfl⟩, hwu⟩
    split_ifs at hwu with h hr
    · have hw := ZFSet.mem_singleton.mp hwu
      have hzeq := h.choose_spec.choose_spec
      exact ⟨h.choose, h.choose_spec.choose, hzeq ▸ hz, hw⟩
    · simp at hwu
    · simp at hwu
  · rintro ⟨σ, q, hmem, rfl⟩
    have hex : ∃ σ' : ZFSet.{0}, ∃ q' : P.Cond,
        ZFSet.pair σ (P.enc q) = ZFSet.pair σ' (P.enc q') := ⟨σ, q, rfl⟩
    have hpair := ZFSet.pair_inj.mp hex.choose_spec.choose_spec
    have hσ : hex.choose = σ := hpair.1.symm
    have hq : hex.choose_spec.choose = q := P.enc_inj hpair.2.symm
    have hr : hex.choose.rank < τ.rank := by rw [hσ]; exact rank_lt_of_pair_mem_left hmem
    refine ⟨{ZFSet.pair (actName P α σ) (P.enc (α.toEquiv q))},
      ⟨ZFSet.pair σ (P.enc q), hmem, ?_⟩, ZFSet.mem_singleton.mpr rfl⟩
    rw [dif_pos hex, dif_pos hr]
    change {ZFSet.pair (actName P α hex.choose) (P.enc (α.toEquiv hex.choose_spec.choose))} = _
    generalize hex.choose_spec.choose = q₀ at hq ⊢
    rw [hσ, hq]

private lemma pair_mem_actName_iff (P : FPoset) (α : FAut P)
    (τ σ' : ZFSet.{0}) (q' : P.Cond) :
    ZFSet.pair σ' (P.enc q') ∈ actName P α τ ↔
      ∃ σ : ZFSet.{0}, ∃ q : P.Cond,
        ZFSet.pair σ (P.enc q) ∈ τ ∧ σ' = actName P α σ ∧ q' = α.toEquiv q := by
  rw [mem_actName_iff]
  constructor
  · rintro ⟨σ, q, hmem, heq⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp heq
    exact ⟨σ, q, hmem, h1, P.enc_inj h2⟩
  · rintro ⟨σ, q, hmem, rfl, rfl⟩
    exact ⟨σ, q, hmem, rfl⟩

private lemma isPName_mk {P : ZFSet.{0}} (τ : ZFSet.{0})
    (h : ∀ z ∈ τ, ∃ σ p : ZFSet.{0}, z = ZFSet.pair σ p ∧ p ∈ P ∧ IsPName P σ) :
    IsPName P τ :=
  IsPName.intro τ
    (fun z hz => by obtain ⟨σ, p, he, hp, _⟩ := h z hz; exact ⟨σ, p, he, hp⟩)
    (fun σ p hm => by obtain ⟨σ', _, he, _, hσ⟩ := h _ hm; exact (ZFSet.pair_inj.mp he).1 ▸ hσ)

private inductive IsFName (P : FPoset) : ZFSet.{0} → Prop
  | intro (τ : ZFSet.{0})
      (hp : ∀ z ∈ τ, ∃ σ : ZFSet.{0}, ∃ q : P.Cond, z = ZFSet.pair σ (P.enc q))
      (hr : ∀ σ : ZFSet.{0}, ∀ q : P.Cond, ZFSet.pair σ (P.enc q) ∈ τ → IsFName P σ) :
      IsFName P τ

private lemma isFName_mk {P : FPoset} (τ : ZFSet.{0})
    (h : ∀ z ∈ τ, ∃ σ : ZFSet.{0}, ∃ q : P.Cond, z = ZFSet.pair σ (P.enc q) ∧ IsFName P σ) :
    IsFName P τ :=
  IsFName.intro τ
    (fun z hz => by obtain ⟨σ, q, he, _⟩ := h z hz; exact ⟨σ, q, he⟩)
    (fun σ q hm => by obtain ⟨σ', _, he, hσ⟩ := h _ hm; exact (ZFSet.pair_inj.mp he).1 ▸ hσ)

private lemma isFName_actName (P : FPoset) (α : FAut P) (τ : ZFSet.{0}) :
    IsFName P (actName P α τ) := by
  refine IsFName.intro _ (fun z hz => ?_) (fun σ' q' hm => ?_)
  · obtain ⟨σ, q, _, rfl⟩ := (mem_actName_iff P α τ z).mp hz
    exact ⟨actName P α σ, α.toEquiv q, rfl⟩
  · obtain ⟨σ, _, hmem, rfl, rfl⟩ := (pair_mem_actName_iff P α τ σ' q').mp hm
    exact isFName_actName P α σ
termination_by τ.rank
decreasing_by exact rank_lt_of_pair_mem_left hmem

private lemma actName_comp (P : FPoset) (α β : FAut P) (τ : ZFSet.{0}) :
    actName P α (actName P β τ) =
      actName P ⟨β.toEquiv.trans α.toEquiv, fun {_ _} => α.map_le.trans β.map_le⟩ τ := by
  ext z; rw [mem_actName_iff, mem_actName_iff]
  constructor
  · rintro ⟨σ', q', hm', rfl⟩
    obtain ⟨σ, q, hmem, rfl, rfl⟩ := (pair_mem_actName_iff P β τ σ' q').mp hm'
    exact ⟨σ, q, hmem, by rw [actName_comp P α β σ]; rfl⟩
  · rintro ⟨σ, q, hmem, rfl⟩
    exact ⟨actName P β σ, β.toEquiv q,
      (mem_actName_iff P β τ _).mpr ⟨σ, q, hmem, rfl⟩,
      by rw [actName_comp P α β σ]; rfl⟩
termination_by τ.rank
decreasing_by
  · exact rank_lt_of_pair_mem_left hmem
  · exact rank_lt_of_pair_mem_left hmem

private lemma actName_id {P : FPoset} (α : FAut P) (hα : ∀ q, α.toEquiv q = q)
    {τ : ZFSet.{0}} (hτ : IsFName P τ) : actName P α τ = τ := by
  induction hτ with
  | intro τ hp _ ih =>
    ext z; rw [mem_actName_iff]
    constructor
    · rintro ⟨σ, q, hmem, rfl⟩; rw [ih σ q hmem, hα q]; exact hmem
    · intro hz; obtain ⟨σ, q, rfl⟩ := hp z hz
      exact ⟨σ, q, hz, by rw [ih σ q hz, hα q]⟩

private lemma actName_symm_cancel {P : FPoset} (α : FAut P) {τ : ZFSet.{0}}
    (hτ : IsFName P τ) : actName P α.symm (actName P α τ) = τ := by
  rw [actName_comp]
  exact actName_id _ (fun q => α.toEquiv.symm_apply_apply q) hτ

private lemma rank_actName_eq {P : FPoset} (α : FAut P)
    (henc : ∀ q : P.Cond, (P.enc (α.toEquiv q)).rank = (P.enc q).rank)
    {τ : ZFSet.{0}} (hτ : IsFName P τ) : (actName P α τ).rank = τ.rank := by
  induction hτ with
  | intro τ hp _ ih =>
    apply le_antisymm <;> rw [ZFSet.rank_le_iff] <;> intro z hz
    · obtain ⟨σ, q, hmem, rfl⟩ := (mem_actName_iff P α τ z).mp hz
      have hr : (ZFSet.pair (actName P α σ) (P.enc (α.toEquiv q))).rank =
          (ZFSet.pair σ (P.enc q)).rank := by
        simp only [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ih σ q hmem, henc q]
      rw [hr]; exact ZFSet.rank_lt_of_mem hmem
    · obtain ⟨σ, q, rfl⟩ := hp z hz
      have hmem' : ZFSet.pair (actName P α σ) (P.enc (α.toEquiv q)) ∈ actName P α τ :=
        (mem_actName_iff P α τ _).mpr ⟨σ, q, hz, rfl⟩
      have hr : (ZFSet.pair (actName P α σ) (P.enc (α.toEquiv q))).rank =
          (ZFSet.pair σ (P.enc q)).rank := by
        simp only [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ih σ q hz, henc q]
      rw [← hr]; exact ZFSet.rank_lt_of_mem hmem'

private lemma fEq_act (P : FPoset) (α : FAut P) (p : P.Cond) (a b : ZFSet.{0}) :
    fEq P (α.toEquiv p) (actName P α a) (actName P α b) ↔ fEq P p a b := by
  conv_lhs => rw [fEq]
  conv_rhs => rw [fEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a' qa ha r hrp hra => ?_, fun b' qb hb r hrp hrb => ?_⟩
    · have ha' : ZFSet.pair (actName P α a') (P.enc (α.toEquiv qa)) ∈ actName P α a :=
        (mem_actName_iff P α a _).mpr ⟨a', qa, ha, rfl⟩
      obtain ⟨s', hs'r, b'', qb'', hb'', hs'b, heq⟩ :=
        h1 _ _ ha' (α.toEquiv r) (α.map_le.mpr hrp) (α.map_le.mpr hra)
      obtain ⟨b', qb, hb, rfl, rfl⟩ := (pair_mem_actName_iff P α b _ _).mp hb''
      obtain ⟨s, rfl⟩ := α.toEquiv.surjective s'
      exact ⟨s, α.map_le.mp hs'r, b', qb, hb, α.map_le.mp hs'b,
        (fEq_act P α s a' b').mp heq⟩
    · have hb' : ZFSet.pair (actName P α b') (P.enc (α.toEquiv qb)) ∈ actName P α b :=
        (mem_actName_iff P α b _).mpr ⟨b', qb, hb, rfl⟩
      obtain ⟨s', hs'r, a'', qa'', ha'', hs'a, heq⟩ :=
        h2 _ _ hb' (α.toEquiv r) (α.map_le.mpr hrp) (α.map_le.mpr hrb)
      obtain ⟨a', qa, ha, rfl, rfl⟩ := (pair_mem_actName_iff P α a _ _).mp ha''
      obtain ⟨s, rfl⟩ := α.toEquiv.surjective s'
      exact ⟨s, α.map_le.mp hs'r, a', qa, ha, α.map_le.mp hs'a,
        (fEq_act P α s a' b').mp heq⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a'' qa'' ha'' r' hrp hra => ?_, fun b'' qb'' hb'' r' hrp hrb => ?_⟩
    · obtain ⟨a', qa, ha, rfl, rfl⟩ := (pair_mem_actName_iff P α a _ _).mp ha''
      obtain ⟨r, rfl⟩ := α.toEquiv.surjective r'
      obtain ⟨s, hsr, b', qb, hb, hsb, heq⟩ :=
        h1 a' qa ha r (α.map_le.mp hrp) (α.map_le.mp hra)
      exact ⟨α.toEquiv s, α.map_le.mpr hsr, actName P α b', α.toEquiv qb,
        (mem_actName_iff P α b _).mpr ⟨b', qb, hb, rfl⟩, α.map_le.mpr hsb,
        (fEq_act P α s a' b').mpr heq⟩
    · obtain ⟨b', qb, hb, rfl, rfl⟩ := (pair_mem_actName_iff P α b _ _).mp hb''
      obtain ⟨r, rfl⟩ := α.toEquiv.surjective r'
      obtain ⟨s, hsr, a', qa, ha, hsa, heq⟩ :=
        h2 b' qb hb r (α.map_le.mp hrp) (α.map_le.mp hrb)
      exact ⟨α.toEquiv s, α.map_le.mpr hsr, actName P α a', α.toEquiv qa,
        (mem_actName_iff P α a _).mpr ⟨a', qa, ha, rfl⟩, α.map_le.mpr hsa,
        (fEq_act P α s a' b').mpr heq⟩
termination_by max a.rank b.rank
decreasing_by
  all_goals
    exact max_lt ((rank_lt_of_pair_mem_left ha).trans_le (le_max_left _ _))
      ((rank_lt_of_pair_mem_left hb).trans_le (le_max_right _ _))

private lemma fMem_act (P : FPoset) (α : FAut P) (p : P.Cond) (a b : ZFSet.{0}) :
    fMem P (α.toEquiv p) (actName P α a) (actName P α b) ↔ fMem P p a b := by
  unfold fMem
  constructor
  · intro h r hrp
    obtain ⟨s', hs'r, b'', qb'', hb'', hs'b, heq⟩ :=
      h (α.toEquiv r) (α.map_le.mpr hrp)
    obtain ⟨b', qb, hb, rfl, rfl⟩ := (pair_mem_actName_iff P α b _ _).mp hb''
    obtain ⟨s, rfl⟩ := α.toEquiv.surjective s'
    exact ⟨s, α.map_le.mp hs'r, b', qb, hb, α.map_le.mp hs'b, (fEq_act P α s a b').mp heq⟩
  · intro h r' hrp
    obtain ⟨r, rfl⟩ := α.toEquiv.surjective r'
    obtain ⟨s, hsr, b', qb, hb, hsb, heq⟩ := h r (α.map_le.mp hrp)
    exact ⟨α.toEquiv s, α.map_le.mpr hsr, actName P α b', α.toEquiv qb,
      (mem_actName_iff P α b _).mpr ⟨b', qb, hb, rfl⟩, α.map_le.mpr hsb,
      (fEq_act P α s a b').mpr heq⟩

private lemma Force_act {P : FPoset} {cls : ZFSet.{0} → Prop} (α : FAut P)
    (hcls_fn : ∀ σ, cls σ → IsFName P σ)
    (hcls : ∀ σ, cls σ → cls (actName P α σ))
    (hcls_symm : ∀ σ, cls σ → cls (actName P α.symm σ)) :
    ∀ {n : ℕ} (φ : Formula n) (p : P.Cond) (ρ : Fin n → ZFSet.{0}),
      Force P cls φ (α.toEquiv p) (actName P α ∘ ρ) ↔ Force P cls φ p ρ
  | _, .mem i j, p, ρ => fMem_act P α p (ρ i) (ρ j)
  | _, .eq i j, p, ρ => fEq_act P α p (ρ i) (ρ j)
  | _, .bot, _, _ => Iff.rfl
  | _, .imp ψ χ, p, ρ => by
    simp only [Force]
    have ihψ := fun r => Force_act α hcls_fn hcls hcls_symm ψ r ρ
    have ihχ := fun s => Force_act α hcls_fn hcls hcls_symm χ s ρ
    constructor
    · intro h r hrp hψ
      obtain ⟨s', hs'r, hχ'⟩ := h (α.toEquiv r) (α.map_le.mpr hrp) ((ihψ r).mpr hψ)
      obtain ⟨s, rfl⟩ := α.toEquiv.surjective s'
      exact ⟨s, α.map_le.mp hs'r, (ihχ s).mp hχ'⟩
    · intro h r' hrp hψ'
      obtain ⟨r, rfl⟩ := α.toEquiv.surjective r'
      obtain ⟨s, hsr, hχ⟩ := h r (α.map_le.mp hrp) ((ihψ r).mp hψ')
      exact ⟨α.toEquiv s, α.map_le.mpr hsr, (ihχ s).mpr hχ⟩
  | _, .all ψ, p, ρ => by
    simp only [Force]
    have snoc_eq : ∀ σ,
        (actName P α ∘ Fin.snoc ρ σ) = Fin.snoc (actName P α ∘ ρ) (actName P α σ) :=
      fun σ => funext fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    constructor
    · intro h σ hσ r hrp
      obtain ⟨s', hs'r, hs'⟩ := h (actName P α σ) (hcls σ hσ) (α.toEquiv r) (α.map_le.mpr hrp)
      obtain ⟨s, rfl⟩ := α.toEquiv.surjective s'
      rw [← snoc_eq σ, Force_act α hcls_fn hcls hcls_symm ψ s] at hs'
      exact ⟨s, α.map_le.mp hs'r, hs'⟩
    · intro h σ' hσ' r' hrp
      obtain ⟨r, rfl⟩ := α.toEquiv.surjective r'
      let σ := actName P α.symm σ'
      have hσ : cls σ := hcls_symm σ' hσ'
      have hcan : actName P α σ = σ' := by
        change actName P α (actName P α.symm σ') = σ'
        rw [actName_comp]
        exact actName_id _ (fun q => α.toEquiv.apply_symm_apply q) (hcls_fn σ' hσ')
      obtain ⟨s, hsr, hs⟩ := h σ hσ r (α.map_le.mp hrp)
      rw [← Force_act α hcls_fn hcls hcls_symm ψ s, snoc_eq σ, hcan] at hs
      exact ⟨α.toEquiv s, α.map_le.mpr hsr, hs⟩

private noncomputable def evalC (P : FPoset) (C : Set ZFSet.{0}) (F : Set P.Cond) :
    ZFSet.{0} → ZFSet.{0} :=
  (InvImage.wf ZFSet.rank wellFounded_lt).fix fun τ ih =>
    ZFSet.sUnion (zfImage (fun z =>
      if h : ∃ σ : ZFSet.{0}, ∃ q : P.Cond,
          σ ∈ C ∧ q ∈ F ∧ z = ZFSet.pair σ (P.enc q) then
        if hr : h.choose.rank < τ.rank then {ih h.choose hr} else ∅
      else ∅) τ)

private lemma mem_evalC_iff (P : FPoset) (C : Set ZFSet.{0}) (F : Set P.Cond)
    (τ y : ZFSet.{0}) :
    y ∈ evalC P C F τ ↔
      ∃ σ ∈ C, ∃ q ∈ F, ZFSet.pair σ (P.enc q) ∈ τ ∧ y = evalC P C F σ := by
  conv_lhs => rw [evalC, wfRec_eq]
  simp only [ZFSet.mem_sUnion, mem_zfImage]
  constructor
  · rintro ⟨u, ⟨z, hz, rfl⟩, hyu⟩
    split_ifs at hyu with h hr
    · obtain ⟨q, hσC, hqF, hzeq⟩ := h.choose_spec
      exact ⟨h.choose, hσC, q, hqF, hzeq ▸ hz, ZFSet.mem_singleton.mp hyu⟩
    · simp at hyu
    · simp at hyu
  · rintro ⟨σ, hσC, q, hqF, hmem, rfl⟩
    have hex : ∃ σ' : ZFSet.{0}, ∃ q' : P.Cond,
        σ' ∈ C ∧ q' ∈ F ∧ ZFSet.pair σ (P.enc q) = ZFSet.pair σ' (P.enc q') :=
      ⟨σ, q, hσC, hqF, rfl⟩
    have hσ : hex.choose = σ := (ZFSet.pair_inj.mp hex.choose_spec.choose_spec.2.2).1.symm
    have hr : hex.choose.rank < τ.rank := by rw [hσ]; exact rank_lt_of_pair_mem_left hmem
    refine ⟨{evalC P C F σ}, ⟨ZFSet.pair σ (P.enc q), hmem, ?_⟩, ZFSet.mem_singleton.mpr rfl⟩
    rw [dif_pos hex, dif_pos hr]
    change {evalC P C F hex.choose} = {evalC P C F σ}
    rw [hσ]

private structure TruthSetup (P : FPoset) (cls : ZFSet.{0} → Prop) (C : Set ZFSet.{0}) : Prop where
  wit_pos : ∀ a ∈ C, ∀ b ∈ C, ∀ s : P.Cond,
    (∃ b' : ZFSet.{0}, ∃ qb : P.Cond,
      ZFSet.pair b' (P.enc qb) ∈ b ∧ P.le s qb ∧ fEq P s a b') →
    ∃ b' ∈ C, ∃ qb : P.Cond,
      ZFSet.pair b' (P.enc qb) ∈ b ∧ P.le s qb ∧ fEq P s a b'
  wit_neg : ∀ a ∈ C, ∀ b ∈ C, ∀ s : P.Cond,
    (∃ a' : ZFSet.{0}, ∃ qa : P.Cond,
      ZFSet.pair a' (P.enc qa) ∈ a ∧ P.le s qa ∧
      ∀ t : P.Cond, P.le t s → ∀ b' : ZFSet.{0}, ∀ qb : P.Cond,
        ZFSet.pair b' (P.enc qb) ∈ b → P.le t qb → ¬ fEq P t a' b') →
    ∃ a' ∈ C, ∃ qa : P.Cond,
      ZFSet.pair a' (P.enc qa) ∈ a ∧ P.le s qa ∧
      ∀ t : P.Cond, P.le t s → ∀ b' : ZFSet.{0}, ∀ qb : P.Cond,
        ZFSet.pair b' (P.enc qb) ∈ b → P.le t qb → ¬ fEq P t a' b'
  wit_all : ∀ (n : ℕ) (φ : Formula (n + 1)) (ρ : Fin n → ZFSet.{0}) (r : P.Cond),
    (∀ i, ρ i ∈ C) →
    (∃ σ : ZFSet.{0}, cls σ ∧ ∀ s : P.Cond, P.le s r →
      ¬ Force P cls φ s (Fin.snoc ρ σ)) →
    ∃ σ ∈ C, ∀ s : P.Cond, P.le s r → ¬ Force P cls φ s (Fin.snoc ρ σ)

private def dEqStep (P : FPoset) (a' b : ZFSet.{0}) (p qa : P.Cond) : Set P.Cond :=
  {s | (∃ b' : ZFSet.{0}, ∃ qb : P.Cond,
          ZFSet.pair b' (P.enc qb) ∈ b ∧ P.le s qb ∧ fEq P s a' b') ∨
       ¬ (∃ w : P.Cond, P.le w s ∧ P.le w p ∧ P.le w qa)}

private def dEqDec (P : FPoset) (a b : ZFSet.{0}) : Set P.Cond :=
  {s | fEq P s a b ∨
    (∃ a' : ZFSet.{0}, ∃ qa : P.Cond, ZFSet.pair a' (P.enc qa) ∈ a ∧ P.le s qa ∧
      ∀ t : P.Cond, P.le t s → ∀ b' : ZFSet.{0}, ∀ qb : P.Cond,
        ZFSet.pair b' (P.enc qb) ∈ b → P.le t qb → ¬ fEq P t a' b') ∨
    (∃ b' : ZFSet.{0}, ∃ qb : P.Cond, ZFSet.pair b' (P.enc qb) ∈ b ∧ P.le s qb ∧
      ∀ t : P.Cond, P.le t s → ∀ a' : ZFSet.{0}, ∀ qa : P.Cond,
        ZFSet.pair a' (P.enc qa) ∈ a → P.le t qa → ¬ fEq P t a' b')}

private def dMemStep (P : FPoset) (a b : ZFSet.{0}) (p : P.Cond) : Set P.Cond :=
  {s | (∃ b' : ZFSet.{0}, ∃ qb : P.Cond,
          ZFSet.pair b' (P.enc qb) ∈ b ∧ P.le s qb ∧ fEq P s a b') ∨
       ¬ FCompat P s p}

private def dMemDec (P : FPoset) (a b : ZFSet.{0}) : Set P.Cond :=
  {s | fMem P s a b ∨
    ∀ t : P.Cond, P.le t s → ∀ b' : ZFSet.{0}, ∀ qb : P.Cond,
      ZFSet.pair b' (P.enc qb) ∈ b → P.le t qb → ¬ fEq P t a b'}

private def dImpStep (P : FPoset) (cls : ZFSet.{0} → Prop) {n : ℕ}
    (χ : Formula n) (ρ : Fin n → ZFSet.{0}) (p q : P.Cond) : Set P.Cond :=
  {s | Force P cls χ s ρ ∨ ¬ (∃ w : P.Cond, P.le w s ∧ P.le w p ∧ P.le w q)}

private def dImpDec (P : FPoset) (cls : ZFSet.{0} → Prop) {n : ℕ}
    (ψ χ : Formula n) (ρ : Fin n → ZFSet.{0}) : Set P.Cond :=
  {s | Force P cls (.imp ψ χ) s ρ ∨
    (Force P cls ψ s ρ ∧ ∀ t : P.Cond, P.le t s → ¬ Force P cls χ t ρ)}

private def dAllStep (P : FPoset) (cls : ZFSet.{0} → Prop) {n : ℕ}
    (φ : Formula (n + 1)) (ρ : Fin n → ZFSet.{0}) (σ : ZFSet.{0}) (p : P.Cond) : Set P.Cond :=
  {s | Force P cls φ s (Fin.snoc ρ σ) ∨ ¬ FCompat P s p}

private def dAllDec (P : FPoset) (cls : ZFSet.{0} → Prop) {n : ℕ}
    (φ : Formula (n + 1)) (ρ : Fin n → ZFSet.{0}) : Set P.Cond :=
  {s | Force P cls (.all φ) s ρ ∨
    ∃ σ : ZFSet.{0}, cls σ ∧ ∀ t : P.Cond, P.le t s → ¬ Force P cls φ t (Fin.snoc ρ σ)}

private def truthDenseFam (P : FPoset) (cls : ZFSet.{0} → Prop) (C : Set ZFSet.{0}) :
    Set (Set P.Cond) :=
  {D | ∃ a' ∈ C, ∃ b ∈ C, ∃ p qa : P.Cond,
      (∀ r, P.le r p → P.le r qa → ∃ s, P.le s r ∧ ∃ b' qb,
        ZFSet.pair b' (P.enc qb) ∈ b ∧ P.le s qb ∧ fEq P s a' b') ∧
      D = dEqStep P a' b p qa} ∪
  {D | ∃ a ∈ C, ∃ b ∈ C, D = dEqDec P a b} ∪
  {D | ∃ a ∈ C, ∃ b ∈ C, ∃ p : P.Cond, fMem P p a b ∧ D = dMemStep P a b p} ∪
  {D | ∃ a ∈ C, ∃ b ∈ C, D = dMemDec P a b} ∪
  (⋃ n : ℕ, {D | ∃ (ψ χ : Formula n) (ρ : Fin n → C) (p q : P.Cond),
      Force P cls (.imp ψ χ) p (Subtype.val ∘ ρ) ∧
      Force P cls ψ q (Subtype.val ∘ ρ) ∧
      D = dImpStep P cls χ (Subtype.val ∘ ρ) p q}) ∪
  (⋃ n : ℕ, {D | ∃ (ψ χ : Formula n) (ρ : Fin n → C),
      D = dImpDec P cls ψ χ (Subtype.val ∘ ρ)}) ∪
  (⋃ n : ℕ, {D | ∃ (φ : Formula (n + 1)) (ρ : Fin n → C) (σ : C) (p : P.Cond),
      cls σ.1 ∧ Force P cls (.all φ) p (Subtype.val ∘ ρ) ∧
      D = dAllStep P cls φ (Subtype.val ∘ ρ) σ.1 p}) ∪
  (⋃ n : ℕ, {D | ∃ (φ : Formula (n + 1)) (ρ : Fin n → C),
      D = dAllDec P cls φ (Subtype.val ∘ ρ)})

private def encFormula : {n : ℕ} → Formula n → List ℕ
  | _, .mem i j => [0, i.val, j.val]
  | _, .eq i j => [1, i.val, j.val]
  | _, .bot => [2]
  | _, .imp φ ψ => 3 :: (encFormula φ).length :: (encFormula φ ++ encFormula ψ)
  | _, .all φ => 4 :: encFormula φ

private instance countable_Formula (n : ℕ) : Countable (Formula n) := by
  have hinj : ∀ {m : ℕ}, Function.Injective (@encFormula m) := by
    intro m φ
    induction φ with
    | mem i j =>
      intro ψ h; cases ψ <;> simp [encFormula] at h
      rw [Fin.ext h.1, Fin.ext h.2]
    | eq i j =>
      intro ψ h; cases ψ <;> simp [encFormula] at h
      rw [Fin.ext h.1, Fin.ext h.2]
    | bot => intro ψ h; cases ψ <;> simp [encFormula] at h; rfl
    | imp φ₁ φ₂ ih₁ ih₂ =>
      intro ψ h; cases ψ with
      | imp ψ₁ ψ₂ =>
        simp only [encFormula, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := List.append_inj h.2.2 h.2.1
        rw [ih₁ h1, ih₂ h2]
      | _ => simp [encFormula] at h
    | all φ ih =>
      intro ψ h; cases ψ with
      | all ψ => simp [encFormula] at h; rw [ih h]
      | _ => simp [encFormula] at h
  exact hinj.countable

private lemma countable_truthDenseFam (P : FPoset) (cls : ZFSet.{0} → Prop)
    {C : Set ZFSet.{0}} (hC : C.Countable) :
    (truthDenseFam P cls C).Countable := by
  have _ : Countable C := hC.to_subtype
  have _ : Countable P.Cond := P.cnt
  have c1 : {D | ∃ a' ∈ C, ∃ b ∈ C, ∃ p qa : P.Cond,
      (∀ r, P.le r p → P.le r qa → ∃ s, P.le s r ∧ ∃ b' qb,
        ZFSet.pair b' (P.enc qb) ∈ b ∧ P.le s qb ∧ fEq P s a' b') ∧
      D = dEqStep P a' b p qa}.Countable :=
    (Set.countable_range fun x : C × C × P.Cond × P.Cond =>
      dEqStep P x.1.1 x.2.1.1 x.2.2.1 x.2.2.2).mono
      (by rintro _ ⟨a', ha', b, hb, p, qa, _, rfl⟩; exact ⟨(⟨a', ha'⟩, ⟨b, hb⟩, p, qa), rfl⟩)
  have c2 : {D | ∃ a ∈ C, ∃ b ∈ C, D = dEqDec P a b}.Countable :=
    (Set.countable_range fun x : C × C => dEqDec P x.1.1 x.2.1).mono
      (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
  have c3 : {D | ∃ a ∈ C, ∃ b ∈ C, ∃ p : P.Cond,
      fMem P p a b ∧ D = dMemStep P a b p}.Countable :=
    (Set.countable_range fun x : C × C × P.Cond =>
      dMemStep P x.1.1 x.2.1.1 x.2.2).mono
      (by rintro _ ⟨a, ha, b, hb, p, _, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, p), rfl⟩)
  have c4 : {D | ∃ a ∈ C, ∃ b ∈ C, D = dMemDec P a b}.Countable :=
    (Set.countable_range fun x : C × C => dMemDec P x.1.1 x.2.1).mono
      (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
  have c5 : (⋃ n : ℕ, {D | ∃ (ψ χ : Formula n) (ρ : Fin n → C) (p q : P.Cond),
      Force P cls (.imp ψ χ) p (Subtype.val ∘ ρ) ∧
      Force P cls ψ q (Subtype.val ∘ ρ) ∧
      D = dImpStep P cls χ (Subtype.val ∘ ρ) p q}).Countable :=
    Set.countable_iUnion fun n =>
      (Set.countable_range fun x : Formula n × (Fin n → C) × P.Cond × P.Cond =>
        dImpStep P cls x.1 (Subtype.val ∘ x.2.1) x.2.2.1 x.2.2.2).mono
        (by rintro _ ⟨_, χ, ρ, p, q, _, _, rfl⟩; exact ⟨(χ, ρ, p, q), rfl⟩)
  have c6 : (⋃ n : ℕ, {D | ∃ (ψ χ : Formula n) (ρ : Fin n → C),
      D = dImpDec P cls ψ χ (Subtype.val ∘ ρ)}).Countable :=
    Set.countable_iUnion fun n =>
      (Set.countable_range fun x : Formula n × Formula n × (Fin n → C) =>
        dImpDec P cls x.1 x.2.1 (Subtype.val ∘ x.2.2)).mono
        (by rintro _ ⟨ψ, χ, ρ, rfl⟩; exact ⟨(ψ, χ, ρ), rfl⟩)
  have c7 : (⋃ n : ℕ, {D | ∃ (φ : Formula (n + 1)) (ρ : Fin n → C) (σ : C) (p : P.Cond),
      cls σ.1 ∧ Force P cls (.all φ) p (Subtype.val ∘ ρ) ∧
      D = dAllStep P cls φ (Subtype.val ∘ ρ) σ.1 p}).Countable :=
    Set.countable_iUnion fun n =>
      (Set.countable_range fun x : Formula (n + 1) × (Fin n → C) × C × P.Cond =>
        dAllStep P cls x.1 (Subtype.val ∘ x.2.1) x.2.2.1.1 x.2.2.2).mono
        (by rintro _ ⟨φ, ρ, σ, p, _, _, rfl⟩; exact ⟨(φ, ρ, σ, p), rfl⟩)
  have c8 : (⋃ n : ℕ, {D | ∃ (φ : Formula (n + 1)) (ρ : Fin n → C),
      D = dAllDec P cls φ (Subtype.val ∘ ρ)}).Countable :=
    Set.countable_iUnion fun n =>
      (Set.countable_range fun x : Formula (n + 1) × (Fin n → C) =>
        dAllDec P cls x.1 (Subtype.val ∘ x.2)).mono
        (by rintro _ ⟨φ, ρ, rfl⟩; exact ⟨(φ, ρ), rfl⟩)
  exact ((((((c1.union c2).union c3).union c4).union c5).union c6).union c7).union c8

private lemma dense_truthDenseFam (P : FPoset) (cls : ZFSet.{0} → Prop) (C : Set ZFSet.{0}) :
    ∀ D ∈ truthDenseFam P cls C, FDense P D := by
  have unpack : ∀ D ∈ truthDenseFam P cls C, FDense P D := fun D hD u => by
    rcases hD with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · obtain ⟨a', _, b, _, p, qa, hstep, rfl⟩ := h1
      by_cases hc : ∃ w, P.le w u ∧ P.le w p ∧ P.le w qa
      · obtain ⟨w, hwu, hwp, hwa⟩ := hc
        obtain ⟨s, hsw, rest⟩ := hstep w hwp hwa
        exact ⟨s, Or.inl rest, P.le_trans hsw hwu⟩
      · exact ⟨u, Or.inr hc, P.le_refl u⟩
    · obtain ⟨a, _, b, _, rfl⟩ := h2
      by_cases heq : fEq P u a b
      · exact ⟨u, Or.inl heq, P.le_refl u⟩
      · rw [fEq] at heq
        by_cases hL : ∀ a' qa, ZFSet.pair a' (P.enc qa) ∈ a → ∀ r, P.le r u → P.le r qa →
            ∃ s, P.le s r ∧ ∃ b' qb, ZFSet.pair b' (P.enc qb) ∈ b ∧ P.le s qb ∧ fEq P s a' b'
        · have hR : ¬ ∀ b' qb, ZFSet.pair b' (P.enc qb) ∈ b → ∀ r, P.le r u → P.le r qb →
              ∃ s, P.le s r ∧ ∃ a' qa, ZFSet.pair a' (P.enc qa) ∈ a ∧ P.le s qa ∧ fEq P s a' b' :=
            fun hR => heq ⟨fun a' qa ha r h1 h2 => by
                obtain ⟨s, hs, b', qb, hb, h3, h4⟩ := hL a' qa ha r h1 h2
                exact ⟨s, hs, b', qb, hb, h3, h4⟩,
              fun b' qb hb r h1 h2 => by
                obtain ⟨s, hs, a', qa, ha, h3, h4⟩ := hR b' qb hb r h1 h2
                exact ⟨s, hs, a', qa, ha, h3, h4⟩⟩
          simp only [not_forall, not_exists, not_and] at hR
          obtain ⟨b', qb, hb, r, hru, hrb, hno⟩ := hR
          exact ⟨r, Or.inr (Or.inr ⟨b', qb, hb, hrb, fun t htr a' qa ha hta hf =>
            hno t htr a' qa ha hta hf⟩), hru⟩
        · simp only [not_forall, not_exists, not_and] at hL
          obtain ⟨a', qa, ha, r, hru, hra, hno⟩ := hL
          exact ⟨r, Or.inr (Or.inl ⟨a', qa, ha, hra, fun t htr b' qb hb htb hf =>
            hno t htr b' qb hb htb hf⟩), hru⟩
    · obtain ⟨a, _, b, _, p, hm, rfl⟩ := h3
      by_cases hc : FCompat P u p
      · obtain ⟨w, hwu, hwp⟩ := hc
        obtain ⟨s, hsw, rest⟩ := hm w hwp
        exact ⟨s, Or.inl rest, P.le_trans hsw hwu⟩
      · exact ⟨u, Or.inr hc, P.le_refl u⟩
    · obtain ⟨a, _, b, _, rfl⟩ := h4
      by_cases hm : fMem P u a b
      · exact ⟨u, Or.inl hm, P.le_refl u⟩
      · unfold fMem at hm
        simp only [not_forall, not_exists, not_and] at hm
        obtain ⟨r, hru, hno⟩ := hm
        exact ⟨r, Or.inr fun t htr b' qb hb htb hf => hno t htr b' qb hb htb hf, hru⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h5
      obtain ⟨ψ, χ, ρ, p, q, himp, hψ, rfl⟩ := hn
      by_cases hc : ∃ w, P.le w u ∧ P.le w p ∧ P.le w q
      · obtain ⟨w, hwu, hwp, hwq⟩ := hc
        obtain ⟨s, hsw, hχ⟩ := himp w hwp (Force_mono hwq hψ)
        exact ⟨s, Or.inl hχ, P.le_trans hsw hwu⟩
      · exact ⟨u, Or.inr hc, P.le_refl u⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h6
      obtain ⟨ψ, χ, ρ, rfl⟩ := hn
      by_cases hi : Force P cls (.imp ψ χ) u (Subtype.val ∘ ρ)
      · exact ⟨u, Or.inl hi, P.le_refl u⟩
      · simp only [Force, not_forall, not_exists, not_and] at hi
        obtain ⟨r, hru, hψ, hno⟩ := hi
        exact ⟨r, Or.inr ⟨hψ, hno⟩, hru⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h7
      obtain ⟨φ, ρ, σ, p, hσ, hall, rfl⟩ := hn
      by_cases hc : FCompat P u p
      · obtain ⟨w, hwu, hwp⟩ := hc
        obtain ⟨s, hsw, hφ⟩ := hall σ.1 hσ w hwp
        exact ⟨s, Or.inl hφ, P.le_trans hsw hwu⟩
      · exact ⟨u, Or.inr hc, P.le_refl u⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h8
      obtain ⟨φ, ρ, rfl⟩ := hn
      by_cases ha : Force P cls (.all φ) u (Subtype.val ∘ ρ)
      · exact ⟨u, Or.inl ha, P.le_refl u⟩
      · simp only [Force, not_forall, not_exists, not_and] at ha
        obtain ⟨σ, hσ, r, hru, hno⟩ := ha
        exact ⟨r, Or.inr ⟨σ, hσ, hno⟩, hru⟩
  exact unpack

private lemma filter_compat3 {P : FPoset} {F : Set P.Cond} (hF : IsFFilter P F)
    {a b c : P.Cond} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) :
    ∃ w ∈ F, P.le w a ∧ P.le w b ∧ P.le w c := by
  obtain ⟨u, hu, hua, hub⟩ := hF.2.2 ha hb
  obtain ⟨w, hw, hwu, hwc⟩ := hF.2.2 hu hc
  exact ⟨w, hw, P.le_trans hwu hua, P.le_trans hwu hub, hwc⟩

private lemma truth_eq {P : FPoset} {cls : ZFSet.{0} → Prop} {C : Set ZFSet.{0}}
    (hts : TruthSetup P cls C) {F : Set P.Cond} (hF : IsFFilter P F)
    (hgen : ∀ D ∈ truthDenseFam P cls C, ∃ p ∈ F, p ∈ D)
    {a b : ZFSet.{0}} (ha : a ∈ C) (hb : b ∈ C) :
    evalC P C F a = evalC P C F b ↔ ∃ p ∈ F, fEq P p a b := by
  constructor
  · intro heq
    have hDmem : dEqDec P a b ∈ truthDenseFam P cls C :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩))))))
    obtain ⟨s, hsF, hsD⟩ := hgen _ hDmem
    rcases hsD with hf | hL | hR
    · exact ⟨s, hsF, hf⟩
    · obtain ⟨a', ha'C, qa, ha'mem, hsqa, hno⟩ := hts.wit_neg a ha b hb s hL
      have hmemA : evalC P C F a' ∈ evalC P C F a :=
        (mem_evalC_iff P C F a _).mpr ⟨a', ha'C, qa, hF.2.1 hsF hsqa, ha'mem, rfl⟩
      rw [heq, mem_evalC_iff] at hmemA
      obtain ⟨b', hb'C, qb, hqbF, hb'mem, hab'⟩ := hmemA
      obtain ⟨p, hpF, hfeq⟩ := (truth_eq hts hF hgen ha'C hb'C).mp hab'
      obtain ⟨t, _, hts', htqb, htp⟩ := filter_compat3 hF hsF hqbF hpF
      exact False.elim (hno t hts' b' qb hb'mem htqb (fEq_mono htp hfeq))
    · obtain ⟨b', hb'C, qb, hb'mem, hsqb, hno⟩ := hts.wit_neg b hb a ha s
        (by obtain ⟨b', qb, h1, h2, h3⟩ := hR
            exact ⟨b', qb, h1, h2, fun t ht a' qa ha' hta hf =>
              h3 t ht a' qa ha' hta (fEq_symm hf)⟩)
      have hmemB : evalC P C F b' ∈ evalC P C F b :=
        (mem_evalC_iff P C F b _).mpr ⟨b', hb'C, qb, hF.2.1 hsF hsqb, hb'mem, rfl⟩
      rw [← heq, mem_evalC_iff] at hmemB
      obtain ⟨a', ha'C, qa, hqaF, ha'mem, hba'⟩ := hmemB
      obtain ⟨p, hpF, hfeq⟩ := (truth_eq hts hF hgen hb'C ha'C).mp hba'
      obtain ⟨t, _, hts', htqa, htp⟩ := filter_compat3 hF hsF hqaF hpF
      exact False.elim (hno t hts' a' qa ha'mem htqa (fEq_mono htp hfeq))
  · rintro ⟨p, hpF, hfeq⟩
    rw [fEq] at hfeq
    ext y
    simp only [mem_evalC_iff]
    constructor
    · rintro ⟨a', ha'C, qa, hqaF, ha'mem, rfl⟩
      have hDmem : dEqStep P a' b p qa ∈ truthDenseFam P cls C :=
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨a', ha'C, b, hb, p, qa, fun r h1 h2 => by
            obtain ⟨s, hs, b', qb, hb', h3, h4⟩ := hfeq.1 a' qa ha'mem r h1 h2
            exact ⟨s, hs, b', qb, hb', h3, h4⟩, rfl⟩))))))
      obtain ⟨s, hsF, hsD⟩ := hgen _ hDmem
      rcases hsD with hex | hnc
      · obtain ⟨b', hb'C, qb, hb'mem, hsqb, hf'⟩ := hts.wit_pos a' ha'C b hb s hex
        exact ⟨b', hb'C, qb, hF.2.1 hsF hsqb, hb'mem,
          (truth_eq hts hF hgen ha'C hb'C).mpr ⟨s, hsF, hf'⟩⟩
      · obtain ⟨w, _, h1, h2, h3⟩ := filter_compat3 hF hsF hpF hqaF
        exact False.elim (hnc ⟨w, h1, h2, h3⟩)
    · rintro ⟨b', hb'C, qb, hqbF, hb'mem, rfl⟩
      have hstep : ∀ r, P.le r p → P.le r qb → ∃ s, P.le s r ∧ ∃ a' qa,
          ZFSet.pair a' (P.enc qa) ∈ a ∧ P.le s qa ∧ fEq P s b' a' := fun r hrp hrb => by
        obtain ⟨s, hsr, a', qa, ha', hsa, hf'⟩ := hfeq.2 b' qb hb'mem r hrp hrb
        exact ⟨s, hsr, a', qa, ha', hsa, fEq_symm hf'⟩
      have hDmem : dEqStep P b' a p qb ∈ truthDenseFam P cls C :=
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨b', hb'C, a, ha, p, qb, hstep, rfl⟩))))))
      obtain ⟨s, hsF, hsD⟩ := hgen _ hDmem
      rcases hsD with hex | hnc
      · obtain ⟨a', ha'C, qa, ha'mem, hsqa, hf'⟩ := hts.wit_pos b' hb'C a ha s hex
        exact ⟨a', ha'C, qa, hF.2.1 hsF hsqa, ha'mem,
          (truth_eq hts hF hgen hb'C ha'C).mpr ⟨s, hsF, hf'⟩⟩
      · obtain ⟨w, _, h1, h2, h3⟩ := filter_compat3 hF hsF hpF hqbF
        exact False.elim (hnc ⟨w, h1, h2, h3⟩)
termination_by max a.rank b.rank
decreasing_by
  · exact max_lt ((rank_lt_of_pair_mem_left ha'mem).trans_le (le_max_left _ _))
      ((rank_lt_of_pair_mem_left hb'mem).trans_le (le_max_right _ _))
  · exact max_lt ((rank_lt_of_pair_mem_left hb'mem).trans_le (le_max_right _ _))
      ((rank_lt_of_pair_mem_left ha'mem).trans_le (le_max_left _ _))
  · exact max_lt ((rank_lt_of_pair_mem_left ha'mem).trans_le (le_max_left _ _))
      ((rank_lt_of_pair_mem_left hb'mem).trans_le (le_max_right _ _))
  · exact max_lt ((rank_lt_of_pair_mem_left hb'mem).trans_le (le_max_right _ _))
      ((rank_lt_of_pair_mem_left ha'mem).trans_le (le_max_left _ _))

private lemma truth_mem {P : FPoset} {cls : ZFSet.{0} → Prop} {C : Set ZFSet.{0}}
    (hts : TruthSetup P cls C) {F : Set P.Cond} (hF : IsFFilter P F)
    (hgen : ∀ D ∈ truthDenseFam P cls C, ∃ p ∈ F, p ∈ D)
    {a b : ZFSet.{0}} (ha : a ∈ C) (hb : b ∈ C) :
    evalC P C F a ∈ evalC P C F b ↔ ∃ p ∈ F, fMem P p a b := by
  constructor
  · intro hmem
    have hDmem : dMemDec P a b ∈ truthDenseFam P cls C :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩))))
    obtain ⟨s, hsF, hsD⟩ := hgen _ hDmem
    rcases hsD with hf | hno
    · exact ⟨s, hsF, hf⟩
    · obtain ⟨b', hb'C, qb, hqbF, hb'mem, hab'⟩ := (mem_evalC_iff P C F b _).mp hmem
      obtain ⟨p, hpF, hfeq⟩ := (truth_eq hts hF hgen ha hb'C).mp hab'
      obtain ⟨t, _, hts', htqb, htp⟩ := filter_compat3 hF hsF hqbF hpF
      exact False.elim (hno t hts' b' qb hb'mem htqb (fEq_mono htp hfeq))
  · rintro ⟨p, hpF, hfm⟩
    have hDmem : dMemStep P a b p ∈ truthDenseFam P cls C :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, b, hb, p, hfm, rfl⟩)))))
    obtain ⟨s, hsF, hsD⟩ := hgen _ hDmem
    rcases hsD with hex | hnc
    · obtain ⟨b', hb'C, qb, hb'mem, hsqb, hfeq⟩ := hts.wit_pos a ha b hb s hex
      exact (mem_evalC_iff P C F b _).mpr
        ⟨b', hb'C, qb, hF.2.1 hsF hsqb, hb'mem,
          (truth_eq hts hF hgen ha hb'C).mpr ⟨s, hsF, hfeq⟩⟩
    · obtain ⟨w, _, hws, hwp⟩ := hF.2.2 hsF hpF
      exact False.elim (hnc ⟨w, hws, hwp⟩)

private lemma truth_sat {P : FPoset} {cls : ZFSet.{0} → Prop} {C : Set ZFSet.{0}}
    (hCcls : ∀ τ ∈ C, cls τ) (hts : TruthSetup P cls C) {F : Set P.Cond}
    (hF : IsFFilter P F) (hgen : ∀ D ∈ truthDenseFam P cls C, ∃ p ∈ F, p ∈ D) :
    ∀ {n : ℕ} (φ : Formula n) (ρ : Fin n → ZFSet.{0}), (∀ i, ρ i ∈ C) →
      (Sat (evalC P C F '' C) φ (evalC P C F ∘ ρ) ↔ ∃ p ∈ F, Force P cls φ p ρ)
  | _, .mem i j, ρ, hρ => truth_mem hts hF hgen (hρ i) (hρ j)
  | _, .eq i j, ρ, hρ => truth_eq hts hF hgen (hρ i) (hρ j)
  | _, .bot, _, _ => ⟨False.elim, fun ⟨_, _, hf⟩ => hf⟩
  | n, .imp ψ χ, ρ, hρ => by
    simp only [Sat]
    let ρC : Fin n → C := fun i => ⟨ρ i, hρ i⟩
    have hρeq : Subtype.val ∘ ρC = ρ := rfl
    constructor
    · intro himp
      have hDmem : dImpDec P cls ψ χ ρ ∈ truthDenseFam P cls C :=
        Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨n, ψ, χ, ρC, rfl⟩)))
      obtain ⟨s, hsF, hsD⟩ := hgen _ hDmem
      rcases hsD with hf | ⟨hψ, hno⟩
      · exact ⟨s, hsF, hf⟩
      · have hsatψ := (truth_sat hCcls hts hF hgen ψ ρ hρ).mpr ⟨s, hsF, hψ⟩
        obtain ⟨q, hqF, hχ⟩ := (truth_sat hCcls hts hF hgen χ ρ hρ).mp (himp hsatψ)
        obtain ⟨t, _, hts', htq⟩ := hF.2.2 hsF hqF
        exact False.elim (hno t hts' (Force_mono htq hχ))
    · rintro ⟨p, hpF, hf⟩ hsatψ
      obtain ⟨q, hqF, hψ⟩ := (truth_sat hCcls hts hF hgen ψ ρ hρ).mp hsatψ
      have hDmem : dImpStep P cls χ ρ p q ∈ truthDenseFam P cls C :=
        Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
          ⟨n, ψ, χ, ρC, p, q, hf, hψ, rfl⟩))))
      obtain ⟨s, hsF, hsD⟩ := hgen _ hDmem
      rcases hsD with hχ | hnc
      · exact (truth_sat hCcls hts hF hgen χ ρ hρ).mpr ⟨s, hsF, hχ⟩
      · obtain ⟨w, _, h1, h2, h3⟩ := filter_compat3 hF hsF hpF hqF
        exact False.elim (hnc ⟨w, h1, h2, h3⟩)
  | n, .all φ, ρ, hρ => by
    simp only [Sat]
    let ρC : Fin n → C := fun i => ⟨ρ i, hρ i⟩
    have snoc_ev : ∀ σ, Fin.snoc (evalC P C F ∘ ρ) (evalC P C F σ) =
        evalC P C F ∘ Fin.snoc ρ σ :=
      fun σ => funext fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    have snoc_mem : ∀ {σ : ZFSet.{0}}, σ ∈ C → ∀ i : Fin (n + 1),
        (Fin.snoc ρ σ : Fin (n + 1) → ZFSet.{0}) i ∈ C := fun hσ => snoc_mem_set hρ hσ
    constructor
    · intro hall
      have hDmem : dAllDec P cls φ ρ ∈ truthDenseFam P cls C :=
        Or.inr (Set.mem_iUnion.mpr ⟨n, φ, ρC, rfl⟩)
      obtain ⟨s, hsF, hsD⟩ := hgen _ hDmem
      rcases hsD with hf | hex
      · exact ⟨s, hsF, hf⟩
      · obtain ⟨σ, hσC, hno⟩ := hts.wit_all n φ ρ s hρ hex
        have hsat := hall (evalC P C F σ) ⟨σ, hσC, rfl⟩
        rw [snoc_ev σ] at hsat
        obtain ⟨q, hqF, hφ⟩ := (truth_sat hCcls hts hF hgen φ _ (snoc_mem hσC)).mp hsat
        obtain ⟨t, _, hts', htq⟩ := hF.2.2 hsF hqF
        exact False.elim (hno t hts' (Force_mono htq hφ))
    · rintro ⟨p, hpF, hf⟩ _ ⟨σ, hσC, rfl⟩
      have hDmem : dAllStep P cls φ ρ σ p ∈ truthDenseFam P cls C :=
        Or.inl (Or.inr (Set.mem_iUnion.mpr
          ⟨n, φ, ρC, ⟨σ, hσC⟩, p, hCcls σ hσC, hf, rfl⟩))
      obtain ⟨s, hsF, hsD⟩ := hgen _ hDmem
      rcases hsD with hφ | hnc
      · rw [snoc_ev σ]
        exact (truth_sat hCcls hts hF hgen φ _ (snoc_mem hσC)).mpr ⟨s, hsF, hφ⟩
      · obtain ⟨w, _, hws, hwp⟩ := hF.2.2 hsF hpF
        exact False.elim (hnc ⟨w, hws, hwp⟩)

/-! ### Section 3. Concrete posets `posetQ`, `CondP`, `posetProd`, and symmetric names `IsHS` -/

private def CondQ : Type 0 :=
  {s : Finset (ℚ × ℕ × Bool) //
    ∀ r : ℚ, ∀ n : ℕ, ∀ b₁ b₂ : Bool, (r, n, b₁) ∈ s → (r, n, b₂) ∈ s → b₁ = b₂}

private def oneQ : CondQ := ⟨∅, by simp⟩

private def leQ (q₁ q₂ : CondQ) : Prop := q₂.1 ⊆ q₁.1

private def singleQ (r : ℚ) (n : ℕ) (b : Bool) : CondQ :=
  ⟨{(r, n, b)}, fun _ _ _ _ h1 h2 => by
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    exact h1.2.2.trans h2.2.2.symm⟩

private def qDom (q : CondQ) : Finset ℚ := q.1.image Prod.fst

private def qNatDom (q : CondQ) : Finset ℕ := q.1.image (fun t => t.2.1)

private instance countable_CondQ : Countable CondQ := by
  have : Countable (Finset (ℚ × ℕ × Bool)) := inferInstance
  exact Subtype.val_injective.countable

private noncomputable def encNatOf (α : Type 0) [Countable α] : α → ℕ :=
  (exists_injective_nat α).choose

private lemma encNatOf_inj (α : Type 0) [Countable α] : Function.Injective (encNatOf α) :=
  (exists_injective_nat α).choose_spec

private noncomputable def natOmega : ZFSet.{0} := ZFSet.range natOrd

private lemma rank_natOmega : natOmega.rank = Ordinal.omega0 := by
  apply le_antisymm
  · rw [ZFSet.rank_le_iff]
    intro z hz
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
    rw [rank_natOrd]
    exact Ordinal.natCast_lt_omega0 n
  · refine Ordinal.omega0_le.mpr fun n => ?_
    rw [← rank_natOrd n]
    exact (ZFSet.rank_lt_of_mem (ZFSet.mem_range_self n)).le

private noncomputable def codeNat (k : ℕ) : ZFSet.{0} :=
  ZFSet.pair (natOrd k) natOmega

private lemma codeNat_injective : Function.Injective codeNat :=
  fun _ _ h => natOrd_injective (ZFSet.pair_inj.mp h).1

private lemma rank_codeNat (k : ℕ) :
    (codeNat k).rank = Order.succ (Order.succ Ordinal.omega0) := by
  have hk0 : (k : Ordinal.{0}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 k
  have hk1 : Order.succ (k : Ordinal.{0}) < Order.succ Ordinal.omega0 :=
    Order.succ_lt_succ hk0
  have hk2 : Order.succ (Order.succ (k : Ordinal.{0})) ≤
      Order.succ (Order.succ Ordinal.omega0) := (Order.succ_lt_succ hk1).le
  simp only [codeNat, ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton,
    rank_natOrd, rank_natOmega, max_eq_right hk1.le, max_eq_right hk2]

private noncomputable def posetQ : FPoset where
  Cond := CondQ
  le := leQ
  one := oneQ
  enc q := codeNat (encNatOf CondQ q)
  enc_inj := fun _ _ h => encNatOf_inj CondQ (codeNat_injective h)
  le_refl _ := Finset.Subset.rfl
  le_trans h1 h2 := h2.trans h1
  le_one _ := Finset.empty_subset _
  cnt := inferInstance

private lemma compatQ_iff (q₁ q₂ : CondQ) :
    FCompat posetQ q₁ q₂ ↔
      ∀ r n b₁ b₂, (r, n, b₁) ∈ q₁.1 → (r, n, b₂) ∈ q₂.1 → b₁ = b₂ := by
  constructor
  · rintro ⟨w, hw1, hw2⟩ r n b₁ b₂ h1 h2
    exact w.2 r n b₁ b₂ (hw1 h1) (hw2 h2)
  · intro h
    refine ⟨⟨q₁.1 ∪ q₂.1, fun r n b₁ b₂ h1 h2 => ?_⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact q₁.2 r n b₁ b₂ h1 h2
    · exact h r n b₁ b₂ h1 h2
    · exact (h r n b₂ b₁ h2 h1).symm
    · exact q₂.2 r n b₁ b₂ h1 h2

private def joinQ (q₁ q₂ : CondQ) (h : FCompat posetQ q₁ q₂) : CondQ :=
  ⟨q₁.1 ∪ q₂.1, fun r n b₁ b₂ h1 h2 => by
    have hc := (compatQ_iff q₁ q₂).mp h
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact q₁.2 r n b₁ b₂ h1 h2
    · exact hc r n b₁ b₂ h1 h2
    · exact (hc r n b₂ b₁ h2 h1).symm
    · exact q₂.2 r n b₁ b₂ h1 h2⟩

private lemma extendQ_sep (q : CondQ) {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂) :
    ∃ (q' : CondQ) (n : ℕ), leQ q' q ∧ (r₁, n, true) ∈ q'.1 ∧ (r₂, n, false) ∈ q'.1 := by
  let n : ℕ := if h : (qNatDom q).Nonempty then (qNatDom q).max' h + 1 else 0
  have hn : ∀ r b, (r, n, b) ∉ q.1 := by
    intro r b hmem
    have h1 : n ∈ qNatDom q := Finset.mem_image.mpr ⟨(r, n, b), hmem, rfl⟩
    have hne' : (qNatDom q).Nonempty := ⟨n, h1⟩
    have hle : n ≤ (qNatDom q).max' hne' := Finset.le_max' _ n h1
    have hdef : n = (qNatDom q).max' hne' + 1 := dif_pos hne'
    omega
  refine ⟨⟨insert (r₁, n, true) (insert (r₂, n, false) q.1), ?_⟩, n, ?_, ?_, ?_⟩
  · intro r m b₁ b₂ h1 h2
    simp only [Finset.mem_insert, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨h1r, h1m, h1b⟩ | ⟨h1r, h1m, h1b⟩ | h1 <;>
      rcases h2 with ⟨h2r, h2m, h2b⟩ | ⟨h2r, h2m, h2b⟩ | h2
    · exact h1b.trans h2b.symm
    · exact False.elim (hne (h1r.symm.trans h2r))
    · exact False.elim (hn r b₂ (h1m ▸ h2))
    · exact False.elim (hne (h2r.symm.trans h1r))
    · exact h1b.trans h2b.symm
    · exact False.elim (hn r b₂ (h1m ▸ h2))
    · exact False.elim (hn r b₁ (h2m ▸ h1))
    · exact False.elim (hn r b₁ (h2m ▸ h1))
    · exact q.2 r m b₁ b₂ h1 h2
  · exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

private def actCondQ (g : ℚ ≃o ℚ) (q : CondQ) : CondQ :=
  ⟨q.1.image fun t => (g t.1, t.2), fun r n b₁ b₂ h1 h2 => by
    obtain ⟨⟨r₁, n₁, c₁⟩, hm₁, he₁⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨r₂, n₂, c₂⟩, hm₂, he₂⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at he₁ he₂
    obtain ⟨hr₁, hn₁, hc₁⟩ := he₁
    obtain ⟨hr₂, hn₂, hc₂⟩ := he₂
    have hr : r₁ = r₂ := g.injective (hr₁.trans hr₂.symm)
    rw [← hc₁, ← hc₂]
    exact q.2 r₁ n₁ c₁ c₂ hm₁ (hr ▸ hn₁.trans hn₂.symm ▸ hm₂)⟩

private lemma actCondQ_id (q : CondQ) : actCondQ 1 q = q :=
  Subtype.ext (by ext ⟨r, n, b⟩; simp [actCondQ])

private lemma actCondQ_mul (g₁ g₂ : ℚ ≃o ℚ) (q : CondQ) :
    actCondQ (g₁ * g₂) q = actCondQ g₁ (actCondQ g₂ q) :=
  Subtype.ext (by
    ext ⟨r, n, b⟩
    simp only [actCondQ, Finset.mem_image, Prod.exists]
    exact ⟨fun ⟨a, m, c, h, he⟩ => ⟨g₂ a, m, c, ⟨a, m, c, h, rfl⟩, he⟩,
      fun ⟨_, _, _, ⟨a, m, c, h, rfl⟩, he⟩ => ⟨a, m, c, h, he⟩⟩)

private def gplAutQ (g : Gpl) : FAut posetQ where
  toEquiv :=
    { toFun := actCondQ g.1
      invFun := actCondQ g.1⁻¹
      left_inv := fun (q : CondQ) => by
        rw [← actCondQ_mul g.1⁻¹ g.1 q, inv_mul_cancel]; exact actCondQ_id q
      right_inv := fun (q : CondQ) => by
        rw [← actCondQ_mul g.1 g.1⁻¹ q, mul_inv_cancel]; exact actCondQ_id q }
  map_le := fun {q₁ q₂} => by
    constructor
    · intro h ⟨r, n, b⟩ hm
      have h1 : (g.1 r, n, b) ∈ (actCondQ g.1 q₁).1 :=
        h (Finset.mem_image.mpr ⟨(r, n, b), hm, rfl⟩)
      obtain ⟨⟨r', n', b'⟩, hm', he⟩ := Finset.mem_image.mp h1
      simp only [Prod.mk.injEq] at he
      obtain ⟨hr, ⟨rfl, rfl⟩⟩ := he
      rwa [g.1.injective hr] at hm'
    · intro h
      exact Finset.image_subset_image h

private def CondP : Type 0 :=
  {bc : Finset ℚ × Finset ℚ // Disjoint bc.1 bc.2}

private instance countable_CondP : Countable CondP := by
  have : Countable (Finset ℚ × Finset ℚ) := inferInstance
  exact Subtype.val_injective.countable

private def oneP : CondP := ⟨(∅, ∅), disjoint_bot_left⟩

private def leP (p₁ p₂ : CondP) : Prop := p₂.1.1 ⊆ p₁.1.1 ∧ p₂.1.2 ⊆ p₁.1.2

private lemma leP_refl (p : CondP) : leP p p := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩

private lemma leP_trans {p₁ p₂ p₃ : CondP} (h1 : leP p₁ p₂) (h2 : leP p₂ p₃) : leP p₁ p₃ :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private def leftP (r : ℚ) : CondP := ⟨({r}, ∅), disjoint_bot_right⟩

private def rightP (r : ℚ) : CondP := ⟨(∅, {r}), disjoint_bot_left⟩

private def compatP (p₁ p₂ : CondP) : Prop :=
  Disjoint (p₁.1.1 ∪ p₂.1.1) (p₁.1.2 ∪ p₂.1.2)

private def joinP (p₁ p₂ : CondP) (h : compatP p₁ p₂) : CondP :=
  ⟨(p₁.1.1 ∪ p₂.1.1, p₁.1.2 ∪ p₂.1.2), h⟩

private lemma compatP_iff_exists (p₁ p₂ : CondP) :
    compatP p₁ p₂ ↔ ∃ p₃ : CondP, leP p₃ p₁ ∧ leP p₃ p₂ := by
  constructor
  · intro h
    exact ⟨joinP p₁ p₂ h,
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩
  · rintro ⟨p₃, ⟨h1L, h1R⟩, ⟨h2L, h2R⟩⟩
    exact p₃.2.mono (Finset.union_subset h1L h2L) (Finset.union_subset h1R h2R)

private def actCondP (g : ℚ ≃o ℚ) (p : CondP) : CondP :=
  ⟨(p.1.1.image g, p.1.2.image g),
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp p.2 hr₁ (g.injective heq ▸ hr₂)⟩

private lemma actCondP_id (p : CondP) : actCondP 1 p = p :=
  Subtype.ext (Prod.ext (by simp [actCondP]) (by simp [actCondP]))

private lemma actCondP_mul (g₁ g₂ : ℚ ≃o ℚ) (p : CondP) :
    actCondP (g₁ * g₂) p = actCondP g₁ (actCondP g₂ p) :=
  Subtype.ext (Prod.ext
    (by simp only [actCondP, Finset.image_image]; rfl)
    (by simp only [actCondP, Finset.image_image]; rfl))

private lemma actCondP_one (g : ℚ ≃o ℚ) : actCondP g oneP = oneP :=
  Subtype.ext (by simp [actCondP, oneP])

private noncomputable def posetProd : FPoset where
  Cond := CondQ × CondP
  le a b := leQ a.1 b.1 ∧ leP a.2 b.2
  one := (oneQ, oneP)
  enc qp := codeNat (encNatOf (CondQ × CondP) qp)
  enc_inj := fun _ _ h => encNatOf_inj (CondQ × CondP) (codeNat_injective h)
  le_refl qp := ⟨Finset.Subset.rfl, leP_refl qp.2⟩
  le_trans h1 h2 := ⟨h2.1.trans h1.1, leP_trans h1.2 h2.2⟩
  le_one _ := ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _⟩
  cnt := inferInstance

private def gplAutProd (g : Gpl) : FAut posetProd where
  toEquiv :=
    { toFun := fun qp => (actCondQ g.1 qp.1, actCondP g.1 qp.2)
      invFun := fun qp => (actCondQ g.1⁻¹ qp.1, actCondP g.1⁻¹ qp.2)
      left_inv := fun (qp : CondQ × CondP) => Prod.ext
        (by dsimp only; rw [← actCondQ_mul g.1⁻¹ g.1 qp.1, inv_mul_cancel]; exact actCondQ_id qp.1)
        (by dsimp only; rw [← actCondP_mul g.1⁻¹ g.1 qp.2, inv_mul_cancel]; exact actCondP_id qp.2)
      right_inv := fun (qp : CondQ × CondP) => Prod.ext
        (by dsimp only; rw [← actCondQ_mul g.1 g.1⁻¹ qp.1, mul_inv_cancel]; exact actCondQ_id qp.1)
        (by
          dsimp only
          rw [← actCondP_mul g.1 g.1⁻¹ qp.2, mul_inv_cancel]; exact actCondP_id qp.2) }
  map_le := fun {a b} => by
    refine and_congr (gplAutQ g).map_le ?_
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp (h1 (Finset.mem_image_of_mem g.1 hr))
        rwa [g.1.injective heq] at hr'
      · obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp (h2 (Finset.mem_image_of_mem g.1 hr))
        rwa [g.1.injective heq] at hr'
    · rintro ⟨h1, h2⟩
      exact ⟨Finset.image_subset_image h1, Finset.image_subset_image h2⟩

/-- Core single-point-move compatibility lemma for `ℚ₀ × ℙ_ℚ`. -/
private lemma compat_move_point (q : CondQ) (p : CondP) (g : Gpl) (x : ℚ)
    (hfix : ∀ r ∈ (qDom q ∪ p.1.1 ∪ p.1.2).erase x, (g.1 : ℚ ≃o ℚ) r = r)
    (hout : (g.1 : ℚ ≃o ℚ) x ∉ qDom q ∪ p.1.1 ∪ p.1.2) :
    FCompat posetProd (q, p) ((gplAutProd g).toEquiv (q, p)) := by
  have hQ : FCompat posetQ q (actCondQ g.1 q) := by
    rw [compatQ_iff]
    intro r n b₁ b₂ h1 h2
    obtain ⟨⟨r₀, n₀, b₀⟩, hm₀, heq⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hr, hn₀, hb₀⟩ := heq
    have hrD : r ∈ qDom q := Finset.mem_image.mpr ⟨(r, n, b₁), h1, rfl⟩
    by_cases hrx : r₀ = x
    · subst hrx
      exact False.elim (hout (by simp [hr, hrD]))
    · have hr₀D : r₀ ∈ qDom q := Finset.mem_image.mpr ⟨(r₀, n₀, b₀), hm₀, rfl⟩
      have hgf : g.1 r₀ = r₀ := hfix r₀ (Finset.mem_erase.mpr ⟨hrx, by simp [hr₀D]⟩)
      have heqr : r₀ = r := hgf.symm.trans hr
      rw [← hb₀]
      exact q.2 r₀ n b₁ b₀ (heqr.symm ▸ h1) (hn₀ ▸ hm₀)
  have hP : compatP p (actCondP g.1 p) := by
    rw [compatP, Finset.disjoint_left]
    intro r hL hR
    rcases Finset.mem_union.mp hL with hL | hL <;> rcases Finset.mem_union.mp hR with hR | hR
    · exact Finset.disjoint_left.mp p.2 hL hR
    · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hR
      by_cases hrx : r₀ = x
      · subst hrx; exact hout (by simp [hL])
      · rw [hfix r₀ (Finset.mem_erase.mpr ⟨hrx, by simp [hr₀]⟩)] at hL
        exact Finset.disjoint_left.mp p.2 hL hr₀
    · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hL
      by_cases hrx : r₀ = x
      · subst hrx; exact hout (by simp [hR])
      · rw [hfix r₀ (Finset.mem_erase.mpr ⟨hrx, by simp [hr₀]⟩)] at hR
        exact Finset.disjoint_left.mp p.2 hr₀ hR
    · exact Finset.disjoint_left.mp (actCondP g.1 p).2 hL hR
  obtain ⟨q', hq1, hq2⟩ := hQ
  obtain ⟨p', hp1, hp2⟩ := (compatP_iff_exists _ _).mp hP
  exact ⟨(q', p'), ⟨hq1, hp1⟩, ⟨hq2, hp2⟩⟩

private noncomputable def actQ (g : Gpl) : ZFSet.{0} → ZFSet.{0} :=
  actName posetQ (gplAutQ g)

private lemma mem_actQ_iff (g : Gpl) (τ w : ZFSet.{0}) :
    w ∈ actQ g τ ↔
      ∃ σ : ZFSet.{0}, ∃ q : CondQ,
        ZFSet.pair σ (posetQ.enc q) ∈ τ ∧
        w = ZFSet.pair (actQ g σ) (posetQ.enc (actCondQ g.1 q)) :=
  mem_actName_iff posetQ (gplAutQ g) τ w

private lemma pair_mem_actQ_iff (g : Gpl) (τ σ' : ZFSet.{0}) (q' : CondQ) :
    ZFSet.pair σ' (posetQ.enc q') ∈ actQ g τ ↔
      ∃ σ : ZFSet.{0}, ∃ q : CondQ,
        ZFSet.pair σ (posetQ.enc q) ∈ τ ∧ σ' = actQ g σ ∧ q' = actCondQ g.1 q :=
  pair_mem_actName_iff posetQ (gplAutQ g) τ σ' q'

private noncomputable def actProd (g : Gpl) : ZFSet.{0} → ZFSet.{0} :=
  actName posetProd (gplAutProd g)

private lemma actQ_one {τ : ZFSet.{0}} (hτ : IsFName posetQ τ) : actQ 1 τ = τ :=
  actName_id (gplAutQ 1) actCondQ_id hτ

private lemma faut_ext {P : FPoset} {α β : FAut P} (h : α.toEquiv = β.toEquiv) : α = β := by
  cases α; cases β; dsimp only at h; subst h; rfl

private lemma actQ_mul (g₁ g₂ : Gpl) (τ : ZFSet.{0}) :
    actQ (g₁ * g₂) τ = actQ g₁ (actQ g₂ τ) := by
  unfold actQ
  rw [actName_comp]
  have he : (⟨(gplAutQ g₂).toEquiv.trans (gplAutQ g₁).toEquiv,
      fun {_ _} => (gplAutQ g₁).map_le.trans (gplAutQ g₂).map_le⟩ : FAut posetQ) =
      gplAutQ (g₁ * g₂) := by
    exact faut_ext (Equiv.ext fun (q : CondQ) => (actCondQ_mul g₁.1 g₂.1 q).symm)
  rw [he]

private lemma actProd_one {τ : ZFSet.{0}} (hτ : IsFName posetProd τ) : actProd 1 τ = τ :=
  actName_id (gplAutProd 1) (fun ⟨q, p⟩ => Prod.ext (actCondQ_id q) (actCondP_id p)) hτ

private lemma actProd_mul (g₁ g₂ : Gpl) (τ : ZFSet.{0}) :
    actProd (g₁ * g₂) τ = actProd g₁ (actProd g₂ τ) := by
  unfold actProd
  rw [actName_comp]
  have he : (⟨(gplAutProd g₂).toEquiv.trans (gplAutProd g₁).toEquiv,
      fun {_ _} => (gplAutProd g₁).map_le.trans (gplAutProd g₂).map_le⟩ : FAut posetProd) =
      gplAutProd (g₁ * g₂) := by
    exact faut_ext (Equiv.ext fun (qp : CondQ × CondP) =>
      Prod.ext (actCondQ_mul g₁.1 g₂.1 qp.1).symm (actCondP_mul g₁.1 g₂.1 qp.2).symm)
  rw [he]

private def HasSupp (S : Finset ℚ) (τ : ZFSet.{0}) : Prop :=
  ∀ g : Gpl, (∀ s ∈ S, (g.1 : ℚ ≃o ℚ) s = s) → actQ g τ = τ

private lemma HasSupp.mono {S T : Finset ℚ} {τ : ZFSet.{0}}
    (hST : S ⊆ T) (h : HasSupp S τ) : HasSupp T τ :=
  fun g hg => h g fun s hs => hg s (hST hs)

private inductive IsHS : ZFSet.{0} → Prop
  | intro (τ : ZFSet.{0}) (hfn : IsFName posetQ τ)
      (hsupp : ∃ S : Finset ℚ, HasSupp S τ)
      (hch : ∀ σ : ZFSet.{0}, ∀ q : CondQ, ZFSet.pair σ (posetQ.enc q) ∈ τ → IsHS σ) :
      IsHS τ

private lemma isHS_isFName {τ : ZFSet.{0}} (h : IsHS τ) : IsFName posetQ τ := by
  cases h with | intro _ hfn _ _ => exact hfn

private lemma isHS_supp {τ : ZFSet.{0}} (h : IsHS τ) : ∃ S : Finset ℚ, HasSupp S τ := by
  cases h with | intro _ _ hs _ => exact hs

private lemma isHS_child {τ σ : ZFSet.{0}} {q : CondQ}
    (h : IsHS τ) (hm : ZFSet.pair σ (posetQ.enc q) ∈ τ) : IsHS σ := by
  cases h with | intro _ _ _ hc => exact hc σ q hm

private lemma isHS_actQ (g : Gpl) {τ : ZFSet.{0}} (h : IsHS τ) : IsHS (actQ g τ) := by
  induction h with
  | intro τ hfn hsupp _ ih =>
    obtain ⟨S, hS⟩ := hsupp
    refine IsHS.intro _ (isFName_actName posetQ (gplAutQ g) τ) ⟨S.image g.1, ?_⟩ ?_
    · intro k hk
      have hfix : ∀ s ∈ S, ((g⁻¹ * k * g).1 : ℚ ≃o ℚ) s = s := by
        intro s hs
        have hks : (k.1 : ℚ ≃o ℚ) (g.1 s) = g.1 s := hk _ (Finset.mem_image_of_mem g.1 hs)
        change g.1⁻¹ (k.1 (g.1 s)) = s
        rw [hks]
        exact g.1.symm_apply_apply s
      calc actQ k (actQ g τ) = actQ (k * g) τ := (actQ_mul k g τ).symm
        _ = actQ (g * (g⁻¹ * k * g)) τ := by group
        _ = actQ g (actQ (g⁻¹ * k * g) τ) := actQ_mul _ _ τ
        _ = actQ g τ := by rw [hS _ hfix]
    · intro σ' q' hm
      obtain ⟨σ, q, hmem, rfl, rfl⟩ := (pair_mem_actName_iff posetQ (gplAutQ g) τ σ' q').mp hm
      exact ih σ q hmem

private lemma gplAutQ_symm (g : Gpl) : (gplAutQ g).symm = gplAutQ g⁻¹ := rfl

private lemma gplAutProd_symm (g : Gpl) : (gplAutProd g).symm = gplAutProd g⁻¹ := rfl

private def ForceHS {n : ℕ} : Formula n → CondQ → (Fin n → ZFSet.{0}) → Prop :=
  Force posetQ IsHS

private lemma ForceHS_act (g : Gpl) {n : ℕ} (φ : Formula n) (q : CondQ)
    (ρ : Fin n → ZFSet.{0}) :
    ForceHS φ (actCondQ g.1 q) (actQ g ∘ ρ) ↔ ForceHS φ q ρ :=
  Force_act (gplAutQ g) (fun _ => isHS_isFName) (fun _ => isHS_actQ g)
    (fun _ => isHS_actQ g⁻¹) φ q ρ

/-! ### Section 4. Concrete symmetric names, `flat`, `trimQ`, and `ForceVG` -/

private lemma actCondQ_one (g : Gpl) : actCondQ g.1 oneQ = oneQ :=
  Subtype.ext (by simp [actCondQ, oneQ])

private lemma actCondQ_single (g : Gpl) (r : ℚ) (n : ℕ) (b : Bool) :
    actCondQ g.1 (singleQ r n b) = singleQ (g.1 r) n b :=
  Subtype.ext (by simp [actCondQ, singleQ])

private lemma isHS_of_mem_pairs {τ : ZFSet.{0}} (S : Finset ℚ)
    (hfn : ∀ z ∈ τ, ∃ σ : ZFSet.{0}, ∃ q : CondQ, z = ZFSet.pair σ (posetQ.enc q) ∧ IsHS σ)
    (hclosed : ∀ g : Gpl, (∀ s ∈ S, (g.1 : ℚ ≃o ℚ) s = s) →
      ∀ σ : ZFSet.{0}, ∀ q : CondQ, ZFSet.pair σ (posetQ.enc q) ∈ τ →
        ZFSet.pair (actQ g σ) (posetQ.enc (actCondQ g.1 q)) ∈ τ) :
    HasSupp S τ ∧ IsHS τ := by
  have hF : IsFName posetQ τ :=
    isFName_mk τ fun z hz => by
      obtain ⟨σ, q, rfl, hσ⟩ := hfn z hz
      exact ⟨σ, q, rfl, isHS_isFName hσ⟩
  have hsupp : HasSupp S τ := by
    intro g hg
    have hg' : ∀ s ∈ S, ((g⁻¹).1 : ℚ ≃o ℚ) s = s := fun s hs => by
      change g.1.symm s = s
      exact (g.1.symm_apply_eq).mpr (hg s hs).symm
    ext z
    rw [mem_actQ_iff]
    constructor
    · rintro ⟨σ, q, hmem, rfl⟩
      exact hclosed g hg σ q hmem
    · intro hz
      obtain ⟨σ, q, rfl, hσ⟩ := hfn z hz
      have hm' := hclosed g⁻¹ hg' σ q hz
      refine ⟨actQ g⁻¹ σ, actCondQ (g⁻¹).1 q, hm', ?_⟩
      have h1 : actQ g (actQ g⁻¹ σ) = σ := by
        rw [← actQ_mul, mul_inv_cancel]; exact actQ_one (isHS_isFName hσ)
      have h2 : actCondQ g.1 (actCondQ (g⁻¹).1 q) = q := by
        rw [← actCondQ_mul]; change actCondQ (g.1 * g.1⁻¹) q = q
        rw [mul_inv_cancel]; exact actCondQ_id q
      rw [h1, h2]
  refine ⟨hsupp, IsHS.intro τ hF ⟨S, hsupp⟩ fun σ q hm => ?_⟩
  obtain ⟨σ', _, heq, hσ'⟩ := hfn _ hm
  exact (ZFSet.pair_inj.mp heq).1 ▸ hσ'

private lemma isHS_empty : HasSupp ∅ (∅ : ZFSet.{0}) ∧ IsHS (∅ : ZFSet.{0}) :=
  isHS_of_mem_pairs ∅ (by simp) (by simp)

private noncomputable def upairQ (a b : ZFSet.{0}) : ZFSet.{0} :=
  {ZFSet.pair a (posetQ.enc oneQ), ZFSet.pair b (posetQ.enc oneQ)}

private lemma actQ_upairQ (g : Gpl) (a b : ZFSet.{0}) :
    actQ g (upairQ a b) = upairQ (actQ g a) (actQ g b) := by
  ext z
  rw [mem_actQ_iff]
  simp only [upairQ, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj]
  constructor
  · rintro ⟨σ, q, (⟨rfl, hq⟩ | ⟨rfl, hq⟩), rfl⟩
    · obtain rfl := posetQ.enc_inj hq; left; simp [actCondQ_one]
    · obtain rfl := posetQ.enc_inj hq; right; simp [actCondQ_one]
  · rintro (rfl | rfl)
    · exact ⟨a, oneQ, Or.inl ⟨rfl, rfl⟩, by simp [actCondQ_one]⟩
    · exact ⟨b, oneQ, Or.inr ⟨rfl, rfl⟩, by simp [actCondQ_one]⟩

private lemma isHS_upairQ {a b : ZFSet.{0}} {Sa Sb : Finset ℚ}
    (ha : IsHS a) (hb : IsHS b) (hSa : HasSupp Sa a) (hSb : HasSupp Sb b) :
    HasSupp (Sa ∪ Sb) (upairQ a b) ∧ IsHS (upairQ a b) := by
  have hs : HasSupp (Sa ∪ Sb) (upairQ a b) := fun g hg => by
    rw [actQ_upairQ,
      hSa g (fun s hs => hg s (Finset.mem_union_left _ hs)),
      hSb g (fun s hs => hg s (Finset.mem_union_right _ hs))]
  refine ⟨hs, (isHS_of_mem_pairs (Sa ∪ Sb) ?_ ?_).2⟩
  · intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl | rfl
    · exact ⟨a, oneQ, rfl, ha⟩
    · exact ⟨b, oneQ, rfl, hb⟩
  · intro g hg σ q hm
    rcases ZFSet.mem_pair.mp hm with he | he <;> obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he <;>
      obtain rfl := posetQ.enc_inj hq
    · rw [hSa g (fun s hs => hg s (Finset.mem_union_left _ hs)), actCondQ_one]; simp [upairQ]
    · rw [hSb g (fun s hs => hg s (Finset.mem_union_right _ hs)), actCondQ_one]; simp [upairQ]

private noncomputable def pairQ (a b : ZFSet.{0}) : ZFSet.{0} :=
  upairQ (upairQ a a) (upairQ a b)

private lemma actQ_pairQ (g : Gpl) (a b : ZFSet.{0}) :
    actQ g (pairQ a b) = pairQ (actQ g a) (actQ g b) := by
  simp [pairQ, actQ_upairQ]

private lemma isHS_pairQ {a b : ZFSet.{0}} {Sa Sb : Finset ℚ}
    (ha : IsHS a) (hb : IsHS b) (hSa : HasSupp Sa a) (hSb : HasSupp Sb b) :
    HasSupp (Sa ∪ Sb) (pairQ a b) ∧ IsHS (pairQ a b) := by
  have h1 := isHS_upairQ ha ha hSa hSa
  rw [Finset.union_idempotent] at h1
  have h2 := isHS_upairQ ha hb hSa hSb
  have h3 := isHS_upairQ h1.2 h2.2 h1.1 h2.1
  have hu : Sa ∪ (Sa ∪ Sb) = Sa ∪ Sb := by ext; simp
  rwa [hu] at h3

private noncomputable def checkNatQ : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (ZFSet.pair (checkNatQ n) (posetQ.enc oneQ)) (checkNatQ n)

private lemma isHS_checkNatQ (n : ℕ) : HasSupp ∅ (checkNatQ n) ∧ IsHS (checkNatQ n) := by
  induction n with
  | zero => exact isHS_empty
  | succ n ih =>
    refine isHS_of_mem_pairs ∅ ?_ ?_
    · intro z hz
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
      · exact ⟨checkNatQ n, oneQ, rfl, ih.2⟩
      · cases ih.2 with | intro _ hfn _ hc =>
        cases hfn with | intro _ hf _ =>
        obtain ⟨σ, q, rfl⟩ := hf z hz
        exact ⟨σ, q, rfl, hc σ q hz⟩
    · intro g _ σ q hm
      rcases ZFSet.mem_insert_iff.mp hm with he | hm
      · obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he
        obtain rfl := posetQ.enc_inj hq
        rw [ih.1 g (by simp), actCondQ_one]
        exact ZFSet.mem_insert _ _
      · apply ZFSet.mem_insert_of_mem
        have : ZFSet.pair (actQ g σ) (posetQ.enc (actCondQ g.1 q)) ∈ actQ g (checkNatQ n) :=
          (mem_actName_iff _ _ _ _).mpr ⟨σ, q, hm, rfl⟩
        rwa [ih.1 g (by simp)] at this

private noncomputable def omegaQ : ZFSet.{0} :=
  ZFSet.range fun n : ℕ => ZFSet.pair (checkNatQ n) (posetQ.enc oneQ)

private lemma isHS_omegaQ : HasSupp ∅ omegaQ ∧ IsHS omegaQ := by
  refine isHS_of_mem_pairs ∅ ?_ ?_
  · intro z hz
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨checkNatQ n, oneQ, rfl, (isHS_checkNatQ n).2⟩
  · intro g _ σ q hm
    obtain ⟨n, he⟩ := ZFSet.mem_range.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    rw [(isHS_checkNatQ n).1 g (by simp), actCondQ_one]
    exact ZFSet.mem_range_self n

private noncomputable def cohenQ (r : ℚ) : ZFSet.{0} :=
  ZFSet.range fun n : ℕ => ZFSet.pair (checkNatQ n) (posetQ.enc (singleQ r n true))

private lemma actQ_cohenQ (g : Gpl) (r : ℚ) : actQ g (cohenQ r) = cohenQ (g.1 r) := by
  ext z
  rw [mem_actQ_iff]; simp only [cohenQ, ZFSet.mem_range]
  constructor
  · rintro ⟨σ, q, ⟨n, he⟩, rfl⟩
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    exact ⟨n, by rw [(isHS_checkNatQ n).1 g (by simp), actCondQ_single]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨checkNatQ n, singleQ r n true, ⟨n, rfl⟩,
      by rw [(isHS_checkNatQ n).1 g (by simp), actCondQ_single]⟩

private lemma isHS_cohenQ (r : ℚ) : HasSupp {r} (cohenQ r) ∧ IsHS (cohenQ r) := by
  have hs : HasSupp {r} (cohenQ r) := fun g hg => by
    rw [actQ_cohenQ, hg r (Finset.mem_singleton_self r)]
  refine ⟨hs, IsHS.intro _ (isFName_mk _ fun z hz => ?_) ⟨{r}, hs⟩ fun σ q hm => ?_⟩
  · obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨checkNatQ n, singleQ r n true, rfl, isHS_isFName (isHS_checkNatQ n).2⟩
  · obtain ⟨n, he⟩ := ZFSet.mem_range.mp hm
    exact (ZFSet.pair_inj.mp he.symm).1 ▸ (isHS_checkNatQ n).2

private noncomputable def setAQ : ZFSet.{0} :=
  ZFSet.range fun r : ℚ => ZFSet.pair (cohenQ r) (posetQ.enc oneQ)

private lemma isHS_setAQ : HasSupp ∅ setAQ ∧ IsHS setAQ := by
  refine isHS_of_mem_pairs ∅ ?_ ?_
  · intro z hz
    obtain ⟨r, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨cohenQ r, oneQ, rfl, (isHS_cohenQ r).2⟩
  · intro g _ σ q hm
    obtain ⟨r, he⟩ := ZFSet.mem_range.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    rw [actQ_cohenQ, actCondQ_one]
    exact ZFSet.mem_range.mpr ⟨g.1 r, rfl⟩

private noncomputable def orderAQ : ZFSet.{0} :=
  ZFSet.range fun x : {p : ℚ × ℚ // p.1 < p.2} =>
    ZFSet.pair (pairQ (cohenQ x.1.1) (cohenQ x.1.2)) (posetQ.enc oneQ)

private lemma isHS_orderAQ : HasSupp ∅ orderAQ ∧ IsHS orderAQ := by
  refine isHS_of_mem_pairs ∅ ?_ ?_
  · intro z hz
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_, oneQ, rfl,
      (isHS_pairQ (isHS_cohenQ x.1.1).2 (isHS_cohenQ x.1.2).2
        (isHS_cohenQ x.1.1).1 (isHS_cohenQ x.1.2).1).2⟩
  · intro g _ σ q hm
    obtain ⟨⟨⟨r₁, r₂⟩, hlt⟩, he⟩ := ZFSet.mem_range.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    rw [actQ_pairQ, actQ_cohenQ, actQ_cohenQ, actCondQ_one]
    exact ZFSet.mem_range.mpr ⟨⟨(g.1 r₁, g.1 r₂), g.1.strictMono hlt⟩, rfl⟩

private noncomputable def finAQ (B : Finset ℚ) : ZFSet.{0} :=
  ZFSet.range fun x : B => ZFSet.pair (cohenQ x.1) (posetQ.enc oneQ)

private lemma actQ_finAQ (g : Gpl) (B : Finset ℚ) :
    actQ g (finAQ B) = finAQ (B.image g.1) := by
  ext z
  rw [mem_actQ_iff]; simp only [finAQ, ZFSet.mem_range]
  constructor
  · rintro ⟨σ, q, ⟨⟨r, hr⟩, he⟩, rfl⟩
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    rw [actQ_cohenQ, actCondQ_one]
    exact ⟨⟨g.1 r, Finset.mem_image_of_mem g.1 hr⟩, rfl⟩
  · rintro ⟨⟨r', hr'⟩, rfl⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    exact ⟨cohenQ r, oneQ, ⟨⟨r, hr⟩, rfl⟩, by rw [actQ_cohenQ, actCondQ_one]⟩

private lemma isHS_finAQ (B : Finset ℚ) : HasSupp B (finAQ B) ∧ IsHS (finAQ B) := by
  have hs : HasSupp B (finAQ B) := fun g hg => by
    rw [actQ_finAQ]
    congr 1
    ext r
    simp only [Finset.mem_image]
    exact ⟨by rintro ⟨s, hs, rfl⟩; rwa [hg s hs], fun hr => ⟨r, hr, hg r hr⟩⟩
  refine ⟨hs, IsHS.intro _ (isFName_mk _ fun z hz => ?_) ⟨B, hs⟩ fun σ q hm => ?_⟩
  · obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨cohenQ x.1, oneQ, rfl, isHS_isFName (isHS_cohenQ x.1).2⟩
  · obtain ⟨x, he⟩ := ZFSet.mem_range.mp hm
    exact (ZFSet.pair_inj.mp he.symm).1 ▸ (isHS_cohenQ x.1).2

private noncomputable def finBijQ (B : Finset ℚ) : ZFSet.{0} :=
  let l : List ℚ := B.sort (· ≤ ·)
  ZFSet.range fun i : Fin l.length =>
    ZFSet.pair (pairQ (checkNatQ i.val) (cohenQ (l.get i))) (posetQ.enc oneQ)

private lemma isHS_finBijQ (B : Finset ℚ) : HasSupp B (finBijQ B) ∧ IsHS (finBijQ B) := by
  let l : List ℚ := B.sort (· ≤ ·)
  refine isHS_of_mem_pairs B ?_ ?_
  · intro z hz
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_, oneQ, rfl,
      (isHS_pairQ (isHS_checkNatQ i.val).2 (isHS_cohenQ (l.get i)).2
        (isHS_checkNatQ i.val).1 (isHS_cohenQ (l.get i)).1).2⟩
  · intro g hg σ q hm
    obtain ⟨i, he⟩ := ZFSet.mem_range.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    have hmemB : l.get i ∈ B := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l i)
    rw [actQ_pairQ, (isHS_checkNatQ i.val).1 g (by simp), actQ_cohenQ, hg _ hmemB, actCondQ_one]
    exact ZFSet.mem_range.mpr ⟨i, rfl⟩

private noncomputable def iotaQ (p : CondP) : ZFSet.{0} :=
  pairQ (finAQ p.1.1) (finAQ p.1.2)

private lemma actQ_iotaQ (g : Gpl) (p : CondP) :
    actQ g (iotaQ p) = iotaQ (actCondP g.1 p) := by
  simp [iotaQ, actQ_pairQ, actQ_finAQ, actCondP]

private lemma isHS_iotaQ (p : CondP) :
    HasSupp (p.1.1 ∪ p.1.2) (iotaQ p) ∧ IsHS (iotaQ p) :=
  isHS_pairQ (isHS_finAQ p.1.1).2 (isHS_finAQ p.1.2).2
    (isHS_finAQ p.1.1).1 (isHS_finAQ p.1.2).1

private noncomputable def posetAQ : ZFSet.{0} :=
  ZFSet.range fun p : CondP => ZFSet.pair (iotaQ p) (posetQ.enc oneQ)

private lemma isHS_posetAQ : HasSupp ∅ posetAQ ∧ IsHS posetAQ := by
  refine isHS_of_mem_pairs ∅ ?_ ?_
  · intro z hz
    obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨iotaQ p, oneQ, rfl, (isHS_iotaQ p).2⟩
  · intro g _ σ q hm
    obtain ⟨p, he⟩ := ZFSet.mem_range.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    rw [actQ_iotaQ, actCondQ_one]
    exact ZFSet.mem_range.mpr ⟨actCondP g.1 p, rfl⟩

private noncomputable def leAQ : ZFSet.{0} :=
  ZFSet.range fun x : {pp : CondP × CondP // leP pp.1 pp.2} =>
    ZFSet.pair (pairQ (iotaQ x.1.1) (iotaQ x.1.2)) (posetQ.enc oneQ)

private lemma isHS_leAQ : HasSupp ∅ leAQ ∧ IsHS leAQ := by
  refine isHS_of_mem_pairs ∅ ?_ ?_
  · intro z hz
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_, oneQ, rfl,
      (isHS_pairQ (isHS_iotaQ x.1.1).2 (isHS_iotaQ x.1.2).2
        (isHS_iotaQ x.1.1).1 (isHS_iotaQ x.1.2).1).2⟩
  · intro g _ σ q hm
    obtain ⟨⟨⟨p₁, p₂⟩, hle⟩, he⟩ := ZFSet.mem_range.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    rw [actQ_pairQ, actQ_iotaQ, actQ_iotaQ, actCondQ_one]
    have hle' : leP (actCondP g.1 p₁) (actCondP g.1 p₂) :=
      ⟨Finset.image_subset_image hle.1, Finset.image_subset_image hle.2⟩
    exact ZFSet.mem_range.mpr ⟨⟨(actCondP g.1 p₁, actCondP g.1 p₂), hle'⟩, rfl⟩

private def matchCov (E : Finset (ℚ × ℚ)) : Finset ℚ :=
  E.image Prod.fst ∪ E.image Prod.snd

private noncomputable def matchQ (E : Finset (ℚ × ℚ)) : ZFSet.{0} :=
  (ZFSet.range fun e : E =>
      ZFSet.pair (upairQ (cohenQ e.1.1) (cohenQ e.1.2)) (posetQ.enc oneQ)) ∪
  (ZFSet.range fun z : {r : ℚ // r ∉ matchCov E} =>
      ZFSet.pair (upairQ (cohenQ z.1) (cohenQ z.1)) (posetQ.enc oneQ))

private lemma isHS_matchQ (E : Finset (ℚ × ℚ)) :
    HasSupp (matchCov E) (matchQ E) ∧ IsHS (matchQ E) := by
  refine isHS_of_mem_pairs (matchCov E) ?_ ?_
  · intro z hz
    rcases ZFSet.mem_union.mp hz with hz | hz
    · obtain ⟨e, rfl⟩ := ZFSet.mem_range.mp hz
      exact ⟨_, oneQ, rfl,
        (isHS_upairQ (isHS_cohenQ e.1.1).2 (isHS_cohenQ e.1.2).2
          (isHS_cohenQ e.1.1).1 (isHS_cohenQ e.1.2).1).2⟩
    · obtain ⟨r, rfl⟩ := ZFSet.mem_range.mp hz
      exact ⟨_, oneQ, rfl,
        (isHS_upairQ (isHS_cohenQ r.1).2 (isHS_cohenQ r.1).2
          (isHS_cohenQ r.1).1 (isHS_cohenQ r.1).1).2⟩
  · intro g hg σ q hm
    rcases ZFSet.mem_union.mp hm with hm | hm
    · obtain ⟨⟨⟨x, y⟩, hxy⟩, he⟩ := ZFSet.mem_range.mp hm
      obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
      obtain rfl := posetQ.enc_inj hq
      have hx : x ∈ matchCov E := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩)
      have hy : y ∈ matchCov E :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩)
      rw [actQ_upairQ, actQ_cohenQ, actQ_cohenQ, hg x hx, hg y hy, actCondQ_one]
      exact ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_range.mpr ⟨⟨(x, y), hxy⟩, rfl⟩))
    · obtain ⟨⟨r, hr⟩, he⟩ := ZFSet.mem_range.mp hm
      obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
      obtain rfl := posetQ.enc_inj hq
      have hgr : g.1 r ∉ matchCov E := fun hmem =>
        hr (by
          have : g.1 (g.1 r) = g.1 r := hg _ hmem
          exact g.1.injective this ▸ hmem)
      rw [actQ_upairQ, actQ_cohenQ, actCondQ_one]
      exact ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨⟨g.1 r, hgr⟩, rfl⟩))

private noncomputable def domQ (τ : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.sUnion (ZFSet.sUnion τ)).sep fun σ => ∃ q : CondQ, ZFSet.pair σ (posetQ.enc q) ∈ τ

private lemma mem_domQ_iff {τ σ : ZFSet.{0}} :
    σ ∈ domQ τ ↔ ∃ q : CondQ, ZFSet.pair σ (posetQ.enc q) ∈ τ := by
  unfold domQ
  rw [ZFSet.mem_sep]
  refine ⟨fun h => h.2, fun ⟨q, hq⟩ => ⟨?_, q, hq⟩⟩
  refine ZFSet.mem_sUnion.mpr ⟨{σ}, ?_, ZFSet.mem_singleton.mpr rfl⟩
  exact ZFSet.mem_sUnion.mpr ⟨ZFSet.pair σ (posetQ.enc q), hq, by simp [ZFSet.pair]⟩

private lemma rank_lt_of_mem_domQ {τ σ : ZFSet.{0}} (h : σ ∈ domQ τ) : σ.rank < τ.rank := by
  obtain ⟨q, hq⟩ := mem_domQ_iff.mp h
  exact rank_lt_of_pair_mem_left hq

private lemma mem_domQ_actQ (g : Gpl) (τ σ' : ZFSet.{0}) :
    σ' ∈ domQ (actQ g τ) ↔ ∃ σ ∈ domQ τ, σ' = actQ g σ := by
  rw [mem_domQ_iff]; simp only [pair_mem_actQ_iff, mem_domQ_iff]
  constructor
  · rintro ⟨_, σ, q, hm, rfl, rfl⟩; exact ⟨σ, ⟨q, hm⟩, rfl⟩
  · rintro ⟨σ, ⟨q, hm⟩, rfl⟩; exact ⟨actCondQ g.1 q, σ, q, hm, rfl, rfl⟩

private lemma isHS_of_mem_domQ {τ σ : ZFSet.{0}} (hτ : IsHS τ) (h : σ ∈ domQ τ) : IsHS σ := by
  obtain ⟨q, hq⟩ := mem_domQ_iff.mp h
  exact isHS_child hτ hq

private noncomputable def domStep (S : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sUnion (zfImage domQ S)

private lemma mem_domStep_iff {S σ : ZFSet.{0}} :
    σ ∈ domStep S ↔ ∃ w ∈ S, σ ∈ domQ w := by
  simp only [domStep, ZFSet.mem_sUnion, mem_zfImage]
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hσ⟩ => ⟨w, hw, hσ⟩,
    fun ⟨w, hw, hσ⟩ => ⟨domQ w, ⟨w, hw, rfl⟩, hσ⟩⟩

private noncomputable def domQ3 (τ : ZFSet.{0}) : ZFSet.{0} :=
  domStep (domStep (domQ τ))

private lemma mem_domQ3_iff {τ σ : ZFSet.{0}} :
    σ ∈ domQ3 τ ↔ ∃ w ∈ domQ τ, ∃ u ∈ domQ w, σ ∈ domQ u := by
  rw [domQ3, mem_domStep_iff]; simp only [mem_domStep_iff]
  exact ⟨fun ⟨u, ⟨w, hw, hu⟩, hσ⟩ => ⟨w, hw, u, hu, hσ⟩,
    fun ⟨w, hw, u, hu, hσ⟩ => ⟨u, ⟨w, hw, hu⟩, hσ⟩⟩

private lemma rank_lt_of_mem_domQ3 {τ σ : ZFSet.{0}} (h : σ ∈ domQ3 τ) :
    σ.rank < τ.rank := by
  obtain ⟨w, hw, u, hu, hσ⟩ := mem_domQ3_iff.mp h
  exact (rank_lt_of_mem_domQ hσ).trans ((rank_lt_of_mem_domQ hu).trans (rank_lt_of_mem_domQ hw))

private lemma isHS_of_mem_domQ3 {τ σ : ZFSet.{0}} (hτ : IsHS τ) (h : σ ∈ domQ3 τ) :
    IsHS σ := by
  obtain ⟨w, hw, u, hu, hσ⟩ := mem_domQ3_iff.mp h
  exact isHS_of_mem_domQ (isHS_of_mem_domQ (isHS_of_mem_domQ hτ hw) hu) hσ

private lemma mem_domQ3_actQ (g : Gpl) (τ σ' : ZFSet.{0}) :
    σ' ∈ domQ3 (actQ g τ) ↔ ∃ σ ∈ domQ3 τ, σ' = actQ g σ := by
  constructor
  · intro h
    obtain ⟨w', hw', u', hu', hσ'⟩ := mem_domQ3_iff.mp h
    obtain ⟨w, hw, rfl⟩ := (mem_domQ_actQ g τ w').mp hw'
    obtain ⟨u, hu, rfl⟩ := (mem_domQ_actQ g w u').mp hu'
    obtain ⟨σ, hσ, rfl⟩ := (mem_domQ_actQ g u σ').mp hσ'
    exact ⟨σ, mem_domQ3_iff.mpr ⟨w, hw, u, hu, hσ⟩, rfl⟩
  · rintro ⟨σ, h, rfl⟩
    obtain ⟨w, hw, u, hu, hσ⟩ := mem_domQ3_iff.mp h
    exact mem_domQ3_iff.mpr ⟨actQ g w, (mem_domQ_actQ g τ _).mpr ⟨w, hw, rfl⟩,
      actQ g u, (mem_domQ_actQ g w _).mpr ⟨u, hu, rfl⟩,
      (mem_domQ_actQ g u _).mpr ⟨σ, hσ, rfl⟩⟩

/-! ### Section 4b. First-order macros, `flat`, `trimQ`, and `ZF`-closure symmetric names -/

private def fNot {n : ℕ} (φ : Formula n) : Formula n := .imp φ .bot

private def fAnd {n : ℕ} (φ ψ : Formula n) : Formula n :=
  fNot (.imp φ (fNot ψ))

private def fOr {n : ℕ} (φ ψ : Formula n) : Formula n :=
  .imp (fNot φ) ψ

private def fIff {n : ℕ} (φ ψ : Formula n) : Formula n :=
  fAnd (.imp φ ψ) (.imp ψ φ)

private def fEx {n : ℕ} (φ : Formula (n + 1)) : Formula n :=
  fNot (.all (fNot φ))

private lemma sat_fNot {U : Set ZFSet.{0}} {n : ℕ} {φ : Formula n} {ρ : Fin n → ZFSet.{0}} :
    Sat U (fNot φ) ρ ↔ ¬ Sat U φ ρ := Iff.rfl

private lemma sat_fAnd {U : Set ZFSet.{0}} {n : ℕ} {φ ψ : Formula n} {ρ : Fin n → ZFSet.{0}} :
    Sat U (fAnd φ ψ) ρ ↔ Sat U φ ρ ∧ Sat U ψ ρ := by
  simp only [fAnd, fNot, Sat]; tauto

private lemma sat_fOr {U : Set ZFSet.{0}} {n : ℕ} {φ ψ : Formula n} {ρ : Fin n → ZFSet.{0}} :
    Sat U (fOr φ ψ) ρ ↔ Sat U φ ρ ∨ Sat U ψ ρ := by
  simp only [fOr, fNot, Sat]; tauto

private lemma sat_fIff {U : Set ZFSet.{0}} {n : ℕ} {φ ψ : Formula n} {ρ : Fin n → ZFSet.{0}} :
    Sat U (fIff φ ψ) ρ ↔ (Sat U φ ρ ↔ Sat U ψ ρ) := by
  simp only [fIff, sat_fAnd, Sat]; tauto

private lemma sat_fEx {U : Set ZFSet.{0}} {n : ℕ} {φ : Formula (n + 1)} {ρ : Fin n → ZFSet.{0}} :
    Sat U (fEx φ) ρ ↔ ∃ x ∈ U, Sat U φ (Fin.snoc ρ x) := by
  simp only [fEx, fNot, Sat]; constructor <;> intro h
  · by_contra hno; exact h fun x hx hs => hno ⟨x, hx, hs⟩
  · obtain ⟨x, hx, hs⟩ := h; exact fun hall => hall x hx hs

/-- `isUpairForm a b u` asserts `∀ z, z ∈ u ↔ z = a ∨ z = b`. -/
private def isUpairForm {n : ℕ} (a b u : Fin n) : Formula n :=
  .all (fIff (.mem (Fin.last n) u.castSucc)
    (fOr (.eq (Fin.last n) a.castSucc) (.eq (Fin.last n) b.castSucc)))

private lemma sat_isUpairForm {U : Set ZFSet.{0}} (htr : IsTransitiveModel U)
    {n : ℕ} {a b u : Fin n} {ρ : Fin n → ZFSet.{0}}
    (ha : ρ a ∈ U) (hb : ρ b ∈ U) (hu : ρ u ∈ U) :
    Sat U (isUpairForm a b u) ρ ↔ ρ u = {ρ a, ρ b} := by
  simp only [isUpairForm, Sat, sat_fIff, sat_fOr, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_pair]
    refine ⟨fun hz => (h z (htr hu hz)).mp hz, ?_⟩
    rintro (rfl | rfl)
    · exact (h (ρ a) ha).mpr (Or.inl rfl)
    · exact (h (ρ b) hb).mpr (Or.inr rfl)
  · intro he z _; rw [he]; exact ZFSet.mem_pair

/-- `isPairForm a b p` asserts `p = ZFSet.pair a b = {{a}, {a, b}}`. -/
private def isPairForm {n : ℕ} (a b p : Fin n) : Formula n :=
  fEx (fEx (fAnd (isUpairForm a.castSucc.castSucc a.castSucc.castSucc (Fin.last n).castSucc)
    (fAnd (isUpairForm a.castSucc.castSucc b.castSucc.castSucc (Fin.last (n + 1)))
      (isUpairForm (Fin.last n).castSucc (Fin.last (n + 1)) p.castSucc.castSucc))))

private lemma sat_isPairForm {U : Set ZFSet.{0}} (htr : IsTransitiveModel U)
    (hup : ∀ x ∈ U, ∀ y ∈ U, ({x, y} : ZFSet.{0}) ∈ U)
    {n : ℕ} {a b p : Fin n} {ρ : Fin n → ZFSet.{0}}
    (ha : ρ a ∈ U) (hb : ρ b ∈ U) (hp : ρ p ∈ U) :
    Sat U (isPairForm a b p) ρ ↔ ρ p = ZFSet.pair (ρ a) (ρ b) := by
  unfold isPairForm
  rw [sat_fEx]
  constructor
  · rintro ⟨s, hs, hst⟩
    rw [sat_fEx] at hst; obtain ⟨t, ht, hand⟩ := hst
    rw [sat_fAnd] at hand; obtain ⟨h1, hand2⟩ := hand
    rw [sat_fAnd] at hand2; obtain ⟨h2, h3⟩ := hand2
    let ρ2 : Fin (n + 2) → ZFSet.{0} := Fin.snoc (Fin.snoc ρ s) t
    have hs1 : s = {ρ a, ρ a} := by
      have := (sat_isUpairForm htr (ρ := ρ2) (by simp [ρ2, ha]) (by simp [ρ2, ha])
        (by simp [ρ2, hs])).mp h1
      simpa [ρ2] using this
    have ht1 : t = {ρ a, ρ b} := by
      have := (sat_isUpairForm htr (ρ := ρ2) (by simp [ρ2, ha]) (by simp [ρ2, hb])
        (by simp [ρ2, ht])).mp h2
      simpa [ρ2] using this
    have hp1 : ρ p = {s, t} := by
      have := (sat_isUpairForm htr (ρ := ρ2) (by simp [ρ2, hs]) (by simp [ρ2, ht])
        (by simp [ρ2, hp])).mp h3
      simpa [ρ2] using this
    rw [hp1, hs1, ht1, ZFSet.pair_eq_singleton]; rfl
  · intro hpe
    have hs : ({ρ a} : ZFSet.{0}) ∈ U := ZFSet.pair_eq_singleton (ρ a) ▸ hup _ ha _ ha
    have ht : ({ρ a, ρ b} : ZFSet.{0}) ∈ U := hup _ ha _ hb
    refine ⟨{ρ a}, hs, sat_fEx.mpr ⟨{ρ a, ρ b}, ht, sat_fAnd.mpr ⟨?_, sat_fAnd.mpr ⟨?_, ?_⟩⟩⟩⟩
    · exact (sat_isUpairForm htr (by simp [ha]) (by simp [ha]) (by simp [hs])).mpr (by simp)
    · exact (sat_isUpairForm htr (by simp [ha]) (by simp [hb]) (by simp [ht])).mpr (by simp)
    · exact (sat_isUpairForm htr (by simp [hs]) (by simp [ht]) (by simp [hp])).mpr
        (by simp [hpe, ZFSet.pair])

/-- `pairMemForm` (`Formula 3`): `ZFSet.pair (ρ 0) (ρ 1) ∈ ρ 2`. -/
private def pairMemForm : Formula 3 :=
  fEx (fAnd (isPairForm 0 1 3) (.mem 3 2))

private lemma sat_pairMemForm {U : Set ZFSet.{0}} (htr : IsTransitiveModel U)
    (hup : ∀ x ∈ U, ∀ y ∈ U, ({x, y} : ZFSet.{0}) ∈ U)
    {x y z : ZFSet.{0}} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    Sat U pairMemForm ![x, y, z] ↔ ZFSet.pair x y ∈ z := by
  simp only [pairMemForm, sat_fEx, sat_fAnd]
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    have hpeq : p = ZFSet.pair x y := by
      have := (sat_isPairForm htr hup (ρ := Fin.snoc ![x, y, z] p)
        (by simp [hx]) (by simp [hy]) (by simp [hp])).mp h1
      simpa using this
    have hpm : p ∈ z := by simpa [Sat] using h2
    rwa [hpeq] at hpm
  · intro hm
    have hp : ZFSet.pair x y ∈ U := htr hz hm
    refine ⟨ZFSet.pair x y, hp, ?_, by simp [Sat, hm]⟩
    rw [sat_isPairForm htr hup (by simp [hx]) (by simp [hy]) (by simp [hp])]
    simp

/-- `ZF`-closure operations on symmetric `ℚ₀`-names for `V`. -/
private noncomputable def unionQ (τ : ZFSet.{0}) : ZFSet.{0} :=
  let S := domStep (domQ τ)
  let Qset := ZFSet.range posetQ.enc
  ZFSet.pairSep (fun σ eq =>
    ∃ q : CondQ, eq = posetQ.enc q ∧
      ∃ w : ZFSet.{0}, ∃ q₁ q₂ : CondQ,
        ZFSet.pair w (posetQ.enc q₁) ∈ τ ∧
        ZFSet.pair σ (posetQ.enc q₂) ∈ w ∧
        leQ q q₁ ∧ leQ q q₂) S Qset

private lemma pair_mem_unionQ_iff {τ σ : ZFSet.{0}} {q : CondQ} :
    ZFSet.pair σ (posetQ.enc q) ∈ unionQ τ ↔
      ∃ w : ZFSet.{0}, ∃ q₁ q₂ : CondQ,
        ZFSet.pair w (posetQ.enc q₁) ∈ τ ∧
        ZFSet.pair σ (posetQ.enc q₂) ∈ w ∧
        leQ q q₁ ∧ leQ q q₂ := by
  unfold unionQ
  rw [ZFSet.mem_pairSep]
  constructor
  · rintro ⟨_, _, _, _, heq, q', hq', rest⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain rfl := posetQ.enc_inj hq'
    exact rest
  · rintro ⟨w, q₁, q₂, hw, hσ, h1, h2⟩
    exact ⟨σ, mem_domStep_iff.mpr ⟨w, mem_domQ_iff.mpr ⟨q₁, hw⟩, mem_domQ_iff.mpr ⟨q₂, hσ⟩⟩,
      posetQ.enc q, ZFSet.mem_range_self q, rfl, q, rfl, w, q₁, q₂, hw, hσ, h1, h2⟩

private lemma isHS_unionQ {τ : ZFSet.{0}} (hτ : IsHS τ) : IsHS (unionQ τ) := by
  obtain ⟨S, hS⟩ := isHS_supp hτ
  refine (isHS_of_mem_pairs S ?_ ?_).2
  · intro z hz
    unfold unionQ at hz
    obtain ⟨σ, _, _, _, rfl, q, rfl, w, q₁, q₂, hw, hσ, _, _⟩ := ZFSet.mem_pairSep.mp hz
    exact ⟨σ, q, rfl, isHS_child (isHS_child hτ hw) hσ⟩
  · intro g hg σ q hm
    obtain ⟨w, q₁, q₂, hw, hσ, h1, h2⟩ := pair_mem_unionQ_iff.mp hm
    refine pair_mem_unionQ_iff.mpr ⟨actQ g w, actCondQ g.1 q₁, actCondQ g.1 q₂, ?_, ?_,
      (gplAutQ g).map_le.mpr h1, (gplAutQ g).map_le.mpr h2⟩
    · have : ZFSet.pair (actQ g w) (posetQ.enc (actCondQ g.1 q₁)) ∈ actQ g τ :=
        (mem_actName_iff _ _ _ _).mpr ⟨w, q₁, hw, rfl⟩
      rwa [hS g hg] at this
    · exact (mem_actName_iff _ _ _ _).mpr ⟨σ, q₂, hσ, rfl⟩

private noncomputable def hsSep {n : ℕ} (φ : Formula (n + 1))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.pairSep (fun σ eq =>
    ∃ q : CondQ, eq = posetQ.enc q ∧
      fMem posetQ q σ α ∧ ForceHS φ q (Fin.snoc ρ σ))
    (domQ α) (ZFSet.range posetQ.enc)

private lemma pair_mem_hsSep_iff {n : ℕ} {φ : Formula (n + 1)}
    {ρ : Fin n → ZFSet.{0}} {α σ : ZFSet.{0}} {q : CondQ} :
    ZFSet.pair σ (posetQ.enc q) ∈ hsSep φ ρ α ↔
      σ ∈ domQ α ∧ fMem posetQ q σ α ∧ ForceHS φ q (Fin.snoc ρ σ) := by
  unfold hsSep
  rw [ZFSet.mem_pairSep]
  constructor
  · rintro ⟨_, hσ, _, _, heq, q', hq', hm, hf⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain rfl := posetQ.enc_inj hq'
    exact ⟨hσ, hm, hf⟩
  · rintro ⟨hσ, hm, hf⟩
    exact ⟨σ, hσ, posetQ.enc q, ZFSet.mem_range_self q, rfl, q, rfl, hm, hf⟩

private lemma isHS_hsSep {n : ℕ} (φ : Formula (n + 1))
    {ρ : Fin n → ZFSet.{0}} {α : ZFSet.{0}}
    (hρ : ∀ i, IsHS (ρ i)) (hα : IsHS α) : IsHS (hsSep φ ρ α) := by
  choose Sρ hSρ using fun i => isHS_supp (hρ i)
  obtain ⟨Sα, hSα⟩ := isHS_supp hα
  let S : Finset ℚ := Sα ∪ Finset.univ.biUnion Sρ
  refine (isHS_of_mem_pairs S ?_ ?_).2
  · intro z hz
    unfold hsSep at hz
    obtain ⟨σ, hσ, _, _, rfl, q, rfl, _, _⟩ := ZFSet.mem_pairSep.mp hz
    exact ⟨σ, q, rfl, isHS_of_mem_domQ hα hσ⟩
  · intro g hg σ q hm
    obtain ⟨hσ, hfm, hf⟩ := pair_mem_hsSep_iff.mp hm
    have hgα : actQ g α = α := hSα g fun s hs => hg s (Finset.mem_union_left _ hs)
    have hgρ : ∀ i, actQ g (ρ i) = ρ i := fun i =>
      hSρ i g fun s hs => hg s (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs⟩))
    have hsnoc : actQ g ∘ Fin.snoc ρ σ = Fin.snoc ρ (actQ g σ) :=
      funext fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hgρ]
    refine pair_mem_hsSep_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [← hgα, mem_domQ_actQ]; exact ⟨σ, hσ, rfl⟩
    · have := (fMem_act posetQ (gplAutQ g) q σ α).mpr hfm
      change fMem posetQ (actCondQ g.1 q) (actQ g σ) (actQ g α) at this
      rwa [hgα] at this
    · have := (ForceHS_act g φ q (Fin.snoc ρ σ)).mpr hf
      rwa [hsnoc] at this

private noncomputable def hsPow (α : ZFSet.{0}) : ZFSet.{0} :=
  let Pset := (ZFSet.powerset (ZFSet.prod (domQ α) (ZFSet.range posetQ.enc))).sep IsHS
  zfImage (fun β => ZFSet.pair β (posetQ.enc oneQ)) Pset

private lemma pair_mem_hsPow_iff {α β : ZFSet.{0}} {q : CondQ} :
    ZFSet.pair β (posetQ.enc q) ∈ hsPow α ↔
      q = oneQ ∧ β ⊆ ZFSet.prod (domQ α) (ZFSet.range posetQ.enc) ∧ IsHS β := by
  unfold hsPow
  simp only [mem_zfImage, ZFSet.mem_sep, ZFSet.mem_powerset, ZFSet.pair_inj]
  constructor
  · rintro ⟨_, ⟨hsub, hβ⟩, rfl, hq⟩
    exact ⟨(posetQ.enc_inj hq).symm, hsub, hβ⟩
  · rintro ⟨rfl, hsub, hβ⟩
    exact ⟨β, ⟨hsub, hβ⟩, rfl, rfl⟩

private lemma isHS_hsPow {α : ZFSet.{0}} (hα : IsHS α) : IsHS (hsPow α) := by
  obtain ⟨S, hS⟩ := isHS_supp hα
  refine (isHS_of_mem_pairs S ?_ ?_).2
  · intro z hz
    unfold hsPow at hz
    obtain ⟨β, hβ, rfl⟩ := mem_zfImage.mp hz
    exact ⟨β, oneQ, rfl, (ZFSet.mem_sep.mp hβ).2⟩
  · intro g hg β q hm
    obtain ⟨rfl, hsub, hβ⟩ := pair_mem_hsPow_iff.mp hm
    rw [actCondQ_one]
    refine pair_mem_hsPow_iff.mpr ⟨rfl, ?_, isHS_actQ g hβ⟩
    intro z hz
    obtain ⟨σ, q', hmem, rfl⟩ := (mem_actName_iff _ _ _ _).mp hz
    have hσ : σ ∈ domQ α := (ZFSet.pair_mem_prod.mp (hsub hmem)).1
    have hσ' : actQ g σ ∈ domQ α := by
      rw [← hS g hg, mem_domQ_actQ]; exact ⟨σ, hσ, rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨hσ', ZFSet.mem_range_self _⟩

private lemma rank_actQ_eq (g : Gpl) {τ : ZFSet.{0}} (hτ : IsHS τ) :
    (actQ g τ).rank = τ.rank :=
  rank_actName_eq (gplAutQ g)
    (fun _ => (rank_codeNat _).trans (rank_codeNat _).symm) (isHS_isFName hτ)

private noncomputable def hsReplRank {n : ℕ} (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0}) : Ordinal.{0} :=
  let idx := {σ : ZFSet.{0} // σ ∈ domQ α} × CondQ
  have _ : Small.{0} {σ : ZFSet.{0} // σ ∈ domQ α} := ZFSet.small_coe (domQ α)
  have _ : Small.{0} idx := inferInstance
  let f : idx → Ordinal.{0} := fun ⟨σ, q⟩ =>
    let S : Set Ordinal.{0} :=
      {o | ∃ ν : ZFSet.{0}, IsHS ν ∧ ν.rank = o ∧
        ForceHS φ q (Fin.snoc (Fin.snoc ρ σ.1) ν)}
    if S.Nonempty then Order.succ (sInf S) else 0
  Order.succ (⨆ x : idx, f x)

private lemma exists_lt_hsReplRank {n : ℕ} (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0})
    {σ : ZFSet.{0}} (hσ : σ ∈ domQ α) (q : CondQ)
    (hex : ∃ ν : ZFSet.{0}, IsHS ν ∧ ForceHS φ q (Fin.snoc (Fin.snoc ρ σ) ν)) :
    ∃ ν : ZFSet.{0}, IsHS ν ∧ ν.rank < hsReplRank φ ρ α ∧
      ForceHS φ q (Fin.snoc (Fin.snoc ρ σ) ν) := by
  let S : Set Ordinal.{0} :=
    {o | ∃ ν : ZFSet.{0}, IsHS ν ∧ ν.rank = o ∧
      ForceHS φ q (Fin.snoc (Fin.snoc ρ σ) ν)}
  obtain ⟨ν₀, hν₀, hf₀⟩ := hex
  have hSne : S.Nonempty := ⟨ν₀.rank, ν₀, hν₀, rfl, hf₀⟩
  obtain ⟨ν, hν, hrν, hf⟩ := csInf_mem hSne
  refine ⟨ν, hν, ?_, hf⟩
  have _ : Small.{0} {s : ZFSet.{0} // s ∈ domQ α} := ZFSet.small_coe (domQ α)
  let f : {s : ZFSet.{0} // s ∈ domQ α} × CondQ → Ordinal.{0} := fun ⟨s, q'⟩ =>
    let S' : Set Ordinal.{0} :=
      {o | ∃ w : ZFSet.{0}, IsHS w ∧ w.rank = o ∧
        ForceHS φ q' (Fin.snoc (Fin.snoc ρ s.1) w)}
    if S'.Nonempty then Order.succ (sInf S') else 0
  have h1 : ν.rank < f (⟨σ, hσ⟩, q) := by
    simp only [f]
    rw [if_pos hSne, hrν]
    exact Order.lt_succ _
  have h2 : f (⟨σ, hσ⟩, q) ≤ ⨆ x, f x := le_ciSup (f := f) Ordinal.bddAbove_of_small (⟨σ, hσ⟩, q)
  exact (h1.trans_le h2).trans (Order.lt_succ _)

private noncomputable def hsRepl {n : ℕ} (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0}) : ZFSet.{0} :=
  zfImage (fun ν => ZFSet.pair ν (posetQ.enc oneQ))
    ((ZFSet.vonNeumann (hsReplRank φ ρ α)).sep IsHS)

private lemma pair_mem_hsRepl_iff {n : ℕ} {φ : Formula (n + 2)}
    {ρ : Fin n → ZFSet.{0}} {α ν : ZFSet.{0}} {q : CondQ} :
    ZFSet.pair ν (posetQ.enc q) ∈ hsRepl φ ρ α ↔
      q = oneQ ∧ ν.rank < hsReplRank φ ρ α ∧ IsHS ν := by
  unfold hsRepl
  simp only [mem_zfImage, ZFSet.mem_sep, ZFSet.mem_vonNeumann, ZFSet.pair_inj]
  exact ⟨fun ⟨_, ⟨hr, hν⟩, rfl, hq⟩ => ⟨(posetQ.enc_inj hq).symm, hr, hν⟩,
    fun ⟨rfl, hr, hν⟩ => ⟨ν, ⟨hr, hν⟩, rfl, rfl⟩⟩

private lemma isHS_hsRepl {n : ℕ} (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0}) : IsHS (hsRepl φ ρ α) := by
  refine (isHS_of_mem_pairs ∅ ?_ ?_).2
  · intro z hz
    unfold hsRepl at hz
    obtain ⟨ν, hν, rfl⟩ := mem_zfImage.mp hz
    exact ⟨ν, oneQ, rfl, (ZFSet.mem_sep.mp hν).2⟩
  · intro g _ ν _ hm
    obtain ⟨rfl, hr, hν⟩ := pair_mem_hsRepl_iff.mp hm
    rw [actCondQ_one]
    exact pair_mem_hsRepl_iff.mpr ⟨rfl, by rwa [rank_actQ_eq g hν], isHS_actQ g hν⟩

/-- Flattening `flat : ZFSet.{0} → ZFSet.{0}` from symmetric `ℚ₀`-names to `(ℚ₀ × ℙ_ℚ)`-names. -/
private noncomputable def flat : ZFSet.{0} → ZFSet.{0} :=
  (InvImage.wf ZFSet.rank wellFounded_lt).fix fun τ ih =>
    let S := (domQ3 τ).sep IsHS
    let Pset := ZFSet.range posetProd.enc
    ZFSet.sUnion (zfImage (fun z =>
      if h : ∃ σ : ZFSet.{0}, ∃ qp : CondQ × CondP,
          σ ∈ S ∧ ForceHS pairMemForm qp.1 ![σ, iotaQ qp.2, τ] ∧
          z = ZFSet.pair σ (posetProd.enc qp) then
        if hr : h.choose.rank < τ.rank then
          {ZFSet.pair (ih h.choose hr) (posetProd.enc h.choose_spec.choose)}
        else ∅
      else ∅) (ZFSet.prod S Pset))

private lemma mem_flat_iff (τ w : ZFSet.{0}) :
    w ∈ flat τ ↔
      ∃ σ ∈ domQ3 τ, IsHS σ ∧ ∃ qp : CondQ × CondP,
        ForceHS pairMemForm qp.1 ![σ, iotaQ qp.2, τ] ∧
        w = ZFSet.pair (flat σ) (posetProd.enc qp) := by
  conv_lhs => rw [flat, wfRec_eq]
  simp only [ZFSet.mem_sUnion, mem_zfImage]
  constructor
  · rintro ⟨u, ⟨z, _, rfl⟩, hwu⟩
    split_ifs at hwu with h hr
    · have hσS := h.choose_spec.choose_spec.1
      have hf := h.choose_spec.choose_spec.2.1
      obtain ⟨hσd, hσHS⟩ := ZFSet.mem_sep.mp hσS
      change w ∈ {ZFSet.pair (flat h.choose) (posetProd.enc h.choose_spec.choose)} at hwu
      exact ⟨h.choose, hσd, hσHS, h.choose_spec.choose, hf, ZFSet.mem_singleton.mp hwu⟩
    · simp at hwu
    · simp at hwu
  · rintro ⟨σ, hσd, hσHS, qp, hf, rfl⟩
    have hσS : σ ∈ (domQ3 τ).sep IsHS := ZFSet.mem_sep.mpr ⟨hσd, hσHS⟩
    have hex : ∃ σ' : ZFSet.{0}, ∃ qp' : CondQ × CondP,
        σ' ∈ (domQ3 τ).sep IsHS ∧ ForceHS pairMemForm qp'.1 ![σ', iotaQ qp'.2, τ] ∧
        ZFSet.pair σ (posetProd.enc qp) = ZFSet.pair σ' (posetProd.enc qp') :=
      ⟨σ, qp, hσS, hf, rfl⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp hex.choose_spec.choose_spec.2.2
    have hσeq : hex.choose = σ := h1.symm
    have hqpeq : hex.choose_spec.choose = qp := posetProd.enc_inj h2.symm
    have hr : hex.choose.rank < τ.rank := by rw [hσeq]; exact rank_lt_of_mem_domQ3 hσd
    refine ⟨{ZFSet.pair (flat σ) (posetProd.enc qp)},
      ⟨ZFSet.pair σ (posetProd.enc qp),
        ZFSet.pair_mem_prod.mpr ⟨hσS, ZFSet.mem_range_self qp⟩, ?_⟩,
      ZFSet.mem_singleton.mpr rfl⟩
    rw [dif_pos hex, dif_pos hr]
    change {ZFSet.pair (flat hex.choose) (posetProd.enc hex.choose_spec.choose)} = _
    generalize (hex.choose_spec.choose : CondQ × CondP) = qp₀ at hqpeq ⊢
    rw [hσeq, hqpeq]

private lemma pair_mem_flat_iff (τ t : ZFSet.{0}) (qp : CondQ × CondP) :
    ZFSet.pair t (posetProd.enc qp) ∈ flat τ ↔
      ∃ σ ∈ domQ3 τ, IsHS σ ∧
        ForceHS pairMemForm qp.1 ![σ, iotaQ qp.2, τ] ∧ t = flat σ := by
  rw [mem_flat_iff]
  constructor
  · rintro ⟨σ, hσd, hσHS, qp', hf, heq⟩
    obtain ⟨ht, hqp⟩ := ZFSet.pair_inj.mp heq
    obtain rfl := posetProd.enc_inj hqp
    exact ⟨σ, hσd, hσHS, hf, ht⟩
  · rintro ⟨σ, hσd, hσHS, hf, rfl⟩
    exact ⟨σ, hσd, hσHS, qp, hf, rfl⟩

private lemma isFName_flat (τ : ZFSet.{0}) : IsFName posetProd (flat τ) := by
  refine IsFName.intro _ (fun z hz => ?_) (fun t qp hm => ?_)
  · obtain ⟨σ, _, _, qp, _, rfl⟩ := (mem_flat_iff τ z).mp hz
    exact ⟨flat σ, qp, rfl⟩
  · obtain ⟨σ, hσd, _, _, rfl⟩ := (pair_mem_flat_iff τ t qp).mp hm
    exact isFName_flat σ
termination_by τ.rank
decreasing_by exact rank_lt_of_mem_domQ3 hσd

private lemma actProd_flat (g : Gpl) {τ : ZFSet.{0}} (hτ : IsHS τ) :
    actProd g (flat τ) = flat (actQ g τ) := by
  have vec_eq : ∀ σ p, (actQ g ∘ ![σ, iotaQ p, τ]) =
      ![actQ g σ, iotaQ (actCondP g.1 p), actQ g τ] := fun σ p =>
    funext fun i => by fin_cases i <;> simp [actQ_iotaQ]
  ext z
  rw [actProd, mem_actName_iff, mem_flat_iff]
  constructor
  · rintro ⟨t, qp, htm, rfl⟩
    obtain ⟨σ, hσd, hσHS, hf, rfl⟩ := (pair_mem_flat_iff τ t qp).mp htm
    have hf' : ForceHS pairMemForm (actCondQ g.1 qp.1)
        ![actQ g σ, iotaQ (actCondP g.1 qp.2), actQ g τ] := by
      rw [← vec_eq]; exact (ForceHS_act g pairMemForm qp.1 _).mpr hf
    refine ⟨actQ g σ, (mem_domQ3_actQ g τ _).mpr ⟨σ, hσd, rfl⟩, isHS_actQ g hσHS,
      (actCondQ g.1 qp.1, actCondP g.1 qp.2), hf', ?_⟩
    change ZFSet.pair (actProd g (flat σ)) _ = _
    rw [actProd_flat g hσHS]; rfl
  · rintro ⟨σ', hσ'd, _, qp', hf', rfl⟩
    obtain ⟨σ, hσd, rfl⟩ := (mem_domQ3_actQ g τ σ').mp hσ'd
    obtain ⟨qp, rfl⟩ := (gplAutProd g).toEquiv.surjective qp'
    change ForceHS pairMemForm (actCondQ g.1 qp.1)
      ![actQ g σ, iotaQ (actCondP g.1 qp.2), actQ g τ] at hf'
    rw [← vec_eq, ForceHS_act g] at hf'
    have hσHS : IsHS σ := isHS_of_mem_domQ3 hτ hσd
    refine ⟨flat σ, qp, (mem_flat_iff τ _).mpr ⟨σ, hσd, hσHS, qp, hf', rfl⟩, ?_⟩
    change _ = ZFSet.pair (actProd g (flat σ)) _
    rw [actProd_flat g hσHS]
termination_by τ.rank
decreasing_by
  · exact rank_lt_of_mem_domQ3 hσd
  · exact rank_lt_of_mem_domQ3 hσd

private def IsFlat (t : ZFSet.{0}) : Prop :=
  ∃ τ : ZFSet.{0}, IsHS τ ∧ t = flat τ

private def ForceVG {n : ℕ} : Formula n → CondQ × CondP → (Fin n → ZFSet.{0}) → Prop :=
  Force posetProd IsFlat

private lemma ForceVG_act (g : Gpl) {n : ℕ} (φ : Formula n) (qp : CondQ × CondP)
    (ρ : Fin n → ZFSet.{0}) :
    ForceVG φ ((gplAutProd g).toEquiv qp) (actProd g ∘ ρ) ↔ ForceVG φ qp ρ :=
  Force_act (gplAutProd g)
    (fun _ ⟨τ, _, he⟩ => he ▸ isFName_flat τ)
    (fun _ ⟨τ, hτ, he⟩ => ⟨actQ g τ, isHS_actQ g hτ, by rw [he]; exact actProd_flat g hτ⟩)
    (fun _ ⟨τ, hτ, he⟩ => ⟨actQ g⁻¹ τ, isHS_actQ g⁻¹ hτ, by rw [he]; exact actProd_flat g⁻¹ hτ⟩)
    φ qp ρ

/-- Trimming `trimQ τ` produces a symmetric `ℚ₀`-name whose `evalH` is always a `P`-name. -/
private noncomputable def trimQ : ZFSet.{0} → ZFSet.{0} :=
  (InvImage.wf ZFSet.rank wellFounded_lt).fix fun τ ih =>
    let S := (domQ3 τ).sep IsHS
    let Pset := ZFSet.range posetProd.enc
    ZFSet.sUnion (zfImage (fun z =>
      if h : ∃ σ : ZFSet.{0}, ∃ qp : CondQ × CondP,
          σ ∈ S ∧ ForceHS pairMemForm qp.1 ![σ, iotaQ qp.2, τ] ∧
          z = ZFSet.pair σ (posetProd.enc qp) then
        if hr : h.choose.rank < τ.rank then
          {ZFSet.pair (pairQ (ih h.choose hr) (iotaQ h.choose_spec.choose.2))
            (posetQ.enc h.choose_spec.choose.1)}
        else ∅
      else ∅) (ZFSet.prod S Pset))

private lemma mem_trimQ_iff (τ w : ZFSet.{0}) :
    w ∈ trimQ τ ↔
      ∃ σ ∈ domQ3 τ, IsHS σ ∧ ∃ qp : CondQ × CondP,
        ForceHS pairMemForm qp.1 ![σ, iotaQ qp.2, τ] ∧
        w = ZFSet.pair (pairQ (trimQ σ) (iotaQ qp.2)) (posetQ.enc qp.1) := by
  conv_lhs => rw [trimQ, wfRec_eq]
  simp only [ZFSet.mem_sUnion, mem_zfImage]
  constructor
  · rintro ⟨u, ⟨z, _, rfl⟩, hwu⟩
    split_ifs at hwu with h hr
    · have hσS := h.choose_spec.choose_spec.1
      have hf := h.choose_spec.choose_spec.2.1
      obtain ⟨hσd, hσHS⟩ := ZFSet.mem_sep.mp hσS
      change w ∈ {ZFSet.pair (pairQ (trimQ h.choose)
        (iotaQ h.choose_spec.choose.2)) (posetQ.enc h.choose_spec.choose.1)} at hwu
      exact ⟨h.choose, hσd, hσHS, h.choose_spec.choose, hf, ZFSet.mem_singleton.mp hwu⟩
    · simp at hwu
    · simp at hwu
  · rintro ⟨σ, hσd, hσHS, qp, hf, rfl⟩
    have hσS : σ ∈ (domQ3 τ).sep IsHS := ZFSet.mem_sep.mpr ⟨hσd, hσHS⟩
    have hex : ∃ σ' : ZFSet.{0}, ∃ qp' : CondQ × CondP,
        σ' ∈ (domQ3 τ).sep IsHS ∧ ForceHS pairMemForm qp'.1 ![σ', iotaQ qp'.2, τ] ∧
        ZFSet.pair σ (posetProd.enc qp) = ZFSet.pair σ' (posetProd.enc qp') :=
      ⟨σ, qp, hσS, hf, rfl⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp hex.choose_spec.choose_spec.2.2
    have hσeq : hex.choose = σ := h1.symm
    have hqpeq : hex.choose_spec.choose = qp := posetProd.enc_inj h2.symm
    have hr : hex.choose.rank < τ.rank := by rw [hσeq]; exact rank_lt_of_mem_domQ3 hσd
    refine ⟨{ZFSet.pair (pairQ (trimQ σ) (iotaQ qp.2)) (posetQ.enc qp.1)},
      ⟨ZFSet.pair σ (posetProd.enc qp),
        ZFSet.pair_mem_prod.mpr ⟨hσS, ZFSet.mem_range_self qp⟩, ?_⟩,
      ZFSet.mem_singleton.mpr rfl⟩
    rw [dif_pos hex, dif_pos hr]
    change {ZFSet.pair (pairQ (trimQ hex.choose) (iotaQ hex.choose_spec.choose.2))
      (posetQ.enc hex.choose_spec.choose.1)} = _
    generalize (hex.choose_spec.choose : CondQ × CondP) = qp₀ at hqpeq ⊢
    rw [hσeq, hqpeq]

private lemma actQ_trimQ (g : Gpl) {τ : ZFSet.{0}} (hτ : IsHS τ) :
    actQ g (trimQ τ) = trimQ (actQ g τ) := by
  have vec_eq : ∀ σ p, (actQ g ∘ ![σ, iotaQ p, τ]) =
      ![actQ g σ, iotaQ (actCondP g.1 p), actQ g τ] := fun σ p =>
    funext fun i => by fin_cases i <;> simp [actQ_iotaQ]
  ext z
  rw [mem_actQ_iff, mem_trimQ_iff]
  constructor
  · rintro ⟨w, q, hw, rfl⟩
    obtain ⟨σ, hσd, hσHS, qp, hf, heq⟩ := (mem_trimQ_iff τ _).mp hw
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp heq
    obtain rfl := posetQ.enc_inj hq
    have hf' : ForceHS pairMemForm (actCondQ g.1 qp.1)
        ![actQ g σ, iotaQ (actCondP g.1 qp.2), actQ g τ] := by
      rw [← vec_eq]; exact (ForceHS_act g pairMemForm qp.1 _).mpr hf
    refine ⟨actQ g σ, (mem_domQ3_actQ g τ _).mpr ⟨σ, hσd, rfl⟩, isHS_actQ g hσHS,
      (actCondQ g.1 qp.1, actCondP g.1 qp.2), hf', ?_⟩
    rw [actQ_pairQ, actQ_trimQ g hσHS, actQ_iotaQ]
  · rintro ⟨σ', hσ'd, _, ⟨q', p'⟩, hf', rfl⟩
    obtain ⟨σ, hσd, rfl⟩ := (mem_domQ3_actQ g τ σ').mp hσ'd
    have hσHS : IsHS σ := isHS_of_mem_domQ3 hτ hσd
    obtain ⟨q, rfl⟩ := (gplAutQ g).toEquiv.surjective q'
    obtain ⟨p, rfl⟩ : ∃ p, actCondP g.1 p = p' :=
      ⟨actCondP g.1⁻¹ p',
        by rw [← actCondP_mul g.1 g.1⁻¹ p', mul_inv_cancel]; exact actCondP_id p'⟩
    have hf0 : ForceHS pairMemForm q ![σ, iotaQ p, τ] :=
      (ForceHS_act g pairMemForm q ![σ, iotaQ p, τ]).mp (by rw [vec_eq]; exact hf')
    refine ⟨pairQ (trimQ σ) (iotaQ p), q,
      (mem_trimQ_iff τ _).mpr ⟨σ, hσd, hσHS, (q, p), hf0, rfl⟩, ?_⟩
    rw [actQ_pairQ, actQ_trimQ g hσHS, actQ_iotaQ]; rfl
termination_by τ.rank
decreasing_by all_goals exact rank_lt_of_mem_domQ3 hσd

private lemma isHS_trimQ {τ : ZFSet.{0}} (hτ : IsHS τ) :
    (∀ S, HasSupp S τ → HasSupp S (trimQ τ)) ∧ IsHS (trimQ τ) := by
  have hs : ∀ S, HasSupp S τ → HasSupp S (trimQ τ) := fun S hS g hg => by
    rw [actQ_trimQ g hτ, hS g hg]
  obtain ⟨S₀, hS₀⟩ := isHS_supp hτ
  refine ⟨hs, IsHS.intro _ (isFName_mk _ fun z hz => ?_) ⟨S₀, hs S₀ hS₀⟩ fun w q hm => ?_⟩
  · obtain ⟨σ, hσd, hσHS, qp, _, rfl⟩ := (mem_trimQ_iff τ z).mp hz
    have ih := isHS_trimQ hσHS
    obtain ⟨Sσ, hSσ⟩ := isHS_supp hσHS
    exact ⟨_, qp.1, rfl, isHS_isFName
      (isHS_pairQ ih.2 (isHS_iotaQ qp.2).2 (ih.1 Sσ hSσ) (isHS_iotaQ qp.2).1).2⟩
  · obtain ⟨σ, hσd, hσHS, qp, _, heq⟩ := (mem_trimQ_iff τ _).mp hm
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
    have ih := isHS_trimQ hσHS
    obtain ⟨Sσ, hSσ⟩ := isHS_supp hσHS
    exact (isHS_pairQ ih.2 (isHS_iotaQ qp.2).2 (ih.1 Sσ hSσ) (isHS_iotaQ qp.2).1).2
termination_by τ.rank
decreasing_by
  · exact rank_lt_of_mem_domQ3 hσd
  · exact rank_lt_of_mem_domQ3 hσd

/-- Canonical `P`-check name inside `V` (as a symmetric `ℚ₀`-name). -/
private noncomputable def checkPQ : ZFSet.{0} → ZFSet.{0} :=
  (InvImage.wf ZFSet.rank wellFounded_lt).fix fun τ ih =>
    ZFSet.sUnion (zfImage (fun z =>
      if h : ∃ σ : ZFSet.{0}, ∃ q : CondQ, z = ZFSet.pair σ (posetQ.enc q) then
        if hr : h.choose.rank < τ.rank then
          {ZFSet.pair (pairQ (ih h.choose hr) (iotaQ oneP)) (posetQ.enc h.choose_spec.choose)}
        else ∅
      else ∅) τ)

private lemma mem_checkPQ_iff (τ w : ZFSet.{0}) :
    w ∈ checkPQ τ ↔
      ∃ σ : ZFSet.{0}, ∃ q : CondQ,
        ZFSet.pair σ (posetQ.enc q) ∈ τ ∧
        w = ZFSet.pair (pairQ (checkPQ σ) (iotaQ oneP)) (posetQ.enc q) := by
  conv_lhs => rw [checkPQ, wfRec_eq]
  simp only [ZFSet.mem_sUnion, mem_zfImage]
  constructor
  · rintro ⟨u, ⟨z, hz, rfl⟩, hwu⟩
    split_ifs at hwu with h hr
    · exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec ▸ hz,
        ZFSet.mem_singleton.mp hwu⟩
    · simp at hwu
    · simp at hwu
  · rintro ⟨σ, q, hm, rfl⟩
    have hex : ∃ σ' : ZFSet.{0}, ∃ q' : CondQ,
        ZFSet.pair σ (posetQ.enc q) = ZFSet.pair σ' (posetQ.enc q') := ⟨σ, q, rfl⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp hex.choose_spec.choose_spec
    have hσ : hex.choose = σ := h1.symm
    have hq : hex.choose_spec.choose = q := posetQ.enc_inj h2.symm
    have hr : hex.choose.rank < τ.rank := by rw [hσ]; exact rank_lt_of_pair_mem_left hm
    refine ⟨{ZFSet.pair (pairQ (checkPQ σ) (iotaQ oneP)) (posetQ.enc q)},
      ⟨ZFSet.pair σ (posetQ.enc q), hm, ?_⟩, ZFSet.mem_singleton.mpr rfl⟩
    rw [dif_pos hex, dif_pos hr]
    change {ZFSet.pair (pairQ (checkPQ hex.choose) (iotaQ oneP))
      (posetQ.enc hex.choose_spec.choose)} = _
    generalize (hex.choose_spec.choose : CondQ) = q₀ at hq ⊢
    rw [hσ, hq]

private lemma actQ_checkPQ (g : Gpl) (τ : ZFSet.{0}) :
    actQ g (checkPQ τ) = checkPQ (actQ g τ) := by
  ext z
  rw [mem_actQ_iff, mem_checkPQ_iff]
  constructor
  · rintro ⟨w, q, hw, rfl⟩
    obtain ⟨σ, q', hm, heq⟩ := (mem_checkPQ_iff τ _).mp hw
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp heq
    obtain rfl := posetQ.enc_inj hq
    refine ⟨actQ g σ, actCondQ g.1 q,
      (pair_mem_actQ_iff g τ _ _).mpr ⟨σ, q, hm, rfl, rfl⟩, ?_⟩
    rw [actQ_pairQ, actQ_checkPQ g σ, actQ_iotaQ, actCondP_one]
  · rintro ⟨σ', q', hm', rfl⟩
    obtain ⟨σ, q, hm, rfl, rfl⟩ := (pair_mem_actQ_iff g τ σ' q').mp hm'
    refine ⟨pairQ (checkPQ σ) (iotaQ oneP), q,
      (mem_checkPQ_iff τ _).mpr ⟨σ, q, hm, rfl⟩, ?_⟩
    rw [actQ_pairQ, actQ_checkPQ g σ, actQ_iotaQ, actCondP_one]
termination_by τ.rank
decreasing_by
  · exact rank_lt_of_pair_mem_left hm
  · exact rank_lt_of_pair_mem_left hm

private lemma isHS_checkPQ {τ : ZFSet.{0}} (hτ : IsHS τ) :
    (∀ S, HasSupp S τ → HasSupp S (checkPQ τ)) ∧ IsHS (checkPQ τ) := by
  have hs : ∀ S, HasSupp S τ → HasSupp S (checkPQ τ) := fun S hS g hg => by
    rw [actQ_checkPQ g τ, hS g hg]
  have h1s : HasSupp ∅ (iotaQ oneP) := by simpa [oneP] using (isHS_iotaQ oneP).1
  obtain ⟨S₀, hS₀⟩ := isHS_supp hτ
  refine ⟨hs, IsHS.intro _ (isFName_mk _ fun z hz => ?_) ⟨S₀, hs S₀ hS₀⟩ fun w q hm => ?_⟩
  · obtain ⟨σ, q, hm, rfl⟩ := (mem_checkPQ_iff τ z).mp hz
    have hσ := isHS_child hτ hm
    have ih := isHS_checkPQ hσ
    obtain ⟨Sσ, hSσ⟩ := isHS_supp hσ
    exact ⟨_, q, rfl, isHS_isFName
      (isHS_pairQ ih.2 (isHS_iotaQ oneP).2 (ih.1 Sσ hSσ) h1s).2⟩
  · obtain ⟨σ, _, hm', heq⟩ := (mem_checkPQ_iff τ _).mp hm
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
    have hσ := isHS_child hτ hm'
    have ih := isHS_checkPQ hσ
    obtain ⟨Sσ, hSσ⟩ := isHS_supp hσ
    exact (isHS_pairQ ih.2 (isHS_iotaQ oneP).2 (ih.1 Sσ hSσ) h1s).2
termination_by τ.rank
decreasing_by
  · exact rank_lt_of_pair_mem_left hm
  · exact rank_lt_of_pair_mem_left hm'

/-- Symmetric `ℚ₀`-names for `P`-names of `B_G`, `C_G`, `G`, and `VG`'s `ZF` operations. -/
private noncomputable def bGQ : ZFSet.{0} :=
  ZFSet.range fun r : ℚ =>
    ZFSet.pair (pairQ (checkPQ (cohenQ r)) (iotaQ (leftP r))) (posetQ.enc oneQ)

private noncomputable def cGQ : ZFSet.{0} :=
  ZFSet.range fun r : ℚ =>
    ZFSet.pair (pairQ (checkPQ (cohenQ r)) (iotaQ (rightP r))) (posetQ.enc oneQ)

private noncomputable def genSetQ : ZFSet.{0} :=
  ZFSet.range fun p : CondP =>
    ZFSet.pair (pairQ (checkPQ (iotaQ p)) (iotaQ p)) (posetQ.enc oneQ)

private lemma isHS_bGQ : HasSupp ∅ bGQ ∧ IsHS bGQ := by
  refine isHS_of_mem_pairs ∅ ?_ ?_
  · intro z hz
    obtain ⟨r, rfl⟩ := ZFSet.mem_range.mp hz
    have hc := isHS_checkPQ (isHS_cohenQ r).2
    exact ⟨_, oneQ, rfl, (isHS_pairQ hc.2 (isHS_iotaQ (leftP r)).2
      (hc.1 {r} (isHS_cohenQ r).1) (isHS_iotaQ (leftP r)).1).2⟩
  · intro g _ σ q hm
    obtain ⟨r, he⟩ := ZFSet.mem_range.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    have hlp : actCondP g.1 (leftP r) = leftP (g.1 r) := Subtype.ext (by simp [actCondP, leftP])
    rw [actQ_pairQ, actQ_checkPQ, actQ_cohenQ, actQ_iotaQ, hlp, actCondQ_one]
    exact ZFSet.mem_range_self (g.1 r)

private lemma isHS_cGQ : HasSupp ∅ cGQ ∧ IsHS cGQ := by
  refine isHS_of_mem_pairs ∅ ?_ ?_
  · intro z hz
    obtain ⟨r, rfl⟩ := ZFSet.mem_range.mp hz
    have hc := isHS_checkPQ (isHS_cohenQ r).2
    exact ⟨_, oneQ, rfl, (isHS_pairQ hc.2 (isHS_iotaQ (rightP r)).2
      (hc.1 {r} (isHS_cohenQ r).1) (isHS_iotaQ (rightP r)).1).2⟩
  · intro g _ σ q hm
    obtain ⟨r, he⟩ := ZFSet.mem_range.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    have hrp : actCondP g.1 (rightP r) = rightP (g.1 r) := Subtype.ext (by simp [actCondP, rightP])
    rw [actQ_pairQ, actQ_checkPQ, actQ_cohenQ, actQ_iotaQ, hrp, actCondQ_one]
    exact ZFSet.mem_range_self (g.1 r)

private lemma isHS_genSetQ : HasSupp ∅ genSetQ ∧ IsHS genSetQ := by
  refine isHS_of_mem_pairs ∅ ?_ ?_
  · intro z hz
    obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp hz
    have hc := isHS_checkPQ (isHS_iotaQ p).2
    exact ⟨_, oneQ, rfl, (isHS_pairQ hc.2 (isHS_iotaQ p).2
      (hc.1 _ (isHS_iotaQ p).1) (isHS_iotaQ p).1).2⟩
  · intro g _ σ q hm
    obtain ⟨p, he⟩ := ZFSet.mem_range.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp he.symm
    obtain rfl := posetQ.enc_inj hq
    rw [actQ_pairQ, actQ_checkPQ, actQ_iotaQ, actCondQ_one]
    exact ZFSet.mem_range_self (actCondP g.1 p)

private noncomputable def upairPQ (a b : ZFSet.{0}) : ZFSet.{0} :=
  upairQ (pairQ a (iotaQ oneP)) (pairQ b (iotaQ oneP))

private lemma isHS_upairPQ {a b : ZFSet.{0}} (ha : IsHS a) (hb : IsHS b) :
    IsHS (upairPQ a b) := by
  obtain ⟨Sa, hSa⟩ := isHS_supp ha
  obtain ⟨Sb, hSb⟩ := isHS_supp hb
  have h1 := isHS_pairQ ha (isHS_iotaQ oneP).2 hSa (isHS_iotaQ oneP).1
  have h2 := isHS_pairQ hb (isHS_iotaQ oneP).2 hSb (isHS_iotaQ oneP).1
  exact (isHS_upairQ h1.2 h2.2 h1.1 h2.1).2

private noncomputable def mkVgPairs (S : ZFSet.{0})
    (pred : ZFSet.{0} → CondQ × CondP → Prop) : ZFSet.{0} :=
  let cP : CondP → ZFSet.{0} := fun p => codeNat (encNatOf CondP p)
  let pairs := zfImage (fun z =>
    if h : ∃ σ : ZFSet.{0}, ∃ p : CondP, z = ZFSet.pair σ (cP p) then
      pairQ (trimQ h.choose) (iotaQ h.choose_spec.choose)
    else ∅) (ZFSet.prod S (ZFSet.range cP))
  ZFSet.pairSep (fun wp eq =>
    ∃ σ ∈ S, ∃ qp : CondQ × CondP,
      wp = pairQ (trimQ σ) (iotaQ qp.2) ∧ eq = posetQ.enc qp.1 ∧ pred σ qp)
    pairs (ZFSet.range posetQ.enc)

private lemma mem_mkVgPairs_iff {S : ZFSet.{0}} {pred : ZFSet.{0} → CondQ × CondP → Prop}
    {z : ZFSet.{0}} :
    z ∈ mkVgPairs S pred ↔
      ∃ σ ∈ S, ∃ qp : CondQ × CondP,
        pred σ qp ∧ z = ZFSet.pair (pairQ (trimQ σ) (iotaQ qp.2)) (posetQ.enc qp.1) := by
  unfold mkVgPairs
  rw [ZFSet.mem_pairSep]
  constructor
  · rintro ⟨_, _, _, _, rfl, σ, hσ, qp, rfl, rfl, hp⟩
    exact ⟨σ, hσ, qp, hp, rfl⟩
  · rintro ⟨σ, hσ, qp, hp, rfl⟩
    refine ⟨_, mem_zfImage.mpr ⟨ZFSet.pair σ (codeNat (encNatOf CondP qp.2)),
      ZFSet.pair_mem_prod.mpr ⟨hσ, ZFSet.mem_range_self qp.2⟩, ?_⟩,
      _, ZFSet.mem_range_self qp.1, rfl, σ, hσ, qp, rfl, rfl, hp⟩
    have hex : ∃ σ' : ZFSet.{0}, ∃ p' : CondP,
        ZFSet.pair σ (codeNat (encNatOf CondP qp.2)) =
          ZFSet.pair σ' (codeNat (encNatOf CondP p')) := ⟨σ, qp.2, rfl⟩
    obtain ⟨hs, hpe⟩ := ZFSet.pair_inj.mp hex.choose_spec.choose_spec
    have hp2 : hex.choose_spec.choose = qp.2 :=
      (encNatOf_inj CondP (codeNat_injective hpe)).symm
    rw [dif_pos hex]
    generalize hex.choose_spec.choose = p₀ at hp2 ⊢
    rw [← hs, hp2]

private lemma isHS_mkVgPairs (sup : Finset ℚ) {S : ZFSet.{0}}
    {pred : ZFSet.{0} → CondQ × CondP → Prop}
    (hSHS : ∀ σ ∈ S, IsHS σ)
    (hSact : ∀ g : Gpl, (∀ s ∈ sup, (g.1 : ℚ ≃o ℚ) s = s) → ∀ σ ∈ S, actQ g σ ∈ S)
    (hPact : ∀ g : Gpl, (∀ s ∈ sup, (g.1 : ℚ ≃o ℚ) s = s) →
      ∀ σ ∈ S, ∀ qp : CondQ × CondP, pred σ qp →
        pred (actQ g σ) (actCondQ g.1 qp.1, actCondP g.1 qp.2)) :
    IsHS (mkVgPairs S pred) := by
  refine (isHS_of_mem_pairs sup ?_ ?_).2
  · intro z hz
    obtain ⟨σ, hσ, qp, _, rfl⟩ := mem_mkVgPairs_iff.mp hz
    have hσH := hSHS σ hσ
    have ht := isHS_trimQ hσH
    obtain ⟨Sσ, hSσ⟩ := isHS_supp hσH
    exact ⟨_, qp.1, rfl,
      (isHS_pairQ ht.2 (isHS_iotaQ qp.2).2 (ht.1 Sσ hSσ) (isHS_iotaQ qp.2).1).2⟩
  · intro g hg wp q hm
    obtain ⟨σ, hσ, qp, hp, heq⟩ := mem_mkVgPairs_iff.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp heq
    obtain rfl := posetQ.enc_inj hq
    rw [actQ_pairQ, actQ_trimQ g (hSHS σ hσ), actQ_iotaQ]
    exact mem_mkVgPairs_iff.mpr
      ⟨actQ g σ, hSact g hg σ hσ, (actCondQ g.1 qp.1, actCondP g.1 qp.2),
        hPact g hg σ hσ qp hp, rfl⟩

private noncomputable def vgSep {n : ℕ} (φ : Formula (n + 1))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0}) : ZFSet.{0} :=
  mkVgPairs ((domQ3 α).sep IsHS) fun σ qp =>
    fMem posetProd qp (flat σ) (flat α) ∧
    ForceVG φ qp (Fin.snoc (flat ∘ ρ) (flat σ))

private noncomputable def vgMemSub (α γ : ZFSet.{0}) : ZFSet.{0} :=
  mkVgPairs ((domQ3 α).sep IsHS) fun σ qp =>
    fMem posetProd qp (flat σ) (flat γ)

private noncomputable def vgDomTrim (α : ZFSet.{0}) : ZFSet.{0} :=
  zfImage (fun σ => ZFSet.pair (trimQ σ) (posetQ.enc oneQ)) ((domQ3 α).sep IsHS)

private noncomputable def vgReplRank {n : ℕ} (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0}) : Ordinal.{0} :=
  let Sα := (domQ3 α).sep IsHS
  let idx := {σ : ZFSet.{0} // σ ∈ Sα} × (CondQ × CondP)
  have _ : Small.{0} {σ : ZFSet.{0} // σ ∈ Sα} := ZFSet.small_coe Sα
  have _ : Small.{0} idx := inferInstance
  let f : idx → Ordinal.{0} := fun ⟨σ, qp⟩ =>
    let S : Set Ordinal.{0} :=
      {o | ∃ ν : ZFSet.{0}, IsHS ν ∧ ν.rank = o ∧
        ForceVG φ qp (Fin.snoc (Fin.snoc (flat ∘ ρ) (flat σ.1)) (flat ν))}
    if S.Nonempty then Order.succ (sInf S) else 0
  Order.succ (⨆ x : idx, f x)

private lemma exists_lt_vgReplRank {n : ℕ} (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0})
    {σ : ZFSet.{0}} (hσ : σ ∈ (domQ3 α).sep IsHS) (qp : CondQ × CondP)
    (hex : ∃ ν : ZFSet.{0}, IsHS ν ∧
      ForceVG φ qp (Fin.snoc (Fin.snoc (flat ∘ ρ) (flat σ)) (flat ν))) :
    ∃ ν : ZFSet.{0}, IsHS ν ∧ ν.rank < vgReplRank φ ρ α ∧
      ForceVG φ qp (Fin.snoc (Fin.snoc (flat ∘ ρ) (flat σ)) (flat ν)) := by
  let S : Set Ordinal.{0} :=
    {o | ∃ ν : ZFSet.{0}, IsHS ν ∧ ν.rank = o ∧
      ForceVG φ qp (Fin.snoc (Fin.snoc (flat ∘ ρ) (flat σ)) (flat ν))}
  obtain ⟨ν₀, hν₀, hf₀⟩ := hex
  have hSne : S.Nonempty := ⟨ν₀.rank, ν₀, hν₀, rfl, hf₀⟩
  obtain ⟨ν, hν, hrν, hf⟩ := csInf_mem hSne
  refine ⟨ν, hν, ?_, hf⟩
  let Sα := (domQ3 α).sep IsHS
  have _ : Small.{0} {s : ZFSet.{0} // s ∈ Sα} := ZFSet.small_coe Sα
  let f : {s : ZFSet.{0} // s ∈ Sα} × (CondQ × CondP) → Ordinal.{0} := fun ⟨s, qp'⟩ =>
    let S' : Set Ordinal.{0} :=
      {o | ∃ w : ZFSet.{0}, IsHS w ∧ w.rank = o ∧
        ForceVG φ qp' (Fin.snoc (Fin.snoc (flat ∘ ρ) (flat s.1)) (flat w))}
    if S'.Nonempty then Order.succ (sInf S') else 0
  have h1 : ν.rank < f (⟨σ, hσ⟩, qp) := by
    simp only [f]; rw [if_pos hSne, hrν]; exact Order.lt_succ _
  have h2 : f (⟨σ, hσ⟩, qp) ≤ ⨆ x, f x := le_ciSup (f := f) Ordinal.bddAbove_of_small (⟨σ, hσ⟩, qp)
  exact (h1.trans_le h2).trans (Order.lt_succ _)

private noncomputable def vgRepl {n : ℕ} (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0}) : ZFSet.{0} :=
  mkVgPairs ((ZFSet.vonNeumann (vgReplRank φ ρ α)).sep IsHS) fun _ qp => qp = (oneQ, oneP)

private lemma isHS_vgRepl {n : ℕ} (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}) (α : ZFSet.{0}) : IsHS (vgRepl φ ρ α) := by
  refine isHS_mkVgPairs ∅
    (fun _ h => (ZFSet.mem_sep.mp h).2)
    (fun g _ σ h => by
      obtain ⟨hr, hH⟩ := ZFSet.mem_sep.mp h
      rw [ZFSet.mem_vonNeumann] at hr
      exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_vonNeumann.mpr (by rwa [rank_actQ_eq g hH]),
        isHS_actQ g hH⟩)
    (fun g _ _ _ _ h => by subst h; simp [actCondQ_one, actCondP_one])

private lemma isHS_vgDomTrim {α : ZFSet.{0}} (hα : IsHS α) : IsHS (vgDomTrim α) := by
  obtain ⟨S, hS⟩ := isHS_supp hα
  refine (isHS_of_mem_pairs S ?_ ?_).2
  · intro z hz
    obtain ⟨σ, hσ, rfl⟩ := mem_zfImage.mp hz
    exact ⟨trimQ σ, oneQ, rfl, (isHS_trimQ (ZFSet.mem_sep.mp hσ).2).2⟩
  · intro g hg _ q hm
    obtain ⟨σ, hσ, heq⟩ := mem_zfImage.mp hm
    obtain ⟨rfl, hq⟩ := ZFSet.pair_inj.mp heq.symm
    obtain rfl := posetQ.enc_inj hq
    obtain ⟨hσd, hσH⟩ := ZFSet.mem_sep.mp hσ
    rw [actQ_trimQ g hσH, actCondQ_one]
    refine mem_zfImage.mpr ⟨actQ g σ, ZFSet.mem_sep.mpr ⟨?_, isHS_actQ g hσH⟩, rfl⟩
    rw [← hS g hg, mem_domQ3_actQ]; exact ⟨σ, hσd, rfl⟩

private noncomputable def vgUnion (α : ZFSet.{0}) : ZFSet.{0} :=
  let W := (domQ3 α).sep IsHS
  let S := (ZFSet.sUnion (zfImage domQ3 W)).sep IsHS
  mkVgPairs S fun σ qp =>
    ∃ w ∈ W, σ ∈ domQ3 w ∧ ∃ p₁ p₂ : CondP,
      leP qp.2 p₁ ∧ leP qp.2 p₂ ∧
      ForceHS pairMemForm qp.1 ![w, iotaQ p₁, α] ∧
      ForceHS pairMemForm qp.1 ![σ, iotaQ p₂, w]

private lemma isHS_vgUnion {α : ZFSet.{0}} (hα : IsHS α) : IsHS (vgUnion α) := by
  obtain ⟨Sα, hSα⟩ := isHS_supp hα
  let W := (domQ3 α).sep IsHS
  let S := (ZFSet.sUnion (zfImage domQ3 W)).sep IsHS
  have hWact : ∀ g : Gpl, (∀ s ∈ Sα, (g.1 : ℚ ≃o ℚ) s = s) → ∀ w ∈ W, actQ g w ∈ W := by
    intro g hg w hw
    obtain ⟨hwd, hwH⟩ := ZFSet.mem_sep.mp hw
    refine ZFSet.mem_sep.mpr ⟨?_, isHS_actQ g hwH⟩
    rw [← hSα g hg, mem_domQ3_actQ]; exact ⟨w, hwd, rfl⟩
  refine isHS_mkVgPairs Sα (fun _ h => (ZFSet.mem_sep.mp h).2)
    (fun g hg σ hσ => by
      obtain ⟨hσu, hσH⟩ := ZFSet.mem_sep.mp hσ
      obtain ⟨_, hw, hσd⟩ := ZFSet.mem_sUnion.mp hσu
      obtain ⟨w, hwW, rfl⟩ := mem_zfImage.mp hw
      refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_sUnion.mpr
        ⟨domQ3 (actQ g w), mem_zfImage.mpr ⟨actQ g w, hWact g hg w hwW, rfl⟩,
          (mem_domQ3_actQ g w _).mpr ⟨σ, hσd, rfl⟩⟩, isHS_actQ g hσH⟩)
    (fun g hg σ _ qp ⟨w, hwW, hσd, p₁, p₂, h1, h2, hf1, hf2⟩ => by
      have hgα : actQ g α = α := hSα g hg
      have v1 : (actQ g ∘ ![w, iotaQ p₁, α]) =
          ![actQ g w, iotaQ (actCondP g.1 p₁), α] :=
        funext fun i => by fin_cases i <;> simp [actQ_iotaQ, hgα]
      have v2 : (actQ g ∘ ![σ, iotaQ p₂, w]) =
          ![actQ g σ, iotaQ (actCondP g.1 p₂), actQ g w] :=
        funext fun i => by fin_cases i <;> simp [actQ_iotaQ]
      exact ⟨actQ g w, hWact g hg w hwW, (mem_domQ3_actQ g w _).mpr ⟨σ, hσd, rfl⟩,
        actCondP g.1 p₁, actCondP g.1 p₂,
        ⟨Finset.image_subset_image h1.1, Finset.image_subset_image h1.2⟩,
        ⟨Finset.image_subset_image h2.1, Finset.image_subset_image h2.2⟩,
        v1 ▸ (ForceHS_act g pairMemForm qp.1 _).mpr hf1,
        v2 ▸ (ForceHS_act g pairMemForm qp.1 _).mpr hf2⟩)

private lemma isHS_vgSep {n : ℕ} (φ : Formula (n + 1))
    {ρ : Fin n → ZFSet.{0}} {α : ZFSet.{0}}
    (hρ : ∀ i, IsHS (ρ i)) (hα : IsHS α) : IsHS (vgSep φ ρ α) := by
  choose Sρ hSρ using fun i => isHS_supp (hρ i)
  obtain ⟨Sα, hSα⟩ := isHS_supp hα
  let sup : Finset ℚ := Sα ∪ Finset.univ.biUnion Sρ
  refine isHS_mkVgPairs sup (fun _ h => (ZFSet.mem_sep.mp h).2)
    (fun g hg σ hσ => by
      obtain ⟨hd, hH⟩ := ZFSet.mem_sep.mp hσ
      refine ZFSet.mem_sep.mpr ⟨?_, isHS_actQ g hH⟩
      rw [← hSα g (fun s hs => hg s (Finset.mem_union_left _ hs)), mem_domQ3_actQ]
      exact ⟨σ, hd, rfl⟩)
    (fun g hg σ hσ qp ⟨hfm, hf⟩ => by
      have hσH := (ZFSet.mem_sep.mp hσ).2
      have hgα : actQ g α = α := hSα g fun s hs => hg s (Finset.mem_union_left _ hs)
      have hgρ : ∀ i, actQ g (ρ i) = ρ i := fun i =>
        hSρ i g fun s hs => hg s (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs⟩))
      have hfm' := (fMem_act posetProd (gplAutProd g) qp (flat σ) (flat α)).mpr hfm
      change fMem posetProd (actCondQ g.1 qp.1, actCondP g.1 qp.2)
        (actProd g (flat σ)) (actProd g (flat α)) at hfm'
      rw [actProd_flat g hσH, actProd_flat g hα, hgα] at hfm'
      have hsnoc : actProd g ∘ Fin.snoc (flat ∘ ρ) (flat σ) =
          Fin.snoc (flat ∘ ρ) (flat (actQ g σ)) :=
        funext fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [actProd_flat g hσH]
          · simp [Function.comp_def, actProd_flat g (hρ j), hgρ j]
      have hf' := (ForceVG_act g φ qp _).mpr hf
      rw [hsnoc] at hf'
      exact ⟨hfm', hf'⟩)

private lemma isHS_vgMemSub {α γ : ZFSet.{0}} (hα : IsHS α) (hγ : IsHS γ) :
    IsHS (vgMemSub α γ) := by
  obtain ⟨Sα, hSα⟩ := isHS_supp hα
  obtain ⟨Sγ, hSγ⟩ := isHS_supp hγ
  refine isHS_mkVgPairs (Sα ∪ Sγ) (fun _ h => (ZFSet.mem_sep.mp h).2)
    (fun g hg σ hσ => by
      obtain ⟨hd, hH⟩ := ZFSet.mem_sep.mp hσ
      refine ZFSet.mem_sep.mpr ⟨?_, isHS_actQ g hH⟩
      rw [← hSα g (fun s hs => hg s (Finset.mem_union_left _ hs)), mem_domQ3_actQ]
      exact ⟨σ, hd, rfl⟩)
    (fun g hg σ hσ qp hfm => by
      have hσH := (ZFSet.mem_sep.mp hσ).2
      have hfm' := (fMem_act posetProd (gplAutProd g) qp (flat σ) (flat γ)).mpr hfm
      change fMem posetProd (actCondQ g.1 qp.1, actCondP g.1 qp.2)
        (actProd g (flat σ)) (actProd g (flat γ)) at hfm'
      rwa [actProd_flat g hσH, actProd_flat g hγ,
        hSγ g (fun s hs => hg s (Finset.mem_union_right _ hs))] at hfm')

/-! ### Section 5. Countable closed family `CH` of `IsHS` names and generic filters below `p₀` -/

private lemma exists_generic_filter_below (P : FPoset) (p₀ : P.Cond) (fam : Set (Set P.Cond))
    (hcnt : fam.Countable) (hdense : ∀ D ∈ fam, FDense P D) :
    ∃ F : Set P.Cond, IsFFilter P F ∧ p₀ ∈ F ∧ ∀ D ∈ fam, ∃ p ∈ F, p ∈ D := by
  by_cases hne : fam.Nonempty
  · obtain ⟨enum, henum⟩ := hcnt.exists_eq_range hne
    have hD : ∀ n : ℕ, FDense P (enum n) := fun n =>
      hdense (enum n) (henum ▸ Set.mem_range_self n)
    let seq : ℕ → P.Cond := fun n =>
      Nat.rec p₀ (fun k prev => (hD k prev).choose) n
    have hstep : ∀ k : ℕ, P.le (seq (k + 1)) (seq k) := fun k => (hD k (seq k)).choose_spec.2
    have hmem : ∀ k : ℕ, seq (k + 1) ∈ enum k := fun k => (hD k (seq k)).choose_spec.1
    have hanti : ∀ {i j : ℕ}, i ≤ j → P.le (seq j) (seq i) := by
      intro i j hij
      induction hij with
      | refl => exact P.le_refl _
      | @step m _ ih => exact P.le_trans (hstep m) ih
    refine ⟨{p | ∃ k : ℕ, P.le (seq k) p},
      ⟨⟨0, P.le_one p₀⟩, ?_, ?_⟩, ⟨0, P.le_refl p₀⟩, ?_⟩
    · rintro p q ⟨k, hk⟩ hpq; exact ⟨k, P.le_trans hk hpq⟩
    · rintro p q ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
      exact ⟨seq (max k₁ k₂), ⟨max k₁ k₂, P.le_refl _⟩,
        P.le_trans (hanti (le_max_left _ _)) h₁, P.le_trans (hanti (le_max_right _ _)) h₂⟩
    · intro D hDm
      rw [henum] at hDm; obtain ⟨k, rfl⟩ := hDm
      exact ⟨seq (k + 1), ⟨k + 1, P.le_refl _⟩, hmem k⟩
  · have hemp : fam = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact ⟨{p | P.le p₀ p}, ⟨P.le_one p₀, fun h1 h2 => P.le_trans h1 h2,
      fun h1 h2 => ⟨p₀, P.le_refl p₀, h1, h2⟩⟩, P.le_refl p₀, by simp [hemp]⟩

private noncomputable def chooseHS (pred : ZFSet.{0} → Prop) : ZFSet.{0} :=
  if h : ∃ σ : ZFSet.{0}, IsHS σ ∧ pred σ then h.choose else ∅

private lemma chooseHS_isHS (pred : ZFSet.{0} → Prop) : IsHS (chooseHS pred) := by
  unfold chooseHS; split_ifs with h
  · exact h.choose_spec.1
  · exact isHS_empty.2

private lemma chooseHS_spec {pred : ZFSet.{0} → Prop}
    (h : ∃ σ : ZFSet.{0}, IsHS σ ∧ pred σ) : pred (chooseHS pred) := by
  unfold chooseHS; rw [dif_pos h]; exact h.choose_spec.2

private noncomputable def pairQFst (w : ZFSet.{0}) : ZFSet.{0} :=
  chooseHS fun a => ∃ b : ZFSet.{0}, w = pairQ a b

private lemma pairQ_fst_eq {a b a' b' : ZFSet.{0}} (h : pairQ a b = pairQ a' b') : a = a' := by
  have h1 : ZFSet.pair (upairQ a a) (posetQ.enc oneQ) ∈ pairQ a' b' :=
    h ▸ (by simp [pairQ, upairQ])
  have h2 : upairQ a a = upairQ a' a' ∨ upairQ a a = upairQ a' b' := by
    rcases ZFSet.mem_pair.mp h1 with e | e
    · exact Or.inl (ZFSet.pair_inj.mp e).1
    · exact Or.inr (ZFSet.pair_inj.mp e).1
  rcases h2 with he | he
  · have : ZFSet.pair a (posetQ.enc oneQ) ∈ upairQ a' a' := he ▸ (by simp [upairQ])
    rcases ZFSet.mem_pair.mp this with e | e <;> exact (ZFSet.pair_inj.mp e).1
  · have : ZFSet.pair a' (posetQ.enc oneQ) ∈ upairQ a a := he.symm ▸ (by simp [upairQ])
    rcases ZFSet.mem_pair.mp this with e | e <;> exact (ZFSet.pair_inj.mp e).1.symm

private lemma pairQFst_apply {a b : ZFSet.{0}} (ha : IsHS a) : pairQFst (pairQ a b) = a := by
  have hsp : ∃ b' : ZFSet.{0}, pairQ a b = pairQ (pairQFst (pairQ a b)) b' :=
    chooseHS_spec (pred := fun x => ∃ b' : ZFSet.{0}, pairQ a b = pairQ x b') ⟨a, ha, b, rfl⟩
  obtain ⟨b', hb'⟩ := hsp
  exact (pairQ_fst_eq hb').symm

private noncomputable def chBase : Set ZFSet.{0} :=
  {∅, omegaQ, setAQ, orderAQ, posetAQ, leAQ, bGQ, cGQ, genSetQ} ∪
  Set.range checkNatQ ∪ Set.range cohenQ ∪ Set.range finAQ ∪
  Set.range finBijQ ∪ Set.range iotaQ ∪ Set.range matchQ

private lemma chBase_countable : chBase.Countable := by
  have c0 : ({∅, omegaQ, setAQ, orderAQ, posetAQ, leAQ, bGQ, cGQ, genSetQ} :
      Set ZFSet.{0}).Countable := by
    repeat apply Set.Countable.insert
    exact Set.countable_singleton _
  exact ((((((c0.union (Set.countable_range _)).union (Set.countable_range _)).union
    (Set.countable_range _)).union (Set.countable_range _)).union
    (Set.countable_range _)).union (Set.countable_range _))

private lemma chBase_isHS : ∀ τ ∈ chBase, IsHS τ := by
  intro τ hτ
  rcases hτ with (((((h0 | ⟨n, rfl⟩) | ⟨r, rfl⟩) | ⟨B, rfl⟩) | ⟨B, rfl⟩) | ⟨p, rfl⟩) | ⟨E, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHS_empty.2
    · exact isHS_omegaQ.2
    · exact isHS_setAQ.2
    · exact isHS_orderAQ.2
    · exact isHS_posetAQ.2
    · exact isHS_leAQ.2
    · exact isHS_bGQ.2
    · exact isHS_cGQ.2
    · exact isHS_genSetQ.2
  · exact (isHS_checkNatQ n).2
  · exact (isHS_cohenQ r).2
  · exact (isHS_finAQ B).2
  · exact (isHS_finBijQ B).2
  · exact (isHS_iotaQ p).2
  · exact (isHS_matchQ E).2

private noncomputable def chBranch (S : Set ZFSet.{0}) : ℕ → Set ZFSet.{0}
  | 0 => S
  | 1 => unionQ '' S
  | 2 => hsPow '' S
  | 3 => trimQ '' S
  | 4 => checkPQ '' S
  | 5 => vgUnion '' S
  | 6 => vgDomTrim '' S
  | 7 => Set.range fun x : S × S => upairQ x.1.1 x.2.1
  | 8 => Set.range fun x : S × S => pairQ x.1.1 x.2.1
  | 9 => Set.range fun x : S × S => upairPQ x.1.1 x.2.1
  | 10 => Set.range fun x : S × S => vgMemSub x.1.1 x.2.1
  | 11 => ⋃ n : ℕ, Set.range fun x : Formula (n + 1) × (Fin n → S) × S =>
      hsSep x.1 (Subtype.val ∘ x.2.1) x.2.2.1
  | 12 => ⋃ n : ℕ, Set.range fun x : Formula (n + 2) × (Fin n → S) × S =>
      hsRepl x.1 (Subtype.val ∘ x.2.1) x.2.2.1
  | 13 => ⋃ n : ℕ, Set.range fun x : Formula (n + 1) × (Fin n → S) × S =>
      vgSep x.1 (Subtype.val ∘ x.2.1) x.2.2.1
  | 14 => ⋃ n : ℕ, Set.range fun x : Formula (n + 2) × (Fin n → S) × S =>
      vgRepl x.1 (Subtype.val ∘ x.2.1) x.2.2.1
  | 15 => Set.range fun x : S × S × CondQ => chooseHS fun b' =>
      ∃ qb : CondQ, ZFSet.pair b' (posetQ.enc qb) ∈ x.2.1.1 ∧
        leQ x.2.2 qb ∧ fEq posetQ x.2.2 x.1.1 b'
  | 16 => Set.range fun x : S × S × CondQ => chooseHS fun a' =>
      ∃ qa : CondQ, ZFSet.pair a' (posetQ.enc qa) ∈ x.1.1 ∧ leQ x.2.2 qa ∧
        ∀ t : CondQ, leQ t x.2.2 → ∀ b' : ZFSet.{0}, ∀ qb : CondQ,
          ZFSet.pair b' (posetQ.enc qb) ∈ x.2.1.1 → leQ t qb → ¬ fEq posetQ t a' b'
  | 17 => ⋃ n : ℕ, Set.range fun x : Formula (n + 1) × (Fin n → S) × CondQ =>
      chooseHS fun σ => ∀ s : CondQ, leQ s x.2.2 →
        ¬ ForceHS x.1 s (Fin.snoc (Subtype.val ∘ x.2.1) σ)
  | 18 => Set.range fun x : S × S × (CondQ × CondP) => chooseHS fun b' =>
      ∃ qb : CondQ × CondP, ZFSet.pair (flat b') (posetProd.enc qb) ∈ flat x.2.1.1 ∧
        posetProd.le x.2.2 qb ∧ fEq posetProd x.2.2 (flat x.1.1) (flat b')
  | 19 => Set.range fun x : S × S × (CondQ × CondP) => chooseHS fun a' =>
      ∃ qa : CondQ × CondP, ZFSet.pair (flat a') (posetProd.enc qa) ∈ flat x.1.1 ∧
        posetProd.le x.2.2 qa ∧
        ∀ t : CondQ × CondP, posetProd.le t x.2.2 → ∀ b'' : ZFSet.{0},
          ∀ qb : CondQ × CondP, ZFSet.pair b'' (posetProd.enc qb) ∈ flat x.2.1.1 →
            posetProd.le t qb → ¬ fEq posetProd t (flat a') b''
  | 20 => ⋃ n : ℕ, Set.range fun x : Formula (n + 1) × (Fin n → S) × (CondQ × CondP) =>
      chooseHS fun σ => ∀ s : CondQ × CondP, posetProd.le s x.2.2 →
        ¬ ForceVG x.1 s (Fin.snoc (flat ∘ Subtype.val ∘ x.2.1) (flat σ))
  | 21 => Set.range fun x : S × S × CondQ × CondQ => chooseHS fun w =>
      ZFSet.pair w (posetQ.enc x.2.2.1) ∈ x.1.1 ∧
      ZFSet.pair x.2.1.1 (posetQ.enc x.2.2.2) ∈ w
  | 22 => Set.range fun x : S × S × (CondQ × CondP) => chooseHS fun σ =>
      σ ∈ domQ3 x.1.1 ∧ flat σ = flat x.2.1.1 ∧
      ForceHS pairMemForm x.2.2.1 ![σ, iotaQ x.2.2.2, x.1.1]
  | 23 => Set.range fun x : S × S × (CondQ × CondP) => chooseHS fun σ =>
      σ ∈ domQ3 x.1.1 ∧ trimQ σ = x.2.1.1 ∧
      ForceHS pairMemForm x.2.2.1 ![σ, iotaQ x.2.2.2, x.1.1]
  | 24 => Set.range fun x : S × S × CondQ => chooseHS fun σ =>
      ZFSet.pair σ (posetQ.enc x.2.2) ∈ x.1.1 ∧ checkPQ σ = x.2.1.1
  | 25 => Set.range fun x : S × S => chooseHS fun σ =>
      σ ∈ domQ3 x.1.1 ∧ trimQ σ = x.2.1
  | 26 => Set.range fun x : S × S × CondQ × CondP × CondP => chooseHS fun w =>
      w ∈ domQ3 x.1.1 ∧ x.2.1.1 ∈ domQ3 w ∧
      ForceHS pairMemForm x.2.2.1 ![w, iotaQ x.2.2.2.1, x.1.1] ∧
      ForceHS pairMemForm x.2.2.1 ![x.2.1.1, iotaQ x.2.2.2.2, w]
  | 27 => Set.range fun x : S × S × CondQ × CondP => chooseHS fun σ =>
      trimQ σ = x.2.1.1 ∧
      ∃ w ∈ (domQ3 x.1.1).sep IsHS, σ ∈ domQ3 w ∧ ∃ p₁ p₂ : CondP,
        leP x.2.2.2 p₁ ∧ leP x.2.2.2 p₂ ∧
        ForceHS pairMemForm x.2.2.1 ![w, iotaQ p₁, x.1.1] ∧
        ForceHS pairMemForm x.2.2.1 ![σ, iotaQ p₂, w]
  | 28 => ⋃ n : ℕ, Set.range fun x :
        Formula (n + 1) × (Fin n → S) × S × S × (CondQ × CondP) =>
      chooseHS fun σ => σ ∈ domQ3 x.2.2.1.1 ∧ trimQ σ = x.2.2.2.1.1 ∧
        fMem posetProd x.2.2.2.2 (flat σ) (flat x.2.2.1.1) ∧
        ForceVG x.1 x.2.2.2.2 (Fin.snoc (flat ∘ Subtype.val ∘ x.2.1) (flat σ))
  | 29 => Set.range fun x : S × S × S × (CondQ × CondP) => chooseHS fun σ =>
      σ ∈ domQ3 x.1.1 ∧ trimQ σ = x.2.2.1.1 ∧
      fMem posetProd x.2.2.2 (flat σ) (flat x.2.1.1)
  | 30 => ⋃ n : ℕ, Set.range fun x : Formula (n + 2) × (Fin n → S) × S × S × CondQ =>
      chooseHS fun ν => ν.rank < hsReplRank x.1 (Subtype.val ∘ x.2.1) x.2.2.1.1 ∧
        ForceHS x.1 x.2.2.2.2 (Fin.snoc (Fin.snoc (Subtype.val ∘ x.2.1) x.2.2.2.1.1) ν)
  | 31 => ⋃ n : ℕ, Set.range fun x :
        Formula (n + 2) × (Fin n → S) × S × S × (CondQ × CondP) =>
      chooseHS fun ν => ν.rank < vgReplRank x.1 (Subtype.val ∘ x.2.1) x.2.2.1.1 ∧
        ForceVG x.1 x.2.2.2.2
          (Fin.snoc (Fin.snoc (flat ∘ Subtype.val ∘ x.2.1) (flat x.2.2.2.1.1)) (flat ν))
  | _ => ∅

private noncomputable def chStep (S : Set ZFSet.{0}) : Set ZFSet.{0} :=
  pairQFst '' S ∪ ⋃ i : Fin 32, chBranch S i.1

private lemma chStep_countable {S : Set ZFSet.{0}} (hS : S.Countable) :
    (chStep S).Countable := by
  have _ : Countable S := hS.to_subtype
  refine (hS.image pairQFst).union (Set.countable_iUnion fun i => ?_)
  fin_cases i <;> simp only [chBranch]
  all_goals
    first
    | exact hS
    | exact hS.image _
    | exact Set.countable_range _
    | exact Set.countable_iUnion fun _ => Set.countable_range _

private lemma chStep_isHS {S : Set ZFSet.{0}} (hS : ∀ τ ∈ S, IsHS τ) :
    ∀ τ ∈ chStep S, IsHS τ := by
  intro τ h
  rcases h with ⟨_, _, rfl⟩ | h
  · exact chooseHS_isHS _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  fin_cases i <;> simp only [chBranch] at hi
  · exact hS τ hi
  · obtain ⟨a, ha, rfl⟩ := hi; exact isHS_unionQ (hS a ha)
  · obtain ⟨a, ha, rfl⟩ := hi; exact isHS_hsPow (hS a ha)
  · obtain ⟨a, ha, rfl⟩ := hi; exact (isHS_trimQ (hS a ha)).2
  · obtain ⟨a, ha, rfl⟩ := hi; exact (isHS_checkPQ (hS a ha)).2
  · obtain ⟨a, ha, rfl⟩ := hi; exact isHS_vgUnion (hS a ha)
  · obtain ⟨a, ha, rfl⟩ := hi; exact isHS_vgDomTrim (hS a ha)
  · obtain ⟨⟨a, b⟩, rfl⟩ := hi
    obtain ⟨Sa, hSa⟩ := isHS_supp (hS a.1 a.2)
    obtain ⟨Sb, hSb⟩ := isHS_supp (hS b.1 b.2)
    exact (isHS_upairQ (hS a.1 a.2) (hS b.1 b.2) hSa hSb).2
  · obtain ⟨⟨a, b⟩, rfl⟩ := hi
    obtain ⟨Sa, hSa⟩ := isHS_supp (hS a.1 a.2)
    obtain ⟨Sb, hSb⟩ := isHS_supp (hS b.1 b.2)
    exact (isHS_pairQ (hS a.1 a.2) (hS b.1 b.2) hSa hSb).2
  · obtain ⟨⟨a, b⟩, rfl⟩ := hi; exact isHS_upairPQ (hS a.1 a.2) (hS b.1 b.2)
  · obtain ⟨⟨a, b⟩, rfl⟩ := hi; exact isHS_vgMemSub (hS a.1 a.2) (hS b.1 b.2)
  · obtain ⟨n, ⟨⟨φ, ρ, a⟩, rfl⟩⟩ := Set.mem_iUnion.mp hi
    exact isHS_hsSep φ (fun j => hS (ρ j).1 (ρ j).2) (hS a.1 a.2)
  · obtain ⟨n, ⟨⟨φ, ρ, a⟩, rfl⟩⟩ := Set.mem_iUnion.mp hi
    exact isHS_hsRepl φ _ _
  · obtain ⟨n, ⟨⟨φ, ρ, a⟩, rfl⟩⟩ := Set.mem_iUnion.mp hi
    exact isHS_vgSep φ (fun j => hS (ρ j).1 (ρ j).2) (hS a.1 a.2)
  · obtain ⟨n, ⟨⟨φ, ρ, a⟩, rfl⟩⟩ := Set.mem_iUnion.mp hi
    exact isHS_vgRepl φ _ _
  all_goals
    first
    | (obtain ⟨_, rfl⟩ := hi; exact chooseHS_isHS _)
    | (obtain ⟨_, ⟨_, rfl⟩⟩ := Set.mem_iUnion.mp hi; exact chooseHS_isHS _)

private noncomputable def chIter : ℕ → Set ZFSet.{0}
  | 0 => chBase
  | k + 1 => chStep (chIter k)

private lemma chIter_mono {i j : ℕ} (hij : i ≤ j) : chIter i ⊆ chIter j := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact ih.trans fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨0, hx⟩)

private noncomputable def CH : Set ZFSet.{0} := ⋃ k : ℕ, chIter k

private lemma ch_base_sub : chBase ⊆ CH := fun _ hx => Set.mem_iUnion.mpr ⟨0, hx⟩

private lemma ch_countable : CH.Countable :=
  Set.countable_iUnion fun k => by
    induction k with
    | zero => exact chBase_countable
    | succ _ ih => exact chStep_countable ih

private lemma chIter_isHS (k : ℕ) : ∀ τ ∈ chIter k, IsHS τ := by
  induction k with
  | zero => exact chBase_isHS
  | succ _ ih => exact chStep_isHS ih

private lemma ch_isHS : ∀ τ ∈ CH, IsHS τ := fun τ hτ => by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hτ
  exact chIter_isHS k τ hk

private lemma ch_mem_branch {k : ℕ} (i : Fin 32) {τ : ZFSet.{0}}
    (h : τ ∈ chBranch (chIter k) i.1) : τ ∈ CH :=
  Set.mem_iUnion.mpr ⟨k + 1, Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)⟩

private lemma ch_fin_stage {n : ℕ} {ρ : Fin n → ZFSet.{0}} (hρ : ∀ i, ρ i ∈ CH) :
    ∃ k : ℕ, ∀ i, ρ i ∈ chIter k := by
  choose ks hks using fun i => Set.mem_iUnion.mp (hρ i)
  exact ⟨Finset.univ.sup ks, fun i =>
    chIter_mono (Finset.le_sup (f := ks) (Finset.mem_univ i)) (hks i)⟩

private lemma ch_pair2 {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) :
    ∃ k : ℕ, a ∈ chIter k ∧ b ∈ chIter k := by
  obtain ⟨k₁, h₁⟩ := Set.mem_iUnion.mp ha
  obtain ⟨k₂, h₂⟩ := Set.mem_iUnion.mp hb
  exact ⟨max k₁ k₂, chIter_mono (le_max_left _ _) h₁, chIter_mono (le_max_right _ _) h₂⟩

private lemma ch_pair3 {a b c : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) (hc : c ∈ CH) :
    ∃ k : ℕ, a ∈ chIter k ∧ b ∈ chIter k ∧ c ∈ chIter k := by
  obtain ⟨k₁, h₁, h₂⟩ := ch_pair2 ha hb
  obtain ⟨k₂, h₃⟩ := Set.mem_iUnion.mp hc
  exact ⟨max k₁ k₂, chIter_mono (le_max_left _ _) h₁,
    chIter_mono (le_max_left _ _) h₂, chIter_mono (le_max_right _ _) h₃⟩

private lemma ch_fin_and1 {n : ℕ} {ρ : Fin n → ZFSet.{0}} {a : ZFSet.{0}}
    (hρ : ∀ i, ρ i ∈ CH) (ha : a ∈ CH) :
    ∃ k : ℕ, (∀ i, ρ i ∈ chIter k) ∧ a ∈ chIter k := by
  obtain ⟨k₁, h₁⟩ := ch_fin_stage hρ
  obtain ⟨k₂, h₂⟩ := Set.mem_iUnion.mp ha
  exact ⟨max k₁ k₂, fun i => chIter_mono (le_max_left _ _) (h₁ i),
    chIter_mono (le_max_right _ _) h₂⟩

private lemma ch_fin_and2 {n : ℕ} {ρ : Fin n → ZFSet.{0}} {a b : ZFSet.{0}}
    (hρ : ∀ i, ρ i ∈ CH) (ha : a ∈ CH) (hb : b ∈ CH) :
    ∃ k : ℕ, (∀ i, ρ i ∈ chIter k) ∧ a ∈ chIter k ∧ b ∈ chIter k := by
  obtain ⟨k₁, h₁, h₂⟩ := ch_fin_and1 hρ ha
  obtain ⟨k₂, h₃⟩ := Set.mem_iUnion.mp hb
  exact ⟨max k₁ k₂, fun i => chIter_mono (le_max_left _ _) (h₁ i),
    chIter_mono (le_max_left _ _) h₂, chIter_mono (le_max_right _ _) h₃⟩

private lemma ch_choose_mem {k : ℕ} (i : Fin 32) {pred : ZFSet.{0} → Prop}
    (hbr : chooseHS pred ∈ chBranch (chIter k) i.1)
    (hex : ∃ σ : ZFSet.{0}, IsHS σ ∧ pred σ) : ∃ σ ∈ CH, pred σ :=
  ⟨chooseHS pred, ch_mem_branch i hbr, chooseHS_spec hex⟩

private lemma ch_unionQ {a : ZFSet.{0}} (ha : a ∈ CH) : unionQ a ∈ CH := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha; exact ch_mem_branch 1 ⟨a, hk, rfl⟩

private lemma ch_hsPow {a : ZFSet.{0}} (ha : a ∈ CH) : hsPow a ∈ CH := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha; exact ch_mem_branch 2 ⟨a, hk, rfl⟩

private lemma ch_trimQ {a : ZFSet.{0}} (ha : a ∈ CH) : trimQ a ∈ CH := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha; exact ch_mem_branch 3 ⟨a, hk, rfl⟩

private lemma ch_checkPQ {a : ZFSet.{0}} (ha : a ∈ CH) : checkPQ a ∈ CH := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha; exact ch_mem_branch 4 ⟨a, hk, rfl⟩

private lemma ch_vgUnion {a : ZFSet.{0}} (ha : a ∈ CH) : vgUnion a ∈ CH := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha; exact ch_mem_branch 5 ⟨a, hk, rfl⟩

private lemma ch_vgDomTrim {a : ZFSet.{0}} (ha : a ∈ CH) : vgDomTrim a ∈ CH := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha; exact ch_mem_branch 6 ⟨a, hk, rfl⟩

private lemma ch_pairQ_fst {a b : ZFSet.{0}} (ha : IsHS a) (hp : pairQ a b ∈ CH) : a ∈ CH := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
  rw [← pairQFst_apply (b := b) ha]
  exact Set.mem_iUnion.mpr ⟨k + 1, Or.inl ⟨pairQ a b, hk, rfl⟩⟩

private lemma ch_upairQ {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) : upairQ a b ∈ CH := by
  obtain ⟨k, h1, h2⟩ := ch_pair2 ha hb; exact ch_mem_branch 7 ⟨(⟨a, h1⟩, ⟨b, h2⟩), rfl⟩

private lemma ch_pairQ {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) : pairQ a b ∈ CH := by
  obtain ⟨k, h1, h2⟩ := ch_pair2 ha hb; exact ch_mem_branch 8 ⟨(⟨a, h1⟩, ⟨b, h2⟩), rfl⟩

private lemma ch_upairPQ {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) : upairPQ a b ∈ CH := by
  obtain ⟨k, h1, h2⟩ := ch_pair2 ha hb; exact ch_mem_branch 9 ⟨(⟨a, h1⟩, ⟨b, h2⟩), rfl⟩

private lemma ch_vgMemSub {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) :
    vgMemSub a b ∈ CH := by
  obtain ⟨k, h1, h2⟩ := ch_pair2 ha hb; exact ch_mem_branch 10 ⟨(⟨a, h1⟩, ⟨b, h2⟩), rfl⟩

private lemma ch_hsSep {n : ℕ} (φ : Formula (n + 1)) {ρ : Fin n → ZFSet.{0}} {a : ZFSet.{0}}
    (hρ : ∀ i, ρ i ∈ CH) (ha : a ∈ CH) : hsSep φ ρ a ∈ CH := by
  obtain ⟨k, h1, h2⟩ := ch_fin_and1 hρ ha
  exact ch_mem_branch 11 (Set.mem_iUnion.mpr ⟨n, ⟨(φ, fun i => ⟨ρ i, h1 i⟩, ⟨a, h2⟩), rfl⟩⟩)

private lemma ch_hsRepl {n : ℕ} (φ : Formula (n + 2)) {ρ : Fin n → ZFSet.{0}} {a : ZFSet.{0}}
    (hρ : ∀ i, ρ i ∈ CH) (ha : a ∈ CH) : hsRepl φ ρ a ∈ CH := by
  obtain ⟨k, h1, h2⟩ := ch_fin_and1 hρ ha
  exact ch_mem_branch 12 (Set.mem_iUnion.mpr ⟨n, ⟨(φ, fun i => ⟨ρ i, h1 i⟩, ⟨a, h2⟩), rfl⟩⟩)

private lemma ch_vgSep {n : ℕ} (φ : Formula (n + 1)) {ρ : Fin n → ZFSet.{0}} {a : ZFSet.{0}}
    (hρ : ∀ i, ρ i ∈ CH) (ha : a ∈ CH) : vgSep φ ρ a ∈ CH := by
  obtain ⟨k, h1, h2⟩ := ch_fin_and1 hρ ha
  exact ch_mem_branch 13 (Set.mem_iUnion.mpr ⟨n, ⟨(φ, fun i => ⟨ρ i, h1 i⟩, ⟨a, h2⟩), rfl⟩⟩)

private lemma ch_vgRepl {n : ℕ} (φ : Formula (n + 2)) {ρ : Fin n → ZFSet.{0}} {a : ZFSet.{0}}
    (hρ : ∀ i, ρ i ∈ CH) (ha : a ∈ CH) : vgRepl φ ρ a ∈ CH := by
  obtain ⟨k, h1, h2⟩ := ch_fin_and1 hρ ha
  exact ch_mem_branch 14 (Set.mem_iUnion.mpr ⟨n, ⟨(φ, fun i => ⟨ρ i, h1 i⟩, ⟨a, h2⟩), rfl⟩⟩)

private lemma ch_base0 {x : ZFSet.{0}}
    (hx : x ∈ ({∅, omegaQ, setAQ, orderAQ, posetAQ, leAQ, bGQ, cGQ, genSetQ} :
      Set ZFSet.{0})) : x ∈ CH :=
  ch_base_sub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))))

private lemma ch_empty : (∅ : ZFSet.{0}) ∈ CH := ch_base0 (by simp)
private lemma ch_omegaQ : omegaQ ∈ CH := ch_base0 (by simp)
private lemma ch_setAQ : setAQ ∈ CH := ch_base0 (by simp)
private lemma ch_orderAQ : orderAQ ∈ CH := ch_base0 (by simp)
private lemma ch_posetAQ : posetAQ ∈ CH := ch_base0 (by simp)
private lemma ch_leAQ : leAQ ∈ CH := ch_base0 (by simp)
private lemma ch_bGQ : bGQ ∈ CH := ch_base0 (by simp)
private lemma ch_cGQ : cGQ ∈ CH := ch_base0 (by simp)
private lemma ch_genSetQ : genSetQ ∈ CH := ch_base0 (by simp)
private lemma ch_checkNatQ (n : ℕ) : checkNatQ n ∈ CH :=
  ch_base_sub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨n, rfl⟩))))))
private lemma ch_cohenQ (r : ℚ) : cohenQ r ∈ CH :=
  ch_base_sub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, rfl⟩)))))
private lemma ch_finAQ (B : Finset ℚ) : finAQ B ∈ CH :=
  ch_base_sub (Or.inl (Or.inl (Or.inl (Or.inr ⟨B, rfl⟩))))
private lemma ch_finBijQ (B : Finset ℚ) : finBijQ B ∈ CH :=
  ch_base_sub (Or.inl (Or.inl (Or.inr ⟨B, rfl⟩)))
private lemma ch_iotaQ (p : CondP) : iotaQ p ∈ CH :=
  ch_base_sub (Or.inl (Or.inr ⟨p, rfl⟩))
private lemma ch_matchQ (E : Finset (ℚ × ℚ)) : matchQ E ∈ CH :=
  ch_base_sub (Or.inr ⟨E, rfl⟩)

private lemma truthSetup_HS : TruthSetup posetQ IsHS CH where
  wit_pos a ha b hb s hex := by
    obtain ⟨b', qb, h1, h2, h3⟩ := hex
    obtain ⟨k, ha', hb'⟩ := ch_pair2 ha hb
    exact ch_choose_mem 15 ⟨(⟨a, ha'⟩, ⟨b, hb'⟩, s), rfl⟩
      ⟨b', isHS_child (ch_isHS b hb) h1, qb, h1, h2, h3⟩
  wit_neg a ha b hb s hex := by
    obtain ⟨a', qa, h1, h2, h3⟩ := hex
    obtain ⟨k, ha', hb'⟩ := ch_pair2 ha hb
    exact ch_choose_mem 16 ⟨(⟨a, ha'⟩, ⟨b, hb'⟩, s), rfl⟩
      ⟨a', isHS_child (ch_isHS a ha) h1, qa, h1, h2, h3⟩
  wit_all n φ ρ r hρ hex := by
    obtain ⟨k, hρ'⟩ := ch_fin_stage hρ
    exact ch_choose_mem 17
      (Set.mem_iUnion.mpr ⟨n, ⟨(φ, fun i => ⟨ρ i, hρ' i⟩, r), rfl⟩⟩) hex

private lemma truthSetup_VG : TruthSetup posetProd IsFlat (flat '' CH) where
  wit_pos := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s ⟨t, qb, h1, h2, h3⟩
    obtain ⟨b', _, hb'H, _, rfl⟩ := (pair_mem_flat_iff b t qb).mp h1
    obtain ⟨k, ha', hb''⟩ := ch_pair2 ha hb
    obtain ⟨σ, hσC, hsp⟩ := ch_choose_mem 18 ⟨(⟨a, ha'⟩, ⟨b, hb''⟩, s), rfl⟩
      ⟨b', hb'H, qb, h1, h2, h3⟩
    exact ⟨flat σ, ⟨σ, hσC, rfl⟩, hsp⟩
  wit_neg := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s ⟨t, qa, h1, h2, h3⟩
    obtain ⟨a', _, ha'H, _, rfl⟩ := (pair_mem_flat_iff a t qa).mp h1
    obtain ⟨k, ha'', hb'⟩ := ch_pair2 ha hb
    obtain ⟨σ, hσC, hsp⟩ := ch_choose_mem 19 ⟨(⟨a, ha''⟩, ⟨b, hb'⟩, s), rfl⟩
      ⟨a', ha'H, qa, h1, h2, h3⟩
    exact ⟨flat σ, ⟨σ, hσC, rfl⟩, hsp⟩
  wit_all n φ ρ r hρ hex := by
    choose ρ₀ hρ₀C hρ₀eq using fun i => hρ i
    have hfn : flat ∘ ρ₀ = ρ := funext hρ₀eq
    obtain ⟨_, ⟨σ₀, hσ₀H, rfl⟩, hno⟩ := hex
    rw [← hfn] at hno
    obtain ⟨k, hρ'⟩ := ch_fin_stage hρ₀C
    obtain ⟨σ, hσC, hsp⟩ := ch_choose_mem 20
      (Set.mem_iUnion.mpr ⟨n, ⟨(φ, fun i => ⟨ρ₀ i, hρ' i⟩, r), rfl⟩⟩)
      ⟨σ₀, hσ₀H, fun s hs => hno s hs⟩
    dsimp only at hsp
    have hfn' : (flat ∘ Subtype.val ∘ fun i : Fin n => (⟨ρ₀ i, hρ' i⟩ : chIter k)) = ρ := hfn
    exact ⟨flat σ, ⟨σ, hσC, rfl⟩, fun s hs => by rw [← hfn']; exact hsp s hs⟩

/-- Basic uniform properties of `FG`-generic filters (used both for our chosen `FG` and for
arbitrary pointed generic filters `FG' ∋ qp₀` to eliminate manual forcing deductions). -/
private noncomputable def baseDenseFam : Set (Set (CondQ × CondP)) :=
  ((fun D : Set CondQ => {qp : CondQ × CondP | qp.1 ∈ D}) ''
    truthDenseFam posetQ IsHS CH) ∪
  truthDenseFam posetProd IsFlat (flat '' CH) ∪
  Set.range (fun x : {rr : ℚ × ℚ // rr.1 ≠ rr.2} =>
    {qp : CondQ × CondP | ∃ n : ℕ, (x.1.1, n, true) ∈ qp.1.1 ∧ (x.1.2, n, false) ∈ qp.1.1})

private lemma baseDenseFam_countable : baseDenseFam.Countable :=
  (((countable_truthDenseFam posetQ IsHS ch_countable).image _).union
    (countable_truthDenseFam posetProd IsFlat (ch_countable.image flat))).union
    (Set.countable_range _)

private lemma baseDenseFam_dense : ∀ E ∈ baseDenseFam, FDense posetProd E := by
  rintro E ((h1 | h2) | h3)
  · obtain ⟨D, hD, rfl⟩ := h1
    rintro ⟨q, p⟩
    obtain ⟨q', hq'D, hle⟩ := dense_truthDenseFam posetQ IsHS CH D hD q
    exact ⟨(q', p), hq'D, hle, leP_refl p⟩
  · exact dense_truthDenseFam posetProd IsFlat (flat '' CH) E h2
  · obtain ⟨⟨⟨r₁, r₂⟩, hne⟩, rfl⟩ := h3
    rintro ⟨q, p⟩
    obtain ⟨q', n, hle, h1, h2⟩ := extendQ_sep q hne
    exact ⟨(q', p), ⟨n, h1, h2⟩, hle, leP_refl p⟩

private structure IsBaseGen (F : Set (CondQ × CondP)) : Prop where
  fil : IsFFilter posetProd F
  meets : ∀ E ∈ baseDenseFam, ∃ qp ∈ F, qp ∈ E

private lemma exists_baseGen_below (qp₀ : CondQ × CondP) :
    ∃ F : Set (CondQ × CondP), IsBaseGen F ∧ qp₀ ∈ F := by
  obtain ⟨F, hfil, hmem, hm⟩ := exists_generic_filter_below posetProd qp₀ baseDenseFam
    baseDenseFam_countable baseDenseFam_dense
  exact ⟨F, ⟨hfil, hm⟩, hmem⟩

private lemma bg_hfil {F : Set (CondQ × CondP)} (hF : IsBaseGen F) :
    IsFFilter posetQ (Prod.fst '' F) := by
  refine ⟨⟨(oneQ, oneP), hF.fil.1, rfl⟩, ?_, ?_⟩
  · rintro q₁ q₂ ⟨⟨_, p⟩, h, rfl⟩ hle
    exact ⟨(q₂, p), hF.fil.2.1 h ⟨hle, leP_refl p⟩, rfl⟩
  · rintro q₁ q₂ ⟨a, h1, rfl⟩ ⟨b, h2, rfl⟩
    obtain ⟨w, hw, hw1, hw2⟩ := hF.fil.2.2 h1 h2
    exact ⟨w.1, ⟨w, hw, rfl⟩, hw1.1, hw2.1⟩

private lemma bg_mem_iff {F : Set (CondQ × CondP)} (hF : IsBaseGen F)
    (q : CondQ) (p : CondP) :
    (q, p) ∈ F ↔ q ∈ Prod.fst '' F ∧ p ∈ Prod.snd '' F := by
  refine ⟨fun h => ⟨⟨(q, p), h, rfl⟩, ⟨(q, p), h, rfl⟩⟩, ?_⟩
  rintro ⟨⟨⟨_, p₁⟩, h1, rfl⟩, ⟨⟨q₂, _⟩, h2, rfl⟩⟩
  obtain ⟨w, hw, hw1, hw2⟩ := hF.fil.2.2 h1 h2
  exact hF.fil.2.1 hw ⟨hw1.1, hw2.2⟩

private lemma bg_hmeets {F : Set (CondQ × CondP)} (hF : IsBaseGen F) :
    ∀ D ∈ truthDenseFam posetQ IsHS CH, ∃ q ∈ Prod.fst '' F, q ∈ D := fun D hD => by
  obtain ⟨qp, hqp, hm⟩ := hF.meets _ (Or.inl (Or.inl ⟨D, hD, rfl⟩))
  exact ⟨qp.1, ⟨qp, hqp, rfl⟩, hm⟩

private lemma bg_pmeets {F : Set (CondQ × CondP)} (hF : IsBaseGen F) :
    ∀ D ∈ truthDenseFam posetProd IsFlat (flat '' CH), ∃ qp ∈ F, qp ∈ D := fun D hD =>
  hF.meets D (Or.inl (Or.inr hD))

private lemma bg_trans_H {F : Set (CondQ × CondP)} :
    IsTransitiveModel (evalC posetQ CH (Prod.fst '' F) '' CH) := by
  rintro x _ ⟨τ, _, rfl⟩ hx
  obtain ⟨σ, hσ, _, _, _, rfl⟩ := (mem_evalC_iff posetQ CH (Prod.fst '' F) τ x).mp hx
  exact ⟨σ, hσ, rfl⟩

private lemma bg_trans_P {F : Set (CondQ × CondP)} :
    IsTransitiveModel (evalC posetProd (flat '' CH) F '' (flat '' CH)) := by
  rintro x _ ⟨t, _, rfl⟩ hx
  obtain ⟨s, hs, _, _, _, rfl⟩ := (mem_evalC_iff posetProd (flat '' CH) F t x).mp hx
  exact ⟨s, hs, rfl⟩

private lemma bg_upairQ {F : Set (CondQ × CondP)} (hF : IsBaseGen F)
    {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) :
    evalC posetQ CH (Prod.fst '' F) (upairQ a b) =
      {evalC posetQ CH (Prod.fst '' F) a, evalC posetQ CH (Prod.fst '' F) b} := by
  ext z
  simp only [mem_evalC_iff, upairQ, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj]
  refine ⟨fun ⟨_, _, _, _, h, e⟩ => by
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl e
      · exact Or.inr e,
    fun h => h.elim
      (fun e => ⟨a, ha, oneQ, (bg_hfil hF).1, Or.inl ⟨rfl, rfl⟩, e⟩)
      (fun e => ⟨b, hb, oneQ, (bg_hfil hF).1, Or.inr ⟨rfl, rfl⟩, e⟩)⟩

private lemma bg_pairQ {F : Set (CondQ × CondP)} (hF : IsBaseGen F)
    {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) :
    evalC posetQ CH (Prod.fst '' F) (pairQ a b) =
      ZFSet.pair (evalC posetQ CH (Prod.fst '' F) a) (evalC posetQ CH (Prod.fst '' F) b) := by
  simp only [pairQ, bg_upairQ hF (ch_upairQ ha ha) (ch_upairQ ha hb),
    bg_upairQ hF ha ha, bg_upairQ hF ha hb, ZFSet.pair_eq_singleton, ZFSet.pair]

private lemma bg_checkNat {F : Set (CondQ × CondP)} (hF : IsBaseGen F) (n : ℕ) :
    evalC posetQ CH (Prod.fst '' F) (checkNatQ n) = natOrd n := by
  induction n with
  | zero => ext z; simp [checkNatQ, natOrd, mem_evalC_iff]
  | succ n ih =>
    ext z; simp only [natOrd, ZFSet.mem_insert_iff]; rw [mem_evalC_iff]
    constructor
    · rintro ⟨σ, hσ, q, hq, hm, rfl⟩
      rcases ZFSet.mem_insert_iff.mp hm with he | hm
      · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he; exact Or.inl ih
      · exact Or.inr (ih ▸ (mem_evalC_iff _ _ _ (checkNatQ n) _).mpr ⟨σ, hσ, q, hq, hm, rfl⟩)
    · rintro (rfl | hz)
      · exact ⟨checkNatQ n, ch_checkNatQ n, oneQ, (bg_hfil hF).1, ZFSet.mem_insert _ _, ih.symm⟩
      · rw [← ih, mem_evalC_iff] at hz
        obtain ⟨σ, hσ, q, hq, hm, rfl⟩ := hz
        exact ⟨σ, hσ, q, hq, ZFSet.mem_insert_of_mem _ hm, rfl⟩

private lemma bg_cohen_inj {F : Set (CondQ × CondP)} (hF : IsBaseGen F) :
    Function.Injective (fun r : ℚ => evalC posetQ CH (Prod.fst '' F) (cohenQ r)) := by
  intro r₁ r₂ heq
  by_contra hne
  obtain ⟨qp, hqp, n, h1, h2⟩ := hF.meets _ (Or.inr ⟨⟨(r₁, r₂), hne⟩, rfl⟩)
  have hqH : qp.1 ∈ Prod.fst '' F := ⟨qp, hqp, rfl⟩
  have hm1 : natOrd n ∈ evalC posetQ CH (Prod.fst '' F) (cohenQ r₁) := by
    rw [← bg_checkNat hF n, mem_evalC_iff]
    exact ⟨checkNatQ n, ch_checkNatQ n, singleQ r₁ n true,
      (bg_hfil hF).2.1 hqH (Finset.singleton_subset_iff.mpr h1), ZFSet.mem_range_self n, rfl⟩
  dsimp only at heq
  rw [heq] at hm1
  obtain ⟨_, _, q₂, hq₂H, hσm, hne'⟩ := (mem_evalC_iff posetQ CH (Prod.fst '' F) _ _).mp hm1
  obtain ⟨m, hme⟩ := ZFSet.mem_range.mp hσm
  obtain ⟨rfl, hqe⟩ := ZFSet.pair_inj.mp hme.symm
  obtain rfl := posetQ.enc_inj hqe
  rw [bg_checkNat hF m] at hne'
  obtain rfl := natOrd_injective hne'
  obtain ⟨w, _, hw1, hw2⟩ := (bg_hfil hF).2.2 hqH hq₂H
  exact Bool.noConfusion (w.2 r₂ n true false (hw2 (Finset.mem_singleton_self _)) (hw1 h2))

private lemma bg_iota_inj {F : Set (CondQ × CondP)} (hF : IsBaseGen F) :
    Function.Injective (fun p : CondP => evalC posetQ CH (Prod.fst '' F) (iotaQ p)) := by
  let ev := evalC posetQ CH (Prod.fst '' F)
  have hfin : ∀ B : Finset ℚ, ∀ x, x ∈ ev (finAQ B) ↔ ∃ r ∈ B, x = ev (cohenQ r) := fun B x => by
    simp only [ev, mem_evalC_iff, finAQ, ZFSet.mem_range]
    exact ⟨fun ⟨_, _, _, _, ⟨⟨r, hr⟩, he⟩, e⟩ =>
        ⟨r, hr, e.trans (by rw [(ZFSet.pair_inj.mp he.symm).1])⟩,
      fun ⟨r, hr, e⟩ => ⟨cohenQ r, ch_cohenQ r, oneQ, (bg_hfil hF).1, ⟨⟨r, hr⟩, rfl⟩, e⟩⟩
  have hfin_inj : Function.Injective (fun B : Finset ℚ => ev (finAQ B)) := fun B₁ B₂ h => by
    ext r
    have := ZFSet.ext_iff.mp h (ev (cohenQ r))
    rw [hfin, hfin] at this
    exact ⟨fun hr => by obtain ⟨r', hr', e⟩ := this.mp ⟨r, hr, rfl⟩; rwa [bg_cohen_inj hF e],
      fun hr => by obtain ⟨r', hr', e⟩ := this.mpr ⟨r, hr, rfl⟩; rwa [bg_cohen_inj hF e]⟩
  intro p₁ p₂ h
  have hpair : ZFSet.pair (ev (finAQ p₁.1.1)) (ev (finAQ p₁.1.2)) =
      ZFSet.pair (ev (finAQ p₂.1.1)) (ev (finAQ p₂.1.2)) :=
    (bg_pairQ hF (ch_finAQ p₁.1.1) (ch_finAQ p₁.1.2)).symm.trans
      (h.trans (bg_pairQ hF (ch_finAQ p₂.1.1) (ch_finAQ p₂.1.2)))
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp hpair
  exact Subtype.ext (Prod.ext (hfin_inj h1) (hfin_inj h2))

private noncomputable def valGOf (G : Set ZFSet.{0}) : ZFSet.{0} → ZFSet.{0} :=
  (InvImage.wf ZFSet.rank wellFounded_lt).fix fun t ih =>
    ZFSet.sUnion (zfImage (fun z =>
      if h : ∃ s p : ZFSet.{0}, p ∈ G ∧ z = ZFSet.pair s p then
        if hr : h.choose.rank < t.rank then {ih h.choose hr} else ∅
      else ∅) t)

private lemma mem_valGOf_iff (G : Set ZFSet.{0}) (t y : ZFSet.{0}) :
    y ∈ valGOf G t ↔ ∃ s p : ZFSet.{0}, ZFSet.pair s p ∈ t ∧ p ∈ G ∧ y = valGOf G s := by
  conv_lhs => rw [valGOf, wfRec_eq]
  simp only [ZFSet.mem_sUnion, mem_zfImage]
  constructor
  · rintro ⟨u, ⟨z, hz, rfl⟩, hyu⟩
    split_ifs at hyu with h hr
    · obtain ⟨p, hpG, hze⟩ := h.choose_spec
      exact ⟨h.choose, p, hze ▸ hz, hpG, ZFSet.mem_singleton.mp hyu⟩
    · simp at hyu
    · simp at hyu
  · rintro ⟨s, p, hm, hpG, rfl⟩
    have hex : ∃ s' p' : ZFSet.{0}, p' ∈ G ∧ ZFSet.pair s p = ZFSet.pair s' p' := ⟨s, p, hpG, rfl⟩
    have hse : hex.choose = s := (ZFSet.pair_inj.mp hex.choose_spec.choose_spec.2).1.symm
    have hr : hex.choose.rank < t.rank := by rw [hse]; exact rank_lt_of_pair_mem_left hm
    refine ⟨{valGOf G s}, ⟨ZFSet.pair s p, hm, ?_⟩, ZFSet.mem_singleton.mpr rfl⟩
    rw [dif_pos hex, dif_pos hr]
    change {valGOf G hex.choose} = {valGOf G s}
    rw [hse]

private lemma bg_domQ3 {F : Set (CondQ × CondP)} {τ s pv : ZFSet.{0}}
    (hm : ZFSet.pair s pv ∈ evalC posetQ CH (Prod.fst '' F) τ) :
    ∃ σ ∈ CH, σ ∈ domQ3 τ ∧ s = evalC posetQ CH (Prod.fst '' F) σ := by
  obtain ⟨w, _, qw, _, hwm, hwe⟩ := (mem_evalC_iff _ _ _ τ _).mp hm
  have hs1 : ({s} : ZFSet.{0}) ∈ evalC posetQ CH (Prod.fst '' F) w :=
    hwe ▸ (by simp [ZFSet.pair])
  obtain ⟨u, _, qu, _, hum, hue⟩ := (mem_evalC_iff _ _ _ w _).mp hs1
  have hs2 : s ∈ evalC posetQ CH (Prod.fst '' F) u := hue ▸ ZFSet.mem_singleton.mpr rfl
  obtain ⟨σ, hσC, qσ, _, hσm, hσe⟩ := (mem_evalC_iff _ _ _ u _).mp hs2
  exact ⟨σ, hσC, mem_domQ3_iff.mpr
    ⟨w, mem_domQ_iff.mpr ⟨qw, hwm⟩, u, mem_domQ_iff.mpr ⟨qu, hum⟩,
      mem_domQ_iff.mpr ⟨qσ, hσm⟩⟩, hσe⟩

private lemma bg_pairMem_iff {F : Set (CondQ × CondP)} (hF : IsBaseGen F)
    {σ τ : ZFSet.{0}} (hσ : σ ∈ CH) (hτ : τ ∈ CH) (p : CondP) :
    ZFSet.pair (evalC posetQ CH (Prod.fst '' F) σ)
        (evalC posetQ CH (Prod.fst '' F) (iotaQ p)) ∈
      evalC posetQ CH (Prod.fst '' F) τ ↔
      ∃ q ∈ Prod.fst '' F, ForceHS pairMemForm q ![σ, iotaQ p, τ] := by
  let ev := evalC posetQ CH (Prod.fst '' F)
  have hup : ∀ x ∈ ev '' CH, ∀ y ∈ ev '' CH, ({x, y} : ZFSet.{0}) ∈ ev '' CH := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨upairQ a b, ch_upairQ ha hb, bg_upairQ hF ha hb⟩
  have h1 := sat_pairMemForm bg_trans_H hup
    ⟨σ, hσ, rfl⟩ ⟨iotaQ p, ch_iotaQ p, rfl⟩ ⟨τ, hτ, rfl⟩
  have hρ : ∀ i : Fin 3, (![σ, iotaQ p, τ] : Fin 3 → ZFSet.{0}) i ∈ CH := fun i => by
    fin_cases i; exact hσ; exact ch_iotaQ p; exact hτ
  have hv : (ev ∘ ![σ, iotaQ p, τ]) = ![ev σ, ev (iotaQ p), ev τ] :=
    funext fun i => by fin_cases i <;> rfl
  rw [← h1, ← hv]
  exact truth_sat ch_isHS truthSetup_HS (bg_hfil hF) (bg_hmeets hF) pairMemForm _ hρ

private noncomputable def bgGfil (F : Set (CondQ × CondP)) : Set ZFSet.{0} :=
  (fun p : CondP => evalC posetQ CH (Prod.fst '' F) (iotaQ p)) '' (Prod.snd '' F)

private lemma bg_valG_eq_evalProd {F : Set (CondQ × CondP)} (hF : IsBaseGen F)
    {τ : ZFSet.{0}} (hτ : τ ∈ CH) :
    valGOf (bgGfil F) (evalC posetQ CH (Prod.fst '' F) τ) =
      evalC posetProd (flat '' CH) F (flat τ) := by
  ext y
  rw [mem_valGOf_iff, mem_evalC_iff posetProd (flat '' CH) F (flat τ) y]
  constructor
  · rintro ⟨s, _, hm, ⟨p, hpG, rfl⟩, rfl⟩
    obtain ⟨σ, hσC, hσd, rfl⟩ := bg_domQ3 hm
    obtain ⟨q, hqH, hf⟩ := (bg_pairMem_iff hF hσC hτ p).mp hm
    exact ⟨flat σ, ⟨σ, hσC, rfl⟩, (q, p), (bg_mem_iff hF q p).mpr ⟨hqH, hpG⟩,
      (mem_flat_iff τ _).mpr ⟨σ, hσd, ch_isHS σ hσC, (q, p), hf, rfl⟩,
      bg_valG_eq_evalProd hF hσC⟩
  · rintro ⟨_, ⟨σ₁, hσ₁C, rfl⟩, ⟨q, p⟩, hqp, hm, rfl⟩
    obtain ⟨hqH, hpG⟩ := (bg_mem_iff hF q p).mp hqp
    obtain ⟨σ, hσd, hσH, hf, hfeq⟩ := (pair_mem_flat_iff τ (flat σ₁) (q, p)).mp hm
    obtain ⟨k, hτk, hσ₁k⟩ := ch_pair2 hτ hσ₁C
    obtain ⟨σ₀, hσ₀C, hσ₀d, hfl₀, hf₀⟩ := ch_choose_mem 22
      ⟨(⟨τ, hτk⟩, ⟨σ₁, hσ₁k⟩, (q, p)), rfl⟩ ⟨σ, hσH, hσd, hfeq.symm, hf⟩
    refine ⟨_, _, (bg_pairMem_iff hF hσ₀C hτ p).mpr ⟨q, hqH, hf₀⟩, ⟨p, hpG, rfl⟩, ?_⟩
    rw [← hfl₀, bg_valG_eq_evalProd hF hσ₀C]
termination_by τ.rank
decreasing_by
  · exact rank_lt_of_mem_domQ3 hσd
  · exact rank_lt_of_mem_domQ3 hσ₀d

private lemma bg_valG_checkPQ {F : Set (CondQ × CondP)} (hF : IsBaseGen F)
    {τ : ZFSet.{0}} (hτ : τ ∈ CH) :
    valGOf (bgGfil F) (evalC posetQ CH (Prod.fst '' F) (checkPQ τ)) =
      evalC posetQ CH (Prod.fst '' F) τ := by
  have honeG : oneP ∈ Prod.snd '' F := ⟨(oneQ, oneP), hF.fil.1, rfl⟩
  ext y
  rw [mem_valGOf_iff]
  constructor
  · rintro ⟨s, pv, hm, _, rfl⟩
    obtain ⟨wp, hwpC, q, hqH, hwm, hwe⟩ := (mem_evalC_iff _ _ _ (checkPQ τ) _).mp hm
    obtain ⟨σ, _, hσm, heq⟩ := (mem_checkPQ_iff τ _).mp hwm
    obtain ⟨rfl, hqe⟩ := ZFSet.pair_inj.mp heq
    obtain rfl := posetQ.enc_inj hqe
    have hσH : IsHS σ := isHS_child (ch_isHS τ hτ) hσm
    have hckC : checkPQ σ ∈ CH := ch_pairQ_fst (isHS_checkPQ hσH).2 hwpC
    obtain ⟨k, hτk, hckk⟩ := ch_pair2 hτ hckC
    obtain ⟨σ₀, hσ₀C, hσ₀m, hck₀⟩ := ch_choose_mem 24
      ⟨(⟨τ, hτk⟩, ⟨checkPQ σ, hckk⟩, q), rfl⟩ ⟨σ, hσH, hσm, rfl⟩
    dsimp only at hσ₀m hck₀
    have hwe' : ZFSet.pair s pv =
        ZFSet.pair (evalC posetQ CH (Prod.fst '' F) (checkPQ σ₀))
          (evalC posetQ CH (Prod.fst '' F) (iotaQ oneP)) :=
      hwe.trans ((congrArg (fun u => evalC posetQ CH (Prod.fst '' F) (pairQ u (iotaQ oneP)))
        hck₀.symm).trans (bg_pairQ hF (ch_checkPQ hσ₀C) (ch_iotaQ oneP)))
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp hwe'
    rw [bg_valG_checkPQ hF hσ₀C]
    exact (mem_evalC_iff _ _ _ τ _).mpr ⟨σ₀, hσ₀C, q, hqH, hσ₀m, rfl⟩
  · intro hy
    obtain ⟨σ, hσC, q, hqH, hσm, rfl⟩ := (mem_evalC_iff _ _ _ τ y).mp hy
    have hpm : ZFSet.pair (evalC posetQ CH (Prod.fst '' F) (checkPQ σ))
        (evalC posetQ CH (Prod.fst '' F) (iotaQ oneP)) ∈
        evalC posetQ CH (Prod.fst '' F) (checkPQ τ) :=
      (mem_evalC_iff _ _ _ (checkPQ τ) _).mpr
        ⟨pairQ (checkPQ σ) (iotaQ oneP), ch_pairQ (ch_checkPQ hσC) (ch_iotaQ oneP),
          q, hqH, (mem_checkPQ_iff τ _).mpr ⟨σ, q, hσm, rfl⟩,
          (bg_pairQ hF (ch_checkPQ hσC) (ch_iotaQ oneP)).symm⟩
    exact ⟨_, _, hpm, ⟨oneP, honeG, rfl⟩, (bg_valG_checkPQ hF hσC).symm⟩
termination_by τ.rank
decreasing_by
  · exact rank_lt_of_pair_mem_left hσ₀m
  · exact rank_lt_of_pair_mem_left hσm

private lemma bg_upair_P {F : Set (CondQ × CondP)} (hF : IsBaseGen F) :
    let U := evalC posetProd (flat '' CH) F '' (flat '' CH)
    ∀ x ∈ U, ∀ y ∈ U, ({x, y} : ZFSet.{0}) ∈ U := by
  rintro U _ ⟨_, ⟨a, haC, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hbC, rfl⟩, rfl⟩
  have honeG : oneP ∈ Prod.snd '' F := ⟨(oneQ, oneP), hF.fil.1, rfl⟩
  refine ⟨flat (upairPQ a b), ⟨upairPQ a b, ch_upairPQ haC hbC, rfl⟩, ?_⟩
  rw [← bg_valG_eq_evalProd hF (ch_upairPQ haC hbC),
    ← bg_valG_eq_evalProd hF haC, ← bg_valG_eq_evalProd hF hbC]
  have h1 : evalC posetQ CH (Prod.fst '' F) (upairPQ a b) =
      {ZFSet.pair (evalC posetQ CH (Prod.fst '' F) a)
        (evalC posetQ CH (Prod.fst '' F) (iotaQ oneP)),
       ZFSet.pair (evalC posetQ CH (Prod.fst '' F) b)
        (evalC posetQ CH (Prod.fst '' F) (iotaQ oneP))} := by
    unfold upairPQ
    rw [bg_upairQ hF (ch_pairQ haC (ch_iotaQ oneP)) (ch_pairQ hbC (ch_iotaQ oneP)),
      bg_pairQ hF haC (ch_iotaQ oneP), bg_pairQ hF hbC (ch_iotaQ oneP)]
  ext z
  rw [mem_valGOf_iff, h1, ZFSet.mem_pair]
  constructor
  · rintro ⟨s, _, hm, _, rfl⟩
    rcases ZFSet.mem_pair.mp hm with he | he <;> obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, _, by simp, ⟨oneP, honeG, rfl⟩, rfl⟩
    · exact ⟨_, _, by simp, ⟨oneP, honeG, rfl⟩, rfl⟩

private lemma bg_mem_bGQ {F : Set (CondQ × CondP)} (hF : IsBaseGen F) (x : ZFSet.{0}) :
    x ∈ evalC posetProd (flat '' CH) F (flat bGQ) ↔
      ∃ r : ℚ, leftP r ∈ Prod.snd '' F ∧
        x = evalC posetProd (flat '' CH) F (flat (checkPQ (cohenQ r))) := by
  rw [← bg_valG_eq_evalProd hF ch_bGQ, mem_valGOf_iff]
  constructor
  · rintro ⟨s, pv, hm, ⟨p', hp'G, hp'e⟩, rfl⟩
    obtain ⟨_, _, _, _, hbm, hwe⟩ := (mem_evalC_iff posetQ CH (Prod.fst '' F) bGQ _).mp hm
    obtain ⟨r, he⟩ := ZFSet.mem_range.mp hbm
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he.symm
    obtain ⟨rfl, hpe⟩ := ZFSet.pair_inj.mp
      (hwe.trans (bg_pairQ hF (ch_checkPQ (ch_cohenQ r)) (ch_iotaQ (leftP r))))
    have : p' = leftP r := bg_iota_inj hF (hp'e.trans hpe)
    subst this
    exact ⟨r, hp'G, bg_valG_eq_evalProd hF (ch_checkPQ (ch_cohenQ r))⟩
  · rintro ⟨r, hrG, rfl⟩
    rw [← bg_valG_eq_evalProd hF (ch_checkPQ (ch_cohenQ r))]
    have hpm : ZFSet.pair (evalC posetQ CH (Prod.fst '' F) (checkPQ (cohenQ r)))
        (evalC posetQ CH (Prod.fst '' F) (iotaQ (leftP r))) ∈
        evalC posetQ CH (Prod.fst '' F) bGQ :=
      (mem_evalC_iff _ _ _ bGQ _).mpr
        ⟨pairQ (checkPQ (cohenQ r)) (iotaQ (leftP r)),
          ch_pairQ (ch_checkPQ (ch_cohenQ r)) (ch_iotaQ (leftP r)),
          oneQ, (bg_hfil hF).1, ZFSet.mem_range_self r,
          (bg_pairQ hF (ch_checkPQ (ch_cohenQ r)) (ch_iotaQ (leftP r))).symm⟩
    exact ⟨_, _, hpm, ⟨leftP r, hrG, rfl⟩, rfl⟩

/-- `dense_genDenseSet` in 12 lines via pointed `IsBaseGen`! -/
private def denseInPosetForm : Formula 3 :=
  .all (.imp (.mem 3 0)
    (fEx (fAnd (.mem 4 2)
      (fEx (fAnd (isPairForm 4 3 5) (.mem 5 1))))))

private def genDenseSet (δ : ZFSet.{0}) (q₀ : CondQ) : Set (CondQ × CondP) :=
  {qp | (leQ qp.1 q₀ ∧ fMem posetQ qp.1 (iotaQ qp.2) δ) ∨ ¬ FCompat posetQ qp.1 q₀}

private lemma dense_genDenseSet {δ : ZFSet.{0}} (hδ : δ ∈ CH) (q₀ : CondQ)
    (hf : ForceHS denseInPosetForm q₀ ![posetAQ, leAQ, δ]) :
    FDense posetProd (genDenseSet δ q₀) := by
  rintro ⟨q₁, p₁⟩
  by_cases hc : FCompat posetQ q₁ q₀
  · obtain ⟨q₂, hq₂₁, hq₂₀⟩ := hc
    obtain ⟨F, hF, hmem2⟩ := exists_baseGen_below (q₂, p₁)
    let ev := evalC posetQ CH (Prod.fst '' F)
    have hq₂H : q₂ ∈ Prod.fst '' F := ⟨(q₂, p₁), hmem2, rfl⟩
    have hρ : ∀ i : Fin 3, (![posetAQ, leAQ, δ] : Fin 3 → ZFSet.{0}) i ∈ CH := fun i => by
      fin_cases i; exact ch_posetAQ; exact ch_leAQ; exact hδ
    have hsat := (truth_sat ch_isHS truthSetup_HS (bg_hfil hF) (bg_hmeets hF)
      denseInPosetForm _ hρ).mpr ⟨q₂, hq₂H, Force_mono hq₂₀ hf⟩
    have hp₁m : ev (iotaQ p₁) ∈ ev posetAQ :=
      (mem_evalC_iff _ _ _ posetAQ _).mpr
        ⟨iotaQ p₁, ch_iotaQ p₁, oneQ, (bg_hfil hF).1, ZFSet.mem_range_self p₁, rfl⟩
    have hex := hsat (ev (iotaQ p₁)) ⟨iotaQ p₁, ch_iotaQ p₁, rfl⟩ hp₁m
    rw [sat_fEx] at hex; obtain ⟨d, hdV, hda⟩ := hex
    rw [sat_fAnd] at hda; obtain ⟨hdD, hze⟩ := hda
    rw [sat_fEx] at hze; obtain ⟨z, hzV, hza⟩ := hze
    rw [sat_fAnd] at hza; obtain ⟨hisp, hzle⟩ := hza
    have hup : ∀ x ∈ ev '' CH, ∀ y ∈ ev '' CH, ({x, y} : ZFSet.{0}) ∈ ev '' CH := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨upairQ a b, ch_upairQ ha hb, bg_upairQ hF ha hb⟩
    have hzeq : z = ZFSet.pair d (ev (iotaQ p₁)) :=
      (sat_isPairForm bg_trans_H hup hdV ⟨iotaQ p₁, ch_iotaQ p₁, rfl⟩ hzV).mp hisp
    obtain ⟨_, _, _, _, hlm, hpe⟩ := (mem_evalC_iff posetQ CH (Prod.fst '' F) leAQ z).mp hzle
    obtain ⟨⟨⟨pa, pb⟩, hleab⟩, he⟩ := ZFSet.mem_range.mp hlm
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he.symm
    obtain ⟨rfl, hpbe⟩ := ZFSet.pair_inj.mp
      ((hzeq.symm.trans hpe).trans (bg_pairQ hF (ch_iotaQ pa) (ch_iotaQ pb)))
    obtain rfl := bg_iota_inj hF hpbe
    change ev (iotaQ pa) ∈ ev δ at hdD
    obtain ⟨q₃, hq₃H, hfm⟩ := (truth_mem truthSetup_HS (bg_hfil hF) (bg_hmeets hF)
      (ch_iotaQ pa) hδ).mp hdD
    obtain ⟨q₄, _, h42, h43⟩ := (bg_hfil hF).2.2 hq₂H hq₃H
    exact ⟨(q₄, pa), Or.inl ⟨hq₂₀.trans h42, fMem_mono h43 hfm⟩, hq₂₁.trans h42, hleab⟩
  · exact ⟨(q₁, p₁), Or.inr hc, posetProd.le_refl _⟩

private noncomputable def allDenseFam : Set (Set (CondQ × CondP)) :=
  baseDenseFam ∪
  {E | ∃ δ ∈ CH, ∃ q₀ : CondQ,
    ForceHS denseInPosetForm q₀ ![posetAQ, leAQ, δ] ∧ E = genDenseSet δ q₀} ∪
  Set.range (fun r : ℚ => {qp : CondQ × CondP | r ∈ qp.2.1.1 ∨ r ∈ qp.2.1.2}) ∪
  Set.range (fun k : ℕ => {qp : CondQ × CondP | k ≤ qp.2.1.1.card ∧ k ≤ qp.2.1.2.card})

private lemma allDenseFam_countable : allDenseFam.Countable := by
  have _ : Countable CH := ch_countable.to_subtype
  have cg : {E | ∃ δ ∈ CH, ∃ q₀ : CondQ,
      ForceHS denseInPosetForm q₀ ![posetAQ, leAQ, δ] ∧ E = genDenseSet δ q₀}.Countable :=
    (Set.countable_range fun x : CH × CondQ => genDenseSet x.1.1 x.2).mono
      (by rintro _ ⟨δ, hδ, q₀, _, rfl⟩; exact ⟨(⟨δ, hδ⟩, q₀), rfl⟩)
  exact (((baseDenseFam_countable.union cg).union (Set.countable_range _)).union
    (Set.countable_range _))

private lemma allDenseFam_dense : ∀ E ∈ allDenseFam, FDense posetProd E := by
  have ext_card : ∀ (A Avoid : Finset ℚ), Disjoint A Avoid → ∀ k : ℕ,
      ∃ A' : Finset ℚ, A ⊆ A' ∧ Disjoint A' Avoid ∧ k ≤ A'.card := by
    intro A Avoid hdisj k
    induction k with
    | zero => exact ⟨A, Finset.Subset.rfl, hdisj, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨A₁, hAA₁, hd₁, _⟩ := ih
      obtain ⟨r, hr⟩ := ((Set.infinite_univ (α := ℚ)).sdiff (A₁ ∪ Avoid).finite_toSet).nonempty
      have hrA : r ∉ A₁ := fun h => hr.2 (Finset.mem_union_left _ h)
      have hrV : r ∉ Avoid := fun h => hr.2 (Finset.mem_union_right _ h)
      refine ⟨insert r A₁, hAA₁.trans (Finset.subset_insert _ _),
        Finset.disjoint_insert_left.mpr ⟨hrV, hd₁⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hrA]; omega
  rintro E (((h1 | h2) | h3) | h4)
  · exact baseDenseFam_dense E h1
  · obtain ⟨δ, hδ, q₀, hf, rfl⟩ := h2; exact dense_genDenseSet hδ q₀ hf
  · obtain ⟨r, rfl⟩ := h3
    rintro ⟨q, p⟩
    by_cases hr2 : r ∈ p.1.2
    · exact ⟨(q, p), Or.inr hr2, posetProd.le_refl _⟩
    · exact ⟨(q, ⟨(insert r p.1.1, p.1.2), Finset.disjoint_insert_left.mpr ⟨hr2, p.2⟩⟩),
        Or.inl (Finset.mem_insert_self _ _), Finset.Subset.rfl,
        Finset.subset_insert _ _, Finset.Subset.rfl⟩
  · obtain ⟨k, rfl⟩ := h4
    rintro ⟨q, p⟩
    obtain ⟨B', hB, hdB, hkB⟩ := ext_card p.1.1 p.1.2 p.2 k
    obtain ⟨C', hC, hdC, hkC⟩ := ext_card p.1.2 B' hdB.symm k
    exact ⟨(q, ⟨(B', C'), hdC.symm⟩), ⟨hkB, hkC⟩, Finset.Subset.rfl, hB, hC⟩

private noncomputable def FG : Set (CondQ × CondP) :=
  (exists_generic_filter posetProd allDenseFam allDenseFam_countable allDenseFam_dense).choose

private lemma fg_filter : IsFFilter posetProd FG :=
  (exists_generic_filter posetProd allDenseFam
    allDenseFam_countable allDenseFam_dense).choose_spec.1

private lemma fg_meets : ∀ E ∈ allDenseFam, ∃ qp ∈ FG, qp ∈ E :=
  (exists_generic_filter posetProd allDenseFam
    allDenseFam_countable allDenseFam_dense).choose_spec.2

private lemma fg_base : IsBaseGen FG :=
  ⟨fg_filter, fun E hE => fg_meets E (Or.inl (Or.inl (Or.inl hE)))⟩

private noncomputable def Hfil : Set CondQ := Prod.fst '' FG
private noncomputable def G0fil : Set CondP := Prod.snd '' FG
private noncomputable def evalH : ZFSet.{0} → ZFSet.{0} := evalC posetQ CH Hfil
private noncomputable def evalProd : ZFSet.{0} → ZFSet.{0} :=
  evalC posetProd (flat '' CH) FG
private noncomputable def Vmod : Set ZFSet.{0} := evalH '' CH

private lemma hfil_filter : IsFFilter posetQ Hfil := bg_hfil fg_base
private lemma fg_mem_iff (q : CondQ) (p : CondP) : (q, p) ∈ FG ↔ q ∈ Hfil ∧ p ∈ G0fil :=
  bg_mem_iff fg_base q p
private lemma g0_one : oneP ∈ G0fil := ⟨(oneQ, oneP), fg_filter.1, rfl⟩
private lemma g0_up {p₁ p₂ : CondP} (h : p₁ ∈ G0fil) (hle : leP p₁ p₂) : p₂ ∈ G0fil := by
  obtain ⟨⟨q, _⟩, hm, rfl⟩ := h
  exact ⟨(q, p₂), fg_filter.2.1 hm ⟨Finset.Subset.rfl, hle⟩, rfl⟩
private lemma g0_dir {p₁ p₂ : CondP} (h1 : p₁ ∈ G0fil) (h2 : p₂ ∈ G0fil) :
    ∃ p₃ ∈ G0fil, leP p₃ p₁ ∧ leP p₃ p₂ := by
  obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, rfl⟩ := h2
  obtain ⟨w, hw, hw1, hw2⟩ := fg_filter.2.2 ha hb
  exact ⟨w.2, ⟨w, hw, rfl⟩, hw1.2, hw2.2⟩

private lemma h_sat {n : ℕ} (φ : Formula n) {ρ : Fin n → ZFSet.{0}} (hρ : ∀ i, ρ i ∈ CH) :
    Sat Vmod φ (evalH ∘ ρ) ↔ ∃ q ∈ Hfil, ForceHS φ q ρ :=
  truth_sat ch_isHS truthSetup_HS hfil_filter (bg_hmeets fg_base) φ ρ hρ

private lemma h_mem {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) :
    evalH a ∈ evalH b ↔ ∃ q ∈ Hfil, fMem posetQ q a b :=
  truth_mem truthSetup_HS hfil_filter (bg_hmeets fg_base) ha hb

private lemma vg_sat {n : ℕ} (φ : Formula n) {ρ : Fin n → ZFSet.{0}} (hρ : ∀ i, ρ i ∈ CH) :
    Sat (evalProd '' (flat '' CH)) φ (evalProd ∘ flat ∘ ρ) ↔
      ∃ qp ∈ FG, ForceVG φ qp (flat ∘ ρ) :=
  truth_sat (fun _ ⟨τ, hτ, he⟩ => ⟨τ, ch_isHS τ hτ, he.symm⟩) truthSetup_VG fg_filter
    (bg_pmeets fg_base) φ (flat ∘ ρ) (fun i => ⟨ρ i, hρ i, rfl⟩)

private lemma vg_mem {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) :
    evalProd (flat a) ∈ evalProd (flat b) ↔
      ∃ qp ∈ FG, fMem posetProd qp (flat a) (flat b) :=
  truth_mem truthSetup_VG fg_filter (bg_pmeets fg_base) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

/-! ### Section 6. `Vmod ⊨ ZF`, linearly ordered `Aset`, forcing `(Pset, leSet)`, generic `Gfil` -/

private lemma vmod_trans : IsTransitiveModel Vmod := bg_trans_H
private lemma mem_evalH_iff (τ y : ZFSet.{0}) :
    y ∈ evalH τ ↔
      ∃ σ ∈ CH, ∃ q ∈ Hfil, ZFSet.pair σ (posetQ.enc q) ∈ τ ∧ y = evalH σ :=
  mem_evalC_iff posetQ CH Hfil τ y

private lemma evalH_empty : evalH ∅ = ∅ := by
  ext z; rw [mem_evalH_iff]; simp
private lemma evalH_upairQ {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) :
    evalH (upairQ a b) = {evalH a, evalH b} := bg_upairQ fg_base ha hb
private lemma evalH_pairQ {a b : ZFSet.{0}} (ha : a ∈ CH) (hb : b ∈ CH) :
    evalH (pairQ a b) = ZFSet.pair (evalH a) (evalH b) := bg_pairQ fg_base ha hb
private lemma evalH_checkNatQ (n : ℕ) : evalH (checkNatQ n) = natOrd n := bg_checkNat fg_base n

private lemma vmod_upair {x y : ZFSet.{0}} (hx : x ∈ Vmod) (hy : y ∈ Vmod) :
    ({x, y} : ZFSet.{0}) ∈ Vmod := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨upairQ a b, ch_upairQ ha hb, evalH_upairQ ha hb⟩

private lemma vmod_pair {x y : ZFSet.{0}} (hx : x ∈ Vmod) (hy : y ∈ Vmod) :
    ZFSet.pair x y ∈ Vmod :=
  vmod_upair (ZFSet.pair_eq_singleton x ▸ vmod_upair hx hx) (vmod_upair hx hy)

private lemma evalH_omegaQ : evalH omegaQ = natOmega := by
  ext z
  rw [mem_evalH_iff, natOmega, omegaQ]
  simp only [ZFSet.mem_range]
  exact ⟨fun ⟨_, _, _, _, ⟨n, he⟩, e⟩ =>
      ⟨n, (e.trans (by rw [(ZFSet.pair_inj.mp he.symm).1]; exact evalH_checkNatQ n)).symm⟩,
    fun ⟨n, e⟩ => ⟨checkNatQ n, ch_checkNatQ n, oneQ, hfil_filter.1, ⟨n, rfl⟩,
      e.symm.trans (evalH_checkNatQ n).symm⟩⟩

private lemma vmod_sep {n : ℕ} (φ : Formula (n + 1)) (ρ : Fin n → ZFSet.{0})
    (hρ : ∀ i, ρ i ∈ Vmod) (a : ZFSet.{0}) (ha : a ∈ Vmod) :
    ∃ b ∈ Vmod, ∀ x : ZFSet.{0}, x ∈ b ↔ x ∈ a ∧ Sat Vmod φ (Fin.snoc ρ x) := by
  choose ρ₀ hρ₀C hρ₀eq using hρ
  obtain ⟨α, hαC, rfl⟩ := ha
  have hfn : evalH ∘ ρ₀ = ρ := funext hρ₀eq
  have snoc_eq : ∀ σ, Fin.snoc ρ (evalH σ) = evalH ∘ Fin.snoc ρ₀ σ := fun σ =>
    funext fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [← hfn]
  have snoc_C : ∀ {σ : ZFSet.{0}}, σ ∈ CH → ∀ i : Fin (n + 1),
      (Fin.snoc ρ₀ σ : Fin (n + 1) → ZFSet.{0}) i ∈ CH := fun hσ => snoc_mem_set hρ₀C hσ
  refine ⟨evalH (hsSep φ ρ₀ α), ⟨hsSep φ ρ₀ α, ch_hsSep φ hρ₀C hαC, rfl⟩, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨σ, hσC, q, hqH, hm, rfl⟩ := (mem_evalH_iff _ x).mp hx
    obtain ⟨_, hfm, hf⟩ := pair_mem_hsSep_iff.mp hm
    refine ⟨(h_mem hσC hαC).mpr ⟨q, hqH, hfm⟩, ?_⟩
    rw [snoc_eq σ]; exact (h_sat φ (snoc_C hσC)).mpr ⟨q, hqH, hf⟩
  · rintro ⟨hxa, hsat⟩
    obtain ⟨σ, hσC, qa, hqaH, hσm, rfl⟩ := (mem_evalH_iff α x).mp hxa
    rw [snoc_eq σ] at hsat
    obtain ⟨q₁, hq₁H, hf⟩ := (h_sat φ (snoc_C hσC)).mp hsat
    obtain ⟨q, hqH, hqa, hq₁⟩ := hfil_filter.2.2 hqaH hq₁H
    exact (mem_evalC_iff posetQ CH Hfil _ _).mpr ⟨σ, hσC, q, hqH,
      pair_mem_hsSep_iff.mpr ⟨mem_domQ_iff.mpr ⟨qa, hσm⟩,
        fMem_of_pair hσm hqa, Force_mono hq₁ hf⟩, rfl⟩

private def mapVar : {m k : ℕ} → (Fin m → Fin k) → Formula m → Formula k
  | _, _, f, .mem i j => .mem (f i) (f j)
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, _, .bot => .bot
  | _, _, f, .imp φ₁ φ₂ => .imp (mapVar f φ₁) (mapVar f φ₂)
  | _, _, f, .all φ₁ =>
      .all (mapVar (Fin.lastCases (Fin.last _) (fun i => (f i).castSucc)) φ₁)

private lemma sat_mapVar {U : Set ZFSet.{0}} :
    ∀ {m k : ℕ} (f : Fin m → Fin k) (θ : Formula m) (η : Fin k → ZFSet.{0}),
      Sat U (mapVar f θ) η ↔ Sat U θ (η ∘ f)
  | _, _, _, .mem _ _, _ => Iff.rfl
  | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, _, .bot, _ => Iff.rfl
  | _, _, f, .imp θ₁ θ₂, η => imp_congr (sat_mapVar f θ₁ η) (sat_mapVar f θ₂ η)
  | _, k, f, .all θ₁, η => forall₂_congr fun z _ =>
      (sat_mapVar _ θ₁ _).trans <| by
        have : (Fin.snoc η z ∘ Fin.lastCases (Fin.last k) (fun i => (f i).castSucc)) =
            Fin.snoc (η ∘ f) z :=
          funext fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        rw [this]

private lemma modelsZF_of_trans_ops {U : Set ZFSet.{0}} (htr : IsTransitiveModel U)
    (hemp : (∅ : ZFSet.{0}) ∈ U)
    (hup : ∀ x ∈ U, ∀ y ∈ U, ({x, y} : ZFSet.{0}) ∈ U)
    (hun : ∀ x ∈ U, ZFSet.sUnion x ∈ U)
    (hpow : ∀ x ∈ U, ∃ p ∈ U, ∀ z ∈ U, z ⊆ x → z ∈ p)
    (hom : natOmega ∈ U)
    (hsep : ∀ (n : ℕ) (φ : Formula (n + 1)) (ρ : Fin n → ZFSet.{0}),
      (∀ i, ρ i ∈ U) → ∀ a ∈ U,
      ∃ b ∈ U, ∀ x : ZFSet.{0}, x ∈ b ↔ x ∈ a ∧ Sat U φ (Fin.snoc ρ x))
    (hrepl_bound : ∀ (n : ℕ) (φ : Formula (n + 2)) (ρ : Fin n → ZFSet.{0}),
      (∀ i, ρ i ∈ U) → ∀ a ∈ U,
      ∃ B ∈ U, ∀ x ∈ a, (∃ y ∈ U, Sat U φ (Fin.snoc (Fin.snoc ρ x) y)) →
        ∃ y ∈ B, Sat U φ (Fin.snoc (Fin.snoc ρ x) y)) :
    ModelsZF U := by
  refine ⟨?_, ⟨∅, hemp, fun _ _ => ZFSet.notMem_empty _⟩,
    fun x hx y hy => ⟨{x, y}, hup x hx y hy, fun _ _ => ZFSet.mem_pair⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    ext z; exact ⟨fun hz => (h z (htr hx hz)).mp hz, fun hz => (h z (htr hy hz)).mpr hz⟩
  · refine fun x hx => ⟨ZFSet.sUnion x, hun x hx, fun z _ => ?_⟩
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨w, hw, hz⟩ => ⟨w, htr hx hw, hw, hz⟩, fun ⟨w, _, hw, hz⟩ => ⟨w, hw, hz⟩⟩
  · intro x hx
    obtain ⟨p₀, hp₀U, hp₀⟩ := hpow x hx
    let subF : Formula 2 := .all (.imp (.mem 2 1) (.mem 2 0))
    obtain ⟨p, hpU, hp⟩ := hsep 1 subF ![x] (Fin.forall_fin_one.mpr hx) p₀ hp₀U
    refine ⟨p, hpU, fun z hz => ?_⟩
    rw [hp z]
    have hsat : Sat U subF (Fin.snoc ![x] z) ↔ ∀ w ∈ U, w ∈ z → w ∈ x := by simp [subF, Sat]
    rw [hsat]
    exact ⟨fun h => h.2, fun h => ⟨hp₀ z hz fun w hw => h w (htr hz hw) hw, h⟩⟩
  · refine ⟨natOmega, hom, ⟨∅, hemp, fun _ _ => ZFSet.notMem_empty _,
      ZFSet.mem_range.mpr ⟨0, rfl⟩⟩, fun x _ hx => ?_⟩
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hx
    have hm : natOrd (n + 1) ∈ natOmega := ZFSet.mem_range_self (n + 1)
    exact ⟨natOrd (n + 1), htr hom hm, fun _ _ => by simp [natOrd, or_comm], hm⟩
  · intro x hx ⟨y₀, _, hy₀⟩
    obtain ⟨y, hyx, hmin⟩ := ZFSet.mem_wf.has_min (x : Set ZFSet.{0}) ⟨y₀, hy₀⟩
    exact ⟨y, htr hx hyx, hyx, fun ⟨z, _, hzy, hzx⟩ => hmin z hzx hzy⟩
  · intro n φ ρ hρ a ha
    obtain ⟨b, hbU, hb⟩ := hsep n φ ρ hρ a ha
    exact ⟨b, hbU, fun x _ => hb x⟩
  · intro n φ ρ hρ a ha huniq
    obtain ⟨B, hBU, hB⟩ := hrepl_bound n φ ρ hρ a ha
    let reidx : Fin (n + 2) → Fin (n + 3) :=
      Fin.lastCases (Fin.last (n + 1)).castSucc
        (Fin.lastCases (Fin.last (n + 2)) (fun i => i.castSucc.castSucc.castSucc))
    let ψ : Formula (n + 2) :=
      fEx (fAnd (.mem (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc) (mapVar reidx φ))
    have hρa : ∀ i : Fin (n + 1), (Fin.snoc ρ a : Fin (n + 1) → ZFSet.{0}) i ∈ U :=
      snoc_mem_set hρ ha
    obtain ⟨b, hbU, hb⟩ := hsep (n + 1) ψ (Fin.snoc ρ a) hρa B hBU
    refine ⟨b, hbU, fun y hy => ?_⟩
    rw [hb y]
    have hψ : Sat U ψ (Fin.snoc (Fin.snoc ρ a) y) ↔
        ∃ x ∈ U, x ∈ a ∧ Sat U φ (Fin.snoc (Fin.snoc ρ x) y) := by
      simp only [ψ, sat_fEx, sat_fAnd, Sat, sat_mapVar, Fin.snoc_last, Fin.snoc_castSucc]
      refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => ?_
      have : (Fin.snoc (Fin.snoc (Fin.snoc ρ a) y) x ∘ reidx) = Fin.snoc (Fin.snoc ρ x) y :=
        funext fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [reidx]
          · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [reidx]
      rw [this]
    rw [hψ]
    refine ⟨fun h => h.2, fun ⟨x, hxU, hxa, hsat⟩ => ⟨?_, x, hxU, hxa, hsat⟩⟩
    obtain ⟨y', hy'B, hsat'⟩ := hB x hxa ⟨y, hy, hsat⟩
    rwa [huniq x hxU hxa y hy y' (htr hBU hy'B) hsat hsat']

private lemma vmod_modelsZF : ModelsZF Vmod := by
  refine modelsZF_of_trans_ops vmod_trans
    ⟨∅, ch_empty, evalH_empty⟩ (fun _ a _ b => vmod_upair a b) ?_ ?_
    ⟨omegaQ, ch_omegaQ, evalH_omegaQ⟩ (fun _ => vmod_sep) ?_
  · rintro _ ⟨τ, hτC, rfl⟩
    have heq : evalH (unionQ τ) = ZFSet.sUnion (evalH τ) := by
      ext y
      rw [mem_evalH_iff, ZFSet.mem_sUnion]
      constructor
      · rintro ⟨σ, hσC, q, hqH, hm, rfl⟩
        obtain ⟨w, q₁, q₂, hw, hσ, h1, h2⟩ := pair_mem_unionQ_iff.mp hm
        obtain ⟨k, hτk, hσk⟩ := ch_pair2 hτC hσC
        obtain ⟨w₀, hw₀C, hw₀, hσ₀⟩ := ch_choose_mem 21
          ⟨(⟨τ, hτk⟩, ⟨σ, hσk⟩, q₁, q₂), rfl⟩ ⟨w, isHS_child (ch_isHS τ hτC) hw, hw, hσ⟩
        exact ⟨evalH w₀,
          (mem_evalH_iff _ _).mpr ⟨w₀, hw₀C, q₁, hfil_filter.2.1 hqH h1, hw₀, rfl⟩,
          (mem_evalH_iff _ _).mpr ⟨σ, hσC, q₂, hfil_filter.2.1 hqH h2, hσ₀, rfl⟩⟩
      · rintro ⟨u, hu, hyu⟩
        obtain ⟨w, _, q₁, hq₁H, hw, rfl⟩ := (mem_evalH_iff _ _).mp hu
        obtain ⟨σ, hσC, q₂, hq₂H, hσ, rfl⟩ := (mem_evalH_iff _ _).mp hyu
        obtain ⟨q, hqH, h1, h2⟩ := hfil_filter.2.2 hq₁H hq₂H
        exact ⟨σ, hσC, q, hqH, pair_mem_unionQ_iff.mpr ⟨w, q₁, q₂, hw, hσ, h1, h2⟩, rfl⟩
    exact ⟨unionQ τ, ch_unionQ hτC, heq⟩
  · rintro _ ⟨α, hαC, rfl⟩
    refine ⟨evalH (hsPow α), ⟨hsPow α, ch_hsPow hαC, rfl⟩, ?_⟩
    rintro _ ⟨γ, hγC, rfl⟩ hsub
    let β := hsSep (.mem 1 0) ![γ] α
    have hβC : β ∈ CH := ch_hsSep (.mem 1 0) (Fin.forall_fin_one.mpr hγC) hαC
    have hβsub : β ⊆ ZFSet.prod (domQ α) (ZFSet.range posetQ.enc) := by
      intro z hz; obtain ⟨σ, hσ, e, he, rfl, _⟩ := ZFSet.mem_pairSep.mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨hσ, he⟩
    have hβeq : evalH β = evalH γ := by
      ext x
      constructor
      · intro hx
        obtain ⟨σ, hσC, q, hqH, hm, rfl⟩ := (mem_evalC_iff posetQ CH Hfil β x).mp hx
        exact (h_mem hσC hγC).mpr ⟨q, hqH,
          by simpa [ForceHS, Force] using (pair_mem_hsSep_iff.mp hm).2.2⟩
      · intro hx
        obtain ⟨σ, hσC, qa, hqaH, hσm, rfl⟩ :=
          (mem_evalC_iff posetQ CH Hfil α x).mp (hsub hx)
        obtain ⟨q₁, hq₁H, hfm⟩ := (h_mem hσC hγC).mp hx
        obtain ⟨q, hqH, hqa, hq₁⟩ := hfil_filter.2.2 hqaH hq₁H
        exact (mem_evalC_iff posetQ CH Hfil β _).mpr ⟨σ, hσC, q, hqH,
          pair_mem_hsSep_iff.mpr ⟨mem_domQ_iff.mpr ⟨qa, hσm⟩, fMem_of_pair hσm hqa,
            by simpa [ForceHS, Force] using fMem_mono hq₁ hfm⟩, rfl⟩
    rw [← hβeq]
    exact (mem_evalC_iff posetQ CH Hfil (hsPow α) _).mpr
      ⟨β, hβC, oneQ, hfil_filter.1, pair_mem_hsPow_iff.mpr ⟨rfl, hβsub, ch_isHS β hβC⟩, rfl⟩
  · rintro n φ ρ hρ _ ⟨α, hαC, rfl⟩
    choose ρ₀ hρ₀C hρ₀eq using hρ
    have hfn : evalH ∘ ρ₀ = ρ := funext hρ₀eq
    refine ⟨evalH (hsRepl φ ρ₀ α), ⟨hsRepl φ ρ₀ α, ch_hsRepl φ hρ₀C hαC, rfl⟩, ?_⟩
    rintro x hxa ⟨_, ⟨ν₀, hν₀C, rfl⟩, hsat⟩
    obtain ⟨σ, hσC, qa, _, hσm, rfl⟩ := (mem_evalH_iff α x).mp hxa
    have hsnoc : ∀ ν, Fin.snoc (Fin.snoc ρ (evalH σ)) (evalH ν) =
        evalH ∘ Fin.snoc (Fin.snoc ρ₀ σ) ν := fun ν =>
      funext fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [← hfn]
    have hsnocC : ∀ {ν : ZFSet.{0}}, ν ∈ CH → ∀ i : Fin (n + 2),
        (Fin.snoc (Fin.snoc ρ₀ σ) ν : Fin (n + 2) → ZFSet.{0}) i ∈ CH := fun hν i => by
      exact snoc_mem_set (snoc_mem_set hρ₀C hσC) hν i
    rw [hsnoc ν₀] at hsat
    obtain ⟨q, hqH, hf⟩ := (h_sat φ (hsnocC hν₀C)).mp hsat
    have hex := exists_lt_hsReplRank φ ρ₀ α (mem_domQ_iff.mpr ⟨qa, hσm⟩) q
      ⟨ν₀, ch_isHS ν₀ hν₀C, hf⟩
    obtain ⟨k, hρk, hαk, hσk⟩ := ch_fin_and2 hρ₀C hαC hσC
    obtain ⟨ν, hνC, hrν, hfν⟩ := ch_choose_mem 30
      (Set.mem_iUnion.mpr ⟨n, ⟨(φ, fun i => ⟨ρ₀ i, hρk i⟩,
        ⟨α, hαk⟩, ⟨σ, hσk⟩, q), rfl⟩⟩) hex
    refine ⟨evalH ν, (mem_evalC_iff posetQ CH Hfil _ _).mpr
      ⟨ν, hνC, oneQ, hfil_filter.1, pair_mem_hsRepl_iff.mpr ⟨rfl, hrν, ch_isHS ν hνC⟩, rfl⟩, ?_⟩
    rw [hsnoc ν]; exact (h_sat φ (hsnocC hνC)).mpr ⟨q, hqH, hfν⟩

private lemma isOmegaIn_natOmega {U : Set ZFSet.{0}} (hom : natOmega ∈ U) :
    IsOmegaIn U natOmega := by
  refine ⟨hom, ⟨ZFSet.mem_range.mpr ⟨0, rfl⟩, fun x hx => ?_⟩, fun a _ ⟨h0, hs⟩ z hz => ?_⟩
  · obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hx; exact ZFSet.mem_range_self (n + 1)
  · obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
    induction n with
    | zero => exact h0
    | succ _ ih => exact hs _ (ih (ZFSet.mem_range_self _))

private lemma isOmegaIn_eq {U : Set ZFSet.{0}} (hom : natOmega ∈ U) {w : ZFSet.{0}}
    (hw : IsOmegaIn U w) : w = natOmega :=
  ZFSet.ext fun _ => ⟨fun h => hw.2.2 natOmega hom (isOmegaIn_natOmega hom).2.1 h,
    fun h => (isOmegaIn_natOmega hom).2.2 w hw.1 hw.2.1 h⟩

private noncomputable def aElem (r : ℚ) : ZFSet.{0} := evalH (cohenQ r)
private noncomputable def Aset : ZFSet.{0} := evalH setAQ
private noncomputable def Pset : ZFSet.{0} := evalH posetAQ
private noncomputable def leSet : ZFSet.{0} := evalH leAQ
private noncomputable def iotaH (p : CondP) : ZFSet.{0} := evalH (iotaQ p)
private noncomputable def Gfil : Set ZFSet.{0} := iotaH '' G0fil

private lemma aElem_injective : Function.Injective aElem := bg_cohen_inj fg_base
private lemma iotaH_injective : Function.Injective iotaH := bg_iota_inj fg_base
private lemma iotaH_eq (p : CondP) :
    iotaH p = ZFSet.pair (evalH (finAQ p.1.1)) (evalH (finAQ p.1.2)) :=
  evalH_pairQ (ch_finAQ p.1.1) (ch_finAQ p.1.2)
private lemma mem_Gfil_iotaH (p : CondP) : iotaH p ∈ Gfil ↔ p ∈ G0fil :=
  ⟨fun ⟨_, hp', he⟩ => iotaH_injective he ▸ hp', fun hp => ⟨p, hp, rfl⟩⟩

private lemma mem_Aset_iff (x : ZFSet.{0}) : x ∈ Aset ↔ ∃ r : ℚ, x = aElem r := by
  rw [Aset, mem_evalH_iff, setAQ]; simp only [ZFSet.mem_range, aElem]
  exact ⟨fun ⟨_, _, _, _, ⟨r, he⟩, e⟩ => ⟨r, e.trans (by rw [(ZFSet.pair_inj.mp he.symm).1])⟩,
    fun ⟨r, e⟩ => ⟨cohenQ r, ch_cohenQ r, oneQ, hfil_filter.1, ⟨r, rfl⟩, e⟩⟩

private lemma Aset_mem_V : Aset ∈ Vmod := ⟨setAQ, ch_setAQ, rfl⟩

private lemma Aset_linearlyOrderable : IsLinearlyOrderableIn Vmod Aset := by
  have hord : ∀ z, z ∈ evalH orderAQ ↔
      ∃ r₁ r₂ : ℚ, r₁ < r₂ ∧ z = ZFSet.pair (aElem r₁) (aElem r₂) := fun z => by
    rw [mem_evalH_iff, orderAQ]; simp only [ZFSet.mem_range]
    constructor
    · rintro ⟨_, _, _, _, ⟨⟨⟨r₁, r₂⟩, hlt⟩, he⟩, rfl⟩
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he.symm
      exact ⟨r₁, r₂, hlt, evalH_pairQ (ch_cohenQ r₁) (ch_cohenQ r₂)⟩
    · rintro ⟨r₁, r₂, hlt, rfl⟩
      exact ⟨pairQ (cohenQ r₁) (cohenQ r₂), ch_pairQ (ch_cohenQ r₁) (ch_cohenQ r₂),
        oneQ, hfil_filter.1, ⟨⟨(r₁, r₂), hlt⟩, rfl⟩,
        (evalH_pairQ (ch_cohenQ r₁) (ch_cohenQ r₂)).symm⟩
  refine ⟨evalH orderAQ, ⟨orderAQ, ch_orderAQ, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨r₁, r₂, _, rfl⟩ := (hord z).mp hz
    exact ⟨aElem r₁, (mem_Aset_iff _).mpr ⟨r₁, rfl⟩,
      aElem r₂, (mem_Aset_iff _).mpr ⟨r₂, rfl⟩, rfl⟩
  · intro x _ hxx
    obtain ⟨r₁, r₂, hlt, he⟩ := (hord _).mp hxx
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp he
    exact hlt.ne (aElem_injective (h1.symm.trans h2))
  · intro x _ y _ z _ hxy hyz
    obtain ⟨r₁, r₂, h12, e1⟩ := (hord _).mp hxy
    obtain ⟨r₂', r₃, h23, e2⟩ := (hord _).mp hyz
    obtain ⟨rfl, hy1⟩ := ZFSet.pair_inj.mp e1
    obtain ⟨hy2, rfl⟩ := ZFSet.pair_inj.mp e2
    obtain rfl := aElem_injective (hy1.symm.trans hy2)
    exact (hord _).mpr ⟨r₁, r₃, h12.trans h23, rfl⟩
  · intro x hx y hy
    obtain ⟨r₁, rfl⟩ := (mem_Aset_iff x).mp hx
    obtain ⟨r₂, rfl⟩ := (mem_Aset_iff y).mp hy
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact Or.inr (Or.inl ((hord _).mpr ⟨r₁, r₂, hlt, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((hord _).mpr ⟨r₂, r₁, hgt, rfl⟩))

private lemma mem_evalH_finAQ (B : Finset ℚ) (x : ZFSet.{0}) :
    x ∈ evalH (finAQ B) ↔ ∃ r ∈ B, x = aElem r := by
  rw [mem_evalH_iff, finAQ]; simp only [ZFSet.mem_range, aElem]
  exact ⟨fun ⟨_, _, _, _, ⟨⟨r, hr⟩, he⟩, e⟩ =>
      ⟨r, hr, e.trans (by rw [(ZFSet.pair_inj.mp he.symm).1])⟩,
    fun ⟨r, hr, e⟩ => ⟨cohenQ r, ch_cohenQ r, oneQ, hfil_filter.1, ⟨⟨r, hr⟩, rfl⟩, e⟩⟩

private lemma isFiniteIn_V_iff_finAQ {X : ZFSet.{0}} (hXA : X ⊆ Aset) :
    IsFiniteIn Vmod X ↔ ∃ B : Finset ℚ, X = evalH (finAQ B) := by
  have hom : natOmega ∈ Vmod := ⟨omegaQ, ch_omegaQ, evalH_omegaQ⟩
  constructor
  · rintro ⟨w, hw, n₀, hn₀, f, _, ⟨_, htot, hsv⟩, _, hsurj⟩
    rw [isOmegaIn_eq hom hw] at hn₀
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hn₀
    choose g hg using fun i : Fin n =>
      htot (natOrd i.val) (mem_natOrd_iff.mpr ⟨i.val, i.isLt, rfl⟩)
    choose r hr using fun i : Fin n => (mem_Aset_iff (g i)).mp (hXA (hg i).1)
    refine ⟨Finset.univ.image r, ?_⟩
    ext x; rw [mem_evalH_finAQ]
    constructor
    · intro hx
      obtain ⟨u, hu, hux⟩ := hsurj x hx
      obtain ⟨k, hk, rfl⟩ := mem_natOrd_iff.mp hu
      let ik : Fin n := ⟨k, hk⟩
      exact ⟨r ik, Finset.mem_image_of_mem r (Finset.mem_univ ik),
        (hsv _ _ _ hux (hg ik).2).trans (hr ik)⟩
    · rintro ⟨_, hq, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      rw [← hr i]; exact (hg i).1
  · rintro ⟨B, rfl⟩
    let l : List ℚ := B.sort (· ≤ ·)
    have hnd : l.Nodup := B.sort_nodup (· ≤ ·)
    have hmf : ∀ z, z ∈ evalH (finBijQ B) ↔
        ∃ i : Fin l.length, z = ZFSet.pair (natOrd i.val) (aElem (l.get i)) := fun z => by
      rw [mem_evalH_iff, finBijQ]; simp only [ZFSet.mem_range]
      constructor
      · rintro ⟨_, _, _, _, ⟨i, he⟩, rfl⟩
        obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he.symm
        exact ⟨i, (evalH_pairQ (ch_checkNatQ i.val) (ch_cohenQ (l.get i))).trans
          (by rw [evalH_checkNatQ]; rfl)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨pairQ (checkNatQ i.val) (cohenQ (l.get i)),
          ch_pairQ (ch_checkNatQ i.val) (ch_cohenQ (l.get i)), oneQ, hfil_filter.1,
          ⟨i, rfl⟩, by rw [evalH_pairQ (ch_checkNatQ _) (ch_cohenQ _), evalH_checkNatQ]; rfl⟩
    refine ⟨natOmega, isOmegaIn_natOmega hom, natOrd l.length, ZFSet.mem_range_self _,
      evalH (finBijQ B), ⟨finBijQ B, ch_finBijQ B, rfl⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro z hz; obtain ⟨i, rfl⟩ := (hmf z).mp hz
      exact ⟨natOrd i.val, mem_natOrd_iff.mpr ⟨i.val, i.isLt, rfl⟩,
        aElem (l.get i), (mem_evalH_finAQ B _).mpr
          ⟨l.get i, (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l i), rfl⟩, rfl⟩
    · intro u hu; obtain ⟨k, hk, rfl⟩ := mem_natOrd_iff.mp hu
      let i : Fin l.length := ⟨k, hk⟩
      exact ⟨aElem (l.get i), (mem_evalH_finAQ B _).mpr
        ⟨l.get i, (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l i), rfl⟩, (hmf _).mpr ⟨i, rfl⟩⟩
    · intro _ _ _ h1 h2
      obtain ⟨i₁, e₁⟩ := (hmf _).mp h1; obtain ⟨i₂, e₂⟩ := (hmf _).mp h2
      obtain ⟨hu₁, rfl⟩ := ZFSet.pair_inj.mp e₁; obtain ⟨hu₂, rfl⟩ := ZFSet.pair_inj.mp e₂
      rw [show i₁ = i₂ from Fin.ext (natOrd_injective (hu₁.symm.trans hu₂))]
    · intro _ _ _ h1 h2
      obtain ⟨i₁, e₁⟩ := (hmf _).mp h1; obtain ⟨i₂, e₂⟩ := (hmf _).mp h2
      obtain ⟨rfl, hy₁⟩ := ZFSet.pair_inj.mp e₁; obtain ⟨rfl, hy₂⟩ := ZFSet.pair_inj.mp e₂
      rw [show i₁ = i₂ from hnd.get_inj_iff.mp (aElem_injective (hy₁.symm.trans hy₂))]
    · intro y hy
      obtain ⟨r, hr, rfl⟩ := (mem_evalH_finAQ B y).mp hy
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hr)
      exact ⟨natOrd i.val, mem_natOrd_iff.mpr ⟨i.val, i.isLt, rfl⟩, (hmf _).mpr ⟨i, rfl⟩⟩

private lemma mem_Pset_iff (z : ZFSet.{0}) : z ∈ Pset ↔ ∃ p : CondP, z = iotaH p := by
  rw [Pset, mem_evalH_iff, posetAQ]; simp only [ZFSet.mem_range, iotaH]
  exact ⟨fun ⟨_, _, _, _, ⟨p, he⟩, e⟩ => ⟨p, e.trans (by rw [(ZFSet.pair_inj.mp he.symm).1])⟩,
    fun ⟨p, e⟩ => ⟨iotaQ p, ch_iotaQ p, oneQ, hfil_filter.1, ⟨p, rfl⟩, e⟩⟩

private lemma mem_leSet_iff (z : ZFSet.{0}) :
    z ∈ leSet ↔ ∃ p₁ p₂ : CondP, leP p₁ p₂ ∧ z = ZFSet.pair (iotaH p₁) (iotaH p₂) := by
  rw [leSet, mem_evalH_iff, leAQ]; simp only [ZFSet.mem_range, iotaH]
  constructor
  · rintro ⟨_, _, _, _, ⟨⟨⟨p₁, p₂⟩, hle⟩, he⟩, rfl⟩
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he.symm
    exact ⟨p₁, p₂, hle, evalH_pairQ (ch_iotaQ p₁) (ch_iotaQ p₂)⟩
  · rintro ⟨p₁, p₂, hle, rfl⟩
    exact ⟨pairQ (iotaQ p₁) (iotaQ p₂), ch_pairQ (ch_iotaQ p₁) (ch_iotaQ p₂),
      oneQ, hfil_filter.1, ⟨⟨(p₁, p₂), hle⟩, rfl⟩,
      (evalH_pairQ (ch_iotaQ p₁) (ch_iotaQ p₂)).symm⟩

private lemma pair_mem_leSet_iff (p₁ p₂ : CondP) :
    ZFSet.pair (iotaH p₁) (iotaH p₂) ∈ leSet ↔ leP p₁ p₂ := by
  rw [mem_leSet_iff]
  refine ⟨fun ⟨_, _, hle, he⟩ => ?_, fun hle => ⟨p₁, p₂, hle, rfl⟩⟩
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp he
  rwa [iotaH_injective h1, iotaH_injective h2]

private lemma isDisjointFinPairForcing_V :
    IsDisjointFinPairForcing Vmod Aset Pset leSet := by
  have hfA : ∀ B : Finset ℚ, evalH (finAQ B) ⊆ Aset := fun B x hx => by
    obtain ⟨r, _, rfl⟩ := (mem_evalH_finAQ B x).mp hx; exact (mem_Aset_iff _).mpr ⟨r, rfl⟩
  have hfsub : ∀ B₁ B₂ : Finset ℚ, evalH (finAQ B₁) ⊆ evalH (finAQ B₂) ↔ B₁ ⊆ B₂ :=
    fun B₁ B₂ =>
      ⟨fun h r hr => by
        obtain ⟨r', hr', he⟩ :=
          (mem_evalH_finAQ B₂ _).mp (h ((mem_evalH_finAQ B₁ _).mpr ⟨r, hr, rfl⟩))
        rwa [aElem_injective he],
       fun h x hx => by
        obtain ⟨r, hr, rfl⟩ := (mem_evalH_finAQ B₁ x).mp hx
        exact (mem_evalH_finAQ B₂ _).mpr ⟨r, h hr, rfl⟩⟩
  refine ⟨⟨posetAQ, ch_posetAQ, rfl⟩, ⟨leAQ, ch_leAQ, rfl⟩, fun z => ?_, fun z => ?_⟩
  · rw [mem_Pset_iff]
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨_, ⟨finAQ p.1.1, ch_finAQ _, rfl⟩, _, ⟨finAQ p.1.2, ch_finAQ _, rfl⟩,
        hfA p.1.1, hfA p.1.2,
        (isFiniteIn_V_iff_finAQ (hfA p.1.1)).mpr ⟨p.1.1, rfl⟩,
        (isFiniteIn_V_iff_finAQ (hfA p.1.2)).mpr ⟨p.1.2, rfl⟩, ?_, iotaH_eq p⟩
      rintro x ⟨hB, hC⟩
      obtain ⟨r₁, hr₁, rfl⟩ := (mem_evalH_finAQ p.1.1 x).mp hB
      obtain ⟨r₂, hr₂, he⟩ := (mem_evalH_finAQ p.1.2 _).mp hC
      exact Finset.disjoint_left.mp p.2 hr₁ (aElem_injective he ▸ hr₂)
    · rintro ⟨B, _, C, _, hBA, hCA, hBf, hCf, hdisj, rfl⟩
      obtain ⟨b, rfl⟩ := (isFiniteIn_V_iff_finAQ hBA).mp hBf
      obtain ⟨c, rfl⟩ := (isFiniteIn_V_iff_finAQ hCA).mp hCf
      have hbc : Disjoint b c := Finset.disjoint_left.mpr fun r hrb hrc =>
        hdisj (aElem r) ⟨(mem_evalH_finAQ b _).mpr ⟨r, hrb, rfl⟩,
          (mem_evalH_finAQ c _).mpr ⟨r, hrc, rfl⟩⟩
      exact ⟨⟨(b, c), hbc⟩, (iotaH_eq ⟨(b, c), hbc⟩).symm⟩
  · rw [mem_leSet_iff]
    constructor
    · rintro ⟨p₁, p₂, ⟨h1, h2⟩, rfl⟩
      exact ⟨_, ⟨finAQ p₁.1.1, ch_finAQ _, rfl⟩, _, ⟨finAQ p₁.1.2, ch_finAQ _, rfl⟩,
        _, ⟨finAQ p₂.1.1, ch_finAQ _, rfl⟩, _, ⟨finAQ p₂.1.2, ch_finAQ _, rfl⟩,
        iotaH_eq p₁ ▸ (mem_Pset_iff _).mpr ⟨p₁, rfl⟩,
        iotaH_eq p₂ ▸ (mem_Pset_iff _).mpr ⟨p₂, rfl⟩,
        (hfsub _ _).mpr h1, (hfsub _ _).mpr h2, by rw [iotaH_eq, iotaH_eq]⟩
    · rintro ⟨B, _, C, _, B', _, C', _, hp₁, hp₂, hBB, hCC, rfl⟩
      obtain ⟨p₁, he₁⟩ := (mem_Pset_iff _).mp hp₁
      obtain ⟨p₂, he₂⟩ := (mem_Pset_iff _).mp hp₂
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (he₁.trans (iotaH_eq p₁))
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (he₂.trans (iotaH_eq p₂))
      exact ⟨p₁, p₂, ⟨(hfsub _ _).mp hBB, (hfsub _ _).mp hCC⟩, by rw [iotaH_eq, iotaH_eq]⟩

private lemma isGenericFilter_G : IsGenericFilter Vmod Pset leSet Gfil := by
  refine ⟨fun _ ⟨p, _, e⟩ => e ▸ (mem_Pset_iff _).mpr ⟨p, rfl⟩,
    ⟨iotaH oneP, oneP, g0_one, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p₁, hp₁, rfl⟩ _ hq hle
    obtain ⟨p₂, rfl⟩ := (mem_Pset_iff _).mp hq
    exact ⟨p₂, g0_up hp₁ ((pair_mem_leSet_iff p₁ p₂).mp hle), rfl⟩
  · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    obtain ⟨p₃, hp₃, h1, h2⟩ := g0_dir hp₁ hp₂
    exact ⟨iotaH p₃, ⟨p₃, hp₃, rfl⟩,
      (pair_mem_leSet_iff p₃ p₁).mpr h1, (pair_mem_leSet_iff p₃ p₂).mpr h2⟩
  · rintro _ ⟨δ, hδC, rfl⟩ _ hdense
    have hsat : Sat Vmod denseInPosetForm (evalH ∘ ![posetAQ, leAQ, δ]) := by
      intro p hpV hpP
      obtain ⟨d, hdD, hdle⟩ := hdense p hpP
      have hdV : d ∈ Vmod := vmod_trans ⟨δ, hδC, rfl⟩ hdD
      have hzV : ZFSet.pair d p ∈ Vmod := vmod_pair hdV hpV
      rw [sat_fEx]; refine ⟨d, hdV, ?_⟩
      rw [sat_fAnd]; refine ⟨hdD, ?_⟩
      rw [sat_fEx]; refine ⟨ZFSet.pair d p, hzV, ?_⟩
      rw [sat_fAnd]; refine ⟨?_, hdle⟩
      exact (sat_isPairForm vmod_trans (fun _ a _ b => vmod_upair a b) hdV hpV hzV).mpr rfl
    have hρ : ∀ i : Fin 3, (![posetAQ, leAQ, δ] : Fin 3 → ZFSet.{0}) i ∈ CH := fun i => by
      fin_cases i; exact ch_posetAQ; exact ch_leAQ; exact hδC
    obtain ⟨q₀, hq₀H, hf⟩ := (h_sat denseInPosetForm hρ).mp hsat
    obtain ⟨⟨q, p⟩, hqp, hgd⟩ := fg_meets _
      (Or.inl (Or.inl (Or.inr ⟨δ, hδC, q₀, hf, rfl⟩)))
    have hqH : q ∈ Hfil := ⟨(q, p), hqp, rfl⟩
    have hpG : p ∈ G0fil := ⟨(q, p), hqp, rfl⟩
    rcases hgd with ⟨_, hfm⟩ | hnc
    · exact ⟨iotaH p, (h_mem (ch_iotaQ p) hδC).mpr ⟨q, hqH, hfm⟩, p, hpG, rfl⟩
    · obtain ⟨w, _, h1, h2⟩ := hfil_filter.2.2 hqH hq₀H
      exact False.elim (hnc ⟨w, h1, h2⟩)

/-! ### Section 7. Forcing extension `VGmod = evalProd '' (flat '' CH)` and `VGmod ⊨ ZF` -/

private noncomputable def valG : ZFSet.{0} → ZFSet.{0} := valGOf Gfil

private lemma mem_valG_iff (t y : ZFSet.{0}) :
    y ∈ valG t ↔ ∃ s p : ZFSet.{0}, ZFSet.pair s p ∈ t ∧ p ∈ Gfil ∧ y = valG s :=
  mem_valGOf_iff Gfil t y

private noncomputable def VGmod : Set ZFSet.{0} :=
  {x : ZFSet.{0} | ∃ t ∈ Vmod, IsPName Pset t ∧ x = valG t}

private lemma isForcingExtension_VG : IsForcingExtension Vmod Pset Gfil VGmod :=
  ⟨valG, mem_valG_iff, rfl⟩

private lemma valG_evalH_eq_evalProd {τ : ZFSet.{0}} (hτ : τ ∈ CH) :
    valG (evalH τ) = evalProd (flat τ) :=
  bg_valG_eq_evalProd fg_base hτ

private lemma valG_evalH_checkPQ {τ : ZFSet.{0}} (hτ : τ ∈ CH) :
    valG (evalH (checkPQ τ)) = evalH τ :=
  bg_valG_checkPQ fg_base hτ

private lemma trimQ_spec {τ : ZFSet.{0}} (hτ : τ ∈ CH) :
    IsPName Pset (evalH (trimQ τ)) ∧ valG (evalH (trimQ τ)) = valG (evalH τ) := by
  refine ⟨IsPName.intro _ (fun z hz => ?_) (fun s pv hm => ?_), ?_⟩
  · obtain ⟨wp, hwpC, _, _, hm, rfl⟩ := (mem_evalC_iff posetQ CH Hfil (trimQ τ) z).mp hz
    obtain ⟨σ, _, hσH, qp, _, heq⟩ := (mem_trimQ_iff τ _).mp hm
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
    have htrC : trimQ σ ∈ CH := ch_pairQ_fst (isHS_trimQ hσH).2 hwpC
    exact ⟨evalH (trimQ σ), iotaH qp.2, evalH_pairQ htrC (ch_iotaQ qp.2),
      (mem_Pset_iff _).mpr ⟨qp.2, rfl⟩⟩
  · obtain ⟨wp, hwpC, q, _, hwm, hwe⟩ := (mem_evalC_iff posetQ CH Hfil (trimQ τ) _).mp hm
    obtain ⟨σ, hσd, hσH, qp, hf, heq⟩ := (mem_trimQ_iff τ _).mp hwm
    obtain ⟨rfl, hqe⟩ := ZFSet.pair_inj.mp heq
    obtain rfl := posetQ.enc_inj hqe
    have htrC : trimQ σ ∈ CH := ch_pairQ_fst (isHS_trimQ hσH).2 hwpC
    obtain ⟨k, hτk, htrk⟩ := ch_pair2 hτ htrC
    obtain ⟨σ₀, hσ₀C, hσ₀d, htr₀, _⟩ := ch_choose_mem 23
      ⟨(⟨τ, hτk⟩, ⟨trimQ σ, htrk⟩, qp), rfl⟩ ⟨σ, hσH, hσd, rfl, hf⟩
    have hse : s = evalH (trimQ σ₀) := by
      have h1 : ZFSet.pair s pv = ZFSet.pair (evalH (trimQ σ₀)) (iotaH qp.2) := by
        rw [hwe]; change evalH (pairQ (trimQ σ) (iotaQ qp.2)) = _
        dsimp only at htr₀; rw [← htr₀]; exact evalH_pairQ (ch_trimQ hσ₀C) (ch_iotaQ qp.2)
      exact (ZFSet.pair_inj.mp h1).1
    rw [hse]; exact (trimQ_spec hσ₀C).1
  · ext y; rw [mem_valG_iff, mem_valG_iff]
    constructor
    · rintro ⟨s, pv, hm, hpG, rfl⟩
      obtain ⟨wp, hwpC, q, hqH, hwm, hwe⟩ := (mem_evalC_iff posetQ CH Hfil (trimQ τ) _).mp hm
      obtain ⟨σ, hσd, hσH, qp, hf, heq⟩ := (mem_trimQ_iff τ _).mp hwm
      obtain ⟨rfl, hqe⟩ := ZFSet.pair_inj.mp heq
      obtain rfl := posetQ.enc_inj hqe
      have htrC : trimQ σ ∈ CH := ch_pairQ_fst (isHS_trimQ hσH).2 hwpC
      obtain ⟨k, hτk, htrk⟩ := ch_pair2 hτ htrC
      obtain ⟨σ₀, hσ₀C, hσ₀d, htr₀, hf₀⟩ := ch_choose_mem 23
        ⟨(⟨τ, hτk⟩, ⟨trimQ σ, htrk⟩, qp), rfl⟩ ⟨σ, hσH, hσd, rfl, hf⟩
      have hwe' : ZFSet.pair s pv = ZFSet.pair (evalH (trimQ σ₀)) (iotaH qp.2) := by
        rw [hwe]; change evalH (pairQ (trimQ σ) (iotaQ qp.2)) = _
        dsimp only at htr₀; rw [← htr₀]; exact evalH_pairQ (ch_trimQ hσ₀C) (ch_iotaQ qp.2)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hwe'
      exact ⟨evalH σ₀, iotaH qp.2,
        (bg_pairMem_iff fg_base hσ₀C hτ qp.2).mpr ⟨qp.1, hqH, hf₀⟩, hpG,
        (trimQ_spec hσ₀C).2⟩
    · rintro ⟨s, _, hm, ⟨p, hpG, rfl⟩, rfl⟩
      obtain ⟨σ, hσC, hσd, rfl⟩ := bg_domQ3 hm
      obtain ⟨q, hqH, hf⟩ := (bg_pairMem_iff fg_base hσC hτ p).mp hm
      have hpm : ZFSet.pair (evalH (trimQ σ)) (iotaH p) ∈ evalH (trimQ τ) :=
        (mem_evalC_iff posetQ CH Hfil (trimQ τ) _).mpr
          ⟨pairQ (trimQ σ) (iotaQ p), ch_pairQ (ch_trimQ hσC) (ch_iotaQ p), q, hqH,
            (mem_trimQ_iff τ _).mpr ⟨σ, hσd, ch_isHS σ hσC, (q, p), hf, rfl⟩,
            (evalH_pairQ (ch_trimQ hσC) (ch_iotaQ p)).symm⟩
      exact ⟨evalH (trimQ σ), iotaH p, hpm, ⟨p, hpG, rfl⟩, (trimQ_spec hσC).2.symm⟩
termination_by τ.rank
decreasing_by
  · exact rank_lt_of_mem_domQ3 hσ₀d
  · exact rank_lt_of_mem_domQ3 hσ₀d
  · exact rank_lt_of_mem_domQ3 hσd

private lemma VGmod_eq_evalProd : VGmod = evalProd '' (flat '' CH) := by
  ext x
  constructor
  · rintro ⟨_, ⟨τ, hτC, rfl⟩, _, rfl⟩
    exact ⟨flat τ, ⟨τ, hτC, rfl⟩, (valG_evalH_eq_evalProd hτC).symm⟩
  · rintro ⟨_, ⟨τ, hτC, rfl⟩, rfl⟩
    have ht := trimQ_spec hτC
    exact ⟨evalH (trimQ τ), ⟨trimQ τ, ch_trimQ hτC, rfl⟩, ht.1,
      (valG_evalH_eq_evalProd hτC).symm.trans ht.2.symm⟩

private lemma vg_mem_of_ch {τ : ZFSet.{0}} (hτ : τ ∈ CH) : valG (evalH τ) ∈ VGmod := by
  rw [VGmod_eq_evalProd, valG_evalH_eq_evalProd hτ]; exact ⟨flat τ, ⟨τ, hτ, rfl⟩, rfl⟩

private lemma Vmod_subset_VGmod : Vmod ⊆ VGmod := by
  rintro _ ⟨τ, hτ, rfl⟩
  rw [← valG_evalH_checkPQ hτ]; exact vg_mem_of_ch (ch_checkPQ hτ)

private lemma exists_gset_in_VG : ∃ gset ∈ VGmod, ∀ p : ZFSet.{0}, p ∈ gset ↔ p ∈ Gfil := by
  refine ⟨valG (evalH genSetQ), vg_mem_of_ch ch_genSetQ, fun z => ?_⟩
  rw [mem_valG_iff]
  constructor
  · rintro ⟨s, pv, hm, hpG, rfl⟩
    obtain ⟨_, _, _, _, hgm, hwe⟩ := (mem_evalH_iff genSetQ _).mp hm
    obtain ⟨p, he⟩ := ZFSet.mem_range.mp hgm
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he.symm
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp
      (hwe.trans (evalH_pairQ (ch_checkPQ (ch_iotaQ p)) (ch_iotaQ p)))
    rwa [valG_evalH_checkPQ (ch_iotaQ p)]
  · rintro ⟨p, hpG, rfl⟩
    refine ⟨evalH (checkPQ (iotaQ p)), iotaH p,
      (mem_evalC_iff posetQ CH Hfil genSetQ _).mpr
        ⟨pairQ (checkPQ (iotaQ p)) (iotaQ p),
          ch_pairQ (ch_checkPQ (ch_iotaQ p)) (ch_iotaQ p),
          oneQ, hfil_filter.1, ZFSet.mem_range_self p,
          (evalH_pairQ (ch_checkPQ (ch_iotaQ p)) (ch_iotaQ p)).symm⟩,
      ⟨p, hpG, rfl⟩, (valG_evalH_checkPQ (ch_iotaQ p)).symm⟩

private lemma vgmod_trans : IsTransitiveModel VGmod := by
  rw [VGmod_eq_evalProd]; exact bg_trans_P

private lemma vgmod_upair {x y : ZFSet.{0}} (hx : x ∈ VGmod) (hy : y ∈ VGmod) :
    ({x, y} : ZFSet.{0}) ∈ VGmod := by
  rw [VGmod_eq_evalProd] at hx hy ⊢
  exact bg_upair_P fg_base x hx y hy

private lemma vgmod_sep {n : ℕ} (φ : Formula (n + 1)) (ρ : Fin n → ZFSet.{0})
    (hρ : ∀ i, ρ i ∈ VGmod) (a : ZFSet.{0}) (ha : a ∈ VGmod) :
    ∃ b ∈ VGmod, ∀ x : ZFSet.{0}, x ∈ b ↔ x ∈ a ∧ Sat VGmod φ (Fin.snoc ρ x) := by
  have hρ' : ∀ i, ∃ τ ∈ CH, evalProd (flat τ) = ρ i := fun i => by
    have hi := hρ i; rw [VGmod_eq_evalProd] at hi
    obtain ⟨_, ⟨τ, hτ, rfl⟩, he⟩ := hi; exact ⟨τ, hτ, he⟩
  choose ρ₀ hρ₀C hρ₀eq using hρ'
  rw [VGmod_eq_evalProd] at ha; obtain ⟨_, ⟨α, hαC, rfl⟩, rfl⟩ := ha
  have hfn : evalProd ∘ flat ∘ ρ₀ = ρ := funext hρ₀eq
  have snoc_eq : ∀ σ, Fin.snoc ρ (evalProd (flat σ)) =
      evalProd ∘ flat ∘ Fin.snoc ρ₀ σ := fun σ =>
    funext fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [← hfn]
  have snoc_C : ∀ {σ : ZFSet.{0}}, σ ∈ CH → ∀ i : Fin (n + 1),
      (Fin.snoc ρ₀ σ : Fin (n + 1) → ZFSet.{0}) i ∈ CH := fun hσ => snoc_mem_set hρ₀C hσ
  refine ⟨valG (evalH (vgSep φ ρ₀ α)), vg_mem_of_ch (ch_vgSep φ hρ₀C hαC), fun x => ?_⟩
  rw [mem_valG_iff]
  constructor
  · rintro ⟨s, pv, hm, hpG, rfl⟩
    obtain ⟨wp, hwpC, q, hqH, hwm, hwe⟩ := (mem_evalC_iff posetQ CH Hfil _ _).mp hm
    obtain ⟨σ, hσS, qp, ⟨hfm, hf⟩, heq⟩ := mem_mkVgPairs_iff.mp hwm
    obtain ⟨rfl, hqe⟩ := ZFSet.pair_inj.mp heq
    obtain rfl := posetQ.enc_inj hqe
    obtain ⟨hσd, hσH⟩ := ZFSet.mem_sep.mp hσS
    have htrC : trimQ σ ∈ CH := ch_pairQ_fst (isHS_trimQ hσH).2 hwpC
    obtain ⟨k, hρk, hαk, htrk⟩ := ch_fin_and2 hρ₀C hαC htrC
    obtain ⟨σ₀, hσ₀C, _, htr₀, hfm₀, hf₀⟩ := ch_choose_mem 28
      (Set.mem_iUnion.mpr ⟨n, ⟨(φ, fun i => ⟨ρ₀ i, hρk i⟩,
        ⟨α, hαk⟩, ⟨trimQ σ, htrk⟩, qp), rfl⟩⟩) ⟨σ, hσH, hσd, rfl, hfm, hf⟩
    have hwe' : ZFSet.pair s pv = ZFSet.pair (evalH (trimQ σ₀)) (iotaH qp.2) := by
      rw [hwe]; change evalH (pairQ (trimQ σ) (iotaQ qp.2)) = _
      dsimp only at htr₀; rw [← htr₀]; exact evalH_pairQ (ch_trimQ hσ₀C) (ch_iotaQ qp.2)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hwe'
    have hqpFG : qp ∈ FG := (fg_mem_iff qp.1 qp.2).mpr ⟨hqH, (mem_Gfil_iotaH qp.2).mp hpG⟩
    rw [(trimQ_spec hσ₀C).2, valG_evalH_eq_evalProd hσ₀C]
    refine ⟨(vg_mem hσ₀C hαC).mpr ⟨qp, hqpFG, hfm₀⟩, ?_⟩
    rw [VGmod_eq_evalProd, snoc_eq σ₀]
    have hfs0 : (flat ∘ Fin.snoc ρ₀ σ₀) = Fin.snoc (flat ∘ ρ₀) (flat σ₀) :=
      funext fun i => by refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp
    exact (vg_sat φ (snoc_C hσ₀C)).mpr ⟨qp, hqpFG, by rw [hfs0]; exact hf₀⟩
  · rintro ⟨hxa, hsat⟩
    rw [← valG_evalH_eq_evalProd hαC, mem_valG_iff] at hxa
    obtain ⟨s, _, hsm, ⟨p₀, hp₀G, rfl⟩, rfl⟩ := hxa
    obtain ⟨σ, hσC, hσd, rfl⟩ := bg_domQ3 hsm
    obtain ⟨q₀, hq₀H, hfpm⟩ := (bg_pairMem_iff fg_base hσC hαC p₀).mp hsm
    have hfm0 : fMem posetProd (q₀, p₀) (flat σ) (flat α) :=
      fMem_of_pair ((mem_flat_iff α _).mpr ⟨σ, hσd, ch_isHS σ hσC, (q₀, p₀), hfpm, rfl⟩)
        (posetProd.le_refl _)
    change Sat VGmod φ (Fin.snoc ρ (valG (evalH σ))) at hsat
    rw [VGmod_eq_evalProd, valG_evalH_eq_evalProd hσC, snoc_eq σ] at hsat
    obtain ⟨qp₁, hqp₁, hf₁⟩ := (vg_sat φ (snoc_C hσC)).mp hsat
    obtain ⟨⟨q, p⟩, hqp, hle0, hle1⟩ :=
      fg_filter.2.2 ((fg_mem_iff q₀ p₀).mpr ⟨hq₀H, hp₀G⟩) hqp₁
    obtain ⟨hqH, hpG⟩ := (fg_mem_iff q p).mp hqp
    exact ⟨evalH (trimQ σ), iotaH p,
      (mem_evalC_iff posetQ CH Hfil _ _).mpr
        ⟨pairQ (trimQ σ) (iotaQ p), ch_pairQ (ch_trimQ hσC) (ch_iotaQ p), q, hqH,
          mem_mkVgPairs_iff.mpr ⟨σ, ZFSet.mem_sep.mpr ⟨hσd, ch_isHS σ hσC⟩, (q, p),
            ⟨fMem_mono hle0 hfm0, by
              have hfs : (flat ∘ Fin.snoc ρ₀ σ) = Fin.snoc (flat ∘ ρ₀) (flat σ) :=
                funext fun i => by refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp
              rw [← hfs]; exact Force_mono hle1 hf₁⟩, rfl⟩,
          (evalH_pairQ (ch_trimQ hσC) (ch_iotaQ p)).symm⟩,
      ⟨p, hpG, rfl⟩, (trimQ_spec hσC).2.symm⟩

private lemma vmod_prod_mem {X Y : ZFSet.{0}} (hX : X ∈ Vmod) (hY : Y ∈ Vmod) :
    ZFSet.prod X Y ∈ Vmod := by
  have hun : ∀ z ∈ Vmod, ZFSet.sUnion z ∈ Vmod := fun z hz => by
    obtain ⟨u, huV, hu⟩ := vmod_modelsZF.2.2.2.1 z hz
    have : u = ZFSet.sUnion z := by
      ext a; rw [ZFSet.mem_sUnion]
      exact ⟨fun ha => by
          obtain ⟨w, _, h1, h2⟩ := (hu a (vmod_trans huV ha)).mp ha; exact ⟨w, h1, h2⟩,
        fun ⟨w, h1, h2⟩ => (hu a (vmod_trans (vmod_trans hz h1) h2)).mpr
          ⟨w, vmod_trans hz h1, h1, h2⟩⟩
    exact this ▸ huV
  obtain ⟨p1, hp1V, hp1⟩ := vmod_modelsZF.2.2.2.2.1 (ZFSet.sUnion ({X, Y} : ZFSet.{0}))
    (hun _ (vmod_upair hX hY))
  obtain ⟨p2, hp2V, hp2⟩ := vmod_modelsZF.2.2.2.2.1 p1 hp1V
  let fProd : Formula 3 := fEx (fEx (fAnd (.mem 3 0) (fAnd (.mem 4 1) (isPairForm 3 4 2))))
  obtain ⟨pr, hprV, hpr⟩ := vmod_sep fProd ![X, Y]
    (fun i => by fin_cases i; exact hX; exact hY) p2 hp2V
  have heq : pr = ZFSet.prod X Y := by
    ext z; rw [hpr z, ZFSet.mem_prod]
    constructor
    · rintro ⟨hzp, hsat⟩
      have hzV : z ∈ Vmod := vmod_trans hp2V hzp
      simp only [fProd, sat_fEx, sat_fAnd] at hsat
      obtain ⟨x, hxV, y, hyV, hxX, hyY, hisp⟩ := hsat
      exact ⟨x, hxX, y, hyY, by
        simpa using (sat_isPairForm vmod_trans (fun _ a _ b => vmod_upair a b)
          (by simp [hxV]) (by simp [hyV]) (by simp [hzV])).mp hisp⟩
    · rintro ⟨x, hxX, y, hyY, rfl⟩
      have hxV : x ∈ Vmod := vmod_trans hX hxX
      have hyV : y ∈ Vmod := vmod_trans hY hyY
      have hxyV : ZFSet.pair x y ∈ Vmod := vmod_pair hxV hyV
      refine ⟨(hp2 _ hxyV).mpr fun s hsV hs => (hp1 s hsV).mpr fun u _ hu => ?_, ?_⟩
      · simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hs
        rcases hs with rfl | rfl
        · rw [ZFSet.mem_singleton.mp hu]; exact ZFSet.mem_sUnion.mpr ⟨X, by simp, hxX⟩
        · rcases ZFSet.mem_pair.mp hu with rfl | rfl
          · exact ZFSet.mem_sUnion.mpr ⟨X, by simp, hxX⟩
          · exact ZFSet.mem_sUnion.mpr ⟨Y, by simp, hyY⟩
      · simp only [fProd, sat_fEx, sat_fAnd]
        refine ⟨x, hxV, y, hyV, by simp [Sat, hxX], by simp [Sat, hyY], ?_⟩
        rw [sat_isPairForm vmod_trans (fun _ a _ b => vmod_upair a b)
          (by simp [hxV]) (by simp [hyV]) (by simp [hxyV])]; simp
  exact heq ▸ hprV

private lemma vgmod_modelsZF : ModelsZF VGmod := by
  refine modelsZF_of_trans_ops vgmod_trans
    (Vmod_subset_VGmod ⟨∅, ch_empty, evalH_empty⟩)
    (fun _ a _ b => vgmod_upair a b) ?_ ?_
    (Vmod_subset_VGmod ⟨omegaQ, ch_omegaQ, evalH_omegaQ⟩) (fun _ => vgmod_sep) ?_
  · intro x hx
    rw [VGmod_eq_evalProd] at hx; obtain ⟨_, ⟨α, hαC, rfl⟩, rfl⟩ := hx
    rw [← valG_evalH_eq_evalProd hαC]
    have heq : valG (evalH (vgUnion α)) = ZFSet.sUnion (valG (evalH α)) := by
      ext y; rw [mem_valG_iff, ZFSet.mem_sUnion]
      constructor
      · rintro ⟨s, pv, hm, hpG, rfl⟩
        obtain ⟨wp, hwpC, q, hqH, hwm, hwe⟩ := (mem_evalC_iff posetQ CH Hfil _ _).mp hm
        obtain ⟨σ, hσS, qp, ⟨w, hwW, hσdw, p₁, p₂, h1, h2, hf1, hf2⟩, heq⟩ :=
          mem_mkVgPairs_iff.mp hwm
        obtain ⟨rfl, hqe⟩ := ZFSet.pair_inj.mp heq
        obtain rfl := posetQ.enc_inj hqe
        have hσH := (ZFSet.mem_sep.mp hσS).2
        have htrC : trimQ σ ∈ CH := ch_pairQ_fst (isHS_trimQ hσH).2 hwpC
        obtain ⟨k, hαk, htrk⟩ := ch_pair2 hαC htrC
        obtain ⟨σ₀, hσ₀C, htr₀, w', hw'W, hσ₀d, p₁', p₂', h1', h2', hf1', hf2'⟩ :=
          ch_choose_mem 27 ⟨(⟨α, hαk⟩, ⟨trimQ σ, htrk⟩, qp.1, qp.2), rfl⟩
            ⟨σ, hσH, rfl, w, hwW, hσdw, p₁, p₂, h1, h2, hf1, hf2⟩
        obtain ⟨k₂, hαk₂, hσ₀k₂⟩ := ch_pair2 hαC hσ₀C
        obtain ⟨w₀, hw₀C, _, _, hfw1, hfw2⟩ := ch_choose_mem 26
          ⟨(⟨α, hαk₂⟩, ⟨σ₀, hσ₀k₂⟩, qp.1, p₁', p₂'), rfl⟩
          ⟨w', (ZFSet.mem_sep.mp hw'W).2, (ZFSet.mem_sep.mp hw'W).1, hσ₀d, hf1', hf2'⟩
        have hwe' : ZFSet.pair s pv = ZFSet.pair (evalH (trimQ σ₀)) (iotaH qp.2) := by
          rw [hwe]; change evalH (pairQ (trimQ σ) (iotaQ qp.2)) = _
          dsimp only at htr₀; rw [← htr₀]; exact evalH_pairQ (ch_trimQ hσ₀C) (ch_iotaQ qp.2)
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hwe'
        have hpG0 : qp.2 ∈ G0fil := (mem_Gfil_iotaH qp.2).mp hpG
        exact ⟨valG (evalH w₀), (mem_valG_iff _ _).mpr ⟨evalH w₀, iotaH p₁',
            (bg_pairMem_iff fg_base hw₀C hαC p₁').mpr ⟨qp.1, hqH, hfw1⟩,
            ⟨p₁', g0_up hpG0 h1', rfl⟩, rfl⟩,
          (mem_valG_iff _ _).mpr ⟨evalH σ₀, iotaH p₂',
            (bg_pairMem_iff fg_base hσ₀C hw₀C p₂').mpr ⟨qp.1, hqH, hfw2⟩,
            ⟨p₂', g0_up hpG0 h2', rfl⟩, (trimQ_spec hσ₀C).2⟩⟩
      · rintro ⟨z, hz, hyz⟩
        obtain ⟨s₁, _, hm₁, ⟨p₁, hp₁G, rfl⟩, rfl⟩ := (mem_valG_iff _ _).mp hz
        obtain ⟨w, hwC, hwd, rfl⟩ := bg_domQ3 hm₁
        obtain ⟨q₁, hq₁H, hf1⟩ := (bg_pairMem_iff fg_base hwC hαC p₁).mp hm₁
        obtain ⟨s₂, _, hm₂, ⟨p₂, hp₂G, rfl⟩, rfl⟩ := (mem_valG_iff _ _).mp hyz
        obtain ⟨σ, hσC, hσd, rfl⟩ := bg_domQ3 hm₂
        obtain ⟨q₂, hq₂H, hf2⟩ := (bg_pairMem_iff fg_base hσC hwC p₂).mp hm₂
        obtain ⟨q, hqH, hq1, hq2⟩ := hfil_filter.2.2 hq₁H hq₂H
        obtain ⟨p, hpG, hp1, hp2⟩ := g0_dir hp₁G hp₂G
        have hwW : w ∈ (domQ3 α).sep IsHS := ZFSet.mem_sep.mpr ⟨hwd, ch_isHS w hwC⟩
        have hσS : σ ∈ (ZFSet.sUnion (zfImage domQ3 ((domQ3 α).sep IsHS))).sep IsHS :=
          ZFSet.mem_sep.mpr ⟨ZFSet.mem_sUnion.mpr
            ⟨domQ3 w, mem_zfImage.mpr ⟨w, hwW, rfl⟩, hσd⟩, ch_isHS σ hσC⟩
        exact ⟨evalH (trimQ σ), iotaH p,
          (mem_evalC_iff posetQ CH Hfil _ _).mpr
            ⟨pairQ (trimQ σ) (iotaQ p), ch_pairQ (ch_trimQ hσC) (ch_iotaQ p), q, hqH,
              mem_mkVgPairs_iff.mpr ⟨σ, hσS, (q, p),
                ⟨w, hwW, hσd, p₁, p₂, hp1, hp2, Force_mono hq1 hf1, Force_mono hq2 hf2⟩, rfl⟩,
              (evalH_pairQ (ch_trimQ hσC) (ch_iotaQ p)).symm⟩,
          ⟨p, hpG, rfl⟩, (trimQ_spec hσC).2.symm⟩
    rw [← heq]; exact vg_mem_of_ch (ch_vgUnion hαC)
  · intro x hx
    rw [VGmod_eq_evalProd] at hx; obtain ⟨_, ⟨α, hαC, rfl⟩, rfl⟩ := hx
    let U : ZFSet.{0} := evalH (vgDomTrim α)
    have hUV : U ∈ Vmod := ⟨vgDomTrim α, ch_vgDomTrim hαC, rfl⟩
    have hUP : ∀ u ∈ U, IsPName Pset u := fun u hu => by
      obtain ⟨w, hwC, _, _, hwm, rfl⟩ := (mem_evalC_iff posetQ CH Hfil _ u).mp hu
      obtain ⟨σ, hσS, heq⟩ := mem_zfImage.mp hwm
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq.symm
      obtain ⟨hσd, hσH⟩ := ZFSet.mem_sep.mp hσS
      obtain ⟨k, hαk, hwk⟩ := ch_pair2 hαC hwC
      obtain ⟨σ₀, hσ₀C, _, htr₀⟩ := ch_choose_mem 25
        ⟨(⟨α, hαk⟩, ⟨trimQ σ, hwk⟩), rfl⟩ ⟨σ, hσH, hσd, rfl⟩
      dsimp only at htr₀
      change IsPName Pset (evalH (trimQ σ)); rw [← htr₀]; exact (trimQ_spec hσ₀C).1
    have h1V : iotaH oneP ∈ Vmod := ⟨iotaQ oneP, ch_iotaQ oneP, rfl⟩
    obtain ⟨PS, hPSV, hPS⟩ := vmod_modelsZF.2.2.2.2.1 (ZFSet.prod U Pset)
      (vmod_prod_mem hUV ⟨posetAQ, ch_posetAQ, rfl⟩)
    obtain ⟨PiSet, hPiV, hPi⟩ := vmod_modelsZF.2.2.2.2.2.2.2.2 1 (isPairForm 1 0 2)
      ![iotaH oneP] (Fin.forall_fin_one.mpr h1V) PS hPSV
      (fun t htV _ y₁ hy₁ y₂ hy₂ h1 h2 => by
        have e1 : y₁ = ZFSet.pair t (iotaH oneP) := by
          simpa using (sat_isPairForm vmod_trans (fun _ a _ b => vmod_upair a b)
            (by simp [htV]) (by simp [h1V]) (by simp [hy₁])).mp h1
        have e2 : y₂ = ZFSet.pair t (iotaH oneP) := by
          simpa using (sat_isPairForm vmod_trans (fun _ a _ b => vmod_upair a b)
            (by simp [htV]) (by simp [h1V]) (by simp [hy₂])).mp h2
        exact e1.trans e2.symm)
    have hPiname : IsPName Pset PiSet := isPName_mk PiSet fun z hz => by
      have hzV : z ∈ Vmod := vmod_trans hPiV hz
      obtain ⟨t, htV, htPS, hsat⟩ := (hPi z hzV).mp hz
      have hze : z = ZFSet.pair t (iotaH oneP) := by
        simpa using (sat_isPairForm vmod_trans (fun _ a _ b => vmod_upair a b)
          (by simp [htV]) (by simp [h1V]) (by simp [hzV])).mp hsat
      refine ⟨t, iotaH oneP, hze, (mem_Pset_iff _).mpr ⟨oneP, rfl⟩,
        isPName_mk t fun w hw => ?_⟩
      obtain ⟨u, huU, p, hpP, rfl⟩ :=
        ZFSet.mem_prod.mp ((hPS t htV).mp htPS w (vmod_trans htV hw) hw)
      exact ⟨u, p, rfl, hpP, hUP u huU⟩
    refine ⟨valG PiSet, ⟨PiSet, hPiV, hPiname, rfl⟩, fun b hb hba => ?_⟩
    rw [VGmod_eq_evalProd] at hb; obtain ⟨_, ⟨γ, hγC, rfl⟩, rfl⟩ := hb
    let β := vgMemSub α γ
    have hβC : β ∈ CH := ch_vgMemSub hαC hγC
    let tb := evalH β
    have htbV : tb ∈ Vmod := ⟨β, hβC, rfl⟩
    have htb_sub : ∀ z ∈ Vmod, z ∈ tb → z ∈ ZFSet.prod U Pset := fun z _ hz => by
      obtain ⟨wp, hwpC, _, _, hwm, rfl⟩ := (mem_evalC_iff posetQ CH Hfil β z).mp hz
      obtain ⟨σ, hσS, qp, _, heq⟩ := mem_mkVgPairs_iff.mp hwm
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
      have htrC : trimQ σ ∈ CH := ch_pairQ_fst (isHS_trimQ (ZFSet.mem_sep.mp hσS).2).2 hwpC
      change evalH (pairQ (trimQ σ) (iotaQ qp.2)) ∈ _
      rw [evalH_pairQ htrC (ch_iotaQ qp.2)]
      exact ZFSet.pair_mem_prod.mpr
        ⟨(mem_evalC_iff posetQ CH Hfil (vgDomTrim α) _).mpr
          ⟨trimQ σ, htrC, oneQ, hfil_filter.1, mem_zfImage.mpr ⟨σ, hσS, rfl⟩, rfl⟩,
         (mem_Pset_iff _).mpr ⟨qp.2, rfl⟩⟩
    have htb_eq : valG tb = evalProd (flat γ) := by
      ext y; rw [mem_valG_iff]
      constructor
      · rintro ⟨s, pv, hm, hpG, rfl⟩
        obtain ⟨wp, hwpC, q, hqH, hwm, hwe⟩ := (mem_evalC_iff posetQ CH Hfil β _).mp hm
        obtain ⟨σ, hσS, qp, hfm, heq⟩ := mem_mkVgPairs_iff.mp hwm
        obtain ⟨rfl, hqe⟩ := ZFSet.pair_inj.mp heq
        obtain rfl := posetQ.enc_inj hqe
        obtain ⟨hσd, hσH⟩ := ZFSet.mem_sep.mp hσS
        have htrC : trimQ σ ∈ CH := ch_pairQ_fst (isHS_trimQ hσH).2 hwpC
        obtain ⟨k, hαk, hγk, htrk⟩ := ch_pair3 hαC hγC htrC
        obtain ⟨σ₀, hσ₀C, _, htr₀, hfm₀⟩ := ch_choose_mem 29
          ⟨(⟨α, hαk⟩, ⟨γ, hγk⟩, ⟨trimQ σ, htrk⟩, qp), rfl⟩ ⟨σ, hσH, hσd, rfl, hfm⟩
        have hwe' : ZFSet.pair s pv = ZFSet.pair (evalH (trimQ σ₀)) (iotaH qp.2) := by
          rw [hwe]; change evalH (pairQ (trimQ σ) (iotaQ qp.2)) = _
          dsimp only at htr₀; rw [← htr₀]; exact evalH_pairQ (ch_trimQ hσ₀C) (ch_iotaQ qp.2)
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hwe'
        rw [(trimQ_spec hσ₀C).2, valG_evalH_eq_evalProd hσ₀C]
        exact (vg_mem hσ₀C hγC).mpr
          ⟨qp, (fg_mem_iff qp.1 qp.2).mpr ⟨hqH, (mem_Gfil_iotaH qp.2).mp hpG⟩, hfm₀⟩
      · intro hy
        have hya : y ∈ valG (evalH α) := (valG_evalH_eq_evalProd hαC).symm ▸ hba hy
        obtain ⟨s, _, hsm, _, rfl⟩ := (mem_valG_iff _ _).mp hya
        obtain ⟨σ, hσC, hσd, rfl⟩ := bg_domQ3 hsm
        change valG (evalH σ) ∈ evalProd (flat γ) at hy
        rw [valG_evalH_eq_evalProd hσC] at hy
        obtain ⟨⟨q, p⟩, hqp, hfm⟩ := (vg_mem hσC hγC).mp hy
        obtain ⟨hqH, hpG⟩ := (fg_mem_iff q p).mp hqp
        exact ⟨evalH (trimQ σ), iotaH p,
          (mem_evalC_iff posetQ CH Hfil β _).mpr
            ⟨pairQ (trimQ σ) (iotaQ p), ch_pairQ (ch_trimQ hσC) (ch_iotaQ p), q, hqH,
              mem_mkVgPairs_iff.mpr ⟨σ, ZFSet.mem_sep.mpr ⟨hσd, ch_isHS σ hσC⟩,
                (q, p), hfm, rfl⟩,
              (evalH_pairQ (ch_trimQ hσC) (ch_iotaQ p)).symm⟩,
          ⟨p, hpG, rfl⟩, (trimQ_spec hσC).2.symm⟩
    rw [← htb_eq, mem_valG_iff]
    have hpV : ZFSet.pair tb (iotaH oneP) ∈ Vmod := vmod_pair htbV h1V
    refine ⟨tb, iotaH oneP, (hPi _ hpV).mpr ⟨tb, htbV, (hPS tb htbV).mpr htb_sub, ?_⟩,
      ⟨oneP, g0_one, rfl⟩, rfl⟩
    rw [sat_isPairForm vmod_trans (fun _ a _ b => vmod_upair a b)
      (by simp [htbV]) (by simp [h1V]) (by simp [hpV])]; simp
  · intro n φ ρ hρ a ha
    have hρ' : ∀ i, ∃ τ ∈ CH, evalProd (flat τ) = ρ i := fun i => by
      have hi := hρ i; rw [VGmod_eq_evalProd] at hi
      obtain ⟨_, ⟨τ, hτ, rfl⟩, he⟩ := hi; exact ⟨τ, hτ, he⟩
    choose ρ₀ hρ₀C hρ₀eq using hρ'
    have hfn : evalProd ∘ flat ∘ ρ₀ = ρ := funext hρ₀eq
    rw [VGmod_eq_evalProd] at ha; obtain ⟨_, ⟨α, hαC, rfl⟩, rfl⟩ := ha
    refine ⟨valG (evalH (vgRepl φ ρ₀ α)), vg_mem_of_ch (ch_vgRepl φ hρ₀C hαC), ?_⟩
    rintro x hxa ⟨y, hyVG, hsat⟩
    rw [VGmod_eq_evalProd] at hyVG; obtain ⟨_, ⟨ν₀, hν₀C, rfl⟩, rfl⟩ := hyVG
    rw [← valG_evalH_eq_evalProd hαC, mem_valG_iff] at hxa
    obtain ⟨s, _, hsm, _, rfl⟩ := hxa
    obtain ⟨σ, hσC, hσd, rfl⟩ := bg_domQ3 hsm
    have hsnoc : ∀ ν, Fin.snoc (Fin.snoc ρ (evalProd (flat σ))) (evalProd (flat ν)) =
        evalProd ∘ flat ∘ Fin.snoc (Fin.snoc ρ₀ σ) ν := fun ν =>
      funext fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [← hfn]
    have hsnocC : ∀ {ν : ZFSet.{0}}, ν ∈ CH → ∀ i : Fin (n + 2),
        (Fin.snoc (Fin.snoc ρ₀ σ) ν : Fin (n + 2) → ZFSet.{0}) i ∈ CH := fun hν i => by
      exact snoc_mem_set (snoc_mem_set hρ₀C hσC) hν i
    change Sat VGmod φ (Fin.snoc (Fin.snoc ρ (valG (evalH σ))) (evalProd (flat ν₀))) at hsat
    rw [VGmod_eq_evalProd, valG_evalH_eq_evalProd hσC, hsnoc ν₀] at hsat
    obtain ⟨qp, hqp, hf⟩ := (vg_sat φ (hsnocC hν₀C)).mp hsat
    have hfs2 : ∀ ν : ZFSet.{0}, (flat ∘ Fin.snoc (Fin.snoc ρ₀ σ) ν) =
        Fin.snoc (Fin.snoc (flat ∘ ρ₀) (flat σ)) (flat ν) := fun _ =>
      funext fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp
    have hex := exists_lt_vgReplRank φ ρ₀ α (ZFSet.mem_sep.mpr ⟨hσd, ch_isHS σ hσC⟩) qp
      ⟨ν₀, ch_isHS ν₀ hν₀C, (hfs2 ν₀) ▸ hf⟩
    obtain ⟨k, hρk, hαk, hσk⟩ := ch_fin_and2 hρ₀C hαC hσC
    obtain ⟨ν, hνC, hrν, hfν⟩ := ch_choose_mem 31
      (Set.mem_iUnion.mpr ⟨n, ⟨(φ, fun i => ⟨ρ₀ i, hρk i⟩,
        ⟨α, hαk⟩, ⟨σ, hσk⟩, qp), rfl⟩⟩) hex
    refine ⟨evalProd (flat ν), (mem_valG_iff _ _).mpr ⟨evalH (trimQ ν), iotaH oneP,
        (mem_evalC_iff posetQ CH Hfil _ _).mpr
          ⟨pairQ (trimQ ν) (iotaQ oneP), ch_pairQ (ch_trimQ hνC) (ch_iotaQ oneP),
            oneQ, hfil_filter.1,
            mem_mkVgPairs_iff.mpr ⟨ν,
              ZFSet.mem_sep.mpr ⟨ZFSet.mem_vonNeumann.mpr hrν, ch_isHS ν hνC⟩,
              (oneQ, oneP), rfl, rfl⟩,
            (evalH_pairQ (ch_trimQ hνC) (ch_iotaQ oneP)).symm⟩,
        ⟨oneP, g0_one, rfl⟩,
        (valG_evalH_eq_evalProd hνC).symm.trans (trimQ_spec hνC).2.symm⟩, ?_⟩
    change Sat VGmod φ (Fin.snoc (Fin.snoc ρ (valG (evalH σ))) (evalProd (flat ν)))
    rw [VGmod_eq_evalProd, valG_evalH_eq_evalProd hσC, hsnoc ν]
    exact (vg_sat φ (hsnocC hνC)).mpr ⟨qp, hqp, by rw [hfs2 ν]; exact hfν⟩

/-! ### Section 8. Two-piece partition added, no pairs-or-singletons partition added -/

private lemma zf_upair_mem {U : Set ZFSet.{0}} (hU : ModelsZF U) (htr : IsTransitiveModel U)
    {x y : ZFSet.{0}} (hx : x ∈ U) (hy : y ∈ U) : ({x, y} : ZFSet.{0}) ∈ U := by
  obtain ⟨u, huU, hu⟩ := hU.2.2.1 x hx y hy
  have : u = {x, y} := by
    ext z; rw [ZFSet.mem_pair]
    exact ⟨fun hz => (hu z (htr huU hz)).mp hz,
      fun h => h.elim (fun e => e ▸ (hu x hx).mpr (Or.inl rfl))
        (fun e => e ▸ (hu y hy).mpr (Or.inr rfl))⟩
  exact this ▸ huU

private lemma zf_pair_mem {U : Set ZFSet.{0}} (hU : ModelsZF U) (htr : IsTransitiveModel U)
    {x y : ZFSet.{0}} (hx : x ∈ U) (hy : y ∈ U) : ZFSet.pair x y ∈ U :=
  zf_upair_mem hU htr (ZFSet.pair_eq_singleton x ▸ zf_upair_mem hU htr hx hx)
    (zf_upair_mem hU htr hx hy)

private lemma zf_idBij {U : Set ZFSet.{0}} (hU : ModelsZF U) (htr : IsTransitiveModel U)
    {X : ZFSet.{0}} (hX : X ∈ U) :
    ∃ f ∈ U, (∀ z, z ∈ f ↔ ∃ x ∈ X, z = ZFSet.pair x x) ∧ IsBijectionGraph f X X := by
  have hup : ∀ a ∈ U, ∀ b ∈ U, ({a, b} : ZFSet.{0}) ∈ U :=
    fun _ a _ b => zf_upair_mem hU htr a b
  obtain ⟨f, hfU, hf⟩ := hU.2.2.2.2.2.2.2.2 0 (isPairForm 0 0 1) ![] (fun i => i.elim0) X hX
    (fun x hx _ y₁ hy₁ y₂ hy₂ h1 h2 => by
      have e1 : y₁ = ZFSet.pair x x := by
        simpa using (sat_isPairForm htr hup (by simp [hx]) (by simp [hx]) (by simp [hy₁])).mp h1
      have e2 : y₂ = ZFSet.pair x x := by
        simpa using (sat_isPairForm htr hup (by simp [hx]) (by simp [hx]) (by simp [hy₂])).mp h2
      exact e1.trans e2.symm)
  have hm : ∀ z, z ∈ f ↔ ∃ x ∈ X, z = ZFSet.pair x x := fun z => by
    constructor
    · intro hz
      have hzU := htr hfU hz
      obtain ⟨x, hxU, hxX, hs⟩ := (hf z hzU).mp hz
      exact ⟨x, hxX, by
        simpa using (sat_isPairForm htr hup (by simp [hxU]) (by simp [hxU]) (by simp [hzU])).mp hs⟩
    · rintro ⟨x, hxX, rfl⟩
      have hxU := htr hX hxX
      have hpU := zf_pair_mem hU htr hxU hxU
      refine (hf _ hpU).mpr ⟨x, hxU, hxX, ?_⟩
      rw [sat_isPairForm htr hup (by simp [hxU]) (by simp [hxU]) (by simp [hpU])]; simp
  refine ⟨f, hfU, hm, ⟨⟨fun z hz => ?_, fun x hx => ⟨x, hx, (hm _).mpr ⟨x, hx, rfl⟩⟩, ?_⟩,
    ?_, fun y hy => ⟨y, hy, (hm _).mpr ⟨y, hy, rfl⟩⟩⟩⟩
  · obtain ⟨x, hx, rfl⟩ := (hm z).mp hz; exact ⟨x, hx, x, hx, rfl⟩
  · intro _ _ _ h1 h2
    obtain ⟨_, _, e1⟩ := (hm _).mp h1; obtain ⟨_, _, e2⟩ := (hm _).mp h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e1; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2; rfl
  · intro _ _ _ h1 h2
    obtain ⟨_, _, e1⟩ := (hm _).mp h1; obtain ⟨_, _, e2⟩ := (hm _).mp h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e1; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2; rfl

private lemma equinum_refl {U : Set ZFSet.{0}} (hU : ModelsZF U) (htr : IsTransitiveModel U)
    {X : ZFSet.{0}} (hX : X ∈ U) : EquinumerousIn U X X := by
  obtain ⟨f, hfU, _, hb⟩ := zf_idBij hU htr hX; exact ⟨f, hfU, hb⟩

private lemma zero_ne_oneOrd : (∅ : ZFSet.{0}) ≠ oneOrd := fun h => by
  have hm : (∅ : ZFSet.{0}) ∈ oneOrd := by simp [oneOrd]
  rw [← h] at hm; exact ZFSet.notMem_empty ∅ hm

private lemma equinum_upair {U : Set ZFSet.{0}} (hU : ModelsZF U) (htr : IsTransitiveModel U)
    {a b : ZFSet.{0}} (ha : a ∈ U) (hb : b ∈ U) :
    EquinumerousIn U ({a, b} : ZFSet.{0}) oneOrd ∨
    EquinumerousIn U ({a, b} : ZFSet.{0}) twoOrd := by
  have heU : (∅ : ZFSet.{0}) ∈ U := by
    obtain ⟨e, heU, he⟩ := hU.2.1
    have : e = ∅ := by
      ext z; simp only [ZFSet.notMem_empty, iff_false]; exact fun h => he z (htr heU h) h
    exact this ▸ heU
  have h1U : oneOrd ∈ U := by
    unfold oneOrd; rw [← ZFSet.pair_eq_singleton]; exact zf_upair_mem hU htr heU heU
  by_cases hab : a = b
  · subst hab; left
    have hp := zf_pair_mem hU htr ha heU
    have hfp : ({ZFSet.pair a ∅} : ZFSet.{0}) ∈ U := by
      rw [← ZFSet.pair_eq_singleton]; exact zf_upair_mem hU htr hp hp
    refine ⟨{ZFSet.pair a ∅}, hfp, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro z hz; rw [ZFSet.mem_singleton.mp hz]
      exact ⟨a, by simp, ∅, by simp [oneOrd], rfl⟩
    · intro x hx; simp only [ZFSet.pair_eq_singleton, ZFSet.mem_singleton] at hx
      exact ⟨∅, by simp [oneOrd], by simp [hx]⟩
    · intro _ _ _ h1 h2; simp only [ZFSet.mem_singleton, ZFSet.pair_inj] at h1 h2
      exact h1.2.trans h2.2.symm
    · intro _ _ _ h1 h2; simp only [ZFSet.mem_singleton, ZFSet.pair_inj] at h1 h2
      exact h1.1.trans h2.1.symm
    · intro y hy; rw [oneOrd, ZFSet.mem_singleton] at hy
      exact ⟨a, by simp, by simp [hy]⟩
  · right
    let f : ZFSet.{0} := {ZFSet.pair a ∅, ZFSet.pair b oneOrd}
    refine ⟨f, zf_upair_mem hU htr (zf_pair_mem hU htr ha heU) (zf_pair_mem hU htr hb h1U),
      ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro z hz; rcases ZFSet.mem_pair.mp hz with rfl | rfl
      · exact ⟨a, by simp, ∅, by simp [twoOrd], rfl⟩
      · exact ⟨b, by simp, oneOrd, by simp [twoOrd], rfl⟩
    · intro x hx; rcases ZFSet.mem_pair.mp hx with rfl | rfl
      · exact ⟨∅, by simp [twoOrd], by simp [f]⟩
      · exact ⟨oneOrd, by simp [twoOrd], by simp [f]⟩
    · intro _ _ _ h1 h2
      simp only [f, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨he, rfl⟩ | ⟨he, rfl⟩
      · rfl
      · exact False.elim (hab he)
      · exact False.elim (hab he.symm)
      · rfl
    · intro _ _ _ h1 h2
      simp only [f, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, he⟩ | ⟨rfl, he⟩
      · rfl
      · exact False.elim (zero_ne_oneOrd he)
      · exact False.elim (zero_ne_oneOrd he.symm)
      · rfl
    · intro y hy; rcases ZFSet.mem_pair.mp hy with rfl | rfl
      · exact ⟨a, by simp, by simp [f]⟩
      · exact ⟨b, by simp, by simp [f]⟩

private lemma upair_of_equinum_12 {U : Set ZFSet.{0}} {X : ZFSet.{0}}
    (h : EquinumerousIn U X oneOrd ∨ EquinumerousIn U X twoOrd) :
    ∃ a b : ZFSet.{0}, a ∈ X ∧ b ∈ X ∧ X = {a, b} := by
  rcases h with ⟨f, _, ⟨_, htot, _⟩, hinj, hsurj⟩ | ⟨f, _, ⟨_, htot, _⟩, hinj, hsurj⟩
  · obtain ⟨a, ha, ha0⟩ := hsurj ∅ (by simp [oneOrd])
    refine ⟨a, a, ha, ha, ?_⟩
    ext z; rw [ZFSet.mem_pair, or_self]
    refine ⟨fun hz => ?_, fun he => he ▸ ha⟩
    obtain ⟨y, hy, hzy⟩ := htot z hz
    rw [oneOrd, ZFSet.mem_singleton] at hy; subst hy
    exact hinj z a ∅ hzy ha0
  · obtain ⟨a, ha, ha0⟩ := hsurj ∅ (by simp [twoOrd])
    obtain ⟨b, hb, hb1⟩ := hsurj oneOrd (by simp [twoOrd])
    refine ⟨a, b, ha, hb, ?_⟩
    ext z; rw [ZFSet.mem_pair]
    refine ⟨fun hz => ?_, fun he => he.elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
    obtain ⟨y, hy, hzy⟩ := htot z hz
    rcases ZFSet.mem_pair.mp hy with rfl | rfl
    · exact Or.inl (hinj z a ∅ hzy ha0)
    · exact Or.inr (hinj z b oneOrd hzy hb1)

/-- Semantic forcing consequences via `exists_baseGen_below` (5 lines each!). -/
private noncomputable def aFlat (r : ℚ) : ZFSet.{0} := flat (checkPQ (cohenQ r))

private lemma aFlat_mem_ch (r : ℚ) : checkPQ (cohenQ r) ∈ CH := ch_checkPQ (ch_cohenQ r)

private lemma evalProd_aFlat (r : ℚ) : evalProd (aFlat r) = aElem r := by
  rw [aFlat, ← valG_evalH_eq_evalProd (aFlat_mem_ch r), valG_evalH_checkPQ (ch_cohenQ r)]; rfl

private lemma actProd_aFlat (g : Gpl) (r : ℚ) : actProd g (aFlat r) = aFlat (g.1 r) := by
  rw [aFlat, actProd_flat g (isHS_checkPQ (isHS_cohenQ r).2).2, actQ_checkPQ, actQ_cohenQ]; rfl

private lemma bg_evalProd_aFlat {F : Set (CondQ × CondP)} (hF : IsBaseGen F) (r : ℚ) :
    evalC posetProd (flat '' CH) F (aFlat r) =
      evalC posetQ CH (Prod.fst '' F) (cohenQ r) := by
  rw [aFlat, ← bg_valG_eq_evalProd hF (aFlat_mem_ch r), bg_valG_checkPQ hF (ch_cohenQ r)]

private lemma not_fEq_aFlat (qp : CondQ × CondP) {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂) :
    ¬ fEq posetProd qp (aFlat r₁) (aFlat r₂) := by
  intro hfe
  obtain ⟨F, hF, hqpF⟩ := exists_baseGen_below qp
  have heq := (truth_eq truthSetup_VG hF.fil (bg_pmeets hF)
    ⟨_, aFlat_mem_ch r₁, rfl⟩ ⟨_, aFlat_mem_ch r₂, rfl⟩).mpr ⟨qp, hqpF, hfe⟩
  have heq' : evalC posetQ CH (Prod.fst '' F) (cohenQ r₁) =
      evalC posetQ CH (Prod.fst '' F) (cohenQ r₂) :=
    (bg_evalProd_aFlat hF r₁).symm.trans (heq.trans (bg_evalProd_aFlat hF r₂))
  exact hne (bg_cohen_inj hF heq')

private lemma fMem_checkPQ_lift {q : CondQ} (p : CondP) {σ ξ : ZFSet.{0}}
    (hσ : σ ∈ CH) (hξ : ξ ∈ CH) (hfm : fMem posetQ q σ ξ) :
    fMem posetProd (q, p) (flat (checkPQ σ)) (flat (checkPQ ξ)) := by
  intro r hr
  obtain ⟨F, hF, hrF⟩ := exists_baseGen_below r
  have hqH : q ∈ Prod.fst '' F := ⟨(q, r.2), hF.fil.2.1 hrF ⟨hr.1, leP_refl r.2⟩, rfl⟩
  have hmem := (truth_mem truthSetup_HS (bg_hfil hF) (bg_hmeets hF) hσ hξ).mpr ⟨q, hqH, hfm⟩
  rw [← bg_valG_checkPQ hF hσ, ← bg_valG_checkPQ hF hξ,
    bg_valG_eq_evalProd hF (ch_checkPQ hσ), bg_valG_eq_evalProd hF (ch_checkPQ hξ)] at hmem
  obtain ⟨s₁, hs₁F, hfm'⟩ := (truth_mem truthSetup_VG hF.fil (bg_pmeets hF)
    ⟨_, ch_checkPQ hσ, rfl⟩ ⟨_, ch_checkPQ hξ, rfl⟩).mp hmem
  obtain ⟨s, _, hsr, hss₁⟩ := hF.fil.2.2 hrF hs₁F
  obtain ⟨t, hts, hw⟩ := hfm' s hss₁
  exact ⟨t, posetProd.le_trans hts hsr, hw⟩

private noncomputable def BGset : ZFSet.{0} := valG (evalH bGQ)
private noncomputable def CGset : ZFSet.{0} := valG (evalH cGQ)

private lemma mem_BGset_iff (x : ZFSet.{0}) :
    x ∈ BGset ↔ ∃ r : ℚ, leftP r ∈ G0fil ∧ x = aElem r := by
  rw [BGset, valG_evalH_eq_evalProd ch_bGQ]
  change x ∈ evalC posetProd (flat '' CH) FG (flat bGQ) ↔ _
  rw [bg_mem_bGQ fg_base x]
  exact ⟨fun ⟨r, hr, hx⟩ => ⟨r, hr, hx.trans (evalProd_aFlat r)⟩,
    fun ⟨r, hr, hx⟩ => ⟨r, hr, hx.trans (evalProd_aFlat r).symm⟩⟩

private lemma mem_CGset_iff (x : ZFSet.{0}) :
    x ∈ CGset ↔ ∃ r : ℚ, rightP r ∈ G0fil ∧ x = aElem r := by
  rw [CGset, mem_valG_iff]
  constructor
  · rintro ⟨s, pv, hm, hpG, rfl⟩
    obtain ⟨_, _, _, _, hcm, hwe⟩ := (mem_evalC_iff posetQ CH Hfil cGQ _).mp hm
    obtain ⟨r, he⟩ := ZFSet.mem_range.mp hcm
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he.symm
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp
      (hwe.trans (evalH_pairQ (ch_checkPQ (ch_cohenQ r)) (ch_iotaQ (rightP r))))
    exact ⟨r, (mem_Gfil_iotaH _).mp hpG, valG_evalH_checkPQ (ch_cohenQ r)⟩
  · rintro ⟨r, hrG, rfl⟩
    exact ⟨_, _, (mem_evalC_iff posetQ CH Hfil cGQ _).mpr
        ⟨pairQ (checkPQ (cohenQ r)) (iotaQ (rightP r)),
          ch_pairQ (ch_checkPQ (ch_cohenQ r)) (ch_iotaQ (rightP r)),
          oneQ, hfil_filter.1, ZFSet.mem_range_self r,
          (evalH_pairQ (ch_checkPQ (ch_cohenQ r)) (ch_iotaQ (rightP r))).symm⟩,
      ⟨rightP r, hrG, rfl⟩, (valG_evalH_checkPQ (ch_cohenQ r)).symm⟩

private lemma BG_CG_card (k : ℕ) :
    ∃ B C : Finset ℚ, k ≤ B.card ∧ k ≤ C.card ∧
      (∀ r ∈ B, aElem r ∈ BGset) ∧ (∀ r ∈ C, aElem r ∈ CGset) := by
  obtain ⟨⟨q, p⟩, hqp, hkB, hkC⟩ := fg_meets _ (Or.inr ⟨k, rfl⟩)
  have hpG : p ∈ G0fil := ⟨(q, p), hqp, rfl⟩
  exact ⟨p.1.1, p.1.2, hkB, hkC,
    fun r hr => (mem_BGset_iff _).mpr
      ⟨r, g0_up hpG ⟨Finset.singleton_subset_iff.mpr hr, Finset.empty_subset _⟩, rfl⟩,
    fun r hr => (mem_CGset_iff _).mpr
      ⟨r, g0_up hpG ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr hr⟩, rfl⟩⟩

private lemma BG_CG_disjoint (x : ZFSet.{0}) : ¬ (x ∈ BGset ∧ x ∈ CGset) := by
  rintro ⟨hB, hC⟩
  obtain ⟨r₁, h1, rfl⟩ := (mem_BGset_iff x).mp hB
  obtain ⟨r₂, h2, he⟩ := (mem_CGset_iff _).mp hC
  obtain rfl := aElem_injective he
  obtain ⟨p, _, hp1, hp2⟩ := g0_dir h1 h2
  exact Finset.disjoint_left.mp p.2 (hp1.1 (Finset.mem_singleton_self r₁))
    (hp2.2 (Finset.mem_singleton_self r₁))

private lemma BG_CG_cover (x : ZFSet.{0}) (hx : x ∈ Aset) : x ∈ BGset ∨ x ∈ CGset := by
  obtain ⟨r, rfl⟩ := (mem_Aset_iff x).mp hx
  obtain ⟨⟨q, p⟩, hqp, hor⟩ := fg_meets _ (Or.inl (Or.inr ⟨r, rfl⟩))
  have hpG : p ∈ G0fil := ⟨(q, p), hqp, rfl⟩
  exact hor.elim
    (fun h => Or.inl ((mem_BGset_iff _).mpr
      ⟨r, g0_up hpG ⟨Finset.singleton_subset_iff.mpr h, Finset.empty_subset _⟩, rfl⟩))
    (fun h => Or.inr ((mem_CGset_iff _).mpr
      ⟨r, g0_up hpG ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr h⟩, rfl⟩))

private def svGraphForm : Formula 1 :=
  .all (.all (.all (.imp (mapVar ![1, 2, 0] pairMemForm)
    (.imp (mapVar ![1, 3, 0] pairMemForm) (.eq 2 3)))))

private def surjGraphForm : Formula 3 :=
  .all (.imp (.mem 3 2) (fEx (fAnd (.mem 4 1) (fEx (fAnd (isPairForm 4 3 5) (.mem 5 0))))))

private lemma bg_sv_contra {F₂ : Set (CondQ × CondP)} (hF₂ : IsBaseGen F₂)
    {q₄ : CondQ} {p₄ : CondP} (hm4F : (q₄, p₄) ∈ F₂)
    {η : ZFSet.{0}} (hηC : η ∈ CH)
    (hfsv : ForceVG svGraphForm (q₄, p₄) (flat ∘ ![η]))
    {u x x' : ℚ} (hxx' : x ≠ x')
    (hfx : ForceVG pairMemForm (q₄, p₄) ![aFlat u, aFlat x, flat η])
    (hfx' : ForceVG pairMemForm (q₄, p₄) ![aFlat u, aFlat x', flat η]) : False := by
  let evP₂ := evalC posetProd (flat '' CH) F₂
  let U₂ := evP₂ '' (flat '' CH)
  have hsat_sv₂ := (truth_sat (fun _ ⟨τ, hτ, e⟩ => ⟨τ, ch_isHS τ hτ, e.symm⟩) truthSetup_VG
    hF₂.fil (bg_pmeets hF₂) svGraphForm (flat ∘ ![η])
    (Fin.forall_fin_one.mpr ⟨η, hηC, rfl⟩)).mpr ⟨(q₄, p₄), hm4F, hfsv⟩
  have eval_pm : ∀ (z : ℚ), ForceVG pairMemForm (q₄, p₄) ![aFlat u, aFlat z, flat η] →
      ZFSet.pair (evP₂ (aFlat u)) (evP₂ (aFlat z)) ∈ evP₂ (flat η) := fun z hfz => by
    have hs := (truth_sat (fun _ ⟨τ, hτ, e⟩ => ⟨τ, ch_isHS τ hτ, e.symm⟩) truthSetup_VG
      hF₂.fil (bg_pmeets hF₂) pairMemForm ![aFlat u, aFlat z, flat η]
      (fun i => by
        fin_cases i
        · exact ⟨_, aFlat_mem_ch u, rfl⟩
        · exact ⟨_, aFlat_mem_ch z, rfl⟩
        · exact ⟨η, hηC, rfl⟩)).mpr ⟨(q₄, p₄), hm4F, hfz⟩
    have hc : (evP₂ ∘ ![aFlat u, aFlat z, flat η]) =
        ![evP₂ (aFlat u), evP₂ (aFlat z), evP₂ (flat η)] := by
      funext i; fin_cases i <;> rfl
    rw [hc] at hs
    exact (sat_pairMemForm bg_trans_P (bg_upair_P hF₂)
      ⟨_, ⟨_, aFlat_mem_ch u, rfl⟩, rfl⟩ ⟨_, ⟨_, aFlat_mem_ch z, rfl⟩, rfl⟩
      ⟨_, ⟨η, hηC, rfl⟩, rfl⟩).mp hs
  have hm_ux := eval_pm x hfx
  have hm_ux' := eval_pm x' hfx'
  have huU₂ : evP₂ (aFlat u) ∈ U₂ := ⟨_, ⟨_, aFlat_mem_ch u, rfl⟩, rfl⟩
  have hxU₂ : evP₂ (aFlat x) ∈ U₂ := ⟨_, ⟨_, aFlat_mem_ch x, rfl⟩, rfl⟩
  have hx'U₂ : evP₂ (aFlat x') ∈ U₂ := ⟨_, ⟨_, aFlat_mem_ch x', rfl⟩, rfl⟩
  have hηU₂ : evP₂ (flat η) ∈ U₂ := ⟨_, ⟨η, hηC, rfl⟩, rfl⟩
  let ρ3 : Fin 4 → ZFSet.{0} :=
    Fin.snoc (Fin.snoc (Fin.snoc (evP₂ ∘ flat ∘ ![η]) (evP₂ (aFlat u)))
      (evP₂ (aFlat x))) (evP₂ (aFlat x'))
  have hv1 : ρ3 ∘ (![1, 2, 0] : Fin 3 → Fin 4) =
      ![evP₂ (aFlat u), evP₂ (aFlat x), evP₂ (flat η)] := by
    funext i; fin_cases i <;> rfl
  have hv2 : ρ3 ∘ (![1, 3, 0] : Fin 3 → Fin 4) =
      ![evP₂ (aFlat u), evP₂ (aFlat x'), evP₂ (flat η)] := by
    funext i; fin_cases i <;> rfl
  have h1 : Sat U₂ (mapVar ![1, 2, 0] pairMemForm) ρ3 := by
    rw [sat_mapVar, hv1]
    exact (sat_pairMemForm bg_trans_P (bg_upair_P hF₂) huU₂ hxU₂ hηU₂).mpr hm_ux
  have h2 : Sat U₂ (mapVar ![1, 3, 0] pairMemForm) ρ3 := by
    rw [sat_mapVar, hv2]
    exact (sat_pairMemForm bg_trans_P (bg_upair_P hF₂) huU₂ hx'U₂ hηU₂).mpr hm_ux'
  have heq₂ : evP₂ (aFlat x) = evP₂ (aFlat x') :=
    hsat_sv₂ (evP₂ (aFlat u)) huU₂ (evP₂ (aFlat x)) hxU₂ (evP₂ (aFlat x')) hx'U₂ h1 h2
  exact hxx' (bg_cohen_inj hF₂ ((bg_evalProd_aFlat hF₂ x).symm.trans
    (heq₂.trans (bg_evalProd_aFlat hF₂ x'))))

private lemma bg_extract_u {ξ η : ZFSet.{0}} (hξC : ξ ∈ CH) (hηC : η ∈ CH)
    {q₁ : CondQ} {p₁ : CondP} {x : ℚ}
    (hfsu : ForceVG surjGraphForm (q₁, p₁) (flat ∘ ![η, bGQ, checkPQ ξ]))
    (hfm : fMem posetQ q₁ (cohenQ x) ξ) :
    ∃ q₃ : CondQ, ∃ p₃ : CondP, ∃ u : ℚ,
      posetProd.le (q₃, p₃) (q₁, p₁) ∧ u ∈ p₃.1.1 ∧
      ForceVG pairMemForm (q₃, p₃) ![aFlat u, aFlat x, flat η] := by
  have hρC : ∀ i : Fin 3, (![η, bGQ, checkPQ ξ] : Fin 3 → ZFSet.{0}) i ∈ CH := fun i => by
    fin_cases i; exact hηC; exact ch_bGQ; exact ch_checkPQ hξC
  have hfx1 : fMem posetProd (q₁, p₁) (aFlat x) (flat (checkPQ ξ)) :=
    fMem_checkPQ_lift p₁ (ch_cohenQ x) hξC hfm
  obtain ⟨F₁, hF₁, hm1F⟩ := exists_baseGen_below (q₁, p₁)
  let evP₁ := evalC posetProd (flat '' CH) F₁
  let U₁ := evP₁ '' (flat '' CH)
  have hsat_su₁ := (truth_sat (fun _ ⟨τ, hτ, e⟩ => ⟨τ, ch_isHS τ hτ, e.symm⟩) truthSetup_VG
    hF₁.fil (bg_pmeets hF₁) surjGraphForm (flat ∘ ![η, bGQ, checkPQ ξ])
    (fun i => ⟨_, hρC i, rfl⟩)).mpr
    ⟨(q₁, p₁), hm1F, hfsu⟩
  have hx_in₁ := (truth_mem truthSetup_VG hF₁.fil (bg_pmeets hF₁)
    ⟨_, aFlat_mem_ch x, rfl⟩ ⟨_, ch_checkPQ hξC, rfl⟩).mpr ⟨(q₁, p₁), hm1F, hfx1⟩
  have hex₁ := hsat_su₁ (evP₁ (aFlat x)) ⟨aFlat x, ⟨_, aFlat_mem_ch x, rfl⟩, rfl⟩
    (by dsimp only [Sat]; exact hx_in₁)
  rw [sat_fEx] at hex₁; obtain ⟨xv, hxvU, hxa₁⟩ := hex₁
  rw [sat_fAnd] at hxa₁; obtain ⟨hxvB, hpe₁⟩ := hxa₁
  obtain ⟨u, huG₁, rfl⟩ := (bg_mem_bGQ hF₁ xv).mp hxvB
  rw [sat_fEx] at hpe₁; obtain ⟨pv, hpvU, hpa₁⟩ := hpe₁
  rw [sat_fAnd] at hpa₁
  have hpve : pv = ZFSet.pair (evP₁ (aFlat u)) (evP₁ (aFlat x)) :=
    (sat_isPairForm bg_trans_P (bg_upair_P hF₁) hxvU
      ⟨_, ⟨_, aFlat_mem_ch x, rfl⟩, rfl⟩ hpvU).mp hpa₁.1
  have hpa₁m : pv ∈ evP₁ (flat η) := hpa₁.2
  rw [hpve] at hpa₁m
  have hc₁ : (evP₁ ∘ ![aFlat u, aFlat x, flat η]) =
      ![evP₁ (aFlat u), evP₁ (aFlat x), evP₁ (flat η)] := by
    funext i; fin_cases i <;> rfl
  have hsat_pm₁ : Sat U₁ pairMemForm (evP₁ ∘ ![aFlat u, aFlat x, flat η]) := by
    rw [hc₁]
    exact (sat_pairMemForm bg_trans_P (bg_upair_P hF₁) hxvU
      ⟨_, ⟨_, aFlat_mem_ch x, rfl⟩, rfl⟩ ⟨_, ⟨η, hηC, rfl⟩, rfl⟩).mpr hpa₁m
  obtain ⟨r_pm, hrpmF, hfpm_ux⟩ := (truth_sat (fun _ ⟨τ, hτ, e⟩ => ⟨τ, ch_isHS τ hτ, e.symm⟩)
    truthSetup_VG hF₁.fil (bg_pmeets hF₁) pairMemForm ![aFlat u, aFlat x, flat η]
    (fun i => by
      fin_cases i
      · exact ⟨_, aFlat_mem_ch u, rfl⟩
      · exact ⟨_, aFlat_mem_ch x, rfl⟩
      · exact ⟨η, hηC, rfl⟩)).mp hsat_pm₁
  have hluF : (oneQ, leftP u) ∈ F₁ :=
    (bg_mem_iff hF₁ oneQ (leftP u)).mpr ⟨(bg_hfil hF₁).1, huG₁⟩
  obtain ⟨⟨q₃, p₃⟩, _, h31, h3pm, h3lu⟩ := filter_compat3 hF₁.fil hm1F hrpmF hluF
  exact ⟨q₃, p₃, u, h31, h3lu.2.1 (Finset.mem_singleton_self u), Force_mono h3pm hfpm_ux⟩

private lemma bg_not_equinum_aux (hBV : BGset ∈ VGmod)
    {ξ : ZFSet.{0}} (hξC : ξ ∈ CH) (hXinf : {r : ℚ | aElem r ∈ evalH ξ}.Infinite)
    {η : ZFSet.{0}} (hηC : η ∈ CH)
    (hhbij : IsBijectionGraph (evalProd (flat η)) BGset (evalH ξ)) : False := by
  obtain ⟨Sξ, _⟩ := isHS_supp (ch_isHS ξ hξC)
  obtain ⟨Sη, hSη⟩ := isHS_supp (ch_isHS η hηC)
  let S₀ : Finset ℚ := Sξ ∪ Sη
  let surjForm := surjGraphForm
  have hupVG : ∀ a ∈ VGmod, ∀ b ∈ VGmod, ({a, b} : ZFSet.{0}) ∈ VGmod :=
    fun _ a _ b => vgmod_upair a b
  have hρC : ∀ i : Fin 3, (![η, bGQ, checkPQ ξ] : Fin 3 → ZFSet.{0}) i ∈ CH := fun i => by
    fin_cases i; exact hηC; exact ch_bGQ; exact ch_checkPQ hξC
  have hηV : evalProd (flat η) ∈ VGmod := by
    rw [VGmod_eq_evalProd]; exact ⟨_, ⟨η, hηC, rfl⟩, rfl⟩
  have hsat_sv : Sat (evalProd '' (flat '' CH)) svGraphForm (evalProd ∘ flat ∘ ![η]) := by
    rw [← VGmod_eq_evalProd]
    intro x hx y₁ hy₁ y₂ hy₂ h1 h2
    rw [sat_mapVar] at h1 h2
    have e1 : (Fin.snoc (Fin.snoc (Fin.snoc (evalProd ∘ flat ∘ ![η]) x) y₁) y₂) ∘
        (![1, 2, 0] : Fin 3 → Fin 4) = ![x, y₁, evalProd (flat η)] := by
      funext i; fin_cases i <;> rfl
    have e2 : (Fin.snoc (Fin.snoc (Fin.snoc (evalProd ∘ flat ∘ ![η]) x) y₁) y₂) ∘
        (![1, 3, 0] : Fin 3 → Fin 4) = ![x, y₂, evalProd (flat η)] := by
      funext i; fin_cases i <;> rfl
    rw [e1] at h1; rw [e2] at h2
    exact hhbij.1.2.2 x y₁ y₂
      ((sat_pairMemForm vgmod_trans hupVG hx hy₁ hηV).mp h1)
      ((sat_pairMemForm vgmod_trans hupVG hx hy₂ hηV).mp h2)
  have hsat_surj : Sat (evalProd '' (flat '' CH)) surjForm
      (evalProd ∘ flat ∘ ![η, bGQ, checkPQ ξ]) := by
    rw [← VGmod_eq_evalProd]
    have he1 : evalProd (flat bGQ) = BGset := (valG_evalH_eq_evalProd ch_bGQ).symm
    have he2 : evalProd (flat (checkPQ ξ)) = evalH ξ :=
      (valG_evalH_eq_evalProd (ch_checkPQ hξC)).symm.trans (valG_evalH_checkPQ hξC)
    intro y hy hyX
    change y ∈ evalProd (flat (checkPQ ξ)) at hyX; rw [he2] at hyX
    obtain ⟨x, hxB, hxy⟩ := hhbij.2.2 y hyX
    have hxVG : x ∈ VGmod := vgmod_trans hBV hxB
    have hpVG : ZFSet.pair x y ∈ VGmod := zf_pair_mem vgmod_modelsZF vgmod_trans hxVG hy
    rw [sat_fEx]; refine ⟨x, hxVG, ?_⟩
    rw [sat_fAnd]; refine ⟨by change x ∈ evalProd (flat bGQ); rwa [he1], ?_⟩
    rw [sat_fEx]; refine ⟨ZFSet.pair x y, hpVG, ?_⟩
    rw [sat_fAnd]; refine ⟨?_, hxy⟩
    exact (sat_isPairForm vgmod_trans hupVG hxVG hy hpVG).mpr rfl
  obtain ⟨qp_sv, hqpsv, hfsv⟩ := (vg_sat svGraphForm (Fin.forall_fin_one.mpr hηC)).mp hsat_sv
  obtain ⟨qp_su, hqpsu, hfsu⟩ := (vg_sat surjForm hρC).mp hsat_surj
  obtain ⟨⟨q₀, p₀⟩, hqp₀, h0sv, h0su⟩ := fg_filter.2.2 hqpsv hqpsu
  let Avoid0 : Finset ℚ := S₀ ∪ qDom q₀ ∪ p₀.1.1 ∪ p₀.1.2
  obtain ⟨x, hxX, hxAv⟩ := (hXinf.sdiff Avoid0.finite_toSet).nonempty
  obtain ⟨q', hq'H, hfmH⟩ := (h_mem (ch_cohenQ x) hξC).mp hxX
  obtain ⟨q₁, _, hq₁₀, hq₁'⟩ := hfil_filter.2.2 ⟨(q₀, p₀), hqp₀, rfl⟩ hq'H
  have hxp₀ : x ∉ p₀.1.1 := fun hm => hxAv (by simp [Avoid0, hm])
  let p₁ : CondP := ⟨(p₀.1.1, insert x p₀.1.2), Finset.disjoint_insert_right.mpr ⟨hxp₀, p₀.2⟩⟩
  have hle10 : posetProd.le (q₁, p₁) (q₀, p₀) :=
    ⟨hq₁₀, Finset.Subset.rfl, Finset.subset_insert _ _⟩
  -- Pick a pointed generic filter `F₁ ∋ (q₁, p₁)` to extract `u ∈ p₃.1.1` and
  -- `ForceVG pairMemForm (q₃, p₃) ![aFlat u, aFlat x, flat η]` in 10 lines!
  obtain ⟨q₃, p₃, u, h31, hup₃, hfpm_ux⟩ := bg_extract_u hξC hηC
    (Force_mono (posetProd.le_trans hle10 h0su) hfsu) (fMem_mono hq₁' hfmH)
  have hxp₃ : x ∈ p₃.1.2 := h31.2.2 (Finset.mem_insert_self x _)
  have hux : u ≠ x := fun he => Finset.disjoint_left.mp p₃.2 hup₃ (he ▸ hxp₃)
  have hxS₀ : x ∉ S₀ := fun hm =>
    hxAv (Finset.mem_coe.mpr (by simp only [Avoid0, Finset.mem_union]; tauto))
  let Base : Finset ℚ := qDom q₃ ∪ p₃.1.1 ∪ p₃.1.2
  let Fset : Finset ℚ := (S₀ ∪ Base ∪ {u}).erase x
  let Bad : Finset ℚ := S₀ ∪ Base ∪ {u, x}
  obtain ⟨g, x', hgF, hgx, hx'Bad⟩ := exists_gpl_move Fset Bad x (Finset.notMem_erase x _)
  have hxx' : x ≠ x' := fun he => hx'Bad (by simp [Bad, ← he])
  obtain ⟨⟨q₄, p₄⟩, h4L, h4R⟩ := compat_move_point q₃ p₃ g x
    (fun r hr => by
      obtain ⟨hrne, hrB⟩ := Finset.mem_erase.mp hr
      exact hgF r (Finset.mem_erase.mpr ⟨hrne, by simp only [Finset.mem_union]; tauto⟩))
    (fun hm => hx'Bad (by rw [← hgx]; simp only [Bad, Finset.mem_union]; tauto))
  have hgη : actProd g (flat η) = flat η := by
    rw [actProd_flat g (ch_isHS η hηC), hSη g fun s hs =>
      hgF s (Finset.mem_erase.mpr ⟨fun he => hxS₀ (he ▸ Finset.mem_union_right _ hs),
        by simp only [S₀, Finset.mem_union]; tauto⟩)]
  have hgu : actProd g (aFlat u) = aFlat u := by
    rw [actProd_aFlat, hgF u (Finset.mem_erase.mpr ⟨hux, by simp⟩)]
  have hgx' : actProd g (aFlat x) = aFlat x' := by rw [actProd_aFlat, hgx]
  have hfpm_ux' : ForceVG pairMemForm ((gplAutProd g).toEquiv (q₃, p₃))
      ![aFlat u, aFlat x', flat η] := by
    have := (ForceVG_act g pairMemForm (q₃, p₃) ![aFlat u, aFlat x, flat η]).mpr
      hfpm_ux
    have hv : (actProd g ∘ ![aFlat u, aFlat x, flat η]) = ![aFlat u, aFlat x', flat η] :=
      funext fun i => by fin_cases i; exact hgu; exact hgx'; exact hgη
    rwa [hv] at this
  have h4sv : posetProd.le (q₄, p₄) qp_sv :=
    posetProd.le_trans h4L (posetProd.le_trans h31 (posetProd.le_trans hle10 h0sv))
  obtain ⟨F₂, hF₂, hm4F⟩ := exists_baseGen_below (q₄, p₄)
  exact bg_sv_contra hF₂ hm4F hηC (Force_mono h4sv hfsv) hxx'
    (Force_mono h4L hfpm_ux) (Force_mono h4R hfpm_ux')

/-- Theorem 1: `VGmod` adds a new isomorphism type of two-piece partition of `Aset`. -/
private lemma new_two_piece_partition :
    ∃ I Q : ZFSet.{0}, IsTwoPiecePartitionIn VGmod Aset I Q ∧
      ∀ J Q₀ : ZFSet.{0}, IsPartitionIn Vmod Aset J Q₀ →
        ¬ ArePartitionsIsoIn VGmod I Q J Q₀ := by
  have hBV : BGset ∈ VGmod := vg_mem_of_ch ch_bGQ
  have hCV : CGset ∈ VGmod := vg_mem_of_ch ch_cGQ
  have h0V : (∅ : ZFSet.{0}) ∈ VGmod := Vmod_subset_VGmod ⟨∅, ch_empty, evalH_empty⟩
  have h1V : oneOrd ∈ VGmod :=
    Vmod_subset_VGmod ⟨checkNatQ 1, ch_checkNatQ 1, (evalH_checkNatQ 1).trans natOrd_one⟩
  have h2V : twoOrd ∈ VGmod :=
    Vmod_subset_VGmod ⟨checkNatQ 2, ch_checkNatQ 2, (evalH_checkNatQ 2).trans natOrd_two⟩
  let Q : ZFSet.{0} := {ZFSet.pair ∅ BGset, ZFSet.pair oneOrd CGset}
  have hQV : Q ∈ VGmod := vgmod_upair
    (zf_pair_mem vgmod_modelsZF vgmod_trans h0V hBV)
    (zf_pair_mem vgmod_modelsZF vgmod_trans h1V hCV)
  have hpart : IsTwoPiecePartitionIn VGmod Aset twoOrd Q := by
    refine ⟨⟨h2V, hQV, ?_, ?_, ?_, ?_, ?_, ?_⟩, equinum_refl vgmod_modelsZF vgmod_trans h2V⟩
    · intro z hz; rcases ZFSet.mem_pair.mp hz with rfl | rfl
      · exact ⟨∅, by simp [twoOrd], BGset, hBV, fun x hx => by
          obtain ⟨r, _, rfl⟩ := (mem_BGset_iff x).mp hx; exact (mem_Aset_iff _).mpr ⟨r, rfl⟩, rfl⟩
      · exact ⟨oneOrd, by simp [twoOrd], CGset, hCV, fun x hx => by
          obtain ⟨r, _, rfl⟩ := (mem_CGset_iff x).mp hx; exact (mem_Aset_iff _).mpr ⟨r, rfl⟩, rfl⟩
    · intro i hi; rcases ZFSet.mem_pair.mp hi with rfl | rfl
      · exact ⟨BGset, hBV, by simp [Q]⟩
      · exact ⟨CGset, hCV, by simp [Q]⟩
    · intro _ _ _ h1 h2
      simp only [Q, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨he, rfl⟩ | ⟨he, rfl⟩
      · rfl
      · exact False.elim (zero_ne_oneOrd he)
      · exact False.elim (zero_ne_oneOrd he.symm)
      · rfl
    · intro _ _ _ hiX
      obtain ⟨B, C, hB1, hC1, hBm, hCm⟩ := BG_CG_card 1
      obtain ⟨rB, hrB⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
      obtain ⟨rC, hrC⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
      simp only [Q, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj] at hiX
      rcases hiX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨aElem rB, hBm rB hrB⟩
      · exact ⟨aElem rC, hCm rC hrC⟩
    · intro _ _ _ _ _ _ a h1 h2 ha1 ha2
      simp only [Q, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (BG_CG_disjoint a ⟨ha1, ha2⟩)
      · exact False.elim (BG_CG_disjoint a ⟨ha2, ha1⟩)
      · rfl
    · intro a ha; rcases BG_CG_cover a ha with hB | hC
      · exact ⟨∅, by simp [twoOrd], BGset, by simp [Q], hB⟩
      · exact ⟨oneOrd, by simp [twoOrd], CGset, by simp [Q], hC⟩
  refine ⟨twoOrd, Q, hpart, ?_⟩
  rintro J Q₀ ⟨_, _, hQ₀sub, hQ₀tot, _, _, _, _⟩ ⟨f, _, ⟨⟨_, hftot, _⟩, _, _⟩, hfiso⟩
  obtain ⟨j, hjJ, h0j⟩ := hftot ∅ (by simp [twoOrd])
  obtain ⟨X, hXV, hjX⟩ := hQ₀tot j hjJ
  have hXA : X ⊆ Aset := by
    obtain ⟨_, _, _, _, hsub, he⟩ := hQ₀sub _ hjX; exact (ZFSet.pair_inj.mp he).2 ▸ hsub
  obtain ⟨h, hhVG, hhbij⟩ := hfiso ∅ (by simp [twoOrd]) j hjJ BGset X h0j (by simp [Q]) hjX
  -- `{r : ℚ | aElem r ∈ X}` is infinite:
  have hXinf : {r : ℚ | aElem r ∈ X}.Infinite := by
    intro hfin
    let T : Finset ℚ := hfin.toFinset
    obtain ⟨B, _, hkB, _, hBm, _⟩ := BG_CG_card (T.card + 1)
    have hmap : ∀ r : B, ∃ t : T, ZFSet.pair (aElem r.1) (aElem t.1) ∈ h := fun ⟨r, hr⟩ => by
      obtain ⟨y, hyX, hry⟩ := hhbij.1.2.1 (aElem r) (hBm r hr)
      obtain ⟨t, rfl⟩ := (mem_Aset_iff y).mp (hXA hyX)
      exact ⟨⟨t, hfin.mem_toFinset.mpr hyX⟩, hry⟩
    choose fn hfn using hmap
    have hinj : Function.Injective fn := fun r₁ r₂ he =>
      Subtype.ext (aElem_injective (hhbij.2.1 _ _ _ (hfn r₁) (he ▸ hfn r₂)))
    have hle : B.card ≤ T.card := by simpa using Fintype.card_le_of_injective fn hinj
    omega
  obtain ⟨ξ, hξC, rfl⟩ := hXV
  rw [VGmod_eq_evalProd] at hhVG; obtain ⟨_, ⟨η, hηC, rfl⟩, rfl⟩ := hhVG
  exact bg_not_equinum_aux hBV hξC hXinf hηC hhbij

private lemma pairs_piece_supp_aux {κ : ZFSet.{0}} (hκC : κ ∈ CH)
    {S₀ : Finset ℚ} (hS₀ : HasSupp S₀ κ)
    (hK_disj : ∀ X₁ ∈ evalProd (flat κ), ∀ X₂ ∈ evalProd (flat κ),
      ∀ a, a ∈ X₁ → a ∈ X₂ → X₁ = X₂) :
    ∀ x y : ℚ, x ≠ y →
      ({aElem x, aElem y} : ZFSet.{0}) ∈ evalProd (flat κ) → x ∈ S₀ ∧ y ∈ S₀ := by
  let upMemForm : Formula 3 := fEx (fAnd (isUpairForm 0 1 3) (.mem 3 2))
  let disjKForm : Formula 1 :=
    .all (.all (.all (.imp (.mem 1 0) (.imp (.mem 2 0)
      (.imp (.mem 3 1) (.imp (.mem 3 2) (.eq 1 2)))))))
  have hsat_disj : Sat (evalProd '' (flat '' CH)) disjKForm (evalProd ∘ flat ∘ ![κ]) := by
    rw [← VGmod_eq_evalProd]
    intro X₁ _ X₂ _ a _ h1 h2 ha1 ha2; exact hK_disj X₁ h1 X₂ h2 a ha1 ha2
  obtain ⟨qp₀, hqp₀, hfdisj⟩ := (vg_sat disjKForm (Fin.forall_fin_one.mpr hκC)).mp hsat_disj
  have hpair_in_S₀ : ∀ x y : ℚ, x ≠ y →
      ({aElem x, aElem y} : ZFSet.{0}) ∈ evalProd (flat κ) → x ∈ S₀ ∧ y ∈ S₀ := by
    have hright : ∀ x y : ℚ, x ≠ y →
        ({aElem x, aElem y} : ZFSet.{0}) ∈ evalProd (flat κ) → y ∈ S₀ := by
      intro x y hxy hmem
      by_contra hyS
      have hρ3 : ∀ i : Fin 3,
          (![checkPQ (cohenQ x), checkPQ (cohenQ y), κ] : Fin 3 → ZFSet.{0}) i ∈ CH := fun i => by
        fin_cases i; exact aFlat_mem_ch x; exact aFlat_mem_ch y; exact hκC
      have hsat_xy : Sat (evalProd '' (flat '' CH)) upMemForm
          (evalProd ∘ flat ∘ ![checkPQ (cohenQ x), checkPQ (cohenQ y), κ]) := by
        rw [← VGmod_eq_evalProd, sat_fEx]
        have hxV : aElem x ∈ VGmod := Vmod_subset_VGmod ⟨cohenQ x, ch_cohenQ x, rfl⟩
        have hyV : aElem y ∈ VGmod := Vmod_subset_VGmod ⟨cohenQ y, ch_cohenQ y, rfl⟩
        have huV : ({aElem x, aElem y} : ZFSet.{0}) ∈ VGmod := vgmod_upair hxV hyV
        refine ⟨{aElem x, aElem y}, huV, ?_⟩
        rw [sat_fAnd]; refine ⟨?_, hmem⟩
        have e0 : evalProd (aFlat x) = aElem x := evalProd_aFlat x
        have e1 : evalProd (aFlat y) = aElem y := evalProd_aFlat y
        exact (sat_isUpairForm vgmod_trans (e0.symm ▸ hxV) (e1.symm ▸ hyV) huV).mpr
          (by change {aElem x, aElem y} = {evalProd (aFlat x), evalProd (aFlat y)}; rw [e0, e1])
      obtain ⟨qp₁, hqp₁, hfxy⟩ := (vg_sat upMemForm hρ3).mp hsat_xy
      obtain ⟨⟨q₁, p₁⟩, _, h10, h11⟩ := fg_filter.2.2 hqp₀ hqp₁
      let Base : Finset ℚ := qDom q₁ ∪ p₁.1.1 ∪ p₁.1.2
      let Fset : Finset ℚ := (S₀ ∪ Base ∪ {x}).erase y
      let Bad : Finset ℚ := S₀ ∪ Base ∪ {x, y}
      obtain ⟨g, y', hgF, hgy, hy'Bad⟩ := exists_gpl_move Fset Bad y (Finset.notMem_erase y _)
      have hyy' : y ≠ y' := fun he => hy'Bad (by simp [Bad, ← he])
      have hxy' : x ≠ y' := fun he => hy'Bad (by simp [Bad, ← he])
      obtain ⟨⟨q₂, p₂⟩, h2L, h2R⟩ := compat_move_point q₁ p₁ g y
        (fun r hr => by
          obtain ⟨hrne, hrB⟩ := Finset.mem_erase.mp hr
          exact hgF r (Finset.mem_erase.mpr
            ⟨hrne, by simp only [Finset.mem_union]; tauto⟩))
        (fun hm => hy'Bad (by rw [← hgy]; simp only [Bad, Finset.mem_union]; tauto))
      have hgκ : actProd g (flat κ) = flat κ := by
        rw [actProd_flat g (ch_isHS κ hκC), hS₀ g fun s hs =>
          hgF s (Finset.mem_erase.mpr ⟨fun he => hyS (he ▸ hs), by simp [hs]⟩)]
      have hgx : actProd g (aFlat x) = aFlat x := by
        rw [actProd_aFlat, hgF x (Finset.mem_erase.mpr ⟨hxy, by simp⟩)]
      have hgy' : actProd g (aFlat y) = aFlat y' := by rw [actProd_aFlat, hgy]
      have hfxy' : ForceVG upMemForm ((gplAutProd g).toEquiv (q₁, p₁))
          ![aFlat x, aFlat y', flat κ] := by
        have := (ForceVG_act g upMemForm (q₁, p₁)
          (flat ∘ ![checkPQ (cohenQ x), checkPQ (cohenQ y), κ])).mpr (Force_mono h11 hfxy)
        have hv : (actProd g ∘ flat ∘ ![checkPQ (cohenQ x), checkPQ (cohenQ y), κ]) =
            ![aFlat x, aFlat y', flat κ] :=
          funext fun i => by fin_cases i; exact hgx; exact hgy'; exact hgκ
        rwa [hv] at this
      -- Evaluate in a pointed generic filter `F₂ ∋ (q₂, p₂)`: disjointness forces `y' ∈ {x, y}`!
      obtain ⟨F₂, hF₂, hm2F⟩ := exists_baseGen_below (q₂, p₂)
      let evP₂ := evalC posetProd (flat '' CH) F₂
      have hsat_d₂ := (truth_sat (fun _ ⟨τ, hτ, e⟩ => ⟨τ, ch_isHS τ hτ, e.symm⟩) truthSetup_VG
        hF₂.fil (bg_pmeets hF₂) disjKForm (flat ∘ ![κ])
        (Fin.forall_fin_one.mpr ⟨κ, hκC, rfl⟩)).mpr
        ⟨(q₂, p₂), hm2F, Force_mono (posetProd.le_trans h2L h10) hfdisj⟩
      have eval_up : ∀ (z : ℚ), ForceVG upMemForm (q₂, p₂) ![aFlat x, aFlat z, flat κ] →
          ({evP₂ (aFlat x), evP₂ (aFlat z)} : ZFSet.{0}) ∈ evP₂ (flat κ) := fun z hfz => by
        have hs := (truth_sat (fun _ ⟨τ, hτ, e⟩ => ⟨τ, ch_isHS τ hτ, e.symm⟩) truthSetup_VG
          hF₂.fil (bg_pmeets hF₂) upMemForm ![aFlat x, aFlat z, flat κ]
          (fun i => by
            fin_cases i
            · exact ⟨_, aFlat_mem_ch x, rfl⟩
            · exact ⟨_, aFlat_mem_ch z, rfl⟩
            · exact ⟨κ, hκC, rfl⟩)).mpr ⟨(q₂, p₂), hm2F, hfz⟩
        rw [sat_fEx] at hs; obtain ⟨u, huU, ha⟩ := hs; rw [sat_fAnd] at ha
        have eu : u = {evP₂ (aFlat x), evP₂ (aFlat z)} :=
          (sat_isUpairForm bg_trans_P
            (show evP₂ (aFlat x) ∈ evP₂ '' (flat '' CH) from
              ⟨_, ⟨_, aFlat_mem_ch x, rfl⟩, rfl⟩)
            (show evP₂ (aFlat z) ∈ evP₂ '' (flat '' CH) from
              ⟨_, ⟨_, aFlat_mem_ch z, rfl⟩, rfl⟩) huU).mp ha.1
        exact eu ▸ ha.2
      have hvec_xy : (flat ∘ ![checkPQ (cohenQ x), checkPQ (cohenQ y), κ]) =
          ![aFlat x, aFlat y, flat κ] := funext fun i => by fin_cases i <;> rfl
      have hm_xy := eval_up y (hvec_xy ▸ Force_mono (posetProd.le_trans h2L h11) hfxy)
      have hm_xy' := eval_up y' (Force_mono h2R hfxy')
      have hκU : evP₂ (flat κ) ∈ evP₂ '' (flat '' CH) := ⟨_, ⟨κ, hκC, rfl⟩, rfl⟩
      have heq_up : ({evP₂ (aFlat x), evP₂ (aFlat y)} : ZFSet.{0}) =
          {evP₂ (aFlat x), evP₂ (aFlat y')} :=
        hsat_d₂ _ (bg_trans_P hκU hm_xy) _ (bg_trans_P hκU hm_xy')
          (evP₂ (aFlat x)) ⟨_, ⟨_, aFlat_mem_ch x, rfl⟩, rfl⟩
          hm_xy hm_xy' (ZFSet.mem_insert_iff.mpr (Or.inl rfl))
          (ZFSet.mem_insert_iff.mpr (Or.inl rfl))
      have hy'in : evP₂ (aFlat y') ∈ ({evP₂ (aFlat x), evP₂ (aFlat y)} : ZFSet.{0}) :=
        heq_up.symm ▸ (by simp)
      rcases ZFSet.mem_pair.mp hy'in with he | he
      · exact hxy' (bg_cohen_inj hF₂ ((bg_evalProd_aFlat hF₂ y').symm.trans
          (he.trans (bg_evalProd_aFlat hF₂ x)))).symm
      · exact hyy' (bg_cohen_inj hF₂ ((bg_evalProd_aFlat hF₂ y').symm.trans
          (he.trans (bg_evalProd_aFlat hF₂ y)))).symm
    intro x y hxy hmem
    have hcomm : ({aElem y, aElem x} : ZFSet.{0}) = {aElem x, aElem y} := by
      ext z; simp [or_comm]
    exact ⟨hright y x hxy.symm (hcomm ▸ hmem), hright x y hxy hmem⟩
  exact hpair_in_S₀

/-- Theorem 2: `VGmod` adds no new isomorphism type of pairs-or-singletons partition of `Aset`. -/
private lemma no_new_pairs_or_singletons :
    ∀ I R : ZFSet.{0}, IsPairsOrSingletonsPartitionIn VGmod Aset I R →
      ∃ J R₀ : ZFSet.{0}, IsPairsOrSingletonsPartitionIn Vmod Aset J R₀ ∧
        ArePartitionsIsoIn VGmod I R J R₀ := by
  rintro I R ⟨⟨hIV, hRV, hRsub, hRtot, hRsv, _, hRdisj, hRcov⟩, hR12⟩
  have hupVG : ∀ a ∈ VGmod, ∀ b ∈ VGmod, ({a, b} : ZFSet.{0}) ∈ VGmod :=
    fun _ a _ b => vgmod_upair a b
  obtain ⟨K, hKV, hK⟩ := vgmod_modelsZF.2.2.2.2.2.2.2.2 1
    (fEx (fAnd (isPairForm 1 2 3) (.mem 3 0))) ![R] (Fin.forall_fin_one.mpr hRV) I hIV
    (fun i hiV _ X₁ hX₁ X₂ hX₂ h1 h2 => by
      rw [sat_fEx] at h1 h2
      obtain ⟨p₁, hp₁, h1a⟩ := h1; rw [sat_fAnd] at h1a
      obtain ⟨p₂, hp₂, h2a⟩ := h2; rw [sat_fAnd] at h2a
      have e1 : p₁ = ZFSet.pair i X₁ := by
        exact (sat_isPairForm vgmod_trans hupVG hiV hX₁ hp₁).mp h1a.1
      have e2 : p₂ = ZFSet.pair i X₂ := by
        exact (sat_isPairForm vgmod_trans hupVG hiV hX₂ hp₂).mp h2a.1
      exact hRsv i X₁ X₂ (e1 ▸ h1a.2) (e2 ▸ h2a.2))
  have hmemK : ∀ X, X ∈ K ↔ ∃ i ∈ I, ZFSet.pair i X ∈ R := fun X => by
    constructor
    · intro hX
      have hXV := vgmod_trans hKV hX
      obtain ⟨i, hiV, hiI, hs⟩ := (hK X hXV).mp hX
      rw [sat_fEx] at hs; obtain ⟨p, hpV, ha⟩ := hs; rw [sat_fAnd] at ha
      have ep : p = ZFSet.pair i X := by
        exact (sat_isPairForm vgmod_trans hupVG hiV hXV hpV).mp ha.1
      exact ⟨i, hiI, ep ▸ ha.2⟩
    · rintro ⟨i, hiI, hiX⟩
      obtain ⟨_, _, _, hX'V, _, he⟩ := hRsub _ hiX
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      have hiV := vgmod_trans hIV hiI
      have hpV := vgmod_trans hRV hiX
      refine (hK X hX'V).mpr ⟨i, hiV, hiI, ?_⟩
      rw [sat_fEx]; refine ⟨ZFSet.pair i X, hpV, ?_⟩
      rw [sat_fAnd]; refine ⟨?_, hiX⟩
      exact (sat_isPairForm vgmod_trans hupVG hiV hX'V hpV).mpr rfl
  have hK_pieces : ∀ X ∈ K, ∃ r₁ r₂ : ℚ, X = {aElem r₁, aElem r₂} := fun X hX => by
    obtain ⟨i, hiI, hiX⟩ := (hmemK X).mp hX
    obtain ⟨_, _, _, _, hXA, he⟩ := hRsub _ hiX; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    obtain ⟨a, b, ha, hb, rfl⟩ := upair_of_equinum_12 (hR12 i hiI X hiX)
    obtain ⟨r₁, rfl⟩ := (mem_Aset_iff a).mp (hXA ha)
    obtain ⟨r₂, rfl⟩ := (mem_Aset_iff b).mp (hXA hb)
    exact ⟨r₁, r₂, rfl⟩
  have hK_disj : ∀ X₁ ∈ K, ∀ X₂ ∈ K, ∀ a : ZFSet.{0}, a ∈ X₁ → a ∈ X₂ → X₁ = X₂ :=
    fun X₁ h1 X₂ h2 a ha1 ha2 => by
      obtain ⟨i₁, hi₁, h1'⟩ := (hmemK X₁).mp h1
      obtain ⟨i₂, hi₂, h2'⟩ := (hmemK X₂).mp h2
      exact hRsv i₁ X₁ X₂ h1' (hRdisj i₁ hi₁ i₂ hi₂ X₁ X₂ a h1' h2' ha1 ha2 ▸ h2')
  have hK_cov : ∀ r : ℚ, ∃ X ∈ K, aElem r ∈ X := fun r => by
    obtain ⟨i, hiI, X, hiX, hrX⟩ := hRcov (aElem r) ((mem_Aset_iff _).mpr ⟨r, rfl⟩)
    exact ⟨X, (hmemK X).mpr ⟨i, hiI, hiX⟩, hrX⟩
  rw [VGmod_eq_evalProd] at hKV; obtain ⟨_, ⟨κ, hκC, rfl⟩, rfl⟩ := hKV
  obtain ⟨S₀, hS₀⟩ := isHS_supp (ch_isHS κ hκC)
  have hpair_in_S₀ := pairs_piece_supp_aux hκC hS₀ hK_disj
  -- Every piece set `evalProd (flat κ)` is literally `evalH (matchQ E) ∈ Vmod`!
  let E : Finset (ℚ × ℚ) := (S₀ ×ˢ S₀).filter fun p =>
    p.1 ≠ p.2 ∧ ({aElem p.1, aElem p.2} : ZFSet.{0}) ∈ evalProd (flat κ)
  let J : ZFSet.{0} := evalH (matchQ E)
  have hJV : J ∈ Vmod := ⟨matchQ E, ch_matchQ E, rfl⟩
  have hJK : J = evalProd (flat κ) := by
    ext X
    have hmemJ : X ∈ J ↔
        (∃ e ∈ E, X = {aElem e.1, aElem e.2}) ∨
        (∃ r : ℚ, r ∉ matchCov E ∧ X = {aElem r, aElem r}) := by
      rw [show J = evalH (matchQ E) from rfl, mem_evalH_iff, matchQ]
      simp only [ZFSet.mem_union, ZFSet.mem_range]
      constructor
      · rintro ⟨_, _, _, _, (⟨⟨e, he⟩, h1⟩ | ⟨⟨r, hr⟩, h2⟩), rfl⟩
        · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1.symm
          exact Or.inl ⟨e, he, evalH_upairQ (ch_cohenQ e.1) (ch_cohenQ e.2)⟩
        · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h2.symm
          exact Or.inr ⟨r, hr, evalH_upairQ (ch_cohenQ r) (ch_cohenQ r)⟩
      · rintro (⟨e, he, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact ⟨upairQ (cohenQ e.1) (cohenQ e.2),
            ch_upairQ (ch_cohenQ e.1) (ch_cohenQ e.2), oneQ, hfil_filter.1,
            Or.inl ⟨⟨e, he⟩, rfl⟩, (evalH_upairQ (ch_cohenQ e.1) (ch_cohenQ e.2)).symm⟩
        · exact ⟨upairQ (cohenQ r) (cohenQ r),
            ch_upairQ (ch_cohenQ r) (ch_cohenQ r), oneQ, hfil_filter.1,
            Or.inr ⟨⟨r, hr⟩, rfl⟩, (evalH_upairQ (ch_cohenQ r) (ch_cohenQ r)).symm⟩
    rw [hmemJ]
    constructor
    · rintro (⟨e, he, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact (Finset.mem_filter.mp he).2.2
      · obtain ⟨Y, hYK, hrY⟩ := hK_cov r
        obtain ⟨r₁, r₂, rfl⟩ := hK_pieces Y hYK
        by_cases h12 : r₁ = r₂
        · subst h12
          rcases ZFSet.mem_pair.mp hrY with he | he <;> rw [aElem_injective he] <;> exact hYK
        · obtain ⟨hs1, hs2⟩ := hpair_in_S₀ r₁ r₂ h12 hYK
          have heE : (r₁, r₂) ∈ E :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1, hs2⟩, h12, hYK⟩
          rcases ZFSet.mem_pair.mp hrY with he | he <;> obtain rfl := aElem_injective he
          · exact False.elim (hr (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(r, r₂), heE, rfl⟩)))
          · exact False.elim (hr (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(r₁, r), heE, rfl⟩)))
    · intro hXK
      obtain ⟨r₁, r₂, rfl⟩ := hK_pieces X hXK
      by_cases h12 : r₁ = r₂
      · subst h12
        refine Or.inr ⟨r₁, fun hcov => ?_, rfl⟩
        have hexp : ∃ y : ℚ, r₁ ≠ y ∧
            ({aElem r₁, aElem y} : ZFSet.{0}) ∈ evalProd (flat κ) := by
          rcases Finset.mem_union.mp hcov with h1 | h2
          · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h1
            exact ⟨b, (Finset.mem_filter.mp hab).2.1, (Finset.mem_filter.mp hab).2.2⟩
          · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h2
            have hc : ({aElem b, aElem a} : ZFSet.{0}) = {aElem a, aElem b} := by
              ext z; simp [or_comm]
            exact ⟨a, (Finset.mem_filter.mp hab).2.1.symm, hc ▸ (Finset.mem_filter.mp hab).2.2⟩
        obtain ⟨y, hne, hyK⟩ := hexp
        have heq := hK_disj {aElem r₁, aElem r₁} hXK {aElem r₁, aElem y} hyK
          (aElem r₁) (by simp) (by simp)
        have : aElem y ∈ ({aElem r₁, aElem r₁} : ZFSet.{0}) := heq.symm ▸ (by simp)
        simp only [ZFSet.pair_eq_singleton, ZFSet.mem_singleton] at this
        exact hne (aElem_injective this).symm
      · obtain ⟨hs1, hs2⟩ := hpair_in_S₀ r₁ r₂ h12 hXK
        exact Or.inl ⟨(r₁, r₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1, hs2⟩, h12, hXK⟩, rfl⟩
  obtain ⟨R₀, hR₀V, hmemR₀, _⟩ := zf_idBij vmod_modelsZF vmod_trans hJV
  refine ⟨J, R₀, ⟨⟨hJV, hR₀V, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩,
    R, hRV, ⟨⟨?_, ?_, hRsv⟩, ?_, ?_⟩, ?_⟩
  · intro z hz; obtain ⟨X, hXJ, rfl⟩ := (hmemR₀ z).mp hz
    obtain ⟨r₁, r₂, rfl⟩ := hK_pieces X (hJK ▸ hXJ)
    refine ⟨_, hXJ, _, vmod_trans hJV hXJ, fun u hu => ?_, rfl⟩
    rcases ZFSet.mem_pair.mp hu with rfl | rfl <;> exact (mem_Aset_iff _).mpr ⟨_, rfl⟩
  · exact fun X hXJ => ⟨X, vmod_trans hJV hXJ, (hmemR₀ _).mpr ⟨X, hXJ, rfl⟩⟩
  · intro _ _ _ h1 h2
    obtain ⟨_, _, e1⟩ := (hmemR₀ _).mp h1; obtain ⟨_, _, e2⟩ := (hmemR₀ _).mp h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e1; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2; rfl
  · intro X hXJ Y hXY
    obtain ⟨_, _, e⟩ := (hmemR₀ _).mp hXY; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
    obtain ⟨r₁, r₂, hrX⟩ := hK_pieces X (hJK ▸ hXJ)
    rw [e2.trans e1.symm, hrX]; exact ⟨aElem r₁, by simp⟩
  · intro _ h1 _ h2 _ _ a p1 p2 ha1 ha2
    obtain ⟨_, _, e1⟩ := (hmemR₀ _).mp p1; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e1
    obtain ⟨_, _, e2⟩ := (hmemR₀ _).mp p2; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
    exact hK_disj _ (hJK ▸ h1) _ (hJK ▸ h2) a ha1 ha2
  · intro a ha
    obtain ⟨r, rfl⟩ := (mem_Aset_iff a).mp ha
    obtain ⟨X, hXK, hrX⟩ := hK_cov r
    have hXJ : X ∈ J := hJK.symm ▸ hXK
    exact ⟨X, hXJ, X, (hmemR₀ _).mpr ⟨X, hXJ, rfl⟩, hrX⟩
  · intro X hXJ Y hXY
    obtain ⟨_, _, e⟩ := (hmemR₀ _).mp hXY; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
    obtain ⟨r₁, r₂, hrX⟩ := hK_pieces X (hJK ▸ hXJ)
    rw [e2.trans e1.symm, hrX]; exact equinum_upair vmod_modelsZF vmod_trans
      ⟨cohenQ r₁, ch_cohenQ r₁, rfl⟩ ⟨cohenQ r₂, ch_cohenQ r₂, rfl⟩
  · intro z hz; obtain ⟨i, hiI, X, _, _, rfl⟩ := hRsub z hz
    exact ⟨i, hiI, X, hJK.symm ▸ (hmemK X).mpr ⟨i, hiI, hz⟩, rfl⟩
  · intro i hiI; obtain ⟨X, _, hiX⟩ := hRtot i hiI
    exact ⟨X, hJK.symm ▸ (hmemK X).mpr ⟨i, hiI, hiX⟩, hiX⟩
  · intro i₁ i₂ X h1 h2
    have h1I : i₁ ∈ I := by
      obtain ⟨_, hi, _, _, _, e⟩ := hRsub _ h1; exact (ZFSet.pair_inj.mp e).1 ▸ hi
    have h2I : i₂ ∈ I := by
      obtain ⟨_, hi, _, _, _, e⟩ := hRsub _ h2; exact (ZFSet.pair_inj.mp e).1 ▸ hi
    obtain ⟨r₁, _, hXe⟩ := hK_pieces X ((hmemK X).mpr ⟨i₁, h1I, h1⟩)
    exact hRdisj i₁ h1I i₂ h2I X X (aElem r₁) h1 h2 (hXe ▸ by simp) (hXe ▸ by simp)
  · intro X hXJ; exact (hmemK X).mp (hJK ▸ hXJ)
  · intro i _ j _ X Y hij hiX hjY
    have hXj : X = j := hRsv i X j hiX hij
    obtain ⟨_, _, e⟩ := (hmemR₀ _).mp hjY; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
    subst hXj
    obtain ⟨_, _, _, hXV, _, ep⟩ := hRsub _ hiX; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp ep
    exact equinum_refl vgmod_modelsZF vgmod_trans hXV

end Mo464376Proof

theorem OMA.solution : type_of% @OMA.S_mo_464376.main :=
  ⟨Mo464376Proof.Vmod, Mo464376Proof.VGmod, Mo464376Proof.Aset,
    Mo464376Proof.Pset, Mo464376Proof.leSet, Mo464376Proof.Gfil,
    Mo464376Proof.vmod_trans, Mo464376Proof.vmod_modelsZF,
    Mo464376Proof.Aset_mem_V, Mo464376Proof.Aset_linearlyOrderable,
    Mo464376Proof.isDisjointFinPairForcing_V, Mo464376Proof.isGenericFilter_G,
    Mo464376Proof.isForcingExtension_VG, Mo464376Proof.Vmod_subset_VGmod,
    Mo464376Proof.exists_gset_in_VG, Mo464376Proof.vgmod_trans,
    Mo464376Proof.vgmod_modelsZF, Mo464376Proof.new_two_piece_partition,
    Mo464376Proof.no_new_pairs_or_singletons⟩
