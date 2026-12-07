import OMAStatements.S_mo_415596
import Mathlib.Data.Countable.Small
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Exponential

namespace MO415596Proof

open Cardinal Ordinal OMA.S_mo_415596

/-! ### Section 1: Iterated exponential cardinal hierarchy -/

private noncomputable def omega1Ord : Ordinal.{0} := (ℵ₁ : Cardinal.{0}).ord

private lemma aleph0_lt_aleph1 : (ℵ₀ : Cardinal.{0}) < ℵ₁ := by
  rw [← aleph_zero]
  exact aleph_lt_aleph.mpr zero_lt_one

private lemma aleph0_le_aleph1 : (ℵ₀ : Cardinal.{0}) ≤ ℵ₁ := aleph0_lt_aleph1.le

private lemma omega1Ord_pos : (0 : Ordinal.{0}) < omega1Ord := by
  rw [omega1Ord, Cardinal.lt_ord, card_zero]
  exact aleph0_pos.trans aleph0_lt_aleph1

private noncomputable def iterExp (c : Cardinal.{0}) (o : Ordinal.{0}) : Cardinal.{0} :=
  Ordinal.limitRecOn o c (fun _ r => (2 : Cardinal.{0}) ^ r)
    (fun a _ f => ⨆ x : Set.Iio a, f x.1 x.2)

private lemma iterExp_zero (c : Cardinal.{0}) : iterExp c 0 = c :=
  Ordinal.limitRecOn_zero _ _ _

private lemma iterExp_add_one (c : Cardinal.{0}) (o : Ordinal.{0}) :
    iterExp c (o + 1) = (2 : Cardinal.{0}) ^ iterExp c o :=
  Ordinal.limitRecOn_add_one o _ _ _

private lemma iterExp_limit (c : Cardinal.{0}) {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) :
    iterExp c o = ⨆ x : Set.Iio o, iterExp c x.1 :=
  Ordinal.limitRecOn_limit o _ _ _ ho

private lemma iterExp_bddAbove (c : Cardinal.{0}) (o : Ordinal.{0}) :
    BddAbove (Set.range fun x : Set.Iio o => iterExp c x.1) :=
  Cardinal.bddAbove_of_small

private lemma iterExp_mono (c : Cardinal.{0}) : Monotone (iterExp c) := by
  intro a b hab
  induction b using Ordinal.limitRecOn generalizing a with
  | zero =>
    have ha : a = 0 := nonpos_iff_eq_zero.mp hab
    rw [ha]
  | add_one b ih =>
    rcases lt_or_eq_of_le hab with hlt | rfl
    · have hle : a ≤ b := Order.le_of_lt_succ hlt
      exact (ih hle).trans (by rw [iterExp_add_one]; exact (Cardinal.cantor _).le)
    · exact le_rfl
  | limit b hb ih =>
    rcases lt_or_eq_of_le hab with hlt | rfl
    · rw [iterExp_limit c hb]
      exact le_ciSup (iterExp_bddAbove c b) ⟨a, hlt⟩
    · exact le_rfl

private lemma self_le_iterExp (c : Cardinal.{0}) (o : Ordinal.{0}) : c ≤ iterExp c o := by
  simpa [iterExp_zero] using iterExp_mono c (zero_le)

private lemma iterExp_add_nat (c : Cardinal.{0}) (a : Ordinal.{0}) :
    ∀ k : ℕ, iterExp c (a + (k : Ordinal.{0})) =
      ((fun x : Cardinal.{0} => (2 : Cardinal.{0}) ^ x)^[k]) (iterExp c a)
  | 0 => by simp
  | k + 1 => by
    have h1 : a + ((k + 1 : ℕ) : Ordinal.{0}) = (a + (k : Ordinal.{0})) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [h1, iterExp_add_one, iterExp_add_nat c a k, Function.iterate_succ_apply']

private lemma self_le_iterate_two_pow :
    ∀ (k : ℕ) (ν : Cardinal.{0}),
      ν ≤ ((fun x : Cardinal.{0} => (2 : Cardinal.{0}) ^ x)^[k]) ν
  | 0, ν => le_rfl
  | k + 1, ν => by
    rw [Function.iterate_succ_apply']
    exact (self_le_iterate_two_pow k ν).trans (Cardinal.cantor _).le

private noncomputable def stepCard (κ : Cardinal.{0}) : Cardinal.{0} :=
  ⨆ x : Set.Iio (Order.succ ((2 : Cardinal.{0}) ^ κ)).ord, iterExp ((2 : Cardinal.{0}) ^ κ) x.1

private lemma iterExp_le_stepCard (κ : Cardinal.{0}) {a : Ordinal.{0}}
    (ha : a < (Order.succ ((2 : Cardinal.{0}) ^ κ)).ord) :
    iterExp ((2 : Cardinal.{0}) ^ κ) a ≤ stepCard κ :=
  le_ciSup (iterExp_bddAbove _ _) ⟨a, ha⟩

private lemma lt_stepCard (κ : Cardinal.{0}) : κ < stepCard κ := by
  have h0 : (0 : Ordinal.{0}) < (Order.succ ((2 : Cardinal.{0}) ^ κ)).ord := by
    rw [Cardinal.lt_ord, card_zero]
    exact (zero_le).trans_lt ((Cardinal.cantor κ).trans (Order.lt_succ _))
  exact (Cardinal.cantor κ).trans_le (by
    simpa [iterExp_zero] using iterExp_le_stepCard κ h0)

private noncomputable def tower : ℕ → Cardinal.{0}
  | 0 => ℵ₁
  | n + 1 => stepCard (tower n)

private lemma aleph1_le_tower : ∀ n : ℕ, (ℵ₁ : Cardinal.{0}) ≤ tower n
  | 0 => le_rfl
  | n + 1 => (aleph1_le_tower n).trans (lt_stepCard (tower n)).le

private noncomputable def bigCard : Cardinal.{0} := ⨆ n : ℕ, tower n

private lemma tower_lt_bigCard (n : ℕ) : tower n < bigCard :=
  (lt_stepCard (tower n)).trans_le (le_ciSup (Cardinal.bddAbove_of_small) (n + 1))

private noncomputable def bigOrd : Ordinal.{0} := bigCard.ord

private lemma aleph1_le_bigCard : (ℵ₁ : Cardinal.{0}) ≤ bigCard :=
  (aleph1_le_tower 0).trans (tower_lt_bigCard 0).le

private lemma bigOrd_pos : (0 : Ordinal.{0}) < bigOrd := by
  rw [bigOrd, Cardinal.lt_ord, card_zero]
  exact (aleph0_pos.trans aleph0_lt_aleph1).trans_le aleph1_le_bigCard

/-! ### Section 2: Ordinal `Σ`-structures, countable Scott sentences, and `L_{ω₁, ω}`-equivalence -/

private def ordStruct (α : Ordinal.{0}) (hα : 0 < α) : SigmaStruct where
  Carrier := α.ToType
  nonempty := ⟨Ordinal.ToType.mk ⟨0, hα⟩⟩
  rel := (· < ·)

private def sigmaWeaken : {n m : ℕ} → (Fin n → Fin m) → SigmaLω1ωFormula n → SigmaLω1ωFormula m
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .rel i j => .rel (f i) (f j)
  | _, _, f, .not φ => .not (sigmaWeaken f φ)
  | _, _, f, .and φ ψ => .and (sigmaWeaken f φ) (sigmaWeaken f ψ)
  | _, _, f, .or φ ψ => .or (sigmaWeaken f φ) (sigmaWeaken f ψ)
  | _, _, f, .iInf φs => .iInf (fun k => sigmaWeaken f (φs k))
  | _, _, f, .iSup φs => .iSup (fun k => sigmaWeaken f (φs k))
  | _, _, f, .ex φ =>
    .ex (sigmaWeaken (Fin.lastCases (Fin.last _) (fun j => Fin.castSucc (f j))) φ)
  | _, _, f, .all φ =>
    .all (sigmaWeaken (Fin.lastCases (Fin.last _) (fun j => Fin.castSucc (f j))) φ)

private lemma sigmaWeaken_holds (A : SigmaStruct) :
    ∀ {n m : ℕ} (f : Fin n → Fin m) (φ : SigmaLω1ωFormula n) (v : Fin m → A.Carrier),
      SigmaFormulaHolds A (sigmaWeaken f φ) v ↔ SigmaFormulaHolds A φ (v ∘ f)
  | _, _, _, .top, _ => Iff.rfl
  | _, _, _, .bot, _ => Iff.rfl
  | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, _, .rel _ _, _ => Iff.rfl
  | _, _, f, .not φ, v => not_congr (sigmaWeaken_holds A f φ v)
  | _, _, f, .and φ ψ, v =>
    and_congr (sigmaWeaken_holds A f φ v) (sigmaWeaken_holds A f ψ v)
  | _, _, f, .or φ ψ, v =>
    or_congr (sigmaWeaken_holds A f φ v) (sigmaWeaken_holds A f ψ v)
  | _, _, f, .iInf φs, v => forall_congr' fun k => sigmaWeaken_holds A f (φs k) v
  | _, _, f, .iSup φs, v => exists_congr fun k => sigmaWeaken_holds A f (φs k) v
  | _, _, f, .ex φ, v => exists_congr fun x => by
    refine (sigmaWeaken_holds A _ φ (Fin.snoc v x)).trans ?_
    have heq : Fin.snoc v x ∘ Fin.lastCases (Fin.last _) (fun j => Fin.castSucc (f j)) =
        Fin.snoc (v ∘ f) x := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [heq]
  | _, _, f, .all φ, v => forall_congr' fun x => by
    refine (sigmaWeaken_holds A _ φ (Fin.snoc v x)).trans ?_
    have heq : Fin.snoc v x ∘ Fin.lastCases (Fin.last _) (fun j => Fin.castSucc (f j)) =
        Fin.snoc (v ∘ f) x := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [heq]

private lemma countable_toType_of_lt_omega1 {α : Ordinal.{0}} (hα : α < omega1Ord) :
    Countable α.ToType := by
  rw [← Cardinal.mk_le_aleph0_iff]
  have hlt : α.card < ℵ₁ := (Cardinal.lt_ord.mp hα)
  have h1 : (ℵ₁ : Cardinal.{0}) = Order.succ ℵ₀ := by
    simp
  rw [h1, Order.lt_succ_iff] at hlt
  have hmk : #(α.ToType) = α.card := by simp
  rwa [hmk]

private lemma exists_nat_enum_lt {α : Ordinal.{0}} (hpos : 0 < α) (hα : α < omega1Ord) :
    ∃ e : ℕ → { β : Ordinal.{0} // β < α }, Function.Surjective e := by
  have hc : Countable α.ToType := countable_toType_of_lt_omega1 hα
  have hne : Nonempty { β : Ordinal.{0} // β < α } := ⟨⟨0, hpos⟩⟩
  have hc' : Countable { β : Ordinal.{0} // β < α } :=
    Function.Injective.countable (fun x y h =>
      Subtype.ext (Subtype.ext_iff.mp (Ordinal.ToType.mk.injective h)))
  exact exists_surjective_nat _

private noncomputable def rkStep (α : { γ : Ordinal.{0} // γ < omega1Ord })
    (rec : (β : { γ : Ordinal.{0} // γ < omega1Ord }) → β < α → SigmaLω1ωFormula 1) :
    SigmaLω1ωFormula 1 :=
  if hpos : (0 : Ordinal.{0}) < α.1 then
    let e := Classical.choose (exists_nat_enum_lt hpos α.2)
    let sub : ℕ → SigmaLω1ωFormula 2 := fun k =>
      sigmaWeaken (fun _ : Fin 1 => (1 : Fin 2))
        (rec ⟨(e k).1, (e k).2.trans α.2⟩ (e k).2)
    .and
      (.iInf fun k => .ex (.and (.rel 1 0) (sub k)))
      (.all (.or (.not (.rel 1 0)) (.iSup fun k => sub k)))
  else
    .all (.not (.rel 1 0))

private noncomputable def rkFormula (α : { γ : Ordinal.{0} // γ < omega1Ord }) :
    SigmaLω1ωFormula 1 :=
  WellFounded.fix (IsWellFounded.wf (r := (· < ·))) rkStep α

private lemma rkFormula_eq (α : { γ : Ordinal.{0} // γ < omega1Ord }) :
    rkFormula α = rkStep α (fun β _ => rkFormula β) :=
  WellFounded.fix_eq (IsWellFounded.wf (r := (· < ·))) rkStep α

private lemma rkFormula_ordStruct_iff (α : { γ : Ordinal.{0} // γ < omega1Ord }) :
    ∀ {θ : Ordinal.{0}} (hθ : 0 < θ) (x : θ.ToType),
      SigmaFormulaHolds (ordStruct θ hθ) (rkFormula α) (fun _ => x) ↔
        (Ordinal.ToType.mk.symm x).1 = α.1 := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro θ hθ x
  rw [rkFormula_eq, rkStep]
  by_cases hpos : (0 : Ordinal.{0}) < α.1
  · rw [dif_pos hpos]
    set e := Classical.choose (exists_nat_enum_lt hpos α.2)
    have he : Function.Surjective e := Classical.choose_spec (exists_nat_enum_lt hpos α.2)
    have hsub : ∀ (k : ℕ) (y : θ.ToType),
        SigmaFormulaHolds (ordStruct θ hθ)
          (sigmaWeaken (fun _ : Fin 1 => (1 : Fin 2))
            (rkFormula ⟨(e k).1, (e k).2.trans α.2⟩))
          (Fin.snoc (fun _ : Fin 1 => x) y) ↔
          (Ordinal.ToType.mk.symm y).1 = (e k).1 := by
      intro k y
      refine (sigmaWeaken_holds (ordStruct θ hθ) _ _ _).trans ?_
      exact ih ⟨(e k).1, (e k).2.trans α.2⟩ (e k).2 hθ y
    constructor
    · rintro ⟨h1, h2⟩
      apply le_antisymm
      · by_contra hlt
        replace hlt : α.1 < (Ordinal.ToType.mk.symm x).1 := lt_of_not_ge hlt
        let y : θ.ToType := Ordinal.ToType.mk ⟨α.1, hlt.trans (Ordinal.ToType.mk.symm x).2⟩
        have hyx : y < x := by
          rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; simpa [y] using (Subtype.mk_lt_mk.mpr hlt)
        rcases h2 y with hnot | ⟨k, hk⟩
        · exact hnot hyx
        · have heq : α.1 = (e k).1 := by simpa [y] using (hsub k y).mp hk
          exact (e k).2.ne heq.symm
      · refine le_of_forall_lt fun β hβ => ?_
        obtain ⟨k, hk⟩ := he ⟨β, hβ⟩
        obtain ⟨y, hyx, hyr⟩ := h1 k
        have hyβ : (Ordinal.ToType.mk.symm y).1 = β := by
          have := (hsub k y).mp hyr
          rwa [hk] at this
        have hlt : (Ordinal.ToType.mk.symm y).1 < (Ordinal.ToType.mk.symm x).1 :=
          Ordinal.ToType.mk.symm.lt_iff_lt.mpr hyx
        rwa [hyβ] at hlt
    · intro hx
      constructor
      · intro k
        have hlt : (e k).1 < (Ordinal.ToType.mk.symm x).1 := by rw [hx]; exact (e k).2
        let y : θ.ToType := Ordinal.ToType.mk ⟨(e k).1, hlt.trans (Ordinal.ToType.mk.symm x).2⟩
        refine ⟨y, ?_, ?_⟩
        · change y < x; rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; simpa [y] using (Subtype.mk_lt_mk.mpr hlt)
        · exact (hsub k y).mpr (by simp [y])
      · intro (y : θ.ToType)
        by_cases hyx : y < x
        · right
          have hlt : (Ordinal.ToType.mk.symm y).1 < α.1 := by
            rw [← hx]; exact Ordinal.ToType.mk.symm.lt_iff_lt.mpr hyx
          obtain ⟨k, hk⟩ := he ⟨(Ordinal.ToType.mk.symm y).1, hlt⟩
          exact ⟨k, (hsub k y).mpr (congrArg Subtype.val hk.symm)⟩
        · exact Or.inl hyx
  · rw [dif_neg hpos]
    have hα0 : α.1 = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    rw [hα0]
    constructor
    · intro h
      by_contra hne
      have h0 : (0 : Ordinal.{0}) < (Ordinal.ToType.mk.symm x).1 := pos_iff_ne_zero.mpr hne
      let y : θ.ToType := Ordinal.ToType.mk ⟨0, hθ⟩
      have hyx : y < x := by rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; simpa [y] using (Subtype.mk_lt_mk.mpr h0)
      exact h y hyx
    · intro hx y hyx
      have hlt : (Ordinal.ToType.mk.symm y).1 < (Ordinal.ToType.mk.symm x).1 :=
        Ordinal.ToType.mk.symm.lt_iff_lt.mpr hyx
      rw [hx] at hlt
      exact not_lt_bot hlt

private lemma acc_of_rkFormula (B : SigmaStruct) :
    ∀ (α : { γ : Ordinal.{0} // γ < omega1Ord }) (x : B.Carrier),
      SigmaFormulaHolds B (rkFormula α) (fun _ => x) → Acc B.rel x := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro x hx
  rw [rkFormula_eq, rkStep] at hx
  refine Acc.intro x fun y hyx => ?_
  by_cases hpos : (0 : Ordinal.{0}) < α.1
  · rw [dif_pos hpos] at hx
    rcases hx.2 y with hnot | ⟨k, hk⟩
    · exact False.elim (hnot hyx)
    · have hk' := (sigmaWeaken_holds B _ _ _).mp hk
      set e := Classical.choose (exists_nat_enum_lt hpos α.2)
      exact ih ⟨(e k).1, (e k).2.trans α.2⟩ (e k).2 y hk'
  · rw [dif_neg hpos] at hx
    exact False.elim (hx y hyx)

private noncomputable def strictLinOrdSent : SigmaLω1ωSentence :=
  .and (.all (.not (.rel 0 0)))
    (.and
      (.all (.all (.all (.or (.not (.and (.rel 0 1) (.rel 1 2))) (.rel 0 2)))))
      (.all (.all (.or (.eq 0 1) (.or (.rel 0 1) (.rel 1 0))))))

private noncomputable def scottSent (α : Ordinal.{0}) (hpos : 0 < α) (hα : α < omega1Ord) :
    SigmaLω1ωSentence :=
  let e := Classical.choose (exists_nat_enum_lt hpos hα)
  .and strictLinOrdSent
    (.all (.iSup fun k => rkFormula ⟨(e k).1, (e k).2.trans hα⟩))

private lemma ordStruct_models_scottSent (α : Ordinal.{0}) (hpos : 0 < α) (hα : α < omega1Ord) :
    (ordStruct α hpos).Models (scottSent α hpos hα) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro (x : α.ToType); exact lt_irrefl x
  · intro (x : α.ToType) (y : α.ToType) (z : α.ToType)
    by_cases h : x < y ∧ y < z
    · exact Or.inr (h.1.trans h.2)
    · exact Or.inl h
  · intro (x : α.ToType) (y : α.ToType)
    rcases lt_trichotomy x y with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · intro (x : α.ToType)
    set e := Classical.choose (exists_nat_enum_lt hpos hα)
    have he : Function.Surjective e := Classical.choose_spec (exists_nat_enum_lt hpos hα)
    obtain ⟨k, hk⟩ := he (Ordinal.ToType.mk.symm x)
    refine ⟨k, ?_⟩
    have hfn : Fin.snoc (Fin.elim0 : Fin 0 → (ordStruct α hpos).Carrier) x =
        (fun _ : Fin 1 => x) :=
      funext fun i => by cases i using Fin.cases with | zero => rfl | succ j => exact j.elim0
    exact hfn.symm ▸ (rkFormula_ordStruct_iff _ hpos x).mpr (congrArg Subtype.val hk.symm)

private lemma isWellOrder_of_models_scottSent {B : SigmaStruct} {α : Ordinal.{0}}
    (hpos : 0 < α) (hα : α < omega1Ord) (hB : B.Models (scottSent α hpos hα)) :
    IsWellOrder B.Carrier B.rel := by
  rcases hB with ⟨⟨_, _, htri⟩, hwf⟩
  have hwf' : WellFounded B.rel := ⟨fun x => by
    obtain ⟨k, hk⟩ := hwf x
    have hfn : Fin.snoc (Fin.elim0 : Fin 0 → B.Carrier) x = (fun _ : Fin 1 => x) :=
      funext fun i => by cases i using Fin.cases with | zero => rfl | succ j => exact j.elim0
    exact acc_of_rkFormula B _ x (hfn ▸ hk)⟩
  exact
    { wf := hwf'
      trichotomous := fun a b hab hba => by
        rcases htri a b with h | h | h
        · exact h
        · exact (hab h).elim
        · exact (hba h).elim }

/-! #### Elementary equivalence of `ordStruct omega1Ord` and `ordStruct bigOrd` -/

private lemma add_omega0_opow_of_lt :
    ∀ (δ : Ordinal.{0}) {a : Ordinal.{0}}, a < ω ^ δ → a + ω ^ δ = ω ^ δ := by
  intro δ
  induction δ using Ordinal.limitRecOn with
  | zero =>
    intro a ha
    rw [Ordinal.opow_zero, Order.lt_one_iff] at ha
    simp [ha]
  | add_one δ ih =>
    intro a ha
    rw [Ordinal.opow_add_one] at ha ⊢
    have hw0 : (ω : Ordinal.{0}) ^ δ ≠ 0 := (Ordinal.opow_pos δ omega0_pos).ne'
    have hq : a / ω ^ δ < ω := by
      by_contra hge
      have hle : ω ^ δ * ω ≤ ω ^ δ * (a / ω ^ δ) :=
        mul_le_mul_right (le_of_not_gt hge) (ω ^ δ)
      have hle2 : ω ^ δ * (a / ω ^ δ) ≤ a := by
        conv_rhs => rw [← Ordinal.div_add_mod a (ω ^ δ)]
        exact le_self_add
      exact (not_lt_of_ge (hle.trans hle2)) ha
    have hale : a ≤ ω ^ δ * (a / ω ^ δ + 1) := by
      conv_lhs => rw [← Ordinal.div_add_mod a (ω ^ δ)]
      rw [mul_add_one]
      exact add_le_add_right (Ordinal.mod_lt a hw0).le _
    refine le_antisymm ?_ le_add_self
    calc a + ω ^ δ * ω
        ≤ ω ^ δ * (a / ω ^ δ + 1) + ω ^ δ * ω := add_le_add_left hale (ω ^ δ * ω)
      _ = ω ^ δ * ((a / ω ^ δ + 1) + ω) := (mul_add _ _ _).symm
      _ = ω ^ δ * ω := by
        obtain ⟨m, hm'⟩ := lt_omega0.mp hq
        rw [hm', ← Nat.cast_one, ← Nat.cast_add, Ordinal.natCast_add_omega0 (m + 1)]
  | limit δ hδ ih =>
    intro a ha
    have hex : ∃ β < δ, a < ω ^ β := by
      by_contra hall
      push Not at hall
      have hle : ω ^ δ ≤ a :=
        ((Ordinal.isNormal_opow one_lt_omega0).le_iff_forall_le hδ).mpr hall
      exact (not_lt_of_ge hle) ha
    obtain ⟨β, hβ, haβ⟩ := hex
    have hη : (1 : Ordinal.{0}) ≤ δ - β := by
      rw [Order.one_le_iff_pos]
      by_contra h0
      have heq : δ - β = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have := Ordinal.add_sub_cancel_of_le hβ.le
      rw [heq, add_zero] at this
      exact hβ.ne this
    have hω : ω ≤ ω ^ (δ - β) := by
      have hm := (Ordinal.isNormal_opow one_lt_omega0).strictMono.monotone hη
      rwa [Ordinal.opow_one] at hm
    calc a + ω ^ δ
        = a + ω ^ (β + (δ - β)) := by rw [Ordinal.add_sub_cancel_of_le hβ.le]
      _ = a + ω ^ β * ω ^ (δ - β) := by rw [Ordinal.opow_add]
      _ = a + (ω ^ β + ω ^ β * ω ^ (δ - β)) := by
        have h1 : ω ^ β + ω ^ β * ω ^ (δ - β) = ω ^ β * ω ^ (δ - β) := by
          calc ω ^ β + ω ^ β * ω ^ (δ - β) = ω ^ β * (1 + ω ^ (δ - β)) := by rw [mul_add, mul_one]
            _ = ω ^ β * ω ^ (δ - β) := by rw [Ordinal.one_add_of_omega0_le hω]
        rw [h1]
      _ = (a + ω ^ β) + ω ^ β * ω ^ (δ - β) := (add_assoc _ _ _).symm
      _ = ω ^ β + ω ^ β * ω ^ (δ - β) := by rw [ih β hβ haβ]
      _ = ω ^ δ := by
        have h1 : ω ^ β + ω ^ β * ω ^ (δ - β) = ω ^ β * ω ^ (δ - β) := by
          calc ω ^ β + ω ^ β * ω ^ (δ - β) = ω ^ β * (1 + ω ^ (δ - β)) := by rw [mul_add, mul_one]
            _ = ω ^ β * ω ^ (δ - β) := by rw [Ordinal.one_add_of_omega0_le hω]
        rw [h1, ← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le hβ.le]

private noncomputable def ordTail (Δ γ : Ordinal.{0}) : Ordinal.{0} :=
  Δ - (γ + 1)

private lemma add_one_add_ordTail {Δ γ : Ordinal.{0}} (h : γ < Δ) :
    (γ + 1) + ordTail Δ γ = Δ :=
  Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt h)

private lemma ordTail_eq_of_add {Δ γ t : Ordinal.{0}} (h : (γ + 1) + t = Δ) :
    ordTail Δ γ = t := by
  have hlt : γ < Δ := (lt_add_one γ).trans_le (h ▸ le_self_add)
  exact (add_right_inj (γ + 1)).mp ((add_one_add_ordTail hlt).trans h.symm)

private def ordEqv (δ Δ₁ Δ₂ : Ordinal.{0}) : Prop :=
  Δ₁ = Δ₂ ∨ (ω ^ δ ≤ Δ₁ ∧ ω ^ δ ≤ Δ₂ ∧ Δ₁ % ω ^ δ = Δ₂ % ω ^ δ)

private lemma ordEqv_symm {δ Δ₁ Δ₂ : Ordinal.{0}} (h : ordEqv δ Δ₁ Δ₂) :
    ordEqv δ Δ₂ Δ₁ := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨h2, h1, h3.symm⟩

private lemma mul_opow_decompose {δ' δ q r : Ordinal.{0}} (h : δ' ≤ δ) (hq : 1 ≤ q) :
    ω ^ δ' ≤ ω ^ δ * q + r ∧ (ω ^ δ * q + r) % ω ^ δ' = r % ω ^ δ' := by
  have hdec : ω ^ δ * q = ω ^ δ' * (ω ^ (δ - δ') * q) := by
    rw [← mul_assoc, ← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le h]
  constructor
  · calc ω ^ δ' ≤ ω ^ δ := (Ordinal.isNormal_opow one_lt_omega0).strictMono.monotone h
      _ = ω ^ δ * 1 := (mul_one _).symm
      _ ≤ ω ^ δ * q := mul_le_mul_right hq (ω ^ δ)
      _ ≤ ω ^ δ * q + r := le_self_add
  · rw [hdec, Ordinal.mul_add_mod_self]

private lemma ordEqv_anti {δ' δ Δ₁ Δ₂ : Ordinal.{0}} (hδ : δ' ≤ δ) (h : ordEqv δ Δ₁ Δ₂) :
    ordEqv δ' Δ₁ Δ₂ := by
  rcases h with rfl | ⟨h1, h2, hm⟩
  · exact Or.inl rfl
  · right
    have hq1 : 1 ≤ Δ₁ / ω ^ δ := by
      rw [Order.one_le_iff_pos]; by_contra h0
      have hz : Δ₁ / ω ^ δ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have hd := Ordinal.div_add_mod Δ₁ (ω ^ δ)
      rw [hz, mul_zero, zero_add] at hd
      have hlt := Ordinal.mod_lt Δ₁ (Ordinal.opow_pos δ omega0_pos).ne'
      rw [hd] at hlt
      exact (not_lt_of_ge h1) hlt
    have hq2 : 1 ≤ Δ₂ / ω ^ δ := by
      rw [Order.one_le_iff_pos]; by_contra h0
      have hz : Δ₂ / ω ^ δ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have hd := Ordinal.div_add_mod Δ₂ (ω ^ δ)
      rw [hz, mul_zero, zero_add] at hd
      have hlt := Ordinal.mod_lt Δ₂ (Ordinal.opow_pos δ omega0_pos).ne'
      rw [hd] at hlt
      exact (not_lt_of_ge h2) hlt
    have d1 := mul_opow_decompose hδ hq1 (r := Δ₁ % ω ^ δ)
    have d2 := mul_opow_decompose hδ hq2 (r := Δ₂ % ω ^ δ)
    rw [Ordinal.div_add_mod] at d1 d2
    exact ⟨d1.1, d2.1, d1.2.trans (hm ▸ d2.2.symm)⟩

private lemma ordTail_mul_opow {δ' δ q r γ : Ordinal.{0}} (hδ : δ' < δ)
    (hγ : γ < ω ^ δ * q) :
    ∃ m : Ordinal.{0}, 1 ≤ m ∧ ordTail (ω ^ δ * q + r) γ = ω ^ δ' * m + r := by
  set w := (ω : Ordinal.{0}) ^ δ
  set w' := (ω : Ordinal.{0}) ^ δ'
  have hw0 : w ≠ 0 := (Ordinal.opow_pos δ omega0_pos).ne'
  have hw'0 : w' ≠ 0 := (Ordinal.opow_pos δ' omega0_pos).ne'
  have hηpos : (0 : Ordinal.{0}) < δ - δ' := by
    by_contra h0
    have hz : δ - δ' = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have := Ordinal.add_sub_cancel_of_le hδ.le
    rw [hz, add_zero] at this
    exact hδ.ne this
  have hw_eq : w = w' * ω ^ (δ - δ') := by
    dsimp [w, w']; rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le hδ.le]
  set p := γ / w
  set z := γ % w
  have hp : p < q := by
    by_contra hge
    have : w * q ≤ γ := by
      calc w * q ≤ w * p := mul_le_mul_right (le_of_not_gt hge) w
        _ ≤ w * p + z := le_self_add
        _ = γ := Ordinal.div_add_mod γ w
    exact (not_lt_of_ge this) hγ
  have hz : z < w := Ordinal.mod_lt γ hw0
  set a := z / w'
  set b := z % w'
  have ha : a < ω ^ (δ - δ') := by
    by_contra hge
    have : w ≤ z := by
      calc w = w' * ω ^ (δ - δ') := hw_eq
        _ ≤ w' * a := mul_le_mul_right (le_of_not_gt hge) w'
        _ ≤ w' * a + b := le_self_add
        _ = z := Ordinal.div_add_mod z w'
    exact (not_lt_of_ge this) hz
  have hlim : Order.IsSuccLimit (ω ^ (δ - δ')) :=
    Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 hηpos.ne'
  have ha1 : a + 1 < ω ^ (δ - δ') := hlim.succ_lt ha
  set c := ω ^ (δ - δ') - (a + 1)
  have hc_add : (a + 1) + c = ω ^ (δ - δ') := Ordinal.add_sub_cancel_of_le ha1.le
  have hc1 : (1 : Ordinal.{0}) ≤ c := by
    rw [Order.one_le_iff_pos]; by_contra h0
    have hcz : c = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hcz, add_zero] at hc_add
    exact ha1.ne hc_add
  have hb : b < w' := Ordinal.mod_lt z hw'0
  set d := w' - (b + 1)
  have hd_add : (b + 1) + d = w' := Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hb)
  have hd_le : d ≤ w' := hd_add ▸ le_add_self
  obtain ⟨c₀, hc₀1, hdw'⟩ : ∃ c₀ : Ordinal.{0}, 1 ≤ c₀ ∧ d + w' * c = w' * c₀ := by
    rcases lt_or_eq_of_le hd_le with hd_lt | hdeq
    · refine ⟨c, hc1, ?_⟩
      have hc_dec : c = 1 + (c - 1) := (Ordinal.add_sub_cancel_of_le hc1).symm
      rw [hc_dec, mul_add, mul_one, ← add_assoc, add_omega0_opow_of_lt δ' hd_lt]
    · exact ⟨1 + c, le_self_add, by rw [hdeq, mul_add, mul_one]⟩
  have hz_add : (z + 1) + w' * c₀ = w := by
    calc (z + 1) + w' * c₀
        = (z + 1) + (d + w' * c) := by rw [hdw']
      _ = ((w' * a + b) + 1) + (d + w' * c) := by rw [Ordinal.div_add_mod z w']
      _ = w' * a + ((b + 1) + d) + w' * c := by simp only [add_assoc]
      _ = w' * a + w' * 1 + w' * c := by rw [hd_add, mul_one]
      _ = w' * ((a + 1) + c) := by rw [← mul_add, ← mul_add]
      _ = w := by rw [hc_add, ← hw_eq]
  set q' := q - (p + 1)
  have hq_add : (p + 1) + q' = q := Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hp)
  refine ⟨c₀ + ω ^ (δ - δ') * q', hc₀1.trans le_self_add, ?_⟩
  apply ordTail_eq_of_add
  have hγ_eq : γ + 1 = w * p + (z + 1) := by
    conv_lhs => rw [← Ordinal.div_add_mod γ w]
    rw [add_assoc]
  calc (γ + 1) + (w' * (c₀ + ω ^ (δ - δ') * q') + r)
      = w * p + ((z + 1) + w' * c₀) + w' * (ω ^ (δ - δ') * q') + r := by
        rw [hγ_eq, mul_add]; simp only [add_assoc]
    _ = w * p + w * 1 + w * q' + r := by
        rw [hz_add, mul_one, ← mul_assoc, ← hw_eq]
    _ = w * ((p + 1) + q') + r := by rw [← mul_add, ← mul_add]
    _ = w * q + r := by rw [hq_add]

private lemma ordEqv_split {δ' δ Δ₁ Δ₂ γ₁ : Ordinal.{0}}
    (hδ : δ' < δ) (heq : ordEqv δ Δ₁ Δ₂) (hγ₁ : γ₁ < Δ₁) :
    ∃ γ₂ < Δ₂, ordEqv δ' γ₁ γ₂ ∧ ordEqv δ' (ordTail Δ₁ γ₁) (ordTail Δ₂ γ₂) := by
  rcases heq with rfl | ⟨h1, h2, hmod⟩
  · exact ⟨γ₁, hγ₁, Or.inl rfl, Or.inl rfl⟩
  set w := (ω : Ordinal.{0}) ^ δ
  set w' := (ω : Ordinal.{0}) ^ δ'
  set q₁ := Δ₁ / w
  set q₂ := Δ₂ / w
  set r := Δ₁ % w
  have hΔ₁ : w * q₁ + r = Δ₁ := Ordinal.div_add_mod Δ₁ w
  have hΔ₂ : w * q₂ + r = Δ₂ := by
    have := Ordinal.div_add_mod Δ₂ w; rwa [← hmod] at this
  have hq₁ : (1 : Ordinal.{0}) ≤ q₁ := by
    rw [Order.one_le_iff_pos]; by_contra h0
    have hz : q₁ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hz, mul_zero, zero_add] at hΔ₁
    exact (not_lt_of_ge h1) (hΔ₁ ▸ Ordinal.mod_lt Δ₁ (Ordinal.opow_pos δ omega0_pos).ne')
  have hq₂ : (1 : Ordinal.{0}) ≤ q₂ := by
    rw [Order.one_le_iff_pos]; by_contra h0
    have hz : q₂ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hz, mul_zero, zero_add] at hΔ₂
    exact (not_lt_of_ge h2) (hΔ₂ ▸ (Ordinal.mod_lt Δ₁ (Ordinal.opow_pos δ omega0_pos).ne' : r < w))
  by_cases hcase : w * q₁ ≤ γ₁
  · set s := γ₁ - w * q₁
    have hγ₁_eq : w * q₁ + s = γ₁ := Ordinal.add_sub_cancel_of_le hcase
    have hs : s < r := by
      exact (Ordinal.isNormal_add_right (w * q₁)).strictMono.lt_iff_lt.mp (by rwa [hγ₁_eq, hΔ₁])
    refine ⟨w * q₂ + s, ?_, ?_, ?_⟩
    · rw [← hΔ₂]; exact add_lt_add_right hs (w * q₂)
    · right
      have d1 := mul_opow_decompose hδ.le hq₁ (r := s)
      have d2 := mul_opow_decompose hδ.le hq₂ (r := s)
      rw [hγ₁_eq] at d1
      exact ⟨d1.1, d2.1, d1.2.trans d2.2.symm⟩
    · left
      have ht1 : ordTail Δ₁ γ₁ = ordTail r s := ordTail_eq_of_add (by
        calc (γ₁ + 1) + ordTail r s = w * q₁ + ((s + 1) + ordTail r s) := by
              rw [← hγ₁_eq]; simp only [add_assoc]
          _ = Δ₁ := by rw [add_one_add_ordTail hs, hΔ₁])
      have ht2 : ordTail Δ₂ (w * q₂ + s) = ordTail r s := ordTail_eq_of_add (by
        calc ((w * q₂ + s) + 1) + ordTail r s = w * q₂ + ((s + 1) + ordTail r s) := by
              simp only [add_assoc]
          _ = Δ₂ := by rw [add_one_add_ordTail hs, hΔ₂])
      rw [ht1, ht2]
  · replace hcase : γ₁ < w * q₁ := lt_of_not_ge hcase
    have hw'_lt_w : w' < w := (Ordinal.isNormal_opow one_lt_omega0).strictMono hδ
    by_cases hsmall : γ₁ < w'
    · have hγ₂ : γ₁ < w * q₂ :=
        (hsmall.trans hw'_lt_w).trans_le ((mul_one w).symm.trans_le (mul_le_mul_right hq₂ w))
      refine ⟨γ₁, hγ₂.trans_le (hΔ₂ ▸ le_self_add), Or.inl rfl, ?_⟩
      obtain ⟨m₁, hm₁, ht₁⟩ := ordTail_mul_opow hδ hcase (r := r)
      obtain ⟨m₂, hm₂, ht₂⟩ := ordTail_mul_opow hδ hγ₂ (r := r)
      rw [hΔ₁] at ht₁; rw [hΔ₂] at ht₂
      right
      rw [ht₁, ht₂]
      refine ⟨?_, ?_, ?_⟩
      · exact ((mul_one w').symm.trans_le (mul_le_mul_right hm₁ w')).trans le_self_add
      · exact ((mul_one w').symm.trans_le (mul_le_mul_right hm₂ w')).trans le_self_add
      · rw [Ordinal.mul_add_mod_self, Ordinal.mul_add_mod_self]
    · replace hsmall : w' ≤ γ₁ := le_of_not_gt hsmall
      set v := γ₁ % w'
      have hv : v < w' := Ordinal.mod_lt γ₁ (Ordinal.opow_pos δ' omega0_pos).ne'
      set γ₂ := w' + v
      have hγ₂_w : γ₂ < w := by
        have hηpos : (0 : Ordinal.{0}) < δ - δ' := by
          by_contra h0
          have hz : δ - δ' = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          have := Ordinal.add_sub_cancel_of_le hδ.le
          rw [hz, add_zero] at this
          exact hδ.ne this
        have h2 : (2 : Ordinal.{0}) < ω ^ (δ - δ') := by
          refine (Ordinal.natCast_lt_omega0 2).trans_le ?_
          have h1le := (Ordinal.isNormal_opow one_lt_omega0).strictMono.monotone
            (Order.one_le_iff_pos.mpr hηpos)
          rwa [Ordinal.opow_one] at h1le
        calc γ₂ = w' + v := rfl
          _ < w' + w' := add_lt_add_right hv w'
          _ = w' * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
          _ < w' * ω ^ (δ - δ') := mul_lt_mul_of_pos_left h2 (Ordinal.opow_pos δ' omega0_pos)
          _ = w := by dsimp [w, w']; rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le hδ.le]
      have hγ₂_q : γ₂ < w * q₂ :=
        hγ₂_w.trans_le ((mul_one w).symm.trans_le (mul_le_mul_right hq₂ w))
      refine ⟨γ₂, hγ₂_q.trans_le (hΔ₂ ▸ le_self_add), ?_, ?_⟩
      · right
        refine ⟨hsmall, le_self_add, ?_⟩
        have hm2 : γ₂ % w' = v := by
          dsimp [γ₂]
          calc (w' + v) % w' = (w' * 1 + v) % w' := by rw [mul_one]
            _ = v := by rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hv]
        exact hm2.symm
      · obtain ⟨m₁, hm₁, ht₁⟩ := ordTail_mul_opow hδ hcase (r := r)
        obtain ⟨m₂, hm₂, ht₂⟩ := ordTail_mul_opow hδ hγ₂_q (r := r)
        rw [hΔ₁] at ht₁; rw [hΔ₂] at ht₂
        right
        rw [ht₁, ht₂]
        refine ⟨?_, ?_, ?_⟩
        · exact ((mul_one w').symm.trans_le (mul_le_mul_right hm₁ w')).trans le_self_add
        · exact ((mul_one w').symm.trans_le (mul_le_mul_right hm₂ w')).trans le_self_add
        · rw [Ordinal.mul_add_mod_self, Ordinal.mul_add_mod_self]

private noncomputable def valOrd {θ : Ordinal.{0}} (x : θ.ToType) : Ordinal.{0} :=
  (Ordinal.ToType.mk.symm x).1

private lemma valOrd_lt {θ : Ordinal.{0}} (x : θ.ToType) : valOrd x < θ :=
  (Ordinal.ToType.mk.symm x).2

private lemma valOrd_lt_iff {θ : Ordinal.{0}} {x y : θ.ToType} :
    valOrd x < valOrd y ↔ x < y :=
  Ordinal.ToType.mk.symm.lt_iff_lt

private lemma valOrd_inj {θ : Ordinal.{0}} {x y : θ.ToType} (h : valOrd x = valOrd y) :
    x = y :=
  Ordinal.ToType.mk.symm.injective (Subtype.ext h)

private noncomputable def tupleEqv (δ θ₁ θ₂ : Ordinal.{0}) {n : ℕ}
    (v₁ : Fin n → θ₁.ToType) (v₂ : Fin n → θ₂.ToType) : Prop :=
  (∀ i j : Fin n, v₁ i < v₁ j ↔ v₂ i < v₂ j) ∧
  (n = 0 → ordEqv δ θ₁ θ₂) ∧
  (∀ i : Fin n, (∀ k : Fin n, v₁ i ≤ v₁ k) → ordEqv δ (valOrd (v₁ i)) (valOrd (v₂ i))) ∧
  (∀ i : Fin n, (∀ k : Fin n, v₁ k ≤ v₁ i) →
    ordEqv δ (ordTail θ₁ (valOrd (v₁ i))) (ordTail θ₂ (valOrd (v₂ i)))) ∧
  (∀ i j : Fin n, v₁ i < v₁ j → (∀ k : Fin n, ¬ (v₁ i < v₁ k ∧ v₁ k < v₁ j)) →
    ordEqv δ (ordTail (valOrd (v₁ j)) (valOrd (v₁ i)))
      (ordTail (valOrd (v₂ j)) (valOrd (v₂ i))))

private lemma tupleEqv_eq_iff {δ θ₁ θ₂ : Ordinal.{0}} {n : ℕ}
    {v₁ : Fin n → θ₁.ToType} {v₂ : Fin n → θ₂.ToType}
    (h : tupleEqv δ θ₁ θ₂ v₁ v₂) (i j : Fin n) :
    v₁ i = v₁ j ↔ v₂ i = v₂ j := by
  constructor
  · intro hij
    rcases lt_trichotomy (v₂ i) (v₂ j) with hlt | heq | hgt
    · exact False.elim ((lt_irrefl (v₁ i)) (hij ▸ (h.1 i j).mpr hlt))
    · exact heq
    · exact False.elim ((lt_irrefl (v₁ i)) (hij ▸ (h.1 j i).mpr hgt))
  · intro hij
    rcases lt_trichotomy (v₁ i) (v₁ j) with hlt | heq | hgt
    · exact False.elim ((lt_irrefl (v₂ i)) (hij ▸ (h.1 i j).mp hlt))
    · exact heq
    · exact False.elim ((lt_irrefl (v₂ i)) (hij ▸ (h.1 j i).mp hgt))

private lemma tupleEqv_le_iff {δ θ₁ θ₂ : Ordinal.{0}} {n : ℕ}
    {v₁ : Fin n → θ₁.ToType} {v₂ : Fin n → θ₂.ToType}
    (h : tupleEqv δ θ₁ θ₂ v₁ v₂) (i j : Fin n) :
    v₁ i ≤ v₁ j ↔ v₂ i ≤ v₂ j := by
  rw [← not_lt, ← not_lt, h.1 j i]

private lemma tupleEqv_symm {δ θ₁ θ₂ : Ordinal.{0}} {n : ℕ}
    {v₁ : Fin n → θ₁.ToType} {v₂ : Fin n → θ₂.ToType}
    (h : tupleEqv δ θ₁ θ₂ v₁ v₂) : tupleEqv δ θ₂ θ₁ v₂ v₁ := by
  refine ⟨fun i j => (h.1 i j).symm, fun hn => ordEqv_symm (h.2.1 hn), ?_, ?_, ?_⟩
  · intro i hi
    exact ordEqv_symm (h.2.2.1 i fun k => (tupleEqv_le_iff h i k).mpr (hi k))
  · intro i hi
    exact ordEqv_symm (h.2.2.2.1 i fun k => (tupleEqv_le_iff h k i).mpr (hi k))
  · intro i j hij hno
    exact ordEqv_symm (h.2.2.2.2 i j ((h.1 i j).mpr hij) fun k ⟨h1, h2⟩ =>
      hno k ⟨(h.1 i k).mp h1, (h.1 k j).mp h2⟩)

private lemma tupleEqv_anti {δ' δ θ₁ θ₂ : Ordinal.{0}} (hδ : δ' ≤ δ) {n : ℕ}
    {v₁ : Fin n → θ₁.ToType} {v₂ : Fin n → θ₂.ToType}
    (h : tupleEqv δ θ₁ θ₂ v₁ v₂) : tupleEqv δ' θ₁ θ₂ v₁ v₂ :=
  ⟨h.1, fun hn => ordEqv_anti hδ (h.2.1 hn),
   fun i hi => ordEqv_anti hδ (h.2.2.1 i hi),
   fun i hi => ordEqv_anti hδ (h.2.2.2.1 i hi),
   fun i j hij hno => ordEqv_anti hδ (h.2.2.2.2 i j hij hno)⟩

private lemma tupleEqv_extend {δ' δ θ₁ θ₂ : Ordinal.{0}} (hδ : δ' < δ) {n : ℕ}
    {v₁ : Fin n → θ₁.ToType} {v₂ : Fin n → θ₂.ToType}
    (h : tupleEqv δ θ₁ θ₂ v₁ v₂) (x₁ : θ₁.ToType) :
    ∃ x₂ : θ₂.ToType, tupleEqv δ' θ₁ θ₂ (Fin.snoc v₁ x₁) (Fin.snoc v₂ x₂) := by
  have heq := tupleEqv_eq_iff h
  have hle := tupleEqv_le_iff h
  by_cases hdup : ∃ i₀ : Fin n, x₁ = v₁ i₀
  · obtain ⟨i₀, rfl⟩ := hdup
    refine ⟨v₂ i₀, ?_⟩
    have h' := tupleEqv_anti hδ.le h
    let idx : Fin (n + 1) → Fin n := Fin.lastCases i₀ id
    have hv1 : ∀ a : Fin (n + 1),
        Fin.snoc (α := fun _ => θ₁.ToType) v₁ (v₁ i₀) a = v₁ (idx a) := by
      intro a; cases a using Fin.lastCases <;> simp [idx]
    have hv2 : ∀ a : Fin (n + 1),
        Fin.snoc (α := fun _ => θ₂.ToType) v₂ (v₂ i₀) a = v₂ (idx a) := by
      intro a; cases a using Fin.lastCases <;> simp [idx]
    refine ⟨?_, fun hn => (Nat.succ_ne_zero n hn).elim, ?_, ?_, ?_⟩
    · intro a b; rw [hv1 a, hv1 b, hv2 a, hv2 b]; exact h'.1 _ _
    · intro a ha; rw [hv1 a, hv2 a]
      exact h'.2.2.1 (idx a) fun k => by
        have hk := ha (Fin.castSucc k); rw [hv1, hv1] at hk; simpa [idx] using hk
    · intro a ha; rw [hv1 a, hv2 a]
      exact h'.2.2.2.1 (idx a) fun k => by
        have hk := ha (Fin.castSucc k); rw [hv1, hv1] at hk; simpa [idx] using hk
    · intro a b hab hno; rw [hv1 a, hv1 b, hv2 a, hv2 b]
      rw [hv1 a, hv1 b] at hab
      exact h'.2.2.2.2 (idx a) (idx b) hab fun k hk =>
        hno (Fin.castSucc k) (by rw [hv1, hv1, hv1]; simpa [idx] using hk)
  push Not at hdup
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨γ₂, hγ₂, hL, hR⟩ := ordEqv_split hδ (h.2.1 rfl) (valOrd_lt x₁)
    let x₂ : θ₂.ToType := Ordinal.ToType.mk ⟨γ₂, hγ₂⟩
    have hx₂ : valOrd x₂ = γ₂ := by simp [valOrd, x₂]
    refine ⟨x₂, ?_, fun hn => (Nat.succ_ne_zero 0 hn).elim, ?_, ?_, ?_⟩
    · intro a b
      cases a using Fin.lastCases with
      | last => cases b using Fin.lastCases with | last => simp | cast j => exact j.elim0
      | cast i => exact i.elim0
    · intro a _
      cases a using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_last, hx₂] using hL
      | cast j => exact j.elim0
    · intro a _
      cases a using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_last, hx₂] using hR
      | cast j => exact j.elim0
    · intro a b hab
      cases a using Fin.lastCases with
      | last => cases b using Fin.lastCases with
        | last => exact (lt_irrefl _ hab).elim
        | cast j => exact j.elim0
      | cast i => exact i.elim0
  · classical
    let Slt : Finset (Fin n) := Finset.univ.filter (fun k => v₁ k < x₁)
    let Sgt : Finset (Fin n) := Finset.univ.filter (fun k => x₁ < v₁ k)
    have hlt_or_gt : ∀ k : Fin n, v₁ k < x₁ ∨ x₁ < v₁ k := fun k =>
      lt_or_gt_of_ne (hdup k).symm
    have h' := tupleEqv_anti hδ.le h
    by_cases hSlt : Slt.Nonempty
    · obtain ⟨iL, hiL_mem, hiL_max⟩ := Slt.exists_max_image v₁ hSlt
      have hiL : v₁ iL < x₁ := (Finset.mem_filter.mp hiL_mem).2
      have hiL_top : ∀ k : Fin n, v₁ k < x₁ → v₁ k ≤ v₁ iL := fun k hk =>
        hiL_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      by_cases hSgt : Sgt.Nonempty
      · obtain ⟨iR, hiR_mem, hiR_min⟩ := Sgt.exists_min_image v₁ hSgt
        have hiR : x₁ < v₁ iR := (Finset.mem_filter.mp hiR_mem).2
        have hiR_bot : ∀ k : Fin n, x₁ < v₁ k → v₁ iR ≤ v₁ k := fun k hk =>
          hiR_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
        have hadj : ∀ k : Fin n, ¬ (v₁ iL < v₁ k ∧ v₁ k < v₁ iR) := by
          intro k ⟨h1, h2⟩
          rcases hlt_or_gt k with hk | hk
          · exact (not_lt_of_ge (hiL_top k hk)) h1
          · exact (not_lt_of_ge (hiR_bot k hk)) h2
        set g₁ := valOrd x₁ - (valOrd (v₁ iL) + 1)
        have hg₁_add : (valOrd (v₁ iL) + 1) + g₁ = valOrd x₁ :=
          Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt (valOrd_lt_iff.mpr hiL))
        have hg₁_lt : g₁ < ordTail (valOrd (v₁ iR)) (valOrd (v₁ iL)) :=
          (Ordinal.isNormal_add_right (valOrd (v₁ iL) + 1)).strictMono.lt_iff_lt.mp (by
            rw [hg₁_add, add_one_add_ordTail (valOrd_lt_iff.mpr (hiL.trans hiR))]
            exact valOrd_lt_iff.mpr hiR)
        obtain ⟨g₂, hg₂_lt, hgL, hgR⟩ :=
          ordEqv_split hδ (h.2.2.2.2 iL iR (hiL.trans hiR) hadj) hg₁_lt
        have hiL2_lt_iR2 : valOrd (v₂ iL) < valOrd (v₂ iR) :=
          valOrd_lt_iff.mpr ((h.1 iL iR).mp (hiL.trans hiR))
        set β₂ := (valOrd (v₂ iL) + 1) + g₂
        have hβ₂_lt_iR2 : β₂ < valOrd (v₂ iR) := by
          calc β₂ < (valOrd (v₂ iL) + 1) + ordTail (valOrd (v₂ iR)) (valOrd (v₂ iL)) :=
                add_lt_add_right hg₂_lt _
            _ = valOrd (v₂ iR) := add_one_add_ordTail hiL2_lt_iR2
        let x₂ : θ₂.ToType := Ordinal.ToType.mk ⟨β₂, hβ₂_lt_iR2.trans (valOrd_lt (v₂ iR))⟩
        have hx₂ : valOrd x₂ = β₂ := by simp [valOrd, x₂]
        have htailL1 : ordTail (valOrd x₁) (valOrd (v₁ iL)) = g₁ := ordTail_eq_of_add hg₁_add
        have htailL2 : ordTail (valOrd x₂) (valOrd (v₂ iL)) = g₂ :=
          ordTail_eq_of_add (by dsimp [β₂] at hx₂; exact hx₂.symm)
        have htailR1 : ordTail (valOrd (v₁ iR)) (valOrd x₁) =
            ordTail (ordTail (valOrd (v₁ iR)) (valOrd (v₁ iL))) g₁ :=
          ordTail_eq_of_add (by
            calc (valOrd x₁ + 1) + ordTail (ordTail (valOrd (v₁ iR)) (valOrd (v₁ iL))) g₁
                = (valOrd (v₁ iL) + 1) + ((g₁ + 1) +
                    ordTail (ordTail (valOrd (v₁ iR)) (valOrd (v₁ iL))) g₁) := by
                  rw [← hg₁_add]; simp only [add_assoc]
              _ = valOrd (v₁ iR) := by
                  rw [add_one_add_ordTail hg₁_lt,
                    add_one_add_ordTail (valOrd_lt_iff.mpr (hiL.trans hiR))])
        have htailR2 : ordTail (valOrd (v₂ iR)) (valOrd x₂) =
            ordTail (ordTail (valOrd (v₂ iR)) (valOrd (v₂ iL))) g₂ :=
          ordTail_eq_of_add (by
            calc (valOrd x₂ + 1) + ordTail (ordTail (valOrd (v₂ iR)) (valOrd (v₂ iL))) g₂
                = (valOrd (v₂ iL) + 1) + ((g₂ + 1) +
                    ordTail (ordTail (valOrd (v₂ iR)) (valOrd (v₂ iL))) g₂) := by
                  rw [hx₂]; dsimp only [β₂]; simp only [add_assoc]
              _ = valOrd (v₂ iR) := by
                  rw [add_one_add_ordTail hg₂_lt, add_one_add_ordTail hiL2_lt_iR2])
        have hiL_x2 : v₂ iL < x₂ := valOrd_lt_iff.mp (by
          rw [hx₂]; exact (lt_add_one _).trans_le le_self_add)
        have hx2_iR : x₂ < v₂ iR := valOrd_lt_iff.mp (by rwa [hx₂])
        have hcmp_left : ∀ k : Fin n, v₁ k < x₁ ↔ v₂ k < x₂ := fun k => by
          constructor
          · intro hk; exact ((hle k iL).mp (hiL_top k hk)).trans_lt hiL_x2
          · intro hk
            by_contra hnk
            have hxk : x₁ < v₁ k := (hlt_or_gt k).resolve_left hnk
            exact (not_lt_of_ge (hx2_iR.le.trans ((hle iR k).mp (hiR_bot k hxk)))) hk
        have hcmp_right : ∀ k : Fin n, x₁ < v₁ k ↔ x₂ < v₂ k := fun k => by
          constructor
          · intro hk; exact hx2_iR.trans_le ((hle iR k).mp (hiR_bot k hk))
          · intro hk
            by_contra hnk
            have hkx : v₁ k < x₁ := (hlt_or_gt k).resolve_right hnk
            exact (not_lt_of_ge (((hle k iL).mp (hiL_top k hkx)).trans hiL_x2.le)) hk
        refine ⟨x₂, ?_, fun hn' => (Nat.succ_ne_zero n hn').elim, ?_, ?_, ?_⟩
        · intro a b
          cases a using Fin.lastCases with
          | last => cases b using Fin.lastCases with
            | last => simp
            | cast j => simpa using hcmp_right j
          | cast i => cases b using Fin.lastCases with
            | last => simpa using hcmp_left i
            | cast j => simpa using h.1 i j
        · intro a ha
          cases a using Fin.lastCases with
          | last => exact (not_lt_of_ge (ha (Fin.castSucc iL)) (by simpa using hiL)).elim
          | cast i => simpa using h'.2.2.1 i fun k => by simpa using ha (Fin.castSucc k)
        · intro a ha
          cases a using Fin.lastCases with
          | last => exact (not_lt_of_ge (ha (Fin.castSucc iR)) (by simpa using hiR)).elim
          | cast i => simpa using h'.2.2.2.1 i fun k => by simpa using ha (Fin.castSucc k)
        · intro a b hab hno
          cases a using Fin.lastCases <;> cases b using Fin.lastCases
          · simp at hab
          · rename_i j
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab ⊢
            have hj_eq : v₁ j = v₁ iR := le_antisymm
              (by_contra fun hgt =>
                hno (Fin.castSucc iR) (by simpa using ⟨hiR, lt_of_not_ge hgt⟩))
              (hiR_bot j hab)
            have hj2_eq : v₂ j = v₂ iR := (heq j iR).mp hj_eq
            rw [hj_eq, hj2_eq, htailR1, htailR2]; exact hgR
          · rename_i i
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab ⊢
            have hi_eq : v₁ i = v₁ iL := le_antisymm (hiL_top i hab)
              (by_contra fun hlt =>
                hno (Fin.castSucc iL) (by simpa using ⟨lt_of_not_ge hlt, hiL⟩))
            have hi2_eq : v₂ i = v₂ iL := (heq i iL).mp hi_eq
            rw [hi_eq, hi2_eq, htailL1, htailL2]; exact hgL
          · rename_i i j
            simp only [Fin.snoc_castSucc] at hab ⊢
            exact h'.2.2.2.2 i j hab fun k hk =>
              hno (Fin.castSucc k) (by simpa using hk)
      · have hall_lt : ∀ k : Fin n, v₁ k < x₁ := fun k =>
          (hlt_or_gt k).resolve_right fun hk =>
            hSgt ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        have hiL_all : ∀ k : Fin n, v₁ k ≤ v₁ iL := fun k => hiL_top k (hall_lt k)
        set g₁ := valOrd x₁ - (valOrd (v₁ iL) + 1)
        have hg₁_add : (valOrd (v₁ iL) + 1) + g₁ = valOrd x₁ :=
          Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt (valOrd_lt_iff.mpr hiL))
        have hg₁_lt : g₁ < ordTail θ₁ (valOrd (v₁ iL)) :=
          (Ordinal.isNormal_add_right (valOrd (v₁ iL) + 1)).strictMono.lt_iff_lt.mp (by
            rw [hg₁_add, add_one_add_ordTail (valOrd_lt (v₁ iL))]
            exact valOrd_lt x₁)
        obtain ⟨g₂, hg₂_lt, hgL, hgR⟩ :=
          ordEqv_split hδ (h.2.2.2.1 iL hiL_all) hg₁_lt
        set β₂ := (valOrd (v₂ iL) + 1) + g₂
        have hβ₂_lt : β₂ < θ₂ := by
          calc β₂ < (valOrd (v₂ iL) + 1) + ordTail θ₂ (valOrd (v₂ iL)) :=
                add_lt_add_right hg₂_lt _
            _ = θ₂ := add_one_add_ordTail (valOrd_lt (v₂ iL))
        let x₂ : θ₂.ToType := Ordinal.ToType.mk ⟨β₂, hβ₂_lt⟩
        have hx₂ : valOrd x₂ = β₂ := by simp [valOrd, x₂]
        have hiL_x2 : v₂ iL < x₂ := valOrd_lt_iff.mp (by
          rw [hx₂]; exact (lt_add_one _).trans_le le_self_add)
        have hall_lt2 : ∀ k : Fin n, v₂ k < x₂ := fun k =>
          ((hle k iL).mp (hiL_all k)).trans_lt hiL_x2
        have htailL1 : ordTail (valOrd x₁) (valOrd (v₁ iL)) = g₁ := ordTail_eq_of_add hg₁_add
        have htailL2 : ordTail (valOrd x₂) (valOrd (v₂ iL)) = g₂ :=
          ordTail_eq_of_add (by dsimp [β₂] at hx₂; exact hx₂.symm)
        have htailR1 : ordTail θ₁ (valOrd x₁) = ordTail (ordTail θ₁ (valOrd (v₁ iL))) g₁ :=
          ordTail_eq_of_add (by
            calc (valOrd x₁ + 1) + ordTail (ordTail θ₁ (valOrd (v₁ iL))) g₁
                = (valOrd (v₁ iL) + 1) + ((g₁ + 1) +
                    ordTail (ordTail θ₁ (valOrd (v₁ iL))) g₁) := by
                  rw [← hg₁_add]; simp only [add_assoc]
              _ = θ₁ := by
                  rw [add_one_add_ordTail hg₁_lt, add_one_add_ordTail (valOrd_lt (v₁ iL))])
        have htailR2 : ordTail θ₂ (valOrd x₂) = ordTail (ordTail θ₂ (valOrd (v₂ iL))) g₂ :=
          ordTail_eq_of_add (by
            calc (valOrd x₂ + 1) + ordTail (ordTail θ₂ (valOrd (v₂ iL))) g₂
                = (valOrd (v₂ iL) + 1) + ((g₂ + 1) +
                    ordTail (ordTail θ₂ (valOrd (v₂ iL))) g₂) := by
                  rw [hx₂]; dsimp only [β₂]; simp only [add_assoc]
              _ = θ₂ := by
                  rw [add_one_add_ordTail hg₂_lt, add_one_add_ordTail (valOrd_lt (v₂ iL))])
        refine ⟨x₂, ?_, fun hn' => (Nat.succ_ne_zero n hn').elim, ?_, ?_, ?_⟩
        · intro a b
          cases a using Fin.lastCases with
          | last => cases b using Fin.lastCases with
            | last => simp
            | cast j => simp [not_lt_of_gt (hall_lt j), not_lt_of_gt (hall_lt2 j)]
          | cast i => cases b using Fin.lastCases with
            | last => simp [hall_lt i, hall_lt2 i]
            | cast j => simpa using h.1 i j
        · intro a ha
          cases a using Fin.lastCases with
          | last => exact (not_lt_of_ge (ha (Fin.castSucc iL)) (by simpa using hiL)).elim
          | cast i => simpa using h'.2.2.1 i fun k => by simpa using ha (Fin.castSucc k)
        · intro a ha
          cases a using Fin.lastCases with
          | last => simpa [htailR1, htailR2] using hgR
          | cast i => exact (not_lt_of_ge (ha (Fin.last n)) (by simpa using hall_lt i)).elim
        · intro a b hab hno
          cases a using Fin.lastCases <;> cases b using Fin.lastCases
          · simp at hab
          · rename_i j
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact (not_lt_of_gt (hall_lt j) hab).elim
          · rename_i i
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab ⊢
            have hi_eq : v₁ i = v₁ iL := le_antisymm (hiL_all i)
              (by_contra fun hlt =>
                hno (Fin.castSucc iL) (by simpa using ⟨lt_of_not_ge hlt, hiL⟩))
            have hi2_eq : v₂ i = v₂ iL := (heq i iL).mp hi_eq
            rw [hi_eq, hi2_eq, htailL1, htailL2]; exact hgL
          · rename_i i j
            simp only [Fin.snoc_castSucc] at hab ⊢
            exact h'.2.2.2.2 i j hab fun k hk =>
              hno (Fin.castSucc k) (by simpa using hk)
    · have hall_gt : ∀ k : Fin n, x₁ < v₁ k := fun k =>
        (hlt_or_gt k).resolve_left fun hk =>
          hSlt ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      have hSgt : Sgt.Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_gt ⟨0, hn⟩⟩⟩
      obtain ⟨iR, hiR_mem, hiR_min⟩ := Sgt.exists_min_image v₁ hSgt
      have hiR : x₁ < v₁ iR := hall_gt iR
      have hiR_all : ∀ k : Fin n, v₁ iR ≤ v₁ k := fun k =>
        hiR_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hall_gt k⟩)
      obtain ⟨γ₂, hγ₂_lt, hL, hR⟩ :=
        ordEqv_split hδ (h.2.2.1 iR hiR_all) (valOrd_lt_iff.mpr hiR)
      let x₂ : θ₂.ToType := Ordinal.ToType.mk ⟨γ₂, hγ₂_lt.trans (valOrd_lt (v₂ iR))⟩
      have hx₂ : valOrd x₂ = γ₂ := by simp [valOrd, x₂]
      have hx2_iR : x₂ < v₂ iR := valOrd_lt_iff.mp (by rwa [hx₂])
      have hall_gt2 : ∀ k : Fin n, x₂ < v₂ k := fun k =>
        hx2_iR.trans_le ((hle iR k).mp (hiR_all k))
      refine ⟨x₂, ?_, fun hn' => (Nat.succ_ne_zero n hn').elim, ?_, ?_, ?_⟩
      · intro a b
        cases a using Fin.lastCases with
        | last => cases b using Fin.lastCases with
          | last => simp
          | cast j => simp [hall_gt j, hall_gt2 j]
        | cast i => cases b using Fin.lastCases with
          | last => simp [not_lt_of_gt (hall_gt i), not_lt_of_gt (hall_gt2 i)]
          | cast j => simpa using h.1 i j
      · intro a ha
        cases a using Fin.lastCases with
        | last => simpa [hx₂] using hL
        | cast i => exact (not_lt_of_ge (ha (Fin.last n)) (by simpa using hall_gt i)).elim
      · intro a ha
        cases a using Fin.lastCases with
        | last => exact (not_lt_of_ge (ha (Fin.castSucc iR)) (by simpa using hiR)).elim
        | cast i => simpa using h'.2.2.2.1 i fun k => by simpa using ha (Fin.castSucc k)
      · intro a b hab hno
        cases a using Fin.lastCases <;> cases b using Fin.lastCases
        · simp at hab
        · rename_i j
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab ⊢
          have hj_eq : v₁ j = v₁ iR := le_antisymm
            (by_contra fun hgt =>
              hno (Fin.castSucc iR) (by simpa using ⟨hiR, lt_of_not_ge hgt⟩))
            (hiR_all j)
          have hj2_eq : v₂ j = v₂ iR := (heq j iR).mp hj_eq
          rw [hj_eq, hj2_eq, hx₂]; exact hR
        · rename_i i
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact (not_lt_of_gt (hall_gt i) hab).elim
        · rename_i i j
          simp only [Fin.snoc_castSucc] at hab ⊢
          exact h'.2.2.2.2 i j hab fun k hk =>
            hno (Fin.castSucc k) (by simpa using hk)

private noncomputable def sigmaQRank : {n : ℕ} → SigmaLω1ωFormula n → Ordinal.{0}
  | _, .top => 0
  | _, .bot => 0
  | _, .eq _ _ => 0
  | _, .rel _ _ => 0
  | _, .not φ => sigmaQRank φ
  | _, .and φ ψ => max (sigmaQRank φ) (sigmaQRank ψ)
  | _, .or φ ψ => max (sigmaQRank φ) (sigmaQRank ψ)
  | _, .iInf φs => ⨆ k : ℕ, sigmaQRank (φs k)
  | _, .iSup φs => ⨆ k : ℕ, sigmaQRank (φs k)
  | _, .ex φ => sigmaQRank φ + 1
  | _, .all φ => sigmaQRank φ + 1

private lemma sigmaQRank_lt_omega1 :
    ∀ {n : ℕ} (φ : SigmaLω1ωFormula n), sigmaQRank φ < omega1Ord
  | _, .top => omega1Ord_pos
  | _, .bot => omega1Ord_pos
  | _, .eq _ _ => omega1Ord_pos
  | _, .rel _ _ => omega1Ord_pos
  | _, .not φ => sigmaQRank_lt_omega1 φ
  | _, .and φ ψ => max_lt (sigmaQRank_lt_omega1 φ) (sigmaQRank_lt_omega1 ψ)
  | _, .or φ ψ => max_lt (sigmaQRank_lt_omega1 φ) (sigmaQRank_lt_omega1 ψ)
  | _, .iInf φs =>
    Ordinal.iSup_lt_of_lt_cof
      (by rw [omega1Ord, Cardinal.isRegular_aleph_one.cof_ord]; simp)
      (fun k => sigmaQRank_lt_omega1 (φs k))
  | _, .iSup φs =>
    Ordinal.iSup_lt_of_lt_cof
      (by rw [omega1Ord, Cardinal.isRegular_aleph_one.cof_ord]; simp)
      (fun k => sigmaQRank_lt_omega1 (φs k))
  | _, .ex φ => (isSuccLimit_ord aleph0_le_aleph1).succ_lt (sigmaQRank_lt_omega1 φ)
  | _, .all φ => (isSuccLimit_ord aleph0_le_aleph1).succ_lt (sigmaQRank_lt_omega1 φ)

private lemma ordStruct_holds_of_tupleEqv {θ₁ θ₂ : Ordinal.{0}} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∀ {n : ℕ} (φ : SigmaLω1ωFormula n) (v₁ : Fin n → θ₁.ToType) (v₂ : Fin n → θ₂.ToType),
      tupleEqv (sigmaQRank φ) θ₁ θ₂ v₁ v₂ →
        (SigmaFormulaHolds (ordStruct θ₁ hθ₁) φ v₁ ↔
          SigmaFormulaHolds (ordStruct θ₂ hθ₂) φ v₂)
  | _, .top, _, _, _ => Iff.rfl
  | _, .bot, _, _, _ => Iff.rfl
  | _, .eq i j, _, _, h => tupleEqv_eq_iff h i j
  | _, .rel i j, _, _, h => h.1 i j
  | _, .not φ, v₁, v₂, h => not_congr (ordStruct_holds_of_tupleEqv hθ₁ hθ₂ φ v₁ v₂ h)
  | _, .and φ ψ, v₁, v₂, h =>
    and_congr
      (ordStruct_holds_of_tupleEqv hθ₁ hθ₂ φ v₁ v₂ (tupleEqv_anti (le_max_left _ _) h))
      (ordStruct_holds_of_tupleEqv hθ₁ hθ₂ ψ v₁ v₂ (tupleEqv_anti (le_max_right _ _) h))
  | _, .or φ ψ, v₁, v₂, h =>
    or_congr
      (ordStruct_holds_of_tupleEqv hθ₁ hθ₂ φ v₁ v₂ (tupleEqv_anti (le_max_left _ _) h))
      (ordStruct_holds_of_tupleEqv hθ₁ hθ₂ ψ v₁ v₂ (tupleEqv_anti (le_max_right _ _) h))
  | _, .iInf φs, v₁, v₂, h => forall_congr' fun k =>
    have hk : sigmaQRank (φs k) ≤ sigmaQRank (.iInf φs) :=
      le_ciSup (f := fun j => sigmaQRank (φs j)) Ordinal.bddAbove_of_small k
    ordStruct_holds_of_tupleEqv hθ₁ hθ₂ (φs k) v₁ v₂ (tupleEqv_anti hk h)
  | _, .iSup φs, v₁, v₂, h => exists_congr fun k =>
    have hk : sigmaQRank (φs k) ≤ sigmaQRank (.iSup φs) :=
      le_ciSup (f := fun j => sigmaQRank (φs j)) Ordinal.bddAbove_of_small k
    ordStruct_holds_of_tupleEqv hθ₁ hθ₂ (φs k) v₁ v₂ (tupleEqv_anti hk h)
  | _, .ex φ, v₁, v₂, h => by
    have hlt : sigmaQRank φ < sigmaQRank (.ex φ) := lt_add_one (sigmaQRank φ)
    constructor
    · rintro ⟨x₁, hx₁⟩
      obtain ⟨x₂, hx₂⟩ := tupleEqv_extend hlt h x₁
      exact ⟨x₂, (ordStruct_holds_of_tupleEqv hθ₁ hθ₂ φ _ _ hx₂).mp hx₁⟩
    · rintro ⟨x₂, hx₂⟩
      obtain ⟨x₁, hx₁⟩ := tupleEqv_extend hlt (tupleEqv_symm h) x₂
      exact ⟨x₁, (ordStruct_holds_of_tupleEqv hθ₁ hθ₂ φ _ _ (tupleEqv_symm hx₁)).mpr hx₂⟩
  | _, .all φ, v₁, v₂, h => by
    have hlt : sigmaQRank φ < sigmaQRank (.all φ) := lt_add_one (sigmaQRank φ)
    constructor
    · intro hx₁ x₂
      obtain ⟨x₁, hx₁'⟩ := tupleEqv_extend hlt (tupleEqv_symm h) x₂
      exact (ordStruct_holds_of_tupleEqv hθ₁ hθ₂ φ _ _ (tupleEqv_symm hx₁')).mp (hx₁ x₁)
    · intro hx₂ x₁
      obtain ⟨x₂, hx₂'⟩ := tupleEqv_extend hlt h x₁
      exact (ordStruct_holds_of_tupleEqv hθ₁ hθ₂ φ _ _ hx₂').mpr (hx₂ x₂)

private lemma ord_mod_omega0_opow_eq_zero {κ : Cardinal.{0}} (hκ : ℵ₁ ≤ κ)
    {δ : Ordinal.{0}} (hδ : δ < omega1Ord) :
    ω ^ δ ≤ κ.ord ∧ κ.ord % ω ^ δ = 0 := by
  have hδc : δ.card ≤ ℵ₀ := by
    have hlt : δ.card < ℵ₁ := Cardinal.lt_ord.mp hδ
    have h1 : (ℵ₁ : Cardinal.{0}) = Order.succ ℵ₀ := by
      simp
    rwa [h1, Order.lt_succ_iff] at hlt
  have hwc : (ω ^ δ).card ≤ ℵ₀ := by
    refine (Ordinal.card_opow_le ω δ).trans ?_
    simp [hδc]
  have hwlt : ω ^ δ < κ.ord :=
    Cardinal.lt_ord.mpr ((hwc.trans_lt aleph0_lt_aleph1).trans_le hκ)
  refine ⟨hwlt.le, ?_⟩
  set w := (ω : Ordinal.{0}) ^ δ
  have hdiv : w * (κ.ord / w) + κ.ord % w = κ.ord := Ordinal.div_add_mod κ.ord w
  have hrlt : κ.ord % w < κ.ord := (Ordinal.mod_lt κ.ord (Ordinal.opow_pos δ omega0_pos).ne').trans hwlt
  have hqeq : w * (κ.ord / w) = κ.ord := by
    apply le_antisymm (le_self_add.trans_eq hdiv)
    by_contra hlt
    replace hlt : w * (κ.ord / w) < κ.ord := lt_of_not_ge hlt
    have hc1 : (w * (κ.ord / w)).card < κ := Cardinal.lt_ord.mp hlt
    have hc2 : (κ.ord % w).card < κ := Cardinal.lt_ord.mp hrlt
    have hinf : ℵ₀ ≤ κ := aleph0_le_aleph1.trans hκ
    have hsum : (w * (κ.ord / w) + κ.ord % w).card < κ := by
      rw [Ordinal.card_add]
      exact Cardinal.add_lt_of_lt hinf hc1 hc2
    rw [hdiv, Cardinal.card_ord] at hsum
    exact lt_irrefl κ hsum
  have hzero : κ.ord + κ.ord % w = κ.ord + 0 := by
    rw [add_zero]
    calc κ.ord + κ.ord % w = w * (κ.ord / w) + κ.ord % w := by rw [hqeq]
      _ = κ.ord := hdiv
  exact (add_right_inj κ.ord).mp hzero

private lemma omega1_equiv_bigOrd :
    Lω1ωEquiv (ordStruct omega1Ord omega1Ord_pos) (ordStruct bigOrd bigOrd_pos) := by
  intro φ
  refine ordStruct_holds_of_tupleEqv omega1Ord_pos bigOrd_pos φ Fin.elim0 Fin.elim0 ?_
  have hδ := sigmaQRank_lt_omega1 φ
  have h1 := ord_mod_omega0_opow_eq_zero (le_rfl : (ℵ₁ : Cardinal.{0}) ≤ ℵ₁) hδ
  have h2 := ord_mod_omega0_opow_eq_zero aleph1_le_bigCard hδ
  exact ⟨fun i => i.elim0, fun _ => Or.inr ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-! ### Section 3: The Erdős–Rado partition theorem -/

private lemma card_pigeonhole {α β : Type} {ν : Cardinal.{0}} (hν : ℵ₀ ≤ ν)
    (hα : Order.succ ν ≤ #α) (hβ : #β ≤ ν) (g : α → β) :
    ∃ b : β, Order.succ ν ≤ #{ a : α // g a = b } := by
  by_contra hall
  push Not at hall
  have hle : ∀ b : β, #{ a : α // g a = b } ≤ ν := fun b => Order.le_of_lt_succ (hall b)
  have hsum : #α ≤ ν := by
    have heq : #α = Cardinal.sum (fun b : β => #{ a : α // g a = b }) := by
      rw [← Cardinal.mk_sigma]
      exact Cardinal.mk_congr (Equiv.sigmaFiberEquiv g).symm
    rw [heq]
    calc Cardinal.sum (fun b : β => #{ a : α // g a = b })
        ≤ Cardinal.sum (fun _ : β => ν) := Cardinal.sum_le_sum _ _ hle
      _ = #β * ν := by simp
      _ ≤ ν * ν := mul_le_mul_left hβ ν
      _ = ν := Cardinal.mul_eq_self hν
  exact (not_lt_of_ge hsum) ((Order.lt_succ ν).trans_le hα)

private noncomputable def erStep {S C : Type} [LinearOrder S] [IsWellOrder S (· < ·)]
    {k : ℕ} (col : (Fin (k + 2) → S) → C) (x : S) {Idx : Type} [LinearOrder Idx]
    (ξ : Idx) (prev : (η : { η : Idx // η < ξ }) → S) : S :=
  let Good : S → Prop := fun y =>
    (∀ η : { η : Idx // η < ξ }, prev η < y) ∧
    (∀ t : Fin (k + 1) → { η : Idx // η < ξ },
      col (Fin.snoc (fun i => prev (t i)) y) = col (Fin.snoc (fun i => prev (t i)) x))
  @dite _ (∃ y : S, Good y) (Classical.propDecidable _)
    (fun h => WellFounded.min (IsWellFounded.wf (r := (· < ·))) { y | Good y } h)
    (fun _ => x)

private noncomputable def erSeq {S C : Type} [LinearOrder S] [IsWellOrder S (· < ·)]
    {k : ℕ} (col : (Fin (k + 2) → S) → C) (x : S) {Idx : Type} [LinearOrder Idx]
    [IsWellOrder Idx (· < ·)] (ξ : Idx) : S :=
  WellFounded.fix (IsWellFounded.wf (r := (· < ·)))
    (fun a rec => erStep col x a (fun η => rec η.1 η.2)) ξ

private lemma erSeq_eq {S C : Type} [LinearOrder S] [IsWellOrder S (· < ·)]
    {k : ℕ} (col : (Fin (k + 2) → S) → C) (x : S) {Idx : Type} [LinearOrder Idx]
    [IsWellOrder Idx (· < ·)] (ξ : Idx) :
    erSeq col x ξ = erStep col x ξ (fun η => erSeq col x η.1) :=
  WellFounded.fix_eq (IsWellFounded.wf (r := (· < ·)))
    (fun a rec => erStep col x a (fun η => rec η.1 η.2)) ξ

private lemma erdos_rado :
    ∀ (k : ℕ) {ν : Cardinal.{0}} (_hν : ℵ₀ ≤ ν)
      {S : Type} [LinearOrder S] [IsWellOrder S (· < ·)]
      (_hS : Order.succ (((fun x : Cardinal.{0} => (2 : Cardinal.{0}) ^ x)^[k]) ν) ≤ #S)
      {C : Type} (_hC : #C ≤ ν)
      (col : (Fin (k + 1) → S) → C),
      ∃ (H : Set S) (c : C), Order.succ ν ≤ #H ∧
        ∀ f : Fin (k + 1) → S, StrictMono f → (∀ i, f i ∈ H) → col f = c
  | 0, ν, hν, S, _, _, hS, C, hC, col => by
    obtain ⟨c, hc⟩ := card_pigeonhole hν hS hC (fun x : S => col (fun _ => x))
    refine ⟨{ x : S | col (fun _ => x) = c }, c, hc, fun f _ hf => ?_⟩
    have heq : f = (fun _ : Fin 1 => f 0) := funext fun i => by cases i using Fin.cases with | zero => rfl | succ j => exact j.elim0
    rw [heq]; exact hf 0
  | k + 1, ν, hν, S, _, _, hS, C, hC, col => by
    set μ : Cardinal.{0} := ((fun x : Cardinal.{0} => (2 : Cardinal.{0}) ^ x)^[k]) ν
    have hνμ : ν ≤ μ := self_le_iterate_two_pow k ν
    have hμ : ℵ₀ ≤ μ := hν.trans hνμ
    have hS' : Order.succ ((2 : Cardinal.{0}) ^ μ) ≤ #S := by
      simpa [μ, Function.iterate_succ_apply'] using hS
    have hCμ : #C ≤ μ := hC.trans hνμ
    let Idx : Type := (Order.succ μ).ord.ToType
    have hIdx : #Idx = Order.succ μ := by simp [Idx]
    let GoodAt : S → Idx → S → Prop := fun x ξ y =>
      (∀ η : { η : Idx // η < ξ }, erSeq col x η.1 < y) ∧
      (∀ t : Fin (k + 1) → { η : Idx // η < ξ },
        col (Fin.snoc (fun i => erSeq col x (t i).1) y) =
          col (Fin.snoc (fun i => erSeq col x (t i).1) x))
    let Ok : S → Idx → Prop := fun x ξ => ∀ η : Idx, η < ξ → erSeq col x η < x
    have hgood_self : ∀ x ξ, Ok x ξ → GoodAt x ξ x := fun x ξ hok =>
      ⟨fun η => hok η.1 η.2, fun _ => rfl⟩
    let Prof (ξ : Idx) : Type :=
      (η : { η : Idx // η ≤ ξ }) → (Fin (k + 1) → { ζ : Idx // ζ < η.1 }) → C
    let profOf (ξ : Idx) (x : S) : Prof ξ :=
      fun η t => col (Fin.snoc (fun i => erSeq col x (t i).1) x)
    have hseq_unique : ∀ (ξ : Idx) (x₁ x₂ : S),
        Ok x₁ ξ → Ok x₂ ξ → profOf ξ x₁ = profOf ξ x₂ →
        ∀ η : { η : Idx // η ≤ ξ }, erSeq col x₁ η.1 = erSeq col x₂ η.1 := by
      intro ξ x₁ x₂ hok₁ hok₂ hp η
      induction η using WellFoundedLT.induction with
      | ind η ih =>
      have hset : { y : S | GoodAt x₁ η.1 y } = { y : S | GoodAt x₂ η.1 y } := by
        ext y
        have hprev : ∀ ζ : { ζ : Idx // ζ < η.1 },
            erSeq col x₁ ζ.1 = erSeq col x₂ ζ.1 := fun ζ =>
          ih ⟨ζ.1, ζ.2.le.trans η.2⟩ ζ.2
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun ζ => hprev ζ ▸ h1 ζ, fun t => ?_⟩
          have hfn : (fun i : Fin (k + 1) => erSeq col x₂ (t i).1) =
              (fun i : Fin (k + 1) => erSeq col x₁ (t i).1) :=
            funext fun i => (hprev (t i)).symm
          have hpt : profOf ξ x₁ η t = profOf ξ x₂ η t := congrFun (congrFun hp η) t
          exact (congrArg (fun u => col (Fin.snoc u y)) hfn).trans ((h2 t).trans hpt)
        · rintro ⟨h1, h2⟩
          refine ⟨fun ζ => (hprev ζ).symm ▸ h1 ζ, fun t => ?_⟩
          have hfn : (fun i : Fin (k + 1) => erSeq col x₁ (t i).1) =
              (fun i : Fin (k + 1) => erSeq col x₂ (t i).1) :=
            funext fun i => hprev (t i)
          have hpt : profOf ξ x₁ η t = profOf ξ x₂ η t := congrFun (congrFun hp η) t
          exact (congrArg (fun u => col (Fin.snoc u y)) hfn).trans ((h2 t).trans hpt.symm)
      have hex₁ : ∃ y : S, GoodAt x₁ η.1 y :=
        ⟨x₁, hgood_self x₁ η.1 fun ζ hζ => hok₁ ζ (hζ.trans_le η.2)⟩
      have hex₂ : ∃ y : S, GoodAt x₂ η.1 y :=
        ⟨x₂, hgood_self x₂ η.1 fun ζ hζ => hok₂ ζ (hζ.trans_le η.2)⟩
      classical
      rw [erSeq_eq col x₁ η.1, erSeq_eq col x₂ η.1]
      dsimp only [erStep]
      rw [dif_pos hex₁, dif_pos hex₂]
      have hmin : ∀ (A B : Set S) (hA : A.Nonempty) (hB : B.Nonempty), A = B →
          WellFounded.min (IsWellFounded.wf (r := (· < ·))) A hA =
            WellFounded.min (IsWellFounded.wf (r := (· < ·))) B hB := by
        rintro A _ _ _ rfl; rfl
      exact hmin _ _ hex₁ hex₂ hset
    have hIio_le : ∀ η : Idx, #{ ζ : Idx // ζ < η } ≤ μ := by
      intro η
      let o := (Ordinal.ToType.mk.symm η).1
      have ho : o < (Order.succ μ).ord := (Ordinal.ToType.mk.symm η).2
      have heqv : { ζ : Idx // ζ < η } ≃ o.ToType :=
        ((Equiv.subtypeEquiv Ordinal.ToType.mk.symm.toEquiv
          (fun ζ => Ordinal.ToType.mk.symm.lt_iff_lt.symm)).trans
          { toFun := fun z : { w : Set.Iio (Order.succ μ).ord // w < Ordinal.ToType.mk.symm η } =>
              (⟨z.1.1, z.2⟩ : Set.Iio o)
            invFun := fun z : Set.Iio o => ⟨⟨z.1, z.2.trans ho⟩, z.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }).trans Ordinal.ToType.mk.toEquiv
      rw [Cardinal.mk_congr heqv]
      have hlt : o.card < Order.succ μ := Cardinal.lt_ord.mp ho
      simp only [Cardinal.mk_toType]; exact Order.le_of_lt_succ hlt
    have hIic_le : ∀ ξ : Idx, #{ η : Idx // η ≤ ξ } ≤ μ := by
      intro ξ
      have heqv : { η : Idx // η ≤ ξ } ≃ Option { η : Idx // η < ξ } :=
        { toFun := fun z => if h : z.1 < ξ then some ⟨z.1, h⟩ else none
          invFun := fun o => match o with
            | some z => ⟨z.1, z.2.le⟩
            | none => ⟨ξ, le_rfl⟩
          left_inv := fun z => by
            by_cases h : z.1 < ξ
            · simp [h]
            · have he : z.1 = ξ := le_antisymm z.2 (le_of_not_gt h)
              simp only [dif_neg h]; exact Subtype.ext he.symm
          right_inv := fun o => by
            cases o with
            | none => simp
            | some z => simp [z.2] }
      rw [Cardinal.mk_congr heqv, Cardinal.mk_option]
      exact Cardinal.add_le_of_le hμ (hIio_le ξ) (Cardinal.natCast_le_aleph0.trans hμ)
    have hProf_le : ∀ ξ : Idx, #(Prof ξ) ≤ (2 : Cardinal.{0}) ^ μ := by
      intro ξ
      have hfactor : ∀ η : { η : Idx // η ≤ ξ },
          #((Fin (k + 1) → { ζ : Idx // ζ < η.1 }) → C) ≤ (2 : Cardinal.{0}) ^ μ := by
        intro η
        simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin]
        have hdom : #{ ζ : Idx // ζ < η.1 } ^ ((k + 1 : ℕ) : Cardinal.{0}) ≤ μ :=
          (Cardinal.power_le_power_right (hIio_le η.1)).trans
            (Cardinal.power_nat_le hμ)
        calc #C ^ (#{ ζ : Idx // ζ < η.1 } ^ ((k + 1 : ℕ) : Cardinal.{0}))
            ≤ ((2 : Cardinal.{0}) ^ μ) ^ (#{ ζ : Idx // ζ < η.1 } ^ ((k + 1 : ℕ) : Cardinal.{0})) :=
              Cardinal.power_le_power_right (hCμ.trans (Cardinal.cantor μ).le)
          _ ≤ ((2 : Cardinal.{0}) ^ μ) ^ μ :=
              Cardinal.power_le_power_left (fun h => (Cardinal.cantor _).not_ge (h ▸ zero_le)) hdom
          _ = (2 : Cardinal.{0}) ^ (μ * μ) := (by rw [← Cardinal.power_mul])
          _ = (2 : Cardinal.{0}) ^ μ := by rw [Cardinal.mul_eq_self hμ]
      rw [Cardinal.mk_pi]
      calc Cardinal.prod (fun η : { η : Idx // η ≤ ξ } =>
              #((Fin (k + 1) → { ζ : Idx // ζ < η.1 }) → C))
          ≤ Cardinal.prod (fun _ : { η : Idx // η ≤ ξ } => (2 : Cardinal.{0}) ^ μ) :=
            Cardinal.prod_le_prod _ _ hfactor
        _ = ((2 : Cardinal.{0}) ^ μ) ^ #{ η : Idx // η ≤ ξ } := by simp
        _ ≤ ((2 : Cardinal.{0}) ^ μ) ^ μ :=
            Cardinal.power_le_power_left (fun h => (Cardinal.cantor _).not_ge (h ▸ zero_le)) (hIic_le ξ)
        _ = (2 : Cardinal.{0}) ^ (μ * μ) := (by rw [← Cardinal.power_mul])
        _ = (2 : Cardinal.{0}) ^ μ := by rw [Cardinal.mul_eq_self hμ]
    let BadAt (ξ : Idx) : Set S := { z : S | ∃ x : S, Ok x ξ ∧ z = erSeq col x ξ }
    have hBadAt : ∀ ξ : Idx, #(BadAt ξ) ≤ (2 : Cardinal.{0}) ^ μ := by
      intro ξ
      let f : BadAt ξ → Prof ξ := fun z => profOf ξ (Classical.choose z.2)
      have hfinj : Function.Injective f := by
        intro z₁ z₂ hfz
        have h1 := Classical.choose_spec z₁.2
        have h2 := Classical.choose_spec z₂.2
        have heq := hseq_unique ξ _ _ h1.1 h2.1 hfz ⟨ξ, le_rfl⟩
        exact Subtype.ext (h1.2.trans (heq.trans h2.2.symm))
      exact (Cardinal.mk_le_of_injective hfinj).trans (hProf_le ξ)
    let Bad : Set S := ⋃ ξ : Idx, BadAt ξ
    have hBad : #Bad ≤ (2 : Cardinal.{0}) ^ μ := by
      have h2μ : ℵ₀ ≤ (2 : Cardinal.{0}) ^ μ := hμ.trans (Cardinal.cantor μ).le
      calc #Bad ≤ Cardinal.sum (fun ξ : Idx => #(BadAt ξ)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : Idx => (2 : Cardinal.{0}) ^ μ) :=
            Cardinal.sum_le_sum _ _ hBadAt
        _ = #Idx * (2 : Cardinal.{0}) ^ μ := by simp
        _ ≤ (2 : Cardinal.{0}) ^ μ * (2 : Cardinal.{0}) ^ μ := by
            rw [hIdx]
            exact mul_le_mul_left (Order.succ_le_of_lt (Cardinal.cantor μ)) _
        _ = (2 : Cardinal.{0}) ^ μ := Cardinal.mul_eq_self h2μ
    have hex_star : ∃ xStar : S, xStar ∉ Bad := by
      by_contra hall
      push Not at hall
      have huniv : Bad = Set.univ := Set.eq_univ_of_forall hall
      have hle : #S ≤ (2 : Cardinal.{0}) ^ μ := by
        rw [← Cardinal.mk_univ, ← huniv]; exact hBad
      exact (not_lt_of_ge hle) ((Order.lt_succ _).trans_le hS')
    obtain ⟨xStar, hxStar⟩ := hex_star
    have hlt_star : ∀ ξ : Idx, erSeq col xStar ξ < xStar := by
      intro ξ
      induction ξ using WellFoundedLT.induction with
      | ind ξ ih =>
      have hok : Ok xStar ξ := ih
      have hne : xStar ≠ erSeq col xStar ξ := fun heq =>
        hxStar (Set.mem_iUnion.mpr ⟨ξ, ⟨xStar, hok, heq⟩⟩)
      have hex : ∃ y : S, GoodAt xStar ξ y := ⟨xStar, hgood_self xStar ξ hok⟩
      have hnot : ¬ xStar < erSeq col xStar ξ := by
        classical
        rw [erSeq_eq col xStar ξ]
        dsimp only [erStep]
        rw [dif_pos hex]
        exact WellFounded.not_lt_min (IsWellFounded.wf (r := (· < ·)))
          { y : S | GoodAt xStar ξ y } (hgood_self xStar ξ hok)
      exact lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
    have hgood_star : ∀ ξ : Idx, GoodAt xStar ξ (erSeq col xStar ξ) := by
      intro ξ
      have hex : ∃ y : S, GoodAt xStar ξ y :=
        ⟨xStar, hgood_self xStar ξ fun η _ => hlt_star η⟩
      have hmem : GoodAt xStar ξ
          (WellFounded.min (IsWellFounded.wf (r := (· < ·))) { y : S | GoodAt xStar ξ y } hex) :=
        WellFounded.min_mem (IsWellFounded.wf (r := (· < ·))) { y : S | GoodAt xStar ξ y } hex
      have heq : erSeq col xStar ξ =
          WellFounded.min (IsWellFounded.wf (r := (· < ·))) { y : S | GoodAt xStar ξ y } hex := by
        classical
        rw [erSeq_eq col xStar ξ]; dsimp only [erStep]; rw [dif_pos hex]
      exact heq.symm ▸ hmem
    have hmono : StrictMono (erSeq col xStar : Idx → S) := fun η ξ hηξ =>
      (hgood_star ξ).1 ⟨η, hηξ⟩
    let col' : (Fin (k + 1) → Idx) → C :=
      fun t => col (Fin.snoc (fun i => erSeq col xStar (t i)) xStar)
    obtain ⟨I, c, hI, hImono⟩ :=
      erdos_rado k hν (S := Idx) (by rw [hIdx]) hC col'
    refine ⟨erSeq col xStar '' I, c, ?_, ?_⟩
    · rwa [Cardinal.mk_image_eq hmono.injective]
    · intro f hf hfmem
      choose g hgI hgf using hfmem
      have hgmono : StrictMono g := fun i j hij => by
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hlt
        · have : f i = f j := by rw [← hgf i, ← hgf j, heq]
          exact (hf hij).ne this
        · have : f j < f i := by rw [← hgf i, ← hgf j]; exact hmono hlt
          exact (not_lt_of_gt (hf hij)) this
      have hfeq : f = Fin.snoc (fun i : Fin (k + 1) => erSeq col xStar (g (Fin.castSucc i)))
          (erSeq col xStar (g (Fin.last (k + 1)))) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hgf]
      let t : Fin (k + 1) → { η : Idx // η < g (Fin.last (k + 1)) } :=
        fun i => ⟨g (Fin.castSucc i), hgmono (Fin.castSucc_lt_last i)⟩
      rw [hfeq, (hgood_star (g (Fin.last (k + 1)))).2 t]
      exact hImono (fun i => g (Fin.castSucc i))
        (fun i j hij => hgmono (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (fun i => hgI (Fin.castSucc i))

/-! ### Section 4: Normalized formulas, countable subformulas, and well-order preservation -/

private inductive NFormula (sig : ExtRelSig) : ℕ → Type
  | eq {n : ℕ} : Fin n → Fin n → NFormula sig n
  | relR {n : ℕ} : Fin n → Fin n → NFormula sig n
  | relX {n : ℕ} : Fin n → NFormula sig n
  | relY {n : ℕ} : Fin n → NFormula sig n
  | extra {n : ℕ} (i : Fin sig.extraCount) :
      (Fin (sig.extraArity i) → Fin n) → NFormula sig n
  | not {n : ℕ} : NFormula sig n → NFormula sig n
  | iInf {n : ℕ} : (ℕ → NFormula sig n) → NFormula sig n
  | ex {n : ℕ} : NFormula sig (n + 1) → NFormula sig n

private def NHolds {sig : ExtRelSig} (M : ExtStruct sig) :
    {n : ℕ} → NFormula sig n → (Fin n → M.Carrier) → Prop
  | _, .eq i j, v => v i = v j
  | _, .relR i j, v => M.relR (v i) (v j)
  | _, .relX i, v => M.relX (v i)
  | _, .relY i, v => M.relY (v i)
  | _, .extra i f, v => M.extraRel i (fun j => v (f j))
  | _, .not φ, v => ¬ NHolds M φ v
  | _, .iInf φs, v => ∀ k : ℕ, NHolds M (φs k) v
  | _, .ex φ, v => ∃ x : M.Carrier, NHolds M φ (Fin.snoc v x)

private def toNFormula {sig : ExtRelSig} :
    {n : ℕ} → Lω1ωFormula sig n → NFormula sig n
  | _, .top => .not (.ex (.not (.eq (Fin.last _) (Fin.last _))))
  | _, .bot => .ex (.not (.eq (Fin.last _) (Fin.last _)))
  | _, .eq i j => .eq i j
  | _, .relR i j => .relR i j
  | _, .relX i => .relX i
  | _, .relY i => .relY i
  | _, .extra i f => .extra i f
  | _, .not φ => .not (toNFormula φ)
  | _, .and φ ψ => .iInf (fun k => if k = 0 then toNFormula φ else toNFormula ψ)
  | _, .or φ ψ =>
    .not (.iInf (fun k => .not (if k = 0 then toNFormula φ else toNFormula ψ)))
  | _, .iInf φs => .iInf (fun k => toNFormula (φs k))
  | _, .iSup φs => .not (.iInf (fun k => .not (toNFormula (φs k))))
  | _, .ex φ => .ex (toNFormula φ)
  | _, .all φ => .not (.ex (.not (toNFormula φ)))

private lemma nHolds_toNFormula {sig : ExtRelSig} (M : ExtStruct sig) :
    ∀ {n : ℕ} (φ : Lω1ωFormula sig n) (v : Fin n → M.Carrier),
      NHolds M (toNFormula φ) v ↔ ExtFormulaHolds M φ v
  | _, .top, _ => by simp [toNFormula, NHolds, ExtFormulaHolds]
  | _, .bot, _ => by simp [toNFormula, NHolds, ExtFormulaHolds]
  | _, .eq _ _, _ => Iff.rfl
  | _, .relR _ _, _ => Iff.rfl
  | _, .relX _, _ => Iff.rfl
  | _, .relY _, _ => Iff.rfl
  | _, .extra _ _, _ => Iff.rfl
  | _, .not φ, v => not_congr (nHolds_toNFormula M φ v)
  | _, .and φ ψ, v => by
    constructor
    · intro h
      exact ⟨(nHolds_toNFormula M φ v).mp (by simpa using h 0),
        (nHolds_toNFormula M ψ v).mp (by simpa using h 1)⟩
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = 0
      · subst hk; simpa using (nHolds_toNFormula M φ v).mpr h1
      · simp only [hk, ↓reduceIte]; exact (nHolds_toNFormula M ψ v).mpr h2
  | _, .or φ ψ, v => by
    dsimp only [toNFormula, NHolds, ExtFormulaHolds]
    push Not
    constructor
    · rintro ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl ((nHolds_toNFormula M φ v).mp (by simpa using hk))
      · simp only [hk0, ↓reduceIte] at hk
        exact Or.inr ((nHolds_toNFormula M ψ v).mp hk)
    · rintro (h1 | h2)
      · exact ⟨0, by simpa using (nHolds_toNFormula M φ v).mpr h1⟩
      · exact ⟨1, by simpa using (nHolds_toNFormula M ψ v).mpr h2⟩
  | _, .iInf φs, v => forall_congr' fun k => nHolds_toNFormula M (φs k) v
  | _, .iSup φs, v => by
    dsimp only [toNFormula, NHolds, ExtFormulaHolds]
    push Not
    exact exists_congr fun k => nHolds_toNFormula M (φs k) v
  | _, .ex φ, v => exists_congr fun x => nHolds_toNFormula M φ (Fin.snoc v x)
  | _, .all φ, v => by
    dsimp only [toNFormula, NHolds, ExtFormulaHolds]
    push Not
    exact forall_congr' fun x => nHolds_toNFormula M φ (Fin.snoc v x)

private inductive SubPath {sig : ExtRelSig} : {n : ℕ} → NFormula sig n → Type
  | here {n : ℕ} {φ : NFormula sig n} : SubPath φ
  | inNot {n : ℕ} {φ : NFormula sig n} : SubPath φ → SubPath (.not φ)
  | inInf {n : ℕ} {φs : ℕ → NFormula sig n} (k : ℕ) : SubPath (φs k) → SubPath (.iInf φs)
  | inEx {n : ℕ} {φ : NFormula sig (n + 1)} : SubPath φ → SubPath (.ex φ)

private def SubPath.arity {sig : ExtRelSig} :
    {n : ℕ} → {φ : NFormula sig n} → SubPath φ → ℕ
  | n, _, .here => n
  | _, _, .inNot p => p.arity
  | _, _, .inInf _ p => p.arity
  | _, _, .inEx p => p.arity

private def SubPath.form {sig : ExtRelSig} :
    {n : ℕ} → {φ : NFormula sig n} → (p : SubPath φ) → NFormula sig p.arity
  | _, φ, .here => φ
  | _, _, .inNot p => p.form
  | _, _, .inInf _ p => p.form
  | _, _, .inEx p => p.form

private lemma countable_subPath {sig : ExtRelSig} :
    ∀ {n : ℕ} (φ : NFormula sig n), Countable (SubPath φ)
  | _, .eq _ _ =>
    Function.Injective.countable (f := fun _ => ()) (fun a b _ => by cases a; cases b; rfl)
  | _, .relR _ _ =>
    Function.Injective.countable (f := fun _ => ()) (fun a b _ => by cases a; cases b; rfl)
  | _, .relX _ =>
    Function.Injective.countable (f := fun _ => ()) (fun a b _ => by cases a; cases b; rfl)
  | _, .relY _ =>
    Function.Injective.countable (f := fun _ => ()) (fun a b _ => by cases a; cases b; rfl)
  | _, .extra _ _ =>
    Function.Injective.countable (f := fun _ => ()) (fun a b _ => by cases a; cases b; rfl)
  | _, .not φ => by
    have := countable_subPath φ
    refine Function.Injective.countable
      (f := fun p : SubPath (.not φ) => match p with
        | .here => (none : Option (SubPath φ))
        | .inNot q => some q) ?_
    intro a b h; cases a <;> cases b <;> simp at h ⊢; exact h
  | _, .iInf φs => by
    have : ∀ k, Countable (SubPath (φs k)) := fun k => countable_subPath (φs k)
    refine Function.Injective.countable
      (f := fun p : SubPath (.iInf φs) => match p with
        | .here => (none : Option (Σ k : ℕ, SubPath (φs k)))
        | .inInf k q => some ⟨k, q⟩) ?_
    intro a b h; cases a <;> cases b <;> simp at h ⊢
    rcases h with ⟨rfl, hq⟩
    exact ⟨rfl, hq⟩
  | _, .ex φ => by
    have := countable_subPath φ
    refine Function.Injective.countable
      (f := fun p : SubPath (.ex φ) => match p with
        | .here => (none : Option (SubPath φ))
        | .inEx q => some q) ?_
    intro a b h; cases a <;> cases b <;> simp at h ⊢; exact h

private noncomputable def skWitness {sig : ExtRelSig} (M : ExtStruct sig) (dflt : M.Carrier)
    {n : ℕ} (ψ : NFormula sig (n + 1)) (v : Fin n → M.Carrier) : M.Carrier :=
  @dite _ (∃ x : M.Carrier, NHolds M ψ (Fin.snoc v x)) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => dflt)

private lemma skWitness_spec {sig : ExtRelSig} (M : ExtStruct sig) (dflt : M.Carrier)
    {n : ℕ} (ψ : NFormula sig (n + 1)) (v : Fin n → M.Carrier)
    (h : ∃ x : M.Carrier, NHolds M ψ (Fin.snoc v x)) :
    NHolds M ψ (Fin.snoc v (skWitness M dflt ψ v)) := by
  dsimp only [skWitness]
  rw [dif_pos h]
  exact Classical.choose_spec h

private noncomputable def skStepFn {sig : ExtRelSig} (M : ExtStruct sig) (dflt : M.Carrier)
    {n : ℕ} : (φ : NFormula sig n) → (Fin n → M.Carrier) → M.Carrier
  | .ex ψ, v => skWitness M dflt ψ v
  | .eq _ _, _ => dflt
  | .relR _ _, _ => dflt
  | .relX _, _ => dflt
  | .relY _, _ => dflt
  | .extra _ _, _ => dflt
  | .not _, _ => dflt
  | .iInf _, _ => dflt

private def restrictExt {sig : ExtRelSig} (M : ExtStruct sig) (U : Set M.Carrier)
    (hne : U.Nonempty) : ExtStruct sig where
  Carrier := U
  nonempty := hne.to_subtype
  relR a b := M.relR a.1 b.1
  relX a := M.relX a.1
  relY a := M.relY a.1
  extraRel i f := M.extraRel i (fun j => (f j).1)

private lemma countable_dls {sig : ExtRelSig} (M : ExtStruct sig) (φ : Lω1ωSentence sig)
    (W : Set M.Carrier) (hW : W.Countable) (a₀ : M.Carrier) (ha₀ : a₀ ∈ W)
    (hM : M.Models φ) :
    ∃ U : Set M.Carrier, W ⊆ U ∧ U.Countable ∧
      ∃ hne : U.Nonempty, (restrictExt M U hne).Models φ := by
  let φ₀ : NFormula sig 0 := toNFormula φ
  let step : Set M.Carrier → Set M.Carrier := fun S =>
    S ∪ ⋃ p : SubPath φ₀,
      Set.range (fun v : Fin p.arity → S => skStepFn M a₀ p.form (fun i => (v i).1))
  let chain : ℕ → Set M.Carrier := fun m => Nat.rec W (fun _ S => step S) m
  have hmono : Monotone chain := monotone_nat_of_le_succ fun m => Set.subset_union_left
  have hcnt : ∀ m : ℕ, (chain m).Countable := by
    intro m; induction m with
    | zero => exact hW
    | succ m ih =>
      have : Countable ↥(chain m) := ih.to_subtype
      have : Countable (SubPath φ₀) := countable_subPath φ₀
      exact ih.union (Set.countable_iUnion fun p => Set.countable_range _)
  let U : Set M.Carrier := ⋃ m : ℕ, chain m
  have hWU : W ⊆ U := fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
  have hUcnt : U.Countable := Set.countable_iUnion hcnt
  have hne : U.Nonempty := ⟨a₀, hWU ha₀⟩
  have hclosed : ∀ (p : SubPath φ₀) (v : Fin p.arity → U),
      skStepFn M a₀ p.form (fun i => (v i).1) ∈ U := by
    intro p v
    choose idx hidx using fun i => Set.mem_iUnion.mp (v i).2
    let M₀ : ℕ := Finset.univ.sup idx
    have hvM : ∀ i, (v i).1 ∈ chain M₀ := fun i =>
      hmono (Finset.le_sup (Finset.mem_univ i)) (hidx i)
    refine Set.mem_iUnion.mpr ⟨M₀ + 1, Or.inr (Set.mem_iUnion.mpr ⟨p, ?_⟩)⟩
    exact ⟨fun i => ⟨(v i).1, hvM i⟩, rfl⟩
  have htv : ∀ {n : ℕ} (ψ : NFormula sig n)
      (F : SubPath ψ → SubPath φ₀)
      (hF : ∀ q : SubPath ψ,
        (⟨(F q).arity, (F q).form⟩ : Σ r, NFormula sig r) = ⟨q.arity, q.form⟩)
      (v : Fin n → U),
      NHolds (restrictExt M U hne) ψ v ↔ NHolds M ψ (fun i => (v i).1) := by
    intro n ψ
    induction ψ with
    | eq _ _ => intro _ _ _; exact Subtype.ext_iff
    | relR _ _ => intro _ _ _; exact Iff.rfl
    | relX _ => intro _ _ _; exact Iff.rfl
    | relY _ => intro _ _ _; exact Iff.rfl
    | extra _ _ => intro _ _ _; exact Iff.rfl
    | not ψ ih =>
      intro F hF v
      exact not_congr (ih (fun q => F (.inNot q)) (fun q => hF (.inNot q)) v)
    | iInf ψs ih =>
      intro F hF v
      exact forall_congr' fun k => ih k (fun q => F (.inInf k q)) (fun q => hF (.inInf k q)) v
    | ex ψ ih =>
      intro F hF v
      have ih' : ∀ u : U,
          NHolds (restrictExt M U hne) ψ (Fin.snoc v u) ↔
            NHolds M ψ (Fin.snoc (fun i => (v i).1) u.1) := by
        intro u
        refine (ih (fun q => F (.inEx q)) (fun q => hF (.inEx q)) (Fin.snoc v u)).trans ?_
        have hsn : (fun i => (Fin.snoc (α := fun _ => ↥U) v u i).1) = Fin.snoc (fun i => (v i).1) u.1 := by
          ext i; cases i using Fin.lastCases <;> simp
        rw [hsn]
      constructor
      · rintro ⟨u, hu⟩; exact ⟨u.1, (ih' u).mp hu⟩
      · intro hex
        have hp := hF .here
        have hmem : skWitness M a₀ ψ (fun i => (v i).1) ∈ U := by
          let p := F .here
          have hcl : ∀ (r : ℕ) (χ : NFormula sig r),
              (⟨p.arity, p.form⟩ : Σ s, NFormula sig s) = ⟨r, χ⟩ →
              ∀ w : Fin r → U, skStepFn M a₀ χ (fun i => (w i).1) ∈ U := by
            rintro _ _ ⟨⟩ w; exact hclosed p w
          exact hcl _ (.ex ψ) hp v
        refine ⟨⟨skWitness M a₀ ψ (fun i => (v i).1), hmem⟩, ?_⟩
        exact (ih' _).mpr (skWitness_spec M a₀ ψ (fun i => (v i).1) hex)
  refine ⟨U, hWU, hUcnt, hne, ?_⟩
  have h0 := htv φ₀ id (fun _ => rfl) Fin.elim0
  have heq : (fun i : Fin 0 => ((Fin.elim0 : Fin 0 → U) i).1) = Fin.elim0 :=
    funext fun i => i.elim0
  rw [heq] at h0
  exact (nHolds_toNFormula (restrictExt M U hne) φ Fin.elim0).mp
    (h0.mpr ((nHolds_toNFormula M φ Fin.elim0).mpr hM))

private lemma isWellOrder_of_countable_sim {sig : ExtRelSig} {φ : Lω1ωSentence sig}
    (hsim : IsLω1ωSimilarityNotion φ) (N : ExtStruct sig) (hN : N.Models φ)
    (hXcnt : Countable { m : N.Carrier // N.relX m })
    (hXne : Nonempty { m : N.Carrier // N.relX m })
    (hXwo : IsWellOrder { m : N.Carrier // N.relX m } (fun a b => N.relR a.1 b.1))
    (hYne : Nonempty { m : N.Carrier // N.relY m }) :
    IsWellOrder { m : N.Carrier // N.relY m } (fun a b => N.relR a.1 b.1) := by
  let rX : { m : N.Carrier // N.relX m } → { m : N.Carrier // N.relX m } → Prop :=
    fun a b => N.relR a.1 b.1
  let α : Ordinal.{0} := @Ordinal.type _ rX hXwo
  have hαpos : 0 < α := by
    rw [pos_iff_ne_zero]
    intro h0
    have he := (@Ordinal.type_eq_zero_iff_isEmpty _ rX hXwo).mp h0
    exact he.false hXne.some
  have hαlt : α < omega1Ord := by
    rw [omega1Ord, Cardinal.lt_ord]
    have hc : α.card ≤ ℵ₀ := by
      rw [Ordinal.card_type]; exact Cardinal.mk_le_aleph0_iff.mpr hXcnt
    exact hc.trans_lt aleph0_lt_aleph1
  have htype : @Ordinal.type _ rX hXwo = Ordinal.type (α := α.ToType) (· < ·) := by
    rw [Ordinal.type_toType]
  obtain ⟨eX⟩ := Ordinal.type_eq.mp htype
  let BY : SigmaStruct :=
    { Carrier := { m : N.Carrier // N.relY m }
      nonempty := hYne
      rel := fun a b => N.relR a.1 b.1 }
  have hsr : SimRel φ (ordStruct α hαpos) BY :=
    ⟨N, hN, ⟨eX⟩, ⟨RelIso.refl _⟩⟩
  have heqv : Lω1ωEquiv (ordStruct α hαpos) BY := hsim _ _ hsr
  have hBY : BY.Models (scottSent α hαpos hαlt) :=
    (heqv (scottSent α hαpos hαlt)).mp (ordStruct_models_scottSent α hαpos hαlt)
  exact isWellOrder_of_models_scottSent hαpos hαlt hBY

private lemma isWellOrder_of_relIso {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) (hs : IsWellOrder β s) : IsWellOrder α r where
  wf := ⟨fun a => by
    have hacc : ∀ b : β, Acc s b → ∀ a : α, e a = b → Acc r a := by
      intro b hb
      induction hb with
      | intro b _ ih =>
        intro a hab
        exact Acc.intro a fun a' ha' => ih (e a') (hab ▸ e.map_rel_iff.mpr ha') a' rfl
    exact hacc (e a) (hs.wf.apply (e a)) a rfl⟩
  trichotomous a b hab hba := e.injective (hs.trichotomous (e a) (e b)
    (fun h => hab (e.map_rel_iff.mp h)) (fun h => hba (e.map_rel_iff.mp h)))

private lemma isWellOrder_restrict {α : Type} {r : α → α → Prop} (hr : IsWellOrder α r)
    {β : Type} (f : β → α) (hf : Function.Injective f) :
    IsWellOrder β (fun x y => r (f x) (f y)) where
  wf := InvImage.wf f hr.wf
  trichotomous a b hab hba := hf (hr.trichotomous (f a) (f b) hab hba)

private lemma exists_descending_of_not_wf {α : Type} {r : α → α → Prop}
    (h : ¬ WellFounded r) : ∃ d : ℕ → α, ∀ m : ℕ, r (d (m + 1)) (d m) := by
  have hex0 : ∃ x : α, ¬ Acc r x := by
    by_contra hall; push Not at hall; exact h ⟨hall⟩
  have hstep : ∀ x : { a : α // ¬ Acc r a }, ∃ y : { a : α // ¬ Acc r a }, r y.1 x.1 := by
    intro ⟨x, hx⟩
    by_contra hall
    push Not at hall
    exact hx (Acc.intro x fun y hy => by_contra fun hny => hall ⟨y, hny⟩ hy)
  let x₀ : { a : α // ¬ Acc r a } := ⟨Classical.choose hex0, Classical.choose_spec hex0⟩
  let seq : ℕ → { a : α // ¬ Acc r a } :=
    fun m => Nat.rec x₀ (fun _ z => Classical.choose (hstep z)) m
  exact ⟨fun m => (seq m).1, fun m => Classical.choose_spec (hstep (seq m))⟩

private lemma isWellOrder_of_simRel {sig : ExtRelSig} {φ : Lω1ωSentence sig}
    (hsim : IsLω1ωSimilarityNotion φ) {D E : SigmaStruct}
    (hD : IsWellOrder D.Carrier D.rel) (hsr : SimRel φ D E) :
    IsWellOrder E.Carrier E.rel := by
  rcases hsr with ⟨M, hM, ⟨eX⟩, ⟨eY⟩⟩
  have hXM : IsWellOrder { m : M.Carrier // M.relX m } (fun a b => M.relR a.1 b.1) :=
    isWellOrder_of_relIso eX hD
  let a₀ : { m : M.Carrier // M.relX m } := eX.symm D.nonempty.some
  have runDls : ∀ (W₀ : Set M.Carrier), W₀.Countable → (∃ y ∈ W₀, M.relY y) →
      ∃ U : Set M.Carrier, W₀ ⊆ U ∧
        IsWellOrder { u : U // M.relY u.1 } (fun a b => M.relR a.1.1 b.1.1) := by
    intro W₀ hW₀ ⟨y₀, hy₀W, hy₀Y⟩
    obtain ⟨U, hWU, hUcnt, hUne, hUM⟩ :=
      countable_dls M φ (insert a₀.1 W₀) (hW₀.insert a₀.1) a₀.1 (Set.mem_insert _ _) hM
    have haU : a₀.1 ∈ U := hWU (Set.mem_insert _ _)
    have hW₀U : W₀ ⊆ U := (Set.subset_insert _ _).trans hWU
    have _ : Countable ↥U := hUcnt.to_subtype
    have hXsub : Countable { u : ↥U // M.relX u.1 } := Subtype.val_injective.countable
    have hXwo : IsWellOrder { u : U // M.relX u.1 } (fun a b => M.relR a.1.1 b.1.1) :=
      isWellOrder_restrict hXM (fun u : { u : U // M.relX u.1 } => ⟨u.1.1, u.2⟩)
        (fun _ _ h => Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : { m // M.relX m } → M.Carrier) h)))
    refine ⟨U, hW₀U, isWellOrder_of_countable_sim hsim
      (restrictExt M U hUne) hUM hXsub
      ⟨⟨⟨a₀.1, haU⟩, a₀.2⟩⟩ hXwo ⟨⟨⟨y₀, hW₀U hy₀W⟩, hy₀Y⟩⟩⟩
  suffices hYM : IsWellOrder { m : M.Carrier // M.relY m } (fun a b => M.relR a.1 b.1) from
    isWellOrder_of_relIso eY.symm hYM
  refine
    { wf := ?_
      trichotomous := ?_ }
  · by_contra hnwf
    obtain ⟨d, hd⟩ := exists_descending_of_not_wf hnwf
    obtain ⟨U, hWU, hwo⟩ := runDls (Set.range fun m => (d m).1) (Set.countable_range _)
      ⟨(d 0).1, ⟨0, rfl⟩, (d 0).2⟩
    let d' : ℕ → { u : U // M.relY u.1 } := fun m => ⟨⟨(d m).1, hWU ⟨m, rfl⟩⟩, (d m).2⟩
    have hacc : ∀ z : { u : U // M.relY u.1 }, Acc (fun a b => M.relR a.1.1 b.1.1) z →
        ∀ m : ℕ, z = d' m → False := by
      intro z hz
      induction hz with
      | intro z _ ih =>
        intro m hzm
        exact ih (d' (m + 1)) (hzm ▸ hd m) (m + 1) rfl
    exact hacc (d' 0) (hwo.wf.apply (d' 0)) 0 rfl
  · intro x y
    obtain ⟨U, hWU, hwo⟩ := runDls {x.1, y.1}
      ((Set.countable_singleton y.1).insert x.1)
      ⟨x.1, by simp, x.2⟩
    let ux : { u : U // M.relY u.1 } := ⟨⟨x.1, hWU (by simp)⟩, x.2⟩
    let uy : { u : U // M.relY u.1 } := ⟨⟨y.1, hWU (by simp)⟩, y.2⟩
    intro hxy hyx
    exact Subtype.ext (congrArg (fun z => z.1.1) (hwo.trichotomous ux uy hxy hyx))

/-! ### Section 5: Ehrenfeucht–Mostowski term model and cardinal bound -/

private inductive SkTerm {sig : ExtRelSig} (φ₀ : NFormula sig 0) (k : ℕ) : Type
  | var : Fin k → SkTerm φ₀ k
  | constX : SkTerm φ₀ k
  | app (p : SubPath φ₀) : (Fin p.arity → SkTerm φ₀ k) → SkTerm φ₀ k

private def SkTerm.depth {sig : ExtRelSig} {φ₀ : NFormula sig 0} {k : ℕ} :
    SkTerm φ₀ k → ℕ
  | .var _ => 0
  | .constX => 0
  | .app _ ts => (Finset.univ.sup fun i => (ts i).depth) + 1

private lemma countable_skTerm {sig : ExtRelSig} (φ₀ : NFormula sig 0) (k : ℕ) :
    Countable (SkTerm φ₀ k) := by
  have : Countable (SubPath φ₀) := countable_subPath φ₀
  have hbd : ∀ d : ℕ, Countable { t : SkTerm φ₀ k // t.depth ≤ d } := by
    intro d; induction d with
    | zero =>
      refine Function.Injective.countable
        (f := fun z : { t : SkTerm φ₀ k // t.depth ≤ 0 } => match z.1 with
          | .var i => (some i : Option (Fin k))
          | .constX => none
          | .app _ _ => none) ?_
      intro ⟨a, ha⟩ ⟨b, hb⟩ h
      cases a <;> cases b <;> simp [SkTerm.depth] at ha hb h ⊢
      exact h
    | succ d ih =>
      refine Function.Injective.countable
        (f := fun z : { t : SkTerm φ₀ k // t.depth ≤ d + 1 } =>
          match ht : z.1 with
          | .var i => Sum.inl (some i : Option (Fin k))
          | .constX => Sum.inl none
          | .app p ts =>
            Sum.inr (⟨p, fun i => ⟨ts i, by
              have hle : (Finset.univ.sup fun j => (ts j).depth) + 1 ≤ d + 1 := by
                simpa [SkTerm.depth, ht] using z.2
              exact Finset.le_sup (f := fun j => (ts j).depth) (Finset.mem_univ i) |>.trans
                (Nat.le_of_succ_le_succ hle)⟩⟩ :
              Σ p : SubPath φ₀, Fin p.arity → { t : SkTerm φ₀ k // t.depth ≤ d })) ?_
      intro ⟨a, ha⟩ ⟨b, hb⟩ h
      cases a <;> cases b <;> simp at h
      · exact Subtype.ext (congrArg SkTerm.var h)
      · rfl
      · rename_i p₁ ts₁ p₂ ts₂
        rcases h with ⟨hp, hts⟩
        cases hp
        have hts' := eq_of_heq hts
        exact Subtype.ext (congrArg (SkTerm.app p₁) (funext fun i =>
          congrArg Subtype.val (congrFun hts' i)))
  have huniv : (Set.univ : Set (SkTerm φ₀ k)) = ⋃ d : ℕ, { t | t.depth ≤ d } := by
    ext t; exact ⟨fun _ => Set.mem_iUnion.mpr ⟨t.depth, (le_rfl : t.depth ≤ t.depth)⟩, fun _ => Set.mem_univ t⟩
  exact Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion fun d =>
    Set.countable_coe_iff.mp (hbd d))

private def SkTerm.map {sig : ExtRelSig} {φ₀ : NFormula sig 0} {k m : ℕ}
    (ι : Fin k → Fin m) : SkTerm φ₀ k → SkTerm φ₀ m
  | .var i => .var (ι i)
  | .constX => .constX
  | .app p ts => .app p (fun j => (ts j).map ι)

private lemma SkTerm.map_map {sig : ExtRelSig} {φ₀ : NFormula sig 0} {k m r : ℕ}
    (ι₁ : Fin k → Fin m) (ι₂ : Fin m → Fin r) (t : SkTerm φ₀ k) :
    (t.map ι₁).map ι₂ = t.map (ι₂ ∘ ι₁) := by
  induction t with
  | var _ => rfl
  | constX => rfl
  | app p _ ih => exact congrArg (SkTerm.app p) (funext ih)

private noncomputable def SkTerm.eval {sig : ExtRelSig} {φ₀ : NFormula sig 0}
    (M : ExtStruct sig) (a₀ : M.Carrier) {k : ℕ} :
    SkTerm φ₀ k → (Fin k → M.Carrier) → M.Carrier
  | .var i, y => y i
  | .constX, _ => a₀
  | .app p ts, y => skStepFn M a₀ p.form (fun j => SkTerm.eval M a₀ (ts j) y)

private lemma SkTerm.eval_map {sig : ExtRelSig} {φ₀ : NFormula sig 0}
    (M : ExtStruct sig) (a₀ : M.Carrier) {k m : ℕ} (ι : Fin k → Fin m)
    (y : Fin m → M.Carrier) (t : SkTerm φ₀ k) :
    (t.map ι).eval M a₀ y = t.eval M a₀ (y ∘ ι) := by
  induction t with
  | var _ => rfl
  | constX => rfl
  | app p _ ih => exact congrArg (skStepFn M a₀ p.form) (funext ih)

private structure Profile {sig : ExtRelSig} (φ₀ : NFormula sig 0) (XDom : Type) (k : ℕ) where
  eqP : SkTerm φ₀ k → SkTerm φ₀ k → Prop
  rP : SkTerm φ₀ k → SkTerm φ₀ k → Prop
  xP : SkTerm φ₀ k → Prop
  yP : SkTerm φ₀ k → Prop
  extP : (i : Fin sig.extraCount) → (Fin (sig.extraArity i) → SkTerm φ₀ k) → Prop
  subP : (p : SubPath φ₀) → (Fin p.arity → SkTerm φ₀ k) → Prop
  xVal : SkTerm φ₀ k → Option XDom

private lemma profile_ext {sig : ExtRelSig} {φ₀ : NFormula sig 0} {XDom : Type} {k : ℕ}
    {a b : Profile φ₀ XDom k}
    (h1 : a.eqP = b.eqP) (h2 : a.rP = b.rP) (h3 : a.xP = b.xP) (h4 : a.yP = b.yP)
    (h5 : a.extP = b.extP) (h6 : a.subP = b.subP) (h7 : a.xVal = b.xVal) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; rfl

private noncomputable def mkProfile {sig : ExtRelSig} (φ₀ : NFormula sig 0)
    (M : ExtStruct sig) (a₀ : M.Carrier) {k : ℕ}
    (y : Fin k → { m : M.Carrier // M.relY m }) :
    Profile φ₀ { m : M.Carrier // M.relX m } k where
  eqP t₁ t₂ := t₁.eval M a₀ (fun i => (y i).1) = t₂.eval M a₀ (fun i => (y i).1)
  rP t₁ t₂ := M.relR (t₁.eval M a₀ (fun i => (y i).1)) (t₂.eval M a₀ (fun i => (y i).1))
  xP t := M.relX (t.eval M a₀ (fun i => (y i).1))
  yP t := M.relY (t.eval M a₀ (fun i => (y i).1))
  extP i ts := M.extraRel i (fun j => (ts j).eval M a₀ (fun l => (y l).1))
  subP p ts := NHolds M p.form (fun j => (ts j).eval M a₀ (fun l => (y l).1))
  xVal t :=
    @dite _ (M.relX (t.eval M a₀ (fun i => (y i).1))) (Classical.propDecidable _)
      (fun h => some ⟨t.eval M a₀ (fun i => (y i).1), h⟩)
      (fun _ => none)

private lemma fun_card_le_two_pow {α β : Type} {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    [Countable α] (hβ : #β ≤ (2 : Cardinal.{0}) ^ κ) :
    #(α → β) ≤ (2 : Cardinal.{0}) ^ κ := by
  simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id]
  have hα : #α ≤ ℵ₀ := Cardinal.mk_le_aleph0
  calc #β ^ #α
      ≤ ((2 : Cardinal.{0}) ^ κ) ^ #α := Cardinal.power_le_power_right hβ
    _ ≤ ((2 : Cardinal.{0}) ^ κ) ^ (ℵ₀ : Cardinal.{0}) :=
        Cardinal.power_le_power_left (fun h => (Cardinal.cantor _).not_ge (h ▸ zero_le)) hα
    _ = (2 : Cardinal.{0}) ^ (κ * ℵ₀) := (by rw [← Cardinal.power_mul])
    _ = (2 : Cardinal.{0}) ^ κ := by
        have hmul : κ * ℵ₀ = κ := le_antisymm
          ((mul_le_mul_right hκ κ).trans_eq (Cardinal.mul_eq_self hκ))
          (le_mul_of_one_le_right (zero_le) (one_le_aleph0))
        rw [hmul]

private lemma card_profile_le {sig : ExtRelSig} (φ₀ : NFormula sig 0) {XDom : Type}
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hX : #XDom ≤ κ) (k : ℕ) :
    #(Profile φ₀ XDom k) ≤ (2 : Cardinal.{0}) ^ κ := by
  set lam : Cardinal.{0} := (2 : Cardinal.{0}) ^ κ
  have hlam : ℵ₀ ≤ lam := hκ.trans (Cardinal.cantor κ).le
  have : Countable (SkTerm φ₀ k) := countable_skTerm φ₀ k
  have : Countable (SubPath φ₀) := countable_subPath φ₀
  have hProp : #Prop ≤ lam := by
    have hp2 : (#Prop : Cardinal.{0}) = 2 := by simp
    rw [hp2]
    exact (Cardinal.natCast_le_aleph0 (n := 2)).trans hlam
  have hOpt : #(Option XDom) ≤ lam := by
    rw [Cardinal.mk_option]
    exact (Cardinal.add_le_of_le hκ hX (Cardinal.natCast_le_aleph0.trans hκ)).trans
      (Cardinal.cantor κ).le
  let T1 := (SkTerm φ₀ k × SkTerm φ₀ k) → Prop
  let T2 := SkTerm φ₀ k → Prop
  let T3 := (Σ i : Fin sig.extraCount, Fin (sig.extraArity i) → SkTerm φ₀ k) → Prop
  let T4 := (Σ p : SubPath φ₀, Fin p.arity → SkTerm φ₀ k) → Prop
  let T5 := SkTerm φ₀ k → Option XDom
  let f : Profile φ₀ XDom k → T1 × T1 × T2 × T2 × T3 × T4 × T5 := fun a =>
    (fun z => a.eqP z.1 z.2,
     fun z => a.rP z.1 z.2,
     a.xP, a.yP,
     fun z => a.extP z.1 z.2,
     fun z => a.subP z.1 z.2,
     a.xVal)
  have hfinj : Function.Injective f := by
    intro a b h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact profile_ext
      (funext fun x => funext fun y => congrFun h1 (x, y))
      (funext fun x => funext fun y => congrFun h2 (x, y))
      h3 h4
      (funext fun i => funext fun ts => congrFun h5 ⟨i, ts⟩)
      (funext fun p => funext fun ts => congrFun h6 ⟨p, ts⟩)
      h7
  have h1 : #T1 ≤ lam := fun_card_le_two_pow hκ hProp
  have h2 : #T2 ≤ lam := fun_card_le_two_pow hκ hProp
  have h3 : #T3 ≤ lam := fun_card_le_two_pow hκ hProp
  have h4 : #T4 ≤ lam := fun_card_le_two_pow hκ hProp
  have h5 : #T5 ≤ lam := fun_card_le_two_pow hκ hOpt
  have hmul : ∀ {u v : Cardinal.{0}}, u ≤ lam → v ≤ lam → u * v ≤ lam := fun hu hv =>
    (mul_le_mul' hu hv).trans_eq (Cardinal.mul_eq_self hlam)
  refine (Cardinal.mk_le_of_injective hfinj).trans ?_
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  exact hmul h1 (hmul h1 (hmul h2 (hmul h2 (hmul h3 (hmul h4 h5)))))

private lemma exists_cofinal_color {lam : Cardinal.{0}} (hlam : ℵ₀ ≤ lam)
    {C : Type} (hC : #C ≤ lam)
    (d : (Order.succ lam).ord.ToType → C) :
    ∃ c : C, ∀ b : Ordinal.{0}, b < (Order.succ lam).ord →
      ∃ a : (Order.succ lam).ord.ToType,
        b ≤ (Ordinal.ToType.mk.symm a).1 ∧ d a = c := by
  obtain ⟨c, hc⟩ := card_pigeonhole hlam
    (by rw [Cardinal.mk_toType, Cardinal.card_ord] :
      Order.succ lam ≤ #((Order.succ lam).ord.ToType)) hC d
  refine ⟨c, fun b hb => ?_⟩
  by_contra hall
  have hlt_b : ∀ a : (Order.succ lam).ord.ToType, d a = c →
      (Ordinal.ToType.mk.symm a).1 < b := fun a hda =>
    lt_of_not_ge fun hba => hall ⟨a, hba, hda⟩
  let g : { a : (Order.succ lam).ord.ToType // d a = c } → b.ToType :=
    fun z => Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm z.1).1, hlt_b z.1 z.2⟩
  have hginj : Function.Injective g := fun z₁ z₂ h => by
    have h1 : (⟨(Ordinal.ToType.mk.symm z₁.1).1, hlt_b z₁.1 z₁.2⟩ : Set.Iio b) =
        ⟨(Ordinal.ToType.mk.symm z₂.1).1, hlt_b z₂.1 z₂.2⟩ := Ordinal.ToType.mk.injective h
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective
      (Subtype.ext (congrArg (Subtype.val : Set.Iio b → Ordinal.{0}) h1)))
  have hle : #{ a : (Order.succ lam).ord.ToType // d a = c } ≤ b.card := by
    have hm := Cardinal.mk_le_of_injective hginj
    rwa [Cardinal.mk_toType] at hm
  have hlt : b.card < Order.succ lam := Cardinal.lt_ord.mp hb
  exact (not_lt_of_ge (hc.trans hle)) hlt

private lemma exists_strictMono_in_infinite {Y : Type} [LinearOrder Y]
    {H : Set Y} (hH : H.Infinite) (m : ℕ) :
    ∃ f : Fin m → Y, StrictMono f ∧ ∀ i, f i ∈ H := by
  have hex : ∃ S : Finset Y, S.card = m ∧ (S : Set Y) ⊆ H := by
    induction m with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ m ih =>
      obtain ⟨S, hSc, hSH⟩ := ih
      obtain ⟨y, hyH, hyS⟩ := hH.exists_notMem_finset S
      refine ⟨insert y S, by rw [Finset.card_insert_of_notMem hyS, hSc], ?_⟩
      rw [Finset.coe_insert]; exact Set.insert_subset hyH hSH
  obtain ⟨S, hSc, hSH⟩ := hex
  let e := S.orderEmbOfFin hSc
  exact ⟨fun i => e i, e.strictMono, fun i => hSH (S.orderEmbOfFin_mem hSc i)⟩

private lemma exists_coherent_profiles {sig : ExtRelSig} (φ₀ : NFormula sig 0)
    (M : ExtStruct sig) (a₀ : M.Carrier) {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (hX : #{ m : M.Carrier // M.relX m } ≤ κ)
    (hYwo : IsWellOrder { m : M.Carrier // M.relY m } (fun a b => M.relR a.1 b.1))
    (hY : stepCard κ ≤ #{ m : M.Carrier // M.relY m }) :
    ∃ cs : (k : ℕ) → Profile φ₀ { m : M.Carrier // M.relX m } (k + 1),
      ∀ m : ℕ, ∃ H : Set { x : M.Carrier // M.relY x }, H.Infinite ∧
        ∀ (j : ℕ) (_hj : j < m) (f : Fin (j + 1) → { x : M.Carrier // M.relY x }),
          (∀ u v : Fin (j + 1), u < v → M.relR (f u).1 (f v).1) →
          (∀ u, f u ∈ H) → mkProfile φ₀ M a₀ f = cs j := by
  let YDom := { x : M.Carrier // M.relY x }
  let XDom := { x : M.Carrier // M.relX x }
  let linY : LinearOrder YDom := (have _ : IsWellOrder YDom (fun a b : YDom => M.relR a.1 b.1) := hYwo
      @linearOrderOfSTO YDom (fun a b : YDom => M.relR a.1 b.1)
        inferInstance (Classical.decRel _))
  have woY : @IsWellOrder YDom linY.lt := hYwo
  set lam : Cardinal.{0} := (2 : Cardinal.{0}) ^ κ
  have hlam : ℵ₀ ≤ lam := hκ.trans (Cardinal.cantor κ).le
  set reg : Cardinal.{0} := Order.succ lam
  have hreg_inf : ℵ₀ ≤ reg := hlam.trans (Order.lt_succ lam).le
  have hreg_lim : Order.IsSuccLimit reg.ord := isSuccLimit_ord hreg_inf
  let Large : (m : ℕ) → ((j : Fin m) → Profile φ₀ XDom (j.1 + 1)) → Prop := fun m ps =>
    ∀ a : Ordinal.{0}, a < reg.ord →
      ∃ H : Set YDom, iterExp lam a ≤ #H ∧
        ∀ (j : Fin m) (f : Fin (j.1 + 1) → YDom),
          @StrictMono _ YDom _ linY.toPreorder f → (∀ u, f u ∈ H) → mkProfile φ₀ M a₀ f = ps j
  have hbase : Large 0 (fun j => j.elim0) := by
    intro a ha
    refine ⟨Set.univ, ?_, fun j => j.elim0⟩
    rw [Cardinal.mk_univ]
    exact (iterExp_le_stepCard κ ha).trans hY
  have hstep : ∀ (m : ℕ) (ps : (j : Fin m) → Profile φ₀ XDom (j.1 + 1)),
      Large m ps → ∃ p : Profile φ₀ XDom (m + 1), Large (m + 1) (Fin.snoc ps p) := by
    intro m ps hps
    have hadd_lt : ∀ a : Ordinal.{0}, a < reg.ord →
        ∀ r : ℕ, a + (r : Ordinal.{0}) < reg.ord := by
      intro a ha r; induction r with
      | zero => simpa using ha
      | succ r ih =>
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact hreg_lim.succ_lt ih
    have hfor_a : ∀ a : reg.ord.ToType,
        ∃ (p : Profile φ₀ XDom (m + 1)) (H' : Set YDom),
          iterExp lam (Ordinal.ToType.mk.symm a).1 ≤ #H' ∧
          (∀ (j : Fin m) (f : Fin (j.1 + 1) → YDom),
            @StrictMono _ YDom _ linY.toPreorder f → (∀ u, f u ∈ H') → mkProfile φ₀ M a₀ f = ps j) ∧
          (∀ f : Fin (m + 1) → YDom,
            @StrictMono _ YDom _ linY.toPreorder f → (∀ u, f u ∈ H') → mkProfile φ₀ M a₀ f = p) := by
      intro a
      set oa := (Ordinal.ToType.mk.symm a).1
      have hoa : oa < reg.ord := (Ordinal.ToType.mk.symm a).2
      obtain ⟨H, hHcard, hHmono⟩ := hps (oa + ((m + 1 : ℕ) : Ordinal.{0})) (hadd_lt oa hoa (m + 1))
      set ν := iterExp lam oa
      have hlam_ν : lam ≤ ν := self_le_iterExp lam oa
      have hν : ℵ₀ ≤ ν := hlam.trans hlam_ν
      have hHsize :
          Order.succ (((fun x : Cardinal.{0} => (2 : Cardinal.{0}) ^ x)^[m]) ν) ≤ #H := by
        have heq : iterExp lam (oa + ((m + 1 : ℕ) : Ordinal.{0})) =
            (2 : Cardinal.{0}) ^ (((fun x : Cardinal.{0} => (2 : Cardinal.{0}) ^ x)^[m]) ν) := by
          rw [iterExp_add_nat, Function.iterate_succ_apply']
        rw [heq] at hHcard
        exact (Order.succ_le_of_lt (Cardinal.cantor _)).trans hHcard
      have hC : #(Profile φ₀ XDom (m + 1)) ≤ ν :=
        (card_profile_le φ₀ hκ hX (m + 1)).trans hlam_ν
      have hwoH : @IsWellOrder H (@Subtype.instLinearOrder YDom linY _).lt :=
        isWellOrder_restrict woY Subtype.val Subtype.val_injective
      obtain ⟨H₀, p, hH₀, hH₀mono⟩ :=
        @erdos_rado m ν hν H (@Subtype.instLinearOrder YDom linY _) hwoH hHsize _ hC
          (fun f => mkProfile φ₀ M a₀ (fun i => (f i).1))
      refine ⟨p, Subtype.val '' H₀, ?_, ?_, ?_⟩
      · rw [Cardinal.mk_image_eq Subtype.val_injective]
        exact (Order.lt_succ ν).le.trans hH₀
      · intro j f hf hfmem
        exact hHmono j f hf fun u => by
          obtain ⟨z, _, hz⟩ := hfmem u; exact hz ▸ z.2
      · intro f hf hfmem
        have hfH : ∀ u, f u ∈ H := fun u => by
          obtain ⟨z, _, hz⟩ := hfmem u; exact hz ▸ z.2
        let f' : Fin (m + 1) → H := fun u => ⟨f u, hfH u⟩
        have hf'H₀ : ∀ u, f' u ∈ H₀ := fun u => by
          obtain ⟨z, hz, hzv⟩ := hfmem u
          have : z = f' u := Subtype.ext hzv
          exact this ▸ hz
        exact hH₀mono f' hf hf'H₀
    choose d Hd hHd_card hHd_old hHd_new using hfor_a
    obtain ⟨p, hp⟩ := exists_cofinal_color hlam (card_profile_le φ₀ hκ hX (m + 1)) d
    refine ⟨p, fun b hb => ?_⟩
    obtain ⟨a, hba, hda⟩ := hp b hb
    refine ⟨Hd a, (iterExp_mono lam hba).trans (hHd_card a), ?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · intro f hf hfmem
      simpa [hda] using hHd_new a f hf hfmem
    · intro f hf hfmem
      simpa using hHd_old a i f hf hfmem
  let seq : (m : ℕ) → { ps : (j : Fin m) → Profile φ₀ XDom (j.1 + 1) // Large m ps } :=
    fun m => Nat.rec ⟨fun j => j.elim0, hbase⟩
      (fun m prev =>
        ⟨Fin.snoc prev.1 (Classical.choose (hstep m prev.1 prev.2)),
         Classical.choose_spec (hstep m prev.1 prev.2)⟩) m
  have hprefix : ∀ (j m : ℕ) (hjm : j < m),
      (seq m).1 ⟨j, hjm⟩ = (seq (j + 1)).1 (Fin.last j) := by
    intro j m hjm
    induction m with
    | zero => exact (Nat.not_lt_zero j hjm).elim
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjm) with hlt | rfl
      · have hsn : (seq (m + 1)).1 ⟨j, hjm⟩ = (seq m).1 ⟨j, hlt⟩ := by
          exact Fin.snoc_castSucc (α := fun l : Fin (m + 1) => Profile φ₀ XDom (l.1 + 1))
            (Classical.choose (hstep m (seq m).1 (seq m).2)) (seq m).1 ⟨j, hlt⟩
        exact hsn.trans (ih hlt)
      · rfl
  refine ⟨fun k => (seq (k + 1)).1 (Fin.last k), fun m => ?_⟩
  have h0 : (0 : Ordinal.{0}) < reg.ord := by
    rw [Cardinal.lt_ord, card_zero]; exact aleph0_pos.trans_le hreg_inf
  obtain ⟨H, hHcard, hHmono⟩ := (seq m).2 0 h0
  have hHinf : H.Infinite := by
    rw [← Set.infinite_coe_iff, Cardinal.infinite_iff]
    exact hlam.trans (by simpa [iterExp_zero] using hHcard)
  refine ⟨H, hHinf, fun j hj f hf hfmem => ?_⟩
  exact (hHmono ⟨j, hj⟩ f hf hfmem).trans (hprefix j m hj)

private structure RawTerm {sig : ExtRelSig} (φ₀ : NFormula sig 0) where
  supp : Finset ℤ
  nonempty : supp.Nonempty
  term : SkTerm φ₀ supp.card

private lemma countable_rawTerm {sig : ExtRelSig} (φ₀ : NFormula sig 0) :
    Countable (RawTerm φ₀) := by
  have : ∀ k : ℕ, Countable (SkTerm φ₀ k) := fun k => countable_skTerm φ₀ k
  refine Function.Injective.countable
    (f := fun r : RawTerm φ₀ => (⟨r.supp, r.term⟩ : Σ S : Finset ℤ, SkTerm φ₀ S.card)) ?_
  intro ⟨s₁, _, t₁⟩ ⟨s₂, _, t₂⟩ h
  simp only [Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, ht⟩
  cases eq_of_heq ht; rfl

private def finsetEmb {S T : Finset ℤ} (h : S ⊆ T) (i : Fin S.card) : Fin T.card :=
  (T.orderIsoOfFin rfl).symm ⟨(S.orderEmbOfFin rfl i), h (S.orderEmbOfFin_mem rfl i)⟩

private lemma finsetEmb_val {S T : Finset ℤ} (h : S ⊆ T) (i : Fin S.card) :
    T.orderEmbOfFin rfl (finsetEmb h i) = S.orderEmbOfFin rfl i := by
  change ((T.orderIsoOfFin rfl) (finsetEmb h i)).1 = S.orderEmbOfFin rfl i
  simp [finsetEmb]

private lemma finsetEmb_strictMono {S T : Finset ℤ} (h : S ⊆ T) :
    StrictMono (finsetEmb h) := by
  intro i j hij
  rw [← (T.orderEmbOfFin rfl).lt_iff_lt, finsetEmb_val, finsetEmb_val]
  exact (S.orderEmbOfFin rfl).strictMono hij

private lemma finsetEmb_comp {S T U : Finset ℤ} (hST : S ⊆ T) (hTU : T ⊆ U) :
    finsetEmb hTU ∘ finsetEmb hST = finsetEmb (hST.trans hTU) := by
  funext i
  apply (U.orderEmbOfFin rfl).injective
  change U.orderEmbOfFin rfl (finsetEmb hTU (finsetEmb hST i)) =
    U.orderEmbOfFin rfl (finsetEmb (hST.trans hTU) i)
  rw [finsetEmb_val, finsetEmb_val, finsetEmb_val]

private def RawTerm.lift {sig : ExtRelSig} {φ₀ : NFormula sig 0}
    (r : RawTerm φ₀) {T : Finset ℤ} (h : r.supp ⊆ T) : SkTerm φ₀ T.card :=
  r.term.map (finsetEmb h)

private lemma RawTerm.lift_map {sig : ExtRelSig} {φ₀ : NFormula sig 0}
    (r : RawTerm φ₀) {T U : Finset ℤ} (hT : r.supp ⊆ T) (hTU : T ⊆ U) :
    (r.lift hT).map (finsetEmb hTU) = r.lift (hT.trans hTU) := by
  dsimp [RawTerm.lift]
  rw [SkTerm.map_map, finsetEmb_comp]

private lemma posCast {T : Finset ℤ} (hT : T.Nonempty) : T.card = T.card - 1 + 1 :=
  (Nat.sub_add_cancel (Finset.card_pos.mpr hT)).symm

private def castTerm {sig : ExtRelSig} {φ₀ : NFormula sig 0} {k m : ℕ} (h : k = m) :
    SkTerm φ₀ k → SkTerm φ₀ m :=
  SkTerm.map (Fin.cast h)

private def RawTerm.liftC {sig : ExtRelSig} {φ₀ : NFormula sig 0}
    (r : RawTerm φ₀) {T : Finset ℤ} (hT : T.Nonempty) (h : r.supp ⊆ T) :
    SkTerm φ₀ (T.card - 1 + 1) :=
  castTerm (posCast hT) (r.lift h)

private lemma RawTerm.eval_liftC {sig : ExtRelSig} {φ₀ : NFormula sig 0}
    (M : ExtStruct sig) (a₀ : M.Carrier) (r : RawTerm φ₀)
    {T : Finset ℤ} (hT : T.Nonempty) (h : r.supp ⊆ T)
    (y : Fin (T.card - 1 + 1) → { m : M.Carrier // M.relY m }) :
    (r.liftC hT h).eval M a₀ (fun i => (y i).1) =
      r.term.eval M a₀ (fun i => (y (Fin.cast (posCast hT) (finsetEmb h i))).1) := by
  dsimp [RawTerm.liftC, castTerm, RawTerm.lift]
  rw [SkTerm.eval_map, SkTerm.eval_map]
  rfl

private lemma card_bound_of_simRel {sig : ExtRelSig} {φ : Lω1ωSentence sig}
    (hsim : IsLω1ωSimilarityNotion φ) {D E : SigmaStruct}
    (hDwo : IsWellOrder D.Carrier D.rel) {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (hDcard : #D.Carrier ≤ κ) (hsr : SimRel φ D E) :
    #E.Carrier < stepCard κ := by
  have hEwo : IsWellOrder E.Carrier E.rel := isWellOrder_of_simRel hsim hDwo hsr
  by_contra hge
  replace hge : stepCard κ ≤ #E.Carrier := le_of_not_gt hge
  rcases hsr with ⟨M, hM, ⟨eX⟩, ⟨eY⟩⟩
  let XDom := { m : M.Carrier // M.relX m }
  let YDom := { m : M.Carrier // M.relY m }
  have hXwo : IsWellOrder XDom (fun a b => M.relR a.1 b.1) := isWellOrder_of_relIso eX hDwo
  have hYwo : IsWellOrder YDom (fun a b => M.relR a.1 b.1) := isWellOrder_of_relIso eY hEwo
  have hXcard : #XDom ≤ κ := (Cardinal.mk_congr eX.toEquiv).trans_le hDcard
  have hYcard : stepCard κ ≤ #YDom := hge.trans_eq (Cardinal.mk_congr eY.toEquiv.symm)
  let x₀ : XDom := eX.symm D.nonempty.some
  let a₀ : M.Carrier := x₀.1
  let φ₀ : NFormula sig 0 := toNFormula φ
  obtain ⟨cs, hcs⟩ := exists_coherent_profiles φ₀ M a₀ hκ hXcard hYwo hYcard
  have hreal : ∀ (T : Finset ℤ) (hT : T.Nonempty),
      ∃ y : Fin (T.card - 1 + 1) → YDom,
        (∀ u v, u < v → M.relR (y u).1 (y v).1) ∧
        mkProfile φ₀ M a₀ y = cs (T.card - 1) ∧
        ∀ (S : Finset ℤ) (hS : S.Nonempty) (hST : S ⊆ T),
          mkProfile φ₀ M a₀
            (fun i : Fin (S.card - 1 + 1) =>
              y (Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm i)))) =
            cs (S.card - 1) := by
    intro T hT
    obtain ⟨H, hHinf, hHmono⟩ := hcs T.card
    let linY : LinearOrder YDom := (have _ : IsWellOrder YDom (fun a b : YDom => M.relR a.1 b.1) := hYwo
      @linearOrderOfSTO YDom (fun a b : YDom => M.relR a.1 b.1)
        inferInstance (Classical.decRel _))
    obtain ⟨y, hymono, hyH⟩ := @exists_strictMono_in_infinite YDom linY H hHinf (T.card - 1 + 1)
    have hpos : 0 < T.card := Finset.card_pos.mpr hT
    refine ⟨y, fun u v huv => hymono huv,
      hHmono (T.card - 1) (Nat.sub_lt hpos Nat.one_pos) y (fun u v huv => hymono huv) hyH, ?_⟩
    intro S hS hST
    have hSpos : 0 < S.card := Finset.card_pos.mpr hS
    have hSlt : S.card - 1 < T.card :=
      (Nat.sub_lt hSpos Nat.one_pos).trans_le (Finset.card_le_card hST)
    refine hHmono (S.card - 1) hSlt _ (fun u v huv => ?_) (fun _ => hyH _)
    have hlt' : Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm u)) <
        Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm v)) :=
      finsetEmb_strictMono hST huv
    exact hymono hlt' 
  have heval_eq : ∀ (r : RawTerm φ₀) {T : Finset ℤ} (hT : T.Nonempty) (hST : r.supp ⊆ T)
      (y : Fin (T.card - 1 + 1) → YDom),
      (r.liftC hT hST).eval M a₀ (fun i => (y i).1) =
        (r.liftC r.nonempty (Finset.Subset.refl _)).eval M a₀
          (fun i => (y (Fin.cast (posCast hT)
            (finsetEmb hST (Fin.cast (posCast r.nonempty).symm i)))).1) := by
    intro r T hT hST y
    rw [RawTerm.eval_liftC, RawTerm.eval_liftC]
    congr 1; ext i; congr 1; congr 1
    have hid : finsetEmb (Finset.Subset.refl r.supp) i = i :=
      (r.supp.orderEmbOfFin rfl).injective (finsetEmb_val _ _)
    simp only [Fin.cast_cast, Fin.cast_eq_self, hid]
  let rawEq : RawTerm φ₀ → RawTerm φ₀ → Prop := fun r₁ r₂ =>
    let T := r₁.supp ∪ r₂.supp
    have hT : T.Nonempty := r₁.nonempty.mono Finset.subset_union_left
    (cs (T.card - 1)).eqP
      (r₁.liftC hT Finset.subset_union_left)
      (r₂.liftC hT Finset.subset_union_right)
  have rawEq_iff : ∀ (r₁ r₂ : RawTerm φ₀) {T : Finset ℤ} (hT : T.Nonempty)
      (h₁ : r₁.supp ⊆ T) (h₂ : r₂.supp ⊆ T)
      (y : Fin (T.card - 1 + 1) → YDom),
      (∀ (S : Finset ℤ) (hS : S.Nonempty) (hST : S ⊆ T),
        mkProfile φ₀ M a₀ (fun i =>
          y (Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm i)))) =
          cs (S.card - 1)) →
      (rawEq r₁ r₂ ↔
        (r₁.liftC hT h₁).eval M a₀ (fun i => (y i).1) =
          (r₂.liftC hT h₂).eval M a₀ (fun i => (y i).1)) := by
    intro r₁ r₂ T hT h₁ h₂ y hy
    let S := r₁.supp ∪ r₂.supp
    have hS : S.Nonempty := r₁.nonempty.mono Finset.subset_union_left
    have hST : S ⊆ T := Finset.union_subset h₁ h₂
    have hpr := hy S hS hST
    change (cs (S.card - 1)).eqP _ _ ↔ _
    rw [← hpr]
    dsimp [mkProfile]
    rw [RawTerm.eval_liftC, RawTerm.eval_liftC, RawTerm.eval_liftC, RawTerm.eval_liftC]
    have hc1 : ∀ i, Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm
        (Fin.cast (posCast hS) (finsetEmb Finset.subset_union_left i)))) =
        Fin.cast (posCast hT) (finsetEmb h₁ i) := fun i => by
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      congr 1
      exact congrFun (finsetEmb_comp Finset.subset_union_left hST) i
    have hc2 : ∀ i, Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm
        (Fin.cast (posCast hS) (finsetEmb Finset.subset_union_right i)))) =
        Fin.cast (posCast hT) (finsetEmb h₂ i) := fun i => by
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      congr 1
      exact congrFun (finsetEmb_comp Finset.subset_union_right hST) i
    simp_rw [hc1, hc2]
  let rawSetoid : Setoid (RawTerm φ₀) :=
    { r := rawEq
      iseqv :=
        { refl := fun r => by
            obtain ⟨y, _, _, hy⟩ := hreal r.supp r.nonempty
            exact (rawEq_iff r r r.nonempty Finset.Subset.rfl Finset.Subset.rfl y hy).mpr rfl
          symm := fun {r₁ r₂} h => by
            let T := r₁.supp ∪ r₂.supp
            have hT : T.Nonempty := r₁.nonempty.mono Finset.subset_union_left
            obtain ⟨y, _, _, hy⟩ := hreal T hT
            rw [rawEq_iff r₂ r₁ hT Finset.subset_union_right Finset.subset_union_left y hy]
            exact ((rawEq_iff r₁ r₂ hT Finset.subset_union_left
              Finset.subset_union_right y hy).mp h).symm
          trans := fun {r₁ r₂ r₃} h12 h23 => by
            let T := r₁.supp ∪ r₂.supp ∪ r₃.supp
            have h1 : r₁.supp ⊆ T :=
              Finset.subset_union_left.trans Finset.subset_union_left
            have h2 : r₂.supp ⊆ T :=
              Finset.subset_union_right.trans Finset.subset_union_left
            have h3 : r₃.supp ⊆ T := Finset.subset_union_right
            have hT : T.Nonempty := r₁.nonempty.mono h1
            obtain ⟨y, _, _, hy⟩ := hreal T hT
            rw [rawEq_iff r₁ r₃ hT h1 h3 y hy]
            exact ((rawEq_iff r₁ r₂ hT h1 h2 y hy).mp h12).trans
              ((rawEq_iff r₂ r₃ hT h2 h3 y hy).mp h23) } }
  let rawR : RawTerm φ₀ → RawTerm φ₀ → Prop := fun r₁ r₂ =>
    let T := r₁.supp ∪ r₂.supp
    have hT : T.Nonempty := r₁.nonempty.mono Finset.subset_union_left
    (cs (T.card - 1)).rP
      (r₁.liftC hT Finset.subset_union_left)
      (r₂.liftC hT Finset.subset_union_right)
  have rawR_iff : ∀ (r₁ r₂ : RawTerm φ₀) {T : Finset ℤ} (hT : T.Nonempty)
      (h₁ : r₁.supp ⊆ T) (h₂ : r₂.supp ⊆ T)
      (y : Fin (T.card - 1 + 1) → YDom),
      (∀ (S : Finset ℤ) (hS : S.Nonempty) (hST : S ⊆ T),
        mkProfile φ₀ M a₀ (fun i =>
          y (Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm i)))) =
          cs (S.card - 1)) →
      (rawR r₁ r₂ ↔
        M.relR ((r₁.liftC hT h₁).eval M a₀ (fun i => (y i).1))
          ((r₂.liftC hT h₂).eval M a₀ (fun i => (y i).1))) := by
    intro r₁ r₂ T hT h₁ h₂ y hy
    let S := r₁.supp ∪ r₂.supp
    have hS : S.Nonempty := r₁.nonempty.mono Finset.subset_union_left
    have hST : S ⊆ T := Finset.union_subset h₁ h₂
    change (cs (S.card - 1)).rP _ _ ↔ _
    rw [← hy S hS hST]
    dsimp [mkProfile]
    rw [RawTerm.eval_liftC, RawTerm.eval_liftC, RawTerm.eval_liftC, RawTerm.eval_liftC]
    have hc1 : ∀ i, Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm
        (Fin.cast (posCast hS) (finsetEmb Finset.subset_union_left i)))) =
        Fin.cast (posCast hT) (finsetEmb h₁ i) := fun i => by
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      exact congrArg _ (congrFun (finsetEmb_comp Finset.subset_union_left hST) i)
    have hc2 : ∀ i, Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm
        (Fin.cast (posCast hS) (finsetEmb Finset.subset_union_right i)))) =
        Fin.cast (posCast hT) (finsetEmb h₂ i) := fun i => by
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      exact congrArg _ (congrFun (finsetEmb_comp Finset.subset_union_right hST) i)
    simp_rw [hc1, hc2]
  let rawX : RawTerm φ₀ → Prop := fun r =>
    (cs (r.supp.card - 1)).xP (r.liftC r.nonempty Finset.Subset.rfl)
  let rawY : RawTerm φ₀ → Prop := fun r =>
    (cs (r.supp.card - 1)).yP (r.liftC r.nonempty Finset.Subset.rfl)
  let rawExt : (i : Fin sig.extraCount) → (Fin (sig.extraArity i) → RawTerm φ₀) → Prop :=
    fun i rs =>
      let T : Finset ℤ := insert (0 : ℤ) (Finset.univ.biUnion fun j => (rs j).supp)
      have hT : T.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
      (cs (T.card - 1)).extP i (fun j =>
        (rs j).liftC hT ((Finset.subset_biUnion_of_mem (fun l => (rs l).supp)
          (Finset.mem_univ j)).trans (Finset.subset_insert 0 _)))
  let genRaw (z : ℤ) : RawTerm φ₀ :=
    ⟨{z}, Finset.singleton_nonempty z, .var ⟨0, by simp⟩⟩
  let cXRaw : RawTerm φ₀ :=
    ⟨{0}, Finset.singleton_nonempty 0, .constX⟩
  let EM : ExtStruct sig :=
    { Carrier := Quotient rawSetoid
      nonempty := ⟨Quotient.mk rawSetoid (genRaw 0)⟩
      relR := Quotient.lift₂ rawR (fun a₁ a₂ b₁ b₂ h₁ h₂ => propext (by
        let T := a₁.supp ∪ a₂.supp ∪ (b₁.supp ∪ b₂.supp)
        have ha1 : a₁.supp ⊆ T :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have ha2 : a₂.supp ⊆ T :=
          Finset.subset_union_right.trans Finset.subset_union_left
        have hb1 : b₁.supp ⊆ T :=
          Finset.subset_union_left.trans Finset.subset_union_right
        have hb2 : b₂.supp ⊆ T :=
          Finset.subset_union_right.trans Finset.subset_union_right
        have hT : T.Nonempty := a₁.nonempty.mono ha1
        obtain ⟨y, _, _, hy⟩ := hreal T hT
        rw [rawR_iff a₁ a₂ hT ha1 ha2 y hy, rawR_iff b₁ b₂ hT hb1 hb2 y hy,
          (rawEq_iff a₁ b₁ hT ha1 hb1 y hy).mp h₁,
          (rawEq_iff a₂ b₂ hT ha2 hb2 y hy).mp h₂]))
      relX := Quotient.lift rawX (fun a b hab => propext (by
        let T := a.supp ∪ b.supp
        have ha : a.supp ⊆ T := Finset.subset_union_left
        have hb : b.supp ⊆ T := Finset.subset_union_right
        have hT : T.Nonempty := a.nonempty.mono ha
        obtain ⟨y, _, _, hy⟩ := hreal T hT
        have heq := (rawEq_iff a b hT ha hb y hy).mp hab
        change (cs (a.supp.card - 1)).xP _ ↔ (cs (b.supp.card - 1)).xP _
        rw [← hy a.supp a.nonempty ha, ← hy b.supp b.nonempty hb]
        dsimp [mkProfile]
        rw [← heval_eq a hT ha y, ← heval_eq b hT hb y, heq]))
      relY := Quotient.lift rawY (fun a b hab => propext (by
        let T := a.supp ∪ b.supp
        have ha : a.supp ⊆ T := Finset.subset_union_left
        have hb : b.supp ⊆ T := Finset.subset_union_right
        have hT : T.Nonempty := a.nonempty.mono ha
        obtain ⟨y, _, _, hy⟩ := hreal T hT
        have heq := (rawEq_iff a b hT ha hb y hy).mp hab
        change (cs (a.supp.card - 1)).yP _ ↔ (cs (b.supp.card - 1)).yP _
        rw [← hy a.supp a.nonempty ha, ← hy b.supp b.nonempty hb]
        dsimp [mkProfile]
        rw [← heval_eq a hT ha y, ← heval_eq b hT hb y, heq]))
      extraRel := fun i f =>
        rawExt i (fun j => Quotient.out (f j)) }
  have hextra_iff : ∀ (i : Fin sig.extraCount) (rs : Fin (sig.extraArity i) → RawTerm φ₀)
      {T : Finset ℤ} (hT : T.Nonempty) (hrs : ∀ j, (rs j).supp ⊆ T)
      (y : Fin (T.card - 1 + 1) → YDom),
      (∀ (S : Finset ℤ) (hS : S.Nonempty) (hST : S ⊆ T),
        mkProfile φ₀ M a₀ (fun l =>
          y (Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm l)))) =
          cs (S.card - 1)) →
      (EM.extraRel i (fun j => Quotient.mk rawSetoid (rs j)) ↔
        M.extraRel i (fun j => ((rs j).liftC hT (hrs j)).eval M a₀ (fun l => (y l).1))) := by
    intro i rs T hT hrs y hy
    let qs : Fin (sig.extraArity i) → RawTerm φ₀ :=
      fun j => Quotient.out (Quotient.mk rawSetoid (rs j))
    have hqr : ∀ j, rawEq (qs j) (rs j) := fun j =>
      Quotient.exact (Quotient.out_eq (Quotient.mk rawSetoid (rs j)))
    let S : Finset ℤ := insert (0 : ℤ) (Finset.univ.biUnion fun j => (qs j).supp)
    have hS : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
    have hqS : ∀ j, (qs j).supp ⊆ S := fun j =>
      (Finset.subset_biUnion_of_mem (fun l => (qs l).supp) (Finset.mem_univ j)).trans
        (Finset.subset_insert 0 _)
    let U : Finset ℤ := T ∪ S
    have hTU : T ⊆ U := Finset.subset_union_left
    have hSU : S ⊆ U := Finset.subset_union_right
    have hU : U.Nonempty := hT.mono hTU
    obtain ⟨z, _, _, hz⟩ := hreal U hU
    change (cs (S.card - 1)).extP i (fun j => (qs j).liftC hS (hqS j)) ↔ _
    have h1 : (cs (S.card - 1)).extP i (fun j => (qs j).liftC hS (hqS j)) ↔
        M.extraRel i (fun j =>
          ((rs j).liftC hU ((hrs j).trans hTU)).eval M a₀ (fun l => (z l).1)) := by
      rw [← hz S hS hSU]
      dsimp [mkProfile]
      have hfn : ∀ j, ((qs j).liftC hS (hqS j)).eval M a₀ (fun l =>
          (z (Fin.cast (posCast hU) (finsetEmb hSU (Fin.cast (posCast hS).symm l)))).1) =
          ((rs j).liftC hU ((hrs j).trans hTU)).eval M a₀ (fun l => (z l).1) := by
        intro j
        have heq := (rawEq_iff (qs j) (rs j) hU ((hqS j).trans hSU) ((hrs j).trans hTU) z hz).mp
          (hqr j)
        rw [← heq, RawTerm.eval_liftC, RawTerm.eval_liftC]
        congr 1; ext l; congr 1; congr 1
        simp only [Fin.cast_cast, Fin.cast_eq_self]
        exact congrArg (Fin.cast (posCast hU)) (congrFun (finsetEmb_comp (hqS j) hSU) l)
      simp_rw [hfn]
    have h2 : M.extraRel i (fun j =>
          ((rs j).liftC hU ((hrs j).trans hTU)).eval M a₀ (fun l => (z l).1)) ↔
        (cs (T.card - 1)).extP i (fun j => (rs j).liftC hT (hrs j)) := by
      rw [← hz T hT hTU]
      dsimp [mkProfile]
      have hfn : ∀ j, ((rs j).liftC hT (hrs j)).eval M a₀ (fun l =>
          (z (Fin.cast (posCast hU) (finsetEmb hTU (Fin.cast (posCast hT).symm l)))).1) =
          ((rs j).liftC hU ((hrs j).trans hTU)).eval M a₀ (fun l => (z l).1) := by
        intro j
        rw [RawTerm.eval_liftC, RawTerm.eval_liftC]
        congr 1; ext l; congr 1; congr 1
        simp only [Fin.cast_cast, Fin.cast_eq_self]
        exact congrArg (Fin.cast (posCast hU)) (congrFun (finsetEmb_comp (hrs j) hTU) l)
      simp_rw [hfn]
    have h3 : (cs (T.card - 1)).extP i (fun j => (rs j).liftC hT (hrs j)) ↔
        M.extraRel i (fun j => ((rs j).liftC hT (hrs j)).eval M a₀ (fun l => (y l).1)) := by
      rw [← hy T hT Finset.Subset.rfl]
      dsimp [mkProfile]
      have hfn : ∀ l, Fin.cast (posCast hT)
          (finsetEmb (Finset.Subset.refl T) (Fin.cast (posCast hT).symm l)) = l := fun l => by
        have hid : finsetEmb (Finset.Subset.refl T) (Fin.cast (posCast hT).symm l) =
            Fin.cast (posCast hT).symm l := (T.orderEmbOfFin rfl).injective (finsetEmb_val _ _)
        rw [hid, Fin.cast_cast, Fin.cast_eq_self]
      simp_rw [hfn]
    exact h1.trans (h2.trans h3)
  have subP_eq : ∀ {T : Finset ℤ} (hT : T.Nonempty) (p : SubPath φ₀) {n : ℕ}
      (ψ : NFormula sig n)
      (hp : (⟨p.arity, p.form⟩ : Σ r, NFormula sig r) = ⟨n, ψ⟩)
      (rs : Fin n → RawTerm φ₀) (hrs : ∀ j, (rs j).supp ⊆ T)
      (y : Fin (T.card - 1 + 1) → YDom),
      mkProfile φ₀ M a₀ y = cs (T.card - 1) →
      ((cs (T.card - 1)).subP p (fun j =>
        (rs (Fin.cast (congrArg Sigma.fst hp) j)).liftC hT (hrs _)) ↔
        NHolds M ψ (fun j => ((rs j).liftC hT (hrs j)).eval M a₀ (fun l => (y l).1))) := by
    intro T hT p n ψ hp rs hrs y hy
    rw [← hy]; dsimp [mkProfile]
    have hcl : ∀ (r : ℕ) (χ : NFormula sig r)
        (h : (⟨r, χ⟩ : Σ s, NFormula sig s) = ⟨n, ψ⟩),
        NHolds M χ (fun j =>
          ((rs (Fin.cast (congrArg Sigma.fst h) j)).liftC hT (hrs _)).eval M a₀
            (fun l => (y l).1)) ↔
        NHolds M ψ (fun j => ((rs j).liftC hT (hrs j)).eval M a₀ (fun l => (y l).1)) := by
      rintro _ _ ⟨⟩; exact Iff.rfl
    exact hcl p.arity p.form hp
  have hEM_holds : ∀ {n : ℕ} (ψ : NFormula sig n)
      (F : SubPath ψ → SubPath φ₀)
      (hF : ∀ q : SubPath ψ,
        (⟨(F q).arity, (F q).form⟩ : Σ r, NFormula sig r) = ⟨q.arity, q.form⟩)
      (rs : Fin n → RawTerm φ₀) {T : Finset ℤ} (hT : T.Nonempty)
      (hrs : ∀ j, (rs j).supp ⊆ T),
      NHolds EM ψ (fun j => Quotient.mk rawSetoid (rs j)) ↔
        (cs (T.card - 1)).subP (F .here)
          (fun j => (rs (Fin.cast (congrArg Sigma.fst (hF .here)) j)).liftC hT (hrs _)) := by
    intro n ψ
    induction ψ with
    | eq i₁ i₂ =>
      intro F hF rs T hT hrs
      obtain ⟨y, _, hyT, hy⟩ := hreal T hT
      refine (Quotient.eq (r := rawSetoid)).trans ?_
      exact (rawEq_iff (rs i₁) (rs i₂) hT (hrs i₁) (hrs i₂) y hy).trans
        (subP_eq hT (F .here) (.eq i₁ i₂) (hF .here) rs hrs y hyT).symm
    | relR i₁ i₂ =>
      intro F hF rs T hT hrs
      obtain ⟨y, _, hyT, hy⟩ := hreal T hT
      exact (rawR_iff (rs i₁) (rs i₂) hT (hrs i₁) (hrs i₂) y hy).trans
        (subP_eq hT (F .here) (.relR i₁ i₂) (hF .here) rs hrs y hyT).symm
    | relX i₁ =>
      intro F hF rs T hT hrs
      obtain ⟨y, _, hyT, hy⟩ := hreal T hT
      refine Iff.trans ?_ (subP_eq hT (F .here) (.relX i₁) (hF .here) rs hrs y hyT).symm
      change (cs ((rs i₁).supp.card - 1)).xP _ ↔ _
      rw [← hy (rs i₁).supp (rs i₁).nonempty (hrs i₁)]
      dsimp [mkProfile]
      rw [← heval_eq (rs i₁) hT (hrs i₁) y]
      exact Iff.rfl
    | relY i₁ =>
      intro F hF rs T hT hrs
      obtain ⟨y, _, hyT, hy⟩ := hreal T hT
      refine Iff.trans ?_ (subP_eq hT (F .here) (.relY i₁) (hF .here) rs hrs y hyT).symm
      change (cs ((rs i₁).supp.card - 1)).yP _ ↔ _
      rw [← hy (rs i₁).supp (rs i₁).nonempty (hrs i₁)]
      dsimp [mkProfile]
      rw [← heval_eq (rs i₁) hT (hrs i₁) y]
      exact Iff.rfl
    | extra i f =>
      intro F hF rs T hT hrs
      obtain ⟨y, _, hyT, hy⟩ := hreal T hT
      exact (hextra_iff i (fun j => rs (f j)) hT (fun j => hrs (f j)) y hy).trans
        (subP_eq hT (F .here) (.extra i f) (hF .here) rs hrs y hyT).symm
    | not ψ ih =>
      intro F hF rs T hT hrs
      obtain ⟨y, _, hyT, _⟩ := hreal T hT
      exact (not_congr (ih (fun q => F (.inNot q)) (fun q => hF (.inNot q)) rs hT hrs)).trans
        ((not_congr (subP_eq hT (F (.inNot .here)) ψ (hF (.inNot .here)) rs hrs y hyT)).trans
          (subP_eq hT (F .here) (.not ψ) (hF .here) rs hrs y hyT).symm)
    | iInf ψs ih =>
      intro F hF rs T hT hrs
      obtain ⟨y, _, hyT, _⟩ := hreal T hT
      refine (forall_congr' fun k =>
        (ih k (fun q => F (.inInf k q)) (fun q => hF (.inInf k q)) rs hT hrs).trans
          (subP_eq hT (F (.inInf k .here)) (ψs k) (hF (.inInf k .here)) rs hrs y hyT)).trans ?_
      exact (subP_eq hT (F .here) (.iInf ψs) (hF .here) rs hrs y hyT).symm
    | ex ψ ih =>
      intro F hF rs T hT hrs
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨rNew, rfl⟩ := Quotient.exists_rep q
        let U := T ∪ rNew.supp
        have hTU : T ⊆ U := Finset.subset_union_left
        have hrU : rNew.supp ⊆ U := Finset.subset_union_right
        have hU : U.Nonempty := hT.mono hTU
        let rs' : Fin (_ + 1) → RawTerm φ₀ := Fin.snoc rs rNew
        have hrs' : ∀ j, (rs' j).supp ⊆ U := fun j => by
          cases j using Fin.lastCases with
          | last => simpa [rs'] using hrU
          | cast l => simpa [rs'] using (hrs l).trans hTU
        have hsn : Fin.snoc (fun j => Quotient.mk rawSetoid (rs j))
            (Quotient.mk rawSetoid rNew) = (fun j => Quotient.mk rawSetoid (rs' j)) := by
          ext j; refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [rs']
        rw [hsn] at hq
        have hsub := (ih (fun q => F (.inEx q)) (fun q => hF (.inEx q)) rs' hU hrs').mp hq
        obtain ⟨z, _, hzU, hz⟩ := hreal U hU
        have hMψ := (subP_eq hU (F (.inEx .here)) ψ (hF (.inEx .here)) rs' hrs' z hzU).mp hsub
        have hMex : NHolds M (.ex ψ)
            (fun j => ((rs j).liftC hU ((hrs j).trans hTU)).eval M a₀ (fun l => (z l).1)) := by
          refine ⟨(rNew.liftC hU hrU).eval M a₀ (fun l => (z l).1), ?_⟩
          convert hMψ using 1
          ext j; refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [rs']
        have hMexT : NHolds M (.ex ψ) (fun j =>
            ((rs j).liftC hT (hrs j)).eval M a₀ (fun l =>
              (z (Fin.cast (posCast hU) (finsetEmb hTU (Fin.cast (posCast hT).symm l)))).1)) := by
          convert hMex using 1
          ext j
          rw [RawTerm.eval_liftC, RawTerm.eval_liftC]
          congr 1; ext l; congr 1; congr 1
          simp only [Fin.cast_cast, Fin.cast_eq_self]
          exact congrArg (Fin.cast (posCast hU)) (congrFun (finsetEmb_comp (hrs j) hTU) l)
        exact (subP_eq hT (F .here) (.ex ψ) (hF .here) rs hrs _ (hz T hT hTU)).mpr hMexT
      · intro hsub
        obtain ⟨y, _, hyT, _⟩ := hreal T hT
        have hMex := (subP_eq hT (F .here) (.ex ψ) (hF .here) rs hrs y hyT).mp hsub
        let p := F .here
        have hp : (⟨p.arity, p.form⟩ : Σ r, NFormula sig r) = ⟨_, .ex ψ⟩ := hF .here
        let wRaw : RawTerm φ₀ :=
          { supp := T
            nonempty := hT
            term := .app p (fun j =>
              (rs (Fin.cast (congrArg Sigma.fst hp) j)).lift (hrs _)) }
        let rs' : Fin (_ + 1) → RawTerm φ₀ := Fin.snoc rs wRaw
        have hrs' : ∀ j, (rs' j).supp ⊆ T := fun j => by
          cases j using Fin.lastCases with
          | last => dsimp only [rs']; rw [Fin.snoc_last]
          | cast l => simpa [rs'] using hrs l
        have hw_eval : (wRaw.liftC hT Finset.Subset.rfl).eval M a₀ (fun l => (y l).1) =
            skWitness M a₀ ψ
              (fun j => ((rs j).liftC hT (hrs j)).eval M a₀ (fun l => (y l).1)) := by
          have hfn : (fun j : Fin p.arity =>
              ((((rs (Fin.cast (congrArg Sigma.fst hp) j)).lift (hrs _)).map
                (finsetEmb (Finset.Subset.refl T))).map (Fin.cast (posCast hT))).eval
                M a₀ (fun l => (y l).1)) =
            (fun j : Fin p.arity =>
              ((rs (Fin.cast (congrArg Sigma.fst hp) j)).liftC hT (hrs _)).eval
                M a₀ (fun l => (y l).1)) := funext fun j => by
            rw [RawTerm.lift_map]; rfl
          change skStepFn M a₀ p.form _ = _
          rw [hfn]
          have hcl : ∀ (r : ℕ) (χ : NFormula sig r)
              (h : (⟨r, χ⟩ : Σ s, NFormula sig s) = ⟨_, .ex ψ⟩),
              skStepFn M a₀ χ (fun j =>
                ((rs (Fin.cast (congrArg Sigma.fst h) j)).liftC hT (hrs _)).eval
                  M a₀ (fun l => (y l).1)) =
              skWitness M a₀ ψ (fun j =>
                ((rs j).liftC hT (hrs j)).eval M a₀ (fun l => (y l).1)) := by
            rintro _ _ ⟨⟩; rfl
          exact hcl p.arity p.form hp
        have hMψ : NHolds M ψ
            (fun j => ((rs' j).liftC hT (hrs' j)).eval M a₀ (fun l => (y l).1)) := by
          have hsk := skWitness_spec M a₀ ψ _ hMex
          convert hsk using 1
          ext j; refine Fin.lastCases ?_ (fun l => ?_) j
          · dsimp only [rs']
            have : ∀ (x : RawTerm φ₀) (hx : x.supp ⊆ T) (he : x = wRaw),
                (x.liftC hT hx).eval M a₀ (fun l => (y l).1) =
                (wRaw.liftC hT Finset.Subset.rfl).eval M a₀ (fun l => (y l).1) := by
              rintro _ _ rfl; rfl
            conv_rhs => rw [Fin.snoc_last]
            exact (this _ _ (Fin.snoc_last _ _)).trans hw_eval
          · simp [rs']
        have hsub' :=
          (subP_eq hT (F (.inEx .here)) ψ (hF (.inEx .here)) rs' hrs' y hyT).mpr hMψ
        have hEMψ := (ih (fun q => F (.inEx q)) (fun q => hF (.inEx q)) rs' hT hrs').mpr hsub'
        refine ⟨Quotient.mk rawSetoid wRaw, ?_⟩
        convert hEMψ using 1
        ext j; refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [rs']
  have hEM_φ : EM.Models φ := by
    let T0 : Finset ℤ := {0}
    have hT0 : T0.Nonempty := Finset.singleton_nonempty 0
    obtain ⟨y, _, hyT0, _⟩ := hreal T0 hT0
    have h0 := hEM_holds φ₀ id (fun _ => rfl) Fin.elim0 hT0 (fun j => j.elim0)
    have hMφ0 : NHolds M φ₀ Fin.elim0 := (nHolds_toNFormula M φ Fin.elim0).mpr hM
    have hsub0 : (cs (T0.card - 1)).subP (.here : SubPath φ₀) Fin.elim0 := by
      rw [← hyT0]; dsimp [mkProfile, SubPath.form]
      have he : (Fin.elim0 : Fin 0 → M.Carrier) =
          (fun j : Fin 0 => ((Fin.elim0 : Fin 0 → SkTerm φ₀ _) j).eval M a₀ (fun l => (y l).1)) :=
        funext fun j => j.elim0
      exact he ▸ hMφ0
    have hEMφ0 : NHolds EM φ₀ Fin.elim0 := by
      have he1 : (Fin.elim0 : Fin 0 → SkTerm φ₀ (T0.card - 1 + 1)) =
          (fun j : Fin 0 =>
            ((Fin.elim0 : Fin 0 → RawTerm φ₀) (Fin.cast rfl j)).liftC hT0
              (Fin.cast rfl j).elim0) :=
        funext fun j => j.elim0
      have h1 : NHolds EM φ₀ (fun j : Fin 0 => Quotient.mk rawSetoid (Fin.elim0 j)) :=
        h0.mpr (he1 ▸ hsub0)
      have he2 : (fun j : Fin 0 => Quotient.mk rawSetoid (Fin.elim0 j)) = Fin.elim0 :=
        funext fun j => j.elim0
      exact he2 ▸ h1
    exact (nHolds_toNFormula EM φ Fin.elim0).mp hEMφ0
  have hEM_cnt : Countable EM.Carrier := by
    have : Countable (RawTerm φ₀) := countable_rawTerm φ₀
    exact Quotient.mk_surjective.countable
  have hEM_Xne : Nonempty { u : EM.Carrier // EM.relX u } := by
    refine ⟨⟨Quotient.mk rawSetoid cXRaw, ?_⟩⟩
    obtain ⟨y, _, hy, _⟩ := hreal cXRaw.supp cXRaw.nonempty
    change (cs (cXRaw.supp.card - 1)).xP _
    rw [← hy]; dsimp [mkProfile]; rw [RawTerm.eval_liftC M a₀ cXRaw]
    exact x₀.2
  have hxVal_some : ∀ r : RawTerm φ₀, rawX r →
      ∃ x : XDom,
        (cs (r.supp.card - 1)).xVal (r.liftC r.nonempty Finset.Subset.rfl) = some x := by
    intro r hr
    obtain ⟨y, _, hy, _⟩ := hreal r.supp r.nonempty
    change (cs (r.supp.card - 1)).xP _ at hr
    rw [← hy] at hr ⊢
    dsimp [mkProfile] at hr ⊢
    exact ⟨⟨_, hr⟩, dif_pos hr⟩
  have hXemb_spec : ∀ (r : RawTerm φ₀) (x : XDom),
      (cs (r.supp.card - 1)).xVal (r.liftC r.nonempty Finset.Subset.rfl) = some x →
      ∀ {T : Finset ℤ} (hT : T.Nonempty) (hrT : r.supp ⊆ T)
        (y : Fin (T.card - 1 + 1) → YDom),
        (∀ (S : Finset ℤ) (hS : S.Nonempty) (hST : S ⊆ T),
          mkProfile φ₀ M a₀ (fun l =>
            y (Fin.cast (posCast hT) (finsetEmb hST (Fin.cast (posCast hS).symm l)))) =
            cs (S.card - 1)) →
        (r.liftC hT hrT).eval M a₀ (fun l => (y l).1) = x.1 := by
    intro r x hx T hT hrT y hy
    rw [← hy r.supp r.nonempty hrT] at hx
    dsimp [mkProfile] at hx
    rw [heval_eq r hT hrT y]
    split_ifs at hx with hrx
    · exact congrArg Subtype.val (Option.some.inj hx)
  let xMap : { u : EM.Carrier // EM.relX u } → XDom := fun u =>
    let r := Quotient.out u.1
    have hr : rawX r := by
      have : EM.relX (Quotient.mk rawSetoid r) := (Quotient.out_eq u.1).symm ▸ u.2
      exact this
    Classical.choose (hxVal_some r hr)
  have hxMap_inj : Function.Injective xMap := by
    intro u₁ u₂ h
    let r₁ := Quotient.out u₁.1
    let r₂ := Quotient.out u₂.1
    have hr₁ : rawX r₁ := by
      have : EM.relX (Quotient.mk rawSetoid r₁) := (Quotient.out_eq u₁.1).symm ▸ u₁.2; exact this
    have hr₂ : rawX r₂ := by
      have : EM.relX (Quotient.mk rawSetoid r₂) := (Quotient.out_eq u₂.1).symm ▸ u₂.2; exact this
    have hx₁ := Classical.choose_spec (hxVal_some r₁ hr₁)
    have hx₂ := Classical.choose_spec (hxVal_some r₂ hr₂)
    let T := r₁.supp ∪ r₂.supp
    have h₁ : r₁.supp ⊆ T := Finset.subset_union_left
    have h₂ : r₂.supp ⊆ T := Finset.subset_union_right
    have hT : T.Nonempty := r₁.nonempty.mono h₁
    obtain ⟨y, _, _, hy⟩ := hreal T hT
    have he1 := hXemb_spec r₁ (xMap u₁) hx₁ hT h₁ y hy
    have he2 := hXemb_spec r₂ (xMap u₂) hx₂ hT h₂ y hy
    have hreq : rawEq r₁ r₂ :=
      (rawEq_iff r₁ r₂ hT h₁ h₂ y hy).mpr (he1.trans (congrArg Subtype.val h |>.trans he2.symm))
    apply Subtype.ext
    rw [← Quotient.out_eq u₁.1, ← Quotient.out_eq u₂.1]
    exact Quotient.sound hreq
  have hxMap_rel : ∀ u₁ u₂ : { u : EM.Carrier // EM.relX u },
      EM.relR u₁.1 u₂.1 ↔ M.relR (xMap u₁).1 (xMap u₂).1 := by
    intro u₁ u₂
    let r₁ := Quotient.out u₁.1
    let r₂ := Quotient.out u₂.1
    have hr₁ : rawX r₁ := by
      have : EM.relX (Quotient.mk rawSetoid r₁) := (Quotient.out_eq u₁.1).symm ▸ u₁.2; exact this
    have hr₂ : rawX r₂ := by
      have : EM.relX (Quotient.mk rawSetoid r₂) := (Quotient.out_eq u₂.1).symm ▸ u₂.2; exact this
    have hx₁ := Classical.choose_spec (hxVal_some r₁ hr₁)
    have hx₂ := Classical.choose_spec (hxVal_some r₂ hr₂)
    let T := r₁.supp ∪ r₂.supp
    have h₁ : r₁.supp ⊆ T := Finset.subset_union_left
    have h₂ : r₂.supp ⊆ T := Finset.subset_union_right
    have hT : T.Nonempty := r₁.nonempty.mono h₁
    obtain ⟨y, _, _, hy⟩ := hreal T hT
    have he1 := hXemb_spec r₁ (xMap u₁) hx₁ hT h₁ y hy
    have he2 := hXemb_spec r₂ (xMap u₂) hx₂ hT h₂ y hy
    have hrel : EM.relR u₁.1 u₂.1 ↔ rawR r₁ r₂ := by
      conv_lhs => rw [← Quotient.out_eq u₁.1, ← Quotient.out_eq u₂.1]
      exact Iff.rfl
    rw [hrel, rawR_iff r₁ r₂ hT h₁ h₂ y hy, he1, he2]
  have hEM_Xwo : IsWellOrder { u : EM.Carrier // EM.relX u } (fun a b => EM.relR a.1 b.1) := by
    have hwo' := isWellOrder_restrict hXwo xMap hxMap_inj
    have heqr : (fun a b : { u : EM.Carrier // EM.relX u } => EM.relR a.1 b.1) =
        (fun a b => M.relR (xMap a).1 (xMap b).1) :=
      funext fun a => funext fun b => propext (hxMap_rel a b)
    rwa [heqr]
  have hgen_Y : ∀ z : ℤ, EM.relY (Quotient.mk rawSetoid (genRaw z)) := by
    intro z
    obtain ⟨y, _, hy, _⟩ := hreal (genRaw z).supp (genRaw z).nonempty
    change (cs ((genRaw z).supp.card - 1)).yP _
    rw [← hy]; dsimp [mkProfile]; rw [RawTerm.eval_liftC M a₀ (genRaw z)]
    exact (y _).2
  have hgen_R : ∀ z₁ z₂ : ℤ, z₁ < z₂ →
      EM.relR (Quotient.mk rawSetoid (genRaw z₁)) (Quotient.mk rawSetoid (genRaw z₂)) := by
    intro z₁ z₂ hz
    let T : Finset ℤ := {z₁, z₂}
    have h₁ : (genRaw z₁).supp ⊆ T := Finset.singleton_subset_iff.mpr (by simp [T])
    have h₂ : (genRaw z₂).supp ⊆ T := Finset.singleton_subset_iff.mpr (by simp [T])
    have hT : T.Nonempty := ⟨z₁, by simp [T]⟩
    obtain ⟨y, hymono, _, hy⟩ := hreal T hT
    change rawR (genRaw z₁) (genRaw z₂)
    rw [rawR_iff (genRaw z₁) (genRaw z₂) hT h₁ h₂ y hy,
      RawTerm.eval_liftC M a₀ (genRaw z₁) hT h₁ y,
      RawTerm.eval_liftC M a₀ (genRaw z₂) hT h₂ y]
    refine hymono _ _ ?_
    have hlt : finsetEmb h₁ ⟨0, by simp [genRaw]⟩ < finsetEmb h₂ ⟨0, by simp [genRaw]⟩ := by
      rw [← (T.orderEmbOfFin rfl).lt_iff_lt, finsetEmb_val, finsetEmb_val]
      have hz1 : (genRaw z₁).supp.orderEmbOfFin rfl ⟨0, by simp [genRaw]⟩ = z₁ :=
        Finset.mem_singleton.mp ((genRaw z₁).supp.orderEmbOfFin_mem rfl _)
      have hz2 : (genRaw z₂).supp.orderEmbOfFin rfl ⟨0, by simp [genRaw]⟩ = z₂ :=
        Finset.mem_singleton.mp ((genRaw z₂).supp.orderEmbOfFin_mem rfl _)
      rwa [hz1, hz2]
    exact hlt
  let d : ℕ → { u : EM.Carrier // EM.relY u } :=
    fun m => ⟨Quotient.mk rawSetoid (genRaw (-(m : ℤ))), hgen_Y (-(m : ℤ))⟩
  have hEM_Ywo : IsWellOrder { u : EM.Carrier // EM.relY u } (fun a b => EM.relR a.1 b.1) :=
    isWellOrder_of_countable_sim hsim EM hEM_φ
      (Subtype.val_injective.countable) hEM_Xne hEM_Xwo ⟨d 0⟩
  have hd_step : ∀ m : ℕ, EM.relR (d (m + 1)).1 (d m).1 := fun m =>
    hgen_R (-((m + 1 : ℕ) : ℤ)) (-(m : ℤ)) (by omega)
  have hno : ∀ w : { u : EM.Carrier // EM.relY u },
      Acc (fun a b => EM.relR a.1 b.1) w → ∀ m : ℕ, w = d m → False := by
    intro w hw
    induction hw with
    | intro w _ ih =>
      intro m hwm
      exact ih (d (m + 1)) (hwm ▸ hd_step m) (m + 1) rfl
  exact hno (d 0) (hEM_Ywo.wf.apply (d 0)) 0 rfl

/-! ### Section 6: Symmetry, invariance under `≈_{ω₁, ω}`, and main theorem -/

private def swapFormula {sig : ExtRelSig} :
    {n : ℕ} → Lω1ωFormula sig n → Lω1ωFormula sig n
  | _, .top => .top
  | _, .bot => .bot
  | _, .eq i j => .eq i j
  | _, .relR i j => .relR i j
  | _, .relX i => .relY i
  | _, .relY i => .relX i
  | _, .extra i f => .extra i f
  | _, .not φ => .not (swapFormula φ)
  | _, .and φ ψ => .and (swapFormula φ) (swapFormula ψ)
  | _, .or φ ψ => .or (swapFormula φ) (swapFormula ψ)
  | _, .iInf φs => .iInf (fun k => swapFormula (φs k))
  | _, .iSup φs => .iSup (fun k => swapFormula (φs k))
  | _, .ex φ => .ex (swapFormula φ)
  | _, .all φ => .all (swapFormula φ)

private def swapStruct {sig : ExtRelSig} (M : ExtStruct sig) : ExtStruct sig where
  Carrier := M.Carrier
  nonempty := M.nonempty
  relR := M.relR
  relX := M.relY
  relY := M.relX
  extraRel := M.extraRel

private lemma swapStruct_holds {sig : ExtRelSig} (M : ExtStruct sig) :
    ∀ {n : ℕ} (φ : Lω1ωFormula sig n) (v : Fin n → M.Carrier),
      ExtFormulaHolds (swapStruct M) (swapFormula φ) v ↔ ExtFormulaHolds M φ v
  | _, .top, _ => Iff.rfl
  | _, .bot, _ => Iff.rfl
  | _, .eq _ _, _ => Iff.rfl
  | _, .relR _ _, _ => Iff.rfl
  | _, .relX _, _ => Iff.rfl
  | _, .relY _, _ => Iff.rfl
  | _, .extra _ _, _ => Iff.rfl
  | _, .not φ, v => not_congr (swapStruct_holds M φ v)
  | _, .and φ ψ, v => and_congr (swapStruct_holds M φ v) (swapStruct_holds M ψ v)
  | _, .or φ ψ, v => or_congr (swapStruct_holds M φ v) (swapStruct_holds M ψ v)
  | _, .iInf φs, v => forall_congr' fun k => swapStruct_holds M (φs k) v
  | _, .iSup φs, v => exists_congr fun k => swapStruct_holds M (φs k) v
  | _, .ex φ, v => exists_congr fun x => swapStruct_holds M φ (Fin.snoc v x)
  | _, .all φ, v => forall_congr' fun x => swapStruct_holds M φ (Fin.snoc v x)

private lemma simStep_symm {A B : SigmaStruct} (h : Lω1ωSimStep A B) : Lω1ωSimStep B A := by
  rcases h with ⟨sig, φ, hsim, M, hM, hX, hY⟩
  refine ⟨sig, swapFormula φ, ?_, swapStruct M,
    (swapStruct_holds M φ Fin.elim0).mpr hM, hY, hX⟩
  intro C D ⟨N, hN, hNX, hNY⟩ ψ
  have hN' : (swapStruct N).Models φ :=
    (swapStruct_holds (swapStruct N) φ Fin.elim0).mp hN
  exact (hsim D C ⟨swapStruct N, hN', hNY, hNX⟩ ψ).symm

private def BoundedWellOrd (D : SigmaStruct) : Prop :=
  IsWellOrder D.Carrier D.rel ∧ ∃ n : ℕ, #D.Carrier ≤ tower n

private lemma boundedWellOrd_step {D E : SigmaStruct}
    (hstep : Lω1ωSimStep D E) (hD : BoundedWellOrd D) : BoundedWellOrd E := by
  rcases hstep with ⟨sig, φ, hsim, hsr⟩
  rcases hD with ⟨hDwo, n, hDcard⟩
  have hκ : ℵ₀ ≤ tower n := aleph0_le_aleph1.trans (aleph1_le_tower n)
  exact ⟨isWellOrder_of_simRel hsim hDwo hsr, n + 1,
    (card_bound_of_simRel hsim hDwo hκ hDcard hsr).le⟩

private lemma boundedWellOrd_approx {D E : SigmaStruct} (h : Lω1ωApprox D E) :
    BoundedWellOrd D ↔ BoundedWellOrd E := by
  induction h with
  | rel x y hxy =>
    exact ⟨boundedWellOrd_step hxy, boundedWellOrd_step (simStep_symm hxy)⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma approx_refines_equiv {A B : SigmaStruct} (h : Lω1ωApprox A B) :
    Lω1ωEquiv A B := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨_, φ, hsim, hsr⟩
    exact hsim x y hsr
  | refl _ => intro _; exact Iff.rfl
  | symm _ _ _ ih => intro ψ; exact (ih ψ).symm
  | trans _ _ _ _ _ ih₁ ih₂ => intro ψ; exact (ih₁ ψ).trans (ih₂ ψ)

private lemma main_proof :
    (∀ A B : SigmaStruct, Lω1ωApprox A B → Lω1ωEquiv A B) ∧
    ∃ A B : SigmaStruct, Lω1ωEquiv A B ∧ ¬ Lω1ωApprox A B := by
  refine ⟨fun A B h => approx_refines_equiv h,
    ordStruct omega1Ord omega1Ord_pos, ordStruct bigOrd bigOrd_pos,
    omega1_equiv_bigOrd, ?_⟩
  intro happrox
  have hA : BoundedWellOrd (ordStruct omega1Ord omega1Ord_pos) := by
    refine ⟨(inferInstance : IsWellOrder omega1Ord.ToType (· < ·)), 0, ?_⟩
    simp [ordStruct, omega1Ord, tower]
  have hB : BoundedWellOrd (ordStruct bigOrd bigOrd_pos) :=
    (boundedWellOrd_approx happrox).mp hA
  rcases hB with ⟨_, n, hn⟩
  have hcard : #((ordStruct bigOrd bigOrd_pos).Carrier) = bigCard := by
    simp [ordStruct, bigOrd]
  rw [hcard] at hn
  exact (not_lt_of_ge hn) (tower_lt_bigCard n)

end MO415596Proof

theorem OMA.solution : type_of% @OMA.S_mo_415596.main :=
  MO415596Proof.main_proof
