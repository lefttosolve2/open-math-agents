import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1
import Mathlib

-- Step Erdos597.erdos_597.variants.baumgartner.R1.H2: hypothesis H2 of reduction Erdos597.erdos_597.variants.baumgartner.R1
-- Credit: @pankajarm

namespace Erdos597H2

open Set Function Ordinal Cardinal
open scoped Ordinal Cardinal

private lemma countable_Iio_omega1 (x : (ω_ 1 : Ordinal.{0}).ToType) :
    (Set.Iio x).Countable := by
  let α : Ordinal.{0} := (Ordinal.ToType.mk.symm x).1
  have hα : α < (ℵ_ 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    exact (Ordinal.ToType.mk.symm x).2
  have hcard : α.card ≤ ℵ₀ := by
    rw [Cardinal.lt_ord] at hα
    have haleph1 : Cardinal.aleph (1 : Ordinal.{0}) = Order.succ ℵ₀ := by
      rw [show (1 : Ordinal.{0}) = 0 + 1 by simp, ← Cardinal.succ_aleph, Cardinal.aleph_zero]
    rw [haleph1, Order.lt_succ_iff] at hα
    exact hα
  have hcntα : Countable α.ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
    exact hcard
  have hemb : Set.Iio x ↪ α.ToType :=
    ⟨fun y => Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y.1).1,
        Ordinal.ToType.mk.symm.strictMono y.2⟩,
     fun y₁ y₂ h => by
        have h1 := Ordinal.ToType.mk.injective h
        have h1' : (Ordinal.ToType.mk.symm y₁.1).1 = (Ordinal.ToType.mk.symm y₂.1).1 :=
          congrArg (Subtype.val : Set.Iio α → Ordinal.{0}) h1
        have h2 : Ordinal.ToType.mk.symm y₁.1 = Ordinal.ToType.mk.symm y₂.1 :=
          Subtype.ext h1'
        exact Subtype.ext (Ordinal.ToType.mk.symm.injective h2)⟩
  have hcnt : Countable (Set.Iio x) := Function.Injective.countable hemb.injective
  exact Set.to_countable _

private lemma countable_Iic_omega1 (x : (ω_ 1 : Ordinal.{0}).ToType) :
    (Set.Iic x).Countable := by
  have heq : Set.Iic x = insert x (Set.Iio x) := by
    ext y
    simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio, le_iff_eq_or_lt, eq_comm]
  rw [heq]
  exact (countable_Iio_omega1 x).insert x

private lemma uncountable_univ_omega1 :
    ¬ (Set.univ : Set (ω_ 1 : Ordinal.{0}).ToType).Countable := by
  intro hcnt
  have hcntW : Countable (ω_ 1 : Ordinal.{0}).ToType :=
    (Set.countable_univ_iff).mp hcnt
  have hle : Cardinal.mk (ω_ 1 : Ordinal.{0}).ToType ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.mpr hcntW
  rw [Cardinal.mk_toType, ← Cardinal.ord_aleph, Cardinal.card_ord] at hle
  have hlt : (ℵ₀ : Cardinal.{0}) < ℵ_ 1 := by
    rw [show (1 : Ordinal.{0}) = 0 + 1 by simp, ← Cardinal.succ_aleph, Cardinal.aleph_zero]
    exact Order.lt_succ ℵ₀
  exact not_lt_of_ge hle hlt

private lemma nonempty_diff_of_uncountable {α : Type*} {S U : Set α}
    (hS : ¬ S.Countable) (hU : U.Countable) : (S \ U).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  exact hS (hU.mono hemp)

private lemma exists_strictMono_mem_of_infinite {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {A : Set α} (hA : A.Infinite) :
    ∃ a : ℕ → α, StrictMono a ∧ ∀ n, a n ∈ A := by
  classical
  let step : ∀ n : ℕ, (∀ m < n, α) → α := fun n ih =>
    let fin : Set α := Set.range fun i : Fin n => ih i.1 i.2
    have hfin : fin.Finite := Set.finite_range _
    have hne : (A \ fin).Nonempty := (hA.diff hfin).nonempty
    WellFounded.min wellFounded_lt (A \ fin) hne
  let a : ℕ → α := WellFoundedLT.fix step
  have ha_spec : ∀ n : ℕ,
      a n ∈ A \ Set.range (fun i : Fin n => a i.1) ∧
      ∀ y ∈ A \ Set.range (fun i : Fin n => a i.1), ¬ y < a n := by
    intro n
    have heq : a n = step n (fun m _ => a m) := WellFoundedLT.fix_eq step n
    rw [heq]
    dsimp [step]
    refine ⟨WellFounded.min_mem _ _ _, fun y hy hlt => WellFounded.not_lt_min _ _ hy hlt⟩
  have ha_mem : ∀ n, a n ∈ A := fun n => (ha_spec n).1.1
  have ha_lt : ∀ m n : ℕ, m < n → a m < a n := by
    intro m n hmn
    have hne : a n ≠ a m := fun h => (ha_spec n).1.2 ⟨⟨m, hmn⟩, h.symm⟩
    have hmem_m : a n ∈ A \ Set.range (fun i : Fin m => a i.1) := by
      refine ⟨ha_mem n, ?_⟩
      rintro ⟨i, hi⟩
      exact (ha_spec n).1.2 ⟨⟨i.1, lt_trans i.2 hmn⟩, hi⟩
    have hnotlt : ¬ a n < a m := (ha_spec m).2 (a n) hmem_m
    exact lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
  exact ⟨a, ha_lt, ha_mem⟩

private lemma exists_strictMono_into_uncountable
    {B : Set (ω_ 1 : Ordinal.{0}).ToType} (hB : ¬ B.Countable) :
    ∃ e : (ω_ 1 : Ordinal.{0}).ToType → (ω_ 1 : Ordinal.{0}).ToType,
      StrictMono e ∧ ∀ x, e x ∈ B := by
  classical
  let W := (ω_ 1 : Ordinal.{0}).ToType
  let step : ∀ x : W, (∀ y < x, W) → W := fun x ih =>
    have hcnt : Countable {y : W // y < x} := (countable_Iio_omega1 x).to_subtype
    let U : Set W := ⋃ y : {y : W // y < x}, Set.Iic (ih y.1 y.2)
    have hU : U.Countable := Set.countable_iUnion fun y => countable_Iic_omega1 (ih y.1 y.2)
    Classical.choose (nonempty_diff_of_uncountable hB hU)
  let e : W → W := WellFoundedLT.fix step
  have he_spec : ∀ x : W,
      e x ∈ B ∧ e x ∉ ⋃ y : {y : W // y < x}, Set.Iic (e y.1) := by
    intro x
    have heq : e x = step x (fun y _ => e y) := WellFoundedLT.fix_eq step x
    rw [heq]
    dsimp [step]
    have hcnt : Countable {y : W // y < x} := (countable_Iio_omega1 x).to_subtype
    exact Classical.choose_spec
      (nonempty_diff_of_uncountable hB
        (Set.countable_iUnion fun (y : {y : W // y < x}) => countable_Iic_omega1 (e y.1)))
  refine ⟨e, ?_, fun x => (he_spec x).1⟩
  intro y x hyx
  have hnot : e x ∉ Set.Iic (e y) := fun h =>
    (he_spec x).2 (Set.mem_iUnion.mpr ⟨⟨y, hyx⟩, h⟩)
  exact lt_of_not_ge hnot

end Erdos597H2

theorem OMA.solution :
    OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H2 := by
  classical
  intro S
  let W := (Ordinal.omega 1 : Ordinal.{0}).ToType
  let A : Set W := {a : W | ¬ {b : W | toLex (a, b) ∈ S}.Countable}
  constructor
  · rintro ⟨f, hf⟩
    have hW_ne : (Set.univ : Set W).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact Erdos597H2.uncountable_univ_omega1 (by rw [hemp]; exact Set.countable_empty)
    obtain ⟨w0, _⟩ := hW_ne
    have hfiber : ∀ n : ℕ, ∃ a : W,
        ¬ ({x : W | (ofLex (f (toLex (n, x)))).1 = a}).Countable := by
      intro n
      let hi : W := (ofLex (f (toLex (n + 1, w0)))).1
      by_contra hsmall
      push_neg at hsmall
      apply Erdos597H2.uncountable_univ_omega1
      have hsub : (Set.univ : Set W) ⊆
          ⋃ a ∈ Set.Iic hi, {x : W | (ofLex (f (toLex (n, x)))).1 = a} := by
        intro x _
        refine Set.mem_biUnion ?_ rfl
        have hlt : toLex (n, x) < toLex (n + 1, w0) :=
          Prod.Lex.lt_iff.mpr (Or.inl (Nat.lt_succ_self n))
        have hflt : f (toLex (n, x)) < f (toLex (n + 1, w0)) := f.strictMono hlt
        rcases Prod.Lex.lt_iff.mp hflt with h1 | ⟨h1, _⟩
        · exact h1.le
        · exact h1.le
      exact ((Erdos597H2.countable_Iic_omega1 hi).biUnion fun a _ => hsmall a).mono hsub
    choose a ha using hfiber
    have ha_mem : ∀ n : ℕ, a n ∈ A := by
      intro n hcnt
      apply ha n
      let F : Set W := {x : W | (ofLex (f (toLex (n, x)))).1 = a n}
      let B : Set W := {b : W | toLex (a n, b) ∈ S}
      have hcntB : Countable B := hcnt.to_subtype
      let φ : F → B := fun x =>
        ⟨(ofLex (f (toLex (n, x.1)))).2, by
          have hpair : toLex (a n, (ofLex (f (toLex (n, x.1)))).2) = f (toLex (n, x.1)) := by
            have h1 : (ofLex (f (toLex (n, x.1)))).1 = a n := x.2
            rw [← h1]
            simp
          change toLex (a n, (ofLex (f (toLex (n, x.1)))).2) ∈ S
          rw [hpair]
          exact hf _⟩
      have hφ_inj : Function.Injective φ := by
        intro x₁ x₂ h
        have h2 : (ofLex (f (toLex (n, x₁.1)))).2 = (ofLex (f (toLex (n, x₂.1)))).2 :=
          congrArg Subtype.val h
        have h1 : (ofLex (f (toLex (n, x₁.1)))).1 = (ofLex (f (toLex (n, x₂.1)))).1 :=
          x₁.2.trans x₂.2.symm
        have hfeq : f (toLex (n, x₁.1)) = f (toLex (n, x₂.1)) :=
          ofLex.injective (Prod.ext h1 h2)
        have hzeq : toLex (n, x₁.1) = toLex (n, x₂.1) := f.injective hfeq
        exact Subtype.ext (congrArg Prod.snd (toLex.injective hzeq))
      have hcntF : Countable F := Function.Injective.countable hφ_inj
      exact Set.to_countable F
    have ha_inj : Function.Injective a := by
      have hlt_ne : ∀ m n : ℕ, m < n → a m ≠ a n := by
        intro m n hmn heq
        have hFn_ne : ({x : W | (ofLex (f (toLex (n, x)))).1 = a n}).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact ha n (by rw [hemp]; exact Set.countable_empty)
        obtain ⟨x, hx⟩ := hFn_ne
        let b0 : W := (ofLex (f (toLex (n, x)))).2
        let Fm : Set W := {y : W | (ofLex (f (toLex (m, y)))).1 = a m}
        let G : Set W := (fun y => (ofLex (f (toLex (m, y)))).2) '' Fm
        have hG_unc : ¬ G.Countable := by
          intro hGcnt
          apply ha m
          have hcntG : Countable G := hGcnt.to_subtype
          let ψ : Fm → G := fun y =>
            ⟨(ofLex (f (toLex (m, y.1)))).2, ⟨y.1, y.2, rfl⟩⟩
          have hψ_inj : Function.Injective ψ := by
            intro y₁ y₂ h
            have h2 : (ofLex (f (toLex (m, y₁.1)))).2 = (ofLex (f (toLex (m, y₂.1)))).2 :=
              congrArg Subtype.val h
            have h1 : (ofLex (f (toLex (m, y₁.1)))).1 = (ofLex (f (toLex (m, y₂.1)))).1 :=
              y₁.2.trans y₂.2.symm
            have hfeq : f (toLex (m, y₁.1)) = f (toLex (m, y₂.1)) :=
              ofLex.injective (Prod.ext h1 h2)
            exact Subtype.ext (congrArg Prod.snd (toLex.injective (f.injective hfeq)))
          have hcntFm : Countable Fm := Function.Injective.countable hψ_inj
          exact Set.to_countable Fm
        obtain ⟨b, ⟨y, hy, rfl⟩, hb_not⟩ :=
          Erdos597H2.nonempty_diff_of_uncountable hG_unc (Erdos597H2.countable_Iic_omega1 b0)
        have hb_gt : b0 < (ofLex (f (toLex (m, y)))).2 := lt_of_not_ge hb_not
        have hlt_z : toLex (m, y) < toLex (n, x) := Prod.Lex.lt_iff.mpr (Or.inl hmn)
        have hflt : f (toLex (m, y)) < f (toLex (n, x)) := f.strictMono hlt_z
        rcases Prod.Lex.lt_iff.mp hflt with h1 | ⟨_, h2⟩
        · have h1' : a m < a n := by
            have hym : (ofLex (f (toLex (m, y)))).1 = a m := hy
            have hxn : (ofLex (f (toLex (n, x)))).1 = a n := hx
            rwa [hym, hxn] at h1
          rw [heq] at h1'
          exact lt_irrefl _ h1'
        · exact lt_asymm hb_gt h2
      intro m n hmn
      rcases lt_trichotomy m n with h | rfl | h
      · exact absurd hmn (hlt_ne m n h)
      · rfl
      · exact absurd hmn.symm (hlt_ne n m h)
    exact Set.infinite_of_injective_forall_mem ha_inj ha_mem
  · intro hA
    obtain ⟨a, ha_mono, ha_mem⟩ := Erdos597H2.exists_strictMono_mem_of_infinite hA
    have he_ex : ∀ n : ℕ, ∃ e : W → W, StrictMono e ∧ ∀ x, toLex (a n, e x) ∈ S :=
      fun n => Erdos597H2.exists_strictMono_into_uncountable (ha_mem n)
    choose e he_mono he_mem using he_ex
    let g : ℕ ×ₗ W → W ×ₗ W := fun z => toLex (a (ofLex z).1, e (ofLex z).1 (ofLex z).2)
    have hg_mono : StrictMono g := by
      intro z₁ z₂ hlt
      dsimp [g]
      rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.lt_iff.mpr (Or.inl (ha_mono h1))
      · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨?_, ?_⟩)
        · simp [h1]
        · simp only [ofLex_toLex]
          rw [← h1]
          exact he_mono (ofLex z₁).1 h2
    exact ⟨OrderEmbedding.ofStrictMono g hg_mono, fun z => he_mem (ofLex z).1 (ofLex z).2⟩
