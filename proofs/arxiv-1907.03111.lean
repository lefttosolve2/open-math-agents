import OMAStatements.S_arxiv_1907_03111
import Mathlib

-- Proof of pending statement arxiv-1907.03111 (pull request 143116), verified faithful against
-- Jorg Brendle, The higher Cichon diagram in the degenerate case, Proposition 12, Section 4.

open OMA.S_arxiv_1907_03111 Cardinal Set
open scoped Cardinal

universe u

namespace Arxiv190703111Proof

lemma card_idx (c : Cardinal.{u}) : #(Idx c) = c := by
  unfold Idx
  rw [← Ordinal.card_type ((· < ·) : c.ord.ToType → c.ord.ToType → Prop),
      Ordinal.type_toType, Cardinal.card_ord]

lemma card_Iio_lt (c : Cardinal.{u}) (b : Idx c) : #(Set.Iio b) < c := by
  let r : Idx c → Idx c → Prop := (· < ·)
  let o : Ordinal.{u} := Ordinal.typein r b
  have ho_lt : o < c.ord := by
    have h := Ordinal.typein_lt_type r b
    rwa [Ordinal.type_toType] at h
  have ho_card_lt : o.card < c := by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (Cardinal.ord_le.mpr hge) ho_lt
  have htx_lt : ∀ x : Set.Iio b, Ordinal.typein r x.1 < o := by
    intro x
    have hx_lt_type := Ordinal.typein_lt_type r x.1
    have hb_lt_type := Ordinal.typein_lt_type r b
    have hlt : Ordinal.enum r ⟨Ordinal.typein r x.1, hx_lt_type⟩ <
        Ordinal.enum r ⟨o, hb_lt_type⟩ := by
      rw [Ordinal.enum_typein, Ordinal.enum_typein]
      exact x.2
    exact (Ordinal.enum r).map_rel_iff.mp hlt
  let f : Set.Iio b → o.ToType := fun x =>
    Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop)
      ⟨Ordinal.typein r x.1, by rw [Ordinal.type_toType]; exact htx_lt x⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 := (Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop)).injective hxy
    have h2 : Ordinal.typein r x.1 = Ordinal.typein r y.1 := congrArg Subtype.val h1
    apply Subtype.ext
    rw [← Ordinal.enum_typein r x.1, ← Ordinal.enum_typein r y.1]
    congr 1
    exact Subtype.ext h2
  have hle : #(Set.Iio b) ≤ o.card := by
    calc #(Set.Iio b) ≤ #(o.ToType) := Cardinal.mk_le_of_injective hf_inj
      _ = (Ordinal.type ((· < ·) : o.ToType → o.ToType → Prop)).card := (Ordinal.card_type _).symm
      _ = o.card := by rw [Ordinal.type_toType]
  exact lt_of_le_of_lt hle ho_card_lt

lemma exists_gt_idx {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (x : Idx c) : ∃ y : Idx c, x < y := by
  by_contra h
  push Not at h
  have hsub : (Set.univ : Set (Idx c)) = Set.Iio x ∪ {x} := by
    ext y
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, true_iff]
    exact lt_or_eq_of_le (h y)
  have hcard : #(Idx c) ≤ #(Set.Iio x) + 1 := by
    calc #(Idx c) = #(Set.univ : Set (Idx c)) := (Cardinal.mk_univ).symm
      _ = #((Set.Iio x ∪ ({x} : Set (Idx c))) : Set (Idx c)) := by rw [hsub]
      _ ≤ #(Set.Iio x) + #({x} : Set (Idx c)) := Cardinal.mk_union_le _ _
      _ = #(Set.Iio x) + 1 := by simp
  rw [card_idx] at hcard
  have hlt : #(Set.Iio x) < c := card_Iio_lt c x
  have hlt1 : #(Set.Iio x) + 1 < c := by
    by_cases hfin : #(Set.Iio x) < ℵ₀
    · exact lt_of_lt_of_le (Cardinal.add_lt_aleph0 hfin Cardinal.one_lt_aleph0) hc
    · push Not at hfin
      rw [Cardinal.add_eq_left hfin (Cardinal.one_le_aleph0.trans hfin)]
      exact hlt
  exact not_lt_of_ge hcard hlt1

lemma dominatingNumber_le_of_imp {κ lam : Cardinal.{u}}
    {r₁ r₂ : Maps κ lam → Maps κ lam → Prop}
    (hrefl : ∀ f, r₁ f f) (himp : ∀ f g, r₁ f g → r₂ f g) :
    dominatingNumber r₂ ≤ dominatingNumber r₁ := by
  unfold dominatingNumber
  refine csInf_le_csInf (OrderBot.bddBelow _) ?_ ?_
  · exact ⟨#(Maps κ lam), Set.univ, Cardinal.mk_univ, fun f => ⟨f, Set.mem_univ f, hrefl f⟩⟩
  · rintro c ⟨F, rfl, hF⟩
    exact ⟨F, rfl, fun f => let ⟨g, hg, hfg⟩ := hF f; ⟨g, hg, himp f g hfg⟩⟩

lemma lam_lt_card_of_tail_dominating {κ lam : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκlam : κ ≤ lam)
    {F : Set (Maps κ lam)} (hF : ∀ f, ∃ g ∈ F, tailLE f g) :
    lam < #F := by
  classical
  have hlam_inf : ℵ₀ ≤ lam := hκ.trans hκlam
  have hne_κ : Nonempty (Idx κ) := by
    rw [← Cardinal.mk_ne_zero_iff, card_idx]
    exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hκ)
  have hpair_card : #(Idx lam × Idx lam) = #(Idx lam) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, card_idx, Cardinal.mul_eq_self hlam_inf]
  obtain ⟨φ⟩ := Cardinal.eq.mp hpair_card
  by_contra hle
  push Not at hle
  have hinj_ex : Nonempty (F ↪ Idx lam) := by
    rw [← Cardinal.le_def, card_idx]
    exact hle
  obtain ⟨ι⟩ := hinj_ex
  choose succ_k hsucc_k using fun x : Idx κ => exists_gt_idx hκ x
  let f : Maps κ lam := fun x =>
    if h : ∃ g : F, ι g = (φ.symm x).1 then
      succ_k (h.choose.1 x)
    else
      Classical.arbitrary (Idx κ)
  obtain ⟨g, hgF, b, hb⟩ := hF f
  let g' : F := ⟨g, hgF⟩
  have hex_ge : ∃ β : Idx lam, b ≤ φ (ι g', β) := by
    by_contra hall
    push Not at hall
    let emb : Idx lam ↪ Set.Iio b :=
      { toFun := fun β => ⟨φ (ι g', β), hall β⟩
        inj' := fun β₁ β₂ heq => by
          have h1 : φ (ι g', β₁) = φ (ι g', β₂) := congrArg Subtype.val heq
          have h2 := φ.injective h1
          exact congrArg Prod.snd h2 }
    have hcard_le : lam ≤ #(Set.Iio b) :=
      calc lam = #(Idx lam) := (card_idx lam).symm
        _ ≤ #(Set.Iio b) := Cardinal.mk_le_of_injective emb.injective
    exact not_lt_of_ge hcard_le (card_Iio_lt lam b)
  obtain ⟨β, hβ⟩ := hex_ge
  let x : Idx lam := φ (ι g', β)
  have hle_gx : f x ≤ g x := hb x hβ
  have hex_g : ∃ h : F, ι h = (φ.symm x).1 := ⟨g', by simp [x]⟩
  have hchoose_eq : hex_g.choose = g' := ι.injective (by simp [x, hex_g.choose_spec])
  have hfx : f x = succ_k (g x) := by
    dsimp only [f]
    rw [dif_pos hex_g, hchoose_eq]
  rw [hfx] at hle_gx
  exact not_lt_of_ge hle_gx (hsucc_k (g x))

lemma dominatingNumber_le_tailLE {κ lam : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκlam : κ ≤ lam) :
    dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤
      dominatingNumber (tailLE (κ := κ) (lam := lam)) := by
  have hlam_inf : ℵ₀ ≤ lam := hκ.trans hκlam
  have hpair_card : #(Idx lam × Idx lam) = #(Idx lam) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, card_idx, Cardinal.mul_eq_self hlam_inf]
  obtain ⟨φ⟩ := Cardinal.eq.mp hpair_card
  have htail_ne : {c | ∃ F : Set (Maps κ lam), #F = c ∧ ∀ f, ∃ g ∈ F, tailLE f g}.Nonempty :=
    ⟨#(Maps κ lam), Set.univ, Cardinal.mk_univ, fun f => ⟨f, Set.mem_univ f, by
      have hne : Nonempty (Idx lam) := by
        rw [← Cardinal.mk_ne_zero_iff, card_idx]
        exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hlam_inf)
      exact ⟨Classical.arbitrary _, fun _ _ => le_rfl⟩⟩⟩
  have hmem := csInf_mem htail_ne
  obtain ⟨F, hFcard, hFdom⟩ := hmem
  have hlam_lt : lam < #F := lam_lt_card_of_tail_dominating hκ hκlam hFdom
  let shift : F × Idx lam → Maps κ lam := fun p β => p.1.1 (φ (p.2, β))
  let F' : Set (Maps κ lam) := Set.range shift
  have hF'_dom : ∀ f : Maps κ lam, ∃ g ∈ F', f ≤ g := by
    intro f
    let ftilde : Maps κ lam := fun x => f (φ.symm x).2
    obtain ⟨g, hgF, b, hb⟩ := hFdom ftilde
    have hex_α : ∃ α : Idx lam, ∀ x : Idx lam, x < b → (φ.symm x).1 ≠ α := by
      let S : Set (Idx lam) := Set.range (fun x : Set.Iio b => (φ.symm x.1).1)
      have hScard : #S < lam := lt_of_le_of_lt Cardinal.mk_range_le (card_Iio_lt lam b)
      have hne_univ : S ≠ Set.univ := by
        intro huniv
        rw [huniv, Cardinal.mk_univ, card_idx] at hScard
        exact lt_irrefl _ hScard
      have hsub : ∃ α : Idx lam, α ∉ S := by
        by_contra hall; push Not at hall
        apply hne_univ; ext α; simp [hall α]
      obtain ⟨α, hα⟩ := hsub
      refine ⟨α, fun x hxb heq => hα ⟨⟨x, hxb⟩, heq⟩⟩
    obtain ⟨α, hα⟩ := hex_α
    refine ⟨shift (⟨g, hgF⟩, α), ⟨(⟨g, hgF⟩, α), rfl⟩, fun β => ?_⟩
    have hge_b : b ≤ φ (α, β) := by
      by_contra hlt
      push Not at hlt
      exact hα (φ (α, β)) hlt (by simp)
    have h1 := hb (φ (α, β)) hge_b
    simpa [ftilde, shift] using h1
  have hF'_card : #F' ≤ #F := by
    calc #F' ≤ #(F × Idx lam) := Cardinal.mk_range_le
      _ = #F * lam := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, card_idx]
      _ = #F := Cardinal.mul_eq_left (hlam_inf.trans hlam_lt.le) hlam_lt.le
          (ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hlam_inf))
  have hle_dom : dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤ #F' :=
    csInf_le (OrderBot.bddBelow _) ⟨F', rfl, hF'_dom⟩
  calc dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤ #F' := hle_dom
    _ ≤ #F := hF'_card
    _ = dominatingNumber (tailLE (κ := κ) (lam := lam)) := hFcard

lemma smallLE_imp_tailLE {κ lam : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκcof : κ ≤ lam.ord.cof)
    {f g : Maps κ lam} (hsmall : smallLE f g) : tailLE f g := by
  let S : Set (Idx lam) := {a | g a < f a}
  have hScard : #S < lam.ord.cof := lt_of_lt_of_le hsmall hκcof
  let o : Ordinal.{u} := ⨆ a : S, Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) a.1
  have ho_lt_ord : o < lam.ord := by
    refine Ordinal.iSup_lt_of_lt_cof hScard fun a => ?_
    have h := Ordinal.typein_lt_type ((· < ·) : Idx lam → Idx lam → Prop) a.1
    rwa [Ordinal.type_toType] at h
  have ho_lt_type : o < Ordinal.type ((· < ·) : Idx lam → Idx lam → Prop) := by
    rwa [Ordinal.type_toType]
  have hlam_inf : ℵ₀ ≤ lam := by
    have h1 : lam.ord.cof ≤ lam := by
      calc lam.ord.cof ≤ lam.ord.card := Ordinal.cof_le_card lam.ord
        _ = lam := Cardinal.card_ord lam
    exact hκ.trans (hκcof.trans h1)
  let b₀ : Idx lam := Ordinal.enum ((· < ·) : Idx lam → Idx lam → Prop) ⟨o, ho_lt_type⟩
  obtain ⟨b, hb₀_lt_b⟩ := exists_gt_idx hlam_inf b₀
  refine ⟨b, fun a hab => ?_⟩
  by_contra hlt
  push Not at hlt
  have haS : a ∈ S := hlt
  have hta_le : Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) a ≤ o :=
    Ordinal.le_iSup (fun x : S => Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) x.1) ⟨a, haS⟩
  have hb₀_lt_a : b₀ < a := lt_of_lt_of_le hb₀_lt_b hab
  have ha_lt_type : Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) a <
      Ordinal.type ((· < ·) : Idx lam → Idx lam → Prop) :=
    Ordinal.typein_lt_type ((· < ·) : Idx lam → Idx lam → Prop) a
  have ha_eq : Ordinal.enum ((· < ·) : Idx lam → Idx lam → Prop)
      ⟨Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) a, ha_lt_type⟩ = a :=
    Ordinal.enum_typein ((· < ·) : Idx lam → Idx lam → Prop) a
  rw [← ha_eq] at hb₀_lt_a
  have hlt_sub : (⟨o, ho_lt_type⟩ : Set.Iio (Ordinal.type ((· < ·) : Idx lam → Idx lam → Prop))) <
      ⟨Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) a, ha_lt_type⟩ :=
    (Ordinal.enum ((· < ·) : Idx lam → Idx lam → Prop)).map_rel_iff.mp hb₀_lt_a
  exact not_lt_of_ge hta_le hlt_sub

end Arxiv190703111Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03111.main := by
  intro κ lam hreg hκlam
  have hκ : ℵ₀ ≤ κ := hreg.aleph0_le
  have hlam_inf : ℵ₀ ≤ lam := hκ.trans hκlam
  have hne_lam : Nonempty (Idx lam) := by
    rw [← Cardinal.mk_ne_zero_iff, Arxiv190703111Proof.card_idx]
    exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hlam_inf)
  have h1 : dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) =
      dominatingNumber (tailLE (κ := κ) (lam := lam)) := by
    apply le_antisymm
    · exact Arxiv190703111Proof.dominatingNumber_le_tailLE hκ hκlam
    · exact Arxiv190703111Proof.dominatingNumber_le_of_imp (fun _ => le_rfl)
        (fun f g hfg => ⟨Classical.arbitrary _, fun a _ => hfg a⟩)
  refine ⟨h1, fun hκcof => ?_⟩
  apply le_antisymm
  · rw [← h1]
    refine Arxiv190703111Proof.dominatingNumber_le_of_imp (fun _ => le_rfl) (fun f g hfg => ?_)
    unfold smallLE
    have hemp : {a : Idx lam | g a < f a} = ∅ := by
      ext a; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hfg a
    rw [hemp]; simp only [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos hκ
  · exact Arxiv190703111Proof.dominatingNumber_le_of_imp
      (fun f => by
        unfold smallLE
        have hemp : {a : Idx lam | f a < f a} = ∅ := by ext a; simp
        rw [hemp]; simp only [Cardinal.mk_eq_zero]
        exact lt_of_lt_of_le Cardinal.aleph0_pos hκ)
      (fun _ _ h => Arxiv190703111Proof.smallLE_imp_tailLE hκ hκcof h)
