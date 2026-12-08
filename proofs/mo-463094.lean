import OMAStatements.S_mo_463094

open OMA.S_mo_463094
open Set Ordinal Cardinal

namespace OMA.P_mo_463094

theorem emb_exists (a : Ordinal.{0}) (ha : a < Ordinal.omega 2) :
    Nonempty (Iio a ↪ Iio (Ordinal.omega 1 : Ordinal.{0})) := by
  apply (Cardinal.le_def _ _).mp
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le,
    Ordinal.card_omega]
  have h := Cardinal.lt_omega_iff_card_lt.mp ha
  rw [← one_add_one_eq_two, ← Cardinal.succ_aleph, Order.lt_succ_iff] at h
  exact h

theorem countable_Iio' (a : Ordinal.{0}) (ha : a < Ordinal.omega 1) :
    (Iio a).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_Iio_ordinal,
    Cardinal.lift_lt_aleph_one]
  exact Cardinal.lt_omega_iff_card_lt.mp ha

end OMA.P_mo_463094

open OMA.P_mo_463094

theorem OMA.solution : type_of% @OMA.S_mo_463094.main := by
  classical
  let e : ∀ a : Ordinal.{0}, a < Ordinal.omega 2 →
      Iio a ↪ Iio (Ordinal.omega 1 : Ordinal.{0}) :=
    fun a ha => Classical.choice (emb_exists a ha)
  let F : ∀ a : Ordinal.{0}, (∀ b : Ordinal.{0}, b < a → Ordinal.{0} → Ordinal.{0}) →
      Ordinal.{0} → Ordinal.{0} :=
    fun a f c => if ha : a < Ordinal.omega 2 then
      ⨆ i : {b : Iio a // (e a ha b).val < c}, f i.val.val i.val.property c + 1
    else 0
  let g : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} := wellFounded_lt.fix F
  have geq (a : Ordinal.{0}) : g a = F a (fun b _ => g b) := by
    exact wellFounded_lt.fix_eq F a
  have cnt (a c : Ordinal.{0}) (ha : a < Ordinal.omega 2) (hc : c < Ordinal.omega 1) :
      Countable {b : Iio a // (e a ha b).val < c} := by
    letI : Countable (Iio c) := countable_Iio' c hc
    apply Function.Injective.countable (f := fun i : {b : Iio a // (e a ha b).val < c} =>
      (⟨(e a ha i.val).val, i.property⟩ : Iio c))
    intro i j h
    apply Subtype.ext
    apply (e a ha).injective
    exact Subtype.ext (congrArg (fun x : Iio c => x.val) h)
  have bound (a : Ordinal.{0}) : a < Ordinal.omega 2 →
      ∀ c, c < Ordinal.omega 1 → g a c < Ordinal.omega 1 := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha c hc
      rw [geq]
      simp only [F, dif_pos ha]
      letI := cnt a c ha hc
      apply Ordinal.iSup_lt_omega_one
      intro i
      exact (Cardinal.isSuccLimit_omega 1).add_one_lt
        (ih i.val.val i.val.property (i.val.property.trans ha) c hc)
  refine ⟨g, bound, ?_⟩
  intro b a hb ha
  apply (countable_Iio' ((e a ha ⟨b, hb⟩).val + 1)
    ((Cardinal.isSuccLimit_omega 1).add_one_lt (e a ha ⟨b, hb⟩).property)).mono
  intro c hc
  by_contra! hn
  have hlt : (e a ha ⟨b, hb⟩).val < c :=
    (lt_add_one _).trans_le (not_lt.mp hn)
  letI := cnt a c ha hc.1
  have hle : g b c + 1 ≤ g a c := by
    rw [geq a]
    simp only [F, dif_pos ha]
    exact Ordinal.le_iSup (fun i : {b : Iio a // (e a ha b).val < c} =>
      g i.val.val c + 1) ⟨⟨b, hb⟩, hlt⟩
  exact hc.2 ((lt_add_one _).trans_le hle)
