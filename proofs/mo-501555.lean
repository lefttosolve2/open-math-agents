import OMAStatements.S_mo_501555
import Mathlib

namespace OMA.MO501555
open Cardinal Ordinal OMA.S_mo_501555

noncomputable abbrev κ : Cardinal.{0} := Order.succ (2 ^ ℵ₀ : Cardinal.{0})

lemma aleph0_le_two_pow : ℵ₀ ≤ (2 ^ ℵ₀ : Cardinal.{0}) :=
  (Cardinal.cantor ℵ₀).le

lemma aleph0_lt_κ : ℵ₀ < κ :=
  lt_of_le_of_lt aleph0_le_two_pow (Order.lt_succ _)

lemma mk_T : #(Set.Iio κ.ord) = Cardinal.lift.{1} κ := by
  rw [Cardinal.mk_Iio_ordinal, card_ord]

lemma hasFamily_κ : HasFamily κ.ord := by
  have hT : ℵ₀ ≤ #(Set.Iio κ.ord) := by
    rw [mk_T, ← Cardinal.lift_aleph0.{1,0}, Cardinal.lift_le]; exact aleph0_lt_κ.le
  have hTT : #(Set.Iio κ.ord × Set.Iio κ.ord) = #(Set.Iio κ.ord) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hT]
  obtain ⟨e⟩ := Cardinal.eq.1 hTT
  refine ⟨fun i => Set.range (fun t : Set.Iio κ.ord => ((e (i, t) : Set.Iio κ.ord) : Ordinal)),
    fun i => ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (e (i, t)).2
  · intro β hβ
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective
        (fun t : Set.Iio κ.ord => (⟨((e (i, t) : Set.Iio κ.ord) : Ordinal), hcon _ ⟨t, rfl⟩⟩ :
          Set.Iio β)) := by
      intro t s hts
      have h' := congrArg Subtype.val hts
      have := e.injective (Subtype.ext h')
      simpa using this
    have h1 := Cardinal.mk_le_of_injective hinj
    rw [mk_T, Cardinal.mk_Iio_ordinal, Cardinal.lift_le] at h1
    have h2 : β.card < κ := Cardinal.lt_ord.1 hβ
    exact absurd h1 (not_le.2 h2)
  · intro i j hij
    refine ⟨0, ?_, ?_⟩
    · rw [Cardinal.ord_pos]
      exact lt_of_lt_of_le Cardinal.aleph0_pos aleph0_lt_κ.le
    · rintro x ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
      have := e.injective (Subtype.ext hs)
      simp only [Prod.mk.injEq] at this
      exact absurd this.1 (ne_of_gt hij)

lemma key (α : Ordinal.{0}) (_hα : Order.IsSuccLimit α) (hF : HasFamily α)
    (hc : α.cof ≤ ℵ₀) : κ ≤ α.card := by
  obtain ⟨X, hXc, hXb⟩ := hF
  obtain ⟨ι, f, hf, hι⟩ := Ordinal.exists_lsub_cof α
  have hfα : ∀ k, f k < α := fun k => hf ▸ Ordinal.lt_lsub f k
  have hg : ∀ i k, ∃ γ, γ ∈ X i ∧ f k ≤ γ := fun i k => by
    obtain ⟨γ, hγ, hle⟩ := (hXc i).2 (f k) (hfα k)
    exact ⟨γ, hγ, hle⟩
  choose g hgX hgf using hg
  have hgα : ∀ i k, g i k < α := fun i k => (hXc i).1 (hgX i k)
  let G : Set.Iio κ.ord → (ι → Set.Iio α) := fun i k => ⟨g i k, hgα i k⟩
  have hGinj : Function.Injective G := by
    intro i j hij
    by_contra hne
    have key2 : ∀ a b, a < b → G a = G b → False := by
      intro a b hab hGab
      obtain ⟨β, hβ, hsub⟩ := hXb a b hab
      rw [← hf] at hβ
      obtain ⟨k, hk⟩ := Ordinal.lt_lsub_iff.1 hβ
      have he : g a k = g b k := by
        exact congrArg Subtype.val (congrFun hGab k)
      have hmem : g a k ∈ X a ∩ X b := ⟨hgX a k, he ▸ hgX b k⟩
      have hlt : g a k < β := hsub hmem
      exact absurd (hk.trans (hgf a k)) (not_le.2 hlt)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key2 i j h hij
    · exact key2 j i h hij.symm
  have h1 := Cardinal.mk_le_of_injective hGinj
  rw [mk_T, Cardinal.mk_arrow, Cardinal.mk_Iio_ordinal, Cardinal.lift_uzero,
    ← Cardinal.lift_power, Cardinal.lift_le] at h1
  by_contra hlt
  push Not at hlt
  have hle : α.card ≤ 2 ^ ℵ₀ := Order.lt_succ_iff.1 hlt
  have h3 : α.card ^ #ι ≤ 2 ^ ℵ₀ := by
    calc α.card ^ #ι ≤ (2 ^ ℵ₀ : Cardinal.{0}) ^ #ι := Cardinal.power_le_power_right hle
      _ ≤ (2 ^ ℵ₀ : Cardinal.{0}) ^ ℵ₀ :=
          Cardinal.power_le_power_left (by simp [Cardinal.continuum_ne_zero]) (hι ▸ hc)
      _ = 2 ^ ℵ₀ := by
          rw [Cardinal.two_power_aleph0, Cardinal.continuum_power_aleph0]
  exact absurd (h1.trans h3) (not_le.2 (Order.lt_succ _))

end OMA.MO501555

open OMA.MO501555 in
theorem OMA.solution : type_of% @OMA.S_mo_501555.main := by
  classical
  set S := {β : Ordinal.{0} | Order.IsSuccLimit β ∧ OMA.S_mo_501555.HasFamily β} with hS
  have hne : S.Nonempty := ⟨κ.ord, Cardinal.isSuccLimit_ord aleph0_lt_κ.le, hasFamily_κ⟩
  have hmem : sInf S ∈ S := csInf_mem hne
  refine ⟨sInf S, ⟨hmem, fun b hb => csInf_le' hb⟩, ?_⟩
  by_contra hc
  push Not at hc
  have hk := key (sInf S) hmem.1 hmem.2 hc
  have h1 : κ.ord ≤ sInf S := Cardinal.ord_le.2 hk
  have h2 : sInf S ≤ κ.ord :=
    csInf_le' (show κ.ord ∈ S from ⟨Cardinal.isSuccLimit_ord aleph0_lt_κ.le, hasFamily_κ⟩)
  have heq : sInf S = κ.ord := le_antisymm h2 h1
  have hreg : κ.ord.cof = κ := (Cardinal.isRegular_succ aleph0_le_two_pow).cof_ord
  rw [heq, hreg] at hc
  exact absurd hc (not_le.2 aleph0_lt_κ)
