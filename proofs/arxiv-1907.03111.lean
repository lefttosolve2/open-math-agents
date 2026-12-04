import OMAStatements.S_arxiv_1907_03111

open Cardinal Set
open scoped Cardinal
open OMA.S_arxiv_1907_03111

universe u

namespace OMA.X_arxiv_1907_03111

theorem mono {κ lam : Cardinal.{u}} (r r' : Maps κ lam → Maps κ lam → Prop) (hrefl : ∀ f, r f f)
    (h : ∀ f g, r f g → r' f g) : dominatingNumber r' ≤ dominatingNumber r := by
  apply csInf_le_csInf'
  · exact ⟨_, Set.univ, rfl, fun f => ⟨f, Set.mem_univ _, hrefl f⟩⟩
  · rintro c ⟨F, hF, hd⟩
    exact ⟨F, hF, fun f => by obtain ⟨g, hg, h'⟩ := hd f; exact ⟨g, hg, h _ _ h'⟩⟩

theorem unbounded {c : Cardinal.{u}} (S : Set (Idx c)) (hS : #S = c) (q : Idx c) :
    ∃ x ∈ S, q ≤ x := by
  by_contra hne
  push_neg at hne
  have : S ⊆ Iio q := fun x hx => hne x hx
  have h1 := Cardinal.mk_le_mk_of_subset this
  have h2 := Cardinal.mk_Iio_toType_ord_lt q
  rw [hS] at h1
  exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

theorem exists_pi {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) :
    ∃ π : Idx c → Idx c, ∀ y q, ∃ x, q ≤ x ∧ π x = y := by
  have hcard : #(Idx c × Idx c) = #(Idx c) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_ord_toType, Cardinal.mul_eq_self hc]
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  refine ⟨fun x => (e.symm x).2, fun y q => ?_⟩
  have hS : #(Set.range fun z : Idx c => e (z, y)) = c := by
    rw [Cardinal.mk_range_eq _ (fun a b h => by simpa using h), Cardinal.mk_ord_toType]
  obtain ⟨x, ⟨z, rfl⟩, hx⟩ := unbounded _ hS q
  exact ⟨_, hx, by simp⟩


theorem exists_gt' {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (x : Idx κ) : ∃ y : Idx κ, x < y := by
  have : NoMaxOrder (Idx κ) := Ordinal.toType_noMax_of_succ_lt
    (fun a ha => (Cardinal.isSuccLimit_ord hκ).succ_lt ha)
  exact exists_gt x

theorem le_card_of_tail {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hlam : ℵ₀ ≤ lam)
    (F : Set (Maps κ lam)) (hF : ∀ f, ∃ g ∈ F, tailLE f g) : lam ≤ #F := by
  by_contra hlt
  push_neg at hlt
  have hne : Nonempty (Idx κ) := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (lt_of_lt_of_le Cardinal.aleph0_pos hκ).ne'
  obtain ⟨g0, hg0, -⟩ := hF (fun _ => Classical.arbitrary _)
  have : Nonempty F := ⟨⟨g0, hg0⟩⟩
  have hle : #F ≤ #(Idx lam) := by rw [Cardinal.mk_ord_toType]; exact hlt.le
  obtain ⟨ι⟩ := hle
  obtain ⟨π, hπ⟩ := exists_pi hlam
  let σ : Idx lam → F := Function.invFun ι
  let f : Maps κ lam := fun a => Classical.choose (exists_gt' hκ ((σ (π a)).1 a))
  obtain ⟨g, hg, b, hb⟩ := hF f
  obtain ⟨a, hab, hpa⟩ := hπ (ι ⟨g, hg⟩) b
  have hσ : σ (π a) = ⟨g, hg⟩ := by
    rw [hpa]; exact Function.leftInverse_invFun ι.injective _
  have h1 : (σ (π a)).1 a < f a := Classical.choose_spec (exists_gt' hκ ((σ (π a)).1 a))
  rw [hσ] at h1
  exact absurd (hb a hab) (not_le.2 h1)

theorem everywhere_le_tail {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hlam : ℵ₀ ≤ lam) :
    dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤ dominatingNumber (tailLE (κ := κ) (lam := lam)) := by
  have hneL : Nonempty (Idx lam) := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (lt_of_lt_of_le Cardinal.aleph0_pos hlam).ne'
  have hne : ({c | ∃ F : Set (Maps κ lam), #F = c ∧ ∀ f, ∃ g ∈ F, tailLE f g}).Nonempty :=
    ⟨_, Set.univ, rfl, fun f => ⟨f, Set.mem_univ _, ⟨Classical.arbitrary _, fun _ _ => le_rfl⟩⟩⟩
  obtain ⟨F0, hF0c, hF0⟩ := csInf_mem hne
  have hlamF : lam ≤ #F0 := le_card_of_tail hκ hlam F0 hF0
  obtain ⟨π, hπ⟩ := exists_pi hlam
  choose s hs using hπ
  let E : Set (Maps κ lam) := Set.range (fun p : F0 × Idx lam => fun a => p.1.1 (s a p.2))
  have hE : #E ≤ #F0 := by
    refine (Cardinal.mk_range_le).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    rw [Cardinal.mul_eq_left (hlam.trans hlamF) hlamF
      (lt_of_lt_of_le Cardinal.aleph0_pos hlam).ne']
  have hmem : #E ∈ {c | ∃ F : Set (Maps κ lam), #F = c ∧ ∀ f, ∃ g ∈ F, f ≤ g} := by
    refine ⟨E, rfl, fun f => ?_⟩
    obtain ⟨g, hg, q, hq⟩ := hF0 (fun a => f (π a))
    refine ⟨_, ⟨(⟨g, hg⟩, q), rfl⟩, fun a => ?_⟩
    have h1 := hq (s a q) (hs a q).1
    simp only [(hs a q).2] at h1
    exact h1
  calc dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤ #E := csInf_le' hmem
    _ ≤ #F0 := hE
    _ = _ := hF0c

end OMA.X_arxiv_1907_03111

open OMA.X_arxiv_1907_03111 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03111.main := by
  intro κ lam hreg hle
  have hκ := hreg.aleph0_le
  have hlam := hκ.trans hle
  have hneL : Nonempty (Idx lam) := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (lt_of_lt_of_le Cardinal.aleph0_pos hlam).ne'
  have h1 : dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) = dominatingNumber (tailLE (κ := κ) (lam := lam)) :=
    le_antisymm (everywhere_le_tail hκ hlam)
      (mono _ _ (fun f => le_refl f) (fun f g h => ⟨Classical.arbitrary _, fun a _ => h a⟩))
  refine ⟨h1, fun hcof => le_antisymm ?_ ?_⟩
  · rw [← h1]
    refine mono _ _ (fun f => le_refl f) (fun f g h => ?_)
    have : {a | g a < f a} = ∅ := by
      ext a; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]; exact h a
    show #{a | g a < f a} < κ
    rw [this, Cardinal.mk_emptyCollection]; exact hreg.pos
  · refine mono _ _ (fun f => ?_) (fun f g h => ?_)
    · show #{a | f a < f a} < κ
      simp only [lt_self_iff_false, Set.setOf_false, Cardinal.mk_emptyCollection]; exact hreg.pos
    · have hA : #{a | g a < f a} < Order.cof (Idx lam) := by
        rw [Ordinal.cof_toType]; exact lt_of_lt_of_le h hcof
      have hnc : ¬ IsCofinal {a | g a < f a} := fun hc => absurd (Order.cof_le hc) (not_le.2 hA)
      simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at hnc
      obtain ⟨b, hb⟩ := hnc
      refine ⟨b, fun a hab => ?_⟩
      by_contra hfa
      exact absurd (hb a (not_le.1 hfa)) (not_lt.2 hab)

