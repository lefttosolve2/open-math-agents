import OMAStatements.S_mo_501555

namespace P_mo_501555

open Ordinal Cardinal

private lemma aleph0_lt_cSucc : Cardinal.aleph0 < OMA.S_mo_501555.cSucc := by
  have h1 : Cardinal.aleph0 < (2 : Cardinal.{0}) ^ Cardinal.aleph0 := Cardinal.cantor _
  exact h1.trans (Order.lt_succ _)

private lemma cSucc_isRegular : OMA.S_mo_501555.cSucc.IsRegular := by
  apply Cardinal.isRegular_succ
  exact (Cardinal.cantor Cardinal.aleph0).le

private lemma cSucc_ord_isSuccLimit : Order.IsSuccLimit OMA.S_mo_501555.cSucc.ord :=
  Cardinal.isSuccLimit_ord aleph0_lt_cSucc.le

private lemma cSucc_hasAD :
    OMA.S_mo_501555.HasAlmostDisjointCofinal OMA.S_mo_501555.cSucc.ord := by
  let κ := OMA.S_mo_501555.cSucc.ord
  let I := Set.Iio κ
  have hcard_I : #I = Cardinal.lift.{1, 0} OMA.S_mo_501555.cSucc := by
    simp [I, κ, Cardinal.mk_Iio_ordinal]
  have hinf : Cardinal.aleph0 ≤ #I := by
    rw [hcard_I]
    exact Cardinal.lift_le.mpr (by simpa using aleph0_lt_cSucc.le)
  have hmul : #(I × I) = #I := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hinf]
  obtain ⟨e⟩ := Cardinal.eq.mp hmul
  let X : Ordinal.{0} → Set Ordinal.{0} := fun i =>
    { x | ∃ (hi : i < κ) (y : I), (e (⟨i, hi⟩, y)).1 = x }
  refine ⟨X, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, ?_⟩
    · rintro x ⟨hi', y, rfl⟩
      exact (e (⟨i, hi'⟩, y)).2
    · intro β hβ
      by_contra hnot
      push Not at hnot
      have hsub : X i ⊆ Set.Iio β := hnot
      have hcard_le : #(X i) ≤ #(Set.Iio β) := Cardinal.mk_le_mk_of_subset hsub
      have hinj : Function.Injective (fun y : I => (e (⟨i, hi⟩, y)).1) := by
        intro y₁ y₂ heq
        have h1 : e (⟨i, hi⟩, y₁) = e (⟨i, hi⟩, y₂) := Subtype.ext heq
        have h2 := e.injective h1
        exact (Prod.mk.inj h2).2
      have hX_eq : X i = Set.range (fun y : I => (e (⟨i, hi⟩, y)).1) := by
        ext x
        simp only [X, Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · rintro ⟨_, y, rfl⟩
          exact ⟨y, rfl⟩
        · rintro ⟨y, rfl⟩
          exact ⟨hi, y, rfl⟩
      have hcard_X : #(X i) = Cardinal.lift.{1, 0} OMA.S_mo_501555.cSucc := by
        have hr : #(Set.range (fun y : I => (e (⟨i, hi⟩, y)).1)) = #I := by
          simpa using Cardinal.mk_range_eq_of_injective hinj
        rw [hX_eq, hr, hcard_I]
      have hβ_card : #(Set.Iio β) < Cardinal.lift.{1, 0} OMA.S_mo_501555.cSucc := by
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
        exact Cardinal.lt_ord.mp hβ
      exact (not_le_of_gt hβ_card) (hcard_X ▸ hcard_le)
  · intro i j hij hj
    have hi : i < κ := hij.trans hj
    have hκ_pos : 0 < κ := Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans aleph0_lt_cSucc)
    refine ⟨0, hκ_pos, ?_⟩
    rintro x ⟨⟨hi', y₁, h1⟩, ⟨hj', y₂, h2⟩⟩
    have heq : e (⟨i, hi'⟩, y₁) = e (⟨j, hj'⟩, y₂) := Subtype.ext (h1.trans h2.symm)
    have h2 := e.injective heq
    have hij_eq : (⟨i, hi'⟩ : I) = ⟨j, hj'⟩ := (Prod.mk.inj h2).1
    have : i = j := congrArg Subtype.val hij_eq
    exact absurd this hij.ne

end P_mo_501555

open Ordinal Cardinal P_mo_501555 in
theorem OMA.solution : type_of% @OMA.S_mo_501555.main := by
  let S : Set Ordinal.{0} :=
    {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧ OMA.S_mo_501555.HasAlmostDisjointCofinal γ}
  have hmem : OMA.S_mo_501555.cSucc.ord ∈ S := ⟨cSucc_ord_isSuccLimit, cSucc_hasAD⟩
  have hne : S.Nonempty := ⟨OMA.S_mo_501555.cSucc.ord, hmem⟩
  let α := sInf S
  have hleast : IsLeast S α := ⟨csInf_mem hne, fun _ hγ => csInf_le' hγ⟩
  refine ⟨α, hleast, ?_⟩
  have hlim : Order.IsSuccLimit α := hleast.1.1
  have had : OMA.S_mo_501555.HasAlmostDisjointCofinal α := hleast.1.2
  have htype_eq := Ordinal.type_toType α
  have hcof_type_eq : Order.cof α.ToType = α.cof := by
    have h1 := Ordinal.cof_type (α := α.ToType)
    rw [htype_eq] at h1
    exact h1.symm
  have hex_cof : ∃ s : Set α.ToType, (∀ b : α.ToType, ∃ a ∈ s, b ≤ a) ∧ #s = α.cof := by
    rw [← hcof_type_eq]
    unfold Order.cof
    have hne_range : (Set.range (fun s : {s : Set α.ToType // IsCofinal s} => #s.1)).Nonempty :=
      ⟨#(Set.univ : Set α.ToType), ⟨⟨Set.univ, fun b => ⟨b, Set.mem_univ b, le_rfl⟩⟩, rfl⟩⟩
    have hmem_inf := csInf_mem hne_range
    rw [Set.mem_range] at hmem_inf
    rcases hmem_inf with ⟨⟨s, hs⟩, heq⟩
    exact ⟨s, hs, heq⟩
  rcases hex_cof with ⟨s, hs_cof, hs_card⟩
  have hcof_ge : Cardinal.aleph0 ≤ α.cof := by
    by_contra hlt
    have hlt' : α.cof < Cardinal.aleph0 := lt_of_not_ge hlt
    have hs_lt : #s < Cardinal.aleph0 := by rwa [hs_card]
    have hs_fin : s.Finite := Cardinal.lt_aleph0_iff_finite.mp hs_lt
    by_cases hsempty : s.Nonempty
    · let fset := hs_fin.toFinset
      have hfne : fset.Nonempty := hs_fin.toFinset_nonempty.mpr hsempty
      let m := fset.max' hfne
      have hm_lt : Ordinal.typein (α := α.ToType) (· < ·) m < α := by
        simpa [htype_eq] using Ordinal.typein_lt_self m
      have hsucc_lt : Order.succ (Ordinal.typein (α := α.ToType) (· < ·) m) < α := hlim.succ_lt hm_lt
      let m' : α.ToType := Ordinal.enum (α := α.ToType) (· < ·)
        ⟨Order.succ (Ordinal.typein (α := α.ToType) (· < ·) m),
          Set.mem_Iio.mpr (hsucc_lt.trans_eq htype_eq.symm)⟩
      obtain ⟨a, ha_mem, ha_ge⟩ := hs_cof m'
      have ha_le : a ≤ m := fset.le_max' a (hs_fin.mem_toFinset.mpr ha_mem)
      have h1 : m' ≤ m := ha_ge.trans ha_le
      have h2 := (Ordinal.typein_le_typein (· < ·)).mpr (not_lt.mpr h1)
      have h_eq : Ordinal.typein (α := α.ToType) (· < ·) m' =
          Order.succ (Ordinal.typein (α := α.ToType) (· < ·) m) :=
        Ordinal.typein_enum (· < ·) (Set.mem_Iio.mpr (hsucc_lt.trans_eq htype_eq.symm))
      rw [h_eq] at h2
      exact (Order.lt_succ _).not_ge h2
    · rw [Set.not_nonempty_iff_eq_empty] at hsempty
      have h0 : 0 < α := hlim.pos
      let z : α.ToType := Ordinal.enum (α := α.ToType) (· < ·) ⟨0, h0.trans_eq htype_eq.symm⟩
      obtain ⟨a, ha, _⟩ := hs_cof z
      rw [hsempty] at ha
      exact ha
  refine lt_of_le_of_ne hcof_ge ?_
  intro hcof_eq
  have hα_le : α ≤ OMA.S_mo_501555.cSucc.ord := hleast.2 hmem
  rcases hα_le.eq_or_lt with h_eq | h_lt
  · rw [h_eq, cSucc_isRegular.cof_ord] at hcof_eq
    exact aleph0_lt_cSucc.ne hcof_eq
  · have hα_card : α.card ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
      have hlt_c : α.card < OMA.S_mo_501555.cSucc := Cardinal.lt_ord.mp h_lt
      exact Order.lt_succ_iff.mp hlt_c
    have hcard_nat : #s = #ℕ := by
      rw [hs_card, ← hcof_eq, Cardinal.mk_nat]
    obtain ⟨eU⟩ := Cardinal.eq.mp hcard_nat.symm
    let eN : ℕ ≃ s := eU
    let β : ℕ → Ordinal.{0} := fun n => Ordinal.typein (α := α.ToType) (· < ·) (eN n).1
    have hβ_lt : ∀ n, β n < α := fun n => by
      simpa [htype_eq] using Ordinal.typein_lt_self (eN n).1
    have hβ_cof : ∀ x < α, ∃ n, x ≤ β n := by
      intro x hx
      let x' : α.ToType := Ordinal.enum (α := α.ToType) (· < ·) ⟨x, hx.trans_eq htype_eq.symm⟩
      obtain ⟨y, hy, hxy⟩ := hs_cof x'
      obtain ⟨n, hn⟩ := eN.surjective ⟨y, hy⟩
      refine ⟨n, ?_⟩
      have h1 : x' ≤ (eN n).1 := by
        have hy_eq : (eN n).1 = y := congrArg Subtype.val hn
        rw [hy_eq]
        exact hxy
      have h2 := (Ordinal.typein_le_typein (· < ·)).mpr (not_lt.mpr h1)
      simpa [x', β, Ordinal.typein_enum] using h2
    rcases had with ⟨X, hX_cof, hX_bd⟩
    let I := Set.Iio OMA.S_mo_501555.cSucc.ord
    let A := Set.Iio α
    have hchoice : ∀ (i : I) (n : ℕ), ∃ x : A, x.1 ∈ X i.1 ∧ β n ≤ x.1 := by
      intro i n
      obtain ⟨x, hxX, hbx⟩ := (hX_cof i.1 i.2).2 (β n) (hβ_lt n)
      exact ⟨⟨x, (hX_cof i.1 i.2).1 hxX⟩, hxX, hbx⟩
    choose g hgX hgβ using hchoice
    let G : I → (ℕ → A) := fun i n => g i n
    have hnot_inj : ¬ Function.Injective G := by
      intro hinj
      have hle1 : #I ≤ #(ℕ → A) := Cardinal.mk_le_of_injective hinj
      have hcard_I : #I = Cardinal.lift.{1, 0} OMA.S_mo_501555.cSucc := by
        simp [I, Cardinal.mk_Iio_ordinal]
      have hcard_A : #A = Cardinal.lift.{1, 0} α.card := by
        simp [A, Cardinal.mk_Iio_ordinal]
      have hcard_fun : #(ℕ → A) ≤ Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
        rw [Cardinal.mk_arrow, Cardinal.mk_nat, hcard_A]
        rw [Cardinal.lift_lift, ← Cardinal.lift_power, Cardinal.lift_le]
        calc (α.card) ^ Cardinal.aleph0
            ≤ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ^ Cardinal.aleph0 :=
              Cardinal.power_le_power_right hα_card
          _ = (2 : Cardinal.{0}) ^ (Cardinal.aleph0 * Cardinal.aleph0) := by
              rw [← Cardinal.power_mul]
          _ = (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
              rw [Cardinal.mul_eq_self le_rfl]
      have hcontra : Cardinal.lift.{1, 0} OMA.S_mo_501555.cSucc ≤
          Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ Cardinal.aleph0) :=
        hcard_I ▸ (hle1.trans hcard_fun)
      rw [Cardinal.lift_le] at hcontra
      exact (not_le_of_gt (Order.lt_succ _)) hcontra
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hG, hij_ne⟩
    have hij_val : i.1 ≠ j.1 := fun h => hij_ne (Subtype.ext h)
    rcases lt_or_gt_of_ne hij_val with hlt | hgt
    · obtain ⟨δ, hδ_lt, hδ⟩ := hX_bd i.1 j.1 hlt j.2
      obtain ⟨n, hn⟩ := hβ_cof δ hδ_lt
      have hmem_i : (g i n).1 ∈ X i.1 := hgX i n
      have hmem_j : (g i n).1 ∈ X j.1 := by
        have heq : g i n = g j n := congrFun hG n
        rw [heq]
        exact hgX j n
      have hlt_δ : (g i n).1 < δ := hδ _ ⟨hmem_i, hmem_j⟩
      have hge_δ : δ ≤ (g i n).1 := hn.trans (hgβ i n)
      exact (not_le_of_gt hlt_δ) hge_δ
    · obtain ⟨δ, hδ_lt, hδ⟩ := hX_bd j.1 i.1 hgt i.2
      obtain ⟨n, hn⟩ := hβ_cof δ hδ_lt
      have hmem_i : (g i n).1 ∈ X i.1 := hgX i n
      have hmem_j : (g i n).1 ∈ X j.1 := by
        have heq : g i n = g j n := congrFun hG n
        rw [heq]
        exact hgX j n
      have hlt_δ : (g i n).1 < δ := hδ _ ⟨hmem_j, hmem_i⟩
      have hge_δ : δ ≤ (g i n).1 := hn.trans (hgβ i n)
      exact (not_le_of_gt hlt_δ) hge_δ
