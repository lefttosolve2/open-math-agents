import OMAStatements.S_mo_471291

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.Disproof_mo_471291

open OMA.S_mo_471291

private lemma exists_pair_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    (hcard : s.card = 2) (hx : x ∈ s) : ∃ y, y ≠ x ∧ s = {x, y} := by
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, by ext w; simp [or_comm]⟩

private lemma eq_pair_of_mem_mem {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (hcard : s.card = 2) (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) : s = {a, b} := by
  have hsub : ({a, b} : Finset α) ⊆ s := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcard' : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma intersecting_pairs_star_or_le_three (F : Finset (Finset (Fin 8)))
    (h2 : ∀ s ∈ F, s.card = 2)
    (hint : ∀ s ∈ F, ∀ t ∈ F, ¬ Disjoint s t) :
    (∃ x : Fin 8, ∀ s ∈ F, x ∈ s) ∨ F.card ≤ 3 := by
  by_cases hcard : F.card ≤ 3
  · exact Or.inr hcard
  have h1 : 1 < F.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨s₁, hs₁, s₂, hs₂, hne⟩
  rcases Finset.not_disjoint_iff.mp (hint s₁ hs₁ s₂ hs₂) with ⟨x, hx₁, hx₂⟩
  by_cases hstar : ∀ s ∈ F, x ∈ s
  · exact Or.inl ⟨x, hstar⟩
  push Not at hstar
  rcases hstar with ⟨s₃, hs₃, hx₃⟩
  rcases exists_pair_of_mem (h2 s₁ hs₁) hx₁ with ⟨y, hyx, hs₁eq⟩
  rcases exists_pair_of_mem (h2 s₂ hs₂) hx₂ with ⟨z, hzx, hs₂eq⟩
  have hyz : y ≠ z := by
    intro h
    apply hne
    rw [hs₁eq, hs₂eq, h]
  have mem_of_not_x : ∀ s ∈ F, x ∉ s → s = {y, z} := by
    intro s hs hxs
    have hy : y ∈ s := by
      rcases Finset.not_disjoint_iff.mp (hint s hs s₁ hs₁) with ⟨u, hus, hu₁⟩
      rw [hs₁eq] at hu₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁
      rcases hu₁ with rfl | rfl
      · exact absurd hus hxs
      · exact hus
    have hz : z ∈ s := by
      rcases Finset.not_disjoint_iff.mp (hint s hs s₂ hs₂) with ⟨u, hus, hu₂⟩
      rw [hs₂eq] at hu₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₂
      rcases hu₂ with rfl | rfl
      · exact absurd hus hxs
      · exact hus
    exact eq_pair_of_mem_mem (h2 s hs) hyz hy hz
  have hs₃eq : s₃ = {y, z} := mem_of_not_x s₃ hs₃ hx₃
  have hsub : F ⊆ ({x, y, z} : Finset (Fin 8)).powersetCard 2 := by
    intro s hs
    rw [Finset.mem_powersetCard]
    refine ⟨?_, h2 s hs⟩
    by_cases hxs : x ∈ s
    · rcases Finset.not_disjoint_iff.mp (hint s hs s₃ hs₃) with ⟨w, hws, hw₃⟩
      rw [hs₃eq] at hw₃
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₃
      rcases hw₃ with rfl | rfl
      · rw [eq_pair_of_mem_mem (h2 s hs) hyx.symm hxs hws]
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        tauto
      · rw [eq_pair_of_mem_mem (h2 s hs) hzx.symm hxs hws]
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        tauto
    · rw [mem_of_not_x s hs hxs]
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      tauto
  have hle : F.card ≤ (({x, y, z} : Finset (Fin 8)).powersetCard 2).card :=
    Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at hle
  have h3 : ({x, y, z} : Finset (Fin 8)).card ≤ 3 := by
    calc ({x, y, z} : Finset (Fin 8)).card
        ≤ ({y, z} : Finset (Fin 8)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({z} : Finset (Fin 8)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  have hchoose : ({x, y, z} : Finset (Fin 8)).card.choose 2 ≤ Nat.choose 3 2 :=
    Nat.choose_le_choose 2 h3
  have : Nat.choose 3 2 = 3 := by decide
  omega

private lemma k82_has_mono_edge (c₀ : Vert 2 → Fin 5) :
    ∃ e ∈ edges 2, c₀ e.1 = c₀ e.2 := by
  classical
  by_contra hno
  push Not at hno
  let F : Fin 5 → Finset (Finset (Fin 8)) := fun a =>
    Finset.univ.filter fun s => ∃ h : s.card = 2, c₀ ⟨s, h⟩ = a
  have hF2 : ∀ a, ∀ s ∈ F a, s.card = 2 := by
    intro a s hs
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hs.1
  have hFint : ∀ a, ∀ s ∈ F a, ∀ t ∈ F a, ¬ Disjoint s t := by
    intro a s hs t ht hdisj
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    rcases hs with ⟨hs2, hcs⟩
    rcases ht with ⟨ht2, hct⟩
    have hedge : ((⟨s, hs2⟩ : Vert 2), (⟨t, ht2⟩ : Vert 2)) ∈ edges 2 := by
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdisj
    exact hno _ hedge (hcs.trans hct.symm)
  let starColors : Finset (Fin 5) :=
    Finset.univ.filter fun a => ∃ x : Fin 8, ∀ s ∈ F a, x ∈ s
  let center : Fin 5 → Fin 8 := fun a =>
    if h : ∃ x : Fin 8, ∀ s ∈ F a, x ∈ s then Classical.choose h else 0
  have hcenter : ∀ a ∈ starColors, ∀ s ∈ F a, center a ∈ s := by
    intro a ha s hs
    have hstar : ∃ x : Fin 8, ∀ s ∈ F a, x ∈ s := by
      simpa [starColors] using ha
    simp only [center, dif_pos hstar]
    exact Classical.choose_spec hstar s hs
  let S : Finset (Fin 8) := starColors.image center
  have hS_le : S.card ≤ starColors.card := Finset.card_image_le
  have hstar_le : starColors.card ≤ 5 := by
    calc starColors.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ _
      _ = 5 := by simp
  have hsub : (Sᶜ.powersetCard 2) ⊆ starColorsᶜ.biUnion F := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases hs with ⟨hsS, hs2⟩
    rw [Finset.mem_biUnion]
    let a : Fin 5 := c₀ ⟨s, hs2⟩
    refine ⟨a, ?_, ?_⟩
    · rw [Finset.mem_compl]
      intro ha
      have hmem : center a ∈ s := hcenter a ha s (by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hs2, rfl⟩)
      have hnotS : center a ∉ S := by
        have := hsS hmem
        simpa using this
      exact hnotS (Finset.mem_image_of_mem center ha)
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hs2, rfl⟩
  have hcard_le : (Sᶜ.powersetCard 2).card ≤ (starColorsᶜ.biUnion F).card :=
    Finset.card_le_card hsub
  rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin] at hcard_le
  have hbi_le : (starColorsᶜ.biUnion F).card ≤ (5 - starColors.card) * 3 := by
    calc (starColorsᶜ.biUnion F).card
        ≤ ∑ a ∈ starColorsᶜ, (F a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ starColorsᶜ, 3 := by
          apply Finset.sum_le_sum
          intro a ha
          have hnotstar : ¬ (∃ x : Fin 8, ∀ s ∈ F a, x ∈ s) := by
            simpa [starColors] using ha
          rcases intersecting_pairs_star_or_le_three (F a) (hF2 a) (hFint a) with h | h
          · exact absurd h hnotstar
          · exact h
      _ = starColorsᶜ.card * 3 := by simp
      _ = (5 - starColors.card) * 3 := by rw [Finset.card_compl, Fintype.card_fin]
  have hchoose_le : (8 - starColors.card).choose 2 ≤ (8 - S.card).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hineq : (8 - starColors.card).choose 2 ≤ (5 - starColors.card) * 3 :=
    le_trans hchoose_le (le_trans hcard_le hbi_le)
  set k := starColors.card
  interval_cases k <;> exact absurd hineq (by decide)

private def e0 (m : ℕ) : Fin (4 * 2) × Fin m ≃ Fin (4 * (2 * m)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private def Φ (m : ℕ) (σ : Equiv.Perm (Fin (4 * (2 * m)))) (u : Vert 2) : Vert (2 * m) :=
  ⟨(u.1 ×ˢ (Finset.univ : Finset (Fin m))).map ((e0 m).trans σ).toEmbedding, by
    rw [Finset.card_map, Finset.card_product, u.2, Finset.card_univ, Fintype.card_fin]⟩

private lemma Φ_disjoint (m : ℕ) (σ : Equiv.Perm (Fin (4 * (2 * m)))) {u v : Vert 2}
    (h : Disjoint u.1 v.1) : Disjoint (Φ m σ u).1 (Φ m σ v).1 := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  simp only [Φ, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
    Equiv.toEmbedding_apply] at hxu hxv
  rcases hxu with ⟨a, hau, haeq⟩
  rcases hxv with ⟨b, hbv, hbeq⟩
  have hab : a = b := ((e0 m).trans σ).injective (haeq.trans hbeq.symm)
  subst hab
  exact Finset.disjoint_left.mp h hau hbv

private lemma Φ_edge (m : ℕ) (σ : Equiv.Perm (Fin (4 * (2 * m)))) {e : Vert 2 × Vert 2}
    (he : e ∈ edges 2) : (Φ m σ e.1, Φ m σ e.2) ∈ edges (2 * m) := by
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact Φ_disjoint m σ he

private lemma Φ_mul_val (m : ℕ) (τ σ : Equiv.Perm (Fin (4 * (2 * m)))) (u : Vert 2) :
    (Φ m (τ * σ) u).1 = (Φ m σ u).1.map τ.toEmbedding := by
  simp only [Φ, Finset.map_map]
  congr 1

private def splitEquiv {α : Type*} [Fintype α] [DecidableEq α] (X₁ X₂ : Finset α)
    (h : Disjoint X₁ X₂) :
    α ≃ ({x // x ∈ X₁} ⊕ ({x // x ∈ X₂} ⊕ {x // x ∈ (X₁ ∪ X₂)ᶜ})) where
  toFun a :=
    if h1 : a ∈ X₁ then Sum.inl ⟨a, h1⟩
    else if h2 : a ∈ X₂ then Sum.inr (Sum.inl ⟨a, h2⟩)
    else Sum.inr (Sum.inr ⟨a, by simp [h1, h2]⟩)
  invFun
    | Sum.inl x => x.1
    | Sum.inr (Sum.inl x) => x.1
    | Sum.inr (Sum.inr x) => x.1
  left_inv a := by
    by_cases h1 : a ∈ X₁
    · simp [h1]
    · by_cases h2 : a ∈ X₂ <;> simp [h1, h2]
  right_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩
    · simp [hx]
    · have h1 : x ∉ X₁ := Finset.disjoint_right.mp h hx
      simp [h1, hx]
    · simp only [Finset.mem_compl, Finset.mem_union, not_or] at hx
      simp [hx.1, hx.2]

private lemma exists_perm_pair {α : Type*} [Fintype α] [DecidableEq α]
    {A₁ A₂ B₁ B₂ : Finset α}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂)
    (h1 : A₁.card = B₁.card) (h2 : A₂.card = B₂.card) :
    ∃ τ : Equiv.Perm α, A₁.map τ.toEmbedding = B₁ ∧ A₂.map τ.toEmbedding = B₂ := by
  have hc1 : Fintype.card {x // x ∈ A₁} = Fintype.card {x // x ∈ B₁} := by
    simp [h1]
  have hc2 : Fintype.card {x // x ∈ A₂} = Fintype.card {x // x ∈ B₂} := by
    simp [h2]
  have hc3 : Fintype.card {x // x ∈ (A₁ ∪ A₂)ᶜ} = Fintype.card {x // x ∈ (B₁ ∪ B₂)ᶜ} := by
    simp only [Fintype.card_coe, Finset.card_compl,
      Finset.card_union_of_disjoint hA, Finset.card_union_of_disjoint hB, h1, h2]
  let e1 : {x // x ∈ A₁} ≃ {x // x ∈ B₁} := Fintype.equivOfCardEq hc1
  let e2 : {x // x ∈ A₂} ≃ {x // x ∈ B₂} := Fintype.equivOfCardEq hc2
  let e3 : {x // x ∈ (A₁ ∪ A₂)ᶜ} ≃ {x // x ∈ (B₁ ∪ B₂)ᶜ} := Fintype.equivOfCardEq hc3
  let τ : Equiv.Perm α :=
    (splitEquiv A₁ A₂ hA).trans ((e1.sumCongr (e2.sumCongr e3)).trans (splitEquiv B₁ B₂ hB).symm)
  refine ⟨τ, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simp only [Equiv.toEmbedding_apply, τ, Equiv.trans_apply, splitEquiv,
        Equiv.coe_fn_mk, dif_pos hx, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_symm_mk]
      exact (e1 ⟨x, hx⟩).2
    · rw [Finset.card_map, h1]
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hx1 : x ∉ A₁ := Finset.disjoint_right.mp hA hx
      simp only [Equiv.toEmbedding_apply, τ, Equiv.trans_apply, splitEquiv,
        Equiv.coe_fn_mk, dif_neg hx1, dif_pos hx, Equiv.sumCongr_apply,
        Sum.map_inr, Sum.map_inl, Equiv.coe_fn_symm_mk]
      exact (e2 ⟨x, hx⟩).2
    · rw [Finset.card_map, h2]

private lemma fiber_card_eq (m : ℕ) (e : Vert 2 × Vert 2)
    {p q : Vert (2 * m) × Vert (2 * m)} (hp : p ∈ edges (2 * m)) (hq : q ∈ edges (2 * m)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (4 * (2 * m))) =>
        (Φ m σ e.1, Φ m σ e.2) = p).card =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (4 * (2 * m))) =>
        (Φ m σ e.1, Φ m σ e.2) = q).card := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  rcases exists_perm_pair hp hq (p1.2.trans q1.2.symm) (p2.2.trans q2.2.symm) with
    ⟨τ, hτ1, hτ2⟩
  refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hσ ⊢
    rcases hσ with ⟨hσ1, hσ2⟩
    constructor
    · apply Subtype.ext
      rw [Φ_mul_val, hσ1, hτ1]
    · apply Subtype.ext
      rw [Φ_mul_val, hσ2, hτ2]
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ' hσ'
    refine ⟨τ⁻¹ * σ', ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hσ' ⊢
    rcases hσ' with ⟨hσ1, hσ2⟩
    have hinv1 : q1.1.map τ⁻¹.toEmbedding = p1.1 := by
      ext x
      simp [← hτ1, Equiv.Perm.inv_def]
    have hinv2 : q2.1.map τ⁻¹.toEmbedding = p2.1 := by
      ext x
      simp [← hτ2, Equiv.Perm.inv_def]
    constructor
    · apply Subtype.ext
      rw [Φ_mul_val, hσ1, hinv1]
    · apply Subtype.ext
      rw [Φ_mul_val, hσ2, hinv2]

private lemma edges_two_nonempty : (edges 2).Nonempty := by
  let u₀ : Vert 2 := ⟨{0, 1}, by decide⟩
  let v₀ : Vert 2 := ⟨{2, 3}, by decide⟩
  refine ⟨(u₀, v₀), ?_⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
  decide

private lemma edges_two_mul_nonempty (m : ℕ) : (edges (2 * m)).Nonempty := by
  rcases edges_two_nonempty with ⟨e, he⟩
  exact ⟨(Φ m 1 e.1, Φ m 1 e.2), Φ_edge m 1 he⟩

private lemma card_filter_mem_eq_sum_fiber {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (S : Finset β) :
    (Finset.univ.filter fun a : α => f a ∈ S).card =
    ∑ b ∈ S, (Finset.univ.filter fun a : α => f a = b).card := by
  classical
  calc (Finset.univ.filter fun a : α => f a ∈ S).card
      = ∑ a : α, if f a ∈ S then 1 else 0 := by
          rw [Finset.card_filter]
    _ = ∑ a : α, ∑ b ∈ S, if f a = b then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_ite_eq]
    _ = ∑ b ∈ S, ∑ a : α, if f a = b then 1 else 0 := Finset.sum_comm
    _ = ∑ b ∈ S, (Finset.univ.filter fun a : α => f a = b).card := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.card_filter]

private lemma edges_le_mul_monoEdges (m : ℕ) (c : Vert (2 * m) → Fin 5) :
    (edges (2 * m)).card ≤ (edges 2).card * (monoEdges (2 * m) c).card := by
  classical
  let G := Equiv.Perm (Fin (4 * (2 * m)))
  rcases edges_two_mul_nonempty m with ⟨p₀, hp₀⟩
  have hσ_pos : ∀ σ : G,
      1 ≤ ((edges 2).filter fun e => (Φ m σ e.1, Φ m σ e.2) ∈ monoEdges (2 * m) c).card := by
    intro σ
    rcases k82_has_mono_edge (c ∘ Φ m σ) with ⟨e, he, hce⟩
    refine Finset.card_pos.mpr ⟨e, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨he, ?_⟩
    simp only [monoEdges, Finset.mem_filter]
    exact ⟨Φ_edge m σ he, hce⟩
  have hsum : Fintype.card G ≤
      ∑ e ∈ edges 2, (Finset.univ.filter fun σ : G =>
        (Φ m σ e.1, Φ m σ e.2) ∈ monoEdges (2 * m) c).card := by
    calc Fintype.card G
        = ∑ _σ : G, 1 := by simp
      _ ≤ ∑ σ : G, ((edges 2).filter fun e =>
            (Φ m σ e.1, Φ m σ e.2) ∈ monoEdges (2 * m) c).card :=
          Finset.sum_le_sum fun σ _ => hσ_pos σ
      _ = ∑ σ : G, ∑ e ∈ edges 2,
            if (Φ m σ e.1, Φ m σ e.2) ∈ monoEdges (2 * m) c then 1 else 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.card_filter]
      _ = ∑ e ∈ edges 2, ∑ σ : G,
            if (Φ m σ e.1, Φ m σ e.2) ∈ monoEdges (2 * m) c then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ e ∈ edges 2, (Finset.univ.filter fun σ : G =>
            (Φ m σ e.1, Φ m σ e.2) ∈ monoEdges (2 * m) c).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_filter]
  have hmono_eq : ∀ e ∈ edges 2,
      (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) ∈ monoEdges (2 * m) c).card =
      (monoEdges (2 * m) c).card *
        (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p₀).card := by
    intro e _
    rw [card_filter_mem_eq_sum_fiber (fun σ : G => (Φ m σ e.1, Φ m σ e.2)) (monoEdges (2 * m) c)]
    calc ∑ p ∈ monoEdges (2 * m) c,
            (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p).card
        = ∑ _p ∈ monoEdges (2 * m) c,
            (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p₀).card := by
          apply Finset.sum_congr rfl
          intro p hp
          exact fiber_card_eq m e (Finset.mem_filter.mp hp).1 hp₀
      _ = (monoEdges (2 * m) c).card *
            (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p₀).card := by
          simp
  have hall_eq : ∀ e ∈ edges 2,
      (edges (2 * m)).card *
        (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p₀).card =
      Fintype.card G := by
    intro e he
    have hfilt : (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) ∈ edges (2 * m)) =
        Finset.univ := by
      ext σ
      simp [Φ_edge m σ he]
    calc (edges (2 * m)).card *
            (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p₀).card
        = ∑ _p ∈ edges (2 * m),
            (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p₀).card := by
          simp
      _ = ∑ p ∈ edges (2 * m),
            (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p).card := by
          apply Finset.sum_congr rfl
          intro p hp
          exact (fiber_card_eq m e hp hp₀).symm
      _ = (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) ∈ edges (2 * m)).card :=
          (card_filter_mem_eq_sum_fiber (fun σ : G => (Φ m σ e.1, Φ m σ e.2)) (edges (2 * m))).symm
      _ = Fintype.card G := by rw [hfilt, Finset.card_univ]
  have hmul : Fintype.card G * (edges (2 * m)).card ≤
      (edges 2).card * (monoEdges (2 * m) c).card * Fintype.card G := by
    calc Fintype.card G * (edges (2 * m)).card
        ≤ (∑ e ∈ edges 2, (Finset.univ.filter fun σ : G =>
            (Φ m σ e.1, Φ m σ e.2) ∈ monoEdges (2 * m) c).card) * (edges (2 * m)).card :=
          Nat.mul_le_mul_right _ hsum
      _ = ∑ e ∈ edges 2, (Finset.univ.filter fun σ : G =>
            (Φ m σ e.1, Φ m σ e.2) ∈ monoEdges (2 * m) c).card * (edges (2 * m)).card :=
          Finset.sum_mul _ _ _
      _ = ∑ e ∈ edges 2, (monoEdges (2 * m) c).card * Fintype.card G := by
          apply Finset.sum_congr rfl
          intro e he
          rw [hmono_eq e he]
          calc (monoEdges (2 * m) c).card *
                  (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p₀).card *
                  (edges (2 * m)).card
              = (monoEdges (2 * m) c).card *
                  ((edges (2 * m)).card *
                    (Finset.univ.filter fun σ : G => (Φ m σ e.1, Φ m σ e.2) = p₀).card) := by
                ring
            _ = (monoEdges (2 * m) c).card * Fintype.card G := by
                rw [hall_eq e he]
      _ = (edges 2).card * (monoEdges (2 * m) c).card * Fintype.card G := by
          simp [mul_assoc]
  have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hmul' : (edges (2 * m)).card * Fintype.card G ≤
      (edges 2).card * (monoEdges (2 * m) c).card * Fintype.card G := by
    rwa [mul_comm] at hmul
  exact Nat.le_of_mul_le_mul_right hmul' hGpos

end OMA.Disproof_mo_471291

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471291.main) := by
  intro h
  let ε : ℝ := 1 / ((OMA.S_mo_471291.edges 2).card + 1 : ℝ)
  have hε : 0 < ε := by positivity
  rcases h ε hε with ⟨K, hK⟩
  let m : ℕ := K + 1
  rcases hK (2 * m) (by omega) with ⟨c, hc⟩
  have hbound : (OMA.S_mo_471291.edges (2 * m)).card ≤
      (OMA.S_mo_471291.edges 2).card * (OMA.S_mo_471291.monoEdges (2 * m) c).card :=
    OMA.Disproof_mo_471291.edges_le_mul_monoEdges m c
  have hpos : 0 < (OMA.S_mo_471291.edges (2 * m)).card :=
    Finset.card_pos.mpr (OMA.Disproof_mo_471291.edges_two_mul_nonempty m)
  have hdenom : (0 : ℝ) < ((OMA.S_mo_471291.edges 2).card + 1 : ℝ) := by positivity
  have h1 : ((OMA.S_mo_471291.edges 2).card + 1 : ℝ) *
      ((OMA.S_mo_471291.monoEdges (2 * m) c).card : ℝ) ≤
      ((OMA.S_mo_471291.edges (2 * m)).card : ℝ) := by
    have hc' : ((OMA.S_mo_471291.monoEdges (2 * m) c).card : ℝ) ≤
        ((OMA.S_mo_471291.edges (2 * m)).card : ℝ) / ((OMA.S_mo_471291.edges 2).card + 1 : ℝ) := by
      simpa [ε, one_div, div_eq_inv_mul] using hc
    have := (le_div_iff₀ hdenom).mp hc'
    linarith
  have h2 : ((OMA.S_mo_471291.edges (2 * m)).card : ℝ) ≤
      ((OMA.S_mo_471291.edges 2).card : ℝ) *
      ((OMA.S_mo_471291.monoEdges (2 * m) c).card : ℝ) := by
    exact_mod_cast hbound
  have h3 : (0 : ℝ) < ((OMA.S_mo_471291.edges (2 * m)).card : ℝ) := by
    exact_mod_cast hpos
  have h4 : (0 : ℝ) ≤ ((OMA.S_mo_471291.monoEdges (2 * m) c).card : ℝ) := Nat.cast_nonneg _
  set E2 : ℝ := ((OMA.S_mo_471291.edges 2).card : ℝ)
  set E2m : ℝ := ((OMA.S_mo_471291.edges (2 * m)).card : ℝ)
  set M : ℝ := ((OMA.S_mo_471291.monoEdges (2 * m) c).card : ℝ)
  have h1' : E2 * M + M ≤ E2m := by linarith
  have hM0 : M = 0 := le_antisymm (by linarith) h4
  rw [hM0, mul_zero] at h2
  linarith
