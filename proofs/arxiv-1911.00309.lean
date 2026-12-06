import OMAStatements.S_arxiv_1911_00309

open OMA.S_arxiv_1911_00309 FirstOrder Language

private lemma realize_multipleTerm {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    (v : Unit ⊕ Fin 2 → Γ) (t : orderedGroupLanguage.Term (Unit ⊕ Fin 2)) :
    ∀ p : ℕ, Term.realize v (multipleTerm t p) = p • Term.realize v t
  | 0 => by
    change (0 : Γ) = 0 • Term.realize v t
    rw [zero_smul]
  | p + 1 => by
    have ih := realize_multipleTerm v t p
    simp only [multipleTerm, Term.realize]
    change Term.realize v t + Term.realize v (multipleTerm t p) = (p + 1) • Term.realize v t
    rw [ih, add_smul, one_smul, add_comm]

private lemma ordConnected_zero_mem {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {K : AddSubgroup Γ} (hK : Set.OrdConnected (K : Set Γ))
    {x y : Γ} (hx : x ∈ K) (hy0 : 0 ≤ y) (hyx : y ≤ x ∨ y ≤ -x) : y ∈ K := by
  rcases hyx with h | h
  · exact hK.out (K.zero_mem) hx ⟨hy0, h⟩
  · exact hK.out (K.zero_mem) (K.neg_mem hx) ⟨hy0, h⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_00309.main := by
  intro p hp Γ _ _ _
  have hp1 : 1 ≤ p := hp.one_lt.le
  let S : Set Γ := {x : Γ | ∀ y : Γ, 0 ≤ y → (y ≤ x ∨ y ≤ -x) → ∃ z : Γ, p • z = y}
  have hS_zero : (0 : Γ) ∈ S := by
    intro y hy0 hy
    have hy_le0 : y ≤ 0 := by rcases hy with h | h <;> simpa using h
    have hy_eq : y = 0 := le_antisymm hy_le0 hy0
    subst hy_eq
    exact ⟨0, smul_zero p⟩
  have hS_neg : ∀ {x : Γ}, x ∈ S → -x ∈ S := by
    intro x hx y hy0 hy
    rw [neg_neg] at hy
    exact hx y hy0 (hy.symm)
  have hS_add : ∀ {x₁ x₂ : Γ}, x₁ ∈ S → x₂ ∈ S → x₁ + x₂ ∈ S := by
    intro x₁ x₂ hx₁ hx₂ y hy0 hy
    let a₁ : Γ := max x₁ (-x₁)
    let a₂ : Γ := max x₂ (-x₂)
    have ha₁0 : 0 ≤ a₁ := by
      rcases le_total 0 x₁ with h | h
      · exact le_trans h (le_max_left _ _)
      · exact le_trans (neg_nonneg.mpr h) (le_max_right _ _)
    have ha₂0 : 0 ≤ a₂ := by
      rcases le_total 0 x₂ with h | h
      · exact le_trans h (le_max_left _ _)
      · exact le_trans (neg_nonneg.mpr h) (le_max_right _ _)
    have hya : y ≤ a₁ + a₂ := by
      have h1 : x₁ ≤ a₁ := le_max_left _ _
      have h1' : -x₁ ≤ a₁ := le_max_right _ _
      have h2 : x₂ ≤ a₂ := le_max_left _ _
      have h2' : -x₂ ≤ a₂ := le_max_right _ _
      rcases hy with h | h
      · exact le_trans h (add_le_add h1 h2)
      · rw [neg_add] at h
        exact le_trans h (add_le_add h1' h2')
    have ha₁_mem : a₁ ∈ S := by
      dsimp only [a₁]
      rcases le_total x₁ (-x₁) with hc | hc
      · rw [max_eq_right hc]; exact hS_neg hx₁
      · rw [max_eq_left hc]; exact hx₁
    have ha₂_mem : a₂ ∈ S := by
      dsimp only [a₂]
      rcases le_total x₂ (-x₂) with hc | hc
      · rw [max_eq_right hc]; exact hS_neg hx₂
      · rw [max_eq_left hc]; exact hx₂
    by_cases hle : y ≤ a₁
    · exact ha₁_mem y hy0 (Or.inl hle)
    · have ha₁y : a₁ < y := lt_of_not_ge hle
      obtain ⟨z₁, hz₁⟩ := ha₁_mem a₁ ha₁0 (Or.inl le_rfl)
      have hdiff0 : 0 ≤ y - a₁ := sub_nonneg.mpr (le_of_lt ha₁y)
      have hdiff2 : y - a₁ ≤ a₂ := sub_le_iff_le_add'.mpr hya
      obtain ⟨z₂, hz₂⟩ := ha₂_mem (y - a₁) hdiff0 (Or.inl hdiff2)
      refine ⟨z₁ + z₂, ?_⟩
      rw [smul_add, hz₁, hz₂, add_sub_cancel]
  let H : AddSubgroup Γ :=
    { carrier := S
      zero_mem' := hS_zero
      add_mem' := hS_add
      neg_mem' := hS_neg }
  have hconv : Set.OrdConnected (H : Set Γ) := by
    refine ⟨fun a ha b hb u hu => ?_⟩
    intro y hy0 hyu
    have hau : a ≤ u := hu.1
    have hub : u ≤ b := hu.2
    by_cases hyb : y ≤ b
    · exact hb y hy0 (Or.inl hyb)
    · have hya : y ≤ -a := by
        rcases hyu with h1 | h2
        · exfalso; exact hyb (le_trans h1 hub)
        · exact le_trans h2 (neg_le_neg hau)
      exact ha y hy0 (Or.inr hya)
  have hdiv : ∀ x ∈ H, ∃ z ∈ H, p • z = x := by
    intro x hx
    rcases le_total 0 x with hx0 | hx0
    · obtain ⟨z, hz⟩ := hx x hx0 (Or.inl le_rfl)
      have hz0 : 0 ≤ z := by
        by_contra hzneg
        have hlt : z < 0 := lt_of_not_ge hzneg
        have hpz : p • z < 0 := by
          have : p • z ≤ p • (0 : Γ) := nsmul_le_nsmul_right (le_of_lt hlt) p
          have hp0 : 0 < p := hp.pos
          have h1 : p • z ≤ z := by
            rw [show p = (p - 1) + 1 by omega, add_smul, one_smul]
            have : (p - 1) • z ≤ 0 := nsmul_nonpos (le_of_lt hlt) (p - 1)
            exact add_le_of_nonpos_left this
          exact lt_of_le_of_lt h1 hlt
        exact not_lt_of_ge hx0 (hz ▸ hpz)
      have hz_le : z ≤ x := by
        rw [← hz, show p = (p - 1) + 1 by omega, add_smul, one_smul]
        have : 0 ≤ (p - 1) • z := nsmul_nonneg hz0 (p - 1)
        exact le_add_of_nonneg_left this
      have hzH : z ∈ H := hconv.out H.zero_mem hx ⟨hz0, hz_le⟩
      exact ⟨z, hzH, hz⟩
    · have hnx0 : 0 ≤ -x := neg_nonneg.mpr hx0
      obtain ⟨z, hz⟩ := (H.neg_mem hx) (-x) hnx0 (Or.inl le_rfl)
      have hz0 : 0 ≤ z := by
        by_contra hzneg
        have hlt : z < 0 := lt_of_not_ge hzneg
        have h1 : p • z ≤ z := by
          rw [show p = (p - 1) + 1 by omega, add_smul, one_smul]
          have : (p - 1) • z ≤ 0 := nsmul_nonpos (le_of_lt hlt) (p - 1)
          exact add_le_of_nonpos_left this
        exact not_lt_of_ge hnx0 (hz ▸ lt_of_le_of_lt h1 hlt)
      have hz_le : z ≤ -x := by
        rw [← hz, show p = (p - 1) + 1 by omega, add_smul, one_smul]
        have : 0 ≤ (p - 1) • z := nsmul_nonneg hz0 (p - 1)
        exact le_add_of_nonneg_left this
      have hzH : z ∈ H := hconv.out H.zero_mem (H.neg_mem hx) ⟨hz0, hz_le⟩
      refine ⟨-z, H.neg_mem hzH, ?_⟩
      rw [smul_neg, hz, neg_neg]
  refine ⟨H, ⟨hconv, hdiv⟩, ?_, ?_⟩
  · intro K hK x hxK y hy0 hyx
    have hyK : y ∈ K := ordConnected_zero_mem hK.1 hxK hy0 hyx
    obtain ⟨z, _, hz⟩ := hK.2 y hyK
    exact ⟨z, hz⟩
  · intro x
    dsimp only [Formula.Realize, intervalFormula]
    simp [Relations.boundedFormula₂]
    constructor
    · intro hreal y hy0 hyx
      obtain ⟨z, hz⟩ := hreal y hy0 hyx
      refine ⟨z, ?_⟩
      simp [BoundedFormula.Realize, realize_multipleTerm, Term.realize] at hz
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, show (0 : Fin 1) = Fin.last 0 from rfl,
        Fin.snoc_last, Fin.snoc_last] at hz
      exact hz
    · intro hxH y hy0 hyx
      obtain ⟨z, hz⟩ := hxH y hy0 hyx
      refine ⟨z, ?_⟩
      simp [BoundedFormula.Realize, realize_multipleTerm, Term.realize]
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, show (0 : Fin 1) = Fin.last 0 from rfl,
        Fin.snoc_last, Fin.snoc_last]
      exact hz
