import OMAStatements.S_mo_498565

namespace OMA.S_mo_498565_Proof

open OMA.S_mo_498565 Polynomial

/-! ### 1. Conjugation invariance of `extCount` -/

private lemma extCount_conj {n : ℕ} (σ γ : Equiv.Perm (Fin n)) :
    extCount n (γ * σ * γ⁻¹) = extCount n σ := by
  unfold extCount
  refine Finset.card_bij (fun τ _ => γ⁻¹ * τ * γ) ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    intro i
    have h := hτ (γ i)
    constructor
    · intro heq
      apply h.1
      have := congrArg γ heq
      simpa [Equiv.Perm.mul_apply] using this
    · intro heq
      apply h.2
      have := congrArg γ heq
      simpa [Equiv.Perm.mul_apply] using this
  · intro τ₁ _ τ₂ _ h
    have := congrArg (fun x => γ * x * γ⁻¹) h
    simpa [mul_assoc] using this
  · intro τ hτ
    refine ⟨γ * τ * γ⁻¹, ?_, by simp [mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    intro i
    have h := hτ (γ⁻¹ i)
    constructor
    · intro heq
      apply h.1
      have := congrArg (fun x => γ⁻¹ x) heq
      simpa [Equiv.Perm.mul_apply] using this
    · intro heq
      apply h.2
      have := congrArg (fun x => γ⁻¹ x) heq
      simpa [Equiv.Perm.mul_apply] using this

private lemma extCount_eq_of_cycleType_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : σ.cycleType = τ.cycleType) : extCount n σ = extCount n τ := by
  have hconj : IsConj σ τ := Equiv.Perm.isConj_iff_cycleType_eq.mpr h
  rcases hconj with ⟨γ, hγ⟩
  have hτ : τ = (γ : Equiv.Perm (Fin n)) * σ * (γ : Equiv.Perm (Fin n))⁻¹ := by
    have hmul : (γ : Equiv.Perm (Fin n)) * σ = τ * (γ : Equiv.Perm (Fin n)) := hγ
    have := congrArg (fun x => x * (γ : Equiv.Perm (Fin n))⁻¹) hmul
    simpa [mul_assoc] using this.symm
  rw [hτ, extCount_conj σ (γ : Equiv.Perm (Fin n))]

/-! ### 2. Rook polynomial and inclusion–exclusion -/

private def ValidState {α : Type*} (σ : Equiv.Perm α) (f : α → Fin 3) : Prop :=
  ∀ i, ¬ (f i = 2 ∧ f (σ i) = 1)

private instance {α : Type*} [Fintype α] (σ : Equiv.Perm α) (f : α → Fin 3) :
    Decidable (ValidState σ f) := by
  unfold ValidState
  infer_instance

private def wt {α : Type*} [Fintype α] (f : α → Fin 3) : ℕ :=
  (Finset.univ.filter (fun i => f i ≠ 0)).card

private noncomputable def rookPoly {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : Polynomial ℤ :=
  ∑ f : α → Fin 3, if ValidState σ f then (X : Polynomial ℤ) ^ wt f else 0

private lemma rookPoly_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    rookPoly (e.permCongr σ) = rookPoly σ := by
  unfold rookPoly
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin 3))) _ _ (fun f => ?_)
  have hvalid : ValidState (e.permCongr σ) (f ∘ e.symm) ↔ ValidState σ f := by
    constructor
    · intro h i
      have hi := h (e i)
      simpa [Equiv.permCongr_apply] using hi
    · intro h b
      have hb := h (e.symm b)
      simpa [Equiv.permCongr_apply] using hb
  have hwt : wt (f ∘ e.symm) = wt f := by
    unfold wt
    refine Finset.card_bij (fun b _ => e.symm b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hb ⊢
      exact hb
    · intro b₁ _ b₂ _ h
      exact e.symm.injective h
    · intro a ha
      refine ⟨e a, ?_, e.symm_apply_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ha ⊢
      simpa using ha
  change (if ValidState σ f then (X : Polynomial ℤ) ^ wt f else 0) =
    if ValidState (e.permCongr σ) (f ∘ e.symm) then (X : Polynomial ℤ) ^ wt (f ∘ e.symm) else 0
  simp only [hvalid, hwt]

private lemma rookPoly_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    rookPoly (Equiv.Perm.sumCongr σ τ) = rookPoly σ * rookPoly τ := by
  unfold rookPoly
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β (Fin 3)) _ _ (fun f => ?_)
  have hvalid : ValidState (Equiv.Perm.sumCongr σ τ) f ↔
      ValidState σ (f ∘ Sum.inl) ∧ ValidState τ (f ∘ Sum.inr) := by
    constructor
    · intro h
      exact ⟨fun a => h (Sum.inl a), fun b => h (Sum.inr b)⟩
    · rintro ⟨h1, h2⟩ (a | b)
      · exact h1 a
      · exact h2 b
  have hwt : wt f = wt (f ∘ Sum.inl) + wt (f ∘ Sum.inr) := by
    unfold wt
    have hdisj : Disjoint
        ((Finset.univ.filter (fun a : α => f (Sum.inl a) ≠ 0)).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter (fun b : β => f (Sum.inr b) ≠ 0)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨a, _, rfl⟩
      rcases hx2 with ⟨b, _, h⟩
      cases h
    have hunion : Finset.univ.filter (fun x : α ⊕ β => f x ≠ 0) =
        ((Finset.univ.filter (fun a : α => f (Sum.inl a) ≠ 0)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter (fun b : β => f (Sum.inr b) ≠ 0)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext (a | b) <;> simp
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    rfl
  change (if ValidState (Equiv.Perm.sumCongr σ τ) f then (X : Polynomial ℤ) ^ wt f else 0) =
    (if ValidState σ (f ∘ Sum.inl) then (X : Polynomial ℤ) ^ wt (f ∘ Sum.inl) else 0) *
    (if ValidState τ (f ∘ Sum.inr) then (X : Polynomial ℤ) ^ wt (f ∘ Sum.inr) else 0)
  simp only [hvalid, hwt]
  by_cases h1 : ValidState σ (f ∘ Sum.inl) <;> by_cases h2 : ValidState τ (f ∘ Sum.inr) <;>
    simp [h1, h2, pow_add]

private lemma card_perm_extending {n : ℕ} (S : Finset (Fin n)) (φ : {i // i ∈ S} ↪ Fin n) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      ∀ (i : Fin n) (hi : i ∈ S), τ i = φ ⟨i, hi⟩)).card = (n - S.card).factorial := by
  let T : Finset (Fin n) := Finset.univ.image φ
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_coe]
  let e : {τ : Equiv.Perm (Fin n) // ∀ (i : Fin n) (hi : i ∈ S), τ i = φ ⟨i, hi⟩} ≃
      ({i : Fin n // i ∉ S} ≃ {j : Fin n // j ∉ T}) :=
    { toFun := fun ⟨τ, hτ⟩ =>
        { toFun := fun ⟨i, hi⟩ => ⟨τ i, by
            intro hmem
            simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨⟨k, hk⟩, hφ⟩
            have : τ i = τ k := by rw [← hφ, hτ k hk]
            exact hi (τ.injective this ▸ hk)⟩
          invFun := fun ⟨j, hj⟩ => ⟨τ.symm j, by
            intro hmem
            apply hj
            simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨⟨τ.symm j, hmem⟩, by rw [← hτ _ hmem, Equiv.apply_symm_apply]⟩⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (τ.symm_apply_apply i)
          right_inv := fun ⟨j, _⟩ => Subtype.ext (τ.apply_symm_apply j) }
      invFun := fun ψ =>
        ⟨{ toFun := fun i => if hi : i ∈ S then φ ⟨i, hi⟩ else (ψ ⟨i, hi⟩).val
           invFun := fun j =>
             if hj : j ∈ T then
               ((Finset.mem_image.mp hj).choose).val
             else
               (ψ.symm ⟨j, hj⟩).val
           left_inv := fun i => by
             by_cases hi : i ∈ S
             · simp only [hi, ↓reduceDIte]
               have hmem : φ ⟨i, hi⟩ ∈ T := Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
               simp only [hmem, ↓reduceDIte]
               have hspec := (Finset.mem_image.mp hmem).choose_spec.2
               exact congrArg Subtype.val (φ.injective hspec)
             · simp only [hi, ↓reduceDIte]
               have hnot : (ψ ⟨i, hi⟩).val ∉ T := (ψ ⟨i, hi⟩).property
               simp only [hnot, ↓reduceDIte]
               have := ψ.symm_apply_apply ⟨i, hi⟩
               exact congrArg Subtype.val this
           right_inv := fun j => by
             by_cases hj : j ∈ T
             · simp only [hj, ↓reduceDIte]
               have hspec := (Finset.mem_image.mp hj).choose_spec.2
               have hmem : ((Finset.mem_image.mp hj).choose).val ∈ S :=
                 ((Finset.mem_image.mp hj).choose).property
               simp only [hmem, ↓reduceDIte]
               exact hspec
             · simp only [hj, ↓reduceDIte]
               have hnot : (ψ.symm ⟨j, hj⟩).val ∉ S := (ψ.symm ⟨j, hj⟩).property
               simp only [hnot, ↓reduceDIte]
               have := ψ.apply_symm_apply ⟨j, hj⟩
               exact congrArg Subtype.val this },
          fun i hi => by simp [hi]⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        apply Subtype.ext
        ext i
        by_cases hi : i ∈ S <;> simp [hi, hτ]
      right_inv := fun ψ => by
        ext ⟨i, hi⟩
        simp [hi] }
  have h1 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      ∀ (i : Fin n) (hi : i ∈ S), τ i = φ ⟨i, hi⟩)).card =
      Fintype.card ({i : Fin n // i ∉ S} ≃ {j : Fin n // j ∉ T}) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  rw [h1]
  have hc1 : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hc2 : Fintype.card {j : Fin n // j ∉ T} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hTcard]
  have heq : {i : Fin n // i ∉ S} ≃ {j : Fin n // j ∉ T} :=
    Fintype.equivOfCardEq (hc1.trans hc2.symm)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm), Fintype.card_perm, hc1]

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma card_perm_matching_state {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin 3)
    (hf : ValidState σ f) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      (∀ i, f i = 1 → τ i = i) ∧ (∀ i, f i = 2 → τ i = σ i))).card =
    (n - wt f).factorial := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => f i ≠ 0)
  let φ : {i // i ∈ S} ↪ Fin n :=
    ⟨fun x => if f x.1 = 1 then x.1 else σ x.1, by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have h3 (a : Fin n) (ha : f a ≠ 0) : f a = 1 ∨ f a = 2 := by
        rcases fin3_cases (f a) with h | h | h
        · exact absurd h ha
        · exact Or.inl h
        · exact Or.inr h
      rcases h3 i hi with hi1 | hi2 <;> rcases h3 j hj with hj1 | hj2
      · simp only [hi1, hj1, ↓reduceIte] at hij
        exact Subtype.ext hij
      · simp only [hi1, hj2, (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte] at hij
        exfalso
        exact hf j ⟨hj2, hij ▸ hi1⟩
      · simp only [hi2, hj1, (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte] at hij
        exfalso
        exact hf i ⟨hi2, hij.symm ▸ hj1⟩
      · simp only [hi2, hj2, (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte] at hij
        exact Subtype.ext (σ.injective hij)⟩
  have hfilter : Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      (∀ i, f i = 1 → τ i = i) ∧ (∀ i, f i = 2 → τ i = σ i)) =
      Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      ∀ (i : Fin n) (hi : i ∈ S), τ i = φ ⟨i, hi⟩) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      change τ i = if f i = 1 then i else σ i
      by_cases hfi : f i = 1
      · simp [hfi, h1 i hfi]
      · have hfi2 : f i = 2 := by
          rcases fin3_cases (f i) with h | h | h
          · exact absurd h hi
          · exact absurd h hfi
          · exact h
        simp [hfi, h2 i hfi2]
    · intro h
      constructor
      · intro i hi1
        have hiS : i ∈ S := by simp [S, hi1]
        have := h i hiS
        change τ i = (if f i = 1 then i else σ i) at this
        simpa [hi1] using this
      · intro i hi2
        have hiS : i ∈ S := by simp [S, hi2]
        have := h i hiS
        change τ i = (if f i = 1 then i else σ i) at this
        simpa [hi2, (by decide : (2 : Fin 3) ≠ 1)] using this
  rw [hfilter]
  exact card_perm_extending S φ

private lemma extCount_eq_rookPoly_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) :
    (extCount n σ : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * ((n - k).factorial : ℤ) * (rookPoly σ).coeff k := by
  have h1 : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * ((n - k).factorial : ℤ) * (rookPoly σ).coeff k =
      ∑ f : Fin n → Fin 3,
        if ValidState σ f then (-1 : ℤ) ^ wt f * ((n - wt f).factorial : ℤ) else 0 := by
    simp only [rookPoly, Polynomial.finsetSum_coeff]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    by_cases hf : ValidState σ f
    · simp only [hf, ↓reduceIte, Polynomial.coeff_X_pow]
      have hwt_lt : wt f ∈ Finset.range (n + 1) := by
        rw [Finset.mem_range]
        have : wt f ≤ n := by
          calc wt f ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := Finset.card_fin n
        omega
      rw [Finset.sum_eq_single (wt f)]
      · simp
      · intro k _ hne
        simp [hne]
      · intro hnot
        exact absurd hwt_lt hnot
    · simp [hf]
  rw [h1]
  have h2 : ∑ f : Fin n → Fin 3,
      (if ValidState σ f then (-1 : ℤ) ^ wt f * ((n - wt f).factorial : ℤ) else 0) =
      ∑ f : Fin n → Fin 3,
        ∑ τ : Equiv.Perm (Fin n),
          if (∀ i, f i = 1 → τ i = i) ∧ (∀ i, f i = 2 → τ i = σ i) then
            (-1 : ℤ) ^ wt f
          else 0 := by
    refine Finset.sum_congr rfl (fun f _ => ?_)
    by_cases hf : ValidState σ f
    · simp only [hf, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [card_perm_matching_state σ f hf]
    · simp only [hf, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro τ _
      split_ifs with hτ
      · exfalso
        apply hf
        intro i ⟨hi2, hi1⟩
        have h1' := hτ.2 i hi2
        have h2' := hτ.1 (σ i) hi1
        exact hσ i (τ.injective (h2'.trans h1'.symm))
      · rfl
  rw [h2, Finset.sum_comm]
  unfold extCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  have hprod : ∑ f : Fin n → Fin 3,
      (if (∀ i, f i = 1 → τ i = i) ∧ (∀ i, f i = 2 → τ i = σ i) then (-1 : ℤ) ^ wt f else 0) =
      ∏ i : Fin n, ∑ c : Fin 3,
        if (c = 1 → τ i = i) ∧ (c = 2 → τ i = σ i) then (if c = 0 then (1 : ℤ) else -1) else 0 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    by_cases hcond : (∀ i, f i = 1 → τ i = i) ∧ (∀ i, f i = 2 → τ i = σ i)
    · rw [if_pos hcond]
      have hprod_cond : ∀ i, (f i = 1 → τ i = i) ∧ (f i = 2 → τ i = σ i) :=
        fun i => ⟨hcond.1 i, hcond.2 i⟩
      have hrhs : (∏ i : Fin n,
          if (f i = 1 → τ i = i) ∧ (f i = 2 → τ i = σ i) then
            if f i = 0 then (1 : ℤ) else -1
          else 0) = ∏ i : Fin n, (if f i = 0 then (1 : ℤ) else -1) :=
        Finset.prod_congr rfl (fun i _ => if_pos (hprod_cond i))
      rw [hrhs]
      have hpow : ∏ i : Fin n, (if f i = 0 then (1 : ℤ) else -1) = (-1 : ℤ) ^ wt f := by
        unfold wt
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      exact hpow.symm
    · simp only [hcond, ↓reduceIte]
      symm
      have hex : ∃ i, ¬ ((f i = 1 → τ i = i) ∧ (f i = 2 → τ i = σ i)) := by
        by_contra hall
        push Not at hall
        exact hcond ⟨fun i => (hall i).1, fun i => (hall i).2⟩
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hprod]
  have hfac : ∀ i : Fin n,
      (∑ c : Fin 3,
        if (c = 1 → τ i = i) ∧ (c = 2 → τ i = σ i) then (if c = 0 then (1 : ℤ) else -1) else 0) =
      if τ i ≠ i ∧ τ i ≠ σ i then 1 else 0 := by
    intro i
    rw [Fin.sum_univ_three]
    by_cases h1 : τ i = i
    · simp [h1, (hσ i).symm]
    · by_cases h2 : τ i = σ i
      · simp [h2, hσ i]
      · simp [h1, h2]
  simp_rw [hfac]
  by_cases hall : ∀ i, τ i ≠ i ∧ τ i ≠ σ i
  · simp [hall]
  · simp only [hall, ↓reduceIte, Nat.cast_zero]
    push Not at hall
    rcases hall with ⟨i, hi⟩
    have hnot : ¬ (τ i ≠ i ∧ τ i ≠ σ i) := by tauto
    symm
    apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
    exact if_neg hnot

/-! ### 3. Transfer-matrix trace formula for a single cycle -/

private def cyclePerm (L : ℕ) [NeZero L] : Equiv.Perm (Fin L) :=
  Equiv.addRight (1 : Fin L)

private noncomputable def stepMat : Matrix (Fin 3) (Fin 3) (Polynomial ℤ) :=
  Matrix.of fun u v =>
    if u = 2 ∧ v = 1 then 0 else if v = 0 then 1 else X

private lemma stepMat_pow_entry (k : ℕ) (u v : Fin 3) :
    (stepMat ^ (k + 1)) u v =
      ∑ f : Fin (k + 1) → Fin 3,
        if f 0 = u ∧
            (∀ (i : Fin k), ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧
            ¬ (f (Fin.last k) = 2 ∧ v = 1) then
          (if v = 0 then 1 else (X : Polynomial ℤ)) *
          ∏ i : Fin k, (if f i.succ = 0 then 1 else (X : Polynomial ℤ))
        else 0 := by
  induction k generalizing u v with
  | zero =>
    simp only [zero_add, pow_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [Fintype.sum_eq_single (fun _ => u)]
    · by_cases h : u = 2 ∧ v = 1 <;> simp [stepMat, h]
    · intro f hf
      have hne : f 0 ≠ u := by
        intro h
        apply hf
        funext x
        fin_cases x
        exact h
      simp [hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have hsum : ∑ w : Fin 3,
        (∑ f : Fin (k + 1) → Fin 3,
          if f 0 = u ∧ (∀ i : Fin k, ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧
              ¬ (f (Fin.last k) = 2 ∧ w = 1) then
            (if w = 0 then 1 else (X : Polynomial ℤ)) *
            ∏ i : Fin k, (if f i.succ = 0 then 1 else (X : Polynomial ℤ))
          else 0) * stepMat w v =
        ∑ p : (Fin (k + 1) → Fin 3) × Fin 3,
          if p.1 0 = u ∧ (∀ i : Fin k, ¬ (p.1 i.castSucc = 2 ∧ p.1 i.succ = 1)) ∧
              ¬ (p.1 (Fin.last k) = 2 ∧ p.2 = 1) ∧ ¬ (p.2 = 2 ∧ v = 1) then
            (if v = 0 then 1 else (X : Polynomial ℤ)) *
            ((if p.2 = 0 then 1 else (X : Polynomial ℤ)) *
              ∏ i : Fin k, (if p.1 i.succ = 0 then 1 else (X : Polynomial ℤ)))
          else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl (fun ⟨f, w⟩ _ => ?_)
      simp only [stepMat, Matrix.of_apply]
      by_cases h1 : f 0 = u ∧ (∀ i : Fin k, ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧
          ¬ (f (Fin.last k) = 2 ∧ w = 1)
      · by_cases h2 : w = 2 ∧ v = 1
        · simp [h1, h2]
        · have h12 : f 0 = u ∧ (∀ i : Fin k, ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧
              ¬ (f (Fin.last k) = 2 ∧ w = 1) ∧ ¬ (w = 2 ∧ v = 1) :=
            ⟨h1.1, h1.2.1, h1.2.2, h2⟩
          rw [if_pos h1, if_neg h2, if_pos h12]
          ring
      · have h1' : ¬ (f 0 = u ∧ (∀ i : Fin k, ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧
            ¬ (f (Fin.last k) = 2 ∧ w = 1) ∧ ¬ (w = 2 ∧ v = 1)) := by tauto
        rw [if_neg h1, zero_mul, if_neg h1']
    rw [hsum]
    let e : ((Fin (k + 1) → Fin 3) × Fin 3) ≃ (Fin (k + 2) → Fin 3) :=
      { toFun := fun ⟨f, w⟩ => Fin.snoc (α := fun _ => Fin 3) f w
        invFun := fun g => (Fin.init g, g (Fin.last (k + 1)))
        left_inv := fun ⟨f, w⟩ => by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun g => Fin.snoc_init_self g }
    refine Fintype.sum_equiv e _ _ (fun ⟨f, w⟩ => ?_)
    let g : Fin (k + 2) → Fin 3 := Fin.snoc (α := fun _ => Fin 3) f w
    change (if f 0 = u ∧ (∀ i : Fin k, ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧
        ¬ (f (Fin.last k) = 2 ∧ w = 1) ∧ ¬ (w = 2 ∧ v = 1) then
        (if v = 0 then 1 else (X : Polynomial ℤ)) *
        ((if w = 0 then 1 else (X : Polynomial ℤ)) *
          ∏ i : Fin k, (if f i.succ = 0 then 1 else (X : Polynomial ℤ))) else 0) =
      if g 0 = u ∧
          (∀ i : Fin (k + 1), ¬ (g i.castSucc = 2 ∧ g i.succ = 1)) ∧
          ¬ (g (Fin.last (k + 1)) = 2 ∧ v = 1) then
        (if v = 0 then 1 else (X : Polynomial ℤ)) *
        ∏ i : Fin (k + 1), (if g i.succ = 0 then 1 else (X : Polynomial ℤ)) else 0
    have h0 : g 0 = f 0 := by simp [g]
    have hlast : g (Fin.last (k + 1)) = w := by simp [g, Fin.snoc_last]
    have hsnoc_succ (i : Fin k) : g i.castSucc.succ = f i.succ := by
      have hidx : i.castSucc.succ = i.succ.castSucc := (Fin.castSucc_succ i).symm
      simp only [g, hidx, Fin.snoc_castSucc]
    have hall : (∀ i : Fin (k + 1), ¬ (g i.castSucc = 2 ∧ g i.succ = 1)) ↔
        (∀ i : Fin k, ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧ ¬ (f (Fin.last k) = 2 ∧ w = 1) := by
      rw [Fin.forall_fin_succ']
      constructor
      · rintro ⟨hmid, hend⟩
        refine ⟨fun i => ?_, ?_⟩
        · have := hmid i
          simpa [g, Fin.snoc_castSucc, hsnoc_succ i] using this
        · simpa [g, Fin.snoc_castSucc, Fin.snoc_last] using hend
      · rintro ⟨hmid, hend⟩
        refine ⟨fun i => ?_, ?_⟩
        · have := hmid i
          simpa [g, Fin.snoc_castSucc, hsnoc_succ i] using this
        · simpa [g, Fin.snoc_castSucc, Fin.snoc_last] using hend
    have hprod : ∏ i : Fin (k + 1), (if g i.succ = 0 then 1 else (X : Polynomial ℤ)) =
        (if w = 0 then 1 else (X : Polynomial ℤ)) *
        ∏ i : Fin k, (if f i.succ = 0 then 1 else (X : Polynomial ℤ)) := by
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · simp [g, Fin.snoc_last]
      · refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [hsnoc_succ i]
    simp only [h0, hlast, hall, hprod]
    by_cases hc : f 0 = u ∧ (∀ i : Fin k, ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧
        ¬ (f (Fin.last k) = 2 ∧ w = 1) ∧ ¬ (w = 2 ∧ v = 1)
    · rcases hc with ⟨c1, c2, c3, c4⟩
      simp [c1, c2, c3, c4]
    · have hc' : ¬ (f 0 = u ∧ ((∀ i : Fin k, ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧
          ¬ (f (Fin.last k) = 2 ∧ w = 1)) ∧ ¬ (w = 2 ∧ v = 1)) := by tauto
      rw [if_neg hc, if_neg hc']

private lemma rookPoly_cyclePerm (L : ℕ) (hL : 2 ≤ L) [NeZero L] :
    rookPoly (cyclePerm L) = Matrix.trace (stepMat ^ L) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [stepMat_pow_entry]
  rw [Finset.sum_comm]
  unfold rookPoly
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.sum_eq_single (f 0)]
  · have h1_val : (1 : Fin (k + 1)).val = 1 := by
      have : 1 % (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      simpa [Fin.val_one'] using this
    have hvalid : ValidState (cyclePerm (k + 1)) f ↔
        (∀ i : Fin k, ¬ (f i.castSucc = 2 ∧ f i.succ = 1)) ∧
        ¬ (f (Fin.last k) = 2 ∧ f 0 = 1) := by
      unfold ValidState cyclePerm
      rw [Fin.forall_fin_succ']
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => ?_, ?_⟩
        · have hi := h1 i
          have hadd : i.castSucc + (1 : Fin (k + 1)) = i.succ := by
            ext
            simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ, h1_val]
            exact Nat.mod_eq_of_lt (by omega)
          change ¬ (f i.castSucc = 2 ∧ f (i.castSucc + 1) = 1) at hi
          simpa [hadd] using hi
        · have hadd : Fin.last k + (1 : Fin (k + 1)) = 0 := by
            ext
            simp
          change ¬ (f (Fin.last k) = 2 ∧ f (Fin.last k + 1) = 1) at h2
          simpa [hadd] using h2
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => ?_, ?_⟩
        · have hi := h1 i
          have hadd : i.castSucc + (1 : Fin (k + 1)) = i.succ := by
            ext
            simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ, h1_val]
            exact Nat.mod_eq_of_lt (by omega)
          change ¬ (f i.castSucc = 2 ∧ f (i.castSucc + 1) = 1)
          simpa [hadd] using hi
        · have hadd : Fin.last k + (1 : Fin (k + 1)) = 0 := by
            ext
            simp
          change ¬ (f (Fin.last k) = 2 ∧ f (Fin.last k + 1) = 1)
          simpa [hadd] using h2
    have hpow : (if f 0 = 0 then 1 else (X : Polynomial ℤ)) *
        ∏ i : Fin k, (if f i.succ = 0 then 1 else (X : Polynomial ℤ)) =
        (X : Polynomial ℤ) ^ wt f := by
      rw [← Fin.prod_univ_succ (fun i => if f i = 0 then (1 : Polynomial ℤ) else X)]
      unfold wt
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    simp only [hvalid, hpow, true_and]
  · intro u _ hu
    simp [Ne.symm hu]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-! ### 4. Cycle-type computations for `cyclePerm`, `sumCongr`, and `permCongr` -/

private lemma cyclePerm_ne_self (L : ℕ) (hL : 2 ≤ L) [NeZero L] (x : Fin L) :
    cyclePerm L x ≠ x := by
  change x + (1 : Fin L) ≠ x
  intro h
  have h0 : (1 : Fin L) = 0 := by simpa using congrArg (fun z => z - x) h
  have hv := congrArg Fin.val h0
  have h1 : (1 : Fin L).val = 1 := by
    have : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [Fin.val_one'] using this
  rw [h1] at hv
  simp at hv

private lemma cyclePerm_isCycle (L : ℕ) (hL : 2 ≤ L) [NeZero L] :
    (cyclePerm L).IsCycle := by
  refine ⟨0, cyclePerm_ne_self L hL 0, ?_⟩
  intro x _
  refine ⟨(x.val : ℤ), ?_⟩
  rw [zpow_natCast]
  have hpow : ∀ m : ℕ, ((cyclePerm L) ^ m) 0 = Fin.ofNat L m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change Fin.ofNat L m + 1 = Fin.ofNat L (m + 1)
      ext
      have h1 : (1 : Fin L).val = 1 := by
        have : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
        simpa [Fin.val_one'] using this
      simp [Fin.val_add, Nat.add_mod]
  rw [hpow]
  ext
  simp

private lemma cyclePerm_cycleType (L : ℕ) (hL : 2 ≤ L) [NeZero L] :
    (cyclePerm L).cycleType = {L} := by
  have hcyc := cyclePerm_isCycle L hL
  rw [hcyc.cycleType]
  have hsupp : (cyclePerm L).support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, cyclePerm_ne_self L hL x]
  rw [hsupp, Finset.card_univ, Fintype.card_fin]

private lemma cycleType_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  let f : α ≃ {b : β // True} := e.trans (Equiv.subtypeUnivEquiv (fun _ => True.intro)).symm
  have heq : e.permCongr σ = σ.extendDomain f := by
    ext b
    simp [f, Equiv.permCongr_apply, Equiv.Perm.extendDomain_apply_subtype]
  rw [heq, Equiv.Perm.cycleType_extendDomain]

private lemma sumCongr_cycleType {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    (Equiv.Perm.sumCongr σ τ).cycleType = σ.cycleType + τ.cycleType := by
  have h1 : Equiv.Perm.sumCongr σ τ =
      Equiv.Perm.sumCongr σ 1 * Equiv.Perm.sumCongr 1 τ := by
    ext (a | b) <;> simp
  have hdisj : Equiv.Perm.Disjoint (Equiv.Perm.sumCongr σ 1) (Equiv.Perm.sumCongr 1 τ) := by
    intro x
    rcases x with a | b
    · right; rfl
    · left; rfl
  rw [h1, hdisj.cycleType_mul]
  have hL : (Equiv.Perm.sumCongr σ (1 : Equiv.Perm β)).cycleType = σ.cycleType := by
    let f : α ≃ {x : α ⊕ β // x.isLeft} :=
      { toFun := fun a => ⟨Sum.inl a, rfl⟩
        invFun := fun ⟨x, hx⟩ =>
          match x, hx with
          | Sum.inl a, _ => a
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, hx⟩ => by
          cases x with
          | inl a => rfl
          | inr b => cases hx }
    have heq : Equiv.Perm.sumCongr σ (1 : Equiv.Perm β) = σ.extendDomain f := by
      ext (a | b)
      · have hmem : (Sum.inl a : α ⊕ β).isLeft = true := rfl
        change Sum.inl (σ a) = (σ.extendDomain f) (Sum.inl a)
        rw [Equiv.Perm.extendDomain_apply_subtype σ f hmem]
        rfl
      · have hnot : ¬ ((Sum.inr b : α ⊕ β).isLeft = true) := by simp
        change Sum.inr b = (σ.extendDomain f) (Sum.inr b)
        rw [Equiv.Perm.extendDomain_apply_not_subtype σ f hnot]
    rw [heq, Equiv.Perm.cycleType_extendDomain]
  have hR : (Equiv.Perm.sumCongr (1 : Equiv.Perm α) τ).cycleType = τ.cycleType := by
    let f : β ≃ {x : α ⊕ β // x.isRight} :=
      { toFun := fun b => ⟨Sum.inr b, rfl⟩
        invFun := fun ⟨x, hx⟩ =>
          match x, hx with
          | Sum.inr b, _ => b
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, hx⟩ => by
          cases x with
          | inl a => cases hx
          | inr b => rfl }
    have heq : Equiv.Perm.sumCongr (1 : Equiv.Perm α) τ = τ.extendDomain f := by
      ext (a | b)
      · have hnot : ¬ ((Sum.inl a : α ⊕ β).isRight = true) := by simp
        change Sum.inl a = (τ.extendDomain f) (Sum.inl a)
        rw [Equiv.Perm.extendDomain_apply_not_subtype τ f hnot]
      · have hmem : (Sum.inr b : α ⊕ β).isRight = true := rfl
        change Sum.inr (τ b) = (τ.extendDomain f) (Sum.inr b)
        rw [Equiv.Perm.extendDomain_apply_subtype τ f hmem]
        rfl
    rw [heq, Equiv.Perm.cycleType_extendDomain]
  rw [hL, hR]

/-! ### 5. Fast evaluation of `Matrix.trace (stepMat ^ L)` and `extCount` -/

private def pAdd (a b : List ℤ) : List ℤ :=
  match a, b with
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: pAdd as bs

private def pScale (c : ℤ) (a : List ℤ) : List ℤ :=
  a.map (c * ·)

private def pMul (a b : List ℤ) : List ℤ :=
  match a with
  | [] => []
  | c :: cs => pAdd (pScale c b) (0 :: pMul cs b)

private noncomputable def evalP : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => C c + X * evalP cs

private lemma evalP_pAdd (a b : List ℤ) : evalP (pAdd a b) = evalP a + evalP b := by
  induction a generalizing b with
  | nil => simp [pAdd, evalP]
  | cons a as ih =>
    cases b with
    | nil => simp [pAdd, evalP]
    | cons b bs =>
      simp only [pAdd, evalP, map_add, ih]
      ring

private lemma evalP_pScale (c : ℤ) (a : List ℤ) : evalP (pScale c a) = C c * evalP a := by
  induction a with
  | nil => simp [pScale, evalP]
  | cons a as ih =>
    change evalP ((c * a) :: pScale c as) = C c * evalP (a :: as)
    simp only [evalP, map_mul, ih]
    ring

private lemma evalP_pMul (a b : List ℤ) : evalP (pMul a b) = evalP a * evalP b := by
  induction a with
  | nil => simp [pMul, evalP]
  | cons c cs ih =>
    simp only [pMul, evalP_pAdd, evalP_pScale, evalP, map_zero, zero_add, ih]
    ring

private lemma coeff_evalP (a : List ℤ) (k : ℕ) : (evalP a).coeff k = a.getD k 0 := by
  induction a generalizing k with
  | nil => simp [evalP]
  | cons c cs ih =>
    cases k with
    | zero => simp [evalP]
    | succ k =>
      simp only [evalP, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih]
      rfl

private def stepMatL : Matrix (Fin 3) (Fin 3) (List ℤ) :=
  Matrix.of fun u v =>
    if u = 2 ∧ v = 1 then [] else if v = 0 then [1] else [0, 1]

private def matMulL (A B : Matrix (Fin 3) (Fin 3) (List ℤ)) : Matrix (Fin 3) (Fin 3) (List ℤ) :=
  Matrix.of fun i j =>
    pAdd (pMul (A i 0) (B 0 j)) (pAdd (pMul (A i 1) (B 1 j)) (pMul (A i 2) (B 2 j)))

private def matPowL (A : Matrix (Fin 3) (Fin 3) (List ℤ)) : ℕ → Matrix (Fin 3) (Fin 3) (List ℤ)
  | 0 => Matrix.of fun i j => if i = j then [1] else []
  | n + 1 => matMulL (matPowL A n) A

private def traceL (A : Matrix (Fin 3) (Fin 3) (List ℤ)) : List ℤ :=
  pAdd (A 0 0) (pAdd (A 1 1) (A 2 2))

private lemma evalP_stepMatL (u v : Fin 3) : evalP (stepMatL u v) = stepMat u v := by
  fin_cases u <;> fin_cases v <;> simp [stepMatL, stepMat, evalP]

private lemma evalP_matMulL (A B : Matrix (Fin 3) (Fin 3) (List ℤ)) (i j : Fin 3) :
    evalP (matMulL A B i j) =
      (Matrix.of (fun a b => evalP (A a b)) * Matrix.of (fun a b => evalP (B a b))) i j := by
  simp only [matMulL, Matrix.of_apply, evalP_pAdd, evalP_pMul, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma evalP_matPowL (L : ℕ) (i j : Fin 3) :
    evalP (matPowL stepMatL L i j) = (stepMat ^ L) i j := by
  induction L generalizing i j with
  | zero =>
    by_cases h : i = j <;> simp [matPowL, evalP, h]
  | succ L ih =>
    rw [matPowL, evalP_matMulL, pow_succ]
    have hA : Matrix.of (fun a b => evalP (matPowL stepMatL L a b)) = stepMat ^ L := by
      apply Matrix.ext
      intro a b
      exact ih a b
    have hB : Matrix.of (fun a b => evalP (stepMatL a b)) = stepMat := by
      apply Matrix.ext
      intro a b
      exact evalP_stepMatL a b
    rw [hA, hB]

private lemma evalP_traceL_pow (L : ℕ) :
    evalP (traceL (matPowL stepMatL L)) = Matrix.trace (stepMat ^ L) := by
  simp only [traceL, evalP_pAdd, evalP_matPowL, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  ring

private def cyclePolyL (L : ℕ) : List ℤ := traceL (matPowL stepMatL L)

private def blocksPolyL : List ℕ → List ℤ
  | [] => [1]
  | L :: ls => pMul (cyclePolyL L) (blocksPolyL ls)

private def ieEval (n : ℕ) (p : List ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n - k).factorial : ℤ) * p.getD k 0

private lemma ieEval_eq_extCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i)
    (p : List ℤ) (hp : rookPoly σ = evalP p) :
    (extCount n σ : ℤ) = ieEval n p := by
  rw [extCount_eq_rookPoly_sum σ hσ, hp, ieEval]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [coeff_evalP]

/-! ### 6. Building block-diagonal cycle representatives -/

private lemma exists_blockPerm (ls : List ℕ) (hls : ∀ L ∈ ls, 2 ≤ L) :
    ∃ σ : Equiv.Perm (Fin ls.sum),
      (∀ i, σ i ≠ i) ∧
      σ.cycleType = (ls : Multiset ℕ) ∧
      rookPoly σ = evalP (blocksPolyL ls) := by
  induction ls with
  | nil =>
    refine ⟨1, fun i => Fin.elim0 i, ?_, ?_⟩
    · exact Equiv.Perm.cycleType_one
    · change (∑ f : Fin 0 → Fin 3, if ValidState (1 : Equiv.Perm (Fin 0)) f then
          (X : Polynomial ℤ) ^ wt f else 0) = evalP (blocksPolyL [])
      rw [Finset.sum_eq_single (a := (Fin.elim0 : Fin 0 → Fin 3))]
      · simp [blocksPolyL, evalP, ValidState, wt]
      · intro f _ hf
        exact absurd (funext fun i => Fin.elim0 i) hf
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
  | cons L ls ih =>
    have hL : 2 ≤ L := hls L (by simp)
    have hls' : ∀ M ∈ ls, 2 ≤ M := fun M hM => hls M (by simp [hM])
    obtain ⟨τ, hτ_fpf, hτ_ct, hτ_rp⟩ := ih hls'
    have : NeZero L := ⟨by omega⟩
    let e : Fin L ⊕ Fin ls.sum ≃ Fin (L + ls.sum) := finSumFinEquiv
    let σ : Equiv.Perm (Fin (L + ls.sum)) := e.permCongr (Equiv.Perm.sumCongr (cyclePerm L) τ)
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro i
      change e (Equiv.Perm.sumCongr (cyclePerm L) τ (e.symm i)) ≠ i
      intro h
      have h' : Equiv.Perm.sumCongr (cyclePerm L) τ (e.symm i) = e.symm i :=
        e.injective (h.trans (e.apply_symm_apply i).symm)
      cases hx : e.symm i with
      | inl a =>
        rw [hx] at h'
        exact cyclePerm_ne_self L hL a (Sum.inl.inj h')
      | inr b =>
        rw [hx] at h'
        exact hτ_fpf b (Sum.inr.inj h')
    · change (e.permCongr (Equiv.Perm.sumCongr (cyclePerm L) τ)).cycleType =
        L ::ₘ (ls : Multiset ℕ)
      rw [cycleType_permCongr, sumCongr_cycleType, cyclePerm_cycleType L hL, hτ_ct]
      simp
    · change rookPoly (e.permCongr (Equiv.Perm.sumCongr (cyclePerm L) τ)) =
        evalP (pMul (cyclePolyL L) (blocksPolyL ls))
      rw [rookPoly_equiv, rookPoly_sumCongr, rookPoly_cyclePerm L hL, hτ_rp, evalP_pMul,
        cyclePolyL, evalP_traceL_pow]

private lemma extCount_of_blocks {n : ℕ} (ls : List ℕ) (hls : ∀ L ∈ ls, 2 ≤ L)
    (hsum : ls.sum = n) (v : ℕ) (hv : ieEval n (blocksPolyL ls) = (v : ℤ)) :
    (∃ σ : Equiv.Perm (Fin n), (∀ i, σ i ≠ i) ∧ σ.cycleType = (ls : Multiset ℕ) ∧
      extCount n σ = v) ∧
    (∀ σ : Equiv.Perm (Fin n), σ.cycleType = (ls : Multiset ℕ) → extCount n σ = v) := by
  subst hsum
  obtain ⟨σ₀, hσ₀_fpf, hσ₀_ct, hσ₀_rp⟩ := exists_blockPerm ls hls
  have hval : extCount ls.sum σ₀ = v := by
    have h1 := ieEval_eq_extCount σ₀ hσ₀_fpf (blocksPolyL ls) hσ₀_rp
    rw [hv] at h1
    exact_mod_cast h1
  refine ⟨⟨σ₀, hσ₀_fpf, hσ₀_ct, hval⟩, fun σ hσ => ?_⟩
  rw [extCount_eq_of_cycleType_eq (hσ.trans hσ₀_ct.symm), hval]

/-! ### 7. Exact values for all 7 partitions of 8 and all 4 partitions of 7 -/

private lemma val_8_8 : ieEval 8 (blocksPolyL [8]) = 4738 := by decide
private lemma val_8_62 : ieEval 8 (blocksPolyL [6, 2]) = 4740 := by decide
private lemma val_8_53 : ieEval 8 (blocksPolyL [5, 3]) = 4738 := by decide
private lemma val_8_44 : ieEval 8 (blocksPolyL [4, 4]) = 4740 := by decide
private lemma val_8_422 : ieEval 8 (blocksPolyL [4, 2, 2]) = 4744 := by decide
private lemma val_8_332 : ieEval 8 (blocksPolyL [3, 3, 2]) = 4740 := by decide
private lemma val_8_2222 : ieEval 8 (blocksPolyL [2, 2, 2, 2]) = 4752 := by decide

private lemma val_7_7 : ieEval 7 (blocksPolyL [7]) = 579 := by decide
private lemma val_7_52 : ieEval 7 (blocksPolyL [5, 2]) = 580 := by decide
private lemma val_7_43 : ieEval 7 (blocksPolyL [4, 3]) = 578 := by decide
private lemma val_7_322 : ieEval 7 (blocksPolyL [3, 2, 2]) = 580 := by decide

/-! ### 8. Classification of partitions of 8 and 7 into parts ≥ 2 -/

private lemma sorted_list_sum_8 (l : List ℕ) (h2 : ∀ m ∈ l, 2 ≤ m)
    (hsort : l.Pairwise (· ≤ ·)) (hsum : l.sum = 8) :
    l = [8] ∨ l = [2, 6] ∨ l = [3, 5] ∨ l = [4, 4] ∨
    l = [2, 2, 4] ∨ l = [2, 3, 3] ∨ l = [2, 2, 2, 2] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · simp at hsum
  · simp at hsum; subst hsum; left; rfl
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 2 ≤ a := h2 a (by simp)
    have hb : 2 ≤ b := h2 b (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b (by simp)
    have : a = 2 ∧ b = 6 ∨ a = 3 ∧ b = 5 ∨ a = 4 ∧ b = 4 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 2 ≤ a := h2 a (by simp)
    have hb : 2 ≤ b := h2 b (by simp)
    have hc : 2 ≤ c := h2 c (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b (by simp)
    have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
    have : a = 2 ∧ b = 2 ∧ c = 4 ∨ a = 2 ∧ b = 3 ∧ c = 3 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 2 ≤ a := h2 a (by simp)
    have hb : 2 ≤ b := h2 b (by simp)
    have hc : 2 ≤ c := h2 c (by simp)
    have hd : 2 ≤ d := h2 d (by simp)
    have : a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩; tauto
  · simp only [List.sum_cons] at hsum
    have ha : 2 ≤ a := h2 a (by simp)
    have hb : 2 ≤ b := h2 b (by simp)
    have hc : 2 ≤ c := h2 c (by simp)
    have hd : 2 ≤ d := h2 d (by simp)
    have he : 2 ≤ e := h2 e (by simp)
    omega

private lemma sorted_list_sum_7 (l : List ℕ) (h2 : ∀ m ∈ l, 2 ≤ m)
    (hsort : l.Pairwise (· ≤ ·)) (hsum : l.sum = 7) :
    l = [7] ∨ l = [2, 5] ∨ l = [3, 4] ∨ l = [2, 2, 3] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at hsum
  · simp at hsum; subst hsum; left; rfl
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 2 ≤ a := h2 a (by simp)
    have hb : 2 ≤ b := h2 b (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b (by simp)
    have : a = 2 ∧ b = 5 ∨ a = 3 ∧ b = 4 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 2 ≤ a := h2 a (by simp)
    have hb : 2 ≤ b := h2 b (by simp)
    have hc : 2 ≤ c := h2 c (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b (by simp)
    have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
    have : a = 2 ∧ b = 2 ∧ c = 3 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩; tauto
  · simp only [List.sum_cons] at hsum
    have ha : 2 ≤ a := h2 a (by simp)
    have hb : 2 ≤ b := h2 b (by simp)
    have hc : 2 ≤ c := h2 c (by simp)
    have hd : 2 ≤ d := h2 d (by simp)
    omega

private lemma fpf_cycleType_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) :
    σ.cycleType.sum = n := by
  rw [Equiv.Perm.sum_cycleType]
  have hsupp : σ.support = Finset.univ := by
    ext i
    simp [Equiv.Perm.mem_support, hσ i]
  rw [hsupp, Finset.card_univ, Fintype.card_fin]

private lemma extCount_8_bounds (σ : Equiv.Perm (Fin 8)) (hσ : ∀ i, σ i ≠ i) :
    4738 ≤ extCount 8 σ ∧ extCount 8 σ ≤ 4752 := by
  let l : List ℕ := σ.cycleType.sort (· ≤ ·)
  have hcoe : (l : Multiset ℕ) = σ.cycleType := Multiset.sort_eq σ.cycleType (· ≤ ·)
  have h2 : ∀ m ∈ l, 2 ≤ m := fun m hm =>
    Equiv.Perm.two_le_of_mem_cycleType (hcoe ▸ Multiset.mem_coe.mpr hm)
  have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort σ.cycleType (· ≤ ·)
  have hsum : l.sum = 8 := by
    rw [← Multiset.sum_coe, hcoe, fpf_cycleType_sum σ hσ]
  rcases sorted_list_sum_8 l h2 hsort hsum with hl | hl | hl | hl | hl | hl | hl
  · rw [hl] at hcoe
    have h := (extCount_of_blocks (n := 8) [8] (by decide) rfl 4738 val_8_8).2 σ hcoe.symm
    rw [h]; omega
  · rw [hl] at hcoe
    have hct : σ.cycleType = ([6, 2] : List ℕ) := by
      rw [← hcoe]; decide
    have h := (extCount_of_blocks (n := 8) [6, 2] (by decide) rfl 4740 val_8_62).2 σ hct
    rw [h]; omega
  · rw [hl] at hcoe
    have hct : σ.cycleType = ([5, 3] : List ℕ) := by
      rw [← hcoe]; decide
    have h := (extCount_of_blocks (n := 8) [5, 3] (by decide) rfl 4738 val_8_53).2 σ hct
    rw [h]; omega
  · rw [hl] at hcoe
    have h := (extCount_of_blocks (n := 8) [4, 4] (by decide) rfl 4740 val_8_44).2 σ hcoe.symm
    rw [h]; omega
  · rw [hl] at hcoe
    have hct : σ.cycleType = ([4, 2, 2] : List ℕ) := by
      rw [← hcoe]; decide
    have h := (extCount_of_blocks (n := 8) [4, 2, 2] (by decide) rfl 4744 val_8_422).2 σ hct
    rw [h]; omega
  · rw [hl] at hcoe
    have hct : σ.cycleType = ([3, 3, 2] : List ℕ) := by
      rw [← hcoe]; decide
    have h := (extCount_of_blocks (n := 8) [3, 3, 2] (by decide) rfl 4740 val_8_332).2 σ hct
    rw [h]; omega
  · rw [hl] at hcoe
    have h := (extCount_of_blocks (n := 8) [2, 2, 2, 2] (by decide) rfl 4752 val_8_2222).2 σ hcoe.symm
    rw [h]; omega

private lemma extCount_7_ge_578 (σ : Equiv.Perm (Fin 7)) (hσ : ∀ i, σ i ≠ i) :
    578 ≤ extCount 7 σ := by
  let l : List ℕ := σ.cycleType.sort (· ≤ ·)
  have hcoe : (l : Multiset ℕ) = σ.cycleType := Multiset.sort_eq σ.cycleType (· ≤ ·)
  have h2 : ∀ m ∈ l, 2 ≤ m := fun m hm =>
    Equiv.Perm.two_le_of_mem_cycleType (hcoe ▸ Multiset.mem_coe.mpr hm)
  have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort σ.cycleType (· ≤ ·)
  have hsum : l.sum = 7 := by
    rw [← Multiset.sum_coe, hcoe, fpf_cycleType_sum σ hσ]
  rcases sorted_list_sum_7 l h2 hsort hsum with hl | hl | hl | hl
  · rw [hl] at hcoe
    have h := (extCount_of_blocks (n := 7) [7] (by decide) rfl 579 val_7_7).2 σ hcoe.symm
    rw [h]; omega
  · rw [hl] at hcoe
    have hct : σ.cycleType = ([5, 2] : List ℕ) := by
      rw [← hcoe]; decide
    have h := (extCount_of_blocks (n := 7) [5, 2] (by decide) rfl 580 val_7_52).2 σ hct
    rw [h]; omega
  · rw [hl] at hcoe
    have hct : σ.cycleType = ([4, 3] : List ℕ) := by
      rw [← hcoe]; decide
    have h := (extCount_of_blocks (n := 7) [4, 3] (by decide) rfl 578 val_7_43).2 σ hct
    rw [h]
  · rw [hl] at hcoe
    have hct : σ.cycleType = ([3, 2, 2] : List ℕ) := by
      rw [← hcoe]; decide
    have h := (extCount_of_blocks (n := 7) [3, 2, 2] (by decide) rfl 580 val_7_322).2 σ hct
    rw [h]; omega

private theorem solution_aux : type_of% @OMA.S_mo_498565.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · obtain ⟨σ, hσ, _, hext⟩ := (extCount_of_blocks [2, 2, 2, 2] (by decide) rfl 4752 val_8_2222).1
      exact ⟨σ, hσ, hext⟩
    · rintro m ⟨σ, hσ, rfl⟩
      exact (extCount_8_bounds σ hσ).2
  · constructor
    · obtain ⟨σ, hσ, _, hext⟩ := (extCount_of_blocks [8] (by decide) rfl 4738 val_8_8).1
      exact ⟨σ, hσ, hext⟩
    · rintro m ⟨σ, hσ, rfl⟩
      exact (extCount_8_bounds σ hσ).1
  · intro σ _ hct
    exact (extCount_of_blocks [2, 2, 2, 2] (by decide) rfl 4752 val_8_2222).2 σ hct
  · intro σ _ hct
    rcases hct with h8 | h53
    · exact (extCount_of_blocks [8] (by decide) rfl 4738 val_8_8).2 σ h8
    · exact (extCount_of_blocks [5, 3] (by decide) rfl 4738 val_8_53).2 σ h53
  · intro σ τ _ _ hσ hτ
    have hσ_val : extCount 7 σ = 578 :=
      (extCount_of_blocks [4, 3] (by decide) rfl 578 val_7_43).2 σ hσ
    have hτ_val : extCount 7 τ = 579 :=
      (extCount_of_blocks [7] (by decide) rfl 579 val_7_7).2 τ hτ
    refine ⟨fun ρ hρ => ?_, by omega⟩
    rw [hσ_val]
    exact extCount_7_ge_578 ρ hρ

end OMA.S_mo_498565_Proof

theorem OMA.solution : type_of% @OMA.S_mo_498565.main :=
  OMA.S_mo_498565_Proof.solution_aux
