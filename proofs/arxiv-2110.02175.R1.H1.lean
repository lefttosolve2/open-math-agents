import OMAReductions.R_arxiv_2110_02175_R1
import Mathlib

-- Step: arxiv-2110.02175.R1.H1
-- Credit: @flash631

open OMA.S_arxiv_2110_02175

private def swap01 : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) (1 : Fin 2)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 := by omega
  rcases hv' with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

private lemma swap01_sq : swap01 * swap01 = 1 :=
  Equiv.Perm.swap_mul_self (0 : Fin 2) (1 : Fin 2)

private lemma swap01_ne (i : Fin 2) : swap01 i ≠ i := by
  rcases fin2_cases i with rfl | rfl
  · change Equiv.swap (0 : Fin 2) (1 : Fin 2) 0 ≠ 0
    rw [Equiv.swap_apply_left]
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_one, Fin.val_zero] at hv
    exact Nat.one_ne_zero hv
  · change Equiv.swap (0 : Fin 2) (1 : Fin 2) 1 ≠ 1
    rw [Equiv.swap_apply_right]
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_one] at hv
    exact Nat.zero_ne_one hv

private lemma permCongr_sq_eq_one {α β : Type*} (e : α ≃ β) {p : Equiv.Perm α}
    (hp : p * p = 1) : e.permCongr p * e.permCongr p = 1 := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]
  have hpp : p (p (e.symm x)) = e.symm x := by
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
      congrArg (fun f : Equiv.Perm α => f (e.symm x)) hp
  rw [hpp, Equiv.apply_symm_apply]

private lemma permCongr_ne {α β : Type*} (e : α ≃ β) {p : Equiv.Perm α}
    (hp : ∀ x, p x ≠ x) (y : β) : e.permCongr p y ≠ y := by
  intro h
  simp only [Equiv.permCongr_apply] at h
  have h' := congrArg e.symm h
  simp only [Equiv.symm_apply_apply] at h'
  exact hp (e.symm y) h'

private lemma sumCongr_sq_eq_one {α β : Type*} {p : Equiv.Perm α} {q : Equiv.Perm β}
    (hp : p * p = 1) (hq : q * q = 1) :
    Equiv.Perm.sumCongr p q * Equiv.Perm.sumCongr p q = 1 := by
  ext x
  cases x with
  | inl a =>
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.Perm.sumCongr_apply,
      Sum.map_inl]
    have hpa : p (p a) = a := by
      simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
        congrArg (fun f : Equiv.Perm α => f a) hp
    rw [hpa]
  | inr b =>
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.Perm.sumCongr_apply,
      Sum.map_inr]
    have hqb : q (q b) = b := by
      simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
        congrArg (fun f : Equiv.Perm β => f b) hq
    rw [hqb]

private lemma sumCongr_ne {α β : Type*} {p : Equiv.Perm α} {q : Equiv.Perm β}
    (hp : ∀ x, p x ≠ x) (hq : ∀ y, q y ≠ y) (z : α ⊕ β) :
    Equiv.Perm.sumCongr p q z ≠ z := by
  cases z with
  | inl a =>
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, ne_eq, Sum.inl.injEq]
    exact hp a
  | inr b =>
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, ne_eq, Sum.inr.injEq]
    exact hq b

private lemma permCongr_symm_permCongr {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) :
    e.symm.permCongr (e.permCongr p) = p := by
  ext x
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

private lemma permCongr_permCongr_symm {α β : Type*} (e : α ≃ β) (q : Equiv.Perm β) :
    e.permCongr (e.symm.permCongr q) = q := by
  ext x
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

private lemma swap_permCongr_swap_permCongr {α : Type*} [DecidableEq α] (a b : α)
    (p : Equiv.Perm α) :
    (Equiv.swap a b).permCongr ((Equiv.swap a b).permCongr p) = p := by
  ext x
  simp only [Equiv.permCongr_apply, Equiv.symm_swap, Equiv.swap_apply_self]

private def eShift (m : ℕ) : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
  finSumFinEquiv.trans (finCongr (by omega : 2 + 2 * m = 2 * (m + 1)))

private def v0 (m : ℕ) : Fin (2 * (m + 1)) := eShift m (Sum.inl 0)
private def v1 (m : ℕ) : Fin (2 * (m + 1)) := eShift m (Sum.inl 1)

private lemma v0_ne_v1 (m : ℕ) : v0 m ≠ v1 m := by
  intro h
  have h1 : (Sum.inl 0 : Fin 2 ⊕ Fin (2 * m)) = Sum.inl 1 := (eShift m).injective h
  have h2 : (0 : Fin 2) = 1 := Sum.inl_injective h1
  have hv := congrArg Fin.val h2
  rw [Fin.val_zero, Fin.val_one] at hv
  exact Nat.zero_ne_one hv

private def getRight {α : Type*} {n : ℕ} (x : α ⊕ Fin n) (y : Fin n) : Fin n :=
  match x with
  | Sum.inl _ => y
  | Sum.inr z => z

private lemma inr_getRight {α : Type*} {n : ℕ} (z y : Fin n) :
    getRight (α := α) (Sum.inr z) y = z := rfl

private lemma inr_maps_to_inr {m : ℕ} (ρ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)))
    (hρ_sq : ρ * ρ = 1) (h0 : ρ (Sum.inl 0) = Sum.inl 1) (y : Fin (2 * m)) :
    ∃ z : Fin (2 * m), ρ (Sum.inr y) = Sum.inr z := by
  have h1 : ρ (Sum.inl 1) = Sum.inl 0 := by
    rw [← h0]
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
      congrArg (fun f : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)) => f (Sum.inl 0)) hρ_sq
  rcases h : ρ (Sum.inr y) with a | z
  · rcases fin2_cases a with rfl | rfl
    · have hinj := ρ.injective (h.trans h1.symm)
      cases hinj
    · have hinj := ρ.injective (h.trans h0.symm)
      cases hinj
  · exact ⟨z, rfl⟩

private def extractRightFun {m : ℕ} (ρ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)))
    (y : Fin (2 * m)) : Fin (2 * m) :=
  getRight (ρ (Sum.inr y)) y

private lemma inr_extractRightFun {m : ℕ} (ρ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)))
    (hρ_sq : ρ * ρ = 1) (h0 : ρ (Sum.inl 0) = Sum.inl 1) (y : Fin (2 * m)) :
    Sum.inr (extractRightFun ρ y) = ρ (Sum.inr y) := by
  obtain ⟨z, hz⟩ := inr_maps_to_inr ρ hρ_sq h0 y
  simp only [extractRightFun, hz, inr_getRight]

private lemma extractRight_invol {m : ℕ} (ρ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)))
    (hρ_sq : ρ * ρ = 1) (h0 : ρ (Sum.inl 0) = Sum.inl 1) (y : Fin (2 * m)) :
    extractRightFun ρ (extractRightFun ρ y) = y := by
  apply Sum.inr_injective
  rw [inr_extractRightFun ρ hρ_sq h0, inr_extractRightFun ρ hρ_sq h0]
  simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
    congrArg (fun f : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)) => f (Sum.inr y)) hρ_sq

private def extractRight {m : ℕ} (ρ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)))
    (hρ_sq : ρ * ρ = 1) (h0 : ρ (Sum.inl 0) = Sum.inl 1) : Equiv.Perm (Fin (2 * m)) where
  toFun := extractRightFun ρ
  invFun := extractRightFun ρ
  left_inv := extractRight_invol ρ hρ_sq h0
  right_inv := extractRight_invol ρ hρ_sq h0

private lemma extractRight_sq {m : ℕ} (ρ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)))
    (hρ_sq : ρ * ρ = 1) (h0 : ρ (Sum.inl 0) = Sum.inl 1) :
    extractRight ρ hρ_sq h0 * extractRight ρ hρ_sq h0 = 1 := by
  ext y
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact extractRight_invol ρ hρ_sq h0 y

private lemma extractRight_ne {m : ℕ} (ρ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)))
    (hρ_sq : ρ * ρ = 1) (hρ_ne : ∀ z, ρ z ≠ z) (h0 : ρ (Sum.inl 0) = Sum.inl 1)
    (y : Fin (2 * m)) : extractRight ρ hρ_sq h0 y ≠ y := by
  intro h
  apply hρ_ne (Sum.inr y)
  rw [← inr_extractRightFun ρ hρ_sq h0]
  exact congrArg Sum.inr h

private lemma sumCongr_extractRight {m : ℕ} (ρ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)))
    (hρ_sq : ρ * ρ = 1) (h0 : ρ (Sum.inl 0) = Sum.inl 1) :
    Equiv.Perm.sumCongr swap01 (extractRight ρ hρ_sq h0) = ρ := by
  ext z
  cases z with
  | inl i =>
    rcases fin2_cases i with rfl | rfl
    · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, swap01, Equiv.swap_apply_left]
      exact h0.symm
    · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, swap01, Equiv.swap_apply_right]
      have h1 : ρ (Sum.inl 1) = Sum.inl 0 := by
        rw [← h0]
        simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
          congrArg (fun f : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)) => f (Sum.inl 0)) hρ_sq
      exact h1.symm
  | inr y =>
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr]
    exact inr_extractRightFun ρ hρ_sq h0 y

private def buildPM (m : ℕ) (j : Fin (2 * (m + 1))) (τ : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm (Fin (2 * (m + 1))) :=
  (Equiv.swap (v1 m) j).permCongr ((eShift m).permCongr (Equiv.Perm.sumCongr swap01 τ))

private lemma buildPM_apply_v0 (m : ℕ) (j : Fin (2 * (m + 1))) (hj : j ≠ v0 m)
    (τ : Equiv.Perm (Fin (2 * m))) : buildPM m j τ (v0 m) = j := by
  simp only [buildPM, Equiv.permCongr_apply, Equiv.symm_swap]
  rw [Equiv.swap_apply_of_ne_of_ne (v0_ne_v1 m) hj.symm]
  have hpi : (eShift m) (Equiv.Perm.sumCongr swap01 τ ((eShift m).symm (v0 m))) = v1 m := by
    simp only [v0, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
      swap01, Equiv.swap_apply_left, v1]
  rw [hpi, Equiv.swap_apply_left]

private lemma buildPM_isPM (m : ℕ) (j : Fin (2 * (m + 1))) {τ : Equiv.Perm (Fin (2 * m))}
    (hτ : IsPerfectMatching τ) : IsPerfectMatching (buildPM m j τ) :=
  ⟨permCongr_sq_eq_one _ (permCongr_sq_eq_one _ (sumCongr_sq_eq_one swap01_sq hτ.1)),
   permCongr_ne _ (permCongr_ne _ (sumCongr_ne swap01_ne hτ.2))⟩

private lemma conj_apply_inl_zero (m : ℕ) (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (hσ_ne : ∀ x, σ x ≠ x) :
    ((eShift m).symm.permCongr ((Equiv.swap (v1 m) (σ (v0 m))).permCongr σ)) (Sum.inl 0) =
      Sum.inl 1 := by
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_swap]
  change (eShift m).symm (Equiv.swap (v1 m) (σ (v0 m))
    (σ (Equiv.swap (v1 m) (σ (v0 m)) (v0 m)))) = Sum.inl 1
  rw [Equiv.swap_apply_of_ne_of_ne (v0_ne_v1 m) (hσ_ne (v0 m)).symm]
  rw [Equiv.swap_apply_right]
  exact (eShift m).symm_apply_apply (Sum.inl 1)

private noncomputable def pmSuccEquiv (m : ℕ) :
    {σ : Equiv.Perm (Fin (2 * (m + 1))) // IsPerfectMatching σ} ≃
      {j : Fin (2 * (m + 1)) // j ≠ v0 m} ×
        {τ : Equiv.Perm (Fin (2 * m)) // IsPerfectMatching τ} where
  toFun s :=
    let σ := s.1
    let hσ := s.2
    let sw := Equiv.swap (v1 m) (σ (v0 m))
    let σ' := sw.permCongr σ
    let ρ := (eShift m).symm.permCongr σ'
    have hσ'_sq : σ' * σ' = 1 := permCongr_sq_eq_one sw hσ.1
    have hσ'_ne : ∀ x, σ' x ≠ x := permCongr_ne sw hσ.2
    have hρ_sq : ρ * ρ = 1 := permCongr_sq_eq_one (eShift m).symm hσ'_sq
    have hρ_ne : ∀ z, ρ z ≠ z := permCongr_ne (eShift m).symm hσ'_ne
    have h0 : ρ (Sum.inl 0) = Sum.inl 1 := conj_apply_inl_zero m σ hσ.2
    ⟨⟨σ (v0 m), hσ.2 (v0 m)⟩,
      ⟨extractRight ρ hρ_sq h0,
        ⟨extractRight_sq ρ hρ_sq h0, extractRight_ne ρ hρ_sq hρ_ne h0⟩⟩⟩
  invFun p := ⟨buildPM m p.1.1 p.2.1, buildPM_isPM m p.1.1 p.2.2⟩
  left_inv s := by
    apply Subtype.ext
    dsimp only
    rw [buildPM]
    rw [sumCongr_extractRight]
    rw [permCongr_permCongr_symm]
    exact swap_permCongr_swap_permCongr (v1 m) (s.1 (v0 m)) s.1
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨τ, hτ⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      exact buildPM_apply_v0 m j hj τ
    · apply Subtype.ext
      ext y
      change getRight (((eShift m).symm.permCongr
        ((Equiv.swap (v1 m) (buildPM m j τ (v0 m))).permCongr (buildPM m j τ))) (Sum.inr y)) y = τ y
      rw [buildPM_apply_v0 m j hj τ]
      dsimp only [buildPM]
      rw [swap_permCongr_swap_permCongr, permCongr_symm_permCongr]
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, inr_getRight]

private lemma card_ne_v0 (m : ℕ) :
    Nat.card {j : Fin (2 * (m + 1)) // j ≠ v0 m} = 2 * m + 1 := by
  rw [Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun j : Fin (2 * (m + 1)) => j = v0 m),
    Fintype.card_fin, Fintype.card_subtype_eq]
  omega

private lemma card_pm_zero :
    Nat.card {σ : Equiv.Perm (Fin (2 * 0)) // IsPerfectMatching σ} =
      Nat.doubleFactorial (2 * 0 - 1) := by
  haveI : Nonempty {σ : Equiv.Perm (Fin (2 * 0)) // IsPerfectMatching σ} :=
    ⟨⟨1, mul_one 1, fun x => absurd x.isLt (by simp)⟩⟩
  haveI : Subsingleton {σ : Equiv.Perm (Fin (2 * 0)) // IsPerfectMatching σ} :=
    ⟨fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (Equiv.ext fun x => absurd x.isLt (by simp))⟩
  rw [Nat.card_unique]
  rfl

private lemma card_pm :
    ∀ m : ℕ, Nat.card {σ : Equiv.Perm (Fin (2 * m)) // IsPerfectMatching σ} =
      Nat.doubleFactorial (2 * m - 1)
  | 0 => card_pm_zero
  | m + 1 => by
    rw [Nat.card_congr (pmSuccEquiv m), Nat.card_prod, card_ne_v0 m, card_pm m]
    have hdf : Nat.doubleFactorial (2 * (m + 1) - 1) =
        (2 * m + 1) * Nat.doubleFactorial (2 * m - 1) := by
      have heq : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [heq]
      exact Nat.doubleFactorial_add_one (2 * m)
    exact hdf.symm

theorem OMA.solution : OMA.R_arxiv_2110_02175_R1.H1 := by
  classical
  intro t k ht hk
  let eBlock : Fin (2 * t) ⊕ Fin (2 * (k - t)) ≃ Fin (2 * k) :=
    finSumFinEquiv.trans (finCongr (by omega : 2 * t + 2 * (k - t) = 2 * k))
  let combine : Equiv.Perm (Fin (2 * t)) → Equiv.Perm (Fin (2 * (k - t))) →
      Equiv.Perm (Fin (2 * k)) :=
    fun σ₁ σ₂ => eBlock.permCongr (Equiv.Perm.sumCongr σ₁ σ₂)
  have hcomb_inj : Function.Injective (fun p : Equiv.Perm (Fin (2 * t)) × Equiv.Perm (Fin (2 * (k - t))) =>
      combine p.1 p.2) := by
    rintro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ h
    have h' : Equiv.Perm.sumCongr σ₁ σ₂ = Equiv.Perm.sumCongr τ₁ τ₂ :=
      eBlock.permCongr.injective h
    have h1 : σ₁ = τ₁ := by
      ext i
      have hi := congrArg (fun f : Equiv.Perm (Fin (2 * t) ⊕ Fin (2 * (k - t))) => f (Sum.inl i)) h'
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hi
      exact hi
    have h2 : σ₂ = τ₂ := by
      ext j
      have hj := congrArg (fun f : Equiv.Perm (Fin (2 * t) ⊕ Fin (2 * (k - t))) => f (Sum.inr j)) h'
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hj
      exact hj
    exact Prod.ext h1 h2
  let A : Finset (Equiv.Perm (Fin (2 * t))) :=
    Finset.univ.filter (fun σ => IsPerfectMatching σ)
  let B : Finset (Equiv.Perm (Fin (2 * (k - t)))) :=
    Finset.univ.filter (fun σ => IsPerfectMatching σ)
  let F : Finset (Equiv.Perm (Fin (2 * k))) :=
    (A ×ˢ B).image (fun p => combine p.1 p.2)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro σ hσ
    rw [Finset.mem_image] at hσ
    obtain ⟨⟨σ₁, σ₂⟩, hp, rfl⟩ := hσ
    rw [Finset.mem_product] at hp
    have hσ₁ : IsPerfectMatching σ₁ := (Finset.mem_filter.mp hp.1).2
    have hσ₂ : IsPerfectMatching σ₂ := (Finset.mem_filter.mp hp.2).2
    exact ⟨permCongr_sq_eq_one eBlock (sumCongr_sq_eq_one hσ₁.1 hσ₂.1),
      permCongr_ne eBlock (sumCongr_ne hσ₁.2 hσ₂.2)⟩
  · intro σ hσ τ hτ
    rw [Finset.mem_image] at hσ hτ
    obtain ⟨⟨σ₁, σ₂⟩, _, rfl⟩ := hσ
    obtain ⟨⟨τ₁, τ₂⟩, _, rfl⟩ := hτ
    let emb : Fin (2 * t) ↪ Fin (2 * k) :=
      ⟨fun i => eBlock (Sum.inl i), fun a b hab => Sum.inl_injective (eBlock.injective hab)⟩
    let S : Finset (Fin (2 * k)) := Finset.univ.map emb
    refine ⟨S, ?_, ?_, ?_⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      refine Finset.mem_map.mpr ⟨σ₁ i, Finset.mem_univ _, ?_⟩
      change eBlock (Sum.inl (σ₁ i)) =
        eBlock (Equiv.Perm.sumCongr σ₁ σ₂ (eBlock.symm (eBlock (Sum.inl i))))
      rw [Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      refine Finset.mem_map.mpr ⟨τ₁ i, Finset.mem_univ _, ?_⟩
      change eBlock (Sum.inl (τ₁ i)) =
        eBlock (Equiv.Perm.sumCongr τ₁ τ₂ (eBlock.symm (eBlock (Sum.inl i))))
      rw [Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  · have hF_card : F.card = A.card * B.card := by
      rw [show F = (A ×ˢ B).image (fun p => combine p.1 p.2) from rfl,
        Finset.card_image_of_injective (A ×ˢ B) hcomb_inj, Finset.card_product]
    have hA_card : A.card = Nat.doubleFactorial (2 * t - 1) := by
      rw [← card_pm t, Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype A (fun σ => by simp [A])).symm
    have hB_card : B.card = Nat.doubleFactorial (2 * (k - t) - 1) := by
      rw [← card_pm (k - t), Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype B (fun σ => by simp [B])).symm
    have hsub : 2 * k - 2 * t - 1 = 2 * (k - t) - 1 := by omega
    rw [hF_card, hA_card, hB_card, hsub]
