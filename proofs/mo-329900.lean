import OMAStatements.S_mo_329900

/-!
# Proof for MathOverflow 329900

Establishes an explicit bijection `{I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥} ≃
Submodule K (Fin n → K)` by proving that every element with nonzero scalar part is a unit
in `TrivSqZeroExt K (Fin n → K)`, so proper ideals lie in `kerIdeal` and correspond to
`K`-subspaces of `Fin n → K`, while `⊤` is paired with `⊥`.
-/

open TrivSqZeroExt

private def idealOfSubmodule {K : Type*} [Field K] (n : ℕ)
    (W : Submodule K (Fin n → K)) : Ideal (TrivSqZeroExt K (Fin n → K)) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
  zero_mem' := ⟨fst_zero, W.zero_mem⟩
  add_mem' := fun ha hb => ⟨by rw [fst_add, ha.1, hb.1, add_zero],
    by rw [snd_add]; exact W.add_mem ha.2 hb.2⟩
  smul_mem' := fun c x hx => by
    change (c * x).fst = 0 ∧ (c * x).snd ∈ W
    rw [fst_mul, hx.1, mul_zero, snd_mul, hx.1, MulOpposite.op_zero, zero_smul, add_zero]
    exact ⟨rfl, W.smul_mem c.fst hx.2⟩

private lemma idealOfSubmodule_ne_top {K : Type*} [Field K] (n : ℕ)
    (W : Submodule K (Fin n → K)) : idealOfSubmodule n W ≠ ⊤ := by
  intro h
  have h1 : (1 : TrivSqZeroExt K (Fin n → K)) ∈ idealOfSubmodule n W := by
    rw [h]
    exact Submodule.mem_top
  have hfst : (1 : TrivSqZeroExt K (Fin n → K)).fst = 0 := h1.1
  rw [fst_one] at hfst
  exact one_ne_zero hfst

private lemma idealOfSubmodule_eq_bot_iff {K : Type*} [Field K] (n : ℕ)
    (W : Submodule K (Fin n → K)) : idealOfSubmodule n W = ⊥ ↔ W = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v hv
    have hinr : inr v ∈ idealOfSubmodule n W := ⟨by simp, by simpa using hv⟩
    rw [h, Ideal.mem_bot] at hinr
    have := congrArg snd hinr
    simpa [snd_inr, snd_zero] using this
  · rintro rfl
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    apply ext
    · simpa [fst_zero] using hx.1
    · simpa [snd_zero] using hx.2

private def submoduleOfIdeal {K : Type*} [Field K] (n : ℕ)
    (I : Ideal (TrivSqZeroExt K (Fin n → K))) : Submodule K (Fin n → K) where
  carrier := {v | inr v ∈ I}
  zero_mem' := by simp [inr_zero]
  add_mem' := fun ha hb => by simpa [inr_add] using I.add_mem ha hb
  smul_mem' := fun c v hv => by
    change inr (c • v) ∈ I
    rw [← inl_mul_inr]
    exact I.mul_mem_left (inl c) hv

private lemma fst_eq_zero_of_ne_top {K : Type*} [Field K] (n : ℕ)
    {I : Ideal (TrivSqZeroExt K (Fin n → K))} (hI : I ≠ ⊤)
    {x : TrivSqZeroExt K (Fin n → K)} (hx : x ∈ I) : x.fst = 0 := by
  by_contra hfst
  let y : TrivSqZeroExt K (Fin n → K) :=
    inl (x.fst)⁻¹ - inr (((x.fst)⁻¹ ^ 2) • x.snd)
  have hyx : y * x = 1 := by
    apply ext
    · rw [fst_mul, fst_one, fst_sub, fst_inl, fst_inr, sub_zero, inv_mul_cancel₀ hfst]
    · rw [snd_mul, snd_one, snd_sub, snd_inl, snd_inr, zero_sub, fst_sub, fst_inl, fst_inr,
        sub_zero, op_smul_eq_smul, smul_neg, smul_smul, pow_two, mul_inv_cancel_left₀ hfst,
        add_neg_cancel]
  have h1 : (1 : TrivSqZeroExt K (Fin n → K)) ∈ I := by
    rw [← hyx]
    exact I.mul_mem_left y hx
  exact hI (eq_top_iff.mpr fun z _ => by simpa using I.mul_mem_left z h1)

private lemma idealOfSubmodule_submoduleOfIdeal {K : Type*} [Field K] (n : ℕ)
    {I : Ideal (TrivSqZeroExt K (Fin n → K))} (hI : I ≠ ⊤) :
    idealOfSubmodule n (submoduleOfIdeal n I) = I := by
  ext x
  constructor
  · rintro ⟨hfst, hsnd⟩
    have hx_eq : x = inr x.snd := by
      calc x = inl x.fst + inr x.snd := (inl_fst_add_inr_snd_eq x).symm
        _ = inr x.snd := by rw [hfst, inl_zero, zero_add]
    rw [hx_eq]
    exact hsnd
  · intro hx
    have hfst : x.fst = 0 := fst_eq_zero_of_ne_top n hI hx
    refine ⟨hfst, ?_⟩
    change inr x.snd ∈ I
    have hx_eq : inr x.snd = x := by
      calc inr x.snd = inl x.fst + inr x.snd := by rw [hfst, inl_zero, zero_add]
        _ = x := inl_fst_add_inr_snd_eq x
    rwa [hx_eq]

private lemma submoduleOfIdeal_idealOfSubmodule {K : Type*} [Field K] (n : ℕ)
    (W : Submodule K (Fin n → K)) :
    submoduleOfIdeal n (idealOfSubmodule n W) = W := by
  ext v
  simp [submoduleOfIdeal, idealOfSubmodule, fst_inr, snd_inr]

/-- Bijection between nonzero ideals of `TrivSqZeroExt K (Fin n → K)` and `K`-subspaces
of `Fin n → K`. -/
theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  classical
  intro K _ _ n _
  have htop_ne_bot : (⊤ : Ideal (TrivSqZeroExt K (Fin n → K))) ≠ ⊥ := by
    intro h
    have h1 : (1 : TrivSqZeroExt K (Fin n → K)) = 0 := by
      have hm : (1 : TrivSqZeroExt K (Fin n → K)) ∈ (⊥ : Ideal _) := by
        rw [← h]
        exact Submodule.mem_top
      exact Ideal.mem_bot.mp hm
    have hfst := congrArg fst h1
    rw [fst_one, fst_zero] at hfst
    exact one_ne_zero hfst
  let e : {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥} ≃
      Submodule K (Fin n → K) :=
    { toFun := fun I => if I.1 = ⊤ then ⊥ else submoduleOfIdeal n I.1
      invFun := fun W => if hW : W = ⊥ then ⟨⊤, htop_ne_bot⟩ else
        ⟨idealOfSubmodule n W, fun h => hW ((idealOfSubmodule_eq_bot_iff n W).mp h)⟩
      left_inv := fun ⟨I, hI⟩ => by
        dsimp only
        by_cases htop : I = ⊤
        · simp [htop]
        · have hsub_ne : submoduleOfIdeal n I ≠ ⊥ := by
            intro hbot
            apply hI
            rw [← idealOfSubmodule_submoduleOfIdeal n htop, hbot, idealOfSubmodule_eq_bot_iff]
          simp [htop, hsub_ne, idealOfSubmodule_submoduleOfIdeal n htop]
      right_inv := fun W => by
        dsimp only
        by_cases hW : W = ⊥
        · simp [hW]
        · simp [hW, idealOfSubmodule_ne_top n W, submoduleOfIdeal_idealOfSubmodule n W] }
  exact Nat.card_congr e
