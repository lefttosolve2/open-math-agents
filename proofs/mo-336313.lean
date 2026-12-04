import OMAStatements.S_mo_336313
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-336313`: for every prime `p`, `AlgebraicClosure (Padic p)` is an
algebraically closed field of characteristic zero and cardinality `𝔠 = #ℂ` (bounded above via
rational Cauchy sequences and below by embedding `{0, 1}^ℕ` into `ℤ_[p]`), hence isomorphic to
`ℂ` by `IsAlgClosed.ringEquiv_of_equiv_of_charZero`. The resulting ring embedding
`φ : Padic p →+* ℂ` induces a 2-dimensional complex representation of `SL₂(ℚ_p)` whose
irreducibility follows directly from the upper and lower unitriangular shears. -/

open scoped Cardinal
open OMA.S_mo_336313

theorem OMA.solution : type_of% @OMA.S_mo_336313.main := by
  intro p _
  let f : (ℕ → Bool) → ℕ → ℤ :=
    fun b n => ∑ k ∈ Finset.range n, if b k then (p : ℤ) ^ k else 0
  have hf_div : ∀ b i, (p : ℤ) ^ i ∣ f b (i + 1) - f b i := by
    intro b i
    simp only [f, Finset.sum_range_succ, add_sub_cancel_left]
    cases b i <;> simp
  let emb : (ℕ → Bool) → PadicInt p := fun b =>
    PadicInt.ofIntSeq (f b) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (f b) p (hf_div b))
  have hemb_inj : Function.Injective emb := by
    intro b₁ b₂ h
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hmod : PadicInt.toZModPow (n + 1) (emb b₁) = PadicInt.toZModPow (n + 1) (emb b₂) :=
        congrArg (PadicInt.toZModPow (n + 1)) h
      dsimp only [emb] at hmod
      rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (f b₁) p (hf_div b₁) (n + 1),
          PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (f b₂) p (hf_div b₂) (n + 1)] at hmod
      have hdvd : ((p ^ (n + 1) : ℕ) : ℤ) ∣ f b₂ (n + 1) - f b₁ (n + 1) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub (f b₁ (n + 1)) (f b₂ (n + 1)) (p ^ (n + 1))).mp hmod
      have hprev : f b₁ n = f b₂ n :=
        Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
      have hdiff : f b₂ (n + 1) - f b₁ (n + 1) =
          (if b₂ n then (p : ℤ) ^ n else 0) - (if b₁ n then (p : ℤ) ^ n else 0) := by
        dsimp only [f] at hprev ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hprev]
        ring
      rw [hdiff] at hdvd
      have hp1 : 1 < p := Nat.Prime.one_lt Fact.out
      have hp0 : (0 : ℤ) < p := by exact_mod_cast (Nat.Prime.pos (Fact.out : p.Prime))
      have hpow_gt : (p : ℤ) ^ n < (p : ℤ) ^ (n + 1) := by
        have h1 : p ^ n < p ^ (n + 1) := Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self n)
        exact_mod_cast h1
      have hpow_pos : (0 : ℤ) < (p : ℤ) ^ n := pow_pos hp0 n
      cases h1 : b₁ n <;> cases h2 : b₂ n
      · rfl
      · rw [h1, h2] at hdvd
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Nat.cast_pow] at hdvd
        linarith [Int.le_of_dvd hpow_pos hdvd]
      · rw [h1, h2] at hdvd
        simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, Nat.cast_pow, dvd_neg] at hdvd
        linarith [Int.le_of_dvd hpow_pos hdvd]
      · rfl
  have hsurj : Function.Surjective (Padic.mk (p := p)) :=
    fun q => Quotient.inductionOn q fun s => ⟨s, rfl⟩
  have hpadic_le : #(Padic p) ≤ 𝔠 := by
    calc #(Padic p)
        ≤ #(PadicSeq p) := Cardinal.mk_le_of_surjective hsurj
      _ ≤ #(ℕ → ℚ) := Cardinal.mk_le_of_injective Subtype.val_injective
      _ = 𝔠 := by
          simp [Cardinal.aleph0_power_aleph0]
  have hK_le : #(AlgebraicClosure (Padic p)) ≤ 𝔠 := by
    calc #(AlgebraicClosure (Padic p))
        ≤ max #(Padic p) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max (Padic p) (AlgebraicClosure (Padic p))
      _ ≤ max 𝔠 ℵ₀ := max_le_max hpadic_le le_rfl
      _ = 𝔠 := max_eq_left Cardinal.aleph0_lt_continuum.le
  have hK_ge : 𝔠 ≤ #(AlgebraicClosure (Padic p)) := by
    have hinj : Function.Injective
        (fun b : ℕ → Bool => algebraMap (Padic p) (AlgebraicClosure (Padic p)) (Subtype.val (emb b))) :=
      (RingHom.injective (algebraMap (Padic p) (AlgebraicClosure (Padic p)))).comp
        (Subtype.val_injective.comp hemb_inj)
    calc 𝔠 = #(ℕ → Bool) := by
          simp [Cardinal.two_power_aleph0]
      _ ≤ #(AlgebraicClosure (Padic p)) := Cardinal.mk_le_of_injective hinj
  have hK_card : #(AlgebraicClosure (Padic p)) = 𝔠 := le_antisymm hK_le hK_ge
  have hK_unc : ℵ₀ < #(AlgebraicClosure (Padic p)) :=
    hK_card.symm ▸ Cardinal.aleph0_lt_continuum
  have hK_equiv : Nonempty (AlgebraicClosure (Padic p) ≃ ℂ) :=
    Cardinal.eq.mp (hK_card.trans Cardinal.mk_complex.symm)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (K := AlgebraicClosure (Padic p)) (L := ℂ) hK_unc hK_equiv
  let φ : Padic p →+* ℂ := e.toRingHom.comp (algebraMap (Padic p) (AlgebraicClosure (Padic p)))
  let ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ) :=
    { toFun := fun g => (φ.mapMatrix g.1).mulVecLin
      map_one' := by
        change (φ.mapMatrix (1 : Matrix (Fin 2) (Fin 2) (Padic p))).mulVecLin = LinearMap.id
        rw [map_one, Matrix.mulVecLin_one]
      map_mul' := fun g h => by
        change (φ.mapMatrix (g.1 * h.1)).mulVecLin =
          (φ.mapMatrix g.1).mulVecLin.comp (φ.mapMatrix h.1).mulVecLin
        rw [map_mul, Matrix.mulVecLin_mul] }
  refine ⟨ρ, ?_⟩
  let u : Matrix.SpecialLinearGroup (Fin 2) (Padic p) :=
    ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let l : Matrix.SpecialLinearGroup (Fin 2) (Padic p) :=
    ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let e₁ : Fin 2 → ℂ := ![0, 1]
  have hu : ∀ v : Fin 2 → ℂ, ρ u v - v = v 1 • e₀ := by
    intro v
    ext i
    fin_cases i <;>
      simp [ρ, u, e₀]
  have hl : ∀ v : Fin 2 → ℂ, ρ l v - v = v 0 • e₁ := by
    intro v
    ext i
    fin_cases i <;>
      simp [ρ, l, e₁]
  have he01 : ρ l e₀ - e₀ = e₁ := by
    rw [hl e₀]
    simp [e₀]
  have he10 : ρ u e₁ - e₁ = e₀ := by
    rw [hu e₁]
    simp [e₁]
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := ?_ }
  · have he0 : e₀ ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
    rw [← h] at he0
    change e₀ ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) at he0
    have h0 : e₀ = 0 := (Submodule.mem_bot ℂ).mp he0
    have h10 : (1 : ℂ) = 0 := by simpa [e₀] using congrFun h0 0
    exact one_ne_zero h10
  · intro W
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      have hex : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
        by_contra hno
        apply hW
        apply Subrepresentation.ext
        change W.toSubmodule = ⊥
        ext v
        simp only [Submodule.mem_bot]
        constructor
        · intro hv
          by_contra hv0
          exact hno ⟨v, hv, hv0⟩
        · rintro rfl
          exact W.toSubmodule.zero_mem
      obtain ⟨v, hvW, hvne⟩ := hex
      have hsub : ∀ w ∈ W.toSubmodule, ∀ g, ρ g w - w ∈ W.toSubmodule :=
        fun w hw g => W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g hw) hw
      have hbasis : e₀ ∈ W.toSubmodule ∧ e₁ ∈ W.toSubmodule := by
        by_cases hv1 : v 1 ≠ 0
        · have hv1e0 : v 1 • e₀ ∈ W.toSubmodule := hu v ▸ hsub v hvW u
          have he0W : e₀ ∈ W.toSubmodule :=
            inv_smul_smul₀ hv1 e₀ ▸ W.toSubmodule.smul_mem (v 1)⁻¹ hv1e0
          have he1W : e₁ ∈ W.toSubmodule := he01 ▸ hsub e₀ he0W l
          exact ⟨he0W, he1W⟩
        · have hv0 : v 0 ≠ 0 := by
            intro hv0
            apply hvne
            ext i
            fin_cases i
            · exact hv0
            · exact not_not.mp hv1
          have hv0e1 : v 0 • e₁ ∈ W.toSubmodule := hl v ▸ hsub v hvW l
          have he1W : e₁ ∈ W.toSubmodule :=
            inv_smul_smul₀ hv0 e₁ ▸ W.toSubmodule.smul_mem (v 0)⁻¹ hv0e1
          have he0W : e₀ ∈ W.toSubmodule := he10 ▸ hsub e₁ he1W u
          exact ⟨he0W, he1W⟩
      apply Subrepresentation.ext
      change W.toSubmodule = ⊤
      ext w
      simp only [Submodule.mem_top, iff_true]
      have hw : w = w 0 • e₀ + w 1 • e₁ := by
        ext i
        fin_cases i <;> simp [e₀, e₁]
      rw [hw]
      exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem (w 0) hbasis.1)
        (W.toSubmodule.smul_mem (w 1) hbasis.2)
