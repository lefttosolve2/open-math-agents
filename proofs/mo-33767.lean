import OMAStatements.S_mo_33767
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-33767`: Normal Hall subgroups for order `3^k · 2` and nonexistence in `S₄`

1. If `G` is a finite group of order `3 ^ k * 2`, Sylow's first theorem
   (`Sylow.exists_subgroup_card_pow_prime`) produces a subgroup `H ≤ G` of order `3 ^ k`.
   By `Subgroup.index_mul_card`, `H` has index `2`, hence `H.Normal` by
   `Subgroup.normal_of_index_eq_two`.
2. In `S₄ = Equiv.Perm (Fin 4)` (order `24`), suppose `N` is a normal subgroup.
   * If `Nat.card N = 8`, then `S₄ ⧸ N` has order `3`, so every `σ ∈ S₄` with `σ ^ 2 = 1`
     satisfies both `(σ : S₄ ⧸ N) ^ 2 = 1` and `(σ : S₄ ⧸ N) ^ 3 = 1`, hence `σ ∈ N`.
     Exhibiting `9` explicit distinct elements of `S₄` satisfying `σ ^ 2 = 1` (the identity,
     all `6` transpositions, and `2` double transpositions) gives `9 ≤ 8`, contradiction.
   * If `Nat.card N = 3`, then `N` contains an element `σ ≠ 1` with `σ ^ 3 = 1`. Counting
     orbits on `Fin 4` shows that `σ` has a unique fixed point `f : Fin 4`. For each `k : Fin 4`,
     the conjugate `(Equiv.swap f k) * σ * (Equiv.swap f k)⁻¹` lies in `N` and has unique fixed
     point `k`, yielding `4` distinct elements of `N` and contradicting `Nat.card N = 3`.
-/

private lemma exists_subgroup_card_pow_three {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (k : ℕ) (hdvd : 3 ^ k ∣ Nat.card G) :
    ∃ K : Subgroup G, Nat.card K = 3 ^ k :=
  Sylow.exists_subgroup_card_pow_prime 3 hdvd

private def invElems : Fin 9 → Equiv.Perm (Fin 4) :=
  ![1,
    Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3,
    Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 2 * Equiv.swap 1 3]

private def permTuple (σ : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (σ 0, σ 1, σ 2, σ 3)

private lemma invElems_sq (i : Fin 9) : invElems i ^ 2 = 1 := by
  apply Equiv.ext
  intro x
  have h : ∀ (j : Fin 9) (y : Fin 4), (invElems j * invElems j) y = y := by decide
  rw [sq]
  exact h i x

private lemma invElems_injective : Function.Injective invElems := by
  have h : ∀ i j : Fin 9, permTuple (invElems i) = permTuple (invElems j) → i = j := by decide
  intro i j hij
  exact h i j (congrArg permTuple hij)

private lemma not_card_eight (N : Subgroup (Equiv.Perm (Fin 4))) [N.Normal]
    (hcard : Nat.card N = 8) : False := by
  have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hmul : N.index * Nat.card N = Nat.card (Equiv.Perm (Fin 4)) := N.index_mul_card
  rw [hcard, h24] at hmul
  have hqcard : Nat.card (Equiv.Perm (Fin 4) ⧸ N) = 3 := by
    rw [← Subgroup.index_eq_card]
    omega
  have hmem : ∀ i : Fin 9, invElems i ∈ N := by
    intro i
    let q := QuotientGroup.mk' N
    have hq2 : q (invElems i) ^ 2 = 1 := by rw [← map_pow, invElems_sq i, map_one]
    have hq3 : q (invElems i) ^ 3 = 1 := by
      rw [← hqcard]
      exact pow_card_eq_one'
    have hq1 : q (invElems i) = 1 := by
      have h := congrArg (· * q (invElems i)) hq2
      rw [← pow_succ, hq3, one_mul] at h
      exact h.symm
    exact (QuotientGroup.eq_one_iff (invElems i)).mp hq1
  have hle : Nat.card (Fin 9) ≤ Nat.card N :=
    Nat.card_le_card_of_injective (fun i : Fin 9 => (⟨invElems i, hmem i⟩ : N))
      (fun _ _ h => invElems_injective (congrArg Subtype.val h))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, hcard] at hle
  omega

private lemma order_three_unique_fixed (σ : Equiv.Perm (Fin 4)) (h1 : σ ≠ 1) (h3 : σ ^ 3 = 1) :
    ∃ f : Fin 4, σ f = f ∧ ∀ y : Fin 4, σ y = y → y = f := by
  have hcube : ∀ x : Fin 4, σ (σ (σ x)) = x := fun x => by
    have h := Equiv.congr_fun h3 x
    simpa [pow_succ, Equiv.Perm.mul_apply] using h
  have h3distinct : ∀ x : Fin 4, σ x ≠ x → σ (σ x) ≠ x ∧ σ (σ x) ≠ σ x := by
    intro x hx
    refine ⟨fun h => hx ?_, fun h => hx (σ.injective h)⟩
    have := congrArg σ h
    rw [hcube] at this
    exact this.symm
  have hex_fix : ∃ f : Fin 4, σ f = f := by
    by_contra hnofix
    push Not at hnofix
    have h01 : σ 0 ≠ 0 := hnofix 0
    have h02 := (h3distinct 0 h01).1
    have h12 := (h3distinct 0 h01).2
    have hex_fourth : ∃ y : Fin 4, y ≠ 0 ∧ y ≠ σ 0 ∧ y ≠ σ (σ 0) := by
      by_contra hall
      have hor : ∀ y : Fin 4, y.val = 0 ∨ y.val = (σ 0).val ∨ y.val = (σ (σ 0)).val := by
        intro y
        by_cases h1 : y = 0
        · exact Or.inl (by rw [h1]; rfl)
        · by_cases h2 : y = σ 0
          · exact Or.inr (Or.inl (by rw [h2]))
          · by_cases h3 : y = σ (σ 0)
            · exact Or.inr (Or.inr (by rw [h3]))
            · exact absurd ⟨y, h1, h2, h3⟩ hall
      have c1 := hor ⟨1, by decide⟩
      have c2 := hor ⟨2, by decide⟩
      have c3 := hor ⟨3, by decide⟩
      dsimp only at c1 c2 c3
      omega
    rcases hex_fourth with ⟨y, hy0, hy1, hy2⟩
    have hsy_y : σ y ≠ y := hnofix y
    have hsy_0 : σ y ≠ 0 := fun h => hy2 (by
      have := congrArg (fun t => σ (σ t)) h
      rwa [hcube] at this)
    have hsy_1 : σ y ≠ σ 0 := fun h => hy0 (σ.injective h)
    have hsy_2 : σ y ≠ σ (σ 0) := fun h => hy1 (σ.injective h)
    have hlt1 := (σ 0).isLt
    have hlt2 := (σ (σ 0)).isLt
    have hlt3 := y.isLt
    have hlt4 := (σ y).isLt
    simp only [ne_eq, Fin.ext_iff] at h01 h02 h12 hy0 hy1 hy2 hsy_y hsy_0 hsy_1 hsy_2
    have h0v : (0 : Fin 4).val = 0 := rfl
    omega
  rcases hex_fix with ⟨f, hf⟩
  refine ⟨f, hf, fun y hy => ?_⟩
  by_contra hyf
  have hex_move : ∃ z : Fin 4, σ z ≠ z := by
    by_contra hall
    push Not at hall
    exact h1 (Equiv.ext hall)
  rcases hex_move with ⟨z, hz⟩
  have hz2 := (h3distinct z hz).1
  have hz12 := (h3distinct z hz).2
  have hzf : z ≠ f := fun h => hz (h ▸ hf)
  have hzy : z ≠ y := fun h => hz (h ▸ hy)
  have hszf : σ z ≠ f := fun h => hzf (σ.injective (h.trans hf.symm))
  have hszy : σ z ≠ y := fun h => hzy (σ.injective (h.trans hy.symm))
  have hsszf : σ (σ z) ≠ f := fun h => hszf (σ.injective (h.trans hf.symm))
  have hsszy : σ (σ z) ≠ y := fun h => hszy (σ.injective (h.trans hy.symm))
  have hlt1 := f.isLt
  have hlt2 := y.isLt
  have hlt3 := z.isLt
  have hlt4 := (σ z).isLt
  have hlt5 := (σ (σ z)).isLt
  simp only [Fin.ext_iff] at hz hz2 hz12 hyf hzf hzy hszf hszy hsszf hsszy
  omega

private lemma not_card_three (N : Subgroup (Equiv.Perm (Fin 4))) [N.Normal]
    (hcard : Nat.card N = 3) : False := by
  have hex : ∃ x : N, x ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : Nat.card N ≤ Nat.card Unit :=
      Nat.card_le_card_of_injective (fun _ : N => ())
        (fun a b _ => (hall a).trans (hall b).symm)
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_unit] at hle
    omega
  rcases hex with ⟨x, hx⟩
  have hx1 : x.1 ≠ 1 := fun h => hx (Subtype.ext h)
  have hx3 : x.1 ^ 3 = 1 := by
    have hpow : x ^ Nat.card N = 1 := pow_card_eq_one'
    rw [hcard] at hpow
    have hval := congrArg Subtype.val hpow
    simpa using hval
  rcases order_three_unique_fixed x.1 hx1 hx3 with ⟨f, hf, huniq⟩
  let g : Fin 4 → Equiv.Perm (Fin 4) := fun k => Equiv.swap f k * x.1 * (Equiv.swap f k)⁻¹
  have hg_mem : ∀ k : Fin 4, g k ∈ N := fun k =>
    Subgroup.Normal.conj_mem ‹N.Normal› x.1 x.2 (Equiv.swap f k)
  have hg_fix : ∀ k y : Fin 4, g k y = y ↔ y = k := by
    intro k y
    dsimp only [g]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_swap]
    constructor
    · intro h
      have h' : x.1 (Equiv.swap f k y) = Equiv.swap f k y := by
        have := congrArg (Equiv.swap f k) h
        simpa [Equiv.swap_apply_self] using this
      have hfk : Equiv.swap f k y = f := huniq _ h'
      have := congrArg (Equiv.swap f k) hfk
      simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using this
    · rintro rfl
      rw [Equiv.swap_apply_right, hf, Equiv.swap_apply_left]
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ heq
    have hfix1 : g k₁ k₁ = k₁ := (hg_fix k₁ k₁).mpr rfl
    rw [heq] at hfix1
    exact (hg_fix k₂ k₁).mp hfix1
  have hle : Nat.card (Fin 4) ≤ Nat.card N :=
    Nat.card_le_card_of_injective (fun k : Fin 4 => (⟨g k, hg_mem k⟩ : N))
      (fun _ _ h => hg_inj (congrArg Subtype.val h))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, hcard] at hle
  omega

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ k hcard
    rcases @exists_subgroup_card_pow_three G _ _ ⟨by decide⟩ k ⟨2, hcard⟩ with ⟨H, hH⟩
    have hmul : H.index * Nat.card H = Nat.card G := H.index_mul_card
    rw [hH, hcard] at hmul
    have hpos : 0 < 3 ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (by norm_num))
    have hidx : H.index = 2 := by
      have : H.index * 3 ^ k = 2 * 3 ^ k := by linarith
      exact Nat.eq_of_mul_eq_mul_right hpos this
    exact ⟨H, Subgroup.normal_of_index_eq_two hidx, hH⟩
  · rintro ⟨N, hN, hcard | hcard⟩
    · exact @not_card_eight N hN hcard
    · exact @not_card_three N hN hcard
