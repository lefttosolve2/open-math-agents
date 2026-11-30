import OMAStatements.S_mo_164337

/-!
# Proof of `mo-164337`: Maximum number of facets of `{x ∈ ℝⁿ | ∑_i |D_i x| ≤ 1}`

For `D : Fin p → (Fin n → ℝ) →ₗ[ℝ] ℝ` with `x ↦ (D i x)` injective:
1. A linear form `u` is a facet of `{x | gauge D x ≤ 1}` iff `u = ∑ i, sgn(σ i) • D i` for some
   sign vector `σ : Fin p → Bool` realized on an open region `{x | ∀ i, (D i = 0 → σ i = true) ∧
   (D i ≠ 0 → sgn(σ i) * D i x > 0)}`. Moreover, distinct realized sign vectors give distinct
   facets.
2. **Upper bound (Schläfli / Zaslavsky)**: By induction on `p` (splitting on the last functional
   `D_p` and intersecting with `ker D_p` via convexity of open sign cones), the number of realized
   sign vectors of `p` linear functionals on an `n`-dimensional real vector space is at most
   `2 * ∑ j ∈ Finset.range n, (p - 1).choose j`.
3. **Lower bound (Vandermonde / moment curve)**: Taking `D_i(x) = ∑_{k < n} (i : ℝ)^k * x k`
   (polynomial evaluation at `0, 1, ..., p - 1`), `x ↦ (D_i x)` is injective since `n ≤ p`, and
   every sign vector `σ : Fin p → Bool` with at most `n - 1` adjacent sign changes is realized by
   `± ∏_{r} (t - (i_r + 1/2))`. There are exactly `2 * ∑ j ∈ Finset.range n, (p - 1).choose j`
   such sign vectors.
-/

open OMA.S_mo_164337
open scoped Classical

namespace OMA.Mo164337Proof

private def signVal (b : Bool) : ℝ := if b then 1 else -1

private lemma signVal_abs (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num [signVal]

private lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

private lemma signVal_inj : Function.Injective signVal := by
  intro a b h
  cases a <;> cases b <;> simp [signVal] at h ⊢ <;> linarith

private def schlafli (n p : ℕ) : ℕ :=
  2 * ∑ j ∈ Finset.range n, (p - 1).choose j

private lemma schlafli_one (p : ℕ) : schlafli 1 p = 2 := by
  simp [schlafli]

private lemma schlafli_p_one {n : ℕ} (hn : 0 < n) : schlafli n 1 = 2 := by
  unfold schlafli
  have hsum : ∑ j ∈ Finset.range n, (0 : ℕ).choose j = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)
    · intro hnot
      exact absurd (Finset.mem_range.mpr hn) hnot
  simp [hsum]

private lemma schlafli_step {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    schlafli (n + 1) (p + 1) = schlafli (n + 1) p + schlafli n p := by
  unfold schlafli
  rw [← mul_add]
  congr 1
  have hp1 : p - 1 + 1 = p := by omega
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ' (fun j => p.choose j) n]
  rw [Finset.sum_range_succ' (fun j => (p - 1).choose j) n]
  simp only [Nat.choose_zero_right]
  have hsum : ∑ k ∈ Finset.range n, p.choose (k + 1) =
      ∑ k ∈ Finset.range n, (p - 1).choose (k + 1) + ∑ j ∈ Finset.range n, (p - 1).choose j := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Nat.choose_succ_succ, add_comm]
  omega

/-- Sign vectors realized by `p` linear functionals on an `ℝ`-vector space `E`, forcing `true`
on zero functionals so the count matches the number of distinct facets. -/
private def Realized {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (L : Fin p → E →ₗ[ℝ] ℝ) (σ : Fin p → Bool) : Prop :=
  (∀ i, L i = 0 → σ i = true) ∧
  ∃ x : E, ∀ i, L i ≠ 0 → 0 < signVal (σ i) * L i x

private noncomputable def realizedSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (L : Fin p → E →ₗ[ℝ] ℝ) : Finset (Fin p → Bool) :=
  Finset.univ.filter (Realized L)

/-- Upper bound: on any finite-dimensional real vector space of dimension `≤ n`, `p` linear
functionals realize at most `schlafli n p` sign vectors (for `n ≥ 1, p ≥ 1`). -/
private lemma card_realized_le :
    ∀ (p : ℕ), 0 < p →
      ∀ (n : ℕ), 0 < n →
        ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
          Module.finrank ℝ E ≤ n →
          ∀ (L : Fin p → E →ₗ[ℝ] ℝ),
            (realizedSet L).card ≤ schlafli n p := by
  intro p hp
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
      intro n hn E _ _ _ _ L
      rw [schlafli_p_one hn]
      have hcard : (realizedSet L).card ≤ Fintype.card (Fin 1 → Bool) :=
        Finset.card_le_univ _
      simpa using hcard
    | succ p' =>
      set m := p' + 1
      have hm : 0 < m := Nat.succ_pos p'
      intro n hn E _ _ _ hdim L
      let L0 : Fin m → E →ₗ[ℝ] ℝ := fun i => L i.castSucc
      let f : E →ₗ[ℝ] ℝ := L (Fin.last m)
      -- Split realizedSet L by restricting to the first m coordinates
      let restrict : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun σ i => σ i.castSucc
      have hmem_res : ∀ σ ∈ realizedSet L, restrict σ ∈ realizedSet L0 := by
        intro σ hσ
        rw [realizedSet, Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i hi; exact hσ.2.1 i.castSucc hi
        · obtain ⟨x, hx⟩ := hσ.2.2
          exact ⟨x, fun i hi => hx i.castSucc hi⟩
      -- If f = 0, every σ ∈ realizedSet L has σ (last m) = true, so restrict is injective!
      by_cases hf0 : f = 0
      · have hinj : Set.InjOn restrict (realizedSet L : Set (Fin (m + 1) → Bool)) := by
          intro σ₁ h₁ σ₂ h₂ heq
          funext i
          refine Fin.lastCases ?_ (fun j => congr_fun heq j) i
          have hs1 : σ₁ (Fin.last m) = true :=
            (Finset.mem_filter.mp h₁).2.1 (Fin.last m) hf0
          have hs2 : σ₂ (Fin.last m) = true :=
            (Finset.mem_filter.mp h₂).2.1 (Fin.last m) hf0
          rw [hs1, hs2]
        calc (realizedSet L).card
            ≤ (realizedSet L0).card :=
              Finset.card_le_card_of_injOn restrict (fun σ hσ => hmem_res σ hσ) hinj
          _ ≤ schlafli n m := ih hm n hn hdim L0
          _ ≤ schlafli n (m + 1) := by
              unfold schlafli
              refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun j _ => ?_)
              exact Nat.choose_le_choose j (by omega)
      -- Now f ≠ 0!
      -- If n = 1, finrank E ≤ 1: any nonzero x spans E, so at most 2 regions (x and -x).
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn_gt1
      · rw [schlafli_one]
        -- Pick a nonzero vector e0 ∈ E (exists since f ≠ 0)
        have hex0 : ∃ e0 : E, f e0 ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hf0 (LinearMap.ext hall)
        obtain ⟨e0, he0⟩ := hex0
        have hspan : ∀ x : E, ∃ c : ℝ, x = c • e0 := by
          intro x
          have hker : LinearMap.ker f = ⊥ := by
            have h1 : Module.finrank ℝ (LinearMap.ker f) + Module.finrank ℝ (LinearMap.range f) =
                Module.finrank ℝ E := LinearMap.finrank_range_add_finrank_ker f |>.symm |> fun h => by linarith
            have hr : 1 ≤ Module.finrank ℝ (LinearMap.range f) := by
              have hne : LinearMap.range f ≠ ⊥ := by
                intro hbot
                have : f e0 ∈ LinearMap.range f := ⟨e0, rfl⟩
                rw [hbot, Submodule.mem_bot] at this
                exact he0 this
              exact Submodule.one_le_finrank_iff.mpr hne
            have hk0 : Module.finrank ℝ (LinearMap.ker f) = 0 := by omega
            exact Submodule.finrank_eq_zero.mp hk0
          refine ⟨f x / f e0, ?_⟩
          have hdiff : x - (f x / f e0) • e0 ∈ LinearMap.ker f := by
            rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ he0, sub_self]
          rw [hker, Submodule.mem_bot, sub_eq_zero] at hdiff
          exact hdiff
        -- Every realized σ is determined by whether f x > 0 or f x < 0!
        have hcard_le : (realizedSet L).card ≤ (Finset.univ : Finset Bool).card := by
          refine Finset.card_le_card_of_injOn (fun σ => σ (Fin.last m)) (fun _ _ => Finset.mem_univ _) ?_
          intro σ₁ h₁ σ₂ h₂ heq
          obtain ⟨h1z, x₁, hx₁⟩ := (Finset.mem_filter.mp h₁).2
          obtain ⟨h2z, x₂, hx₂⟩ := (Finset.mem_filter.mp h₂).2
          obtain ⟨c₁, rfl⟩ := hspan x₁
          obtain ⟨c₂, rfl⟩ := hspan x₂
          have hpos1 : 0 < signVal (σ₁ (Fin.last m)) * (c₁ * f e0) := by
            simpa [f, map_smul, smul_eq_mul] using hx₁ (Fin.last m) hf0
          have hpos2 : 0 < signVal (σ₂ (Fin.last m)) * (c₂ * f e0) := by
            simpa [f, map_smul, smul_eq_mul] using hx₂ (Fin.last m) hf0
          dsimp only at heq
          rw [heq] at hpos1
          have hsame_sign : 0 < c₁ * c₂ := by
            have hprod := mul_pos hpos1 hpos2
            have hrew : (signVal (σ₂ (Fin.last m)) * (c₁ * f e0)) *
                (signVal (σ₂ (Fin.last m)) * (c₂ * f e0)) =
                (signVal (σ₂ (Fin.last m)) * signVal (σ₂ (Fin.last m))) * (f e0) ^ 2 * (c₁ * c₂) := by ring
            rw [hrew, signVal_mul_self, one_mul] at hprod
            have hf2 : 0 < (f e0) ^ 2 := sq_pos_of_ne_zero he0
            exact pos_of_mul_pos_right hprod (le_of_lt hf2)
          funext i
          by_cases hi : L i = 0
          · rw [h1z i hi, h2z i hi]
          · have h1i : 0 < signVal (σ₁ i) * (c₁ * L i e0) := by
              simpa [map_smul, smul_eq_mul] using hx₁ i hi
            have h2i : 0 < signVal (σ₂ i) * (c₂ * L i e0) := by
              simpa [map_smul, smul_eq_mul] using hx₂ i hi
            have hprod := mul_pos h1i h2i
            have hrew : (signVal (σ₁ i) * (c₁ * L i e0)) * (signVal (σ₂ i) * (c₂ * L i e0)) =
                (signVal (σ₁ i) * signVal (σ₂ i)) * ((c₁ * c₂) * (L i e0) ^ 2) := by ring
            rw [hrew] at hprod
            have hLi_ne : L i e0 ≠ 0 := by
              intro h0
              rw [h0, mul_zero, mul_zero] at h1i
              exact lt_irrefl 0 h1i
            have hpos_rhs : 0 < (c₁ * c₂) * (L i e0) ^ 2 := mul_pos hsame_sign (sq_pos_of_ne_zero hLi_ne)
            have hsprod : 0 < signVal (σ₁ i) * signVal (σ₂ i) :=
              pos_of_mul_pos_left hprod (le_of_lt hpos_rhs)
            cases hσ1 : σ₁ i <;> cases hσ2 : σ₂ i <;>
              simp [hσ1, hσ2, signVal] at hsprod ⊢ <;> linarith
        simpa using hcard_le
      -- Now n ≥ 2 and f ≠ 0!
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hn' : 0 < n' := by omega
        rw [schlafli_step hn' hm]
        let K := LinearMap.ker f
        let LK : Fin m → K →ₗ[ℝ] ℝ := fun i => (L0 i).comp K.subtype
        have hK_dim : Module.finrank ℝ K ≤ n' := by
          have hr : 1 ≤ Module.finrank ℝ (LinearMap.range f) := by
            have hne : LinearMap.range f ≠ ⊥ := by
              intro hbot
              apply hf0
              ext x
              have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
              rw [hbot, Submodule.mem_bot] at hx
              exact hx
            exact Submodule.one_le_finrank_iff.mpr hne
          have hadd := LinearMap.finrank_range_add_finrank_ker f
          dsimp only [K]
          omega
        -- Split realizedSet L into those with σ (last m) = true and false
        -- Even cleaner: count fibers of `restrict : realizedSet L → realizedSet L0`!
        let splitSet : Finset (Fin m → Bool) :=
          (realizedSet L0).filter fun τ =>
            (Fin.snoc τ true ∈ realizedSet L) ∧ (Fin.snoc τ false ∈ realizedSet L)
        have hcard_split : (realizedSet L).card ≤ (realizedSet L0).card + splitSet.card := by
          -- Partition realizedSet L by last bit = true vs false
          let A := (realizedSet L).filter fun σ => σ (Fin.last m) = true
          let B := (realizedSet L).filter fun σ => σ (Fin.last m) = false
          have hAB : (realizedSet L).card = A.card + B.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext σ; simp only [A, B, Finset.mem_union, Finset.mem_filter]
              cases σ (Fin.last m) <;> simp
            · rw [Finset.disjoint_filter]; intro σ _ h1 h2; rw [h1] at h2; cases h2
          let A' := A.image restrict
          let B' := B.image restrict
          have hA_eq : A.card = A'.card := by
            refine (Finset.card_image_of_injOn ?_).symm
            intro σ₁ h₁ σ₂ h₂ heq
            funext i
            refine Fin.lastCases ?_ (fun j => congr_fun heq j) i
            rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
          have hB_eq : B.card = B'.card := by
            refine (Finset.card_image_of_injOn ?_).symm
            intro σ₁ h₁ σ₂ h₂ heq
            funext i
            refine Fin.lastCases ?_ (fun j => congr_fun heq j) i
            rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
          have hunion : A' ∪ B' ⊆ realizedSet L0 := by
            intro τ hτ
            rcases Finset.mem_union.mp hτ with hA | hB
            · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hA
              exact hmem_res σ (Finset.mem_filter.mp hσ).1
            · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hB
              exact hmem_res σ (Finset.mem_filter.mp hσ).1
          have hinter : A' ∩ B' ⊆ splitSet := by
            intro τ hτ
            obtain ⟨hA, hB⟩ := Finset.mem_inter.mp hτ
            obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨σ₂, hσ₂, h2eq⟩ := Finset.mem_image.mp hB
            have hsnoc1 : Fin.snoc (restrict σ₁) true = σ₁ := by
              funext i
              refine Fin.lastCases ?_ (fun j => by simp [restrict]) i
              simp [(Finset.mem_filter.mp hσ₁).2]
            have hsnoc2 : Fin.snoc (restrict σ₁) false = σ₂ := by
              funext i
              refine Fin.lastCases ?_ (fun j => by simp [restrict, ← h2eq]) i
              simp [(Finset.mem_filter.mp hσ₂).2]
            rw [Finset.mem_filter]
            refine ⟨hmem_res σ₁ (Finset.mem_filter.mp hσ₁).1, ?_, ?_⟩
            · rw [hsnoc1]; exact (Finset.mem_filter.mp hσ₁).1
            · rw [hsnoc2]; exact (Finset.mem_filter.mp hσ₂).1
          have hcu := Finset.card_union_add_card_inter A' B'
          have h1 := Finset.card_le_card hunion
          have h2 := Finset.card_le_card hinter
          omega
        -- Every τ ∈ splitSet maps injectively into realizedSet LK!
        -- Wait: a functional L0 i might vanish on K while nonzero on E; adjust those bits to true!
        -- Wait: if L0 i vanishes on K = ker f, then L0 i = c * f for some c ≠ 0!
        -- Then for x₁ with f x₁ > 0 and x₂ with f x₂ < 0, L0 i x₁ and L0 i x₂ have OPPOSITE signs!
        -- So τ CANNOT have BOTH Fin.snoc τ true AND Fin.snoc τ false realized!!
        have hno_vanish : ∀ τ ∈ splitSet, ∀ i : Fin m, LK i = 0 → L0 i = 0 := by
          intro τ hτ i hLKi
          by_contra hL0i
          -- Since ker f ⊆ ker (L0 i), L0 i = c • f for some c ≠ 0
          obtain ⟨e0, he0⟩ : ∃ e0 : E, f e0 ≠ 0 := by
            by_contra hall; push Not at hall; exact hf0 (LinearMap.ext hall)
          let c : ℝ := L0 i e0 / f e0
          have hL0_eq : ∀ x : E, L0 i x = c * f x := by
            intro x
            have hmemK : x - (f x / f e0) • e0 ∈ K := by
              rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ he0, sub_self]
            have h0 : L0 i (x - (f x / f e0) • e0) = 0 := by
              have := LinearMap.congr_fun hLKi ⟨_, hmemK⟩
              simpa [LK] using this
            rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
            rw [h0]; dsimp [c]; ring
          have hc0 : c ≠ 0 := by
            intro hc
            apply hL0i
            ext x; rw [hL0_eq x, hc, zero_mul]; rfl
          obtain ⟨_, hT, hF⟩ := Finset.mem_filter.mp hτ
          obtain ⟨_, x1, hx1⟩ := (Finset.mem_filter.mp hT).2
          obtain ⟨_, x2, hx2⟩ := (Finset.mem_filter.mp hF).2
          have hf1 : 0 < f x1 := by
            have := hx1 (Fin.last m) hf0
            simpa [f, signVal] using this
          have hf2 : f x2 < 0 := by
            have := hx2 (Fin.last m) hf0
            simp only [f, Fin.snoc_last, signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at this
            linarith
          have h1 : 0 < signVal (τ i) * (c * f x1) := by
            have := hx1 i.castSucc hL0i
            simpa [L0, hL0_eq] using this
          have h2 : 0 < signVal (τ i) * (c * f x2) := by
            have := hx2 i.castSucc hL0i
            simpa [L0, hL0_eq] using this
          have hprod := mul_pos h1 h2
          have hrew : (signVal (τ i) * (c * f x1)) * (signVal (τ i) * (c * f x2)) =
              (signVal (τ i) * signVal (τ i)) * c ^ 2 * (f x1 * f x2) := by ring
          rw [hrew, signVal_mul_self, one_mul] at hprod
          have hneg : f x1 * f x2 < 0 := mul_neg_of_pos_of_neg hf1 hf2
          have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
          nlinarith
        have hsplit_sub : splitSet ⊆ realizedSet LK := by
          intro τ hτ
          rw [realizedSet, Finset.mem_filter]
          obtain ⟨hτ0, hT, hF⟩ := Finset.mem_filter.mp hτ
          obtain ⟨h0z, _, _⟩ := (Finset.mem_filter.mp hτ0).2
          obtain ⟨_, x1, hx1⟩ := (Finset.mem_filter.mp hT).2
          obtain ⟨_, x2, hx2⟩ := (Finset.mem_filter.mp hF).2
          have hf1 : 0 < f x1 := by
            simpa [f, signVal] using hx1 (Fin.last m) hf0
          have hf2 : f x2 < 0 := by
            have := hx2 (Fin.last m) hf0
            simp only [f, Fin.snoc_last, signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at this
            linarith
          refine ⟨Finset.mem_univ _, fun i hi => h0z i (hno_vanish τ hτ i hi), ?_⟩
          let z : E := (-f x2) • x1 + (f x1) • x2
          have hzK : z ∈ K := by
            rw [LinearMap.mem_ker, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            ring
          refine ⟨⟨z, hzK⟩, fun i hi => ?_⟩
          have hL0i : L0 i ≠ 0 := fun h0 => hi (by ext ⟨y, _⟩; simp [LK, h0])
          have h1 : 0 < signVal (τ i) * L0 i x1 := by
            simpa [L0] using hx1 i.castSucc hL0i
          have h2 : 0 < signVal (τ i) * L0 i x2 := by
            simpa [L0] using hx2 i.castSucc hL0i
          change 0 < signVal (τ i) * L0 i z
          simp only [z, map_add, map_smul, smul_eq_mul]
          nlinarith
        have h1 := ih hm (n' + 1) hn hdim L0
        have h2 := le_trans (Finset.card_le_card hsplit_sub) (ih hm n' hn' hK_dim LK)
        omega

/-- Linear form `u_σ = ∑ i, signVal (σ i) • D i`. -/
private def facetForm {n p : ℕ} (D : Fin p → Form n) (σ : Fin p → Bool) : Form n :=
  ∑ i : Fin p, signVal (σ i) • D i

private lemma facetForm_le_gauge {n p : ℕ} (D : Fin p → Form n) (σ : Fin p → Bool) (x : V n) :
    facetForm D σ x ≤ S_mo_164337.gauge D x := by
  simp only [facetForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, S_mo_164337.gauge]
  refine Finset.sum_le_sum fun i _ => ?_
  cases σ i <;> simp [signVal, le_abs_self, neg_le_abs]

private lemma facetForm_eq_gauge_of_pos {n p : ℕ} {D : Fin p → Form n} {σ : Fin p → Bool} {x : V n}
    (hx : ∀ i, 0 ≤ signVal (σ i) * D i x) :
    facetForm D σ x = S_mo_164337.gauge D x := by
  simp only [facetForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, S_mo_164337.gauge]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hx i
  cases hσ : σ i
  · simp only [hσ, signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hi ⊢
    rw [abs_of_nonpos (by linarith)]
  · simp only [hσ, signVal, ↓reduceIte, one_mul] at hi ⊢
    rw [abs_of_nonneg hi]

private lemma gauge_pos_of_ne_zero {n p : ℕ} {D : Fin p → Form n}
    (hinj : Function.Injective (fun (x : V n) i => D i x)) {x : V n} (hx : x ≠ 0) :
    0 < S_mo_164337.gauge D x := by
  have hex : ∃ i, D i x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    apply hinj
    funext i
    simp [hall i]
  obtain ⟨i, hi⟩ := hex
  have h1 : 0 < |D i x| := abs_pos.mpr hi
  have h2 : |D i x| ≤ S_mo_164337.gauge D x :=
    Finset.single_le_sum (fun j _ => abs_nonneg (D j x)) (Finset.mem_univ i)
  linarith

private lemma gauge_smul {n p : ℕ} (D : Fin p → Form n) {c : ℝ} (hc : 0 ≤ c) (x : V n) :
    S_mo_164337.gauge D (c • x) = c * S_mo_164337.gauge D x := by
  simp only [S_mo_164337.gauge, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hc, Finset.mul_sum]

private lemma gauge_add_le {n p : ℕ} (D : Fin p → Form n) (x y : V n) :
    S_mo_164337.gauge D (x + y) ≤ S_mo_164337.gauge D x + S_mo_164337.gauge D y := by
  simp only [S_mo_164337.gauge, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

private lemma facet_of_realized {n p : ℕ} {D : Fin p → Form n}
    (hinj : Function.Injective (fun (x : V n) i => D i x))
    {σ : Fin p → Bool} (hσ : Realized D σ) :
    Facet D (facetForm D σ) := by
  refine ⟨fun x hx => le_trans (facetForm_le_gauge D σ x) hx, ?_⟩
  obtain ⟨_, x₀, hx₀⟩ := hσ
  rw [eq_top_iff]
  intro y _
  by_cases hy0 : y = 0
  · rw [hy0]; exact Submodule.zero_mem _
  have hDi_exists : ∃ i, D i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hy0
    apply hinj
    funext i
    simp [hall i]
  obtain ⟨i₀, hi₀⟩ := hDi_exists
  have hx₀_ne' : x₀ ≠ 0 := by
    intro h0
    have := hx₀ i₀ hi₀
    simp [h0] at this
  -- Pick ε > 0 small enough that x₀ + ε • y stays in the open region
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ i, D i ≠ 0 → 0 < signVal (σ i) * D i (x₀ + ε • y) := by
    let S := Finset.univ.filter (fun i : Fin p => D i ≠ 0)
    have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let bound : Fin p → ℝ := fun i =>
      (signVal (σ i) * D i x₀) / (|D i y| + 1)
    let ε := (S.inf' hS_ne bound) / 2
    have hεpos : 0 < ε := by
      have hinf : 0 < S.inf' hS_ne bound := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        have hpos := hx₀ i (Finset.mem_filter.mp hi).2
        dsimp [bound]
        positivity
      dsimp only [ε]
      linarith
    refine ⟨ε, hεpos, fun i hDi => ?_⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDi⟩
    have hle : S.inf' hS_ne bound ≤ bound i := Finset.inf'_le bound hiS
    have hden : 0 < |D i y| + 1 := by positivity
    have hmul : ε * (|D i y| + 1) < signVal (σ i) * D i x₀ := by
      have h1 : ε < bound i := by
        have hpos := hx₀ i hDi
        have hbpos : 0 < bound i := by dsimp [bound]; positivity
        dsimp [ε]; linarith
      exact (lt_div_iff₀ hden).mp h1
    have habs : |signVal (σ i) * D i y| = |D i y| := by
      rw [abs_mul, signVal_abs, one_mul]
    have hneg_le : -(ε * |D i y|) ≤ ε * (signVal (σ i) * D i y) := by
      have := neg_abs_le (signVal (σ i) * D i y)
      rw [habs] at this
      nlinarith
    rw [map_add, map_smul, smul_eq_mul, mul_add]
    nlinarith
  obtain ⟨ε, hεpos, hxε⟩ := hex_eps
  have hmem_span : ∀ z : V n, (∀ i, D i ≠ 0 → 0 < signVal (σ i) * D i z) →
      z ∈ Submodule.span ℝ {x : V n | gauge D x ≤ 1 ∧ facetForm D σ x = 1} := by
    intro z hz
    have hz_ne : z ≠ 0 := by
      intro h0; have := hz i₀ hi₀; simp [h0] at this
    have hgpos : 0 < gauge D z := gauge_pos_of_ne_zero hinj hz_ne
    have hnn : ∀ i, 0 ≤ signVal (σ i) * D i z := fun i => by
      by_cases hDi : D i = 0
      · simp [hDi]
      · exact le_of_lt (hz i hDi)
    let w : V n := (gauge D z)⁻¹ • z
    have hw_mem : w ∈ {x : V n | gauge D x ≤ 1 ∧ facetForm D σ x = 1} := by
      refine ⟨?_, ?_⟩
      · rw [gauge_smul D (inv_nonneg.mpr (le_of_lt hgpos)), inv_mul_cancel₀ hgpos.ne']
      · rw [map_smul, smul_eq_mul, facetForm_eq_gauge_of_pos hnn, inv_mul_cancel₀ hgpos.ne']
    have hz_eq : z = gauge D z • w := by
      simp [w, smul_smul, mul_inv_cancel₀ hgpos.ne']
    rw [hz_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hw_mem)
  have h1 := hmem_span x₀ hx₀
  have h2 := hmem_span (x₀ + ε • y) hxε
  have hdiff : ε • y ∈ Submodule.span ℝ {x : V n | gauge D x ≤ 1 ∧ facetForm D σ x = 1} := by
    have : ε • y = (x₀ + ε • y) - x₀ := by abel
    rw [this]
    exact Submodule.sub_mem _ h2 h1
  have hy_eq : y = ε⁻¹ • (ε • y) := by
    rw [smul_smul, inv_mul_cancel₀ hεpos.ne', one_smul]
  rw [hy_eq]
  exact Submodule.smul_mem _ _ hdiff

private lemma facet_iff_exists_realized {n p : ℕ} (hn : 0 < n) {D : Fin p → Form n}
    (hinj : Function.Injective (fun (x : V n) i => D i x)) (u : Form n) :
    Facet D u ↔ ∃ σ : Fin p → Bool, Realized D σ ∧ u = facetForm D σ := by
  constructor
  · rintro ⟨hle, hspan⟩
    let S : Set (V n) := {x : V n | S_mo_164337.gauge D x ≤ 1 ∧ u x = 1}
    have hex_fin : ∀ k : Fin n, ∃ Fk : Finset (V n), (↑Fk : Set (V n)) ⊆ S ∧
        Pi.single k (1 : ℝ) ∈ Submodule.span ℝ (Fk : Set (V n)) := by
      intro k
      have hk : Pi.single k (1 : ℝ) ∈ Submodule.span ℝ S := by rw [hspan]; trivial
      obtain ⟨f, t, htsub, _, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hk
      refine ⟨t, htsub, ?_⟩
      rw [← hsum]
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ha)
    choose Fk hFk_sub hFk_mem using hex_fin
    let F : Finset (V n) := Finset.univ.biUnion Fk
    have hF_sub : (F : Set (V n)) ⊆ S := by
      intro x hx
      obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
      exact hFk_sub k hxk
    have hF_span : Submodule.span ℝ (F : Set (V n)) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y = ∑ k : Fin n, y k • Pi.single k (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono (Finset.subset_biUnion_of_mem Fk (Finset.mem_univ k)) (hFk_mem k)
    have hF_ne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.coe_empty, Submodule.span_empty] at hF_span
      have h1 : (1 : V n) ∈ (⊤ : Submodule ℝ (V n)) := trivial
      rw [← hF_span, Submodule.mem_bot] at h1
      have h0 : ((1 : V n) ⟨0, hn⟩) = 0 := by rw [h1]; rfl
      simp at h0
    -- Take the average x₀ of all vectors in F
    let x₀ : V n := ((F.card : ℝ)⁻¹) • ∑ x ∈ F, x
    have hcard_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF_ne.card_pos
    have hu_x₀ : u x₀ = 1 := by
      simp only [x₀, map_smul, map_sum, smul_eq_mul]
      have hsum : ∑ x ∈ F, u x = (F.card : ℝ) := by
        calc ∑ x ∈ F, u x = ∑ _x ∈ F, (1 : ℝ) :=
              Finset.sum_congr rfl fun x hx => (hF_sub hx).2
          _ = (F.card : ℝ) := by simp
      rw [hsum, inv_mul_cancel₀ hcard_pos.ne']
    have hgx₀_le : S_mo_164337.gauge D x₀ ≤ 1 := by
      rw [gauge_smul D (inv_nonneg.mpr (le_of_lt hcard_pos))]
      have hsum_le : S_mo_164337.gauge D (∑ x ∈ F, x) ≤ ∑ x ∈ F, S_mo_164337.gauge D x := by
        simp only [S_mo_164337.gauge, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      have hsum1 : ∑ x ∈ F, gauge D x ≤ (F.card : ℝ) := by
        calc ∑ x ∈ F, gauge D x ≤ ∑ _x ∈ F, (1 : ℝ) :=
              Finset.sum_le_sum fun x hx => (hF_sub hx).1
          _ = (F.card : ℝ) := by simp
      calc (F.card : ℝ)⁻¹ * gauge D (∑ x ∈ F, x)
          ≤ (F.card : ℝ)⁻¹ * (F.card : ℝ) :=
            mul_le_mul_of_nonneg_left (le_trans hsum_le hsum1) (inv_nonneg.mpr (le_of_lt hcard_pos))
        _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
    have hgx₀_eq : gauge D x₀ = 1 := by
      by_contra hne
      have hlt : gauge D x₀ < 1 := lt_of_le_of_ne hgx₀_le hne
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0; rw [h0, map_zero] at hu_x₀; norm_num at hu_x₀
      have hpos : 0 < gauge D x₀ := gauge_pos_of_ne_zero hinj hx₀_ne
      let z := (gauge D x₀)⁻¹ • x₀
      have hgz : gauge D z ≤ 1 := by
        rw [gauge_smul D (inv_nonneg.mpr (le_of_lt hpos)), inv_mul_cancel₀ hpos.ne']
      have huz : u z ≤ 1 := hle z hgz
      rw [map_smul, smul_eq_mul, hu_x₀, mul_one] at huz
      have hinv_gt : 1 < (gauge D x₀)⁻¹ := (one_lt_inv₀ hpos).mpr hlt
      linarith
    -- Equality in triangle inequality: |D i (∑ x ∈ F, x)| = ∑ x ∈ F, |D i x| for every i!
    have htri_eq : ∀ i : Fin p, |D i (∑ x ∈ F, x)| = ∑ x ∈ F, |D i x| := by
      have hsum_eq : ∑ i : Fin p, |D i (∑ x ∈ F, x)| = ∑ i : Fin p, ∑ x ∈ F, |D i x| := by
        have hL : ∑ i : Fin p, |D i (∑ x ∈ F, x)| = (F.card : ℝ) := by
          have h1 : gauge D x₀ = (F.card : ℝ)⁻¹ * ∑ i : Fin p, |D i (∑ x ∈ F, x)| := by
            rw [gauge_smul D (inv_nonneg.mpr (le_of_lt hcard_pos))]; rfl
          rw [hgx₀_eq] at h1
          have := congr_arg ((F.card : ℝ) * ·) h1
          rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at this
          exact this.symm
        have hR_le : ∑ i : Fin p, ∑ x ∈ F, |D i x| ≤ (F.card : ℝ) := by
          rw [Finset.sum_comm]
          calc ∑ x ∈ F, gauge D x ≤ ∑ _x ∈ F, (1 : ℝ) :=
                Finset.sum_le_sum fun x hx => (hF_sub hx).1
            _ = (F.card : ℝ) := by simp
        have hLR : ∑ i : Fin p, |D i (∑ x ∈ F, x)| ≤ ∑ i : Fin p, ∑ x ∈ F, |D i x| :=
          Finset.sum_le_sum fun i _ => by rw [map_sum]; exact Finset.abs_sum_le_sum_abs _ _
        linarith
      intro i
      have hle_all : ∀ j ∈ (Finset.univ : Finset (Fin p)),
          |D j (∑ x ∈ F, x)| ≤ ∑ x ∈ F, |D j x| := fun j _ => by
        rw [map_sum]; exact Finset.abs_sum_le_sum_abs _ _
      exact (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq i (Finset.mem_univ i)
    -- Therefore if D i ≠ 0, then D i x₀ ≠ 0!
    have hDix₀_ne : ∀ i : Fin p, D i ≠ 0 → D i x₀ ≠ 0 := by
      intro i hDi h0
      have hsum0 : D i (∑ x ∈ F, x) = 0 := by
        have : D i x₀ = (F.card : ℝ)⁻¹ * D i (∑ x ∈ F, x) := by
          simp [x₀, map_smul, smul_eq_mul]
        rw [h0] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (inv_ne_zero hcard_pos.ne')
      have habs0 : ∑ x ∈ F, |D i x| = 0 := by
        rw [← htri_eq i, hsum0, abs_zero]
      have hF0 : ∀ x ∈ F, D i x = 0 := fun x hx =>
        abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun y _ => abs_nonneg _)).mp habs0 x hx)
      apply hDi
      refine LinearMap.ext fun y => ?_
      have hy : y ∈ Submodule.span ℝ (F : Set (V n)) := by rw [hF_span]; trivial
      induction hy using Submodule.span_induction with
      | mem x hx => exact hF0 x hx
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
    let σ : Fin p → Bool := fun i => decide (0 ≤ D i x₀)
    have hσ_real : Realized D σ := by
      refine ⟨fun i hi => by simp [σ, hi], x₀, fun i hi => ?_⟩
      have hne := hDix₀_ne i hi
      by_cases hpos : 0 ≤ D i x₀
      · have hgt : 0 < D i x₀ := lt_of_le_of_ne hpos hne.symm
        simp [σ, hpos, signVal, hgt]
      · have hlt : D i x₀ < 0 := lt_of_not_ge hpos
        simp [σ, hpos, signVal]
        linarith
    -- Show u = facetForm D σ by checking on F (which spans V n)
    have hu_eq : u = facetForm D σ := by
      have hF_eq : ∀ x ∈ F, u x = facetForm D σ x := by
        intro x hx
        have hx_gx : gauge D x = 1 := by
          have h1 := (hF_sub hx).1
          have h2 := (hF_sub hx).2
          by_contra hne
          have hlt : gauge D x < 1 := lt_of_le_of_ne h1 hne
          have hx_ne : x ≠ 0 := by intro h0; rw [h0, map_zero] at h2; norm_num at h2
          have hpos : 0 < gauge D x := gauge_pos_of_ne_zero hinj hx_ne
          have huz : u ((gauge D x)⁻¹ • x) ≤ 1 := hle _ (by
            rw [gauge_smul D (inv_nonneg.mpr (le_of_lt hpos)), inv_mul_cancel₀ hpos.ne'])
          rw [map_smul, smul_eq_mul, h2, mul_one] at huz
          have := (one_lt_inv₀ hpos).mpr hlt
          linarith
        rw [(hF_sub hx).2, ← hx_gx, facetForm_eq_gauge_of_pos]
        intro i
        have htri := htri_eq i
        have hsame : 0 ≤ D i x₀ * D i x := by
          have h0 : D i x₀ = (F.card : ℝ)⁻¹ * D i (∑ y ∈ F, y) := by
            simp [x₀, map_smul, smul_eq_mul]
          rw [h0, mul_assoc]
          refine mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos)) ?_
          -- If D i (∑ y ∈ F, y) and D i x had opposite signs, |∑ D i y| < ∑ |D i y|
          by_contra hneg
          push Not at hneg
          have hsplit : ∑ y ∈ F, D i y = D i x + ∑ y ∈ F.erase x, D i y :=
            (Finset.add_sum_erase F (fun y => D i y) hx).symm
          have habs_split : ∑ y ∈ F, |D i y| = |D i x| + ∑ y ∈ F.erase x, |D i y| :=
            (Finset.add_sum_erase F (fun y => |D i y|) hx).symm
          rw [map_sum] at htri hneg
          set A := ∑ y ∈ F, D i y
          set B := ∑ y ∈ F.erase x, D i y
          have hAB : B = A - D i x := by linarith
          have hB_le : |B| ≤ ∑ y ∈ F.erase x, |D i y| := Finset.abs_sum_le_sum_abs _ _
          have hstrict : |A| + |D i x| = |B| := by
            rw [hAB]
            rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hA | hA
            · have hDx : 0 < D i x := by nlinarith
              rw [abs_of_neg hA, abs_of_pos hDx, abs_of_neg (by linarith)]
              ring
            · have hDx : D i x < 0 := by nlinarith
              rw [abs_of_pos hA, abs_of_neg hDx, abs_of_pos (by linarith)]
              ring
          have hDx_pos : 0 < |D i x| := abs_pos.mpr (right_ne_zero_of_mul hneg.ne)
          linarith
        by_cases hpos : 0 ≤ D i x₀
        · by_cases h0 : D i x₀ = 0
          · have hDi : D i = 0 := by
              by_contra hne; exact hDix₀_ne i hne h0
            simp [hDi]
          · have hgt : 0 < D i x₀ := lt_of_le_of_ne hpos (Ne.symm h0)
            have hx_nn : 0 ≤ D i x := nonneg_of_mul_nonneg_right hsame hgt
            simp [σ, hpos, signVal, hx_nn]
        · have hlt : D i x₀ < 0 := lt_of_not_ge hpos
          have hx_np : D i x ≤ 0 := nonpos_of_mul_nonneg_right hsame hlt
          simp only [σ, decide_eq_false hpos, signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
          linarith
      refine LinearMap.ext fun y => ?_
      have hy : y ∈ Submodule.span ℝ (F : Set (V n)) := by rw [hF_span]; trivial
      induction hy using Submodule.span_induction with
      | mem x hx => exact hF_eq x hx
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
    exact ⟨σ, hσ_real, hu_eq⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact facet_of_realized hinj hσ

private lemma facetForm_injOn_realized {n p : ℕ} {D : Fin p → Form n} :
    Set.InjOn (facetForm D) {σ : Fin p → Bool | Realized D σ} := by
  intro σ₁ h₁ σ₂ h₂ heq
  obtain ⟨h1z, x₁, hx₁⟩ := h₁
  obtain ⟨h2z, _, _⟩ := h₂
  have hgx1 : facetForm D σ₁ x₁ = S_mo_164337.gauge D x₁ := facetForm_eq_gauge_of_pos fun i => by
    by_cases hDi : D i = 0
    · simp [hDi]
    · exact le_of_lt (hx₁ i hDi)
  have h2eq : facetForm D σ₂ x₁ = S_mo_164337.gauge D x₁ := by rw [← heq, hgx1]
  unfold S_mo_164337.gauge at h2eq
  simp only [facetForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h2eq
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin p)), signVal (σ₂ i) * D i x₁ ≤ |D i x₁| := fun i _ => by
    cases σ₂ i <;> simp [signVal, le_abs_self, neg_le_abs]
  have heq_all := (Finset.sum_eq_sum_iff_of_le hle).mp h2eq
  funext i
  by_cases hDi : D i = 0
  · rw [h1z i hDi, h2z i hDi]
  · have hpos1 : 0 < signVal (σ₁ i) * D i x₁ := hx₁ i hDi
    have heqi := heq_all i (Finset.mem_univ i)
    have hDne : D i x₁ ≠ 0 := right_ne_zero_of_mul hpos1.ne'
    have hpos2 : 0 < signVal (σ₂ i) * D i x₁ := by rw [heqi]; exact abs_pos.mpr hDne
    have hprod := mul_pos hpos1 hpos2
    have hrew : (signVal (σ₁ i) * D i x₁) * (signVal (σ₂ i) * D i x₁) =
        (signVal (σ₁ i) * signVal (σ₂ i)) * (D i x₁) ^ 2 := by ring
    rw [hrew] at hprod
    have hs : 0 < signVal (σ₁ i) * signVal (σ₂ i) :=
      pos_of_mul_pos_left hprod (le_of_lt (sq_pos_of_ne_zero hDne))
    cases hσ1 : σ₁ i <;> cases hσ2 : σ₂ i <;> simp [hσ1, hσ2, signVal] at hs ⊢ <;> linarith

private lemma facetCount_eq_card_realized {n p : ℕ} (hn : 0 < n) {D : Fin p → Form n}
    (hinj : Function.Injective (fun (x : V n) i => D i x)) :
    facetCount D = (realizedSet D).card := by
  unfold facetCount
  have hbij : ∃ e : {u // Facet D u} ≃ {σ // σ ∈ realizedSet D}, True := by
    refine ⟨(Equiv.ofBijective
      (fun s : {σ // σ ∈ realizedSet D} =>
        (⟨facetForm D s.1, facet_of_realized hinj (Finset.mem_filter.mp s.2).2⟩ : {u // Facet D u}))
      ⟨?_, ?_⟩).symm, trivial⟩
    · intro s₁ s₂ h
      apply Subtype.ext
      exact facetForm_injOn_realized (Finset.mem_filter.mp s₁.2).2 (Finset.mem_filter.mp s₂.2).2
        (congr_arg Subtype.val h)
    · rintro ⟨u, hu⟩
      obtain ⟨σ, hσ, rfl⟩ := (facet_iff_exists_realized hn hinj u).mp hu
      exact ⟨⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩, rfl⟩
  obtain ⟨e, _⟩ := hbij
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Vandermonde / moment-curve linear forms: `D_i(x) = ∑_{k < n} (i : ℝ)^k * x k`. -/
private def vandermondeForm (n p : ℕ) (i : Fin p) : Form n where
  toFun x := ∑ k : Fin n, (i : ℝ) ^ (k : ℕ) * x k
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]; congr 1; ext k; ring

private lemma vandermonde_eval_poly (n p : ℕ) (x : V n) (i : Fin p) :
    vandermondeForm n p i x = (∑ k : Fin n, Polynomial.C (x k) * Polynomial.X ^ (k : ℕ)).eval (i : ℝ) := by
  simp only [vandermondeForm, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma vandermonde_injective {n p : ℕ} (hnp : n ≤ p) :
    Function.Injective (fun (x : V n) (i : Fin p) => vandermondeForm n p i x) := by
  intro x y hxy
  by_cases hn0 : n = 0
  · subst hn0; ext k; exact Fin.elim0 k
  let P : Polynomial ℝ := ∑ k : Fin n, Polynomial.C (x k - y k) * Polynomial.X ^ (k : ℕ)
  have hP_eval : ∀ i : Fin p, P.eval (i : ℝ) = 0 := by
    intro i
    have hi : vandermondeForm n p i x = vandermondeForm n p i y := congr_fun hxy i
    have hsub : vandermondeForm n p i (x - y) = 0 := by
      rw [map_sub, hi, sub_self]
    have hev := vandermonde_eval_poly n p (x - y) i
    simpa [P] using hev.symm.trans hsub
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree < n := by
      have h1 : P.natDegree ≤ Finset.univ.sup (fun k : Fin n =>
          (Polynomial.C (x k - y k) * Polynomial.X ^ (k : ℕ)).natDegree) :=
        Polynomial.natDegree_sum_le _ _
      have h2 : Finset.univ.sup (fun k : Fin n =>
          (Polynomial.C (x k - y k) * Polynomial.X ^ (k : ℕ)).natDegree) ≤ n - 1 := by
        refine Finset.sup_le fun k _ => ?_
        calc (Polynomial.C (x k - y k) * Polynomial.X ^ (k : ℕ)).natDegree
            ≤ (Polynomial.C (x k - y k)).natDegree + (Polynomial.X ^ (k : ℕ)).natDegree :=
              Polynomial.natDegree_mul_le
          _ = (k : ℕ) := by simp
          _ ≤ n - 1 := by omega
      omega
    have hroots_card : p ≤ P.roots.card := by
      let S : Finset ℝ := Finset.univ.image (fun i : Fin p => (i : ℝ))
      have hScard : S.card = p := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h))]
        simp
      have hsub : S.val ⊆ P.roots := by
        intro r hr
        have hr' : r ∈ S := hr
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr'
        exact (Polynomial.mem_roots hne).mpr (hP_eval i)
      have hle := Multiset.le_iff_subset (Finset.nodup S) |>.mpr hsub
      have hcl := Multiset.card_le_card hle
      simpa [hScard] using hcl
    have hbound := Polynomial.card_roots' P
    omega
  ext k
  have hcoeff : P.coeff (k : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    linarith
  · intro j _ hjk
    have hne : (k : ℕ) ≠ (j : ℕ) := fun h => hjk (Fin.ext h.symm)
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private lemma vandermonde_ne_zero {n p : ℕ} (hn : 0 < n) (i : Fin p) :
    vandermondeForm n p i ≠ 0 := by
  intro h0
  have := LinearMap.congr_fun h0 (Pi.single ⟨0, hn⟩ (1 : ℝ))
  simp [vandermondeForm, Pi.single_apply] at this

private lemma vandermonde_realizes_few_changes {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (σ : Fin p → Bool)
    (hchg : (Finset.univ.filter fun j : Fin (p - 1) =>
      σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩).card < n) :
    Realized (vandermondeForm n p) σ := by
  refine ⟨fun i hi => absurd hi (vandermonde_ne_zero hn i), ?_⟩
  let S := Finset.univ.filter fun j : Fin (p - 1) =>
    σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩
  let Q : Polynomial ℝ := ∏ j ∈ S, (Polynomial.X - Polynomial.C ((j.val : ℝ) + 1 / 2))
  let s0 : ℝ := signVal (σ ⟨0, by omega⟩) * (if Even S.card then 1 else -1)
  let P : Polynomial ℝ := Polynomial.C s0 * Q
  have hQ_deg : Q.natDegree ≤ S.card := by
    calc Q.natDegree ≤ ∑ j ∈ S, (Polynomial.X - Polynomial.C ((j.val : ℝ) + 1 / 2)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = ∑ _j ∈ S, 1 := Finset.sum_congr rfl fun j _ => Polynomial.natDegree_X_sub_C _
      _ = S.card := by simp
  have hP_deg : P.natDegree < n := by
    calc P.natDegree ≤ (Polynomial.C s0).natDegree + Q.natDegree := Polynomial.natDegree_mul_le
      _ = Q.natDegree := by simp
      _ ≤ S.card := hQ_deg
      _ < n := hchg
  let x : V n := fun k => P.coeff (k : ℕ)
  have hP_eq : P = ∑ k : Fin n, Polynomial.C (x k) * Polynomial.X ^ (k : ℕ) := by
    ext m
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hm : m < n
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [x]
      · intro k _ hkm
        have hne : m ≠ (k : ℕ) := fun h => hkm (Fin.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro k _
        have hne : m ≠ (k : ℕ) := by omega
        simp [hne]
  refine ⟨x, fun i _ => ?_⟩
  rw [vandermonde_eval_poly, ← hP_eq]
  -- Evaluate sign of P at i : Fin p by induction on i.val!
  have hsign_i : ∀ (m : ℕ) (hm : m < p),
      0 < signVal (σ ⟨m, hm⟩) * P.eval (m : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hQ0 : Q.eval (0 : ℝ) = ∏ j ∈ S, -((j.val : ℝ) + 1 / 2) := by
        simp [Q, Polynomial.eval_prod]
      have hQ0_sgn : 0 < (if Even S.card then (1 : ℝ) else -1) * Q.eval 0 := by
        rw [hQ0, Finset.prod_neg]
        have hpos : 0 < ∏ j ∈ S, ((j.val : ℝ) + 1 / 2) :=
          Finset.prod_pos fun j _ => by positivity
        have hpow : (if Even S.card then (1 : ℝ) else -1) * (-1 : ℝ) ^ S.card = 1 := by
          split_ifs with he
          · rw [he.neg_one_pow]; norm_num
          · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num
        rw [← mul_assoc, hpow, one_mul]
        exact hpos
      simp only [Nat.cast_zero, P, Polynomial.eval_mul, Polynomial.eval_C, s0]
      have hrew : signVal (σ ⟨0, hm⟩) *
          (signVal (σ ⟨0, by omega⟩) * (if Even S.card then (1 : ℝ) else -1) * Q.eval 0) =
          (signVal (σ ⟨0, hm⟩) * signVal (σ ⟨0, hm⟩)) *
          ((if Even S.card then (1 : ℝ) else -1) * Q.eval 0) := by ring
      rw [hrew, signVal_mul_self, one_mul]
      exact hQ0_sgn
    | succ m ih =>
      intro hm
      have hm' : m < p := by omega
      have hprev := ih hm'
      -- Compare P.eval (m + 1) and P.eval m factor-by-factor in Q
      have hratio : ∀ j ∈ S,
          (((m + 1 : ℕ) : ℝ) - ((j.val : ℝ) + 1 / 2)) *
          ((m : ℝ) - ((j.val : ℝ) + 1 / 2)) ≠ 0 ∧
          (if j.val = m then
            (((m + 1 : ℕ) : ℝ) - ((j.val : ℝ) + 1 / 2)) * ((m : ℝ) - ((j.val : ℝ) + 1 / 2)) < 0
           else
            0 < (((m + 1 : ℕ) : ℝ) - ((j.val : ℝ) + 1 / 2)) * ((m : ℝ) - ((j.val : ℝ) + 1 / 2))) := by
        intro j _
        push_cast
        split_ifs with hjm
        · rw [hjm]; constructor <;> norm_num
        · rcases lt_or_gt_of_ne hjm with hlt | hgt
          · have hle : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
            have h1 : 0 < (m : ℝ) + 1 - ((j.val : ℝ) + 1 / 2) := by linarith
            have h2 : 0 < (m : ℝ) - ((j.val : ℝ) + 1 / 2) := by linarith
            exact ⟨(mul_pos h1 h2).ne', mul_pos h1 h2⟩
          · have hge : (m : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
            have h1 : (m : ℝ) + 1 - ((j.val : ℝ) + 1 / 2) < 0 := by linarith
            have h2 : (m : ℝ) - ((j.val : ℝ) + 1 / 2) < 0 := by linarith
            exact ⟨(mul_pos_of_neg_of_neg h1 h2).ne', mul_pos_of_neg_of_neg h1 h2⟩
      let jm : Fin (p - 1) := ⟨m, by omega⟩
      have hprod_sgn :
          if jm ∈ S then Q.eval ((m + 1 : ℕ) : ℝ) * Q.eval (m : ℝ) < 0
          else 0 < Q.eval ((m + 1 : ℕ) : ℝ) * Q.eval (m : ℝ) := by
        simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, ← Finset.prod_mul_distrib]
        split_ifs with hmem
        · rw [← Finset.mul_prod_erase S _ hmem]
          have hneg : (((m + 1 : ℕ) : ℝ) - ((jm.val : ℝ) + 1 / 2)) *
              ((m : ℝ) - ((jm.val : ℝ) + 1 / 2)) < 0 := by
            have := (hratio jm hmem).2
            simpa [jm] using this
          have hpos : 0 < ∏ j ∈ S.erase jm,
              (((m + 1 : ℕ) : ℝ) - ((j.val : ℝ) + 1 / 2)) *
              ((m : ℝ) - ((j.val : ℝ) + 1 / 2)) := by
            refine Finset.prod_pos fun j hj => ?_
            have hne : j.val ≠ m := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have := (hratio j (Finset.mem_erase.mp hj).2).2
            simpa [hne] using this
          exact mul_neg_of_neg_of_pos hneg hpos
        · refine Finset.prod_pos fun j hj => ?_
          have hne : j.val ≠ m := fun h => hmem (by convert hj; exact Fin.ext h.symm)
          have := (hratio j hj).2
          simpa [hne] using this
      have hs0_sq : 0 < s0 ^ 2 := by
        have hs0_ne : s0 ≠ 0 := by
          dsimp [s0]
          apply mul_ne_zero
          · cases σ ⟨0, by omega⟩ <;> norm_num [signVal]
          · split_ifs <;> norm_num
        exact sq_pos_of_ne_zero hs0_ne
      have hP_prod : P.eval ((m + 1 : ℕ) : ℝ) * P.eval (m : ℝ) =
          s0 ^ 2 * (Q.eval ((m + 1 : ℕ) : ℝ) * Q.eval (m : ℝ)) := by
        simp [P]; ring
      by_cases hchg_m : σ ⟨m, hm'⟩ ≠ σ ⟨m + 1, hm⟩
      · have hmem : jm ∈ S := by
          simp [S, jm, hchg_m]
        rw [if_pos hmem] at hprod_sgn
        have hPP_neg : P.eval ((m + 1 : ℕ) : ℝ) * P.eval (m : ℝ) < 0 := by
          rw [hP_prod]; exact mul_neg_of_pos_of_neg hs0_sq hprod_sgn
        have hsgn_neg : signVal (σ ⟨m + 1, hm⟩) * signVal (σ ⟨m, hm'⟩) = -1 := by
          cases h1 : σ ⟨m, hm'⟩ <;> cases h2 : σ ⟨m + 1, hm⟩ <;>
            simp [h1, h2, signVal] at hchg_m ⊢
        have htot : 0 < (signVal (σ ⟨m + 1, hm⟩) * P.eval ((m + 1 : ℕ) : ℝ)) *
            (signVal (σ ⟨m, hm'⟩) * P.eval (m : ℝ)) := by
          have hrew : (signVal (σ ⟨m + 1, hm⟩) * P.eval ((m + 1 : ℕ) : ℝ)) *
              (signVal (σ ⟨m, hm'⟩) * P.eval (m : ℝ)) =
              (signVal (σ ⟨m + 1, hm⟩) * signVal (σ ⟨m, hm'⟩)) *
              (P.eval ((m + 1 : ℕ) : ℝ) * P.eval (m : ℝ)) := by ring
          rw [hrew, hsgn_neg]
          linarith
        exact pos_of_mul_pos_left htot (le_of_lt hprev)
      · push Not at hchg_m
        have hnotmem : jm ∉ S := by
          simp [S, jm, hchg_m]
        rw [if_neg hnotmem] at hprod_sgn
        have hPP_pos : 0 < P.eval ((m + 1 : ℕ) : ℝ) * P.eval (m : ℝ) := by
          rw [hP_prod]; exact mul_pos hs0_sq hprod_sgn
        have htot : 0 < (signVal (σ ⟨m + 1, hm⟩) * P.eval ((m + 1 : ℕ) : ℝ)) *
            (signVal (σ ⟨m, hm'⟩) * P.eval (m : ℝ)) := by
          have hrew : (signVal (σ ⟨m + 1, hm⟩) * P.eval ((m + 1 : ℕ) : ℝ)) *
              (signVal (σ ⟨m, hm'⟩) * P.eval (m : ℝ)) =
              (signVal (σ ⟨m + 1, hm⟩) * signVal (σ ⟨m, hm'⟩)) *
              (P.eval ((m + 1 : ℕ) : ℝ) * P.eval (m : ℝ)) := by ring
          rw [hrew, hchg_m, signVal_mul_self, one_mul]
          exact hPP_pos
        exact pos_of_mul_pos_left htot (le_of_lt hprev)
  exact hsign_i i.val i.isLt

private lemma card_few_changes {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p) :
    (Finset.univ.filter fun σ : Fin p → Bool =>
      (Finset.univ.filter fun j : Fin (p - 1) =>
        σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩).card < n).card =
      schlafli n p := by
  -- Bijection between σ : Fin p → Bool and (σ 0, {j : Fin (p-1) | σ j ≠ σ (j+1)})
  let toPair : (Fin p → Bool) → Bool × Finset (Fin (p - 1)) := fun σ =>
    (σ ⟨0, by omega⟩, Finset.univ.filter fun j : Fin (p - 1) =>
      σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩)
  let fromPair : Bool × Finset (Fin (p - 1)) → (Fin p → Bool) := fun q i =>
    xor q.1 (decide (Odd (q.2.filter fun j : Fin (p - 1) => j.val < i.val).card))
  have hleft : Function.LeftInverse fromPair toPair := by
    intro σ
    funext i
    have hind : ∀ (m : ℕ) (hm : m < p),
        fromPair (toPair σ) ⟨m, hm⟩ = σ ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        simp [fromPair, toPair]
      | succ m ih =>
        intro hm
        have hm' : m < p := by omega
        have hprev := ih hm'
        let jm : Fin (p - 1) := ⟨m, by omega⟩
        have hfilt : ((toPair σ).2.filter fun j : Fin (p - 1) => j.val < m + 1) =
            if jm ∈ (toPair σ).2 then
              insert jm ((toPair σ).2.filter fun j : Fin (p - 1) => j.val < m)
            else
              ((toPair σ).2.filter fun j : Fin (p - 1) => j.val < m) := by
          split_ifs with hmem
          · ext j
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · intro ⟨hj, hlt⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
              · right; exact ⟨hj, hlt'⟩
              · left; exact Fin.ext heq
            · rintro (rfl | ⟨hj, hlt⟩)
              · exact ⟨hmem, by simp [jm]⟩
              · exact ⟨hj, by omega⟩
          · ext j
            simp only [Finset.mem_filter]
            constructor
            · intro ⟨hj, hlt⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
              · exact ⟨hj, hlt'⟩
              · exfalso; exact hmem (by convert hj; exact Fin.ext heq.symm)
            · intro ⟨hj, hlt⟩
              exact ⟨hj, by omega⟩
        have hnot_in : jm ∉ (toPair σ).2.filter (fun j : Fin (p - 1) => j.val < m) := by
          simp [jm]
        simp only [fromPair] at hprev ⊢
        rw [hfilt]
        by_cases hmem : jm ∈ (toPair σ).2
        · rw [if_pos hmem, Finset.card_insert_of_notMem hnot_in]
          have hne : σ ⟨m, hm'⟩ ≠ σ ⟨m + 1, hm⟩ := by
            simpa [toPair, jm] using hmem
          have hodd : decide (Odd (((toPair σ).2.filter fun j : Fin (p - 1) => j.val < m).card + 1)) =
              !(decide (Odd ((toPair σ).2.filter fun j : Fin (p - 1) => j.val < m).card)) := by
            simp [Nat.odd_add_one, ← Nat.not_odd_iff_even]
          rw [hodd]
          cases h1 : σ ⟨0, by omega⟩ <;> cases h2 : decide (Odd ((toPair σ).2.filter fun j : Fin (p - 1) => j.val < m).card) <;>
            cases h3 : σ ⟨m, hm'⟩ <;> cases h4 : σ ⟨m + 1, hm⟩ <;>
            simp_all [toPair]
        · rw [if_neg hmem]
          have heq : σ ⟨m, hm'⟩ = σ ⟨m + 1, hm⟩ := by
            simpa [toPair, jm] using hmem
          rw [← heq]
          exact hprev
    exact hind i.val i.isLt
  have hright : Function.RightInverse fromPair toPair := by
    rintro ⟨b0, S⟩
    ext
    · simp [toPair, fromPair]
    · simp only [toPair, Finset.mem_filter, Finset.mem_univ, true_and]
      rename_i j
      have hfilt : (S.filter fun k : Fin (p - 1) => k.val < j.val + 1) =
          if j ∈ S then insert j (S.filter fun k : Fin (p - 1) => k.val < j.val)
          else S.filter fun k : Fin (p - 1) => k.val < j.val := by
        split_ifs with hmem
        · ext k; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · intro ⟨hk, hlt⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
            · right; exact ⟨hk, hlt'⟩
            · left; exact Fin.ext heq
          · rintro (rfl | ⟨hk, hlt⟩)
            · exact ⟨hmem, by omega⟩
            · exact ⟨hk, by omega⟩
        · ext k; simp only [Finset.mem_filter]
          constructor
          · intro ⟨hk, hlt⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
            · exact ⟨hk, hlt'⟩
            · exfalso; exact hmem (by convert hk; exact Fin.ext heq.symm)
          · intro ⟨hk, hlt⟩; exact ⟨hk, by omega⟩
      have hnot : j ∉ S.filter (fun k : Fin (p - 1) => k.val < j.val) := by simp
      simp only [fromPair, hfilt]
      by_cases hj : j ∈ S
      · rw [if_pos hj, Finset.card_insert_of_notMem hnot]
        have hodd : decide (Odd ((S.filter fun k : Fin (p - 1) => k.val < j.val).card + 1)) =
            !(decide (Odd (S.filter fun k : Fin (p - 1) => k.val < j.val).card)) := by
          simp [Nat.odd_add_one, ← Nat.not_odd_iff_even]
        rw [hodd]
        simp only [hj, iff_true]
        cases b0 <;> cases decide (Odd (S.filter fun k : Fin (p - 1) => k.val < j.val).card) <;> decide
      · rw [if_neg hj]
        simp [hj]
  let target : Finset (Bool × Finset (Fin (p - 1))) :=
    Finset.univ ×ˢ ((Finset.univ : Finset (Finset (Fin (p - 1)))).filter fun S => S.card < n)
  have hcard_eq : (Finset.univ.filter fun σ : Fin p → Bool =>
      (Finset.univ.filter fun j : Fin (p - 1) =>
        σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩).card < n).card = target.card := by
    refine Finset.card_bij (fun σ _ => toPair σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [target, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      exact (Finset.mem_filter.mp hσ).2
    · intro σ₁ _ σ₂ _ h
      exact hleft.injective h
    · intro q hq
      refine ⟨fromPair q, ?_, hright q⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hq' := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
      have h2 := congr_arg Prod.snd (hright q)
      simpa [toPair] using (by rw [h2]; exact hq' : (toPair (fromPair q)).2.card < n)
  rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  unfold schlafli
  congr 1
  have hdisj : (Finset.univ.filter fun S : Finset (Fin (p - 1)) => S.card < n) =
      (Finset.range n).biUnion fun j =>
        (Finset.univ : Finset (Fin (p - 1))).powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨j, hj, hEq⟩ => hEq ▸ hj⟩
  rw [hdisj, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

end OMA.Mo164337Proof

theorem OMA.solution : type_of% @OMA.S_mo_164337.main := by
  open OMA.S_mo_164337 OMA.Mo164337Proof in
  intro n p hn hnp
  have hp : 0 < p := lt_of_lt_of_le hn hnp
  constructor
  · refine ⟨vandermondeForm n p, vandermonde_injective hnp, ?_⟩
    rw [facetCount_eq_card_realized hn (vandermonde_injective hnp)]
    have hupper : (realizedSet (vandermondeForm n p)).card ≤ schlafli n p :=
      card_realized_le p hp n hn (by simp [V]) (vandermondeForm n p)
    have hlower : schlafli n p ≤ (realizedSet (vandermondeForm n p)).card := by
      rw [← card_few_changes hn hnp]
      refine Finset.card_le_card fun σ hσ => ?_
      rw [realizedSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, vandermonde_realizes_few_changes hn hnp σ (Finset.mem_filter.mp hσ).2⟩
    exact le_antisymm hupper hlower
  · rintro c ⟨D, hinj, rfl⟩
    rw [facetCount_eq_card_realized hn hinj]
    exact card_realized_le p hp n hn (by simp [V]) D
