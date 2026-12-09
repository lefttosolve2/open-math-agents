import OMAStatements.S_mo_127151

open OMA.S_mo_127151 Finsupp

namespace MO127151

/-! ## Generalities -/

lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else i + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

lemma comp_comm (k : ℕ) (a : Fin (k + 3)) (b : Fin (k + 2)) (hb : (b : ℕ) < a) :
    a.succAbove ∘ b.succAbove =
      (⟨b, by have := b.isLt; omega⟩ : Fin (k + 3)).succAbove ∘
        (⟨a - 1, by have := a.isLt; omega⟩ : Fin (k + 2)).succAbove := by
  funext x
  apply Fin.ext
  simp only [Function.comp, val_succAbove]
  split_ifs <;> omega

/-- A linear map sends a `supported` submodule into `P` if it does so on basis vectors. -/
lemma map_supported {α M : Type*} [AddCommGroup M] (f : (α →₀ ℤ) →ₗ[ℤ] M) (s : Set α)
    (P : Submodule ℤ M) (h : ∀ a ∈ s, f (single a 1) ∈ P) :
    ∀ x ∈ supported ℤ ℤ s, f x ∈ P := by
  have hle : supported ℤ ℤ s ≤ P.comap f := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  exact fun x hx => hle hx

lemma eqOn_supported {α M : Type*} [AddCommGroup M] (f g : (α →₀ ℤ) →ₗ[ℤ] M) (s : Set α)
    (h : ∀ a ∈ s, f (single a 1) = g (single a 1)) :
    ∀ x ∈ supported ℤ ℤ s, f x = g x := by
  intro x hx
  have := map_supported (f - g) s ⊥ (fun a ha => by
    rw [Submodule.mem_bot, LinearMap.sub_apply, h a ha, sub_self]) x hx
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at this
  exact this

lemma ext_single {α M : Type*} [AddCommGroup M] (f g : (α →₀ ℤ) →ₗ[ℤ] M)
    (h : ∀ a, f (single a 1) = g (single a 1)) : f = g := by
  apply lhom_ext
  intro a b
  rw [← smul_single_one, map_zsmul, map_zsmul, h a]

lemma sign_cancel (x y : ℕ) (hx : 0 < x) :
    (-1 : ℤ) ^ x * (-1) ^ y + (-1) ^ y * (-1) ^ (x - 1) = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, x = c + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

lemma sign_cancel' (x y : ℕ) : (-1 : ℤ) ^ x * (-1) ^ y + (-1) ^ (y + 1) * (-1) ^ x = 0 := by
  rw [pow_succ]
  ring

variable {V : Type}

lemma bd_single (k : ℕ) (σ : Fin (k + 2) → V) :
    bd V k (single σ 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • single (σ ∘ i.succAbove) (1 : ℤ) := by
  rw [bd, linearCombination_single, one_smul]

lemma bd_bd (k : ℕ) (z : Chains V (k + 2)) : bd V k (bd V (k + 1) z) = 0 := by
  suffices h : (bd V k).comp (bd V (k + 1)) = 0 by
    have := congrArg (fun f => f z) h
    simpa using this
  apply ext_single
  intro σ
  rw [LinearMap.comp_apply, bd_single, map_sum, LinearMap.zero_apply]
  simp_rw [map_zsmul, bd_single, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (f := fun (a : Fin (k + 3)) (b : Fin (k + 2)) =>
    ((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ)) • single ((σ ∘ a.succAbove) ∘ b.succAbove) (1 : ℤ))]
  refine Finset.sum_involution
    (fun p _ => if h : (p.2 : ℕ) < p.1 then
        ((⟨p.2, by have := p.2.isLt; omega⟩ : Fin (k + 3)),
          (⟨p.1 - 1, by have := p.1.isLt; omega⟩ : Fin (k + 2)))
      else ((⟨p.2 + 1, by have := p.2.isLt; omega⟩ : Fin (k + 3)),
          (⟨p.1, by have := p.2.isLt; omega⟩ : Fin (k + 2)))) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ -
    dsimp only
    split_ifs with h
    · rw [Function.comp_assoc, Function.comp_assoc, comp_comm k a b h, ← add_smul]
      exact smul_eq_zero_of_left (sign_cancel _ _ (by omega)) _
    · have h' : (a : ℕ) < b + 1 := by omega
      have hc := comp_comm k ⟨b + 1, by have := b.isLt; omega⟩ ⟨a, by have := b.isLt; omega⟩ h'
      simp only [Nat.add_sub_cancel, Fin.eta] at hc
      rw [Function.comp_assoc, Function.comp_assoc, hc, ← add_smul]
      exact smul_eq_zero_of_left (sign_cancel' _ _) _
  · rintro ⟨a, b⟩ - -
    dsimp only
    split_ifs with h
    · intro heq
      have := congrArg (fun p : Fin (k + 3) × Fin (k + 2) => (p.1 : ℕ)) heq
      simp at this
      omega
    · intro heq
      have := congrArg (fun p : Fin (k + 3) × Fin (k + 2) => (p.1 : ℕ)) heq
      simp at this
      omega
  · intro p _
    exact Finset.mem_univ _
  · rintro ⟨a, b⟩ -
    dsimp only
    split_ifs with h h2 h2
    · exfalso
      simp only at h2
      omega
    · simp only at h2 ⊢
      ext <;> simp
      omega
    · simp only at h2 ⊢
      ext <;> simp
    · exfalso
      simp only at h2
      omega

/-! ## Cones -/

/-- The cone `[τ] ↦ [m, τ]` on ordered chains. -/
noncomputable def coneD (m : V) (k : ℕ) : Chains V k →ₗ[ℤ] Chains V (k + 1) :=
  lmapDomain ℤ ℤ (fun τ : Fin (k + 1) → V => (Fin.cons m τ : Fin (k + 2) → V))

lemma coneD_single (m : V) (k : ℕ) (τ : Fin (k + 1) → V) :
    coneD m k (single τ 1) = single (Fin.cons m τ : Fin (k + 2) → V) 1 := by
  rw [coneD, lmapDomain_apply, mapDomain_single]

lemma cons_comp_succAbove_succ (m : V) (k : ℕ) (τ : Fin (k + 1) → V) (j : Fin (k + 1)) :
    (Fin.cons m τ : Fin (k + 2) → V) ∘ j.succ.succAbove = Fin.cons m (τ ∘ j.succAbove) := by
  funext x
  refine Fin.cases ?_ (fun i => ?_) x
  · simp
  · simp [Fin.succ_succAbove_succ]

lemma cons_comp_succAbove_zero (m : V) (k : ℕ) (τ : Fin (k + 1) → V) :
    (Fin.cons m τ : Fin (k + 2) → V) ∘ (0 : Fin (k + 2)).succAbove = τ := by
  funext x
  simp

lemma bd_coneD (m : V) (k : ℕ) (z : Chains V (k + 1)) :
    bd V (k + 1) (coneD m (k + 1) z) = z - coneD m k (bd V k z) := by
  suffices h : (bd V (k + 1)).comp (coneD m (k + 1)) = LinearMap.id - (coneD m k).comp (bd V k) by
    have := congrArg (fun f => f z) h
    simpa using this
  apply ext_single
  intro τ
  rw [LinearMap.comp_apply, coneD_single, bd_single, Fin.sum_univ_succ, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, bd_single, map_sum]
  simp only [map_zsmul, coneD_single, cons_comp_succAbove_succ, cons_comp_succAbove_zero,
    Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

variable [LinearOrder V]

/-- The cone on increasing chains: `[τ] ↦ [m, τ]`, or `0` when `τ` already starts at `m`. -/
noncomputable def coneC (m : V) (k : ℕ) : Chains V k →ₗ[ℤ] Chains V (k + 1) :=
  linearCombination ℤ (fun τ : Fin (k + 1) → V =>
    if τ 0 = m then 0 else single (Fin.cons m τ : Fin (k + 2) → V) 1)

lemma coneC_single (m : V) (k : ℕ) (τ : Fin (k + 1) → V) :
    coneC m k (single τ 1) =
      if τ 0 = m then 0 else single (Fin.cons m τ : Fin (k + 2) → V) 1 := by
  rw [coneC, linearCombination_single, one_smul]

lemma bd_coneC_pos (m : V) (k : ℕ) (τ : Fin (k + 2) → V) (hτ : StrictMono τ) (hm : m ≤ τ 0) :
    bd V (k + 1) (coneC m (k + 1) (single τ 1)) = single τ 1 - coneC m k (bd V k (single τ 1)) := by
  by_cases h : τ 0 = m
  · rw [coneC_single, if_pos h, map_zero, bd_single, Fin.sum_univ_succ, map_add, map_sum]
    have h0 : coneC m k ((-1 : ℤ) ^ ((0 : Fin (k + 2)) : ℕ) •
        single (τ ∘ (0 : Fin (k + 2)).succAbove) 1) = single τ 1 := by
      rw [Fin.val_zero, pow_zero, one_smul, coneC_single, if_neg]
      · congr 1
        funext x
        refine Fin.cases ?_ (fun i => ?_) x
        · simp [h]
        · simp
      · simp only [Function.comp, Fin.succAbove_zero]
        intro h1
        have := hτ (Fin.succ_pos (0 : Fin (k + 1)))
        rw [h1, h] at this
        exact lt_irrefl _ this
    have hj : ∀ j : Fin (k + 1), coneC m k ((-1 : ℤ) ^ (j.succ : ℕ) •
        single (τ ∘ j.succ.succAbove) 1) = 0 := by
      intro j
      rw [map_zsmul, coneC_single, if_pos, smul_zero]
      simp [h]
    rw [h0, Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_const_zero, add_zero, sub_self]
  · have hlt : m < τ 0 := lt_of_le_of_ne hm (Ne.symm h)
    rw [coneC_single, if_neg h, ← coneD_single, bd_coneD]
    congr 1
    rw [bd_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, map_zsmul, coneC_single, coneD_single, if_neg]
    intro h1
    have : τ 0 ≤ τ (i.succAbove 0) := hτ.monotone (Fin.zero_le _)
    simp only [Function.comp] at h1
    rw [h1] at this
    exact absurd hlt (not_lt.mpr this)

lemma bd_coneC_zero (m : V) (τ : Fin 1 → V) :
    bd V 0 (coneC m 0 (single τ 1)) = single τ 1 - single (fun _ => m) 1 := by
  by_cases h : τ 0 = m
  · have hτ : τ = fun _ => m := by
      funext x
      rw [Subsingleton.elim x 0, h]
    rw [coneC_single, if_pos h, map_zero, hτ, sub_self]
  · rw [coneC_single, if_neg h, bd_single, Fin.sum_univ_two]
    have e0 : (Fin.cons m τ : Fin 2 → V) ∘ (0 : Fin 2).succAbove = τ := by
      funext x
      simp
    have e1 : (Fin.cons m τ : Fin 2 → V) ∘ (1 : Fin 2).succAbove = fun _ => m := by
      funext x
      fin_cases x
      rfl
    rw [e0, e1]
    simp [sub_eq_add_neg]

/-! ## Supports -/

/-- Chains supported on tuples with vertices in `S`. -/
def SD (S : Finset V) (k : ℕ) : Submodule ℤ (Chains V k) :=
  supported ℤ ℤ {τ : Fin (k + 1) → V | Finset.univ.image τ ⊆ S}

/-- Chains supported on increasing tuples with vertices in `S`. -/
def SC (S : Finset V) (k : ℕ) : Submodule ℤ (Chains V k) :=
  supported ℤ ℤ {τ : Fin (k + 1) → V | Finset.univ.image τ ⊆ S ∧ StrictMono τ}

lemma SC_le_SD (S : Finset V) (k : ℕ) : SC S k ≤ SD S k :=
  supported_mono (fun _ h => h.1)

lemma SD_mono {S T : Finset V} (h : S ⊆ T) (k : ℕ) : SD S k ≤ SD T k :=
  supported_mono (fun τ (hτ : Finset.univ.image τ ⊆ S) => hτ.trans h)

lemma SC_mono {S T : Finset V} (h : S ⊆ T) (k : ℕ) : SC S k ≤ SC T k :=
  supported_mono (fun _ hτ => ⟨hτ.1.trans h, hτ.2⟩)

lemma image_comp_subset {k : ℕ} (τ : Fin (k + 2) → V) (i : Fin (k + 2)) :
    Finset.univ.image (τ ∘ i.succAbove) ⊆ Finset.univ.image τ := by
  intro x hx
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp] at hx ⊢
  obtain ⟨j, rfl⟩ := hx
  exact ⟨_, rfl⟩

lemma image_cons_subset {k : ℕ} {S : Finset V} {m : V} (hm : m ∈ S) (τ : Fin (k + 1) → V)
    (hτ : Finset.univ.image τ ⊆ S) : Finset.univ.image (Fin.cons m τ : Fin (k + 2) → V) ⊆ S := by
  intro x hx
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨j, rfl⟩ := hx
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using hm
  · simp only [Fin.cons_succ]
    exact hτ (Finset.mem_image_of_mem τ (Finset.mem_univ i))

lemma bd_SD {S : Finset V} {k : ℕ} : ∀ x ∈ SD S (k + 1), bd V k x ∈ SD S k := by
  apply map_supported
  intro τ hτ
  rw [bd_single]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (single_mem_supported ℤ 1 ((image_comp_subset τ i).trans hτ)))

lemma bd_SC {S : Finset V} {k : ℕ} : ∀ x ∈ SC S (k + 1), bd V k x ∈ SC S k := by
  apply map_supported
  intro τ hτ
  rw [bd_single]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (single_mem_supported ℤ 1 ⟨(image_comp_subset τ i).trans hτ.1,
      hτ.2.comp (Fin.strictMono_succAbove i)⟩))

lemma coneD_SD {S : Finset V} {m : V} (hm : m ∈ S) {k : ℕ} :
    ∀ x ∈ SD S k, coneD m k x ∈ SD S (k + 1) := by
  apply map_supported
  intro τ hτ
  rw [coneD_single]
  exact single_mem_supported ℤ 1 (image_cons_subset hm τ hτ)

lemma coneC_SC {S : Finset V} {m : V} (hm : m ∈ S) (hmin : ∀ v ∈ S, m ≤ v) {k : ℕ} :
    ∀ x ∈ SC S k, coneC m k x ∈ SC S (k + 1) := by
  apply map_supported
  intro τ hτ
  rw [coneC_single]
  split_ifs with h
  · exact Submodule.zero_mem _
  · refine single_mem_supported ℤ 1 ⟨image_cons_subset hm τ hτ.1, ?_⟩
    rw [Fin.strictMono_cons]
    refine ⟨fun j => ?_, hτ.2⟩
    have h0 : m ≤ τ 0 := hmin _ (hτ.1 (Finset.mem_image_of_mem τ (Finset.mem_univ 0)))
    have h1 : m < τ 0 := lt_of_le_of_ne h0 (Ne.symm h)
    exact lt_of_lt_of_le h1 (hτ.2.monotone (Fin.zero_le j))

lemma bd_coneC_SC {S : Finset V} {m : V} (hmin : ∀ v ∈ S, m ≤ v) (k : ℕ) :
    ∀ w ∈ SC S (k + 1), bd V (k + 1) (coneC m (k + 1) w) = w - coneC m k (bd V k w) := by
  have := eqOn_supported ((bd V (k + 1)).comp (coneC m (k + 1)))
    (LinearMap.id - (coneC m k).comp (bd V k))
    {τ : Fin (k + 2) → V | Finset.univ.image τ ⊆ S ∧ StrictMono τ} (fun τ hτ => by
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      exact bd_coneC_pos m k τ hτ.2
        (hmin _ (hτ.1 (Finset.mem_image_of_mem τ (Finset.mem_univ 0)))))
  intro w hw
  simpa using this w hw

/-! ## The comparison maps -/

/-- The smallest vertex of a tuple. -/
def mn {k : ℕ} (σ : Fin (k + 1) → V) : V :=
  (Finset.univ.image σ).min' (Finset.univ_nonempty.image σ)

lemma mn_mem {k : ℕ} (σ : Fin (k + 1) → V) : mn σ ∈ Finset.univ.image σ :=
  Finset.min'_mem _ _

lemma mn_le {k : ℕ} (σ : Fin (k + 1) → V) : ∀ v ∈ Finset.univ.image σ, mn σ ≤ v :=
  fun v hv => Finset.min'_le _ v hv

open scoped Classical in
/-- The chain map `g : D → C` and the chain homotopy `h` between `id` and `g`, built degree by
degree by the method of acyclic carriers, using cones on the smallest vertex. -/
noncomputable def GH : (k : ℕ) →
    (Chains V k →ₗ[ℤ] Chains V k) × (Chains V k →ₗ[ℤ] Chains V (k + 1))
  | 0 => (LinearMap.id, 0)
  | k + 1 =>
    ((linearCombination ℤ fun σ : Fin (k + 2) → V =>
        if StrictMono σ then single σ 1 else coneC (mn σ) k ((GH k).1 (bd V k (single σ 1)))),
     (linearCombination ℤ fun σ : Fin (k + 2) → V =>
        if StrictMono σ then 0 else
          coneD (mn σ) (k + 1) (single σ 1 - coneC (mn σ) k ((GH k).1 (bd V k (single σ 1))) -
            (GH k).2 (bd V k (single σ 1)))))

/-- The chain map. -/
noncomputable abbrev gg (k : ℕ) : Chains V k →ₗ[ℤ] Chains V k := (GH k).1

/-- The homotopy. -/
noncomputable abbrev hh (k : ℕ) : Chains V k →ₗ[ℤ] Chains V (k + 1) := (GH k).2

lemma gg_zero : gg (V := V) 0 = LinearMap.id := rfl

lemma hh_zero : hh (V := V) 0 = 0 := rfl

lemma gg_mono {k : ℕ} {σ : Fin (k + 2) → V} (hσ : StrictMono σ) :
    gg (k + 1) (single σ 1) = single σ 1 := by
  simp [gg, GH, linearCombination_single, hσ]

lemma gg_nonmono {k : ℕ} {σ : Fin (k + 2) → V} (hσ : ¬ StrictMono σ) :
    gg (k + 1) (single σ 1) = coneC (mn σ) k (gg k (bd V k (single σ 1))) := by
  simp [gg, GH, linearCombination_single, hσ]

lemma hh_mono {k : ℕ} {σ : Fin (k + 2) → V} (hσ : StrictMono σ) :
    hh (k + 1) (single σ 1) = 0 := by
  simp [hh, GH, linearCombination_single, hσ]

lemma hh_nonmono {k : ℕ} {σ : Fin (k + 2) → V} (hσ : ¬ StrictMono σ) :
    hh (k + 1) (single σ 1) = coneD (mn σ) (k + 1)
      (single σ 1 - gg (k + 1) (single σ 1) - hh k (bd V k (single σ 1))) := by
  rw [gg_nonmono hσ]
  simp [hh, gg, GH, linearCombination_single, hσ]

lemma strictMono_fin_one (τ : Fin 1 → V) : StrictMono τ := by
  intro a b hab
  rw [Subsingleton.elim a b] at hab
  exact absurd hab (lt_irrefl b)

lemma supports (k : ℕ) : ∀ τ : Fin (k + 1) → V,
    gg k (single τ 1) ∈ SC (Finset.univ.image τ) k ∧
      hh k (single τ 1) ∈ SD (Finset.univ.image τ) (k + 1) := by
  induction k with
  | zero =>
    intro τ
    refine ⟨?_, ?_⟩
    · rw [gg_zero, LinearMap.id_apply]
      exact single_mem_supported ℤ 1 ⟨subset_refl _, strictMono_fin_one τ⟩
    · rw [hh_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  | succ k ih =>
    intro σ
    have hgS : ∀ S : Finset V, ∀ x ∈ SD S k, gg k x ∈ SC S k := fun S =>
      map_supported (gg k) _ (SC S k) (fun τ hτ => SC_mono hτ k (ih τ).1)
    have hhS : ∀ S : Finset V, ∀ x ∈ SD S k, hh k x ∈ SD S (k + 1) := fun S =>
      map_supported (hh k) _ (SD S (k + 1)) (fun τ hτ => SD_mono hτ (k + 1) (ih τ).2)
    have hσS : single σ 1 ∈ SD (Finset.univ.image σ) (k + 1) :=
      single_mem_supported ℤ 1 (Finset.Subset.refl (Finset.univ.image σ))
    by_cases hσ : StrictMono σ
    · rw [gg_mono hσ, hh_mono hσ]
      exact ⟨single_mem_supported ℤ 1 ⟨subset_refl _, hσ⟩, Submodule.zero_mem _⟩
    · have hg : gg (k + 1) (single σ 1) ∈ SC (Finset.univ.image σ) (k + 1) := by
        rw [gg_nonmono hσ]
        exact coneC_SC (mn_mem σ) (mn_le σ) _ (hgS _ _ (bd_SD _ hσS))
      refine ⟨hg, ?_⟩
      rw [hh_nonmono hσ]
      refine coneD_SD (mn_mem σ) _ (Submodule.sub_mem _ (Submodule.sub_mem _ hσS
        (SC_le_SD _ _ hg)) (hhS _ _ (bd_SD _ hσS)))

lemma gg_on_mono (k : ℕ) :
    ∀ x ∈ supported ℤ ℤ {τ : Fin (k + 1) → V | StrictMono τ}, gg k x = x := by
  apply eqOn_supported (gg k) LinearMap.id
  intro τ hτ
  cases k with
  | zero => rfl
  | succ k => exact gg_mono hτ

lemma hh_on_mono (k : ℕ) :
    ∀ x ∈ supported ℤ ℤ {τ : Fin (k + 1) → V | StrictMono τ}, hh k x = 0 := by
  intro x hx
  have := eqOn_supported (hh k) 0 {τ : Fin (k + 1) → V | StrictMono τ} (fun τ hτ => by
    cases k with
    | zero => rfl
    | succ k => rw [hh_mono hτ, LinearMap.zero_apply]) x hx
  rw [this, LinearMap.zero_apply]

lemma bd_mono {k : ℕ} (σ : Fin (k + 2) → V) (hσ : StrictMono σ) :
    bd V k (single σ 1) ∈ supported ℤ ℤ {τ : Fin (k + 1) → V | StrictMono τ} := by
  rw [bd_single]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (single_mem_supported ℤ 1 (hσ.comp (Fin.strictMono_succAbove i))))

/-- The key homotopy step for a non-increasing tuple. -/
lemma core (k : ℕ) (σ : Fin (k + 2) → V) (hσ : ¬ StrictMono σ)
    (h3 : bd V k (gg (k + 1) (single σ 1)) = gg k (bd V k (single σ 1)))
    (hcyc : bd V k (single σ 1) - gg k (bd V k (single σ 1)) -
      bd V k (hh k (bd V k (single σ 1))) = 0) :
    single σ 1 - gg (k + 1) (single σ 1) =
      bd V (k + 1) (hh (k + 1) (single σ 1)) + hh k (bd V k (single σ 1)) := by
  rw [hh_nonmono hσ, bd_coneD]
  have hz : bd V k (single σ 1 - gg (k + 1) (single σ 1) - hh k (bd V k (single σ 1))) = 0 := by
    rw [map_sub, map_sub, h3]
    exact hcyc
  rw [hz, map_zero, sub_zero]
  abel

/-- Chain map property and homotopy formula, in each degree. -/
lemma P34 (k : ℕ) :
    (bd V k).comp (gg (k + 1)) = (gg k).comp (bd V k) ∧
      LinearMap.id - gg (k + 1) = (bd V (k + 1)).comp (hh (k + 1)) + (hh k).comp (bd V k) := by
  induction k with
  | zero =>
    have h3 : (bd V 0).comp (gg 1) = (gg 0).comp (bd V 0) := by
      apply ext_single
      intro σ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, gg_zero, LinearMap.id_apply]
      by_cases hσ : StrictMono σ
      · rw [gg_mono hσ]
      · rw [gg_nonmono hσ, gg_zero, LinearMap.id_apply, bd_single, Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul,
          map_add, map_neg]
        rw [bd_coneC_zero, bd_coneC_zero]
        abel
    refine ⟨h3, ?_⟩
    apply ext_single
    intro σ
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply]
    by_cases hσ : StrictMono σ
    · rw [gg_mono hσ, hh_mono hσ, hh_zero]
      simp
    · apply core 0 σ hσ
      · have := congrArg (fun f => f (single σ 1)) h3
        simpa using this
      · rw [gg_zero, hh_zero]
        simp
  | succ k ih =>
    obtain ⟨ih3, ih4⟩ := ih
    have h3 : (bd V (k + 1)).comp (gg (k + 2)) = (gg (k + 1)).comp (bd V (k + 1)) := by
      apply ext_single
      intro σ
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      by_cases hσ : StrictMono σ
      · rw [gg_mono hσ, gg_on_mono (k + 1) _ (bd_mono σ hσ)]
      · rw [gg_nonmono hσ]
        have hw : gg (k + 1) (bd V (k + 1) (single σ 1)) ∈
            SC (Finset.univ.image σ) (k + 1) :=
          map_supported (gg (k + 1)) _ _ (fun τ hτ => SC_mono hτ (k + 1) (supports (k + 1) τ).1)
            _ (bd_SD _ (single_mem_supported ℤ 1 (Finset.Subset.refl (Finset.univ.image σ))))
        rw [bd_coneC_SC (mn_le σ) k _ hw]
        have h0 : bd V k (gg (k + 1) (bd V (k + 1) (single σ 1))) = 0 := by
          have := congrArg (fun f => f (bd V (k + 1) (single σ 1))) ih3
          simp only [LinearMap.comp_apply] at this
          rw [this, bd_bd, map_zero]
        rw [h0, map_zero, sub_zero]
    refine ⟨h3, ?_⟩
    apply ext_single
    intro σ
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply]
    by_cases hσ : StrictMono σ
    · rw [gg_mono hσ, hh_mono hσ, hh_on_mono (k + 1) _ (bd_mono σ hσ)]
      simp
    · apply core (k + 1) σ hσ
      · have := congrArg (fun f => f (single σ 1)) h3
        simpa using this
      · have := congrArg (fun f => f (bd V (k + 1) (single σ 1))) ih4
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
          LinearMap.comp_apply, bd_bd, map_zero, add_zero] at this
        rw [this, sub_self]

end MO127151

theorem OMA.solution : type_of% @OMA.S_mo_127151.main := by
  intro V _ faces hfaces
  -- tuples whose vertex set lies in a face are themselves faces
  have hface : ∀ {k j : ℕ} (σ : Fin (k + 1) → V), Finset.univ.image σ ∈ faces →
      ∀ τ : Fin (j + 1) → V, Finset.univ.image τ ⊆ Finset.univ.image σ →
        Finset.univ.image τ ∈ faces := by
    intro k j σ hσ τ hτ
    exact hfaces _ hσ _ hτ (Finset.univ_nonempty.image τ)
  refine ⟨?_, ?_, ?_⟩
  · unfold orderedChains simplicialChains
    congr 1
    ext τ
    exact ⟨fun h => ⟨h, MO127151.strictMono_fin_one τ⟩, fun h => h.1⟩
  · intro k z hz hbz
    have hgz : MO127151.gg (k + 1) z ∈ simplicialChains faces (k + 1) := by
      refine MO127151.map_supported _ _ _ (fun σ hσ => ?_) z hz
      have hle : MO127151.SC (Finset.univ.image σ) (k + 1) ≤ simplicialChains faces (k + 1) := by
        apply supported_mono
        rintro τ ⟨h1, h2⟩
        exact ⟨hface σ hσ τ h1, h2⟩
      exact hle (MO127151.supports (k + 1) σ).1
    have hhz : MO127151.hh (k + 1) z ∈ orderedChains faces (k + 2) := by
      refine MO127151.map_supported _ _ _ (fun σ hσ => ?_) z hz
      have hle : MO127151.SD (Finset.univ.image σ) (k + 2) ≤ orderedChains faces (k + 2) := by
        apply supported_mono
        intro τ h1
        exact hface σ hσ τ h1
      exact hle (MO127151.supports (k + 1) σ).2
    refine ⟨_, hgz, _, hhz, ?_⟩
    have := congrArg (fun f => f z) (MO127151.P34 k).2
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
      LinearMap.comp_apply, hbz, map_zero, add_zero] at this
    exact (sub_eq_iff_eq_add').mp this
  · intro k c hc b hb hbc
    have hgb : MO127151.gg (k + 1) b ∈ simplicialChains faces (k + 1) := by
      refine MO127151.map_supported _ _ _ (fun σ hσ => ?_) b hb
      have hle : MO127151.SC (Finset.univ.image σ) (k + 1) ≤ simplicialChains faces (k + 1) := by
        apply supported_mono
        rintro τ ⟨h1, h2⟩
        exact ⟨hface σ hσ τ h1, h2⟩
      exact hle (MO127151.supports (k + 1) σ).1
    refine ⟨_, hgb, ?_⟩
    have := congrArg (fun f => f b) (MO127151.P34 k).1
    simp only [LinearMap.comp_apply] at this
    rw [this, hbc]
    exact MO127151.gg_on_mono k c (supported_mono (fun _ h => h.2) hc)
