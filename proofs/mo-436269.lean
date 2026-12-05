import OMAStatements.S_mo_436269
import Mathlib

open Module

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hs ht f h hf hh
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite (Dual K V) :=
    Finite.of_injective (fun φ : Dual K V => (φ : V → K)) DFunLike.coe_injective
  have : Fintype (Dual K V) := Fintype.ofFinite _
  -- inverse laws for the two representations
  have hσ : ∀ g a, σ g (σ g⁻¹ a) = a := fun g a => by
    have h1 : σ g * σ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact congrArg (fun e : K ≃ₐ[P] K => e a) h1
  have hσ' : ∀ g a, σ g⁻¹ (σ g a) = a := fun g a => by
    have h1 : σ g⁻¹ * σ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    exact congrArg (fun e : K ≃ₐ[P] K => e a) h1
  have hρ : ∀ g v, ρ g (ρ g⁻¹ v) = v := fun g v => by
    have h1 : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact congrArg (fun e : V ≃ₗ[P] V => e v) h1
  have hρ' : ∀ g v, ρ g⁻¹ (ρ g v) = v := fun g v => by
    have h1 : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    exact congrArg (fun e : V ≃ₗ[P] V => e v) h1
  have hone : ∀ g (x : K), x = 1 ↔ σ g x = 1 := fun g x =>
    ⟨fun h1 => by rw [h1, map_one], fun h1 => by
      have h2 : σ g⁻¹ (σ g x) = σ g⁻¹ 1 := by rw [h1]
      rwa [hσ', map_one] at h2⟩
  -- the semilinear dual action
  let act : G → Dual K V → Dual K V := fun g φ =>
    { toFun := fun v => σ g (φ (ρ g⁻¹ v))
      map_add' := fun v w => by
        show σ g (φ (ρ g⁻¹ (v + w))) = σ g (φ (ρ g⁻¹ v)) + σ g (φ (ρ g⁻¹ w))
        rw [map_add, map_add, map_add]
      map_smul' := fun a v => by
        show σ g (φ (ρ g⁻¹ (a • v))) = a • σ g (φ (ρ g⁻¹ v))
        rw [hs g⁻¹ a v, map_smul, smul_eq_mul, map_mul, hσ, smul_eq_mul] }
  have act_apply : ∀ g φ v, act g φ v = σ g (φ (ρ g⁻¹ v)) := fun _ _ _ => rfl
  have key : ∀ g φ v, act g φ (ρ g v) = σ g (φ v) := fun g φ v => by rw [act_apply, hρ']
  have act_inv : ∀ g φ, act g⁻¹ (act g φ) = φ := fun g φ => by
    refine LinearMap.ext fun v => ?_
    rw [act_apply, act_apply, inv_inv, hρ', hσ']
  have act_inv' : ∀ g φ, act g (act g⁻¹ φ) = φ := fun g φ => by
    have h1 := act_inv g⁻¹ φ
    rwa [inv_inv] at h1
  have act_mul : ∀ g g' φ, act g (act g' φ) = act (g * g') φ := fun g g' φ => by
    refine LinearMap.ext fun v => ?_
    show σ g (σ g' (φ (ρ g'⁻¹ (ρ g⁻¹ v)))) = σ (g * g') (φ (ρ (g * g')⁻¹ v))
    rw [mul_inv_rev, map_mul, map_mul, AlgEquiv.mul_apply, LinearEquiv.mul_apply]
  let e : G → (Dual K V ≃ Dual K V) := fun g => ⟨act g, act g⁻¹, act_inv g, act_inv' g⟩
  -- the orbit of f
  let O : Finset (Dual K V) := Finset.univ.image (fun g => act g f)
  have hO : ∀ φ, φ ∈ O ↔ ∃ g, act g f = φ := fun φ => by simp [O]
  have hOact : ∀ g φ, φ ∈ O ↔ act g φ ∈ O := fun g φ => by
    rw [hO, hO]
    constructor
    · rintro ⟨g', rfl⟩
      exact ⟨g * g', (act_mul g g' f).symm⟩
    · rintro ⟨g', hg'⟩
      refine ⟨g⁻¹ * g', ?_⟩
      rw [← act_mul, hg', act_inv]
  obtain ⟨v0, hv0⟩ : ∃ v0, f v0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hf (LinearMap.ext hcon)
  have hv0' : v0 ≠ 0 := fun h0 => hv0 (by rw [h0, map_zero])
  let r : Dual K V → V → Prop := fun φ v => φ v = 1
  let k : ℕ := (Finset.univ.filter fun v : V => f v = 1).card
  let n : ℕ := (O.filter fun φ : Dual K V => φ v0 = 1).card
  have hC1 : ∀ φ ∈ O, (Finset.univ.filter fun v : V => φ v = 1).card = k := by
    intro φ hφ
    obtain ⟨g, rfl⟩ := (hO φ).mp hφ
    exact (Finset.card_equiv (ρ g).toEquiv fun v => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show f v = 1 ↔ act g f (ρ g v) = 1
      rw [key]
      exact hone g (f v)).symm
  have hC2 : ∀ v : V, v ≠ 0 → (O.filter fun φ : Dual K V => φ v = 1).card = n := by
    intro v hv
    obtain ⟨g, rfl⟩ := ht v0 v hv0' hv
    exact (Finset.card_equiv (e g) fun φ => by
      simp only [Finset.mem_filter]
      show (φ ∈ O ∧ φ v0 = 1) ↔ (act g φ ∈ O ∧ act g φ (ρ g v0) = 1)
      rw [key, ← hOact g φ]
      exact and_congr_right fun _ => hone g (φ v0)).symm
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := r) (s := O) (t := (Finset.univ : Finset V))
  have h0 : (O.bipartiteBelow r (0 : V)).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun φ hφ => ?_)
    have h1 : φ (0 : V) = 1 := (Finset.mem_filter.mp hφ).2
    rw [map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
    ⟨Fintype.card V - 1, by have := Fintype.card_pos (α := V); omega⟩
  have hmain : O.card * k = m * n := by
    have e1 : ∑ φ ∈ O, (Finset.univ.bipartiteAbove r φ).card = O.card * k :=
      Finset.sum_const_nat fun φ hφ => hC1 φ hφ
    have e2 : ∑ v ∈ (Finset.univ : Finset V).erase 0, (O.bipartiteBelow r v).card =
        ((Finset.univ : Finset V).erase 0).card * n :=
      Finset.sum_const_nat fun v hv => hC2 v (Finset.ne_of_mem_erase hv)
    have e3 : ∑ v ∈ (Finset.univ : Finset V).erase 0, (O.bipartiteBelow r v).card =
        ∑ v ∈ (Finset.univ : Finset V), (O.bipartiteBelow r v).card :=
      Finset.sum_erase _ h0
    have e4 : ((Finset.univ : Finset V).erase 0).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hm, Nat.add_sub_cancel]
    exact e1.symm.trans (hdc.trans (e3.symm.trans (e2.trans (by rw [e4]))))
  -- every fibre of f has the same size, so k divides the size of V
  have hG : Fintype.card V = Fintype.card K * k := by
    have hsurj : ∀ c : K, c ∈ Set.range f := fun c =>
      ⟨(c / f v0) • v0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hv0]⟩
    have hfib : ∀ c ∈ (Finset.univ : Finset K),
        (Finset.univ.filter fun v : V => f v = c).card = k := fun c _ =>
      AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj c) (hsurj 1)
    have h1 : (Finset.univ : Finset V).card =
        ∑ c ∈ (Finset.univ : Finset K), (Finset.univ.filter fun v : V => f v = c).card :=
      Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [← Finset.card_univ, h1, Finset.sum_const_nat hfib, Finset.card_univ]
  have hk : k ∣ m + 1 := by
    rw [← hm]
    exact Dvd.intro_left _ hG.symm
  have hcop : Nat.Coprime m k := Nat.Coprime.coprime_dvd_right hk (by simp)
  have hdvd : m ∣ O.card := hcop.dvd_of_dvd_mul_right (Dvd.intro n hmain.symm)
  have hOne : O.Nonempty := ⟨act 1 f, (hO _).mpr ⟨1, rfl⟩⟩
  have hsub : O ⊆ Finset.univ.erase (0 : Dual K V) := by
    intro φ hφ
    obtain ⟨g, rfl⟩ := (hO φ).mp hφ
    refine Finset.mem_erase.mpr ⟨fun h0 => hf ?_, Finset.mem_univ _⟩
    have h1 := act_inv g f
    rw [h0] at h1
    rw [← h1]
    refine LinearMap.ext fun v => ?_
    rw [act_apply]
    simp
  have hcardD : Fintype.card (Dual K V) = Fintype.card V :=
    (Fintype.card_congr (Module.finBasis K V).toDualEquiv.toEquiv).symm
  have hle : (Finset.univ.erase (0 : Dual K V)).card ≤ O.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardD, hm,
      Nat.add_sub_cancel]
    exact Nat.le_of_dvd hOne.card_pos hdvd
  have hOeq := Finset.eq_of_subset_of_card_le hsub hle
  have hhO : h ∈ O := by
    rw [hOeq]
    exact Finset.mem_erase.mpr ⟨hh, Finset.mem_univ _⟩
  obtain ⟨g, hg⟩ := (hO h).mp hhO
  exact ⟨g, fun v => congrArg (fun φ : Dual K V => φ v) hg⟩
