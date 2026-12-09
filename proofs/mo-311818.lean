import OMAStatements.S_mo_311818

open OMA.S_mo_311818

namespace OMA.P311818

open Representation
open scoped MonoidAlgebra

section key

variable {G : Type} [Group G] [Fintype G] {U W : Type} [AddCommGroup U] [Module ℂ U]
  [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open scoped Classical in
lemma key (τ : Representation ℂ G U) (σ : Representation ℂ G W) (hτ : τ.IsIrreducible)
    (hσ : σ.IsIrreducible) :
    ∑ x : G, τ.character x⁻¹ • σ x =
      (if Nonempty (τ.Equiv σ) then ((Fintype.card G : ℂ) / (Module.finrank ℂ W : ℂ)) else 0) •
        (LinearMap.id : W →ₗ[ℂ] W) := by
  classical
  set A : W →ₗ[ℂ] W := ∑ x : G, τ.character x⁻¹ • σ x with hA
  have hint : ∀ (y : G) (v : W), A (σ y v) = σ y (A v) := by
    intro y v
    have e1 : A (σ y v) = ∑ x : G, τ.character x⁻¹ • σ (x * y) v := by
      simp [hA, LinearMap.sum_apply, map_mul]
    have e2 : σ y (A v) = ∑ x : G, τ.character x⁻¹ • σ (y * x) v := by
      simp [hA, LinearMap.sum_apply, map_sum, map_mul]
    rw [e1, e2]
    rw [← Equiv.sum_comp (MulAut.conj y).toEquiv (fun x : G => τ.character x⁻¹ • σ (x * y) v)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : τ.character (y * (x⁻¹ * y⁻¹)) = τ.character x⁻¹ := by
      have := char_conj τ x⁻¹ y
      simpa [mul_assoc] using this
    have h2 : y * x * y⁻¹ * y = y * x := by group
    simp [h1, h2]
  have := hσ
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2
    (LinearMap.intertwiningMap_of_isIntertwiningMap σ σ A hint)
  have hAc : ∀ v, A v = c • v := by
    intro v
    have := congrArg (fun f : σ.IntertwiningMap σ => f v) hc
    simpa [Algebra.algebraMap_eq_smul_one, IntertwiningMap.smul_apply] using this.symm
  have hnt : Nontrivial W := by
    have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[G] σ.asModule
    exact this
  have hd : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    have : 0 < Module.finrank ℂ W := Module.finrank_pos
    exact_mod_cast this.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
  have := hτ
  have horth := char_orthonormal σ τ
  have htr : LinearMap.trace ℂ W A = c * (Module.finrank ℂ W : ℂ) := by
    have : A = c • (LinearMap.id : W →ₗ[ℂ] W) := LinearMap.ext fun v => hAc v
    rw [this, map_smul]
    simp [LinearMap.trace_id]
  have htr2 : LinearMap.trace ℂ W A = ∑ x : G, τ.character x⁻¹ * σ.character x := by
    simp [hA, map_sum, character]
  have hcard : (Nat.card G : ℂ) = (Fintype.card G : ℂ) := by simp
  have hs : ∑ x : G, τ.character x⁻¹ * σ.character x =
      (Fintype.card G : ℂ) * (if Nonempty (τ.Equiv σ) then 1 else 0) := by
    have e : ∑ x : G, τ.character x⁻¹ * σ.character x =
        ∑ g : G, σ.character g * τ.character g⁻¹ :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have hc0 : (Fintype.card G : ℂ) ≠ 0 := by simp
    rw [e]
    rw [hcard] at horth
    rw [← horth]
    field_simp
  have hcd : c * (Module.finrank ℂ W : ℂ) = (Fintype.card G : ℂ) *
      (if Nonempty (τ.Equiv σ) then 1 else 0) := htr.symm.trans (htr2.trans hs)
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [hAc v]
  congr 1
  split_ifs at hcd ⊢
  · field_simp
    simpa using hcd
  · simpa [hd] using hcd


/-- The convolution kernel attached to a representation. -/
noncomputable def ec (τ : Representation ℂ G U) (x : G) : ℂ :=
  (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * τ.character x⁻¹

open scoped Classical in
lemma sumE (τ : Representation ℂ G U) (σ : Representation ℂ G W) (hτ : τ.IsIrreducible)
    (hσ : σ.IsIrreducible) :
    ∑ x : G, ec τ x • σ x =
      (if Nonempty (τ.Equiv σ) then (1 : ℂ) else 0) • (LinearMap.id : W →ₗ[ℂ] W) := by
  have hk := key τ σ hτ hσ
  have h1 : ∑ x : G, ec τ x • σ x =
      ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ)) • ∑ x : G, τ.character x⁻¹ • σ x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul]
    rfl
  rw [h1, hk, smul_smul]
  congr 1
  split_ifs with h
  · obtain ⟨φ⟩ := h
    have hfr : Module.finrank ℂ U = Module.finrank ℂ W := φ.toLinearEquiv.finrank_eq
    have hnt : Nontrivial W := by
      have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[G] σ.asModule
      exact this
    have hd : (Module.finrank ℂ W : ℂ) ≠ 0 := by
      have : 0 < Module.finrank ℂ W := Module.finrank_pos
      exact_mod_cast this.ne'
    have hc0 : (Fintype.card G : ℂ) ≠ 0 := by simp
    rw [hfr]
    field_simp
  · simp

open scoped Classical in
lemma conv (τ : Representation ℂ G U) (σ : Representation ℂ G W) (hτ : τ.IsIrreducible)
    (hσ : σ.IsIrreducible) (z : G) :
    ∑ x : G, ec τ x * ec σ (x⁻¹ * z) = if Nonempty (τ.Equiv σ) then ec σ z else 0 := by
  have h := sumE τ σ hτ hσ
  have h2 : ∑ x : G, ec τ x * ec σ (x⁻¹ * z) =
      (Module.finrank ℂ W : ℂ) / (Fintype.card G : ℂ) *
        LinearMap.trace ℂ W (σ z⁻¹ * ∑ x : G, ec τ x • σ x) := by
    rw [Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, map_smul, ← map_mul]
    simp only [ec, character, smul_eq_mul, mul_inv_rev, inv_inv]
    ring
  rw [h2, h]
  split_ifs
  · simp [ec, character, Module.End.mul_eq_comp]
  · simp


/-- The right-translation operator on functions on `G`. -/
noncomputable def Q0 (e : G → ℂ) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f := fun g => ∑ x : G, e x * f (g * x)
  map_add' f f' := by
    ext g
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext g
    simp [Finset.mul_sum, mul_left_comm]

lemma Q0_apply (e : G → ℂ) (f : G → ℂ) (g : G) : Q0 e f g = ∑ x : G, e x * f (g * x) := rfl

open scoped Classical in
lemma Q0_coeff (τ : Representation ℂ G U) (σ : Representation ℂ G W) (hτ : τ.IsIrreducible)
    (hσ : σ.IsIrreducible) (f : G → ℂ) (hf : f ∈ coeff σ) :
    Q0 (ec τ) f = (if Nonempty (τ.Equiv σ) then (1 : ℂ) else 0) • f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, φ, rfl⟩ := hf
    ext g
    have e1 : ∑ x : G, ec τ x * φ (σ (g * x) v) = φ (σ g ((∑ x : G, ec τ x • σ x) v)) := by
      simp [LinearMap.sum_apply, map_sum, map_mul]
    rw [Q0_apply, e1, sumE τ σ hτ hσ]
    split_ifs <;> simp
  | zero => simp
  | add f f' _ _ h h' => simp [h, h', smul_add]
  | smul c f _ h => simp [h, smul_comm]

omit [Fintype G] in
lemma trace_mem (τ : Representation ℂ G U) (B : U →ₗ[ℂ] U) :
    (fun g : G => LinearMap.trace ℂ U (B * τ g)) ∈ coeff τ := by
  set b := Module.finBasis ℂ U with hb
  have : (fun g : G => LinearMap.trace ℂ U (B * τ g)) =
      ∑ i, fun g : G => (b.coord i).comp B (τ g (b i)) := by
    funext g
    simp [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, LinearMap.toMatrix_apply,
      Finset.sum_apply, Module.End.mul_eq_comp]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨b i, (b.coord i).comp B, rfl⟩

lemma Q0_range (τ : Representation ℂ G U) (f : G → ℂ) : Q0 (ec τ) f ∈ coeff τ := by
  have : Q0 (ec τ) f = ∑ a : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * f a) •
      (fun g : G => LinearMap.trace ℂ U (τ a⁻¹ * τ g)) := by
    funext g
    rw [Q0_apply, Finset.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun x => ?_)
    have h3 : τ (g * x)⁻¹ * τ g = τ x⁻¹ := by
      rw [← map_mul]
      congr 1
      group
    simp only [Equiv.coe_mulLeft, Pi.smul_apply, smul_eq_mul, ec, character, ← h3]
    simp only [h3]
    ring
  rw [this]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (trace_mem τ _)


/-- Right translation in the first variable. -/
noncomputable def Q1 (e : G → ℂ) : (G × G → ℂ) →ₗ[ℂ] (G × G → ℂ) where
  toFun F := fun p => ∑ x : G, e x * F (p.1 * x, p.2)
  map_add' F F' := by
    ext p
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    ext p
    simp [Finset.mul_sum, mul_left_comm]

/-- Right translation in the second variable. -/
noncomputable def Q2 (e : G → ℂ) : (G × G → ℂ) →ₗ[ℂ] (G × G → ℂ) where
  toFun F := fun p => ∑ y : G, e y * F (p.1, p.2 * y)
  map_add' F F' := by
    ext p
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    ext p
    simp [Finset.mul_sum, mul_left_comm]

lemma Q1_apply (e : G → ℂ) (F : G × G → ℂ) (p : G × G) :
    Q1 e F p = ∑ x : G, e x * F (p.1 * x, p.2) := rfl

lemma Q2_apply (e : G → ℂ) (F : G × G → ℂ) (p : G × G) :
    Q2 e F p = ∑ y : G, e y * F (p.1, p.2 * y) := rfl

lemma Q1_Q1 (e e' : G → ℂ) (F : G × G → ℂ) (p : G × G) :
    Q1 e (Q1 e' F) p = ∑ z : G, (∑ x : G, e x * e' (x⁻¹ * z)) * F (p.1 * z, p.2) := by
  simp only [Q1_apply]
  have : ∀ x : G, ∑ y : G, e' y * F (p.1 * x * y, p.2) =
      ∑ z : G, e' (x⁻¹ * z) * F (p.1 * z, p.2) := fun x =>
    Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun y => by simp [mul_assoc])
  simp_rw [this, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  ring

lemma Q2_Q2 (e e' : G → ℂ) (F : G × G → ℂ) (p : G × G) :
    Q2 e (Q2 e' F) p = ∑ z : G, (∑ x : G, e x * e' (x⁻¹ * z)) * F (p.1, p.2 * z) := by
  simp only [Q2_apply]
  have : ∀ x : G, ∑ y : G, e' y * F (p.1, p.2 * x * y) =
      ∑ z : G, e' (x⁻¹ * z) * F (p.1, p.2 * z) := fun x =>
    Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun y => by simp [mul_assoc])
  simp_rw [this, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  ring

lemma Q1_Q2 (e e' : G → ℂ) (F : G × G → ℂ) (p : G × G) :
    Q1 e (Q2 e' F) p = Q2 e' (Q1 e F) p := by
  simp only [Q1_apply, Q2_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

open scoped Classical in
lemma Q0_single (e : G → ℂ) (a g : G) : Q0 e (Pi.single a 1) g = e (g⁻¹ * a) := by
  rw [Q0_apply, Finset.sum_eq_single (g⁻¹ * a)]
  · simp
  · intro x _ hx
    have : g * x ≠ a := fun h => hx (by rw [← h]; simp)
    simp [this]
  · simp

open scoped Classical in
lemma R_expand (e : G → ℂ) (F : G × G → ℂ) (p : G × G) :
    Q1 e (Q2 e F) p = ∑ a : G, ∑ b : G,
      F (a, b) * (Q0 e (Pi.single a 1) p.1 * Q0 e (Pi.single b 1) p.2) := by
  simp only [Q0_single, Q1_apply, Q2_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft p.1) _ _ (fun x => ?_)
  refine Fintype.sum_equiv (Equiv.mulLeft p.2) _ _ (fun y => ?_)
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  ring

end key

end OMA.P311818

open OMA.P311818

theorem OMA.solution : type_of% @OMA.S_mo_311818.main := by
  classical
  intro G _ _ ι _ V _ _ _ ρ hirr hne
  have hiff : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) ↔ i = j := by
    intro i j
    constructor
    · intro h
      by_contra hij
      exact hne i j hij h
    · rintro rfl
      exact ⟨Representation.Equiv.refl _⟩
  have hcomm : ∀ (e e' : G → ℂ) (F : G × G → ℂ), Q1 e (Q2 e' F) =
      Q2 e' (Q1 e F) := fun e e' F => funext (Q1_Q2 e e' F)
  have c1 : ∀ i j (F : G × G → ℂ), Q1 (ec (ρ i))
      (Q1 (ec (ρ j)) F) =
      if i = j then Q1 (ec (ρ j)) F else 0 := by
    intro i j F
    funext p
    rw [Q1_Q1]
    simp_rw [conv _ _ (hirr i) (hirr j), hiff]
    by_cases h : i = j
    · subst h
      simp [Q1_apply]
    · simp [h]
  have c2 : ∀ i j (F : G × G → ℂ), Q2 (ec (ρ i))
      (Q2 (ec (ρ j)) F) =
      if i = j then Q2 (ec (ρ j)) F else 0 := by
    intro i j F
    funext p
    rw [Q2_Q2]
    simp_rw [conv _ _ (hirr i) (hirr j), hiff]
    by_cases h : i = j
    · subst h
      simp [Q2_apply]
    · simp [h]
  have hRR : ∀ i j (F : G × G → ℂ),
      Q1 (ec (ρ i)) (Q2 (ec (ρ i))
        (Q1 (ec (ρ j)) (Q2 (ec (ρ j)) F))) =
      if i = j then Q1 (ec (ρ j)) (Q2 (ec (ρ j)) F)
        else 0 := by
    intro i j F
    rw [← hcomm (ec (ρ j)) (ec (ρ i)), c1]
    by_cases h : i = j
    · subst h
      simp [c2]
    · simp [h]
  have hR : ∀ (i : ι) (f f' : G → ℂ),
      Q1 (ec (ρ i)) (Q2 (ec (ρ i)) (prod f f')) = prod (Q0 (ec (ρ i)) f) (Q0 (ec (ρ i)) f') := by
    intro i f f'
    funext p
    simp only [Q1_apply, Q2_apply, prod, Q0_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  have hQ0 : ∀ (i j : ι) (f : G → ℂ), f ∈ coeff (ρ j) →
      Q0 (ec (ρ i)) f = (if i = j then (1 : ℂ) else 0) • f := by
    intro i j f hf
    rw [Q0_coeff (ρ i) (ρ j) (hirr i) (hirr j) f hf]
    simp only [hiff]
  refine ⟨∑ i, Q1 (ec (ρ i)) ∘ₗ Q2 (ec (ρ i)), ?_, ?_, ?_, ?_, ?_⟩
  · intro F p
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Q1_apply, Q2_apply, ec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  · refine LinearMap.ext fun F => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    simp only [hRR]
    rw [Finset.sum_comm]
    simp
  · intro F
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : (Q1 (ec (ρ i)) ∘ₗ Q2 (ec (ρ i))) F = ∑ a : G, ∑ b : G, F (a, b) •
        prod (Q0 (ec (ρ i)) (Pi.single a 1)) (Q0 (ec (ρ i)) (Pi.single b 1)) := by
      funext p
      rw [LinearMap.comp_apply, R_expand]
      simp [prod, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨i, _, _, Q0_range (ρ i) _, Q0_range (ρ i) _, rfl⟩)
  · intro i f f' hf hf'
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, hR, hQ0 _ i f hf, hQ0 _ i f' hf']
    funext p
    simp only [Finset.sum_apply, prod, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro i j hij f f' hf hf'
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, hR, hQ0 _ i f hf, hQ0 _ j f' hf']
    funext p
    simp only [Finset.sum_apply, prod, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      simp [hij]
    · simp [hk]
