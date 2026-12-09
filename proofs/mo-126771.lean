import OMAStatements.S_mo_126771

open OMA.S_mo_126771

namespace OMA.P_mo_126771

noncomputable def signVal {n : ℕ} : Gen n → ℂ
  | .E _ => 0
  | .F _ => 0
  | .K _ => -1
  | .Kinv _ => -1

noncomputable def signHom (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (d : Fin n → ℕ) (q : ℂ) : Uq n A d q →ₐ[ℂ] ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ signVal, by
    intro x y h
    cases h <;> simp [signVal, map_sum]⟩

@[simp] lemma signHom_Kel (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (d : Fin n → ℕ) (q : ℂ) (i : Fin n) :
    signHom n A d q (Kel n A d q i) = -1 := by
  simp [signHom, Kel, RingQuot.liftAlgHom_mkAlgHom_apply, signVal]

lemma zpow_ne_neg_one (q : ℂ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (z : ℤ) : q ^ z ≠ -1 := by
  have aux (k : ℕ) (h : q ^ k = -1) : False := by
    have hk : 0 < k := by
      by_contra! hk
      have : k = 0 := by omega
      subst k
      norm_num at h
    apply hq (k * 2) (by omega)
    rw [pow_mul, h]
    norm_num
  intro h
  cases z with
  | ofNat k => exact aux k (by simpa using h)
  | negSucc k =>
    rw [zpow_negSucc, inv_eq_iff_eq_inv] at h
    exact aux (k + 1) (by simpa using h)

noncomputable def allowable : Submodule ℂ (Multiplicative ℕ → ℂ) :=
  Submodule.span ℂ ((fun f : Multiplicative ℕ →* ℂ => (f : Multiplicative ℕ → ℂ)) ''
    {f | f ≠ powersHom ℂ (-1)})

lemma neg_not_allowable : (fun k : Multiplicative ℕ => (-1 : ℂ) ^ k.toAdd) ∉ allowable := by
  exact (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).notMem_span_image
    (x := powersHom ℂ (-1)) (s := {f | f ≠ powersHom ℂ (-1)}) (by simp)

lemma generator_allowable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {d : Fin n → ℕ} {q : ℂ} (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (i : Fin n) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Uq n A d q →ₐ[ℂ] Module.End ℂ V) (φ : V →ₗ[ℂ] ℂ)
    (ht : IsType1 n A d q ρ) (v : V) :
    (fun k : Multiplicative ℕ => φ (ρ (Kel n A d q i ^ k.toAdd) v)) ∈ allowable := by
  let L : V →ₗ[ℂ] (Multiplicative ℕ → ℂ) :=
    { toFun := fun v k => φ (ρ (Kel n A d q i ^ k.toAdd) v)
      map_add' := by intro x y; ext k; simp
      map_smul' := by intro a x; ext k; simp }
  have hle : Submodule.span ℂ {v : V | ∃ m : Fin n → ℤ,
      ∀ j, ρ (Kel n A d q j) v = q ^ ((d j : ℤ) * m j) • v} ≤ allowable.comap L := by
    apply Submodule.span_le.mpr
    rintro w ⟨m, hm⟩
    let a : ℂ := q ^ ((d i : ℤ) * m i)
    have he : ∀ k : ℕ, ρ (Kel n A d q i ^ k) w = a ^ k • w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, hm i, pow_succ, mul_smul]
    have hmem : (powersHom ℂ a : Multiplicative ℕ → ℂ) ∈ allowable := by
      apply Submodule.subset_span
      refine ⟨powersHom ℂ a, ?_, rfl⟩
      exact fun h => zpow_ne_neg_one q hq _ ((powersHom ℂ).injective h)
    change L w ∈ allowable
    have heq : L w = φ w • (powersHom ℂ a : Multiplicative ℕ → ℂ) := by
      ext k
      change φ (ρ (Kel n A d q i ^ k.toAdd) w) = φ w * a ^ k.toAdd
      rw [he, map_smul, smul_eq_mul, mul_comm]
    rw [heq]
    exact allowable.smul_mem _ hmem
  apply hle
  rw [show Submodule.span ℂ {v : V | ∃ m : Fin n → ℤ,
      ∀ j, ρ (Kel n A d q j) v = q ^ ((d j : ℤ) * m j) • v} = ⊤ from ht]
  trivial

end OMA.P_mo_126771

open OMA.P_mo_126771

theorem OMA.solution : type_of% @OMA.S_mo_126771.main := by
  intro n hn A d hd hA q hq hroot
  constructor
  · intro c hc
    change c ∈ Submodule.span ℂ _ at hc
    induction hc using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨V, _, _, _, ρ, φ, v, ht, h⟩
      exact ⟨Module.End ℂ V, inferInstance, inferInstance, inferInstance,
        ρ, φ.comp (LinearMap.applyₗ v), h⟩
    | zero =>
      exact ⟨ℂ, inferInstance, inferInstance, inferInstance, signHom n A d q, 0, by simp⟩
    | add f g _ _ hf hg =>
      rcases hf with ⟨B, _, _, _, π, l, h⟩
      rcases hg with ⟨C, _, _, _, τ, m, j⟩
      exact ⟨B × C, inferInstance, inferInstance, inferInstance, π.prod τ,
        l.comp (LinearMap.fst ℂ B C) + m.comp (LinearMap.snd ℂ B C),
        fun u => by change f u + g u = l (π u) + m (τ u); rw [h, j]⟩
    | smul a f _ hf =>
      rcases hf with ⟨B, _, _, _, π, l, h⟩
      exact ⟨B, inferInstance, inferInstance, inferInstance, π, a • l,
        fun u => by change a * f u = a * l (π u); rw [h]⟩
  · refine ⟨signHom n A d q, ⟨ℂ, inferInstance, inferInstance, inferInstance,
      signHom n A d q, LinearMap.id, fun _ => rfl⟩, ?_⟩
    let i : Fin n := ⟨0, hn⟩
    let L : (Uq n A d q → ℂ) →ₗ[ℂ] (Multiplicative ℕ → ℂ) :=
      { toFun := fun f k => f (Kel n A d q i ^ k.toAdd)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hle : Oq n A d q ≤ allowable.comap L := by
      apply Submodule.span_le.mpr
      rintro f ⟨V, _, _, _, ρ, φ, v, ht, h⟩
      change L f ∈ allowable
      have heq : L f = fun k => φ (ρ (Kel n A d q i ^ k.toAdd) v) := by
        ext k
        exact h _
      rw [heq]
      exact generator_allowable hroot i ρ φ ht v
    intro h
    have hmem := hle h
    change L (signHom n A d q) ∈ allowable at hmem
    apply neg_not_allowable
    convert hmem using 1
    ext k
    simp [L, map_pow]
