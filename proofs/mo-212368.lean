import OMAStatements.S_mo_212368

-- Problem: An algebraic strengthening of the Saturation Conjecture
-- Upstream: formal-conjectures statements/mo-212368.lean:0 (declaration OMA.S_mo_212368.main)
-- Credit: @thijsmissiaen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA

open IsLocalRing

private noncomputable def equivTypeModuleSingleton
    (R : Type) [CommRing R] [IsLocalRing R] (k : ℕ) :
    (R ⧸ (maximalIdeal R ^ k)) ≃ₗ[R] OMA.S_mo_212368.TypeModule R [k] where
  toFun m i := by
    obtain rfl := Fin.eq_zero i
    exact m
  invFun f := f 0
  map_add' _ _ := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  map_smul' _ _ := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  left_inv _ := rfl
  right_inv f := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl

private lemma finite_quot_max_pow_four :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Finite (PowerSeries (ZMod 2) ⧸ (maximalIdeal (PowerSeries (ZMod 2)) ^ 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := PowerSeries (ZMod 2)
  let I4 : Ideal R := maximalIdeal R ^ 4
  let f : (Fin 4 → ZMod 2) → (R ⧸ I4) := fun c =>
    Ideal.Quotient.mk I4 (PowerSeries.mk fun n => if h : n < 4 then c ⟨n, h⟩ else 0)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨fun i => PowerSeries.coeff i.1 φ, ?_⟩
    show Ideal.Quotient.mk I4 (PowerSeries.mk fun n =>
        if h : n < 4 then PowerSeries.coeff n φ else 0) = Ideal.Quotient.mk I4 φ
    rw [Ideal.Quotient.eq]
    change _ ∈ maximalIdeal R ^ 4
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, PowerSeries.coeff_mk, dif_pos hm, sub_self]
  exact Finite.of_surjective f hf

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212368.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := PowerSeries (ZMod 2)
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_equiv (ZMod 2) (PowerSeries.residueFieldOfPowerSeries (k := ZMod 2)).symm.toEquiv
  let I4 : Ideal R := IsLocalRing.maximalIdeal R ^ 4
  let I2 : Ideal R := IsLocalRing.maximalIdeal R ^ 2
  let M := R ⧸ I4
  have : Finite M := OMA.finite_quot_max_pow_four
  let x : R := PowerSeries.X
  have hx0 : x ≠ 0 := PowerSeries.X_ne_zero
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hpow : ∀ k : ℕ, IsLocalRing.maximalIdeal R ^ k = Ideal.span {x ^ k} := fun k => by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow]
  have hmem_I4 : ∀ r : R, r ∈ I4 ↔ x ^ 4 ∣ r := fun r => by
    change r ∈ IsLocalRing.maximalIdeal R ^ 4 ↔ _
    rw [hpow 4, Ideal.mem_span_singleton]
  have hmem_I2 : ∀ r : R, r ∈ I2 ↔ x ^ 2 ∣ r := fun r => by
    change r ∈ IsLocalRing.maximalIdeal R ^ 2 ↔ _
    rw [hpow 2, Ideal.mem_span_singleton]
  have hdvd_iff : ∀ r : R, x ^ 4 ∣ x ^ 2 * r ↔ x ^ 2 ∣ r := fun r => by
    have h4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [h4, mul_dvd_mul_iff_left hx2]
  let N : Submodule R M := LinearMap.ker (LinearMap.lsmul R M (x ^ 2))
  have hmem_N : ∀ a : R, Submodule.mkQ I4 a ∈ N ↔ x ^ 2 ∣ a := fun a => by
    change (x ^ 2) • Submodule.mkQ I4 a = 0 ↔ _
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
      hmem_I4, hdvd_iff]
  have hlam : OMA.S_mo_212368.IsPartition [2] := ⟨by simp, by simp⟩
  have hμ : OMA.S_mo_212368.IsPartition [1] := ⟨by simp, by simp⟩
  have hM : OMA.S_mo_212368.HasType R M ([2].map (2 * ·)) :=
    ⟨OMA.equivTypeModuleSingleton R 4⟩
  have hN : OMA.S_mo_212368.HasType R N ([1].map (2 * ·)) := by
    let φ : R →ₗ[R] M := (Submodule.mkQ I4).comp (LinearMap.lsmul R R (x ^ 2))
    have hker : LinearMap.ker φ = I2 := by
      ext r
      rw [LinearMap.mem_ker]
      change Submodule.mkQ I4 (x ^ 2 * r) = 0 ↔ r ∈ I2
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmem_I4, hdvd_iff, hmem_I2]
    have hrange : LinearMap.range φ = N := by
      ext m
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I4 m
      change (Submodule.mkQ I4 a ∈ LinearMap.range φ) ↔ (Submodule.mkQ I4 a ∈ N)
      rw [hmem_N]
      constructor
      · rintro ⟨r, hr⟩
        have hsub : x ^ 2 * r - a ∈ I4 := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change Submodule.mkQ I4 (x ^ 2 * r - a) = 0
          rw [map_sub, sub_eq_zero]
          exact hr
        rw [hmem_I4] at hsub
        obtain ⟨k, hk⟩ := hsub
        refine ⟨r - x ^ 2 * k, ?_⟩
        have h4 : x ^ 4 * k = x ^ 2 * (x ^ 2 * k) := by ring
        linear_combination -hk + h4
      · rintro ⟨r, rfl⟩
        exact ⟨r, rfl⟩
    let e1 : N ≃ₗ[R] LinearMap.range φ := LinearEquiv.ofEq N (LinearMap.range φ) hrange.symm
    let e2 : LinearMap.range φ ≃ₗ[R] (R ⧸ LinearMap.ker φ) := φ.quotKerEquivRange.symm
    let e3 : (R ⧸ LinearMap.ker φ) ≃ₗ[R] (R ⧸ I2) := Submodule.quotEquivOfEq _ _ hker
    exact ⟨e1.trans (e2.trans (e3.trans (OMA.equivTypeModuleSingleton R 2)))⟩
  have hMN : OMA.S_mo_212368.HasType R (M ⧸ N) ([1].map (2 * ·)) := by
    have hle : I4 ≤ I2 := Ideal.pow_le_pow_right (by norm_num : 2 ≤ 4)
    let ψ : M →ₗ[R] (R ⧸ I2) := Submodule.factor hle
    have hsurj : Function.Surjective ψ := by
      intro q
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I2 q
      exact ⟨Submodule.mkQ I4 a, rfl⟩
    have hkerψ : LinearMap.ker ψ = N := by
      ext m
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I4 m
      change (Submodule.mkQ I4 a ∈ LinearMap.ker ψ) ↔ (Submodule.mkQ I4 a ∈ N)
      rw [LinearMap.mem_ker, hmem_N]
      change Submodule.mkQ I2 a = 0 ↔ x ^ 2 ∣ a
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmem_I2]
    let e1 : (M ⧸ N) ≃ₗ[R] (M ⧸ LinearMap.ker ψ) :=
      Submodule.quotEquivOfEq N (LinearMap.ker ψ) hkerψ.symm
    let e2 : (M ⧸ LinearMap.ker ψ) ≃ₗ[R] (R ⧸ I2) := ψ.quotKerEquivOfSurjective hsurj
    exact ⟨e1.trans (e2.trans (OMA.equivTypeModuleSingleton R 2))⟩
  obtain ⟨L, ⟨eL⟩, _, ⟨eQ⟩⟩ := hmain R M N [2] [1] [1] 2 hlam hμ hμ (by norm_num) hM hN hMN
  have htop : N.comap L.subtype = ⊤ := by
    rw [eq_top_iff]
    intro y _
    change (x ^ 2) • (y : M) = 0
    have hy0 : (x ^ 2) • y = 0 := by
      apply eL.injective
      rw [map_smul, map_zero]
      funext i
      obtain rfl := Fin.eq_zero i
      change (x ^ 2) • (eL y 0) = 0
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective I2 (eL y 0)
      rw [← ha]
      change (x ^ 2) • Submodule.mkQ I2 a = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul, hmem_I2]
      exact dvd_mul_right (x ^ 2) a
    have hcoe := congrArg Subtype.val hy0
    simpa using hcoe
  have hQzero : ∀ q : L ⧸ N.comap L.subtype, q = 0 := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (N.comap L.subtype) q
    rw [Submodule.Quotient.mk_eq_zero, htop]
    trivial
  let u : OMA.S_mo_212368.TypeModule R [1] := fun i => by
    obtain rfl := Fin.eq_zero i
    exact Submodule.mkQ (IsLocalRing.maximalIdeal R ^ 1) 1
  have hu0 : u = 0 := by
    have hpre : eQ.symm u = 0 := hQzero (eQ.symm u)
    have := congrArg eQ hpre
    simpa using this
  have h1 : Submodule.mkQ (IsLocalRing.maximalIdeal R ^ 1) (1 : R) = 0 := by
    have := congrFun hu0 0
    simpa [u] using this
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, pow_one] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
