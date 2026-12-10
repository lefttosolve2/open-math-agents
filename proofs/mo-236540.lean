import OMAStatements.S_mo_236540
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite

open OMA.S_mo_236540

namespace Mo236540Proof

private lemma clause1_dual_isogeny_rank
    (E₁ : Type) [Ring E₁] [Module.Free ℤ E₁] [Module.Finite ℤ E₁]
    (hE₁ : Module.finrank ℤ E₁ = 2)
    (H : Type) [AddCommGroup H] [NoZeroSMulDivisors ℤ H]
    (postΦ : E₁ →ₗ[ℤ] H) (preDual : H →ₗ[ℤ] E₁) (d : ℕ) (hd : 0 < d)
    (hcomp₁ : ∀ α : E₁, preDual (postΦ α) = (d : ℤ) • α)
    (hcomp₂ : ∀ ψ : H, postΦ (preDual ψ) = (d : ℤ) • ψ) :
    Module.Free ℤ H ∧
    Module.finrank ℤ H = 2 ∧
    Nonempty (H ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
    Function.Injective preDual ∧
    ∀ α : E₁, (d : ℤ) • α ∈ LinearMap.range preDual := by
  have hdZ : (d : ℤ) ≠ 0 := by omega
  let bE₁ := Module.Free.chooseBasis ℤ E₁
  have hpost_inj : Function.Injective postΦ := by
    intro α₁ α₂ hEq
    have h1 : (d : ℤ) • α₁ = (d : ℤ) • α₂ := by
      rw [← hcomp₁ α₁, ← hcomp₁ α₂, hEq]
    have h2 : (d : ℤ) • (α₁ - α₂) = 0 := by
      rw [smul_sub, h1, sub_self]
    have hrepr : bE₁.repr (α₁ - α₂) = 0 := by
      ext i
      have hi : bE₁.repr ((d : ℤ) • (α₁ - α₂)) i = 0 := by rw [h2, map_zero]; rfl
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left hdZ
    have hdiff : α₁ - α₂ = 0 := by
      apply bE₁.repr.injective
      rw [hrepr, map_zero]
    exact sub_eq_zero.mp hdiff
  have hpre_inj : Function.Injective preDual := by
    intro ψ₁ ψ₂ hEq
    have h1 : (d : ℤ) • ψ₁ = (d : ℤ) • ψ₂ := by
      rw [← hcomp₂ ψ₁, ← hcomp₂ ψ₂, hEq]
    have h2 : (d : ℤ) • (ψ₁ - ψ₂) = 0 := by
      rw [smul_sub, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left hdZ)
  have hrange : ∀ α : E₁, (d : ℤ) • α ∈ LinearMap.range preDual :=
    fun α => ⟨postΦ α, hcomp₁ α⟩
  obtain ⟨n, bR⟩ := Submodule.basisOfPid bE₁ (LinearMap.range preDual)
  let eHR : H ≃ₗ[ℤ] LinearMap.range preDual := LinearEquiv.ofInjective preDual hpre_inj
  let bH : Module.Basis (Fin n) ℤ H := bR.map eHR.symm
  have hFreeH : Module.Free ℤ H := Module.Free.of_basis bH
  have hFinH : Module.Finite ℤ H := Module.Finite.of_basis bH
  have hle1 : Module.finrank ℤ E₁ ≤ Module.finrank ℤ H :=
    LinearMap.finrank_le_finrank_of_injective hpost_inj
  have hle2 : Module.finrank ℤ H ≤ Module.finrank ℤ E₁ :=
    LinearMap.finrank_le_finrank_of_injective hpre_inj
  have hrankH : Module.finrank ℤ H = 2 := by omega
  have hn : n = 2 := by
    have hc : Module.finrank ℤ H = Fintype.card (Fin n) := Module.finrank_eq_card_basis bH
    simp only [Fintype.card_fin] at hc
    omega
  subst hn
  exact ⟨hFreeH, hrankH, ⟨bH.equivFun⟩, hpre_inj, hrange⟩

private lemma ω₁_mem (Λ : ComplexLattice) : Λ.ω₁ ∈ Λ.points :=
  ⟨1, 0, by simp⟩

private lemma ω₂_mem (Λ : ComplexLattice) : Λ.ω₂ ∈ Λ.points :=
  ⟨0, 1, by simp⟩

private lemma ω₁_ne_zero (Λ : ComplexLattice) : Λ.ω₁ ≠ 0 := by
  intro h
  have h1 : Λ.ω₁.re = 0 := by rw [h]; rfl
  have h2 : Λ.ω₁.im = 0 := by rw [h]; rfl
  apply Λ.nondeg
  rw [h1, h2]
  ring

private lemma coords_unique (Λ : ComplexLattice) {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ℂ) * Λ.ω₁ + (b₁ : ℂ) * Λ.ω₂ = (a₂ : ℂ) * Λ.ω₁ + (b₂ : ℂ) * Λ.ω₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hre : ((a₁ : ℝ) - (a₂ : ℝ)) * Λ.ω₁.re + ((b₁ : ℝ) - (b₂ : ℝ)) * Λ.ω₂.re = 0 := by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero] at this
    linarith
  have him : ((a₁ : ℝ) - (a₂ : ℝ)) * Λ.ω₁.im + ((b₁ : ℝ) - (b₂ : ℝ)) * Λ.ω₂.im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero] at this
    linarith
  have haR : ((a₁ : ℝ) - (a₂ : ℝ)) * (Λ.ω₁.re * Λ.ω₂.im - Λ.ω₁.im * Λ.ω₂.re) = 0 := by
    calc ((a₁ : ℝ) - (a₂ : ℝ)) * (Λ.ω₁.re * Λ.ω₂.im - Λ.ω₁.im * Λ.ω₂.re)
        = (((a₁ : ℝ) - (a₂ : ℝ)) * Λ.ω₁.re + ((b₁ : ℝ) - (b₂ : ℝ)) * Λ.ω₂.re) * Λ.ω₂.im -
          (((a₁ : ℝ) - (a₂ : ℝ)) * Λ.ω₁.im + ((b₁ : ℝ) - (b₂ : ℝ)) * Λ.ω₂.im) * Λ.ω₂.re := by ring
      _ = 0 := by rw [hre, him]; ring
  have hbR : ((b₁ : ℝ) - (b₂ : ℝ)) * (Λ.ω₁.re * Λ.ω₂.im - Λ.ω₁.im * Λ.ω₂.re) = 0 := by
    calc ((b₁ : ℝ) - (b₂ : ℝ)) * (Λ.ω₁.re * Λ.ω₂.im - Λ.ω₁.im * Λ.ω₂.re)
        = Λ.ω₁.re * (((a₁ : ℝ) - (a₂ : ℝ)) * Λ.ω₁.im + ((b₁ : ℝ) - (b₂ : ℝ)) * Λ.ω₂.im) -
          Λ.ω₁.im * (((a₁ : ℝ) - (a₂ : ℝ)) * Λ.ω₁.re + ((b₁ : ℝ) - (b₂ : ℝ)) * Λ.ω₂.re) := by ring
      _ = 0 := by rw [hre, him]; ring
  have ha0 : (a₁ : ℝ) = (a₂ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp haR).resolve_right Λ.nondeg)
  have hb0 : (b₁ : ℝ) = (b₂ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hbR).resolve_right Λ.nondeg)
  exact ⟨Int.cast_injective ha0, Int.cast_injective hb0⟩

private noncomputable def eval₁Coords (Λ₁ Λ₂ : ComplexLattice) (α : IsogenyHom Λ₁ Λ₂) : ℤ × ℤ :=
  let h := α.2 Λ₁.ω₁ (ω₁_mem Λ₁)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma eval₁Coords_spec (Λ₁ Λ₂ : ComplexLattice) (α : IsogenyHom Λ₁ Λ₂) :
    (α : ℂ) * Λ₁.ω₁ =
      ((eval₁Coords Λ₁ Λ₂ α).1 : ℂ) * Λ₂.ω₁ + ((eval₁Coords Λ₁ Λ₂ α).2 : ℂ) * Λ₂.ω₂ := by
  exact Classical.choose_spec (Classical.choose_spec (α.2 Λ₁.ω₁ (ω₁_mem Λ₁)))

private noncomputable def eval₁ (Λ₁ Λ₂ : ComplexLattice) :
    IsogenyHom Λ₁ Λ₂ →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun α i := if i = 0 then (eval₁Coords Λ₁ Λ₂ α).1 else (eval₁Coords Λ₁ Λ₂ α).2
  map_add' α β := by
    have hα := eval₁Coords_spec Λ₁ Λ₂ α
    have hβ := eval₁Coords_spec Λ₁ Λ₂ β
    have hαβ := eval₁Coords_spec Λ₁ Λ₂ (α + β)
    have hEq :
        ((eval₁Coords Λ₁ Λ₂ (α + β)).1 : ℂ) * Λ₂.ω₁ +
          ((eval₁Coords Λ₁ Λ₂ (α + β)).2 : ℂ) * Λ₂.ω₂ =
        (((eval₁Coords Λ₁ Λ₂ α).1 + (eval₁Coords Λ₁ Λ₂ β).1 : ℤ) : ℂ) * Λ₂.ω₁ +
          (((eval₁Coords Λ₁ Λ₂ α).2 + (eval₁Coords Λ₁ Λ₂ β).2 : ℤ) : ℂ) * Λ₂.ω₂ := by
      rw [← hαβ]
      push_cast
      rw [add_mul, hα, hβ]
      ring
    have ⟨h1, h2⟩ := coords_unique Λ₂ hEq
    funext i
    fin_cases i <;> simp [h1, h2]
  map_smul' n α := by
    have hα := eval₁Coords_spec Λ₁ Λ₂ α
    have hnα := eval₁Coords_spec Λ₁ Λ₂ (n • α)
    have hEq :
        ((eval₁Coords Λ₁ Λ₂ (n • α)).1 : ℂ) * Λ₂.ω₁ +
          ((eval₁Coords Λ₁ Λ₂ (n • α)).2 : ℂ) * Λ₂.ω₂ =
        ((n * (eval₁Coords Λ₁ Λ₂ α).1 : ℤ) : ℂ) * Λ₂.ω₁ +
          ((n * (eval₁Coords Λ₁ Λ₂ α).2 : ℤ) : ℂ) * Λ₂.ω₂ := by
      rw [← hnα]
      push_cast
      rw [zsmul_eq_mul, mul_assoc, hα]
      ring
    have ⟨h1, h2⟩ := coords_unique Λ₂ hEq
    funext i
    fin_cases i <;> simp [h1, h2]

private lemma eval₁_injective (Λ₁ Λ₂ : ComplexLattice) : Function.Injective (eval₁ Λ₁ Λ₂) := by
  intro α β hEq
  have h0 : (eval₁Coords Λ₁ Λ₂ α).1 = (eval₁Coords Λ₁ Λ₂ β).1 := by
    simpa [eval₁] using congrFun hEq 0
  have h1 : (eval₁Coords Λ₁ Λ₂ α).2 = (eval₁Coords Λ₁ Λ₂ β).2 := by
    simpa [eval₁] using congrFun hEq 1
  have hmul : (α : ℂ) * Λ₁.ω₁ = (β : ℂ) * Λ₁.ω₁ := by
    rw [eval₁Coords_spec, eval₁Coords_spec, h0, h1]
  exact Subtype.ext (mul_right_cancel₀ (ω₁_ne_zero Λ₁) hmul)

private lemma isogenyHom_free_finite_le (Λ₁ Λ₂ : ComplexLattice) :
    Module.Free ℤ (IsogenyHom Λ₁ Λ₂) ∧
    Module.Finite ℤ (IsogenyHom Λ₁ Λ₂) ∧
    Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) ≤ 2 := by
  have hinj := eval₁_injective Λ₁ Λ₂
  obtain ⟨n, bR⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin 2)) (LinearMap.range (eval₁ Λ₁ Λ₂))
  let e : IsogenyHom Λ₁ Λ₂ ≃ₗ[ℤ] LinearMap.range (eval₁ Λ₁ Λ₂) :=
    LinearEquiv.ofInjective (eval₁ Λ₁ Λ₂) hinj
  let b := bR.map e.symm
  have hFree : Module.Free ℤ (IsogenyHom Λ₁ Λ₂) := Module.Free.of_basis b
  have hFin : Module.Finite ℤ (IsogenyHom Λ₁ Λ₂) := Module.Finite.of_basis b
  have hle : Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) ≤ Module.finrank ℤ (Fin 2 → ℤ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have h2 : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by
    simp [Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin 2))]
  exact ⟨hFree, hFin, h2 ▸ hle⟩

private def endRingEquivIsogenyHom (Λ : ComplexLattice) : EndRing Λ ≃ₗ[ℤ] IsogenyHom Λ Λ where
  toFun α := ⟨α.1, α.2⟩
  invFun α := ⟨α.1, α.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma clause2_endRing_rank (Λ : ComplexLattice) :
    Module.Free ℤ (EndRing Λ) ∧
    (Module.finrank ℤ (EndRing Λ) = 1 ∨ Module.finrank ℤ (EndRing Λ) = 2) := by
  have ⟨hFreeI, hFinI, hleI⟩ := isogenyHom_free_finite_le Λ Λ
  let e := endRingEquivIsogenyHom Λ
  have hFree : Module.Free ℤ (EndRing Λ) := Module.Free.of_equiv e.symm
  have hFin : Module.Finite ℤ (EndRing Λ) := Module.Finite.equiv e.symm
  have hle : Module.finrank ℤ (EndRing Λ) ≤ 2 := by
    rw [LinearEquiv.finrank_eq e]
    exact hleI
  let ι : ℤ →ₗ[ℤ] EndRing Λ :=
    { toFun := fun n => n • (1 : EndRing Λ)
      map_add' := fun a b => add_zsmul (1 : EndRing Λ) a b
      map_smul' := fun a b => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_zsmul] }
  have hι_inj : Function.Injective ι := by
    intro a b hEq
    have hC : ((a • (1 : EndRing Λ) : EndRing Λ) : ℂ) = ((b • (1 : EndRing Λ) : EndRing Λ) : ℂ) :=
      congrArg Subtype.val hEq
    simp only [zsmul_eq_mul, mul_one, Subring.coe_intCast] at hC
    exact Int.cast_injective hC
  have hge : 1 ≤ Module.finrank ℤ (EndRing Λ) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hι_inj
    simpa [Module.finrank_self] using h1
  exact ⟨hFree, by omega⟩

private lemma clause3_dual_isogeny (Λ₁ Λ₂ : ComplexLattice) (h : IsogenyHom Λ₁ Λ₂ ≠ ⊥) :
    ∃ (α : ℂ) (α_hat : ℂ) (d : ℕ),
      α ∈ IsogenyHom Λ₁ Λ₂ ∧
      α_hat ∈ IsogenyHom Λ₂ Λ₁ ∧
      0 < d ∧
      α_hat * α = (d : ℂ) ∧
      α * α_hat = (d : ℂ) := by
  have hex : ∃ α ∈ IsogenyHom Λ₁ Λ₂, α ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply h
    ext α
    simp only [Submodule.mem_bot]
    exact ⟨hnone α, fun h0 => h0 ▸ (IsogenyHom Λ₁ Λ₂).zero_mem⟩
  obtain ⟨α, hα_mem, hα_ne⟩ := hex
  obtain ⟨a, c, h1⟩ := hα_mem Λ₁.ω₁ (ω₁_mem Λ₁)
  obtain ⟨b, e, h2⟩ := hα_mem Λ₁.ω₂ (ω₂_mem Λ₁)
  let Δ : ℤ := a * e - b * c
  have hdet :
      (α.re ^ 2 + α.im ^ 2) * (Λ₁.ω₁.re * Λ₁.ω₂.im - Λ₁.ω₁.im * Λ₁.ω₂.re) =
      (Δ : ℝ) * (Λ₂.ω₁.re * Λ₂.ω₂.im - Λ₂.ω₁.im * Λ₂.ω₂.re) := by
    have h1re := congrArg Complex.re h1
    have h1im := congrArg Complex.im h1
    have h2re := congrArg Complex.re h2
    have h2im := congrArg Complex.im h2
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero] at h1re h1im h2re h2im
    have hΔ : (Δ : ℝ) = (a : ℝ) * (e : ℝ) - (b : ℝ) * (c : ℝ) := by
      dsimp [Δ]; push_cast; ring
    calc (α.re ^ 2 + α.im ^ 2) * (Λ₁.ω₁.re * Λ₁.ω₂.im - Λ₁.ω₁.im * Λ₁.ω₂.re)
        = (α.re * Λ₁.ω₁.re - α.im * Λ₁.ω₁.im) * (α.re * Λ₁.ω₂.im + α.im * Λ₁.ω₂.re) -
          (α.re * Λ₁.ω₁.im + α.im * Λ₁.ω₁.re) * (α.re * Λ₁.ω₂.re - α.im * Λ₁.ω₂.im) := by ring
      _ = ((a : ℝ) * Λ₂.ω₁.re + (c : ℝ) * Λ₂.ω₂.re) * ((b : ℝ) * Λ₂.ω₁.im + (e : ℝ) * Λ₂.ω₂.im) -
          ((a : ℝ) * Λ₂.ω₁.im + (c : ℝ) * Λ₂.ω₂.im) * ((b : ℝ) * Λ₂.ω₁.re + (e : ℝ) * Λ₂.ω₂.re) := by
          rw [h1re, h1im, h2re, h2im]
      _ = (Δ : ℝ) * (Λ₂.ω₁.re * Λ₂.ω₂.im - Λ₂.ω₁.im * Λ₂.ω₂.re) := by rw [hΔ]; ring
  have hαnorm : α.re ^ 2 + α.im ^ 2 ≠ 0 := by
    intro h0
    apply hα_ne
    have hre0 : α.re = 0 := by nlinarith [sq_nonneg α.re, sq_nonneg α.im]
    have him0 : α.im = 0 := by nlinarith [sq_nonneg α.re, sq_nonneg α.im]
    exact Complex.ext hre0 him0
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have hL : (α.re ^ 2 + α.im ^ 2) * (Λ₁.ω₁.re * Λ₁.ω₂.im - Λ₁.ω₁.im * Λ₁.ω₂.re) ≠ 0 :=
      mul_ne_zero hαnorm Λ₁.nondeg
    rw [hdet, h0, Int.cast_zero, zero_mul] at hL
    exact hL rfl
  let d : ℕ := Δ.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hΔ_ne
  let ε : ℤ := if 0 < Δ then 1 else -1
  have hεΔ : ε * Δ = (d : ℤ) := by
    dsimp [ε, d]
    split_ifs with hpos
    · rw [one_mul, Int.natAbs_of_nonneg (le_of_lt hpos)]
    · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (by omega)]
  let α_hat : ℂ := (d : ℂ) * α⁻¹
  have hmul1 : α_hat * α = (d : ℂ) := by
    dsimp [α_hat]
    rw [mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
  have hmul2 : α * α_hat = (d : ℂ) := by
    rw [mul_comm, hmul1]
  have hεΔC : (ε : ℂ) * ((a : ℂ) * (e : ℂ) - (b : ℂ) * (c : ℂ)) = (d : ℂ) := by
    have := congrArg (Int.cast : ℤ → ℂ) hεΔ
    simpa [Δ] using this
  have hhat1 : α_hat * Λ₂.ω₁ ∈ Λ₁.points := by
    refine ⟨ε * e, -(ε * c), ?_⟩
    apply mul_left_cancel₀ hα_ne
    calc α * (α_hat * Λ₂.ω₁)
        = (α * α_hat) * Λ₂.ω₁ := by ring
      _ = (d : ℂ) * Λ₂.ω₁ := by rw [hmul2]
      _ = (ε : ℂ) * ((a : ℂ) * (e : ℂ) - (b : ℂ) * (c : ℂ)) * Λ₂.ω₁ := by rw [hεΔC]
      _ = ((ε * e : ℤ) : ℂ) * (α * Λ₁.ω₁) + ((-(ε * c) : ℤ) : ℂ) * (α * Λ₁.ω₂) := by
          rw [h1, h2]; push_cast; ring
      _ = α * (((ε * e : ℤ) : ℂ) * Λ₁.ω₁ + ((-(ε * c) : ℤ) : ℂ) * Λ₁.ω₂) := by ring
  have hhat2 : α_hat * Λ₂.ω₂ ∈ Λ₁.points := by
    refine ⟨-(ε * b), ε * a, ?_⟩
    apply mul_left_cancel₀ hα_ne
    calc α * (α_hat * Λ₂.ω₂)
        = (α * α_hat) * Λ₂.ω₂ := by ring
      _ = (d : ℂ) * Λ₂.ω₂ := by rw [hmul2]
      _ = (ε : ℂ) * ((a : ℂ) * (e : ℂ) - (b : ℂ) * (c : ℂ)) * Λ₂.ω₂ := by rw [hεΔC]
      _ = ((-(ε * b) : ℤ) : ℂ) * (α * Λ₁.ω₁) + ((ε * a : ℤ) : ℂ) * (α * Λ₁.ω₂) := by
          rw [h1, h2]; push_cast; ring
      _ = α * (((-(ε * b) : ℤ) : ℂ) * Λ₁.ω₁ + ((ε * a : ℤ) : ℂ) * Λ₁.ω₂) := by ring
  have hhat_mem : α_hat ∈ IsogenyHom Λ₂ Λ₁ := by
    rintro z ⟨x, y, rfl⟩
    have heq : α_hat * ((x : ℂ) * Λ₂.ω₁ + (y : ℂ) * Λ₂.ω₂) =
        (x : ℂ) * (α_hat * Λ₂.ω₁) + (y : ℂ) * (α_hat * Λ₂.ω₂) := by ring
    rw [heq]
    have hx : (x : ℂ) * (α_hat * Λ₂.ω₁) ∈ Λ₁.points := by
      rw [← zsmul_eq_mul]
      exact Λ₁.points.zsmul_mem hhat1 x
    have hy : (y : ℂ) * (α_hat * Λ₂.ω₂) ∈ Λ₁.points := by
      rw [← zsmul_eq_mul]
      exact Λ₁.points.zsmul_mem hhat2 y
    exact Λ₁.points.add_mem hx hy
  exact ⟨α, α_hat, d, hα_mem, hhat_mem, hd_pos, hmul1, hmul2⟩

private lemma clause4_ordinary_dichotomy (Λ₁ Λ₂ : ComplexLattice)
    (h₁ : IsOrdinaryLattice Λ₁) (_h₂ : IsOrdinaryLattice Λ₂) :
    Module.Free ℤ (IsogenyHom Λ₁ Λ₂) ∧
    (IsogenyHom Λ₁ Λ₂ = ⊥ → Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 0) ∧
    (IsogenyHom Λ₁ Λ₂ ≠ ⊥ →
      Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 2 ∧
      Nonempty (IsogenyHom Λ₁ Λ₂ ≃ₗ[ℤ] (Fin 2 → ℤ))) ∧
    (Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 0 ∨
      Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 2) := by
  have ⟨hFreeH, _, _⟩ := isogenyHom_free_finite_le Λ₁ Λ₂
  have hzero : IsogenyHom Λ₁ Λ₂ = ⊥ → Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 0 := by
    intro hbot
    have : Subsingleton (IsogenyHom Λ₁ Λ₂) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : (x : ℂ) = 0 := by
        have hxm : (x : ℂ) ∈ (⊥ : Submodule ℤ ℂ) := hbot ▸ x.2
        simpa using hxm
      have hy : (y : ℂ) = 0 := by
        have hym : (y : ℂ) ∈ (⊥ : Submodule ℤ ℂ) := hbot ▸ y.2
        simpa using hym
      rw [hx, hy]
    exact Module.finrank_zero_of_subsingleton
  have hnonzero : IsogenyHom Λ₁ Λ₂ ≠ ⊥ →
      Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 2 ∧
      Nonempty (IsogenyHom Λ₁ Λ₂ ≃ₗ[ℤ] (Fin 2 → ℤ)) := by
    intro hne
    obtain ⟨α, α_hat, d, hα_mem, hhat_mem, hd_pos, hmul1, hmul2⟩ :=
      clause3_dual_isogeny Λ₁ Λ₂ hne
    have hFreeE₁ : Module.Free ℤ (EndRing Λ₁) := (clause2_endRing_rank Λ₁).1
    have : Module.Finite ℤ (IsogenyHom Λ₁ Λ₁) := (isogenyHom_free_finite_le Λ₁ Λ₁).2.1
    have hFinE₁ : Module.Finite ℤ (EndRing Λ₁) :=
      Module.Finite.equiv (endRingEquivIsogenyHom Λ₁).symm
    have : NoZeroSMulDivisors ℤ (IsogenyHom Λ₁ Λ₂) := by
      refine ⟨fun {n ψ} h0 => ?_⟩
      have hC : (n : ℂ) * ψ.1 = 0 := by
        have := congrArg Subtype.val h0
        simpa [SetLike.val_smul, zsmul_eq_mul] using this
      rcases mul_eq_zero.mp hC with hn | hψ
      · exact Or.inl (Int.cast_eq_zero.mp hn)
      · exact Or.inr (Subtype.ext hψ)
    let postΦ : EndRing Λ₁ →ₗ[ℤ] IsogenyHom Λ₁ Λ₂ :=
      { toFun := fun β =>
          ⟨α * β.1, fun z hz => by
            rw [mul_assoc]
            exact hα_mem (β.1 * z) (β.2 z hz)⟩
        map_add' := fun β₁ β₂ => Subtype.ext (mul_add α β₁.1 β₂.1)
        map_smul' := fun n β => Subtype.ext (by
          simp only [RingHom.id_apply, SetLike.val_smul, zsmul_eq_mul,
            Subring.coe_mul, Subring.coe_intCast]
          ring) }
    let preDual : IsogenyHom Λ₁ Λ₂ →ₗ[ℤ] EndRing Λ₁ :=
      { toFun := fun ψ =>
          ⟨α_hat * ψ.1, fun z hz => by
            rw [mul_assoc]
            exact hhat_mem (ψ.1 * z) (ψ.2 z hz)⟩
        map_add' := fun ψ₁ ψ₂ => Subtype.ext (mul_add α_hat ψ₁.1 ψ₂.1)
        map_smul' := fun n ψ => Subtype.ext (by
          simp only [RingHom.id_apply, SetLike.val_smul, zsmul_eq_mul,
            Subring.coe_mul, Subring.coe_intCast]
          ring) }
    have hcomp₁ : ∀ β : EndRing Λ₁, preDual (postΦ β) = (d : ℤ) • β := by
      intro β
      apply Subtype.ext
      change α_hat * (α * β.1) = ((d : ℤ) • β : EndRing Λ₁).1
      rw [← mul_assoc, hmul1, zsmul_eq_mul, Subring.coe_mul, Subring.coe_intCast]
      simp
    have hcomp₂ : ∀ ψ : IsogenyHom Λ₁ Λ₂, postΦ (preDual ψ) = (d : ℤ) • ψ := by
      intro ψ
      apply Subtype.ext
      change α * (α_hat * ψ.1) = ((d : ℤ) • ψ : IsogenyHom Λ₁ Λ₂).1
      rw [← mul_assoc, hmul2, SetLike.val_smul, zsmul_eq_mul]
      simp
    have hres :=
      clause1_dual_isogeny_rank (EndRing Λ₁) h₁ (IsogenyHom Λ₁ Λ₂) postΦ preDual d hd_pos hcomp₁ hcomp₂
    exact ⟨hres.2.1, hres.2.2.1⟩
  have hdich :
      Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 0 ∨ Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 2 := by
    by_cases hbot : IsogenyHom Λ₁ Λ₂ = ⊥
    · exact Or.inl (hzero hbot)
    · exact Or.inr (hnonzero hbot).1
  exact ⟨hFreeH, hzero, hnonzero, hdich⟩

private lemma isOrdinary_of_two_endos (Λ : ComplexLattice) (β : ℂ)
    (hβ : β ∈ EndRing Λ) (hβim : β.im ≠ 0) :
    IsOrdinaryLattice Λ := by
  have hle : Module.finrank ℤ (EndRing Λ) ≤ 2 := by
    rcases (clause2_endRing_rank Λ).2 with h1 | h2 <;> omega
  have : Module.Finite ℤ (IsogenyHom Λ Λ) := (isogenyHom_free_finite_le Λ Λ).2.1
  have hFin : Module.Finite ℤ (EndRing Λ) :=
    Module.Finite.equiv (endRingEquivIsogenyHom Λ).symm
  let f : (Fin 2 → ℤ) →ₗ[ℤ] EndRing Λ :=
    { toFun := fun v => v 0 • (1 : EndRing Λ) + v 1 • ⟨β, hβ⟩
      map_add' := fun u v => by
        apply Subtype.ext
        simp only [Pi.add_apply, zsmul_eq_mul, mul_one,
          Subring.coe_add, Subring.coe_mul, Subring.coe_intCast]
        push_cast
        ring
      map_smul' := fun n v => by
        apply Subtype.ext
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, zsmul_eq_mul, mul_one,
          Subring.coe_add, Subring.coe_mul, Subring.coe_intCast]
        push_cast
        ring }
  have hf_inj : Function.Injective f := by
    intro u v hEq
    have hC : ((u 0 : ℂ) + (u 1 : ℂ) * β) = ((v 0 : ℂ) + (v 1 : ℂ) * β) := by
      have := congrArg Subtype.val hEq
      simpa [f, AddSubgroupClass.coe_zsmul, zsmul_eq_mul] using this
    have him : (u 1 : ℝ) * β.im = (v 1 : ℝ) * β.im := by
      have := congrArg Complex.im hC
      simpa [Complex.add_im, Complex.mul_im] using this
    have h1 : u 1 = v 1 := Int.cast_injective (mul_right_cancel₀ hβim him)
    have h0C : (u 0 : ℂ) = (v 0 : ℂ) := by
      rw [h1] at hC
      exact add_right_cancel hC
    have h0 : u 0 = v 0 := Int.cast_injective h0C
    funext i
    fin_cases i <;> assumption
  have hge : 2 ≤ Module.finrank ℤ (EndRing Λ) := by
    have h2 := LinearMap.finrank_le_finrank_of_injective hf_inj
    have hfin2 : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by
      simp [Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin 2))]
    omega
  exact le_antisymm hle hge

private def latticeGaussian : ComplexLattice where
  ω₁ := 1
  ω₂ := Complex.I
  nondeg := by simp

private def latticeGaussian2 : ComplexLattice where
  ω₁ := 1
  ω₂ := 2 * Complex.I
  nondeg := by simp

private noncomputable def latticeSqrt3 : ComplexLattice where
  ω₁ := 1
  ω₂ := (Real.sqrt 3 : ℂ) * Complex.I
  nondeg := by
    simp only [Complex.one_re, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, one_mul,
      zero_mul, sub_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))

private lemma gaussian_ordinary : IsOrdinaryLattice latticeGaussian := by
  apply isOrdinary_of_two_endos latticeGaussian Complex.I
  · rintro z ⟨a, b, rfl⟩
    refine ⟨-b, a, ?_⟩
    dsimp [latticeGaussian]
    push_cast
    calc Complex.I * ((a : ℂ) * 1 + (b : ℂ) * Complex.I)
        = (b : ℂ) * (Complex.I * Complex.I) + (a : ℂ) * Complex.I := by ring
      _ = (b : ℂ) * (-1) + (a : ℂ) * Complex.I := by rw [Complex.I_mul_I]
      _ = -(b : ℂ) * 1 + (a : ℂ) * Complex.I := by ring
  · simp

private lemma gaussian2_ordinary : IsOrdinaryLattice latticeGaussian2 := by
  apply isOrdinary_of_two_endos latticeGaussian2 (2 * Complex.I)
  · rintro z ⟨a, b, rfl⟩
    refine ⟨-4 * b, a, ?_⟩
    dsimp [latticeGaussian2]
    push_cast
    calc 2 * Complex.I * ((a : ℂ) * 1 + (b : ℂ) * (2 * Complex.I))
        = 4 * (b : ℂ) * (Complex.I * Complex.I) + (a : ℂ) * (2 * Complex.I) := by ring
      _ = 4 * (b : ℂ) * (-1) + (a : ℂ) * (2 * Complex.I) := by rw [Complex.I_mul_I]
      _ = -4 * (b : ℂ) * 1 + (a : ℂ) * (2 * Complex.I) := by ring
  · simp

private lemma sqrt3_ordinary : IsOrdinaryLattice latticeSqrt3 := by
  apply isOrdinary_of_two_endos latticeSqrt3 ((Real.sqrt 3 : ℂ) * Complex.I)
  · rintro z ⟨a, b, rfl⟩
    refine ⟨-3 * b, a, ?_⟩
    dsimp [latticeSqrt3]
    have hsq : ((Real.sqrt 3 : ℂ) * Complex.I) * ((Real.sqrt 3 : ℂ) * Complex.I) = -3 := by
      have hs : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      calc ((Real.sqrt 3 : ℂ) * Complex.I) * ((Real.sqrt 3 : ℂ) * Complex.I)
          = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * (Complex.I * Complex.I) := by ring
        _ = 3 * (-1) := by rw [hs, Complex.I_mul_I]
        _ = -3 := by ring
    push_cast
    calc (Real.sqrt 3 : ℂ) * Complex.I * ((a : ℂ) * 1 + (b : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I))
        = (b : ℂ) * (((Real.sqrt 3 : ℂ) * Complex.I) * ((Real.sqrt 3 : ℂ) * Complex.I)) +
          (a : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by ring
      _ = (b : ℂ) * (-3) + (a : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by rw [hsq]
      _ = -3 * (b : ℂ) * 1 + (a : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))

private lemma clause5_witness_rank2 :
    ∃ Λ₁ Λ₂ : ComplexLattice,
      IsOrdinaryLattice Λ₁ ∧ IsOrdinaryLattice Λ₂ ∧
      (EndRing Λ₁ : Set ℂ) ≠ (EndRing Λ₂ : Set ℂ) ∧
      Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 2 := by
  refine ⟨latticeGaussian, latticeGaussian2, gaussian_ordinary, gaussian2_ordinary, ?_, ?_⟩
  · intro hEq
    have hI1 : Complex.I ∈ (EndRing latticeGaussian : Set ℂ) := by
      rintro z ⟨a, b, rfl⟩
      refine ⟨-b, a, ?_⟩
      dsimp [latticeGaussian]
      push_cast
      calc Complex.I * ((a : ℂ) * 1 + (b : ℂ) * Complex.I)
          = (b : ℂ) * (Complex.I * Complex.I) + (a : ℂ) * Complex.I := by ring
        _ = (b : ℂ) * (-1) + (a : ℂ) * Complex.I := by rw [Complex.I_mul_I]
        _ = -(b : ℂ) * 1 + (a : ℂ) * Complex.I := by ring
    rw [hEq] at hI1
    have hI2 : Complex.I * 1 ∈ latticeGaussian2.points := hI1 1 (ω₁_mem latticeGaussian2)
    obtain ⟨a, b, hab⟩ := hI2
    have him := congrArg Complex.im hab
    simp only [latticeGaussian2, mul_one, Complex.I_im, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, mul_zero, add_zero, zero_mul,
      zero_add] at him
    have h2b : (2 * b : ℤ) = 1 := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      linarith
    omega
  · have hne : IsogenyHom latticeGaussian latticeGaussian2 ≠ ⊥ := by
      intro hbot
      have h2mem : (2 : ℂ) ∈ IsogenyHom latticeGaussian latticeGaussian2 := by
        rintro z ⟨a, b, rfl⟩
        refine ⟨2 * a, b, ?_⟩
        dsimp [latticeGaussian, latticeGaussian2]
        push_cast
        ring
      rw [hbot, Submodule.mem_bot] at h2mem
      norm_num at h2mem
    exact ((clause4_ordinary_dichotomy latticeGaussian latticeGaussian2
      gaussian_ordinary gaussian2_ordinary).2.2.1 hne).1

private lemma int_sq_eq_three_mul_sq_aux :
    ∀ n : ℕ, ∀ x y : ℤ, x.natAbs ≤ n → x ^ 2 = 3 * y ^ 2 → x = 0 ∧ y = 0 := by
  intro n
  induction n with
  | zero =>
    intro x y hle hEq
    have hx : x = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hle)
    subst hx
    have hy : y = 0 := by nlinarith
    exact ⟨rfl, hy⟩
  | succ k ih =>
    intro x y hle hEq
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨rfl, by nlinarith⟩
    · have h3x : (3 : ℤ) ∣ x := by
        have hmod : (x % 3) ^ 2 % 3 = 0 := by
          have : x ^ 2 % 3 = 0 := by omega
          have hsq : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by
            rw [sq, Int.mul_emod, sq]
          omega
        have hrem : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · exact Int.dvd_of_emod_eq_zero h0
        · rw [h1] at hmod; norm_num at hmod
        · rw [h2] at hmod; norm_num at hmod
      obtain ⟨x', rfl⟩ := h3x
      have hyEq : y ^ 2 = 3 * x' ^ 2 := by linarith
      have h3y : (3 : ℤ) ∣ y := by
        have hmod : (y % 3) ^ 2 % 3 = 0 := by
          have : y ^ 2 % 3 = 0 := by omega
          have hsq : y ^ 2 % 3 = (y % 3) ^ 2 % 3 := by
            rw [sq, Int.mul_emod, sq]
          omega
        have hrem : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · exact Int.dvd_of_emod_eq_zero h0
        · rw [h1] at hmod; norm_num at hmod
        · rw [h2] at hmod; norm_num at hmod
      obtain ⟨y', rfl⟩ := h3y
      have hx'Eq : x' ^ 2 = 3 * y' ^ 2 := by linarith
      have hx'le : x'.natAbs ≤ k := by
        have hpos : 0 < x'.natAbs := by
          apply Int.natAbs_pos.mpr
          intro h0; apply hx0; simp [h0]
        have hmul : (3 * x').natAbs = 3 * x'.natAbs := by
          rw [Int.natAbs_mul]; rfl
        omega
      have ⟨hx'0, hy'0⟩ := ih x' y' hx'le hx'Eq
      exact ⟨by simp [hx'0], by simp [hy'0]⟩

private lemma int_sq_eq_three_mul_sq {x y : ℤ} (h : x ^ 2 = 3 * y ^ 2) : x = 0 ∧ y = 0 :=
  int_sq_eq_three_mul_sq_aux x.natAbs x y (le_refl _) h

private lemma clause6_witness_rank0 :
    ∃ Λ₁ Λ₃ : ComplexLattice,
      IsOrdinaryLattice Λ₁ ∧ IsOrdinaryLattice Λ₃ ∧
      Module.finrank ℤ (IsogenyHom Λ₁ Λ₃) = 0 := by
  refine ⟨latticeGaussian, latticeSqrt3, gaussian_ordinary, sqrt3_ordinary, ?_⟩
  apply (clause4_ordinary_dichotomy latticeGaussian latticeSqrt3
    gaussian_ordinary sqrt3_ordinary).2.1
  ext α
  simp only [Submodule.mem_bot]
  constructor
  · intro hα
    obtain ⟨a, b, h1⟩ := hα latticeGaussian.ω₁ (ω₁_mem latticeGaussian)
    obtain ⟨c, e, h2⟩ := hα latticeGaussian.ω₂ (ω₂_mem latticeGaussian)
    dsimp [latticeGaussian, latticeSqrt3] at h1 h2
    rw [mul_one] at h1
    have hmulI : ((a : ℂ) * 1 + (b : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)) * Complex.I =
        (c : ℂ) * 1 + (e : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by
      rw [← h1, h2]
    have hre := congrArg Complex.re hmulI
    have him := congrArg Complex.im hmulI
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_mul, sub_zero, add_zero, zero_add, zero_sub] at hre him
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc2 : c ^ 2 = 3 * b ^ 2 := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      have : (c : ℝ) ^ 2 = (-(b : ℝ) * Real.sqrt 3) ^ 2 := by rw [← hre]; ring
      nlinarith [hsq3]
    have ha2 : a ^ 2 = 3 * e ^ 2 := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      have : (a : ℝ) ^ 2 = ((e : ℝ) * Real.sqrt 3) ^ 2 := by rw [him]
      nlinarith [hsq3]
    have ⟨_, hb0⟩ := int_sq_eq_three_mul_sq hc2
    have ⟨ha0, _⟩ := int_sq_eq_three_mul_sq ha2
    rw [h1, ha0, hb0]
    simp
  · intro h0
    rw [h0]
    exact (IsogenyHom latticeGaussian latticeSqrt3).zero_mem

end Mo236540Proof

theorem OMA.solution : type_of% @OMA.S_mo_236540.main :=
  ⟨Mo236540Proof.clause1_dual_isogeny_rank,
   Mo236540Proof.clause2_endRing_rank,
   Mo236540Proof.clause3_dual_isogeny,
   Mo236540Proof.clause4_ordinary_dichotomy,
   Mo236540Proof.clause5_witness_rank2,
   Mo236540Proof.clause6_witness_rank0⟩
