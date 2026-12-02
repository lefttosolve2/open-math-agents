import OMAStatements.S_mo_418349
import Mathlib

/-!
Galois descent for points of projective space. Normalize a representative `w` of `x` so that
some coordinate `w i₀` equals `1`. For each `σ`, `σ(w) = a w` for some scalar `a`; comparing the
`i₀`-th coordinates gives `a = 1`, so every coordinate of `w` is fixed by the Galois group and hence
lies in `K`. The resulting `K`-vector maps to `x`.
-/

open OMA.S_mo_418349

namespace OMA.P_mo_418349

theorem final : ∀ (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (n : ℕ)
    (x : Projectivization L (Fin (n + 1) → L)),
    (∀ σ : L ≃ₐ[K] L, mapCoordinates σ.toRingHom x = x) →
    ∃ y : Projectivization K (Fin (n + 1) → K), mapCoordinates (algebraMap K L) y = x := by
  intro K L _ _ _ _ _ n x hx
  induction x using Projectivization.ind with
  | h v hv =>
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  set w : Fin (n + 1) → L := (v i₀)⁻¹ • v with hwdef
  have hw1 : w i₀ = 1 := by simp [hwdef, inv_mul_cancel₀ hi₀]
  have hw0 : w ≠ 0 := fun h => by
    have := congrFun h i₀
    rw [hw1] at this
    exact one_ne_zero this
  have hwv : Projectivization.mk L w hw0 = Projectivization.mk L v hv := by
    rw [Projectivization.mk_eq_mk_iff' L w v hw0 hv]
    exact ⟨(v i₀)⁻¹, rfl⟩
  rw [← hwv] at hx ⊢
  have hfix : ∀ (σ : L ≃ₐ[K] L) (i : Fin (n + 1)), σ (w i) = w i := by
    intro σ
    have h := hx σ
    have hσw : (fun i => σ (w i)) ≠ 0 := fun h0 => by
      have := congrFun h0 i₀
      simp only [hw1, map_one, Pi.zero_apply] at this
      exact one_ne_zero this
    have e : mapCoordinates σ.toRingHom (Projectivization.mk L w hw0) =
        Projectivization.mk L (fun i => σ (w i)) hσw := rfl
    rw [e, Projectivization.mk_eq_mk_iff' L _ _ hσw hw0] at h
    obtain ⟨a, ha⟩ := h
    have ha1 : a = 1 := by
      have := congrFun ha i₀
      simp only [Pi.smul_apply, smul_eq_mul, hw1, mul_one, map_one] at this
      exact this
    intro i
    have := congrFun ha i
    simp only [Pi.smul_apply, smul_eq_mul, ha1, one_mul] at this
    exact this.symm
  have hmem : ∀ i, ∃ u : K, algebraMap K L u = w i := fun i =>
    (IsGalois.mem_range_algebraMap_iff_fixed (w i)).2 (fun σ => hfix σ i)
  choose u hu using hmem
  have hu0 : u ≠ 0 := fun h => by
    have := hu i₀
    rw [h, Pi.zero_apply, map_zero, hw1] at this
    exact zero_ne_one this
  refine ⟨Projectivization.mk K u hu0, ?_⟩
  have e : mapCoordinates (algebraMap K L) (Projectivization.mk K u hu0) =
      Projectivization.mk L (fun i => algebraMap K L (u i)) (by
        intro h
        apply hw0
        funext i
        rw [← hu i]
        exact congrFun h i) := rfl
  rw [e]
  congr 1
  funext i
  exact hu i

end OMA.P_mo_418349

theorem OMA.solution : type_of% @OMA.S_mo_418349.main :=
  OMA.P_mo_418349.final
