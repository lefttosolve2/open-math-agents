import OMAStatements.S_mo_332593
import Mathlib

/-!
The kernel of `π` is exactly the center of `L` (the center of a simple algebra is trivial), so every
derivation `D` of `L` preserves it and induces a derivation of `g` (via a linear section `σ`).
That one is `ad (π x)`, so `D - ad x` maps `L` into the center; it then kills brackets, and since
`L` is perfect it vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332593.main := by
  intro K L g _ _ _ _ _ π hπ hker hsimple hperf hinner D
  have hZ : ∀ z : L, π z = 0 → ∀ x : L, ⁅x, z⁆ = 0 := by
    intro z hz
    have hz' : z ∈ π.ker := LieHom.mem_ker.mpr hz
    exact (LieModule.mem_maxTrivSubmodule K L L z).mp (hker hz')
  have hZ' : ∀ z : L, (∀ x : L, ⁅x, z⁆ = 0) → π z = 0 := by
    intro z hz
    have hc : π z ∈ LieAlgebra.center K g :=
      (LieModule.mem_maxTrivSubmodule K g g (π z)).mpr (fun y => by
        obtain ⟨x, rfl⟩ := hπ y
        rw [← LieHom.map_lie, hz x, map_zero])
    rw [LieAlgebra.center_eq_bot K g, LieSubmodule.mem_bot] at hc
    exact hc
  have hD : ∀ z : L, π z = 0 → π (D z) = 0 := by
    intro z hz
    apply hZ'
    intro x
    have h1 := D.apply_lie_eq_sub x z
    rw [hZ z hz x, map_zero, ← lie_skew z (D x), hZ z hz (D x), neg_zero, sub_zero] at h1
    exact h1.symm
  obtain ⟨σ, hσ0⟩ := LinearMap.exists_rightInverse_of_surjective (π : L →ₗ[K] g)
    (LinearMap.range_eq_top.mpr hπ)
  have hσ : ∀ y, π (σ y) = y := fun y => LinearMap.congr_fun hσ0 y
  have hbar : ∀ a : L, π (D a) = π (D (σ (π a))) := by
    intro a
    have h := hD (a - σ (π a)) (by rw [map_sub, hσ, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h
  let Dbar : LieDerivation K g g :=
    { toLinearMap := (π : L →ₗ[K] g) ∘ₗ (D : L →ₗ[K] L) ∘ₗ σ
      leibniz' := fun y1 y2 => by
        show π (D (σ ⁅y1, y2⁆)) = ⁅y1, π (D (σ y2))⁆ - ⁅y2, π (D (σ y1))⁆
        have h1 : π (D (σ ⁅y1, y2⁆)) = π (D ⁅σ y1, σ y2⁆) := by
          rw [hbar ⁅σ y1, σ y2⁆, LieHom.map_lie, hσ, hσ]
        rw [h1, D.apply_lie_eq_sub, map_sub, LieHom.map_lie, LieHom.map_lie, hσ, hσ] }
  have hadg : ∀ a b : g, LieDerivation.ad K g a b = ⁅a, b⁆ := fun a b => by simp
  have hadL : ∀ a b : L, LieDerivation.ad K L a b = ⁅a, b⁆ := fun a b => by simp
  obtain ⟨x0, hx0⟩ := hinner Dbar
  obtain ⟨x, rfl⟩ := hπ x0
  have hx0' : ∀ y : g, ⁅π x, y⁆ = π (D (σ y)) := by
    intro y
    have h := DFunLike.congr_fun hx0 y
    rw [hadg] at h
    exact h
  have hπE : ∀ a, π (D a - ⁅x, a⁆) = 0 := by
    intro a
    rw [map_sub, hbar a, ← hx0' (π a), LieHom.map_lie, sub_self]
  have hE' : ∀ a b : L, ⁅b, D a - ⁅x, a⁆⁆ = 0 := fun a b => hZ _ (hπE a) b
  have hall : ∀ a : L, D a - ⁅x, a⁆ = 0 := by
    intro a
    have ha : a ∈ (⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ : LieIdeal K L) := by
      rw [hperf]; exact LieSubmodule.mem_top a
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, -, c, -, rfl⟩ := hy
      have h1 : ⁅b, D c⁆ = ⁅b, ⁅x, c⁆⁆ := by
        have := hE' c b
        rwa [lie_sub, sub_eq_zero] at this
      have h2 : ⁅c, D b⁆ = ⁅c, ⁅x, b⁆⁆ := by
        have := hE' b c
        rwa [lie_sub, sub_eq_zero] at this
      rw [D.apply_lie_eq_sub, leibniz_lie x b c, ← lie_skew ⁅x, b⁆ c, h1, h2]
      abel
    | zero => rw [map_zero, lie_zero, sub_zero]
    | add y z _ _ hy hz => rw [map_add, lie_add, add_sub_add_comm, hy, hz, add_zero]
    | smul t y _ hy => rw [map_smul, lie_smul, ← smul_sub, hy, smul_zero]
  refine ⟨x, LieDerivation.ext fun a => ?_⟩
  rw [hadL]
  exact (sub_eq_zero.mp (hall a)).symm
