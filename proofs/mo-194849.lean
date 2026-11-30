import OMAStatements.S_mo_194849
import Mathlib

open OMA.S_mo_194849

theorem OMA.solution : type_of% @OMA.S_mo_194849.main := by
  classical
  have hmul : ∀ g h : Multiplicative (ℝ × ℝ),
      rho (g * h) = (rho g).comp (rho h) := by
    intro g h
    ext v i
    fin_cases i <;> simp [rho, rhoFun] <;> ring
  have hid : rho (1 : Multiplicative (ℝ × ℝ)) = LinearMap.id := by
    ext v i
    fin_cases i <;> simp [rho, rhoFun]
  have hmem (v : V) : v ∈ invariants rho ↔ v 1 = 0 ∧ v 2 = 0 := by
    constructor
    · intro hv
      have hv' : ∀ g : Multiplicative (ℝ × ℝ),
          v ∈ LinearMap.ker (rho g - LinearMap.id) := by
        simpa [invariants] using hv
      have h₁ := LinearMap.mem_ker.mp
        (hv' (Multiplicative.ofAdd (1, 0)))
      have h₂ := LinearMap.mem_ker.mp
        (hv' (Multiplicative.ofAdd (0, 1)))
      have h₁' := congrFun h₁ 0
      have h₂' := congrFun h₂ 0
      constructor
      · simpa [rho, rhoFun] using h₁'
      · simpa [rho, rhoFun] using h₂'
    · rintro ⟨h₁, h₂⟩
      have hv' : ∀ g : Multiplicative (ℝ × ℝ),
          v ∈ LinearMap.ker (rho g - LinearMap.id) := by
        intro g
        refine LinearMap.mem_ker.mpr ?_
        ext i
        fin_cases i <;> simp [rho, rhoFun, h₁, h₂]
      simpa [invariants] using hv'
  have hdual (φ : Module.Dual ℝ V) :
      φ ∈ dualInvariants rho ↔ φ ![1, 0, 0] = 0 := by
    constructor
    · intro hφ
      have hφ' : ∀ g : Multiplicative (ℝ × ℝ),
          φ ∈ LinearMap.ker (dualMap (rho g⁻¹) - LinearMap.id) := by
        simpa [dualInvariants] using hφ
      have hk := LinearMap.mem_ker.mp
        (hφ' (Multiplicative.ofAdd (1, 0)))
      have he := congrArg
        (fun ψ : Module.Dual ℝ V => ψ ![0, 1, 0]) hk
      change φ (rho ((Multiplicative.ofAdd (1, 0) :
        Multiplicative (ℝ × ℝ))⁻¹) ![0, 1, 0]) -
        φ ![0, 1, 0] = 0 at he
      have hr : rho ((Multiplicative.ofAdd (1, 0) :
          Multiplicative (ℝ × ℝ))⁻¹) ![0, 1, 0] =
          -![1, 0, 0] + ![0, 1, 0] := by
        ext i
        fin_cases i <;> simp [rho, rhoFun] <;> ring
      rw [hr, map_add, map_neg] at he
      simpa using he
    · intro hφ
      have hφ' : ∀ g : Multiplicative (ℝ × ℝ),
          φ ∈ LinearMap.ker (dualMap (rho g⁻¹) - LinearMap.id) := by
        intro g
        refine LinearMap.mem_ker.mpr ?_
        apply LinearMap.ext
        intro v
        change φ (rho (g⁻¹) v) - φ v = 0
        have hr : rho (g⁻¹) v - v =
            ((Multiplicative.toAdd (g⁻¹)).1 * v 1 +
              (Multiplicative.toAdd (g⁻¹)).2 * v 2) • ![1, 0, 0] := by
          ext i
          fin_cases i <;> simp [rho, rhoFun] <;> ring
        rw [← map_sub, hr, map_smul, hφ, smul_zero]
      simpa [dualInvariants] using hφ'
  let toInv : ℝ →ₗ[ℝ] ↥(invariants rho) :=
    { toFun := fun a =>
        ⟨![a, 0, 0], (hmem _).mpr ⟨rfl, rfl⟩⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c a
        apply Subtype.ext
        ext i
        fin_cases i <;> simp }
  have htoInv : Function.Bijective toInv := by
    constructor
    · intro a b hab
      have h := congrArg
        (fun w : ↥(invariants rho) => (w : V) 0) hab
      simpa [toInv] using h
    · intro v
      have hv := (hmem (v : V)).mp v.property
      refine ⟨(v : V) 0, ?_⟩
      apply Subtype.ext
      ext i
      fin_cases i
      · simp [toInv]
      · simp [toInv, hv.1]
      · simp [toInv, hv.2]
  have hfinInv : Module.finrank ℝ ↥(invariants rho) = 1 := by
    have h := (LinearEquiv.ofBijective toInv htoInv).finrank_eq
    simpa using h.symm
  let toDualInv : ℝ × ℝ →ₗ[ℝ] ↥(dualInvariants rho) :=
    { toFun := fun yz =>
        ⟨({ toFun := fun v => yz.1 * v 1 + yz.2 * v 2
            map_add' := by
              intro v w
              simp only [Pi.add_apply]
              ring
            map_smul' := by
              intro c v
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              ring } : Module.Dual ℝ V),
          (hdual _).mpr (by simp)⟩
      map_add' := by
        intro yz zw
        apply Subtype.ext
        ext v
        simp <;> ring
      map_smul' := by
        intro c yz
        apply Subtype.ext
        ext v
        simp [smul_eq_mul] <;> ring }
  have htoDualInv : Function.Bijective toDualInv := by
    constructor
    · intro yz zw h
      have h₁ := congrArg
        (fun w : ↥(dualInvariants rho) =>
          (w : Module.Dual ℝ V) ![0, 1, 0]) h
      have h₂ := congrArg
        (fun w : ↥(dualInvariants rho) =>
          (w : Module.Dual ℝ V) ![0, 0, 1]) h
      apply Prod.ext
      · simpa [toDualInv] using h₁
      · simpa [toDualInv] using h₂
    · intro φ
      have hφ := (hdual (φ : Module.Dual ℝ V)).mp φ.property
      refine ⟨((φ : Module.Dual ℝ V) ![0, 1, 0],
        (φ : Module.Dual ℝ V) ![0, 0, 1]), ?_⟩
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] +
          v 2 • ![0, 0, 1] := by
        ext i
        fin_cases i <;> simp
      change (φ : Module.Dual ℝ V) ![0, 1, 0] * v 1 +
        (φ : Module.Dual ℝ V) ![0, 0, 1] * v 2 =
        (φ : Module.Dual ℝ V) v
      conv_rhs => rw [hv]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hφ]
      simp only [smul_eq_mul, mul_zero, zero_add]
      ring
  have hfinDual : Module.finrank ℝ ↥(dualInvariants rho) = 2 := by
    have h := (LinearEquiv.ofBijective toDualInv htoDualInv).finrank_eq
    simpa using h.symm
  refine ⟨hmul, hid, ?_⟩
  rw [hfinInv, hfinDual]
  norm_num
