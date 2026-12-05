import OMAStatements.S_mo_433281
open OMA.S_mo_433281
namespace OMAAux_S_mo_433281
def Aug : Type := ℚ
noncomputable instance : AddCommGroup Aug := inferInstanceAs (AddCommGroup ℚ)
noncomputable instance : Module ℚ Aug := inferInstanceAs (Module ℚ ℚ)
noncomputable instance augMod : Module (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ))) Aug :=
  Module.compHom ℚ (ExteriorAlgebra.algebraMapInv (R := ℚ) (M := ℕ →₀ ℚ)).toRingHom
instance : IsScalarTower ℚ (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ))) Aug := by
  refine ⟨fun c a x => ?_⟩
  show (ExteriorAlgebra.algebraMapInv (c • a)) * (show ℚ from x)
    = c * (ExteriorAlgebra.algebraMapInv a * (show ℚ from x))
  rw [map_smul, smul_eq_mul, mul_assoc]
theorem main_aux : ¬ (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) (M : Type) [AddCommGroup M] [Module k M]
    [Module (CliffordAlgebra Q) M] [IsScalarTower k (CliffordAlgebra Q) M],
    ∃ e : Module.Dual k M ≃ₗ[k] (M →ₗ[CliffordAlgebra Q] CliffordAlgebra Q),
      ∀ (g : CliffordAlgebra Q) (f : Module.Dual k M) (x : M),
        e (f.comp (Algebra.lsmul k k M (CliffordAlgebra.reverse g))) x =
          e f x * CliffordAlgebra.reverse g) := by
  intro h
  obtain ⟨e, -⟩ := h ℚ (ℕ →₀ ℚ) 0 Aug
  let one : Aug := (1 : ℚ)
  let idf : Module.Dual ℚ Aug := (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  have hidf : idf ≠ 0 := by
    intro hc
    have := LinearMap.congr_fun hc one
    exact one_ne_zero (α := ℚ) this
  set φ := e idf with hφ
  have hφ0 : φ ≠ 0 := fun hc => hidf (e.injective (by rw [← hφ, hc, map_zero]))
  set a := φ one with ha
  have ha0 : a ≠ 0 := by
    intro hc
    apply hφ0
    ext x
    have hx : x = (algebraMap ℚ (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ))) (show ℚ from x)) • one := by
      show (show ℚ from x) = ExteriorAlgebra.algebraMapInv (algebraMap ℚ
        (ExteriorAlgebra ℚ (ℕ →₀ ℚ)) (show ℚ from x)) * 1
      rw [AlgHom.commutes, mul_one]
      rfl
    rw [hx, map_smul, ← ha, hc, smul_zero, LinearMap.zero_apply]
  have hann : ∀ v : ℕ →₀ ℚ, CliffordAlgebra.ι (0 : QuadraticForm ℚ (ℕ →₀ ℚ)) v * a = 0 := by
    intro v
    have h0 : (CliffordAlgebra.ι (0 : QuadraticForm ℚ (ℕ →₀ ℚ)) v) • one = 0 := by
      show ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℚ v) * (1:ℚ) = 0
      have : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℚ v) = 0 := by
        simp [ExteriorAlgebra.algebraMapInv]
      rw [this, zero_mul]
    have := congrArg φ h0
    rwa [map_smul, map_zero] at this
  have key : ∀ x : CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ)), ∃ n : ℕ, ∀ m, n ≤ m →
      CliffordAlgebra.contractLeft (Finsupp.lapply m : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) x = 0 := by
    intro x
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => exact ⟨0, fun m _ => by rw [CliffordAlgebra.contractLeft_algebraMap]⟩
    | add x y hx hy =>
      obtain ⟨n1, h1⟩ := hx
      obtain ⟨n2, h2⟩ := hy
      refine ⟨max n1 n2, fun m hm => ?_⟩
      rw [map_add, h1 m (le_trans (le_max_left _ _) hm), h2 m (le_trans (le_max_right _ _) hm), add_zero]
    | ι_mul x v hx =>
      obtain ⟨n1, h1⟩ := hx
      refine ⟨max n1 (v.support.sup id + 1), fun m hm => ?_⟩
      have hv : v m = 0 := by
        by_contra hc
        have h3 : m ≤ v.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hc)
        have h4 := le_trans (le_max_right _ _) hm
        omega
      rw [CliffordAlgebra.contractLeft_ι_mul, h1 m (le_trans (le_max_left _ _) hm), mul_zero,
        sub_zero, Finsupp.lapply_apply, hv, zero_smul]
  obtain ⟨n, hn⟩ := key a
  have h1 := congrArg (CliffordAlgebra.contractLeft (Finsupp.lapply n : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ))
    (hann (Finsupp.single n 1))
  rw [CliffordAlgebra.contractLeft_ι_mul, hn n le_rfl, mul_zero, sub_zero, Finsupp.lapply_apply,
    Finsupp.single_eq_same, one_smul, map_zero] at h1
  exact ha0 h1
end OMAAux_S_mo_433281

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433281.main) := by exact @OMAAux_S_mo_433281.main_aux
