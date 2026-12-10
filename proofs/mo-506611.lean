import OMAStatements.S_mo_506611
import Mathlib

-- Problem: mo-506611
-- Upstream: https://mathoverflow.net/questions/506611
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_506611
open OMA.S_mo_506611

theorem central {K A : Type} [Field K] [Ring A] [Algebra K A]
    (f : A →ₗ[K] K) (a : A) :
    leftActBilin a (comul f) = rightActBilin (comul f) a := by
  ext x y
  change f ((x * a) * y) = f (x * (a * y))
  rw [mul_assoc]

section
variable {K : Type} [Field K]

theorem re_mul (x y : DualNum K) : (x * y).re = x.re * y.re := rfl
theorem eps_mul (x y : DualNum K) :
    (x * y).eps = x.re * y.eps + x.eps * y.re := rfl
theorem re_one : (1 : DualNum K).re = 1 := rfl
theorem eps_one : (1 : DualNum K).eps = 0 := rfl

theorem phi_eval (c : BarMid K) (x y : DualNum K) :
    phiDualNum c x y =
      (c 1 1 0 - c 0 1 1) * x.re * y.re +
        c 1 1 1 * (x.re * y.eps - x.eps * y.re) := by
  simp [phiDualNum, phiTermLin, dualBasisLin, epsPow, re_mul, eps_mul]
  ring

theorem ker_iff (c : BarMid K) :
    phiDualNum c = 0 ↔ c 1 1 0 = c 0 1 1 ∧ c 1 1 1 = 0 := by
  constructor
  · intro h
    have h0 := LinearMap.congr_fun (LinearMap.congr_fun h (⟨1, 0⟩ : DualNum K))
      (⟨1, 0⟩ : DualNum K)
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun h (⟨1, 0⟩ : DualNum K))
      (⟨0, 1⟩ : DualNum K)
    simp [phi_eval] at h0 h1
    exact ⟨sub_eq_zero.mp h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext x y
    simp [phi_eval, h0, h1]

theorem phi_left (a : DualNum K) (c : BarMid K) :
    phiDualNum (leftActBar a c) = leftActBilin a (phiDualNum c) := by
  ext x y
  change phiDualNum (leftActBar a c) x y = phiDualNum c (x * a) y
  simp [phi_eval, leftActBar, re_mul, eps_mul]
  ring

theorem phi_right (a : DualNum K) (c : BarMid K) :
    phiDualNum (rightActBar c a) = rightActBilin (phiDualNum c) a := by
  ext x y
  change phiDualNum (rightActBar c a) x y = phiDualNum c x (a * y)
  simp [phi_eval, rightActBar, re_mul, eps_mul]
  ring

end
end OMA.Aux_mo_506611

namespace OMA.Aux_mo_506611
open OMA.S_mo_506611

theorem general {K A M : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (φ : M →+ (A →ₗ[K] A →ₗ[K] K))
    (hL : ∀ (a : A) (m : M), φ (a • m) = leftActBilin a (φ m))
    (hR : ∀ (a : A) (m : M), φ (MulOpposite.op a • m) = rightActBilin (φ m) a)
    (f : A →ₗ[K] K) (ω : M) (hω : φ ω = comul f) :
      (∀ a : A, φ (a • ω - MulOpposite.op a • ω) = 0) ∧
      (∀ a b : A,
        (a * b) • ω - MulOpposite.op (a * b) • ω =
          a • (b • ω - MulOpposite.op b • ω) +
            MulOpposite.op b • (a • ω - MulOpposite.op a • ω)) ∧
      ((∃ η : M, φ η = 0 ∧
          ∀ a : A, a • ω - MulOpposite.op a • ω = a • η - MulOpposite.op a • η) ↔
       (∃ ω' : M, φ ω' = comul f ∧ ∀ a : A, a • ω' = MulOpposite.op a • ω')) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [map_sub, hL, hR, hω, central, sub_self]
  · intro a b
    simp only [mul_smul, MulOpposite.op_mul, smul_sub]
    rw [smul_comm a (MulOpposite.op b) ω]
    abel
  · constructor
    · rintro ⟨η, hη, h⟩
      refine ⟨ω - η, ?_, ?_⟩
      · rw [map_sub, hω, hη]
        ext x y
        simp
      · intro a
        rw [smul_sub, smul_sub, sub_eq_sub_iff_add_eq_add]
        simpa only [add_comm] using sub_eq_sub_iff_add_eq_add.mp (h a)
    · rintro ⟨ω', hω', h⟩
      refine ⟨ω - ω', by rw [map_sub, hω, hω', sub_self], ?_⟩
      intro a
      rw [smul_sub, smul_sub, h a]
      abel

section
variable {K : Type} [Field K]

theorem tau_closed (c : BarMid K) (h : InTauSub c) :
    phiDualNum c = 0 ∧
      ∀ a : DualNum K, InTauSub (leftActBar a c) ∧ InTauSub (rightActBar c a) := by
  rcases h with ⟨h000, h001, h100, h101, h111, heq⟩
  refine ⟨(ker_iff c).2 ⟨heq, h111⟩, ?_⟩
  intro a
  simp [InTauSub, leftActBar, rightActBar, h000, h001, h100, h101, h111, heq]

theorem inj_closed (c : BarMid K) (h : InInjSub c) :
    phiDualNum c = 0 ∧
      ∀ a : DualNum K, InInjSub (leftActBar a c) ∧ InInjSub (rightActBar c a) := by
  rcases h with ⟨h010, h011, h110, h111⟩
  refine ⟨(ker_iff c).2 ⟨h110.trans h011.symm, h111⟩, ?_⟩
  intro a
  simp [InInjSub, leftActBar, rightActBar, h010, h011, h110, h111]

theorem intersection (c : BarMid K) (h : InTauSub c) (h' : InInjSub c) : c = 0 := by
  rcases h with ⟨h000, h001, h100, h101, _, _⟩
  rcases h' with ⟨h010, h011, h110, h111⟩
  funext i j l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first | exact h000 | exact h001 | exact h010 | exact h011 |
      exact h100 | exact h101 | exact h110 | exact h111

theorem decomp (c : BarMid K) (h : phiDualNum c = 0) :
    ∃ cτ cI : BarMid K, InTauSub cτ ∧ InInjSub cI ∧ c = cτ + cI := by
  rcases (ker_iff c).1 h with ⟨heq, h111⟩
  refine ⟨fun i j l => if j = 1 then c i j l else 0,
    fun i j l => if j = 1 then 0 else c i j l, ?_, ?_, ?_⟩
  · simp [InTauSub, heq, h111]
  · simp [InInjSub]
  · funext i j l
    fin_cases j <;> simp

theorem tau_injective : Function.Injective (tauMap (K := K)) := by
  intro x y h
  have hr := congrFun (congrFun (congrFun h 1) 1) 0
  have he := congrFun (congrFun (congrFun h 0) 1) 0
  simp [tauMap] at hr he
  cases x
  cases y
  congr

theorem tau_mem (x : DualNum K) : InTauSub (tauMap x) := by
  simp [InTauSub, tauMap]

theorem tau_surj (c : BarMid K) (h : InTauSub c) :
    ∃ x : DualNum K, tauMap x = c := by
  rcases h with ⟨h000, h001, h100, h101, h111, heq⟩
  refine ⟨⟨c 0 1 1, c 0 1 0⟩, ?_⟩
  funext i j l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [tauMap, h000, h001, h100, h101, h111, heq]

theorem tau_actions (a x : DualNum K) :
    tauMap (a * x) = leftActBar a (tauMap x) ∧
      tauMap (x * a) = rightActBar (tauMap x) a := by
  constructor <;> funext i j l <;>
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [tauMap, leftActBar, rightActBar, re_mul, eps_mul] <;> ring

theorem omega_phi : phiDualNum (omegaDualNum (K := K)) = comul (f0DualNum (K := K)) := by
  ext x y
  rw [phi_eval]
  change (omegaDualNum 1 1 0 - omegaDualNum 0 1 1) * x.re * y.re +
    omegaDualNum 1 1 1 * (x.re * y.eps - x.eps * y.re) = (x * y).re
  simp [omegaDualNum, re_mul]

theorem omega_delta (a : DualNum K) :
    InTauSub (leftActBar a (omegaDualNum (K := K)) - rightActBar (omegaDualNum (K := K)) a) := by
  simp [InTauSub, leftActBar, rightActBar, omegaDualNum]

theorem omega_delta_ne :
    leftActBar (⟨0, 1⟩ : DualNum K) (omegaDualNum (K := K)) -
      rightActBar (omegaDualNum (K := K)) ⟨0, 1⟩ ≠ 0 := by
  intro h
  have hh := congrFun (congrFun (congrFun h 0) 1) 0
  simp [leftActBar, rightActBar, omegaDualNum] at hh

theorem omega_noninner :
    ¬ ∃ η : BarMid K, phiDualNum η = 0 ∧
      ∀ a : DualNum K,
        leftActBar a (omegaDualNum (K := K)) - rightActBar (omegaDualNum (K := K)) a =
          leftActBar a η - rightActBar η a := by
  rintro ⟨η, hη, h⟩
  have heq := ((ker_iff η).1 hη).1
  have hh := congrFun (congrFun (congrFun (h ⟨0, 1⟩) 0) 1) 0
  simp [leftActBar, rightActBar, omegaDualNum, heq] at hh

end
end OMA.Aux_mo_506611

open OMA.S_mo_506611 OMA.Aux_mo_506611 in
theorem OMA.solution : type_of% @OMA.S_mo_506611.main := by
  refine ⟨@central, @general, ?_⟩
  intro K _
  refine ⟨fun a c => ⟨phi_left a c, phi_right a c⟩,
    fun c => ⟨tau_closed c, inj_closed c, intersection c, decomp c⟩,
    ⟨tau_injective, tau_mem, tau_surj, tau_actions⟩, ?_⟩
  exact ⟨one_ne_zero, rfl, omega_phi, omega_delta, omega_delta_ne, omega_noninner⟩
