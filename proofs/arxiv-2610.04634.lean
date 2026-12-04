import OMAStatements.S_arxiv_2610_04634
import Mathlib

namespace OMA.X_arxiv_2610_04634

open OMA.S_arxiv_2610_04634

def sA : Equiv.Perm (ℤ × ℤ) where
  toFun q := (q.1 + 2 * q.2, q.2)
  invFun q := (q.1 - 2 * q.2, q.2)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

def sB : Equiv.Perm (ℤ × ℤ) where
  toFun q := (q.1, q.2 + (2 * q.1 + 1))
  invFun q := (q.1, q.2 - (2 * q.1 + 1))
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

theorem sB_zpow (M : ℤ) (q : ℤ × ℤ) : (sB ^ M) q = (q.1, q.2 + M * (2 * q.1 + 1)) := by
  induction M using Int.induction_on generalizing q with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp only [sB, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    ring
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    simp only [Equiv.Perm.inv_def, sB, Equiv.coe_fn_symm_mk, Prod.mk.injEq, true_and]
    ring

def ρ : FreeGroup Bool →* Equiv.Perm (ℤ × ℤ) := FreeGroup.lift fun i => if i then sB else sA

def XS (M : ℤ) : Bool → Set (ℤ × ℤ)
  | false => {q | (0 ≤ 2 * q.2 ∧ 2 * q.2 < 2 * q.1 + 1) ∨ (2 * q.1 + 1 < 2 * q.2 ∧ 2 * q.2 ≤ 0)}
  | true => {q | (0 < 2 * q.2 ∧ -(2 * q.2) < 2 * q.1 + 1 ∧ 2 * q.1 + 1 < 2 * q.2 ∧
        0 < M * (2 * q.1 + 1)) ∨
      (2 * q.2 < 0 ∧ 2 * q.2 < 2 * q.1 + 1 ∧ 2 * q.1 + 1 < -(2 * q.2) ∧ M * (2 * q.1 + 1) < 0)}

def YS (M : ℤ) : Bool → Set (ℤ × ℤ)
  | false => {q | (2 * q.2 < 0 ∧ -(2 * q.2) < 2 * q.1 + 1) ∨ (0 < 2 * q.2 ∧ 2 * q.1 + 1 < -(2 * q.2))}
  | true => {q | (0 < 2 * q.2 ∧ -(2 * q.2) < 2 * q.1 + 1 ∧ 2 * q.1 + 1 < 2 * q.2 ∧
        M * (2 * q.1 + 1) < 0) ∨
      (2 * q.2 < 0 ∧ 2 * q.2 < 2 * q.1 + 1 ∧ 2 * q.1 + 1 < -(2 * q.2) ∧ 0 < M * (2 * q.1 + 1))}

theorem w_facts (M k : ℤ) (hM : M ≠ 0) :
    (0 ≤ k ∧ 2 * k + 1 ≤ M * (2 * k + 1)) ∨ (k < 0 ∧ M * (2 * k + 1) ≤ 2 * k + 1) ∨
    (0 ≤ k ∧ M * (2 * k + 1) ≤ -(2 * k + 1)) ∨ (k < 0 ∧ -(2 * k + 1) ≤ M * (2 * k + 1)) := by
  rcases lt_or_gt_of_ne hM with h1 | h1 <;> rcases lt_or_ge k 0 with h2 | h2
  · right; right; right; exact ⟨h2, by nlinarith⟩
  · right; right; left; exact ⟨h2, by nlinarith⟩
  · right; left; exact ⟨h2, by nlinarith⟩
  · left; exact ⟨h2, by nlinarith⟩

theorem psi_injective (M : ℤ) (hM : M ≠ 0) :
    Function.Injective (FreeGroup.lift fun i : Bool => if i then h ^ M else x) := by
  let _ : MulAction (FreeGroup Bool) (ℤ × ℤ) := MulAction.compHom (ℤ × ℤ) ρ
  have hsm : ∀ (g : FreeGroup Bool) (q : ℤ × ℤ), g • q = ρ g q := fun _ _ => rfl
  have hx : ρ x = sA := by simp [ρ, x]
  have hh : ρ (h ^ M) = sB ^ M := by simp [ρ, h]
  have hhi : ρ ((h ^ M)⁻¹) = sB ^ (-M) := by rw [map_inv, hh, zpow_neg]
  have hxi : ∀ q : ℤ × ℤ, ρ x⁻¹ q = (q.1 - 2 * q.2, q.2) := by
    intro q; rw [map_inv, hx]; rfl
  have wf := fun k => w_facts M k hM
  apply FreeGroup.injective_lift_of_ping_pong _ (XS M) (YS M)
  · intro i
    cases i
    · exact ⟨(0, 0), by simp [XS]⟩
    · rcases lt_or_gt_of_ne hM with hM' | hM'
      · exact ⟨(0, -1), by simp [XS]; omega⟩
      · exact ⟨(0, 1), by simp [XS]; omega⟩
  · intro i j hij
    cases i <;> cases j <;> simp at hij <;>
      exact Set.disjoint_left.mpr fun q h1 h2 => by simp only [XS, Set.mem_setOf_eq] at h1 h2; omega
  · intro i j hij
    cases i <;> cases j <;> simp at hij <;>
      exact Set.disjoint_left.mpr fun q h1 h2 => by simp only [YS, Set.mem_setOf_eq] at h1 h2; omega
  · intro i j
    cases i <;> cases j <;>
      exact Set.disjoint_left.mpr fun q h1 h2 => by
        simp only [XS, YS, Set.mem_setOf_eq] at h1 h2; omega
  · intro i
    rintro _ ⟨q, hq, rfl⟩
    cases i
    · simp only [Bool.false_eq_true, if_false] at hq ⊢
      rw [hsm, hx]
      simp only [YS, XS, Set.mem_compl_iff, Set.mem_setOf_eq] at hq ⊢
      show (0 ≤ 2 * q.2 ∧ 2 * q.2 < 2 * (q.1 + 2 * q.2) + 1) ∨
        (2 * (q.1 + 2 * q.2) + 1 < 2 * q.2 ∧ 2 * q.2 ≤ 0)
      omega
    · simp only [if_true] at hq ⊢
      rw [hsm, hh, sB_zpow]
      simp only [YS, XS, Set.mem_compl_iff, Set.mem_setOf_eq] at hq ⊢
      have wq := wf q.1
      generalize M * (2 * q.1 + 1) = w at *
      rcases wq with wq | wq | wq | wq <;> omega
  · intro i
    rintro _ ⟨q, hq, rfl⟩
    cases i
    · simp only [Pi.inv_apply, Bool.false_eq_true, if_false] at hq ⊢
      rw [hsm, hxi]
      simp only [YS, XS, Set.mem_compl_iff, Set.mem_setOf_eq] at hq ⊢
      omega
    · simp only [Pi.inv_apply, if_true] at hq ⊢
      rw [hsm, hhi, sB_zpow]
      simp only [YS, XS, Set.mem_compl_iff, Set.mem_setOf_eq] at hq ⊢
      have wq := wf q.1
      have e : -M * (2 * q.1 + 1) = -(M * (2 * q.1 + 1)) := by ring
      rw [e]
      generalize M * (2 * q.1 + 1) = w at *
      rcases wq with wq | wq | wq | wq <;> omega

theorem comm_ne_one : h * x⁻¹ * h⁻¹ * x ≠ 1 := by
  intro H
  have := congrArg (FreeGroup.lift fun i : Bool =>
    if i then (Equiv.swap (0 : Fin 3) 1) else Equiv.swap (1 : Fin 3) 2) H
  have h2 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) this
  simp [h, x] at h2
  revert h2
  decide

end OMA.X_arxiv_2610_04634

open OMA.S_arxiv_2610_04634 OMA.X_arxiv_2610_04634 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04634.main := by
  intro p N hN
  have hψ := psi_injective (-N) (neg_ne_zero.mpr hN)
  -- lowerEnd factors through an automorphism
  have hlow : lowerEnd p N = (FreeGroup.lift fun i : Bool => if i then h ^ (-N) else x).comp
      (FreeGroup.lift fun i : Bool => if i then h * x ^ (-p) else x) := by
    apply FreeGroup.ext_hom
    intro i; cases i <;> simp [lowerEnd]
  have hα : Function.Injective
      (FreeGroup.lift fun i : Bool => if i then h * x ^ (-p) else x) := by
    have hinv : (FreeGroup.lift fun i : Bool => if i then h * x ^ p else x).comp
        (FreeGroup.lift fun i : Bool => if i then h * x ^ (-p) else x) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i; cases i <;> simp
    exact Function.LeftInverse.injective
      (g := FreeGroup.lift fun i : Bool => if i then h * x ^ p else x)
      (fun a => by rw [← MonoidHom.comp_apply, hinv, MonoidHom.id_apply])
  have hup : upperEnd N = (FreeGroup.lift fun i : Bool => if i then h else h * x).comp
      (FreeGroup.lift fun i : Bool => if i then h ^ (-N) else x) := by
    apply FreeGroup.ext_hom
    intro i; cases i <;> simp [upperEnd]
  have hγ : Function.Injective (FreeGroup.lift fun i : Bool => if i then h else h * x) := by
    have hinv : (FreeGroup.lift fun i : Bool => if i then h else h⁻¹ * x).comp
        (FreeGroup.lift fun i : Bool => if i then h else h * x) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i; cases i <;> simp
    exact Function.LeftInverse.injective
      (g := FreeGroup.lift fun i : Bool => if i then h else h⁻¹ * x)
      (fun a => by rw [← MonoidHom.comp_apply, hinv, MonoidHom.id_apply])
  have hupi : Function.Injective (upperEnd N) := by
    rw [hup, MonoidHom.coe_comp]; exact hγ.comp hψ
  have hu : upperEnd N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x := by
    simp [upperEnd]; group
  refine ⟨?_, hupi, ?_, hu, ?_⟩
  · rw [hlow, MonoidHom.coe_comp]; exact hψ.comp hα
  · simp [lowerEnd]; group
  · intro n hn
    have hne : h ^ (-N) * x⁻¹ * h ^ N * x ≠ 1 := by
      rw [← hu]; intro H
      exact comm_ne_one (hupi (H.trans (map_one _).symm))
    exact (IsMulTorsionFree.zpow_eq_one_iff_right hne).mp hn
