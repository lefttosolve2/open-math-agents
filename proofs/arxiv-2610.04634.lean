import OMAStatements.S_arxiv_2610_04634
import Mathlib

-- Proof against a statement another account has sent (pull request 150780); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_04634.main)`.

namespace OMA.S_arxiv_2610_04634
open FreeGroup

theorem pow_mem (w : Bool × Bool) : ∀ m : ℕ, ∀ g : FreeGroup Bool, g ∉ startsWith (w.1, !w.2) →
    (mk [w]) ^ (m + 1) * g ∈ startsWith w := by
  have hd : Disjoint (startsWith w) (startsWith (w.1, !w.2)) := by
    rw [startsWith.disjoint_iff_ne]
    obtain ⟨a, b⟩ := w
    cases b <;> simp
  intro m
  induction m with
  | zero =>
    intro g hg
    rw [zero_add, pow_one]
    exact startsWith_mk_mul g hg
  | succ m ih =>
    intro g hg
    rw [pow_succ', mul_assoc]
    exact startsWith_mk_mul _ (hd.notMem_of_mem_left (ih g hg))

theorem pp (b : Bool) (m : ℕ) :
    Function.Injective (FreeGroup.lift (fun i : Bool =>
      if i then (mk [(true, b)]) ^ (m + 1) else mk [(false, true)])) := by
  apply FreeGroup.injective_lift_of_ping_pong (α := FreeGroup Bool)
    (X := fun i => if i then startsWith (true, b) else startsWith (false, true))
    (Y := fun i => if i then startsWith (true, !b) else startsWith (false, false))
  · intro i
    cases i
    · exact ⟨mk [(false, true)], by simp [startsWith]⟩
    · exact ⟨mk [(true, b)], by simp [startsWith]⟩
  · intro i j hij
    cases i <;> cases j <;> simp_all [Function.onFun]
  · intro i j hij
    cases i <;> cases j <;> simp_all [Function.onFun]
  · intro i j
    cases i <;> cases j <;> cases b <;> simp
  · intro i
    cases i
    · rintro _ ⟨g, hg, rfl⟩
      exact startsWith_mk_mul g hg
    · rintro _ ⟨g, hg, rfl⟩
      exact pow_mem (true, b) m g hg
  · intro i
    cases i
    · rintro _ ⟨g, hg, rfl⟩
      have e : (mk [(false, true)])⁻¹ = mk [(false, false)] := by
        rw [inv_mk]
        rfl
      simp only [Pi.inv_apply, Bool.false_eq_true, ↓reduceIte, e]
      exact startsWith_mk_mul g hg
    · rintro _ ⟨g, hg, rfl⟩
      have e : ((mk [(true, b)]) ^ (m + 1))⁻¹ = (mk [(true, !b)]) ^ (m + 1) := by
        rw [← inv_pow, inv_mk]
        rfl
      simp only [Pi.inv_apply, ↓reduceIte, e]
      apply pow_mem (true, !b) m g
      simpa using hg

theorem psi_inj (M : ℤ) (hM : M ≠ 0) :
    Function.Injective (FreeGroup.lift (fun i : Bool => if i then h ^ M else x)) := by
  rcases Int.eq_nat_or_neg M with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e : (fun i : Bool => if i then h ^ ((m + 1 : ℕ) : ℤ) else x) =
        (fun i : Bool => if i then (mk [(true, true)]) ^ (m + 1) else mk [(false, true)]) := by
      funext i
      cases i
      · rfl
      · simp only [↓reduceIte, zpow_natCast]
        rfl
    rw [e]
    exact pp true m
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e : (fun i : Bool => if i then h ^ (-((m + 1 : ℕ) : ℤ)) else x) =
        (fun i : Bool => if i then (mk [(true, false)]) ^ (m + 1) else mk [(false, true)]) := by
      funext i
      cases i
      · rfl
      · simp only [↓reduceIte, zpow_neg, zpow_natCast]
        rw [← inv_pow]
        congr 1
    rw [e]
    exact pp false m

theorem lower_eq (p N : ℤ) : lowerEnd p N =
    (FreeGroup.lift (fun i : Bool => if i then h ^ (-N) else x)).comp
      (FreeGroup.lift (fun i : Bool => if i then h * x ^ (-p) else x)) := by
  apply FreeGroup.ext_hom
  intro i
  cases i <;> simp only [lowerEnd, MonoidHom.comp_apply, FreeGroup.lift_apply_of, _root_.map_mul, _root_.map_zpow, _root_.map_inv, Bool.false_eq_true, ↓reduceIte, MonoidHom.id_apply]

theorem alpha_inj (p : ℤ) :
    Function.Injective (FreeGroup.lift (fun i : Bool => if i then h * x ^ (-p) else x)) := by
  have hl : (FreeGroup.lift (fun i : Bool => if i then h * x ^ p else x)).comp
      (FreeGroup.lift (fun i : Bool => if i then h * x ^ (-p) else x)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, _root_.map_mul, _root_.map_zpow, _root_.map_inv, Bool.false_eq_true, ↓reduceIte, MonoidHom.id_apply] <;> group
  intro a b hab
  have h2 := DFunLike.congr_fun hl a
  have h3 := DFunLike.congr_fun hl b
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h2 h3
  rw [← h2, ← h3, hab]

theorem upper_eq (N : ℤ) : upperEnd N =
    (FreeGroup.lift (fun i : Bool => if i then h else h * x)).comp
      (FreeGroup.lift (fun i : Bool => if i then h ^ (-N) else x)) := by
  apply FreeGroup.ext_hom
  intro i
  cases i <;> simp only [upperEnd, MonoidHom.comp_apply, FreeGroup.lift_apply_of, _root_.map_mul, _root_.map_zpow, _root_.map_inv, Bool.false_eq_true, ↓reduceIte, MonoidHom.id_apply]

theorem gamma_inj :
    Function.Injective (FreeGroup.lift (fun i : Bool => if i then h else h * x)) := by
  have hl : (FreeGroup.lift (fun i : Bool => if i then h else h⁻¹ * x)).comp
      (FreeGroup.lift (fun i : Bool => if i then h else h * x)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, _root_.map_mul, _root_.map_zpow, _root_.map_inv, Bool.false_eq_true, ↓reduceIte, MonoidHom.id_apply] <;> group
  intro a b hab
  have h2 := DFunLike.congr_fun hl a
  have h3 := DFunLike.congr_fun hl b
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h2 h3
  rw [← h2, ← h3, hab]

theorem comm_ne : h⁻¹ * x⁻¹ * h * x ≠ 1 := by decide

theorem sol : ∀ (p N : ℤ), N ≠ 0 →
    Function.Injective (lowerEnd p N) ∧ Function.Injective (upperEnd N) ∧
    lowerEnd p N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x ∧
    upperEnd N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x ∧
    ∀ n : ℤ, (h ^ (-N) * x⁻¹ * h ^ N * x) ^ n = 1 → n = 0 := by
  intro p N hN
  have hpsi := psi_inj (-N) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lower_eq]
    exact hpsi.comp (alpha_inj p)
  · rw [upper_eq]
    exact gamma_inj.comp hpsi
  · simp [lowerEnd]
    group
  · simp [upperEnd]
    group
  · intro n hn
    have hc : h ^ (-N) * x⁻¹ * h ^ N * x ≠ 1 := by
      have hpsiN := psi_inj N hN
      intro h1
      apply comm_ne
      apply hpsiN
      rw [_root_.map_one, _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← h1]
      group
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast] at hn
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      · exact absurd ((pow_eq_one_iff_left (by omega)).1 hn) hc
    · rw [zpow_neg, zpow_natCast, inv_eq_one] at hn
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      · exact absurd ((pow_eq_one_iff_left (by omega)).1 hn) hc

end OMA.S_arxiv_2610_04634

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04634.main := OMA.S_arxiv_2610_04634.sol
