import OMAStatements.S_mo_373547
import Mathlib

/-!
# An unbounded family of descended holomorphic one-forms

Use the integer automorphism of the square of an elliptic curve with
matrix ((2,1),(1,1)). Its expanding left eigenvector gives a covector
of weight λ. Dividing by w cancels that weight. At s = 2^m multiplication
by each monomial of degree m cancels the second generator as well.
Independence can be read on the slice ((x,1),1) and vector (0,1).
-/

namespace OMA.P373547
open OMA.S_mo_373547

lemma eigen : 1 < lam ∧ lam^2 = 3*lam-1 ∧ Function.Bijective autom := by
  have hl : 1 < lam := by unfold lam; linarith [Real.sqrt_nonneg 5]
  have he : lam^2 = 3*lam-1 := by
    unfold lam
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  let B : ℂ × ℂ → ℂ × ℂ := fun p => (p.1-p.2,2*p.2-p.1)
  have h1 : Function.LeftInverse B autom := by
    intro x
    ext <;> simp [B,autom] <;> ring
  have h2 : Function.RightInverse B autom := by
    intro x
    ext <;> simp [B,autom] <;> ring
  exact ⟨hl,he,h1.injective,h2.surjective⟩

lemma bands (a : ℝ) (ha : 1 < a) :
    (∀ x : ℝ, 0 < x → ∃ n : ℤ, 1 ≤ a^n*x ∧ a^n*x < a) ∧
    (∀ r R : ℝ, 0 < r → {n : ℤ | r ≤ a^n ∧ a^n ≤ R}.Finite) := by
  have ha0 : 0 < a := by linarith
  constructor
  · intro x hx
    obtain ⟨n,hlo,hhi⟩ := exists_mem_Ico_zpow hx ha
    have hn := zpow_pos ha0 n
    refine ⟨-n,?_⟩
    rw [zpow_neg,inv_mul_eq_div,one_le_div hn,div_lt_iff₀ hn,mul_comm a]
    rw [zpow_add₀ ha0.ne',zpow_one] at hhi
    exact ⟨hlo,hhi⟩
  · intro r R hr
    obtain ⟨i,hlo,_⟩ := exists_mem_Ico_zpow hr ha
    obtain ⟨j,_,hhi⟩ := exists_mem_Ico_zpow (lt_of_lt_of_le hr (le_max_left r R)) ha
    refine (Set.finite_Icc i (j+1)).subset ?_
    intro n hn
    exact ⟨(zpow_le_zpow_iff_right₀ ha).mp (hlo.trans hn.1),
      (zpow_le_zpow_iff_right₀ ha).mp ((hn.2.trans (le_max_right _ _)).trans hhi.le)⟩

end OMA.P373547

namespace OMA.P373547
open OMA.S_mo_373547 Polynomial

lemma independent (m : ℕ) : LinearIndependent ℂ (fun i : Fin (m+1) =>
      fun q : domain => fun u : ℂ × ℂ => form m i q.val * weight u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let P : ℂ[X] := ∑ j, C (c j) * X^j.val
  have hp : P = 0 := by
    apply Polynomial.funext
    intro x
    let q : domain := ⟨((x,1),1), by simp [domain, Prod.mk_eq_zero]⟩
    have h := congrFun (congrFun hc q) (0,1)
    simpa [P,eval_finsetSum,Finset.sum_apply,form,weight,q] using h
  have h := congrArg (fun Q : ℂ[X] => Q.coeff i.val) hp
  simpa [P,finsetSum_coeff,coeff_C_mul,coeff_X_pow, Fin.val_inj] using h

end OMA.P373547

namespace OMA.P373547
open OMA.S_mo_373547

lemma scales (u : ℂ × ℂ) : weight (autom u) = (lam:ℂ)*weight u := by
  have h : (lam:ℂ)^2 = 3*lam-1 := by exact_mod_cast eigen.2.1
  unfold weight autom
  dsimp only
  linear_combination -u.1 * h

lemma family (m : ℕ) : (2:ℂ)^m ≠ 0 ∧ ∀ i, descends ((2:ℂ)^m) (form m i) := by
  have hl : (lam:ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_trans zero_lt_one eigen.1))
  have he : (2:ℂ)^m ≠ 0 := pow_ne_zero m (by norm_num)
  refine ⟨he,?_⟩
  intro i
  constructor
  · unfold form
    have h1 : DifferentiableOn ℂ (fun q : P => q.1.1^i.val * q.1.2^(m-i.val)) domain := by fun_prop
    have h2 : DifferentiableOn ℂ (fun q : P => q.2) domain := by fun_prop
    simp_rw [div_eq_mul_inv]
    exact h1.mul (h2.inv (fun q hq => hq.2))
  · intro q hq u
    have hw : q.2 ≠ 0 := hq.2
    constructor
    · rw [scales]
      simp only [form]
      field_simp
    · have h2 : (2:ℂ)^i.val * 2^(m-i.val) = 2^m := by
        rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
      simp only [form,Prod.smul_fst, Prod.smul_snd,smul_eq_mul,mul_pow]
      field_simp
      rw [← h2]; ring

end OMA.P373547

open OMA.P373547
theorem OMA.solution : type_of% @OMA.S_mo_373547.main :=
  ⟨eigen, bands, family, independent⟩
