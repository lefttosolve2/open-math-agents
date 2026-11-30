import OMAStatements.S_mo_374497
import Mathlib

open scoped Padic
open Function OMA.S_mo_374497

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374497.main) := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K : IntermediateField ℚ_[3] (PadicAlgCl 3) := ⊥
  let a (i : ℕ) : PadicAlgCl 3 := if i = 1 then -9 else if i = 3 then 1 else 0
  let f (x : PadicAlgCl 3) : PadicAlgCl 3 := x ^ 3 - 9 * x
  have h3 : ‖(3 : PadicAlgCl 3)‖ < 1 := by
    have he : ‖(3 : PadicAlgCl 3)‖ = ‖(3 : ℚ_[3])‖ := by
      exact_mod_cast PadicAlgCl.norm_extends 3 (3 : ℚ_[3])
    rw [he]
    exact Padic.norm_p_lt_one
  have h9 : ‖(9 : PadicAlgCl 3)‖ < 1 := by
    rw [show (9 : PadicAlgCl 3) = 3 * 3 by norm_num, norm_mul]
    exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr (by norm_num)) h3).trans h3
  have hcoeff (i : ℕ) : a i ∈ K ∧ ‖a i‖ ≤ 1 := by
    by_cases h1 : i = 1
    · simp [a, h1, h9.le]
    by_cases h3' : i = 3
    · simp [a, h3']
    · simp [a, h1, h3']
  have h0 : a 0 = 0 := by simp [a]
  have hfirst : ∃ i, a i ≠ 0 ∧ ‖a i‖ < 1 ∧ ∀ j < i, a j = 0 := by
    refine ⟨1, by simp [a], by simpa [a] using h9, ?_⟩
    intro j hj
    have : j = 0 := by omega
    simpa [this] using h0
  have hlead : ‖a (3 ^ 1)‖ = 1 := by simp [a]
  have hsmall (i : ℕ) (hi : i < 3 ^ 1) : ‖a i‖ < 1 := by
    interval_cases i <;> simp [a, h9]
  have hseries (x : PadicAlgCl 3) (_ : ‖x‖ < 1) :
      HasSum (fun i => a i * x ^ i) (f x) := by
    have hs₁ : HasSum (fun i : ℕ => if i = 1 then -(9 * x) else 0) (-(9 * x)) :=
      hasSum_ite_eq 1 _
    have hs₃ : HasSum (fun i : ℕ => if i = 3 then x ^ 3 else 0) (x ^ 3) :=
      hasSum_ite_eq 3 _
    convert hs₃.add hs₁ using 1
    · funext i
      by_cases h1 : i = 1
      · subst i
        simp [a]
      by_cases h3' : i = 3 <;> simp [a, h1, h3']
    · simp [f, sub_eq_add_neg]
  obtain ⟨e⟩ := h 3 K a f 1 hcoeff h0 hfirst hlead hsmall hseries 1 (by decide)
  have hfixed (x : PadicAlgCl 3) (hx : ‖x‖ < 1) (hf : f x = x) : x = 0 := by
    by_contra hn
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
    have hc : ‖x ^ 3‖ < ‖x‖ := by
      rw [norm_pow, pow_succ, pow_succ, pow_one]
      exact mul_lt_of_lt_one_left hp ((mul_lt_of_lt_one_right hp hx).trans hx)
    have hmul : ‖-(9 * x)‖ < ‖x‖ := by
      rw [norm_neg, norm_mul]
      exact mul_lt_of_lt_one_left hp h9
    have hnorm := PadicAlgCl.isNonarchimedean 3 (x ^ 3) (-(9 * x))
    have hlt := hnorm.trans_lt (max_lt hc hmul)
    have hlt' : ‖f x‖ < ‖x‖ := by simpa [f, sub_eq_add_neg] using hlt
    rw [hf] at hlt'
    exact (lt_irrefl _) hlt'
  let u : torsion 3 f 1 := ⟨3, h3, by norm_num [f], by simp⟩
  let v : torsion 3 f 1 := ⟨-3, by simpa using h3, by norm_num [f], by simp⟩
  have he (z : preFixed 3 f 1) : z.val = 0 := hfixed z.val z.property.1 (by
    simpa using z.property.2)
  have huv : u = v := e.injective (Subtype.ext ((he (e u)).trans (he (e v)).symm))
  have hv := congrArg Subtype.val huv
  change (3 : PadicAlgCl 3) = -3 at hv
  norm_num at hv
