import OMAStatements.S_mo_58717

-- Problem: mo-58717
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_58717.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO58717

open Polynomial
open scoped Polynomial

private theorem pencil_difference {P D U V : ℚ[X]} {a b : ℚ}
    (hu : U ^ 2 = P + C a * D) (hv : V ^ 2 = P + C b * D) :
    U ^ 2 - V ^ 2 = C (a - b) * D := by
  rw [hu, hv, map_sub]
  ring

private theorem pencil_wronskian (P D : ℚ[X]) (a b : ℚ) :
    wronskian (P + C a * D) (P + C b * D) = C (b - a) * wronskian P D := by
  simp only [wronskian, derivative_add, derivative_mul, derivative_C, zero_mul,
    zero_add, map_sub]
  ring

private theorem root_dvd_wronskian {P D H : ℚ[X]} {a : ℚ}
    (h : H ^ 2 = P + C a * D) : H ∣ wronskian P D := by
  have he : wronskian (P + C a * D) D = wronskian P D := by
    simp only [wronskian, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
    ring
  rw [← he, ← h]
  refine ⟨H * derivative D - 2 * derivative H * D, ?_⟩
  simp only [wronskian, pow_two, derivative_mul]
  ring

private theorem nonzero_wronskian_impossible {P D : ℚ[X]} {c : Fin 4 → ℚ}
    (hc : Function.Injective c) (H : Fin 4 → ℚ[X])
    (h : ∀ i, H i ^ 2 = P + C (c i) * D)
    (cop : ∀ i j, i ≠ j → IsCoprime (H i) (H j))
    (hw : wronskian P D ≠ 0) : False := by
  have dv (i) : H i ∣ wronskian P D := root_dvd_wronskian (h i)
  have nz (i) : H i ≠ 0 := by
    intro e
    have hd := dv i
    rw [e, zero_dvd_iff] at hd
    exact hw hd
  have bound (i j : Fin 4) (hne : j ≠ i) :
      (wronskian P D).natDegree < 2 * (H i).natDegree + 2 * (H j).natDegree := by
    have hn : c j - c i ≠ 0 := sub_ne_zero.mpr (hc.ne hne)
    have he : wronskian (H i ^ 2) (H j ^ 2) = C (c j - c i) * wronskian P D := by
      rw [h i, h j, pencil_wronskian]
    have hl := natDegree_wronskian_lt_add (a := H i ^ 2) (b := H j ^ 2)
      (he ▸ mul_ne_zero (C_ne_zero.mpr hn) hw)
    rwa [he, natDegree_C_mul hn, natDegree_pow, natDegree_pow] at hl
  have h01 := bound 0 1 (by decide)
  have h23 := bound 2 3 (by decide)
  have d01 := (cop 0 1 (by decide)).mul_dvd (dv 0) (dv 1)
  have d23 := (cop 2 3 (by decide)).mul_dvd (dv 2) (dv 3)
  have cross : IsCoprime (H 0 * H 1) (H 2 * H 3) :=
    ((cop 0 2 (by decide)).mul_right (cop 0 3 (by decide))).mul_left
      ((cop 1 2 (by decide)).mul_right (cop 1 3 (by decide)))
  have low := natDegree_le_of_dvd (cross.mul_dvd d01 d23) hw
  rw [natDegree_mul (mul_ne_zero (nz 0) (nz 1)) (mul_ne_zero (nz 2) (nz 3)),
      natDegree_mul (nz 0) (nz 1), natDegree_mul (nz 2) (nz 3)] at low
  omega

private theorem primitive_impossible {P D : ℚ[X]} (hD : D ≠ 0) {c : Fin 4 → ℚ}
    (hc : Function.Injective c) (H : Fin 4 → ℚ[X])
    (h : ∀ i, H i ^ 2 = P + C (c i) * D)
    (cop : ∀ i j, i ≠ j → IsCoprime (H i) (H j))
    (hX : ∃ K : ℚ[X], K ^ 2 = P + X * D) : False := by
  by_cases hw : wronskian P D = 0
  · have hab : IsCoprime (H 0 ^ 2) (H 1 ^ 2) := by
      simpa only [pow_two] using
        (((cop 0 1 (by decide)).mul_left (cop 0 1 (by decide))).mul_right
          ((cop 0 1 (by decide)).mul_left (cop 0 1 (by decide))))
    have hz : wronskian (H 0 ^ 2) (H 1 ^ 2) = 0 := by
      rw [h 0, h 1, pencil_wronskian, hw, mul_zero]
    obtain ⟨h0, h1⟩ := hab.wronskian_eq_zero_iff.mp hz
    have he := congrArg derivative (pencil_difference (h 0) (h 1))
    simp only [derivative_sub, h0, h1, sub_zero, derivative_mul, derivative_C,
      zero_mul, zero_add] at he
    have hn : c 0 - c 1 ≠ 0 := sub_ne_zero.mpr (hc.ne (by decide : (0 : Fin 4) ≠ 1))
    have hd := (mul_eq_zero.mp he.symm).resolve_left (C_ne_zero.mpr hn)
    have hp := congrArg derivative (h 0)
    simp only [h0, derivative_add, derivative_mul, derivative_C, hd, mul_zero, zero_mul,
      add_zero] at hp
    obtain ⟨K, hk⟩ := hX
    have hnD : D.coeff 0 ≠ 0 := by
      intro e
      exact hD ((eq_C_of_derivative_eq_zero hd).trans (by simp [e]))
    have hdeg := congrArg natDegree hk
    rw [natDegree_pow, eq_C_of_derivative_eq_zero hp.symm, eq_C_of_derivative_eq_zero hd,
      add_comm, mul_comm X, natDegree_add_C, natDegree_C_mul_X _ hnD] at hdeg
    omega
  · exact nonzero_wronskian_impossible hc H h cop hw

private theorem divide_square {k P D A B L H : ℚ[X]} (hk : k ≠ 0)
    (hP : P = k ^ 2 * A) (hD : D = k ^ 2 * B) (hH : H ^ 2 = P + L * D) :
    ∃ V : ℚ[X], V ^ 2 = A + L * B := by
  have he : H ^ 2 = k ^ 2 * (A + L * B) := by rw [hH, hP, hD]; ring
  have hdiv : k ∣ H := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ⟨_, he⟩
  obtain ⟨V, hv⟩ := hdiv
  refine ⟨V, mul_left_cancel₀ (pow_ne_zero 2 hk) ?_⟩
  rwa [hv, mul_pow] at he

theorem no_line (P D : ℚ[X]) (c : Fin 4 → ℚ) (hD : D ≠ 0) (hc : Function.Injective c)
    (hC : ∀ i, ∃ H : ℚ[X], H ^ 2 = P + C (c i) * D)
    (hX : ∃ H : ℚ[X], H ^ 2 = P + X * D) : False := by
  classical
  induction D using (measure (fun D : ℚ[X] => D.natDegree)).wf.induction generalizing P with
  | h D ih =>
    choose H he using hC
    apply primitive_impossible hD hc H he _ hX
    intro i j hij
    apply isRelPrime_iff_isCoprime.mp
    intro k hki hkj
    by_contra hnu
    have diff := pencil_difference (he i) (he j)
    have hdv : k ^ 2 ∣ C (c i - c j) * D := diff ▸
      dvd_sub (pow_dvd_pow_of_dvd hki 2) (pow_dvd_pow_of_dvd hkj 2)
    have hn : c i - c j ≠ 0 := sub_ne_zero.mpr (hc.ne hij)
    have hu : IsUnit (C (c i - c j) : ℚ[X]) := (isUnit_iff_ne_zero.mpr hn).map C
    have hkD : k ^ 2 ∣ D := by simpa only [hu.mul_left_dvd, hu.dvd_mul_left] using hdv
    have hkP : k ^ 2 ∣ P := by
      have hs := dvd_sub (pow_dvd_pow_of_dvd hki 2) (hkD.mul_left (C (c i)))
      simpa only [he i, add_sub_cancel_right] using hs
    obtain ⟨A, hA⟩ := hkP
    obtain ⟨B, hB⟩ := hkD
    have hk : k ≠ 0 := by
      intro e
      exact hD (by simp [e] at hB; exact hB)
    have hBn : B ≠ 0 := by
      intro e
      exact hD (by simp [e] at hB; exact hB)
    have hkpos : 0 < k.natDegree := by
      by_contra! e
      have hconst := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero e)
      have hkn : k.coeff 0 ≠ 0 := by
        intro hh
        exact hk (hconst.trans (by simp [hh]))
      exact hnu (hconst ▸ (isUnit_iff_ne_zero.mpr hkn).map C)
    have hlt : B.natDegree < D.natDegree := by
      rw [hB, natDegree_mul (pow_ne_zero 2 hk) hBn, natDegree_pow]
      omega
    apply ih B hlt A hBn
    · exact fun l => divide_square hk hA hB (he l)
    · obtain ⟨K, hK⟩ := hX
      exact divide_square hk hA hB hK

end MO58717

namespace MO58717

open MvPolynomial

theorem goodPoint {n : ℕ} (a : Fin 4 → Fin n) (ha : Function.Injective a)
    (D : MvPolynomial (Fin n) ℚ) (hD : D ≠ 0) :
    ∃ v : Fin n → ℚ, eval v D ≠ 0 ∧ Function.Injective (v ∘ a) := by
  classical
  let F (i j : Fin 4) : MvPolynomial (Fin n) ℚ :=
    if i = j then 1 else X (a i) - X (a j)
  have hF (i j : Fin 4) : F i j ≠ 0 := by
    by_cases e : i = j
    · simp [F, e]
    · simp only [F, if_neg e, sub_ne_zero]
      exact fun h => e (ha (MvPolynomial.X_injective h))
  let B := D * ∏ i, ∏ j, F i j
  have hB : B ≠ 0 := mul_ne_zero hD <| Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hF i j
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℚ, eval v B ≠ 0 := by
    by_contra! h
    exact hB (MvPolynomial.funext (fun v => by simpa using h v))
  have hv' : eval v D ≠ 0 ∧ ∀ i j, eval v (F i j) ≠ 0 := by
    simpa only [B, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left] using hv
  refine ⟨v, hv'.1, ?_⟩
  intro i j hij
  by_contra e
  have e' : v (a i) = v (a j) := hij
  exact hv'.2 i j (by simp [F, e, e'])

theorem excludeGenerators
    (noLine : ∀ (P D : Polynomial ℚ) (c : Fin 4 → ℚ), D ≠ 0 →
      Function.Injective c →
      (∀ i, ∃ H : Polynomial ℚ, H ^ 2 = P + Polynomial.C (c i) * D) →
      (∃ H : Polynomial ℚ, H ^ 2 = P + Polynomial.X * D) → False)
    (n : ℕ) (hn : 4 < n) :
    ¬ ∃ S D : MvPolynomial (Fin n) ℚ, OMA.S_mo_58717.Generates n (by omega) S D := by
  classical
  rintro ⟨S, D, hS, hD, hne, Q, hQ⟩
  let z : Fin n := ⟨0, by omega⟩
  let t : Fin n := ⟨4, hn⟩
  let a (i : Fin 4) : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  have ha : Function.Injective a := fun _ _ h => Fin.ext (congrArg (fun j : Fin n => j.val) h)
  obtain ⟨v, hv, hc⟩ := goodPoint a ha D hne
  let f (j : Fin n) : Polynomial ℚ := if j = t then Polynomial.X else Polynomial.C (v j)
  let φ := MvPolynomial.eval₂Hom Polynomial.C f
  have hret : (Polynomial.evalRingHom (v t)).comp φ = MvPolynomial.eval v := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ]
    · intro j
      by_cases h : j = t <;> simp [φ, f, h]
  have hφ : φ D ≠ 0 := by
    intro he
    apply hv
    rw [← hret]
    simp [he]
  have hsq (i : Fin n) : ∃ H : Polynomial ℚ, H ^ 2 = φ S + f i * φ D := by
    let e := Equiv.swap z i
    have he : e z = i := Equiv.swap_apply_left _ _
    have hQ' : S + X z * D = Q * Q := hQ
    have hr := congrArg (MvPolynomial.rename e) hQ'
    simp only [map_add, map_mul, rename_X, he, hS e, hD e] at hr
    refine ⟨φ (MvPolynomial.rename e Q), ?_⟩
    simpa only [pow_two, map_mul, map_add, φ, MvPolynomial.eval₂Hom_X'] using
      congrArg φ hr.symm
  apply noLine (φ S) (φ D) (v ∘ a) hφ hc
  · intro i
    have h : a i ≠ t := by
      intro eq
      have hh : i.val = 4 := congrArg Fin.val eq
      omega
    simpa [f, h] using hsq (a i)
  · simpa [f] using hsq t

end MO58717

theorem OMA.solution : type_of% @OMA.S_mo_58717.main :=
  MO58717.excludeGenerators MO58717.no_line
