import OMAStatements.S_mo_333837
import Mathlib

open Matrix Polynomial OMA.S_mo_333837

private theorem rowPower {n} (S : Finset (Row n)) :
    rowPoly S ^ n = ∑ A : Mat n, if ∀ v ∈ S, A *ᵥ v = 0 then X^(ones A) else 0 := by
  classical
  unfold rowPoly
  conv_lhs =>
    rw [show (∑ r : Row n, if ∀ v ∈ S, r ⬝ᵥ v = 0 then (X : Polynomial ℤ)^weight r else 0)^n =
        ∏ _i : Fin n, (∑ r : Row n, if ∀ v ∈ S, r ⬝ᵥ v = 0 then (X : Polynomial ℤ)^weight r else 0) by simp]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro A _
  by_cases h : ∀ v ∈ S, A *ᵥ v = 0
  · rw [if_pos h]
    have ha (i : Fin n) (v) (hv : v ∈ S) : A i ⬝ᵥ v = 0 := congrFun (h v hv) i
    simp only [if_pos (ha _), ones, Finset.prod_pow_eq_pow_sum]
  · rw [if_neg h]
    push Not at h
    obtain ⟨v,hv,hv'⟩ := h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv'
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg (fun hh ↦ hi (hh v hv))

private theorem signedSum {n} (U : Finset (Row n)) :
    (∑ S ∈ U.powerset, (-1 : Polynomial ℤ)^S.card) = if U = ∅ then 1 else 0 := by
  classical
  have h := (Finset.prod_one_add (f := fun _ : Row n ↦ (-1 : Polynomial ℤ)) U).symm
  simpa [Finset.prod_const, zero_pow_eq] using h

theorem OMA.solution : type_of% @OMA.S_mo_333837.main := by
  classical
  intro n k
  let W := Finset.univ.erase (0 : Row n)
  have count (A : Mat n) :
      ∑ S ∈ W.powerset, (-1 : Polynomial ℤ)^S.card *
        (if ∀ v ∈ S, A *ᵥ v = 0 then X^(ones A) else 0) =
      (if A.det ≠ 0 then X^(ones A) else 0) := by
    let U := W.filter (fun v ↦ A *ᵥ v = 0)
    have hU : (W.powerset.filter fun S ↦ ∀ v ∈ S, A *ᵥ v = 0) = U.powerset := by
      ext S
      simp only [U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
      constructor
      · rintro ⟨hw, hz⟩ x hx; exact ⟨hw hx, hz x hx⟩
      · intro h; exact ⟨fun _ hx ↦ (h hx).1, fun _ hx ↦ (h hx).2⟩
    have empty : U = ∅ ↔ A.det ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      change U = ∅ ↔ Function.Injective A.mulVecLin
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      simp [U,W,Finset.filter_eq_empty_iff]
      constructor
      · intro h m hm; by_contra hn; exact h hn hm
      · intro h m hn hm; exact hn (h m hm)
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    rw [hU, ← Finset.sum_mul, signedSum]
    by_cases h : U = ∅ <;> simp [h, ← empty]
  have gen : (∑ S ∈ W.powerset, (-1 : Polynomial ℤ)^S.card * (rowPoly S)^n) =
      ∑ A : Mat n, if A.det ≠ 0 then X^(ones A) else 0 := by
    simp_rw [rowPower, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ ↦ count A
  change _ = (∑ S ∈ W.powerset, (-1 : Polynomial ℤ)^S.card * (rowPoly S)^n).coeff k
  rw [gen, finsetSum_coeff]
  simp_rw [apply_ite (fun p : Polynomial ℤ ↦ p.coeff k), coeff_X_pow, coeff_zero]
  simp [← ite_and, Finset.sum_boole, eq_comm]
