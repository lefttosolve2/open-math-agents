import OMAStatements.S_mo_180217
import Mathlib

open OMA.S_mo_180217
open Polynomial Finset
open scoped BigOperators

namespace OMA.P_mo_180217

lemma rootsF (d : Nat) (t : Int) :
    fallingPoly d t = 0 ↔ ∃ k : Nat, k < d ∧ t = (k : Int) := by
  induction d with
  | zero => simp [fallingPoly]
  | succ d ih =>
    rw [fallingPoly, mul_eq_zero, ih, sub_eq_zero]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, Nat.lt.step hk, rfl⟩
      · exact ⟨d, Nat.lt_succ_self d, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases h : k = d
      · exact Or.inr (by simp [h])
      · exact Or.inl ⟨k, by omega, rfl⟩

lemma foldSum {α : Type} (f : α → Int) (l : List α) (a : Int) :
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [ih, add_assoc]

lemma affineSum (n : Nat) (c0 : Int) (c : Fin n → Int) (t : Int) :
    affineLinearEval n c0 c (ratNormalEmbed n t) =
      c0 + ∑ i : Fin n, c i * t ^ (i.val + 1) := by
  unfold affineLinearEval ratNormalEmbed
  rw [foldSum]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

lemma existsFP (n : Nat) :
    ∃ q : Polynomial Int, q.Monic ∧ q.natDegree = n ∧
      ∀ t : Int, q.eval t = fallingPoly n t := by
  induction n with
  | zero => exact ⟨1, by simp [fallingPoly]⟩
  | succ d ih =>
    obtain ⟨q, hm, hd, he⟩ := ih
    refine ⟨q * (X - C (d : Int)), hm.mul (monic_X_sub_C _), ?_, ?_⟩
    · rw [hm.natDegree_mul (monic_X_sub_C _), hd, natDegree_X_sub_C]
    · intro t
      simp [fallingPoly, he]

lemma nondeg (n : Nat) :
    IsAffineNonDegenerate n (fun p : Fin n → Int => ∃ t : Int, ratNormalEmbed n t = p) := by
  intro c0 c h
  let q : Polynomial Int := C c0 + ∑ i : Fin n, monomial (i.val + 1) (c i)
  have hq : q = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro t
    have ht := h (ratNormalEmbed n t) ⟨t, rfl⟩
    rw [affineSum] at ht
    simpa [q, eval_finsetSum, eval_monomial] using ht
  have h0 := congrArg (fun p : Polynomial Int => p.coeff 0) hq
  have hc0 : c0 = 0 := by
    simpa [q, finsetSum_coeff, coeff_monomial] using h0
  refine ⟨hc0, fun i => ?_⟩
  have hi := congrArg (fun p : Polynomial Int => p.coeff (i.val + 1)) hq
  simp only [q, coeff_add, coeff_C, Nat.add_one_ne_zero, if_false, zero_add,
    finsetSum_coeff, coeff_monomial, coeff_zero] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hj
    have hh : j.val + 1 ≠ i.val + 1 := by
      intro he
      apply hj
      apply Fin.ext
      omega
    rw [if_neg hh]
  · simp

lemma witness (n : Nat) (hn : 1 ≤ n) :
    ∃ (c0 : Int) (c : Fin n → Int),
        (c0 ≠ 0 ∨ ∃ i : Fin n, c i ≠ 0) ∧
        ∀ t : Int, affineLinearEval n c0 c (ratNormalEmbed n t) = 0 ↔
          ∃ k : Nat, k < n ∧ t = (k : Int) := by
  obtain ⟨q, hm, hd, hEval⟩ := existsFP n
  refine ⟨q.coeff 0, fun i => q.coeff (i.val + 1), ?_, ?_⟩
  · right
    refine ⟨⟨n-1, by omega⟩, ?_⟩
    have he : n - 1 + 1 = n := by omega
    change q.coeff (n-1+1) ≠ 0
    rw [he, ← hd, hm.coeff_natDegree]
    norm_num
  · intro t
    rw [affineSum]
    have he := eval_eq_sum_range' (p := q) (n := n+1) (by omega) t
    rw [Finset.sum_range_succ'] at he
    rw [← Fin.sum_univ_eq_sum_range] at he
    simp only [pow_zero, mul_one] at he
    rw [add_comm] at he
    rw [← he, hEval, rootsF]

end OMA.P_mo_180217

open OMA.P_mo_180217

theorem OMA.solution : type_of% @OMA.S_mo_180217.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ d
    refine ⟨fun t => rfl, fun t => rfl, ?_⟩
    rintro ⟨x,y⟩ h
    change y = fallingPoly d x at h
    simp [fallingEmbed, h]
  · intro d p
    rcases p with ⟨x,y⟩
    simp only [fallingCurve, Prod.mk.injEq]
    constructor
    · rintro ⟨h,rfl⟩
      obtain ⟨k,hk,rfl⟩ := (rootsF d x).1 h.symm
      exact ⟨k,hk,rfl,rfl⟩
    · rintro ⟨k,hk,rfl,rfl⟩
      exact ⟨((rootsF d (k : Int)).2 ⟨k,hk,rfl⟩).symm,rfl⟩
  · intro n hn
    exact ⟨nondeg n, witness n hn⟩
  · rintro ⟨x,y⟩
    simp only [planeHyperbola, Prod.mk.injEq]
    constructor
    · constructor
      · rintro ⟨h,rfl⟩
        have hh : (y-1)*(y+1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hh with hh | hh
        · left; omega
        · right; omega
      · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide
    · constructor
      · rintro ⟨h,rfl⟩
        simp_all
      · rintro ⟨rfl,rfl⟩
        decide
  · intro R _ hn p h
    exact hn (by simpa [planeHyperbola, h.2] using h.1.symm)
  · intro R _ p
    rcases p with ⟨x,y,z⟩
    simp only [twistedCubicEqs, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl, by ring⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl, by ring⟩
  · rintro ⟨x,y,z⟩
    simp only [twistedCubicEqs, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl,rfl⟩, h⟩
      have hh : x*(x-1)*(x-2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with hh | hh
      · rcases mul_eq_zero.mp hh with hh | hh
        · subst x; norm_num
        · have : x = 1 := by omega
          subst x; norm_num
      · have : x = 2 := by omega
        subst x; norm_num
    · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> decide
  · intro R _ y z
    simp [homogQuadric1, homogQuadric2]
