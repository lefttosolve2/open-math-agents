import OMAStatements.S_mo_180217
import Mathlib

open OMA.S_mo_180217
open Polynomial
open scoped Polynomial

lemma OMA.S_mo_180217.foldl_eq {R : Type} [CommRing R] (n : Nat) (c0 : R) (c p : Fin n → R) :
    affineLinearEval n c0 c p = c0 + ∑ i : Fin n, c i * p i := by
  unfold affineLinearEval
  have h : ∀ (l : List (Fin n)) (a : R),
      l.foldl (fun acc i => acc + c i * p i) a = a + (l.map (fun i => c i * p i)).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; simp [ih]; ring
  rw [h, Fin.sum_univ_def]

lemma OMA.S_mo_180217.falling_zero (d : Nat) (x : Int) :
    fallingPoly d x = 0 ↔ ∃ k : Nat, k < d ∧ x = (k : Int) := by
  induction d with
  | zero => simp [fallingPoly]
  | succ d ih =>
    simp only [fallingPoly, mul_eq_zero, ih, sub_eq_zero]
    constructor
    · rintro (⟨k, hk, rfl⟩ | h)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨d, by omega, h⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hkd : k = d
      · right; subst hkd; rfl
      · left; exact ⟨k, by omega, rfl⟩

/-- Direct algebra; the rational-normal-curve parts use polynomial identity over an infinite
domain and the falling-factorial polynomial's coefficients. -/
theorem OMA.solution : type_of% @OMA.S_mo_180217.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ d
    refine ⟨fun t => rfl, fun t => rfl, fun p h => Prod.ext rfl h.symm⟩
  · intro d p
    obtain ⟨x, y⟩ := p
    simp only [fallingCurve, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩
      obtain ⟨k, hk, hx⟩ := (falling_zero d x).1 h1.symm
      exact ⟨k, hk, hx, rfl⟩
    · rintro ⟨k, hk, hx, rfl⟩
      exact ⟨((falling_zero d x).2 ⟨k, hk, hx⟩).symm, rfl⟩
  · intro n hn
    refine ⟨?_, ?_⟩
    · intro c0 c hall
      let Q : ℤ[X] := C c0 + ∑ i : Fin n, C (c i) * X ^ (i.1 + 1)
      have hQ : Q = 0 := by
        apply Polynomial.funext
        intro t
        have := hall (ratNormalEmbed n t) ⟨t, rfl⟩
        rw [foldl_eq] at this
        simpa [Q, eval_finsetSum, ratNormalEmbed] using this
      have hcoeff : ∀ m, Q.coeff m = 0 := by intro m; rw [hQ]; simp
      refine ⟨?_, ?_⟩
      · have := hcoeff 0
        simpa [Q, finsetSum_coeff, coeff_C, coeff_C_mul_X_pow] using this
      · intro i
        have := hcoeff (i.1 + 1)
        simp only [Q, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow] at this
        rw [Finset.sum_eq_single i] at this
        · simpa using this
        · intro j _ hj
          have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h).symm
          simp [this]
        · simp
    · let P : ℤ[X] := ∏ j ∈ Finset.range n, (X - C (j : ℤ))
      have hmon : P.Monic := monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
      have hdeg : P.natDegree = n := by
        show (∏ j ∈ Finset.range n, (X - C (j : ℤ))).natDegree = n
        rw [natDegree_prod_of_monic (Finset.range n) (fun j : ℕ => X - C (j : ℤ)) (fun j _ => monic_X_sub_C _)]
        simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      refine ⟨P.coeff 0, fun i => P.coeff (i.1 + 1), ?_, ?_⟩
      · right
        refine ⟨⟨n - 1, by omega⟩, ?_⟩
        have : n - 1 + 1 = n := by omega
        simp only [this]
        rw [← hdeg]
        have := hmon.coeff_natDegree
        rw [this]; exact one_ne_zero
      · intro t
        have hev : affineLinearEval n (P.coeff 0) (fun i => P.coeff (i.1 + 1)) (ratNormalEmbed n t)
            = P.eval t := by
          rw [foldl_eq, eval_eq_sum_range, hdeg, Finset.sum_range_succ']
          simp only [ratNormalEmbed, pow_zero, mul_one]
          rw [add_comm, Fin.sum_univ_eq_sum_range (fun i => P.coeff (i + 1) * t ^ (i + 1)) n]
        rw [hev]
        simp only [P, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
          Finset.mem_range, sub_eq_zero]
  · rintro ⟨x, y⟩
    simp only [planeHyperbola, Prod.mk.injEq]
    constructor
    · constructor
      · rintro ⟨h, rfl⟩
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; exact ⟨h1, h1⟩
        · right; exact ⟨h1, h1⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
    · constructor
      · rintro ⟨h, rfl⟩
        exact ⟨by simpa using h, rfl⟩
      · rintro ⟨rfl, rfl⟩; norm_num
  · intro R _ h1 p ⟨hp, h0⟩
    apply h1
    rw [← hp, h0, mul_zero]
  · intro R _ p
    obtain ⟨x, y, z⟩ := p
    simp only [twistedCubicEqs, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩
  · rintro ⟨x, y, z⟩
    simp only [twistedCubicEqs, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, h⟩
      have : x * (x - 1) * (x - 2) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · left; subst h''; norm_num
        · right; left; have : x = 1 := by linarith
          subst this; norm_num
      · right; right; have : x = 2 := by linarith
        subst this; norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  · intro R _ y z
    simp [homogQuadric1, homogQuadric2]
