import OMAStatements.S_mo_141318
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

open OMA.S_mo_141318

namespace OMA.P_mo_141318

lemma orthogonal (r s : ℕ) (h : s < r) (B : Fin s → Fin r → ℤ) :
    ∃ a : Fin r → ℤ, (∃ i, a i ≠ 0) ∧ ∀ j, intDot a (B j) = 0 := by
  let f := Matrix.mulVecLin (B : Matrix (Fin s) (Fin r) ℤ)
  have hn : ¬ Function.Injective f := fun hf =>
    (Nat.not_le_of_lt h) (by simpa using f.finrank_le_finrank_of_injective hf)
  obtain ⟨x, y, he, hne⟩ := Function.not_injective_iff.mp hn
  have hz : f (x - y) = 0 := by rw [map_sub, he, sub_self]
  refine ⟨x - y, ?_, fun j => ?_⟩
  · by_contra! hh
    exact hne (funext fun i => sub_eq_zero.mp (hh i))
  · have hj := congrFun hz j
    change (∑ i, B j i * (x - y) i) = 0 at hj
    simpa only [intDot, mul_comm] using hj

open Polynomial in
lemma avoid (r m : ℕ) (hr : 0 < r) (A : Fin m → Fin r → ℤ)
    (hA : ∀ k, ∃ i, A k i ≠ 0) :
    ∃ v : Fin r → ℤ, IsPrimitiveVec v ∧ ∀ k, intDot (A k) v ≠ 0 := by
  classical
  let p : Fin m → ℤ[X] := fun k => ∑ i : Fin r, monomial i.val (A k i)
  have hp (k : Fin m) : p k ≠ 0 := by
    obtain ⟨i, hi⟩ := hA k
    have hc : (p k).coeff i.val = A k i := by
      simp only [p, finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [show j.val ≠ i.val from fun he => hj (Fin.ext he)]
      · simp
    intro he
    exact hi (by simpa [he] using hc.symm)
  let q := ∏ k, p k
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hp k)
  obtain ⟨z, hz⟩ : ∃ z : ℤ, q.eval z ≠ 0 := by
    by_contra! hh
    exact hq (zero_of_eval_zero q hh)
  let v : Fin r → ℤ := fun i => z ^ i.val
  have he (k : Fin m) : (p k).eval z = intDot (A k) v := by
    simp [p, eval_finsetSum, eval_monomial, intDot, v, mul_comm]
  let i₀ : Fin r := ⟨0, hr⟩
  refine ⟨v, ⟨fun i => if i = i₀ then 1 else 0, ?_⟩, fun k => ?_⟩
  · simp [intDot, v, i₀, ite_mul]
  · rw [← he]
    exact Finset.prod_ne_zero_iff.mp (by simpa only [q, eval_prod] using hz) k (Finset.mem_univ k)

lemma transposeDot {r : ℕ} (a : Fin r → ℤ) (M : Fin r → Fin r → ℤ) (v : Fin r → ℤ) :
    intDot (fun j => ∑ i, a i * M i j) v = intDot a (intMatMulVec M v) := by
  simp only [intDot, intMatMulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma spanDot {r s : ℕ} {a : Fin r → ℤ} {B : Fin s → Fin r → ℤ}
    (ha : ∀ j, intDot a (B j) = 0) {v : Fin r → ℤ} (hv : InRationalSpan B v) :
    intDot a v = 0 := by
  obtain ⟨d, c, hd, hh⟩ := hv
  apply (mul_eq_zero.mp (_ : d * intDot a v = 0)).resolve_left hd
  calc
    d * intDot a v = ∑ i, a i * (d * v i) := by
      rw [intDot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, c j * intDot a (B j) := by
      simp only [hh, intDot, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [ha]

lemma faithful {G : Type} [Group G] {r : ℕ} (T : MaximalTorusParam G r)
    {v : Fin r → ℤ} (hv : IsPrimitiveVec v) : IsFaithfulCircleAction (circleSubgroup T v) := by
  refine ⟨fun s t => ?_, fun t => ?_⟩
  · simp only [circleSubgroup, add_mul]
    exact T.map_add _ _
  · rw [circleSubgroup, T.ker_eq_int]
    constructor
    · intro h
      choose z hz using h
      obtain ⟨a, ha⟩ := hv
      have hcast : (∑ i, (a i : ℝ) * (v i : ℝ)) = 1 := by exact_mod_cast ha
      refine ⟨∑ i, a i * z i, ?_⟩
      push_cast
      simp_rw [← hz]
      simp_rw [← mul_left_comm t]
      rw [← Finset.mul_sum, hcast, mul_one]
    · rintro ⟨z, rfl⟩ i
      exact ⟨z * v i, by push_cast; rfl⟩

def pairs (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

lemma pair_val {n : ℕ} (k : Fin n) (j : Fin 2) :
    (pairs n (k, j)).val = j.val + 2 * k.val := rfl

lemma hopf_even {n : ℕ} (k : Fin n) (t : ℝ) (x : Fin (2 * n) → ℝ) :
    hopfRotation n t x (pairs n (k, 0)) =
      Real.cos (2 * Real.pi * t) * x (pairs n (k, 0)) -
      Real.sin (2 * Real.pi * t) * x (pairs n (k, 1)) := by
  have h : (pairs n (k, 0)).val % 2 = 0 := by rw [pair_val]; change (0 + 2 * k.val) % 2 = 0; omega
  rw [hopfRotation, dif_pos h]
  congr 2
  apply congrArg x
  apply Fin.ext
  simp only [pair_val]
  change (0 + 2 * k.val) + 1 = 1 + 2 * k.val
  omega

lemma hopf_odd {n : ℕ} (k : Fin n) (t : ℝ) (x : Fin (2 * n) → ℝ) :
    hopfRotation n t x (pairs n (k, 1)) =
      Real.sin (2 * Real.pi * t) * x (pairs n (k, 0)) +
      Real.cos (2 * Real.pi * t) * x (pairs n (k, 1)) := by
  have h : ¬ (pairs n (k, 1)).val % 2 = 0 := by rw [pair_val]; change (1 + 2 * k.val) % 2 ≠ 0; omega
  rw [hopfRotation, dif_neg h]
  congr 2
  apply congrArg x
  apply Fin.ext
  simp only [pair_val]
  change 1 + 2 * k.val - 1 = 0 + 2 * k.val
  omega

lemma sum_pairs {n : ℕ} (f : Fin (2 * n) → ℝ) :
    (∑ i, f i) = ∑ k : Fin n, (f (pairs n (k, 0)) + f (pairs n (k, 1))) := by
  rw [← Fintype.sum_equiv (pairs n) (fun p => f (pairs n p)) f (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

lemma dist {n : ℕ} (t : ℝ) (x y : Fin (2 * n) → ℝ) :
    euclidDistSq (hopfRotation n t x) (hopfRotation n t y) = euclidDistSq x y := by
  simp only [euclidDistSq, sum_pairs, hopf_even, hopf_odd]
  apply Finset.sum_congr rfl
  intro k _
  linear_combination
    ((x (pairs n (k, 0)) - y (pairs n (k, 0))) ^ 2 +
      (x (pairs n (k, 1)) - y (pairs n (k, 1))) ^ 2) *
      Real.sin_sq_add_cos_sq (2 * Real.pi * t)

lemma pair_ext {n : ℕ} {x y : Fin (2 * n) → ℝ}
    (he : ∀ k : Fin n, x (pairs n (k, 0)) = y (pairs n (k, 0)))
    (ho : ∀ k : Fin n, x (pairs n (k, 1)) = y (pairs n (k, 1))) : x = y := by
  funext i
  obtain ⟨⟨k, j⟩, rfl⟩ := (pairs n).surjective i
  fin_cases j
  · exact he k
  · exact ho k

lemma fixed {n : ℕ} (x : Fin (2 * n) → ℝ) (t : ℝ)
    (hx : ∑ i, (x i) ^ 2 = 1) (hfix : hopfRotation n t x = x) :
    ∃ z : ℤ, t = (z : ℝ) := by
  have hc : Real.cos (2 * Real.pi * t) = 1 := by
    by_contra h
    have hk (k : Fin n) : x (pairs n (k, 0)) ^ 2 + x (pairs n (k, 1)) ^ 2 = 0 := by
      have he := congrFun hfix (pairs n (k, 0))
      have ho := congrFun hfix (pairs n (k, 1))
      rw [hopf_even] at he
      rw [hopf_odd] at ho
      apply (mul_eq_zero.mp (_ : (Real.cos (2 * Real.pi * t) - 1) *
        (x (pairs n (k, 0)) ^ 2 + x (pairs n (k, 1)) ^ 2) = 0)).resolve_left (sub_ne_zero.mpr h)
      linear_combination x (pairs n (k, 0)) * he + x (pairs n (k, 1)) * ho
    simp [sum_pairs, hk] at hx
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).mp hc
  exact ⟨z, by nlinarith [Real.pi_pos]⟩

end OMA.P_mo_141318

open OMA.P_mo_141318

theorem OMA.solution : type_of% @OMA.S_mo_141318.main := by
  refine ⟨orthogonal, avoid, ?_, ?_, ?_⟩
  · intro G _ H r s m hs T B W hW hconj
    obtain ⟨a, ha, hB⟩ := orthogonal r s hs B
    let A (k : Fin m) (j : Fin r) := ∑ i, a i * W k i j
    have hA (k : Fin m) : ∃ i, A k i ≠ 0 := by
      obtain ⟨i, hi⟩ := ha
      obtain ⟨N, _, hN⟩ := hW k
      let e : Fin r → ℤ := fun j => if j = i then 1 else 0
      by_contra! hh
      have hd := transposeDot a (W k) (intMatMulVec N e)
      rw [hN] at hd
      change intDot (A k) (intMatMulVec N e) = intDot a e at hd
      exact hi (by simpa [intDot, hh, e, mul_ite] using hd.symm)
    obtain ⟨v, hv, havoid⟩ := avoid r m (by omega) A hA
    refine ⟨v, hv, faithful T hv, fun d hd t x y => hd _ x y, ?_⟩
    intro x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    by_contra! h
    obtain ⟨k, hk⟩ := hconj v g fun t => by
      have ht : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (circleSubgroup T v t * g) :=
        (h t).symm
      simpa only [← mul_assoc] using QuotientGroup.eq.mp ht
    exact havoid k ((transposeDot a (W k) v).trans (spanDot hB hk))
  · intro n _
    refine ⟨dist, ?_, ?_, ?_, ?_, fixed⟩
    · intro t x
      have hzero : hopfRotation n t 0 = 0 := pair_ext
        (fun k => by simp [hopf_even]) (fun k => by simp [hopf_odd])
      simpa [euclidDistSq, hzero] using dist t x 0
    · intro x
      exact pair_ext (fun k => by simp [hopf_even]) (fun k => by simp [hopf_odd])
    · intro s t x
      have h : 2 * Real.pi * (s + t) = 2 * Real.pi * s + 2 * Real.pi * t := by ring
      apply pair_ext <;> intro k <;>
        simp only [hopf_even, hopf_odd, h, Real.cos_add, Real.sin_add] <;> ring
    · intro t x
      have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
      exact pair_ext (fun k => by simp [hopf_even, h, Real.cos_add_two_pi, Real.sin_add_two_pi])
        (fun k => by simp [hopf_odd, h, Real.cos_add_two_pi, Real.sin_add_two_pi])
  · intro n freq
    let x : Fin (2 * n + 1) → ℝ := fun i => if i.val = 2 * n then 1 else 0
    refine ⟨x, ?_, fun t => ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp [x, Nat.ne_of_lt]
    · funext i
      unfold evenSphereRotation
      split
      · rename_i hi
        split
        · rename_i hp
          simp [x, show i.val ≠ 2 * n by omega, show i.val + 1 ≠ 2 * n by omega]
        · simp [x, show i.val ≠ 2 * n by omega, show i.val - 1 ≠ 2 * n by omega]
      · rfl
