import OMAStatements.S_mo_253109
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.StdBasis

namespace OMA.P_mo_253109
open OMA.S_mo_253109 Matrix

lemma mp_eq {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) (y x : Fin r → ℤ) :
    matPairing P y x = y ⬝ᵥ (P *ᵥ x) := by
  simp only [matPairing, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma perfect_iff {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) :
    IsPerfectPairing P ↔ P.det = 1 ∨ P.det = -1 := by
  rw [← Int.isUnit_iff, ← Matrix.isUnit_iff_isUnit_det]
  unfold IsPerfectPairing
  have hF : (fun y : Fin r → ℤ =>
    ({ toFun := fun x => matPairing P y x
       map_add' := fun x₁ x₂ => by
         simp only [matPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]
       map_smul' := fun c x => by
         simp only [matPairing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
         rw [mul_left_comm (y i * P i j) c (x j), ← mul_assoc c] } :
      (Fin r → ℤ) →ₗ[ℤ] ℤ)) = (Module.piEquiv (Fin r) ℤ ℤ) ∘ P.vecMul := by
    funext y
    apply LinearMap.ext
    intro x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, Module.piEquiv_apply_apply,
      mp_eq, smul_eq_mul]
    rw [dotProduct_mulVec]
    simp [dotProduct, mul_comm]
  rw [hF, EquivLike.comp_bijective]
  constructor
  · intro h; exact vecMul_surjective_iff_isUnit.mp h.2
  · intro h; exact ⟨vecMul_injective_of_isUnit h, vecMul_surjective_iff_isUnit.mpr h⟩

def T (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if j ≤ i then (j.val : ℤ) + 1 else 0

def f (a b k : ℕ) : ℤ := (if k ≤ a then (k : ℤ) + 1 else 0) *
  (if k = b then 2 else if k + 1 = b ∨ b + 1 = k then -1 else 0)

lemma G (a b : ℕ) (hb : b ≤ a) : ∀ m, ∑ k ∈ Finset.range m, f a b k =
    (if 1 ≤ b ∧ b ≤ m then -(b:ℤ) else 0) + (if b < m then 2*((b:ℤ)+1) else 0) +
      (if b+1 < m ∧ b+1 ≤ a then -((b:ℤ)+2) else 0) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    unfold f
    split_ifs <;> push_cast <;> omega

lemma TA (n : ℕ) (i j : Fin n) (h : j ≤ i) :
    (T n * cartanAn n) i j = if j = i then (i.val : ℤ) + 2 else 0 := by
  rw [Matrix.mul_apply]
  have : ∀ k : Fin n, T n i k * cartanAn n k j = f i.val j.val k.val := by
    intro k
    simp only [T, cartanAn, f, of_apply, Fin.le_iff_val_le_val]
  simp_rw [this]
  rw [Fin.sum_univ_eq_sum_range (fun k => f i.val j.val k) n, G _ _ (Fin.le_def.mp h)]
  have := i.isLt; have := j.isLt
  rw [Fin.le_def] at h
  by_cases hij : j = i
  · subst hij; simp only [if_true]; split_ifs <;> push_cast <;> omega
  · have : j.val ≠ i.val := fun e => hij (Fin.ext e)
    simp only [hij, if_false]; split_ifs <;> push_cast <;> omega

lemma detAn (n : ℕ) : (cartanAn n).det = (n + 1 : ℤ) := by
  have hT : (T n).det = ∏ i : Fin n, ((i.val : ℤ) + 1) := by
    rw [det_of_isLowerTriangular]
    · simp [T]
    · intro i j hij
      simp only [T, of_apply]
      rw [if_neg]
      exact not_le.mpr hij
  have hTA : (T n * cartanAn n).det = ∏ i : Fin n, ((i.val : ℤ) + 2) := by
    rw [det_of_isUpperTriangular]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [TA n i i le_rfl]; simp
    · intro i j hij
      simp only [id] at hij
      rw [TA n i j hij.le, if_neg hij.ne]
  rw [det_mul, hT] at hTA
  have e1 : ∏ i : Fin n, ((i.val : ℤ) + 2) = (∏ i : Fin n, ((i.val : ℤ) + 1)) * (n + 1) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => (i : ℤ) + 2) n,
      Fin.prod_univ_eq_prod_range (fun i => (i : ℤ) + 1) n]
    have h1 := Finset.prod_range_succ' (fun i => (i : ℤ) + 1) n
    have h2 := Finset.prod_range_succ (fun i => (i : ℤ) + 1) n
    push_cast at h1 h2
    have : ∀ i : ℕ, (i : ℤ) + 1 + 1 = i + 2 := fun i => by ring
    simp only [this] at h1
    rw [← mul_one (∏ i ∈ Finset.range n, ((i : ℤ) + 2)), ← h1, h2]
  rw [e1] at hTA
  have hne : (∏ i : Fin n, ((i.val : ℤ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
  exact (mul_left_cancel₀ hne hTA)

end OMA.P_mo_253109

open OMA.P_mo_253109 OMA.S_mo_253109 Matrix in
/-- Pairing perfect ⇔ vecMul bijective ⇔ det unit; A_n det via triangular T·A; rest computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_253109.main := by
  refine ⟨fun r P => perfect_iff P, ?_, ?_, ?_, ?_⟩
  · intro r A
    have h1 : IsPerfectPairing (1 : Matrix (Fin r) (Fin r) ℤ) := by
      rw [perfect_iff]; simp
    refine ⟨⟨1, h1, S_mo_253109.stdBasis, fun j i => A i j, ?_⟩, ⟨1, h1, fun i k => A i k, S_mo_253109.stdBasis, ?_⟩,
      rfl, rfl, rfl, rfl, ?_⟩
    · intro i j; rw [mp_eq]; simp [S_mo_253109.stdBasis, dotProduct]
    · intro i j; rw [mp_eq]; simp [S_mo_253109.stdBasis, dotProduct]
    · intro y x
      simp only [mp_eq, one_mulVec]
      simp [mulVec_transpose, dotProduct_mulVec]
  · intro r A hA D i y x
    have hc : matPairing D.pairing (D.coroot i) (D.root i) = 2 := by rw [D.cartan_eq, hA]
    simp only [simpleReflX, simpleReflY] at *
    simp only [mp_eq] at *
    refine ⟨?_, ?_, ?_⟩
    · simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, hc]
      ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_dotProduct, smul_dotProduct, hc]
      ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_dotProduct, smul_dotProduct]
      ring
  · intro n hn
    refine ⟨detAn n, ?_⟩
    rw [perfect_iff, detAn]; omega
  · have b2 : cartanB2.det = 2 := by simp [cartanB2, det_fin_two]
    have g2 : cartanG2.det = 1 := by simp [cartanG2, det_fin_two]
    have d4 : cartanD4.det = 4 := by
      simp [cartanD4, det_succ_row_zero, Fin.sum_univ_succ] <;> rfl
    have f4 : cartanF4.det = 1 := by
      simp [cartanF4, det_succ_row_zero, Fin.sum_univ_succ] <;> rfl
    refine ⟨b2, ?_, d4, ?_, g2, ?_, f4, ?_⟩ <;> rw [perfect_iff] <;> simp [b2, d4, g2, f4]
