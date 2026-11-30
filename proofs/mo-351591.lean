import OMAStatements.S_mo_351591
import Mathlib

namespace OMA.P_mo_351591
open Matrix OMA.S_mo_351591

variable {n : ℕ}

theorem rank_eq_trace (M : Matrix (Fin n) (Fin n) ℝ) (h : M * M = M) :
    (M.rank : ℝ) = M.trace := by
  have hid : IsIdempotentElem (Matrix.toLin' M) := by
    show Matrix.toLin' M * Matrix.toLin' M = Matrix.toLin' M
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hid).trace]
  rfl

theorem dvec (p x y : Fin n → ℝ) :
    diagonal p * vecMulVec x y = vecMulVec (fun i => p i * x i) y := by
  ext i j; simp [diagonal_mul, vecMulVec_apply, mul_assoc]

theorem vecd (x y p : Fin n → ℝ) :
    vecMulVec x y * diagonal p = vecMulVec x (fun j => y j * p j) := by
  ext i j; simp [mul_diagonal, vecMulVec_apply, mul_assoc]

theorem vv (x y z w : Fin n → ℝ) :
    vecMulVec x y * vecMulVec z w = (y ⬝ᵥ z) • vecMulVec x w := by
  rw [vecMulVec_mul_vecMulVec]; ext i j; simp [vecMulVec_apply]; ring

theorem smul_vv (c : ℝ) (x y : Fin n → ℝ) : vecMulVec (c • x) y = c • vecMulVec x y := by
  ext i j; simp [vecMulVec_apply, mul_assoc]

theorem vv_smul (c : ℝ) (x y : Fin n → ℝ) : vecMulVec x (c • y) = c • vecMulVec x y := by
  ext i j; simp [vecMulVec_apply]; ring

theorem frob_sub (x y : Fin n → ℝ) :
    frobSq (vecMulVec x x - vecMulVec y y) = (x ⬝ᵥ x) ^ 2 - 2 * (x ⬝ᵥ y) ^ 2 + (y ⬝ᵥ y) ^ 2 := by
  unfold frobSq
  have e : ∀ i j, (vecMulVec x x - vecMulVec y y) i j = x i * x j - y i * y j := by
    intro i j; simp [Matrix.sub_apply, vecMulVec_apply]
  simp only [e]
  rw [dotProduct, dotProduct, dotProduct, sq, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem frob_smul (c : ℝ) (x : Fin n → ℝ) :
    frobSq (c • vecMulVec x x) = c ^ 2 * (x ⬝ᵥ x) ^ 2 := by
  unfold frobSq
  have e : ∀ i j, (c • vecMulVec x x) i j = c * (x i * x j) := by
    intro i j; simp [Matrix.smul_apply, vecMulVec_apply]
  simp only [e]
  rw [dotProduct, sq (∑ i, x i * x i), Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end OMA.P_mo_351591

open Matrix OMA.S_mo_351591 OMA.P_mo_351591 in
theorem OMA.solution : type_of% @OMA.S_mo_351591.main := by
  intro n k hk1 hkn c
  classical
  set b : ℝ := 1 / (|c| + 2) with hbdef
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by
    rw [hbdef, div_le_one (by positivity)]; linarith [abs_nonneg c]
  set a : ℝ := Real.sqrt (1 - b ^ 2) with hadef
  have ha2 : a ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  set i0 : Fin n := ⟨0, by omega⟩
  set ik : Fin n := ⟨k, hkn⟩
  have hne : i0 ≠ ik := by
    intro h; have := congrArg Fin.val h; simp [i0, ik] at this; omega
  set e0 : Fin n → ℝ := Pi.single i0 1
  set ek : Fin n → ℝ := Pi.single ik 1
  set u : Fin n → ℝ := a • e0 + b • ek
  set p : Fin n → ℝ := fun i => if i.val < k then 1 else 0
  have d00 : e0 ⬝ᵥ e0 = 1 := by simp [e0]
  have dkk : ek ⬝ᵥ ek = 1 := by simp [ek]
  have d0k : e0 ⬝ᵥ ek = 0 := by simp [e0, ek, Pi.single_apply, hne.symm]
  have dk0 : ek ⬝ᵥ e0 = 0 := by rw [dotProduct_comm]; exact d0k
  have duu : u ⬝ᵥ u = 1 := by
    simp only [u, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, d00, dkk,
      d0k, dk0, smul_eq_mul]; nlinarith
  have d0u : e0 ⬝ᵥ u = a := by
    simp only [u, dotProduct_add, dotProduct_smul, d00, d0k, smul_eq_mul]; ring
  have du0 : u ⬝ᵥ e0 = a := by rw [dotProduct_comm]; exact d0u
  have pe0 : (fun i => p i * e0 i) = e0 := by
    funext i; by_cases h : i = i0
    · subst h; simp [p, e0, i0]; omega
    · simp [e0, Pi.single_apply, h]
  have pu : (fun i => p i * u i) = a • e0 := by
    funext i
    by_cases h : i = i0
    · subst h; simp [p, u, e0, ek, i0, Pi.single_apply, hne]; omega
    · by_cases h' : i = ik
      · subst h'; simp [p, u, e0, ek, ik, Pi.single_apply, Ne.symm hne]
      · simp [p, u, e0, ek, Pi.single_apply, h, h']
  have e0p : (fun j => e0 j * p j) = e0 := by
    funext j; rw [mul_comm]; exact congrFun pe0 j
  have up : (fun j => u j * p j) = a • e0 := by
    funext j; rw [mul_comm]; exact congrFun pu j
  set P : Matrix (Fin n) (Fin n) ℝ := diagonal p
  set E := vecMulVec e0 e0
  set U := vecMulVec u u
  have PP : P * P = P := by
    simp only [P, diagonal_mul_diagonal]; congr 1; funext i; simp only [p]; split_ifs <;> simp
  have PE : P * E = E := by simp only [P, E, dvec, pe0]
  have EP : E * P = E := by simp only [E, P, vecd, e0p]
  have PU : P * U = a • vecMulVec e0 u := by simp only [P, U, dvec, pu, smul_vv]
  have UP : U * P = a • vecMulVec u e0 := by simp only [U, P, vecd, up, vv_smul]
  have EE : E * E = E := by simp only [E, vv, d00, one_smul]
  have EU : E * U = a • vecMulVec e0 u := by simp only [E, U, vv, d0u]
  have UE : U * E = a • vecMulVec u e0 := by simp only [E, U, vv, du0]
  have UU : U * U = U := by simp only [U, vv, duu, one_smul]
  have trP : P.trace = k := by
    simp only [P, trace_diagonal, p]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (1 : ℝ) else 0) n, Finset.sum_boole]
    have : (Finset.range n).filter (· < k) = Finset.range k := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  refine ⟨P, P - E + U, PP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sub_mul, add_mul, mul_sub, mul_add, PP, PE, PU, EP, EE, EU, UP, UE, UU]
    abel
  · simp [P]
  · simp only [transpose_add, transpose_sub, P, E, U, diagonal_transpose, transpose_vecMulVec]
  · have := rank_eq_trace P PP
    rw [trP] at this; exact_mod_cast this
  · have hQQ : (P - E + U) * (P - E + U) = P - E + U := by
      simp only [sub_mul, add_mul, mul_sub, mul_add, PP, PE, PU, EP, EE, EU, UP, UE, UU]
      abel
    have := rank_eq_trace (P - E + U) hQQ
    rw [trace_add, trace_sub, trP, trace_vecMulVec, trace_vecMulVec, d00, duu] at this
    have h2 : ((P - E + U).rank : ℝ) = k := by rw [this]; ring
    exact_mod_cast h2
  · have hPQ : P - (P - E + U) = E - U := by abel
    have hmid : P * (E - U) * P = b ^ 2 • E := by
      have hVP : vecMulVec e0 u * P = a • E := by simp only [P, E, vecd, up, vv_smul]
      rw [mul_sub, sub_mul, PE, EP, PU, smul_mul_assoc, hVP, smul_smul,
        show a * a = 1 - b ^ 2 by nlinarith, sub_smul, one_smul]
      abel
    rw [hPQ, hmid, frob_smul, frob_sub, d00, d0u, duu]
    have hc : c * b ^ 2 < 2 := by
      have h1 : c * b ^ 2 ≤ |c| * b ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have h2 : |c| * b ^ 2 ≤ |c| * b := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg c); nlinarith
      have h3 : |c| * b < 1 := by
        rw [hbdef, mul_one_div, div_lt_one (by positivity)]; linarith
      linarith
    nlinarith [sq_nonneg b, mul_pos hb0 hb0]
