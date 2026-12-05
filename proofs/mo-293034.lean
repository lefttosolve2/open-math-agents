import OMAStatements.S_mo_293034

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_293034.main := by
  intro a b c n u v hn
  let f : ℂ[X] := X^n + C a
  let g : ℂ[X] := X^(n*u+1) + C b * X^(n*v) + C c
  let d := (-a)^u
  let e := b * (-a)^v + c
  let L : ℂ[X] := C d * X + C e
  change f.resultant g = e^n + (-1)^n * a * d^n
  have hf : f.natDegree = n := natDegree_X_pow_add_C
  have hm : f.Monic := monic_X_pow_add_C _ (Nat.ne_of_gt hn)
  have hL : L.natDegree ≤ 1 := by
    unfold L
    exact natDegree_add_le_of_degree_le (by compute_degree) (by simp)
  have hsame : f.resultant g = f.resultant L n 1 := by
    rw [← hf, resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
      resultant_eq_prod_eval _ _ _ hL (IsAlgClosed.splits _),
      hm.leadingCoeff, one_pow, one_mul, one_pow, one_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro z hz
    have hz0 : f.eval z = 0 := (mem_roots hm.ne_zero).mp hz
    have hzpow : z^n = -a := by
      change (X^n + C a).eval z = 0 at hz0
      simp at hz0
      linear_combination hz0
    simp [g, L, d, e, pow_add, pow_mul, hzpow]
    ring
  rw [hsame]
  by_cases hd : d = 0
  · have hl : L = C e := by rw [show L = C d * X + C e by rfl, hd]; simp
    rw [hl, resultant_C_right, ← hf, hm.coeff_natDegree, hd, hf]
    simp [Nat.ne_of_gt hn]
  have hL' : L = C d * (X + C (e / d)) := by
    simp only [L, mul_add, ← map_mul]
    rw [mul_div_cancel₀ _ hd]
  rw [hL', resultant_C_mul_right, resultant_X_add_C_right _ _ _ hf.le]
  simp only [f, eval_add, eval_pow, eval_X, eval_C]
  have hc : d ^ n * (-(e / d)) ^ n * (-1) ^ n = e ^ n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  calc
    _ = d ^ n * (-(e / d)) ^ n * (-1) ^ n + (-1) ^ n * a * d ^ n := by ring
    _ = _ := by rw [hc]
