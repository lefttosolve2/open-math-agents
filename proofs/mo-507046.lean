import OMAStatements.S_mo_507046

open OMA.S_mo_507046 hiding main
open scoped ContDiff

namespace MO507046Proof

private lemma along {n : ℕ} (x : Point n) (i : Fin n) (t : ℝ) :
    radiusSq (Function.update x i (x i + t)) =
      (∑ j ∈ Finset.univ.erase i, x j ^ 2) + (x i + t)^2 := by
  unfold radiusSq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma op_quad {n : ℕ} (a b c : ℝ) (x : Point n) :
    ellipticOp a (fun y => b * radiusSq y + c) x = -a * (n * (2 * b)) := by
  have h (i : Fin n) : iteratedDeriv 2 (fun t : ℝ => b * radiusSq (Function.update x i (x i + t)) + c) 0 = 2*b := by
    simp_rw [along]
    let s := ∑ j ∈ Finset.univ.erase i, x j ^ 2
    change iteratedDeriv 2 (fun t : ℝ => b * (s + (x i + t)^2) + c) 0 = _
    have hd : deriv (fun t : ℝ => b * (s + (x i + t)^2) + c) = fun t => 2*b*(x i+t) := by
      funext t
      convert ((((((hasDerivAt_id t).const_add (x i)).pow 2).const_add s).const_mul b).add_const c).deriv using 1 <;> simp <;> ring
    rw [show 2 = (1 : ℕ) + 1 by rfl, iteratedDeriv_succ', hd, iteratedDeriv_one]
    convert (((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul (2*b)).deriv using 1 <;> simp
  simp [ellipticOp, h]

end MO507046Proof

theorem OMA.solution : type_of% @OMA.S_mo_507046.main := by
  intro n hn a b ha hab
  have hs : ContDiff ℝ ∞ (radiusSq (n := n)) := by unfold radiusSq; fun_prop
  refine ⟨fun x => b * radiusSq x + 0, fun x => a * radiusSq x + (b-a),
    (contDiff_const.mul hs).add contDiff_const, (contDiff_const.mul hs).add contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro x _
    have hx : 0 ≤ radiusSq x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact ⟨add_nonneg (mul_nonneg (ha.trans hab).le hx) le_rfl,
      add_nonneg (mul_nonneg ha.le hx) (sub_nonneg.mpr hab.le)⟩
  · intro x hx
    change a * radiusSq x + (b-a) ≤ b * radiusSq x + 0
    rw [hx]
    linarith
  · intro x _
    simp only [MO507046Proof.op_quad]
    apply le_of_eq; ring
  · refine ⟨0, ?_, ?_⟩ <;> simp [radiusSq] <;> linarith
