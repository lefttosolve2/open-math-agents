import OMAStatements.S_mo_407892
import Mathlib

namespace MO407892

abbrev H := lp (fun _ : ℕ => ℝ) 2

noncomputable def e : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)

theorem inner_e (v : H) (n : ℕ) : inner ℝ v (e n) = v n := by
  rw [real_inner_comm, ← e.repr_apply_apply]
  rfl

theorem e_zero : e 0 = lp.single 2 0 (1 : ℝ) := by
  classical
  rw [← e.repr_symm_single]
  rfl

theorem e_zero_apply (n : ℕ) : (e 0 : H) n = if n = 0 then 1 else 0 := by
  classical
  rw [e_zero, lp.single_apply, Pi.single_apply]

theorem summ_sq : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.congr (fun n => ?_)
  push_cast
  rw [div_pow, one_pow]

theorem w_mem : Memℓp (fun n : ℕ => 1 / ((n : ℝ) + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine summ_sq.congr (fun n => ?_)
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]

noncomputable def w : H := ⟨fun n : ℕ => 1 / ((n : ℝ) + 1), w_mem⟩

theorem w_apply (n : ℕ) : (w : H) n = 1 / ((n : ℝ) + 1) := rfl

noncomputable def Rf : H ≃ₗᵢ[ℝ] H := (Submodule.span ℝ {w}).reflection

noncomputable def b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (Rf.trans e.repr)

theorem inner_b (v : H) (n : ℕ) : inner ℝ v (b n) = (Rf v : H) n := by
  rw [real_inner_comm, ← b.repr_apply_apply]
  rfl

theorem w_ne : w ≠ 0 := by
  intro h
  have := congrArg (fun f : H => f 0) h
  simp [w_apply] at this

theorem coeff (n : ℕ) : (Rf (e 0) : H) n =
    2 * (1 / ‖w‖ ^ 2) * (1 / ((n : ℝ) + 1)) - (if n = 0 then 1 else 0) := by
  rw [Rf, Submodule.reflection_apply, Submodule.starProjection_singleton, two_nsmul]
  simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [e_zero_apply, inner_e, w_apply, w_apply]
  norm_num
  ring

end MO407892

open MO407892 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407892.main) := by
  intro h
  obtain ⟨β, hβ, hβs, R, hR, hsub⟩ := h H e b (fun n => 1 / ((n : ℝ) + 1))
    (fun n => by positivity) summ_sq 1 one_pos
  have hmem : e 0 ∈ OMA.S_mo_407892.ellipsoid e (fun n => 1 / ((n : ℝ) + 1)) 1 := by
    have hf : (fun n => (inner ℝ (e 0) (e n)) ^ 2 / (1 / ((n : ℝ) + 1)) ^ 2) =
        fun n => if n = 0 then (1 : ℝ) else 0 := by
      funext n
      rw [inner_e, e_zero_apply]
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
    refine ⟨?_, ?_⟩
    · rw [hf]; exact (hasSum_ite_eq 0 (1 : ℝ)).summable
    · rw [hf, (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq]
  have h2 := (hsub hmem).1
  set K : ℝ := 2 * (1 / ‖w‖ ^ 2) with hK
  have hKpos : 0 < K := by
    have := norm_pos_iff.2 w_ne
    positivity
  set c : ℕ → ℝ := fun n => (Rf (e 0) : H) n with hc
  have hci : ∀ n, inner ℝ (e 0) (b n) = c n := fun n => inner_b _ _
  simp only [hci] at h2
  have habs : Summable (fun n => |c n|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) ((h2.add hβs).div_const 2)
    have hb := hβ n
    have key : |c n| / β n * β n = |c n| := by field_simp
    have hsq : c n ^ 2 / β n ^ 2 = (|c n| / β n) ^ 2 := by rw [div_pow, sq_abs]
    rw [hsq]
    nlinarith [sq_nonneg (|c n| / β n - β n)]
  have hdel : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) := (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hw : Summable (fun n : ℕ => K * (1 / ((n : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (habs.add hdel)
    have := coeff n
    have h3 : c n = K * (1 / ((n : ℝ) + 1)) - (if n = 0 then 1 else 0) := by rw [hc]; simp only; rw [this]
    have h4 := le_abs_self (c n)
    linarith
  have hw' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    have := hw.mul_left (1 / K)
    refine this.congr (fun n => ?_)
    field_simp
  have : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine hw'.congr (fun n => ?_)
    push_cast
    ring
  exact Real.not_summable_one_div_natCast this
