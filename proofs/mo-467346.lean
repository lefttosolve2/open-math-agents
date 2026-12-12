import OMAStatements.S_mo_467346
import Mathlib.Analysis.Calculus.Deriv.Pow
namespace OMAProof_mo_467346
open OMA.S_mo_467346 Real Set Filter
noncomputable section

lemma mode {T w : ℝ} {a b f F : ℝ → ℝ} (h0 : F 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt a (w*b t) t ∧ HasDerivAt b (f t - w*a t) t ∧
      HasDerivAt F (f t^2) t) (t : ℝ) (ht : t ∈ Icc 0 T) :
    a t^2 + b t^2 ≤ exp T * (a 0^2 + b 0^2 + F T) := by
  let g := fun s => exp (-s) * (a s^2 + b s^2) - F s
  have hder (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt g (exp (-s) * (2*b s*f s - a s^2 - b s^2) - f s^2) s := by
    obtain ⟨ha,hb,hF⟩ := hd s hs
    exact (((hasDerivAt_id' s).neg.exp.mul ((ha.pow 2).add (hb.pow 2))).sub hF).congr_deriv
      (by norm_num; ring)
  have hanti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs' : s ∈ Icc 0 T := interior_subset hs
    rw [(hder s hs').deriv]
    have hle : 2*b s*f s - a s^2 - b s^2 ≤ f s^2 := by
      nlinarith [sq_nonneg (f s - b s), sq_nonneg (a s)]
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hle (exp_pos _).le).trans
      (mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs'.1))))
  have hmono : MonotoneOn F (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).2.2.continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).2.2.differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hd s (interior_subset hs)).2.2.deriv]
    exact sq_nonneg _
  have hh := hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [g,neg_zero,exp_zero,one_mul,h0,sub_zero] at hh
  have hf := hmono ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  have hb : exp (-T) * (a t^2 + b t^2) ≤ a 0^2 + b 0^2 + F T := by
    apply (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg ht.2)) (by positivity)).trans
    linarith
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hb
  exact hb

lemma pyth {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : ℕ → H)
    (h : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0) (s : Finset ℕ) :
    ‖∑ i ∈ s, v i‖^2 = ∑ i ∈ s, ‖v i‖^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi,real_inner_self_eq_norm_sq]
  exact fun j _ hj => h i j (Ne.symm hj)

end
end OMAProof_mo_467346


open OMA.S_mo_467346 OMAProof_mo_467346 Real Set Filter
theorem OMA.solution : type_of% @OMA.S_mo_467346.main := by
  intro H _ _ _ T ω a b f F Y h0 hd hy horth hs
  have tail (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) :
      dist (trunc Y n t) (trunc Y m t) ^ 2 ≤ exp T * ∑ i ∈ Finset.Ico m n, cost a b F T i := by
    unfold trunc
    rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ hmn,pyth (fun i => Y i t)
      (fun i j hij => horth i j hij t ht),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hy i t ht]
    exact mode (h0 i) (hd i) t ht
  refine ⟨tail,?_⟩
  have hu : UniformCauchySeqOn (trunc Y) atTop (Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
      (hs.hasSum.tendsto_sum_nat.const_mul (exp T)).cauchySeq (ε^2) (by positivity)
    have key (m n : ℕ) (hm : N ≤ m) (hn : N ≤ n) (hle : m ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) :
        dist (trunc Y n t) (trunc Y m t) < ε := by
      have h := hN n hn m hm
      rw [Real.dist_eq,abs_lt] at h
      have hq := tail m n hle t ht
      rw [Finset.sum_Ico_eq_sub _ hle,mul_sub] at hq
      have hh := hq.trans_lt h.2
      nlinarith [dist_nonneg (x := trunc Y n t) (y := trunc Y m t)]
    refine ⟨N,fun m hm n hn t ht => ?_⟩
    rcases le_total n m with le|le
    · exact key n m hn hm le t ht
    · rw [dist_comm]
      exact key m n hm hn le t ht
  refine ⟨fun t => limUnder atTop (fun i => trunc Y i t), hu.tendstoUniformlyOn_of_tendsto ?_⟩
  intro t ht
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (hu.cauchySeq ht)
  simpa only [hz.limUnder_eq] using hz


