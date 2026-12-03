import OMAStatements.S_arxiv_2309_05473

open Real Finset Filter OMA.S_arxiv_2309_05473
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_05473.main := by
  intro N w hN hw
  let A := ∑ i, w i
  have hA : 0 < A := by
    let i : Fin N := ⟨0,hN⟩
    exact (hw i).trans_le (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i))
  let a : ℝ := A
  let W := ∑ i, (w i : ℝ) * log (w i)
  let L := ∑ i, log (w i : ℝ)
  let b := log (2 * π) / 2
  have hsum : ∑ i, (w i : ℝ) = a := by dsimp [a,A]; norm_cast
  let r (n : ℕ) := log (Stirling.stirlingSeq n) - log (√π)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := ((continuousAt_log (Real.sqrt_pos_of_pos Real.pi_pos).ne').tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi).sub (tendsto_const_nhds (x := log (√π)))
    simpa [r,Function.comp_def] using h
  have hscale (s : ℕ) (hs : 0 < s) : Tendsto (fun k : ℕ => r (k*s)) atTop (𝓝 0) := by
    apply hr.comp
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    exact Nat.le_mul_of_pos_right _ hs
  have hf (m : ℕ) (hm : 0 < m) :
      log (m.factorial : ℝ) = r m + ((m : ℝ)+1/2)*log m - m + b := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hh := Stirling.log_stirlingSeq_formula m
    rw [log_mul (by norm_num) hmR.ne', log_div hmR.ne' (exp_pos _).ne', log_exp] at hh
    dsimp [r,b]
    rw [log_sqrt Real.pi_pos.le,log_mul (by norm_num) Real.pi_pos.ne']
    linarith
  have hMul (k s : ℕ) (hk : 0 < k) (hs : 0 < s) :
      log ((k*s).factorial : ℝ) = r (k*s) +
        (((k : ℝ)*(s : ℝ)+1/2)*(log k+log s) - (k : ℝ)*s + b) := by
    rw [hf _ (Nat.mul_pos hk hs),Nat.cast_mul,log_mul (by positivity) (by positivity)]
    ring
  constructor
  · intro d hd
    exact if_neg hd
  have hLim : Tendsto (fun k : ℕ => r (k*A) - ∑ i, r (k*w i)) atTop (𝓝 0) := by
    have hs : Tendsto (fun k : ℕ => ∑ i, r (k*w i)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (univ : Finset (Fin N)) (fun i _ => hscale (w i) (hw i))
    simpa using (hscale A hA).sub hs
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  change r (k*A) - (∑ i, r (k*w i)) = log (c w (k*A)) - rhs w k
  have hlog :
      log (c w (k*A)) = log ((k*A).factorial : ℝ) - ∑ i, log ((k*w i).factorial : ℝ) := by
    unfold c
    change log (if A ∣ k*A then (↑(k*A).factorial : ℝ) /
      (∏ i, ((w i*(k*A/A)).factorial : ℝ)) else 0) = _
    rw [if_pos (dvd_mul_left A k), Nat.mul_div_cancel _ hA,
      log_div (by positivity) (by positivity), log_prod (fun _ _ => by positivity)]
    congr 1
    exact sum_congr rfl (fun i _ => by rw [Nat.mul_comm (w i) k])
  have hs : (∑ i : Fin N, (((k : ℝ)*(w i : ℝ)+1/2)*(log k+log (w i)) -
        (k : ℝ)*(w i) + b)) =
      ((k : ℝ)*a+(N : ℝ)/2)*log k + (k : ℝ)*W + L/2 - (k : ℝ)*a + N*b := by
    calc
      _ = ∑ i : Fin N, ((k*log k)*(w i : ℝ) + ((1:ℝ)/2)*log k +
          (k : ℝ)*((w i : ℝ)*log (w i)) + (1/2)*log (w i) - (k : ℝ)*(w i) + b) := by
        exact sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,hsum,W,L]
        ring
  have ha : 0 < a := by change (0:ℝ) < (A:ℝ); exact_mod_cast hA
  have hlogs :
      (∑ i, log ((k*w i).factorial : ℝ)) =
        (∑ i, r (k*w i)) +
        ∑ i : Fin N, (((k : ℝ)*(w i : ℝ)+1/2)*(log k+log (w i)) - (k : ℝ)*(w i) + b) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => hMul k (w i) hk (hw i))
  rw [hlog,hMul k A hk hA,hlogs,hs]
  unfold rhs
  dsimp only
  rw [hsum,log_mul (by positivity) ha.ne']
  change _ = r (k*A) + _ - _ -
    ((k : ℝ)*a * (log a - (1/a)*W) - ((N:ℝ)-1)/2*(log k+log a)
      + (1+((N:ℝ)-1))/2*log a - ((N:ℝ)-1)/2*log (2*π) - (1/2)*L)
  dsimp [b]
  field_simp [ha.ne']
  ring
