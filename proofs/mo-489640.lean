import OMAStatements.S_mo_489640

open OMA.S_mo_489640 Filter Topology Function
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  let r (n : ℕ) : ℝ := 1/(n+2 : ℝ)
  let c (n : ℕ) : ℝ := -1 + (-1 : ℝ)^n*r n
  let u (n : ℕ) (x : ℝ) := 1-Real.exp (-(n+1 : ℝ)*x^2)
  let f (n : ℕ) (p : Plane) : Plane := (c n*p.1,u n p.1)
  have hr (n : ℕ) : 0 < r n ∧ r n < 1 := by
    exact ⟨one_div_pos.mpr (by positivity), (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hcl (n : ℕ) : c n < 0 := by
    have h : |(-1 : ℝ)^n * r n| < 1 := by
      simpa [abs_mul, abs_pow, abs_of_pos (hr n).1] using (hr n).2
    unfold c
    linarith [(abs_lt.mp h).2]
  have hrl : Tendsto r atTop (𝓝 0) := by
    simpa [r,Nat.cast_add,add_assoc,one_add_one_eq_two] using
      ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hclim : Tendsto c atTop (𝓝 (-1)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa [c,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (hr _).1] using hrl
  have hu0 (n : ℕ) : u n 0 = 0 := by simp [u]
  have huu (n : ℕ) : Continuous (u n) := by unfold u; fun_prop
  have hui (n k : ℕ) (p : Plane) : ((f n)^[k] p).1 = c n^k*p.1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', show (f n ((f n)^[k] p)).1 = c n*((f n)^[k] p).1 from rfl,
        ih,pow_succ',mul_assoc]
  have hui' (n k : ℕ) (p : Plane) : ((f n)^[k+1] p).2 = u n (c n^k*p.1) := by
    rw [Function.iterate_succ_apply']
    change u n (((f n)^[k] p).1) = _
    rw [hui]
  have hfixed (g : Plane → Plane) (d : ℝ) (h : ∀ p, (g p).1 = d*p.1)
      (hd : d ≠ 1) (h0 : ∀ p, p.1 = 0 → g p = 0) (p : Plane) : g p = p ↔ p = 0 := by
    constructor
    · intro e
      have he := congrArg Prod.fst e
      rw [h] at he
      have hh : (d-1)*p.1 = 0 := by linear_combination he
      have hp := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hd)
      exact e.symm.trans (h0 p hp)
    · rintro rfl
      exact h0 0 rfl
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold f u
    fun_prop
  · intro p
    have hf1 := hclim.mul_const p.1
    have hf2 : Tendsto (fun n => u n p.1) atTop (𝓝 (limitMap p).2) := by
      by_cases h : p.1 = 0
      · simp [limitMap,h,hu0]
      · have hneg : -(p.1)^2 < 0 := neg_neg_of_pos (sq_pos_of_ne_zero h)
        have hbase : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have hz : Tendsto (fun n : ℕ => -(n+1 : ℝ)*p.1^2) atTop atBot := by
          convert hbase.const_mul_atTop_of_neg hneg using 1
          funext k
          ring
        simpa [u,limitMap,h] using (Real.tendsto_exp_atBot.comp hz).const_sub 1
    simpa [f,limitMap] using hf1.prodMk_nhds hf2
  · intro h
    let p (n : ℕ) : Plane := (1/(n+1 : ℝ),0)
    have hp : Tendsto p atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    have hy := continuous_snd.continuousAt.tendsto.comp (h.tendsto.comp hp)
    have hy' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      have e (n : ℕ) : (limitMap (p n)).2 = 1 := by
        have hn : 1/(n+1 : ℝ) ≠ 0 := by positivity
        change (if 1/(n+1 : ℝ) = 0 then 0 else 1) = 1
        rw [if_neg hn]
      have hzero : (limitMap (0 : Plane)).2 = 0 := by simp [limitMap]
      rw [hzero] at hy
      exact hy.congr' (.of_forall e)
    exact one_ne_zero (tendsto_nhds_unique hy' tendsto_const_nhds).symm
  · intro p
    refine hfixed limitMap (-1) ?_ (by norm_num) ?_ p
    · intro x
      change -x.1 = -1 * x.1
      ring
    · intro x hx
      simp [limitMap,hx]
  · intro n
    exact hfixed (f n) (c n) (fun _ => rfl) (by linarith [hcl n]) (by
      intro p hp
      simp [f,hp,hu0])
  · intro n
    ext p
    simp only [stable, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    have h : |c (2*n)| < 1 := by
      rw [abs_of_neg (hcl _)]
      unfold c
      rw [pow_mul, show (-1 : ℝ)^2 = 1 by norm_num, one_pow, one_mul]
      linarith [(hr (2*n)).1]
    have H := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).mul_const p.1
    have h1 : Tendsto (fun k : ℕ => ((f (2*n))^[k] p).1) atTop (𝓝 0) := by simpa only [hui,zero_mul] using H
    have h2 : Tendsto (fun k : ℕ => ((f (2*n))^[k] p).2) atTop (𝓝 0) := by
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [hui',hu0,zero_mul,Function.comp_def] using ((huu _).continuousAt.tendsto.comp H)
    exact h1.prodMk_nhds h2
  · intro n
    ext p
    change Tendsto (fun k : ℕ => ((f (2*n+1))^[k] p)) atTop (𝓝 0) ↔ p.1 = 0
    constructor
    · intro h
      have H := continuous_fst.continuousAt.tendsto.comp h
      have hh : Tendsto (fun k : ℕ => |c (2*n+1)|^k * |p.1|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, hui, abs_mul, abs_pow, abs_zero, Prod.fst_zero] using H.abs
      have hc : 1 ≤ |c (2*n+1)| := by
        rw [abs_of_neg (hcl _)]
        unfold c
        rw [pow_succ, pow_mul, show (-1 : ℝ)^2 = 1 by norm_num,one_pow,one_mul]
        linarith [(hr (2*n+1)).1]
      have hp : |p.1| ≤ 0 := ge_of_tendsto' hh fun k =>
        le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hc)
      exact abs_eq_zero.mp (le_antisymm hp (abs_nonneg _))
    · intro h
      apply (tendsto_add_atTop_iff_nat 1).mp
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Plane)) atTop (𝓝 0)) using 1
      funext k
      apply Prod.ext
      · rw [hui, h, mul_zero]
        rfl
      · rw [hui', h, mul_zero, hu0]
        rfl
