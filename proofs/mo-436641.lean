import OMAStatements.S_mo_436641

open Filter Topology

lemma OMA.prod_lower {ι : Type*} (S : Finset ι) (g x : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hgx : ∀ i, 1 - x i ≤ g i) : 1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hP : 0 ≤ ∏ i ∈ S, g i := Finset.prod_nonneg (fun i _ => hg i)
    have hs : 0 ≤ ∑ i ∈ S, x i := Finset.sum_nonneg (fun i _ => hx0 i)
    have h1 := hx0 a; have h2 := hx1 a; have h3 := hgx a; have h4 := hg a
    nlinarith [mul_le_mul_of_nonneg_right h3 hP, mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h2)]

lemma OMA.prime_ge (m : ℕ) : m + 1 ≤ Nat.nth Nat.Prime m := by
  have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction m with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ m ih =>
    have h : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m+1) := hs (Nat.lt_succ_self m)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_436641.main := by
  intro σ hσ ε hε
  set f : ℕ → ℝ := fun m => ((m:ℝ) + 1) ^ (-σ) with hf
  have hfs : Summable f := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
    simpa [f] using this
  have hf0 : ∀ m, 0 ≤ f m := fun m => by positivity
  set δ : ℝ := min (ε / 2) (Real.log (1 + ε) / 2) with hδ
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hδpos : 0 < δ := by positivity
  have hT := (tendsto_sum_nat_add f).eventually (gt_mem_nhds hδpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hT
  refine ⟨N, fun n hn t => ?_⟩
  set a : ℕ → ℝ := fun k => ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^
        (-((σ : ℂ) + t * Complex.I))‖ with ha
  set x : ℕ → ℝ := fun k => ((Nat.nth Nat.Prime (k + n) : ℕ) : ℝ) ^ (-σ) with hx
  have hpos : ∀ k, 0 < Nat.nth Nat.Prime (k + n) := fun k => by
    have := OMA.prime_ge (k+n); omega
  have hnorm : ∀ k, ‖(Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ = x k := by
    intro k
    rw [Complex.norm_natCast_cpow_of_pos (hpos k)]
    simp [x]
  have hx0 : ∀ k, 0 ≤ x k := fun k => by positivity
  have hxf : ∀ k, x k ≤ f (k + n) := by
    intro k
    simp only [x, f]
    have h1 := OMA.prime_ge (k+n)
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    exact_mod_cast h1
  have hx1 : ∀ k, x k ≤ 1 := by
    intro k
    simp only [x]
    apply Real.rpow_le_one_of_one_le_of_nonpos _ (by linarith)
    have := hpos k
    exact_mod_cast this
  have hup : ∀ k, a k ≤ 1 + x k := by
    intro k
    simp only [a]; rw [← hnorm k]
    calc _ ≤ ‖(1:ℂ)‖ + _ := norm_sub_le _ _
      _ = _ := by simp
  have hlow : ∀ k, 1 - x k ≤ a k := by
    intro k
    simp only [a]; rw [← hnorm k]
    have := norm_sub_norm_le (1:ℂ) ((Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I)))
    simpa using this
  have ha0 : ∀ k, 0 ≤ a k := fun k => norm_nonneg _
  have hfsn : Summable (fun k => f (k + n)) := (summable_nat_add_iff n).mpr hfs
  have hxs : Summable x := Summable.of_nonneg_of_le hx0 hxf hfsn
  have hTn : ∑' k, x k < δ :=
    lt_of_le_of_lt (hxs.tsum_le_tsum hxf hfsn) (hN n hn)
  have hSle : ∀ S : Finset ℕ, ∑ k ∈ S, x k ≤ ∑' k, x k :=
    fun S => hxs.sum_le_tsum S (fun k _ => hx0 k)
  show |(∏' k, a k) - 1| < ε
  by_cases hm : Multipliable a
  · have hlim := hm.hasProd
    have lower : 1 - ∑' k, x k ≤ ∏' k, a k := by
      apply ge_of_tendsto hlim
      refine Eventually.of_forall (fun S => ?_)
      exact le_trans (by linarith [hSle S]) (OMA.prod_lower S a x ha0 hx0 hx1 hlow)
    have upper : ∏' k, a k ≤ Real.exp (∑' k, x k) := by
      apply le_of_tendsto hlim
      refine Eventually.of_forall (fun S => ?_)
      calc ∏ k ∈ S, a k ≤ ∏ k ∈ S, Real.exp (x k) :=
            Finset.prod_le_prod (fun k _ => ha0 k)
              (fun k _ => le_trans (hup k) (by linarith [Real.add_one_le_exp (x k)]))
        _ = Real.exp (∑ k ∈ S, x k) := (Real.exp_sum _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (hSle S)
    have h1 : Real.exp (∑' k, x k) < 1 + ε := by
      calc Real.exp (∑' k, x k) < Real.exp (Real.log (1 + ε)) := by
            apply Real.exp_lt_exp.mpr
            have : δ ≤ Real.log (1 + ε) / 2 := min_le_right _ _
            linarith
        _ = 1 + ε := Real.exp_log (by linarith)
    have h2 : δ ≤ ε / 2 := min_le_left _ _
    rw [abs_lt]; constructor <;> linarith
  · rw [tprod_eq_one_of_not_multipliable hm]; simpa using hε
