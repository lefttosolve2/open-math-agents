import FormalConjectures.Wikipedia.MeanValueProblem

/-! Integral-free Multiset proof of Tischler's real-roots mean value bound. -/

open Polynomial Set Multiset Real

private lemma mprod_le {A : ℝ} (hA : 0 < A) (m : Multiset ℝ) (h : ∀ x ∈ m, 0 ≤ x) :
    m.prod ≤ A ^ m.card * exp (m.sum / A - m.card) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons x m ih =>
    simp only [prod_cons, card_cons, sum_cons, pow_succ', Nat.cast_add, Nat.cast_one]
    have h1 : x ≤ A * exp (x / A - 1) := by
      rw [mul_comm, ← div_le_iff₀ hA]; linarith [add_one_le_exp (x / A - 1)]
    refine (mul_le_mul h1 (ih fun y hy => h y (mem_cons_of_mem hy))
      (Multiset.prod_nonneg fun y hy => h y (mem_cons_of_mem hy)) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← exp_add]; congr 2; ring

private lemma le_of_d {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f' t) : f 0 ≤ f 1 :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => h t (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one

private lemma prod_bound {a : Multiset ℝ} (h1 : (1 : ℝ) ∈ a) (hle : ∀ x ∈ a, x ≤ 1)
    (hsum : 0 ≤ a.sum) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (a.map (1 - t * ·)).prod ≤ 1 - t ^ a.card := by
  classical
  set s := a.erase 1
  have hcons : (1 : ℝ) ::ₘ s = a := cons_erase h1
  rw [← hcons, map_cons, prod_cons, mul_one, card_cons,
    show 1 - t ^ (s.card + 1) = (1 - t) * ∑ j ∈ Finset.range (s.card + 1), t ^ j by
      linarith [geom_sum_mul t (s.card + 1)]]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 ht.2)
  rcases Nat.eq_zero_or_pos s.card with h0 | hk
  · simp [card_eq_zero.1 h0]
  have ht0 := ht.1
  set A : ℝ := 1 + t / s.card
  have hA : 0 < A := by dsimp [A]; positivity
  set b := s.map (1 - t * ·)
  have hs1 : b.sum = s.card - t * s.sum := by
    dsimp [b]; induction s using Multiset.induction with | empty => simp | cons x m ih => simp [ih]; ring
  have hmp := mprod_le hA b fun x hx => by
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
    linarith [mul_le_mul_of_nonneg_left (hle u (mem_of_mem_erase hu)) ht0, ht.2]
  have hexp : exp (b.sum / A - s.card) ≤ 1 := by
    rw [exp_le_one_iff, sub_nonpos, div_le_iff₀ hA, hs1,
      show (s.card : ℝ) * A = s.card + t by dsimp [A]; field_simp]
    rw [← hcons, sum_cons] at hsum; nlinarith
  rw [show b.card = s.card from card_map ..] at hmp
  refine (show b.prod ≤ (t / s.card + 1) ^ s.card by
    rw [show t / s.card + 1 = A by dsimp [A]; ring]; nlinarith [pow_nonneg hA.le s.card]).trans ?_
  rw [add_pow]; refine Finset.sum_le_sum fun j _ => ?_
  simp only [one_pow, mul_one, div_pow]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.choose_le_pow s.card j)) (by positivity)).trans_eq
    (by push_cast; exact div_mul_cancel₀ _ (by positivity))

theorem OMA.solution : type_of% @MeanValueProblem.mean_value_problem_of_real_roots := by
  classical
  intro p hp z hz _
  set d := p.derivative
  by_cases h0 : d.eval z = 0
  · exact ⟨z, h0, by simp [h0]⟩
  set s := d.roots
  have hsc : s.card = p.natDegree - 1 := by rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_derivative]
  have hne : s ≠ 0 := fun h => by simp [h] at hsc; omega
  let v (w : ℂ) : ℝ := (w - z).re
  have hreal : ∀ w ∈ s, (v w : ℂ) = w - z := fun w hw => by
    let q := p - C (p.eval z)
    have hq : 0 < q.natDegree := by rw [show q = p - C (p.eval z) from rfl, natDegree_sub_C]; omega
    have him : w.im = z.im := convexHull_min
      (fun x hx => hz x (sub_eq_zero.1 (by simpa [q] using (mem_rootSet.1 hx).2)))
      (convex_hyperplane Complex.imLm.isLinear z.im)
      (rootSet_derivative_subset_convexHull_rootSet (natDegree_pos_iff_degree_pos.1 hq)
        (by rw [show q.derivative = d by simp [q, d], mem_rootSet, coe_aeval_eq_eval]
            exact ⟨derivative_ne_zero.2 (by omega), (mem_roots'.1 hw).2⟩))
    exact Complex.ext (by simp [v]) (by simp [him])
  have hv : ∀ w ∈ s, v w ≠ 0 := fun w hw h =>
    h0 (sub_eq_zero.1 (by rw [← hreal w hw, h, Complex.ofReal_zero]) ▸ (mem_roots'.1 hw).2)
  let u (w : ℂ) : ℝ := (v w)⁻¹
  set r := s.map u
  set σ : ℝ := if 0 ≤ r.sum then 1 else -1
  have hσne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hσs : 0 ≤ σ * r.sum := by dsimp [σ]; split_ifs <;> nlinarith
  obtain ⟨c, hcf, hmax⟩ := Finset.exists_max_image s.toFinset (fun w => σ * u w)
    (by simpa [Finset.nonempty_iff_ne_empty] using hne)
  have hc := mem_toFinset.1 hcf
  have hσp : 0 < σ * u c := lt_of_le_of_ne (by
    by_contra! h
    have hm := sum_le_card_nsmul (r.map (σ * ·)) (σ * u c) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx; obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
      exact hmax w (mem_toFinset.2 hw)
    rw [sum_map_mul_left, map_id', card_map, card_map, nsmul_eq_mul] at hm
    have : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
    nlinarith) (mul_ne_zero hσne (inv_ne_zero (hv c hc))).symm
  set a := r.map (v c * ·)
  have ha1 : (1 : ℝ) ∈ a := mem_map.2 ⟨u c, mem_map.2 ⟨c, hc, rfl⟩, mul_inv_cancel₀ (hv c hc)⟩
  have hale : ∀ x ∈ a, x ≤ 1 := fun x hx => by
    obtain ⟨_, hy, rfl⟩ := mem_map.1 hx; obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
    rw [show v c * u w = σ * u w / (σ * u c) by dsimp [u]; field_simp [hσne, hv c hc, hv w hw]]
    exact (div_le_one hσp).2 (hmax w (mem_toFinset.2 hw))
  have hasum : 0 ≤ a.sum := by
    rw [show a.sum = σ * r.sum / (σ * u c) by
      rw [sum_map_mul_left, map_id', show v c = (u c)⁻¹ by simp [u], ← div_eq_inv_mul,
        ← mul_div_mul_left _ _ hσne]]
    exact div_nonneg hσs hσp.le
  set D : ℂ := c - z
  have hD : D ≠ 0 := by dsimp [D]; rw [← hreal c hc]; exact_mod_cast hv c hc
  set P : ℝ → ℝ := fun t => (a.map (1 - t * ·)).prod
  set φ : ℝ → ℂ := fun t => (p.eval (z + (t : ℂ) * D) - p.eval z) / (d.eval z * D)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφd (t : ℝ) : HasDerivAt φ (P t : ℂ) t := by
    have h1 := HasDerivAt.comp_ofReal (e := fun x : ℂ => p.eval (z + x * D)) <| by
      simpa [Function.comp_def] using
        (p.hasDerivAt (z + (t : ℂ) * D)).comp (t : ℂ) (((hasDerivAt_id _).mul_const D).const_add z)
    have hd : p.derivative.eval (z + (t : ℂ) * D) = d.eval z * (P t : ℂ) := by
      rw [show p.derivative = d from rfl, (IsAlgClosed.splits d).eval_eq_prod_roots,
        (IsAlgClosed.splits d).eval_eq_prod_roots, mul_assoc]; congr 1
      have hPc : (P t : ℂ) = (a.map fun x => ((1 - t * x : ℝ) : ℂ)).prod := by
        simpa [P, Multiset.map_map] using map_multiset_prod (algebraMap ℝ ℂ) (a.map (1 - t * ·))
      rw [hPc, Multiset.map_map, Multiset.map_map, ← prod_map_mul]; congr 1
      refine map_congr rfl fun w hw => ?_
      simp only [Function.comp_apply]
      rw [show z + (t : ℂ) * D - w = ((t * v c - v w : ℝ) : ℂ) by
        push_cast; rw [hreal c hc, hreal w hw]; dsimp [D]; ring,
        show z - w = ((-v w : ℝ) : ℂ) by push_cast; rw [hreal w hw]; ring, ← Complex.ofReal_mul]
      congr 1; dsimp [u]; field_simp [hv w hw]; ring
    have heq : p.derivative.eval (z + (t : ℂ) * D) * D / (d.eval z * D) = (P t : ℂ) := by
      rw [hd]; field_simp [h0, hD]
    simpa only [heq] using (h1.sub_const (p.eval z)).div_const (d.eval z * D)
  have hre (t : ℝ) : HasDerivAt (fun t => (φ t).re) (P t) t := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφd t)
  have him : (φ 1).im = 0 := by
    have hd (t : ℝ) : HasDerivAt (fun t => (φ t).im) 0 t := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hφd t)
    rw [is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0, hφ0]; rfl
  have hre0 : 0 ≤ (φ 1).re := by
    simpa [hφ0] using le_of_d hre fun t ht => Multiset.prod_nonneg fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      linarith [mul_le_mul_of_nonneg_left (hale y hy) ht.1.le, ht.2.le]
  set n := a.card
  have hre1 : (φ 1).re ≤ (n : ℝ) / (n + 1) := by
    have h01 := le_of_d (fun t => ((hasDerivAt_id t).sub (by
        have h := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
        have h' : ↑(n + 1) * t ^ (n + 1 - 1) / ((n : ℝ) + 1) = t ^ n := by
          simp only [Nat.add_sub_cancel]; push_cast; field_simp
        simpa only [h'] using h)).sub (hre t))
      fun t ht => sub_nonneg.2 (prod_bound ha1 hale hasum (Ioo_subset_Icc_self ht))
    simp [hφ0] at h01
    have : (1 : ℝ) - ((n : ℝ) + 1)⁻¹ = n / (n + 1) := by field_simp; ring
    linarith
  refine ⟨c, (mem_roots'.1 hc).2, ?_⟩
  have hφc : ((φ 1).re : ℂ) = φ 1 := Complex.ext (by simp) (by simp [him])
  have hn : ‖φ 1‖ = (φ 1).re := by simpa [abs_of_nonneg hre0] using congrArg norm hφc.symm
  have hφ1 : ‖p.eval z - p.eval c‖ / ‖z - c‖ = ‖φ 1‖ * ‖d.eval z‖ := by
    have hzc : z + D = c := by dsimp [D]; ring
    simp only [φ, Complex.ofReal_one, one_mul, hzc, norm_div, norm_mul, norm_sub_rev (p.eval c),
      show ‖D‖ = ‖z - c‖ by rw [norm_sub_rev]]
    field_simp [norm_ne_zero_iff.2 h0]
  have hac : (n : ℝ) = p.natDegree - 1 := by
    simp only [n, a, r, card_map, hsc, Nat.cast_sub (by omega : 1 ≤ p.natDegree), Nat.cast_one]
  rw [hφ1, hn]; exact (mul_le_mul_of_nonneg_right hre1 (norm_nonneg _)).trans_eq (by rw [hac]; ring_nf)
