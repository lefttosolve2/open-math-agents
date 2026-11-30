import OMAStatements.S_mo_354649

namespace OMA.S_mo_354649

open scoped BigOperators

private theorem log_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a → 0 < b) :
    a * Real.log (b / a) ≤ b - a - (Real.sqrt b - Real.sqrt a) ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [Real.sq_sqrt hb]
  have hb' := hab ha'
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos hb' ha'))
  rw [Real.log_sqrt (div_nonneg hb ha), Real.sqrt_div hb] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * a by positivity)
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hsn := (Real.sqrt_pos.2 ha').ne'
  have heq : a * (Real.sqrt b / Real.sqrt a) = Real.sqrt a * Real.sqrt b := by
    rw [← mul_div_assoc]
    apply (div_eq_iff hsn).2
    linear_combination -Real.sqrt b * hsa
  nlinarith only [hmul, hsa, hsb, heq]

private theorem log_chain {p r a b : ℝ} (hp : 0 < p) (hr : 0 < r)
    (ha : 0 ≤ a) (hab : 0 < a → 0 < b) :
    a * Real.log (b / a) = a * Real.log (r / p) +
      p * ((a / p) * Real.log ((b / r) / (a / p))) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  have hb := hab ha'
  have h : b / a = (r / p) * ((b / r) / (a / p)) := by
    field_simp
  nth_rw 1 [h]
  rw [Real.log_mul (div_ne_zero hr.ne' hp.ne')
    (div_ne_zero (div_ne_zero hb.ne' hr.ne') (div_ne_zero ha'.ne' hp.ne'))]
  have h' : p * (a / p) = a := by field_simp
  rw [← mul_assoc, h']
  ring

private theorem sqrt_diff_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    (a - b) ^ 2 ≤ 4 * (Real.sqrt b - Real.sqrt a) ^ 2 := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have h : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    nlinarith only [hsa, hsb]
  have hs : Real.sqrt a + Real.sqrt b ≤ 2 := by
    linarith only [Real.sqrt_le_one.2 ha1, Real.sqrt_le_one.2 hb1]
  have hs0 : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [h, mul_pow]
  calc
    _ ≤ (Real.sqrt a - Real.sqrt b) ^ 2 * 2 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 2) (sq_nonneg _)
    _ = _ := by ring

private theorem potential_step {p r a b d e : ℝ}
    (hp : 0 ≤ p) (hpr : p ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hab : a ≤ b) (hde : d ≤ e)
    (hP : p = a + d) (hR : r = b + e) :
    p * (a / p - b / r) ^ 2 +
        4 * (a * Real.log (b / a)) + 4 * (d * Real.log (e / d)) ≤
      4 * (p * Real.log (r / p)) := by
  rcases eq_or_lt_of_le hp with hp0 | hp'
  · have ha0 : a = 0 := by linarith
    have hd0 : d = 0 := by linarith
    simp [← hp0, ha0, hd0]
  have hr' := hp'.trans_le hpr
  have sumP : a / p + d / p = 1 := by rw [← add_div, ← hP, div_self hp'.ne']
  have sumR : b / r + e / r = 1 := by rw [← add_div, ← hR, div_self hr'.ne']
  have ja := log_bound (div_nonneg ha hp) (div_nonneg hb hr'.le) (fun h =>
    div_pos ((div_pos_iff_of_pos_right hp').mp h |>.trans_le hab) hr')
  have jd := log_bound (div_nonneg hd hp) (div_nonneg he hr'.le) (fun h =>
    div_pos ((div_pos_iff_of_pos_right hp').mp h |>.trans_le hde) hr')
  have hs := sqrt_diff_sq (div_nonneg ha hp) (div_nonneg hb hr'.le)
    (by linarith [div_nonneg hd hp]) (by linarith [div_nonneg he hr'.le])
  have hcond :
      (a / p - b / r) ^ 2 + 4 * ((a / p) * Real.log ((b / r) / (a / p))) +
        4 * ((d / p) * Real.log ((e / r) / (d / p))) ≤ 0 := by
    linarith only [ja, jd, hs, sumP, sumR, sq_nonneg (Real.sqrt (e / r) - Real.sqrt (d / p))]
  rw [log_chain hp' hr' ha (fun h => h.trans_le hab),
    log_chain hp' hr' hd (fun h => h.trans_le hde)]
  have hres := mul_nonpos_of_nonneg_of_nonpos hp hcond
  linear_combination hres - 4 * Real.log (r / p) * hP

-- Words extending x by fewer than n bits.
private def nodes (x : List Bool) : ℕ → Finset (List Bool)
  | 0 => ∅
  | n + 1 => {x} ∪ (nodes (x ++ [false]) n ∪ nodes (x ++ [true]) n)

private theorem mem_nodes (n : ℕ) (x y : List Bool) (hy : y.length < n) :
    x ++ y ∈ nodes x n := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    cases y with
    | nil => simp [nodes]
    | cons b y =>
      have hy' : y.length < n := by simpa using hy
      simp only [nodes, Finset.mem_union, Finset.mem_singleton]
      cases b
      · refine Or.inr (Or.inl ?_)
        simpa only [List.append_assoc, List.singleton_append] using ih (x ++ [false]) y hy'
      · refine Or.inr (Or.inr ?_)
        simpa only [List.append_assoc, List.singleton_append] using ih (x ++ [true]) y hy'

private theorem sum_union_bound {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (s t : Finset α) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x)

private theorem sum_nodes_le {f V : List Bool → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hV : ∀ x, 0 ≤ V x)
    (hstep : ∀ x, f x + V (x ++ [false]) + V (x ++ [true]) ≤ V x)
    (n : ℕ) (x : List Bool) : ∑ y ∈ nodes x n, f y ≤ V x := by
  induction n generalizing x with
  | zero => simpa [nodes] using hV x
  | succ n ih =>
    rw [nodes]
    calc
      _ ≤ f x + ∑ y ∈ nodes (x ++ [false]) n ∪ nodes (x ++ [true]) n, f y := by
        simpa only [Finset.sum_singleton] using sum_union_bound hf {x}
          (nodes (x ++ [false]) n ∪ nodes (x ++ [true]) n)
      _ ≤ f x + ((∑ y ∈ nodes (x ++ [false]) n, f y) +
          ∑ y ∈ nodes (x ++ [true]) n, f y) :=
        add_le_add_right (sum_union_bound hf _ _) _
      _ ≤ V x := by linarith only [hstep x, ih (x ++ [false]), ih (x ++ [true])]

private theorem sum_all_le {f V : List Bool → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hV : ∀ x, 0 ≤ V x)
    (hstep : ∀ x, f x + V (x ++ [false]) + V (x ++ [true]) ≤ V x)
    (s : Finset (List Bool)) : ∑ x ∈ s, f x ≤ V [] := by
  let n := s.sup List.length + 1
  have hs : s ⊆ nodes [] n := by
    intro x hx
    have hlen : x.length < n := Nat.lt_succ_of_le (Finset.le_sup hx)
    simpa only [List.nil_append] using mem_nodes n [] x hlen
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hf x).trans
    (sum_nodes_le hf hV hstep n [])

private theorem mix_error {p q a b c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hq : c * p ≤ q) :
    p * (a / p - b / q) ^ 2 ≤ 4 * (p * (a / p - (a + b / c) / (p + q / c)) ^ 2) := by
  rcases eq_or_lt_of_le hp with hp0 | hp'
  · simp [← hp0]
  have hq' := (mul_pos hc hp').trans_le hq
  have hr : p + q / c ≠ 0 := (add_pos hp' (div_pos hq' hc)).ne'
  have hrs : p * c + q ≠ 0 := (add_pos (mul_pos hp' hc) hq').ne'
  have heq : a / p - b / q =
      (1 + c * p / q) * (a / p - (a + b / c) / (p + q / c)) := by
    field_simp [hp'.ne', hq'.ne', hc.ne', hr, hrs]
    ring
  have hcoef : 0 ≤ 1 + c * p / q := by positivity
  have hcoef' : 1 + c * p / q ≤ 2 := by
    have h := (div_le_one₀ hq').2 hq
    linarith only [h]
  have hsq : (1 + c * p / q) ^ 2 ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ hcoef hcoef' 2
      _ = 4 := by norm_num
  rw [heq, mul_pow]
  calc
    _ ≤ p * (4 * (a / p - (a + b / c) / (p + q / c)) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) hp
    _ = _ := by ring

private theorem root_log_bound {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    Real.log (1 + 1 / c) ≤ 2 * (-Real.log c) := by
  have hc1 : c ≤ 1 := by linarith only [hc']
  have hs : 1 + c ≤ 1 / c := by
    apply (le_div_iff₀ hc).2
    calc
      (1 + c) * c ≤ 2 * c := mul_le_mul_of_nonneg_right (by linarith only [hc1]) hc.le
      _ ≤ 1 := by linarith only [hc']
  have hlog := Real.log_le_log (show 0 < 1 + c by positivity) hs
  rw [one_div, Real.log_inv] at hlog
  rw [show 1 + 1 / c = (1 + c) / c by field_simp; ring,
    Real.log_div (by positivity) hc.ne']
  linarith only [hlog]

private def dirac (b : Bool) (x : List Bool) : ℝ :=
  if x.all (fun a => a == b) then 1 else 0

private theorem dirac_measure (b : Bool) : IsTreeMeasure (dirac b) := by
  refine ⟨rfl, fun x => ?_, fun x => ?_⟩
  · unfold dirac
    split <;> norm_num
  · cases b <;> simp [dirac, List.all_append]

private theorem nonuniform : ¬ (∃ C : ℝ, ∀ c : ℝ, 0 < c → c < 1 → Bound C c) := by
  rintro ⟨C, hC⟩
  have hden : 0 < |C| + 1 := by positivity
  let c := Real.exp (-(|C| + 1)⁻¹)
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (inv_pos.2 hden))
  let T : Set (List Bool) := {[]}
  have hcomp : ∀ x ∈ T, c * dirac false x ≤ dirac true x ∧
      c * dirac true x ≤ dirac false x := by
    intro x hx
    have hx' : x = [] := hx
    subst x
    simpa [dirac] using hc1.le
  obtain ⟨hs, hsum⟩ := hC c hc hc1 _ _ T (dirac_measure false) (dirac_measure true) hcomp
  let root : T := ⟨[], rfl⟩
  have hroot : term (dirac false) (dirac true) (root : List Bool) = 1 := by
    norm_num [root, term, dirac]
  have hlarge : 1 ≤ ∑' x : T, term (dirac false) (dirac true) x := by
    rw [← hroot]
    exact hs.le_tsum root (fun x _ => mul_nonneg ((dirac_measure false).2.1 x) (sq_nonneg _))
  have hlog : -Real.log c = (|C| + 1)⁻¹ := by simp [c]
  have hsmall : C * (|C| + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hden]
    linarith only [le_abs_self C]
  rw [hlog] at hsum
  exact (not_lt_of_ge (hlarge.trans hsum)) hsmall

private theorem small_c_bound {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) : Bound 32 c := by
  classical
  intro P Q T hP hQ hcomp
  let R : List Bool → ℝ := fun x => P x + Q x / c
  have hdom (x : List Bool) : P x ≤ R x :=
    le_add_of_nonneg_right (div_nonneg (hQ.2.1 x) hc.le)
  have hR (x : List Bool) : R x = R (x ++ [false]) + R (x ++ [true]) := by
    dsimp only [R]
    conv_lhs => rw [hP.2.2 x, hQ.2.2 x]
    rw [add_div]
    ring
  let f : List Bool → ℝ := T.indicator (term P Q)
  have hf (x : List Bool) : 0 ≤ f x := by
    by_cases hx : x ∈ T
    · dsimp only [f]
      rw [Set.indicator_of_mem hx, term]
      exact mul_nonneg (hP.2.1 x) (sq_nonneg _)
    · simp [f, Set.indicator_of_notMem hx]
  let V : List Bool → ℝ := fun x => 16 * (P x * Real.log (R x / P x))
  have hV (x : List Bool) : 0 ≤ V x := by
    rcases eq_or_lt_of_le (hP.2.1 x) with hx | hx
    · simp [V, ← hx]
    · exact mul_nonneg (by norm_num)
        (mul_nonneg hx.le (Real.log_nonneg ((one_le_div₀ hx).2 (hdom x))))
  have hstep (x : List Bool) : f x + V (x ++ [false]) + V (x ++ [true]) ≤ V x := by
    have hrel : f x ≤ 4 * term P R x := by
      by_cases hx : x ∈ T
      · simpa only [f, Set.indicator_of_mem hx, term, R] using
          mix_error (a := P (x ++ [false])) (b := Q (x ++ [false]))
            (hP.2.1 x) hc (hcomp x hx).1
      · simpa only [f, Set.indicator_of_notMem hx] using
          (mul_nonneg (by norm_num)
            (mul_nonneg (hP.2.1 x) (sq_nonneg _)) : 0 ≤ 4 * term P R x)
    have hlocal := potential_step (hP.2.1 x) (hdom x)
      (hP.2.1 (x ++ [false])) ((hP.2.1 (x ++ [false])).trans (hdom (x ++ [false])))
      (hP.2.1 (x ++ [true])) ((hP.2.1 (x ++ [true])).trans (hdom (x ++ [true])))
      (hdom (x ++ [false])) (hdom (x ++ [true])) (hP.2.2 x) (hR x)
    dsimp only [V, term] at hrel ⊢
    linarith only [hrel, hlocal]
  have hroot : V [] ≤ 32 * (-Real.log c) := by
    simp only [V, R, hP.1, hQ.1, div_one, one_mul]
    linarith only [root_log_bound hc hc']
  let e : T ↪ List Bool := ⟨Subtype.val, Subtype.val_injective⟩
  have hfinite (s : Finset T) : ∑ x ∈ s, term P Q x ≤ 32 * (-Real.log c) := by
    have hs := (sum_all_le hf hV hstep (s.map e)).trans hroot
    simpa only [Finset.sum_map, e, Function.Embedding.coeFn_mk, f,
      Set.indicator_of_mem (Subtype.property _)] using hs
  have hnonneg : 0 ≤ fun x : T => term P Q x :=
    fun x => mul_nonneg (hP.2.1 x) (sq_nonneg _)
  have hs := summable_of_sum_le hnonneg hfinite
  exact ⟨hs, hs.tsum_le_of_sum_le hfinite⟩

end OMA.S_mo_354649

open OMA.S_mo_354649

theorem OMA.solution : type_of% @OMA.S_mo_354649.main := by
  exact ⟨⟨32, 1 / 2, by norm_num, fun _ hc hc' => small_c_bound hc hc'.le⟩, nonuniform⟩
