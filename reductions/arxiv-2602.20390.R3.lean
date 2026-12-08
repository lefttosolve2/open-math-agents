import OMAStatements.S_arxiv_2602_20390

-- Credit: @maxrmbell-a11y

/-!
A division-free formulation of the five-by-five complete pivoting question.

For the polynomial in (2.15) of Chen, Edelman and Urschel (arXiv:2602.20390),
the substitution x = 4 + 1/(1+t) gives a polynomial after clearing
denominators. Its coefficients in increasing order start positive and
change sign just once. The kernel checks this and four endpoint signs
by integer arithmetic. The root isolation below is unconditional.

Orient each row by the sign of its eventual pivot. The Schur equations
become quadratic identities, pivot dominance becomes a pair of linear
inequalities, and we can test individual entries in place of a supremum.
The fourth-stage question only needs the leading four rows and columns.
The final-stage question has explicit lower bounds on each earlier pivot.
-/

namespace OMA.R_arxiv_2602_20390_R3

open OMA.S_arxiv_2602_20390

/-- A feasible witness for the lower bound, checked by polynomial signs. -/
def H1 : Prop :=
  ∃ B : Fin 5 → Stage, B 0 0 0 = 1 ∧
    (∀ k : Fin 5, (k.val < 4 → 0 < B k k k) ∧
      ∀ i j : Fin 5, k ≤ i → k ≤ j → -B k k k ≤ B k i j ∧ B k i j ≤ B k k k) ∧
    (∀ k l : Fin 5, l.val = k.val + 1 →
      ∀ i j : Fin 5, l ≤ i → l ≤ j →
        B l i j * B k k k = B k i j * B k k k - B k i k * B k k j) ∧
    B 4 4 4 ∈ Set.Icc (4 : ℝ) 5 ∧ 0 ≤ pivotPolynomial (B 4 4 4)

/-- Only the leading four-by-four block, up to its final pivot. -/
def H2 : Prop :=
  ∀ B : Fin 5 → Stage, B 0 0 0 = 1 →
    (∀ k : Fin 5, k.val < 3 → 0 < B k k k ∧
      ∀ i j : Fin 5, k ≤ i → k ≤ j → i.val < 4 → j.val < 4 →
        -B k k k ≤ B k i j ∧ B k i j ≤ B k k k) →
    (∀ k l : Fin 5, l.val = k.val + 1 → l.val < 4 →
      ∀ i j : Fin 5, l ≤ i → l ≤ j → i.val < 4 → j.val < 4 →
        B l i j * B k k k = B k i j * B k k k - B k i k * B k k j) →
    B 3 3 3 ≤ 4

/-- The last pivot only needs testing on a bounded region away from zero. -/
def H3 : Prop :=
  ∀ B : Fin 5 → Stage, B 0 0 0 = 1 →
    (∀ k i j : Fin 5, k ≤ i → k ≤ j →
      -B k k k ≤ B k i j ∧ B k i j ≤ B k k k) →
    (∀ k l : Fin 5, l.val = k.val + 1 →
      ∀ i j : Fin 5, l ≤ i → l ≤ j →
        B l i j * B k k k = B k i j * B k k k - B k i k * B k k j) →
    B 1 1 1 ∈ Set.Ioc (4132517 / 8000000) (2 : ℝ) →
    B 2 2 2 ∈ Set.Ioc (4132517 / 4000000) (4 : ℝ) →
    B 3 3 3 ∈ Set.Ioc (4132517 / 2000000) (4 : ℝ) →
    B 4 4 4 ∈ Set.Ioc (4132517 / 1000000) (8 : ℝ) →
    B 4 4 4 ≤ 5 ∧ pivotPolynomial (B 4 4 4) ≤ 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
lemma pivot_isolation :
    Continuous pivotPolynomial ∧ pivotPolynomial 4 < 0 ∧ 0 < pivotPolynomial 5 ∧
    ∃ g : ℝ, g ∈ Set.Ioo (4132517 / 1000000) (4132518 / 1000000) ∧
      pivotPolynomial g = 0 ∧
      ∀ x ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial x = 0 → x = g := by
  let ev (l : List ℤ) (x : ℝ) := l.foldr (fun a r => (a : ℝ) + x * r) 0
  let mix (k a : ℤ) (l : List ℤ) :=
    l.foldr (fun b (f : ℤ → List ℤ) p => (p + k*b) :: f b) (fun p => [p]) a
  let shift (k : ℤ) (l : List ℤ) := l.foldr (mix k) []
  let tr := shift 1 (shift 4 coefficients).reverse
  let good (l : List ℤ) :=
    (l.dropWhile (fun a => decide (0 < a))).all (fun a => decide (a ≤ 0)) = true
  let frac (a d : ℤ) (l : List ℤ) :=
    l.foldr (fun b (r : ℤ × ℤ) => (b * d * r.2 + a * r.1, d * r.2)) (0, 1)
  have cons (a : ℤ) (l : List ℤ) (x : ℝ) :
      ev (a :: l) x = (a : ℝ) + x * ev l x := rfl
  have nil (x : ℝ) : ev [] x = 0 := rfl
  have continuous_ev (l : List ℤ) : Continuous (ev l) := by
    induction l with
    | nil => exact continuous_const
    | cons a l ih => exact continuous_const.add (continuous_id.mul ih)
  have cont : Continuous pivotPolynomial := continuous_ev coefficients
  -- Integer Horner evaluation keeps numerator and positive denominator together.
  have frac_spec (a d : ℤ) (hd : 0 < d) (l : List ℤ) :
      0 < (frac a d l).2 ∧ ((frac a d l).1 : ℝ) =
        ((frac a d l).2 : ℝ) * ev l ((a : ℝ) / d) := by
    induction l with
    | nil => change (0 : ℤ) < 1 ∧ ((0 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) * (0 : ℝ); simp
    | cons b l ih =>
      change 0 < d * (frac a d l).2 ∧
        ((b * d * (frac a d l).2 + a * (frac a d l).1 : ℤ) : ℝ) =
          ((d * (frac a d l).2 : ℤ) : ℝ) * ev (b :: l) _
      refine ⟨mul_pos hd ih.1, ?_⟩
      push_cast
      rw [ih.2, cons]
      have hn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
  have sign (a d : ℤ) (hd : 0 < d) :
      ((frac a d coefficients).1 < 0 ↔ pivotPolynomial ((a : ℝ) / d) < 0) ∧
      (0 < (frac a d coefficients).1 ↔ 0 < pivotPolynomial ((a : ℝ) / d)) := by
    obtain ⟨hp, he⟩ := frac_spec a d hd coefficients
    have hp' : (0 : ℝ) < (frac a d coefficients).2 := by exact_mod_cast hp
    change ((frac a d coefficients).1 : ℝ) = _ * pivotPolynomial _ at he
    constructor
    · rw [← mul_lt_mul_iff_right₀ hp', mul_zero, ← he]
      norm_cast
    · rw [← mul_pos_iff_of_pos_left hp', ← he]
      norm_cast
  have left : pivotPolynomial 4 < 0 := by
    simpa using (sign 4 1 (by decide)).1.mp (by decide +kernel)
  have right : 0 < pivotPolynomial 5 := by
    simpa using (sign 5 1 (by decide)).2.mp (by decide +kernel)
  have lo : pivotPolynomial (4132517 / 1000000) < 0 := by
    simpa using (sign 4132517 1000000 (by decide)).1.mp (by decide +kernel)
  have hi : 0 < pivotPolynomial (4132518 / 1000000) := by
    simpa using (sign 4132518 1000000 (by decide)).2.mp (by decide +kernel)
  obtain ⟨g, hg, hz⟩ := intermediate_value_Ioo
    (show (4132517 / 1000000 : ℝ) ≤ 4132518 / 1000000 by norm_num)
    cont.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨lo, hi⟩)
  refine ⟨cont, left, right, g, hg, hz, ?_⟩
  -- Shift by k using a + (k + x) times the tail polynomial.
  have mix_spec (k a : ℤ) (l : List ℤ) (x : ℝ) :
      ev (mix k a l) x = (a : ℝ) + ((k : ℝ) + x) * ev l x := by
    induction l generalizing a with
    | nil =>
      change ev [a] x = _ + _ * ev [] x
      rw [cons, nil]; ring
    | cons b l ih =>
      change ev ((a + k*b) :: mix k b l) x = _
      rw [cons, ih, cons]
      push_cast
      ring
  have shift_spec (k : ℤ) (l : List ℤ) (x : ℝ) :
      ev (shift k l) x = ev l ((k : ℝ) + x) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change ev (mix k a (shift k l)) x = _
      rw [mix_spec, ih, cons]
  have last (l : List ℤ) (a : ℤ) (x : ℝ) :
      ev (l ++ [a]) x = ev l x + x ^ l.length * a := by
    induction l with
    | nil => simp [cons, nil]
    | cons b l ih => rw [List.cons_append, cons, ih, cons, List.length_cons, pow_succ]; ring
  have rev (l : List ℤ) (x : ℝ) (hx : x ≠ 0) :
      ev l.reverse x * x = x ^ l.length * ev l x⁻¹ := by
    induction l with
    | nil => simp [nil]
    | cons a l ih =>
      rw [List.reverse_cons, last, List.length_reverse, List.length_cons, cons, pow_succ,
        add_mul, ih]
      field_simp
      ring
  -- The reciprocal shift takes roots in (4,5] to nonnegative roots of tr.
  have transfer (x : ℝ) (hx : 4 < x) (hzero : pivotPolynomial x = 0) :
      ev tr ((x - 4)⁻¹ - 1) = 0 := by
    have h : 0 < x - 4 := by linarith
    unfold tr
    rw [shift_spec, Int.cast_one, show 1 + ((x - 4)⁻¹ - 1) = (x - 4)⁻¹ by ring]
    suffices ev (shift 4 coefficients).reverse (x - 4)⁻¹ * (x - 4)⁻¹ = 0 from
      (mul_eq_zero.mp this).resolve_right (inv_ne_zero h.ne')
    rw [rev _ _ (inv_ne_zero h.ne'), shift_spec, inv_inv, Int.cast_ofNat,
      show 4 + (x - 4) = x by ring]
    change _ * pivotPolynomial x = 0
    rw [hzero, mul_zero]
  -- With nonpositive coefficients throughout, evaluation on [0,∞) is nonpositive.
  have negative (l : List ℤ) (hl : l.all (fun a => decide (a ≤ 0)) = true)
      (x : ℝ) (hx : 0 ≤ x) : ev l x ≤ 0 := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
      rw [cons]
      exact add_nonpos (by exact_mod_cast hl.1) (mul_nonpos_of_nonneg_of_nonpos hx (ih hl.2))
  have down (l : List ℤ) (hl : good l) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y)
      (he : ev l x ≤ 0) : ev l y ≤ ev l x := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [cons] at he
      have ht : good l ∧ ev l x ≤ 0 := by
        by_cases ha : 0 < a
        · have hp : (0 : ℝ) < a := by exact_mod_cast ha
          refine ⟨by simpa [good, ha] using hl, ?_⟩
          by_contra! hn
          exact (not_lt_of_ge he) (add_pos_of_pos_of_nonneg hp (mul_nonneg hx hn.le))
        · have all : l.all (fun b => decide (b ≤ 0)) = true := by
            simpa [good, ha, not_lt.mp ha] using hl
          have sub : ∀ z ∈ l, z ≤ (0 : ℤ) := by simpa using all
          refine ⟨?_, negative l all x hx⟩
          simp only [good, List.all_eq_true, decide_eq_true_eq]
          exact fun z hz' => sub z (List.dropWhile_subset _ hz')
      rw [cons, cons]
      exact add_le_add_right (le_trans
        (mul_le_mul_of_nonneg_left (ih ht.1 ht.2) (hx.trans hxy.le))
        (mul_le_mul_of_nonpos_right hxy.le ht.2)) _
  have lead : 0 < tr.headD 0 := by decide +kernel
  have tail : good tr.tail := by decide +kernel
  have unique (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (ex : ev tr x = 0) (ey : ev tr y = 0) : x = y := by
    have no_two (u v : ℝ) (hu : 0 ≤ u) (huv : u < v)
        (eu : ev tr u = 0) (ev' : ev tr v = 0) : False := by
      generalize tr = l at lead tail eu ev'
      cases l with
      | nil => simp at lead
      | cons a l =>
        change 0 < a at lead
        change good l at tail
        rw [cons] at eu ev'
        have hn : ev l u < 0 := by
          have ha : (0 : ℝ) < a := by exact_mod_cast lead
          by_contra! hnon
          exact (ne_of_gt (add_pos_of_pos_of_nonneg ha (mul_nonneg hu hnon))) eu
        have hlt := lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (down l tail u v hu huv hn.le) (hu.trans huv.le))
          (mul_lt_mul_of_neg_right huv hn)
        linarith
    exact le_antisymm (le_of_not_gt fun h => no_two y x hy h ey ex)
      (le_of_not_gt fun h => no_two x y hx h ex ey)
  intro x hx hzero
  have gx : 4 < g := lt_trans (by norm_num) hg.1
  have gy : g ≤ 5 := hg.2.le.trans (by norm_num)
  have xx : 4 < x := hx.1.lt_of_ne fun h => left.ne (h.symm ▸ hzero)
  have nn (z : ℝ) (ha : 4 < z) (hb : z ≤ 5) : 0 ≤ (z - 4)⁻¹ - 1 := by
    rw [sub_nonneg, one_le_inv₀ (by linarith : 0 < z - 4)]
    linarith
  have eq := unique _ _ (nn x xx hx.2) (nn g gx gy) (transfer x xx hzero) (transfer g gx hz)
  exact sub_left_inj.mp (inv_injective (sub_left_inj.mp eq))

/-- Multiplying each row by a fixed sign commutes with every Schur step. -/
lemma orient (A : Fin 5 → Stage) (h : CompletePivoting A) :
    ∃ B : Fin 5 → Stage, B 0 0 0 = 1 ∧ (∀ k, B k k k = |A k k k|) ∧
      (∀ k i j : Fin 5, k ≤ i → k ≤ j →
        -B k k k ≤ B k i j ∧ B k i j ≤ B k k k) ∧
      (∀ k l : Fin 5, l.val = k.val + 1 →
        ∀ i j : Fin 5, l ≤ i → l ≤ j →
          B l i j * B k k k = B k i j * B k k k - B k i k * B k k j) := by
  let s (i : Fin 5) : ℝ := if A i i i < 0 then -1 else 1
  let B (k : Fin 5) : Stage := fun i j => s i * A k i j
  have diag (k) : B k k k = |A k k k| := by
    by_cases e : A k k k < 0
    · simp [B, s, e, abs_of_neg e]
    · simp [B, s, e, abs_of_nonneg (not_lt.mp e)]
  refine ⟨B, by rw [diag, h.1, abs_one], diag, ?_, ?_⟩
  · intro k i j hi hj
    rw [diag, ← abs_le]
    have hs : |s i| = 1 := by unfold s; split <;> simp
    change |s i * A k i j| ≤ _
    rw [abs_mul, hs, one_mul]
    exact (h.2.1 k).2 i j hi hj
  · intro k l hl i j hi hj
    have hn := (h.2.1 k).1 (by omega)
    have step := h.2.2 k l hl i j hi hj
    have eq : A l i j * A k k k = A k i j * A k k k - A k i k * A k k j := by
      rw [step, sub_mul, div_mul_cancel₀ _ hn]
    dsimp [B]
    linear_combination s i * s k * eq

lemma pivot_double {B : Fin 5 → Stage}
    (box : ∀ k i j : Fin 5, k ≤ i → k ≤ j →
      -B k k k ≤ B k i j ∧ B k i j ≤ B k k k)
    (recB : ∀ k l : Fin 5, l.val = k.val + 1 →
      ∀ i j : Fin 5, l ≤ i → l ≤ j →
        B l i j * B k k k = B k i j * B k k k - B k i k * B k k j)
    (k l : Fin 5) (hl : l.val = k.val + 1) (hp : 0 < B k k k) :
    B l l l ≤ 2 * B k k k := by
  have hkl : k ≤ l := by omega
  have hb := mul_le_mul_of_nonneg_right (box k l l hkl hkl).2 hp.le
  have hm : |B k l k * B k k l| ≤ B k k k * B k k k := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr (box k l k hkl le_rfl))
      (abs_le.mpr (box k k l le_rfl hkl)) (abs_nonneg _) hp.le
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [recB k l hl l l le_rfl le_rfl]
  linarith only [hb, (abs_le.mp hm).1]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2602_20390.main := by
  rintro ⟨C, c0, cbox, crecurr, ci, csign⟩ fourth fifth
  obtain ⟨hc, left, right, g, hg, hz, unique⟩ := pivot_isolation
  have hg4 : 4 ≤ g := le_trans (by norm_num) hg.1.le
  have hg5 : g ≤ 5 := hg.2.le.trans (by norm_num)
  have upper (A : Fin 5 → Stage) (hA : CompletePivoting A) : growth A ≤ g := by
    obtain ⟨B, h0, diag, box, step⟩ := orient A hA
    have pos (k : Fin 5) (hk : k.val < 4) : 0 < B k k k := by
      rw [diag]
      exact abs_pos.mpr ((hA.2.1 k).1 hk)
    have d1 := pivot_double box step 0 1 rfl (pos 0 (by decide))
    have d2 := pivot_double box step 1 2 rfl (pos 1 (by decide))
    have d3 := pivot_double box step 2 3 rfl (pos 2 (by decide))
    have d4 := pivot_double box step 3 4 rfl (pos 3 (by decide))
    have b3 := fourth B h0
      (fun k hk => ⟨pos k (by omega), fun i j hi hj _ _ => box k i j hi hj⟩)
      (fun k l hl _ i j hi hj _ _ => step k l hl i j hi hj)
    have b4 : B 4 4 4 ≤ g := by
      by_contra! h
      have gt := hg.1.trans h
      obtain ⟨h5, hs⟩ := fifth B h0 box step
        ⟨by linarith only [gt, d4, d3, d2], by linarith only [d1, h0]⟩
        ⟨by linarith only [gt, d4, d3], by linarith only [d1, d2, h0]⟩
        ⟨by linarith only [gt, d4], b3⟩ ⟨gt, by linarith only [d4, b3]⟩
      obtain ⟨z, hmem, he⟩ := intermediate_value_Icc h5 hc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hs, right.le⟩)
      have hzg := unique z ⟨hg4.trans (h.le.trans hmem.1), hmem.2⟩ he
      exact (not_lt_of_ge (hmem.1.trans hzg.le)) h
    rw [growth, Finset.sup'_le_iff]
    intro k _
    change |A k k k| ≤ g
    rw [← diag]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · linarith only [h0, hg4]
    · linarith only [h0, d1, hg4]
    · linarith only [h0, d1, d2, hg4]
    · exact b3.trans hg4
    · exact b4
  have feasible : CompletePivoting C := by
    refine ⟨c0, fun k => ⟨fun hk => ((cbox k).1 hk).ne', ?_⟩, ?_⟩
    · intro i j hi hj
      exact le_trans (abs_le.mpr ((cbox k).2 i j hi hj)) (le_abs_self _)
    · intro k l hl i j hi hj
      have hn := ((cbox k).1 (by omega)).ne'
      apply mul_right_cancel₀ hn
      rw [crecurr k l hl i j hi hj, sub_mul, div_mul_cancel₀ _ hn]
  obtain ⟨z, hmem, he⟩ := intermediate_value_Icc ci.1 hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨left.le, csign⟩)
  have hzg := unique z ⟨hmem.1, hmem.2.trans ci.2⟩ he
  have lower : g ≤ growth C := by
    unfold growth
    apply Finset.le_sup'_of_le (f := fun k => |C k k k|) (Finset.mem_univ (4 : Fin 5))
    exact hzg.ge.trans (hmem.2.trans (le_abs_self _))
  refine ⟨g, ⟨hg4, hg5⟩, hz, unique, ⟨C, feasible, le_antisymm lower (upper C feasible)⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact upper A hA

end OMA.R_arxiv_2602_20390_R3
