import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @para1lel
-- The four free primes are strictly ordered. Bounding their abundancy
-- factors by p/(p-1) leaves 69 choices for the first two primes.

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

private def value (xs : List (ℕ × ℕ)) : ℕ := (xs.map fun x => x.1 ^ x.2).prod

private theorem index_mul {m n : ℕ} (hc : m.Coprime n) :
    (m * n).abundancyIndex = m.abundancyIndex * n.abundancyIndex := by
  simp only [Nat.abundancyIndex, hc.sum_divisors_mul, Nat.cast_mul]
  ring

private theorem index_value (xs : List (ℕ × ℕ))
    (hp : ∀ x ∈ xs, x.1.Prime) (hs : xs.Pairwise (fun x y => x.1 < y.1)) :
    (value xs).abundancyIndex = (xs.map fun x => (x.1 ^ x.2).abundancyIndex).prod := by
  induction xs with
  | nil => norm_num [value, Nat.abundancyIndex]
  | cons x xs ih =>
    have hc : (x.1 ^ x.2).Coprime (value xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro n hn
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
      exact ((Nat.coprime_primes (hp x (by simp)) (hp y (by simp [hy]))).mpr
        ((List.pairwise_cons.mp hs).1 y hy).ne).pow _ _
    change (x.1 ^ x.2 * value xs).abundancyIndex = _
    rw [index_mul hc, ih (fun y hy => hp y (by simp [hy])) (List.pairwise_cons.mp hs).2]
    rfl

private def limit (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem limit_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ limit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold limit
  exact div_nonneg (by positivity) (by linarith)

private theorem limit_anti {p q : ℕ} (hp : 2 ≤ p) (h : p ≤ q) : limit q ≤ limit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h' : (p : ℚ) ≤ q := by exact_mod_cast h
  unfold limit
  apply (div_le_div_iff₀ (by linarith : 0 < (q : ℚ) - 1) (by linarith : 0 < (p : ℚ) - 1)).mpr
  nlinarith

private theorem index_pow_le {p e : ℕ} (hp : p.Prime) :
    (p ^ e).abundancyIndex ≤ limit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  unfold Nat.abundancyIndex limit
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Nat.cast_sum, Nat.cast_pow]
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by linarith : 0 < (p : ℚ) - 1)).mpr
  rw [geom_sum_mul, pow_succ]
  linarith

private theorem fixedIndex :
    (3 ^ 9 : ℕ).abundancyIndex * (7 : ℕ).abundancyIndex * (13 ^ 2 : ℕ).abundancyIndex =
      (14407712 / 7761663 : ℚ) := by
  have h (p e : ℕ) (hp : p.Prime) : (p ^ e).abundancyIndex =
      ((∑ i ∈ Finset.range (e + 1), p ^ i : ℕ) : ℚ) / (p ^ e : ℕ) := by
    rw [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [← pow_one (7 : ℕ), h 3 9 (by decide), h 7 1 (by decide), h 13 2 (by decide)]
  norm_num [Finset.sum_range_succ]

private theorem index_nonneg (n : ℕ) : 0 ≤ n.abundancyIndex := by
  unfold Nat.abundancyIndex
  positivity

private theorem envelope {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (horder : ([(3, 9), (7, 1), (13, 2), (p, a), (q, b), (r, c), (s, d)] :
      List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1))
    (hw : (value [(3, 9), (7, 1), (13, 2), (p, a), (q, b), (r, c), (s, d)]).Weird) :
    2 < (14407712 / 7761663 : ℚ) * (limit p * (limit q * (limit r * limit s))) := by
  have hab := Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hpr : ∀ x ∈ ([(3, 9), (7, 1), (13, 2), (p, a), (q, b), (r, c), (s, d)] :
      List (ℕ × ℕ)), x.1.Prime := by
    simpa using And.intro hp3 (And.intro hp7 (And.intro hp13 (And.intro hp (And.intro hq (And.intro hr hs)))))
  rw [index_value _ hpr horder] at hab
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one] at hab
  have he (a b c x : ℚ) : a * (b * (c * x)) = a * b * c * x := by ring
  rw [he, fixedIndex] at hab
  apply hab.trans_le
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (index_pow_le hp)
      (mul_le_mul (index_pow_le hq)
        (mul_le_mul (index_pow_le hr) (index_pow_le hs) (index_nonneg _) (limit_nonneg hr.two_le))
        (mul_nonneg (index_nonneg _) (index_nonneg _)) (limit_nonneg hq.two_le))
      (mul_nonneg (index_nonneg _) (mul_nonneg (index_nonneg _) (index_nonneg _)))
      (limit_nonneg hp.two_le)) (by norm_num)

private theorem floor_of_prime {lo hi p : ℕ} (hlt : lo < p) (hp : p.Prime)
    (gap : ∀ n : Fin hi, lo < n.val → ¬ n.val.Prime) : hi ≤ p := by
  by_contra! h
  exact gap ⟨p, h⟩ hlt hp

private theorem excluded {p q r s lp lq lr ls : ℕ}
    (h : 2 < (14407712 / 7761663 : ℚ) * (limit p * (limit q * (limit r * limit s))))
    (hp : 2 ≤ lp) (hq : 2 ≤ lq) (hr : 2 ≤ lr) (hs : 2 ≤ ls)
    (bp : lp ≤ p) (bq : lq ≤ q) (br : lr ≤ r) (bs : ls ≤ s)
    (bad : (14407712 / 7761663 : ℚ) * (limit lp * (limit lq * (limit lr * limit ls))) ≤ 2) :
    False := by
  apply (not_lt_of_ge bad) (h.trans_le ?_)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (limit_anti hp bp)
      (mul_le_mul (limit_anti hq bq)
        (mul_le_mul (limit_anti hr br) (limit_anti hs bs)
          (limit_nonneg (hs.trans bs)) (limit_nonneg hr))
        (mul_nonneg (limit_nonneg (hr.trans br)) (limit_nonneg (hs.trans bs)))
        (limit_nonneg hq))
      (mul_nonneg (limit_nonneg (hq.trans bq))
        (mul_nonneg (limit_nonneg (hr.trans br)) (limit_nonneg (hs.trans bs))))
      (limit_nonneg hp)) (by norm_num)

private theorem first_lt {p q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : 2 < (14407712 / 7761663 : ℚ) * (limit p * (limit q * (limit r * limit s)))) :
    p < 47 := by
  by_contra! hp
  have bq := floor_of_prime (lo := 47) (hi := 53) (by omega) hq (by decide +kernel)
  have br := floor_of_prime (lo := 53) (hi := 59) (by omega) hr (by decide +kernel)
  have bs := floor_of_prime (lo := 59) (hi := 61) (by omega) hs (by decide +kernel)
  exact excluded h (by decide) (by decide) (by decide) (by decide) hp bq br bs (by norm_num [limit])

private def windows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19,149,151,157), (23,97,101,103), (29,73,79,83), (31,71,73,79),
   (37,61,67,71), (41,59,61,67), (43,59,61,67)]

private theorem window_sound {p q r s : ℕ} (w : ℕ × ℕ × ℕ × ℕ) (hw : w ∈ windows)
    (e : p = w.1) (hr : r.Prime) (hs : s.Prime)
    (hqr : q < r) (hrs : r < s)
    (h : 2 < (14407712 / 7761663 : ℚ) * (limit p * (limit q * (limit r * limit s)))) :
    q < w.2.1 := by
  have table : ∀ w ∈ windows,
      (2 ≤ w.1 ∧ 2 ≤ w.2.1 ∧ 2 ≤ w.2.2.1 ∧ 2 ≤ w.2.2.2) ∧
      (∀ i : Fin w.2.2.1, w.2.1 < i.val → ¬ i.val.Prime) ∧
      (∀ i : Fin w.2.2.2, w.2.2.1 < i.val → ¬ i.val.Prime) ∧
      (14407712 / 7761663 : ℚ) *
        (limit w.1 * (limit w.2.1 * (limit w.2.2.1 * limit w.2.2.2))) ≤ 2 := by
    simp only [windows, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide +kernel
  obtain ⟨⟨wp, wq, wr, ws⟩, gr, gs, hw⟩ := table w hw
  by_contra! bq
  have br := floor_of_prime (by omega : w.2.1 < r) hr gr
  have bs := floor_of_prime (by omega : w.2.2.1 < s) hs gs
  exact excluded h wp wq wr ws (by omega) bq br bs hw

private def Candidate (p q : ℕ) : Prop := ∃ w ∈ windows, p = w.1 ∧ q < w.2.1

private theorem bounded_pair {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (h19 : 19 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : 2 < (14407712 / 7761663 : ℚ) * (limit p * (limit q * (limit r * limit s)))) :
    Candidate p q := by
  have hp47 := first_lt hq hr hs hpq hqr hrs h
  have check : ∀ i : Fin 47, 19 ≤ i.val → i.val.Prime → ∃ w ∈ windows, i.val = w.1 := by
    decide +kernel
  obtain ⟨w, hw, e⟩ := check ⟨p, hp47⟩ h19 hp
  exact ⟨w, hw, e, window_sound w hw e hr hs hqr hrs h⟩

private def Closes (range : ℕ → Prop) : Prop :=
  ∀ p q r s a b c d : ℕ, range p → Candidate p q →
    p.Prime → q.Prime → r.Prime → s.Prime → 19 ≤ p → p < q → q < r → r < s →
    0 < a → 0 < b → 0 < c → 0 < d →
    let n := 23284989 * p ^ a * q ^ b * r ^ c * s ^ d
    n < 10 ^ 21 → n.Weird → (∀ t ∈ n.properDivisors, t.Deficient) → False

/-- The first two free primes lie in the table, with first prime 19 or 23. -/
def H1 : Prop := Closes (fun p => p ≤ 23)

/-- The first two free primes lie in the table, with first prime 29 through 43. -/
def H2 : Prop := Closes (fun p => 23 < p)

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro small large
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1
  dsimp only
  intro xs ys hg ha hn hw hd
  obtain ⟨hxs, hys, hlen⟩ := hg
  obtain ⟨x, xs1, hx, hxs1, e0⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨y, xs2, hy, hxs2, e1⟩ := List.forall₂_cons_left_iff.mp hxs1
  obtain ⟨z, xs3, hz, hxs3, e2⟩ := List.forall₂_cons_left_iff.mp hxs2
  have e3 := List.forall₂_nil_left_iff.mp hxs3
  subst xs xs1 xs2 xs3
  obtain ⟨x, a⟩ := x
  obtain ⟨y, b⟩ := y
  obtain ⟨z, c⟩ := z
  obtain ⟨_, hx, _, ha'⟩ := hx
  obtain ⟨_, hy, _, hb'⟩ := hy
  obtain ⟨_, hz, _, hc'⟩ := hz
  dsimp only at hx hy hz ha' hb' hc'
  subst x y z
  have ea : a = 9 := (ha' rfl).symm
  have eb : b = 1 := (hb' rfl).symm
  have ec : c = 2 := (hc' rfl).symm
  subst a b c
  obtain ⟨u, v, w, t, rfl⟩ : ∃ u v w t, ys = [u, v, w, t] := by
    cases ys with
    | nil => simp at hlen
    | cons u ys =>
      cases ys with
      | nil => simp at hlen
      | cons v ys =>
        cases ys with
        | nil => simp at hlen
        | cons w ys =>
          cases ys with
          | nil => simp at hlen
          | cons t ys =>
            have he : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
            exact ⟨u, v, w, t, by rw [he]⟩
  obtain ⟨p, a⟩ := u
  obtain ⟨q, b⟩ := v
  obtain ⟨r, c⟩ := w
  obtain ⟨s, d⟩ := t
  obtain ⟨hp0, _, hp, _, hpa, hq0, _, hq, _, hqb, hr0, _, hr, _, hrc, hs0, _, hs, _, hsd, _⟩ := hys
  have he := envelope hp hq hr hs ha.2 hw
  have hpair := bounded_pair hp hq hr hs hp0 (by omega) (by omega) (by omega) he
  let n := 23284989 * p ^ a * q ^ b * r ^ c * s ^ d
  have en : value [(3, 9), (7, 1), (13, 2), (p, a), (q, b), (r, c), (s, d)] = n := by
    simp [value, n, ← mul_assoc]
  change value [(3, 9), (7, 1), (13, 2), (p, a), (q, b), (r, c), (s, d)] < _ at hn
  change (value [(3, 9), (7, 1), (13, 2), (p, a), (q, b), (r, c), (s, d)]).Weird at hw
  change ∀ t ∈ (value [(3, 9), (7, 1), (13, 2), (p, a), (q, b), (r, c), (s, d)]).properDivisors,
    t.Deficient at hd
  rw [en] at hn hw hd
  by_cases h : p ≤ 23
  · exact small p q r s a b c d h hpair hp hq hr hs hp0 (by omega) (by omega) (by omega)
      hpa hqb hrc hsd hn hw hd
  · exact large p q r s a b c d (by omega) hpair hp hq hr hs hp0 (by omega) (by omega) (by omega)
      hpa hqb hrc hsd hn hw hd

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
