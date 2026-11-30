import OMAStatements.S_oeis_a322944

namespace OMA.Aux322944

open Polynomial Finset

noncomputable def q : ℕ → ℝ[X]
  | 0 => 1
  | (n + 1) => (X + C ((n : ℝ) + 1)) * q n + C 3 * (X * derivative (q n))

theorem qdef (n : ℕ) :
    q (n + 1) = (X + C ((n : ℝ) + 1)) * q n + C 3 * (X * derivative (q n)) := rfl

theorem q0 : q 0 = 1 := rfl

theorem qe (n : ℕ) :
    q (n + 1) = (X + ((n : ℝ[X]) + 1)) * q n + 3 * (X * derivative (q n)) := by
  rw [qdef]
  simp only [C_add, C_1, C_eq_natCast, C_ofNat]

theorem q1 : q 1 = X + 1 := by
  show q (0 + 1) = _
  rw [qe 0, q0]
  simp only [Nat.cast_zero, derivative_one]
  ring

theorem q2 : q 2 = X * X + 6 * X + 2 := by
  show q (1 + 1) = _
  rw [qe 1, q1]
  simp only [Nat.cast_one, derivative_add, derivative_X, derivative_one]
  ring

theorem q3 : q 3 = X * X * X + 15 * (X * X) + 38 * X + 6 := by
  show q (2 + 1) = _
  rw [qe 2, q2]
  simp only [Nat.cast_ofNat, derivative_add, derivative_mul, derivative_X, derivative_ofNat]
  ring

theorem L : ∀ n : ℕ, 3 * (X * derivative (q (n + 3))) =
    3 * ((n : ℝ[X]) + 3) * q (n + 3) - 3 * ((n : ℝ[X]) + 3) * (2 * (n : ℝ[X]) + 5) * q (n + 2)
      + ((n : ℝ[X]) + 3) * ((n : ℝ[X]) + 2) * (4 * (n : ℝ[X]) + 7) * q (n + 1)
      - ((n : ℝ[X]) + 2) * ((n : ℝ[X]) + 3) * (((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 1)) * q n := by
  intro n
  induction n with
  | zero =>
    show 3 * (X * derivative (q 3)) =
      3 * (((0 : ℕ) : ℝ[X]) + 3) * q 3 - 3 * (((0 : ℕ) : ℝ[X]) + 3) * (2 * ((0 : ℕ) : ℝ[X]) + 5) * q 2
      + (((0 : ℕ) : ℝ[X]) + 3) * (((0 : ℕ) : ℝ[X]) + 2) * (4 * ((0 : ℕ) : ℝ[X]) + 7) * q 1
      - (((0 : ℕ) : ℝ[X]) + 2) * (((0 : ℕ) : ℝ[X]) + 3) * ((((0 : ℕ) : ℝ[X]) + 1) * (((0 : ℕ) : ℝ[X]) + 1)) * q 0
    rw [q3, q2, q1, q0]
    simp only [Nat.cast_zero, derivative_add, derivative_mul, derivative_X, derivative_ofNat]
    ring
  | succ n ih =>
    have e0 := qe n
    have e1 : q (n + 2) = (X + ((n : ℝ[X]) + 2)) * q (n + 1) + 3 * (X * derivative (q (n + 1))) :=
      (qe (n + 1)).trans (by push_cast; ring)
    have e2 : q (n + 3) = (X + ((n : ℝ[X]) + 3)) * q (n + 2) + 3 * (X * derivative (q (n + 2))) :=
      (qe (n + 2)).trans (by push_cast; ring)
    have e3 : q (n + 4) = (X + ((n : ℝ[X]) + 4)) * q (n + 3) + 3 * (X * derivative (q (n + 3))) :=
      (qe (n + 3)).trans (by push_cast; ring)
    have h' := congrArg derivative ih
    have e3' := congrArg derivative e3
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_natCast,
      derivative_ofNat, derivative_one] at h' e3'
    show 3 * (X * derivative (q (n + 4))) =
      3 * (((n + 1 : ℕ) : ℝ[X]) + 3) * q (n + 4)
      - 3 * (((n + 1 : ℕ) : ℝ[X]) + 3) * (2 * ((n + 1 : ℕ) : ℝ[X]) + 5) * q (n + 3)
      + (((n + 1 : ℕ) : ℝ[X]) + 3) * (((n + 1 : ℕ) : ℝ[X]) + 2) * (4 * ((n + 1 : ℕ) : ℝ[X]) + 7) * q (n + 2)
      - (((n + 1 : ℕ) : ℝ[X]) + 2) * (((n + 1 : ℕ) : ℝ[X]) + 3)
        * ((((n + 1 : ℕ) : ℝ[X]) + 1) * (((n + 1 : ℕ) : ℝ[X]) + 1)) * q (n + 1)
    push_cast
    linear_combination ((n : ℝ[X]) + X + 1) * ih + 3 * X * h'
      + ((n : ℝ[X]) + 1) ^ 2 * ((n : ℝ[X]) + 2) * ((n : ℝ[X]) + 3) * e0
      - ((n : ℝ[X]) + 2) * ((n : ℝ[X]) + 3) * (4 * (n : ℝ[X]) + 7) * e1
      + 3 * ((n : ℝ[X]) + 3) * (2 * (n : ℝ[X]) + 5) * e2
      - 3 * ((n : ℝ[X]) + 4) * e3 + 3 * X * e3'

theorem qR (n : ℕ) : q (n + 4) =
    (X + (4 * (n : ℝ[X]) + 13)) * q (n + 3) - 3 * ((n : ℝ[X]) + 3) * (2 * (n : ℝ[X]) + 5) * q (n + 2)
      + ((n : ℝ[X]) + 3) * ((n : ℝ[X]) + 2) * (4 * (n : ℝ[X]) + 7) * q (n + 1)
      - ((n : ℝ[X]) + 2) * ((n : ℝ[X]) + 3) * (((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 1)) * q n := by
  have e3 : q (n + 4) = (X + ((n : ℝ[X]) + 4)) * q (n + 3) + 3 * (X * derivative (q (n + 3))) :=
    (qe (n + 3)).trans (by push_cast; ring)
  linear_combination e3 + L n

theorem pm : ∀ n : ℕ, OMA.S_oeis_a322944.poly n = (q n).map Complex.ofRealHom
  | 0 => by
    rw [q0, OMA.S_oeis_a322944.poly, Polynomial.map_one]
  | 1 => by
    rw [q1, OMA.S_oeis_a322944.poly]
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  | 2 => by
    rw [q2, OMA.S_oeis_a322944.poly]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat]
    ring
  | 3 => by
    rw [q3, OMA.S_oeis_a322944.poly]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat]
    ring
  | (n + 4) => by
    rw [OMA.S_oeis_a322944.poly, pm n, pm (n + 1), pm (n + 2), pm (n + 3), qR n]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_natCast, Polynomial.map_one, C_add, C_mul, C_pow,
      C_eq_natCast, C_ofNat, C_1]
    ring

theorem q_coeff : ∀ n : ℕ, (q n).coeff n = 1 ∧ ∀ m, n < m → (q n).coeff m = 0 := by
  intro n
  induction n with
  | zero =>
    refine ⟨by rw [q0]; exact coeff_one_zero, ?_⟩
    intro m hm
    rw [q0, coeff_one, if_neg (by omega)]
  | succ n ih =>
    have key : ∀ m, (q (n + 1)).coeff (m + 1) = (q n).coeff m + ((n : ℝ) + 1) * (q n).coeff (m + 1)
        + 3 * ((q n).coeff (m + 1) * ((m : ℝ) + 1)) := by
      intro m
      rw [qdef]
      simp only [coeff_add, add_mul, coeff_X_mul, coeff_C_mul, coeff_derivative]
    refine ⟨?_, ?_⟩
    · rw [key, ih.1, ih.2 (n + 1) (by omega)]; ring
    · intro m hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [key, ih.2 m' (by omega), ih.2 (m' + 1) (by omega)]; ring

theorem q_natDegree (n : ℕ) : (q n).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr (q_coeff n).2)
    (le_natDegree_of_ne_zero (by rw [(q_coeff n).1]; exact one_ne_zero))

theorem q_monic (n : ℕ) : (q n).Monic := by
  rw [Monic.def, ← coeff_natDegree, q_natDegree]
  exact (q_coeff n).1

theorem sign_erase (r : ℕ → ℝ) (hr : StrictMono r) (n i : ℕ) (hi : i < n) :
    0 < (-1 : ℝ) ^ (n + i + 1) * ∏ j ∈ (range n).erase i, (r i - r j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · have e : (range (n + 1)).erase i = insert n ((range n).erase i) := by
        ext j
        simp only [mem_erase, mem_range, mem_insert]
        omega
      rw [e, prod_insert (by simp)]
      have h1 := ih h
      have h2 : r i - r n < 0 := sub_neg.mpr (hr h)
      have e2 : (-1 : ℝ) ^ (n + 1 + i + 1) = -(-1 : ℝ) ^ (n + i + 1) := by ring
      rw [e2]
      nlinarith [mul_pos h1 (neg_pos.mpr h2)]
    · rw [h]
      have e : (range (n + 1)).erase n = range n := by
        ext j
        simp only [mem_erase, mem_range]
        omega
      rw [e]
      have e2 : (-1 : ℝ) ^ (n + 1 + n + 1) = 1 := by
        rw [show n + 1 + n + 1 = 2 * (n + 1) by ring, pow_mul]; norm_num
      rw [e2, one_mul]
      exact prod_pos (fun j hj => sub_pos.mpr (hr (mem_range.mp hj)))

theorem ivt (p : ℝ[X]) {u v : ℝ} (huv : u < v) (h : p.eval u * p.eval v < 0) :
    ∃ c, u < c ∧ c < v ∧ p.eval c = 0 := by
  have hc : ContinuousOn (fun x => p.eval x) (Set.Icc u v) := p.continuous.continuousOn
  by_cases hu : p.eval u < 0
  · have hv : 0 < p.eval v := by nlinarith
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo huv.le hc ⟨hu, hv⟩
    exact ⟨c, hc1.1, hc1.2, hc2⟩
  · have hu' : 0 < p.eval u := by
      by_contra h0
      have h1 : p.eval u = 0 := le_antisymm (not_lt.mp h0) (not_lt.mp hu)
      rw [h1, zero_mul] at h
      exact lt_irrefl _ h
    have hv : p.eval v < 0 := by nlinarith
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo' huv.le hc ⟨hv, hu'⟩
    exact ⟨c, hc1.1, hc1.2, hc2⟩

theorem roots_step (p : ℝ[X]) (n : ℕ) (z : ℕ → ℝ) (hz : ∀ k, k ≤ n → z k < z (k + 1))
    (hz0 : z (n + 1) = 0) (hs : ∀ k, k ≤ n → p.eval (z k) * p.eval (z (k + 1)) < 0) :
    ∃ s : ℕ → ℝ, StrictMono s ∧ (∀ i, i ≤ n → s i < 0) ∧ (∀ i, i ≤ n → p.eval (s i) = 0) := by
  have key : ∀ k, ∃ c : ℝ, (k ≤ n → z k < c ∧ c < z (k + 1) ∧ p.eval c = 0) ∧
      (n < k → c = (k : ℝ) - n) := by
    intro k
    by_cases hk : k ≤ n
    · obtain ⟨c, h1, h2, h3⟩ := ivt p (hz k hk) (hs k hk)
      exact ⟨c, fun _ => ⟨h1, h2, h3⟩, fun h => absurd hk (not_le.mpr h)⟩
    · exact ⟨(k : ℝ) - n, fun h => absurd h hk, fun _ => rfl⟩
  choose s hs1 hs2 using key
  have zle : ∀ j k, k + j = n + 1 → z k ≤ 0 := by
    intro j
    induction j with
    | zero => intro k hk; rw [show k = n + 1 by omega, hz0]
    | succ j ih =>
      intro k hk
      exact le_trans (hz k (by omega)).le (ih (k + 1) (by omega))
  have sneg : ∀ i, i ≤ n → s i < 0 := fun i hi =>
    lt_of_lt_of_le (hs1 i hi).2.1 (zle (n - i) (i + 1) (by omega))
  refine ⟨s, strictMono_nat_of_lt_succ ?_, sneg, fun i hi => (hs1 i hi).2.2⟩
  intro k
  rcases lt_trichotomy k n with h | h | h
  · exact lt_trans (hs1 k h.le).2.1 (hs1 (k + 1) h).1
  · have a1 := sneg k h.le
    have a2 := hs2 (k + 1) (by omega)
    have a3 : (k : ℝ) = n := by exact_mod_cast h
    rw [a2]; push_cast; linarith
  · have a1 := hs2 k h
    have a2 := hs2 (k + 1) (by omega)
    rw [a1, a2]; push_cast; linarith

theorem exists_M (p : ℝ[X]) (N : ℕ) (hN : 0 < N) (hm : p.Monic) (hd : p.natDegree = N) (B : ℝ) :
    ∃ M, M < B ∧ 0 < (-1 : ℝ) ^ N * p.eval M := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ[X], P = C ((-1 : ℝ) ^ N) * p.comp (-X) := ⟨_, rfl⟩
  have hnd : (p.comp (-X)).natDegree = N := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, hd]
  have hlc : (p.comp (-X)).leadingCoeff = (-1 : ℝ) ^ N := by
    rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; exact one_ne_zero),
      hm.leadingCoeff, one_mul, leadingCoeff_neg, leadingCoeff_X, hd]
  have hc : ((-1 : ℝ) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hPd : 0 < P.degree := by
    rw [hP, degree_C_mul hc]
    exact natDegree_pos_iff_degree_pos.mp (by rw [hnd]; exact hN)
  have hPl : 0 ≤ P.leadingCoeff := by
    rw [hP, leadingCoeff_mul, leadingCoeff_C, hlc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have ht := P.tendsto_atTop_of_leadingCoeff_nonneg hPd hPl
  obtain ⟨x, hx1, hx2⟩ :=
    ((ht.eventually_gt_atTop 0).and (Filter.eventually_gt_atTop (-B))).exists
  refine ⟨-x, by linarith, ?_⟩
  rw [hP, eval_mul, eval_C, eval_comp, eval_neg, eval_X] at hx1
  exact hx1

theorem inv : ∀ n : ℕ, ∃ r : ℕ → ℝ, StrictMono r ∧ (∀ i, i < n → r i < 0) ∧
    q n = Lagrange.nodal (range n) r := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun k => (k : ℝ), Nat.strictMono_cast, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    rw [q0, range_zero, Lagrange.nodal_empty]
  | succ n ih =>
    obtain ⟨r, hr, hneg, hq⟩ := ih
    have ev : ∀ i, i < n → (q (n + 1)).eval (r i) =
        3 * r i * ∏ j ∈ (range n).erase i, (r i - r j) := by
      intro i hi
      rw [qdef, hq]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rw [Lagrange.eval_nodal_at_node (mem_range.mpr hi),
        Lagrange.eval_nodal_derivative_eval_node_eq (mem_range.mpr hi), Lagrange.eval_nodal]
      ring
    have ev0 : 0 < (q (n + 1)).eval 0 := by
      rw [qdef, hq]
      simp only [eval_add, eval_mul, eval_C, eval_X, Lagrange.eval_nodal]
      have h1 : 0 < ∏ j ∈ range n, (0 - r j) :=
        prod_pos (fun j hj => by have := hneg j (mem_range.mp hj); linarith)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hn h1.le]
    have hsg : ∀ i, i < n → 0 < (-1 : ℝ) ^ (n + i) * (q (n + 1)).eval (r i) := by
      intro i hi
      rw [ev i hi]
      have h1 := sign_erase r hr n i hi
      have e : (-1 : ℝ) ^ (n + i + 1) = -(-1 : ℝ) ^ (n + i) := by ring
      rw [e] at h1
      nlinarith [mul_pos h1 (neg_pos.mpr (hneg i hi))]
    obtain ⟨M, hM1, hM2⟩ :=
      exists_M (q (n + 1)) (n + 1) (Nat.succ_pos n) (q_monic _) (q_natDegree _) (min (r 0) 0)
    obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ,
        z = fun k => if k = 0 then M else if k ≤ n then r (k - 1) else 0 := ⟨_, rfl⟩
    have z0 : z 0 = M := by rw [hz]; simp
    have z1 : ∀ i, i < n → z (i + 1) = r i := by
      intro i hi
      have hi' : i + 1 ≤ n := hi
      rw [hz]
      simp [hi']
    have z2 : z (n + 1) = 0 := by rw [hz]; simp
    have hsz : ∀ k, k ≤ n + 1 → 0 < (-1 : ℝ) ^ (n + 1 + k) * (q (n + 1)).eval (z k) := by
      intro k hk
      cases k with
      | zero => rw [z0]; exact hM2
      | succ i =>
        by_cases hi : i < n
        · rw [z1 i hi]
          have e : (-1 : ℝ) ^ (n + 1 + (i + 1)) = (-1 : ℝ) ^ (n + i) := by
            rw [show n + 1 + (i + 1) = (n + i) + 2 by ring, pow_add]; norm_num
          rw [e]
          exact hsg i hi
        · have hin : i = n := by omega
          rw [hin, z2]
          have e : (-1 : ℝ) ^ (n + 1 + (n + 1)) = 1 := by
            rw [← two_mul, pow_mul]; norm_num
          rw [e, one_mul]
          exact ev0
    have hzlt : ∀ k, k ≤ n → z k < z (k + 1) := by
      intro k hk
      cases k with
      | zero =>
        rw [z0]
        by_cases h0 : 0 < n
        · rw [z1 0 h0]
          exact lt_of_lt_of_le hM1 (min_le_left _ _)
        · have e : z (0 + 1) = 0 := by rw [← z2]; congr 1; omega
          rw [e]
          exact lt_of_lt_of_le hM1 (min_le_right _ _)
      | succ i =>
        rw [z1 i (by omega)]
        by_cases h : i + 1 < n
        · rw [z1 (i + 1) h]
          exact hr (Nat.lt_succ_self i)
        · have e : z (i + 1 + 1) = 0 := by rw [← z2]; congr 1; omega
          rw [e]
          exact hneg i (by omega)
    have hprod : ∀ k, k ≤ n →
        (q (n + 1)).eval (z k) * (q (n + 1)).eval (z (k + 1)) < 0 := by
      intro k hk
      have h1 := hsz k (by omega)
      have h2 := hsz (k + 1) (by omega)
      have e : (-1 : ℝ) ^ (n + 1 + (k + 1)) = -(-1 : ℝ) ^ (n + 1 + k) := by ring
      rw [e] at h2
      have s2 : ((-1 : ℝ) ^ (n + 1 + k)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h3 := mul_pos h1 h2
      have h4 : ((-1 : ℝ) ^ (n + 1 + k)) ^ 2 *
          ((q (n + 1)).eval (z k) * (q (n + 1)).eval (z (k + 1))) =
          (q (n + 1)).eval (z k) * (q (n + 1)).eval (z (k + 1)) := by rw [s2, one_mul]
      nlinarith
    obtain ⟨s, hsm, hsneg, hsroot⟩ := roots_step (q (n + 1)) n z hzlt z2 hprod
    refine ⟨s, hsm, fun i hi => hsneg i (by omega), ?_⟩
    have hnm : (Lagrange.nodal (range (n + 1)) s).Monic := Lagrange.nodal_monic
    have hnd : (Lagrange.nodal (range (n + 1)) s).natDegree = n + 1 := by
      rw [Lagrange.natDegree_nodal, card_range]
    have hlead : (Lagrange.nodal (range (n + 1)) s).coeff (n + 1) = 1 := by
      have h := hnm.leadingCoeff
      rw [← coeff_natDegree, hnd] at h
      exact h
    apply eq_of_degree_sub_lt_of_eval_finset_eq ((range (n + 1)).image s)
    · rw [card_image_of_injective _ hsm.injective, card_range, degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub]
      rcases eq_or_lt_of_le hm with h | h
      · rw [← h, (q_coeff (n + 1)).1, hlead, sub_self]
      · rw [(q_coeff (n + 1)).2 m h, coeff_eq_zero_of_natDegree_lt (by rw [hnd]; exact h), sub_self]
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rw [hsroot i (by have := mem_range.mp hi; omega), Lagrange.eval_nodal_at_node hi]

end OMA.Aux322944

open Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a322944.main := by
  intro n z hz
  obtain ⟨r, hr, hneg, hq⟩ := OMA.Aux322944.inv n
  rw [OMA.Aux322944.pm n, hq] at hz
  simp only [Lagrange.nodal_eq, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, eval_prod, eval_sub, eval_X, eval_C] at hz
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp hz
  have hz' : z = Complex.ofRealHom (r i) := sub_eq_zero.mp hzi
  rw [hz']
  refine ⟨?_, ?_, ?_⟩
  · show ((r i : ℝ) : ℂ).im = 0
    exact Complex.ofReal_im _
  · show ((r i : ℝ) : ℂ).re < 0
    rw [Complex.ofReal_re]
    exact hneg i (mem_range.mp hi)
  · rw [OMA.Aux322944.pm n, derivative_map, eval_map, eval₂_at_apply, hq,
      Lagrange.eval_nodal_derivative_eval_node_eq hi, Lagrange.eval_nodal]
    intro h
    have h2 : (∏ j ∈ (range n).erase i, (r i - r j)) = 0 := Complex.ofReal_eq_zero.mp h
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h2
    exact (mem_erase.mp hj).1 (hr.injective (sub_eq_zero.mp hj0)).symm
