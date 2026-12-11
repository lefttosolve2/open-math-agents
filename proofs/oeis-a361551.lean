import OMAStatements.S_oeis_a361551

-- Problem: OEIS A361551, A(x) = Sum_{n>=0} d^n/dx^n (x^(5n) A(x)^n)/n!: Kotesovec's conjectured asymptotic (case r = 5, s = 1)
-- Upstream: statements/oeis-a361551.lean (declaration OMA.S_oeis_a361551.main)
-- Credit: @tmarkovich

/-!
Proof of `a(n) ~ c n! n^alpha (4/w)^n` (for some constant `c`, with the stated `alpha`, `w exp w = 1`) for OEIS A361551, and of
the existence of a solution. The asymptotic was conjectured by Vaclav Kotesovec (OEIS, Mar 2023), in a family indexed by `(r, s)`;
only the case `r = 5`, `s = 1` of the Lean statement is proved here, and no numerical value of `c` is claimed. The argument below
was found and formalized by an AI agent (Claude Code) working for @tmarkovich; it is elementary (no Borel-plane analysis), and the
renewal part is taken over from our proofs of A292814 and A293456. Factorially divergent series defined by functional equations
are treated in the literature by E. A. Bender and by M. Borinsky; no result of theirs is used.

* Lagrange inversion (proved here from scratch): `B(x - x^5 A) = x`, `A = B'` gives `a_0 = 1` and
  `a_m = sum_{1 <= k <= m} C(4m+k, k) [y^(m-k)] A^k` where `A = sum_m a_m y^m`, `y = x^4`.
* Crude bound `a_m <= u_m = (2/5) m! 13^m` (`m >= 1`), `u_0 = 1`: the convolution square of `u` is at most `(12/5) u`.
* Put `sigma_n = (4/w)^n prod_{1 <= i <= n} (i + alpha)`, `g_n = a_n / sigma_n`. In `[y^(n-k)] A^k` either one entry has index
  `>= n/2` (then it is unique), or all are `< n/2`, and the latter are exponentially small by a Chernoff bound at `y = 2/(5n)`.
  Keeping the first two coefficients of the other factors gives `g_n = sum_j W(n,j) g_(n-j) + O(n^(-2)) max_{m<n} g_m` with
  `W >= 0`, `W(n,j) = O(2^(-j))`, `W(n,1) >= 1/4`. With `w exp w = 1` and the stated `alpha`, `sum_j W(n,j) = 1 + O(n^(-2))`.
* Such a perturbed renewal recurrence forces `g_n` to converge to a positive limit.
-/

section SecR
open Filter Topology Finset

namespace OMA.A361551.REN

/-- tail of a geometric bound -/
lemma geo_tail (K : ℝ) (hK : 0 ≤ K) (i n : ℕ) :
    ∑ j ∈ Finset.Ioc i n, K / 2 ^ j ≤ K / 2 ^ i := by
  have h : ∀ n, i ≤ n → ∑ j ∈ Finset.Ioc i n, K / 2 ^ j ≤ K / 2 ^ i - K / 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have : K / 2 ^ (m+1) = K / 2 ^ m / 2 := by rw [pow_succ]; field_simp
      linarith
  rcases le_total i n with hn | hn
  · have := h n hn
    have h2 : 0 ≤ K / 2 ^ n := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]; simp; positivity

lemma sq_tail (C : ℝ) (hC : 0 ≤ C) (a n : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a n, C / (m:ℝ) ^ 2 ≤ C / ((a:ℝ) - 1) := by
  have h : ∀ n, a ≤ n + 1 → ∑ m ∈ Finset.Icc a n, C / (m:ℝ) ^ 2 ≤ C / ((a:ℝ) - 1) - C / n := by
    intro n hn
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hb : 1 ≤ b := by omega
    have : b ≤ n := by omega
    induction n, this using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have := ih (by omega)
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hb.trans hm
      have : C / ((m+1:ℕ):ℝ)^2 ≤ C / m - C / ((m+1:ℕ):ℝ) := by
        push_cast
        have : C / (m:ℝ) - C / (m+1) = C / (m * (m+1)) := by field_simp; ring
        rw [this]
        apply div_le_div_of_nonneg_left hC (by positivity)
        nlinarith
      linarith
  rcases le_total a (n+1) with hn | hn
  · have := h n hn
    have : 0 ≤ C / (n:ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty (by omega)]
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    simp; apply div_nonneg hC; linarith

structure Ren (g : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (C K c : ℝ) (n0 : ℕ) : Prop where
  hC : 0 ≤ C
  hK : 0 ≤ K
  hc : 0 < c
  hn0 : 2 ≤ n0
  hg : ∀ n, 1 ≤ n → 0 < g n
  hW0 : ∀ n j, 0 ≤ W n j
  hWw : ∀ n j, n0 ≤ n → W n j ≤ K / 2 ^ j
  hs : ∀ n, n0 ≤ n → |∑ j ∈ Finset.Icc 1 (n-1), W n j - 1| ≤ C / (n:ℝ)^2
  hlo : ∀ n, n0 ≤ n → ∑ j ∈ Finset.Icc 1 (n-1), W n j * g (n-j) ≤ g n
  hup : ∀ n, n0 ≤ n → ∀ M, (∀ m, 1 ≤ m → m < n → g m ≤ M) →
    g n ≤ ∑ j ∈ Finset.Icc 1 (n-1), W n j * g (n-j) + C / (n:ℝ)^2 * M
  hW1 : ∀ n, n0 ≤ n → c ≤ W n 1

variable {g : ℕ → ℝ} {W : ℕ → ℕ → ℝ} {C K c : ℝ} {n0 : ℕ}

lemma window (h : Ren g W C K c n0) (n1 J : ℕ) (hn1 : n0 ≤ n1) (hJ : J < n1) (a : ℝ) (ha : 0 ≤ a)
    (hw : ∀ m, n1 - J ≤ m → m < n1 → a ≤ g m) :
    ∀ n, n1 - J ≤ n → a * (1 - ∑ m ∈ Finset.Icc n1 n, (C / (m:ℝ)^2 + K / 2 ^ (J + m - n1))) ≤ g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases lt_or_ge n n1 with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega)]; simp; exact hw n hn hlt
  set y : ℕ → ℝ := fun n => 1 - ∑ m ∈ Finset.Icc n1 n, (C / (m:ℝ)^2 + K / 2 ^ (J + m - n1)) with hy
  have hnn : ∀ m : ℕ, 0 ≤ C / (m:ℝ)^2 + K / 2 ^ (J + m - n1) := fun m => by
    have := h.hC; have := h.hK; positivity
  have hmono : ∀ p q, p ≤ q → y q ≤ y p := by
    intro p q hpq
    simp only [hy]
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => C / (m:ℝ)^2 + K / 2 ^ (J + m - n1))
      (Finset.Icc_subset_Icc_right (a := n1) hpq) (fun i _ _ => hnn i)
    linarith
  have hstep : y n = y (n-1) - (C / (n:ℝ)^2 + K / 2 ^ (J + n - n1)) := by
    simp only [hy]
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n-1, by have := h.hn0; omega⟩
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel]; ring
  have hy1 : y (n-1) ≤ 1 := by
    simp only [hy]
    have := Finset.sum_nonneg (s := Finset.Icc n1 (n-1)) (f := fun m : ℕ => C / (m:ℝ)^2 + K / 2 ^ (J + m - n1)) (fun i _ => hnn i)
    linarith
  change a * y n ≤ g n
  rcases lt_or_ge (y n) 0 with hneg | hpos
  · have := h.hg n (by have := h.hn0; omega)
    nlinarith
  have hy0 : 0 ≤ y (n-1) := by have := hnn n; linarith
  have hlo := h.hlo n (by omega)
  set i := J + n - n1 with hi
  have hi1 : i ≤ n - 1 := by omega
  have e1 : ∑ j ∈ Finset.Icc 1 i, W n j * (a * y (n-1)) ≤ ∑ j ∈ Finset.Icc 1 (n-1), W n j * g (n-j) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 i, W n j * g (n-j) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_Icc] at hj
            apply mul_le_mul_of_nonneg_left _ (h.hW0 n j)
            refine le_trans ?_ (ih (n-j) (by omega) (by omega))
            exact mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) ha
      _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hi1)
            intro j hj _
            rw [Finset.mem_Icc] at hj
            exact mul_nonneg (h.hW0 n j) (h.hg _ (by omega)).le
  have e2 : 1 - C / (n:ℝ)^2 - K / 2 ^ i ≤ ∑ j ∈ Finset.Icc 1 i, W n j := by
    have hs := (abs_le.mp (h.hs n (by omega))).1
    have hsplit : ∑ j ∈ Finset.Icc 1 (n-1), W n j = ∑ j ∈ Finset.Icc 1 i, W n j + ∑ j ∈ Finset.Ioc i (n-1), W n j := by
      rw [← Finset.sum_union]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      · rw [Finset.disjoint_left]; intro j; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have ht : ∑ j ∈ Finset.Ioc i (n-1), W n j ≤ K / 2 ^ i :=
      (Finset.sum_le_sum (fun j _ => h.hWw n j (by omega))).trans (geo_tail K h.hK i (n-1))
    linarith
  rw [← Finset.sum_mul] at e1
  have hay : 0 ≤ a * y (n-1) := mul_nonneg ha hy0
  have e3 := mul_le_mul_of_nonneg_right e2 hay
  have e4 : a * y n ≤ (1 - C / (n:ℝ)^2 - K / 2 ^ i) * (a * y (n-1)) := by
    rw [hstep]
    have := hnn n
    have : a * y (n-1) * (C / (n:ℝ)^2 + K / 2 ^ (J + n - n1)) ≤ a * 1 * (C / (n:ℝ)^2 + K / 2 ^ (J + n - n1)) := by
      apply mul_le_mul_of_nonneg_right _ this
      exact mul_le_mul_of_nonneg_left hy1 ha
    rw [hi]
    nlinarith
  linarith

lemma window' (h : Ren g W C K c n0) (n1 J : ℕ) (hn1 : n0 ≤ n1) (hJ : J < n1) (a : ℝ) (ha : 0 ≤ a)
    (hw : ∀ m, n1 - J ≤ m → m < n1 → a ≤ g m) (n : ℕ) (hn : n1 ≤ n) :
    a * (1 - C / ((n1:ℝ) - 1) - 2 * K / 2 ^ J) ≤ g n := by
  refine le_trans ?_ (window h n1 J hn1 hJ a ha hw n (by omega))
  apply mul_le_mul_of_nonneg_left _ ha
  rw [Finset.sum_add_distrib]
  have e1 := sq_tail C h.hC n1 n (h.hn0.trans hn1)
  have e2 : ∑ m ∈ Finset.Icc n1 n, K / 2 ^ (J + m - n1) ≤ 2 * K / 2 ^ J := by
    have : ∑ m ∈ Finset.Icc n1 n, K / 2 ^ (J + m - n1) = ∑ j ∈ Finset.Icc J (J + n - n1), K / (2:ℝ) ^ j := by
      apply Finset.sum_bij' (fun m _ => J + m - n1) (fun j _ => j + n1 - J)
      all_goals (intros; (try simp only [Finset.mem_Icc] at *); (try omega))
    rw [this, ← Finset.insert_Icc_succ_left_eq_Icc (by omega), Finset.sum_insert (by simp)]
    have e := geo_tail K h.hK J (J + n - n1)
    have e' : Finset.Icc (Order.succ J) (J+n-n1) = Finset.Ioc J (J+n-n1) := by ext; simp
    rw [e']
    have : 2 * K / 2 ^ J = K / 2 ^ J + K / 2 ^ J := by ring
    linarith
  linarith

lemma bounded (h : Ren g W C K c n0) : ∃ B, 0 < B ∧ ∀ n, 1 ≤ n → g n ≤ B := by
  set P : ℕ → ℝ := fun n => ∏ m ∈ Finset.Icc n0 n, (1 + 2 * C / (m:ℝ)^2) with hP
  have hf : ∀ m : ℕ, 1 ≤ 1 + 2 * C / (m:ℝ)^2 := fun m => by
    have : 0 ≤ 2 * C / (m:ℝ)^2 := by have := h.hC; positivity
    linarith
  have hP1 : ∀ n, 1 ≤ P n := fun n => Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun i _ => hf i)
  have hPm : ∀ n, P n ≤ P (n+1) := by
    intro n
    simp only [hP]
    rcases le_total n0 (n+1) with hh | hh
    · rw [Finset.prod_Icc_succ_top hh]
      exact le_mul_of_one_le_right (zero_le_one.trans (hP1 n)) (hf _)
    · rcases hh.eq_or_lt with hh | hh
      · rw [Finset.prod_Icc_succ_top hh.ge]
        exact le_mul_of_one_le_right (zero_le_one.trans (hP1 n)) (hf _)
      · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]
  have hPmono : Monotone P := monotone_nat_of_le_succ hPm
  set B0 := ∑ m ∈ Finset.range (n0+1), |g m| with hB0
  have hB0' : ∀ m, m ≤ n0 → g m ≤ B0 := by
    intro m hm
    refine (le_abs_self _).trans ?_
    exact Finset.single_le_sum (f := fun m => |g m|) (fun i _ => abs_nonneg _) (by simp; omega)
  have hB0p : 0 < B0 := (h.hg 1 le_rfl).trans_le (hB0' 1 (by have := h.hn0; omega))
  have key : ∀ n, 1 ≤ n → g n ≤ B0 * P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    rcases lt_or_ge n n0 with hlt | hge
    · exact (hB0' n hlt.le).trans (le_mul_of_one_le_right hB0p.le (hP1 n))
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n-1, by omega⟩
    have hM : ∀ m, 1 ≤ m → m < p+1 → g m ≤ B0 * P p := by
      intro m hm1 hm2
      exact (ih m hm2 hm1).trans (mul_le_mul_of_nonneg_left (hPmono (by omega)) hB0p.le)
    have hu := h.hup (p+1) hge _ hM
    have hs := (abs_le.mp (h.hs (p+1) hge)).2
    have hM0 : 0 ≤ B0 * P p := mul_nonneg hB0p.le (zero_le_one.trans (hP1 p))
    have e1 : ∑ j ∈ Finset.Icc 1 (p+1-1), W (p+1) j * g (p+1-j) ≤ (∑ j ∈ Finset.Icc 1 (p+1-1), W (p+1) j) * (B0 * P p) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact mul_le_mul_of_nonneg_left (hM _ (by omega) (by omega)) (h.hW0 _ _)
    have e2 : P (p+1) = P p * (1 + 2 * C / ((p+1:ℕ):ℝ)^2) := by
      simp only [hP]; rw [Finset.prod_Icc_succ_top hge]
    rw [e2]
    have e3 : (∑ j ∈ Finset.Icc 1 (p+1-1), W (p+1) j) * (B0 * P p) ≤ (1 + C / ((p+1:ℕ):ℝ)^2) * (B0 * P p) :=
      mul_le_mul_of_nonneg_right (by linarith) hM0
    have : 2 * C / ((p+1:ℕ):ℝ)^2 = C / ((p+1:ℕ):ℝ)^2 + C / ((p+1:ℕ):ℝ)^2 := by ring
    rw [this]
    nlinarith
  refine ⟨B0 * Real.exp (2 * C / ((n0:ℝ)-1)), by positivity, fun n hn => (key n hn).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hB0p.le
  have : P n ≤ Real.exp (∑ m ∈ Finset.Icc n0 n, 2 * C / (m:ℝ)^2) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod (fun i _ => zero_le_one.trans (hf i))
    intro i _
    have := Real.add_one_le_exp (2 * C / (i:ℝ)^2)
    linarith
  refine this.trans (Real.exp_le_exp.mpr ?_)
  exact sq_tail (2*C) (by have := h.hC; linarith) n0 n h.hn0

lemma lower (h : Ren g W C K c n0) : ∃ b, 0 < b ∧ ∀ n, 1 ≤ n → b ≤ g n := by
  have t1 : Tendsto (fun n : ℕ => C / ((n:ℝ) - 1) + 2 * K / 2 ^ (n-1)) atTop (𝓝 (0 + 0)) := by
    apply Tendsto.add
    · apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
    · apply Tendsto.div_atTop tendsto_const_nhds
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_sub_atTop_nat 1)
  rw [add_zero] at t1
  obtain ⟨n1, hn1, hlt⟩ := ((eventually_ge_atTop (n0+1)).and (t1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hne : (Finset.Icc 1 n1).Nonempty := ⟨1, by simp; have := h.hn0; omega⟩
  obtain ⟨m0, hm0, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 n1) g hne
  rw [Finset.mem_Icc] at hm0
  have ha := h.hg m0 hm0.1
  refine ⟨g m0 / 2, by linarith, fun n hn => ?_⟩
  rcases lt_or_ge n n1 with hl | hl
  · have := hmin n (by simp; omega); linarith
  · have := window' h n1 (n1-1) (by omega) (by omega) (g m0) ha.le
      (fun m hm1 hm2 => hmin m (by simp; omega)) n hl
    nlinarith

theorem conv (h : Ren g W C K c n0) : ∃ l, 0 < l ∧ Tendsto g atTop (𝓝 l) := by
  obtain ⟨B, hB, hgB⟩ := bounded h
  obtain ⟨b, hb, hgb⟩ := lower h
  have bdd : IsBoundedUnder (· ≤ ·) atTop g := ⟨B, by
    rw [eventually_map]; filter_upwards [eventually_ge_atTop 1] with n hn using hgB n hn⟩
  have bdd' : IsBoundedUnder (· ≥ ·) atTop g := ⟨b, by
    rw [eventually_map]; filter_upwards [eventually_ge_atTop 1] with n hn using hgb n hn⟩
  have cob : IsCoboundedUnder (· ≤ ·) atTop g := bdd'.isCoboundedUnder_le
  set M := limsup g atTop with hM
  have hup : ∀ ε, 0 < ε → ∀ᶠ n in atTop, g n < M + ε := fun ε hε =>
    eventually_lt_of_limsup_lt (by rw [← hM]; linarith) bdd
  have hfr : ∀ ε, 0 < ε → ∃ᶠ n in atTop, M - ε < g n := fun ε hε =>
    frequently_lt_of_lt_limsup cob (by rw [← hM]; linarith)
  have hMb : b ≤ M := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, h1, h2⟩ := ((hup (b - M) (by linarith)).and (eventually_ge_atTop 1)).exists
    have := hgb n h2; linarith
  have hC := h.hC
  have hK := h.hK
  have hc := h.hc
  have key : ∀ J : ℕ, ∀ δ, 0 < δ → ∀ N : ℕ, ∃ n, N ≤ n ∧ J < n ∧ ∀ i, i ≤ J → M - δ ≤ g (n - i) := by
    intro J
    induction J with
    | zero =>
      intro δ hδ N
      obtain ⟨n, h1, h2⟩ := ((hfr δ hδ).and_eventually (eventually_ge_atTop (N+1))).exists
      exact ⟨n, by omega, by omega, fun i hi => by obtain rfl : i = 0 := by omega
                                                   simpa using h1.le⟩
    | succ J ih =>
      intro δ hδ N
      obtain ⟨m0, hm0⟩ := eventually_atTop.mp (hup (c*δ/8) (by positivity))
      have t1 : Tendsto (fun n : ℕ => C / (n:ℝ)^2 * (M + c*δ/8 + B) + K * B / 2 ^ (n - (m0+1))) atTop (𝓝 (0 * (M + c*δ/8 + B) + 0)) := by
        apply Tendsto.add
        · apply Tendsto.mul_const
          apply Tendsto.div_atTop tendsto_const_nhds
          exact (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
        · apply Tendsto.div_atTop tendsto_const_nhds
          exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_sub_atTop_nat _)
      rw [zero_mul, add_zero] at t1
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp (t1.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c*δ/8)))
      obtain ⟨n, hn1, hn2, hn3⟩ := ih (min (c*δ/2) δ) (by positivity) (N + N2 + n0 + m0 + J + 5)
      refine ⟨n, by omega, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge J i with hJ | hJ
      swap
      · have := hn3 i hJ
        have := min_le_right (c*δ/2) δ
        linarith
      obtain rfl : i = J + 1 := by omega
      by_contra hcon
      push Not at hcon
      set n' := n - J with hn'
      have e0 : n - (J+1) = n' - 1 := by omega
      rw [e0] at hcon
      have g1 : M - c*δ/2 ≤ g n' := by
        have := hn3 J le_rfl
        have := min_le_left (c*δ/2) δ
        linarith
      have hsm := hN2 n' (by omega)
      have hu := h.hup n' (by omega) B (fun m hm _ => hgB m hm)
      have hs := (abs_le.mp (h.hs n' (by omega))).2
      have hW := h.hW1 n' (by omega)
      set q := n' - (m0+1) with hq
      have hMe : 0 ≤ M + c*δ/8 := by have : 0 < c*δ/8 := by positivity
                                     linarith
      have pw : ∀ j ∈ Finset.Icc 1 (n'-1), W n' j * g (n'-j) ≤
          W n' j * (M + c*δ/8) - (if j = 1 then c * (δ + c*δ/8) else 0) + (if q < j then K / 2^j * B else 0) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hW0 := h.hW0 n' j
        have hgn := hgB (n'-j) (by omega)
        have hWw := h.hWw n' j (by omega)
        by_cases hj1 : j = 1
        · subst hj1
          rw [if_pos rfl, if_neg (by omega)]
          have hm : 0 < δ + c*δ/8 := by positivity
          have := mul_le_mul_of_nonneg_right hW hm.le
          have := mul_le_mul_of_nonneg_left hcon.le hW0
          linarith
        · rw [if_neg hj1]
          by_cases hj2 : q < j
          · rw [if_pos hj2]
            have a1 : W n' j * g (n'-j) ≤ W n' j * B := mul_le_mul_of_nonneg_left hgn hW0
            have a2 : W n' j * B ≤ K / 2^j * B := mul_le_mul_of_nonneg_right hWw hB.le
            have a3 := mul_nonneg hW0 hMe
            linarith
          · rw [if_neg hj2]
            have := hm0 (n'-j) (by omega)
            have := mul_le_mul_of_nonneg_left this.le hW0
            linarith
      have hsum := Finset.sum_le_sum pw
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' , if_pos (by simp; omega), ← Finset.sum_filter] at hsum
      have htail : ∑ j ∈ (Finset.Icc 1 (n'-1)).filter (fun j => q < j), K / 2^j * B ≤ K / 2^q * B := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ hB.le
        refine le_trans (le_of_eq ?_) (geo_tail K hK q (n'-1))
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hs2 : (∑ j ∈ Finset.Icc 1 (n'-1), W n' j) * (M + c*δ/8) ≤ (1 + C/(n':ℝ)^2) * (M + c*δ/8) :=
        mul_le_mul_of_nonneg_right (by linarith) hMe
      have hcc : 0 < c * (c*δ/8) := by positivity
      have e5 : K / 2^q * B = K * B / 2^q := by ring
      have : 0 < c * δ := by positivity
      nlinarith
  refine ⟨M, hb.trans_le hMb, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hMp : 0 < M := hb.trans_le hMb
  have t1 : Tendsto (fun n : ℕ => C / ((n:ℝ) - 1)) atTop (𝓝 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => 2 * K / 2 ^ n) atTop (𝓝 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  set η := ε / (4 * M) with hη
  have hηp : 0 < η := by positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (t1.eventually (gt_mem_nhds hηp))
  obtain ⟨J, hJ⟩ := (t2.eventually (gt_mem_nhds hηp)).exists
  set δ := min (ε/4) (M/2) with hδ
  have hδp : 0 < δ := by positivity
  obtain ⟨n, hn1, hn2, hn3⟩ := key J δ hδp (N1 + n0 + 2)
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp (hup ε hε)
  refine ⟨n + 1 + m0, fun t ht => ?_⟩
  have hδ1 := min_le_left (ε/4) (M/2)
  have hδ2 := min_le_right (ε/4) (M/2)
  have hw := window' h (n+1) J (by omega) (by omega) (M - δ) (by linarith)
    (fun m h1 h2 => by have := hn3 (n - m) (by omega)
                       rwa [show n - (n - m) = m by omega] at this) t (by omega)
  have hN := hN1 (n+1) (by omega)
  have hu := hm0 t (by omega)
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  have hl : 1 - 2 * η ≤ 1 - C / (((n+1:ℕ):ℝ) - 1) - 2 * K / 2 ^ J := by linarith
  have h1 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ M - δ)
  have h2 : M * η = ε / 4 := by rw [hη]; field_simp
  have h3 : 0 ≤ δ * η := by positivity
  nlinarith

end OMA.A361551.REN
end SecR

section SecP
open Finset PowerSeries
namespace OMA.A361551.PSL

def Nn (f : ℝ⟦X⟧) : Prop := ∀ n, 0 ≤ coeff n f

lemma Nn.add {f g : ℝ⟦X⟧} (hf : Nn f) (hg : Nn g) : Nn (f + g) := fun n => by
  rw [map_add]; exact add_nonneg (hf n) (hg n)
lemma Nn.mul {f g : ℝ⟦X⟧} (hf : Nn f) (hg : Nn g) : Nn (f * g) := fun n => by
  rw [coeff_mul]; exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)
lemma Nn.one : Nn 1 := fun n => by rw [coeff_one]; split_ifs <;> norm_num
lemma Nn.pow {f : ℝ⟦X⟧} (hf : Nn f) (k : ℕ) : Nn (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Nn.one
  | succ k ih => rw [pow_succ]; exact ih.mul hf
lemma Nn.nat (k : ℕ) : Nn ((k : ℕ) : ℝ⟦X⟧) := fun n => by
  rw [← map_natCast (C (R := ℝ)), coeff_C]; split_ifs <;> positivity
lemma coeff_natmul (k n : ℕ) (f : ℝ⟦X⟧) : coeff n ((k : ℝ⟦X⟧) * f) = k * coeff n f := by
  rw [← map_natCast (C (R := ℝ)), coeff_C_mul]

lemma pow_mono {a b : ℝ⟦X⟧} (ha : Nn a) (hb : Nn b) (hab : Nn (a - b)) (k : ℕ) : Nn (a ^ k - b ^ k) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    have : a ^ (k+1) - b ^ (k+1) = a * (a^k - b^k) + (a - b) * b ^ k := by ring
    rw [this]; exact (ha.mul ih).add (hab.mul (hb.pow k))

lemma pow1 {a b : ℝ⟦X⟧} (ha : Nn a) (hb : Nn b) (hab : Nn (a - b)) (k : ℕ) :
    Nn (b ^ (k+1) + ((k+1 : ℕ) : ℝ⟦X⟧) * ((a - b) * a ^ k) - a ^ (k+1)) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    have : b ^ (k+1+1) + ((k+1+1 : ℕ) : ℝ⟦X⟧) * ((a - b) * a ^ (k+1)) - a ^ (k+1+1) =
      a * (b ^ (k+1) + ((k+1 : ℕ) : ℝ⟦X⟧) * ((a - b) * a ^ k) - a ^ (k+1)) + (a - b) * (a^(k+1) - b^(k+1)) := by
      push_cast; ring
    rw [this]; exact (ha.mul ih).add (hab.mul (pow_mono ha hb hab _))

lemma low2 {b c : ℝ⟦X⟧} (hb : Nn b) (hc : Nn c) (k : ℕ) :
    Nn ((b+c)^(k+1) - b^(k+1) - ((k+1:ℕ) : ℝ⟦X⟧) * (c * b^k)) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    have : (b+c)^(k+1+1) - b^(k+1+1) - ((k+1+1:ℕ) : ℝ⟦X⟧) * (c * b^(k+1)) =
      (b+c) * ((b+c)^(k+1) - b^(k+1) - ((k+1:ℕ) : ℝ⟦X⟧) * (c * b^k)) + ((k+1:ℕ) : ℝ⟦X⟧) * (c^2 * b^k) := by
      push_cast; ring
    rw [this]; exact ((hb.add hc).mul ih).add ((Nn.nat _).mul ((hc.pow 2).mul (hb.pow k)))

lemma chernoff0 {f : ℝ⟦X⟧} (hf : Nn f) {x S : ℝ} (hx : 0 < x)
    (hS : ∀ n, ∑ a ∈ range (n+1), coeff a f * x^a ≤ S) (k n : ℕ) : coeff n (f^k) * x^n ≤ S^k := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun a _ => mul_nonneg (hf a) (by positivity)).trans (hS 0)
  induction k generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]; split_ifs with h
    · simp [h]
    · simp
  | succ k ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul, pow_succ']
    calc _ ≤ ∑ a ∈ range (n+1), coeff a f * x^a * S^k := by
            apply Finset.sum_le_sum
            intro a ha
            rw [mem_range] at ha
            have e : x^n = x^a * x^(n-a) := by rw [← pow_add]; congr 1; omega
            rw [e]
            have := mul_le_mul_of_nonneg_left (ih (n-a)) (mul_nonneg (hf a) (pow_pos hx a).le)
            simp only
            linarith
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hS n) (by positivity)

lemma geo_bd (p : ℕ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : ∃ K : ℝ, 0 < K ∧ ∀ s : Finset ℕ, ∑ m ∈ s, (m:ℝ)^p * r^m ≤ K := by
  have hs : Summable (fun m : ℕ => (m:ℝ)^p * r^m) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by rw [Real.norm_of_nonneg h0]; exact h1)
  refine ⟨∑' m : ℕ, (m:ℝ)^p * r^m + 1, ?_, fun s => ?_⟩
  · have : 0 ≤ ∑' m : ℕ, (m:ℝ)^p * r^m := tsum_nonneg (fun m => by positivity)
    linarith
  · have := hs.sum_le_tsum s (fun m _ => by positivity); linarith

lemma fact_le (m : ℕ) (hm : 1 ≤ m) : (m.factorial : ℝ) ≤ Real.exp 1 * m * (m / Real.exp 1)^m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have he := Real.exp_pos 1
    rw [Nat.factorial_succ]
    push_cast
    have h1 : Real.exp 1 ≤ (1 + 1/(m:ℝ))^(m+1) := by
      have : 1 / ((m:ℝ)+1) ≤ Real.log (1 + 1/m) := by
        have := Real.one_sub_inv_le_log_of_pos (by positivity : (0:ℝ) < 1 + 1/m)
        have e : 1 - (1 + 1/(m:ℝ))⁻¹ = 1 / ((m:ℝ)+1) := by field_simp; ring
        linarith
      have h2 : 1 ≤ ((m:ℝ)+1) * Real.log (1 + 1/m) := by
        have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ m+1)
        rwa [mul_one_div_cancel (by positivity)] at this
      calc Real.exp 1 ≤ Real.exp (((m:ℝ)+1) * Real.log (1 + 1/m)) := Real.exp_le_exp.mpr h2
        _ = _ := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]
          exact_mod_cast Real.rpow_natCast _ _
    have h3 : Real.exp 1 * (m:ℝ)^(m+1) ≤ ((m:ℝ)+1)^(m+1) := by
      have : (1 + 1/(m:ℝ))^(m+1) * (m:ℝ)^(m+1) = ((m:ℝ)+1)^(m+1) := by
        rw [← mul_pow]; congr 1; field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ((m:ℝ)+1) * m.factorial ≤ (m+1) * (Real.exp 1 * m * (m / Real.exp 1)^m) := by gcongr
      _ = (m+1) * (Real.exp 1 * (m:ℝ)^(m+1)) / Real.exp 1 ^ m := by rw [div_pow, pow_succ]; field_simp
      _ ≤ (m+1) * ((m:ℝ)+1)^(m+1) / Real.exp 1 ^ m := by gcongr
      _ = _ := by rw [div_pow, pow_succ (Real.exp 1)]; field_simp

lemma fact_ge (m : ℕ) : (m:ℝ)^m ≤ Real.exp 1 ^ m * m.factorial := by
  have := Real.pow_div_factorial_le_exp (m:ℝ) (by positivity) m
  rw [div_le_iff₀ (by positivity)] at this
  rwa [← Real.exp_nat_mul, mul_one]

lemma e_lt : Real.exp 1 < 2.7183 := by have := Real.exp_one_lt_d9; linarith
lemma e_gt : 2.718 < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith

/-- power bound -/
lemma one_add_pow_le (c : ℝ) (hc : 0 < c) (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ 2 * N) :
    (1 + c / N)^k ≤ Real.exp (2 * c) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  calc (1 + c / N)^k ≤ (Real.exp (c/N))^k := by
        gcongr; have := Real.add_one_le_exp (c/(N:ℝ)); linarith
    _ = Real.exp (k * (c / N)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : (k:ℝ) ≤ 2 * N := by exact_mod_cast hk
        rw [← mul_div_assoc, div_le_iff₀ hN0]
        nlinarith

lemma two_pow_le_choose (p q : ℕ) (h : 2 * p ≤ q) : 2^p ≤ q.choose p := by
  have : 2^p ≤ p.centralBinom := by
    induction p with
    | zero => simp
    | succ p ih =>
      have h1 := Nat.succ_mul_centralBinom_succ p
      have h2 := ih (by omega)
      have : (p+1) * 2^(p+1) ≤ (p+1) * (p+1).centralBinom := by
        rw [h1, pow_succ]; nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
  exact this.trans (Nat.choose_le_choose p h)

lemma hs0 (L : ℝ) : HasSum (fun j : ℕ => L^j / (j.factorial : ℝ)) (Real.exp L) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp L

lemma hs1 (L : ℝ) : HasSum (fun j : ℕ => (j:ℝ) * (L^j / (j.factorial : ℝ))) (L * Real.exp L) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have e : (fun j : ℕ => ((j+1:ℕ):ℝ) * (L^(j+1) / ((j+1).factorial : ℝ))) = fun j : ℕ => L * (L^j / (j.factorial : ℝ)) := by
    funext j
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  rw [e]; exact (hs0 L).mul_left L

lemma hs2 (L : ℝ) : HasSum (fun j : ℕ => (j:ℝ) * (j-1) * (L^j / (j.factorial : ℝ))) (L^2 * Real.exp L) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have e : (fun j : ℕ => ((j+1:ℕ):ℝ) * (((j+1:ℕ):ℝ) - 1) * (L^(j+1) / ((j+1).factorial : ℝ))) = fun j : ℕ => L * ((j:ℝ) * (L^j / (j.factorial : ℝ))) := by
    funext j
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  rw [e, show L^2 * Real.exp L = L * (L * Real.exp L) by ring]; exact (hs1 L).mul_left L

/-- limiting weights with first correction -/
noncomputable def aa (L α : ℝ) (n j : ℕ) : ℝ :=
  L^j / (j.factorial : ℝ) * (1 + (-(j:ℝ) * (j - α) + 2/7 * (j * (j-1))) / n)
end OMA.A361551.PSL
end SecP

section SecC
open Finset PowerSeries
namespace OMA.A361551.PSL

/-- the recurrence satisfied by the sequence -/
structure Seq (φ : ℕ → ℝ) : Prop where
  h0 : φ 0 = 1
  hr : ∀ m, 1 ≤ m → φ m = ∑ k ∈ Icc 1 m, ((4*m+k).choose k : ℝ) * coeff (m-k) ((mk φ)^k)

/-- comparison sequence -/
noncomputable def uu (m : ℕ) : ℝ := if m = 0 then 1 else 2/5 * (m.factorial : ℝ) * 13^m

lemma uu_pos (m : ℕ) : 0 < uu m := by rw [uu]; split_ifs <;> positivity
lemma uu_zero : uu 0 = 1 := by simp [uu]
lemma uu_ne (m : ℕ) (h : m ≠ 0) : uu m = 2/5 * (m.factorial : ℝ) * 13^m := by simp [uu, h]

lemma fact_mul_le (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (i.factorial : ℝ) * (j.factorial : ℝ) ≤ ((i+j-1).factorial : ℝ) := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i-1, by omega⟩
  have h1 : (p+1).factorial * j.factorial ≤ (p+j).factorial := by
    induction p with
    | zero => simp
    | succ p ih =>
      have := ih (by omega)
      rw [Nat.factorial_succ (p+1), show p + 1 + j = (p + j) + 1 by omega, Nat.factorial_succ (p+j), mul_assoc]
      exact Nat.mul_le_mul (by omega) this
  rw [show p + 1 + j - 1 = p + j by omega]
  exact_mod_cast h1

lemma uu_conv (n : ℕ) : ∑ i ∈ range (n+1), uu i * uu (n-i) ≤ 12/5 * uu n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [uu_zero]; norm_num
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, Nat.sub_self, Nat.sub_zero, uu_zero]
  have hF : 0 < (n.factorial : ℝ) := by positivity
  have : ∑ i ∈ Ico (0+1) n, uu i * uu (n-i) ≤ 2/5 * uu n := by
    calc _ ≤ ∑ i ∈ Ico (0+1) n, 4/25 * 13^n * ((n-1).factorial : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [mem_Ico] at hi
          rw [uu_ne i (by omega), uu_ne (n-i) (by omega)]
          have h := fact_mul_le i (n-i) (by omega) (by omega)
          rw [show i + (n-i) - 1 = n - 1 by omega] at h
          have e : (13:ℝ)^n = 13^i * 13^(n-i) := by rw [← pow_add]; congr 1; omega
          rw [e]
          have : 0 ≤ 4/25 * ((13:ℝ)^i * 13^(n-i)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h this]
      _ ≤ _ := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, uu_ne n (by omega)]
          have e : (n.factorial : ℝ) = n * ((n-1).factorial : ℝ) := by
            exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
          rw [e]
          have : ((n - (0+1) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
          have hp : 0 ≤ 4/25 * (13:ℝ)^n * ((n-1).factorial : ℝ) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this hp]
  linarith

lemma pow_coeff_le {φ : ℕ → ℝ} (N : ℕ) (hp : ∀ m, m ≤ N → 0 ≤ φ m) (hle : ∀ m, m ≤ N → φ m ≤ uu m) (k : ℕ) :
    ∀ n, n ≤ N → 0 ≤ coeff n ((mk φ)^(k+1)) ∧ coeff n ((mk φ)^(k+1)) ≤ (12/5)^k * uu n := by
  induction k with
  | zero => intro n hn; simp only [zero_add, pow_one, coeff_mk, pow_zero, one_mul]; exact ⟨hp n hn, hle n hn⟩
  | succ k ih =>
    intro n hn
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    constructor
    · apply Finset.sum_nonneg
      intro i hi
      rw [mem_range] at hi
      simp only [coeff_mk]
      exact mul_nonneg (hp i (by omega)) (ih (n-i) (by omega)).1
    · calc _ ≤ ∑ i ∈ range (n+1), (12/5)^k * (uu i * uu (n-i)) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [mem_range] at hi
            simp only [coeff_mk]
            have h1 := ih (n-i) (by omega)
            calc φ i * coeff (n-i) ((mk φ)^(k+1)) ≤ uu i * ((12/5)^k * uu (n-i)) := by
                  apply mul_le_mul (hle i (by omega)) h1.2 h1.1 (uu_pos i).le
              _ = _ := by ring
        _ ≤ _ := by
            rw [← Finset.mul_sum, pow_succ, mul_assoc]
            exact mul_le_mul_of_nonneg_left (uu_conv n) (by positivity)

/-- summands of the comparison -/
noncomputable def ss (m k : ℕ) : ℝ := ((4*m+k).choose k : ℝ) * ((12/5)^(k-1) * (2/5 * ((m-k).factorial : ℝ) * 13^(m-k)))

lemma ss_nn (m k : ℕ) : 0 ≤ ss m k := by rw [ss]; positivity

lemma ss_succ (m k : ℕ) (hk : 1 ≤ k) (hkm : k + 1 ≤ m) :
    ss m (k+1) * (65 * ((k:ℝ)+1) * ((m:ℝ)-k)) = ss m k * (12 * (4*m+k+1)) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = k + p + 1 := ⟨m-k-1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k-1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (4*(q+1+p+1)+(q+1)) (q+1)
  have h' : ((4*((q:ℝ)+1+p+1)+(q+1)) + 1) * ((4*(q+1+p+1)+(q+1)).choose (q+1) : ℝ) = ((4*(q+1+p+1)+(q+1+1)).choose (q+1+1) : ℝ) * (q+1+1) := by
    exact_mod_cast h
  simp only [ss]
  rw [show q + 1 + p + 1 - (q+1+1) = p by omega, show q + 1 + p + 1 - (q+1) = p + 1 by omega, Nat.factorial_succ,
    show q + 1 + 1 - 1 = q + 1 by omega, show q + 1 - 1 = q by omega]
  push_cast
  rw [pow_succ (12/5:ℝ) q, pow_succ (13:ℝ) p]
  linear_combination (-(12 * (12/5)^q * (2/5) * ((p:ℝ)+1) * p.factorial * 13^p * 13)) * h'

lemma ss_sum (m : ℕ) (hm : 3 ≤ m) (p : ℕ) : ∀ k, 1 ≤ k → k + p = m → ∑ i ∈ Icc k m, ss m i ≤ 284/100 * ss m k := by
  induction p with
  | zero => intro k _ h; subst h; have := ss_nn k k; simp; linarith
  | succ p ih =>
    intro k hk h
    have h1 := ih (k+1) (by omega) (by omega)
    have e : Icc k m = insert k (Icc (k+1) m) := by ext x; simp; omega
    rw [e, Finset.sum_insert (by simp)]
    have h2 := ss_succ m k hk (by omega)
    have hn := ss_nn m k
    have hn' := ss_nn m (k+1)
    have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have : k + 1 = m := by omega
      subst this
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      push_cast at h2
      have : ss (k+1) (k+1) ≤ ss (k+1) k := by
        by_contra hc
        push Not at hc
        have : ss (k+1) k * (65 * ((k:ℝ)+1) * ((k:ℝ)+1-k)) < ss (k+1) (k+1) * (65 * ((k:ℝ)+1) * ((k:ℝ)+1-k)) := by
          apply mul_lt_mul_of_pos_right hc; nlinarith
        nlinarith
      linarith
    · have hkm : (k:ℝ) + 2 ≤ m := by exact_mod_cast (by omega : k + 2 ≤ m)
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have key : 12 * (4*(m:ℝ)+k+1) ≤ 647/1000 * (65 * ((k:ℝ)+1) * ((m:ℝ)-k)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hkm)]
      have hpos : 0 < 65 * ((k:ℝ)+1) * ((m:ℝ)-k) := by
        have : 0 < (m:ℝ) - k := by linarith
        positivity
      have : ss m (k+1) ≤ 647/1000 * ss m k := by
        have h3 := mul_le_mul_of_nonneg_left key hn
        rw [← h2] at h3
        have : ss m (k+1) * (65 * ((k:ℝ)+1) * ((m:ℝ)-k)) ≤ (647/1000 * ss m k) * (65 * ((k:ℝ)+1) * ((m:ℝ)-k)) := by linarith
        exact le_of_mul_le_mul_right this hpos
      linarith

variable {φ : ℕ → ℝ}

lemma phi1 (h : Seq φ) : φ 1 = 5 := by
  rw [h.hr 1 le_rfl]; simp [h.h0]

lemma phi2 (h : Seq φ) : φ 2 = 90 := by
  rw [h.hr 2 (by norm_num), show Icc 1 2 = {1, 2} by rfl, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [h.h0, phi1 h, Nat.choose]; norm_num

lemma crude (h : Seq φ) : ∀ n, 0 < φ n ∧ φ n ≤ uu n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h.h0, uu_zero]; norm_num
    have hc := fun k => pow_coeff_le (φ := φ) (n-1) (fun m hm => (ih m (by omega)).1.le) (fun m hm => (ih m (by omega)).2) k
    have hpos : ∀ k, 1 ≤ k → 0 ≤ coeff (n-k) ((mk φ)^k) := by
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      exact (hc j _ (by omega)).1
    constructor
    · rw [h.hr n hn]
      have hmem : 1 ∈ Icc 1 n := by simp; omega
      have := Finset.single_le_sum (f := fun k => ((4*n+k).choose k : ℝ) * coeff (n-k) ((mk φ)^k)) (s := Icc 1 n)
        (fun k hk => mul_nonneg (by positivity) (hpos k (by simp at hk; omega))) hmem
      refine lt_of_lt_of_le ?_ this
      simp only [pow_one, coeff_mk]
      have := (ih (n-1) (by omega)).1
      have h2 : 0 < (4*n+1).choose 1 := by simp
      positivity
    · rcases Nat.lt_or_ge n 3 with h3 | h3
      · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
        · rw [phi1 h, uu_ne _ (by norm_num)]; norm_num
        · rw [phi2 h, uu_ne _ (by norm_num)]; norm_num [Nat.factorial]
      · have hs : φ n ≤ ∑ k ∈ Icc 1 n, ss n k := by
          rw [h.hr n hn]
          apply Finset.sum_le_sum
          intro k hk
          rw [mem_Icc] at hk
          rw [ss]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases Nat.lt_or_ge k n with hkn | hkn
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
            have := (hc j (n-(j+1)) (by omega)).2
            rw [uu_ne _ (by omega)] at this
            exact this
          · obtain rfl : k = n := by omega
            have : (1:ℝ) ≤ (12/5)^(k-1) * (2/5) := by
              calc (1:ℝ) ≤ (12/5)^2 * (2/5) := by norm_num
                _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
            simp [h.h0]; linarith
        have h1 := ss_sum n h3 (n-1) 1 le_rfl (by omega)
        refine hs.trans (h1.trans ?_)
        rw [ss, uu_ne n (by omega)]
        have e : (n.factorial : ℝ) = n * ((n-1).factorial : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
        have e2 : (13:ℝ)^n = 13 * 13^(n-1) := by rw [← pow_succ']; congr 1; omega
        rw [e, e2, Nat.choose_one_right]
        have hn' : (3:ℝ) ≤ n := by exact_mod_cast h3
        have hp : 0 ≤ ((n-1).factorial : ℝ) * 13^(n-1) := by positivity
        push_cast
        nlinarith [mul_nonneg hp (by linarith : 0 ≤ (n:ℝ) - 3)]

lemma phi_nn (h : Seq φ) : Nn (mk φ) := fun n => by rw [coeff_mk]; exact (crude h n).1.le

lemma phi_pow_le (h : Seq φ) (k n : ℕ) : coeff n ((mk φ)^(k+1)) ≤ (12/5)^k * uu n :=
  (pow_coeff_le n (fun m _ => (crude h m).1.le) (fun m _ => (crude h m).2) k n le_rfl).2

end OMA.A361551.PSL
end SecC

section SecD
open Finset PowerSeries
namespace OMA.A361551.PSL

structure Par (w α : ℝ) : Prop where
  hw1 : 1/2 < w
  hw2 : w < 57/100
  hew : w * Real.exp w = 1
  ha1 : 0 < α
  ha2 : α ≤ 2
  hα : α = (15*w^2+12*w+2)/(8*(1+w))

/-- normalising sequence -/
noncomputable def sg (w α : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (((i:ℝ) + 1 + α) * (4/w))

variable {w α : ℝ}

lemma par_w (hp : Par w α) : 0 < w := by have := hp.hw1; linarith

lemma sg_succ (n : ℕ) : sg w α (n+1) = sg w α n * (((n:ℝ)+1+α) * (4/w)) := by
  rw [sg, sg, Finset.prod_range_succ]

lemma sg_pos (h : Par w α) (n : ℕ) : 0 < sg w α n := by
  apply Finset.prod_pos
  intro i _
  have := par_w h; have := h.ha1; positivity

lemma sg_ge (h : Par w α) (p j : ℕ) : sg w α p * ((p+j).factorial : ℝ) ≤ sg w α (p+j) * (w/4)^j * (p.factorial : ℝ) := by
  have hw := par_w h
  have ha := h.ha1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, sg_succ, Nat.factorial_succ, pow_succ]
    push_cast
    have e : sg w α (p+j) * (((p:ℝ)+j+1+α) * (4/w)) * ((w/4)^j * (w/4)) * (p.factorial:ℝ)
      = (sg w α (p+j) * (w/4)^j * (p.factorial : ℝ)) * ((p:ℝ)+j+1+α) := by field_simp
    rw [e]
    have hs := sg_pos h (p+j)
    have h0 : 0 ≤ sg w α (p+j) * (w/4)^j * (p.factorial : ℝ) := by positivity
    have h1 : (p:ℝ)+j+1 ≤ (p:ℝ)+j+1+α := by linarith
    calc _ = (sg w α p * ((p+j).factorial : ℝ)) * ((p:ℝ)+j+1) := by ring
      _ ≤ (sg w α (p+j) * (w/4)^j * (p.factorial : ℝ)) * ((p:ℝ)+j+1) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0

/-- ratio product -/
noncomputable def QQ (α : ℝ) (n t : ℕ) : ℝ := ∏ i ∈ range t, (((n:ℝ) + (i+1)/4) / (n - i + α))

lemma sg_quot (h : Par w α) (n j : ℕ) (hj : j ≤ n) :
    sg w α (n-j) / sg w α n = (w/4)^j * ∏ i ∈ range j, (1 / ((n:ℝ) - i + α)) := by
  have hw := par_w h
  have ha := h.ha1
  induction j with
  | zero => simp [(sg_pos h n).ne']
  | succ j ih =>
    have := ih (by omega)
    rw [Finset.prod_range_succ, pow_succ]
    have hs : sg w α (n-j) = sg w α (n-(j+1)) * (((n:ℝ) - j + α) * (4/w)) := by
      rw [show n - j = (n-(j+1)) + 1 by omega, sg_succ, Nat.cast_sub hj]; push_cast; ring
    have hpos : 0 < (n:ℝ) - j + α := by
      have : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
      linarith
    have e : sg w α (n-(j+1)) = sg w α (n-j) * ((w/4) * (1 / ((n:ℝ) - j + α))) := by
      rw [hs]; field_simp
    rw [e, mul_div_right_comm, this]; ring

lemma choose_prod (n j : ℕ) : ((4*n+j).choose j : ℝ) * (j.factorial : ℝ) = 4^j * ∏ i ∈ range j, ((n:ℝ) + (i+1)/4) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.add_one_mul_choose_eq (4*n+j) j
    have h' : (4*(n:ℝ)+j + 1) * ((4*n+j).choose j : ℝ) = ((4*n+(j+1)).choose (j+1) : ℝ) * (j+1) := by exact_mod_cast h
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    calc _ = (((4*n+(j+1)).choose (j+1) : ℝ) * (j+1)) * j.factorial := by ring
      _ = (4*(n:ℝ)+j+1) * (((4*n+j).choose j : ℝ) * j.factorial) := by rw [← h']; ring
      _ = _ := by rw [ih]; ring

lemma term1 (h : Par w α) (n s : ℕ) (hs : s + 1 ≤ n) :
    ((s:ℝ)+1) * ((4*n+(s+1)).choose (s+1) : ℝ) * (sg w α (n-(s+1)) / sg w α n) = w * (w^s / (s.factorial : ℝ)) * QQ α n (s+1) := by
  have hc := choose_prod n (s+1)
  rw [sg_quot h n (s+1) hs, QQ]
  have e : ∏ i ∈ range (s+1), (((n:ℝ) + (i+1)/4) / (n - i + α)) =
    (∏ i ∈ range (s+1), ((n:ℝ) + (i+1)/4)) * ∏ i ∈ range (s+1), (1 / ((n:ℝ) - i + α)) := by
    rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _; ring
  rw [e]
  set R := ∏ i ∈ range (s+1), (1 / ((n:ℝ) - i + α))
  set P := ∏ i ∈ range (s+1), ((n:ℝ) + (i+1)/4)
  rw [Nat.factorial_succ] at hc
  push_cast at hc
  have hF : 0 < (s.factorial : ℝ) := by positivity
  have : ((s:ℝ)+1) * ((4*n+(s+1)).choose (s+1) : ℝ) = 4^(s+1) * P / s.factorial := by
    rw [eq_div_iff hF.ne']; linarith
  rw [this, div_pow]; field_simp; ring

lemma term2 (h : Par w α) (n s : ℕ) (hs : s + 1 ≤ n) :
    5 * (s:ℝ) * ((s:ℝ)-1) * ((4*n+s).choose s : ℝ) * (sg w α (n-(s+1)) / sg w α n)
      = w * (w^s / (s.factorial : ℝ)) * (5/4 * s * (s-1) * (QQ α n s / (n - s + α))) := by
  have hc := choose_prod n s
  rw [sg_quot h n (s+1) hs, QQ]
  have e : ∏ i ∈ range s, (((n:ℝ) + (i+1)/4) / (n - i + α)) =
    (∏ i ∈ range s, ((n:ℝ) + (i+1)/4)) * ∏ i ∈ range s, (1 / ((n:ℝ) - i + α)) := by
    rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _; ring
  rw [e, Finset.prod_range_succ]
  set R := ∏ i ∈ range s, (1 / ((n:ℝ) - i + α))
  set P := ∏ i ∈ range s, ((n:ℝ) + (i+1)/4)
  have hF : 0 < (s.factorial : ℝ) := by positivity
  have : ((4*n+s).choose s : ℝ) = 4^s * P / s.factorial := by
    rw [eq_div_iff hF.ne']; linarith
  rw [this, div_pow]; field_simp; ring

lemma prod_est (ε : ℕ → ℝ) (t : ℕ) :
    |∏ i ∈ range t, (1 + ε i)| ≤ Real.exp (∑ i ∈ range t, |ε i|) ∧
    |∏ i ∈ range t, (1 + ε i) - 1| ≤ (∑ i ∈ range t, |ε i|) * Real.exp (∑ i ∈ range t, |ε i|) ∧
    |∏ i ∈ range t, (1 + ε i) - 1 - ∑ i ∈ range t, ε i| ≤ (∑ i ∈ range t, |ε i|)^2 * Real.exp (∑ i ∈ range t, |ε i|) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    set P := ∏ i ∈ range t, (1 + ε i)
    set S := ∑ i ∈ range t, |ε i|
    set D := ∑ i ∈ range t, ε i
    set x := ε t
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hx := abs_nonneg x
    have he : Real.exp (S + |x|) = Real.exp S * Real.exp |x| := Real.exp_add _ _
    have hE := Real.exp_pos S
    have hx1 : 1 + |x| ≤ Real.exp |x| := by have := Real.add_one_le_exp |x|; linarith
    have hx0 : 1 ≤ Real.exp |x| := by linarith
    have hS1 : Real.exp S ≤ Real.exp (S + |x|) := by rw [he]; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, he]
      apply mul_le_mul h1 _ (abs_nonneg _) hE.le
      calc |1 + x| ≤ |1| + |x| := abs_add_le _ _
        _ ≤ _ := by rw [abs_one]; exact hx1
    · calc |P * (1+x) - 1| = |(P - 1) + x * P| := by congr 1; ring
        _ ≤ |P - 1| + |x| * |P| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ S * Real.exp S + |x| * Real.exp S := by gcongr
        _ = (S + |x|) * Real.exp S := by ring
        _ ≤ _ := by gcongr
    · calc |P * (1+x) - 1 - (D + x)| = |(P - 1 - D) + x * (P - 1)| := by congr 1; ring
        _ ≤ |P - 1 - D| + |x| * |P - 1| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ S^2 * Real.exp S + |x| * (S * Real.exp S) := by gcongr
        _ = (S^2 + |x| * S) * Real.exp S := by ring
        _ ≤ (S + |x|)^2 * Real.exp S := by gcongr; nlinarith
        _ ≤ _ := by gcongr

lemma sum_c (α : ℝ) (t : ℕ) : ∑ i ∈ range t, ((5*(i:ℝ)+1)/4 - α) = t * ((5*t-3)/8 - α) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_4 (t : ℕ) : ∑ i ∈ range t, (4*((i:ℝ)+1)) ≤ 4 * t^2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ]; push_cast; nlinarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]

lemma QQ_est (ha1 : 0 < α) (ha2 : α ≤ 2) (n t : ℕ) (hn : 1 ≤ n) (ht : 2 * t ≤ n) :
    |QQ α n t - 1| ≤ 4 * (t:ℝ)^2 * Real.exp (2*t) / n ∧
    |QQ α n t - 1 - t * ((5*t-3)/8 - α) / n| ≤ 32 * (t:ℝ)^4 * Real.exp (2*t) / (n:ℝ)^2 ∧
    |QQ α n t| ≤ Real.exp (2*t) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set ε : ℕ → ℝ := fun i => ((5*(i:ℝ)+1)/4 - α) / (n - i + α) with hε
  have hit : ∀ i ∈ range t, (n:ℝ)/2 ≤ n - i + α ∧ (0:ℝ) ≤ i := by
    intro i hi
    rw [mem_range] at hi
    have : 2 * (i:ℝ) ≤ n := by exact_mod_cast (by omega : 2 * i ≤ n)
    exact ⟨by linarith, by positivity⟩
  have hQ : QQ α n t = ∏ i ∈ range t, (1 + ε i) := by
    rw [QQ]; apply Finset.prod_congr rfl
    intro i hi
    have := (hit i hi).1
    have : 0 < (n:ℝ) - i + α := by linarith
    simp only [hε]; field_simp; ring
  have hc : ∀ i ∈ range t, |(5*(i:ℝ)+1)/4 - α| ≤ 2 * ((i:ℝ)+1) := by
    intro i hi; have := (hit i hi).2; rw [abs_le]; constructor <;> linarith
  have hεb : ∀ i ∈ range t, |ε i| ≤ 4*((i:ℝ)+1) / n := by
    intro i hi
    have h1 := (hit i hi).1
    simp only [hε]
    rw [abs_div, abs_of_pos (by linarith : 0 < (n:ℝ) - i + α), div_le_div_iff₀ (by linarith) hn0]
    have := hc i hi
    have h0 := (hit i hi).2
    nlinarith [mul_le_mul_of_nonneg_right this hn0.le]
  have hS : ∑ i ∈ range t, |ε i| ≤ 4 * (t:ℝ)^2 / n := by
    calc _ ≤ ∑ i ∈ range t, 4*((i:ℝ)+1) / n := Finset.sum_le_sum hεb
      _ ≤ _ := by rw [← Finset.sum_div]; gcongr; exact sum_4 t
  have hS0 : 0 ≤ ∑ i ∈ range t, |ε i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have htn : 2 * (t:ℝ) ≤ n := by exact_mod_cast ht
  have hS2 : ∑ i ∈ range t, |ε i| ≤ 2 * t := by
    refine hS.trans ?_
    rw [div_le_iff₀ hn0]; nlinarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  have hE := Real.exp_le_exp.mpr hS2
  obtain ⟨p1, p2, p3⟩ := prod_est ε t
  rw [hQ]
  refine ⟨?_, ?_, p1.trans hE⟩
  · refine p2.trans ?_
    calc _ ≤ (4 * (t:ℝ)^2 / n) * Real.exp (2*t) := by gcongr
      _ = _ := by ring
  · have hd : |∑ i ∈ range t, ε i - t * ((5*t-3)/8 - α) / n| ≤ 16 * (t:ℝ)^4 * Real.exp (2*t) / (n:ℝ)^2 := by
      rw [← sum_c, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i ∈ range t, 16 * (t:ℝ)^2 / (n:ℝ)^2 := by
            apply Finset.sum_le_sum
            intro i hi
            have h1 := (hit i hi).1
            have h0 := (hit i hi).2
            have hpos : 0 < (n:ℝ) - i + α := by linarith
            have e : ε i - ((5*(i:ℝ)+1)/4 - α) / n = ((5*(i:ℝ)+1)/4 - α) * (i - α) / (n * (n - i + α)) := by
              simp only [hε]; field_simp; ring
            rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ) * (n - i + α)), div_le_div_iff₀ (by positivity) (by positivity)]
            have hit1 : (i:ℝ) + 1 ≤ t := by rw [mem_range] at hi; exact_mod_cast hi
            have a1 : |(i:ℝ) - α| ≤ 2 * (i+1) := by rw [abs_le]; constructor <;> linarith
            have a2 := hc i hi
            calc |(5*(i:ℝ)+1)/4 - α| * |(i:ℝ) - α| * (n:ℝ)^2 ≤ (2 * t) * (2 * t) * (n:ℝ)^2 := by
                  gcongr
                  · linarith
                  · linarith
              _ = 8 * (t:ℝ)^2 * (n * (n/2)) := by ring
              _ ≤ 16 * (t:ℝ)^2 * (n * (n - i + α)) := by gcongr; norm_num
        _ = 16 * (t:ℝ)^3 * 1 / (n:ℝ)^2 := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ _ := by
            have h1 : (1:ℝ) ≤ Real.exp (2*t) := Real.one_le_exp (by positivity)
            have h2 : (t:ℝ)^3 ≤ (t:ℝ)^4 := by
              rcases Nat.eq_zero_or_pos t with rfl | h
              · simp
              · exact pow_le_pow_right₀ (by exact_mod_cast h) (by norm_num)
            gcongr
    calc _ = |(∏ i ∈ range t, (1 + ε i) - 1 - ∑ i ∈ range t, ε i) + (∑ i ∈ range t, ε i - t * ((5*t-3)/8 - α) / n)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (4 * (t:ℝ)^2 / n)^2 * Real.exp (2*t) + 16 * (t:ℝ)^4 * Real.exp (2*t) / (n:ℝ)^2 := by
          refine add_le_add (p3.trans ?_) hd
          gcongr
      _ = _ := by ring

end OMA.A361551.PSL
end SecD

section SecE
open Finset PowerSeries
namespace OMA.A361551.PSL
variable {w α : ℝ}

noncomputable def GG (w α : ℝ) (n s : ℕ) : ℝ :=
  w * (w^s / (s.factorial : ℝ)) * (QQ α n (s+1) + 5/4 * s * (s-1) * (QQ α n s / (n - s + α)))

noncomputable def cs (α : ℝ) (s : ℕ) : ℝ := ((s:ℝ)+1) * ((5*s+2)/8 - α) + 5/4 * s * (s-1)

noncomputable def vv (w : ℝ) (s : ℕ) : ℝ := 50 * Real.exp 2 * ((16 * Real.exp 2 * w)^s / (s.factorial : ℝ))

lemma vv_nn (h : Par w α) (s : ℕ) : 0 ≤ vv w s := by have := par_w h; rw [vv]; positivity

lemma vv_ge (h : Par w α) (s : ℕ) :
    w * (w^s / (s.factorial : ℝ)) * (50 * ((s:ℝ)+1)^4 * Real.exp (2 * ((s:ℝ)+1))) ≤ vv w s := by
  have hw := par_w h
  have h1 : ((s:ℝ)+1)^4 ≤ 16^s := by
    have : s + 1 ≤ 2^s := Nat.lt_two_pow_self
    have : ((s:ℝ)+1) ≤ 2^s := by exact_mod_cast this
    calc ((s:ℝ)+1)^4 ≤ (2^s)^4 := by gcongr
      _ = 16^s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : Real.exp (2 * ((s:ℝ)+1)) = Real.exp 2 * Real.exp 2 ^ s := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [h2, vv]
  have hw1 : w ≤ 1 := by have := h.hw2; linarith
  calc _ ≤ 1 * (w^s / (s.factorial : ℝ)) * (50 * 16^s * (Real.exp 2 * Real.exp 2 ^ s)) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

lemma GG_est (h : Par w α) (n s : ℕ) (hs : 2 * (s+1) ≤ n) :
    |GG w α n s - w * (w^s / (s.factorial : ℝ)) * (1 + cs α s / n)| ≤ vv w s / (n:ℝ)^2 := by
  have hw := par_w h
  have ha1 := h.ha1
  have ha2 := h.ha2
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨-, e1, -⟩ := QQ_est ha1 ha2 n (s+1) (by omega) hs
  obtain ⟨e2, -, -⟩ := QQ_est ha1 ha2 n s (by omega) (by omega)
  have hsn : 2 * ((s:ℝ)+1) ≤ n := by exact_mod_cast hs
  have hs0 : (0:ℝ) ≤ s := by positivity
  have hd : (n:ℝ)/2 ≤ n - s + α := by linarith
  have hd0 : 0 < (n:ℝ) - s + α := by linarith
  set E := Real.exp (2 * ((s:ℝ)+1)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE2 : Real.exp (2 * (s:ℝ)) ≤ E := Real.exp_le_exp.mpr (by linarith)
  have e3 : |QQ α n s / (n - s + α) - 1/n| ≤ (8 * ((s:ℝ)+1)^2 * E + 4 * (s+1)) / (n:ℝ)^2 := by
    have e : QQ α n s / (n - s + α) - 1/n = (QQ α n s - 1) / (n - s + α) + (s - α) / (n * (n - s + α)) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hd0, abs_of_pos (by positivity : 0 < (n:ℝ) * (n - s + α)), add_div]
    have a1 : |(s:ℝ) - α| ≤ 2 * (s+1) := by rw [abs_le]; constructor <;> linarith
    apply add_le_add
    · calc _ ≤ (4 * ((s:ℝ)+1)^2 * E / n) / (n/2) := by
            gcongr
            refine e2.trans ?_
            gcongr; linarith
        _ = _ := by field_simp; ring
    · calc _ ≤ (2 * ((s:ℝ)+1)) / (n * (n/2)) := by gcongr
        _ = _ := by field_simp; ring
  push_cast at e1
  have key : |(QQ α n (s+1) + 5/4 * s * (s-1) * (QQ α n s / (n - s + α))) - (1 + cs α s / n)| ≤ 50 * ((s:ℝ)+1)^4 * E / (n:ℝ)^2 := by
    have e : (QQ α n (s+1) + 5/4 * s * (s-1) * (QQ α n s / (n - s + α))) - (1 + cs α s / n)
      = (QQ α n (s+1) - 1 - ((s:ℝ)+1) * ((5*((s:ℝ)+1)-3)/8 - α) / n) + 5/4 * s * (s-1) * (QQ α n s / (n - s + α) - 1/n) := by
      rw [cs]; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have a1 : |5/4 * (s:ℝ) * (s-1)| ≤ 5/4 * ((s:ℝ)+1)^2 := by rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ 32 * ((s:ℝ)+1)^4 * E / (n:ℝ)^2 + (5/4 * ((s:ℝ)+1)^2) * ((8 * ((s:ℝ)+1)^2 * E + 4 * (s+1)) / (n:ℝ)^2) := by gcongr
      _ = (42 * ((s:ℝ)+1)^4 * E + 5 * ((s:ℝ)+1)^3) / (n:ℝ)^2 := by ring
      _ ≤ _ := by
        have b1 : ((s:ℝ)+1)^3 ≤ ((s:ℝ)+1)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have b2 : ((s:ℝ)+1)^4 * 1 ≤ ((s:ℝ)+1)^4 * E := by gcongr
        gcongr
        nlinarith
  rw [GG, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < w * (w^s / (s.factorial : ℝ)))]
  calc _ ≤ w * (w^s / (s.factorial : ℝ)) * (50 * ((s:ℝ)+1)^4 * E / (n:ℝ)^2) := by gcongr
    _ = (w * (w^s / (s.factorial : ℝ)) * (50 * ((s:ℝ)+1)^4 * E)) / (n:ℝ)^2 := by ring
    _ ≤ _ := by gcongr; exact vv_ge h s

lemma cs_abs (h : Par w α) (s n : ℕ) (hn : 1 ≤ n) : |1 + cs α s / n| ≤ 5 * ((s:ℝ)+1)^2 := by
  have ha1 := h.ha1
  have ha2 := h.ha2
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : (0:ℝ) ≤ s := by positivity
  have h1 : |cs α s| ≤ 4 * ((s:ℝ)+1)^2 := by
    rw [cs, abs_le]; constructor <;> nlinarith
  calc _ ≤ |1| + |cs α s / n| := abs_add_le _ _
    _ ≤ 1 + 4 * ((s:ℝ)+1)^2 := by
        rw [abs_one, abs_div, abs_of_pos (by linarith : (0:ℝ) < n)]
        gcongr
        exact (div_le_self (abs_nonneg _) hn0).trans h1
    _ ≤ _ := by nlinarith

lemma tail_est (h : Par w α) (n s : ℕ) (hn : 1 ≤ n) (hs : n ≤ 2 * (s+1)) :
    |w * (w^s / (s.factorial : ℝ)) * (1 + cs α s / n)| ≤ vv w s / (n:ℝ)^2 := by
  have hw := par_w h
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsn : (n:ℝ) ≤ 2 * ((s:ℝ)+1) := by exact_mod_cast hs
  have hE1 : 1 ≤ Real.exp (2 * ((s:ℝ)+1)) := Real.one_le_exp (by positivity)
  rw [abs_mul, abs_of_pos (by positivity : 0 < w * (w^s / (s.factorial : ℝ))), le_div_iff₀ (by positivity)]
  calc _ ≤ w * (w^s / (s.factorial : ℝ)) * (5 * ((s:ℝ)+1)^2) * (2 * ((s:ℝ)+1))^2 := by
        gcongr; exact cs_abs h s n hn
    _ = w * (w^s / (s.factorial : ℝ)) * (20 * ((s:ℝ)+1)^4 * 1) := by ring
    _ ≤ w * (w^s / (s.factorial : ℝ)) * (50 * ((s:ℝ)+1)^4 * Real.exp (2 * ((s:ℝ)+1))) := by gcongr; norm_num
    _ ≤ _ := vv_ge h s

lemma hs_main (h : Par w α) (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun s : ℕ => w * (w^s / (s.factorial : ℝ)) * (1 + cs α s / n)) 1 := by
  have hw := par_w h
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have H := ((hs0 w).mul_left (w * (1 + (1/4 - α)/n))).add (((hs1 w).mul_left (w * (3/2 - α) / n)).add ((hs2 w).mul_left (w * (15/8) / n)))
  have hE : Real.exp w = 1 / w := by rw [eq_div_iff hw.ne', mul_comm]; exact h.hew
  have h2 : α * (8*(1+w)) = 15*w^2+12*w+2 := by
    have : 0 < 8*(1+w) := by linarith
    rw [h.hα]; field_simp
  have ev : w * (1 + (1/4 - α)/n) * Real.exp w + (w * (3/2 - α) / n * (w * Real.exp w) + w * (15/8) / n * (w^2 * Real.exp w)) = 1 := by
    rw [hE]; field_simp; linarith
  rw [ev] at H
  have hf : (fun s : ℕ => w * (w^s / (s.factorial : ℝ)) * (1 + cs α s / n)) =
      fun s : ℕ => w * (1 + (1/4 - α)/n) * (w^s / (s.factorial : ℝ)) + (w * (3/2 - α) / n * ((s:ℝ) * (w^s / (s.factorial : ℝ)))
        + w * (15/8) / n * ((s:ℝ) * (s-1) * (w^s / (s.factorial : ℝ)))) := by
    funext s; rw [cs]; field_simp; ring
  rw [hf]; exact H

noncomputable def WW (w α : ℝ) (n j : ℕ) : ℝ := if 1 ≤ j ∧ 2 * j ≤ n then GG w α n (j-1) else 0

lemma QQ_nn (h : Par w α) (n t : ℕ) (ht : t ≤ n + 1) : 0 ≤ QQ α n t := by
  apply Finset.prod_nonneg
  intro i hi
  rw [mem_range] at hi
  have : (i:ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
  have := h.ha1
  have : 0 ≤ (n:ℝ) - i + α := by linarith
  positivity

lemma GG_nn (h : Par w α) (n s : ℕ) (hs : 2 * (s+1) ≤ n) : 0 ≤ GG w α n s := by
  have hw := par_w h
  have h1 := QQ_nn h n (s+1) (by omega)
  have h2 := QQ_nn h n s (by omega)
  have : (s:ℝ) ≤ n := by exact_mod_cast (by omega : s ≤ n)
  have := h.ha1
  have : 0 ≤ (n:ℝ) - s + α := by linarith
  have h3 : 0 ≤ (s:ℝ) * (s - 1) := by
    rcases Nat.eq_zero_or_pos s with rfl | hp
    · simp
    · have : (1:ℝ) ≤ s := by exact_mod_cast hp
      exact mul_nonneg (by linarith) (by linarith)
  rw [GG]
  apply mul_nonneg (by positivity)
  apply add_nonneg h1
  rw [mul_assoc (5/4:ℝ)]
  positivity

lemma WW_nn (h : Par w α) (n j : ℕ) : 0 ≤ WW w α n j := by
  rw [WW]; split_ifs with hj
  · exact GG_nn h n _ (by omega)
  · exact le_rfl

lemma vv_summable (w : ℝ) : Summable (vv w) := (hs0 (16 * Real.exp 2 * w)).summable.mul_left _

lemma WW_sum (h : Par w α) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    |∑ j ∈ Icc 1 (n-1), WW w α n j - 1| ≤ C / (n:ℝ)^2 := by
  refine ⟨∑' s, vv w s + 1, ?_, fun n hn => ?_⟩
  · have : 0 ≤ ∑' s, vv w s := tsum_nonneg (vv_nn h)
    linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : ∑ j ∈ Icc 1 (n-1), WW w α n j = ∑ s ∈ range (n-1), WW w α n (s+1) := by
    rw [show Icc 1 (n-1) = Ico 1 n by ext x; simp; omega, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ => by rw [add_comm]
  have H1 : HasSum (fun s => WW w α n (s+1)) (∑ s ∈ range (n-1), WW w α n (s+1)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro s hs
    rw [mem_range] at hs
    rw [WW, if_neg (by omega)]
  have H2 := H1.sub (hs_main h n (by omega))
  have hb : ∀ s, |WW w α n (s+1) - w * (w^s / (s.factorial : ℝ)) * (1 + cs α s / n)| ≤ vv w s / (n:ℝ)^2 := by
    intro s
    rw [WW]
    split_ifs with hs
    · exact GG_est h n s (by omega)
    · rw [zero_sub, abs_neg]; exact tail_est h n s (by omega) (by omega)
  rw [e, ← H2.tsum_eq]
  have hsv := (vv_summable w).div_const ((n:ℝ)^2)
  have := tsum_of_norm_bounded (hsv.hasSum) (f := fun s => WW w α n (s+1) - w * (w^s / (s.factorial : ℝ)) * (1 + cs α s / n)) hb
  rw [Real.norm_eq_abs, tsum_div_const] at this
  refine this.trans ?_
  gcongr; linarith

lemma WW_dec (h : Par w α) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n j, 2 ≤ n → WW w α n j ≤ K / 2^j := by
  have hw := par_w h
  refine ⟨2 * (2 * (50 * Real.exp 2 * Real.exp (2 * (16 * Real.exp 2 * w)))), by positivity, fun n j hn => ?_⟩
  rw [WW]
  split_ifs with hj
  · obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j-1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hn0 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have e1 := (abs_le.mp (GG_est h n s (by omega))).2
    have e2 : w * (w^s / (s.factorial : ℝ)) * (1 + cs α s / n) ≤ vv w s := by
      refine le_trans ?_ (vv_ge h s)
      have : (1 + cs α s / n) ≤ 50 * ((s:ℝ)+1)^4 * Real.exp (2 * ((s:ℝ)+1)) := by
        refine (le_abs_self _).trans ((cs_abs h s n (by omega)).trans ?_)
        have hE1 : 1 ≤ Real.exp (2 * ((s:ℝ)+1)) := Real.one_le_exp (by positivity)
        have b1 : ((s:ℝ)+1)^2 ≤ ((s:ℝ)+1)^4 := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]) (by norm_num)
        calc 5 * ((s:ℝ)+1)^2 ≤ 50 * ((s:ℝ)+1)^4 * 1 := by nlinarith [sq_nonneg ((s:ℝ)+1)]
          _ ≤ _ := by gcongr
      gcongr
    have e3 : vv w s / (n:ℝ)^2 ≤ vv w s := div_le_self (vv_nn h s) (one_le_pow₀ hn0)
    have e4 : vv w s ≤ 50 * Real.exp 2 * Real.exp (2 * (16 * Real.exp 2 * w)) / 2^s := by
      rw [vv, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      have := Real.pow_div_factorial_le_exp (2 * (16 * Real.exp 2 * w)) (by positivity) s
      calc _ = (2 * (16 * Real.exp 2 * w))^s / (s.factorial : ℝ) := by rw [mul_pow 2]; ring
        _ ≤ _ := this
    calc _ ≤ 2 * vv w s := by linarith
      _ ≤ 2 * (50 * Real.exp 2 * Real.exp (2 * (16 * Real.exp 2 * w)) / 2^s) := by linarith
      _ = _ := by rw [pow_succ]; field_simp
  · positivity

lemma WW_one (h : Par w α) (n : ℕ) (hn : 12 ≤ n) : 1/4 ≤ WW w α n 1 := by
  rw [WW, if_pos (by omega), GG, QQ]
  have hw := h.hw1
  have ha1 := h.ha1
  have ha2 := h.ha2
  have hn0 : (12:ℝ) ≤ n := by exact_mod_cast hn
  simp
  have : 1/2 ≤ ((n:ℝ) + 4⁻¹) / (n + α) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  nlinarith

end OMA.A361551.PSL
end SecE

section SecM
open Finset PowerSeries
namespace OMA.A361551.PSL
variable {φ : ℕ → ℝ} {w α : ℝ}

noncomputable def tr (N : ℕ) (φ : ℕ → ℝ) : ℝ⟦X⟧ := mk fun m => if m ≤ N then φ m else 0

lemma tr_nn (h : Seq φ) (N : ℕ) : Nn (tr N φ) := fun n => by
  simp only [tr, coeff_mk]; split_ifs
  · exact (crude h n).1.le
  · exact le_rfl

lemma hi_coeff (N n : ℕ) : coeff n (mk φ - tr N φ) = if N < n then φ n else 0 := by
  simp only [map_sub, tr, coeff_mk]
  split_ifs <;> first | omega | simp

lemma hi_nn (h : Seq φ) (N : ℕ) : Nn (mk φ - tr N φ) := fun n => by
  rw [hi_coeff]; split_ifs
  · exact (crude h n).1.le
  · exact le_rfl

lemma hi_mul (n J k : ℕ) (hJ : J < n) (g : ℝ⟦X⟧) :
    coeff (n-k) ((mk φ - tr (n-J-1) φ) * g) =
      ∑ i ∈ range (n-k+1), if n - J ≤ n - k - i then φ (n-k-i) * coeff i g else 0 := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [hi_coeff]
  split_ifs <;> first | omega | (simp only []; ring)

lemma hi_mul0 (n J k : ℕ) (hJ : J < n) (hk : J < k) (hkn : k ≤ n) (g : ℝ⟦X⟧) :
    coeff (n-k) ((mk φ - tr (n-J-1) φ) * g) = 0 := by
  rw [hi_mul n J k hJ]
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (by omega)]

/-- the two main terms -/
noncomputable def inn (φ : ℕ → ℝ) (n J k : ℕ) : ℝ := φ (n-k) + if k + 1 ≤ J then 5 * ((k:ℝ)-1) * φ (n-k-1) else 0

lemma hi_split (n J k : ℕ) (hJ : 2 * J ≤ n) (hJ1 : 1 ≤ J) (hk : 1 ≤ k) (hkJ : k ≤ J) (g : ℝ⟦X⟧) :
    coeff (n-k) ((mk φ - tr (n-J-1) φ) * g) =
      φ (n-k) * coeff 0 g + (if k + 1 ≤ J then φ (n-k-1) * coeff 1 g else 0) +
        ∑ i ∈ Icc 2 (J-k), φ (n-k-i) * coeff i g := by
  rw [hi_mul n J k (by omega), ← Finset.sum_filter]
  have e : (range (n-k+1)).filter (fun i => n - J ≤ n - k - i) = range (J-k+1) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [e]
  split_ifs with h
  · have e2 : range (J-k+1) = insert 0 (insert 1 (Icc 2 (J-k))) := by
      ext i; simp; omega
    rw [e2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.sub_zero]; ring
  · have : J - k = 0 := by omega
    rw [this]; simp

lemma coeff0_pow (h : Seq φ) (k : ℕ) : coeff 0 ((mk φ)^k) = 1 := by
  simp [h.h0]

lemma coeff1_pow {f : ℝ⟦X⟧} (h0 : coeff 0 f = 1) (h1 : coeff 1 f = 5) (k : ℕ) : coeff 0 (f^k) = 1 ∧ coeff 1 (f^k) = 5 * k := by
  induction k with
  | zero => simp [coeff_one]
  | succ k ih =>
    refine ⟨by rw [pow_succ, coeff_mul]; simp [ih.1, h0], ?_⟩
    rw [pow_succ, coeff_mul, show antidiagonal 1 = {(0,1),(1,0)} by rfl, Finset.sum_insert (by simp), Finset.sum_singleton, ih.1, ih.2, h0, h1]
    push_cast; ring

noncomputable def MM (φ : ℕ → ℝ) (n J : ℕ) : ℝ := ∑ k ∈ Icc 1 J, (k:ℝ) * ((4*n+k).choose k : ℝ) * inn φ n J k

lemma lower (h : Seq φ) (n : ℕ) (hn : 12 ≤ n) : MM φ n (n/2) ≤ φ n := by
  set J := n/2 with hJ
  rw [h.hr n (by omega), MM]
  have hsub : Icc 1 J ⊆ Icc 1 n := Finset.Icc_subset_Icc le_rfl (by omega)
  have hnn : ∀ k ∈ Icc 1 n, k ∉ Icc 1 J → 0 ≤ ((4*n+k).choose k : ℝ) * coeff (n-k) ((mk φ)^k) := fun k _ _ =>
    mul_nonneg (by positivity) ((phi_nn h).pow k _)
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn)
  intro k hk
  rw [mem_Icc] at hk
  rw [mul_comm (k:ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set b : ℝ⟦X⟧ := 1 + C 5 * X with hb
  have b0 : coeff 0 b = 1 := by simp [hb]
  have b1 : coeff 1 b = 5 := by simp [hb, coeff_one]
  have b2 : ∀ i, 2 ≤ i → coeff i b = 0 := by
    intro i hi
    rw [hb, map_add, coeff_one, coeff_C_mul, coeff_X, if_neg (by omega), if_neg (by omega)]; simp
  have hbn : Nn b := fun i => by
    rcases i with _ | _ | i
    · rw [b0]; norm_num
    · rw [b1]; norm_num
    · rw [b2 _ (by omega)]
  set c := mk φ - tr (n-J-1) φ with hc
  have hcn : Nn c := hi_nn h _
  have hp : Nn (mk φ - (b + c)) := fun i => by
    have e : mk φ - (b + c) = tr (n-J-1) φ - b := by rw [hc]; ring
    rw [e, map_sub, tr, coeff_mk]
    rcases i with _ | _ | i
    · rw [if_pos (by omega), b0, h.h0]; norm_num
    · rw [if_pos (by omega), b1, phi1 h]; norm_num
    · rw [b2 _ (by omega), sub_zero]; split_ifs
      · exact (crude h _).1.le
      · exact le_rfl
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k-1, by omega⟩
  have l1 := pow_mono (phi_nn h) (hbn.add hcn) hp (q+1) (n-(q+1))
  have l2 := low2 hbn hcn q (n-(q+1))
  have l3 := hbn.pow (q+1) (n-(q+1))
  have l4 := hi_split (φ := φ) n J (q+1) (by omega) (by omega) (by omega) hk.2 (b^q)
  rw [← hc] at l4
  have l5 : 0 ≤ ∑ i ∈ Icc 2 (J-(q+1)), φ (n-(q+1)-i) * coeff i (b^q) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (crude h _).1.le (hbn.pow q i)
  obtain ⟨p0, p1⟩ := coeff1_pow b0 b1 q
  rw [p0, p1] at l4
  simp only [map_sub, coeff_natmul] at l1 l2
  have l6 : inn φ n J (q+1) ≤ coeff (n-(q+1)) (c * b^q) := by
    rw [l4, inn]
    split_ifs <;> · push_cast; linarith
  have l7 := mul_le_mul_of_nonneg_left l6 (by positivity : (0:ℝ) ≤ ((q+1:ℕ):ℝ))
  linarith

noncomputable def RR (φ : ℕ → ℝ) (n J : ℕ) : ℝ := ∑ k ∈ Icc 1 n, ((4*n+k).choose k : ℝ) * coeff (n-k) ((tr (n-J-1) φ)^k)
noncomputable def EE (φ : ℕ → ℝ) (n J : ℕ) : ℝ := ∑ k ∈ Icc 1 J, (k:ℝ) * ((4*n+k).choose k : ℝ) *
  ∑ i ∈ Icc 2 (J-k), φ (n-k-i) * coeff i ((mk φ)^(k-1))

lemma upper0 (h : Seq φ) (n : ℕ) (hn : 12 ≤ n) : φ n ≤ RR φ n (n/2) + MM φ n (n/2) + EE φ n (n/2) := by
  set J := n/2 with hJ
  have e0 : φ n ≤ RR φ n J + ∑ k ∈ Icc 1 n, (k:ℝ) * ((4*n+k).choose k : ℝ) * coeff (n-k) ((mk φ - tr (n-J-1) φ) * (mk φ)^(k-1)) := by
    rw [RR, ← Finset.sum_add_distrib]
    conv_lhs => rw [h.hr n (by omega)]
    apply Finset.sum_le_sum
    intro k hk
    rw [mem_Icc] at hk
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k-1, by omega⟩
    have l1 := pow1 (phi_nn h) (tr_nn h (n-J-1)) (hi_nn h _) q (n-(q+1))
    simp only [map_sub, map_add, coeff_natmul] at l1
    simp only [Nat.add_sub_cancel]
    have := mul_le_mul_of_nonneg_left (sub_nonneg.mp l1) (by positivity : (0:ℝ) ≤ ((4*n+(q+1)).choose (q+1) : ℝ))
    linarith
  have e1 : ∑ k ∈ Icc 1 n, (k:ℝ) * ((4*n+k).choose k : ℝ) * coeff (n-k) ((mk φ - tr (n-J-1) φ) * (mk φ)^(k-1))
     = ∑ k ∈ Icc 1 J, (k:ℝ) * ((4*n+k).choose k : ℝ) * coeff (n-k) ((mk φ - tr (n-J-1) φ) * (mk φ)^(k-1)) := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega))
    intro k hk hk'
    rw [mem_Icc] at hk hk'
    rw [hi_mul0 n J k (by omega) (by omega) hk.2, mul_zero]
  rw [e1] at e0
  refine e0.trans ?_
  rw [add_assoc, MM, EE, ← Finset.sum_add_distrib]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro k hk
  rw [mem_Icc] at hk
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hi_split n J k (by omega) (by omega) hk.1 hk.2, inn]
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k-1, by omega⟩
  obtain ⟨p0, p1⟩ := coeff1_pow (f := mk φ) (by simp [h.h0]) (by simp [phi1 h]) q
  rw [Nat.add_sub_cancel, p0, p1]
  split_ifs <;> · push_cast; linarith

lemma main_sum (hp : Par w α) (n : ℕ) (hn : 12 ≤ n) :
    ∑ j ∈ Icc 1 (n-1), WW w α n j * (φ (n-j) / sg w α (n-j)) = MM φ n (n/2) / sg w α n := by
  set J := n/2 with hJ
  have e1 : ∑ j ∈ Icc 1 (n-1), WW w α n j * (φ (n-j) / sg w α (n-j)) = ∑ j ∈ Icc 1 J, WW w α n j * (φ (n-j) / sg w α (n-j)) := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega))
    intro k hk hk'
    rw [mem_Icc] at hk hk'
    rw [WW, if_neg (by omega), zero_mul]
  have e2 : ∀ j ∈ Icc 1 J, WW w α n j * (φ (n-j) / sg w α (n-j)) =
      ((j:ℝ) * ((4*n+j).choose j : ℝ) * φ (n-j) + 5 * ((j-1:ℕ):ℝ) * (((j-1:ℕ):ℝ)-1) * ((4*n+(j-1)).choose (j-1) : ℝ) * φ (n-j)) / sg w α n := by
    intro j hj
    rw [mem_Icc] at hj
    rw [WW, if_pos (by omega), GG]
    obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j-1, by omega⟩
    rw [Nat.add_sub_cancel, mul_add, ← term1 hp n s (by omega), ← term2 hp n s (by omega)]
    have h1 := (sg_pos hp n).ne'
    have h2 := (sg_pos hp (n-(s+1))).ne'
    push_cast
    field_simp
  rw [e1, Finset.sum_congr rfl e2, ← Finset.sum_div, Finset.sum_add_distrib, MM]
  congr 1
  simp only [inn, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [show Icc 1 J = Ico 1 (J+1) by ext x; simp [Nat.lt_succ_iff], Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  conv_rhs => rw [Finset.sum_Ico_succ_top (by omega)]
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_add]
  rw [if_neg (by omega), mul_zero, add_zero, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  rw [show J + 1 - (1+1) = J - 1 by omega]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [if_pos (by omega), show 1 + 1 + i - 1 = 1 + i by omega, show n - (1 + i) - 1 = n - (1+1+i) by omega]
  ring

end OMA.A361551.PSL
end SecM

section SecN
open Finset PowerSeries
namespace OMA.A361551.PSL
variable {φ : ℕ → ℝ} {w α : ℝ}

lemma fact_pow (p k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hp : x ≤ p) : (p.factorial : ℝ) * x^k ≤ ((p+k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ]
    push_cast
    have : x ≤ (p:ℝ)+k+1 := by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
    calc _ = (p.factorial * x^k) * x := by ring
      _ ≤ ((p+k).factorial : ℝ) * ((p:ℝ)+k+1) := by gcongr
      _ = _ := by ring

lemma fact_split (n i : ℕ) (hi : 2 ≤ i) (hn : 2 * i ≤ n) :
    (i.factorial : ℝ) * ((n-i).factorial : ℝ) * ((n:ℝ) * (n-1)) * 2^i ≤ 4 * (i:ℝ)^2 * (n.factorial : ℝ) := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i-2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n-2, by omega⟩
  rw [show q + 2 - (p+2) = q - p by omega, show q + 2 = q + 1 + 1 by omega,
    Nat.factorial_succ (q+1), Nat.factorial_succ q, show p + 2 = p + 1 + 1 by omega, Nat.factorial_succ (p+1), Nat.factorial_succ p]
  have h1 := two_pow_le_choose p q (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show p ≤ q by omega)
  have h3 : (2:ℝ)^p * (p.factorial : ℝ) * ((q-p).factorial : ℝ) ≤ (q.factorial : ℝ) := by
    rw [← h2]; push_cast
    have : (2:ℝ)^p ≤ (q.choose p : ℝ) := by exact_mod_cast h1
    gcongr
  push_cast
  have e : ((p:ℝ)+1+1) * ((p+1) * (p.factorial:ℝ)) * ((q-p).factorial:ℝ) * (((q:ℝ)+1+1) * (q+1+1-1)) * 2^(p+1+1)
    = 4 * ((p:ℝ)+2) * (p+1) * ((q+2) * (q+1)) * (2^p * (p.factorial:ℝ) * ((q-p).factorial:ℝ)) := by ring
  rw [e]
  calc _ ≤ 4 * ((p:ℝ)+2) * (p+1) * ((q+2) * (q+1)) * (q.factorial:ℝ) := by gcongr
    _ ≤ 4 * ((p:ℝ)+2) * (p+2) * ((q+2) * (q+1)) * (q.factorial:ℝ) := by gcongr; norm_num
    _ = _ := by ring

lemma fact_main (n k i : ℕ) (hi : 2 ≤ i) (hki : 2 * (k + i) ≤ n) :
    (i.factorial : ℝ) * ((n-k-i).factorial : ℝ) * ((n:ℝ)/2)^k * ((n:ℝ)^2 * 2^i) ≤ 8 * (i:ℝ)^2 * (n.factorial : ℝ) := by
  have h1 := fact_pow (n-k-i) k ((n:ℝ)/2) (by positivity) (by
    have : (n:ℝ) ≤ 2 * ((n-k-i : ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n-k-i))
    linarith)
  rw [show n - k - i + k = n - i by omega] at h1
  have h2 := fact_split n i hi (by omega)
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have h3 : (n:ℝ)^2 ≤ 2 * ((n:ℝ) * (n-1)) := by nlinarith
  calc _ = (i.factorial : ℝ) * (((n-k-i).factorial : ℝ) * ((n:ℝ)/2)^k) * ((n:ℝ)^2 * 2^i) := by ring
    _ ≤ (i.factorial : ℝ) * ((n-i).factorial : ℝ) * (2 * ((n:ℝ) * (n-1)) * 2^i) := by gcongr
    _ = 2 * ((i.factorial : ℝ) * ((n-i).factorial : ℝ) * ((n:ℝ) * (n-1)) * 2^i) := by ring
    _ ≤ 2 * (4 * (i:ℝ)^2 * (n.factorial : ℝ)) := by gcongr
    _ = _ := by ring

lemma choose_le (n k : ℕ) (hk : k ≤ n) : ((4*n+k).choose k : ℝ) ≤ (5*(n:ℝ))^k / (k.factorial : ℝ) := by
  refine (Nat.choose_le_pow_div k (4*n+k)).trans ?_
  gcongr
  exact_mod_cast (by omega : 4*n+k ≤ 5*n)

lemma pow_le' (h : Seq φ) (k i : ℕ) (hk : 1 ≤ k) (hi : 2 ≤ i) :
    coeff i ((mk φ)^(k-1)) ≤ (12/5)^k * (2/5 * (i.factorial : ℝ) * 13^i) := by
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · obtain rfl : k = 1 := by omega
    rw [Nat.sub_self, pow_zero, coeff_one, if_neg (by omega)]; positivity
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
    have := phi_pow_le h j i
    rw [uu_ne i (by omega)] at this
    refine this.trans ?_
    have : (12/5:ℝ)^j ≤ (12/5)^(j+2) := pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr

lemma EE_term (h : Seq φ) (hp : Par w α) (n k i : ℕ) (hk : 1 ≤ k) (hi : 2 ≤ i) (hki : 2 * (k + i) ≤ n)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : φ (n-k-i) ≤ M * sg w α (n-k-i)) :
    (k:ℝ) * ((4*n+k).choose k : ℝ) * (φ (n-k-i) * coeff i ((mk φ)^(k-1))) ≤
      (16/5 / (n:ℝ)^2 * M * sg w α n) * ((k:ℝ) * ((6*w)^k / (k.factorial : ℝ)) * ((i:ℝ)^2 * (13*w/8)^i)) := by
  have hw := par_w hp
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hF : 0 < (n.factorial : ℝ) := by positivity
  have hs := sg_pos hp n
  have s1 := sg_ge hp (n-k-i) (k+i)
  rw [show n - k - i + (k+i) = n by omega] at s1
  have s2 : sg w α (n-k-i) ≤ sg w α n * (w/4)^(k+i) * ((n-k-i).factorial : ℝ) / n.factorial := by
    rw [le_div_iff₀ hF]; exact s1
  have s3 : φ (n-k-i) ≤ M * (sg w α n * (w/4)^(k+i) * ((n-k-i).factorial : ℝ) / n.factorial) :=
    hM.trans (mul_le_mul_of_nonneg_left s2 hM0)
  have c1 := choose_le n k (by omega)
  have c2 := pow_le' h k i hk hi
  have c3 : 0 ≤ coeff i ((mk φ)^(k-1)) := (phi_nn h).pow _ _
  have f := fact_main n k i hi hki
  have f2 : (i.factorial : ℝ) * ((n-k-i).factorial : ℝ) / n.factorial ≤ 8 * (i:ℝ)^2 / (((n:ℝ)/2)^k * ((n:ℝ)^2 * 2^i)) := by
    rw [div_le_div_iff₀ hF (by positivity)]; linarith
  calc _ ≤ (k:ℝ) * ((5*(n:ℝ))^k / (k.factorial : ℝ)) * ((M * (sg w α n * (w/4)^(k+i) * ((n-k-i).factorial : ℝ) / n.factorial)) *
        ((12/5)^k * (2/5 * (i.factorial : ℝ) * 13^i))) := by
        have hφ := (crude h (n-k-i)).1.le
        gcongr
    _ = (k:ℝ) * ((5*(n:ℝ))^k / (k.factorial : ℝ)) * M * sg w α n * (w/4)^(k+i) * (12/5)^k * (2/5) * 13^i *
        ((i.factorial : ℝ) * ((n-k-i).factorial : ℝ) / n.factorial) := by ring
    _ ≤ (k:ℝ) * ((5*(n:ℝ))^k / (k.factorial : ℝ)) * M * sg w α n * (w/4)^(k+i) * (12/5)^k * (2/5) * 13^i *
        (8 * (i:ℝ)^2 / (((n:ℝ)/2)^k * ((n:ℝ)^2 * 2^i))) := by gcongr
    _ = _ := by
        have e1 : (6*w)^k = 5^k * (w/4)^k * (12/5)^k * 2^k := by rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
        have e2 : (13*w/8)^i = (w/4)^i * 13^i / 2^i := by rw [← mul_pow, ← div_pow]; congr 1; ring
        rw [e1, e2, pow_add, mul_pow 5, div_pow (n:ℝ)]
        field_simp
        ring

lemma EE_le (h : Seq φ) (hp : Par w α) : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 12 ≤ n → ∀ M : ℝ, 0 ≤ M →
    (∀ m, 1 ≤ m → m < n → φ m ≤ M * sg w α m) → EE φ n (n/2) ≤ K / (n:ℝ)^2 * M * sg w α n := by
  have hw := par_w hp
  obtain ⟨Y, hY, hYb⟩ := geo_bd 2 (13*w/8) (by positivity) (by have := hp.hw2; linarith)
  have hX := hs1 (6*w)
  set X := 6*w * Real.exp (6*w) with hXd
  have hX0 : 0 < X := by positivity
  refine ⟨16/5 * (X * Y), by positivity, fun n hn M hM0 hM => ?_⟩
  set J := n/2 with hJ
  have hs := sg_pos hp n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [EE]
  calc _ ≤ ∑ k ∈ Icc 1 J, (16/5 / (n:ℝ)^2 * M * sg w α n) * ((k:ℝ) * ((6*w)^k / (k.factorial : ℝ)) * Y) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [mem_Icc] at hk
        rw [Finset.mul_sum]
        calc _ ≤ ∑ i ∈ Icc 2 (J-k), (16/5 / (n:ℝ)^2 * M * sg w α n) * ((k:ℝ) * ((6*w)^k / (k.factorial : ℝ)) * ((i:ℝ)^2 * (13*w/8)^i)) := by
              apply Finset.sum_le_sum
              intro i hi
              rw [mem_Icc] at hi
              exact EE_term h hp n k i hk.1 hi.1 (by omega) M hM0 (hM _ (by omega) (by omega))
          _ ≤ _ := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              have := hYb (Icc 2 (J-k))
              gcongr
    _ = (16/5 / (n:ℝ)^2 * M * sg w α n) * ((∑ k ∈ Icc 1 J, (k:ℝ) * ((6*w)^k / (k.factorial : ℝ))) * Y) := by
        rw [← Finset.mul_sum, Finset.sum_mul]
    _ ≤ (16/5 / (n:ℝ)^2 * M * sg w α n) * (X * Y) := by
        have := sum_le_hasSum (Icc 1 J) (fun k _ => by positivity) hX
        gcongr
    _ = _ := by ring

lemma tr_sum (h : Seq φ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 12 ≤ n → ∀ m,
    ∑ a ∈ range (m+1), coeff a (tr (n-n/2-1) φ) * (2/(5*(n:ℝ)))^a ≤ 1 + c / n := by
  have he := Real.exp_pos 1
  obtain ⟨K, hK, hb⟩ := geo_bd 2 (13/(5*Real.exp 1)) (by positivity) (by
    rw [div_lt_one (by positivity)]; have := e_gt; linarith)
  refine ⟨Real.exp 1 * K, by positivity, fun n hn m => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Finset.sum_range_succ', add_comm]
  have e0 : coeff 0 (tr (n-n/2-1) φ) * (2/(5*(n:ℝ)))^0 = 1 := by simp [tr, h.h0]
  rw [e0]
  apply add_le_add le_rfl
  calc _ ≤ ∑ a ∈ range m, Real.exp 1 / n * (((a+1:ℕ):ℝ)^2 * (13/(5*Real.exp 1))^(a+1)) := by
        apply Finset.sum_le_sum
        intro a _
        rw [tr, coeff_mk]
        split_ifs with ha
        · have hφ := (crude h (a+1)).2
          rw [uu_ne _ (by omega)] at hφ
          set b := a + 1 with hbd
          have hf := fact_le b (by omega)
          have hb1 : (2 * (b:ℝ) / n)^b ≤ 2 * (b:ℝ) / n := by
            apply pow_le_of_le_one (by positivity) _ (by omega)
            rw [div_le_one hn0]; exact_mod_cast (by omega : 2 * b ≤ n)
          calc φ b * (2/(5*(n:ℝ)))^b ≤ (2/5 * (Real.exp 1 * b * (b / Real.exp 1)^b) * 13^b) * (2/(5*(n:ℝ)))^b := by
                gcongr; exact hφ.trans (by gcongr)
            _ = 2/5 * Real.exp 1 * b * (13/(5*Real.exp 1))^b * (2 * (b:ℝ) / n)^b := by
                have : (b / Real.exp 1)^b * 13^b * (2/(5*(n:ℝ)))^b = (13/(5*Real.exp 1))^b * (2 * (b:ℝ) / n)^b := by
                  rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp
                calc _ = 2/5 * Real.exp 1 * b * ((b / Real.exp 1)^b * 13^b * (2/(5*(n:ℝ)))^b) := by ring
                  _ = _ := by rw [this]; ring
            _ ≤ 2/5 * Real.exp 1 * b * (13/(5*Real.exp 1))^b * (2 * (b:ℝ) / n) := by gcongr
            _ = 4/5 * (Real.exp 1 / n * ((b:ℝ)^2 * (13/(5*Real.exp 1))^b)) := by ring
            _ ≤ 1 * (Real.exp 1 / n * ((b:ℝ)^2 * (13/(5*Real.exp 1))^b)) := by gcongr; norm_num
            _ = _ := one_mul _
        · rw [zero_mul]; positivity
    _ ≤ Real.exp 1 / n * K := by
        rw [← Finset.mul_sum]
        have := hb ((range m).map ⟨fun a => a + 1, add_left_injective 1⟩)
        rw [Finset.sum_map] at this
        gcongr
        exact this
    _ = _ := by ring

lemma RR_le (h : Seq φ) (hp : Par w α) : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 12 ≤ n →
    RR φ n (n/2) ≤ K / (n:ℝ)^2 * sg w α n := by
  have hw := par_w hp
  have he := Real.exp_pos 1
  obtain ⟨c, hc, hcb⟩ := tr_sum h
  obtain ⟨Z, hZ, hZb⟩ := geo_bd 2 (5*Real.exp 1*w/8) (by positivity) (by
    have := e_lt; have := hp.hw2; nlinarith)
  refine ⟨Real.exp (2*c) * Real.exp 2 * Z, by positivity, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs := sg_pos hp n
  have b1 : RR φ n (n/2) ≤ ∑ k ∈ Icc 1 n, (5*(n:ℝ)/2)^n * Real.exp (2*c) * (2^k / (k.factorial : ℝ)) := by
    rw [RR]
    apply Finset.sum_le_sum
    intro k hk
    rw [mem_Icc] at hk
    have c1 := choose_le n k hk.2
    have c2 := chernoff0 (tr_nn h (n-n/2-1)) (by positivity : 0 < 2/(5*(n:ℝ))) (hcb n hn) k (n-k)
    have c3 := c2.trans (one_add_pow_le c hc n k (by omega) (by omega))
    have e : (2/(5*(n:ℝ)))^(n-k) * ((5*(n:ℝ)/2)^n / (5*(n:ℝ)/2)^k) = 1 := by
      have : (5*(n:ℝ)/2)^n = (5*(n:ℝ)/2)^(n-k) * (5*(n:ℝ)/2)^k := by rw [← pow_add]; congr 1; omega
      rw [this, mul_div_assoc, div_self (by positivity), mul_one, ← mul_pow]
      rw [show 2/(5*(n:ℝ)) * (5*(n:ℝ)/2) = 1 by field_simp, one_pow]
    have c4 : coeff (n-k) ((tr (n-n/2-1) φ)^k) ≤ Real.exp (2*c) * ((5*(n:ℝ)/2)^n / (5*(n:ℝ)/2)^k) := by
      calc _ = coeff (n-k) ((tr (n-n/2-1) φ)^k) * ((2/(5*(n:ℝ)))^(n-k) * ((5*(n:ℝ)/2)^n / (5*(n:ℝ)/2)^k)) := by rw [e, mul_one]
        _ = (coeff (n-k) ((tr (n-n/2-1) φ)^k) * (2/(5*(n:ℝ)))^(n-k)) * ((5*(n:ℝ)/2)^n / (5*(n:ℝ)/2)^k) := by ring
        _ ≤ _ := by gcongr
    have c5 : 0 ≤ coeff (n-k) ((tr (n-n/2-1) φ)^k) := (tr_nn h _).pow _ _
    calc _ ≤ ((5*(n:ℝ))^k / (k.factorial : ℝ)) * (Real.exp (2*c) * ((5*(n:ℝ)/2)^n / (5*(n:ℝ)/2)^k)) := by gcongr
      _ = _ := by rw [div_pow (5*(n:ℝ)) 2 k]; field_simp
  have b2 : ∑ k ∈ Icc 1 n, (2:ℝ)^k / (k.factorial : ℝ) ≤ Real.exp 2 :=
    sum_le_hasSum (Icc 1 n) (fun k _ => by positivity) (hs0 2)
  have b3 : (n.factorial : ℝ) ≤ sg w α n * (w/4)^n := by
    have := sg_ge hp 0 n
    simpa [sg] using this
  have b4 := fact_ge n
  have b5 : (5*(n:ℝ)/2)^n ≤ (5*Real.exp 1*w/8)^n * sg w α n := by
    calc (5*(n:ℝ)/2)^n = (5/2)^n * (n:ℝ)^n := by rw [← mul_pow]; congr 1; ring
      _ ≤ (5/2)^n * (Real.exp 1^n * (sg w α n * (w/4)^n)) := by gcongr; exact b4.trans (by gcongr)
      _ = ((5/2)^n * Real.exp 1^n * (w/4)^n) * sg w α n := by ring
      _ = _ := by rw [← mul_pow, ← mul_pow]; congr 2; ring
  have b6 := hZb {n}
  rw [Finset.sum_singleton] at b6
  have b7 : (5*Real.exp 1*w/8)^n ≤ Z / (n:ℝ)^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [← Finset.mul_sum] at b1
  calc _ ≤ _ := b1
    _ ≤ ((Z / (n:ℝ)^2) * sg w α n) * Real.exp (2*c) * Real.exp 2 := by
        gcongr; exact b5.trans (by gcongr)
    _ = _ := by ring

theorem ren (h : Seq φ) (hp : Par w α) : ∃ C K, REN.Ren (fun n => φ n / sg w α n) (WW w α) C K (1/4) 12 := by
  obtain ⟨C1, hC1, b1⟩ := WW_sum hp
  obtain ⟨K, hK, b2⟩ := WW_dec hp
  obtain ⟨C2, hC2, b3⟩ := EE_le h hp
  obtain ⟨C3, hC3, b4⟩ := RR_le h hp
  set g1 := φ 1 / sg w α 1 with hg1
  have hg1p : 0 < g1 := div_pos (crude h 1).1 (sg_pos hp 1)
  have hn1 : ∀ n : ℕ, 12 ≤ n → (0:ℝ) < n := fun n hn => by exact_mod_cast (by omega : 0 < n)
  refine ⟨C1 + (C2 + C3 / g1), K, ⟨by positivity, hK, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun n _ => div_pos (crude h n).1 (sg_pos hp n)
  · exact fun n j => WW_nn hp n j
  · exact fun n j hn => b2 n j (by omega)
  · intro n hn
    refine (b1 n (by omega)).trans ?_
    gcongr
    have : 0 ≤ C2 + C3 / g1 := by positivity
    linarith
  · intro n hn
    rw [main_sum hp n hn]
    exact div_le_div_of_nonneg_right (lower h n hn) (sg_pos hp n).le
  · intro n hn M hM
    rw [main_sum hp n hn]
    have hs := sg_pos hp n
    have hM1 : g1 ≤ M := hM 1 le_rfl (by omega)
    have hM0 : 0 ≤ M := hg1p.le.trans hM1
    have u := upper0 h n hn
    have e1 := b3 n hn M hM0 (fun m hm1 hm2 => by
      have := hM m hm1 hm2
      rwa [div_le_iff₀ (sg_pos hp m)] at this)
    have e2 := b4 n hn
    have hn0 := hn1 n hn
    rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    have e3 : C3 / (n:ℝ)^2 * sg w α n ≤ C3 / g1 / (n:ℝ)^2 * M * sg w α n := by
      have : C3 / (n:ℝ)^2 = C3 / g1 / (n:ℝ)^2 * g1 := by field_simp
      rw [this]; gcongr
    have e4 : 0 ≤ C1 / (n:ℝ)^2 * M * sg w α n := by positivity
    have e5 : (C1 + (C2 + C3 / g1)) / (n:ℝ)^2 * M * sg w α n = C1 / (n:ℝ)^2 * M * sg w α n + C2 / (n:ℝ)^2 * M * sg w α n + C3 / g1 / (n:ℝ)^2 * M * sg w α n := by ring
    rw [e5]; linarith
  · exact fun n hn => WW_one hp n hn

open Filter Topology in
lemma sg_asymp (hp : Par w α) : ∃ κ : ℝ, 0 < κ ∧
    Tendsto (fun n : ℕ => sg w α n / ((n.factorial : ℝ) * (n:ℝ)^α * (4/w)^n)) atTop (𝓝 κ) := by
  have hw := par_w hp
  have ha := hp.ha1
  have hG := Real.Gamma_pos_of_pos ha
  refine ⟨1 / (α * Real.Gamma α), by positivity, ?_⟩
  have t1 : Tendsto (fun m : ℕ => 1 / (α * Real.GammaSeq α m)) atTop (𝓝 (1 / (α * Real.Gamma α))) :=
    Tendsto.div tendsto_const_nhds ((Real.GammaSeq_tendsto_Gamma _).const_mul α) (by positivity)
  refine t1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < (n:ℝ)^α := Real.rpow_pos_of_pos hn0 _
  have hP : ∏ j ∈ range (n+1), (α + (j:ℝ)) = α * ∏ i ∈ range n, ((i:ℝ) + 1 + α) := by
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · apply Finset.prod_congr rfl; intro i _; push_cast; ring
  have hPp : 0 < ∏ i ∈ range n, ((i:ℝ) + 1 + α) := Finset.prod_pos fun i _ => by positivity
  rw [Real.GammaSeq, hP, sg, Finset.prod_mul_distrib, Finset.prod_const, card_range]
  field_simp

open Filter Topology in
theorem phi_asymp (h : Seq φ) (hp : Par w α) : ∃ κ : ℝ, 0 < κ ∧
    Tendsto (fun n : ℕ => φ n / ((n.factorial : ℝ) * (n:ℝ)^α * (4/w)^n)) atTop (𝓝 κ) := by
  obtain ⟨C, K, hr⟩ := ren h hp
  obtain ⟨l, hl, hT⟩ := REN.conv hr
  obtain ⟨κ, hκ, hS⟩ := sg_asymp hp
  refine ⟨l * κ, by positivity, (hT.mul hS).congr fun n => ?_⟩
  have := sg_pos hp n
  field_simp

end OMA.A361551.PSL
end SecN

section SecS
open Finset PowerSeries
namespace OMA.A361551.SOL
open OMA.S_oeis_a361551 OMA.A361551.PSL

section Lag

lemma derivPS_eq (f : ℚ⟦X⟧) : derivPS f = d⁄dX ℚ f := by
  ext m; rw [derivPS, coeff_mk, coeff_derivative]; push_cast; ring

lemma low {f : ℚ⟦X⟧} (h0 : coeff 0 f = 0) (k n : ℕ) (hn : n < k) : coeff n (f^k) = 0 := by
  have : (X : ℚ⟦X⟧)^k ∣ f^k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simpa using h0)) k
  exact X_pow_dvd_iff.mp this n hn

variable {u v : ℚ⟦X⟧}

lemma key (hv : coeff 0 v = 1) (huv : v * u = 1) (p : ℕ) :
    coeff p (d⁄dX ℚ (X * v) * u^(p+1)) = if p = 0 then 1 else 0 := by
  have hF : d⁄dX ℚ (X * v) = v + X * d⁄dX ℚ v := by
    rw [Derivation.leibniz, derivative_X]; simp only [smul_eq_mul]; ring
  have hD : v * d⁄dX ℚ u + u * d⁄dX ℚ v = 0 := by
    have := congrArg (d⁄dX ℚ) huv
    rw [Derivation.leibniz] at this
    simpa using this
  have hu : d⁄dX ℚ u = - u^2 * d⁄dX ℚ v := by
    calc d⁄dX ℚ u = (v * u) * d⁄dX ℚ u := by rw [huv, one_mul]
      _ = u * (v * d⁄dX ℚ u + u * d⁄dX ℚ v) - u^2 * d⁄dX ℚ v := by ring
      _ = _ := by rw [hD]; ring
  have e : d⁄dX ℚ (X * v) * u^(p+1) = u^p + X * (d⁄dX ℚ v * u^(p+1)) := by
    rw [hF, add_mul]
    congr 1
    · calc v * u^(p+1) = (v * u) * u^p := by ring
        _ = _ := by rw [huv, one_mul]
    · ring
  rw [e, map_add]
  rcases p with _ | p
  · simp
  · rw [if_neg (by omega), coeff_succ_X_mul]
    have h1 : d⁄dX ℚ (u^(p+1)) = - ((p+1 : ℕ) : ℚ⟦X⟧) * (d⁄dX ℚ v * u^(p+1+1)) := by
      rw [Derivation.leibniz_pow, hu]; simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
    have h2 := congrArg (coeff p) h1
    rw [coeff_derivative, neg_mul, map_neg, ← map_natCast (C (R := ℚ)), coeff_C_mul] at h2
    push_cast at h2
    have : ((p:ℚ)+1) ≠ 0 := by positivity
    have h3 : ((p:ℚ)+1) * (coeff (p+1) (u^(p+1)) + coeff p (d⁄dX ℚ v * u^(p+1+1))) = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left this

lemma key2 (hv : coeff 0 v = 1) (huv : v * u = 1) (N q : ℕ) (hq : q ≤ N) :
    coeff N ((X * v)^q * d⁄dX ℚ (X * v) * u^(N+1)) = if q = N then 1 else 0 := by
  have e : (X * v)^q * d⁄dX ℚ (X * v) * u^(N+1) = X^q * (d⁄dX ℚ (X * v) * u^(N-q+1)) := by
    have h1 : u^(N+1) = u^q * u^(N-q+1) := by rw [← pow_add]; congr 1; omega
    have h2 : v^q * u^q = 1 := by rw [← mul_pow, huv, one_pow]
    rw [h1, mul_pow]
    calc _ = X^q * (v^q * u^q) * (d⁄dX ℚ (X * v) * u^(N-q+1)) := by ring
      _ = _ := by rw [h2, mul_one]
  rw [e, coeff_X_pow_mul', if_pos hq, key hv huv]
  have : N - q = 0 ↔ q = N := by omega
  simp only [this]

lemma lagrange (hv : coeff 0 v = 1) (huv : v * u = 1) (b : ℕ → ℚ)
    (hb : ∀ n, ∑ i ∈ range (n+1), b i * coeff n ((X * v)^i) = coeff n (X : ℚ⟦X⟧)) (N : ℕ) :
    ((N:ℚ)+1) * b (N+1) = coeff N (u^(N+1)) := by
  set F : ℚ⟦X⟧ := X * v with hF
  have F0 : coeff 0 F = 0 := by simp [hF]
  set P : ℚ⟦X⟧ := ∑ i ∈ range (N+2), C (b i) * F^i with hP
  have hPc : ∀ n, n ≤ N + 1 → coeff n P = coeff n (X : ℚ⟦X⟧) := by
    intro n hn
    rw [← hb n, hP, map_sum]
    simp only [coeff_C_mul]
    symm
    apply Finset.sum_subset
    · intro i; simp; omega
    · intro i _ hi
      rw [mem_range] at hi
      rw [low F0 i n (by omega), mul_zero]
  have hDc : ∀ n, n ≤ N → coeff n (d⁄dX ℚ P) = coeff n (1 : ℚ⟦X⟧) := by
    intro n hn
    rw [coeff_derivative, hPc _ (by omega), coeff_X, coeff_one]
    split_ifs with h1 h2 <;> first | omega | simp_all
  have hD : d⁄dX ℚ P = ∑ i ∈ range (N+2), C (b i) * ((i : ℚ⟦X⟧) * (F^(i-1) * d⁄dX ℚ F)) := by
    rw [hP, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp
  have e1 : coeff N (d⁄dX ℚ P * u^(N+1)) = coeff N (u^(N+1)) := by
    conv_rhs => rw [← one_mul (u^(N+1))]
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hDc x.1 (by have := mem_antidiagonal.mp hx; omega)]
  rw [← e1, hD, Finset.sum_mul, map_sum, Finset.sum_range_succ', Finset.sum_range_succ]
  have t : ∀ i, i ≤ N → coeff N (C (b (i+1)) * (((i+1 : ℕ) : ℚ⟦X⟧) * (F^(i+1-1) * d⁄dX ℚ F)) * u^(N+1)) =
      b (i+1) * ((i:ℚ)+1) * if i = N then 1 else 0 := by
    intro i hi
    rw [Nat.add_sub_cancel, ← key2 hv huv N i hi, ← map_natCast (C (R := ℚ))]
    rw [show C (b (i+1)) * (C ((i+1:ℕ):ℚ) * (F^i * d⁄dX ℚ F)) * u^(N+1) = C (b (i+1)) * (C ((i+1:ℕ):ℚ) * (F^i * d⁄dX ℚ F * u^(N+1))) by ring]
    rw [coeff_C_mul, coeff_C_mul]; push_cast; ring
  rw [t N le_rfl, if_pos rfl]
  have z : ∑ i ∈ range N, coeff N (C (b (i+1)) * (((i+1 : ℕ) : ℚ⟦X⟧) * (F^(i+1-1) * d⁄dX ℚ F)) * u^(N+1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [t i hi.le, if_neg (by omega), mul_zero]
  rw [z]
  simp
  ring

lemma tele (t : ℚ⟦X⟧) (d K : ℕ) : (1 - t) * ∑ k ∈ range (K+1), (((d+1+k).choose k : ℕ) : ℚ⟦X⟧) * t^k =
    ∑ k ∈ range (K+1), (((d+k).choose k : ℕ) : ℚ⟦X⟧) * t^k - (((d+1+K).choose K : ℕ) : ℚ⟦X⟧) * t^(K+1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ _ (K+1)]
    have : (d+1+(K+1)).choose (K+1) = (d+(K+1)).choose (K+1) + (d+1+K).choose K := by
      rw [show d + 1 + (K+1) = (d+1+K) + 1 by ring, Nat.choose_succ_succ, show d + 1 + K = d + (K+1) by ring]; ring
    rw [this]; push_cast; ring

lemma inv_pow {t : ℚ⟦X⟧} (ht : coeff 0 t = 0) (d K : ℕ) :
    (X : ℚ⟦X⟧)^(K+1) ∣ (1 - t)^(d+1) * (∑ k ∈ range (K+1), (((d+k).choose k : ℕ) : ℚ⟦X⟧) * t^k) - 1 := by
  have htk : (X : ℚ⟦X⟧)^(K+1) ∣ t^(K+1) := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simpa using ht)) _
  induction d with
  | zero =>
    have : (1 - t)^(0+1) * (∑ k ∈ range (K+1), (((0+k).choose k : ℕ) : ℚ⟦X⟧) * t^k) - 1 = - t^(K+1) := by
      have := mul_neg_geom_sum t (K+1)
      simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]
      rw [this]; ring
    rw [this]; exact (dvd_neg).mpr htk
  | succ d ih =>
    rw [show (1 - t)^(d+1+1) * (∑ k ∈ range (K+1), (((d+1+k).choose k : ℕ) : ℚ⟦X⟧) * t^k) - 1
      = (1-t)^(d+1) * ((1 - t) * ∑ k ∈ range (K+1), (((d+1+k).choose k : ℕ) : ℚ⟦X⟧) * t^k) - 1 by ring, tele]
    rw [show (1-t)^(d+1) * (∑ k ∈ range (K+1), (((d+k).choose k : ℕ) : ℚ⟦X⟧) * t^k - (((d+1+K).choose K : ℕ) : ℚ⟦X⟧) * t^(K+1)) - 1
      = ((1-t)^(d+1) * (∑ k ∈ range (K+1), (((d+k).choose k : ℕ) : ℚ⟦X⟧) * t^k) - 1) - ((1-t)^(d+1) * (((d+1+K).choose K : ℕ) : ℚ⟦X⟧)) * t^(K+1) by ring]
    exact dvd_sub ih (dvd_mul_of_dvd_right htk _)

lemma u_pow {t : ℚ⟦X⟧} (ht : coeff 0 t = 0) (hu : (1 - t) * u = 1) (d N : ℕ) :
    coeff N (u^(d+1)) = ∑ k ∈ range (N+1), ((d+k).choose k : ℚ) * coeff N (t^k) := by
  obtain ⟨q, hq⟩ := inv_pow ht d N
  set S := ∑ k ∈ range (N+1), (((d+k).choose k : ℕ) : ℚ⟦X⟧) * t^k with hS
  have h1 : (1 - t)^(d+1) * u^(d+1) = 1 := by rw [← mul_pow, hu, one_pow]
  have h2 : S = u^(d+1) + X^(N+1) * (q * u^(d+1)) := by
    calc S = ((1 - t)^(d+1) * u^(d+1)) * S := by rw [h1, one_mul]
      _ = u^(d+1) * ((1-t)^(d+1) * S - 1) + u^(d+1) := by ring
      _ = _ := by rw [hq]; ring
  have h3 := congrArg (coeff N) h2
  rw [map_add, coeff_X_pow_mul', if_neg (by omega), add_zero] at h3
  rw [← h3, hS, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← map_natCast (C (R := ℚ)), coeff_C_mul]

end Lag

variable {A B : ℚ⟦X⟧}

lemma a0 (h : IsSol A B) : coeff 0 A = 1 := by
  rw [h.2.2.1, derivPS, coeff_mk]; simp [h.2.1]

lemma rec_x (h : IsSol A B) (N : ℕ) :
    coeff N A = ∑ k ∈ range (N+1), ((N+k).choose k : ℚ) * if 4 * k ≤ N then coeff (N-4*k) (A^k) else 0 := by
  obtain ⟨h0, h1, hA, hc⟩ := h
  set t : ℚ⟦X⟧ := X^4 * A with ht
  have t0 : coeff 0 t = 0 := by simp [ht]
  have v0 : coeff 0 (1 - t) = 1 := by rw [map_sub, t0]; simp
  have huv : (1 - t) * (1 - t)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp at v0 t0 ⊢; simp [t0])
  have hF : (X - X^5 * A : ℚ⟦X⟧) = X * (1 - t) := by rw [ht]; ring
  have hb : ∀ n, ∑ i ∈ range (n+1), coeff i B * coeff n ((X * (1-t))^i) = coeff n (X : ℚ⟦X⟧) := by
    intro n
    have := congrArg (coeff n) hc
    rw [compPS, coeff_mk, hF] at this
    exact this
  have hL := lagrange v0 huv (fun i => coeff i B) hb N
  have e : coeff N A = ((N:ℚ)+1) * coeff (N+1) B := by
    rw [hA, derivPS, coeff_mk]; push_cast; ring
  rw [e, hL, u_pow t0 huv]
  apply Finset.sum_congr rfl
  intro k _
  rw [ht, mul_pow, ← pow_mul, coeff_X_pow_mul']

lemma supp_pow {f : ℚ⟦X⟧} (L : ℕ) (hf : ∀ n, n ≤ L → ¬ 4 ∣ n → coeff n f = 0) (k : ℕ) :
    ∀ n, n ≤ L → ¬ 4 ∣ n → coeff n (f^k) = 0 := by
  induction k with
  | zero => intro n _ h4; rw [pow_zero, coeff_one, if_neg (by rintro rfl; simp at h4)]
  | succ k ih =>
    intro n hn h4
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have := mem_antidiagonal.mp hx
    by_cases h1 : 4 ∣ x.1
    · rw [hf x.2 (by omega) (by omega), mul_zero]
    · rw [ih x.1 (by omega) h1, zero_mul]

lemma supp (h : IsSol A B) : ∀ N, ¬ 4 ∣ N → coeff N A = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h4
    rw [rec_x h]
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with hk
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [pow_zero, coeff_one, if_neg (by rintro h; omega), mul_zero]
      · rw [supp_pow (N-4*k) (fun n hn h' => ih n (by omega) h') k _ le_rfl (by omega), mul_zero]
    · rw [mul_zero]

lemma pow4 {f : ℚ⟦X⟧} (hf : ∀ n, ¬ 4 ∣ n → coeff n f = 0) (k : ℕ) :
    ∀ n, coeff (4*n) (f^k) = coeff n ((mk fun m => coeff (4*m) f)^k) := by
  induction k with
  | zero => intro n; rw [pow_zero, pow_zero, coeff_one, coeff_one]; simp
  | succ k ih =>
    intro n
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    symm
    apply Finset.sum_of_injOn (fun x : ℕ × ℕ => (4*x.1, 4*x.2))
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      ext <;> omega
    · intro x hx
      have h1 := HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_coe.mp hx)
      apply Finset.mem_coe.mpr
      rw [HasAntidiagonal.mem_antidiagonal]
      simp only
      omega
    · intro x hx hx'
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h2 : 4 ∣ x.2
      · exfalso
        apply hx'
        refine ⟨(x.1/4, x.2/4), ?_, ?_⟩
        · simp; omega
        · ext <;> simp <;> omega
      · rw [hf _ h2, mul_zero]
    · intro x _
      simp only [coeff_mk]
      rw [ih]

noncomputable def ph (A : ℚ⟦X⟧) (n : ℕ) : ℝ := ((coeff (4*n) A : ℚ) : ℝ)

lemma ph_pow (k n : ℕ) : coeff n ((mk (ph A))^k) = ((coeff n ((mk fun m => coeff (4*m) A)^k) : ℚ) : ℝ) := by
  have : (mk (ph A)) = PowerSeries.map (algebraMap ℚ ℝ) (mk fun m => coeff (4*m) A) := by
    ext m; simp [ph]
  rw [this, ← map_pow, coeff_map]; rfl

lemma seq (h : IsSol A B) : Seq (ph A) := by
  refine ⟨by rw [ph, mul_zero, a0 h]; norm_num, fun m hm => ?_⟩
  rw [ph, rec_x h, Rat.cast_sum]
  have e : ∀ k ∈ Icc 1 m, ((4*m+k).choose k : ℝ) * coeff (m-k) ((mk (ph A))^k) =
      ((((4*m+k).choose k : ℚ) * if 4 * k ≤ 4*m then coeff (4*m-4*k) (A^k) else 0 : ℚ) : ℝ) := by
    intro k hk
    rw [mem_Icc] at hk
    rw [if_pos (by omega), show 4*m - 4*k = 4*(m-k) by omega, pow4 (supp h), ph_pow]; push_cast; rfl
  rw [Finset.sum_congr rfl e]
  symm
  apply Finset.sum_subset
  · intro k; simp; omega
  · intro k _ hk
    rw [mem_Icc] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [if_pos (by omega), pow_zero, coeff_one, if_neg (by omega), mul_zero, Rat.cast_zero]
    · rw [if_neg (by omega), mul_zero, Rat.cast_zero]

/-- coefficients of a solution -/
noncomputable def bseq : ℕ → ℚ
  | n => (if n = 1 then 1 else 0) - ∑ m ∈ range n, (if _h : m < n then bseq m else 0) *
      coeff n ((X - X^5 * derivPS (mk fun i => if _h : i < n then bseq i else 0) : ℚ⟦X⟧)^m)
decreasing_by all_goals assumption

lemma exist : ∃ A B : PowerSeries ℚ, IsSol A B := by
  refine ⟨derivPS (mk bseq), mk bseq, ?_, ?_, rfl, ?_⟩
  · rw [coeff_mk, bseq]; simp
  · rw [coeff_mk, bseq]; simp
  · ext n
    rw [compPS, coeff_mk, Finset.sum_range_succ]
    set F : ℚ⟦X⟧ := X - X^5 * derivPS (mk bseq) with hF
    set Ft : ℚ⟦X⟧ := X - X^5 * derivPS (mk fun i => if _h : i < n then bseq i else 0) with hFt
    have hd : coeff n (F^n) = 1 := by
      have : F = X * (1 - X^4 * derivPS (mk bseq)) := by rw [hF]; ring
      rw [this, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
      simp
    have hdv : (X : ℚ⟦X⟧)^(n+1) ∣ F - Ft := by
      have e : F - Ft = X^5 * (derivPS (mk fun i => if _h : i < n then bseq i else 0) - derivPS (mk bseq)) := by
        rw [hF, hFt]; ring
      rw [e, X_pow_dvd_iff]
      intro m hm
      rw [coeff_X_pow_mul']
      split_ifs with h5
      · rw [map_sub, derivPS, derivPS, coeff_mk, coeff_mk, coeff_mk, coeff_mk, dif_pos (by omega), sub_self]
      · rfl
    have hm : ∀ m ∈ range n, coeff m (mk bseq) * coeff n (F^m) = (if _h : m < n then bseq m else 0) * coeff n (Ft^m) := by
      intro m hm
      rw [mem_range] at hm
      rw [dif_pos hm, coeff_mk]
      congr 1
      have := (X_pow_dvd_iff.mp (hdv.trans (sub_dvd_pow_sub_pow F Ft m))) n (by omega)
      rw [map_sub, sub_eq_zero] at this
      exact this
    rw [Finset.sum_congr rfl hm, hd, mul_one, coeff_mk, coeff_X]
    conv_lhs => rw [bseq]
    ring

lemma par {w : ℝ} (hw : w * Real.exp w = 1) : Par w ((3 * w + 1 + 1 / (1 + w)) * 5 / (2 * 4) - 1) := by
  have h0 : 0 < w := by
    by_contra hc
    push Not at hc
    have := Real.exp_pos w
    nlinarith
  have h1 : 1/2 < w := by
    by_contra hc
    push Not at hc
    have e1 : Real.exp w ≤ Real.exp (1/2) := Real.exp_le_exp.mpr hc
    have e2 : Real.exp (1/2) < 2 := by
      have : Real.exp (1/2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 := e_lt
      have := Real.exp_pos (1/2)
      nlinarith
    have := Real.exp_pos w
    nlinarith
  have h2 : w < 57/100 := by
    by_contra hc
    push Not at hc
    have e1 : Real.exp (57/100) ≤ Real.exp w := Real.exp_le_exp.mpr hc
    have e2 : (1.768:ℝ) ≤ Real.exp (57/100) := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 57/100) 7
      refine le_trans ?_ this
      norm_num [Finset.sum_range_succ, Nat.factorial]
    nlinarith [Real.exp_pos w]
  have hα : (3 * w + 1 + 1 / (1 + w)) * 5 / (2 * 4) - 1 = (15*w^2+12*w+2)/(8*(1+w)) := by
    field_simp; ring
  refine ⟨h1, h2, hw, ?_, ?_, hα⟩
  · rw [hα]; positivity
  · rw [hα, div_le_iff₀ (by positivity)]; nlinarith

open Filter Topology in
theorem asymp (h : IsSol A B) (w : ℝ) (hw : w * Real.exp w = 1) :
    ∃ c : ℝ, Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => ((A.coeff (4 * n) : ℚ) : ℝ))
        (fun n : ℕ => c * (n.factorial : ℝ) *
          (n : ℝ) ^ ((3 * w + 1 + 1 / (1 + w)) * 5 / (2 * 4) - 1) * (4 / w) ^ n) := by
  have hp := par hw
  obtain ⟨κ, hκ, hT⟩ := phi_asymp (seq h) hp
  have hw0 := par_w hp
  refine ⟨κ, ?_⟩
  set α := (3 * w + 1 + 1 / (1 + w)) * 5 / (2 * 4) - 1
  have hne : ∀ᶠ n : ℕ in atTop, κ * (n.factorial : ℝ) * (n:ℝ)^α * (4/w)^n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have r : 0 < (n:ℝ)^α := Real.rpow_pos_of_pos hn0 _
    positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr
  have := hT.div_const κ
  rw [div_self hκ.ne'] at this
  refine this.congr' ?_
  filter_upwards [hne] with n hn
  simp only [Pi.div_apply, ph]
  rw [div_div]; congr 1; ring

end OMA.A361551.SOL
end SecS

theorem OMA.solution : type_of% @OMA.S_oeis_a361551.main :=
  ⟨OMA.A361551.SOL.exist, fun _ _ h w hw => OMA.A361551.SOL.asymp h w hw⟩

