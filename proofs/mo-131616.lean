import OMAStatements.S_mo_131616

open Metric Filter

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hAsymm hb
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun i => i.elim0, fun z => ?_, fun i => i.elim0⟩
    simp [OMA.S_mo_131616.energy]
  · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    -- Let c = min_{i, j} A i j > 0, and B = max_i b i > 0
    have hne_pair : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, Nat.pos_of_ne_zero hn⟩, ⟨0, Nat.pos_of_ne_zero hn⟩), Finset.mem_univ _⟩
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ (fun p : Fin n × Fin n => A p.1 p.2) hne_pair
    let c : ℝ := A p₀.1 p₀.2
    have hc : 0 < c := hA p₀.1 p₀.2
    have hAge : ∀ i j, c ≤ A i j := fun i j => hp₀ (i, j) (Finset.mem_univ _)
    -- Show energy A b is continuous
    have hcont : Continuous (OMA.S_mo_131616.energy A b) := by
      unfold OMA.S_mo_131616.energy
      fun_prop
    -- Show energy A b y → ∞ as ‖y‖ → ∞ (coercivity via a single lower bound per coordinate!)
    -- Actually: for every y, energy A b y ≥ ∑ i, (c / 2 * exp (2 * y i) - b i * y i)!
    have hlb : ∀ y : Fin n → ℝ,
        ∑ i : Fin n, ((c / 2) * Real.exp (2 * y i) - b i * y i) ≤ OMA.S_mo_131616.energy A b y := by
      intro y
      unfold OMA.S_mo_131616.energy
      rw [Finset.sum_sub_distrib, sub_le_sub_iff_right]
      have hdiag : ∑ i : Fin n, c * Real.exp (2 * y i) ≤
          ∑ i : Fin n, ∑ j : Fin n, A i j * Real.exp (y i + y j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hsingle : A i i * Real.exp (y i + y i) ≤ ∑ j : Fin n, A i j * Real.exp (y i + y j) :=
          Finset.single_le_sum (f := fun j => A i j * Real.exp (y i + y j))
            (fun j _ => mul_nonneg (hA i j).le (Real.exp_pos _).le) (Finset.mem_univ i)
        have h1 : c * Real.exp (2 * y i) ≤ A i i * Real.exp (y i + y i) := by
          rw [two_mul]
          exact mul_le_mul_of_nonneg_right (hAge i i) (Real.exp_pos _).le
        exact le_trans h1 hsingle
      have hdiv : (∑ i : Fin n, (c / 2) * Real.exp (2 * y i)) =
          (∑ i : Fin n, c * Real.exp (2 * y i)) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdiv]
      linarith
    -- Each 1D function g_i(t) = (c/2)*exp(2t) - b_i * t is bounded below by M_i and tends to +∞ as |t| → ∞
    have h1d_min : ∀ i : Fin n, ∃ L : ℝ, ∀ t : ℝ, L ≤ (c / 2) * Real.exp (2 * t) - b i * t := by
      intro i
      -- Use exp(u) ≥ 1 + u for u = 2t - log(b_i / c) (or simpler: if t ≤ 0 then ≥ 0; if t > 0 then exp(2t) ≥ (2t)^2/2 = 2 t^2!)
      refine ⟨-((b i) ^ 2 / (2 * c)), fun t => ?_⟩
      by_cases ht : t ≤ 0
      · have h1 : 0 ≤ (c / 2) * Real.exp (2 * t) := by positivity
        have h2 : 0 ≤ -(b i * t) := by nlinarith [hb i]
        have h3 : 0 ≤ (b i) ^ 2 / (2 * c) := by positivity
        linarith
      · push Not at ht
        have hexp : 2 * t ^ 2 ≤ Real.exp (2 * t) := by
          have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h
          linarith
        have hsq : c * t ^ 2 - b i * t + (b i) ^ 2 / (2 * c) ≥ 0 := by
          have h1 : c * (t - b i / (2 * c)) ^ 2 + (b i) ^ 2 / (4 * c) =
              c * t ^ 2 - b i * t + (b i) ^ 2 / (2 * c) := by
            field_simp [hc.ne']; ring
          have h2 : 0 ≤ c * (t - b i / (2 * c)) ^ 2 := by positivity
          have h3 : 0 ≤ (b i) ^ 2 / (4 * c) := by positivity
          linarith
        nlinarith
    choose L hL using h1d_min
    let E0 := OMA.S_mo_131616.energy A b 0
    -- For each coordinate i, find R_i > 0 such that |t| > R_i implies (c/2)*exp(2t) - b_i * t > E0 - ∑_{j≠i} L j + 1
    have h1d_large : ∀ i : Fin n, ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R < |t| →
        E0 - (∑ j ∈ Finset.univ.erase i, L j) + 1 ≤ (c / 2) * Real.exp (2 * t) - b i * t := by
      intro i
      let M := max (E0 - (∑ j ∈ Finset.univ.erase i, L j) + 1) 1
      have hM_ge : E0 - (∑ j ∈ Finset.univ.erase i, L j) + 1 ≤ M := le_max_left _ _
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let R := max (M / b i + 1) ((b i + Real.sqrt (b i ^ 2 + 4 * c * M)) / (2 * c) + 1)
      have hb_pos : 0 < b i := hb i
      refine ⟨R, lt_of_lt_of_le (by positivity : (0 : ℝ) < M / b i + 1) (le_max_left _ _), fun t ht => ?_⟩
      rcases lt_or_ge t 0 with hneg | hpos
      · have habs : |t| = -t := abs_of_neg hneg
        rw [habs] at ht
        have hR1 : M / b i + 1 ≤ R := le_max_left _ _
        have hnt : M / b i < -t := by linarith
        have hbt : M < -(b i * t) := by
          have := (div_lt_iff₀ (hb i)).mp hnt
          linarith
        have hexp0 : 0 ≤ (c / 2) * Real.exp (2 * t) := by positivity
        linarith
      · have habs : |t| = t := abs_of_nonneg hpos
        rw [habs] at ht
        have hexp : 2 * t ^ 2 ≤ Real.exp (2 * t) := by
          have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h
          linarith
        have hR2 : (b i + Real.sqrt (b i ^ 2 + 4 * c * M)) / (2 * c) + 1 ≤ R := le_max_right _ _
        have ht_gt : (b i + Real.sqrt (b i ^ 2 + 4 * c * M)) / (2 * c) < t := by linarith
        have h2ct : b i + Real.sqrt (b i ^ 2 + 4 * c * M) < 2 * c * t := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp ht_gt
          linarith
        have hdiff : Real.sqrt (b i ^ 2 + 4 * c * M) < 2 * c * t - b i := by linarith
        have hsq_lt : b i ^ 2 + 4 * c * M < (2 * c * t - b i) ^ 2 := by
          have hnn : 0 ≤ b i ^ 2 + 4 * c * M := by positivity
          have hs_nn : 0 ≤ Real.sqrt (b i ^ 2 + 4 * c * M) := Real.sqrt_nonneg _
          have := sq_lt_sq' (by linarith) hdiff
          rwa [Real.sq_sqrt hnn] at this
        have hquad : M < c * t ^ 2 - b i * t := by
          have h4c : 0 < 4 * c := by positivity
          nlinarith
        nlinarith
    choose Rvec hRvec_pos hRvec_spec using h1d_large
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ Rvec Finset.univ_nonempty
    let R := Rvec i_max
    have hRpos : 0 < R := hRvec_pos i_max
    -- Compact closed ball closedBall 0 R has a minimizer y
    have hcomp : IsCompact (closedBall (0 : Fin n → ℝ) R) := isCompact_closedBall 0 R
    have hne_ball : (closedBall (0 : Fin n → ℝ) R).Nonempty := ⟨0, mem_closedBall_self hRpos.le⟩
    obtain ⟨y, hy_ball, hy_min⟩ := hcomp.exists_isMinOn hne_ball hcont.continuousOn
    -- Show y is a GLOBAL minimizer on all of Fin n → ℝ
    have hy_glob : ∀ z : Fin n → ℝ, OMA.S_mo_131616.energy A b y ≤ OMA.S_mo_131616.energy A b z := by
      intro z
      by_cases hz : z ∈ closedBall (0 : Fin n → ℝ) R
      · exact hy_min hz
      · have hz_norm : R < ‖z‖ := by
          rw [mem_closedBall_zero_iff, not_le] at hz
          exact hz
        -- In Fin n → ℝ with sup norm, ∃ i with R < |z i|
        have hex_i : ∃ i : Fin n, R < |z i| := by
          by_contra hall
          push Not at hall
          have hle : ‖z‖ ≤ R := (pi_norm_le_iff_of_nonneg hRpos.le).mpr fun i => by
            simpa [Real.norm_eq_abs] using hall i
          linarith
        obtain ⟨i, hi⟩ := hex_i
        have hRi : Rvec i ≤ R := hi_max i (Finset.mem_univ i)
        have hzi : Rvec i < |z i| := lt_of_le_of_lt hRi hi
        have hE0_le : OMA.S_mo_131616.energy A b y ≤ E0 := hy_min (mem_closedBall_self hRpos.le)
        have hEz_ge : E0 + 1 ≤ OMA.S_mo_131616.energy A b z := by
          have h1 := hlb z
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
          have h2 : ∑ j ∈ Finset.univ.erase i, L j ≤
              ∑ j ∈ Finset.univ.erase i, ((c / 2) * Real.exp (2 * z j) - b j * z j) :=
            Finset.sum_le_sum fun j _ => hL j (z j)
          have h3 := hRvec_spec i (z i) hzi
          linarith
        linarith
    refine ⟨y, hy_glob, fun i => ?_⟩
    -- At global minimizer y, d/dt energy A b (Function.update y i t) at t = y i is 0
    let φ : ℝ → ℝ := fun t => OMA.S_mo_131616.energy A b (Function.update y i t)
    have hmin : IsLocalMin φ (y i) := Filter.Eventually.of_forall fun t => by
      dsimp only [φ]
      have hup : Function.update y i (y i) = y := Function.update_eq_self i y
      rw [hup]
      exact hy_glob (Function.update y i t)
    have hderiv0 : deriv φ (y i) = 0 := hmin.deriv_eq_zero
    -- Compute HasDerivAt φ ((∑ j, A i j * exp (y i) * exp (y j)) - b i) (y i)
    have hhas : HasDerivAt φ ((∑ j : Fin n, A i j * Real.exp (y i) * Real.exp (y j)) - b i) (y i) := by
      have hterm1 : HasDerivAt
          (fun t => (∑ k : Fin n, ∑ j : Fin n,
            A k j * Real.exp (Function.update y i t k + Function.update y i t j)) / 2)
          (∑ j : Fin n, A i j * Real.exp (y i) * Real.exp (y j)) (y i) := by
        have hsum_d : HasDerivAt
            (fun t => ∑ k : Fin n, ∑ j : Fin n,
              A k j * Real.exp (Function.update y i t k + Function.update y i t j))
            (∑ k : Fin n, ∑ j : Fin n,
              A k j * (Real.exp (y k + y j) * ((if k = i then (1 : ℝ) else 0) + (if j = i then (1 : ℝ) else 0))))
            (y i) := by
          refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun j _ => ?_
          have hdk : HasDerivAt (fun t => Function.update y i t k) (if k = i then 1 else 0) (y i) := by
            by_cases hki : k = i
            · subst hki
              have hfun : (fun t => Function.update y k t k) = id := by ext t; simp
              rw [if_pos rfl, hfun]
              exact hasDerivAt_id (y k)
            · simp only [Function.update_of_ne hki, if_neg hki]; exact hasDerivAt_const _ _
          have hdj : HasDerivAt (fun t => Function.update y i t j) (if j = i then 1 else 0) (y i) := by
            by_cases hji : j = i
            · subst hji
              have hfun : (fun t => Function.update y j t j) = id := by ext t; simp
              rw [if_pos rfl, hfun]
              exact hasDerivAt_id (y j)
            · simp only [Function.update_of_ne hji, if_neg hji]; exact hasDerivAt_const _ _
          have hexp := (hdk.add hdj).exp
          have hup : Function.update y i (y i) = y := Function.update_eq_self i y
          simpa [hup] using hexp.const_mul (A k j)
        have hdiv := hsum_d.div_const (2 : ℝ)
        have hderiv_eq : (∑ k : Fin n, ∑ j : Fin n,
            A k j * (Real.exp (y k + y j) * ((if k = i then (1 : ℝ) else 0) + (if j = i then (1 : ℝ) else 0)))) / 2 =
            ∑ j : Fin n, A i j * Real.exp (y i) * Real.exp (y j) := by
          have hsplit : (∑ k : Fin n, ∑ j : Fin n,
              A k j * (Real.exp (y k + y j) * ((if k = i then (1 : ℝ) else 0) + (if j = i then (1 : ℝ) else 0)))) =
              (∑ j : Fin n, A i j * Real.exp (y i + y j)) + (∑ k : Fin n, A k i * Real.exp (y k + y i)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [hki]
              · intro h; exact absurd (Finset.mem_univ i) h
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro h; exact absurd (Finset.mem_univ i) h
          rw [hsplit]
          have hsym_sum : ∑ k : Fin n, A k i * Real.exp (y k + y i) =
              ∑ j : Fin n, A i j * Real.exp (y i + y j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hAsymm j i, add_comm]
          rw [hsym_sum]
          have hhalf : ((∑ j : Fin n, A i j * Real.exp (y i + y j)) +
              ∑ j : Fin n, A i j * Real.exp (y i + y j)) / 2 =
              ∑ j : Fin n, A i j * Real.exp (y i + y j) := by ring
          rw [hhalf]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.exp_add, mul_assoc]
        rwa [hderiv_eq] at hdiv
      have hterm2 : HasDerivAt
          (fun t => ∑ k : Fin n, b k * Function.update y i t k) (b i) (y i) := by
        have hsum_d : HasDerivAt (fun t => ∑ k : Fin n, b k * Function.update y i t k)
            (∑ k : Fin n, b k * (if k = i then (1 : ℝ) else 0)) (y i) := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          by_cases hki : k = i
          · subst hki; simpa using (hasDerivAt_id (y k)).const_mul (b k)
          · simp only [Function.update_of_ne hki, if_neg hki, mul_zero]
            exact hasDerivAt_const _ _
        convert hsum_d using 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      exact hterm1.sub hterm2
    have heq := hhas.deriv
    rw [hderiv0] at heq
    linarith
