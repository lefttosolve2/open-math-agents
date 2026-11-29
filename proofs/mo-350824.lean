import OMAStatements.S_mo_350824

namespace OMA.P_mo_350824

open OMA.S_mo_350824

private def g (n : ℕ) : ℚ := f n / (n.factorial : ℚ)

private lemma f_eq_inf {n : ℕ} (hn : 4 ≤ n) :
    f n = (Finset.Ico ((n + 1) / 2) n).attach.inf'
      (Finset.Nonempty.attach (Finset.nonempty_Ico.mpr (by omega)))
      (fun a => (1 / 4 : ℚ) * (n.choose a.1 : ℚ) * f a.1) := by
  rw [f]
  simp [hn]

private lemma f_of_lt_four {n : ℕ} (hn : n < 4) : f n = 1 := by
  rw [f]
  have hnot : ¬ (4 ≤ n) := by omega
  simp [hnot]

private lemma f_pos : ∀ n : ℕ, 0 < f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · rw [f_eq_inf hn, Finset.lt_inf'_iff]
      intro a _
      have ha1 : (n + 1) / 2 ≤ a.1 := (Finset.mem_Ico.mp a.2).1
      have ha2 : a.1 < n := (Finset.mem_Ico.mp a.2).2
      have hch : (0 : ℚ) < (n.choose a.1 : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hfa : 0 < f a.1 := ih a.1 ha2
      positivity
    · rw [f_of_lt_four (by omega)]
      norm_num

private lemma g_pos (n : ℕ) : 0 < g n := by
  unfold g
  have hf : 0 < f n := f_pos n
  have hfac : (0 : ℚ) < (n.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos n
  positivity

private lemma choose_term_eq {n a : ℕ} (ha : a ≤ n) :
    ((1 / 4 : ℚ) * (n.choose a : ℚ) * f a) / (n.factorial : ℚ) =
      g a / (4 * ((n - a).factorial : ℚ)) := by
  unfold g
  have hmul : (n.choose a : ℚ) * (a.factorial : ℚ) * ((n - a).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have hfn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfa : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hfs : ((n - a).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - a)
  field_simp
  linear_combination f a * hmul

private lemma g_le_of_mem {n a : ℕ} (hn : 4 ≤ n) (ha1 : (n + 1) / 2 ≤ a) (ha2 : a < n) :
    g n ≤ g a / (4 * ((n - a).factorial : ℚ)) := by
  have hmem : a ∈ Finset.Ico ((n + 1) / 2) n := Finset.mem_Ico.mpr ⟨ha1, ha2⟩
  have hle : f n ≤ (1 / 4 : ℚ) * (n.choose a : ℚ) * f a := by
    rw [f_eq_inf hn]
    exact Finset.inf'_le (f := fun b : {x // x ∈ Finset.Ico ((n + 1) / 2) n} =>
      (1 / 4 : ℚ) * (n.choose b.1 : ℚ) * f b.1) (Finset.mem_attach _ ⟨a, hmem⟩)
  have hfn : (0 : ℚ) < (n.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos n
  calc g n = f n / (n.factorial : ℚ) := rfl
    _ ≤ ((1 / 4 : ℚ) * (n.choose a : ℚ) * f a) / (n.factorial : ℚ) := by
        exact div_le_div_of_nonneg_right hle (le_of_lt hfn)
    _ = g a / (4 * ((n - a).factorial : ℚ)) := choose_term_eq (by omega)

private lemma g_eq_of_min {n a₀ : ℕ} (hn : 4 ≤ n) (ha₀1 : (n + 1) / 2 ≤ a₀) (ha₀2 : a₀ < n)
    (hmin : ∀ a : ℕ, (n + 1) / 2 ≤ a → a < n →
      g a₀ / (4 * ((n - a₀).factorial : ℚ)) ≤ g a / (4 * ((n - a).factorial : ℚ))) :
    g n = g a₀ / (4 * ((n - a₀).factorial : ℚ)) := by
  apply le_antisymm (g_le_of_mem hn ha₀1 ha₀2)
  have hfn : (0 : ℚ) < (n.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos n
  conv_rhs => rw [g]
  rw [le_div_iff₀ hfn, f_eq_inf hn, Finset.le_inf'_iff]
  intro a _
  have ha1 : (n + 1) / 2 ≤ a.1 := (Finset.mem_Ico.mp a.2).1
  have ha2 : a.1 < n := (Finset.mem_Ico.mp a.2).2
  have hle := hmin a.1 ha1 ha2
  rw [← choose_term_eq (a := a.1) (by omega)] at hle
  exact (le_div_iff₀ hfn).mp hle

private lemma factorial_le_four_pow {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 6) :
    k.factorial ≤ 4 ^ (k - 1) := by
  interval_cases k <;> norm_num

private lemma g_small : ∀ n : ℕ, 3 ≤ n → n ≤ 13 → g n = 1 / (6 * (4 : ℚ) ^ (n - 3)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h3 h13
    by_cases h4 : n = 3
    · subst h4
      rw [g, f_of_lt_four (by omega)]
      norm_num
    · have hn4 : 4 ≤ n := by omega
      have hmin : ∀ a : ℕ, (n + 1) / 2 ≤ a → a < n →
          g (n - 1) / (4 * ((n - (n - 1)).factorial : ℚ)) ≤
            g a / (4 * ((n - a).factorial : ℚ)) := by
        intro a ha1 ha2
        have hgn1 : g (n - 1) = 1 / (6 * (4 : ℚ) ^ (n - 1 - 3)) :=
          ih (n - 1) (by omega) (by omega) (by omega)
        by_cases ha3 : a = 2
        · -- Only possible when n = 4 and a = 2
          have hn4' : n = 4 := by omega
          subst hn4'; subst ha3
          rw [hgn1]
          have hg2 : g 2 = 1 / 2 := by rw [g, f_of_lt_four (by omega)]; norm_num
          rw [hg2]
          norm_num
        · have hga : g a = 1 / (6 * (4 : ℚ) ^ (a - 3)) :=
            ih a ha2 (by omega) (by omega)
          rw [hgn1, hga]
          have hsub : n - (n - 1) = 1 := by omega
          rw [hsub, Nat.factorial_one, Nat.cast_one, mul_one]
          have hfac : ((n - a).factorial : ℚ) ≤ (4 : ℚ) ^ (n - 1 - a) := by
            have hnat := factorial_le_four_pow (k := n - a) (by omega) (by omega)
            have hsub2 : n - a - 1 = n - 1 - a := by omega
            rw [hsub2] at hnat
            exact_mod_cast hnat
          have hpow : (4 : ℚ) ^ (n - 1 - 3) = (4 : ℚ) ^ (a - 3) * (4 : ℚ) ^ (n - 1 - a) := by
            rw [← pow_add]
            congr 1
            omega
          have hpos1 : (0 : ℚ) < 6 * (4 : ℚ) ^ (n - 1 - 3) * 4 := by positivity
          have hpos2 : (0 : ℚ) < 6 * (4 : ℚ) ^ (a - 3) * (4 * ((n - a).factorial : ℚ)) := by
            have : (0 : ℚ) < ((n - a).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (n - a)
            positivity
          rw [div_div, div_div, div_le_div_iff₀ hpos1 hpos2]
          rw [one_mul, one_mul, hpow]
          have hpos3 : (0 : ℚ) < 6 * (4 : ℚ) ^ (a - 3) * 4 := by positivity
          nlinarith
      rw [g_eq_of_min hn4 (by omega) (by omega) hmin]
      rw [ih (n - 1) (by omega) (by omega) (by omega)]
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub, Nat.factorial_one, Nat.cast_one, mul_one, div_div]
      congr 1
      have hpow : (4 : ℚ) ^ (n - 3) = (4 : ℚ) ^ (n - 1 - 3) * 4 := by
        have : n - 3 = (n - 1 - 3) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow]
      ring

private lemma four_pow_mul_factorial_le :
    ∀ m k : ℕ, 7 ≤ m → k < m → 4 ^ k * (m - k).factorial ≤ m.factorial := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hm hk
    by_cases hm7 : m + 1 = 7
    · have hm6 : m = 6 := by omega
      subst hm6
      interval_cases k <;> norm_num
    · have hm' : 7 ≤ m := by omega
      cases k with
      | zero => simp
      | succ k =>
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub, pow_succ', mul_assoc, Nat.factorial_succ]
        have hle := ih k hm' (by omega)
        calc 4 * (4 ^ k * (m - k).factorial)
            ≤ 4 * m.factorial := Nat.mul_le_mul_left 4 hle
          _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right _ (by omega)

private lemma mul_factorial_le_of_le :
    ∀ d x y z w : ℕ, x + y = z + w → y ≤ x → z - x = d → x ≤ z →
      x.factorial * y.factorial ≤ z.factorial * w.factorial := by
  intro d
  induction d with
  | zero =>
    intro x y z w hsum _ hdx hxz
    have hx : x = z := by omega
    have hy : y = w := by omega
    rw [hx, hy]
  | succ d ih =>
    intro x y z w hsum hyx hdx hxz
    by_cases hy0 : y = 0
    · omega
    · have h1 : x.factorial * y.factorial ≤ (x + 1).factorial * (y - 1).factorial := by
        have hy_eq : y = (y - 1) + 1 := by omega
        conv_lhs => rw [hy_eq, Nat.factorial_succ]
        rw [Nat.factorial_succ]
        have hstep : y * x.factorial ≤ (x + 1) * x.factorial :=
          Nat.mul_le_mul_right _ (by omega)
        calc x.factorial * ((y - 1 + 1) * (y - 1).factorial)
            = (y * x.factorial) * (y - 1).factorial := by rw [← hy_eq]; ring
          _ ≤ ((x + 1) * x.factorial) * (y - 1).factorial := Nat.mul_le_mul_right _ hstep
          _ = (x + 1) * x.factorial * (y - 1).factorial := rfl
      have h2 := ih (x + 1) (y - 1) z w (by omega) (by omega) (by omega) (by omega)
      exact le_trans h1 h2

private lemma mul_factorial_le_mul_factorial {x y z w : ℕ}
    (hsum : x + y = z + w) (hxz : x ≤ z) (hyz : y ≤ z) :
    x.factorial * y.factorial ≤ z.factorial * w.factorial := by
  by_cases h : y ≤ x
  · exact mul_factorial_le_of_le (z - x) x y z w hsum h rfl hxz
  · rw [mul_comm x.factorial y.factorial]
    exact mul_factorial_le_of_le (z - y) y x z w (by omega) (by omega) rfl hyz

private lemma g_large :
    ∀ n : ℕ, 14 ≤ n → g n = g ((n + 1) / 2) / (4 * ((n / 2).factorial : ℚ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn14
    have hsub : n - (n + 1) / 2 = n / 2 := by omega
    rw [← hsub]
    apply g_eq_of_min (by omega) (le_refl _) (by omega)
    intro a ha1 ha2
    rw [hsub]
    by_cases heq : a = (n + 1) / 2
    · subst heq
      rw [hsub]
    · have hlt : (n + 1) / 2 < a := by omega
      have hpos1 : (0 : ℚ) < 4 * ((n / 2).factorial : ℚ) := by
        have : (0 : ℚ) < ((n / 2).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (n / 2)
        positivity
      have hpos2 : (0 : ℚ) < 4 * ((n - a).factorial : ℚ) := by
        have : (0 : ℚ) < ((n - a).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (n - a)
        positivity
      rw [div_le_div_iff₀ hpos1 hpos2]
      by_cases ha13 : a ≤ 13
      · have hgn2 : g ((n + 1) / 2) = 1 / (6 * (4 : ℚ) ^ ((n + 1) / 2 - 3)) :=
          g_small ((n + 1) / 2) (by omega) (by omega)
        have hga : g a = 1 / (6 * (4 : ℚ) ^ (a - 3)) :=
          g_small a (by omega) ha13
        rw [hgn2, hga]
        have hnat : 4 ^ (a - (n + 1) / 2) * (n - a).factorial ≤ (n / 2).factorial := by
          have h1 := four_pow_mul_factorial_le (n / 2) (a - (n + 1) / 2) (by omega) (by omega)
          have h2 : n / 2 - (a - (n + 1) / 2) = n - a := by omega
          rwa [h2] at h1
        have hq : (4 : ℚ) ^ (a - (n + 1) / 2) * ((n - a).factorial : ℚ) ≤ ((n / 2).factorial : ℚ) := by
          exact_mod_cast hnat
        have hpow : (4 : ℚ) ^ (a - 3) =
            (4 : ℚ) ^ ((n + 1) / 2 - 3) * (4 : ℚ) ^ (a - (n + 1) / 2) := by
          rw [← pow_add]
          congr 1
          omega
        have hp1 : (0 : ℚ) < 6 * (4 : ℚ) ^ ((n + 1) / 2 - 3) := by positivity
        have hp2 : (0 : ℚ) < 6 * (4 : ℚ) ^ (a - 3) := by positivity
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_le_div_iff₀ hp1 hp2]
        rw [hpow]
        have h4 : (0 : ℚ) < 4 * (6 * (4 : ℚ) ^ ((n + 1) / 2 - 3)) := by positivity
        nlinarith
      · have ha14 : 14 ≤ a := by omega
        have hga : g a = g ((a + 1) / 2) / (4 * ((a / 2).factorial : ℚ)) := ih a ha2 ha14
        rw [hga]
        by_cases hmid : (a + 1) / 2 = (n + 1) / 2
        · -- Only possible when n = 2*k (even, k >= 8) and a = 2*k - 1
          rw [hmid]
          have hna : n - a = 1 := by omega
          have ha2_eq : n / 2 = a / 2 + 1 := by omega
          have hfac : ((n / 2).factorial : ℚ) = ((a / 2 + 1 : ℕ) : ℚ) * ((a / 2).factorial : ℚ) := by
            rw [ha2_eq, Nat.factorial_succ]
            push_cast
            ring
          rw [hna, Nat.factorial_one, Nat.cast_one, mul_one, hfac]
          have hgp : 0 < g ((n + 1) / 2) := g_pos _
          have hfa : (0 : ℚ) < ((a / 2).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (a / 2)
          have hge4 : (4 : ℚ) ≤ ((a / 2 + 1 : ℕ) : ℚ) := by exact_mod_cast (show 4 ≤ a / 2 + 1 by omega)
          field_simp
          nlinarith
        · have hle_mid : (a + 1) / 2 < (n + 1) / 2 := by omega
          have hge_mid : ((n + 1) / 2 + 1) / 2 ≤ (a + 1) / 2 := by omega
          have hgu : g ((n + 1) / 2) ≤
              g ((a + 1) / 2) / (4 * (((n + 1) / 2 - (a + 1) / 2).factorial : ℚ)) :=
            g_le_of_mem (by omega) hge_mid hle_mid
          have hfac_nat :
              (a / 2).factorial * (n - a).factorial ≤
                (n / 2).factorial * ((n + 1) / 2 - (a + 1) / 2).factorial :=
            mul_factorial_le_mul_factorial (by omega) (by omega) (by omega)
          have hfac_q :
              ((a / 2).factorial : ℚ) * ((n - a).factorial : ℚ) ≤
                ((n / 2).factorial : ℚ) * (((n + 1) / 2 - (a + 1) / 2).factorial : ℚ) := by
            exact_mod_cast hfac_nat
          have hgp : 0 < g ((a + 1) / 2) := g_pos _
          have hp_a2 : (0 : ℚ) < 4 * ((a / 2).factorial : ℚ) := by
            have : (0 : ℚ) < ((a / 2).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (a / 2)
            positivity
          have hp_d : (0 : ℚ) < 4 * (((n + 1) / 2 - (a + 1) / 2).factorial : ℚ) := by
            have : (0 : ℚ) < (((n + 1) / 2 - (a + 1) / 2).factorial : ℚ) := by
              exact_mod_cast Nat.factorial_pos _
            positivity
          calc g ((n + 1) / 2) * (4 * ((n - a).factorial : ℚ))
              ≤ (g ((a + 1) / 2) / (4 * (((n + 1) / 2 - (a + 1) / 2).factorial : ℚ))) *
                  (4 * ((n - a).factorial : ℚ)) := by
                exact mul_le_mul_of_nonneg_right hgu (le_of_lt hpos2)
            _ ≤ (g ((a + 1) / 2) / (4 * ((a / 2).factorial : ℚ))) *
                  (4 * ((n / 2).factorial : ℚ)) := by
                rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hp_d hp_a2]
                nlinarith

private lemma ceil_div_two_pow (n k : ℕ) :
    ((n + 1) / 2 + 2 ^ k - 1) / 2 ^ k = (n + 2 ^ (k + 1) - 1) / 2 ^ (k + 1) := by
  have h2k : 0 < 2 ^ k := by positivity
  have h1 : (n + 1) / 2 + 2 ^ k - 1 = (n + 2 ^ (k + 1) - 1) / 2 := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  rw [h1, Nat.div_div_eq_div_mul]
  congr 1
  ring

private lemma rni_step (n k : ℕ) :
    ((n + 1) / 2 + 2 ^ k - 1) / 2 ^ (k + 1) = (n + 2 ^ (k + 1) - 1) / 2 ^ (k + 2) := by
  have h2k : 0 < 2 ^ k := by positivity
  have h1 : (n + 1) / 2 + 2 ^ k - 1 = (n + 2 ^ (k + 1) - 1) / 2 := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  rw [h1, Nat.div_div_eq_div_mul]
  congr 1
  ring

private lemma steps_of_le {n : ℕ} (hn : n ≤ 13) : steps n = 0 := by
  rw [steps]
  simp [hn]

private lemma steps_of_gt {n : ℕ} (hn : 14 ≤ n) : steps n = 1 + steps ((n + 1) / 2) := by
  rw [steps]
  have hnot : ¬ (n ≤ 13) := by omega
  simp [hnot]

private lemma ceil_div_steps_ge_seven :
    ∀ n : ℕ, 7 ≤ n → 7 ≤ (n + 2 ^ steps n - 1) / 2 ^ steps n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h13 : n ≤ 13
    · rw [steps_of_le h13]
      simp
      omega
    · rw [steps_of_gt (by omega)]
      have hrew : 1 + steps ((n + 1) / 2) = steps ((n + 1) / 2) + 1 := by omega
      rw [hrew, ← ceil_div_two_pow]
      exact ih ((n + 1) / 2) (by omega) (by omega)

private lemma main_proof : ∀ n : ℕ, 3 ≤ n → f n = closedForm n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h3
    by_cases h13 : n ≤ 13
    · have hg := g_small n h3 h13
      unfold g at hg
      have hfn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hfeq : f n = (n.factorial : ℚ) / (6 * (4 : ℚ) ^ (n - 3)) := by
        rw [div_eq_iff hfn] at hg
        rw [hg]
        ring
      rw [hfeq, closedForm, steps_of_le h13]
      simp
    · have hn14 : 14 ≤ n := by omega
      have hgl := g_large n hn14
      unfold g at hgl
      have hfn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hfn2 : (((n + 1) / 2).factorial : ℚ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero ((n + 1) / 2)
      have hfeq : f n = (n.factorial : ℚ) * f ((n + 1) / 2) /
          ((((n + 1) / 2).factorial : ℚ) * (4 * ((n / 2).factorial : ℚ))) := by
        rw [div_eq_iff hfn] at hgl
        rw [hgl]
        field_simp
      rw [hfeq, ih ((n + 1) / 2) (by omega) (by omega)]
      unfold closedForm
      dsimp only
      set ℓ' := steps ((n + 1) / 2)
      set m' := ((n + 1) / 2 + 2 ^ ℓ' - 1) / 2 ^ ℓ'
      have hst : steps n = ℓ' + 1 := by rw [steps_of_gt hn14]; omega
      rw [hst]
      have hm_eq : (n + 2 ^ (ℓ' + 1) - 1) / 2 ^ (ℓ' + 1) = m' :=
        (ceil_div_two_pow n ℓ').symm
      rw [hm_eq]
      have hm7 : 7 ≤ m' := ceil_div_steps_ge_seven ((n + 1) / 2) (by omega)
      have hpow : (4 : ℚ) ^ (m' + (ℓ' + 1) - 3) = (4 : ℚ) ^ (m' + ℓ' - 3) * 4 := by
        have : m' + (ℓ' + 1) - 3 = (m' + ℓ' - 3) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow]
      rw [Finset.prod_range_succ']
      have h0 : (n + 2 ^ 0 - 1) / 2 ^ (0 + 1) = n / 2 := by simp
      rw [h0]
      have hprod :
          (∏ k ∈ Finset.range ℓ', (((n + 2 ^ (k + 1) - 1) / 2 ^ (k + 1 + 1)).factorial : ℚ)) =
          (∏ k ∈ Finset.range ℓ', ((((n + 1) / 2 + 2 ^ k - 1) / 2 ^ (k + 1)).factorial : ℚ)) := by
        apply Finset.prod_congr rfl
        intro k _
        rw [rni_step n k]
      rw [hprod]
      have hprod_ne :
          (∏ k ∈ Finset.range ℓ', ((((n + 1) / 2 + 2 ^ k - 1) / 2 ^ (k + 1)).factorial : ℚ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro k _
        exact_mod_cast Nat.factorial_ne_zero _
      have hfac2 : ((n / 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n / 2)
      field_simp

end OMA.P_mo_350824

theorem OMA.solution : type_of% @OMA.S_mo_350824.main := OMA.P_mo_350824.main_proof
