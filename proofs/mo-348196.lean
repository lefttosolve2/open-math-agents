import OMAStatements.S_mo_348196
import Mathlib

private lemma weakProperty_of_posUpperDensity (a : ℕ → ℕ)
    (ha : StrictMono a) (hdens : OMA.S_mo_348196.PosUpperDensity a) :
    OMA.S_mo_348196.WeakProperty a := by
  obtain ⟨c, hc, hfreq⟩ := hdens
  intro ε hε
  obtain ⟨L0, hL0⟩ := exists_nat_gt (2 / c)
  refine ⟨L0 + 1, Nat.succ_pos L0, ?_⟩
  set L : ℕ := L0 + 1
  have hcL : (2 : ℝ) < c * ((L : ℝ) + 1) := by
    have h1 : (2 : ℝ) < (L0 : ℝ) * c := (div_lt_iff₀ hc).mp hL0
    have h2 : (L0 : ℝ) < (L : ℝ) + 1 := by
      have hnat : L0 < L + 1 := by omega
      have hcast : (L0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    nlinarith
  intro N
  have hex : ∃ p : ℕ, N ≤ a p ∧ a (p + 1) - a p ≤ L := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ j : ℕ, a N + j * (L + 1) ≤ a (N + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : N ≤ a (N + j) := le_trans (Nat.le_add_right N j) (ha.id_le (N + j))
        have h2 : L < a (N + j + 1) - a (N + j) := hno (N + j) h1
        have h3 : a (N + j) + (L + 1) ≤ a (N + j + 1) := by omega
        have h4 : N + (j + 1) = N + j + 1 := by omega
        rw [h4, Nat.succ_mul]
        omega
    obtain ⟨n, hn_ge, hn_card⟩ :=
      Filter.frequently_atTop.mp hfreq ((N + 1) * (L + 1) + 1)
    have hsub :
        (Finset.range (n + 1)).filter (fun k => a k ≤ n) ⊆
          Finset.range (N + n / (L + 1) + 1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      by_cases hkN : k < N
      · exact Nat.lt_of_lt_of_le hkN (Nat.le_trans (Nat.le_add_right N _) (Nat.le_succ _))
      · have hle : (k - N) * (L + 1) ≤ n := by
          have hg := hgrow (k - N)
          have hadd : N + (k - N) = k := by omega
          rw [hadd] at hg
          omega
        have hdiv : k - N ≤ n / (L + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos L)).mpr hle
        omega
    have hcard_nat :
        ((Finset.range (n + 1)).filter (fun k => a k ≤ n)).card ≤
          N + n / (L + 1) + 1 := by
      calc
        ((Finset.range (n + 1)).filter (fun k => a k ≤ n)).card
            ≤ (Finset.range (N + n / (L + 1) + 1)).card := Finset.card_le_card hsub
        _ = N + n / (L + 1) + 1 := Finset.card_range _
    have hcard_real :
        c * (n : ℝ) ≤ (N : ℝ) + ((n / (L + 1) : ℕ) : ℝ) + 1 := by
      have hcast :
          ((((Finset.range (n + 1)).filter (fun k => a k ≤ n)).card : ℕ) : ℝ) ≤
            ((N + n / (L + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      push_cast at hcast
      linarith
    have hdiv_real : ((n / (L + 1) : ℕ) : ℝ) * ((L : ℝ) + 1) ≤ (n : ℝ) := by
      have hcast : (((n / (L + 1)) * (L + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (L + 1)
      push_cast at hcast
      exact hcast
    have hL_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hmul :
        c * (n : ℝ) * ((L : ℝ) + 1) ≤
          ((N : ℝ) + ((n / (L + 1) : ℕ) : ℝ) + 1) * ((L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hcard_real hL_pos.le
    have hge_real : ((N : ℝ) + 1) * ((L : ℝ) + 1) + 1 ≤ (n : ℝ) := by
      have hcast : (((N + 1) * (L + 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hn_ge
      push_cast at hcast
      exact hcast
    have h2n : (2 : ℝ) * (n : ℝ) ≤ c * (n : ℝ) * ((L : ℝ) + 1) := by
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    nlinarith
  obtain ⟨p, hpN, hpgap⟩ := hex
  refine ⟨p, p + 1, Nat.lt_succ_self p, hpN, ?_⟩
  have hsum :
      ((Finset.Ico p (p + 1)).filter (fun k => L < a (k + 1) - a k)).sum
        (fun k => ((a (k + 1) : ℝ) - (a k : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    have hkp : k = p := by omega
    subst hkp
    omega
  rw [hsum]
  have hdiff : (0 : ℝ) < (a (p + 1) : ℝ) - (a p : ℝ) := by
    have hlt : (a p : ℝ) < (a (p + 1) : ℝ) := by
      exact_mod_cast ha (Nat.lt_succ_self p)
    linarith
  exact mul_pos hε hdiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348196.main) :=
  fun h => h weakProperty_of_posUpperDensity
