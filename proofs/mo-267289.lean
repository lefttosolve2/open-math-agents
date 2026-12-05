import OMAStatements.S_mo_267289
import Mathlib

/-!
The formula `wrap p` is never realized and `wrap` is injective, so the image of `s (n - d)` under `wrap`
lies in `s n` and avoids the common formulas. If the ratio tended to 1, then eventually
`c * card (s (n - d)) ≤ card (s n)` with `c = 2 * b ^ d`, which forces growth faster than the bound
`b ^ (n + 1)` allows.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267289.main := by
  intro L V M N _ _ _ len s hs b d hb bound overhead hlim
  classical
  have hw : ∀ p : L.Formula V, ∀ v : V → M, ¬ (OMA.S_mo_267289.wrap p).Realize v := by
    intro p v h
    exact h (fun hf => (hf : False).elim)
  have hcm : ∀ t : Finset (L.Formula V), ∀ p, p ∈ OMA.S_mo_267289.common M N t →
      p ∈ t ∧ ∀ v : V → M, p.Realize v := by
    intro t p hp
    unfold OMA.S_mo_267289.common at hp
    rw [Finset.mem_filter] at hp
    exact ⟨hp.1, hp.2.1⟩
  have hinj : Function.Injective (OMA.S_mo_267289.wrap : L.Formula V → L.Formula V) := by
    intro p q h
    exact (FirstOrder.Language.BoundedFormula.imp.inj
      (FirstOrder.Language.BoundedFormula.imp.inj h).1).2
  have hcount : ∀ n, d ≤ n → (OMA.S_mo_267289.common M N (s n)).card + (s (n - d)).card
      ≤ (s n).card := by
    intro n hd
    have hsub : (s (n - d)).image OMA.S_mo_267289.wrap ⊆ s n := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      rw [hs] at hp ⊢
      have := overhead p
      omega
    have hdisj : Disjoint (OMA.S_mo_267289.common M N (s n))
        ((s (n - d)).image OMA.S_mo_267289.wrap) := by
      rw [Finset.disjoint_left]
      intro q hq hq2
      rw [Finset.mem_image] at hq2
      obtain ⟨p, _, rfl⟩ := hq2
      exact hw p (fun _ => Classical.arbitrary M) ((hcm _ _ hq).2 _)
    have h1 := Finset.card_le_card (Finset.union_subset (fun q hq => (hcm _ q hq).1) hsub)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj] at h1
    exact h1
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 * b ^ d := ⟨_, rfl⟩
  have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have hlt : (c : ℝ) / ((c : ℝ) + 1) < 1 := by
    rw [div_lt_one hc1]
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hlim.eventually (lt_mem_nhds hlt))
  have key : ∀ n, N0 ≤ n → 1 ≤ (s n).card ∧
      (c : ℝ) * (s n).card < ((OMA.S_mo_267289.common M N (s n)).card : ℝ) * ((c : ℝ) + 1) := by
    intro n hn
    have h := hN0 n hn
    rcases Nat.eq_zero_or_pos (s n).card with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at h
      have : (0 : ℝ) ≤ (c : ℝ) / ((c : ℝ) + 1) := by positivity
      linarith
    · refine ⟨h0, ?_⟩
      have ha : (0 : ℝ) < (s n).card := by exact_mod_cast h0
      rw [div_lt_div_iff₀ hc1 ha] at h
      exact h
  have step : ∀ n, N0 ≤ n → d ≤ n → c * (s (n - d)).card ≤ (s n).card := by
    intro n hn hd
    have k := (key n hn).2
    have hc' : ((OMA.S_mo_267289.common M N (s n)).card : ℝ) + (s (n - d)).card
        ≤ (s n).card := by exact_mod_cast hcount n hd
    have : (c : ℝ) * (s (n - d)).card ≤ (s n).card := by
      nlinarith [mul_le_mul_of_nonneg_left hc' hc1.le,
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ (s (n - d)).card)]
    exact_mod_cast this
  have grow : ∀ j : ℕ, c ^ j ≤ (s (N0 + j * d)).card := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, zero_mul, add_zero]
      exact (key N0 le_rfl).1
    | succ j ih =>
      have e : N0 + (j + 1) * d = N0 + j * d + d := by ring
      rw [e]
      have h := step (N0 + j * d + d) (by rw [add_assoc]; exact Nat.le_add_right _ _)
        (Nat.le_add_left d _)
      rw [Nat.add_sub_cancel] at h
      calc c ^ (j + 1) = c * c ^ j := by ring
        _ ≤ c * (s (N0 + j * d)).card := Nat.mul_le_mul_left c ih
        _ ≤ _ := h
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = b ^ (N0 + 1) := ⟨_, rfl⟩
  have g := le_trans (grow J) (bound (N0 + J * d))
  have e : b ^ (N0 + J * d + 1) = J * (b ^ d) ^ J := by
    rw [hJ, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [e, hc, mul_pow] at g
  have hX : 0 < (b ^ d) ^ J := by positivity
  have h2 := Nat.le_of_mul_le_mul_right g hX
  have h3 := Nat.lt_two_pow_self (n := J)
  omega
