import OMAStatements.S_arxiv_2508_18895

-- Proof against a statement another account has sent (pull request 144864); not merged yet.

open OMA.S_arxiv_2508_18895

lemma OMA.arx250818895_w (p q : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (a b r s : ℤ) :
    conformalWeight p q a b = conformalWeight p q r s ↔ |q * a - p * b| = |q * r - p * s| := by
  unfold conformalWeight
  have hne : (4 * (p : ℚ) * (q : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < p := by exact_mod_cast (by omega : (0 : ℤ) < p)
    have : (0 : ℚ) < q := by exact_mod_cast (by omega : (0 : ℤ) < q)
    positivity
  rw [div_left_inj' hne, sub_left_inj, ← sq_eq_sq_iff_abs_eq_abs]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_18895.main := by
  intro p q hp hq hcop r s _ _
  set N := |q * r - p * s| with hN
  have hN0 : 0 ≤ N := abs_nonneg _
  have hqpos : 0 < q := by omega
  have hppos : 0 < p := by omega
  -- the condition, for a point with p * b ≤ q * a
  have hcond : ∀ a b : ℤ, p * b ≤ q * a →
      (conformalWeight p q a b = conformalWeight p q r s ↔ q * a - p * b = N) := by
    intro a b hab
    rw [OMA.arx250818895_w p q hp hq, abs_of_nonneg (by linarith)]
  obtain ⟨u, v, huv⟩ := hcop
  set k := (-N * u - 1) / q with hk
  set m := (-N * u - 1) % q with hm
  have hmk : m = -N * u - 1 - q * k := Int.emod_def _ _
  have hm0 : 0 ≤ m := Int.emod_nonneg _ hqpos.ne'
  have hmq : m < q := Int.emod_lt_of_pos _ hqpos
  set a₂ := m + 1 with ha2
  set a₁ := N * v - p * k with ha1
  have hlin : q * a₁ - p * a₂ = N := by
    rw [ha1, ha2, hmk]
    linear_combination N * huv
  have ha1pos : 1 ≤ a₁ := by
    have h1 : 0 < q * a₁ := by nlinarith
    have : 0 < a₁ := pos_of_mul_pos_right h1 hqpos.le
    omega
  refine ⟨(a₁, a₂), ⟨ha1pos, by omega, by omega, by linarith, ?_⟩, ?_⟩
  · exact (hcond a₁ a₂ (by linarith)).mpr hlin
  · rintro ⟨b₁, b₂⟩ ⟨hb1, hb2, hb2q, hpb, hw⟩
    have hl2 : q * b₁ - p * b₂ = N := (hcond b₁ b₂ hpb).mp hw
    have hdiff : q * (a₁ - b₁) = p * (a₂ - b₂) := by linarith
    have hdvd : q ∣ a₂ - b₂ := by
      have h1 : q ∣ p * (a₂ - b₂) := ⟨a₁ - b₁, hdiff.symm⟩
      have hc : IsCoprime q p := (show IsCoprime p q from ⟨u, v, huv⟩).symm
      exact hc.dvd_of_dvd_mul_left h1
    have habs : |a₂ - b₂| < q := by
      rw [abs_lt]; constructor <;> omega
    have h0 : a₂ - b₂ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    have h1 : a₁ - b₁ = 0 := by
      rw [h0, mul_zero] at hdiff
      rcases mul_eq_zero.mp hdiff with h | h
      · omega
      · exact h
    simp only [Prod.mk.injEq]
    constructor <;> omega
