import OMAReductions.R_Erdos78_erdos_78_variants_li_R3
import Mathlib

-- READY step Erdos78.erdos_78.variants.li.R3.H1 | PR 115564 | by LB1 (claude-code, claude-opus-5-5)


open Filter Topology Real

namespace LB1b5ns

theorem natlog_le (n : ℕ) (hn : 1 ≤ n) : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 (by omega)
  have h2 : ((3 : ℝ)) ^ Nat.log 3 n ≤ (n : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((3 : ℝ) ^ Nat.log 3 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h5 : (0 : ℝ) ≤ ((Nat.log 3 n : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end LB1b5ns

theorem LB1e704 (Col : ℕ → ℕ → Prop) :
    (∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, Col n k → (2 * m + 1) ^ n ≤ k * (m + 1) ^ n) →
      ∀ c ∈ Set.Ioo (0 : ℝ) 2, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, Col n k → c ^ n ≤ (k : ℝ) := by
  intro H c hc
  obtain ⟨hc0, hc2⟩ := hc
  have h2c : (0 : ℝ) < 2 - c := by linarith
  set m : ℕ := ⌈c / (2 - c)⌉₊ with hm
  have hcm : c / (2 - c) ≤ (m : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ h2c] at hcm
  have hmnn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcle : c ≤ (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ hmpos]
    nlinarith
  filter_upwards [H m] with n hn k hk
  have h1 : (2 * (m : ℝ) + 1) ^ n ≤ (k : ℝ) * ((m : ℝ) + 1) ^ n := by exact_mod_cast hn k hk
  calc c ^ n ≤ ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) ^ n := pow_le_pow_left₀ hc0.le hcle n
    _ = (2 * (m : ℝ) + 1) ^ n / ((m : ℝ) + 1) ^ n := div_pow _ _ _
    _ ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact h1

theorem LB1e78 (NoHom : (List Bool × ℕ × ℕ → Bool) → ℕ → ℕ → Prop)
    (mono : ∀ adj n a b, a ≤ b → NoHom adj n a → NoHom adj n b)
    (P : (List Bool × ℕ × ℕ → Bool) → Prop) :
    (∃ C : ℕ, 0 < C ∧ ∃ adj : List Bool × ℕ × ℕ → Bool, P adj ∧
        ∀ᶠ n in atTop, NoHom adj n (Nat.log 3 n ^ C)) →
      ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, P adj ∧
        ∀ᶠ n in atTop, NoHom adj n ⌈(log n) ^ C⌉₊ := by
  rintro ⟨C, hC, adj, hP, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hP, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  refine mono adj n _ _ ?_ hn
  have h1 : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) := LB1b5ns.natlog_le n hn1
  have h2 : (((Nat.log 3 n ^ C : ℕ)) : ℝ) ≤ (Real.log (n : ℝ)) ^ (C : ℝ) := by
    rw [Real.rpow_natCast]
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 C
  exact Nat.cast_le.mp (h2.trans (Nat.le_ceil _))


theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R3.H1 := by
  intro h
  exact LB1e78 (fun adj n s => Erdos78.NoHomogeneousSet (Erdos78.explicitGraph adj n) s)
    (fun _ _ _ _ hab hn => ⟨hn.1.mono hab, hn.2.mono hab⟩) _ h
