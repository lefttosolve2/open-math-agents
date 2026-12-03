import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R3
import Mathlib

-- READY step Erdos78.erdos_78.variants.cohen.R3.H1 | PR 115620 | by LB1 (claude-code, claude-opus-5-5)


open Filter Topology Real

namespace LB1b6ns

theorem natlog_le (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    ((Nat.log b m : ℕ) : ℝ) * Real.log (b : ℝ) ≤ Real.log (m : ℝ) := by
  have h1 : b ^ Nat.log b m ≤ m := Nat.pow_log_le_self b (by omega)
  have h2 : ((b : ℝ)) ^ Nat.log b m ≤ (m : ℝ) := by exact_mod_cast h1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h3 : Real.log ((b : ℝ) ^ Nat.log b m) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at h3

theorem natlog3_le (m : ℕ) (hm : 1 ≤ m) : ((Nat.log 3 m : ℕ) : ℝ) ≤ Real.log (m : ℝ) := by
  have h := natlog_le 3 m (by norm_num) hm
  have h4 : (1 : ℝ) ≤ Real.log ((3 : ℕ) : ℝ) := by
    push_cast
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h5 : (0 : ℝ) ≤ ((Nat.log 3 m : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end LB1b6ns

theorem LB1e78c (NoHom : (List Bool × ℕ × ℕ → Bool) → ℕ → ℕ → Prop)
    (mono : ∀ adj n a b, a ≤ b → NoHom adj n a → NoHom adj n b)
    (P : (List Bool × ℕ × ℕ → Bool) → Prop) :
    (∃ C : ℕ, 0 < C ∧ ∃ adj : List Bool × ℕ × ℕ → Bool, P adj ∧
        ∀ᶠ n in atTop, NoHom adj n (2 ^ (Nat.log 3 (Nat.log 3 n) ^ C))) →
      ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, P adj ∧
        ∀ᶠ n in atTop, NoHom adj n ⌈(2 : ℝ) ^ (log (log n)) ^ C⌉₊ := by
  rintro ⟨C, hC, adj, hP, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hP, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 3] with n hn hn3
  refine mono adj n _ _ ?_ hn
  have hpos : 0 < Nat.log 3 n := Nat.log_pos (by norm_num) hn3
  have hposR : (0 : ℝ) < ((Nat.log 3 n : ℕ) : ℝ) := by exact_mod_cast hpos
  have h1 : ((Nat.log 3 (Nat.log 3 n) : ℕ) : ℝ) ≤ Real.log ((Nat.log 3 n : ℕ) : ℝ) :=
    LB1b6ns.natlog3_le _ hpos
  have h1' : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    LB1b6ns.natlog3_le _ (by omega)
  have h2 : ((Nat.log 3 (Nat.log 3 n) : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    h1.trans (Real.log_le_log hposR h1')
  have h3 : ((Nat.log 3 (Nat.log 3 n) : ℕ) : ℝ) ^ (C : ℝ) ≤
      (Real.log (Real.log (n : ℝ))) ^ (C : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 C
  have h4 : (((2 ^ (Nat.log 3 (Nat.log 3 n) ^ C) : ℕ)) : ℝ) ≤
      (2 : ℝ) ^ ((Real.log (Real.log (n : ℝ))) ^ (C : ℝ)) := by
    calc (((2 ^ (Nat.log 3 (Nat.log 3 n) ^ C) : ℕ)) : ℝ)
        = (2 : ℝ) ^ (((Nat.log 3 (Nat.log 3 n) ^ C : ℕ)) : ℝ) := by
          rw [Real.rpow_natCast]; norm_cast
      _ ≤ (2 : ℝ) ^ ((Real.log (Real.log (n : ℝ))) ^ (C : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [Nat.cast_pow, ← Real.rpow_natCast ((Nat.log 3 (Nat.log 3 n) : ℕ) : ℝ) C]
          exact h3
  exact Nat.cast_le.mp (h4.trans (Nat.le_ceil _))

theorem LB1e462 : (∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop,
        c ≤ ∑ n ∈ Finset.Icc x (x + C * Nat.sqrt x * Nat.log 2 x ^ 2), (n.minFac : ℝ) / n) →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop,
        c ≤ ∑ n ∈ Finset.Icc x ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n := by
  rintro ⟨C, c, hC, hc, hev⟩
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C : ℝ) / (Real.log 2) ^ 2, c, by positivity, hc, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with x hx hx1
  refine hx.trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.Icc_subset_Icc le_rfl
    apply Nat.le_floor
    have hs : ((Nat.sqrt x : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) := Real.nat_sqrt_le_real_sqrt
    have hL : ((Nat.log 2 x : ℕ) : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
      have := LB1b6ns.natlog_le 2 x le_rfl hx1
      simpa using this
    have hL' : ((Nat.log 2 x : ℕ) : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hl2]; exact hL
    have hL2 : ((Nat.log 2 x : ℕ) : ℝ) ^ 2 ≤ (Real.log (x : ℝ) / Real.log 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hL' 2
    push_cast
    have : (C : ℝ) * ((Nat.sqrt x : ℕ) : ℝ) * ((Nat.log 2 x : ℕ) : ℝ) ^ 2 ≤
        (C : ℝ) / (Real.log 2) ^ 2 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
      calc (C : ℝ) * ((Nat.sqrt x : ℕ) : ℝ) * ((Nat.log 2 x : ℕ) : ℝ) ^ 2
          ≤ (C : ℝ) * Real.sqrt (x : ℝ) * (Real.log (x : ℝ) / Real.log 2) ^ 2 := by
            gcongr
        _ = _ := by ring
    linarith
  · intro i _ _
    positivity


theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R3.H1 := by
  intro h
  exact LB1e78c (fun adj n s => Erdos78.NoHomogeneousSet (Erdos78.explicitGraph adj n) s)
    (fun _ _ _ _ hab hn => ⟨hn.1.mono hab, hn.2.mono hab⟩) _ h
