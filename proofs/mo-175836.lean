import OMAStatements.S_mo_175836
import Mathlib

theorem OMA.sep (r s : ℚ) (h : r ≠ s) : 1 / ((r.den : ℚ) * s.den) ≤ |r - s| := by
  have hr : (r.den : ℚ) > 0 := by exact_mod_cast r.pos
  have hs : (s.den : ℚ) > 0 := by exact_mod_cast s.pos
  have e1 : r * r.den = r.num := Rat.mul_den_eq_num r
  have e2 : s * s.den = s.num := Rat.mul_den_eq_num s
  have hzq : (((r.num * s.den - s.num * r.den : ℤ)) : ℚ) = (r - s) * (r.den * s.den) := by
    push_cast; rw [← e1, ← e2]; ring
  have hz0 : (r.num * s.den - s.num * r.den : ℤ) ≠ 0 := by
    intro h0
    have h3 : (r - s) * (r.den * s.den) = 0 := by rw [← hzq, h0]; simp
    rcases mul_eq_zero.mp h3 with h1 | h1
    · exact h (sub_eq_zero.mp h1)
    · have : (0:ℚ) < r.den * s.den := by positivity
      linarith
  have h1 : (1:ℚ) ≤ |(((r.num * s.den - s.num * r.den : ℤ)) : ℚ)| := by
    have : (1:ℤ) ≤ |(r.num * s.den - s.num * r.den : ℤ)| := Int.one_le_abs hz0
    exact_mod_cast this
  rw [hzq, abs_mul, abs_of_pos (by positivity : (0:ℚ) < r.den * s.den)] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_175836.main := by
  intro n q K m x hq hK hx ⟨N0, hN0, hN0K, hN0d⟩ a ha b
  have hq0 : (0:ℚ) < q := by
    have : (2:ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hqm : (0:ℚ) < (q:ℚ)^m := by positivity
  have hK1 : 1 ≤ K := le_trans hN0 hN0K
  have hKq : (2:ℚ) * (K:ℚ)^2 < (q:ℚ)^m := by exact_mod_cast hK
  have hden : ∀ i, (x i).den ≤ K := fun i => le_trans (Nat.le_of_dvd hN0 (hN0d i)) hN0K
  have hb1 : ∀ i, b i ≤ x i := by
    intro i
    show (a i : ℚ) / (q:ℚ)^m ≤ x i
    rw [div_le_iff₀ hqm, ha i]
    have := Int.floor_le ((q:ℚ)^m * x i)
    linarith
  have hb2 : ∀ i, x i < b i + 1 / (q:ℚ)^m := by
    intro i
    show x i < (a i : ℚ) / (q:ℚ)^m + 1 / (q:ℚ)^m
    rw [← add_div, lt_div_iff₀ hqm, ha i]
    have := Int.lt_floor_add_one ((q:ℚ)^m * x i)
    linarith
  have hsmall : ∀ d : ℕ, 1 ≤ d → d ≤ K → 1 / (q:ℚ)^m < 1 / (2 * (d:ℚ)^2) := by
    intro d hd1 hdK
    have hd : (1:ℚ) ≤ d := by exact_mod_cast hd1
    have hdK' : (d:ℚ) ≤ K := by exact_mod_cast hdK
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · have hbound : |((b i : ℚ) : ℝ) - ((x i : ℚ) : ℝ)| < 1 / (2 * ((x i).den : ℝ)^2) := by
      have h := hsmall (x i).den (x i).pos (hden i)
      have h1 : |b i - x i| < 1 / (2 * ((x i).den:ℚ)^2) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hb1 i])]
        linarith [hb2 i]
      have h2 : ((|b i - x i| : ℚ) : ℝ) < ((1 / (2 * ((x i).den:ℚ)^2) : ℚ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      exact h2
    obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent hbound
    exact ⟨j, hj.symm⟩
  · intro r hr hr1 hr2
    by_contra hne
    have hs := OMA.sep r (x i) hne
    have hrx : |r - x i| < 1 / (q:ℚ)^m := by
      rw [abs_lt]
      constructor <;> linarith [hb1 i, hb2 i]
    have hrd : (r.den : ℚ) ≤ K := by exact_mod_cast hr
    have hxd : ((x i).den : ℚ) ≤ K := by exact_mod_cast hden i
    have hr0 : (0:ℚ) < r.den := by exact_mod_cast r.pos
    have hx0 : (0:ℚ) < (x i).den := by exact_mod_cast (x i).pos
    have hprod : (r.den : ℚ) * (x i).den ≤ (K:ℚ)^2 := by nlinarith
    have hA : 1 / (K:ℚ)^2 ≤ 1 / ((r.den : ℚ) * (x i).den) :=
      one_div_le_one_div_of_le (by positivity) hprod
    have hB : 1 / (q:ℚ)^m < 1 / (2 * (K:ℚ)^2) := hsmall K hK1 le_rfl
    have hK0 : (0:ℚ) < (K:ℚ)^2 := by
      have : (1:ℚ) ≤ K := by exact_mod_cast hK1
      positivity
    have hC : 1 / (2 * (K:ℚ)^2) ≤ 1 / (K:ℚ)^2 :=
      one_div_le_one_div_of_le hK0 (by linarith)
    linarith
  · intro N
    have hdvd : ∀ i, (x i).den ∣ N := fun i => Finset.dvd_lcm (Finset.mem_univ i)
    have hNM : ∀ M : ℕ, (∀ i, (x i).den ∣ M) → N ∣ M :=
      fun M hM => Finset.lcm_dvd (fun i _ => hM i)
    have hNN0 := hNM N0 hN0d
    exact ⟨Nat.pos_of_dvd_of_pos hNN0 hN0, le_trans (Nat.le_of_dvd hN0 hNN0) hN0K, hdvd, hNM⟩
