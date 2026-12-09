import OMAReductions.R_Erdos711_erdos_711_parts_i_R1_H1_R1

-- Reduction Erdos711.erdos_711.parts.i.R1.H1.R1.H1.R1 of step Erdos711.erdos_711.parts.i.R1.H1.R1.H1

/-!
# Prime-quotient elimination, unconditional `η ≥ 4` closure, and pure rough-interval reduction for Erdős Problem 711(i)

The target step `OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1.H1` asks that for every `η > 0` and all
sufficiently large `n`, with `y = ⌊n^(η/4)⌋`, `B = ⌈n^η⌉`, `c = ⌊n^η / (1 + log n)^2⌋`, we have
`0 < y`, `0 < c`, and every `X ≤ n`, `m : ℕ`, and prime `a ∈ (y, X]` has at least `c` multiples
`v ∈ (m, m + B * X]` that are `y`-rough.

Inside this reduction we prove unconditionally:
1. **Eventual positivity of `y` and `c`** (`pos_y_and_c_eventually`): for every `η > 0`,
   `Real.log n = o(n^(η/2))` yields `1 ≤ n^η / (1 + Real.log n)^2` and `1 ≤ n^(η/4)` eventually,
   discharging `0 < y ∧ 0 < c` unconditionally.
2. **Prime-quotient bijection / injection** (`card_multiples_rough_ge`): for every prime `a ∈ (y, X]`,
   multiplication `k ↦ a * k` injects the `y`-rough integers in `(m / a, m / a + B]` into the
   `y`-rough multiples of `a` in `(m, m + B * X]`, completely eliminating both `a` and `X`.
3. **Unconditional closure of `4 ≤ η`**: for `4 ≤ η` and `n ≥ 1`, `n ≤ y`, so no prime `a`
   satisfies `y < a ≤ X ≤ n`.

This reduces the target cleanly to pure `y`-rough integer counts in intervals `(M, M + B]` of
length `B = ⌈n^η⌉` for `0 < η < 4`, split by start position:
- `H1`: Small-start rough-integer supply (`M ≤ B`).
- `H2`: Large-start rough-integer supply (`B < M`).
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H1_R1

open Filter Finset

/-- Pure `y`-rough integer supply in intervals `(M, M + B]` for `0 < η < 4` and small starts `M ≤ B`. -/
def H1 : Prop := by
  classical
  exact ∀ η : ℝ, 0 < η → η < 4 → ∀ᶠ n : ℕ in atTop,
    let y := ⌊(n : ℝ) ^ (η / 4)⌋₊
    let B := ⌈(n : ℝ) ^ η⌉₊
    let c := ⌊(n : ℝ) ^ η / (1 + Real.log n) ^ 2⌋₊
    ∀ M : ℕ, M ≤ B →
      c ≤ ((Finset.Ioc M (M + B)).filter
        (fun k => ∀ p : ℕ, p.Prime → p ∣ k → y < p)).card

/-- Pure `y`-rough integer supply in intervals `(M, M + B]` for `0 < η < 4` and large starts `B < M`. -/
def H2 : Prop := by
  classical
  exact ∀ η : ℝ, 0 < η → η < 4 → ∀ᶠ n : ℕ in atTop,
    let y := ⌊(n : ℝ) ^ (η / 4)⌋₊
    let B := ⌈(n : ℝ) ^ η⌉₊
    let c := ⌊(n : ℝ) ^ η / (1 + Real.log n) ^ 2⌋₊
    ∀ M : ℕ, B < M →
      c ≤ ((Finset.Ioc M (M + B)).filter
        (fun k => ∀ p : ℕ, p.Prime → p ∣ k → y < p)).card

section Proof

private lemma pos_y_and_c_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      0 < ⌊(n : ℝ) ^ (η / 4)⌋₊ ∧ 0 < ⌊(n : ℝ) ^ η / (1 + Real.log n) ^ 2⌋₊ := by
  have hlog : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (η / 2)) :=
    isLittleO_log_rpow_atTop (half_pos hη)
  have hlog_ev : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (η / 2) := by
    have h1 := (Asymptotics.isLittleO_iff.mp hlog) (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with n hn hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hpow_nn : 0 ≤ (n : ℝ) ^ (η / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hpow_nn] at hn
    exact hn
  have hpow2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_ev, hpow2.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hnlog hnbig hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (η / 4) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hy_pos : 0 < ⌊(n : ℝ) ^ (η / 4)⌋₊ := Nat.floor_pos.mpr hy_ge1
  have h1log_le : 1 + Real.log (n : ℝ) ≤ (n : ℝ) ^ (η / 2) := by linarith
  have h1log_pos : 0 < 1 + Real.log (n : ℝ) := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    linarith
  have hsq : (1 + Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ η := by
    calc (1 + Real.log (n : ℝ)) ^ 2
        ≤ ((n : ℝ) ^ (η / 2)) ^ 2 := pow_le_pow_left₀ h1log_pos.le h1log_le 2
      _ = (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) := sq _
      _ = (n : ℝ) ^ η := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hdiv_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ η / (1 + Real.log (n : ℝ)) ^ 2 :=
    (le_div_iff₀ (pow_pos h1log_pos 2)).mpr (by simpa using hsq)
  exact ⟨hy_pos, Nat.floor_pos.mpr hdiv_ge1⟩

private lemma card_multiples_rough_ge {y B X m a : ℕ}
    (haX : a ≤ X) (hya : y < a) (ha : a.Prime) : by
    classical
    exact ((Finset.Ioc (m / a) (m / a + B)).filter
      (fun k => ∀ p : ℕ, p.Prime → p ∣ k → y < p)).card ≤
      ((Finset.Ioc m (m + B * X)).filter
        (fun v => a ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p)).card := by
  classical
  let S := (Finset.Ioc (m / a) (m / a + B)).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ k → y < p)
  let T := (Finset.Ioc m (m + B * X)).filter (fun v => a ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p)
  have hsub : S.image (fun k => a * k) ⊆ T := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hkI, hkR⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ioc.mp hkI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right a k, ?_⟩
    · have h1 : m < a * (m / a + 1) := by
        have hdiv := Nat.div_add_mod m a
        have hmod := Nat.mod_lt m ha.pos
        rw [Nat.mul_add, mul_one]
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left a hk_lo)
    · calc a * k ≤ a * (m / a + B) := Nat.mul_le_mul_left a hk_hi
        _ = a * (m / a) + a * B := Nat.mul_add a (m / a) B
        _ ≤ m + B * X := by
            have h1 : a * (m / a) ≤ m := Nat.mul_div_le m a
            have h2 : a * B ≤ B * X := by rw [mul_comm a B]; exact Nat.mul_le_mul_left B haX
            omega
    · intro p hp hpak
      rcases hp.dvd_mul.mp hpak with hpa | hpk
      · rwa [(Nat.prime_dvd_prime_iff_eq hp ha).mp hpa]
      · exact hkR p hp hpk
  have hinj : Set.InjOn (fun k => a * k) (S : Set ℕ) :=
    fun _ _ _ _ h => Nat.mul_left_cancel ha.pos h
  calc S.card = (S.image (fun k => a * k)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub

end Proof

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1.H1 := by
  classical
  intro h1 h2 η hη
  by_cases hbig : 4 ≤ η
  · filter_upwards [pos_y_and_c_eventually hη, eventually_ge_atTop 1] with n hpos hn1
    dsimp only
    refine ⟨hpos.1, hpos.2, fun X hX m a haX hya _ => ?_⟩
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (η / 4) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (η / 4) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    have hn_le_y : n ≤ ⌊(n : ℝ) ^ (η / 4)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hn_le
    omega
  · have hlt4 : η < 4 := lt_of_not_ge hbig
    filter_upwards [pos_y_and_c_eventually hη, h1 η hη hlt4, h2 η hη hlt4] with n hpos h1n h2n
    dsimp only at h1n h2n ⊢
    refine ⟨hpos.1, hpos.2, fun X hX m a haX hya ha => ?_⟩
    have hM : ⌊(n : ℝ) ^ η / (1 + Real.log n) ^ 2⌋₊ ≤
        ((Finset.Ioc (m / a) (m / a + ⌈(n : ℝ) ^ η⌉₊)).filter
          (fun k => ∀ p : ℕ, p.Prime → p ∣ k → ⌊(n : ℝ) ^ (η / 4)⌋₊ < p)).card := by
      by_cases hsm : m / a ≤ ⌈(n : ℝ) ^ η⌉₊
      · exact h1n (m / a) hsm
      · exact h2n (m / a) (lt_of_not_ge hsm)
    exact hM.trans (by convert card_multiples_rough_ge haX hya ha)

end OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H1_R1
