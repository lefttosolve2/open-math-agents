import OMAReductions.R_oeis_a186254_R1

-- Reduction oeis-a186254.R1.H2.R2 of step oeis-a186254.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a186254_R1_H2_R2

open OMA.S_oeis_a186254 Finset

/-- Sparsity of the decrements larger than one between consecutive zeros. -/
def H1 : Prop := ∀ b n : ℕ, 2 ≤ b → b < n → u 2 b = 0 → u 2 n = 0 →
    (∀ k, b < k → k < n → u 2 k ≠ 0) →
    6 * (∑ k ∈ Ico (b+1) n, if Nat.gcd (u 2 k) (2*k+1) = 1 then 0 else 1) ≤
      Nat.sqrt (2*b+1)

/-- Control only the part of each excess decrement above the square-root scale. -/
def H2 : Prop := ∀ b n : ℕ, 2 ≤ b → b < n → u 2 b = 0 → u 2 n = 0 →
    (∀ k, b < k → k < n → u 2 k ≠ 0) →
    12 * (∑ k ∈ Ico (b+1) n, (Nat.gcd (u 2 k) (2*k+1) - 1 - Nat.sqrt (2*b+1))) ≤
      2*b+1

lemma excess (s : Finset ℕ) (d : ℕ → ℕ) (P : ℕ)
    (hc : 6 * (∑ k ∈ s, if d k = 1 then 0 else 1) ≤ P.sqrt)
    (ht : 12 * (∑ k ∈ s, (d k - 1 - P.sqrt)) ≤ P) :
    4 * (∑ k ∈ s, (d k - 1)) ≤ P := by
  have h : (∑ k ∈ s, (d k - 1)) ≤
      (∑ k ∈ s, if d k = 1 then 0 else 1) * P.sqrt + ∑ k ∈ s, (d k - 1 - P.sqrt) := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    split <;> simp <;> omega
  have hh := (Nat.mul_le_mul_right P.sqrt hc).trans (Nat.sqrt_le P)
  rw [mul_assoc] at hh
  omega

lemma step (k : ℕ) (hk : 1 ≤ k) : u 2 (k+1) =
    ((u 2 k : ℤ) - (Nat.gcd (u 2 k) (2*k+1) : ℤ)).natAbs := by
  obtain _ | k := k
  · omega
  rw [u, show 2 * (k+2) - 1 = 2*(k+1)+1 by omega]

/-- The quantity Q = 2k+1+2u(k) stays constant during unit steps, as in
M. F. Hasler's OEIS wiki article on Rowland-Cloitre sequences, Proposition 1.
Keep the length r of the current unit run. A jump d terminates a run of
length < d, so these steps together cost at most 5(d-1)/2. -/
lemma charge (b : ℕ) (hb : 2 ≤ b) (hz : u 2 b = 0) (n : ℕ) (hbn : b+1 ≤ n)
    (hpos : ∀ k, b < k → k < n → u 2 k ≠ 0) :
    2*n+1+2*u 2 n ≤ 3*(2*b+1)+2 ∧
    ∃ r : ℕ, 2*(2*b+1) ≤ 2*u 2 n + 2*r +
      5 * (∑ k ∈ Ico (b+1) n, (Nat.gcd (u 2 k) (2*k+1) - 1)) ∧
      ∀ i, 1 ≤ i → i ≤ r → ∀ d : ℕ, 1 < d → d ∣ u 2 n + i → ¬ d ∣ 2*n+1+2*u 2 n := by
  induction n, hbn using Nat.le_induction with
  | base =>
    have h : u 2 (b+1) = 2*b+1 := by
      rw [step b (by omega), hz, Nat.gcd_zero_left, Nat.cast_zero, zero_sub,
        Int.natAbs_neg, Int.natAbs_natCast]
    rw [h]
    refine ⟨by omega, 0, by omega, ?_⟩
    intro i hi hi'
    omega
  | succ k hk ih =>
    obtain ⟨hq, r, hc, hr⟩ := ih (fun j hj hjk => hpos j hj (by omega))
    let d := Nat.gcd (u 2 k) (2*k+1)
    have hu : 0 < u 2 k := Nat.pos_of_ne_zero (hpos k hk (by omega))
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hu
    have ha : d ∣ u 2 k := Nat.gcd_dvd_left _ _
    have hb' : d ∣ 2*k+1 := Nat.gcd_dvd_right _ _
    have hs : u 2 (k+1) = u 2 k - d := by
      rw [step k (by omega), Int.natAbs_natCast_sub_natCast_of_ge (Nat.le_of_dvd hu ha)]
    have hsum : u 2 (k+1) + d = u 2 k := hs ▸ Nat.sub_add_cancel (Nat.le_of_dvd hu ha)
    rw [sum_Ico_succ_top hk]
    refine ⟨by omega, ?_⟩
    change ∃ t : ℕ, 2*(2*b+1) ≤ 2*u 2 (k+1) + 2*t +
      5 * ((∑ j ∈ Ico (b+1) k, (Nat.gcd (u 2 j) (2*j+1) - 1)) + (d-1)) ∧ _
    by_cases h1 : d = 1
    · have he : 2*(k+1)+1+2*u 2 (k+1) = 2*k+1+2*u 2 k := by omega
      refine ⟨r+1, by omega, ?_⟩
      intro i hi hit p hp hpu hpq
      rw [he] at hpq
      by_cases h : i = 1
      · rw [show u 2 (k+1) + i = u 2 k by omega] at hpu
        have hp' := (Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd hpu 2)).mpr hpq
        have hpd : p ∣ d := Nat.dvd_gcd hpu hp'
        have := Nat.le_of_dvd hd hpd
        omega
      · apply hr (i-1) (by omega) (by omega) p hp _ hpq
        rwa [show u 2 k + (i-1) = u 2 (k+1) + i by omega]
    · have h3 : 3 ≤ d := by
        by_contra! h
        rw [show d = 2 by omega] at hb'
        omega
      have hrd : r < d := by
        by_contra! h
        exact hr d hd h d (by omega) (dvd_add ha (dvd_refl d))
          (dvd_add hb' (Nat.dvd_mul_left_of_dvd ha 2))
      refine ⟨0, by omega, ?_⟩
      intro i hi hi'
      omega

set_option maxRecDepth 4000 in
lemma initial : ∀ n : Fin 35, 1 ≤ n.val → u 2 n.val = 0 → (2*n.val+1).Prime := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1.H2 := by
  intro h1 h2 n hn hz
  by_cases h : n < 35
  · exact initial ⟨n,h⟩ hn hz
  let b := Nat.findGreatest (fun k => u 2 k = 0) (n-1)
  have htwo : u 2 2 = 0 := by decide
  have hb : 2 ≤ b := Nat.le_findGreatest (by omega) htwo
  have hbz : u 2 b = 0 := Nat.findGreatest_spec (P := fun k => u 2 k = 0)
    (show 2 ≤ n-1 by omega) htwo
  have hbn : b < n := Nat.lt_of_le_of_lt (Nat.findGreatest_le (P := fun k => u 2 k = 0)
    (n-1)) (by omega)
  have hp : ∀ k, b < k → k < n → u 2 k ≠ 0 := by
    intro k hk hkn
    exact Nat.findGreatest_is_greatest (P := fun k => u 2 k = 0) (n := n-1) hk (by omega)
  have he := excess (Ico (b+1) n) (fun k => Nat.gcd (u 2 k) (2*k+1)) (2*b+1)
    (h1 b n hb hbn hbz hz hp) (h2 b n hb hbn hbz hz hp)
  obtain ⟨hq,r,hr,ht⟩ := charge b hb hbz n hbn hp
  rw [hz] at hq hr ht
  by_contra hc
  let p := (2*n+1).minFac
  have hps : p^2 ≤ 2*n+1 := Nat.minFac_sq_le_self (by omega) hc
  have hpr : p ≤ r := by
    by_contra! hg
    have hlarge : 23 ≤ 2*b+1 := by omega
    have hmul : 3*(2*b+1) ≤ 8*p := by omega
    nlinarith [Nat.mul_self_le_mul_self hmul, Nat.mul_le_mul_left (2*b+1) hlarge]
  have hpp : 1 < p := (Nat.minFac_prime (by omega : 2*n+1 ≠ 1)).one_lt
  exact ht p hpp.le hpr p hpp (by simp) (by simpa using Nat.minFac_dvd (2*n+1))

end OMA.R_oeis_a186254_R1_H2_R2
