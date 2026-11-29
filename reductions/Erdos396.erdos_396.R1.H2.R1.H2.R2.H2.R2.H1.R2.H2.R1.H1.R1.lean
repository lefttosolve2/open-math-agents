import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1

/-!
Eliminate `t.centralBinom` in the `k = 3` regime (`t < N < p ^ 3`, `36 * C < p`, `p ∣ t`)
via Legendre's formula on `(2 * t)! / (t!)^2`:
- `dvd_centralBinom_of_carry_k3`: for any prime `p` with `0 < t < p ^ 3` and `p ∣ t`, either carry
  inequality `p ^ 2 ≤ 2 * (t % p ^ 2)` or `p ^ 3 ≤ 2 * t` implies `1 ≤ padicValNat p t.centralBinom`
  and hence `p ∣ t.centralBinom`.
- `H1`: positive-density 18-consecutive run bound with `centralBinom` eliminated for `4 * p ≤ N`.
- `H2`: `o(N)` exception count for runs hitting a large prime `N < 4 * p`.
-/

-- Credit: @konradber11-png

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H1_R1

open Finset
open scoped Classical

private lemma dvd_centralBinom_of_carry_k3 {t p : ℕ}
    (hp : p.Prime) (ht_pos : 0 < t) (htp3 : t < p ^ 3)
    (hpt : p ∣ t) (hcarry : p ^ 2 ≤ 2 * (t % p ^ 2) ∨ p ^ 3 ≤ 2 * t) :
    p ∣ t.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_mul : t.centralBinom * t.factorial * t.factorial = (2 * t).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)
    have hsub : 2 * t - t = t := by omega
    rw [hsub, ← Nat.centralBinom_eq_two_mul_choose] at h1
    exact h1
  have hcb_ne : t.centralBinom ≠ 0 := Nat.centralBinom_ne_zero t
  have hfac_ne : t.factorial ≠ 0 := Nat.factorial_ne_zero t
  have hval_eq :
      padicValNat p t.centralBinom + padicValNat p t.factorial + padicValNat p t.factorial =
      padicValNat p (2 * t).factorial := by
    rw [← hcb_mul, padicValNat.mul (mul_ne_zero hcb_ne hfac_ne) hfac_ne,
      padicValNat.mul hcb_ne hfac_ne]
  have hp2_pos : 0 < p ^ 2 := by positivity
  have hp3_pos : 0 < p ^ 3 := by positivity
  have h2t_pos : 0 < 2 * t := by omega
  have hle_p4 : 2 * p ^ 3 ≤ p * p ^ 3 := Nat.mul_le_mul_right (p ^ 3) hp.two_le
  have hp4_eq : p * p ^ 3 = p ^ 4 := by ring
  have h2t_lt_p4 : 2 * t < p ^ 4 := by omega
  have hlog_t : Nat.log p t < 3 := Nat.log_lt_of_lt_pow ht_pos.ne' htp3
  have hlog_2t : Nat.log p (2 * t) < 4 := Nat.log_lt_of_lt_pow h2t_pos.ne' h2t_lt_p4
  have hval_t : padicValNat p t.factorial = t / p + t / p ^ 2 := by
    rw [padicValNat_factorial hlog_t]
    have hsum : ∑ i ∈ Ico 1 3, t / p ^ i = t / p ^ 1 + t / p ^ 2 := by
      rw [show Ico 1 3 = {1, 2} by decide]
      simp
    rw [hsum, pow_one]
  have hval_2t : padicValNat p (2 * t).factorial =
      (2 * t) / p + (2 * t) / p ^ 2 + (2 * t) / p ^ 3 := by
    rw [padicValNat_factorial hlog_2t]
    have hsum2 : ∑ i ∈ Ico 1 3, (2 * t) / p ^ i = (2 * t) / p ^ 1 + (2 * t) / p ^ 2 := by
      rw [show Ico 1 3 = {1, 2} by decide]
      simp
    have hmem3 : (3 : ℕ) ∉ Ico 1 3 := by decide
    have hico4 : Ico 1 4 = insert 3 (Ico 1 3) := by decide
    rw [hico4, sum_insert hmem3, hsum2, pow_one]
    omega
  have hdiv1 : (2 * t) / p = 2 * (t / p) := by
    obtain ⟨q, rfl⟩ := hpt
    rw [Nat.mul_div_cancel_left q hp.pos, show 2 * (p * q) = p * (2 * q) by ring,
      Nat.mul_div_cancel_left (2 * q) hp.pos]
  have hmod_eq : 2 * t = 2 * (t % p ^ 2) + p ^ 2 * (2 * (t / p ^ 2)) := by
    have := Nat.mod_add_div t (p ^ 2)
    nlinarith
  have hdiv2 : (2 * t) / p ^ 2 = (2 * (t % p ^ 2)) / p ^ 2 + 2 * (t / p ^ 2) := by
    rw [hmod_eq, Nat.add_mul_div_left _ _ hp2_pos]
  have hpos : 1 ≤ padicValNat p t.centralBinom := by
    rcases hcarry with hmod | hc3
    · have hc2 : 1 ≤ (2 * (t % p ^ 2)) / p ^ 2 := Nat.div_pos hmod hp2_pos
      rw [hval_t, hval_2t, hdiv1, hdiv2] at hval_eq
      omega
    · have hc3' : 1 ≤ (2 * t) / p ^ 3 := Nat.div_pos hc3 hp3_pos
      rw [hval_t, hval_2t, hdiv1, hdiv2] at hval_eq
      omega
  by_contra hndvd
  have h0 : padicValNat p t.centralBinom = 0 := padicValNat.eq_zero_of_not_dvd hndvd
  omega

def H1 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L,
    3 * N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 36 * C < p →
        N < p ^ 3 → 4 * p ≤ N → p ∣ t → (p ^ 2 ≤ 2 * (t % p ^ 2) ∨ p ^ 3 ≤ 2 * t))).card

def H2 : Prop :=
  ∀ C : ℕ, 2 ≤ C → ∃ L₀ : ℕ, ∀ N ≥ L₀,
    C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∃ t ∈ Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨C, hC2, hC⟩ := h1
  obtain ⟨L₀, hL₀⟩ := h2 C hC2
  refine ⟨C, hC2, ?_⟩
  intro L
  obtain ⟨N, hNge, hNgood⟩ := hC (max L L₀)
  refine ⟨N, le_trans (le_max_left L L₀) hNge, ?_⟩
  let S := (range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
    ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 36 * C < p →
      N < p ^ 3 → 4 * p ≤ N → p ∣ t → (p ^ 2 ≤ 2 * (t % p ^ 2) ∨ p ^ 3 ≤ 2 * t))
  let B := (range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
    ∃ t ∈ Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)
  let T := (range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
    ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 36 * C < p →
      N < p ^ 3 → p ∣ t → p ∣ t.centralBinom)
  have hsub : S \ B ⊆ T := by
    intro m hm
    rw [mem_sdiff] at hm
    rcases hm with ⟨hmS, hmB⟩
    simp only [S, mem_filter] at hmS
    rcases hmS with ⟨hmR, h9, hm9, hmed⟩
    simp only [T, mem_filter]
    refine ⟨hmR, h9, hm9, ?_⟩
    intro t ht p hp hCp hNp3 hpt
    have h4p : 4 * p ≤ N := by
      by_contra hgt
      apply hmB
      simp only [B, mem_filter]
      exact ⟨hmR, h9, hm9, t, ht, p, hp, by omega, hpt⟩
    have hcarry : p ^ 2 ≤ 2 * (t % p ^ 2) ∨ p ^ 3 ≤ 2 * t :=
      hmed t ht p hp hCp hNp3 h4p hpt
    have ht_pos : 0 < t := by
      have hlo := (mem_Icc.mp ht).1
      omega
    have htp3 : t < p ^ 3 := by
      have hhi := (mem_Icc.mp ht).2
      omega
    exact dvd_centralBinom_of_carry_k3 hp ht_pos htp3 hpt hcarry
  have hcard1 : S.card ≤ (S \ B).card + B.card := by
    have hu : S ⊆ (S \ B) ∪ B := by
      intro x hx
      by_cases hxb : x ∈ B
      · exact mem_union_right _ hxb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
    exact le_trans (card_le_card hu) (card_union_le _ _)
  have hcard2 : (S \ B).card ≤ T.card := card_le_card hsub
  have hB : C * B.card ≤ N := hL₀ N (le_trans (le_max_right L L₀) hNge)
  have hS : 3 * N < C * S.card := hNgood
  have hmul : C * S.card ≤ C * T.card + C * B.card := by
    calc C * S.card ≤ C * (T.card + B.card) := Nat.mul_le_mul_left C (by omega)
      _ = C * T.card + C * B.card := Nat.mul_add C T.card B.card
  change 2 * N < C * T.card
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H1_R1
