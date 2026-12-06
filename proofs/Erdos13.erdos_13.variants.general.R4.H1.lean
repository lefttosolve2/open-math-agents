import OMAReductions.R_Erdos13_erdos_13_variants_general_R4

-- Proof of Erdos13.erdos_13.variants.general.R4.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos13.erdos_13.variants.general.R4.H1`

Proves:
1. `r = 0`: Since `∑ i : Fin 0, b i = 0` and `a ∣ 0` always holds, `A` must be empty.
2. `r = 1`: Every primitive subset `A ⊆ Icc 1 N` satisfies `2 * A.card ≤ N + 1`, proved via the
   elementary odd-part decomposition `a = 2^k * oddPart a`: `oddPart` maps `A` injectively into
   `{m ∈ Icc 1 N | m % 2 = 1}`, which has cardinality `(N + 1) / 2`.
3. Pure-`ℕ` to `ℝ` slack bridge `(r + 1) * c ≤ N + K → (c : ℝ) ≤ (N : ℝ) / (r + 1) + K`.
-/

namespace OMA.P_Erdos13_erdos_13_variants_general_R4_H1

open Finset

def oddPart (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n
termination_by n
decreasing_by
  omega

lemma oddPart_spec (n : ℕ) (hn : 1 ≤ n) :
    oddPart n % 2 = 1 ∧ 1 ≤ oddPart n ∧ oddPart n ≤ n ∧ ∃ k : ℕ, n = 2 ^ k * oddPart n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [oddPart]
    have hn0 : n ≠ 0 := by omega
    rw [dif_neg hn0]
    by_cases hev : n % 2 = 0
    · rw [if_pos hev]
      have hhalf_pos : 1 ≤ n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨hmod, hge, hle, k, hk⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨hmod, hge, by omega, k + 1, ?_⟩
      have h2 : n = 2 * (n / 2) := by omega
      calc n = 2 * (n / 2) := h2
        _ = 2 * (2 ^ k * oddPart (n / 2)) := congrArg (2 * ·) hk
        _ = 2 ^ (k + 1) * oddPart (n / 2) := by ring
    · rw [if_neg hev]
      exact ⟨by omega, hn, le_rfl, 0, by simp⟩

lemma card_odd_Icc_eq (N : ℕ) :
    ((Icc 1 N).filter (fun m => m % 2 = 1)).card = (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, filter_insert]
    by_cases hodd : (N + 1) % 2 = 1
    · rw [if_pos hodd]
      have hnotmem : N + 1 ∉ (Icc 1 N).filter (fun m => m % 2 = 1) := by
        simp only [mem_filter, mem_Icc]; omega
      rw [card_insert_of_notMem hnotmem, ih]
      omega
    · rw [if_neg hodd, ih]
      omega

lemma r_zero (N : ℕ) (A : Finset ℕ) (_ : A ⊆ Icc 1 N)
    (hfree : ∀ a ∈ A, ∀ b : Fin 0 → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) :
    A.card = 0 := by
  rw [Finset.card_eq_zero]
  ext a
  simp only [Finset.notMem_empty, iff_false]
  intro ha
  exact hfree a ha Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp)

lemma r_one (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Icc 1 N)
    (hfree : ∀ a ∈ A, ∀ b : Fin 1 → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) :
    2 * A.card ≤ N + 1 := by
  have hmaps : ∀ a ∈ A, oddPart a ∈ (Icc 1 N).filter (fun m => m % 2 = 1) := by
    intro a ha
    have ha_icc := Finset.mem_Icc.mp (hsub ha)
    obtain ⟨hmod, hge, hle, _⟩ := oddPart_spec a ha_icc.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge, hle.trans ha_icc.2⟩, hmod⟩
  have hinj : Set.InjOn oddPart (A : Set ℕ) := by
    intro a ha b hb heq
    have ha1 := (Finset.mem_Icc.mp (hsub ha)).1
    have hb1 := (Finset.mem_Icc.mp (hsub hb)).1
    obtain ⟨_, hge, _, ka, hka⟩ := oddPart_spec a ha1
    obtain ⟨_, _, _, kb, hkb⟩ := oddPart_spec b hb1
    set m := oddPart b
    have hm_pos : 0 < m := by omega
    have hka' : a = 2 ^ ka * m := by simpa [m, heq] using hka
    have hkb' : b = 2 ^ kb * m := hkb
    rcases lt_trichotomy ka kb with hlt | rfl | hgt
    · have hab : a < b := by
        rw [hka', hkb']
        have hpow : 2 ^ ka < 2 ^ kb := Nat.pow_lt_pow_right (by omega) hlt
        exact Nat.mul_lt_mul_of_pos_right hpow hm_pos
      have hdvd : a ∣ b := by
        refine ⟨2 ^ (kb - ka), ?_⟩
        rw [hka', hkb']
        calc 2 ^ kb * m = 2 ^ (ka + (kb - ka)) * m := by rw [Nat.add_sub_of_le (le_of_lt hlt)]
          _ = 2 ^ ka * m * 2 ^ (kb - ka) := by rw [pow_add]; ring
      exact (hfree a ha (fun _ => b) (fun _ => hb) (fun _ => hab) (by simpa using hdvd)).elim
    · rw [hka', hkb']
    · have hba : b < a := by
        rw [hka', hkb']
        have hpow : 2 ^ kb < 2 ^ ka := Nat.pow_lt_pow_right (by omega) hgt
        exact Nat.mul_lt_mul_of_pos_right hpow hm_pos
      have hdvd : b ∣ a := by
        refine ⟨2 ^ (ka - kb), ?_⟩
        rw [hka', hkb']
        calc 2 ^ ka * m = 2 ^ (kb + (ka - kb)) * m := by rw [Nat.add_sub_of_le (le_of_lt hgt)]
          _ = 2 ^ kb * m * 2 ^ (ka - kb) := by rw [pow_add]; ring
      exact (hfree b hb (fun _ => a) (fun _ => ha) (fun _ => hba) (by simpa using hdvd)).elim
  have hcard : A.card ≤ ((Icc 1 N).filter (fun m => m % 2 = 1)).card :=
    Finset.card_le_card_of_injOn oddPart hmaps hinj
  rw [card_odd_Icc_eq N] at hcard
  omega

lemma nat_slack_to_real (r N K c : ℕ) (h : (r + 1) * c ≤ N + K) :
    (c : ℝ) ≤ (N : ℝ) / ((r : ℝ) + 1) + (K : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hcast : ((r : ℝ) + 1) * (c : ℝ) ≤ (N : ℝ) + (K : ℝ) := by exact_mod_cast h
  have hdiv : (c : ℝ) ≤ ((N : ℝ) + (K : ℝ)) / ((r : ℝ) + 1) := by
    rw [le_div_iff₀ hrpos]; linarith
  have hK : (K : ℝ) / ((r : ℝ) + 1) ≤ (K : ℝ) := by
    rw [div_le_iff₀ hrpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) K]
  calc (c : ℝ) ≤ ((N : ℝ) + (K : ℝ)) / ((r : ℝ) + 1) := hdiv
    _ = (N : ℝ) / ((r : ℝ) + 1) + (K : ℝ) / ((r : ℝ) + 1) := add_div _ _ _
    _ ≤ (N : ℝ) / ((r : ℝ) + 1) + (K : ℝ) := by linarith [hK]

end OMA.P_Erdos13_erdos_13_variants_general_R4_H1

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R4.H1 :=
  ⟨OMA.P_Erdos13_erdos_13_variants_general_R4_H1.r_zero,
   OMA.P_Erdos13_erdos_13_variants_general_R4_H1.r_one,
   OMA.P_Erdos13_erdos_13_variants_general_R4_H1.nat_slack_to_real⟩
