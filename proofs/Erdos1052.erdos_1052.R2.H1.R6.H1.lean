import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R6
import Mathlib

/-! Uniform product bounds. A finite set of naturals that are `≥ a` and `≡ a (mod d)` has its
`i`-th smallest element `≥ a + d i`, so for a decreasing factor `g ≥ 1` the product over the set is
at most the product over the progression. Then (a) a telescoping bound `≤ 8/7` for
`1 + 1/x²` over odd `x ≥ 5`, and (b) explicit products for `1 + 1/p` over `p ≡ 1 (mod 6)`. -/

namespace Prod1052

open Finset

/-- Products over a set dominated by products over the arithmetic progression. -/
lemma prod_le_ap (a d : ℕ) (hd : 0 < d) (g : ℕ → ℚ) (hg0 : ∀ x, 0 ≤ g x)
    (hanti : ∀ x y, a ≤ x → x ≤ y → g y ≤ g x) :
    ∀ n (T : Finset ℕ), T.card = n → (∀ x ∈ T, a ≤ x ∧ x % d = a % d) →
      ∏ x ∈ T, g x ≤ ∏ i ∈ range n, g (a + d * i) := by
  intro n
  induction n with
  | zero =>
    intro T hT _
    rw [Finset.card_eq_zero] at hT
    simp [hT]
  | succ n ih =>
    intro T hT hmem
    have hne : T.Nonempty := by
      rw [← Finset.card_pos, hT]; exact Nat.succ_pos n
    set M := T.max' hne with hMdef
    have hMT : M ∈ T := T.max'_mem hne
    have hMa : a ≤ M := (hmem M hMT).1
    -- card bound
    have hsub : T ⊆ (range ((M - a) / d + 1)).image (fun i => a + d * i) := by
      intro x hx
      obtain ⟨hax, hxm⟩ := hmem x hx
      have hxM : x ≤ M := T.le_max' x hx
      rw [Finset.mem_image]
      refine ⟨(x - a) / d, ?_, ?_⟩
      · rw [Finset.mem_range]
        have : (x - a) / d ≤ (M - a) / d := Nat.div_le_div_right (by omega)
        omega
      · have hdv : d ∣ x - a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hxm)
        rw [Nat.mul_div_cancel' hdv]; omega
    have hcard : n + 1 ≤ (M - a) / d + 1 := by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_range, hT] at this; exact this
    have hMbig : a + d * n ≤ M := by
      have h1 : d * n ≤ d * ((M - a) / d) := Nat.mul_le_mul_left _ (by omega)
      have h2 : d * ((M - a) / d) ≤ M - a := Nat.mul_div_le _ _
      omega
    have hT' : (T.erase M).card = n := by rw [Finset.card_erase_of_mem hMT, hT]; rfl
    have hih := ih (T.erase M) hT' (fun x hx => hmem x (Finset.mem_of_mem_erase hx))
    rw [← Finset.mul_prod_erase T g hMT, Finset.prod_range_succ, mul_comm (∏ i ∈ range n, _)]
    exact mul_le_mul (hanti _ _ (by omega) hMbig) hih (Finset.prod_nonneg fun x _ => hg0 x)
      (hg0 _)

/-- Telescoping step for `(a)`. -/
lemma tele_step (x : ℚ) (hx : 0 ≤ x) :
    (1 - 1 / (4 * x + 8)) * (1 + 1 / (2 * x + 5) ^ 2) ≤ 1 - 1 / (4 * x + 12) := by
  have h1 : (0 : ℚ) < 4 * x + 8 := by linarith
  have h2 : (0 : ℚ) < 2 * x + 5 := by linarith
  have h3 : (0 : ℚ) < 4 * x + 12 := by linarith
  have e1 : 1 - 1 / (4 * x + 8) = (4 * x + 7) / (4 * x + 8) := by field_simp; ring
  have e2 : 1 + 1 / (2 * x + 5) ^ 2 = ((2 * x + 5) ^ 2 + 1) / (2 * x + 5) ^ 2 := by
    field_simp
  have e3 : 1 - 1 / (4 * x + 12) = (4 * x + 11) / (4 * x + 12) := by field_simp; ring
  rw [e1, e2, e3, div_mul_div_comm, div_le_div_iff₀ (by positivity) h3]
  nlinarith [sq_nonneg x, mul_pos h1 h2]

/-- `∏_{i<n} (1 + 1/(5+2i)²) ≤ (8/7)(1 - 1/(4n+8))`. -/
lemma F_bound (n : ℕ) :
    ∏ i ∈ range n, (1 + 1 / (((5 + 2 * i : ℕ) : ℚ)) ^ 2) ≤ 8 / 7 * (1 - 1 / (4 * (n : ℚ) + 8)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hpos : (0 : ℚ) ≤ 1 + 1 / (((5 + 2 * n : ℕ) : ℚ)) ^ 2 := by positivity
    calc _ ≤ 8 / 7 * (1 - 1 / (4 * (n : ℚ) + 8)) * (1 + 1 / (((5 + 2 * n : ℕ) : ℚ)) ^ 2) :=
          mul_le_mul_of_nonneg_right ih hpos
      _ = 8 / 7 * ((1 - 1 / (4 * (n : ℚ) + 8)) * (1 + 1 / (2 * (n : ℚ) + 5) ^ 2)) := by
          push_cast; ring
      _ ≤ 8 / 7 * (1 - 1 / (4 * (n : ℚ) + 12)) := by
          gcongr; exact tele_step n (Nat.cast_nonneg n)
      _ = 8 / 7 * (1 - 1 / (4 * ((n + 1 : ℕ) : ℚ) + 8)) := by push_cast; ring

/-- Part (a). -/
lemma part_a (R : Finset ℕ) (e : ℕ → ℕ) (h : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441 := by
  have hstep1 : ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ ∏ q ∈ R, (1 + 1 / ((q : ℕ) : ℚ) ^ 2) := by
    apply Finset.prod_le_prod (fun q _ => by positivity)
    intro q hq
    obtain ⟨_, h5, he⟩ := h q hq
    have hq0 : (0 : ℚ) < (q : ℚ) ^ 2 := by positivity
    have hle : (q : ℚ) ^ 2 ≤ ((q ^ e q : ℕ) : ℚ) := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega)) he
    have := one_div_le_one_div_of_le hq0 hle
    linarith
  have hstep2 := prod_le_ap 5 2 (by norm_num) (fun x => 1 + 1 / ((x : ℕ) : ℚ) ^ 2)
    (fun x => by positivity)
    (fun x y hx hxy => by
      have hx0 : (0 : ℚ) < (x : ℚ) ^ 2 := by
        have : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
        positivity
      have : (x : ℚ) ^ 2 ≤ (y : ℚ) ^ 2 := by
        have : (x : ℚ) ≤ y := by exact_mod_cast hxy
        gcongr
      have := one_div_le_one_div_of_le hx0 this
      linarith)
    R.card R rfl (fun q hq => by
      obtain ⟨hp, h5, _⟩ := h q hq
      refine ⟨h5, ?_⟩
      have := hp.eq_one_or_self_of_dvd 2
      rcases Nat.even_or_odd q with ⟨k, hk⟩ | ho
      · exfalso
        have h2 : 2 ∣ q := ⟨k, by omega⟩
        rcases this h2 with h | h <;> omega
      · rcases ho with ⟨k, hk⟩; omega)
  have hF := F_bound R.card
  have hlt : 8 / 7 * (1 - 1 / (4 * (R.card : ℚ) + 8)) ≤ 520 / 441 := by
    have : (0 : ℚ) ≤ 1 / (4 * (R.card : ℚ) + 8) := by positivity
    nlinarith
  calc _ ≤ _ := hstep1
    _ ≤ _ := hstep2
    _ ≤ _ := hF
    _ ≤ _ := hlt

/-- The progression product for `(b)`. -/
noncomputable def G (k : ℕ) : ℚ := ∏ i ∈ range k, (1 + 1 / (((13 + 6 * i : ℕ) : ℚ)))

lemma G_mono {j k : ℕ} (h : j ≤ k) : G j ≤ G k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    unfold G
    rw [Finset.prod_range_succ]
    apply le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => by positivity)
    exact le_add_of_nonneg_right (by positivity)

lemma G12 : 8 / 7 * G 12 < 7056 / 4225 := by
  unfold G; simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

lemma G15 : G 15 < 7056 / 4225 := by
  unfold G; simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

lemma v7 : (1 + 7 : ℕ).factorization 2 = 3 := by
  rw [show (1 + 7 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
  simp

lemma v_pos (p : ℕ) (hp : p % 6 = 1) : 1 ≤ (1 + p).factorization 2 := by
  have h2 : 2 ∣ 1 + p := ⟨(1 + p) / 2, by omega⟩
  exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2

lemma G_apply (T : Finset ℕ) (hT : ∀ p ∈ T, 13 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ G T.card := by
  have := prod_le_ap 13 6 (by norm_num) (fun x => 1 + 1 / ((x : ℕ) : ℚ))
    (fun x => by positivity)
    (fun x y hx hxy => by
      have hx0 : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
      have : (x : ℚ) ≤ y := by exact_mod_cast hxy
      have := one_div_le_one_div_of_le hx0 this
      linarith)
    T.card T rfl (fun p hp => ⟨(hT p hp).1, by have := (hT p hp).2; omega⟩)
  exact this

lemma card_le_sum (T : Finset ℕ) (hT : ∀ p ∈ T, p % 6 = 1) :
    T.card ≤ ∑ p ∈ T, (1 + p).factorization 2 := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp => v_pos p (hT p hp)

/-- Part (b). -/
lemma part_b (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ (14 / 13 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) ∧
    (∑ p ∈ S, (1 + p).factorization 2 ≤ 15 → ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 7056 / 4225) := by
  constructor
  · rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p hp
    obtain ⟨_, h7, h6⟩ := hS p hp
    by_cases hp7 : p = 7
    · subst hp7; rw [v7]; norm_num
    · have h13 : 13 ≤ p := by omega
      have hv := v_pos p h6
      have hp0 : (0 : ℚ) < 13 := by norm_num
      have : 1 / (p : ℚ) ≤ 1 / 13 :=
        one_div_le_one_div_of_le hp0 (by exact_mod_cast h13)
      calc (1 + 1 / (p : ℚ)) ≤ 14 / 13 := by linarith
        _ ≤ (14 / 13 : ℚ) ^ ((1 + p).factorization 2) :=
          le_self_pow₀ (by norm_num) (by omega)
  · intro hsum
    by_cases h7 : 7 ∈ S
    · have hrest : ∀ p ∈ S.erase 7, 13 ≤ p ∧ p % 6 = 1 := by
        intro p hp
        have hne := Finset.ne_of_mem_erase hp
        obtain ⟨_, h7', h6⟩ := hS p (Finset.mem_of_mem_erase hp)
        exact ⟨by omega, h6⟩
      have hsplit := Finset.add_sum_erase S (fun p => (1 + p).factorization 2) h7
      rw [v7] at hsplit
      have hc := card_le_sum (S.erase 7) (fun p hp => (hrest p hp).2)
      have hcard : (S.erase 7).card ≤ 12 := by omega
      rw [← Finset.mul_prod_erase S (fun p => (1 + 1 / (p : ℚ))) h7]
      have hG := (G_apply (S.erase 7) hrest).trans (G_mono hcard)
      have hpos : 0 ≤ ∏ p ∈ S.erase 7, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
      calc (1 + 1 / ((7 : ℕ) : ℚ)) * ∏ p ∈ S.erase 7, (1 + 1 / (p : ℚ)) ≤ 8 / 7 * G 12 := by
            push_cast
            have : (1 + 1 / (7 : ℚ)) = 8 / 7 := by norm_num
            rw [this]; gcongr
        _ < 7056 / 4225 := G12
    · have hall : ∀ p ∈ S, 13 ≤ p ∧ p % 6 = 1 := by
        intro p hp
        obtain ⟨_, h7', h6⟩ := hS p hp
        have : p ≠ 7 := fun h => h7 (h ▸ hp)
        exact ⟨by omega, h6⟩
      have hc := card_le_sum S (fun p hp => (hall p hp).2)
      exact lt_of_le_of_lt ((G_apply S hall).trans (G_mono (by omega))) G15

end Prod1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R6.H1 :=
  ⟨Prod1052.part_a, Prod1052.part_b⟩
