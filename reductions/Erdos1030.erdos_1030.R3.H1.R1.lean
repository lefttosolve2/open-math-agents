import OMAReductions.R_Erdos1030_erdos_1030_R3

/-
Sparse upward jumps in the adjacent Ramsey ratios.
Both hypotheses are finite integer inequalities and use only positive
cross-product discrepancies. No downward step estimate is needed.
Credit: @billylubanski
-/
namespace OMA.R_Erdos1030_erdos_1030_R3_H1_R1
open Finset SimpleGraph

-- Each upward jump is at most C/k.
def H1 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k →
    k * (classicalRamsey (k+2) (k+1) * classicalRamsey k k) ≤
    k * (classicalRamsey (k+1) (k+1) * classicalRamsey (k+1) k) +
    C * (classicalRamsey (k+1) (k+1) * classicalRamsey k k)

-- Among the 3m² indices in [m²,4m²), at most Bm jumps are larger than A/m⁴.
def H2 : Prop :=
  ∃ A B : ℕ, ∀ m : ℕ, 1 ≤ m →
    ((Ico (m^2) ((2*m)^2)).filter fun k =>
      m^4 * (classicalRamsey (k+1) (k+1) * classicalRamsey (k+1) k) +
      A * (classicalRamsey (k+1) (k+1) * classicalRamsey k k) <
      m^4 * (classicalRamsey (k+2) (k+1) * classicalRamsey k k)).card ≤ B*m

lemma block {g : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (P : ℕ → Prop) [DecidablePred P]
    {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hcount : (((Ico (m^2) ((2*m)^2)).filter P).card : ℝ) ≤ B * m)
    (hbig : ∀ k ∈ Ico (m^2) ((2*m)^2), g k ≤ C / (m : ℝ)^2)
    (hsmall : ∀ k ∈ Ico (m^2) ((2*m)^2), ¬ P k → g k ≤ A / (m : ℝ)^4) :
    ∑ k ∈ Ico (m^2) ((2*m)^2), g k ≤ (B*C + 4*A) / m := by
  let I := Ico (m^2) ((2*m)^2)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hex : ∑ k ∈ I.filter P, g k ≤ B*C / m := by
    have h := sum_le_card_nsmul (I.filter P) g (C / (m : ℝ)^2)
      (fun k hk => hbig k (mem_filter.mp hk).1)
    rw [nsmul_eq_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)
  have hreg : ∑ k ∈ I.filter (fun k => ¬ P k), g k ≤ 4*A / m := by
    have h := sum_le_card_nsmul (I.filter (fun k => ¬ P k)) g (A / (m : ℝ)^4)
      (fun k hk => hsmall k (mem_filter.mp hk).1 (mem_filter.mp hk).2)
    rw [nsmul_eq_mul] at h
    have hn : ((I.filter (fun k => ¬ P k)).card : ℝ) ≤ ((2:ℝ)*m)^2 := by
      have hi : I.card ≤ (2*m)^2 := by
        unfold I
        rw [Nat.card_Ico]
        omega
      exact_mod_cast (card_filter_le I (fun k => ¬ P k)).trans hi
    refine h.trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
    calc
      ((2:ℝ)*m)^2 * (A / (m : ℝ)^4) = 4*A / (m : ℝ)^2 := by field_simp; ring
      _ ≤ 4*A / m := div_le_div_of_nonneg_left (by positivity) hm0 (by nlinarith)
  rw [add_div, ← sum_filter_add_sum_filter_not I P g]
  exact add_le_add hex hreg

lemma from_blocks (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Ico (m^2) ((2*m)^2), max (f (k+1) - f k) 0 ≤ D / m) :
    Summable (fun k : ℕ => |f (k+1) - f k|) := by
  let g := fun k => max (f (k+1) - f k) 0
  have hpartial (j : ℕ) : (∑ k ∈ range ((2^j)^2), g k) + 2*D / (2:ℝ)^j ≤
      g 0 + 2*D := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep := h (2^j) (by exact Nat.one_le_pow _ _ (by decide))
      have hle : (2^j)^2 ≤ (2*2^j)^2 := Nat.pow_le_pow_left (by omega) _
      change ∑ k ∈ Ico ((2^j)^2) ((2*2^j)^2), g k ≤ _ at hstep
      rw [sum_Ico_eq_sub g hle] at hstep
      push_cast at hstep
      rw [pow_succ' (2:ℕ), pow_succ (2:ℝ)]
      have he : 2*D / ((2:ℝ)^j * 2) = D / 2^j := by field_simp
      rw [he]
      rw [mul_div_assoc] at ih
      linarith
  apply summable_of_sum_range_le (c := 2*(g 0+2*D)+f 0) (fun _ => abs_nonneg _)
  intro n
  have hle : n ≤ (2^n)^2 := Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (by decide) _)
  have hsum := sum_le_sum_of_subset_of_nonneg (f := g) (range_mono hle)
    (fun k _ _ => le_max_right _ _)
  have hbound : ∑ k ∈ range n, g k ≤ g 0 + 2*D := by
    have hpos : (0:ℝ) ≤ 2*D/2^n := by positivity
    linarith [hpartial n]
  have hvar : ∑ k ∈ range n, |f (k+1) - f k| =
      ∑ k ∈ range n, (2*g k - (f (k+1)-f k)) := by
    apply sum_congr rfl
    intro k _
    unfold g
    rcases le_total (f (k+1)-f k) 0 with hneg | hpos
    · rw [max_eq_right hneg, abs_of_nonpos hneg]; ring
    · rw [max_eq_left hpos, abs_of_nonneg hpos]; ring
  rw [hvar, sum_sub_distrib, ← mul_sum, sum_range_sub]
  linarith [hf n]

lemma jump {a b c d N A : ℕ} (hb : 0 < b) (hd : 0 < d) (hN : 0 < N)
    (h : N*(a*d) ≤ N*(b*c) + A*(b*d)) :
    max ((a : ℝ)/b - (c : ℝ)/d) 0 ≤ (A : ℝ)/N := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  refine max_le ?_ (by positivity)
  rw [div_sub_div _ _ hb'.ne' hd'.ne', div_le_div_iff₀ (by positivity) hN']
  have hr : (N:ℝ)*(a*d) ≤ N*(b*c) + A*(b*d) := by exact_mod_cast h
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R3.H1 := by
  rintro ⟨C, hC⟩ ⟨A, B, hAB⟩
  let f := fun k : ℕ => (classicalRamsey (k+1) k : ℝ) / classicalRamsey k k
  have hd (k : ℕ) (hk : 1 ≤ k) : 0 < classicalRamsey k k :=
    lt_of_lt_of_le (show 0 < k from hk)
      (OMA.R_Erdos1030_erdos_1030_R3.le_classicalRamsey_diag hk)
  apply from_blocks f (fun k => by unfold f; positivity) (B*C + 4*A) (by positivity)
  intro m hm
  let P := fun k => m^4 * (classicalRamsey (k+1) (k+1) * classicalRamsey (k+1) k) +
      A * (classicalRamsey (k+1) (k+1) * classicalRamsey k k) <
      m^4 * (classicalRamsey (k+2) (k+1) * classicalRamsey k k)
  apply block hm P (A := A) (B := B) (C := C) (by positivity) (by positivity)
  · exact_mod_cast hAB m hm
  · intro k hk
    have hl := (mem_Ico.mp hk).1
    have hk1 : 1 ≤ k := le_trans (by positivity : 0 < m^2) hl
    have h := jump (hd (k+1) (by omega)) (hd k hk1) (show 0 < k from hk1) (hC k hk1)
    refine h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact_mod_cast hl
  · intro k hk hgood
    have hl := (mem_Ico.mp hk).1
    have hk1 : 1 ≤ k := le_trans (by positivity : 0 < m^2) hl
    have h := jump (hd (k+1) (by omega)) (hd k hk1) (by positivity : 0 < m^4)
      (not_lt.mp hgood)
    simpa only [Nat.cast_pow] using h

end OMA.R_Erdos1030_erdos_1030_R3_H1_R1
