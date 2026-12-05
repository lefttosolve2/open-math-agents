import OMAStatements.S_arxiv_2409_03613
import Mathlib

open OMA.S_arxiv_2409_03613

namespace OMA.P_arxiv_2409_03613

open Finset

noncomputable def P {N : ℕ} (Y : ZMod N → ℝ) (i : ZMod N) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k, Y (i + (m : ZMod N))

noncomputable def A {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  ∑ k ∈ Finset.range N, Real.exp (P Y i (k + 1))

lemma sum_val {N : ℕ} [NeZero N] (h : ℕ → ℝ) :
    ∑ j : ZMod N, h j.val = ∑ k ∈ Finset.range N, h k := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  exact Fin.sum_univ_eq_sum_range h (n + 1)

lemma A_eq {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) :
    ∑ j : ZMod N, Real.exp (cycSum Y i j) = A Y i := by
  unfold A
  rw [← sum_val (fun k => Real.exp (P Y i (k + 1)))]
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl)

lemma P_full {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) :
    P Y i N = ∑ l, Y l := by
  unfold P
  rw [← sum_val (fun m => Y (i + (m : ZMod N)))]
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun j => ?_)
  simp

lemma P_succ' {N : ℕ} (Y : ZMod N → ℝ) (i : ZMod N) (k : ℕ) :
    P Y i (k + 1) = Y i + P Y (i + 1) k := by
  unfold P
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  congr 1; ring

lemma A_pos {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) : 0 < A Y i := by
  unfold A
  apply Finset.sum_pos (fun k _ => Real.exp_pos _)
  exact ⟨0, by simp [NeZero.pos N]⟩

/-- key recursion -/
lemma A_rec {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) :
    A Y i = Real.exp (Y i) * (1 + A Y (i + 1) - Real.exp (∑ l, Y l)) := by
  have hB : ∑ k ∈ Finset.range N, Real.exp (P Y (i + 1) k)
      = 1 + A Y (i + 1) - Real.exp (∑ l, Y l) := by
    rw [← P_full Y (i + 1)]
    unfold A
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
    simp [P]
    ring
  rw [← hB, Finset.mul_sum]
  unfold A
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [P_succ', Real.exp_add]

lemma sum_shift {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ∑ i, f (i + 1) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

lemma sum_shift' {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ∑ i, f (i - 1) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun _ => rfl)

lemma T_eq {N : ℕ} [NeZero N] (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) :
    T X₁ X₂ i = X₁ i + Real.log (A (fun l => X₂ l - X₁ l) i / A (fun l => X₂ l - X₁ l) (i + 1)) := by
  unfold T
  rw [A_eq, A_eq]

lemma part1 {N : ℕ} [NeZero N] (X₁ X₂ : ZMod N → ℝ) (h : ∑ i, X₁ i ≠ ∑ i, X₂ i) :
    InR (T X₁ X₂) X₂ ∧ ∑ i, T X₁ X₂ i = ∑ i, X₁ i ∧ L (T X₁ X₂) X₂ = X₁ := by
  set Y : ZMod N → ℝ := fun l => X₂ l - X₁ l with hY
  set E := Real.exp (∑ l, Y l) with hE
  have hE1 : E ≠ 1 := by
    intro h1
    have : ∑ l, Y l = 0 := by simpa [hE] using h1
    simp only [hY, Finset.sum_sub_distrib] at this
    exact h (by linarith)
  have hpos := A_pos Y
  have hrec : ∀ i, A Y i = Real.exp (Y i) * (1 + A Y (i + 1) - E) := A_rec Y
  -- exp (T i - X₂ i) = (1 + A (i+1) - E) / A (i+1)
  have hexp : ∀ i, Real.exp (T X₁ X₂ i - X₂ i) = (1 + A Y (i + 1) - E) / A Y (i + 1) := by
    intro i
    rw [T_eq, show X₁ i + Real.log (A Y i / A Y (i + 1)) - X₂ i
      = Real.log (A Y i / A Y (i + 1)) - Y i by simp only [hY]; ring, Real.exp_sub,
      Real.exp_log (div_pos (hpos i) (hpos _)), hrec i]
    field_simp
  have hc : ∀ i, 1 - Real.exp (T X₁ X₂ i - X₂ i) = (E - 1) / A Y (i + 1) := by
    intro i
    rw [hexp]
    have := (hpos (i + 1)).ne'
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hE1 with h1 | h1
    · right
      intro i
      have : 1 - Real.exp (T X₁ X₂ i - X₂ i) < 0 := by
        rw [hc]; exact div_neg_of_neg_of_pos (by linarith) (hpos _)
      have h2 : Real.exp 0 < Real.exp (T X₁ X₂ i - X₂ i) := by rw [Real.exp_zero]; linarith
      have := Real.exp_lt_exp.mp h2
      linarith
    · left
      intro i
      have : 0 < 1 - Real.exp (T X₁ X₂ i - X₂ i) := by
        rw [hc]; exact div_pos (by linarith) (hpos _)
      have h2 : Real.exp (T X₁ X₂ i - X₂ i) < Real.exp 0 := by rw [Real.exp_zero]; linarith
      have := Real.exp_lt_exp.mp h2
      linarith
  · simp only [T_eq]
    rw [Finset.sum_add_distrib]
    have : ∑ i, Real.log (A Y i / A Y (i + 1)) = 0 := by
      simp only [Real.log_div (hpos _).ne' (hpos _).ne']
      rw [Finset.sum_sub_distrib, sum_shift (fun i => Real.log (A Y i))]
      ring
    rw [this, add_zero]
  · funext i
    unfold L
    rw [hc, hc, sub_add_cancel, T_eq]
    have h1 : (E - 1) ≠ 0 := sub_ne_zero.mpr hE1
    have : (E - 1) / A Y i / ((E - 1) / A Y (i + 1)) = A Y (i + 1) / A Y i := by
      have := (hpos (i + 1)).ne'
      have := (hpos i).ne'
      field_simp
    rw [this, add_assoc, ← Real.log_mul (div_pos (hpos _) (hpos _)).ne' (div_pos (hpos _) (hpos _)).ne']
    have : A Y i / A Y (i + 1) * (A Y (i + 1) / A Y i) = 1 := by
      have := (hpos (i + 1)).ne'
      have := (hpos i).ne'
      field_simp
    rw [this, Real.log_one, add_zero]

lemma part2 {N : ℕ} [NeZero N] (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) :
    ∑ i, L U₁ U₂ i = ∑ i, U₁ i ∧ ∑ i, L U₁ U₂ i ≠ ∑ i, U₂ i ∧ T (L U₁ U₂) U₂ = U₁ := by
  set c : ZMod N → ℝ := fun i => 1 - Real.exp (U₁ i - U₂ i) with hc
  set Z : ZMod N → ℝ := fun l => U₂ l - U₁ l with hZ
  set Y : ZMod N → ℝ := fun l => U₂ l - L U₁ U₂ l with hY
  have hL : ∀ i, L U₁ U₂ i = U₁ i + Real.log (c (i - 1) / c i) := fun i => rfl
  have hne : Nonempty (ZMod N) := ⟨0⟩
  -- sign facts
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i hi
    have h1 : Real.exp (U₁ i - U₂ i) = Real.exp 0 := by rw [Real.exp_zero]; simp only [hc] at hi; linarith
    have h2 := Real.exp_injective h1
    rcases h with h | h
    · have := h i; linarith
    · have := h i; linarith
  have hratio : ∀ i j, 0 < c i / c j := by
    intro i j
    rcases h with h | h
    · have hp : ∀ i, 0 < c i := by
        intro i
        have : Real.exp (U₁ i - U₂ i) < Real.exp 0 := Real.exp_lt_exp.mpr (by have := h i; linarith)
        rw [Real.exp_zero] at this
        simp only [hc]; linarith
      exact div_pos (hp i) (hp j)
    · have hp : ∀ i, c i < 0 := by
        intro i
        have : Real.exp 0 < Real.exp (U₁ i - U₂ i) := Real.exp_lt_exp.mpr (by have := h i; linarith)
        rw [Real.exp_zero] at this
        simp only [hc]; linarith
      exact div_pos_of_neg_of_neg (hp i) (hp j)
  have hsum : ∑ i, L U₁ U₂ i = ∑ i, U₁ i := by
    simp only [hL]
    rw [Finset.sum_add_distrib]
    have : ∑ i, Real.log (c (i - 1) / c i) = 0 := by
      simp only [Real.log_div (hc0 _) (hc0 _)]
      rw [Finset.sum_sub_distrib, sum_shift' (fun i => Real.log (c i))]
      ring
    rw [this, add_zero]
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum]
    rcases h with h | h
    · exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)).ne
    · exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)).ne'
  · -- exp (Y l) = exp (Z l) * c l / c (l-1)
    have hYl : ∀ l, Real.exp (Y l) = Real.exp (Z l) * c l / c (l - 1) := by
      intro l
      simp only [hY]
      rw [hL, show U₂ l - (U₁ l + Real.log (c (l - 1) / c l)) = Z l - Real.log (c (l - 1) / c l) by
        simp only [hZ]; ring, Real.exp_sub, Real.exp_log (hratio _ _)]
      have := hc0 l
      have := hc0 (l - 1)
      field_simp
    have hZc : ∀ l, Real.exp (Z l) * c l = Real.exp (Z l) - 1 := by
      intro l
      simp only [hc, hZ]
      rw [mul_sub, mul_one, ← Real.exp_add]
      simp
    clear_value c Z Y
    have hP : ∀ (i : ZMod N) (k : ℕ),
        Real.exp (P Y i k) * c (i - 1) = Real.exp (P Z i k) * c (i + (k : ZMod N) - 1) := by
      intro i k
      induction k with
      | zero => simp [P]
      | succ k ih =>
        have e1 : P Y i (k + 1) = P Y i k + Y (i + (k : ZMod N)) := by
          simp [P, Finset.sum_range_succ]
        have e2 : P Z i (k + 1) = P Z i k + Z (i + (k : ZMod N)) := by
          simp [P, Finset.sum_range_succ]
        rw [e1, e2, Real.exp_add, Real.exp_add, hYl]
        have e3 : i + ((k + 1 : ℕ) : ZMod N) - 1 = i + (k : ZMod N) := by push_cast; ring
        rw [e3]
        have := hc0 (i + (k : ZMod N) - 1)
        field_simp
        linear_combination (c (i + (k : ZMod N))) * ih
    have hA : ∀ i, A Y i * c (i - 1) = Real.exp (∑ l, Z l) - 1 := by
      intro i
      unfold A
      rw [Finset.sum_mul]
      have : ∀ k ∈ Finset.range N, Real.exp (P Y i (k + 1)) * c (i - 1)
          = Real.exp (P Z i (k + 1)) - Real.exp (P Z i k) := by
        intro k _
        rw [hP]
        have e3 : i + ((k + 1 : ℕ) : ZMod N) - 1 = i + (k : ZMod N) := by push_cast; ring
        have e2 : P Z i (k + 1) = P Z i k + Z (i + (k : ZMod N)) := by
          simp [P, Finset.sum_range_succ]
        rw [e3, e2, Real.exp_add, mul_assoc, hZc]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun k => Real.exp (P Z i k)), P_full]
      simp [P]
    funext i
    rw [T_eq, ← hY]
    have hpos := A_pos Y
    have h1 := hA i
    have h2 := hA (i + 1)
    rw [add_sub_cancel_right] at h2
    have hq : A Y i / A Y (i + 1) = c i / c (i - 1) := by
      have := hc0 i
      have := hc0 (i - 1)
      have := (hpos (i + 1)).ne'
      field_simp
      linarith
    rw [hq, hL, add_assoc, ← Real.log_mul (hratio _ _).ne' (hratio _ _).ne']
    have : c (i - 1) / c i * (c i / c (i - 1)) = 1 := by
      have := hc0 i
      have := hc0 (i - 1)
      field_simp
    rw [this, Real.log_one, add_zero]

end OMA.P_arxiv_2409_03613

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_03613.main := by
  intro N _
  exact ⟨fun X₁ X₂ h => OMA.P_arxiv_2409_03613.part1 X₁ X₂ h,
    fun U₁ U₂ h => OMA.P_arxiv_2409_03613.part2 U₁ U₂ h⟩
