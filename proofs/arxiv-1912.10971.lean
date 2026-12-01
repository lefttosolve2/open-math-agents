import OMAStatements.S_arxiv_1912_10971
import Mathlib
open OMA.S_arxiv_1912_10971
private theorem mix_bounds {a b x y u w : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : |x| ≤ u) (hy : |y| ≤ w) (hu : u ≤ 1) (hw : w ≤ 1) :
    |a * x + b * y| ≤ a * u + b * w ∧ a * u + b * w ≤ 1 ∧
    (a * u + b * w < 1 ↔ u < 1 ∨ w < 1) := by
  have h₁ := mul_le_mul_of_nonneg_left hu ha.le
  have h₂ := mul_le_mul_of_nonneg_left hw hb.le
  rw [mul_one] at h₁ h₂
  refine ⟨?_, (add_le_add h₁ h₂).trans_eq hab, ?_⟩
  · calc
      |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ ≤ a * u + b * w := by
        rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha.le) (mul_le_mul_of_nonneg_left hy hb.le)
  · constructor
    · intro h
      by_contra hn
      push Not at hn
      have e₁ := le_antisymm hu hn.1
      have e₂ := le_antisymm hw hn.2
      rw [e₁, e₂, mul_one, mul_one, hab] at h
      exact (lt_irrefl _ h)
    · rintro (h | h)
      · have hh := mul_lt_mul_of_pos_left h ha
        rw [mul_one] at hh
        exact (add_lt_add_of_lt_of_le hh h₂).trans_le hab.le
      · have hh := mul_lt_mul_of_pos_left h hb
        rw [mul_one] at hh
        exact (add_lt_add_of_le_of_lt h₁ hh).trans_le hab.le
private theorem end_bounds {a x u : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hx : |x| ≤ u) (hu : u ≤ 1) : |a * x| ≤ a * u ∧ a * u < 1 := by
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hx ha.le
  · calc
      a * u ≤ a * 1 := mul_le_mul_of_nonneg_left hu ha.le
      _ < 1 := by simpa using ha'
private theorem trace_bounds (n : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (v : Trace n) (hv : ‖v‖ ≤ 1) (k : ℕ) (i : Fin (n + 2)) (b : Bool) :
    |power r v k (i,b)| ≤ power r (ones n) k (i,b) ∧ power r (ones n) k (i,b) ≤ 1 ∧
    (power r (ones n) k (i,b) < 1 ↔ i.val < k ∨ n + 1 < i.val + k) := by
  have hc : 0 < 1 - r := by linarith
  have hc' : 1 - r < 1 := by linarith
  induction k generalizing i b with
  | zero =>
    have h := (norm_le_pi_norm v (i,b)).trans hv
    rw [Real.norm_eq_abs] at h
    refine ⟨h, le_rfl, ?_⟩
    change (1 : ℝ) < 1 ↔ i.val < 0 ∨ n + 1 < i.val + 0
    have hi := i.isLt
    simp only [lt_self_iff_false, Nat.not_lt_zero, Nat.add_zero, false_or, false_iff]
    omega
  | succ k ih =>
    have hi := i.isLt
    by_cases h₀ : i.val = 0
    · cases b with
      | false => simp [power, advance, h₀]
      | true =>
        have h := ih ⟨1, by omega⟩ false
        obtain ⟨hd, hs⟩ := end_bounds hc hc' h.1 h.2.1
        simpa [power, advance, h₀] using And.intro hd (And.intro hs.le hs)
    · by_cases h₁ : i.val + 1 < n + 2
      · let j : Fin (n + 2) := ⟨i.val + 1, h₁⟩
        have hl := ih (previous i) true
        have hj := ih j false
        have hdist :
            (power r (ones n) k (previous i, true) < 1 ∨ power r (ones n) k (j, false) < 1) ↔
            i.val < k + 1 ∨ n + 1 < i.val + (k + 1) := by
          rw [hl.2.2, hj.2.2]
          change (i.val - 1 < k ∨ n + 1 < i.val - 1 + k) ∨
            (i.val + 1 < k ∨ n + 1 < i.val + 1 + k) ↔ _
          omega
        cases b with
        | false =>
          obtain ⟨hd, hs, ht⟩ := mix_bounds hc hr (by ring) hl.1 hj.1 hl.2.1 hj.2.1
          simpa [power, advance, h₀, h₁] using
            And.intro hd (And.intro hs (ht.trans hdist))
        | true =>
          obtain ⟨hd, hs, ht⟩ := mix_bounds hr hc (by ring) hl.1 hj.1 hl.2.1 hj.2.1
          simpa [power, advance, h₀, h₁] using
            And.intro hd (And.intro hs (ht.trans hdist))
      · cases b with
        | false =>
          have h := ih (previous i) true
          obtain ⟨hd, hs⟩ := end_bounds hc hc' h.1 h.2.1
          have ht' : i.val ≤ k ∨ n + 1 < i.val + (k + 1) := by omega
          simpa [power, advance, h₀, h₁] using
            And.intro hd (And.intro hs.le (iff_of_true hs ht'))
        | true => simp [power, advance, h₀, h₁] <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10971.main := by
  intro n r hr hr' k
  dsimp only
  have hone : ‖ones n‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro p
    simp [ones]
  have hb := trace_bounds n r hr hr' (ones n) hone k
  have hnon (p : Fin (n + 2) × Bool) : 0 ≤ power r (ones n) k p :=
    (abs_nonneg _).trans (hb p.1 p.2).1
  refine ⟨⟨⟨ones n, hone, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro a ⟨v, hv, rfl⟩
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro p
    rw [Real.norm_eq_abs]
    calc
      |power r v k p| ≤ power r (ones n) k p := (trace_bounds n r hr hr' v hv k p.1 p.2).1
      _ = ‖power r (ones n) k p‖ := by rw [Real.norm_eq_abs, abs_of_nonneg (hnon p)]
      _ ≤ ‖power r (ones n) k‖ := norm_le_pi_norm _ _
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (hnon p)]
    exact (hb p.1 p.2).2.1
  · rw [pi_norm_lt_iff zero_lt_one]
    constructor
    · intro h
      by_contra hn
      have hk : k < n + 2 := by omega
      let i : Fin (n + 2) := ⟨k, hk⟩
      have hp := h (i, false)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnon (i,false))] at hp
      have hd := (hb i false).2.2.mp hp
      change k < k ∨ n + 1 < k + k at hd
      omega
    · intro h p
      rw [Real.norm_eq_abs, abs_of_nonneg (hnon p)]
      apply (hb p.1 p.2).2.2.mpr
      omega