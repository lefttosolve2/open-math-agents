import OMAStatements.S_mo_207274
import Mathlib

namespace H207
open Finset OMA.S_mo_207274

lemma transfer (m : ℕ) (s : Finset (ℕ × ℕ)) (I : ℕ × ℕ → ℕ) (f w : ℕ → ℝ) (pp : ℕ × ℕ → ℝ)
    (hI : ∀ k ∈ s, I k < m) (hf : ∀ i < m, ∑ k ∈ s, (if I k = i then pp k else 0) = f i) :
    ∑ i ∈ range m, w i * f i = ∑ k ∈ s, w (I k) * pp k := by
  rw [Finset.sum_congr rfl (fun i hi => by rw [← hf i (Finset.mem_range.mp hi)])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [hI k hk]

noncomputable def ovl (u v c d : ℝ) : ℝ := max 0 (min v d - max u c)

lemma ovl_add (u v c d e : ℝ) (huv : u ≤ v) (hcd : c ≤ d) (hde : d ≤ e) :
    ovl u v c d + ovl u v d e = ovl u v c e := by
  unfold ovl
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma ovl_sum (u v : ℝ) (B : ℕ → ℝ) (huv : u ≤ v) (hB : ∀ j, B j ≤ B (j+1)) (n : ℕ) :
    ∑ j ∈ range n, ovl u v (B j) (B (j+1)) = ovl u v (B 0) (B n) := by
  induction n with
  | zero => simp [ovl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    apply ovl_add _ _ _ _ _ huv _ (hB n)
    clear ih
    induction n with
    | zero => exact le_rfl
    | succ n ih2 => exact ih2.trans (hB n)

lemma ovl_comm (u v c d : ℝ) : ovl u v c d = ovl c d u v := by
  unfold ovl; rw [min_comm d v, max_comm c u]

lemma ovl_full (c d e : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ d) (h2 : d ≤ e) : ovl c d 0 e = d - c := by
  unfold ovl
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma ovl_nonneg (u v c d : ℝ) : 0 ≤ ovl u v c d := le_max_left _ _

lemma ovl_pos (u v c d : ℝ) (h : 0 < ovl u v c d) : c < v := by
  unfold ovl at h
  rcases le_total 0 (min v d - max u c) with h' | h'
  · rw [max_eq_right h'] at h
    have := min_le_left v d
    have := le_max_right u c
    linarith
  · rw [max_eq_left h'] at h; exact absurd h (lt_irrefl _)

lemma pref_succ (a : ℕ → ℝ) (i : ℕ) : pref a (i+1) = pref a i + a i := by
  unfold pref; rw [Finset.sum_range_succ]

lemma pref_mono (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {i j : ℕ} (h : i ≤ j) : pref a i ≤ pref a j := by
  unfold pref
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun l _ _ => ha l)

lemma pref_cut (a : ℕ → ℝ) (m i : ℕ) (h : i ≤ m) :
    ∑ l ∈ range m, (if l < i then a l else 0) = pref a i := by
  unfold pref
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have h1 : ∑ l ∈ Finset.Ico i m, (if l < i then a l else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_Ico] at hl
    simp [show ¬ l < i by omega]
  rw [h1, add_zero]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_range] at hl
  simp [hl]

theorem sol : type_of% @OMA.S_mo_207274.main := by
  intro m n x y f g hx hy hf hg hxm hym D hD a b
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg (by linarith [hx i]) (hf i)
  have hb : ∀ j, 0 ≤ b j := fun j => mul_nonneg (hy j).le (hg j)
  constructor
  · rintro ⟨s, I, J, p, q, hk, hfI, hgJ⟩
    have hA : pref a m = ∑ k ∈ s, (-x (I k)) * p k := by
      unfold pref
      exact transfer m s I f (fun i => -x i) p (fun k hk' => (hk k hk').1) hfI
    have hB : pref b n = ∑ k ∈ s, y (J k) * q k := by
      unfold pref
      exact transfer n s J g (fun j => y j) q (fun k hk' => (hk k hk').2.1) hgJ
    refine ⟨?_, ?_⟩
    · rw [hA, hB]
      apply Finset.sum_congr rfl
      intro k hk'
      have := (hk k hk').2.2.2.2.1
      linarith
    · unfold diameter
      apply Finset.max'_le
      intro t ht
      unfold thresholds at ht
      rw [Finset.mem_insert, Finset.mem_image] at ht
      rcases ht with rfl | ⟨⟨i, j⟩, hij, rfl⟩
      · exact hD
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      obtain ⟨⟨him, hjn⟩, hlt⟩ := hij
      by_contra hcon
      push Not at hcon
      have key : ∀ k ∈ s, I k ≤ i → J k < j := by
        intro k hk' hle
        by_contra hge
        push Not at hge
        obtain ⟨h1, h2, -, -, -, h6⟩ := hk k hk'
        have := hxm (I k) h1 i him hle
        have := hym j hjn (J k) h2 hge
        linarith
      have e1 : pref a (i+1) = ∑ k ∈ s, (if I k < i+1 then -x (I k) else 0) * p k := by
        rw [← pref_cut a m (i+1) (by omega)]
        have := transfer m s I f (fun l => if l < i+1 then -x l else 0) p
          (fun k hk' => (hk k hk').1) hfI
        rw [← this]
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> simp [a]
      have e2 : pref b j = ∑ k ∈ s, (if J k < j then y (J k) else 0) * q k := by
        rw [← pref_cut b n j (by omega)]
        have := transfer n s J g (fun l => if l < j then y l else 0) q
          (fun k hk' => (hk k hk').2.1) hgJ
        rw [← this]
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> simp [b]
      have : pref a (i+1) ≤ pref b j := by
        rw [e1, e2]
        apply Finset.sum_le_sum
        intro k hk'
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk k hk'
        by_cases hc : I k < i + 1
        · have := key k hk' (by omega)
          rw [if_pos hc, if_pos this]
          linarith
        · rw [if_neg hc, zero_mul]
          split_ifs
          · exact mul_nonneg (hy _).le h4
          · simp
      linarith
  · rintro ⟨hAB, hdiam⟩
    set A := pref a with hAdef
    set B := pref b with hBdef
    have hA0 : A 0 = 0 := by simp [hAdef, pref]
    have hB0 : B 0 = 0 := by simp [hBdef, pref]
    have hAs : ∀ i, A i ≤ A (i+1) := fun i => by rw [hAdef, pref_succ]; linarith [ha i]
    have hBs : ∀ j, B j ≤ B (j+1) := fun j => by rw [hBdef, pref_succ]; linarith [hb j]
    let o : ℕ × ℕ → ℝ := fun k => ovl (A k.1) (A (k.1+1)) (B k.2) (B (k.2+1))
    refine ⟨(range m ×ˢ range n).filter (fun k => 0 < o k), Prod.fst, Prod.snd,
      fun k => o k / (-x k.1), fun k => o k / y k.2, ?_, ?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hk
      obtain ⟨⟨h1, h2⟩, h3⟩ := hk
      have hx' := hx k.1
      have hy' := hy k.2
      refine ⟨h1, h2, div_nonneg (ovl_nonneg _ _ _ _) (by linarith),
        div_nonneg (ovl_nonneg _ _ _ _) hy'.le, ?_, ?_⟩
      · have hxne : x k.1 ≠ 0 := hx'.ne
        have hyne : y k.2 ≠ 0 := hy'.ne'
        show x k.1 * (o k / -x k.1) + y k.2 * (o k / y k.2) = 0
        rw [mul_div_cancel₀ _ hyne, div_neg, mul_neg, mul_div_cancel₀ _ hxne]
        ring
      · refine le_trans ?_ hdiam
        apply Finset.le_max'
        unfold thresholds
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        refine ⟨k, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨h1, h2⟩, ovl_pos _ _ _ _ h3⟩
    · intro i hi
      rw [Finset.sum_filter]
      have : ∀ k ∈ range m ×ˢ range n, (if 0 < o k then (if k.1 = i then o k / (-x k.1) else 0) else 0)
          = (if k.1 = i then o k / (-x k.1) else 0) := by
        intro k _
        by_cases h : 0 < o k
        · rw [if_pos h]
        · rw [if_neg h]
          have : o k = 0 := le_antisymm (not_lt.mp h) (ovl_nonneg _ _ _ _)
          simp [this]
      rw [Finset.sum_congr rfl this, Finset.sum_product]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [Finset.sum_ite_eq' (range m) i, if_pos (Finset.mem_range.mpr hi)]
      rw [← Finset.sum_div]
      have hs := ovl_sum (A i) (A (i+1)) B (hAs i) hBs n
      simp only [o]
      rw [hs, hB0, ← hAB, ovl_full _ _ _ (by rw [← hA0]; exact pref_mono a ha (Nat.zero_le _))
        (hAs i) (pref_mono a ha (by omega))]
      rw [hAdef, pref_succ]
      have hx' := hx i
      simp only [a]
      have hxne : x i ≠ 0 := hx'.ne
      rw [add_sub_cancel_left, neg_mul, neg_div_neg_eq, mul_div_cancel_left₀ _ hxne]
    · intro j hj
      rw [Finset.sum_filter]
      have : ∀ k ∈ range m ×ˢ range n, (if 0 < o k then (if k.2 = j then o k / y k.2 else 0) else 0)
          = (if k.2 = j then o k / y k.2 else 0) := by
        intro k _
        by_cases h : 0 < o k
        · rw [if_pos h]
        · rw [if_neg h]
          have : o k = 0 := le_antisymm (not_lt.mp h) (ovl_nonneg _ _ _ _)
          simp [this]
      rw [Finset.sum_congr rfl this, Finset.sum_product]
      simp only [Finset.sum_ite_eq' (range n) j, Finset.mem_range.mpr hj, if_true]
      rw [← Finset.sum_div]
      have hs := ovl_sum (B j) (B (j+1)) A (hBs j) hAs m
      simp only [o]
      simp_rw [ovl_comm (A _) (A (_+1)) (B j) (B (j+1))]
      rw [hs, hA0, hAB, ovl_full _ _ _ (by rw [← hB0]; exact pref_mono b hb (Nat.zero_le _))
        (hBs j) (pref_mono b hb (by omega))]
      rw [hBdef, pref_succ]
      have hy' := hy j
      simp only [b]
      have hyne : y j ≠ 0 := hy'.ne'
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hyne]

end H207

theorem OMA.solution : type_of% @OMA.S_mo_207274.main := H207.sol
