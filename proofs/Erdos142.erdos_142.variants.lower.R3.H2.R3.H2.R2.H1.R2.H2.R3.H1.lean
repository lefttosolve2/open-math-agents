import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R3
import Mathlib

/-!
# Step: a subset of `ZMod p` without a nontrivial `k`-term progression has at most `r k p` elements

Send `E ⊆ ZMod p` to `S = {x.val + 1 : x ∈ E} ⊆ {1, …, p}`. The map is injective, so `|S| = |E|`. If `S` contained
`a, a + d, …, a + (k - 1) d` with `d > 0`, then `d < p` (two of the terms lie in `{1, …, p}`, and `k ≥ 2`), so
`(d : ZMod p) ≠ 0`, and `a - 1, a - 1 + d, …` would be a nontrivial `k`-term progression of `ZMod p` inside `E`.
So `S` is `k`-AP-free and `|E| = |S| ≤ r k p` by the definition of `r` (`card_le_r`).
-/

namespace E142Trans

/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- The set of cardinalities whose supremum defines `Erdos142.r k N`. -/
lemma mem_cards {k N x : ℕ} :
    x ∈ {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = x := by
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩

lemma cards_bddAbove (k N : ℕ) : BddAbove
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨S, hS, -, rfl⟩ := mem_cards.1 hx
  simpa using Finset.card_le_card hS

lemma empty_free (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have h := hAP.card
  rw [Set.subset_empty_iff.mp ht] at h
  simp at h
  simp [← h]

lemma cards_nonempty (k N : ℕ) :
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty :=
  ⟨0, mem_cards.2 ⟨∅, by simp, by simpa using empty_free k, by simp⟩⟩

/-- Any admissible set is a lower bound witness for `r k N`. -/
lemma card_le_r {k N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N :=
  le_csSup (cards_bddAbove k N) (mem_cards.2 ⟨S, hS, hf, rfl⟩)

/-- The supremum defining `r k N` is attained. -/
lemma exists_card_eq_r (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k N :=
  mem_cards.1 (Nat.sSup_mem (cards_nonempty k N) (cards_bddAbove k N))

/-- Trivial upper bound: `r k N ≤ N`. -/
lemma fiber_card (N x : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hx : x ∈ Finset.Icc 1 N) :
    ((Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)).card = S.card := by
  have hx' := Finset.mem_Icc.1 hx
  have e : (Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)
      = S.image (fun s => x + N - s) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, s, hs, h⟩
      exact ⟨s, hs, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      have := Finset.mem_Icc.1 (hS hs)
      exact ⟨by omega, s, hs, by omega⟩
  rw [e]
  refine Finset.card_image_of_injOn (fun s hs s' hs' h => ?_)
  have h1 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs))
  have h2 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs'))
  have h' : x + N - s = x + N - s' := h
  omega

/-- Double counting over the `2 N` translates: the weights of the sets
`W_τ = {x ∈ W : x + N = s + τ for some s ∈ S}` add up to `|S|` times the weight of `W`. -/
lemma wa_sum (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ) (hS : S ⊆ Finset.Icc 1 N)
    (hW : W ⊆ Finset.Icc 1 N) :
    ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = (S.card : ℝ) * ∑ x ∈ W, w x := by
  calc ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W,
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) :=
        Finset.sum_congr rfl (fun τ _ => Finset.sum_filter _ _)
    _ = ∑ x ∈ W, ∑ τ ∈ Finset.range (2 * N),
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) := Finset.sum_comm
    _ = ∑ x ∈ W, (S.card : ℝ) * w x := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, fiber_card N x S hS (hW hx), nsmul_eq_mul]
    _ = (S.card : ℝ) * ∑ x ∈ W, w x := by rw [Finset.mul_sum]

/-- Some translate carries at least the average weight. -/
lemma wa (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ) (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N)
    (hW : W ⊆ Finset.Icc 1 N) :
    ∃ τ : ℕ, (S.card : ℝ) * ∑ x ∈ W, w x ≤
      2 * (N : ℝ) * ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
  obtain ⟨τ, -, hle⟩ : ∃ τ ∈ Finset.range (2 * N),
      (S.card : ℝ) * (∑ x ∈ W, w x) / (2 * N) ≤
        ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega)) ?_
    rw [wa_sum N S W w hS hW, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    apply le_of_eq
    field_simp
  rw [div_le_iff₀ (by positivity)] at hle
  exact ⟨τ, le_of_le_of_eq hle (by ring)⟩

/-- Weighted form: a progression-free `A ⊆ T` carries the share `r_k(N) / (2 N)` of the weight of `T`. -/
theorem wfree : ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ x ∈ T, 0 ≤ w x) →
      ∃ A : Finset ℕ, A ⊆ T ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
        (Erdos142.r k N : ℝ) / N * (∑ x ∈ T, w x) ≤ 2 * ∑ a ∈ A, w a := by
  intro k N hk hN T hT w _
  have hk2 : 2 ≤ k := by omega
  obtain ⟨B, hB, hBfree, hBcard⟩ := exists_card_eq_r k N
  rw [isAPOfLengthFree_iff hk2] at hBfree
  obtain ⟨τ, hτ⟩ := wa N B T w hN hB hT
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨T.filter (fun x => ∃ s ∈ B, x + N = s + τ), Finset.filter_subset _ _, ?_, ?_⟩
  · rw [isAPOfLengthFree_iff hk2]
    intro a d hd hall
    have h0 := hall 0 (by omega)
    simp only [zero_mul, add_zero, Finset.coe_filter, Set.mem_ofPred_eq] at h0
    obtain ⟨-, b0, hb0, e0⟩ := h0
    apply hBfree b0 d hd
    intro i hi
    have hi' := hall i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi'
    obtain ⟨-, bi, hbi, ei⟩ := hi'
    have e : b0 + i * d = bi := by omega
    rw [e]
    exact Finset.mem_coe.2 hbi
  · rw [hBcard] at hτ
    rw [div_mul_eq_mul_div, div_le_iff₀ hNr]
    linarith

end E142Trans


namespace E142Trans

/-- A subset of `ZMod p` without a nontrivial `k`-term progression has at most `r k p` elements: the map
`x ↦ x.val + 1` is injective into `{1, …, p}`, and a progression `a, a + d, …` with `d > 0` in the image has
`d < p`, so it comes from the progression `a - 1, a - 1 + d, …` of `ZMod p` with `d ≠ 0`. -/
theorem zm_bound : ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r k p := by
  intro k p hk hp E hno
  haveI : NeZero p := ⟨by omega⟩
  have hinj : Set.InjOn (fun x : ZMod p => x.val + 1) (E : Set (ZMod p)) := by
    intro x _ y _ hxy
    have h' : x.val + 1 = y.val + 1 := hxy
    exact ZMod.val_injective p (by omega)
  have hcard : (E.image (fun x : ZMod p => x.val + 1)).card = E.card :=
    Finset.card_image_of_injOn hinj
  have hsub : E.image (fun x : ZMod p => x.val + 1) ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hn
    have hlt := ZMod.val_lt x
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hfree : ((E.image (fun x : ZMod p => x.val + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    rw [isAPOfLengthFree_iff hk]
    intro a d hd hall
    apply hno
    obtain ⟨x0, hx0, e0⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hall 0 (by omega)))
    obtain ⟨x1, hx1, e1⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hall 1 (by omega)))
    have l0 := ZMod.val_lt x0
    have l1 := ZMod.val_lt x1
    have e0' : x0.val + 1 = a + 0 * d := e0
    have e1' : x1.val + 1 = a + 1 * d := e1
    have hdp : d < p := by omega
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro hz
      rw [ZMod.natCast_eq_zero_iff] at hz
      exact absurd (Nat.le_of_dvd hd hz) (by omega)
    · intro i hi
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hall i hi))
      have e' : x.val + 1 = a + i * d := e
      have h2 : (a - 1) + i * d = x.val := by omega
      have h3 : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
        calc ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p)
            = (((a - 1) + i * d : ℕ) : ZMod p) := by push_cast; ring
          _ = ((x.val : ℕ) : ZMod p) := by rw [h2]
          _ = x := ZMod.natCast_zmod_val x
      rw [h3]
      exact hx
  have hle := card_le_r _ hsub hfree
  omega

end E142Trans

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R3.H1 :=
  E142Trans.zm_bound
