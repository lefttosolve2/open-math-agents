import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3
import Mathlib

/-!
# Step: a lower bound for `∑_{n ≤ N} (log n)^s / n`, or the averaging inequality with that weight

* `harm_lower`, `harm_sqrt`: `∑_{m < n ≤ N} 1/n ≥ log (N + 1) - log (m + 1)` (induction, `log x ≤ x - 1`), hence
  `∑_{√N < n ≤ N} 1/n ≥ (2/5) log N` for `N ≥ 1024`.
* `logsum_core`, `logsum_full`: each `n > √N` has `log n ≥ (log N) / 2`, so
  `∑_{n ≤ N} (log n)^s / n ≥ ((log N) / 2)^s · (2/5) log N = c (log N)^(1+s)` with `c = (2/5) / 2^s`.
* `ls_a`: that bound for large `N`. `ls_b`: `D (log N)^(1 + s/2)` is below it once `(log N)^(s/2) ≥ D / c`.
* `harm_b`: for `k ≥ 2` and `T = {1, …, N}`, some translate of an extremal `k`-AP-free set meets `T` in a set `A`
  with `(r k N / N) ∑_T w ≤ 2 ∑_A w` for the weight `w n = (log n)^s / n` (`wfree2`: the `2 N` translates cover
  each point exactly `r k N` times), and `ls_a` bounds `∑_T w` from below; `D = 5 · 2^s`.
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

/-- A set each of whose points is a fixed translate of a point of a `k`-AP-free set is `k`-AP-free. -/
lemma free_of_shift' {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ} {T : Set ℕ} {u v : ℕ}
    (hS : (S : Set ℕ).IsAPOfLengthFree k) (hT : ∀ x ∈ T, ∃ s ∈ S, x + u = s + v) :
    T.IsAPOfLengthFree k := by
  rw [isAPOfLengthFree_iff hk] at hS ⊢
  intro a d hd hall
  obtain ⟨s0, hs0, e0⟩ := hT (a + 0 * d) (hall 0 (by omega))
  apply hS s0 d hd
  intro i hi
  obtain ⟨si, hsi, ei⟩ := hT (a + i * d) (hall i hi)
  have e : s0 + i * d = si := by omega
  rw [e]
  exact Finset.mem_coe.2 hsi

/-- `r k N ≥ 1` for `k ≥ 2`, `N ≥ 1`: a singleton has no progression. -/
theorem wfree2 : ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 N →
    ∀ w : ℕ → ℝ,
      ∃ A : Finset ℕ, A ⊆ T ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
        (Erdos142.r k N : ℝ) / N * (∑ x ∈ T, w x) ≤ 2 * ∑ a ∈ A, w a := by
  intro k N hk2 hN T hT w
  obtain ⟨B, hB, hBfree, hBcard⟩ := exists_card_eq_r k N
  obtain ⟨τ, hτ⟩ := wa N B T w hN hB hT
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨T.filter (fun x => ∃ s ∈ B, x + N = s + τ), Finset.filter_subset _ _, ?_, ?_⟩
  · refine free_of_shift' hk2 hBfree (u := N) (v := τ) (fun x hx => ?_)
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  · rw [hBcard] at hτ
    rw [div_mul_eq_mul_div, div_le_iff₀ hNr]
    linarith

/-- The same on `{0, …, N - 1}` with all of it as the ground set. -/
theorem wrange0 : ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ w : ℕ → ℝ,
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤ (2 * (N : ℝ)) * ∑ n ∈ A, w n := by
  intro k N hk hN w
  obtain ⟨A', hA', hfree, hineq⟩ :=
    wfree2 k N hk hN (Finset.Icc 1 N) (Finset.Subset.refl _) (fun x => w (x - 1))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum1 : ∑ x ∈ Finset.Icc 1 N, w (x - 1) = ∑ n ∈ Finset.range N, w n := by
    refine Finset.sum_nbij' (fun x => x - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have := Finset.mem_Icc.1 hx
      exact Finset.mem_range.2 (by omega)
    · intro n hn
      have := Finset.mem_range.1 hn
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro x hx
      have := Finset.mem_Icc.1 hx
      show x - 1 + 1 = x
      omega
    · intro n _
      show n + 1 - 1 = n
      omega
    · intro x _
      rfl
  have hinj : Set.InjOn (fun x : ℕ => x - 1) (A' : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := Finset.mem_Icc.1 (hA' (Finset.mem_coe.1 hx))
    have h2 := Finset.mem_Icc.1 (hA' (Finset.mem_coe.1 hy))
    simp only at hxy
    omega
  refine ⟨A'.image (fun x => x - 1), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := Finset.mem_Icc.1 (hA' hx)
    exact Finset.mem_range.2 (by omega)
  · refine free_of_shift' hk hfree (u := 1) (v := 0) (fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have := Finset.mem_Icc.1 (hA' hx)
    exact ⟨x, hx, by omega⟩
  · rw [Finset.sum_image hinj]
    beta_reduce at hineq
    rw [hsum1, div_mul_eq_mul_div, div_le_iff₀ hNr] at hineq
    linarith

theorem wrange : ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤ (2 * (N : ℝ)) * ∑ n ∈ A, w n :=
  fun k N hk hN w _ => wrange0 k N hk hN w

/-- Telescoped weights `F (n + 1) - F n` of a monotone `F` with `F 0 = 0`. -/
theorem wtele : ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ F : ℕ → ℝ, Monotone F → F 0 = 0 →
    ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * F N ≤ 2 * (N : ℝ) * ∑ n ∈ B, (F (n + 1) - F n) := by
  intro k N hk hN F hF hF0
  obtain ⟨B, hB, hfree, h⟩ := wrange k N (by omega) hN (fun n => F (n + 1) - F n)
    (fun n => sub_nonneg.2 (hF (Nat.le_succ n)))
  refine ⟨B, hB, hfree, ?_⟩
  rw [Finset.sum_range_sub, hF0, sub_zero] at h
  exact h

end E142Trans

namespace E142Misc

lemma harm_lower (m : ℕ) : ∀ N : ℕ, m ≤ N →
    Real.log ((N : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤ ∑ n ∈ Finset.Ioc m N, (n : ℝ)⁻¹ := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1 + 1) hpos)
    rw [Real.log_div (by positivity) hpos.ne'] at h1
    have e : ((N : ℝ) + 1 + 1) / ((N : ℝ) + 1) - 1 = (((N + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      field_simp
      ring
    rw [e] at h1
    push_cast at h1 ⊢
    linarith

/-- `∑_{√N < n ≤ N} 1 / n ≥ (2/5) log N` for `N ≥ 1024`. -/
lemma harm_sqrt (N : ℕ) (hN : 1024 ≤ N) :
    2 / 5 * Real.log (N : ℝ) ≤ ∑ n ∈ Finset.Icc (Nat.sqrt N + 1) N, (n : ℝ)⁻¹ := by
  have hs2 : Nat.sqrt N ^ 2 ≤ N := Nat.sqrt_le' N
  have hs3 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hs1 : 1 ≤ Nat.sqrt N := by
    by_contra h
    have h0 : Nat.sqrt N = 0 := by omega
    rw [h0] at hs3
    norm_num at hs3
    omega
  have hsN : Nat.sqrt N ≤ N := le_trans (Nat.le_self_pow (by norm_num) _) hs2
  have h := harm_lower (Nat.sqrt N) N hsN
  rw [Finset.Icc_add_one_left_eq_Ioc]
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsr : (1 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hs1
  have hlogs : 2 * Real.log (Nat.sqrt N : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : ((Nat.sqrt N : ℝ)) ^ 2 ≤ N := by exact_mod_cast hs2
    have h3 := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at h3
  have hlog1 : Real.log ((Nat.sqrt N : ℝ) + 1) ≤ Real.log 2 + Real.log (Nat.sqrt N : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog2 : 10 * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h2 : ((2 : ℝ)) ^ 10 ≤ N := by
      have h1024 : (1024 : ℝ) ≤ N := by exact_mod_cast hN
      have e10 : ((2 : ℝ)) ^ 10 = 1024 := by norm_num
      rw [e10]
      exact h1024
    have h3 := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at h3
  have hlogN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log hNr (by linarith)
  linarith

/-- Reciprocal sum of a `k`-AP-free subset of `(√N, N]` of size-weighted share `r k N / N`. -/
theorem harm_a : ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ, 3 ≤ k → ∃ A : Finset ℕ,
    A ⊆ Finset.Icc (Nat.sqrt N + 1) N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
    (Erdos142.r k N : ℝ) * Real.log (N : ℝ) / (5 * (N : ℝ)) ≤ ∑ a ∈ A, (a : ℝ)⁻¹ := by
  filter_upwards [Filter.eventually_ge_atTop 1024] with N hN k hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hT : Finset.Icc (Nat.sqrt N + 1) N ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc_left (by omega)
  obtain ⟨A, hA, hfree, h⟩ := E142Trans.wfree2 k N (by omega) (by omega)
    (Finset.Icc (Nat.sqrt N + 1) N) hT (fun x => (x : ℝ)⁻¹)
  refine ⟨A, hA, hfree, ?_⟩
  have hcore := harm_sqrt N hN
  have hr0 : (0 : ℝ) ≤ Erdos142.r k N := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ hNr] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hcore hr0]

end E142Misc

namespace E142Misc

/-- `∑_{√N < n ≤ N} (log n)^s / n ≥ ((log N) / 2)^s · (2/5) log N`: each `n > √N` has `log n ≥ (log N) / 2`. -/
lemma logsum_core (s : ℝ) (hs : 0 < s) (N : ℕ) (hN : 1024 ≤ N) :
    Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 / 5 * Real.log (N : ℝ)) ≤
      ∑ n ∈ Finset.Icc (Nat.sqrt N + 1) N, Real.log (n : ℝ) ^ s / (n : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hterm : ∀ n ∈ Finset.Icc (Nat.sqrt N + 1) N,
      Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (n : ℝ)⁻¹ ≤ Real.log (n : ℝ) ^ s / (n : ℝ) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsq : N < n ^ 2 := lt_of_lt_of_le (Nat.lt_succ_sqrt' N) (Nat.pow_le_pow_left hn1 2)
    have hlog : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
      have h2 : (N : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hsq.le
      have h3 := Real.log_le_log hNr h2
      rw [Real.log_pow, Nat.cast_ofNat] at h3
      linarith
    have hpow : (Real.log (N : ℝ) / 2) ^ s ≤ Real.log (n : ℝ) ^ s :=
      Real.rpow_le_rpow (div_nonneg hL0 (by norm_num)) hlog hs.le
    rw [Real.div_rpow hL0 (by norm_num)] at hpow
    rw [div_eq_mul_inv (Real.log (n : ℝ) ^ s)]
    exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.2 hnpos.le)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hcore := harm_sqrt N hN
  have hc0 : 0 ≤ Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s :=
    div_nonneg (Real.rpow_nonneg hL0 s) (Real.rpow_nonneg (by norm_num) s)
  exact le_trans (mul_le_mul_of_nonneg_left hcore hc0) hsum

lemma logsum_full (s : ℝ) (hs : 0 < s) (N : ℕ) (hN : 1024 ≤ N) :
    Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 / 5 * Real.log (N : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ^ s / (n : ℝ) := by
  refine le_trans (logsum_core s hs N hN) ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
  intro n _ _
  exact div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) s) (Nat.cast_nonneg n)

theorem harm_b : ∀ s : ℝ, 0 < s → ∀ k : ℕ, 3 ≤ k → ∃ D : ℝ, 0 < D ∧
    ∀ᶠ N : ℕ in Filter.atTop, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * Real.log (N : ℝ) ^ (1 + s) ≤
        (N : ℝ) * (D * ∑ n ∈ A, Real.log (n : ℝ) ^ s / (n : ℝ)) := by
  intro s hs k hk
  have hP : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  refine ⟨5 * (2 : ℝ) ^ s, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1024] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨A, hA, hfree, h⟩ := E142Trans.wfree2 k N (by omega) (by omega)
    (Finset.Icc 1 N) (Finset.Subset.refl _) (fun n => Real.log (n : ℝ) ^ s / (n : ℝ))
  refine ⟨A, hA, hfree, ?_⟩
  have hcore := logsum_full s hs N hN
  have hr0 : (0 : ℝ) ≤ Erdos142.r k N := Nat.cast_nonneg _
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h' : (Erdos142.r k N : ℝ) / N * (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ^ s / (n : ℝ)) ≤
      2 * ∑ n ∈ A, Real.log (n : ℝ) ^ s / (n : ℝ) := h
  rw [div_mul_eq_mul_div, div_le_iff₀ hNr] at h'
  have e1 : Real.log (N : ℝ) ^ (1 + s) = Real.log (N : ℝ) * Real.log (N : ℝ) ^ s := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
  have eX : Real.log (N : ℝ) ^ s = Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 : ℝ) ^ s :=
    (div_mul_cancel₀ _ hP.ne').symm
  have h1 := mul_le_mul_of_nonneg_left hcore hr0
  have h2 : (Erdos142.r k N : ℝ) * (Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s) * Real.log (N : ℝ) ≤
      5 * (∑ n ∈ A, Real.log (n : ℝ) ^ s / (n : ℝ)) * N := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hP.le
  rw [e1]
  calc (Erdos142.r k N : ℝ) * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ s)
      = (Erdos142.r k N : ℝ) * (Real.log (N : ℝ) *
          (Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 : ℝ) ^ s)) := by rw [← eX]
    _ ≤ (N : ℝ) * (5 * (2 : ℝ) ^ s * ∑ n ∈ A, Real.log (n : ℝ) ^ s / (n : ℝ)) := by
        linarith

end E142Misc

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3.H1 :=
  E142Misc.harm_b
