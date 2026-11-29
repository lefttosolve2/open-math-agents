import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5
import Mathlib
import FormalConjectures.ErdosProblems.«142»

open Erdos142

namespace OMAProofDyadicInterp


lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

theorem bdd (k N : ℕ) : BddAbove {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N),
    ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem card_le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N :=
  le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩

theorem exists_opt (k N : ℕ) (hk : 1 < k) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  have hmem : r k N ∈ {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply Nat.sSup_mem
    · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
      rw [apFree_iff hk]
      rintro ⟨a, d, -, h⟩
      simpa using h 0 (by omega)
    · exact bdd k N
  obtain ⟨S, hS, hf, hc⟩ := hmem
  exact ⟨S, hS, hf, hc⟩

theorem subadd (k M N : ℕ) (hk : 2 ≤ k) : r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hc⟩ := exists_opt k (M + N) (by omega)
  have hSb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ M + N := fun x hx => Finset.mem_Icc.mp (hS hx)
  set S1 := S.filter (fun x => x ≤ M) with hS1
  set S2' := S.filter (fun x => ¬ x ≤ M) with hS2'
  set S2 := S2'.image (fun x => x - M) with hS2
  have hsplit : S1.card + S2'.card = S.card := Finset.card_filter_add_card_filter_not _
  have hc2 : S2.card = S2'.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    simp only [hS2', Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    simp only at hxy
    omega
  have h1 : S1.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      rw [hS1, Finset.mem_filter] at hx
      have := hSb x hx.1
      rw [Finset.mem_Icc]; omega
    · exact fun t ht => hf t (ht.trans (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have h2 : S2.card ≤ r k N := by
    apply card_le_r
    · intro x hx
      rw [hS2, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hS2', Finset.mem_filter] at hy
      have := hSb y hy.1
      rw [Finset.mem_Icc]; omega
    · rw [apFree_iff (by omega)]
      rintro ⟨a, d, hd, h⟩
      rw [apFree_iff (by omega)] at hf
      apply hf
      refine ⟨a + M, d, hd, fun i hi => ?_⟩
      have := h i hi
      rw [Finset.mem_coe, hS2, Finset.mem_image] at this
      obtain ⟨y, hy, hye⟩ := this
      rw [hS2', Finset.mem_filter] at hy
      have hyx : a + M + i * d = y := by omega
      rw [Finset.mem_coe, hyx]; exact hy.1
  omega

theorem r_mono_N (k : ℕ) : Monotone (r k) := by
  intro N N' hN
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup' (bdd k N')
  rintro _ ⟨S, hS, hf, rfl⟩
  exact ⟨S, hS.trans (Finset.Icc_subset_Icc le_rfl hN), hf, rfl⟩

/-- Interpolating a power-of-two bound to all `N`: with `2^m ≤ N < 2^(m+1)`, use monotonicity of
`r 4`, subadditivity `r 3 (2M) ≤ 2 r 3 M`, and `2^(m+1) ≤ 2N`. -/
theorem solve (θ C₀ : ℝ) (m₀ : ℕ) (hθ : 0 < θ) (hC : 0 < C₀)
    (h : ∀ m : ℕ, m₀ ≤ m →
      (r 4 (2 ^ m) : ℝ) ≤ C₀ * ((2 ^ m : ℕ) : ℝ) * ((r 3 (2 ^ m) : ℝ) / ((2 ^ m : ℕ) : ℝ)) ^ θ)
    (N : ℕ) (hN : 2 ^ m₀ ≤ N) :
    (r 4 N : ℝ) ≤ (2 * (2 : ℝ) ^ θ * C₀) * (N : ℝ) * ((r 3 N : ℝ) / (N : ℝ)) ^ θ := by
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := m₀); omega
  set m := Nat.log 2 N with hm
  have hm1 : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN0
  have hm2 : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hmm : m₀ ≤ m := by
    by_contra hc
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show m + 1 ≤ m₀ by omega)
    omega
  have key := h (m + 1) (by omega)
  have h4 : (r 4 N : ℝ) ≤ r 4 (2 ^ (m + 1)) := by exact_mod_cast r_mono_N 4 hm2.le
  have h3a : r 3 (2 ^ (m + 1)) ≤ 2 * r 3 N := by
    have h1 := subadd 3 (2 ^ m) (2 ^ m) (by norm_num)
    have h2 := r_mono_N 3 hm1
    have e : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
    rw [e] at h1
    omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  set P : ℝ := ((2 ^ (m + 1) : ℕ) : ℝ) with hP
  have hPN : (N : ℝ) < P := by rw [hP]; exact_mod_cast hm2
  have hPpos : 0 < P := hNr.trans hPN
  have hP2 : P ≤ 2 * N := by
    rw [hP]
    have : 2 ^ (m + 1) ≤ 2 * N := by rw [pow_succ]; omega
    exact_mod_cast this
  set X : ℝ := (r 3 N : ℝ) / (N : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ (r 3 (2 ^ (m + 1)) : ℝ) / P := by positivity
  have hY : (r 3 (2 ^ (m + 1)) : ℝ) / P ≤ 2 * X := by
    rw [div_le_iff₀ hPpos, hX]
    have ha : (r 3 (2 ^ (m + 1)) : ℝ) ≤ 2 * (r 3 N : ℝ) := by exact_mod_cast h3a
    have e : 2 * ((r 3 N : ℝ) / N) * P = 2 * (r 3 N : ℝ) * (P / N) := by ring
    rw [e]
    have h1 : 1 ≤ P / N := (one_le_div hNr).mpr hPN.le
    have hb : (0 : ℝ) ≤ r 3 N := by positivity
    nlinarith
  have hYθ : ((r 3 (2 ^ (m + 1)) : ℝ) / P) ^ θ ≤ (2 : ℝ) ^ θ * X ^ θ := by
    rw [← Real.mul_rpow (by norm_num) hX0]
    exact Real.rpow_le_rpow hY0 hY hθ.le
  calc (r 4 N : ℝ) ≤ r 4 (2 ^ (m + 1)) := h4
    _ ≤ C₀ * P * ((r 3 (2 ^ (m + 1)) : ℝ) / P) ^ θ := key
    _ ≤ C₀ * (2 * N) * ((2 : ℝ) ^ θ * X ^ θ) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hP2 hC.le) hYθ (by positivity) (by positivity)
    _ = (2 * (2 : ℝ) ^ θ * C₀) * (N : ℝ) * X ^ θ := by ring

end OMAProofDyadicInterp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5.H1 := by
  intro θ C₀ m₀ hθ hC h N hN
  exact OMAProofDyadicInterp.solve θ C₀ m₀ hθ hC h N hN
