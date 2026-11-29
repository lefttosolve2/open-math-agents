import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1
import Mathlib

/-!
# The block-avoidance density bound for 5-AP-free sets

Any set `S ⊆ {1, …, N}` free of 5-term arithmetic progressions satisfies
`5 * card S ≤ 4 * (N + 4)`.

The argument is a double count.  Five consecutive integers form a 5-term progression with
difference one, so such a set contains no five consecutive integers.  Consider the pairs
`(s, i)` with `s ∈ S` and `i < 5`; the map `(s, i) ↦ s + i` lands in `{1, …, N + 4}`, and a
fibre of a given value `y` is read off from `s ∈ S ∩ [y - 4, y]`, which has at most four
elements.  Hence `5 * card S ≤ 4 * (N + 4)`.
-/

open Finset

/-- Five consecutive integers form a 5-term arithmetic progression. -/
lemma ap5_run_isAP (a : ℕ) :
    Set.IsAPOfLength (((Finset.range 5).image (fun n => a + n) : Finset ℕ) : Set ℕ) (5 : ℕ∞) := by
  refine ⟨a, 1, ?_, ?_⟩
  · show ENat.card (((Finset.range 5).image (fun n => a + n) : Finset ℕ) : Set ℕ) = 5
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
    simp
  · ext x
    simp only [Finset.coe_image, Finset.mem_image, Finset.mem_range, Set.mem_ofPred_eq, nsmul_eq_mul,
      mul_one]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by simpa using hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by simpa using hn, rfl⟩

/-- A set free of 5-term progressions contains no five consecutive integers. -/
lemma ap5_no_run {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree (5 : ℕ∞)) (a : ℕ)
    (h : a ∈ S ∧ a + 1 ∈ S ∧ a + 2 ∈ S ∧ a + 3 ∈ S ∧ a + 4 ∈ S) : False := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hsub : (((Finset.range 5).image (fun n => a + n) : Finset ℕ) : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    have hx' : x ∈ (Finset.range 5).image (fun n => a + n) := by simpa using hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx'
    rw [Finset.mem_range] at hn
    interval_cases n
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
  have := hfree _ hsub (ap5_run_isAP a)
  simp at this

/-- The block bound `5 * card S ≤ 4 * (N + 4)` for 5-AP-free `S ⊆ {1, …, N}`. -/
theorem ap5_block_bound (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree (5 : ℕ∞)) : 5 * S.card ≤ 4 * (N + 4) := by
  classical
  have hrun : ∀ a : ℕ, ¬ (a ∈ S ∧ a + 1 ∈ S ∧ a + 2 ∈ S ∧ a + 3 ∈ S ∧ a + 4 ∈ S) :=
    fun a h => ap5_no_run hfree a h
  set P : Finset (ℕ × ℕ) := S ×ˢ Finset.range 5 with hP
  set f : ℕ × ℕ → ℕ := fun p => p.1 + p.2 with hf
  have hPcard : P.card = 5 * S.card := by
    simp [hP, Finset.card_product, mul_comm]
  have hfib : ∀ y ∈ P.image f, (P.filter (fun p => f p = y)).card ≤ 4 := by
    intro y _
    set T : Finset ℕ := S.filter (fun s => s ≤ y ∧ y ≤ s + 4) with hT
    have hTsub : T ⊆ S := by
      rw [hT]
      exact Finset.filter_subset _ _
    have hTle : T.card ≤ 4 := by
      have hsub : T ⊆ Finset.Icc (y - 4) y := by
        intro s hs
        simp only [hT, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
        omega
      have h5 : T.card ≤ (Finset.Icc (y - 4) y).card := Finset.card_le_card hsub
      rcases Nat.lt_or_ge y 4 with hy | hy
      · have hc : (Finset.Icc (y - 4) y).card ≤ 4 := by
          rw [Nat.card_Icc]
          omega
        omega
      · by_contra hcon
        have hc : (Finset.Icc (y - 4) y).card = 5 := by
          rw [Nat.card_Icc]
          omega
        have hT5 : T.card = 5 := by omega
        have hTeq : T = Finset.Icc (y - 4) y := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hmem : ∀ i < 5, y - 4 + i ∈ S := by
          intro i hi
          have hiT : y - 4 + i ∈ T := by
            rw [hTeq]
            simp only [Finset.mem_Icc]
            omega
          exact hTsub hiT
        exact hrun (y - 4) ⟨by simpa using hmem 0 (by norm_num),
          by simpa using hmem 1 (by norm_num), by simpa using hmem 2 (by norm_num),
          by simpa using hmem 3 (by norm_num), by simpa using hmem 4 (by norm_num)⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) ↑(P.filter (fun p => f p = y)) := by
      rintro ⟨a, b⟩ hp ⟨c, d⟩ hq heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hf] at hp hq heq
      subst heq
      have : b = d := by omega
      simp [this]
    have hmaps : ∀ p ∈ P.filter (fun p => f p = y), p.1 ∈ T := by
      intro p hp
      have hp1 : p ∈ S ×ˢ Finset.range 5 := by simpa [hP] using (Finset.mem_filter.mp hp).1
      have hp2 : f p = y := (Finset.mem_filter.mp hp).2
      obtain ⟨hpS, hp5⟩ := Finset.mem_product.mp hp1
      rw [Finset.mem_range] at hp5
      rw [hf] at hp2
      simp only [hT, Finset.mem_filter]
      obtain ⟨p1, p2⟩ := p
      simp only at hp2 ⊢
      exact ⟨hpS, by omega, by omega⟩
    exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) hTle
  have hsplit := Finset.card_eq_sum_card_fiberwise (s := P) (t := P.image f) (f := f)
    (fun p hp => Finset.mem_image_of_mem f hp)
  have himgcard : (P.image f).card ≤ N + 4 := by
    have hsub : P.image f ⊆ Finset.Icc 1 (N + 4) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨p1, p2⟩ := p
      have hpP : (p1, p2) ∈ S ×ˢ Finset.range 5 := by simpa [hP] using hp
      have hpS : p1 ∈ S := (Finset.mem_product.mp hpP).1
      have hp5 : p2 < 5 := by
        have h := (Finset.mem_product.mp hpP).2
        simpa using h
      have h1 := hS hpS
      simp only [Finset.mem_Icc] at h1 ⊢
      simp only [hf]
      omega
    calc (P.image f).card ≤ (Finset.Icc 1 (N + 4)).card := Finset.card_le_card hsub
      _ = N + 4 := by simp
  calc 5 * S.card = P.card := hPcard.symm
    _ = ∑ y ∈ P.image f, (P.filter (fun p => f p = y)).card := hsplit
    _ ≤ ∑ y ∈ P.image f, 4 := Finset.sum_le_sum hfib
    _ = 4 * (P.image f).card := by simp [Finset.sum_const, mul_comm]
    _ ≤ 4 * (N + 4) := by omega

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1.H1 := by
  intro N S hS hfree
  exact ap5_block_bound N S hS hfree
