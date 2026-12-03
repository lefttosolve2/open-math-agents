import OMAStatements.S_arxiv_1809_08330
import Mathlib

/-!
Setting p i to zero only enlarges every set below p t (t ≥ 0), so r ≤ rZero. If p i is below the
threshold at rZero, the two sets agree there, hence rZero is eligible for p and rZero = r.
If rZero = r but p i is above the threshold at r, then the zeroed vector has at least r + 1 values
below the threshold at r, hence at r + 1, so r + 1 is eligible for it: contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330.main := by
  intro n p _ α hα i r rZero
  have hα0 : 0 < α := hα.1
  have thr_nonneg : ∀ k : ℕ, 0 ≤ OMA.S_arxiv_1809_08330.threshold n α k := by
    intro k
    unfold OMA.S_arxiv_1809_08330.threshold
    have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_nonneg (mul_nonneg hα0.le h1) h2
  have thr_mono : ∀ a b : ℕ, a ≤ b →
      OMA.S_arxiv_1809_08330.threshold n α a ≤ OMA.S_arxiv_1809_08330.threshold n α b := by
    intro a b hab
    unfold OMA.S_arxiv_1809_08330.threshold
    have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hα0.le) (Nat.cast_nonneg n)
  have mem_below : ∀ (q : Fin n → ℝ) (t : ℝ) (j : Fin n),
      j ∈ OMA.S_arxiv_1809_08330.below q t ↔ q j ≤ t := by
    intro q t j
    simp only [OMA.S_arxiv_1809_08330.below, Finset.mem_filter, Finset.mem_univ, true_and]
  have mem_elig : ∀ (q : Fin n → ℝ) (k : ℕ), k ∈ OMA.S_arxiv_1809_08330.eligible q α ↔
      k < n + 1 ∧ k ≤ (OMA.S_arxiv_1809_08330.below q (OMA.S_arxiv_1809_08330.threshold n α k)).card := by
    intro q k
    simp only [OMA.S_arxiv_1809_08330.eligible, Finset.mem_filter, Finset.mem_range]
  have below_mono : ∀ (q : Fin n → ℝ) (t s : ℝ), t ≤ s →
      OMA.S_arxiv_1809_08330.below q t ⊆ OMA.S_arxiv_1809_08330.below q s := by
    intro q t s hts j hj
    rw [mem_below] at hj ⊢
    exact hj.trans hts
  have card_le_n : ∀ (q : Fin n → ℝ) (t : ℝ), (OMA.S_arxiv_1809_08330.below q t).card ≤ n := by
    intro q t
    have h := Finset.card_le_univ (OMA.S_arxiv_1809_08330.below q t)
    rwa [Fintype.card_fin] at h
  have memR : r ∈ OMA.S_arxiv_1809_08330.eligible p α := Finset.max'_mem _ _
  have leR : ∀ k ∈ OMA.S_arxiv_1809_08330.eligible p α, k ≤ r := fun k hk => Finset.le_max' _ k hk
  have memR0 : rZero ∈ OMA.S_arxiv_1809_08330.eligible (Function.update p i 0) α :=
    Finset.max'_mem _ _
  have leR0 : ∀ k ∈ OMA.S_arxiv_1809_08330.eligible (Function.update p i 0) α, k ≤ rZero :=
    fun k hk => Finset.le_max' _ k hk
  have sub_below : ∀ t : ℝ, 0 ≤ t →
      OMA.S_arxiv_1809_08330.below p t ⊆ OMA.S_arxiv_1809_08330.below (Function.update p i 0) t := by
    intro t ht j hj
    rw [mem_below] at hj ⊢
    by_cases hji : j = i
    · rw [hji, Function.update_self]
      exact ht
    · rw [Function.update_of_ne hji]
      exact hj
  have hRR0 : r ≤ rZero := by
    have h := (mem_elig p r).mp memR
    apply leR0
    exact (mem_elig _ r).mpr ⟨h.1, h.2.trans (Finset.card_le_card (sub_below _ (thr_nonneg r)))⟩
  have hb : p i ≤ OMA.S_arxiv_1809_08330.threshold n α rZero → rZero = r := by
    intro hpi
    have below_eq : OMA.S_arxiv_1809_08330.below p (OMA.S_arxiv_1809_08330.threshold n α rZero) =
        OMA.S_arxiv_1809_08330.below (Function.update p i 0)
          (OMA.S_arxiv_1809_08330.threshold n α rZero) := by
      ext j
      rw [mem_below, mem_below]
      by_cases hji : j = i
      · rw [hji, Function.update_self]
        exact ⟨fun _ => thr_nonneg rZero, fun _ => hpi⟩
      · rw [Function.update_of_ne hji]
    have h := (mem_elig _ rZero).mp memR0
    have h2 : rZero ≤ r := leR rZero ((mem_elig p rZero).mpr ⟨h.1, by rw [below_eq]; exact h.2⟩)
    omega
  have hc : rZero = r → p i ≤ OMA.S_arxiv_1809_08330.threshold n α rZero := by
    intro heq
    by_contra hlt
    rw [heq] at hlt
    have hlt' := not_le.mp hlt
    have hi1 : i ∉ OMA.S_arxiv_1809_08330.below p (OMA.S_arxiv_1809_08330.threshold n α r) := by
      rw [mem_below]
      exact not_le.mpr hlt'
    have hi2 : i ∈ OMA.S_arxiv_1809_08330.below (Function.update p i 0)
        (OMA.S_arxiv_1809_08330.threshold n α r) := by
      rw [mem_below, Function.update_self]
      exact thr_nonneg r
    have hsub := sub_below _ (thr_nonneg r)
    have hcard : (OMA.S_arxiv_1809_08330.below p (OMA.S_arxiv_1809_08330.threshold n α r)).card <
        (OMA.S_arxiv_1809_08330.below (Function.update p i 0)
          (OMA.S_arxiv_1809_08330.threshold n α r)).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨i, hi2, hi1⟩)
    have hcard2 := Finset.card_le_card (below_mono (Function.update p i 0) _ _
      (thr_mono r (r + 1) (Nat.le_succ r)))
    have hR := ((mem_elig p r).mp memR).2
    have hn2 := card_le_n (Function.update p i 0) (OMA.S_arxiv_1809_08330.threshold n α (r + 1))
    have hmem : r + 1 ∈ OMA.S_arxiv_1809_08330.eligible (Function.update p i 0) α :=
      (mem_elig _ (r + 1)).mpr ⟨by omega, by omega⟩
    have h3 := leR0 (r + 1) hmem
    omega
  refine ⟨⟨fun h1 => h1.trans (thr_mono _ _ hRR0), fun h2 => ?_⟩, ⟨hb, hc⟩⟩
  rw [← hb h2]
  exact h2
