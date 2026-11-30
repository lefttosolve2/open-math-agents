import FormalConjectures.ErdosProblems.«876»

/-! Prefix-sum packing proof that any subset-sum-free infinite set of positive integers has
natural density 0: shifting the tail `T` by the `k` distinct prefix sums of a `k`-element subset
`F ⊆ A` produces `k * |T|` pairwise distinct elements in `range (n + ∑ F)`. -/

open Finset Erdos876 Filter

theorem OMA.solution : type_of% @Erdos876.erdos_876.variants.density_zero := by
  classical
  intro A ha hs
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  obtain ⟨F, hF, hFc⟩ := ha.exists_subset_card_eq k
  let S := ∑ a ∈ F, a
  let L := S + 1
  refine ⟨S + k * L + 1, fun n hn => ?_⟩
  let T := ((range n).filter (· ∈ A)) \ range L
  let f (p : ℕ × ℕ) := (∑ a ∈ F.filter (· < p.1), a) + p.2
  have hcoll {i j x y} (hi : i ∈ F) (hij : i < j) (hx : x ∈ A) (hy : y ∈ A) (hL : L ≤ y)
      (he : f (i, x) = f (j, y)) : False := by
    let D := F.filter (· < j) \ F.filter (· < i)
    have hsum : (∑ a ∈ D, a) + ∑ a ∈ F.filter (· < i), a = ∑ a ∈ F.filter (· < j), a :=
      sum_sdiff fun a h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans hij⟩
    have hle : i ≤ ∑ a ∈ D, a :=
      single_le_sum (f := fun a => a) (fun _ _ => Nat.zero_le _) (by simp [D, hi, hij])
    have hpos := (hs i (hF hi)).1
    have hlt : ∀ a ∈ F, a < y := fun a h =>
      lt_of_le_of_lt (single_le_sum (f := fun a => a) (fun _ _ => Nat.zero_le _) h) (by omega)
    have hD : ∀ a ∈ D, a ∈ F := fun a h => (mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    have hyx : y < x := by dsimp [f] at he; omega
    refine (hs x hx).2 ⟨insert y D, fun a h => ?_, ?_⟩
    · rcases mem_insert.mp h with rfl | h
      · exact ⟨hy, hyx⟩
      · exact ⟨hF (hD a h), (hlt a (hD a h)).trans hyx⟩
    · rw [sum_insert fun hm => lt_irrefl y (hlt y (hD y hm))]
      dsimp [f] at he; omega
  have hinj : Set.InjOn f ↑(F ×ˢ T) := by
    rintro ⟨i, x⟩ hix ⟨j, y⟩ hjy he
    simp only [mem_coe, mem_product, T, Finset.mem_sdiff, mem_filter, mem_range, not_lt] at hix hjy
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hcoll hix.1 h hix.2.1.2 hjy.2.1.2 hjy.2.2 he).elim
    · simp_all [f]
    · exact (hcoll hjy.1 h hjy.2.1.2 hix.2.1.2 hix.2.2 he.symm).elim
  have hpack : k * T.card ≤ n + S := by
    have hsub : (F ×ˢ T).image f ⊆ range (n + S) := by
      rintro _ hv; obtain ⟨⟨i, y⟩, hp, rfl⟩ := mem_image.mp hv
      simp only [mem_product, T, Finset.mem_sdiff, mem_filter, mem_range] at hp
      have : ∑ a ∈ F.filter (· < i), a ≤ S := sum_le_sum_of_subset (filter_subset _ _)
      exact mem_range.mpr (by dsimp [f]; omega)
    simpa [hFc, card_image_of_injOn hinj] using card_le_card hsub
  have hU : (((range n).filter (· ∈ A)) : Set ℕ) = A ∩ Set.Iio n := by ext y; simp [and_comm]
  have hcard : ((range n).filter (· ∈ A)).card ≤ T.card + L := by
    have := card_sdiff_add_card_inter ((range n).filter (· ∈ A)) (range L)
    have := card_le_card (inter_subset_right (s₁ := (range n).filter (· ∈ A)) (s₂ := range L))
    simp only [card_range] at this; dsimp [T]; omega
  have hle : (k : ℝ) * (A ∩ Set.Iio n).ncard ≤ 2 * n := by
    rw [← hU, Set.ncard_coe_finset]
    exact_mod_cast (show k * ((range n).filter (· ∈ A)).card ≤ 2 * n by nlinarith)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hpos]
  nlinarith [show (0 : ℝ) < k by nlinarith]
