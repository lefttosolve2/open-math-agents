import OMAStatements.S_mo_211638
import Mathlib

/-!
The identity is a PL translation, hence continuous into T; composing with the square map, the
square map is continuous into T, hence a PL translation. Two distinct x sharing an affine formula
force t ^ 2 = p t + r for some formula in a finite set, for every t in [0, 1]; each such equation
has at most two solutions, contradicting the infinitude of [0, 1].
-/

open OMA.S_mo_211638 in
theorem OMA.solution : type_of% @OMA.S_mo_211638.main := by
  intro hex
  have hid : PLTranslation (fun t => t) := fun _ _ =>
    ⟨{(1, 1, 0)}, fun t _ x _ => ⟨(1, 1, 0), Finset.mem_singleton_self _, by
      show x + t = 1 * t + 1 * x + 0
      ring⟩⟩
  have hcid : ContinuousOn (fun t : ℝ => t) (Set.Icc 0 1) := continuous_id'.continuousOn
  have hq : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc 0 1) := (continuous_pow 2).continuousOn
  have hmaps : Set.MapsTo (fun t : ℝ => t ^ 2) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun t ht => ⟨pow_nonneg ht.1 2, pow_le_one₀ ht.1 ht.2⟩
  have htend : ∀ t ∈ Set.Icc (0:ℝ) 1, Filter.Tendsto (fun t : ℝ => t ^ 2)
      (nhdsWithin t (Set.Icc 0 1)) (nhdsWithin (t ^ 2) (Set.Icc 0 1)) :=
    fun t ht => (hq t ht).tendsto_nhdsWithin hmaps
  obtain ⟨T, hT⟩ := hex
  have h1 : @ContinuousOn ℝ ℝ usual T (fun t => t) (Set.Icc 0 1) := (hT _ hcid).mpr hid
  have h2 : @ContinuousOn ℝ ℝ usual T (fun t : ℝ => t ^ 2) (Set.Icc 0 1) := fun t ht =>
    Filter.Tendsto.comp (h1 (t ^ 2) (hmaps ht)) (htend t ht)
  obtain ⟨s, hs⟩ := (hT _ hq).mp h2 1 one_pos
  have hstep : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ c ∈ s, t ^ 2 = c.1 * t + c.2.2 := by
    intro t ht
    choose! g hgs hge using hs t ht
    have hinf : (Set.Icc (-1:ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    obtain ⟨x, hx, y, hy, hxy, hg⟩ :=
      hinf.exists_ne_map_eq_of_mapsTo (fun x hx => Finset.mem_coe.mpr (hgs x hx)) s.finite_toSet
    have ex : x + t ^ 2 = (g x).1 * t + (g x).2.1 * x + (g x).2.2 := hge x hx
    have ey : y + t ^ 2 = (g y).1 * t + (g y).2.1 * y + (g y).2.2 := hge y hy
    rw [← hg] at ey
    have hk : ((g x).2.1 - 1) * (x - y) = 0 := by linear_combination ey - ex
    have hk1 : (g x).2.1 = 1 := by
      have := (mul_eq_zero.mp hk).resolve_right (sub_ne_zero.mpr hxy)
      linarith
    refine ⟨g x, hgs x hx, ?_⟩
    rw [hk1] at ex
    linarith
  have hfin : ∀ c : ℝ × ℝ × ℝ, {t : ℝ | t ^ 2 = c.1 * t + c.2.2}.Finite := by
    intro c
    rcases Set.eq_empty_or_nonempty {t : ℝ | t ^ 2 = c.1 * t + c.2.2} with h | ⟨t0, ht0⟩
    · rw [h]
      exact Set.finite_empty
    · refine (Set.toFinite ({t0, c.1 - t0} : Set ℝ)).subset fun t ht => ?_
      have ht0' : t0 ^ 2 = c.1 * t0 + c.2.2 := ht0
      have ht' : t ^ 2 = c.1 * t + c.2.2 := ht
      have hprod : (t - t0) * (t - (c.1 - t0)) = 0 := by linear_combination ht' - ht0'
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
  have hcover : Set.Icc (0:ℝ) 1 ⊆ ⋃ c ∈ (s : Set (ℝ × ℝ × ℝ)), {t : ℝ | t ^ 2 = c.1 * t + c.2.2} :=
    fun t ht => by
      obtain ⟨c, hc, he⟩ := hstep t ht
      exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_coe.mpr hc, he⟩
  exact (Set.Icc_infinite (zero_lt_one' ℝ))
    ((s.finite_toSet.biUnion fun c _ => hfin c).subset hcover)
