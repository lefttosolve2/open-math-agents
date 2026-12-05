import OMAStatements.S_mo_167493
import Mathlib

namespace OMA167493
open MeasureTheory Set Filter

noncomputable def h (m : ℕ) : ℝ := (-1) ^ m / (m : ℝ)

noncomputable def f (x : ℝ) : ℝ := h ⌊x⁻¹⌋₊

lemma abs_h (m : ℕ) : |h m| = (m : ℝ)⁻¹ := by
  unfold h
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, one_div]

lemma endpoints_lt (i : ℕ) : ((i : ℝ) + 2)⁻¹ < ((i : ℝ) + 1)⁻¹ := by
  have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  exact (inv_lt_inv₀ (by positivity) h1).2 (by linarith)

lemma sub_D (i : ℕ) : Ioo (((i : ℝ) + 2)⁻¹) (((i : ℝ) + 1)⁻¹) ⊆ OMA.S_mo_167493.D := by
  apply Ioo_subset_Ioo
  · positivity
  · have h1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact inv_le_one_of_one_le₀ h1

lemma floor_of_mem {i : ℕ} {x : ℝ} (hx : x ∈ Ioo (((i : ℝ) + 2)⁻¹) (((i : ℝ) + 1)⁻¹)) :
    ⌊x⁻¹⌋₊ = i + 1 := by
  have hx0 : 0 < x := lt_trans (by positivity) hx.1
  rw [Nat.floor_eq_iff (inv_nonneg.2 hx0.le)]
  constructor
  · push_cast
    exact ((lt_inv_comm₀ hx0 (by positivity)).1 hx.2).le
  · push_cast
    have := (inv_lt_comm₀ (by positivity) hx0).1 hx.1
    linarith

lemma mem_of_floor {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hne : ∀ m : ℕ, x ≠ (m : ℝ)⁻¹) :
    ∃ i : ℕ, ⌊x⁻¹⌋₊ = i + 1 ∧ x ∈ Ioo (((i : ℝ) + 2)⁻¹) (((i : ℝ) + 1)⁻¹) := by
  have hx0 := hx.1
  have h1 : 1 < x⁻¹ := (one_lt_inv₀ hx0).2 hx.2
  have hpos : 0 < ⌊x⁻¹⌋₊ := Nat.floor_pos.2 h1.le
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨i, hi, ?_, ?_⟩
  · have h2 := Nat.lt_floor_add_one x⁻¹
    rw [hi] at h2
    push_cast at h2
    exact (inv_lt_comm₀ (by positivity) hx0).2 (by linarith)
  · have hle := Nat.floor_le (inv_nonneg.2 hx0.le)
    rw [hi] at hle
    push_cast at hle
    have hne' : ((i : ℝ) + 1) ≠ x⁻¹ := by
      intro heq
      apply hne (i + 1)
      rw [← inv_inv x, ← heq]
      push_cast
      rfl
    exact (lt_inv_comm₀ hx0 (by positivity)).2 (lt_of_le_of_ne hle hne')

lemma memLp_f : MemLp f ⊤ (volume.restrict OMA.S_mo_167493.D) := by
  have hm : Measurable f := (Measurable.of_discrete (f := h)).comp measurable_inv.nat_floor
  refine memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  unfold f
  rw [abs_h]
  rcases Nat.eq_zero_or_pos ⌊x⁻¹⌋₊ with h0 | hp
  · rw [h0]; simp
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hp)

lemma nice_f : OMA.S_mo_167493.Nice f := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun i => h ((i : ℕ) + 1),
    fun i => Ioo ((((i : ℕ) : ℝ) + 2)⁻¹) ((((i : ℕ) : ℝ) + 1)⁻¹), ?_, ?_⟩
  · intro i
    exact ⟨isOpen_Ioo, isConnected_Ioo (endpoints_lt i), sub_D i⟩
  · have hc : (range fun m : ℕ => ((m : ℝ))⁻¹).Countable := countable_range _
    filter_upwards [hc.ae_notMem (volume.restrict OMA.S_mo_167493.D),
      ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with x hx hxD
    have hne : ∀ m : ℕ, x ≠ (m : ℝ)⁻¹ := fun m heq => hx ⟨m, heq.symm⟩
    obtain ⟨i, hi, hmem⟩ := mem_of_floor hxD hne
    have hfx : f x = h (i + 1) := by unfold f; rw [hi]
    by_cases hiN : i < N
    · have hs : ∑ j : Fin N, (Ioo ((((j : ℕ) : ℝ) + 2)⁻¹) ((((j : ℕ) : ℝ) + 1)⁻¹)).indicator
          (fun _ => h ((j : ℕ) + 1)) x = h (i + 1) := by
        rw [Finset.sum_eq_single (⟨i, hiN⟩ : Fin N)]
        · exact indicator_of_mem hmem _
        · intro j _ hj
          apply indicator_of_notMem
          intro hjm
          have h3 := floor_of_mem hjm
          apply hj
          ext
          simp only
          omega
        · intro hh
          exact absurd (Finset.mem_univ _) hh
      rw [hs, hfx, sub_self, abs_zero]
      exact hε.le
    · have hs : ∑ j : Fin N, (Ioo ((((j : ℕ) : ℝ) + 2)⁻¹) ((((j : ℕ) : ℝ) + 1)⁻¹)).indicator
          (fun _ => h ((j : ℕ) + 1)) x = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        apply indicator_of_notMem
        intro hjm
        have h3 := floor_of_mem hjm
        have h4 := j.2
        omega
      rw [hs, sub_zero, hfx, abs_h]
      have h5 : (N : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ i + 1)
      exact (inv_lt_of_inv_lt₀ hε (lt_of_lt_of_le hN h5)).le

lemma h_diff (i : ℕ) : 1 / ((i : ℝ) + 1) ≤ |h (i + 1 + 1) - h (i + 1)| := by
  have e : h (i + 1 + 1) - h (i + 1) = (-1) ^ i * (1 / ((i : ℝ) + 2) + 1 / ((i : ℝ) + 1)) := by
    unfold h
    push_cast
    rw [pow_succ, pow_succ]
    field_simp
    ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
  have : 0 < 1 / ((i : ℝ) + 2) := by positivity
  linarith

lemma not_bv (g : ℝ → ℝ) (hfg : f =ᵐ[volume.restrict OMA.S_mo_167493.D] g)
    (hbv : BoundedVariationOn g OMA.S_mo_167493.D) : False := by
  have hex : ∀ i : ℕ, ∃ x ∈ Ioo (((i : ℝ) + 2)⁻¹) (((i : ℝ) + 1)⁻¹), f x = g x := by
    intro i
    have hlt := endpoints_lt i
    have h1 : ∀ᵐ x ∂volume.restrict (Ioo (((i : ℝ) + 2)⁻¹) (((i : ℝ) + 1)⁻¹)), f x = g x :=
      ae_restrict_of_ae_restrict_of_subset (sub_D i) hfg
    have h2 := ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioo (a := ((i : ℝ) + 2)⁻¹) (b := ((i : ℝ) + 1)⁻¹))
    haveI : (ae (volume.restrict (Ioo (((i : ℝ) + 2)⁻¹) (((i : ℝ) + 1)⁻¹)))).NeBot := by
      rw [ae_restrict_neBot, Real.volume_Ioo]
      simp [hlt]
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    exact ⟨x, hx2, hx1⟩
  choose u hu hfu using hex
  have hanti : StrictAnti u := strictAnti_nat_of_succ_lt fun i => by
    have h1 := (hu (i + 1)).2
    have h2 := (hu i).1
    push_cast at h1
    have e : ((i : ℝ) + 1 + 1) = (i : ℝ) + 2 := by ring
    rw [e] at h1
    exact h1.trans h2
  have hgu : ∀ i, g (u i) = h (i + 1) := fun i => by
    rw [← hfu i]; unfold f; rw [floor_of_mem (hu i)]
  have hV : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤
      (eVariationOn g OMA.S_mo_167493.D).toReal := by
    intro n
    have h1 : ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ≤
        eVariationOn g OMA.S_mo_167493.D := by
      have h3 := eVariationOn.sum_le (f := g ∘ OrderDual.ofDual)
        (s := OrderDual.ofDual ⁻¹' OMA.S_mo_167493.D) (n := n) (u := OrderDual.toDual ∘ u)
        hanti.antitone.dual_right (fun i => sub_D i (hu i))
      rw [eVariationOn.comp_ofDual] at h3
      simpa using h3
    rw [← ENNReal.ofReal_le_iff_le_toReal hbv]
    refine le_trans ?_ h1
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    apply Finset.sum_le_sum
    intro i _
    rw [edist_dist, Real.dist_eq, hgu, hgu]
    exact ENNReal.ofReal_le_ofReal (h_diff i)
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, hn⟩ := (ht.eventually
    (eventually_gt_atTop (eVariationOn g OMA.S_mo_167493.D).toReal)).exists
  exact absurd (hV n) (not_le.2 hn)

end OMA167493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167493.main) := by
  intro H
  obtain ⟨g, hfg, hbv⟩ := (H OMA167493.f OMA167493.memLp_f).1 OMA167493.nice_f
  exact OMA167493.not_bv g hfg hbv
