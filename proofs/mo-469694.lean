import OMAStatements.S_mo_469694
import Mathlib

namespace OMA.P469694
open Filter Topology

theorem net {X : Type*} [MetricSpace X] [CompactSpace X] (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ F : Finset X, ∀ x, ∃ z ∈ F, dist x z < ρ := by
  classical
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hρ
  refine ⟨ht.toFinset, fun x => ?_⟩
  have := hcov (Set.mem_univ x)
  simp only [Set.mem_iUnion, Metric.mem_ball] at this
  obtain ⟨z, hz, hd⟩ := this
  exact ⟨z, ht.mem_toFinset.mpr hz, hd⟩

theorem pigeon {X : Type*} [MetricSpace X] (g : X → X) (ε r : ℝ) (Fr Fe : Finset X)
    (hFr : ∀ x, ∃ z ∈ Fr, dist x z < r / 2) (hFe : ∀ x, ∃ z ∈ Fe, dist x z < ε / 2)
    (m : ℕ) (K : Finset X) (hK : Fr.card * Fe.card ^ m < K.card) :
    ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ dist x y < r ∧
      ∀ i, 1 ≤ i → i ≤ m → dist (g^[i] x) (g^[i] y) < ε := by
  classical
  choose cr hcr hcr' using hFr
  choose ce hce hce' using hFe
  let Φ : X → X × (Fin m → X) := fun x => (cr x, fun i => ce (g^[i.val + 1] x))
  let T : Finset (X × (Fin m → X)) := Fr ×ˢ Fintype.piFinset (fun _ => Fe)
  have hmaps : Set.MapsTo Φ K T := by
    intro x _
    simp only [T, Φ, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset]
    exact ⟨hcr x, fun i => hce _⟩
  have hcard : T.card < K.card := by
    simp only [T, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact hK
  obtain ⟨x, hx, y, hy, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨x, hx, y, hy, hne, ?_, ?_⟩
  · have h1 : cr x = cr y := congrArg Prod.fst heq
    have h3 := dist_triangle x (cr x) y
    have h2 := hcr' y
    have h0 := hcr' x
    rw [h1] at h0 h3
    rw [dist_comm] at h2
    linarith
  · intro i hi1 him
    have h2 := congrFun (congrArg Prod.snd heq) ⟨i - 1, by omega⟩
    simp only [Φ, Nat.sub_add_cancel hi1] at h2
    have h5 := dist_triangle (g^[i] x) (ce (g^[i] x)) (g^[i] y)
    have h3 := hce' (g^[i] y)
    have h4 := hce' (g^[i] x)
    rw [h2] at h4 h5
    rw [dist_comm] at h3
    linarith

end OMA.P469694

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_469694.main := by
  intro X _ _ g _ ε c hε hc n hn K hsize hsep
  classical
  -- n k ≥ 1
  have hn1 : ∀ k, 1 ≤ n k := by
    intro k
    by_contra h
    have h0 : n k = 0 := by omega
    have := hsize k
    rw [h0, Nat.cast_zero, mul_zero, Real.exp_zero] at this
    have h2 : 1 < (K k).card := by exact_mod_cast this
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    obtain ⟨i, hi, -⟩ := hsep k x hx y hy hxy
    omega
  have hexpT : ∀ s : ℝ, 0 < s → Tendsto (fun k => Real.exp (s * (n k : ℝ))) atTop atTop :=
    fun s hs => Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop hs (tendsto_natCast_atTop_atTop.comp hn))
  obtain ⟨Fe, hFe⟩ := OMA.P469694.net (X := X) (ε / 2) (by positivity)
  -- a global pair separated at time one
  obtain ⟨x0, y0, hxy0⟩ : ∃ x0 y0 : X, ε < dist (g x0) (g y0) := by
    by_contra hcon
    push Not at hcon
    choose ce hce hce' using hFe
    have hle : ∀ k, (K k).card ≤ Fe.card := by
      intro k
      refine Finset.card_le_card_of_injOn ce (fun x _ => hce x) ?_
      intro x hx y hy hxy
      by_contra hne
      obtain ⟨i, hi, hd⟩ := hsep k x hx y hy hne
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        simp only [Function.iterate_zero, id] at hd
        have := dist_triangle x (ce x) y
        have h3 := hce' y
        have h4 := hce' x
        rw [hxy, dist_comm (ce y)] at this
        rw [hxy] at h4
        linarith
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hd
        linarith [hcon (g^[j] x) (g^[j] y)]
    obtain ⟨k, hk⟩ := ((hexpT c hc).eventually_ge_atTop (Fe.card : ℝ)).exists
    have h1 := hsize k
    have h2 : ((K k).card : ℝ) ≤ Fe.card := by exact_mod_cast hle k
    linarith
  have hxy0' : x0 ≠ y0 := by
    intro h; rw [h, dist_self] at hxy0; linarith
  -- parameters
  set M : ℕ := Fe.card with hM
  set δ : ℝ := c / (2 * (Real.log ((M:ℝ) + 1) + 1)) with hδ
  have hlog : 0 ≤ Real.log ((M:ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])
  have hδ0 : 0 < δ := by positivity
  set m : ℕ → ℕ := fun k => ⌊δ * (n k : ℝ)⌋₊ with hm
  have hMm : ∀ k, ((M ^ m k : ℕ) : ℝ) ≤ Real.exp (c * (n k : ℝ) / 2) := by
    intro k
    have hM1 : (0:ℝ) < (M:ℝ) + 1 := by positivity
    calc ((M ^ m k : ℕ) : ℝ) = (M:ℝ) ^ m k := by push_cast; ring
      _ ≤ ((M:ℝ) + 1) ^ m k := by gcongr; linarith
      _ = Real.exp (m k * Real.log ((M:ℝ) + 1)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hM1]; ring_nf
      _ ≤ Real.exp (c * (n k : ℝ) / 2) := by
          apply Real.exp_le_exp.mpr
          have h1 : (m k : ℝ) ≤ δ * n k := Nat.floor_le (by positivity)
          have h2 : δ * (Real.log ((M:ℝ) + 1)) ≤ c / 2 := by
            rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          have h3 : (0:ℝ) ≤ n k := Nat.cast_nonneg _
          calc (m k : ℝ) * Real.log ((M:ℝ) + 1) ≤ δ * n k * Real.log ((M:ℝ) + 1) :=
                mul_le_mul_of_nonneg_right h1 hlog
            _ = (δ * Real.log ((M:ℝ) + 1)) * n k := by ring
            _ ≤ c / 2 * n k := mul_le_mul_of_nonneg_right h2 h3
            _ = c * n k / 2 := by ring
  -- nets at finer scales
  have hFj : ∀ j : ℕ, ∃ F : Finset X, ∀ x, ∃ z ∈ F, dist x z < ε / (j + 1) / 2 :=
    fun j => OMA.P469694.net _ (by positivity)
  choose F hF using hFj
  let good : ℕ → ℕ → Prop := fun k j => (F j).card * M ^ m k < (K k).card
  have hgood_ev : ∀ j, ∀ᶠ k in atTop, good k j := by
    intro j
    filter_upwards [(hexpT (c / 2) (by positivity)).eventually_gt_atTop ((F j).card : ℝ)] with k hk
    have e1 := hMm k
    have e2 := hsize k
    have hpos := Real.exp_pos (c * (n k : ℝ) / 2)
    have e3 : Real.exp (c / 2 * n k) = Real.exp (c * n k / 2) := by ring_nf
    rw [e3] at hk
    have : (((F j).card * M ^ m k : ℕ) : ℝ) < (K k).card := by
      calc (((F j).card * M ^ m k : ℕ) : ℝ) = ((F j).card : ℝ) * ((M ^ m k : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ ((F j).card : ℝ) * Real.exp (c * n k / 2) :=
            mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)
        _ < Real.exp (c * n k / 2) * Real.exp (c * n k / 2) := mul_lt_mul_of_pos_right hk hpos
        _ = Real.exp (c * n k) := by rw [← Real.exp_add]; ring_nf
        _ < _ := e2
    exact_mod_cast this
  let J : ℕ → ℕ := fun k => Nat.findGreatest (good k) k
  -- per-k choice
  have hk : ∀ k, ∃ (x y : X) (t : ℕ) (a : ℝ), x ≠ y ∧ 1 ≤ t ∧ t ≤ n k ∧
      ε < dist (g^[t] x) (g^[t] y) ∧ dist x y < a ∧
      (good k (J k) → a = ε / (J k + 1) ∧ m k + 1 ≤ t) := by
    intro k
    by_cases hg : good k (J k)
    · obtain ⟨x, hx, y, hy, hne, hd, hit⟩ := OMA.P469694.pigeon g ε (ε / (J k + 1)) (F (J k)) Fe
        (hF (J k)) hFe (m k) (K k) hg
      obtain ⟨i, hi, hdi⟩ := hsep k x hx y hy hne
      have hεJ : ε / (J k + 1) ≤ ε := div_le_self hε.le (by linarith [(Nat.cast_nonneg (J k) : (0:ℝ) ≤ J k)])
      have hi1 : 1 ≤ i := by
        by_contra h0
        have : i = 0 := by omega
        subst this
        simp only [Function.iterate_zero, id] at hdi
        linarith
      have him : m k + 1 ≤ i := by
        by_contra h0
        have := hit i hi1 (by omega)
        linarith
      exact ⟨x, y, i, ε / (J k + 1), hne, hi1, hi.le, hdi, hd, fun _ => ⟨rfl, him⟩⟩
    · refine ⟨x0, y0, 1, dist x0 y0 + 1, hxy0', le_rfl, hn1 k, by simpa using hxy0,
        by linarith, fun h => absurd h hg⟩
  choose x y t a hne ht1 htn hsepk hda hgoodk using hk
  have hev : ∀ j, ∀ᶠ k in atTop, good k (J k) ∧ j ≤ J k := by
    intro j
    filter_upwards [hgood_ev j, eventually_ge_atTop j] with k hgk hjk
    exact ⟨Nat.findGreatest_spec hjk hgk, Nat.le_findGreatest hjk hgk⟩
  refine ⟨x, y, t, a, ?_, fun k => ⟨hne k, ht1 k, htn k, hsepk k, hda k⟩, δ, hδ0, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨j, hj⟩ := exists_nat_gt (ε / η)
    obtain ⟨N, hN⟩ := (hev j).exists_forall_of_atTop
    refine ⟨N, fun k hkN => ?_⟩
    obtain ⟨hg, hjk⟩ := hN k hkN
    rw [(hgoodk k hg).1, Real.dist_eq, sub_zero]
    have hJ : (j:ℝ) ≤ J k := by exact_mod_cast hjk
    have hpos : 0 < ε / (J k + 1) := by positivity
    rw [abs_of_pos hpos, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hj
    nlinarith
  · filter_upwards [hev 0] with k hk
    have h1 := (hgoodk k hk.1).2
    have h2 : δ * (n k : ℝ) < (m k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : ((m k : ℝ) + 1) ≤ t k := by exact_mod_cast h1
    linarith
