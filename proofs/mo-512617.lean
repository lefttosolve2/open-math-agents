import OMAStatements.S_mo_512617
import Mathlib

/-!
Self-contained proof of `mo-512617`.

Attribution (Apache-2.0): combines the reduction `reductions/mo-512617.R1.lean` (@ECqwq),
the `H1` proof `proofs/mo-512617.R1.H1.lean`, and the `H2` proof from PR #217321.
-/

section

/-!
Credit: @ECqwq. Note 919861 gives the paper estimates. H1 lower-bounds
oriented disjoint pairs in a small window. H2 bounds the subset of
these with a third sum strictly in between. Their difference counts
only genuine neighbors, even on configurations with tied sums.
-/

open MeasureTheory OMA.S_mo_512617

namespace MO512617R1

def H1 : Prop := by
  classical
  exact ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k →
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
        subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
    let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
      ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
    5 * ((k-j).choose j : ℝ) / 384 ≤ ∫ x in Set.Icc (0 : Sample k) 1, count near x

def H2 : Prop := by
  classical
  exact ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k →
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
        subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
    let between := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      ∃ u ∈ sets, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2
    let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
      ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
    (∫ x in Set.Icc (0 : Sample k) 1, count (fun p y => near p y ∧ between p y) x)
      ≤ ((k-j).choose j : ℝ) / 128

lemma sum_meas {k : ℕ} (s : Finset (Fin k)) : Measurable (fun x : Sample k => subsetSum x s) := by
  unfold subsetSum
  fun_prop

lemma event_integrable {k : ℕ} {ι : Type} (pairs : Finset ι) (event : ι → Sample k → Prop)
    [∀ p x, Decidable (event p x)] (hm : ∀ p, MeasurableSet {x | event p x}) :
    IntegrableOn (fun x => ∑ p ∈ pairs, if event p x then (1:ℝ) else 0) (Set.Icc (0 : Sample k) 1) := by
  apply integrable_finsetSum
  intro p _
  have hc : IntegrableOn (fun _ : Sample k => (1 : ℝ)) (Set.Icc 0 1) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  apply (hc.indicator (hm p)).congr
  filter_upwards with x
  by_cases h : event p x <;> simp [Set.indicator, h]

lemma uniform_bound (h1 : H1) (h2 : H2) (k j : ℕ) (hj : 1 ≤ j) (hjk : 2*j ≤ k) :
    (1/192:ℝ) * (k-j).choose j ≤ expectedCount k j := by
  classical
  let sets := (Finset.univ : Finset (Fin k)).powersetCard j
  let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
      subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
  let between := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    ∃ u ∈ sets, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2
  let adj := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧ ¬ between p x
  let bad := fun p x => near p x ∧ between p x
  let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
    ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
  have mb : ∀ p, MeasurableSet {x | between p x} := by
    intro p
    simp only [between, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro u
    by_cases hu : u ∈ sets
    · simp only [hu, true_and]
      exact (measurableSet_lt (sum_meas p.1) (sum_meas u)).inter
        (measurableSet_lt (sum_meas u) (sum_meas p.2))
    · simp [hu]
  have mn : ∀ p, MeasurableSet {x | near p x} := by
    intro p
    by_cases h : Disjoint p.1 p.2
    · simp only [near, h, true_and]
      exact (measurableSet_lt (sum_meas p.1) (sum_meas p.2)).inter
        (measurableSet_le ((sum_meas p.2).sub (sum_meas p.1)) (measurable_const (a := Real.sqrt j / (32 * k.choose j))))
    · simp [near, h]
  have ma : ∀ p, MeasurableSet {x | adj p x} := by
    intro p
    by_cases h : Disjoint p.1 p.2
    · simp only [adj, h, true_and]
      exact (measurableSet_lt (sum_meas p.1) (sum_meas p.2)).inter (mb p).compl
    · simp [adj, h]
  have integ (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop)
      (hm : ∀ p, MeasurableSet {x | e p x}) : IntegrableOn (count e) (Set.Icc (0 : Sample k) 1) :=
    @event_integrable k _ (sets.product sets) e (fun p x => Classical.propDecidable (e p x)) hm
  have ha := integ adj ma
  have hb := integ bad (fun p => (mn p).inter (mb p))
  have hc := integ near mn
  have he (x : Sample k) : count adj x = (adjacentDisjointCount k j x : ℝ) := by
    simp only [count, Finset.sum_boole, adjacentDisjointCount, adj, between, sets]
  have hmono : (∫ x in Set.Icc (0 : Sample k) 1, count near x) ≤
      (∫ x in Set.Icc (0 : Sample k) 1, count adj x) + ∫ x in Set.Icc (0 : Sample k) 1, count bad x := by
    rw [← integral_add ha hb]
    apply integral_mono hc (ha.add hb)
    intro x
    change count near x ≤ count adj x + count bad x
    simp only [count, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    by_cases h : near p x
    · by_cases hi : between p x <;> simp [adj, bad, h, hi, h.1, h.2.1]
    · by_cases hadj : adj p x <;> simp [bad, h, hadj]
  have first : 5 * ((k-j).choose j : ℝ) / 384 ≤ ∫ x in Set.Icc (0 : Sample k) 1, count near x := by
    exact h1 k j hj hjk
  have second : (∫ x in Set.Icc (0 : Sample k) 1, count bad x) ≤ ((k-j).choose j : ℝ) / 128 := by
    exact h2 k j hj hjk
  simp only [he] at hmono
  unfold expectedCount
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_512617.main := by
  intro h1 h2
  refine ⟨1/192, 1/100, by norm_num, by norm_num, 8, ?_⟩
  intro k hk beta hbeta
  dsimp only
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  rw [abs_lt] at hbeta
  unfold betaStar at hbeta
  have hlo : 1/8 ≤ beta := by nlinarith [hbeta.1]
  have hhi : beta ≤ 1/2 := by nlinarith [hbeta.2]
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ beta * k := mul_nonneg (by linarith) (by positivity)
  have hfloor := Nat.floor_le hpos
  have hj : 1 ≤ ⌊beta * (k:ℝ)⌋₊ := (Nat.one_le_floor_iff _).2 (by
    nlinarith [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg k)])
  have h2j : 2 * ⌊beta * (k:ℝ)⌋₊ ≤ k := by
    exact_mod_cast (show (2:ℝ) * ⌊beta * (k:ℝ)⌋₊ ≤ k by
      linarith [mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg k)])
  exact uniform_bound h1 h2 k _ hj h2j

end MO512617R1

end

section

open MeasureTheory OMA.S_mo_512617

namespace MO512617H1

noncomputable def Z (m : ℕ) (z : Fin m → ℝ) : ℝ := ∑ r : Fin m, z r

noncomputable def dens : ℕ → ℝ → ℝ
  | 0, x => if (-1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 then 1 else 0
  | n + 1, x => ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s)

lemma mem_Icc_symm_iff {m : ℕ} (z : Fin m → ℝ) :
    z ∈ Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2) ↔ ∀ i, -1 / 2 ≤ z i ∧ z i ≤ 1 / 2 := by
  simp only [Set.mem_Icc, Pi.le_def]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma mem_Icc_unit_iff {ι : Type*} (z : ι → ℝ) :
    z ∈ Set.Icc (0 : ι → ℝ) 1 ↔ ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
  simp only [Set.mem_Icc, Pi.le_def]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma dens_zero_eq : dens 0 = Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => 1) := by
  ext x; simp [dens, Set.indicator]

lemma dens_succ_eq (n : ℕ) (x : ℝ) :
    dens (n + 1) x = ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s) := rfl

lemma dens_measurable : ∀ n, Measurable (dens n)
  | 0 => by
    rw [dens_zero_eq]
    exact measurable_const.indicator measurableSet_Icc
  | n + 1 => by
    have h : dens (n + 1) = fun x => ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s) := by
      ext x; rfl
    rw [h]
    have hm : StronglyMeasurable (fun p : ℝ × ℝ => dens n (p.2 - p.1)) :=
      ((dens_measurable n).comp (measurable_snd.sub measurable_fst)).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_left
      (μ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) hm).measurable

lemma dens_nonneg : ∀ n x, 0 ≤ dens n x
  | 0, x => by dsimp only [dens]; split_ifs <;> norm_num
  | n + 1, x => by
    rw [dens_succ_eq]
    exact setIntegral_nonneg measurableSet_Icc (fun s _ => dens_nonneg n (x - s))

lemma dens_le_one : ∀ n x, dens n x ≤ 1
  | 0, x => by dsimp only [dens]; split_ifs <;> norm_num
  | n + 1, x => by
    rw [dens_succ_eq]
    have hint : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have h1 : (∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ)) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
      norm_num
    have hm : IntegrableOn (fun s => dens n (x - s)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine hint.mono' ((dens_measurable n).comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
      filter_upwards with s
      rw [Real.norm_of_nonneg (dens_nonneg n _)]
      exact dens_le_one n _
    calc ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s)
        ≤ ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) :=
          setIntegral_mono_on hm hint measurableSet_Icc (fun s _ => dens_le_one n (x - s))
      _ = 1 := h1

lemma dens_even : ∀ n x, dens n (-x) = dens n x
  | 0, x => by
    dsimp only [dens]
    have h' : ((-1 / 2 : ℝ) ≤ -x ∧ -x ≤ 1 / 2) ↔ ((-1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2) := by
      constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    simp only [h']
  | n + 1, x => by
    rw [dens_succ_eq, dens_succ_eq]
    have h1 : (∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (-x - s)) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (-x - s) := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    have h2 : (∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (-x - s)) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (x - (-s)) := by
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      rw [show -x - s = -(x - (-s)) by ring, dens_even n]
    have h3 : (∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (x - (-s))) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (x - s) := by
      rw [intervalIntegral.integral_comp_neg (fun s => dens n (x - s))]
      norm_num
    have h4 : (∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (x - s)) =
        ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s) := by
      rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc]
    exact h1.trans (h2.trans (h3.trans h4))

lemma dens_integrable_and_integral : ∀ n, Integrable (dens n) ∧ ∫ x : ℝ, dens n x = 1
  | 0 => by
    rw [dens_zero_eq]
    refine ⟨(integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const isCompact_Icc.measure_ne_top), ?_⟩
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
    norm_num
  | n + 1 => by
    obtain ⟨ih_int, ih_val⟩ := dens_integrable_and_integral n
    let μ0 : Measure ℝ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    let F : ℝ × ℝ → ℝ := fun p => dens n (p.2 - p.1)
    have hF_meas : AEStronglyMeasurable F (μ0.prod volume) :=
      ((dens_measurable n).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    have hF : Integrable F (μ0.prod volume) := by
      refine (integrable_prod_iff hF_meas).2 ⟨?_, ?_⟩
      · filter_upwards with s
        exact ih_int.comp_sub_right s
      · have hconst : (fun s => ∫ t, ‖F (s, t)‖) = fun _ => (1 : ℝ) := by
          ext s
          have hnn : (fun t => ‖F (s, t)‖) = fun t => dens n (t - s) := by
            ext t; exact Real.norm_of_nonneg (dens_nonneg n _)
          rw [hnn, integral_sub_right_eq_self (dens n) s, ih_val]
        rw [hconst]
        exact integrable_const _
    refine ⟨hF.integral_prod_right, ?_⟩
    change ∫ t, (∫ s, F (s, t) ∂μ0) = 1
    rw [← integral_integral_swap hF]
    have hinner : (fun s => ∫ t, F (s, t)) = fun _ => (1 : ℝ) := by
      ext s
      change ∫ t, dens n (t - s) = 1
      rw [integral_sub_right_eq_self (dens n) s, ih_val]
    rw [hinner, integral_const, smul_eq_mul, mul_one]
    simp [μ0, Real.volume_real_Icc]
    norm_num

lemma dens_integrable (n : ℕ) : Integrable (dens n) := (dens_integrable_and_integral n).1

lemma dens_antitone : ∀ n, AntitoneOn (dens n) (Set.Ici 0)
  | 0 => by
    intro x hx y _ hxy
    dsimp only [dens]
    by_cases h1 : (-1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2
    · by_cases h2 : (-1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2
      · rw [if_pos h1, if_pos h2]
      · rw [if_pos h1, if_neg h2]; norm_num
    · by_cases h2 : (-1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2
      · exfalso; apply h1
        have := Set.mem_Ici.mp hx
        exact ⟨by linarith, by linarith [h2.2]⟩
      · rw [if_neg h1, if_neg h2]
  | n + 1 => by
    intro x₁ hx₁ x₂ _ hle
    have hrew (x : ℝ) : dens (n + 1) x = ∫ u in (x - 1 / 2)..(x + 1 / 2), dens n u := by
      rw [dens_succ_eq]
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
      have h := intervalIntegral.integral_comp_sub_left (dens n) x (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      rw [show x - 1 / 2 = x - (1 / 2 : ℝ) by ring, show x + 1 / 2 = x - (-1 / 2 : ℝ) by ring]
      exact h
    rw [hrew x₁, hrew x₂]
    have hi : ∀ a b : ℝ, IntervalIntegrable (dens n) volume a b :=
      fun a b => (dens_integrable n).intervalIntegrable
    by_cases hd : x₂ - x₁ ≤ 1
    · have h1 : (∫ u in (x₁ - 1 / 2)..(x₁ + 1 / 2), dens n u) =
          (∫ u in (x₁ - 1 / 2)..(x₂ - 1 / 2), dens n u) +
          (∫ u in (x₂ - 1 / 2)..(x₁ + 1 / 2), dens n u) :=
        (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
      have h2 : (∫ u in (x₂ - 1 / 2)..(x₂ + 1 / 2), dens n u) =
          (∫ u in (x₁ + 1 / 2)..(x₂ + 1 / 2), dens n u) +
          (∫ u in (x₂ - 1 / 2)..(x₁ + 1 / 2), dens n u) := by
        have h2' := (intervalIntegral.integral_add_adjacent_intervals
          (hi (x₂ - 1 / 2) (x₁ + 1 / 2)) (hi (x₁ + 1 / 2) (x₂ + 1 / 2))).symm
        rw [add_comm (∫ u in (x₂ - 1 / 2)..(x₁ + 1 / 2), dens n u)] at h2'
        exact h2'
      rw [h1, h2]
      refine add_le_add ?_ le_rfl
      have hs1 : (∫ u in (x₁ - 1 / 2)..(x₂ - 1 / 2), dens n u) =
          ∫ s in (0 : ℝ)..(x₂ - x₁), dens n (s + (x₁ - 1 / 2)) := by
        have := intervalIntegral.integral_comp_add_right (dens n) (x₁ - 1 / 2)
          (a := (0 : ℝ)) (b := x₂ - x₁)
        rw [zero_add, show x₂ - x₁ + (x₁ - 1 / 2) = x₂ - 1 / 2 by ring] at this
        exact this.symm
      have hs2 : (∫ u in (x₁ + 1 / 2)..(x₂ + 1 / 2), dens n u) =
          ∫ s in (0 : ℝ)..(x₂ - x₁), dens n (s + (x₁ + 1 / 2)) := by
        have := intervalIntegral.integral_comp_add_right (dens n) (x₁ + 1 / 2)
          (a := (0 : ℝ)) (b := x₂ - x₁)
        rw [zero_add, show x₂ - x₁ + (x₁ + 1 / 2) = x₂ + 1 / 2 by ring] at this
        exact this.symm
      rw [hs1, hs2]
      refine intervalIntegral.integral_mono_on (sub_nonneg.2 hle)
        ((dens_integrable n).comp_add_right _ |>.intervalIntegrable)
        ((dens_integrable n).comp_add_right _ |>.intervalIntegrable) ?_
      intro s hs
      have h0s : 0 ≤ s := hs.1
      have h0x : 0 ≤ x₁ := Set.mem_Ici.mp hx₁
      have habs : |s + (x₁ - 1 / 2)| ≤ s + (x₁ + 1 / 2) := abs_le.2 ⟨by linarith, by linarith⟩
      calc dens n (s + (x₁ + 1 / 2))
          ≤ dens n |s + (x₁ - 1 / 2)| :=
            dens_antitone n (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (by linarith)) habs
        _ = dens n (s + (x₁ - 1 / 2)) := by
            rcases le_total 0 (s + (x₁ - 1 / 2)) with hpos | hneg
            · rw [abs_of_nonneg hpos]
            · rw [abs_of_nonpos hneg, dens_even]
    · have hs1 : (∫ u in (x₁ - 1 / 2)..(x₁ + 1 / 2), dens n u) =
          ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (s + x₁) := by
        have := intervalIntegral.integral_comp_add_right (dens n) x₁ (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        rw [show -1 / 2 + x₁ = x₁ - 1 / 2 by ring, show 1 / 2 + x₁ = x₁ + 1 / 2 by ring] at this
        exact this.symm
      have hs2 : (∫ u in (x₂ - 1 / 2)..(x₂ + 1 / 2), dens n u) =
          ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (s + x₂) := by
        have := intervalIntegral.integral_comp_add_right (dens n) x₂ (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        rw [show -1 / 2 + x₂ = x₂ - 1 / 2 by ring, show 1 / 2 + x₂ = x₂ + 1 / 2 by ring] at this
        exact this.symm
      rw [hs1, hs2]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((dens_integrable n).comp_add_right _ |>.intervalIntegrable)
        ((dens_integrable n).comp_add_right _ |>.intervalIntegrable) ?_
      intro s hs
      have h0x : 0 ≤ x₁ := Set.mem_Ici.mp hx₁
      have h1d : 1 < x₂ - x₁ := lt_of_not_ge hd
      have habs : |s + x₁| ≤ s + x₂ := abs_le.2 ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      calc dens n (s + x₂)
          ≤ dens n |s + x₁| :=
            dens_antitone n (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (by linarith [hs.1, h0x, h1d])) habs
        _ = dens n (s + x₁) := by
            rcases le_total 0 (s + x₁) with hpos | hneg
            · rw [abs_of_nonneg hpos]
            · rw [abs_of_nonpos hneg, dens_even]

lemma dens_law : ∀ (n : ℕ) (g : ℝ → ℝ), Measurable g → (∃ C, ∀ t, ‖g t‖ ≤ C) →
    ∫ z in Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2), g (Z (n + 1) z) =
      ∫ t : ℝ, dens n t * g t
  | 0, g, _, _ => by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : e ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2) = Set.Icc (-1 / 2 : Fin 1 → ℝ) (1 / 2) := by
      ext z
      rw [Set.mem_preimage, mem_Icc_symm_iff, Set.mem_Icc]
      exact ⟨fun h i => by rw [Fin.eq_zero i]; exact h, fun h => h 0⟩
    have hZ : ∀ z : Fin 1 → ℝ, Z 1 z = e z := fun z => by simp [Z, e]
    change ∫ z in Set.Icc (-1 / 2 : Fin 1 → ℝ) (1 / 2), g (Z 1 z) = ∫ t : ℝ, dens 0 t * g t
    simp_rw [hZ]
    rw [← hpre]
    have hmp := he.setIntegral_preimage_emb e.measurableEmbedding g (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    erw [hmp]
    rw [← integral_indicator measurableSet_Icc]
    congr 1
    ext t
    rw [dens_zero_eq]
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) <;> simp [Set.indicator]
  | n + 1, g, hg_meas, ⟨C, hg_bd⟩ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
    have hpre : e ⁻¹' (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2)) =
        Set.Icc (-1 / 2 : Fin (n + 2) → ℝ) (1 / 2) := by
      ext z
      rw [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, mem_Icc_symm_iff, mem_Icc_symm_iff]
      constructor
      · intro ⟨⟨ha, hb⟩, h⟩ i
        refine Fin.cases ⟨ha, hb⟩ (fun k => h k) i
      · intro h
        exact ⟨h 0, fun k => h k.succ⟩
    have hZ : ∀ z : Fin (n + 2) → ℝ, Z (n + 2) z = (e z).1 + Z (n + 1) (e z).2 := fun z => by
      simp only [Z, Fin.sum_univ_succ, e, MeasurableEquiv.piFinSuccAbove_apply]
      rfl
    change ∫ z in Set.Icc (-1 / 2 : Fin (n + 2) → ℝ) (1 / 2), g (Z (n + 2) z) = _
    simp_rw [hZ]
    rw [← hpre]
    have hmp := he.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin (n + 1) → ℝ) => g (p.1 + Z (n + 1) p.2))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2))
    erw [hmp]
    have hZm : Measurable (Z (n + 1)) := by unfold Z; fun_prop
    have hint_prod : IntegrableOn (fun p : ℝ × (Fin (n + 1) → ℝ) => g (p.1 + Z (n + 1) p.2))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2)) := by
      refine (integrableOn_const (C := C) (isCompact_Icc.prod isCompact_Icc).measure_ne_top).mono'
        (hg_meas.comp (measurable_fst.add (hZm.comp measurable_snd))).aestronglyMeasurable ?_
      filter_upwards with p
      exact hg_bd _
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
    have hinner : ∀ s : ℝ,
        (∫ w in Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2), g (s + Z (n + 1) w)) =
          ∫ t : ℝ, dens n (t - s) * g t := by
      intro s
      rw [dens_law n (fun u => g (s + u)) (hg_meas.comp (measurable_const.add measurable_id))
        ⟨C, fun u => hg_bd _⟩]
      rw [← integral_sub_right_eq_self (fun t => dens n t * g (s + t)) s]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [add_sub_cancel]
    simp_rw [hinner]
    let μ0 : Measure ℝ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    let F : ℝ × ℝ → ℝ := fun p => dens n (p.2 - p.1)
    have hF_meas : AEStronglyMeasurable F (μ0.prod volume) :=
      ((dens_measurable n).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    have hF : Integrable F (μ0.prod volume) := by
      refine (integrable_prod_iff hF_meas).2 ⟨?_, ?_⟩
      · filter_upwards with s
        exact (dens_integrable n).comp_sub_right s
      · have hconst : (fun s => ∫ t, ‖F (s, t)‖) = fun _ => (1 : ℝ) := by
          ext s
          have hnn : (fun t => ‖F (s, t)‖) = fun t => dens n (t - s) := by
            ext t; exact Real.norm_of_nonneg (dens_nonneg n _)
          rw [hnn, integral_sub_right_eq_self (dens n) s, (dens_integrable_and_integral n).2]
        rw [hconst]
        exact integrable_const _
    let G : ℝ × ℝ → ℝ := fun p => dens n (p.2 - p.1) * g p.2
    have hG_meas : AEStronglyMeasurable G (μ0.prod volume) :=
      (((dens_measurable n).comp (measurable_snd.sub measurable_fst)).mul
        (hg_meas.comp measurable_snd)).aestronglyMeasurable
    have hG : Integrable G (μ0.prod volume) := by
      refine (hF.mul_const C).mono' hG_meas ?_
      filter_upwards with p
      rw [norm_mul, Real.norm_of_nonneg (dens_nonneg n _)]
      exact mul_le_mul_of_nonneg_left (hg_bd p.2) (dens_nonneg n _)
    change ∫ s, (∫ t, G (s, t)) ∂μ0 = _
    rw [integral_integral_swap hG]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change (∫ s, dens n (t - s) * g t ∂μ0) = dens (n + 1) t * g t
    rw [integral_mul_const, dens_succ_eq]

lemma unimodal_shrinkage (n : ℕ) {h R : ℝ} (hh : 0 < h) (hR : h ≤ R) :
    (h / R) * ∫ t in (0 : ℝ)..R, dens n t ≤ ∫ t in (0 : ℝ)..h, dens n t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (dens n) volume a b :=
    fun a b => (dens_integrable n).intervalIntegrable
  have h0R : 0 < R := lt_of_lt_of_le hh hR
  have h_le1 : h * dens n h ≤ ∫ t in (0 : ℝ)..h, dens n t := by
    have hconst : (∫ _ in (0 : ℝ)..h, dens n h) = h * dens n h := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hh.le intervalIntegrable_const (hi 0 h) ?_
    intro t ht
    exact dens_antitone n (Set.mem_Ici.2 ht.1) (Set.mem_Ici.2 hh.le) ht.2
  have h_le2 : ∫ t in h..R, dens n t ≤ (R - h) * dens n h := by
    have hconst : (∫ _ in h..R, dens n h) = (R - h) * dens n h := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hR (hi h R) intervalIntegrable_const ?_
    intro t ht
    exact dens_antitone n (Set.mem_Ici.2 hh.le) (Set.mem_Ici.2 (le_trans hh.le ht.1)) ht.1
  have hcross : h * ∫ t in h..R, dens n t ≤ (R - h) * ∫ t in (0 : ℝ)..h, dens n t := by
    calc h * ∫ t in h..R, dens n t
        ≤ h * ((R - h) * dens n h) := mul_le_mul_of_nonneg_left h_le2 hh.le
      _ = (R - h) * (h * dens n h) := by ring
      _ ≤ (R - h) * ∫ t in (0 : ℝ)..h, dens n t :=
          mul_le_mul_of_nonneg_left h_le1 (sub_nonneg.2 hR)
  have hsplit : (∫ t in (0 : ℝ)..R, dens n t) =
      (∫ t in (0 : ℝ)..h, dens n t) + (∫ t in h..R, dens n t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h R)).symm
  have hmul : h * ∫ t in (0 : ℝ)..R, dens n t ≤ R * ∫ t in (0 : ℝ)..h, dens n t := by
    rw [hsplit]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h0R]
  linarith

lemma volume_Icc_symm (m : ℕ) :
    (volume (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2))).toReal = 1 := by
  have hpi : Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2) = Set.univ.pi (fun _ => Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext z; rw [mem_Icc_symm_iff, Set.mem_univ_pi]; simp [Set.mem_Icc]
  rw [hpi, show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
  simp [Real.volume_Icc]
  norm_num

lemma volume_Icc_unit {ι : Type*} [Fintype ι] :
    (volume (Set.Icc (0 : ι → ℝ) 1)).toReal = 1 := by
  have hpi : Set.Icc (0 : ι → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext z; rw [mem_Icc_unit_iff, Set.mem_univ_pi]; simp [Set.mem_Icc]
  rw [hpi, show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
  simp [Real.volume_Icc]

lemma volume_preserving_piCongrRight {ι : Type*} [Fintype ι] (f : ι → ℝ ≃ᵐ ℝ)
    (hf : ∀ i, MeasurePreserving (f i) volume volume) :
    MeasurePreserving (MeasurableEquiv.piCongrRight f) volume volume := by
  have hsf : ∀ i, SigmaFinite (Measure.map (f i) volume) := fun i => by
    rw [(hf i).map_eq]; infer_instance
  refine ⟨(MeasurableEquiv.piCongrRight f).measurable, ?_⟩
  change Measure.map (fun z i => f i (z i)) (Measure.pi fun _ => volume) = Measure.pi fun _ => volume
  rw [Measure.pi_map_pi (fun i => (hf i).measurable.aemeasurable)]
  exact congr_arg Measure.pi (funext fun i => (hf i).map_eq)

lemma integral_coord_sq : ∀ (m : ℕ) (r : Fin m),
    ∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), (z r)^2 = 1 / 12
  | 0, r => Fin.elim0 r
  | m + 1, r => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) r
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) r
    have hpre : e ⁻¹' (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2)) =
        Set.Icc (-1 / 2 : Fin (m + 1) → ℝ) (1 / 2) := by
      ext z
      rw [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, mem_Icc_symm_iff, mem_Icc_symm_iff]
      constructor
      · intro ⟨⟨ha, hb⟩, h⟩ i
        by_cases hi : i = r
        · subst hi; exact ⟨ha, hb⟩
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
          exact h k
      · intro h
        exact ⟨h r, fun k => h (r.succAbove k)⟩
    have hz : ∀ z : Fin (m + 1) → ℝ, (z r)^2 = ((e z).1)^2 := fun _ => rfl
    simp_rw [hz]
    rw [← hpre]
    have hmp := he.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin m → ℝ) => (p.1)^2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2))
    erw [hmp]
    have hint : IntegrableOn (fun p : ℝ × (Fin m → ℝ) => (p.1)^2)
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2)) := by
      exact (continuous_fst.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
    simp_rw [setIntegral_const, smul_eq_mul]
    have hvol : (volume.real (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2))) = 1 := by
      rw [Measure.real_def, volume_Icc_symm m]
    simp_rw [hvol, one_mul]
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [integral_pow]
    norm_num

lemma integral_coord_mul_ne (m : ℕ) (r s : Fin m) (hrs : r ≠ s) :
    ∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), z r * z s = 0 := by
  let f : Fin m → ℝ ≃ᵐ ℝ := fun i => if i = r then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrRight f
  have hf_mp : ∀ i, MeasurePreserving (f i) volume volume := fun i => by
    dsimp only [f]
    split_ifs
    · exact Measure.measurePreserving_neg volume
    · exact MeasurePreserving.id volume
  have he : MeasurePreserving e volume volume := volume_preserving_piCongrRight f hf_mp
  have hpre : e ⁻¹' Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2) = Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2) := by
    ext z
    rw [Set.mem_preimage, mem_Icc_symm_iff, mem_Icc_symm_iff]
    refine forall_congr' (fun i => ?_)
    have hez : e z i = f i (z i) := rfl
    rw [hez]
    dsimp only [f]
    split_ifs
    · change -1 / 2 ≤ -z i ∧ -z i ≤ 1 / 2 ↔ -1 / 2 ≤ z i ∧ z i ≤ 1 / 2
      exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
    · rfl
  have hneg : ∀ z : Fin m → ℝ, (e z) r * (e z) s = -(z r * z s) := fun z => by
    have hr : e z r = -z r := by
      change f r (z r) = -z r
      simp [f]
    have hs : e z s = z s := by
      change f s (z s) = z s
      simp [f, hrs.symm]
    rw [hr, hs]; ring
  have heq : (∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), z r * z s) =
      ∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), (e z) r * (e z) s := by
    conv_rhs => rw [← hpre]
    exact (he.setIntegral_preimage_emb e.measurableEmbedding
      (fun w => w r * w s) (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2))).symm
  simp_rw [hneg, integral_neg] at heq
  linarith

lemma integral_Z_sq (m : ℕ) :
    ∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), (Z m z)^2 = (m : ℝ) / 12 := by
  have hsq : ∀ z : Fin m → ℝ, (Z m z)^2 = ∑ r : Fin m, ∑ s : Fin m, z r * z s := fun z => by
    simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hsq]
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin m)),
      IntegrableOn (fun z : Fin m → ℝ => ∑ s : Fin m, z r * z s)
        (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2)) := by
    intro r _
    exact (continuous_finsetSum _ fun s _ => (continuous_apply r).mul (continuous_apply s)).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_finsetSum _ hint]
  have hinner : ∀ r : Fin m,
      (∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), ∑ s : Fin m, z r * z s) = 1 / 12 := by
    intro r
    have hint2 : ∀ s ∈ (Finset.univ : Finset (Fin m)),
        IntegrableOn (fun z : Fin m → ℝ => z r * z s) (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2)) :=
      fun s _ => ((continuous_apply r).mul (continuous_apply s)).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_finsetSum _ hint2]
    rw [Finset.sum_eq_single r]
    · simp_rw [← sq]; exact integral_coord_sq m r
    · intro s _ hsr; exact integral_coord_mul_ne m r s hsr.symm
    · intro h; exact (h (Finset.mem_univ r)).elim
  simp_rw [hinner]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

lemma chebyshev_bound (j : ℕ) (hj : 1 ≤ j) :
    (5 / 6 : ℝ) ≤ ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
      (if |Z (2 * j) z| ≤ Real.sqrt j then (1 : ℝ) else 0) := by
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hint1 : IntegrableOn (fun z : Fin (2 * j) → ℝ => 1 - (Z (2 * j) z)^2 / (j : ℝ))
      (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2)) := by
    have hZ : Continuous (Z (2 * j)) := continuous_finsetSum _ (fun r _ => continuous_apply r)
    exact (continuous_const.sub ((hZ.pow 2).div_const _)).continuousOn.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn (fun z : Fin (2 * j) → ℝ =>
      if |Z (2 * j) z| ≤ Real.sqrt j then (1 : ℝ) else 0)
      (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2)) := by
    have hZ : Measurable (Z (2 * j)) := by unfold Z; fun_prop
    have hm : MeasurableSet {z : Fin (2 * j) → ℝ | |Z (2 * j) z| ≤ Real.sqrt j} :=
      measurableSet_le hZ.abs measurable_const
    refine ((integrableOn_const isCompact_Icc.measure_ne_top (C := (1 : ℝ))).indicator hm).congr_fun ?_ measurableSet_Icc
    intro z _
    by_cases h : |Z (2 * j) z| ≤ Real.sqrt j <;> simp [Set.indicator, h]
  have hmono : (∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        1 - (Z (2 * j) z)^2 / (j : ℝ)) ≤
      ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        (if |Z (2 * j) z| ≤ Real.sqrt j then (1 : ℝ) else 0) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Icc ?_
    intro z _
    split_ifs with h
    · have hnn : 0 ≤ (Z (2 * j) z)^2 / (j : ℝ) := div_nonneg (sq_nonneg _) hjpos.le
      linarith
    · have hgt : Real.sqrt j < |Z (2 * j) z| := lt_of_not_ge h
      have hsq : (j : ℝ) < (Z (2 * j) z)^2 := by
        have h1 : (Real.sqrt j)^2 < (|Z (2 * j) z|)^2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg j]) hgt
        rwa [Real.sq_sqrt hjpos.le, sq_abs] at h1
      have hge1 : 1 ≤ (Z (2 * j) z)^2 / (j : ℝ) := (one_le_div hjpos).2 hsq.le
      linarith
  have hval : (∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        1 - (Z (2 * j) z)^2 / (j : ℝ)) = 5 / 6 := by
    have ha : IntegrableOn (fun _ : Fin (2 * j) → ℝ => (1 : ℝ))
        (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2)) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have hb : IntegrableOn (fun z : Fin (2 * j) → ℝ => (Z (2 * j) z)^2 / (j : ℝ))
        (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2)) := by
      have hZ : Continuous (Z (2 * j)) := continuous_finsetSum _ (fun r _ => continuous_apply r)
      exact ((hZ.pow 2).div_const _).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_sub ha hb, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, volume_Icc_symm (2 * j), integral_div, integral_Z_sq (2 * j)]
    push_cast
    field_simp [hjpos.ne']
    ring
  linarith

lemma dens_window_lower (j : ℕ) (hj : 1 ≤ j) {h : ℝ} (hh : 0 < h) (hhR : h ≤ Real.sqrt j) :
    (5 / 12 : ℝ) * (h / Real.sqrt j) ≤
      ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        (if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0) := by
  let n : ℕ := 2 * j - 1
  have hn : n + 1 = 2 * j := Nat.sub_add_cancel (by omega)
  let R : ℝ := Real.sqrt j
  have h0R : 0 < R := Real.sqrt_pos.2 (Nat.cast_pos.2 hj)
  let g1 : ℝ → ℝ := Set.indicator (Set.Ioc 0 h) (fun _ => 1)
  have hg1_meas : Measurable g1 := measurable_const.indicator measurableSet_Ioc
  have hg1_bd : ∃ C, ∀ t, ‖g1 t‖ ≤ C := ⟨1, fun t => by
    by_cases ht : t ∈ Set.Ioc 0 h <;> simp [g1, ht]⟩
  have hL : (∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0) =
      ∫ t in (0 : ℝ)..h, dens n t := by
    have hg : ∀ z : Fin (2 * j) → ℝ,
        (if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0) = g1 (Z (2 * j) z) := fun z => by
      by_cases hz : 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h <;> simp [g1, hz]
    simp_rw [hg]
    rw [← hn]
    rw [dens_law n g1 hg1_meas hg1_bd]
    have hmul : (fun t => dens n t * g1 t) = Set.indicator (Set.Ioc 0 h) (dens n) := by
      ext t; by_cases ht : t ∈ Set.Ioc 0 h <;> simp [g1, ht]
    rw [hmul, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hh.le]
  let g2 : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun _ => 1)
  have hg2_meas : Measurable g2 := measurable_const.indicator measurableSet_Icc
  have hg2_bd : ∃ C, ∀ t, ‖g2 t‖ ≤ C := ⟨1, fun t => by
    by_cases ht : t ∈ Set.Icc (-R) R <;> simp [g2, ht]⟩
  have hR_int : (∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        if |Z (2 * j) z| ≤ R then (1 : ℝ) else 0) =
      2 * ∫ t in (0 : ℝ)..R, dens n t := by
    have hg : ∀ z : Fin (2 * j) → ℝ,
        (if |Z (2 * j) z| ≤ R then (1 : ℝ) else 0) = g2 (Z (2 * j) z) := fun z => by
      by_cases hz : |Z (2 * j) z| ≤ R
      · have hmem : Z (2 * j) z ∈ Set.Icc (-R) R := abs_le.1 hz
        simp [g2, hz, hmem]
      · have hmem : Z (2 * j) z ∉ Set.Icc (-R) R := fun hc => hz (abs_le.2 hc)
        simp [g2, hz, hmem]
    simp_rw [hg]
    rw [← hn, dens_law n g2 hg2_meas hg2_bd]
    have hmul : (fun t => dens n t * g2 t) = Set.indicator (Set.Icc (-R) R) (dens n) := by
      ext t; by_cases ht : t ∈ Set.Icc (-R) R <;> simp [g2, ht]
    rw [hmul, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hi : ∀ a b : ℝ, IntervalIntegrable (dens n) volume a b :=
      fun a b => (dens_integrable n).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-R) 0) (hi 0 R)]
    have heven : (∫ t in (-R)..0, dens n t) = ∫ t in (0 : ℝ)..R, dens n t := by
      have hc := intervalIntegral.integral_comp_neg (dens n) (a := (0 : ℝ)) (b := R)
      simp_rw [dens_even n] at hc
      rw [neg_zero] at hc
      exact hc.symm
    rw [heven, two_mul]
  have hcheb : (5 / 6 : ℝ) ≤ 2 * ∫ t in (0 : ℝ)..R, dens n t := by
    rw [← hR_int]; exact chebyshev_bound j hj
  have hshrink := unimodal_shrinkage n hh hhR
  rw [hL]
  calc (5 / 12 : ℝ) * (h / R)
      = (h / R) * ((5 / 6 : ℝ) / 2) := by ring
    _ ≤ (h / R) * ∫ t in (0 : ℝ)..R, dens n t := by
        refine mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hh.le h0R.le)
    _ ≤ ∫ t in (0 : ℝ)..h, dens n t := hshrink

lemma pair_integral_eq {k j : ℕ} (S T : Finset (Fin k)) (hS : S.card = j) (hT : T.card = j)
    (hdisj : Disjoint S T) (h : ℝ) :
    (∫ x in Set.Icc (0 : Sample k) 1,
      if subsetSum x S < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h then (1 : ℝ) else 0) =
    ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
      if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0 := by
  let p : Fin k → Prop := fun i => i ∈ S ∪ T
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => ℝ) p
  have he1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k => ℝ) p
  have hpre1 : e1 ⁻¹' (Set.Icc (0 : {i : Fin k // p i} → ℝ) 1 ×ˢ
        Set.Icc (0 : {i : Fin k // ¬ p i} → ℝ) 1) =
      Set.Icc (0 : Sample k) 1 := by
    ext x
    rw [Set.mem_preimage, Set.mem_prod, mem_Icc_unit_iff, mem_Icc_unit_iff, mem_Icc_unit_iff]
    constructor
    · intro ⟨h1, h2⟩ i
      by_cases hi : p i
      · exact h1 ⟨i, hi⟩
      · exact h2 ⟨i, hi⟩
    · intro h
      exact ⟨fun i => h i.1, fun i => h i.1⟩
  let sumS (y : {i : Fin k // p i} → ℝ) : ℝ :=
    ∑ i : S, y ⟨i.1, Finset.mem_union_left T i.2⟩
  let sumT (y : {i : Fin k // p i} → ℝ) : ℝ :=
    ∑ i : T, y ⟨i.1, Finset.mem_union_right S i.2⟩
  have hsubS : ∀ x : Sample k, subsetSum x S = sumS (e1 x).1 := fun x => by
    unfold subsetSum sumS
    rw [← Finset.sum_coe_sort S]
    rfl
  have hsubT : ∀ x : Sample k, subsetSum x T = sumT (e1 x).1 := fun x => by
    unfold subsetSum sumT
    rw [← Finset.sum_coe_sort T]
    rfl
  simp_rw [hsubS, hsubT]
  have hstep1 :
      (∫ x in Set.Icc (0 : Sample k) 1,
        if sumS (e1 x).1 < sumT (e1 x).1 ∧ sumT (e1 x).1 - sumS (e1 x).1 ≤ h then (1 : ℝ) else 0) =
      ∫ y in Set.Icc (0 : {i : Fin k // p i} → ℝ) 1,
        if sumS y < sumT y ∧ sumT y - sumS y ≤ h then (1 : ℝ) else 0 := by
    rw [← hpre1]
    have hmp1 := he1.setIntegral_preimage_emb e1.measurableEmbedding
      (fun q : ({i : Fin k // p i} → ℝ) × ({i : Fin k // ¬ p i} → ℝ) =>
        if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    erw [hmp1]
    have hsmS : Measurable sumS := by unfold sumS; fun_prop
    have hsmT : Measurable sumT := by unfold sumT; fun_prop
    have hint_prod : IntegrableOn
        (fun q : ({i : Fin k // p i} → ℝ) × ({i : Fin k // ¬ p i} → ℝ) =>
          if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      have hmeas : Measurable (fun q : ({i : Fin k // p i} → ℝ) × ({i : Fin k // ¬ p i} → ℝ) =>
          if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0) := by
        refine Measurable.ite ?_ measurable_const measurable_const
        exact (measurableSet_lt (hsmS.comp measurable_fst) (hsmT.comp measurable_fst)).inter
          (measurableSet_le ((hsmT.comp measurable_fst).sub (hsmS.comp measurable_fst)) measurable_const)
      refine (integrableOn_const (C := 1) (isCompact_Icc.prod isCompact_Icc).measure_ne_top).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards with q
      split_ifs <;> norm_num
    have hsp :
        (∫ q : (Subtype p → ℝ) × ({i : Fin k // ¬ p i} → ℝ) in Set.Icc 0 1 ×ˢ Set.Icc 0 1,
          if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0) =
        ∫ y : Subtype p → ℝ in Set.Icc 0 1,
          ∫ _ : {i : Fin k // ¬ p i} → ℝ in Set.Icc 0 1,
            if sumS y < sumT y ∧ sumT y - sumS y ≤ h then (1 : ℝ) else 0 := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod
        (fun q : (Subtype p → ℝ) × ({i : Fin k // ¬ p i} → ℝ) =>
          if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0)
        hint_prod
    convert hsp.trans (by
      have hvol : (volume.real (Set.Icc (0 : {i : Fin k // ¬ p i} → ℝ) 1)) = 1 := by
        rw [Measure.real_def, volume_Icc_unit]
      simp_rw [setIntegral_const, hvol, one_smul]
      rfl)
    · rfl
  rw [hstep1]
  let eFin : Fin (2 * j) ≃ Fin j ⊕ Fin j :=
    (finSumFinEquiv.trans (finCongr (two_mul j).symm)).symm
  let eS : S ≃ Fin j := S.equivFinOfCardEq hS
  let eT : T ≃ Fin j := T.equivFinOfCardEq hT
  let eST : Fin j ⊕ Fin j ≃ {i : Fin k // p i} :=
    { toFun := fun s => match s with
        | Sum.inl a => ⟨(eS.symm a).1, Finset.mem_union_left T (eS.symm a).2⟩
        | Sum.inr b => ⟨(eT.symm b).1, Finset.mem_union_right S (eT.symm b).2⟩
      invFun := fun i =>
        if hi : i.1 ∈ S then Sum.inl (eS ⟨i.1, hi⟩)
        else Sum.inr (eT ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hi⟩)
      left_inv := fun s => by
        rcases s with a | b
        · simp
        · have hnot : (eT.symm b).1 ∉ S :=
            Finset.disjoint_right.1 hdisj (eT.symm b).2
          simp [dif_neg hnot]
      right_inv := fun i => by
        by_cases hi : i.1 ∈ S
        · simp [dif_pos hi]
        · simp [dif_neg hi] }
  let e2 : Fin (2 * j) ≃ {i : Fin k // p i} := eFin.trans eST
  let me2 := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e2
  have hme2 := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e2
  have happly2 : ∀ w r, me2 w (e2 r) = w r :=
    fun w r => Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e2 w r
  have hpre2 : me2 ⁻¹' Set.Icc (0 : {i : Fin k // p i} → ℝ) 1 =
      Set.Icc (0 : Fin (2 * j) → ℝ) 1 := by
    ext w
    rw [Set.mem_preimage, mem_Icc_unit_iff, mem_Icc_unit_iff]
    constructor
    · intro h r; rw [← happly2 w r]; exact h (e2 r)
    · intro h i
      have heq : me2 w i = w (e2.symm i) := by
        rw [← happly2 w (e2.symm i), e2.apply_symm_apply]
      rw [heq]; exact h (e2.symm i)
  have hsumS2 : ∀ w : Fin (2 * j) → ℝ,
      sumS (me2 w) = ∑ a : Fin j, w (eFin.symm (Sum.inl a)) := fun w => by
    unfold sumS
    rw [← Equiv.sum_comp eS.symm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have heq : (⟨(eS.symm a).1, Finset.mem_union_left T (eS.symm a).2⟩ : {i : Fin k // p i}) =
        e2 (eFin.symm (Sum.inl a)) := by
      simp [e2, eST]
    rw [heq, happly2]
  have hsumT2 : ∀ w : Fin (2 * j) → ℝ,
      sumT (me2 w) = ∑ b : Fin j, w (eFin.symm (Sum.inr b)) := fun w => by
    unfold sumT
    rw [← Equiv.sum_comp eT.symm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have heq : (⟨(eT.symm b).1, Finset.mem_union_right S (eT.symm b).2⟩ : {i : Fin k // p i}) =
        e2 (eFin.symm (Sum.inr b)) := by
      simp [e2, eST]
    rw [heq, happly2]
  let sumL (w : Fin (2 * j) → ℝ) : ℝ := ∑ a : Fin j, w (eFin.symm (Sum.inl a))
  let sumR (w : Fin (2 * j) → ℝ) : ℝ := ∑ b : Fin j, w (eFin.symm (Sum.inr b))
  have hstep2 :
      (∫ y in Set.Icc (0 : {i : Fin k // p i} → ℝ) 1,
        if sumS y < sumT y ∧ sumT y - sumS y ≤ h then (1 : ℝ) else 0) =
      ∫ w in Set.Icc (0 : Fin (2 * j) → ℝ) 1,
        if sumL w < sumR w ∧ sumR w - sumL w ≤ h then (1 : ℝ) else 0 := by
    have hmp2 := hme2.setIntegral_preimage_emb me2.measurableEmbedding
      (fun y : {i : Fin k // p i} → ℝ =>
        if sumS y < sumT y ∧ sumT y - sumS y ≤ h then (1 : ℝ) else 0)
      (Set.Icc (0 : {i : Fin k // p i} → ℝ) 1)
    rw [← hmp2, hpre2]
    refine setIntegral_congr_fun measurableSet_Icc (fun w _ => ?_)
    rw [hsumS2 w, hsumT2 w]
  rw [hstep2]
  let f : Fin (2 * j) → ℝ ≃ᵐ ℝ := fun r =>
    match eFin r with
    | Sum.inl _ => MeasurableEquiv.subLeft (1 / 2)
    | Sum.inr _ => MeasurableEquiv.addRight (-1 / 2)
  let me3 := MeasurableEquiv.piCongrRight f
  have hf_mp : ∀ r, MeasurePreserving (f r) volume volume := fun r => by
    dsimp only [f]
    cases eFin r
    · exact Measure.measurePreserving_sub_left volume (1 / 2)
    · exact measurePreserving_add_right volume (-1 / 2)
  have hme3 := volume_preserving_piCongrRight f hf_mp
  have hpre3 : me3 ⁻¹' Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2) =
      Set.Icc (0 : Fin (2 * j) → ℝ) 1 := by
    ext w
    rw [Set.mem_preimage, mem_Icc_symm_iff, mem_Icc_unit_iff]
    refine forall_congr' (fun r => ?_)
    have happly3 : me3 w r = f r (w r) := rfl
    rw [happly3]
    dsimp only [f]
    cases hr : eFin r
    · change -1 / 2 ≤ 1 / 2 - w r ∧ 1 / 2 - w r ≤ 1 / 2 ↔ 0 ≤ w r ∧ w r ≤ 1
      exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
    · change -1 / 2 ≤ w r + (-1 / 2) ∧ w r + (-1 / 2) ≤ 1 / 2 ↔ 0 ≤ w r ∧ w r ≤ 1
      exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
  have hZ3 : ∀ w : Fin (2 * j) → ℝ, Z (2 * j) (me3 w) = sumR w - sumL w := fun w => by
    unfold Z sumR sumL
    rw [← Equiv.sum_comp eFin.symm, Fintype.sum_sum_type]
    have hL : (∑ a : Fin j, me3 w (eFin.symm (Sum.inl a))) =
        (j : ℝ) * (1 / 2) - ∑ a : Fin j, w (eFin.symm (Sum.inl a)) := by
      have hterm : ∀ a : Fin j, me3 w (eFin.symm (Sum.inl a)) =
          1 / 2 - w (eFin.symm (Sum.inl a)) := fun a => by
        change f (eFin.symm (Sum.inl a)) (w (eFin.symm (Sum.inl a))) = _
        dsimp only [f]
        simp only [Equiv.apply_symm_apply]
        rfl
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hR : (∑ b : Fin j, me3 w (eFin.symm (Sum.inr b))) =
        (∑ b : Fin j, w (eFin.symm (Sum.inr b))) - (j : ℝ) * (1 / 2) := by
      have hterm : ∀ b : Fin j, me3 w (eFin.symm (Sum.inr b)) =
          w (eFin.symm (Sum.inr b)) - 1 / 2 := fun b => by
        change f (eFin.symm (Sum.inr b)) (w (eFin.symm (Sum.inr b))) = _
        dsimp only [f]
        simp only [Equiv.apply_symm_apply]
        change w (eFin.symm (Sum.inr b)) + (-1 / 2) = w (eFin.symm (Sum.inr b)) - 1 / 2
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hL, hR]
    ring
  have hcond : ∀ w : Fin (2 * j) → ℝ,
      (sumL w < sumR w ∧ sumR w - sumL w ≤ h) ↔
      (0 < Z (2 * j) (me3 w) ∧ Z (2 * j) (me3 w) ≤ h) := fun w => by
    rw [hZ3 w, sub_pos]
  simp_rw [hcond]
  rw [← hpre3]
  exact hme3.setIntegral_preimage_emb me3.measurableEmbedding
    (fun z : Fin (2 * j) → ℝ => if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0)
    (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2))

end MO512617H1

private theorem h1_proof : MO512617R1.H1 := by
  classical
  intro k j hj hjk
  dsimp only
  let sets := (Finset.univ : Finset (Fin k)).powersetCard j
  let h : ℝ := Real.sqrt j / (32 * (k.choose j : ℝ))
  let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧ subsetSum x p.2 - subsetSum x p.1 ≤ h
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hcho_pos : 0 < k.choose j := Nat.choose_pos (by omega)
  have hcho_real_pos : (0 : ℝ) < k.choose j := Nat.cast_pos.2 hcho_pos
  have hh_pos : 0 < h := div_pos (Real.sqrt_pos.2 hjpos) (by positivity)
  have h32 : (1 : ℝ) ≤ 32 * (k.choose j : ℝ) := by
    have h1 : (1 : ℝ) ≤ k.choose j := by exact_mod_cast hcho_pos
    linarith
  have hh_le : h ≤ Real.sqrt j := div_le_self (Real.sqrt_nonneg j) h32
  have hint : ∀ p ∈ sets.product sets,
      IntegrableOn (fun x : Sample k => if near p x then (1 : ℝ) else 0)
        (Set.Icc (0 : Sample k) 1) := by
    intro p _
    have hm : MeasurableSet {x : Sample k | near p x} := by
      by_cases hd : Disjoint p.1 p.2
      · simp only [near, hd, true_and]
        exact (measurableSet_lt (MO512617R1.sum_meas p.1) (MO512617R1.sum_meas p.2)).inter
          (measurableSet_le ((MO512617R1.sum_meas p.2).sub (MO512617R1.sum_meas p.1))
            measurable_const)
      · simp [near, hd]
    refine ((integrableOn_const isCompact_Icc.measure_ne_top (C := (1 : ℝ))).indicator hm).congr_fun ?_ measurableSet_Icc
    intro x _
    by_cases hx : near p x <;> simp [Set.indicator, hx]
  have hswap : (∫ x in Set.Icc (0 : Sample k) 1,
        ∑ p ∈ sets.product sets, if near p x then (1 : ℝ) else 0) =
      ∑ p ∈ sets.product sets, ∫ x in Set.Icc (0 : Sample k) 1,
        if near p x then (1 : ℝ) else 0 := by
    rw [integral_finsetSum _ hint]
  have hgoal_eq : (∫ x in Set.Icc (0 : Sample k) 1,
        ∑ p ∈ sets.product sets, @ite ℝ (near p x) (Classical.propDecidable _) 1 0) =
      ∫ x in Set.Icc (0 : Sample k) 1, ∑ p ∈ sets.product sets, if near p x then (1 : ℝ) else 0 := by
    refine setIntegral_congr_fun measurableSet_Icc (fun x _ => Finset.sum_congr rfl (fun p _ => ?_))
    split_ifs <;> rfl
  change 5 * ((k - j).choose j : ℝ) / 384 ≤
    ∫ x in Set.Icc (0 : Sample k) 1, ∑ p ∈ sets.product sets, @ite ℝ (near p x) (Classical.propDecidable _) 1 0
  rw [hgoal_eq, hswap]
  let c : ℝ := ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
    if 0 < MO512617H1.Z (2 * j) z ∧ MO512617H1.Z (2 * j) z ≤ h then (1 : ℝ) else 0
  have hterm : ∀ p ∈ sets.product sets,
      (∫ x in Set.Icc (0 : Sample k) 1, if near p x then (1 : ℝ) else 0) =
      if Disjoint p.1 p.2 then c else 0 := by
    intro p hp
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    have hS : p.1.card = j := (Finset.mem_powersetCard.1 hp1).2
    have hT : p.2.card = j := (Finset.mem_powersetCard.1 hp2).2
    by_cases hd : Disjoint p.1 p.2
    · simp only [near, hd, true_and, ↓reduceIte]
      exact MO512617H1.pair_integral_eq p.1 p.2 hS hT hd h
    · simp [near, hd]
  rw [Finset.sum_congr rfl hterm]
  have hcount : (∑ p ∈ sets.product sets, if Disjoint p.1 p.2 then c else 0) =
      ((k.choose j : ℝ) * ((k - j).choose j : ℝ)) * c := by
    rw [Finset.product_eq_sprod, Finset.sum_product]
    have hinner : ∀ S ∈ sets,
        (∑ T ∈ sets, if Disjoint S T then c else 0) = ((k - j).choose j : ℝ) * c := by
      intro S hSmem
      have hScard : S.card = j := (Finset.mem_powersetCard.1 hSmem).2
      have hfilt : sets.filter (Disjoint S) = Sᶜ.powersetCard j := by
        ext T
        simp only [Finset.mem_filter, sets, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.subset_compl_iff_disjoint_left, and_comm]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_compl, Fintype.card_fin, hScard, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hcount]
  have hwin := MO512617H1.dens_window_lower j hj hh_pos hh_le
  have hcalc : ((k.choose j : ℝ) * ((k - j).choose j : ℝ)) *
      ((5 / 12 : ℝ) * (h / Real.sqrt j)) = 5 * ((k - j).choose j : ℝ) / 384 := by
    dsimp only [h]
    have hsq : Real.sqrt j ≠ 0 := (Real.sqrt_pos.2 hjpos).ne'
    field_simp [hcho_real_pos.ne', hsq]
    ring
  rw [← hcalc]
  exact mul_le_mul_of_nonneg_left hwin (by positivity)

end

section

/-!
# Interloper bound for adjacent disjoint subset sums

We prove `MO512617R1.H2`: for `1 ≤ j` and `2 * j ≤ k`, the expected number of
ordered disjoint `j`-subset pairs `(S, T)` of `Fin k` with
`0 < subsetSum x T - subsetSum x S ≤ √j / (32 * C(k, j))` that admit a third `j`-subset
`U` strictly between `subsetSum x S` and `subsetSum x T` is at most `C(k - j, j) / 128`.

The proof decomposes `(subsetSum x T - subsetSum x S, subsetSum x U - subsetSum x S)`
into two independent signed sums of uniform `[0, 1]` variables of sizes `l = j + s - t`
and `m = j + t - s`, bounds each 1D interval probability by `2 / √a` via fair-bit
splitting and the central binomial inequality `(C(m, m/2))^2 * (m + 1) ≤ 4^m`, integrates
over the right triangle of area `h^2 / 2` by Tonelli and layer-cake, and sums over `U`
using the exact overlap second moment `∑_U (|S ∩ U| - |T ∩ U|)^2 ≤ j * C(k, j)`.
-/

namespace MO512617H2

open MeasureTheory OMA.S_mo_512617
open scoped BigOperators ENNReal

/- Section 1: Central binomial inequality -/

private lemma centralBinom_even_sq_mul_le (n : ℕ) :
    ((2 * n).choose n) ^ 2 * (2 * n + 1) ≤ 4 ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : (n + 1) * (2 * (n + 1)).choose (n + 1) =
        2 * (2 * n + 1) * (2 * n).choose n := by
      have h1 : (2 * n + 2) * (2 * n + 1).choose n =
          (2 * n + 2).choose (n + 1) * (n + 1) := Nat.add_one_mul_choose_eq (2 * n + 1) n
      have h2 : (2 * n + 1) * (2 * n).choose n =
          (2 * n + 1).choose (n + 1) * (n + 1) := Nat.add_one_mul_choose_eq (2 * n) n
      have hsymm : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n :=
        Nat.choose_symm_of_eq_add (n := 2 * n + 1) (a := n + 1) (b := n) (by omega)
      rw [hsymm] at h2
      have hmul : (n + 1) * ((n + 1) * (2 * (n + 1)).choose (n + 1)) =
          (n + 1) * (2 * (2 * n + 1) * (2 * n).choose n) := by
        calc (n + 1) * ((n + 1) * (2 * (n + 1)).choose (n + 1))
            = (n + 1) * ((2 * n + 2).choose (n + 1) * (n + 1)) := by
              rw [show 2 * (n + 1) = 2 * n + 2 by omega]; ring
          _ = (n + 1) * ((2 * n + 2) * (2 * n + 1).choose n) := by rw [← h1]
          _ = 2 * (n + 1) * ((2 * n + 1).choose n * (n + 1)) := by ring
          _ = 2 * (n + 1) * ((2 * n + 1) * (2 * n).choose n) := by rw [← h2]
          _ = (n + 1) * (2 * (2 * n + 1) * (2 * n).choose n) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul
    have hstep : (2 * n + 1) * (2 * n + 3) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    have hmul : (n + 1) ^ 2 * (((2 * (n + 1)).choose (n + 1)) ^ 2 * (2 * (n + 1) + 1)) ≤
        (n + 1) ^ 2 * 4 ^ (2 * (n + 1)) := by
      calc (n + 1) ^ 2 * (((2 * (n + 1)).choose (n + 1)) ^ 2 * (2 * (n + 1) + 1))
          = ((n + 1) * (2 * (n + 1)).choose (n + 1)) ^ 2 * (2 * n + 3) := by ring
        _ = (2 * (2 * n + 1) * (2 * n).choose n) ^ 2 * (2 * n + 3) := by rw [hrec]
        _ = 4 * ((2 * n + 1) * (2 * n + 3)) * (((2 * n).choose n) ^ 2 * (2 * n + 1)) := by ring
        _ ≤ 4 * (4 * (n + 1) ^ 2) * 4 ^ (2 * n) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hstep) ih
        _ = (n + 1) ^ 2 * 4 ^ (2 * (n + 1)) := by
            rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
            ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma centralBinom_sq_mul_le (m : ℕ) :
    (m.choose (m / 2)) ^ 2 * (m + 1) ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · simpa [Nat.mul_div_right n (by norm_num : 0 < 2)] using centralBinom_even_sq_mul_le n
  · have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv]
    have htwo : 2 * (2 * n + 1).choose n = (2 * (n + 1)).choose (n + 1) := by
      have h1 : (2 * n + 2) * (2 * n + 1).choose n =
          (2 * n + 2).choose (n + 1) * (n + 1) := Nat.add_one_mul_choose_eq (2 * n + 1) n
      have h2 : (n + 1) * (2 * (2 * n + 1).choose n) =
          (n + 1) * (2 * (n + 1)).choose (n + 1) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega]
        linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h2
    have heven := centralBinom_even_sq_mul_le (n + 1)
    have h4 : 4 * (((2 * n + 1).choose n) ^ 2 * (2 * n + 1 + 1)) ≤ 4 * 4 ^ (2 * n + 1) := by
      calc 4 * (((2 * n + 1).choose n) ^ 2 * (2 * n + 1 + 1))
          = (2 * (2 * n + 1).choose n) ^ 2 * (2 * n + 2) := by ring
        _ = ((2 * (n + 1)).choose (n + 1)) ^ 2 * (2 * n + 2) := by rw [htwo]
        _ ≤ ((2 * (n + 1)).choose (n + 1)) ^ 2 * (2 * (n + 1) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 ^ (2 * (n + 1)) := heven
        _ = 4 * 4 ^ (2 * n + 1) := by
            rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
            ring
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

private lemma choose_div_two_pow_le_inv_sqrt (m r : ℕ) :
    (m.choose r : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  have hmid : m.choose r ≤ m.choose (m / 2) := Nat.choose_le_middle r m
  have hsq : ((m.choose (m / 2) : ℝ) ^ 2) * ((m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by
    exact_mod_cast centralBinom_sq_mul_le m
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hspos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ h2pos hspos, one_mul]
  have hle : (m.choose r : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
      (m.choose (m / 2) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmid) (Real.sqrt_nonneg _)
  refine hle.trans ?_
  have hsq' : ((m.choose (m / 2) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, pow_mul]
    norm_num
    simpa [Nat.cast_add, Nat.cast_one] using hsq
  nlinarith [sq_nonneg ((m.choose (m / 2) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ m),
    mul_nonneg (Nat.cast_nonneg (m.choose (m / 2))) (Real.sqrt_nonneg ((m + 1 : ℕ) : ℝ))]

/- Section 2: Uniform probability measure on [0, 1] and 1D signed-sum interval bound -/

private noncomputable def unitMeas : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

private instance unitMeas_isProbability : IsProbabilityMeasure unitMeas := by
  constructor
  simp [unitMeas, Real.volume_Icc]

private noncomputable def cubeMeas (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => unitMeas)

private instance cubeMeas_isProbability (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (cubeMeas ι) := by
  unfold cubeMeas
  infer_instance

private lemma cubeMeas_sFinite (ι : Type*) [Fintype ι] : SFinite (cubeMeas ι) := by
  have : IsProbabilityMeasure (cubeMeas ι) := cubeMeas_isProbability ι
  infer_instance

private lemma cubeMeas_eq_volume_restrict (ι : Type*) [Fintype ι] :
    cubeMeas ι = (volume : Measure (ι → ℝ)).restrict (Set.Icc (0 : ι → ℝ) 1) := by
  have hIcc : Set.Icc (0 : ι → ℝ) 1 = Set.univ.pi (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [hIcc, cubeMeas, unitMeas]
  exact (Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ))
    (fun _ : ι => Set.Icc (0 : ℝ) 1)).symm

private lemma unitMeas_half_split (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂unitMeas =
      ∫⁻ u in Set.Icc (0 : ℝ) (1 / 2), (f u + f (u + 1 / 2)) := by
  have hIcc_ae : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      (Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (1 / 2 : ℝ) 1 : Set ℝ) := by
    have h1 : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Set.Ico (0 : ℝ) 1 : Set ℝ) :=
      Ico_ae_eq_Icc.symm
    have h2 : Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (1 / 2 : ℝ) 1 :=
      (Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)).symm
    rw [← h2]
    exact h1
  have hhalf_ae : (Set.Icc (0 : ℝ) (1 / 2) : Set ℝ) =ᵐ[volume] (Set.Ico (0 : ℝ) (1 / 2) : Set ℝ) :=
    Ico_ae_eq_Icc.symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Ico (1 / 2 : ℝ) 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have h1 : ∫⁻ x, f x ∂unitMeas =
      (∫⁻ x in Set.Ico (0 : ℝ) (1 / 2), f x) + ∫⁻ x in Set.Ico (1 / 2 : ℝ) 1, f x := by
    rw [unitMeas, setLIntegral_congr hIcc_ae,
      lintegral_union measurableSet_Ico hdisj]
  have hshift : ∫⁻ x in Set.Ico (1 / 2 : ℝ) 1, f x =
      ∫⁻ u in Set.Ico (0 : ℝ) (1 / 2), f (u + 1 / 2) := by
    have hmp : MeasurePreserving (fun u : ℝ => u + 1 / 2) volume volume :=
      measurePreserving_add_right volume (1 / 2 : ℝ)
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
    rw [← hmp.lintegral_comp (hf.indicator measurableSet_Ico)]
    congr 1
    ext u
    by_cases hu : u ∈ Set.Ico (0 : ℝ) (1 / 2)
    · have hu' : u + 1 / 2 ∈ Set.Ico (1 / 2 : ℝ) 1 :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
    · have hu' : u + 1 / 2 ∉ Set.Ico (1 / 2 : ℝ) 1 := by
        intro h; exact hu ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
  rw [h1, hshift, ← lintegral_add_left hf]
  exact setLIntegral_congr hhalf_ae.symm

private lemma lintegral_unif_sum_split (m : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g (∑ i : Fin m, x i) ∂cubeMeas (Fin m) =
      ∫⁻ u in Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)),
        ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) * g ((∑ i : Fin m, u i) + (r : ℝ) / 2) := by
  induction m generalizing g with
  | zero =>
    have hpi : Set.univ.pi (fun _ : Fin 0 => Set.Icc (0 : ℝ) (1 / 2)) = Set.univ := by
      ext u; simp
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 => Set.univ) := by
        ext u; simp
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ = 1
      rw [huniv, Measure.pi_pi]
      simp
    rw [hpi, Measure.restrict_univ]
    simp [cubeMeas, hvol]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (cubeMeas (Fin (m + 1))) (unitMeas.prod (cubeMeas (Fin m))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitMeas) 0
    have hmp_vol : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
    have hsum_eq : ∀ x : Fin (m + 1) → ℝ,
        ∑ i : Fin (m + 1), x i = (e x).1 + ∑ i : Fin m, (e x).2 i := by
      intro x
      rw [Fin.sum_univ_succ]
      rfl
    have hmeas_p : Measurable (fun p : ℝ × (Fin m → ℝ) => g (p.1 + ∑ i : Fin m, p.2 i)) :=
      hg.comp (measurable_fst.add (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp measurable_snd))
    have hLHS : ∫⁻ x, g (∑ i : Fin (m + 1), x i) ∂cubeMeas (Fin (m + 1)) =
        ∫⁻ p, g (p.1 + ∑ i : Fin m, p.2 i) ∂(unitMeas.prod (cubeMeas (Fin m))) := by
      rw [← hmp.lintegral_comp hmeas_p]
      congr 1; ext x; rw [hsum_eq x]
    rw [hLHS, lintegral_prod _ hmeas_p.aemeasurable]
    have hinner : ∀ x0 : ℝ,
        ∫⁻ y, g (x0 + ∑ i : Fin m, y i) ∂cubeMeas (Fin m) =
        ∫⁻ v in Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)),
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) *
            g (x0 + ((∑ i : Fin m, v i) + (r : ℝ) / 2)) := by
      intro x0
      exact ih (fun s => g (x0 + s)) (hg.comp (measurable_const.add measurable_id))
    simp_rw [hinner]
    have hmeas_outer : Measurable (fun x0 : ℝ =>
        ∫⁻ v in Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)),
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) *
            g (x0 + ((∑ i : Fin m, v i) + (r : ℝ) / 2))) := by
      have hf : Measurable (fun p : ℝ × (Fin m → ℝ) =>
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) *
            g (p.1 + ((∑ i : Fin m, p.2 i) + (r : ℝ) / 2))) := by
        refine Finset.measurable_sum _ fun r _ => Measurable.const_mul ?_ _
        exact hg.comp (measurable_fst.add ((Finset.measurable_sum _ fun i _ =>
          (measurable_pi_apply i).comp measurable_snd).add measurable_const))
      exact hf.lintegral_prod_right'
    rw [unitMeas_half_split _ hmeas_outer]
    have hcomb : ∀ u0 : ℝ,
        (∫⁻ v in Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)),
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) *
            g (u0 + ((∑ i : Fin m, v i) + (r : ℝ) / 2))) +
        (∫⁻ v in Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)),
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) *
            g (u0 + 1 / 2 + ((∑ i : Fin m, v i) + (r : ℝ) / 2))) =
        ∫⁻ v in Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)),
          ∑ r ∈ Finset.range (m + 2), ((m + 1).choose r : ℝ≥0∞) *
            g (u0 + ∑ i : Fin m, v i + (r : ℝ) / 2) := by
      intro u0
      rw [← lintegral_add_left]
      swap
      · refine Finset.measurable_sum _ fun r _ => Measurable.const_mul ?_ _
        exact hg.comp (measurable_const.add ((Finset.measurable_sum _ fun i _ =>
          measurable_pi_apply i).add measurable_const))
      congr 1; ext v
      set S := u0 + ∑ i : Fin m, v i
      have harg1 : ∀ r : ℕ, u0 + ((∑ i : Fin m, v i) + (r : ℝ) / 2) = S + (r : ℝ) / 2 := by
        intro r; simp [S]; ring
      have harg2 : ∀ r : ℕ, u0 + 1 / 2 + ((∑ i : Fin m, v i) + (r : ℝ) / 2) =
          S + ((r + 1 : ℕ) : ℝ) / 2 := by
        intro r; simp [S]; ring
      simp_rw [harg1, harg2]
      have hpad1 : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) * g (S + (r : ℝ) / 2) =
          ∑ r ∈ Finset.range (m + 2), (m.choose r : ℝ≥0∞) * g (S + (r : ℝ) / 2) := by
        symm
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
        simp
      have hpad2 : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) * g (S + ((r + 1 : ℕ) : ℝ) / 2) =
          ∑ r ∈ Finset.range (m + 2),
            (if r = 0 then (0 : ℝ≥0∞) else (m.choose (r - 1) : ℝ≥0∞)) * g (S + (r : ℝ) / 2) := by
        symm
        rw [Finset.sum_range_succ']
        simp
      rw [hpad1, hpad2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      cases r with
      | zero => simp
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [← add_mul, add_comm (m.choose (r + 1) : ℝ≥0∞), ← Nat.cast_add, ← Nat.choose_succ_succ']
    simp_rw [hcomb]
    have hprod_set : e ⁻¹' (Set.Icc (0 : ℝ) (1 / 2) ×ˢ
        Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2))) =
        Set.univ.pi (fun _ : Fin (m + 1) => Set.Icc (0 : ℝ) (1 / 2)) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · rintro ⟨h0, htail⟩ i
        refine Fin.cases h0 (fun j => htail j) i
      · intro h
        exact ⟨h 0, fun j => h j.succ⟩
    have hprod_meas : (volume.restrict (Set.Icc (0 : ℝ) (1 / 2))).prod
        (volume.restrict (Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)))) =
        (volume.prod volume).restrict
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ
            Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2))) :=
      Measure.prod_restrict _ _
    have hRHS_f : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        ∑ r ∈ Finset.range (m + 2), ((m + 1).choose r : ℝ≥0∞) *
          g (p.1 + ∑ i : Fin m, p.2 i + (r : ℝ) / 2)) := by
      refine Finset.measurable_sum _ fun r _ => Measurable.const_mul ?_ _
      exact hg.comp ((measurable_fst.add (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp measurable_snd)).add measurable_const)
    rw [← lintegral_prod _ hRHS_f.aemeasurable, hprod_meas]
    have hset_meas : MeasurableSet (Set.Icc (0 : ℝ) (1 / 2) ×ˢ
        Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2))) :=
      measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    have hmp_restr : MeasurePreserving e
        (volume.restrict (Set.univ.pi (fun _ : Fin (m + 1) => Set.Icc (0 : ℝ) (1 / 2))))
        ((volume.prod volume).restrict
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ
            Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)))) := by
      rw [← hprod_set]
      exact hmp_vol.restrict_preimage hset_meas
    rw [← hmp_restr.lintegral_comp hRHS_f]
    congr 1; ext u
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hsum_eq u]

private lemma interval_sum_le_two (m : ℕ) (U lo hi : ℝ) :
    ∑ r ∈ Finset.range (m + 1),
      ∫⁻ t, Set.indicator (Set.Ioc lo hi) 1 (U + (r : ℝ) / 2 + t) ∂unitMeas ≤
      ENNReal.ofReal (2 * (hi - lo)) := by
  have hsingle : ∀ r : ℕ,
      ∫⁻ t, Set.indicator (Set.Ioc lo hi) 1 (U + (r : ℝ) / 2 + t) ∂unitMeas =
      ∫⁻ z in Set.Ioc lo hi,
        Set.indicator (Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1)) (1 : ℝ → ℝ≥0∞) z := by
    intro r
    have hIco : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Set.Ico (0 : ℝ) 1 : Set ℝ) :=
      Ico_ae_eq_Icc.symm
    rw [unitMeas, setLIntegral_congr hIco, ← lintegral_indicator measurableSet_Ico]
    have hmp : MeasurePreserving (fun t : ℝ => U + (r : ℝ) / 2 + t) volume volume :=
      measurePreserving_add_left volume (U + (r : ℝ) / 2)
    have hmeas : Measurable (Set.indicator (Set.Ioc lo hi)
        (Set.indicator (Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1)) (1 : ℝ → ℝ≥0∞))) :=
      (measurable_const.indicator measurableSet_Ico).indicator measurableSet_Ioc
    rw [← lintegral_indicator measurableSet_Ioc, ← hmp.lintegral_comp hmeas]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
    · have ht' : U + (r : ℝ) / 2 + t ∈ Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1) := by
        simp only [Set.mem_Ico] at ht ⊢
        constructor <;> linarith
      by_cases hz : U + (r : ℝ) / 2 + t ∈ Set.Ioc lo hi <;> simp [Set.indicator, ht, ht', hz]
    · have ht' : U + (r : ℝ) / 2 + t ∉ Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1) := by
        simp only [Set.mem_Ico] at ht ⊢
        intro ⟨h1, h2⟩
        exact ht ⟨by linarith, by linarith⟩
      by_cases hz : U + (r : ℝ) / 2 + t ∈ Set.Ioc lo hi <;> simp [Set.indicator, ht, ht', hz]
  simp_rw [hsingle]
  have hswap : ∑ r ∈ Finset.range (m + 1),
      ∫⁻ z in Set.Ioc lo hi,
        Set.indicator (Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1)) (1 : ℝ → ℝ≥0∞) z =
      ∫⁻ z in Set.Ioc lo hi, ∑ r ∈ Finset.range (m + 1),
        Set.indicator (Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1)) (1 : ℝ → ℝ≥0∞) z := by
    symm
    exact lintegral_finsetSum _ fun r _ => measurable_const.indicator measurableSet_Ico
  rw [hswap]
  have hpt : ∀ z : ℝ,
      ∑ r ∈ Finset.range (m + 1),
        Set.indicator (Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1)) (1 : ℝ → ℝ≥0∞) z ≤
      (2 : ℝ≥0∞) := by
    intro z
    classical
    let S : Finset ℕ := (Finset.range (m + 1)).filter fun r : ℕ =>
      z ∈ Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1)
    have hsum : ∑ r ∈ Finset.range (m + 1),
        Set.indicator (Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1)) (1 : ℝ → ℝ≥0∞) z =
        (S.card : ℝ≥0∞) := by
      simp only [S, Set.indicator, Pi.one_apply, Finset.sum_boole]
    rw [hsum]
    have hcard : S.card ≤ 2 := by
      by_cases hne : S.Nonempty
      · let r0 : ℕ := S.min' hne
        have hr0 : r0 ∈ S := Finset.min'_mem S hne
        have hsub : S ⊆ {r0, r0 + 1} := by
          intro r hr
          have hge : r0 ≤ r := Finset.min'_le S r hr
          have hr0' : U + (r0 : ℝ) / 2 ≤ z ∧ z < U + (r0 : ℝ) / 2 + 1 := (Finset.mem_filter.mp hr0).2
          have hr' : U + (r : ℝ) / 2 ≤ z ∧ z < U + (r : ℝ) / 2 + 1 := (Finset.mem_filter.mp hr).2
          have hlt : (r : ℝ) < (r0 : ℝ) + 2 := by linarith
          have hlt' : r < r0 + 2 := by exact_mod_cast hlt
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    exact_mod_cast hcard
  calc ∫⁻ z in Set.Ioc lo hi,
        ∑ r ∈ Finset.range (m + 1),
          Set.indicator (Set.Ico (U + (r : ℝ) / 2) (U + (r : ℝ) / 2 + 1)) (1 : ℝ → ℝ≥0∞) z
      ≤ ∫⁻ _ in Set.Ioc lo hi, (2 : ℝ≥0∞) := lintegral_mono hpt
    _ = 2 * volume (Set.Ioc lo hi) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal (2 * (hi - lo)) := by
        rw [Real.volume_Ioc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp

private lemma unif_sum_Ioc_le (a : ℕ) (ha : 1 ≤ a) (lo hi : ℝ) (hle : lo ≤ hi) :
    ∫⁻ x, Set.indicator (Set.Ioc lo hi) 1 (∑ i : Fin a, x i) ∂cubeMeas (Fin a) ≤
      ENNReal.ofReal ((2 / Real.sqrt (a : ℝ)) * (hi - lo)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp : MeasurePreserving e (cubeMeas (Fin (m + 1))) (unitMeas.prod (cubeMeas (Fin m))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitMeas) 0
  have hmeas_ind : Measurable (Set.indicator (Set.Ioc lo hi) (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Ioc
  have hmeas_prod : Measurable (fun p : ℝ × (Fin m → ℝ) =>
      Set.indicator (Set.Ioc lo hi) 1 (p.1 + ∑ i : Fin m, p.2 i)) :=
    hmeas_ind.comp (measurable_fst.add (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp measurable_snd))
  have hsplit : ∫⁻ x, Set.indicator (Set.Ioc lo hi) 1 (∑ i : Fin (m + 1), x i) ∂cubeMeas (Fin (m + 1)) =
      ∫⁻ y, (∫⁻ t, Set.indicator (Set.Ioc lo hi) 1 ((∑ i : Fin m, y i) + t) ∂unitMeas) ∂cubeMeas (Fin m) := by
    have h1 : ∫⁻ x, Set.indicator (Set.Ioc lo hi) 1 (∑ i : Fin (m + 1), x i) ∂cubeMeas (Fin (m + 1)) =
        ∫⁻ x, Set.indicator (Set.Ioc lo hi) 1 ((e x).1 + ∑ i : Fin m, (e x).2 i) ∂cubeMeas (Fin (m + 1)) := by
      congr 1; ext x; rw [Fin.sum_univ_succ]; rfl
    rw [h1, hmp.lintegral_comp hmeas_prod, lintegral_prod_symm _ hmeas_prod.aemeasurable]
    congr 1; ext y; congr 1; ext t; rw [add_comm]
  rw [hsplit]
  let g : ℝ → ℝ≥0∞ := fun s => ∫⁻ t, Set.indicator (Set.Ioc lo hi) 1 (s + t) ∂unitMeas
  have hg : Measurable g := by
    have hf : Measurable (fun p : ℝ × ℝ => Set.indicator (Set.Ioc lo hi) (1 : ℝ → ℝ≥0∞) (p.1 + p.2)) :=
      hmeas_ind.comp (measurable_fst.add measurable_snd)
    exact hf.lintegral_prod_right'
  change ∫⁻ y, g (∑ i : Fin m, y i) ∂cubeMeas (Fin m) ≤ _
  rw [lintegral_unif_sum_split m g hg]
  have hpt : ∀ u : Fin m → ℝ,
      ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) * g ((∑ i : Fin m, u i) + (r : ℝ) / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (2 * (hi - lo))) := by
    intro u
    have hcoeff : ∀ r ∈ Finset.range (m + 1),
        (m.choose r : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ))) := by
      intro r _
      have hle' := choose_div_two_pow_le_inv_sqrt m r
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hmul : (m.choose r : ℝ) ≤ (2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
        rwa [div_le_iff₀ h2pos, mul_comm] at hle'
      calc (m.choose r : ℝ≥0∞) = ENNReal.ofReal (m.choose r : ℝ) := by simp
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ))) :=
            ENNReal.ofReal_le_ofReal hmul
    calc ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) * g ((∑ i : Fin m, u i) + (r : ℝ) / 2)
        ≤ ∑ r ∈ Finset.range (m + 1),
            ENNReal.ofReal ((2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ))) *
              g ((∑ i : Fin m, u i) + (r : ℝ) / 2) :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hcoeff r hr) zero_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ))) *
            ∑ r ∈ Finset.range (m + 1), g ((∑ i : Fin m, u i) + (r : ℝ) / 2) := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ))) *
            ENNReal.ofReal (2 * (hi - lo)) :=
          mul_le_mul_of_nonneg_left (interval_sum_le_two m (∑ i : Fin m, u i) lo hi) zero_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (2 * (hi - lo))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hvol_half : (volume : Measure (Fin m → ℝ))
      (Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2))) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    change (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      (Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2))) = _
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc ∫⁻ u in Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)),
        ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) * g ((∑ i : Fin m, u i) + (r : ℝ) / 2)
      ≤ ∫⁻ _ in Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (1 / 2)),
          ENNReal.ofReal ((2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (2 * (hi - lo))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (2 * (hi - lo))) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
        rw [setLIntegral_const, hvol_half]
    _ = ENNReal.ofReal ((2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (hi - lo)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ m * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (2 * (hi - lo)) * (1 / 2 : ℝ) ^ m
            = ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) * ((2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (hi - lo)) := by ring
          _ = (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (hi - lo) := by rw [hpow, one_mul]

private lemma unitMeas_preserving_one_sub :
    MeasurePreserving (fun t : ℝ => 1 - t) unitMeas unitMeas := by
  have h1 : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
    Measure.measurePreserving_sub_left volume (1 : ℝ)
  have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hr := h1.restrict_preimage (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  rw [hpre] at hr
  exact hr

private lemma measurePreserving_cubeMeas_congr {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) (cubeMeas ι) (cubeMeas ι') := by
  let em := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have happly : ∀ (x : ι → ℝ) (j : ι'), em x j = x (e.symm j) := by
    intro x j; simp [em, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  refine ⟨em.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply em.measurable (MeasurableSet.univ_pi hs)]
  have hpre : em ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i : ι => s (e i)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      have hi := h (e i)
      rwa [happly, Equiv.symm_apply_apply] at hi
    · intro h j
      rw [happly]
      simpa using h (e.symm j)
  rw [hpre, cubeMeas, Measure.pi_pi]
  exact Equiv.prod_comp e (fun j => unitMeas (s j))

private lemma signed_sum_Ioc_le {ι : Type*} [Fintype ι] (hne : 1 ≤ Fintype.card ι)
    (σ : ι → Bool) (lo hi : ℝ) (hle : lo ≤ hi) :
    ∫⁻ x, Set.indicator (Set.Ioc lo hi) 1 (∑ i : ι, if σ i then x i else -x i) ∂cubeMeas ι ≤
      ENNReal.ofReal ((2 / Real.sqrt (Fintype.card ι : ℝ)) * (hi - lo)) := by
  let flip : (ι → ℝ) → (ι → ℝ) := fun x i => if σ i then x i else 1 - x i
  have hmp_flip : MeasurePreserving flip (cubeMeas ι) (cubeMeas ι) := by
    have hcoord : ∀ i : ι, MeasurePreserving (fun t : ℝ => if σ i then t else 1 - t) unitMeas unitMeas := by
      intro i
      cases σ i
      · exact unitMeas_preserving_one_sub
      · exact MeasurePreserving.id unitMeas
    have hmeas_flip : Measurable flip :=
      measurable_pi_lambda _ fun i => (hcoord i).measurable.comp (measurable_pi_apply i)
    refine ⟨hmeas_flip, ?_⟩
    have hmap := Measure.pi_map_pi (μ := fun _ : ι => unitMeas)
      (f := fun i (t : ℝ) => if σ i then t else 1 - t)
      (fun i => (hcoord i).measurable.aemeasurable)
    have hmap_eq : (fun i : ι => Measure.map (fun t : ℝ => if σ i then t else 1 - t) unitMeas) =
        fun _ : ι => unitMeas := by
      funext i; exact (hcoord i).map_eq
    simpa [cubeMeas, flip, hmap_eq] using hmap
  let c : ℝ := ∑ i : ι, if σ i then (0 : ℝ) else (1 : ℝ)
  have hsum_flip : ∀ x : ι → ℝ,
      (∑ i : ι, if σ i then x i else -x i) = (∑ i : ι, flip x i) - c := by
    intro x
    simp only [flip, c, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases σ i <;> simp
  have hmeas_ind : Measurable (Set.indicator (Set.Ioc (lo + c) (hi + c)) (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Ioc
  have hmeas : Measurable (fun y : ι → ℝ =>
      Set.indicator (Set.Ioc (lo + c) (hi + c)) (1 : ℝ → ℝ≥0∞) (∑ i : ι, y i)) :=
    hmeas_ind.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have heq : ∫⁻ x, Set.indicator (Set.Ioc lo hi) 1 (∑ i : ι, if σ i then x i else -x i) ∂cubeMeas ι =
      ∫⁻ y, Set.indicator (Set.Ioc (lo + c) (hi + c)) 1 (∑ i : ι, y i) ∂cubeMeas ι := by
    rw [← hmp_flip.lintegral_comp hmeas]
    congr 1; ext x
    rw [hsum_flip x]
    have hiff : (∑ i : ι, flip x i) - c ∈ Set.Ioc lo hi ↔
        (∑ i : ι, flip x i) ∈ Set.Ioc (lo + c) (hi + c) := by
      simp only [Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : (∑ i : ι, flip x i) ∈ Set.Ioc (lo + c) (hi + c)
    · simp [Set.indicator, h, hiff.mpr h]
    · simp [Set.indicator, h, mt hiff.mp h]
  rw [heq]
  let e := Fintype.equivFin ι
  let em := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hmp_e : MeasurePreserving em (cubeMeas ι) (cubeMeas (Fin (Fintype.card ι))) :=
    measurePreserving_cubeMeas_congr e
  have hmeas_fin : Measurable (fun y : Fin (Fintype.card ι) → ℝ =>
      Set.indicator (Set.Ioc (lo + c) (hi + c)) (1 : ℝ → ℝ≥0∞) (∑ i : Fin (Fintype.card ι), y i)) :=
    hmeas_ind.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have heq2 : ∫⁻ y, Set.indicator (Set.Ioc (lo + c) (hi + c)) 1 (∑ i : ι, y i) ∂cubeMeas ι =
      ∫⁻ y, Set.indicator (Set.Ioc (lo + c) (hi + c)) 1 (∑ i : Fin (Fintype.card ι), y i)
        ∂cubeMeas (Fin (Fintype.card ι)) := by
    rw [← hmp_e.lintegral_comp hmeas_fin]
    congr 1; ext y
    congr 1
    have happly : ∀ i : ι, em y (e i) = y i := by
      intro i; simp [em, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    calc ∑ i : ι, y i = ∑ i : ι, em y (e i) := Finset.sum_congr rfl fun i _ => (happly i).symm
      _ = ∑ j : Fin (Fintype.card ι), em y j := Equiv.sum_comp e (fun j => em y j)
  rw [heq2]
  have hbound := unif_sum_Ioc_le (Fintype.card ι) hne (lo + c) (hi + c) (by linarith)
  simpa [add_sub_add_right_eq_sub] using hbound

/- Section 3: Joint triangle bound for a triple (S, T, U) -/

private lemma layer_cake_sub (h t : ℝ) :
    ENNReal.ofReal (if 0 < t ∧ t < h then h - t else 0) =
      ∫⁻ r in Set.Ioo (0 : ℝ) h, Set.indicator (Set.Ioc (0 : ℝ) r) (1 : ℝ → ℝ≥0∞) t := by
  by_cases ht : 0 < t ∧ t < h
  · simp only [ht, and_self, ↓reduceIte]
    have hset : ∀ r : ℝ, Set.indicator (Set.Ioc (0 : ℝ) r) (1 : ℝ → ℝ≥0∞) t =
        Set.indicator (Set.Ici t) (fun _ => (1 : ℝ≥0∞)) r := by
      intro r
      by_cases hr : t ≤ r
      · simp [Set.indicator, Set.mem_Ioc, Set.mem_Ici, ht.1, hr]
      · simp [Set.indicator, Set.mem_Ioc, Set.mem_Ici, hr]
    simp_rw [hset]
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hinter : Set.Ici t ∩ Set.Ioo (0 : ℝ) h = Set.Ico t h := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_Ico]
      constructor
      · intro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · intro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le ht.1 h1, h2⟩
    rw [hinter, setLIntegral_const, one_mul, Real.volume_Ico]
  · simp only [ht, ↓reduceIte, ENNReal.ofReal_zero]
    symm
    have hzero : ∀ᵐ r ∂(volume.restrict (Set.Ioo (0 : ℝ) h)),
        Set.indicator (Set.Ioc (0 : ℝ) r) (1 : ℝ → ℝ≥0∞) t = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun r hr => ?_
      apply Set.indicator_of_notMem
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le]
      by_cases h1 : 0 < t
      · right
        have h2 : h ≤ t := le_of_not_gt fun hlt => ht ⟨h1, hlt⟩
        exact lt_of_lt_of_le hr.2 h2
      · left; exact le_of_not_gt h1
    rw [lintegral_congr_ae hzero, lintegral_zero]

private lemma lintegral_Ioo_id (h : ℝ) (hh : 0 ≤ h) :
    ∫⁻ r in Set.Ioo (0 : ℝ) h, ENNReal.ofReal r = ENNReal.ofReal (h ^ 2 / 2) := by
  have hint : IntegrableOn (fun r : ℝ => r) (Set.Ioo 0 h) :=
    (continuousOn_id.integrableOn_Icc (a := (0 : ℝ)) (b := h)).mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hh]
    have hval : ∫ r in (0 : ℝ)..h, r = h ^ 2 / 2 := by
      simp [integral_id]
    rw [hval]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact le_of_lt hr.1

private lemma triple_event_lintegral_le {k j : ℕ}
    (S T U : Finset (Fin k))
    (hS : S.card = j) (hT : T.card = j) (hU : U.card = j)
    (hST : Disjoint S T) (hUS : U ≠ S) (hUT : U ≠ T)
    (h : ℝ) (hh : 0 ≤ h) :
    let l : ℕ := (T \ U).card + (S ∩ U).card
    let m : ℕ := (T ∩ U).card + (S \ U).card
    ∫⁻ x, Set.indicator
        {x : Sample k | subsetSum x S < subsetSum x U ∧ subsetSum x U < subsetSum x T ∧
          subsetSum x T - subsetSum x S ≤ h}
        (1 : Sample k → ℝ≥0∞) x ∂cubeMeas (Fin k) ≤
      ENNReal.ofReal ((2 / Real.sqrt ((l : ℝ) * (m : ℝ))) * h ^ 2) := by
  intro l m
  let I1 : Finset (Fin k) := (T \ U) ∪ (S ∩ U)
  let I2 : Finset (Fin k) := (T ∩ U) ∪ (S \ U)
  have hI1_disj_parts : Disjoint (T \ U) (S ∩ U) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact Finset.disjoint_left.mp hST (Finset.mem_inter.mp hi2).1 (Finset.mem_sdiff.mp hi1).1
  have hI2_disj_parts : Disjoint (T ∩ U) (S \ U) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact Finset.disjoint_left.mp hST (Finset.mem_sdiff.mp hi2).1 (Finset.mem_inter.mp hi1).1
  have hI1_card : I1.card = l := Finset.card_union_of_disjoint hI1_disj_parts
  have hI2_card : I2.card = m := Finset.card_union_of_disjoint hI2_disj_parts
  have hI1_I2_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [I1, I2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hi1 hi2
    rcases hi1 with ⟨hiT, hiU⟩ | ⟨hiS, hiU⟩
    · rcases hi2 with ⟨_, hiU'⟩ | ⟨hiS, _⟩
      · exact hiU hiU'
      · exact Finset.disjoint_left.mp hST hiS hiT
    · rcases hi2 with ⟨hiT, _⟩ | ⟨_, hiU'⟩
      · exact Finset.disjoint_left.mp hST hiS hiT
      · exact hiU' hiU
  have hI1_union_I2 : I1 ∪ I2 = S ∪ T := by
    ext i
    simp only [I1, I2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hl_pos : 1 ≤ l := by
    have hTsub : ¬ (T ⊆ U) := fun hsub => hUT (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hne : (T \ U).Nonempty := Finset.sdiff_nonempty.mpr hTsub
    have := Finset.card_pos.mpr hne
    omega
  have hm_pos : 1 ≤ m := by
    have hSsub : ¬ (S ⊆ U) := fun hsub => hUS (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hne : (S \ U).Nonempty := Finset.sdiff_nonempty.mpr hSsub
    have := Finset.card_pos.mpr hne
    omega
  -- Split Fin k into (i ∈ I1) and (i ∉ I1), then split (i ∉ I1) into (i ∈ I2) and (i ∉ I2).
  let p1 : Fin k → Prop := fun i => i ∈ I1
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => ℝ) p1
  have hmp1 : MeasurePreserving e1 (cubeMeas (Fin k))
      ((cubeMeas {i : Fin k // p1 i}).prod (cubeMeas {i : Fin k // ¬ p1 i})) := by
    unfold cubeMeas
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin k => unitMeas) p1
  let p2 : {i : Fin k // ¬ p1 i} → Prop := fun i => i.val ∈ I2
  let e2 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {i : Fin k // ¬ p1 i} => ℝ) p2
  have hmp2 : MeasurePreserving e2 (cubeMeas {i : Fin k // ¬ p1 i})
      ((cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i}).prod
       (cubeMeas {i : {i : Fin k // ¬ p1 i} // ¬ p2 i})) := by
    unfold cubeMeas
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : {i : Fin k // ¬ p1 i} => unitMeas) p2
  let σ1 : {i : Fin k // p1 i} → Bool := fun i => decide (i.val ∈ T)
  let σ2 : {i : {i : Fin k // ¬ p1 i} // p2 i} → Bool := fun i => decide (i.val.val ∈ T)
  let Afun : ({i : Fin k // p1 i} → ℝ) → ℝ := fun x1 =>
    ∑ i, if σ1 i then x1 i else -x1 i
  let Bfun : ({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) → ℝ := fun x2 =>
    ∑ i, if σ2 i then x2 i else -x2 i
  let Cfun : ({i : {i : Fin k // ¬ p1 i} // ¬ p2 i} → ℝ) → ℝ := fun x3 =>
    ∑ i, if i.val.val ∈ U then x3 i else 0
  have hdecomp : ∀ x : Sample k,
      let x1 := (e1 x).1
      let x2 := (e2 (e1 x).2).1
      let x3 := (e2 (e1 x).2).2
      subsetSum x T - subsetSum x S = Afun x1 + Bfun x2 ∧
      subsetSum x U - subsetSum x S = Bfun x2 + Cfun x3 := by
    intro x
    let x1 := (e1 x).1
    let x2 := (e2 (e1 x).2).1
    let x3 := (e2 (e1 x).2).2
    have hx1 : ∀ i : {i : Fin k // p1 i}, x1 i = x i.val := fun _ => rfl
    have hx2 : ∀ i : {i : {i : Fin k // ¬ p1 i} // p2 i}, x2 i = x i.val.val := fun _ => rfl
    have hx3 : ∀ i : {i : {i : Fin k // ¬ p1 i} // ¬ p2 i}, x3 i = x i.val.val := fun _ => rfl
    have hA : Afun x1 = ∑ i : Fin k, if i ∈ T \ U then x i else if i ∈ S ∩ U then -x i else 0 := by
      simp only [Afun, σ1, hx1]
      let emb : {i : Fin k // p1 i} ↪ Fin k := ⟨fun i => i.val, fun _ _ h => Subtype.ext h⟩
      have hmap : Finset.univ.map emb = I1 := by
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
        constructor
        · rintro ⟨⟨a, ha⟩, rfl⟩; exact ha
        · intro hi; exact ⟨⟨i, hi⟩, rfl⟩
      have hsub : (∑ i : {i : Fin k // p1 i}, if decide (i.val ∈ T) = true then x i.val else -x i.val) =
          ∑ i ∈ Finset.univ.map emb, if decide (i ∈ T) = true then x i else -x i := by
        rw [Finset.sum_map]; rfl
      rw [hsub, hmap]
      have hcongrA : ∑ i ∈ I1, (if decide (i ∈ T) = true then x i else -x i) =
          ∑ i ∈ I1, if i ∈ T \ U then x i else if i ∈ S ∩ U then -x i else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_cases : (i ∈ T ∧ i ∉ U) ∨ (i ∈ S ∧ i ∈ U) := by
          simpa [I1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] using hi
        rcases hi_cases with ⟨hiT, hiU⟩ | ⟨hiS, hiU⟩
        · simp [hiT, hiU]
        · have hiT : i ∉ T := Finset.disjoint_left.mp hST hiS
          simp [hiT, hiS, hiU]
      rw [hcongrA]
      refine Finset.sum_subset (Finset.subset_univ I1) fun i _ hi => ?_
      have h1 : i ∉ T \ U := fun h => hi (Finset.mem_union_left _ h)
      have h2 : i ∉ S ∩ U := fun h => hi (Finset.mem_union_right _ h)
      simp [h1, h2]
    have hB : Bfun x2 = ∑ i : Fin k, if i ∈ T ∩ U then x i else if i ∈ S \ U then -x i else 0 := by
      simp only [Bfun, σ2, hx2]
      let emb : {i : {i : Fin k // ¬ p1 i} // p2 i} ↪ Fin k :=
        ⟨fun i => i.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
      have hmap : Finset.univ.map emb = I2 := by
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
        constructor
        · rintro ⟨⟨⟨a, _⟩, ha2⟩, rfl⟩; exact ha2
        · intro hi2
          have hi1 : ¬ p1 i := fun hi1 => Finset.disjoint_left.mp hI1_I2_disj hi1 hi2
          exact ⟨⟨⟨i, hi1⟩, hi2⟩, rfl⟩
      have hsub : (∑ i : {i : {i : Fin k // ¬ p1 i} // p2 i},
            if decide (i.val.val ∈ T) = true then x i.val.val else -x i.val.val) =
          ∑ i ∈ Finset.univ.map emb, if decide (i ∈ T) = true then x i else -x i := by
        rw [Finset.sum_map]; rfl
      rw [hsub, hmap]
      have hcongrB : ∑ i ∈ I2, (if decide (i ∈ T) = true then x i else -x i) =
          ∑ i ∈ I2, if i ∈ T ∩ U then x i else if i ∈ S \ U then -x i else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_cases : (i ∈ T ∧ i ∈ U) ∨ (i ∈ S ∧ i ∉ U) := by
          simpa [I2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] using hi
        rcases hi_cases with ⟨hiT, hiU⟩ | ⟨hiS, hiU⟩
        · simp [hiT, hiU]
        · have hiT : i ∉ T := Finset.disjoint_left.mp hST hiS
          simp [hiT, hiS, hiU]
      rw [hcongrB]
      refine Finset.sum_subset (Finset.subset_univ I2) fun i _ hi => ?_
      have h1 : i ∉ T ∩ U := fun h => hi (Finset.mem_union_left _ h)
      have h2 : i ∉ S \ U := fun h => hi (Finset.mem_union_right _ h)
      simp [h1, h2]
    have hC : Cfun x3 = ∑ i : Fin k, if i ∈ U \ (S ∪ T) then x i else 0 := by
      simp only [Cfun, hx3]
      let emb : {i : {i : Fin k // ¬ p1 i} // ¬ p2 i} ↪ Fin k :=
        ⟨fun i => i.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
      have hmap : Finset.univ.map emb = (S ∪ T)ᶜ := by
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Finset.mem_compl]
        constructor
        · rintro ⟨⟨⟨a, ha1⟩, ha2⟩, rfl⟩
          rw [← hI1_union_I2, Finset.mem_union]
          exact not_or.mpr ⟨ha1, ha2⟩
        · intro hnot
          rw [← hI1_union_I2, Finset.mem_union, not_or] at hnot
          exact ⟨⟨⟨i, hnot.1⟩, hnot.2⟩, rfl⟩
      have hsub : (∑ i : {i : {i : Fin k // ¬ p1 i} // ¬ p2 i},
            if i.val.val ∈ U then x i.val.val else 0) =
          ∑ i ∈ Finset.univ.map emb, if i ∈ U then x i else 0 := by
        rw [Finset.sum_map]; rfl
      rw [hsub, hmap]
      have hcongrC : ∑ i ∈ (S ∪ T)ᶜ, (if i ∈ U then x i else 0) =
          ∑ i ∈ (S ∪ T)ᶜ, if i ∈ U \ (S ∪ T) then x i else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnot : i ∉ S ∪ T := Finset.mem_compl.mp hi
        by_cases hiU : i ∈ U <;> simp [hiU, hnot]
      rw [hcongrC]
      refine Finset.sum_subset (Finset.subset_univ (S ∪ T)ᶜ) fun i _ hi => ?_
      have hmem : i ∈ S ∪ T := by
        by_contra hnot
        exact hi (Finset.mem_compl.mpr hnot)
      simp [hmem]
    constructor
    · rw [hA, hB, ← Finset.sum_add_distrib]
      unfold subsetSum
      have hT_eq : ∑ i ∈ T, x i = ∑ i : Fin k, if i ∈ T then x i else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      have hS_eq : ∑ i ∈ S, x i = ∑ i : Fin k, if i ∈ S then x i else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [hT_eq, hS_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> by_cases hiU : i ∈ U
      · exact (Finset.disjoint_left.mp hST hiS hiT).elim
      · exact (Finset.disjoint_left.mp hST hiS hiT).elim
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
    · rw [hB, hC, ← Finset.sum_add_distrib]
      unfold subsetSum
      have hU_eq : ∑ i ∈ U, x i = ∑ i : Fin k, if i ∈ U then x i else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      have hS_eq : ∑ i ∈ S, x i = ∑ i : Fin k, if i ∈ S then x i else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [hU_eq, hS_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> by_cases hiU : i ∈ U
      · exact (Finset.disjoint_left.mp hST hiS hiT).elim
      · exact (Finset.disjoint_left.mp hST hiS hiT).elim
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
      · simp [hiS, hiT, hiU]
  -- Rewrite the event via e1 and e2
  have hmeasA : Measurable Afun :=
    Finset.measurable_sum _ fun i _ => by
      cases σ1 i
      · exact (measurable_pi_apply i).neg
      · exact measurable_pi_apply i
  have hmeasB : Measurable Bfun :=
    Finset.measurable_sum _ fun i _ => by
      cases σ2 i
      · exact (measurable_pi_apply i).neg
      · exact measurable_pi_apply i
  have hmeasC : Measurable Cfun :=
    Finset.measurable_sum _ fun i _ => by
      by_cases hi : i.val.val ∈ U
      · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
      · simp only [hi, ↓reduceIte]; exact measurable_const
  let E_triple : Set (({i : Fin k // p1 i} → ℝ) ×
      (({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) ×
       ({i : {i : Fin k // ¬ p1 i} // ¬ p2 i} → ℝ))) :=
    {q | 0 < Bfun q.2.1 + Cfun q.2.2 ∧ Cfun q.2.2 < Afun q.1 ∧ Afun q.1 + Bfun q.2.1 ≤ h}
  have hmeasE : MeasurableSet E_triple := by
    have h1 : MeasurableSet {q : ({i : Fin k // p1 i} → ℝ) ×
        (({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) ×
         ({i : {i : Fin k // ¬ p1 i} // ¬ p2 i} → ℝ)) |
        0 < Bfun q.2.1 + Cfun q.2.2} :=
      measurableSet_lt measurable_const ((hmeasB.comp (measurable_fst.comp measurable_snd)).add
        (hmeasC.comp (measurable_snd.comp measurable_snd)))
    have h2 : MeasurableSet {q : ({i : Fin k // p1 i} → ℝ) ×
        (({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) ×
         ({i : {i : Fin k // ¬ p1 i} // ¬ p2 i} → ℝ)) |
        Cfun q.2.2 < Afun q.1} :=
      measurableSet_lt (hmeasC.comp (measurable_snd.comp measurable_snd))
        (hmeasA.comp measurable_fst)
    have h3 : MeasurableSet {q : ({i : Fin k // p1 i} → ℝ) ×
        (({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) ×
         ({i : {i : Fin k // ¬ p1 i} // ¬ p2 i} → ℝ)) |
        Afun q.1 + Bfun q.2.1 ≤ h} :=
      measurableSet_le ((hmeasA.comp measurable_fst).add
        (hmeasB.comp (measurable_fst.comp measurable_snd))) measurable_const
    exact h1.inter (h2.inter h3)
  have : SFinite (cubeMeas {i : Fin k // p1 i}) := cubeMeas_sFinite _
  have : SFinite (cubeMeas {i : Fin k // ¬ p1 i}) := cubeMeas_sFinite _
  have : SFinite (cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i}) := cubeMeas_sFinite _
  have : SFinite (cubeMeas {i : {i : Fin k // ¬ p1 i} // ¬ p2 i}) := cubeMeas_sFinite _
  have : SFinite ((cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i}).prod
      (cubeMeas {i : {i : Fin k // ¬ p1 i} // ¬ p2 i})) := inferInstance
  let e12 := e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e2)
  have hmp12 : MeasurePreserving e12 (cubeMeas (Fin k))
      ((cubeMeas {i : Fin k // p1 i}).prod
        ((cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i}).prod
         (cubeMeas {i : {i : Fin k // ¬ p1 i} // ¬ p2 i}))) :=
    (MeasurePreserving.prod (MeasurePreserving.id _) hmp2).comp hmp1
  have hind_eq : ∀ x : Sample k,
      Set.indicator
        {x : Sample k | subsetSum x S < subsetSum x U ∧ subsetSum x U < subsetSum x T ∧
          subsetSum x T - subsetSum x S ≤ h}
        (1 : Sample k → ℝ≥0∞) x =
      Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) (e12 x) := by
    intro x
    obtain ⟨hTS, hUS'⟩ := hdecomp x
    have he12_val : e12 x = ((e1 x).1, ((e2 (e1 x).2).1, (e2 (e1 x).2).2)) := rfl
    have hiff : (subsetSum x S < subsetSum x U ∧ subsetSum x U < subsetSum x T ∧
        subsetSum x T - subsetSum x S ≤ h) ↔ e12 x ∈ E_triple := by
      rw [he12_val]
      simp only [E_triple, Set.mem_ofPred_eq]
      constructor
      · intro ⟨h1, h2, h3⟩
        exact ⟨by linarith, by linarith, by linarith⟩
      · intro ⟨h1, h2, h3⟩
        exact ⟨by linarith, by linarith, by linarith⟩
    by_cases hx : e12 x ∈ E_triple
    · have hx' : x ∈ {x : Sample k | subsetSum x S < subsetSum x U ∧
          subsetSum x U < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h} := hiff.mpr hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]; rfl
    · have hx' : x ∉ {x : Sample k | subsetSum x S < subsetSum x U ∧
          subsetSum x U < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h} := mt hiff.mp hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  have hLHS_eq : ∫⁻ x, Set.indicator
        {x : Sample k | subsetSum x S < subsetSum x U ∧ subsetSum x U < subsetSum x T ∧
          subsetSum x T - subsetSum x S ≤ h}
        (1 : Sample k → ℝ≥0∞) x ∂cubeMeas (Fin k) =
      ∫⁻ x3, ∫⁻ x2, ∫⁻ x1, Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) (x1, (x2, x3))
        ∂cubeMeas {i : Fin k // p1 i}
        ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i}
        ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // ¬ p2 i} := by
    have h1 : ∫⁻ x, Set.indicator
          {x : Sample k | subsetSum x S < subsetSum x U ∧ subsetSum x U < subsetSum x T ∧
            subsetSum x T - subsetSum x S ≤ h}
          (1 : Sample k → ℝ≥0∞) x ∂cubeMeas (Fin k) =
        ∫⁻ q, Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) q
          ∂((cubeMeas {i : Fin k // p1 i}).prod
            ((cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i}).prod
             (cubeMeas {i : {i : Fin k // ¬ p1 i} // ¬ p2 i}))) := by
      rw [← hmp12.lintegral_comp (measurable_const.indicator hmeasE)]
      congr 1; ext x; exact hind_eq x
    rw [h1, lintegral_prod_symm _ (measurable_const.indicator hmeasE).aemeasurable]
    have hmeas_inner : Measurable (fun p :
        ({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) ×
        ({i : {i : Fin k // ¬ p1 i} // ¬ p2 i} → ℝ) =>
        ∫⁻ x1, Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) (x1, p) ∂cubeMeas {i : Fin k // p1 i}) :=
      (measurable_const.indicator hmeasE).lintegral_prod_left'
    rw [lintegral_prod_symm _ hmeas_inner.aemeasurable]
  rw [hLHS_eq]
  have hcard1 : Fintype.card {i : Fin k // p1 i} = l := by
    rw [Fintype.card_subtype]
    simpa [p1] using hI1_card
  have hcard2 : Fintype.card {i : {i : Fin k // ¬ p1 i} // p2 i} = m := by
    rw [Fintype.card_subtype]
    let emb : {i : {i : Fin k // ¬ p1 i} // p2 i} ↪ Fin k :=
      ⟨fun i => i.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
    have hmap : Finset.univ.map emb = I2 := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
      constructor
      · rintro ⟨⟨⟨a, _⟩, ha2⟩, rfl⟩; exact ha2
      · intro hi2
        have hi1 : ¬ p1 i := fun hi1 => Finset.disjoint_left.mp hI1_I2_disj hi1 hi2
        exact ⟨⟨⟨i, hi1⟩, hi2⟩, rfl⟩
    have := congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_univ, Fintype.card_subtype] at this
    exact this.trans hI2_card
  have hcard1_pos : 1 ≤ Fintype.card {i : Fin k // p1 i} := by omega
  have hcard2_pos : 1 ≤ Fintype.card {i : {i : Fin k // ¬ p1 i} // p2 i} := by omega
  -- Bound the inner integral for each fixed x3
  have hinner_x3 : ∀ x3 : {i : {i : Fin k // ¬ p1 i} // ¬ p2 i} → ℝ,
      ∫⁻ x2, ∫⁻ x1, Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) (x1, (x2, x3))
        ∂cubeMeas {i : Fin k // p1 i}
        ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i} ≤
      ENNReal.ofReal ((2 / Real.sqrt ((l : ℝ) * (m : ℝ))) * h ^ 2) := by
    intro x3
    set c := Cfun x3
    have hstep1 : ∀ x2 : {i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ,
        ∫⁻ x1, Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) (x1, (x2, x3))
          ∂cubeMeas {i : Fin k // p1 i} ≤
        ENNReal.ofReal (2 / Real.sqrt (l : ℝ)) *
          ENNReal.ofReal (if 0 < Bfun x2 + c ∧ Bfun x2 + c < h then h - (Bfun x2 + c) else 0) := by
      intro x2
      by_cases hb : 0 < Bfun x2 + c ∧ Bfun x2 + c < h
      · simp only [hb, and_self, ↓reduceIte]
        have hle_c : c ≤ h - Bfun x2 := by linarith [hb.2]
        have hind_x1 : ∀ x1, Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) (x1, (x2, x3)) =
            Set.indicator (Set.Ioc c (h - Bfun x2)) 1 (Afun x1) := by
          intro x1
          have hiff : (x1, (x2, x3)) ∈ E_triple ↔ Afun x1 ∈ Set.Ioc c (h - Bfun x2) := by
            simp only [E_triple, Set.mem_ofPred_eq, Set.mem_Ioc, c]
            constructor
            · intro ⟨_, h2, h3⟩; exact ⟨h2, by linarith⟩
            · intro ⟨h2, h3⟩; exact ⟨hb.1, h2, by linarith⟩
          by_cases hx1 : Afun x1 ∈ Set.Ioc c (h - Bfun x2)
          · rw [Set.indicator_of_mem (hiff.mpr hx1), Set.indicator_of_mem hx1]; rfl
          · rw [Set.indicator_of_notMem (mt hiff.mp hx1), Set.indicator_of_notMem hx1]
        simp_rw [hind_x1]
        have hbnd := signed_sum_Ioc_le hcard1_pos σ1 c (h - Bfun x2) hle_c
        rw [hcard1] at hbnd
        refine hbnd.trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · simp only [hb, ↓reduceIte, ENNReal.ofReal_zero, mul_zero]
        have hzero : ∀ x1, Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) (x1, (x2, x3)) = 0 := by
          intro x1
          apply Set.indicator_of_notMem
          simp only [E_triple, Set.mem_ofPred_eq]
          intro ⟨h1, h2, h3⟩
          exact hb ⟨h1, by linarith⟩
        simp_rw [hzero]
        simp
    calc ∫⁻ x2, ∫⁻ x1, Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) (x1, (x2, x3))
          ∂cubeMeas {i : Fin k // p1 i}
          ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i}
        ≤ ∫⁻ x2, ENNReal.ofReal (2 / Real.sqrt (l : ℝ)) *
            ENNReal.ofReal (if 0 < Bfun x2 + c ∧ Bfun x2 + c < h then h - (Bfun x2 + c) else 0)
            ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i} := lintegral_mono hstep1
      _ = ENNReal.ofReal (2 / Real.sqrt (l : ℝ)) *
            ∫⁻ x2, (∫⁻ r in Set.Ioo (0 : ℝ) h,
              Set.indicator (Set.Ioc (0 : ℝ) r) (1 : ℝ → ℝ≥0∞) (Bfun x2 + c))
            ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i} := by
          rw [lintegral_const_mul']
          · congr 1; congr 1; ext x2
            exact layer_cake_sub h (Bfun x2 + c)
          · exact ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (2 / Real.sqrt (l : ℝ)) *
            ∫⁻ r in Set.Ioo (0 : ℝ) h,
              (∫⁻ x2, Set.indicator (Set.Ioc (-c) (r - c)) (1 : ℝ → ℝ≥0∞) (Bfun x2)
                ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i}) := by
          congr 1
          have hmeas_rx : Measurable (fun p :
              ({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) × ℝ =>
              Set.indicator (Set.Ioc (0 : ℝ) p.2) (1 : ℝ → ℝ≥0∞) (Bfun p.1 + c)) := by
            have hset : MeasurableSet {p : ({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) × ℝ |
                0 < Bfun p.1 + c ∧ Bfun p.1 + c ≤ p.2} :=
              (measurableSet_lt measurable_const ((hmeasB.comp measurable_fst).add measurable_const)).inter
                (measurableSet_le ((hmeasB.comp measurable_fst).add measurable_const) measurable_snd)
            have heq : (fun p : ({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) × ℝ =>
                Set.indicator (Set.Ioc (0 : ℝ) p.2) (1 : ℝ → ℝ≥0∞) (Bfun p.1 + c)) =
                Set.indicator {p | 0 < Bfun p.1 + c ∧ Bfun p.1 + c ≤ p.2} (fun _ => (1 : ℝ≥0∞)) := by
              ext p
              by_cases hp : 0 < Bfun p.1 + c ∧ Bfun p.1 + c ≤ p.2
              · have hp_ioc : Bfun p.1 + c ∈ Set.Ioc (0 : ℝ) p.2 := hp
                have hp' : p ∈ {p : ({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) × ℝ |
                    0 < Bfun p.1 + c ∧ Bfun p.1 + c ≤ p.2} := hp
                rw [Set.indicator_of_mem hp_ioc, Set.indicator_of_mem hp']; rfl
              · have hp_ioc : Bfun p.1 + c ∉ Set.Ioc (0 : ℝ) p.2 := hp
                have hp' : p ∉ {p : ({i : {i : Fin k // ¬ p1 i} // p2 i} → ℝ) × ℝ |
                    0 < Bfun p.1 + c ∧ Bfun p.1 + c ≤ p.2} := hp
                rw [Set.indicator_of_notMem hp_ioc, Set.indicator_of_notMem hp']
            rw [heq]
            exact measurable_const.indicator hset
          rw [lintegral_lintegral_swap hmeas_rx.aemeasurable]
          congr 1; ext r; congr 1; ext x2
          have hiff : Bfun x2 + c ∈ Set.Ioc (0 : ℝ) r ↔ Bfun x2 ∈ Set.Ioc (-c) (r - c) := by
            simp only [Set.mem_Ioc]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          by_cases hmem : Bfun x2 ∈ Set.Ioc (-c) (r - c)
          · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]; rfl
          · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
      _ ≤ ENNReal.ofReal (2 / Real.sqrt (l : ℝ)) *
            ∫⁻ r in Set.Ioo (0 : ℝ) h, ENNReal.ofReal ((2 / Real.sqrt (m : ℝ)) * r) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun r hr => ?_)
          have hbnd := signed_sum_Ioc_le hcard2_pos σ2 (-c) (r - c) (by linarith [hr.1])
          rw [hcard2] at hbnd
          simpa [sub_neg_eq_add, sub_add_cancel] using hbnd
      _ = ENNReal.ofReal ((2 / Real.sqrt ((l : ℝ) * (m : ℝ))) * h ^ 2) := by
          have hpull : ∫⁻ r in Set.Ioo (0 : ℝ) h, ENNReal.ofReal ((2 / Real.sqrt (m : ℝ)) * r) =
              ENNReal.ofReal (2 / Real.sqrt (m : ℝ)) * ∫⁻ r in Set.Ioo (0 : ℝ) h, ENNReal.ofReal r := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; ext r
            rw [ENNReal.ofReal_mul (by positivity)]
          rw [hpull, lintegral_Ioo_id h hh, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.sqrt_mul (by positivity)]
          ring
  calc ∫⁻ x3, ∫⁻ x2, ∫⁻ x1, Set.indicator E_triple (fun _ => (1 : ℝ≥0∞)) (x1, (x2, x3))
        ∂cubeMeas {i : Fin k // p1 i}
        ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // p2 i}
        ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // ¬ p2 i}
      ≤ ∫⁻ _, ENNReal.ofReal ((2 / Real.sqrt ((l : ℝ) * (m : ℝ))) * h ^ 2)
        ∂cubeMeas {i : {i : Fin k // ¬ p1 i} // ¬ p2 i} := lintegral_mono hinner_x3
    _ = ENNReal.ofReal ((2 / Real.sqrt ((l : ℝ) * (m : ℝ))) * h ^ 2) := by
        simp

/- Section 4: Overlap second moment and final assembly -/

private lemma card_powersetCard_mem {k j : ℕ} (hj : 1 ≤ j) (i : Fin k) :
    ((Finset.univ : Finset (Fin k)).powersetCard j |>.filter fun U => i ∈ U).card =
      (k - 1).choose (j - 1) := by
  let S := (Finset.univ : Finset (Fin k)).erase i
  have hbij : ((Finset.univ : Finset (Fin k)).powersetCard j |>.filter fun U => i ∈ U).card =
      (S.powersetCard (j - 1)).card := by
    refine Finset.card_bij (fun U _ => U.erase i) ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [S, Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hU.2, hU.1]
    · intro U1 hU1 U2 hU2 heq
      have h1 : i ∈ U1 := (Finset.mem_filter.mp hU1).2
      have h2 : i ∈ U2 := (Finset.mem_filter.mp hU2).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro V hV
      rw [Finset.mem_powersetCard] at hV
      refine ⟨insert i V, ?_, ?_⟩
      · have hiV : i ∉ V := fun hi => (Finset.mem_erase.mp (hV.1 hi)).1 rfl
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert, true_or, and_true]
        rw [Finset.card_insert_of_notMem hiV, hV.2]
        omega
      · have hiV : i ∉ V := fun hi => (Finset.mem_erase.mp (hV.1 hi)).1 rfl
        exact Finset.erase_insert hiV
  rw [hbij, Finset.card_powersetCard]
  have hScard : S.card = k - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [hScard]

private lemma card_powersetCard_mem_two {k j : ℕ} (hj : 2 ≤ j) (i r : Fin k) (hir : i ≠ r) :
    ((Finset.univ : Finset (Fin k)).powersetCard j |>.filter fun U => i ∈ U ∧ r ∈ U).card =
      (k - 2).choose (j - 2) := by
  let S := ((Finset.univ : Finset (Fin k)).erase i).erase r
  have hbij : ((Finset.univ : Finset (Fin k)).powersetCard j |>.filter fun U => i ∈ U ∧ r ∈ U).card =
      (S.powersetCard (j - 2)).card := by
    refine Finset.card_bij (fun U _ => (U.erase i).erase r) ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [S, Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, hx.2.1, Finset.mem_univ x⟩
      · have hr : r ∈ U.erase i := Finset.mem_erase.mpr ⟨hir.symm, hU.2.2⟩
        rw [Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hU.2.1, hU.1]
        omega
    · intro U1 hU1 U2 hU2 heq
      have h1 := (Finset.mem_filter.mp hU1).2
      have h2 := (Finset.mem_filter.mp hU2).2
      have hr1 : r ∈ U1.erase i := Finset.mem_erase.mpr ⟨hir.symm, h1.2⟩
      have hr2 : r ∈ U2.erase i := Finset.mem_erase.mpr ⟨hir.symm, h2.2⟩
      have heq1 : U1.erase i = U2.erase i := by
        rw [← Finset.insert_erase hr1, ← Finset.insert_erase hr2, heq]
      rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, heq1]
    · intro V hV
      rw [Finset.mem_powersetCard] at hV
      have hiV : i ∉ V := fun hi =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hV.1 hi)).2).1 rfl
      have hrV : r ∉ V := fun hr => (Finset.mem_erase.mp (hV.1 hr)).1 rfl
      refine ⟨insert i (insert r V), ?_, ?_⟩
      · have hiV' : i ∉ insert r V := by simp [hir, hiV]
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert, true_or, or_true, and_self, and_true]
        rw [Finset.card_insert_of_notMem hiV', Finset.card_insert_of_notMem hrV, hV.2]
        omega
      · have hiV' : i ∉ insert r V := by simp [hir, hiV]
        rw [Finset.erase_insert hiV', Finset.erase_insert hrV]
  rw [hbij, Finset.card_powersetCard]
  have hScard : S.card = k - 2 := by
    have hr : r ∈ (Finset.univ : Finset (Fin k)).erase i :=
      Finset.mem_erase.mpr ⟨hir.symm, Finset.mem_univ r⟩
    rw [Finset.card_erase_of_mem hr, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hScard]

private lemma sum_overlap_diff_sq_le {k j : ℕ} (hj : 2 ≤ j) (hjk : 2 * j ≤ k)
    (S T : Finset (Fin k)) (hS : S.card = j) (hT : T.card = j) (hST : Disjoint S T) :
    ∑ U ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
        (((S ∩ U).card : ℝ) - ((T ∩ U).card : ℝ)) ^ 2 ≤
      (j : ℝ) * (k.choose j : ℝ) := by
  let sets := (Finset.univ : Finset (Fin k)).powersetCard j
  let c : Fin k → ℝ := fun i => if i ∈ S then 1 else if i ∈ T then -1 else 0
  have hrepr : ∀ U : Finset (Fin k),
      ((S ∩ U).card : ℝ) - ((T ∩ U).card : ℝ) = ∑ i : Fin k, if i ∈ U then c i else 0 := by
    intro U
    have h1 : ((S ∩ U).card : ℝ) = ∑ i : Fin k, if i ∈ U ∧ i ∈ S then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      congr 2; ext i; simp [and_comm]
    have h2 : ((T ∩ U).card : ℝ) = ∑ i : Fin k, if i ∈ U ∧ i ∈ T then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      congr 2; ext i; simp [and_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hiU : i ∈ U <;> by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
    · exact (Finset.disjoint_left.mp hST hiS hiT).elim
    · simp [c, hiU, hiS, hiT]
    · simp [c, hiU, hiS, hiT]
    · simp [c, hiU, hiS, hiT]
    · exact (Finset.disjoint_left.mp hST hiS hiT).elim
    · simp [c, hiU, hiS, hiT]
    · simp [c, hiU, hiS, hiT]
    · simp [c, hiU, hiS, hiT]
  have hsum_c : ∑ i : Fin k, c i = 0 := by
    have hS' : ∑ i : Fin k, (if i ∈ S then (1 : ℝ) else 0) = (j : ℝ) := by
      simp [hS]
    have hT' : ∑ i : Fin k, (if i ∈ T then (1 : ℝ) else 0) = (j : ℝ) := by
      simp [hT]
    have hsplit : ∑ i : Fin k, c i =
        (∑ i : Fin k, if i ∈ S then (1 : ℝ) else 0) -
        (∑ i : Fin k, if i ∈ T then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
      · exact (Finset.disjoint_left.mp hST hiS hiT).elim
      · simp [c, hiS, hiT]
      · simp [c, hiS, hiT]
      · simp [c, hiS, hiT]
    rw [hsplit, hS', hT', sub_self]
  have hsum_c2 : ∑ i : Fin k, c i ^ 2 = 2 * (j : ℝ) := by
    have hS' : ∑ i : Fin k, (if i ∈ S then (1 : ℝ) else 0) = (j : ℝ) := by
      simp [hS]
    have hT' : ∑ i : Fin k, (if i ∈ T then (1 : ℝ) else 0) = (j : ℝ) := by
      simp [hT]
    have hsplit : ∑ i : Fin k, c i ^ 2 =
        (∑ i : Fin k, if i ∈ S then (1 : ℝ) else 0) +
        (∑ i : Fin k, if i ∈ T then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
      · exact (Finset.disjoint_left.mp hST hiS hiT).elim
      · simp [c, hiS, hiT]
      · simp [c, hiS, hiT]
      · simp [c, hiS, hiT]
    rw [hsplit, hS', hT']; ring
  have hexpand : ∑ U ∈ sets, (((S ∩ U).card : ℝ) - ((T ∩ U).card : ℝ)) ^ 2 =
      2 * (j : ℝ) * ((k - 1).choose (j - 1) : ℝ) -
        2 * (j : ℝ) * ((k - 2).choose (j - 2) : ℝ) := by
    have hsq : ∀ U ∈ sets,
        (((S ∩ U).card : ℝ) - ((T ∩ U).card : ℝ)) ^ 2 =
        ∑ i : Fin k, ∑ r : Fin k, if i ∈ U ∧ r ∈ U then c i * c r else 0 := by
      intro U _
      rw [hrepr U, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hi : i ∈ U <;> by_cases hr : r ∈ U <;> simp [hi, hr]
    rw [Finset.sum_congr rfl hsq]
    rw [Finset.sum_comm]
    have hswap2 : ∑ i : Fin k, ∑ U ∈ sets, ∑ r : Fin k,
        (if i ∈ U ∧ r ∈ U then c i * c r else 0) =
        ∑ i : Fin k, ∑ r : Fin k, ∑ U ∈ sets,
        (if i ∈ U ∧ r ∈ U then c i * c r else 0) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap2]
    have heval : ∀ i r : Fin k,
        ∑ U ∈ sets, (if i ∈ U ∧ r ∈ U then c i * c r else 0) =
        if i = r then c i ^ 2 * ((k - 1).choose (j - 1) : ℝ)
        else c i * c r * ((k - 2).choose (j - 2) : ℝ) := by
      intro i r
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte, and_self, sq]
        congr 1
        exact_mod_cast card_powersetCard_mem (by omega) i
      · simp only [hir, ↓reduceIte]
        congr 1
        exact_mod_cast card_powersetCard_mem_two hj i r hir
    simp_rw [heval]
    have hsplit_diag : ∑ i : Fin k, ∑ r : Fin k,
        (if i = r then c i ^ 2 * ((k - 1).choose (j - 1) : ℝ)
          else c i * c r * ((k - 2).choose (j - 2) : ℝ)) =
        (∑ i : Fin k, c i ^ 2 * ((k - 1).choose (j - 1) : ℝ)) +
        (∑ i : Fin k, ∑ r : Fin k,
          if i = r then (0 : ℝ) else c i * c r * ((k - 2).choose (j - 2) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : c i ^ 2 * ((k - 1).choose (j - 1) : ℝ) =
          ∑ r : Fin k, if i = r then c i ^ 2 * ((k - 1).choose (j - 1) : ℝ) else 0 := by
        simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hir : i = r <;> simp [hir]
    rw [hsplit_diag]
    have hdiag : ∑ i : Fin k, c i ^ 2 * ((k - 1).choose (j - 1) : ℝ) =
        2 * (j : ℝ) * ((k - 1).choose (j - 1) : ℝ) := by
      rw [← Finset.sum_mul, hsum_c2]
    have hoff : ∑ i : Fin k, ∑ r : Fin k,
        (if i = r then (0 : ℝ) else c i * c r * ((k - 2).choose (j - 2) : ℝ)) =
        -(2 * (j : ℝ)) * ((k - 2).choose (j - 2) : ℝ) := by
      have hsub : ∀ i : Fin k,
          ∑ r : Fin k, (if i = r then (0 : ℝ) else c i * c r * ((k - 2).choose (j - 2) : ℝ)) =
          (∑ r : Fin k, c i * c r * ((k - 2).choose (j - 2) : ℝ)) -
            c i ^ 2 * ((k - 2).choose (j - 2) : ℝ) := by
        intro i
        have h1 : c i ^ 2 * ((k - 2).choose (j - 2) : ℝ) =
            ∑ r : Fin k, if i = r then c i * c r * ((k - 2).choose (j - 2) : ℝ) else 0 := by
          simp [sq]
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hir : i = r <;> simp [hir]
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib]
      have htot : ∑ i : Fin k, ∑ r : Fin k, c i * c r * ((k - 2).choose (j - 2) : ℝ) = 0 := by
        have : ∀ i : Fin k, ∑ r : Fin k, c i * c r * ((k - 2).choose (j - 2) : ℝ) =
            c i * ((k - 2).choose (j - 2) : ℝ) * (∑ r : Fin k, c r) := by
          intro i
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        simp_rw [this, hsum_c, mul_zero, Finset.sum_const_zero]
      rw [htot, zero_sub, ← Finset.sum_mul, hsum_c2]
      ring
    rw [hdiag, hoff]
    ring
  rw [hexpand]
  have hkpos : (0 : ℝ) < (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have hk2 : 2 ≤ k := by omega
    have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h2 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    exact mul_pos h1 h2
  have hchoose1 : (k : ℝ) * ((k - 1).choose (j - 1) : ℝ) = (j : ℝ) * (k.choose j : ℝ) := by
    have hnat : k * (k - 1).choose (j - 1) = k.choose j * j := by
      have h := Nat.add_one_mul_choose_eq (k - 1) (j - 1)
      have hk1 : k - 1 + 1 = k := by omega
      have hj1 : j - 1 + 1 = j := by omega
      rw [hk1, hj1] at h
      exact h
    exact_mod_cast hnat.trans (mul_comm _ _)
  have hchoose2 : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2).choose (j - 2) : ℝ) =
      (j : ℝ) * ((j - 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
    have hnat1 : (k - 1) * (k - 2).choose (j - 2) = (k - 1).choose (j - 1) * (j - 1) := by
      have h := Nat.add_one_mul_choose_eq (k - 2) (j - 2)
      have hk2 : k - 2 + 1 = k - 1 := by omega
      have hj2 : j - 2 + 1 = j - 1 := by omega
      rw [hk2, hj2] at h
      exact h
    have hnat2 : k * (k - 1).choose (j - 1) = k.choose j * j := by
      have h := Nat.add_one_mul_choose_eq (k - 1) (j - 1)
      have hk1 : k - 1 + 1 = k := by omega
      have hj1 : j - 1 + 1 = j := by omega
      rw [hk1, hj1] at h
      exact h
    have hnat : k * (k - 1) * (k - 2).choose (j - 2) = j * (j - 1) * k.choose j := by
      calc k * (k - 1) * (k - 2).choose (j - 2)
          = k * ((k - 1) * (k - 2).choose (j - 2)) := by ring
        _ = k * ((k - 1).choose (j - 1) * (j - 1)) := by rw [hnat1]
        _ = (k * (k - 1).choose (j - 1)) * (j - 1) := by ring
        _ = (k.choose j * j) * (j - 1) := by rw [hnat2]
        _ = j * (j - 1) * k.choose j := by ring
    exact_mod_cast hnat
  have hmul_le : (k : ℝ) * ((k - 1 : ℕ) : ℝ) *
      (2 * (j : ℝ) * ((k - 1).choose (j - 1) : ℝ) -
        2 * (j : ℝ) * ((k - 2).choose (j - 2) : ℝ)) ≤
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((j : ℝ) * (k.choose j : ℝ)) := by
    have hLHS : (k : ℝ) * ((k - 1 : ℕ) : ℝ) *
        (2 * (j : ℝ) * ((k - 1).choose (j - 1) : ℝ) -
          2 * (j : ℝ) * ((k - 2).choose (j - 2) : ℝ)) =
        2 * (j : ℝ) ^ 2 * ((k : ℝ) - (j : ℝ)) * (k.choose j : ℝ) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j)]; simp
      calc (k : ℝ) * ((k - 1 : ℕ) : ℝ) *
            (2 * (j : ℝ) * ((k - 1).choose (j - 1) : ℝ) -
              2 * (j : ℝ) * ((k - 2).choose (j - 2) : ℝ))
          = 2 * (j : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k : ℝ) * ((k - 1).choose (j - 1) : ℝ)) -
              2 * (j : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2).choose (j - 2) : ℝ)) := by ring
        _ = 2 * (j : ℝ) * ((k - 1 : ℕ) : ℝ) * ((j : ℝ) * (k.choose j : ℝ)) -
              2 * (j : ℝ) * ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * (k.choose j : ℝ)) := by
            rw [hchoose1, hchoose2]
        _ = 2 * (j : ℝ) ^ 2 * ((k : ℝ) - (j : ℝ)) * (k.choose j : ℝ) := by
            rw [hk1, hj1]; ring
    rw [hLHS]
    have hcoef : 2 * (j : ℝ) * ((k : ℝ) - (j : ℝ)) ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [hk1]
      have h1 : 2 * (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have h2 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      nlinarith
    have hnonneg : (0 : ℝ) ≤ (j : ℝ) * (k.choose j : ℝ) := by positivity
    calc 2 * (j : ℝ) ^ 2 * ((k : ℝ) - (j : ℝ)) * (k.choose j : ℝ)
        = (2 * (j : ℝ) * ((k : ℝ) - (j : ℝ))) * ((j : ℝ) * (k.choose j : ℝ)) := by ring
      _ ≤ ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * ((j : ℝ) * (k.choose j : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef hnonneg
      _ = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((j : ℝ) * (k.choose j : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul_le hkpos

private lemma sum_inv_sqrt_le {k j : ℕ} (hj : 1 ≤ j) (hjk : 2 * j ≤ k)
    (S T : Finset (Fin k)) (hS : S.card = j) (hT : T.card = j) (hST : Disjoint S T) :
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    ∑ U ∈ (sets.erase S).erase T,
        (1 / Real.sqrt ((((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
          (((T ∩ U).card + (S \ U).card : ℕ) : ℝ))) ≤
      2 * (k.choose j : ℝ) / (j : ℝ) := by
  intro sets
  by_cases hj1 : j = 1
  · subst hj1
    have hterm : ∀ U ∈ (sets.erase S).erase T,
        (1 / Real.sqrt ((((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
          (((T ∩ U).card + (S \ U).card : ℕ) : ℝ))) = 1 := by
      intro U hU
      have hUT : U ≠ T := (Finset.mem_erase.mp hU).1
      have hUS : U ≠ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).1
      have hUmem : U ∈ sets := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2
      have hUcard : U.card = 1 := (Finset.mem_powersetCard.mp hUmem).2
      have hSU : S ∩ U = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hS1 : S = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(Finset.mem_inter.mp hx).1, fun y hy => by
            have := Finset.card_eq_one.mp hS
            obtain ⟨a, ha⟩ := this
            rw [ha] at hy hx
            simp_all⟩
        have hU1 : U = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(Finset.mem_inter.mp hx).2, fun y hy => by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hUcard
            rw [ha] at hy hx
            simp_all⟩
        exact hUS (hU1.trans hS1.symm)
      have hTU : T ∩ U = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hT1 : T = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(Finset.mem_inter.mp hx).1, fun y hy => by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hT
            rw [ha] at hy hx
            simp_all⟩
        have hU1 : U = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(Finset.mem_inter.mp hx).2, fun y hy => by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hUcard
            rw [ha] at hy hx
            simp_all⟩
        exact hUT (hU1.trans hT1.symm)
      have hTsdiff : (T \ U).card = 1 := by
        have := Finset.card_sdiff_add_card_inter T U
        rw [hTU, Finset.card_empty, add_zero, hT] at this
        exact this
      have hSsdiff : (S \ U).card = 1 := by
        have := Finset.card_sdiff_add_card_inter S U
        rw [hSU, Finset.card_empty, add_zero, hS] at this
        exact this
      rw [hSU, hTU, Finset.card_empty, hTsdiff, hSsdiff]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : ((sets.erase S).erase T).card ≤ sets.card :=
      (Finset.card_le_card (Finset.erase_subset _ _)).trans (Finset.card_le_card (Finset.erase_subset _ _))
    have hsets_card : sets.card = k.choose 1 := by
      simp [sets, Finset.card_powersetCard]
    have h1 : (((sets.erase S).erase T).card : ℝ) ≤ (k.choose 1 : ℝ) := by
      exact_mod_cast hcard_le.trans_eq hsets_card
    have hnn : (0 : ℝ) ≤ (k.choose 1 : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_one, div_one]
    linarith
  · have hj2 : 2 ≤ j := by omega
    have hterm_le : ∀ U ∈ (sets.erase S).erase T,
        1 / Real.sqrt ((((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
          (((T ∩ U).card + (S \ U).card : ℕ) : ℝ)) ≤
        1 / (j : ℝ) + (((S ∩ U).card : ℝ) - ((T ∩ U).card : ℝ)) ^ 2 / (j : ℝ) ^ 2 := by
      intro U hU
      have hUT : U ≠ T := (Finset.mem_erase.mp hU).1
      have hUS : U ≠ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).1
      have hUmem : U ∈ sets := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2
      have hUcard : U.card = j := (Finset.mem_powersetCard.mp hUmem).2
      have hTsub : ¬ (T ⊆ U) := fun hsub => hUT (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hSsub : ¬ (S ⊆ U) := fun hsub => hUS (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hl_ge1 : 1 ≤ (T \ U).card + (S ∩ U).card := by
        have := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hTsub)
        omega
      have hm_ge1 : 1 ≤ (T ∩ U).card + (S \ U).card := by
        have := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hSsub)
        omega
      have hTsplit : (T \ U).card + (T ∩ U).card = j := by
        rw [Finset.card_sdiff_add_card_inter, hT]
      have hSsplit : (S \ U).card + (S ∩ U).card = j := by
        rw [Finset.card_sdiff_add_card_inter, hS]
      set s : ℝ := ((S ∩ U).card : ℝ)
      set t : ℝ := ((T ∩ U).card : ℝ)
      set v : ℝ := s - t
      have hl_eq : (((T \ U).card + (S ∩ U).card : ℕ) : ℝ) = (j : ℝ) + v := by
        have hTsplit' : ((T \ U).card : ℝ) + ((T ∩ U).card : ℝ) = (j : ℝ) := by exact_mod_cast hTsplit
        push_cast; simp only [s, t, v]; linarith
      have hm_eq : (((T ∩ U).card + (S \ U).card : ℕ) : ℝ) = (j : ℝ) - v := by
        have hSsplit' : ((S \ U).card : ℝ) + ((S ∩ U).card : ℝ) = (j : ℝ) := by exact_mod_cast hSsplit
        push_cast; simp only [s, t, v]; linarith
      have hprod_eq : (((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
          (((T ∩ U).card + (S \ U).card : ℕ) : ℝ) = (j : ℝ) ^ 2 - v ^ 2 := by
        rw [hl_eq, hm_eq]; ring
      have hprod_ge1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 - v ^ 2 := by
        rw [← hprod_eq]
        have h1 : (1 : ℝ) ≤ (((T \ U).card + (S ∩ U).card : ℕ) : ℝ) := by exact_mod_cast hl_ge1
        have h2 : (1 : ℝ) ≤ (((T ∩ U).card + (S \ U).card : ℕ) : ℝ) := by exact_mod_cast hm_ge1
        nlinarith
      set H : ℝ := Real.sqrt ((j : ℝ) ^ 2 - v ^ 2)
      have hH_ge1 : 1 ≤ H := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hprod_ge1
      have hH_sq : H ^ 2 = (j : ℝ) ^ 2 - v ^ 2 := Real.sq_sqrt (by linarith)
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hH_pos : (0 : ℝ) < H := by linarith
      rw [hprod_eq]
      change 1 / H ≤ 1 / (j : ℝ) + v ^ 2 / (j : ℝ) ^ 2
      have hdiff : 1 / H - 1 / (j : ℝ) = v ^ 2 / ((j : ℝ) * H * ((j : ℝ) + H)) := by
        have hne : (j : ℝ) + H ≠ 0 := by linarith
        field_simp
        nlinarith [hH_sq]
      have hden : (j : ℝ) ^ 2 ≤ (j : ℝ) * H * ((j : ℝ) + H) := by
        nlinarith [hj_pos, hH_ge1]
      have hfrac : v ^ 2 / ((j : ℝ) * H * ((j : ℝ) + H)) ≤ v ^ 2 / (j : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) hden
      linarith
    have hsum1 : ∑ U ∈ (sets.erase S).erase T,
        (1 / Real.sqrt ((((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
          (((T ∩ U).card + (S \ U).card : ℕ) : ℝ))) ≤
        ∑ U ∈ sets, (1 / (j : ℝ) + (((S ∩ U).card : ℝ) - ((T ∩ U).card : ℝ)) ^ 2 / (j : ℝ) ^ 2) := by
      refine (Finset.sum_le_sum hterm_le).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      · intro U _ _; positivity
    refine hsum1.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
    have hsets_card : sets.card = k.choose j := by
      simp [sets, Finset.card_powersetCard]
    rw [hsets_card]
    have hmom := sum_overlap_diff_sq_le hj2 hjk S T hS hT hST
    have hdiv_le : (∑ U ∈ sets, (((S ∩ U).card : ℝ) - ((T ∩ U).card : ℝ)) ^ 2) / (j : ℝ) ^ 2 ≤
        ((j : ℝ) * (k.choose j : ℝ)) / (j : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hmom (by positivity)
    have hj_ne : (j : ℝ) ≠ 0 := by positivity
    calc (k.choose j : ℝ) * (1 / (j : ℝ)) +
          (∑ U ∈ sets, (((S ∩ U).card : ℝ) - ((T ∩ U).card : ℝ)) ^ 2) / (j : ℝ) ^ 2
        ≤ (k.choose j : ℝ) * (1 / (j : ℝ)) + ((j : ℝ) * (k.choose j : ℝ)) / (j : ℝ) ^ 2 := by
          linarith
      _ = 2 * (k.choose j : ℝ) / (j : ℝ) := by
          field_simp; ring

private lemma card_disjoint_pairs (k j : ℕ) :
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    ((sets.product sets).filter fun p => Disjoint p.1 p.2).card =
      k.choose j * (k - j).choose j := by
  intro sets
  have hbi : ((sets.product sets).filter fun p => Disjoint p.1 p.2) =
      sets.biUnion fun S => (Sᶜ.powersetCard j).map
        ⟨fun T => (S, T), fun a b h => (Prod.mk.inj h).2⟩ := by
    ext ⟨S, T⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_map]
    constructor
    · rintro ⟨⟨hS, hT⟩, hdisj⟩
      refine ⟨S, hS, T, ?_, rfl⟩
      rw [Finset.mem_powersetCard]
      refine ⟨?_, (Finset.mem_powersetCard.mp hT).2⟩
      intro x hx
      rw [Finset.mem_compl]
      exact Finset.disjoint_right.mp hdisj hx
    · rintro ⟨S', hS', T', hT', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [Finset.mem_powersetCard] at hT'
      refine ⟨⟨hS', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT'.2⟩⟩, ?_⟩
      rw [Finset.disjoint_right]
      intro x hx
      exact Finset.mem_compl.mp (hT'.1 hx)
  rw [hbi, Finset.card_biUnion]
  · have hconst : ∀ S ∈ sets,
        ((Sᶜ.powersetCard j).map ⟨fun T => (S, T), fun a b h => (Prod.mk.inj h).2⟩).card =
        (k - j).choose j := by
      intro S hS
      rw [Finset.card_map, Finset.card_powersetCard]
      have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
      have hcompl : Sᶜ.card = k - j := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]
      rw [hcompl]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    simp [sets, Finset.card_powersetCard]
  · intro S1 _ S2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, heq⟩ := hp2
    exact hne (Prod.mk.inj heq).1.symm

private theorem prove_H2 : MO512617R1.H2 := by
  classical
  intro k j hj hjk
  dsimp only
  let sets := (Finset.univ : Finset (Fin k)).powersetCard j
  let h : ℝ := Real.sqrt (j : ℝ) / (32 * (k.choose j : ℝ))
  let near : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop := fun p x =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
      subsetSum x p.2 - subsetSum x p.1 ≤ h
  let between : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop := fun p x =>
    ∃ u ∈ sets, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2
  have hh_nonneg : 0 ≤ h := by positivity
  have hM_pos : 0 < k.choose j := Nat.choose_pos (by omega)
  have hM_pos' : (0 : ℝ) < (k.choose j : ℝ) := by exact_mod_cast hM_pos
  have hj_pos' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hmeas_sum : ∀ s : Finset (Fin k), Measurable (fun x : Sample k => subsetSum x s) := by
    intro s; unfold subsetSum; fun_prop
  have hmeas_pair : ∀ p : Finset (Fin k) × Finset (Fin k),
      MeasurableSet {x : Sample k | near p x ∧ between p x} := by
    intro p
    have hm1 : MeasurableSet {x : Sample k | near p x} := by
      by_cases hd : Disjoint p.1 p.2
      · simp only [near, hd, true_and]
        exact (measurableSet_lt (hmeas_sum p.1) (hmeas_sum p.2)).inter
          (measurableSet_le ((hmeas_sum p.2).sub (hmeas_sum p.1)) measurable_const)
      · simp [near, hd]
    have hm2 : MeasurableSet {x : Sample k | between p x} := by
      simp only [between, Set.ofPred_exists]
      refine MeasurableSet.iUnion fun u => ?_
      by_cases hu : u ∈ sets
      · simp only [hu, true_and]
        exact (measurableSet_lt (hmeas_sum p.1) (hmeas_sum u)).inter
          (measurableSet_lt (hmeas_sum u) (hmeas_sum p.2))
      · simp [hu]
    exact hm1.inter hm2
  have hint_pair : ∀ p ∈ sets.product sets,
      IntegrableOn (fun x : Sample k => if near p x ∧ between p x then (1 : ℝ) else 0)
        (Set.Icc (0 : Sample k) 1) := by
    intro p _
    have hc : IntegrableOn (fun _ : Sample k => (1 : ℝ)) (Set.Icc 0 1) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    refine (hc.indicator (hmeas_pair p)).congr ?_
    filter_upwards with x
    by_cases hx : near p x ∧ between p x <;> simp [Set.indicator, hx]
  -- Rewrite integrand using classical decidability to match target
  have hgoal_eq : (∫ x in Set.Icc (0 : Sample k) 1,
      ∑ p ∈ sets.product sets, if near p x ∧ between p x then (1 : ℝ) else 0) ≤
      ((k - j).choose j : ℝ) / 128 →
      (∫ x in Set.Icc (0 : Sample k) 1,
        ∑ p ∈ sets.product sets,
          @ite ℝ (near p x ∧ between p x) (Classical.propDecidable _) 1 0) ≤
      ((k - j).choose j : ℝ) / 128 := by
    intro hle
    refine le_trans (le_of_eq ?_) hle
    congr 1; ext x
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpx : near p x ∧ between p x <;> simp [hpx]
  apply hgoal_eq
  rw [integral_finsetSum _ hint_pair]
  -- Bound each pair's integral
  have hpair_bound : ∀ p ∈ sets.product sets,
      (∫ x in Set.Icc (0 : Sample k) 1, if near p x ∧ between p x then (1 : ℝ) else 0) ≤
      if Disjoint p.1 p.2 then (1 : ℝ) / (128 * (k.choose j : ℝ)) else 0 := by
    intro p hp
    rcases p with ⟨S, T⟩
    obtain ⟨hSmem, hTmem⟩ := Finset.mem_product.mp hp
    have hS : S.card = j := (Finset.mem_powersetCard.mp hSmem).2
    have hT : T.card = j := (Finset.mem_powersetCard.mp hTmem).2
    by_cases hST : Disjoint S T
    · simp only [hST, ↓reduceIte]
      -- Convert Bochner integral to lintegral over cubeMeas
      have hboch : (∫ x in Set.Icc (0 : Sample k) 1,
            if near (S, T) x ∧ between (S, T) x then (1 : ℝ) else 0) =
          (∫⁻ x, Set.indicator {x : Sample k | near (S, T) x ∧ between (S, T) x}
            (1 : Sample k → ℝ≥0∞) x ∂cubeMeas (Fin k)).toReal := by
        rw [cubeMeas_eq_volume_restrict]
        have h1 : (fun x : Sample k => if near (S, T) x ∧ between (S, T) x then (1 : ℝ) else 0) =
            Set.indicator {x : Sample k | near (S, T) x ∧ between (S, T) x} (1 : Sample k → ℝ) := by
          ext x; by_cases hx : near (S, T) x ∧ between (S, T) x <;> simp [Set.indicator, hx]
        rw [h1, integral_indicator_one (hmeas_pair (S, T)),
          lintegral_indicator (hmeas_pair (S, T))]
        simp only [Pi.one_apply, setLIntegral_const, one_mul]
        rfl
      rw [hboch]
      -- Union bound over U ∈ (sets.erase S).erase T
      have hpt_union : ∀ x : Sample k,
          Set.indicator {x : Sample k | near (S, T) x ∧ between (S, T) x}
            (1 : Sample k → ℝ≥0∞) x ≤
          ∑ U ∈ (sets.erase S).erase T,
            Set.indicator {x : Sample k | subsetSum x S < subsetSum x U ∧
              subsetSum x U < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h}
              (1 : Sample k → ℝ≥0∞) x := by
        intro x
        by_cases hx : near (S, T) x ∧ between (S, T) x
        · have hx_mem : x ∈ {x : Sample k | near (S, T) x ∧ between (S, T) x} := hx
          rw [Set.indicator_of_mem hx_mem]
          obtain ⟨⟨_, _, hdiff⟩, ⟨U, hUmem, hSU, hUT⟩⟩ := hx
          have hUS : U ≠ S := fun heq => by subst heq; exact lt_irrefl _ hSU
          have hUT' : U ≠ T := fun heq => by subst heq; exact lt_irrefl _ hUT
          have hUin : U ∈ (sets.erase S).erase T :=
            Finset.mem_erase.mpr ⟨hUT', Finset.mem_erase.mpr ⟨hUS, hUmem⟩⟩
          have hxU : x ∈ {x : Sample k | subsetSum x S < subsetSum x U ∧
              subsetSum x U < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h} :=
            ⟨hSU, hUT, hdiff⟩
          have h1 : (1 : ℝ≥0∞) =
              Set.indicator {x : Sample k | subsetSum x S < subsetSum x U ∧
                subsetSum x U < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h}
                (1 : Sample k → ℝ≥0∞) x := by
            rw [Set.indicator_of_mem hxU]; rfl
          change (1 : ℝ≥0∞) ≤ _
          rw [h1]
          exact Finset.single_le_sum
            (f := fun U => Set.indicator {x : Sample k | subsetSum x S < subsetSum x U ∧
              subsetSum x U < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h}
              (1 : Sample k → ℝ≥0∞) x)
            (fun _ _ => zero_le) hUin
        · have hx_nmem : x ∉ {x : Sample k | near (S, T) x ∧ between (S, T) x} := hx
          rw [Set.indicator_of_notMem hx_nmem]
          exact zero_le
      have hmeas_U : ∀ U : Finset (Fin k),
          Measurable (Set.indicator {x : Sample k | subsetSum x S < subsetSum x U ∧
            subsetSum x U < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h}
            (1 : Sample k → ℝ≥0∞)) := by
        intro U
        refine measurable_const.indicator ?_
        exact (measurableSet_lt (hmeas_sum S) (hmeas_sum U)).inter
          ((measurableSet_lt (hmeas_sum U) (hmeas_sum T)).inter
            (measurableSet_le ((hmeas_sum T).sub (hmeas_sum S)) measurable_const))
      have hlint_le : ∫⁻ x, Set.indicator {x : Sample k | near (S, T) x ∧ between (S, T) x}
            (1 : Sample k → ℝ≥0∞) x ∂cubeMeas (Fin k) ≤
          ENNReal.ofReal ((1 : ℝ) / (128 * (k.choose j : ℝ))) := by
        calc ∫⁻ x, Set.indicator {x : Sample k | near (S, T) x ∧ between (S, T) x}
              (1 : Sample k → ℝ≥0∞) x ∂cubeMeas (Fin k)
            ≤ ∫⁻ x, ∑ U ∈ (sets.erase S).erase T,
                Set.indicator {x : Sample k | subsetSum x S < subsetSum x U ∧
                  subsetSum x U < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h}
                  (1 : Sample k → ℝ≥0∞) x ∂cubeMeas (Fin k) := lintegral_mono hpt_union
          _ = ∑ U ∈ (sets.erase S).erase T,
                ∫⁻ x, Set.indicator {x : Sample k | subsetSum x S < subsetSum x U ∧
                  subsetSum x U < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h}
                  (1 : Sample k → ℝ≥0∞) x ∂cubeMeas (Fin k) :=
              lintegral_finsetSum _ fun U _ => hmeas_U U
          _ ≤ ∑ U ∈ (sets.erase S).erase T,
                ENNReal.ofReal ((2 / Real.sqrt ((((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
                  (((T ∩ U).card + (S \ U).card : ℕ) : ℝ))) * h ^ 2) := by
              refine Finset.sum_le_sum fun U hU => ?_
              have hUT' : U ≠ T := (Finset.mem_erase.mp hU).1
              have hUS' : U ≠ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).1
              have hUmem : U ∈ sets := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2
              have hUcard : U.card = j := (Finset.mem_powersetCard.mp hUmem).2
              exact triple_event_lintegral_le S T U hS hT hUcard hST hUS' hUT' h hh_nonneg
          _ = ENNReal.ofReal (∑ U ∈ (sets.erase S).erase T,
                (2 / Real.sqrt ((((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
                  (((T ∩ U).card + (S \ U).card : ℕ) : ℝ))) * h ^ 2) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro U _; positivity
          _ ≤ ENNReal.ofReal ((1 : ℝ) / (128 * (k.choose j : ℝ))) := by
              apply ENNReal.ofReal_le_ofReal
              have hfactor : ∑ U ∈ (sets.erase S).erase T,
                  (2 / Real.sqrt ((((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
                    (((T ∩ U).card + (S \ U).card : ℕ) : ℝ))) * h ^ 2 =
                  2 * h ^ 2 * ∑ U ∈ (sets.erase S).erase T,
                    (1 / Real.sqrt ((((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
                      (((T ∩ U).card + (S \ U).card : ℕ) : ℝ))) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun U _ => by ring
              rw [hfactor]
              have hsum_inv := sum_inv_sqrt_le hj hjk S T hS hT hST
              have h1 : 2 * h ^ 2 * ∑ U ∈ (sets.erase S).erase T,
                  (1 / Real.sqrt ((((T \ U).card + (S ∩ U).card : ℕ) : ℝ) *
                    (((T ∩ U).card + (S \ U).card : ℕ) : ℝ))) ≤
                  2 * h ^ 2 * (2 * (k.choose j : ℝ) / (j : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_inv (by positivity)
              refine h1.trans ?_
              have hh_sq : h ^ 2 = (j : ℝ) / (1024 * (k.choose j : ℝ) ^ 2) := by
                simp only [h, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hj_pos')]
                ring
              rw [hh_sq]
              have h256 : 2 * ((j : ℝ) / (1024 * (k.choose j : ℝ) ^ 2)) *
                  (2 * (k.choose j : ℝ) / (j : ℝ)) =
                  1 / (256 * (k.choose j : ℝ)) := by
                field_simp
                ring
              rw [h256]
              have h128 : (128 : ℝ) * (k.choose j : ℝ) ≤ 256 * (k.choose j : ℝ) := by linarith
              exact one_div_le_one_div_of_le (by positivity) h128
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le
    · simp only [hST, ↓reduceIte]
      have hzero : ∀ x : Sample k,
          (if near (S, T) x ∧ between (S, T) x then (1 : ℝ) else 0) = 0 := by
        intro x; simp [near, hST]
      simp [hzero]
  calc ∑ p ∈ sets.product sets,
        (∫ x in Set.Icc (0 : Sample k) 1, if near p x ∧ between p x then (1 : ℝ) else 0)
      ≤ ∑ p ∈ sets.product sets,
          (if Disjoint p.1 p.2 then (1 : ℝ) / (128 * (k.choose j : ℝ)) else 0) :=
        Finset.sum_le_sum hpair_bound
    _ = (((sets.product sets).filter fun p => Disjoint p.1 p.2).card : ℝ) *
          ((1 : ℝ) / (128 * (k.choose j : ℝ))) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ((k.choose j : ℝ) * ((k - j).choose j : ℝ)) * ((1 : ℝ) / (128 * (k.choose j : ℝ))) := by
        rw [card_disjoint_pairs k j, Nat.cast_mul]
    _ = ((k - j).choose j : ℝ) / 128 := by
        field_simp

end MO512617H2

private theorem h2_proof : MO512617R1.H2 := MO512617H2.prove_H2

end

theorem OMA.solution : type_of% @OMA.S_mo_512617.main :=
  MO512617R1.main h1_proof h2_proof
