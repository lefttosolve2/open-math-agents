import OMAStatements.S_mo_460463
import Mathlib

open Filter MeasureTheory Set OMA.S_mo_460463 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460463.main) := by
  intro h
  obtain ⟨density, -, hprob, hdisk, hlim⟩ := h
  have : IsProbabilityMeasure (volume.withDensity density) := hprob
  have hR : Set.Countable {a : ℂ | ∃ n : ℕ, 0 < n ∧ a ^ n = 1} := by
    have hsub : {a : ℂ | ∃ n : ℕ, 0 < n ∧ a ^ n = 1}
        ⊆ ⋃ n : ℕ, ((Polynomial.nthRootsFinset (n + 1) (1 : ℂ) : Finset ℂ) : Set ℂ) := by
      rintro a ⟨n, hn, ha⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact mem_iUnion.2 ⟨m, Finset.mem_coe.2
        ((Polynomial.mem_nthRootsFinset (Nat.succ_pos m) 1).2 ha)⟩
    exact (countable_iUnion fun n => Finset.countable_toSet _).mono hsub
  have hseg : ∀ a b : ℂ, volume (segment ℝ a b) = 0 := by
    intro a b
    have hne : affineSpan ℝ ({a, b} : Set ℂ) ≠ ⊤ := by
      intro htop
      have h1 := (collinear_iff_finrank_le_one (k := ℝ)).1 (collinear_pair ℝ a b)
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
        Complex.finrank_real_complex] at h1
      norm_num at h1
    refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume _ hne)
    rw [← convexHull_pair]
    exact convexHull_subset_affineSpan _
  obtain ⟨S, hS0, hIS⟩ : ∃ S : Set ℂ, volume S = 0 ∧ ∀ n : ℕ, 0 < n → intersections n ⊆ S := by
    refine ⟨⋃ a ∈ {a : ℂ | ∃ n : ℕ, 0 < n ∧ a ^ n = 1},
      ⋃ b ∈ {a : ℂ | ∃ n : ℕ, 0 < n ∧ a ^ n = 1}, segment ℝ a b, ?_, ?_⟩
    · exact (measure_biUnion_null_iff hR).2 fun a _ =>
        (measure_biUnion_null_iff hR).2 fun b _ => hseg a b
    · rintro n hn z ⟨-, s, t, ⟨a, b, ha, hb, rfl⟩, -, -, hzs, -⟩
      exact mem_biUnion (⟨n, hn, ha⟩ : a ∈ {a : ℂ | ∃ n : ℕ, 0 < n ∧ a ^ n = 1})
        (mem_biUnion (⟨n, hn, hb⟩ : b ∈ {a : ℂ | ∃ n : ℕ, 0 < n ∧ a ^ n = 1}) hzs)
  have hμS : (volume.withDensity density) S < 1 := by
    rw [withDensity_absolutelyContinuous volume density hS0]
    exact zero_lt_one
  obtain ⟨U, hSU, hUo, hUlt⟩ := S.exists_isOpen_lt_of_lt 1 hμS
  have h1 := hlim U hUo
  have h2 := hlim univ isOpen_univ
  have heq : ∀ᶠ n : ℕ in atTop, proportion n (U ∩ disk) = proportion n (univ ∩ disk) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e1 : intersections n ∩ (U ∩ disk) = intersections n :=
      inter_eq_left.2 (fun z hz => ⟨hSU (hIS n hn hz), hz.1⟩)
    have e2 : intersections n ∩ (univ ∩ disk) = intersections n :=
      inter_eq_left.2 (fun z hz => ⟨mem_univ _, hz.1⟩)
    simp only [proportion, e1, e2]
  have h3 := tendsto_nhds_unique (h1.congr' heq) h2
  have hd1 : (volume.withDensity density) (univ ∩ disk) = 1 := by
    rw [univ_inter]
    exact (prob_compl_eq_zero_iff measurableSet_closedBall).1 hdisk
  rw [hd1] at h3
  have h3' : ((volume.withDensity density) (U ∩ disk)).toReal = 1 := by simpa using h3
  have h4 : (volume.withDensity density) (U ∩ disk) = 1 := (ENNReal.toReal_eq_one_iff _).1 h3'
  have h5 : (volume.withDensity density) (U ∩ disk) ≤ (volume.withDensity density) U :=
    measure_mono inter_subset_left
  exact absurd h4 (ne_of_lt (lt_of_le_of_lt h5 hUlt))
