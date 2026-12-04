import OMAStatements.S_mo_363302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363302.main := by
  intro G V _ _ _ _ _ K _ P hP e h0 hpow hdecomp K1 hK1 hKK1 g hg
  rcases hdecomp g with ⟨⟨k, v⟩, hgk⟩
  have hx : ((e v : P) : G) ∈ K1 := by
    have hk : (k : G) ∈ K1 := hKK1 k.property
    have heq : ((e v : P) : G) = (k : G)⁻¹ * g := by
      rw [hgk]
      simp
    rw [heq]
    exact K1.mul_mem (K1.inv_mem hk) hg
  let Q : Set G := (K1 : Set G) ∩ P
  have hQ : IsCompact Q := hK1.inter_right hP
  let f : Q → V := fun q => e.symm ⟨q.1, q.2.2⟩
  have hf : Continuous f := by
    exact e.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val fun q => q.2.2)
  have hC : IsCompact (Set.range f) := by
    letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
    rw [← Set.image_univ]
    exact isCompact_univ.image hf
  have hnm (n : ℕ) : n • v ∈ Set.range f := by
    have hnK : (((e v : P) : G) ^ n) ∈ K1 := K1.pow_mem hx n
    have hnP : (((e v : P) : G) ^ n) ∈ P := by
      rw [← hpow n v]
      exact (e (n • v)).property
    let q : Q := ⟨_, hnK, hnP⟩
    refine ⟨q, ?_⟩
    change e.symm (⟨((e v : P) : G) ^ n, hnP⟩ : P) = n • v
    have he : (⟨((e v : P) : G) ^ n, hnP⟩ : P) = e (n • v) := by
      apply Subtype.ext
      exact (hpow n v).symm
    rw [he, e.symm_apply_apply]
  have hv : v = 0 := by
    by_contra hv
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : V)).mp hC.isBounded
    obtain ⟨n, hn⟩ := exists_nat_gt (r / ‖v‖)
    have hnr : r < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hvnorm).mp hn
    have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hscalar : ∀ m : ℕ, m • v = (m : ℝ) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          calc
            (Nat.succ m) • v = m • v + v := by
              rw [Nat.succ_eq_add_one, add_nsmul]
              simp
            _ = (m : ℝ) • v + v := by rw [ih]
            _ = (m : ℝ) • v + (1 : ℝ) • v := by rw [one_smul]
            _ = ((m : ℝ) + 1) • v := by rw [add_smul]
            _ = (↑(Nat.succ m) : ℝ) • v := by
              rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    have hnormeq : ‖n • v‖ = (n : ℝ) * ‖v‖ := by
      rw [hscalar n, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnnonneg]
    have hb : n • v ∈ Metric.ball (0 : V) r := hr (hnm n)
    have hb' : ‖n • v‖ < r := by
      simpa [Metric.mem_ball, dist_zero_right] using hb
    have hlt : (n : ℝ) * ‖v‖ < r := by
      calc
        (n : ℝ) * ‖v‖ = ‖n • v‖ := hnormeq.symm
        _ < r := hb'
    exact (not_lt_of_ge hnr.le) hlt
  have hg' : g = (k : G) := by
    calc
      g = (k : G) * ((e v : P) : G) := hgk
      _ = (k : G) := by rw [hv, h0, mul_one]
  rw [hg']
  exact k.property
