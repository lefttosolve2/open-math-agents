import OMAStatements.S_mo_504328
import Mathlib

theorem OMA.S_mo_504328.deficits_bdd (X : Type*) [NormedAddCommGroup X] (ε : ℝ) :
    BddBelow (OMA.S_mo_504328.deficits X ε) := by
  refine ⟨0, ?_⟩
  rintro d ⟨a, b, ha, hb, _, rfl⟩
  have := norm_add_le a b
  linarith

theorem OMA.S_mo_504328.modulus_two (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [StrictConvexSpace ℝ X] (x : X) (hx : ‖x‖ = 1) : OMA.S_mo_504328.modulus X 2 = 1 := by
  have hset : OMA.S_mo_504328.deficits X 2 = {1} := by
    ext d
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have h1 : ‖a + -b‖ = ‖a‖ + ‖-b‖ := by rw [norm_neg, ← sub_eq_add_neg, hab, ha, hb]; norm_num
      have hr : SameRay ℝ a (-b) := (sameRay_iff_norm_add).mpr h1
      have he : a = -b := hr.eq_of_norm_eq (by rw [norm_neg, ha, hb])
      rw [he, neg_add_cancel, norm_zero]
      norm_num
    · rintro rfl
      refine ⟨x, -x, hx, by rw [norm_neg, hx], ?_, ?_⟩
      · rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]; norm_num
      · rw [add_neg_cancel, norm_zero]; norm_num
  unfold OMA.S_mo_504328.modulus
  rw [hset, csInf_singleton]

theorem OMA.solution : type_of% @OMA.S_mo_504328.main := by
  intro X _ _ _ _ hcont x hx u hu hlim
  set d : ℕ → ℝ := fun n => ‖u n + x‖ with hd
  have hdmem : ∀ n, d n ∈ Set.Icc (0 : ℝ) 2 := by
    intro n
    refine ⟨norm_nonneg _, ?_⟩
    have := norm_add_le (u n) x
    rw [hu n, hx] at this
    simp only [hd]; linarith
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, le_refl _⟩
  have hc := (hcont 2 h2).tendsto
  have hdw : Filter.Tendsto d Filter.atTop (nhdsWithin 2 (Set.Icc 0 2)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hdmem⟩
  have hmod := hc.comp hdw
  rw [OMA.S_mo_504328.modulus_two X x hx] at hmod
  have hbound : ∀ n, OMA.S_mo_504328.modulus X (d n) ≤ 1 - ‖u n - x‖ / 2 := by
    intro n
    apply csInf_le (OMA.S_mo_504328.deficits_bdd X _)
    refine ⟨x, -u n, hx, by rw [norm_neg, hu n], ?_, ?_⟩
    · simp [hd, add_comm]
    · rw [← sub_eq_add_neg, norm_sub_rev]
  have hup : Filter.Tendsto (fun n => 2 * (1 - OMA.S_mo_504328.modulus X (d n)))
      Filter.atTop (nhds 0) := by
    have := (hmod.const_sub 1).const_mul 2
    simpa using this
  apply squeeze_zero (fun n => norm_nonneg _) _ hup
  intro n
  have := hbound n
  linarith

