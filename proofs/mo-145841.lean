import OMAStatements.S_mo_145841
import Mathlib

/-- For the identity dynamics every Birkhoff average (with `n ≠ 0`) equals the observable,
so the level set is just the fibre of the observable. -/
theorem OMA.level_id_eq {X : Type*} (h : X → ℝ) (a : ℝ) :
    OMA.S_mo_145841.level id h a = {x | h x = a} := by
  ext x
  simp only [OMA.S_mo_145841.level, Set.mem_setOf_eq]
  have hev : (fun n : ℕ => birkhoffAverage ℝ id h n x) =ᶠ[Filter.atTop] fun _ => h x := by
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    exact Function.IsFixedPt.birkhoffAverage_eq (R := ℝ) (Function.isFixedPt_id x) h
      (Nat.cast_ne_zero.2 hn)
  rw [Filter.tendsto_congr' hev, tendsto_const_nhds_iff]

theorem OMA.solution : type_of% @OMA.S_mo_145841.main := by
  have hc : Cardinal.mk (ℝ × ℝ) = Cardinal.mk (Set.Ioi (0 : ℝ)) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real, Cardinal.continuum_mul_self,
      Cardinal.mk_Ioi_real]
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  refine ⟨Real.exp, fun p => ((e p : Set.Ioi (0 : ℝ)) : ℝ), ?_, ?_, ?_⟩
  · intro a
    rw [OMA.level_id_eq, OMA.level_id_eq]
    have h1 : ({x : ℝ | Real.exp x = a}).Subsingleton := by
      intro x hx y hy
      exact Real.exp_injective (hx.trans hy.symm)
    have h2 : ({p : ℝ × ℝ | ((e p : Set.Ioi (0 : ℝ)) : ℝ) = a}).Subsingleton := by
      intro x hx y hy
      exact e.injective (Subtype.ext (hx.trans hy.symm))
    refine ⟨h1.dimH_zero, h2.dimH_zero, ?_⟩
    constructor
    · rintro ⟨x, hx⟩
      have ha : 0 < a := by
        rw [← hx]
        exact Real.exp_pos x
      exact ⟨e.symm ⟨a, ha⟩, by simp⟩
    · rintro ⟨p, hp⟩
      have ha : 0 < a := by
        rw [← hp]
        exact (e p).2
      exact ⟨Real.log a, Real.exp_log ha⟩
  · have hU : (⋃ (a : ℝ) (_ : 0 < a), OMA.S_mo_145841.level id Real.exp a) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      simp only [Set.mem_iUnion]
      exact ⟨Real.exp x, Real.exp_pos x, by rw [OMA.level_id_eq]; rfl⟩
    rw [hU, Real.dimH_univ]
  · have hU : (⋃ (a : ℝ) (_ : 0 < a),
        OMA.S_mo_145841.level id (fun p : ℝ × ℝ => ((e p : Set.Ioi (0 : ℝ)) : ℝ)) a)
        = Set.univ := by
      apply Set.eq_univ_of_forall
      intro p
      simp only [Set.mem_iUnion]
      exact ⟨(e p : ℝ), (e p).2, by rw [OMA.level_id_eq]; rfl⟩
    rw [hU, Real.dimH_univ_eq_finrank (ℝ × ℝ), Module.finrank_prod, Module.finrank_self]
    norm_num
