import OMAStatements.S_mo_508331
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_508331.main := by
  intro H Y _ _ _ _ V _ j R S A N B M C strict base nest ibp weak pos rhs stokes
  let P := V.starProjection
  have identity (u) (hu : A 2 u) : S (R u - j (P u)) = P u := by
    let g := R u - j (P u)
    let v := S g - P u
    have mem : v ∈ V := V.sub_mem (weak g).1 (V.starProjection_apply_mem u)
    have orth : ⟪u-P u,v⟫ = 0 := Submodule.starProjection_inner_eq_zero u v mem
    rw [inner_sub_left] at orth
    have energy : ⟪v,v⟫ = ⟪j v,j v⟫ := by
      change ⟪S g-P u,v⟫ = _
      rw [inner_sub_left, (weak g).2 v mem]
      have eq : g + j (S g) = R u + j v := by
        unfold v g
        rw [map_sub]
        abel
      rw [eq, inner_add_left, ibp u hu v mem]
      linarith
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at energy
    by_contra h
    have lt := strict v mem (sub_ne_zero.mpr h)
    nlinarith [norm_nonneg (j v)]
  have low (u) : N 1 (P u) ≤ N 1 u := by
    rw [(base _).2.2.2,(base _).2.2.2]
    exact V.norm_starProjection_apply_le u
  have allK (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ u, A k u →
      A k (P u) ∧ N k (P u) ≤ c * N (max 1 k) u := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 =>
        refine ⟨1,zero_le_one,fun u _ => ⟨(base _).1,?_⟩⟩
        rw [one_mul]
        exact (nest 0 1 _ (by decide) (base (P u)).2.1).2.trans (low u)
      | 1 =>
        refine ⟨1,zero_le_one,fun u _ => ⟨(base _).2.1,?_⟩⟩
        rw [one_mul]
        exact low u
      | n+2 =>
        obtain ⟨c,hc,h⟩ := ih n (by omega)
        refine ⟨C n * (C n * (1+c)), mul_nonneg (pos _) (mul_nonneg (pos _)
          (add_nonneg zero_le_one hc)), ?_⟩
        intro u hu
        have le := nest (max 1 n) (n+2) u (by omega) hu
        obtain ⟨ha,hb⟩ := h u (nest n (n+2) u (by omega) hu).1
        obtain ⟨hg,est⟩ := rhs n u (P u) hu ha
        obtain ⟨hs,bd⟩ := stokes n _ hg
        rw [identity u (nest 2 (n+2) u (by omega) hu).1] at hs bd
        rw [max_eq_right (by omega : 1 ≤ n+2)]
        have aux := (hb.trans (mul_le_mul_of_nonneg_left le.2 hc))
        have bound := est.trans (mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (N (n+2) u)) aux) (pos n))
        refine ⟨hs, (bd.trans (mul_le_mul_of_nonneg_left bound (pos n))).trans_eq ?_⟩
        ring
  intro k hk
  simpa only [max_eq_right hk] using allK k
