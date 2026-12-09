import OMAStatements.S_mo_495576
import Mathlib

/-!
The top regularity index demands an analytic extension. On two separated
closed half-lines prescribe different constant values at order zero. These
data are locally analytic and Taylor compatible, but the identity theorem
forces any global analytic extension to be constant.
-/

open Set OMA.S_mo_495576 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495576.main) := by
  classical
  intro claim
  let A : Set ℝ := Iic (-1) ∪ Ici 1
  let J : Jet ℝ := fun k x =>
    iteratedFDeriv ℝ k (fun _ : ℝ => if x ≤ 0 then (0 : ℝ) else 1) 0
  have closedA : IsClosed A := isClosed_Iic.union isClosed_Ici
  have symmJ (k : ℕ) (hk : k ≤ 0) (x : ℝ) (_ : x ∈ A)
      (σ : Equiv.Perm (Fin k)) (v : Fin k → ℝ) : J k x (v ∘ σ) = J k x v := by
    obtain rfl : k = 0 := by omega
    rfl
  have locallyJ (k : ℕ) (_ : k ≤ 0) (x : ℝ) (hx : x ∈ A) :
      ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
        ∃ h : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ,
          ContDiffOn ℝ ⊤ h U ∧ EqOn h (J k) (A ∩ U) := by
    rcases hx with hx | hx
    · have hneg : x < 0 := lt_of_le_of_lt hx (by norm_num : (-1 : ℝ) < 0)
      refine ⟨Iio 0, isOpen_Iio, hneg, fun _ => J k x, contDiffOn_const, ?_⟩
      intro y hy
      simp only [J, if_pos hneg.le, if_pos (show y ≤ 0 from hy.2.le)]
    · have hpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      refine ⟨Ioi 0, isOpen_Ioi, hpos, fun _ => J k x, contDiffOn_const, ?_⟩
      intro y hy
      simp only [J, if_neg hpos.not_ge, if_neg (show ¬ y ≤ 0 from hy.2.not_ge)]
  have compat : TaylorCompatible J 0 A := by
    intro K _ k hk ε hε
    obtain rfl : k = 0 := by omega
    refine ⟨1, zero_lt_one, ?_⟩
    intro x hx y hy _ hxy v _
    have sep := abs_lt.mp (show |x - y| < 1 from hxy)
    have side : y ≤ 0 ↔ x ≤ 0 := by
      have ax : x ≤ -1 ∨ 1 ≤ x := hx.1
      have ay : y ≤ -1 ∨ 1 ≤ y := hy.1
      rcases ax with ax | ax <;> rcases ay with ay | ay <;> constructor <;> intro h <;> linarith
    simp [J, iteratedFDeriv_zero_apply, side, hε.le]
  obtain ⟨g, hg, agree⟩ := claim ℝ 0 A J closedA symmJ locallyJ compat
  have values (x : ℝ) (hx : x ∈ A) : g x = if x ≤ 0 then 0 else 1 :=
    congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ) ℝ =>
      L (fun _ => 0)) (agree 0 (by decide) hx)
  have he : Filter.EventuallyEq (nhds (-2 : ℝ)) g (fun _ => 0) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-2 : ℝ) < -1)] with x hx
    have hx' : x < -1 := hx
    rw [values x (Or.inl hx'.le), if_pos (by linarith)]
  have ident : g = fun _ => 0 := hg.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const he
  have h := values 1 (Or.inr (show (1 : ℝ) ≤ 1 from le_rfl))
  norm_num [ident] at h
