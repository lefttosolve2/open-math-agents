import OMAStatements.S_mo_346883

-- Reduction mo-346883.R1 of Free topological groups as smooth infinite-dimensional manifolds
-- Credit: @para1lel
-- Centering multiplication at a fixed point makes the implicit equation's second slice the identity.

namespace OMA.R_mo_346883_R1

open OMA.S_mo_346883
open scoped ContDiff

/-- Find coordinates with smooth multiplication in which inversion has bounded output stages. -/
def H1 : Prop :=
  ∃ h : Graev ≃ₜ RInfinity,
    SmoothBinary (fun x y => h (h.symm x * h.symm y)) ∧
    ∀ n, ∃ m, ∀ x : Stage n, ∃ y : Stage m,
      h (h.symm (inclusion n x))⁻¹ = inclusion m y

/-- A continuous finite-dimensional graph is smooth if locally it solves a smooth equation
whose slice in the unknown is the identity at the base point. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (u : Stage n → Stage m), Continuous u →
    (∀ p : Stage n, ∃ F : Stage n × Stage m → Stage m,
      ContDiff ℝ ∞ F ∧ (∀ y, F (p, y) = y) ∧ (∀ x, F (x, u x) = u p)) →
    ContDiff ℝ ∞ u

section StageCoordinates

private theorem project_inclusion (n : ℕ) (x : Stage n) :
    (fun i : Fin n => (inclusion n x).coord i) = x := by
  funext i
  simp [inclusion, i.isLt]

private theorem continuous_coord (i : ℕ) : Continuous (fun x : RInfinity => x.coord i) := by
  change @Continuous _ _ (⨆ n : ℕ, TopologicalSpace.coinduced (inclusion n) inferInstance)
    _ (fun x : RInfinity => x.coord i)
  refine continuous_iSup_dom.mpr fun n => continuous_coinduced_dom.mpr ?_
  by_cases hi : i < n
  · simpa [Function.comp_def, inclusion, hi] using
      (continuous_apply (⟨i, hi⟩ : Fin n) : Continuous fun x : Stage n => x ⟨i, hi⟩)
  · simpa [Function.comp_def, inclusion, hi] using
      (continuous_const : Continuous fun _ : Stage n => (0 : ℝ))

private theorem continuous_inclusion (n : ℕ) : Continuous (inclusion n) :=
  continuous_iff_coinduced_le.mpr (le_iSup (fun k : ℕ =>
    TopologicalSpace.coinduced (inclusion k) inferInstance) n)

private theorem exists_inclusion (x : RInfinity) : ∃ (n : ℕ) (a : Stage n), inclusion n a = x := by
  obtain ⟨n, hn⟩ := x.finiteStage
  refine ⟨n, fun i => x.coord i, ?_⟩
  apply (show Function.Injective RInfinity.coord from fun ⟨x, hx⟩ ⟨y, hy⟩ e => by
    change x = y at e
    subst y
    rfl)
  funext i
  by_cases hi : i < n
  · simp [inclusion, hi]
  · simpa [inclusion, hi] using (hn i (Nat.le_of_not_gt hi)).symm

private theorem contDiff_cut {a b : ℕ} :
    ContDiff ℝ ∞ (fun x : Stage a => fun i : Fin b => (inclusion a x).coord i) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases hi : i.val < a
  · simpa [inclusion, hi] using
      (contDiff_apply ℝ ℝ (⟨i.val, hi⟩ : Fin a) :
        ContDiff ℝ ∞ (fun x : Stage a => x ⟨i.val, hi⟩))
  · simpa [inclusion, hi] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Stage a => (0 : ℝ)))

private theorem continuous_graev_inv : Continuous (fun x : Graev => x⁻¹) := by
  let : IsTopologicalGroup Graev := (GroupTopology.coinduced generator).toIsTopologicalGroup
  exact continuous_inv

end StageCoordinates

theorem main : H1 → H2 → type_of% @OMA.S_mo_346883.main := by
  rintro ⟨h, mulSmooth, inverseBound⟩ implicit
  refine ⟨h, mulSmooth, fun n => ?_⟩
  obtain ⟨m, hm⟩ := inverseBound n
  let u (x : Stage n) : Stage m := fun i => (h (h.symm (inclusion n x))⁻¹).coord i
  have hu (x : Stage n) : h (h.symm (inclusion n x))⁻¹ = inclusion m (u x) := by
    obtain ⟨y, hy⟩ := hm x
    have huy : u x = y := by
      unfold u
      rw [hy, project_inclusion]
    rwa [huy]
  refine ⟨m, u, implicit n m u ?_ ?_, hu⟩
  · exact continuous_pi fun i => (continuous_coord i).comp
      (h.continuous.comp (continuous_graev_inv.comp (h.symm.continuous.comp (continuous_inclusion n))))
  · intro p
    let c := (h.symm (inclusion n p))⁻¹
    obtain ⟨k, a, ha⟩ := exists_inclusion (h c)
    obtain ⟨l, G, hG, eG⟩ := mulSmooth n m
    obtain ⟨j, L, hL, eL⟩ := mulSmooth k l
    let F (q : Stage n × Stage m) : Stage m :=
      fun i => (inclusion j (L (a, G q))).coord i
    have hF (x : Stage n) (y : Stage m) : F (x, y) =
        fun i : Fin m => (h (c * (h.symm (inclusion n x) * h.symm (inclusion m y)))).coord i := by
      have hLxy := eL a (G (x, y))
      simp only [ha, ← eG x y, h.symm_apply_apply] at hLxy
      simp only [F, ← hLxy]
    refine ⟨F, contDiff_cut.comp (hL.comp (contDiff_const.prodMk hG)), ?_, ?_⟩
    · intro y
      rw [hF]
      simpa only [c, inv_mul_cancel_left, h.apply_symm_apply] using project_inclusion m y
    · intro x
      rw [hF, ← hu x, h.symm_apply_apply, mul_inv_cancel, mul_one]

end OMA.R_mo_346883_R1
