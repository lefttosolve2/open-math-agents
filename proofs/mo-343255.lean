import OMAStatements.S_mo_343255

namespace OMA.X_mo_343255

abbrev Triangle := stdSimplex ℝ (Fin 3)

def weight (x : Triangle) : ℝ := ∑ i, x.1 i * (1 - x.1 i)

lemma weight_bounds (x : Triangle) : 0 ≤ weight x ∧ weight x ≤ 1 := by
  have hx : ∀ i, 0 ≤ x.1 i := x.2.1
  have hs : ∑ i, x.1 i = 1 := x.2.2
  have hu (i : Fin 3) : x.1 i ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sub_nonneg.mpr (hu i))
  · unfold weight
    calc
      _ ≤ ∑ i, x.1 i := Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x.1 i)]
      _ = 1 := hs

noncomputable def inward (x : Triangle) : Triangle :=
  ⟨fun i => (1 - weight x) * x.1 i + weight x / 3, by
    have ⟨hlo, hhi⟩ := weight_bounds x
    refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hhi) (x.2.1 i))
      (div_nonneg hlo (by norm_num)), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, x.2.2]
    norm_num
    ring⟩

lemma inward_continuous : Continuous inward := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hc (j : Fin 3) : Continuous (fun x : Triangle => x.1 j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hw : Continuous weight := by
    unfold weight
    rw [show (fun x : Triangle => ∑ i, x.1 i * (1 - x.1 i)) =
      (fun x : Triangle => x.1 0 * (1 - x.1 0) + x.1 1 * (1 - x.1 1) +
        x.1 2 * (1 - x.1 2)) by
          funext x
          exact Fin.sum_univ_three (fun i => x.1 i * (1 - x.1 i))]
    have hterm (j : Fin 3) : Continuous (fun x : Triangle => x.1 j * (1 - x.1 j)) :=
      (hc j).mul (continuous_const.sub (hc j))
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  change Continuous (fun x : Triangle => (1 - weight x) * x.1 i + weight x / 3)
  exact ((continuous_const.sub hw).mul (hc i)).add (hw.div_const 3)

lemma inward_vertex (i : Fin 3) (x : Triangle) (hx : x.1 = Pi.single i 1) : inward x = x := by
  have hw : weight x = 0 := by
    unfold weight
    rw [hx]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  apply Subtype.ext
  funext j
  change (1 - weight x) * x.1 j + weight x / 3 = x.1 j
  simp [hw]

lemma inward_equivariant (e : Fin 3 ≃ Fin 3) (x y : Triangle) (h : y.1 = x.1 ∘ e) :
    (inward y).1 = (inward x).1 ∘ e := by
  have hw : weight y = weight x := by
    unfold weight
    rw [h]
    exact Equiv.sum_comp e (fun i => x.1 i * (1 - x.1 i))
  funext j
  change (1 - weight y) * y.1 j + weight y / 3 =
    (1 - weight x) * x.1 (e j) + weight x / 3
  rw [hw, h]
  rfl

lemma inward_missing : ¬ Function.Surjective inward := by
  let y : Triangle := ⟨fun i => if i = (2 : Fin 3) then 0 else 1 / 2, by
    constructor
    · intro i
      change 0 ≤ if i = (2 : Fin 3) then (0 : ℝ) else 1 / 2
      split <;> norm_num
    · norm_num [Fin.sum_univ_three, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]⟩
  intro h
  obtain ⟨x, hx⟩ := h y
  have hcoord := congrArg (fun z : Triangle => z.1 (2 : Fin 3)) hx
  change (1 - weight x) * x.1 2 + weight x / 3 = 0 at hcoord
  have ⟨hlo, hhi⟩ := weight_bounds x
  have hprod := mul_nonneg (sub_nonneg.mpr hhi) (x.2.1 (2 : Fin 3))
  have hw : weight x = 0 := by linarith
  have hfix : inward x = x := by
    apply Subtype.ext
    funext i
    change (1 - weight x) * x.1 i + weight x / 3 = x.1 i
    simp [hw]
  rw [hfix] at hx
  have hy : weight y = 1 / 2 := by
    norm_num [weight, y, Fin.sum_univ_three, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  rw [hx, hy] at hw
  norm_num at hw

end OMA.X_mo_343255

open OMA.X_mo_343255

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343255.main) := by
  intro h
  exact h 3 ⟨inward, inward_continuous, inward_vertex, inward_missing,
    fun i j x y _ hxy => inward_equivariant (Equiv.swap i j) x y hxy⟩
