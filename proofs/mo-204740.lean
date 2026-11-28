import OMAStatements.S_mo_204740
import Mathlib

open scoped InnerProductSpace

noncomputable section

namespace OrthogonalIntersection

private abbrev E := lp (fun _ : ℕ => ℝ) 2
private abbrev H := WithLp 2 (E × E)

private def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private def vertical : Submodule ℝ H where
  carrier := {x | x.fst = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x.fst + y.fst = 0
    rw [show x.fst = 0 from hx, show y.fst = 0 from hy, add_zero]
  smul_mem' := by
    intro a x hx
    change a • x.fst = 0
    rw [show x.fst = 0 from hx, smul_zero]

private def graph : Submodule ℝ H where
  carrier := {x | ∀ n, x.fst n + weight n * x.snd n = 0}
  zero_mem' := by
    change ∀ n, (0 : E) n + weight n * (0 : E) n = 0
    simp
  add_mem' := by
    intro x y hx hy n
    change (x.fst + y.fst) n + weight n * (x.snd + y.snd) n = 0
    simp only [lp.coeFn_add, Pi.add_apply]
    linarith [hx n, hy n]
  smul_mem' := by
    intro a x hx n
    change (a • x.fst) n + weight n * (a • x.snd) n = 0
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hx n

private theorem closed_vertical : IsClosed (vertical : Set H) :=
  isClosed_eq (WithLp.continuous_fst 2 E E) continuous_const

private theorem closed_graph : IsClosed (graph : Set H) := by
  change IsClosed {x : H | ∀ n, x.fst n + weight n * x.snd n = 0}
  rw [show {x : H | ∀ n, x.fst n + weight n * x.snd n = 0} =
      ⋂ n : ℕ, {x : H | x.fst n + weight n * x.snd n = 0} by ext; simp]
  refine isClosed_iInter fun n => isClosed_eq ?_ continuous_const
  have ev : Continuous (fun x : E => x n) :=
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous
  exact (ev.comp (WithLp.continuous_fst 2 E E)).add
    (continuous_const.mul (ev.comp (WithLp.continuous_snd 2 E E)))

private theorem vertical_orth (x : H) (hx : x ∈ verticalᗮ) : x.snd = 0 := by
  have h := Submodule.inner_right_of_mem_orthogonal
    (show WithLp.toLp 2 (0, x.snd) ∈ vertical from rfl) hx
  have h' : ⟪x.snd, x.ofLp.2⟫_ℝ = 0 := by
    simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add]
      using h
  exact inner_self_eq_zero.mp h'

private theorem graph_orth (x : H) (hx : x ∈ graphᗮ) (n : ℕ) :
    x.snd n = weight n * x.fst n := by
  let y : H := WithLp.toLp 2 (lp.single 2 n (-weight n), lp.single 2 n 1)
  have hy : y ∈ graph := by
    intro j
    change lp.single (E := fun _ : ℕ => ℝ) 2 n (-weight n) j +
      weight j * lp.single (E := fun _ : ℕ => ℝ) 2 n 1 j = 0
    by_cases h : j = n
    · subst j
      simp
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero, add_zero]
  have h := Submodule.inner_right_of_mem_orthogonal hy hx
  have h' : -weight n * x.ofLp.1 n + 1 * x.ofLp.2 n = 0 := by
    simpa only [y, WithLp.prod_inner_apply, WithLp.ofLp_toLp, lp.inner_single_left,
      RCLike.inner_apply', RCLike.conj_to_real] using h
  change -weight n * x.fst n + 1 * x.snd n = 0 at h'
  linarith

private def exampleFamily : Fin 2 → Submodule ℝ H := ![vertical, graph]

private theorem family_inter : (⨅ i, exampleFamily i) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  have hv : x ∈ vertical := (Submodule.mem_iInf exampleFamily).mp hx 0
  have hg : x ∈ graph := (Submodule.mem_iInf exampleFamily).mp hx 1
  have hx0 : x.fst = 0 := hv
  have hx1 : x.snd = 0 := by
    ext n
    have eq := hg n
    rw [hx0] at eq
    have hz : weight n * x.snd n = 0 := by simpa using eq
    exact (mul_eq_zero.mp hz).resolve_left (weight_pos n).ne'
  apply WithLp.ofLp_injective 2
  exact Prod.ext hx0 hx1

private def witness : E :=
  ⟨weight, by
    apply memℓp_gen
    have h := summable_geometric_of_norm_lt_one (show ‖(1 / 4 : ℝ)‖ < 1 by norm_num)
    have term (n : ℕ) : ‖weight n‖ ^ (2 : ENNReal).toReal = (1 / 4 : ℝ) ^ n := by
      rw [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two,
        Real.norm_eq_abs, abs_of_pos (weight_pos n)]
      unfold weight
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    simpa only [term] using h⟩

end OrthogonalIntersection

open OrthogonalIntersection

theorem OMA.solution : type_of% @OMA.S_mo_204740.main := by
  intro universal
  have closed : ∀ i, IsClosed (exampleFamily i : Set H) := by
    intro i
    fin_cases i
    · exact closed_vertical
    · exact closed_graph
  have eq := universal H 2 exampleFamily closed
  rw [family_inter, Submodule.bot_orthogonal_eq_top] at eq
  let z : H := WithLp.toLp 2 (0, witness)
  have hz : z ∈ ⨆ i, (exampleFamily i)ᗮ := eq ▸ Submodule.mem_top
  have le : (⨆ i, (exampleFamily i)ᗮ) ≤ verticalᗮ ⊔ graphᗮ := by
    apply iSup_le
    intro i
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (le hz)
  have hb1 (n : ℕ) : b.fst n = 1 := by
    have hs := congrArg (fun x : H => x.snd n) hab
    change (a.snd + b.snd) n = weight n at hs
    rw [vertical_orth a ha, zero_add, graph_orth b hb n] at hs
    exact (mul_right_inj' (weight_pos n).ne').mp (by simpa using hs)
  have summable := (lp.memℓp b.fst).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simp only [hb1, norm_one, Real.one_rpow] at summable
  exact Set.infinite_univ (Set.Finite.of_summable_const (zero_lt_one : (0 : ℝ) < 1) summable)