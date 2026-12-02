import FormalConjectures.ErdosProblems.«5»
import Mathlib

/-! Eventual arithmetic grids suffice for the Hildebrand--Maier measure conclusion.
The finite contraction cover follows team DONE note 438917 by yigit-denktas.
Allowing a fixed initial cutoff weakens the input from all positive scales to
all sufficiently large scales. The prime-gap input remains open. -/

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3

open Filter MeasureTheory Real Set
open scoped BigOperators

lemma cover_from {ι : Type*} [Fintype ι] (a : ι → ℝ) (S : Set ℝ) (X T : ℝ)
    (hX : 0 ≤ X) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hit : ∀ x ∈ Ioc X T, ∃ i, a i * x ∈ S) :
    ENNReal.ofReal (T-X) ≤
      ENNReal.ofReal (∑ i, (a i)⁻¹) * volume (S ∩ Icc 0 T) := by
  let U : ι → Set ℝ := fun i => (a i * ·) ⁻¹' (S ∩ Icc 0 T)
  have cover : Ioc X T ⊆ ⋃ i, U i := by
    intro x hx
    have hx0 : 0 ≤ x := hX.trans hx.1.le
    obtain ⟨i, hi⟩ := hit x hx
    refine mem_iUnion.mpr ⟨i, hi, mul_nonneg (ha i).1.le hx0, ?_⟩
    exact (mul_le_of_le_one_left hx0 (ha i).2).trans hx.2
  calc
    ENNReal.ofReal (T-X) = volume (Ioc X T) := by rw [Real.volume_Ioc]
    _ ≤ volume (⋃ i, U i) := measure_mono cover
    _ ≤ ∑ i, volume (U i) := measure_iUnion_fintype_le volume U
    _ = (∑ i, ENNReal.ofReal (a i)⁻¹) * volume (S ∩ Icc 0 T) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [U]
        rw [Real.volume_preimage_mul_left (ha i).1.ne', abs_of_pos (inv_pos.mpr (ha i).1)]
    _ = _ := by rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (inv_pos.mpr (ha i).1).le]

lemma eventual_contraction_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (S : Set ℝ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hit : ∀ᶠ x : ℝ in atTop, ∃ i, a i * x ∈ S) :
    ∃ c > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal (c*T) ≤ volume (S ∩ Icc 0 T) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 hit
  let Y := max X 0
  let w := ∑ i, (a i)⁻¹
  have hw : 0 < w :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (ha i).1) Finset.univ_nonempty
  refine ⟨(2*w)⁻¹, inv_pos.mpr (mul_pos (by norm_num) hw), ?_⟩
  filter_upwards [eventually_ge_atTop (2*Y)] with T hT
  have hcover := cover_from a S Y T (le_max_right _ _) ha
    (fun x hx => hX x ((le_max_left X 0).trans hx.1.le))
  change ENNReal.ofReal (T-Y) ≤ ENNReal.ofReal w * volume (S ∩ Icc 0 T) at hcover
  have hhalf : T/2 ≤ T-Y := by linarith
  have h := (ENNReal.ofReal_le_ofReal hhalf).trans hcover
  have algebra : (2*w)⁻¹*T = w⁻¹*(T/2) := by ring
  rw [algebra, ENNReal.ofReal_mul (inv_pos.mpr hw).le]
  calc
    _ ≤ ENNReal.ofReal w⁻¹ * (ENNReal.ofReal w * volume (S ∩ Icc 0 T)) :=
      mul_le_mul_right h _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hw).le,
        inv_mul_cancel₀ hw.ne', ENNReal.ofReal_one, one_mul]

lemma eventual_grid_bound (m : ℕ) (hm : 0 < m) (S : Set ℝ)
    (hit : ∀ᶠ x : ℝ in atTop, ∃ i : Fin m, ((i.val+1 : ℕ) : ℝ)*x ∈ S) :
    ∃ c > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal (c*T) ≤ volume (S ∩ Icc 0 T) := by
  let : NeZero m := ⟨hm.ne'⟩
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let a (i : Fin m) : ℝ := ((i.val+1 : ℕ) : ℝ)/m
  have ha (i : Fin m) : 0 < a i ∧ a i ≤ 1 := by
    constructor
    · exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hm'
    · apply (div_le_one hm').mpr
      exact Nat.cast_le.mpr i.isLt
  obtain ⟨X, hX⟩ := eventually_atTop.1 hit
  apply eventual_contraction_bound a S ha
  filter_upwards [eventually_ge_atTop ((m : ℝ)*X)] with x hx
  obtain ⟨i, hi⟩ := hX (x/m) ((le_div_iff₀ hm').2 (by simpa [mul_comm] using hx))
  exact ⟨i, by simpa [a, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hi⟩

def H1 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ x : ℝ in atTop,
    ∃ i : Fin m, ((i.val+1 : ℕ) : ℝ)*x ∈ Erdos5.limitPointSet

def H2 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ S : Set ℝ,
    (∀ᶠ x : ℝ in atTop, ∃ i : Fin m, ((i.val+1 : ℕ) : ℝ)*x ∈ S) →
    ∃ c > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal (c*T) ≤ volume (S ∩ Icc 0 T)

theorem main : H1 → H2 → type_of% @Erdos5.erdos_5.variants.hildebrand_maier_measure := by
  rintro ⟨m, hm, hit⟩ bridge
  exact bridge m hm Erdos5.limitPointSet hit

theorem verified_bridge : H2 := by
  intro m hm S hit
  exact eventual_grid_bound m hm S hit

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3
