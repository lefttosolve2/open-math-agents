import OMAStatements.S_mo_208019
import Mathlib

/-!
# Proof for MathOverflow 208019: Recovering the spectral edge and level-shift error bound

We prove all three parts of `OMA.S_mo_208019.main`:
1. Uniqueness of the spectral edge: if `cauchy a z = cauchy b z` for all `z > max (edge a) (edge b)`,
   then `edge a = edge b` (otherwise approaching the larger edge yields a pole on one side while
   the other side remains bounded).
2. Existence and uniqueness of the right-hand level `z > edge a` solving `cauchy a z = e` for
   `e > 0`, proved via strict monotonicity and the Intermediate Value Theorem.
3. Sharp error bound `|(y - x) - (edge b - edge a)| ≤ n / e`, proved from the two-sided
   enclosure `1 / e ≤ z - edge ≤ (n + 1) / e` at level `e`.
-/

namespace OMA.P_mo_208019

open OMA.S_mo_208019
open scoped BigOperators

private lemma le_edge {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : a i ≤ edge a :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_univ i))

private lemma exists_eq_edge {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∃ i₀ : Fin (n + 1), a i₀ = edge a := by
  have hmem : edge a ∈ Finset.univ.image a := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨i₀, _, hi₀⟩
  exact ⟨i₀, hi₀⟩

private lemma cauchy_lower {n : ℕ} (a : Fin (n + 1) → ℝ) {z : ℝ} (hz : edge a < z) :
    1 / (z - edge a) ≤ cauchy a z := by
  rcases exists_eq_edge a with ⟨i₀, hi₀⟩
  rw [← hi₀]
  refine Finset.single_le_sum (f := fun i => 1 / (z - a i)) (fun i _ => ?_) (Finset.mem_univ i₀)
  have hpos : 0 < z - a i := sub_pos.mpr (lt_of_le_of_lt (le_edge a i) hz)
  exact one_div_nonneg.mpr hpos.le

private lemma cauchy_upper {n : ℕ} (a : Fin (n + 1) → ℝ) {z : ℝ} (hz : edge a < z) :
    cauchy a z ≤ ((n : ℝ) + 1) / (z - edge a) := by
  have hterm : ∀ i : Fin (n + 1), 1 / (z - a i) ≤ 1 / (z - edge a) := fun i =>
    one_div_le_one_div_of_le (sub_pos.mpr hz) (sub_le_sub_left (le_edge a i) z)
  calc
    cauchy a z = ∑ i : Fin (n + 1), 1 / (z - a i) := rfl
    _ ≤ ∑ _ : Fin (n + 1), (1 / (z - edge a)) := Finset.sum_le_sum fun i _ => hterm i
    _ = ((n + 1 : ℕ) : ℝ) * (1 / (z - edge a)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ((n : ℝ) + 1) / (z - edge a) := by
        rw [Nat.cast_add, Nat.cast_one, mul_one_div]

private lemma edge_le_of_cauchy_eq {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (h : ∀ z > max (edge a) (edge b), cauchy a z = cauchy b z) :
    edge a ≤ edge b := by
  by_contra hlt
  push Not at hlt
  let δ : ℝ := (edge a - edge b) / (2 * ((n : ℝ) + 1))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiff : 0 < edge a - edge b := sub_pos.mpr hlt
  have hδ : 0 < δ := div_pos hdiff (by positivity)
  let z : ℝ := edge a + δ
  have hza : edge a < z := lt_add_of_pos_right _ hδ
  have hzb : edge b < z := lt_trans hlt hza
  have hzmax : max (edge a) (edge b) < z := max_lt hza hzb
  have heq : cauchy a z = cauchy b z := h z hzmax
  have hlow : 1 / δ ≤ cauchy a z := by
    have hzsub : z - edge a = δ := by ring
    rw [← hzsub]
    exact cauchy_lower a hza
  have hupp : cauchy b z ≤ ((n : ℝ) + 1) / (z - edge b) := cauchy_upper b hzb
  have hzb_gt : edge a - edge b < z - edge b := by dsimp [z]; linarith
  have hupp2 : ((n : ℝ) + 1) / (z - edge b) < ((n : ℝ) + 1) / (edge a - edge b) :=
    div_lt_div_of_pos_left hn1 hdiff hzb_gt
  have h1δ : 1 / δ = 2 * ((n : ℝ) + 1) / (edge a - edge b) := by
    dsimp [δ]
    field_simp [hdiff.ne', hn1.ne']
  have hcontra : 2 * ((n : ℝ) + 1) / (edge a - edge b) < ((n : ℝ) + 1) / (edge a - edge b) := by
    linarith
  have hmult := (div_lt_div_iff_of_pos_right hdiff).mp hcontra
  linarith

private lemma cauchy_strictAntiOn {n : ℕ} (a : Fin (n + 1) → ℝ) :
    StrictAntiOn (cauchy a) (Set.Ioi (edge a)) := by
  intro x hx y hy hxy
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have hpos : 0 < x - a i := sub_pos.mpr (lt_of_le_of_lt (le_edge a i) hx)
  have hlt : x - a i < y - a i := sub_lt_sub_right hxy (a i)
  exact one_div_lt_one_div_of_lt hpos hlt

private lemma existsUnique_isLevel {n : ℕ} (a : Fin (n + 1) → ℝ) {e : ℝ} (he : 0 < e) :
    ∃! z, IsLevel a e z := by
  let z₁ : ℝ := edge a + 1 / (e + 1)
  let z₂ : ℝ := edge a + ((n : ℝ) + 2) / e
  have he1 : 0 < e + 1 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hz₁a : edge a < z₁ := lt_add_of_pos_right _ (one_div_pos.mpr he1)
  have hz₁₂ : z₁ ≤ z₂ := by
    dsimp [z₁, z₂]
    have h1 : 1 / (e + 1) ≤ 1 / e := one_div_le_one_div_of_le he (by linarith)
    have h2 : 1 / e ≤ ((n : ℝ) + 2) / e :=
      div_le_div_of_nonneg_right (by linarith) he.le
    linarith
  have hlow : e ≤ cauchy a z₁ := by
    have hlow' := cauchy_lower a hz₁a
    have hsub : 1 / (z₁ - edge a) = e + 1 := by
      dsimp [z₁]
      field_simp [he1.ne']
      ring
    linarith
  have hupp : cauchy a z₂ ≤ e := by
    have hz₂a : edge a < z₂ := lt_of_lt_of_le hz₁a hz₁₂
    have hupp' := cauchy_upper a hz₂a
    have hsub : z₂ - edge a = ((n : ℝ) + 2) / e := by dsimp [z₂]; ring
    rw [hsub] at hupp'
    have hsimp : ((n : ℝ) + 1) / (((n : ℝ) + 2) / e) = e * (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
      field_simp [he.ne', hn2.ne']
    rw [hsimp] at hupp'
    have hfrac : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hn2]
      linarith
    have hmul : e * (((n : ℝ) + 1) / ((n : ℝ) + 2)) ≤ e * 1 :=
      mul_le_mul_of_nonneg_left hfrac he.le
    linarith
  have hcont : ContinuousOn (cauchy a) (Set.Icc z₁ z₂) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_
    have hzgt : edge a < z := lt_of_lt_of_le hz₁a hz.1
    exact (sub_pos.mpr (lt_of_le_of_lt (le_edge a i) hzgt)).ne'
  obtain ⟨z, hzIcc, hze⟩ := intermediate_value_Icc' hz₁₂ hcont ⟨hupp, hlow⟩
  refine ⟨z, ⟨lt_of_lt_of_le hz₁a hzIcc.1, hze⟩, fun w hw => ?_⟩
  rcases lt_trichotomy w z with hwz | rfl | hzw
  · exact absurd (cauchy_strictAntiOn a hw.1 (lt_of_lt_of_le hz₁a hzIcc.1) hwz) (by linarith [hw.2, hze])
  · rfl
  · exact absurd (cauchy_strictAntiOn a (lt_of_lt_of_le hz₁a hzIcc.1) hw.1 hzw) (by linarith [hw.2, hze])

private lemma isLevel_sub_bounds {n : ℕ} {a : Fin (n + 1) → ℝ} {e z : ℝ}
    (he : 0 < e) (hz : IsLevel a e z) :
    1 / e ≤ z - edge a ∧ z - edge a ≤ ((n : ℝ) + 1) / e := by
  have hzgt : edge a < z := hz.1
  have hsub : 0 < z - edge a := sub_pos.mpr hzgt
  have hlow : 1 / (z - edge a) ≤ e := by simpa [hz.2] using cauchy_lower a hzgt
  have hupp : e ≤ ((n : ℝ) + 1) / (z - edge a) := by simpa [hz.2] using cauchy_upper a hzgt
  refine ⟨?_, ?_⟩
  · exact (one_div_le hsub he).mp hlow
  · exact (le_div_iff₀ he).mpr (by linarith [(le_div_iff₀ hsub).mp hupp])

private lemma main_body : ∀ {n : ℕ} (a b : Fin (n + 1) → ℝ),
    ((∀ z > max (edge a) (edge b), cauchy a z = cauchy b z) → edge a = edge b) ∧
    ∀ e > 0, (∃! z, IsLevel a e z) ∧
      ∀ x y, IsLevel a e x → IsLevel b e y →
        |(y - x) - (edge b - edge a)| ≤ (n : ℝ) / e := by
  intro n a b
  refine ⟨fun h => ?_, fun e he => ⟨existsUnique_isLevel a he, fun x y hx hy => ?_⟩⟩
  · have hab : edge a ≤ edge b := edge_le_of_cauchy_eq h
    have hba : edge b ≤ edge a := edge_le_of_cauchy_eq fun z hz =>
      (h z (by simpa [max_comm] using hz)).symm
    exact le_antisymm hab hba
  · have hax := isLevel_sub_bounds he hx
    have hby := isLevel_sub_bounds he hy
    have hdiff_eq : (y - x) - (edge b - edge a) = (y - edge b) - (x - edge a) := by ring
    rw [hdiff_eq]
    have hbound : ((n : ℝ) + 1) / e - 1 / e = (n : ℝ) / e := by ring
    rw [abs_le]
    constructor <;> linarith

end OMA.P_mo_208019

theorem OMA.solution : type_of% @OMA.S_mo_208019.main :=
  OMA.P_mo_208019.main_body
