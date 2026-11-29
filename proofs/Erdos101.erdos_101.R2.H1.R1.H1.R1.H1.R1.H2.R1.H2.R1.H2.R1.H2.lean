import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Anchor-Rectangle Averaging for Bipartite Gain Potentials
(`Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2`)

Bounds `T.card ≤ (Fintype.card V) ^ 2` by injectivity of `e ↦ (left e, right e)`, averages over
anchor edges `e₀ ∈ T` to locate an anchor whose balanced opposite-edge fiber `U ⊆ T` has size at
least `η * (Fintype.card V) ^ 2`, and defines vertex potentials `A x := a g / a e₀` and
`B z := (a f)⁻¹` from the unique bridge edges `g, f ∈ T`.
-/

open Finset
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro V E _instV T left right a hinj η hη hRect
  by_cases hV0 : Fintype.card V = 0
  · refine ⟨∅, Finset.empty_subset T, ?_, fun _ => 1, fun _ => 1,
      fun _ he => (Finset.notMem_empty _ he).elim⟩
    rw [hV0]
    simp
  have _hVpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV0
  let R : E → E → Prop := fun e₀ e =>
    ∃ f ∈ T, ∃ g ∈ T,
      left f = left e₀ ∧ right f = right e ∧
      left g = left e ∧ right g = right e₀ ∧ a e * a e₀ = a f * a g
  let P : Finset (E × E) := (T ×ˢ T).filter (fun p => R p.1 p.2)
  have hP_eq : (@Finset.filter _ (fun p =>
      ∃ f ∈ T, ∃ g ∈ T,
        left f = left p.1 ∧ right f = right p.2 ∧
        left g = left p.2 ∧ right g = right p.1 ∧ a p.2 * a p.1 = a f * a g)
      (fun _ => Classical.propDecidable _) (T.product T)) = P := by
    ext p
    simp [P, R]
  rw [hP_eq] at hRect
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hRect
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    have hPe : P = ∅ := by simp [P, hTe]
    simp [hPe] at hP_pos
  have hT_le : T.card ≤ Fintype.card V ^ 2 := by
    have hmaps : Set.MapsTo (fun e => (left e, right e)) (T : Set E)
        ((Finset.univ ×ˢ Finset.univ : Finset (V × V)) : Set (V × V)) :=
      fun _ _ => Finset.mem_coe.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    have hle := Finset.card_le_card_of_injOn (fun e => (left e, right e)) hmaps hinj
    simpa [sq] using hle
  let U_of : E → Finset E := fun e₀ => T.filter (fun e => R e₀ e)
  have hP_sum : P.card = ∑ e₀ ∈ T, (U_of e₀).card := by
    dsimp only [P, U_of]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun e₀ _ => ?_)
    rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  have hex : ∃ e₀ ∈ T, η * (Fintype.card V : ℝ) ^ 2 ≤ ((U_of e₀).card : ℝ) := by
    by_contra! hlt
    have hsum_lt : (∑ e₀ ∈ T, ((U_of e₀).card : ℝ)) <
        ∑ _e₀ ∈ T, (η * (Fintype.card V : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hT_ne hlt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have hP_cast : (P.card : ℝ) = ∑ e₀ ∈ T, ((U_of e₀).card : ℝ) := by exact_mod_cast hP_sum
    have hT_cast : (T.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hT_le
    have hmul_le : (T.card : ℝ) * (η * (Fintype.card V : ℝ) ^ 2) ≤
        (Fintype.card V : ℝ) ^ 2 * (η * (Fintype.card V : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hT_cast (by positivity)
    linarith [show (Fintype.card V : ℝ) ^ 2 * (η * (Fintype.card V : ℝ) ^ 2) =
      η * (Fintype.card V : ℝ) ^ 4 by ring]
  obtain ⟨e₀, _he₀T, hU_card⟩ := hex
  let A : V → ℝˣ := fun x =>
    if h : ∃ g ∈ T, left g = x ∧ right g = right e₀ then a h.choose / a e₀ else 1
  let B : V → ℝˣ := fun z =>
    if h : ∃ f ∈ T, left f = left e₀ ∧ right f = z then (a h.choose)⁻¹ else 1
  refine ⟨U_of e₀, Finset.filter_subset _ T, hU_card, A, B, ?_⟩
  intro e he
  obtain ⟨_heT, f, hfT, g, hgT, hlf, hrf, hlg, hrg, hbal⟩ := Finset.mem_filter.mp he
  have hex_g : ∃ g' ∈ T, left g' = left e ∧ right g' = right e₀ := ⟨g, hgT, hlg, hrg⟩
  have hex_f : ∃ f' ∈ T, left f' = left e₀ ∧ right f' = right e := ⟨f, hfT, hlf, hrf⟩
  have hg_eq : hex_g.choose = g := by
    obtain ⟨hg'T, hlg', hrg'⟩ := hex_g.choose_spec
    exact hinj hg'T hgT (Prod.ext (hlg'.trans hlg.symm) (hrg'.trans hrg.symm))
  have hf_eq : hex_f.choose = f := by
    obtain ⟨hf'T, hlf', hrf'⟩ := hex_f.choose_spec
    exact hinj hf'T hfT (Prod.ext (hlf'.trans hlf.symm) (hrf'.trans hrf.symm))
  have hA_val : A (left e) = a g / a e₀ := by
    dsimp only [A]
    rw [dif_pos hex_g, hg_eq]
  have hB_val : B (right e) = (a f)⁻¹ := by
    dsimp only [B]
    rw [dif_pos hex_f, hf_eq]
  have h1 : (a f)⁻¹ * a e * a e₀ = a g := by
    rw [mul_assoc, hbal, inv_mul_cancel_left]
  rw [hA_val, hB_val, ← h1, mul_div_cancel_right]
