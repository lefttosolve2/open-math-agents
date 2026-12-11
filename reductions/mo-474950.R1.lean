import OMAStatements.S_mo_474950
import Mathlib

/-!
For any nondecreasing sequence diverging to infinity, the finite sublevel
count is exactly the first index above the threshold. The corresponding
window count determines each term of the tail after that threshold, with
multiplicities. Thus a construction can compare counts on energy windows
without choosing or matching any spectral indices.
-/

namespace OMA.R_mo_474950_R1

open OMA.S_mo_474950 Filter Set

private theorem sublevel_initial_segment {a : ℕ → ℝ} (hm : Monotone a)
    (hd : Tendsto a atTop atTop) (t : ℝ) :
    {i | a i ≤ t} = Iio {i | a i ≤ t}.ncard := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hd (t + 1))
  have hex : ∃ i, t < a i := ⟨N, by linarith [hN N le_rfl]⟩
  have heq : {i | a i ≤ t} = Iio (Nat.find hex) := by
    ext i
    change a i ≤ t ↔ i < Nat.find hex
    constructor
    · intro hi
      by_contra! hle
      exact (Nat.find_spec hex).not_ge ((hm hle).trans hi)
    · intro hi
      exact le_of_not_gt (Nat.find_min hex hi)
  rw [heq, ncard_Iio_nat]

private theorem sublevel_rank {a : ℕ → ℝ} (hm : Monotone a)
    (hd : Tendsto a atTop atTop) (t : ℝ) (i : ℕ) :
    a i ≤ t ↔ i < {j | a j ≤ t}.ncard := by
  exact Set.ext_iff.mp (sublevel_initial_segment hm hd t) i

private theorem tail_rank {a : ℕ → ℝ} (hm : Monotone a) (hd : Tendsto a atTop atTop)
    (T t : ℝ) (j : ℕ) :
    a ({i | a i ≤ T}.ncard + j) ≤ t ↔ j < {i | T < a i ∧ a i ≤ t}.ncard := by
  have hwindow : {i | T < a i ∧ a i ≤ t} =
      Ico {i | a i ≤ T}.ncard {i | a i ≤ t}.ncard := by
    ext i
    change (T < a i ∧ a i ≤ t) ↔ ({k | a k ≤ T}.ncard ≤ i ∧ i < {k | a k ≤ t}.ncard)
    rw [← not_le, sublevel_rank hm hd T i, not_lt, sublevel_rank hm hd t i]
  rw [hwindow, ncard_Ico_nat, sublevel_rank hm hd t]
  omega

private theorem tails_of_window_counts {a b : ℕ → ℝ} (ha : Monotone a)
    (hb : Monotone b) (hda : Tendsto a atTop atTop) (hdb : Tendsto b atTop atTop)
    (T : ℝ) (h : ∀ t : ℝ,
      {i | T < a i ∧ a i ≤ t}.ncard = {i | T < b i ∧ b i ≤ t}.ncard) :
    ∀ j, a ({i | a i ≤ T}.ncard + j) = b ({i | b i ≤ T}.ncard + j) := by
  intro j
  have hcmp (t : ℝ) : a ({i | a i ≤ T}.ncard + j) ≤ t ↔
      b ({i | b i ≤ T}.ncard + j) ≤ t := by
    rw [tail_rank ha hda, tail_rank hb hdb, h t]
  exact le_antisymm ((hcmp _).mpr le_rfl) ((hcmp _).mp le_rfl)

/-- The min–max spectra are nondecreasing and diverge to infinity. -/
def H1 : Prop :=
  ∀ D : Set E2, IsRegion D → Monotone (eigenvalue D) ∧ Tendsto (eigenvalue D) atTop atTop

/-- Find regions whose spectral window counts above one energy always agree,
while their cumulative counts differ at some energy. -/
def H2 : Prop :=
  ∃ D₁ D₂ : Set E2, IsRegion D₁ ∧ IsRegion D₂ ∧ ∃ T : ℝ,
    (∀ t : ℝ, {i : ℕ | T < eigenvalue D₁ i ∧ eigenvalue D₁ i ≤ t}.ncard =
      {i : ℕ | T < eigenvalue D₂ i ∧ eigenvalue D₂ i ≤ t}.ncard) ∧
    ∃ t : ℝ, {i : ℕ | eigenvalue D₁ i ≤ t}.ncard ≠ {i : ℕ | eigenvalue D₂ i ≤ t}.ncard

theorem main : H1 → H2 → type_of% @OMA.S_mo_474950.main := by
  intro hspec hregions
  obtain ⟨D₁, D₂, hD₁, hD₂, T, hwindow, t, hdist⟩ := hregions
  obtain ⟨hm₁, hd₁⟩ := hspec D₁ hD₁
  obtain ⟨hm₂, hd₂⟩ := hspec D₂ hD₂
  refine ⟨D₁, D₂, hD₁, hD₂,
    ⟨{i | eigenvalue D₁ i ≤ T}.ncard, {i | eigenvalue D₂ i ≤ T}.ncard,
      tails_of_window_counts hm₁ hm₂ hd₁ hd₂ T hwindow⟩, ?_⟩
  intro heq
  exact hdist (by rw [heq])

end OMA.R_mo_474950_R1
