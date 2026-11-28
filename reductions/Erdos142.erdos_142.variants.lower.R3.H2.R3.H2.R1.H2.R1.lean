import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1
import Mathlib

/-! Adapted to the landed quasipolynomial split by @DPS0340 (PR 42205). Extremal interval descent for progression lengths at least five. The invariant and
its conversion to a density bound follow OpenAI Progressions, 3344da59991e. Thomas
Fredrickson (@thomasfredrickson) with Codex adapted the splitting to R3. The floor
induction follows Nicholas Wierenga's finite-set descent. Parent R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1
open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- In the sparse regime a surviving size invariant forces a drop in the extremal parameter. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A β T Rmin : ℝ, 0 < A ∧ 0 < β ∧ β < 1 ∧
    ∀ R ≥ Rmin, let p := fun N : ℕ => max 2 (log (2 / ((r k N : ℝ) / N)))
    ∀ N : ℕ, 2 ≤ N → 0 < r k N → T < p N → A * (p N)^β + R ≤ log (log N) →
      ∃ M : ℕ, 2 ≤ M ∧ 0 < r k M ∧ p M + 1 ≤ p N ∧ A * (p M)^β + R ≤ log (log M)

/-- At bounded parameter a finite progression-free interval has bounded log-log length. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ T : ℝ, ∃ Q : ℝ, ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    max 2 (log (2 * (N : ℝ) / (S.card : ℝ))) ≤ T → log (log (N : ℝ)) < Q

/-- Failure of the scalar invariant gives a superlinear exponent on log-log scales. -/
def H3 : Prop :=
  ∀ A β R : ℝ, 0 < A → 0 < β → β < 1 → ∃ B c : ℝ, 1 < B ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, 0 < α → α ≤ 1 →
      log (log (N : ℝ)) < A * (max 2 (log (2/α)))^β + R →
        α ≤ exp (-c * (log (log (N : ℝ)))^B)

lemma eliminate_descent {X : Type} (p : X → ℝ) (P : X → Prop)
    (hp : ∀ x, 0 ≤ p x)
    (decrease : ∀ x, P x → ∃ y, P y ∧ p y + 1 ≤ p x) :
    ∀ x, ¬ P x := by
  suffices H : ∀ n : ℕ, ∀ x, P x → ⌊p x⌋₊ = n → False from
    fun x hx ↦ H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx he
    obtain ⟨y, hy, hdrop⟩ := decrease x hx
    have hlt : ⌊p y⌋₊ < ⌊p x⌋₊ := (Nat.floor_lt (hp y)).mpr (by
      linarith [Nat.lt_floor_add_one (p x)])
    exact ih _ (by simpa only [he] using hlt) y hy rfl


theorem all_lengths : H1 → H2 → H3 → ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := by
  intro step terminal inversion
  intro k hk
  obtain ⟨A,β,T,Rmin,hA,hβ,hβ1,hstep⟩ := step k hk
  obtain ⟨Q,hQ⟩ := terminal k hk T
  let R := max Rmin Q
  let p := fun N : ℕ => max 2 (log (2 / ((r k N : ℝ) / N)))
  let I := fun N : ℕ => 2 ≤ N ∧ 0 < r k N ∧ A * (p N)^β + R ≤ log (log N)
  have hp (N : ℕ) : 0 ≤ p N := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)
  have hno := eliminate_descent p I hp (by
    rintro N ⟨hN,hr,hI⟩
    have ht : T < p N := by
      by_contra! ht
      obtain ⟨S,hS,hfree,hcard⟩ := exists_maximizer (show 1 < k by omega) N
      have hbound := hQ N S hN hS (hcard ▸ hr) ((apFree_iff (by omega)).mp hfree) (by
        simpa only [p, hcard, div_div_eq_mul_div] using ht)
      have hterm : 0 ≤ A * (p N)^β := mul_nonneg hA.le (rpow_nonneg (hp N) _)
      have hQR : Q ≤ R := le_max_right _ _
      linarith
    obtain ⟨M,hM,hrM,hdrop,hIM⟩ := hstep R (le_max_left _ _) N hN hr ht hI
    exact ⟨M,⟨hM,hrM,hIM⟩,hdrop⟩)
  obtain ⟨B,c,hB,hc,hcut⟩ := inversion A β R hA hβ hβ1
  refine ⟨B,c,hB,hc,?_⟩
  filter_upwards [hcut,eventually_ge_atTop (2:ℕ)] with N hcN hN
  by_cases hr : 0 < r k N
  · have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    obtain ⟨S,hS,_,hcard⟩ := exists_maximizer (show 1 < k by omega) N
    have hsize : r k N ≤ N := by
      rw [hcard]
      simpa using Finset.card_le_card hS
    have hf : log (log N) < A * (p N)^β + R := lt_of_not_ge fun h => hno N ⟨hN,hr,h⟩
    have h := hcN ((r k N : ℝ) / N) (by positivity)
      ((div_le_one hN').mpr (Nat.cast_le.mpr hsize)) hf
    exact (div_le_iff₀ hN').mp h |>.trans_eq (mul_comm _ _)
  · have hz : r k N = 0 := by omega
    rw [hz,Nat.cast_zero]
    positivity

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1.H2 :=
  fun s t i => fun k hk => all_lengths s t i k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1
