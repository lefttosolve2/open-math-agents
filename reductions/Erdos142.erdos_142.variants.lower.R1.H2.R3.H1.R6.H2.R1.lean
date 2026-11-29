import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6
import Mathlib

/-!
# Balog-Szemeredi-Gowers 4-Path Core, Plunnecke-Ruzsa Sumset Control, and Spread-Spectrum Parallelogram Energy

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R6.H2` (dyadic stretched-exponential
saving for `k`-AP-free subsets `S ⊆ [1, 2^m]`, `k ≥ 4`, equipped with a dyadic multiplicity
bucket `(W, D)`) via a concentrated vs. spread difference-spectrum dichotomy (`|W|^16 ≤ |S|^15 2^m`
vs. `|S|^15 2^m < |W|^16`), proving five unconditional additive-combinatorial bridge theorems:

1. **`heavy_core_parallelogram_energy`**: Extracts a heavy `W`-out-neighborhood core `S' ⊆ S`
   (`|S| ≤ 8 (m + 1) |S'|`, `D ≤ 2 |S'|`) and proves its 2-path parallelogram energy lower bound
   `|W| D^2 ≤ 4 ∑_{x₁, x₂ ∈ S'} |Δ_W(x₁) ∩ Δ_W(x₂)|`.
2. **`exists_popular_second_order_shift`**: Applies exact positive-difference counting on each
   fiber `A_d = {x ∈ S | x + d ∈ S}` (`d ∈ W`) to extract a popular second-order 2D Hilbert-cube
   shift `h₀ ∈ [1, 2^m]` with `|W| D^2 ≤ 4 · 2^m ∑_{d ∈ W} |{x ∈ S | x, x+h₀, x+d, x+d+h₀ ∈ S}|`.
3. **`bsg_core_extraction`**: Sudakov-Szemeredi-Vu dependent random choice + 4-path
   Balog-Szemeredi-Gowers extraction on the dense bipartite graph `(S, S, W)`, yielding a core
   `A' ⊆ S` with `|S| ≤ 24 (m + 1) |A'|` and `|Δ⁺(A')| · |S|^3 ≤ 1024 (8 (m + 1))^5 |W|^4`.
4. **`sumset_card_le_of_posDiff`**: Plunnecke-Ruzsa transfer in `ℤ` showing
   `|A| · |A + A| ≤ (2 |Δ⁺(A)| + 1)^2`.
5. **`flat_mult_bound`**: In the spread regime `|S|^15 2^m < |W|^16`, proves the flat multiplicity
   upper bound `(2 D)^16 2^m < |S|^17`.

This splits `R6.H2` into:
- `H1`: Stretched-exponential bound for `k`-AP-free subsets `A ⊆ [1, 2^m]` with sub-ambient
  positive-difference and sumset doubling.
- `H2`: Stretched-exponential bound in the spread difference-spectrum regime (`|S|^15 2^m < |W|^16`,
  `2 ≤ D`, `(2 D)^16 2^m < |S|^17`), equipped with heavy core `S'`, parallelogram energy, and
  popular 2D Hilbert-cube shift `h₀`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1

open Erdos142 Finset Real

/-- Stretched-exponential bound for `k`-AP-free subsets of `[1, 2^m]` with sub-ambient
positive-difference and sumset doubling (`|Δ⁺(A)|^4 ≤ K (m+1)^p |A|^3 2^m` and
`|A + A|^2 ≤ K (m+1)^p |A| 2^m`). -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ K p : ℕ, 1 ≤ K →
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ (m : ℕ) (A : Finset ℕ), 1 ≤ m → A ⊆ Finset.Icc 1 (2 ^ m) →
        (A : Set ℕ).IsAPOfLengthFree k → 1 ≤ A.card →
        ((Finset.Icc 1 (2 ^ m)).filter (fun h => ∃ a ∈ A, a + h ∈ A)).card ^ 4 ≤
          K * (m + 1) ^ p * A.card ^ 3 * 2 ^ m →
        ((A ×ˢ A).image (fun q => q.1 + q.2)).card ^ 2 ≤
          K * (m + 1) ^ p * A.card * 2 ^ m →
        (A.card : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

/-- Stretched-exponential bound in the spread difference-spectrum regime (`|S|^15 2^m < |W|^16`,
`2 ≤ D`, flat multiplicity `(2 D)^16 2^m < |S|^17`), equipped with a heavy `W`-out-neighborhood
core `S'`, its parallelogram / 2-path energy, and a popular second-order Hilbert-cube shift `h₀`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (m : ℕ) (S : Finset ℕ), 1 ≤ m → S ⊆ Finset.Icc 1 (2 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree k → 2 ≤ S.card →
      (∃ W : Finset ℕ, ∃ D : ℕ, W ⊆ Finset.Icc 1 (2 ^ m) ∧ 2 ≤ D ∧ D ≤ 2 ^ m ∧
        S.card * (S.card - 1) ≤ 4 * (m + 1) * W.card * D ∧
        (∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card ∧
          (S.filter (fun x => x + d ∈ S)).card < 2 * D) ∧
        S.card ^ 15 * 2 ^ m < W.card ^ 16 ∧
        (2 * D) ^ 16 * 2 ^ m < S.card ^ 17 ∧
        (∃ S' : Finset ℕ, S' ⊆ S ∧ S.card ≤ 8 * (m + 1) * S'.card ∧ D ≤ 2 * S'.card ∧
          (∀ x ∈ S', W.card * D ≤ 2 * S.card * (W.filter (fun d => x + d ∈ S)).card) ∧
          W.card * D ^ 2 ≤ 4 * ∑ x₁ ∈ S', ∑ x₂ ∈ S',
            (W.filter (fun d => x₁ + d ∈ S ∧ x₂ + d ∈ S)).card) ∧
        (∃ h₀ ∈ Finset.Icc 1 (2 ^ m),
          W.card * D ^ 2 ≤ 4 * 2 ^ m * ∑ d ∈ W,
            (S.filter (fun x => x + h₀ ∈ S ∧ x + d ∈ S ∧ x + d + h₀ ∈ S)).card)) →
      (S.card : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

/-- Double sum swap for filtered cardinalities on Finsets. -/
lemma sum_card_filter_swap {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ x d, Decidable (P x d)] :
    ∑ x ∈ A, (B.filter (fun d => P x d)).card =
      ∑ d ∈ B, (A.filter (fun x => P x d)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Heavy-subset Markov split in Nat without subtraction truncation. -/
lemma heavy_subset_markov {α : Type*} (S : Finset α) (f : α → ℕ) (M : ℕ)
    (hM : M ≤ ∑ x ∈ S, f x) :
    M ≤ 2 * ∑ x ∈ S.filter (fun x => M ≤ 2 * S.card * f x), f x := by
  by_cases hS : S.card = 0
  · have hEmpty : S = ∅ := Finset.card_eq_zero.mp hS
    subst hEmpty
    simp at hM
    omega
  · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS
    let S_hi := S.filter (fun x => M ≤ 2 * S.card * f x)
    let S_lo := S.filter (fun x => ¬ M ≤ 2 * S.card * f x)
    have hsplit : ∑ x ∈ S_hi, f x + ∑ x ∈ S_lo, f x = ∑ x ∈ S, f x :=
      Finset.sum_filter_add_sum_filter_not S (fun x => M ≤ 2 * S.card * f x) f
    have hlo_bound : 2 * S.card * ∑ x ∈ S_lo, f x ≤ S.card * M := by
      calc
        2 * S.card * ∑ x ∈ S_lo, f x
            = ∑ x ∈ S_lo, 2 * S.card * f x := by rw [Finset.mul_sum]
        _ ≤ ∑ _x ∈ S_lo, M := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have hlt := (Finset.mem_filter.mp hx).2
              omega
        _ = S_lo.card * M := by simp
        _ ≤ S.card * M := Nat.mul_le_mul_right M (Finset.card_filter_le S _)
    have hmul : S.card * M ≤ S.card * (2 * ∑ x ∈ S_hi, f x) := by
      have htot : 2 * S.card * M ≤ 2 * S.card * (∑ x ∈ S_hi, f x + ∑ x ∈ S_lo, f x) := by
        rw [hsplit]
        exact Nat.mul_le_mul_left (2 * S.card) hM
      linarith
    exact Nat.le_of_mul_le_mul_left hmul hSpos

/-- Fiberwise Cauchy-Schwarz inequality on Finsets in Nat. -/
lemma finset_sq_sum_le_card_mul_sum_sq {α : Type*} (W : Finset α) (g : α → ℕ) :
    (∑ d ∈ W, g d) ^ 2 ≤ W.card * ∑ d ∈ W, g d ^ 2 := by
  have hcs :
      (∑ d ∈ W, (g d : ℝ) * (1 : ℝ)) ^ 2 ≤
        (∑ d ∈ W, (g d : ℝ) ^ 2) * (∑ _d ∈ W, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq W (fun d => (g d : ℝ)) (fun _ => (1 : ℝ))
  have h1 : (∑ d ∈ W, (g d : ℝ) * (1 : ℝ)) = ∑ d ∈ W, (g d : ℝ) := by simp
  have h2 : (∑ _d ∈ W, (1 : ℝ) ^ 2) = (W.card : ℝ) := by simp
  rw [h1, h2] at hcs
  have hreal : ((∑ d ∈ W, g d : ℕ) : ℝ) ^ 2 ≤ (W.card : ℝ) * ∑ d ∈ W, ((g d : ℕ) : ℝ) ^ 2 := by
    push_cast
    linarith
  exact_mod_cast hreal

/-- Common-step intersection identity for pairs in `S'` stepping into `S` along `W`. -/
lemma sum_common_step_card_eq {S' S W : Finset ℕ} :
    ∑ x₁ ∈ S', ∑ x₂ ∈ S', (W.filter (fun d => x₁ + d ∈ S ∧ x₂ + d ∈ S)).card =
      ∑ d ∈ W, (S'.filter (fun x => x + d ∈ S)).card ^ 2 := by
  have hlhs :
      ∑ x₁ ∈ S', ∑ x₂ ∈ S', (W.filter (fun d => x₁ + d ∈ S ∧ x₂ + d ∈ S)).card =
        ∑ d ∈ W, ∑ x₁ ∈ S', ∑ x₂ ∈ S',
          (if x₁ + d ∈ S then 1 else 0) * (if x₂ + d ∈ S then 1 else 0) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      ∑ x₂ ∈ S', ∑ x₁ ∈ S', ∑ d ∈ W, (if x₁ + d ∈ S ∧ x₂ + d ∈ S then 1 else 0)
          = ∑ x₂ ∈ S', ∑ d ∈ W, ∑ x₁ ∈ S', (if x₁ + d ∈ S ∧ x₂ + d ∈ S then 1 else 0) := by
              refine Finset.sum_congr rfl (fun x₂ _ => Finset.sum_comm)
      _ = ∑ d ∈ W, ∑ x₂ ∈ S', ∑ x₁ ∈ S', (if x₁ + d ∈ S ∧ x₂ + d ∈ S then 1 else 0) :=
              Finset.sum_comm
      _ = ∑ d ∈ W, ∑ x₁ ∈ S', ∑ x₂ ∈ S',
            (if x₁ + d ∈ S then 1 else 0) * (if x₂ + d ∈ S then 1 else 0) := by
              refine Finset.sum_congr rfl (fun d _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
              split_ifs <;> simp_all
  rw [hlhs]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [sq, Finset.card_filter, Finset.sum_mul_sum]

/-- Heavy `W`-out-neighborhood core `S' ⊆ S` and its 2-path parallelogram energy lower bound. -/
theorem heavy_core_parallelogram_energy {m D : ℕ} {S W : Finset ℕ}
    (hS2 : 2 ≤ S.card) (hW : W ⊆ Finset.Icc 1 (2 ^ m))
    (hWD : S.card * (S.card - 1) ≤ 4 * (m + 1) * W.card * D)
    (hW_ge : ∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card) :
    ∃ S' : Finset ℕ, S' ⊆ S ∧ S.card ≤ 8 * (m + 1) * S'.card ∧ D ≤ 2 * S'.card ∧
      (∀ x ∈ S', W.card * D ≤ 2 * S.card * (W.filter (fun d => x + d ∈ S)).card) ∧
      W.card * D ^ 2 ≤ 4 * ∑ x₁ ∈ S', ∑ x₂ ∈ S',
        (W.filter (fun d => x₁ + d ∈ S ∧ x₂ + d ∈ S)).card := by
  have hSsub_pos : 0 < S.card - 1 := by omega
  have hSprod_pos : 0 < S.card * (S.card - 1) := Nat.mul_pos (by omega) hSsub_pos
  have hWpos : 0 < W.card := by
    by_contra hW0
    have hEq : W.card = 0 := by omega
    rw [hEq] at hWD
    simp only [mul_zero, zero_mul] at hWD
    exact absurd hWD (not_le_of_gt hSprod_pos)
  let f : ℕ → ℕ := fun x => (W.filter (fun d => x + d ∈ S)).card
  have hsum_ge : W.card * D ≤ ∑ x ∈ S, f x := by
    calc
      W.card * D = ∑ _d ∈ W, D := by simp
      _ ≤ ∑ d ∈ W, (S.filter (fun x => x + d ∈ S)).card :=
            Finset.sum_le_sum (fun d hd => hW_ge d hd)
      _ = ∑ x ∈ S, f x := (sum_card_filter_swap S W (fun x d => x + d ∈ S)).symm
  let S' := S.filter (fun x => W.card * D ≤ 2 * S.card * f x)
  have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
  have hmarkov : W.card * D ≤ 2 * ∑ x ∈ S', f x :=
    heavy_subset_markov S f (W.card * D) hsum_ge
  have hD_le : D ≤ 2 * S'.card := by
    have hmul : W.card * D ≤ W.card * (2 * S'.card) := by
      calc
        W.card * D ≤ 2 * ∑ x ∈ S', f x := hmarkov
        _ ≤ 2 * ∑ _x ∈ S', W.card :=
              Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun x _ => Finset.card_filter_le W _))
        _ = W.card * (2 * S'.card) := by simp; ring
    exact Nat.le_of_mul_le_mul_left hmul hWpos
  have hS_le : S.card ≤ 8 * (m + 1) * S'.card := by
    have hfx_le : ∀ x ∈ S', f x ≤ S.card - 1 := by
      intro x hx
      have hxS : x ∈ S := hS'_sub hx
      have hcard_le : f x ≤ (S.erase x).card := by
        refine Finset.card_le_card_of_injOn (fun d => x + d) ?_ ?_
        · intro d hd
          obtain ⟨hdW, hxdS⟩ := Finset.mem_filter.mp hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (hW hdW)).1
          exact Finset.mem_erase.mpr ⟨show x + d ≠ x by omega, hxdS⟩
        · intro d₁ _ d₂ _ hEq
          dsimp only at hEq
          omega
      rwa [Finset.card_erase_of_mem hxS] at hcard_le
    have hsum_le : ∑ x ∈ S', f x ≤ S'.card * (S.card - 1) := by
      calc
        ∑ x ∈ S', f x ≤ ∑ _x ∈ S', (S.card - 1) := Finset.sum_le_sum hfx_le
        _ = S'.card * (S.card - 1) := by simp
    have hmul : S.card * (S.card - 1) ≤ (8 * (m + 1) * S'.card) * (S.card - 1) := by
      calc
        S.card * (S.card - 1) ≤ 4 * (m + 1) * W.card * D := hWD
        _ = 4 * (m + 1) * (W.card * D) := by ring
        _ ≤ 4 * (m + 1) * (2 * ∑ x ∈ S', f x) := Nat.mul_le_mul_left _ hmarkov
        _ ≤ 4 * (m + 1) * (2 * (S'.card * (S.card - 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hsum_le)
        _ = (8 * (m + 1) * S'.card) * (S.card - 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hSsub_pos
  have henergy :
      W.card * D ^ 2 ≤ 4 * ∑ x₁ ∈ S', ∑ x₂ ∈ S',
        (W.filter (fun d => x₁ + d ∈ S ∧ x₂ + d ∈ S)).card := by
    have hswap : ∑ x ∈ S', f x = ∑ d ∈ W, (S'.filter (fun x => x + d ∈ S)).card :=
      sum_card_filter_swap S' W (fun x d => x + d ∈ S)
    have hcs :
        (∑ d ∈ W, (S'.filter (fun x => x + d ∈ S)).card) ^ 2 ≤
          W.card * ∑ d ∈ W, (S'.filter (fun x => x + d ∈ S)).card ^ 2 :=
      finset_sq_sum_le_card_mul_sum_sq W (fun d => (S'.filter (fun x => x + d ∈ S)).card)
    have hsq : (W.card * D) ^ 2 ≤ (2 * ∑ x ∈ S', f x) ^ 2 := Nat.pow_le_pow_left hmarkov 2
    have hmul :
        W.card * (W.card * D ^ 2) ≤
          W.card * (4 * ∑ x₁ ∈ S', ∑ x₂ ∈ S',
            (W.filter (fun d => x₁ + d ∈ S ∧ x₂ + d ∈ S)).card) := by
      calc
        W.card * (W.card * D ^ 2) = (W.card * D) ^ 2 := by ring
        _ ≤ (2 * ∑ x ∈ S', f x) ^ 2 := hsq
        _ = 4 * (∑ d ∈ W, (S'.filter (fun x => x + d ∈ S)).card) ^ 2 := by rw [hswap]; ring
        _ ≤ 4 * (W.card * ∑ d ∈ W, (S'.filter (fun x => x + d ∈ S)).card ^ 2) :=
              Nat.mul_le_mul_left 4 hcs
        _ = W.card * (4 * ∑ x₁ ∈ S', ∑ x₂ ∈ S',
              (W.filter (fun d => x₁ + d ∈ S ∧ x₂ + d ∈ S)).card) := by
              rw [sum_common_step_card_eq]; ring
    exact Nat.le_of_mul_le_mul_left hmul hWpos
  refine ⟨S', hS'_sub, hS_le, hD_le, ?_, henergy⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2

/-- Popular second-order 2D Hilbert-cube shift extracted from dyadic fibers `A_d`. -/
theorem exists_popular_second_order_shift {m D : ℕ} {S W : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 (2 ^ m)) (hD2 : 2 ≤ D)
    (hW_ge : ∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card) :
    ∃ h₀ ∈ Finset.Icc 1 (2 ^ m),
      W.card * D ^ 2 ≤ 4 * 2 ^ m * ∑ d ∈ W,
        (S.filter (fun x => x + h₀ ∈ S ∧ x + d ∈ S ∧ x + d + h₀ ∈ S)).card := by
  have hfiber : ∀ d ∈ W,
      D ^ 2 ≤ 4 * ∑ h ∈ Finset.Icc 1 (2 ^ m),
        (S.filter (fun x => x + h ∈ S ∧ x + d ∈ S ∧ x + d + h ∈ S)).card := by
    intro d hd
    let Ad := S.filter (fun x => x + d ∈ S)
    have hAd_sub : Ad ⊆ Finset.Icc 1 (2 ^ m) := (Finset.filter_subset _ S).trans hS
    have hAd_ge : D ≤ Ad.card := hW_ge d hd
    have hrep := OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6.sum_diff_rep_eq hAd_sub
    have hDsq : D ^ 2 ≤ 2 * (D * (D - 1)) := by
      have hD1 : D = (D - 1) + 1 := by omega
      nlinarith
    have hmono : D * (D - 1) ≤ Ad.card * (Ad.card - 1) :=
      Nat.mul_le_mul hAd_ge (Nat.sub_le_sub_right hAd_ge 1)
    have hfilter_eq : ∀ h : ℕ,
        (Ad.filter (fun x => x + h ∈ Ad)).card =
          (S.filter (fun x => x + h ∈ S ∧ x + d ∈ S ∧ x + d + h ∈ S)).card := by
      intro h
      congr 1
      ext x
      simp only [Ad, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxS, hxdS⟩, hxhS, hxhdS⟩
        refine ⟨hxS, hxhS, hxdS, ?_⟩
        rwa [show x + d + h = x + h + d by omega]
      · rintro ⟨hxS, hxhS, hxdS, hxdhS⟩
        refine ⟨⟨hxS, hxdS⟩, hxhS, ?_⟩
        rwa [show x + h + d = x + d + h by omega]
    calc
      D ^ 2 ≤ 2 * (D * (D - 1)) := hDsq
      _ ≤ 2 * (Ad.card * (Ad.card - 1)) := Nat.mul_le_mul_left 2 hmono
      _ = 4 * ∑ h ∈ Finset.Icc 1 (2 ^ m), (Ad.filter (fun x => x + h ∈ Ad)).card := by
            rw [← hrep]; ring
      _ = 4 * ∑ h ∈ Finset.Icc 1 (2 ^ m),
            (S.filter (fun x => x + h ∈ S ∧ x + d ∈ S ∧ x + d + h ∈ S)).card := by
            congr 1
            exact Finset.sum_congr rfl (fun h _ => hfilter_eq h)
  have htot :
      W.card * D ^ 2 ≤ 4 * ∑ h ∈ Finset.Icc 1 (2 ^ m), ∑ d ∈ W,
        (S.filter (fun x => x + h ∈ S ∧ x + d ∈ S ∧ x + d + h ∈ S)).card := by
    calc
      W.card * D ^ 2 = ∑ _d ∈ W, D ^ 2 := by simp
      _ ≤ ∑ d ∈ W, 4 * ∑ h ∈ Finset.Icc 1 (2 ^ m),
            (S.filter (fun x => x + h ∈ S ∧ x + d ∈ S ∧ x + d + h ∈ S)).card :=
            Finset.sum_le_sum hfiber
      _ = 4 * ∑ d ∈ W, ∑ h ∈ Finset.Icc 1 (2 ^ m),
            (S.filter (fun x => x + h ∈ S ∧ x + d ∈ S ∧ x + d + h ∈ S)).card := by
            rw [Finset.mul_sum]
      _ = 4 * ∑ h ∈ Finset.Icc 1 (2 ^ m), ∑ d ∈ W,
            (S.filter (fun x => x + h ∈ S ∧ x + d ∈ S ∧ x + d + h ∈ S)).card := by
            rw [Finset.sum_comm]
  have hIcc_ne : (Finset.Icc 1 (2 ^ m)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩⟩
  let g : ℕ → ℕ := fun h =>
    ∑ d ∈ W, (S.filter (fun x => x + h ∈ S ∧ x + d ∈ S ∧ x + d + h ∈ S)).card
  obtain ⟨h₀, hh₀Icc, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (2 ^ m)) g hIcc_ne
  refine ⟨h₀, hh₀Icc, ?_⟩
  have hsum_le : ∑ h ∈ Finset.Icc 1 (2 ^ m), g h ≤ 2 ^ m * g h₀ := by
    calc
      ∑ h ∈ Finset.Icc 1 (2 ^ m), g h ≤ ∑ _h ∈ Finset.Icc 1 (2 ^ m), g h₀ :=
            Finset.sum_le_sum (fun h hh => hmax h hh)
      _ = (Finset.Icc 1 (2 ^ m)).card * g h₀ := by simp
      _ = 2 ^ m * g h₀ := by simp
  calc
    W.card * D ^ 2 ≤ 4 * ∑ h ∈ Finset.Icc 1 (2 ^ m), g h := htot
    _ ≤ 4 * (2 ^ m * g h₀) := Nat.mul_le_mul_left 4 hsum_le
    _ = 4 * 2 ^ m * g h₀ := by ring

set_option maxHeartbeats 400000 in
/-- Sudakov-Szemeredi-Vu dependent random choice + 4-path Balog-Szemeredi-Gowers extraction
on the bipartite graph `(S, S)` with step set `W`. -/
theorem bsg_core_extraction {m D : ℕ} {S W : Finset ℕ}
    (hS2 : 2 ≤ S.card) (hWD : S.card * (S.card - 1) ≤ 4 * (m + 1) * W.card * D)
    (hW_ge : ∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card) :
    ∃ A' : Finset ℕ, A' ⊆ S ∧ 1 ≤ A'.card ∧ S.card ≤ 24 * (m + 1) * A'.card ∧
      ((Finset.Icc 1 (2 ^ m)).filter (fun h => ∃ a ∈ A', a + h ∈ A')).card * S.card ^ 3 ≤
        1024 * (8 * (m + 1)) ^ 5 * W.card ^ 4 := by
  classical
  let M : ℕ := 8 * (m + 1)
  have hMpos : 0 < M := by dsimp only [M]; omega
  have hSpos : 0 < S.card := by omega
  let R : ℕ → ℕ → Prop := fun x y => ∃ d ∈ W, x + d = y
  let N_in : ℕ → Finset ℕ := fun y => S.filter (fun x => R x y)
  -- (a) Total edge count lower bound
  have hdeg_eq : ∀ x : ℕ,
      (S.filter (fun y => R x y)).card = (W.filter (fun d => x + d ∈ S)).card := by
    intro x
    symm
    refine Finset.card_bij (fun d _ => x + d) ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdW, hxdS⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hxdS, d, hdW, rfl⟩
    · intro d₁ _ d₂ _ hEq
      omega
    · intro y hy
      obtain ⟨hyS, d, hdW, hEq⟩ := Finset.mem_filter.mp hy
      exact ⟨d, Finset.mem_filter.mpr ⟨hdW, hEq ▸ hyS⟩, hEq⟩
  have hsum_in : W.card * D ≤ ∑ y ∈ S, (N_in y).card := by
    calc
      W.card * D = ∑ _d ∈ W, D := by simp
      _ ≤ ∑ d ∈ W, (S.filter (fun x => x + d ∈ S)).card :=
            Finset.sum_le_sum (fun d hd => hW_ge d hd)
      _ = ∑ x ∈ S, (W.filter (fun d => x + d ∈ S)).card :=
            (sum_card_filter_swap S W (fun x d => x + d ∈ S)).symm
      _ = ∑ x ∈ S, (S.filter (fun y => R x y)).card :=
            Finset.sum_congr rfl (fun x _ => (hdeg_eq x).symm)
      _ = ∑ y ∈ S, (N_in y).card :=
            sum_card_filter_swap S S (fun x y => R x y)
  have hSsq_le : S.card ^ 2 ≤ M * ∑ y ∈ S, (N_in y).card := by
    have h2 : S.card ^ 2 ≤ 2 * (S.card * (S.card - 1)) := by
      have hS1 : S.card = (S.card - 1) + 1 := by omega
      nlinarith
    calc
      S.card ^ 2 ≤ 2 * (S.card * (S.card - 1)) := h2
      _ ≤ 2 * (4 * (m + 1) * W.card * D) := Nat.mul_le_mul_left 2 hWD
      _ = M * (W.card * D) := by dsimp only [M]; ring
      _ ≤ M * ∑ y ∈ S, (N_in y).card := Nat.mul_le_mul_left M hsum_in
  -- (b) Cauchy-Schwarz on in-degrees
  have hScube_le : S.card ^ 3 ≤ M ^ 2 * ∑ y ∈ S, (N_in y).card ^ 2 := by
    have hcs := finset_sq_sum_le_card_mul_sum_sq S (fun y => (N_in y).card)
    have hmul : S.card * S.card ^ 3 ≤ S.card * (M ^ 2 * ∑ y ∈ S, (N_in y).card ^ 2) := by
      calc
        S.card * S.card ^ 3 = (S.card ^ 2) ^ 2 := by ring
        _ ≤ (M * ∑ y ∈ S, (N_in y).card) ^ 2 := Nat.pow_le_pow_left hSsq_le 2
        _ = M ^ 2 * (∑ y ∈ S, (N_in y).card) ^ 2 := by ring
        _ ≤ M ^ 2 * (S.card * ∑ y ∈ S, (N_in y).card ^ 2) := Nat.mul_le_mul_left _ hcs
        _ = S.card * (M ^ 2 * ∑ y ∈ S, (N_in y).card ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hSpos
  -- (c) Codegree and bad-pair double counting
  let codeg : ℕ → ℕ → ℕ := fun x₁ x₂ => (S.filter (fun y => R x₁ y ∧ R x₂ y)).card
  have hcodeg_symm : ∀ x₁ x₂, codeg x₁ x₂ = codeg x₂ x₁ := by
    intro x₁ x₂
    dsimp only [codeg]
    congr 1
    ext y
    simp only [Finset.mem_filter, and_comm]
  let bad : ℕ → ℕ → Prop := fun x₁ x₂ => 16 * M ^ 2 * codeg x₁ x₂ < S.card
  have hbad_symm : ∀ x₁ x₂, bad x₁ x₂ ↔ bad x₂ x₁ := by
    intro x₁ x₂
    dsimp only [bad]
    rw [hcodeg_symm x₁ x₂]
  let badPairs : ℕ → ℕ := fun y => ((N_in y ×ˢ N_in y).filter (fun p => bad p.1 p.2)).card
  have hbadPairs_eq : ∀ y : ℕ,
      badPairs y = (((S ×ˢ S).filter (fun p => bad p.1 p.2)).filter
        (fun p => R p.1 y ∧ R p.2 y)).card := by
    intro y
    dsimp only [badPairs, N_in]
    congr 1
    ext ⟨x₁, x₂⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  have hsum_bad : 16 * M ^ 2 * ∑ y ∈ S, badPairs y ≤ S.card ^ 3 := by
    let B := (S ×ˢ S).filter (fun p => bad p.1 p.2)
    have hswap : ∑ y ∈ S, badPairs y = ∑ p ∈ B, codeg p.1 p.2 := by
      calc
        ∑ y ∈ S, badPairs y
            = ∑ y ∈ S, (B.filter (fun p => R p.1 y ∧ R p.2 y)).card :=
              Finset.sum_congr rfl (fun y _ => hbadPairs_eq y)
        _ = ∑ y ∈ S, ∑ p ∈ B, if R p.1 y ∧ R p.2 y then 1 else 0 := by
              refine Finset.sum_congr rfl (fun y _ => Finset.card_filter _ _)
        _ = ∑ p ∈ B, ∑ y ∈ S, if R p.1 y ∧ R p.2 y then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ B, codeg p.1 p.2 := by
              refine Finset.sum_congr rfl (fun p _ => (Finset.card_filter _ _).symm)
    calc
      16 * M ^ 2 * ∑ y ∈ S, badPairs y
          = ∑ p ∈ B, 16 * M ^ 2 * codeg p.1 p.2 := by
              rw [hswap, Finset.mul_sum]
      _ ≤ ∑ _p ∈ B, S.card := by
              refine Finset.sum_le_sum (fun p hp => ?_)
              have hlt : bad p.1 p.2 := (Finset.mem_filter.mp hp).2
              dsimp only [bad] at hlt
              omega
      _ = B.card * S.card := by simp
      _ ≤ (S ×ˢ S).card * S.card := Nat.mul_le_mul_right S.card (Finset.card_filter_le _ _)
      _ = S.card ^ 3 := by rw [Finset.card_product]; ring
  -- (d) Dependent random choice: pick y₀ ∈ S
  have hsum_drc :
      ∑ y ∈ S, (S.card ^ 2 + 16 * M ^ 2 * badPairs y) ≤
        ∑ y ∈ S, 2 * M ^ 2 * (N_in y).card ^ 2 := by
    calc
      ∑ y ∈ S, (S.card ^ 2 + 16 * M ^ 2 * badPairs y)
          = ∑ _y ∈ S, S.card ^ 2 + ∑ y ∈ S, 16 * M ^ 2 * badPairs y := Finset.sum_add_distrib
      _ = S.card ^ 3 + 16 * M ^ 2 * ∑ y ∈ S, badPairs y := by
            rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ S.card ^ 3 + S.card ^ 3 := Nat.add_le_add_left hsum_bad _
      _ = 2 * S.card ^ 3 := by ring
      _ ≤ 2 * (M ^ 2 * ∑ y ∈ S, (N_in y).card ^ 2) := Nat.mul_le_mul_left 2 hScube_le
      _ = ∑ y ∈ S, 2 * M ^ 2 * (N_in y).card ^ 2 := by
            rw [← mul_assoc, Finset.mul_sum]
  have hSne : S.Nonempty := Finset.card_pos.mp hSpos
  have hex_y0 : ∃ y₀ ∈ S, S.card ^ 2 + 16 * M ^ 2 * badPairs y₀ ≤
      2 * M ^ 2 * (N_in y₀).card ^ 2 := by
    by_contra hall
    push Not at hall
    have hlt :
        ∑ y ∈ S, 2 * M ^ 2 * (N_in y).card ^ 2 <
          ∑ y ∈ S, (S.card ^ 2 + 16 * M ^ 2 * badPairs y) :=
      Finset.sum_lt_sum_of_nonempty hSne (fun y hy => hall y hy)
    omega
  obtain ⟨y₀, _, hy₀⟩ := hex_y0
  let U : Finset ℕ := N_in y₀
  have hU_sub : U ⊆ S := Finset.filter_subset _ S
  have hSsq_U : S.card ^ 2 ≤ 2 * M ^ 2 * U.card ^ 2 := by
    dsimp only [U]
    omega
  have hUpos : 0 < U.card := by
    by_contra hU0
    have hEq : U.card = 0 := by omega
    rw [hEq] at hSsq_U
    have h0 : 2 * M ^ 2 * 0 ^ 2 = 0 := by ring
    rw [h0] at hSsq_U
    have hSsq_pos : 0 < S.card ^ 2 := pow_pos hSpos 2
    omega
  have hS_le_2MU : S.card ≤ 2 * M * U.card := by
    have hsq : S.card ^ 2 ≤ (2 * M * U.card) ^ 2 := by
      have : 2 * M ^ 2 * U.card ^ 2 ≤ 4 * M ^ 2 * U.card ^ 2 := by
        exact Nat.mul_le_mul_right (M ^ 2 * U.card ^ 2) (by decide : 2 ≤ 4) |> fun h => by
          calc 2 * M ^ 2 * U.card ^ 2 = 2 * (M ^ 2 * U.card ^ 2) := by ring
            _ ≤ 4 * (M ^ 2 * U.card ^ 2) := h
            _ = 4 * M ^ 2 * U.card ^ 2 := by ring
      calc S.card ^ 2 ≤ 2 * M ^ 2 * U.card ^ 2 := hSsq_U
        _ ≤ 4 * M ^ 2 * U.card ^ 2 := this
        _ = (2 * M * U.card) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
  have hbad_U : 8 * badPairs y₀ ≤ U.card ^ 2 := by
    have h16 : (2 * M ^ 2) * (8 * badPairs y₀) ≤ (2 * M ^ 2) * U.card ^ 2 := by
      calc
        (2 * M ^ 2) * (8 * badPairs y₀) = 16 * M ^ 2 * badPairs y₀ := by ring
        _ ≤ S.card ^ 2 + 16 * M ^ 2 * badPairs y₀ := Nat.le_add_left _ _
        _ ≤ 2 * M ^ 2 * U.card ^ 2 := hy₀
    exact Nat.le_of_mul_le_mul_left h16 (by positivity)
  -- (e) Prune high-bad-degree vertices from U to obtain A'
  let badDeg : ℕ → ℕ := fun x => (U.filter (fun u => bad x u)).card
  have hsum_badDeg : ∑ x ∈ U, badDeg x = badPairs y₀ := by
    dsimp only [badDeg, badPairs, U]
    simp only [Finset.card_filter]
    rw [Finset.sum_product]
  let A' : Finset ℕ := U.filter (fun x => 4 * badDeg x < U.card)
  let U_bad : Finset ℕ := U.filter (fun x => ¬ 4 * badDeg x < U.card)
  have hUpart : A'.card + U_bad.card = U.card := Finset.card_filter_add_card_filter_not _
  have hUbad_le : 2 * U_bad.card ≤ U.card := by
    have hmul : U.card * (2 * U_bad.card) ≤ U.card * U.card := by
      calc
        U.card * (2 * U_bad.card) = 2 * (U_bad.card * U.card) := by ring
        _ = 2 * ∑ _x ∈ U_bad, U.card := by simp
        _ ≤ 2 * ∑ x ∈ U_bad, 4 * badDeg x := by
              refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun x hx => ?_))
              have hge := (Finset.mem_filter.mp hx).2
              omega
        _ = 8 * ∑ x ∈ U_bad, badDeg x := by rw [← Finset.mul_sum]; ring
        _ ≤ 8 * ∑ x ∈ U, badDeg x :=
              Nat.mul_le_mul_left 8 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ U))
        _ = 8 * badPairs y₀ := by rw [hsum_badDeg]
        _ ≤ U.card ^ 2 := hbad_U
        _ = U.card * U.card := by ring
    exact Nat.le_of_mul_le_mul_left hmul hUpos
  have hU_le_2A' : U.card ≤ 2 * A'.card := by omega
  have hA'pos : 1 ≤ A'.card := by omega
  have hA'_sub : A' ⊆ S := (Finset.filter_subset _ U).trans hU_sub
  have hS_le_24A' : S.card ≤ 24 * (m + 1) * A'.card := by
    have hsq : S.card ^ 2 ≤ (3 * M * A'.card) ^ 2 := by
      have h89 : 8 * M ^ 2 * A'.card ^ 2 ≤ 9 * M ^ 2 * A'.card ^ 2 := by
        calc 8 * M ^ 2 * A'.card ^ 2 = 8 * (M ^ 2 * A'.card ^ 2) := by ring
          _ ≤ 9 * (M ^ 2 * A'.card ^ 2) := Nat.mul_le_mul_right _ (by decide)
          _ = 9 * M ^ 2 * A'.card ^ 2 := by ring
      calc
        S.card ^ 2 ≤ 2 * M ^ 2 * U.card ^ 2 := hSsq_U
        _ ≤ 2 * M ^ 2 * (2 * A'.card) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU_le_2A' 2)
        _ = 8 * M ^ 2 * A'.card ^ 2 := by ring
        _ ≤ 9 * M ^ 2 * A'.card ^ 2 := h89
        _ = (3 * M * A'.card) ^ 2 := by ring
    have h3M : S.card ≤ 3 * M * A'.card :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
    calc
      S.card ≤ 3 * M * A'.card := h3M
      _ = 24 * (m + 1) * A'.card := by dsimp only [M]; ring
  -- (f) Every pair (a₁, a₂) ∈ A' × A' has many 4-paths in P4 a₁ a₂
  let P4 : ℕ → ℕ → Finset (ℕ × ℕ × ℕ) := fun a₁ a₂ =>
    (S ×ˢ (S ×ˢ S)).filter (fun t => R a₁ t.2.1 ∧ R t.1 t.2.1 ∧ R t.1 t.2.2 ∧ R a₂ t.2.2)
  have hP4_lower : ∀ a₁ ∈ A', ∀ a₂ ∈ A',
      S.card ^ 3 ≤ 1024 * M ^ 5 * (P4 a₁ a₂).card := by
    intro a₁ ha₁ a₂ ha₂
    have hbd1 : 4 * badDeg a₁ < U.card := (Finset.mem_filter.mp ha₁).2
    have hbd2 : 4 * badDeg a₂ < U.card := (Finset.mem_filter.mp ha₂).2
    let U_good := U.filter (fun u => ¬ bad a₁ u ∧ ¬ bad u a₂)
    let U_exc := U.filter (fun u => ¬ (¬ bad a₁ u ∧ ¬ bad u a₂))
    have hpart_g : U_good.card + U_exc.card = U.card :=
      Finset.card_filter_add_card_filter_not _
    have hexc_sub :
        U_exc ⊆ U.filter (fun u => bad a₁ u) ∪ U.filter (fun u => bad a₂ u) := by
      intro u hu
      obtain ⟨huU, hnot⟩ := Finset.mem_filter.mp hu
      by_cases h1 : bad a₁ u
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huU, h1⟩)
      · have h2 : bad u a₂ := by tauto
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨huU, (hbad_symm u a₂).mp h2⟩)
    have hexc_le : U_exc.card ≤ badDeg a₁ + badDeg a₂ :=
      (Finset.card_le_card hexc_sub).trans (Finset.card_union_le _ _)
    have hU_le_2good : U.card ≤ 2 * U_good.card := by omega
    have hS_le_4Mgood : S.card ≤ 4 * M * U_good.card := by nlinarith
    have hgood_prod : ∀ u ∈ U_good, S.card ^ 2 ≤ 256 * M ^ 4 * (codeg a₁ u * codeg u a₂) := by
      intro u hu
      obtain ⟨_, hn1, hn2⟩ := Finset.mem_filter.mp hu
      have h1 : S.card ≤ 16 * M ^ 2 * codeg a₁ u := by
        dsimp only [bad] at hn1; omega
      have h2 : S.card ≤ 16 * M ^ 2 * codeg u a₂ := by
        dsimp only [bad] at hn2; omega
      calc
        S.card ^ 2 = S.card * S.card := by ring
        _ ≤ (16 * M ^ 2 * codeg a₁ u) * (16 * M ^ 2 * codeg u a₂) := Nat.mul_le_mul h1 h2
        _ = 256 * M ^ 4 * (codeg a₁ u * codeg u a₂) := by ring
    have hsum_le_P4 : ∑ u ∈ U_good, codeg a₁ u * codeg u a₂ ≤ (P4 a₁ a₂).card := by
      let B := U_good.sigma (fun u =>
        (S.filter (fun y₁ => R a₁ y₁ ∧ R u y₁)) ×ˢ (S.filter (fun y₂ => R u y₂ ∧ R a₂ y₂)))
      have hB_card : B.card = ∑ u ∈ U_good, codeg a₁ u * codeg u a₂ := by
        dsimp only [B, codeg]
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl (fun u _ => Finset.card_product _ _)
      rw [← hB_card]
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1, p.2.2)) ?_ ?_
      · intro ⟨u, y₁, y₂⟩ hp
        obtain ⟨huG, hy12⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy12
        obtain ⟨hy1S, hr1, hr2⟩ := Finset.mem_filter.mp hy1
        obtain ⟨hy2S, hr3, hr4⟩ := Finset.mem_filter.mp hy2
        have huS : u ∈ S := hU_sub (Finset.filter_subset _ U huG)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨huS, Finset.mem_product.mpr ⟨hy1S, hy2S⟩⟩, hr1, hr2, hr3, hr4⟩
      · intro ⟨u, y₁, y₂⟩ _ ⟨u', y₁', y₂'⟩ _ hEq
        dsimp only at hEq
        obtain ⟨rfl, hEq'⟩ := Prod.mk.inj hEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq'
        rfl
    calc
      S.card ^ 3 = S.card * S.card ^ 2 := by ring
      _ ≤ (4 * M * U_good.card) * S.card ^ 2 := Nat.mul_le_mul_right _ hS_le_4Mgood
      _ = 4 * M * (∑ _u ∈ U_good, S.card ^ 2) := by simp; ring
      _ ≤ 4 * M * (∑ u ∈ U_good, 256 * M ^ 4 * (codeg a₁ u * codeg u a₂)) :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum hgood_prod)
      _ = 1024 * M ^ 5 * (∑ u ∈ U_good, codeg a₁ u * codeg u a₂) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ 1024 * M ^ 5 * (P4 a₁ a₂).card := Nat.mul_le_mul_left _ hsum_le_P4
  -- (g) Inject 4-paths over positive differences Δ into W^4
  let Δ := (Finset.Icc 1 (2 ^ m)).filter (fun h => ∃ a ∈ A', a + h ∈ A')
  let a₁ : ℕ → ℕ := fun h => if hh : ∃ a ∈ A', a + h ∈ A' then Classical.choose hh else 0
  have ha₁_spec : ∀ h ∈ Δ, a₁ h ∈ A' ∧ a₁ h + h ∈ A' := by
    intro h hh
    have hex : ∃ a ∈ A', a + h ∈ A' := (Finset.mem_filter.mp hh).2
    dsimp only [a₁]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hsum_P4_le : ∑ h ∈ Δ, (P4 (a₁ h) (a₁ h + h)).card ≤ W.card ^ 4 := by
    let T := Δ.sigma (fun h => P4 (a₁ h) (a₁ h + h))
    have hT_card : T.card = ∑ h ∈ Δ, (P4 (a₁ h) (a₁ h + h)).card := Finset.card_sigma _ _
    have hW4_card : (W ×ˢ (W ×ˢ (W ×ˢ W))).card = W.card ^ 4 := by
      simp only [Finset.card_product]
      ring
    rw [← hT_card, ← hW4_card]
    refine Finset.card_le_card_of_injOn
      (fun p => (p.2.2.1 - a₁ p.1, p.2.2.1 - p.2.1, p.2.2.2 - p.2.1, p.2.2.2 - (a₁ p.1 + p.1)))
      ?_ ?_
    · intro ⟨h, u, y₁, y₂⟩ hp
      obtain ⟨_, ht⟩ := Finset.mem_sigma.mp hp
      obtain ⟨_, ⟨d₁, hd₁W, heq₁⟩, ⟨d₂, hd₂W, heq₂⟩, ⟨d₃, hd₃W, heq₃⟩, ⟨d₄, hd₄W, heq₄⟩⟩ :=
        Finset.mem_filter.mp ht
      change a₁ h + d₁ = y₁ at heq₁
      change u + d₂ = y₁ at heq₂
      change u + d₃ = y₂ at heq₃
      change (a₁ h + h) + d₄ = y₂ at heq₄
      dsimp only
      have h1 : y₁ - a₁ h = d₁ := by omega
      have h2 : y₁ - u = d₂ := by omega
      have h3 : y₂ - u = d₃ := by omega
      have h4 : y₂ - (a₁ h + h) = d₄ := by omega
      rw [h1, h2, h3, h4]
      exact Finset.mem_product.mpr ⟨hd₁W, Finset.mem_product.mpr ⟨hd₂W,
        Finset.mem_product.mpr ⟨hd₃W, hd₄W⟩⟩⟩
    · intro ⟨h, u, y₁, y₂⟩ hp ⟨h', u', y₁', y₂'⟩ hp' hEq
      obtain ⟨_, ht⟩ := Finset.mem_sigma.mp hp
      obtain ⟨_, ht'⟩ := Finset.mem_sigma.mp hp'
      obtain ⟨_, ⟨d₁, _, heq₁⟩, ⟨d₂, _, heq₂⟩, ⟨d₃, _, heq₃⟩, ⟨d₄, _, heq₄⟩⟩ :=
        Finset.mem_filter.mp ht
      obtain ⟨_, ⟨d₁', _, heq₁'⟩, ⟨d₂', _, heq₂'⟩, ⟨d₃', _, heq₃'⟩, ⟨d₄', _, heq₄'⟩⟩ :=
        Finset.mem_filter.mp ht'
      change a₁ h + d₁ = y₁ at heq₁
      change u + d₂ = y₁ at heq₂
      change u + d₃ = y₂ at heq₃
      change (a₁ h + h) + d₄ = y₂ at heq₄
      change a₁ h' + d₁' = y₁' at heq₁'
      change u' + d₂' = y₁' at heq₂'
      change u' + d₃' = y₂' at heq₃'
      change (a₁ h' + h') + d₄' = y₂' at heq₄'
      change (y₁ - a₁ h, y₁ - u, y₂ - u, y₂ - (a₁ h + h)) =
        (y₁' - a₁ h', y₁' - u', y₂' - u', y₂' - (a₁ h' + h')) at hEq
      obtain ⟨he1, hEq2⟩ := Prod.mk.inj hEq
      obtain ⟨he2, hEq3⟩ := Prod.mk.inj hEq2
      obtain ⟨he3, he4⟩ := Prod.mk.inj hEq3
      have hd1 : d₁ = d₁' := by omega
      have hd2 : d₂ = d₂' := by omega
      have hd3 : d₃ = d₃' := by omega
      have hd4 : d₄ = d₄' := by omega
      have hh : h = h' := by omega
      subst hh
      have hy1 : y₁ = y₁' := by omega
      have hu : u = u' := by omega
      have hy2 : y₂ = y₂' := by omega
      subst hy1; subst hu; subst hy2
      rfl
  refine ⟨A', hA'_sub, hA'pos, hS_le_24A', ?_⟩
  calc
    Δ.card * S.card ^ 3 = ∑ _h ∈ Δ, S.card ^ 3 := by simp
    _ ≤ ∑ h ∈ Δ, 1024 * M ^ 5 * (P4 (a₁ h) (a₁ h + h)).card := by
          refine Finset.sum_le_sum (fun h hh => ?_)
          obtain ⟨h1, h2⟩ := ha₁_spec h hh
          exact hP4_lower (a₁ h) h1 (a₁ h + h) h2
    _ = 1024 * M ^ 5 * ∑ h ∈ Δ, (P4 (a₁ h) (a₁ h + h)).card := by rw [← Finset.mul_sum]
    _ ≤ 1024 * M ^ 5 * W.card ^ 4 := Nat.mul_le_mul_left _ hsum_P4_le

/-- Plunnecke-Ruzsa transfer from positive differences `Δ⁺(A)` to sumset `A + A`. -/
theorem sumset_card_le_of_posDiff {m : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (2 ^ m)) (hA1 : 1 ≤ A.card) :
    A.card * ((A ×ˢ A).image (fun q => q.1 + q.2)).card ≤
      (2 * ((Finset.Icc 1 (2 ^ m)).filter (fun h => ∃ a ∈ A, a + h ∈ A)).card + 1) ^ 2 := by
  open scoped Pointwise in
  let Az : Finset ℤ := A.image (Nat.cast : ℕ → ℤ)
  let Δ := (Finset.Icc 1 (2 ^ m)).filter (fun h => ∃ a ∈ A, a + h ∈ A)
  have hAz_card : Az.card = A.card :=
    Finset.card_image_of_injective A Nat.cast_injective
  have hAz_ne : Az.Nonempty := Finset.card_pos.mp (by omega)
  have hsub_card : (Az - Az).card ≤ 2 * Δ.card + 1 := by
    let Spos : Finset ℤ := Δ.image (Nat.cast : ℕ → ℤ)
    let Sneg : Finset ℤ := Δ.image (fun (h : ℕ) => -(h : ℤ))
    have hsub : Az - Az ⊆ ({0} : Finset ℤ) ∪ Spos ∪ Sneg := by
      intro z hz
      rw [Finset.mem_sub] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp hy
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hba_le : b - a ≤ 2 ^ m := by
          have hbM := (Finset.mem_Icc.mp (hA hbA)).2
          omega
        have hmemΔ : b - a ∈ Δ := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hba_le⟩, a, haA, by rwa [Nat.add_sub_of_le (le_of_lt hab)]⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b - a, hmemΔ, ?_⟩)
        omega
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr (sub_self _)))
      · have hab_le : a - b ≤ 2 ^ m := by
          have haM := (Finset.mem_Icc.mp (hA haA)).2
          omega
        have hmemΔ : a - b ∈ Δ := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hab_le⟩, b, hbA, by rwa [Nat.add_sub_of_le (le_of_lt hba)]⟩
        refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a - b, hmemΔ, ?_⟩))
        omega
    have h1 : (Az - Az).card ≤ (({0} : Finset ℤ) ∪ Spos ∪ Sneg).card := Finset.card_le_card hsub
    have h2 : (({0} : Finset ℤ) ∪ Spos ∪ Sneg).card ≤ ({0} : Finset ℤ).card + Spos.card + Sneg.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h3 : Spos.card ≤ Δ.card := Finset.card_image_le
    have h4 : Sneg.card ≤ Δ.card := Finset.card_image_le
    simp only [Finset.card_singleton] at h2
    omega
  have hsum_card : ((A ×ˢ A).image (fun q => q.1 + q.2)).card = (2 • Az).card := by
    have h2 : (2 • Az : Finset ℤ) = Az + Az := two_nsmul Az
    rw [h2]
    refine Finset.card_bij (fun s _ => (s : ℤ)) ?_ ?_ ?_
    · intro s hs
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact Finset.mem_add.mpr ⟨(a : ℤ), Finset.mem_image_of_mem _ ha,
        (b : ℤ), Finset.mem_image_of_mem _ hb, by push_cast; rfl⟩
    · intro s₁ _ s₂ _ hEq
      exact Nat.cast_injective hEq
    · intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨a + b, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, by push_cast; rfl⟩
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub hAz_ne Az 2
  have hAz_pos_q : (0 : NNRat) < (Az.card : NNRat) := by
    exact_mod_cast (show 0 < Az.card by omega)
  have hpr_nat : Az.card * (2 • Az).card ≤ (Az - Az).card ^ 2 := by
    have hq : ((Az.card : NNRat) * ((2 • Az).card : NNRat)) ≤ ((Az - Az).card : NNRat) ^ 2 := by
      have hne : (Az.card : NNRat) ≠ 0 := ne_of_gt hAz_pos_q
      have hmul2 := mul_le_mul_of_nonneg_left hpr (le_of_lt hAz_pos_q)
      calc
        (Az.card : NNRat) * ((2 • Az).card : NNRat)
            ≤ (Az.card : NNRat) * ((((Az - Az).card : NNRat) / (Az.card : NNRat)) ^ 2 * (Az.card : NNRat)) :=
              hmul2
        _ = ((Az - Az).card : NNRat) ^ 2 := by field_simp [hne]
    exact_mod_cast hq
  calc
    A.card * ((A ×ˢ A).image (fun q => q.1 + q.2)).card
        = Az.card * (2 • Az).card := by rw [hAz_card, hsum_card]
    _ ≤ (Az - Az).card ^ 2 := hpr_nat
    _ ≤ (2 * Δ.card + 1) ^ 2 := Nat.pow_le_pow_left hsub_card 2

/-- Flat multiplicity upper bound in the spread difference-spectrum regime. -/
theorem flat_mult_bound {m D : ℕ} {S W : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 (2 ^ m)) (hW : W ⊆ Finset.Icc 1 (2 ^ m))
    (hD1 : 1 ≤ D) (hW_ge : ∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card)
    (hspread : S.card ^ 15 * 2 ^ m < W.card ^ 16) :
    (2 * D) ^ 16 * 2 ^ m < S.card ^ 17 := by
  have h2WD : W.card * (2 * D) ≤ S.card ^ 2 := by
    have hrep := OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6.sum_diff_rep_eq hS
    calc
      W.card * (2 * D) = 2 * ∑ _d ∈ W, D := by simp; ring
      _ ≤ 2 * ∑ d ∈ W, (S.filter (fun x => x + d ∈ S)).card :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun d hd => hW_ge d hd))
      _ ≤ 2 * ∑ d ∈ Finset.Icc 1 (2 ^ m), (S.filter (fun x => x + d ∈ S)).card :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset hW)
      _ = S.card * (S.card - 1) := hrep
      _ ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
      _ = S.card ^ 2 := by ring
  have hWpos : 0 < W.card := by
    by_contra h0
    have hEq : W.card = 0 := by omega
    rw [hEq] at hspread
    simp at hspread
  have hSpos : 0 < S.card := by
    by_contra h0
    have hEq : S.card = 0 := by omega
    rw [hEq] at h2WD
    have hpos : 0 < W.card * (2 * D) := Nat.mul_pos hWpos (by omega)
    have h0sq : (0 : ℕ) ^ 2 = 0 := rfl
    rw [h0sq] at h2WD
    exact absurd h2WD (not_le_of_gt hpos)
  have hpow : W.card ^ 16 * (2 * D) ^ 16 ≤ S.card ^ 32 := by
    calc
      W.card ^ 16 * (2 * D) ^ 16 = (W.card * (2 * D)) ^ 16 := by ring
      _ ≤ (S.card ^ 2) ^ 16 := Nat.pow_le_pow_left h2WD 16
      _ = S.card ^ 32 := by ring
  have hmul : S.card ^ 15 * ((2 * D) ^ 16 * 2 ^ m) < S.card ^ 15 * S.card ^ 17 := by
    have h2Dpos : 0 < (2 * D) ^ 16 := pow_pos (by omega) 16
    calc
      S.card ^ 15 * ((2 * D) ^ 16 * 2 ^ m)
          = (S.card ^ 15 * 2 ^ m) * (2 * D) ^ 16 := by ring
      _ < W.card ^ 16 * (2 * D) ^ 16 := Nat.mul_lt_mul_of_pos_right hspread h2Dpos
      _ ≤ S.card ^ 32 := hpow
      _ = S.card ^ 15 * S.card ^ 17 := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Linear factor absorption into a stretched exponential `exp (c * x ^ ε)`. -/
lemma absorb_linear_in_exp {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, 1 ≤ x → x + 1 ≤ L * Real.exp (c * x ^ ε) := by
  let a : ℝ := (c * ε) ^ ε⁻¹
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (mul_pos hc hε) _
  refine ⟨2 * a⁻¹, by positivity, fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hax_pos : 0 < a * x := mul_pos ha_pos hx_pos
  have hlog : Real.log (a * x) ≤ (a * x) ^ ε / ε :=
    Real.log_le_rpow_div (le_of_lt hax_pos) hε
  have ha_pow : a ^ ε = c * ε := by
    dsimp only [a]
    rw [← Real.rpow_mul (le_of_lt (mul_pos hc hε)), inv_mul_cancel₀ (ne_of_gt hε), Real.rpow_one]
  have hrhs : (a * x) ^ ε / ε = c * x ^ ε := by
    rw [Real.mul_rpow (le_of_lt ha_pos) (le_of_lt hx_pos), ha_pow]
    field_simp [ne_of_gt hε]
  rw [hrhs, Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hx_pos)] at hlog
  have hlog_x : Real.log x ≤ Real.log a⁻¹ + c * x ^ ε := by
    rw [Real.log_inv]
    linarith
  have hexp_x : x ≤ a⁻¹ * Real.exp (c * x ^ ε) := by
    calc
      x = Real.exp (Real.log x) := (Real.exp_log hx_pos).symm
      _ ≤ Real.exp (Real.log a⁻¹ + c * x ^ ε) := Real.exp_le_exp.mpr hlog_x
      _ = Real.exp (Real.log a⁻¹) * Real.exp (c * x ^ ε) := Real.exp_add _ _
      _ = a⁻¹ * Real.exp (c * x ^ ε) := by rw [Real.exp_log (inv_pos.mpr ha_pos)]
  linarith

set_option maxHeartbeats 400000 in
/-- Main reduction: small-doubling stretched-exponential bound (`H1`) and spread-spectrum
parallelogram/Hilbert-cube bound (`H2`) imply `R6.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6.H2 := by
  intro h1 h2 k hk
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℕ, C₀ = (1024 * 8 ^ 5) ^ 4 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀_eq⟩ : ∃ K₀ : ℕ, K₀ = C₀ * 24 ^ 3 := ⟨_, rfl⟩
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 81 * K₀ := ⟨_, rfl⟩
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; positivity
  have hK₀_pos : 0 < K₀ := by rw [hK₀_eq]; positivity
  have hK1 : 1 ≤ K := by rw [hK_eq]; omega
  obtain ⟨C₁, c₁, ε₁, hC₁, hc₁, hε₁, hbound₁⟩ := h1 k hk K 23 hK1
  obtain ⟨C₂, c₂, ε₂, hC₂, hc₂, hε₂, hbound₂⟩ := h2 k hk
  obtain ⟨L₁, hL₁, habs₁⟩ := absorb_linear_in_exp (half_pos hc₁) hε₁
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨L₀, hL₀, habs₀⟩ := absorb_linear_in_exp (half_pos hlog2_pos) zero_lt_one
  let ε : ℝ := min (min ε₁ ε₂) 1
  let c : ℝ := min (min (c₁ / 2) c₂) (Real.log 2 / 4)
  let C : ℝ := max (max (24 * L₁ * C₁) C₂) (8 * L₀ + 1)
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) zero_lt_one
  have hc : 0 < c := lt_min (lt_min (half_pos hc₁) hc₂) (by positivity)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, c, ε, hC, hc, hε, ?_⟩
  intro m S hm1 hS hfree hS2 _ _ hbuck
  obtain ⟨W, D, hW, hD1, hDle, hWD, hW_mult⟩ := hbuck
  have hW_ge : ∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card := fun d hd => (hW_mult d hd).1
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hε_le_1 : ε ≤ 1 := min_le_right _ _
  have hε_le_ε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_ε₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le_c₁ : c ≤ c₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_c₂ : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le_log : c ≤ Real.log 2 / 4 := min_le_right _ _
  -- Case 0: D = 1
  by_cases hD2 : 2 ≤ D
  · -- Case 1 vs Case 2: concentrated vs spread difference spectrum
    by_cases hconc : W.card ^ 16 ≤ S.card ^ 15 * 2 ^ m
    · -- Case 1: BSG 4-path core + Plunnecke-Ruzsa -> H1
      obtain ⟨A', hA'S, hA'1, hS_le_24A', hBSG⟩ := bsg_core_extraction hS2 hWD hW_ge
      have hA'sub : A' ⊆ Finset.Icc 1 (2 ^ m) := hA'S.trans hS
      have hA'free : (A' : Set ℕ).IsAPOfLengthFree k :=
        fun T hT hAP => hfree T (hT.trans (Finset.coe_subset.mpr hA'S)) hAP
      let Δ := (Finset.Icc 1 (2 ^ m)).filter (fun h => ∃ a ∈ A', a + h ∈ A')
      have hΔ4_tight :
          Δ.card ^ 4 ≤ K₀ * (m + 1) ^ 23 * A'.card ^ 3 * 2 ^ m := by
        have hS12_pos : 0 < S.card ^ 12 := pow_pos (by omega) 12
        have hpow4 : ∀ u v w x : ℕ, (u * (v * w) ^ 5 * x ^ 4) ^ 4 = (u * v ^ 5) ^ 4 * w ^ 20 * x ^ 16 :=
          fun u v w x => by ring
        have hmul :
            S.card ^ 12 * Δ.card ^ 4 ≤
              S.card ^ 12 * (C₀ * (m + 1) ^ 20 * S.card ^ 3 * 2 ^ m) := by
          calc
            S.card ^ 12 * Δ.card ^ 4 = (Δ.card * S.card ^ 3) ^ 4 := by ring
            _ ≤ (1024 * (8 * (m + 1)) ^ 5 * W.card ^ 4) ^ 4 := Nat.pow_le_pow_left hBSG 4
            _ = C₀ * (m + 1) ^ 20 * W.card ^ 16 := by rw [hC₀_eq]; exact hpow4 1024 8 (m + 1) W.card
            _ ≤ C₀ * (m + 1) ^ 20 * (S.card ^ 15 * 2 ^ m) :=
                  Nat.mul_le_mul_left _ hconc
            _ = S.card ^ 12 * (C₀ * (m + 1) ^ 20 * S.card ^ 3 * 2 ^ m) := by ring
        have hΔ4_S : Δ.card ^ 4 ≤ C₀ * (m + 1) ^ 20 * S.card ^ 3 * 2 ^ m :=
          Nat.le_of_mul_le_mul_left hmul hS12_pos
        have hS3 : S.card ^ 3 ≤ (24 * (m + 1) * A'.card) ^ 3 := Nat.pow_le_pow_left hS_le_24A' 3
        calc
          Δ.card ^ 4 ≤ C₀ * (m + 1) ^ 20 * S.card ^ 3 * 2 ^ m := hΔ4_S
          _ ≤ C₀ * (m + 1) ^ 20 * (24 * (m + 1) * A'.card) ^ 3 * 2 ^ m := by
                have h1' := Nat.mul_le_mul_left (C₀ * (m + 1) ^ 20) hS3
                exact Nat.mul_le_mul_right (2 ^ m) h1'
          _ = K₀ * (m + 1) ^ 23 * A'.card ^ 3 * 2 ^ m := by rw [hK₀_eq]; ring
      have hΔ4 : Δ.card ^ 4 ≤ K * (m + 1) ^ 23 * A'.card ^ 3 * 2 ^ m := by
        have h1_81 : K₀ ≤ K := by rw [hK_eq]; omega
        exact hΔ4_tight.trans (Nat.mul_le_mul_right (2 ^ m)
          (Nat.mul_le_mul_right (A'.card ^ 3) (Nat.mul_le_mul_right ((m + 1) ^ 23) h1_81)))
      have hsumset :
          ((A' ×ˢ A').image (fun q => q.1 + q.2)).card ^ 2 ≤
            K * (m + 1) ^ 23 * A'.card * 2 ^ m := by
        have hpr := sumset_card_le_of_posDiff hA'sub hA'1
        by_cases hΔ0 : Δ.card = 0
        · change A'.card * ((A' ×ˢ A').image (fun q => q.1 + q.2)).card ≤ (2 * Δ.card + 1) ^ 2 at hpr
          rw [hΔ0] at hpr
          have hle1 : ((A' ×ˢ A').image (fun q => q.1 + q.2)).card ≤ 1 := by nlinarith
          have hsq1 : ((A' ×ˢ A').image (fun q => q.1 + q.2)).card ^ 2 ≤ 1 := by nlinarith
          have hpos : 1 ≤ K * (m + 1) ^ 23 * A'.card * 2 ^ m := by
            have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            have hm23 : 1 ≤ (m + 1) ^ 23 := one_le_pow₀ (by omega)
            have h1' : 1 ≤ K * (m + 1) ^ 23 := Nat.mul_pos (by omega) (by omega)
            have h2' : 1 ≤ K * (m + 1) ^ 23 * A'.card := Nat.mul_pos h1' (by omega)
            exact Nat.mul_pos h2' (by omega)
          exact hsq1.trans hpos
        · have hΔ1 : 1 ≤ Δ.card := by omega
          have h3Δ : 2 * Δ.card + 1 ≤ 3 * Δ.card := by omega
          have hpr' : A'.card * ((A' ×ˢ A').image (fun q => q.1 + q.2)).card ≤ 9 * Δ.card ^ 2 := by
            calc
              A'.card * ((A' ×ˢ A').image (fun q => q.1 + q.2)).card
                  ≤ (2 * Δ.card + 1) ^ 2 := hpr
              _ ≤ (3 * Δ.card) ^ 2 := Nat.pow_le_pow_left h3Δ 2
              _ = 9 * Δ.card ^ 2 := by ring
          have hmul :
              A'.card ^ 2 * ((A' ×ˢ A').image (fun q => q.1 + q.2)).card ^ 2 ≤
                A'.card ^ 2 * (K * (m + 1) ^ 23 * A'.card * 2 ^ m) := by
            calc
              A'.card ^ 2 * ((A' ×ˢ A').image (fun q => q.1 + q.2)).card ^ 2
                  = (A'.card * ((A' ×ˢ A').image (fun q => q.1 + q.2)).card) ^ 2 := by ring
              _ ≤ (9 * Δ.card ^ 2) ^ 2 := Nat.pow_le_pow_left hpr' 2
              _ = 81 * Δ.card ^ 4 := by ring
              _ ≤ 81 * (K₀ * (m + 1) ^ 23 * A'.card ^ 3 * 2 ^ m) :=
                    Nat.mul_le_mul_left 81 hΔ4_tight
              _ = A'.card ^ 2 * (K * (m + 1) ^ 23 * A'.card * 2 ^ m) := by
                    rw [hK_eq]
                    ring
          exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) 2)
      have hA'bound : (A'.card : ℝ) ≤ C₁ * (2 : ℝ) ^ m * Real.exp (-c₁ * (m : ℝ) ^ ε₁) :=
        hbound₁ m A' hm1 hA'sub hA'free hA'1 hΔ4 hsumset
      have hm_abs : (m : ℝ) + 1 ≤ L₁ * Real.exp ((c₁ / 2) * (m : ℝ) ^ ε₁) := habs₁ (m : ℝ) hmR1
      have hS_le_R : (S.card : ℝ) ≤ 24 * ((m : ℝ) + 1) * (A'.card : ℝ) := by
        exact_mod_cast hS_le_24A'
      have hexp_cmp : Real.exp (-(c₁ / 2) * (m : ℝ) ^ ε₁) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
        refine Real.exp_le_exp.mpr ?_
        have hrpow : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₁ := Real.rpow_le_rpow_of_exponent_le hmR1 hε_le_ε₁
        have hpos_rpow : 0 ≤ (m : ℝ) ^ ε := Real.rpow_nonneg (by linarith) ε
        have hmul : c * (m : ℝ) ^ ε ≤ (c₁ / 2) * (m : ℝ) ^ ε₁ :=
          mul_le_mul hc_le_c₁ hrpow hpos_rpow (le_of_lt (half_pos hc₁))
        linarith
      have hC_ge : 24 * L₁ * C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      calc
        (S.card : ℝ) ≤ 24 * ((m : ℝ) + 1) * (A'.card : ℝ) := hS_le_R
        _ ≤ 24 * (L₁ * Real.exp ((c₁ / 2) * (m : ℝ) ^ ε₁)) *
              (C₁ * (2 : ℝ) ^ m * Real.exp (-c₁ * (m : ℝ) ^ ε₁)) := by
              have h1' : 24 * ((m : ℝ) + 1) ≤ 24 * (L₁ * Real.exp ((c₁ / 2) * (m : ℝ) ^ ε₁)) := by
                linarith
              exact mul_le_mul h1' hA'bound (Nat.cast_nonneg _) (by positivity)
        _ = (24 * L₁ * C₁) * (2 : ℝ) ^ m *
              (Real.exp ((c₁ / 2) * (m : ℝ) ^ ε₁) * Real.exp (-c₁ * (m : ℝ) ^ ε₁)) := by ring
        _ = (24 * L₁ * C₁) * (2 : ℝ) ^ m * Real.exp (-(c₁ / 2) * (m : ℝ) ^ ε₁) := by
              rw [← Real.exp_add]
              congr 2
              ring
        _ ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
              have h1' : (24 * L₁ * C₁) * (2 : ℝ) ^ m ≤ C * (2 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_right hC_ge (by positivity)
              exact mul_le_mul h1' hexp_cmp (Real.exp_pos _).le (by positivity)
    · -- Case 2: spread difference spectrum -> H2
      have hspread : S.card ^ 15 * 2 ^ m < W.card ^ 16 := by omega
      have hflat : (2 * D) ^ 16 * 2 ^ m < S.card ^ 17 :=
        flat_mult_bound hS hW hD1 hW_ge hspread
      have hcore := heavy_core_parallelogram_energy hS2 hW hWD hW_ge
      have hshift := exists_popular_second_order_shift hS hD2 hW_ge
      have hSbound₂ : (S.card : ℝ) ≤ C₂ * (2 : ℝ) ^ m * Real.exp (-c₂ * (m : ℝ) ^ ε₂) :=
        hbound₂ m S hm1 hS hfree hS2
          ⟨W, D, hW, hD2, hDle, hWD, hW_mult, hspread, hflat, hcore, hshift⟩
      have hexp_cmp : Real.exp (-c₂ * (m : ℝ) ^ ε₂) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
        refine Real.exp_le_exp.mpr ?_
        have hrpow : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₂ := Real.rpow_le_rpow_of_exponent_le hmR1 hε_le_ε₂
        have hpos_rpow : 0 ≤ (m : ℝ) ^ ε := Real.rpow_nonneg (by linarith) ε
        have hmul : c * (m : ℝ) ^ ε ≤ c₂ * (m : ℝ) ^ ε₂ :=
          mul_le_mul hc_le_c₂ hrpow hpos_rpow (le_of_lt hc₂)
        linarith
      have hC_ge : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      calc
        (S.card : ℝ) ≤ C₂ * (2 : ℝ) ^ m * Real.exp (-c₂ * (m : ℝ) ^ ε₂) := hSbound₂
        _ ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
              have h1' : C₂ * (2 : ℝ) ^ m ≤ C * (2 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_right hC_ge (by positivity)
              exact mul_le_mul h1' hexp_cmp (Real.exp_pos _).le (by positivity)
  · -- Case 0: D = 1 (square-root bound)
    have hDeq : D = 1 := by omega
    have hWle : W.card ≤ 2 ^ m := by
      calc
        W.card ≤ (Finset.Icc 1 (2 ^ m)).card := Finset.card_le_card hW
        _ = 2 ^ m := by simp
    have hSsq : S.card ^ 2 ≤ 8 * (m + 1) * 2 ^ m := by
      have h2 : S.card ^ 2 ≤ 2 * (S.card * (S.card - 1)) := by
        have hS1 : S.card ≤ 2 * (S.card - 1) := by omega
        calc S.card ^ 2 = S.card * S.card := sq S.card
          _ ≤ S.card * (2 * (S.card - 1)) := Nat.mul_le_mul_left S.card hS1
          _ = 2 * (S.card * (S.card - 1)) := by ring
      rw [hDeq] at hWD
      calc
        S.card ^ 2 ≤ 2 * (S.card * (S.card - 1)) := h2
        _ ≤ 2 * (4 * (m + 1) * W.card * 1) := Nat.mul_le_mul_left 2 hWD
        _ ≤ 2 * (4 * (m + 1) * 2 ^ m * 1) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left (4 * (m + 1)) hWle))
        _ = 8 * (m + 1) * 2 ^ m := by ring
    have hSsqR : (S.card : ℝ) ^ 2 ≤ 8 * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
      exact_mod_cast hSsq
    have hm_abs : (m : ℝ) + 1 ≤ L₀ * Real.exp ((Real.log 2 / 2) * (m : ℝ)) := by
      have h0 := habs₀ (m : ℝ) hmR1
      rwa [Real.rpow_one] at h0
    have h2m_exp : (2 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 * Real.exp (-(Real.log 2) * (m : ℝ)) := by
      have hpow_eq : (2 : ℝ) ^ m = Real.exp ((Real.log 2) * (m : ℝ)) := by
        rw [Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      have hpos2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hneg : Real.exp (-(Real.log 2) * (m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
        rw [show -(Real.log 2) * (m : ℝ) = -((Real.log 2) * (m : ℝ)) by ring, Real.exp_neg, ← hpow_eq]
      rw [hneg]
      field_simp [ne_of_gt hpos2m]
    have hexp_cmp : Real.exp (-(Real.log 2 / 2) * (m : ℝ)) ≤ (Real.exp (-c * (m : ℝ) ^ ε)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hrpow : (m : ℝ) ^ ε ≤ (m : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hmR1 hε_le_1
        rwa [Real.rpow_one] at this
      have hpos_rpow : 0 ≤ (m : ℝ) ^ ε := Real.rpow_nonneg (by linarith) ε
      have hmul : (2 * c) * (m : ℝ) ^ ε ≤ (Real.log 2 / 2) * (m : ℝ) :=
        mul_le_mul (by linarith only [hc_le_log]) hrpow hpos_rpow (by positivity)
      push_cast
      linarith only [hmul]
    have h8L0_le : 8 * L₀ ≤ C ^ 2 := by
      have hCge : 8 * L₀ + 1 ≤ C := le_max_right _ _
      have h1 : 8 * L₀ ≤ (8 * L₀ + 1) ^ 2 := by nlinarith only [hL₀]
      exact h1.trans (pow_le_pow_left₀ (by positivity) hCge 2)
    have hsq_final : (S.card : ℝ) ^ 2 ≤ (C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) ^ 2 := by
      calc
        (S.card : ℝ) ^ 2 ≤ 8 * ((m : ℝ) + 1) * (2 : ℝ) ^ m := hSsqR
        _ ≤ 8 * (L₀ * Real.exp ((Real.log 2 / 2) * (m : ℝ))) * (2 : ℝ) ^ m := by
              have h1' : 8 * ((m : ℝ) + 1) ≤ 8 * (L₀ * Real.exp ((Real.log 2 / 2) * (m : ℝ))) := by
                linarith
              exact mul_le_mul_of_nonneg_right h1' (by positivity)
        _ = 8 * L₀ * ((2 : ℝ) ^ m) ^ 2 *
              (Real.exp ((Real.log 2 / 2) * (m : ℝ)) * Real.exp (-(Real.log 2) * (m : ℝ))) := by
              conv_lhs => rw [h2m_exp]
              ring
        _ = 8 * L₀ * ((2 : ℝ) ^ m) ^ 2 * Real.exp (-(Real.log 2 / 2) * (m : ℝ)) := by
              rw [← Real.exp_add]
              congr 2
              ring
        _ ≤ C ^ 2 * ((2 : ℝ) ^ m) ^ 2 * (Real.exp (-c * (m : ℝ) ^ ε)) ^ 2 := by
              have h1' : 8 * L₀ * ((2 : ℝ) ^ m) ^ 2 ≤ C ^ 2 * ((2 : ℝ) ^ m) ^ 2 :=
                mul_le_mul_of_nonneg_right h8L0_le (by positivity)
              exact mul_le_mul h1' hexp_cmp (Real.exp_pos _).le (by positivity)
        _ = (C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) ^ 2 := by ring
    have hrhs_nn : 0 ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by positivity
    have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hsq_final, hrhs_nn, hS_nn]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1
