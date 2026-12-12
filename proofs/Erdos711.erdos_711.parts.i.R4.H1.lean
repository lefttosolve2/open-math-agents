import OMAReductions.R_Erdos711_erdos_711_parts_i_R4
import Mathlib

/-!
# Proof of Erdos711.erdos_711.parts.i.R4.H1

Proves both components of `Erdos711.erdos_711.parts.i.R4.H1`:
1. **Hall's Marriage Theorem bridge**: Define `t : Fin n → Finset ℕ` by
   `t i = (Finset.Ioo m (m + L)).filter (fun x => (i.val + 1) ∣ x)`.
   For any `I : Finset (Fin n)`, setting `S = I.image (fun i => i.val + 1) ⊆ Finset.Icc 1 n`
   gives `S.card = I.card` and `I.biUnion t = (Finset.Ioo m (m + L)).filter (fun x => ∃ k ∈ S, k ∣ x)`.
   Applying `Finset.all_card_le_biUnion_card_iff_existsInjective'` yields an injective
   `a : Fin n → ℕ` with `∀ i, a i ∈ t i`, which is precisely `HasDivisibleDistinctTuple n m L`.
2. **LCM-periodicity**: Let `Q = (Finset.Icc 1 n).lcm id`, `r = m % Q`, and `q = m / Q`,
   so `m = Q * q + r`. If `a : Fin n → ℕ` witnesses `HasDivisibleDistinctTuple n r L`, then
   `b i = a i + Q * q` is injective, lies in `(m, m + L)`, and satisfies `(i.val + 1) ∣ b i`
   since `(i.val + 1) ∣ Q`.
-/

open Finset Erdos711
open scoped Classical

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R4.H1 := by
  classical
  unfold OMA.R_Erdos711_erdos_711_parts_i_R4.H1
  constructor
  · -- Part 1: Hall's Marriage Theorem bridge.
    intro n m L hhall
    let t : Fin n → Finset ℕ := fun i =>
      (Finset.Ioo m (m + L)).filter (fun x => (i.val + 1) ∣ x)
    have hcond : ∀ I : Finset (Fin n), I.card ≤ (I.biUnion t).card := by
      intro I
      let S : Finset ℕ := I.image (fun i => i.val + 1)
      have hS_sub : S ⊆ Finset.Icc 1 n := by
        intro k hk
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hS_card : S.card = I.card := by
        apply Finset.card_image_of_injective
        intro i j hij
        dsimp only at hij
        exact Fin.ext (by omega)
      have hbi_eq : I.biUnion t = (Finset.Ioo m (m + L)).filter (fun x => ∃ k ∈ S, k ∣ x) := by
        ext x
        simp only [Finset.mem_biUnion, t, Finset.mem_filter, S, Finset.mem_image]
        constructor
        · rintro ⟨i, hiI, hxIoo, hdvd⟩
          exact ⟨hxIoo, i.val + 1, ⟨i, hiI, rfl⟩, hdvd⟩
        · rintro ⟨hxIoo, k, ⟨i, hiI, rfl⟩, hdvd⟩
          exact ⟨i, hiI, hxIoo, hdvd⟩
      rw [← hS_card, hbi_eq]
      exact hhall S hS_sub
    obtain ⟨a, ha_inj, ha_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hcond
    refine ⟨a, ha_inj, fun i => ?_⟩
    obtain ⟨hxIoo, hdvd⟩ := Finset.mem_filter.mp (ha_mem i)
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hxIoo
    exact ⟨h1, h2, hdvd⟩
  · -- Part 2: LCM-periodicity.
    intro n m L _hn ⟨a, ha_inj, ha_spec⟩
    let Q : ℕ := (Finset.Icc 1 n).lcm id
    let q : ℕ := m / Q
    have hdiv : Q * q + m % Q = m := Nat.div_add_mod m Q
    refine ⟨fun i => a i + Q * q, fun i j h => ha_inj (by dsimp only at h; omega), fun i => ?_⟩
    obtain ⟨h1, h2, hdvd⟩ := ha_spec i
    change m % Q < a i at h1
    change a i < m % Q + L at h2
    have hi_dvd_Q : (i.val + 1) ∣ Q :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    dsimp only
    exact ⟨by omega, by omega, dvd_add hdvd (dvd_mul_of_dvd_left hi_dvd_Q q)⟩
