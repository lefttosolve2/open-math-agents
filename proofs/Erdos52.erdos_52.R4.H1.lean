import OMAReductions.R_Erdos52_erdos_52_R4
import Mathlib

/-!
# Proof of Erdos52.erdos_52.R4.H1

Proves the sign, zero, and common-GCD extraction to a primitive positive `Finset ℕ`:
for any `A : Finset ℤ`, either `A.card ≤ 2` or there exists `B : Finset ℕ` with:
- `∀ b ∈ B, 0 < b`,
- `B.gcd id = 1`,
- `A.card ≤ 3 * B.card`,
- `(B + B).card ≤ (A + A).card`, and
- `(B * B).card ≤ (A * A).card`.

Proof:
1. Partition `A` into positive elements `Apos`, negative elements `Aneg`, and `{0}`.
   Then `A.card ≤ Apos.card + Aneg.card + 1`. For `A.card ≥ 3`, the larger of
   `Apos` and `Aneg` has cardinality at least `A.card / 3` (in fact `3 * max ≥ A.card`).
2. Mapping `Apos` by `Int.toNat` (or `Aneg` by `fun x => (-x).toNat`) produces a
   nonempty `S : Finset ℕ` of positive integers with `A.card ≤ 3 * S.card`,
   `(S + S).card ≤ (A + A).card`, and `(S * S).card ≤ (A * A).card`
   (using `(-x) + (-y) = -(x + y)` and `(-x) * (-y) = x * y`).
3. Let `g := S.gcd id > 0` and set `B := S.image (· / g)`. Since `g ∣ s` for every
   `s ∈ S`, the map `s ↦ s / g` is injective on `S`, preserves `B + B` and `B * B`
   cardinalities (via `g * (b₁ + b₂) = g * b₁ + g * b₂` and `g^2 * (b₁ * b₂) = (g * b₁) * (g * b₂)`),
   keeps all elements positive, and satisfies `B.gcd id = 1`.
-/

open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R4.H1 := by
  classical
  unfold OMA.R_Erdos52_erdos_52_R4.H1
  intro A
  by_cases hle2 : A.card ≤ 2
  · exact Or.inl hle2
  · right
    let Apos : Finset ℤ := A.filter (fun x => 0 < x)
    let Aneg : Finset ℤ := A.filter (fun x => x < 0)
    have hcover : A ⊆ Apos ∪ Aneg ∪ {0} := by
      intro x hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlt⟩))
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hgt⟩))
    have hcard_bound : A.card ≤ Apos.card + Aneg.card + 1 := by
      calc A.card ≤ (Apos ∪ Aneg ∪ {0}).card := Finset.card_le_card hcover
        _ ≤ (Apos ∪ Aneg).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
        _ ≤ Apos.card + Aneg.card + 1 := by
            have := Finset.card_union_le Apos Aneg
            simp only [Finset.card_singleton]
            omega
    -- Step 1: Extract a nonempty positive `S : Finset ℕ` with `A.card ≤ 3 * S.card`.
    have hS_exists : ∃ S : Finset ℕ,
        (∀ s ∈ S, 0 < s) ∧ S.Nonempty ∧ A.card ≤ 3 * S.card ∧
        (S + S).card ≤ (A + A).card ∧ (S * S).card ≤ (A * A).card := by
      by_cases hcmp : Aneg.card ≤ Apos.card
      · let S : Finset ℕ := Apos.image Int.toNat
        have hS_pos : ∀ s ∈ S, 0 < s := by
          intro s hs
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
          have hx0 : 0 < x := (Finset.mem_filter.mp hx).2
          omega
        have hS_card : S.card = Apos.card := by
          apply Finset.card_image_of_injOn
          intro x hx y hy hxy
          have hx0 : 0 < x := (Finset.mem_filter.mp hx).2
          have hy0 : 0 < y := (Finset.mem_filter.mp hy).2
          omega
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hS_add : (S + S).card ≤ (A + A).card := by
          have hsub : (S + S).image (Nat.cast : ℕ → ℤ) ⊆ A + A := by
            intro z hz
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
            obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp hn
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hs₁
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hs₂
            have h1 := Finset.mem_filter.mp hx₁
            have h2 := Finset.mem_filter.mp hx₂
            have heq : ((x₁.toNat + x₂.toNat : ℕ) : ℤ) = x₁ + x₂ := by omega
            rw [heq]
            exact Finset.add_mem_add h1.1 h2.1
          calc (S + S).card = ((S + S).image (Nat.cast : ℕ → ℤ)).card :=
                (Finset.card_image_of_injective _ Nat.cast_injective).symm
            _ ≤ (A + A).card := Finset.card_le_card hsub
        have hS_mul : (S * S).card ≤ (A * A).card := by
          have hsub : (S * S).image (Nat.cast : ℕ → ℤ) ⊆ A * A := by
            intro z hz
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
            obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_mul.mp hn
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hs₁
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hs₂
            have h1 := Finset.mem_filter.mp hx₁
            have h2 := Finset.mem_filter.mp hx₂
            have heq1 : (x₁.toNat : ℤ) = x₁ := by omega
            have heq2 : (x₂.toNat : ℤ) = x₂ := by omega
            rw [Nat.cast_mul, heq1, heq2]
            exact Finset.mul_mem_mul h1.1 h2.1
          calc (S * S).card = ((S * S).image (Nat.cast : ℕ → ℤ)).card :=
                (Finset.card_image_of_injective _ Nat.cast_injective).symm
            _ ≤ (A * A).card := Finset.card_le_card hsub
        exact ⟨S, hS_pos, hS_ne, by omega, hS_add, hS_mul⟩
      · let S : Finset ℕ := Aneg.image (fun x => (-x).toNat)
        have hS_pos : ∀ s ∈ S, 0 < s := by
          intro s hs
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
          have hx0 : x < 0 := (Finset.mem_filter.mp hx).2
          omega
        have hS_card : S.card = Aneg.card := by
          apply Finset.card_image_of_injOn
          intro x hx y hy hxy
          dsimp only at hxy
          have hx0 : x < 0 := (Finset.mem_filter.mp hx).2
          have hy0 : y < 0 := (Finset.mem_filter.mp hy).2
          omega
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hS_add : (S + S).card ≤ (A + A).card := by
          have hsub : (S + S).image (fun n : ℕ => -(n : ℤ)) ⊆ A + A := by
            intro z hz
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
            obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp hn
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hs₁
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hs₂
            have h1 := Finset.mem_filter.mp hx₁
            have h2 := Finset.mem_filter.mp hx₂
            have heq : -(((-x₁).toNat + (-x₂).toNat : ℕ) : ℤ) = x₁ + x₂ := by omega
            rw [heq]
            exact Finset.add_mem_add h1.1 h2.1
          have hinj : Function.Injective (fun n : ℕ => -(n : ℤ)) :=
            neg_injective.comp Nat.cast_injective
          calc (S + S).card = ((S + S).image (fun n : ℕ => -(n : ℤ))).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (A + A).card := Finset.card_le_card hsub
        have hS_mul : (S * S).card ≤ (A * A).card := by
          have hsub : (S * S).image (Nat.cast : ℕ → ℤ) ⊆ A * A := by
            intro z hz
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
            obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_mul.mp hn
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hs₁
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hs₂
            have h1 := Finset.mem_filter.mp hx₁
            have h2 := Finset.mem_filter.mp hx₂
            have heq1 : ((-x₁).toNat : ℤ) = -x₁ := by omega
            have heq2 : ((-x₂).toNat : ℤ) = -x₂ := by omega
            have heq : (((-x₁).toNat * (-x₂).toNat : ℕ) : ℤ) = x₁ * x₂ := by
              rw [Nat.cast_mul, heq1, heq2, neg_mul_neg]
            rw [heq]
            exact Finset.mul_mem_mul h1.1 h2.1
          calc (S * S).card = ((S * S).image (Nat.cast : ℕ → ℤ)).card :=
                (Finset.card_image_of_injective _ Nat.cast_injective).symm
            _ ≤ (A * A).card := Finset.card_le_card hsub
        exact ⟨S, hS_pos, hS_ne, by omega, hS_add, hS_mul⟩
    -- Step 2: Divide out `g = S.gcd id > 0` to obtain primitive `B`.
    obtain ⟨S, hS_pos, hS_ne, hS_card, hS_add, hS_mul⟩ := hS_exists
    let g : ℕ := S.gcd id
    have hg_dvd : ∀ s ∈ S, g ∣ s := fun s hs => Finset.gcd_dvd (f := id) hs
    have hg_pos : 0 < g := by
      obtain ⟨s₀, hs₀⟩ := hS_ne
      exact Nat.pos_of_dvd_of_pos (hg_dvd s₀ hs₀) (hS_pos s₀ hs₀)
    let B : Finset ℕ := S.image (· / g)
    have hB_pos : ∀ b ∈ B, 0 < b := by
      intro b hb
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
      have hmul : g * (s / g) = s := Nat.mul_div_cancel' (hg_dvd s hs)
      have hs0 : 0 < s := hS_pos s hs
      by_contra h0
      have hb0 : s / g = 0 := Nat.eq_zero_of_not_pos h0
      rw [hb0, mul_zero] at hmul
      omega
    have hB_gcd : B.gcd id = 1 := by
      have hg_mul : g * B.gcd id ∣ g := by
        refine Finset.dvd_gcd fun s hs => ?_
        have h1 : g ∣ s := hg_dvd s hs
        have h2 : B.gcd id ∣ s / g := Finset.gcd_dvd (f := id) (Finset.mem_image_of_mem _ hs)
        have hmul := Nat.mul_dvd_mul_left g h2
        rwa [Nat.mul_div_cancel' h1] at hmul
      have hdvd1 : B.gcd id ∣ 1 := by
        rcases hg_mul with ⟨k, hk⟩
        have : g * (B.gcd id * k) = g * 1 := by linarith
        exact ⟨k, (Nat.mul_left_cancel hg_pos this).symm⟩
      exact Nat.eq_one_of_dvd_one hdvd1
    have hB_card : B.card = S.card := by
      apply Finset.card_image_of_injOn
      intro s₁ hs₁ s₂ hs₂ hdiv
      dsimp only at hdiv
      have h1 : g * (s₁ / g) = s₁ := Nat.mul_div_cancel' (hg_dvd s₁ hs₁)
      have h2 : g * (s₂ / g) = s₂ := Nat.mul_div_cancel' (hg_dvd s₂ hs₂)
      rw [← h1, ← h2, hdiv]
    have hB_add : (B + B).card ≤ (S + S).card := by
      have hsub : (B + B).image (g * ·) ⊆ S + S := by
        intro n hn
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hm
        obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hb₂
        rw [mul_add, Nat.mul_div_cancel' (hg_dvd s₁ hs₁),
          Nat.mul_div_cancel' (hg_dvd s₂ hs₂)]
        exact Finset.add_mem_add hs₁ hs₂
      have hinj : Function.Injective (fun m : ℕ => g * m) := fun _ _ h => Nat.mul_left_cancel hg_pos h
      calc (B + B).card = ((B + B).image (g * ·)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (S + S).card := Finset.card_le_card hsub
    have hB_mul : (B * B).card ≤ (S * S).card := by
      have hsub : (B * B).image (g * g * ·) ⊆ S * S := by
        intro n hn
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_mul.mp hm
        obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hb₂
        have heq : g * g * (s₁ / g * (s₂ / g)) = (g * (s₁ / g)) * (g * (s₂ / g)) := by ring
        rw [heq, Nat.mul_div_cancel' (hg_dvd s₁ hs₁),
          Nat.mul_div_cancel' (hg_dvd s₂ hs₂)]
        exact Finset.mul_mem_mul hs₁ hs₂
      have hgg_pos : 0 < g * g := Nat.mul_pos hg_pos hg_pos
      have hinj : Function.Injective (fun m : ℕ => g * g * m) :=
        fun _ _ h => Nat.mul_left_cancel hgg_pos h
      calc (B * B).card = ((B * B).image (g * g * ·)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (S * S).card := Finset.card_le_card hsub
    exact ⟨B, hB_pos, hB_gcd, by omega, hB_add.trans hS_add, hB_mul.trans hS_mul⟩
