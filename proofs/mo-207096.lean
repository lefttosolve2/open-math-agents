import OMAStatements.S_mo_207096
import Mathlib

/-!
The Newton polyhedron of a finite set `S` of exponents is `{v ≥ 0 | v ≥ w for some
w ∈ conv(S)}`. Since `conv(S + T) = conv S + conv T` and `conv S + conv S = 2 conv S` (convexity),
`conv(A + A + B + B + B) = 2 conv A + 3 conv B`; the slack `v - w ≥ 0` is absorbed into the
`A`-part, which stays nonnegative because `conv A` consists of nonnegative vectors.
-/

open OMA.S_mo_207096
open scoped Pointwise

namespace OMA.P_mo_207096

variable {n : ℕ}

/-- The cast of exponent vectors to rational vectors, as an additive map. -/
def φ : (Fin n → ℕ) →+ (Fin n → ℚ) :=
  AddMonoidHom.pi fun j => (Nat.castAddMonoidHom ℚ).comp (Pi.evalAddMonoidHom (fun _ => ℕ) j)

theorem φ_apply (a : Fin n → ℕ) (j : Fin n) : φ a j = (a j : ℚ) := rfl

theorem φ_inj : Function.Injective (φ (n := n)) := by
  intro a b h
  funext j
  have := congrFun h j
  simp only [φ_apply, Nat.cast_inj] at this
  exact this

/-- The convex hull of the cast exponents. -/
def CH (A : Finset (Fin n → ℕ)) : Set (Fin n → ℚ) := convexHull ℚ ((φ : (Fin n → ℕ) → _) '' A)

theorem CH_nonneg (A : Finset (Fin n → ℕ)) : ∀ w ∈ CH A, 0 ≤ w := by
  have : CH A ⊆ {w | 0 ≤ w} := by
    refine convexHull_min ?_ (convex_Ici 0)
    rintro _ ⟨a, _, rfl⟩
    intro j
    simp [φ_apply]
  exact fun w hw => this hw

theorem NP_eq (A : Finset (Fin n → ℕ)) :
    NP A = {v | 0 ≤ v ∧ ∃ w ∈ CH A, w ≤ v} := by
  ext v
  simp only [NP, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hv, c, hc0, hc1, hcv⟩
    refine ⟨fun j => hv j, ∑ a ∈ A, c a • φ a, ?_, fun j => ?_⟩
    · refine (convex_convexHull ℚ _).sum_mem hc0 hc1 (fun a ha => ?_)
      exact subset_convexHull ℚ _ ⟨a, ha, rfl⟩
    · simpa [Finset.sum_apply, φ_apply] using hcv j
  · rintro ⟨hv, w, hw, hwv⟩
    refine ⟨fun j => hv j, ?_⟩
    have hw' : w ∈ convexHull ℚ (↑(A.image φ) : Set (Fin n → ℚ)) := by
      rw [Finset.coe_image]; exact hw
    rw [Finset.convexHull_eq] at hw'
    obtain ⟨wt, hwt0, hwt1, hwtc⟩ := hw'
    refine ⟨fun a => wt (φ a), fun a ha => hwt0 _ (Finset.mem_image_of_mem _ ha), ?_, ?_⟩
    · rw [← hwt1, Finset.sum_image (fun a _ b _ h => φ_inj h)]
    · intro j
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt1] at hwtc
      have := hwv j
      rw [← hwtc, Finset.sum_apply, Finset.sum_image (fun a _ b _ h => φ_inj h)] at this
      simpa [φ_apply] using this

theorem CH_add (A B : Finset (Fin n → ℕ)) : CH (A + B) = CH A + CH B := by
  simp only [CH, Finset.coe_add, Set.image_add, convexHull_add]

theorem CH_two (A : Finset (Fin n → ℕ)) : CH A + CH A = (2 : ℚ) • CH A := by
  simp only [CH]
  rw [show (2 : ℚ) = 1 + 1 by norm_num, (convex_convexHull ℚ _).add_smul zero_le_one zero_le_one,
    one_smul]

theorem CH_three (A : Finset (Fin n → ℕ)) : CH A + CH A + CH A = (3 : ℚ) • CH A := by
  rw [CH_two]
  simp only [CH]
  rw [show (3 : ℚ) = 2 + 1 by norm_num,
    (convex_convexHull ℚ _).add_smul (by norm_num) zero_le_one, one_smul]

theorem final : ∀ (n : ℕ) (A B : Finset (Fin n → ℕ)),
    NP (A + A + (B + B + B)) =
      {v | ∃ x ∈ NP A, ∃ y ∈ NP B, v = (2 : ℚ) • x + (3 : ℚ) • y} := by
  intro n A B
  have hCH : CH (A + A + (B + B + B)) = (2 : ℚ) • CH A + (3 : ℚ) • CH B := by
    rw [CH_add, CH_add, CH_add, CH_add, CH_two, CH_three]
  rw [NP_eq, NP_eq, NP_eq, hCH]
  ext v
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hv, w, hw, hwv⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := hw
    have ha0 := CH_nonneg A a ha
    have hb0 := CH_nonneg B b hb
    refine ⟨a + (1 / 2 : ℚ) • (v - ((2 : ℚ) • a + (3 : ℚ) • b)), ⟨?_, a, ha, ?_⟩, b,
      ⟨hb0, b, hb, le_rfl⟩, ?_⟩
    · intro j
      have h1 := ha0 j
      have h2 := hwv j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
      linarith
    · intro j
      have h2 := hwv j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h2 ⊢
      linarith
    · funext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  · rintro ⟨x, ⟨hx0, a, ha, hax⟩, y, ⟨hy0, b, hb, hby⟩, rfl⟩
    refine ⟨fun j => ?_, (2 : ℚ) • a + (3 : ℚ) • b,
      Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb), fun j => ?_⟩
    · have := hx0 j; have := hy0 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
      linarith
    · have := hax j; have := hby j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      linarith

end OMA.P_mo_207096

theorem OMA.solution : type_of% @OMA.S_mo_207096.main :=
  OMA.P_mo_207096.final
