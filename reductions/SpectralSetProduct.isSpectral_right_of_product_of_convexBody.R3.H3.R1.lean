import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3
import Mathlib

/-!
Reduction of `SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R3.H3` (primitive convex
bodies in dimension `n ≥ 4`) by proving unconditionally that any convex body with nonempty interior
has positive finite Lebesgue measure (`0 < volume A` and `volume A ≠ ⊤`), then splitting the
smallest open dimension `n = 4` (`H1`) from `5 ≤ n` (`H2`).
-/

namespace OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H3_R1

open MeasureTheory SpectralSetProduct

private lemma convexBody_measure_pos_and_ne_top {n : ℕ} (A : ConvexBody (Fin n → ℝ))
    (hInt : (interior (A : Set (Fin n → ℝ))).Nonempty) :
    0 < volume (A : Set (Fin n → ℝ)) ∧ volume (A : Set (Fin n → ℝ)) ≠ ⊤ := by
  have hpos : 0 < volume (A : Set (Fin n → ℝ)) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hInt) (measure_mono interior_subset)
  have hlt : volume (A : Set (Fin n → ℝ)) < ⊤ := A.isCompact.measure_lt_top
  exact ⟨hpos, hlt.ne⟩

/-- Smallest open dimension `n = 4` for primitive convex bodies (`0 < volume A < ⊤`). -/
def H1 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (A : ConvexBody (Fin 4 → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin 4 → ℝ))).Nonempty →
      0 < volume (A : Set (Fin 4 → ℝ)) → volume (A : Set (Fin 4 → ℝ)) ≠ ⊤ →
      Bornology.IsBounded B → MeasurableSet B →
      (¬ ∃ (k l : ℕ) (e : (Fin 4 → ℝ) ≃L[ℝ] (Fin (k + l) → ℝ))
        (K : ConvexBody (Fin k → ℝ)) (L : ConvexBody (Fin l → ℝ)),
        0 < k ∧ 0 < l ∧ k + l = 4 ∧
        (interior (K : Set (Fin k → ℝ))).Nonempty ∧ (interior (L : Set (Fin l → ℝ))).Nonempty ∧
        e '' (A : Set (Fin 4 → ℝ)) = productSet (K : Set (Fin k → ℝ)) (L : Set (Fin l → ℝ))) →
      isSpectral (productSet (A : Set (Fin 4 → ℝ)) B) → isSpectral B

/-- Higher dimensions `5 ≤ n` for primitive convex bodies (`0 < volume A < ⊤`). -/
def H2 : Prop :=
  ∀ (n m : ℕ), 5 ≤ n → 0 < m →
    ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin n → ℝ))).Nonempty →
      0 < volume (A : Set (Fin n → ℝ)) → volume (A : Set (Fin n → ℝ)) ≠ ⊤ →
      Bornology.IsBounded B → MeasurableSet B →
      (¬ ∃ (k l : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] (Fin (k + l) → ℝ))
        (K : ConvexBody (Fin k → ℝ)) (L : ConvexBody (Fin l → ℝ)),
        0 < k ∧ 0 < l ∧ k + l = n ∧
        (interior (K : Set (Fin k → ℝ))).Nonempty ∧ (interior (L : Set (Fin l → ℝ))).Nonempty ∧
        e '' (A : Set (Fin n → ℝ)) = productSet (K : Set (Fin k → ℝ)) (L : Set (Fin l → ℝ))) →
      isSpectral (productSet (A : Set (Fin n → ℝ)) B) → isSpectral B

theorem main : H1 → H2 →
    OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3.H3 := by
  intro h1 h2 n m hn4 hm A B hInt hBbd hBm hprim hspec
  obtain ⟨hpos, hfin⟩ := convexBody_measure_pos_and_ne_top A hInt
  by_cases hn4' : n = 4
  · subst hn4'
    exact h1 m hm A B hInt hpos hfin hBbd hBm hprim hspec
  · exact h2 n m (by omega) hm A B hInt hpos hfin hBbd hBm hprim hspec

end OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H3_R1
