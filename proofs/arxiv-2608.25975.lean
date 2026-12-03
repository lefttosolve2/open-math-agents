import OMAStatements.S_arxiv_2608_25975

/-!
Affine/homogeneous rational/integer points on smooth conics: whole root
arxiv-2608.25975, not the Birch and Swinnerton-Dyer conjecture.

Source: Fabio Ferrari Ruffino, "Introduction to the Birch and Swinnerton-Dyer
Conjecture", Lemma 2.1 in Section 2.2.1 (Problem P1), Matemática Contemporânea
61 (2025), 153-173, https://doi.org/10.1007/s44425-025-00035-2;
arXiv:2608.25975. Journal publication verified; peer-review status not
independently verified here.
Canonical statement/definitions: @yhay81, PR #140418.
Uses: #140418 (definitions only).

Own fresh construction: a nonzero homogeneous point either divides into the
affine chart or gives a point at infinity. Explicit cofactor identities force
one of three directions to have nonzero linear coefficient; moving along it
constructs an affine point. Clear its two denominators to construct an integer
homogeneous point with nonzero last coordinate. All requested equivalences
are proved. No external proof code, infinitude theorem, projective-geometry
classification or BSD result is assumed.
-/

namespace OMA.Conic260825975

open OMA.S_arxiv_2608_25975

def affine (a b c d e f x y : ℚ) : ℚ :=
  a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f

def homogeneous (a b c d e f x y u : ℚ) : ℚ :=
  a * x ^ 2 + b * x * y + c * y ^ 2 + d * x * u + e * y * u + f * u ^ 2

def delta (a b c d e f : ℚ) : ℚ :=
  8 * a * c * f - 2 * a * e ^ 2 - 2 * b ^ 2 * f + 2 * b * d * e - 2 * c * d ^ 2

lemma choose_direction (a b c d e f x y : ℚ) (hd : delta a b c d e f ≠ 0)
    (hxy : (x, y) ≠ (0, 0)) :
    ∃ v w : ℚ, (2 * a * x + b * y) * v + (b * x + 2 * c * y) * w + (d * x + e * y) ≠ 0 := by
  by_cases hC : d * x + e * y = 0
  · by_cases hA : 2 * a * x + b * y = 0
    · by_cases hB : b * x + 2 * c * y = 0
      · have hdx : delta a b c d e f * x = 0 := by
          dsimp [delta]
          linear_combination (4 * c * f - e ^ 2) * hA +
            (d * e - 2 * b * f) * hB + (b * e - 2 * c * d) * hC
        have hdy : delta a b c d e f * y = 0 := by
          dsimp [delta]
          linear_combination (d * e - 2 * b * f) * hA +
            (4 * a * f - d ^ 2) * hB + (b * d - 2 * a * e) * hC
        have hx : x = 0 := (mul_eq_zero.mp hdx).resolve_left hd
        have hy : y = 0 := (mul_eq_zero.mp hdy).resolve_left hd
        exact False.elim (hxy (by simp [hx, hy]))
      · exact ⟨0, 1, by simpa only [mul_zero, mul_one, zero_add, hC, add_zero] using hB⟩
    · exact ⟨1, 0, by simpa only [mul_zero, mul_one, add_zero, hC] using hA⟩
  · exact ⟨0, 0, by simpa only [mul_zero, zero_add] using hC⟩

lemma affine_of_point (a b c d e f x y u : ℚ) (hd : delta a b c d e f ≠ 0)
    (hxyz : (x, y, u) ≠ (0, 0, 0)) (hF : homogeneous a b c d e f x y u = 0) :
    ∃ v w : ℚ, affine a b c d e f v w = 0 := by
  by_cases hu : u = 0
  · have hxy : (x, y) ≠ (0, 0) := by
      intro h
      have hx : x = 0 := congrArg Prod.fst h
      have hy : y = 0 := congrArg Prod.snd h
      exact hxyz (by simp [hx, hy, hu])
    have hq : a * x ^ 2 + b * x * y + c * y ^ 2 = 0 := by
      simpa only [homogeneous, hu, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using hF
    obtain ⟨v, w, hL⟩ := choose_direction a b c d e f x y hd hxy
    let L := (2 * a * x + b * y) * v + (b * x + 2 * c * y) * w + (d * x + e * y)
    let lam := -affine a b c d e f v w / L
    refine ⟨v + lam * x, w + lam * y, ?_⟩
    have hid : affine a b c d e f (v + lam * x) (w + lam * y) =
        affine a b c d e f v w + lam * L + lam ^ 2 * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
      dsimp [affine, L]
      ring
    rw [hid, hq, mul_zero, add_zero]
    dsimp [lam]
    rw [div_mul_cancel₀ _ hL]
    ring
  · refine ⟨x / u, y / u, ?_⟩
    have hid : affine a b c d e f (x / u) (y / u) * u ^ 2 = homogeneous a b c d e f x y u := by
      dsimp [affine, homogeneous]
      field_simp [hu]
    have hz : affine a b c d e f (x / u) (y / u) * u ^ 2 = 0 := hid.trans hF
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hu)


lemma determinant_poly (a b c d e f : ℤ) :
    (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det =
      8 * a * c * f - 2 * a * e ^ 2 - 2 * b ^ 2 * f + 2 * b * d * e - 2 * c * d ^ 2 := by
  rw [Matrix.det_fin_three]
  change (2 * a) * (2 * c) * (2 * f) - (2 * a) * e * e - b * b * (2 * f) +
    b * e * d + d * b * e - d * (2 * c) * d = _
  ring

lemma affine_to_integer (a b c d e f : ℤ) (x y : ℚ)
    (hF : conic a b c d e f x y = 0) :
    ∃ X Y U : ℤ, U ≠ 0 ∧ hom a b c d e f X Y U = 0 := by
  let X : ℤ := x.num * (y.den : ℤ)
  let Y : ℤ := y.num * (x.den : ℤ)
  let U : ℤ := (x.den : ℤ) * (y.den : ℤ)
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have hx : x * (x.den : ℚ) = (x.num : ℚ) := by
    simpa only [Rat.num_div_den] using (div_mul_cancel₀ (x.num : ℚ) hxd)
  have hy : y * (y.den : ℚ) = (y.num : ℚ) := by
    simpa only [Rat.num_div_den] using (div_mul_cancel₀ (y.num : ℚ) hyd)
  have hX : (X : ℚ) = (U : ℚ) * x := by
    dsimp [X, U]
    push_cast
    rw [← hx]
    ring
  have hY : (Y : ℚ) = (U : ℚ) * y := by
    dsimp [Y, U]
    push_cast
    rw [← hy]
    ring
  have hscale : hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) =
      (U : ℚ) ^ 2 * conic a b c d e f x y := by
    rw [hX, hY]
    dsimp [hom, conic]
    ring
  have hQ : hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) = 0 := by
    rw [hscale, hF, mul_zero]
  have hI : hom a b c d e f X Y U = 0 := by
    dsimp only [hom] at hQ ⊢
    exact_mod_cast hQ
  have hU : U ≠ 0 := by
    dsimp [U]
    exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)
  exact ⟨X, Y, U, hU, hI⟩

end OMA.Conic260825975

open OMA.S_arxiv_2608_25975 OMA.Conic260825975

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main := by
  intro a b c d e f habc hdet
  rw [determinant_poly] at hdet
  have hd : delta (a : ℚ) b c d e f ≠ 0 := by
    dsimp only [delta]
    exact_mod_cast hdet
  have hQA : (∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) →
      (∃ v w : ℚ, conic a b c d e f v w = 0) := by
    rintro ⟨x, y, u, hnz, hH⟩
    have hHr : homogeneous a b c d e f x y u = 0 := by
      simpa only [homogeneous, hom] using hH
    obtain ⟨v, w, hF⟩ := affine_of_point a b c d e f x y u hd hnz hHr
    exact ⟨v, w, by simpa only [affine, conic] using hF⟩
  have hAJ : (∃ x y : ℚ, conic a b c d e f x y = 0) →
      ∃ X Y U : ℤ, U ≠ 0 ∧ hom a b c d e f X Y U = 0 := by
    rintro ⟨x, y, hF⟩
    exact affine_to_integer a b c d e f x y hF
  have hJI : (∃ x y u : ℤ, u ≠ 0 ∧ hom a b c d e f x y u = 0) →
      ∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨x, y, u, hu, hH⟩
    refine ⟨x, y, u, ?_, hH⟩
    intro hz
    exact hu (congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) hz)
  have hIQ : (∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) →
      ∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨x, y, u, hnz, hH⟩
    refine ⟨(x : ℚ), (y : ℚ), (u : ℚ), ?_, ?_⟩
    · intro hzero
      apply hnz
      have hxq : (x : ℚ) = 0 := congrArg (fun p : ℚ × ℚ × ℚ => p.1) hzero
      have hyq : (y : ℚ) = 0 := congrArg (fun p : ℚ × ℚ × ℚ => p.2.1) hzero
      have huq : (u : ℚ) = 0 := congrArg (fun p : ℚ × ℚ × ℚ => p.2.2) hzero
      have hx : x = 0 := by exact_mod_cast hxq
      have hy : y = 0 := by exact_mod_cast hyq
      have hu : u = 0 := by exact_mod_cast huq
      simp only [hx, hy, hu]
    · dsimp only [hom] at hH ⊢
      exact_mod_cast hH
  exact ⟨⟨fun h => hJI (hAJ h), fun h => hQA (hIQ h)⟩,
    ⟨hIQ, fun h => hJI (hAJ (hQA h))⟩, hAJ⟩
