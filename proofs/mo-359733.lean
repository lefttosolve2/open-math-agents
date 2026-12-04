import OMAStatements.S_mo_359733
import Mathlib

/-!
# Rings whose finitely-generated modules are co-hopfian

Source: https://mathoverflow.net/questions/359733
Credit: @yhay81

The question concerns rings all of whose finitely generated modules are co-hopfian, and asks
for an example with von Neumann regular center that is not itself von Neumann regular.
A comment (YCor) gives one: let `M` be the monoid `{1, x, y}` with `xy = xx = x`,
`yx = yy = y` and unit `1`, `K` a field and `A = KM`. Then the center of `A` is `K` (so it
is von Neumann regular), and `A` is not von Neumann regular because
`x − y ∉ (x − y) A (x − y) = 0`.

Stated here, for every field `K`, with `A = MonoidAlgebra K M`:

* the center of `A` (as a `K`-subalgebra) is `⊥`, the scalars `K · 1`;
* `(x − y) a (x − y) = 0` for every `a ∈ A`, while `x − y ≠ 0`;
* consequently `A` is not von Neumann regular: not every `a ∈ A` has some `b` with
  `a = a b a`.

Not stated here: that finitely generated `A`-modules are co-hopfian (the comment notes that
`A` is finite-dimensional), and the question in general.
-/


namespace OMA.X_mo_359733
open OMA.S_mo_359733 MonoidAlgebra

variable {K : Type} [Field K]

lemma decomp (a : MonoidAlgebra K T) :
    a = single T.one (a.coeff T.one) + single T.x (a.coeff T.x) + single T.y (a.coeff T.y) := by
  apply MonoidAlgebra.ext
  ext t
  cases t <;> simp [coeff_add, coeff_single, Finsupp.single_apply]

lemma m_xo : T.x * T.one = T.x := rfl
lemma m_xx : T.x * T.x = T.x := rfl
lemma m_xy : T.x * T.y = T.x := rfl
lemma m_yo : T.y * T.one = T.y := rfl
lemma m_yx : T.y * T.x = T.y := rfl
lemma m_yy : T.y * T.y = T.y := rfl
lemma m_ox : T.one * T.x = T.x := rfl
lemma m_oy : T.one * T.y = T.y := rfl

lemma left_x (a : MonoidAlgebra K T) :
    of K T T.x * a = single T.x (a.coeff T.one + a.coeff T.x + a.coeff T.y) := by
  conv_lhs => rw [decomp a]
  simp only [of_apply, mul_add, single_mul_single, m_xo, m_xx, m_xy, one_mul, single_add]

lemma left_y (a : MonoidAlgebra K T) :
    of K T T.y * a = single T.y (a.coeff T.one + a.coeff T.x + a.coeff T.y) := by
  conv_lhs => rw [decomp a]
  simp only [of_apply, mul_add, single_mul_single, m_yo, m_yx, m_yy, one_mul, single_add]

lemma right_x (a : MonoidAlgebra K T) :
    a * of K T T.x = single T.x (a.coeff T.one + a.coeff T.x) + single T.y (a.coeff T.y) := by
  conv_lhs => rw [decomp a]
  simp only [of_apply, add_mul, single_mul_single, m_ox, m_xx, m_yx, mul_one, single_add]

lemma right_y (a : MonoidAlgebra K T) :
    a * of K T T.y = single T.y (a.coeff T.one + a.coeff T.y) + single T.x (a.coeff T.x) := by
  conv_lhs => rw [decomp a]
  simp only [of_apply, add_mul, single_mul_single, m_oy, m_xy, m_yy, mul_one, single_add]
  abel

lemma kill (a : MonoidAlgebra K T) :
    (of K T T.x - of K T T.y) * a * (of K T T.x - of K T T.y) = 0 := by
  rw [sub_mul, left_x, left_y, mul_sub, sub_mul, sub_mul]
  simp only [of_apply, single_mul_single, m_xx, m_xy, m_yx, m_yy, mul_one]
  abel

lemma ne0 : (of K T T.x - of K T T.y : MonoidAlgebra K T) ≠ 0 := by
  intro h
  have := congrArg (fun z : MonoidAlgebra K T => z.coeff T.x) h
  simp [of_apply, coeff_single, Finsupp.single_apply] at this

theorem sol : ∀ (K : Type) [Field K],
      Subalgebra.center K (MonoidAlgebra K T) = ⊥ ∧
      (∀ a : MonoidAlgebra K T,
        (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * a *
          (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0) ∧
      MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y ≠ 0 ∧
      ¬ ∀ a : MonoidAlgebra K T, ∃ b, a = a * b * a := by
  intro K _
  refine ⟨le_antisymm ?_ bot_le, kill, ne0, ?_⟩
  · intro a ha
    have hc := Subalgebra.mem_center_iff.1 ha
    have h1 := hc (of K T T.x)
    have h2 := hc (of K T T.y)
    rw [left_x, right_x] at h1
    rw [left_y, right_y] at h2
    have g := congrArg (fun z : MonoidAlgebra K T => z.coeff T.y) h1
    have b := congrArg (fun z : MonoidAlgebra K T => z.coeff T.x) h2
    simp [coeff_add, coeff_single, Finsupp.single_apply] at g b
    rw [Algebra.mem_bot]
    refine ⟨a.coeff T.one, ?_⟩
    rw [coe_algebraMap]
    conv_rhs => rw [decomp a]
    simp [← g, ← b]
    rfl
  · intro h
    obtain ⟨b, hb⟩ := h (of K T T.x - of K T T.y)
    rw [kill] at hb
    exact ne0 hb

end OMA.X_mo_359733

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := OMA.X_mo_359733.sol
