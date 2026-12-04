import OMAStatements.S_arxiv_1910_03037
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

open scoped BigOperators
open PowerSeries

namespace OMA.ArXiv191003037

def squareRootCoeff {k : Type*} [Field k] (f : ℕ → k) (a : k) : ℕ → k
  | 0 => a
  | n + 1 =>
      (f (n + 1) -
        ∑ i : Fin n, squareRootCoeff f a (i.val + 1) * squareRootCoeff f a (n - i.val)) /
        (2 * a)
termination_by n => n
decreasing_by
  · exact Nat.succ_lt_succ i.isLt
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem exists_series_square_root {k : Type*} [Field k] (f : PowerSeries k)
    (a : k) (ha : a ≠ 0) (hchar : ringChar k ≠ 2) (hf : a ^ 2 = constantCoeff f) :
    ∃ g : PowerSeries k, IsUnit g ∧ g ^ 2 = f := by
  let b := squareRootCoeff (fun n => coeff n f) a
  have hb₀ : b 0 = a := by simp [b, squareRootCoeff]
  have hdenom : (2 * a : k) ≠ 0 := mul_ne_zero (Ring.two_ne_zero hchar) ha
  refine ⟨PowerSeries.mk b, ?_, ?_⟩
  · apply isUnit_iff_constantCoeff.mpr
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hb₀]
    exact isUnit_iff_ne_zero.mpr ha
  · apply PowerSeries.ext
    intro m
    cases m with
    | zero =>
        rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
          coeff_mk, hb₀, hf, coeff_zero_eq_constantCoeff_apply]
    | succ n =>
        have hb : b (n + 1) * (2 * a) =
            coeff (n + 1) f - ∑ i : Fin n, b (i.val + 1) * b (n - i.val) := by
          apply (eq_div_iff hdenom).mp
          change squareRootCoeff (fun m => coeff m f) a (n + 1) = _
          rw [squareRootCoeff]
        rw [pow_two, coeff_mul]
        simp only [coeff_mk]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => b i * b j),
          Finset.sum_range_succ',
          Finset.sum_range_succ]
        simp only [Nat.add_sub_add_right, Nat.sub_self, Nat.sub_zero, hb₀]
        rw [← Fin.sum_univ_eq_sum_range]
        calc
          _ = b (n + 1) * (2 * a) + ∑ i : Fin n, b (i.val + 1) * b (n - i.val) := by ring
          _ = _ := by rw [hb, sub_add_cancel]

theorem index_squares {k : Type*} [Field k] [Finite k] (hchar : ringChar k ≠ 2) :
    (powMonoidHom 2 : kˣ →* kˣ).range.index = 2 := by
  let f : kˣ →* kˣ := powMonoidHom 2
  change f.range.index = 2
  rw [Subgroup.index_range, Nat.card_eq_two_iff' (1 : f.ker)]
  have hneg : (-1 : kˣ) ∈ f.ker := by
    change (-1 : kˣ) ^ 2 = 1
    exact Units.sq_eq_sq_iff_eq_or_eq_neg.mpr (Or.inr rfl) |>.trans (one_pow 2)
  have hne : (-1 : kˣ) ≠ 1 := by
    intro h
    exact Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Units.val h)
  refine ⟨⟨-1, hneg⟩, fun h => hne (congrArg Subtype.val h), ?_⟩
  intro x hx
  have hs : (x : kˣ) ^ 2 = (1 : kˣ) ^ 2 := (show f x = 1 from x.property).trans (one_pow 2).symm
  rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact (hx (Subtype.ext h)).elim
  · exact Subtype.ext h

end OMA.ArXiv191003037

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k _ _ hchar
  dsimp only
  let reduction := Units.map ((PowerSeries.constantCoeff (R := k)).toMonoidHom)
  change (powMonoidHom 2 : (PowerSeries k)ˣ →* (PowerSeries k)ˣ).range =
    (powMonoidHom 2 : kˣ →* kˣ).range.comap reduction ∧ _
  have heq : (powMonoidHom 2 : (PowerSeries k)ˣ →* (PowerSeries k)ˣ).range =
      (powMonoidHom 2 : kˣ →* kˣ).range.comap reduction := by
    ext u
    change (∃ v : (PowerSeries k)ˣ, v ^ 2 = u) ↔ ∃ a : kˣ, a ^ 2 = reduction u
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨reduction v, (map_pow reduction v 2).symm⟩
    · rintro ⟨a, ha⟩
      have hc : (a : k) ^ 2 = constantCoeff (u : PowerSeries k) := congrArg Units.val ha
      obtain ⟨g, ⟨v, rfl⟩, hv⟩ := OMA.ArXiv191003037.exists_series_square_root (u : PowerSeries k)
        (a : k) a.ne_zero hchar hc
      exact ⟨v, Units.ext hv⟩
  refine ⟨heq, ?_⟩
  have hsurj : Function.Surjective reduction := by
    intro a
    refine ⟨Units.map ((PowerSeries.C (R := k)).toMonoidHom) a, Units.ext ?_⟩
    exact constantCoeff_C (a : k)
  rw [heq, Subgroup.index_comap_of_surjective _ hsurj]
  exact OMA.ArXiv191003037.index_squares hchar
