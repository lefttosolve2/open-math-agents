import OMAStatements.S_arxiv_1910_03037
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination

namespace OMA.X_arxiv_1910_03037

open PowerSeries Finset

private noncomputable def rootCoeffs {k : Type*} [Field k] (f : PowerSeries k) (a : k)
    (n : ℕ) : k :=
  match n with
  | 0 => a
  | n + 1 => (coeff (n + 1) f -
      ∑ i : Fin n, rootCoeffs f a (i.val + 1) * rootCoeffs f a (n - i.val)) / (2 * a)
termination_by n
decreasing_by
  all_goals have hi := i.isLt; omega

private theorem rootSquare {k : Type*} [Field k] (f : PowerSeries k) (a : k)
    (ha : a ^ 2 = constantCoeff f) (hd : (2 : k) * a ≠ 0) :
    (mk (rootCoeffs f a)) ^ 2 = f := by
  ext n
  cases n with
  | zero =>
    change coeff 0 ((mk (rootCoeffs f a)) ^ 2) = coeff 0 f
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
      coeff_mk, rootCoeffs, coeff_zero_eq_constantCoeff_apply]
    exact ha
  | succ n =>
    change coeff (n + 1) ((mk (rootCoeffs f a)) ^ 2) = coeff (n + 1) f
    rw [pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (mk (rootCoeffs f a)) * coeff j (mk (rootCoeffs f a))) (n + 1),
      sum_range_succ, sum_range_succ']
    simp only [coeff_mk, Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
    have hmid : (∑ i ∈ range n, rootCoeffs f a (i + 1) * rootCoeffs f a (n - i)) =
        ∑ i : Fin n, rootCoeffs f a (i.val + 1) * rootCoeffs f a (n - i.val) := by
      exact (Fin.sum_univ_eq_sum_range (fun i => rootCoeffs f a (i + 1) * rootCoeffs f a (n - i)) n).symm
    rw [hmid, show rootCoeffs f a 0 = a by rw [rootCoeffs]]
    have hstep := (div_eq_iff hd).mp (rootCoeffs.eq_2 f a n).symm
    linear_combination -hstep

end OMA.X_arxiv_1910_03037

open PowerSeries OMA.X_arxiv_1910_03037 in
set_option maxHeartbeats 1700000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k field finite hchar squares seriesSquares reduction
  classical
  have hred : Function.Surjective reduction := by
    intro a
    refine ⟨Units.map (C (R := k)).toMonoidHom a, Units.ext ?_⟩
    change constantCoeff (C (a : k)) = (a : k)
    simp
  have hsub : seriesSquares = squares.comap reduction := by
    ext v
    change (∃ w : (PowerSeries k)ˣ, w ^ 2 = v) ↔ ∃ a : kˣ, a ^ 2 = reduction v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨reduction w, (map_pow reduction w 2).symm⟩
    · rintro ⟨a, ha⟩
      have hc : (a : k) ^ 2 = constantCoeff (v : PowerSeries k) :=
        congrArg (fun u : kˣ => (u : k)) ha
      let r := mk (rootCoeffs (v : PowerSeries k) (a : k))
      have hrc : constantCoeff r = a := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, rootCoeffs]
      have hr := PowerSeries.isUnit_iff_constantCoeff.mpr (hrc ▸ a.isUnit)
      refine ⟨hr.unit, Units.ext ?_⟩
      change (↑hr.unit : PowerSeries k) ^ 2 = ↑v
      rw [hr.unit_spec]
      exact rootSquare _ _ hc (mul_ne_zero (Ring.two_ne_zero hchar) a.ne_zero)
  refine ⟨hsub, ?_⟩
  rw [hsub, Subgroup.index_comap_of_surjective _ hred]
  change (powMonoidHom 2 : kˣ →* kˣ).range.index = 2
  rw [Subgroup.index_range]
  let f : kˣ →* kˣ := powMonoidHom 2
  change Nat.card f.ker = 2
  rw [Nat.card_eq_two_iff' (1 : f.ker)]
  let neg : f.ker := ⟨-1, by change (-1 : kˣ) ^ 2 = 1; simp⟩
  have hneg : neg ≠ 1 := by
    intro h
    exact Ring.neg_one_ne_one_of_char_ne_two hchar
      (congrArg (fun x : f.ker => ((x : kˣ) : k)) h)
  refine ⟨neg, hneg, fun x hx => ?_⟩
  have hx' : ((x : kˣ) : k) ^ 2 = 1 :=
    congrArg (fun u : kˣ => (u : k)) (MonoidHom.mem_ker.mp x.property)
  rcases sq_eq_one_iff.mp hx' with h | h
  · exact (hx (Subtype.ext (Units.ext h))).elim
  · exact Subtype.ext (Units.ext h)
