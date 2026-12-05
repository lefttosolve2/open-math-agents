import OMAStatements.S_arxiv_2006_02922
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Taylor

namespace OMA.S_arxiv_2006_02922

open Polynomial

lemma orbit_fixed : orbit.comp shift = orbit := by
  simp only [orbit, sub_comp, pow_comp, X_comp, mul_comp, C_comp]
  rw [shift, add_pow_char _ _ 3, map_pow]
  ring

lemma orbit_degree : orbit.natDegree = 3 := by
  have hlinear : (C ((X : Coeff) ^ 2) * (X : Plane)).natDegree < 3 :=
    (natDegree_C_mul_le _ _).trans_lt (by simp)
  have hcubic : (X ^ 3 : Plane).natDegree = 3 := natDegree_X_pow 3
  unfold orbit
  rw [natDegree_sub_eq_left_of_natDegree_lt, hcubic]
  rwa [hcubic]

lemma orbit_monic : orbit.Monic := by
  rw [Monic.def, leadingCoeff, orbit_degree]
  simp only [orbit, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
  simp

lemma degree_dvd_of_fixed (p : Plane) (hfixed : p.comp shift = p)
    (hpos : 0 < p.natDegree) : 3 ∣ p.natDegree := by
  let n := p.natDegree - 1
  have hn : n + 1 = p.natDegree := Nat.sub_add_cancel hpos
  have hsmall : (hasseDeriv n p).natDegree < 2 := by
    have hle := natDegree_hasseDeriv_le p n
    rw [← hn, Nat.add_sub_cancel_left] at hle
    exact hle.trans_lt (Nat.lt_succ_self 1)
  have heval : (hasseDeriv n p).eval (X : Coeff) = p.coeff n := by
    rw [← taylor_coeff, taylor_apply]
    exact congrArg (fun f : Plane => f.coeff n) hfixed
  rw [eval_eq_sum_range' hsmall, Finset.sum_range_succ, Finset.sum_range_one] at heval
  simp only [pow_zero, pow_one, mul_one, hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul, Nat.add_comm 1 n, Nat.choose_succ_self_right] at heval
  rw [hn, coeff_natDegree] at heval
  have hz : (p.natDegree : Coeff) * p.leadingCoeff * X = 0 :=
    add_left_cancel (heval.trans (add_zero _).symm)
  have hlead : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos)
  have hz' : (p.natDegree : Coeff) * p.leadingCoeff = 0 :=
    (mul_eq_zero.mp hz).resolve_right X_ne_zero
  exact (CharP.cast_eq_zero_iff Coeff 3 _).mp ((mul_eq_zero.mp hz').resolve_right hlead)

lemma fixed_iff_comp (p : Plane) :
    p.comp shift = p ↔ ∃ q : Plane, p = q.comp orbit := by
  constructor
  · induction hdegree : p.natDegree using Nat.strong_induction_on generalizing p with
    | _ d ih =>
      intro hfixed
      by_cases hzero : p.natDegree = 0
      · exact ⟨C (p.coeff 0), by rw [C_comp]; exact eq_C_of_natDegree_eq_zero hzero⟩
      have hpos := Nat.pos_of_ne_zero hzero
      obtain ⟨k, hk⟩ := degree_dvd_of_fixed p hfixed hpos
      have hpower : (orbit ^ k).natDegree = p.natDegree := by
        rw [orbit_monic.natDegree_pow, orbit_degree, hk, Nat.mul_comm]
      let r := p - C p.leadingCoeff * orbit ^ k
      have hle : r.natDegree ≤ p.natDegree :=
        (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans_eq hpower))
      have hlt : r.natDegree < p.natDegree := by
        refine lt_of_le_of_ne hle fun heq => ?_
        have hlead : r.leadingCoeff ≠ 0 :=
          leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (heq.symm ▸ hpos))
        apply hlead
        rw [← coeff_natDegree, heq]
        change p.coeff p.natDegree - (C p.leadingCoeff * orbit ^ k).coeff p.natDegree = 0
        rw [coeff_natDegree, coeff_C_mul, ← hpower, (orbit_monic.pow k).coeff_natDegree,
          mul_one, sub_self]
      have hr : r.comp shift = r := by
        simp only [r, sub_comp, hfixed, C_mul_comp, pow_comp, orbit_fixed]
      obtain ⟨q, hq⟩ := ih r.natDegree (hlt.trans_eq hdegree) r rfl hr
      refine ⟨q + C p.leadingCoeff * X ^ k, ?_⟩
      rw [add_comp, C_mul_comp, pow_comp, X_comp, ← hq]
      exact (sub_add_cancel p _).symm
  · rintro ⟨q, rfl⟩
    rw [comp_assoc, orbit_fixed]

end OMA.S_arxiv_2006_02922

open OMA.S_arxiv_2006_02922

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_02922.main := by
  refine ⟨fixed_iff_comp, fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨q, hq⟩ := (fixed_iff_comp p.fst).mp (congrArg TrivSqZeroExt.fst hp)
    obtain ⟨r, hr⟩ := (fixed_iff_comp p.snd).mp (congrArg TrivSqZeroExt.snd hp)
    exact ⟨q, r, TrivSqZeroExt.ext hq hr⟩
  · rintro ⟨q, r, rfl⟩
    exact TrivSqZeroExt.ext ((fixed_iff_comp _).mpr ⟨q, rfl⟩)
      ((fixed_iff_comp _).mpr ⟨r, rfl⟩)
