import OMAStatements.S_mo_285854
import Mathlib

-- Problem: mo-285854
-- Upstream: https://mathoverflow.net/questions/285854
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux285854
open MvPolynomial

theorem eval_smul {K : Type} [Field K] (F : MvPolynomial (Fin 4) K)
    (hF : F.IsHomogeneous 3) (c : K) (x : Fin 4 → K) :
    eval (c • x) F = c ^ 3 * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : coeff d F ≠ 0 := by simpa using hd
  have h3 : ∑ i, d i = 3 := by
    have := hF hd'
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h3]
  ring

theorem exists_first {K : Type} [Field K] (z : Fin 4 → K) (hz : z ≠ 0) :
    ∃ i, z i ≠ 0 ∧ ∀ j < i, z j = 0 := by
  by_contra hcon
  push Not at hcon
  apply hz
  funext i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    by_contra hi
    obtain ⟨j, hj, hj'⟩ := hcon i hi
    exact hj' (ih j hj)

theorem aux (K : Type) [Field K] [Fintype K] [DecidableEq K] (F : MvPolynomial (Fin 4) K)
    (hF : F.IsHomogeneous 3) :
        (Finset.univ.filter (fun x : Fin 4 → K =>
          MvPolynomial.eval x F = 0 ∧ ∃ i, x i = 1 ∧ ∀ j < i, x j = 0)).card % ringChar K = 1 := by
  set p := ringChar K with hp
  have : CharP K p := ringChar.charP K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  set S := Finset.univ.filter (fun x : Fin 4 → K =>
          MvPolynomial.eval x F = 0 ∧ ∃ i, x i = 1 ∧ ∀ j < i, x j = 0) with hS
  set Z := Finset.univ.filter (fun x : Fin 4 → K => MvPolynomial.eval x F = 0) with hZ
  have hdeg : F.totalDegree < Fintype.card (Fin 4) := by
    have := hF.totalDegree_le
    simp only [Fintype.card_fin]; omega
  have hdvd : p ∣ Z.card := by
    have := char_dvd_card_solutions p hdeg
    rwa [Fintype.card_subtype] at this
  have h0 : (0 : Fin 4 → K) ∈ Z := by
    have := eval_smul F hF 0 0
    simpa [hZ] using this
  have hbij : ((Finset.univ : Finset Kˣ) ×ˢ S).card = (Z.erase 0).card := by
    refine Finset.card_bij (fun a _ => (a.1 : K) • a.2) ?_ ?_ ?_
    · rintro ⟨u, x⟩ ha
      simp only [Finset.mem_product, Finset.mem_univ, true_and, hS, Finset.mem_filter] at ha
      obtain ⟨hx, i, hi, -⟩ := ha
      simp only [Finset.mem_erase, hZ, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => ?_, by rw [eval_smul F hF, hx, mul_zero]⟩
      have := congrFun h i
      simp [hi] at this
    · rintro ⟨u, x⟩ ha ⟨v, y⟩ hb hxy
      simp only [Finset.mem_product, Finset.mem_univ, true_and, hS, Finset.mem_filter] at ha hb
      obtain ⟨-, i, hi, hi'⟩ := ha
      obtain ⟨-, k, hk, hk'⟩ := hb
      simp only at hxy
      have e1 := congrFun hxy i
      have e2 := congrFun hxy k
      simp only [Pi.smul_apply, smul_eq_mul, hi, hk, mul_one] at e1 e2
      have hik : i = k := by
        rcases lt_trichotomy i k with h | h | h
        · rw [hk' i h, mul_zero] at e1
          exact absurd e1 u.ne_zero
        · exact h
        · rw [hi' k h, mul_zero] at e2
          exact absurd e2.symm v.ne_zero
      subst hik
      rw [hk, mul_one] at e1
      have huv : u = v := Units.ext e1
      subst huv
      have : x = y := by
        funext j
        have := congrFun hxy j
        simpa using this
      rw [this]
    · intro z hz
      simp only [Finset.mem_erase, hZ, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨hz0, hzF⟩ := hz
      obtain ⟨i, hi, hi'⟩ := exists_first z hz0
      refine ⟨(Units.mk0 (z i) hi, (z i)⁻¹ • z), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, hS, Finset.mem_filter]
        refine ⟨by rw [eval_smul F hF, hzF, mul_zero], i, ?_, fun j hj => ?_⟩
        · simp [hi]
        · simp [hi' j hj]
      · simp only [Units.val_mk0]
        rw [smul_smul, mul_inv_cancel₀ hi, one_smul]
  have hcard : Z.card = Fintype.card Kˣ * S.card + 1 := by
    rw [← Finset.card_erase_add_one h0, ← hbij, Finset.card_product, Finset.card_univ]
  have hqdvd : p ∣ Fintype.card K := by
    rw [← CharP.cast_eq_zero_iff K p]
    exact Nat.cast_card_eq_zero K
  have hu : ((Fintype.card Kˣ : ℕ) : ZMod p) = -1 := by
    have h1 : Fintype.card Kˣ + 1 = Fintype.card K := by
      rw [Fintype.card_units]
      exact Nat.sub_add_cancel Fintype.card_pos
    have h2 : ((Fintype.card K : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqdvd
    rw [← h1] at h2
    push_cast at h2
    linear_combination h2
  have hZ0 : ((Z.card : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [hcard] at hZ0
  push_cast at hZ0
  rw [hu] at hZ0
  have hS1 : ((S.card : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    linear_combination -hZ0
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hS1
  rw [this]
  exact Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt

end OMA.Aux285854

theorem OMA.solution : type_of% @OMA.S_mo_285854.main := by
  intro K _ _ _ F hF
  exact OMA.Aux285854.aux K F hF
