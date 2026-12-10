import OMAStatements.S_mo_181472
import Mathlib

-- Problem: mo-181472
-- Upstream: https://mathoverflow.net/questions/181472
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_181472

open OMA.S_mo_181472
open scoped BigOperators

variable {K : Type} [Field K]

theorem disc_prod (lam : Vec5 K) (a b : K) :
    pencilDiscriminant lam a b = ∏ i : Fin 5, (a + b * lam i) := by
  simp [pencilDiscriminant, Fin.prod_univ_succ]
  ring

theorem q0_sum (x : Vec5 K) :
    quadric0 x = ∑ i : Fin 5, x i * x i := by
  simp [quadric0, Fin.sum_univ_succ]
  ring

theorem q1_sum (lam x : Vec5 K) :
    quadric1 lam x = ∑ i : Fin 5, lam i * (x i * x i) := by
  simp [quadric1, Fin.sum_univ_succ]
  ring

theorem disc_iff (lam : Vec5 K) :
    HasFiveDistinctDiscRoots lam ↔ PairwiseDistinct lam := by
  classical
  constructor
  · rintro ⟨r, _, hz, hd⟩
    have hex : ∀ k, ∃ i : Fin 5, (r k).1 + (r k).2 * lam i = 0 := by
      intro k
      have h := hz k
      rw [disc_prod, Finset.prod_eq_zero_iff] at h
      obtain ⟨i, _, hi⟩ := h
      exact ⟨i, hi⟩
    choose f hf using hex
    have ha : ∀ k, (r k).1 = -((r k).2 * lam (f k)) := by
      intro k
      exact eq_neg_of_add_eq_zero_left (hf k)
    have hinj : Function.Injective (fun k => lam (f k)) := by
      intro i j hij
      by_contra hn
      apply hd i j hn
      rw [ha i, ha j]
      change lam (f i) = lam (f j) at hij
      rw [hij]
      ring
    have hs : Function.Surjective f :=
      Finite.surjective_of_injective (fun _ _ h => hinj (congrArg lam h))
    intro i j hij heq
    obtain ⟨a, rfl⟩ := hs i
    obtain ⟨b, rfl⟩ := hs j
    exact hij (congrArg f (hinj heq))
  · intro h
    refine ⟨fun k => (-lam k, 1), ?_, ?_, ?_⟩
    · intro k
      exact Or.inr one_ne_zero
    · intro k
      rw [disc_prod, Finset.prod_eq_zero_iff]
      exact ⟨k, Finset.mem_univ _, by simp⟩
    · intro i j hij
      simp only [mul_one, one_mul]
      intro heq
      apply h i j hij
      linear_combination -heq

theorem minor_formula (lam x : Vec5 K) (i j : Fin 5) :
    jacobianMinor lam x i j = (2 : K) * 2 * x i * x j * (lam j - lam i) := by
  unfold jacobianMinor
  ring

theorem smooth_of_distinct (lam : Vec5 K) (h2 : (2 : K) ≠ 0)
    (h : PairwiseDistinct lam) : IsSmoothBaseLocus lam := by
  intro x hx
  obtain ⟨i, hi⟩ := hx.1
  by_contra hn
  have hz : ∀ j : Fin 5, j ≠ i → x j = 0 := by
    intro j hji
    by_contra hj
    apply hn
    refine ⟨i, j, ?_⟩
    rw [minor_formula]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) hi) hj)
      (sub_ne_zero.mpr (h j i hji))
  have hq := hx.2.1
  rw [q0_sum, Finset.sum_eq_single i] at hq
  · exact (mul_ne_zero hi hi) hq
  · intro j _ hji
    simp [hz j hji]
  · simp

theorem distinct_of_smooth (lam : Vec5 K) (iota : K)
    (hiota : iota * iota = -1) (h : IsSmoothBaseLocus lam) :
    PairwiseDistinct lam := by
  intro i j hij heq
  let x : Vec5 K := fun k => if k = i then 1 else if k = j then iota else 0
  have hsq : ∀ k, x k * x k =
      (if k = i then 1 else 0) + (if k = j then -1 else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp [x, hij]
    · by_cases hkj : k = j
      · subst k
        simp [x, Ne.symm hij, hiota]
      · simp [x, hki, hkj]
  have hx : OnBaseLocus lam x := by
    refine ⟨⟨i, by simp [x]⟩, ?_, ?_⟩
    · rw [q0_sum]
      simp_rw [hsq, Finset.sum_add_distrib]
      simp
    · rw [q1_sum]
      simp_rw [hsq, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      simp [heq]
  have hlin (k : Fin 5) : lam k * x k = lam i * x k := by
    by_cases hki : k = i
    · subst k
      rfl
    · by_cases hkj : k = j
      · subst k
        rw [heq]
      · simp [x, hki, hkj]
  obtain ⟨a, b, hab⟩ := h x hx
  apply hab
  unfold jacobianMinor
  calc
    (2 * x a) * (2 * lam b * x b) - (2 * x b) * (2 * lam a * x a) =
        (2 * x a) * (2 * (lam b * x b)) - (2 * x b) * (2 * (lam a * x a)) := by ring
    _ = 0 := by rw [hlin a, hlin b]; ring

end OMA.Aux_mo_181472

theorem OMA.solution : type_of% @OMA.S_mo_181472.main := by
  open OMA.S_mo_181472 OMA.Aux_mo_181472 in
  refine ⟨fun K _ lam => disc_iff lam, ?_, ?_, ?_⟩
  · intro K _ lam h2 h
    exact smooth_of_distinct lam h2 ((disc_iff lam).mp h)
  · intro K _ lam iota h2 hiota
    have hh : IsSmoothBaseLocus lam ↔ PairwiseDistinct lam :=
      ⟨distinct_of_smooth lam iota hiota, smooth_of_distinct lam h2⟩
    exact ⟨hh.trans (disc_iff lam).symm, hh⟩
  · have hd : PairwiseDistinct smoothLamQ := by
      unfold PairwiseDistinct
      decide
    refine ⟨⟨(disc_iff _).mpr hd, smooth_of_distinct _ (by norm_num) hd⟩, ?_⟩
    intro K _ iota _ hiota hs
    have hd := distinct_of_smooth _ iota hiota hs
    exact hd 0 1 (by decide) rfl
