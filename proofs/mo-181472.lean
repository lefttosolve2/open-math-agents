import OMAStatements.S_mo_181472
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181472.main := by
  open OMA.S_mo_181472 in
  have key : ∀ (K : Type) [Field K] (lam : Vec5 K),
      HasFiveDistinctDiscRoots lam ↔ PairwiseDistinct lam := by
    intro K _ lam
    constructor
    · rintro ⟨r, h1, h2, h3⟩
      have hs : ∀ k : Fin 5, ∃ s : Fin 5, (r k).1 + (r k).2 * lam s = 0 ∧ (r k).2 ≠ 0 := by
        intro k
        have h := h2 k
        unfold pencilDiscriminant at h
        have hb : (r k).2 ≠ 0 := by
          intro hb
          rw [hb] at h
          simp at h
          rcases h1 k with h1 | h1
          · exact h1 h
          · exact h1 hb
        rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · rcases mul_eq_zero.1 h with h | h
            · rcases mul_eq_zero.1 h with h | h
              · exact ⟨0, h, hb⟩
              · exact ⟨1, h, hb⟩
            · exact ⟨2, h, hb⟩
          · exact ⟨3, h, hb⟩
        · exact ⟨4, h, hb⟩
      choose s hs1 hs2 using hs
      have hne : ∀ k l : Fin 5, k ≠ l → lam (s k) ≠ lam (s l) := by
        intro k l hkl heq
        apply h3 k l hkl
        have e1 : (r k).1 = -((r k).2 * lam (s k)) := by linear_combination hs1 k
        have e2 : (r l).1 = -((r l).2 * lam (s l)) := by linear_combination hs1 l
        rw [e1, e2, heq]; ring
      have hinj : Function.Injective s := by
        intro k l h
        by_contra hkl
        exact hne k l hkl (by rw [h])
      have hsurj : Function.Surjective s := Finite.injective_iff_surjective.1 hinj
      intro i j hij heq
      obtain ⟨k, rfl⟩ := hsurj i
      obtain ⟨l, rfl⟩ := hsurj j
      have : k ≠ l := fun h => hij (by rw [h])
      exact hne k l this heq
    · intro hd
      refine ⟨fun k => (-lam k, 1), ?_, ?_, ?_⟩
      · intro k; right; simp
      · intro k
        unfold pencilDiscriminant
        fin_cases k <;> simp
      · intro i j hij
        simp only [mul_one, one_mul]
        intro h
        apply hd i j hij
        linear_combination -h
  open OMA.S_mo_181472 in
  have smooth : ∀ (K : Type) [Field K] (lam : Vec5 K), (2 : K) ≠ 0 →
      PairwiseDistinct lam → IsSmoothBaseLocus lam := by
    intro K _ lam h2 hd x ⟨⟨i, hi⟩, h0, h1⟩
    by_contra hns
    have hm : ∀ a b : Fin 5, jacobianMinor lam x a b = 0 := by
      intro a b; by_contra h; exact hns ⟨a, b, h⟩
    have hm' : ∀ a b : Fin 5, x a * x b * (lam b - lam a) = 0 := by
      intro a b
      have := hm a b
      unfold jacobianMinor at this
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      have : 4 * (x a * x b * (lam b - lam a)) = 0 := by linear_combination this
      exact (mul_eq_zero.1 this).resolve_left h4
    have hall : ∀ a : Fin 5, x a ≠ 0 → lam a = lam i := by
      intro a ha
      have := hm' i a
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hi
        · exact absurd h ha
      · have := sub_eq_zero.1 h; exact this
    have hother : ∃ j, j ≠ i ∧ x j ≠ 0 := by
      by_contra hno
      push_neg at hno
      have hq : quadric0 x = x i * x i := by
        have e : quadric0 x = ∑ m, x m * x m := by
          simp [quadric0, Fin.sum_univ_five]
        rw [e]
        apply Finset.sum_eq_single i
        · intro b _ hb; rw [hno b hb]; ring
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hq] at h0
      exact hi (mul_self_eq_zero.1 h0)
    obtain ⟨j, hji, hj⟩ := hother
    exact hd j i hji (hall j hj)
  open OMA.S_mo_181472 in
  have nonsmooth : ∀ (K : Type) [Field K] (lam : Vec5 K) (ι : K), ι * ι = -1 →
      ¬ PairwiseDistinct lam → ¬ IsSmoothBaseLocus lam := by
    intro K _ lam ι hι hnd hs
    unfold PairwiseDistinct at hnd
    push_neg at hnd
    obtain ⟨i, j, hij, hlam⟩ := hnd
    let x : Vec5 K := fun m => if m = i then 1 else if m = j then ι else 0
    have hxx : ∀ m, x m * x m = (if m = i then (1 : K) else 0) + (if m = j then ι * ι else 0) := by
      intro m
      by_cases a : m = i
      · have hmj : m ≠ j := fun h => hij (a ▸ h)
        have hxm : x m = 1 := by simp only [x]; rw [if_pos a]
        rw [hxm, if_pos a, if_neg hmj]; ring
      · by_cases b : m = j
        · have hxm : x m = ι := by simp only [x]; rw [if_neg a, if_pos b]
          rw [hxm, if_neg a, if_pos b]; ring
        · have hxm : x m = 0 := by simp only [x]; rw [if_neg a, if_neg b]
          rw [hxm, if_neg a, if_neg b]; ring
    have hq0 : quadric0 x = 0 := by
      have e : quadric0 x = ∑ m, x m * x m := by
        simp [quadric0, Fin.sum_univ_five]
      rw [e]
      simp only [hxx, Finset.sum_add_distrib]
      simp
      linear_combination hι
    have hq1 : quadric1 lam x = 0 := by
      have e : quadric1 lam x = ∑ m, lam m * (x m * x m) := by
        simp [quadric1, Fin.sum_univ_five]
      rw [e]
      simp only [hxx, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      simp
      rw [← hlam]
      linear_combination lam i * hι
    have := hs x ⟨⟨i, by simp [x]⟩, hq0, hq1⟩
    obtain ⟨a, b, hab⟩ := this
    apply hab
    unfold jacobianMinor
    have : x a * x b * (lam b - lam a) = 0 := by
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = a
        · subst hb; ring
        · by_cases hb2 : b = j
          · subst hb2; rw [hlam]; ring
          · simp [x, hb, hb2]
      · by_cases ha2 : a = j
        · subst ha2
          by_cases hb : b = i
          · subst hb; rw [hlam]; ring
          · by_cases hb2 : b = a
            · subst hb2; ring
            · simp [x, hb, hb2]
        · simp [x, ha, ha2]
    linear_combination 4 * this
  open OMA.S_mo_181472 in
  refine ⟨key, ?_, ?_, ?_⟩
  · intro K _ lam h2 h
    exact smooth K lam h2 ((key K lam).1 h)
  · intro K _ lam ι h2 hι
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hnd
      exact nonsmooth K lam ι hι (fun hd => hnd ((key K lam).2 hd)) h
    · exact smooth K lam h2 ((key K lam).1 h)
    · by_contra hnd
      exact nonsmooth K lam ι hι hnd h
    · exact smooth K lam h2 h
  · have hd : PairwiseDistinct smoothLamQ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [smoothLamQ]
    refine ⟨⟨(key Rat smoothLamQ).2 hd, smooth Rat smoothLamQ (by norm_num) hd⟩, ?_⟩
    intro K _ ι h2 hι
    apply nonsmooth K _ ι hι
    intro hd'
    exact hd' 0 1 (by decide) (by simp [singularLam])