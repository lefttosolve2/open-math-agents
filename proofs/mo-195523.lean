import OMAStatements.S_mo_195523
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

namespace OMA.MO195523

open OMA.S_mo_195523

/-- The map sending an integer t to 2 ^ degree * t + offset. -/
structure Affine where
  degree : ℕ
  offset : ℤ

instance : Mul Affine where
  mul a b := ⟨a.degree + b.degree, a.offset + (2 : ℤ) ^ a.degree * b.offset⟩

theorem Affine.eq_of_fields {a b : Affine} (hd : a.degree = b.degree)
    (ht : a.offset = b.offset) : a = b := by
  cases a
  cases b
  cases hd
  cases ht
  rfl

instance : Semigroup Affine where
  mul_assoc a b c := by
    apply Affine.eq_of_fields
    · exact Nat.add_assoc a.degree b.degree c.degree
    · change (a.offset + (2 : ℤ) ^ a.degree * b.offset) +
          (2 : ℤ) ^ (a.degree + b.degree) * c.offset =
        a.offset + (2 : ℤ) ^ a.degree * (b.offset + (2 : ℤ) ^ b.degree * c.offset)
      rw [pow_add]
      ring

instance : IsCancelMul Affine where
  mul_left_cancel a b c h := by
    have hd := congrArg Affine.degree h
    have ht := congrArg Affine.offset h
    change a.degree + b.degree = a.degree + c.degree at hd
    change a.offset + (2 : ℤ) ^ a.degree * b.offset =
      a.offset + (2 : ℤ) ^ a.degree * c.offset at ht
    apply Affine.eq_of_fields (Nat.add_left_cancel hd)
    exact mul_left_cancel₀ (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0)) (add_left_cancel ht)
  mul_right_cancel c a b h := by
    have hd := congrArg Affine.degree h
    have ht := congrArg Affine.offset h
    change a.degree + c.degree = b.degree + c.degree at hd
    change a.offset + (2 : ℤ) ^ a.degree * c.offset =
      b.offset + (2 : ℤ) ^ b.degree * c.offset at ht
    have hdegree := Nat.add_right_cancel hd
    rw [hdegree] at ht
    exact Affine.eq_of_fields hdegree (add_right_cancel ht)

def evenMap : Affine := ⟨1, 0⟩

def oddMap : Affine := ⟨1, 1⟩

theorem evenMap_ne_oddMap : evenMap ≠ oddMap := by
  intro h
  have ht := congrArg Affine.offset h
  change (0 : ℤ) = 1 at ht
  omega

theorem evenMap_mul_ne_oddMap_mul (x y : Affine) : evenMap * x ≠ oddMap * y := by
  intro h
  have ht := congrArg Affine.offset h
  change 0 + 2 * x.offset = 1 + 2 * y.offset at ht
  omega

theorem pair_left_cancellable : IsLeftCancellableInPower ({evenMap, oddMap} : Set Affine) := by
  refine ⟨⟨evenMap, by simp⟩, ?_⟩
  intro B C _ _ h
  have recover {U V : Set Affine}
      (hUV : setMul {evenMap, oddMap} U = setMul {evenMap, oddMap} V) : U ⊆ V := by
    intro x hx
    have hm : evenMap * x ∈ setMul {evenMap, oddMap} U :=
      ⟨evenMap, by simp, x, hx, rfl⟩
    rw [hUV] at hm
    obtain ⟨a, ha, y, hy, hab⟩ := hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · rwa [← mul_left_cancel hab]
    · exact (evenMap_mul_ne_oddMap_mul x y hab.symm).elim
  exact Set.Subset.antisymm (recover h) (recover h.symm)

theorem not_P1 : ¬ P1 Affine := by
  intro h
  obtain ⟨x, hx⟩ := h _ pair_left_cancellable
  have he : evenMap ∈ ({evenMap, oddMap} : Set Affine) := by simp
  have ho : oddMap ∈ ({evenMap, oddMap} : Set Affine) := by simp
  rw [hx, Set.mem_singleton_iff] at he ho
  exact evenMap_ne_oddMap (he.trans ho.symm)

theorem mul_eq_mul_of_le (c x y : Affine) (h : y.degree ≤ c.degree + x.degree) :
    ∃ d : Affine, d * y = c * x := by
  let n := c.degree + x.degree - y.degree
  refine ⟨⟨n, (c * x).offset - (2 : ℤ) ^ n * y.offset⟩, Affine.eq_of_fields ?_ ?_⟩
  · exact Nat.sub_add_cancel h
  · change (c * x).offset - (2 : ℤ) ^ n * y.offset + (2 : ℤ) ^ n * y.offset =
      (c * x).offset
    exact sub_add_cancel _ _

theorem satisfies_P2 : P2 Affine := by
  classical
  intro A hA
  by_contra h
  let hasDegree (n : ℕ) := ∃ x ∈ A, x.degree = n
  have hex : ∃ n, hasDegree n := by
    obtain ⟨x, hx⟩ := hA.2.1
    exact ⟨x.degree, x, hx, rfl⟩
  obtain ⟨a, ha, hamin⟩ := Nat.find_spec hex
  have hmin (x : Affine) (hx : x ∈ A) : a.degree ≤ x.degree := by
    rw [hamin]
    exact Nat.find_min' hex ⟨x, hx, rfl⟩
  have hother : ∃ b ∈ A, b ≠ a := by
    by_contra! hall
    exact h ⟨a, Set.Subset.antisymm
      (fun x hx => Set.mem_singleton_iff.mpr (hall x hx))
      (Set.singleton_subset_iff.mpr ha)⟩
  obtain ⟨b, hb, hba⟩ := hother
  -- Remove c from the left factor. Each product c * x also has a factorization
  -- using b if x = a, and using the minimum-degree element a otherwise.
  let c : Affine := ⟨b.degree, 0⟩
  let B : Set Affine := {d | d ≠ c}
  have hB : B.Nonempty := by
    refine ⟨⟨b.degree, 1⟩, ?_⟩
    change (⟨b.degree, 1⟩ : Affine) ≠ c
    intro heq
    have := congrArg Affine.offset heq
    change (1 : ℤ) = 0 at this
    omega
  have hcover : ∀ x ∈ A, ∃ d ∈ B, ∃ y ∈ A, d * y = c * x := by
    intro x hx
    have coverBy (y : Affine) (hy : y ∈ A) (hyx : y ≠ x)
        (hle : y.degree ≤ c.degree + x.degree) :
        ∃ d ∈ B, ∃ y ∈ A, d * y = c * x := by
      obtain ⟨d, hd⟩ := mul_eq_mul_of_le c x y hle
      refine ⟨d, ?_, y, hy, hd⟩
      change d ≠ c
      intro hdc
      subst d
      exact hyx (mul_left_cancel hd)
    by_cases hxa : x = a
    · apply coverBy b hb (by rwa [hxa])
      exact Nat.le_add_right _ _
    · exact coverBy a ha (Ne.symm hxa) (le_trans (hmin x hx) (Nat.le_add_left _ _))
  have hprod : setMul (Set.univ : Set Affine) A = setMul B A := by
    apply Set.Subset.antisymm
    · rintro z ⟨d, _, x, hx, rfl⟩
      by_cases hdc : d = c
      · subst d
        exact hcover x hx
      · exact ⟨d, hdc, x, hx, rfl⟩
    · rintro z ⟨d, _, x, hx, rfl⟩
      exact ⟨d, Set.mem_univ d, x, hx, rfl⟩
  have heq := hA.2.2 Set.univ B ⟨c, Set.mem_univ c⟩ hB hprod
  have hc : c ∈ B := heq ▸ Set.mem_univ c
  exact hc rfl

end OMA.MO195523

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195523.main) := by
  intro h
  exact OMA.MO195523.not_P1 ((h OMA.MO195523.Affine).2 OMA.MO195523.satisfies_P2)
