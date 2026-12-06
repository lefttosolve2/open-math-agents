import OMAStatements.S_mo_322231
import Mathlib

namespace OMA.Aux_mo322231
open OMA.S_mo_322231

lemma sqmod (a : ℤ) : (5 ∣ a ∧ a ^ 2 % 5 = 0) ∨ (¬ 5 ∣ a ∧ (a ^ 2 % 5 = 1 ∨ a ^ 2 % 5 = 4)) := by
  have h : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;>
  · have h2 : a ^ 2 % 5 = (a % 5) ^ 2 % 5 := by rw [pow_two, pow_two, Int.mul_emod]
    rw [h2, h]
    omega

lemma fin25 (n : ℕ) : (R25 n).Finite := by
  apply (Set.finite_Icc (-(n:ℤ), -(n:ℤ)) ((n:ℤ), (n:ℤ))).subset
  intro p hp
  simp only [R25, Set.mem_setOf_eq] at hp
  simp only [Set.mem_Icc, Prod.le_def]
  have h1 : p.1 ^ 2 ≤ n := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ n := by nlinarith [sq_nonneg p.1]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

lemma fin2 (n : ℕ) : (R2 n).Finite := by
  apply (Set.finite_Icc (-(n:ℤ), -(n:ℤ)) ((n:ℤ), (n:ℤ))).subset
  intro p hp
  simp only [R2, Set.mem_setOf_eq] at hp
  simp only [Set.mem_Icc, Prod.le_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 - 1), sq_nonneg (p.1 + 1), sq_nonneg (p.2 - 1), sq_nonneg (p.2 + 1)]

lemma case1 (n : ℕ) (h : n % 5 = 1 ∨ n % 5 = 4) : 2 * (R25 n).ncard = (R2 n).ncard := by
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 5 * p.2)
  let g : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.2, p.1)
  have hf : Function.Injective f := by
    intro p q hpq
    simp only [f, Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by omega)
  have hg : Function.Injective g := by
    intro p q hpq
    simp only [g, Prod.mk.injEq] at hpq
    exact Prod.ext hpq.2 (by omega)
  have hfin := fin25 n
  have hunion : R2 n = f '' R25 n ∪ g '' R25 n := by
    ext ⟨a, b⟩
    simp only [R2, R25, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, f, g, Prod.exists, Prod.mk.injEq]
    constructor
    · intro hab
      have ha := sqmod a
      have hb := sqmod b
      have hn : (a ^ 2 + b ^ 2) % 5 = (n : ℤ) % 5 := by rw [hab]
      have hn' : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
      rcases hb with ⟨⟨k, hk⟩, _⟩ | ⟨hb1, hb2⟩
      · left
        refine ⟨a, k, ?_, rfl, by omega⟩
        subst hk; nlinarith
      · rcases ha with ⟨⟨k, hk⟩, _⟩ | ⟨ha1, ha2⟩
        · right
          refine ⟨b, k, ?_, by omega, rfl⟩
          subst hk; nlinarith
        · exfalso; omega
    · rintro (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
      · nlinarith
      · nlinarith
  have hdisj : Disjoint (f '' R25 n) (g '' R25 n) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨⟨x, y⟩, hxy, he⟩ ⟨⟨x', y'⟩, hxy', he'⟩
    simp only [f, g, Prod.mk.injEq] at he he'
    simp only [R25, Set.mem_setOf_eq] at hxy hxy'
    have h1 := sqmod x
    have h2 := sqmod y'
    have hn : (x ^ 2 + 25 * y ^ 2) % 5 = (n : ℤ) % 5 := by rw [hxy]
    have hn' : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
    have : 5 ∣ b := ⟨y, he.2.symm⟩
    have : 5 ∣ a := ⟨y', by omega⟩
    have : x = a := he.1
    have : 5 ∣ x := by omega
    omega
  rw [hunion, Set.ncard_union_eq hdisj (hfin.image f) (hfin.image g),
    Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hg]
  ring

lemma case25 (n : ℕ) (h : 25 ∣ n) : (R25 n).ncard = (R2 (n / 25)).ncard := by
  obtain ⟨m, rfl⟩ := h
  have hm : 25 * m / 25 = m := by omega
  rw [hm]
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.1, p.2)
  have hf : Function.Injective f := by
    intro p q hpq
    simp only [f, Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) hpq.2
  have : R25 (25 * m) = f '' R2 m := by
    ext ⟨a, b⟩
    simp only [R2, R25, Set.mem_setOf_eq, Set.mem_image, f, Prod.exists, Prod.mk.injEq]
    constructor
    · intro hab
      have ha := sqmod a
      obtain ⟨⟨k, hk⟩, _⟩ | ⟨ha1, _⟩ := ha
      · refine ⟨k, b, ?_, by omega, rfl⟩
        subst hk; push_cast at hab; nlinarith
      · exfalso
        have : (a ^ 2 + 25 * b ^ 2) % 5 = ((25 * m : ℕ) : ℤ) % 5 := by rw [hab]
        omega
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      push_cast; nlinarith
  rw [this, Set.ncard_image_of_injective _ hf]

lemma empty_of (n : ℕ) (h : n % 5 = 2 ∨ n % 5 = 3 ∨ (5 ∣ n ∧ ¬ 25 ∣ n)) : R25 n = ∅ := by
  ext ⟨a, b⟩
  simp only [R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro hab
  have ha := sqmod a
  have hn : (a ^ 2 + 25 * b ^ 2) % 5 = (n : ℤ) % 5 := by rw [hab]
  rcases ha with ⟨⟨k, hk⟩, _⟩ | ⟨_, _⟩
  · subst hk
    have : (25 : ℤ) ∣ n := ⟨k ^ 2 + b ^ 2, by rw [← hab]; ring⟩
    omega
  · omega

end OMA.Aux_mo322231

theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  refine ⟨OMA.Aux_mo322231.fin25 n, OMA.Aux_mo322231.fin2 n, OMA.Aux_mo322231.case1 n,
    fun h => OMA.Aux_mo322231.empty_of n (by omega),
    fun h1 h2 => OMA.Aux_mo322231.empty_of n (by omega), OMA.Aux_mo322231.case25 n⟩
