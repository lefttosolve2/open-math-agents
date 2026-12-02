import OMAStatements.S_mo_355416
import Mathlib

open OMA.S_mo_355416

namespace OMA.P355416

/-- The point attached to `(a, b)`: the indicator of `a` on the first block of coordinates plus
the indicator of `b` on the second block. -/
noncomputable def pt (k : ℕ) (x : Fin (k + 1) × Fin (k + 1)) : Fin (k + 1) ⊕ Fin (k + 1) → ℝ :=
  Sum.elim (fun c => if c = x.1 then 1 else 0) (fun c => if c = x.2 then 1 else 0)

/-- The inclusion of the first `k` indices. -/
def e (k : ℕ) (i : Fin k) : Fin (k + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- A vector with coordinate sum zero: indicator of `i` minus indicator of the last index. -/
noncomputable def u (k : ℕ) (i : Fin k) (a : Fin (k + 1)) : ℝ :=
  (if a = e k i then 1 else 0) - (if a = Fin.last k then 1 else 0)

/-- The eigenvectors: products of two sum-zero vectors. -/
noncomputable def v (k : ℕ) (j : Fin k × Fin k) (x : Fin (k + 1) × Fin (k + 1)) : ℝ :=
  u k j.1 x.1 * u k j.2 x.2

lemma e_ne_last (k : ℕ) (i : Fin k) : e k i ≠ Fin.last k := by
  intro h
  have h1 : (e k i).val = (Fin.last k).val := congrArg Fin.val h
  have h2 : (e k i).val = i.val := rfl
  have h3 : (Fin.last k).val = k := rfl
  have h4 := i.isLt
  omega

lemma e_inj (k : ℕ) (i i' : Fin k) (h : e k i = e k i') : i = i' := by
  have h1 : (e k i).val = (e k i').val := congrArg Fin.val h
  exact Fin.ext h1

lemma sum_u (k : ℕ) (i : Fin k) : ∑ a : Fin (k + 1), u k i a = 0 := by
  unfold u
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  norm_num

lemma u_e (k : ℕ) (i i' : Fin k) : u k i (e k i') = if i' = i then 1 else 0 := by
  unfold u
  rw [if_neg (e_ne_last k i')]
  by_cases h : i' = i
  · subst h
    simp
  · have hne : e k i' ≠ e k i := fun h' => h (e_inj k i' i h')
    rw [if_neg hne, if_neg h]
    simp

lemma sum_abs_ind (q : ℕ) (a a' : Fin q) :
    ∑ c : Fin q, |(if c = a then (1 : ℝ) else 0) - (if c = a' then 1 else 0)|
      = if a = a' then 0 else 2 := by
  by_cases h : a = a'
  · subst h
    simp
  · rw [if_neg h]
    have hpt : ∀ c : Fin q, |(if c = a then (1 : ℝ) else 0) - (if c = a' then 1 else 0)|
        = (if c = a then (1 : ℝ) else 0) + (if c = a' then 1 else 0) := by
      intro c
      by_cases h1 : c = a
      · have h2 : c ≠ a' := fun h2 => h (h1.symm.trans h2)
        rw [if_pos h1, if_neg h2]
        norm_num
      · by_cases h2 : c = a'
        · rw [if_neg h1, if_pos h2]
          norm_num
        · rw [if_neg h1, if_neg h2]
          norm_num
    simp only [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
    norm_num

lemma normOne_pt (k : ℕ) (a b : Fin (k + 1)) : normOne (pt k (a, b)) = 2 := by
  unfold normOne
  rw [Fintype.sum_sum_type]
  have h1 : ∀ c : Fin (k + 1), |pt k (a, b) (Sum.inl c)| = if c = a then (1 : ℝ) else 0 := by
    intro c
    show |if c = a then (1 : ℝ) else 0| = _
    split_ifs <;> simp
  have h2 : ∀ c : Fin (k + 1), |pt k (a, b) (Sum.inr c)| = if c = b then (1 : ℝ) else 0 := by
    intro c
    show |if c = b then (1 : ℝ) else 0| = _
    split_ifs <;> simp
  simp only [h1, h2]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  norm_num

lemma normOne_sub (k : ℕ) (a b a' b' : Fin (k + 1)) :
    normOne (pt k (a, b) - pt k (a', b'))
      = (if a = a' then 0 else 2) + (if b = b' then 0 else 2) := by
  unfold normOne
  rw [Fintype.sum_sum_type]
  have h1 : ∀ c : Fin (k + 1), |(pt k (a, b) - pt k (a', b')) (Sum.inl c)|
      = |(if c = a then (1 : ℝ) else 0) - (if c = a' then 1 else 0)| := fun c => rfl
  have h2 : ∀ c : Fin (k + 1), |(pt k (a, b) - pt k (a', b')) (Sum.inr c)|
      = |(if c = b then (1 : ℝ) else 0) - (if c = b' then 1 else 0)| := fun c => rfl
  simp only [h1, h2]
  rw [sum_abs_ind, sum_abs_ind]

/-- The quasi-Gram matrix of the configuration in closed form. -/
lemma gram_pt (k : ℕ) (a b a' b' : Fin (k + 1)) :
    gram (pt k) (a, b) (a', b') =
      (-4 + 6 * (if a = a' then (1 : ℝ) else 0) + 6 * (if b = b' then (1 : ℝ) else 0)
        - 4 * ((if a = a' then (1 : ℝ) else 0) * (if b = b' then (1 : ℝ) else 0))) := by
  unfold gram
  rw [normOne_pt, normOne_pt, normOne_sub]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2] <;> norm_num

lemma sum_delta (q : ℕ) (f : Fin q → ℝ) (a : Fin q) :
    ∑ a' : Fin q, (if a = a' then (1 : ℝ) else 0) * f a' = f a := by
  simp

/-- A product of two sum-zero vectors is an eigenvector with eigenvalue `-4`. -/
lemma key (q : ℕ) (f g : Fin q → ℝ) (hf : ∑ c, f c = 0) (hg : ∑ c, g c = 0) (a b : Fin q) :
    ∑ a' : Fin q, ∑ b' : Fin q,
      (-4 + 6 * (if a = a' then (1 : ℝ) else 0) + 6 * (if b = b' then (1 : ℝ) else 0)
        - 4 * ((if a = a' then (1 : ℝ) else 0) * (if b = b' then (1 : ℝ) else 0)))
        * (f a' * g b')
      = -4 * (f a * g b) := by
  have inner : ∀ a' : Fin q, ∑ b' : Fin q,
      (-4 + 6 * (if a = a' then (1 : ℝ) else 0) + 6 * (if b = b' then (1 : ℝ) else 0)
        - 4 * ((if a = a' then (1 : ℝ) else 0) * (if b = b' then (1 : ℝ) else 0)))
        * (f a' * g b')
      = (6 * f a' - 4 * ((if a = a' then (1 : ℝ) else 0) * f a')) * g b := by
    intro a'
    have h : ∀ b' : Fin q,
        (-4 + 6 * (if a = a' then (1 : ℝ) else 0) + 6 * (if b = b' then (1 : ℝ) else 0)
          - 4 * ((if a = a' then (1 : ℝ) else 0) * (if b = b' then (1 : ℝ) else 0)))
          * (f a' * g b')
        = (-4 * f a' + 6 * ((if a = a' then (1 : ℝ) else 0) * f a')) * g b'
          + (6 * f a' - 4 * ((if a = a' then (1 : ℝ) else 0) * f a'))
            * ((if b = b' then (1 : ℝ) else 0) * g b') := by
      intro b'
      ring
    simp only [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg, sum_delta]
    ring
  simp only [inner]
  rw [← Finset.sum_mul]
  have h2 : ∑ a' : Fin q, (6 * f a' - 4 * ((if a = a' then (1 : ℝ) else 0) * f a'))
      = -4 * f a := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf, sum_delta]
    ring
  rw [h2]
  ring

lemma eig (k : ℕ) (j : Fin k × Fin k) (x : Fin (k + 1) × Fin (k + 1)) :
    ∑ y : Fin (k + 1) × Fin (k + 1), gram (pt k) x y * v k j y = -4 * v k j x := by
  obtain ⟨a, b⟩ := x
  rw [Fintype.sum_prod_type]
  have h : ∀ a' b' : Fin (k + 1), gram (pt k) (a, b) (a', b') * v k j (a', b')
      = (-4 + 6 * (if a = a' then (1 : ℝ) else 0) + 6 * (if b = b' then (1 : ℝ) else 0)
        - 4 * ((if a = a' then (1 : ℝ) else 0) * (if b = b' then (1 : ℝ) else 0)))
        * (u k j.1 a' * u k j.2 b') := by
    intro a' b'
    rw [gram_pt]
    rfl
  simp only [h]
  exact key (k + 1) (u k j.1) (u k j.2) (sum_u k j.1) (sum_u k j.2) a b

lemma pt_inj (k : ℕ) : Function.Injective (pt k) := by
  intro x y h
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  have h1 : (if a = a' then (1 : ℝ) else 0) = 1 := by
    have h0 := congrFun h (Sum.inl a)
    have e1 : pt k (a, b) (Sum.inl a) = 1 := by
      show (if a = a then (1 : ℝ) else 0) = 1
      rw [if_pos rfl]
    have e2 : pt k (a', b') (Sum.inl a) = if a = a' then (1 : ℝ) else 0 := rfl
    rw [e1, e2] at h0
    exact h0.symm
  have h2 : (if b = b' then (1 : ℝ) else 0) = 1 := by
    have h0 := congrFun h (Sum.inr b)
    have e1 : pt k (a, b) (Sum.inr b) = 1 := by
      show (if b = b then (1 : ℝ) else 0) = 1
      rw [if_pos rfl]
    have e2 : pt k (a', b') (Sum.inr b) = if b = b' then (1 : ℝ) else 0 := rfl
    rw [e1, e2] at h0
    exact h0.symm
  have ha : a = a' := by
    by_contra hne
    rw [if_neg hne] at h1
    norm_num at h1
  have hb : b = b' := by
    by_contra hne
    rw [if_neg hne] at h2
    norm_num at h2
  rw [ha, hb]

lemma v_li (k : ℕ) : LinearIndependent ℝ (v k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  obtain ⟨i', j'⟩ := j
  have h := congrFun hg (e k i', e k j')
  rw [Finset.sum_apply] at h
  have hterm : ∀ x : Fin k × Fin k,
      (g x • v k x) (e k i', e k j') = if x = (i', j') then g x else 0 := by
    intro x
    obtain ⟨i, j⟩ := x
    show g (i, j) * (u k i (e k i') * u k j (e k j')) = _
    rw [u_e, u_e]
    by_cases h1 : i' = i
    · by_cases h3 : j' = j
      · subst h1
        subst h3
        simp
      · have hne : (i, j) ≠ (i', j') := fun hh => h3 (congrArg Prod.snd hh).symm
        rw [if_neg h3, if_neg hne]
        simp
    · have hne : (i, j) ≠ (i', j') := fun hh => h1 (congrArg Prod.fst hh).symm
      rw [if_neg h1, if_neg hne]
      simp
  simp only [hterm] at h
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h
  exact h

end OMA.P355416

open OMA.P355416 in
theorem OMA.solution : type_of% @OMA.S_mo_355416.main := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / ε)
  refine ⟨Fin (k + 1) × Fin (k + 1), Fin k × Fin k, Fin (k + 1) ⊕ Fin (k + 1),
    inferInstance, inferInstance, inferInstance, ?_⟩
  unfold Realizes
  refine ⟨pt k, pt_inj k, Fintype.card_pos, v k, v_li k, ?_, ?_⟩
  · intro j
    exact ⟨-4, by norm_num, fun x => eig k j x⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have hk2 : 2 ≤ ε * (k : ℝ) := by
      rw [div_le_iff₀ hε] at hk
      linarith
    have hK0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [mul_nonneg (sub_nonneg.2 hk2) hK0]
