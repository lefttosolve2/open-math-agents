import OMAStatements.S_arxiv_2606_28689

namespace OMA.S_arxiv_2606_28689

lemma mink_smul_left (n : ℕ) (r : ℝ) (a b : Fin (n + 1) → ℝ) :
    mink n (r • a) b = r * mink n a b := by
  simp only [mink, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => (mul_assoc r (a i.succ) (b i.succ)))]
  ring

lemma mink_smul_right (n : ℕ) (r : ℝ) (a b : Fin (n + 1) → ℝ) :
    mink n a (r • b) = r * mink n a b := by
  simp only [mink, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => (mul_left_comm (a i.succ) r (b i.succ)))]
  ring

noncomputable def minkL (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (mink n)
    (by intro a b c; simp only [mink, Pi.add_apply]; rw [← sub_eq_zero]; simp [add_mul, Finset.sum_add_distrib]; ring)
    (mink_smul_left n)
    (by intro a b c; simp only [mink, Pi.add_apply]; rw [← sub_eq_zero]; simp [mul_add, Finset.sum_add_distrib]; ring)
    (mink_smul_right n)

lemma minkL_apply (n : ℕ) (x y) : minkL n x y = mink n x y := by
  simp [minkL]

lemma mink00 (n : ℕ) : minkL n (Pi.single 0 1) (Pi.single 0 1) = -1 := by
  simp [minkL_apply, mink, Fin.succ_ne_zero]

lemma mink0s (n : ℕ) (k : Fin n) : minkL n (Pi.single 0 1) (Pi.single k.succ 1) = 0 := by
  simp [minkL_apply, mink, Fin.succ_ne_zero, Pi.single_apply]

lemma minks0 (n : ℕ) (k : Fin n) : minkL n (Pi.single k.succ 1) (Pi.single 0 1) = 0 := by
  simp [minkL_apply, mink, Fin.succ_ne_zero, Pi.single_apply]

lemma minkss (n : ℕ) (k l : Fin n) :
    minkL n (Pi.single k.succ 1) (Pi.single l.succ 1) = if k = l then 1 else 0 := by
  simp [minkL_apply, mink, Fin.succ_ne_zero, Pi.single_apply, Finset.sum_ite_eq, eq_comm]

end OMA.S_arxiv_2606_28689

open OMA.S_arxiv_2606_28689 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  intro n hn T hsym hnull
  set e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun i => Pi.single i 1 with he
  have hnull' : ∀ ℓ : Fin (n + 1) → ℝ, 0 < ℓ 0 → minkL n ℓ ℓ = 0 → T ℓ ℓ = 0 := by
    intro ℓ h1 h2; exact hnull ℓ h1 (by rwa [minkL_apply] at h2)
  have h1 : ∀ k : Fin n, ∀ s : ℝ, s = 1 ∨ s = -1 →
      T (e 0 + s • e k.succ) (e 0 + s • e k.succ) = 0 := by
    intro k s hs
    apply hnull'
    · simp [he, Fin.succ_ne_zero]
    · rcases hs with rfl | rfl <;> simp [he, mink00, mink0s, minks0, minkss]
  have h0k : ∀ k : Fin n, T (e 0) (e k.succ) = 0 ∧ T (e k.succ) (e k.succ) = - T (e 0) (e 0) := by
    intro k
    have a := h1 k 1 (Or.inl rfl)
    have b := h1 k (-1) (Or.inr rfl)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at a b
    rw [hsym (e k.succ) (e 0)] at a b
    constructor <;> linarith
  have hkl : ∀ k l : Fin n, k ≠ l → T (e k.succ) (e l.succ) = 0 := by
    intro k l hkl
    have a := hnull' ((5:ℝ) • e 0 + (3:ℝ) • e k.succ + (4:ℝ) • e l.succ) (by
        simp [he, Fin.succ_ne_zero]) (by
      simp [he, mink00, mink0s, minks0, minkss, hkl, Ne.symm hkl]
      norm_num)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at a
    rw [hsym (e k.succ) (e 0), hsym (e l.succ) (e 0), hsym (e l.succ) (e k.succ)] at a
    obtain ⟨p1, p2⟩ := h0k k
    obtain ⟨q1, q2⟩ := h0k l
    linarith
  refine ⟨-T (e 0) (e 0), ?_⟩
  have key : T = (-T (e 0) (e 0)) • minkL n := by
    refine LinearMap.ext_basis (Pi.basisFun ℝ (Fin (n + 1))) (Pi.basisFun ℝ (Fin (n + 1))) ?_
    intro i j
    simp only [Pi.basisFun_apply, LinearMap.smul_apply, smul_eq_mul]
    change T (e i) (e j) = _ * minkL n (e i) (e j)
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    · rw [mink00]; ring
    · rw [mink0s, (h0k l).1]; ring
    · rw [minks0, hsym, (h0k k).1]; ring
    · rw [minkss]
      by_cases h : k = l
      · subst h; rw [if_pos rfl, (h0k k).2]; ring
      · rw [if_neg h, hkl k l h]; ring
  intro x y
  exact (congrArg (fun B : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ => B x y) key).trans (by simp [minkL_apply])
