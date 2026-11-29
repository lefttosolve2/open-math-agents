import OMAStatements.S_mo_256099
import Mathlib

set_option maxHeartbeats 2000000 in
open OMA.S_mo_256099 in
theorem OMA.face_comm {A : Type*} (mul : A → A → A)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)) (k : ℕ)
    (a : Fin (k + 2) → A) (i : Fin (k + 2)) (j : Fin (k + 1)) (hij : i.val ≤ j.val) :
    hochschildFace mul (⟨i.val, by omega⟩ : Fin (k + 1))
        (hochschildFace mul (⟨j.val + 1, by omega⟩ : Fin (k + 2)) a) =
      hochschildFace mul j (hochschildFace mul i a) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only at hij
  funext ⟨t, ht⟩
  rcases Nat.lt_or_ge j k with hjk | hjk
  · have h1 : j + 1 < k + 1 := by omega
    have h2 : i < k := by omega
    have h3 : i < k + 1 := by omega
    simp only [hochschildFace, dif_pos h1, dif_pos h2, dif_pos h3, dif_pos hjk]
    split_ifs <;> first | rfl | (exfalso; omega) | (subst_vars; rw [assoc])
  · have h1 : ¬ (j + 1 < k + 1) := by omega
    have h2 : ¬ (j < k) := by omega
    rcases Nat.lt_or_ge i k with hik | hik
    · have h3 : i < k + 1 := by omega
      simp only [hochschildFace, dif_neg h1, dif_neg h2, dif_pos hik, dif_pos h3]
      split_ifs <;> first | rfl | (exfalso; omega) | (subst_vars; rw [assoc])
    · have h3 : ¬ (i < k) := by omega
      have h4 : i < k + 1 := by omega
      simp only [hochschildFace, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
      split_ifs <;> first | rfl | (exfalso; omega) | (subst_vars; rw [assoc])

open OMA.S_mo_256099 in
theorem OMA.dd {A : Type*} (mul : A → A → A)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)) (k : ℕ)
    (f : (Fin k → A) → ℂ) (a : Fin (k + 1 + 1) → A) :
    hochschildCoboundary mul (hochschildCoboundary mul f) a = 0 := by
  simp only [hochschildCoboundary, Finset.mul_sum]
  rw [← Finset.sum_product']
  set g : Fin (k + 2) × Fin (k + 1) → ℂ := fun p =>
    (-1 : ℂ) ^ p.1.val * ((-1 : ℂ) ^ p.2.val * f (hochschildFace mul p.2 (hochschildFace mul p.1 a)))
    with hg
  let σ : Fin (k + 2) × Fin (k + 1) → Fin (k + 2) × Fin (k + 1) := fun p =>
    if h : p.1.val ≤ p.2.val then
      (⟨p.2.val + 1, by have := p.2.isLt; omega⟩, ⟨p.1.val, by have := p.2.isLt; omega⟩)
    else (⟨p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩,
      ⟨p.1.val - 1, by have := p.1.isLt; omega⟩)
  have key1 : ∀ p, p.1.val ≤ p.2.val → g p + g (σ p) = 0 := by
    rintro ⟨i, j⟩ hij
    simp only at hij
    simp only [σ, dif_pos hij, hg]
    rw [OMA.face_comm mul assoc k a i j hij]
    ring
  have hinv : ∀ p, σ (σ p) = p := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    by_cases hij : i ≤ j
    · have h2 : ¬ (j + 1 ≤ i) := by omega
      simp only [σ, dif_pos hij, dif_neg h2]
      simp
    · have h2 : j ≤ i - 1 := by omega
      simp only [σ, dif_neg hij, dif_pos h2]
      ext <;> simp <;> omega
  refine Finset.sum_ninvolution σ ?_ ?_ ?_ ?_
  · intro p
    by_cases hp : p.1.val ≤ p.2.val
    · exact key1 p hp
    · have hp' : (σ p).1.val ≤ (σ p).2.val := by
        simp only [σ, dif_neg hp]; omega
      have := key1 (σ p) hp'
      rw [hinv] at this
      rw [add_comm]; exact this
  · intro p _ hp
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := p
    by_cases hij : i ≤ j
    · have := congrArg (fun q => q.1.val) hp
      simp only [σ, dif_pos hij] at this
      omega
    · have := congrArg (fun q => q.1.val) hp
      simp only [σ, dif_neg hij] at this
      omega
  · intro p; simp
  · exact hinv

open OMA.S_mo_256099 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256099.main) := by
  rintro ⟨k, hk, mul, one, assoc, one_mul', mul_one', add_mul', mul_add', smul_mul', mul_smul',
    β, hβ⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hfun : hochschildCoboundary mul (fun v => β v) = fun b => Matrix.det b := funext hβ
  have hdd : ∀ a : Fin (m + 2 + 1 + 1) → (Fin (m + 2 + 1) → ℂ),
      hochschildCoboundary mul (fun b => Matrix.det b) a = 0 := by
    intro a
    have := OMA.dd mul assoc (m + 2) (fun v => β v) a
    rwa [hfun] at this
  have hone : one ≠ 0 := by
    intro h0
    have hz : ∀ x, mul 0 x = 0 := by
      intro x
      have := smul_mul' 0 0 x
      simpa using this
    have := one_mul' (fun _ => 1)
    rw [h0, hz] at this
    have := congrFun this 0
    simp at this
  obtain ⟨t, ht⟩ : ∃ t, one t ≠ 0 := by
    by_contra hcon
    exact hone (funext fun s => by_contra fun h => hcon ⟨s, h⟩)
  let σ : Equiv.Perm (Fin (m + 2 + 1)) := Equiv.swap ⟨1, by omega⟩ t
  let e : Fin (m + 2 + 1) → (Fin (m + 2 + 1) → ℂ) := fun s => Pi.single s 1
  let b : Fin (m + 2 + 1) → (Fin (m + 2 + 1) → ℂ) := fun r =>
    if r.val = 1 then one else e (σ r)
  have hb : Matrix.det b ≠ 0 := by
    have h1 : (Matrix.of b).submatrix id σ =
        Matrix.updateRow 1 ⟨1, by omega⟩ (fun c => one (σ c)) := by
      ext r c
      by_cases hr : r.val = 1
      · have : r = ⟨1, by omega⟩ := Fin.ext hr
        rw [this]
        simp [b]
      · have : r ≠ ⟨1, by omega⟩ := fun h => hr (by rw [h])
        simp only [Matrix.submatrix_apply, id, Matrix.of_apply, b, e, hr, if_false,
          Matrix.updateRow_ne this, Matrix.one_apply, Pi.single_apply, σ.injective.eq_iff]
        by_cases hrc : r = c
        · simp [hrc]
        · simp [hrc, Ne.symm hrc]
    have h2 := Matrix.det_permute' σ (Matrix.of b)
    rw [h1] at h2
    have h3 : Matrix.det (Matrix.updateRow (1 : Matrix (Fin (m + 2 + 1)) (Fin (m + 2 + 1)) ℂ)
        ⟨1, by omega⟩ (fun c => one (σ c))) = one t := by
      rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
      simp [σ]
    intro hdet
    rw [h3] at h2
    have : Matrix.det (Matrix.of b) = 0 := hdet
    rw [this, mul_zero] at h2
    exact ht h2
  let a : Fin (m + 2 + 1 + 1) → (Fin (m + 2 + 1) → ℂ) := fun r =>
    if r.val = 1 ∨ r.val = 2 then one else e (σ ⟨r.val - 1, by have := r.isLt; omega⟩)
  have hsmall : ∀ i : Fin (m + 2 + 1 + 1), i.val ≤ 2 → hochschildFace mul i a = b := by
    rintro ⟨i, hi⟩ hi2
    simp only at hi2
    funext ⟨r, hr⟩
    have hi' : i < m + 2 + 1 := by omega
    simp only [hochschildFace, dif_pos hi', a, b]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (simp only [one_mul', mul_one']; done)
      | (simp only [one_mul', mul_one']; congr 2; simp only [Fin.mk.injEq]; omega)
      | (congr 2; simp only [Fin.mk.injEq]; omega)
  have frest : ∀ i : Fin (m + 2 + 1 + 1), 3 ≤ i.val →
      Matrix.det (hochschildFace mul i a : Matrix (Fin (m + 2 + 1)) (Fin (m + 2 + 1)) ℂ) = 0 := by
    rintro ⟨i, hi⟩ hi3
    simp only at hi3
    apply Matrix.det_zero_of_row_eq (i := (⟨1, by omega⟩ : Fin (m + 2 + 1))) (j := ⟨2, by omega⟩)
    · simp [Fin.ext_iff]
    · simp only [hochschildFace, a, true_or, or_true, if_true]
      split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp at *)
  have hcalc : hochschildCoboundary mul (fun b => Matrix.det b) a = Matrix.det b := by
    simp only [hochschildCoboundary]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (fun i _ => by rw [frest _ (by simp)]; ring)]
    rw [hsmall 0 (by simp), hsmall (Fin.succ 0) (by simp only [Fin.val_succ, Fin.val_zero]; omega),
      hsmall (Fin.succ (Fin.succ 0)) (by simp only [Fin.val_succ, Fin.val_zero]; omega)]
    simp only [Fin.val_succ, Fin.val_zero]
    ring
  exact hb (hcalc ▸ hdd a)
