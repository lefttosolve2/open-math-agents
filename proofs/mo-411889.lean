import OMAStatements.S_mo_411889

open OMA.S_mo_411889

section
variable {F : Type*} [Field F]

def DD (x y : F) (r s : ℕ) : F := x ^ r * y ^ s - x ^ s * y ^ r

def NN (x y t : F) (r s : ℕ) : F := DD x y (r + 1) s - t * DD x y r (s + 1)

lemma R_two (x : Fin 2 → F) (t : F) (h : x 0 ≠ x 1) (r s : ℕ) :
    R x t ![r, s] = NN (x 0) (x 1) t r s / (x 0 - x 1) := by
  have hne : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr h
  have hne' : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr h.symm
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  unfold R
  rw [hu, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two, Equiv.swap_apply_def, NN, DD]
  field_simp
  ring

lemma telesc (x y t : F) (s : ℕ) : ∀ (J u : ℕ), J ≤ u + 1 →
    ∑ j ∈ Finset.range J, t ^ j * NN x y t (u - j) (s + j)
      = DD x y (u + 1) s - t ^ J * DD x y (u + 1 - J) (s + J) := by
  intro J
  induction J with
  | zero => intro u _; simp [DD]
  | succ J ih =>
    intro u hu
    rw [Finset.sum_range_succ, ih u (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, u = J + k := ⟨u - J, by omega⟩
    subst hk
    have e1 : J + k - J = k := by omega
    have e2 : J + k + 1 - J = k + 1 := by omega
    have e3 : J + k + 1 - (J + 1) = k := by omega
    rw [e1, e2, e3]
    simp only [NN, DD]
    ring

end

theorem OMA.solution : type_of% @OMA.S_mo_411889.main := by
  intro F _ x t h hs a b hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have hd : a + d - a = d := by omega
  have hd1 : 1 ≤ d := by omega
  simp only [hd, R_two x t h]
  generalize x 0 = X at *
  generalize x 1 = Y at *
  have hne : X - Y ≠ 0 := sub_ne_zero.mpr h
  simp only [← mul_div_assoc]
  rw [← Finset.sum_div]
  -- key identity
  have key : ∑ j ∈ Finset.range (d / 2),
      t ^ j * (if d = 2 * j + 2 then (1 + t)⁻¹ else 1) * NN X Y t (a + d - 1 - j) (a + 1 + j)
      = DD X Y (a + d) (a + 1) := by
    rcases Nat.even_or_odd' d with ⟨J, hJ | hJ⟩
    · -- d = 2 J
      have hJ1 : 1 ≤ J := by omega
      have h2 : d / 2 = (J - 1) + 1 := by omega
      rw [h2, Finset.sum_range_succ]
      have hsum : ∑ j ∈ Finset.range (J - 1),
          t ^ j * (if d = 2 * j + 2 then (1 + t)⁻¹ else 1) * NN X Y t (a + d - 1 - j) (a + 1 + j)
          = ∑ j ∈ Finset.range (J - 1), t ^ j * NN X Y t (a + d - 1 - j) (a + 1 + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have : ¬ d = 2 * j + 2 := by omega
        simp [this]
      rw [hsum, telesc X Y t (a + 1) (J - 1) (a + d - 1) (by omega)]
      have e1 : a + d - 1 + 1 = a + d := by omega
      have e2 : a + d - (J - 1) = a + J + 1 := by omega
      have e3 : a + d - 1 - (J - 1) = a + J := by omega
      have e4 : a + 1 + (J - 1) = a + J := by omega
      rw [e1, e2, e3, e4]
      have hif : d = 2 * (J - 1) + 2 := by omega
      rw [if_pos hif]
      have h1t : (1 + t) ≠ 0 := hs
      simp only [NN, DD]
      field_simp
      ring_nf
    · -- d = 2 J + 1
      have h2 : d / 2 = J := by omega
      rw [h2]
      have hsum : ∑ j ∈ Finset.range J,
          t ^ j * (if d = 2 * j + 2 then (1 + t)⁻¹ else 1) * NN X Y t (a + d - 1 - j) (a + 1 + j)
          = ∑ j ∈ Finset.range J, t ^ j * NN X Y t (a + d - 1 - j) (a + 1 + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have : ¬ d = 2 * j + 2 := by omega
        simp [this]
      rw [hsum, telesc X Y t (a + 1) J (a + d - 1) (by omega)]
      have e1 : a + d - 1 + 1 = a + d := by omega
      have e2 : a + d - J = a + 1 + J := by omega
      rw [e1, e2]
      simp [DD]
  rw [key]
  field_simp
  simp only [NN, DD]
  ring
