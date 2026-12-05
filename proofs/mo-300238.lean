import OMAStatements.S_mo_300238
import Mathlib

theorem OMA.aux_pow5 : ∀ a : ZMod 15, a ^ 5 = a := by decide +kernel

theorem OMA.aux_inv : ∀ a b : ZMod 15, a * b = 1 → b = a ^ 3 := by decide +kernel

theorem OMA.aux_cover : ∀ S T : ZMod 15, ∃ y : ZMod 15,
    ∀ i j : Fin 5, y ≠ S ^ (i : ℕ) * T ^ (j : ℕ) := by
  decide +kernel

theorem OMA.aux_red (a : ZMod 15) (k : ℕ) : ∃ j : Fin 5, a ^ k = a ^ (j : ℕ) := by
  induction k with
  | zero => exact ⟨⟨0, by norm_num⟩, rfl⟩
  | succ k ih =>
    obtain ⟨j, e⟩ := ih
    rw [pow_succ, e, ← pow_succ]
    have hj := j.isLt
    by_cases h4 : (j : ℕ) = 4
    · exact ⟨⟨1, by norm_num⟩, by rw [h4]; exact (OMA.aux_pow5 a).trans (pow_one a).symm⟩
    · exact ⟨⟨j + 1, by omega⟩, rfl⟩

theorem OMA.aux_ip (a v : Matrix (Fin 1) (Fin 1) (ZMod 15))
    (h : OMA.S_mo_300238.IsIntegerPower a v) : ∃ j : Fin 5, v.det = a.det ^ (j : ℕ) := by
  rcases h with ⟨k, rfl⟩ | ⟨b, hab, -, k, rfl⟩
  · rw [Matrix.det_pow]; exact OMA.aux_red _ k
  · have hb : b.det = a.det ^ 3 :=
      OMA.aux_inv _ _ (by rw [← Matrix.det_mul, hab, Matrix.det_one])
    rw [Matrix.det_pow, hb, ← pow_mul]; exact OMA.aux_red _ _

theorem OMA.aux_key (s t : Matrix (Fin 1) (Fin 1) (ZMod 15)) :
    ∃ x, ¬ OMA.S_mo_300238.HasRepresentation s t x := by
  obtain ⟨y, hy⟩ := OMA.aux_cover s.det t.det
  refine ⟨Matrix.diagonal fun _ => y, ?_⟩
  rintro ⟨s₁, t₁, s₂, t₂, s₃, h1, h2, h3, h4, h5, hx⟩
  obtain ⟨j1, e1⟩ := OMA.aux_ip _ _ h1
  obtain ⟨j2, e2⟩ := OMA.aux_ip _ _ h2
  obtain ⟨j3, e3⟩ := OMA.aux_ip _ _ h3
  obtain ⟨j4, e4⟩ := OMA.aux_ip _ _ h4
  obtain ⟨j5, e5⟩ := OMA.aux_ip _ _ h5
  have hd := congrArg Matrix.det hx
  rw [Matrix.det_diagonal] at hd
  simp only [Matrix.det_mul, e1, e2, e3, e4, e5, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one] at hd
  obtain ⟨i, hi⟩ := OMA.aux_red s.det (j1 + j3 + j5)
  obtain ⟨j, hj⟩ := OMA.aux_red t.det (j2 + j4)
  apply hy i j
  rw [hd, ← hi, ← hj]; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro h
  obtain ⟨s, t, hst⟩ := h 3 5 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x, hx⟩ := OMA.aux_key s t
  exact hx (hst x)
