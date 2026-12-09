import OMAStatements.S_mo_280381

open OMA.S_mo_280381

/-- On the Hirzebruch surface with `n = 1`, the only monomial of bidegree `(0, k)` is `y^k`:
the class of the negative section has a single monomial in every multiple. -/
theorem mo280381_subsingleton (a k : ℕ) (ha : a = 0) : Subsingleton (Mon 1 a k) := by
  constructor
  rintro ⟨⟨x, y, z, w⟩, h1, h2⟩ ⟨⟨x', y', z', w'⟩, h1', h2'⟩
  simp only at h1 h2 h1' h2'
  subst ha
  have hx : x = 0 := by omega
  have hy : y = 0 := by omega
  have hw : w = 0 := by omega
  have hx' : x' = 0 := by omega
  have hy' : y' = 0 := by omega
  have hw' : w' = 0 := by omega
  have hz : z = z' := by omega
  subst hx hy hw hx' hy' hw' hz
  rfl

theorem mo280381_finrank (a k : ℕ) (ha : a = 0) : Module.finrank ℂ (Sections 1 a k) = 1 := by
  have hs := mo280381_subsingleton a k ha
  have e : Mon 1 a k := ⟨(0, 0, k, 0), by simp [ha]⟩
  rw [LinearEquiv.finrank_eq (Finsupp.uniqueLinearEquiv ℂ ℂ e)]
  exact Module.finrank_self ℂ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280381.main) := by
  intro h
  obtain ⟨m, hm⟩ := h 1 0 1 ⟨⟨(0, 0, 1, 0), by simp⟩⟩ Nat.one_pos
  have e := mo280381_finrank (m * 0) (m * 1) (mul_zero m)
  omega
