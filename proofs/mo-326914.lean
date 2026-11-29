import OMAStatements.S_mo_326914

open OMA.S_mo_326914 Module
open scoped Classical

private lemma index_span {R : Type} [CommRing R] (B : Basis (Fin 3) ℤ R) (v : Fin 3 → R) :
    (Submodule.span ℤ (Set.range v)).toAddSubgroup.index = (B.det v).natAbs := by
  letI : Module.Free ℤ R := Module.Free.of_basis B
  letI : Module.Finite ℤ R := Module.Finite.of_basis B
  let N := Submodule.span ℤ (Set.range v)
  let f : R →ₗ[ℤ] R := B.constr ℤ v
  have hf : ∀ i, f (B i) = v i := B.constr_basis ℤ v
  have hr : LinearMap.range f = N := by
    rw [← Submodule.map_top, ← B.span_eq, Submodule.map_span, ← Set.range_comp]
    congr 2
    exact funext hf
  have hd : f.det = B.det v := by
    rw [← LinearMap.det_toMatrix B]
    rw [Basis.det_apply]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, hf, Basis.toMatrix_apply]
  by_cases hn : f.det = 0
  · rw [← hd, hn, Int.natAbs_zero]
    change N.toAddSubgroup.index = 0
    by_contra! hi
    have hh : ∀ i, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • B i ∈ N := by
      intro i
      obtain ⟨n, hn, -, he⟩ := N.toAddSubgroup.exists_nsmul_mem_of_index_ne_zero hi (B i)
      exact ⟨n, hn, by exact_mod_cast he⟩
    choose n hn' hmem using hh
    have hh' : ∀ i, ∃ w : R, f w = (n i : ℤ) • B i := by
      intro i; exact LinearMap.mem_range.mp (hr.symm ▸ hmem i)
    choose w hw using hh'
    let g : R →ₗ[ℤ] R := B.constr ℤ w
    have hM : LinearMap.toMatrix B B (f.comp g) = Matrix.diagonal (fun i => (n i : ℤ)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, B.constr_basis, hw, map_smul, Basis.repr_self]
      by_cases h : i = j <;> simp [Matrix.diagonal_apply, h, eq_comm]
    have hdet : (f.comp g).det ≠ 0 := by
      rw [← LinearMap.det_toMatrix B, hM, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hn' i).ne')
    exact hdet (by rw [LinearMap.det_comp, hn, zero_mul])
  · have hker : LinearMap.ker f = ⊥ := by
      by_contra h; exact hn (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
    let e : R ≃ₗ[ℤ] LinearMap.range f := LinearEquiv.ofInjective f (LinearMap.ker_eq_bot.mp hker)
    have hI := AddSubgroup.index_eq_natAbs_det B (LinearMap.range f).toAddSubgroup (B.map e)
    have he : (fun i => (((B.map e) i : (LinearMap.range f).toAddSubgroup.toIntSubmodule) : R)) = v := by
      funext i
      exact hf i
    rw [he] at hI
    simpa [hr, N] using hI

private lemma powers {R : Type} [CommRing R] (B : Basis (Fin 3) ℤ R) (α : R) :
    Submodule.span ℤ (Set.range (fun i : Fin 3 => α^i.val)) =
      (Algebra.adjoin ℤ {α}).toSubmodule := by
  letI : Module.Free ℤ R := Module.Free.of_basis B
  letI : Module.Finite ℤ R := Module.Finite.of_basis B
  let f := Algebra.lmul ℤ R α
  have h := Submodule.span_range_natDegree_eq_adjoin f.charpoly_monic
    (Algebra.aeval_self_charpoly_lmul (R := ℤ) α)
  rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis B, Fintype.card_fin] at h
  have hs : Set.range (fun i : Fin 3 => α^i.val) =
      (↑((Finset.range 3).image (fun k => α^k)) : Set R) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i,hi⟩,he⟩⟩
  rw [hs]
  exact h

private lemma coordinates {R : Type} [CommRing R] (B : Basis (Fin 3) ℤ R) (r s t : ℤ) (i : Fin 3) :
    B.repr (r • B 0 + s • B 1 + t • B 2) i = ![r,s,t] i := by
  simp only [map_add, map_smul, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [Finsupp.single_apply]

private lemma formula {R : Type} [CommRing R] (B : Basis (Fin 3) ℤ R) (h₁ : B 0 = 1)
    (a b c d : ℤ)
    (hωθ : B 1 * B 2 = ((-a*d : ℤ) : R))
    (hω : B 1 ^ 2 = ((-a*c : ℤ) : R) + b • B 1 - a • B 2)
    (hθ : B 2 ^ 2 = ((-b*d : ℤ) : R) + d • B 1 - c • B 2)
    (r x y : ℤ) :
    (Algebra.adjoin ℤ {r • B 0 + x • B 1 + y • B 2}).toSubring.toAddSubgroup.index =
      (form a b c d x y).natAbs := by
  let α := r • B 0 + x • B 1 + y • B 2
  have hp := index_span B (fun i : Fin 3 => α^i.val)
  rw [powers B] at hp
  change _ = _
  rw [show (Algebra.adjoin ℤ {α}).toSubring.toAddSubgroup.index = _ from hp]
  have hsq : α^2 = (r^2-a*c*x^2-2*a*d*x*y-b*d*y^2) • B 0 +
      (2*r*x + b*x^2 + d*y^2) • B 1 + (2*r*y-a*x^2-c*y^2) • B 2 := by
    simp only [α, h₁, zsmul_eq_mul]
    rw [show ((r : R) * 1 + (x : R) * B 1 + (y : R) * B 2)^2 =
      (r : R)^2 + (x : R)^2*(B 1)^2 + (y : R)^2*(B 2)^2 +
      2*(r : R)*x*B 1 + 2*(r : R)*y*B 2 + 2*(x : R)*y*(B 1 * B 2) by ring]
    simp only [hωθ, hω, hθ, zsmul_eq_mul]
    push_cast
    ring
  have hmat : B.toMatrix (fun i : Fin 3 => α^i.val) =
      !![1, r, r^2-a*c*x^2-2*a*d*x*y-b*d*y^2;
         0, x, 2*r*x+b*x^2+d*y^2;
         0, y, 2*r*y-a*x^2-c*y^2] := by
    ext i j
    rw [Basis.toMatrix_apply]
    fin_cases j
    · change B.repr (α^0) i = _
      rw [pow_zero, ← h₁, Basis.repr_self]
      fin_cases i <;> simp [Matrix.cons_val]
    · change B.repr (α^1) i = _
      rw [pow_one, coordinates]
      fin_cases i <;> rfl
    · change B.repr (α^2) i = _
      rw [hsq, coordinates]
      fin_cases i <;> rfl
  rw [Basis.det_apply, hmat, Matrix.det_fin_three]
  have e : (x*(2*r*y-a*x^2-c*y^2)-(2*r*x+b*x^2+d*y^2)*y) = -(form a b c d x y) := by
    unfold form; ring
  simp [Matrix.cons_val, e]

theorem OMA.solution : type_of% @OMA.S_mo_326914.main := by
  intro R _ B h₁ a b c d hωθ hω hθ m hm
  constructor
  · rintro ⟨α, hα⟩
    have he : α = (B.repr α 0) • B 0 + (B.repr α 1) • B 1 + (B.repr α 2) • B 2 := by
      simpa [Fin.sum_univ_three] using (B.sum_repr α).symm
    rw [he, formula B h₁ a b c d hωθ hω hθ] at hα
    let x := B.repr α 1
    let y := B.repr α 2
    change (form a b c d x y).natAbs = m at hα
    by_cases h : 0 ≤ form a b c d x y
    · exact ⟨x,y, by omega⟩
    · refine ⟨-x,-y, ?_⟩
      have e : form a b c d (-x) (-y) = -form a b c d x y := by unfold form; ring
      rw [e]; omega
  · rintro ⟨x,y,h⟩
    exact ⟨(0 : ℤ) • B 0 + x • B 1 + y • B 2, by rw [formula B h₁ a b c d hωθ hω hθ 0 x y, h]; simp⟩
