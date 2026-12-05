import OMAStatements.S_mo_201108
import Mathlib

open scoped ComplexOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) := by
  intro h
  have hv : LinearIndependent ℝ (![fun _ => 1, fun _ => Complex.I] : Fin 2 → (Fin 1 → ℂ)) := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    simp [Complex.ext_iff] at h0
    exact h0
  have key : ∀ ℓ ∈ Submodule.span ℤ
      (Set.range (![fun _ => 1, fun _ => Complex.I] : Fin 2 → (Fin 1 → ℂ))),
      ∃ a b : ℤ, ℓ 0 = (a : ℂ) + (b : ℂ) * Complex.I := by
    intro ℓ hℓ
    rw [Submodule.mem_span_range_iff_exists_fun ℤ] at hℓ
    obtain ⟨c, rfl⟩ := hℓ
    exact ⟨c 0, c 1, by simp [Fin.sum_univ_two]⟩
  have hsurj : Set.range (fun (z : ℂ) (_ : Fin 1) => z ^ 2) = Set.univ := by
    rw [Set.range_eq_univ]
    intro y
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y 0) zero_lt_two
    refine ⟨z, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact hz
  obtain ⟨a, b, hab⟩ := h 1 le_rfl (fun z _ => z ^ 2) (by fun_prop)
    (![fun _ => 1, fun _ => Complex.I] : Fin 2 → (Fin 1 → ℂ)) hv
    ⟨1, Matrix.PosDef.one, by
      intro ℓ hℓ ℓ' hℓ'
      obtain ⟨a, b, hl⟩ := key ℓ hℓ
      obtain ⟨c, d, hl'⟩ := key ℓ' hℓ'
      refine ⟨a * d - b * c, ?_⟩
      have e : dotProduct (star ℓ) ((1 : Matrix (Fin 1) (Fin 1) ℂ).mulVec ℓ') = star (ℓ 0) * ℓ' 0 := by
        simp [dotProduct]
      rw [e, hl, hl']
      simp
      ring⟩
    (by
      intro ℓ hℓ
      rw [hsurj, Set.image_univ]
      exact (add_right_surjective ℓ).range_eq)
  have h0 := congrFun (hab 0) 0
  have h1 := congrFun (hab 1) 0
  have h2 := congrFun (hab 2) 0
  simp at h0 h1 h2
  rw [← h0] at h1 h2
  simp at h1 h2
  rw [← h1] at h2
  norm_num at h2
