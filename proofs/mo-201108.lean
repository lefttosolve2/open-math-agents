import OMAStatements.S_mo_201108

/-!
# Disproof of the lattice-invariant entire curve conjecture at n = 1 (`mo-201108`)

At `n = 1`, `ℂ¹ / (ℤ + i ℤ)` is an elliptic curve (hence an abelian variety, witnessed by
the `1 × 1` identity Hermitian form), and any surjective entire function `ℂ → ℂ¹` is
automatically invariant under translation by every element of the lattice. Taking `f z = z^2`
gives an explicit non-affine counterexample.
-/

namespace OMA.P_mo_201108

open scoped ComplexOrder

private def latticeGens : Fin (2 * 1) → (Fin 1 → ℂ) := ![fun _ => 1, fun _ => Complex.I]

private lemma latticeGens_linearIndependent : LinearIndependent ℝ latticeGens := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h0 := congrFun h 0
  simp at h0
  exact ⟨by simpa using congrArg Complex.re h0, by simpa using congrArg Complex.im h0⟩

private lemma span_coords_int :
    ∀ ℓ ∈ Submodule.span ℤ (Set.range latticeGens),
      ∃ a b : ℤ, (ℓ 0).re = a ∧ (ℓ 0).im = b := by
  intro ℓ hℓ
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    fin_cases k
    · exact ⟨1, 0, by simp [latticeGens]⟩
    · exact ⟨0, 1, by simp [latticeGens]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, b₁, h1, h2⟩ := hx
    obtain ⟨a₂, b₂, h3, h4⟩ := hy
    exact ⟨a₁ + a₂, b₁ + b₂, by simp [*], by simp [*]⟩
  | smul c x _ hx =>
    obtain ⟨a, b, h1, h2⟩ := hx
    exact ⟨c * a, c * b, by simp [h1], by simp [h2]⟩

private lemma solve_disproof :
    ¬ (∀ n : ℕ, 1 ≤ n →
      ∀ f : ℂ → (Fin n → ℂ), Differentiable ℂ f →
      ∀ v : Fin (2 * n) → (Fin n → ℂ), LinearIndependent ℝ v →
      (∃ M : Matrix (Fin n) (Fin n) ℂ, M.PosDef ∧
        ∀ ℓ ∈ Submodule.span ℤ (Set.range v), ∀ ℓ' ∈ Submodule.span ℤ (Set.range v),
          ∃ m : ℤ, (dotProduct (star ℓ) (M.mulVec ℓ')).im = m) →
      (∀ ℓ ∈ Submodule.span ℤ (Set.range v),
        (fun x => x + ℓ) '' Set.range f = Set.range f) →
      ∃ a b : Fin n → ℂ, ∀ z : ℂ, f z = z • a + b) := by
  intro hmain
  let f : ℂ → (Fin 1 → ℂ) := fun z _ => z ^ 2
  have hf_diff : Differentiable ℂ f := by
    rw [differentiable_pi]
    intro _
    exact differentiable_id.pow 2
  have hM : ∃ M : Matrix (Fin 1) (Fin 1) ℂ, M.PosDef ∧
      ∀ ℓ ∈ Submodule.span ℤ (Set.range latticeGens),
        ∀ ℓ' ∈ Submodule.span ℤ (Set.range latticeGens),
          ∃ m : ℤ, (dotProduct (star ℓ) (M.mulVec ℓ')).im = m := by
    refine ⟨1, .one, ?_⟩
    intro ℓ hℓ ℓ' hℓ'
    rcases span_coords_int ℓ hℓ with ⟨a₁, b₁, hre₁, him₁⟩
    rcases span_coords_int ℓ' hℓ' with ⟨a₂, b₂, hre₂, him₂⟩
    refine ⟨a₁ * b₂ - b₁ * a₂, ?_⟩
    simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply, Complex.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, hre₁, him₁, hre₂, him₂]
    push_cast
    ring
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y 0) two_pos
    exact ⟨z, funext fun i => by fin_cases i; exact hz⟩
  have hrange : Set.range f = Set.univ := Set.range_eq_univ.mpr hsurj
  have hinv : ∀ ℓ ∈ Submodule.span ℤ (Set.range latticeGens),
      (fun x => x + ℓ) '' Set.range f = Set.range f := by
    intro ℓ _
    rw [hrange]
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨y - ℓ, sub_add_cancel y ℓ⟩
  rcases hmain 1 le_rfl f hf_diff latticeGens latticeGens_linearIndependent hM hinv with
    ⟨a, b, hab⟩
  have h0 : (0 : ℂ) = b 0 := by simpa [f] using congrFun (hab 0) 0
  have h1 : (1 : ℂ) = a 0 + b 0 := by simpa [f] using congrFun (hab 1) 0
  have hm1 : (1 : ℂ) = -a 0 + b 0 := by simpa [f] using congrFun (hab (-1)) 0
  have : (2 : ℂ) = 0 := by linear_combination h1 + hm1 - 2 * h0
  norm_num at this

end OMA.P_mo_201108

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) :=
  OMA.P_mo_201108.solve_disproof
