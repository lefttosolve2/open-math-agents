import OMAStatements.S_mo_201108

open scoped ComplexOrder

namespace MO201108Disproof

lemma disproof : ¬ (type_of% @OMA.S_mo_201108.main) := by
  intro hmain
  let f : ℂ → (Fin 1 → ℂ) := fun z _ => z ^ 2
  have hf_diff : Differentiable ℂ f := by
    rw [differentiable_pi]
    intro _
    exact differentiable_id.pow 2
  let v : Fin (2 * 1) → (Fin 1 → ℂ) := fun k =>
    if k.val = 0 then (fun _ => (1 : ℂ)) else (fun _ => Complex.I)
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      Complex.real_smul, v, Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero,
      ite_false] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    intro i
    fin_cases i
    · exact hre
    · exact him
  have hM : ∃ M : Matrix (Fin 1) (Fin 1) ℂ, M.PosDef ∧
      ∀ ℓ ∈ Submodule.span ℤ (Set.range v), ∀ ℓ' ∈ Submodule.span ℤ (Set.range v),
        ∃ m : ℤ, (dotProduct (star ℓ) (M.mulVec ℓ')).im = m := by
    refine ⟨1, Matrix.PosDef.one, ?_⟩
    intro ℓ hℓ ℓ' hℓ'
    have hmem : ∀ w ∈ Submodule.span ℤ (Set.range v),
        ∃ a b : ℤ, w 0 = (a : ℂ) + (b : ℂ) * Complex.I := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact ⟨1, 0, by simp [v]⟩
        · exact ⟨0, 1, by simp [v]⟩
      · exact ⟨0, 0, by simp⟩
      · rintro x y _ _ ⟨a₁, b₁, hx⟩ ⟨a₂, b₂, hy⟩
        refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
        simp only [Pi.add_apply, hx, hy, Int.cast_add]; ring
      · rintro c x _ ⟨a, b, hx⟩
        refine ⟨c * a, c * b, ?_⟩
        simp only [Pi.smul_apply, zsmul_eq_mul, hx, Int.cast_mul]; ring
    obtain ⟨a, b, hℓ0⟩ := hmem ℓ hℓ
    obtain ⟨c, d, hℓ'0⟩ := hmem ℓ' hℓ'
    refine ⟨a * d - b * c, ?_⟩
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.star_apply, hℓ0, hℓ'0]
    simp only [Complex.star_def, map_add, map_mul, map_intCast, Complex.conj_I,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    push_cast
    ring
  have hrange : Set.range f = Set.univ := by
    ext y
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (y 0)
    refine ⟨w, ?_⟩
    ext i
    fin_cases i
    simpa [f, sq] using hw.symm
  have hstab : ∀ ℓ ∈ Submodule.span ℤ (Set.range v),
      (fun x => x + ℓ) '' Set.range f = Set.range f := by
    intro ℓ _
    rw [hrange]
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨y - ℓ, sub_add_cancel y ℓ⟩
  obtain ⟨a, b, hab⟩ := hmain 1 le_rfl f hf_diff v hv_lin hM hstab
  have h0 := congrFun (hab 0) 0
  have h1 := congrFun (hab 1) 0
  have hm1 := congrFun (hab (-1)) 0
  simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_pow two_ne_zero,
    zero_mul, zero_add, one_pow, one_mul, neg_sq, neg_mul] at h0 h1 hm1
  have h2 : (2 : ℂ) = 0 := by linear_combination h1 + hm1 - 2 * h0
  norm_num at h2

end MO201108Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) :=
  MO201108Disproof.disproof
