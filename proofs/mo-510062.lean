import OMAStatements.S_mo_510062

open OMA.S_mo_510062 MvPolynomial

namespace OMA.X_mo_510062

variable {K : Type*} [Field K] {n : ℕ} (v : Valuation K Value) (W : Fin n → Kˣ)
  (I : Ideal (MvPolynomial (Fin n) K))

def Good (p : MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring)) : Prop :=
  ∃ f ∈ I, ∃ F : MvPolynomial (Fin n) v.valuationSubring,
    map v.valuationSubring.subtype F = rescale W f ∧ map (IsLocalRing.residue _) F = p

theorem val_one (x : v.valuationSubring) (hx : IsLocalRing.residue _ x ≠ 0) :
    v (x : K) = 1 := by
  have hu : IsUnit x := by
    by_contra h
    exact hx ((IsLocalRing.residue_eq_zero_iff x).mpr ((IsLocalRing.mem_maximalIdeal x).mpr h))
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h1 : v (x : K) * v (y : K) = 1 := by
    have hxy : (x : K) * (y : K) = 1 := by
      have := congrArg Subtype.val hy; simpa using this
    rw [← map_mul, hxy, map_one]
  have hx1 : v (x : K) ≤ 1 := x.2
  have hy1 : v (y : K) ≤ 1 := y.2
  apply le_antisymm hx1
  calc (1 : Value) = v (x : K) * v (y : K) := h1.symm
    _ ≤ v (x : K) * 1 := by gcongr
    _ = v (x : K) := mul_one _

theorem good_zero : Good v W I 0 := ⟨0, I.zero_mem, 0, by simp, by simp⟩

theorem good_add {p q} (hp : Good v W I p) (hq : Good v W I q) : Good v W I (p + q) := by
  obtain ⟨f, hf, F, h1, h2⟩ := hp
  obtain ⟨g, hg, G, h3, h4⟩ := hq
  exact ⟨f + g, I.add_mem hf hg, F + G, by rw [map_add, map_add, h1, h3], by rw [map_add, h2, h4]⟩

theorem good_C {p} (r : IsLocalRing.ResidueField v.valuationSubring) (hp : Good v W I p) :
    Good v W I (C r * p) := by
  obtain ⟨f, hf, F, h1, h2⟩ := hp
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective r
  refine ⟨C (u : K) * f, I.mul_mem_left _ hf, C u * F, ?_, ?_⟩
  · rw [map_mul, map_C, h1, map_mul]
    simp [rescale]
  · rw [map_mul, map_C, h2]

theorem good_X {p} (i : Fin n) (hp : Good v W I p) : Good v W I (X i * p) := by
  obtain ⟨f, hf, F, h1, h2⟩ := hp
  refine ⟨C ((W i)⁻¹ : K) * X i * f, I.mul_mem_left _ hf, X i * F, ?_, ?_⟩
  · rw [map_mul, map_X, h1, map_mul, map_mul]
    simp only [rescale, aeval_C, aeval_X, algebraMap_eq]
    rw [← mul_assoc (C _), ← C_mul, inv_mul_cancel₀ (W i).ne_zero, C_1, one_mul]
  · rw [map_mul, map_X, h2]

theorem good_mul (a : MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring)) :
    ∀ x, Good v W I x → Good v W I (a * x) := by
  induction a using MvPolynomial.induction_on with
  | C r => exact fun x hx => good_C v W I r hx
  | add a b ha hb => intro x hx; rw [add_mul]; exact good_add v W I (ha x hx) (hb x hx)
  | mul_X a i ha => intro x hx; rw [mul_assoc]; exact ha _ (good_X v W I i hx)

end OMA.X_mo_510062

open OMA.X_mo_510062 in
theorem OMA.solution : type_of% @OMA.S_mo_510062.main := by
  intro K _ n v s hs1 _ _ W _ I
  have key : initialForms v s W I = {p | Good v W I p} := by
    ext p
    constructor
    · rintro (rfl | ⟨f, hf, c, F, -, h1, -, h2⟩)
      · exact good_zero v W I
      · refine ⟨C c * f, I.mul_mem_left _ hf, F, ?_, h2⟩
        rw [h1, map_mul]
        simp [rescale]
    · rintro ⟨f, hf, F, h1, h2⟩
      by_cases hp : p = 0
      · exact Or.inl hp
      · right
        have hm : ∃ m, v ((coeff m F : v.valuationSubring) : K) = 1 := by
          by_contra hcon
          push Not at hcon
          apply hp
          rw [← h2]
          ext m
          rw [coeff_map, coeff_zero]
          by_contra hne
          exact hcon m (val_one v _ hne)
        refine ⟨f, hf, 1, F, ?_, ?_, hm, h2⟩
        · rw [map_one, hs1]
        · rw [h1, C_1, one_mul]
  apply Set.Subset.antisymm _ Ideal.subset_span
  rw [key]
  intro p hp
  induction hp using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact good_zero v W I
  | add x y _ _ hx hy => exact good_add v W I hx hy
  | smul a x _ hx =>
    simp only [smul_eq_mul]
    exact good_mul v W I a x hx
