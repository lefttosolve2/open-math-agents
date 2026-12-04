import OMAStatements.S_mo_30838
open OMA.S_mo_30838

lemma mo30838_mem {R : Type} [CommRing R] (a : R) :
    a ∈ nilradical R ↔ IsNilpotent a := by
  change (∃ n : ℕ, a ^ n ∈ (⊥ : Ideal R)) ↔ IsNilpotent a
  simp [IsNilpotent]

lemma mo30838_irred (R : Type) [CommRing R] [Nontrivial R]
    (h : ∀ a b : R, IsNilpotent (a * b) → IsNilpotent a ∨ IsNilpotent b) :
    IrreducibleSpace (PrimeSpectrum R) := by
  have hp : (nilradical R).IsPrime := by
    refine ⟨?_, ?_⟩
    · intro he
      have hh : (1 : R) ∈ nilradical R := by
        rw [he]
        simp
      have hn : IsNilpotent (1 : R) := (mo30838_mem 1).mp hh
      obtain ⟨n, hn⟩ := hn
      simp at hn
    · intro a b hab
      simp only [mo30838_mem] at hab ⊢
      exact h a b hab
  exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr hp

abbrev Mo30838Ring := TrivSqZeroExt ℤ (ZMod 2)

def mo30838_unop : ℤᵐᵒᵖ →+* ℤ where
  toFun := MulOpposite.unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_comm (MulOpposite.unop b) (MulOpposite.unop a)

instance : Module ℤᵐᵒᵖ (ZMod 2) :=
  Module.compHom (ZMod 2) mo30838_unop

instance : IsCentralScalar ℤ (ZMod 2) where
  op_smul_eq_smul _ _ := rfl

def mo30838_fst : Mo30838Ring →+* ℤ where
  toFun := TrivSqZeroExt.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma mo30838_nil (x : Mo30838Ring) : IsNilpotent x ↔ x.fst = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have hh := congrArg mo30838_fst hn
    simp only [map_pow, map_zero] at hh
    change x.fst ^ n = 0 at hh
    by_contra he
    exact (pow_ne_zero n he) hh
  · intro hx
    refine ⟨2, ?_⟩
    rw [pow_two]
    ext <;> simp [hx]

theorem OMA.solution : type_of% @OMA.S_mo_30838.main := by
  constructor
  · intro R _ hR h
    let _ : Nontrivial R := hR
    apply mo30838_irred R
    intro a b hab
    obtain ⟨n, hn⟩ := hab
    rw [mul_pow] at hn
    by_cases hb : b ^ n = 0
    · exact Or.inr ⟨n, hb⟩
    · obtain ⟨m, hm⟩ := h (a ^ n) ⟨b ^ n, hb, hn⟩
      exact Or.inl ⟨n * m, by rwa [pow_mul]⟩
  · intro h
    have hR : Nontrivial Mo30838Ring := inferInstance
    have hi : IrreducibleSpace (PrimeSpectrum Mo30838Ring) := by
      apply mo30838_irred
      intro a b hab
      simp only [mo30838_nil] at hab ⊢
      exact mul_eq_zero.mp hab
    let a : Mo30838Ring := ⟨2, 0⟩
    let b : Mo30838Ring := ⟨0, 1⟩
    have hb : b ≠ 0 := by
      intro e
      have hs := congrArg TrivSqZeroExt.snd e
      exact one_ne_zero hs
    have hz : a * b = 0 := by
      apply TrivSqZeroExt.ext
      · change (2 : ℤ) * 0 = 0
        simp
      · simp only [TrivSqZeroExt.snd_mul]
        change (2 : ℤ) • (1 : ZMod 2) + MulOpposite.op (0 : ℤ) • (0 : ZMod 2) = 0
        norm_num [two_zsmul]
        decide
    have hn := h Mo30838Ring hR hi a ⟨b, hb, hz⟩
    rw [mo30838_nil] at hn
    norm_num [a] at hn
