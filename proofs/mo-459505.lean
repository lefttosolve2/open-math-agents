import OMAStatements.S_mo_459505

open OMA.S_mo_459505

private abbrev Labels := ZMod 2 × ZMod 4
private abbrev Perm := Equiv.Perm (Fin 8)

private def labels : Labels ≃ Fin 8 :=
  ((ZMod.finEquiv 2).symm.toEquiv.prodCongr
    (ZMod.finEquiv 4).symm.toEquiv).trans finProdFinEquiv

private def shift (a : Labels) : Perm :=
  labels.symm.trans ((Equiv.addLeft a).trans labels)

private theorem shift_apply (a : Labels) (i : Fin 8) :
    shift a i = labels (a + labels.symm i) := rfl

private theorem shift_zero : shift 0 = 1 := by
  ext i
  simp [shift_apply]

private theorem shift_mul (a b : Labels) : shift a * shift b = shift (a + b) := by
  ext i
  simp [shift_apply, add_assoc]

private theorem shift_inv (a : Labels) : (shift a)⁻¹ = shift (-a) := by
  have h : shift a * shift (-a) = 1 := by rw [shift_mul, add_neg_cancel, shift_zero]
  exact inv_eq_of_mul_eq_one_right h

private def σ : Perm where
  toFun := ![0,1,4,7,2,3,6,5]
  invFun := ![0,1,4,5,2,7,6,3]
  left_inv := by decide
  right_inv := by decide

private def ζ : Perm := σ⁻¹ * shift (0,1) * σ

private theorem positive_table :
    ∀ a b : Labels, ∃ c : Labels, ∀ i : Fin 8,
      ((σ * shift a * σ⁻¹) * shift b * (σ * shift a * σ⁻¹)⁻¹) i = shift c i := by
  decide

private theorem negative_table :
    ¬ ∃ c : Labels, ∀ i : Fin 8, (ζ * shift (0,1) * ζ⁻¹) i = shift c i := by
  decide

private def basisVector (i : Fin 8) : Space := Pi.single i 1

private def IsSigned (g : GL8) (p : Perm) : Prop :=
  ∀ i : Fin 8, ∃ s : ℂ, s * s = 1 ∧ g (basisVector i) = s • basisVector (p i)

private theorem signed_one : IsSigned 1 1 := by
  intro i
  exact ⟨1, one_mul _, by simp⟩

private theorem signed_mul {g h : GL8} {p q : Perm} (hg : IsSigned g p) (hh : IsSigned h q) :
    IsSigned (g * h) (p * q) := by
  intro i
  obtain ⟨t, ht, ht'⟩ := hh i
  obtain ⟨s, hs, hs'⟩ := hg (q i)
  refine ⟨t*s, ?_, ?_⟩
  · rw [mul_mul_mul_comm, ht, hs, one_mul]
  · rw [LinearEquiv.mul_apply, ht', map_smul, hs', smul_smul]
    rfl

private theorem signed_inv {g : GL8} {p : Perm} (hg : IsSigned g p) :
    IsSigned g⁻¹ p⁻¹ := by
  intro i
  obtain ⟨s, hs, hs'⟩ := hg (p.symm i)
  have hi : g (basisVector (p.symm i)) = s • basisVector i := by simpa using hs'
  refine ⟨s, hs, g.injective ?_⟩
  change g (g.symm (basisVector i)) = g (s • basisVector (p.symm i))
  rw [g.apply_symm_apply, map_smul, hi, smul_smul, hs, one_smul]

private theorem signed_conj {g h : GL8} {p q : Perm} (hg : IsSigned g p) (hh : IsSigned h q) :
    IsSigned (g * h * g⁻¹) (p * q * p⁻¹) :=
  signed_mul (signed_mul hg hh) (signed_inv hg)

private theorem signed_unique {g : GL8} {p q : Perm} (hp : IsSigned g p) (hq : IsSigned g q) :
    p = q := by
  apply Equiv.ext
  intro i
  obtain ⟨s, hs, hs'⟩ := hp i
  obtain ⟨t, -, ht⟩ := hq i
  by_contra hn
  have he : s • basisVector (p i) (p i) = t • basisVector (q i) (p i) :=
    congrFun (hs'.symm.trans ht) (p i)
  have hz : basisVector (q i) (p i) = 0 := Pi.single_eq_of_ne hn _
  have ho : basisVector (p i) (p i) = 1 := Pi.single_eq_same _ _
  rw [hz, ho, smul_zero, smul_eq_mul, mul_one] at he
  simp [he] at hs

private def signedTranslations : Subgroup GL8 where
  carrier := {g | ∃ a : Labels, IsSigned g (shift a)}
  one_mem' := ⟨0, by rw [shift_zero]; exact signed_one⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, shift_mul a b ▸ signed_mul ha hb⟩
  inv_mem' := by
    rintro g ⟨a, ha⟩
    exact ⟨-a, shift_inv a ▸ signed_inv ha⟩

private def ofPerm (p : Perm) : GL8 :=
  LinearEquiv.funCongrLeft ℂ ℂ p.symm

private theorem ofPerm_basis (p : Perm) (i : Fin 8) :
    ofPerm p (basisVector i) = basisVector (p i) := by
  funext j
  change basisVector i (p.symm j) = basisVector (p i) j
  by_cases hj : j = p i
  · subst j
    simp [basisVector]
  · have hj' : p.symm j ≠ i := fun h => hj (by simpa using congrArg p h)
    simp [basisVector, hj, hj']

private theorem signed_ofPerm (p : Perm) : IsSigned (ofPerm p) p :=
  fun i => ⟨1, by simp, by simp [ofPerm_basis]⟩

private theorem shift_mem (a : Labels) : ofPerm (shift a) ∈ signedTranslations :=
  ⟨a, signed_ofPerm _⟩

private theorem translations_finite : Finite signedTranslations := by
  let Std := Set.range (fun q : Fin 8 × Bool =>
    (if q.2 then (1 : ℂ) else -1) • basisVector q.1)
  let : Finite Std := (Set.finite_range _).to_subtype
  let evalBasis (g : signedTranslations) (i : Fin 8) : Std := by
    refine ⟨g.val (basisVector i), ?_⟩
    obtain ⟨a, ha⟩ := g.property
    obtain ⟨s, hs, h⟩ := ha i
    rcases mul_self_eq_one_iff.mp hs with hs' | hs'
    · exact ⟨(shift a i, true), by simpa [hs'] using h.symm⟩
    · exact ⟨(shift a i, false), by simpa [hs'] using h.symm⟩
  refine Finite.of_injective evalBasis ?_
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun ℂ (Fin 8)).ext
  intro i
  rw [Pi.basisFun_apply]
  exact congrArg (fun w : Std => w.val) (congrFun he i)

private def changeSign (i : Fin 8) : GL8 :=
  LinearEquiv.piCongrRight fun j =>
    if j = i then LinearEquiv.neg ℂ else LinearEquiv.refl ℂ ℂ

private theorem changeSign_apply (i : Fin 8) (v : Space) (j : Fin 8) :
    changeSign i v j = if j = i then -v j else v j := by
  simp only [changeSign, LinearEquiv.piCongrRight_apply]
  split <;> simp

private theorem changeSign_mem (i : Fin 8) : changeSign i ∈ signedTranslations := by
  refine ⟨0, ?_⟩
  rw [shift_zero]
  intro j
  by_cases hj : j = i
  · subst j
    refine ⟨-1, by norm_num, ?_⟩
    funext k
    by_cases hk : k = i <;> simp [basisVector, changeSign_apply, hk, Pi.smul_apply, smul_eq_mul]
  · refine ⟨1, by simp, ?_⟩
    funext k
    by_cases hk : k = i
    · subst k
      simp [basisVector, changeSign_apply, Ne.symm hj]
    · simp [basisVector, changeSign_apply, hk]

private theorem translations_irreducible (M : Submodule ℂ Space)
    (hM : ∀ g ∈ signedTranslations, ∀ v ∈ M, g v ∈ M) : M = ⊥ ∨ M = ⊤ := by
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hvne⟩ := M.ne_bot_iff.mp hbot
  obtain ⟨i, hi⟩ : ∃ i : Fin 8, v i ≠ 0 := by
    by_contra! h
    exact hvne (funext h)
  have hd : v - changeSign i v = (2 * v i) • basisVector i := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [basisVector, changeSign_apply, Pi.smul_apply, smul_eq_mul, two_mul, sub_neg_eq_add]
    · simp [basisVector, changeSign_apply, hj, Pi.smul_apply, smul_eq_mul]
  have hvf := M.sub_mem hv (hM (changeSign i) (changeSign_mem i) v hv)
  rw [hd] at hvf
  have hscalar : (2 : ℂ) * v i ≠ 0 := mul_ne_zero (by norm_num) hi
  have he : basisVector i ∈ M := by
    have hm := M.smul_mem ((2 : ℂ) * v i)⁻¹ hvf
    rwa [smul_smul, inv_mul_cancel₀ hscalar, one_smul] at hm
  apply top_unique
  rw [← (Pi.basisFun ℂ (Fin 8)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  let a := labels.symm j - labels.symm i
  have haj : shift a i = j := by simp [shift_apply, a]
  have hj := hM (ofPerm (shift a)) (shift_mem a) (basisVector i) he
  rw [ofPerm_basis, haj] at hj
  rw [Pi.basisFun_apply]
  exact hj

theorem OMA.solution : type_of% @OMA.S_mo_459505.main := by
  refine ⟨signedTranslations, translations_finite, translations_irreducible, ofPerm σ, ?_, ?_⟩
  · intro h hh k hk
    obtain ⟨a, ha⟩ := hh
    obtain ⟨b, hb⟩ := hk
    obtain ⟨c, hc⟩ := positive_table a b
    have he := Equiv.ext hc
    exact ⟨c, he ▸ signed_conj (signed_conj (signed_ofPerm σ) ha) hb⟩
  · intro h
    let t := ofPerm (shift (0,1))
    have ht : t ∈ signedTranslations := shift_mem (0,1)
    have h₁ := h t ht
    have h₂ := h₁ t ht
    obtain ⟨c, hc⟩ := h₂
    have hs := signed_conj (signed_conj (signed_inv (signed_ofPerm σ))
      (signed_ofPerm (shift (0,1)))) (signed_ofPerm (shift (0,1)))
    exact negative_table ⟨c, fun i => congrArg (fun e : Perm => e i) (signed_unique hs hc)⟩
