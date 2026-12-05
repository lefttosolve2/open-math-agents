import OMAStatements.S_mo_235793
import Mathlib

open OMA.S_mo_235793 Polynomial

private noncomputable def cuspEval : MvPolynomial (Fin 2) ℚ →+* ℚ[X] :=
  MvPolynomial.eval₂Hom C (fun j => X ^ ((j : ℕ) + 2))

private theorem cusp_coeff_one (p : MvPolynomial (Fin 2) ℚ) :
    (cuspEval p).coeff 1 = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [cuspEval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp [cuspEval, coeff_mul_X_pow']

private theorem cusp_x2 : (X : ℚ[X]) ^ 2 ∈ cuspEval.range :=
  ⟨MvPolynomial.X 0, by simp [cuspEval]⟩

private theorem cusp_x3 : (X : ℚ[X]) ^ 3 ∈ cuspEval.range :=
  ⟨MvPolynomial.X 1, by simp [cuspEval]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235793.main) := by
  intro h
  let R := cuspEval.range
  let i : R →+* ℚ[X] := R.subtype
  letI : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ _
    cuspEval.rangeRestrict_surjective
  let ev : R →+* ℚ := constantCoeff.comp i
  let m := RingHom.ker ev
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev (by
    intro c
    refine ⟨⟨C c, ⟨MvPolynomial.C c, by simp [cuspEval]⟩⟩, ?_⟩
    simp [ev, i])
  let a : R := ⟨X^2, cusp_x2⟩
  let f : R := ⟨X^3, cusp_x3⟩
  have ha : a ∈ m := by change constantCoeff (X^2 : ℚ[X]) = 0; simp
  have hf : f ∈ m := by change constantCoeff (X^3 : ℚ[X]) = 0; simp
  have ha0 : a ≠ 0 := by
    intro e
    have he := congrArg i e
    change (X : ℚ[X])^2 = 0 at he
    exact (pow_ne_zero _ X_ne_zero) he
  have hf0 : f ≠ 0 := by
    intro e
    have he := congrArg i e
    change (X : ℚ[X])^3 = 0 at he
    exact (pow_ne_zero _ X_ne_zero) he
  have hrat : ∀ x ∈ m, ∃ b : ℚ[X], i a * b = i x := by
    intro x hx
    have h0 : (i x).coeff 0 = 0 := hx
    have h1 : (i x).coeff 1 = 0 := by
      obtain ⟨p, hp⟩ := x.property
      change cuspEval p = i x at hp
      rw [← hp]
      exact cusp_coeff_one p
    obtain ⟨b, hb⟩ := (X_pow_dvd_iff (n := 2)).mpr (by
      intro d hd
      interval_cases d <;> assumption : ∀ d < 2, (i x).coeff d = 0)
    exact ⟨b, hb.symm⟩
  have horder : f ∉ m ^ (1+1) := by
    intro hf2
    have hmap : Ideal.map i m ≤ Ideal.span {(X : ℚ[X])^2} := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨b, hb⟩ := hrat x hx
      exact Ideal.mem_span_singleton.mpr ⟨b, hb.symm⟩
    have hh := Ideal.mem_map_of_mem i hf2
    rw [Ideal.map_pow] at hh
    have hh' := (pow_le_pow_left' hmap (1+1)) hh
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hh'
    change ((X : ℚ[X])^2)^(1+1) ∣ X^3 at hh'
    rw [← pow_mul] at hh'
    have hzero := (X_pow_dvd_iff.mp hh') 3 (by decide)
    simp at hzero
  have eqn := h R ℚ[X] i Subtype.val_injective m hm a f ha ha0 hf hf0 hrat 1
    (by simpa using hf) horder
  let B := chart i m a
  let a' : B := ⟨i a, Subring.subset_closure (Or.inl ⟨a, rfl⟩)⟩
  let f' : B := ⟨i f, Subring.subset_closure (Or.inl ⟨f, rfl⟩)⟩
  let t : B := ⟨X, Subring.subset_closure (Or.inr ⟨f, hf, by
    change (X : ℚ[X])^2 * X = X^3
    ring⟩)⟩
  change Ideal.span {f'} = saturation (Ideal.span {f'}) a' * (Ideal.span {a'}) ^ 1 at eqn
  have ht : (1 : B) ∈ saturation (Ideal.span {f'}) a' := by
    change ∃ n : ℕ, a'^n * 1 ∈ Ideal.span {f'}
    refine ⟨2, Ideal.mem_span_singleton.mpr ⟨t, ?_⟩⟩
    apply Subtype.ext
    change ((X : ℚ[X])^2)^2 * 1 = X^3 * X
    ring
  rw [(Ideal.eq_top_iff_one _).mpr ht, Ideal.top_mul, pow_one] at eqn
  have hmem : a' ∈ Ideal.span {f'} := eqn ▸ Ideal.subset_span (Set.mem_singleton a')
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  have hdiv : (X : ℚ[X])^3 ∣ X^2 := ⟨b, congrArg Subtype.val hb⟩
  have hzero := X_pow_dvd_iff.mp hdiv 2 (by decide)
  simp at hzero
