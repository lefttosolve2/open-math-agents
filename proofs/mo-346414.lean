import OMAStatements.S_mo_346414

/-
Crux (strong Nullstellensatz). For every d : ℕ, every ideal I of
MvPolynomial (Fin d) ℂ, and every q : MvPolynomial (Fin d) ℂ,
q ∈ I.radical if and only if for every z : Fin d → ℂ, if every
f : MvPolynomial (Fin d) ℂ with f ∈ I satisfies eval z f = 0,
then eval z q = 0.
-/

open MvPolynomial

private theorem mem_radical_iff_vanishes {d : ℕ} (I : Ideal (MvPolynomial (Fin d) ℂ))
    (q : MvPolynomial (Fin d) ℂ) :
    q ∈ I.radical ↔ ∀ z ∈ zeroLocus ℂ I, eval z q = 0 := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I]
  rfl

private theorem zeroLocus_nonempty {d : ℕ} {I : Ideal (MvPolynomial (Fin d) ℂ)}
    (hI : I ≠ ⊤) : (zeroLocus ℂ I).Nonempty := by
  by_contra h
  apply hI
  apply (Ideal.eq_top_iff_one I).2
  have h1 := (mem_radical_iff_vanishes I 1).2 fun z hz => (h ⟨z, hz⟩).elim
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp h1
  simpa only [one_pow] using hm

private theorem eq_zero_iff_eval_zero {d : ℕ} (q : MvPolynomial (Fin d) ℂ) :
    q = 0 ↔ ∀ x : Fin d → ℂ, eval x q = 0 := by
  constructor
  · rintro rfl x
    exact map_zero _
  · intro h
    obtain ⟨m, hm⟩ :=
      Ideal.mem_radical_iff.mp ((mem_radical_iff_vanishes ⊥ q).2 fun x _ => h x)
    exact IsNilpotent.eq_zero ⟨m, Ideal.mem_bot.mp hm⟩

private theorem eval_comp_algHom {N n : ℕ}
    (φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    (q : MvPolynomial (Fin N) ℂ) :
    eval x (φ q) = eval (fun i => eval x (φ (X i))) q := by
  have h : (aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).comp φ =
      aeval (fun i => eval x (φ (X i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    change aeval x (φ (X i)) = aeval _ (X i)
    rw [aeval_X]
    rfl
  exact DFunLike.congr_fun h q

theorem OMA.solution : type_of% @OMA.S_mo_346414.main := by
  intro N K n p
  let I := Ideal.span (Set.range p)
  have hzero : zeroLocus ℂ I = {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} := by
    change zeroLocus ℂ (Ideal.span (Set.range p)) = _
    rw [zeroLocus_span]
    ext z
    constructor
    · intro hz k
      exact hz (p k) ⟨k, rfl⟩
    · rintro hz _ ⟨k, rfl⟩
      exact hz k
  rw [← hzero]
  constructor
  · rintro ⟨Z, hZ⟩
    let φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval Z
    have hφ (x : Fin n → ℂ) (q : MvPolynomial (Fin N) ℂ) :
        eval x (φ q) = eval (fun i => eval x (Z i)) q := by
      simpa only [φ, aeval_X] using eval_comp_algHom φ x q
    refine ⟨φ, ?_, ?_⟩
    · change RingHom.ker φ = I.radical
      ext q
      rw [RingHom.mem_ker, mem_radical_iff_vanishes, hZ, eq_zero_iff_eval_zero]
      constructor
      · rintro h _ ⟨x, rfl⟩
        exact (hφ x q).symm.trans (h x)
      · intro h x
        exact (hφ x q).trans (h _ ⟨x, rfl⟩)
    · intro J hIJ hJ
      obtain ⟨z, hz⟩ := zeroLocus_nonempty hJ
      have hzI : z ∈ zeroLocus ℂ I := fun q hq => hz q (hIJ hq)
      rw [hZ] at hzI
      obtain ⟨x, hx⟩ := hzI
      change (fun i => eval x (Z i)) = z at hx
      have hmap : Ideal.map φ J ≤ RingHom.ker (eval x) := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro q hq
        change eval x (φ q) = 0
        rw [hφ, hx]
        exact hz q hq
      intro he
      rw [he] at hmap
      exact RingHom.ker_ne_top (eval x) (le_antisymm le_top hmap)
  · rintro ⟨φ, hker, hproper⟩
    refine ⟨fun i => φ (X i), Set.Subset.antisymm ?_ ?_⟩
    · intro z hz
      let J := RingHom.ker (eval z)
      have hIJ : I ≤ J := by
        intro q hq
        exact RingHom.mem_ker.mpr (hz q hq)
      obtain ⟨x, hx⟩ := zeroLocus_nonempty (hproper J hIJ (RingHom.ker_ne_top (eval z)))
      refine ⟨x, ?_⟩
      funext i
      have hi : X i - C (z i) ∈ J := by
        change eval z (X i - C (z i)) = 0
        simp
      have hxi : eval x (φ (X i - C (z i))) = 0 := hx _ (Ideal.mem_map_of_mem φ hi)
      rw [eval_comp_algHom] at hxi
      simpa only [map_sub, eval_X, eval_C, sub_eq_zero] using hxi
    · rintro _ ⟨x, rfl⟩ q hq
      have hqrad : q ∈ (Ideal.span (Set.range p)).radical := Ideal.le_radical hq
      have hqker : q ∈ RingHom.ker φ := hker.symm ▸ hqrad
      change eval (fun i => eval x (φ (X i))) q = 0
      rw [← eval_comp_algHom φ, RingHom.mem_ker.mp hqker, map_zero]
