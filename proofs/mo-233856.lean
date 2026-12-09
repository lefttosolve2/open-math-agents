import OMAStatements.S_mo_233856

/-
Crux. For every field K, every finite index type ι with a Fintype instance,
every index type τ, every f : MvPolynomial ι K, and every pair
U V : ι → MvPolynomial τ K, there exists G : ι → MvPolynomial τ K such that

  (∀ v : τ → K,
    eval (fun i => eval v (U i)) f - eval (fun i => eval v (V i)) f =
      ∑ i, eval v (G i) * (eval v (U i) - eval v (V i))) ∧
  (∀ v : τ → K, (∀ i : ι, eval v (U i) = eval v (V i)) →
    ∀ i : ι, eval v (G i) = eval (fun j => eval v (V j)) (pderiv i f)).

Here eval and pderiv are multivariate polynomial evaluation and partial differentiation.
-/

open MvPolynomial OMA.S_mo_233856

private theorem evalSubstitution {K ι τ : Type*} [Field K]
    (v : τ → K) (V : ι → MvPolynomial τ K) (p : MvPolynomial ι K) :
    eval v (bind₁ V p) = eval (fun i => eval v (V i)) p := by
  change eval v (eval₂ C V p) = _
  rw [eval₂_comp_left]
  have h : (eval v).comp C = RingHom.id K := by
    ext a
    simp
  rw [h]
  rfl

private theorem dividedDifference {K ι τ : Type*} [Field K] [Fintype ι]
    (f : MvPolynomial ι K) (U V : ι → MvPolynomial τ K) :
    ∃ G : ι → MvPolynomial τ K,
      (∀ v : τ → K, eval (fun i => eval v (U i)) f -
        eval (fun i => eval v (V i)) f =
          ∑ i, eval v (G i) * (eval v (U i) - eval v (V i))) ∧
      (∀ v : τ → K, (∀ i, eval v (U i) = eval v (V i)) →
        ∀ i, eval v (G i) = eval (fun j => eval v (V j)) (pderiv i f)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro v
      simp
    · intro v _ i
      simp
  | add p q hp hq =>
    obtain ⟨G, hG, dG⟩ := hp
    obtain ⟨H, hH, dH⟩ := hq
    refine ⟨fun i => G i + H i, ?_, ?_⟩
    · intro v
      simp only [map_add, add_mul, Finset.sum_add_distrib, ← hG v, ← hH v]
      ring
    · intro v hv i
      simp only [map_add, dG v hv, dH v hv]
  | mul_X p n hp =>
    obtain ⟨G, hG, dG⟩ := hp
    refine ⟨fun i => G i * U n + if i = n then bind₁ V p else 0, ?_, ?_⟩
    · intro v
      have hcoef (i : ι) :
          eval v (G i * U n + if i = n then bind₁ V p else 0) =
            eval v (G i) * eval v (U n) +
              if i = n then eval (fun j => eval v (V j)) p else 0 := by
        rw [map_add, map_mul]
        congr 1
        by_cases h : i = n
        · simp only [if_pos h, evalSubstitution]
        · simp only [if_neg h, map_zero]
      simp only [map_mul, eval_X, hcoef]
      calc
        _ = (eval (fun i => eval v (U i)) p - eval (fun i => eval v (V i)) p) *
            eval v (U n) + eval (fun i => eval v (V i)) p *
              (eval v (U n) - eval v (V n)) := by ring
        _ = _ := by
          rw [hG v, Finset.sum_mul]
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          congr 1
          exact Finset.sum_congr rfl (fun i _ => by ring)
    · intro v hv i
      simp only [map_add, map_mul, apply_ite, evalSubstitution, map_zero, dG v hv,
        hv n, pderiv_mul, eval_X]
      by_cases hi : i = n
      · subst i
        simp [mul_comm, add_comm]
      · simp [hi, pderiv_X_of_ne hi]

private theorem closureEquation {K : Type*} [Field K] {N : ℕ}
    {A B : Set (Point K N)} {p : Fin 3 → Point K N}
    (hp : secantIncidenceClosure A B p)
    (f : MvPolynomial (Fin 3 × Fin (N + 1)) K)
    (hf : ∀ v ∈ secantRepresentatives A B, eval v f = 0) :
    eval (Function.uncurry fun i => (p i).rep) f = 0 := by
  exact hp.2.2 f hf

private theorem spanCoefficients {K ι : Type*} [Field K] {a b c : ι → K} :
    Submodule.span K {c} ≤ Submodule.span K {a} ⊔ Submodule.span K {b} ↔
      ∃ r s : K, ∀ i, r * a i + s * b i = c i := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨r, s, fun i => congrFun huv i⟩
  · rintro ⟨r, s, h⟩
    refine ⟨r • a, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩,
      s • b, Submodule.mem_span_singleton.mpr ⟨s, rfl⟩, funext h⟩

private theorem lineCoefficients {K : Type*} [Field K] {N : ℕ}
    {a b c : Coordinates K N} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    OnSecant (Projectivization.mk K a ha) (Projectivization.mk K b hb)
        (Projectivization.mk K c hc) ↔
      Projectivization.mk K a ha ≠ Projectivization.mk K b hb ∧
        ∃ r s : K, ∀ i, r * a i + s * b i = c i := by
  simp only [OnSecant, Projectivization.submodule_mk, spanCoefficients]

private theorem evalScaleZero {K : Type*} [Field K] [Infinite K]
    {N : ℕ} {A : Set (Point K N)} {f : MvPolynomial (Fin (N + 1)) K}
    (hf : f ∈ coneIdeal A) {a : Coordinates K N} (ha : a ≠ 0)
    (hx : Projectivization.mk K a ha ∈ A) (t : K) :
    eval (fun i => t * a i) f = 0 := by
  have hne (s : K) (hs : s ≠ 0) : eval (fun i => s * a i) f = 0 := by
    have hsa : s • a ≠ 0 := smul_ne_zero hs ha
    have hmk : Projectivization.mk K (s • a) hsa = Projectivization.mk K a ha :=
      (Projectivization.mk_eq_mk_iff' K _ _ hsa ha).2 ⟨s, rfl⟩
    have hcone : s • a ∈ puncturedCone A := ⟨hsa, hmk.symm ▸ hx⟩
    exact hf _ hcone
  let P : MvPolynomial Unit K := bind₁ (fun i => MvPolynomial.X () * C (a i)) f
  have hP : MvPolynomial.X () * P = 0 := by
    apply MvPolynomial.funext
    intro w
    simp only [map_mul, eval_X, map_zero, P, evalSubstitution, eval_C]
    by_cases hw : w () = 0
    · simp [hw]
    · rw [hne (w ()) hw, mul_zero]
  have hzero : P = 0 := (mul_eq_zero.mp hP).resolve_left (X_ne_zero ())
  have h := congrArg (eval (fun _ : Unit => t)) hzero
  simpa [P, evalSubstitution] using h

private theorem radialDerivative {K : Type*} [Field K] [Infinite K]
    {N : ℕ} {A : Set (Point K N)} {f : MvPolynomial (Fin (N + 1)) K}
    (hf : f ∈ coneIdeal A) {a : Coordinates K N} (ha : a ≠ 0)
    (hx : Projectivization.mk K a ha ∈ A) :
    ∑ i, eval a (pderiv i f) * a i = 0 := by
  let U (i : Fin (N + 1)) : MvPolynomial Unit K := MvPolynomial.X () * C (a i)
  let V (i : Fin (N + 1)) : MvPolynomial Unit K := C (a i)
  obtain ⟨G, hG, hdiag⟩ := dividedDifference f U V
  let Q : MvPolynomial Unit K := ∑ i, G i * C (a i)
  have hQ : (MvPolynomial.X () - 1) * Q = 0 := by
    apply MvPolynomial.funext
    intro w
    have h := hG w
    simp only [U, V, map_mul, eval_X, eval_C] at h
    have hva : eval a f = 0 := hf _ ⟨ha, hx⟩
    rw [evalScaleZero hf ha hx (w ()), hva, sub_self] at h
    simp only [Q, map_mul, map_sub, map_one, map_zero, map_sum, eval_X, eval_C]
    calc
      _ = ∑ i, eval w (G i) * (w () * a i - a i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := h.symm
  have hX : (MvPolynomial.X () - 1 : MvPolynomial Unit K) ≠ 0 := by
    intro h
    have hz := congrArg (eval (fun _ : Unit => (0 : K))) h
    simp at hz
  have hzero : Q = 0 := (mul_eq_zero.mp hQ).resolve_left hX
  have h := congrArg (eval (fun _ : Unit => (1 : K))) hzero
  have hd := hdiag (fun _ : Unit => (1 : K)) (by intro i; simp [U, V])
  simpa [Q, map_sum, hd, V] using h

-- Multiply the difference of two chart coordinates by the chart denominators.
private def chartDifference {R ι : Type*} [Ring R] (j : ι)
    (a b : ι → R) (i : ι) : R :=
  b j * a i - a j * b i

private theorem chartDifferenceOnLine {K ι : Type*} [Field K] (j : ι)
    {a b c : ι → K} {r s : K} (h : ∀ i, r * a i + s * b i = c i) (i : ι) :
    chartDifference j c b i = r * chartDifference j a b i := by
  unfold chartDifference
  rw [← h i, ← h j]
  ring

private theorem closedMinors {K : Type*} [Field K] {N : ℕ}
    {A B : Set (Point K N)} {p : Fin 3 → Point K N}
    (hp : secantIncidenceClosure A B p) (j i k : Fin (N + 1)) :
    chartDifference j (p 0).rep (p 1).rep k * chartDifference j (p 2).rep (p 1).rep i =
    chartDifference j (p 0).rep (p 1).rep i * chartDifference j (p 2).rep (p 1).rep k := by
  let T (n : Fin 3) (l : Fin (N + 1)) : MvPolynomial (Fin 3 × Fin (N + 1)) K :=
    MvPolynomial.X (n, l)
  let D := chartDifference j (T 0) (T 1)
  let E := chartDifference j (T 2) (T 1)
  have hd (v : Fin 3 × Fin (N + 1) → K) (l : Fin (N + 1)) :
      eval v (D l) = chartDifference j (Function.curry v 0) (Function.curry v 1) l := by
    simp [D, T, chartDifference, Function.curry]
  have he (v : Fin 3 × Fin (N + 1) → K) (l : Fin (N + 1)) :
      eval v (E l) = chartDifference j (Function.curry v 2) (Function.curry v 1) l := by
    simp [E, T, chartDifference, Function.curry]
  have h := closureEquation hp (D k * E i - D i * E k) (by
    intro v hv
    rcases hv with ⟨hv, ha, hb, hs⟩
    obtain ⟨_, r, s, hrs⟩ := (lineCoefficients (hv 0) (hv 1) (hv 2)).1 hs
    simp only [map_sub, map_mul, hd, he, chartDifferenceOnLine j hrs]
    ring)
  simpa only [map_sub, map_mul, hd, he, Function.curry_uncurry, sub_eq_zero] using h

private theorem offDiagonalSecant {K : Type*} [Field K] {N : ℕ}
    {A B : Set (Point K N)} {p : Fin 3 → Point K N}
    (hp : secantIncidenceClosure A B p) (hab : p 0 ≠ p 1)
    (j : Fin (N + 1)) (hj : (p 1).rep j ≠ 0) : OnSecant (p 0) (p 1) (p 2) := by
  let a := (p 0).rep
  let b := (p 1).rep
  let c := (p 2).rep
  obtain ⟨k, hk⟩ : ∃ k, chartDifference j a b k ≠ 0 := by
    by_contra! h
    have heq : Projectivization.mk K a (p 0).rep_nonzero =
        Projectivization.mk K b (p 1).rep_nonzero := by
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
      refine ⟨a j / b j, ?_⟩
      funext i
      change (a j / b j) * b i = a i
      apply mul_left_cancel₀ hj
      calc
        b j * ((a j / b j) * b i) = a j * b i := by
          rw [← mul_assoc, mul_div_cancel₀ _ hj]
        _ = b j * a i := (sub_eq_zero.mp (h i)).symm
    exact hab (by simpa only [a, b, Projectivization.mk_rep] using heq)
  let r := chartDifference j c b k / chartDifference j a b k
  let s := (c j - r * a j) / b j
  have hr : chartDifference j a b k * r = chartDifference j c b k :=
    mul_div_cancel₀ _ hk
  have hs : b j * s = c j - r * a j := mul_div_cancel₀ _ hj
  have hdiff (i : Fin (N + 1)) :
      chartDifference j c b i = r * chartDifference j a b i := by
    apply mul_left_cancel₀ hk
    calc
      _ = chartDifference j a b i * chartDifference j c b k := closedMinors hp j i k
      _ = _ := by rw [← hr]; ring
  have hcoords (i : Fin (N + 1)) : r * a i + s * b i = c i := by
    apply mul_left_cancel₀ hj
    calc
      b j * (r * a i + s * b i) = r * (b j * a i) + (b j * s) * b i := by ring
      _ = r * chartDifference j a b i + c j * b i := by
        rw [hs]
        unfold chartDifference
        ring
      _ = b j * c i := by
        rw [← hdiff i]
        unfold chartDifference
        ring
  have hl := (lineCoefficients (p 0).rep_nonzero (p 1).rep_nonzero (p 2).rep_nonzero).2
    ⟨by simpa only [Projectivization.mk_rep] using hab, r, s, hcoords⟩
  simpa only [Projectivization.mk_rep] using hl

private theorem diagonalTangent {K : Type*} [Field K] [Infinite K] {N : ℕ}
    {A B : Set (Point K N)} {p : Fin 3 → Point K N}
    (hp : secantIncidenceClosure A B p) (hBA : B ⊆ A) (hab : p 0 = p 1)
    (j : Fin (N + 1)) (hj : (p 1).rep j ≠ 0) :
    InEmbeddedTangent A (p 1) (p 2) := by
  intro f hf
  let T (n : Fin 3) (i : Fin (N + 1)) : MvPolynomial (Fin 3 × Fin (N + 1)) K :=
    MvPolynomial.X (n, i)
  -- This scalar makes both inputs equal to the chosen representative on the diagonal.
  let r : K := ((p 1).rep j)⁻¹
  let U (i : Fin (N + 1)) := C r * T 1 j * T 0 i
  let V (i : Fin (N + 1)) := C r * T 0 j * T 1 i
  let E := chartDifference j (T 2) (T 1)
  have hU (v : Fin 3 × Fin (N + 1) → K) (i : Fin (N + 1)) :
      eval v (U i) = r * Function.curry v 1 j * Function.curry v 0 i := by
    simp [U, T, Function.curry]
  have hV (v : Fin 3 × Fin (N + 1) → K) (i : Fin (N + 1)) :
      eval v (V i) = r * Function.curry v 0 j * Function.curry v 1 i := by
    simp [V, T, Function.curry]
  have hE (v : Fin 3 × Fin (N + 1) → K) (i : Fin (N + 1)) :
      eval v (E i) = chartDifference j (Function.curry v 2) (Function.curry v 1) i := by
    simp [E, T, chartDifference, Function.curry]
  obtain ⟨G, hG, hdiag⟩ := dividedDifference f U V
  have hz := closureEquation hp (∑ i, G i * E i) (by
    intro v hv
    rcases hv with ⟨hn, ha, hb, hs⟩
    obtain ⟨_, a, _, hrs⟩ := (lineCoefficients (hn 0) (hn 1) (hn 2)).1 hs
    have hdiv := hG v
    simp only [hU, hV] at hdiv
    rw [evalScaleZero hf (hn 0) ha, evalScaleZero hf (hn 1) (hBA hb), sub_self] at hdiv
    have hsum :
        ∑ i, eval v (G i) *
          chartDifference j (Function.curry v 0) (Function.curry v 1) i = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (inv_ne_zero hj)
      rw [Finset.mul_sum]
      calc
        _ = ∑ i, eval v (G i) *
              (r * Function.curry v 1 j * Function.curry v 0 i -
                r * Function.curry v 0 j * Function.curry v 1 i) := by
          apply Finset.sum_congr rfl
          intro i _
          unfold chartDifference
          ring
        _ = 0 := hdiv.symm
    simp only [map_sum, map_mul, hE, chartDifferenceOnLine j hrs]
    calc
      _ = a * ∑ i, eval v (G i) *
            chartDifference j (Function.curry v 0) (Function.curry v 1) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [hsum, mul_zero])
  let w : Fin 3 × Fin (N + 1) → K := Function.uncurry fun i => (p i).rep
  have hUdiag (i : Fin (N + 1)) : eval w (U i) = (p 1).rep i := by
    simp only [hU, w, Function.curry_uncurry, hab, r, inv_mul_cancel₀ hj, one_mul]
  have hVdiag (i : Fin (N + 1)) : eval w (V i) = (p 1).rep i := by
    simp only [hV, w, Function.curry_uncurry, hab, r, inv_mul_cancel₀ hj, one_mul]
  have hd (i : Fin (N + 1)) : eval w (G i) = eval (p 1).rep (pderiv i f) := by
    simpa only [hVdiag] using hdiag w (fun i => (hUdiag i).trans (hVdiag i).symm) i
  change eval w (∑ i, G i * E i) = 0 at hz
  simp only [map_sum, map_mul, hd, hE] at hz
  have hchart :
      ∑ i, eval (p 1).rep (pderiv i f) * chartDifference j (p 2).rep (p 1).rep i = 0 := by
    simpa only [w, Function.curry_uncurry] using hz
  -- The radial derivative removes the term introduced by using chart coordinates.
  have hrad := radialDerivative hf (p 1).rep_nonzero
    (by simpa only [Projectivization.mk_rep] using hBA hp.2.1)
  apply mul_left_cancel₀ hj
  rw [mul_zero]
  calc
    _ = (∑ i, eval (p 1).rep (pderiv i f) * chartDifference j (p 2).rep (p 1).rep i) +
          (p 2).rep j * ∑ i, eval (p 1).rep (pderiv i f) * (p 1).rep i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold chartDifference
      ring
    _ = 0 := by rw [hchart, hrad, mul_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_233856.main := by
  intro K _ _ N A B hBA _ _ _ z hz hno
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨j, hj⟩ : ∃ j, (p 1).rep j ≠ 0 := by
    by_contra! h
    exact (p 1).rep_nonzero (funext h)
  have hab : p 0 = p 1 := by
    by_contra h
    exact hno ⟨p 0, hp.1, p 1, hp.2.1, offDiagonalSecant hp h j hj⟩
  exact ⟨p 1, hp.2.1, diagonalTangent hp hBA hab j hj⟩
