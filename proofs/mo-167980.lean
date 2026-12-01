import OMAStatements.S_mo_167980

open OMA.S_mo_167980 MulOpposite

noncomputable section

private abbrev K := RatFunc ℚ
-- The diagonal acts on the off-diagonal field by evaluation on the left
-- and by rational scalar multiplication on the right.
private abbrev D := Polynomial K × ℚ

private def leftCoeff : D →+* K :=
  (Polynomial.evalRingHom 0).comp (RingHom.fst _ _)

private def rightCoeff : Dᵐᵒᵖ →+* K where
  toFun x := algebraMap ℚ K (unop x).2
  map_one' := map_one _
  map_zero' := map_zero _
  map_add' x y := map_add _ _ _
  map_mul' x y := by
    change algebraMap ℚ K ((unop y).2 * (unop x).2) = _
    rw [mul_comm, map_mul]

private noncomputable local instance : Module D K :=
  Module.compHom K leftCoeff

private noncomputable local instance : Module Dᵐᵒᵖ K :=
  Module.compHom K rightCoeff

private local instance : SMulCommClass D Dᵐᵒᵖ K where
  smul_comm x y z := by
    change leftCoeff x * (rightCoeff y * z) = rightCoeff y * (leftCoeff x * z)
    ring

private abbrev E := TrivSqZeroExt D K

private def mk (a : Polynomial K) (b : ℚ) (c : K) : E := ((a,b),c)
private def topLeft (x : E) := x.fst.1
private def bottomRight (x : E) := x.fst.2
private def offDiag (x : E) := x.snd
private def rad (c : K) := mk 0 0 c
private def bot (b : ℚ) := mk 0 b 0

@[local simp] private theorem mk_t (a b c) : topLeft (mk a b c) = a := rfl
@[local simp] private theorem mk_b (a b c) : bottomRight (mk a b c) = b := rfl
@[local simp] private theorem mk_o (a b c) : offDiag (mk a b c) = c := rfl
@[local simp] private theorem zero_t : topLeft (0 : E) = 0 := rfl
@[local simp] private theorem zero_b : bottomRight (0 : E) = 0 := rfl
@[local simp] private theorem zero_o : offDiag (0 : E) = 0 := rfl
@[local simp] private theorem add_t (x y : E) : topLeft (x+y) = topLeft x + topLeft y := rfl
@[local simp] private theorem add_b (x y : E) :
    bottomRight (x+y) = bottomRight x + bottomRight y := rfl
@[local simp] private theorem add_o (x y : E) : offDiag (x+y) = offDiag x + offDiag y := rfl
@[local simp] private theorem mul_t (x y : E) : topLeft (x*y) = topLeft x * topLeft y := rfl
@[local simp] private theorem mul_b (x y : E) :
    bottomRight (x*y) = bottomRight x * bottomRight y := rfl
@[local simp] private theorem mul_o (x y : E) :
    offDiag (x*y) = (topLeft x).eval 0 * offDiag y +
      algebraMap ℚ K (bottomRight y) * offDiag x := rfl

private theorem coords {x y : E} (ht : topLeft x = topLeft y)
    (hb : bottomRight x = bottomRight y) (ho : offDiag x = offDiag y) : x = y :=
  TrivSqZeroExt.ext (Prod.ext ht hb) ho

private theorem atom_generated {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    {J : Submodule R M} (hJ : IsAtom J) {x : M} (hx : x ∈ J) (hn : x ≠ 0) :
    Submodule.span R {x} = J := by
  have hne : Submodule.span R {x} ≠ ⊥ := by
    intro h
    exact hn (by simpa [h] using (Submodule.mem_span_singleton_self x (R := R)))
  exact (hJ.le_iff_eq hne).mp ((Submodule.span_singleton_le_iff_mem x J).mpr hx)

private theorem atom_of_generator {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    {x : M} (hn : x ≠ 0)
    (h : ∀ y ∈ Submodule.span R {x}, y ≠ 0 → x ∈ Submodule.span R {y}) :
    IsAtom (Submodule.span R {x}) := by
  refine isAtom_iff_le_of_ge.mpr ⟨?_, ?_⟩
  · intro he
    exact hn (by simpa [he] using (Submodule.mem_span_singleton_self x (R := R)))
  · intro B hB hle
    obtain ⟨y, hy, hny⟩ := (Submodule.ne_bot_iff B).mp hB
    exact (Submodule.span_singleton_le_iff_mem x B).mpr
      ((Submodule.span_singleton_le_iff_mem y B).mpr hy (h y (hle hy) hny))

private theorem no_X_inverse (a : Polynomial K) : Polynomial.X * a ≠ 1 := by
  intro h
  have hd : (Polynomial.X : Polynomial K) ∣ 1 := ⟨a, h.symm⟩
  simp [Polynomial.X_dvd_iff] at hd

private theorem left_top_zero {J : Submodule E E} (hJ : IsAtom J) {x : E} (hx : x ∈ J) :
    topLeft x = 0 := by
  by_contra hn
  let p := mk Polynomial.X 0 0
  have hy : p*x ∈ J := J.smul_mem p hx
  have hny : p*x ≠ 0 := by
    intro he
    exact (mul_ne_zero Polynomial.X_ne_zero hn) (by
      simpa [p] using congrArg topLeft he)
  have hx' : x ∈ Submodule.span E {p*x} := atom_generated hJ hy hny ▸ hx
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx'
  change r * (p*x) = x at hr
  have hh : topLeft r * Polynomial.X * topLeft x = 1 * topLeft x := by
    simpa [p, mul_assoc] using congrArg topLeft hr
  exact no_X_inverse (topLeft r) (by rw [mul_comm]; exact mul_right_cancel₀ hn hh)

private theorem right_top_zero {J : Submodule Eᵐᵒᵖ E} (hJ : IsAtom J)
    {x : E} (hx : x ∈ J) : topLeft x = 0 := by
  by_contra hn
  let p := mk Polynomial.X 0 0
  have hy : x*p ∈ J := J.smul_mem (op p) hx
  have hny : x*p ≠ 0 := by
    intro he
    exact (mul_ne_zero hn Polynomial.X_ne_zero) (by
      simpa [p] using congrArg topLeft he)
  have hx' : x ∈ Submodule.span Eᵐᵒᵖ {x*p} := atom_generated hJ hy hny ▸ hx
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx'
  change (x*p) * unop r = x at hr
  have hh : topLeft x * (Polynomial.X * topLeft (unop r)) = topLeft x * 1 := by
    simpa [p, mul_assoc] using congrArg topLeft hr
  exact no_X_inverse _ (mul_left_cancel₀ hn hh)

private theorem mem_left_axis (x : E) :
    x ∈ Submodule.span E {rad 1} ↔ topLeft x = 0 ∧ bottomRight x = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, he⟩
    change r * rad 1 = x at he
    constructor
    · simpa [rad] using (congrArg topLeft he).symm
    · simpa [rad] using (congrArg bottomRight he).symm
  · rintro ⟨ht,hb⟩
    refine ⟨mk (Polynomial.C (offDiag x)) 0 0, ?_⟩
    change mk (Polynomial.C (offDiag x)) 0 0 * rad 1 = x
    apply coords <;> simp [rad, ht, hb]

private theorem left_axis_atom : IsAtom (Submodule.span E {rad 1}) := by
  apply atom_of_generator (by intro h; simpa [rad] using congrArg offDiag h)
  intro y hy hny
  obtain ⟨ht,hb⟩ := (mem_left_axis y).mp hy
  have hz : offDiag y ≠ 0 := fun hz => hny (coords ht hb hz)
  refine Submodule.mem_span_singleton.mpr ⟨mk (Polynomial.C (offDiag y)⁻¹) 0 0, ?_⟩
  change mk (Polynomial.C (offDiag y)⁻¹) 0 0 * y = rad 1
  apply coords <;> simp [rad, ht, hb, hz]

private theorem left_socle : leftSocle E = Submodule.span E {rad 1} := by
  apply le_antisymm
  · apply sSup_le
    intro J hJ
    change IsAtom J at hJ
    intro x hx
    refine (mem_left_axis x).mpr ⟨left_top_zero hJ hx, ?_⟩
    by_contra hb
    have hy : rad 1 * x ∈ J := J.smul_mem (rad 1) hx
    have hny : rad 1 * x ≠ 0 := by
      intro he
      have := congrArg offDiag he
      simp [rad] at this
      exact hb this
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (atom_generated hJ hy hny ▸ hx)
    change r * (rad 1 * x) = x at hr
    exact hb (by simpa [rad] using (congrArg bottomRight hr).symm)
  · exact le_sSup left_axis_atom

private theorem rad_right_atom {c : K} (hc : c ≠ 0) :
    IsAtom (Submodule.span Eᵐᵒᵖ {rad c}) := by
  apply atom_of_generator (by intro he; exact hc (congrArg offDiag he))
  intro y hy hny
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  change rad c ∈ Submodule.span Eᵐᵒᵖ {rad c * unop r}
  have hr : bottomRight (unop r) ≠ 0 := by
    intro hz
    apply hny
    change rad c * unop r = 0
    apply coords <;> simp [rad, hz]
  refine Submodule.mem_span_singleton.mpr ⟨op (bot (bottomRight (unop r))⁻¹), ?_⟩
  change (rad c * unop r) * bot (bottomRight (unop r))⁻¹ = rad c
  have hinv : ((bottomRight (unop r) : ℚ) : K)⁻¹ *
      ((bottomRight (unop r) : ℚ) : K) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast hr)
  apply coords <;> simp [rad, bot, ← mul_assoc, hinv]

private theorem bot_right_atom :
    IsAtom (Submodule.span Eᵐᵒᵖ {bot 1}) := by
  apply atom_of_generator (by intro he; simpa [bot] using congrArg bottomRight he)
  intro y hy hny
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  change bot 1 ∈ Submodule.span Eᵐᵒᵖ {bot 1 * unop r}
  have hr : bottomRight (unop r) ≠ 0 := by
    intro hz
    apply hny
    change bot 1 * unop r = 0
    apply coords <;> simp [bot, hz]
  refine Submodule.mem_span_singleton.mpr ⟨op (bot (bottomRight (unop r))⁻¹), ?_⟩
  change (bot 1 * unop r) * bot (bottomRight (unop r))⁻¹ = bot 1
  apply coords <;> simp [bot, hr]

private theorem right_socle (x : E) : x ∈ rightSocle E ↔ topLeft x = 0 := by
  constructor
  · let B : Submodule Eᵐᵒᵖ E :=
      { carrier := {x | topLeft x = 0}
        zero_mem' := rfl
        add_mem' := by intro x y hx hy; change topLeft (x+y) = 0; rw [add_t, hx, hy, add_zero]
        smul_mem' := by
          intro r x hx
          change topLeft (x * unop r) = 0
          rw [mul_t, hx, zero_mul] }
    have hle : rightSocle E ≤ B := sSup_le fun J hJ _ hx => right_top_zero hJ hx
    exact fun hx => hle hx
  · intro hx
    have hrad : rad (offDiag x) ∈ rightSocle E := by
      by_cases hz : offDiag x = 0
      · rw [hz, show rad 0 = 0 from rfl]
        exact Submodule.zero_mem _
      · have hle : Submodule.span Eᵐᵒᵖ {rad (offDiag x)} ≤ rightSocle E :=
          le_sSup (rad_right_atom hz)
        exact hle (Submodule.mem_span_singleton_self _)
    have hbot : bot (bottomRight x) ∈ rightSocle E := by
      have hle : Submodule.span Eᵐᵒᵖ {bot 1} ≤ rightSocle E := le_sSup bot_right_atom
      apply hle
      exact Submodule.mem_span_singleton.mpr ⟨op (bot (bottomRight x)), by
        change bot 1 * bot (bottomRight x) = bot (bottomRight x)
        apply coords <;> simp [bot]⟩
    have hs := (rightSocle E).add_mem hrad hbot
    exact (show rad (offDiag x) + bot (bottomRight x) = x by
      apply coords <;> simp [rad, bot, hx]) ▸ hs

private theorem mem_right_as_left (x : E) :
    x ∈ Submodule.span E {bot 1} ↔ topLeft x = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, he⟩
    change r * bot 1 = x at he
    simpa [bot] using (congrArg topLeft he).symm
  · intro hx
    refine ⟨x, ?_⟩
    change x * bot 1 = x
    apply coords <;> simp [bot, hx]

-- Finite right generation would force the rational function field to be
-- finite-dimensional over the rationals.
private theorem not_fg_right (N : Submodule Eᵐᵒᵖ E)
    (ht : ∀ x ∈ N, topLeft x = 0) (hr : ∀ c, rad c ∈ N) : ¬ N.FG := by
  rintro ⟨s, hs⟩
  classical
  let V := Submodule.span ℚ ((s.image offDiag : Finset K) : Set K)
  let B : Submodule Eᵐᵒᵖ E :=
    { carrier := {x | topLeft x = 0 ∧ offDiag x ∈ V}
      zero_mem' := ⟨rfl, V.zero_mem⟩
      add_mem' := by
        rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
        exact ⟨by simp [hx,hy], by simpa using V.add_mem hx' hy'⟩
      smul_mem' := by
        rintro r x ⟨hx,hx'⟩
        change topLeft (x * unop r) = 0 ∧ offDiag (x * unop r) ∈ V
        refine ⟨by simp [hx], ?_⟩
        simpa [hx, Algebra.smul_def] using V.smul_mem (bottomRight (unop r)) hx' }
  have hle : N ≤ B := by
    rw [← hs, Submodule.span_le]
    intro x hx
    refine ⟨ht x ?_, Submodule.subset_span ?_⟩
    · rw [← hs]
      exact Submodule.subset_span hx
    · exact Finset.mem_image_of_mem _ hx
  have htop : V = ⊤ := eq_top_iff.mpr fun c _ => (hle (hr c)).2
  have hfg : V.FG := ⟨s.image offDiag, rfl⟩
  rw [htop, ← Module.finite_def] at hfg
  let _ : Module.Finite ℚ K := hfg
  obtain ⟨halg⟩ := Algebra.IsAlgebraic.of_finite ℚ K
  let canonical : Algebra ℚ K := DivisionRing.toRatAlgebra
  let polynomial : Algebra ℚ K := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  have he : canonical = polynomial := Subsingleton.elim _ _
  have hx : @IsAlgebraic ℚ K _ _ canonical RatFunc.X := halg RatFunc.X
  have hx' : @IsAlgebraic ℚ K _ _ polynomial RatFunc.X :=
    Eq.mp (congrArg (fun A : Algebra ℚ K => @IsAlgebraic ℚ K _ _ A RatFunc.X) he) hx
  exact (RatFunc.transcendental_X (K := ℚ)) hx'

theorem OMA.solution : type_of% @OMA.S_mo_167980.main := by
  constructor
  · refine ⟨E, inferInstance, ?_, ?_⟩
    · rw [left_socle]
      exact ⟨⟨rad 1, rfl⟩⟩
    · rintro ⟨N, hfg, hN⟩
      have hm (x : E) : x ∈ N ↔ x ∈ Submodule.span E {rad 1} := by
        change x ∈ (N : Set E) ↔ x ∈ _
        rw [hN, left_socle]
        rfl
      exact not_fg_right N (fun x hx => ((mem_left_axis x).mp ((hm x).mp hx)).1)
        (fun c => (hm _).mpr ((mem_left_axis _).mpr ⟨rfl, rfl⟩)) hfg
  · refine ⟨E, inferInstance, ⟨Submodule.span E {bot 1}, ⟨⟨bot 1, rfl⟩⟩, ?_⟩, ?_⟩
    · ext x
      exact (mem_right_as_left x).trans (right_socle x).symm
    · exact not_fg_right _ (fun x => (right_socle x).mp)
        (fun c => (right_socle _).mpr rfl)
