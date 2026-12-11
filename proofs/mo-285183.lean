import OMAStatements.S_mo_285183

namespace OMA.P_mo_285183

open OMA.S_mo_285183

/-! ### General FreeAddAction helpers -/

private lemma freeAddAction_graph_injective {G X : Type} [AddGroup G] {act : G → X → X}
    (hAct : FreeAddAction G X act) :
    Function.Injective (actionGraph act) := by
  intro ⟨g₁, x₁⟩ ⟨g₂, x₂⟩ hEq
  simp only [actionGraph, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, hA⟩
  have h0 : act (-g₂ + g₁) x₁ = x₁ := by
    rw [hAct.2.1, hA, ← hAct.2.1, neg_add_cancel, hAct.1]
  have hg : -g₂ + g₁ = 0 := hAct.2.2 _ x₁ h0
  have hgEq : g₁ = g₂ := by
    have := congrArg (g₂ + ·) hg
    simpa [← add_assoc] using this
  exact Prod.ext hgEq rfl

private lemma orbitRel_iff_actionGraph {G X : Type} (act : G → X → X) (x y : X) :
    OrbitRel act x y ↔ ∃ p : G × X, actionGraph act p = (x, y) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(g, x), Prod.ext rfl hg⟩
  · rintro ⟨⟨g, x'⟩, hp⟩
    simp only [actionGraph, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, hg⟩
    exact ⟨g, hg⟩

private lemma freeAddAction_fiber_bijective {G X : Type} [AddGroup G] {act : G → X → X}
    (hAct : FreeAddAction G X act) (x : X) :
    Function.Bijective (fun g : G => (⟨act g x, ⟨g, rfl⟩⟩ : { y : X // OrbitRel act x y })) := by
  constructor
  · intro g₁ g₂ hEq
    have hval : act g₁ x = act g₂ x := congrArg Subtype.val hEq
    have hG := freeAddAction_graph_injective hAct
      (show actionGraph act (g₁, x) = actionGraph act (g₂, x) from Prod.ext rfl hval)
    exact congrArg Prod.fst hG
  · rintro ⟨y, g, rfl⟩
    exact ⟨g, rfl⟩

private lemma diagNotQC_int {X : Type} (x0 : X) : DiagonalNotQuasiCompact ℤ X := by
  intro s
  let N : ℤ := ((s.sup (fun n => n.natAbs) + 1 : ℕ) : ℤ)
  refine ⟨(N, x0), ?_⟩
  intro hmem
  have hle : N.natAbs ≤ s.sup (fun n => n.natAbs) :=
    Finset.le_sup (f := fun n : ℤ => n.natAbs) hmem
  have hN : N.natAbs = s.sup (fun n => n.natAbs) + 1 := Int.natAbs_natCast _
  omega

private lemma diagNotQC_intProd {X : Type} (x0 : X) : DiagonalNotQuasiCompact (ℤ × ℤ) X := by
  intro s
  let N : ℤ := ((s.sup (fun v => v.1.natAbs) + 1 : ℕ) : ℤ)
  refine ⟨((N, 0), x0), ?_⟩
  intro hmem
  have hle : (N, (0 : ℤ)).1.natAbs ≤ s.sup (fun v : ℤ × ℤ => v.1.natAbs) :=
    Finset.le_sup (f := fun v : ℤ × ℤ => v.1.natAbs) hmem
  have hN : (N, (0 : ℤ)).1.natAbs = s.sup (fun v : ℤ × ℤ => v.1.natAbs) + 1 :=
    Int.natAbs_natCast _
  omega

/-! ### Part 1: Motivating example A^1_C / Z -/

private lemma freeAddAction_affTranslate : FreeAddAction ℤ ℂ affTranslate := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    simp [affTranslate]
  · intro g h z
    simp only [affTranslate, Int.cast_add]
    ring
  · intro g z h
    have hgC : (g : ℂ) = 0 := by
      have : z + (g : ℂ) = z + 0 := by simpa [affTranslate] using h
      exact add_left_cancel this
    exact Int.cast_eq_zero.mp hgC

/-! ### Irrationality of sqrt 2 and sqrt 3 via elementary descent -/

private lemma mod_two_zero_of_sq_mod_two {n : ℕ} (h : (n * n) % 2 = 0) : n % 2 = 0 := by
  have h2 : (n % 2) * (n % 2) % 2 = 0 := by
    rw [← Nat.mul_mod, h]
  have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · exact h0
  · rw [h1] at h2
    omega

private lemma mod_three_zero_of_sq_mod_three {n : ℕ} (h : (n * n) % 3 = 0) : n % 3 = 0 := by
  have h3 : (n % 3) * (n % 3) % 3 = 0 := by
    rw [← Nat.mul_mod, h]
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact h0
  · rw [h1] at h3
    omega
  · rw [h2] at h3
    omega

private lemma no_sq_eq_two_or_three_mul_sq {p : ℕ} (hp : p = 2 ∨ p = 3) :
    ∀ (a b : ℕ), a * a = p * (b * b) → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hab
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        rcases hp with rfl | rfl <;> nlinarith
      exact ⟨rfl, hb0⟩
    · exfalso
      rcases hp with rfl | rfl
      · have haMod : a % 2 = 0 := mod_two_zero_of_sq_mod_two (by omega)
        let a' := a / 2
        have haEq : a = 2 * a' := by omega
        have hbSq : b * b = 2 * (a' * a') := by nlinarith
        have hbMod : b % 2 = 0 := mod_two_zero_of_sq_mod_two (by omega)
        let b' := b / 2
        have hbEq : b = 2 * b' := by omega
        have hstep : a' * a' = 2 * (b' * b') := by nlinarith
        have hlt : a' < a := by omega
        have ha'0 := (ih a' hlt b' hstep).1
        omega
      · have haMod : a % 3 = 0 := mod_three_zero_of_sq_mod_three (by omega)
        let a' := a / 3
        have haEq : a = 3 * a' := by omega
        have hbSq : b * b = 3 * (a' * a') := by nlinarith
        have hbMod : b % 3 = 0 := mod_three_zero_of_sq_mod_three (by omega)
        let b' := b / 3
        have hbEq : b = 3 * b' := by omega
        have hstep : a' * a' = 3 * (b' * b') := by nlinarith
        have hlt : a' < a := by omega
        have ha'0 := (ih a' hlt b' hstep).1
        omega

private lemma int_mul_sqrt_eq_int_zero {p : ℕ} (hp : p = 2 ∨ p = 3) {n m : ℤ}
    (h : (n : ℝ) * Real.sqrt (p : ℝ) = (m : ℝ)) : n = 0 := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hsqR : ((m : ℝ) * (m : ℝ)) = (p : ℝ) * ((n : ℝ) * (n : ℝ)) := by
    have hs : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp0
    calc (m : ℝ) * (m : ℝ)
        = ((n : ℝ) * Real.sqrt (p : ℝ)) * ((n : ℝ) * Real.sqrt (p : ℝ)) := by rw [h]
      _ = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * ((n : ℝ) * (n : ℝ)) := by ring
      _ = (p : ℝ) * ((n : ℝ) * (n : ℝ)) := by rw [hs]
  have hsqZ : m * m = (p : ℤ) * (n * n) := by
    exact_mod_cast hsqR
  have hsqN : m.natAbs * m.natAbs = p * (n.natAbs * n.natAbs) := by
    zify
    rw [abs_mul_abs_self, abs_mul_abs_self]
    exact hsqZ
  have hn0 : n.natAbs = 0 := (no_sq_eq_two_or_three_mul_sq hp m.natAbs n.natAbs hsqN).2
  exact Int.natAbs_eq_zero.mp hn0

/-! ### Elliptic curve arithmetic helpers -/

private lemma ellAdd_mk (z w : ℂ) : ellAdd (ellMk z) (ellMk w) = ellMk (z + w) := rfl

private lemma ellMk_eq_iff (z w : ℂ) : ellMk z = ellMk w ↔ GaussianLattice (z - w) :=
  Quotient.eq (r := ellSetoid)

private lemma ellAdd_zero (x : EllCurve) : ellAdd x ellZero = x := by
  refine Quotient.inductionOn x ?_
  intro z
  change ellMk (z + 0) = ellMk z
  rw [add_zero]

private lemma zero_ellAdd (x : EllCurve) : ellAdd ellZero x = x := by
  refine Quotient.inductionOn x ?_
  intro z
  change ellMk (0 + z) = ellMk z
  rw [zero_add]

private lemma ellAdd_assoc (x y z : EllCurve) :
    ellAdd (ellAdd x y) z = ellAdd x (ellAdd y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  change ellMk (a + b + c) = ellMk (a + (b + c))
  rw [add_assoc]

private lemma ellAdd_comm (x y : EllCurve) : ellAdd x y = ellAdd y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  change ellMk (a + b) = ellMk (b + a)
  rw [add_comm]

private lemma ellAdd_left_cancel {x y z : EllCurve} (h : ellAdd x y = ellAdd x z) : y = z := by
  revert h
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c h
  have hG : GaussianLattice ((a + b) - (a + c)) := (ellMk_eq_iff _ _).mp h
  have hsub : (a + b) - (a + c) = b - c := by ring
  rw [hsub] at hG
  exact (ellMk_eq_iff b c).mpr hG

private lemma ellAdd_right_cancel {x y z : EllCurve} (h : ellAdd x z = ellAdd y z) : x = y := by
  rw [ellAdd_comm x z, ellAdd_comm y z] at h
  exact ellAdd_left_cancel h

private lemma ellNsmul_mk (n : ℕ) (z : ℂ) : ellNsmul n (ellMk z) = ellMk ((n : ℂ) * z) := by
  induction n with
  | zero =>
    simp [ellNsmul, ellZero]
  | succ n ih =>
    rw [ellNsmul, ih, ellAdd_mk, Nat.cast_succ, add_mul, one_mul]

/-! ### Part 2a: 2-torsion distinction from A^1 and G_m -/

private lemma half_not_int : ∀ m : ℤ, (1 / 2 : ℝ) ≠ (m : ℝ) := by
  intro m h
  have h2 : (1 : ℝ) = (2 * m : ℤ) := by
    push_cast
    linarith
  have hZ : (1 : ℤ) = 2 * m := by exact_mod_cast h2
  omega

private lemma neg_half_not_int : ∀ m : ℤ, (-1 / 2 : ℝ) ≠ (m : ℝ) := by
  intro m h
  have h2 : (-1 : ℝ) = (2 * m : ℤ) := by
    push_cast
    linarith
  have hZ : (-1 : ℤ) = 2 * m := by exact_mod_cast h2
  omega

private lemma ell_four_two_torsion :
    ∃ t : Fin 4 → EllCurve, Function.Injective t ∧ ∀ i, ellNsmul 2 (t i) = ellZero := by
  let t : Fin 4 → EllCurve := fun i =>
    match i with
    | ⟨0, _⟩ => ellMk 0
    | ⟨1, _⟩ => ellMk ((1 / 2 : ℝ) : ℂ)
    | ⟨2, _⟩ => ellMk (((1 / 2 : ℝ) : ℂ) * Complex.I)
    | ⟨3, _⟩ => ellMk (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)
  refine ⟨t, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;>
    rcases hj4 with rfl | rfl | rfl | rfl <;>
    first | rfl | (
      exfalso
      have hG := (ellMk_eq_iff _ _).mp hij
      rcases hG with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      simp at hm hn
      first
      | exact half_not_int m (by linarith)
      | exact neg_half_not_int m (by linarith)
      | exact half_not_int n (by linarith)
      | exact neg_half_not_int n (by linarith))
  · intro ⟨i, hi⟩
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · rw [ellNsmul_mk, ellZero, ellMk_eq_iff]
      exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    · rw [ellNsmul_mk, ellZero, ellMk_eq_iff]
      exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩
    · rw [ellNsmul_mk, ellZero, ellMk_eq_iff]
      exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
    · rw [ellNsmul_mk, ellZero, ellMk_eq_iff]
      exact ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩

/-! ### Part 2b & 2c: Free Z-action and (Z x Z)-action on E -/

private lemma freeAddAction_ellSqrt2 : FreeAddAction ℤ EllCurve ellSqrt2Action := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [ellSqrt2Action, Int.cast_zero, zero_mul]
    exact ellAdd_zero x
  · intro g h x
    simp only [ellSqrt2Action]
    rw [ellAdd_assoc, ellAdd_mk]
    congr 2
    push_cast
    ring
  · intro n x h
    have h0 : ellAdd x (ellMk ((n : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))) = ellAdd x ellZero := by
      rw [ellAdd_zero]
      exact h
    have hmk : ellMk ((n : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) = ellZero := ellAdd_left_cancel h0
    have hG := (ellMk_eq_iff _ _).mp hmk
    rcases hG.1 with ⟨m, hm⟩
    simp only [sub_zero, Complex.mul_re, Complex.intCast_re, Complex.ofReal_re,
      Complex.intCast_im, Complex.ofReal_im, mul_zero] at hm
    have hEq : (n : ℝ) * Real.sqrt ((2 : ℕ) : ℝ) = (m : ℝ) := by
      simpa using hm
    exact int_mul_sqrt_eq_int_zero (Or.inl rfl) hEq

private lemma freeAddAction_ellZ2 : FreeAddAction (ℤ × ℤ) EllCurve ellZ2Action := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [ellZ2Action, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul, add_zero]
    exact ellAdd_zero x
  · intro g h x
    simp only [ellZ2Action, Prod.fst_add, Prod.snd_add]
    rw [ellAdd_assoc, ellAdd_mk]
    congr 2
    push_cast
    ring
  · intro v x h
    have h0 : ellAdd x (ellMk ((v.1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) +
        (v.2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I)) = ellAdd x ellZero := by
      rw [ellAdd_zero]
      exact h
    have hmk := ellAdd_left_cancel h0
    have hG := (ellMk_eq_iff _ _).mp hmk
    rcases hG with ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩
    have hv1 : v.1 = 0 := by
      have hre : (v.1 : ℝ) * Real.sqrt ((2 : ℕ) : ℝ) = (m1 : ℝ) := by
        simpa [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using hm1
      exact int_mul_sqrt_eq_int_zero (Or.inl rfl) hre
    have hv2 : v.2 = 0 := by
      have him : (v.2 : ℝ) * Real.sqrt ((3 : ℕ) : ℝ) = (m2 : ℝ) := by
        simpa [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im] using hm2
      exact int_mul_sqrt_eq_int_zero (Or.inr rfl) him
    exact Prod.ext hv1 hv2

/-! ### Part 3a: Every Mobius transformation in GL_2(C) has a fixed point on P^1(C) -/

private lemma exists_complex_sq (w : ℂ) : ∃ s : ℂ, s * s = w := by
  let r : ℝ := Real.sqrt (w.re * w.re + w.im * w.im)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r * r = w.re * w.re + w.im * w.im :=
    Real.mul_self_sqrt (by nlinarith)
  have hre_le : w.re ≤ r := by nlinarith
  have hneg_re_le : -w.re ≤ r := by nlinarith
  have hp_nonneg : 0 ≤ (r + w.re) / 2 := by linarith
  have hm_nonneg : 0 ≤ (r - w.re) / 2 := by linarith
  let u : ℝ := Real.sqrt ((r + w.re) / 2)
  let v0 : ℝ := Real.sqrt ((r - w.re) / 2)
  let v : ℝ := if 0 ≤ w.im then v0 else -v0
  have hu_sq : u * u = (r + w.re) / 2 := Real.mul_self_sqrt hp_nonneg
  have hv0_sq : v0 * v0 = (r - w.re) / 2 := Real.mul_self_sqrt hm_nonneg
  have hv_sq : v * v = (r - w.re) / 2 := by
    by_cases h : 0 ≤ w.im <;> simp only [v, h, ↓reduceIte, neg_mul_neg, hv0_sq]
  have huv_sq : (2 * u * v) * (2 * u * v) = w.im * w.im := by
    have h1 : (2 * u * v) * (2 * u * v) = 4 * (u * u) * (v * v) := by ring
    rw [h1, hu_sq, hv_sq]
    nlinarith
  have huv_eq : 2 * u * v = w.im := by
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hv00 : 0 ≤ v0 := Real.sqrt_nonneg _
    by_cases him : 0 ≤ w.im
    · have hv_nonneg : 0 ≤ v := by simp [v, him, hv00]
      have hprod : 0 ≤ 2 * u * v := by nlinarith
      nlinarith
    · have hv_nonpos : v ≤ 0 := by simp [v, him]; linarith
      have hprod : 2 * u * v ≤ 0 := by nlinarith
      nlinarith
  refine ⟨⟨u, v⟩, ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re]
    linarith
  · simp only [Complex.mul_im]
    linarith

private lemma gl2_fixed_point (M : GL2C) :
    ∃ p : ℂ × ℂ, (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ P1Eq p (mobiusVec M p) := by
  by_cases hb : M.b = 0
  · have hd0 : M.d ≠ 0 := by
      intro hd
      apply M.det_ne_zero
      rw [hb, hd]
      ring
    refine ⟨(0, 1), Or.inr one_ne_zero, M.d, hd0, ?_, ?_⟩
    · simp [mobiusVec, hb]
    · simp [mobiusVec]
  · rcases exists_complex_sq ((M.a - M.d) * (M.a - M.d) + 4 * M.b * M.c) with ⟨s, hs⟩
    let lam : ℂ := (M.a + M.d + s) / 2
    have hchar : (M.a - lam) * (M.d - lam) = M.b * M.c := by
      have h2 : 2 * lam = M.a + M.d + s := by dsimp [lam]; ring
      have h4 : 4 * ((M.a - lam) * (M.d - lam) - M.b * M.c) =
          ((M.a - M.d) * (M.a - M.d) + 4 * M.b * M.c) - s * s := by
        calc 4 * ((M.a - lam) * (M.d - lam) - M.b * M.c)
            = (2 * M.a - 2 * lam) * (2 * M.d - 2 * lam) - 4 * M.b * M.c := by ring
          _ = (2 * M.a - (M.a + M.d + s)) * (2 * M.d - (M.a + M.d + s)) - 4 * M.b * M.c := by
              rw [h2]
          _ = -(((M.a - M.d) * (M.a - M.d) + 4 * M.b * M.c) - s * s) := by ring
          _ = ((M.a - M.d) * (M.a - M.d) + 4 * M.b * M.c) - s * s := by rw [hs]; ring
      rw [hs, sub_self] at h4
      have hne4 : (4 : ℂ) ≠ 0 := by norm_num
      exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hne4)
    have hlam0 : lam ≠ 0 := by
      intro h0
      rw [h0, sub_zero, sub_zero] at hchar
      exact M.det_ne_zero (sub_eq_zero.mpr hchar)
    refine ⟨(M.b, lam - M.a), Or.inl hb, lam, hlam0, ?_, ?_⟩
    · change M.a * M.b + M.b * (lam - M.a) = lam * M.b
      ring
    · change M.c * M.b + M.d * (lam - M.a) = lam * (lam - M.a)
      have hcb : M.c * M.b = (M.a - lam) * (M.d - lam) := by
        rw [mul_comm, hchar]
      rw [hcb]
      ring

/-! ### Part 3b: Sharp 3-point rigidity on P^1(C) -/

private lemma det_ne_zero_of_not_p1Eq {p q : ℂ × ℂ}
    (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) (hq : q.1 ≠ 0 ∨ q.2 ≠ 0) (hne : ¬ P1Eq p q) :
    p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  intro hdet
  have hcross : p.1 * q.2 = p.2 * q.1 := sub_eq_zero.mp hdet
  apply hne
  rcases hp with hp1 | hp2
  · have hq1 : q.1 ≠ 0 := by
      intro hq10
      rw [hq10, mul_zero] at hcross
      have hq20 : q.2 = 0 := (mul_eq_zero.mp hcross).resolve_left hp1
      rcases hq with h | h
      · exact h hq10
      · exact h hq20
    refine ⟨q.1 / p.1, div_ne_zero hq1 hp1, ?_, ?_⟩
    · field_simp [hp1]
    · field_simp [hp1]
      calc q.2 * p.1 = p.1 * q.2 := mul_comm _ _
        _ = p.2 * q.1 := hcross
        _ = q.1 * p.2 := mul_comm _ _
  · have hq2 : q.2 ≠ 0 := by
      intro hq20
      rw [hq20, mul_zero] at hcross
      have hq10 : q.1 = 0 := (mul_eq_zero.mp hcross.symm).resolve_left hp2
      rcases hq with h | h
      · exact h hq10
      · exact h hq20
    refine ⟨q.2 / p.2, div_ne_zero hq2 hp2, ?_, ?_⟩
    · field_simp [hp2]
      calc q.1 * p.2 = p.2 * q.1 := mul_comm _ _
        _ = p.1 * q.2 := hcross.symm
        _ = q.2 * p.1 := mul_comm _ _
    · field_simp [hp2]

private lemma cramer_expand_fst (p₁ p₂ p : ℂ × ℂ) (hD : p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0) :
    p.1 = ((p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₁.1 +
      ((p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₂.1 := by
  have hmul :
      (((p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₁.1 +
        ((p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₂.1) *
        (p₁.1 * p₂.2 - p₁.2 * p₂.1) = p.1 * (p₁.1 * p₂.2 - p₁.2 * p₂.1) := by
    have h1 : (p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1) *
        (p₁.1 * p₂.2 - p₁.2 * p₂.1) = p.1 * p₂.2 - p.2 * p₂.1 := div_mul_cancel₀ _ hD
    have h2 : (p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1) *
        (p₁.1 * p₂.2 - p₁.2 * p₂.1) = p₁.1 * p.2 - p₁.2 * p.1 := div_mul_cancel₀ _ hD
    calc
      (((p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₁.1 +
        ((p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₂.1) *
        (p₁.1 * p₂.2 - p₁.2 * p₂.1)
          = ((p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1) *
              (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₁.1 +
            ((p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1) *
              (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₂.1 := by ring
      _ = (p.1 * p₂.2 - p.2 * p₂.1) * p₁.1 + (p₁.1 * p.2 - p₁.2 * p.1) * p₂.1 := by rw [h1, h2]
      _ = p.1 * (p₁.1 * p₂.2 - p₁.2 * p₂.1) := by ring
  exact (mul_right_cancel₀ hD hmul).symm

private lemma cramer_expand_snd (p₁ p₂ p : ℂ × ℂ) (hD : p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0) :
    p.2 = ((p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₁.2 +
      ((p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₂.2 := by
  have hmul :
      (((p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₁.2 +
        ((p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₂.2) *
        (p₁.1 * p₂.2 - p₁.2 * p₂.1) = p.2 * (p₁.1 * p₂.2 - p₁.2 * p₂.1) := by
    have h1 : (p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1) *
        (p₁.1 * p₂.2 - p₁.2 * p₂.1) = p.1 * p₂.2 - p.2 * p₂.1 := div_mul_cancel₀ _ hD
    have h2 : (p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1) *
        (p₁.1 * p₂.2 - p₁.2 * p₂.1) = p₁.1 * p.2 - p₁.2 * p.1 := div_mul_cancel₀ _ hD
    calc
      (((p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₁.2 +
        ((p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₂.2) *
        (p₁.1 * p₂.2 - p₁.2 * p₂.1)
          = ((p.1 * p₂.2 - p.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1) *
              (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₁.2 +
            ((p₁.1 * p.2 - p₁.2 * p.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1) *
              (p₁.1 * p₂.2 - p₁.2 * p₂.1)) * p₂.2 := by ring
      _ = (p.1 * p₂.2 - p.2 * p₂.1) * p₁.2 + (p₁.1 * p.2 - p₁.2 * p.1) * p₂.2 := by rw [h1, h2]
      _ = p.2 * (p₁.1 * p₂.2 - p₁.2 * p₂.1) := by ring
  exact (mul_right_cancel₀ hD hmul).symm

private lemma gl2_three_point_rigidity (M : GL2C) (p₁ p₂ p₃ : ℂ × ℂ)
    (hp₁ : p₁.1 ≠ 0 ∨ p₁.2 ≠ 0) (hp₂ : p₂.1 ≠ 0 ∨ p₂.2 ≠ 0) (hp₃ : p₃.1 ≠ 0 ∨ p₃.2 ≠ 0)
    (h12 : ¬ P1Eq p₁ p₂) (h13 : ¬ P1Eq p₁ p₃) (h23 : ¬ P1Eq p₂ p₃)
    (hM1 : P1Eq p₁ (mobiusVec M p₁)) (hM2 : P1Eq p₂ (mobiusVec M p₂))
    (hM3 : P1Eq p₃ (mobiusVec M p₃)) :
    ∀ p : ℂ × ℂ, (p.1 ≠ 0 ∨ p.2 ≠ 0) → P1Eq p (mobiusVec M p) := by
  rcases hM1 with ⟨lam₁, hlam₁, h1a, h1b⟩
  rcases hM2 with ⟨lam₂, _, h2a, h2b⟩
  rcases hM3 with ⟨lam₃, _, h3a, h3b⟩
  have hdet12 : p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0 := det_ne_zero_of_not_p1Eq hp₁ hp₂ h12
  have hdet32 : p₃.1 * p₂.2 - p₃.2 * p₂.1 ≠ 0 :=
    det_ne_zero_of_not_p1Eq hp₃ hp₂ (fun ⟨c, hc, ha, hb⟩ =>
      h23 ⟨c⁻¹, inv_ne_zero hc, by rw [ha, ← mul_assoc, inv_mul_cancel₀ hc, one_mul],
        by rw [hb, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]⟩)
  have hdet13 : p₁.1 * p₃.2 - p₁.2 * p₃.1 ≠ 0 := det_ne_zero_of_not_p1Eq hp₁ hp₃ h13
  let D := p₁.1 * p₂.2 - p₁.2 * p₂.1
  let α := (p₃.1 * p₂.2 - p₃.2 * p₂.1) / D
  let β := (p₁.1 * p₃.2 - p₁.2 * p₃.1) / D
  have hα : α ≠ 0 := div_ne_zero hdet32 hdet12
  have hβ : β ≠ 0 := div_ne_zero hdet13 hdet12
  have hp3_1 : p₃.1 = α * p₁.1 + β * p₂.1 := cramer_expand_fst p₁ p₂ p₃ hdet12
  have hp3_2 : p₃.2 = α * p₁.2 + β * p₂.2 := cramer_expand_snd p₁ p₂ p₃ hdet12
  have hM1_1 : M.a * p₁.1 + M.b * p₁.2 = lam₁ * p₁.1 := h1a
  have hM1_2 : M.c * p₁.1 + M.d * p₁.2 = lam₁ * p₁.2 := h1b
  have hM2_1 : M.a * p₂.1 + M.b * p₂.2 = lam₂ * p₂.1 := h2a
  have hM2_2 : M.c * p₂.1 + M.d * p₂.2 = lam₂ * p₂.2 := h2b
  have hM3_1 : M.a * p₃.1 + M.b * p₃.2 = lam₃ * p₃.1 := h3a
  have hM3_2 : M.c * p₃.1 + M.d * p₃.2 = lam₃ * p₃.2 := h3b
  have hlin1 : α * (lam₃ - lam₁) * p₁.1 + β * (lam₃ - lam₂) * p₂.1 = 0 := by
    have hcomb : lam₃ * (α * p₁.1 + β * p₂.1) = α * (lam₁ * p₁.1) + β * (lam₂ * p₂.1) := by
      calc lam₃ * (α * p₁.1 + β * p₂.1)
          = lam₃ * p₃.1 := by rw [← hp3_1]
        _ = M.a * p₃.1 + M.b * p₃.2 := hM3_1.symm
        _ = M.a * (α * p₁.1 + β * p₂.1) + M.b * (α * p₁.2 + β * p₂.2) := by rw [hp3_1, hp3_2]
        _ = α * (M.a * p₁.1 + M.b * p₁.2) + β * (M.a * p₂.1 + M.b * p₂.2) := by ring
        _ = α * (lam₁ * p₁.1) + β * (lam₂ * p₂.1) := by rw [hM1_1, hM2_1]
    calc α * (lam₃ - lam₁) * p₁.1 + β * (lam₃ - lam₂) * p₂.1
        = lam₃ * (α * p₁.1 + β * p₂.1) - (α * (lam₁ * p₁.1) + β * (lam₂ * p₂.1)) := by ring
      _ = 0 := sub_eq_zero.mpr hcomb
  have hlin2 : α * (lam₃ - lam₁) * p₁.2 + β * (lam₃ - lam₂) * p₂.2 = 0 := by
    have hcomb : lam₃ * (α * p₁.2 + β * p₂.2) = α * (lam₁ * p₁.2) + β * (lam₂ * p₂.2) := by
      calc lam₃ * (α * p₁.2 + β * p₂.2)
          = lam₃ * p₃.2 := by rw [← hp3_2]
        _ = M.c * p₃.1 + M.d * p₃.2 := hM3_2.symm
        _ = M.c * (α * p₁.1 + β * p₂.1) + M.d * (α * p₁.2 + β * p₂.2) := by rw [hp3_1, hp3_2]
        _ = α * (M.c * p₁.1 + M.d * p₁.2) + β * (M.c * p₂.1 + M.d * p₂.2) := by ring
        _ = α * (lam₁ * p₁.2) + β * (lam₂ * p₂.2) := by rw [hM1_2, hM2_2]
    calc α * (lam₃ - lam₁) * p₁.2 + β * (lam₃ - lam₂) * p₂.2
        = lam₃ * (α * p₁.2 + β * p₂.2) - (α * (lam₁ * p₁.2) + β * (lam₂ * p₂.2)) := by ring
      _ = 0 := sub_eq_zero.mpr hcomb
  have hEq1 : α * (lam₃ - lam₁) * D = 0 := by
    calc α * (lam₃ - lam₁) * D
        = p₂.2 * (α * (lam₃ - lam₁) * p₁.1 + β * (lam₃ - lam₂) * p₂.1) -
          p₂.1 * (α * (lam₃ - lam₁) * p₁.2 + β * (lam₃ - lam₂) * p₂.2) := by dsimp [D]; ring
      _ = p₂.2 * 0 - p₂.1 * 0 := by rw [hlin1, hlin2]
      _ = 0 := by ring
  have hEq2 : β * (lam₃ - lam₂) * D = 0 := by
    calc β * (lam₃ - lam₂) * D
        = p₁.1 * (α * (lam₃ - lam₁) * p₁.2 + β * (lam₃ - lam₂) * p₂.2) -
          p₁.2 * (α * (lam₃ - lam₁) * p₁.1 + β * (lam₃ - lam₂) * p₂.1) := by dsimp [D]; ring
      _ = p₁.1 * 0 - p₁.2 * 0 := by rw [hlin1, hlin2]
      _ = 0 := by ring
  have hlam31 : lam₃ = lam₁ := by
    have h0 := (mul_eq_zero.mp hEq1).resolve_right hdet12
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hα)
  have hlam32 : lam₃ = lam₂ := by
    have h0 := (mul_eq_zero.mp hEq2).resolve_right hdet12
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hβ)
  have hlam12 : lam₂ = lam₁ := hlam32.symm.trans hlam31
  rw [hlam12] at hM2_1 hM2_2
  intro p _
  let u := (p.1 * p₂.2 - p.2 * p₂.1) / D
  let v := (p₁.1 * p.2 - p₁.2 * p.1) / D
  have hp_1 : p.1 = u * p₁.1 + v * p₂.1 := cramer_expand_fst p₁ p₂ p hdet12
  have hp_2 : p.2 = u * p₁.2 + v * p₂.2 := cramer_expand_snd p₁ p₂ p hdet12
  refine ⟨lam₁, hlam₁, ?_, ?_⟩
  · change M.a * p.1 + M.b * p.2 = lam₁ * p.1
    calc M.a * p.1 + M.b * p.2
        = M.a * (u * p₁.1 + v * p₂.1) + M.b * (u * p₁.2 + v * p₂.2) := by rw [hp_1, hp_2]
      _ = u * (M.a * p₁.1 + M.b * p₁.2) + v * (M.a * p₂.1 + M.b * p₂.2) := by ring
      _ = u * (lam₁ * p₁.1) + v * (lam₁ * p₂.1) := by rw [hM1_1, hM2_1]
      _ = lam₁ * (u * p₁.1 + v * p₂.1) := by ring
      _ = lam₁ * p.1 := by rw [← hp_1]
  · change M.c * p.1 + M.d * p.2 = lam₁ * p.2
    calc M.c * p.1 + M.d * p.2
        = M.c * (u * p₁.1 + v * p₂.1) + M.d * (u * p₁.2 + v * p₂.2) := by rw [hp_1, hp_2]
      _ = u * (M.c * p₁.1 + M.d * p₁.2) + v * (M.c * p₂.1 + M.d * p₂.2) := by ring
      _ = u * (lam₁ * p₁.2) + v * (lam₁ * p₂.2) := by rw [hM1_2, hM2_2]
      _ = lam₁ * (u * p₁.2 + v * p₂.2) := by ring
      _ = lam₁ * p.2 := by rw [← hp_2]

/-! ### Part 4: Obstruction on punctured elliptic curves E \ S -/

private lemma ell_trans_stabilizer_torsion (S : Finset EllCurve) (a : EllCurve)
    (_ : S.Nonempty) (hStab : ∀ x ∈ S, ellAdd x a ∈ S) :
    ellNsmul S.card a = ellZero := by
  classical
  let _inst : AddCommMonoid EllCurve := {
    add := ellAdd
    zero := ellZero
    add_assoc := ellAdd_assoc
    zero_add := zero_ellAdd
    add_zero := ellAdd_zero
    add_comm := ellAdd_comm
    nsmul := ellNsmul
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
  }
  have hInj : Function.Injective (fun x : EllCurve => ellAdd x a) := by
    intro x y hxy
    exact ellAdd_right_cancel hxy
  have hSub : S.image (fun x => ellAdd x a) ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hStab x hx
  have hCard : (S.image (fun x => ellAdd x a)).card = S.card :=
    Finset.card_image_of_injective S hInj
  have hImg : S.image (fun x => ellAdd x a) = S :=
    Finset.eq_of_subset_of_card_le hSub (le_of_eq hCard.symm)
  have hSumEq : ∑ x ∈ S, (x + a) = ∑ x ∈ S, x := by
    calc ∑ x ∈ S, (x + a)
        = ∑ y ∈ S.image (fun x => ellAdd x a), y := by
          symm
          exact Finset.sum_image (f := fun y : EllCurve => y) (fun x _ y _ h => hInj h)
      _ = ∑ x ∈ S, x := by rw [hImg]
  rw [Finset.sum_add_distrib, Finset.sum_const] at hSumEq
  have h0 : ellAdd (∑ x ∈ S, x) (ellNsmul S.card a) = ellAdd (∑ x ∈ S, x) ellZero := by
    rw [ellAdd_zero]
    exact hSumEq
  exact ellAdd_left_cancel h0

private lemma ell_ntorsion_finite_param (N : ℕ) (hN : 0 < N) (a : EllCurve)
    (ha : ellNsmul N a = ellZero) :
    ∃ (j k : Fin N),
      a = ellMk (((j.val : ℂ) / (N : ℂ)) + ((k.val : ℂ) / (N : ℂ)) * Complex.I) := by
  revert ha
  refine Quotient.inductionOn a ?_
  intro z ha
  change ellNsmul N (ellMk z) = ellZero at ha
  change ∃ j k : Fin N, ellMk z = ellMk (((j.val : ℂ) / (N : ℂ)) + ((k.val : ℂ) / (N : ℂ)) * Complex.I)
  rw [ellNsmul_mk, ellZero, ellMk_eq_iff] at ha
  rcases ha with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNZ : (0 : ℤ) < (N : ℤ) := by omega
  have hre : (N : ℝ) * z.re = (m : ℝ) := by
    simpa [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im] using hm
  have him : (N : ℝ) * z.im = (n : ℝ) := by
    simpa [Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im] using hn
  have hmr0 : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by omega)
  have hmrLt : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m hNZ
  have hnr0 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (by omega)
  have hnrLt : n % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n hNZ
  let j : Fin N := ⟨(m % (N : ℤ)).toNat, by omega⟩
  let k : Fin N := ⟨(n % (N : ℤ)).toNat, by omega⟩
  refine ⟨j, k, ?_⟩
  rw [ellMk_eq_iff]
  have hmDiv : (m : ℝ) = (N : ℝ) * ((m / (N : ℤ) : ℤ) : ℝ) + ((j.val : ℕ) : ℝ) := by
    have hZ : m = (N : ℤ) * (m / (N : ℤ)) + (j.val : ℤ) := by
      have hj : (j.val : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hmr0
      rw [hj]
      exact (Int.mul_ediv_add_emod m (N : ℤ)).symm
    exact_mod_cast hZ
  have hnDiv : (n : ℝ) = (N : ℝ) * ((n / (N : ℤ) : ℤ) : ℝ) + ((k.val : ℕ) : ℝ) := by
    have hZ : n = (N : ℤ) * (n / (N : ℤ)) + (k.val : ℤ) := by
      have hk : (k.val : ℤ) = n % (N : ℤ) := Int.toNat_of_nonneg hnr0
      rw [hk]
      exact (Int.mul_ediv_add_emod n (N : ℤ)).symm
    exact_mod_cast hZ
  refine ⟨⟨m / (N : ℤ), ?_⟩, ⟨n / (N : ℤ), ?_⟩⟩
  · have hdivR : (((j.val : ℂ) / (N : ℂ)) + ((k.val : ℂ) / (N : ℂ)) * Complex.I).re =
        (j.val : ℝ) / (N : ℝ) := by
      have h1 : ((j.val : ℂ) / (N : ℂ)) = (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      have h2 : ((k.val : ℂ) / (N : ℂ)) = (((k.val : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2]
      simp
    rw [Complex.sub_re, hdivR]
    field_simp [hNR]
    linarith
  · have hdivI : (((j.val : ℂ) / (N : ℂ)) + ((k.val : ℂ) / (N : ℂ)) * Complex.I).im =
        (k.val : ℝ) / (N : ℝ) := by
      have h1 : ((j.val : ℂ) / (N : ℂ)) = (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      have h2 : ((k.val : ℂ) / (N : ℂ)) = (((k.val : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2]
      simp
    rw [Complex.sub_im, hdivI]
    field_simp [hNR]
    linarith

end OMA.P_mo_285183

theorem OMA.solution : type_of% @OMA.S_mo_285183.main := by
  open OMA.S_mo_285183 OMA.P_mo_285183 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: A^1_C / Z
    refine ⟨freeAddAction_affTranslate,
      freeAddAction_graph_injective freeAddAction_affTranslate,
      orbitRel_iff_actionGraph affTranslate,
      freeAddAction_fiber_bijective freeAddAction_affTranslate,
      diagNotQC_int (0 : ℂ)⟩
  · -- Part 2a: 2-torsion distinction
    refine ⟨ell_four_two_torsion, ?_, ?_⟩
    · intro z hz
      have h2 : (2 : ℂ) * z = 0 := by
        rw [two_mul]
        exact hz
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro z hz
      have hfac : (z - 1) * (z + 1) = 0 := by
        calc (z - 1) * (z + 1) = z * z - 1 := by ring
          _ = 1 - 1 := by rw [hz]
          _ = 0 := sub_self 1
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · -- Part 2b: E / Z
    refine ⟨freeAddAction_ellSqrt2,
      freeAddAction_graph_injective freeAddAction_ellSqrt2,
      orbitRel_iff_actionGraph ellSqrt2Action,
      freeAddAction_fiber_bijective freeAddAction_ellSqrt2,
      diagNotQC_int ellZero⟩
  · -- Part 2c: E / (Z x Z)
    refine ⟨freeAddAction_ellZ2,
      freeAddAction_graph_injective freeAddAction_ellZ2,
      diagNotQC_intProd ellZero⟩
  · -- Part 3a: Fixed point on P^1(C)
    exact gl2_fixed_point
  · -- Part 3b: 3-point rigidity on P^1(C)
    exact gl2_three_point_rigidity
  · -- Part 4: Punctured elliptic curves E \ S
    exact ⟨ell_trans_stabilizer_torsion, ell_ntorsion_finite_param⟩
