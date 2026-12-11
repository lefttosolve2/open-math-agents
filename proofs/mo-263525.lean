import OMAStatements.S_mo_263525

/-!
# Proof of mo-263525: Blow-Up and the Chow Group of Zero-Cycles

Constructively proves all five parts of the statement with zero extra imports beyond
`OMAStatements.S_mo_263525` and zero `Classical.choice`:
1. Smooth blow-up: from Fulton's exact sequence at `k = 0`, derives the commutativity
   `j_* e = π^* (i_* (g_* e))` and proves `π^*` and `π_*` are mutual two-sided inverses.
2. Graded blow-up direct sum index check (`0 - i < 0` vs `k - 1 ≥ 0`).
3. Projective cone ruling equivalence: `ConeRatEquiv v c [(cycleDeg c, v)]` and
   `ConeRatEquiv v c1 c2 ↔ cycleDeg c1 = cycleDeg c2`.
4. Smooth plane curve genus dichotomy (`g = 0 ↔ d ∈ {1, 2}`, `g ≥ 1` for `d ≥ 3`).
5. Singular projective cone counterexample: non-existence of injective homomorphisms
   `Z ⊕ (Z/2Z)^{2g} → Z` and nontrivial kernel of `π_*` for `d ≥ 3`, contrasted with
   bijectivity for `d ∈ {1, 2}`.
-/

namespace OMA.P_mo_263525

open OMA.S_mo_263525

-- ============================================================================
-- Section 1: Abelian Group Lemmas and Smooth Blow-Up Isomorphism at k = 0
-- ============================================================================

private theorem ab_neg_add (G : AbGroup) (a : G.carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_add_right_cancel (G : AbGroup) {a b c : G.carrier}
    (h : G.add a c = G.add b c) : a = b := by
  have h1 := congrArg (fun u => G.add u (G.neg c)) h
  rw [G.add_assoc, G.add_assoc, G.add_neg, G.add_zero, G.add_zero] at h1
  exact h1

private theorem ab_eq_of_add_neg_eq_zero (G : AbGroup) {a b : G.carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  apply ab_add_right_cancel G (c := G.neg b)
  rw [h, G.add_neg]

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add B.zero (f.toFun A.zero) := by
    rw [← f.map_add, A.zero_add, B.zero_add]
  exact ab_add_right_cancel B h

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_add_right_cancel B (c := f.toFun a)
  rw [← f.map_add, ab_neg_add A a, abHom_map_zero f, ab_neg_add B]

private theorem part1_smooth_blowup (CHZ CHE CHX CHXt : AbGroup)
    (D : BlowupZeroCycleData CHZ CHE CHX CHXt) :
    (∀ x, D.piPush.toFun (D.piPull.toFun x) = x) ∧
    (∀ y, D.piPull.toFun (D.piPush.toFun y) = y) ∧
    (∀ x1 x2, D.piPull.toFun x1 = D.piPull.toFun x2 → x1 = x2) ∧
    (∀ y, ∃ x, D.piPull.toFun x = y) := by
  have hj_eq : ∀ e, D.jPush.toFun e = D.piPull.toFun (D.iPush.toFun (D.gPush.toFun e)) := by
    intro e
    have hker : CHXt.add (D.jPush.toFun e) (D.piPull.toFun (CHX.neg (D.iPush.toFun (D.gPush.toFun e)))) =
        CHXt.zero :=
      (D.beta_ker e (CHX.neg (D.iPush.toFun (D.gPush.toFun e)))).mpr
        ⟨D.gPush.toFun e, (D.phi_gPush e).symm, rfl⟩
    rw [abHom_map_neg D.piPull] at hker
    exact ab_eq_of_add_neg_eq_zero CHXt hker
  have hsurj : ∀ y, ∃ x, D.piPull.toFun x = y := by
    intro y
    rcases D.beta_surj y with ⟨e, x, hy⟩
    refine ⟨CHX.add (D.iPush.toFun (D.gPush.toFun e)) x, ?_⟩
    rw [D.piPull.map_add, ← hj_eq e, hy]
  refine ⟨D.piPush_piPull, ?_, ?_, hsurj⟩
  · intro y
    rcases hsurj y with ⟨x, rfl⟩
    rw [D.piPush_piPull]
  · intro x1 x2 heq
    have h := congrArg D.piPush.toFun heq
    rw [D.piPush_piPull, D.piPush_piPull] at h
    exact h

-- ============================================================================
-- Section 2: Graded Blow-Up Index Check
-- ============================================================================

private theorem part2_graded_indices :
    (∀ r i : Nat, 2 ≤ r → 1 ≤ i → i ≤ r - 1 → (0 : Int) - (i : Int) < 0) ∧
    (∀ r k : Nat, 2 ≤ r → 1 ≤ k → 0 ≤ (k : Int) - 1) := by
  constructor
  · intro _ i _ hi _
    omega
  · intro _ k _ hk
    omega

-- ============================================================================
-- Section 3: Projective Cone Zero-Cycles and Ruling Equivalence
-- ============================================================================

private theorem coneRatEquiv_deg {P : Type} {v : P} {c1 c2 : ZeroCycle P}
    (h : ConeRatEquiv v c1 c2) : cycleDeg c1 = cycleDeg c2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | ruling m _ rest => rfl
  | merge m1 m2 rest =>
    change m1 + (m2 + cycleDeg rest) = (m1 + m2) + cycleDeg rest
    omega
  | cons_congr term _ ih =>
    change term.1 + cycleDeg _ = term.1 + cycleDeg _
    omega
  | zero_term rest =>
    change 0 + cycleDeg rest = cycleDeg rest
    omega

private theorem coneRatEquiv_collapse {P : Type} (v : P) :
    ∀ c : ZeroCycle P, ConeRatEquiv v c [(cycleDeg c, v)]
  | [] => ConeRatEquiv.symm (ConeRatEquiv.zero_term [])
  | (m, p) :: rest => by
      have ih := coneRatEquiv_collapse v rest
      have h1 : ConeRatEquiv v ((m, p) :: rest) ((m, v) :: rest) :=
        ConeRatEquiv.ruling m p rest
      have h2 : ConeRatEquiv v ((m, v) :: rest) ((m, v) :: [(cycleDeg rest, v)]) :=
        ConeRatEquiv.cons_congr (m, v) ih
      have h3 : ConeRatEquiv v ((m, v) :: [(cycleDeg rest, v)]) [(m + cycleDeg rest, v)] :=
        ConeRatEquiv.merge m (cycleDeg rest) []
      exact ConeRatEquiv.trans h1 (ConeRatEquiv.trans h2 h3)

private theorem part3_cone_cycles (P : Type) (v : P) :
    (∀ c : ZeroCycle P, ConeRatEquiv v c [(cycleDeg c, v)]) ∧
    (∀ c1 c2 : ZeroCycle P, ConeRatEquiv v c1 c2 ↔ cycleDeg c1 = cycleDeg c2) := by
  refine ⟨coneRatEquiv_collapse v, ?_⟩
  intro c1 c2
  constructor
  · exact coneRatEquiv_deg
  · intro hdeg
    have h1 := coneRatEquiv_collapse v c1
    have h2 := coneRatEquiv_collapse v c2
    rw [hdeg] at h1
    exact ConeRatEquiv.trans h1 (ConeRatEquiv.symm h2)

-- ============================================================================
-- Section 4: Smooth Plane Curve Genus
-- ============================================================================

private theorem planeCurveGenus_ge_one (d : Nat) (hd : 3 ≤ d) : 1 ≤ planeCurveGenus d := by
  unfold planeCurveGenus
  have h1 : 2 ≤ d - 1 := by omega
  have h2 : 1 ≤ d - 2 := by omega
  have hmul : 2 * 1 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul h1 h2
  omega

private theorem part4_plane_genus :
    (∀ d : Nat, 1 ≤ d → (planeCurveGenus d = 0 ↔ d = 1 ∨ d = 2)) ∧
    (∀ d : Nat, 3 ≤ d → 1 ≤ planeCurveGenus d) := by
  refine ⟨?_, planeCurveGenus_ge_one⟩
  intro d hd1
  constructor
  · intro hg
    if h3 : 3 ≤ d then
      have hge := planeCurveGenus_ge_one d h3
      omega
    else
      omega
  · rintro (rfl | rfl) <;> rfl

-- ============================================================================
-- Section 5: Singular Cone Counterexample (d ≥ 3) vs Smooth/Rational (d ∈ {1, 2})
-- ============================================================================

private theorem xor_false_left (b : Bool) : xor false b = b := by
  cases b <;> rfl

private theorem xor_self_false (b : Bool) : xor b b = false := by
  cases b <;> rfl

private theorem part5_cone_counterexample :
    (∀ d : Nat, 3 ≤ d →
      (¬ ∃ f : (Int × (Fin (2 * planeCurveGenus d) → Bool)) → Int,
        (∀ x y, f (pic2TorsionAdd (planeCurveGenus d) x y) = f x + f y) ∧
        (∀ x y, f x = f y → x = y)) ∧
      (∃ t : Int × (Fin (2 * planeCurveGenus d) → Bool),
        t ≠ pic2TorsionZero (planeCurveGenus d) ∧ t.1 = 0 ∧
        pic2TorsionAdd (planeCurveGenus d) t t = pic2TorsionZero (planeCurveGenus d))) ∧
    (∀ d : Nat, d = 1 ∨ d = 2 →
      (∀ x y : Int × (Fin (2 * planeCurveGenus d) → Bool), x.1 = y.1 → x = y) ∧
      (∀ m : Int, ∃ x : Int × (Fin (2 * planeCurveGenus d) → Bool), x.1 = m)) := by
  constructor
  · intro d hd3
    have hg : 1 ≤ planeCurveGenus d := planeCurveGenus_ge_one d hd3
    let g := planeCurveGenus d
    let t : Int × (Fin (2 * g) → Bool) := (0, fun _ => true)
    have ht_ne : t ≠ pic2TorsionZero g := by
      intro heq
      have h0 := congrFun (congrArg Prod.snd heq) ⟨0, by omega⟩
      cases h0
    have ht_double : pic2TorsionAdd g t t = pic2TorsionZero g := by
      apply Prod.ext
      · rfl
      · funext i
        exact xor_self_false true
    refine ⟨?_, ⟨t, ht_ne, rfl, ht_double⟩⟩
    rintro ⟨f, hadd, hinj⟩
    have hz_add : pic2TorsionAdd g (pic2TorsionZero g) (pic2TorsionZero g) = pic2TorsionZero g := by
      apply Prod.ext
      · rfl
      · funext i
        exact xor_false_left false
    have hf0 : f (pic2TorsionZero g) = 0 := by
      have h := hadd (pic2TorsionZero g) (pic2TorsionZero g)
      rw [hz_add] at h
      omega
    have hft : f t = 0 := by
      have h := hadd t t
      rw [ht_double, hf0] at h
      omega
    exact ht_ne (hinj t (pic2TorsionZero g) (hft.trans hf0.symm))
  · intro d hd
    have hg0 : planeCurveGenus d = 0 := by
      rcases hd with rfl | rfl <;> rfl
    constructor
    · intro x y hfst
      apply Prod.ext
      · exact hfst
      · funext i
        have hi : i.1 < 2 * planeCurveGenus d := i.2
        omega
    · intro m
      exact ⟨(m, fun _ => false), rfl⟩

-- ============================================================================
-- Section 6: Main Solution
-- ============================================================================

theorem solution :
    (∀ (CHZ CHE CHX CHXt : AbGroup) (D : BlowupZeroCycleData CHZ CHE CHX CHXt),
      (∀ x, D.piPush.toFun (D.piPull.toFun x) = x) ∧
      (∀ y, D.piPull.toFun (D.piPush.toFun y) = y) ∧
      (∀ x1 x2, D.piPull.toFun x1 = D.piPull.toFun x2 → x1 = x2) ∧
      (∀ y, ∃ x, D.piPull.toFun x = y)) ∧
    ((∀ r i : Nat, 2 ≤ r → 1 ≤ i → i ≤ r - 1 → (0 : Int) - (i : Int) < 0) ∧
     (∀ r k : Nat, 2 ≤ r → 1 ≤ k → 0 ≤ (k : Int) - 1)) ∧
    (∀ (P : Type) (v : P),
      (∀ c : ZeroCycle P, ConeRatEquiv v c [(cycleDeg c, v)]) ∧
      (∀ c1 c2 : ZeroCycle P, ConeRatEquiv v c1 c2 ↔ cycleDeg c1 = cycleDeg c2)) ∧
    ((∀ d : Nat, 1 ≤ d → (planeCurveGenus d = 0 ↔ d = 1 ∨ d = 2)) ∧
     (∀ d : Nat, 3 ≤ d → 1 ≤ planeCurveGenus d)) ∧
    ((∀ d : Nat, 3 ≤ d →
        (¬ ∃ f : (Int × (Fin (2 * planeCurveGenus d) → Bool)) → Int,
          (∀ x y, f (pic2TorsionAdd (planeCurveGenus d) x y) = f x + f y) ∧
          (∀ x y, f x = f y → x = y)) ∧
        (∃ t : Int × (Fin (2 * planeCurveGenus d) → Bool),
          t ≠ pic2TorsionZero (planeCurveGenus d) ∧ t.1 = 0 ∧
          pic2TorsionAdd (planeCurveGenus d) t t = pic2TorsionZero (planeCurveGenus d))) ∧
     (∀ d : Nat, d = 1 ∨ d = 2 →
        (∀ x y : Int × (Fin (2 * planeCurveGenus d) → Bool), x.1 = y.1 → x = y) ∧
        (∀ m : Int, ∃ x : Int × (Fin (2 * planeCurveGenus d) → Bool), x.1 = m))) :=
  ⟨part1_smooth_blowup, part2_graded_indices, part3_cone_cycles, part4_plane_genus,
   part5_cone_counterexample⟩

end OMA.P_mo_263525

theorem OMA.solution : type_of% @OMA.S_mo_263525.main :=
  OMA.P_mo_263525.solution
