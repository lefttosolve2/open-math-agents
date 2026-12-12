import OMAStatements.S_mo_450038

namespace OMA.P_mo_450038

open OMA.S_mo_450038

private lemma fin2_elim {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma rat_sq_add_sq_eq_zero (a b : ℚ) (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha_nn : (0 : ℚ) ≤ a * a := mul_self_nonneg a
  have hb_nn : (0 : ℚ) ≤ b * b := mul_self_nonneg b
  have ha_le : a * a ≤ 0 := by
    have h1 : a * a + 0 ≤ a * a + b * b := add_le_add_right hb_nn (a * a)
    rw [add_zero, h] at h1
    exact h1
  have hb_le : b * b ≤ 0 := by
    have h1 : 0 + b * b ≤ a * a + b * b := add_le_add_left ha_nn (b * b)
    rw [zero_add, h] at h1
    exact h1
  have ha0 : a * a = 0 := le_antisymm ha_le ha_nn
  have hb0 : b * b = 0 := le_antisymm hb_le hb_nn
  exact ⟨mul_self_eq_zero.mp ha0, mul_self_eq_zero.mp hb0⟩

private lemma part1_proof :
    ∀ (G M V : Type)
      (mul : G → G → G) (one : G) (inv : G → G)
      (actM : G → M → M) (actV : G → V → V)
      (mu : M → V) (xi : V),
      (∀ a b c, mul (mul a b) c = mul a (mul b c)) →
      (∀ a, mul one a = a) →
      (∀ a, mul (inv a) a = one) →
      (∀ a, mul a (inv a) = one) →
      (∀ m, actM one m = m) →
      (∀ a b m, actM (mul a b) m = actM a (actM b m)) →
      (∀ v, actV one v = v) →
      (∀ a b v, actV (mul a b) v = actV a (actV b v)) →
      (∀ g m, mu (actM g m) = actV g (mu m)) →
      (∀ m : M, ∀ eta : V, ∀ g : G,
        actV g xi = eta → mu m = eta →
        mu (actM (inv g) m) = xi ∧
        actM g (actM (inv g) m) = m ∧
        actV g xi = eta) ∧
      (∀ m1 m2 : M, ∀ eta1 eta2 : V, ∀ g1 g2 : G,
        actV g1 xi = eta1 → mu m1 = eta1 →
        actV g2 xi = eta2 → mu m2 = eta2 →
        ((∃ g : G, actM g m1 = m2 ∧ actV g eta1 = eta2) ↔
         (∃ h : G, actV h xi = xi ∧
           actM h (actM (inv g1) m1) = actM (inv g2) m2))) := by
  intro G M V mul one inv actM actV mu xi
        hassoc _honeL hinvL hinvR hactMOne hactMMul hactVOne hactVMul hEquiv
  constructor
  · intro m eta g hg hmu
    refine ⟨?_, ?_, hg⟩
    · rw [hEquiv, hmu, ← hg, ← hactVMul, hinvL, hactVOne]
    · rw [← hactMMul, hinvR, hactMOne]
  · intro m1 m2 eta1 eta2 g1 g2 hg1 _hmu1 hg2 _hmu2
    constructor
    · rintro ⟨g, hgm, hgv⟩
      refine ⟨mul (inv g2) (mul g g1), ?_, ?_⟩
      · rw [hactVMul, hactVMul, hg1, hgv, ← hg2, ← hactVMul, hinvL, hactVOne]
      · rw [hactMMul, hactMMul, ← hactMMul g1 (inv g1) m1, hinvR, hactMOne, hgm]
    · rintro ⟨h, hhxi, hhm⟩
      refine ⟨mul g2 (mul h (inv g1)), ?_, ?_⟩
      · rw [hactMMul, hactMMul, hhm, ← hactMMul, hinvR, hactMOne]
      · rw [← hg1, hactVMul, hactVMul, ← hactVMul (inv g1) g1 xi, hinvL, hactVOne, hhxi, hg2]

private lemma part2_proof :
    ∀ (g : Type) (add : g → g → g) (smul : ℚ → g → g) (bracket : g → g → g) (xi : g → ℚ),
      (∀ x y, xi (add x y) = xi x + xi y) →
      (∀ c x, xi (smul c x) = c * xi x) →
      (∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)) →
      (∀ x y z, bracket x (add y z) = add (bracket x y) (bracket x z)) →
      (∀ c x y, bracket (smul c x) y = smul c (bracket x y)) →
      (∀ c x y, bracket x (smul c y) = smul c (bracket x y)) →
      (∀ x y, add (bracket x y) (bracket y x) = smul 0 x) →
      (∀ x, bracket x x = smul 0 x) →
      (∀ x y z, add (add (bracket (bracket x y) z) (bracket (bracket y z) x))
                    (bracket (bracket z x) y) = smul 0 x) →
      (∀ x, kksForm bracket xi x x = 0) ∧
      (∀ x y, kksForm bracket xi x y = -kksForm bracket xi y x) ∧
      (∀ x y z,
        kksForm bracket xi (bracket x y) z +
        kksForm bracket xi (bracket y z) x +
        kksForm bracket xi (bracket z x) y = 0) ∧
      (∀ x y, (∀ w, kksForm bracket xi x w = 0) → (∀ w, kksForm bracket xi y w = 0) →
        (∀ w, kksForm bracket xi (add x y) w = 0) ∧
        (∀ c w, kksForm bracket xi (smul c x) w = 0) ∧
        (∀ w, kksForm bracket xi (bracket x y) w = 0)) ∧
      (∀ x y z, (∀ w, kksForm bracket xi x w = 0) →
        kksForm bracket xi (bracket x y) z + kksForm bracket xi y (bracket x z) = 0) ∧
      (∀ B : g → Prop,
        (∀ b1 b2, B b1 → B b2 → kksForm bracket xi b1 b2 = 0) →
        ∀ b1 b2 r1 r2, B b1 → B b2 →
          (∀ w, kksForm bracket xi r1 w = 0) →
          (∀ w, kksForm bracket xi r2 w = 0) →
          kksForm bracket xi (add b1 r1) (add b2 r2) = 0) := by
  intro g add smul bracket xi hxiAdd hxiSmul hbrAddL hbrAddR hbrSmulL hbrSmulR hskew halt hjac
  have hxi0 : ∀ x : g, xi (smul 0 x) = 0 := by
    intro x; rw [hxiSmul]; ring
  have hkksAlt : ∀ x : g, kksForm bracket xi x x = 0 := by
    intro x; unfold kksForm; rw [halt, hxi0]
  have hkksSkew : ∀ x y : g, kksForm bracket xi x y = -kksForm bracket xi y x := by
    intro x y
    have hsum : kksForm bracket xi x y + kksForm bracket xi y x = 0 := by
      unfold kksForm
      rw [← hxiAdd, hskew, hxi0]
    calc kksForm bracket xi x y
        = (kksForm bracket xi x y + kksForm bracket xi y x) - kksForm bracket xi y x := by ring
      _ = 0 - kksForm bracket xi y x := by rw [hsum]
      _ = -kksForm bracket xi y x := by ring
  have hkksCocycle : ∀ x y z : g,
      kksForm bracket xi (bracket x y) z +
      kksForm bracket xi (bracket y z) x +
      kksForm bracket xi (bracket z x) y = 0 := by
    intro x y z
    unfold kksForm
    rw [← hxiAdd, ← hxiAdd, hjac, hxi0]
  refine ⟨hkksAlt, hkksSkew, hkksCocycle, ?_, ?_, ?_⟩
  · intro x y hx hy
    refine ⟨?_, ?_, ?_⟩
    · intro w
      unfold kksForm at *
      rw [hbrAddL, hxiAdd, hx w, hy w]; ring
    · intro c w
      unfold kksForm at *
      rw [hbrSmulL, hxiSmul, hx w]; ring
    · intro w
      have hc := hkksCocycle x y w
      have h1 : kksForm bracket xi (bracket y w) x = 0 := by
        rw [hkksSkew, hx (bracket y w)]; ring
      have h2 : kksForm bracket xi (bracket w x) y = 0 := by
        rw [hkksSkew, hy (bracket w x)]; ring
      rw [h1, h2] at hc
      calc kksForm bracket xi (bracket x y) w
          = kksForm bracket xi (bracket x y) w + 0 + 0 := by ring
        _ = 0 := hc
  · intro x y z hx
    have hc := hkksCocycle x y z
    have h1 : kksForm bracket xi (bracket y z) x = 0 := by
      rw [hkksSkew, hx (bracket y z)]; ring
    have h2 : kksForm bracket xi (bracket z x) y = kksForm bracket xi y (bracket x z) := by
      have hsum : kksForm bracket xi y (bracket x z) + kksForm bracket xi y (bracket z x) = 0 := by
        unfold kksForm
        rw [← hxiAdd, ← hbrAddR, hskew, hbrSmulR, hxi0]
      rw [hkksSkew (bracket z x) y]
      calc -kksForm bracket xi y (bracket z x)
          = kksForm bracket xi y (bracket x z) -
            (kksForm bracket xi y (bracket x z) + kksForm bracket xi y (bracket z x)) := by ring
        _ = kksForm bracket xi y (bracket x z) - 0 := by rw [hsum]
        _ = kksForm bracket xi y (bracket x z) := by ring
    rw [h1, h2] at hc
    calc kksForm bracket xi (bracket x y) z + kksForm bracket xi y (bracket x z)
        = kksForm bracket xi (bracket x y) z + 0 + kksForm bracket xi y (bracket x z) := by ring
      _ = 0 := hc
  · intro B hB b1 b2 r1 r2 hb1 hb2 hr1 hr2
    have h12 : kksForm bracket xi b1 b2 = 0 := hB b1 b2 hb1 hb2
    have hbr2 : kksForm bracket xi b1 r2 = 0 := by
      rw [hkksSkew, hr2 b1]; ring
    unfold kksForm at *
    rw [hbrAddL, hbrAddR, hbrAddR, hxiAdd, hxiAdd, hxiAdd, h12, hbr2, hr1 b2, hr1 r2]
    ring

private lemma part3_proof :
    (∀ u : Fin 3 → ℚ, so3Bracket u u = fun _ => 0) ∧
    (∀ u v w : Fin 3 → ℚ, ∀ i : Fin 3,
      so3Bracket (so3Bracket u v) w i +
      so3Bracket (so3Bracket v w) u i +
      so3Bracket (so3Bracket w u) v i = 0) ∧
    (∀ u : Fin 3 → ℚ,
      (∀ v : Fin 3 → ℚ, kksForm so3Bracket so3Xi u v = 0) ↔ (u 0 = 0 ∧ u 1 = 0)) ∧
    (∀ B : (Fin 3 → ℚ) → Prop,
      B so3E3 →
      (∀ u v, B u → B v → B (so3Bracket u v)) →
      (∀ u v, B u → B v → so3Xi (so3Bracket u v) = 0) →
      ∀ u, B u → u 0 = 0 ∧ u 1 = 0) ∧
    (∀ X Y : ℚ × ℚ × ℚ, ∀ i j : Fin 2,
      mat2Mul (sl2Mat X) (sl2Mat Y) i j - mat2Mul (sl2Mat Y) (sl2Mat X) i j =
      sl2Mat (sl2Bracket X Y) i j) ∧
    (∀ X : ℚ × ℚ × ℚ, sl2Bracket X X = (0, 0, 0)) ∧
    (∀ X Y Z : ℚ × ℚ × ℚ,
      let t1 := sl2Bracket (sl2Bracket X Y) Z
      let t2 := sl2Bracket (sl2Bracket Y Z) X
      let t3 := sl2Bracket (sl2Bracket Z X) Y
      (t1.1 + t2.1 + t3.1, t1.2.1 + t2.2.1 + t3.2.1, t1.2.2 + t2.2.2 + t3.2.2) = (0, 0, 0)) ∧
    (∀ X : ℚ × ℚ × ℚ,
      (∀ Y : ℚ × ℚ × ℚ, kksForm sl2Bracket sl2Xi X Y = 0) ↔ (X.2.1 = 0 ∧ X.2.2 = 0)) ∧
    (∀ X Y : ℚ × ℚ × ℚ, inBorel X → inBorel Y →
      inBorel (sl2Bracket X Y) ∧ sl2Xi (sl2Bracket X Y) = 0) ∧
    (∀ X : ℚ × ℚ × ℚ, (∀ Y : ℚ × ℚ × ℚ, kksForm sl2Bracket sl2Xi X Y = 0) → inBorel X) ∧
    (∃ E : ℚ × ℚ × ℚ, inBorel E ∧ ¬(∀ Y : ℚ × ℚ × ℚ, kksForm sl2Bracket sl2Xi E Y = 0)) := by
  have hso3_stab : ∀ u : Fin 3 → ℚ,
      (∀ v : Fin 3 → ℚ, kksForm so3Bracket so3Xi u v = 0) ↔ (u 0 = 0 ∧ u 1 = 0) := by
    intro u
    constructor
    · intro h
      have h0 := h (fun i => if i = 1 then 1 else 0)
      have h1 := h (fun i => if i = 0 then 1 else 0)
      unfold kksForm so3Xi so3Bracket at h0 h1
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0 h1
      constructor
      · calc u 0 = u 0 * 1 - u 1 * 0 := by ring
          _ = 0 := h0
      · calc u 1 = -(u 0 * 0 - u 1 * 1) := by ring
          _ = -0 := by rw [h1]
          _ = 0 := by ring
    · rintro ⟨hu0, hu1⟩ v
      unfold kksForm so3Xi so3Bracket
      rw [hu0, hu1]; ring
  have hsl2_stab : ∀ X : ℚ × ℚ × ℚ,
      (∀ Y : ℚ × ℚ × ℚ, kksForm sl2Bracket sl2Xi X Y = 0) ↔ (X.2.1 = 0 ∧ X.2.2 = 0) := by
    intro X
    constructor
    · intro h
      have h1 := h (0, 0, 1)
      have h2 := h (0, 1, 0)
      unfold kksForm sl2Xi sl2Bracket at h1 h2
      constructor
      · calc X.2.1 = (1 / 2 : ℚ) * (2 * (X.2.1 * 1 - X.2.2 * 0)) := by ring
          _ = (1 / 2 : ℚ) * 0 := by rw [h1]
          _ = 0 := by ring
      · calc X.2.2 = -(1 / 2 : ℚ) * (2 * (X.2.1 * 0 - X.2.2 * 1)) := by ring
          _ = -(1 / 2 : ℚ) * 0 := by rw [h2]
          _ = 0 := by ring
    · rintro ⟨hb, hc⟩ Y
      unfold kksForm sl2Xi sl2Bracket
      rw [hb, hc]; ring
  refine ⟨?_, ?_, hso3_stab, ?_, ?_, ?_, ?_, hsl2_stab, ?_, ?_, ?_⟩
  · intro u
    funext i
    revert i
    refine fin3_elim ?_ ?_ ?_ <;> (unfold so3Bracket; ring)
  · intro u v w
    refine fin3_elim ?_ ?_ ?_ <;> (unfold so3Bracket; ring)
  · intro B hE3 hClosed hIso u hu
    have hw : B (so3Bracket so3E3 u) := hClosed so3E3 u hE3 hu
    have h0 : so3Xi (so3Bracket u (so3Bracket so3E3 u)) = 0 := hIso u (so3Bracket so3E3 u) hu hw
    have hsq : u 0 * u 0 + u 1 * u 1 = 0 := by
      have hcalc : u 0 * u 0 + u 1 * u 1 = so3Xi (so3Bracket u (so3Bracket so3E3 u)) := by
        unfold so3Xi so3Bracket so3E3; ring
      rw [hcalc, h0]
    exact rat_sq_add_sq_eq_zero (u 0) (u 1) hsq
  · intro X Y i j
    revert j; refine fin2_elim ?_ ?_ <;>
    (revert i; refine fin2_elim ?_ ?_) <;>
    (unfold mat2Mul sl2Mat sl2Bracket; ring)
  · intro X
    unfold sl2Bracket
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  · intro X Y Z
    dsimp only
    unfold sl2Bracket
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  · intro X Y hX hY
    unfold inBorel sl2Bracket sl2Xi at *
    rw [hX, hY]
    constructor <;> ring
  · intro X hX
    exact ((hsl2_stab X).mp hX).2
  · refine ⟨(0, 1, 0), rfl, ?_⟩
    intro h
    have h1 := (hsl2_stab (0, 1, 0)).mp h
    exact absurd h1.1 (by decide)

end OMA.P_mo_450038

theorem OMA.solution : type_of% @OMA.S_mo_450038.main :=
  ⟨OMA.P_mo_450038.part1_proof, OMA.P_mo_450038.part2_proof, OMA.P_mo_450038.part3_proof⟩
