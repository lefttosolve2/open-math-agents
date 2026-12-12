import OMAStatements.S_mo_450038
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_450038

theorem p1_450038 : ∀ (G M V : Type)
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
  intro G M V mul one inv actM actV mu xi hA hO hIL hIR hM1 hMm hV1 hVm hmu
  have vinvL : ∀ g v, actV (inv g) (actV g v) = v := by
    intro g v; rw [← hVm, hIL, hV1]
  have vinvR : ∀ g v, actV g (actV (inv g) v) = v := by
    intro g v; rw [← hVm, hIR, hV1]
  have minvL : ∀ g m, actM (inv g) (actM g m) = m := by
    intro g m; rw [← hMm, hIL, hM1]
  have minvR : ∀ g m, actM g (actM (inv g) m) = m := by
    intro g m; rw [← hMm, hIR, hM1]
  refine ⟨?_, ?_⟩
  · intro m eta g h1 h2
    refine ⟨?_, minvR g m, h1⟩
    rw [hmu, h2, ← h1, vinvL]
  · intro m1 m2 eta1 eta2 g1 g2 h1 h2 h3 h4
    constructor
    · rintro ⟨g, hg1, hg2⟩
      refine ⟨mul (inv g2) (mul g g1), ?_, ?_⟩
      · rw [hVm, hVm, h1, hg2, ← h3, vinvL]
      · rw [hMm, hMm, minvR, hg1]
    · rintro ⟨h, hh1, hh2⟩
      refine ⟨mul g2 (mul h (inv g1)), ?_, ?_⟩
      · rw [hMm, hMm, hh2, minvR]
      · rw [hVm, hVm, ← h1, vinvL, hh1, h3]

theorem p2_450038 : ∀ (g : Type) (add : g → g → g) (smul : ℚ → g → g) (bracket : g → g → g) (xi : g → ℚ),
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
  intro g add smul br xi hxa hxs hbl hbr hsl hsr hskew halt hjac
  simp only [kksForm]
  have z0 : ∀ x, xi (smul 0 x) = 0 := by intro x; rw [hxs]; ring
  have sk : ∀ x y, xi (br x y) = - xi (br y x) := by
    intro x y; have := congrArg xi (hskew x y); rw [hxa, z0] at this; linarith
  have jac : ∀ x y z, xi (br (br x y) z) + xi (br (br y z) x) + xi (br (br z x) y) = 0 := by
    intro x y z; have := congrArg xi (hjac x y z); rw [hxa, hxa, z0] at this; exact this
  refine ⟨?_, sk, jac, ?_, ?_, ?_⟩
  · intro x; rw [halt, z0]
  · intro x y hx hy
    refine ⟨?_, ?_, ?_⟩
    · intro w; rw [hbl, hxa, hx, hy]; ring
    · intro c w; rw [hsl, hxs, hx]; ring
    · intro w
      have := jac x y w
      rw [sk (br y w) x, hx, sk (br w x) y, hy] at this; linarith
  · intro x y z hx
    have := jac x y z
    rw [sk (br y z) x, hx] at this
    have e : xi (br y (br z x)) + xi (br y (br x z)) = 0 := by
      have := congrArg (fun t => xi (br y t)) (hskew z x)
      simp only [hbr, hxa, hsr, hxs] at this; linarith
    rw [sk (br z x) y] at this; linarith
  · intro B hB b1 b2 r1 r2 h1 h2 hr1 hr2
    rw [hbl, hbr, hbr, hxa, hxa, hxa, hB b1 b2 h1 h2, hr1 b2, hr1 r2, sk b1 r2, hr2]; ring

theorem p3_450038 : (∀ u : Fin 3 → ℚ, so3Bracket u u = fun _ => 0) ∧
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
  have s2 : ∀ u v : Fin 3 → ℚ, so3Bracket u v 2 = u 0 * v 1 - u 1 * v 0 := fun u v => rfl
  have s0 : ∀ u v : Fin 3 → ℚ, so3Bracket u v 0 = u 1 * v 2 - u 2 * v 1 := fun u v => rfl
  have s1 : ∀ u v : Fin 3 → ℚ, so3Bracket u v 1 = u 2 * v 0 - u 0 * v 2 := fun u v => rfl
  have kk : ∀ X Y : ℚ × ℚ × ℚ, kksForm sl2Bracket sl2Xi X Y = 2 * (X.2.1 * Y.2.2 - X.2.2 * Y.2.1) :=
    fun X Y => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; funext i; fin_cases i <;> simp [s0, s1, s2] <;> ring
  · intro u v w i; fin_cases i <;> simp [s0, s1, s2] <;> ring
  · intro u
    constructor
    · intro h
      have a := h (fun i => if i = 1 then 1 else 0)
      have b := h (fun i => if i = 0 then 1 else 0)
      simp only [kksForm, so3Xi, s2] at a b
      simp at a b
      exact ⟨a, by linarith⟩
    · rintro ⟨h0, h1⟩ v
      simp only [kksForm, so3Xi, s2, h0, h1]; ring
  · intro B hE hbr hxi u hu
    have h1 := hbr u so3E3 hu hE
    have h2 := hxi u _ hu h1
    simp only [so3Xi, s2, s0, s1] at h2
    have e0 : so3E3 0 = 0 := rfl
    have e1 : so3E3 1 = 0 := rfl
    have e2 : so3E3 2 = 1 := rfl
    rw [e0, e1, e2] at h2
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 0 := by linarith
    constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ i j
    fin_cases i <;> fin_cases j <;> simp [mat2Mul, sl2Mat, sl2Bracket] <;> ring
  · rintro ⟨a, b, c⟩; simp only [sl2Bracket, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨a'', b'', c''⟩
    simp only [sl2Bracket, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩
    constructor
    · intro h
      have h1 := h (0, 0, 1)
      have h2 := h (0, 1, 0)
      rw [kk] at h1 h2
      simp at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ Y; rw [kk]; simp only at h1 h2; rw [h1, h2]; ring
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ hX hY
    simp only [inBorel] at hX hY
    simp only [inBorel, sl2Bracket, sl2Xi, hX, hY]; constructor <;> ring
  · intro X h
    have h2 := h (0, 1, 0)
    rw [kk] at h2; simp at h2; exact h2
  · refine ⟨(0, 1, 0), rfl, ?_⟩
    intro h
    have := h (0, 0, 1)
    rw [kk] at this; norm_num at this

end OMA.S_mo_450038

theorem OMA.solution : type_of% @OMA.S_mo_450038.main :=
  ⟨OMA.S_mo_450038.p1_450038, OMA.S_mo_450038.p2_450038, OMA.S_mo_450038.p3_450038⟩
