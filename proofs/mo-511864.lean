import OMAStatements.S_mo_511864

/-!
# Picard group of semi-local or finite semirings

Disproof: there exists a 10-element finite (hence semi-local) commutative
semiring `S10` with nontrivial Picard group.

Specifically, `S10` is the subsemiring of `Bool[Z/2Z] × Bool × Bool` consisting
of `((c0, c1), p, q)` such that `(p = true ∨ q = true) → c0 = true`.
For `a = ((true, false), true, false)`, `b = ((false, true), false, false)`,
`d = ((true, false), false, true)`, we have `a + d = 1` and `a * d = b * b`.
The image `M ⊆ S10 × S10` of the symmetric idempotent matrix `[[a, b], [b, d]]`
satisfies `M ⊗[S10] M ≃ₗ[S10] S10`, so `M` is invertible, but `M ≃ₗ[S10] S10`
would yield a rank-1 factorization `v_i * u_j = E_{ij}` in `S10`, which does
not exist.
-/
namespace OMA.P_mo_511864

open TensorProduct

private structure S10 where
  c0 : Bool
  c1 : Bool
  p : Bool
  q : Bool
  ok : (p = true ∨ q = true) → c0 = true
  deriving DecidableEq

namespace S10

private theorem ext {x y : S10} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact ⟨h0, h1, hp, hq⟩

private def zero : S10 := ⟨false, false, false, false, by decide⟩
private def one : S10 := ⟨true, false, true, true, by decide⟩

private def add (x y : S10) : S10 :=
  ⟨x.c0 || y.c0, x.c1 || y.c1, x.p || y.p, x.q || y.q, by
    intro h
    rcases x with ⟨xc0, xc1, xp, xq, xok⟩
    rcases y with ⟨yc0, yc1, yp, yq, yok⟩
    cases xp <;> cases xq <;> cases yp <;> cases yq <;> simp_all⟩

private def mul (x y : S10) : S10 :=
  ⟨(x.c0 && y.c0) || (x.c1 && y.c1), (x.c0 && y.c1) || (x.c1 && y.c0),
    x.p && y.p, x.q && y.q, by
    intro h
    rcases x with ⟨xc0, xc1, xp, xq, xok⟩
    rcases y with ⟨yc0, yc1, yp, yq, yok⟩
    cases xp <;> cases xq <;> cases yp <;> cases yq <;> simp_all⟩

private instance : Zero S10 := ⟨zero⟩
private instance : One S10 := ⟨one⟩
private instance : Add S10 := ⟨add⟩
private instance : Mul S10 := ⟨mul⟩

private instance : CommSemiring S10 where
  zero := zero
  one := one
  add := add
  mul := mul
  nsmul := nsmulRec
  npow := npowRec
  add_assoc x y z := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩; rcases y with ⟨yc0, yc1, yp, yq, _⟩
    rcases z with ⟨zc0, zc1, zp, zq, _⟩
    apply S10.ext
    · cases xc0 <;> cases yc0 <;> cases zc0 <;> rfl
    · cases xc1 <;> cases yc1 <;> cases zc1 <;> rfl
    · cases xp <;> cases yp <;> cases zp <;> rfl
    · cases xq <;> cases yq <;> cases zq <;> rfl
  zero_add x := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩
    apply S10.ext
    · cases xc0 <;> rfl
    · cases xc1 <;> rfl
    · cases xp <;> rfl
    · cases xq <;> rfl
  add_zero x := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩
    apply S10.ext
    · cases xc0 <;> rfl
    · cases xc1 <;> rfl
    · cases xp <;> rfl
    · cases xq <;> rfl
  add_comm x y := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩; rcases y with ⟨yc0, yc1, yp, yq, _⟩
    apply S10.ext
    · cases xc0 <;> cases yc0 <;> rfl
    · cases xc1 <;> cases yc1 <;> rfl
    · cases xp <;> cases yp <;> rfl
    · cases xq <;> cases yq <;> rfl
  left_distrib x y z := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩; rcases y with ⟨yc0, yc1, yp, yq, _⟩
    rcases z with ⟨zc0, zc1, zp, zq, _⟩
    apply S10.ext
    · cases xc0 <;> cases xc1 <;> cases yc0 <;> cases yc1 <;> cases zc0 <;> cases zc1 <;> rfl
    · cases xc0 <;> cases xc1 <;> cases yc0 <;> cases yc1 <;> cases zc0 <;> cases zc1 <;> rfl
    · cases xp <;> cases yp <;> cases zp <;> rfl
    · cases xq <;> cases yq <;> cases zq <;> rfl
  right_distrib x y z := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩; rcases y with ⟨yc0, yc1, yp, yq, _⟩
    rcases z with ⟨zc0, zc1, zp, zq, _⟩
    apply S10.ext
    · cases xc0 <;> cases xc1 <;> cases yc0 <;> cases yc1 <;> cases zc0 <;> cases zc1 <;> rfl
    · cases xc0 <;> cases xc1 <;> cases yc0 <;> cases yc1 <;> cases zc0 <;> cases zc1 <;> rfl
    · cases xp <;> cases yp <;> cases zp <;> rfl
    · cases xq <;> cases yq <;> cases zq <;> rfl
  zero_mul x := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩
    apply S10.ext
    · cases xc0 <;> cases xc1 <;> rfl
    · cases xc0 <;> cases xc1 <;> rfl
    · cases xp <;> rfl
    · cases xq <;> rfl
  mul_zero x := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩
    apply S10.ext
    · cases xc0 <;> cases xc1 <;> rfl
    · cases xc0 <;> cases xc1 <;> rfl
    · cases xp <;> rfl
    · cases xq <;> rfl
  mul_assoc x y z := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩; rcases y with ⟨yc0, yc1, yp, yq, _⟩
    rcases z with ⟨zc0, zc1, zp, zq, _⟩
    apply S10.ext
    · cases xc0 <;> cases xc1 <;> cases yc0 <;> cases yc1 <;> cases zc0 <;> cases zc1 <;> rfl
    · cases xc0 <;> cases xc1 <;> cases yc0 <;> cases yc1 <;> cases zc0 <;> cases zc1 <;> rfl
    · cases xp <;> cases yp <;> cases zp <;> rfl
    · cases xq <;> cases yq <;> cases zq <;> rfl
  one_mul x := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩
    apply S10.ext
    · cases xc0 <;> cases xc1 <;> rfl
    · cases xc0 <;> cases xc1 <;> rfl
    · cases xp <;> rfl
    · cases xq <;> rfl
  mul_one x := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩
    apply S10.ext
    · cases xc0 <;> cases xc1 <;> rfl
    · cases xc0 <;> cases xc1 <;> rfl
    · cases xp <;> rfl
    · cases xq <;> rfl
  mul_comm x y := by
    rcases x with ⟨xc0, xc1, xp, xq, _⟩; rcases y with ⟨yc0, yc1, yp, yq, _⟩
    apply S10.ext
    · cases xc0 <;> cases xc1 <;> cases yc0 <;> cases yc1 <;> rfl
    · cases xc0 <;> cases xc1 <;> cases yc0 <;> cases yc1 <;> rfl
    · cases xp <;> cases yp <;> rfl
    · cases xq <;> cases yq <;> rfl

private instance : Finite S10 :=
  Finite.of_injective (fun x : S10 => (x.c0, x.c1, x.p, x.q)) fun x y h => by
    have h0 : x.c0 = y.c0 := congrArg Prod.fst h
    have h1 : x.c1 = y.c1 := congrArg (fun t => t.2.1) h
    have hp : x.p = y.p := congrArg (fun t => t.2.2.1) h
    have hq : x.q = y.q := congrArg (fun t => t.2.2.2) h
    exact S10.ext h0 h1 hp hq

private instance : Finite (MaximalSpectrum S10) :=
  Finite.of_injective (fun m : MaximalSpectrum S10 => (m.asIdeal : Set S10)) fun m n h => by
    exact MaximalSpectrum.ext (SetLike.coe_injective h)

private def a : S10 := ⟨true, false, true, false, by decide⟩
private def b : S10 := ⟨false, true, false, false, by decide⟩
private def d : S10 := ⟨true, false, false, true, by decide⟩

private theorem a_add_d : a + d = 1 := rfl
private theorem a_mul_d : a * d = b * b := rfl
private theorem aa_add_bb : a * a + b * b = a := rfl
private theorem ab_add_bd : a * b + b * d = b := rfl
private theorem bb_add_dd : b * b + d * d = d := rfl

private def E : (S10 × S10) →ₗ[S10] (S10 × S10) where
  toFun v := (a * v.1 + b * v.2, b * v.1 + d * v.2)
  map_add' v w := by ext <;> dsimp <;> ring
  map_smul' r v := by ext <;> dsimp <;> ring

private theorem E_idem (v : S10 × S10) : E (E v) = E v := by
  rcases v with ⟨x, y⟩
  ext
  · dsimp [E]
    calc a * (a * x + b * y) + b * (b * x + d * y)
        = (a * a + b * b) * x + (a * b + b * d) * y := by ring
      _ = a * x + b * y := by rw [aa_add_bb, ab_add_bd]
  · dsimp [E]
    calc b * (a * x + b * y) + d * (b * x + d * y)
        = (a * b + b * d) * x + (b * b + d * d) * y := by ring
      _ = b * x + d * y := by rw [ab_add_bd, bb_add_dd]

private abbrev M : Submodule S10 (S10 × S10) := LinearMap.range E

private theorem mem_M_fix (x : M) :
    a * x.1.1 + b * x.1.2 = x.1.1 ∧ b * x.1.1 + d * x.1.2 = x.1.2 := by
  rcases x with ⟨v, ⟨w, rfl⟩⟩
  have h := E_idem w
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private def e1 : M := ⟨(a, b), ⟨(1, 0), by ext <;> simp [E]⟩⟩
private def e2 : M := ⟨(b, d), ⟨(0, 1), by ext <;> simp [E]⟩⟩

private theorem b_smul_e1 : b • e1 = a • e2 := by
  apply Subtype.ext; ext
  · change b * a = a * b; ring
  · change b * b = a * d; exact a_mul_d.symm

private theorem d_smul_e1 : d • e1 = b • e2 := by
  apply Subtype.ext; ext
  · change d * a = b * b; rw [mul_comm]; exact a_mul_d
  · change d * b = b * d; ring

private theorem eq_lincomb (x : M) : x = x.1.1 • e1 + x.1.2 • e2 := by
  have ⟨h1, h2⟩ := mem_M_fix x
  apply Subtype.ext; ext
  · change x.1.1 = x.1.1 * a + x.1.2 * b
    rw [mul_comm x.1.1 a, mul_comm x.1.2 b, h1]
  · change x.1.2 = x.1.1 * b + x.1.2 * d
    rw [mul_comm x.1.1 b, mul_comm x.1.2 d, h2]

private noncomputable def u0 : M ⊗[S10] M := e1 ⊗ₜ[S10] e1 + e2 ⊗ₜ[S10] e2

private theorem t11 : e1 ⊗ₜ[S10] e1 = a • u0 := by
  calc e1 ⊗ₜ[S10] e1
      = (1 : S10) • (e1 ⊗ₜ[S10] e1) := (one_smul _ _).symm
    _ = (a + d) • (e1 ⊗ₜ[S10] e1) := by rw [a_add_d]
    _ = a • (e1 ⊗ₜ[S10] e1) + d • (e1 ⊗ₜ[S10] e1) := add_smul _ _ _
    _ = a • (e1 ⊗ₜ[S10] e1) + (d • e1) ⊗ₜ[S10] e1 := by rw [← TensorProduct.smul_tmul']
    _ = a • (e1 ⊗ₜ[S10] e1) + (b • e2) ⊗ₜ[S10] e1 := by rw [d_smul_e1]
    _ = a • (e1 ⊗ₜ[S10] e1) + e2 ⊗ₜ[S10] (b • e1) := by rw [TensorProduct.smul_tmul]
    _ = a • (e1 ⊗ₜ[S10] e1) + e2 ⊗ₜ[S10] (a • e2) := by rw [b_smul_e1]
    _ = a • (e1 ⊗ₜ[S10] e1) + a • (e2 ⊗ₜ[S10] e2) := by rw [TensorProduct.tmul_smul]
    _ = a • u0 := by rw [← smul_add]; rfl

private theorem t12 : e1 ⊗ₜ[S10] e2 = b • u0 := by
  calc e1 ⊗ₜ[S10] e2
      = (1 : S10) • (e1 ⊗ₜ[S10] e2) := (one_smul _ _).symm
    _ = (a + d) • (e1 ⊗ₜ[S10] e2) := by rw [a_add_d]
    _ = a • (e1 ⊗ₜ[S10] e2) + d • (e1 ⊗ₜ[S10] e2) := add_smul _ _ _
    _ = e1 ⊗ₜ[S10] (a • e2) + (d • e1) ⊗ₜ[S10] e2 := by
        rw [← TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    _ = e1 ⊗ₜ[S10] (b • e1) + (b • e2) ⊗ₜ[S10] e2 := by rw [← b_smul_e1, d_smul_e1]
    _ = b • (e1 ⊗ₜ[S10] e1) + b • (e2 ⊗ₜ[S10] e2) := by
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    _ = b • u0 := by rw [← smul_add]; rfl

private theorem t21 : e2 ⊗ₜ[S10] e1 = b • u0 := by
  calc e2 ⊗ₜ[S10] e1
      = (1 : S10) • (e2 ⊗ₜ[S10] e1) := (one_smul _ _).symm
    _ = (a + d) • (e2 ⊗ₜ[S10] e1) := by rw [a_add_d]
    _ = a • (e2 ⊗ₜ[S10] e1) + d • (e2 ⊗ₜ[S10] e1) := add_smul _ _ _
    _ = (a • e2) ⊗ₜ[S10] e1 + e2 ⊗ₜ[S10] (d • e1) := by
        rw [TensorProduct.smul_tmul', ← TensorProduct.tmul_smul]
    _ = (b • e1) ⊗ₜ[S10] e1 + e2 ⊗ₜ[S10] (b • e2) := by rw [← b_smul_e1, d_smul_e1]
    _ = b • (e1 ⊗ₜ[S10] e1) + b • (e2 ⊗ₜ[S10] e2) := by
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    _ = b • u0 := by rw [← smul_add]; rfl

private theorem t22 : e2 ⊗ₜ[S10] e2 = d • u0 := by
  calc e2 ⊗ₜ[S10] e2
      = (1 : S10) • (e2 ⊗ₜ[S10] e2) := (one_smul _ _).symm
    _ = (a + d) • (e2 ⊗ₜ[S10] e2) := by rw [a_add_d]
    _ = a • (e2 ⊗ₜ[S10] e2) + d • (e2 ⊗ₜ[S10] e2) := add_smul _ _ _
    _ = (a • e2) ⊗ₜ[S10] e2 + d • (e2 ⊗ₜ[S10] e2) := by rw [← TensorProduct.smul_tmul']
    _ = (b • e1) ⊗ₜ[S10] e2 + d • (e2 ⊗ₜ[S10] e2) := by rw [← b_smul_e1]
    _ = e1 ⊗ₜ[S10] (b • e2) + d • (e2 ⊗ₜ[S10] e2) := by rw [TensorProduct.smul_tmul]
    _ = e1 ⊗ₜ[S10] (d • e1) + d • (e2 ⊗ₜ[S10] e2) := by rw [← d_smul_e1]
    _ = d • (e1 ⊗ₜ[S10] e1) + d • (e2 ⊗ₜ[S10] e2) := by rw [TensorProduct.tmul_smul]
    _ = d • u0 := by rw [← smul_add]; rfl

private noncomputable def phi : M ⊗[S10] M →ₗ[S10] S10 :=
  TensorProduct.lift <| LinearMap.mk₂ S10
    (fun x y : M => x.1.1 * y.1.1 + x.1.2 * y.1.2)
    (fun x1 x2 y => by change (x1.1.1 + x2.1.1) * y.1.1 + (x1.1.2 + x2.1.2) * y.1.2 = _; ring)
    (fun r x y => by change (r * x.1.1) * y.1.1 + (r * x.1.2) * y.1.2 = _; ring)
    (fun x y1 y2 => by change x.1.1 * (y1.1.1 + y2.1.1) + x.1.2 * (y1.1.2 + y2.1.2) = _; ring)
    (fun r x y => by change x.1.1 * (r * y.1.1) + x.1.2 * (r * y.1.2) = _; ring)

private noncomputable def psi : S10 →ₗ[S10] M ⊗[S10] M :=
  LinearMap.toSpanSingleton S10 (M ⊗[S10] M) u0

private theorem phi_psi (r : S10) : phi (psi r) = r := by
  have h1 : phi u0 = 1 := by
    simp only [u0, map_add, phi, TensorProduct.lift.tmul, LinearMap.mk₂_apply, e1, e2]
    calc (a * a + b * b) + (b * b + d * d) = a + d := by rw [aa_add_bb, bb_add_dd]
      _ = 1 := a_add_d
  change phi (r • u0) = r
  rw [map_smul, h1, smul_eq_mul, mul_one]

private theorem psi_phi (t : M ⊗[S10] M) : psi (phi t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t1 t2 ih1 ih2 => rw [map_add, map_add, ih1, ih2]
  | tmul x y =>
    have hx := eq_lincomb x
    have hy := eq_lincomb y
    have ⟨hy1, hy2⟩ := mem_M_fix y
    have hxy : x ⊗ₜ[S10] y = (x.1.1 * y.1.1 + x.1.2 * y.1.2) • u0 := by
      conv_lhs => rw [hx, hy]
      rw [TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.add_tmul,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
        ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
        t11, t12, t21, t22]
      simp only [smul_smul, ← add_smul]
      congr 1
      calc y.1.1 * (x.1.1 * a) + y.1.1 * (x.1.2 * b) +
            (y.1.2 * (x.1.1 * b) + y.1.2 * (x.1.2 * d))
          = x.1.1 * (a * y.1.1 + b * y.1.2) + x.1.2 * (b * y.1.1 + d * y.1.2) := by ring
        _ = x.1.1 * y.1.1 + x.1.2 * y.1.2 := by rw [hy1, hy2]
    change (x.1.1 * y.1.1 + x.1.2 * y.1.2) • u0 = x ⊗ₜ[S10] y
    exact hxy.symm

private noncomputable def mulEquiv : M ⊗[S10] M ≃ₗ[S10] S10 :=
  LinearEquiv.ofLinearMap phi psi
    (LinearMap.ext phi_psi)
    (LinearMap.ext psi_phi)

private instance : Module.Invertible S10 M := Module.Invertible.right mulEquiv

private theorem no_factor (u1 u2 v1 v2 : S10)
    (h11 : v1 * u1 = a) (h12 : v1 * u2 = b) (_h21 : v2 * u1 = b) (h22 : v2 * u2 = d) :
    False := by
  have h11p : (v1 * u1).p = true := by rw [h11]; rfl
  have h22q : (v2 * u2).q = true := by rw [h22]; rfl
  have h12c0 : (v1 * u2).c0 = false := by rw [h12]; rfl
  have hv1p : v1.p = true := (Bool.and_eq_true _ _ |>.mp h11p).1
  have hu2q : u2.q = true := (Bool.and_eq_true _ _ |>.mp h22q).2
  have hv1c0 : v1.c0 = true := v1.ok (Or.inl hv1p)
  have hu2c0 : u2.c0 = true := u2.ok (Or.inr hu2q)
  have : (v1 * u2).c0 = true := by
    change ((v1.c0 && u2.c0) || (v1.c1 && u2.c1)) = true
    rw [hv1c0, hu2c0]; rfl
  rw [this] at h12c0
  exact Bool.noConfusion h12c0

end S10

theorem disproof_aux : ¬ (∀ (R : Type) [CommSemiring R], Finite (MaximalSpectrum R) →
    Subsingleton (CommRing.Pic R)) := by
  intro h
  have : Subsingleton (CommRing.Pic S10) := h S10 inferInstance
  have : Module.Free S10 S10.M :=
    CommRing.Pic.subsingleton_iffₛ.mp inferInstance S10.M inferInstance
  obtain ⟨f⟩ := Module.Invertible.free_iff_linearEquiv.mp ‹Module.Free S10 S10.M›
  let u := f.symm 1
  let v1 := f S10.e1
  let v2 := f S10.e2
  have hv1 : v1 • u = S10.e1 := by
    show f S10.e1 • f.symm 1 = S10.e1
    rw [← map_smul, smul_eq_mul, mul_one, f.symm_apply_apply]
  have hv2 : v2 • u = S10.e2 := by
    show f S10.e2 • f.symm 1 = S10.e2
    rw [← map_smul, smul_eq_mul, mul_one, f.symm_apply_apply]
  exact S10.no_factor u.1.1 u.1.2 v1 v2
    (congrArg (fun x : S10.M => x.1.1) hv1)
    (congrArg (fun x : S10.M => x.1.2) hv1)
    (congrArg (fun x : S10.M => x.1.1) hv2)
    (congrArg (fun x : S10.M => x.1.2) hv2)

end OMA.P_mo_511864

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511864.main) :=
  OMA.P_mo_511864.disproof_aux
