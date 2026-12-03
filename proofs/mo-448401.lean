import OMAStatements.S_mo_448401
import Mathlib

namespace D8Heisenberg

structure Datum (G : Type) [Group G] where
  e : G ≃ ℤ × ℤ × ℤ
  mul : ∀ g h : G, e (g * h) =
    ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1,
      (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1)

namespace Datum

variable {G : Type} [Group G] (D : Datum G)

def x (g : G) : ℤ := (D.e g).1
def y (g : G) : ℤ := (D.e g).2.1
def z (g : G) : ℤ := (D.e g).2.2
def elt (a b c : ℤ) : G := D.e.symm (a, b, c)

@[simp] theorem x_at (a b c : ℤ) : D.x (D.elt a b c) = a := by simp [x, elt]
@[simp] theorem y_at (a b c : ℤ) : D.y (D.elt a b c) = b := by simp [y, elt]
@[simp] theorem z_at (a b c : ℤ) : D.z (D.elt a b c) = c := by simp [z, elt]

@[simp] theorem x_mul (g h : G) : D.x (g * h) = D.x g + D.x h :=
  congrArg Prod.fst (D.mul g h)
@[simp] theorem y_mul (g h : G) : D.y (g * h) = D.y g + D.y h :=
  congrArg (fun a : ℤ × ℤ × ℤ => a.2.1) (D.mul g h)
@[simp] theorem z_mul (g h : G) : D.z (g * h) = D.z g + D.z h + D.x g * D.y h :=
  congrArg (fun a : ℤ × ℤ × ℤ => a.2.2) (D.mul g h)

@[simp] theorem x_one : D.x 1 = 0 := by
  have h := D.x_mul 1 1
  simp only [one_mul] at h
  linarith
@[simp] theorem y_one : D.y 1 = 0 := by
  have h := D.y_mul 1 1
  simp only [one_mul] at h
  linarith
@[simp] theorem z_one : D.z 1 = 0 := by
  have h := D.z_mul 1 1
  simp only [one_mul, x_one, y_one, mul_zero, add_zero] at h
  linarith

theorem coord_ext {g h : G} (hx : D.x g = D.x h) (hy : D.y g = D.y h)
    (hz : D.z g = D.z h) : g = h := by
  apply D.e.injective
  exact Prod.ext hx (Prod.ext hy hz)

@[simp] theorem at_zero : D.elt 0 0 0 = 1 :=
  D.coord_ext (by simp) (by simp) (by simp)

@[simp] theorem x_inv (g : G) : D.x g⁻¹ = -D.x g := by
  have h := D.x_mul g g⁻¹
  simp only [mul_inv_cancel, x_one] at h
  linarith
@[simp] theorem y_inv (g : G) : D.y g⁻¹ = -D.y g := by
  have h := D.y_mul g g⁻¹
  simp only [mul_inv_cancel, y_one] at h
  linarith
@[simp] theorem z_inv (g : G) : D.z g⁻¹ = -D.z g + D.x g * D.y g := by
  have h := D.z_mul g g⁻¹
  simp only [mul_inv_cancel, z_one, y_inv] at h
  nlinarith

def axis (a b c : ℤ) (h : a * b = 0) : Multiplicative ℤ →* G where
  toFun n := D.elt (n.toAdd * a) (n.toAdd * b) (n.toAdd * c)
  map_one' := by simp
  map_mul' := by
    intro m n
    have hc : (m.toAdd * a) * (n.toAdd * b) = 0 := by
      calc _ = (m.toAdd * n.toAdd) * (a * b) := by ring
           _ = 0 := by rw [h, mul_zero]
    apply D.coord_ext
    · simp; ring
    · simp; ring
    · simp only [z_at, toAdd_mul, z_mul, x_at, y_at, hc, add_zero]
      ring

theorem axis_zpow (a b c : ℤ) (h : a * b = 0) (n : ℤ) :
    (D.elt a b c) ^ n = D.elt (n * a) (n * b) (n * c) := by
  have hn : (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd n := by
    rw [← ofAdd_zsmul]
    simp
  have he := (D.axis a b c h).map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  simpa [hn, axis] using he.symm

def u : G := D.elt 1 0 0
def v : G := D.elt 0 1 0
def w : G := D.elt 0 0 1
def comm (g h : G) : G := g * h * g⁻¹ * h⁻¹

@[simp] theorem x_comm (g h : G) : D.x (comm g h) = 0 := by
  simp only [comm, x_mul, x_inv]
  ring
@[simp] theorem y_comm (g h : G) : D.y (comm g h) = 0 := by
  simp only [comm, y_mul, y_inv]
  ring
theorem z_comm (g h : G) : D.z (comm g h) = D.x g * D.y h - D.x h * D.y g := by
  simp only [comm, z_mul, x_mul, y_mul, z_inv, x_inv, y_inv]
  ring

theorem comm_uv : comm D.u D.v = D.w := by
  apply D.coord_ext
  · simp [w]
  · simp [w]
  · simp [z_comm, u, v, w]

theorem map_comm (r : G →* G) (g h : G) : r (comm g h) = comm (r g) (r h) := by
  simp [comm]

theorem decomposition (g : G) :
    g = D.u ^ D.x g * D.v ^ D.y g * D.w ^ (D.z g - D.x g * D.y g) := by
  apply D.coord_ext
  · simp [u, v, w, axis_zpow]
  · simp [u, v, w, axis_zpow]
  · simp [u, v, w, axis_zpow]

theorem central_eq {g : G} (hx : D.x g = 0) (hy : D.y g = 0) : g = D.w ^ D.z g := by
  calc
    g = D.u ^ D.x g * D.v ^ D.y g * D.w ^ (D.z g - D.x g * D.y g) := D.decomposition g
    _ = D.w ^ D.z g := by rw [hx, hy]; simp

theorem center_map_x (r : G →* G) : D.x (r D.w) = 0 := by
  rw [← D.comm_uv, map_comm]
  simp
theorem center_map_y (r : G →* G) : D.y (r D.w) = 0 := by
  rw [← D.comm_uv, map_comm]
  simp

end Datum
end D8Heisenberg


namespace D8Heisenberg

theorem trace_one_of_projection (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hi : A * A = A) (hd : A.det = 0) (hn : A ≠ 0) : A.trace = 1 := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hi
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hi
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hi
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hi
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  simp only [Matrix.det_fin_two] at hd
  have htrace : A.trace = A 0 0 + A 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.diag]
  have hpoint (i j : Fin 2) : (A.trace - 1) * A i j = 0 := by
    rw [htrace]
    fin_cases i <;> fin_cases j
    · change (A 0 0 + A 1 1 - 1) * A 0 0 = 0
      nlinarith
    · change (A 0 0 + A 1 1 - 1) * A 0 1 = 0
      nlinarith
    · change (A 0 0 + A 1 1 - 1) * A 1 0 = 0
      nlinarith
    · change (A 0 0 + A 1 1 - 1) * A 1 1 = 0
      nlinarith
  by_contra ht
  have ht' : A.trace - 1 ≠ 0 := sub_ne_zero.mpr ht
  apply hn
  ext i j
  exact (mul_eq_zero.mp (hpoint i j)).resolve_left ht'

theorem compare_projection (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.trace = 1) (hB : B.trace = 1) (hBA : B * A = A) : A * B = B := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hBA
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hBA
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hBA
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hBA
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag] at hA hB
  have ha : A 1 1 = 1 - A 0 0 := by linarith
  have hb : B 1 1 = 1 - B 0 0 := by linarith
  simp only [ha, hb] at h00 h01 h10 h11
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change A 0 0 * B 0 0 + A 0 1 * B 1 0 = B 0 0
    nlinarith
  · change A 0 0 * B 0 1 + A 0 1 * B 1 1 = B 0 1
    rw [hb]
    nlinarith
  · change A 1 0 * B 0 0 + A 1 1 * B 1 0 = B 1 0
    rw [ha]
    nlinarith
  · change A 1 0 * B 0 1 + A 1 1 * B 1 1 = B 1 1
    rw [ha, hb]
    nlinarith

end D8Heisenberg

namespace D8Heisenberg.Datum

variable {G : Type} [Group G] (D : D8Heisenberg.Datum G)

def xHom : G →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (D.x g)
  map_one' := by simp
  map_mul' := by intro a b; simp

def yHom : G →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (D.y g)
  map_one' := by simp
  map_mul' := by intro a b; simp

@[simp] theorem x_zpow (g : G) (n : ℤ) : D.x (g ^ n) = n * D.x g := by
  have h := congrArg Multiplicative.toAdd ((D.xHom).map_zpow g n)
  simpa [xHom, toAdd_zpow] using h

@[simp] theorem y_zpow (g : G) (n : ℤ) : D.y (g ^ n) = n * D.y g := by
  have h := congrArg Multiplicative.toAdd ((D.yHom).map_zpow g n)
  simpa [yHom, toAdd_zpow] using h

@[simp] theorem w_zpow (n : ℤ) : D.w ^ n = D.elt 0 0 n := by
  simpa [w] using D.axis_zpow 0 0 1 (by decide) n

def mat (r : G →* G) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![D.x (r D.u), D.x (r D.v); D.y (r D.u), D.y (r D.v)]

theorem x_image (r : G →* G) (g : G) :
    D.x (r g) = D.x (r D.u) * D.x g + D.x (r D.v) * D.y g := by
  have h := congrArg (fun a => D.x (r a)) (D.decomposition g)
  simp only [map_mul, map_zpow, x_mul, x_zpow, center_map_x, mul_zero, add_zero] at h
  calc
    _ = D.x g * D.x (r D.u) + D.y g * D.x (r D.v) := h
    _ = _ := by ring

theorem y_image (r : G →* G) (g : G) :
    D.y (r g) = D.y (r D.u) * D.x g + D.y (r D.v) * D.y g := by
  have h := congrArg (fun a => D.y (r a)) (D.decomposition g)
  simp only [map_mul, map_zpow, y_mul, y_zpow, center_map_y, mul_zero, add_zero] at h
  calc
    _ = D.x g * D.y (r D.u) + D.y g * D.y (r D.v) := h
    _ = _ := by ring

theorem mat_comp (r s : G →* G) : D.mat (r.comp s) = D.mat r * D.mat s := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [mat, Matrix.mul_apply, Fin.sum_univ_two] using D.x_image r (s D.u)
  · simpa [mat, Matrix.mul_apply, Fin.sum_univ_two] using D.x_image r (s D.v)
  · simpa [mat, Matrix.mul_apply, Fin.sum_univ_two] using D.y_image r (s D.u)
  · simpa [mat, Matrix.mul_apply, Fin.sum_univ_two] using D.y_image r (s D.v)

theorem map_w (r : G →* G) : r D.w = D.w ^ (D.mat r).det := by
  calc
    r D.w = D.w ^ D.z (r D.w) := D.central_eq (D.center_map_x r) (D.center_map_y r)
    _ = D.w ^ (D.mat r).det := by
      congr 1
      rw [← D.comm_uv, map_comm, D.z_comm]
      simp [mat, Matrix.det_fin_two]

theorem mat_idempotent (r : G →* G) (hi : ∀ g, r (r g) = r g) :
    D.mat r * D.mat r = D.mat r := by
  rw [← D.mat_comp]
  congr 1
  ext g
  exact hi g

theorem mat_one_of_det_one (r : G →* G) (hi : ∀ g, r (r g) = r g)
    (hd : (D.mat r).det = 1) : D.mat r = 1 := by
  let A := D.mat r
  have hA := D.mat_idempotent r hi
  change A * A = A at hA
  change A.det = 1 at hd
  calc
    A = 1 * A := (one_mul A).symm
    _ = (A.adjugate * A) * A := by rw [Matrix.adjugate_mul, hd, one_smul]
    _ = A.adjugate * (A * A) := mul_assoc _ _ _
    _ = A.adjugate * A := by rw [hA]
    _ = 1 := by rw [Matrix.adjugate_mul, hd, one_smul]

theorem id_of_det_one (r : G →* G) (hi : ∀ g, r (r g) = r g)
    (hd : (D.mat r).det = 1) : ∀ g, r g = g := by
  have hA := D.mat_one_of_det_one r hi hd
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hA
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hA
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hA
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hA
  simp [mat] at h00 h01 h10 h11
  have hx (g : G) : D.x (r g) = D.x g := by rw [D.x_image, h00, h01]; ring
  have hy (g : G) : D.y (r g) = D.y g := by rw [D.y_image, h10, h11]; ring
  have hw : r D.w = D.w := by rw [D.map_w, hd, zpow_one]
  intro g
  have hcx : D.x (r g * g⁻¹) = 0 := by simp [hx]
  have hcy : D.y (r g * g⁻¹) = 0 := by simp [hy]
  have hcfix : r (r g * g⁻¹) = r g * g⁻¹ := by
    have he := D.central_eq hcx hcy
    calc
      r (r g * g⁻¹) = r (D.w ^ D.z (r g * g⁻¹)) := congrArg r he
      _ = D.w ^ D.z (r g * g⁻¹) := by rw [map_zpow, hw]
      _ = r g * g⁻¹ := he.symm
  have hkill : r (r g * g⁻¹) = 1 := by simp [hi]
  exact mul_inv_eq_one.mp (hcfix.symm.trans hkill)

theorem det_zero_of_proper (H : Subgroup G) (hp : H < ⊤) (r : G →* G)
    (hrange : ∀ g, r g ∈ H) (hfix : ∀ g ∈ H, r g = g) : (D.mat r).det = 0 := by
  have hi (g : G) : r (r g) = r g := hfix _ (hrange g)
  have hidem := congrArg Matrix.det (D.mat_idempotent r hi)
  rw [Matrix.det_mul] at hidem
  have hprod : (D.mat r).det * ((D.mat r).det - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with hz | ho
  · exact hz
  · have hdet : (D.mat r).det = 1 := by linarith
    have hr := D.id_of_det_one r hi hdet
    have htop : ⊤ ≤ H := by
      intro g _
      rw [← hr g]
      exact hrange g
    exact False.elim ((not_le_of_gt hp) htop)

theorem center_trivial (H : Subgroup G) (hp : H < ⊤) (r : G →* G)
    (hrange : ∀ g, r g ∈ H) (hfix : ∀ g ∈ H, r g = g)
    {g : G} (hg : g ∈ H) (hx : D.x g = 0) (hy : D.y g = 0) : g = 1 := by
  have hw : r D.w = 1 := by rw [D.map_w, D.det_zero_of_proper H hp r hrange hfix, zpow_zero]
  have hrg : r g = 1 := by
    calc
      r g = r (D.w ^ D.z g) := congrArg r (D.central_eq hx hy)
      _ = 1 := by rw [map_zpow, hw, one_zpow]
  rw [hfix g hg] at hrg
  exact hrg

end D8Heisenberg.Datum

namespace D8Heisenberg.Datum

variable {G : Type} [Group G] (D : D8Heisenberg.Datum G)

theorem xy_same (r s : G →* G) (hm : D.mat r = D.mat s) (g : G) :
    D.x (r g) = D.x (s g) ∧ D.y (r g) = D.y (s g) := by
  have h00 : D.x (r D.u) = D.x (s D.u) := by
    simpa [mat] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hm
  have h01 : D.x (r D.v) = D.x (s D.v) := by
    simpa [mat] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hm
  have h10 : D.y (r D.u) = D.y (s D.u) := by
    simpa [mat] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hm
  have h11 : D.y (r D.v) = D.y (s D.v) := by
    simpa [mat] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hm
  constructor
  · rw [D.x_image r g, D.x_image s g, h00, h01]
  · rw [D.y_image r g, D.y_image s g, h10, h11]

theorem xy_zero (r : G →* G) (hm : D.mat r = 0) (g : G) :
    D.x (r g) = 0 ∧ D.y (r g) = 0 := by
  have h00 : D.x (r D.u) = 0 := by
    simpa [mat] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hm
  have h01 : D.x (r D.v) = 0 := by
    simpa [mat] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hm
  have h10 : D.y (r D.u) = 0 := by
    simpa [mat] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hm
  have h11 : D.y (r D.v) = 0 := by
    simpa [mat] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hm
  constructor
  · rw [D.x_image r g, h00, h01]; ring
  · rw [D.y_image r g, h10, h11]; ring

theorem no_chain (D : D8Heisenberg.Datum G) (H₁ H₂ : Subgroup G) (r₁ r₂ : G →* G)
    (hr₁ : ∀ g, r₁ g ∈ H₁) (hf₁ : ∀ g ∈ H₁, r₁ g = g)
    (hr₂ : ∀ g, r₂ g ∈ H₂) (hf₂ : ∀ g ∈ H₂, r₂ g = g)
    (hb : ⊥ < H₁) (h12 : H₁ < H₂) (h2 : H₂ < ⊤) : False := by
  have hi₁ (g : G) : r₁ (r₁ g) = r₁ g := hf₁ _ (hr₁ g)
  have hi₂ (g : G) : r₂ (r₂ g) = r₂ g := hf₂ _ (hr₂ g)
  have h1 : H₁ < ⊤ := lt_trans h12 h2
  have hd₁ := D.det_zero_of_proper H₁ h1 r₁ hr₁ hf₁
  have hd₂ := D.det_zero_of_proper H₂ h2 r₂ hr₂ hf₂
  have h21 : r₂.comp r₁ = r₁ := by
    ext g
    exact hf₂ _ (h12.le (hr₁ g))
  have hBA : D.mat r₂ * D.mat r₁ = D.mat r₁ := by rw [← D.mat_comp, h21]
  have hn₁ : D.mat r₁ ≠ 0 := by
    intro hz
    apply (ne_of_gt hb)
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hxy := D.xy_zero r₁ hz g
    rw [hf₁ g hg] at hxy
    exact D.center_trivial H₂ h2 r₂ hr₂ hf₂ (h12.le hg) hxy.1 hxy.2
  have hn₂ : D.mat r₂ ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hBA
    exact hn₁ hBA.symm
  have ht₁ := D8Heisenberg.trace_one_of_projection (D.mat r₁)
    (D.mat_idempotent r₁ hi₁) hd₁ hn₁
  have ht₂ := D8Heisenberg.trace_one_of_projection (D.mat r₂)
    (D.mat_idempotent r₂ hi₂) hd₂ hn₂
  have hAB := D8Heisenberg.compare_projection (D.mat r₁) (D.mat r₂) ht₁ ht₂ hBA
  have hmat : D.mat (r₁.comp r₂) = D.mat r₂ := by rw [D.mat_comp, hAB]
  have hsub : H₂ ≤ H₁ := by
    intro g hg
    have hxy := D.xy_same (r₁.comp r₂) r₂ hmat g
    simp only [MonoidHom.comp_apply, hf₂ g hg] at hxy
    have hc_mem : r₁ g * g⁻¹ ∈ H₂ := H₂.mul_mem (h12.le (hr₁ g)) (H₂.inv_mem hg)
    have hcx : D.x (r₁ g * g⁻¹) = 0 := by simp [hxy.1]
    have hcy : D.y (r₁ g * g⁻¹) = 0 := by simp [hxy.2]
    have hc : r₁ g * g⁻¹ = 1 := D.center_trivial H₂ h2 r₂ hr₂ hf₂ hc_mem hcx hcy
    have hfix : r₁ g = g := mul_inv_eq_one.mp hc
    rw [← hfix]
    exact hr₁ g
  exact (not_le_of_gt h12) hsub

end D8Heisenberg.Datum


/-- The supplied Heisenberg-coordinate group has no two nested nontrivial proper retracts. -/
theorem OMA.solution : type_of% @OMA.S_mo_448401.main := by
  intro G inst e he
  rintro ⟨H₁, H₂, ⟨r₁, hr₁, hf₁⟩, ⟨r₂, hr₂, hf₂⟩, hb, h12, h2⟩
  exact D8Heisenberg.Datum.no_chain ⟨e, he⟩ H₁ H₂ r₁ r₂ hr₁ hf₁ hr₂ hf₂ hb h12 h2
