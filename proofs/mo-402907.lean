import OMAStatements.S_mo_402907

-- Problem: Dodecahedron deformation II
-- Upstream: formal-conjectures statements/mo-402907.lean:0 (declaration OMA.S_mo_402907.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)

open OMA.S_mo_402907

namespace OMA.W

/-- signed volume of four points: the 4x4 homogeneous minor -/
def vol (P Q R S : Fin 3 → ℝ) : ℝ :=
  (Q 0 - P 0) * ((R 1 - P 1) * (S 2 - P 2) - (R 2 - P 2) * (S 1 - P 1))
  - (Q 1 - P 1) * ((R 0 - P 0) * (S 2 - P 2) - (R 2 - P 2) * (S 0 - P 0))
  + (Q 2 - P 2) * ((R 0 - P 0) * (S 1 - P 1) - (R 1 - P 1) * (S 0 - P 0))

lemma homog0 (p : Configuration) (i : Fin 20) : homog p i 0 = 1 := rfl
lemma homog1 (p : Configuration) (i : Fin 20) : homog p i 1 = p i 0 := rfl
lemma homog2 (p : Configuration) (i : Fin 20) : homog p i 2 = p i 1 := rfl
lemma homog3 (p : Configuration) (i : Fin 20) : homog p i 3 = p i 2 := rfl

lemma minor_id (p : Configuration) (v : Fin 4 → Fin 20) :
    minor (homog p) v id = vol (p (v 0)) (p (v 1)) (p (v 2)) (p (v 3)) := by
  unfold minor vol
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, homog0, homog1, homog2, homog3]
  ring

/-- Laplace along the last row: a nonzero 4x4 minor gives a nonzero 3x3 minor of the first three rows -/
lemma exists_minor3 (p : Configuration) (v : Fin 4 → Fin 20)
    (h : minor (homog p) v id ≠ 0) :
    ∃ axes : Fin 3 → Fin 4, minor (homog p) (v ∘ Fin.castSucc) axes ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  apply h
  unfold minor
  rw [Matrix.det_succ_row _ (Fin.last 3)]
  apply Finset.sum_eq_zero
  intro j _
  have := hcon (j.succAbove)
  unfold minor at this
  have e : (Matrix.of fun i k => homog p (v i) (id k)).submatrix (Fin.last 3).succAbove j.succAbove
      = Matrix.of fun i k => homog p ((v ∘ Fin.castSucc) i) (j.succAbove k) := by
    ext i k
    show homog p (v ((Fin.last 3).succAbove i)) (id (j.succAbove k)) = homog p (v i.castSucc) (j.succAbove k)
    rw [Fin.succAbove_last_apply]
    rfl
  rw [e, this]
  simp

/-- the criterion in view coordinates -/
lemma valid_of (p : Configuration)
    (hE : ∀ e : Fin 30, p (edges e 0) ≠ p (edges e 1))
    (hP : ∀ (f : Fin 12) (skip : Fin 5), minor (homog p) (faces f ∘ skip.succAbove) id = 0)
    (hN : ∀ f : Fin 12, ∃ (a b c : Fin 5) (w : Fin 20),
      minor (homog p) ![faces f a, faces f b, faces f c, w] id ≠ 0) :
    p ∈ valid := by
  refine ⟨hE, fun f => ⟨hP f, ?_⟩, ?_⟩
  · obtain ⟨a, b, c, w, h⟩ := hN f
    obtain ⟨axes, hax⟩ := exists_minor3 p _ h
    refine ⟨![a, b, c], axes, ?_⟩
    have e : (faces f ∘ ![a, b, c]) = (![faces f a, faces f b, faces f c, w] ∘ Fin.castSucc) := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact hax
  · obtain ⟨a, b, c, w, h⟩ := hN 0
    exact ⟨_, h⟩


lemma vol_view (P Q R S : Fin 3 → ℝ) :
    vol (viewCoords (1/3 : ℝ) P) (viewCoords (1/3 : ℝ) Q) (viewCoords (1/3 : ℝ) R) (viewCoords (1/3 : ℝ) S)
      = vol P Q R S := by
  simp [vol, viewCoords]
  ring

lemma view_inj (P Q : Fin 3 → ℝ) (h : viewCoords (1/3 : ℝ) P = viewCoords (1/3 : ℝ) Q) : P = Q := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [viewCoords] at h0 h1 h2
  funext i
  fin_cases i
  · show P 0 = Q 0
    linarith
  · show P 1 = Q 1
    linarith
  · show P 2 = Q 2
    linarith

lemma valid_view (K : Configuration)
    (hE : ∀ e : Fin 30, K (edges e 0) ≠ K (edges e 1))
    (hP : ∀ (f : Fin 12) (skip : Fin 5), vol (K (faces f (skip.succAbove 0))) (K (faces f (skip.succAbove 1)))
      (K (faces f (skip.succAbove 2))) (K (faces f (skip.succAbove 3))) = 0)
    (hN : ∀ f : Fin 12, ∃ (a b c : Fin 5) (w : Fin 20),
      vol (K (faces f a)) (K (faces f b)) (K (faces f c)) (K w) ≠ 0) :
    (fun i => viewCoords (1/3 : ℝ) (K i)) ∈ valid := by
  apply valid_of
  · intro e h
    exact hE e (view_inj _ _ h)
  · intro f skip
    rw [minor_id]
    exact (vol_view _ _ _ _).trans (hP f skip)
  · intro f
    obtain ⟨a, b, c, w, h⟩ := hN f
    refine ⟨a, b, c, w, ?_⟩
    rw [minor_id]
    intro hz
    exact h ((vol_view _ _ _ _).symm.trans hz)

lemma plane_vol (n1 n2 n3 d : ℝ) (hn : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 ≠ 0) (P Q R S : Fin 3 → ℝ)
    (hP : n1 * P 0 + n2 * P 1 + n3 * P 2 = d) (hQ : n1 * Q 0 + n2 * Q 1 + n3 * Q 2 = d)
    (hR : n1 * R 0 + n2 * R 1 + n3 * R 2 = d) (hS : n1 * S 0 + n2 * S 1 + n3 * S 2 = d) :
    vol P Q R S = 0 := by
  have k1 : n1 * vol P Q R S = 0 := by
    unfold vol
    linear_combination ((R 1 - P 1) * (S 2 - P 2) - (R 2 - P 2) * (S 1 - P 1)) * (hQ - hP)
      - ((Q 1 - P 1) * (S 2 - P 2) - (Q 2 - P 2) * (S 1 - P 1)) * (hR - hP)
      + ((Q 1 - P 1) * (R 2 - P 2) - (Q 2 - P 2) * (R 1 - P 1)) * (hS - hP)
  have k2 : n2 * vol P Q R S = 0 := by
    unfold vol
    linear_combination (-((R 0 - P 0) * (S 2 - P 2) - (R 2 - P 2) * (S 0 - P 0))) * (hQ - hP)
      + ((Q 0 - P 0) * (S 2 - P 2) - (Q 2 - P 2) * (S 0 - P 0)) * (hR - hP)
      - ((Q 0 - P 0) * (R 2 - P 2) - (Q 2 - P 2) * (R 0 - P 0)) * (hS - hP)
  have k3 : n3 * vol P Q R S = 0 := by
    unfold vol
    linear_combination ((R 0 - P 0) * (S 1 - P 1) - (R 1 - P 1) * (S 0 - P 0)) * (hQ - hP)
      - ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) * (hR - hP)
      + ((Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)) * (hS - hP)
  by_contra hv
  apply hn
  have z1 : n1 = 0 := (mul_eq_zero.mp k1).resolve_right hv
  have z2 : n2 = 0 := (mul_eq_zero.mp k2).resolve_right hv
  have z3 : n3 = 0 := (mul_eq_zero.mp k3).resolve_right hv
  rw [z1, z2, z3]
  ring

def crs (P Q R : Fin 3 → ℝ) (k1 k2 k3 : ℝ) : ℝ :=
  k1 * ((Q 1 - P 1) * (R 2 - P 2) - (Q 2 - P 2) * (R 1 - P 1))
  + k2 * ((Q 2 - P 2) * (R 0 - P 0) - (Q 0 - P 0) * (R 2 - P 2))
  + k3 * ((Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0))

lemma vol_crs (n1 n2 n3 d : ℝ) (P Q R S : Fin 3 → ℝ)
    (hP : n1 * P 0 + n2 * P 1 + n3 * P 2 = d) (hQ : n1 * Q 0 + n2 * Q 1 + n3 * Q 2 = d)
    (hR : n1 * R 0 + n2 * R 1 + n3 * R 2 = d) (k1 k2 k3 : ℝ)
    (hc : crs P Q R k1 k2 k3 ≠ 0) (hw : n1 * S 0 + n2 * S 1 + n3 * S 2 - d ≠ 0) :
    vol P Q R S ≠ 0 := by
  have i1 : n1 * vol P Q R S = ((Q 1 - P 1) * (R 2 - P 2) - (Q 2 - P 2) * (R 1 - P 1))
      * (n1 * S 0 + n2 * S 1 + n3 * S 2 - d) := by
    unfold vol
    linear_combination ((R 1 - P 1) * (S 2 - P 2) - (R 2 - P 2) * (S 1 - P 1)) * (hQ - hP)
      - ((Q 1 - P 1) * (S 2 - P 2) - (Q 2 - P 2) * (S 1 - P 1)) * (hR - hP)
      - ((Q 1 - P 1) * (R 2 - P 2) - (Q 2 - P 2) * (R 1 - P 1)) * hP
  have i2 : n2 * vol P Q R S = ((Q 2 - P 2) * (R 0 - P 0) - (Q 0 - P 0) * (R 2 - P 2))
      * (n1 * S 0 + n2 * S 1 + n3 * S 2 - d) := by
    unfold vol
    linear_combination (-((R 0 - P 0) * (S 2 - P 2) - (R 2 - P 2) * (S 0 - P 0))) * (hQ - hP)
      + ((Q 0 - P 0) * (S 2 - P 2) - (Q 2 - P 2) * (S 0 - P 0)) * (hR - hP)
      - ((Q 2 - P 2) * (R 0 - P 0) - (Q 0 - P 0) * (R 2 - P 2)) * hP
  have i3 : n3 * vol P Q R S = ((Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0))
      * (n1 * S 0 + n2 * S 1 + n3 * S 2 - d) := by
    unfold vol
    linear_combination ((R 0 - P 0) * (S 1 - P 1) - (R 1 - P 1) * (S 0 - P 0)) * (hQ - hP)
      - ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) * (hR - hP)
      - ((Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)) * hP
  intro hv
  rw [hv, mul_zero] at i1 i2 i3
  have z1 := (mul_eq_zero.mp i1.symm).resolve_right hw
  have z2 := (mul_eq_zero.mp i2.symm).resolve_right hw
  have z3 := (mul_eq_zero.mp i3.symm).resolve_right hw
  apply hc
  unfold crs
  rw [z1, z2, z3]
  ring

def Rx (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 0, -p 1, -p 2]
def Ry (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![-p 0, p 1, -p 2]
def Rz (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![-p 0, -p 1, p 2]

lemma vol_Rx (P Q S T : Fin 3 → ℝ) : vol (Rx P) (Rx Q) (Rx S) (Rx T) = vol P Q S T := by
  simp [vol, Rx]
  ring
lemma vol_Ry (P Q S T : Fin 3 → ℝ) : vol (Ry P) (Ry Q) (Ry S) (Ry T) = vol P Q S T := by
  simp [vol, Ry]
  ring
lemma vol_Rz (P Q S T : Fin 3 → ℝ) : vol (Rz P) (Rz Q) (Rz S) (Rz T) = vol P Q S T := by
  simp [vol, Rz]
  ring

def ρx : Fin 20 → Fin 20 := ![3,2,1,0,7,6,5,4,11,10,9,8,13,12,15,14,18,19,16,17]
def ρy : Fin 20 → Fin 20 := ![5,4,7,6,1,0,3,2,9,8,11,10,14,15,12,13,19,18,17,16]
def ρz : Fin 20 → Fin 20 := ![6,7,4,5,2,3,0,1,10,11,8,9,15,14,13,12,17,16,19,18]

def d2cfg (x0 y0 z0 x1 y1 z1 x8 y8 z8 x12 y12 z12 x16 y16 z16 : ℝ) : Configuration :=
  ![![x0, y0, z0], ![x1, y1, z1], ![x1, -y1, -z1], ![x0, -y0, -z0], ![-x1, y1, -z1], ![-x0, y0, -z0],
    ![-x0, -y0, z0], ![-x1, -y1, z1], ![x8, y8, z8], ![-x8, y8, -z8], ![-x8, -y8, z8], ![x8, -y8, -z8],
    ![x12, y12, z12], ![x12, -y12, -z12], ![-x12, y12, -z12], ![-x12, -y12, z12],
    ![x16, y16, z16], ![-x16, -y16, z16], ![x16, -y16, -z16], ![-x16, y16, -z16]]

def d2c (v : Fin 15 → ℝ) : Configuration :=
  d2cfg (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)

noncomputable def Kv (v : Fin 15 → ℝ) : Configuration := fun i => viewCoords (1/3 : ℝ) (d2c v i)

lemma d2_ρx (v : Fin 15 → ℝ) (i : Fin 20) : d2c v (ρx i) = Rx (d2c v i) := by
  fin_cases i <;> simp [d2c, d2cfg, ρx, Rx]
lemma d2_ρy (v : Fin 15 → ℝ) (i : Fin 20) : d2c v (ρy i) = Ry (d2c v i) := by
  fin_cases i <;> simp [d2c, d2cfg, ρy, Ry]
lemma d2_ρz (v : Fin 15 → ℝ) (i : Fin 20) : d2c v (ρz i) = Rz (d2c v i) := by
  fin_cases i <;> simp [d2c, d2cfg, ρz, Rz]

lemma nondeg_img (K : Configuration) (R : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hR : ∀ P Q S T, vol (R P) (R Q) (R S) (R T) = vol P Q S T)
    (ρ : Fin 20 → Fin 20) (hρ : ∀ i, K (ρ i) = R (K i)) (F f : Fin 12) (σ : Fin 5 → Fin 5)
    (hσ : ∀ a, faces f (σ a) = ρ (faces F a))
    (h : ∃ (a b c : Fin 5) (w : Fin 20), vol (K (faces F a)) (K (faces F b)) (K (faces F c)) (K w) ≠ 0) :
    ∃ (a b c : Fin 5) (w : Fin 20), vol (K (faces f a)) (K (faces f b)) (K (faces f c)) (K w) ≠ 0 := by
  obtain ⟨a, b, c, w, h⟩ := h
  refine ⟨σ a, σ b, σ c, ρ w, ?_⟩
  rw [hσ, hσ, hσ, hρ, hρ, hρ, hρ, hR]
  exact h

set_option maxHeartbeats 4000000 in
lemma d2_valid (v : Fin 15 → ℝ) (a1 a2 a3 dY b1 b2 b3 dX e1 e2 e3 dZ : ℝ)
    (hY0 : a1 * v 0 + a2 * v 1 + a3 * v 2 = dY)
    (hY1 : a1 * v 6 + a2 * v 7 + a3 * v 8 = dY)
    (hY2 : -a1 * v 6 + a2 * v 7 - a3 * v 8 = dY)
    (hY3 : a1 * v 3 + a2 * v 4 + a3 * v 5 = dY)
    (hY4 : a1 * v 9 + a2 * v 10 + a3 * v 11 = dY)
    (hX0 : b1 * v 0 + b2 * v 1 + b3 * v 2 = dX)
    (hX1 : b1 * v 9 + b2 * v 10 + b3 * v 11 = dX)
    (hX2 : b1 * v 9 - b2 * v 10 - b3 * v 11 = dX)
    (hX3 : b1 * v 3 - b2 * v 4 - b3 * v 5 = dX)
    (hX4 : b1 * v 12 + b2 * v 13 + b3 * v 14 = dX)
    (hZ0 : e1 * v 0 + e2 * v 1 + e3 * v 2 = dZ)
    (hZ1 : e1 * v 6 + e2 * v 7 + e3 * v 8 = dZ)
    (hZ2 : -e1 * v 3 + e2 * v 4 - e3 * v 5 = dZ)
    (hZ3 : -e1 * v 12 - e2 * v 13 + e3 * v 14 = dZ)
    (hZ4 : e1 * v 12 + e2 * v 13 + e3 * v 14 = dZ)
    (hnY : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ≠ 0) (hnX : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 ≠ 0) (hnZ : e1 ^ 2 + e2 ^ 2 + e3 ^ 2 ≠ 0)
    (hE1 : ∃ c0 c1 c2 : ℝ, c0 * (v 0 - v 6) + c1 * (v 1 - v 7) + c2 * (v 2 - v 8) ≠ 0)
    (hE2 : ∃ c0 c1 c2 : ℝ, c0 * (v 0 - v 9) + c1 * (v 1 - v 10) + c2 * (v 2 - v 11) ≠ 0)
    (hE3 : ∃ c0 c1 c2 : ℝ, c0 * (v 0 - v 12) + c1 * (v 1 - v 13) + c2 * (v 2 - v 14) ≠ 0)
    (hE4 : ∃ c0 c1 c2 : ℝ, c0 * (v 3 + v 6) + c1 * (v 4 - v 7) + c2 * (v 5 + v 8) ≠ 0)
    (hE5 : ∃ c0 c1 c2 : ℝ, c0 * (v 3 - v 9) + c1 * (v 4 - v 10) + c2 * (v 5 - v 11) ≠ 0)
    (hE6 : ∃ c0 c1 c2 : ℝ, c0 * (v 3 - v 12) + c1 * (v 4 + v 13) + c2 * (v 5 + v 14) ≠ 0)
    (hE7 : ∃ c0 c1 c2 : ℝ, c0 * (v 6 + v 6) + c1 * (v 7 - v 7) + c2 * (v 8 + v 8) ≠ 0)
    (hE8 : ∃ c0 c1 c2 : ℝ, c0 * (v 9 - v 9) + c1 * (v 10 + v 10) + c2 * (v 11 + v 11) ≠ 0)
    (hE9 : ∃ c0 c1 c2 : ℝ, c0 * (v 12 + v 12) + c1 * (v 13 + v 13) + c2 * (v 14 - v 14) ≠ 0)
    (hNY : ∃ (a b c : Fin 5) (w : Fin 20) (k1 k2 k3 : ℝ),
      crs (d2c v (faces 1 a)) (d2c v (faces 1 b)) (d2c v (faces 1 c)) k1 k2 k3 ≠ 0 ∧
      a1 * d2c v w 0 + a2 * d2c v w 1 + a3 * d2c v w 2 - dY ≠ 0)
    (hNX : ∃ (a b c : Fin 5) (w : Fin 20) (k1 k2 k3 : ℝ),
      crs (d2c v (faces 2 a)) (d2c v (faces 2 b)) (d2c v (faces 2 c)) k1 k2 k3 ≠ 0 ∧
      b1 * d2c v w 0 + b2 * d2c v w 1 + b3 * d2c v w 2 - dX ≠ 0)
    (hNZ : ∃ (a b c : Fin 5) (w : Fin 20) (k1 k2 k3 : ℝ),
      crs (d2c v (faces 0 a)) (d2c v (faces 0 b)) (d2c v (faces 0 c)) k1 k2 k3 ≠ 0 ∧
      e1 * d2c v w 0 + e2 * d2c v w 1 + e3 * d2c v w 2 - dZ ≠ 0) :
    Kv v ∈ valid := by
  have ee1 : v 0 - v 6 = 0 → v 1 - v 7 = 0 → v 2 - v 8 = 0 → False := by
    intro h0 h1 h2; obtain ⟨c0, c1, c2, h⟩ := hE1; apply h; rw [h0, h1, h2]; ring
  have ee2 : v 0 - v 9 = 0 → v 1 - v 10 = 0 → v 2 - v 11 = 0 → False := by
    intro h0 h1 h2; obtain ⟨c0, c1, c2, h⟩ := hE2; apply h; rw [h0, h1, h2]; ring
  have ee3 : v 0 - v 12 = 0 → v 1 - v 13 = 0 → v 2 - v 14 = 0 → False := by
    intro h0 h1 h2; obtain ⟨c0, c1, c2, h⟩ := hE3; apply h; rw [h0, h1, h2]; ring
  have ee4 : v 3 + v 6 = 0 → v 4 - v 7 = 0 → v 5 + v 8 = 0 → False := by
    intro h0 h1 h2; obtain ⟨c0, c1, c2, h⟩ := hE4; apply h; rw [h0, h1, h2]; ring
  have ee5 : v 3 - v 9 = 0 → v 4 - v 10 = 0 → v 5 - v 11 = 0 → False := by
    intro h0 h1 h2; obtain ⟨c0, c1, c2, h⟩ := hE5; apply h; rw [h0, h1, h2]; ring
  have ee6 : v 3 - v 12 = 0 → v 4 + v 13 = 0 → v 5 + v 14 = 0 → False := by
    intro h0 h1 h2; obtain ⟨c0, c1, c2, h⟩ := hE6; apply h; rw [h0, h1, h2]; ring
  have ee7 : v 6 + v 6 = 0 → v 7 - v 7 = 0 → v 8 + v 8 = 0 → False := by
    intro h0 h1 h2; obtain ⟨c0, c1, c2, h⟩ := hE7; apply h; rw [h0, h1, h2]; ring
  have ee8 : v 9 - v 9 = 0 → v 10 + v 10 = 0 → v 11 + v 11 = 0 → False := by
    intro h0 h1 h2; obtain ⟨c0, c1, c2, h⟩ := hE8; apply h; rw [h0, h1, h2]; ring
  have ee9 : v 12 + v 12 = 0 → v 13 + v 13 = 0 → v 14 - v 14 = 0 → False := by
    intro h0 h1 h2; obtain ⟨c0, c1, c2, h⟩ := hE9; apply h; rw [h0, h1, h2]; ring
  have F : ∀ f : Fin 12, ∃ n1 n2 n3 d : ℝ, (n1 ^ 2 + n2 ^ 2 + n3 ^ 2 ≠ 0) ∧ ∀ i : Fin 5,
      n1 * d2c v (faces f i) 0 + n2 * d2c v (faces f i) 1 + n3 * d2c v (faces f i) 2 = d := by
    intro f
    fin_cases f
    · refine ⟨e1, e2, e3, dZ, ?_, ?_⟩
      · intro h; apply hnZ; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hZ0 | linear_combination hZ1 | linear_combination hZ2 | linear_combination hZ3 | linear_combination hZ4
    · refine ⟨a1, a2, a3, dY, ?_, ?_⟩
      · intro h; apply hnY; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hY0 | linear_combination hY1 | linear_combination hY2 | linear_combination hY3 | linear_combination hY4
    · refine ⟨b1, b2, b3, dX, ?_, ?_⟩
      · intro h; apply hnX; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hX0 | linear_combination hX1 | linear_combination hX2 | linear_combination hX3 | linear_combination hX4
    · refine ⟨(-e1), e2, (-e3), dZ, ?_, ?_⟩
      · intro h; apply hnZ; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hZ0 | linear_combination hZ1 | linear_combination hZ2 | linear_combination hZ3 | linear_combination hZ4
    · refine ⟨b1, (-b2), (-b3), dX, ?_, ?_⟩
      · intro h; apply hnX; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hX0 | linear_combination hX1 | linear_combination hX2 | linear_combination hX3 | linear_combination hX4
    · refine ⟨(-e1), (-e2), e3, dZ, ?_, ?_⟩
      · intro h; apply hnZ; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hZ0 | linear_combination hZ1 | linear_combination hZ2 | linear_combination hZ3 | linear_combination hZ4
    · refine ⟨a1, (-a2), (-a3), dY, ?_, ?_⟩
      · intro h; apply hnY; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hY0 | linear_combination hY1 | linear_combination hY2 | linear_combination hY3 | linear_combination hY4
    · refine ⟨e1, (-e2), (-e3), dZ, ?_, ?_⟩
      · intro h; apply hnZ; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hZ0 | linear_combination hZ1 | linear_combination hZ2 | linear_combination hZ3 | linear_combination hZ4
    · refine ⟨(-a1), a2, (-a3), dY, ?_, ?_⟩
      · intro h; apply hnY; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hY0 | linear_combination hY1 | linear_combination hY2 | linear_combination hY3 | linear_combination hY4
    · refine ⟨(-b1), (-b2), b3, dX, ?_, ?_⟩
      · intro h; apply hnX; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hX0 | linear_combination hX1 | linear_combination hX2 | linear_combination hX3 | linear_combination hX4
    · refine ⟨(-b1), b2, (-b3), dX, ?_, ?_⟩
      · intro h; apply hnX; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hX0 | linear_combination hX1 | linear_combination hX2 | linear_combination hX3 | linear_combination hX4
    · refine ⟨(-a1), (-a2), a3, dY, ?_, ?_⟩
      · intro h; apply hnY; linear_combination h
      · intro i; fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hY0 | linear_combination hY1 | linear_combination hY2 | linear_combination hY3 | linear_combination hY4
  have FY : ∀ i : Fin 5, a1 * d2c v (faces 1 i) 0 + a2 * d2c v (faces 1 i) 1 + a3 * d2c v (faces 1 i) 2 = dY := by
    intro i
    fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hY0 | linear_combination hY1 | linear_combination hY2 | linear_combination hY3 | linear_combination hY4
  have hNY' : ∃ (a b c : Fin 5) (w : Fin 20),
      vol (d2c v (faces 1 a)) (d2c v (faces 1 b)) (d2c v (faces 1 c)) (d2c v w) ≠ 0 := by
    obtain ⟨a, b, c, w, k1, k2, k3, hc, hw⟩ := hNY
    exact ⟨a, b, c, w, vol_crs a1 a2 a3 dY _ _ _ _ (FY a) (FY b) (FY c) k1 k2 k3 hc hw⟩
  have FX : ∀ i : Fin 5, b1 * d2c v (faces 2 i) 0 + b2 * d2c v (faces 2 i) 1 + b3 * d2c v (faces 2 i) 2 = dX := by
    intro i
    fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hX0 | linear_combination hX1 | linear_combination hX2 | linear_combination hX3 | linear_combination hX4
  have hNX' : ∃ (a b c : Fin 5) (w : Fin 20),
      vol (d2c v (faces 2 a)) (d2c v (faces 2 b)) (d2c v (faces 2 c)) (d2c v w) ≠ 0 := by
    obtain ⟨a, b, c, w, k1, k2, k3, hc, hw⟩ := hNX
    exact ⟨a, b, c, w, vol_crs b1 b2 b3 dX _ _ _ _ (FX a) (FX b) (FX c) k1 k2 k3 hc hw⟩
  have FZ : ∀ i : Fin 5, e1 * d2c v (faces 0 i) 0 + e2 * d2c v (faces 0 i) 1 + e3 * d2c v (faces 0 i) 2 = dZ := by
    intro i
    fin_cases i <;> simp [d2c, d2cfg, faces] <;> first | linear_combination hZ0 | linear_combination hZ1 | linear_combination hZ2 | linear_combination hZ3 | linear_combination hZ4
  have hNZ' : ∃ (a b c : Fin 5) (w : Fin 20),
      vol (d2c v (faces 0 a)) (d2c v (faces 0 b)) (d2c v (faces 0 c)) (d2c v w) ≠ 0 := by
    obtain ⟨a, b, c, w, k1, k2, k3, hc, hw⟩ := hNZ
    exact ⟨a, b, c, w, vol_crs e1 e2 e3 dZ _ _ _ _ (FZ a) (FZ b) (FZ c) k1 k2 k3 hc hw⟩
  have G : ∀ f : Fin 12, ∃ (a b c : Fin 5) (w : Fin 20),
      vol (d2c v (faces f a)) (d2c v (faces f b)) (d2c v (faces f c)) (d2c v w) ≠ 0 := by
    intro f
    fin_cases f
    · exact hNZ'
    · exact hNY'
    · exact hNX'
    · exact nondeg_img (d2c v) Ry vol_Ry ρy (d2_ρy v) 0 3 ![2, 1, 0, 4, 3] (by decide) hNZ'
    · exact nondeg_img (d2c v) Rx vol_Rx ρx (d2_ρx v) 2 4 ![3, 2, 1, 0, 4] (by decide) hNX'
    · exact nondeg_img (d2c v) Rz vol_Rz ρz (d2_ρz v) 0 5 ![2, 1, 0, 4, 3] (by decide) hNZ'
    · exact nondeg_img (d2c v) Rx vol_Rx ρx (d2_ρx v) 1 6 ![3, 2, 1, 0, 4] (by decide) hNY'
    · exact nondeg_img (d2c v) Rx vol_Rx ρx (d2_ρx v) 0 7 ![0, 1, 2, 3, 4] (by decide) hNZ'
    · exact nondeg_img (d2c v) Ry vol_Ry ρy (d2_ρy v) 1 8 ![3, 2, 1, 0, 4] (by decide) hNY'
    · exact nondeg_img (d2c v) Rz vol_Rz ρz (d2_ρz v) 2 9 ![3, 2, 1, 0, 4] (by decide) hNX'
    · exact nondeg_img (d2c v) Ry vol_Ry ρy (d2_ρy v) 2 10 ![0, 1, 2, 3, 4] (by decide) hNX'
    · exact nondeg_img (d2c v) Rz vol_Rz ρz (d2_ρz v) 1 11 ![0, 1, 2, 3, 4] (by decide) hNY'
  refine valid_view (d2c v) ?_ ?_ G
  · intro e
    fin_cases e <;>
      (intro h
       have h0 := congrFun h 0
       have h1 := congrFun h 1
       have h2 := congrFun h 2
       simp [d2c, d2cfg, edges] at h0 h1 h2
       first | exact ee1 (by linarith) (by linarith) (by linarith) | exact ee2 (by linarith) (by linarith) (by linarith) | exact ee3 (by linarith) (by linarith) (by linarith) | exact ee4 (by linarith) (by linarith) (by linarith) | exact ee5 (by linarith) (by linarith) (by linarith) | exact ee6 (by linarith) (by linarith) (by linarith) | exact ee7 (by linarith) (by linarith) (by linarith) | exact ee8 (by linarith) (by linarith) (by linarith) | exact ee9 (by linarith) (by linarith) (by linarith))
  · intro f skip
    obtain ⟨n1, n2, n3, d, hn, hF⟩ := F f
    exact plane_vol n1 n2 n3 d hn _ _ _ _ (hF _) (hF _) (hF _) (hF _)

lemma sumsq_ne (x y z c0 c1 c2 : ℝ) (h : c0 * x + c1 * y + c2 * z ≠ 0) : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := by
  intro hs
  have hx : x = 0 := by
    have : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact (pow_eq_zero_iff (by norm_num)).mp this
  have hy : y = 0 := by
    have : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact (pow_eq_zero_iff (by norm_num)).mp this
  have hz : z = 0 := by
    have : z ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact (pow_eq_zero_iff (by norm_num)).mp this
  apply h
  rw [hx, hy, hz]
  ring

lemma cont_Kv : Continuous Kv := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [Kv, d2c, d2cfg, viewCoords] <;> fun_prop

lemma cdiv (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 ≤ t → t ≤ 1 → g t ≠ 0) : ContinuousOn (fun t => f t / g t) (Set.Icc 0 1) :=
  hf.continuousOn.div hg.continuousOn (fun t ht => h t ht.1 ht.2)

lemma piece (r : ℝ → Fin 15 → ℝ) (hc : ContinuousOn r (Set.Icc 0 1))
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) 1, Kv (r t) ∈ valid) : JoinedIn valid (Kv (r 0)) (Kv (r 1)) := by
  refine JoinedIn.ofLine (f := fun t => Kv (r t)) (cont_Kv.comp_continuousOn hc) rfl rfl ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hv t ht

noncomputable def s01d0 (t : ℝ) : ℝ := 2359296 + (-1310720) * t + (-2029568) * t ^ 2 + 1260288 * t ^ 3
noncomputable def s01d1 (t : ℝ) : ℝ := 2359296 + 3997696 * t + 3350528 * t ^ 2 + (-890496) * t ^ 3
noncomputable def s01d2 (t : ℝ) : ℝ := 16384 + 13824 * t + (-20640) * t ^ 2
noncomputable def s01d3 (t : ℝ) : ℝ := 16384 + 24064 * t + (-25344) * t ^ 2
noncomputable def s01d4 (t : ℝ) : ℝ := 32768 + 27648 * t + (-39488) * t ^ 2
noncomputable def s01n0 (t : ℝ) : ℝ := 2359296 + (-4431872) * t + 2343424 * t ^ 2 + 246768 * t ^ 3 + (-369972) * t ^ 4
noncomputable def s01n1 (t : ℝ) : ℝ := 2359296 + (-3989504) * t + 1989120 * t ^ 2 + (-213904) * t ^ 3 + (-26331) * t ^ 4
noncomputable def s01n2 (t : ℝ) : ℝ := 2359296 + (-4063232) * t + 1933056 * t ^ 2 + (-222304) * t ^ 3 + 42429 * t ^ 4
noncomputable def s01n3 (t : ℝ) : ℝ := 2359296 + 3923968 * t + 4409856 * t ^ 2 + (-1238256) * t ^ 3 + (-349398) * t ^ 4
noncomputable def s01n4 (t : ℝ) : ℝ := 2359296 + 4661248 * t + 2507264 * t ^ 2 + (-1814096) * t ^ 3 + (-43095) * t ^ 4
noncomputable def s01n5 (t : ℝ) : ℝ := (-2359296) + (-2818048) * t + (-1828608) * t ^ 2 + 889312 * t ^ 3 + 142215 * t ^ 4
noncomputable def s01n6 (t : ℝ) : ℝ := (-25344) * t + 24816 * t ^ 2 + (-1584) * t ^ 3
noncomputable def s01n7 (t : ℝ) : ℝ := 24576 + 12032 * t + (-38304) * t ^ 2 + 10965 * t ^ 3
noncomputable def s01n8 (t : ℝ) : ℝ := 12288 + (-5120) * t + (-6000) * t ^ 2 + 432 * t ^ 3
noncomputable def s01n9 (t : ℝ) : ℝ := 24576 + 30208 * t + (-46664) * t ^ 2 + 9108 * t ^ 3
noncomputable def s01n10 (t : ℝ) : ℝ := 12288 + 6528 * t + (-13416) * t ^ 2 + 1155 * t ^ 3
noncomputable def s01n11 (t : ℝ) : ℝ := (-19968) * t + 16848 * t ^ 2 + (-1365) * t ^ 3
noncomputable def s01n12 (t : ℝ) : ℝ := 24576 + (-15360) * t + (-18704) * t ^ 2 + 16215 * t ^ 3
noncomputable def s01n13 (t : ℝ) : ℝ := (-33792) * t + 52800 * t ^ 2 + (-23782) * t ^ 3
noncomputable def s01n14 (t : ℝ) : ℝ := 49152 + 17920 * t + (-79104) * t ^ 2 + 28382 * t ^ 3
noncomputable def s01v (t : ℝ) : Fin 15 → ℝ := ![s01n0 t / s01d0 t, s01n1 t / s01d0 t, s01n2 t / s01d0 t, s01n3 t / s01d1 t, s01n4 t / s01d1 t, s01n5 t / s01d1 t, s01n6 t / s01d2 t, s01n7 t / s01d2 t, s01n8 t / s01d2 t, s01n9 t / s01d3 t, s01n10 t / s01d3 t, s01n11 t / s01d3 t, s01n12 t / s01d4 t, s01n13 t / s01d4 t, s01n14 t / s01d4 t]
noncomputable def s01E1 (t : ℝ) : ℝ := 57982058496 + 48721035264 * t + (-248097275904) * t ^ 2 + 89031180288 * t ^ 3 + 152187912192 * t ^ 4 + (-119277190656) * t ^ 5 + 22908104352 * t ^ 6
noncomputable def s01E2 (t : ℝ) : ℝ := (-57982058496) + (-92207579136) * t + 263341473792 * t ^ 2 + (-10189406208) * t ^ 3 + (-184280358912) * t ^ 4 + 79486898688 * t ^ 5 + (-2747105280) * t ^ 6
noncomputable def s01E3 (t : ℝ) : ℝ := 115964116992 + 59995324416 * t + (-474862321664) * t ^ 2 + 251866120192 * t ^ 3 + 260273012736 * t ^ 4 + (-274340189184) * t ^ 5 + 68456858112 * t ^ 6
noncomputable def s01E4 (t : ℝ) : ℝ := 86973087744 + 115964116992 * t + 83735085056 * t ^ 2 + (-55917281280) * t ^ 3 + (-67506610176) * t ^ 4 + (-3757502976) * t ^ 5 + 20564252640 * t ^ 6
noncomputable def s01E5 (t : ℝ) : ℝ := 48318382080 + 124453388288 * t + 55740203008 * t ^ 2 + (-92301819904) * t ^ 3 + (-63058501632) * t ^ 4 + 28662571008 * t ^ 5 + 6940546560 * t ^ 6
noncomputable def s01E6 (t : ℝ) : ℝ := 96636764160 + 270046068736 * t + 290367471616 * t ^ 2 + (-96173555712) * t ^ 3 + (-274301943808) * t ^ 4 + (-88005465088) * t ^ 5 + 51115932096 * t ^ 6
noncomputable def s01E7 (t : ℝ) : ℝ := (-402653184) + (-1002438656) * t + 957874176 * t ^ 2 + 1620787200 * t ^ 3 + (-1327822848) * t ^ 4 + 83220480 * t ^ 5
noncomputable def s01E8 (t : ℝ) : ℝ := 402653184 + 1459617792 * t + (-339345408) * t ^ 2 + (-2716999680) * t ^ 3 + 1655304192 * t ^ 4 + (-127733760) * t ^ 5
noncomputable def s01E9 (t : ℝ) : ℝ := 3221225472 + 2919235584 * t + (-9623830528) * t ^ 2 + (-1546846208) * t ^ 3 + 10232565760 * t ^ 4 + (-4439398912) * t ^ 5
noncomputable def s01C1 (t : ℝ) : ℝ := (-905969664) + (-1500512256) * t + 3595370496 * t ^ 2 + 240488448 * t ^ 3 + (-2410202880) * t ^ 4 + 937852128 * t ^ 5 + (-53174880) * t ^ 6
noncomputable def s01W1 (t : ℝ) : ℝ := 50331648 + 60817408 * t + (-56606720) * t ^ 2 + (-17762304) * t ^ 3 + 5467968 * t ^ 4
noncomputable def s01C2 (t : ℝ) : ℝ := (-1811939328) + (-3491758080) * t + 4718592000 * t ^ 2 + 2782494720 * t ^ 3 + (-2887621632) * t ^ 4 + 130603680 * t ^ 5 + 9563400 * t ^ 6
noncomputable def s01W2 (t : ℝ) : ℝ := (-100663296) + (-155189248) * t + 181010432 * t ^ 2 + (-10576896) * t ^ 3 + (-346368) * t ^ 4
noncomputable def s01C3 (t : ℝ) : ℝ := 1811939328 + 981467136 * t + (-7837974528) * t ^ 2 + 4806991872 * t ^ 3 + 4200819200 * t ^ 4 + (-5155973664) * t ^ 5 + 1432407156 * t ^ 6
noncomputable def s01W3 (t : ℝ) : ℝ := 31457280 + 78970880 * t + (-43606016) * t ^ 2 + (-39430912) * t ^ 3 + 12605760 * t ^ 4
noncomputable def s01L1 (t : ℝ) : ℝ := (-512) + (-288) * t
noncomputable def s01L2 (t : ℝ) : ℝ := 2048 + (-192) * t
noncomputable def s01L3 (t : ℝ) : ℝ := (-512) + (-480) * t
lemma s01d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01d0 t = (1 : ℝ) * ((100000 : ℝ) + ((2259296 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (5467168 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (2126880 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (179296 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01d1 t = (1 : ℝ) * ((1000000 : ℝ) + ((1359296 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (8075584 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (15423808 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (7817024 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01d2 t = (1 : ℝ) * ((4000 : ℝ) + ((12384 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (38592 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (5568 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01d3 t = (1 : ℝ) * ((7000 : ℝ) + ((9384 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (42832 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (8104 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01d4 t = (1 : ℝ) * ((10000 : ℝ) + ((22768 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (73184 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (10928 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01E1 t = (1 : ℝ) * ((1000000000 : ℝ) + ((56982058496 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (390613386240 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (850238777856 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (723493599232 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (272639027712 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (45300598272 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (2455824032 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01E2 t = (-1 : ℝ) * ((2000000000 : ℝ) + ((55982058496 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (428099930112 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1037427299328 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (998540472320 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (396606403584 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (63206389248 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (2578135552 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01E3 t = (1 : ℝ) * ((3000000000 : ℝ) + ((112964116992 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (737780026368 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1519576055296 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1211652417536 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (461112442368 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (80116234240 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (4352921600 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01E4 t = (1 : ℝ) * ((40000000000 : ℝ) + ((46973087744 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (397802643456 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1368151986176 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (2378125983744 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (2131389542400 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (890076884480 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (140055148000 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01E5 t = (1 : ℝ) * ((20000000000 : ℝ) + ((28318382080 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (294363680768 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1102782875648 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1941560516608 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1663786870784 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (640778153984 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (88754769408 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01E6 t = (1 : ℝ) * ((40000000000 : ℝ) + ((56636764160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (609866653696 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (2490149277696 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (4898492301312 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (4729394368512 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1926390795264 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (209685272000 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01E7 t = (-1 : ℝ) * ((30000000 : ℝ) + ((372653184 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (2865704576 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (6778412288 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (5246754048 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1085646464 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (41032832 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01E8 t = (1 : ℝ) * ((100000000 : ℝ) + ((302653184 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (2972883712 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (8525657600 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (8049202688 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (2555005696 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (233496320 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01E9 t = (1 : ℝ) * ((300000000 : ℝ) + ((2921225472 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (17525362944 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (31265366528 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (16309330432 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (4550451456 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (462951168 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01C1 t = (-1 : ℝ) * ((40000000 : ℝ) + ((865969664 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (6696330240 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (16896735744 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (17702545408 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (8111182080 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1477985568 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (56148608 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01W1 t = (1 : ℝ) * ((20000000 : ℝ) + ((30331648 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (182144000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (307835392 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (172803072 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (22248000 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01C2 t = (-1 : ℝ) * ((200000000 : ℝ) + ((1611939328 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (13163394048 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (36919288320 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (45499504640 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (25325256192 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (5553213792 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (350065240 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01W2 t = (-1 : ℝ) * ((40000000 : ℝ) + ((60663296 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (397842432 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (648537088 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (356776960 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (45765376 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01C3 t = (1 : ℝ) * ((100000000 : ℝ) + ((1711939328 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (11253103104 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (22748451072 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (17508551680 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (7087708928 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1493713888 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (139676500 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01W3 t = (1 : ℝ) * ((10000000 : ℝ) + ((21457280 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (164800000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (322050304 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (196098816 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (29996992 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01L1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01L1 t = (-1 : ℝ) * ((200 : ℝ) + ((312 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (600 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01L1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01L2 t = (1 : ℝ) * ((900 : ℝ) + ((1148 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (956 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s01L3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s01L3 t = (-1 : ℝ) * ((200 : ℝ) + ((312 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (792 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s01L3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s01_cont : ContinuousOn s01v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s01n0 s01d0 (by unfold s01n0; fun_prop) (by unfold s01d0; fun_prop) s01d0_ne
  · exact cdiv s01n1 s01d0 (by unfold s01n1; fun_prop) (by unfold s01d0; fun_prop) s01d0_ne
  · exact cdiv s01n2 s01d0 (by unfold s01n2; fun_prop) (by unfold s01d0; fun_prop) s01d0_ne
  · exact cdiv s01n3 s01d1 (by unfold s01n3; fun_prop) (by unfold s01d1; fun_prop) s01d1_ne
  · exact cdiv s01n4 s01d1 (by unfold s01n4; fun_prop) (by unfold s01d1; fun_prop) s01d1_ne
  · exact cdiv s01n5 s01d1 (by unfold s01n5; fun_prop) (by unfold s01d1; fun_prop) s01d1_ne
  · exact cdiv s01n6 s01d2 (by unfold s01n6; fun_prop) (by unfold s01d2; fun_prop) s01d2_ne
  · exact cdiv s01n7 s01d2 (by unfold s01n7; fun_prop) (by unfold s01d2; fun_prop) s01d2_ne
  · exact cdiv s01n8 s01d2 (by unfold s01n8; fun_prop) (by unfold s01d2; fun_prop) s01d2_ne
  · exact cdiv s01n9 s01d3 (by unfold s01n9; fun_prop) (by unfold s01d3; fun_prop) s01d3_ne
  · exact cdiv s01n10 s01d3 (by unfold s01n10; fun_prop) (by unfold s01d3; fun_prop) s01d3_ne
  · exact cdiv s01n11 s01d3 (by unfold s01n11; fun_prop) (by unfold s01d3; fun_prop) s01d3_ne
  · exact cdiv s01n12 s01d4 (by unfold s01n12; fun_prop) (by unfold s01d4; fun_prop) s01d4_ne
  · exact cdiv s01n13 s01d4 (by unfold s01n13; fun_prop) (by unfold s01d4; fun_prop) s01d4_ne
  · exact cdiv s01n14 s01d4 (by unfold s01n14; fun_prop) (by unfold s01d4; fun_prop) s01d4_ne
set_option maxHeartbeats 2000000 in
lemma s01_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s01v t) ∈ valid := by
  have hd0 := s01d0_ne t h0 h1
  have hd1 := s01d1_ne t h0 h1
  have hd2 := s01d2_ne t h0 h1
  have hd3 := s01d3_ne t h0 h1
  have hd4 := s01d4_ne t h0 h1
  have e0 : s01v t 0 = s01n0 t / s01d0 t := rfl
  have e1 : s01v t 1 = s01n1 t / s01d0 t := rfl
  have e2 : s01v t 2 = s01n2 t / s01d0 t := rfl
  have e3 : s01v t 3 = s01n3 t / s01d1 t := rfl
  have e4 : s01v t 4 = s01n4 t / s01d1 t := rfl
  have e5 : s01v t 5 = s01n5 t / s01d1 t := rfl
  have e6 : s01v t 6 = s01n6 t / s01d2 t := rfl
  have e7 : s01v t 7 = s01n7 t / s01d2 t := rfl
  have e8 : s01v t 8 = s01n8 t / s01d2 t := rfl
  have e9 : s01v t 9 = s01n9 t / s01d3 t := rfl
  have e10 : s01v t 10 = s01n10 t / s01d3 t := rfl
  have e11 : s01v t 11 = s01n11 t / s01d3 t := rfl
  have e12 : s01v t 12 = s01n12 t / s01d4 t := rfl
  have e13 : s01v t 13 = s01n13 t / s01d4 t := rfl
  have e14 : s01v t 14 = s01n14 t / s01d4 t := rfl
  refine d2_valid _ ((-512) + (-288) * t) ((-1024) + (-96) * t) ((-1056) * t) ((-1536) + 400 * t + 51 * t ^ 2) (2048 + (-192) * t) (1664 * t) (1024 + 1408 * t) (3072 + (-1024) * t + 69 * t ^ 2) ((-704) * t) ((-512) + (-480) * t) ((-1024) + (-288) * t) ((-1536) + 304 * t + 207 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s01d0, s01n0, s01n1, s01n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s01d2, s01n6, s01n7, s01n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s01d2, s01n6, s01n7, s01n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s01d1, s01n3, s01n4, s01n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s01d3, s01n9, s01n10, s01n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s01d0, s01n0, s01n1, s01n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s01d3, s01n9, s01n10, s01n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s01d3, s01n9, s01n10, s01n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s01d1, s01n3, s01n4, s01n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s01d4, s01n12, s01n13, s01n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s01d0, s01n0, s01n1, s01n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s01d2, s01n6, s01n7, s01n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s01d1, s01n3, s01n4, s01n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s01d4, s01n12, s01n13, s01n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s01d4, s01n12, s01n13, s01n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-512) + (-288) * t) + (0 : ℝ) * ((-1024) + (-96) * t) + (0 : ℝ) * ((-1056) * t) = s01L1 t := by
      unfold s01L1
      ring
    rw [key]
    exact s01L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (2048 + (-192) * t) + (0 : ℝ) * (1664 * t) + (0 : ℝ) * (1024 + 1408 * t) = s01L2 t := by
      unfold s01L2
      ring
    rw [key]
    exact s01L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (0) (1) (0) ?_
    have key : (0 : ℝ) * ((-704) * t) + (1 : ℝ) * ((-512) + (-480) * t) + (0 : ℝ) * ((-1024) + (-288) * t) = s01L3 t := by
      unfold s01L3
      ring
    rw [key]
    exact s01L3_ne t h0 h1
  · refine ⟨(1), (-1), (0), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s01E1 t / (s01d0 t * s01d2 t)) ?_ (div_ne_zero (s01E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s01d0, s01d2, s01n0, s01n1, s01n2, s01n6, s01n7, s01n8, s01E1]
    ring
  · refine ⟨(1), (0), (-1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s01E2 t / (s01d0 t * s01d3 t)) ?_ (div_ne_zero (s01E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s01d0, s01d3, s01n0, s01n1, s01n2, s01n9, s01n10, s01n11, s01E2]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s01E3 t / (s01d0 t * s01d4 t)) ?_ (div_ne_zero (s01E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s01d0, s01d4, s01n0, s01n1, s01n2, s01n12, s01n13, s01n14, s01E3]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s01E4 t / (s01d1 t * s01d2 t)) ?_ (div_ne_zero (s01E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s01d1, s01d2, s01n3, s01n4, s01n5, s01n6, s01n7, s01n8, s01E4]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s01E5 t / (s01d1 t * s01d3 t)) ?_ (div_ne_zero (s01E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s01d1, s01d3, s01n3, s01n4, s01n5, s01n9, s01n10, s01n11, s01E5]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s01E6 t / (s01d1 t * s01d4 t)) ?_ (div_ne_zero (s01E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s01d1, s01d4, s01n3, s01n4, s01n5, s01n12, s01n13, s01n14, s01E6]
    ring
  · refine ⟨(1), (0), (-1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s01E7 t / (s01d2 t * s01d2 t)) ?_ (div_ne_zero (s01E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s01d2, s01n6, s01n7, s01n8, s01E7]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s01E8 t / (s01d3 t * s01d3 t)) ?_ (div_ne_zero (s01E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s01d3, s01n9, s01n10, s01n11, s01E8]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s01E9 t / (s01d4 t * s01d4 t)) ?_ (div_ne_zero (s01E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s01d4, s01n12, s01n13, s01n14, s01E9]
    ring
  · refine ⟨1, 2, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s01n6 t / s01d2 t), (s01n7 t / s01d2 t), (s01n8 t / s01d2 t)] ![-(s01n6 t / s01d2 t), (s01n7 t / s01d2 t), -(s01n8 t / s01d2 t)] ![(s01n9 t / s01d3 t), (s01n10 t / s01d3 t), (s01n11 t / s01d3 t)] (1) (1) (1) = s01C1 t / (s01d2 t * s01d3 t) := by
        simp [crs]
        field_simp
        simp only [s01d2, s01d3, s01n6, s01n7, s01n8, s01n9, s01n10, s01n11, s01C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s01C1_ne t h0 h1) (mul_ne_zero (hd2) hd3))
    · have key : ((-512) + (-288) * t) * -(s01n9 t / s01d3 t) + ((-1024) + (-96) * t) * -(s01n10 t / s01d3 t) + ((-1056) * t) * (s01n11 t / s01d3 t) - ((-1536) + 400 * t + 51 * t ^ 2) = s01W1 t / s01d3 t := by
        field_simp
        simp only [s01d3, s01n9, s01n10, s01n11, s01W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s01W1_ne t h0 h1) hd3)
  · refine ⟨1, 2, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s01n9 t / s01d3 t), (s01n10 t / s01d3 t), (s01n11 t / s01d3 t)] ![(s01n9 t / s01d3 t), -(s01n10 t / s01d3 t), -(s01n11 t / s01d3 t)] ![(s01n12 t / s01d4 t), (s01n13 t / s01d4 t), (s01n14 t / s01d4 t)] (1) (1) (1) = s01C2 t / (s01d3 t * s01d4 t) := by
        simp [crs]
        field_simp
        simp only [s01d3, s01d4, s01n9, s01n10, s01n11, s01n12, s01n13, s01n14, s01C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s01C2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : (2048 + (-192) * t) * -(s01n9 t / s01d3 t) + (1664 * t) * -(s01n10 t / s01d3 t) + (1024 + 1408 * t) * (s01n11 t / s01d3 t) - (3072 + (-1024) * t + 69 * t ^ 2) = s01W2 t / s01d3 t := by
        field_simp
        simp only [s01d3, s01n9, s01n10, s01n11, s01W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s01W2_ne t h0 h1) hd3)
  · refine ⟨1, 3, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s01n6 t / s01d2 t), (s01n7 t / s01d2 t), (s01n8 t / s01d2 t)] ![-(s01n12 t / s01d4 t), -(s01n13 t / s01d4 t), (s01n14 t / s01d4 t)] ![(s01n12 t / s01d4 t), (s01n13 t / s01d4 t), (s01n14 t / s01d4 t)] (1) (1) (1) = s01C3 t / (s01d2 t * s01d4 t) := by
        simp [crs]
        field_simp
        simp only [s01d2, s01d4, s01n6, s01n7, s01n8, s01n12, s01n13, s01n14, s01C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s01C3_ne t h0 h1) (mul_ne_zero (hd2) hd4))
    · have key : ((-704) * t) * -(s01n9 t / s01d3 t) + ((-512) + (-480) * t) * -(s01n10 t / s01d3 t) + ((-1024) + (-288) * t) * (s01n11 t / s01d3 t) - ((-1536) + 304 * t + 207 * t ^ 2) = s01W3 t / s01d3 t := by
        field_simp
        simp only [s01d3, s01n9, s01n10, s01n11, s01W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s01W3_ne t h0 h1) hd3)
lemma s01_joined : JoinedIn valid (Kv (s01v 0)) (Kv (s01v 1)) :=
  piece s01v s01_cont (fun t ht => s01_valid t ht.1 ht.2)
lemma s01_e0 : s01v 0 = ![1, 1, 1, 1, 1, -1, 0, 3 / 2, 3 / 4, 3 / 2, 3 / 4, 0, 3 / 4, 0, 3 / 2] := by
  unfold s01v
  norm_num [s01n0, s01n1, s01n2, s01n3, s01n4, s01n5, s01n6, s01n7, s01n8, s01n9, s01n10, s01n11, s01n12, s01n13, s01n14, s01d0, s01d1, s01d2, s01d3, s01d4]
lemma s01_e1 : s01v 1 = ![36911 / 69824, 118677 / 279296, 49245 / 279296, 4552733 / 4408512, 7670617 / 8817024, -1991475 / 2939008, -66 / 299, 31 / 32, 50 / 299, 73 / 64, 6555 / 15104, -4485 / 15104, 6727 / 20928, -2387 / 10464, 25 / 32] := by
  unfold s01v
  norm_num [s01n0, s01n1, s01n2, s01n3, s01n4, s01n5, s01n6, s01n7, s01n8, s01n9, s01n10, s01n11, s01n12, s01n13, s01n14, s01d0, s01d1, s01d2, s01d3, s01d4]
lemma s01_J : JoinedIn valid (Kv ![1, 1, 1, 1, 1, -1, 0, 3 / 2, 3 / 4, 3 / 2, 3 / 4, 0, 3 / 4, 0, 3 / 2]) (Kv ![36911 / 69824, 118677 / 279296, 49245 / 279296, 4552733 / 4408512, 7670617 / 8817024, -1991475 / 2939008, -66 / 299, 31 / 32, 50 / 299, 73 / 64, 6555 / 15104, -4485 / 15104, 6727 / 20928, -2387 / 10464, 25 / 32]) := by
  have h := s01_joined
  rw [s01_e0, s01_e1] at h
  exact h

noncomputable def s02Ad0 (t : ℝ) : ℝ := 10892544 + 1252992 * t
noncomputable def s02Ad1 (t : ℝ) : ℝ := 343863936 + 4697472 * t + (-30670848) * t ^ 2 + (-4532736) * t ^ 3
noncomputable def s02Ad2 (t : ℝ) : ℝ := 28704 + 6720 * t
noncomputable def s02Ad3 (t : ℝ) : ℝ := 196352 + 50752 * t
noncomputable def s02Ad4 (t : ℝ) : ℝ := 816192 + 99840 * t
noncomputable def s02An0 (t : ℝ) : ℝ := 5758116 + (-2335312) * t + (-112856) * t ^ 2
noncomputable def s02An1 (t : ℝ) : ℝ := 4628403 + (-1385800) * t + (-10988) * t ^ 2
noncomputable def s02An2 (t : ℝ) : ℝ := 1920555 + (-472378) * t + 112072 * t ^ 2
noncomputable def s02An3 (t : ℝ) : ℝ := 355113174 + 5020988 * t + (-18206992) * t ^ 2 + (-3605072) * t ^ 3 + (-301664) * t ^ 4
noncomputable def s02An4 (t : ℝ) : ℝ := 299154063 + 7838636 * t + (-28446304) * t ^ 2 + (-2209520) * t ^ 3 + 727312 * t ^ 4
noncomputable def s02An5 (t : ℝ) : ℝ := (-233002575) + 21663534 * t + 15822692 * t ^ 2 + (-490008) * t ^ 3 + (-20960) * t ^ 4
noncomputable def s02An6 (t : ℝ) : ℝ := (-6336) + (-4314) * t + (-468) * t ^ 2
noncomputable def s02An7 (t : ℝ) : ℝ := 27807 + 1128 * t + (-1260) * t ^ 2
noncomputable def s02An8 (t : ℝ) : ℝ := 4800 + 1034 * t + 52 * t ^ 2
noncomputable def s02An9 (t : ℝ) : ℝ := 223964 + 19657 * t + (-9882) * t ^ 2
noncomputable def s02An10 (t : ℝ) : ℝ := 85215 + 3006 * t + (-3144) * t ^ 2
noncomputable def s02An11 (t : ℝ) : ℝ := (-58305) + (-12207) * t + 3930 * t ^ 2
noncomputable def s02An12 (t : ℝ) : ℝ := 262353 + (-129022) * t
noncomputable def s02An13 (t : ℝ) : ℝ := (-186186) + 23860 * t + 33296 * t ^ 2
noncomputable def s02An14 (t : ℝ) : ℝ := 637650 + (-143052) * t + (-27040) * t ^ 2
noncomputable def s02Av (t : ℝ) : Fin 15 → ℝ := ![s02An0 t / s02Ad0 t, s02An1 t / s02Ad0 t, s02An2 t / s02Ad0 t, s02An3 t / s02Ad1 t, s02An4 t / s02Ad1 t, s02An5 t / s02Ad1 t, s02An6 t / s02Ad2 t, s02An7 t / s02Ad2 t, s02An8 t / s02Ad2 t, s02An9 t / s02Ad3 t, s02An10 t / s02Ad3 t, s02An11 t / s02Ad3 t, s02An12 t / s02Ad4 t, s02An13 t / s02Ad4 t, s02An14 t / s02Ad4 t]
noncomputable def s02AE1 (t : ℝ) : ℝ := 404331411744 + 82395009216 * t + (-11112852096) * t ^ 2 + (-1676922624) * t ^ 3
noncomputable def s02AE2 (t : ℝ) : ℝ := (-2321114724864) + (-871787741760) * t + (-28190208384) * t ^ 2 + 5890779648 * t ^ 3
noncomputable def s02AE3 (t : ℝ) : ℝ := 11183793753600 + (-1261012571520) * t + (-1057988575488) * t ^ 2 + (-87886835712) * t ^ 3
noncomputable def s02AE4 (t : ℝ) : ℝ := 21066452316000 + 2600425581312 * t + (-1426741904640) * t ^ 2 + (-173028652032) * t ^ 3 + 12222488064 * t ^ 4 + 564830208 * t ^ 5
noncomputable def s02AE5 (t : ℝ) : ℝ := 55138668089856 + 18388084079872 * t + (-2631036179200) * t ^ 2 + (-1434005906944) * t ^ 3 + (-88353035264) * t ^ 4 + 5911726080 * t ^ 5
noncomputable def s02AE6 (t : ℝ) : ℝ := 379771298712000 + 126281570044032 * t + (-10869618090240) * t ^ 2 + (-11903193229824) * t ^ 3 + (-1947308673024) * t ^ 4 + (-108425281536) * t ^ 5
noncomputable def s02AE7 (t : ℝ) : ℝ := (-639295488) + (-456685824) * t + (-101729280) * t ^ 2 + (-6988800) * t ^ 3
noncomputable def s02AE8 (t : ℝ) : ℝ := 56360878080 + 20542060032 * t + (-1233807744) * t ^ 2 + (-718039296) * t ^ 3
noncomputable def s02AE9 (t : ℝ) : ℝ := 732187886976 + (-159997863168) * t + (-84879335424) * t ^ 2 + (-6648545280) * t ^ 3
noncomputable def s02AC1 (t : ℝ) : ℝ := (-2926576601167482432) + (-1458988788421827936) * t + 65032890567842496 * t ^ 2 + 137563833205811712 * t ^ 3 + 16988092244368896 * t ^ 4 + (-2043367229898240) * t ^ 5 + (-471268183151616) * t ^ 6 + (-21108500090880) * t ^ 7
noncomputable def s02AW1 (t : ℝ) : ℝ := 549224000 + 23221952 * t + (-21876736) * t ^ 2 + 344832 * t ^ 3
noncomputable def s02AC2 (t : ℝ) : ℝ := (-278883076680) + (-22138898652) * t + 16033873752 * t ^ 2 + 417335040 * t ^ 3 + (-183358080) * t ^ 4
noncomputable def s02AW2 (t : ℝ) : ℝ := (-14494348544) + (-260540800) * t + 759123456 * t ^ 2 + (-46345728) * t ^ 3
noncomputable def s02AC3 (t : ℝ) : ℝ := 18938707146173880000 + 95088305817236160 * t + (-2729420241441648768) * t ^ 2 + (-224246895684546048) * t ^ 3 + 88586743156826112 * t ^ 4 + 12790555124689920 * t ^ 5 + 450619087509504 * t ^ 6 + 4153384796160 * t ^ 7
noncomputable def s02AW3 (t : ℝ) : ℝ := 1559882688 + 257911072 * t + (-84954624) * t ^ 2 + (-10983040) * t ^ 3
noncomputable def s02AL1 (t : ℝ) : ℝ := (-800) + (-64) * t
noncomputable def s02AL2 (t : ℝ) : ℝ := 24128 + (-4992) * t
noncomputable def s02AL3 (t : ℝ) : ℝ := (-2112) + (-768) * t
lemma s02Ad0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02Ad0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02Ad0 t = (1 : ℝ) * ((5000000 : ℝ) + ((5892544 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (7145536 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02Ad0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02Ad1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02Ad1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02Ad1 t = (1 : ℝ) * ((100000000 : ℝ) + ((243863936 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (736289280 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (710315904 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (213357824 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02Ad1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02Ad2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02Ad2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02Ad2 t = (1 : ℝ) * ((10000 : ℝ) + ((18704 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (25424 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02Ad2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02Ad3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02Ad3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02Ad3 t = (1 : ℝ) * ((90000 : ℝ) + ((106352 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (157104 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02Ad3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02Ad4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02Ad4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02Ad4 t = (1 : ℝ) * ((400000 : ℝ) + ((416192 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (516032 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02Ad4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AE1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AE1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AE1 t = (1 : ℝ) * ((200000000000 : ℝ) + ((204331411744 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (695389244448 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (766671401568 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (273936646240 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AE1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AE2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AE2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AE2 t = (-1 : ℝ) * ((1000000000000 : ℝ) + ((1321114724864 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (4835131916352 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (5735109866496 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (2215201895360 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AE2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AE3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AE3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AE3 t = (1 : ℝ) * ((4000000000000 : ℝ) + ((7183793753600 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (20290368689280 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (17971367542272 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (4776905770880 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AE3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AE4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AE4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AE4 t = (1 : ℝ) * ((10000000000000 : ℝ) + ((11066452316000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (57932687161312 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (119639483580608 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (121813822281920 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (61119903375328 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (12079894658912 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AE4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AE5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AE5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AE5 t = (1 : ℝ) * ((20000000000000 : ℝ) + ((35138668089856 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (194081424529152 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (422307981038848 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (452388070933248 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (238396203382016 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (49379268774400 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AE5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AE6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AE6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AE6 t = (1 : ℝ) * ((100000000000000 : ℝ) + ((279771298712000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (1525138063604032 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (3291969649205888 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (3510890359883648 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1845620224332736 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (381224323481408 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AE6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AE7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AE7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AE7 t = (-1 : ℝ) * ((300000000 : ℝ) + ((339295488 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (1474572288 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (2032987392 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (904699392 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AE7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AE8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AE8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AE8 t = (1 : ℝ) * ((20000000000 : ℝ) + ((36360878080 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (129624694272 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (148932946560 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (54951091072 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AE8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AE9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AE9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AE9 t = (1 : ℝ) * ((200000000000 : ℝ) + ((532187886976 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (1436565797760 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (1191688599168 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (280662143104 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AE9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AC1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AC1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AC1 t = (-1 : ℝ) * ((1000000000000000000 : ℝ) + ((1926576601167482432 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 7 + (14945024996594204960 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 6 + (49147008464480256192 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 5 + (88852284581144279968 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 4 + (95392384478552403136 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 3 + (60818307636428046432 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 2 + (21318142878950726720 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 1 + (3168516317484428000 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AC1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AW1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AW1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AW1 t = (1 : ℝ) * ((200000000 : ℝ) + ((349224000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (1070893952 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (1072239168 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (350914048 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AW1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AC2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AC2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AC2 t = (-1 : ℝ) * ((100000000000 : ℝ) + ((178883076680 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (737671205372 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (1123681282284 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (749463920132 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (184754124620 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AC2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AW2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AW2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AW2 t = (-1 : ℝ) * ((7000000000 : ℝ) + ((7494348544 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (22743586432 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (22245003776 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (7042111616 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AW2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AC3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AC3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AC3 t = (1 : ℝ) * ((8000000000000000000 : ℝ) + ((10938707146173880000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 7 + (76666038329034396160 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 6 + (227553959663113248192 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 5 + (370409726600451552512 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 4 + (356653912978432677440 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 3 + (202778041652981426688 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 2 + (62889183026981516608 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 1 + (8181960385618743040 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AC3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AW3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AW3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AW3 t = (1 : ℝ) * ((700000000 : ℝ) + ((859882688 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (2837559136 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (3010515584 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (1021856096 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AW3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AL1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AL1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AL1 t = (-1 : ℝ) * ((400 : ℝ) + ((400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (464 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AL1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AL2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AL2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AL2 t = (1 : ℝ) * ((9000 : ℝ) + ((15128 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (10136 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AL2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02AL3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s02AL3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s02AL3 t = (-1 : ℝ) * ((1000 : ℝ) + ((1112 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1880 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s02AL3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s02A_cont : ContinuousOn s02Av (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s02An0 s02Ad0 (by unfold s02An0; fun_prop) (by unfold s02Ad0; fun_prop) s02Ad0_ne
  · exact cdiv s02An1 s02Ad0 (by unfold s02An1; fun_prop) (by unfold s02Ad0; fun_prop) s02Ad0_ne
  · exact cdiv s02An2 s02Ad0 (by unfold s02An2; fun_prop) (by unfold s02Ad0; fun_prop) s02Ad0_ne
  · exact cdiv s02An3 s02Ad1 (by unfold s02An3; fun_prop) (by unfold s02Ad1; fun_prop) s02Ad1_ne
  · exact cdiv s02An4 s02Ad1 (by unfold s02An4; fun_prop) (by unfold s02Ad1; fun_prop) s02Ad1_ne
  · exact cdiv s02An5 s02Ad1 (by unfold s02An5; fun_prop) (by unfold s02Ad1; fun_prop) s02Ad1_ne
  · exact cdiv s02An6 s02Ad2 (by unfold s02An6; fun_prop) (by unfold s02Ad2; fun_prop) s02Ad2_ne
  · exact cdiv s02An7 s02Ad2 (by unfold s02An7; fun_prop) (by unfold s02Ad2; fun_prop) s02Ad2_ne
  · exact cdiv s02An8 s02Ad2 (by unfold s02An8; fun_prop) (by unfold s02Ad2; fun_prop) s02Ad2_ne
  · exact cdiv s02An9 s02Ad3 (by unfold s02An9; fun_prop) (by unfold s02Ad3; fun_prop) s02Ad3_ne
  · exact cdiv s02An10 s02Ad3 (by unfold s02An10; fun_prop) (by unfold s02Ad3; fun_prop) s02Ad3_ne
  · exact cdiv s02An11 s02Ad3 (by unfold s02An11; fun_prop) (by unfold s02Ad3; fun_prop) s02Ad3_ne
  · exact cdiv s02An12 s02Ad4 (by unfold s02An12; fun_prop) (by unfold s02Ad4; fun_prop) s02Ad4_ne
  · exact cdiv s02An13 s02Ad4 (by unfold s02An13; fun_prop) (by unfold s02Ad4; fun_prop) s02Ad4_ne
  · exact cdiv s02An14 s02Ad4 (by unfold s02An14; fun_prop) (by unfold s02Ad4; fun_prop) s02Ad4_ne
set_option maxHeartbeats 2000000 in
lemma s02A_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s02Av t) ∈ valid := by
  have hd0 := s02Ad0_ne t h0 h1
  have hd1 := s02Ad1_ne t h0 h1
  have hd2 := s02Ad2_ne t h0 h1
  have hd3 := s02Ad3_ne t h0 h1
  have hd4 := s02Ad4_ne t h0 h1
  have e0 : s02Av t 0 = s02An0 t / s02Ad0 t := rfl
  have e1 : s02Av t 1 = s02An1 t / s02Ad0 t := rfl
  have e2 : s02Av t 2 = s02An2 t / s02Ad0 t := rfl
  have e3 : s02Av t 3 = s02An3 t / s02Ad1 t := rfl
  have e4 : s02Av t 4 = s02An4 t / s02Ad1 t := rfl
  have e5 : s02Av t 5 = s02An5 t / s02Ad1 t := rfl
  have e6 : s02Av t 6 = s02An6 t / s02Ad2 t := rfl
  have e7 : s02Av t 7 = s02An7 t / s02Ad2 t := rfl
  have e8 : s02Av t 8 = s02An8 t / s02Ad2 t := rfl
  have e9 : s02Av t 9 = s02An9 t / s02Ad3 t := rfl
  have e10 : s02Av t 10 = s02An10 t / s02Ad3 t := rfl
  have e11 : s02Av t 11 = s02An11 t / s02Ad3 t := rfl
  have e12 : s02Av t 12 = s02An12 t / s02Ad4 t := rfl
  have e13 : s02Av t 13 = s02An13 t / s02Ad4 t := rfl
  have e14 : s02Av t 14 = s02An14 t / s02Ad4 t := rfl
  refine d2_valid _ ((-800) + (-64) * t) ((-1120) + 256 * t) ((-1056) + (-576) * t) ((-1085) + 458 * t + (-48) * t ^ 2) (24128 + (-4992) * t) (21632 + 8320 * t) (31616 + 6656 * t) (27521 + (-10392) * t + 972 * t ^ 2) ((-2112) + (-768) * t) ((-2976)) ((-3936) + (-192) * t) ((-3075) + 916 * t + 52 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s02Ad0, s02An0, s02An1, s02An2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s02Ad2, s02An6, s02An7, s02An8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s02Ad2, s02An6, s02An7, s02An8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s02Ad1, s02An3, s02An4, s02An5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s02Ad3, s02An9, s02An10, s02An11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s02Ad0, s02An0, s02An1, s02An2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s02Ad3, s02An9, s02An10, s02An11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s02Ad3, s02An9, s02An10, s02An11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s02Ad1, s02An3, s02An4, s02An5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s02Ad4, s02An12, s02An13, s02An14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s02Ad0, s02An0, s02An1, s02An2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s02Ad2, s02An6, s02An7, s02An8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s02Ad1, s02An3, s02An4, s02An5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s02Ad4, s02An12, s02An13, s02An14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s02Ad4, s02An12, s02An13, s02An14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-800) + (-64) * t) + (0 : ℝ) * ((-1120) + 256 * t) + (0 : ℝ) * ((-1056) + (-576) * t) = s02AL1 t := by
      unfold s02AL1
      ring
    rw [key]
    exact s02AL1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (24128 + (-4992) * t) + (0 : ℝ) * (21632 + 8320 * t) + (0 : ℝ) * (31616 + 6656 * t) = s02AL2 t := by
      unfold s02AL2
      ring
    rw [key]
    exact s02AL2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-2112) + (-768) * t) + (0 : ℝ) * ((-2976)) + (0 : ℝ) * ((-3936) + (-192) * t) = s02AL3 t := by
      unfold s02AL3
      ring
    rw [key]
    exact s02AL3_ne t h0 h1
  · refine ⟨(1), (-1), (0), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s02AE1 t / (s02Ad0 t * s02Ad2 t)) ?_ (div_ne_zero (s02AE1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s02Ad0, s02Ad2, s02An0, s02An1, s02An2, s02An6, s02An7, s02An8, s02AE1]
    ring
  · refine ⟨(1), (0), (-1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s02AE2 t / (s02Ad0 t * s02Ad3 t)) ?_ (div_ne_zero (s02AE2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s02Ad0, s02Ad3, s02An0, s02An1, s02An2, s02An9, s02An10, s02An11, s02AE2]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s02AE3 t / (s02Ad0 t * s02Ad4 t)) ?_ (div_ne_zero (s02AE3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s02Ad0, s02Ad4, s02An0, s02An1, s02An2, s02An12, s02An13, s02An14, s02AE3]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s02AE4 t / (s02Ad1 t * s02Ad2 t)) ?_ (div_ne_zero (s02AE4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s02Ad1, s02Ad2, s02An3, s02An4, s02An5, s02An6, s02An7, s02An8, s02AE4]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s02AE5 t / (s02Ad1 t * s02Ad3 t)) ?_ (div_ne_zero (s02AE5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s02Ad1, s02Ad3, s02An3, s02An4, s02An5, s02An9, s02An10, s02An11, s02AE5]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s02AE6 t / (s02Ad1 t * s02Ad4 t)) ?_ (div_ne_zero (s02AE6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s02Ad1, s02Ad4, s02An3, s02An4, s02An5, s02An12, s02An13, s02An14, s02AE6]
    ring
  · refine ⟨(1), (0), (-1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s02AE7 t / (s02Ad2 t * s02Ad2 t)) ?_ (div_ne_zero (s02AE7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s02Ad2, s02An6, s02An7, s02An8, s02AE7]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s02AE8 t / (s02Ad3 t * s02Ad3 t)) ?_ (div_ne_zero (s02AE8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s02Ad3, s02An9, s02An10, s02An11, s02AE8]
    ring
  · refine ⟨(1), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s02AE9 t / (s02Ad4 t * s02Ad4 t)) ?_ (div_ne_zero (s02AE9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s02Ad4, s02An12, s02An13, s02An14, s02AE9]
    ring
  · refine ⟨1, 3, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s02An6 t / s02Ad2 t), (s02An7 t / s02Ad2 t), (s02An8 t / s02Ad2 t)] ![(s02An3 t / s02Ad1 t), (s02An4 t / s02Ad1 t), (s02An5 t / s02Ad1 t)] ![(s02An9 t / s02Ad3 t), (s02An10 t / s02Ad3 t), (s02An11 t / s02Ad3 t)] (1) (1) (1) = s02AC1 t / (s02Ad1 t * s02Ad2 t * s02Ad3 t) := by
        simp [crs]
        field_simp
        simp only [s02Ad1, s02Ad2, s02Ad3, s02An3, s02An4, s02An5, s02An6, s02An7, s02An8, s02An9, s02An10, s02An11, s02AC1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s02AC1_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd3))
    · have key : ((-800) + (-64) * t) * -(s02An9 t / s02Ad3 t) + ((-1120) + 256 * t) * -(s02An10 t / s02Ad3 t) + ((-1056) + (-576) * t) * (s02An11 t / s02Ad3 t) - ((-1085) + 458 * t + (-48) * t ^ 2) = s02AW1 t / s02Ad3 t := by
        field_simp
        simp only [s02Ad3, s02An9, s02An10, s02An11, s02AW1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s02AW1_ne t h0 h1) hd3)
  · refine ⟨1, 2, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s02An9 t / s02Ad3 t), (s02An10 t / s02Ad3 t), (s02An11 t / s02Ad3 t)] ![(s02An9 t / s02Ad3 t), -(s02An10 t / s02Ad3 t), -(s02An11 t / s02Ad3 t)] ![(s02An12 t / s02Ad4 t), (s02An13 t / s02Ad4 t), (s02An14 t / s02Ad4 t)] (1) (1) (1) = s02AC2 t / (s02Ad3 t * s02Ad4 t) := by
        simp [crs]
        field_simp
        simp only [s02Ad3, s02Ad4, s02An9, s02An10, s02An11, s02An12, s02An13, s02An14, s02AC2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s02AC2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : (24128 + (-4992) * t) * -(s02An9 t / s02Ad3 t) + (21632 + 8320 * t) * -(s02An10 t / s02Ad3 t) + (31616 + 6656 * t) * (s02An11 t / s02Ad3 t) - (27521 + (-10392) * t + 972 * t ^ 2) = s02AW2 t / s02Ad3 t := by
        field_simp
        simp only [s02Ad3, s02An9, s02An10, s02An11, s02AW2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s02AW2_ne t h0 h1) hd3)
  · refine ⟨1, 2, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s02An6 t / s02Ad2 t), (s02An7 t / s02Ad2 t), (s02An8 t / s02Ad2 t)] ![-(s02An3 t / s02Ad1 t), (s02An4 t / s02Ad1 t), -(s02An5 t / s02Ad1 t)] ![(s02An12 t / s02Ad4 t), (s02An13 t / s02Ad4 t), (s02An14 t / s02Ad4 t)] (1) (1) (1) = s02AC3 t / (s02Ad1 t * s02Ad2 t * s02Ad4 t) := by
        simp [crs]
        field_simp
        simp only [s02Ad1, s02Ad2, s02Ad4, s02An3, s02An4, s02An5, s02An6, s02An7, s02An8, s02An12, s02An13, s02An14, s02AC3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s02AC3_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd4))
    · have key : ((-2112) + (-768) * t) * -(s02An9 t / s02Ad3 t) + ((-2976)) * -(s02An10 t / s02Ad3 t) + ((-3936) + (-192) * t) * (s02An11 t / s02Ad3 t) - ((-3075) + 916 * t + 52 * t ^ 2) = s02AW3 t / s02Ad3 t := by
        field_simp
        simp only [s02Ad3, s02An9, s02An10, s02An11, s02AW3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s02AW3_ne t h0 h1) hd3)
lemma s02A_joined : JoinedIn valid (Kv (s02Av 0)) (Kv (s02Av 1)) :=
  piece s02Av s02A_cont (fun t ht => s02A_valid t ht.1 ht.2)
lemma s02A_e0 : s02Av 0 = ![36911 / 69824, 118677 / 279296, 49245 / 279296, 4552733 / 4408512, 7670617 / 8817024, -1991475 / 2939008, -66 / 299, 31 / 32, 50 / 299, 73 / 64, 6555 / 15104, -4485 / 15104, 6727 / 20928, -2387 / 10464, 25 / 32] := by
  unfold s02Av
  norm_num [s02An0, s02An1, s02An2, s02An3, s02An4, s02An5, s02An6, s02An7, s02An8, s02An9, s02An10, s02An11, s02An12, s02An13, s02An14, s02Ad0, s02Ad1, s02Ad2, s02Ad3, s02Ad4]
lemma s02A_e1 : s02Av 1 = ![91943 / 337376, 1077205 / 4048512, 173361 / 1349504, 18778913 / 17408768, 92354729 / 104452608, -21780813 / 34817536, -1853 / 5904, 25 / 32, 109 / 656, 787 / 832, 3151 / 9152, -1233 / 4576, 133331 / 916032, -21505 / 152672, 49 / 96] := by
  unfold s02Av
  norm_num [s02An0, s02An1, s02An2, s02An3, s02An4, s02An5, s02An6, s02An7, s02An8, s02An9, s02An10, s02An11, s02An12, s02An13, s02An14, s02Ad0, s02Ad1, s02Ad2, s02Ad3, s02Ad4]
lemma s02A_J : JoinedIn valid (Kv ![36911 / 69824, 118677 / 279296, 49245 / 279296, 4552733 / 4408512, 7670617 / 8817024, -1991475 / 2939008, -66 / 299, 31 / 32, 50 / 299, 73 / 64, 6555 / 15104, -4485 / 15104, 6727 / 20928, -2387 / 10464, 25 / 32]) (Kv ![91943 / 337376, 1077205 / 4048512, 173361 / 1349504, 18778913 / 17408768, 92354729 / 104452608, -21780813 / 34817536, -1853 / 5904, 25 / 32, 109 / 656, 787 / 832, 3151 / 9152, -1233 / 4576, 133331 / 916032, -21505 / 152672, 49 / 96]) := by
  have h := s02A_joined
  rw [s02A_e0, s02A_e1] at h
  exact h

noncomputable def s03d0 (t : ℝ) : ℝ := 12145536 + 35568000 * t + 18769920 * t ^ 2 + 1008384 * t ^ 3
noncomputable def s03d1 (t : ℝ) : ℝ := 313357824 + (-182936832) * t + 7453056 * t ^ 2 + 1642368 * t ^ 3
noncomputable def s03d2 (t : ℝ) : ℝ := 70848 + 28608 * t + 1728 * t ^ 2
noncomputable def s03d3 (t : ℝ) : ℝ := 494208 + 719680 * t + 45760 * t ^ 2
noncomputable def s03d4 (t : ℝ) : ℝ := 916032 + 1939392 * t + (-144768) * t ^ 2
noncomputable def s03n0 (t : ℝ) : ℝ := 3309948 + 16344701 * t + 9521844 * t ^ 2 + (-4250648) * t ^ 3 + (-303039) * t ^ 4
noncomputable def s03n1 (t : ℝ) : ℝ := 3231615 + 7075498 * t + 7530261 * t ^ 2 + (-4097824) * t ^ 3 + (-315867) * t ^ 4
noncomputable def s03n2 (t : ℝ) : ℝ := 1560249 + (-474802) * t + (-9285534) * t ^ 2 + 3423979 * t ^ 3 + (-438738) * t ^ 4
noncomputable def s03n3 (t : ℝ) : ℝ := 338020434 + (-205381357) * t + 27663828 * t ^ 2 + (-1758320) * t ^ 3 + (-345999) * t ^ 4
noncomputable def s03n4 (t : ℝ) : ℝ := 277064187 + (-180895272) * t + 19979711 * t ^ 2 + 1696276 * t ^ 3 + (-45519) * t ^ 4
noncomputable def s03n5 (t : ℝ) : ℝ := (-196027317) + 119883328 * t + (-9582904) * t ^ 2 + (-3372651) * t ^ 3 + 772578 * t ^ 4
noncomputable def s03n6 (t : ℝ) : ℝ := (-22236) + 9017 * t + (-13079) * t ^ 2 + (-1092) * t ^ 3
noncomputable def s03n7 (t : ℝ) : ℝ := 55350 + 11280 * t + (-3120) * t ^ 2 + (-270) * t ^ 3
noncomputable def s03n8 (t : ℝ) : ℝ := 11772 + (-5261) * t + 7160 * t ^ 2 + 273 * t ^ 3
noncomputable def s03n9 (t : ℝ) : ℝ := 467478 + 622543 * t + (-41485) * t ^ 2 + (-5390) * t ^ 3
noncomputable def s03n10 (t : ℝ) : ℝ := 170154 + 475743 * t + (-51945) * t ^ 2 + (-5364) * t ^ 3
noncomputable def s03n11 (t : ℝ) : ℝ := (-133164) + (-378432) * t + 23964 * t ^ 2 + 7152 * t ^ 3
noncomputable def s03n12 (t : ℝ) : ℝ := 133331 + 571215 * t + (-272765) * t ^ 2 + 28575 * t ^ 3
noncomputable def s03n13 (t : ℝ) : ℝ := (-129030) + (-586503) * t + 114090 * t ^ 2 + 17145 * t ^ 3
noncomputable def s03n14 (t : ℝ) : ℝ := 467558 + 794287 * t + (-488033) * t ^ 2 + 30914 * t ^ 3
noncomputable def s03v (t : ℝ) : Fin 15 → ℝ := ![s03n0 t / s03d0 t, s03n1 t / s03d0 t, s03n2 t / s03d0 t, s03n3 t / s03d1 t, s03n4 t / s03d1 t, s03n5 t / s03d1 t, s03n6 t / s03d2 t, s03n7 t / s03d2 t, s03n8 t / s03d2 t, s03n9 t / s03d3 t, s03n10 t / s03d3 t, s03n11 t / s03d3 t, s03n12 t / s03d4 t, s03n13 t / s03d4 t, s03n14 t / s03d4 t]
noncomputable def s03E1 (t : ℝ) : ℝ := 947873292480 + 3446009640576 * t + 2064139181376 * t ^ 2 + 547083267072 * t ^ 3 + 218426806848 * t ^ 4 + 25574274048 * t ^ 5 + 851058432 * t ^ 6
noncomputable def s03E2 (t : ℝ) : ℝ := (-6899925337344) + (-29957151045120) * t + (-35124900883904) * t ^ 2 + (-9872121499136) * t ^ 3 + (-6004969849216) * t ^ 4 + (-213898245184) * t ^ 5 + 9811636224 * t ^ 6
noncomputable def s03E3 (t : ℝ) : ℝ := 8776905770880 + 48147626896512 * t + 82801578609984 * t ^ 2 + 29898992872320 * t ^ 3 + (-26329258011264) * t ^ 4 + 978483240384 * t ^ 5 + (-3903349632) * t ^ 6
noncomputable def s03E4 (t : ℝ) : ℝ := 44159789317824 + 4941685541952 * t + (-24196163954112) * t ^ 2 + 6336218395968 * t ^ 3 + 243697768896 * t ^ 4 + (-115179978816) * t ^ 5 + (-6566085504) * t ^ 6
noncomputable def s03E5 (t : ℝ) : ℝ := 159323051347200 + 11858578727424 * t + 2312705686720 * t ^ 2 + (-8477718564224) * t ^ 3 + (-400083124480) * t ^ 4 + (-360024663232) * t ^ 5 + (-23860791552) * t ^ 6
noncomputable def s03E6 (t : ℝ) : ℝ := 481224323481408 + 524263937169024 * t + (-463485455117568) * t ^ 2 + 64852020657216 * t ^ 3 + (-4303409535360) * t ^ 4 + (-200155048704) * t ^ 5 + 37907011584 * t ^ 6
noncomputable def s03E7 (t : ℝ) : ℝ := (-7969549824) + 82751616 * t + (-3582559872) * t ^ 2 + (-2173962240) * t ^ 3 + (-255726720) * t ^ 4 + (-8491392) * t ^ 5
noncomputable def s03E8 (t : ℝ) : ℝ := 299804364288 + 1280864033280 * t + 1182195321216 * t ^ 2 + (-43457296896) * t ^ 3 + (-24962221440) * t ^ 4 + (-1145464320) * t ^ 5
noncomputable def s03E9 (t : ℝ) : ℝ := 480662143104 + 3138655118976 * t + 3705831981696 * t ^ 2 + (-1814787531648) * t ^ 3 + 156342950400 * t ^ 4 + (-3309396480) * t ^ 5
noncomputable def s03C1 (t : ℝ) : ℝ := (-12386448486239443200) + (-519111453192793344) * t + (-527905718461826112) * t ^ 2 + 884354277038424576 * t ^ 3 + 103018879415610560 * t ^ 4 + 51608712603916480 * t ^ 5 + (-13952694639764672) * t ^ 6 + (-4353522503940928) * t ^ 7 + (-334609494227712) * t ^ 8 + (-8059021398720) * t ^ 9
noncomputable def s03W1 (t : ℝ) : ℝ := 1101828096 + 1786188672 * t + (-517422464) * t ^ 2 + 21980288 * t ^ 3 + 4117888 * t ^ 4
noncomputable def s03C2 (t : ℝ) : ℝ := (-569508249240) + (-2414701359504) * t + (-1940076142662) * t ^ 2 + 779461073538 * t ^ 3 + (-52945669770) * t ^ 4 + (-3637931010) * t ^ 5 + 288443736 * t ^ 6
noncomputable def s03W2 (t : ℝ) : ℝ := (-28084223232) + (-42567051904) * t + 16035643520 * t ^ 2 + (-93077504) * t ^ 3 + (-89862656) * t ^ 4
noncomputable def s03C3 (t : ℝ) : ℝ := 32363920771237486080 + 75631967477434535616 * t + (-35827506619447787136) * t ^ 2 + (-37893811446748049856) * t ^ 3 + 24290378687804398656 * t ^ 4 + (-3539278776059375424) * t ^ 5 + (-121799507461546944) * t ^ 6 + 31929415858204032 * t ^ 7 + 656590037365824 * t ^ 8 + 3285312509952 * t ^ 9
noncomputable def s03W3 (t : ℝ) : ℝ := 6887424384 + 12031166528 * t + (-1551293568) * t ^ 2 + (-265593344) * t ^ 3 + (-7703232) * t ^ 4
noncomputable def s03L1 (t : ℝ) : ℝ := (-864) + (-32) * t
noncomputable def s03L2 (t : ℝ) : ℝ := 19136 + (-11648) * t
noncomputable def s03L3 (t : ℝ) : ℝ := (-5760) + (-576) * t
lemma s03d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03d0 t = (1 : ℝ) * ((6000000 : ℝ) + ((6145536 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (54004608 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (108342528 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (61491840 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03d1 t = (1 : ℝ) * ((60000000 : ℝ) + ((253357824 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (577136640 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (401652864 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (79516416 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03d2 t = (1 : ℝ) * ((30000 : ℝ) + ((40848 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (110304 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (71184 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03d3 t = (1 : ℝ) * ((200000 : ℝ) + ((294208 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (1308096 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (1059648 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03d4 t = (1 : ℝ) * ((400000 : ℝ) + ((516032 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (2971456 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (2310656 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03E1 t = (1 : ℝ) * ((400000000000 : ℝ) + ((547873292480 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (6733249395456 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (27512286771456 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (54221202247936 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (56922707489280 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (30877522372224 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (6849957520832 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03E2 t = (-1 : ℝ) * ((3000000000000 : ℝ) + ((3899925337344 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (53356703069184 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (243409536169664 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (527941742232832 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (604441130161408 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (355525113226304 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (85063155223680 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03E3 t = (1 : ℝ) * ((4000000000000 : ℝ) + ((4776905770880 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (76809061521792 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (395193299655744 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (938119691694976 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1113307047793920 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (638622829382592 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (140270426029184 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03E4 t = (1 : ℝ) * ((10000000000000 : ℝ) + ((34159789317824 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (209900421448896 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (512909103523008 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (642164204355520 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (435889064419008 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (152263378547136 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (21363481006208 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03E5 t = (1 : ℝ) * ((70000000000000 : ℝ) + ((89323051347200 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (547796886810624 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1401451369531840 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1905819918400896 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1446474552785408 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (577888677862336 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (94232648617856 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03E6 t = (1 : ℝ) * ((200000000000000 : ℝ) + ((281224323481408 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (2211609878057472 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (6376199082948672 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (9078036041505344 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (6870344145642240 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (2640472894115520 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (402389168617600 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03E7 t = (-1 : ℝ) * ((3000000000 : ℝ) + ((4969549824 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (24764997504 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (52947051648 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (62120630400 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (39868073472 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (10907538432 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03E8 t = (1 : ℝ) * ((100000000000 : ℝ) + ((199804364288 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (2279885854720 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (8303695097216 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (13186356509312 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (9557187102976 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (2593298736128 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03E9 t = (1 : ℝ) * ((200000000000 : ℝ) + ((280662143104 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (4541965834496 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (19067073888640 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (30941260558336 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (21602195023616 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (5463395266048 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03C1 t = (-1 : ℝ) * ((6000000000000000000 : ℝ) + ((6386448486239443200 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 9 + (57997147829347782144 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 8 + (234592942848624128064 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 7 + (553807779285705800640 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 6 + (839439626191018460800 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 5 + (845674993870570953280 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 4 + (565098857878373071616 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 3 + (240974342662783779008 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 2 + (59349512859627255744 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 1 + (6413132674495443072 : ℝ) * t ^ 9 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03W1 t = (1 : ℝ) * ((500000000 : ℝ) + ((601828096 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (4193501056 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (8452112128 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (6753013760 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (1896692480 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03C2 t = (-1 : ℝ) * ((200000000000 : ℝ) + ((369508249240 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (4631750854944 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (19556206678782 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (38518022076950 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (39044656638768 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (19822006913544 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (4001119834912 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03W2 t = (-1 : ℝ) * ((10000000000 : ℝ) + ((18084223232 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (114903944832 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (220170851584 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (168059839104 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (44798571776 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03C3 t = (1 : ℝ) * ((10000000000000000000 : ℝ) + ((22363920771237486080 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 9 + (276907254418571910336 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 8 + (1374329380964577996672 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 7 + (3707578076369233268160 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 6 + (6097794066911169810240 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 5 + (6407634451877410059456 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 4 + (4330745435170994216256 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 3 + (1823346071538253515648 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 2 + (435169506978144475200 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 1 + (44936459877967740800 : ℝ) * t ^ 9 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03W3 t = (1 : ℝ) * ((3000000000 : ℝ) + ((3887424384 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (27580864064 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (57866752320 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (48275016640 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (14094000768 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03L1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03L1 t = (-1 : ℝ) * ((400 : ℝ) + ((464 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (496 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03L1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03L2 t = (1 : ℝ) * ((3000 : ℝ) + ((16136 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (4488 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s03L3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s03L3 t = (-1 : ℝ) * ((2000 : ℝ) + ((3760 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (4336 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s03L3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s03_cont : ContinuousOn s03v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s03n0 s03d0 (by unfold s03n0; fun_prop) (by unfold s03d0; fun_prop) s03d0_ne
  · exact cdiv s03n1 s03d0 (by unfold s03n1; fun_prop) (by unfold s03d0; fun_prop) s03d0_ne
  · exact cdiv s03n2 s03d0 (by unfold s03n2; fun_prop) (by unfold s03d0; fun_prop) s03d0_ne
  · exact cdiv s03n3 s03d1 (by unfold s03n3; fun_prop) (by unfold s03d1; fun_prop) s03d1_ne
  · exact cdiv s03n4 s03d1 (by unfold s03n4; fun_prop) (by unfold s03d1; fun_prop) s03d1_ne
  · exact cdiv s03n5 s03d1 (by unfold s03n5; fun_prop) (by unfold s03d1; fun_prop) s03d1_ne
  · exact cdiv s03n6 s03d2 (by unfold s03n6; fun_prop) (by unfold s03d2; fun_prop) s03d2_ne
  · exact cdiv s03n7 s03d2 (by unfold s03n7; fun_prop) (by unfold s03d2; fun_prop) s03d2_ne
  · exact cdiv s03n8 s03d2 (by unfold s03n8; fun_prop) (by unfold s03d2; fun_prop) s03d2_ne
  · exact cdiv s03n9 s03d3 (by unfold s03n9; fun_prop) (by unfold s03d3; fun_prop) s03d3_ne
  · exact cdiv s03n10 s03d3 (by unfold s03n10; fun_prop) (by unfold s03d3; fun_prop) s03d3_ne
  · exact cdiv s03n11 s03d3 (by unfold s03n11; fun_prop) (by unfold s03d3; fun_prop) s03d3_ne
  · exact cdiv s03n12 s03d4 (by unfold s03n12; fun_prop) (by unfold s03d4; fun_prop) s03d4_ne
  · exact cdiv s03n13 s03d4 (by unfold s03n13; fun_prop) (by unfold s03d4; fun_prop) s03d4_ne
  · exact cdiv s03n14 s03d4 (by unfold s03n14; fun_prop) (by unfold s03d4; fun_prop) s03d4_ne
set_option maxHeartbeats 2000000 in
lemma s03_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s03v t) ∈ valid := by
  have hd0 := s03d0_ne t h0 h1
  have hd1 := s03d1_ne t h0 h1
  have hd2 := s03d2_ne t h0 h1
  have hd3 := s03d3_ne t h0 h1
  have hd4 := s03d4_ne t h0 h1
  have e0 : s03v t 0 = s03n0 t / s03d0 t := rfl
  have e1 : s03v t 1 = s03n1 t / s03d0 t := rfl
  have e2 : s03v t 2 = s03n2 t / s03d0 t := rfl
  have e3 : s03v t 3 = s03n3 t / s03d1 t := rfl
  have e4 : s03v t 4 = s03n4 t / s03d1 t := rfl
  have e5 : s03v t 5 = s03n5 t / s03d1 t := rfl
  have e6 : s03v t 6 = s03n6 t / s03d2 t := rfl
  have e7 : s03v t 7 = s03n7 t / s03d2 t := rfl
  have e8 : s03v t 8 = s03n8 t / s03d2 t := rfl
  have e9 : s03v t 9 = s03n9 t / s03d3 t := rfl
  have e10 : s03v t 10 = s03n10 t / s03d3 t := rfl
  have e11 : s03v t 11 = s03n11 t / s03d3 t := rfl
  have e12 : s03v t 12 = s03n12 t / s03d4 t := rfl
  have e13 : s03v t 13 = s03n13 t / s03d4 t := rfl
  have e14 : s03v t 14 = s03n14 t / s03d4 t := rfl
  refine d2_valid _ ((-864) + (-32) * t) ((-864) + 416 * t) ((-1632) + (-128) * t) ((-675) + 460 * t + (-65) * t ^ 2) (19136 + (-11648) * t) (29952 + 3328 * t) (38272 + 2496 * t) (18101 + (-13272) * t + 1372 * t ^ 2) ((-5760) + (-576) * t) ((-5952) + 960 * t) ((-8256) + (-576) * t) ((-4214) + 1469 * t + 123 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s03d0, s03n0, s03n1, s03n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s03d2, s03n6, s03n7, s03n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s03d2, s03n6, s03n7, s03n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s03d1, s03n3, s03n4, s03n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s03d3, s03n9, s03n10, s03n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s03d0, s03n0, s03n1, s03n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s03d3, s03n9, s03n10, s03n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s03d3, s03n9, s03n10, s03n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s03d1, s03n3, s03n4, s03n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s03d4, s03n12, s03n13, s03n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s03d0, s03n0, s03n1, s03n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s03d2, s03n6, s03n7, s03n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s03d1, s03n3, s03n4, s03n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s03d4, s03n12, s03n13, s03n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s03d4, s03n12, s03n13, s03n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-864) + (-32) * t) + (0 : ℝ) * ((-864) + 416 * t) + (0 : ℝ) * ((-1632) + (-128) * t) = s03L1 t := by
      unfold s03L1
      ring
    rw [key]
    exact s03L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (19136 + (-11648) * t) + (0 : ℝ) * (29952 + 3328 * t) + (0 : ℝ) * (38272 + 2496 * t) = s03L2 t := by
      unfold s03L2
      ring
    rw [key]
    exact s03L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-5760) + (-576) * t) + (0 : ℝ) * ((-5952) + 960 * t) + (0 : ℝ) * ((-8256) + (-576) * t) = s03L3 t := by
      unfold s03L3
      ring
    rw [key]
    exact s03L3_ne t h0 h1
  · refine ⟨(1), (-1), (0), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s03E1 t / (s03d0 t * s03d2 t)) ?_ (div_ne_zero (s03E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s03d0, s03d2, s03n0, s03n1, s03n2, s03n6, s03n7, s03n8, s03E1]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s03E2 t / (s03d0 t * s03d3 t)) ?_ (div_ne_zero (s03E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s03d0, s03d3, s03n0, s03n1, s03n2, s03n9, s03n10, s03n11, s03E2]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s03E3 t / (s03d0 t * s03d4 t)) ?_ (div_ne_zero (s03E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s03d0, s03d4, s03n0, s03n1, s03n2, s03n12, s03n13, s03n14, s03E3]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s03E4 t / (s03d1 t * s03d2 t)) ?_ (div_ne_zero (s03E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s03d1, s03d2, s03n3, s03n4, s03n5, s03n6, s03n7, s03n8, s03E4]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s03E5 t / (s03d1 t * s03d3 t)) ?_ (div_ne_zero (s03E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s03d1, s03d3, s03n3, s03n4, s03n5, s03n9, s03n10, s03n11, s03E5]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s03E6 t / (s03d1 t * s03d4 t)) ?_ (div_ne_zero (s03E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s03d1, s03d4, s03n3, s03n4, s03n5, s03n12, s03n13, s03n14, s03E6]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s03E7 t / (s03d2 t * s03d2 t)) ?_ (div_ne_zero (s03E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s03d2, s03n6, s03n7, s03n8, s03E7]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s03E8 t / (s03d3 t * s03d3 t)) ?_ (div_ne_zero (s03E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s03d3, s03n9, s03n10, s03n11, s03E8]
    ring
  · refine ⟨(1), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s03E9 t / (s03d4 t * s03d4 t)) ?_ (div_ne_zero (s03E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s03d4, s03n12, s03n13, s03n14, s03E9]
    ring
  · refine ⟨1, 3, 4, 15, (1), (0), (1), ?_, ?_⟩
    · have key : crs ![(s03n6 t / s03d2 t), (s03n7 t / s03d2 t), (s03n8 t / s03d2 t)] ![(s03n3 t / s03d1 t), (s03n4 t / s03d1 t), (s03n5 t / s03d1 t)] ![(s03n9 t / s03d3 t), (s03n10 t / s03d3 t), (s03n11 t / s03d3 t)] (1) (0) (1) = s03C1 t / (s03d1 t * s03d2 t * s03d3 t) := by
        simp [crs]
        field_simp
        simp only [s03d1, s03d2, s03d3, s03n3, s03n4, s03n5, s03n6, s03n7, s03n8, s03n9, s03n10, s03n11, s03C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s03C1_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd3))
    · have key : ((-864) + (-32) * t) * -(s03n9 t / s03d3 t) + ((-864) + 416 * t) * -(s03n10 t / s03d3 t) + ((-1632) + (-128) * t) * (s03n11 t / s03d3 t) - ((-675) + 460 * t + (-65) * t ^ 2) = s03W1 t / s03d3 t := by
        field_simp
        simp only [s03d3, s03n9, s03n10, s03n11, s03W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s03W1_ne t h0 h1) hd3)
  · refine ⟨1, 2, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s03n9 t / s03d3 t), (s03n10 t / s03d3 t), (s03n11 t / s03d3 t)] ![(s03n9 t / s03d3 t), -(s03n10 t / s03d3 t), -(s03n11 t / s03d3 t)] ![(s03n12 t / s03d4 t), (s03n13 t / s03d4 t), (s03n14 t / s03d4 t)] (1) (1) (1) = s03C2 t / (s03d3 t * s03d4 t) := by
        simp [crs]
        field_simp
        simp only [s03d3, s03d4, s03n9, s03n10, s03n11, s03n12, s03n13, s03n14, s03C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s03C2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : (19136 + (-11648) * t) * -(s03n9 t / s03d3 t) + (29952 + 3328 * t) * -(s03n10 t / s03d3 t) + (38272 + 2496 * t) * (s03n11 t / s03d3 t) - (18101 + (-13272) * t + 1372 * t ^ 2) = s03W2 t / s03d3 t := by
        field_simp
        simp only [s03d3, s03n9, s03n10, s03n11, s03W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s03W2_ne t h0 h1) hd3)
  · refine ⟨1, 2, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s03n6 t / s03d2 t), (s03n7 t / s03d2 t), (s03n8 t / s03d2 t)] ![-(s03n3 t / s03d1 t), (s03n4 t / s03d1 t), -(s03n5 t / s03d1 t)] ![(s03n12 t / s03d4 t), (s03n13 t / s03d4 t), (s03n14 t / s03d4 t)] (1) (1) (1) = s03C3 t / (s03d1 t * s03d2 t * s03d4 t) := by
        simp [crs]
        field_simp
        simp only [s03d1, s03d2, s03d4, s03n3, s03n4, s03n5, s03n6, s03n7, s03n8, s03n12, s03n13, s03n14, s03C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s03C3_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd4))
    · have key : ((-5760) + (-576) * t) * -(s03n9 t / s03d3 t) + ((-5952) + 960 * t) * -(s03n10 t / s03d3 t) + ((-8256) + (-576) * t) * (s03n11 t / s03d3 t) - ((-4214) + 1469 * t + 123 * t ^ 2) = s03W3 t / s03d3 t := by
        field_simp
        simp only [s03d3, s03n9, s03n10, s03n11, s03W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s03W3_ne t h0 h1) hd3)
lemma s03_joined : JoinedIn valid (Kv (s03v 0)) (Kv (s03v 1)) :=
  piece s03v s03_cont (fun t ht => s03_valid t ht.1 ht.2)
lemma s03_e0 : s03v 0 = ![91943 / 337376, 1077205 / 4048512, 173361 / 1349504, 18778913 / 17408768, 92354729 / 104452608, -21780813 / 34817536, -1853 / 5904, 25 / 32, 109 / 656, 787 / 832, 3151 / 9152, -1233 / 4576, 133331 / 916032, -21505 / 152672, 49 / 96] := by
  unfold s03v
  norm_num [s03n0, s03n1, s03n2, s03n3, s03n4, s03n5, s03n6, s03n7, s03n8, s03n9, s03n10, s03n11, s03n12, s03n13, s03n14, s03d0, s03d1, s03d2, s03d3, s03d4]
lemma s03_e1 : s03v 1 = ![315677 / 865280, 344197 / 1730560, -66857 / 865280, 2028187 / 1788672, 3020497 / 3577344, -1132397 / 1788672, -4565 / 16864, 5 / 8, 581 / 4216, 53 / 64, 11319 / 24224, -1155 / 3028, 2951 / 17376, -2497 / 11584, 19 / 64] := by
  unfold s03v
  norm_num [s03n0, s03n1, s03n2, s03n3, s03n4, s03n5, s03n6, s03n7, s03n8, s03n9, s03n10, s03n11, s03n12, s03n13, s03n14, s03d0, s03d1, s03d2, s03d3, s03d4]
lemma s03_J : JoinedIn valid (Kv ![91943 / 337376, 1077205 / 4048512, 173361 / 1349504, 18778913 / 17408768, 92354729 / 104452608, -21780813 / 34817536, -1853 / 5904, 25 / 32, 109 / 656, 787 / 832, 3151 / 9152, -1233 / 4576, 133331 / 916032, -21505 / 152672, 49 / 96]) (Kv ![315677 / 865280, 344197 / 1730560, -66857 / 865280, 2028187 / 1788672, 3020497 / 3577344, -1132397 / 1788672, -4565 / 16864, 5 / 8, 581 / 4216, 53 / 64, 11319 / 24224, -1155 / 3028, 2951 / 17376, -2497 / 11584, 19 / 64]) := by
  have h := s03_joined
  rw [s03_e0, s03_e1] at h
  exact h

noncomputable def s04d0 (t : ℝ) : ℝ := 1730560 + 127360 * t + 384 * t ^ 2
noncomputable def s04d1 (t : ℝ) : ℝ := 3577344 + (-504704) * t + 6656 * t ^ 2 + 256 * t ^ 3
noncomputable def s04d2 (t : ℝ) : ℝ := 33728 + 320 * t
noncomputable def s04d3 (t : ℝ) : ℝ := 96896 + 5696 * t
noncomputable def s04d4 (t : ℝ) : ℝ := 69504 + 3904 * t + (-128) * t ^ 2
noncomputable def s04n0 (t : ℝ) : ℝ := 631354 + 36947 * t + (-6512) * t ^ 2 + (-273) * t ^ 3
noncomputable def s04n1 (t : ℝ) : ℝ := 344197 + (-15485) * t + (-4741) * t ^ 2 + (-313) * t ^ 3 + (-6) * t ^ 4
noncomputable def s04n2 (t : ℝ) : ℝ := (-133714) + (-12465) * t + 3066 * t ^ 2 + 107 * t ^ 3 + (-6) * t ^ 4
noncomputable def s04n3 (t : ℝ) : ℝ := 4056374 + (-473539) * t + 4284 * t ^ 2 + (-79) * t ^ 3 + (-4) * t ^ 4
noncomputable def s04n4 (t : ℝ) : ℝ := 3020497 + (-438939) * t + 7763 * t ^ 2 + 383 * t ^ 3 + 2 * t ^ 4
noncomputable def s04n5 (t : ℝ) : ℝ := (-2264794) + 313727 * t + (-8024) * t ^ 2 + 25 * t ^ 3 + 6 * t ^ 4
noncomputable def s04n6 (t : ℝ) : ℝ := (-9130) + (-551) * t + (-172) * t ^ 2 + (-3) * t ^ 3
noncomputable def s04n7 (t : ℝ) : ℝ := 21080 + (-327) * t + (-5) * t ^ 2
noncomputable def s04n8 (t : ℝ) : ℝ := 4648 + 196 * t + 84 * t ^ 2
noncomputable def s04n9 (t : ℝ) : ℝ := 80242 + 3203 * t + (-89) * t ^ 2
noncomputable def s04n10 (t : ℝ) : ℝ := 45276 + 1274 * t + (-49) * t ^ 2
noncomputable def s04n11 (t : ℝ) : ℝ := (-36960) + (-1040) * t + 40 * t ^ 2
noncomputable def s04n12 (t : ℝ) : ℝ := 11804 + (-12) * t + (-69) * t ^ 2 + 2 * t ^ 3
noncomputable def s04n13 (t : ℝ) : ℝ := (-14982) + (-561) * t + 66 * t ^ 2
noncomputable def s04n14 (t : ℝ) : ℝ := 20634 + (-1013) * t + (-160) * t ^ 2 + 4 * t ^ 3
noncomputable def s04v (t : ℝ) : Fin 15 → ℝ := ![s04n0 t / s04d0 t, s04n1 t / s04d0 t, s04n2 t / s04d0 t, s04n3 t / s04d1 t, s04n4 t / s04d1 t, s04n5 t / s04d1 t, s04n6 t / s04d2 t, s04n7 t / s04d2 t, s04n8 t / s04d2 t, s04n9 t / s04d3 t, s04n10 t / s04d3 t, s04n11 t / s04d3 t, s04n12 t / s04d4 t, s04n13 t / s04d4 t, s04n14 t / s04d4 t]
noncomputable def s04E1 (t : ℝ) : ℝ := 61965448896 + 6095507776 * t + 286178752 * t ^ 2 + 27329216 * t ^ 3 + 661376 * t ^ 4 + 3072 * t ^ 5
noncomputable def s04E2 (t : ℝ) : ℝ := (-173694586240) + (-20634933568) * t + (-1651202624) * t ^ 2 + (-128158400) * t ^ 3 + (-3878976) * t ^ 4
noncomputable def s04E3 (t : ℝ) : ℝ := 118306449280 + 8959882688 * t + (-1323355200) * t ^ 2 + (-125113664) * t ^ 3 + (-678208) * t ^ 4 + 89472 * t ^ 5
noncomputable def s04E4 (t : ℝ) : ℝ := 268063940224 + (-32285250880) * t + (-872315712) * t ^ 2 + 179182528 * t ^ 3 + (-683584) * t ^ 4 + (-153984) * t ^ 5 + (-1536) * t ^ 6
noncomputable def s04E5 (t : ℝ) : ℝ := 323930273408 + (-3337146176) * t + (-2699898432) * t ^ 2 + (-26794432) * t ^ 3 + 586432 * t ^ 4
noncomputable def s04E6 (t : ℝ) : ℝ := 635755355520 + (-35314043456) * t + (-4957046720) * t ^ 2 + 126082496 * t ^ 3 + 1610176 * t ^ 4 + (-26624) * t ^ 5 + (-256) * t ^ 6
noncomputable def s04E7 (t : ℝ) : ℝ := (-1545282048) + (-102219008) * t + (-29701888) * t ^ 2 + (-678656) * t ^ 3 + (-3840) * t ^ 4
noncomputable def s04E8 (t : ℝ) : ℝ := 15936678912 + 1385267200 * t + 9113600 * t ^ 2 + (-1013888) * t ^ 3
noncomputable def s04E9 (t : ℝ) : ℝ := 3723468288 + 285460480 * t + (-21336704) * t ^ 2 + (-916608) * t ^ 3 + 50176 * t ^ 4 + (-512) * t ^ 5
noncomputable def s04C1 (t : ℝ) : ℝ := (-8161165466466432) + 335109332022720 * t + 45214816390144 * t ^ 2 + 21911338944 * t ^ 3 + 189708989696 * t ^ 4 + (-7691734208) * t ^ 5 + (-716451840) * t ^ 6 + (-13134016) * t ^ 7 + (-71808) * t ^ 8
noncomputable def s04W1 (t : ℝ) : ℝ := 368721920 + 7967232 * t + (-569856) * t ^ 2 + 6272 * t ^ 3
noncomputable def s04C2 (t : ℝ) : ℝ := (-7525251888) + (-566844560) * t + 14270616 * t ^ 2 + 837846 * t ^ 3 + (-17444) * t ^ 4
noncomputable def s04W2 (t : ℝ) : ℝ := (-324251904) + 10329216 * t + 1173376 * t ^ 2 + (-22784) * t ^ 3
noncomputable def s04C3 (t : ℝ) : ℝ := 12039548515881600 + (-1390717627642560) * t + (-122574951670080) * t ^ 2 + 16319561112960 * t ^ 3 + 272427671040 * t ^ 4 + (-50098802880) * t ^ 5 + 46119360 * t ^ 6 + 18547200 * t ^ 7 + 80640 * t ^ 8
noncomputable def s04W3 (t : ℝ) : ℝ := 438307712 + 9319104 * t + (-1011840) * t ^ 2 + (-10816) * t ^ 3
noncomputable def s04L1 (t : ℝ) : ℝ := (-1792)
noncomputable def s04L2 (t : ℝ) : ℝ := 576 + (-128) * t
noncomputable def s04L3 (t : ℝ) : ℝ := (-2112)
lemma s04d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04d0 t = (1 : ℝ) * ((800000 : ℝ) + ((930560 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (1988480 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (1058304 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04d1 t = (1 : ℝ) * ((1000000 : ℝ) + ((2577344 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (7227328 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (6729280 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (2079552 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04d2 t = (1 : ℝ) * ((10000 : ℝ) + ((23728 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (24048 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04d3 t = (1 : ℝ) * ((40000 : ℝ) + ((56896 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (62592 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04d4 t = (1 : ℝ) * ((30000 : ℝ) + ((39504 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (82912 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (43280 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04E1 t = (1 : ℝ) * ((30000000000 : ℝ) + ((31965448896 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (165922752256 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (344322698816 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (357113401088 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (185123131648 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (38375129088 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04E2 t = (-1 : ℝ) * ((80000000000 : ℝ) + ((93694586240 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (395413278528 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (625723520768 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (440113709312 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (116112759808 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04E3 t = (1 : ℝ) * ((50000000000 : ℝ) + ((68306449280 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (350492129088 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (717580668352 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (732728609664 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (373150806016 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (75817274368 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04E4 t = (1 : ℝ) * ((100000000000 : ℝ) + ((168063940224 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (976098390464 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (2358660533248 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (3035116215360 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (2193409564288 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (844004150528 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (135084717056 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04E5 t = (1 : ℝ) * ((100000000000 : ℝ) + ((223930273408 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (892383947456 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (1330870303488 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (880283063808 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (217867020800 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04E6 t = (1 : ℝ) * ((200000000000 : ℝ) + ((435755355520 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (2579218089664 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (6354803068800 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (8342264571456 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (6153827475584 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (2418515170176 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (395611931136 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04E7 t = (-1 : ℝ) * ((700000000 : ℝ) + ((845282048 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (3483347200 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (5408051200 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (3747867648 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (977885440 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04E8 t = (1 : ℝ) * ((7000000000 : ℝ) + ((8936678912 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (28195303936 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (29589684736 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (10330045824 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04E9 t = (1 : ℝ) * ((1000000000 : ℝ) + ((2723468288 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (13902801920 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (28355188096 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (28882519040 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (14693390208 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (2986725120 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04C1 t = (-1 : ℝ) * ((3000000000000000 : ℝ) + ((5161165466466432 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 8 + (40954214399708736 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 7 + (142121652920510912 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 6 + (281716659339963264 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 5 + (348874234520318464 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 4 + (276391172915908096 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 3 + (136795781267057664 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 2 + (38671425637818368 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 1 + (4780638119116800 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04W1 t = (1 : ℝ) * ((100000000 : ℝ) + ((268721920 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (814132992 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (821530368 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (276125568 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04C2 t = (-1 : ℝ) * ((3000000000 : ℝ) + ((4525251888 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (18667852112 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (28837774392 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (19772162154 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (5077005430 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04W2 t = (-1 : ℝ) * ((100000000 : ℝ) + ((224251904 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (662426496 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (650923904 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (212772096 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04C3 t = (1 : ℝ) * ((5000000000000000 : ℝ) + ((7039548515881600 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 8 + (54925670499410240 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 7 + (187249760099516800 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 6 + (364290516559968320 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 5 + (442336525102407040 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 4 + (343252336111489280 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 3 + (166228343916006400 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 2 + (45928452354160640 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 1 + (5542797891297280 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04W3 t = (1 : ℝ) * ((200000000 : ℝ) + ((238307712 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (724242240 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (732549504 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (246604160 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04L1 t ≠ 0 := by
  unfold s04L1
  norm_num
lemma s04L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s04L2 t = (1 : ℝ) * ((200 : ℝ) + ((376 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (248 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s04L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s04L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s04L3 t ≠ 0 := by
  unfold s04L3
  norm_num
lemma s04_cont : ContinuousOn s04v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s04n0 s04d0 (by unfold s04n0; fun_prop) (by unfold s04d0; fun_prop) s04d0_ne
  · exact cdiv s04n1 s04d0 (by unfold s04n1; fun_prop) (by unfold s04d0; fun_prop) s04d0_ne
  · exact cdiv s04n2 s04d0 (by unfold s04n2; fun_prop) (by unfold s04d0; fun_prop) s04d0_ne
  · exact cdiv s04n3 s04d1 (by unfold s04n3; fun_prop) (by unfold s04d1; fun_prop) s04d1_ne
  · exact cdiv s04n4 s04d1 (by unfold s04n4; fun_prop) (by unfold s04d1; fun_prop) s04d1_ne
  · exact cdiv s04n5 s04d1 (by unfold s04n5; fun_prop) (by unfold s04d1; fun_prop) s04d1_ne
  · exact cdiv s04n6 s04d2 (by unfold s04n6; fun_prop) (by unfold s04d2; fun_prop) s04d2_ne
  · exact cdiv s04n7 s04d2 (by unfold s04n7; fun_prop) (by unfold s04d2; fun_prop) s04d2_ne
  · exact cdiv s04n8 s04d2 (by unfold s04n8; fun_prop) (by unfold s04d2; fun_prop) s04d2_ne
  · exact cdiv s04n9 s04d3 (by unfold s04n9; fun_prop) (by unfold s04d3; fun_prop) s04d3_ne
  · exact cdiv s04n10 s04d3 (by unfold s04n10; fun_prop) (by unfold s04d3; fun_prop) s04d3_ne
  · exact cdiv s04n11 s04d3 (by unfold s04n11; fun_prop) (by unfold s04d3; fun_prop) s04d3_ne
  · exact cdiv s04n12 s04d4 (by unfold s04n12; fun_prop) (by unfold s04d4; fun_prop) s04d4_ne
  · exact cdiv s04n13 s04d4 (by unfold s04n13; fun_prop) (by unfold s04d4; fun_prop) s04d4_ne
  · exact cdiv s04n14 s04d4 (by unfold s04n14; fun_prop) (by unfold s04d4; fun_prop) s04d4_ne
set_option maxHeartbeats 2000000 in
lemma s04_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s04v t) ∈ valid := by
  have hd0 := s04d0_ne t h0 h1
  have hd1 := s04d1_ne t h0 h1
  have hd2 := s04d2_ne t h0 h1
  have hd3 := s04d3_ne t h0 h1
  have hd4 := s04d4_ne t h0 h1
  have e0 : s04v t 0 = s04n0 t / s04d0 t := rfl
  have e1 : s04v t 1 = s04n1 t / s04d0 t := rfl
  have e2 : s04v t 2 = s04n2 t / s04d0 t := rfl
  have e3 : s04v t 3 = s04n3 t / s04d1 t := rfl
  have e4 : s04v t 4 = s04n4 t / s04d1 t := rfl
  have e5 : s04v t 5 = s04n5 t / s04d1 t := rfl
  have e6 : s04v t 6 = s04n6 t / s04d2 t := rfl
  have e7 : s04v t 7 = s04n7 t / s04d2 t := rfl
  have e8 : s04v t 8 = s04n8 t / s04d2 t := rfl
  have e9 : s04v t 9 = s04n9 t / s04d3 t := rfl
  have e10 : s04v t 10 = s04n10 t / s04d3 t := rfl
  have e11 : s04v t 11 = s04n11 t / s04d3 t := rfl
  have e12 : s04v t 12 = s04n12 t / s04d4 t := rfl
  have e13 : s04v t 13 = s04n13 t / s04d4 t := rfl
  have e14 : s04v t 14 = s04n14 t / s04d4 t := rfl
  refine d2_valid _ ((-1792)) ((-896) + 64 * t) ((-3520) + (-64) * t) ((-560) + 54 * t + (-1) * t ^ 2) (576 + (-128) * t) (2560) (3136) (477 + (-115) * t + 2 * t ^ 2) ((-2112)) ((-1664) + 64 * t) ((-2944) + (-64) * t) ((-874) + 73 * t + 2 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s04d0, s04n0, s04n1, s04n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s04d2, s04n6, s04n7, s04n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s04d2, s04n6, s04n7, s04n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s04d1, s04n3, s04n4, s04n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s04d3, s04n9, s04n10, s04n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s04d0, s04n0, s04n1, s04n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s04d3, s04n9, s04n10, s04n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s04d3, s04n9, s04n10, s04n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s04d1, s04n3, s04n4, s04n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s04d4, s04n12, s04n13, s04n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s04d0, s04n0, s04n1, s04n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s04d2, s04n6, s04n7, s04n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s04d1, s04n3, s04n4, s04n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s04d4, s04n12, s04n13, s04n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s04d4, s04n12, s04n13, s04n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-1792)) + (0 : ℝ) * ((-896) + 64 * t) + (0 : ℝ) * ((-3520) + (-64) * t) = s04L1 t := by
      unfold s04L1
      ring
    rw [key]
    exact s04L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (576 + (-128) * t) + (0 : ℝ) * (2560) + (0 : ℝ) * (3136) = s04L2 t := by
      unfold s04L2
      ring
    rw [key]
    exact s04L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-2112)) + (0 : ℝ) * ((-1664) + 64 * t) + (0 : ℝ) * ((-2944) + (-64) * t) = s04L3 t := by
      unfold s04L3
      ring
    rw [key]
    exact s04L3_ne t h0 h1
  · refine ⟨(1), (-1), (0), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s04E1 t / (s04d0 t * s04d2 t)) ?_ (div_ne_zero (s04E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s04d0, s04d2, s04n0, s04n1, s04n2, s04n6, s04n7, s04n8, s04E1]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s04E2 t / (s04d0 t * s04d3 t)) ?_ (div_ne_zero (s04E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s04d0, s04d3, s04n0, s04n1, s04n2, s04n9, s04n10, s04n11, s04E2]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s04E3 t / (s04d0 t * s04d4 t)) ?_ (div_ne_zero (s04E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s04d0, s04d4, s04n0, s04n1, s04n2, s04n12, s04n13, s04n14, s04E3]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s04E4 t / (s04d1 t * s04d2 t)) ?_ (div_ne_zero (s04E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s04d1, s04d2, s04n3, s04n4, s04n5, s04n6, s04n7, s04n8, s04E4]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s04E5 t / (s04d1 t * s04d3 t)) ?_ (div_ne_zero (s04E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s04d1, s04d3, s04n3, s04n4, s04n5, s04n9, s04n10, s04n11, s04E5]
    ring
  · refine ⟨(2), (1), (0), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s04E6 t / (s04d1 t * s04d4 t)) ?_ (div_ne_zero (s04E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s04d1, s04d4, s04n3, s04n4, s04n5, s04n12, s04n13, s04n14, s04E6]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s04E7 t / (s04d2 t * s04d2 t)) ?_ (div_ne_zero (s04E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s04d2, s04n6, s04n7, s04n8, s04E7]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s04E8 t / (s04d3 t * s04d3 t)) ?_ (div_ne_zero (s04E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s04d3, s04n9, s04n10, s04n11, s04E8]
    ring
  · refine ⟨(1), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s04E9 t / (s04d4 t * s04d4 t)) ?_ (div_ne_zero (s04E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s04d4, s04n12, s04n13, s04n14, s04E9]
    ring
  · refine ⟨1, 3, 4, 15, (1), (0), (1), ?_, ?_⟩
    · have key : crs ![(s04n6 t / s04d2 t), (s04n7 t / s04d2 t), (s04n8 t / s04d2 t)] ![(s04n3 t / s04d1 t), (s04n4 t / s04d1 t), (s04n5 t / s04d1 t)] ![(s04n9 t / s04d3 t), (s04n10 t / s04d3 t), (s04n11 t / s04d3 t)] (1) (0) (1) = s04C1 t / (s04d1 t * s04d2 t * s04d3 t) := by
        simp [crs]
        field_simp
        simp only [s04d1, s04d2, s04d3, s04n3, s04n4, s04n5, s04n6, s04n7, s04n8, s04n9, s04n10, s04n11, s04C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s04C1_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd3))
    · have key : ((-1792)) * -(s04n9 t / s04d3 t) + ((-896) + 64 * t) * -(s04n10 t / s04d3 t) + ((-3520) + (-64) * t) * (s04n11 t / s04d3 t) - ((-560) + 54 * t + (-1) * t ^ 2) = s04W1 t / s04d3 t := by
        field_simp
        simp only [s04d3, s04n9, s04n10, s04n11, s04W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s04W1_ne t h0 h1) hd3)
  · refine ⟨1, 2, 4, 15, (0), (1), (1), ?_, ?_⟩
    · have key : crs ![(s04n9 t / s04d3 t), (s04n10 t / s04d3 t), (s04n11 t / s04d3 t)] ![(s04n9 t / s04d3 t), -(s04n10 t / s04d3 t), -(s04n11 t / s04d3 t)] ![(s04n12 t / s04d4 t), (s04n13 t / s04d4 t), (s04n14 t / s04d4 t)] (0) (1) (1) = s04C2 t / (s04d3 t * s04d4 t) := by
        simp [crs]
        field_simp
        simp only [s04d3, s04d4, s04n9, s04n10, s04n11, s04n12, s04n13, s04n14, s04C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s04C2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : (576 + (-128) * t) * -(s04n9 t / s04d3 t) + (2560) * -(s04n10 t / s04d3 t) + (3136) * (s04n11 t / s04d3 t) - (477 + (-115) * t + 2 * t ^ 2) = s04W2 t / s04d3 t := by
        field_simp
        simp only [s04d3, s04n9, s04n10, s04n11, s04W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s04W2_ne t h0 h1) hd3)
  · refine ⟨1, 2, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s04n6 t / s04d2 t), (s04n7 t / s04d2 t), (s04n8 t / s04d2 t)] ![-(s04n3 t / s04d1 t), (s04n4 t / s04d1 t), -(s04n5 t / s04d1 t)] ![(s04n12 t / s04d4 t), (s04n13 t / s04d4 t), (s04n14 t / s04d4 t)] (1) (1) (1) = s04C3 t / (s04d1 t * s04d2 t * s04d4 t) := by
        simp [crs]
        field_simp
        simp only [s04d1, s04d2, s04d4, s04n3, s04n4, s04n5, s04n6, s04n7, s04n8, s04n12, s04n13, s04n14, s04C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s04C3_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd4))
    · have key : ((-2112)) * -(s04n9 t / s04d3 t) + ((-1664) + 64 * t) * -(s04n10 t / s04d3 t) + ((-2944) + (-64) * t) * (s04n11 t / s04d3 t) - ((-874) + 73 * t + 2 * t ^ 2) = s04W3 t / s04d3 t := by
        field_simp
        simp only [s04d3, s04n9, s04n10, s04n11, s04W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s04W3_ne t h0 h1) hd3)
lemma s04_joined : JoinedIn valid (Kv (s04v 0)) (Kv (s04v 1)) :=
  piece s04v s04_cont (fun t ht => s04_valid t ht.1 ht.2)
lemma s04_e0 : s04v 0 = ![315677 / 865280, 344197 / 1730560, -66857 / 865280, 2028187 / 1788672, 3020497 / 3577344, -1132397 / 1788672, -4565 / 16864, 5 / 8, 581 / 4216, 53 / 64, 11319 / 24224, -1155 / 3028, 2951 / 17376, -2497 / 11584, 19 / 64] := by
  unfold s04v
  norm_num [s04n0, s04n1, s04n2, s04n3, s04n4, s04n5, s04n6, s04n7, s04n8, s04n9, s04n10, s04n11, s04n12, s04n13, s04n14, s04d0, s04d1, s04d2, s04d3, s04d4]
lemma s04_e1 : s04v 1 = ![165379 / 464576, 11559 / 66368, -35753 / 464576, 896759 / 769888, 184979 / 219968, -489765 / 769888, -11 / 38, 39 / 64, 11 / 76, 13 / 16, 6643 / 14656, -4745 / 12824, 2345 / 14656, -15477 / 73280, 17 / 64] := by
  unfold s04v
  norm_num [s04n0, s04n1, s04n2, s04n3, s04n4, s04n5, s04n6, s04n7, s04n8, s04n9, s04n10, s04n11, s04n12, s04n13, s04n14, s04d0, s04d1, s04d2, s04d3, s04d4]
lemma s04_J : JoinedIn valid (Kv ![315677 / 865280, 344197 / 1730560, -66857 / 865280, 2028187 / 1788672, 3020497 / 3577344, -1132397 / 1788672, -4565 / 16864, 5 / 8, 581 / 4216, 53 / 64, 11319 / 24224, -1155 / 3028, 2951 / 17376, -2497 / 11584, 19 / 64]) (Kv ![165379 / 464576, 11559 / 66368, -35753 / 464576, 896759 / 769888, 184979 / 219968, -489765 / 769888, -11 / 38, 39 / 64, 11 / 76, 13 / 16, 6643 / 14656, -4745 / 12824, 2345 / 14656, -15477 / 73280, 17 / 64]) := by
  have h := s04_joined
  rw [s04_e0, s04_e1] at h
  exact h

noncomputable def s05Gd0 (t : ℝ) : ℝ := 608929054720 + 856519974144 * t + 163962595008 * t ^ 2
noncomputable def s05Gd1 (t : ℝ) : ℝ := 252276899840 + 25107160896 * t
noncomputable def s05Gd2 (t : ℝ) : ℝ := 4864 + (-576) * t
noncomputable def s05Gd3 (t : ℝ) : ℝ := 840433664 + (-640300032) * t
noncomputable def s05Gd4 (t : ℝ) : ℝ := 24012390400 + 18884586240 * t + 3000131136 * t ^ 2
noncomputable def s05Gn0 (t : ℝ) : ℝ := 216765562880 + 731414918952 * t + 99400074534 * t ^ 2
noncomputable def s05Gn1 (t : ℝ) : ℝ := 106054287360 + (-122031429876) * t + 91238476869 * t ^ 2
noncomputable def s05Gn2 (t : ℝ) : ℝ := (-46862172160) + (-216213660216) * t + (-47685912570) * t ^ 2
noncomputable def s05Gn3 (t : ℝ) : ℝ := 293849989120 + 20984995998 * t
noncomputable def s05Gn4 (t : ℝ) : ℝ := 212148715520 + (-220508397) * t
noncomputable def s05Gn5 (t : ℝ) : ℝ := (-160486195200) + (-6889598010) * t
noncomputable def s05Gn6 (t : ℝ) : ℝ := (-1408) + (-396) * t
noncomputable def s05Gn7 (t : ℝ) : ℝ := 2964 + (-351) * t
noncomputable def s05Gn8 (t : ℝ) : ℝ := 704 + 198 * t
noncomputable def s05Gn9 (t : ℝ) : ℝ := 682852352 + (-520243776) * t
noncomputable def s05Gn10 (t : ℝ) : ℝ := 380936192 + 47077992 * t
noncomputable def s05Gn11 (t : ℝ) : ℝ := (-310968320) + 158614911 * t
noncomputable def s05Gn12 (t : ℝ) : ℝ := 3842048000 + 28273637520 * t + 2513506788 * t ^ 2
noncomputable def s05Gn13 (t : ℝ) : ℝ := (-5071503360) + (-36864766224) * t
noncomputable def s05Gn14 (t : ℝ) : ℝ := 6378291200 + 5016218220 * t + 796909833 * t ^ 2
noncomputable def s05Gv (t : ℝ) : Fin 15 → ℝ := ![s05Gn0 t / s05Gd0 t, s05Gn1 t / s05Gd0 t, s05Gn2 t / s05Gd0 t, s05Gn3 t / s05Gd1 t, s05Gn4 t / s05Gd1 t, s05Gn5 t / s05Gd1 t, s05Gn6 t / s05Gd2 t, s05Gn7 t / s05Gd2 t, s05Gn8 t / s05Gd2 t, s05Gn9 t / s05Gd3 t, s05Gn10 t / s05Gd3 t, s05Gn11 t / s05Gd3 t, s05Gn12 t / s05Gd4 t, s05Gn13 t / s05Gd4 t, s05Gn14 t / s05Gd4 t]
noncomputable def s05GE1 (t : ℝ) : ℝ := 3200737471365120 + 7859500480419840 * t + 303500778329088 * t ^ 2 + 2677236520320 * t ^ 3
noncomputable def s05GE2 (t : ℝ) : ℝ := (-526436181064789524480) + (-335644865815986044928) * t + (-12609897013533775104) * t ^ 2 + (-49010759680136976576) * t ^ 3
noncomputable def s05GE3 (t : ℝ) : ℝ := 13509526967060476723200 + 41607948881860723998720 * t + 34279959724425352175616 * t ^ 2 + 7738354939704558511104 * t ^ 3 + 433546953511276562688 * t ^ 4
noncomputable def s05GE4 (t : ℝ) : ℝ := 2751162860175360 + (-531433527307776) * t + (-52999213130496) * t ^ 2
noncomputable def s05GE5 (t : ℝ) : ℝ := 74693548611469312000 + (-56414657260651806720) * t + (-374849419864688640) * t ^ 2
noncomputable def s05GE6 (t : ℝ) : ℝ := 8331342342048972800000 + 594421185391047475200 * t + 218512900645432853760 * t ^ 2 + 512274650520180672 * t ^ 3
noncomputable def s05GE7 (t : ℝ) : ℝ := (-34242560) + (-5575680) * t + 1140480 * t ^ 2
noncomputable def s05GE8 (t : ℝ) : ℝ := 1162999688316583936 + (-1073531725361971200) * t + 142834185609762816 * t ^ 2
noncomputable def s05GE9 (t : ℝ) : ℝ := 428071350213541888000 + 3464915020192677888000 * t + 2634417864546968125440 * t ^ 2 + 485780577849049540608 * t ^ 3 + 15081699950452302336 * t ^ 4
noncomputable def s05GC1 (t : ℝ) : ℝ := (-1414472805011663313960960) + (-3256545843528797572300800) * t + 220448773767596720726016 * t ^ 2 + (-412241969955799124692992) * t ^ 3 + (-5633779902118831185408) * t ^ 4
noncomputable def s05GW1 (t : ℝ) : ℝ := 3081220653056 + (-1786215914496) * t
noncomputable def s05GC2 (t : ℝ) : ℝ := (-9189092778590676704345194496000) + (-816123715270163800366723891200) * t + 2935632882590838828424620933120 * t ^ 2 + 68084620863371915628380311296 * t ^ 3 + 144265053029801270037065280 * t ^ 4
noncomputable def s05GW2 (t : ℝ) : ℝ := 16853234344158822400 + 37222276912880025600 * t + 3509445992640022656 * t ^ 2
noncomputable def s05GC3 (t : ℝ) : ℝ := 40429439420946054119424000 + 86408104801799703940300800 * t + (-13938622002245334859130880) * t ^ 2 + (-2820509244734583502047744) * t ^ 3 + (-88612005374867236412160) * t ^ 4
noncomputable def s05GW3 (t : ℝ) : ℝ := 14634325114880 + (-7521450432768) * t + (-162211170240) * t ^ 2
noncomputable def s05GL1 (t : ℝ) : ℝ := (-1792)
noncomputable def s05GL2 (t : ℝ) : ℝ := 52428800 + (-26742240) * t
noncomputable def s05GL3 (t : ℝ) : ℝ := (-8448)
lemma s05Gd0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05Gd0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05Gd0 t = (1 : ℝ) * ((300000000000 : ℝ) + ((308929054720 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (1474378083584 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (1329411623872 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05Gd0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05Gd1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05Gd1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05Gd1 t = (1 : ℝ) * ((100000000000 : ℝ) + ((152276899840 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (177384060736 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05Gd1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05Gd2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05Gd2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05Gd2 t = (1 : ℝ) * ((2000 : ℝ) + ((2864 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (2288 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05Gd2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05Gd3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05Gd3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05Gd3 t = (1 : ℝ) * ((100000000 : ℝ) + ((740433664 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (100133632 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05Gd3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05Gd4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05Gd4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05Gd4 t = (1 : ℝ) * ((10000000000 : ℝ) + ((14012390400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (46909367040 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (35897107776 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05Gd4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GE1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GE1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GE1 t = (1 : ℝ) * ((1000000000000000 : ℝ) + ((2200737471365120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (14461712894515200 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (22624714153264128 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (10366415966634368 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GE1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GE2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GE2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GE2 t = (-1 : ℝ) * ((200000000000000000000 : ℝ) + ((326436181064789524480 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (1314953409010354618368 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (1663208171839874438400 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (723701703574446321088 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GE2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GE3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GE3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GE3 t = (1 : ℝ) * ((6000000000000000000000 : ℝ) + ((7509526967060476723200 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (71646056750102630891520 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (204160968172370384510976 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (231160228902379341751296 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (91569337466562387971328 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GE3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GE4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GE4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GE4 t = (1 : ℝ) * ((1000000000000000 : ℝ) + ((1751162860175360 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (2970892193042944 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (1166730119737088 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GE4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GE5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GE5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GE5 t = (1 : ℝ) * ((8000000000000000000 : ℝ) + ((66693548611469312000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (76972439962286817280 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (9904041930952816640 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GE5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GE6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GE6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GE6 t = (1 : ℝ) * ((4000000000000000000000 : ℝ) + ((4331342342048972800000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (13588448211537965875200 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (14401382297574446204160 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (5144788702735973309632 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GE6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GE7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GE7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GE7 t = (-1 : ℝ) * ((10000000 : ℝ) + ((24242560 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (54060800 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (28677760 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GE7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GE8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GE8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GE8 t = (1 : ℝ) * ((100000000000000000 : ℝ) + ((1062999688316583936 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (1052467651271196672 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (132302148564375552 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GE8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GE9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GE9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GE9 t = (1 : ℝ) * ((200000000000000000000 : ℝ) + ((228071350213541888000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (4377200421046845440000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (14397591026406253117440 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (17061646768375187007488 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (6828266512752689744384 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GE9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GC1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GC1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GC1 t = (-1 : ℝ) * ((700000000000000000000000 : ℝ) + ((714472805011663313960960 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (6114437063575450828144640 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (13836025586888775879942144 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (12598873173053651655987200 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (4168445624630782121414144 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GC1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GW1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GW1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GW1 t = (1 : ℝ) * ((600000000000 : ℝ) + ((2481220653056 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (695004738560 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GW1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GC2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GC2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GC2 t = (-1 : ℝ) * ((3000000000000000000000000000000 : ℝ) + ((6189092778590676704345194496000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (25572494829632870617747501875200 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (36647294934763712798746717716480 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (21265391874128148646003327480064 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (4001354725353599959388880077504 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GC2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GW2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GW2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GW2 t = (1 : ℝ) * ((8000000000000000000 : ℝ) + ((8853234344158822400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (54928745601197670400 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (49584957249678870656 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GW2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GC3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GC3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GC3 t = (1 : ℝ) * ((20000000000000000000000000 : ℝ) + ((20429439420946054119424000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (168125862485583920417996800 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (367862328928830101678315520 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (310244318839958075078288896 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (89989800970390972462134016 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GC3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GW3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GW3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GW3 t = (1 : ℝ) * ((3000000000000 : ℝ) + ((11634325114880 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (15747199796992 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (3950663511872 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GW3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GL1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GL1 t ≠ 0 := by
  unfold s05GL1
  norm_num
lemma s05GL2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GL2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s05GL2 t = (1 : ℝ) * ((10000000 : ℝ) + ((42428800 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (15686560 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s05GL2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s05GL3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s05GL3 t ≠ 0 := by
  unfold s05GL3
  norm_num
lemma s05G_cont : ContinuousOn s05Gv (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s05Gn0 s05Gd0 (by unfold s05Gn0; fun_prop) (by unfold s05Gd0; fun_prop) s05Gd0_ne
  · exact cdiv s05Gn1 s05Gd0 (by unfold s05Gn1; fun_prop) (by unfold s05Gd0; fun_prop) s05Gd0_ne
  · exact cdiv s05Gn2 s05Gd0 (by unfold s05Gn2; fun_prop) (by unfold s05Gd0; fun_prop) s05Gd0_ne
  · exact cdiv s05Gn3 s05Gd1 (by unfold s05Gn3; fun_prop) (by unfold s05Gd1; fun_prop) s05Gd1_ne
  · exact cdiv s05Gn4 s05Gd1 (by unfold s05Gn4; fun_prop) (by unfold s05Gd1; fun_prop) s05Gd1_ne
  · exact cdiv s05Gn5 s05Gd1 (by unfold s05Gn5; fun_prop) (by unfold s05Gd1; fun_prop) s05Gd1_ne
  · exact cdiv s05Gn6 s05Gd2 (by unfold s05Gn6; fun_prop) (by unfold s05Gd2; fun_prop) s05Gd2_ne
  · exact cdiv s05Gn7 s05Gd2 (by unfold s05Gn7; fun_prop) (by unfold s05Gd2; fun_prop) s05Gd2_ne
  · exact cdiv s05Gn8 s05Gd2 (by unfold s05Gn8; fun_prop) (by unfold s05Gd2; fun_prop) s05Gd2_ne
  · exact cdiv s05Gn9 s05Gd3 (by unfold s05Gn9; fun_prop) (by unfold s05Gd3; fun_prop) s05Gd3_ne
  · exact cdiv s05Gn10 s05Gd3 (by unfold s05Gn10; fun_prop) (by unfold s05Gd3; fun_prop) s05Gd3_ne
  · exact cdiv s05Gn11 s05Gd3 (by unfold s05Gn11; fun_prop) (by unfold s05Gd3; fun_prop) s05Gd3_ne
  · exact cdiv s05Gn12 s05Gd4 (by unfold s05Gn12; fun_prop) (by unfold s05Gd4; fun_prop) s05Gd4_ne
  · exact cdiv s05Gn13 s05Gd4 (by unfold s05Gn13; fun_prop) (by unfold s05Gd4; fun_prop) s05Gd4_ne
  · exact cdiv s05Gn14 s05Gd4 (by unfold s05Gn14; fun_prop) (by unfold s05Gd4; fun_prop) s05Gd4_ne
set_option maxHeartbeats 2000000 in
lemma s05G_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s05Gv t) ∈ valid := by
  have hd0 := s05Gd0_ne t h0 h1
  have hd1 := s05Gd1_ne t h0 h1
  have hd2 := s05Gd2_ne t h0 h1
  have hd3 := s05Gd3_ne t h0 h1
  have hd4 := s05Gd4_ne t h0 h1
  have e0 : s05Gv t 0 = s05Gn0 t / s05Gd0 t := rfl
  have e1 : s05Gv t 1 = s05Gn1 t / s05Gd0 t := rfl
  have e2 : s05Gv t 2 = s05Gn2 t / s05Gd0 t := rfl
  have e3 : s05Gv t 3 = s05Gn3 t / s05Gd1 t := rfl
  have e4 : s05Gv t 4 = s05Gn4 t / s05Gd1 t := rfl
  have e5 : s05Gv t 5 = s05Gn5 t / s05Gd1 t := rfl
  have e6 : s05Gv t 6 = s05Gn6 t / s05Gd2 t := rfl
  have e7 : s05Gv t 7 = s05Gn7 t / s05Gd2 t := rfl
  have e8 : s05Gv t 8 = s05Gn8 t / s05Gd2 t := rfl
  have e9 : s05Gv t 9 = s05Gn9 t / s05Gd3 t := rfl
  have e10 : s05Gv t 10 = s05Gn10 t / s05Gd3 t := rfl
  have e11 : s05Gv t 11 = s05Gn11 t / s05Gd3 t := rfl
  have e12 : s05Gv t 12 = s05Gn12 t / s05Gd4 t := rfl
  have e13 : s05Gv t 13 = s05Gn13 t / s05Gd4 t := rfl
  have e14 : s05Gv t 14 = s05Gn14 t / s05Gd4 t := rfl
  refine d2_valid _ ((-1792)) ((-832)) ((-3584)) ((-507)) (9175040 + (-83336976) * t) (52428800 + (-26742240) * t) (64225280 + 7937280 * t) (7454720 + (-67711293) * t) ((-8448)) ((-6400) + (-576) * t) ((-12032) + (-576) * t) ((-3196) + (-153) * t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s05Gd0, s05Gn0, s05Gn1, s05Gn2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s05Gd2, s05Gn6, s05Gn7, s05Gn8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s05Gd2, s05Gn6, s05Gn7, s05Gn8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s05Gd1, s05Gn3, s05Gn4, s05Gn5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s05Gd3, s05Gn9, s05Gn10, s05Gn11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s05Gd0, s05Gn0, s05Gn1, s05Gn2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s05Gd3, s05Gn9, s05Gn10, s05Gn11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s05Gd3, s05Gn9, s05Gn10, s05Gn11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s05Gd1, s05Gn3, s05Gn4, s05Gn5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s05Gd4, s05Gn12, s05Gn13, s05Gn14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s05Gd0, s05Gn0, s05Gn1, s05Gn2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s05Gd2, s05Gn6, s05Gn7, s05Gn8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s05Gd1, s05Gn3, s05Gn4, s05Gn5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s05Gd4, s05Gn12, s05Gn13, s05Gn14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s05Gd4, s05Gn12, s05Gn13, s05Gn14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-1792)) + (0 : ℝ) * ((-832)) + (0 : ℝ) * ((-3584)) = s05GL1 t := by
      unfold s05GL1
      ring
    rw [key]
    exact s05GL1_ne t h0 h1
  · refine sumsq_ne _ _ _ (0) (1) (0) ?_
    have key : (0 : ℝ) * (9175040 + (-83336976) * t) + (1 : ℝ) * (52428800 + (-26742240) * t) + (0 : ℝ) * (64225280 + 7937280 * t) = s05GL2 t := by
      unfold s05GL2
      ring
    rw [key]
    exact s05GL2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-8448)) + (0 : ℝ) * ((-6400) + (-576) * t) + (0 : ℝ) * ((-12032) + (-576) * t) = s05GL3 t := by
      unfold s05GL3
      ring
    rw [key]
    exact s05GL3_ne t h0 h1
  · refine ⟨(1), (-1), (0), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s05GE1 t / (s05Gd0 t * s05Gd2 t)) ?_ (div_ne_zero (s05GE1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s05Gd0, s05Gd2, s05Gn0, s05Gn1, s05Gn2, s05Gn6, s05Gn7, s05Gn8, s05GE1]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s05GE2 t / (s05Gd0 t * s05Gd3 t)) ?_ (div_ne_zero (s05GE2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s05Gd0, s05Gd3, s05Gn0, s05Gn1, s05Gn2, s05Gn9, s05Gn10, s05Gn11, s05GE2]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s05GE3 t / (s05Gd0 t * s05Gd4 t)) ?_ (div_ne_zero (s05GE3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s05Gd0, s05Gd4, s05Gn0, s05Gn1, s05Gn2, s05Gn12, s05Gn13, s05Gn14, s05GE3]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s05GE4 t / (s05Gd1 t * s05Gd2 t)) ?_ (div_ne_zero (s05GE4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s05Gd1, s05Gd2, s05Gn3, s05Gn4, s05Gn5, s05Gn6, s05Gn7, s05Gn8, s05GE4]
    ring
  · refine ⟨(1), (0), (0), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s05GE5 t / (s05Gd1 t * s05Gd3 t)) ?_ (div_ne_zero (s05GE5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s05Gd1, s05Gd3, s05Gn3, s05Gn4, s05Gn5, s05Gn9, s05Gn10, s05Gn11, s05GE5]
    ring
  · refine ⟨(1), (0), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s05GE6 t / (s05Gd1 t * s05Gd4 t)) ?_ (div_ne_zero (s05GE6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s05Gd1, s05Gd4, s05Gn3, s05Gn4, s05Gn5, s05Gn12, s05Gn13, s05Gn14, s05GE6]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s05GE7 t / (s05Gd2 t * s05Gd2 t)) ?_ (div_ne_zero (s05GE7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s05Gd2, s05Gn6, s05Gn7, s05Gn8, s05GE7]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s05GE8 t / (s05Gd3 t * s05Gd3 t)) ?_ (div_ne_zero (s05GE8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s05Gd3, s05Gn9, s05Gn10, s05Gn11, s05GE8]
    ring
  · refine ⟨(1), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s05GE9 t / (s05Gd4 t * s05Gd4 t)) ?_ (div_ne_zero (s05GE9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s05Gd4, s05Gn12, s05Gn13, s05Gn14, s05GE9]
    ring
  · refine ⟨0, 1, 4, 15, (1), (0), (1), ?_, ?_⟩
    · have key : crs ![(s05Gn0 t / s05Gd0 t), (s05Gn1 t / s05Gd0 t), (s05Gn2 t / s05Gd0 t)] ![(s05Gn6 t / s05Gd2 t), (s05Gn7 t / s05Gd2 t), (s05Gn8 t / s05Gd2 t)] ![(s05Gn9 t / s05Gd3 t), (s05Gn10 t / s05Gd3 t), (s05Gn11 t / s05Gd3 t)] (1) (0) (1) = s05GC1 t / (s05Gd0 t * s05Gd2 t * s05Gd3 t) := by
        simp [crs]
        field_simp
        simp only [s05Gd0, s05Gd2, s05Gd3, s05Gn0, s05Gn1, s05Gn2, s05Gn6, s05Gn7, s05Gn8, s05Gn9, s05Gn10, s05Gn11, s05GC1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s05GC1_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd0) hd2) hd3))
    · have key : ((-1792)) * -(s05Gn9 t / s05Gd3 t) + ((-832)) * -(s05Gn10 t / s05Gd3 t) + ((-3584)) * (s05Gn11 t / s05Gd3 t) - ((-507)) = s05GW1 t / s05Gd3 t := by
        field_simp
        simp only [s05Gd3, s05Gn9, s05Gn10, s05Gn11, s05GW1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s05GW1_ne t h0 h1) hd3)
  · refine ⟨1, 3, 4, 4, (-1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s05Gn9 t / s05Gd3 t), (s05Gn10 t / s05Gd3 t), (s05Gn11 t / s05Gd3 t)] ![(s05Gn3 t / s05Gd1 t), -(s05Gn4 t / s05Gd1 t), -(s05Gn5 t / s05Gd1 t)] ![(s05Gn12 t / s05Gd4 t), (s05Gn13 t / s05Gd4 t), (s05Gn14 t / s05Gd4 t)] (-1) (1) (1) = s05GC2 t / (s05Gd1 t * s05Gd3 t * s05Gd4 t) := by
        simp [crs]
        field_simp
        simp only [s05Gd1, s05Gd3, s05Gd4, s05Gn3, s05Gn4, s05Gn5, s05Gn9, s05Gn10, s05Gn11, s05Gn12, s05Gn13, s05Gn14, s05GC2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s05GC2_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd3) hd4))
    · have key : (9175040 + (-83336976) * t) * -(s05Gn3 t / s05Gd1 t) + (52428800 + (-26742240) * t) * (s05Gn4 t / s05Gd1 t) + (64225280 + 7937280 * t) * -(s05Gn5 t / s05Gd1 t) - (7454720 + (-67711293) * t) = s05GW2 t / s05Gd1 t := by
        field_simp
        simp only [s05Gd1, s05Gn3, s05Gn4, s05Gn5, s05GW2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s05GW2_ne t h0 h1) hd1)
  · refine ⟨1, 2, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s05Gn6 t / s05Gd2 t), (s05Gn7 t / s05Gd2 t), (s05Gn8 t / s05Gd2 t)] ![-(s05Gn3 t / s05Gd1 t), (s05Gn4 t / s05Gd1 t), -(s05Gn5 t / s05Gd1 t)] ![(s05Gn12 t / s05Gd4 t), (s05Gn13 t / s05Gd4 t), (s05Gn14 t / s05Gd4 t)] (1) (1) (1) = s05GC3 t / (s05Gd1 t * s05Gd2 t * s05Gd4 t) := by
        simp [crs]
        field_simp
        simp only [s05Gd1, s05Gd2, s05Gd4, s05Gn3, s05Gn4, s05Gn5, s05Gn6, s05Gn7, s05Gn8, s05Gn12, s05Gn13, s05Gn14, s05GC3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s05GC3_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd4))
    · have key : ((-8448)) * -(s05Gn9 t / s05Gd3 t) + ((-6400) + (-576) * t) * -(s05Gn10 t / s05Gd3 t) + ((-12032) + (-576) * t) * (s05Gn11 t / s05Gd3 t) - ((-3196) + (-153) * t) = s05GW3 t / s05Gd3 t := by
        field_simp
        simp only [s05Gd3, s05Gn9, s05Gn10, s05Gn11, s05GW3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s05GW3_ne t h0 h1) hd3)
lemma s05G_joined : JoinedIn valid (Kv (s05Gv 0)) (Kv (s05Gv 1)) :=
  piece s05Gv s05G_cont (fun t ht => s05G_valid t ht.1 ht.2)
lemma s05G_e0 : s05Gv 0 = ![165379 / 464576, 11559 / 66368, -35753 / 464576, 896759 / 769888, 184979 / 219968, -489765 / 769888, -11 / 38, 39 / 64, 11 / 76, 13 / 16, 6643 / 14656, -4745 / 12824, 2345 / 14656, -15477 / 73280, 17 / 64] := by
  unfold s05Gv
  norm_num [s05Gn0, s05Gn1, s05Gn2, s05Gn3, s05Gn4, s05Gn5, s05Gn6, s05Gn7, s05Gn8, s05Gn9, s05Gn10, s05Gn11, s05Gn12, s05Gn13, s05Gn14, s05Gd0, s05Gd1, s05Gd2, s05Gd3, s05Gd4]
lemma s05G_e1 : s05Gv 1 = ![523790278183 / 814705811936, 75261334353 / 1629411623872, -155380872473 / 814705811936, 157417492559 / 138692030368, 3163107569 / 4140060608, -83687896605 / 138692030368, -451 / 1072, 39 / 64, 451 / 2144, 13 / 16, 53501773 / 25016704, -152353409 / 200133632, 8657298077 / 11474276944, -2621016849 / 2868569236, 17 / 64] := by
  unfold s05Gv
  norm_num [s05Gn0, s05Gn1, s05Gn2, s05Gn3, s05Gn4, s05Gn5, s05Gn6, s05Gn7, s05Gn8, s05Gn9, s05Gn10, s05Gn11, s05Gn12, s05Gn13, s05Gn14, s05Gd0, s05Gd1, s05Gd2, s05Gd3, s05Gd4]
lemma s05G_J : JoinedIn valid (Kv ![165379 / 464576, 11559 / 66368, -35753 / 464576, 896759 / 769888, 184979 / 219968, -489765 / 769888, -11 / 38, 39 / 64, 11 / 76, 13 / 16, 6643 / 14656, -4745 / 12824, 2345 / 14656, -15477 / 73280, 17 / 64]) (Kv ![523790278183 / 814705811936, 75261334353 / 1629411623872, -155380872473 / 814705811936, 157417492559 / 138692030368, 3163107569 / 4140060608, -83687896605 / 138692030368, -451 / 1072, 39 / 64, 451 / 2144, 13 / 16, 53501773 / 25016704, -152353409 / 200133632, 8657298077 / 11474276944, -2621016849 / 2868569236, 17 / 64]) := by
  have h := s05G_joined
  rw [s05G_e0, s05G_e1] at h
  exact h

noncomputable def s06d0 (t : ℝ) : ℝ := 1629411623872 + (-1504809716288) * t + 431327856704 * t ^ 2 + (-69726044608) * t ^ 3
noncomputable def s06d1 (t : ℝ) : ℝ := 1386920303680 + (-2739079856704) * t + 1326847427264 * t ^ 2 + 34875138880 * t ^ 3
noncomputable def s06d2 (t : ℝ) : ℝ := 60032 + (-41024) * t + (-1088) * t ^ 2
noncomputable def s06d3 (t : ℝ) : ℝ := 200133632 + 704358592 * t + (-42038464) * t ^ 2
noncomputable def s06d4 (t : ℝ) : ℝ := 45897107776 + (-41123232640) * t + 17036505664 * t ^ 2
noncomputable def s06n0 (t : ℝ) : ℝ := 1047580556366 + (-1388686334948) * t + 729967905568 * t ^ 2 + (-230904714812) * t ^ 3 + 13483453106 * t ^ 4
noncomputable def s06n1 (t : ℝ) : ℝ := 75261334353 + 364039548356 * t + (-486394621310) * t ^ 2 + 115303837260 * t ^ 3 + 7942733341 * t ^ 4
noncomputable def s06n2 (t : ℝ) : ℝ := (-310761744946) + 71389974302 * t + 286483262434 * t ^ 2 + (-196425665550) * t ^ 3 + 53041789760 * t ^ 4
noncomputable def s06n3 (t : ℝ) : ℝ := 1574174925590 + (-3178944332992) * t + 1731305654420 * t ^ 2 + (-76696442928) * t ^ 3 + (-12863082170) * t ^ 4
noncomputable def s06n4 (t : ℝ) : ℝ := 1059641035615 + (-2145237998206) * t + 1116968961256 * t ^ 2 + (-3527021074) * t ^ 3 + (-10255115191) * t ^ 4
noncomputable def s06n5 (t : ℝ) : ℝ := (-836878966050) + 1637178664662 * t + (-775332951126) * t ^ 2 + (-94082574470) * t ^ 3 + 49185018664 * t ^ 4
noncomputable def s06n6 (t : ℝ) : ℝ := (-25256) + 42675 * t + (-29146) * t ^ 2 + 507 * t ^ 3
noncomputable def s06n7 (t : ℝ) : ℝ := 36582 + (-33441) * t + 5106 * t ^ 2 + 153 * t ^ 3
noncomputable def s06n8 (t : ℝ) : ℝ := 12628 + (-20210) * t + 12688 * t ^ 2 + 1014 * t ^ 3
noncomputable def s06n9 (t : ℝ) : ℝ := 162608576 + 547274652 * t + (-122201076) * t ^ 2 + 5254808 * t ^ 3
noncomputable def s06n10 (t : ℝ) : ℝ := 428014184 + 205597904 * t + (-86533160) * t ^ 2 + 5881072 * t ^ 3
noncomputable def s06n11 (t : ℝ) : ℝ := (-152353409) + (-160272386) * t + (-19028839) * t ^ 2 + 10937834 * t ^ 3
noncomputable def s06n12 (t : ℝ) : ℝ := 34629192308 + (-56759700432) * t + 26632107412 * t ^ 2 + (-2657416248) * t ^ 3
noncomputable def s06n13 (t : ℝ) : ℝ := (-41936269584) + 38843664128 * t + (-5469176016) * t ^ 2 + 131230432 * t ^ 3
noncomputable def s06n14 (t : ℝ) : ℝ := 12191419253 + (-21680493305) * t + 14163579467 * t ^ 2 + (-3992931015) * t ^ 3
noncomputable def s06v (t : ℝ) : Fin 15 → ℝ := ![s06n0 t / s06d0 t, s06n1 t / s06d0 t, s06n2 t / s06d0 t, s06n3 t / s06d1 t, s06n4 t / s06d1 t, s06n5 t / s06d1 t, s06n6 t / s06d2 t, s06n7 t / s06d2 t, s06n8 t / s06d2 t, s06n9 t / s06d3 t, s06n10 t / s06d3 t, s06n11 t / s06d3 t, s06n12 t / s06d4 t, s06n13 t / s06d4 t, s06n14 t / s06d4 t]
noncomputable def s06E1 (t : ℝ) : ℝ := (-198361682591735040) + 431154301166525888 * t + (-382815191386508992) * t ^ 2 + 161455158308616064 * t ^ 3 + (-28251186416869504) * t ^ 4 + 876616472464064 * t ^ 5 + (-5661974713280) * t ^ 6
noncomputable def s06E2 (t : ℝ) : ℝ := (-737649164716021965312) + 247852624135879103552 * t + 498117768377195441856 * t ^ 2 + (-424301466696503210112) * t ^ 3 + 71909278907253568640 * t ^ 4 + 593973943610823744 * t ^ 5 + (-124263101980162368) * t ^ 6
noncomputable def s06E3 (t : ℝ) : ℝ := 135227154619947521601792 + (-187791426116254402343424) * t + 63593537952748666629888 * t ^ 2 + 13775797154545508791296 * t ^ 3 + (-11690568642636427649280) * t ^ 4 + 914469010930827591168 * t ^ 5 + 333353002374869909760 * t ^ 6
noncomputable def s06E4 (t : ℝ) : ℝ := 151671108381596160 + (-324101099582632832) * t + 106707963647224576 * t ^ 2 + 163560577703727872 * t ^ 3 + (-97173016005665792) * t ^ 4 + 662248632641664 * t ^ 5 + 81503367108352 * t ^ 6
noncomputable def s06E5 (t : ℝ) : ℝ := (-427257553376548125120) + 588477105509563623552 * t + 111993629965452890304 * t ^ 2 + (-403686597824910455040) * t ^ 3 + 81157754053547686848 * t ^ 4 + 21435907455215134848 * t ^ 5 + (-2580597086177702592) * t ^ 6
noncomputable def s06E6 (t : ℝ) : ℝ := 45723943513679866548160 + (-83160755055551304480000) * t + 20619812922068057124544 * t ^ 2 + 39078423644506262205440 * t ^ 3 + (-30468311259086799679168) * t ^ 4 + 10249058324670707298560 * t ^ 5 + (-825151036901531238336) * t ^ 6
noncomputable def s06E7 (t : ℝ) : ℝ := (-7580840960) + 17854466560 * t + (-17045736960) * t ^ 2 + 5594068480 * t ^ 3 + 154452480 * t ^ 4
noncomputable def s06E8 (t : ℝ) : ℝ := 403622214947248128 + 1649264747767757184 * t + 658599261862582656 * t ^ 2 + (-264712592357613696) * t ^ 3 + 14112217861281408 * t ^ 4 + (-69305452519680) * t ^ 5
noncomputable def s06E9 (t : ℝ) : ℝ := (-3849506969640477370368) + 7014733618108298162176 * t + (-5125687783745759924224) * t ^ 2 + 1785387197726514044928 * t ^ 3 + (-197144535517161310208) * t ^ 4 + 4471415996114333696 * t ^ 5
noncomputable def s06C1 (t : ℝ) : ℝ := (-68158238744830949699798016) + 120641185717237303646621184 * t + (-37987369519025028372331840) * t ^ 2 + (-81904739526039138505740352) * t ^ 3 + 96143484191393954658335680 * t ^ 4 + (-43079985972370524103143232) * t ^ 5 + 7866618380385255463235648 * t ^ 6 + (-240279786810990802774208) * t ^ 7 + (-1663102153300617030336) * t ^ 8 + 28415350374134225472 * t ^ 9
noncomputable def s06W1 (t : ℝ) : ℝ := 1295004738560 + 1578173642752 * t + (-810288967680) * t ^ 2 + 152403282944 * t ^ 3 + (-9193650176) * t ^ 4
noncomputable def s06C2 (t : ℝ) : ℝ := 29779181795866189433869830592320 + (-15761808851373597521079594425280) * t + (-73449131157276390345475578266112) * t ^ 2 + 65466618145569756227673025870848 * t ^ 3 + 18376195155029396656104474989184 * t ^ 4 + (-32957776923920475633729531270528) * t ^ 5 + 11065267206484131411532599075840 * t ^ 6 + (-1499306363801535162280005696000) * t ^ 7 + 116751662642232577967797105728 * t ^ 8 + (-5082977980000783481110008000) * t ^ 9
noncomputable def s06W2 (t : ℝ) : ℝ := 46107157649060352 + 84987633157127552 * t + (-75722639259365376) * t ^ 2 + 11948469914034048 * t ^ 3 + (-414050420498176) * t ^ 4
noncomputable def s06C3 (t : ℝ) : ℝ := (-130379530489786877907120) + 299143093997183037027840 * t + (-140364301386779959832208) * t ^ 2 + (-133175942984375070563424) * t ^ 3 + 138699644703013697488176 * t ^ 4 + (-39140970820907301940032) * t ^ 5 + 4433593223510080180752 * t ^ 6 + (-177603095330651801184) * t ^ 7
noncomputable def s06W3 (t : ℝ) : ℝ := 6950663511872 + 7835295106304 * t + (-4458821751168) * t ^ 2 + 360428248832 * t ^ 3 + (-33152152000) * t ^ 4
noncomputable def s06L1 (t : ℝ) : ℝ := (-1792) + (-128) * t
noncomputable def s06L2 (t : ℝ) : ℝ := (-74161936) + 53190416 * t
noncomputable def s06L3 (t : ℝ) : ℝ := (-8448) + 256 * t
lemma s06d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06d0 t = (1 : ℝ) * ((200000000000 : ℝ) + ((1429411623872 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (2783425155328 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (1709943295744 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (286203719680 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06d1 t = (1 : ℝ) * ((1000000000 : ℝ) + ((1385920303680 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (1418681054336 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (6448624896 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (8563013120 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06d2 t = (1 : ℝ) * ((8000 : ℝ) + ((52032 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (63040 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (9920 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06d3 t = (1 : ℝ) * ((100000000 : ℝ) + ((100133632 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (904625856 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (762453760 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06d4 t = (1 : ℝ) * ((10000000000 : ℝ) + ((35897107776 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (30670982912 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (11810380800 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06E1 t = (-1 : ℝ) * ((7000000000000000 : ℝ) + ((191361682591735040 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (717015794383884352 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1097468924429905152 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (885496247406861824 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (399659087020841984 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (94919636699243520 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (8947646422220800 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06E2 t = (-1 : ℝ) * ((100000000000000000000 : ℝ) + ((637649164716021965312 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (3578042364160252688320 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (7827356581683738520064 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (8706287446149369713408 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (5298499740300621854720 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1722652662439346176000 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (243601249150566400000 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06E3 t = (1 : ℝ) * ((7000000000000000000000 : ℝ) + ((128227154619947521601792 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (581571501603430727267328 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1048043726670689478939648 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (954778780201946583912448 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (456691108674160899096576 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (103640672138702283079680 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (7362316981656564531200 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06E4 t = (1 : ℝ) * ((700000000000000 : ℝ) + ((150971108381596160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (581725550706944128 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (750769091458002816 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (368803604098221056 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (57312128886479360 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (9150956697804800 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (709286144000000 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06E5 t = (-1 : ℝ) * ((10000000000000000000 : ℝ) + ((417257553376548125120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (1915068214749725127168 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (3204484143134950868736 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (2416092090398425160704 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (832032505181051977728 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (140493650762079928320 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (20460351303856947200 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06E6 t = (1 : ℝ) * ((600000000000000000000 : ℝ) + ((45123943513679866548160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (187582906026527894808960 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (281675190349509532946944 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (192428995050862776866816 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (55737439356525283106816 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (3966844232610799943680 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (617021053385257779200 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06E7 t = (-1 : ℝ) * ((500000000 : ℝ) + ((7080840960 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (10468897280 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (5967383040 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (3257369600 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (523590400 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06E8 t = (1 : ℝ) * ((200000000000000000 : ℝ) + ((203622214947248128 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (2667375822503997824 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (9291880402406092672 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (13642895829309158656 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (9075654884541071360 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (2260816544628736000 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06E9 t = (-1 : ℝ) * ((100000000000000000000 : ℝ) + ((3749506969640477370368 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (11732801230094088689664 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (14561823007717340979200 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (8998344141265750458368 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (2692033867070607196160 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (267747057072472064000 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06C1 t = (-1 : ℝ) * ((3000000000000000000000000 : ℝ) + ((65158238744830949699798016 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 9 + (465782962986241243651560960 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 8 + (1418554478595040788392090944 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 7 + (2443155180642369609789703424 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 6 + (2647051394547777130158838784 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 5 + (1885546672713952228340251648 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 4 + (888056861682326828084648960 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 3 + (267734746087321182940979200 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 2 + (47119577222121986719744000 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 1 + (3720959946863044198400000 : ℝ) * t ^ 9 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06W1 t = (1 : ℝ) * ((600000000000 : ℝ) + ((695004738560 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (4358192596992 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (8094260391936 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (6046365230080 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (1606099046400 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06C2 t = (1 : ℝ) * ((500000000000000000000000000000 : ℝ) + ((29279181795866189433869830592320 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 9 + (247750827311422107383748880905600 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 8 + (854506942682917649105201567655168 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 7 + (1569443323058934205664181103855104 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 6 + (1675259760327862144254296853442560 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 5 + (1056053167213087231162270037286912 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 4 + (378398858643656109164082983927808 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 3 + (69999199955886207020178855690240 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 2 + (6437764758247366917510660096000 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 1 + (630907691239706861101907968000 : ℝ) * t ^ 9 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06W2 t = (1 : ℝ) * ((20000000000000000 : ℝ) + ((26107157649060352 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (189416263753368960 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (335883206106379392 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (219894721462927360 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (46906571040358400 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06C3 t = (-1 : ℝ) * ((400000000000000000000 : ℝ) + ((129979530489786877907120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 7 + (610713619431325108322000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 6 + (1075075877689206173714688 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 5 + (897134607103070041056064 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 4 + (364068828301166169280000 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 3 + (68164438813695111810048 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 2 + (7272842626073435832320 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 1 + (562016853473047347200 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06W3 t = (1 : ℝ) * ((3000000000000 : ℝ) + ((3950663511872 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (23637949153792 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (42751044638976 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (30751324112896 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (7654412963840 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06L1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06L1 t = (-1 : ℝ) * ((800 : ℝ) + ((992 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1120 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06L1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06L2 t = (-1 : ℝ) * ((10000000 : ℝ) + ((64161936 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (10971520 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s06L3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s06L3 t = (-1 : ℝ) * ((4000 : ℝ) + ((4448 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (4192 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s06L3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s06_cont : ContinuousOn s06v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s06n0 s06d0 (by unfold s06n0; fun_prop) (by unfold s06d0; fun_prop) s06d0_ne
  · exact cdiv s06n1 s06d0 (by unfold s06n1; fun_prop) (by unfold s06d0; fun_prop) s06d0_ne
  · exact cdiv s06n2 s06d0 (by unfold s06n2; fun_prop) (by unfold s06d0; fun_prop) s06d0_ne
  · exact cdiv s06n3 s06d1 (by unfold s06n3; fun_prop) (by unfold s06d1; fun_prop) s06d1_ne
  · exact cdiv s06n4 s06d1 (by unfold s06n4; fun_prop) (by unfold s06d1; fun_prop) s06d1_ne
  · exact cdiv s06n5 s06d1 (by unfold s06n5; fun_prop) (by unfold s06d1; fun_prop) s06d1_ne
  · exact cdiv s06n6 s06d2 (by unfold s06n6; fun_prop) (by unfold s06d2; fun_prop) s06d2_ne
  · exact cdiv s06n7 s06d2 (by unfold s06n7; fun_prop) (by unfold s06d2; fun_prop) s06d2_ne
  · exact cdiv s06n8 s06d2 (by unfold s06n8; fun_prop) (by unfold s06d2; fun_prop) s06d2_ne
  · exact cdiv s06n9 s06d3 (by unfold s06n9; fun_prop) (by unfold s06d3; fun_prop) s06d3_ne
  · exact cdiv s06n10 s06d3 (by unfold s06n10; fun_prop) (by unfold s06d3; fun_prop) s06d3_ne
  · exact cdiv s06n11 s06d3 (by unfold s06n11; fun_prop) (by unfold s06d3; fun_prop) s06d3_ne
  · exact cdiv s06n12 s06d4 (by unfold s06n12; fun_prop) (by unfold s06d4; fun_prop) s06d4_ne
  · exact cdiv s06n13 s06d4 (by unfold s06n13; fun_prop) (by unfold s06d4; fun_prop) s06d4_ne
  · exact cdiv s06n14 s06d4 (by unfold s06n14; fun_prop) (by unfold s06d4; fun_prop) s06d4_ne
set_option maxHeartbeats 2000000 in
lemma s06_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s06v t) ∈ valid := by
  have hd0 := s06d0_ne t h0 h1
  have hd1 := s06d1_ne t h0 h1
  have hd2 := s06d2_ne t h0 h1
  have hd3 := s06d3_ne t h0 h1
  have hd4 := s06d4_ne t h0 h1
  have e0 : s06v t 0 = s06n0 t / s06d0 t := rfl
  have e1 : s06v t 1 = s06n1 t / s06d0 t := rfl
  have e2 : s06v t 2 = s06n2 t / s06d0 t := rfl
  have e3 : s06v t 3 = s06n3 t / s06d1 t := rfl
  have e4 : s06v t 4 = s06n4 t / s06d1 t := rfl
  have e5 : s06v t 5 = s06n5 t / s06d1 t := rfl
  have e6 : s06v t 6 = s06n6 t / s06d2 t := rfl
  have e7 : s06v t 7 = s06n7 t / s06d2 t := rfl
  have e8 : s06v t 8 = s06n8 t / s06d2 t := rfl
  have e9 : s06v t 9 = s06n9 t / s06d3 t := rfl
  have e10 : s06v t 10 = s06n10 t / s06d3 t := rfl
  have e11 : s06v t 11 = s06n11 t / s06d3 t := rfl
  have e12 : s06v t 12 = s06n12 t / s06d4 t := rfl
  have e13 : s06v t 13 = s06n13 t / s06d4 t := rfl
  have e14 : s06v t 14 = s06n14 t / s06d4 t := rfl
  refine d2_valid _ ((-1792) + (-128) * t) ((-832) + 896 * t) ((-3584) + 64 * t) ((-507) + 663 * t + (-126) * t ^ 2) ((-74161936) + 53190416 * t) (25686560 + 12324320 * t) (72162560 + (-6626560) * t) ((-60256573) + 52487455 * t + (-6648802) * t ^ 2) ((-8448) + 256 * t) ((-6976) + 5184 * t) ((-12608) + (-1216) * t) ((-3349) + 2632 * t + 285 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s06d0, s06n0, s06n1, s06n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s06d2, s06n6, s06n7, s06n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s06d2, s06n6, s06n7, s06n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s06d1, s06n3, s06n4, s06n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s06d3, s06n9, s06n10, s06n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s06d0, s06n0, s06n1, s06n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s06d3, s06n9, s06n10, s06n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s06d3, s06n9, s06n10, s06n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s06d1, s06n3, s06n4, s06n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s06d4, s06n12, s06n13, s06n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s06d0, s06n0, s06n1, s06n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s06d2, s06n6, s06n7, s06n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s06d1, s06n3, s06n4, s06n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s06d4, s06n12, s06n13, s06n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s06d4, s06n12, s06n13, s06n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-1792) + (-128) * t) + (0 : ℝ) * ((-832) + 896 * t) + (0 : ℝ) * ((-3584) + 64 * t) = s06L1 t := by
      unfold s06L1
      ring
    rw [key]
    exact s06L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-74161936) + 53190416 * t) + (0 : ℝ) * (25686560 + 12324320 * t) + (0 : ℝ) * (72162560 + (-6626560) * t) = s06L2 t := by
      unfold s06L2
      ring
    rw [key]
    exact s06L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-8448) + 256 * t) + (0 : ℝ) * ((-6976) + 5184 * t) + (0 : ℝ) * ((-12608) + (-1216) * t) = s06L3 t := by
      unfold s06L3
      ring
    rw [key]
    exact s06L3_ne t h0 h1
  · refine ⟨(-1), (1), (1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s06E1 t / (s06d0 t * s06d2 t)) ?_ (div_ne_zero (s06E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s06d0, s06d2, s06n0, s06n1, s06n2, s06n6, s06n7, s06n8, s06E1]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s06E2 t / (s06d0 t * s06d3 t)) ?_ (div_ne_zero (s06E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s06d0, s06d3, s06n0, s06n1, s06n2, s06n9, s06n10, s06n11, s06E2]
    ring
  · refine ⟨(1), (2), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s06E3 t / (s06d0 t * s06d4 t)) ?_ (div_ne_zero (s06E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s06d0, s06d4, s06n0, s06n1, s06n2, s06n12, s06n13, s06n14, s06E3]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s06E4 t / (s06d1 t * s06d2 t)) ?_ (div_ne_zero (s06E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s06d1, s06d2, s06n3, s06n4, s06n5, s06n6, s06n7, s06n8, s06E4]
    ring
  · refine ⟨(-1), (1), (1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s06E5 t / (s06d1 t * s06d3 t)) ?_ (div_ne_zero (s06E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s06d1, s06d3, s06n3, s06n4, s06n5, s06n9, s06n10, s06n11, s06E5]
    ring
  · refine ⟨(1), (0), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s06E6 t / (s06d1 t * s06d4 t)) ?_ (div_ne_zero (s06E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s06d1, s06d4, s06n3, s06n4, s06n5, s06n12, s06n13, s06n14, s06E6]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s06E7 t / (s06d2 t * s06d2 t)) ?_ (div_ne_zero (s06E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s06d2, s06n6, s06n7, s06n8, s06E7]
    ring
  · refine ⟨(0), (2), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s06E8 t / (s06d3 t * s06d3 t)) ?_ (div_ne_zero (s06E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s06d3, s06n9, s06n10, s06n11, s06E8]
    ring
  · refine ⟨(0), (1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s06E9 t / (s06d4 t * s06d4 t)) ?_ (div_ne_zero (s06E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s06d4, s06n12, s06n13, s06n14, s06E9]
    ring
  · refine ⟨0, 1, 4, 15, (1), (0), (1), ?_, ?_⟩
    · have key : crs ![(s06n0 t / s06d0 t), (s06n1 t / s06d0 t), (s06n2 t / s06d0 t)] ![(s06n6 t / s06d2 t), (s06n7 t / s06d2 t), (s06n8 t / s06d2 t)] ![(s06n9 t / s06d3 t), (s06n10 t / s06d3 t), (s06n11 t / s06d3 t)] (1) (0) (1) = s06C1 t / (s06d0 t * s06d2 t * s06d3 t) := by
        simp [crs]
        field_simp
        simp only [s06d0, s06d2, s06d3, s06n0, s06n1, s06n2, s06n6, s06n7, s06n8, s06n9, s06n10, s06n11, s06C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s06C1_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd0) hd2) hd3))
    · have key : ((-1792) + (-128) * t) * -(s06n9 t / s06d3 t) + ((-832) + 896 * t) * -(s06n10 t / s06d3 t) + ((-3584) + 64 * t) * (s06n11 t / s06d3 t) - ((-507) + 663 * t + (-126) * t ^ 2) = s06W1 t / s06d3 t := by
        field_simp
        simp only [s06d3, s06n9, s06n10, s06n11, s06W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s06W1_ne t h0 h1) hd3)
  · refine ⟨1, 3, 4, 14, (1), (0), (-1), ?_, ?_⟩
    · have key : crs ![(s06n9 t / s06d3 t), (s06n10 t / s06d3 t), (s06n11 t / s06d3 t)] ![(s06n3 t / s06d1 t), -(s06n4 t / s06d1 t), -(s06n5 t / s06d1 t)] ![(s06n12 t / s06d4 t), (s06n13 t / s06d4 t), (s06n14 t / s06d4 t)] (1) (0) (-1) = s06C2 t / (s06d1 t * s06d3 t * s06d4 t) := by
        simp [crs]
        field_simp
        simp only [s06d1, s06d3, s06d4, s06n3, s06n4, s06n5, s06n9, s06n10, s06n11, s06n12, s06n13, s06n14, s06C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s06C2_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd3) hd4))
    · have key : ((-74161936) + 53190416 * t) * -(s06n9 t / s06d3 t) + (25686560 + 12324320 * t) * (s06n10 t / s06d3 t) + (72162560 + (-6626560) * t) * -(s06n11 t / s06d3 t) - ((-60256573) + 52487455 * t + (-6648802) * t ^ 2) = s06W2 t / s06d3 t := by
        field_simp
        simp only [s06d3, s06n9, s06n10, s06n11, s06W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s06W2_ne t h0 h1) hd3)
  · refine ⟨2, 3, 4, 15, (1), (1), (1), ?_, ?_⟩
    · have key : crs ![-(s06n3 t / s06d1 t), (s06n4 t / s06d1 t), -(s06n5 t / s06d1 t)] ![-(s06n12 t / s06d4 t), -(s06n13 t / s06d4 t), (s06n14 t / s06d4 t)] ![(s06n12 t / s06d4 t), (s06n13 t / s06d4 t), (s06n14 t / s06d4 t)] (1) (1) (1) = s06C3 t / (s06d1 t * s06d4 t) := by
        simp [crs]
        field_simp
        simp only [s06d1, s06d4, s06n3, s06n4, s06n5, s06n12, s06n13, s06n14, s06C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s06C3_ne t h0 h1) (mul_ne_zero (hd1) hd4))
    · have key : ((-8448) + 256 * t) * -(s06n9 t / s06d3 t) + ((-6976) + 5184 * t) * -(s06n10 t / s06d3 t) + ((-12608) + (-1216) * t) * (s06n11 t / s06d3 t) - ((-3349) + 2632 * t + 285 * t ^ 2) = s06W3 t / s06d3 t := by
        field_simp
        simp only [s06d3, s06n9, s06n10, s06n11, s06W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s06W3_ne t h0 h1) hd3)
lemma s06_joined : JoinedIn valid (Kv (s06v 0)) (Kv (s06v 1)) :=
  piece s06v s06_cont (fun t ht => s06_valid t ht.1 ht.2)
lemma s06_e0 : s06v 0 = ![523790278183 / 814705811936, 75261334353 / 1629411623872, -155380872473 / 814705811936, 157417492559 / 138692030368, 3163107569 / 4140060608, -83687896605 / 138692030368, -451 / 1072, 39 / 64, 451 / 2144, 13 / 16, 53501773 / 25016704, -152353409 / 200133632, 8657298077 / 11474276944, -2621016849 / 2868569236, 17 / 64] := by
  unfold s06v
  norm_num [s06n0, s06n1, s06n2, s06n3, s06n4, s06n5, s06n6, s06n7, s06n8, s06n9, s06n10, s06n11, s06n12, s06n13, s06n14, s06d0, s06d1, s06d2, s06d3, s06d4]
lemma s06_e1 : s06v 1 = ![130799 / 370944, 2075 / 13248, -36725 / 185472, 28211 / 7296, 3355 / 1824, -7603 / 3648, -561 / 896, 15 / 32, 153 / 448, 11 / 16, 3375 / 5264, -3915 / 10528, 1407 / 16640, -201 / 520, 1 / 32] := by
  unfold s06v
  norm_num [s06n0, s06n1, s06n2, s06n3, s06n4, s06n5, s06n6, s06n7, s06n8, s06n9, s06n10, s06n11, s06n12, s06n13, s06n14, s06d0, s06d1, s06d2, s06d3, s06d4]
lemma s06_J : JoinedIn valid (Kv ![523790278183 / 814705811936, 75261334353 / 1629411623872, -155380872473 / 814705811936, 157417492559 / 138692030368, 3163107569 / 4140060608, -83687896605 / 138692030368, -451 / 1072, 39 / 64, 451 / 2144, 13 / 16, 53501773 / 25016704, -152353409 / 200133632, 8657298077 / 11474276944, -2621016849 / 2868569236, 17 / 64]) (Kv ![130799 / 370944, 2075 / 13248, -36725 / 185472, 28211 / 7296, 3355 / 1824, -7603 / 3648, -561 / 896, 15 / 32, 153 / 448, 11 / 16, 3375 / 5264, -3915 / 10528, 1407 / 16640, -201 / 520, 1 / 32]) := by
  have h := s06_joined
  rw [s06_e0, s06_e1] at h
  exact h

noncomputable def s07Bd0 (t : ℝ) : ℝ := 370944 + 11360 * t + 64 * t ^ 2
noncomputable def s07Bd1 (t : ℝ) : ℝ := 7296 + 6880 * t + (-64) * t ^ 2
noncomputable def s07Bd2 (t : ℝ) : ℝ := 896
noncomputable def s07Bd3 (t : ℝ) : ℝ := 52640 + (-3200) * t
noncomputable def s07Bd4 (t : ℝ) : ℝ := 16640 + (-5216) * t + (-448) * t ^ 2
noncomputable def s07Bn0 (t : ℝ) : ℝ := 130799 + 5184 * t + (-2482) * t ^ 2 + (-4) * t ^ 3
noncomputable def s07Bn1 (t : ℝ) : ℝ := 58100 + (-868) * t + 540 * t ^ 2 + (-8) * t ^ 3
noncomputable def s07Bn2 (t : ℝ) : ℝ := (-73450) + 2113 * t + (-72) * t ^ 2 + (-68) * t ^ 3
noncomputable def s07Bn3 (t : ℝ) : ℝ := 28211 + (-5958) * t + 710 * t ^ 2 + 4 * t ^ 3
noncomputable def s07Bn4 (t : ℝ) : ℝ := 13420 + (-832) * t + 480 * t ^ 2 + 8 * t ^ 3
noncomputable def s07Bn5 (t : ℝ) : ℝ := (-15206) + 2829 * t + (-248) * t ^ 2 + (-52) * t ^ 3
noncomputable def s07Bn6 (t : ℝ) : ℝ := (-561) + 330 * t
noncomputable def s07Bn7 (t : ℝ) : ℝ := 420 + (-112) * t
noncomputable def s07Bn8 (t : ℝ) : ℝ := 306 + (-180) * t
noncomputable def s07Bn9 (t : ℝ) : ℝ := 36190 + (-5490) * t + 200 * t ^ 2
noncomputable def s07Bn10 (t : ℝ) : ℝ := 33750 + (-4700) * t + 400 * t ^ 2
noncomputable def s07Bn11 (t : ℝ) : ℝ := (-19575) + 2726 * t + (-232) * t ^ 2
noncomputable def s07Bn12 (t : ℝ) : ℝ := 1407 + (-3122) * t + 602 * t ^ 2 + 28 * t ^ 3
noncomputable def s07Bn13 (t : ℝ) : ℝ := (-6432) + 2212 * t + (-112) * t ^ 2 + (-8) * t ^ 3
noncomputable def s07Bn14 (t : ℝ) : ℝ := 520 + (-1203) * t + 312 * t ^ 2 + 28 * t ^ 3
noncomputable def s07Bv (t : ℝ) : Fin 15 → ℝ := ![s07Bn0 t / s07Bd0 t, s07Bn1 t / s07Bd0 t, s07Bn2 t / s07Bd0 t, s07Bn3 t / s07Bd1 t, s07Bn4 t / s07Bd1 t, s07Bn5 t / s07Bd1 t, s07Bn6 t / s07Bd2 t, s07Bn7 t / s07Bd2 t, s07Bn8 t / s07Bd2 t, s07Bn9 t / s07Bd3 t, s07Bn10 t / s07Bd3 t, s07Bn11 t / s07Bd3 t, s07Bn12 t / s07Bd4 t, s07Bn13 t / s07Bd4 t, s07Bn14 t / s07Bd4 t]
noncomputable def s07BE1 (t : ℝ) : ℝ := 829911040 + (-287974400) * t + (-13834240) * t ^ 2
noncomputable def s07BE2 (t : ℝ) : ℝ := (-25461156000) + 3736543680 * t + (-293264640) * t ^ 2 + (-6973440) * t ^ 3
noncomputable def s07BE3 (t : ℝ) : ℝ := 8359968768 + (-1583789632) * t + (-306243904) * t ^ 2 + (-3393408) * t ^ 3 + 571904 * t ^ 4 + 8192 * t ^ 5
noncomputable def s07BE4 (t : ℝ) : ℝ := 41536000 + (-12935072) * t + 5650176 * t ^ 2 + 17536 * t ^ 3
noncomputable def s07BE5 (t : ℝ) : ℝ := 3099594240 + (-1538037824) * t + 230558848 * t ^ 2 + (-7404544) * t ^ 3 + (-151552) * t ^ 4
noncomputable def s07BE6 (t : ℝ) : ℝ := 1167565056 + (-587573056) * t + 112964096 * t ^ 2 + (-12615680) * t ^ 3 + (-1541120) * t ^ 4 + (-21504) * t ^ 5
noncomputable def s07BE7 (t : ℝ) : ℝ := (-2558976) + 1505280 * t
noncomputable def s07BE8 (t : ℝ) : ℝ := 9167256000 + (-1833905280) * t + 186255360 * t ^ 2 + (-6604800) * t ^ 3
noncomputable def s07BE9 (t : ℝ) : ℝ := (-214056960) + 140713984 * t + (-21039872) * t ^ 2 + (-1079808) * t ^ 3 + 183808 * t ^ 4 + 7168 * t ^ 5
noncomputable def s07BC1 (t : ℝ) : ℝ := 15736050 + (-3395580) * t + (-3447600) * t ^ 2
noncomputable def s07BW1 (t : ℝ) : ℝ := 53306240 + (-9668352) * t + 1225984 * t ^ 2 + 68608 * t ^ 3 + 1024 * t ^ 4
noncomputable def s07BC2 (t : ℝ) : ℝ := (-57831843377600) + 34129362273280 * t + (-8722366628096) * t ^ 2 + 1317556459520 * t ^ 3 + (-20277337088) * t ^ 4 + (-3260936192) * t ^ 5 + 358395904 * t ^ 6 + 8503296 * t ^ 7
noncomputable def s07BW2 (t : ℝ) : ℝ := 24924640 + (-2428160) * t + 61120 * t ^ 2 + 6400 * t ^ 3
noncomputable def s07BC3 (t : ℝ) : ℝ := (-517819416) + 214868152 * t + (-42659392) * t ^ 2 + 3478896 * t ^ 3 + 536800 * t ^ 4 + 2624 * t ^ 5 + (-384) * t ^ 6
noncomputable def s07BW3 (t : ℝ) : ℝ := (-25881984) + 3513472 * t + (-1009408) * t ^ 2 + (-126464) * t ^ 3 + (-3072) * t ^ 4
noncomputable def s07BL1 (t : ℝ) : ℝ := (-960)
noncomputable def s07BL2 (t : ℝ) : ℝ := (-128) + (-16) * t
noncomputable def s07BL3 (t : ℝ) : ℝ := (-512) + 64 * t
lemma s07Bd0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07Bd0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07Bd0 t = (1 : ℝ) * ((100000 : ℝ) + ((270944 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (553248 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (282368 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07Bd0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07Bd1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07Bd1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07Bd1 t = (1 : ℝ) * ((3000 : ℝ) + ((4296 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (15472 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (11112 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07Bd1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07Bd2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07Bd2 t ≠ 0 := by
  unfold s07Bd2
  norm_num
lemma s07Bd3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07Bd3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07Bd3 t = (1 : ℝ) * ((20000 : ℝ) + ((32640 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (29440 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07Bd3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07Bd4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07Bd4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07Bd4 t = (1 : ℝ) * ((5000 : ℝ) + ((11640 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (18064 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (5976 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07Bd4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BE1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BE1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BE1 t = (1 : ℝ) * ((200000000 : ℝ) + ((629911040 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (971847680 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (328102400 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BE1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BE2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BE2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BE2 t = (-1 : ℝ) * ((10000000000 : ℝ) + ((15461156000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (42646924320 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (39203645280 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (12024850400 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BE2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BE3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BE3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BE3 t = (1 : ℝ) * ((3000000000 : ℝ) + ((5359968768 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (25216054208 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (46958285248 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (43174824768 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (19539738688 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (3467121920 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BE3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BE4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BE4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BE4 t = (1 : ℝ) * ((10000000 : ℝ) + ((31536000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (81672928 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (74388032 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (24268640 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BE4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BE5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BE5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BE5 t = (1 : ℝ) * ((800000000 : ℝ) + ((2299594240 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (7660339136 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (9414010816 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (5037976640 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (984559168 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BE5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BE6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BE6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BE6 t = (1 : ℝ) * ((300000000 : ℝ) + ((867565056 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (3750252224 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (6438322432 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (5476488832 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (2299652864 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (378777792 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BE6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BE7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BE7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BE7 t = (-1 : ℝ) * ((500000 : ℝ) + ((2058976 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (553696 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BE7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BE8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BE8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BE8 t = (1 : ℝ) * ((3000000000 : ℝ) + ((6167256000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (16667862720 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (15020212800 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (4513001280 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BE8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BE9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BE9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BE9 t = (-1 : ℝ) * ((40000000 : ℝ) + ((174056960 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (729570816 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (1198753536 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (960485120 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (372524288 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (55271680 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BE9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BC1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BC1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BC1 t = (1 : ℝ) * ((4000000 : ℝ) + ((11736050 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (20076520 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (4892870 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BC1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BW1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BW1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BW1 t = (1 : ℝ) * ((20000000 : ℝ) + ((33306240 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (123556608 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (172058368 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (106740480 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (24933504 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BW1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BC2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BC2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BC2 t = (-1 : ℝ) * ((10000000000000 : ℝ) + ((47831843377600 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 7 + (300693541369920 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 6 + (808414903918016 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 5 + (1204468360797760 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 4 + (1073500990530368 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 3 + (571910697301696 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 2 + (168455332793664 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 1 + (21130462646976 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BC2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BW2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BW2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BW2 t = (1 : ℝ) * ((10000000 : ℝ) + ((14924640 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (42345760 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (39978720 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (12564000 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BW2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BC3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BC3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BC3 t = (-1 : ℝ) * ((100000000 : ℝ) + ((417819416 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (2292048344 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (5235609872 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (6374865472 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (4363592584 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1591700392 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (241592720 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BC3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BW3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BW3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BW3 t = (-1 : ℝ) * ((10000000 : ℝ) + ((15881984 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (60014464 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (85760896 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (55132800 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (13507456 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BW3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BL1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BL1 t ≠ 0 := by
  unfold s07BL1
  norm_num
lemma s07BL2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BL2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BL2 t = (-1 : ℝ) * ((60 : ℝ) + ((68 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (84 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BL2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07BL3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s07BL3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s07BL3 t = (-1 : ℝ) * ((200 : ℝ) + ((312 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (248 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s07BL3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s07B_cont : ContinuousOn s07Bv (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s07Bn0 s07Bd0 (by unfold s07Bn0; fun_prop) (by unfold s07Bd0; fun_prop) s07Bd0_ne
  · exact cdiv s07Bn1 s07Bd0 (by unfold s07Bn1; fun_prop) (by unfold s07Bd0; fun_prop) s07Bd0_ne
  · exact cdiv s07Bn2 s07Bd0 (by unfold s07Bn2; fun_prop) (by unfold s07Bd0; fun_prop) s07Bd0_ne
  · exact cdiv s07Bn3 s07Bd1 (by unfold s07Bn3; fun_prop) (by unfold s07Bd1; fun_prop) s07Bd1_ne
  · exact cdiv s07Bn4 s07Bd1 (by unfold s07Bn4; fun_prop) (by unfold s07Bd1; fun_prop) s07Bd1_ne
  · exact cdiv s07Bn5 s07Bd1 (by unfold s07Bn5; fun_prop) (by unfold s07Bd1; fun_prop) s07Bd1_ne
  · exact cdiv s07Bn6 s07Bd2 (by unfold s07Bn6; fun_prop) (by unfold s07Bd2; fun_prop) s07Bd2_ne
  · exact cdiv s07Bn7 s07Bd2 (by unfold s07Bn7; fun_prop) (by unfold s07Bd2; fun_prop) s07Bd2_ne
  · exact cdiv s07Bn8 s07Bd2 (by unfold s07Bn8; fun_prop) (by unfold s07Bd2; fun_prop) s07Bd2_ne
  · exact cdiv s07Bn9 s07Bd3 (by unfold s07Bn9; fun_prop) (by unfold s07Bd3; fun_prop) s07Bd3_ne
  · exact cdiv s07Bn10 s07Bd3 (by unfold s07Bn10; fun_prop) (by unfold s07Bd3; fun_prop) s07Bd3_ne
  · exact cdiv s07Bn11 s07Bd3 (by unfold s07Bn11; fun_prop) (by unfold s07Bd3; fun_prop) s07Bd3_ne
  · exact cdiv s07Bn12 s07Bd4 (by unfold s07Bn12; fun_prop) (by unfold s07Bd4; fun_prop) s07Bd4_ne
  · exact cdiv s07Bn13 s07Bd4 (by unfold s07Bn13; fun_prop) (by unfold s07Bd4; fun_prop) s07Bd4_ne
  · exact cdiv s07Bn14 s07Bd4 (by unfold s07Bn14; fun_prop) (by unfold s07Bd4; fun_prop) s07Bd4_ne
set_option maxHeartbeats 2000000 in
lemma s07B_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s07Bv t) ∈ valid := by
  have hd0 := s07Bd0_ne t h0 h1
  have hd1 := s07Bd1_ne t h0 h1
  have hd2 := s07Bd2_ne t h0 h1
  have hd3 := s07Bd3_ne t h0 h1
  have hd4 := s07Bd4_ne t h0 h1
  have e0 : s07Bv t 0 = s07Bn0 t / s07Bd0 t := rfl
  have e1 : s07Bv t 1 = s07Bn1 t / s07Bd0 t := rfl
  have e2 : s07Bv t 2 = s07Bn2 t / s07Bd0 t := rfl
  have e3 : s07Bv t 3 = s07Bn3 t / s07Bd1 t := rfl
  have e4 : s07Bv t 4 = s07Bn4 t / s07Bd1 t := rfl
  have e5 : s07Bv t 5 = s07Bn5 t / s07Bd1 t := rfl
  have e6 : s07Bv t 6 = s07Bn6 t / s07Bd2 t := rfl
  have e7 : s07Bv t 7 = s07Bn7 t / s07Bd2 t := rfl
  have e8 : s07Bv t 8 = s07Bn8 t / s07Bd2 t := rfl
  have e9 : s07Bv t 9 = s07Bn9 t / s07Bd3 t := rfl
  have e10 : s07Bv t 10 = s07Bn10 t / s07Bd3 t := rfl
  have e11 : s07Bv t 11 = s07Bn11 t / s07Bd3 t := rfl
  have e12 : s07Bv t 12 = s07Bn12 t / s07Bd4 t := rfl
  have e13 : s07Bv t 13 = s07Bn13 t / s07Bd4 t := rfl
  have e14 : s07Bv t 14 = s07Bn14 t / s07Bd4 t := rfl
  refine d2_valid _ ((-960)) (32 + (-64) * t) ((-1760)) (15 + (-34) * t + 8 * t ^ 2) ((-128) + (-16) * t) (232) (400) ((-88) + (-3) * t + 1 * t ^ 2) ((-512) + 64 * t) ((-112) + 224 * t) ((-864) + (-32) * t) ((-27) + 53 * t + 2 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s07Bd0, s07Bn0, s07Bn1, s07Bn2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s07Bd2, s07Bn6, s07Bn7, s07Bn8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s07Bd2, s07Bn6, s07Bn7, s07Bn8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s07Bd1, s07Bn3, s07Bn4, s07Bn5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s07Bd3, s07Bn9, s07Bn10, s07Bn11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s07Bd0, s07Bn0, s07Bn1, s07Bn2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s07Bd3, s07Bn9, s07Bn10, s07Bn11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s07Bd3, s07Bn9, s07Bn10, s07Bn11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s07Bd1, s07Bn3, s07Bn4, s07Bn5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s07Bd4, s07Bn12, s07Bn13, s07Bn14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s07Bd0, s07Bn0, s07Bn1, s07Bn2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s07Bd2, s07Bn6, s07Bn7, s07Bn8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s07Bd1, s07Bn3, s07Bn4, s07Bn5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s07Bd4, s07Bn12, s07Bn13, s07Bn14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s07Bd4, s07Bn12, s07Bn13, s07Bn14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-960)) + (0 : ℝ) * (32 + (-64) * t) + (0 : ℝ) * ((-1760)) = s07BL1 t := by
      unfold s07BL1
      ring
    rw [key]
    exact s07BL1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-128) + (-16) * t) + (0 : ℝ) * (232) + (0 : ℝ) * (400) = s07BL2 t := by
      unfold s07BL2
      ring
    rw [key]
    exact s07BL2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-512) + 64 * t) + (0 : ℝ) * ((-112) + 224 * t) + (0 : ℝ) * ((-864) + (-32) * t) = s07BL3 t := by
      unfold s07BL3
      ring
    rw [key]
    exact s07BL3_ne t h0 h1
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s07BE1 t / (s07Bd0 t * s07Bd2 t)) ?_ (div_ne_zero (s07BE1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s07Bd0, s07Bd2, s07Bn0, s07Bn1, s07Bn2, s07Bn6, s07Bn7, s07Bn8, s07BE1]
    ring
  · refine ⟨(1), (2), (0), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s07BE2 t / (s07Bd0 t * s07Bd3 t)) ?_ (div_ne_zero (s07BE2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s07Bd0, s07Bd3, s07Bn0, s07Bn1, s07Bn2, s07Bn9, s07Bn10, s07Bn11, s07BE2]
    ring
  · refine ⟨(1), (2), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s07BE3 t / (s07Bd0 t * s07Bd4 t)) ?_ (div_ne_zero (s07BE3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s07Bd0, s07Bd4, s07Bn0, s07Bn1, s07Bn2, s07Bn12, s07Bn13, s07Bn14, s07BE3]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s07BE4 t / (s07Bd1 t * s07Bd2 t)) ?_ (div_ne_zero (s07BE4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s07Bd1, s07Bd2, s07Bn3, s07Bn4, s07Bn5, s07Bn6, s07Bn7, s07Bn8, s07BE4]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s07BE5 t / (s07Bd1 t * s07Bd3 t)) ?_ (div_ne_zero (s07BE5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s07Bd1, s07Bd3, s07Bn3, s07Bn4, s07Bn5, s07Bn9, s07Bn10, s07Bn11, s07BE5]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s07BE6 t / (s07Bd1 t * s07Bd4 t)) ?_ (div_ne_zero (s07BE6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s07Bd1, s07Bd4, s07Bn3, s07Bn4, s07Bn5, s07Bn12, s07Bn13, s07Bn14, s07BE6]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s07BE7 t / (s07Bd2 t * s07Bd2 t)) ?_ (div_ne_zero (s07BE7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s07Bd2, s07Bn6, s07Bn7, s07Bn8, s07BE7]
    ring
  · refine ⟨(0), (2), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s07BE8 t / (s07Bd3 t * s07Bd3 t)) ?_ (div_ne_zero (s07BE8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s07Bd3, s07Bn9, s07Bn10, s07Bn11, s07BE8]
    ring
  · refine ⟨(0), (1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s07BE9 t / (s07Bd4 t * s07Bd4 t)) ?_ (div_ne_zero (s07BE9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s07Bd4, s07Bn12, s07Bn13, s07Bn14, s07BE9]
    ring
  · refine ⟨1, 2, 4, 7, (1), (0), (1), ?_, ?_⟩
    · have key : crs ![(s07Bn6 t / s07Bd2 t), (s07Bn7 t / s07Bd2 t), (s07Bn8 t / s07Bd2 t)] ![-(s07Bn6 t / s07Bd2 t), (s07Bn7 t / s07Bd2 t), -(s07Bn8 t / s07Bd2 t)] ![(s07Bn9 t / s07Bd3 t), (s07Bn10 t / s07Bd3 t), (s07Bn11 t / s07Bd3 t)] (1) (0) (1) = s07BC1 t / (s07Bd2 t * s07Bd3 t) := by
        simp [crs]
        field_simp
        simp only [s07Bd2, s07Bd3, s07Bn6, s07Bn7, s07Bn8, s07Bn9, s07Bn10, s07Bn11, s07BC1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s07BC1_ne t h0 h1) (mul_ne_zero (hd2) hd3))
    · have key : ((-960)) * -(s07Bn3 t / s07Bd1 t) + (32 + (-64) * t) * -(s07Bn4 t / s07Bd1 t) + ((-1760)) * (s07Bn5 t / s07Bd1 t) - (15 + (-34) * t + 8 * t ^ 2) = s07BW1 t / s07Bd1 t := by
        field_simp
        simp only [s07Bd1, s07Bn3, s07Bn4, s07Bn5, s07BW1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s07BW1_ne t h0 h1) hd1)
  · refine ⟨1, 3, 4, 14, (-1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s07Bn9 t / s07Bd3 t), (s07Bn10 t / s07Bd3 t), (s07Bn11 t / s07Bd3 t)] ![(s07Bn3 t / s07Bd1 t), -(s07Bn4 t / s07Bd1 t), -(s07Bn5 t / s07Bd1 t)] ![(s07Bn12 t / s07Bd4 t), (s07Bn13 t / s07Bd4 t), (s07Bn14 t / s07Bd4 t)] (-1) (1) (1) = s07BC2 t / (s07Bd1 t * s07Bd3 t * s07Bd4 t) := by
        simp [crs]
        field_simp
        simp only [s07Bd1, s07Bd3, s07Bd4, s07Bn3, s07Bn4, s07Bn5, s07Bn9, s07Bn10, s07Bn11, s07Bn12, s07Bn13, s07Bn14, s07BC2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s07BC2_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd3) hd4))
    · have key : ((-128) + (-16) * t) * -(s07Bn9 t / s07Bd3 t) + (232) * (s07Bn10 t / s07Bd3 t) + (400) * -(s07Bn11 t / s07Bd3 t) - ((-88) + (-3) * t + 1 * t ^ 2) = s07BW2 t / s07Bd3 t := by
        field_simp
        simp only [s07Bd3, s07Bn9, s07Bn10, s07Bn11, s07BW2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s07BW2_ne t h0 h1) hd3)
  · refine ⟨2, 3, 4, 2, (1), (0), (1), ?_, ?_⟩
    · have key : crs ![-(s07Bn3 t / s07Bd1 t), (s07Bn4 t / s07Bd1 t), -(s07Bn5 t / s07Bd1 t)] ![-(s07Bn12 t / s07Bd4 t), -(s07Bn13 t / s07Bd4 t), (s07Bn14 t / s07Bd4 t)] ![(s07Bn12 t / s07Bd4 t), (s07Bn13 t / s07Bd4 t), (s07Bn14 t / s07Bd4 t)] (1) (0) (1) = s07BC3 t / (s07Bd1 t * s07Bd4 t) := by
        simp [crs]
        field_simp
        simp only [s07Bd1, s07Bd4, s07Bn3, s07Bn4, s07Bn5, s07Bn12, s07Bn13, s07Bn14, s07BC3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s07BC3_ne t h0 h1) (mul_ne_zero (hd1) hd4))
    · have key : ((-512) + 64 * t) * (s07Bn3 t / s07Bd1 t) + ((-112) + 224 * t) * -(s07Bn4 t / s07Bd1 t) + ((-864) + (-32) * t) * -(s07Bn5 t / s07Bd1 t) - ((-27) + 53 * t + 2 * t ^ 2) = s07BW3 t / s07Bd1 t := by
        field_simp
        simp only [s07Bd1, s07Bn3, s07Bn4, s07Bn5, s07BW3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s07BW3_ne t h0 h1) hd1)
lemma s07B_joined : JoinedIn valid (Kv (s07Bv 0)) (Kv (s07Bv 1)) :=
  piece s07Bv s07B_cont (fun t ht => s07B_valid t ht.1 ht.2)
lemma s07B_e0 : s07Bv 0 = ![130799 / 370944, 2075 / 13248, -36725 / 185472, 28211 / 7296, 3355 / 1824, -7603 / 3648, -561 / 896, 15 / 32, 153 / 448, 11 / 16, 3375 / 5264, -3915 / 10528, 1407 / 16640, -201 / 520, 1 / 32] := by
  unfold s07Bv
  norm_num [s07Bn0, s07Bn1, s07Bn2, s07Bn3, s07Bn4, s07Bn5, s07Bn6, s07Bn7, s07Bn8, s07Bn9, s07Bn10, s07Bn11, s07Bn12, s07Bn13, s07Bn14, s07Bd0, s07Bd1, s07Bd2, s07Bd3, s07Bd4]
lemma s07B_e1 : s07Bv 1 = ![6357 / 18208, 2063 / 13656, -10211 / 54624, 3281 / 2016, 467 / 504, -1811 / 2016, -33 / 128, 11 / 32, 9 / 64, 5 / 8, 2945 / 4944, -17081 / 49440, -155 / 1568, -155 / 392, -1 / 32] := by
  unfold s07Bv
  norm_num [s07Bn0, s07Bn1, s07Bn2, s07Bn3, s07Bn4, s07Bn5, s07Bn6, s07Bn7, s07Bn8, s07Bn9, s07Bn10, s07Bn11, s07Bn12, s07Bn13, s07Bn14, s07Bd0, s07Bd1, s07Bd2, s07Bd3, s07Bd4]
lemma s07B_J : JoinedIn valid (Kv ![130799 / 370944, 2075 / 13248, -36725 / 185472, 28211 / 7296, 3355 / 1824, -7603 / 3648, -561 / 896, 15 / 32, 153 / 448, 11 / 16, 3375 / 5264, -3915 / 10528, 1407 / 16640, -201 / 520, 1 / 32]) (Kv ![6357 / 18208, 2063 / 13656, -10211 / 54624, 3281 / 2016, 467 / 504, -1811 / 2016, -33 / 128, 11 / 32, 9 / 64, 5 / 8, 2945 / 4944, -17081 / 49440, -155 / 1568, -155 / 392, -1 / 32]) := by
  have h := s07B_joined
  rw [s07B_e0, s07B_e1] at h
  exact h

noncomputable def s08d0 (t : ℝ) : ℝ := 1529472 + 2819968 * t + (-344384) * t ^ 2 + (-8576) * t ^ 3
noncomputable def s08d1 (t : ℝ) : ℝ := 56448 + 93056 * t + (-17600) * t ^ 2 + (-1536) * t ^ 3
noncomputable def s08d2 (t : ℝ) : ℝ := 4480 + 4384 * t + 256 * t ^ 2
noncomputable def s08d3 (t : ℝ) : ℝ := 98880 + 5888 * t + 448 * t ^ 2
noncomputable def s08d4 (t : ℝ) : ℝ := 43904 + (-6016) * t + 960 * t ^ 2
noncomputable def s08n0 (t : ℝ) : ℝ := 533988 + 910968 * t + (-190187) * t ^ 2 + (-63599) * t ^ 3 + (-1055) * t ^ 4
noncomputable def s08n1 (t : ℝ) : ℝ := 231056 + 238356 * t + (-217032) * t ^ 2 + 33475 * t ^ 3 + 660 * t ^ 4
noncomputable def s08n2 (t : ℝ) : ℝ := (-285908) + (-420624) * t + 208564 * t ^ 2 + (-23017) * t ^ 3 + 1325 * t ^ 4
noncomputable def s08n3 (t : ℝ) : ℝ := 91868 + 219568 * t + (-128871) * t ^ 2 + 3595 * t ^ 3 + 275 * t ^ 4
noncomputable def s08n4 (t : ℝ) : ℝ := 52304 + 105500 * t + (-46320) * t ^ 2 + (-3875) * t ^ 3 + 40 * t ^ 4
noncomputable def s08n5 (t : ℝ) : ℝ := (-50708) + (-120264) * t + 72640 * t ^ 2 + (-5903) * t ^ 3 + 975 * t ^ 4
noncomputable def s08n6 (t : ℝ) : ℝ := (-1155) + (-4112) * t + 2602 * t ^ 2 + 100 * t ^ 3
noncomputable def s08n7 (t : ℝ) : ℝ := 1540 + 807 * t + (-597) * t ^ 2 + (-40) * t ^ 3
noncomputable def s08n8 (t : ℝ) : ℝ := 630 + 2178 * t + (-1648) * t ^ 2 + 100 * t ^ 3
noncomputable def s08n9 (t : ℝ) : ℝ := 61800 + 2135 * t + 188 * t ^ 2 + (-7) * t ^ 3
noncomputable def s08n10 (t : ℝ) : ℝ := 58900 + (-11522) * t + 3346 * t ^ 2 + 72 * t ^ 3
noncomputable def s08n11 (t : ℝ) : ℝ := (-34162) + (-880) * t + (-310) * t ^ 2 + (-504) * t ^ 3
noncomputable def s08n12 (t : ℝ) : ℝ := (-4340) + (-4660) * t + 2165 * t ^ 2 + (-50) * t ^ 3
noncomputable def s08n13 (t : ℝ) : ℝ := (-17360) + 9260 * t + (-1240) * t ^ 2 + 25 * t ^ 3
noncomputable def s08n14 (t : ℝ) : ℝ := (-1372) + 188 * t + (-30) * t ^ 2
noncomputable def s08v (t : ℝ) : Fin 15 → ℝ := ![s08n0 t / s08d0 t, s08n1 t / s08d0 t, s08n2 t / s08d0 t, s08n3 t / s08d1 t, s08n4 t / s08d1 t, s08n5 t / s08d1 t, s08n6 t / s08d2 t, s08n7 t / s08d2 t, s08n8 t / s08d2 t, s08n9 t / s08d3 t, s08n10 t / s08d3 t, s08n11 t / s08d3 t, s08n12 t / s08d4 t, s08n13 t / s08d4 t, s08n14 t / s08d4 t]
noncomputable def s08E1 (t : ℝ) : ℝ := 10562048000 + 40182369920 * t + 25380411136 * t ^ 2 + (-25557403456) * t ^ 3 + 1365628384 * t ^ 4 + 51471776 * t ^ 5 + (-21760) * t ^ 6
noncomputable def s08E2 (t : ℝ) : ℝ := (-108959719680) + (-207863247744) * t + 29477179072 * t ^ 2 + (-17124261440) * t ^ 3 + 554390400 * t ^ 4 + 36871232 * t ^ 5 + 380480 * t ^ 6
noncomputable def s08E3 (t : ℝ) : ℝ := 66778034176 + 100015150592 * t + (-45918181120) * t ^ 2 + 1058450048 * t ^ 3 + 201457664 * t ^ 4 + (-27219520) * t ^ 5 + (-593600) * t ^ 6
noncomputable def s08E4 (t : ℝ) : ℝ := 685372800 + 2139418624 * t + 563646912 * t ^ 2 + (-363980320) * t ^ 3 + (-112434272) * t ^ 4 + (-9602944) * t ^ 5 + (-230400) * t ^ 6
noncomputable def s08E5 (t : ℝ) : ℝ := 14276473344 + 41722470400 * t + (-27010744576) * t ^ 2 + (-158575680) * t ^ 3 + (-138556992) * t ^ 4 + 13040960 * t ^ 5 + 562240 * t ^ 6
noncomputable def s08E6 (t : ℝ) : ℝ := 10860444672 + 24600364544 * t + (-17215229696) * t ^ 2 + 2528778112 * t ^ 3 + (-343634560) * t ^ 4 + 19970880 * t ^ 5 + (-561600) * t ^ 6
noncomputable def s08E7 (t : ℝ) : ℝ := (-26342400) + (-118979840) * t + (-31316096) * t ^ 2 + 55648512 * t ^ 3 + 4385024 * t ^ 4 + 51200 * t ^ 5
noncomputable def s08E8 (t : ℝ) : ℝ := 18403941120 + (-1008663808) * t + 681073920 * t ^ 2 + 147427584 * t ^ 3 + 10058752 * t ^ 4 + 516096 * t ^ 5
noncomputable def s08E9 (t : ℝ) : ℝ := (-1905433600) + 665011200 * t + (-15788800) * t ^ 2 + (-4492800) * t ^ 3 + 2076800 * t ^ 4 + (-48000) * t ^ 5
noncomputable def s08C1 (t : ℝ) : ℝ := 88928700 + 320165080 * t + (-173102840) * t ^ 2 + 36051900 * t ^ 3 + (-33165640) * t ^ 4 + (-1207000) * t ^ 5
noncomputable def s08W1 (t : ℝ) : ℝ := 179734016 + 439995648 * t + (-231237504) * t ^ 2 + 2398528 * t ^ 3 + (-1665600) * t ^ 4 + (-17280) * t ^ 5
noncomputable def s08C2 (t : ℝ) : ℝ := (-5915020720) + 636574984 * t + 45967820 * t ^ 2 + (-75998432) * t ^ 3 + 11254364 * t ^ 4 + 1438672 * t ^ 5 + (-40320) * t ^ 6
noncomputable def s08W2 (t : ℝ) : ℝ := 361024000 + (-24628224) * t + 1163392 * t ^ 2 + 3128832 * t ^ 3 + 68992 * t ^ 4
noncomputable def s08C3 (t : ℝ) : ℝ := (-3643655680) + (-7325218880) * t + 7958241760 * t ^ 2 + (-2134522560) * t ^ 3 + 212262080 * t ^ 4 + (-22785700) * t ^ 5 + 58450 * t ^ 6 + 9750 * t ^ 7
noncomputable def s08W3 (t : ℝ) : ℝ := (-188059648) + (-444806656) * t + 254429952 * t ^ 2 + (-16300160) * t ^ 3 + 3119680 * t ^ 4 + 62400 * t ^ 5
noncomputable def s08L1 (t : ℝ) : ℝ := (-960) + 64 * t
noncomputable def s08L2 (t : ℝ) : ℝ := (-1152) + 320 * t
noncomputable def s08L3 (t : ℝ) : ℝ := (-896) + 160 * t
lemma s08d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08d0 t = (1 : ℝ) * ((700000 : ℝ) + ((829472 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (5308384 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (7783968 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (3296480 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08d1 t = (1 : ℝ) * ((20000 : ℝ) + ((36448 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (202400 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (277856 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (110368 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08d2 t = (1 : ℝ) * ((2000 : ℝ) + ((2480 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (9344 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (7120 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08d3 t = (1 : ℝ) * ((40000 : ℝ) + ((58880 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (123648 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (65216 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08d4 t = (1 : ℝ) * ((10000 : ℝ) + ((33904 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (61792 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (28848 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08E1 t = (1 : ℝ) * ((5000000000 : ℝ) + ((5562048000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (73554657920 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (309722980736 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (589028900288 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (562230304032 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (261916300320 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (46984504000 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08E2 t = (-1 : ℝ) * ((50000000000 : ℝ) + ((58959719680 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (561621565824 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1894234854848 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (3157042416192 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (2836983592128 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1325392972800 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (253878407680 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08E3 t = (1 : ℝ) * ((30000000000 : ℝ) + ((36778034176 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (320683355648 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1005828084480 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1553097915008 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1279689739648 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (540622279488 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (92107098240 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08E4 t = (1 : ℝ) * ((300000000 : ℝ) + ((385372800 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (4451655424 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (17041332032 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (30992249568 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (29352284480 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (13937505120 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (2602190400 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08E5 t = (1 : ℝ) * ((7000000000 : ℝ) + ((7276473344 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (85381310464 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (290748707584 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (454552616896 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (363693052672 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (143488413696 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (21704669696 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08E6 t = (1 : ℝ) * ((5000000000 : ℝ) + ((5860444672 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (59763032576 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (193693263104 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (296880398208 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (237861637120 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (96222608064 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (15450132352 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08E7 t = (-1 : ℝ) * ((10000000 : ℝ) + ((16342400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (200691840 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (670659456 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (915602816 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (535897600 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (106553600 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08E8 t = (1 : ℝ) * ((9000000000 : ℝ) + ((9403941120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (46011041792 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (90685829888 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (90178077696 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (45333186048 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (9234353664 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08E9 t = (-1 : ℝ) * ((600000000 : ℝ) + ((1305433600 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (5862156800 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (10410080000 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (9116128000 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (3921398400 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (658675200 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08C1 t = (1 : ℝ) * ((40000000 : ℝ) + ((48928700 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (564808580 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (1596844480 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (1927020860 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1044933460 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (197670200 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08W1 t = (1 : ℝ) * ((80000000 : ℝ) + ((99734016 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (938665728 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (2526085248 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (2946000064 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1568071616 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (309207808 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08C2 t = (-1 : ℝ) * ((2000000000 : ℝ) + ((3915020720 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (22853549336 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (55496468060 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (71826791712 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (52300494972 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (20327426016 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (3295823632 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08W2 t = (1 : ℝ) * ((100000000 : ℝ) + ((261024000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (1019467776 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (1493422720 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (975666944 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (240756992 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08C3 t = (-1 : ℝ) * ((1000000000 : ℝ) + ((2643655680 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 7 + (25830808640 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 6 + (91509840800 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 5 + (164749545760 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 4 + (167775736960 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 3 + (98005769700 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 2 + (30612511190 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 1 + (3955610780 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08W3 t = (-1 : ℝ) * ((90000000 : ℝ) + ((98059648 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (935104896 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (2505393152 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (2902446720 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1535715648 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (301554432 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08L1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08L1 t = (-1 : ℝ) * ((400 : ℝ) + ((560 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (496 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08L1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08L2 t = (-1 : ℝ) * ((400 : ℝ) + ((752 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (432 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s08L3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s08L3 t = (-1 : ℝ) * ((300 : ℝ) + ((596 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (436 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s08L3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s08_cont : ContinuousOn s08v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s08n0 s08d0 (by unfold s08n0; fun_prop) (by unfold s08d0; fun_prop) s08d0_ne
  · exact cdiv s08n1 s08d0 (by unfold s08n1; fun_prop) (by unfold s08d0; fun_prop) s08d0_ne
  · exact cdiv s08n2 s08d0 (by unfold s08n2; fun_prop) (by unfold s08d0; fun_prop) s08d0_ne
  · exact cdiv s08n3 s08d1 (by unfold s08n3; fun_prop) (by unfold s08d1; fun_prop) s08d1_ne
  · exact cdiv s08n4 s08d1 (by unfold s08n4; fun_prop) (by unfold s08d1; fun_prop) s08d1_ne
  · exact cdiv s08n5 s08d1 (by unfold s08n5; fun_prop) (by unfold s08d1; fun_prop) s08d1_ne
  · exact cdiv s08n6 s08d2 (by unfold s08n6; fun_prop) (by unfold s08d2; fun_prop) s08d2_ne
  · exact cdiv s08n7 s08d2 (by unfold s08n7; fun_prop) (by unfold s08d2; fun_prop) s08d2_ne
  · exact cdiv s08n8 s08d2 (by unfold s08n8; fun_prop) (by unfold s08d2; fun_prop) s08d2_ne
  · exact cdiv s08n9 s08d3 (by unfold s08n9; fun_prop) (by unfold s08d3; fun_prop) s08d3_ne
  · exact cdiv s08n10 s08d3 (by unfold s08n10; fun_prop) (by unfold s08d3; fun_prop) s08d3_ne
  · exact cdiv s08n11 s08d3 (by unfold s08n11; fun_prop) (by unfold s08d3; fun_prop) s08d3_ne
  · exact cdiv s08n12 s08d4 (by unfold s08n12; fun_prop) (by unfold s08d4; fun_prop) s08d4_ne
  · exact cdiv s08n13 s08d4 (by unfold s08n13; fun_prop) (by unfold s08d4; fun_prop) s08d4_ne
  · exact cdiv s08n14 s08d4 (by unfold s08n14; fun_prop) (by unfold s08d4; fun_prop) s08d4_ne
set_option maxHeartbeats 2000000 in
lemma s08_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s08v t) ∈ valid := by
  have hd0 := s08d0_ne t h0 h1
  have hd1 := s08d1_ne t h0 h1
  have hd2 := s08d2_ne t h0 h1
  have hd3 := s08d3_ne t h0 h1
  have hd4 := s08d4_ne t h0 h1
  have e0 : s08v t 0 = s08n0 t / s08d0 t := rfl
  have e1 : s08v t 1 = s08n1 t / s08d0 t := rfl
  have e2 : s08v t 2 = s08n2 t / s08d0 t := rfl
  have e3 : s08v t 3 = s08n3 t / s08d1 t := rfl
  have e4 : s08v t 4 = s08n4 t / s08d1 t := rfl
  have e5 : s08v t 5 = s08n5 t / s08d1 t := rfl
  have e6 : s08v t 6 = s08n6 t / s08d2 t := rfl
  have e7 : s08v t 7 = s08n7 t / s08d2 t := rfl
  have e8 : s08v t 8 = s08n8 t / s08d2 t := rfl
  have e9 : s08v t 9 = s08n9 t / s08d3 t := rfl
  have e10 : s08v t 10 = s08n10 t / s08d3 t := rfl
  have e11 : s08v t 11 = s08n11 t / s08d3 t := rfl
  have e12 : s08v t 12 = s08n12 t / s08d4 t := rfl
  have e13 : s08v t 13 = s08n13 t / s08d4 t := rfl
  have e14 : s08v t 14 = s08n14 t / s08d4 t := rfl
  refine d2_valid _ ((-960) + 64 * t) ((-32) + (-224) * t) ((-1760) + (-64) * t) ((-11) + (-72) * t + 35 * t ^ 2) ((-1152) + 320 * t) (1856 + 448 * t) (3200 + 64 * t) ((-720) + 218 * t + (-5) * t ^ 2) ((-896) + 160 * t) (224 + 320 * t) ((-1792) + (-32) * t) (56 + 1 * t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s08d0, s08n0, s08n1, s08n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s08d2, s08n6, s08n7, s08n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s08d2, s08n6, s08n7, s08n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s08d1, s08n3, s08n4, s08n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s08d3, s08n9, s08n10, s08n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s08d0, s08n0, s08n1, s08n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s08d3, s08n9, s08n10, s08n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s08d3, s08n9, s08n10, s08n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s08d1, s08n3, s08n4, s08n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s08d4, s08n12, s08n13, s08n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s08d0, s08n0, s08n1, s08n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s08d2, s08n6, s08n7, s08n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s08d1, s08n3, s08n4, s08n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s08d4, s08n12, s08n13, s08n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s08d4, s08n12, s08n13, s08n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-960) + 64 * t) + (0 : ℝ) * ((-32) + (-224) * t) + (0 : ℝ) * ((-1760) + (-64) * t) = s08L1 t := by
      unfold s08L1
      ring
    rw [key]
    exact s08L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-1152) + 320 * t) + (0 : ℝ) * (1856 + 448 * t) + (0 : ℝ) * (3200 + 64 * t) = s08L2 t := by
      unfold s08L2
      ring
    rw [key]
    exact s08L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-896) + 160 * t) + (0 : ℝ) * (224 + 320 * t) + (0 : ℝ) * ((-1792) + (-32) * t) = s08L3 t := by
      unfold s08L3
      ring
    rw [key]
    exact s08L3_ne t h0 h1
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s08E1 t / (s08d0 t * s08d2 t)) ?_ (div_ne_zero (s08E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s08d0, s08d2, s08n0, s08n1, s08n2, s08n6, s08n7, s08n8, s08E1]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s08E2 t / (s08d0 t * s08d3 t)) ?_ (div_ne_zero (s08E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s08d0, s08d3, s08n0, s08n1, s08n2, s08n9, s08n10, s08n11, s08E2]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s08E3 t / (s08d0 t * s08d4 t)) ?_ (div_ne_zero (s08E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s08d0, s08d4, s08n0, s08n1, s08n2, s08n12, s08n13, s08n14, s08E3]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s08E4 t / (s08d1 t * s08d2 t)) ?_ (div_ne_zero (s08E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s08d1, s08d2, s08n3, s08n4, s08n5, s08n6, s08n7, s08n8, s08E4]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s08E5 t / (s08d1 t * s08d3 t)) ?_ (div_ne_zero (s08E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s08d1, s08d3, s08n3, s08n4, s08n5, s08n9, s08n10, s08n11, s08E5]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s08E6 t / (s08d1 t * s08d4 t)) ?_ (div_ne_zero (s08E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s08d1, s08d4, s08n3, s08n4, s08n5, s08n12, s08n13, s08n14, s08E6]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s08E7 t / (s08d2 t * s08d2 t)) ?_ (div_ne_zero (s08E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s08d2, s08n6, s08n7, s08n8, s08E7]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s08E8 t / (s08d3 t * s08d3 t)) ?_ (div_ne_zero (s08E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s08d3, s08n9, s08n10, s08n11, s08E8]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s08E9 t / (s08d4 t * s08d4 t)) ?_ (div_ne_zero (s08E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s08d4, s08n12, s08n13, s08n14, s08E9]
    ring
  · refine ⟨1, 2, 4, 7, (1), (0), (1), ?_, ?_⟩
    · have key : crs ![(s08n6 t / s08d2 t), (s08n7 t / s08d2 t), (s08n8 t / s08d2 t)] ![-(s08n6 t / s08d2 t), (s08n7 t / s08d2 t), -(s08n8 t / s08d2 t)] ![(s08n9 t / s08d3 t), (s08n10 t / s08d3 t), (s08n11 t / s08d3 t)] (1) (0) (1) = s08C1 t / (s08d2 t * s08d3 t) := by
        simp [crs]
        field_simp
        simp only [s08d2, s08d3, s08n6, s08n7, s08n8, s08n9, s08n10, s08n11, s08C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s08C1_ne t h0 h1) (mul_ne_zero (hd2) hd3))
    · have key : ((-960) + 64 * t) * -(s08n3 t / s08d1 t) + ((-32) + (-224) * t) * -(s08n4 t / s08d1 t) + ((-1760) + (-64) * t) * (s08n5 t / s08d1 t) - ((-11) + (-72) * t + 35 * t ^ 2) = s08W1 t / s08d1 t := by
        field_simp
        simp only [s08d1, s08n3, s08n4, s08n5, s08W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s08W1_ne t h0 h1) hd1)
  · refine ⟨1, 2, 4, 14, (0), (1), (1), ?_, ?_⟩
    · have key : crs ![(s08n9 t / s08d3 t), (s08n10 t / s08d3 t), (s08n11 t / s08d3 t)] ![(s08n9 t / s08d3 t), -(s08n10 t / s08d3 t), -(s08n11 t / s08d3 t)] ![(s08n12 t / s08d4 t), (s08n13 t / s08d4 t), (s08n14 t / s08d4 t)] (0) (1) (1) = s08C2 t / (s08d3 t * s08d4 t) := by
        simp [crs]
        field_simp
        simp only [s08d3, s08d4, s08n9, s08n10, s08n11, s08n12, s08n13, s08n14, s08C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s08C2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : ((-1152) + 320 * t) * -(s08n9 t / s08d3 t) + (1856 + 448 * t) * (s08n10 t / s08d3 t) + (3200 + 64 * t) * -(s08n11 t / s08d3 t) - ((-720) + 218 * t + (-5) * t ^ 2) = s08W2 t / s08d3 t := by
        field_simp
        simp only [s08d3, s08n9, s08n10, s08n11, s08W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s08W2_ne t h0 h1) hd3)
  · refine ⟨2, 3, 4, 2, (0), (0), (1), ?_, ?_⟩
    · have key : crs ![-(s08n3 t / s08d1 t), (s08n4 t / s08d1 t), -(s08n5 t / s08d1 t)] ![-(s08n12 t / s08d4 t), -(s08n13 t / s08d4 t), (s08n14 t / s08d4 t)] ![(s08n12 t / s08d4 t), (s08n13 t / s08d4 t), (s08n14 t / s08d4 t)] (0) (0) (1) = s08C3 t / (s08d1 t * s08d4 t) := by
        simp [crs]
        field_simp
        simp only [s08d1, s08d4, s08n3, s08n4, s08n5, s08n12, s08n13, s08n14, s08C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s08C3_ne t h0 h1) (mul_ne_zero (hd1) hd4))
    · have key : ((-896) + 160 * t) * (s08n3 t / s08d1 t) + (224 + 320 * t) * -(s08n4 t / s08d1 t) + ((-1792) + (-32) * t) * -(s08n5 t / s08d1 t) - (56 + 1 * t) = s08W3 t / s08d1 t := by
        field_simp
        simp only [s08d1, s08n3, s08n4, s08n5, s08W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s08W3_ne t h0 h1) hd1)
lemma s08_joined : JoinedIn valid (Kv (s08v 0)) (Kv (s08v 1)) :=
  piece s08v s08_cont (fun t ht => s08_valid t ht.1 ht.2)
lemma s08_e0 : s08v 0 = ![6357 / 18208, 2063 / 13656, -10211 / 54624, 3281 / 2016, 467 / 504, -1811 / 2016, -33 / 128, 11 / 32, 9 / 64, 5 / 8, 2945 / 4944, -17081 / 49440, -155 / 1568, -155 / 392, -1 / 32] := by
  unfold s08v
  norm_num [s08n0, s08n1, s08n2, s08n3, s08n4, s08n5, s08n6, s08n7, s08n8, s08n9, s08n10, s08n11, s08n12, s08n13, s08n14, s08d0, s08d1, s08d2, s08d3, s08d4]
lemma s08_e1 : s08v 1 = ![79341 / 266432, 19101 / 266432, -8661 / 66608, 62145 / 43456, 35883 / 43456, -8605 / 10864, -9 / 32, 3 / 16, 21 / 152, 39 / 64, 4233 / 8768, -747 / 2192, -6885 / 38848, -9315 / 38848, -1 / 32] := by
  unfold s08v
  norm_num [s08n0, s08n1, s08n2, s08n3, s08n4, s08n5, s08n6, s08n7, s08n8, s08n9, s08n10, s08n11, s08n12, s08n13, s08n14, s08d0, s08d1, s08d2, s08d3, s08d4]
lemma s08_J : JoinedIn valid (Kv ![6357 / 18208, 2063 / 13656, -10211 / 54624, 3281 / 2016, 467 / 504, -1811 / 2016, -33 / 128, 11 / 32, 9 / 64, 5 / 8, 2945 / 4944, -17081 / 49440, -155 / 1568, -155 / 392, -1 / 32]) (Kv ![79341 / 266432, 19101 / 266432, -8661 / 66608, 62145 / 43456, 35883 / 43456, -8605 / 10864, -9 / 32, 3 / 16, 21 / 152, 39 / 64, 4233 / 8768, -747 / 2192, -6885 / 38848, -9315 / 38848, -1 / 32]) := by
  have h := s08_joined
  rw [s08_e0, s08_e1] at h
  exact h

noncomputable def s09d0 (t : ℝ) : ℝ := 3996480 + 2877248 * t + (-2586752) * t ^ 2 + 106944 * t ^ 3
noncomputable def s09d1 (t : ℝ) : ℝ := 130368 + (-120896) * t + 41088 * t ^ 2 + (-5440) * t ^ 3
noncomputable def s09d2 (t : ℝ) : ℝ := 18240 + (-9728) * t + 1088 * t ^ 2
noncomputable def s09d3 (t : ℝ) : ℝ := 105216 + (-57152) * t + 2176 * t ^ 2
noncomputable def s09d4 (t : ℝ) : ℝ := 38848 + (-23680) * t + 3648 * t ^ 2
noncomputable def s09n0 (t : ℝ) : ℝ := 1190115 + 1076121 * t + (-956275) * t ^ 2 + (-92131) * t ^ 3 + 5630 * t ^ 4
noncomputable def s09n1 (t : ℝ) : ℝ := 286515 + 185106 * t + (-524596) * t ^ 2 + 196349 * t ^ 3 + (-7924) * t ^ 4
noncomputable def s09n2 (t : ℝ) : ℝ := (-519660) + (-117167) * t + 610111 * t ^ 2 + (-254333) * t ^ 3 + 23289 * t ^ 4
noncomputable def s09n3 (t : ℝ) : ℝ := 186435 + 39105 * t + (-246993) * t ^ 2 + 93795 * t ^ 3 + (-2142) * t ^ 4
noncomputable def s09n4 (t : ℝ) : ℝ := 107649 + (-22716) * t + (-65688) * t ^ 2 + 21801 * t ^ 3 + 264 * t ^ 4
noncomputable def s09n5 (t : ℝ) : ℝ := (-103260) + (-14707) * t + 135883 * t ^ 2 + (-67403) * t ^ 3 + 9347 * t ^ 4
noncomputable def s09n6 (t : ℝ) : ℝ := (-5130) + (-6603) * t + 7705 * t ^ 2 + (-262) * t ^ 3
noncomputable def s09n7 (t : ℝ) : ℝ := 3420 + (-4104) * t + 1420 * t ^ 2 + (-136) * t ^ 3
noncomputable def s09n8 (t : ℝ) : ℝ := 2520 + 2162 * t + (-5215) * t ^ 2 + 1703 * t ^ 3
noncomputable def s09n9 (t : ℝ) : ℝ := 64116 + (-41403) * t + 4898 * t ^ 2 + (-136) * t ^ 3
noncomputable def s09n10 (t : ℝ) : ℝ := 50796 + (-43761) * t + 13266 * t ^ 2 + (-456) * t ^ 3
noncomputable def s09n11 (t : ℝ) : ℝ := (-35856) + 24504 * t + (-4113) * t ^ 2 + (-1140) * t ^ 3
noncomputable def s09n12 (t : ℝ) : ℝ := (-6885) + (-1890) * t + 3878 * t ^ 2 + (-416) * t ^ 3
noncomputable def s09n13 (t : ℝ) : ℝ := (-9315) + 10665 * t + (-3568) * t ^ 2 + 286 * t ^ 3
noncomputable def s09n14 (t : ℝ) : ℝ := (-1214) + 1347 * t + (-484) * t ^ 2 + 57 * t ^ 3
noncomputable def s09v (t : ℝ) : Fin 15 → ℝ := ![s09n0 t / s09d0 t, s09n1 t / s09d0 t, s09n2 t / s09d0 t, s09n3 t / s09d1 t, s09n4 t / s09d1 t, s09n5 t / s09d1 t, s09n6 t / s09d2 t, s09n7 t / s09d2 t, s09n8 t / s09d2 t, s09n9 t / s09d3 t, s09n10 t / s09d3 t, s09n11 t / s09d3 t, s09n12 t / s09d4 t, s09n13 t / s09d4 t, s09n14 t / s09d4 t]
noncomputable def s09E1 (t : ℝ) : ℝ := 103969008000 + 111373024320 * t + (-136203610368) * t ^ 2 + (-60541881216) * t ^ 3 + 57757191872 * t ^ 4 + (-7773161344) * t ^ 5 + 225076736 * t ^ 6
noncomputable def s09E2 (t : ℝ) : ℝ := (-392499648000) + 35426179200 * t + 322073065280 * t ^ 2 + (-205865685440) * t ^ 3 + 40043052480 * t ^ 4 + 1277475200 * t ^ 5 + (-114273920) * t ^ 6
noncomputable def s09E3 (t : ℝ) : ℝ := 195856450560 + 66558278784 * t + (-236560643328) * t ^ 2 + 77118571776 * t ^ 3 + 2620653504 * t ^ 4 + (-1895151168) * t ^ 5 + 70561152 * t ^ 6
noncomputable def s09E4 (t : ℝ) : ℝ := 5804380800 + (-2567497920) * t + (-6444114880) * t ^ 2 + 5975327360 * t ^ 3 + (-1754009280) * t ^ 4 + 170589760 * t ^ 5 + (-2263040) * t ^ 6
noncomputable def s09E5 (t : ℝ) : ℝ := 28704669696 + 16391946240 * t + (-92075316224) * t ^ 2 + 69899979008 * t ^ 3 + (-18428475840) * t ^ 4 + 1373904256 * t ^ 5 + (-24939136) * t ^ 6
noncomputable def s09E6 (t : ℝ) : ℝ := 20450132352 + (-9159439104) * t + (-25559016704) * t ^ 2 + 26158872256 * t ^ 3 + (-9271255296) * t ^ 4 + 1324399424 * t ^ 5 + (-53941888) * t ^ 6
noncomputable def s09E7 (t : ℝ) : ℝ := (-466214400) + (-311976960) * t + 1023590528 * t ^ 2 + (-515961728) * t ^ 3 + 88208512 * t ^ 4 + (-4845952) * t ^ 5
noncomputable def s09E8 (t : ℝ) : ℝ := 18234353664 + (-24269810688) * t + 11837169792 * t ^ 2 + (-2139643008) * t ^ 3 + (-2550528) * t ^ 4 + 2976768 * t ^ 5
noncomputable def s09E9 (t : ℝ) : ℝ := (-1258675200) + 1449014400 * t + (-509693440) * t ^ 2 + 39240320 * t ^ 3 + 8418560 * t ^ 4 + (-948480) * t ^ 5
noncomputable def s09C1 (t : ℝ) : ℝ := 475340400 + 240259140 * t + (-1064097210) * t ^ 2 + 733483580 * t ^ 3 + (-229054770) * t ^ 4 + 27210580 * t ^ 5 + (-723120) * t ^ 6
noncomputable def s09W1 (t : ℝ) : ℝ := 97301952 + 13725360 * t + (-135190800) * t ^ 2 + 73063056 * t ^ 3 + (-12761232) * t ^ 4 + 538464 * t ^ 5
noncomputable def s09C2 (t : ℝ) : ℝ := (-5295823632) + 6766098012 * t + (-3075387804) * t ^ 2 + 421980498 * t ^ 3 + 52226514 * t ^ 4 + (-6295104) * t ^ 5 + (-257184) * t ^ 6
noncomputable def s09W2 (t : ℝ) : ℝ := 806274432 + (-137755008) * t + (-763262976) * t ^ 2 + 435799296 * t ^ 3 + (-72435456) * t ^ 4 + 2088192 * t ^ 5
noncomputable def s09C3 (t : ℝ) : ℝ := 6433599960 + (-2625853140) * t + (-8556792408) * t ^ 2 + 7941472200 * t ^ 3 + (-2087970298) * t ^ 4 + (-28357952) * t ^ 5 + 74394580 * t ^ 6 + (-6261112) * t ^ 7
noncomputable def s09W3 (t : ℝ) : ℝ := (-783108864) + (-23659776) * t + 971666688 * t ^ 2 + (-536808576) * t ^ 3 + 93146496 * t ^ 4 + (-3556608) * t ^ 5
noncomputable def s09L1 (t : ℝ) : ℝ := (-224) + 104 * t
noncomputable def s09L2 (t : ℝ) : ℝ := (-832) + 448 * t
noncomputable def s09L3 (t : ℝ) : ℝ := (-1472) + 704 * t
lemma s09d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09d0 t = (1 : ℝ) * ((1000000 : ℝ) + ((2996480 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (11866688 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (12157184 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (3393920 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09d1 t = (1 : ℝ) * ((20000 : ℝ) + ((110368 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (210208 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (130400 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (25120 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09d2 t = (1 : ℝ) * ((4000 : ℝ) + ((14240 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (18752 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (5600 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09d3 t = (1 : ℝ) * ((20000 : ℝ) + ((85216 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (113280 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (30240 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09d4 t = (1 : ℝ) * ((9000 : ℝ) + ((29848 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (36016 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (9816 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09E1 t = (1 : ℝ) * ((30000000000 : ℝ) + ((73969008000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (555187072320 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1530196631232 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1987754080512 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1282175249216 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (381980306880 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (38805648000 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09E2 t = (-1 : ℝ) * ((90000000000 : ℝ) + ((302499648000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (1779571708800 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (4038290758720 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (4613304592320 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (2828348540160 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (885808207040 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (109659835200 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09E3 t = (1 : ℝ) * ((50000000000 : ℝ) + ((145856450560 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (941696982144 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (2284077508992 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (2713587797504 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1668042055104 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (496389395136 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (53768721280 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09E4 t = (1 : ℝ) * ((500000000 : ℝ) + ((5304380800 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (29258786880 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (60284107520 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (60611504640 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (31398016320 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (7800888960 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (682412800 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09E5 t = (1 : ℝ) * ((2000000000 : ℝ) + ((26704669696 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (176619964416 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (390454460416 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (399611570432 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (203309071680 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (48103374080 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (3841768000 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09E6 t = (1 : ℝ) * ((1000000000 : ℝ) + ((19450132352 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (107541355008 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (220395773056 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (221331061440 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (116008855488 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (29926037376 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (2889751040 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09E7 t = (-1 : ℝ) * ((90000000 : ℝ) + ((376214400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (2193048960 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (3986461312 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (3079195904 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1001923200 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (97200000 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09E8 t = (1 : ℝ) * ((1000000000 : ℝ) + ((17234353664 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (61901957632 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (87101463680 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (60096538880 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (20322198400 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (2662496000 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09E9 t = (-1 : ℝ) * ((100000000 : ℝ) + ((1158675200 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (4344361600 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (6300387840 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (4382505600 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1439499520 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (172643840 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09C1 t = (1 : ℝ) * ((90000000 : ℝ) + ((385340400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (2552301540 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (5917304490 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (6586494140 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (3769510110 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1026501040 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (92418600 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09W1 t = (1 : ℝ) * ((10000000 : ℝ) + ((87301952 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (450235120 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (792730160 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (622862336 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (219203680 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (26676800 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09C2 t = (-1 : ℝ) * ((500000000 : ℝ) + ((4795823632 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (22008843780 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (41182252224 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (40135063238 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (21410533176 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (5881903530 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (637458700 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09W2 t = (1 : ℝ) * ((100000000 : ℝ) + ((706274432 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (3393617152 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (5748461312 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (4382224640 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1489726336 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (170708480 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09C3 t = (1 : ℝ) * ((500000000 : ℝ) + ((5933599960 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 7 + (38909346580 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 6 + (100293687912 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 5 + (133445711660 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 4 + (99268930222 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 3 + (41006442334 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 2 + (8515775422 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 1 + (644231830 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09W3 t = (-1 : ℝ) * ((100000000 : ℝ) + ((683108864 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (3439204096 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (5954061056 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (4594855808 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1575654016 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (182320640 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09L1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09L1 t = (-1 : ℝ) * ((60 : ℝ) + ((164 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (60 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09L1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09L2 t = (-1 : ℝ) * ((100 : ℝ) + ((732 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (284 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s09L3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s09L3 t = (-1 : ℝ) * ((300 : ℝ) + ((1172 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (468 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s09L3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s09_cont : ContinuousOn s09v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s09n0 s09d0 (by unfold s09n0; fun_prop) (by unfold s09d0; fun_prop) s09d0_ne
  · exact cdiv s09n1 s09d0 (by unfold s09n1; fun_prop) (by unfold s09d0; fun_prop) s09d0_ne
  · exact cdiv s09n2 s09d0 (by unfold s09n2; fun_prop) (by unfold s09d0; fun_prop) s09d0_ne
  · exact cdiv s09n3 s09d1 (by unfold s09n3; fun_prop) (by unfold s09d1; fun_prop) s09d1_ne
  · exact cdiv s09n4 s09d1 (by unfold s09n4; fun_prop) (by unfold s09d1; fun_prop) s09d1_ne
  · exact cdiv s09n5 s09d1 (by unfold s09n5; fun_prop) (by unfold s09d1; fun_prop) s09d1_ne
  · exact cdiv s09n6 s09d2 (by unfold s09n6; fun_prop) (by unfold s09d2; fun_prop) s09d2_ne
  · exact cdiv s09n7 s09d2 (by unfold s09n7; fun_prop) (by unfold s09d2; fun_prop) s09d2_ne
  · exact cdiv s09n8 s09d2 (by unfold s09n8; fun_prop) (by unfold s09d2; fun_prop) s09d2_ne
  · exact cdiv s09n9 s09d3 (by unfold s09n9; fun_prop) (by unfold s09d3; fun_prop) s09d3_ne
  · exact cdiv s09n10 s09d3 (by unfold s09n10; fun_prop) (by unfold s09d3; fun_prop) s09d3_ne
  · exact cdiv s09n11 s09d3 (by unfold s09n11; fun_prop) (by unfold s09d3; fun_prop) s09d3_ne
  · exact cdiv s09n12 s09d4 (by unfold s09n12; fun_prop) (by unfold s09d4; fun_prop) s09d4_ne
  · exact cdiv s09n13 s09d4 (by unfold s09n13; fun_prop) (by unfold s09d4; fun_prop) s09d4_ne
  · exact cdiv s09n14 s09d4 (by unfold s09n14; fun_prop) (by unfold s09d4; fun_prop) s09d4_ne
set_option maxHeartbeats 2000000 in
lemma s09_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s09v t) ∈ valid := by
  have hd0 := s09d0_ne t h0 h1
  have hd1 := s09d1_ne t h0 h1
  have hd2 := s09d2_ne t h0 h1
  have hd3 := s09d3_ne t h0 h1
  have hd4 := s09d4_ne t h0 h1
  have e0 : s09v t 0 = s09n0 t / s09d0 t := rfl
  have e1 : s09v t 1 = s09n1 t / s09d0 t := rfl
  have e2 : s09v t 2 = s09n2 t / s09d0 t := rfl
  have e3 : s09v t 3 = s09n3 t / s09d1 t := rfl
  have e4 : s09v t 4 = s09n4 t / s09d1 t := rfl
  have e5 : s09v t 5 = s09n5 t / s09d1 t := rfl
  have e6 : s09v t 6 = s09n6 t / s09d2 t := rfl
  have e7 : s09v t 7 = s09n7 t / s09d2 t := rfl
  have e8 : s09v t 8 = s09n8 t / s09d2 t := rfl
  have e9 : s09v t 9 = s09n9 t / s09d3 t := rfl
  have e10 : s09v t 10 = s09n10 t / s09d3 t := rfl
  have e11 : s09v t 11 = s09n11 t / s09d3 t := rfl
  have e12 : s09v t 12 = s09n12 t / s09d4 t := rfl
  have e13 : s09v t 13 = s09n13 t / s09d4 t := rfl
  have e14 : s09v t 14 = s09n14 t / s09d4 t := rfl
  refine d2_valid _ ((-224) + 104 * t) ((-64) + (-176) * t) ((-456) + 16 * t) ((-12) + (-25) * t + 22 * t ^ 2) ((-832) + 448 * t) (2304 + 320 * t) (3264 + (-128) * t) ((-507) + 325 * t + (-28) * t ^ 2) ((-1472) + 704 * t) (1088 + 1024 * t) ((-3648) + 192 * t) (114 + (-63) * t + 3 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s09d0, s09n0, s09n1, s09n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s09d2, s09n6, s09n7, s09n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s09d2, s09n6, s09n7, s09n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s09d1, s09n3, s09n4, s09n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s09d3, s09n9, s09n10, s09n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s09d0, s09n0, s09n1, s09n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s09d3, s09n9, s09n10, s09n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s09d3, s09n9, s09n10, s09n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s09d1, s09n3, s09n4, s09n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s09d4, s09n12, s09n13, s09n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s09d0, s09n0, s09n1, s09n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s09d2, s09n6, s09n7, s09n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s09d1, s09n3, s09n4, s09n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s09d4, s09n12, s09n13, s09n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s09d4, s09n12, s09n13, s09n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-224) + 104 * t) + (0 : ℝ) * ((-64) + (-176) * t) + (0 : ℝ) * ((-456) + 16 * t) = s09L1 t := by
      unfold s09L1
      ring
    rw [key]
    exact s09L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-832) + 448 * t) + (0 : ℝ) * (2304 + 320 * t) + (0 : ℝ) * (3264 + (-128) * t) = s09L2 t := by
      unfold s09L2
      ring
    rw [key]
    exact s09L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * ((-1472) + 704 * t) + (0 : ℝ) * (1088 + 1024 * t) + (0 : ℝ) * ((-3648) + 192 * t) = s09L3 t := by
      unfold s09L3
      ring
    rw [key]
    exact s09L3_ne t h0 h1
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s09E1 t / (s09d0 t * s09d2 t)) ?_ (div_ne_zero (s09E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s09d0, s09d2, s09n0, s09n1, s09n2, s09n6, s09n7, s09n8, s09E1]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s09E2 t / (s09d0 t * s09d3 t)) ?_ (div_ne_zero (s09E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s09d0, s09d3, s09n0, s09n1, s09n2, s09n9, s09n10, s09n11, s09E2]
    ring
  · refine ⟨(2), (1), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s09E3 t / (s09d0 t * s09d4 t)) ?_ (div_ne_zero (s09E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s09d0, s09d4, s09n0, s09n1, s09n2, s09n12, s09n13, s09n14, s09E3]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s09E4 t / (s09d1 t * s09d2 t)) ?_ (div_ne_zero (s09E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s09d1, s09d2, s09n3, s09n4, s09n5, s09n6, s09n7, s09n8, s09E4]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s09E5 t / (s09d1 t * s09d3 t)) ?_ (div_ne_zero (s09E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s09d1, s09d3, s09n3, s09n4, s09n5, s09n9, s09n10, s09n11, s09E5]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s09E6 t / (s09d1 t * s09d4 t)) ?_ (div_ne_zero (s09E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s09d1, s09d4, s09n3, s09n4, s09n5, s09n12, s09n13, s09n14, s09E6]
    ring
  · refine ⟨(2), (0), (-1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s09E7 t / (s09d2 t * s09d2 t)) ?_ (div_ne_zero (s09E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s09d2, s09n6, s09n7, s09n8, s09E7]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s09E8 t / (s09d3 t * s09d3 t)) ?_ (div_ne_zero (s09E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s09d3, s09n9, s09n10, s09n11, s09E8]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s09E9 t / (s09d4 t * s09d4 t)) ?_ (div_ne_zero (s09E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s09d4, s09n12, s09n13, s09n14, s09E9]
    ring
  · refine ⟨1, 2, 4, 7, (1), (0), (1), ?_, ?_⟩
    · have key : crs ![(s09n6 t / s09d2 t), (s09n7 t / s09d2 t), (s09n8 t / s09d2 t)] ![-(s09n6 t / s09d2 t), (s09n7 t / s09d2 t), -(s09n8 t / s09d2 t)] ![(s09n9 t / s09d3 t), (s09n10 t / s09d3 t), (s09n11 t / s09d3 t)] (1) (0) (1) = s09C1 t / (s09d2 t * s09d3 t) := by
        simp [crs]
        field_simp
        simp only [s09d2, s09d3, s09n6, s09n7, s09n8, s09n9, s09n10, s09n11, s09C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s09C1_ne t h0 h1) (mul_ne_zero (hd2) hd3))
    · have key : ((-224) + 104 * t) * -(s09n3 t / s09d1 t) + ((-64) + (-176) * t) * -(s09n4 t / s09d1 t) + ((-456) + 16 * t) * (s09n5 t / s09d1 t) - ((-12) + (-25) * t + 22 * t ^ 2) = s09W1 t / s09d1 t := by
        field_simp
        simp only [s09d1, s09n3, s09n4, s09n5, s09W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s09W1_ne t h0 h1) hd1)
  · refine ⟨1, 2, 4, 4, (0), (1), (1), ?_, ?_⟩
    · have key : crs ![(s09n9 t / s09d3 t), (s09n10 t / s09d3 t), (s09n11 t / s09d3 t)] ![(s09n9 t / s09d3 t), -(s09n10 t / s09d3 t), -(s09n11 t / s09d3 t)] ![(s09n12 t / s09d4 t), (s09n13 t / s09d4 t), (s09n14 t / s09d4 t)] (0) (1) (1) = s09C2 t / (s09d3 t * s09d4 t) := by
        simp [crs]
        field_simp
        simp only [s09d3, s09d4, s09n9, s09n10, s09n11, s09n12, s09n13, s09n14, s09C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s09C2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : ((-832) + 448 * t) * -(s09n3 t / s09d1 t) + (2304 + 320 * t) * (s09n4 t / s09d1 t) + (3264 + (-128) * t) * -(s09n5 t / s09d1 t) - ((-507) + 325 * t + (-28) * t ^ 2) = s09W2 t / s09d1 t := by
        field_simp
        simp only [s09d1, s09n3, s09n4, s09n5, s09W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s09W2_ne t h0 h1) hd1)
  · refine ⟨2, 3, 4, 2, (0), (1), (-1), ?_, ?_⟩
    · have key : crs ![-(s09n3 t / s09d1 t), (s09n4 t / s09d1 t), -(s09n5 t / s09d1 t)] ![-(s09n12 t / s09d4 t), -(s09n13 t / s09d4 t), (s09n14 t / s09d4 t)] ![(s09n12 t / s09d4 t), (s09n13 t / s09d4 t), (s09n14 t / s09d4 t)] (0) (1) (-1) = s09C3 t / (s09d1 t * s09d4 t) := by
        simp [crs]
        field_simp
        simp only [s09d1, s09d4, s09n3, s09n4, s09n5, s09n12, s09n13, s09n14, s09C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s09C3_ne t h0 h1) (mul_ne_zero (hd1) hd4))
    · have key : ((-1472) + 704 * t) * (s09n3 t / s09d1 t) + (1088 + 1024 * t) * -(s09n4 t / s09d1 t) + ((-3648) + 192 * t) * -(s09n5 t / s09d1 t) - (114 + (-63) * t + 3 * t ^ 2) = s09W3 t / s09d1 t := by
        field_simp
        simp only [s09d1, s09n3, s09n4, s09n5, s09W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s09W3_ne t h0 h1) hd1)
lemma s09_joined : JoinedIn valid (Kv (s09v 0)) (Kv (s09v 1)) :=
  piece s09v s09_cont (fun t ht => s09_valid t ht.1 ht.2)
lemma s09_e0 : s09v 0 = ![79341 / 266432, 19101 / 266432, -8661 / 66608, 62145 / 43456, 35883 / 43456, -8605 / 10864, -9 / 32, 3 / 16, 21 / 152, 39 / 64, 4233 / 8768, -747 / 2192, -6885 / 38848, -9315 / 38848, -1 / 32] := by
  unfold s09v
  norm_num [s09n0, s09n1, s09n2, s09n3, s09n4, s09n5, s09n6, s09n7, s09n8, s09n9, s09n10, s09n11, s09n12, s09n13, s09n14, s09d0, s09d1, s09d2, s09d3, s09d4]
lemma s09_e1 : s09v 1 = ![20391 / 73232, 4515 / 146464, -537 / 9154, 585 / 376, 1377 / 1504, -669 / 752, -143 / 320, 1 / 16, 39 / 320, 35 / 64, 3969 / 10048, -3321 / 10048, -253 / 896, -23 / 224, -1 / 64] := by
  unfold s09v
  norm_num [s09n0, s09n1, s09n2, s09n3, s09n4, s09n5, s09n6, s09n7, s09n8, s09n9, s09n10, s09n11, s09n12, s09n13, s09n14, s09d0, s09d1, s09d2, s09d3, s09d4]
lemma s09_J : JoinedIn valid (Kv ![79341 / 266432, 19101 / 266432, -8661 / 66608, 62145 / 43456, 35883 / 43456, -8605 / 10864, -9 / 32, 3 / 16, 21 / 152, 39 / 64, 4233 / 8768, -747 / 2192, -6885 / 38848, -9315 / 38848, -1 / 32]) (Kv ![20391 / 73232, 4515 / 146464, -537 / 9154, 585 / 376, 1377 / 1504, -669 / 752, -143 / 320, 1 / 16, 39 / 320, 35 / 64, 3969 / 10048, -3321 / 10048, -253 / 896, -23 / 224, -1 / 64]) := by
  have h := s09_joined
  rw [s09_e0, s09_e1] at h
  exact h

noncomputable def s10Cd0 (t : ℝ) : ℝ := 2196960 + 1379328 * t + (-418176) * t ^ 2
noncomputable def s10Cd1 (t : ℝ) : ℝ := 22560 + (-1344) * t
noncomputable def s10Cd2 (t : ℝ) : ℝ := 960 + (-192) * t
noncomputable def s10Cd3 (t : ℝ) : ℝ := 50240 + (-1792) * t
noncomputable def s10Cd4 (t : ℝ) : ℝ := 18816 + (-2304) * t
noncomputable def s10Cn0 (t : ℝ) : ℝ := 611730 + 366843 * t + (-117490) * t ^ 2 + 968 * t ^ 3
noncomputable def s10Cn1 (t : ℝ) : ℝ := 67725 + (-98637) * t + (-85242) * t ^ 2 + 23232 * t ^ 3
noncomputable def s10Cn2 (t : ℝ) : ℝ := (-128880) + 178275 * t + 182928 * t ^ 2 + (-47916) * t ^ 3
noncomputable def s10Cn3 (t : ℝ) : ℝ := 35100 + 37569 * t + (-476) * t ^ 2
noncomputable def s10Cn4 (t : ℝ) : ℝ := 20655 + 14511 * t + 1488 * t ^ 2
noncomputable def s10Cn5 (t : ℝ) : ℝ := (-20070) + (-19095) * t + 2826 * t ^ 2
noncomputable def s10Cn6 (t : ℝ) : ℝ := (-429) + (-515) * t + 244 * t ^ 2
noncomputable def s10Cn7 (t : ℝ) : ℝ := 60 + (-132) * t + 24 * t ^ 2
noncomputable def s10Cn8 (t : ℝ) : ℝ := 117 + (-51) * t + (-366) * t ^ 2
noncomputable def s10Cn9 (t : ℝ) : ℝ := 27475 + (-7260) * t + 224 * t ^ 2
noncomputable def s10Cn10 (t : ℝ) : ℝ := 19845 + (-15392) * t + 1984 * t ^ 2
noncomputable def s10Cn11 (t : ℝ) : ℝ := (-16605) + 6118 * t + 2480 * t ^ 2
noncomputable def s10Cn12 (t : ℝ) : ℝ := (-5313) + (-2866) * t + 1040 * t ^ 2
noncomputable def s10Cn13 (t : ℝ) : ℝ := (-1932) + 4344 * t + (-960) * t ^ 2
noncomputable def s10Cn14 (t : ℝ) : ℝ := (-294) + 624 * t + (-72) * t ^ 2
noncomputable def s10Cv (t : ℝ) : Fin 15 → ℝ := ![s10Cn0 t / s10Cd0 t, s10Cn1 t / s10Cd0 t, s10Cn2 t / s10Cd0 t, s10Cn3 t / s10Cd1 t, s10Cn4 t / s10Cd1 t, s10Cn5 t / s10Cd1 t, s10Cn6 t / s10Cd2 t, s10Cn7 t / s10Cd2 t, s10Cn8 t / s10Cd2 t, s10Cn9 t / s10Cd3 t, s10Cn10 t / s10Cd3 t, s10Cn11 t / s10Cd3 t, s10Cn12 t / s10Cd4 t, s10Cn13 t / s10Cd4 t, s10Cn14 t / s10Cd4 t]
noncomputable def s10CE1 (t : ℝ) : ℝ := 1529756640 + 1957883232 * t + (-188326080) * t ^ 2 + (-528429312) * t ^ 3 + 101849088 * t ^ 4
noncomputable def s10CE2 (t : ℝ) : ℝ := (-99829917600) + (-21897406080) * t + 47476025728 * t ^ 2 + (-7341535744) * t ^ 3 + (-242975744) * t ^ 4
noncomputable def s10CE3 (t : ℝ) : ℝ := 23182760160 + 19117948992 * t + (-3609351552) * t ^ 2 + (-2344082688) * t ^ 3 + 432672768 * t ^ 4
noncomputable def s10CE4 (t : ℝ) : ℝ := 59120640 + 47094144 * t + (-1740672) * t ^ 2 + (-439296) * t ^ 3
noncomputable def s10CE5 (t : ℝ) : ℝ := 2367300000 + 4174920000 * t + (-251211520) * t ^ 2 + 2885120 * t ^ 3
noncomputable def s10CE6 (t : ℝ) : ℝ := 1509631200 + 1308168960 * t + (-250466688) * t ^ 2 + 6770688 * t ^ 3
noncomputable def s10CE7 (t : ℝ) : ℝ := (-823680) + (-824064) * t + 666240 * t ^ 2 + (-93696) * t ^ 3
noncomputable def s10CE8 (t : ℝ) : ℝ := 3662496000 + (-2291961600) * t + 27253760 * t ^ 2 + 1777664 * t ^ 3
noncomputable def s10CE9 (t : ℝ) : ℝ := (-472582656) + 5634048 * t + 48543744 * t ^ 2 + (-5160960) * t ^ 3
noncomputable def s10CC1 (t : ℝ) : ℝ := 25518870 + 66609084 * t + 46764054 * t ^ 2 + 8083896 * t ^ 3 + 386496 * t ^ 4
noncomputable def s10CW1 (t : ℝ) : ℝ := 18338400 + 9709200 * t + (-10003488) * t ^ 2 + 990336 * t ^ 3
noncomputable def s10CC2 (t : ℝ) : ℝ := (-62239349592000) + (-30872668680000) * t + 30991631610240 * t ^ 2 + (-3506505203712) * t ^ 3 + (-2851752960) * t ^ 4 + 2015526912 * t ^ 5
noncomputable def s10CW2 (t : ℝ) : ℝ := 67677120 + 38765760 * t + (-15844224) * t ^ 2 + 1317888 * t ^ 3
noncomputable def s10CC3 (t : ℝ) : ℝ := 572115915 + 425056926 * t + (-171591072) * t ^ 2 + 448896 * t ^ 3 + 1781760 * t ^ 4
noncomputable def s10CW3 (t : ℝ) : ℝ := (-70580160) + (-39956544) * t + 30782592 * t ^ 2 + (-3207168) * t ^ 3
noncomputable def s10CL1 (t : ℝ) : ℝ := (-240) + (-256) * t
noncomputable def s10CL2 (t : ℝ) : ℝ := 1312 + 320 * t
noncomputable def s10CL3 (t : ℝ) : ℝ := 1056 + 832 * t
lemma s10Cd0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10Cd0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10Cd0 t = (1 : ℝ) * ((1000000 : ℝ) + ((1196960 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (3773248 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (2158112 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10Cd0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10Cd1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10Cd1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10Cd1 t = (1 : ℝ) * ((10000 : ℝ) + ((12560 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (11216 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10Cd1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10Cd2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10Cd2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10Cd2 t = (1 : ℝ) * ((300 : ℝ) + ((660 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (468 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10Cd2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10Cd3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10Cd3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10Cd3 t = (1 : ℝ) * ((20000 : ℝ) + ((30240 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (28448 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10Cd3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10Cd4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10Cd4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10Cd4 t = (1 : ℝ) * ((8000 : ℝ) + ((10816 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (8512 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10Cd4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CE1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CE1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CE1 t = (1 : ℝ) * ((700000000 : ℝ) + ((829756640 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (5276909792 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (10663863456 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (8287594784 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (2172733568 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CE1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CE2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CE2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CE2 t = (-1 : ℝ) * ((40000000000 : ℝ) + ((59829917600 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (261217076480 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (377195698112 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (217401372928 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (41835809440 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CE2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CE3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CE3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CE3 t = (1 : ℝ) * ((10000000000 : ℝ) + ((13182760160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (71848989632 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (132841056384 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (100522101824 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (26779947680 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CE3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CE4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CE4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CE4 t = (1 : ℝ) * ((20000000 : ℝ) + ((39120640 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (164456064 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (209809536 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (84034816 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CE4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CE5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CE5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CE5 t = (1 : ℝ) * ((1000000000 : ℝ) + ((1367300000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (8276820000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (12200528480 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (5293893600 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CE5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CE6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CE6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CE6 t = (1 : ℝ) * ((700000000 : ℝ) + ((809631200 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (3737062560 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (4794764832 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (1874104160 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CE6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CE7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CE7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CE7 t = (-1 : ℝ) * ((400000 : ℝ) + ((423680 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (2095104 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (2252928 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (675200 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CE7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CE8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CE8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CE8 t = (1 : ℝ) * ((600000000 : ℝ) + ((3062496000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (6895526400 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (4630818560 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (799565824 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CE8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CE9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CE9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CE9 t = (-1 : ℝ) * ((200000000 : ℝ) + ((272582656 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (812113920 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (757936128 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (223565824 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CE9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CC1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CC1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CC1 t = (1 : ℝ) * ((10000000 : ℝ) + ((15518870 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (128684564 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (339704526 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (363514736 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (137362400 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CC1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CW1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CW1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CW1 t = (1 : ℝ) * ((9000000 : ℝ) + ((9338400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (37724400 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (37430112 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (10034448 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CW1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CC2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CC2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CC2 t = (-1 : ℝ) * ((30000000000000 : ℝ) + ((32239349592000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (192069416640000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (414892539029760 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (418161118372992 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (198728390009664 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (35627728091520 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CC2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CW2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CW2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CW2 t = (1 : ℝ) * ((30000000 : ℝ) + ((37677120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (151797120 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (174718656 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (61916544 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CW2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CC3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CC3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CC3 t = (1 : ℝ) * ((200000000 : ℝ) + ((372115915 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (1913520586 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (3336275196 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (2420901190 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (627812425 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CC3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CW3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CW3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CW3 t = (-1 : ℝ) * ((30000000 : ℝ) + ((40580160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (161697024 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (170870976 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (52961280 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CW3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CL1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CL1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CL1 t = (-1 : ℝ) * ((100 : ℝ) + ((140 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (396 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CL1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CL2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CL2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CL2 t = (1 : ℝ) * ((600 : ℝ) + ((712 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1032 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CL2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10CL3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s10CL3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s10CL3 t = (1 : ℝ) * ((500 : ℝ) + ((556 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1388 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s10CL3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s10C_cont : ContinuousOn s10Cv (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s10Cn0 s10Cd0 (by unfold s10Cn0; fun_prop) (by unfold s10Cd0; fun_prop) s10Cd0_ne
  · exact cdiv s10Cn1 s10Cd0 (by unfold s10Cn1; fun_prop) (by unfold s10Cd0; fun_prop) s10Cd0_ne
  · exact cdiv s10Cn2 s10Cd0 (by unfold s10Cn2; fun_prop) (by unfold s10Cd0; fun_prop) s10Cd0_ne
  · exact cdiv s10Cn3 s10Cd1 (by unfold s10Cn3; fun_prop) (by unfold s10Cd1; fun_prop) s10Cd1_ne
  · exact cdiv s10Cn4 s10Cd1 (by unfold s10Cn4; fun_prop) (by unfold s10Cd1; fun_prop) s10Cd1_ne
  · exact cdiv s10Cn5 s10Cd1 (by unfold s10Cn5; fun_prop) (by unfold s10Cd1; fun_prop) s10Cd1_ne
  · exact cdiv s10Cn6 s10Cd2 (by unfold s10Cn6; fun_prop) (by unfold s10Cd2; fun_prop) s10Cd2_ne
  · exact cdiv s10Cn7 s10Cd2 (by unfold s10Cn7; fun_prop) (by unfold s10Cd2; fun_prop) s10Cd2_ne
  · exact cdiv s10Cn8 s10Cd2 (by unfold s10Cn8; fun_prop) (by unfold s10Cd2; fun_prop) s10Cd2_ne
  · exact cdiv s10Cn9 s10Cd3 (by unfold s10Cn9; fun_prop) (by unfold s10Cd3; fun_prop) s10Cd3_ne
  · exact cdiv s10Cn10 s10Cd3 (by unfold s10Cn10; fun_prop) (by unfold s10Cd3; fun_prop) s10Cd3_ne
  · exact cdiv s10Cn11 s10Cd3 (by unfold s10Cn11; fun_prop) (by unfold s10Cd3; fun_prop) s10Cd3_ne
  · exact cdiv s10Cn12 s10Cd4 (by unfold s10Cn12; fun_prop) (by unfold s10Cd4; fun_prop) s10Cd4_ne
  · exact cdiv s10Cn13 s10Cd4 (by unfold s10Cn13; fun_prop) (by unfold s10Cd4; fun_prop) s10Cd4_ne
  · exact cdiv s10Cn14 s10Cd4 (by unfold s10Cn14; fun_prop) (by unfold s10Cd4; fun_prop) s10Cd4_ne
set_option maxHeartbeats 2000000 in
lemma s10C_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s10Cv t) ∈ valid := by
  have hd0 := s10Cd0_ne t h0 h1
  have hd1 := s10Cd1_ne t h0 h1
  have hd2 := s10Cd2_ne t h0 h1
  have hd3 := s10Cd3_ne t h0 h1
  have hd4 := s10Cd4_ne t h0 h1
  have e0 : s10Cv t 0 = s10Cn0 t / s10Cd0 t := rfl
  have e1 : s10Cv t 1 = s10Cn1 t / s10Cd0 t := rfl
  have e2 : s10Cv t 2 = s10Cn2 t / s10Cd0 t := rfl
  have e3 : s10Cv t 3 = s10Cn3 t / s10Cd1 t := rfl
  have e4 : s10Cv t 4 = s10Cn4 t / s10Cd1 t := rfl
  have e5 : s10Cv t 5 = s10Cn5 t / s10Cd1 t := rfl
  have e6 : s10Cv t 6 = s10Cn6 t / s10Cd2 t := rfl
  have e7 : s10Cv t 7 = s10Cn7 t / s10Cd2 t := rfl
  have e8 : s10Cv t 8 = s10Cn8 t / s10Cd2 t := rfl
  have e9 : s10Cv t 9 = s10Cn9 t / s10Cd3 t := rfl
  have e10 : s10Cv t 10 = s10Cn10 t / s10Cd3 t := rfl
  have e11 : s10Cv t 11 = s10Cn11 t / s10Cd3 t := rfl
  have e12 : s10Cv t 12 = s10Cn12 t / s10Cd4 t := rfl
  have e13 : s10Cv t 13 = s10Cn13 t / s10Cd4 t := rfl
  have e14 : s10Cv t 14 = s10Cn14 t / s10Cd4 t := rfl
  refine d2_valid _ ((-120) + 240 * t) ((-240) + (-256) * t) ((-440) + 160 * t) ((-15) + 14 * t + 32 * t ^ 2) ((-192) + 384 * t) (1312 + 320 * t) (1568 + (-256) * t) ((-105) + 234 * t + (-48) * t ^ 2) ((-384) + 768 * t) (1056 + 832 * t) ((-1728) + 576 * t) (27 + (-63) * t + 18 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s10Cd0, s10Cn0, s10Cn1, s10Cn2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s10Cd2, s10Cn6, s10Cn7, s10Cn8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s10Cd2, s10Cn6, s10Cn7, s10Cn8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s10Cd1, s10Cn3, s10Cn4, s10Cn5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s10Cd3, s10Cn9, s10Cn10, s10Cn11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s10Cd0, s10Cn0, s10Cn1, s10Cn2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s10Cd3, s10Cn9, s10Cn10, s10Cn11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s10Cd3, s10Cn9, s10Cn10, s10Cn11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s10Cd1, s10Cn3, s10Cn4, s10Cn5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s10Cd4, s10Cn12, s10Cn13, s10Cn14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s10Cd0, s10Cn0, s10Cn1, s10Cn2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s10Cd2, s10Cn6, s10Cn7, s10Cn8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s10Cd1, s10Cn3, s10Cn4, s10Cn5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s10Cd4, s10Cn12, s10Cn13, s10Cn14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s10Cd4, s10Cn12, s10Cn13, s10Cn14]
    ring
  · refine sumsq_ne _ _ _ (0) (1) (0) ?_
    have key : (0 : ℝ) * ((-120) + 240 * t) + (1 : ℝ) * ((-240) + (-256) * t) + (0 : ℝ) * ((-440) + 160 * t) = s10CL1 t := by
      unfold s10CL1
      ring
    rw [key]
    exact s10CL1_ne t h0 h1
  · refine sumsq_ne _ _ _ (0) (1) (0) ?_
    have key : (0 : ℝ) * ((-192) + 384 * t) + (1 : ℝ) * (1312 + 320 * t) + (0 : ℝ) * (1568 + (-256) * t) = s10CL2 t := by
      unfold s10CL2
      ring
    rw [key]
    exact s10CL2_ne t h0 h1
  · refine sumsq_ne _ _ _ (0) (1) (0) ?_
    have key : (0 : ℝ) * ((-384) + 768 * t) + (1 : ℝ) * (1056 + 832 * t) + (0 : ℝ) * ((-1728) + 576 * t) = s10CL3 t := by
      unfold s10CL3
      ring
    rw [key]
    exact s10CL3_ne t h0 h1
  · refine ⟨(1), (0), (0), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s10CE1 t / (s10Cd0 t * s10Cd2 t)) ?_ (div_ne_zero (s10CE1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s10Cd0, s10Cd2, s10Cn0, s10Cn1, s10Cn2, s10Cn6, s10Cn7, s10Cn8, s10CE1]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s10CE2 t / (s10Cd0 t * s10Cd3 t)) ?_ (div_ne_zero (s10CE2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s10Cd0, s10Cd3, s10Cn0, s10Cn1, s10Cn2, s10Cn9, s10Cn10, s10Cn11, s10CE2]
    ring
  · refine ⟨(1), (0), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s10CE3 t / (s10Cd0 t * s10Cd4 t)) ?_ (div_ne_zero (s10CE3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s10Cd0, s10Cd4, s10Cn0, s10Cn1, s10Cn2, s10Cn12, s10Cn13, s10Cn14, s10CE3]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s10CE4 t / (s10Cd1 t * s10Cd2 t)) ?_ (div_ne_zero (s10CE4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s10Cd1, s10Cd2, s10Cn3, s10Cn4, s10Cn5, s10Cn6, s10Cn7, s10Cn8, s10CE4]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s10CE5 t / (s10Cd1 t * s10Cd3 t)) ?_ (div_ne_zero (s10CE5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s10Cd1, s10Cd3, s10Cn3, s10Cn4, s10Cn5, s10Cn9, s10Cn10, s10Cn11, s10CE5]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s10CE6 t / (s10Cd1 t * s10Cd4 t)) ?_ (div_ne_zero (s10CE6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s10Cd1, s10Cd4, s10Cn3, s10Cn4, s10Cn5, s10Cn12, s10Cn13, s10Cn14, s10CE6]
    ring
  · refine ⟨(1), (0), (0), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s10CE7 t / (s10Cd2 t * s10Cd2 t)) ?_ (div_ne_zero (s10CE7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s10Cd2, s10Cn6, s10Cn7, s10Cn8, s10CE7]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s10CE8 t / (s10Cd3 t * s10Cd3 t)) ?_ (div_ne_zero (s10CE8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s10Cd3, s10Cn9, s10Cn10, s10Cn11, s10CE8]
    ring
  · refine ⟨(2), (1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s10CE9 t / (s10Cd4 t * s10Cd4 t)) ?_ (div_ne_zero (s10CE9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s10Cd4, s10Cn12, s10Cn13, s10Cn14, s10CE9]
    ring
  · refine ⟨1, 2, 3, 7, (0), (1), (1), ?_, ?_⟩
    · have key : crs ![(s10Cn6 t / s10Cd2 t), (s10Cn7 t / s10Cd2 t), (s10Cn8 t / s10Cd2 t)] ![-(s10Cn6 t / s10Cd2 t), (s10Cn7 t / s10Cd2 t), -(s10Cn8 t / s10Cd2 t)] ![(s10Cn3 t / s10Cd1 t), (s10Cn4 t / s10Cd1 t), (s10Cn5 t / s10Cd1 t)] (0) (1) (1) = s10CC1 t / (s10Cd1 t * s10Cd2 t) := by
        simp [crs]
        field_simp
        simp only [s10Cd1, s10Cd2, s10Cn3, s10Cn4, s10Cn5, s10Cn6, s10Cn7, s10Cn8, s10CC1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s10CC1_ne t h0 h1) (mul_ne_zero (hd1) hd2))
    · have key : ((-120) + 240 * t) * -(s10Cn3 t / s10Cd1 t) + ((-240) + (-256) * t) * -(s10Cn4 t / s10Cd1 t) + ((-440) + 160 * t) * (s10Cn5 t / s10Cd1 t) - ((-15) + 14 * t + 32 * t ^ 2) = s10CW1 t / s10Cd1 t := by
        field_simp
        simp only [s10Cd1, s10Cn3, s10Cn4, s10Cn5, s10CW1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s10CW1_ne t h0 h1) hd1)
  · refine ⟨1, 3, 4, 4, (0), (1), (1), ?_, ?_⟩
    · have key : crs ![(s10Cn9 t / s10Cd3 t), (s10Cn10 t / s10Cd3 t), (s10Cn11 t / s10Cd3 t)] ![(s10Cn3 t / s10Cd1 t), -(s10Cn4 t / s10Cd1 t), -(s10Cn5 t / s10Cd1 t)] ![(s10Cn12 t / s10Cd4 t), (s10Cn13 t / s10Cd4 t), (s10Cn14 t / s10Cd4 t)] (0) (1) (1) = s10CC2 t / (s10Cd1 t * s10Cd3 t * s10Cd4 t) := by
        simp [crs]
        field_simp
        simp only [s10Cd1, s10Cd3, s10Cd4, s10Cn3, s10Cn4, s10Cn5, s10Cn9, s10Cn10, s10Cn11, s10Cn12, s10Cn13, s10Cn14, s10CC2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s10CC2_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd3) hd4))
    · have key : ((-192) + 384 * t) * -(s10Cn3 t / s10Cd1 t) + (1312 + 320 * t) * (s10Cn4 t / s10Cd1 t) + (1568 + (-256) * t) * -(s10Cn5 t / s10Cd1 t) - ((-105) + 234 * t + (-48) * t ^ 2) = s10CW2 t / s10Cd1 t := by
        field_simp
        simp only [s10Cd1, s10Cn3, s10Cn4, s10Cn5, s10CW2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s10CW2_ne t h0 h1) hd1)
  · refine ⟨2, 3, 4, 2, (0), (1), (-1), ?_, ?_⟩
    · have key : crs ![-(s10Cn3 t / s10Cd1 t), (s10Cn4 t / s10Cd1 t), -(s10Cn5 t / s10Cd1 t)] ![-(s10Cn12 t / s10Cd4 t), -(s10Cn13 t / s10Cd4 t), (s10Cn14 t / s10Cd4 t)] ![(s10Cn12 t / s10Cd4 t), (s10Cn13 t / s10Cd4 t), (s10Cn14 t / s10Cd4 t)] (0) (1) (-1) = s10CC3 t / (s10Cd1 t * s10Cd4 t) := by
        simp [crs]
        field_simp
        simp only [s10Cd1, s10Cd4, s10Cn3, s10Cn4, s10Cn5, s10Cn12, s10Cn13, s10Cn14, s10CC3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s10CC3_ne t h0 h1) (mul_ne_zero (hd1) hd4))
    · have key : ((-384) + 768 * t) * (s10Cn3 t / s10Cd1 t) + (1056 + 832 * t) * -(s10Cn4 t / s10Cd1 t) + ((-1728) + 576 * t) * -(s10Cn5 t / s10Cd1 t) - (27 + (-63) * t + 18 * t ^ 2) = s10CW3 t / s10Cd1 t := by
        field_simp
        simp only [s10Cd1, s10Cn3, s10Cn4, s10Cn5, s10CW3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s10CW3_ne t h0 h1) hd1)
lemma s10C_joined : JoinedIn valid (Kv (s10Cv 0)) (Kv (s10Cv 1)) :=
  piece s10Cv s10C_cont (fun t ht => s10C_valid t ht.1 ht.2)
lemma s10C_e0 : s10Cv 0 = ![20391 / 73232, 4515 / 146464, -537 / 9154, 585 / 376, 1377 / 1504, -669 / 752, -143 / 320, 1 / 16, 39 / 320, 35 / 64, 3969 / 10048, -3321 / 10048, -253 / 896, -23 / 224, -1 / 64] := by
  unfold s10Cv
  norm_num [s10Cn0, s10Cn1, s10Cn2, s10Cn3, s10Cn4, s10Cn5, s10Cn6, s10Cn7, s10Cn8, s10Cn9, s10Cn10, s10Cn11, s10Cn12, s10Cn13, s10Cn14, s10Cd0, s10Cd1, s10Cd2, s10Cd3, s10Cd4]
lemma s10C_e1 : s10Cv 1 = ![862051 / 3158112, -15487 / 526352, 61469 / 1052704, 72193 / 21216, 6109 / 3536, -12113 / 7072, -175 / 192, -1 / 16, -25 / 64, 27 / 64, 6437 / 48448, -8007 / 48448, -7139 / 16512, 121 / 1376, 1 / 64] := by
  unfold s10Cv
  norm_num [s10Cn0, s10Cn1, s10Cn2, s10Cn3, s10Cn4, s10Cn5, s10Cn6, s10Cn7, s10Cn8, s10Cn9, s10Cn10, s10Cn11, s10Cn12, s10Cn13, s10Cn14, s10Cd0, s10Cd1, s10Cd2, s10Cd3, s10Cd4]
lemma s10C_J : JoinedIn valid (Kv ![20391 / 73232, 4515 / 146464, -537 / 9154, 585 / 376, 1377 / 1504, -669 / 752, -143 / 320, 1 / 16, 39 / 320, 35 / 64, 3969 / 10048, -3321 / 10048, -253 / 896, -23 / 224, -1 / 64]) (Kv ![862051 / 3158112, -15487 / 526352, 61469 / 1052704, 72193 / 21216, 6109 / 3536, -12113 / 7072, -175 / 192, -1 / 16, -25 / 64, 27 / 64, 6437 / 48448, -8007 / 48448, -7139 / 16512, 121 / 1376, 1 / 64]) := by
  have h := s10C_joined
  rw [s10C_e0, s10C_e1] at h
  exact h

noncomputable def s11d0 (t : ℝ) : ℝ := 50529792 + 27635456 * t + (-19445120) * t ^ 2 + 1269632 * t ^ 3
noncomputable def s11d1 (t : ℝ) : ℝ := 339456 + (-316160) * t + (-9088) * t ^ 2 + 7168 * t ^ 3
noncomputable def s11d2 (t : ℝ) : ℝ := 30720 + (-33536) * t + 11200 * t ^ 2
noncomputable def s11d3 (t : ℝ) : ℝ := 96896 + (-9152) * t + 12992 * t ^ 2
noncomputable def s11d4 (t : ℝ) : ℝ := 66048 + 3072 * t + 14080 * t ^ 2
noncomputable def s11n0 (t : ℝ) : ℝ := 13792816 + (-3964936) * t + (-4891618) * t ^ 2 + 1817234 * t ^ 3 + (-50540) * t ^ 4
noncomputable def s11n1 (t : ℝ) : ℝ := (-1486752) + (-1321028) * t + 1052144 * t ^ 2 + 316306 * t ^ 3 + (-162099) * t ^ 4
noncomputable def s11n2 (t : ℝ) : ℝ := 2950512 + 5663016 * t + 1350112 * t ^ 2 + (-1742632) * t ^ 3 + 89407 * t ^ 4
noncomputable def s11n3 (t : ℝ) : ℝ := 1155088 + (-1171360) * t + 205726 * t ^ 2 + 2184 * t ^ 3 + 23310 * t ^ 4
noncomputable def s11n4 (t : ℝ) : ℝ := 586464 + (-523156) * t + 42772 * t ^ 2 + (-6724) * t ^ 3 + 22449 * t ^ 4
noncomputable def s11n5 (t : ℝ) : ℝ := (-581424) + 580320 * t + (-102124) * t ^ 2 + 21574 * t ^ 3 + (-18973) * t ^ 4
noncomputable def s11n6 (t : ℝ) : ℝ := (-28000) + 49630 * t + (-28315) * t ^ 2 + 5250 * t ^ 3
noncomputable def s11n7 (t : ℝ) : ℝ := (-1920) + 3056 * t + (-1748) * t ^ 2 + 350 * t ^ 3
noncomputable def s11n8 (t : ℝ) : ℝ := (-12000) + 8070 * t + 4662 * t ^ 2 + (-2700) * t ^ 3
noncomputable def s11n9 (t : ℝ) : ℝ := 40878 + (-17487) * t + 6768 * t ^ 2 + (-1827) * t ^ 3
noncomputable def s11n10 (t : ℝ) : ℝ := 12874 + 17531 * t + (-12878) * t ^ 2 + 1932 * t ^ 3
noncomputable def s11n11 (t : ℝ) : ℝ := (-16014) + (-26693) * t + 8114 * t ^ 2 + 460 * t ^ 3
noncomputable def s11n12 (t : ℝ) : ℝ := (-28556) + (-16726) * t + 13150 * t ^ 2 + (-525) * t ^ 3
noncomputable def s11n13 (t : ℝ) : ℝ := 5808 + 9214 * t + 976 * t ^ 2 + (-2415) * t ^ 3
noncomputable def s11n14 (t : ℝ) : ℝ := 1032 + 4176 * t + 412 * t ^ 2 + 880 * t ^ 3
noncomputable def s11v (t : ℝ) : Fin 15 → ℝ := ![s11n0 t / s11d0 t, s11n1 t / s11d0 t, s11n2 t / s11d0 t, s11n3 t / s11d1 t, s11n4 t / s11d1 t, s11n5 t / s11d1 t, s11n6 t / s11d2 t, s11n7 t / s11d2 t, s11n8 t / s11d2 t, s11n9 t / s11d3 t, s11n10 t / s11d3 t, s11n11 t / s11d3 t, s11n12 t / s11d4 t, s11n13 t / s11d4 t, s11n14 t / s11d4 t]
noncomputable def s11E1 (t : ℝ) : ℝ := 2535546716160 + (-2319489988608) * t + (-1155406042624) * t ^ 2 + 1837657389824 * t ^ 3 + (-644636328192) * t ^ 4 + 79147760384 * t ^ 5 + (-2802251200) * t ^ 6
noncomputable def s11E2 (t : ℝ) : ℝ := (-2618745902080) + (-4425564649984) * t + 1055357087744 * t ^ 2 + 1123183334656 * t ^ 3 + (-432887827456) * t ^ 4 + 64279779584 * t ^ 5 + (-3473462272) * t ^ 6
noncomputable def s11E3 (t : ℝ) : ℝ := 5099507331072 + 3547536432128 * t + (-1650627417600) * t ^ 2 + (-1425754545408) * t ^ 3 + 370537366528 * t ^ 4 + 41297599360 * t ^ 5 + (-873900160) * t ^ 6
noncomputable def s11E4 (t : ℝ) : ℝ := 66582282240 + (-130264338432) * t + 90431002112 * t ^ 2 + (-26036468224) * t ^ 3 + 4948282368 * t ^ 4 + (-2756247424) * t ^ 5 + 779475200 * t ^ 6
noncomputable def s11E5 (t : ℝ) : ℝ := 201404595200 + (-228701201920) * t + 98888898048 * t ^ 2 + (-39927553792) * t ^ 3 + 10633392896 * t ^ 4 + (-832968960) * t ^ 5 + 843542784 * t ^ 6
noncomputable def s11E6 (t : ℝ) : ℝ := 164742666240 + (-146262510592) * t + 37420867072 * t ^ 2 + (-29597328384) * t ^ 3 + 10278103808 * t ^ 4 + (-233871104) * t ^ 5 + 891571200 * t ^ 6
noncomputable def s11E7 (t : ℝ) : ℝ := (-2457600000) + 6227968000 * t + (-6219294720) * t ^ 2 + 3035606016 * t ^ 3 + (-700860800) * t ^ 4 + 57120000 * t ^ 5
noncomputable def s11E8 (t : ℝ) : ℝ := 5598263296 + 8041491456 * t + (-4126931968) * t ^ 2 + 1818615808 * t ^ 3 + (-572399616) * t ^ 4 + 38248448 * t ^ 5
noncomputable def s11E9 (t : ℝ) : ℝ := (-8311480320) + (-6022588416) * t + 1311232000 * t ^ 2 + (-865572864) * t ^ 3 + 721510400 * t ^ 4 + 38438400 * t ^ 5
noncomputable def s11C1 (t : ℝ) : ℝ := 108896256000 + (-251374018560) * t + 206110981888 * t ^ 2 + (-72196239584) * t ^ 3 + 15117557280 * t ^ 4 + (-6576815168) * t ^ 5 + 2177354200 * t ^ 6 + (-186690000) * t ^ 7
noncomputable def s11W1 (t : ℝ) : ℝ := (-4822548480) + 4820573184 * t + (-803019520) * t ^ 2 + 84219648 * t ^ 3 + (-180595968) * t ^ 4 + 15646400 * t ^ 5
noncomputable def s11C2 (t : ℝ) : ℝ := (-8400349195714560) + 4065349907611648 * t + 4130229629960192 * t ^ 2 + (-2436167037986816) * t ^ 3 + 1084162547879936 * t ^ 4 + (-669142098806784) * t ^ 5 + 149007437839360 * t ^ 6 + (-36155264403968) * t ^ 7 + 10992029143552 * t ^ 8 + (-746662425600) * t ^ 9
noncomputable def s11W2 (t : ℝ) : ℝ := (-7876841472) + 6348238848 * t + 200826880 * t ^ 2 + (-55396096) * t ^ 3 + (-298806272) * t ^ 4 + (-11657856) * t ^ 5
noncomputable def s11C3 (t : ℝ) : ℝ := 4794923055513600 + (-9713848506716160) * t + 6690801981210624 * t ^ 2 + (-2046320837263360) * t ^ 3 + 750664540129792 * t ^ 4 + (-396819047915008) * t ^ 5 + 79666462569728 * t ^ 6 + (-12086588928128) * t ^ 7 + 6270311532800 * t ^ 8 + (-447949320000) * t ^ 9
noncomputable def s11W3 (t : ℝ) : ℝ := 8906833920 + (-8150847488) * t + 724514816 * t ^ 2 + (-43974912) * t ^ 3 + 349544704 * t ^ 4 + (-16374400) * t ^ 5
noncomputable def s11L1 (t : ℝ) : ℝ := 960 + 576 * t
noncomputable def s11L2 (t : ℝ) : ℝ := 768 + 1344 * t
noncomputable def s11L3 (t : ℝ) : ℝ := 1536 + 1472 * t
lemma s11d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11d0 t = (1 : ℝ) * ((20000000 : ℝ) + ((30529792 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (119224832 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (127415168 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (39989760 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11d1 t = (1 : ℝ) * ((10000 : ℝ) + ((329456 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (672208 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (346960 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (11376 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11d2 t = (1 : ℝ) * ((4000 : ℝ) + ((26720 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (19904 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (4384 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11d3 t = (1 : ℝ) * ((40000 : ℝ) + ((56896 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (104640 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (60736 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11d4 t = (1 : ℝ) * ((30000 : ℝ) + ((36048 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (75168 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (53200 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11E1 t = (1 : ℝ) * ((100000000000 : ℝ) + ((2435546716160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (12293790308352 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (23780344756736 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (22732067656448 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (11274200441856 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (2697053456896 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (230017255744 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11E2 t = (-1 : ℝ) * ((1000000000000 : ℝ) + ((1618745902080 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (14138040062464 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (45353654693376 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (71285952855808 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (59268030328064 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (25050816182784 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (4237851639808 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11E3 t = (1 : ℝ) * ((2000000000000 : ℝ) + ((3099507331072 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (22144580418560 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (62579664709120 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (89437246726912 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (68157483512064 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (26237325172864 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (3981622865920 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11E4 t = (1 : ℝ) * ((1000000000 : ℝ) + ((65582282240 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (263229355008 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (422843543552 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (344689800704 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (150515739648 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (32926922368 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (2683987840 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11E5 t = (1 : ℝ) * ((20000000000 : ℝ) + ((181404595200 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (859726369280 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1676451816448 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1696707923200 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (918241028608 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (241128309248 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (22308704256 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11E6 t = (1 : ℝ) * ((10000000000 : ℝ) + ((154742666240 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (782193486848 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1627248307712 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1752314358784 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1004526208768 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (278357264128 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (27239498240 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11E7 t = (-1 : ℝ) * ((20000000 : ℝ) + ((2437600000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (5960032000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (5683422720 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (2630470144 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (563660928 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (37061504 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11E8 t = (1 : ℝ) * ((2000000000 : ℝ) + ((3598263296 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (26032807936 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (64021666816 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (73669401600 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (40841318400 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (8797287424 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11E9 t = (-1 : ℝ) * ((4000000000 : ℝ) + ((4311480320 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (27579990016 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (65893924864 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (76182210560 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (42723694592 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (9128460800 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11C1 t = (1 : ℝ) * ((900000000 : ℝ) + ((107996256000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 7 + (504599773440 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 6 + (965788246528 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 5 + (967617351456 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 4 + (539831006624 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 3 + (164019335648 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 2 + (23876027448 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 1 + (1068386056 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11W1 t = (-1 : ℝ) * ((400000000 : ℝ) + ((4422548480 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (17292169216 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (25746211584 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (17626884608 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (5251664896 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (485724736 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11C2 t = (-1 : ℝ) * ((1000000000000000 : ℝ) + ((7400349195714560 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 9 + (62537792853819392 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 8 + (229759542154870784 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 7 + (481324094655162368 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 6 + (631582421284659200 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 5 + (535102303007821824 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 4 + (289820976803488768 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 3 + (95152817038163456 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 2 + (16655790160711168 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 1 + (1102818706903040 : ℝ) * t ^ 9 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11W2 t = (-1 : ℝ) * ((800000000 : ℝ) + ((7076841472 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (29035968512 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (45174632448 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (32131897088 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (9798369792 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (893635968 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11C3 t = (1 : ℝ) * ((70000000000000 : ℝ) + ((4724923055513600 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 9 + (32810458992906240 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 8 + (99077243925970944 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 7 + (169695071506300928 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 6 + (180344369740581376 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 5 + (122210669960737792 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 4 + (52168708556349696 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 3 + (13274144769498752 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 2 + (1758351321161984 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 1 + (82803420813888 : ℝ) * t ^ 9 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11W3 t = (1 : ℝ) * ((800000000 : ℝ) + ((8106833920 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (32383322112 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (49189464064 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (34292823808 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (10365918976 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (969696640 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11L1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11L1 t = (1 : ℝ) * ((400 : ℝ) + ((560 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1136 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11L1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11L2 t = (1 : ℝ) * ((300 : ℝ) + ((468 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1812 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s11L3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s11L3 t = (1 : ℝ) * ((700 : ℝ) + ((836 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (2308 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s11L3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s11_cont : ContinuousOn s11v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s11n0 s11d0 (by unfold s11n0; fun_prop) (by unfold s11d0; fun_prop) s11d0_ne
  · exact cdiv s11n1 s11d0 (by unfold s11n1; fun_prop) (by unfold s11d0; fun_prop) s11d0_ne
  · exact cdiv s11n2 s11d0 (by unfold s11n2; fun_prop) (by unfold s11d0; fun_prop) s11d0_ne
  · exact cdiv s11n3 s11d1 (by unfold s11n3; fun_prop) (by unfold s11d1; fun_prop) s11d1_ne
  · exact cdiv s11n4 s11d1 (by unfold s11n4; fun_prop) (by unfold s11d1; fun_prop) s11d1_ne
  · exact cdiv s11n5 s11d1 (by unfold s11n5; fun_prop) (by unfold s11d1; fun_prop) s11d1_ne
  · exact cdiv s11n6 s11d2 (by unfold s11n6; fun_prop) (by unfold s11d2; fun_prop) s11d2_ne
  · exact cdiv s11n7 s11d2 (by unfold s11n7; fun_prop) (by unfold s11d2; fun_prop) s11d2_ne
  · exact cdiv s11n8 s11d2 (by unfold s11n8; fun_prop) (by unfold s11d2; fun_prop) s11d2_ne
  · exact cdiv s11n9 s11d3 (by unfold s11n9; fun_prop) (by unfold s11d3; fun_prop) s11d3_ne
  · exact cdiv s11n10 s11d3 (by unfold s11n10; fun_prop) (by unfold s11d3; fun_prop) s11d3_ne
  · exact cdiv s11n11 s11d3 (by unfold s11n11; fun_prop) (by unfold s11d3; fun_prop) s11d3_ne
  · exact cdiv s11n12 s11d4 (by unfold s11n12; fun_prop) (by unfold s11d4; fun_prop) s11d4_ne
  · exact cdiv s11n13 s11d4 (by unfold s11n13; fun_prop) (by unfold s11d4; fun_prop) s11d4_ne
  · exact cdiv s11n14 s11d4 (by unfold s11n14; fun_prop) (by unfold s11d4; fun_prop) s11d4_ne
set_option maxHeartbeats 2000000 in
lemma s11_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s11v t) ∈ valid := by
  have hd0 := s11d0_ne t h0 h1
  have hd1 := s11d1_ne t h0 h1
  have hd2 := s11d2_ne t h0 h1
  have hd3 := s11d3_ne t h0 h1
  have hd4 := s11d4_ne t h0 h1
  have e0 : s11v t 0 = s11n0 t / s11d0 t := rfl
  have e1 : s11v t 1 = s11n1 t / s11d0 t := rfl
  have e2 : s11v t 2 = s11n2 t / s11d0 t := rfl
  have e3 : s11v t 3 = s11n3 t / s11d1 t := rfl
  have e4 : s11v t 4 = s11n4 t / s11d1 t := rfl
  have e5 : s11v t 5 = s11n5 t / s11d1 t := rfl
  have e6 : s11v t 6 = s11n6 t / s11d2 t := rfl
  have e7 : s11v t 7 = s11n7 t / s11d2 t := rfl
  have e8 : s11v t 8 = s11n8 t / s11d2 t := rfl
  have e9 : s11v t 9 = s11n9 t / s11d3 t := rfl
  have e10 : s11v t 10 = s11n10 t / s11d3 t := rfl
  have e11 : s11v t 11 = s11n11 t / s11d3 t := rfl
  have e12 : s11v t 12 = s11n12 t / s11d4 t := rfl
  have e13 : s11v t 13 = s11n13 t / s11d4 t := rfl
  have e14 : s11v t 14 = s11n14 t / s11d4 t := rfl
  refine d2_valid _ (960 + 576 * t) ((-3968) + 352 * t) ((-2240) + 1120 * t) (248 + (-146) * t + 11 * t ^ 2) (768 + 1344 * t) (6528 + 320 * t) (5248 + (-1344) * t) (324 + 459 * t + (-189) * t ^ 2) (1536 + 1472 * t) (7552 + (-320) * t) ((-4608) + 2240 * t) ((-72) + (-253) * t + 140 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s11d0, s11n0, s11n1, s11n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s11d2, s11n6, s11n7, s11n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s11d2, s11n6, s11n7, s11n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s11d1, s11n3, s11n4, s11n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s11d3, s11n9, s11n10, s11n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s11d0, s11n0, s11n1, s11n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s11d3, s11n9, s11n10, s11n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s11d3, s11n9, s11n10, s11n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s11d1, s11n3, s11n4, s11n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s11d4, s11n12, s11n13, s11n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s11d0, s11n0, s11n1, s11n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s11d2, s11n6, s11n7, s11n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s11d1, s11n3, s11n4, s11n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s11d4, s11n12, s11n13, s11n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s11d4, s11n12, s11n13, s11n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (960 + 576 * t) + (0 : ℝ) * ((-3968) + 352 * t) + (0 : ℝ) * ((-2240) + 1120 * t) = s11L1 t := by
      unfold s11L1
      ring
    rw [key]
    exact s11L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (768 + 1344 * t) + (0 : ℝ) * (6528 + 320 * t) + (0 : ℝ) * (5248 + (-1344) * t) = s11L2 t := by
      unfold s11L2
      ring
    rw [key]
    exact s11L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (1536 + 1472 * t) + (0 : ℝ) * (7552 + (-320) * t) + (0 : ℝ) * ((-4608) + 2240 * t) = s11L3 t := by
      unfold s11L3
      ring
    rw [key]
    exact s11L3_ne t h0 h1
  · refine ⟨(1), (0), (1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s11E1 t / (s11d0 t * s11d2 t)) ?_ (div_ne_zero (s11E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s11d0, s11d2, s11n0, s11n1, s11n2, s11n6, s11n7, s11n8, s11E1]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s11E2 t / (s11d0 t * s11d3 t)) ?_ (div_ne_zero (s11E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s11d0, s11d3, s11n0, s11n1, s11n2, s11n9, s11n10, s11n11, s11E2]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s11E3 t / (s11d0 t * s11d4 t)) ?_ (div_ne_zero (s11E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s11d0, s11d4, s11n0, s11n1, s11n2, s11n12, s11n13, s11n14, s11E3]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s11E4 t / (s11d1 t * s11d2 t)) ?_ (div_ne_zero (s11E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s11d1, s11d2, s11n3, s11n4, s11n5, s11n6, s11n7, s11n8, s11E4]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s11E5 t / (s11d1 t * s11d3 t)) ?_ (div_ne_zero (s11E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s11d1, s11d3, s11n3, s11n4, s11n5, s11n9, s11n10, s11n11, s11E5]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s11E6 t / (s11d1 t * s11d4 t)) ?_ (div_ne_zero (s11E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s11d1, s11d4, s11n3, s11n4, s11n5, s11n12, s11n13, s11n14, s11E6]
    ring
  · refine ⟨(1), (0), (1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s11E7 t / (s11d2 t * s11d2 t)) ?_ (div_ne_zero (s11E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s11d2, s11n6, s11n7, s11n8, s11E7]
    ring
  · refine ⟨(0), (1), (-1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s11E8 t / (s11d3 t * s11d3 t)) ?_ (div_ne_zero (s11E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s11d3, s11n9, s11n10, s11n11, s11E8]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s11E9 t / (s11d4 t * s11d4 t)) ?_ (div_ne_zero (s11E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s11d4, s11n12, s11n13, s11n14, s11E9]
    ring
  · refine ⟨1, 2, 3, 4, (-1), (1), (1), ?_, ?_⟩
    · have key : crs ![(s11n6 t / s11d2 t), (s11n7 t / s11d2 t), (s11n8 t / s11d2 t)] ![-(s11n6 t / s11d2 t), (s11n7 t / s11d2 t), -(s11n8 t / s11d2 t)] ![(s11n3 t / s11d1 t), (s11n4 t / s11d1 t), (s11n5 t / s11d1 t)] (-1) (1) (1) = s11C1 t / (s11d1 t * s11d2 t) := by
        simp [crs]
        field_simp
        simp only [s11d1, s11d2, s11n3, s11n4, s11n5, s11n6, s11n7, s11n8, s11C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s11C1_ne t h0 h1) (mul_ne_zero (hd1) hd2))
    · have key : (960 + 576 * t) * -(s11n3 t / s11d1 t) + ((-3968) + 352 * t) * (s11n4 t / s11d1 t) + ((-2240) + 1120 * t) * -(s11n5 t / s11d1 t) - (248 + (-146) * t + 11 * t ^ 2) = s11W1 t / s11d1 t := by
        field_simp
        simp only [s11d1, s11n3, s11n4, s11n5, s11W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s11W1_ne t h0 h1) hd1)
  · refine ⟨1, 3, 4, 7, (0), (1), (1), ?_, ?_⟩
    · have key : crs ![(s11n9 t / s11d3 t), (s11n10 t / s11d3 t), (s11n11 t / s11d3 t)] ![(s11n3 t / s11d1 t), -(s11n4 t / s11d1 t), -(s11n5 t / s11d1 t)] ![(s11n12 t / s11d4 t), (s11n13 t / s11d4 t), (s11n14 t / s11d4 t)] (0) (1) (1) = s11C2 t / (s11d1 t * s11d3 t * s11d4 t) := by
        simp [crs]
        field_simp
        simp only [s11d1, s11d3, s11d4, s11n3, s11n4, s11n5, s11n9, s11n10, s11n11, s11n12, s11n13, s11n14, s11C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s11C2_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd3) hd4))
    · have key : (768 + 1344 * t) * -(s11n3 t / s11d1 t) + (6528 + 320 * t) * -(s11n4 t / s11d1 t) + (5248 + (-1344) * t) * (s11n5 t / s11d1 t) - (324 + 459 * t + (-189) * t ^ 2) = s11W2 t / s11d1 t := by
        field_simp
        simp only [s11d1, s11n3, s11n4, s11n5, s11W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s11W2_ne t h0 h1) hd1)
  · refine ⟨1, 2, 3, 1, (1), (1), (-1), ?_, ?_⟩
    · have key : crs ![(s11n6 t / s11d2 t), (s11n7 t / s11d2 t), (s11n8 t / s11d2 t)] ![-(s11n3 t / s11d1 t), (s11n4 t / s11d1 t), -(s11n5 t / s11d1 t)] ![-(s11n12 t / s11d4 t), -(s11n13 t / s11d4 t), (s11n14 t / s11d4 t)] (1) (1) (-1) = s11C3 t / (s11d1 t * s11d2 t * s11d4 t) := by
        simp [crs]
        field_simp
        simp only [s11d1, s11d2, s11d4, s11n3, s11n4, s11n5, s11n6, s11n7, s11n8, s11n12, s11n13, s11n14, s11C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s11C3_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd4))
    · have key : (1536 + 1472 * t) * (s11n3 t / s11d1 t) + (7552 + (-320) * t) * (s11n4 t / s11d1 t) + ((-4608) + 2240 * t) * (s11n5 t / s11d1 t) - ((-72) + (-253) * t + 140 * t ^ 2) = s11W3 t / s11d1 t := by
        field_simp
        simp only [s11d1, s11n3, s11n4, s11n5, s11W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s11W3_ne t h0 h1) hd1)
lemma s11_joined : JoinedIn valid (Kv (s11v 0)) (Kv (s11v 1)) :=
  piece s11v s11_cont (fun t ht => s11_valid t ht.1 ht.2)
lemma s11_e0 : s11v 0 = ![862051 / 3158112, -15487 / 526352, 61469 / 1052704, 72193 / 21216, 6109 / 3536, -12113 / 7072, -175 / 192, -1 / 16, -25 / 64, 27 / 64, 6437 / 48448, -8007 / 48448, -7139 / 16512, 121 / 1376, 1 / 64] := by
  unfold s11v
  norm_num [s11n0, s11n1, s11n2, s11n3, s11n4, s11n5, s11n6, s11n7, s11n8, s11n9, s11n10, s11n11, s11n12, s11n13, s11n14, s11d0, s11d1, s11d2, s11d3, s11d4]
lemma s11_e1 : s11v 1 = ![1675739 / 14997440, -1601429 / 59989760, 1662083 / 11997952, 53737 / 5344, 121805 / 21376, -100627 / 21376, -1435 / 8384, -1 / 32, -123 / 524, 9 / 32, 19459 / 100736, -34133 / 100736, -32657 / 83200, 13583 / 83200, 5 / 64] := by
  unfold s11v
  norm_num [s11n0, s11n1, s11n2, s11n3, s11n4, s11n5, s11n6, s11n7, s11n8, s11n9, s11n10, s11n11, s11n12, s11n13, s11n14, s11d0, s11d1, s11d2, s11d3, s11d4]
lemma s11_J : JoinedIn valid (Kv ![862051 / 3158112, -15487 / 526352, 61469 / 1052704, 72193 / 21216, 6109 / 3536, -12113 / 7072, -175 / 192, -1 / 16, -25 / 64, 27 / 64, 6437 / 48448, -8007 / 48448, -7139 / 16512, 121 / 1376, 1 / 64]) (Kv ![1675739 / 14997440, -1601429 / 59989760, 1662083 / 11997952, 53737 / 5344, 121805 / 21376, -100627 / 21376, -1435 / 8384, -1 / 32, -123 / 524, 9 / 32, 19459 / 100736, -34133 / 100736, -32657 / 83200, 13583 / 83200, 5 / 64]) := by
  have h := s11_joined
  rw [s11_e0, s11_e1] at h
  exact h

noncomputable def s12Dd0 (t : ℝ) : ℝ := 16317214720 + (-3061031424) * t + (-3300178176) * t ^ 2
noncomputable def s12Dd1 (t : ℝ) : ℝ := 2907136 + 535296 * t
noncomputable def s12Dd2 (t : ℝ) : ℝ := 570112
noncomputable def s12Dd3 (t : ℝ) : ℝ := 1611776 + (-103680) * t + 82944 * t ^ 2
noncomputable def s12Dd4 (t : ℝ) : ℝ := 11315200 + 195840 * t + 783360 * t ^ 2
noncomputable def s12Dn0 (t : ℝ) : ℝ := 1823204032 + (-1933652520) * t + (-19918800) * t ^ 2 + 287477748 * t ^ 3 + (-3324240) * t ^ 4
noncomputable def s12Dn1 (t : ℝ) : ℝ := (-435588688) + 597564996 * t + (-88444152) * t ^ 2 + (-90304875) * t ^ 3 + 16205670 * t ^ 4
noncomputable def s12Dn2 (t : ℝ) : ℝ := 2260432880 + 26763684 * t + (-481436406) * t ^ 2 + (-67850784) * t ^ 3 + 1662120 * t ^ 4
noncomputable def s12Dn3 (t : ℝ) : ℝ := 29232928 + 27434040 * t + (-4631148) * t ^ 2 + 1108080 * t ^ 3
noncomputable def s12Dn4 (t : ℝ) : ℝ := 16565480 + 15803094 * t + (-2416851) * t ^ 2 + 692550 * t ^ 3
noncomputable def s12Dn5 (t : ℝ) : ℝ := (-13685272) + (-12403278) * t + 2525904 * t ^ 2 + (-554040) * t ^ 3
noncomputable def s12Dn6 (t : ℝ) : ℝ := (-97580) + (-44424) * t + 92340 * t ^ 2
noncomputable def s12Dn7 (t : ℝ) : ℝ := (-17816) + 20043 * t
noncomputable def s12Dn8 (t : ℝ) : ℝ := (-133824) + (-201798) * t + (-46170) * t ^ 2
noncomputable def s12Dn9 (t : ℝ) : ℝ := 453312 + (-255816) * t + 37908 * t ^ 2 + (-11664) * t ^ 3
noncomputable def s12Dn10 (t : ℝ) : ℝ := 311344 + (-98310) * t + (-72603) * t ^ 2 + 24786 * t ^ 3
noncomputable def s12Dn11 (t : ℝ) : ℝ := (-546128) + (-86478) * t + 100872 * t ^ 2 + 5832 * t ^ 3
noncomputable def s12Dn12 (t : ℝ) : ℝ := (-4441352) + (-4316826) * t + 3267621 * t ^ 2
noncomputable def s12Dn13 (t : ℝ) : ℝ := 1847288 + 2385054 * t + (-786069) * t ^ 2 + (-433755) * t ^ 3
noncomputable def s12Dn14 (t : ℝ) : ℝ := 884000 + (-429300) * t + 53505 * t ^ 2 + (-30780) * t ^ 3
noncomputable def s12Dv (t : ℝ) : Fin 15 → ℝ := ![s12Dn0 t / s12Dd0 t, s12Dn1 t / s12Dd0 t, s12Dn2 t / s12Dd0 t, s12Dn3 t / s12Dd1 t, s12Dn4 t / s12Dd1 t, s12Dn5 t / s12Dd1 t, s12Dn6 t / s12Dd2 t, s12Dn7 t / s12Dd2 t, s12Dn8 t / s12Dd2 t, s12Dn9 t / s12Dd3 t, s12Dn10 t / s12Dd3 t, s12Dn11 t / s12Dd3 t, s12Dn12 t / s12Dd4 t, s12Dn13 t / s12Dd4 t, s12Dn14 t / s12Dd4 t]
noncomputable def s12DE1 (t : ℝ) : ℝ := 6103999162241024 + 2222182119078912 * t + (-2556562132744704) * t ^ 2 + (-546036682305024) * t ^ 3 + 151421631828480 * t ^ 4
noncomputable def s12DE2 (t : ℝ) : ℝ := (-29567391349669888) + 3159881344425984 * t + 9022466512263168 * t ^ 2 + 25168221573120 * t ^ 3 + (-588474447114240) * t ^ 4 + (-41197056897024) * t ^ 5 + (-551451525120) * t ^ 6
noncomputable def s12DE3 (t : ℝ) : ℝ := 221272193056112640 + 97228269859848192 * t + (-185729628678782976) * t ^ 2 + (-16991130838275072) * t ^ 3 + 25399130208777216 * t ^ 4 + 1948131392221440 * t ^ 5 + (-17903026944000) * t ^ 6
noncomputable def s12DE4 (t : ℝ) : ℝ := 34069519544320 + 32149444561920 * t + (-4982016844800) * t ^ 2 + 1416569472000 * t ^ 3
noncomputable def s12DE5 (t : ℝ) : ℝ := 92063740461056 + 83589044453376 * t + (-15728588034048) * t ^ 2 + 9454236641280 * t ^ 3 + (-1042132303872) * t ^ 4 + 195305748480 * t ^ 5
noncomputable def s12DE6 (t : ℝ) : ℝ := 688781759447040 + 664856066027520 * t + (-58959755688960) * t ^ 2 + 64985013780480 * t ^ 3 + (-7254384986880) * t ^ 4 + 1844554291200 * t ^ 5
noncomputable def s12DE7 (t : ℝ) : ℝ := (-263852394496) + (-280748233728) * t + 52644142080 * t ^ 2
noncomputable def s12DE8 (t : ℝ) : ℝ := 4524577587200 + (-50425233408) * t + (-667010018304) * t ^ 2 + 111570918912 * t ^ 3 + (-48231853056) * t ^ 4 + 2176782336 * t ^ 5
noncomputable def s12DE9 (t : ℝ) : ℝ := (-242824010956800) + (-253560447528960) * t + 144557496622080 * t ^ 2 + (-4579566819840) * t ^ 3 + 11640337528320 * t ^ 4 + 679572633600 * t ^ 5
noncomputable def s12DC1 (t : ℝ) : ℝ := (-14952985273408) + (-33706707906096) * t + (-17843485743288) * t ^ 2 + 792512812800 * t ^ 3 + (-589886388000) * t ^ 4 + (-63950067000) * t ^ 5
noncomputable def s12DW1 (t : ℝ) : ℝ := (-963668512768) + (-909358507008) * t + 140918123520 * t ^ 2 + (-40068172800) * t ^ 3
noncomputable def s12DC2 (t : ℝ) : ℝ := (-622299756846058045440) + (-569030450166148104192) * t + 257823659716537171968 * t ^ 2 + 74229407881196838912 * t ^ 3 + (-36786438754099540992) * t ^ 4 + 18030196235606441472 * t ^ 5 + (-3749349211642450944) * t ^ 6 + 595168633857484800 * t ^ 7 + (-42099188056473600) * t ^ 8
noncomputable def s12DW2 (t : ℝ) : ℝ := (-460668983296) + (-459594791424) * t + 43655668992 * t ^ 2 + (-14940080640) * t ^ 3 + (-1063756800) * t ^ 4
noncomputable def s12DC3 (t : ℝ) : ℝ := 192185140853409726464 + 344875995998542381056 * t + 76867642656275420160 * t ^ 2 + (-51840504889215800832) * t ^ 3 + 23446980064096588800 * t ^ 4 + (-4174994372288025600) * t ^ 5 + 530300271577536000 * t ^ 6 + (-25047962242560000) * t ^ 7
noncomputable def s12DW3 (t : ℝ) : ℝ := 16366154526720 + 15460540283904 * t + (-2364965093376) * t ^ 2 + 686651074560 * t ^ 3
noncomputable def s12DL1 (t : ℝ) : ℝ := 12288 + 3456 * t
noncomputable def s12DL2 (t : ℝ) : ℝ := 4224 + 2112 * t
noncomputable def s12DL3 (t : ℝ) : ℝ := 204544 + 65280 * t
lemma s12Dd0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12Dd0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12Dd0 t = (1 : ℝ) * ((4000000000 : ℝ) + ((12317214720 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (21573398016 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (5956005120 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12Dd0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12Dd1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12Dd1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12Dd1 t = (1 : ℝ) * ((1000000 : ℝ) + ((1907136 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (2442432 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12Dd1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12Dd2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12Dd2 t ≠ 0 := by
  unfold s12Dd2
  norm_num
lemma s12Dd3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12Dd3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12Dd3 t = (1 : ℝ) * ((700000 : ℝ) + ((911776 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (1719872 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (891040 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12Dd3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12Dd4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12Dd4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12Dd4 t = (1 : ℝ) * ((5000000 : ℝ) + ((6315200 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (12826240 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (7294400 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12Dd4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DE1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DE1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DE1 t = (1 : ℝ) * ((2000000000000000 : ℝ) + ((4103999162241024 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (18638178768043008 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (28733979197938176 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (17423382058406400 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (3375004098098688 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DE1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DE2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DE2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DE2 t = (-1 : ℝ) * ((8000000000000000 : ℝ) + ((21567391349669888 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (126244466753593344 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (298688997010655232 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (363633979278512128 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (238290227509604352 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (78657716613242880 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (9990098226944000 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DE2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DE3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DE3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DE3 t = (1 : ℝ) * ((70000000000000000 : ℝ) + ((151272193056112640 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (1004861428196524032 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (2569494616462147584 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (3237816914167327744 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (2101413560061425664 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (652628992215735552 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (73109061972957440 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DE3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DE4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DE4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DE4 t = (1 : ℝ) * ((10000000000000 : ℝ) + ((24069519544320 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (104358003194880 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (131525430912000 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (52653516733440 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DE4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DE5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DE5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DE5 t = (1 : ℝ) * ((40000000000000 : ℝ) + ((52063740461056 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (343907746758656 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (839264994390016 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (984440143869952 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (565355456995328 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (128531606966272 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DE5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DE6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DE6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DE6 t = (1 : ℝ) * ((300000000000000 : ℝ) + ((388781759447040 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (2608764863262720 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (6488282102891520 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (7765059737349120 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (4549169436852480 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (1054253252870400 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DE6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DE7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DE7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DE7 t = (-1 : ℝ) * ((100000000000 : ℝ) + ((163852394496 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (608453022720 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (391956486144 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DE7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DE8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DE8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DE8 t = (1 : ℝ) * ((1000000000000 : ℝ) + ((3524577587200 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (17572462702592 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (34377064920064 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (33053765335552 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (15595066932224 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (2872658183680 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DE8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DE9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DE9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DE9 t = (-1 : ℝ) * ((100000000000000 : ℝ) + ((142824010956800 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (967680502312960 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (2297924403061760 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (2520509871695360 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1292208151144960 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (244086618521600 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DE9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DC1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DC1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DC1 t = (-1 : ℝ) * ((7000000000000 : ℝ) + ((7952985273408 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (73471634273136 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (232200170101752 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (334508044587720 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (227127075983688 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (59364502564992 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DC1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DW1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DW1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DW1 t = (-1 : ℝ) * ((400000000000 : ℝ) + ((563668512768 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (2600364045312 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (3368804428800 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (1372177069056 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DW1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DC2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DC2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DC2 t = (-1 : ℝ) * ((300000000000000000000 : ℝ) + ((322299756846058045440 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 8 + (3147428504934612467712 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 7 + (12749782683136124829696 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 6 + (28377254470687940861952 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 5 + (38275333238639304594432 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 4 + (32195200424832514085376 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 3 + (16534761063648129864192 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 2 + (4743480904325300123136 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 1 + (581229661698806678016 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DC2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DW2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DW2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DW2 t = (-1 : ℝ) * ((200000000000 : ℝ) + ((260668983296 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (1502270724608 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (2899142605056 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (2349089050112 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (692611943168 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DW2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DC3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DC3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DC3 t = (1 : ℝ) * ((90000000000000000000 : ℝ) + ((102185140853409726464 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 7 + (1060171981972410466304 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 6 + (4292011576569133962240 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 5 + (9082117578239637442048 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 4 + (11058761236910175634432 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 3 + (7842827240947201108992 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 2 + (3024049407408927520256 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 1 + (491865512620155266048 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DC3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DW3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DW3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DW3 t = (1 : ℝ) * ((8000000000000 : ℝ) + ((8366154526720 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (40559003864064 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (53654579054592 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (22148380791808 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DW3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DL1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DL1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DL1 t = (1 : ℝ) * ((6000 : ℝ) + ((6288 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (9744 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DL1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DL2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DL2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DL2 t = (1 : ℝ) * ((2000 : ℝ) + ((2224 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (4336 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DL2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12DL3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s12DL3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s12DL3 t = (1 : ℝ) * ((100000 : ℝ) + ((104544 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (169824 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s12DL3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s12D_cont : ContinuousOn s12Dv (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s12Dn0 s12Dd0 (by unfold s12Dn0; fun_prop) (by unfold s12Dd0; fun_prop) s12Dd0_ne
  · exact cdiv s12Dn1 s12Dd0 (by unfold s12Dn1; fun_prop) (by unfold s12Dd0; fun_prop) s12Dd0_ne
  · exact cdiv s12Dn2 s12Dd0 (by unfold s12Dn2; fun_prop) (by unfold s12Dd0; fun_prop) s12Dd0_ne
  · exact cdiv s12Dn3 s12Dd1 (by unfold s12Dn3; fun_prop) (by unfold s12Dd1; fun_prop) s12Dd1_ne
  · exact cdiv s12Dn4 s12Dd1 (by unfold s12Dn4; fun_prop) (by unfold s12Dd1; fun_prop) s12Dd1_ne
  · exact cdiv s12Dn5 s12Dd1 (by unfold s12Dn5; fun_prop) (by unfold s12Dd1; fun_prop) s12Dd1_ne
  · exact cdiv s12Dn6 s12Dd2 (by unfold s12Dn6; fun_prop) (by unfold s12Dd2; fun_prop) s12Dd2_ne
  · exact cdiv s12Dn7 s12Dd2 (by unfold s12Dn7; fun_prop) (by unfold s12Dd2; fun_prop) s12Dd2_ne
  · exact cdiv s12Dn8 s12Dd2 (by unfold s12Dn8; fun_prop) (by unfold s12Dd2; fun_prop) s12Dd2_ne
  · exact cdiv s12Dn9 s12Dd3 (by unfold s12Dn9; fun_prop) (by unfold s12Dd3; fun_prop) s12Dd3_ne
  · exact cdiv s12Dn10 s12Dd3 (by unfold s12Dn10; fun_prop) (by unfold s12Dd3; fun_prop) s12Dd3_ne
  · exact cdiv s12Dn11 s12Dd3 (by unfold s12Dn11; fun_prop) (by unfold s12Dd3; fun_prop) s12Dd3_ne
  · exact cdiv s12Dn12 s12Dd4 (by unfold s12Dn12; fun_prop) (by unfold s12Dd4; fun_prop) s12Dd4_ne
  · exact cdiv s12Dn13 s12Dd4 (by unfold s12Dn13; fun_prop) (by unfold s12Dd4; fun_prop) s12Dd4_ne
  · exact cdiv s12Dn14 s12Dd4 (by unfold s12Dn14; fun_prop) (by unfold s12Dd4; fun_prop) s12Dd4_ne
set_option maxHeartbeats 2000000 in
lemma s12D_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s12Dv t) ∈ valid := by
  have hd0 := s12Dd0_ne t h0 h1
  have hd1 := s12Dd1_ne t h0 h1
  have hd2 := s12Dd2_ne t h0 h1
  have hd3 := s12Dd3_ne t h0 h1
  have hd4 := s12Dd4_ne t h0 h1
  have e0 : s12Dv t 0 = s12Dn0 t / s12Dd0 t := rfl
  have e1 : s12Dv t 1 = s12Dn1 t / s12Dd0 t := rfl
  have e2 : s12Dv t 2 = s12Dn2 t / s12Dd0 t := rfl
  have e3 : s12Dv t 3 = s12Dn3 t / s12Dd1 t := rfl
  have e4 : s12Dv t 4 = s12Dn4 t / s12Dd1 t := rfl
  have e5 : s12Dv t 5 = s12Dn5 t / s12Dd1 t := rfl
  have e6 : s12Dv t 6 = s12Dn6 t / s12Dd2 t := rfl
  have e7 : s12Dv t 7 = s12Dn7 t / s12Dd2 t := rfl
  have e8 : s12Dv t 8 = s12Dn8 t / s12Dd2 t := rfl
  have e9 : s12Dv t 9 = s12Dn9 t / s12Dd3 t := rfl
  have e10 : s12Dv t 10 = s12Dn10 t / s12Dd3 t := rfl
  have e11 : s12Dv t 11 = s12Dn11 t / s12Dd3 t := rfl
  have e12 : s12Dv t 12 = s12Dn12 t / s12Dd4 t := rfl
  have e13 : s12Dv t 13 = s12Dn13 t / s12Dd4 t := rfl
  have e14 : s12Dv t 14 = s12Dn14 t / s12Dd4 t := rfl
  refine d2_valid _ (12288 + 3456 * t) ((-28928)) ((-8960) + 6912 * t) (904 + (-1017) * t) (4224 + 2112 * t) (13696 + 768 * t) (7808 + (-3264) * t) (1188 + (-297) * t ^ 2) (204544 + 65280 * t) (491776) ((-161024) + 130560 * t) ((-12580) + 16527 * t + (-5130) * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s12Dd0, s12Dn0, s12Dn1, s12Dn2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s12Dd2, s12Dn6, s12Dn7, s12Dn8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s12Dd2, s12Dn6, s12Dn7, s12Dn8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s12Dd1, s12Dn3, s12Dn4, s12Dn5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s12Dd3, s12Dn9, s12Dn10, s12Dn11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s12Dd0, s12Dn0, s12Dn1, s12Dn2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s12Dd3, s12Dn9, s12Dn10, s12Dn11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s12Dd3, s12Dn9, s12Dn10, s12Dn11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s12Dd1, s12Dn3, s12Dn4, s12Dn5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s12Dd4, s12Dn12, s12Dn13, s12Dn14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s12Dd0, s12Dn0, s12Dn1, s12Dn2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s12Dd2, s12Dn6, s12Dn7, s12Dn8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s12Dd1, s12Dn3, s12Dn4, s12Dn5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s12Dd4, s12Dn12, s12Dn13, s12Dn14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s12Dd4, s12Dn12, s12Dn13, s12Dn14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (12288 + 3456 * t) + (0 : ℝ) * ((-28928)) + (0 : ℝ) * ((-8960) + 6912 * t) = s12DL1 t := by
      unfold s12DL1
      ring
    rw [key]
    exact s12DL1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (4224 + 2112 * t) + (0 : ℝ) * (13696 + 768 * t) + (0 : ℝ) * (7808 + (-3264) * t) = s12DL2 t := by
      unfold s12DL2
      ring
    rw [key]
    exact s12DL2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (204544 + 65280 * t) + (0 : ℝ) * (491776) + (0 : ℝ) * ((-161024) + 130560 * t) = s12DL3 t := by
      unfold s12DL3
      ring
    rw [key]
    exact s12DL3_ne t h0 h1
  · refine ⟨(1), (0), (1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s12DE1 t / (s12Dd0 t * s12Dd2 t)) ?_ (div_ne_zero (s12DE1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s12Dd0, s12Dd2, s12Dn0, s12Dn1, s12Dn2, s12Dn6, s12Dn7, s12Dn8, s12DE1]
    ring
  · refine ⟨(1), (0), (-2), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s12DE2 t / (s12Dd0 t * s12Dd3 t)) ?_ (div_ne_zero (s12DE2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s12Dd0, s12Dd3, s12Dn0, s12Dn1, s12Dn2, s12Dn9, s12Dn10, s12Dn11, s12DE2]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s12DE3 t / (s12Dd0 t * s12Dd4 t)) ?_ (div_ne_zero (s12DE3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s12Dd0, s12Dd4, s12Dn0, s12Dn1, s12Dn2, s12Dn12, s12Dn13, s12Dn14, s12DE3]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s12DE4 t / (s12Dd1 t * s12Dd2 t)) ?_ (div_ne_zero (s12DE4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s12Dd1, s12Dd2, s12Dn3, s12Dn4, s12Dn5, s12Dn6, s12Dn7, s12Dn8, s12DE4]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s12DE5 t / (s12Dd1 t * s12Dd3 t)) ?_ (div_ne_zero (s12DE5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s12Dd1, s12Dd3, s12Dn3, s12Dn4, s12Dn5, s12Dn9, s12Dn10, s12Dn11, s12DE5]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s12DE6 t / (s12Dd1 t * s12Dd4 t)) ?_ (div_ne_zero (s12DE6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s12Dd1, s12Dd4, s12Dn3, s12Dn4, s12Dn5, s12Dn12, s12Dn13, s12Dn14, s12DE6]
    ring
  · refine ⟨(1), (0), (1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s12DE7 t / (s12Dd2 t * s12Dd2 t)) ?_ (div_ne_zero (s12DE7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s12Dd2, s12Dn6, s12Dn7, s12Dn8, s12DE7]
    ring
  · refine ⟨(0), (1), (-2), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s12DE8 t / (s12Dd3 t * s12Dd3 t)) ?_ (div_ne_zero (s12DE8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s12Dd3, s12Dn9, s12Dn10, s12Dn11, s12DE8]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s12DE9 t / (s12Dd4 t * s12Dd4 t)) ?_ (div_ne_zero (s12DE9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s12Dd4, s12Dn12, s12Dn13, s12Dn14, s12DE9]
    ring
  · refine ⟨1, 2, 3, 4, (1), (-1), (0), ?_, ?_⟩
    · have key : crs ![(s12Dn6 t / s12Dd2 t), (s12Dn7 t / s12Dd2 t), (s12Dn8 t / s12Dd2 t)] ![-(s12Dn6 t / s12Dd2 t), (s12Dn7 t / s12Dd2 t), -(s12Dn8 t / s12Dd2 t)] ![(s12Dn3 t / s12Dd1 t), (s12Dn4 t / s12Dd1 t), (s12Dn5 t / s12Dd1 t)] (1) (-1) (0) = s12DC1 t / (s12Dd1 t * s12Dd2 t) := by
        simp [crs]
        field_simp
        simp only [s12Dd1, s12Dd2, s12Dn3, s12Dn4, s12Dn5, s12Dn6, s12Dn7, s12Dn8, s12DC1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s12DC1_ne t h0 h1) (mul_ne_zero (hd1) hd2))
    · have key : (12288 + 3456 * t) * -(s12Dn3 t / s12Dd1 t) + ((-28928)) * (s12Dn4 t / s12Dd1 t) + ((-8960) + 6912 * t) * -(s12Dn5 t / s12Dd1 t) - (904 + (-1017) * t) = s12DW1 t / s12Dd1 t := by
        field_simp
        simp only [s12Dd1, s12Dn3, s12Dn4, s12Dn5, s12DW1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s12DW1_ne t h0 h1) hd1)
  · refine ⟨1, 3, 4, 7, (0), (1), (1), ?_, ?_⟩
    · have key : crs ![(s12Dn9 t / s12Dd3 t), (s12Dn10 t / s12Dd3 t), (s12Dn11 t / s12Dd3 t)] ![(s12Dn3 t / s12Dd1 t), -(s12Dn4 t / s12Dd1 t), -(s12Dn5 t / s12Dd1 t)] ![(s12Dn12 t / s12Dd4 t), (s12Dn13 t / s12Dd4 t), (s12Dn14 t / s12Dd4 t)] (0) (1) (1) = s12DC2 t / (s12Dd1 t * s12Dd3 t * s12Dd4 t) := by
        simp [crs]
        field_simp
        simp only [s12Dd1, s12Dd3, s12Dd4, s12Dn3, s12Dn4, s12Dn5, s12Dn9, s12Dn10, s12Dn11, s12Dn12, s12Dn13, s12Dn14, s12DC2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s12DC2_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd3) hd4))
    · have key : (4224 + 2112 * t) * -(s12Dn3 t / s12Dd1 t) + (13696 + 768 * t) * -(s12Dn4 t / s12Dd1 t) + (7808 + (-3264) * t) * (s12Dn5 t / s12Dd1 t) - (1188 + (-297) * t ^ 2) = s12DW2 t / s12Dd1 t := by
        field_simp
        simp only [s12Dd1, s12Dn3, s12Dn4, s12Dn5, s12DW2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s12DW2_ne t h0 h1) hd1)
  · refine ⟨1, 2, 3, 1, (1), (1), (-1), ?_, ?_⟩
    · have key : crs ![(s12Dn6 t / s12Dd2 t), (s12Dn7 t / s12Dd2 t), (s12Dn8 t / s12Dd2 t)] ![-(s12Dn3 t / s12Dd1 t), (s12Dn4 t / s12Dd1 t), -(s12Dn5 t / s12Dd1 t)] ![-(s12Dn12 t / s12Dd4 t), -(s12Dn13 t / s12Dd4 t), (s12Dn14 t / s12Dd4 t)] (1) (1) (-1) = s12DC3 t / (s12Dd1 t * s12Dd2 t * s12Dd4 t) := by
        simp [crs]
        field_simp
        simp only [s12Dd1, s12Dd2, s12Dd4, s12Dn3, s12Dn4, s12Dn5, s12Dn6, s12Dn7, s12Dn8, s12Dn12, s12Dn13, s12Dn14, s12DC3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s12DC3_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd4))
    · have key : (204544 + 65280 * t) * (s12Dn3 t / s12Dd1 t) + (491776) * (s12Dn4 t / s12Dd1 t) + ((-161024) + 130560 * t) * (s12Dn5 t / s12Dd1 t) - ((-12580) + 16527 * t + (-5130) * t ^ 2) = s12DW3 t / s12Dd1 t := by
        field_simp
        simp only [s12Dd1, s12Dn3, s12Dn4, s12Dn5, s12DW3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s12DW3_ne t h0 h1) hd1)
lemma s12D_joined : JoinedIn valid (Kv (s12Dv 0)) (Kv (s12Dv 1)) :=
  piece s12Dv s12D_cont (fun t ht => s12D_valid t ht.1 ht.2)
lemma s12D_e0 : s12Dv 0 = ![1675739 / 14997440, -1601429 / 59989760, 1662083 / 11997952, 53737 / 5344, 121805 / 21376, -100627 / 21376, -1435 / 8384, -1 / 32, -123 / 524, 9 / 32, 19459 / 100736, -34133 / 100736, -32657 / 83200, 13583 / 83200, 5 / 64] := by
  unfold s12Dv
  norm_num [s12Dn0, s12Dn1, s12Dn2, s12Dn3, s12Dn4, s12Dn5, s12Dn6, s12Dn7, s12Dn8, s12Dn9, s12Dn10, s12Dn11, s12Dn12, s12Dn13, s12Dn14, s12Dd0, s12Dd1, s12Dd2, s12Dd3, s12Dd4]
lemma s12D_e1 : s12Dv 1 = ![68047 / 4405312, -567049 / 9956005120, 7697219 / 44053120, 117575 / 7616, 30644273 / 3442432, -106711 / 15232, -194 / 2227, 1 / 256, -11931 / 17816, 9 / 64, 165217 / 1591040, -2327 / 7040, -48589 / 108800, 1506259 / 6147200, 169 / 4352] := by
  unfold s12Dv
  norm_num [s12Dn0, s12Dn1, s12Dn2, s12Dn3, s12Dn4, s12Dn5, s12Dn6, s12Dn7, s12Dn8, s12Dn9, s12Dn10, s12Dn11, s12Dn12, s12Dn13, s12Dn14, s12Dd0, s12Dd1, s12Dd2, s12Dd3, s12Dd4]
lemma s12D_J : JoinedIn valid (Kv ![1675739 / 14997440, -1601429 / 59989760, 1662083 / 11997952, 53737 / 5344, 121805 / 21376, -100627 / 21376, -1435 / 8384, -1 / 32, -123 / 524, 9 / 32, 19459 / 100736, -34133 / 100736, -32657 / 83200, 13583 / 83200, 5 / 64]) (Kv ![68047 / 4405312, -567049 / 9956005120, 7697219 / 44053120, 117575 / 7616, 30644273 / 3442432, -106711 / 15232, -194 / 2227, 1 / 256, -11931 / 17816, 9 / 64, 165217 / 1591040, -2327 / 7040, -48589 / 108800, 1506259 / 6147200, 169 / 4352]) := by
  have h := s12D_joined
  rw [s12D_e0, s12D_e1] at h
  exact h

noncomputable def s13d0 (t : ℝ) : ℝ := 9956005120 + (-326195456) * t + 5043968 * t ^ 2 + (-47872) * t ^ 3
noncomputable def s13d1 (t : ℝ) : ℝ := 3442432 + 113730816 * t + (-10840832) * t ^ 2 + 30464 * t ^ 3
noncomputable def s13d2 (t : ℝ) : ℝ := 570112 + 95744 * t + 13056 * t ^ 2
noncomputable def s13d3 (t : ℝ) : ℝ := 1591040 + (-144640) * t
noncomputable def s13d4 (t : ℝ) : ℝ := 12294400 + (-60928) * t + 4352 * t ^ 2
noncomputable def s13n0 (t : ℝ) : ℝ := 153786220 + 50880416 * t + (-2122864) * t ^ 2 + 41760 * t ^ 3 + 68 * t ^ 4
noncomputable def s13n1 (t : ℝ) : ℝ := (-567049) + (-24690406) * t + (-27276) * t ^ 2 + 13494 * t ^ 3 + (-283) * t ^ 4
noncomputable def s13n2 (t : ℝ) : ℝ := 1739571494 + (-73714620) * t + 2016400 * t ^ 2 + (-4532) * t ^ 3 + (-102) * t ^ 4
noncomputable def s13n3 (t : ℝ) : ℝ := 53143900 + (-24972416) * t + 2337472 * t ^ 2 + (-45024) * t ^ 3 + 68 * t ^ 4
noncomputable def s13n4 (t : ℝ) : ℝ := 30644273 + (-12381662) * t + 1163696 * t ^ 2 + (-30130) * t ^ 3 + 143 * t ^ 4
noncomputable def s13n5 (t : ℝ) : ℝ := (-24116686) + (-17949120) * t + 1584740 * t ^ 2 + 42928 * t ^ 3 + (-102) * t ^ 4
noncomputable def s13n6 (t : ℝ) : ℝ := (-49664) + 18176 * t + 2216 * t ^ 2 + (-104) * t ^ 3
noncomputable def s13n7 (t : ℝ) : ℝ := 2227 + (-1853) * t + (-323) * t ^ 2 + (-51) * t ^ 3
noncomputable def s13n8 (t : ℝ) : ℝ := (-381792) + 196764 * t + (-10968) * t ^ 2 + 156 * t ^ 3
noncomputable def s13n9 (t : ℝ) : ℝ := 223740 + (-32770) * t + 1130 * t ^ 2
noncomputable def s13n10 (t : ℝ) : ℝ := 165217 + (-27571) * t + 1083 * t ^ 2 + (-9) * t ^ 3
noncomputable def s13n11 (t : ℝ) : ℝ := (-525902) + 65540 * t + (-678) * t ^ 2
noncomputable def s13n12 (t : ℝ) : ℝ := (-5490557) + 583305 * t + (-12755) * t ^ 2 + 71 * t ^ 3
noncomputable def s13n13 (t : ℝ) : ℝ := 3012518 + (-293384) * t + 4402 * t ^ 2
noncomputable def s13n14 (t : ℝ) : ℝ := 477425 + 96509 * t + (-321) * t ^ 2 + 35 * t ^ 3
noncomputable def s13v (t : ℝ) : Fin 15 → ℝ := ![s13n0 t / s13d0 t, s13n1 t / s13d0 t, s13n2 t / s13d0 t, s13n3 t / s13d1 t, s13n4 t / s13d1 t, s13n5 t / s13d1 t, s13n6 t / s13d2 t, s13n7 t / s13d2 t, s13n8 t / s13d2 t, s13n9 t / s13d3 t, s13n10 t / s13d3 t, s13n11 t / s13d3 t, s13n12 t / s13d4 t, s13n13 t / s13d4 t, s13n14 t / s13d4 t]
noncomputable def s13E1 (t : ℝ) : ℝ := 4792873690362368 + (-1958994263284736) * t + 192110420176384 * t ^ 2 + (-6913540651008) * t ^ 3 + 141462273536 * t ^ 4 + (-1380854784) * t ^ 5 + 6136320 * t ^ 6
noncomputable def s13E2 (t : ℝ) : ℝ := 8003610834432000 + (-1192957948163072) * t + 44651910209536 * t ^ 2 + (-875780851712) * t ^ 3 + 7050563584 * t ^ 4 + (-17703936) * t ^ 5
noncomputable def s13E3 (t : ℝ) : ℝ := 143109061972957440 + (-17564499132824064) * t + 786404131506944 * t ^ 2 + (-17536712088576) * t ^ 3 + 249613864704 * t ^ 4 + (-1868966400) * t ^ 5 + 8621312 * t ^ 6
noncomputable def s13E4 (t : ℝ) : ℝ := 60254020347904 + 95837789325312 * t + (-48450108399616) * t ^ 2 + 6824642973696 * t ^ 3 + (-343813117952) * t ^ 4 + 3562825728 * t ^ 5 + (-9121792) * t ^ 6
noncomputable def s13E5 (t : ℝ) : ℝ := 131971376746496 + (-115579630813440) * t + 22045022735104 * t ^ 2 + (-1543633103360) * t ^ 3 + 38058550784 * t ^ 4 + (-195503360) * t ^ 5 + 274176 * t ^ 6
noncomputable def s13E6 (t : ℝ) : ℝ := 1354253252870400 + 664266812608512 * t + (-172413919553280) * t ^ 2 + 11129229883392 * t ^ 3 + (-211796090112) * t ^ 4 + 1148614656 * t ^ 5 + (-1867008) * t ^ 6
noncomputable def s13E7 (t : ℝ) : ℝ := (-435328401408) + 151246448640 * t + 15202615296 * t ^ 2 + 3215536128 * t ^ 3 + (-256524288) * t ^ 4 + 4073472 * t ^ 5
noncomputable def s13E8 (t : ℝ) : ℝ := (-1673462236160) + 360686453760 * t + (-21116861440) * t ^ 2 + 196131840 * t ^ 3
noncomputable def s13E9 (t : ℝ) : ℝ := (-344086618521600) + 37604708488192 * t + (-1035209787392) * t ^ 2 + 19844354048 * t ^ 3 + (-277657600) * t ^ 4 + 1235968 * t ^ 5
noncomputable def s13C1 (t : ℝ) : ℝ := (-344492461184) + 217145563024 * t + (-30851024952) * t ^ 2 + 1574521760 * t ^ 3 + (-39766096) * t ^ 4 + 570576 * t ^ 5 + (-2808) * t ^ 6
noncomputable def s13W1 (t : ℝ) : ℝ := (-173177949312) + 18062916864 * t + (-568817152) * t ^ 2 + 5534464 * t ^ 3 + (-36224) * t ^ 4
noncomputable def s13C2 (t : ℝ) : ℝ := (-10919789685350) + 2367786225272 * t + (-157300777598) * t ^ 2 + 3602935696 * t ^ 3 + (-34141202) * t ^ 4 + 60792 * t ^ 5 + 630 * t ^ 6
noncomputable def s13W2 (t : ℝ) : ℝ := (-182969918208) + 15586539520 * t + (-174728704) * t ^ 2 + (-882688) * t ^ 3 + 26880 * t ^ 4
noncomputable def s13C3 (t : ℝ) : ℝ := (-6869311175650) + 3913239764068 * t + (-552544166342) * t ^ 2 + 28861636216 * t ^ 3 + (-536358670) * t ^ 4 + 3488804 * t ^ 5 + (-7242) * t ^ 6
noncomputable def s13W3 (t : ℝ) : ℝ := 2992056654336 + (-304743769088) * t + 7703666688 * t ^ 2 + (-38976512) * t ^ 3 + 304640 * t ^ 4
noncomputable def s13L1 (t : ℝ) : ℝ := 15744 + (-384) * t
noncomputable def s13L2 (t : ℝ) : ℝ := 12672 + 128 * t
noncomputable def s13L3 (t : ℝ) : ℝ := 269824
lemma s13d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13d0 t = (1 : ℝ) * ((4000000000 : ℝ) + ((5956005120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (17541819904 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (17220668416 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (5634805760 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13d1 t = (1 : ℝ) * ((1000000 : ℝ) + ((2442432 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (121058112 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (223948096 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (105362880 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13d2 t = (1 : ℝ) * ((200000 : ℝ) + ((370112 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (835968 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (478912 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13d3 t = (1 : ℝ) * ((700000 : ℝ) + ((891040 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (746400 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13d4 t = (1 : ℝ) * ((6000000 : ℝ) + ((6294400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (12527872 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (6237824 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13E1 t = (1 : ℝ) * ((1000000000000000 : ℝ) + ((3792873690362368 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (20798247878889472 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (47290244459188224 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (57029059314454528 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (38435226083966976 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (13710253428195328 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (2019216394158080 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13E2 t = (1 : ℝ) * ((3000000000000000 : ℝ) + ((5003610834432000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (23825096223996928 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (45308928461877248 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (43011440605118464 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (20378433598996480 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (3854436048486400 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13E3 t = (1 : ℝ) * ((60000000000000000 : ℝ) + ((83109061972957440 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (481089872704920576 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1159599838061748224 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1489664327944847360 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1075657002532761600 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (413925379922149376 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (66313678013071360 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13E4 t = (1 : ℝ) * ((30000000000000 : ℝ) + ((30254020347904 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (277361911412736 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (884549143445504 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1376482509586432 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1141617663877120 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (486702500626432 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (84126084833280 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13E5 t = (1 : ℝ) * ((10000000000000 : ℝ) + ((121971376746496 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (616248629665536 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (1273717519865344 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1370267684632576 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (801451638714368 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (237555219640320 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (26930998886400 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13E6 t = (1 : ℝ) * ((600000000000000 : ℝ) + ((754253252870400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (5189786329830912 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (14462718936545280 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (21049206735163392 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (16955159295381504 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (7190163148136448 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (1257024726466560 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13E7 t = (-1 : ℝ) * ((100000000000 : ℝ) + ((335328401408 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (1525395558400 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (2733095604224 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (2396981940224 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1019873818624 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (165916252160 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13E8 t = (-1 : ℝ) * ((600000000000 : ℝ) + ((1073462236160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (2859700254720 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (2520130662400 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (733696512000 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13E9 t = (-1 : ℝ) * ((100000000000000 : ℝ) + ((244086618521600 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (1182828384119808 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (2291482561050624 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (2218323719294976 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (1073080476966912 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (207497551888384 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13C1 t = (-1 : ℝ) * ((70000000000 : ℝ) + ((274492461184 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (1429809204080 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (3062510127592 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (3440223171488 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (2126353638048 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (679986448128 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (86662599680 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13W1 t = (-1 : ℝ) * ((70000000000 : ℝ) + ((103177949312 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (394648880384 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (565447762432 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (359655146496 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (85678351360 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13C2 t = (-1 : ℝ) * ((4000000000000 : ℝ) + ((6919789685350 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (39150951886828 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (92115214931488 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (115343531628976 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (81052013027232 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (30298269510656 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (4705735381760 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13W2 t = (-1 : ℝ) * ((80000000000 : ℝ) + ((102969918208 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (396293133312 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (571234619392 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (365470394368 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (87558963200 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13C3 t = (-1 : ℝ) * ((1000000000000 : ℝ) + ((5869311175650 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (31302627289832 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (69026012980752 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (80435140901472 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (52136486442144 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (17774329218816 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (2480286818816 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13W3 t = (1 : ℝ) * ((1000000000000 : ℝ) + ((1992056654336 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (7663482848256 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (11045812285440 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (7069363666944 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (1694977880064 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13L1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13L1 t = (1 : ℝ) * ((7000 : ℝ) + ((8744 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (8360 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13L1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s13L2 t = (1 : ℝ) * ((6000 : ℝ) + ((6672 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (6800 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s13L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s13L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s13L3 t ≠ 0 := by
  unfold s13L3
  norm_num
lemma s13_cont : ContinuousOn s13v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s13n0 s13d0 (by unfold s13n0; fun_prop) (by unfold s13d0; fun_prop) s13d0_ne
  · exact cdiv s13n1 s13d0 (by unfold s13n1; fun_prop) (by unfold s13d0; fun_prop) s13d0_ne
  · exact cdiv s13n2 s13d0 (by unfold s13n2; fun_prop) (by unfold s13d0; fun_prop) s13d0_ne
  · exact cdiv s13n3 s13d1 (by unfold s13n3; fun_prop) (by unfold s13d1; fun_prop) s13d1_ne
  · exact cdiv s13n4 s13d1 (by unfold s13n4; fun_prop) (by unfold s13d1; fun_prop) s13d1_ne
  · exact cdiv s13n5 s13d1 (by unfold s13n5; fun_prop) (by unfold s13d1; fun_prop) s13d1_ne
  · exact cdiv s13n6 s13d2 (by unfold s13n6; fun_prop) (by unfold s13d2; fun_prop) s13d2_ne
  · exact cdiv s13n7 s13d2 (by unfold s13n7; fun_prop) (by unfold s13d2; fun_prop) s13d2_ne
  · exact cdiv s13n8 s13d2 (by unfold s13n8; fun_prop) (by unfold s13d2; fun_prop) s13d2_ne
  · exact cdiv s13n9 s13d3 (by unfold s13n9; fun_prop) (by unfold s13d3; fun_prop) s13d3_ne
  · exact cdiv s13n10 s13d3 (by unfold s13n10; fun_prop) (by unfold s13d3; fun_prop) s13d3_ne
  · exact cdiv s13n11 s13d3 (by unfold s13n11; fun_prop) (by unfold s13d3; fun_prop) s13d3_ne
  · exact cdiv s13n12 s13d4 (by unfold s13n12; fun_prop) (by unfold s13d4; fun_prop) s13d4_ne
  · exact cdiv s13n13 s13d4 (by unfold s13n13; fun_prop) (by unfold s13d4; fun_prop) s13d4_ne
  · exact cdiv s13n14 s13d4 (by unfold s13n14; fun_prop) (by unfold s13d4; fun_prop) s13d4_ne
set_option maxHeartbeats 2000000 in
lemma s13_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s13v t) ∈ valid := by
  have hd0 := s13d0_ne t h0 h1
  have hd1 := s13d1_ne t h0 h1
  have hd2 := s13d2_ne t h0 h1
  have hd3 := s13d3_ne t h0 h1
  have hd4 := s13d4_ne t h0 h1
  have e0 : s13v t 0 = s13n0 t / s13d0 t := rfl
  have e1 : s13v t 1 = s13n1 t / s13d0 t := rfl
  have e2 : s13v t 2 = s13n2 t / s13d0 t := rfl
  have e3 : s13v t 3 = s13n3 t / s13d1 t := rfl
  have e4 : s13v t 4 = s13n4 t / s13d1 t := rfl
  have e5 : s13v t 5 = s13n5 t / s13d1 t := rfl
  have e6 : s13v t 6 = s13n6 t / s13d2 t := rfl
  have e7 : s13v t 7 = s13n7 t / s13d2 t := rfl
  have e8 : s13v t 8 = s13n8 t / s13d2 t := rfl
  have e9 : s13v t 9 = s13n9 t / s13d3 t := rfl
  have e10 : s13v t 10 = s13n10 t / s13d3 t := rfl
  have e11 : s13v t 11 = s13n11 t / s13d3 t := rfl
  have e12 : s13v t 12 = s13n12 t / s13d4 t := rfl
  have e13 : s13v t 13 = s13n13 t / s13d4 t := rfl
  have e14 : s13v t 14 = s13n14 t / s13d4 t := rfl
  refine d2_valid _ (15744 + (-384) * t) ((-28928)) ((-2048) + (-256) * t) ((-113) + 113 * t) (12672 + 128 * t) (28928) (9088 + (-384) * t) (1782 + (-81) * t + (-1) * t ^ 2) (269824) (491776 + (-4352) * t) ((-30464) + (-4352) * t) ((-1183) + (-414) * t + (-35) * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s13d0, s13n0, s13n1, s13n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s13d2, s13n6, s13n7, s13n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s13d2, s13n6, s13n7, s13n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s13d1, s13n3, s13n4, s13n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s13d3, s13n9, s13n10, s13n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s13d0, s13n0, s13n1, s13n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s13d3, s13n9, s13n10, s13n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s13d3, s13n9, s13n10, s13n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s13d1, s13n3, s13n4, s13n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s13d4, s13n12, s13n13, s13n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s13d0, s13n0, s13n1, s13n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s13d2, s13n6, s13n7, s13n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s13d1, s13n3, s13n4, s13n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s13d4, s13n12, s13n13, s13n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s13d4, s13n12, s13n13, s13n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (15744 + (-384) * t) + (0 : ℝ) * ((-28928)) + (0 : ℝ) * ((-2048) + (-256) * t) = s13L1 t := by
      unfold s13L1
      ring
    rw [key]
    exact s13L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (12672 + 128 * t) + (0 : ℝ) * (28928) + (0 : ℝ) * (9088 + (-384) * t) = s13L2 t := by
      unfold s13L2
      ring
    rw [key]
    exact s13L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (269824) + (0 : ℝ) * (491776 + (-4352) * t) + (0 : ℝ) * ((-30464) + (-4352) * t) = s13L3 t := by
      unfold s13L3
      ring
    rw [key]
    exact s13L3_ne t h0 h1
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s13E1 t / (s13d0 t * s13d2 t)) ?_ (div_ne_zero (s13E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s13d0, s13d2, s13n0, s13n1, s13n2, s13n6, s13n7, s13n8, s13E1]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s13E2 t / (s13d0 t * s13d3 t)) ?_ (div_ne_zero (s13E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s13d0, s13d3, s13n0, s13n1, s13n2, s13n9, s13n10, s13n11, s13E2]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s13E3 t / (s13d0 t * s13d4 t)) ?_ (div_ne_zero (s13E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s13d0, s13d4, s13n0, s13n1, s13n2, s13n12, s13n13, s13n14, s13E3]
    ring
  · refine ⟨(1), (0), (-2), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s13E4 t / (s13d1 t * s13d2 t)) ?_ (div_ne_zero (s13E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s13d1, s13d2, s13n3, s13n4, s13n5, s13n6, s13n7, s13n8, s13E4]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s13E5 t / (s13d1 t * s13d3 t)) ?_ (div_ne_zero (s13E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s13d1, s13d3, s13n3, s13n4, s13n5, s13n9, s13n10, s13n11, s13E5]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s13E6 t / (s13d1 t * s13d4 t)) ?_ (div_ne_zero (s13E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s13d1, s13d4, s13n3, s13n4, s13n5, s13n12, s13n13, s13n14, s13E6]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s13E7 t / (s13d2 t * s13d2 t)) ?_ (div_ne_zero (s13E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s13d2, s13n6, s13n7, s13n8, s13E7]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s13E8 t / (s13d3 t * s13d3 t)) ?_ (div_ne_zero (s13E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s13d3, s13n9, s13n10, s13n11, s13E8]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s13E9 t / (s13d4 t * s13d4 t)) ?_ (div_ne_zero (s13E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s13d4, s13n12, s13n13, s13n14, s13E9]
    ring
  · refine ⟨1, 2, 4, 16, (1), (-1), (0), ?_, ?_⟩
    · have key : crs ![(s13n6 t / s13d2 t), (s13n7 t / s13d2 t), (s13n8 t / s13d2 t)] ![-(s13n6 t / s13d2 t), (s13n7 t / s13d2 t), -(s13n8 t / s13d2 t)] ![(s13n9 t / s13d3 t), (s13n10 t / s13d3 t), (s13n11 t / s13d3 t)] (1) (-1) (0) = s13C1 t / (s13d2 t * s13d3 t) := by
        simp [crs]
        field_simp
        simp only [s13d2, s13d3, s13n6, s13n7, s13n8, s13n9, s13n10, s13n11, s13C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s13C1_ne t h0 h1) (mul_ne_zero (hd2) hd3))
    · have key : (15744 + (-384) * t) * (s13n12 t / s13d4 t) + ((-28928)) * (s13n13 t / s13d4 t) + ((-2048) + (-256) * t) * (s13n14 t / s13d4 t) - ((-113) + 113 * t) = s13W1 t / s13d4 t := by
        field_simp
        simp only [s13d4, s13n12, s13n13, s13n14, s13W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s13W1_ne t h0 h1) hd4)
  · refine ⟨1, 2, 4, 18, (1), (1), (0), ?_, ?_⟩
    · have key : crs ![(s13n9 t / s13d3 t), (s13n10 t / s13d3 t), (s13n11 t / s13d3 t)] ![(s13n9 t / s13d3 t), -(s13n10 t / s13d3 t), -(s13n11 t / s13d3 t)] ![(s13n12 t / s13d4 t), (s13n13 t / s13d4 t), (s13n14 t / s13d4 t)] (1) (1) (0) = s13C2 t / (s13d3 t * s13d4 t) := by
        simp [crs]
        field_simp
        simp only [s13d3, s13d4, s13n9, s13n10, s13n11, s13n12, s13n13, s13n14, s13C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s13C2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : (12672 + 128 * t) * (s13n12 t / s13d4 t) + (28928) * -(s13n13 t / s13d4 t) + (9088 + (-384) * t) * -(s13n14 t / s13d4 t) - (1782 + (-81) * t + (-1) * t ^ 2) = s13W2 t / s13d4 t := by
        field_simp
        simp only [s13d4, s13n12, s13n13, s13n14, s13W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s13W2_ne t h0 h1) hd4)
  · refine ⟨1, 3, 4, 19, (1), (1), (0), ?_, ?_⟩
    · have key : crs ![(s13n6 t / s13d2 t), (s13n7 t / s13d2 t), (s13n8 t / s13d2 t)] ![-(s13n12 t / s13d4 t), -(s13n13 t / s13d4 t), (s13n14 t / s13d4 t)] ![(s13n12 t / s13d4 t), (s13n13 t / s13d4 t), (s13n14 t / s13d4 t)] (1) (1) (0) = s13C3 t / (s13d2 t * s13d4 t) := by
        simp [crs]
        field_simp
        simp only [s13d2, s13d4, s13n6, s13n7, s13n8, s13n12, s13n13, s13n14, s13C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s13C3_ne t h0 h1) (mul_ne_zero (hd2) hd4))
    · have key : (269824) * -(s13n12 t / s13d4 t) + (491776 + (-4352) * t) * (s13n13 t / s13d4 t) + ((-30464) + (-4352) * t) * -(s13n14 t / s13d4 t) - ((-1183) + (-414) * t + (-35) * t ^ 2) = s13W3 t / s13d4 t := by
        field_simp
        simp only [s13d4, s13n12, s13n13, s13n14, s13W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s13W3_ne t h0 h1) hd4)
lemma s13_joined : JoinedIn valid (Kv (s13v 0)) (Kv (s13v 1)) :=
  piece s13v s13_cont (fun t ht => s13_valid t ht.1 ht.2)
lemma s13_e0 : s13v 0 = ![68047 / 4405312, -567049 / 9956005120, 7697219 / 44053120, 117575 / 7616, 30644273 / 3442432, -106711 / 15232, -194 / 2227, 1 / 256, -11931 / 17816, 9 / 64, 165217 / 1591040, -2327 / 7040, -48589 / 108800, 1506259 / 6147200, 169 / 4352] := by
  unfold s13v
  norm_num [s13n0, s13n1, s13n2, s13n3, s13n4, s13n5, s13n6, s13n7, s13n8, s13n9, s13n10, s13n11, s13n12, s13n13, s13n14, s13d0, s13d1, s13d2, s13d3, s13d4]
lemma s13_e1 : s13v 1 = ![245 / 11652, -163 / 62144, 32273 / 186432, 175 / 611, 7131 / 39104, -14867 / 39104, -9 / 208, 0, -15 / 52, 17 / 128, 867 / 9040, -51 / 160, -119 / 296, 527 / 2368, 3 / 64] := by
  unfold s13v
  norm_num [s13n0, s13n1, s13n2, s13n3, s13n4, s13n5, s13n6, s13n7, s13n8, s13n9, s13n10, s13n11, s13n12, s13n13, s13n14, s13d0, s13d1, s13d2, s13d3, s13d4]
lemma s13_J : JoinedIn valid (Kv ![68047 / 4405312, -567049 / 9956005120, 7697219 / 44053120, 117575 / 7616, 30644273 / 3442432, -106711 / 15232, -194 / 2227, 1 / 256, -11931 / 17816, 9 / 64, 165217 / 1591040, -2327 / 7040, -48589 / 108800, 1506259 / 6147200, 169 / 4352]) (Kv ![245 / 11652, -163 / 62144, 32273 / 186432, 175 / 611, 7131 / 39104, -14867 / 39104, -9 / 208, 0, -15 / 52, 17 / 128, 867 / 9040, -51 / 160, -119 / 296, 527 / 2368, 3 / 64]) := by
  have h := s13_joined
  rw [s13_e0, s13_e1] at h
  exact h

noncomputable def s14d0 (t : ℝ) : ℝ := 2267013120 + (-933695488) * t + (-62178304) * t ^ 2 + 961024 * t ^ 3
noncomputable def s14d1 (t : ℝ) : ℝ := 50053120 + (-34037760) * t + 6123520 * t ^ 2 + (-133120) * t ^ 3
noncomputable def s14d2 (t : ℝ) : ℝ := 319488 + 131072 * t + 20992 * t ^ 2
noncomputable def s14d3 (t : ℝ) : ℝ := 23142400 + (-7342080) * t + 151040 * t ^ 2
noncomputable def s14d4 (t : ℝ) : ℝ := 1439744 + (-423936) * t + 9728 * t ^ 2
noncomputable def s14n0 (t : ℝ) : ℝ := 47667200 + (-61241888) * t + 11948996 * t ^ 2 + 2469064 * t ^ 3 + (-40140) * t ^ 4
noncomputable def s14n1 (t : ℝ) : ℝ := (-5946240) + 15665168 * t + (-7413420) * t ^ 2 + 397054 * t ^ 3 + 72447 * t ^ 4
noncomputable def s14n2 (t : ℝ) : ℝ := 392439680 + (-116968816) * t + (-14331888) * t ^ 2 + 182800 * t ^ 3 + 4002 * t ^ 4
noncomputable def s14n3 (t : ℝ) : ℝ := 14336000 + 9132224 * t + 734696 * t ^ 2 + (-1514416) * t ^ 3 + 30291 * t ^ 4
noncomputable def s14n4 (t : ℝ) : ℝ := 9127680 + 4527328 * t + 601176 * t ^ 2 + (-767152) * t ^ 3 + (-17439) * t ^ 4
noncomputable def s14n5 (t : ℝ) : ℝ := (-19029760) + 3090144 * t + (-281184) * t ^ 2 + 346340 * t ^ 3 + (-11526) * t ^ 4
noncomputable def s14n6 (t : ℝ) : ℝ := (-13824) + (-3552) * t + 1324 * t ^ 2 + 4209 * t ^ 3
noncomputable def s14n7 (t : ℝ) : ℝ := 2496 * t + 1024 * t ^ 2 + 164 * t ^ 3
noncomputable def s14n8 (t : ℝ) : ℝ := (-92160) + (-87168) * t + (-48048) * t ^ 2 + (-2196) * t ^ 3
noncomputable def s14n9 (t : ℝ) : ℝ := 3073600 + (-2195520) * t + 407240 * t ^ 2 + (-7965) * t ^ 3
noncomputable def s14n10 (t : ℝ) : ℝ := 2219520 + (-1389376) * t + 157040 * t ^ 2 + 18444 * t ^ 3
noncomputable def s14n11 (t : ℝ) : ℝ := (-7376640) + 1759232 * t + 153440 * t ^ 2 + (-348) * t ^ 3
noncomputable def s14n12 (t : ℝ) : ℝ := (-578816) + 21864 * t + 85155 * t ^ 2 + (-1143) * t ^ 3
noncomputable def s14n13 (t : ℝ) : ℝ := 320416 + 5108 * t + (-47559) * t ^ 2 + (-1905) * t ^ 3
noncomputable def s14n14 (t : ℝ) : ℝ := 67488 + (-62052) * t + 12876 * t ^ 2 + (-285) * t ^ 3
noncomputable def s14v (t : ℝ) : Fin 15 → ℝ := ![s14n0 t / s14d0 t, s14n1 t / s14d0 t, s14n2 t / s14d0 t, s14n3 t / s14d1 t, s14n4 t / s14d1 t, s14n5 t / s14d1 t, s14n6 t / s14d2 t, s14n7 t / s14d2 t, s14n8 t / s14d2 t, s14n9 t / s14d3 t, s14n10 t / s14d3 t, s14n11 t / s14d3 t, s14n12 t / s14d4 t, s14n13 t / s14d4 t, s14n14 t / s14d4 t]
noncomputable def s14E1 (t : ℝ) : ℝ := 334307697623040 + 125629344120832 * t + 10134616473600 * t ^ 2 + (-49490746630144) * t ^ 3 + (-5229784342528) * t ^ 4 + (-86006386688) * t ^ 5 + 2194418688 * t ^ 6
noncomputable def s14E2 (t : ℝ) : ℝ := 25804935711948800 + (-16464000162856960) * t + 1422463732187136 * t ^ 2 + 352319675424768 * t ^ 3 + 4110844059648 * t ^ 4 + (-170870464512) * t ^ 5 + 938898432 * t ^ 6
noncomputable def s14E3 (t : ℝ) : ℝ := 3496572401745920 + (-1709434417971200) * t + (-445123093217280) * t ^ 2 + 200028836335616 * t ^ 3 + 11313457073152 * t ^ 4 + (-124145230336) * t ^ 5 + (-1119578112) * t ^ 6
noncomputable def s14E4 (t : ℝ) : ℝ := 25273596641280 + 10555663843328 * t + 2008305106944 * t ^ 2 + (-2335513755648) * t ^ 3 + 36041707520 * t ^ 4 + 360259584 * t ^ 5 + (-25188864) * t ^ 6
noncomputable def s14E5 (t : ℝ) : ℝ := 278068697497600 + 503443778437120 * t + (-248508615557120) * t ^ 2 + (-19206776586240) * t ^ 3 + 13674731479040 * t ^ 4 + (-428019855360) * t ^ 5 + 3336130560 * t ^ 6
noncomputable def s14E6 (t : ℝ) : ℝ := 102811057520640 + (-28840753758208) * t + (-5475036790784) * t ^ 2 + 732107513856 * t ^ 3 + 283576537088 * t ^ 4 + (-19438979072) * t ^ 5 + 300647424 * t ^ 6
noncomputable def s14E7 (t : ℝ) : ℝ := (-58888028160) + (-79857451008) * t + (-57421332480) * t ^ 2 + (-17658347520) * t ^ 3 + (-2592915456) * t ^ 4 + (-92196864) * t ^ 5
noncomputable def s14E8 (t : ℝ) : ℝ := (-341426307072000) + 189745463296000 * t + (-20959239864320) * t ^ 2 + (-1737815818240) * t ^ 3 + 51461242880 * t ^ 4 + (-105123840) * t ^ 5
noncomputable def s14E9 (t : ℝ) : ℝ := (-4256021479424) + 1364401340416 * t + 565849452544 * t ^ 2 + (-185070718976) * t ^ 3 + 4561898496 * t ^ 4 + (-7412736) * t ^ 5
noncomputable def s14C1 (t : ℝ) : ℝ := (-1179577221120) + (-232452685824) * t + 69541269504 * t ^ 2 + 287051242496 * t ^ 3 + (-60037327360) * t ^ 4 + (-4914576000) * t ^ 5 + (-37911744) * t ^ 6
noncomputable def s14W1 (t : ℝ) : ℝ := (-18315100160) + 434268160 * t + 2481384960 * t ^ 2 + 107768192 * t ^ 3 + (-2058048) * t ^ 4
noncomputable def s14C2 (t : ℝ) : ℝ := (-16387266600960) + 6497688424448 * t + 1168742248960 * t ^ 2 + (-357369392384) * t ^ 3 + (-40399587040) * t ^ 4 + (-700819152) * t ^ 5 + 11400480 * t ^ 6
noncomputable def s14W2 (t : ℝ) : ℝ := (-157702553600) + 10268196864 * t + 16856969216 * t ^ 2 + 1571521536 * t ^ 3 + (-17418240) * t ^ 4
noncomputable def s14C3 (t : ℝ) : ℝ := (-192680239104) + (-147394308096) * t + (-50025891456) * t ^ 2 + 21117589440 * t ^ 3 + 12176147496 * t ^ 4 + 488514276 * t ^ 5 + 2409444 * t ^ 6
noncomputable def s14W3 (t : ℝ) : ℝ := 74601463808 + (-1727725568) * t + (-9887588352) * t ^ 2 + (-466934784) * t ^ 3 + 9646080 * t ^ 4
noncomputable def s14L1 (t : ℝ) : ℝ := 15360 + 768 * t
noncomputable def s14L2 (t : ℝ) : ℝ := 102400 + 13824 * t
noncomputable def s14L3 (t : ℝ) : ℝ := 63488 + 2560 * t
lemma s14d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14d0 t = (1 : ℝ) * ((600000000 : ℝ) + ((1667013120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (4067343872 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (3071470080 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (672100352 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14d1 t = (1 : ℝ) * ((10000000 : ℝ) + ((40053120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (86121600 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (58207360 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (12005760 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14d2 t = (1 : ℝ) * ((100000 : ℝ) + ((219488 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (570048 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (371552 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14d3 t = (1 : ℝ) * ((7000000 : ℝ) + ((16142400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (24942720 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (8951360 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14d4 t = (1 : ℝ) * ((500000 : ℝ) + ((939744 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (1455552 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (525536 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14E1 t = (1 : ℝ) * ((100000000000000 : ℝ) + ((234307697623040 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (1531475529859072 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (4152896801423360 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (5933495112933376 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (4678014580162560 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1915513557274624 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (315267315276800 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14E2 t = (1 : ℝ) * ((5000000000000000 : ℝ) + ((20804935711948800 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (108365614108835840 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (231176498597134336 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (257500887214579712 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (157029886314119168 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (49264478230085632 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (6119659869197312 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14E3 t = (1 : ℝ) * ((700000000000000 : ℝ) + ((2796572401745920 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (15069999992504320 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (32956290843115520 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (37256640318672896 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (22794903253253120 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (7074359225673216 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (853231919157760 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14E4 t = (1 : ℝ) * ((10000000000000 : ℝ) + ((15273596641280 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (102197243691008 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (283890573942784 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (416726277931008 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (339739919134720 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (145519021899776 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (25538428614144 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14E5 t = (1 : ℝ) * ((100000000000000 : ℝ) + ((178068697497600 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (1571855963422720 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (4939740739092480 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (7582570495508480 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (6170470955212800 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (2560897728286720 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (427047131545600 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14E6 t = (1 : ℝ) * ((30000000000000 : ℝ) + ((72811057520640 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (408025591365632 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (942487057227776 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1146645573181440 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (773388003561472 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (273506465806336 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (39491812690944 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14E7 t = (-1 : ℝ) * ((20000000000 : ℝ) + ((38888028160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (274297591808 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (765731418112 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (1057947332608 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (724043552768 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (196510271488 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14E8 t = (-1 : ℝ) * ((80000000000000 : ℝ) + ((261426307072000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (1117386072064000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (1876240457400320 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (1540405826355200 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (614451572162560 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (94326543339520 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14E9 t = (-1 : ℝ) * ((1000000000000 : ℝ) + ((3256021479424 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (14915706056704 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (26536759980032 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (22861329113088 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (9490533217280 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (1506286919680 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14C1 t = (-1 : ℝ) * ((500000000000 : ℝ) + ((679577221120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (4309916012544 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (11286380476416 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (15350854960128 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (11299821157888 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (4225397181056 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (620427210048 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14W1 t = (-1 : ℝ) * ((7000000000 : ℝ) + ((11315100160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (44826132480 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (64106411520 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (38887058048 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (8293736896 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14C2 t = (-1 : ℝ) * ((4000000000000 : ℝ) + ((12387266600960 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (67825911181312 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (152151814643200 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (178450848171264 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (114932169040352 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (38313796658064 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (5119294325648 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14W2 t = (-1 : ℝ) * ((60000000000 : ℝ) + ((97702553600 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (380542017536 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (538553761792 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (324720163840 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (69023284224 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14C3 t = (-1 : ℝ) * ((90000000000 : ℝ) + ((102680239104 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (763475742720 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (2327201018496 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (3706533839424 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (3238773100440 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1464962963340 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (266315778000 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14W3 t = (1 : ℝ) * ((30000000000 : ℝ) + ((44601463808 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (176678129664 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (252538017792 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (152980567040 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (32528861184 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14L1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14L1 t = (1 : ℝ) * ((7000 : ℝ) + ((8360 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (9128 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14L1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14L2 t = (1 : ℝ) * ((50000 : ℝ) + ((52400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (66224 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s14L3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s14L3 t = (1 : ℝ) * ((30000 : ℝ) + ((33488 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (36048 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s14L3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s14_cont : ContinuousOn s14v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s14n0 s14d0 (by unfold s14n0; fun_prop) (by unfold s14d0; fun_prop) s14d0_ne
  · exact cdiv s14n1 s14d0 (by unfold s14n1; fun_prop) (by unfold s14d0; fun_prop) s14d0_ne
  · exact cdiv s14n2 s14d0 (by unfold s14n2; fun_prop) (by unfold s14d0; fun_prop) s14d0_ne
  · exact cdiv s14n3 s14d1 (by unfold s14n3; fun_prop) (by unfold s14d1; fun_prop) s14d1_ne
  · exact cdiv s14n4 s14d1 (by unfold s14n4; fun_prop) (by unfold s14d1; fun_prop) s14d1_ne
  · exact cdiv s14n5 s14d1 (by unfold s14n5; fun_prop) (by unfold s14d1; fun_prop) s14d1_ne
  · exact cdiv s14n6 s14d2 (by unfold s14n6; fun_prop) (by unfold s14d2; fun_prop) s14d2_ne
  · exact cdiv s14n7 s14d2 (by unfold s14n7; fun_prop) (by unfold s14d2; fun_prop) s14d2_ne
  · exact cdiv s14n8 s14d2 (by unfold s14n8; fun_prop) (by unfold s14d2; fun_prop) s14d2_ne
  · exact cdiv s14n9 s14d3 (by unfold s14n9; fun_prop) (by unfold s14d3; fun_prop) s14d3_ne
  · exact cdiv s14n10 s14d3 (by unfold s14n10; fun_prop) (by unfold s14d3; fun_prop) s14d3_ne
  · exact cdiv s14n11 s14d3 (by unfold s14n11; fun_prop) (by unfold s14d3; fun_prop) s14d3_ne
  · exact cdiv s14n12 s14d4 (by unfold s14n12; fun_prop) (by unfold s14d4; fun_prop) s14d4_ne
  · exact cdiv s14n13 s14d4 (by unfold s14n13; fun_prop) (by unfold s14d4; fun_prop) s14d4_ne
  · exact cdiv s14n14 s14d4 (by unfold s14n14; fun_prop) (by unfold s14d4; fun_prop) s14d4_ne
set_option maxHeartbeats 2000000 in
lemma s14_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s14v t) ∈ valid := by
  have hd0 := s14d0_ne t h0 h1
  have hd1 := s14d1_ne t h0 h1
  have hd2 := s14d2_ne t h0 h1
  have hd3 := s14d3_ne t h0 h1
  have hd4 := s14d4_ne t h0 h1
  have e0 : s14v t 0 = s14n0 t / s14d0 t := rfl
  have e1 : s14v t 1 = s14n1 t / s14d0 t := rfl
  have e2 : s14v t 2 = s14n2 t / s14d0 t := rfl
  have e3 : s14v t 3 = s14n3 t / s14d1 t := rfl
  have e4 : s14v t 4 = s14n4 t / s14d1 t := rfl
  have e5 : s14v t 5 = s14n5 t / s14d1 t := rfl
  have e6 : s14v t 6 = s14n6 t / s14d2 t := rfl
  have e7 : s14v t 7 = s14n7 t / s14d2 t := rfl
  have e8 : s14v t 8 = s14n8 t / s14d2 t := rfl
  have e9 : s14v t 9 = s14n9 t / s14d3 t := rfl
  have e10 : s14v t 10 = s14n10 t / s14d3 t := rfl
  have e11 : s14v t 11 = s14n11 t / s14d3 t := rfl
  have e12 : s14v t 12 = s14n12 t / s14d4 t := rfl
  have e13 : s14v t 13 = s14n13 t / s14d4 t := rfl
  have e14 : s14v t 14 = s14n14 t / s14d4 t := rfl
  refine d2_valid _ (15360 + 768 * t) ((-28928) + 384 * t) ((-2304) + 1472 * t) ((-226) * t + 3 * t ^ 2) (102400 + 13824 * t) (231424 + (-512) * t) (69632 + (-27136) * t) (13600 + (-3564) * t + (-729) * t ^ 2) (63488 + 2560 * t) (114688 + (-1536) * t) ((-8192) + 6656 * t) ((-384) + 552 * t + (-195) * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s14d0, s14n0, s14n1, s14n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s14d2, s14n6, s14n7, s14n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s14d2, s14n6, s14n7, s14n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s14d1, s14n3, s14n4, s14n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s14d3, s14n9, s14n10, s14n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s14d0, s14n0, s14n1, s14n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s14d3, s14n9, s14n10, s14n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s14d3, s14n9, s14n10, s14n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s14d1, s14n3, s14n4, s14n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s14d4, s14n12, s14n13, s14n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s14d0, s14n0, s14n1, s14n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s14d2, s14n6, s14n7, s14n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s14d1, s14n3, s14n4, s14n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s14d4, s14n12, s14n13, s14n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s14d4, s14n12, s14n13, s14n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (15360 + 768 * t) + (0 : ℝ) * ((-28928) + 384 * t) + (0 : ℝ) * ((-2304) + 1472 * t) = s14L1 t := by
      unfold s14L1
      ring
    rw [key]
    exact s14L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (102400 + 13824 * t) + (0 : ℝ) * (231424 + (-512) * t) + (0 : ℝ) * (69632 + (-27136) * t) = s14L2 t := by
      unfold s14L2
      ring
    rw [key]
    exact s14L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (63488 + 2560 * t) + (0 : ℝ) * (114688 + (-1536) * t) + (0 : ℝ) * ((-8192) + 6656 * t) = s14L3 t := by
      unfold s14L3
      ring
    rw [key]
    exact s14L3_ne t h0 h1
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s14E1 t / (s14d0 t * s14d2 t)) ?_ (div_ne_zero (s14E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s14d0, s14d2, s14n0, s14n1, s14n2, s14n6, s14n7, s14n8, s14E1]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s14E2 t / (s14d0 t * s14d3 t)) ?_ (div_ne_zero (s14E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s14d0, s14d3, s14n0, s14n1, s14n2, s14n9, s14n10, s14n11, s14E2]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s14E3 t / (s14d0 t * s14d4 t)) ?_ (div_ne_zero (s14E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s14d0, s14d4, s14n0, s14n1, s14n2, s14n12, s14n13, s14n14, s14E3]
    ring
  · refine ⟨(1), (0), (-2), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s14E4 t / (s14d1 t * s14d2 t)) ?_ (div_ne_zero (s14E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s14d1, s14d2, s14n3, s14n4, s14n5, s14n6, s14n7, s14n8, s14E4]
    ring
  · refine ⟨(1), (1), (0), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s14E5 t / (s14d1 t * s14d3 t)) ?_ (div_ne_zero (s14E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s14d1, s14d3, s14n3, s14n4, s14n5, s14n9, s14n10, s14n11, s14E5]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s14E6 t / (s14d1 t * s14d4 t)) ?_ (div_ne_zero (s14E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s14d1, s14d4, s14n3, s14n4, s14n5, s14n12, s14n13, s14n14, s14E6]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s14E7 t / (s14d2 t * s14d2 t)) ?_ (div_ne_zero (s14E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s14d2, s14n6, s14n7, s14n8, s14E7]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s14E8 t / (s14d3 t * s14d3 t)) ?_ (div_ne_zero (s14E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s14d3, s14n9, s14n10, s14n11, s14E8]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s14E9 t / (s14d4 t * s14d4 t)) ?_ (div_ne_zero (s14E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s14d4, s14n12, s14n13, s14n14, s14E9]
    ring
  · refine ⟨1, 2, 4, 16, (1), (-1), (0), ?_, ?_⟩
    · have key : crs ![(s14n6 t / s14d2 t), (s14n7 t / s14d2 t), (s14n8 t / s14d2 t)] ![-(s14n6 t / s14d2 t), (s14n7 t / s14d2 t), -(s14n8 t / s14d2 t)] ![(s14n9 t / s14d3 t), (s14n10 t / s14d3 t), (s14n11 t / s14d3 t)] (1) (-1) (0) = s14C1 t / (s14d2 t * s14d3 t) := by
        simp [crs]
        field_simp
        simp only [s14d2, s14d3, s14n6, s14n7, s14n8, s14n9, s14n10, s14n11, s14C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s14C1_ne t h0 h1) (mul_ne_zero (hd2) hd3))
    · have key : (15360 + 768 * t) * (s14n12 t / s14d4 t) + ((-28928) + 384 * t) * (s14n13 t / s14d4 t) + ((-2304) + 1472 * t) * (s14n14 t / s14d4 t) - ((-226) * t + 3 * t ^ 2) = s14W1 t / s14d4 t := by
        field_simp
        simp only [s14d4, s14n12, s14n13, s14n14, s14W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s14W1_ne t h0 h1) hd4)
  · refine ⟨1, 2, 4, 18, (1), (1), (0), ?_, ?_⟩
    · have key : crs ![(s14n9 t / s14d3 t), (s14n10 t / s14d3 t), (s14n11 t / s14d3 t)] ![(s14n9 t / s14d3 t), -(s14n10 t / s14d3 t), -(s14n11 t / s14d3 t)] ![(s14n12 t / s14d4 t), (s14n13 t / s14d4 t), (s14n14 t / s14d4 t)] (1) (1) (0) = s14C2 t / (s14d3 t * s14d4 t) := by
        simp [crs]
        field_simp
        simp only [s14d3, s14d4, s14n9, s14n10, s14n11, s14n12, s14n13, s14n14, s14C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s14C2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : (102400 + 13824 * t) * (s14n12 t / s14d4 t) + (231424 + (-512) * t) * -(s14n13 t / s14d4 t) + (69632 + (-27136) * t) * -(s14n14 t / s14d4 t) - (13600 + (-3564) * t + (-729) * t ^ 2) = s14W2 t / s14d4 t := by
        field_simp
        simp only [s14d4, s14n12, s14n13, s14n14, s14W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s14W2_ne t h0 h1) hd4)
  · refine ⟨1, 3, 4, 19, (1), (1), (0), ?_, ?_⟩
    · have key : crs ![(s14n6 t / s14d2 t), (s14n7 t / s14d2 t), (s14n8 t / s14d2 t)] ![-(s14n12 t / s14d4 t), -(s14n13 t / s14d4 t), (s14n14 t / s14d4 t)] ![(s14n12 t / s14d4 t), (s14n13 t / s14d4 t), (s14n14 t / s14d4 t)] (1) (1) (0) = s14C3 t / (s14d2 t * s14d4 t) := by
        simp [crs]
        field_simp
        simp only [s14d2, s14d4, s14n6, s14n7, s14n8, s14n12, s14n13, s14n14, s14C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s14C3_ne t h0 h1) (mul_ne_zero (hd2) hd4))
    · have key : (63488 + 2560 * t) * -(s14n12 t / s14d4 t) + (114688 + (-1536) * t) * (s14n13 t / s14d4 t) + ((-8192) + 6656 * t) * -(s14n14 t / s14d4 t) - ((-384) + 552 * t + (-195) * t ^ 2) = s14W3 t / s14d4 t := by
        field_simp
        simp only [s14d4, s14n12, s14n13, s14n14, s14W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s14W3_ne t h0 h1) hd4)
lemma s14_joined : JoinedIn valid (Kv (s14v 0)) (Kv (s14v 1)) :=
  piece s14v s14_cont (fun t ht => s14_valid t ht.1 ht.2)
lemma s14_e0 : s14v 0 = ![245 / 11652, -163 / 62144, 32273 / 186432, 175 / 611, 7131 / 39104, -14867 / 39104, -9 / 208, 0, -15 / 52, 17 / 128, 867 / 9040, -51 / 160, -119 / 296, 527 / 2368, 3 / 64] := by
  unfold s14v
  norm_num [s14n0, s14n1, s14n2, s14n3, s14n4, s14n5, s14n6, s14n7, s14n8, s14n9, s14n10, s14n11, s14n12, s14n13, s14n14, s14d0, s14d1, s14d2, s14d3, s14d4]
lemma s14_e1 : s14v 1 = ![25101 / 39753136, 2775009 / 1272100352, 130662889 / 636050176, 4543759 / 4401152, 13471593 / 22005760, -7942993 / 11002880, -11843 / 471552, 1 / 128, -19131 / 39296, 41 / 512, 251407 / 3987840, -1366079 / 3987840, -118235 / 256384, 69015 / 256384, 9 / 512] := by
  unfold s14v
  norm_num [s14n0, s14n1, s14n2, s14n3, s14n4, s14n5, s14n6, s14n7, s14n8, s14n9, s14n10, s14n11, s14n12, s14n13, s14n14, s14d0, s14d1, s14d2, s14d3, s14d4]
lemma s14_J : JoinedIn valid (Kv ![245 / 11652, -163 / 62144, 32273 / 186432, 175 / 611, 7131 / 39104, -14867 / 39104, -9 / 208, 0, -15 / 52, 17 / 128, 867 / 9040, -51 / 160, -119 / 296, 527 / 2368, 3 / 64]) (Kv ![25101 / 39753136, 2775009 / 1272100352, 130662889 / 636050176, 4543759 / 4401152, 13471593 / 22005760, -7942993 / 11002880, -11843 / 471552, 1 / 128, -19131 / 39296, 41 / 512, 251407 / 3987840, -1366079 / 3987840, -118235 / 256384, 69015 / 256384, 9 / 512]) := by
  have h := s14_joined
  rw [s14_e0, s14_e1] at h
  exact h

noncomputable def s15Ed0 (t : ℝ) : ℝ := 1302630760448 + 117558067200 * t + (-3870978048) * t ^ 2
noncomputable def s15Ed1 (t : ℝ) : ℝ := 1408368640 + 1505280 * t
noncomputable def s15Ed2 (t : ℝ) : ℝ := 15089664 + (-21504) * t
noncomputable def s15Ed3 (t : ℝ) : ℝ := 1020887040 + (-36556800) * t
noncomputable def s15Ed4 (t : ℝ) : ℝ := 262537216 + (-2064384) * t
noncomputable def s15En0 (t : ℝ) : ℝ := 822509568 + 4219366704 * t + (-16924291398) * t ^ 2 + 474728121 * t ^ 3
noncomputable def s15En1 (t : ℝ) : ℝ := 2841609216 + (-6787231920) * t + (-1559013498) * t ^ 2 + (-538036317) * t ^ 3
noncomputable def s15En2 (t : ℝ) : ℝ := 267597596672 + 123557239008 * t + 2244072600 * t ^ 2 + (-69235236) * t ^ 3
noncomputable def s15En3 (t : ℝ) : ℝ := 1454002880 + (-98230314) * t + 9468711 * t ^ 2
noncomputable def s15En4 (t : ℝ) : ℝ := 862181952 + (-29678250) * t + (-9608067) * t ^ 2
noncomputable def s15En5 (t : ℝ) : ℝ := (-1016703104) + (-112627788) * t + (-2855034) * t ^ 2
noncomputable def s15En6 (t : ℝ) : ℝ := (-378976) + 1099644 * t + (-275184) * t ^ 2
noncomputable def s15En7 (t : ℝ) : ℝ := 117888 + (-309624) * t + 441 * t ^ 2
noncomputable def s15En8 (t : ℝ) : ℝ := (-7346304) + 1190364 * t + 232848 * t ^ 2
noncomputable def s15En9 (t : ℝ) : ℝ := 81750720 + (-217523040) * t + 7684425 * t ^ 2
noncomputable def s15En10 (t : ℝ) : ℝ := 64360192 + (-163047192) * t + (-15483069) * t ^ 2
noncomputable def s15En11 (t : ℝ) : ℝ := (-349716224) + (-7624008) * t + 2238516 * t ^ 2
noncomputable def s15En12 (t : ℝ) : ℝ := (-121072640) + (-145092528) * t + 2623509 * t ^ 2
noncomputable def s15En13 (t : ℝ) : ℝ := 70671360 + 89546352 * t + 4372515 * t ^ 2
noncomputable def s15En14 (t : ℝ) : ℝ := 4614912 + (-40416768) * t + 317520 * t ^ 2
noncomputable def s15Ev (t : ℝ) : Fin 15 → ℝ := ![s15En0 t / s15Ed0 t, s15En1 t / s15Ed0 t, s15En2 t / s15Ed0 t, s15En3 t / s15Ed1 t, s15En4 t / s15Ed1 t, s15En5 t / s15Ed1 t, s15En6 t / s15Ed2 t, s15En7 t / s15Ed2 t, s15En8 t / s15Ed2 t, s15En9 t / s15Ed3 t, s15En10 t / s15Ed3 t, s15En11 t / s15Ed3 t, s15En12 t / s15Ed4 t, s15En13 t / s15Ed4 t, s15En14 t / s15Ed4 t]
noncomputable def s15EE1 (t : ℝ) : ℝ := 13607479386990182400 + 1171695339453284352 * t + (-440483913273212928) * t ^ 2 + (-23858280903647232) * t ^ 3 + 902838331035648 * t ^ 4
noncomputable def s15EE2 (t : ℝ) : ℝ := 728738029187715039232 + 167398702880054575104 * t + (-5599352621499678720) * t ^ 2 + (-445385450329473024) * t ^ 3 + 11196264971501568 * t ^ 4
noncomputable def s15EE3 (t : ℝ) : ℝ := 407170428215691837440 + 535423785124969316352 * t + 33781783656677769216 * t ^ 2 + (-1115556601458475008) * t ^ 3 + 314426076991488 * t ^ 4
noncomputable def s15EE4 (t : ℝ) : ℝ := 59938695601455104 + 16355656138752 * t + (-674480649314304) * t ^ 2 + (-823792177152) * t ^ 3
noncomputable def s15EE5 (t : ℝ) : ℝ := 3528022596780032000 + 473304564581990400 * t + 18852291644497920 * t ^ 2 + (-340879433287680) * t ^ 3
noncomputable def s15EE6 (t : ℝ) : ℝ := 1138553859128426496 + 376769297653432320 * t + 3174607687974912 * t ^ 2 + (-3451414966272) * t ^ 3
noncomputable def s15EE7 (t : ℝ) : ℝ := (-221706518003712) + 36240335437824 * t + 6976000991232 * t ^ 2 + (-10014326784) * t ^ 3
noncomputable def s15EE8 (t : ℝ) : ℝ := (-714041521518673920) + 10002510194933760 * t + 5127962617774080 * t ^ 2 + (-163665963417600) * t ^ 3
noncomputable def s15EE9 (t : ℝ) : ℝ := (-164252019568148480) + (-198095706035060736) * t + 2027002051952640 * t ^ 2 + (-3610620002304) * t ^ 3
noncomputable def s15EC1 (t : ℝ) : ℝ := (-26111234406050899563642880) + (-4216798702543063448813568) * t + 49422846731819779620864 * t ^ 2 + 45094744875255178199040 * t ^ 3 + 2797593068857077743616 * t ^ 4 + 32243649242908336128 * t ^ 5
noncomputable def s15EW1 (t : ℝ) : ℝ := 6083641511772160 + 68022096887808 * t + 1088680513536 * t ^ 2 + 4488827148288 * t ^ 3
noncomputable def s15EC2 (t : ℝ) : ℝ := (-149410518231416832) + (-121936007032971264) * t + (-16385675271501312) * t ^ 2 + (-378622140916320) * t ^ 3 + 19605505142160 * t ^ 4
noncomputable def s15EW2 (t : ℝ) : ℝ := (-528479372181504) + (-553765948882944) * t + (-130800872079360) * t ^ 2 + 3390077214720 * t ^ 3
noncomputable def s15EC3 (t : ℝ) : ℝ := (-2918938853376000) + (-2225251835627520) * t + 1709345604266496 * t ^ 2 + 120002087485224 * t ^ 3 + 802935423486 * t ^ 4
noncomputable def s15EW3 (t : ℝ) : ℝ := (-6143741200957440) + 74877537681408 * t + 36967087116288 * t ^ 2 + (-1976407050240) * t ^ 3
noncomputable def s15EL1 (t : ℝ) : ℝ := 2064384 + 236544 * t
noncomputable def s15EL2 (t : ℝ) : ℝ := 1859584 + 774144 * t
noncomputable def s15EL3 (t : ℝ) : ℝ := 2113536 + 107520 * t
lemma s15Ed0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15Ed0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15Ed0 t = (1 : ℝ) * ((600000000000 : ℝ) + ((702630760448 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (1522819588096 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (816317849600 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15Ed0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15Ed1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15Ed1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15Ed1 t = (1 : ℝ) * ((700000000 : ℝ) + ((708368640 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (709873920 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15Ed1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15Ed2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15Ed2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15Ed2 t = (1 : ℝ) * ((7000000 : ℝ) + ((8089664 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (8068160 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15Ed2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15Ed3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15Ed3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15Ed3 t = (1 : ℝ) * ((400000000 : ℝ) + ((620887040 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (584330240 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15Ed3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15Ed4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15Ed4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15Ed4 t = (1 : ℝ) * ((100000000 : ℝ) + ((162537216 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (160472832 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15Ed4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EE1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EE1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EE1 t = (1 : ℝ) * ((6000000000000000000 : ℝ) + ((7607479386990182400 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (31601612887414013952 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (48719478427027734528 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (33040177458870509568 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (8315735370597642240 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EE1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EE2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EE2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EE2 t = (1 : ℝ) * ((300000000000000000000 : ℝ) + ((428738029187715039232 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (1882350819630914732032 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (3069024931144954281984 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (2205504134697695051776 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (590103190260911964160 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EE2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EE3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EE3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EE3 t = (1 : ℝ) * ((200000000000000000000 : ℝ) + ((207170428215691837440 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (1364105497987736666112 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (2883075708325736742912 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (2501401078949572362240 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (775260754821957439488 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EE3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EE4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EE4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EE4 t = (1 : ℝ) * ((20000000000000000 : ℝ) + ((39938695601455104 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (119832442460504064 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (119174317467328512 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (39279746816102400 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EE4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EE5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EE5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EE5 t = (1 : ℝ) * ((1000000000000000000 : ℝ) + ((2528022596780032000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (8057372354922086400 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (8549529211148574720 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (3019838573573232640 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EE5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EE6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EE6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EE6 t = (1 : ℝ) * ((500000000000000000 : ℝ) + ((638553859128426496 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (2292430875038711808 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (2672374780380119040 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (1018494313054867456 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EE6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EE7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EE7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EE7 t = (-1 : ℝ) * ((80000000000000 : ℝ) + ((141706518003712 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (388879218573312 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (345662882144256 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (98500195901440 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EE7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EE8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EE8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EE8 t = (-1 : ℝ) * ((300000000000000000 : ℝ) + ((414041521518673920 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (1232122054361088000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (1216991581548380160 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (399074714669383680 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EE8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EE9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EE9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EE9 t = (-1 : ℝ) * ((80000000000000000 : ℝ) + ((84252019568148480 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (450851764739506176 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (646920468722614272 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (280324334171258880 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EE9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EC1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EC1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EC1 t = (-1 : ℝ) * ((10000000000000000000000000 : ℝ) + ((16111234406050899563642880 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (84772970732797561267027968 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (177930116023949429652062208 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (186219772990696661812248576 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (97182111217411924840464384 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (20230685680268788068556800 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EC1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EW1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EW1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EW1 t = (1 : ℝ) * ((3000000000000000 : ℝ) + ((3083641511772160 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (9318946632204288 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (9388057409605632 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (3157241116321792 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EW1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EC2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EC2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EC2 t = (-1 : ℝ) * ((70000000000000000 : ℝ) + ((79410518231416832 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (439578079958638592 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (858656805758916096 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (716600066708500064 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (218091217171663568 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EC2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EW2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EW2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EW2 t = (-1 : ℝ) * ((200000000000000 : ℝ) + ((328479372181504 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (1539204065427456 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (2223770886389760 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (1009656115929088 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EW2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EC3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EC3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EC3 t = (-1 : ℝ) * ((1000000000000000 : ℝ) + ((1918938853376000 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (9901007249131520 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (16480043022872064 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (10812817624368344 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (2314040061828314 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EC3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EW3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EW3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EW3 t = (-1 : ℝ) * ((3000000000000000 : ℝ) + ((3143741200957440 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (9356346065190912 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (9244501440393216 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (3033872983209984 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EW3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EL1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EL1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EL1 t = (1 : ℝ) * ((1000000 : ℝ) + ((1064384 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1300928 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EL1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EL2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EL2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EL2 t = (1 : ℝ) * ((900000 : ℝ) + ((959584 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1733728 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EL2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15EL3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s15EL3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s15EL3 t = (1 : ℝ) * ((1000000 : ℝ) + ((1113536 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1221056 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s15EL3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s15E_cont : ContinuousOn s15Ev (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s15En0 s15Ed0 (by unfold s15En0; fun_prop) (by unfold s15Ed0; fun_prop) s15Ed0_ne
  · exact cdiv s15En1 s15Ed0 (by unfold s15En1; fun_prop) (by unfold s15Ed0; fun_prop) s15Ed0_ne
  · exact cdiv s15En2 s15Ed0 (by unfold s15En2; fun_prop) (by unfold s15Ed0; fun_prop) s15Ed0_ne
  · exact cdiv s15En3 s15Ed1 (by unfold s15En3; fun_prop) (by unfold s15Ed1; fun_prop) s15Ed1_ne
  · exact cdiv s15En4 s15Ed1 (by unfold s15En4; fun_prop) (by unfold s15Ed1; fun_prop) s15Ed1_ne
  · exact cdiv s15En5 s15Ed1 (by unfold s15En5; fun_prop) (by unfold s15Ed1; fun_prop) s15Ed1_ne
  · exact cdiv s15En6 s15Ed2 (by unfold s15En6; fun_prop) (by unfold s15Ed2; fun_prop) s15Ed2_ne
  · exact cdiv s15En7 s15Ed2 (by unfold s15En7; fun_prop) (by unfold s15Ed2; fun_prop) s15Ed2_ne
  · exact cdiv s15En8 s15Ed2 (by unfold s15En8; fun_prop) (by unfold s15Ed2; fun_prop) s15Ed2_ne
  · exact cdiv s15En9 s15Ed3 (by unfold s15En9; fun_prop) (by unfold s15Ed3; fun_prop) s15Ed3_ne
  · exact cdiv s15En10 s15Ed3 (by unfold s15En10; fun_prop) (by unfold s15Ed3; fun_prop) s15Ed3_ne
  · exact cdiv s15En11 s15Ed3 (by unfold s15En11; fun_prop) (by unfold s15Ed3; fun_prop) s15Ed3_ne
  · exact cdiv s15En12 s15Ed4 (by unfold s15En12; fun_prop) (by unfold s15Ed4; fun_prop) s15Ed4_ne
  · exact cdiv s15En13 s15Ed4 (by unfold s15En13; fun_prop) (by unfold s15Ed4; fun_prop) s15Ed4_ne
  · exact cdiv s15En14 s15Ed4 (by unfold s15En14; fun_prop) (by unfold s15Ed4; fun_prop) s15Ed4_ne
set_option maxHeartbeats 2000000 in
lemma s15E_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s15Ev t) ∈ valid := by
  have hd0 := s15Ed0_ne t h0 h1
  have hd1 := s15Ed1_ne t h0 h1
  have hd2 := s15Ed2_ne t h0 h1
  have hd3 := s15Ed3_ne t h0 h1
  have hd4 := s15Ed4_ne t h0 h1
  have e0 : s15Ev t 0 = s15En0 t / s15Ed0 t := rfl
  have e1 : s15Ev t 1 = s15En1 t / s15Ed0 t := rfl
  have e2 : s15Ev t 2 = s15En2 t / s15Ed0 t := rfl
  have e3 : s15Ev t 3 = s15En3 t / s15Ed1 t := rfl
  have e4 : s15Ev t 4 = s15En4 t / s15Ed1 t := rfl
  have e5 : s15Ev t 5 = s15En5 t / s15Ed1 t := rfl
  have e6 : s15Ev t 6 = s15En6 t / s15Ed2 t := rfl
  have e7 : s15Ev t 7 = s15En7 t / s15Ed2 t := rfl
  have e8 : s15Ev t 8 = s15En8 t / s15Ed2 t := rfl
  have e9 : s15Ev t 9 = s15En9 t / s15Ed3 t := rfl
  have e10 : s15Ev t 10 = s15En10 t / s15Ed3 t := rfl
  have e11 : s15Ev t 11 = s15En11 t / s15Ed3 t := rfl
  have e12 : s15Ev t 12 = s15En12 t / s15Ed4 t := rfl
  have e13 : s15Ev t 13 = s15En13 t / s15Ed4 t := rfl
  have e14 : s15Ev t 14 = s15En14 t / s15Ed4 t := rfl
  refine d2_valid _ (2064384 + 236544 * t) ((-3653632) + 150528 * t) ((-106496) + 279552 * t) ((-28544) + 76104 * t + (-3087) * t ^ 2) (1859584 + 774144 * t) (3694592 + (-258048) * t) (679936 + (-1784832) * t) (148912 + (-328902) * t + (-162729) * t ^ 2) (2113536 + 107520 * t) (3620864 + (-64512) * t) ((-49152) + 129024 * t) ((-864) + 9828 * t + (-19845) * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s15Ed0, s15En0, s15En1, s15En2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s15Ed2, s15En6, s15En7, s15En8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s15Ed2, s15En6, s15En7, s15En8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s15Ed1, s15En3, s15En4, s15En5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s15Ed3, s15En9, s15En10, s15En11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s15Ed0, s15En0, s15En1, s15En2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s15Ed3, s15En9, s15En10, s15En11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s15Ed3, s15En9, s15En10, s15En11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s15Ed1, s15En3, s15En4, s15En5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s15Ed4, s15En12, s15En13, s15En14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s15Ed0, s15En0, s15En1, s15En2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s15Ed2, s15En6, s15En7, s15En8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s15Ed1, s15En3, s15En4, s15En5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s15Ed4, s15En12, s15En13, s15En14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s15Ed4, s15En12, s15En13, s15En14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (2064384 + 236544 * t) + (0 : ℝ) * ((-3653632) + 150528 * t) + (0 : ℝ) * ((-106496) + 279552 * t) = s15EL1 t := by
      unfold s15EL1
      ring
    rw [key]
    exact s15EL1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (1859584 + 774144 * t) + (0 : ℝ) * (3694592 + (-258048) * t) + (0 : ℝ) * (679936 + (-1784832) * t) = s15EL2 t := by
      unfold s15EL2
      ring
    rw [key]
    exact s15EL2_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (2113536 + 107520 * t) + (0 : ℝ) * (3620864 + (-64512) * t) + (0 : ℝ) * ((-49152) + 129024 * t) = s15EL3 t := by
      unfold s15EL3
      ring
    rw [key]
    exact s15EL3_ne t h0 h1
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s15EE1 t / (s15Ed0 t * s15Ed2 t)) ?_ (div_ne_zero (s15EE1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s15Ed0, s15Ed2, s15En0, s15En1, s15En2, s15En6, s15En7, s15En8, s15EE1]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s15EE2 t / (s15Ed0 t * s15Ed3 t)) ?_ (div_ne_zero (s15EE2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s15Ed0, s15Ed3, s15En0, s15En1, s15En2, s15En9, s15En10, s15En11, s15EE2]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s15EE3 t / (s15Ed0 t * s15Ed4 t)) ?_ (div_ne_zero (s15EE3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s15Ed0, s15Ed4, s15En0, s15En1, s15En2, s15En12, s15En13, s15En14, s15EE3]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s15EE4 t / (s15Ed1 t * s15Ed2 t)) ?_ (div_ne_zero (s15EE4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s15Ed1, s15Ed2, s15En3, s15En4, s15En5, s15En6, s15En7, s15En8, s15EE4]
    ring
  · refine ⟨(2), (1), (0), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s15EE5 t / (s15Ed1 t * s15Ed3 t)) ?_ (div_ne_zero (s15EE5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s15Ed1, s15Ed3, s15En3, s15En4, s15En5, s15En9, s15En10, s15En11, s15EE5]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s15EE6 t / (s15Ed1 t * s15Ed4 t)) ?_ (div_ne_zero (s15EE6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s15Ed1, s15Ed4, s15En3, s15En4, s15En5, s15En12, s15En13, s15En14, s15EE6]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s15EE7 t / (s15Ed2 t * s15Ed2 t)) ?_ (div_ne_zero (s15EE7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s15Ed2, s15En6, s15En7, s15En8, s15EE7]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s15EE8 t / (s15Ed3 t * s15Ed3 t)) ?_ (div_ne_zero (s15EE8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s15Ed3, s15En9, s15En10, s15En11, s15EE8]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s15EE9 t / (s15Ed4 t * s15Ed4 t)) ?_ (div_ne_zero (s15EE9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s15Ed4, s15En12, s15En13, s15En14, s15EE9]
    ring
  · refine ⟨2, 3, 4, 2, (1), (-1), (0), ?_, ?_⟩
    · have key : crs ![-(s15En6 t / s15Ed2 t), (s15En7 t / s15Ed2 t), -(s15En8 t / s15Ed2 t)] ![(s15En3 t / s15Ed1 t), (s15En4 t / s15Ed1 t), (s15En5 t / s15Ed1 t)] ![(s15En9 t / s15Ed3 t), (s15En10 t / s15Ed3 t), (s15En11 t / s15Ed3 t)] (1) (-1) (0) = s15EC1 t / (s15Ed1 t * s15Ed2 t * s15Ed3 t) := by
        simp [crs]
        field_simp
        simp only [s15Ed1, s15Ed2, s15Ed3, s15En3, s15En4, s15En5, s15En6, s15En7, s15En8, s15En9, s15En10, s15En11, s15EC1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s15EC1_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd3))
    · have key : (2064384 + 236544 * t) * (s15En3 t / s15Ed1 t) + ((-3653632) + 150528 * t) * -(s15En4 t / s15Ed1 t) + ((-106496) + 279552 * t) * -(s15En5 t / s15Ed1 t) - ((-28544) + 76104 * t + (-3087) * t ^ 2) = s15EW1 t / s15Ed1 t := by
        field_simp
        simp only [s15Ed1, s15En3, s15En4, s15En5, s15EW1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s15EW1_ne t h0 h1) hd1)
  · refine ⟨1, 2, 4, 18, (1), (1), (0), ?_, ?_⟩
    · have key : crs ![(s15En9 t / s15Ed3 t), (s15En10 t / s15Ed3 t), (s15En11 t / s15Ed3 t)] ![(s15En9 t / s15Ed3 t), -(s15En10 t / s15Ed3 t), -(s15En11 t / s15Ed3 t)] ![(s15En12 t / s15Ed4 t), (s15En13 t / s15Ed4 t), (s15En14 t / s15Ed4 t)] (1) (1) (0) = s15EC2 t / (s15Ed3 t * s15Ed4 t) := by
        simp [crs]
        field_simp
        simp only [s15Ed3, s15Ed4, s15En9, s15En10, s15En11, s15En12, s15En13, s15En14, s15EC2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s15EC2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : (1859584 + 774144 * t) * (s15En12 t / s15Ed4 t) + (3694592 + (-258048) * t) * -(s15En13 t / s15Ed4 t) + (679936 + (-1784832) * t) * -(s15En14 t / s15Ed4 t) - (148912 + (-328902) * t + (-162729) * t ^ 2) = s15EW2 t / s15Ed4 t := by
        field_simp
        simp only [s15Ed4, s15En12, s15En13, s15En14, s15EW2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s15EW2_ne t h0 h1) hd4)
  · refine ⟨1, 3, 4, 7, (1), (1), (0), ?_, ?_⟩
    · have key : crs ![(s15En6 t / s15Ed2 t), (s15En7 t / s15Ed2 t), (s15En8 t / s15Ed2 t)] ![-(s15En12 t / s15Ed4 t), -(s15En13 t / s15Ed4 t), (s15En14 t / s15Ed4 t)] ![(s15En12 t / s15Ed4 t), (s15En13 t / s15Ed4 t), (s15En14 t / s15Ed4 t)] (1) (1) (0) = s15EC3 t / (s15Ed2 t * s15Ed4 t) := by
        simp [crs]
        field_simp
        simp only [s15Ed2, s15Ed4, s15En6, s15En7, s15En8, s15En12, s15En13, s15En14, s15EC3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s15EC3_ne t h0 h1) (mul_ne_zero (hd2) hd4))
    · have key : (2113536 + 107520 * t) * -(s15En3 t / s15Ed1 t) + (3620864 + (-64512) * t) * -(s15En4 t / s15Ed1 t) + ((-49152) + 129024 * t) * (s15En5 t / s15Ed1 t) - ((-864) + 9828 * t + (-19845) * t ^ 2) = s15EW3 t / s15Ed1 t := by
        field_simp
        simp only [s15Ed1, s15En3, s15En4, s15En5, s15EW3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s15EW3_ne t h0 h1) hd1)
lemma s15E_joined : JoinedIn valid (Kv (s15Ev 0)) (Kv (s15Ev 1)) :=
  piece s15Ev s15E_cont (fun t ht => s15E_valid t ht.1 ht.2)
lemma s15E_e0 : s15Ev 0 = ![25101 / 39753136, 2775009 / 1272100352, 130662889 / 636050176, 4543759 / 4401152, 13471593 / 22005760, -7942993 / 11002880, -11843 / 471552, 1 / 128, -19131 / 39296, 41 / 512, 251407 / 3987840, -1366079 / 3987840, -118235 / 256384, 69015 / 256384, 9 / 512] := by
  unfold s15Ev
  norm_num [s15En0, s15En1, s15En2, s15En3, s15En4, s15En5, s15En6, s15En7, s15En8, s15En9, s15En10, s15En11, s15En12, s15En13, s15En14, s15Ed0, s15Ed1, s15Ed2, s15Ed3, s15Ed4]
lemma s15E_e1 : s15Ev 1 = ![-61663173 / 7655772160, -6042672519 / 1416317849600, 98332418261 / 354079462400, 1365241277 / 1409873920, 164579127 / 281974784, -566092963 / 704936960, 111371 / 3767040, -13 / 1024, -493591 / 1255680, -533 / 4096, -114170069 / 984330240, -88775429 / 246082560, -263541659 / 260472832, 164590227 / 260472832, -279 / 2048] := by
  unfold s15Ev
  norm_num [s15En0, s15En1, s15En2, s15En3, s15En4, s15En5, s15En6, s15En7, s15En8, s15En9, s15En10, s15En11, s15En12, s15En13, s15En14, s15Ed0, s15Ed1, s15Ed2, s15Ed3, s15Ed4]
lemma s15E_J : JoinedIn valid (Kv ![25101 / 39753136, 2775009 / 1272100352, 130662889 / 636050176, 4543759 / 4401152, 13471593 / 22005760, -7942993 / 11002880, -11843 / 471552, 1 / 128, -19131 / 39296, 41 / 512, 251407 / 3987840, -1366079 / 3987840, -118235 / 256384, 69015 / 256384, 9 / 512]) (Kv ![-61663173 / 7655772160, -6042672519 / 1416317849600, 98332418261 / 354079462400, 1365241277 / 1409873920, 164579127 / 281974784, -566092963 / 704936960, 111371 / 3767040, -13 / 1024, -493591 / 1255680, -533 / 4096, -114170069 / 984330240, -88775429 / 246082560, -263541659 / 260472832, 164590227 / 260472832, -279 / 2048]) := by
  have h := s15E_joined
  rw [s15E_e0, s15E_e1] at h
  exact h

noncomputable def s16d0 (t : ℝ) : ℝ := 18412132044800 + (-12887678857216) * t + 4279150915584 * t ^ 2 + 11087116824576 * t ^ 3
noncomputable def s16d1 (t : ℝ) : ℝ := 238268692480 + 9919799285760 * t + 26302614808576 * t ^ 2 + (-15569961859072) * t ^ 3
noncomputable def s16d2 (t : ℝ) : ℝ := 195886080 + 4075161600 * t + 2171403264 * t ^ 2
noncomputable def s16d3 (t : ℝ) : ℝ := 12796293120 + 26504863744 * t + (-13531353088) * t ^ 2
noncomputable def s16d4 (t : ℝ) : ℝ := 3386146816 + 23976148992 * t + (-14477393920) * t ^ 2
noncomputable def s16n0 (t : ℝ) : ℝ := (-148299931065) + 9478947796708 * t + 6654879157674 * t ^ 2 + 11269358221028 * t ^ 3 + (-6364164316601) * t ^ 4
noncomputable def s16n1 (t : ℝ) : ℝ := (-78554742747) + (-1886377725076) * t + 15669915870430 * t ^ 2 + 8432765541228 * t ^ 3 + (-1247028016091) * t ^ 4
noncomputable def s16n2 (t : ℝ) : ℝ := 5113285749572 + 18671592317680 * t + 18848949605272 * t ^ 2 + (-24438046768400) * t ^ 3 + 2694940023620 * t ^ 4
noncomputable def s16n3 (t : ℝ) : ℝ := 230725775813 + 9865274909932 * t + 29997497689758 * t ^ 2 + (-22588278555412) * t ^ 3 + 3385501107653 * t ^ 4
noncomputable def s16n4 (t : ℝ) : ℝ := 139069362315 + 5952784029140 * t + 18369642765122 * t ^ 2 + (-8106843306540) * t ^ 3 + 4536068077707 * t ^ 4
noncomputable def s16n5 (t : ℝ) : ℝ := (-191339421494) + (-8239912431400) * t + (-29108832024388) * t ^ 2 + 24911636068568 * t ^ 3 + (-8262273119030) * t ^ 4
noncomputable def s16n6 (t : ℝ) : ℝ := 5791292 + 331420492 * t + (-237191500) * t ^ 2 + (-100020284) * t ^ 3
noncomputable def s16n7 (t : ℝ) : ℝ := (-2486835) + (-147191655) * t + (-2013411993) * t ^ 2 + (-1058134989) * t ^ 3
noncomputable def s16n8 (t : ℝ) : ℝ := (-77000196) + (-4511791092) * t + (-2976007692) * t ^ 2 + (-488264700) * t ^ 3
noncomputable def s16n9 (t : ℝ) : ℝ := (-1665142635) + (-8182001087) * t + (-8042640961) * t ^ 2 + 5004882795 * t ^ 3
noncomputable def s16n10 (t : ℝ) : ℝ := (-1484210897) + (-14179774349) * t + (-19519101043) * t ^ 2 + 2970831569 * t ^ 3
noncomputable def s16n11 (t : ℝ) : ℝ := (-4616322308) + (-30960130292) * t + 40579016948 * t ^ 2 + (-5002564348) * t ^ 3
noncomputable def s16n12 (t : ℝ) : ℝ := (-3426041567) + (-10608782179) * t + (-2507533469) * t ^ 2 + 436229855 * t ^ 3
noncomputable def s16n13 (t : ℝ) : ℝ := 2139672951 + 4732903323 * t + (-4513018779) * t ^ 2 + (-2359557495) * t ^ 3
noncomputable def s16n14 (t : ℝ) : ℝ := (-461296368) + (-4498059056) * t + (-6749530320) * t ^ 2 + 5266434800 * t ^ 3
noncomputable def s16v (t : ℝ) : Fin 15 → ℝ := ![s16n0 t / s16d0 t, s16n1 t / s16d0 t, s16n2 t / s16d0 t, s16n3 t / s16d1 t, s16n4 t / s16d1 t, s16n5 t / s16d1 t, s16n6 t / s16d2 t, s16n7 t / s16d2 t, s16n8 t / s16d2 t, s16n9 t / s16d3 t, s16n10 t / s16d3 t, s16n11 t / s16d3 t, s16n12 t / s16d4 t, s16n13 t / s16d4 t, s16n14 t / s16d4 t]
noncomputable def s16E1 (t : ℝ) : ℝ := 2419359277631001538560 + 106574310309417177636864 * t + 87862635626658291240960 * t ^ 2 + 103365506819045602639872 * t ^ 3 + (-1667475522489374748672) * t ^ 4 + (-6997835130035957342208) * t ^ 5 + 11265249333789258362880 * t ^ 6
noncomputable def s16E2 (t : ℝ) : ℝ := 150427439154094121943040 + 885002438044326418186240 * t + (-459501475545208180965376) * t ^ 2 + 732962511630463645253632 * t ^ 3 + (-763150248584350669471744) * t ^ 4 + (-26388715990335368462336) * t ^ 5 + 18997830338149587877888 * t ^ 6
noncomputable def s16E3 (t : ℝ) : ℝ := 128048289081336124760064 + 510251909417661169647616 * t + 537901582581447334338560 * t ^ 2 + (-330085618489343157698560) * t ^ 3 + (-324321644425621382848512) * t ^ 4 + 272756137214977168097280 * t ^ 5 + (-54319709190640369049600) * t ^ 6
noncomputable def s16E4 (t : ℝ) : ℝ := 130237603754976972800 + 9034336416609170268160 * t + 167314183623588442894336 * t ^ 2 + 534492726280075032969216 * t ^ 3 + 6438677061002109743104 * t ^ 4 + (-90741374200767986360320) * t ^ 5 + 12621575834216474316800 * t ^ 6
noncomputable def s16E5 (t : ℝ) : ℝ := 8831585346140392110080 + 399604654564338947436544 * t + 2113489664068633544345600 * t ^ 2 + 2126198917199025279442944 * t ^ 3 + (-1995802253726132110637056) * t ^ 4 + 124906330397462768496640 * t ^ 5 + 49107442148013839202304 * t ^ 6
noncomputable def s16E6 (t : ℝ) : ℝ := 3336132005781543800832 + 159431597238782698725376 * t + 1187501544568371218853888 * t ^ 2 + 1794121913264134415040512 * t ^ 3 + (-2664184122986433320472576) * t ^ 4 + 907145029951269004124160 * t ^ 5 + (-108771368804949118464000) * t ^ 6
noncomputable def s16E7 (t : ℝ) : ℝ := (-30166533107343360) + (-2395170625444945920) * t + (-38272869526198468608) * t ^ 2 + (-44040548858966654976) * t ^ 3 + (-16903740744346853376) * t ^ 4 + (-2120439126551961600) * t ^ 5
noncomputable def s16E8 (t : ℝ) : ℝ := (-274272048938071941120) + (-2515694297162215563264) * t + (-2166515296964673847296) * t ^ 2 + 5146910062703243476992 * t ^ 3 + (-2041002502574823727104) * t ^ 4 + 190367116302681956352 * t ^ 5
noncomputable def s16E9 (t : ℝ) : ℝ := (-60894812474942750720) + (-606919554210823340032) * t + (-987430186863422472192) * t ^ 2 + 749204092665381126144 * t ^ 3 + 169519350032882401280 * t ^ 4 + (-93582372466004787200) * t ^ 5
noncomputable def s16C1 (t : ℝ) : ℝ := (-863418613714156856026050764800) + (-74652022069069680053972300226560) * t + (-1875295613158549028463728425598976) * t ^ 2 + (-11274896355344081789382334013997056) * t ^ 3 + (-18170579507402009498298840939937792) * t ^ 4 + 7250156073226811308032249506217984 * t ^ 5 + 4963121494414369313658546134679552 * t ^ 6 + (-1336010301382720681660448638074880) * t ^ 7 + (-90219476453455357579949724639232) * t ^ 8 + 16255126074832943290560881008640 * t ^ 9
noncomputable def s16W1 (t : ℝ) : ℝ := (-15608994055622656) + (-48360797038821376) * t + (-30195211148419072) * t ^ 2 + 43767846755516416 * t ^ 3 + (-13779139202682880) * t ^ 4
noncomputable def s16C2 (t : ℝ) : ℝ := (-57549379524964925598) + (-548233758218519934028) * t + (-626005351297377431874) * t ^ 2 + 909990268355154500696 * t ^ 3 + (-1012873030304740284738) * t ^ 4 + 324712033400230161332 * t ^ 5 + (-27670136555944364190) * t ^ 6
noncomputable def s16W2 (t : ℝ) : ℝ := 1378656288196947968 + 58947648312080060416 * t + 183299180847207309312 * t ^ 2 + (-118212281036548628480) * t ^ 3 + 3472819438203449344 * t ^ 4 + 2547027676041416704 * t ^ 5
noncomputable def s16C3 (t : ℝ) : ℝ := 2491201319431889788724 + 114596498264391043546516 * t + 700132199955362177613636 * t ^ 2 + 879347934430793651381220 * t ^ 3 + (-706666055529444732509156) * t ^ 4 + (-53199625010052087441220) * t ^ 5 + 87232804217268715080300 * t ^ 6 + (-14529121934363993032500) * t ^ 7
noncomputable def s16W3 (t : ℝ) : ℝ := (-15145171030259712) + (-33196506848108544) * t + 17480086044454912 * t ^ 2 + (-17152533964726272) * t ^ 3 + 20992528034416640 * t ^ 4
noncomputable def s16L1 (t : ℝ) : ℝ := 2300928 + 844800 * t
noncomputable def s16L2 (t : ℝ) : ℝ := 2633728 + (-536576) * t
noncomputable def s16L3 (t : ℝ) : ℝ := 3556352 + (-410624) * t
lemma s16d0_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16d0 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16d0 t = (1 : ℝ) * ((5000000000000 : ℝ) + ((13412132044800 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (27348717277184 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (18740189335552 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (15890720927744 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16d0
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16d1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16d1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16d1 t = (1 : ℝ) * ((100000000000 : ℝ) + ((138268692480 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 3 + (10334605363200 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 2 + (46557019457536 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 1 + (20790720927744 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16d1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16d2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16d2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16d2 t = (1 : ℝ) * ((90000000 : ℝ) + ((105886080 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (4286933760 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (6352450944 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16d2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16d3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16d3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16d3 t = (1 : ℝ) * ((6000000000 : ℝ) + ((6796293120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (40097449984 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (19769803776 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16d3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16d4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16d4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16d4 t = (1 : ℝ) * ((1000000000 : ℝ) + ((2386146816 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 2 + (28748442624 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 1 + (11884901888 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16d4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16E1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16E1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16E1 t = (1 : ℝ) * ((1000000000000000000000 : ℝ) + ((1419359277631001538560 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (115090465975203186868224 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (642024576338209202503680 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1548946337972470574743552 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (1922638350953233980063744 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (1192601984001627163459584 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (301821750714015999328256 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16E1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16E2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16E2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16E2 t = (1 : ℝ) * ((70000000000000000000000 : ℝ) + ((80427439154094121943040 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (1367567072968891149844480 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (5171922301987835739111424 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (9353529772974777542115328 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (8735164400790467191504896 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (3715769244697718327083008 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (468349779047139554361344 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16E2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16E3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16E3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16E3 t = (1 : ℝ) * ((60000000000000000000000 : ℝ) + ((68048289081336124760064 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (918541643905677918208000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (4109885465889795053977600 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (8285005587639780371333120 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (8036074425991686717964288 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (3745011604797816863457280 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (680230946189816887246848 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16E3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16E4_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16E4 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16E4 t = (1 : ℝ) * ((60000000000000000000 : ℝ) + ((70237603754976972800 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (9455762039139032104960 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (213539429762958948827136 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (1295497577015620046684160 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (2705198885865174223290368 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (2240464000961390816788480 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (639230362618478220804096 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16E4
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16E5_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16E5 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16E5 t = (1 : ℝ) * ((4000000000000000000000 : ℝ) + ((4831585346140392110080 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (428594166641181300097024 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (4183986717082434163179520 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (14672835826039756773392384 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (21132252808118240349782016 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (12992870015715345652776960 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (2822336339997482660397056 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16E5
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16E6_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16E6 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16E6 t = (1 : ℝ) * ((1000000000000000000000 : ℝ) + ((2336132005781543800832 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (173448389273471961530368 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (2019701510849007869493248 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (8185166704041077153726464 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (11472548836690747382038528 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (6522323480272893240147968 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (1277580725236956441608192 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16E6
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16E7_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16E7 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16E7 t = (-1 : ℝ) * ((10000000000000000 : ℝ) + ((20166533107343360 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (2496003290981662720 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (48055217359051685888 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (173431846521305169920 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (229484962208192069632 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (103752935414616227840 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16E7
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16E8_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16E8 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16E8 t = (-1 : ℝ) * ((100000000000000000000 : ℝ) + ((174272048938071941120 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (3387054541852575268864 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (13972012974994255511552 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (18189522100544790855680 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (9180865701401580273664 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (1560206966633859645440 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16E8
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16E9_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16E9 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16E9 t = (-1 : ℝ) * ((30000000000000000000 : ℝ) + ((30894812474942750720 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (761393616585537093632 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (3724056528456143339520 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (6163551917939253837824 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (3876515304444629876736 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (800103483316929822720 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16E9
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16C1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16C1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16C1 t = (-1 : ℝ) * ((400000000000000000000000000000 : ℝ) + ((463418613714156856026050764800 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 9 + (78822789592497091758206757109760 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 8 + (2489194859804816115712444654944256 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 7 + (26531149428939865206045845663776768 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 6 + (129440069496991915679212873170550784 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 5 + (323645565544656540388064803711614976 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 4 + (443094763253549223480006677492662272 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 3 + (335263097347317257002281191977517056 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 2 + (131102983208328909826966531193438208 : ℝ) * t ^ 8 * ((1 : ℝ) - t) ^ 1 + (20592584000707586627313943571333120 : ℝ) * t ^ 9 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16C1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16W1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16W1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16W1 t = (-1 : ℝ) * ((7000000000000000 : ℝ) + ((8608994055622656 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (82796773261312000 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (226931566598619136 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (196140942880276480 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (57176294690029568 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16W1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16C2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16C2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16C2 t = (-1 : ℝ) * ((20000000000000000000 : ℝ) + ((37549379524964925598 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 6 + (773530035368309487616 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 5 + (3930414835264450985984 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 4 + (7827356309518853079040 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 3 + (8084512608083214598144 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 2 + (4441549695575685857280 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 1 + (1017629354146162278400 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16C2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16W2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16W2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16W2 t = (1 : ℝ) * ((600000000000000000 : ℝ) + ((778656288196947968 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 5 + (62840929753064800256 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 4 + (426876336977497030656 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 3 + (793157714259523141632 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 2 + (556629674596033101824 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 1 + (130833051525180555264 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16W2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16C3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16C3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16C3 t = (1 : ℝ) * ((1000000000000000000000 : ℝ) + ((1491201319431889788724 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 7 + (125034907500414272067584 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 6 + (1419026417249778124455936 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 5 + (6151148454353586335252480 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 4 + (12156169693215288662687744 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 3 + (11854474516213932738215936 : ℝ) * t ^ 5 * ((1 : ℝ) - t) ^ 2 + (5576905523931185326063616 : ℝ) * t ^ 6 * ((1 : ℝ) - t) ^ 1 + (1008405835713386664427520 : ℝ) * t ^ 7 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16C3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16W3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16W3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16W3 t = (-1 : ℝ) * ((7000000000000000 : ℝ) + ((8145171030259712 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 4 + (65777190969147392 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 3 + (130980460681428992 : ℝ) * t ^ 2 * ((1 : ℝ) - t) ^ 2 + (114362566541180928 : ℝ) * t ^ 3 * ((1 : ℝ) - t) ^ 1 + (20021597764222976 : ℝ) * t ^ 4 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16W3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16L1_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16L1 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16L1 t = (1 : ℝ) * ((1000000 : ℝ) + ((1300928 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (2145728 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16L1
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16L2_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16L2 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16L2 t = (1 : ℝ) * ((1000000 : ℝ) + ((1633728 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (1097152 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16L2
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16L3_ne (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : s16L3 t ≠ 0 := by
  have hy : 0 ≤ (1 : ℝ) - t := by linarith
  have key : s16L3 t = (1 : ℝ) * ((1000000 : ℝ) + ((2556352 : ℝ) * t ^ 0 * ((1 : ℝ) - t) ^ 1 + (2145728 : ℝ) * t ^ 1 * ((1 : ℝ) - t) ^ 0)) := by
    unfold s16L3
    ring
  rw [key]
  exact mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
lemma s16_cont : ContinuousOn s16v (Set.Icc 0 1) := by
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact cdiv s16n0 s16d0 (by unfold s16n0; fun_prop) (by unfold s16d0; fun_prop) s16d0_ne
  · exact cdiv s16n1 s16d0 (by unfold s16n1; fun_prop) (by unfold s16d0; fun_prop) s16d0_ne
  · exact cdiv s16n2 s16d0 (by unfold s16n2; fun_prop) (by unfold s16d0; fun_prop) s16d0_ne
  · exact cdiv s16n3 s16d1 (by unfold s16n3; fun_prop) (by unfold s16d1; fun_prop) s16d1_ne
  · exact cdiv s16n4 s16d1 (by unfold s16n4; fun_prop) (by unfold s16d1; fun_prop) s16d1_ne
  · exact cdiv s16n5 s16d1 (by unfold s16n5; fun_prop) (by unfold s16d1; fun_prop) s16d1_ne
  · exact cdiv s16n6 s16d2 (by unfold s16n6; fun_prop) (by unfold s16d2; fun_prop) s16d2_ne
  · exact cdiv s16n7 s16d2 (by unfold s16n7; fun_prop) (by unfold s16d2; fun_prop) s16d2_ne
  · exact cdiv s16n8 s16d2 (by unfold s16n8; fun_prop) (by unfold s16d2; fun_prop) s16d2_ne
  · exact cdiv s16n9 s16d3 (by unfold s16n9; fun_prop) (by unfold s16d3; fun_prop) s16d3_ne
  · exact cdiv s16n10 s16d3 (by unfold s16n10; fun_prop) (by unfold s16d3; fun_prop) s16d3_ne
  · exact cdiv s16n11 s16d3 (by unfold s16n11; fun_prop) (by unfold s16d3; fun_prop) s16d3_ne
  · exact cdiv s16n12 s16d4 (by unfold s16n12; fun_prop) (by unfold s16d4; fun_prop) s16d4_ne
  · exact cdiv s16n13 s16d4 (by unfold s16n13; fun_prop) (by unfold s16d4; fun_prop) s16d4_ne
  · exact cdiv s16n14 s16d4 (by unfold s16n14; fun_prop) (by unfold s16d4; fun_prop) s16d4_ne
set_option maxHeartbeats 2000000 in
lemma s16_valid (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kv (s16v t) ∈ valid := by
  have hd0 := s16d0_ne t h0 h1
  have hd1 := s16d1_ne t h0 h1
  have hd2 := s16d2_ne t h0 h1
  have hd3 := s16d3_ne t h0 h1
  have hd4 := s16d4_ne t h0 h1
  have e0 : s16v t 0 = s16n0 t / s16d0 t := rfl
  have e1 : s16v t 1 = s16n1 t / s16d0 t := rfl
  have e2 : s16v t 2 = s16n2 t / s16d0 t := rfl
  have e3 : s16v t 3 = s16n3 t / s16d1 t := rfl
  have e4 : s16v t 4 = s16n4 t / s16d1 t := rfl
  have e5 : s16v t 5 = s16n5 t / s16d1 t := rfl
  have e6 : s16v t 6 = s16n6 t / s16d2 t := rfl
  have e7 : s16v t 7 = s16n7 t / s16d2 t := rfl
  have e8 : s16v t 8 = s16n8 t / s16d2 t := rfl
  have e9 : s16v t 9 = s16n9 t / s16d3 t := rfl
  have e10 : s16v t 10 = s16n10 t / s16d3 t := rfl
  have e11 : s16v t 11 = s16n11 t / s16d3 t := rfl
  have e12 : s16v t 12 = s16n12 t / s16d4 t := rfl
  have e13 : s16v t 13 = s16n13 t / s16d4 t := rfl
  have e14 : s16v t 14 = s16n14 t / s16d4 t := rfl
  refine d2_valid _ (2300928 + 844800 * t) ((-3503104) + 1405952 * t) (173056 + (-173056) * t) (44473 + 1689230 * t + (-685127) * t ^ 2) (2633728 + (-536576) * t) (3436544 + (-3436544) * t) ((-1104896) + (-2040832) * t) ((-342719) + (-904322) * t + 198465 * t ^ 2) (2221056 + (-2221056) * t) (3556352 + (-410624) * t) (79872 + (-2177024) * t) ((-10881) + 267522 * t + 791935 * t ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    field_simp
    simp only [s16d0, s16n0, s16n1, s16n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s16d2, s16n6, s16n7, s16n8]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s16d2, s16n6, s16n7, s16n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s16d1, s16n3, s16n4, s16n5]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s16d3, s16n9, s16n10, s16n11]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s16d0, s16n0, s16n1, s16n2]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s16d3, s16n9, s16n10, s16n11]
    ring
  · rw [e9, e10, e11]
    field_simp
    simp only [s16d3, s16n9, s16n10, s16n11]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s16d1, s16n3, s16n4, s16n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s16d4, s16n12, s16n13, s16n14]
    ring
  · rw [e0, e1, e2]
    field_simp
    simp only [s16d0, s16n0, s16n1, s16n2]
    ring
  · rw [e6, e7, e8]
    field_simp
    simp only [s16d2, s16n6, s16n7, s16n8]
    ring
  · rw [e3, e4, e5]
    field_simp
    simp only [s16d1, s16n3, s16n4, s16n5]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s16d4, s16n12, s16n13, s16n14]
    ring
  · rw [e12, e13, e14]
    field_simp
    simp only [s16d4, s16n12, s16n13, s16n14]
    ring
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (2300928 + 844800 * t) + (0 : ℝ) * ((-3503104) + 1405952 * t) + (0 : ℝ) * (173056 + (-173056) * t) = s16L1 t := by
      unfold s16L1
      ring
    rw [key]
    exact s16L1_ne t h0 h1
  · refine sumsq_ne _ _ _ (1) (0) (0) ?_
    have key : (1 : ℝ) * (2633728 + (-536576) * t) + (0 : ℝ) * (3436544 + (-3436544) * t) + (0 : ℝ) * ((-1104896) + (-2040832) * t) = s16L2 t := by
      unfold s16L2
      ring
    rw [key]
    exact s16L2_ne t h0 h1
  · refine sumsq_ne _ _ _ (0) (1) (0) ?_
    have key : (0 : ℝ) * (2221056 + (-2221056) * t) + (1 : ℝ) * (3556352 + (-410624) * t) + (0 : ℝ) * (79872 + (-2177024) * t) = s16L3 t := by
      unfold s16L3
      ring
    rw [key]
    exact s16L3_ne t h0 h1
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s16E1 t / (s16d0 t * s16d2 t)) ?_ (div_ne_zero (s16E1_ne t h0 h1) (mul_ne_zero hd0 hd2))
    field_simp
    simp only [s16d0, s16d2, s16n0, s16n1, s16n2, s16n6, s16n7, s16n8, s16E1]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s16E2 t / (s16d0 t * s16d3 t)) ?_ (div_ne_zero (s16E2_ne t h0 h1) (mul_ne_zero hd0 hd3))
    field_simp
    simp only [s16d0, s16d3, s16n0, s16n1, s16n2, s16n9, s16n10, s16n11, s16E2]
    ring
  · refine ⟨(1), (-1), (1), ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s16E3 t / (s16d0 t * s16d4 t)) ?_ (div_ne_zero (s16E3_ne t h0 h1) (mul_ne_zero hd0 hd4))
    field_simp
    simp only [s16d0, s16d4, s16n0, s16n1, s16n2, s16n12, s16n13, s16n14, s16E3]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    refine ne_of_eq_of_ne (b := s16E4 t / (s16d1 t * s16d2 t)) ?_ (div_ne_zero (s16E4_ne t h0 h1) (mul_ne_zero hd1 hd2))
    field_simp
    simp only [s16d1, s16d2, s16n3, s16n4, s16n5, s16n6, s16n7, s16n8, s16E4]
    ring
  · refine ⟨(2), (1), (0), ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    refine ne_of_eq_of_ne (b := s16E5 t / (s16d1 t * s16d3 t)) ?_ (div_ne_zero (s16E5_ne t h0 h1) (mul_ne_zero hd1 hd3))
    field_simp
    simp only [s16d1, s16d3, s16n3, s16n4, s16n5, s16n9, s16n10, s16n11, s16E5]
    ring
  · refine ⟨(1), (1), (-1), ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    refine ne_of_eq_of_ne (b := s16E6 t / (s16d1 t * s16d4 t)) ?_ (div_ne_zero (s16E6_ne t h0 h1) (mul_ne_zero hd1 hd4))
    field_simp
    simp only [s16d1, s16d4, s16n3, s16n4, s16n5, s16n12, s16n13, s16n14, s16E6]
    ring
  · refine ⟨(0), (0), (1), ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := s16E7 t / (s16d2 t * s16d2 t)) ?_ (div_ne_zero (s16E7_ne t h0 h1) (mul_ne_zero hd2 hd2))
    field_simp
    simp only [s16d2, s16n6, s16n7, s16n8, s16E7]
    ring
  · refine ⟨(0), (1), (2), ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := s16E8 t / (s16d3 t * s16d3 t)) ?_ (div_ne_zero (s16E8_ne t h0 h1) (mul_ne_zero hd3 hd3))
    field_simp
    simp only [s16d3, s16n9, s16n10, s16n11, s16E8]
    ring
  · refine ⟨(2), (-1), (0), ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := s16E9 t / (s16d4 t * s16d4 t)) ?_ (div_ne_zero (s16E9_ne t h0 h1) (mul_ne_zero hd4 hd4))
    field_simp
    simp only [s16d4, s16n12, s16n13, s16n14, s16E9]
    ring
  · refine ⟨2, 3, 4, 16, (1), (-1), (0), ?_, ?_⟩
    · have key : crs ![-(s16n6 t / s16d2 t), (s16n7 t / s16d2 t), -(s16n8 t / s16d2 t)] ![(s16n3 t / s16d1 t), (s16n4 t / s16d1 t), (s16n5 t / s16d1 t)] ![(s16n9 t / s16d3 t), (s16n10 t / s16d3 t), (s16n11 t / s16d3 t)] (1) (-1) (0) = s16C1 t / (s16d1 t * s16d2 t * s16d3 t) := by
        simp [crs]
        field_simp
        simp only [s16d1, s16d2, s16d3, s16n3, s16n4, s16n5, s16n6, s16n7, s16n8, s16n9, s16n10, s16n11, s16C1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s16C1_ne t h0 h1) (mul_ne_zero (mul_ne_zero (hd1) hd2) hd3))
    · have key : (2300928 + 844800 * t) * (s16n12 t / s16d4 t) + ((-3503104) + 1405952 * t) * (s16n13 t / s16d4 t) + (173056 + (-173056) * t) * (s16n14 t / s16d4 t) - (44473 + 1689230 * t + (-685127) * t ^ 2) = s16W1 t / s16d4 t := by
        field_simp
        simp only [s16d4, s16n12, s16n13, s16n14, s16W1]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s16W1_ne t h0 h1) hd4)
  · refine ⟨1, 2, 4, 1, (1), (1), (-1), ?_, ?_⟩
    · have key : crs ![(s16n9 t / s16d3 t), (s16n10 t / s16d3 t), (s16n11 t / s16d3 t)] ![(s16n9 t / s16d3 t), -(s16n10 t / s16d3 t), -(s16n11 t / s16d3 t)] ![(s16n12 t / s16d4 t), (s16n13 t / s16d4 t), (s16n14 t / s16d4 t)] (1) (1) (-1) = s16C2 t / (s16d3 t * s16d4 t) := by
        simp [crs]
        field_simp
        simp only [s16d3, s16d4, s16n9, s16n10, s16n11, s16n12, s16n13, s16n14, s16C2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s16C2_ne t h0 h1) (mul_ne_zero (hd3) hd4))
    · have key : (2633728 + (-536576) * t) * (s16n3 t / s16d1 t) + (3436544 + (-3436544) * t) * (s16n4 t / s16d1 t) + ((-1104896) + (-2040832) * t) * (s16n5 t / s16d1 t) - ((-342719) + (-904322) * t + 198465 * t ^ 2) = s16W2 t / s16d1 t := by
        field_simp
        simp only [s16d1, s16n3, s16n4, s16n5, s16W2]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s16W2_ne t h0 h1) hd1)
  · refine ⟨2, 3, 4, 18, (1), (1), (0), ?_, ?_⟩
    · have key : crs ![-(s16n3 t / s16d1 t), (s16n4 t / s16d1 t), -(s16n5 t / s16d1 t)] ![-(s16n12 t / s16d4 t), -(s16n13 t / s16d4 t), (s16n14 t / s16d4 t)] ![(s16n12 t / s16d4 t), (s16n13 t / s16d4 t), (s16n14 t / s16d4 t)] (1) (1) (0) = s16C3 t / (s16d1 t * s16d4 t) := by
        simp [crs]
        field_simp
        simp only [s16d1, s16d4, s16n3, s16n4, s16n5, s16n12, s16n13, s16n14, s16C3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s16C3_ne t h0 h1) (mul_ne_zero (hd1) hd4))
    · have key : (2221056 + (-2221056) * t) * (s16n12 t / s16d4 t) + (3556352 + (-410624) * t) * -(s16n13 t / s16d4 t) + (79872 + (-2177024) * t) * -(s16n14 t / s16d4 t) - ((-10881) + 267522 * t + 791935 * t ^ 2) = s16W3 t / s16d4 t := by
        field_simp
        simp only [s16d4, s16n12, s16n13, s16n14, s16W3]
        ring
      exact ne_of_eq_of_ne key (div_ne_zero (s16W3_ne t h0 h1) hd4)
lemma s16_joined : JoinedIn valid (Kv (s16v 0)) (Kv (s16v 1)) :=
  piece s16v s16_cont (fun t ht => s16_valid t ht.1 ht.2)
lemma s16_e0 : s16v 0 = ![-61663173 / 7655772160, -6042672519 / 1416317849600, 98332418261 / 354079462400, 1365241277 / 1409873920, 164579127 / 281974784, -566092963 / 704936960, 111371 / 3767040, -13 / 1024, -493591 / 1255680, -533 / 4096, -114170069 / 984330240, -88775429 / 246082560, -263541659 / 260472832, 164590227 / 260472832, -279 / 2048] := by
  unfold s16v
  norm_num [s16n0, s16n1, s16n2, s16n3, s16n4, s16n5, s16n6, s16n7, s16n8, s16n9, s16n10, s16n11, s16n12, s16n13, s16n14, s16d0, s16d1, s16d2, s16d3, s16d4]
lemma s16_e1 : s16v 1 = ![1, 1, 1, 1, 1, -1, 0, -1 / 2, -5 / 4, -1 / 2, -5 / 4, 0, -5 / 4, 0, -1 / 2] := by
  unfold s16v
  norm_num [s16n0, s16n1, s16n2, s16n3, s16n4, s16n5, s16n6, s16n7, s16n8, s16n9, s16n10, s16n11, s16n12, s16n13, s16n14, s16d0, s16d1, s16d2, s16d3, s16d4]
lemma s16_J : JoinedIn valid (Kv ![-61663173 / 7655772160, -6042672519 / 1416317849600, 98332418261 / 354079462400, 1365241277 / 1409873920, 164579127 / 281974784, -566092963 / 704936960, 111371 / 3767040, -13 / 1024, -493591 / 1255680, -533 / 4096, -114170069 / 984330240, -88775429 / 246082560, -263541659 / 260472832, 164590227 / 260472832, -279 / 2048]) (Kv ![1, 1, 1, 1, 1, -1, 0, -1 / 2, -5 / 4, -1 / 2, -5 / 4, 0, -5 / 4, 0, -1 / 2]) := by
  have h := s16_joined
  rw [s16_e0, s16_e1] at h
  exact h

lemma chain_joined : JoinedIn valid (Kv ![1, 1, 1, 1, 1, -1, 0, 3 / 2, 3 / 4, 3 / 2, 3 / 4, 0, 3 / 4, 0, 3 / 2]) (Kv ![1, 1, 1, 1, 1, -1, 0, -1 / 2, -5 / 4, -1 / 2, -5 / 4, 0, -5 / 4, 0, -1 / 2]) :=
  (((((((((((((((s01_J).trans s02A_J).trans s03_J).trans s04_J).trans s05G_J).trans s06_J).trans s07B_J).trans s08_J).trans s09_J).trans s10C_J).trans s11_J).trans s12D_J).trans s13_J).trans s14_J).trans s15E_J).trans s16_J

noncomputable def pyrv (p : ℝ) : Fin 15 → ℝ :=
  ![1, 1, 1, 1, 1, -1, 0, p, 2 * p - p ^ 2, p, 2 * p - p ^ 2, 0, 2 * p - p ^ 2, 0, p]

lemma pyr_valid (p : ℝ) (hq : 2 * p - p ^ 2 ≠ 0) : Kv (pyrv p) ∈ valid := by
  have e0 : pyrv p 0 = 1 := rfl
  have e1 : pyrv p 1 = 1 := rfl
  have e2 : pyrv p 2 = 1 := rfl
  have e3 : pyrv p 3 = 1 := rfl
  have e4 : pyrv p 4 = 1 := rfl
  have e5 : pyrv p 5 = -1 := rfl
  have e6 : pyrv p 6 = 0 := rfl
  have e7 : pyrv p 7 = p := rfl
  have e8 : pyrv p 8 = 2 * p - p ^ 2 := rfl
  have e9 : pyrv p 9 = p := rfl
  have e10 : pyrv p 10 = 2 * p - p ^ 2 := rfl
  have e11 : pyrv p 11 = 0 := rfl
  have e12 : pyrv p 12 = 2 * p - p ^ 2 := rfl
  have e13 : pyrv p 13 = 0 := rfl
  have e14 : pyrv p 14 = p := rfl
  have h2q : 2 * (2 * p - p ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hq
  have hm2q : -2 * (2 * p - p ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hq
  refine d2_valid (pyrv p) (p - 1) 1 0 p 1 0 (p - 1) p 0 (p - 1) 1 p ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e0, e1, e2]
    ring
  · rw [e6, e7, e8]
    ring
  · rw [e6, e7, e8]
    ring
  · rw [e3, e4, e5]
    ring
  · rw [e9, e10, e11]
    ring
  · rw [e0, e1, e2]
    ring
  · rw [e9, e10, e11]
    ring
  · rw [e9, e10, e11]
    ring
  · rw [e3, e4, e5]
    ring
  · rw [e12, e13, e14]
    ring
  · rw [e0, e1, e2]
    ring
  · rw [e6, e7, e8]
    ring
  · rw [e3, e4, e5]
    ring
  · rw [e12, e13, e14]
    ring
  · rw [e12, e13, e14]
    ring
  · exact sumsq_ne _ _ _ 0 1 0 (by norm_num)
  · exact sumsq_ne _ _ _ 1 0 0 (by norm_num)
  · exact sumsq_ne _ _ _ 0 0 1 (by norm_num)
  · refine ⟨1, 0, 0, ?_⟩
    rw [e0, e1, e2, e6, e7, e8]
    norm_num
  · refine ⟨0, 0, 1, ?_⟩
    rw [e0, e1, e2, e9, e10, e11]
    norm_num
  · refine ⟨0, 1, 0, ?_⟩
    rw [e0, e1, e2, e12, e13, e14]
    norm_num
  · refine ⟨1, 0, 0, ?_⟩
    rw [e3, e4, e5, e6, e7, e8]
    norm_num
  · refine ⟨0, 0, 1, ?_⟩
    rw [e3, e4, e5, e9, e10, e11]
    norm_num
  · refine ⟨0, 1, 0, ?_⟩
    rw [e3, e4, e5, e12, e13, e14]
    norm_num
  · refine ⟨0, 0, 1, ?_⟩
    rw [e6, e7, e8]
    refine ne_of_eq_of_ne (b := 2 * (2 * p - p ^ 2)) ?_ h2q
    ring
  · refine ⟨0, 1, 0, ?_⟩
    rw [e9, e10, e11]
    refine ne_of_eq_of_ne (b := 2 * (2 * p - p ^ 2)) ?_ h2q
    ring
  · refine ⟨1, 0, 0, ?_⟩
    rw [e12, e13, e14]
    refine ne_of_eq_of_ne (b := 2 * (2 * p - p ^ 2)) ?_ h2q
    ring
  · refine ⟨1, 2, 0, 2, 0, 1, 0, ?_, ?_⟩
    · have key : crs ![(0 : ℝ), p, 2 * p - p ^ 2] ![-(0 : ℝ), p, -(2 * p - p ^ 2)] ![(1 : ℝ), 1, 1] 0 1 0 = -2 * (2 * p - p ^ 2) := by
        simp [crs]
        ring
      exact ne_of_eq_of_ne key hm2q
    · have key : (p - 1) * (1 : ℝ) + 1 * -(1 : ℝ) + 0 * -(-1 : ℝ) - p = -2 := by
        ring
      exact ne_of_eq_of_ne key (by norm_num)
  · refine ⟨1, 2, 0, 4, 1, 0, 0, ?_, ?_⟩
    · have key : crs ![p, 2 * p - p ^ 2, (0 : ℝ)] ![p, -(2 * p - p ^ 2), -(0 : ℝ)] ![(1 : ℝ), 1, 1] 1 0 0 = -2 * (2 * p - p ^ 2) := by
        simp [crs]
        ring
      exact ne_of_eq_of_ne key hm2q
    · have key : (1 : ℝ) * -(1 : ℝ) + 0 * (1 : ℝ) + (p - 1) * -(-1 : ℝ) - p = -2 := by
        ring
      exact ne_of_eq_of_ne key (by norm_num)
  · refine ⟨4, 3, 0, 1, 0, 0, 1, ?_, ?_⟩
    · have key : crs ![2 * p - p ^ 2, (0 : ℝ), p] ![-(2 * p - p ^ 2), -(0 : ℝ), p] ![(1 : ℝ), 1, 1] 0 0 1 = -2 * (2 * p - p ^ 2) := by
        simp [crs]
        ring
      exact ne_of_eq_of_ne key hm2q
    · have key : (0 : ℝ) * (1 : ℝ) + (p - 1) * (1 : ℝ) + 1 * (-1 : ℝ) - p = -2 := by
        ring
      exact ne_of_eq_of_ne key (by norm_num)

lemma pyr_cont (p0 p1 : ℝ) : Continuous (fun t : ℝ => pyrv (p0 + t * (p1 - p0))) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [pyrv] <;> fun_prop

lemma pyr_join (p0 p1 : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 2 * (p0 + t * (p1 - p0)) - (p0 + t * (p1 - p0)) ^ 2 ≠ 0) :
    JoinedIn valid (Kv (pyrv p0)) (Kv (pyrv p1)) := by
  have h3 := piece (fun t => pyrv (p0 + t * (p1 - p0))) (pyr_cont p0 p1).continuousOn
    (fun t ht => pyr_valid _ (h t ht.1 ht.2))
  have e0 : p0 + 0 * (p1 - p0) = p0 := by ring
  have e1 : p0 + 1 * (p1 - p0) = p1 := by ring
  simp only [e0, e1] at h3
  exact h3

lemma conv_bd (a b lo hi t : ℝ) (ha : lo ≤ a) (ha' : a ≤ hi) (hb : lo ≤ b) (hb' : b ≤ hi)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : lo ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ hi := by
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hb'), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha')]

lemma vc_eq (g : ℝ) (hg : g ^ 2 = g + 1) : vertexCoords g = d2c (pyrv g) := by
  have hq : 2 * g - g ^ 2 = g - 1 := by linarith
  funext i j
  fin_cases i <;> fin_cases j <;> simp [vertexCoords, d2c, d2cfg, pyrv] <;> linarith

lemma endpoint_eq (g : ℝ) (hg : g ^ 2 = g + 1) : endpoint g = Kv (pyrv g) := by
  funext i
  show viewCoords (1 / 3 : ℝ) (vertexCoords g i) = viewCoords (1 / 3 : ℝ) (d2c (pyrv g) i)
  rw [vc_eq g hg]

lemma pyr_a : pyrv (3 / 2) = ![1, 1, 1, 1, 1, -1, 0, 3 / 2, 3 / 4, 3 / 2, 3 / 4, 0, 3 / 4, 0, 3 / 2] := by
  unfold pyrv
  norm_num

lemma pyr_b : pyrv (-1 / 2) = ![1, 1, 1, 1, 1, -1, 0, -1 / 2, -5 / 4, -1 / 2, -5 / 4, 0, -5 / 4, 0, -1 / 2] := by
  unfold pyrv
  norm_num

lemma main_path : JoinedIn valid (endpoint golden) (endpoint (1 - golden)) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlo : 2 ≤ Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 ≤ 14 / 5 := by nlinarith
  have hgd : golden = (1 + Real.sqrt 5) / 2 := rfl
  have hg : golden ^ 2 = golden + 1 := by
    rw [hgd]
    linear_combination (1 / 4) * h5
  have hg' : (1 - golden) ^ 2 = (1 - golden) + 1 := by
    linear_combination hg
  have glo : 3 / 2 ≤ golden := by rw [hgd]; linarith
  have ghi : golden ≤ 19 / 10 := by rw [hgd]; linarith
  rw [endpoint_eq golden hg, endpoint_eq (1 - golden) hg']
  have A : JoinedIn valid (Kv (pyrv golden)) (Kv (pyrv (3 / 2))) := by
    refine pyr_join _ _ (fun t h0 h1 => ?_)
    obtain ⟨b1, b2⟩ := conv_bd golden (3 / 2) (3 / 2) (19 / 10) t glo ghi le_rfl (by norm_num) h0 h1
    have hpos : 0 < (golden + t * (3 / 2 - golden)) * (2 - (golden + t * (3 / 2 - golden))) :=
      mul_pos (by linarith) (by linarith)
    intro hz
    nlinarith
  have B : JoinedIn valid (Kv (pyrv (-1 / 2))) (Kv (pyrv (1 - golden))) := by
    refine pyr_join _ _ (fun t h0 h1 => ?_)
    obtain ⟨b1, b2⟩ := conv_bd (-1 / 2) (1 - golden) (-9 / 10) (-1 / 2) t (by norm_num) le_rfl
      (by linarith) (by linarith) h0 h1
    have hpos : 0 < (-(-1 / 2 + t * (1 - golden - -1 / 2))) * (2 - (-1 / 2 + t * (1 - golden - -1 / 2))) :=
      mul_pos (by linarith) (by linarith)
    intro hz
    nlinarith
  have C := chain_joined
  rw [← pyr_a, ← pyr_b] at C
  exact (A.trans C).trans B

end OMA.W

theorem OMA.solution : type_of% @OMA.S_mo_402907.main := by
  exact OMA.W.main_path
