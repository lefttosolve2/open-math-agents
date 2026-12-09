import OMAStatements.S_mo_403508
noncomputable section
local instance : LieRing ℝ := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ ℝ := LieAlgebra.ofAssociativeAlgebra
abbrev AffG := ℝ × ℝ
local instance : LieRing AffG where
  bracket u v := (0, u.1*v.2-v.1*u.2)
  add_lie := by intros; apply Prod.ext <;> dsimp <;> ring
  lie_add := by intros; apply Prod.ext <;> dsimp <;> ring
  lie_self := by intros; apply Prod.ext <;> dsimp <;> ring
  leibniz_lie := by intros; apply Prod.ext <;> dsimp <;> ring
local instance : LieAlgebra ℝ AffG where
  lie_smul t x y := Prod.ext (mul_zero t).symm (show x.1 * (t * y.2) - (t * y.1) * x.2 = t * (x.1*y.2-y.1*x.2) by ring)
private def a : ℝ →ₗ⁅ℝ⁆ AffG := { LinearMap.inl ℝ ℝ ℝ with
  map_lie' {x y} := by change ((⁅x,y⁆:ℝ), (0:ℝ)) = (0,x*0-y*0); simp [Ring.lie_def, mul_comm] }
private def b : ℝ →ₗ⁅ℝ⁆ AffG := { LinearMap.inr ℝ ℝ ℝ with
  map_lie' {x y} := by change ((0:ℝ),(⁅x,y⁆:ℝ)) = (0,0*y-0*x); simp [Ring.lie_def, mul_comm] }

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403508.main) := by
  intro h
  let v := AlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) LinearMap.id
  have H := h AffG ℝ ℝ a b (LinearEquiv.refl ℝ AffG) (fun _ => rfl) (fun _ => rfl) 1 (Module.finrank_self ℝ) v 1 (fun _ => 1)
  have hz : LieAlgebra.ad ℝ ℝ 1 = 0 := by ext; simp [Ring.lie_def]
  rw [hz, map_zero] at H
  simp only [Fin.sum_univ_one] at H
  change -(Function.update (fun _ : Fin 1 => (1:ℝ)) 0 (1*1-0*0) 0) = -0 * (1:ℝ) at H
  norm_num at H
