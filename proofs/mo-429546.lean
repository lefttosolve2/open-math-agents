import OMAStatements.S_mo_429546
open OMA.S_mo_429546
private theorem e1 (A : Type) [AddCommGroup A] [Module ℂ A] (B : Type) [AddCommGroup B] [Module ℂ B] [Subsingleton B] :
    Function.Exact (0 : A →ₗ[ℂ] B) (0 : B →ₗ[ℂ] A) := by
  intro y; have h : y = 0 := Subsingleton.elim y 0; simp [h]
private theorem e2 (A : Type) [AddCommGroup A] [Module ℂ A] (B : Type) [AddCommGroup B] [Module ℂ B] :
    Function.Exact (LinearMap.id : A →ₗ[ℂ] A) (0 : A →ₗ[ℂ] B) := by intro y; simp
private theorem e3 (A : Type) [AddCommGroup A] [Module ℂ A] (B : Type) [AddCommGroup B] [Module ℂ B] :
    Function.Exact (0 : B →ₗ[ℂ] A) (LinearMap.id : A →ₗ[ℂ] A) := by intro y; simp [eq_comm]
private def splitTriangle : Triangle ℂ ℂ (ℂ × ℂ) where
  f := 0
  g := LinearMap.inl ℂ ℂ ℂ
  h := LinearMap.snd ℂ ℂ ℂ
  fg := by intro y; simp [Set.mem_range, Prod.ext_iff, eq_comm]
  gh := by
    rintro ⟨x, y⟩
    change y = 0 ↔ ∃ t : ℂ, (t, 0) = (x, y)
    exact ⟨fun h => ⟨x, by simp [h]⟩, fun ⟨_, h⟩ => (congrArg Prod.snd h).symm⟩
  hf := by intro y; exact ⟨fun _ => ⟨(0, y), rfl⟩, fun _ => by simp⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429546.main) := by
  intro H
  let Z := Fin 0 → ℂ
  have h := H ℂ Z Z ℂ ℂ ℂ (ℂ × ℂ) Z ⟨0, 0, LinearMap.id, e1 ℂ Z, e3 ℂ Z, e2 ℂ Z⟩
    ⟨0, LinearMap.id, 0, e3 ℂ Z, e2 ℂ Z, e1 ℂ Z⟩ 0 0 splitTriangle
    ⟨LinearMap.id, 0, 0, e2 ℂ Z, e1 ℂ Z, e3 ℂ Z⟩
    (by simp) (by simp [splitTriangle]) (by simp [splitTriangle]) (by simp) (by simp)
  simp [Z, Module.finrank_prod] at h
