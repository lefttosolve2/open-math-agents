import OMAStatements.S_mo_120901

open OMA.S_mo_120901
open Bundle
open scoped Manifold ContDiff

def oma120901TransportFiber {M : Type*} {E : M → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    {x y : M} (h : x = y) : E x →ₗ[ℂ] E y := by
  cases h
  exact LinearMap.id

theorem oma120901TransportFiber_total {M F : Type*} {E : M → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    {x y : M} (h : x = y) (v : E x) :
    (TotalSpace.mk y (oma120901TransportFiber h v) : TotalSpace F E) = TotalSpace.mk x v := by
  cases h
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_120901.main := by
  classical
  intro G M V F _ _ _ _ _ _ _ _ E _ _ _ _ _ _ _ base_hol L lift_hol lift_one lift_mul
  let S := ContMDiffSection (𝓘(ℂ, V)) F ⊤ E
  let P (s : S) (x : M) : TotalSpace F E := TotalSpace.mk x (s x)
  let T (g : G) (p : TotalSpace F E) : TotalSpace F E :=
    TotalSpace.mk (g • p.proj) (L g p.proj p.snd)
  let B (g : G) (x : M) : E (g⁻¹ • x) →ₗ[ℂ] E x :=
    (oma120901TransportFiber (by rw [← mul_smul, mul_inv_cancel, one_smul])).comp (L g (g⁻¹ • x))
  have hB (g : G) (s : S) (x : M) :
      (TotalSpace.mk x (B g x (s (g⁻¹ • x))) : TotalSpace F E) =
        T g (P s (g⁻¹ • x)) := by
    exact oma120901TransportFiber_total _ _
  have hS (g : G) (s : S) :
      ContMDiff (𝓘(ℂ, V)) ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ⊤
        (fun x : M => (TotalSpace.mk x (B g x (s (g⁻¹ • x))) : TotalSpace F E)) := by
    have hs : ContMDiff (𝓘(ℂ, V)) ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ⊤ (P s) := s.2
    simp only [hB]
    exact (lift_hol g).comp (hs.comp (base_hol g⁻¹))
  let A (g : G) : Module.End ℂ S :=
    { toFun := fun s => ⟨fun x => B g x (s (g⁻¹ • x)), hS g s⟩
      map_add' := by
        intro s t
        ext x
        change B g x (s (g⁻¹ • x) + t (g⁻¹ • x)) =
          B g x (s (g⁻¹ • x)) + B g x (t (g⁻¹ • x))
        exact map_add _ _ _
      map_smul' := by
        intro c s
        ext x
        change B g x (c • s (g⁻¹ • x)) = c • B g x (s (g⁻¹ • x))
        exact map_smul _ _ _ }
  have hA (g : G) (s : S) (x : M) : P (A g s) x = T g (P s (g⁻¹ • x)) :=
    hB g s x
  have hT (g h : G) (p : TotalSpace F E) : T (g * h) p = T g (T h p) :=
    lift_mul g h p
  have hInj (x : M) : Function.Injective (fun v : E x => (TotalSpace.mk x v : TotalSpace F E)) := by
    intro v w h
    injection h
  let ρ : Representation ℂ G S :=
    { toFun := A
      map_one' := by
        apply LinearMap.ext
        intro s
        ext x
        apply hInj x
        change P (A 1 s) x = P s x
        rw [hA, inv_one, one_smul]
        exact lift_one _
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro s
        ext x
        apply hInj x
        change P (A (g * h) s) x = P (A g (A h s)) x
        calc
          P (A (g * h) s) x = T (g * h) (P s ((g * h)⁻¹ • x)) := hA _ _ _
          _ = T g (T h (P s (h⁻¹ • (g⁻¹ • x)))) := by
            rw [hT, mul_inv_rev, mul_smul]
          _ = P (A g (A h s)) x := by
            rw [hA, hA] }
  exact ⟨ρ, hA⟩
