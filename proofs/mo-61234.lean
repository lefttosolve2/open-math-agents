import OMAStatements.S_mo_61234

namespace OMA.S_mo_61234_proof

open OMA.S_mo_61234

private abbrev m0 : Fin 2 → ℕ := fun _ => 1
private abbrev o0 : Fin 2 → ℕ := fun _ => 2

private def sigmaFun (r : (i : Fin 2) → Fin (o0 i)) : (i : Fin 2) → Fin (o0 i) :=
  if r 0 = 0 then fun i => if i = 0 then 0 else 1 - r 1 else r

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

private lemma sigmaFun_involutive (r : (i : Fin 2) → Fin (o0 i)) :
    sigmaFun (sigmaFun r) = r := by
  funext i
  rcases fin2_cases (r 0) with h0 | h0
  · simp only [sigmaFun, h0, ↓reduceIte]
    rcases fin2_cases i with rfl | rfl
    · simp [h0]
    · rcases fin2_cases (r 1) with h1 | h1 <;> simp [h1]
  · simp [sigmaFun, h0]

private def Tlin : Behavior m0 o0 ≃ₗ[ℝ] Behavior m0 o0 where
  toFun b s r := b s (sigmaFun r)
  invFun b s r := b s (sigmaFun r)
  left_inv b := by
    funext s r
    simp [sigmaFun_involutive]
  right_inv b := by
    funext s r
    simp [sigmaFun_involutive]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def actStrat (v : Strategy m0 o0) : Strategy m0 o0 :=
  fun i _ => sigmaFun (fun j => v j 0) i

private lemma actStrat_involutive (v : Strategy m0 o0) :
    actStrat (actStrat v) = v := by
  funext i s
  have hs : s = 0 := Subsingleton.elim s 0
  subst hs
  change sigmaFun (sigmaFun (fun j => v j 0)) i = v i 0
  rw [sigmaFun_involutive]

private lemma Tlin_vertex (v : Strategy m0 o0) :
    Tlin (vertex v) = vertex (actStrat v) := by
  funext s r
  have hiff : (sigmaFun r = fun i => v i (s i)) ↔ (r = fun i => actStrat v i (s i)) := by
    have hs : ∀ i : Fin 2, s i = 0 := fun i => Subsingleton.elim (s i) 0
    have hvs : (fun i => v i (s i)) = (fun i => v i 0) := funext fun i => by rw [hs i]
    have has : (fun i => actStrat v i (s i)) = sigmaFun (fun j => v j 0) := rfl
    rw [hvs, has]
    constructor
    · intro h
      rw [← sigmaFun_involutive r, h]
    · intro h
      rw [h, sigmaFun_involutive]
  simp only [Tlin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, vertex]
  by_cases h1 : sigmaFun r = fun i => v i (s i)
  · rw [if_pos h1, if_pos (hiff.mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]

private lemma Tlin_image_range_vertex :
    (Tlin.toLinearMap : Behavior m0 o0 → Behavior m0 o0) ''
        Set.range (vertex (m := m0) (o := o0)) =
      Set.range (vertex (m := m0) (o := o0)) := by
  ext b
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨actStrat v, (Tlin_vertex v).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨vertex (actStrat v), ⟨actStrat v, rfl⟩, ?_⟩
    exact (Tlin_vertex (actStrat v)).trans (by rw [actStrat_involutive])

private lemma Tlin_image_bell :
    (Tlin.toEquiv : Behavior m0 o0 → Behavior m0 o0) '' bell m0 o0 = bell m0 o0 := by
  change Tlin.toLinearMap '' convexHull ℝ (Set.range (vertex (m := m0) (o := o0))) =
    convexHull ℝ (Set.range (vertex (m := m0) (o := o0)))
  rw [LinearMap.image_convexHull]
  congr 1
  exact Tlin_image_range_vertex

private lemma linearEquiv_preserves_face {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E ≃ₗ[ℝ] E) {B F : Set E} (hB : L '' B = B)
    (hF : Convex ℝ F ∧ IsExtreme ℝ B F) :
    Convex ℝ (L '' F) ∧ IsExtreme ℝ B (L '' F) := by
  rcases hF with ⟨hconv, hext⟩
  refine ⟨hconv.linear_image L.toLinearMap, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [← hB]
    exact ⟨y, hext.1 hy, rfl⟩
  · intro x hx y hy z hz hseg
    rcases hz with ⟨z0, hz0, rfl⟩
    have hx' : L.symm x ∈ B := by
      rw [← hB] at hx
      rcases hx with ⟨x0, hx0, rfl⟩
      simpa using hx0
    have hy' : L.symm y ∈ B := by
      rw [← hB] at hy
      rcases hy with ⟨y0, hy0, rfl⟩
      simpa using hy0
    have hseg' : z0 ∈ openSegment ℝ (L.symm x) (L.symm y) := by
      rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have h1 := congrArg L.symm hcomb
      simpa [map_add, map_smul] using h1
    have hmem := hext.2 hx' hy' hz0 hseg'
    exact ⟨L.symm x, hmem, L.apply_symm_apply x⟩

private lemma vertex_injective : Function.Injective (vertex (m := m0) (o := o0)) := by
  intro v1 v2 h
  funext i s
  have hs : s = 0 := Subsingleton.elim s 0
  subst hs
  have hval := congrFun (congrFun h (fun _ => 0)) (fun j => v1 j 0)
  simp only [vertex, ↓reduceIte] at hval
  split_ifs at hval with heq
  · exact congrFun heq i
  · norm_num at hval

private lemma not_relabeling (L : Relabeling m0 o0) :
    ∃ v : Strategy m0 o0, Tlin.toEquiv (vertex v) ≠ vertex (L.act v) := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hact : ∀ v : Strategy m0 o0, actStrat v = L.act v := fun v =>
    vertex_injective ((Tlin_vertex v).symm.trans (h v))
  let v00 : Strategy m0 o0 := fun _ _ => 0
  let v10 : Strategy m0 o0 := fun i _ => if i = 0 then 1 else 0
  let k : Fin 2 := L.party.symm 1
  have hk : L.party k = 1 := L.party.apply_symm_apply 1
  have hsame : L.act v00 k 0 = L.act v10 k 0 := by
    simp [Relabeling.act, hk, v00, v10]
  have hact_eq : actStrat v00 k 0 = actStrat v10 k 0 := by
    rw [hact v00, hact v10, hsame]
  rcases fin2_cases k with hk0 | hk1
  · rw [hk0] at hact_eq
    simp [actStrat, sigmaFun, v00, v10] at hact_eq
  · rw [hk1] at hact_eq
    simp [actStrat, sigmaFun, v00, v10] at hact_eq

end OMA.S_mo_61234_proof

theorem OMA.solution : type_of% @OMA.S_mo_61234.main := by
  refine ⟨2, OMA.S_mo_61234_proof.m0, OMA.S_mo_61234_proof.o0, by decide, ?_,
    OMA.S_mo_61234_proof.Tlin.toEquiv, OMA.S_mo_61234_proof.Tlin_image_bell, ?_,
    OMA.S_mo_61234_proof.not_relabeling⟩
  · intro _
    exact ⟨Nat.zero_lt_one, Nat.zero_lt_two⟩
  · intro F
    constructor
    · intro hF
      exact OMA.S_mo_61234_proof.linearEquiv_preserves_face
        OMA.S_mo_61234_proof.Tlin OMA.S_mo_61234_proof.Tlin_image_bell hF
    · intro hFT
      have hBsymm :
          OMA.S_mo_61234_proof.Tlin.symm '' OMA.S_mo_61234.bell
              OMA.S_mo_61234_proof.m0 OMA.S_mo_61234_proof.o0 =
            OMA.S_mo_61234.bell OMA.S_mo_61234_proof.m0 OMA.S_mo_61234_proof.o0 := by
        conv_lhs => rw [← OMA.S_mo_61234_proof.Tlin_image_bell]
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨OMA.S_mo_61234_proof.Tlin x, ⟨x, hx, rfl⟩, by simp⟩
      have hres := OMA.S_mo_61234_proof.linearEquiv_preserves_face
        OMA.S_mo_61234_proof.Tlin.symm hBsymm hFT
      have hFF :
          OMA.S_mo_61234_proof.Tlin.symm ''
              (OMA.S_mo_61234_proof.Tlin.toEquiv '' F) = F := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨OMA.S_mo_61234_proof.Tlin x, ⟨x, hx, rfl⟩, by simp⟩
      rwa [hFF] at hres
