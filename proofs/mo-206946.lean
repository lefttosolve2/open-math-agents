import OMAStatements.S_mo_206946
import Mathlib

open OMA.S_mo_206946 DihedralGroup
private abbrev G := DihedralGroup 4
private def good (g : G) : Prop := g = r 0 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2
private instance (g : G) : Decidable (good g) := by unfold good; infer_instance
private def H : Subgroup G where
  carrier := {g | good g}
  one_mem' := by change good 1; decide
  mul_mem' := by change ∀ {x y : G}, good x → good y → good (x*y); decide
  inv_mem' := by change ∀ {x : G}, good x → good x⁻¹; decide
private def a0 : G := sr 1
private def b0 : G := sr 0
private def q : F →* G := FreeGroup.lift (fun n => if n = 0 then a0 else b0)
private abbrev L := H.comap q
private def sign (g : G) : (ZMod 3)ˣ := if g = r 0 ∨ g = sr 2 then 1 else -1
private def c : L →* (ZMod 3)ˣ where
  toFun x := sign (q x.val)
  map_one' := by simp only [Subgroup.coe_one, map_one]; decide
  map_mul' x y := by
    have h : ∀ g h : G, good g → good h → sign (g*h) = sign g * sign h := by decide
    simpa only [Subgroup.coe_mul, map_mul] using h (q x.val) (q y.val) x.property y.property
private def s := (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp c
private theorem ac (x : L) (v : Fin 1 → ZMod 3) : act s x v = (c x : ZMod 3) • v := by
  simp [act,s, Matrix.GeneralLinearGroup.scalar, Matrix.mulVec, dotProduct, Matrix.scalar, funext_iff, Fin.forall_fin_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206946.main) := by
  intro main
  let a := FreeGroup.of 0
  have irr : IsIrred s := by
    refine ⟨by decide, fun W _ => ?_⟩
    by_cases h : W = ⊥
    · exact Or.inl h
    right
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hn : v 0 ≠ 0 := by intro e; apply hv0; ext i; fin_cases i; exact e
    apply top_unique
    intro w _
    convert W.smul_mem (w 0 / v 0) hv using 1
    ext i; fin_cases i; simp [hn]
  have fi : L.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
    exact Subgroup.index_ne_zero_of_finite
  apply main 3 1 L s (by decide) fi irr
  refine ⟨a, top_unique ?_⟩
  let K := Subgroup.closure (M s ∪ {a})
  have ha : a ∈ K := Subgroup.subset_closure (Or.inr rfl)
  have gen (n : ℕ) : FreeGroup.of n ∈ K := by
    by_cases hn : n = 0
    · simpa [hn,a] using ha
    let b := FreeGroup.of n
    let d := a*b*a⁻¹
    have qb : q b = b0 := by simp [b,q,hn]
    have qa : q a = a0 := by simp [a,q]
    have qd : q d = a0*b0*a0⁻¹ := by simp [d,qb,qa]
    have hb : b ∈ L := by change good (q b); rw [qb]; decide
    have hd : d ∈ L := by change good (q d); rw [qd]; decide
    let x : L := ⟨b,hb⟩
    let y : L := ⟨d,hd⟩
    have cx : c x = -1 := by change sign (q b) = _; rw [qb]; decide
    have cy : c y = 1 := by change sign (q d) = _; rw [qd]; decide
    have h2 : b*b ∈ K := by
      apply Subgroup.subset_closure; left; refine ⟨L.mul_mem hb hb, ?_⟩; intro f hf
      change f (x*x) = 0
      rw [hf,ac,cx]; simp
    have h3 : d*(d*d) ∈ K := by
      apply Subgroup.subset_closure; left; refine ⟨L.mul_mem hd (L.mul_mem hd hd), ?_⟩; intro f hf
      change f (y*(y*y)) = 0
      rw [hf,hf,ac,ac,cy]; ext i; simp; exact (by decide : ∀ z : ZMod 3, z+(z+z)=0) _
    have hh := K.mul_mem (K.mul_mem (K.inv_mem ha) h3) ha
    have hh' : a⁻¹ * (d*(d*d)) * a = b*(b*b) := by dsimp [d]; group
    rw [hh'] at hh
    simpa [mul_assoc] using K.mul_mem hh (K.inv_mem h2)
  intro z _
  exact FreeGroup.induction_on z K.one_mem gen (fun _ h => K.inv_mem h) (fun _ _ => K.mul_mem)
