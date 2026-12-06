import OMAStatements.S_mo_321336
import Mathlib
open CategoryTheory TensorProduct OMA.S_mo_321336
private abbrev K := ZMod 2
private noncomputable def c (a : K) : F K ⟶ F K where
  app R := TypeCat.ofHom fun _ => a ⊗ₜ[ℤ] (1 : R.obj)
  naturality X Y f := by
    ext x
    change a ⊗ₜ[ℤ] (1 : Y.obj) = (Algebra.TensorProduct.map (AlgHom.id ℤ K) f.hom.hom.toIntAlgHom) (a ⊗ₜ[ℤ] 1)
    simp
private def R : C := ⟨CommRingCat.of K, Or.inl (inferInstanceAs (Finite K))⟩
private noncomputable def ev (f : F K ⟶ F K) (x : K) : K :=
  Algebra.TensorProduct.lmul' ℤ (f.app R (x ⊗ₜ[ℤ] (1 : K)))
private lemma ec (a x : K) : ev (c a) x = a := by change Algebra.TensorProduct.lmul' ℤ (a ⊗ₜ[ℤ] (1 : K)) = a; simp [Algebra.TensorProduct.lmul', Algebra.TensorProduct.lmul'']
private lemma ei (x : K) : ev (𝟙 (F K)) x = x := by change Algebra.TensorProduct.lmul' ℤ (x ⊗ₜ[ℤ] (1 : K)) = x; simp [Algebra.TensorProduct.lmul', Algebra.TensorProduct.lmul'']
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321336.main) := by
  intro H
  obtain ⟨e⟩ := H K
  obtain ⟨a,ha⟩ := e.surjective (c 0)
  obtain ⟨b,hb⟩ := e.surjective (c 1)
  obtain ⟨d,hd⟩ := e.surjective (𝟙 _)
  have h : a = b ∨ a = d ∨ b = d := by exact (by decide : ∀ u v w : K, u = v ∨ u = w ∨ v = w) a b d
  rcases h with h|h|h
  · have := congrArg (fun f => ev f 0) (ha.symm.trans (h.symm ▸ hb)); simp [ec] at this
  · have := congrArg (fun f => ev f 1) (ha.symm.trans (h.symm ▸ hd)); simp [ec,ei] at this
  · have := congrArg (fun f => ev f 0) (hb.symm.trans (h.symm ▸ hd)); simp [ec,ei] at this
