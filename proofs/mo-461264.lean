import OMAStatements.S_mo_461264
import Mathlib

namespace D8PartitionThreshold
open OMA.S_mo_461264

lemma grid_colours (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (hn : n ≤ k*k) :
    ∃ c₁ c₂ : Fin n → Fin k,
      Function.Surjective c₁ ∧ Function.Surjective c₂ ∧
      (¬ ∀ x y, (c₁ x=c₁ y ↔ c₂ x=c₂ y)) ∧
      Function.Injective (fun x => (c₁ x,c₂ x)) := by
  classical
  let z : Fin k := ⟨0,by omega⟩
  let o : Fin k := ⟨1,by omega⟩
  have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z,o] at this
  let D : Finset (Fin k × Fin k) := Finset.univ.image (fun i => (i,i))
  have hd : D.card=k := by
    have hi : Function.Injective (fun i : Fin k => (i,i)) :=
      fun _ _ h => congrArg Prod.fst h
    simpa [D] using Finset.card_image_of_injective Finset.univ hi
  have hoff : (z,o) ∉ D := by
    intro h
    obtain ⟨i,hi,hio⟩ := Finset.mem_image.mp h
    exact hzo ((congrArg Prod.fst hio).symm.trans (congrArg Prod.snd hio))
  let U : Finset (Fin k × Fin k) := insert (z,o) D
  have hu : U.card=k+1 := by simp only [U,Finset.card_insert_of_notMem hoff,hd]
  obtain ⟨S,hUS,hSU,hS⟩ := Finset.exists_subsuperset_card_eq
    (s := U) (t := Finset.univ) (n := n) (Finset.subset_univ U)
    (by omega) (by simpa using hn)
  have hdiag (i : Fin k) : (i,i) ∈ S := by
    apply hUS
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  have ho : (z,o) ∈ S := hUS (Finset.mem_insert_self _ _)
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let c₁ : Fin n → Fin k := fun x => (e x).val.1
  let c₂ : Fin n → Fin k := fun x => (e x).val.2
  have hs₁ : Function.Surjective c₁ := by
    intro i
    refine ⟨e.symm ⟨(i,i),hdiag i⟩,?_⟩
    simp [c₁]
  have hs₂ : Function.Surjective c₂ := by
    intro i
    refine ⟨e.symm ⟨(i,i),hdiag i⟩,?_⟩
    simp [c₂]
  have hdif : ¬ ∀ x y, (c₁ x=c₁ y ↔ c₂ x=c₂ y) := by
    intro h
    let x := e.symm ⟨(z,z),hdiag z⟩
    let y := e.symm ⟨(z,o),ho⟩
    have he : c₂ x=c₂ y := (h x y).mp (by simp [c₁,x,y])
    exact hzo (by simpa [c₂,x,y] using he)
  refine ⟨c₁,c₂,hs₁,hs₂,hdif,?_⟩
  intro x y h
  apply e.injective
  apply Subtype.ext
  exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma pigeonhole (n k : ℕ) (h : k^2 < n) : Forced n k := by
  classical
  intro c₁ c₂ hs₁ hs₂ hdif
  by_contra hnone
  have hi : Function.Injective (fun x => (c₁ x,c₂ x)) := by
    intro x y he
    by_contra hxy
    exact hnone ⟨x,y,hxy,congrArg Prod.fst he,congrArg Prod.snd he⟩
  have hc : n ≤ k*k := by simpa using Fintype.card_le_of_injective _ hi
  rw [pow_two] at h
  omega

lemma full : ∀ n k : ℕ, 2 ≤ k → k < n → (Forced n k ↔ k^2 < n) := by
  classical
  intro n k hk hkn
  constructor
  · intro hf
    by_contra hbad
    have hn : n ≤ k*k := by simpa [pow_two] using Nat.le_of_not_gt hbad
    obtain ⟨c₁,c₂,hs₁,hs₂,hdif,hi⟩ := grid_colours n k hk hkn hn
    obtain ⟨x,y,hxy,h₁,h₂⟩ := hf c₁ c₂ hs₁ hs₂ hdif
    exact hxy (hi (Prod.ext h₁ h₂))
  · exact pigeonhole n k
end D8PartitionThreshold

theorem OMA.solution : type_of% @OMA.S_mo_461264.main := D8PartitionThreshold.full
