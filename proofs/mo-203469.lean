import OMAStatements.S_mo_203469
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  classical
  intro C _ A B D f g _ _ _ hg _ _
  by_contra! h
  apply hg
  constructor
  intro T u v huv
  obtain ⟨P,e,a,he,ha⟩ := h T u
  obtain ⟨Q,d,b,hd,hb⟩ := h P (e ≫ v)
  let : Epi e := he
  let : Epi d := hd
  have hab : d ≫ a = b := by
    apply (cancel_mono (f ≫ g)).mp
    calc
      (d ≫ a) ≫ (f ≫ g) = d ≫ (e ≫ (u ≫ g)) := by
        simp only [← Category.assoc,ha]
      _ = d ≫ (e ≫ (v ≫ g)) := by rw [huv]
      _ = b ≫ (f ≫ g) := by
        rw [← Category.assoc e v g,← Category.assoc d, hb,Category.assoc]
  apply (cancel_epi e).mp
  apply (cancel_epi d).mp
  calc
    d ≫ (e ≫ u) = (d ≫ a) ≫ f := by rw [ha,Category.assoc]
    _ = b ≫ f := by rw [hab]
    _ = d ≫ (e ≫ v) := hb.symm
