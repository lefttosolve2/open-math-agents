import OMAStatements.S_mo_143998

open OMA.S_mo_143998
open CategoryTheory CategoryTheory.Limits

universe v u

lemma OMA.essentialMono_of_comp_left {A : Type u} [Category.{v} A] [Abelian A]
    {X Y E : A} (i : X ⟶ Y) (j : Y ⟶ E) [Mono j]
    (h : EssentialMono (i ≫ j)) : EssentialMono i := by
  letI : Mono (i ≫ j) := h.1
  refine ⟨mono_of_mono i j, ?_⟩
  intro Z f hf
  letI : Mono (i ≫ f) := hf
  letI : Mono (pushout.inr j f) := by infer_instance
  have hcomp : Mono ((i ≫ j) ≫ pushout.inl j f) := by
    rw [Category.assoc, pushout.condition, ← Category.assoc]
    infer_instance
  letI : Mono (pushout.inl j f) := h.2 _ _ hcomp
  letI : Mono (f ≫ pushout.inr j f) := by
    rw [← pushout.condition]
    infer_instance
  exact mono_of_mono f (pushout.inr j f)

theorem OMA.solution : type_of% @OMA.S_mo_143998.main := by
  intro C hC D hD hAC hAD F hex hp X Y i hi
  obtain ⟨E, j, hj⟩ := hex Y
  have hij : InjectiveEnvelope (i ≫ j) := by
    refine ⟨⟨?_, ?_⟩, hj.2⟩
    · letI : Mono i := hi.1
      letI : Mono j := hj.1.1
      infer_instance
    · intro Z f hf
      rw [Category.assoc] at hf
      exact hj.1.2 Z f (hi.2 Z (j ≫ f) hf)
  have hm := (hp (i ≫ j) hij).1
  rw [Functor.map_comp] at hm
  letI : Mono (F.map j) := (hp j hj).1.1
  exact OMA.essentialMono_of_comp_left (F.map i) (F.map j) hm
