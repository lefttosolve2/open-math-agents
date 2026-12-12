import OMAStatements.S_mo_331904

namespace OMA.S_mo_331904.Aux
open CategoryTheory CategoryTheory.Limits OMA.S_mo_331904

universe u v w

variable {C : Type v} [Category.{u} C] [Preadditive C]

lemma all_zero {D : Type w} [Category.{u} D] (F : C ⥤ D) [F.Faithful] (I : Type u) (r : I → D)
    (hr : ∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X)) (hc : HasCoproducts.{u} C) (Y : C) :
    IsZero Y := by
  classical
  by_contra hY
  have h1 : 𝟙 Y ≠ 0 := fun h => hY ((IsZero.iff_id_eq_zero Y).2 h)
  let J := Σ i j : I, (r i ⟶ r j)
  have : HasColimitsOfShape (Discrete J) C := hc J
  let P := ∐ (fun _ : J => Y)
  let φ : Set J → (P ⟶ Y) := fun S => Sigma.desc (fun j => if j ∈ S then 𝟙 Y else 0)
  have hφ : Function.Injective φ := by
    intro S T h
    ext j
    have := congrArg (fun g => Sigma.ι (fun _ : J => Y) j ≫ g) h
    simp only [φ, Sigma.ι_desc] at this
    by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp only [hS, hT, if_true, if_false] at this
    · exact iff_of_true hS hT
    · exact absurd this h1
    · exact absurd this.symm h1
    · exact iff_of_false hS hT
  obtain ⟨i0, ⟨e0⟩⟩ := hr P
  obtain ⟨j0, ⟨e1⟩⟩ := hr Y
  let ψ0 : (P ⟶ Y) → (r i0 ⟶ r j0) := fun g => e0.hom ≫ F.map g ≫ e1.inv
  have hψ0 : Function.Injective ψ0 := by
    intro g g' h
    apply F.map_injective
    simpa [ψ0, cancel_epi, cancel_mono] using h
  let ψ : (P ⟶ Y) → J := fun g => ⟨i0, j0, ψ0 g⟩
  have hψ : Function.Injective ψ := by
    intro g g' h
    apply hψ0
    have h1 : (⟨i0, ⟨j0, ψ0 g⟩⟩ : J) = ⟨i0, ⟨j0, ψ0 g'⟩⟩ := h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    exact eq_of_heq (Sigma.mk.inj_iff.1 h2).2
  exact Function.cantor_injective (ψ ∘ φ) (hψ.comp hφ)

lemma classify (hz : HasCoproducts.{u} C → ∀ Y : C, IsZero Y) : Classification C := by
  classical
  refine ⟨⟨fun h => ⟨?_, hz h⟩, fun ⟨⟨X0⟩, hall⟩ => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have : HasColimitsOfShape (Discrete PEmpty.{u+1}) C := h PEmpty
    exact ⟨∐ (fun x : PEmpty.{u+1} => (x.elim : C))⟩
  · intro J
    constructor
    intro K
    exact HasColimit.mk
      { cocone :=
          { pt := X0
            ι := { app := fun j => (hall _).to_ X0
                   naturality := by intros; apply (hall _).eq_of_src } }
        isColimit :=
          { desc := fun s => (hall X0).to_ s.pt
            fac := fun s j => (hall _).eq_of_src _ _
            uniq := fun s m _ => (hall X0).eq_of_src _ _ } }
  · intro X I A s _
    have hz' := hz h
    refine ⟨fun p q _ => ?_, fun g => ⟨0, (hz' X).eq_of_src _ _⟩⟩
    ext i
    exact (hz' X).eq_of_src _ _
  · intro G P _ hclosed
    have hz' := hz h
    ext X
    simp only [Set.mem_univ, iff_true]
    let s : Cofan (fun x : PEmpty.{u+1} => (x.elim : C)) := Cofan.mk X (fun x => x.elim)
    have hs : IsColimit s := Cofan.IsColimit.mk s (fun t => (hz' X).to_ t.pt)
      (fun t j => j.elim) (fun t m _ => (hz' X).eq_of_src _ _)
    exact hclosed PEmpty _ s hs (fun i => i.elim)

end OMA.S_mo_331904.Aux

open CategoryTheory CategoryTheory.Limits OMA.S_mo_331904 OMA.S_mo_331904.Aux in
/-- Freyd's argument: if C had all u-small coproducts and a nonzero object Y, then Set J embeds in
Hom(∐_J Y, Y), which embeds in J = Σ i j, Hom(r i, r j) via the faithful F, contradicting Cantor;
so only the all-zero case occurs, where every clause is trivial. -/
theorem OMA.solution : type_of% @OMA.S_mo_331904.main := by
  intro C _ _ D _ F _
  refine ⟨fun I r hr => classify (fun h => all_zero F I r hr h), fun R _ Q hQ => ?_⟩
  let I := Σ n : ℕ, Submodule R (Fin n → R)
  let r : I → D := fun i => Q.obj (ModuleCat.of R ((Fin i.1 → R) ⧸ i.2))
  refine classify (fun h => all_zero F I r ?_ h)
  intro X
  obtain ⟨M, hM, ⟨e⟩⟩ := hQ X
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  refine ⟨⟨n, LinearMap.ker f⟩, ⟨?_⟩⟩
  exact Q.mapIso (f.quotKerEquivOfSurjective hf).toModuleIso ≪≫ e
