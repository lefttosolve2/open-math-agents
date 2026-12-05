import OMAStatements.S_mo_401944
import Mathlib

/-!
Take f x = (x, 0) and g x = (x, x). Both are smooth additive maps with first coordinate x,
so the exponential identities hold by definition; submodules of the field ℂ are its ideals,
hence trivial; and (1, 1) lies in the range of g but not in that of f.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401944.main := by
  refine ⟨(AddMonoidHom.id ℝ).prod 0, (AddMonoidHom.id ℝ).prod (AddMonoidHom.id ℝ), ?_, ?_,
    fun _ => rfl, fun _ => rfl, fun p => Ideal.eq_bot_or_top (p : Ideal ℂ),
    fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  · exact (contDiff_id.prodMk contDiff_const : ContDiff ℝ ⊤ (fun x : ℝ => (x, (0 : ℝ))))
  · exact (contDiff_id.prodMk contDiff_id : ContDiff ℝ ⊤ (fun x : ℝ => (x, x)))
  · intro h
    have h1 : ((1 : ℝ), (1 : ℝ)) ∈ Set.range ((AddMonoidHom.id ℝ).prod (AddMonoidHom.id ℝ)) :=
      ⟨1, rfl⟩
    rw [← h] at h1
    obtain ⟨x, hx⟩ := h1
    have h2 := congrArg Prod.snd hx
    exact zero_ne_one h2
