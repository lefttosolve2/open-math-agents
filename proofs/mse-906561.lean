import OMAStatements.S_mse_906561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_906561.main := by
  intro G _
  refine ⟨(MonoidHom.id G).prod (MonoidHom.id G), fun a b h => (Prod.ext_iff.1 h).1, ?_⟩
  rintro ⟨a, b⟩
  constructor
  · rintro ⟨g, hg⟩
    have := Prod.ext_iff.1 hg
    simp at this
    exact this.1.symm.trans this.2
  · intro h
    simp only at h
    subst h
    exact ⟨a, rfl⟩
