import OMAStatements.S_arxiv_2607_05592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_05592.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have h2 := congrArg Prod.snd h
    simpa [OMA.S_arxiv_2607_05592.boundary] using h2
  · rintro ⟨a, b⟩
    simp only [OMA.S_arxiv_2607_05592.augmentation, OMA.S_arxiv_2607_05592.boundary,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, Set.mem_range,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨b, by omega, rfl⟩
    · rintro ⟨n, h1, h2⟩
      omega
  · intro n
    exact ⟨(n, 0), by simp [OMA.S_arxiv_2607_05592.augmentation]⟩
