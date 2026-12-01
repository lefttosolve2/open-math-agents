import OMAStatements.S_mo_114867
import Mathlib
open Set OMA.S_mo_114867
theorem OMA.solution : type_of% @OMA.S_mo_114867.main := by
  intro X _ A
  constructor
  · intro h U V hu hv ⟨x,hx,hxu⟩ ⟨y,hy,hyv⟩
    by_contra hn
    have hc : A ⊆ Uᶜ ∪ Vᶜ := by
      intro z hz
      by_cases zu : z ∈ U
      · exact Or.inr (fun zv => hn ⟨z,⟨hz,zu⟩,zv⟩)
      · exact Or.inl zu
    rcases h _ _ hu.isClosed_compl hv.isClosed_compl hc with h1|h2
    · exact h1 hx hxu
    · exact h2 hy hyv
  · intro h F G hf hg hc
    by_contra! hn
    obtain ⟨x,hx,hxf⟩ := Set.not_subset.mp hn.1
    obtain ⟨y,hy,hyg⟩ := Set.not_subset.mp hn.2
    obtain ⟨z,⟨hz,hzf⟩,hzg⟩ := h _ _ hf.isOpen_compl hg.isOpen_compl ⟨x,hx,hxf⟩ ⟨y,hy,hyg⟩
    exact (hc hz).elim hzf hzg