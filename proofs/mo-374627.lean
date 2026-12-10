import OMAStatements.S_mo_374627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374627.main := by
  rintro ⟨U, hU, hd, K, _, _, _, _, e, hemb, hde⟩
  have hiso : ∀ n : ℕ, IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    intro n
    have : ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) = (fun m : ℕ => (m : OnePoint ℕ)) '' {n} := by
      simp
    rw [this, OnePoint.isOpen_image_coe]
    exact isOpen_discrete _
  have hmem : ∀ n : ℕ, (n : OnePoint ℕ) ∈ U := by
    intro n
    obtain ⟨y, hy1, hy2⟩ := hd.inter_open_nonempty _ (hiso n) ⟨_, rfl⟩
    rw [Set.mem_singleton_iff] at hy1
    rw [← hy1]; exact hy2
  set a : U := ⟨(0 : ℕ), hmem 0⟩ with ha
  set b : U := ⟨(1 : ℕ), hmem 1⟩ with hb
  have hopen : IsOpen ({a} : Set U) := by
    have : ({a} : Set U) = Subtype.val ⁻¹' {((0 : ℕ) : OnePoint ℕ)} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage, ha]
      exact Subtype.ext_iff
    rw [this]
    exact (hiso 0).preimage continuous_subtype_val
  obtain ⟨t, ht, hta⟩ := hemb.isInducing.isOpen_iff.1 hopen
  have hat : e a ∈ t := by
    have : a ∈ e ⁻¹' t := by rw [hta]; rfl
    exact this
  have hsub : t ⊆ {e a} := by
    intro y hy
    have h1 := hde.open_subset_closure_inter ht hy
    have h2 : t ∩ Set.range e ⊆ {e a} := by
      rintro _ ⟨hyt, u, rfl⟩
      have : u ∈ e ⁻¹' t := hyt
      rw [hta] at this
      rw [Set.mem_singleton_iff.1 this]; rfl
    exact (closure_minimal h2 isClosed_singleton) h1
  have heq : t = {e a} := Set.Subset.antisymm hsub (by simpa using hat)
  have hclopen : IsClopen ({e a} : Set K) := ⟨isClosed_singleton, heq ▸ ht⟩
  have huniv := hclopen.eq_univ ⟨_, rfl⟩
  have : e b = e a := by
    have : e b ∈ ({e a} : Set K) := by rw [huniv]; trivial
    exact this
  have := hemb.injective this
  have h01 : ((1 : ℕ) : OnePoint ℕ) = ((0 : ℕ) : OnePoint ℕ) := congrArg Subtype.val this
  simp at h01