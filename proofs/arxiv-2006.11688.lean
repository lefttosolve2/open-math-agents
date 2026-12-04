import OMAStatements.S_arxiv_2006_11688
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11688.main := by
  intro k A B D E _ _ _ _ _ I a b
  intro includeZ includeZA
  apply Ideal.map_mono
  rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
  have hcomm : includeZ.comp (OMA.S_arxiv_2006_11688.specialize a) =
      (OMA.S_arxiv_2006_11688.specialize a).comp includeZA := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [includeZ, includeZA, OMA.S_arxiv_2006_11688.specialize]
    · intro i
      rcases i with i | i | i
      · simp [includeZ, includeZA, OMA.S_arxiv_2006_11688.specialize]
      · simp [includeZ, includeZA, OMA.S_arxiv_2006_11688.specialize,
          OMA.S_arxiv_2006_11688.keepWithoutZ]
      · simp [includeZ, includeZA, OMA.S_arxiv_2006_11688.specialize,
          OMA.S_arxiv_2006_11688.keepWithoutZ]
  rw [hcomm, ← Ideal.comap_comap]
  exact Ideal.comap_mono Ideal.le_comap_map
