-- Uses iso_decomposition and matchings_complements_iso from the ancestor reduction
-- reductions/AlspachConjecture.alspach_conjecture.variants.even.R2.lean (imported).
import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1

open scoped Classical in
theorem OMA.solution :
    OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1.H1 := by
  intro n a J I hJ hI R hR
  obtain ⟨C, hc, hl⟩ := hR
  letI : DecidableRel (SimpleGraph.completeGraph (Fin n) \ J.spanningCoe).Adj :=
    fun a b => Classical.propDecidable _
  obtain ⟨f⟩ := OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2.matchings_complements_iso J I hJ hI
  exact OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2.iso_decomposition f hc hl
