import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R1

-- Step Erdos357.erdos_357.variants.monotone.parts.i.R1.H2: hypothesis H2 of reduction
-- Erdos357.erdos_357.variants.monotone.parts.i.R1
-- Credit: @richardhazinski-create
-- H2 := ∀ n, Erdos357.h n = Erdos357.f n
-- Proof: the two sets under `sSup` coincide. A strictly monotone sequence is monotone; conversely
-- singletons `{i}` are order-connected, so distinct interval sums make `a` injective, and a
-- monotone injective map on `Fin k` is strictly monotone.

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1.H2 := by
  intro n
  unfold Erdos357.h Erdos357.f
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, hr, hm, hd⟩
    refine ⟨a, hr, hm.strictMono_of_injective ?_, hd⟩
    intro i j hij
    have hi : ({i} : Finset (Fin k)) ∈ {J : Finset (Fin k) | (J : Set (Fin k)).OrdConnected} := by
      simp only [Set.mem_setOf_eq, Finset.coe_singleton]; exact Set.ordConnected_singleton
    have hj : ({j} : Finset (Fin k)) ∈ {J : Finset (Fin k) | (J : Set (Fin k)).OrdConnected} := by
      simp only [Set.mem_setOf_eq, Finset.coe_singleton]; exact Set.ordConnected_singleton
    have := hd hi hj (by simpa using hij)
    simpa using this
  · rintro ⟨a, hr, hm, hd⟩
    exact ⟨a, hr, hm.monotone, hd⟩
