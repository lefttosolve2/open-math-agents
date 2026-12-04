import OMAStatements.S_mo_269769

open OMA.S_mo_269769
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_269769.main := by
  intro E _ _ _ A B hA hB hAn hBn
  constructor
  · intro h
    obtain ⟨f, u, hsep, hu⟩ :=
      geometric_hahn_banach_closed_point (hA.sub hB).closure isClosed_closure h
    rw [map_zero] at hu
    have hgap (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ B) :
        f a - f b < u := by
      have hab : a - b ∈ A - B := Set.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩
      simpa only [map_sub] using hsep (a - b) (subset_closure hab)
    obtain ⟨a₀, ha₀⟩ := hAn
    obtain ⟨b₀, hb₀⟩ := hBn
    have hf : f ≠ 0 := by
      intro he
      have hh := hgap a₀ ha₀ b₀ hb₀
      simp [he] at hh
      exact (not_lt_of_ge (le_of_lt hu)) hh
    have hupper (b : E) (hb : b ∈ B) : ∀ y ∈ f '' A, y ≤ f b + u := by
      rintro y ⟨a, ha, rfl⟩
      linarith [hgap a ha b hb]
    have hbounded : BddAbove (f '' A) := ⟨f b₀ + u, hupper b₀ hb₀⟩
    refine ⟨f, sSup (f '' A), -u, hf, neg_pos.mpr hu, ?_, ?_⟩
    · intro a ha
      exact le_csSup hbounded (Set.mem_image_of_mem f ha)
    · intro b hb
      have hc : sSup (f '' A) ≤ f b + u :=
        csSup_le ⟨f a₀, Set.mem_image_of_mem f ha₀⟩ (hupper b hb)
      linarith
  · rintro ⟨f, c, ε, _, hε, ha, hb⟩
    have hsub : A - B ⊆ {x : E | f x ≤ -ε} := by
      intro x hx
      obtain ⟨a, haA, b, hbB, rfl⟩ := Set.mem_sub.mp hx
      change f (a - b) ≤ -ε
      rw [map_sub]
      linarith [ha a haA, hb b hbB]
    have hclosed : IsClosed {x : E | f x ≤ -ε} :=
      isClosed_le f.continuous continuous_const
    intro hz
    have hfz : f (0 : E) ≤ -ε := closure_minimal hsub hclosed hz
    rw [map_zero] at hfz
    linarith
