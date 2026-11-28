import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1

-- Problem: Erdos101.erdos_101.R3.H2.R1.H2.R1.H1
-- Credit: @mijuny

namespace Aux_44900

open EuclideanGeometry
open scoped Classical

lemma exists_anchor_roles {V L I : Type*} [Fintype V] [Fintype L] [Fintype I]
    [Nonempty I] (w : L → I ↪ V) :
    ∃ (c : V → I) (S : Finset L),
      Fintype.card L ≤ Fintype.card I ^ Fintype.card I * S.card ∧
      ∀ l ∈ S, ∀ i, c (w l i) = i := by
  let Col := V → I
  let Good (c : Col) := {l : L // ∀ i, c (w l i) = i}
  let paint (l : L) (c : Col) : Col := fun v =>
    if h : ∃ i, w l i = v then Classical.choose h else c v
  have painted (l : L) (c : Col) (i : I) : paint l c (w l i) = i := by
    have h : ∃ j, w l j = w l i := ⟨i, rfl⟩
    change (if h' : ∃ j, w l j = w l i then Classical.choose h' else c (w l i)) = i
    rw [dif_pos h]
    exact (w l).injective (Classical.choose_spec h)
  let Code := (Σ c : Col, Good c) × (I → I)
  let encode : L × Col → Code := fun ⟨l, c⟩ =>
    (⟨paint l c, ⟨l, painted l c⟩⟩, fun i => c (w l i))
  have hinj : Function.Injective encode := by
    rintro ⟨l, c⟩ ⟨l', c'⟩ h
    have hl : l = l' := congrArg (fun z : Code => z.1.2.1) h
    subst l'
    have hp : paint l c = paint l c' := congrArg (fun z : Code => z.1.1) h
    have hv : (fun i => c (w l i)) = (fun i => c' (w l i)) :=
      congrArg (fun z : Code => z.2) h
    apply congrArg (Prod.mk l)
    funext v
    by_cases hmem : ∃ i, w l i = v
    · obtain ⟨i, rfl⟩ := hmem
      exact congrFun hv i
    · simpa [paint, hmem] using congrFun hp v
  have counted : Fintype.card L * Fintype.card Col ≤
      (∑ c : Col, Fintype.card (Good c)) * Fintype.card I ^ Fintype.card I := by
    simpa only [Code, Fintype.card_prod, Fintype.card_sigma,
      Fintype.card_fun] using Fintype.card_le_of_injective encode hinj
  have colors_nonempty : (Finset.univ : Finset Col).Nonempty :=
    ⟨fun _ => Classical.choice ‹Nonempty I›, Finset.mem_univ _⟩
  obtain ⟨c, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c : Col => Fintype.card (Good c)) colors_nonempty
  have hsum : (∑ d : Col, Fintype.card (Good d)) ≤
      Fintype.card Col * Fintype.card (Good c) := calc
    _ ≤ ∑ _d : Col, Fintype.card (Good c) := Finset.sum_le_sum hmax
    _ = _ := by simp [Finset.sum_const]
  have all := counted.trans (Nat.mul_le_mul_right (Fintype.card I ^ Fintype.card I) hsum)
  have drop : Fintype.card Col * Fintype.card L ≤
      Fintype.card Col * (Fintype.card I ^ Fintype.card I * Fintype.card (Good c)) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using all
  have hpos : 0 < Fintype.card Col :=
    Fintype.card_pos_iff.mpr ⟨fun _ => Classical.choice ‹Nonempty I›⟩
  refine ⟨c, Finset.univ.filter (fun l : L => ∀ i, c (w l i) = i), ?_,
    fun l hl => (Finset.mem_filter.mp hl).2⟩
  simpa only [Good, Fintype.card_subtype] using Nat.le_of_mul_le_mul_left drop hpos

end Aux_44900

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1.H1 := by
  classical
  intro A f hinj
  let V : Finset ℝ² := A.biUnion (fun L => (Finset.univ : Finset (Fin 4 × Fin 4)).image (f L))
  have hmemV : ∀ (L : ↥A) (s : Fin 4 × Fin 4), f L.1 s ∈ V := fun L s =>
    Finset.mem_biUnion.mpr ⟨L.1, L.2, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
  let w : ↥A → (Fin 4 × Fin 4) ↪ ↥V := fun L =>
    ⟨fun s => ⟨f L.1 s, hmemV L s⟩,
     fun s₁ s₂ h => hinj L.1 L.2 (congrArg Subtype.val h)⟩
  obtain ⟨c, S, hc, hS⟩ := Aux_44900.exists_anchor_roles w
  let χ : ℝ² → Fin 4 × Fin 4 := fun x => if h : x ∈ V then c ⟨x, h⟩ else (0, 0)
  let G : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => ∀ s, χ (f L s) = s)
  refine ⟨χ, G, Finset.filter_subset _ _, ?_, fun L hL => (Finset.mem_filter.mp hL).2⟩
  have hcard16 : Fintype.card (Fin 4 × Fin 4) = 16 := by decide
  rw [hcard16, Fintype.card_coe] at hc
  apply hc.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun L : ↥A => L.1)
  · intro L hL
    have hgood : ∀ s, c (w L s) = s := hS L hL
    refine Finset.mem_filter.mpr ⟨L.2, fun s => ?_⟩
    have hs := hgood s
    change c ⟨f L.1 s, hmemV L s⟩ = s at hs
    simp only [χ, dif_pos (hmemV L s)]
    exact hs
  · intro _ _ _ _ h
    exact Subtype.ext h
