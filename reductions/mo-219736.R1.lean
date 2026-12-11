import OMAStatements.S_mo_219736

-- Reduction mo-219736.R1 of A meager subgroup of the real line, which cannot be covered by countably many closed subsets of measure zero?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_219736_R1

open MeasureTheory

private theorem signed_sum_mono {S T : Set ℝ} (h : T ⊆ S) {l : List ℝ}
    (hl : ∀ x ∈ l, x ∈ T ∨ -x ∈ T) : ∀ x ∈ l, x ∈ S ∨ -x ∈ S :=
  fun x hx => (hl x hx).elim (fun hxt => Or.inl (h hxt)) (fun hxt => Or.inr (h hxt))

/-- A nonmeagre trace on a compact nowhere dense support with all finite signed sums null. -/
def H1 : Prop :=
  ∃ (K S : Set ℝ), IsCompact K ∧ IsNowhereDense K ∧ S ⊆ K ∧
    (∀ U : Set K, IsOpen U → U.Nonempty → 0 < volume (Subtype.val '' U)) ∧
    ¬ IsMeagre ((Subtype.val : K → ℝ) ⁻¹' S) ∧
    ∀ n : ℕ, volume {z : ℝ | ∃ l : List ℝ, l.length = n ∧
      (∀ x ∈ l, x ∈ S ∨ -x ∈ S) ∧ l.sum = z} = 0

/-- A nonmeagre trace with null signed sums can be thinned to retain a nonmeagre
trace while making every fixed-length signed sumset meagre in the line. -/
def H2 : Prop :=
  ∀ (K S : Set ℝ), IsCompact K → IsNowhereDense K → S ⊆ K →
    (∀ U : Set K, IsOpen U → U.Nonempty → 0 < volume (Subtype.val '' U)) →
    ¬ IsMeagre ((Subtype.val : K → ℝ) ⁻¹' S) →
    (∀ n : ℕ, volume {z : ℝ | ∃ l : List ℝ, l.length = n ∧
      (∀ x ∈ l, x ∈ S ∨ -x ∈ S) ∧ l.sum = z} = 0) →
    ∃ T : Set ℝ, T ⊆ S ∧ ¬ IsMeagre ((Subtype.val : K → ℝ) ⁻¹' T) ∧
      ∀ n : ℕ, IsMeagre {z : ℝ | ∃ l : List ℝ, l.length = n ∧
        (∀ x ∈ l, x ∈ T ∨ -x ∈ T) ∧ l.sum = z}

theorem main : H1 → H2 → type_of% @OMA.S_mo_219736.main := by
  intro hSeed hThin
  obtain ⟨K, S, hK, hKd, hSK, hOpen, hS, hNull⟩ := hSeed
  obtain ⟨T, hTS, hT, hSmall⟩ := hThin K S hK hKd hSK hOpen hS hNull
  let D : ℕ → Set ℝ := fun n => {z | ∃ l : List ℝ, l.length = n ∧
    (∀ x ∈ l, x ∈ T ∨ -x ∈ T) ∧ l.sum = z}
  let G : AddSubgroup ℝ :=
    { carrier := ⋃ n, D n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, [], rfl, by simp, rfl⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨m, l, rfl, hl, rfl⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, k, rfl, hk, rfl⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨_, l ++ k, rfl, ?_, List.sum_append⟩
        intro z hz
        exact (List.mem_append.mp hz).elim (hl z) (hk z)
      neg_mem' := by
        intro x hx
        obtain ⟨n, l, rfl, hl, rfl⟩ := Set.mem_iUnion.mp hx
        refine Set.mem_iUnion.mpr ⟨_, l.map Neg.neg, rfl, ?_, ?_⟩
        · intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          simpa only [neg_neg, or_comm] using hl y hy
        · exact (map_list_sum (negAddMonoidHom : ℝ →+ ℝ) l).symm }
  have hTG : T ⊆ (G : Set ℝ) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨1, [x], rfl, by simpa using Or.inl hx, by simp⟩
  have hGmeagre : IsMeagre (G : Set ℝ) := isMeagre_iUnion hSmall
  have hGnull : volume (G : Set ℝ) = 0 := by
    apply measure_iUnion_null
    intro n
    apply measure_mono_null _ (hNull n)
    rintro z ⟨l, hlLength, hl, hlSum⟩
    exact ⟨l, hlLength, signed_sum_mono hTS hl, hlSum⟩
  refine ⟨G, hGmeagre, hGnull, ?_⟩
  rintro ⟨F, hF, hCover⟩
  let trace : ℕ → Set K := fun n => Subtype.val ⁻¹' F n
  have hTrace (n : ℕ) : IsNowhereDense (trace n) := by
    have hClosed : IsClosed (trace n) := (hF n).1.preimage continuous_subtype_val
    apply hClosed.isNowhereDense_iff.mpr
    by_contra hn
    have hNonempty := Set.nonempty_iff_ne_empty.mpr hn
    have hPos := hOpen (interior (trace n)) isOpen_interior hNonempty
    have hSub : Subtype.val '' interior (trace n) ⊆ F n := by
      rintro y ⟨x, hx, rfl⟩
      show x ∈ trace n
      exact interior_subset hx
    exact hPos.ne' (measure_mono_null hSub (hF n).2)
  apply hT
  apply (isMeagre_iUnion (fun n => (hTrace n).isMeagre)).mono
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hCover (hTG hx))
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

end OMA.R_mo_219736_R1
