import OMAStatements.S_arxiv_2012_03279

namespace OMA.S_arxiv_2012_03279

abbrev Mat := Matrix (Fin 5) (Fin 5) (ZMod 7)

def reflection (i : Fin 5) : Mat :=
  fun j k =>
    if j = i then
      if k = i then -1
      else if (i, k) ∈ edges ∨ (k, i) ∈ edges then 1 else 0
    else if j = k then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem reflection_involutive (i : Fin 5) : reflection i * reflection i = 1 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

def reflectionUnit (i : Fin 5) : Matˣ where
  val := reflection i
  inv := reflection i
  val_inv := reflection_involutive i
  inv_val := reflection_involutive i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem representation_relators :
    ∀ r ∈ relators, FreeGroup.lift reflectionUnit r = 1 := by
  intro r hr
  rcases hr with (⟨i, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
  · simp only [map_pow, FreeGroup.lift_apply_of]
    rw [pow_two]
    apply Units.ext
    exact reflection_involutive i
  · rcases p with ⟨i, j⟩
    simp only [Finset.mem_coe, edges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    apply Units.ext
    ext u v
    rcases hp with h | h | h | h | h <;>
      obtain ⟨rfl, rfl⟩ := h <;> fin_cases u <;> fin_cases v <;> decide
  · rcases p with ⟨i, j⟩
    simp only [Finset.mem_coe, nonedges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    apply Units.ext
    ext u v
    rcases hp with h | h | h | h | h <;>
      obtain ⟨rfl, rfl⟩ := h <;> fin_cases u <;> fin_cases v <;> decide

def representation : CoverPresentation →* Matˣ :=
  PresentedGroup.toGroup representation_relators

def gen (i : Fin 5) : CoverPresentation := PresentedGroup.of i

def fork : CoverPresentation := (gen 1 * gen 2 * gen 3 * gen 2) ^ 2

def conjugateFork : CoverPresentation := gen 0 * fork * (gen 0)⁻¹

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem solve :
    ∀ f : CoverPresentation →* Equiv.Perm (Fin 6),
      (∀ i, f (PresentedGroup.of i) = transposition i) →
      ∃ a b : f.ker, a * b ≠ b * a := by
  intro f hf
  have hmap (i : Fin 5) : f (gen i) = transposition i := hf i
  have hfork : f fork = 1 := by
    simp only [fork, map_pow, map_mul, hmap]
    ext i
    fin_cases i <;> decide
  have hconj : f conjugateFork = 1 := by
    simp [conjugateFork, hfork]
  refine ⟨⟨fork, hfork⟩, ⟨conjugateFork, hconj⟩, ?_⟩
  intro h
  have hh := congrArg (fun g : f.ker => ((representation g.1 : Matˣ) : Mat) 0 0) h
  simp only [Subgroup.coe_mul, map_mul] at hh
  simp only [fork, conjugateFork, map_pow, map_mul, map_inv, gen,
    representation, PresentedGroup.toGroup.of] at hh
  exact (by decide : ¬
    (((reflectionUnit 1 * reflectionUnit 2 * reflectionUnit 3 * reflectionUnit 2) ^ 2 *
      (reflectionUnit 0 * (reflectionUnit 1 * reflectionUnit 2 * reflectionUnit 3 * reflectionUnit 2) ^ 2 *
      (reflectionUnit 0)⁻¹) : Matˣ) : Mat) 0 0 =
    ((((reflectionUnit 0 * (reflectionUnit 1 * reflectionUnit 2 * reflectionUnit 3 * reflectionUnit 2) ^ 2 *
      (reflectionUnit 0)⁻¹) *
      (reflectionUnit 1 * reflectionUnit 2 * reflectionUnit 3 * reflectionUnit 2) ^ 2) : Matˣ) : Mat) 0 0) hh

end OMA.S_arxiv_2012_03279

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_03279.main) := by
  open OMA.S_arxiv_2012_03279 in
  rintro ⟨ι, ⟨e⟩⟩
  have hmaps (i : Fin 5) : monodromy (PresentedGroup.of i) = transposition i := by
    unfold monodromy
    exact PresentedGroup.toGroup.of _
  obtain ⟨a, b, hne⟩ := solve monodromy hmaps
  apply hne
  apply e.injective
  rw [map_mul, map_mul, mul_comm]
