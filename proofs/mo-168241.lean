import OMAStatements.S_mo_168241

namespace A5Aux

open OMA.S_mo_168241

section
variable (F K : Type*) [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [DecidableEq K]

/-- the homogeneous trace-orthogonal functions -/
def P (f : K → K) : Prop :=
  (∀ a : F, ∀ x, f (a • x) = a • f x) ∧ (∀ x, Algebra.trace F K (x * f x) = 0)

lemma mem_ker_iff (t : Finset (K × K)) (f : K → K) :
    f ∈ (equations F K t).ker ↔ P F K f ∧ ∀ p ∈ t, f p.1 = f p.2 := by
  simp only [LinearMap.mem_ker, equations, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
    P, funext_iff, Pi.zero_apply, sub_eq_zero, Subtype.forall]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun a x => h1 (a, x), h2⟩, fun p hp => h3 p hp⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun p => h1 p.1 p.2, h2, fun p hp => h3 p hp⟩

lemma card_ker (h3 : Module.finrank F K = 3) (t : Finset (K × K)) :
    Nat.card (equations F K t).ker =
      Fintype.card F ^ (3 * Fintype.card K - Module.finrank F (equations F K t).range) := by
  have hfin : Module.Finite F (K → K) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)]
  congr 1
  have h1 := LinearMap.finrank_range_add_finrank_ker (equations F K t)
  have h2 : Module.finrank F (K → K) = Fintype.card K * 3 := by
    rw [Module.finrank_pi_fintype]
    simp [h3]
  omega

open scoped Classical in
lemma card_inf (h3 : Module.finrank F K = 3) (t : Finset (K × K)) :
    (t.inf (fun p : K × K => (Finset.univ.filter (fun g : {f : K → K // P F K f} => g.1 p.1 = g.1 p.2)))).card =
      Fintype.card F ^ (3 * Fintype.card K - Module.finrank F (equations F K t).range) := by
  rw [← card_ker F K h3 t]
  have e : (t.inf (fun p : K × K => (Finset.univ.filter (fun g : {f : K → K // P F K f} => g.1 p.1 = g.1 p.2)))) =
      Finset.univ.filter (fun g : {f : K → K // P F K f} => ∀ p ∈ t, g.1 p.1 = g.1 p.2) := by
    ext g
    simp [Finset.mem_inf]
  rw [e, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨fun g => ⟨g.1.1, (mem_ker_iff F K t g.1.1).2 ⟨g.1.2, g.2⟩⟩,
    fun f => ⟨⟨f.1, ((mem_ker_iff F K t f.1).1 f.2).1⟩, ((mem_ker_iff F K t f.1).1 f.2).2⟩,
    fun g => rfl, fun f => rfl⟩

open scoped Classical in
lemma main_count (h3 : Module.finrank F K = 3) :
    (Nat.card {f : K → K // Function.Bijective f ∧ P F K f} : ℤ) =
    ∑ s ∈ (Finset.univ.filter (fun p : K × K => p.1 ≠ p.2)).powerset,
      (-1 : ℤ)^s.card * (Fintype.card F : ℤ) ^
      (3 * Fintype.card K - Module.finrank F (equations F K s).range) := by
  set s0 : Finset (K × K) := Finset.univ.filter (fun p : K × K => p.1 ≠ p.2) with hs0
  have hIE := Finset.inclusion_exclusion_card_inf_compl s0
    (fun p : K × K => (Finset.univ.filter (fun g : {f : K → K // P F K f} => g.1 p.1 = g.1 p.2)))
  have hL : (s0.inf fun p : K × K =>
      (Finset.univ.filter (fun g : {f : K → K // P F K f} => g.1 p.1 = g.1 p.2))ᶜ).card =
      Nat.card {f : K → K // Function.Bijective f ∧ P F K f} := by
    have e : (s0.inf fun p : K × K =>
        (Finset.univ.filter (fun g : {f : K → K // P F K f} => g.1 p.1 = g.1 p.2))ᶜ) =
        Finset.univ.filter (fun g : {f : K → K // P F K f} => ∀ p ∈ s0, g.1 p.1 ≠ g.1 p.2) := by
      ext g
      simp [Finset.mem_inf]
    rw [e, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨?_, ?_, ?_, ?_⟩
    · intro g
      refine ⟨g.1.1, ?_, g.1.2⟩
      rw [← Finite.injective_iff_bijective]
      intro x y hxy
      by_contra hne
      exact g.2 (x, y) (by simp [hs0, hne]) hxy
    · intro f
      refine ⟨⟨f.1, f.2.2⟩, ?_⟩
      intro p hp
      have : p.1 ≠ p.2 := by simpa [hs0] using hp
      exact f.2.1.injective.ne this
    · intro g; rfl
    · intro f; rfl
  rw [← hL, hIE]
  apply Finset.sum_congr rfl
  intro t _
  rw [card_inf F K h3 t]
  push_cast
  rfl

end

end A5Aux

theorem OMA.solution : type_of% @OMA.S_mo_168241.main := by
  intro F K _ _ _ _ _ _ h3
  exact A5Aux.main_count F K h3
