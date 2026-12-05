import OMAStatements.S_mo_206692
open OMA.S_mo_206692
namespace OMAAux_S_mo_206692

theorem main_aux :
    ∀ (A F : Type) [CommRing A] [IsDomain A] [Field F] [Algebra A F]
      [IsFractionRing A F] (s : Finset (Ideal A)), s.Nonempty →
      (∀ m ∈ s, Ideal.IsMaximal m) →
      ∃ (R : Subalgebra A F) (e : s → Ideal R),
        (∀ x : F, x ∈ R ↔ ∃ a b : A, (∀ m ∈ s, b ∉ m) ∧
          x = algebraMap A F a / algebraMap A F b) ∧
        Function.Injective e ∧
        (∀ M : Ideal R, M.IsMaximal ↔ ∃ i : s, e i = M) ∧
        (∀ i : s, Ideal.comap (algebraMap A R) (e i) = i.val)  := by
  intro A F _ _ _ _ _ s hs hmax
  let S : Submonoid A :=
    { carrier := {b | ∀ m ∈ s, b ∉ m}
      one_mem' := fun m hm h => (hmax m hm).ne_top ((Ideal.eq_top_iff_one m).mpr h)
      mul_mem' := fun ha hb m hm h => ((hmax m hm).isPrime.mem_or_mem h).elim (ha m hm) (hb m hm) }
  have hS : S ≤ nonZeroDivisors A := by
    intro b hb
    obtain ⟨m, hm⟩ := hs
    exact mem_nonZeroDivisors_of_ne_zero fun h => hb m hm (h ▸ m.zero_mem)
  let R : Subalgebra A F := Localization.subalgebra.ofField F S hS
  have : IsLocalization S R := Localization.subalgebra.isLocalization_ofField F S hS
  have disj : ∀ m ∈ s, Disjoint (S : Set A) (m : Set A) := fun m hm =>
    Set.disjoint_left.mpr fun b hb h => hb m hm h
  have cm : ∀ m ∈ s, Ideal.comap (algebraMap A R) (Ideal.map (algebraMap A R) m) = m := fun m hm =>
    IsLocalization.comap_map_of_isPrime_disjoint S R (hmax m hm).isPrime (disj m hm)
  have mc : ∀ I : Ideal R, Ideal.map (algebraMap A R) (Ideal.comap (algebraMap A R) I) = I := fun I =>
    IsLocalization.map_comap S R I
  have top : ∀ m ∈ s, Ideal.map (algebraMap A R) m ≠ ⊤ := by
    intro m hm h
    have := cm m hm
    rw [h, Ideal.comap_top] at this
    exact (hmax m hm).ne_top this.symm
  have mx : ∀ m ∈ s, (Ideal.map (algebraMap A R) m).IsMaximal := by
    intro m hm
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (top m hm)
    have h1 : m ≤ Ideal.comap (algebraMap A R) M := Ideal.map_le_iff_le_comap.mp le
    have h2 : m = Ideal.comap (algebraMap A R) M :=
      (hmax m hm).eq_of_le (Ideal.comap_ne_top _ hM.ne_top) h1
    rw [h2, mc]
    exact hM
  refine ⟨R, fun i => Ideal.map (algebraMap A R) i.val, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨a, b, hb, h⟩
      exact ⟨a, b, hb, by rw [div_eq_mul_inv]; exact h⟩
    · rintro ⟨a, b, hb, h⟩
      exact ⟨a, b, hb, by rw [← div_eq_mul_inv]; exact h⟩
  · intro i j h
    have := congrArg (Ideal.comap (algebraMap A R)) h
    rw [cm _ i.2, cm _ j.2] at this
    exact Subtype.ext this
  · intro M
    constructor
    · intro hM
      have hd := (IsLocalization.isPrime_iff_isPrime_disjoint S R M).mp hM.isPrime
      have sub : ((Ideal.comap (algebraMap A R) M : Ideal A) : Set A) ⊆ ⋃ m ∈ (s : Set (Ideal A)), (m : Set A) := by
        intro b hb
        have : b ∉ S := fun h => Set.disjoint_left.mp hd.2 h hb
        have : ∃ m ∈ s, b ∈ m := by
          by_contra h
          exact this fun m hm hbm => h ⟨m, hm, hbm⟩
        simpa using this
      obtain ⟨m, hm, le⟩ := (Ideal.subset_union_prime (f := fun I : Ideal A => I) ⊥ ⊥
        (fun I hI _ _ => (hmax I hI).isPrime)).mp sub
      have : M ≤ Ideal.map (algebraMap A R) m := by
        conv_lhs => rw [← mc M]
        exact Ideal.map_mono le
      exact ⟨⟨m, hm⟩, (hM.eq_of_le (top m hm) this).symm⟩
    · rintro ⟨i, rfl⟩
      exact mx _ i.2
  · exact fun i => cm _ i.2
end OMAAux_S_mo_206692

theorem OMA.solution : type_of% @OMA.S_mo_206692.main := by exact @OMAAux_S_mo_206692.main_aux
