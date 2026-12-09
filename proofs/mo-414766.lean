import OMAStatements.S_mo_414766

open OMA.S_mo_414766
open PrimeSpectrum Set Topology
open scoped BigOperators

private theorem radicalTest {R : Type*} [CommRing R] (a : R) (s : Set R) :
    a ∈ (Ideal.span s).radical ↔
      ∀ p : PrimeSpectrum R, s ⊆ p.asIdeal → a ∈ p.asIdeal := by
  rw [← vanishingIdeal_zeroLocus_eq_radical, zeroLocus_span, mem_vanishingIdeal]
  rfl

private theorem tupleTest {R : Type*} [CommRing R] {n : ℕ} (a : R) (x : Fin n → R) :
    (∃ (k : ℕ) (c : Fin n → R), a ^ k = ∑ i, c i * x i) ↔
      ∀ p : PrimeSpectrum R, (∀ i, x i ∈ p.asIdeal) → a ∈ p.asIdeal := by
  have h := radicalTest a (Set.range x)
  rw [Ideal.mem_radical_iff] at h
  simpa only [Ideal.span, Submodule.mem_span_range_iff_exists_fun,
    smul_eq_mul, eq_comm, Set.range_subset_iff, SetLike.mem_coe] using h

private theorem singleTest {R : Type*} [CommRing R] (a b : R) :
    (∃ (k : ℕ) (d : R), a ^ k = d * b) ↔
      ∀ p : PrimeSpectrum R, b ∈ p.asIdeal → a ∈ p.asIdeal := by
  have h := radicalTest a {b}
  rw [Ideal.mem_radical_iff] at h
  simpa only [Ideal.mem_span_singleton', eq_comm, Set.singleton_subset_iff,
    SetLike.mem_coe] using h

private theorem genTest {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (b : B) {n : ℕ} (x : Fin n → A) :
    ((∃ (k : ℕ) (c : Fin n → B), b ^ k = ∑ i, c i * f (x i)) ∧
    (∀ i, ∃ (k : ℕ) (d : B), f (x i) ^ k = d * b)) ↔
    ∀ p : PrimeSpectrum B, b ∈ p.asIdeal ↔ ∀ i, f (x i) ∈ p.asIdeal := by
  constructor
  · rintro ⟨h, g⟩ p
    exact ⟨fun hb i => (singleTest _ _).mp (g i) p hb,
      (tupleTest b (fun i => f (x i))).mp h p⟩
  · intro h
    exact ⟨(tupleTest b (fun i => f (x i))).mpr fun p => (h p).mpr,
      fun i => (singleTest _ _).mpr fun p hp => (h p).mp hp i⟩

theorem OMA.solution : type_of% @OMA.S_mo_414766.main := by
  classical
  intro A B _ _ f
  constructor
  · intro H
    constructor
    · intro n a x h
      apply (tupleTest a x).mpr
      intro p hp
      obtain ⟨q, rfl⟩ := H.surjective p
      exact (tupleTest (f a) (fun i => f (x i))).mp h q hp
    · intro b
      let V : Set (PrimeSpectrum B) := basicOpen b
      let U : Set (PrimeSpectrum A) := comap f '' V
      have ho : IsOpen U := H.isOpenMap _ isOpen_basicOpen
      have hc : IsCompact U := (isCompact_basicOpen b).image H.continuous
      let T := {a : A // (basicOpen a : Set (PrimeSpectrum A)) ⊆ U}
      have cover : U ⊆ ⋃ a : T, (basicOpen a.val : Set (PrimeSpectrum A)) := by
        intro p hp
        obtain ⟨_, ⟨a, rfl⟩, ha, hs⟩ :=
          isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp ho
        exact Set.mem_iUnion.mpr ⟨⟨a, hs⟩, ha⟩
      obtain ⟨t, ht⟩ := hc.elim_finite_subcover
        (fun a : T => (basicOpen a.val : Set (PrimeSpectrum A)))
        (fun _ => isOpen_basicOpen) cover
      let e := t.equivFin
      let x : Fin t.card → A := fun i => (e.symm i).val.val
      refine ⟨t.card, x, (genTest f b x).mpr ?_⟩
      intro q
      constructor
      · intro hb i
        by_contra hn
        have hq : comap f q ∈ U := (e.symm i).val.property hn
        obtain ⟨r, hr, he⟩ := hq
        exact hr (H.injective he ▸ hb)
      · intro hx
        by_contra hb
        have hq : comap f q ∈ U := ⟨q, hb, rfl⟩
        obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp (ht hq)
        have hh := hx (e ⟨a, ha⟩)
        apply hqa
        change f a.val ∈ q.asIdeal
        simpa [x] using hh
  · rintro ⟨hr, hg⟩
    have surj : Function.Surjective (comap f) := by
      intro p
      have le : (p.asIdeal.map f).comap f ≤ p.asIdeal := by
        intro a ha
        change f a ∈ Ideal.span (f '' (p.asIdeal : Set A)) at ha
        obtain ⟨n, c, y, hy⟩ := Submodule.mem_span_set'.mp ha
        choose x hx hx' using fun i => (y i).property
        have hh : ∃ (k : ℕ) (d : Fin n → B), f a ^ k = ∑ i, d i * f (x i) := by
          refine ⟨1, c, ?_⟩
          simpa only [pow_one, smul_eq_mul, hx'] using hy.symm
        exact (tupleTest a x).mp (hr n a x hh) p hx
      obtain ⟨Q, hQ, hpQ, hle⟩ := Ideal.exists_ideal_comap_le_prime p.asIdeal _ le
      refine ⟨⟨Q, hpQ⟩, PrimeSpectrum.ext (le_antisymm hle ?_)⟩
      exact fun a ha => hQ (Ideal.mem_map_of_mem f ha)
    have gen (b : B) : ∃ (n : ℕ) (x : Fin n → A),
        ∀ p : PrimeSpectrum B, b ∈ p.asIdeal ↔ ∀ i, f (x i) ∈ p.asIdeal := by
      obtain ⟨n, x, hx⟩ := hg b
      exact ⟨n, x, (genTest f b x).mp hx⟩
    have inj : Function.Injective (comap f) := by
      intro p q h
      apply PrimeSpectrum.ext
      ext b
      obtain ⟨n, x, hx⟩ := gen b
      rw [hx p, hx q]
      change (∀ i, x i ∈ (comap f p).asIdeal) ↔ ∀ i, x i ∈ (comap f q).asIdeal
      rw [h]
    refine ⟨continuous_comap f, ?_, inj, surj⟩
    apply isTopologicalBasis_basic_opens.isOpenMap_iff.mpr
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, x, hx⟩ := gen b
    have eq : comap f '' (basicOpen b : Set (PrimeSpectrum B)) =
        ⋃ i, (basicOpen (x i) : Set (PrimeSpectrum A)) := by
      ext p
      obtain ⟨q, rfl⟩ := surj p
      have hm : comap f q ∈ comap f '' (basicOpen b : Set (PrimeSpectrum B)) ↔
          q ∈ (basicOpen b : Set (PrimeSpectrum B)) := by
        constructor
        · rintro ⟨r, hr, he⟩
          exact inj he ▸ hr
        · intro h
          exact ⟨q, h, rfl⟩
      rw [hm]
      simp only [Set.mem_iUnion, SetLike.mem_coe, mem_basicOpen, hx q, not_forall]
      <;> rfl
    rw [eq]
    exact isOpen_iUnion fun _ => isOpen_basicOpen
