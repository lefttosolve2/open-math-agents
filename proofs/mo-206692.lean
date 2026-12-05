import OMAStatements.S_mo_206692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_206692.main := by
  intro A F _ _ _ _ _ s hne hmax
  classical
  let S : Submonoid A :=
    { carrier := {b | ∀ m ∈ s, b ∉ m}
      one_mem' := fun m hm h1 => (hmax m hm).ne_top ((Ideal.eq_top_iff_one m).mpr h1)
      mul_mem' := fun {a b} ha hb m hm hab =>
        ((hmax m hm).isPrime.mem_or_mem hab).elim (ha m hm) (hb m hm) }
  have hSmem : ∀ b : A, b ∈ S ↔ ∀ m ∈ s, b ∉ m := fun b => Iff.rfl
  have hS : S ≤ nonZeroDivisors A := by
    intro b hb
    obtain ⟨m, hm⟩ := hne
    have hb0 : b ≠ 0 := fun h0 => hb m hm (h0 ▸ m.zero_mem)
    exact mem_nonZeroDivisors_of_ne_zero hb0
  have hdisj : ∀ m ∈ s, Disjoint (S : Set A) (m : Set A) := by
    intro m hm
    rw [Set.disjoint_left]
    intro b hb hbm
    exact hb m hm hbm
  have hcm : ∀ i : s, Ideal.comap (algebraMap A (Localization.subalgebra.ofField F S hS))
      (Ideal.map (algebraMap A (Localization.subalgebra.ofField F S hS)) i.val) = i.val :=
    fun i => IsLocalization.under_map_of_isPrime_disjoint S _ (hmax i.1 i.2).isPrime
      (hdisj i.1 i.2)
  have hpr : ∀ i : s,
      (Ideal.map (algebraMap A (Localization.subalgebra.ofField F S hS)) i.val).IsPrime :=
    fun i => IsLocalization.isPrime_of_isPrime_disjoint S _ i.val (hmax i.1 i.2).isPrime
      (hdisj i.1 i.2)
  refine ⟨Localization.subalgebra.ofField F S hS,
    fun i => Ideal.map (algebraMap A (Localization.subalgebra.ofField F S hS)) i.val,
    ?_, ?_, ?_, hcm⟩
  · intro x
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, hb, by rw [div_eq_mul_inv]⟩
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, hb, by rw [div_eq_mul_inv]⟩
  · intro i j hij
    apply Subtype.ext
    have hij' : Ideal.map (algebraMap A (Localization.subalgebra.ofField F S hS)) i.val
        = Ideal.map (algebraMap A (Localization.subalgebra.ofField F S hS)) j.val := hij
    have h1 := hcm i
    rw [hij', hcm j] at h1
    exact h1.symm
  · intro M
    constructor
    · intro hM
      have hMp := (IsLocalization.isPrime_iff_isPrime_disjoint S
        (Localization.subalgebra.ofField F S hS) M).mp hM.isPrime
      obtain ⟨hP, hPd⟩ := hMp
      have hsub : ((Ideal.comap (algebraMap A (Localization.subalgebra.ofField F S hS)) M : Ideal A)
          : Set A) ⊆ ⋃ m ∈ (↑s : Set (Ideal A)), ((fun m : Ideal A => m) m : Set A) := by
        intro b hb
        have hbS : b ∉ S := fun hbS => Set.disjoint_left.mp hPd hbS hb
        have hbS' : ∃ m ∈ s, b ∈ m := by
          by_contra hcon
          exact hbS (fun m hm hbm => hcon ⟨m, hm, hbm⟩)
        obtain ⟨m, hm, hbm⟩ := hbS'
        exact Set.mem_biUnion (Finset.mem_coe.mpr hm) hbm
      obtain ⟨m, hm, hPm⟩ := (Ideal.subset_union_prime (⊥ : Ideal A) ⊥
        (fun m hm _ _ => (hmax m hm).isPrime)).mp hsub
      refine ⟨⟨m, hm⟩, ?_⟩
      have hMle : M ≤ Ideal.map (algebraMap A (Localization.subalgebra.ofField F S hS)) m := by
        rw [← IsLocalization.map_under S (Localization.subalgebra.ofField F S hS) M]
        exact Ideal.map_mono hPm
      exact (hM.eq_of_le (hpr ⟨m, hm⟩).ne_top hMle).symm
    · rintro ⟨i, rfl⟩
      rw [Ideal.isMaximal_def]
      refine ⟨(hpr i).ne_top, ?_⟩
      intro N hN
      have h1 : i.val ≤ Ideal.comap (algebraMap A (Localization.subalgebra.ofField F S hS)) N := by
        rw [← hcm i]
        exact Ideal.comap_mono hN.le
      have h2 : i.val ≠ Ideal.comap (algebraMap A (Localization.subalgebra.ofField F S hS)) N := by
        intro heq
        have h3 : Ideal.map (algebraMap A (Localization.subalgebra.ofField F S hS))
            (Ideal.comap (algebraMap A (Localization.subalgebra.ofField F S hS)) N) = N :=
          IsLocalization.map_under S (Localization.subalgebra.ofField F S hS) N
        rw [← heq] at h3
        exact hN.ne h3
      have h4 : Ideal.comap (algebraMap A (Localization.subalgebra.ofField F S hS)) N = ⊤ :=
        (hmax i.1 i.2).1.2 _ (lt_of_le_of_ne h1 h2)
      have h5 : Ideal.map (algebraMap A (Localization.subalgebra.ofField F S hS))
          (Ideal.comap (algebraMap A (Localization.subalgebra.ofField F S hS)) N) = N :=
        IsLocalization.map_under S (Localization.subalgebra.ofField F S hS) N
      rw [h4, Ideal.map_top] at h5
      exact h5.symm
