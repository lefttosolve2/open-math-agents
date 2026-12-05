import OMAStatements.S_mo_206692
import Mathlib

namespace G5aux206692

def Sm {A : Type} [CommRing A] (s : Finset (Ideal A)) (hmax : ∀ m ∈ s, Ideal.IsMaximal m) :
    Submonoid A where
  carrier := {b | ∀ m ∈ s, b ∉ m}
  one_mem' := fun m hm h1 => (hmax m hm).ne_top ((Ideal.eq_top_iff_one m).2 h1)
  mul_mem' := fun {a b} ha hb m hm hab =>
    ((hmax m hm).isPrime.mem_or_mem hab).elim (ha m hm) (hb m hm)

theorem main_aux (A F : Type) [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] (s : Finset (Ideal A)) (hne : s.Nonempty)
    (hmax : ∀ m ∈ s, Ideal.IsMaximal m) :
    ∃ (R : Subalgebra A F) (e : s → Ideal R),
      (∀ x : F, x ∈ R ↔ ∃ a b : A, (∀ m ∈ s, b ∉ m) ∧
        x = algebraMap A F a / algebraMap A F b) ∧
      Function.Injective e ∧
      (∀ M : Ideal R, M.IsMaximal ↔ ∃ i : s, e i = M) ∧
      (∀ i : s, Ideal.comap (algebraMap A R) (e i) = i.val) := by
  classical
  set S := Sm s hmax with hSdef
  have hS : S ≤ nonZeroDivisors A := by
    intro b hb
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    obtain ⟨m, hm⟩ := hne
    exact hb m hm (Ideal.zero_mem m)
  have hdisj : ∀ m ∈ s, Disjoint (S : Set A) (m : Set A) := fun m hm =>
    Set.disjoint_left.2 fun b hb hbm => hb m hm hbm
  let R : Subalgebra A F := Localization.subalgebra.ofField F S hS
  haveI : IsLocalization S R := Localization.subalgebra.isLocalization_ofField F S hS
  have h4 : ∀ i : s, Ideal.comap (algebraMap A R) (Ideal.map (algebraMap A R) i.val) = i.val :=
    fun i => IsLocalization.under_map_of_isPrime_disjoint S R (hmax i.1 i.2).isPrime (hdisj i.1 i.2)
  have hnt : ∀ m ∈ s, Ideal.map (algebraMap A R) m ≠ ⊤ := fun m hm =>
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint S R m).2 (hdisj m hm)
  refine ⟨R, fun i => Ideal.map (algebraMap A R) i.val, ?_, ?_, ?_, h4⟩
  · intro x
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, hb, by rw [div_eq_mul_inv]⟩
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, hb, by rw [div_eq_mul_inv]⟩
  · intro i j hij
    have this : Ideal.comap (algebraMap A R) (Ideal.map (algebraMap A R) i.val) = Ideal.comap (algebraMap A R) (Ideal.map (algebraMap A R) j.val) := congrArg (Ideal.comap (algebraMap A R)) hij
    rw [h4 i, h4 j] at this
    exact Subtype.ext this
  · intro M
    constructor
    · intro hM
      have hPprime : (Ideal.comap (algebraMap A R) M).IsPrime := Ideal.comap_isPrime _ M
      have hPd : Disjoint (S : Set A) (Ideal.comap (algebraMap A R) M : Set A) :=
        (IsLocalization.disjoint_under_iff S R M).2 hM.ne_top
      have hsub : ((Ideal.comap (algebraMap A R) M : Ideal A) : Set A) ⊆
          ⋃ i ∈ (↑s : Set (Ideal A)), ((fun m : Ideal A => m) i : Set A) := by
        intro p hp
        have hpS : p ∉ S := fun h => Set.disjoint_left.1 hPd h hp
        have : ∃ m ∈ s, p ∈ m := by
          by_contra hcon
          push_neg at hcon
          exact hpS hcon
        obtain ⟨m, hm, hpm⟩ := this
        exact Set.mem_biUnion (by exact_mod_cast hm) hpm
      obtain ⟨m, hm, hle⟩ := (Ideal.subset_union_prime (f := fun m : Ideal A => m) ⊥ ⊥
        (fun i hi _ _ => (hmax i hi).isPrime)).1 hsub
      refine ⟨⟨m, hm⟩, ?_⟩
      have hMeq : Ideal.map (algebraMap A R) (Ideal.comap (algebraMap A R) M) = M :=
        IsLocalization.map_under S R M
      have hle' : M ≤ Ideal.map (algebraMap A R) m := by
        rw [← hMeq]
        exact Ideal.map_mono hle
      exact (hM.eq_of_le (hnt m hm) hle').symm
    · rintro ⟨i, rfl⟩
      show (Ideal.map (algebraMap A R) i.val).IsMaximal
      rw [Ideal.isMaximal_def]
      refine ⟨hnt i.1 i.2, fun N hN => ?_⟩
      by_contra hNt
      have h1 : i.val ≤ Ideal.comap (algebraMap A R) N := by
        rw [← h4 i]; exact Ideal.comap_mono hN.le
      have h2 : Ideal.comap (algebraMap A R) N ≠ ⊤ := Ideal.comap_ne_top _ hNt
      have h3 : i.val = Ideal.comap (algebraMap A R) N := (hmax i.1 i.2).eq_of_le h2 h1
      have h5 : Ideal.map (algebraMap A R) (Ideal.comap (algebraMap A R) N) = N :=
        IsLocalization.map_under S R N
      rw [← h3] at h5
      exact hN.ne h5

end G5aux206692

theorem OMA.solution : type_of% @OMA.S_mo_206692.main := G5aux206692.main_aux
