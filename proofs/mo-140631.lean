import OMAStatements.S_mo_140631
import Mathlib

open OMA.S_mo_140631

private theorem local_injective (R : Type) [CommRing R]
    (h : ∀ a : R, ∃ b : R, a * a * b = a)
    (M : Type) [AddCommGroup M] [Module R M] (p : Ideal R) [p.IsPrime] :
    Module.Injective (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := by
  let S := Localization.AtPrime p
  have hs : IsField S := by
    refine ⟨?_, mul_comm, ?_⟩
    · exact exists_pair_ne S
    · intro x hx
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
      obtain ⟨b, hb⟩ := h a
      have ha : a ∉ p := by
        intro hap
        have hc : 1 - a * b ∈ p.primeCompl := by
          change 1 - a * b ∉ p
          intro hc
          have hh := p.add_mem hc (p.mul_mem_right b hap)
          rw [sub_add_cancel] at hh
          exact (p.ne_top_iff_one.mp Ideal.IsPrime.ne_top') hh
        have hz : a * (1 - a * b) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hb, sub_self]
        have he : algebraMap R S a = 0 := by
          apply (IsLocalization.map_units S ⟨_, hc⟩).mul_right_cancel
          rw [← map_mul, hz, map_zero, zero_mul]
        exact hx (by rw [IsLocalization.mk'_eq_mul_mk'_one, he, zero_mul])
      have hu : IsUnit (IsLocalization.mk' S 1 s) :=
        IsUnit.of_mul_eq_one (algebraMap R S (s : R)) (by simpa only [map_one] using IsLocalization.mk'_spec S 1 s)
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact ((IsLocalization.map_units S (⟨a, ha⟩ : p.primeCompl)).mul hu).exists_right_inv
  letI := hs.toField
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨t, ht⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨g.comp t, fun x => ?_⟩
  have hx := LinearMap.congr_fun ht x
  change t (f x) = x at hx
  change g (t (f x)) = g x
  rw [hx]

private def finIdeal (K : Type) [Field K] : Ideal (ℕ → K) where
  carrier := {f | {n | f n ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    apply (ha.union hb).subset
    intro n hn
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hn (by change a n + b n = 0; simp [h.1, h.2])
  smul_mem' := by
    intro a b hb
    apply hb.subset
    intro n hn
    by_contra h
    have hz : b n = 0 := by simpa using h
    exact hn (by change a n * b n = 0; simp [hz])

theorem OMA.solution : type_of% @OMA.S_mo_140631.main := by
  constructor
  · intro R _ h M _ _ _ p _
    exact local_injective R h M p
  · intro K _ H
    let R := ℕ → K
    let I := finIdeal K
    have h : ∀ a : R, ∃ b : R, a * a * b = a := by
      intro a
      refine ⟨fun n => (a n)⁻¹, ?_⟩
      funext n
      change a n * a n * (a n)⁻¹ = a n
      by_cases hz : a n = 0 <;> simp [mul_assoc, hz]
    have hi : Module.Injective R I := H I fun p _ => local_injective R h I p
    obtain ⟨g, hg⟩ := hi.out I.subtype Subtype.val_injective (LinearMap.id (R := R) (M := I))
    have he (n : ℕ) : (g 1 : R) n = 1 := by
      let e : R := fun j => if j = n then 1 else 0
      have hem : e ∈ I := by
        change {j | e j ≠ 0}.Finite
        apply (Set.finite_singleton n).subset
        intro j hj
        simpa [e] using hj
      have h1 : g e = ⟨e, hem⟩ := hg ⟨e, hem⟩
      have h2 : g e = e • g 1 := by rw [← map_smul]; simp
      have hh := congrArg (fun z : I => (z : R) n) (h2.symm.trans h1)
      change e n * (g 1 : R) n = e n at hh
      simpa [e] using hh
    have hf : {n | (g 1 : R) n ≠ 0}.Finite := (g 1).property
    have hu : {n | (g 1 : R) n ≠ 0} = Set.univ := by ext n; simp [he]
    rw [hu] at hf
    exact Set.infinite_univ hf
