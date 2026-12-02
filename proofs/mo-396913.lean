import OMAStatements.S_mo_396913
import Mathlib

open OMA.S_mo_396913 in
theorem OMA.solution : type_of% @OMA.S_mo_396913.main := by
  intro m hm hev
  have hmm : ∀ a : ℕ, a % m < m := fun a => Nat.mod_lt _ (by omega)
  refine ⟨?_, ?_⟩
  · intro c hc v
    rcases Nat.lt_or_ge c m with hcm | hcm
    · have key : ∀ i : Fin m, ((i : ℕ) + 1 + ((c + (m - 1 - i) + (m - 1)) % m + 1)) % m = c := by
        intro i
        have h1 : ((i : ℕ) + 1 + ((c + (m - 1 - i) + (m - 1)) % m + 1)) % m
            = ((i : ℕ) + 2 + (c + (m - 1 - i) + (m - 1)) % m) % m := by
          congr 1; omega
        rw [h1, Nat.add_mod_mod]
        have h2 : (i : ℕ) + 2 + (c + (m - 1 - i) + (m - 1)) = c + m * 2 := by
          have := i.2; omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcm]
      rcases v with i | i
      · refine ⟨.inr ⟨(c + (m - 1 - i) + (m - 1)) % m, hmm _⟩, by simp, ?_⟩
        exact key i
      · refine ⟨.inl ⟨(c + (m - 1 - i) + (m - 1)) % m, hmm _⟩, by simp, ?_⟩
        show (((c + (m - 1 - i) + (m - 1)) % m) + 1 + ((i : ℕ) + 1)) % m = c
        have hk := key i
        rw [show (c + (m - 1 - i) + (m - 1)) % m + 1 + ((i : ℕ) + 1)
          = (i : ℕ) + 1 + ((c + (m - 1 - i) + (m - 1)) % m + 1) by omega]
        exact hk
    · have hc' : c = m := by omega
      subst hc'
      rcases v with i | i
      · refine ⟨.inl ⟨if (i : ℕ) = 0 then 1 else 0, by split <;> omega⟩, ?_, rfl⟩
        intro h
        simp only [Sum.inl.injEq, Fin.ext_iff] at h
        split at h <;> omega
      · refine ⟨.inr ⟨if (i : ℕ) = 0 then 1 else 0, by split <;> omega⟩, ?_, rfl⟩
        intro h
        simp only [Sum.inr.injEq, Fin.ext_iff] at h
        split at h <;> omega
  · rintro ⟨σ, hfix, hinv, hrain⟩
    by_cases hcase : ∃ i i', σ (.inl i) = .inl i'
    · obtain ⟨i, i', hi⟩ := hcase
      by_cases hc2 : ∃ j j', σ (.inr j) = .inr j'
      · obtain ⟨j, j', hj⟩ := hc2
        have := hrain (.inl i) (.inr j) (by rw [hi, hj]; rfl)
        rw [hi] at this
        simp at this
      · push Not at hc2
        have hg : ∀ j, ∃ i, σ (.inr j) = .inl i := by
          intro j
          rcases h : σ (.inr j) with a | a
          · exact ⟨a, rfl⟩
          · exact absurd h (hc2 j a)
        choose g hg using hg
        have ginj : Function.Injective g := by
          intro a b hab
          have : σ (.inr a) = σ (.inr b) := by rw [hg, hg, hab]
          simpa using σ.injective this
        obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp ginj) i
        have h3 := hinv (.inr j)
        rw [hg, hj, hi] at h3
        simp at h3
    · push Not at hcase
      have hp : ∀ i, ∃ j, σ (.inl i) = .inr j := by
        intro i
        rcases h : σ (.inl i) with a | a
        · exact absurd h (hcase i a)
        · exact ⟨a, rfl⟩
      choose π hπ using hp
      have πinj : Function.Injective π := by
        intro a b hab
        have : σ (.inl a) = σ (.inl b) := by rw [hπ, hπ, hab]
        simpa using σ.injective this
      let h : Fin m → Fin m := fun i => ⟨((i : ℕ) + 1 + ((π i : ℕ) + 1)) % m, hmm _⟩
      have hinj : Function.Injective h := by
        intro a b hab
        have hab' : col m (.inl a) (σ (.inl a)) = col m (.inl b) (σ (.inl b)) := by
          rw [hπ, hπ]
          exact congrArg Fin.val hab
        rcases hrain _ _ hab' with e | e
        · simpa using e.symm
        · rw [hπ] at e; simp at e
      let eπ := Equiv.ofBijective π (Finite.injective_iff_bijective.mp πinj)
      let eh := Equiv.ofBijective h (Finite.injective_iff_bijective.mp hinj)
      set S : ZMod m := ∑ i : Fin m, (((i : ℕ) : ℕ) : ZMod m) with hS
      have s1 : ∑ i : Fin m, (((eh i : Fin m) : ℕ) : ZMod m) = S := Equiv.sum_comp eh (fun i : Fin m => (((i : ℕ) : ℕ) : ZMod m))
      have s2 : ∑ i : Fin m, (((eπ i : Fin m) : ℕ) : ZMod m) = S := Equiv.sum_comp eπ (fun i : Fin m => (((i : ℕ) : ℕ) : ZMod m))
      have s3 : ∑ i : Fin m, (((eh i : Fin m) : ℕ) : ZMod m)
          = ∑ i : Fin m, ((((i : ℕ) : ZMod m) + 1) + ((((eπ i : Fin m) : ℕ) : ZMod m) + 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show (((((i : ℕ) + 1 + ((π i : ℕ) + 1)) % m : ℕ)) : ZMod m) = _
        rw [ZMod.natCast_mod]
        push_cast
        rfl
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s2] at s3
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ZMod.natCast_self, s1] at s3
      simp only [add_zero] at s3
      rw [← hS] at s3
      have hS0 : S = 0 := by linear_combination -s3
      rw [hS, ← Nat.cast_sum, ZMod.natCast_eq_zero_iff,
        Fin.sum_univ_eq_sum_range (fun i => i) m] at hS0
      have g := Finset.sum_range_id_mul_two m
      obtain ⟨t, ht⟩ := hev
      obtain ⟨k, hk⟩ := hS0
      rw [hk] at g
      have ht0 : 0 < t := by omega
      subst ht
      have : 2 * k = (t + t) - 1 := by
        have : (t + t) * (k * 2) = (t + t) * ((t + t) - 1) := by rw [← g]; ring
        have := Nat.eq_of_mul_eq_mul_left (by omega) this
        omega
      omega
