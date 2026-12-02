import OMAStatements.S_mo_396913

namespace OMA.X_mo_396913

open OMA.S_mo_396913

theorem hit (m c : ℕ) (hc : c < m) (a : ℕ) (ha : a < m) :
    (a + 1 + ((c + 2 * m - (a + 2)) % m + 1)) % m = c := by
  have h1 : a + 1 + ((c + 2 * m - (a + 2)) % m + 1) = (a + 2) + (c + 2 * m - (a + 2)) % m := by
    omega
  rw [h1, Nat.add_mod_mod, show a + 2 + (c + 2 * m - (a + 2)) = c + m * 2 by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem hit' (m c : ℕ) (hc : c < m) (a : ℕ) (ha : a < m) :
    ((c + 2 * m - (a + 2)) % m + 1 + (a + 1)) % m = c := by
  rw [show (c + 2 * m - (a + 2)) % m + 1 + (a + 1) = a + 1 + ((c + 2 * m - (a + 2)) % m + 1) by
    ring]
  exact hit m c hc a ha

theorem part1 (m : ℕ) (hm : 2 ≤ m) :
    ∀ c ≤ m, ∀ v : Fin m ⊕ Fin m, ∃ w, w ≠ v ∧ col m v w = c := by
  intro c hc v
  by_cases hcm : c = m
  · subst hcm
    rcases v with i | i
    · refine ⟨.inl ⟨if (i : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_, rfl⟩
      intro h
      have := congrArg Fin.val (Sum.inl_injective h)
      simp only at this
      split_ifs at this <;> omega
    · refine ⟨.inr ⟨if (i : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_, rfl⟩
      intro h
      have := congrArg Fin.val (Sum.inr_injective h)
      simp only at this
      split_ifs at this <;> omega
  · have hc' : c < m := lt_of_le_of_ne hc hcm
    rcases v with i | j
    · refine ⟨.inr ⟨(c + 2 * m - ((i : ℕ) + 2)) % m, Nat.mod_lt _ (by omega)⟩, by simp, ?_⟩
      exact hit m c hc' i i.2
    · refine ⟨.inl ⟨(c + 2 * m - ((j : ℕ) + 2)) % m, Nat.mod_lt _ (by omega)⟩, by simp, ?_⟩
      exact hit' m c hc' j j.2

end OMA.X_mo_396913

open OMA.S_mo_396913 OMA.X_mo_396913 in
theorem OMA.solution : type_of% @OMA.S_mo_396913.main := by
  intro m hm heven
  refine ⟨part1 m hm, ?_⟩
  rintro ⟨σ, hfix, hinv, hrain⟩
  have hσinj : Function.Injective σ := σ.injective
  have stepA : ∀ i, ∃ j, σ (.inl i) = .inr j := by
    intro i
    rcases hσi : σ (.inl i) with i' | j
    · exfalso
      have hii' : i ≠ i' := fun h => hfix (.inl i) (by rw [hσi, h])
      have hσi' : σ (.inl i') = .inl i := by rw [← hσi, hinv]
      by_cases hall : ∀ j, ∃ k, σ (.inr j) = .inl k
      · choose τ hτ using hall
        have τinj : Function.Injective τ := fun a b h => by
          have : σ (.inr a) = σ (.inr b) := by rw [hτ a, hτ b, h]
          exact Sum.inr_injective (hσinj this)
        have τne : ∀ j, τ j ∈ (Finset.univ.erase i).erase i' := by
          intro j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro h
            have := hinv (.inr j)
            rw [hτ j, h, hσi'] at this
            exact Sum.inl_ne_inr this
          · intro h
            have := hinv (.inr j)
            rw [hτ j, h, hσi] at this
            exact Sum.inl_ne_inr this
        have hcard := Finset.card_le_card_of_injOn τ (s := Finset.univ)
          (by intro j _; exact τne j) τinj.injOn
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hii', Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
        omega
      · obtain ⟨j, hj⟩ := not_forall.mp hall
        rcases hσj : σ (.inr j) with k | j'
        · exact hj ⟨k, hσj⟩
        · have hcol : col m (.inl i) (σ (.inl i)) = col m (.inr j) (σ (.inr j)) := by
            rw [hσi, hσj]; rfl
          rcases hrain _ _ hcol with h | h
          · exact Sum.inr_ne_inl h
          · rw [hσi] at h; exact Sum.inr_ne_inl h
    · exact ⟨j, rfl⟩
  choose π hπ using stepA
  have πinj : Function.Injective π := fun a b h => by
    have : σ (.inl a) = σ (.inl b) := by rw [hπ, hπ, h]
    exact Sum.inl_injective (hσinj this)
  let c : Fin m → Fin m := fun i => ⟨((i : ℕ) + 1 + ((π i : ℕ) + 1)) % m, Nat.mod_lt _ (by omega)⟩
  have cinj : Function.Injective c := by
    intro a b h
    have hcol : col m (.inl a) (σ (.inl a)) = col m (.inl b) (σ (.inl b)) := by
      rw [hπ, hπ]
      exact congrArg Fin.val h
    rcases hrain _ _ hcol with h' | h'
    · exact (Sum.inl_injective h').symm
    · rw [hπ] at h'; exact absurd h' Sum.inl_ne_inr
  let eπ := Equiv.ofBijective π (Finite.injective_iff_bijective.mp πinj)
  let ec := Equiv.ofBijective c (Finite.injective_iff_bijective.mp cinj)
  have hS : ∑ i : Fin m, (((c i : ℕ)) : ZMod m) = ∑ i : Fin m, ((i : ℕ) : ZMod m) :=
    Equiv.sum_comp ec (fun k => ((k : ℕ) : ZMod m))
  have hP : ∑ i : Fin m, (((π i : ℕ)) : ZMod m) = ∑ i : Fin m, ((i : ℕ) : ZMod m) :=
    Equiv.sum_comp eπ (fun k => ((k : ℕ) : ZMod m))
  have hcc : ∀ i, (((c i : ℕ)) : ZMod m) = ((i : ℕ) : ZMod m) + ((π i : ℕ) : ZMod m) + 2 := by
    intro i
    simp only [c]
    rw [ZMod.natCast_mod]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i _ => hcc i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    hP] at hS
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, add_zero] at hS
  have hS0 : ∑ i : Fin m, ((i : ℕ) : ZMod m) = 0 := by
    have : ∑ i : Fin m, ((i : ℕ) : ZMod m) + ∑ i : Fin m, ((i : ℕ) : ZMod m) =
      ∑ i : Fin m, ((i : ℕ) : ZMod m) + 0 := by rw [add_zero]; exact hS
    exact add_left_cancel this
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i) m, Finset.sum_range_id,
    ZMod.natCast_eq_zero_iff] at hS0
  obtain ⟨t, rfl⟩ := heven
  have ht : 0 < t := by omega
  have hdiv : (t + t) * (t + t - 1) / 2 = t * (t + t - 1) :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  rw [hdiv, show t + t = t * 2 by ring] at hS0
  have h2 : 2 ∣ t * 2 - 1 := Nat.dvd_of_mul_dvd_mul_left ht hS0
  obtain ⟨q, hq⟩ := h2
  omega
