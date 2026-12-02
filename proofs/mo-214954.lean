import OMAStatements.S_mo_214954

theorem OMA_aux_totient_dvd (G : Type) [Group G] [Fintype G] (d : ℕ) :
    Nat.totient d ∣ (Finset.univ.filter (fun g : G => orderOf g = d)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : G => Subgroup.zpowers g)
    (t := (Finset.univ.filter (fun g : G => orderOf g = d)).image
      (fun g => Subgroup.zpowers g))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  apply Finset.dvd_sum
  intro C hC
  obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hC
  have hg0d : orderOf g0 = d := (Finset.mem_filter.1 hg0).2
  have hfib : (Finset.univ.filter (fun g : G => orderOf g = d)).filter
      (fun a => Subgroup.zpowers a = Subgroup.zpowers g0) =
      ((Finset.range d).filter (fun k => d.Coprime k)).image (fun k => g0 ^ k) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨ha, hz⟩
      have hmem : a ∈ Subgroup.zpowers g0 := hz ▸ Subgroup.mem_zpowers a
      rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf] at hmem
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hmem
      rw [Finset.mem_range, hg0d] at hk
      refine ⟨k, ⟨hk, ?_⟩, rfl⟩
      have h := orderOf_pow (n := k) g0
      rw [ha, hg0d] at h
      have hdpos : 0 < d := hg0d ▸ orderOf_pos g0
      rcases Nat.div_eq_self.1 h.symm with h' | h'
      · omega
      · exact h'
    · rintro ⟨k, ⟨hk, hcop⟩, rfl⟩
      have hord : orderOf (g0 ^ k) = orderOf g0 :=
        Nat.Coprime.orderOf_pow (by rw [hg0d]; exact hcop)
      refine ⟨hord.trans hg0d, ?_⟩
      apply Subgroup.eq_of_le_of_card_ge
      · exact (Subgroup.zpowers_le).2 (Subgroup.pow_mem _ (Subgroup.mem_zpowers g0) k)
      · rw [Nat.card_zpowers, Nat.card_zpowers, hord]
  rw [hfib, Finset.card_image_of_injOn, ← Nat.totient_eq_card_coprime]
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
  exact pow_injOn_Iio_orderOf (by simpa [hg0d] using ha.1) (by simpa [hg0d] using hb.1) hab

theorem OMA.solution : type_of% @OMA.S_mo_214954.main := by
  intro G _ _
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcard : ∀ d : ℕ, Nat.card {g : G // orderOf g = d} =
      (Finset.univ.filter (fun g : G => orderOf g = d)).card := by
    intro d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmul : ∀ d : ℕ, (Finset.univ.filter (fun g : G => orderOf g = d)).card / Nat.totient d
      * Nat.totient d = (Finset.univ.filter (fun g : G => orderOf g = d)).card :=
    fun d => Nat.div_mul_cancel (OMA_aux_totient_dvd G d)
  refine ⟨fun d => (Finset.univ.filter (fun g : G => orderOf g = d)).card / Nat.totient d,
    fun d _ => by rw [hcard]; exact hmul d, ?_⟩
  simp only [hmul]
  rw [sum_card_orderOf_eq_card_pow_eq_one (Nat.card_pos.ne')]
  rw [Nat.card_eq_fintype_card]
  simp [pow_card_eq_one]
