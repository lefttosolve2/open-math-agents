import OMAStatements.S_mo_405065

-- Credit: @faddat

theorem OMA.d_mul_le (x y : ℕ) : (x * y).divisors.card ≤ x.divisors.card * y.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

theorem OMA.pow_le_of_eq (q j j' s s' : ℕ) (hq : q.Prime) (hs' : Nat.Coprime s' q)
    (h : q ^ j * s = q ^ j' * s') : j ≤ j' := by
  by_contra hlt
  obtain ⟨k, rfl⟩ : ∃ k, j = j' + (k + 1) := ⟨j - j' - 1, by omega⟩
  have h1 : q ^ j' * (q ^ (k + 1) * s) = q ^ j' * s' := by rw [← h]; ring
  have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos j') h1
  have h3 : q ∣ s' := ⟨q ^ k * s, by rw [← h2]; ring⟩
  have h4 := Nat.dvd_gcd h3 (dvd_refl q)
  rw [hs'.gcd_eq_one] at h4
  exact hq.one_lt.ne' (Nat.dvd_one.mp h4)

theorem OMA.uniq {G : Type*} [Group G] [Finite G] (q j : ℕ) [hq : Fact q.Prime]
    (K P Q : Subgroup G) (hQK : Q ≤ K) (hPK : P ≤ K) (hn : K ≤ (Subgroup.normalizer (Q : Set G)))
    (hQ : Nat.card Q = q ^ j) (hP : Nat.card P = q ^ j) (hK : ¬ q ^ (j + 1) ∣ Nat.card K) :
    P = Q := by
  have hs : IsPGroup q (P ⊔ Q : Subgroup G) :=
    IsPGroup.to_sup_of_normal_right' (IsPGroup.of_card hP) (IsPGroup.of_card hQ) (hPK.trans hn)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hs
  have hle : P ⊔ Q ≤ K := sup_le hPK hQK
  have hdvd : q ^ k ∣ Nat.card K := hk ▸ Subgroup.card_dvd_of_le hle
  have hkj : k ≤ j := by
    by_contra h
    exact hK ((pow_dvd_pow q (by omega)).trans hdvd)
  have h1 : Q = P ⊔ Q := Subgroup.eq_of_le_of_card_ge le_sup_right (by
    rw [hk, hQ]; exact Nat.pow_le_pow_right hq.out.pos hkj)
  have h2 : P ≤ Q := le_sup_left.trans h1.ge
  exact Subgroup.eq_of_le_of_card_ge h2 (by rw [hP, hQ])

theorem OMA.conj_half {G : Type*} [Group G] (Q : Subgroup G) (g g' : G)
    (e : Q.map (MulAut.conj g').toMonoidHom = Q.map (MulAut.conj g).toMonoidHom) :
    ∀ h ∈ Q, g⁻¹ * g' * h * (g⁻¹ * g')⁻¹ ∈ Q := by
  intro h hh
  have h1 : g' * h * g'⁻¹ ∈ Q.map (MulAut.conj g).toMonoidHom := by
    rw [← e]; exact ⟨h, hh, by simp [MulAut.conj_apply]⟩
  obtain ⟨h0, hh0, hh1⟩ := h1
  have hh1' : g * h0 * g⁻¹ = g' * h * g'⁻¹ := by simpa [MulAut.conj_apply] using hh1
  have : g⁻¹ * g' * h * (g⁻¹ * g')⁻¹ = h0 := by
    calc g⁻¹ * g' * h * (g⁻¹ * g')⁻¹ = g⁻¹ * (g' * h * g'⁻¹) * g := by group
      _ = g⁻¹ * (g * h0 * g⁻¹) * g := by rw [hh1']
      _ = h0 := by group
  rw [this]; exact hh0

theorem OMA.conj_mem {G : Type*} [Group G] (Q : Subgroup G) (g g' : G)
    (e : Q.map (MulAut.conj g').toMonoidHom = Q.map (MulAut.conj g).toMonoidHom) :
    g⁻¹ * g' ∈ (Subgroup.normalizer (Q : Set G)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨OMA.conj_half Q g g' e h, fun hh => ?_⟩
  have := OMA.conj_half Q g' g e.symm _ hh
  have e2 : g'⁻¹ * g * (g⁻¹ * g' * h * (g⁻¹ * g')⁻¹) * (g'⁻¹ * g)⁻¹ = h := by group
  rwa [e2] at this

theorem OMA.perj {G : Type*} [Group G] [Finite G] (q j : ℕ) [hq : Fact q.Prime] (Q : Subgroup G)
    (hQ : Nat.card Q = q ^ j) (t t' : ℕ) (htt : t ∣ t') (ht : Nat.Coprime t' q) :
    (Subgroup.normalizer (Q : Set G)).index *
      Nat.card {L : Subgroup ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) // Nat.card L ∣ t} ≤
    Nat.card {K : Subgroup G // ∃ s, s ∣ t' ∧ Nat.card K = q ^ j * s} := by
  classical
  have hQnc : Nat.card (Q.subgroupOf (Subgroup.normalizer (Q : Set G))) = q ^ j := by
    rw [← hQ]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
  let K₀ : Subgroup ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) → Subgroup G :=
    fun L => (L.comap (QuotientGroup.mk' (Q.subgroupOf (Subgroup.normalizer (Q : Set G))))).map (Subgroup.normalizer (Q : Set G)).subtype
  have hK₀card : ∀ L : Subgroup ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))),
      Nat.card (K₀ L) = q ^ j * Nat.card L := by
    intro L
    have h1 : Nat.card (K₀ L)
        = Nat.card (L.comap (QuotientGroup.mk' (Q.subgroupOf (Subgroup.normalizer (Q : Set G))))) :=
      Subgroup.card_map_of_injective (Subgroup.normalizer (Q : Set G)).subtype_injective
    have h2 : (L.comap (QuotientGroup.mk' (Q.subgroupOf (Subgroup.normalizer (Q : Set G))))).index = L.index :=
      Subgroup.index_comap_of_surjective L (QuotientGroup.mk'_surjective _)
    have h3 := Subgroup.card_mul_index (L.comap (QuotientGroup.mk' (Q.subgroupOf (Subgroup.normalizer (Q : Set G)))))
    have h4 := Subgroup.card_mul_index L
    have h5 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Q.subgroupOf (Subgroup.normalizer (Q : Set G)))
    have hpos : 0 < L.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    rw [h1]
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h2] at h3
    rw [h3, h5, ← h4, hQnc]; ring
  have hQK₀ : ∀ L, Q ≤ K₀ L := by
    intro L x hx
    refine Subgroup.mem_map.mpr ⟨⟨x, Subgroup.le_normalizer hx⟩, ?_, rfl⟩
    rw [Subgroup.mem_comap]
    have : (QuotientGroup.mk' (Q.subgroupOf (Subgroup.normalizer (Q : Set G)))) ⟨x, Subgroup.le_normalizer hx⟩ = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact hx
    rw [this]; exact L.one_mem
  have hK₀N : ∀ L, K₀ L ≤ (Subgroup.normalizer (Q : Set G)) := fun L => Subgroup.map_subtype_le _
  let F : (G ⧸ (Subgroup.normalizer (Q : Set G))) ×
      {L : Subgroup ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) // Nat.card L ∣ t} →
      {K : Subgroup G // ∃ s, s ∣ t' ∧ Nat.card K = q ^ j * s} :=
    fun x => ⟨(K₀ x.2.1).map (MulAut.conj x.1.out).toMonoidHom, Nat.card x.2.1, x.2.2.trans htt, by
      rw [Subgroup.card_map_of_injective (MulAut.conj x.1.out).injective]; exact hK₀card _⟩
  have hF : Function.Injective F := by
    rintro ⟨c, L, hL⟩ ⟨c', L', hL'⟩ h
    have hK : (K₀ L).map (MulAut.conj c.out).toMonoidHom
        = (K₀ L').map (MulAut.conj c'.out).toMonoidHom := congrArg Subtype.val h
    have hnotdvd : ¬ q ^ (j + 1) ∣ Nat.card ((K₀ L).map (MulAut.conj c.out).toMonoidHom) := by
      rw [Subgroup.card_map_of_injective (MulAut.conj c.out).injective, hK₀card, pow_succ]
      intro hd
      have h1 : q ∣ Nat.card L := (Nat.mul_dvd_mul_iff_left (pow_pos hq.out.pos j)).mp hd
      have hq1 : q ∣ t' := h1.trans (hL.trans htt)
      have h4 := Nat.dvd_gcd hq1 (dvd_refl q)
      rw [ht.gcd_eq_one] at h4
      exact hq.out.one_lt.ne' (Nat.dvd_one.mp h4)
    have e := OMA.uniq q j ((K₀ L).map (MulAut.conj c.out).toMonoidHom)
      (Q.map (MulAut.conj c'.out).toMonoidHom) (Q.map (MulAut.conj c.out).toMonoidHom)
      (Subgroup.map_mono (hQK₀ L)) (by rw [hK]; exact Subgroup.map_mono (hQK₀ L'))
      (by rw [← Subgroup.map_equiv_normalizer_eq]; exact Subgroup.map_mono (hK₀N L))
      (by rw [Subgroup.card_map_of_injective (MulAut.conj c.out).injective, hQ])
      (by rw [Subgroup.card_map_of_injective (MulAut.conj c'.out).injective, hQ]) hnotdvd
    have hmem := OMA.conj_mem Q c.out c'.out e
    have hc : c = c' := by
      rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]; exact hmem
    subst hc
    have h2 : K₀ L = K₀ L' := Subgroup.map_injective (MulAut.conj c.out).injective hK
    have h3 : L.comap (QuotientGroup.mk' (Q.subgroupOf (Subgroup.normalizer (Q : Set G))))
        = L'.comap (QuotientGroup.mk' (Q.subgroupOf (Subgroup.normalizer (Q : Set G)))) :=
      Subgroup.map_injective (Subgroup.normalizer (Q : Set G)).subtype_injective h2
    have h4 : L = L' := Subgroup.comap_injective (QuotientGroup.mk'_surjective _) h3
    subst h4; rfl
  calc (Subgroup.normalizer (Q : Set G)).index *
        Nat.card {L : Subgroup ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) // Nat.card L ∣ t}
      = Nat.card ((G ⧸ (Subgroup.normalizer (Q : Set G))) ×
          {L : Subgroup ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) // Nat.card L ∣ t}) := by
        rw [Nat.card_prod, Subgroup.index_eq_card]
    _ ≤ _ := Nat.card_le_card_of_injective F hF

theorem OMA.key.{u} : ∀ m : ℕ, ∀ (G : Type u) [Group G] [Finite G], m ∣ Nat.card G →
    Nat.Coprime m (Nat.card G / m) →
    m.divisors.card ≤ Nat.card {K : Subgroup G // Nat.card K ∣ m} := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hmG hcop
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hm1 : m = 1
  · subst hm1
    rw [Nat.divisors_one, Finset.card_singleton]
    have : Nonempty {K : Subgroup G // Nat.card K ∣ 1} := ⟨⟨⊥, by simp⟩⟩
    exact Nat.card_pos
  have hqp : (m.minFac).Prime := Nat.minFac_prime hm1
  have : Fact (m.minFac).Prime := ⟨hqp⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = m.minFac := ⟨_, rfl⟩
  rw [← hqdef] at hqp
  have : Fact q.Prime := ⟨hqp⟩
  obtain ⟨b, hb⟩ : ∃ b, b = m.factorization q := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = m / q ^ b := ⟨_, rfl⟩
  have hmm : q ^ b * m' = m := by rw [hm', hb]; exact Nat.ordProj_mul_ordCompl_eq_self m q
  have hcop' : Nat.Coprime m' q := by
    rw [hm', hb]; exact (Nat.coprime_ordCompl hqp hm0).symm
  have hbpos : 0 < b := by
    rw [hb]; exact hqp.factorization_pos_of_dvd hm0 (hqdef ▸ Nat.minFac_dvd m)
  have hm'pos : 0 < m' := Nat.pos_of_ne_zero (by
    rintro h; rw [h, mul_zero] at hmm; exact hm0 hmm.symm)
  have hm'lt : m' < m := by
    have h2 : 2 ≤ q ^ b := (hqp.two_le).trans (Nat.le_self_pow hbpos.ne' q)
    nlinarith
  obtain ⟨u, hu⟩ := hmG
  have hucop : Nat.Coprime m u := by
    have : Nat.card G / m = u := by
      rw [hu]; exact Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hm0)
    rwa [this] at hcop
  have hper : ∀ j, j ≤ b → m'.divisors.card ≤
      Nat.card {K : Subgroup G // ∃ s, s ∣ m' ∧ Nat.card K = q ^ j * s} := by
    intro j hj
    have hdv : q ^ j ∣ Nat.card G := by
      rw [hu, ← hmm]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow q hj) _) _
    obtain ⟨Q, hQ⟩ := Sylow.exists_subgroup_card_pow_prime q hdv
    have hQnc : Nat.card (Q.subgroupOf (Subgroup.normalizer (Q : Set G))) = q ^ j := by
      rw [← hQ]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
    have hNG : (Subgroup.normalizer (Q : Set G)).index * Nat.card (Subgroup.normalizer (Q : Set G)) = Nat.card G :=
      Subgroup.index_mul_card (Subgroup.normalizer (Q : Set G))
    have hNq : Nat.card (Subgroup.normalizer (Q : Set G))
        = Nat.card ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) * q ^ j := by
      rw [← hQnc]; exact Subgroup.card_eq_card_quotient_mul_card_subgroup _
    obtain ⟨m'', hm''⟩ : ∃ m'', m'' = Nat.gcd m' (Nat.card (Subgroup.normalizer (Q : Set G))) := ⟨_, rfl⟩
    have hm''pos : 0 < m'' := by rw [hm'']; exact Nat.gcd_pos_of_pos_left _ hm'pos
    have hm''dvd : m'' ∣ m' := by rw [hm'']; exact Nat.gcd_dvd_left _ _
    have hm''le : m'' ≤ m' := Nat.le_of_dvd hm'pos hm''dvd
    have hm''q : Nat.Coprime m'' (q ^ j) :=
      Nat.Coprime.pow_right j (hcop'.coprime_dvd_left hm''dvd)
    have h1 : m'' ∣ Nat.card ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) := by
      have : m'' ∣ Nat.card ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) * q ^ j := by
        rw [← hNq, hm'']; exact Nat.gcd_dvd_right _ _
      exact hm''q.dvd_of_dvd_mul_right this
    have hG' : Nat.card G = m' * (q ^ b * u) := by rw [hu, ← hmm]; ring
    have hcopU : Nat.Coprime m' (q ^ b * u) := by
      apply Nat.Coprime.mul_right (Nat.Coprime.pow_right b hcop')
      exact hucop.coprime_dvd_left (Dvd.intro_left _ hmm)
    have hNdvd : Nat.card (Subgroup.normalizer (Q : Set G)) ∣ m' * (q ^ b * u) :=
      hG' ▸ Subgroup.card_subgroup_dvd_card (Subgroup.normalizer (Q : Set G))
    have hsplit : Nat.card (Subgroup.normalizer (Q : Set G))
        = m'' * Nat.gcd (Nat.card (Subgroup.normalizer (Q : Set G))) (q ^ b * u) := by
      have h := Nat.Coprime.gcd_mul (Nat.card (Subgroup.normalizer (Q : Set G))) hcopU
      rw [Nat.gcd_eq_left hNdvd] at h
      rw [hm'', Nat.gcd_comm m']; exact h
    have h2 : Nat.Coprime m'' (Nat.card ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) / m'') := by
      obtain ⟨w, hw⟩ := h1
      rw [hw, Nat.mul_div_cancel_left w hm''pos]
      have h3 : m'' * (w * q ^ j) = m'' * Nat.gcd (Nat.card (Subgroup.normalizer (Q : Set G))) (q ^ b * u) := by
        rw [← hsplit, hNq, hw]; ring
      have hw2 : w * q ^ j = Nat.gcd (Nat.card (Subgroup.normalizer (Q : Set G))) (q ^ b * u) :=
        Nat.eq_of_mul_eq_mul_left hm''pos h3
      have hwU : w ∣ q ^ b * u := (Dvd.intro _ hw2).trans (Nat.gcd_dvd_right _ _)
      exact (hcopU.coprime_dvd_left hm''dvd).coprime_dvd_right hwU
    have hih := ih m'' (lt_of_le_of_lt hm''le hm'lt)
      ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) h1 h2
    have hp := OMA.perj q j Q hQ m'' m' hm''dvd hcop'
    have ha : m'.divisors.card ≤ (Subgroup.normalizer (Q : Set G)).index * m''.divisors.card := by
      have hd : m' ∣ Nat.gcd m' (Subgroup.normalizer (Q : Set G)).index * m'' := by
        have h3 : m' ∣ Nat.gcd m' ((Subgroup.normalizer (Q : Set G)).index * Nat.card (Subgroup.normalizer (Q : Set G))) := by
          rw [hNG, hG']; exact Nat.dvd_gcd (dvd_refl _) (Dvd.intro _ rfl)
        rw [hm'']
        exact h3.trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
      have hidx : 0 < (Subgroup.normalizer (Q : Set G)).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hne : Nat.gcd m' (Subgroup.normalizer (Q : Set G)).index * m'' ≠ 0 :=
        Nat.mul_ne_zero (Nat.gcd_pos_of_pos_left _ hm'pos).ne' hm''pos.ne'
      calc m'.divisors.card ≤ (Nat.gcd m' (Subgroup.normalizer (Q : Set G)).index * m'').divisors.card :=
            Finset.card_le_card (Nat.divisors_subset_of_dvd hne hd)
        _ ≤ (Nat.gcd m' (Subgroup.normalizer (Q : Set G)).index).divisors.card * m''.divisors.card :=
            OMA.d_mul_le _ _
        _ ≤ (Subgroup.normalizer (Q : Set G)).index * m''.divisors.card := by
            apply Nat.mul_le_mul_right
            exact (Nat.card_divisors_le_self _).trans (Nat.gcd_le_right _ hidx)
    calc m'.divisors.card ≤ (Subgroup.normalizer (Q : Set G)).index * m''.divisors.card := ha
      _ ≤ (Subgroup.normalizer (Q : Set G)).index * Nat.card
            {L : Subgroup ((Subgroup.normalizer (Q : Set G)) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))) // Nat.card L ∣ m''} :=
          Nat.mul_le_mul_left _ hih
      _ ≤ _ := hp
  have hdm : m.divisors.card = (b + 1) * m'.divisors.card := by
    rw [← hmm, Nat.Coprime.card_divisors_mul (Nat.Coprime.pow_left b hcop'.symm),
      Nat.divisors_prime_pow hqp, Finset.card_map, Finset.card_range]
  rw [hdm]
  classical
  have hemb : ∀ j : Fin (b + 1), ∃ e : Fin m'.divisors.card →
      {K : Subgroup G // ∃ s, s ∣ m' ∧ Nat.card K = q ^ (j : ℕ) * s}, Function.Injective e := by
    intro j
    have h := hper j (Nat.lt_succ_iff.mp j.2)
    let _ := Fintype.ofFinite {K : Subgroup G // ∃ s, s ∣ m' ∧ Nat.card K = q ^ (j : ℕ) * s}
    rw [Nat.card_eq_fintype_card] at h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m'.divisors.card)
      (β := {K : Subgroup G // ∃ s, s ∣ m' ∧ Nat.card K = q ^ (j : ℕ) * s}) (by simpa using h)
    exact ⟨e, e.injective⟩
  choose e he using hemb
  let Φ : Fin (b + 1) × Fin m'.divisors.card → {K : Subgroup G // Nat.card K ∣ m} := fun x =>
    ⟨(e x.1 x.2).1, by
      obtain ⟨s, hs, hc⟩ := (e x.1 x.2).2
      rw [hc, ← hmm]
      exact Nat.mul_dvd_mul (pow_dvd_pow q (Nat.lt_succ_iff.mp x.1.2)) hs⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    have hK : (e j i).1 = (e j' i').1 := congrArg Subtype.val h
    obtain ⟨s, hs, hc⟩ := (e j i).2
    obtain ⟨s', hs', hc'⟩ := (e j' i').2
    have hcc : q ^ (j : ℕ) * s = q ^ (j' : ℕ) * s' := by rw [← hc, ← hc', hK]
    have hjj : (j : ℕ) = j' := le_antisymm
      (OMA.pow_le_of_eq q j j' s s' hqp (hcop'.coprime_dvd_left hs') hcc)
      (OMA.pow_le_of_eq q j' j s' s hqp (hcop'.coprime_dvd_left hs) hcc.symm)
    have hj : j = j' := Fin.ext hjj
    subst hj
    have h5 : e j i = e j i' := Subtype.ext hK
    rw [he j h5]
  calc (b + 1) * m'.divisors.card = Nat.card (Fin (b + 1) × Fin m'.divisors.card) := by simp
    _ ≤ _ := Nat.card_le_card_of_injective Φ hΦ

theorem OMA.solution : type_of% @OMA.S_mo_405065.main := by
  intro G _ _
  have h := OMA.key (Nat.card G) G (dvd_refl _)
    (by rw [Nat.div_self Nat.card_pos]; exact Nat.coprime_one_right _)
  exact h.trans (Nat.card_le_card_of_injective (fun K => K.1) Subtype.val_injective)
