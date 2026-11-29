import FormalConjectures.Wikipedia.LeinsterGroup

/-! Abelian Leinster groups. -/

open scoped Classical

private lemma leinster_sum (G : Type*) [CommGroup G] [Fintype G] :
    LeinsterGroup.IsLeinster G ↔ ∑ H : Subgroup G, Nat.card H = 2 * Fintype.card G :=
  iff_of_eq (congrArg (· = 2 * Fintype.card G) (Fintype.sum_equiv
    (Equiv.subtypeUnivEquiv fun H : Subgroup G => H.normal_of_isMulCommutative)
    (fun H => Nat.card (H : Subgroup G)) _ fun _ => rfl))

private lemma sum_cyc (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] :
    ∑ H : Subgroup G, Nat.card H = ∑ d ∈ (Fintype.card G).divisors, d := by
  have hk (H : Subgroup G) : H = (powMonoidHom (Nat.card H)).ker :=
    Subgroup.eq_of_le_of_card_ge
      (fun x hx => by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, Nat.card_eq_fintype_card]
        exact congrArg Subtype.val (pow_card_eq_one (x := (⟨x, hx⟩ : H))))
      (by rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (Subgroup.card_subgroup_dvd_card H)])
  refine Finset.sum_bij (fun H _ => Nat.card H)
    (fun H _ => Nat.mem_divisors.2
      ⟨by simpa using Subgroup.card_subgroup_dvd_card H, Fintype.card_ne_zero⟩)
    (fun H₁ _ H₂ _ h => by rw [hk H₁, hk H₂, h])
    (fun d hd => ⟨(powMonoidHom d).ker, Finset.mem_univ _, by
      rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card,
        Nat.gcd_eq_right (Nat.mem_divisors.1 hd).1]⟩)
    (fun _ _ => rfl)

private lemma cyc_of_leinster (G : Type*) [CommGroup G] [Fintype G]
    (hL : LeinsterGroup.IsLeinster G) : IsCyclic G := by
  by_contra hnc
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  let ψ := φ.trans (DirectSum.addEquivProd _)
  by_cases hp2 : ∃ i j : ι, i ≠ j ∧ e i ≠ 0 ∧ e j ≠ 0 ∧ p i = p j
  · obtain ⟨i, j, hij, hi, hj, hpij⟩ := hp2
    let q := p i
    have : Fact q.Prime := ⟨hp i⟩
    have di : q ∣ p i ^ e i := dvd_pow_self _ hi
    have dj : q ∣ p j ^ e j := hpij ▸ dvd_pow_self _ hj
    let f : Additive G →+ ZMod q × ZMod q :=
      ⟨⟨fun g => (ZMod.castHom di (ZMod q) (ψ g i), ZMod.castHom dj (ZMod q) (ψ g j)), by simp⟩,
        fun _ _ => by simp only [map_add, Pi.add_apply, Prod.mk_add_mk]⟩
    have hf : Function.Surjective f := fun ⟨a, b⟩ => by
      obtain ⟨a', rfl⟩ := ZMod.castHom_surjective di a
      obtain ⟨b', rfl⟩ := ZMod.castHom_surjective dj b
      refine ⟨ψ.symm fun k => if h1 : k = i then h1 ▸ a' else if h2 : k = j then h2 ▸ b' else 0,
        ?_⟩
      simp [f, hij.symm]
    let L : Option (ZMod q) → ZMod q × ZMod q →+ ZMod q
      | none => AddMonoidHom.snd _ _
      | some a => ⟨⟨fun v => v.1 + a * v.2, by simp⟩, fun _ _ => by simp [mul_add]; ring⟩
    have hL' : ∀ t, Function.Surjective (L t) := by
      rintro (_ | a) z; exacts [⟨(0, z), rfl⟩, ⟨(z, 0), by simp [L]⟩]
    let K (t : Option (ZMod q)) := ((L t).comp f).ker
    have hs (t) : Function.Surjective ((L t).comp f) := fun z =>
      let ⟨v, hv⟩ := hL' t z; let ⟨g, hg⟩ := hf v; ⟨g, by simp [hg, hv]⟩
    have hiK : Function.Injective K := fun t₁ t₂ h => by
      have hk (v) : v ∈ (L t₁).ker ↔ v ∈ (L t₂).ker := by
        obtain ⟨g, rfl⟩ := hf v; simpa [K] using SetLike.ext_iff.1 h g
      rcases t₁ with _ | a <;> rcases t₂ with _ | b
      · rfl
      · have := (hk (1, 0)).1 rfl; simp [L] at this
      · have := (hk (1, 0)).2 rfl; simp [L] at this
      · have := (hk (-a, 1)).1 (by simp [L]); simp [L] at this
        exact congrArg some (by linear_combination -this)
    have hcK (t) : Nat.card (K t) * q = Fintype.card G := by
      have h := AddSubgroup.card_mul_index (K t)
      rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 (hs t),
        AddSubgroup.card_top, Nat.card_zmod] at h
      simpa [Nat.card_eq_fintype_card] using h
    have hnK (t) (ht : K t = ⊤) : False := by
      obtain ⟨g, hg⟩ := hs t 1
      have : g ∈ K t := ht ▸ trivial
      rw [AddMonoidHom.mem_ker, hg] at this
      exact one_ne_zero this
    have hsum : ∑ H : AddSubgroup (Additive G), Nat.card H = 2 * Fintype.card G := by
      rw [← (leinster_sum G).1 hL]
      exact Fintype.sum_equiv (Subgroup.toAddSubgroup (G := G)).toEquiv.symm _ _ fun H =>
        Nat.card_congr (Equiv.subtypeEquiv Additive.toMul fun _ => Iff.rfl)
    have hle : ∑ H ∈ insert ⊤ (Finset.univ.image K), Nat.card H ≤
        ∑ H : AddSubgroup (Additive G), Nat.card H :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [hsum, Finset.sum_insert fun h => let ⟨t, _, ht⟩ := Finset.mem_image.1 h; hnK t ht,
      Finset.sum_image fun _ _ _ _ h => hiK h] at hle
    have h1 := Nat.mul_le_mul_left q hle
    have h2 : ∑ t : Option (ZMod q), q * Nat.card (K t) = (q + 1) * Fintype.card G := by
      rw [Finset.sum_congr rfl fun t _ => (mul_comm q _).trans (hcK t),
        Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, smul_eq_mul]
    have htop : Nat.card (⊤ : AddSubgroup (Additive G)) = Fintype.card G := by
      rw [AddSubgroup.card_top, Nat.card_congr Additive.toMul, Nat.card_eq_fintype_card]
    rw [mul_add, Finset.mul_sum, h2, htop] at h1
    have := Fintype.card_pos (α := G)
    nlinarith
  · have hcop : Pairwise (Function.onFun Nat.Coprime fun i => p i ^ e i) := fun i j hij => by
      dsimp only [Function.onFun]
      by_cases hi : e i = 0; · simp [hi]
      by_cases hj : e j = 0; · simp [hj]
      exact ((Nat.coprime_primes (hp i) (hp j)).2 fun h => hp2 ⟨i, j, hij, hi, hj, h⟩).pow _ _
    exact hnc (isAddCyclic_additive_iff.1
      ((ψ.trans (ZMod.prodEquivPi _ hcop).toAddEquiv.symm).isAddCyclic.2 inferInstance))

theorem OMA.solution : type_of% @LeinsterGroup.abelian_is_leinster_iff_cyclic_perfect := by
  intro G _ _
  refine ⟨fun hL => ?_, fun ⟨_, hp⟩ => ?_⟩
  · have := cyc_of_leinster G hL
    exact ⟨this, (Nat.perfect_iff_sum_divisors_eq_two_mul Fintype.card_pos).2
      ((sum_cyc G).symm.trans ((leinster_sum G).1 hL))⟩
  · rw [leinster_sum, sum_cyc]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul Fintype.card_pos).1 hp
