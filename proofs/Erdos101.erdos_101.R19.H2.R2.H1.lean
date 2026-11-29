import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2

-- Credit: @Oceanswave
/-! Tripartite rainbow and focal-vertex link extraction (`Erdos101.erdos_101.R19.H2.R2.H1`). -/

open EuclideanGeometry
open scoped Classical

private lemma fin3_surj_iff (c0 c1 c2 : Fin 3) :
    (c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2) ↔ (∀ k : Fin 3, k = c0 ∨ k = c1 ∨ k = c2) := by
  decide +revert

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2.H1 := by
  intro c hc S hSpos T hTsub hTcard
  let good : (S → Fin 3) → Finset (ℝ² × ℝ² × ℝ²) := fun f =>
    (S ×ˢ (S ×ˢ S)).filter (fun xyz =>
      ∃ h1 : xyz.1 ∈ S, ∃ h2 : xyz.2.1 ∈ S, ∃ h3 : xyz.2.2 ∈ S,
        f ⟨xyz.1, h1⟩ = 0 ∧ f ⟨xyz.2.1, h2⟩ = 1 ∧ f ⟨xyz.2.2, h3⟩ = 2 ∧
        ({xyz.1, xyz.2.1, xyz.2.2} : Finset ℝ²) ∈ T)
  let hit (f : S → Fin 3) (t : Finset ℝ²) : Prop :=
    ∃ x ∈ t, ∃ y ∈ t, ∃ z ∈ t,
      ∃ hx : x ∈ S, ∃ hy : y ∈ S, ∃ hz : z ∈ S,
        f ⟨x, hx⟩ = 0 ∧ f ⟨y, hy⟩ = 1 ∧ f ⟨z, hz⟩ = 2
  have hsingle : ∀ t ∈ T,
      27 * (Finset.univ.filter (fun f : S → Fin 3 => hit f t)).card =
      6 * Fintype.card (S → Fin 3) := by
    intro t ht
    obtain ⟨htS, ht3⟩ := Finset.mem_powersetCard.mp (hTsub ht)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht3
    have hxS : x ∈ S := htS (by simp)
    have hyS : y ∈ S := htS (by simp)
    have hzS : z ∈ S := htS (by simp)
    let a : S := ⟨x, hxS⟩
    let b : S := ⟨y, hyS⟩
    let d : S := ⟨z, hzS⟩
    have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
    have had : a ≠ d := fun h => hxz (congrArg Subtype.val h)
    have hbd : b ≠ d := fun h => hyz (congrArg Subtype.val h)
    let C := Finset.univ.filter (fun f : S → Fin 3 =>
      f a ≠ f b ∧ f a ≠ f d ∧ f b ≠ f d)
    have hfilt_eq : Finset.univ.filter (fun f : S → Fin 3 => hit f {x, y, z}) = C := by
      ext f
      simp only [C, hit, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [fin3_surj_iff]
      constructor
      · rintro ⟨u, hu, v, hv, w, hw, huS, hvS, hwS, h0, h1, h2⟩ k
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl h0.symm
          · exact Or.inr (Or.inl h0.symm)
          · exact Or.inr (Or.inr h0.symm)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl h1.symm
          · exact Or.inr (Or.inl h1.symm)
          · exact Or.inr (Or.inr h1.symm)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Or.inl h2.symm
          · exact Or.inr (Or.inl h2.symm)
          · exact Or.inr (Or.inr h2.symm)
      · intro hsurj
        have hex : ∀ k : Fin 3, ∃ u ∈ ({x, y, z} : Finset ℝ²), ∃ hu : u ∈ S, f ⟨u, hu⟩ = k := by
          intro k
          rcases hsurj k with h | h | h
          · exact ⟨x, by simp, hxS, h.symm⟩
          · exact ⟨y, by simp, hyS, h.symm⟩
          · exact ⟨z, by simp, hzS, h.symm⟩
        obtain ⟨u, hu, huS, h0⟩ := hex 0
        obtain ⟨v, hv, hvS, h1⟩ := hex 1
        obtain ⟨w, hw, hwS, h2⟩ := hex 2
        exact ⟨u, hu, v, hv, w, hw, huS, hvS, hwS, h0, h1, h2⟩
    rw [hfilt_eq]
    let P3 : Finset (Fin 3 × Fin 3 × Fin 3) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)
    have hP3 : P3.card = 6 := by decide
    let Base := Finset.univ.filter (fun f : S → Fin 3 => f a = 0 ∧ f b = 0 ∧ f d = 0)
    let φ : (Fin 3 × Fin 3 × Fin 3) × Base → (S → Fin 3) := fun ⟨⟨k1, k2, k3⟩, ⟨f, _⟩⟩ v =>
      if v = a then k1 else if v = b then k2 else if v = d then k3 else f v
    have hbij_all : Function.Bijective φ := by
      constructor
      · rintro ⟨⟨k1, k2, k3⟩, ⟨f1, hf1⟩⟩ ⟨⟨j1, j2, j3⟩, ⟨f2, hf2⟩⟩ heq
        have hk1 : k1 = j1 := by simpa [φ] using congrFun heq a
        have hk2 : k2 = j2 := by simpa [φ, hab.symm] using congrFun heq b
        have hk3 : k3 = j3 := by simpa [φ, had.symm, hbd.symm] using congrFun heq d
        have hf : f1 = f2 := by
          funext v
          by_cases hva : v = a
          · subst hva; exact (Finset.mem_filter.mp hf1).2.1.trans (Finset.mem_filter.mp hf2).2.1.symm
          · by_cases hvb : v = b
            · subst hvb; exact (Finset.mem_filter.mp hf1).2.2.1.trans (Finset.mem_filter.mp hf2).2.2.1.symm
            · by_cases hvd : v = d
              · subst hvd; exact (Finset.mem_filter.mp hf1).2.2.2.trans (Finset.mem_filter.mp hf2).2.2.2.symm
              · simpa [φ, hva, hvb, hvd] using congrFun heq v
        subst hk1; subst hk2; subst hk3; subst hf; rfl
      · intro f
        let f0 : S → Fin 3 := fun v => if v = a ∨ v = b ∨ v = d then 0 else f v
        have hf0 : f0 ∈ Base := by simp [Base, f0]
        refine ⟨⟨⟨f a, f b, f d⟩, ⟨f0, hf0⟩⟩, ?_⟩
        funext v
        by_cases hva : v = a
        · subst hva; simp [φ]
        · by_cases hvb : v = b
          · subst hvb; simp [φ, hab.symm]
          · by_cases hvd : v = d
            · subst hvd; simp [φ, had.symm, hbd.symm]
            · simp [φ, f0, hva, hvb, hvd]
    let ψ : P3 × Base → C := fun ⟨⟨⟨k1, k2, k3⟩, hp⟩, ⟨f, hf⟩⟩ =>
      ⟨φ ⟨⟨k1, k2, k3⟩, ⟨f, hf⟩⟩, by
        obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [φ, hab.symm, had.symm, hbd.symm, h1, h2, h3]⟩
    have hbij_C : Function.Bijective ψ := by
      constructor
      · rintro ⟨⟨⟨k1, k2, k3⟩, hp1⟩, ⟨f1, hf1⟩⟩ ⟨⟨⟨j1, j2, j3⟩, hp2⟩, ⟨f2, hf2⟩⟩ heq
        have hval : ((k1, k2, k3), (⟨f1, hf1⟩ : Base)) = ((j1, j2, j3), ⟨f2, hf2⟩) :=
          hbij_all.1 (congrArg Subtype.val heq)
        cases hval; rfl
      · rintro ⟨f, hfC⟩
        obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hfC
        let f0 : S → Fin 3 := fun v => if v = a ∨ v = b ∨ v = d then 0 else f v
        have hf0 : f0 ∈ Base := by simp [Base, f0]
        have hp3 : (f a, f b, f d) ∈ P3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
        refine ⟨⟨⟨(f a, f b, f d), hp3⟩, ⟨f0, hf0⟩⟩, Subtype.ext ?_⟩
        funext v
        by_cases hva : v = a
        · subst hva; simp [ψ, φ]
        · by_cases hvb : v = b
          · subst hvb; simp [ψ, φ, hab.symm]
          · by_cases hvd : v = d
            · subst hvd; simp [ψ, φ, had.symm, hbd.symm]
            · simp [ψ, φ, f0, hva, hvb, hvd]
    have hc_all := Fintype.card_of_bijective hbij_all
    have hc_C := Fintype.card_of_bijective hbij_C
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc_all hc_C
    rw [hP3] at hc_C
    omega
  have hgood_eq : ∀ f : S → Fin 3, (good f).card = (T.filter (fun t => hit f t)).card := by
    intro f
    refine Finset.card_bij (fun xyz _ => ({xyz.1, xyz.2.1, xyz.2.2} : Finset ℝ²)) ?_ ?_ ?_
    · intro xyz hxyz
      obtain ⟨_, hxS, hyS, hzS, h0, h1, h2, hmemT⟩ := Finset.mem_filter.mp hxyz
      exact Finset.mem_filter.mpr ⟨hmemT, xyz.1, by simp, xyz.2.1, by simp, xyz.2.2, by simp,
        hxS, hyS, hzS, h0, h1, h2⟩
    · intro a ha b hb heq
      obtain ⟨_, ha1, ha2, ha3, ha0, ha1', ha2', _⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hb1, hb2, hb3, hb0, hb1', hb2', _⟩ := Finset.mem_filter.mp hb
      have hfst : a.1 = b.1 := by
        have hmem : a.1 ∈ ({b.1, b.2.1, b.2.2} : Finset ℝ²) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact h
        · exfalso
          have : (⟨a.1, ha1⟩ : S) = ⟨b.2.1, hb2⟩ := Subtype.ext h
          rw [this, hb1'] at ha0; exact absurd ha0 (by decide)
        · exfalso
          have : (⟨a.1, ha1⟩ : S) = ⟨b.2.2, hb3⟩ := Subtype.ext h
          rw [this, hb2'] at ha0; exact absurd ha0 (by decide)
      have hsnd : a.2.1 = b.2.1 := by
        have hmem : a.2.1 ∈ ({b.1, b.2.1, b.2.2} : Finset ℝ²) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exfalso
          have : (⟨a.2.1, ha2⟩ : S) = ⟨b.1, hb1⟩ := Subtype.ext h
          rw [this, hb0] at ha1'; exact absurd ha1' (by decide)
        · exact h
        · exfalso
          have : (⟨a.2.1, ha2⟩ : S) = ⟨b.2.2, hb3⟩ := Subtype.ext h
          rw [this, hb2'] at ha1'; exact absurd ha1' (by decide)
      have hthd : a.2.2 = b.2.2 := by
        have hmem : a.2.2 ∈ ({b.1, b.2.1, b.2.2} : Finset ℝ²) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exfalso
          have : (⟨a.2.2, ha3⟩ : S) = ⟨b.1, hb1⟩ := Subtype.ext h
          rw [this, hb0] at ha2'; exact absurd ha2' (by decide)
        · exfalso
          have : (⟨a.2.2, ha3⟩ : S) = ⟨b.2.1, hb2⟩ := Subtype.ext h
          rw [this, hb1'] at ha2'; exact absurd ha2' (by decide)
        · exact h
      ext <;> simp [hfst, hsnd, hthd]
    · intro t ht
      obtain ⟨htT, x, hxt, y, hyt, z, hzt, hxS, hyS, hzS, h0, h1, h2⟩ := Finset.mem_filter.mp ht
      have hxy : x ≠ y := fun h => by
        have : (⟨x, hxS⟩ : S) = ⟨y, hyS⟩ := Subtype.ext h
        rw [this, h1] at h0; exact absurd h0 (by decide)
      have hxz : x ≠ z := fun h => by
        have : (⟨x, hxS⟩ : S) = ⟨z, hzS⟩ := Subtype.ext h
        rw [this, h2] at h0; exact absurd h0 (by decide)
      have hyz : y ≠ z := fun h => by
        have : (⟨y, hyS⟩ : S) = ⟨z, hzS⟩ := Subtype.ext h
        rw [this, h2] at h1; exact absurd h1 (by decide)
      have hteq : ({x, y, z} : Finset ℝ²) = t := by
        have hsub : ({x, y, z} : Finset ℝ²) ⊆ t := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hyz]
          · simp [hxy, hxz]
        have ht3 := (Finset.mem_powersetCard.mp (hTsub htT)).2
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      refine ⟨(x, y, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, Finset.mem_product.mpr ⟨hyS, hzS⟩⟩,
        hxS, hyS, hzS, h0, h1, h2, hteq.symm ▸ htT⟩, hteq⟩
  have hsum : 27 * ∑ f : S → Fin 3, (good f).card = 6 * T.card * Fintype.card (S → Fin 3) := by
    have hswap : ∑ f : S → Fin 3, (good f).card =
        ∑ t ∈ T, (Finset.univ.filter (fun f : S → Fin 3 => hit f t)).card := by
      calc ∑ f : S → Fin 3, (good f).card
          = ∑ f : S → Fin 3, ∑ t ∈ T, if hit f t then 1 else 0 :=
            Finset.sum_congr rfl fun f _ => by
              rw [hgood_eq, Finset.card_filter]
              exact Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
        _ = ∑ t ∈ T, ∑ f : S → Fin 3, if hit f t then 1 else 0 := Finset.sum_comm
        _ = ∑ t ∈ T, (Finset.univ.filter (fun f : S → Fin 3 => hit f t)).card :=
            Finset.sum_congr rfl fun t _ => by rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    calc ∑ t ∈ T, 27 * (Finset.univ.filter (fun f : S → Fin 3 => hit f t)).card
        = ∑ _t ∈ T, 6 * Fintype.card (S → Fin 3) := Finset.sum_congr rfl hsingle
      _ = T.card * (6 * Fintype.card (S → Fin 3)) := by simp
      _ = 6 * T.card * Fintype.card (S → Fin 3) := by ring
  have hex : ∃ f : S → Fin 3, 6 * T.card ≤ 27 * (good f).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ f : S → Fin 3, 27 * (good f).card < ∑ _f : S → Fin 3, 6 * T.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hall f
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum, mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨f, hf⟩ := hex
  let V1 := S.filter (fun x => ∃ h : x ∈ S, f ⟨x, h⟩ = 0)
  let V2 := S.filter (fun x => ∃ h : x ∈ S, f ⟨x, h⟩ = 1)
  let V3 := S.filter (fun x => ∃ h : x ∈ S, f ⟨x, h⟩ = 2)
  have hV1 : V1 ⊆ S := Finset.filter_subset _ S
  have hV2 : V2 ⊆ S := Finset.filter_subset _ S
  have hV3 : V3 ⊆ S := Finset.filter_subset _ S
  have h12 : Disjoint V1 V2 := Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨_, hx1, hf1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hx2, hf2⟩ := Finset.mem_filter.mp h2
    rw [hf1] at hf2; exact absurd hf2 (by decide)
  have h13 : Disjoint V1 V3 := Finset.disjoint_left.mpr fun x h1 h3 => by
    obtain ⟨_, hx1, hf1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hx3, hf3⟩ := Finset.mem_filter.mp h3
    rw [hf1] at hf3; exact absurd hf3 (by decide)
  have h23 : Disjoint V2 V3 := Finset.disjoint_left.mpr fun x h2 h3 => by
    obtain ⟨_, hx2, hf2⟩ := Finset.mem_filter.mp h2
    obtain ⟨_, hx3, hf3⟩ := Finset.mem_filter.mp h3
    rw [hf2] at hf3; exact absurd hf3 (by decide)
  have hgood_sum : (good f).card =
      ∑ p₀ ∈ V1, ((V2 ×ˢ V3).filter (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card := by
    have hbi : good f = V1.biUnion (fun p₀ =>
        ((V2 ×ˢ V3).filter (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).image (fun yz => (p₀, yz))) := by
      ext ⟨x, y, z⟩
      simp only [good, V1, V2, V3, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hxS, hyS, hzS⟩, _, _, _, h0, h1, h2, hT⟩
        exact ⟨x, ⟨hxS, hxS, h0⟩, (y, z), ⟨⟨⟨hyS, hyS, h1⟩, ⟨hzS, hzS, h2⟩⟩, hT⟩, rfl⟩
      · rintro ⟨p₀, ⟨hpS, _, h0⟩, ⟨y', z'⟩, ⟨⟨⟨hyS, _, h1⟩, ⟨hzS, _, h2⟩⟩, hT⟩, heq⟩
        cases heq
        exact ⟨⟨hpS, hyS, hzS⟩, hpS, hyS, hzS, h0, h1, h2, hT⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p₀ _ => Finset.card_image_of_injective _ fun a b h => by
        simpa using h
    · intro p1 _ p2 _ hne
      refine Finset.disjoint_left.mpr fun xyz h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj h2').1.symm
  have hTpos : 0 < T.card := by
    have hR : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hTcard
    exact_mod_cast hR
  have hgood_pos : 0 < (good f).card := by omega
  have hV1ne : V1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hgood_sum
    omega
  have hV1le : V1.card ≤ S.card := Finset.card_le_card hV1
  have hgood_real : (2 * c / 9) * (S.card : ℝ) ^ 3 ≤ ((good f).card : ℝ) := by
    have hfR : (6 : ℝ) * (T.card : ℝ) ≤ 27 * ((good f).card : ℝ) := by exact_mod_cast hf
    nlinarith
  have hsum_real : (2 * c / 9) * (S.card : ℝ) ^ 2 * (V1.card : ℝ) ≤
      ∑ p₀ ∈ V1, (((V2 ×ˢ V3).filter (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card : ℝ) := by
    have hcast : ((good f).card : ℝ) =
        ∑ p₀ ∈ V1, (((V2 ×ˢ V3).filter (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card : ℝ) := by
      exact_mod_cast hgood_sum
    rw [← hcast]
    have hV1S : (V1.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hV1le
    have hmul : (2 * c / 9) * (S.card : ℝ) ^ 2 * (V1.card : ℝ) ≤
        (2 * c / 9) * (S.card : ℝ) ^ 2 * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hV1S (by positivity)
    have hpow : (2 * c / 9) * (S.card : ℝ) ^ 2 * (S.card : ℝ) = (2 * c / 9) * (S.card : ℝ) ^ 3 := by
      ring
    linarith
  have hex_p0 : ∃ p₀ ∈ V1, (2 * c / 9) * (S.card : ℝ) ^ 2 ≤
      (((V2 ×ˢ V3).filter (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ p₀ ∈ V1, (((V2 ×ˢ V3).filter (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card : ℝ) <
        ∑ _p₀ ∈ V1, (2 * c / 9) * (S.card : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hV1ne hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    nlinarith
  obtain ⟨p₀, hp₀, hbound⟩ := hex_p0
  exact ⟨V1, V2, V3, hV1, hV2, hV3, h12, h13, h23, p₀, hp₀, hbound⟩
