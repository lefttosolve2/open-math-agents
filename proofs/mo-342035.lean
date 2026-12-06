import OMAStatements.S_mo_342035

theorem OMA.solution : type_of% @OMA.S_mo_342035.main := by
  intro G _ _ H _ _
  classical
  have : Fintype G := Fintype.ofFinite G
  let P : Finset G → Prop := fun S => 2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G))
  let valid : Finset (Finset G) := Finset.univ.filter P
  have hne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change 2 ^ (∅ : Finset G).card ≤ Nat.card (Subgroup.closure ((∅ : Finset G) : Set G))
    simp
  obtain ⟨S, hS_mem, hS_max⟩ :=
    Finset.exists_max_image valid (fun S => Nat.card (Subgroup.closure (S : Set G))) hne
  have hS_P : 2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)) :=
    (Finset.mem_filter.mp hS_mem).2
  have hS_top : Subgroup.closure (S : Set G) = ⊤ := by
    by_contra hne_top
    have hex : ∃ g : G, g ∉ Subgroup.closure (S : Set G) := by
      by_contra hall
      push Not at hall
      apply hne_top
      ext x
      simp [hall x]
    obtain ⟨g, hg⟩ := hex
    let K := Subgroup.closure (S : Set G)
    let S' := insert g S
    let K' := Subgroup.closure (S' : Set G)
    have hgS : g ∉ S := fun h => hg (Subgroup.subset_closure h)
    have hKK' : K ≤ K' := Subgroup.closure_mono (by simp [S'])
    have hgK' : g ∈ K' := Subgroup.subset_closure (by simp [S'])
    have hcard_lt : Nat.card K < Nat.card K' := by
      let f : K → K' := fun x => ⟨x.1, hKK' x.2⟩
      have hf_inj : Function.Injective f :=
        fun _ _ hxy => Subtype.ext (congrArg (Subtype.val : K' → G) hxy)
      have hf_nsurj : ¬ Function.Surjective f := by
        intro hsurj
        obtain ⟨⟨x, hx⟩, hx'⟩ := hsurj ⟨g, hgK'⟩
        have hxeq : x = g := congrArg Subtype.val hx'
        exact hg (hxeq ▸ hx)
      have : Fintype K := Fintype.ofFinite K
      have : Fintype K' := Fintype.ofFinite K'
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_not_surjective f hf_inj hf_nsurj
    have hdvd : Nat.card K ∣ Nat.card K' := by
      let L : Subgroup K' := K.subgroupOf K'
      have hL_dvd : Nat.card L ∣ Nat.card K' := Subgroup.card_subgroup_dvd_card L
      have heq : Nat.card L = Nat.card K := by
        refine Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hKK' x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rwa [heq] at hL_dvd
    have h2K : 2 * Nat.card K ≤ Nat.card K' := by
      rcases hdvd with ⟨m, hm⟩
      have hKpos : 0 < Nat.card K := Nat.card_pos
      have hm2 : 2 ≤ m := by nlinarith
      nlinarith
    have hS'_P : P S' := by
      change 2 ^ S'.card ≤ Nat.card K'
      rw [Finset.card_insert_of_notMem hgS, pow_succ']
      exact (Nat.mul_le_mul_left 2 hS_P).trans h2K
    have hS'_mem : S' ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_P⟩
    have hle := hS_max S' hS'_mem
    exact not_lt.mpr hle hcard_lt
  refine ⟨S, ?_, ?_⟩
  · have hpow : 2 ^ S.card ≤ Nat.card G := by
      simpa [hS_top] using hS_P
    exact Nat.le_log_of_pow_le (by norm_num) hpow
  · intro f
    constructor
    · intro hf
      refine ⟨?_, fun x s _ => hf x s⟩
      have h := hf 1 1
      rw [mul_one] at h
      have h' : f 1 * 1 = f 1 * f 1 := by rw [mul_one, ← h]
      exact (mul_left_cancel h').symm
    · rintro ⟨h1, hS⟩
      have hsubm : Submonoid.closure (S : Set G) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        have hy : y ∈ Subgroup.closure (S : Set G) := by simp [hS_top]
        refine Subgroup.closure_induction (p := fun x _ => x ∈ Submonoid.closure (S : Set G))
          (fun x hx => Submonoid.subset_closure hx)
          (Submonoid.one_mem _)
          (fun _ _ _ _ hx hy => Submonoid.mul_mem _ hx hy)
          (fun x _ hx => ?_) hy
        have hord : IsOfFinOrder x := isOfFinOrder_of_finite x
        have hpos : 0 < orderOf x := hord.orderOf_pos
        have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
          apply inv_eq_of_mul_eq_one_right
          calc x * x ^ (orderOf x - 1) = x ^ (orderOf x - 1 + 1) := by rw [pow_succ']
            _ = x ^ orderOf x := by rw [Nat.sub_add_cancel hpos]
            _ = 1 := pow_orderOf_eq_one x
        rw [hinv]
        exact Submonoid.pow_mem _ hx _
      have hmul : ∀ y ∈ Submonoid.closure (S : Set G), ∀ x, f (x * y) = f x * f y := by
        intro y hy
        refine Submonoid.closure_induction
          (motive := fun y _ => ∀ x, f (x * y) = f x * f y)
          (mem := fun s hs x => hS x s hs)
          (one := fun x => by simp [h1])
          (mul := fun y₁ y₂ _ _ ih₁ ih₂ x => by
            calc f (x * (y₁ * y₂)) = f (x * y₁ * y₂) := by rw [mul_assoc]
              _ = f (x * y₁) * f y₂ := ih₂ (x * y₁)
              _ = f x * f y₁ * f y₂ := by rw [ih₁ x]
              _ = f x * (f y₁ * f y₂) := by rw [mul_assoc]
              _ = f x * f (y₁ * y₂) := by rw [← ih₂ y₁]) hy
      intro x y
      exact hmul y (by simp [hsubm]) x
