import OMAStatements.S_mo_263200

private lemma card_pairs {α : Type} [Fintype α] [DecidableEq α] :
    Fintype.card (OMA.S_mo_263200.Pairs α) = (Fintype.card α).choose 2 := by
  let e : OMA.S_mo_263200.Pairs α ≃ (Finset.univ : Finset α).powersetCard 2 :=
    { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma card_v_eq_one {g : ℕ} (hg : 1 ≤ g) (u : OMA.S_mo_263200.BinaryVector g)
    (hu : u ≠ 0) :
    (Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
      OMA.S_mo_263200.parity (u, v) = 1)).card = 2 ^ (g - 1) ∧
    (Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
      OMA.S_mo_263200.parity (u, v) = 0)).card = 2 ^ (g - 1) := by
  have hex : ∃ i₀ : Fin g, u i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu; funext i; exact hall i
  obtain ⟨i₀, hi₀⟩ := hex
  have hui : u i₀ = 1 := (zmod2_eq_zero_or_one (u i₀)).resolve_left hi₀
  let flip : OMA.S_mo_263200.BinaryVector g → OMA.S_mo_263200.BinaryVector g :=
    fun v => Function.update v i₀ (v i₀ + 1)
  have hflip_inv : Function.Involutive flip := by
    intro v; funext j
    by_cases hj : j = i₀
    · subst hj; simp only [flip, Function.update_self]
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc v j + 1 + 1 = v j + 2 := by ring
        _ = v j + 0 := by rw [h2]
        _ = v j := add_zero _
    · simp [flip, Function.update_of_ne hj]
  have hparity_flip : ∀ v, OMA.S_mo_263200.parity (u, flip v) =
      OMA.S_mo_263200.parity (u, v) + 1 := by
    intro v
    dsimp [OMA.S_mo_263200.parity]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ x ∈ Finset.univ.erase i₀, u x * flip v x =
        ∑ x ∈ Finset.univ.erase i₀, u x * v x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    simp only [flip, Function.update_self, hui, one_mul]
    ring
  let S0 := Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
    OMA.S_mo_263200.parity (u, v) = 0)
  let S1 := Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
    OMA.S_mo_263200.parity (u, v) = 1)
  have hcard_eq : S0.card = S1.card := by
    apply Finset.card_bij (fun v _ => flip v)
    · intro v hv
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hparity_flip, hv, zero_add]
    · intro v₁ _ v₂ _ h
      exact hflip_inv.injective h
    · intro w hw
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨flip w, ?_, hflip_inv w⟩
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hparity_flip, hw]
      decide
  have hpart : S0 ∪ S1 = Finset.univ := by
    ext v
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact zmod2_eq_zero_or_one _
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv1
    rw [hv0] at hv1
    exact zero_ne_one hv1
  have hsum_card : S0.card + S1.card = 2 ^ g := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have h2g : 2 ^ g = 2 * 2 ^ (g - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hg, pow_add, pow_one, mul_comm]
  rw [h2g] at hsum_card
  dsimp only [S0, S1] at hcard_eq hsum_card
  omega

private def pairEmb (g : ℕ) (u : OMA.S_mo_263200.BinaryVector g) :
    OMA.S_mo_263200.BinaryVector g ↪ OMA.S_mo_263200.Characteristic g :=
  ⟨fun v => (u, v), fun _ _ h => (Prod.ext_iff.mp h).2⟩

private lemma pairEmb_apply (g : ℕ) (u v : OMA.S_mo_263200.BinaryVector g) :
    pairEmb g u v = (u, v) := rfl

private lemma card_char_parity {g : ℕ} (hg : 1 ≤ g) :
    Fintype.card {c : OMA.S_mo_263200.Characteristic g // OMA.S_mo_263200.parity c = 0} =
      (2 ^ g + 1).choose 2 ∧
    Fintype.card {c : OMA.S_mo_263200.Characteristic g // OMA.S_mo_263200.parity c = 1} =
      (2 ^ g).choose 2 := by
  let P0 (u : OMA.S_mo_263200.BinaryVector g) :=
    Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
      OMA.S_mo_263200.parity (u, v) = 0)
  let P1 (u : OMA.S_mo_263200.BinaryVector g) :=
    Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
      OMA.S_mo_263200.parity (u, v) = 1)
  have hcard_bv : (Finset.univ : Finset (OMA.S_mo_263200.BinaryVector g)).card = 2 ^ g := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcard_sub : ∀ b : ZMod 2,
      Fintype.card {c : OMA.S_mo_263200.Characteristic g // OMA.S_mo_263200.parity c = b} =
        ∑ u : OMA.S_mo_263200.BinaryVector g,
          (Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
            OMA.S_mo_263200.parity (u, v) = b)).card := by
    intro b
    rw [Fintype.card_subtype]
    have hsplit : (Finset.univ.filter (fun c : OMA.S_mo_263200.Characteristic g =>
        OMA.S_mo_263200.parity c = b)) =
        (Finset.univ : Finset (OMA.S_mo_263200.BinaryVector g)).biUnion (fun u =>
          (Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
            OMA.S_mo_263200.parity (u, v) = b)).map (pairEmb g u)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, pairEmb_apply]
      constructor
      · intro huv
        exact ⟨u, v, huv, rfl⟩
      · rintro ⟨a, c, hac, heq⟩
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        exact hac
    rw [hsplit, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ => Finset.card_map _
    · intro u1 _ u2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨u, v⟩ hm1 hm2
      simp only [Finset.mem_map, Finset.mem_filter, pairEmb_apply] at hm1 hm2
      rcases hm1 with ⟨_, _, h1⟩
      rcases hm2 with ⟨_, _, h2⟩
      exact hne ((Prod.ext_iff.mp h1).1.trans (Prod.ext_iff.mp h2).1.symm)
  have h0u : (Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
      OMA.S_mo_263200.parity (0, v) = 0)).card = 2 ^ g := by
    have heq : Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
        OMA.S_mo_263200.parity (0, v) = 0) = Finset.univ := by
      ext v; simp [OMA.S_mo_263200.parity]
    rw [heq, hcard_bv]
  have h1u : (Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
      OMA.S_mo_263200.parity (0, v) = 1)).card = 0 := by
    have heq : Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
        OMA.S_mo_263200.parity (0, v) = 1) = ∅ := by
      ext v; simp [OMA.S_mo_263200.parity]
    rw [heq, Finset.card_empty]
  have h2g : 2 ^ g = 2 * 2 ^ (g - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hg, pow_add, pow_one, mul_comm]
  have hne0_card : (Finset.univ.erase (0 : OMA.S_mo_263200.BinaryVector g)).card = 2 ^ g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_bv]
  constructor
  · rw [hcard_sub 0, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : OMA.S_mo_263200.BinaryVector g)),
      h0u]
    have hrest : ∑ u ∈ Finset.univ.erase (0 : OMA.S_mo_263200.BinaryVector g),
        (Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
          OMA.S_mo_263200.parity (u, v) = 0)).card = (2 ^ g - 1) * 2 ^ (g - 1) := by
      rw [← hne0_card, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun u hu => ?_
      exact (card_v_eq_one hg u (Finset.ne_of_mem_erase hu)).2
    rw [hrest, Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : (2 ^ g + 1) * 2 ^ g = 2 * ((2 ^ g + 1) * 2 ^ (g - 1)) := by
      rw [h2g]; ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
    calc 2 ^ g + (2 ^ g - 1) * 2 ^ (g - 1)
      _ = 2 * 2 ^ (g - 1) + (2 ^ g - 1) * 2 ^ (g - 1) := by rw [← h2g]
      _ = (2 + (2 ^ g - 1)) * 2 ^ (g - 1) := by ring
      _ = (2 ^ g + 1) * 2 ^ (g - 1) := by
          have h1 : 1 ≤ 2 ^ g := Nat.one_le_pow _ _ (by norm_num)
          rw [show 2 + (2 ^ g - 1) = 2 ^ g + 1 by omega]
  · rw [hcard_sub 1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : OMA.S_mo_263200.BinaryVector g)),
      h1u, zero_add]
    have hrest : ∑ u ∈ Finset.univ.erase (0 : OMA.S_mo_263200.BinaryVector g),
        (Finset.univ.filter (fun v : OMA.S_mo_263200.BinaryVector g =>
          OMA.S_mo_263200.parity (u, v) = 1)).card = (2 ^ g - 1) * 2 ^ (g - 1) := by
      rw [← hne0_card, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun u hu => ?_
      exact (card_v_eq_one hg u (Finset.ne_of_mem_erase hu)).1
    rw [hrest, Nat.choose_two_right]
    have hmul : 2 ^ g * (2 ^ g - 1) = 2 * ((2 ^ g - 1) * 2 ^ (g - 1)) := by
      rw [h2g]; ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]

theorem OMA.solution : type_of% @OMA.S_mo_263200.main := by
  intro g
  cases g with
  | zero =>
    constructor
    · refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [card_pairs]
      simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, pow_zero,
        show (1 + 1).choose 2 = 1 by decide]
      have h0 : Fintype.card {c : OMA.S_mo_263200.Characteristic 0 //
          OMA.S_mo_263200.parity c = 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨(0, 0), by simp [OMA.S_mo_263200.parity]⟩, fun ⟨⟨u, v⟩, _⟩ => ?_⟩
        ext i <;> exact Fin.elim0 i
      exact h0
    · refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [card_pairs]
      simp only [Fintype.card_fun, Fintype.card_fin, pow_zero, show (1 : ℕ).choose 2 = 0 by decide]
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨c, hc⟩ => by simp [OMA.S_mo_263200.parity] at hc⟩
  | succ g' =>
    obtain ⟨h0, h1⟩ := card_char_parity (Nat.succ_pos g')
    constructor
    · refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [card_pairs, Fintype.card_option, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact h0
    · refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [card_pairs, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact h1
