import OMAStatements.S_mo_429910

open OMA.S_mo_429910

private def pairForm : Form 1 0 :=
  .all (.unique (.conj (.imp (.eqv 0 1) .bot) (.rel 0 1 0)))

private def almostPairForm : Form 1 0 :=
  .unique (.conj
    (.all (.imp (.rel 0 1 0) (.eqv 0 1)))
    (.all (.imp (.imp (.eqv 0 1) .bot)
      (.unique (.conj (.imp (.eqv 0 1) .bot) (.rel 0 1 0))))))

private def divTwoSetoid (n : ℕ) : Setoid (Fin n) where
  r i j := i.val / 2 = j.val / 2
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h1 h2 => h1.trans h2
  }

private lemma nonempty_species_pair_even (k : ℕ) : Nonempty (Species (Fin (2 * k)) pairForm) := by
  refine ⟨Quotient.mk _ ⟨fun _ => divTwoSetoid (2 * k), ?_⟩⟩
  intro x
  let y : Fin (2 * k) := ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by split_ifs <;> omega⟩
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro h
    change y = x at h
    have := congrArg Fin.val h
    dsimp only [y] at this
    split_ifs at this <;> omega
  · change x.val / 2 = y.val / 2
    dsimp only [y]
    split_ifs <;> omega
  · rintro w ⟨hw_ne, hw_r⟩
    change x.val / 2 = w.val / 2 at hw_r
    ext
    dsimp only [y]
    have hne : w.val ≠ x.val := fun h => hw_ne (Fin.ext h)
    split_ifs <;> omega

private lemma nonempty_species_almostPair_odd (k : ℕ) :
    Nonempty (Species (Fin (2 * k + 1)) almostPairForm) := by
  refine ⟨Quotient.mk _ ⟨fun _ => divTwoSetoid (2 * k + 1), ?_⟩⟩
  let z : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    change z.val / 2 = y.val / 2 at hy
    change y = z
    ext
    dsimp only [z] at hy ⊢
    omega
  · intro x hxz
    change x ≠ z at hxz
    have hxz_val : x.val ≠ 2 * k := fun h => hxz (Fin.ext h)
    let y : Fin (2 * k + 1) :=
      ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by split_ifs <;> omega⟩
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · intro h
      change y = x at h
      have := congrArg Fin.val h
      dsimp only [y] at this
      split_ifs at this <;> omega
    · change x.val / 2 = y.val / 2
      dsimp only [y]
      split_ifs <;> omega
    · rintro w ⟨hw_ne, hw_r⟩
      change x.val / 2 = w.val / 2 at hw_r
      ext
      dsimp only [y]
      have hne : w.val ≠ x.val := fun h => hw_ne (Fin.ext h)
      split_ifs <;> omega
  · rintro w ⟨hw_sing, _⟩
    by_contra hwz
    have hw_lt : w.val < 2 * k := by
      have : w.val ≠ 2 * k := fun h => hwz (Fin.ext h)
      omega
    let y : Fin (2 * k + 1) :=
      ⟨if w.val % 2 = 0 then w.val + 1 else w.val - 1, by split_ifs <;> omega⟩
    have hy_r : (divTwoSetoid (2 * k + 1)).r w y := by
      change w.val / 2 = y.val / 2
      dsimp only [y]
      split_ifs <;> omega
    have hy_eq : y = w := hw_sing y hy_r
    have := congrArg Fin.val hy_eq
    dsimp only [y] at this
    split_ifs at this <;> omega

private lemma card_even_of_fpf_involution {α : Type*} [LinearOrder α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hne : ∀ x ∈ s, f x ≠ x)
    (hinv : ∀ x ∈ s, f (f x) = x) :
    Even s.card := by
  let A := s.filter (fun x => x < f x)
  let B := s.filter (fun x => f x < x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter] at hxA hxB
    exact lt_asymm hxA.2 hxB.2
  have hunion : A ∪ B = s := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_or_gt_of_ne (hne x hx).symm with hlt | hgt
      · left; exact ⟨hx, hlt⟩
      · right; exact ⟨hx, hgt⟩
  have hcard : A.card = B.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, by rw [hinv x hx.1]; exact hx.2⟩
    · intro x₁ hx₁ x₂ hx₂ hfeq
      simp only [A, Finset.mem_filter] at hx₁ hx₂
      calc x₁ = f (f x₁) := (hinv x₁ hx₁.1).symm
        _ = f (f x₂) := by rw [hfeq]
        _ = x₂ := hinv x₂ hx₂.1
    · intro y hy
      simp only [A, B, Finset.mem_filter] at hy ⊢
      exact ⟨f y, ⟨hmem y hy.1, by rw [hinv y hy.1]; exact hy.2⟩, hinv y hy.1⟩
  refine ⟨A.card, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard]

private lemma isEmpty_species_pair_odd (k : ℕ) : IsEmpty (Species (Fin (2 * k + 1)) pairForm) := by
  refine ⟨fun q => ?_⟩
  obtain ⟨⟨R, hR⟩, _⟩ := Quotient.exists_rep q
  have hex : ∀ x : Fin (2 * k + 1), ∃! y, y ≠ x ∧ (R 0).r x y := fun x => hR x
  let f : Fin (2 * k + 1) → Fin (2 * k + 1) := fun x => (hex x).choose
  have hf_spec : ∀ x, f x ≠ x ∧ (R 0).r x (f x) := fun x => (hex x).choose_spec.1
  have hf_inv : ∀ x, f (f x) = x := by
    intro x
    have huniq := (hex (f x)).choose_spec.2 x ⟨(hf_spec x).1.symm, (R 0).symm (hf_spec x).2⟩
    exact huniq.symm
  have heven := card_even_of_fpf_involution (Finset.univ : Finset (Fin (2 * k + 1))) f
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => (hf_spec x).1)
    (fun x _ => hf_inv x)
  rw [Finset.card_univ, Fintype.card_fin] at heven
  obtain ⟨m, hm⟩ := heven
  omega

private lemma isEmpty_species_almostPair_even (k : ℕ) :
    IsEmpty (Species (Fin (2 * k)) almostPairForm) := by
  refine ⟨fun q => ?_⟩
  obtain ⟨⟨R, hR⟩, _⟩ := Quotient.exists_rep q
  have hR' : ∃! z : Fin (2 * k),
      (∀ y, (R 0).r z y → y = z) ∧
      (∀ x, x ≠ z → ∃! y, y ≠ x ∧ (R 0).r x y) := hR
  obtain ⟨z, ⟨hz_sing, hz_pair⟩, _⟩ := hR'
  classical
  let f : Fin (2 * k) → Fin (2 * k) := fun x =>
    if h : x ≠ z then (hz_pair x h).choose else z
  have hf_mem : ∀ x ∈ (Finset.univ : Finset (Fin (2 * k))).erase z,
      f x ∈ (Finset.univ : Finset (Fin (2 * k))).erase z := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    refine ⟨?_, Finset.mem_univ _⟩
    dsimp only [f]
    rw [dif_pos hx.1]
    intro hfz
    have hr : (R 0).r x z := by
      rw [← hfz]
      exact (hz_pair x hx.1).choose_spec.1.2
    exact hx.1 (hz_sing x ((R 0).symm hr))
  have hf_ne : ∀ x ∈ (Finset.univ : Finset (Fin (2 * k))).erase z, f x ≠ x := by
    intro x hx
    rw [Finset.mem_erase] at hx
    dsimp only [f]
    rw [dif_pos hx.1]
    exact (hz_pair x hx.1).choose_spec.1.1
  have hf_inv : ∀ x ∈ (Finset.univ : Finset (Fin (2 * k))).erase z, f (f x) = x := by
    intro x hx
    have hfx_mem := hf_mem x hx
    rw [Finset.mem_erase] at hx hfx_mem
    dsimp only [f]
    rw [dif_pos hx.1]
    have hfx_ne : (hz_pair x hx.1).choose ≠ z := by
      have h1 := hfx_mem.1
      dsimp only [f] at h1
      rwa [dif_pos hx.1] at h1
    rw [dif_pos hfx_ne]
    have hspec := (hz_pair x hx.1).choose_spec.1
    exact ((hz_pair _ hfx_ne).choose_spec.2 x ⟨hspec.1.symm, (R 0).symm hspec.2⟩).symm
  have heven := card_even_of_fpf_involution ((Finset.univ : Finset (Fin (2 * k))).erase z) f
    hf_mem hf_ne hf_inv
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin] at heven
  have hpos : 0 < 2 * k := Nat.pos_of_ne_zero (by
    intro h0
    exact (Fin.elim0 (h0 ▸ z)))
  obtain ⟨m, hm⟩ := heven
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429910.main) := by
  intro hmain
  obtain ⟨X, _, hrefl⟩ := hmain Filter.cofinite Filter.cofinite_neBot le_rfl
  have hnot1 : ¬ leTypes (Species X pairForm) (Species X almostPairForm) := by
    intro hle
    have hmem := (hrefl pairForm almostPairForm).mp hle
    rw [Filter.mem_cofinite] at hmem
    have hsub : Set.range (fun k : ℕ => 2 * k) ⊆
        {n : ℕ | leTypes (Species (Fin n) pairForm) (Species (Fin n) almostPairForm)}ᶜ := by
      rintro _ ⟨k, rfl⟩ ⟨emb⟩
      obtain ⟨a⟩ := nonempty_species_pair_even k
      exact (isEmpty_species_almostPair_even k).false (emb a)
    have hinf : (Set.range (fun k : ℕ => 2 * k)).Infinite :=
      Set.infinite_range_of_injective (fun a b hab => by omega)
    exact hinf (hmem.subset hsub)
  have hnot2 : ¬ leTypes (Species X almostPairForm) (Species X pairForm) := by
    intro hle
    have hmem := (hrefl almostPairForm pairForm).mp hle
    rw [Filter.mem_cofinite] at hmem
    have hsub : Set.range (fun k : ℕ => 2 * k + 1) ⊆
        {n : ℕ | leTypes (Species (Fin n) almostPairForm) (Species (Fin n) pairForm)}ᶜ := by
      rintro _ ⟨k, rfl⟩ ⟨emb⟩
      obtain ⟨a⟩ := nonempty_species_almostPair_odd k
      exact (isEmpty_species_pair_odd k).false (emb a)
    have hinf : (Set.range (fun k : ℕ => 2 * k + 1)).Infinite :=
      Set.infinite_range_of_injective (fun a b hab => by omega)
    exact hinf (hmem.subset hsub)
  rcases le_total (Cardinal.mk (Species X pairForm)) (Cardinal.mk (Species X almostPairForm)) with h1 | h2
  · exact hnot1 h1
  · exact hnot2 h2
