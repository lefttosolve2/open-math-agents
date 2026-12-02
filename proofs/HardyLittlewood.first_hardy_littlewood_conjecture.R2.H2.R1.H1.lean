import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R1.H1`

We construct the strictly monotone half-shift tuple `h : Fin (k + 2) → ℕ`:
1. Form the image finset `s = Finset.univ.image m`, which has cardinality `k + 2` by injectivity
   of `m`, and take its order embedding `g = s.orderEmbOfFin hs_card : Fin (k + 2) ↪o ℕ`.
2. Since every entry of `m` is even (`m 0 = 0` is even and `∀ i ≠ 0, Even (m i)`), every `g i`
   is even, so `h i := g i / 2` satisfies `2 * h i = g i`, `StrictMono h`, and `h 0 = 0`.
3. Because `Finset.univ.image g = s = Finset.univ.image m` and both `g` and `m` are injective,
   `Finset.prod_image` gives `∏ i, Λ (n + 2 * h i) = ∏ i, Λ (n + m i)` for all `n`.
4. For every odd prime `q ≥ 3`, `Nat.Coprime 2 q` makes `2 : ZMod q` a unit, so multiplication
   by `2` is a bijection on `ZMod q`; hence `Set.ncard_image_of_injective` preserves
   `HardyLittlewood.Nat.numResidues q` and surjectivity modulo `q`.
-/

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1.H1 := by
  intro k m hm0 heven hinj
  let s : Finset ℕ := Finset.univ.image m
  have hs_card : s.card = k + 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let g : Fin (k + 2) ↪o ℕ := s.orderEmbOfFin hs_card
  have hrange_g : Set.range g = (s : Set ℕ) := Finset.range_orderEmbOfFin s hs_card
  have hrange_m : Set.range m = (s : Set ℕ) := by
    ext x
    simp [s]
  have hrange_gm : Set.range g = Set.range m := hrange_g.trans hrange_m.symm
  have himg_g : Finset.univ.image g = s := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      have hmem : g i ∈ (s : Set ℕ) := hrange_g ▸ Set.mem_range_self i
      exact Finset.mem_coe.mp hmem
    · intro hx
      have hmem : x ∈ Set.range g := hrange_g.symm ▸ Finset.mem_coe.mpr hx
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ i, hi⟩
  have heven_all : ∀ i : Fin (k + 2), Even (m i) := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hm0]
      exact Even.zero
    · exact heven i hi
  have hge : ∀ i : Fin (k + 2), Even (g i) := by
    intro i
    have hmem : g i ∈ Set.range m := hrange_gm ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hmem
    rw [← hj]
    exact heven_all j
  let h : Fin (k + 2) → ℕ := fun i => g i / 2
  have h2h : ∀ i : Fin (k + 2), 2 * h i = g i := by
    intro i
    obtain ⟨r, hr⟩ := hge i
    dsimp only [h]
    omega
  have hmono : StrictMono h := by
    intro i j hij
    have hlt : g i < g j := g.strictMono hij
    have hi := h2h i
    have hj := h2h j
    omega
  have h0 : h 0 = 0 := by
    have h0mem : (0 : ℕ) ∈ Set.range g := hrange_gm.symm ▸ ⟨0, hm0⟩
    obtain ⟨j, hj⟩ := h0mem
    have hle : g 0 ≤ g j := g.monotone (Fin.zero_le j)
    have hg0 : g 0 = 0 := by omega
    dsimp only [h]
    omega
  refine ⟨h, hmono, h0, ?_, ?_⟩
  · intro n
    have h1 : ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + 2 * h i) =
        ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + g i) :=
      Finset.prod_congr rfl fun i _ => by rw [h2h i]
    rw [h1, ← Finset.prod_image (f := fun x => ArithmeticFunction.vonMangoldt (n + x))
      (g := g) g.injective.injOn, himg_g]
    exact Finset.prod_image hinj.injOn
  · intro q
    have hcop : Nat.Coprime 2 q.1 := by
      refine (q.2.1.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
      have hq3 : 3 ≤ q.1 := q.2.2
      omega
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 q.1).mpr hcop
    have hu2 : (u : ZMod q.1) = (2 : ZMod q.1) := by simpa using hu
    let μ : ZMod q.1 → ZMod q.1 := fun x => (2 : ZMod q.1) * x
    have hμ_left : ∀ x : ZMod q.1, ((u⁻¹ : (ZMod q.1)ˣ) : ZMod q.1) * μ x = x := by
      intro x
      dsimp only [μ]
      rw [← hu2, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hμ_right : ∀ y : ZMod q.1, μ (((u⁻¹ : (ZMod q.1)ˣ) : ZMod q.1) * y) = y := by
      intro y
      dsimp only [μ]
      rw [← hu2, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hμ_inj : Function.Injective μ := by
      intro x y hxy
      rw [← hμ_left x, ← hμ_left y, hxy]
    have hμ_surj : Function.Surjective μ :=
      fun y => ⟨((u⁻¹ : (ZMod q.1)ˣ) : ZMod q.1) * y, hμ_right y⟩
    have hrange_mod : Set.range (fun i => (2 * h i : ZMod q.1)) =
        Set.range (fun i => (m i : ZMod q.1)) := by
      ext z
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : g i ∈ Set.range m := hrange_gm ▸ Set.mem_range_self i
        obtain ⟨j, hj⟩ := hmem
        refine ⟨j, ?_⟩
        rw [hj, ← h2h i, Nat.cast_mul, Nat.cast_ofNat]
      · rintro ⟨j, rfl⟩
        have hmem : m j ∈ Set.range g := hrange_gm.symm ▸ Set.mem_range_self j
        obtain ⟨i, hi⟩ := hmem
        refine ⟨i, ?_⟩
        rw [← hi, ← h2h i, Nat.cast_mul, Nat.cast_ofNat]
    have hrange_img : Set.range (fun i => (2 * h i : ZMod q.1)) =
        μ '' Set.range (fun i => (h i : ZMod q.1)) := by
      ext z
      simp only [Set.mem_range, Set.mem_image, μ]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(h i : ZMod q.1), ⟨i, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    constructor
    · unfold HardyLittlewood.Nat.numResidues
      rw [← Set.ncard_image_of_injective _ hμ_inj, ← hrange_img, hrange_mod]
    · constructor
      · intro hs y
        obtain ⟨x, rfl⟩ := hμ_surj y
        obtain ⟨i, hi⟩ := hs x
        have hmem : μ x ∈ Set.range (fun j => (m j : ZMod q.1)) := by
          rw [← hrange_mod, hrange_img]
          exact ⟨x, ⟨i, hi⟩, rfl⟩
        exact hmem
      · intro hs x
        obtain ⟨j, hj⟩ := hs (μ x)
        have hmem : μ x ∈ μ '' Set.range (fun i => (h i : ZMod q.1)) := by
          rw [← hrange_img, hrange_mod]
          exact ⟨j, hj⟩
        rcases hmem with ⟨y, ⟨i, rfl⟩, hy⟩
        exact ⟨i, hμ_inj hy⟩
