import OMAStatements.S_mo_250387

-- Problem: MathOverflow 250387 — Group of units of a valuation
-- Upstream: statements/mo-250387.lean (declaration OMA.S_mo_250387.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

universe u

namespace MO250387Proof

open OMA.S_mo_250387

lemma neg_one_mem {K : Type u} [Field K] {G : Subgroup Kˣ}
    (ha : ∀ x : Kˣ, x ∈ G ∨ InM G (x : K) ∨ InM G ((x : K)⁻¹)) :
    (-1 : Kˣ) ∈ G := by
  rcases ha (-1 : Kˣ) with h | h | h
  · exact h
  · exfalso
    obtain ⟨u, _, hu⟩ := h 1 G.one_mem
    simp only [Units.val_neg, Units.val_one, mul_one, add_neg_cancel] at hu
    exact u.ne_zero hu
  · exfalso
    obtain ⟨u, _, hu⟩ := h 1 G.one_mem
    simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, mul_one, add_neg_cancel] at hu
    exact u.ne_zero hu

lemma inM_zero {K : Type u} [Field K] (G : Subgroup Kˣ) : InM G (0 : K) := by
  intro g _
  exact ⟨1, G.one_mem, by simp⟩

lemma inM_mul_unit {K : Type u} [Field K] {G : Subgroup Kˣ} {x : K} {u : Kˣ}
    (hx : InM G x) (hu : u ∈ G) : InM G (x * (u : K)) := by
  intro g hg
  obtain ⟨h, hh, hEq⟩ := hx (u * g) (G.mul_mem hu hg)
  exact ⟨h, hh, by simpa [mul_assoc] using hEq⟩

lemma inM_neg {K : Type u} [Field K] {G : Subgroup Kˣ}
    (hneg1 : (-1 : Kˣ) ∈ G) {x : K} (hx : InM G x) : InM G (-x) := by
  simpa using inM_mul_unit hx hneg1

lemma not_mem_of_inM {K : Type u} [Field K] {G : Subgroup Kˣ}
    (hneg1 : (-1 : Kˣ) ∈ G) {u : Kˣ} (hu : InM G (u : K)) : u ∉ G := by
  intro huG
  have hg : (-1 : Kˣ) * u⁻¹ ∈ G := G.mul_mem hneg1 (G.inv_mem huG)
  obtain ⟨h, _, hEq⟩ := hu _ hg
  have h0 : 1 + (u : K) * (((-1 : Kˣ) * u⁻¹ : Kˣ) : K) = 0 := by
    simp [Units.val_mul, mul_comm, mul_assoc]
  rw [h0] at hEq
  exact h.ne_zero hEq

lemma not_inv_inM_of_inM {K : Type u} [Field K] {G : Subgroup Kˣ}
    (hneg1 : (-1 : Kˣ) ∈ G) {u : Kˣ} (hu : InM G (u : K)) : ¬ InM G ((u : K)⁻¹) := by
  intro hinv
  obtain ⟨w, hwG, hwEq⟩ := hu 1 G.one_mem
  have hgw : (-1 : Kˣ) * w ∈ G := G.mul_mem hneg1 hwG
  obtain ⟨h, hhG, hhEq⟩ := hinv _ hgw
  have hcalc : 1 + (u : K)⁻¹ * (((-1 : Kˣ) * w : Kˣ) : K) = -(u : K)⁻¹ := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]
    rw [hwEq]
    simp only [Units.val_one, mul_one]
    have hu0 : (u : K) ≠ 0 := u.ne_zero
    field_simp [hu0]
    ring
  rw [hcalc] at hhEq
  have hu_eq : u = (-1 : Kˣ) * h⁻¹ := by
    apply Units.ext
    have hh0 : (h : K) ≠ 0 := h.ne_zero
    have hu0 : (u : K) ≠ 0 := u.ne_zero
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val]
    rw [hhEq]
    field_simp [hu0]
  have huG : u ∈ G := hu_eq ▸ G.mul_mem hneg1 (G.inv_mem hhG)
  exact not_mem_of_inM hneg1 hu huG

lemma inM_mul_inM {K : Type u} [Field K] {G : Subgroup Kˣ}
    (hneg1 : (-1 : Kˣ) ∈ G)
    (hb : ∀ x y : K, InM G x → InM G y → InM G (x + y))
    {x y : K} (hx : InM G x) (hy : InM G y) : InM G (x * y) := by
  obtain ⟨w, hwG, hwEq⟩ := hy 1 G.one_mem
  have h1 : InM G (x * (w : K)) := inM_mul_unit hx hwG
  have h2 : InM G (-x) := inM_neg hneg1 hx
  have hsum : x * (w : K) + (-x) = x * y := by
    rw [hwEq]
    simp only [Units.val_one, mul_one]
    ring
  rw [← hsum]
  exact hb _ _ h1 h2

end MO250387Proof

theorem OMA.solution : type_of% @OMA.S_mo_250387.main := by
  intro K _ G
  constructor
  · rintro ⟨Γ, _, v, hv⟩
    have hM_iff : ∀ x : K, OMA.S_mo_250387.InM G x ↔ v x < 1 := by
      intro x
      constructor
      · intro hx
        by_contra hnotlt
        have hge : 1 ≤ v x := le_of_not_gt hnotlt
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hx0 : x ≠ 0 := by
            intro h0; rw [h0, map_zero] at heq; exact zero_ne_one heq.symm
          let u : Kˣ := Units.mk0 x hx0
          have huG : u ∈ G := (hv u).mpr heq.symm
          have hneg1 : (-1 : Kˣ) ∈ G := (hv (-1 : Kˣ)).mpr (by simp)
          have hg : (-1 : Kˣ) * u⁻¹ ∈ G := G.mul_mem hneg1 (G.inv_mem huG)
          obtain ⟨h, _, hh⟩ := hx _ hg
          have h0 : 1 + x * (((-1 : Kˣ) * u⁻¹ : Kˣ) : K) = 0 := by
            simp [u, hx0]
          rw [h0] at hh
          exact h.ne_zero hh
        · obtain ⟨h, hhG, hhEq⟩ := hx 1 G.one_mem
          have hv1 : v (1 + x * (1 : Kˣ)) = v x := by
            rw [Units.val_one, mul_one, add_comm]
            exact Valuation.map_add_eq_of_lt_left v (by rw [map_one]; exact hlt)
          have hvh : v (h : K) = 1 := (hv h).mp hhG
          rw [hhEq] at hvh
          rw [hv1] at hvh
          exact hlt.ne' hvh
      · intro hvx g hg
        have hvg : v (g : K) = 1 := (hv g).mp hg
        have hvxg : v (x * (g : K)) < v (1 : K) := by rw [map_mul, hvg, mul_one, map_one]; exact hvx
        have hvsum : v (1 + x * (g : K)) = 1 := by
          rw [Valuation.map_add_eq_of_lt_left v hvxg, map_one]
        have hne : 1 + x * (g : K) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hvsum; exact zero_ne_one hvsum
        exact ⟨Units.mk0 (1 + x * (g : K)) hne, (hv _).mpr hvsum, rfl⟩
    constructor
    · intro x
      rcases lt_trichotomy (v (x : K)) 1 with hlt | heq | hgt
      · exact Or.inr (Or.inl ((hM_iff _).mpr hlt))
      · exact Or.inl ((hv x).mpr heq)
      · right; right
        rw [hM_iff, map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    · intro x y hx hy
      rw [hM_iff] at hx hy ⊢
      exact lt_of_le_of_lt (v.map_add x y) (max_lt hx hy)
  · rintro ⟨ha, hb⟩
    have hneg1 : (-1 : Kˣ) ∈ G := MO250387Proof.neg_one_mem ha
    let S : Set K := {x | OMA.S_mo_250387.InM G x ∨ ∃ u ∈ G, (u : K) = x}
    have hS_zero : (0 : K) ∈ S := Or.inl (MO250387Proof.inM_zero G)
    have hS_one : (1 : K) ∈ S := Or.inr ⟨1, G.one_mem, rfl⟩
    have hS_neg : ∀ {x : K}, x ∈ S → -x ∈ S := by
      rintro x (hxM | ⟨u, huG, rfl⟩)
      · exact Or.inl (MO250387Proof.inM_neg hneg1 hxM)
      · exact Or.inr ⟨(-1 : Kˣ) * u, G.mul_mem hneg1 huG, by simp⟩
    have hS_mul : ∀ {x y : K}, x ∈ S → y ∈ S → x * y ∈ S := by
      rintro x y (hxM | ⟨u, huG, rfl⟩) (hyM | ⟨v, hvG, rfl⟩)
      · exact Or.inl (MO250387Proof.inM_mul_inM hneg1 hb hxM hyM)
      · exact Or.inl (MO250387Proof.inM_mul_unit hxM hvG)
      · exact Or.inl (by rw [mul_comm]; exact MO250387Proof.inM_mul_unit hyM huG)
      · exact Or.inr ⟨u * v, G.mul_mem huG hvG, rfl⟩
    have hS_add : ∀ {x y : K}, x ∈ S → y ∈ S → x + y ∈ S := by
      rintro x y (hxM | ⟨u, huG, rfl⟩) (hyM | ⟨v, hvG, rfl⟩)
      · exact Or.inl (hb x y hxM hyM)
      · obtain ⟨h, hhG, hhEq⟩ := hxM v⁻¹ (G.inv_mem hvG)
        refine Or.inr ⟨v * h, G.mul_mem hvG hhG, ?_⟩
        simp only [Units.val_mul, hhEq, Units.val_inv_eq_inv_val]
        have hv0 : (v : K) ≠ 0 := v.ne_zero
        field_simp [hv0]
        ring
      · obtain ⟨h, hhG, hhEq⟩ := hyM u⁻¹ (G.inv_mem huG)
        refine Or.inr ⟨u * h, G.mul_mem huG hhG, ?_⟩
        simp only [Units.val_mul, hhEq, Units.val_inv_eq_inv_val]
        have hu0 : (u : K) ≠ 0 := u.ne_zero
        field_simp [hu0]
      · by_cases h0 : (u : K) + (v : K) = 0
        · rw [h0]; exact hS_zero
        · let w : Kˣ := Units.mk0 ((u : K) + (v : K)) h0
          rcases ha w with hwG | hwM | hwinv
          · exact Or.inr ⟨w, hwG, rfl⟩
          · exact Or.inl hwM
          · exfalso
            have huM : OMA.S_mo_250387.InM G (((w : K)⁻¹) * (u : K)) :=
              MO250387Proof.inM_mul_unit hwinv huG
            have hvM : OMA.S_mo_250387.InM G (((w : K)⁻¹) * (v : K)) :=
              MO250387Proof.inM_mul_unit hwinv hvG
            have h1M : OMA.S_mo_250387.InM G (1 : K) := by
              have hsum : (w : K)⁻¹ * (u : K) + (w : K)⁻¹ * (v : K) = 1 := by
                rw [← mul_add]
                exact inv_mul_cancel₀ h0
              rw [← hsum]
              exact hb _ _ huM hvM
            exact MO250387Proof.not_mem_of_inM hneg1 (u := 1) h1M G.one_mem
    let A : ValuationSubring K :=
      { carrier := S
        zero_mem' := hS_zero
        one_mem' := hS_one
        add_mem' := hS_add
        mul_mem' := hS_mul
        neg_mem' := hS_neg
        mem_or_inv_mem' := fun x => by
          by_cases hx0 : x = 0
          · left; rw [hx0]; exact hS_zero
          · rcases ha (Units.mk0 x hx0) with hG | hM | hMinv
            · exact Or.inl (Or.inr ⟨Units.mk0 x hx0, hG, rfl⟩)
            · exact Or.inl (Or.inl hM)
            · exact Or.inr (Or.inl hMinv) }
    refine ⟨A.ValueGroup, inferInstance, A.valuation, ?_⟩
    intro x
    have hle1 : ∀ y : K, A.valuation y ≤ 1 ↔ y ∈ A := fun y => A.valuation_le_one_iff y
    have heq1 : A.valuation (x : K) = 1 ↔ (x : K) ∈ A ∧ ((x : K)⁻¹) ∈ A := by
      constructor
      · intro h
        refine ⟨(hle1 (x : K)).mp h.le, (hle1 ((x : K)⁻¹)).mp ?_⟩
        rw [map_inv₀, h, inv_one]
      · rintro ⟨hxA, hxiA⟩
        have h1 : A.valuation (x : K) ≤ 1 := (hle1 _).mpr hxA
        have h2 : A.valuation ((x : K)⁻¹) ≤ 1 := (hle1 _).mpr hxiA
        rw [map_inv₀] at h2
        have hne : A.valuation (x : K) ≠ 0 := by
          rw [Valuation.ne_zero_iff]; exact x.ne_zero
        have h3 : 1 ≤ A.valuation (x : K) := by
          have := mul_le_mul_of_nonneg_left h2 (zero_le' (a := A.valuation (x : K)))
          rwa [mul_inv_cancel₀ hne, mul_one] at this
        exact le_antisymm h1 h3
    rw [heq1]
    constructor
    · intro hxG
      exact ⟨Or.inr ⟨x, hxG, rfl⟩, Or.inr ⟨x⁻¹, G.inv_mem hxG, Units.val_inv_eq_inv_val x⟩⟩
    · rintro ⟨hxM | ⟨u, huG, huEq⟩, hxiM | ⟨v, hvG, hvEq⟩⟩
      · exact (MO250387Proof.not_inv_inM_of_inM hneg1 hxM hxiM).elim
      · have hxv : x = v⁻¹ := Units.ext (by simp [hvEq])
        have hxG : x ∈ G := hxv ▸ G.inv_mem hvG
        exact (MO250387Proof.not_mem_of_inM hneg1 hxM hxG).elim
      · have hxu : x = u := Units.ext huEq.symm
        exact hxu ▸ huG
      · have hxu : x = u := Units.ext huEq.symm
        exact hxu ▸ huG
