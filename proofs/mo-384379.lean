import OMAStatements.S_mo_384379

/-!
# Brauer's lemma: `(g n)^|N|` is conjugate to `g^|N|`

Put `h = g n` and let `σ` be the permutation `u ↦ h u g⁻¹` of the finite set `N`. Then
`σ^j u = h^j u g^(-j)`, so `u` is a fixed point of `σ^j` exactly when `u⁻¹ h^j u = g^j`.

Let `ℓ ≥ 1` be least such that `σ^ℓ` has a fixed point `u₀`. The fixed points of `σ^ℓ` form the
left coset `u₀ C`, where `C` is the centralizer of `g^ℓ` in `N`, so their number divides `|N|`.
They are permuted by `σ`, and by minimality of `ℓ` every orbit has exactly `ℓ` elements, so `ℓ`
divides their number. Hence `ℓ` divides `|N|`, `σ^|N|` fixes `u₀`, and `u₀⁻¹ h^|N| u₀ = g^|N|`.
-/

namespace MO384379

/-- Orbit counting: if no `σ^j` with `0 < j < ℓ` has a fixed point, then `ℓ` divides the size of
every `σ`-invariant finite set of fixed points of `σ^ℓ`. -/
theorem orbit_dvd {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hfree : ∀ j, 0 < j → j < ℓ → ∀ x, (σ ^ j) x ≠ x) :
    ∀ (m : ℕ) (S : Finset α), S.card = m → (∀ x ∈ S, σ x ∈ S) →
      (∀ x ∈ S, (σ ^ ℓ) x = x) → ℓ ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hcard hinv hfix
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, Finset.card_empty] at hcard
      rw [← hcard]
      exact dvd_zero ℓ
    · have hpow : ∀ j, (σ ^ j) x ∈ S := by
        intro j
        induction j with
        | zero => simpa using hx
        | succ j ihj =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hinv _ ihj
      have hinj : Set.InjOn (fun j => (σ ^ j) x) (Finset.range ℓ : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        have hij2 : (σ ^ i) x = (σ ^ j) x := hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · apply hfree (j - i) (by omega) (by omega) ((σ ^ i) x)
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h.le]
          exact hij2.symm
        · apply hfree (i - j) (by omega) (by omega) ((σ ^ j) x)
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h.le]
          exact hij2
      have hOcard : ((Finset.range ℓ).image (fun j => (σ ^ j) x)).card = ℓ := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have hOS : (Finset.range ℓ).image (fun j => (σ ^ j) x) ⊆ S := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨j, _, rfl⟩ := hy
        exact hpow j
      have hle : ℓ ≤ m := by
        rw [← hcard, ← hOcard]
        exact Finset.card_le_card hOS
      have hS2 : (S \ (Finset.range ℓ).image (fun j => (σ ^ j) x)).card = m - ℓ := by
        rw [Finset.card_sdiff_of_subset hOS, hcard, hOcard]
      have hinv2 : ∀ y ∈ S \ (Finset.range ℓ).image (fun j => (σ ^ j) x),
          σ y ∈ S \ (Finset.range ℓ).image (fun j => (σ ^ j) x) := by
        intro y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hinv y hy.1, fun hmem => hy.2 ?_⟩
        rw [Finset.mem_image] at hmem ⊢
        obtain ⟨j, hj, hjy⟩ := hmem
        rw [Finset.mem_range] at hj
        have hjy2 : (σ ^ j) x = σ y := hjy
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · refine ⟨ℓ - 1, Finset.mem_range.mpr (by omega), ?_⟩
          show (σ ^ (ℓ - 1)) x = y
          apply σ.injective
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hℓ, hfix x hx]
          rw [h0] at hjy2
          simpa using hjy2
        · refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
          show (σ ^ (j - 1)) x = y
          apply σ.injective
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel h0]
          exact hjy2
      have hfix2 : ∀ y ∈ S \ (Finset.range ℓ).image (fun j => (σ ^ j) x), (σ ^ ℓ) y = y :=
        fun y hy => hfix y (Finset.mem_sdiff.mp hy).1
      have h3 := ih (m - ℓ) (by omega) _ hS2 hinv2 hfix2
      have h4 : m = (m - ℓ) + ℓ := by omega
      rw [h4]
      exact Dvd.dvd.add h3 (dvd_refl ℓ)

end MO384379

theorem OMA.solution : type_of% @OMA.S_mo_384379.main := by
  intro G _ N _ _ g n hn
  classical
  have : Fintype N := Fintype.ofFinite N
  have hmem : ∀ u : N, g * n * u * g⁻¹ ∈ N := by
    intro u
    have h := (inferInstance : N.Normal).conj_mem (n * u) (N.mul_mem hn u.2) g
    simpa [mul_assoc] using h
  have hmem2 : ∀ u : N, (g * n)⁻¹ * u * g ∈ N := by
    intro u
    have h := (inferInstance : N.Normal).conj_mem (u : G) u.2 g⁻¹
    have h2 := N.mul_mem (N.inv_mem hn) h
    simpa [mul_assoc] using h2
  let σ : Equiv.Perm N :=
    { toFun := fun u => ⟨g * n * u * g⁻¹, hmem u⟩
      invFun := fun u => ⟨(g * n)⁻¹ * u * g, hmem2 u⟩
      left_inv := fun u => by ext; simp [mul_assoc]
      right_inv := fun u => by ext; simp [mul_assoc] }
  have hσ : ∀ (j : ℕ) (u : N), (((σ ^ j) u : N) : G) = (g * n) ^ j * u * (g ^ j)⁻¹ := by
    intro j
    induction j with
    | zero => intro u; simp
    | succ j ih =>
      intro u
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      show (g * n) ^ j * (g * n * u * g⁻¹) * (g ^ j)⁻¹ = (g * n) ^ (j + 1) * u * (g ^ (j + 1))⁻¹
      rw [pow_succ (g * n), pow_succ g, mul_inv_rev]
      simp only [mul_assoc]
  have hex : ∃ j, 0 < j ∧ ∃ u : N, (σ ^ j) u = u :=
    ⟨orderOf σ, orderOf_pos σ, 1, by rw [pow_orderOf_eq_one]; rfl⟩
  obtain ⟨hℓpos, u₀, hu₀⟩ := Nat.find_spec hex
  have hfree : ∀ j, 0 < j → j < Nat.find hex → ∀ u : N, (σ ^ j) u ≠ u := by
    intro j hj hjl u hu
    exact Nat.find_min hex hjl ⟨hj, u, hu⟩
  have hfixed : ∀ u : N, (σ ^ Nat.find hex) u = u ↔
      (g * n) ^ Nat.find hex * u = u * g ^ Nat.find hex := by
    intro u
    rw [Subtype.ext_iff, hσ, mul_inv_eq_iff_eq_mul]
  have hu₀2 := (hfixed u₀).mp hu₀
  have hSinv : ∀ u ∈ Finset.univ.filter (fun u : N => (σ ^ Nat.find hex) u = u),
      σ u ∈ Finset.univ.filter (fun u : N => (σ ^ Nat.find hex) u = u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hu]
  have hSfix : ∀ u ∈ Finset.univ.filter (fun u : N => (σ ^ Nat.find hex) u = u),
      (σ ^ Nat.find hex) u = u := by
    intro u hu
    simpa using hu
  have h1 := MO384379.orbit_dvd σ (Nat.find hex) hℓpos hfree _ _ rfl hSinv hSfix
  -- the fixed points of `σ ^ ℓ` form a left coset of the centralizer of `g ^ ℓ` in `N`
  let C : Subgroup N :=
    { carrier := {c : N | Commute (c : G) (g ^ Nat.find hex)}
      mul_mem' := fun {a b} ha hb => by
        show Commute ((a * b : N) : G) (g ^ Nat.find hex)
        rw [Subgroup.coe_mul]
        exact Commute.mul_left ha hb
      one_mem' := by
        show Commute ((1 : N) : G) (g ^ Nat.find hex)
        rw [Subgroup.coe_one]
        exact Commute.one_left _
      inv_mem' := fun {a} ha => by
        show Commute ((a⁻¹ : N) : G) (g ^ Nat.find hex)
        rw [Subgroup.coe_inv]
        exact Commute.inv_left ha }
  let e : C ≃ {u : N // u ∈ Finset.univ.filter (fun u : N => (σ ^ Nat.find hex) u = u)} :=
    { toFun := fun c => ⟨u₀ * c, by
        have hc : (c : N) ∈ C := c.2
        have hc2 : ((c : N) : G) * g ^ Nat.find hex = g ^ Nat.find hex * ((c : N) : G) := hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfixed, Subgroup.coe_mul, ← mul_assoc, hu₀2, mul_assoc, ← hc2, mul_assoc]⟩
      invFun := fun u => ⟨u₀⁻¹ * u, by
        have hu := u.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hu2 := (hfixed u.1).mp hu
        show ((u₀⁻¹ * u.1 : N) : G) * g ^ Nat.find hex = g ^ Nat.find hex * ((u₀⁻¹ * u.1 : N) : G)
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        have h5 : ((u₀ : N) : G)⁻¹ * (g * n) ^ Nat.find hex = g ^ Nat.find hex * ((u₀ : N) : G)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hu₀2, mul_assoc, mul_inv_cancel, mul_one]
        rw [mul_assoc, ← hu2, ← mul_assoc, h5, mul_assoc]⟩
      left_inv := fun c => by
        apply Subtype.ext
        simp
      right_inv := fun u => by
        apply Subtype.ext
        simp }
  have h2 : (Finset.univ.filter (fun u : N => (σ ^ Nat.find hex) u = u)).card = Nat.card C := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e.symm
  have h3 : Nat.card C ∣ Nat.card N := Subgroup.card_subgroup_dvd_card C
  rw [h2] at h1
  obtain ⟨q, hq⟩ := h1.trans h3
  have hpowfix : ∀ q : ℕ, ((σ ^ Nat.find hex) ^ q) u₀ = u₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [pow_succ, Equiv.Perm.mul_apply, hu₀, ih]
  have hk : (σ ^ Nat.card N) u₀ = u₀ := by
    rw [hq, pow_mul]
    exact hpowfix q
  have hk2 := hσ (Nat.card N) u₀
  rw [hk] at hk2
  rw [isConj_iff]
  refine ⟨((u₀ : N) : G)⁻¹, ?_⟩
  rw [inv_inv, mul_assoc]
  have h6 : (g * n) ^ Nat.card N * (u₀ : G) = (u₀ : G) * g ^ Nat.card N :=
    mul_inv_eq_iff_eq_mul.mp hk2.symm
  rw [h6, ← mul_assoc, inv_mul_cancel, one_mul]
