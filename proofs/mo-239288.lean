import OMAStatements.S_mo_239288

open OMA.S_mo_239288

namespace OMA.P_mo_239288

/-! ### Section 1: Defining Relations & Basic Identities in `G ∧ G` -/

private lemma mk_rel_eq_one {G : Type} [Group G] {r : FreeGroup (G × G)} (hr : r ∈ extSquareRels G) :
    PresentedGroup.mk (rels := extSquareRels G) r = 1 :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

private lemma wedge_mul_left {G : Type} [Group G] (g₁ g₂ h : G) :
    wedge (g₁ * g₂) h = wedge (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * wedge g₁ h := by
  have hr : FreeGroup.of (g₁ * g₂, h) *
      (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹ ∈
      extSquareRels G := Or.inl ⟨g₁, g₂, h, rfl⟩
  have h1 := mk_rel_eq_one hr
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

private lemma wedge_mul_right {G : Type} [Group G] (g h₁ h₂ : G) :
    wedge g (h₁ * h₂) = wedge g h₁ * wedge (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹) := by
  have hr : FreeGroup.of (g, h₁ * h₂) *
      (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹ ∈
      extSquareRels G := Or.inr (Or.inl ⟨g, h₁, h₂, rfl⟩)
  have h1 := mk_rel_eq_one hr
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

private lemma wedge_self {G : Type} [Group G] (g : G) :
    wedge g g = 1 := by
  have hr : FreeGroup.of (g, g) ∈ extSquareRels G := Or.inr (Or.inr ⟨g, rfl⟩)
  exact mk_rel_eq_one hr

private lemma kappa_wedge {G : Type} [Group G] (g h : G) :
    kappa G (wedge g h) = g * h * g⁻¹ * h⁻¹ := by
  simp [kappa, wedge]

private lemma wedge_one_left {G : Type} [Group G] (h : G) :
    wedge (1 : G) h = 1 := by
  have h1 := wedge_mul_left (1 : G) 1 h
  simp only [mul_one, one_mul, inv_one] at h1
  exact (mul_left_cancel (a := wedge (1 : G) h) (by rw [mul_one]; exact h1)).symm

private lemma wedge_one_right {G : Type} [Group G] (g : G) :
    wedge g (1 : G) = 1 := by
  have h1 := wedge_mul_right g (1 : G) 1
  simp only [mul_one, one_mul, inv_one] at h1
  exact (mul_left_cancel (a := wedge g (1 : G)) (by rw [mul_one]; exact h1)).symm

/-! ### Section 2: Part 1 — Lower Bound via Commutator Order -/

private theorem comm_orderOf_dvd :
    ∀ (G : Type) [Group G] (g h : G),
      orderOf (g * h * g⁻¹ * h⁻¹) ∣ orderOf (wedge g h) := by
  intro G _ g h
  rw [← kappa_wedge g h]
  exact orderOf_map_dvd (kappa G) (wedge g h)

/-! ### Section 3: Part 2 — Centrality of `ker κ` and Exponent Upper Bound -/

private lemma wedge_crossed_conj {G : Type} [Group G] (a c g h : G) :
    wedge (a * c * a⁻¹ * c⁻¹ * g * (a * c * a⁻¹ * c⁻¹)⁻¹)
          (a * c * a⁻¹ * c⁻¹ * h * (a * c * a⁻¹ * c⁻¹)⁻¹) * wedge a c =
      wedge a c * wedge g h := by
  let b : G := (c * a)⁻¹ * g * (c * a)
  let d : G := (c * a)⁻¹ * h * (c * a)
  have hway1 : wedge (a * b) (c * d) =
      (wedge (a * b * a⁻¹) (a * c * a⁻¹) *
        wedge ((a * c) * b * (a * c)⁻¹) ((a * c) * d * (a * c)⁻¹)) *
      (wedge a c * wedge (c * a * c⁻¹) (c * d * c⁻¹)) := by
    rw [wedge_mul_left a b (c * d), wedge_mul_right a c d]
    have hconj : a * (c * d) * a⁻¹ = (a * c * a⁻¹) * (a * d * a⁻¹) := by
      simp [mul_assoc]
    rw [hconj, wedge_mul_right (a * b * a⁻¹) (a * c * a⁻¹) (a * d * a⁻¹)]
    have h1 : (a * c * a⁻¹) * (a * b * a⁻¹) * (a * c * a⁻¹)⁻¹ = (a * c) * b * (a * c)⁻¹ := by
      simp [mul_assoc]
    have h2 : (a * c * a⁻¹) * (a * d * a⁻¹) * (a * c * a⁻¹)⁻¹ = (a * c) * d * (a * c)⁻¹ := by
      simp [mul_assoc]
    rw [h1, h2]
  have hway2 : wedge (a * b) (c * d) =
      (wedge (a * b * a⁻¹) (a * c * a⁻¹) * wedge a c) *
      (wedge ((c * a) * b * (c * a)⁻¹) ((c * a) * d * (c * a)⁻¹) *
        wedge (c * a * c⁻¹) (c * d * c⁻¹)) := by
    rw [wedge_mul_right (a * b) c d, wedge_mul_left a b c]
    have hconj : c * (a * b) * c⁻¹ = (c * a * c⁻¹) * (c * b * c⁻¹) := by
      simp [mul_assoc]
    rw [hconj, wedge_mul_left (c * a * c⁻¹) (c * b * c⁻¹) (c * d * c⁻¹)]
    have h1 : (c * a * c⁻¹) * (c * b * c⁻¹) * (c * a * c⁻¹)⁻¹ = (c * a) * b * (c * a)⁻¹ := by
      simp [mul_assoc]
    have h2 : (c * a * c⁻¹) * (c * d * c⁻¹) * (c * a * c⁻¹)⁻¹ = (c * a) * d * (c * a)⁻¹ := by
      simp [mul_assoc]
    rw [h1, h2]
  have heq : wedge (a * b * a⁻¹) (a * c * a⁻¹) *
      (wedge ((a * c) * b * (a * c)⁻¹) ((a * c) * d * (a * c)⁻¹) * wedge a c) *
      wedge (c * a * c⁻¹) (c * d * c⁻¹) =
      wedge (a * b * a⁻¹) (a * c * a⁻¹) *
      (wedge a c * wedge ((c * a) * b * (c * a)⁻¹) ((c * a) * d * (c * a)⁻¹)) *
      wedge (c * a * c⁻¹) (c * d * c⁻¹) := by
    calc _ = (wedge (a * b * a⁻¹) (a * c * a⁻¹) *
              wedge ((a * c) * b * (a * c)⁻¹) ((a * c) * d * (a * c)⁻¹)) *
            (wedge a c * wedge (c * a * c⁻¹) (c * d * c⁻¹)) := by simp only [mul_assoc]
      _ = wedge (a * b) (c * d) := hway1.symm
      _ = (wedge (a * b * a⁻¹) (a * c * a⁻¹) * wedge a c) *
            (wedge ((c * a) * b * (c * a)⁻¹) ((c * a) * d * (c * a)⁻¹) *
              wedge (c * a * c⁻¹) (c * d * c⁻¹)) := hway2
      _ = _ := by simp only [mul_assoc]
  have hmid := mul_left_cancel (mul_right_cancel heq)
  have hcb : (c * a) * b * (c * a)⁻¹ = g := by simp [b, mul_assoc]
  have hcd : (c * a) * d * (c * a)⁻¹ = h := by simp [d, mul_assoc]
  have hab : (a * c) * b * (a * c)⁻¹ = a * c * a⁻¹ * c⁻¹ * g * (a * c * a⁻¹ * c⁻¹)⁻¹ := by
    simp [b, mul_assoc]
  have had : (a * c) * d * (a * c)⁻¹ = a * c * a⁻¹ * c⁻¹ * h * (a * c * a⁻¹ * c⁻¹)⁻¹ := by
    simp [d, mul_assoc]
  rwa [hcb, hcd, hab, had] at hmid

private lemma conj_action_wedge {G : Type} [Group G] (z : NonAbelianExteriorSquare G) (g h : G) :
    z * wedge g h * z⁻¹ =
      wedge (kappa G z * g * (kappa G z)⁻¹) (kappa G z * h * (kappa G z)⁻¹) := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
  induction w using FreeGroup.induction_on generalizing g h with
  | C1 =>
    change 1 * wedge g h * 1⁻¹ =
      wedge (kappa G 1 * g * (kappa G 1)⁻¹) (kappa G 1 * h * (kappa G 1)⁻¹)
    simp
  | of p =>
    rcases p with ⟨a, c⟩
    change wedge a c * wedge g h * (wedge a c)⁻¹ =
      wedge (kappa G (wedge a c) * g * (kappa G (wedge a c))⁻¹)
            (kappa G (wedge a c) * h * (kappa G (wedge a c))⁻¹)
    rw [kappa_wedge, ← wedge_crossed_conj a c g h, mul_inv_cancel_right]
  | inv_of p _ =>
    rcases p with ⟨a, c⟩
    change (wedge a c)⁻¹ * wedge g h * (wedge a c)⁻¹⁻¹ =
      wedge (kappa G (wedge a c)⁻¹ * g * (kappa G (wedge a c)⁻¹)⁻¹)
            (kappa G (wedge a c)⁻¹ * h * (kappa G (wedge a c)⁻¹)⁻¹)
    rw [inv_inv, map_inv, kappa_wedge]
    set k : G := a * c * a⁻¹ * c⁻¹
    have h1 := wedge_crossed_conj a c (k⁻¹ * g * k) (k⁻¹ * h * k)
    have h2 : k * (k⁻¹ * g * k) * k⁻¹ = g := by simp [mul_assoc]
    have h3 : k * (k⁻¹ * h * k) * k⁻¹ = h := by simp [mul_assoc]
    have h4 : a * c * a⁻¹ * c⁻¹ * (k⁻¹ * g * k) * (a * c * a⁻¹ * c⁻¹)⁻¹ = g := h2
    have h5 : a * c * a⁻¹ * c⁻¹ * (k⁻¹ * h * k) * (a * c * a⁻¹ * c⁻¹)⁻¹ = h := h3
    rw [h4, h5] at h1
    have h6 : (wedge a c)⁻¹ * (wedge g h * wedge a c) = wedge (k⁻¹ * g * k) (k⁻¹ * h * k) := by
      rw [h1, inv_mul_cancel_left]
    simpa [mul_assoc, k] using h6
  | mul x y ihx ihy =>
    let mk := PresentedGroup.mk (extSquareRels G)
    change mk (x * y) * wedge g h * (mk (x * y))⁻¹ =
      wedge (kappa G (mk (x * y)) * g * (kappa G (mk (x * y)))⁻¹)
            (kappa G (mk (x * y)) * h * (kappa G (mk (x * y)))⁻¹)
    rw [map_mul, map_mul, mul_inv_rev]
    have h1 : mk x * mk y * wedge g h * ((mk y)⁻¹ * (mk x)⁻¹) =
        mk x * (mk y * wedge g h * (mk y)⁻¹) * (mk x)⁻¹ := by simp [mul_assoc]
    rw [h1]
    have hy : mk y * wedge g h * (mk y)⁻¹ =
        wedge (kappa G (mk y) * g * (kappa G (mk y))⁻¹)
              (kappa G (mk y) * h * (kappa G (mk y))⁻¹) := ihy g h
    rw [hy]
    have hx := ihx (kappa G (mk y) * g * (kappa G (mk y))⁻¹)
                   (kappa G (mk y) * h * (kappa G (mk y))⁻¹)
    change mk x * _ * (mk x)⁻¹ = _ at hx
    rw [hx]
    simp only [mul_assoc, mul_inv_rev]
    rfl

private theorem ker_kappa_properties :
    ∀ (G : Type) [Group G],
      (∀ z : NonAbelianExteriorSquare G, kappa G z = 1 →
        ∀ w : NonAbelianExteriorSquare G, z * w = w * z) ∧
      (∀ (e : ℕ), (∀ z : NonAbelianExteriorSquare G, kappa G z = 1 → z ^ e = 1) →
        ∀ g h : G, orderOf (wedge g h) ∣ orderOf (g * h * g⁻¹ * h⁻¹) * e) := by
  intro G _
  constructor
  · intro z hz w
    have hgen : ∀ g h : G, z * wedge g h = wedge g h * z := by
      intro g h
      have h1 := conj_action_wedge z g h
      simp only [hz, one_mul, inv_one, mul_one] at h1
      exact mul_inv_eq_iff_eq_mul.mp h1
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective w
    induction u using FreeGroup.induction_on with
    | C1 =>
      change z * 1 = 1 * z
      simp
    | of p => exact hgen p.1 p.2
    | inv_of p _ =>
      have h1 := hgen p.1 p.2
      change z * (wedge p.1 p.2)⁻¹ = (wedge p.1 p.2)⁻¹ * z
      have h2 : (wedge p.1 p.2)⁻¹ * (z * wedge p.1 p.2) * (wedge p.1 p.2)⁻¹ =
          (wedge p.1 p.2)⁻¹ * (wedge p.1 p.2 * z) * (wedge p.1 p.2)⁻¹ := by
        rw [h1]
      simpa [mul_assoc] using h2.symm
    | mul x y ihx ihy =>
      let mk := PresentedGroup.mk (extSquareRels G)
      change z * mk (x * y) = mk (x * y) * z
      rw [map_mul, ← mul_assoc]
      have hx : z * mk x = mk x * z := ihx
      have hy : z * mk y = mk y * z := ihy
      rw [hx, mul_assoc, hy, ← mul_assoc]
  · intro e he g h
    set k : ℕ := orderOf (g * h * g⁻¹ * h⁻¹)
    have hker : kappa G ((wedge g h) ^ k) = 1 := by
      rw [map_pow, kappa_wedge]
      exact pow_orderOf_eq_one _
    have hpow : (wedge g h) ^ (k * e) = 1 := by
      rw [pow_mul]
      exact he _ hker
    exact orderOf_dvd_of_pow_eq_one hpow

/-! ### Section 4: Part 3 — Commuting Pairs -/

private theorem commuting_laws :
    ∀ (G : Type) [Group G] (g h : G), g * h = h * g →
      (∀ m : ℕ, wedge (g ^ m) h = (wedge g h) ^ m) ∧
      (∀ n : ℕ, wedge g (h ^ n) = (wedge g h) ^ n) ∧
      orderOf (wedge g h) ∣ Nat.gcd (orderOf g) (orderOf h) := by
  intro G _ g h hcomm
  have hconj_gh : g * h * g⁻¹ = h := by rw [hcomm, mul_inv_cancel_right]
  have hconj_hg : h * g * h⁻¹ = g := by rw [← hcomm, mul_inv_cancel_right]
  have hpowL : ∀ m : ℕ, wedge (g ^ m) h = (wedge g h) ^ m := by
    intro m
    induction m with
    | zero => simp [wedge_one_left]
    | succ m ih =>
      rw [pow_succ', wedge_mul_left g (g ^ m) h, hconj_gh]
      have hcg : g * g ^ m * g⁻¹ = g ^ m := by
        rw [← pow_succ', pow_succ, mul_inv_cancel_right]
      rw [hcg, ih, pow_succ]
  have hpowR : ∀ n : ℕ, wedge g (h ^ n) = (wedge g h) ^ n := by
    intro n
    induction n with
    | zero => simp [wedge_one_right]
    | succ n ih =>
      rw [pow_succ', wedge_mul_right g h (h ^ n), hconj_hg]
      have hch : h * h ^ n * h⁻¹ = h ^ n := by
        rw [← pow_succ', pow_succ, mul_inv_cancel_right]
      rw [hch, ih, pow_succ']
  refine ⟨hpowL, hpowR, ?_⟩
  have hdvd_g : orderOf (wedge g h) ∣ orderOf g := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← hpowL, pow_orderOf_eq_one, wedge_one_left]
  have hdvd_h : orderOf (wedge g h) ∣ orderOf h := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← hpowR, pow_orderOf_eq_one, wedge_one_right]
  exact Nat.dvd_gcd hdvd_g hdvd_h

/-! ### Section 5: Part 4 — Vanishing on Cyclic Subgroups -/

private theorem cyclic_vanishing :
    ∀ (G : Type) [Group G] (x : G) (a b : ℤ),
      wedge (x ^ a) (x ^ b) = 1 ∧ orderOf (wedge (x ^ a) (x ^ b)) = 1 := by
  intro G _ x a b
  have hleft_nat : ∀ m : ℕ, wedge (x ^ m) x = 1 := by
    intro m
    rw [(commuting_laws G x x rfl).1 m, wedge_self, one_pow]
  have hleft_int : ∀ k : ℤ, wedge (x ^ k) x = 1 := by
    intro k
    cases k with
    | ofNat m =>
      change wedge (x ^ (m : ℤ)) x = 1
      rw [zpow_natCast]
      exact hleft_nat m
    | negSucc m =>
      have h1 := wedge_mul_left (x ^ (m + 1)) (x ^ (m + 1))⁻¹ x
      have hconj2 : x ^ (m + 1) * x * (x ^ (m + 1))⁻¹ = x := by
        rw [← pow_succ, pow_succ', mul_inv_cancel_right]
      rw [mul_inv_cancel, wedge_one_left, one_mul, hconj2, hleft_nat (m + 1), mul_one] at h1
      rw [zpow_negSucc]
      exact h1.symm
  have hcomm_ax : x ^ a * x = x * x ^ a := by
    calc x ^ a * x = x ^ a * x ^ (1 : ℤ) := by rw [zpow_one]
      _ = x ^ (a + 1) := (zpow_add x a 1).symm
      _ = x ^ (1 + a) := by rw [add_comm]
      _ = x ^ (1 : ℤ) * x ^ a := zpow_add x 1 a
      _ = x * x ^ a := by rw [zpow_one]
  have hright_nat : ∀ n : ℕ, wedge (x ^ a) (x ^ n) = 1 := by
    intro n
    rw [(commuting_laws G (x ^ a) x hcomm_ax).2.1 n, hleft_int a, one_pow]
  have hmain : wedge (x ^ a) (x ^ b) = 1 := by
    cases b with
    | ofNat n =>
      change wedge (x ^ a) (x ^ (n : ℤ)) = 1
      rw [zpow_natCast]
      exact hright_nat n
    | negSucc n =>
      have h1 := wedge_mul_right (x ^ a) (x ^ (n + 1)) (x ^ (n + 1))⁻¹
      have hconj1 : x ^ (n + 1) * x ^ a * (x ^ (n + 1))⁻¹ = x ^ a := by
        rw [← zpow_natCast, ← zpow_add, add_comm, zpow_add, mul_inv_cancel_right]
      rw [mul_inv_cancel, wedge_one_right, one_mul, hconj1, hright_nat (n + 1), one_mul] at h1
      rw [zpow_negSucc]
      exact h1.symm
  exact ⟨hmain, by rw [hmain, orderOf_one]⟩

/-! ### Section 6: Part 5 — Exact Sharpness on `ZMod m × ZMod n` -/

private theorem zmod_sharpness :
    ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      orderOf (wedge (G := Multiplicative (ZMod m × ZMod n))
        (Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n)))
        (Multiplicative.ofAdd ((0 : ZMod m), (1 : ZMod n)))) = Nat.gcd m n := by
  intro m n hm hn
  let G := Multiplicative (ZMod m × ZMod n)
  let e₁ : G := Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n))
  let e₂ : G := Multiplicative.ofAdd ((0 : ZMod m), (1 : ZMod n))
  let d : ℕ := Nat.gcd m n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n (by omega)
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  -- Upper bound from Part 3 (commuting pair)
  have hcomm : e₁ * e₂ = e₂ * e₁ := mul_comm e₁ e₂
  have hord_e1 : orderOf e₁ ∣ m := by
    apply orderOf_dvd_of_pow_eq_one
    change Multiplicative.ofAdd (m • ((1 : ZMod m), (0 : ZMod n))) = 1
    simp [Prod.smul_mk]
  have hord_e2 : orderOf e₂ ∣ n := by
    apply orderOf_dvd_of_pow_eq_one
    change Multiplicative.ofAdd (n • ((0 : ZMod m), (1 : ZMod n))) = 1
    simp [Prod.smul_mk]
  have hupper : orderOf (wedge e₁ e₂) ∣ d := by
    have h1 : orderOf (wedge e₁ e₂) ∣ Nat.gcd (orderOf e₁) (orderOf e₂) :=
      (commuting_laws G e₁ e₂ hcomm).2.2
    exact dvd_trans h1 (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hord_e1)
      (dvd_trans (Nat.gcd_dvd_right _ _) hord_e2))
  -- Lower bound via alternating bilinear pairing into Multiplicative (ZMod d)
  let π₁ : ZMod m →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod d)
  let π₂ : ZMod n →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod d)
  let pair : G × G → Multiplicative (ZMod d) := fun p =>
    Multiplicative.ofAdd
      (π₁ (Multiplicative.toAdd p.1).1 * π₂ (Multiplicative.toAdd p.2).2 -
       π₂ (Multiplicative.toAdd p.1).2 * π₁ (Multiplicative.toAdd p.2).1)
  let Φ : NonAbelianExteriorSquare G →* Multiplicative (ZMod d) :=
    PresentedGroup.toGroup (f := pair) (by
      intro r hr
      have hof : ∀ p : G × G, FreeGroup.lift pair (FreeGroup.of p) = pair p := fun p => by simp
      rcases hr with ⟨g₁, g₂, h, rfl⟩ | ⟨g, h₁, h₂, rfl⟩ | ⟨g, rfl⟩
      · have hc1 : g₁ * g₂ * g₁⁻¹ = g₂ := mul_inv_cancel_comm g₁ g₂
        have hc2 : g₁ * h * g₁⁻¹ = h := mul_inv_cancel_comm g₁ h
        rw [hc1, hc2, map_mul, map_inv, map_mul, hof, hof, hof]
        apply mul_inv_eq_one.mpr
        dsimp only [pair]
        rw [← ofAdd_add]
        apply congrArg Multiplicative.ofAdd
        change π₁ ((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1) * π₂ (Multiplicative.toAdd h).2 - π₂ ((Multiplicative.toAdd g₁).2 + (Multiplicative.toAdd g₂).2) * π₁ (Multiplicative.toAdd h).1 = _
        rw [map_add, map_add, add_mul, add_mul]
        rw [add_comm (π₁ (Multiplicative.toAdd g₁).1 * π₂ (Multiplicative.toAdd h).2),
          add_comm (π₂ (Multiplicative.toAdd g₁).2 * π₁ (Multiplicative.toAdd h).1),
          add_sub_add_comm]
      · have hc1 : h₁ * g * h₁⁻¹ = g := mul_inv_cancel_comm h₁ g
        have hc2 : h₁ * h₂ * h₁⁻¹ = h₂ := mul_inv_cancel_comm h₁ h₂
        rw [hc1, hc2, map_mul, map_inv, map_mul, hof, hof, hof]
        apply mul_inv_eq_one.mpr
        dsimp only [pair]
        rw [← ofAdd_add]
        apply congrArg Multiplicative.ofAdd
        change π₁ (Multiplicative.toAdd g).1 * π₂ ((Multiplicative.toAdd h₁).2 + (Multiplicative.toAdd h₂).2) - π₂ (Multiplicative.toAdd g).2 * π₁ ((Multiplicative.toAdd h₁).1 + (Multiplicative.toAdd h₂).1) = _
        rw [map_add, map_add, mul_add, mul_add]
        rw [add_sub_add_comm]
      · rw [hof]
        dsimp only [pair]
        rw [mul_comm (π₂ (Multiplicative.toAdd g).2), sub_self]
        rfl)
  have hΦ_val : Φ (wedge e₁ e₂) = Multiplicative.ofAdd (1 : ZMod d) := by
    simp [Φ, wedge, pair, e₁, e₂]
  have hord_one : orderOf (Multiplicative.ofAdd (1 : ZMod d)) = d := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hlower : d ∣ orderOf (wedge e₁ e₂) := by
    rw [← hord_one, ← hΦ_val]
    exact orderOf_map_dvd Φ (wedge e₁ e₂)
  exact Nat.dvd_antisymm hupper hlower

end OMA.P_mo_239288

theorem OMA.solution : type_of% @OMA.S_mo_239288.main :=
  ⟨OMA.P_mo_239288.comm_orderOf_dvd,
   OMA.P_mo_239288.ker_kappa_properties,
   OMA.P_mo_239288.commuting_laws,
   OMA.P_mo_239288.cyclic_vanishing,
   OMA.P_mo_239288.zmod_sharpness⟩
