import OMAStatements.S_mo_479127

-- Problem: Combinatorial problem in $G(54,\, 5)$
-- Upstream: formal-conjectures statements/mo-479127.lean:0 (declaration OMA.S_mo_479127.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof outline. Write an element as `(v, c)` with `v = (p, q)` in `F_3^2` and `c = (a, b)`.
Every commutator lies in the translation subgroup, so `z` is a nonzero translation.
* If `a(r11) = -1`, conjugate `r11` into the complement `{v = 0}`; its centraliser lies there,
  which forces `a(r22) = 1`, `p(r12) = 0`, `a(t22) = -1`, then `t11` in the complement, and
  relation 12 gives `z = 1`.
* If `a(t11) = -1`, conjugating `t11` into the complement gives the same chain, then
  `r11` in the complement, `z` in `{(0, y)}`, and relations 4, 14, 15 contradict.
* If `a(r11) = a(t11) = 1`, the relevant elements lie in the Heisenberg subgroup, where the
  commutator is the symplectic form `b_g p_h - b_h p_g`; a short case analysis contradicts.
All finite facts about the group of order 54 are checked by `decide +kernel` on at most a few
thousand cases each.
-/

namespace OMA.P479127

open OMA.S_mo_479127

/-- The sign `a` of an element (its scalar part). -/
abbrev sg (g : G) : K := ((g.right.1 : Kˣ) : K)
/-- The shear parameter `b` of an element. -/
abbrev bb (g : G) : K := Multiplicative.toAdd g.right.2
/-- The first translation coordinate of an element. -/
abbrev pp (g : G) : K := (Multiplicative.toAdd g.left).1
/-- Membership in the subgroup `Z = {(0, y)}` of translations. -/
abbrev InZ (g : G) : Prop := g.right = 1 ∧ pp g = 0

theorem comm_symm (g h : G) : comm h g = (comm g h)⁻¹ := by
  show h * g * h⁻¹ * g⁻¹ = (g * h * g⁻¹ * h⁻¹)⁻¹
  group

theorem comm_one_symm {g h : G} (H : comm g h = 1) : comm h g = 1 := by
  rw [comm_symm, H, inv_one]

/-! Finite facts, checked by evaluation. -/

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dRight : ∀ (v : V) (c : C) (w : V) (d : C), (comm (⟨v, c⟩ : G) ⟨w, d⟩).right = 1 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dA1 : ∀ (c : C) (w : V) (d : C), (c.1 : K) ≠ 1 →
    comm (⟨1, c⟩ : G) ⟨w, d⟩ = 1 → w = 1 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dC0 : ∀ (c d : C), comm (⟨1, c⟩ : G) ⟨1, d⟩ = 1 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dB1 : ∀ (v : V) (c d : C), (d.1 : K) = 1 → InZ (comm (⟨v, c⟩ : G) ⟨1, d⟩) := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dB2 : ∀ (v : V) (c : C) (w : V) (d : C),
    InZ ((⟨v, c⟩ : G)⁻¹ * ⟨w, d⟩ * ⟨v, c⟩) → InZ (⟨w, d⟩ : G) := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dB3 : ∀ (v : V) (c d : C), (d.1 : K) = 1 → (⟨1, d⟩ : G) ≠ 1 →
    comm (⟨v, c⟩ : G) ⟨1, d⟩ = 1 → pp (⟨v, c⟩ : G) = 0 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dB4 : ∀ (v : V) (c d : C), pp (⟨v, c⟩ : G) = 0 → (d.1 : K) = 1 →
    comm (⟨v, c⟩ : G) ⟨1, d⟩ = 1 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dZform : ∀ (v : V) (c : C), InZ (⟨v, c⟩ : G) → (⟨v, c⟩ : G) ≠ 1 →
    ∃ y : K, y ≠ 0 ∧ (⟨v, c⟩ : G) = ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dB5 : ∀ (c : C) (v : V) (d : C) (y : K), (c.1 : K) ≠ 1 → y ≠ 0 →
    comm (⟨1, c⟩ : G) ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ =
      comm (⟨v, d⟩ : G)⁻¹ ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ → (d.1 : K) ≠ 1 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dB6 : ∀ (c1 c2 : C) (v : V) (d : C) (y : K), (c2.1 : K) ≠ 1 → (d.1 : K) ≠ 1 → y ≠ 0 →
    comm (⟨1, c1⟩ : G) ⟨v, d⟩ = (⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ : G)⁻¹ →
    comm (⟨1, c2⟩ : G) ⟨v, d⟩ =
      comm (⟨v, d⟩ : G)⁻¹ ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ → False := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dL0 : ∀ (v : V) (c : C) (w : V), comm (⟨v, c⟩ : G) ⟨w, 1⟩ = comm (⟨1, c⟩ : G) ⟨w, 1⟩ := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dL0inv : ∀ (v : V) (c : C) (w : V),
    comm (⟨v, c⟩ : G)⁻¹ ⟨w, 1⟩ = comm (⟨1, c⟩ : G)⁻¹ ⟨w, 1⟩ := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dS : ∀ (c d : C) (w : V), w ≠ 1 →
    comm (⟨1, c⟩ : G) ⟨w, 1⟩ = comm (⟨1, d⟩ : G)⁻¹ ⟨w, 1⟩ → ((c.1 : K) = 1 ↔ (d.1 : K) = 1) := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dCP1 : ∀ (v : V) (c : C) (w : V) (d : C), (c.1 : K) = 1 → (d.1 : K) = 1 →
    InZ (comm (⟨v, c⟩ : G) ⟨w, d⟩) := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dInvZ : ∀ (v : V) (c : C), InZ (⟨v, c⟩ : G)⁻¹ → InZ (⟨v, c⟩ : G) := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dCP2 : ∀ (v : V) (c : C) (w : V) (d : C), (c.1 : K) = 1 → (d.1 : K) ≠ 1 →
    comm (⟨v, c⟩ : G) ⟨w, d⟩ = 1 → pp (⟨v, c⟩ : G) = 0 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dCP3 : ∀ (v : V) (c : C) (y : K), (c.1 : K) = 1 →
    (⟨v, c⟩ : G)⁻¹ * ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ * ⟨v, c⟩ =
      ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dCP4 : ∀ (v : V) (c : C) (y : K), (c.1 : K) = 1 →
    comm (⟨v, c⟩ : G)⁻¹ ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ = 1 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dCW : ∀ (v : V) (c : C) (w : V) (d : C), (c.1 : K) = 1 → (d.1 : K) = 1 →
    (comm (⟨v, c⟩ : G) ⟨w, d⟩ = 1 ↔
      bb (⟨v, c⟩ : G) * pp (⟨w, d⟩ : G) - bb (⟨w, d⟩ : G) * pp (⟨v, c⟩ : G) = 0) := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dCS : ∀ (b1 p1 b2 p2 b3 p3 b4 p4 : K), ¬ (b1 = 0 ∧ p1 = 0) →
    b1 * p2 - b2 * p1 = 0 → b1 * p3 - b3 * p1 = 0 → b4 * p2 - b2 * p4 = 0 →
    b4 * p3 - b3 * p4 ≠ 0 → b2 = 0 ∧ p2 = 0 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dNC : ∀ (v : V) (c : C), (c.1 : K) ≠ 1 →
    ∃ w : V, ((⟨w, 1⟩ : G) * ⟨v, c⟩ * (⟨w, 1⟩ : G)⁻¹).left = 1 := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem dSgConj : ∀ (v : V) (c : C) (w : V) (d : C),
    sg ((⟨v, c⟩ : G) * ⟨w, d⟩ * (⟨v, c⟩ : G)⁻¹) = sg (⟨w, d⟩ : G) := by
  decide +kernel

/-! The same facts for arbitrary elements of `G`. -/

theorem rightG (g h : G) : (comm g h).right = 1 := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h; exact dRight v c w d

theorem A1 {g h : G} (hg : g.left = 1) (hs : sg g ≠ 1) (H : comm g h = 1) : h.left = 1 := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h
  dsimp only at hg ⊢
  subst hg
  exact dA1 c w d hs H

theorem C0ab {g h : G} (hg : g.left = 1) (hh : h.left = 1) : comm g h = 1 := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h
  dsimp only at hg hh
  subst hg; subst hh
  exact dC0 c d

theorem B1 {g h : G} (hh : h.left = 1) (hs : sg h = 1) : InZ (comm g h) := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h
  dsimp only at hh
  subst hh
  exact dB1 v c d hs

theorem B2 {t z : G} (H : InZ (t⁻¹ * z * t)) : InZ z := by
  obtain ⟨v, c⟩ := t; obtain ⟨w, d⟩ := z; exact dB2 v c w d H

theorem B3 {g h : G} (hh : h.left = 1) (hs : sg h = 1) (hne : h ≠ 1) (H : comm g h = 1) :
    pp g = 0 := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h
  dsimp only at hh
  subst hh
  exact dB3 v c d hs hne H

theorem B4 {g h : G} (hp : pp g = 0) (hh : h.left = 1) (hs : sg h = 1) : comm g h = 1 := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h
  dsimp only at hh
  subst hh
  exact dB4 v c d hp hs

theorem Zform {z : G} (hz : InZ z) (hne : z ≠ 1) :
    ∃ y : K, y ≠ 0 ∧ z = ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ := by
  obtain ⟨v, c⟩ := z; exact dZform v c hz hne

theorem S_G {g h z : G} (hzr : z.right = 1) (hz1 : z ≠ 1) (H : comm g z = comm h⁻¹ z) :
    (sg g = 1 ↔ sg h = 1) := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h; obtain ⟨u, e⟩ := z
  dsimp only at hzr
  subst hzr
  rw [dL0 v c u, dL0inv w d u] at H
  refine dS c d u ?_ H
  rintro rfl
  exact hz1 rfl

theorem CP1 {g h : G} (hg : sg g = 1) (hh : sg h = 1) : InZ (comm g h) := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h; exact dCP1 v c w d hg hh

theorem InvZ {g : G} (H : InZ g⁻¹) : InZ g := by
  obtain ⟨v, c⟩ := g; exact dInvZ v c H

theorem CP2 {g h : G} (hg : sg g = 1) (hh : sg h ≠ 1) (H : comm g h = 1) : pp g = 0 := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h; exact dCP2 v c w d hg hh H

theorem CP3 {t : G} {y : K} (ht : sg t = 1) :
    t⁻¹ * ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ * t = ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ := by
  obtain ⟨v, c⟩ := t; exact dCP3 v c y ht

theorem CP4 {t : G} {y : K} (ht : sg t = 1) :
    comm t⁻¹ ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ = 1 := by
  obtain ⟨v, c⟩ := t; exact dCP4 v c y ht

theorem CW {g h : G} (hg : sg g = 1) (hh : sg h = 1) :
    comm g h = 1 ↔ bb g * pp h - bb h * pp g = 0 := by
  obtain ⟨v, c⟩ := g; obtain ⟨w, d⟩ := h; exact dCW v c w d hg hh

theorem NC {g : G} (hs : sg g ≠ 1) : ∃ x : G, (x * g * x⁻¹).left = 1 := by
  obtain ⟨v, c⟩ := g
  obtain ⟨w, hw⟩ := dNC v c hs
  exact ⟨⟨w, 1⟩, hw⟩

theorem SgConj (x g : G) : sg (x * g * x⁻¹) = sg g := by
  obtain ⟨v, c⟩ := x; obtain ⟨w, d⟩ := g; exact dSgConj v c w d

theorem comm_map (f : G ≃* G) (g h : G) : f (comm g h) = comm (f g) (f h) := by
  show f (g * h * g⁻¹ * h⁻¹) = f g * f h * (f g)⁻¹ * (f h)⁻¹
  simp only [map_mul, map_inv]

theorem rel_map (f : G ≃* G) {r11 t11 r12 t12 r21 t21 r22 t22 z : G}
    (h : Relations r11 t11 r12 t12 r21 t21 r22 t22 z) :
    Relations (f r11) (f t11) (f r12) (f t12) (f r21) (f t21) (f r22) (f t22) (f z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20⟩ := h
  exact ⟨by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h1,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h2,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h3,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h4,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h5,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h6,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h7,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h8,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h9,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h10,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h11,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h12,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h13,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h14,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h15,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h16,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h17,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h18,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h19,
    by simpa only [comm_map, map_mul, map_inv, map_one] using congrArg f h20⟩

theorem ne_one_map (f : G ≃* G) {g : G} (h : g ≠ 1) : f g ≠ 1 :=
  fun h' => h (f.map_eq_one_iff.mp h')

/-! The three cases. -/

theorem caseA (r11 t11 r12 t12 r21 t21 r22 t22 z : G) (h0 : r11.left = 1) (hs : sg r11 ≠ 1)
    (hr22 : r22 ≠ 1) (hz : z ≠ 1) (hR : Relations r11 t11 r12 t12 r21 t21 r22 t22 z) : False := by
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19,
    R20⟩ := hR
  have e22 : r22.left = 1 := A1 h0 hs R1
  have e21 : r21.left = 1 := A1 h0 hs R2
  have et22 : t22.left = 1 := A1 h0 hs R3
  have s22 : sg r22 = 1 := by
    by_contra hne
    have e12 : r12.left = 1 := A1 e22 hne (comm_one_symm R6)
    have h1 := C0ab e12 et22
    rw [R8] at h1
    exact hz (inv_eq_one.mp h1)
  have p12 : pp r12 = 0 := B3 e22 s22 hr22 R6
  have st22 : sg t22 ≠ 1 := by
    intro h
    have h1 := B4 p12 et22 h
    rw [R8] at h1
    exact hz (inv_eq_one.mp h1)
  have e11 : t11.left = 1 := A1 et22 st22 (comm_one_symm R13)
  have h1 := C0ab e11 e21
  rw [R12] at h1
  apply hz
  have h2 : z = t21 * (t21⁻¹ * z * t21) * t21⁻¹ := by group
  rw [h2, h1]
  group

theorem caseB (r11 t11 r12 t12 r21 t21 r22 t22 z : G) (h0 : t11.left = 1) (hs : sg t11 ≠ 1)
    (hr22 : r22 ≠ 1) (hz : z ≠ 1) (hR : Relations r11 t11 r12 t12 r21 t21 r22 t22 z) : False := by
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19,
    R20⟩ := hR
  have e22 : r22.left = 1 := A1 h0 hs R11
  have et22 : t22.left = 1 := A1 h0 hs R13
  have s22 : sg r22 = 1 := by
    by_contra hne
    have e12 : r12.left = 1 := A1 e22 hne (comm_one_symm R6)
    have h1 := C0ab e12 et22
    rw [R8] at h1
    exact hz (inv_eq_one.mp h1)
  have p12 : pp r12 = 0 := B3 e22 s22 hr22 R6
  have st22 : sg t22 ≠ 1 := by
    intro h
    have h1 := B4 p12 et22 h
    rw [R8] at h1
    exact hz (inv_eq_one.mp h1)
  have e11 : r11.left = 1 := A1 et22 st22 (comm_one_symm R3)
  have hzZ : InZ z := by
    have h1 := B1 (g := t12) e22 s22
    rw [R16] at h1
    exact B2 h1
  obtain ⟨y, hy, rfl⟩ := Zform hzZ hz
  obtain ⟨tv, tc⟩ := t11
  obtain ⟨rv, rc⟩ := r11
  dsimp only at h0 e11
  subst h0; subst e11
  have st21 : sg t21 ≠ 1 := dB5 tc t21.left t21.right y hs hy R15
  exact dB6 rc tc t21.left t21.right y hs st21 hy R4 R14

theorem caseC (r11 t11 r12 t12 r21 t21 r22 t22 z : G) (hr11 : sg r11 = 1) (ht11 : sg t11 = 1)
    (hz : z ≠ 1) (hR : Relations r11 t11 r12 t12 r21 t21 r22 t22 z) : False := by
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19,
    R20⟩ := hR
  have zr : z.right = 1 := by
    have h1 := rightG r11 t21
    rw [R4] at h1
    simpa using h1
  have st21 : sg t21 = 1 := (S_G zr hz R15).mp ht11
  have sr21 : sg r21 = 1 := (S_G zr hz R5).mp hr11
  have hzZ : InZ z := InvZ (by rw [← R4]; exact CP1 hr11 st21)
  obtain ⟨y, hy, rfl⟩ := Zform hzZ hz
  have R12' : comm t11 r21 = ⟨Multiplicative.ofAdd ((0 : K), y), 1⟩ := by
    rw [R12]; exact CP3 st21
  have R14' : comm t11 t21 = 1 := by
    rw [R14]; exact CP4 st21
  -- the case where both `t11` and `r11` have vanishing first coordinate
  have finish : pp r11 = 0 → pp t11 = 0 → False := by
    intro pr11 pt11
    have bt11 : bb t11 ≠ 0 := by
      intro hb
      have h1 := (CW ht11 sr21).mpr (by rw [hb, pt11]; ring)
      rw [R12'] at h1
      exact hz h1
    have h2 := (CW ht11 st21).mp R14'
    rw [pt11, mul_zero, sub_zero] at h2
    have pt21 : pp t21 = 0 := (mul_eq_zero.mp h2).resolve_left bt11
    have h1 := (CW hr11 st21).mpr (by rw [pr11, pt21]; ring)
    rw [R4] at h1
    exact hz (inv_eq_one.mp h1)
  by_cases s22 : sg r22 = 1
  · by_cases st22 : sg t22 = 1
    · have sr12 : sg r12 = 1 := (S_G zr hz R10).mpr s22
      have st12 : sg t12 = 1 := (S_G zr hz R20).mpr st22
      have w11 : ¬ (bb r11 = 0 ∧ pp r11 = 0) := by
        rintro ⟨hb, hp⟩
        have h1 : comm r11 t21 = 1 := (CW hr11 st21).mpr (by rw [hb, hp]; ring)
        rw [R4] at h1
        exact hz (inv_eq_one.mp h1)
      have o1 := (CW hr11 s22).mp R1
      have o2 := (CW hr11 st22).mp R3
      have o3 := (CW sr12 s22).mp R6
      have o4 : bb r12 * pp t22 - bb t22 * pp r12 ≠ 0 := by
        intro h
        have h1 := (CW sr12 st22).mpr h
        rw [R8] at h1
        exact hz (inv_eq_one.mp h1)
      obtain ⟨hb2, hp2⟩ := dCS _ _ _ _ _ _ _ _ w11 o1 o2 o3 o4
      have h1 : comm t12 r22 = 1 := (CW st12 s22).mpr (by rw [hb2, hp2]; ring)
      rw [R16, CP3 st22] at h1
      exact hz h1
    · exact finish (CP2 hr11 st22 R3) (CP2 ht11 st22 R13)
  · exact finish (CP2 hr11 s22 R1) (CP2 ht11 s22 R11)

theorem main_proof : ∀ (r11 t11 r12 t12 r21 t21 r22 t22 z : G),
    r11 ≠ 1 → t11 ≠ 1 → r12 ≠ 1 → t12 ≠ 1 → r21 ≠ 1 → t21 ≠ 1 →
    r22 ≠ 1 → t22 ≠ 1 → z ≠ 1 → ¬ Relations r11 t11 r12 t12 r21 t21 r22 t22 z := by
  intro r11 t11 r12 t12 r21 t21 r22 t22 z _ _ _ _ _ _ h7 _ h9 hR
  by_cases ha : sg r11 = 1
  · by_cases hb : sg t11 = 1
    · exact caseC r11 t11 r12 t12 r21 t21 r22 t22 z ha hb h9 hR
    · obtain ⟨x, hx⟩ := NC hb
      refine caseB _ _ _ _ _ _ _ _ _ ?_ ?_ (ne_one_map (MulAut.conj x) h7)
        (ne_one_map (MulAut.conj x) h9) (rel_map (MulAut.conj x) hR)
      · rw [MulAut.conj_apply]; exact hx
      · rw [MulAut.conj_apply, SgConj]; exact hb
  · obtain ⟨x, hx⟩ := NC ha
    refine caseA _ _ _ _ _ _ _ _ _ ?_ ?_ (ne_one_map (MulAut.conj x) h7)
      (ne_one_map (MulAut.conj x) h9) (rel_map (MulAut.conj x) hR)
    · rw [MulAut.conj_apply]; exact hx
    · rw [MulAut.conj_apply, SgConj]; exact ha

end OMA.P479127

theorem OMA.solution : type_of% @OMA.S_mo_479127.main :=
  OMA.P479127.main_proof
