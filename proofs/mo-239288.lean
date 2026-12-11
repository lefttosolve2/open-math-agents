import OMAStatements.S_mo_239288
import Mathlib

-- Problem: mo-239288
-- Upstream: https://mathoverflow.net/questions/239288
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_239288
open OMA.S_mo_239288

variable {G : Type} [Group G]

def cj (a b : G) : G := a * b * a⁻¹

theorem cj_one (b : G) : cj 1 b = b := by simp [cj]

theorem cj_mul (a b c : G) : cj a (b * c) = cj a b * cj a c := by
  unfold cj
  group

theorem cj_comp (a b c : G) : cj a (cj b c) = cj (a * b) c := by
  unfold cj
  group

theorem cj_cancel (a b : G) : cj a (cj a⁻¹ b) = b := by
  rw [cj_comp, mul_inv_cancel, cj_one]

theorem cj_eq {a b : G} (h : Commute a b) : cj a b = b := by
  rw [cj, h.eq, mul_inv_cancel_right]

theorem rel_first (a b c : G) :
    wedge (a * b) c = wedge (cj a b) (cj a c) * wedge a c := by
  unfold wedge cj PresentedGroup.of
  rw [← map_mul]
  apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
  exact Or.inl ⟨a, b, c, rfl⟩

theorem rel_second (a b c : G) :
    wedge a (b * c) = wedge a b * wedge (cj b a) (cj b c) := by
  unfold wedge cj PresentedGroup.of
  rw [← map_mul]
  apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
  exact Or.inr (Or.inl ⟨a, b, c, rfl⟩)

theorem rel_diag (a : G) : wedge a a = 1 :=
  PresentedGroup.one_of_mem (Or.inr (Or.inr ⟨a, rfl⟩))

theorem wedge_first_one (b : G) : wedge 1 b = 1 := by
  have h := rel_first (1 : G) 1 b
  simp only [one_mul, cj_one] at h
  have h' : wedge 1 b * 1 = wedge 1 b * wedge 1 b := by simpa only [mul_one] using h
  exact (mul_left_cancel h').symm

theorem wedge_second_one (a : G) : wedge a 1 = 1 := by
  have h := rel_second a 1 1
  simp only [one_mul, cj_one] at h
  have h' : wedge a 1 * 1 = wedge a 1 * wedge a 1 := by simpa only [mul_one] using h
  exact (mul_left_cancel h').symm

theorem kap_wedge (a b : G) : kappa G (wedge a b) = a * b * a⁻¹ * b⁻¹ := by
  unfold kappa wedge
  rw [PresentedGroup.toGroup.of]

theorem basic_conjugation (a b c d : G) :
    wedge a c * wedge (cj (c * a) b) (cj (c * a) d) =
    wedge (cj (a * c) b) (cj (a * c) d) * wedge a c := by
  have h₁ : wedge (a * b) (c * d) =
      (wedge (cj a b) (cj a c) * wedge (cj (a * c) b) (cj (a * c) d)) *
        (wedge a c * wedge (cj c a) (cj c d)) := by
    rw [rel_first, cj_mul, rel_second, rel_second]
    simp only [cj_comp]
    congr 3 <;> unfold cj <;> group
  have h₂ : wedge (a * b) (c * d) =
      (wedge (cj a b) (cj a c) * wedge a c) *
        (wedge (cj (c * a) b) (cj (c * a) d) * wedge (cj c a) (cj c d)) := by
    rw [rel_second, cj_mul, rel_first, rel_first]
    simp only [cj_comp]
    congr 3 <;> unfold cj <;> group
  have h := h₂.symm.trans h₁
  apply mul_right_cancel (b := wedge (cj c a) (cj c d))
  apply mul_left_cancel (a := wedge (cj a b) (cj a c))
  simpa only [mul_assoc] using h

theorem gen_conj (a c u v : G) :
    wedge a c * wedge u v * (wedge a c)⁻¹ =
      wedge (cj (kappa G (wedge a c)) u) (cj (kappa G (wedge a c)) v) := by
  have h := basic_conjugation a (cj (c * a)⁻¹ u) c (cj (c * a)⁻¹ v)
  rw [cj_cancel, cj_cancel, cj_comp, cj_comp] at h
  have hh : a * c * (c * a)⁻¹ = kappa G (wedge a c) := by
    rw [kap_wedge]
    group
  rw [hh] at h
  rw [h, mul_inv_cancel_right]

theorem presented_induct {α : Type} {rels : Set (FreeGroup α)}
    {P : PresentedGroup rels → Prop}
    (h1 : P 1)
    (hof : ∀ p : α, P (PresentedGroup.of p))
    (hi : ∀ x, P x → P x⁻¹)
    (hm : ∀ x y, P x → P y → P (x * y))
    (z : PresentedGroup rels) : P z := by
  refine PresentedGroup.induction_on z ?_
  intro x
  induction x using FreeGroup.induction_on with
  | C1 => simpa only [map_one] using h1
  | of p => exact hof p
  | inv_of p hp =>
    rw [map_inv]
    exact hi _ hp
  | mul x y hx hy =>
    rw [map_mul]
    exact hm _ _ hx hy

theorem all_conj (z : NonAbelianExteriorSquare G) (u v : G) :
    z * wedge u v * z⁻¹ = wedge (cj (kappa G z) u) (cj (kappa G z) v) := by
  revert u v
  apply presented_induct (P := fun z : NonAbelianExteriorSquare G => ∀ u v : G,
    z * wedge u v * z⁻¹ = wedge (cj (kappa G z) u) (cj (kappa G z) v))
  · intro u v
    simp [cj]
  · rintro ⟨a, b⟩ u v
    exact gen_conj a b u v
  · intro w hw u v
    rw [map_inv]
    have h := hw (cj (kappa G w)⁻¹ u) (cj (kappa G w)⁻¹ v)
    rw [cj_cancel, cj_cancel] at h
    rw [← h]
    group
  · intro x y hx hy u v
    rw [map_mul, ← cj_comp, ← cj_comp, ← hx, ← hy]
    group

theorem central (z : NonAbelianExteriorSquare G) (hz : kappa G z = 1)
    (w : NonAbelianExteriorSquare G) : z * w = w * z := by
  apply presented_induct (P := fun w : NonAbelianExteriorSquare G => Commute z w)
  · exact Commute.one_right _
  · rintro ⟨u, v⟩
    have h := all_conj z u v
    rw [hz, cj_one, cj_one] at h
    change z * wedge u v = wedge u v * z
    calc
      z * wedge u v = (z * wedge u v * z⁻¹) * z := by group
      _ = wedge u v * z := by rw [h]
  · intro x hx
    exact hx.inv_right
  · intro x y hx hy
    exact hx.mul_right hy

theorem lin_first {a b : G} (h : Commute a b) (m : ℕ) :
    wedge (a ^ m) b = wedge a b ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, wedge_first_one]
  | succ n ih =>
    rw [pow_succ', rel_first, cj_eq ((Commute.refl a).pow_right n), cj_eq h, ih, pow_succ]

theorem lin_second {a b : G} (h : Commute a b) (n : ℕ) :
    wedge a (b ^ n) = wedge a b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, wedge_second_one]
  | succ n ih =>
    rw [pow_succ', rel_second, cj_eq h.symm, cj_eq ((Commute.refl b).pow_right n), ih, pow_succ']

theorem inv_first {a b : G} (h : Commute a b) :
    wedge a⁻¹ b = (wedge a b)⁻¹ := by
  have hh := rel_first a a⁻¹ b
  rw [mul_inv_cancel, wedge_first_one, cj_eq (Commute.refl a).inv_right, cj_eq h] at hh
  calc
    wedge a⁻¹ b = (wedge a⁻¹ b * wedge a b) * (wedge a b)⁻¹ := by group
    _ = _ := by rw [← hh, one_mul]

theorem inv_second {a b : G} (h : Commute a b) :
    wedge a b⁻¹ = (wedge a b)⁻¹ := by
  have hh := rel_second a b b⁻¹
  rw [mul_inv_cancel, wedge_second_one, cj_eq h.symm, cj_eq (Commute.refl b).inv_right] at hh
  calc
    wedge a b⁻¹ = (wedge a b)⁻¹ * (wedge a b * wedge a b⁻¹) := by group
    _ = _ := by rw [← hh, mul_one]

theorem zlin_first {a b : G} (h : Commute a b) (m : ℤ) :
    wedge (a ^ m) b = wedge a b ^ m := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, lin_first h]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, inv_first (h.pow_left _), lin_first h]

theorem zlin_second {a b : G} (h : Commute a b) (n : ℤ) :
    wedge a (b ^ n) = wedge a b ^ n := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, lin_second h]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, inv_second (h.pow_right _), lin_second h]

theorem gcd_bound {a b : G} (h : Commute a b) :
    orderOf (wedge a b) ∣ Nat.gcd (orderOf a) (orderOf b) := by
  apply Nat.dvd_gcd
  · apply orderOf_dvd_of_pow_eq_one
    rw [← lin_first h, pow_orderOf_eq_one, wedge_first_one]
  · apply orderOf_dvd_of_pow_eq_one
    rw [← lin_second h, pow_orderOf_eq_one, wedge_second_one]

def detPair {m n : ℕ} (a b : Multiplicative (ZMod m × ZMod n)) : ZMod (Nat.gcd m n) :=
  ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) a.toAdd.1 *
    ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) b.toAdd.2 -
    ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) b.toAdd.1 *
    ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) a.toAdd.2

theorem det_left {m n : ℕ} (a b c : Multiplicative (ZMod m × ZMod n)) :
    detPair (a * b) c = detPair a c + detPair b c := by
  simp only [detPair, toAdd_mul, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem det_right {m n : ℕ} (a b c : Multiplicative (ZMod m × ZMod n)) :
    detPair a (b * c) = detPair a b + detPair a c := by
  simp only [detPair, toAdd_mul, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem det_diag {m n : ℕ} (a : Multiplicative (ZMod m × ZMod n)) : detPair a a = 0 := by
  simp [detPair]

def detHom (m n : ℕ) : NonAbelianExteriorSquare (Multiplicative (ZMod m × ZMod n)) →*
    Multiplicative (ZMod (Nat.gcd m n)) :=
  PresentedGroup.toGroup (f := fun p : Multiplicative (ZMod m × ZMod n) ×
    Multiplicative (ZMod m × ZMod n) => Multiplicative.ofAdd (detPair p.1 p.2)) (by
    intro r hr
    have hc (a b : Multiplicative (ZMod m × ZMod n)) : a * b * a⁻¹ = b :=
      cj_eq (Commute.all a b)
    rcases hr with ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hc, ← ofAdd_add,
        det_left]
      rw [add_comm (detPair a c) (detPair b c), mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hc, ← ofAdd_add,
        det_right, mul_inv_cancel]
    · simp only [FreeGroup.lift_apply_of, det_diag, ofAdd_zero])

theorem detHom_wedge {m n : ℕ} (a b : Multiplicative (ZMod m × ZMod n)) :
    detHom m n (wedge a b) = Multiplicative.ofAdd (detPair a b) := by
  unfold detHom wedge
  rw [PresentedGroup.toGroup.of]

theorem sharp (m n : ℕ) :
    orderOf (wedge (G := Multiplicative (ZMod m × ZMod n))
      (Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n)))
      (Multiplicative.ofAdd ((0 : ZMod m), (1 : ZMod n)))) = Nat.gcd m n := by
  let a : Multiplicative (ZMod m × ZMod n) := Multiplicative.ofAdd (1, 0)
  let b : Multiplicative (ZMod m × ZMod n) := Multiplicative.ofAdd (0, 1)
  change orderOf (wedge a b) = Nat.gcd m n
  have ha : a ^ m = 1 := by
    apply Multiplicative.toAdd.injective
    change m • ((1 : ZMod m), (0 : ZMod n)) = (0, 0)
    simp [Prod.smul_mk]
  have hb : b ^ n = 1 := by
    apply Multiplicative.toAdd.injective
    change n • ((0 : ZMod m), (1 : ZMod n)) = (0, 0)
    simp [Prod.smul_mk]
  have hd : detPair a b = 1 := by
    change
      ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) 1 *
        ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) 1 -
      ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) 0 *
        ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) 0 = 1
    simp only [map_one, map_zero, one_mul, zero_mul, sub_zero]
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · apply orderOf_dvd_of_pow_eq_one
      rw [← lin_first (Commute.all a b), ha, wedge_first_one]
    · apply orderOf_dvd_of_pow_eq_one
      rw [← lin_second (Commute.all a b), hb, wedge_second_one]
  · have h := orderOf_map_dvd (detHom m n) (wedge a b)
    rw [detHom_wedge, hd, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h
    exact h

end OMA.Aux_mo_239288

open OMA.S_mo_239288 OMA.Aux_mo_239288 in
theorem OMA.solution : type_of% @OMA.S_mo_239288.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ g h
    simpa only [kap_wedge] using orderOf_map_dvd (kappa G) (wedge g h)
  · intro G _
    refine ⟨central, ?_⟩
    intro e he g h
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul]
    apply he
    rw [map_pow, kap_wedge, pow_orderOf_eq_one]
  · intro G _ g h hgh
    have h : Commute g h := hgh
    exact ⟨lin_first h, lin_second h, gcd_bound h⟩
  · intro G _ x a b
    have h : wedge (x ^ a) (x ^ b) = 1 := by
      rw [zlin_first (Commute.self_zpow (n := b) x),
        zlin_second (Commute.refl x), rel_diag, one_zpow, one_zpow]
    simp only [h, orderOf_one, and_self]
  · intro m n _ _
    exact sharp m n
