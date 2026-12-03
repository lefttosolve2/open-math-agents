import OMAStatements.S_mo_454737

namespace OMA.X_mo_454737

open OMA.S_mo_454737

abbrev Q := AddCircle (1 : ℚ)
abbrev P (p : ℕ) := (n : ℕ) → ZMod (p ^ n)

noncomputable def phi (p n : ℕ) (hp : p ≠ 0) : ZMod (p ^ n) →+ Q :=
  ZMod.lift (p ^ n) ⟨zmultiplesHom Q (((1 / (p ^ n : ℚ)) : ℚ) : Q), by
    simp only [zmultiplesHom_apply]
    rw [← AddCircle.coe_zsmul (p := (1 : ℚ))]
    have : (((p ^ n : ℕ) : ℤ) • (1 / (p ^ n : ℚ)) : ℚ) = 1 := by
      rw [zsmul_eq_mul]
      push_cast
      field_simp
    rw [this]
    exact AddCircle.coe_period (p := (1 : ℚ))⟩

lemma phi_one (p n : ℕ) (hp : p ≠ 0) : phi p n hp 1 = (((1 / (p ^ n : ℚ)) : ℚ) : Q) := by
  have : (1 : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) := by simp
  rw [this, phi, ZMod.lift_coe]
  simp

lemma exists_psi (p : ℕ) (hp : p ≠ 0) :
    ∃ ψ : P p →+ Q, ∀ n, ψ (Pi.single n 1) = (((1 / (p ^ n : ℚ)) : ℚ) : Q) := by
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible Q).extension_property_addMonoidHom
    (DFinsupp.coeFnAddMonoidHom (β := fun n => ZMod (p ^ n))) DFunLike.coe_injective
    (DFinsupp.liftAddHom (fun n => phi p n hp))
  refine ⟨ψ, fun n => ?_⟩
  have := DFunLike.congr_fun hψ (DFinsupp.single n 1)
  simp only [AddMonoidHom.comp_apply, DFinsupp.coeFnAddMonoidHom_apply,
    DFinsupp.liftAddHom_apply_single] at this
  rw [DFinsupp.single_eq_pi_single] at this
  rw [this, phi_one]


def chi (p : ℕ) (ψ : P p →+ Q) : (ℚ × P p) →+ Q :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp (AddMonoidHom.fst ℚ (P p)) -
    ψ.comp (AddMonoidHom.snd ℚ (P p))

def Agrp (p : ℕ) (ψ : P p →+ Q) : AddSubgroup (ℚ × P p) := (chi p ψ).ker

lemma mem_Agrp (p : ℕ) (ψ : P p →+ Q) (x : ℚ × P p) :
    x ∈ Agrp p ψ ↔ ((x.1 : ℚ) : Q) = ψ x.2 := by
  rw [Agrp, AddMonoidHom.mem_ker, chi, AddMonoidHom.sub_apply, sub_eq_zero]
  rfl

lemma pow_smul_apply_self (p : ℕ) (e : P p) (m : ℕ) : (p ^ m • e) m = 0 := by
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma pow_smul_single (p n : ℕ) : (p ^ n) • (Pi.single n (1 : ZMod (p ^ n)) : P p) = 0 := by
  funext m
  by_cases hm : m = n
  · subst hm
    rw [pow_smul_apply_self]
    rfl
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hm, smul_zero]
    rfl

lemma mem_pPow (p : ℕ) (hp : p ≠ 0) (ψ : P p →+ Q)
    (hψ : ∀ n, ψ (Pi.single n 1) = (((1 / (p ^ n : ℚ)) : ℚ) : Q)) (n : ℕ) (x : Agrp p ψ) :
    x ∈ pPow p (Agrp p ψ) n ↔ ∃ d : P p, p ^ n • d = (x : ℚ × P p).2 := by
  unfold pPow
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(y : ℚ × P p).2, ?_⟩
    rw [← hy]
    rfl
  · rintro ⟨d, hd⟩
    obtain ⟨⟨q, c⟩, hx⟩ := x
    simp only at hd
    have hx' := (mem_Agrp p ψ _).1 hx
    simp only at hx'
    obtain ⟨r0, hr0⟩ := QuotientAddGroup.mk_surjective (ψ d)
    have hr0' : ((r0 : ℚ) : Q) = ψ d := hr0
    have h1 : ((q - (p ^ n : ℕ) • r0 : ℚ) : Q) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_nsmul, hx', ← hd, map_nsmul, hr0', sub_self]
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).1 h1
    have hpn : (p ^ n : ℚ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
    refine ⟨⟨(r0 + (z : ℚ) / (p ^ n : ℚ), d + z • Pi.single n 1), ?_⟩, ?_⟩
    · rw [mem_Agrp]
      simp only
      rw [map_add, map_zsmul, hψ, ← hr0', AddCircle.coe_add]
      congr 1
      rw [← AddCircle.coe_zsmul]
      congr 1
      rw [zsmul_eq_mul]
      ring
    · apply Subtype.ext
      show (p ^ n) • ((r0 + (z : ℚ) / (p ^ n : ℚ), d + z • Pi.single n 1) : ℚ × P p) = (q, c)
      rw [Prod.smul_mk]
      ext
      · simp only
        rw [zsmul_eq_mul, mul_one] at hz
        rw [nsmul_eq_mul] at hz ⊢
        push_cast at hz ⊢
        field_simp
        linarith
      · simp only
        rw [smul_add, hd, smul_comm, pow_smul_single, smul_zero, add_zero]

lemma omega_snd (p : ℕ) (hp : p ≠ 0) (ψ : P p →+ Q)
    (hψ : ∀ n, ψ (Pi.single n 1) = (((1 / (p ^ n : ℚ)) : ℚ) : Q)) (y : Agrp p ψ)
    (hy : y ∈ pOmega p (Agrp p ψ)) : (y : ℚ × P p).2 = 0 := by
  unfold pOmega at hy
  rw [AddSubgroup.mem_iInf] at hy
  funext m
  obtain ⟨d, hd⟩ := (mem_pPow p hp ψ hψ m y).1 (hy m)
  rw [← hd, pow_smul_apply_self]
  rfl

lemma omega_fst (p : ℕ) (hp : p ≠ 0) (ψ : P p →+ Q)
    (hψ : ∀ n, ψ (Pi.single n 1) = (((1 / (p ^ n : ℚ)) : ℚ) : Q)) (y : Agrp p ψ)
    (hy : y ∈ pOmega p (Agrp p ψ)) : ∃ w : ℤ, (y : ℚ × P p).1 = w := by
  have h2 := omega_snd p hp ψ hψ y hy
  have h := (mem_Agrp p ψ _).1 y.2
  rw [h2, map_zero] at h
  obtain ⟨w, hw⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).1 h
  exact ⟨w, by rw [← hw, zsmul_eq_mul, mul_one]⟩


def sAux (p : ℕ) (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, if Even k then (p : ℤ) ^ k else 0

lemma sAux_succ (p n : ℕ) : sAux p (n + 1) = sAux p n + if Even n then (p : ℤ) ^ n else 0 := by
  unfold sAux
  rw [Finset.sum_range_succ]

lemma sAux_bounds (p : ℕ) (hp : 2 ≤ p) : ∀ n, 0 ≤ sAux p n ∧ sAux p n < (p : ℤ) ^ n
  | 0 => by simp [sAux]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := sAux_bounds p hp n
    rw [sAux_succ]
    have hpn : (0 : ℤ) < (p : ℤ) ^ n := by positivity
    have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
    have e : (p : ℤ) ^ (n + 1) = (p : ℤ) ^ n * p := pow_succ _ _
    split_ifs <;> constructor <;> nlinarith

lemma completeness (p : ℕ) (hp : p ≠ 0) (ψ : P p →+ Q)
    (hψ : ∀ n, ψ (Pi.single n 1) = (((1 / (p ^ n : ℚ)) : ℚ) : Q)) :
    ∀ a : ℕ → Agrp p ψ, (∀ n, a (n + 1) - a n ∈ pPow p (Agrp p ψ) n) →
      ∃ x : Agrp p ψ, ∀ n, x - a n ∈ pPow p (Agrp p ψ) n := by
  intro a ha
  have hinc : ∀ n, ∃ e : P p, p ^ n • e = (a (n + 1) : ℚ × P p).2 - (a n : ℚ × P p).2 := by
    intro n
    obtain ⟨e, he⟩ := (mem_pPow p hp ψ hψ n _).1 (ha n)
    exact ⟨e, by rw [he]; rfl⟩
  have hk : ∀ n k, ∃ e : P p, p ^ n • e = (a (n + k) : ℚ × P p).2 - (a n : ℚ × P p).2 := by
    intro n k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨e, he⟩ := ih
      obtain ⟨e', he'⟩ := hinc (n + k)
      refine ⟨p ^ k • e' + e, ?_⟩
      rw [smul_add, smul_smul, ← pow_add, he, he', ← add_assoc]
      abel
  have hgen : ∀ n m, n ≤ m → ∃ e : P p, p ^ n • e = (a m : ℚ × P p).2 - (a n : ℚ × P p).2 := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact hk n k
  let c : P p := fun m => (a m : ℚ × P p).2 m
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (ψ c)
  have hx : ((q, c) : ℚ × P p) ∈ Agrp p ψ := by
    rw [mem_Agrp]
    exact hq
  refine ⟨⟨(q, c), hx⟩, fun n => ?_⟩
  rw [mem_pPow p hp ψ hψ]
  have hd : ∀ m, ∃ v : ZMod (p ^ m), (p ^ n) • v = c m - (a n : ℚ × P p).2 m := by
    intro m
    by_cases hnm : n ≤ m
    · obtain ⟨e, he⟩ := hgen n m hnm
      exact ⟨e m, by rw [← Pi.smul_apply, he]; rfl⟩
    · obtain ⟨e, he⟩ := hgen m n (by omega)
      refine ⟨0, ?_⟩
      have h1 := congrFun he m
      rw [pow_smul_apply_self] at h1
      rw [smul_zero]
      show 0 = (a m : ℚ × P p).2 m - (a n : ℚ × P p).2 m
      have h2 : (a n : ℚ × P p).2 m - (a m : ℚ × P p).2 m = 0 := by
        rw [h1]
        rfl
      rw [← neg_sub, h2, neg_zero]
  choose v hv using hd
  refine ⟨v, ?_⟩
  funext m
  rw [Pi.smul_apply, hv m]
  rfl

theorem X_main : ∀ p : ℕ, p.Prime → ∃ (A : Type) (_ : AddCommGroup A),
    (∀ a : ℕ → A, (∀ n, a (n + 1) - a n ∈ pPow p A n) →
      ∃ x : A, ∀ n, x - a n ∈ pPow p A n) ∧
    ¬ (∀ a : ℕ → A, (∀ n, a (n + 1) - a n ∈ pOmegaPlus p A n) →
      ∃ x : A, ∀ n, x - a n ∈ pOmegaPlus p A n) := by
  intro p hpr
  have hp : p ≠ 0 := hpr.ne_zero
  have hp2 : 2 ≤ p := hpr.two_le
  obtain ⟨ψ, hψ⟩ := exists_psi p hp
  refine ⟨Agrp p ψ, inferInstance, completeness p hp ψ hψ, ?_⟩
  intro H
  have hint : ∀ z : ℤ, (((z : ℚ), (0 : P p)) : ℚ × P p) ∈ Agrp p ψ := by
    intro z
    rw [mem_Agrp, map_zero]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).2 ⟨z, by simp⟩
  let a : ℕ → Agrp p ψ := fun n => ⟨((sAux p n : ℚ), 0), hint _⟩
  let one : Agrp p ψ := ⟨(((1 : ℤ) : ℚ), 0), hint 1⟩
  have hone : one ∈ pOmega p (Agrp p ψ) := by
    unfold pOmega
    rw [AddSubgroup.mem_iInf]
    intro n
    rw [mem_pPow p hp ψ hψ]
    exact ⟨0, by simp [one]⟩
  have hinc : ∀ n, a (n + 1) - a n ∈ pOmegaPlus p (Agrp p ψ) n := by
    intro n
    unfold pOmegaPlus
    rw [AddSubgroup.mem_map]
    refine ⟨if Even n then one else 0, by split_ifs; exact hone; exact zero_mem _, ?_⟩
    apply Subtype.ext
    rw [nsmulAddMonoidHom_apply]
    show _ = (((sAux p (n + 1) : ℚ), (0 : P p)) - ((sAux p n : ℚ), 0) : ℚ × P p)
    rw [sAux_succ]
    split_ifs with he
    · show (p ^ n) • ((((1 : ℤ) : ℚ), (0 : P p)) : ℚ × P p) = _
      rw [Prod.smul_mk]
      ext
      · simp
      · simp
    · simp
  obtain ⟨x, hx⟩ := H a hinc
  have key : ∀ n, ∃ w : ℤ, (x : ℚ × P p).1 - sAux p n = (p : ℚ) ^ n * w := by
    intro n
    have h := hx n
    unfold pOmegaPlus at h
    rw [AddSubgroup.mem_map] at h
    obtain ⟨y, hy, hyx⟩ := h
    obtain ⟨w, hw⟩ := omega_fst p hp ψ hψ y hy
    refine ⟨w, ?_⟩
    have := congrArg (fun t : Agrp p ψ => (t : ℚ × P p).1) hyx
    simp only [nsmulAddMonoidHom_apply] at this
    have e1 : ((p ^ n • y : Agrp p ψ) : ℚ × P p).1 = (p : ℚ) ^ n * w := by
      show ((p ^ n) • (y : ℚ × P p)).1 = _
      rw [Prod.smul_fst, hw, nsmul_eq_mul]
      push_cast
      ring
    rw [e1] at this
    rw [this]
    rfl
  obtain ⟨z, hz⟩ := key 0
  simp [sAux] at hz
  have kz : ∀ n, ∃ w : ℤ, z - sAux p n = (p : ℤ) ^ n * w := by
    intro n
    obtain ⟨w, hw⟩ := key n
    refine ⟨w, ?_⟩
    rw [hz] at hw
    exact_mod_cast hw
  -- size argument
  set N := 2 * z.natAbs with hN
  have hzN : (z.natAbs : ℤ) < (p : ℤ) ^ N := by
    have h1 : z.natAbs < p ^ z.natAbs := Nat.lt_pow_self (by omega)
    have h2 : p ^ z.natAbs ≤ p ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast (lt_of_lt_of_le h1 h2)
  have hNeven : Even N := ⟨z.natAbs, by omega⟩
  have hs2 : sAux p (N + 2) = sAux p N + (p : ℤ) ^ N := by
    rw [sAux_succ, sAux_succ]
    have h1 : ¬ Even (N + 1) := by rw [Nat.even_add_one]; exact not_not.2 hNeven
    rw [if_pos hNeven, if_neg h1, add_zero]
  obtain ⟨b1, b2⟩ := sAux_bounds p hp2 N
  obtain ⟨w, hw⟩ := kz (N + 2)
  rw [hs2] at hw
  have hPN : (0 : ℤ) < (p : ℤ) ^ N := by positivity
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp2
  have e2 : (p : ℤ) ^ (N + 2) = (p : ℤ) ^ N * (p * p) := by ring
  rw [e2] at hw
  have hzabs : -((p : ℤ) ^ N) < z ∧ z < (p : ℤ) ^ N := by
    constructor <;> cases abs_lt.1 (show |z| < (p:ℤ) ^ N by rw [Int.abs_eq_natAbs]; exact hzN) <;> linarith
  obtain ⟨hz1, hz2⟩ := hzabs
  have hpp : (4 : ℤ) ≤ p * p := by nlinarith
  have hY : (p : ℤ) ^ N * 4 ≤ (p : ℤ) ^ N * (p * p) := by nlinarith
  have hY0 : (0 : ℤ) ≤ (p : ℤ) ^ N * (p * p) := by linarith
  rcases lt_trichotomy w 0 with hw0 | hw0 | hw0
  · have : (p : ℤ) ^ N * (p * p) * w ≤ (p : ℤ) ^ N * (p * p) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) hY0
    linarith
  · subst hw0
    linarith
  · have : (p : ℤ) ^ N * (p * p) * 1 ≤ (p : ℤ) ^ N * (p * p) * w :=
      mul_le_mul_of_nonneg_left (by omega) hY0
    linarith

end OMA.X_mo_454737

theorem OMA.solution : type_of% @OMA.S_mo_454737.main := OMA.X_mo_454737.X_main
