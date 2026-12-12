import OMAReductions.R_mo_257964_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

-- Step mo-257964.R1.H3: hypothesis H3 of reduction mo-257964.R1
-- Credit: @ordinarybob

open OMA.S_mo_257964

namespace OMA.P_mo_257964_R1_H3

private lemma fin_eq_of_zmod {n : ℕ} [NeZero n] {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
  ext
  rw [← ZMod.val_natCast_of_lt a.isLt, ← ZMod.val_natCast_of_lt b.isLt, h]

private lemma dihedral_eq_of_zmod {n : ℕ} [NeZero n] {g₁ g₂ : Dihedral n}
    (hrot : (g₁.rot.val : ZMod n) = (g₂.rot.val : ZMod n))
    (hrefl : g₁.refl = g₂.refl) : g₁ = g₂ := by
  cases g₁
  cases g₂
  simp only [Dihedral.mk.injEq]
  exact ⟨fin_eq_of_zmod hrot, hrefl⟩

private lemma mulD_rot_cast {n : ℕ} (g₁ g₂ : Dihedral n) :
    ((mulD g₁ g₂).rot.val : ZMod n) =
      if g₁.refl then (g₁.rot.val : ZMod n) - (g₂.rot.val : ZMod n)
      else (g₁.rot.val : ZMod n) + (g₂.rot.val : ZMod n) := by
  cases hr : g₁.refl
  · simp [mulD, hr, ZMod.natCast_mod]
  · simp only [mulD, hr, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add]
    rw [Nat.cast_sub (Nat.le_of_lt g₂.rot.isLt), ZMod.natCast_self, zero_sub, sub_eq_add_neg]

private lemma mulD_refl {n : ℕ} (g₁ g₂ : Dihedral n) :
    (mulD g₁ g₂).refl = if g₁.refl then !g₂.refl else g₂.refl := by
  cases hr : g₁.refl <;> simp [mulD, hr]

private lemma mulD_assoc {n : ℕ} (hn : 0 < n) (g₁ g₂ g₃ : Dihedral n) :
    mulD (mulD g₁ g₂) g₃ = mulD g₁ (mulD g₂ g₃) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  apply dihedral_eq_of_zmod
  · rw [mulD_rot_cast, mulD_rot_cast, mulD_rot_cast, mulD_rot_cast, mulD_refl]
    cases g₁.refl <;> cases g₂.refl <;> simp <;> ring
  · simp only [mulD_refl]
    cases g₁.refl <;> cases g₂.refl <;> cases g₃.refl <;> rfl

private lemma zmod2_cast_eq_of_mod_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (a : ZMod 2) = (b : ZMod 2) := by
  rw [← ZMod.natCast_mod a 2, ← ZMod.natCast_mod b 2, h]

private lemma zmod2_cast_fin_val (x : ZMod 2) : ((Fin.val x : ℤ) : ZMod 2) = x := by
  rcases x with ⟨v, hv⟩
  interval_cases v <;> rfl

private lemma xClass_mulD {n : ℕ} (h4n : 4 ∣ n) (g₁ g₂ : Dihedral n) :
    xClass (mulD g₁ g₂) = xClass g₁ + xClass g₂ := by
  have h2n : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4n
  obtain ⟨m, hm⟩ := h2n
  have h1 : g₁.rot.val < n := g₁.rot.isLt
  have h2 : g₂.rot.val < n := g₂.rot.isLt
  unfold xClass
  rw [← Nat.cast_add]
  apply zmod2_cast_eq_of_mod_eq
  cases hr : g₁.refl
  · simp only [mulD, hr, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_mod_of_dvd _ ⟨m, hm⟩]
  · simp only [mulD, hr, ↓reduceIte]
    rw [Nat.mod_mod_of_dvd _ ⟨m, hm⟩]
    omega

private lemma xClass_cocycle {n : ℕ} (hn : 0 < n) (h4n : 4 ∣ n) :
    IsCocycle1 (@mulD n) xClass ∧ xClass (genR hn) = 1 ∧ xClass (genS hn) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ g₂
    simp only [d1, xClass_mulD h4n]
    ring
  · unfold xClass genR
    have h4le : 4 ≤ n := Nat.le_of_dvd hn h4n
    have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    simp [hmod]
  · simp [xClass, genS]

private lemma yClass_cocycle {n : ℕ} (hn : 0 < n) :
    IsCocycle1 (@mulD n) yClass ∧ yClass (genR hn) = 0 ∧ yClass (genS hn) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ g₂
    simp only [d1, yClass, mulD_refl]
    cases g₁.refl <;> cases g₂.refl <;> decide
  · simp [yClass, genR]
  · simp [yClass, genS]

private def sgn {n : ℕ} (g : Dihedral n) : ℤ :=
  if g.refl then -1 else 1

private lemma sgn_mulD {n : ℕ} (g₁ g₂ : Dihedral n) :
    sgn (mulD g₁ g₂) = sgn g₁ * sgn g₂ := by
  simp only [sgn, mulD_refl]
  cases g₁.refl <;> cases g₂.refl <;> decide

private def wInt {n : ℕ} (g₁ g₂ : Dihedral n) : ℤ :=
  if g₁.refl then
    if g₁.rot.val < g₂.rot.val then 1 else 0
  else
    if n ≤ g₁.rot.val + g₂.rot.val then 1 else 0

private lemma d2Int_eq_wInt {n : ℕ} (g₁ g₂ g₃ : Dihedral n) :
    d2Int (@mulD n) wClass g₁ g₂ g₃ =
      wInt g₂ g₃ - wInt (mulD g₁ g₂) g₃ + wInt g₁ (mulD g₂ g₃) - wInt g₁ g₂ := by
  have hv : ∀ a b : Dihedral n, ((ZMod.val (wClass a b) : ℕ) : ℤ) = wInt a b := by
    intro a b
    unfold wClass wInt
    cases hr : a.refl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h : n ≤ a.rot.val + b.rot.val
      · simp [h]; decide
      · simp [h]
    · simp only [↓reduceIte]
      by_cases h : a.rot.val < b.rot.val
      · simp [h]; decide
      · simp [h]
  change ((ZMod.val (wClass g₂ g₃) : ℕ) : ℤ) - ((ZMod.val (wClass (mulD g₁ g₂) g₃) : ℕ) : ℤ) +
      ((ZMod.val (wClass g₁ (mulD g₂ g₃)) : ℕ) : ℤ) - ((ZMod.val (wClass g₁ g₂) : ℕ) : ℤ) = _
  rw [hv, hv, hv, hv]

private lemma wInt_cast_eq_wClass {n : ℕ} (g₁ g₂ : Dihedral n) :
    (wInt g₁ g₂ : ZMod 2) = wClass g₁ g₂ := by
  unfold wInt wClass
  cases hr : g₁.refl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : n ≤ g₁.rot.val + g₂.rot.val <;> simp [h]
  · simp only [↓reduceIte]
    by_cases h : g₁.rot.val < g₂.rot.val <;> simp [h]

private lemma mulD_rot_int {n : ℕ} (g₁ g₂ : Dihedral n) :
    ((mulD g₁ g₂).rot.val : ℤ) =
      (g₁.rot.val : ℤ) + sgn g₁ * (g₂.rot.val : ℤ) - sgn g₁ * (n : ℤ) * wInt g₁ g₂ := by
  have h1 : g₁.rot.val < n := g₁.rot.isLt
  have h2 : g₂.rot.val < n := g₂.rot.isLt
  cases hr : g₁.refl
  · simp only [mulD, sgn, wInt, hr, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : n ≤ g₁.rot.val + g₂.rot.val
    · simp only [hle, ↓reduceIte]
      have hm : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val - n := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      omega
    · simp only [hle, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · simp only [mulD, sgn, wInt, hr, ↓reduceIte]
    by_cases hlt : g₁.rot.val < g₂.rot.val
    · simp only [hlt, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hlt, ↓reduceIte]
      have hrew : g₁.rot.val + (n - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + n := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

private lemma d2Int_wClass_eq {n : ℕ} (hn : 0 < n) (g₁ g₂ g₃ : Dihedral n) :
    d2Int (@mulD n) wClass g₁ g₂ g₃ =
      if g₂.refl then 2 * (wInt g₂ g₃ - wInt (mulD g₁ g₂) g₃) else 0 := by
  have h_assoc := congrArg (fun g : Dihedral n => (g.rot.val : ℤ)) (mulD_assoc hn g₁ g₂ g₃)
  rw [mulD_rot_int, mulD_rot_int, mulD_rot_int, mulD_rot_int, sgn_mulD] at h_assoc
  have h_prod : (sgn g₁ * (n : ℤ)) *
      (sgn g₂ * wInt g₂ g₃ - sgn g₂ * wInt (mulD g₁ g₂) g₃ +
        wInt g₁ (mulD g₂ g₃) - wInt g₁ g₂) = 0 := by
    have h_sub := sub_eq_zero.mpr h_assoc
    have h_id : (sgn g₁ * (n : ℤ)) *
        (sgn g₂ * wInt g₂ g₃ - sgn g₂ * wInt (mulD g₁ g₂) g₃ +
          wInt g₁ (mulD g₂ g₃) - wInt g₁ g₂) =
        ((g₁.rot.val : ℤ) + sgn g₁ * (g₂.rot.val : ℤ) - sgn g₁ * (n : ℤ) * wInt g₁ g₂ +
          sgn g₁ * sgn g₂ * (g₃.rot.val : ℤ) - sgn g₁ * sgn g₂ * (n : ℤ) * wInt (mulD g₁ g₂) g₃) -
        ((g₁.rot.val : ℤ) + sgn g₁ * ((g₂.rot.val : ℤ) + sgn g₂ * (g₃.rot.val : ℤ) -
          sgn g₂ * (n : ℤ) * wInt g₂ g₃) - sgn g₁ * (n : ℤ) * wInt g₁ (mulD g₂ g₃)) := by ring
    rw [h_id]
    exact h_sub
  have h_nz : sgn g₁ * (n : ℤ) ≠ 0 := by
    have hs : sgn g₁ ≠ 0 := by unfold sgn; cases g₁.refl <;> decide
    have hn' : (n : ℤ) ≠ 0 := by omega
    exact mul_ne_zero hs hn'
  have h_zero : sgn g₂ * wInt g₂ g₃ - sgn g₂ * wInt (mulD g₁ g₂) g₃ +
      wInt g₁ (mulD g₂ g₃) - wInt g₁ g₂ = 0 :=
    (mul_eq_zero.mp h_prod).resolve_left h_nz
  rw [d2Int_eq_wInt]
  cases hr2 : g₂.refl
  · simp only [sgn, hr2, Bool.false_eq_true, ↓reduceIte] at h_zero ⊢
    omega
  · simp only [sgn, hr2, ↓reduceIte] at h_zero ⊢
    omega

private lemma d2Int_even {n : ℕ} (hn : 0 < n) (g₁ g₂ g₃ : Dihedral n) :
    2 ∣ d2Int (@mulD n) wClass g₁ g₂ g₃ := by
  rw [d2Int_wClass_eq hn]
  cases g₂.refl
  · exact ⟨0, by simp⟩
  · exact ⟨wInt g₂ g₃ - wInt (mulD g₁ g₂) g₃, by simp⟩

private lemma wClass_isCocycle2 {n : ℕ} (hn : 0 < n) :
    IsCocycle2 (@mulD n) wClass := by
  intro g₁ g₂ g₃
  have hcast : ((d2Int (@mulD n) wClass g₁ g₂ g₃ : ℤ) : ZMod 2) =
      d2 (@mulD n) wClass g₁ g₂ g₃ := by
    rw [d2Int_eq_wInt]
    unfold d2
    push_cast
    rw [wInt_cast_eq_wClass, wInt_cast_eq_wClass, wInt_cast_eq_wClass, wInt_cast_eq_wClass]
  rw [← hcast]
  obtain ⟨k, hk⟩ := d2Int_even hn g₁ g₂ g₃
  rw [hk]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma sq1_wClass_isCocycle3 {n : ℕ} (hn : 0 < n) :
    IsCocycle3 (@mulD n) (sq1 (@mulD n) wClass) := by
  intro g₁ g₂ g₃ g₄
  let q : Dihedral n → Dihedral n → Dihedral n → ℤ :=
    fun a b c => d2Int (@mulD n) wClass a b c / 2
  have h2q : ∀ a b c : Dihedral n, 2 * q a b c = d2Int (@mulD n) wClass a b c :=
    fun a b c => Int.mul_ediv_cancel' (d2Int_even hn a b c)
  have hsum2 :
      2 * (q g₂ g₃ g₄ - q (mulD g₁ g₂) g₃ g₄ + q g₁ (mulD g₂ g₃) g₄ -
           q g₁ g₂ (mulD g₃ g₄) + q g₁ g₂ g₃) = 0 := by
    have h1 := h2q g₂ g₃ g₄
    have h2 := h2q (mulD g₁ g₂) g₃ g₄
    have h3 := h2q g₁ (mulD g₂ g₃) g₄
    have h4 := h2q g₁ g₂ (mulD g₃ g₄)
    have h5 := h2q g₁ g₂ g₃
    have ha1 : mulD (mulD g₁ g₂) g₃ = mulD g₁ (mulD g₂ g₃) := mulD_assoc hn g₁ g₂ g₃
    have ha2 : mulD (mulD g₂ g₃) g₄ = mulD g₂ (mulD g₃ g₄) := mulD_assoc hn g₂ g₃ g₄
    have heq :
        d2Int (@mulD n) wClass g₂ g₃ g₄ - d2Int (@mulD n) wClass (mulD g₁ g₂) g₃ g₄ +
        d2Int (@mulD n) wClass g₁ (mulD g₂ g₃) g₄ - d2Int (@mulD n) wClass g₁ g₂ (mulD g₃ g₄) +
        d2Int (@mulD n) wClass g₁ g₂ g₃ = 0 := by
      simp only [d2Int_eq_wInt, ha1, ha2]
      ring
    omega
  have hsum :
      q g₂ g₃ g₄ - q (mulD g₁ g₂) g₃ g₄ + q g₁ (mulD g₂ g₃) g₄ -
      q g₁ g₂ (mulD g₃ g₄) + q g₁ g₂ g₃ = 0 := by omega
  have hcast := congrArg (fun z : ℤ => (z : ZMod 2)) hsum
  simpa only [d3, sq1, q, Int.cast_add, Int.cast_sub, Int.cast_zero] using hcast

private lemma div2_mod4 (x : ℕ) : ((x / 2 : ℕ) : ZMod 2) = (((x % 4) / 2 : ℕ) : ZMod 2) := by
  apply zmod2_cast_eq_of_mod_eq
  omega

private lemma ring_relation_cohom2 {n : ℕ} (h4n : 4 ∣ n) :
    Cohom2 (@mulD n) (fun g₁ g₂ => cup11 xClass yClass g₁ g₂ + cup11 xClass xClass g₁ g₂)
      (fun _ _ => 0) := by
  refine ⟨fun g => ((g.rot.val / 2 : ℕ) : ZMod 2) + xClass g * yClass g, ?_⟩
  intro g₁ g₂
  obtain ⟨k, hk⟩ := h4n
  have h1 : g₁.rot.val < n := g₁.rot.isLt
  have h2 : g₂.rot.val < n := g₂.rot.isLt
  have hx1 : xClass g₁ = ((g₁.rot.val % 4 : ℕ) : ZMod 2) := by
    unfold xClass
    apply zmod2_cast_eq_of_mod_eq
    omega
  have hx2 : xClass g₂ = ((g₂.rot.val % 4 : ℕ) : ZMod 2) := by
    unfold xClass
    apply zmod2_cast_eq_of_mod_eq
    omega
  have hxm : xClass (mulD g₁ g₂) = xClass g₁ + xClass g₂ := xClass_mulD ⟨k, hk⟩ g₁ g₂
  have hb1 : ((g₁.rot.val / 2 : ℕ) : ZMod 2) = (((g₁.rot.val % 4) / 2 : ℕ) : ZMod 2) :=
    div2_mod4 g₁.rot.val
  have hb2 : ((g₂.rot.val / 2 : ℕ) : ZMod 2) = (((g₂.rot.val % 4) / 2 : ℕ) : ZMod 2) :=
    div2_mod4 g₂.rot.val
  have hbm : (((mulD g₁ g₂).rot.val / 2 : ℕ) : ZMod 2) =
      ((((mulD g₁ g₂).rot.val % 4) / 2 : ℕ) : ZMod 2) :=
    div2_mod4 (mulD g₁ g₂).rot.val
  have hmod4 : (mulD g₁ g₂).rot.val % 4 =
      if g₁.refl then (g₁.rot.val % 4 + (4 - g₂.rot.val % 4)) % 4
      else (g₁.rot.val % 4 + g₂.rot.val % 4) % 4 := by
    cases hr : g₁.refl
    · simp only [mulD, hr, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_mod_of_dvd _ ⟨k, hk⟩]
      omega
    · simp only [mulD, hr, ↓reduceIte]
      rw [Nat.mod_mod_of_dvd _ ⟨k, hk⟩]
      omega
  simp only [cup11, d1, sub_zero, hxm, hb1, hb2, hbm, hmod4, hx1, hx2, yClass, mulD_refl]
  generalize ha : g₁.rot.val % 4 = a
  generalize hb : g₂.rot.val % 4 = b
  have ha4 : a < 4 := by omega
  have hb4 : b < 4 := by omega
  cases g₁.refl <;> cases g₂.refl <;> interval_cases a <;> interval_cases b <;> decide

end OMA.P_mo_257964_R1_H3

theorem OMA.solution : OMA.R_mo_257964_R1.H3 := by
  intro n hn h4n
  exact ⟨OMA.P_mo_257964_R1_H3.xClass_cocycle hn h4n,
    OMA.P_mo_257964_R1_H3.yClass_cocycle hn,
    ⟨OMA.P_mo_257964_R1_H3.wClass_isCocycle2 hn, OMA.P_mo_257964_R1_H3.sq1_wClass_isCocycle3 hn⟩,
    OMA.P_mo_257964_R1_H3.d2Int_even hn,
    OMA.P_mo_257964_R1_H3.ring_relation_cohom2 h4n⟩
