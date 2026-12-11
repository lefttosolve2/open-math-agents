import OMAReductions.R_mo_257964_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

-- Step mo-257964.R1.H4: hypothesis H4 of reduction mo-257964.R1
-- Credit: @ordinarybob

open OMA.S_mo_257964

namespace OMA.P_mo_257964_R1_H4

private lemma zmod2_neg (x : ZMod 2) : -x = x := by
  revert x; decide

private lemma zmod2_sub (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private lemma zmod2_two_mul (x : ZMod 2) : (2 : ZMod 2) * x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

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

private lemma yClass_mulD {n : ℕ} (g₁ g₂ : Dihedral n) :
    yClass (mulD g₁ g₂) = yClass g₁ + yClass g₂ := by
  simp only [yClass, mulD_refl]
  cases g₁.refl <;> cases g₂.refl <;> decide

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

private lemma wInt_cocycle_rel {n : ℕ} (hn : 0 < n) (g₁ g₂ g₃ : Dihedral n) :
    sgn g₂ * wInt g₂ g₃ - sgn g₂ * wInt (mulD g₁ g₂) g₃ +
      wInt g₁ (mulD g₂ g₃) - wInt g₁ g₂ = 0 := by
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
  exact (mul_eq_zero.mp h_prod).resolve_left h_nz

private lemma wClass_cocycle_sum {n : ℕ} (hn : 0 < n) (g₁ g₂ g₃ : Dihedral n) :
    wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃ + wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂ = 0 := by
  have hrel := wInt_cocycle_rel hn g₁ g₂ g₃
  have h2 : d2Int (@mulD n) wClass g₁ g₂ g₃ =
      if g₂.refl then 2 * (wInt g₂ g₃ - wInt (mulD g₁ g₂) g₃) else 0 := by
    rw [d2Int_eq_wInt]
    cases hr2 : g₂.refl
    · simp only [sgn, hr2, Bool.false_eq_true, ↓reduceIte] at hrel ⊢
      omega
    · simp only [sgn, hr2, ↓reduceIte] at hrel ⊢
      omega
  have hcast : ((d2Int (@mulD n) wClass g₁ g₂ g₃ : ℤ) : ZMod 2) = 0 := by
    rw [h2]
    cases g₂.refl
    · simp
    · simp [zmod2_two_mul]
  rw [d2Int_eq_wInt] at hcast
  push_cast at hcast
  simp only [wInt_cast_eq_wClass, zmod2_sub] at hcast
  exact hcast

private lemma sq1_eq_left {n : ℕ} (hn : 0 < n) (g₁ g₂ g₃ : Dihedral n) :
    sq1 (@mulD n) wClass g₁ g₂ g₃ =
      yClass g₂ * (wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃) := by
  have hrel := wInt_cocycle_rel hn g₁ g₂ g₃
  unfold sq1 yClass
  rw [d2Int_eq_wInt]
  cases hr2 : g₂.refl
  · simp only [sgn, hr2, Bool.false_eq_true, ↓reduceIte] at hrel ⊢
    have h0 : wInt g₂ g₃ - wInt (mulD g₁ g₂) g₃ + wInt g₁ (mulD g₂ g₃) - wInt g₁ g₂ = 0 := by omega
    rw [h0]
    simp
  · simp only [sgn, hr2, ↓reduceIte] at hrel ⊢
    have heq : wInt g₂ g₃ - wInt (mulD g₁ g₂) g₃ + wInt g₁ (mulD g₂ g₃) - wInt g₁ g₂ =
        2 * (wInt g₂ g₃ - wInt (mulD g₁ g₂) g₃) := by omega
    rw [heq, Int.mul_ediv_cancel_left _ (by decide), one_mul]
    push_cast
    rw [wInt_cast_eq_wClass, wInt_cast_eq_wClass, zmod2_sub]

private lemma sq1_eq_right {n : ℕ} (hn : 0 < n) (g₁ g₂ g₃ : Dihedral n) :
    sq1 (@mulD n) wClass g₁ g₂ g₃ =
      yClass g₂ * (wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂) := by
  rw [sq1_eq_left hn]
  have hc := wClass_cocycle_sum hn g₁ g₂ g₃
  have heq : wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃ =
      wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂ := by
    have h : wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃ -
        (wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂) = 0 := by
      rw [zmod2_sub]
      calc
        wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃ + (wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂)
          = wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃ + wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂ := by ring
        _ = 0 := hc
    exact sub_eq_zero.mp h
  rw [heq]

private lemma cohom_sq1_cup21 {n : ℕ} (hn : 0 < n) :
    Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (cup21 wClass yClass) := by
  refine ⟨fun a b => wClass a b * yClass b, ?_⟩
  intro g₁ g₂ g₃
  rw [sq1_eq_right hn]
  unfold cup21 d2
  simp only [yClass_mulD, zmod2_sub]
  have hc := wClass_cocycle_sum hn g₁ g₂ g₃
  have h1 : wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃ + wClass g₁ (mulD g₂ g₃) = wClass g₁ g₂ := by
    have := congrArg (· + wClass g₁ g₂) hc
    simpa [add_assoc, zmod2_add_self] using this
  calc
    yClass g₂ * (wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂) + wClass g₁ g₂ * yClass g₃
      = yClass g₂ * (wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂) +
          (wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃ + wClass g₁ (mulD g₂ g₃)) * yClass g₃ := by
            rw [h1]
    _ = wClass g₂ g₃ * yClass g₃ + wClass (mulD g₁ g₂) g₃ * yClass g₃ +
          wClass g₁ (mulD g₂ g₃) * (yClass g₂ + yClass g₃) + wClass g₁ g₂ * yClass g₂ := by
            ring

private lemma cohom_sq1_cup12 {n : ℕ} (hn : 0 < n) :
    Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (cup12 yClass wClass) := by
  refine ⟨fun a b => yClass a * wClass a b, ?_⟩
  intro g₁ g₂ g₃
  rw [sq1_eq_left hn]
  unfold cup12 d2
  simp only [yClass_mulD, zmod2_sub]
  have hc := wClass_cocycle_sum hn g₁ g₂ g₃
  have h1 : wClass (mulD g₁ g₂) g₃ + wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂ = wClass g₂ g₃ := by
    have := congrArg (wClass g₂ g₃ + ·) hc
    have h2 : wClass g₂ g₃ + (wClass g₂ g₃ +
        (wClass (mulD g₁ g₂) g₃ + wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂)) = wClass g₂ g₃ := by
      simpa [add_assoc] using this
    rw [← add_assoc, zmod2_add_self, zero_add] at h2
    exact h2
  calc
    yClass g₂ * (wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃) + yClass g₁ * wClass g₂ g₃
      = yClass g₂ * (wClass g₂ g₃ + wClass (mulD g₁ g₂) g₃) +
          yClass g₁ * (wClass (mulD g₁ g₂) g₃ + wClass g₁ (mulD g₂ g₃) + wClass g₁ g₂) := by
            rw [h1]
    _ = yClass g₂ * wClass g₂ g₃ + (yClass g₁ + yClass g₂) * wClass (mulD g₁ g₂) g₃ +
          yClass g₁ * wClass g₁ (mulD g₂ g₃) + yClass g₁ * wClass g₁ g₂ := by
            ring

private lemma not_cohom_sq1_zero {n : ℕ} (hn : 0 < n) (h4n : 4 ∣ n) :
    ¬ Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (fun _ _ _ => 0) := by
  intro ⟨η, hη⟩
  obtain ⟨η₁, hη₁⟩ := cohom_sq1_cup21 hn
  let θ : Dihedral n → Dihedral n → ZMod 2 := fun u v => η u v - η₁ u v
  have hθ : ∀ g₁ g₂ g₃ : Dihedral n, cup21 wClass yClass g₁ g₂ g₃ = d2 (@mulD n) θ g₁ g₂ g₃ := by
    intro g₁ g₂ g₃
    have h1 := hη g₁ g₂ g₃
    have h2 := hη₁ g₁ g₂ g₃
    simp only [d2, θ]
    have hsub : (sq1 (@mulD n) wClass g₁ g₂ g₃ - 0) -
        (sq1 (@mulD n) wClass g₁ g₂ g₃ - cup21 wClass yClass g₁ g₂ g₃) =
        d2 (@mulD n) η g₁ g₂ g₃ - d2 (@mulD n) η₁ g₁ g₂ g₃ := by
      rw [h1, h2]
    unfold d2 at hsub
    have hlhs : (sq1 (@mulD n) wClass g₁ g₂ g₃ - 0) -
        (sq1 (@mulD n) wClass g₁ g₂ g₃ - cup21 wClass yClass g₁ g₂ g₃) =
        cup21 wClass yClass g₁ g₂ g₃ := by ring
    rw [hlhs] at hsub
    rw [hsub]
    ring
  obtain ⟨k, hk⟩ := h4n
  have hkpos : 0 < k := by omega
  let e : Dihedral n := oneD hn
  let a : Dihedral n := ⟨⟨2 * k, by omega⟩, false⟩
  let b : Dihedral n := genS hn
  let ab : Dihedral n := ⟨⟨2 * k, by omega⟩, true⟩
  have hee : mulD e e = e := by simp [e, mulD, oneD]
  have heb : mulD e b = b := by simp [e, b, mulD, oneD, genS]
  have hbe : mulD b e = b := by simp [e, b, mulD, oneD, genS]
  have haa : mulD a a = e := by
    simp only [a, e, mulD, oneD, Bool.false_eq_true, ↓reduceIte, Dihedral.mk.injEq, Fin.mk.injEq,
      and_true]
    have hsum : 2 * k + 2 * k = n := by omega
    rw [hsum, Nat.mod_self]
  have hab : mulD a b = ab := by
    simp only [a, b, ab, mulD, genS, Bool.false_eq_true, ↓reduceIte, Dihedral.mk.injEq,
      Fin.mk.injEq, and_true]
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hba : mulD b a = ab := by
    simp only [a, b, ab, mulD, genS, ↓reduceIte, Bool.not_false, Dihedral.mk.injEq, Fin.mk.injEq,
      and_true]
    have hsub : 0 + (n - 2 * k) = 2 * k := by omega
    rw [hsub, Nat.mod_eq_of_lt (by omega)]
  have hinv_zero :
      d2 (@mulD n) θ a a b + d2 (@mulD n) θ a b a + d2 (@mulD n) θ b a a +
      d2 (@mulD n) θ e e b + d2 (@mulD n) θ b e e = 0 := by
    unfold d2
    rw [haa, hab, hba, hee, heb, hbe]
    simp only [zmod2_sub]
    have hsum :
        (θ a b + θ e b + θ a ab + θ a a) +
        (θ b a + θ ab a + θ a ab + θ a b) +
        (θ a a + θ ab a + θ b e + θ b a) +
        (θ e b + θ e b + θ e b + θ e e) +
        (θ e e + θ b e + θ b e + θ b e) =
        2 * (θ a b + θ a ab + θ a a + θ b a + θ ab a + θ e e + 2 * θ e b + 2 * θ b e) := by ring
    rw [hsum, zmod2_two_mul]
  have hinv_one :
      cup21 wClass yClass a a b + cup21 wClass yClass a b a + cup21 wClass yClass b a a +
      cup21 wClass yClass e e b + cup21 wClass yClass b e e = 1 := by
    have h1 : cup21 wClass yClass a a b = 1 := by
      unfold cup21 wClass yClass
      simp only [a, b, genS, Bool.false_eq_true, ↓reduceIte]
      have hle : n ≤ 2 * k + 2 * k := by omega
      simp [hle]
    have h2 : cup21 wClass yClass a b a = 0 := by
      simp [cup21, yClass, a]
    have h3 : cup21 wClass yClass b a a = 0 := by
      simp [cup21, yClass, a]
    have h4 : cup21 wClass yClass e e b = 0 := by
      unfold cup21 wClass yClass
      simp only [e, b, oneD, genS, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (n ≤ 0 + 0) := by omega
      simp [hnot]
    have h5 : cup21 wClass yClass b e e = 0 := by
      simp [cup21, yClass, e, oneD]
    rw [h1, h2, h3, h4, h5]
    simp
  rw [← hθ, ← hθ, ← hθ, ← hθ, ← hθ] at hinv_zero
  rw [hinv_one] at hinv_zero
  exact (by decide : (1 : ZMod 2) ≠ 0) hinv_zero

private lemma not_cohom_sq1_guess {n : ℕ} (hn : 0 < n) (h4n : 4 ∣ n) :
    ¬ Cohom3 (@mulD n) (sq1 (@mulD n) wClass)
      (fun g₁ g₂ g₃ => cup21 wClass xClass g₁ g₂ g₃ + cup21 wClass yClass g₁ g₂ g₃) := by
  intro ⟨η, hη⟩
  obtain ⟨η₁, hη₁⟩ := cohom_sq1_cup21 hn
  let θ : Dihedral n → Dihedral n → ZMod 2 := fun u v => η₁ u v - η u v
  have hθ : ∀ g₁ g₂ g₃ : Dihedral n, cup21 wClass xClass g₁ g₂ g₃ = d2 (@mulD n) θ g₁ g₂ g₃ := by
    intro g₁ g₂ g₃
    have h1 := hη₁ g₁ g₂ g₃
    have h2 := hη g₁ g₂ g₃
    have hsub : (sq1 (@mulD n) wClass g₁ g₂ g₃ - cup21 wClass yClass g₁ g₂ g₃) -
        (sq1 (@mulD n) wClass g₁ g₂ g₃ -
          (cup21 wClass xClass g₁ g₂ g₃ + cup21 wClass yClass g₁ g₂ g₃)) =
        d2 (@mulD n) η₁ g₁ g₂ g₃ - d2 (@mulD n) η g₁ g₂ g₃ := by
      rw [h1, h2]
    have hlhs : (sq1 (@mulD n) wClass g₁ g₂ g₃ - cup21 wClass yClass g₁ g₂ g₃) -
        (sq1 (@mulD n) wClass g₁ g₂ g₃ -
          (cup21 wClass xClass g₁ g₂ g₃ + cup21 wClass yClass g₁ g₂ g₃)) =
        cup21 wClass xClass g₁ g₂ g₃ := by ring
    rw [hlhs] at hsub
    rw [hsub]
    unfold d2
    simp only [θ]
    ring
  let rotE : ℕ → Dihedral n := fun i => ⟨⟨i % n, Nat.mod_lt _ hn⟩, false⟩
  let r : Dihedral n := rotE 1
  have hmul_l : ∀ i : ℕ, mulD r (rotE i) = rotE (i + 1) := by
    intro i
    simp only [r, rotE, mulD, Bool.false_eq_true, ↓reduceIte, Dihedral.mk.injEq, Fin.mk.injEq,
      and_true]
    rw [← Nat.add_mod, Nat.add_comm]
  have hmul_r : ∀ i : ℕ, mulD (rotE i) r = rotE (i + 1) := by
    intro i
    simp only [r, rotE, mulD, Bool.false_eq_true, ↓reduceIte, Dihedral.mk.injEq, Fin.mk.injEq,
      and_true]
    rw [← Nat.add_mod]
  have hrot_n : rotE n = rotE 0 := by
    simp [rotE]
  have hsum_zero : ∑ i ∈ Finset.range n, d2 (@mulD n) θ r (rotE i) r = 0 := by
    have hterm : ∀ i : ℕ, d2 (@mulD n) θ r (rotE i) r =
        (θ (rotE i) r - θ (rotE (i + 1)) r) + (θ r (rotE (i + 1)) - θ r (rotE i)) := by
      intro i
      unfold d2
      rw [hmul_l, hmul_r]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun i => θ (rotE i) r),
        Finset.sum_range_sub (fun i => θ r (rotE i)), hrot_n]
    simp
  have h4le : 4 ≤ n := Nat.le_of_dvd hn h4n
  have hxr : xClass r = 1 := by
    unfold xClass
    simp only [r, rotE]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  have hsum_one : ∑ i ∈ Finset.range n, cup21 wClass xClass r (rotE i) r = 1 := by
    rw [Finset.sum_eq_single (n - 1)]
    · unfold cup21 wClass
      rw [hxr, mul_one]
      simp only [r, rotE, Bool.false_eq_true, ↓reduceIte]
      exact if_pos (by
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        omega)
    · intro i hi hne
      have hilt : i < n := Finset.mem_range.mp hi
      unfold cup21 wClass
      rw [hxr, mul_one]
      simp only [r, rotE, Bool.false_eq_true, ↓reduceIte]
      exact if_neg (by
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hilt]
        omega)
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  simp_rw [← hθ] at hsum_zero
  rw [hsum_one] at hsum_zero
  exact (by decide : (1 : ZMod 2) ≠ 0) hsum_zero

end OMA.P_mo_257964_R1_H4

theorem OMA.solution : OMA.R_mo_257964_R1.H4 := by
  intro n hn h4n
  exact ⟨OMA.P_mo_257964_R1_H4.cohom_sq1_cup21 hn,
    OMA.P_mo_257964_R1_H4.cohom_sq1_cup12 hn,
    OMA.P_mo_257964_R1_H4.not_cohom_sq1_zero hn h4n,
    OMA.P_mo_257964_R1_H4.not_cohom_sq1_guess hn h4n⟩
