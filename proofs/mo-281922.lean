import OMAStatements.S_mo_281922
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_281922

namespace OMA.P_mo_281922

variable {F G : Type} [Field F] [Field G]

theorem inv_val (v : DiscreteVal F) {a : F} (ha : a ≠ 0) :
    v.val a⁻¹ = -v.val a := by
  have h := v.val_mul a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, v.val_one] at h
  omega

theorem pow_val (v : DiscreteVal F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    v.val (a ^ n) = n * v.val a := by
  induction n with
  | zero => simp [v.val_one]
  | succ n ih =>
    rw [pow_succ, v.val_mul _ _ (pow_ne_zero _ ha) ha, ih, Nat.cast_succ, add_mul, one_mul]

theorem add_bound (v : DiscreteVal F) (n k : ℤ) {a b : F}
    (ha : a = 0 ∨ n ≤ 2 * v.val a + k) (hb : b = 0 ∨ n ≤ 2 * v.val b + k) :
    a + b = 0 ∨ n ≤ 2 * v.val (a + b) + k := by
  by_cases az : a = 0
  · simpa [az] using hb
  by_cases bz : b = 0
  · simpa [bz] using ha
  by_cases cz : a + b = 0
  · exact Or.inl cz
  have h := v.val_add_ge a b az bz cz
  have h₁ := ha.resolve_left az
  have h₂ := hb.resolve_left bz
  exact Or.inr (by omega)

theorem add_of_lt (v : DiscreteVal F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : v.val a < v.val b) : a + b ≠ 0 ∧ v.val (a + b) = v.val a := by
  have hc : a + b ≠ 0 := by
    intro hz
    have he : a = -b := eq_neg_of_add_eq_zero_left hz
    rw [he, v.val_neg] at h
    exact (lt_irrefl _ h)
  have h₁ := v.val_add_ge a b ha hb hc
  have h₂ := v.val_add_ge (a + b) (-b) hc (neg_ne_zero.mpr hb) (by simpa using ha)
  simp only [add_neg_cancel_right, v.val_neg] at h₂
  exact ⟨hc, by omega⟩

theorem norm_bounds (v : DiscreteVal F) (x : QuadExt F) (hx : x ≠ (0, 0)) :
    quadNorm v.pi x ≠ 0 ∧ ∀ n : ℤ, n ≤ ramVal v x ↔
      (x.1 = 0 ∨ n ≤ 2 * v.val x.1) ∧ (x.2 = 0 ∨ n ≤ 2 * v.val x.2 + 1) := by
  rcases x with ⟨a, b⟩
  simp only [quadNorm, ramVal, Prod.fst, Prod.snd, mul_assoc]
  have hv (hb : b ≠ 0) : v.val (-(v.pi * (b * b))) = 2 * v.val b + 1 := by
    rw [v.val_neg, v.val_mul _ _ v.pi_ne_zero (mul_ne_zero hb hb), v.val_pi,
      v.val_mul _ _ hb hb]
    omega
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by simpa using hx
    refine ⟨by simpa using mul_ne_zero v.pi_ne_zero (mul_ne_zero hb hb), ?_⟩
    intro n
    simpa [ramVal, quadNorm, hb, hv hb]
  have hv' : v.val (a * a) = 2 * v.val a := by rw [v.val_mul _ _ ha ha]; omega
  by_cases hb : b = 0
  · subst b
    exact ⟨by simpa using mul_ne_zero ha ha, fun n => by simp [ramVal, quadNorm, ha, hv']⟩
  simp only [sub_eq_add_neg]
  have hb' : -(v.pi * (b * b)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero v.pi_ne_zero (mul_ne_zero hb hb))
  rcases lt_or_gt_of_ne (show v.val (a * a) ≠ v.val (-(v.pi * (b * b))) by rw [hv hb, hv']; omega) with h | h
  · obtain ⟨hn, he⟩ := add_of_lt v (mul_ne_zero ha ha) hb' h
    rw [hv hb, hv'] at h
    rw [hv'] at he
    exact ⟨hn, fun n => by simp only [ramVal, quadNorm, sub_eq_add_neg, he, ha, hb, false_or]; omega⟩
  · obtain ⟨hn, he⟩ := add_of_lt v hb' (mul_ne_zero ha ha) h
    rw [add_comm] at hn he
    rw [hv hb, hv'] at h
    rw [hv hb] at he
    exact ⟨hn, fun n => by simp only [ramVal, quadNorm, sub_eq_add_neg, he, ha, hb, false_or]; omega⟩

theorem hom_cases (v : DiscreteVal F) (w : DiscreteVal G) (i : DVRMorphism v w)
    (p : CounterexampleHom v w i) :
    (∀ a r, InDVR v r → p.toFun a r = i.toFun r) ∨
    (∀ a r, InDVR v r → p.toFun a r = p.toFun a 0) := by
  have z : InDVR v 0 := Or.inl rfl
  have h := p.map_mul (1, 0) (1, 0) 0 0 z z
  simp [quadMul] at h
  have e := mul_eq_zero.mp (show p.toFun (1, 0) 0 * (p.toFun (1, 0) 0 - 1) = 0 by
    rw [mul_sub, mul_one, ← h, sub_self])
  rcases e with e | e
  · left
    intro a r hr
    have hzero (b : QuadExt F) : p.toFun b 0 = 0 := by
      simpa [quadMul, e] using p.map_mul b (1, 0) 0 0 z z
    have h₂ := p.map_add a (0, 0) 0 r z hr
    have h₃ := p.map_add (quadEmbed r) (0, 0) 0 r z hr
    have he : p.toFun (0, 0) r = i.toFun r := by
      have hd : p.toFun (r, 0) r = i.toFun r := p.compat_base r hr
      simpa [quadAdd, quadEmbed, hzero, hd] using h₃.symm
    simpa [quadAdd, hzero, he] using h₂
  · right
    have e' := sub_eq_zero.mp e
    intro a r hr
    have h₁ := p.map_mul (1, 0) (0, 0) 0 r z hr
    have h₂ := p.map_add a (0, 0) 0 r z hr
    simp [quadMul, i.map_zero, show p.toFun (0, 0) 0 = 0 from p.compat_base 0 z |>.trans i.map_zero, e'] at h₁
    simpa [quadAdd, ← h₁] using h₂

theorem lift_tests (v : DiscreteVal F) (w : DiscreteVal G) (i : DVRMorphism v w)
    (p : CounterexampleHom v w i) :
    (i.toFun v.pi ≠ 0 → w.val (i.toFun v.pi) = 0 → LiftsToDVR p) ∧
    ((i.toFun v.pi = 0 ∨ (i.toFun v.pi ≠ 0 ∧ w.val (i.toFun v.pi) = 1)) →
      (∀ a r, InDVR v r → p.toFun a r = i.toFun r) ∧ LiftsToDVR p) := by
  rcases hom_cases v w i p with h | h
  · have lift : LiftsToDVR p := fun a r hr => h a r hr ▸ i.maps_to_dvr r hr
    exact ⟨fun _ _ => lift, fun _ => ⟨h, lift⟩⟩
  have z : InDVR v 0 := Or.inl rfl
  have o : InDVR v 1 := Or.inr (by rw [v.val_one])
  have pp : InDVR v v.pi := Or.inr (by rw [v.val_pi]; decide)
  let f := fun a => p.toFun a 0
  have base r (hr : InDVR v r) : f (quadEmbed r) = i.toFun r :=
    (h _ _ hr).symm.trans (p.compat_base r hr)
  have fm a b : f (quadMul v.pi a b) = f a * f b := by
    simpa [f] using p.map_mul a b 0 0 z z
  have fz : f (0, 0) = 0 := (base 0 z).trans i.map_zero
  have fo : f (1, 0) = 1 := (base 1 o).trans i.map_one
  have ft : f quadT * f quadT = i.toFun v.pi := by
    rw [← fm, ← base _ pp]
    congr 1
    simp [quadMul, quadT, quadEmbed]
  constructor
  · intro hp hv a r hr
    have ftz : f quadT ≠ 0 := by intro hz; simp [hz] at ft; exact hp ft.symm
    have htv : w.val (f quadT) = 0 := by
      have he := w.val_mul _ _ ftz ftz
      rw [ft, hv] at he
      omega
    have scalar (x : F) : InDVR w (f (quadEmbed x)) := by
      by_cases hx : InDVR v x
      · rw [base _ hx]
        exact i.maps_to_dvr _ hx
      have xz : x ≠ 0 := fun e => hx (Or.inl e)
      have xv : v.val x < 0 := lt_of_not_ge (fun e => hx (Or.inr e))
      let n := (-v.val x).toNat
      have hpv : v.val (v.pi ^ n) = n := by rw [pow_val v v.pi_ne_zero, v.val_pi, mul_one]
      have hn : (n : ℤ) = -v.val x := Int.toNat_of_nonneg (by omega)
      have hy : InDVR v (x * v.pi ^ n) := Or.inr (by rw [v.val_mul _ _ xz (pow_ne_zero _ v.pi_ne_zero), hpv, hn]; omega)
      have hf (k : ℕ) : f (quadEmbed (v.pi ^ k)) = i.toFun v.pi ^ k := by
        induction k with
        | zero => simpa [quadEmbed] using fo
        | succ k ih =>
          rw [pow_succ, pow_succ, ← ih, ← base _ pp, ← fm]
          simp [quadMul, quadEmbed]
      have eqm : f (quadEmbed (x * v.pi ^ n)) = f (quadEmbed x) * i.toFun v.pi ^ n := by
        rw [← hf, ← fm]
        simp [quadMul, quadEmbed]
      have hh := i.maps_to_dvr _ hy
      rw [← base _ hy, eqm] at hh
      by_cases hz : f (quadEmbed x) = 0
      · exact Or.inl hz
      refine Or.inr ?_
      have hl := hh.resolve_left (mul_ne_zero hz (pow_ne_zero _ hp))
      rwa [w.val_mul _ _ hz (pow_ne_zero _ hp), pow_val w hp, hv, mul_zero, add_zero] at hl
    have hb : InDVR w (f (quadEmbed a.2) * f quadT) := by
      rcases scalar a.2 with hz | hv'
      · exact Or.inl (by simp [hz])
      by_cases hz : f (quadEmbed a.2) = 0
      · exact Or.inl (by simp [hz])
      exact Or.inr (by rwa [w.val_mul _ _ hz ftz, htv, add_zero])
    have he : f a = f (quadEmbed a.1) + f (quadEmbed a.2) * f quadT := by
      rw [← fm]
      simpa [f, quadAdd, quadMul, quadEmbed, quadT] using
        p.map_add (quadEmbed a.1) (quadMul v.pi (quadEmbed a.2) quadT) 0 0 z z
    rw [h _ _ hr, show p.toFun a 0 = f a from rfl, he]
    simpa [InDVR] using add_bound w 0 0
      (a := f (quadEmbed a.1)) (b := f (quadEmbed a.2) * f quadT)
      ((scalar a.1).imp_right (by omega)) (hb.imp_right (by omega))
  · intro ht
    exfalso
    rcases ht with hp | ⟨hp, hv⟩
    · have hf := fm (quadEmbed v.pi) (quadEmbed v.pi⁻¹)
      have he : quadMul v.pi (quadEmbed v.pi) (quadEmbed v.pi⁻¹) = (1, 0) := by
        simp [quadMul, quadEmbed, mul_inv_cancel₀ v.pi_ne_zero]
      rw [he, fo, base _ pp, hp, zero_mul] at hf
      exact one_ne_zero hf
    · have hz : f quadT ≠ 0 := by intro hz; simp [hz] at ft; exact hp ft.symm
      have he := w.val_mul _ _ hz hz
      rw [ft, hv] at he
      omega

end OMA.P_mo_281922

open OMA.P_mo_281922

theorem OMA.solution : type_of% @OMA.S_mo_281922.main := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨⟨⟨padicValRat 3, 3, by decide, ?_, padicValRat.one, padicValRat.neg,
    fun _ _ => padicValRat.mul, fun _ _ _ _ => padicValRat.min_le_padicValRat_add⟩, rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact padicValRat.self (by decide)
  · intro F _ v
    refine ⟨by simp [quadMul, quadT, quadEmbed], fun x hx => ?_⟩
    have hn := (norm_bounds v x hx).1
    refine ⟨hn, Prod.ext ?_ ?_⟩
    · simp only [quadMul, quadInv]
      field_simp [hn]
      unfold quadNorm
      ring
    · simp only [quadMul, quadInv, div_eq_mul_inv]
      ring
  · intro F G _ _ v w i p
    exact (lift_tests v w i p).1
  · intro F G _ _ v w i p h
    exact (lift_tests v w i p).2 (Or.inl h)
  · intro F G _ _ v w i p h h'
    exact (lift_tests v w i p).2 (Or.inr ⟨h, h'⟩)
  · intro F _ v
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [ramVal, quadNorm, quadT, v.val_neg, v.val_pi]
    · simp [ramVal, quadNorm, quadEmbed, v.val_mul _ _ v.pi_ne_zero v.pi_ne_zero, v.val_pi]
    · intro x y hx hy
      have he : quadNorm v.pi (quadMul v.pi x y) = quadNorm v.pi x * quadNorm v.pi y := by
        simp only [quadNorm, quadMul]
        ring
      exact (congrArg v.val he).trans (v.val_mul _ _ (norm_bounds v x hx).1 (norm_bounds v y hy).1)
    · intro x y hx hy hz
      let n := min (ramVal v x) (ramVal v y)
      have hx' := ((norm_bounds v x hx).2 n).mp (min_le_left _ _)
      have hy' := ((norm_bounds v y hy).2 n).mp (min_le_right _ _)
      exact ((norm_bounds v _ hz).2 n).mpr ⟨by simpa [quadAdd] using add_bound v n 0 (by simpa using hx'.1) (by simpa using hy'.1),
        add_bound v n 1 hx'.2 hy'.2⟩
    · simp [ramVal, quadNorm, quadEmbed, v.val_mul _ _ (inv_ne_zero v.pi_ne_zero)
        (inv_ne_zero v.pi_ne_zero), inv_val v v.pi_ne_zero, v.val_pi]
