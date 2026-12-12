import OMAStatements.S_mo_160772
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-
Crux. The two orders of omitting the same vertices give the same face.
∀ (k : ℕ) (i j : Fin (k + 2)), i ≤ j →
  (i.castSucc.succAbove ∘ j.succAbove) =
    (j.succ.succAbove ∘ i.succAbove)
-/

namespace OMA.S_mo_160772

private theorem add_self_zmod_two (a : ZMod 2) : a + a = 0 := by
  have two : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, two, zero_mul]

private theorem neg_zmod_two (a : ZMod 2) : -a = a :=
  neg_eq_iff_add_eq_zero.mpr (add_self_zmod_two a)

private theorem move_addend (a b c : ZMod 2) : a + b = c ↔ b = a + c := by
  constructor
  · intro eq
    rw [← eq, ← add_assoc, add_self_zmod_two, zero_add]
  · intro eq
    rw [eq, ← add_assoc, add_self_zmod_two, zero_add]

private theorem omit_two (k : ℕ) (i j : Fin (k + 2)) (h : i ≤ j) :
    i.castSucc.succAbove ∘ j.succAbove = j.succ.succAbove ∘ i.succAbove := by
  funext t
  apply Fin.ext
  simp only [Function.comp_apply, Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at * <;>
    omega

private theorem coboundary_sq (X : Type) (k : ℕ)
    (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (coboundary c) = 0 := by
  classical
  funext σ
  let term (i : Fin (k + 3)) (j : Fin (k + 2)) :=
    c (σ ∘ (i.succAbove ∘ j.succAbove))
  change (∑ i, ∑ j, term i j) = 0
  have partition (i : Fin (k + 3)) (j : Fin (k + 2)) :
      term i j =
        (if i ≤ j.castSucc then term i j else 0) +
        (if i ≤ j.castSucc then 0 else term i j) := by
    split_ifs <;> simp
  calc
    (∑ i, ∑ j, term i j) =
        ∑ i, ∑ j, ((if i ≤ j.castSucc then term i j else 0) +
          (if i ≤ j.castSucc then 0 else term i j)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => partition i j
    _ = 0 := ?_
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun i => ∑ j, if i ≤ j.castSucc then term i j else 0),
    Fin.sum_univ_succ (fun i => ∑ j, if i ≤ j.castSucc then 0 else term i j)]
  have last_gt (j : Fin (k + 2)) : ¬ Fin.last (k + 2) ≤ j.castSucc := by
    simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc]
    omega
  simp only [last_gt, if_false, zero_le, if_true, Finset.sum_const_zero, add_zero, zero_add]
  have compare (i j : Fin (k + 2)) : ¬ j.succ ≤ i.castSucc ↔ i ≤ j := by
    simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    omega
  have reverse (i j : Fin (k + 2)) :
      (if j.succ ≤ i.castSucc then 0 else term j.succ i) =
        if i ≤ j then term j.succ i else 0 := by
    simp only [← compare, ite_not]
  simp only [Fin.castSucc_le_castSucc_iff, reverse]
  rw [Finset.sum_comm (f := fun j i : Fin (k + 2) => if i ≤ j then term j.succ i else 0)]
  have swap (i j : Fin (k + 2)) :
      (if i ≤ j then term j.succ i else 0) = if i ≤ j then term i.castSucc j else 0 := by
    split_ifs with hij
    · simp only [term, omit_two k i j hij]
    · rfl
  simp only [swap, add_self_zmod_two]

private theorem coboundary_pullback (P X : Type) (k : ℕ) (π : P → X)
    (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (pullback π c) = pullback π (coboundary c) := rfl

private theorem coboundary_add {X : Type} {k : ℕ}
    (a b : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (a + b) = coboundary a + coboundary b := by
  funext σ
  exact Finset.sum_add_distrib

private theorem coboundary_sub {X : Type} {k : ℕ}
    (a b : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (a - b) = coboundary a - coboundary b := by
  funext σ
  exact Finset.sum_sub_distrib _ _

private theorem cons_omit_succ {n : ℕ} {E : Type} (x : E) (σ : Fin (n + 2) → E)
    (i : Fin (n + 2)) :
    Fin.cons x σ ∘ i.succ.succAbove = Fin.cons x (σ ∘ i.succAbove) := by
  funext t
  refine Fin.cases ?_ (fun j => ?_) t
  · simp
  · simp [Fin.succAbove]
    split_ifs <;> rfl

private theorem coboundary_canonTriv (E : Type) (n : ℕ) (x₀ : E)
    (w : (Fin (n + 2) → E) → ZMod 2) (hw : coboundary w = 0) :
    coboundary (canonTriv x₀ w) = w := by
  funext σ
  have h := congrFun hw (Fin.cons x₀ σ)
  change (∑ i : Fin (n + 3), w (Fin.cons x₀ σ ∘ i.succAbove)) = 0 at h
  rw [Fin.sum_univ_succ] at h
  have first : Fin.cons x₀ σ ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp
  simp only [first, cons_omit_succ] at h
  change (∑ i : Fin (n + 2), w (Fin.cons x₀ (σ ∘ i.succAbove))) = w σ
  exact (neg_eq_iff_add_eq_zero.mpr h).symm.trans (neg_zmod_two _)

private theorem section_cocycle (G G' : Type) [Group G] [Group G']
    (ι : ZMod 2 → G') (s : G → G') (w : G → G → ZMod 2)
    (_hzero : ι 0 = 1)
    (hadd : ∀ a b, ι (a + b) = ι a * ι b)
    (hcomm : ∀ a g, ι a * g = g * ι a)
    (hinj : Function.Injective ι)
    (hs : ∀ g h, s g * s h = ι (w g h) * s (g * h)) :
    coboundary (barW2 w) = 0 ∧
      (∀ η : G → ZMod 2,
        (∀ g h, ι (η (g * h)) * s (g * h) = (ι (η g) * s g) * (ι (η h) * s h)) ↔
        (∀ g h, η g + η h + η (g * h) = w g h)) := by
  have central (a : ZMod 2) (g h : G') :
      g * (ι a * h) = ι a * (g * h) := by
    rw [← mul_assoc, ← hcomm a g, mul_assoc]
  have cancel {a b : ZMod 2} (t : G) (h : ι a * s t = ι b * s t) : a = b :=
    hinj (mul_right_cancel h)
  have cocycle (g h t : G) :
      w g h + w (g * h) t = w h t + w g (h * t) := by
    apply cancel (g * (h * t))
    calc
      _ = ι (w g h) * (ι (w (g * h) t) * s ((g * h) * t)) := by
        rw [hadd, mul_assoc, mul_assoc g h t]
      _ = (s g * s h) * s t := by
        rw [← hs (g * h) t, ← mul_assoc, ← hs g h]
      _ = s g * (s h * s t) := mul_assoc _ _ _
      _ = _ := by
        rw [hs h t, central, hs g (h * t), ← mul_assoc, ← hadd]
  constructor
  · funext σ
    let g := (σ 0)⁻¹ * σ 1
    let h := (σ 1)⁻¹ * σ 2
    let t := (σ 2)⁻¹ * σ 3
    have gh : g * h = (σ 0)⁻¹ * σ 2 := by simp [g, h, mul_assoc]
    have ht : h * t = (σ 1)⁻¹ * σ 3 := by simp [h, t, mul_assoc]
    change (∑ i : Fin 4, barW2 w (σ ∘ i.succAbove)) = 0
    rw [Fin.sum_univ_four]
    change w h t + w ((σ 0)⁻¹ * σ 2) t + w g ((σ 1)⁻¹ * σ 3) + w g h = 0
    rw [← gh, ← ht]
    calc
      _ = (w g h + w (g * h) t) + (w h t + w g (h * t)) := by ac_rfl
      _ = 0 := by rw [cocycle, add_self_zmod_two]
  · intro η
    have twist (g h : G) :
        (ι (η g) * s g) * (ι (η h) * s h) =
          ι (η g + η h + w g h) * s (g * h) := by
      calc
        _ = ι (η g) * (s g * (ι (η h) * s h)) := mul_assoc _ _ _
        _ = (ι (η g) * ι (η h)) * (s g * s h) := by rw [central, mul_assoc]
        _ = _ := by rw [← hadd, hs, ← mul_assoc, ← hadd]
    simp only [twist]
    constructor
    · intro eq g h
      exact (move_addend _ _ _).mpr (cancel (g * h) (eq g h))
    · intro eq g h
      exact congrArg (fun a => ι a * s (g * h)) ((move_addend _ _ _).mp (eq g h))

private theorem compare_trivializations (P X : Type) (n : ℕ) (π : P → X)
    (w : (Fin (n + 2) → X) → ZMod 2)
    (F : (Fin (n + 1) → P) → ZMod 2)
    (η : (Fin (n + 1) → X) → ZMod 2)
    (hF : coboundary F = pullback π w) (hη : coboundary η = w) :
    coboundary (pullback π η - F) = 0 ∧
      ((∀ x : X, η (fun _ => x) = 0) →
        ∀ (σ : Fin (n + 1) → P), (∃ x : X, ∀ i, π (σ i) = x) →
          (pullback π η - F) σ = F σ ∧
          signOf ((pullback π η - F) σ) = signOf (F σ)) ∧
      (∀ η₂ : (Fin (n + 1) → X) → ZMod 2, coboundary η₂ = w →
        coboundary (η - η₂) = 0 ∧
        (pullback π η - F) - (pullback π η₂ - F) = pullback π (η - η₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coboundary_sub, coboundary_pullback, hη, hF, sub_self]
  · rintro hzero σ ⟨x, hx⟩
    have hconst : π ∘ σ = fun _ => x := funext hx
    have hvalue : (pullback π η - F) σ = F σ := by
      change η (π ∘ σ) - F σ = F σ
      rw [hconst, hzero, zero_sub, neg_zmod_two]
    exact ⟨hvalue, congrArg signOf hvalue⟩
  · intro η₂ hη₂
    constructor
    · rw [coboundary_sub, hη, hη₂, sub_self]
    · funext σ
      change (η (π ∘ σ) - F σ) - (η₂ (π ∘ σ) - F σ) = η (π ∘ σ) - η₂ (π ∘ σ)
      abel

private theorem add_coboundary (P X : Type) (k : ℕ) (π : P → X)
    (w : (Fin (k + 3) → X) → ZMod 2)
    (F : (Fin (k + 2) → P) → ZMod 2)
    (η : (Fin (k + 2) → X) → ZMod 2)
    (β : (Fin (k + 1) → X) → ZMod 2)
    (_hF : coboundary F = pullback π w) (hη : coboundary η = w) :
    coboundary (η + coboundary β) = w ∧
      pullback π (η + coboundary β) - F =
        (pullback π η - F) + coboundary (pullback π β) := by
  constructor
  · rw [coboundary_add, hη, coboundary_sq, add_zero]
  · rw [coboundary_pullback]
    funext σ
    change (η (π ∘ σ) + coboundary β (π ∘ σ)) - F σ =
      (η (π ∘ σ) - F σ) + coboundary β (π ∘ σ)
    abel

end OMA.S_mo_160772

open OMA.S_mo_160772 in
theorem OMA.solution : type_of% @OMA.S_mo_160772.main := by
  exact ⟨coboundary_sq, coboundary_pullback, coboundary_canonTriv,
    section_cocycle, compare_trivializations, add_coboundary, by decide⟩
