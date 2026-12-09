import OMAStatements.S_mo_509005
import Mathlib.Tactic

open OMA.S_mo_509005

namespace OMA.P_mo_509005

lemma platonic (p q V E F : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (he : 1 ≤ E) (heu : V + F = E + 2)
    (hf : p * F = 2 * E) (hv : q * V = 2 * E) :
    IsPlatonicSchlafli p q ∧ (p = 3 → q = 5 → V = 12 ∧ E = 30 ∧ F = 20) := by
  have hV := Nat.mul_le_mul_right V hq
  have hF := Nat.mul_le_mul_right F hp
  have hp5 : p ≤ 5 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right F (show 6 ≤ p by omega)
    omega
  have hq5 : q ≤ 5 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right V (show 6 ≤ q by omega)
    omega
  have hor : p = 3 ∨ q = 3 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right F (show 4 ≤ p by omega)
    have hh' := Nat.mul_le_mul_right V (show 4 ≤ q by omega)
    omega
  constructor
  · unfold IsPlatonicSchlafli
    omega
  · intro hp' hq'
    subst p
    subst q
    omega

lemma strip_le (L : List Sign) : (stripZeros L).length ≤ L.length := by
  induction L with
  | nil => simp [stripZeros]
  | cons a xs ih =>
    cases a <;> simp [stripZeros] <;> omega

lemma lin_le (a : Sign) (xs : List Sign) : linChanges (a :: xs) ≤ xs.length := by
  induction xs generalizing a with
  | nil => simp [linChanges]
  | cons b bs ih =>
    simp only [linChanges, List.length_cons]
    have h := ih b
    split <;> omega

lemma cyclic_le (L : List Sign) : cyclicChanges L ≤ L.length := by
  have h := strip_le L
  unfold cyclicChanges
  generalize stripZeros L = S at *
  cases S with
  | nil => simp
  | cons a xs =>
    have hh := lin_le a xs
    simp only [List.length_cons] at h
    change linChanges (a :: xs) + (if a = (a :: xs).getLast (List.cons_ne_nil a xs) then 0 else 1) ≤ L.length
    split <;> omega

lemma short_le (L : List Sign) (h : L.length ≤ 3) : cyclicChanges L ≤ 2 := by
  cases L with
  | nil => decide
  | cons a xs =>
    cases xs with
    | nil => cases a <;> decide
    | cons b ys =>
      cases ys with
      | nil => cases a <;> cases b <;> decide
      | cons c zs =>
        cases zs with
        | nil => cases a <;> cases b <;> cases c <;> decide
        | cons d ws => simp at h; omega

lemma long_le (L : List Sign) (h : 3 ≤ L.length) :
    cyclicChanges L ≤ 2 * (L.length - 2) := by
  by_cases hs : L.length ≤ 3
  · have hh := short_le L hs
    omega
  · have hh := cyclic_le L
    omega

lemma sum_bound (n : Nat) (f g : Fin n → Nat) (a b c : Nat)
    (h : ∀ i, a * f i + b ≤ c * g i) :
    a * sumFin n f + b * n ≤ c * sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    have h0 := h ⟨0, Nat.zero_lt_succ n⟩
    have hs := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    simp only [sumFin, Nat.mul_add, Nat.succ_eq_add_one, Nat.mul_one]
    omega

lemma model (E Angle : Type) (M : CauchyPolyhedronModel E Angle) :
    M.nv = 0 ∧ (∀ e : E, M.θ e = M.θ₀) ∧ (∀ e₁ e₂ : E, M.θ e₁ = M.θ e₂) := by
  have hV := sum_bound M.nv (fun _ => 0) (fun v => cyclicChanges (M.vSigns v))
    0 4 1 (by intro v; simpa using M.cauchy_arm_lemma v)
  have hF := sum_bound M.nf (fun f => cyclicChanges (M.fSigns f))
    (fun f => (M.fSigns f).length) 1 4 2 (by
      intro f
      have h := long_le (M.fSigns f) (M.face_deg_ge_three f)
      have hh := M.face_deg_ge_three f
      omega)
  have hnv : M.nv = 0 := by
    by_contra! h
    have he := M.euler_active (by omega)
    have hc := M.corner_duality
    have hh := M.handshaking
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hV hF
    omega
  have htheta (e : E) : M.θ e = M.θ₀ := by
    apply (M.zero_iff_eq e).mp
    by_contra! h
    have hh := M.nonzero_implies_active ⟨e, h⟩
    omega
  exact ⟨hnv, htheta, fun e₁ e₂ => (htheta e₁).trans (htheta e₂).symm⟩

end OMA.P_mo_509005

open OMA.P_mo_509005

theorem OMA.solution : type_of% @OMA.S_mo_509005.main := by
  exact ⟨platonic, short_le, long_le, model⟩
