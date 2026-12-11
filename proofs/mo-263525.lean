import OMAStatements.S_mo_263525
import Mathlib

open OMA.S_mo_263525

namespace OMA.P_mo_263525

lemma cancel_left (A : AbGroup) (a b c : A.carrier)
    (h : A.add a b = A.add a c) : b = c := by
  have h' := congrArg (A.add (A.neg a)) h
  simpa only [← A.add_assoc, A.add_comm (A.neg a) a,
    A.add_neg, A.zero_add] using h'

lemma hom_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  apply cancel_left B (f.toFun A.zero)
  rw [B.add_zero, ← f.map_add, A.zero_add]

lemma pushpull {Z E X T : AbGroup} (D : BlowupZeroCycleData Z E X T)
    (y : T.carrier) : D.piPull.toFun (D.piPush.toFun y) = y := by
  obtain ⟨e, x, rfl⟩ := D.beta_surj y
  let a := D.iPush.toFun (D.gPush.toFun e)
  have hz : T.add (D.jPush.toFun e) (D.piPull.toFun (X.neg a)) = T.zero :=
    (D.beta_ker _ _).mpr ⟨D.gPush.toFun e, (D.phi_gPush e).symm, rfl⟩
  have hj : D.jPush.toFun e = D.piPull.toFun a := by
    have h := congrArg (fun b => T.add b (D.piPull.toFun a)) hz
    change T.add (T.add (D.jPush.toFun e) (D.piPull.toFun (X.neg a)))
      (D.piPull.toFun a) = T.add T.zero (D.piPull.toFun a) at h
    rw [T.add_assoc, ← D.piPull.map_add, X.add_comm (X.neg a) a,
      X.add_neg, hom_zero, T.add_zero, T.zero_add] at h
    exact h
  rw [D.piPush.map_add, D.piPush_jPush, D.piPush_piPull,
    D.piPull.map_add, hj]

lemma cone_normal {P : Type} (v : P) (c : ZeroCycle P) :
    ConeRatEquiv v c [(cycleDeg c, v)] := by
  induction c with
  | nil => exact .symm (.zero_term [])
  | cons term rest ih =>
    obtain ⟨m, p⟩ := term
    exact .trans (.ruling m p rest)
      (.trans (.cons_congr (m, v) ih) (.merge m (cycleDeg rest) []))

lemma cone_deg {P : Type} {v : P} {c1 c2 : ZeroCycle P}
    (h : ConeRatEquiv v c1 c2) : cycleDeg c1 = cycleDeg c2 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | ruling => rfl
  | merge => simp only [cycleDeg, Int.add_assoc]
  | cons_congr term _ ih =>
    cases term
    simp only [cycleDeg, ih]
  | zero_term => simp only [cycleDeg, Int.zero_add]

lemma genus_pos (d : Nat) (hd : 3 ≤ d) : 1 ≤ planeCurveGenus d := by
  have hm : 2 ≤ (d - 1) * (d - 2) :=
    Nat.mul_le_mul (show 2 ≤ d - 1 by omega) (show 1 ≤ d - 2 by omega)
  unfold planeCurveGenus
  omega

lemma genus_zero (d : Nat) (hd : d = 1 ∨ d = 2) : planeCurveGenus d = 0 := by
  rcases hd with rfl | rfl <;> decide

lemma torsion (g : Nat) (hg : 1 ≤ g) :
    ∃ t : Int × (Fin (2 * g) → Bool),
      t ≠ pic2TorsionZero g ∧ t.1 = 0 ∧
      pic2TorsionAdd g t t = pic2TorsionZero g := by
  let t : Int × (Fin (2 * g) → Bool) := (0, fun _ => true)
  refine ⟨t, ?_, rfl, ?_⟩
  · intro h
    let i : Fin (2 * g) := ⟨0, by omega⟩
    have hh := congrArg (fun p : Int × (Fin (2 * g) → Bool) => p.2 i) h
    simp [t, pic2TorsionZero] at hh
  · rfl

lemma no_embed (g : Nat) (hg : 1 ≤ g) :
    ¬ ∃ f : (Int × (Fin (2 * g) → Bool)) → Int,
      (∀ x y, f (pic2TorsionAdd g x y) = f x + f y) ∧
      (∀ x y, f x = f y → x = y) := by
  rintro ⟨f, hadd, hinj⟩
  obtain ⟨t, ht, _, htt⟩ := torsion g hg
  have h0 := hadd (pic2TorsionZero g) (pic2TorsionZero g)
  change f (pic2TorsionZero g) = f (pic2TorsionZero g) + f (pic2TorsionZero g) at h0
  have ht' := hadd t t
  rw [htt] at ht'
  exact ht (hinj _ _ (by omega))

end OMA.P_mo_263525

open OMA.P_mo_263525

theorem OMA.solution : type_of% @OMA.S_mo_263525.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, genus_pos⟩, ⟨?_, ?_⟩⟩
  · intro Z E X T D
    refine ⟨D.piPush_piPull, pushpull D, ?_, ?_⟩
    · intro x1 x2 h
      simpa only [D.piPush_piPull] using congrArg D.piPush.toFun h
    · intro y
      exact ⟨D.piPush.toFun y, pushpull D y⟩
  · intros
    omega
  · intros
    omega
  · intro P v
    refine ⟨cone_normal v, ?_⟩
    intro c1 c2
    constructor
    · exact cone_deg
    · intro h
      exact .trans (cone_normal v c1) (h.symm ▸ (cone_normal v c2).symm)
  · intro d hd
    refine ⟨?_, genus_zero d⟩
    intro hz
    by_contra h
    have hp := genus_pos d (by omega)
    omega
  · intro d hd
    exact ⟨no_embed _ (genus_pos d hd), torsion _ (genus_pos d hd)⟩
  · intro d hd
    have hg := genus_zero d hd
    constructor
    · intro x y h
      apply Prod.ext h
      funext i
      have hi := i.isLt
      omega
    · intro m
      exact ⟨(m, fun _ => false), rfl⟩
