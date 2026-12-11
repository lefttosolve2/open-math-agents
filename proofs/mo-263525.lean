-- Upstream: statements/mo-263525.lean (declaration OMA.S_mo_263525.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_263525
import Mathlib

open OMA.S_mo_263525

namespace SB263525

lemma idem_zero (G : AbGroup) {a : G.carrier} (h : G.add a a = a) : a = G.zero := by
  calc a = G.add a G.zero := (G.add_zero a).symm
    _ = G.add a (G.add a (G.neg a)) := by rw [G.add_neg]
    _ = G.add (G.add a a) (G.neg a) := (G.add_assoc _ _ _).symm
    _ = G.zero := by rw [h, G.add_neg]

lemma hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero :=
  idem_zero B (by rw [← f.map_add, A.zero_add])

lemma hom_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun a) (f.toFun (A.neg a)) = B.zero := by
    rw [← f.map_add, A.add_neg, hom_zero]
  calc f.toFun (A.neg a) = B.add B.zero (f.toFun (A.neg a)) := (B.zero_add _).symm
    _ = B.add (B.add (B.neg (f.toFun a)) (f.toFun a)) (f.toFun (A.neg a)) := by
        rw [B.add_comm (B.neg _), B.add_neg]
    _ = B.add (B.neg (f.toFun a)) (B.add (f.toFun a) (f.toFun (A.neg a))) := B.add_assoc _ _ _
    _ = B.neg (f.toFun a) := by rw [h, B.add_zero]

lemma eq_of_sub (G : AbGroup) {u w : G.carrier} (h : G.add u (G.neg w) = G.zero) : u = w := by
  calc u = G.add u G.zero := (G.add_zero u).symm
    _ = G.add u (G.add (G.neg w) w) := by rw [G.add_comm (G.neg w), G.add_neg]
    _ = G.add (G.add u (G.neg w)) w := (G.add_assoc _ _ _).symm
    _ = w := by rw [h, G.zero_add]

lemma part1 (CHZ CHE CHX CHXt : AbGroup) (D : BlowupZeroCycleData CHZ CHE CHX CHXt) :
    (∀ x, D.piPush.toFun (D.piPull.toFun x) = x) ∧
    (∀ y, D.piPull.toFun (D.piPush.toFun y) = y) ∧
    (∀ x1 x2, D.piPull.toFun x1 = D.piPull.toFun x2 → x1 = x2) ∧
    (∀ y, ∃ x, D.piPull.toFun x = y) := by
  have key : ∀ z, D.jPush.toFun (D.phi.toFun z) = D.piPull.toFun (D.iPush.toFun z) := by
    intro z
    have h := (D.beta_ker (D.phi.toFun z) (CHX.neg (D.iPush.toFun z))).2 ⟨z, rfl, rfl⟩
    rw [hom_neg] at h
    exact eq_of_sub CHXt h
  have sec : ∀ y, D.piPull.toFun (D.piPush.toFun y) = y := by
    intro y
    obtain ⟨e, x, rfl⟩ := D.beta_surj y
    rw [D.piPush.map_add, D.piPush_jPush, D.piPush_piPull, D.piPull.map_add, ← key, D.phi_gPush]
  refine ⟨D.piPush_piPull, sec, ?_, ?_⟩
  · intro x1 x2 h
    rw [← D.piPush_piPull x1, h, D.piPush_piPull]
  · intro y
    exact ⟨_, sec y⟩

lemma deg_inv {P : Type} {v : P} {c1 c2 : ZeroCycle P} (h : ConeRatEquiv v c1 c2) :
    cycleDeg c1 = cycleDeg c2 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | ruling => simp [cycleDeg]
  | merge m1 m2 rest => simp only [cycleDeg]; omega
  | cons_congr t _ ih => simp only [cycleDeg]; omega
  | zero_term => simp [cycleDeg]

lemma to_vertex {P : Type} (v : P) (c : ZeroCycle P) : ConeRatEquiv v c [(cycleDeg c, v)] := by
  induction c with
  | nil => exact ConeRatEquiv.symm (ConeRatEquiv.zero_term [])
  | cons t rest ih =>
    obtain ⟨m, p⟩ := t
    exact ((ConeRatEquiv.ruling m p rest).trans (ConeRatEquiv.cons_congr _ ih)).trans
      (ConeRatEquiv.merge m _ [])

lemma genus_pos (d : Nat) (h : 3 ≤ d) : 1 ≤ planeCurveGenus d := by
  unfold planeCurveGenus
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have := Nat.mul_le_mul (show 2 ≤ d - 1 by omega) (show 1 ≤ d - 2 by omega)
  omega

lemma g1 : planeCurveGenus 1 = 0 := by decide
lemma g2 : planeCurveGenus 2 = 0 := by decide

end SB263525

open SB263525 in
theorem OMA.solution : type_of% @OMA.S_mo_263525.main := by
  refine ⟨part1, ⟨fun r i _ h1 _ => by omega, fun r k _ h => by omega⟩,
    fun P v => ⟨to_vertex v, fun c1 c2 => ⟨deg_inv, fun h => ?_⟩⟩, ⟨?_, genus_pos⟩, ?_, ?_⟩
  · have h2 := ConeRatEquiv.symm (to_vertex v c2)
    rw [← h] at h2
    exact (to_vertex v c1).trans h2
  · intro d hd
    rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | h3
    · simp [g1]
    · simp [g2]
    · have := genus_pos d h3
      constructor
      · intro h0; omega
      · intro h0; omega
  · intro d hd
    have hg := genus_pos d hd
    set g := planeCurveGenus d
    let t : Int × (Fin (2 * g) → Bool) := (0, fun i => decide (i.val = 0))
    have tt : pic2TorsionAdd g t t = pic2TorsionZero g := by
      simp [pic2TorsionAdd, pic2TorsionZero, t]
    have tne : t ≠ pic2TorsionZero g := by
      intro h
      have := congrArg (fun x => x.2 ⟨0, by omega⟩) h
      simp [t, pic2TorsionZero] at this
    refine ⟨?_, ⟨t, tne, rfl, tt⟩⟩
    rintro ⟨f, hadd, hinj⟩
    have z0 : pic2TorsionAdd g (pic2TorsionZero g) (pic2TorsionZero g) = pic2TorsionZero g := by
      simp [pic2TorsionAdd, pic2TorsionZero]
    have fz : f (pic2TorsionZero g) = 0 := by
      have := hadd (pic2TorsionZero g) (pic2TorsionZero g)
      rw [z0] at this; omega
    have ft : f t = 0 := by
      have := hadd t t
      rw [tt, fz] at this; omega
    exact tne (hinj _ _ (ft.trans fz.symm))
  · intro d hd
    have hg : planeCurveGenus d = 0 := by rcases hd with rfl | rfl <;> decide
    refine ⟨fun x y h => Prod.ext h (funext fun i => absurd i.isLt (by omega)), fun m => ⟨(m, fun _ => false), rfl⟩⟩
