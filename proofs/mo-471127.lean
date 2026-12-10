import OMAStatements.S_mo_471127
import Mathlib

-- Problem: mo-471127
-- Upstream: https://mathoverflow.net/questions/471127
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_471127
open OMA.S_mo_471127

abbrev abInst (A : RawAbGrp) (hA : IsAbGrp A) : AddCommGroup A.car := by
  letI : Zero A.car := ⟨A.zero⟩
  letI : Add A.car := ⟨A.add⟩
  letI : Neg A.car := ⟨A.neg⟩
  exact
    { add_assoc := hA.add_assoc
      zero_add := hA.zero_add
      add_zero := fun a => by
        show A.add a A.zero = a
        rw [hA.add_comm]; exact hA.zero_add a
      add_comm := hA.add_comm
      neg_add_cancel := fun a => by
        show A.add (A.neg a) a = A.zero
        rw [hA.add_comm]; exact hA.add_neg a
      nsmul := nsmulRec
      zsmul := zsmulRec }

def grpIsoId (G : RawGrp) : GrpIso G G where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul := fun _ _ => rfl

theorem inv_map_mul {G₁ G₂ : RawGrp} (σ : GrpIso G₁ G₂) (x y : G₂.car) :
    σ.invFun (G₂.mul x y) = G₁.mul (σ.invFun x) (σ.invFun y) := by
  conv_lhs => rw [← σ.right_inv x, ← σ.right_inv y, ← σ.map_mul]
  exact σ.left_inv _

def grpIsoSymm {G₁ G₂ : RawGrp} (σ : GrpIso G₁ G₂) : GrpIso G₂ G₁ where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv
  map_mul := inv_map_mul σ

def grpIsoTrans {G₁ G₂ G₃ : RawGrp} (σ : GrpIso G₁ G₂) (τ : GrpIso G₂ G₃) : GrpIso G₁ G₃ where
  toFun := fun x => τ.toFun (σ.toFun x)
  invFun := fun z => σ.invFun (τ.invFun z)
  left_inv := fun x => by simp only [τ.left_inv, σ.left_inv]
  right_inv := fun z => by simp only [σ.right_inv, τ.right_inv]
  map_mul := fun x y => by simp only [σ.map_mul, τ.map_mul]

theorem gauge_refl (G : RawGrp) (A : RawAbGrp) (hA : IsAbGrp A) (ω) : GaugeEquiv G A ω ω := by
  let _ := abInst A hA
  have hadd : ∀ x y : A.car, A.add x y = x + y := fun _ _ => rfl
  have hneg : ∀ x : A.car, A.neg x = -x := fun _ => rfl
  refine ⟨fun _ _ => A.zero, fun a b c => ?_⟩
  have hz : A.zero = (0 : A.car) := rfl
  simp only [abSub, coboundary, hadd, hneg, hz]
  abel

theorem gauge_symm (G : RawGrp) (A : RawAbGrp) (hA : IsAbGrp A) (ω₁ ω₂)
    (h : GaugeEquiv G A ω₁ ω₂) : GaugeEquiv G A ω₂ ω₁ := by
  let _ := abInst A hA
  have hadd : ∀ x y : A.car, A.add x y = x + y := fun _ _ => rfl
  have hneg : ∀ x : A.car, A.neg x = -x := fun _ => rfl
  obtain ⟨η, hη⟩ := h
  refine ⟨fun x y => A.neg (η x y), fun a b c => ?_⟩
  have h1 : ω₂ a b c - ω₁ a b c = coboundary G A η a b c := hη a b c
  have h2 := eq_add_of_sub_eq h1
  simp only [abSub, coboundary, hadd, hneg] at h2 ⊢
  rw [h2]
  abel

theorem gauge_trans (G : RawGrp) (A : RawAbGrp) (hA : IsAbGrp A) (ω₁ ω₂ ω₃)
    (h : GaugeEquiv G A ω₁ ω₂) (h' : GaugeEquiv G A ω₂ ω₃) : GaugeEquiv G A ω₁ ω₃ := by
  let _ := abInst A hA
  have hadd : ∀ x y : A.car, A.add x y = x + y := fun _ _ => rfl
  have hneg : ∀ x : A.car, A.neg x = -x := fun _ => rfl
  obtain ⟨η, hη⟩ := h
  obtain ⟨η', hη'⟩ := h'
  refine ⟨fun x y => A.add (η x y) (η' x y), fun a b c => ?_⟩
  have h1 : ω₂ a b c - ω₁ a b c = coboundary G A η a b c := hη a b c
  have h2 := eq_add_of_sub_eq h1
  have h3 : ω₃ a b c - ω₂ a b c = coboundary G A η' a b c := hη' a b c
  have h4 := eq_add_of_sub_eq h3
  simp only [abSub, coboundary, hadd, hneg] at h2 h4 ⊢
  rw [h4, h2]
  abel

theorem mon_symm (A : RawAbGrp) (hA : IsAbGrp A) (C₁ C₂ : PointedFusion A)
    (h : MonoidalEquiv C₁ C₂) : MonoidalEquiv C₂ C₁ := by
  let _ := abInst A hA
  have hadd : ∀ x y : A.car, A.add x y = x + y := fun _ _ => rfl
  have hneg : ∀ x : A.car, A.neg x = -x := fun _ => rfl
  obtain ⟨σ, η, hη⟩ := h
  refine ⟨grpIsoSymm σ, fun x y => A.neg (η (σ.invFun x) (σ.invFun y)), fun x y z => ?_⟩
  have h1 : pullback3 σ.toFun C₂.ω (σ.invFun x) (σ.invFun y) (σ.invFun z) -
      C₁.ω (σ.invFun x) (σ.invFun y) (σ.invFun z) =
      coboundary C₁.G A η (σ.invFun x) (σ.invFun y) (σ.invFun z) := hη _ _ _
  have h2 := eq_add_of_sub_eq h1
  simp only [pullback3, σ.right_inv] at h2
  simp only [abSub, coboundary, hadd, hneg, pullback3, grpIsoSymm, inv_map_mul] at h2 ⊢
  rw [h2]
  abel

theorem mon_trans (A : RawAbGrp) (hA : IsAbGrp A) (C₁ C₂ C₃ : PointedFusion A)
    (h : MonoidalEquiv C₁ C₂) (h' : MonoidalEquiv C₂ C₃) : MonoidalEquiv C₁ C₃ := by
  let _ := abInst A hA
  have hadd : ∀ x y : A.car, A.add x y = x + y := fun _ _ => rfl
  have hneg : ∀ x : A.car, A.neg x = -x := fun _ => rfl
  obtain ⟨σ, η, hη⟩ := h
  obtain ⟨τ, η', hη'⟩ := h'
  refine ⟨grpIsoTrans σ τ, fun x y => A.add (η x y) (η' (σ.toFun x) (σ.toFun y)),
    fun a b c => ?_⟩
  have h1 : pullback3 σ.toFun C₂.ω a b c - C₁.ω a b c = coboundary C₁.G A η a b c := hη a b c
  have h2 := eq_add_of_sub_eq h1
  have h3 : pullback3 τ.toFun C₃.ω (σ.toFun a) (σ.toFun b) (σ.toFun c) -
      C₂.ω (σ.toFun a) (σ.toFun b) (σ.toFun c) =
      coboundary C₂.G A η' (σ.toFun a) (σ.toFun b) (σ.toFun c) := hη' _ _ _
  have h4 := eq_add_of_sub_eq h3
  simp only [abSub, coboundary, hadd, hneg, pullback3] at h2 h4
  simp only [abSub, coboundary, hadd, hneg, pullback3, grpIsoTrans, σ.map_mul]
  rw [h4, h2]
  abel

theorem abFinSum_add (A : RawAbGrp) (hA : IsAbGrp A) (f g : Nat → A.car) (k : Nat) :
    abFinSum A (fun j => A.add (f j) (g j)) k = A.add (abFinSum A f k) (abFinSum A g k) := by
  let _ := abInst A hA
  have hadd : ∀ x y : A.car, A.add x y = x + y := fun _ _ => rfl
  induction k with
  | zero =>
    show A.zero = A.add A.zero A.zero
    exact (hA.zero_add _).symm
  | succ k ih =>
    rw [abFinSum, ih]
    simp only [abFinSum, hadd]
    abel

theorem abFinSum_tele (A : RawAbGrp) (hA : IsAbGrp A) (u : Nat → A.car) (k : Nat) :
    abFinSum A (fun j => A.add (u (j + 1)) (A.neg (u j))) k = A.add (u k) (A.neg (u 0)) := by
  let _ := abInst A hA
  have hadd : ∀ x y : A.car, A.add x y = x + y := fun _ _ => rfl
  have hneg : ∀ x : A.car, A.neg x = -x := fun _ => rfl
  induction k with
  | zero =>
    show A.zero = A.add (u 0) (A.neg (u 0))
    exact (hA.add_neg _).symm
  | succ k ih =>
    rw [abFinSum, ih]
    simp only [hadd, hneg]
    abel

theorem trace_inv (n : Nat) (hn : 0 < n) (A : RawAbGrp) (hA : IsAbGrp A)
    (ω₁ ω₂ : Fin n → Fin n → Fin n → A.car)
    (h : GaugeEquiv (cyclicGrp n hn) A ω₁ ω₂) :
    cyclicTrace n hn A ω₁ = cyclicTrace n hn A ω₂ := by
  let _ := abInst A hA
  have hadd : ∀ x y : A.car, A.add x y = x + y := fun _ _ => rfl
  have hneg : ∀ x : A.car, A.neg x = -x := fun _ => rfl
  obtain ⟨η, hη⟩ := h
  let o : Fin n := ⟨1 % n, Nat.mod_lt _ hn⟩
  let fj : Nat → Fin n := fun j => ⟨j % n, Nat.mod_lt _ hn⟩
  let gu : Nat → A.car := fun j => η (fj j) o
  let hu : Nat → A.car := fun j => η o (fj j)
  have e1 : ∀ j, (cyclicGrp n hn).mul o (fj j) = fj (j + 1) := by
    intro j; apply Fin.ext
    show (1 % n + j % n) % n = (j + 1) % n
    rw [← Nat.add_mod, Nat.add_comm]
  have e2 : ∀ j, (cyclicGrp n hn).mul (fj j) o = fj (j + 1) := by
    intro j; apply Fin.ext
    show (j % n + 1 % n) % n = (j + 1) % n
    rw [← Nat.add_mod]
  have key : ∀ j, ω₂ o (fj j) o = A.add (ω₁ o (fj j) o)
      (A.add (A.add (hu (j + 1)) (A.neg (hu j))) (A.neg (A.add (gu (j + 1)) (A.neg (gu j))))) := by
    intro j
    have h1 : ω₂ o (fj j) o - ω₁ o (fj j) o = coboundary (cyclicGrp n hn) A η o (fj j) o :=
      hη o (fj j) o
    have h2 := eq_add_of_sub_eq h1
    rw [h2, coboundary, e1, e2]
    simp only [abSub, gu, hu, hadd, hneg]
    abel
  unfold cyclicTrace
  change abFinSum A (fun j => ω₁ o (fj j) o) n = abFinSum A (fun j => ω₂ o (fj j) o) n
  simp only [key]
  rw [abFinSum_add A hA, abFinSum_add A hA, abFinSum_tele A hA]
  have hneg' : ∀ (u : Nat → A.car) (k : Nat),
      abFinSum A (fun j => A.neg (u j)) k = A.neg (abFinSum A u k) := by
    intro u k
    induction k with
    | zero => show (0 : A.car) = -0; simp
    | succ k ih => simp only [abFinSum]; rw [ih]; simp only [hadd, hneg]; abel
  rw [hneg', abFinSum_tele A hA]
  have hfn : fj n = fj 0 := by apply Fin.ext; simp [fj]
  simp only [gu, hu, hfn, hadd, hneg]
  abel

def eta5 : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 0, 0, 0, 0], ![0, 0, 2, 0, 3], ![0, 2, 4, 3, 1], ![0, 2, 2, 4, 2], ![0, 0, 0, 0, 0]]

def sigma5 : GrpIso (cyclicGrp 5 (by decide)) (cyclicGrp 5 (by decide)) where
  toFun := fun x => ⟨(2 * x.val) % 5, Nat.mod_lt _ (by decide)⟩
  invFun := fun y => ⟨(3 * y.val) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv := by decide
  right_inv := by decide
  map_mul := by decide

theorem abgrp2 : IsAbGrp (cyclicAbGrp 2 (by decide)) :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem abgrp5 : IsAbGrp (cyclicAbGrp 5 (by decide)) :=
  ⟨by decide, by decide, by decide, by decide⟩

end OMA.Aux_mo_471127

open OMA.S_mo_471127 OMA.Aux_mo_471127 in
theorem OMA.solution : type_of% @OMA.S_mo_471127.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G A hA
    exact ⟨gauge_refl G A hA, gauge_symm G A hA, gauge_trans G A hA⟩
  · intro A hA
    refine ⟨fun C => ⟨grpIsoId C.G, gauge_refl C.G A hA C.ω⟩, mon_symm A hA, mon_trans A hA⟩
  · intro A
    refine ⟨fun C => ⟨grpIsoId C.G⟩, fun C₁ C₂ ⟨σ⟩ => ⟨grpIsoSymm σ⟩,
      fun C₁ C₂ C₃ ⟨σ⟩ ⟨τ⟩ => ⟨grpIsoTrans σ τ⟩⟩
  · intro G A ω₁ ω₂ h
    exact ⟨grpIsoId G, h⟩
  · intro A C₁ C₂ ⟨σ, _⟩
    exact ⟨σ⟩
  · intro n hn A hA ω₁ ω₂ h
    exact trace_inv n hn A hA ω₁ ω₂ h
  · have hZ2 : ¬ GaugeEquiv (cyclicGrp 2 (by decide)) (cyclicAbGrp 2 (by decide))
        vecZ2Triv.ω vecZ2Semion.ω := by
      intro h
      exact absurd (trace_inv 2 (by decide) _ abgrp2 _ _ h) (by decide)
    refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsThreeCocycle; decide⟩,
      ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsThreeCocycle; decide⟩,
      ⟨grpIsoId _⟩, ?_, hZ2,
      ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsThreeCocycle; decide⟩,
      ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold IsThreeCocycle; decide⟩,
      ⟨sigma5, fun a b => eta5 a b, by decide⟩, ?_⟩
    · rintro ⟨σ, η, hη⟩
      have h0 : σ.toFun ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
        have := σ.map_mul ⟨0, by decide⟩ ⟨0, by decide⟩
        change σ.toFun ⟨0, by decide⟩ = (cyclicGrp 2 (by decide)).mul (σ.toFun ⟨0, by decide⟩)
          (σ.toFun ⟨0, by decide⟩) at this
        revert this
        generalize σ.toFun ⟨0, by decide⟩ = u
        revert u
        decide
      have h1 : σ.toFun ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
        have hne : σ.toFun ⟨1, by decide⟩ ≠ σ.toFun ⟨0, by decide⟩ := by
          intro he
          have := congrArg σ.invFun he
          rw [σ.left_inv, σ.left_inv] at this
          exact absurd this (by decide)
        rw [h0] at hne
        revert hne
        generalize σ.toFun ⟨1, by decide⟩ = u
        revert u
        decide
      have hσ : ∀ x, σ.toFun x = x := by
        intro x
        match x with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
      apply hZ2
      refine ⟨η, fun a b c => ?_⟩
      have := hη a b c
      simp only [pullback3, hσ] at this
      exact this
    · intro h
      exact absurd (trace_inv 5 (by decide) _ abgrp5 _ _ h) (by decide)
