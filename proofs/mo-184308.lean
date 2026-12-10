import OMAStatements.S_mo_184308
import Mathlib.Tactic

open OMA.S_mo_184308

namespace OMA.P_mo_184308

lemma abs_succ (k : ZIdx) : zAbs k ≤ zAbs (zSucc k) + 1 := by
  cases k with
  | zero => decide
  | pos n => simp [zAbs, zSucc]
  | neg n => cases n <;> simp [zAbs, zSucc]

lemma abs_pred (k : ZIdx) : zAbs k ≤ zAbs (zPred k) + 1 := by
  cases k with
  | zero => decide
  | pos n => cases n <;> simp [zAbs, zPred]
  | neg n => simp [zAbs, zPred]

lemma propagate (T : TriangHomModel) (G C X : T.Obj)
    (h : InThickGen T G C) (hb : IsHomBoundedAt T G X) :
    IsHomBoundedAt T C X := by
  induction h with
  | base => exact hb
  | shift_pos h ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun k hk => (T.homZero_shift_pos _ _).2 ?_⟩
    rw [← T.shift_pred]
    apply hN
    have := abs_pred k
    omega
  | shift_neg h ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun k hk => (T.homZero_shift_neg _ _).2 ?_⟩
    rw [← T.shift_succ]
    apply hN
    have := abs_succ k
    omega
  | ext htri ha hc iha ihc =>
    obtain ⟨N, hN⟩ := iha
    obtain ⟨M, hM⟩ := ihc
    refine ⟨N + M, fun k hk => T.homZero_of_triangle htri (hN k ?_) (hM k ?_)⟩ <;> omega
  | summand hsub hh ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, fun k hk => T.homZero_of_summand hsub (hN k hk)⟩

lemma add_zero_left (k : ZIdx) : zAdd .zero k = k := by
  have hp : ∀ n : Nat, zAddPos (n + 1) .zero = .pos n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [zAddPos, ih]; rfl
  have hn : ∀ n : Nat, zAddNeg (n + 1) .zero = .neg n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [zAddNeg, ih]; rfl
  cases k with
  | zero => rfl
  | pos n => exact hp n
  | neg n => exact hn n

lemma cohom_iff (X : GradedObj) :
    IsCohomBounded X ↔ IsHomBoundedAt GradedF2Derived deg0Obj X := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk i => ?_⟩
    change (deg0Obj i && X (zAdd i k)) = false
    cases i with
    | zero => simpa [deg0Obj, add_zero_left] using hN k hk
    | pos n => rfl
    | neg n => rfl
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have h := hN k hk ZIdx.zero
    change (deg0Obj .zero && X (zAdd .zero k)) = false at h
    simpa [deg0Obj, add_zero_left] using h

lemma deg0_bounded : IsCohomBounded deg0Obj := by
  refine ⟨0, fun i hi => ?_⟩
  cases i with
  | zero => simp [zAbs] at hi
  | pos n => rfl
  | neg n => rfl

lemma mutual_witness : MutuallyGenerate GradedF2Derived deg0Obj deg1Obj := by
  constructor
  · exact InThickGen.shift_pos InThickGen.base
  · have h := InThickGen.shift_neg (T := GradedF2Derived) (G := deg1Obj) InThickGen.base
    change InThickGen GradedF2Derived deg1Obj
      (GradedF2Derived.shift (.neg 0) (GradedF2Derived.shift (.pos 0) deg0Obj)) at h
    have hs : GradedF2Derived.shift (.neg 0) (GradedF2Derived.shift (.pos 0) deg0Obj) = deg0Obj :=
      (GradedF2Derived.shift_pred (.pos 0) deg0Obj).symm.trans
        (GradedF2Derived.shift_zero deg0Obj)
    exact Eq.mp (congrArg (InThickGen GradedF2Derived deg1Obj) hs) h

lemma neg_cancel (n : Nat) : zAddNeg (n+1) (.pos n) = .zero := by
  have hc : ∀ m i, zAddNeg m (zPred i) = zPred (zAddNeg m i) := by
    intro m
    induction m with
    | zero => intro i; rfl
    | succ m ih => intro i; simp only [zAddNeg, ih]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zAddNeg, ← hc]
    exact ih

end OMA.P_mo_184308

open OMA.P_mo_184308

theorem OMA.solution : type_of% @OMA.S_mo_184308.main := by
  refine ⟨?_, propagate, ?_, ?_, mutual_witness, cohom_iff,
    (cohom_iff _).1 deg0_bounded, ?_, deg0_bounded, ?_⟩
  · intro E k X Y
    rw [← E.embed_shift]
    exact ⟨E.isFullyFaithful_deg0 _ _⟩
  · intro T G₁ G₂ h X
    exact ⟨propagate T G₁ G₂ X h.1, propagate T G₂ G₁ X h.2⟩
  · intro T G X
    exact ⟨fun h C hc => propagate T G C X hc h, fun h => h G InThickGen.base⟩
  · rintro ⟨N, hN⟩
    have h := hN (.pos N) (by simp [zAbs]) ZIdx.zero
    change true = false at h
    contradiction
  · rintro ⟨N, hN⟩
    have h := hN (.neg N) (by simp [zAbs]) ZIdx.zero (ZIdx.pos N) (by trivial)
    change (deg0Obj .zero && deg0Obj (zAddNeg (N+1) (.pos N))) = false at h
    rw [neg_cancel] at h
    contradiction
