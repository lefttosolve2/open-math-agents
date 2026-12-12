import OMAStatements.S_mo_495822

/-
Crux. For every choice of topological types M, N, W, V, homeomorphisms
f : M ≃ₜ M and g : N ≃ₜ N, maps a : M → W, b : N → W, c : N → V,
d : M → V, and homeomorphisms A : JoinSpace b c ≃ₜ M × I,
B : JoinSpace d a ≃ₜ N × I, and e : W ≃ₜ W, assume
  ∀ x : M, A (left b c (a x)) = (x, 0),
  ∀ x : M, A (right b c (d x)) = (x, 1),
  ∀ y : N, B (left d a (c y)) = (y, 0),
  ∀ y : N, B (right d a (b y)) = (y, 1),
  ∀ x : M, e (a x) = a (f x), and
  ∀ y : N, e (b y) = b (g y).
Then there exists a continuous u : Torus f → ℝ such that
  ∀ w : W, u (q f (A (left b c w))) =
    ((B (right d a (e w))).2 : ℝ) - 1 - ((A (left b c w)).2 : ℝ),
and
  ∀ v : V, u (q f (A (right b c v))) =
    ((B (left d a v)).2 : ℝ) - ((A (right b c v)).2 : ℝ).
-/

noncomputable section

open OMA.S_mo_495822
open scoped unitInterval

private def descend {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (rel : S → S → Prop) (F : C(S, T))
    (h : ∀ s t, rel s t → F s = F t) : C(Quot rel, T) where
  toFun := Quot.lift F h
  continuous_toFun := continuous_quot_lift _ F.continuous

private theorem pasteMaps {M N W V T : Type}
    [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace V] [TopologicalSpace T]
    (f : M ≃ₜ M) (a : M → W) (b : N → W) (c : N → V) (d : M → V)
    (A : JoinSpace b c ≃ₜ M × I)
    (ha : ∀ x, A (left b c (a x)) = (x, 0))
    (hd : ∀ x, A (right b c (d x)) = (x, 1))
    (L : C(W, T)) (R : C(V, T))
    (hseam : ∀ y, L (b y) = R (c y))
    (hends : ∀ x, L (a x) = R (d (f x))) :
    ∃ F : C(Torus f, T),
      (∀ w, F (q f (A (left b c w))) = L w) ∧
      (∀ v, F (q f (A (right b c v))) = R v) := by
  let onSum : C(W ⊕ V, T) :=
    ⟨Sum.elim L R, L.continuous.sumElim R.continuous⟩
  let joined : C(JoinSpace b c, T) := descend (seam b c) onSum (by
    rintro _ _ ⟨y, rfl, rfl⟩
    exact hseam y)
  let cylinder : C(M × I, T) := joined.comp ⟨A.symm, A.symm.continuous⟩
  have hcylinder : ∀ s t, ends f s t → cylinder s = cylinder t := by
    rintro _ _ ⟨x, rfl, rfl⟩
    change joined (A.symm (x, 0)) = joined (A.symm (f x, 1))
    rw [← ha x, ← hd (f x), A.symm_apply_apply, A.symm_apply_apply]
    exact hends x
  refine ⟨descend (ends f) cylinder hcylinder, ?_, ?_⟩
  · intro w
    change joined (A.symm (A (left b c w))) = L w
    exact congrArg joined (A.symm_apply_apply (left b c w))
  · intro v
    change joined (A.symm (A (right b c v))) = R v
    exact congrArg joined (A.symm_apply_apply (right b c v))

private def timeCoordinate {X : Type} [TopologicalSpace X] : C(X × I, ℝ) :=
  ⟨fun z => z.2.val, continuous_subtype_val.comp continuous_snd⟩

private theorem homotopyOfRealDifference {X : Type} [TopologicalSpace X]
    (p r : C(X, AddCircle (1 : ℝ))) (u : C(X, ℝ))
    (h : ∀ x, p x - r x = (u x : AddCircle (1 : ℝ))) : p.Homotopic r := by
  refine ⟨{
    toFun := fun z => r z.2 + (↑((1 - (z.1 : ℝ)) * u z.2) : AddCircle (1 : ℝ))
    continuous_toFun := (r.continuous.comp continuous_snd).add
      ((AddCircle.continuous_mk' (1 : ℝ)).comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (u.continuous.comp continuous_snd)))
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    change r x + (↑((1 - 0) * u x) : AddCircle (1 : ℝ)) = p x
    rw [sub_zero, one_mul, ← h x]
    abel
  · intro x
    change r x + (↑((1 - 1) * u x) : AddCircle (1 : ℝ)) = r x
    rw [sub_self, zero_mul, AddCircle.coe_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_495822.main := by
  refine ⟨?_, fun X _ p r u h => homotopyOfRealDifference p r u h⟩
  intro M N W V _ _ _ _ f g a b c d A B e hAa hAd hBc hBb heA heB
  let aW : C(W, M × I) :=
    ⟨fun w => A (left b c w), A.continuous.comp (continuous_quot_mk.comp continuous_inl)⟩
  let aV : C(V, M × I) :=
    ⟨fun v => A (right b c v), A.continuous.comp (continuous_quot_mk.comp continuous_inr)⟩
  let bW : C(W, N × I) :=
    ⟨fun w => B (right d a (e w)),
      B.continuous.comp ((continuous_quot_mk.comp continuous_inr).comp e.continuous)⟩
  let bV : C(V, N × I) :=
    ⟨fun v => B (left d a v), B.continuous.comp (continuous_quot_mk.comp continuous_inl)⟩
  have hA (y : N) : aW (b y) = aV (c y) :=
    congrArg A (show left b c (b y) = right b c (c y) from Quot.sound ⟨y, rfl, rfl⟩)
  have hB (x : M) : bW (a x) = bV (d (f x)) := by
    change B (right d a (e (a x))) = B (left d a (d (f x)))
    rw [heA]
    exact congrArg B (show right d a (a (f x)) = left d a (d (f x)) from
      (Quot.sound ⟨f x, rfl, rfl⟩).symm)
  have hBW (y : N) : bW (b y) = (g y, 1) := by
    change B (right d a (e (b y))) = _
    rw [heB, hBb]
  have hBV (y : N) : bV (c y) = (y, 0) := hBc y
  let uW : C(W, ℝ) := timeCoordinate.comp bW - ContinuousMap.const W 1 -
    timeCoordinate.comp aW
  let uV : C(V, ℝ) := timeCoordinate.comp bV - timeCoordinate.comp aV
  obtain ⟨u, huW, huV⟩ := pasteMaps f a b c d A hAa hAd uW uV (by
    intro y
    change ((bW (b y)).2 : ℝ) - 1 - ((aW (b y)).2 : ℝ) =
      ((bV (c y)).2 : ℝ) - ((aV (c y)).2 : ℝ)
    rw [hBW, hBV, hA]
    change 1 - 1 - _ = 0 - _
    rw [sub_self]) (by
    intro x
    have h0 : aW (a x) = (x, 0) := hAa x
    have h1 : aV (d (f x)) = (f x, 1) := hAd (f x)
    change ((bW (a x)).2 : ℝ) - 1 - ((aW (a x)).2 : ℝ) =
      ((bV (d (f x))).2 : ℝ) - ((aV (d (f x))).2 : ℝ)
    rw [h0, h1, hB]
    change _ - 1 - 0 = _ - 1
    rw [sub_zero])
  let qg : C(N × I, Torus g) := ⟨q g, continuous_quot_mk⟩
  obtain ⟨K, hKW, hKV⟩ :=
    pasteMaps f a b c d A hAa hAd (qg.comp bW) (qg.comp bV) (by
      intro y
      change q g (bW (b y)) = q g (bV (c y))
      rw [hBW, hBV]
      exact (Quot.sound (show ends g (y, 0) (g y, 1) from ⟨y, rfl, rfl⟩)).symm) (by
      intro x
      change q g (bW (a x)) = q g (bV (d (f x)))
      rw [hB])
  refine ⟨⟨K, hKW, hKV⟩, ?_⟩
  intro k hkW hkV
  apply homotopyOfRealDifference _ _ u
  have verify (j : JoinSpace b c) :
      proj g (k (q f (A j))) - proj f (q f (A j)) =
        (u (q f (A j)) : AddCircle (1 : ℝ)) := by
    refine Quot.inductionOn j ?_
    intro s
    cases s with
    | inl w =>
        change proj g (k (q f (A (left b c w)))) - proj f (q f (A (left b c w))) =
          (u (q f (A (left b c w))) : AddCircle (1 : ℝ))
        rw [hkW, huW]
        change (↑((bW w).2 : ℝ) : AddCircle (1 : ℝ)) - ↑((aW w).2 : ℝ) =
          ↑(((bW w).2 : ℝ) - 1 - ((aW w).2 : ℝ))
        rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    | inr v =>
        change proj g (k (q f (A (right b c v)))) - proj f (q f (A (right b c v))) =
          (u (q f (A (right b c v))) : AddCircle (1 : ℝ))
        rw [hkV, huV]
        change (↑((bV v).2 : ℝ) : AddCircle (1 : ℝ)) - ↑((aV v).2 : ℝ) =
          ↑(((bV v).2 : ℝ) - ((aV v).2 : ℝ))
        rw [AddCircle.coe_sub]
  intro t
  refine Quot.inductionOn t ?_
  intro z
  change proj g (k (q f z)) - proj f (q f z) = (u (q f z) : AddCircle (1 : ℝ))
  simpa only [A.apply_symm_apply] using verify (A.symm z)
