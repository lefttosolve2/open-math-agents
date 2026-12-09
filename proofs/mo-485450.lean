import OMAStatements.S_mo_485450
import Mathlib
open CategoryTheory OMA.S_mo_485450

theorem OMA.solution : type_of% @OMA.S_mo_485450.main := by
  intro C cat Cov comp G D P X Y iG iD T A B E f b fn bn fe be tm am _ _ hp ht hf hi hd hc U
  classical
  obtain ⟨V,a,ha,⟨p⟩⟩ := hp U
  obtain ⟨W,c,hc',x,hx⟩ := hf V (b V p)
  let base := P.r c p
  have hb : f W x = b W base := hx.trans (bn c p)
  choose g hg using fun Z p q => (ht Z p q).exists
  have gu {Z : C} {p q : P.F Z} {t : G.F Z} (h : T.op Z t p = q) : t = g Z p q :=
    (ht Z p q).unique h (hg Z p q)
  let s : Lift T A f b W :=
    { val := fun j q => A.op _ (g _ (P.r j base) q) (X.r j x)
      nat := by
        intro Z Z' j k q
        rw [A.nat, X.comp]
        congr 1
        exact gu (by rw [P.comp, ← T.nat, hg])
      equiv := by
        intro Z j t q
        rw [← am]
        congr 1
        exact (gu (by rw [tm, hg])).symm
      liesOver := by
        intros
        rw [fe, ← fn, hb, bn, ← be, hg] }
  refine ⟨W,c ≫ a,comp c a hc' ha,s,fun Z k => ?_⟩
  let L (d : D.F Z) : Lift T A f b Z :=
    { val := fun j q => E.op _ (D.r j d) (s.val (j ≫ k) q)
      nat := by intros; rw [E.nat, s.nat, D.comp, Category.assoc]
      equiv := by intros; rw [s.equiv, hc]
      liesOver := by intros; rw [hi, s.liesOver] }
  let q := P.r k base
  have ev (d : D.F Z) : (L d).val (𝟙 Z) q = E.op Z d (s.val k q) := by simp [L, D.idr]
  refine ⟨Equiv.ofBijective L ⟨?_, ?_⟩, by intros; rfl⟩
  · intro d e h
    have he := congrArg (fun l : Lift T A f b Z => l.val (𝟙 Z) q) h
    exact (hd Z _ _ (hi Z e _).symm).unique (by simpa only [ev] using he) rfl
  · intro l
    obtain ⟨d, hh, _⟩ := hd Z (s.val k q) (l.val (𝟙 Z) q) (by rw [s.liesOver, l.liesOver])
    refine ⟨d, ?_⟩
    have extL (v w : Lift T A f b Z) (h : ∀ H (j : H ⟶ Z) p, v.val j p = w.val j p) : v = w := by
      cases v; cases w; congr; funext H j p; exact h H j p
    apply extL
    intro H j r
    obtain ⟨t, ht', _⟩ := ht H (P.r j q) r
    rw [← ht', (L d).equiv, l.equiv]
    congr 1
    simpa only [(L d).nat, l.nat, Category.comp_id] using
      congrArg (X.r j) ((ev d).trans hh)
