import OMAStatements.S_arxiv_2012_15478
import Mathlib

open OMA.S_arxiv_2012_15478

def OMA.Good2012 {Q : Type} [Rack Q] (g : Equiv.Perm Q) : Prop :=
  ∀ x : Q, Rack.act' (g x) = g * Rack.act' x * g⁻¹

lemma OMA.good2012_act {Q : Type} [Rack Q] (z : Q) : OMA.Good2012 (Rack.act' z) :=
  fun x => Rack.ad_conj z x

lemma OMA.good2012_mul {Q : Type} [Rack Q] {g h : Equiv.Perm Q}
    (hg : OMA.Good2012 g) (hh : OMA.Good2012 h) : OMA.Good2012 (g * h) := by
  intro x
  have e : (g * h) x = g (h x) := rfl
  rw [e, hg, hh]
  group

lemma OMA.good2012_pow {Q : Type} [Rack Q] {g : Equiv.Perm Q}
    (hg : OMA.Good2012 g) (t : ℕ) : OMA.Good2012 (g ^ t) := by
  induction t with
  | zero =>
    intro x
    simp
  | succ k ih =>
    rw [pow_succ]
    exact OMA.good2012_mul ih hg

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t h1 h2 h3 h4 h5
  have iterdef : ∀ (u v : Q) (x : Q),
      exIter u v t x = ((Rack.act' v * Rack.act' u) ^ t) x := by
    intro u v x
    unfold exIter
    rw [← Equiv.Perm.iterate_eq_pow]
    rfl
  obtain ⟨A, hA⟩ : ∃ A : Equiv.Perm Q, A = Rack.act' a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Equiv.Perm Q, B = Rack.act' b := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Equiv.Perm Q, C = Rack.act' c := ⟨_, rfl⟩
  have exA : ∀ x, ex x a = A x := fun x => by rw [hA]; rfl
  have exB : ∀ x, ex x b = B x := fun x => by rw [hB]; rfl
  have exC : ∀ x, ex x c = C x := fun x => by rw [hC]; rfl
  have exInvC : ∀ x, exInv x c = C⁻¹ x := fun x => by rw [hC]; rfl
  rw [iterdef, ← hA, ← hB] at h4 h5
  rw [iterdef, iterdef, ← hA, ← hB]
  simp only [exA, exB, exC, exInvC] at h1 h2 h3 h4 h5 ⊢
  have hAA : A * A = 1 := Equiv.ext h1
  have hBB : B * B = 1 := Equiv.ext h2
  have hconj : C = B * (A * C * A⁻¹) * B⁻¹ := by
    have h := congrArg Rack.act' h3
    rw [hB, hA] at h
    rw [show (Rack.act' b) ((Rack.act' a) c) = Shelf.act b (Shelf.act a c) from rfl,
      Rack.ad_conj, Rack.ad_conj, ← hA, ← hB, ← hC] at h
    exact h.symm
  have hcomm : Commute (B * A) C := by
    show (B * A) * C = C * (B * A)
    calc (B * A) * C = (B * (A * C * A⁻¹) * B⁻¹) * (B * A) := by group
      _ = C * (B * A) := by rw [← hconj]
  have hc : Commute ((B * A) ^ t) C := hcomm.pow_left t
  have hABinv : A * B = (B * A)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    calc A * B * (B * A) = A * (B * B) * A := by group
      _ = 1 := by rw [hBB, mul_one, hAA]
  rw [hABinv, inv_pow] at h4 ⊢
  obtain ⟨Pt, hPt⟩ : ∃ Pt : Equiv.Perm Q, Pt = (B * A) ^ t := ⟨_, rfl⟩
  rw [← hPt] at h4 h5 hc ⊢
  have hy : Pt⁻¹ a = C b := by
    rw [← h5]
    show (Pt⁻¹ * (C * Pt)) b = C b
    rw [← hc.eq, inv_mul_cancel_left]
  have c2 : C⁻¹ (Pt⁻¹ a) = b := by
    rw [hy]
    exact C.symm_apply_apply b
  have c1 : Pt⁻¹ (C⁻¹ a) = b := by
    show (Pt⁻¹ * C⁻¹) a = b
    rw [hc.inv_inv.eq]
    exact c2
  have c4 : C (B (C b)) = b := by
    rw [hy] at h4
    exact h4
  have hgood : OMA.Good2012 (C * Pt) := by
    rw [hPt, hC, hB, hA]
    exact OMA.good2012_mul (OMA.good2012_act c)
      (OMA.good2012_pow (OMA.good2012_mul (OMA.good2012_act b) (OMA.good2012_act a)) t)
  have hA' : A = (C * Pt) * B * (C * Pt)⁻¹ := by
    have h := hgood b
    rw [show (C * Pt) b = a from h5, ← hA, ← hB] at h
    exact h
  have hBC : B (C b) = C⁻¹ b := by
    rw [Equiv.Perm.eq_inv_iff_eq]
    exact c4
  have hPC' : Pt (C⁻¹ b) = C⁻¹ (Pt b) := by
    show (Pt * C⁻¹) b = (C⁻¹ * Pt) b
    rw [hc.inv_right.eq]
  have c3 : C (A (C a)) = a := by
    rw [hA']
    show C ((C * Pt) (B ((C * Pt)⁻¹ (C a)))) = a
    have e1 : (C * Pt)⁻¹ (C a) = C b := by
      rw [mul_inv_rev]
      show Pt⁻¹ (C⁻¹ (C a)) = C b
      have e0 : C⁻¹ (C a) = a := C.symm_apply_apply a
      rw [e0, hy]
    rw [e1, hBC]
    show C (C (Pt (C⁻¹ b))) = a
    have e2 : C (C⁻¹ (Pt b)) = Pt b := C.apply_symm_apply (Pt b)
    rw [hPC', e2, h5]
  exact ⟨c1, c2, c3, c4⟩
