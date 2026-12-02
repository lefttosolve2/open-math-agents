import OMAStatements.S_arxiv_2012_15478
import Mathlib

namespace OMA.S_arxiv_2012_15478

private lemma ex_ex_distrib {Q : Type} [Quandle Q] (x y z : Q) :
    ex (ex x y) z = ex (ex x z) (ex y z) :=
  Shelf.self_distrib

private lemma ex_exInv {Q : Type} [Quandle Q] (x y : Q) :
    ex (exInv x y) y = x :=
  Rack.act_invAct_eq y x

private lemma exInv_ex {Q : Type} [Quandle Q] (x y : Q) :
    exInv (ex x y) y = x :=
  Rack.invAct_act_eq y x

private lemma ex_exInv_distrib {Q : Type} [Quandle Q] (x y z : Q) :
    ex (exInv x y) z = exInv (ex x z) (ex y z) := by
  have h : ex (ex (exInv x y) z) (ex y z) = ex x z := by
    rw [← ex_ex_distrib, ex_exInv]
  rw [← h, exInv_ex]

private lemma exInv_ex_distrib {Q : Type} [Quandle Q] (x y z : Q) :
    exInv (ex x y) z = ex (exInv x z) (exInv y z) := by
  have h : ex (ex (exInv x z) (exInv y z)) z = ex x y := by
    rw [ex_ex_distrib, ex_exInv, ex_exInv]
  rw [← h, exInv_ex]

private lemma exIter_succ {Q : Type} [Quandle Q] (u v : Q) (t : ℕ) (x : Q) :
    exIter u v (t + 1) x = exIter u v t (ex (ex x u) v) :=
  Function.iterate_succ_apply _ t x

private lemma exIter_succ' {Q : Type} [Quandle Q] (u v : Q) (t : ℕ) (x : Q) :
    exIter u v (t + 1) x = ex (ex (exIter u v t x) u) v :=
  Function.iterate_succ_apply' _ t x

private lemma exIter_comm_exInv {Q : Type} [Quandle Q] (u v c : Q)
    (hc : ex (ex c u) v = c) (t : ℕ) (x : Q) :
    exIter u v t (exInv x c) = exInv (exIter u v t x) c := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [exIter_succ, exIter_succ, ex_exInv_distrib, ex_exInv_distrib, hc, ih]

private lemma exIter_cancel {Q : Type} [Quandle Q] (a b : Q)
    (ha : ∀ x : Q, ex (ex x a) a = x) (hb : ∀ x : Q, ex (ex x b) b = x)
    (t : ℕ) (x : Q) :
    exIter b a t (exIter a b t x) = x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [exIter_succ', exIter_succ, ih, hb, ha]

private lemma exIter_ex {Q : Type} [Quandle Q] (u v : Q) (t : ℕ) (x y : Q) :
    exIter u v t (ex x y) = ex (exIter u v t x) (exIter u v t y) := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    have hstep : ex (ex (ex x y) u) v = ex (ex (ex x u) v) (ex (ex y u) v) := by
      rw [ex_ex_distrib x y u, ex_ex_distrib (ex x u) (ex y u) v]
    rw [exIter_succ, exIter_succ, exIter_succ, hstep, ih]

private theorem main_proof : ∀ (Q : Type) [Quandle Q] (a b c : Q) (t : ℕ),
    (∀ x : Q, ex (ex x a) a = x) → (∀ x : Q, ex (ex x b) b = x) →
    ex (ex c a) b = c →
    ex (ex (exIter b a t a) b) c = b →
    ex (exIter a b t b) c = a →
    exIter b a t (exInv a c) = b ∧ exInv (exIter b a t a) c = b ∧
      ex (ex (ex a c) a) c = a ∧ ex (ex (ex b c) b) c = b := by
  intro Q _ a b c t ha hb hR1 hR2 hR3
  have hcab : ex (ex c a) b = c := hR1
  have hcba : ex (ex c b) a = c := by
    have h1 : ex c a = ex c b := by
      have := congrArg (fun z => ex z b) hR1
      simpa [hb] using this
    rw [← h1, ha]
  have hac : exInv a c = exIter a b t b := by
    have := congrArg (fun z => exInv z c) hR3
    simpa [exInv_ex] using this.symm
  have hP1 : exIter b a t (exInv a c) = b := by
    rw [hac, exIter_cancel a b ha hb]
  have hP2 : exInv (exIter b a t a) c = b := by
    rw [← exIter_comm_exInv b a c hcba t a, hP1]
  have hbc : ex b c = exIter b a t a := by
    have := congrArg (fun z => ex z c) hP2
    simpa [ex_exInv] using this.symm
  have hP4 : ex (ex (ex b c) b) c = b := by
    rw [hbc]
    exact hR2
  have hP3 : ex (ex (ex a c) a) c = a := by
    have h1 : ex (exIter b a t a) b = exInv b c := by
      have := congrArg (fun z => exInv z c) hR2
      simpa [exInv_ex] using this
    have h2 : exIter a b t (ex (exIter b a t a) b) = exIter a b t (exInv b c) :=
      congrArg (exIter a b t) h1
    rw [exIter_ex, exIter_cancel b a hb ha] at h2
    rw [exIter_comm_exInv a b c hcab] at h2
    rw [← hac] at h2
    have h3 : ex a (exInv a c) = exInv (ex (ex a c) a) c := by
      rw [exInv_ex_distrib, exInv_ex]
    rw [h3] at h2
    have h4 : ex (ex a c) a = exInv a c := by
      have := congrArg (fun z => ex z c) h2
      simpa [ex_exInv] using this
    rw [h4, ex_exInv]
  exact ⟨hP1, hP2, hP3, hP4⟩

end OMA.S_arxiv_2012_15478

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := OMA.S_arxiv_2012_15478.main_proof
