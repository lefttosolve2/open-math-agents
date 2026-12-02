import OMAStatements.S_arxiv_2012_15478

open Function OMA.S_arxiv_2012_15478

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t ha hb h1 h2 h3
  let A : Q → Q := fun x => ex x a
  let B : Q → Q := fun x => ex x b
  let C : Q → Q := fun x => ex x c
  let D := A ∘ B
  let E := B ∘ A
  change E c = c at h1
  change C (B (D^[t] a)) = b at h2
  change C (E^[t] b) = a at h3
  have hact (u x y : Q) : ex (ex x y) u = ex (ex x u) (ex y u) := Shelf.self_distrib
  have hD (x y : Q) : D (ex x y) = ex (D x) (D y) := by
    change ex (ex (ex x y) b) a = ex (ex (ex x b) a) (ex (ex y b) a)
    rw [hact b x y, hact a (ex x b) (ex y b)]
  have hE (x y : Q) : E (ex x y) = ex (E x) (E y) := by
    change ex (ex (ex x y) a) b = ex (ex (ex x a) b) (ex (ex y a) b)
    rw [hact a x y, hact b (ex x a) (ex y a)]
  have hDc : D c = c := by
    have hc := congrArg B h1
    change B (B (A c)) = B c at hc
    rw [show B (B (A c)) = A c from hb _] at hc
    change A (B c) = c
    rw [← hc]
    exact ha _
  have hDC : Function.Commute D C := fun x => by
    change D (ex x c) = ex (D x) c
    rw [hD, hDc]
  have hEC : Function.Commute E C := fun x => by
    change E (ex x c) = ex (E x) c
    rw [hE, h1]
  have hDE : LeftInverse D E := by
    intro x
    change A (B (B (A x))) = x
    rw [show B (B (A x)) = A x from hb _]
    exact ha _
  have hp1 : D^[t] (exInv a c) = b := by
    rw [← h3]
    change D^[t] (exInv (ex (E^[t] b) c) c) = b
    rw [show exInv (ex (E^[t] b) c) c = E^[t] b from Rack.invAct_act_eq _ _]
    exact (hDE.iterate t) b
  have hDCa : D^[t] a = C b := by
    rw [← hp1]
    rw [← (hDC.iterate_left t) (exInv a c)]
    congr 1
    exact (Rack.act_invAct_eq c a).symm
  have hp2 : exInv (D^[t] a) c = b := by
    rw [hDCa]
    exact Rack.invAct_act_eq _ _
  have hp4 : C (B (C b)) = b := by simpa only [hDCa] using h2
  let F := C ∘ E^[t]
  have hFcomm (x : Q) : F (C x) = C (F x) := by
    exact congrArg C ((hEC.iterate_left t) x)
  have hEiter (k : ℕ) (x y : Q) :
      E^[k] (ex x y) = ex (E^[k] x) (E^[k] y) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply', ih, hE]
  have hFact (x y : Q) : F (ex x y) = ex (F x) (F y) := by
    change ex (E^[t] (ex x y)) c = ex (ex (E^[t] x) c) (ex (E^[t] y) c)
    rw [hEiter, hact c]
  have hp3 : C (A (C a)) = a := by
    have h := congrArg F hp4
    change F (C (ex (C b) b)) = F b at h
    rw [hFcomm, hFact, hFcomm, show F b = a from h3] at h
    exact h
  exact ⟨hp1, hp2, hp3, hp4⟩
