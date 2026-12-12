import OMAStatements.S_mo_462249
open OMA.S_mo_462249 Real

namespace Mixed462249
variable {R : Type} [CommRing R] {D : Bool → R → R} {A : List (Fin 3) → R}
  {u : R} {H : Subring R}

-- Differential polynomials involving only jets through word length n.
private inductive Built (D : Bool → R → R) (A : List (Fin 3) → R) (u : R) (n : ℕ) : R → Prop
  | zero : Built D A u n 0
  | coeff (b) : Built D A u n (A b)
  | val (w) (hw : List.length w ≤ n) : Built D A u n (word D u w)
  | dx (w) (hw : List.length w ≤ n) : Built D A u n (D false (word D u w))
  | dxx (w) (hw : List.length w ≤ n) : Built D A u n (D false (D false (word D u w)))
  | add {x y} : Built D A u n x → Built D A u n y → Built D A u n (x+y)
  | mul {x y} : Built D A u n x → Built D A u n y → Built D A u n (x*y)

private lemma coeff_deriv (a : Jet D A u H) (i : Bool) (b : List (Fin 3)) (n : ℕ) :
    Built D A u (n+1) (D i (A b)) := by
  rw [a.chain,a.commute i false u,a.commute i false (D false u)]
  -- Commute the innermost derivative after commuting the outer one.
  simp only [a.commute i false u]
  exact .add (.add (.mul (.coeff _) (.val [i] (by simp)))
    (.mul (.coeff _) (.dx [i] (by simp)))) (.mul (.coeff _) (.dxx [i] (by simp)))

private lemma liftD (a : Jet D A u H) (i : Bool) {n : ℕ} {v : R} (h : Built D A u n v) :
    Built D A u (n+1) (D i v) := by
  induction h with
  | zero =>
    have hz := a.sub i u u
    simp only [sub_self] at hz
    rw [hz]
    exact .zero
  | coeff b => exact coeff_deriv a i b n
  | val w hw => exact .val (i::w) (by simpa using hw)
  | dx w hw =>
    rw [a.commute i false]
    exact .dx (i::w) (by simpa using hw)
  | dxx w hw =>
    rw [a.commute i false,a.commute i false]
    exact .dxx (i::w) (by simpa using hw)
  | add _ _ hx hy =>
    rw [a.add]
    exact .add hx hy
  | mul bx by' hx hy =>
    have weaken {t : R} (ht : Built D A u n t) : Built D A u (n+1) t := by
      induction ht with
      | zero => exact .zero
      | coeff b => exact .coeff b
      | val w hw => exact .val w (Nat.le.step hw)
      | dx w hw => exact .dx w (Nat.le.step hw)
      | dxx w hw => exact .dxx w (Nat.le.step hw)
      | add _ _ h1 h2 => exact .add h1 h2
      | mul _ _ h1 h2 => exact .mul h1 h2
    rw [a.mul]
    exact .add (.mul hx (weaken by')) (.mul (weaken bx) hy)

private lemma lower (a : Jet D A u H) (i : Bool) (w : List Bool) :
    Built D A u w.length (OMA.S_mo_462249.residual D A (word D u (i::w))) := by
  induction w generalizing i with
  | nil =>
    have h := congrArg (D i) a.eqn
    rw [a.commute i true,a.chain,a.commute i false u,a.commute i false (D false u),
      a.commute i false u] at h
    simp only [word,OMA.S_mo_462249.residual,h,List.length_nil]
    convert Built.zero (D := D) (A := A) (u := u) (n := 0) using 1
    ring
  | cons j w ih =>
    let v := word D u (j::w)
    have hr : OMA.S_mo_462249.residual D A (D i v) =
        D i (OMA.S_mo_462249.residual D A v) + D i (A [0])*v + D i (A [1])*D false v +
          D i (A [2])*D false (D false v) := by
      unfold OMA.S_mo_462249.residual
      simp only [a.sub,a.mul]
      rw [a.commute i true, a.commute i false v, a.commute i false (D false v),
        a.commute i false v]
      ring
    rw [word,hr]
    exact .add (.add (.add (liftD a i (ih j))
      (.mul (coeff_deriv a i _ _) (.val (j::w) le_rfl)))
        (.mul (coeff_deriv a i _ _) (.dx (j::w) le_rfl)))
          (.mul (coeff_deriv a i _ _) (.dxx (j::w) le_rfl))

private lemma bootstrap (a : Jet D A u H) (n : ℕ) (w : List Bool) (hw : w.length ≤ n) :
    full D H (word D u w) := by
  induction n generalizing w with
  | zero =>
    have : w = [] := by simpa using hw
    subst w
    exact a.init
  | succ n ih =>
    cases w with
    | nil => exact a.init
    | cons i w =>
      have hlen : w.length ≤ n := Nat.le_of_succ_le_succ hw
      apply a.schauder
      · have b := ih w hlen
        cases i
        · exact b.2.1
        · exact b.2.2.2
      · have mem {t : R} (ht : Built D A u w.length t) : t ∈ H := by
          induction ht with
          | zero => exact H.zero_mem
          | coeff b => exact a.coeff b
          | val s hs => exact (ih s (hs.trans hlen)).1
          | dx s hs => exact (ih s (hs.trans hlen)).2.1
          | dxx s hs => exact (ih s (hs.trans hlen)).2.2.1
          | add _ _ hx hy => exact H.add_mem hx hy
          | mul _ _ hx hy => exact H.mul_mem hx hy
        exact mem (lower a i w)

end Mixed462249
open Mixed462249

theorem OMA.solution : type_of% @OMA.S_mo_462249.main := by
  refine ⟨fun D A u H h w => bootstrap h w.length w le_rfl,?_,?_⟩
  · refine ⟨exp,exp_zero,Real.hasDerivAt_exp,fun M => ⟨|M|+1,by positivity,?_⟩⟩
    linarith [le_abs_self M,Real.add_one_le_exp (|M|+1)]
  · refine ⟨fun t => (1-t)⁻¹,by simp,?_,?_⟩
    · intro t ht
      simpa [div_eq_mul_inv,inv_pow] using!
        ((hasDerivAt_id' t).const_sub 1).inv (by linarith : 1-t ≠ 0)
    · intro M
      let c := |M|+2
      have hc : 1 < c := by unfold c; linarith [abs_nonneg M]
      have hc0 : 0 < c := by linarith
      refine ⟨1-c⁻¹,⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hc),
        sub_lt_self _ (inv_pos.mpr hc0)⟩,?_⟩
      simp only [sub_sub_cancel,inv_inv]
      unfold c
      linarith [le_abs_self M]

