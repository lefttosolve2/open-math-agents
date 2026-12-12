import OMAStatements.S_mo_423834
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_423834

namespace OMA.P_mo_423834

variable {n : ℕ} {k X D R : Type*} [CommRing k] [AddCommGroup D] [CommGroup R]
variable (C : CurveModulusData n k X D R)

lemma div_inv (f : R) : C.divMap f⁻¹ = -C.divMap f := by
  apply eq_neg_of_add_eq_zero_right
  rw [← C.divMap_mul, mul_inv_cancel, C.divMap_one]

lemma eval_inv (f : R) (i : Fin n) : C.evalAt f⁻¹ i = (C.evalAt f i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← C.evalAt_mul, mul_inv_cancel, C.evalAt_one]

lemma rep (f : R) : genJacIota C (Quotient.mk (torusSetoid n k) (C.evalAt f)) =
    Quotient.mk (genJacSetoid C) (C.divMap f) := by
  let g := Classical.choose (C.weak_approx (C.evalAt f))
  have hg : C.evalAt g = C.evalAt f := Classical.choose_spec (C.weak_approx (C.evalAt f))
  apply Quotient.sound
  change ∃ h : R, C.divMap g - C.divMap f = C.divMap h ∧
    ∃ c : Units k, ∀ i, C.evalAt h i = c
  refine ⟨g * f⁻¹, ?_, 1, fun i => ?_⟩
  · rw [C.divMap_mul, div_inv C, sub_eq_add_neg]
  · rw [C.evalAt_mul, eval_inv C, hg, mul_inv_cancel]

lemma surj : Function.Surjective (genJacPi C) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ d => exact ⟨Quotient.mk (genJacSetoid C) d, rfl⟩

lemma lift_aj (x : {x : X // ∀ i : Fin n, x ≠ C.p i}) :
    genJacPi C (genAJ C x) = ordAJ C x.1 :=
  Quotient.sound (C.classicalAJ_compat x)

end OMA.P_mo_423834

open OMA.P_mo_423834

theorem OMA.solution : type_of% @OMA.S_mo_423834.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k X D R _ _ _ C
    refine ⟨?_, ?_, ?_, surj C, ?_⟩
    · intro t s
      induction t using Quotient.inductionOn with
      | _ u =>
        induction s using Quotient.inductionOn with
        | _ v =>
          let f := Classical.choose (C.weak_approx u)
          let g := Classical.choose (C.weak_approx v)
          have hf : C.evalAt f = u := Classical.choose_spec (C.weak_approx u)
          have hg : C.evalAt g = v := Classical.choose_spec (C.weak_approx v)
          intro h
          have he : Quotient.mk (genJacSetoid C) (C.divMap f) =
              Quotient.mk (genJacSetoid C) (C.divMap g) := h
          obtain ⟨a, ha, c, hc⟩ := Quotient.exact he
          change C.divMap f - C.divMap g = C.divMap a at ha
          have hd : C.divMap (f * (a * g)⁻¹) = 0 := by
            rw [C.divMap_mul, div_inv C, C.divMap_mul, ← ha, sub_add_cancel, add_neg_cancel]
          obtain ⟨b, hb⟩ := C.ker_div_const _ hd
          apply Quotient.sound
          refine ⟨b * c, fun i => ?_⟩
          have hi := hb i
          rw [C.evalAt_mul, eval_inv C, C.evalAt_mul, hc i, hf, hg] at hi
          calc
            u i = (u i * (c * v i)⁻¹) * (c * v i) := by simp [mul_assoc]
            _ = (b * c) * v i := by rw [hi, mul_assoc]
    · intro t s
      induction t using Quotient.inductionOn with
      | _ u =>
        induction s using Quotient.inductionOn with
        | _ v =>
          obtain ⟨f, rfl⟩ := C.weak_approx u
          obtain ⟨g, rfl⟩ := C.weak_approx v
          change genJacIota C (Quotient.mk (torusSetoid n k) _) = _
          have he : (fun i => C.evalAt f i * C.evalAt g i) = C.evalAt (f * g) :=
            funext fun i => (C.evalAt_mul f g i).symm
          rw [he, rep C, rep C, rep C, C.divMap_mul]
          rfl
    · have he : (fun _ : Fin n => (1 : Units k)) = C.evalAt 1 :=
        funext fun i => (C.evalAt_one i).symm
      unfold torusOne
      rw [he, rep C, C.divMap_one]
      rfl
    · intro x
      induction x using Quotient.inductionOn with
      | _ d =>
        constructor
        · intro h
          have he : Quotient.mk (ordJacSetoid C) d = Quotient.mk (ordJacSetoid C) 0 := h
          obtain ⟨f, hf⟩ := Quotient.exact he
          change d - 0 = C.divMap f at hf
          exact ⟨_, (rep C f).trans (congrArg (Quotient.mk (genJacSetoid C))
            (by simpa only [sub_zero] using hf.symm))⟩
        · rintro ⟨t, ht⟩
          rw [← ht]
          induction t using Quotient.inductionOn with
          | _ u =>
            obtain ⟨f, rfl⟩ := C.weak_approx u
            rw [rep C]
            exact Quotient.sound ⟨f, sub_zero _⟩
  · intro m k _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      induction t using Quotient.inductionOn with
      | _ u =>
        apply Quotient.sound
        refine ⟨(u (Fin.last m))⁻¹, ?_⟩
        change ∀ i, Fin.snoc (α := fun _ => Units k) (fun j => u j.castSucc * (u (Fin.last m))⁻¹) 1 i = _
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp [mul_comm]
    · intro w
      funext i
      change Fin.snoc (α := fun _ => Units k) w 1 i.castSucc * (Fin.snoc (α := fun _ => Units k) w 1 (Fin.last m))⁻¹ = w i
      simp
    · intro a
      apply Subtype.ext
      funext i
      change Fin.snoc (α := fun _ => ℤ) (div0ToCoord a) (-∑ j, div0ToCoord a j) i = a.val i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, eq_comm]
        apply eq_neg_of_add_eq_zero_right
        simpa [Fin.sum_univ_castSucc, div0ToCoord, add_comm] using a.property
      · simp [div0ToCoord]
    · intro v
      funext i
      exact Fin.snoc_castSucc (α := fun _ => ℤ) _ v i
  · intro n k X D R _ _ _ C
    refine ⟨lift_aj C, fun hinj x y h => Subtype.ext (hinj ?_)⟩
    rw [← lift_aj C x, ← lift_aj C y, h]
  · intro k X D R _ _ _ C
    refine ⟨⟨?_, surj C⟩, ?_⟩
    · intro x y
      induction x using Quotient.inductionOn with
      | _ d =>
        induction y using Quotient.inductionOn with
        | _ e =>
          intro h
          have he : Quotient.mk (ordJacSetoid C) d = Quotient.mk (ordJacSetoid C) e := h
          obtain ⟨f, hf⟩ := Quotient.exact he
          exact Quotient.sound ⟨f, hf, C.evalAt f 0, fun i => by rw [Subsingleton.elim i 0]⟩
    · intro h
      obtain ⟨y, hy⟩ := surj C (ordAJ C (C.p 0))
      exact ⟨y, hy, fun x hx => x.property 0 (h.1 ((lift_aj C x).symm.trans
        ((congrArg (genJacPi C) hx).trans hy)))⟩
  · intro n hn i
    have h0 : 0 < n := by omega
    let a : Fin n := ⟨0, h0⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : b ≠ a := by
      intro h
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases hi : a = i
      · exact ⟨b, hi ▸ hab⟩
      · exact ⟨a, hi⟩
    exact ⟨j, hj, fun v s hi hj' => by rw [hi, hj']; omega⟩
  · intro m k _ p hp
    refine ⟨?_, ?_, ?_⟩
    · intro z hz i
      exact div_ne_zero (sub_ne_zero.mpr (hz i.castSucc)) (sub_ne_zero.mpr (hz _))
    · intro x y hx hy h
      let i : Fin (m + 1) := 0
      have he := congrFun h i
      unfold harariVolochMap at he
      have hc := (div_eq_div_iff (sub_ne_zero.mpr (hx _)) (sub_ne_zero.mpr (hy _))).mp he
      have hz : (p i.castSucc - p (Fin.last (m + 1))) * (x - y) = 0 := by
        linear_combination hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
        (sub_ne_zero.mpr (fun hp' => Fin.castSucc_ne_last i (hp hp'))))
    · intro z hz i j
      unfold harariVolochMap
      field_simp [sub_ne_zero.mpr (hz (Fin.last (m + 1)))]
      <;> ring
