import OMAStatements.S_mo_423834
import Mathlib

/-!
All parts are unwindings of the quotient constructions. The key remark is that
`genJacIota C [u] = [div f]` for ANY `f` with `evalAt f = u` (two lifts differ by a function
with constant value `1` along `D`). Exactness then follows from `ker_div_const` and
`weak_approx`; the coordinate maps are `Fin.snoc` computations; the Abel-Jacobi statements
follow from `classicalAJ_compat`; and the genus-0 part is field arithmetic.
-/

open OMA.S_mo_423834 in
theorem OMA.solution : type_of% @OMA.S_mo_423834.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k X Div0 RegUnits _ _ _ C
    have dinv : ∀ f : RegUnits, C.divMap f⁻¹ = -C.divMap f := by
      intro f
      have h0 : C.divMap (f * f⁻¹) = 0 := by rw [mul_inv_cancel, C.divMap_one]
      rw [C.divMap_mul] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have einv : ∀ (f : RegUnits) (i : Fin n), C.evalAt f⁻¹ i = (C.evalAt f i)⁻¹ := by
      intro f i
      have h0 : C.evalAt (f * f⁻¹) i = 1 := by rw [mul_inv_cancel, C.evalAt_one]
      rw [C.evalAt_mul] at h0
      exact eq_inv_of_mul_eq_one_right h0
    have hio : ∀ (u : Fin n → Units k) (f : RegUnits), C.evalAt f = u →
        genJacIota C (Quotient.mk (torusSetoid n k) u) =
          Quotient.mk (genJacSetoid C) (C.divMap f) := by
      intro u f hf
      show Quotient.mk (genJacSetoid C) (C.divMap (Classical.choose (C.weak_approx u))) =
        Quotient.mk (genJacSetoid C) (C.divMap f)
      apply Quotient.sound
      refine ⟨Classical.choose (C.weak_approx u) * f⁻¹, ?_, 1, fun i => ?_⟩
      · rw [C.divMap_mul, dinv, sub_eq_add_neg]
      · rw [C.evalAt_mul, einv, Classical.choose_spec (C.weak_approx u), hf, mul_inv_cancel]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ h
      obtain ⟨u, rfl⟩ := Quotient.exists_rep t₁
      obtain ⟨v, rfl⟩ := Quotient.exists_rep t₂
      obtain ⟨fu, hfu⟩ := C.weak_approx u
      obtain ⟨fv, hfv⟩ := C.weak_approx v
      have h' := (hio u fu hfu).symm.trans (h.trans (hio v fv hfv))
      obtain ⟨f, hf, c, hc⟩ := Quotient.exact h'
      have hw : C.divMap (fu * fv⁻¹ * f⁻¹) = 0 := by
        rw [C.divMap_mul, C.divMap_mul, dinv, dinv, ← hf]
        abel
      obtain ⟨c', hc'⟩ := C.ker_div_const _ hw
      apply Quotient.sound
      refine ⟨c' * c, fun i => ?_⟩
      have h1 := hc' i
      rw [C.evalAt_mul, C.evalAt_mul, einv, einv, hfu, hfv, hc] at h1
      rw [← h1, inv_mul_cancel_right, inv_mul_cancel_right]
    · intro t₁ t₂
      obtain ⟨u, rfl⟩ := Quotient.exists_rep t₁
      obtain ⟨v, rfl⟩ := Quotient.exists_rep t₂
      obtain ⟨fu, hfu⟩ := C.weak_approx u
      obtain ⟨fv, hfv⟩ := C.weak_approx v
      have s1 : genJacIota C (torusMul (Quotient.mk (torusSetoid n k) u)
          (Quotient.mk (torusSetoid n k) v)) =
          Quotient.mk (genJacSetoid C) (C.divMap (fu * fv)) :=
        hio (fun i => u i * v i) (fu * fv) (by
          funext i
          rw [C.evalAt_mul, hfu, hfv])
      have s2 : Quotient.mk (genJacSetoid C) (C.divMap (fu * fv)) =
          genJacAdd C (Quotient.mk (genJacSetoid C) (C.divMap fu))
            (Quotient.mk (genJacSetoid C) (C.divMap fv)) :=
        congrArg (Quotient.mk (genJacSetoid C)) (C.divMap_mul fu fv)
      exact s1.trans (s2.trans
        (congrArg₂ (genJacAdd C) (hio u fu hfu) (hio v fv hfv)).symm)
    · exact (hio (fun _ => 1) 1 (funext fun i => C.evalAt_one i)).trans
        (congrArg (Quotient.mk (genJacSetoid C)) C.divMap_one)
    · intro y
      obtain ⟨d, rfl⟩ := Quotient.exists_rep y
      exact ⟨Quotient.mk (genJacSetoid C) d, rfl⟩
    · intro x
      obtain ⟨d, rfl⟩ := Quotient.exists_rep x
      constructor
      · intro h
        have h' : Quotient.mk (ordJacSetoid C) d = Quotient.mk (ordJacSetoid C) 0 := h
        obtain ⟨f, hf⟩ := Quotient.exact h'
        refine ⟨Quotient.mk (torusSetoid n k) (C.evalAt f), (hio _ f rfl).trans ?_⟩
        apply Quotient.sound
        refine ⟨1, ?_, 1, C.evalAt_one⟩
        rw [C.divMap_one, ← hf, sub_zero, sub_self]
      · rintro ⟨t, ht⟩
        obtain ⟨u, rfl⟩ := Quotient.exists_rep t
        obtain ⟨f, hf⟩ := C.weak_approx u
        have ht' := (hio u f hf).symm.trans ht
        obtain ⟨g, hg, -⟩ := Quotient.exact ht'
        show Quotient.mk (ordJacSetoid C) d = Quotient.mk (ordJacSetoid C) 0
        apply Quotient.sound
        refine ⟨f * g⁻¹, ?_⟩
        rw [C.divMap_mul, dinv, ← hg]
        abel
  · intro m k _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      obtain ⟨u, rfl⟩ := Quotient.exists_rep t
      show Quotient.mk (torusSetoid (m + 1) k)
          (Fin.snoc (fun i : Fin m => u i.castSucc * (u (Fin.last m))⁻¹) 1) =
        Quotient.mk (torusSetoid (m + 1) k) u
      apply Quotient.sound
      refine ⟨(u (Fin.last m))⁻¹, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, inv_mul_cancel]
      · rw [Fin.snoc_castSucc, mul_comm]
    · intro w
      funext i
      show (Fin.snoc w 1 : Fin (m + 1) → Units k) i.castSucc *
          ((Fin.snoc w 1 : Fin (m + 1) → Units k) (Fin.last m))⁻¹ = w i
      rw [Fin.snoc_castSucc, Fin.snoc_last, inv_one, mul_one]
    · intro a
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · show (Fin.snoc (fun j : Fin m => a.1 j.castSucc) (-∑ j : Fin m, a.1 j.castSucc) :
            Fin (m + 1) → ℤ) (Fin.last m) = a.1 (Fin.last m)
        rw [Fin.snoc_last]
        have h : ∑ i : Fin (m + 1), a.1 i = 0 := a.2
        rw [Fin.sum_univ_castSucc] at h
        linarith
      · show (Fin.snoc (fun j : Fin m => a.1 j.castSucc) (-∑ j : Fin m, a.1 j.castSucc) :
            Fin (m + 1) → ℤ) j.castSucc = a.1 j.castSucc
        rw [Fin.snoc_castSucc]
    · intro v
      funext i
      show (Fin.snoc v (-∑ j : Fin m, v j) : Fin (m + 1) → ℤ) i.castSucc = v i
      rw [Fin.snoc_castSucc]
  · intro n k X Div0 RegUnits _ _ _ C
    have hpi : ∀ x : {x : X // ∀ i : Fin n, x ≠ C.p i},
        genJacPi C (genAJ C x) = ordAJ C x.1 := by
      intro x
      show Quotient.mk (ordJacSetoid C) (C.ajDiv x) =
        Quotient.mk (ordJacSetoid C) (C.classicalAJ x.1)
      apply Quotient.sound
      exact C.classicalAJ_compat x
    refine ⟨hpi, ?_⟩
    intro hinj x y hxy
    have h := congrArg (genJacPi C) hxy
    exact Subtype.ext (hinj ((hpi x).symm.trans (h.trans (hpi y))))
  · intro k X Div0 RegUnits _ _ _ C
    have hpi : ∀ x : {x : X // ∀ i : Fin 1, x ≠ C.p i},
        genJacPi C (genAJ C x) = ordAJ C x.1 := by
      intro x
      show Quotient.mk (ordJacSetoid C) (C.ajDiv x) =
        Quotient.mk (ordJacSetoid C) (C.classicalAJ x.1)
      apply Quotient.sound
      exact C.classicalAJ_compat x
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b h
      obtain ⟨d₁, rfl⟩ := Quotient.exists_rep a
      obtain ⟨d₂, rfl⟩ := Quotient.exists_rep b
      have h' : Quotient.mk (ordJacSetoid C) d₁ = Quotient.mk (ordJacSetoid C) d₂ := h
      obtain ⟨f, hf⟩ := Quotient.exact h'
      apply Quotient.sound
      exact ⟨f, hf, C.evalAt f 0, fun i => by rw [Subsingleton.elim i 0]⟩
    · intro y
      obtain ⟨d, rfl⟩ := Quotient.exists_rep y
      exact ⟨Quotient.mk (genJacSetoid C) d, rfl⟩
    · intro hbij
      refine ⟨Quotient.mk (genJacSetoid C) (C.classicalAJ (C.p 0)), rfl, ?_⟩
      intro x hx
      have h := congrArg (genJacPi C) hx
      have h2 : ordAJ C x.1 = ordAJ C (C.p 0) := (hpi x).symm.trans h
      exact x.2 0 (hbij.1 h2)
  · intro n hn i
    have key : ∀ j : Fin n, j ≠ i → (j ≠ i ∧ ∀ (v : Fin n → ℤ) (s : ℤ),
        v i = 1 → v j = 0 → v i - s ≠ v j - s) :=
      fun j hj => ⟨hj, fun v s h1 h0 => by
        rw [h1, h0]
        omega⟩
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, key _ (fun h => by
        have h2 : (1 : ℕ) = i.val := congrArg Fin.val h
        omega)⟩
    · exact ⟨⟨0, by omega⟩, key _ (fun h => by
        have h2 : (0 : ℕ) = i.val := congrArg Fin.val h
        omega)⟩
  · intro m k _ p hp
    refine ⟨?_, ?_, ?_⟩
    · intro z hz i
      show (z - p i.castSucc) / (z - p (Fin.last (m + 1))) ≠ 0
      exact div_ne_zero (sub_ne_zero.mpr (hz _)) (sub_ne_zero.mpr (hz _))
    · intro z₁ z₂ h1 h2 h
      have h0 : (z₁ - p (Fin.castSucc 0)) / (z₁ - p (Fin.last (m + 1))) =
          (z₂ - p (Fin.castSucc 0)) / (z₂ - p (Fin.last (m + 1))) := congrFun h 0
      have hab : p (Fin.castSucc 0) ≠ p (Fin.last (m + 1)) :=
        fun e => absurd (hp e) (Fin.castSucc_lt_last 0).ne
      have d1 := sub_ne_zero.mpr (h1 (Fin.last (m + 1)))
      have d2 := sub_ne_zero.mpr (h2 (Fin.last (m + 1)))
      rw [div_eq_div_iff d1 d2] at h0
      have h3 : (z₁ - z₂) * (p (Fin.castSucc 0) - p (Fin.last (m + 1))) = 0 := by
        linear_combination h0
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact sub_eq_zero.mp h4
      · exact absurd (sub_eq_zero.mp h4) hab
    · intro z hz i j
      have d := sub_ne_zero.mpr (hz (Fin.last (m + 1)))
      show (p j.castSucc - p (Fin.last (m + 1))) *
          ((z - p i.castSucc) / (z - p (Fin.last (m + 1)))) -
          (p i.castSucc - p (Fin.last (m + 1))) *
          ((z - p j.castSucc) / (z - p (Fin.last (m + 1)))) =
          p j.castSucc - p i.castSucc
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff d]
      ring
