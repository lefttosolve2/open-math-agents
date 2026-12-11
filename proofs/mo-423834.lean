import OMAStatements.S_mo_423834
import Mathlib

-- Problem: mo-423834
-- Upstream: https://mathoverflow.net/questions/423834
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_423834.main := by
  open OMA.S_mo_423834 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k X Div0 RegUnits _ _ _ C
    have hdinv : ∀ f : RegUnits, C.divMap f⁻¹ = -C.divMap f := fun f => by
      have h0 : C.divMap (f * f⁻¹) = 0 := by rw [mul_inv_cancel, C.divMap_one]
      rw [C.divMap_mul] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have heinv : ∀ (f : RegUnits) (i : Fin n), C.evalAt f⁻¹ i = (C.evalAt f i)⁻¹ := fun f i => by
      have h0 : C.evalAt (f * f⁻¹) i = 1 := by rw [mul_inv_cancel, C.evalAt_one]
      rw [C.evalAt_mul] at h0
      exact eq_inv_of_mul_eq_one_right h0
    have key : ∀ u : Fin n → Units k, ∃ f : RegUnits, C.evalAt f = u ∧
        OMA.S_mo_423834.genJacIota C (Quotient.mk (OMA.S_mo_423834.torusSetoid n k) u) =
          Quotient.mk (OMA.S_mo_423834.genJacSetoid C) (C.divMap f) :=
      fun u => ⟨_, Classical.choose_spec (C.weak_approx u), rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t1 t2 h
      obtain ⟨u, rfl⟩ := Quotient.exists_rep t1
      obtain ⟨v, rfl⟩ := Quotient.exists_rep t2
      obtain ⟨f, hf, hfι⟩ := key u
      obtain ⟨g, hg, hgι⟩ := key v
      rw [hfι, hgι] at h
      obtain ⟨h', hh, c, hc⟩ := Quotient.exact h
      have hF : C.divMap (f * g⁻¹ * h'⁻¹) = 0 := by
        rw [C.divMap_mul, C.divMap_mul, hdinv, hdinv, ← hh, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self]
      obtain ⟨c', hc'⟩ := C.ker_div_const _ hF
      apply Quotient.sound
      refine ⟨c' * c, fun i => ?_⟩
      have e := hc' i
      rw [C.evalAt_mul, C.evalAt_mul, heinv, heinv, hc i, hf, hg] at e
      rw [← e]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    · intro t1 t2
      obtain ⟨u, rfl⟩ := Quotient.exists_rep t1
      obtain ⟨v, rfl⟩ := Quotient.exists_rep t2
      obtain ⟨f, hf, hfι⟩ := key u
      obtain ⟨g, hg, hgι⟩ := key v
      obtain ⟨F, hF, hFι⟩ := key (fun i => u i * v i)
      show OMA.S_mo_423834.genJacIota C
          (Quotient.mk (OMA.S_mo_423834.torusSetoid n k) (fun i => u i * v i)) =
        OMA.S_mo_423834.genJacAdd C (OMA.S_mo_423834.genJacIota C (Quotient.mk _ u))
          (OMA.S_mo_423834.genJacIota C (Quotient.mk _ v))
      rw [hfι, hgι, hFι]
      apply Quotient.sound
      refine ⟨F * (f * g)⁻¹, ?_, 1, fun i => ?_⟩
      · rw [C.divMap_mul, hdinv, C.divMap_mul, sub_eq_add_neg]
      · rw [C.evalAt_mul, heinv, C.evalAt_mul, hf, hg, hF]
        exact mul_inv_cancel _
    · obtain ⟨f, hf, hι⟩ := key (fun _ => 1)
      show OMA.S_mo_423834.genJacIota C (Quotient.mk _ fun _ => 1) = _
      rw [hι]
      exact Quotient.sound ⟨f, sub_zero _, 1, fun i => congrFun hf i⟩
    · intro y
      obtain ⟨d, rfl⟩ := Quotient.exists_rep y
      exact ⟨Quotient.mk _ d, rfl⟩
    · intro x
      obtain ⟨d, rfl⟩ := Quotient.exists_rep x
      constructor
      · intro h
        have h' : Quotient.mk (OMA.S_mo_423834.ordJacSetoid C) d =
            Quotient.mk (OMA.S_mo_423834.ordJacSetoid C) 0 := h
        obtain ⟨f, hf⟩ := Quotient.exact h'
        rw [sub_zero] at hf
        refine ⟨Quotient.mk _ (C.evalAt f), ?_⟩
        obtain ⟨g, hg, hgι⟩ := key (C.evalAt f)
        rw [hgι]
        apply Quotient.sound
        refine ⟨g * f⁻¹, ?_, 1, fun i => ?_⟩
        · rw [C.divMap_mul, hdinv, hf, sub_eq_add_neg]
        · rw [C.evalAt_mul, heinv, hg]
          exact mul_inv_cancel _
      · rintro ⟨t, ht⟩
        obtain ⟨u, rfl⟩ := Quotient.exists_rep t
        obtain ⟨f, hf, hfι⟩ := key u
        rw [hfι] at ht
        rw [← ht]
        exact Quotient.sound (s := OMA.S_mo_423834.ordJacSetoid C) ⟨f, sub_zero _⟩
  · intro m k _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      obtain ⟨u, rfl⟩ := Quotient.exists_rep t
      apply Quotient.sound
      refine ⟨(u (Fin.last m))⁻¹, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · show Fin.snoc (α := fun _ => Units k)
          (fun i : Fin m => u i.castSucc * (u (Fin.last m))⁻¹) (1 : Units k)
          (Fin.last m) = _
        rw [Fin.snoc_last, inv_mul_cancel]
      · show Fin.snoc (α := fun _ => Units k)
          (fun i : Fin m => u i.castSucc * (u (Fin.last m))⁻¹) (1 : Units k)
          (Fin.castSucc j) = _
        rw [Fin.snoc_castSucc, mul_comm]
    · intro w
      funext i
      show Fin.snoc (α := fun _ => Units k) w (1 : Units k) i.castSucc *
        (Fin.snoc (α := fun _ => Units k) w (1 : Units k) (Fin.last m))⁻¹ = w i
      rw [Fin.snoc_castSucc, Fin.snoc_last, inv_one, mul_one]
    · intro a
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · show Fin.snoc (α := fun _ => ℤ) (fun i : Fin m => a.1 i.castSucc)
          (-∑ i : Fin m, a.1 i.castSucc) (Fin.last m) = _
        rw [Fin.snoc_last]
        have := a.2
        rw [Fin.sum_univ_castSucc] at this
        exact neg_eq_of_add_eq_zero_right this
      · show Fin.snoc (α := fun _ => ℤ) (fun i : Fin m => a.1 i.castSucc)
          (-∑ i : Fin m, a.1 i.castSucc) (Fin.castSucc j) = _
        rw [Fin.snoc_castSucc]
    · intro v
      funext i
      show Fin.snoc (α := fun _ => ℤ) v (-∑ i : Fin m, v i) i.castSucc = v i
      rw [Fin.snoc_castSucc]
  · intro n k X Div0 RegUnits _ _ _ C
    have hlift : ∀ x : {x : X // ∀ i : Fin n, x ≠ C.p i},
        OMA.S_mo_423834.genJacPi C (OMA.S_mo_423834.genAJ C x) =
          OMA.S_mo_423834.ordAJ C x.1 := fun x => by
      obtain ⟨f, hf⟩ := C.classicalAJ_compat x
      exact Quotient.sound (s := OMA.S_mo_423834.ordJacSetoid C) ⟨f, hf⟩
    refine ⟨hlift, fun hinj x y hxy => ?_⟩
    apply Subtype.ext
    apply hinj
    rw [← hlift, ← hlift, hxy]
  · intro k X Div0 RegUnits _ _ _ C
    have hlift : ∀ x : {x : X // ∀ i : Fin 1, x ≠ C.p i},
        OMA.S_mo_423834.genJacPi C (OMA.S_mo_423834.genAJ C x) =
          OMA.S_mo_423834.ordAJ C x.1 := fun x => by
      obtain ⟨f, hf⟩ := C.classicalAJ_compat x
      exact Quotient.sound (s := OMA.S_mo_423834.ordJacSetoid C) ⟨f, hf⟩
    have hsurj : Function.Surjective (OMA.S_mo_423834.genJacPi C) := by
      intro y
      obtain ⟨d, rfl⟩ := Quotient.exists_rep y
      exact ⟨Quotient.mk _ d, rfl⟩
    have hinj : Function.Injective (OMA.S_mo_423834.genJacPi C) := by
      intro a b h
      obtain ⟨a, rfl⟩ := Quotient.exists_rep a
      obtain ⟨b, rfl⟩ := Quotient.exists_rep b
      have h' : Quotient.mk (OMA.S_mo_423834.ordJacSetoid C) a =
          Quotient.mk (OMA.S_mo_423834.ordJacSetoid C) b := h
      obtain ⟨f, hf⟩ := Quotient.exact h'
      exact Quotient.sound ⟨f, hf, C.evalAt f 0, fun i => by rw [Subsingleton.elim i 0]⟩
    refine ⟨⟨hinj, hsurj⟩, fun hbij => ?_⟩
    obtain ⟨y, hy⟩ := hsurj (OMA.S_mo_423834.ordAJ C (C.p 0))
    refine ⟨y, hy, fun x hx => ?_⟩
    have e := hlift x
    rw [hx, hy] at e
    exact x.2 0 (hbij.1 e).symm
  · intro n hn i
    by_cases hi : i.val = 0
    · refine ⟨⟨1, by omega⟩, fun e => ?_, fun v s h1 h0 => ?_⟩
      · rw [Fin.ext_iff] at e; simp at e; omega
      · rw [h1, h0]; omega
    · refine ⟨⟨0, by omega⟩, fun e => ?_, fun v s h1 h0 => ?_⟩
      · rw [Fin.ext_iff] at e; simp at e; omega
      · rw [h1, h0]; omega
  · intro m k _ p hp
    refine ⟨fun z hz i => ?_, fun z1 z2 h1 h2 h => ?_, fun z hz i j => ?_⟩
    · unfold OMA.S_mo_423834.harariVolochMap
      exact div_ne_zero (sub_ne_zero.mpr (hz _)) (sub_ne_zero.mpr (hz _))
    · have e := congrFun h 0
      unfold OMA.S_mo_423834.harariVolochMap at e
      have hab : p (Fin.castSucc 0) ≠ p (Fin.last (m + 1)) := fun e' => by
        have := hp e'
        rw [Fin.ext_iff] at this
        simp at this
      have d1 := sub_ne_zero.mpr (h1 (Fin.last _))
      have d2 := sub_ne_zero.mpr (h2 (Fin.last _))
      rw [div_eq_div_iff d1 d2] at e
      have e2 : (p (Fin.castSucc 0) - p (Fin.last (m + 1))) * (z1 - z2) = 0 := by
        rw [show (p (Fin.castSucc 0) - p (Fin.last (m + 1))) * (z1 - z2) =
          (z1 - p (Fin.castSucc 0)) * (z2 - p (Fin.last (m + 1))) -
            (z2 - p (Fin.castSucc 0)) * (z1 - p (Fin.last (m + 1))) by ring]
        exact sub_eq_zero.mpr e
      rcases mul_eq_zero.mp e2 with h3 | h3
      · exact absurd (sub_eq_zero.mp h3) hab
      · exact sub_eq_zero.mp h3
    · unfold OMA.S_mo_423834.harariVolochMap
      have d := sub_ne_zero.mpr (hz (Fin.last _))
      rw [mul_div_assoc', mul_div_assoc', div_sub_div_same, div_eq_iff d]
      ring
