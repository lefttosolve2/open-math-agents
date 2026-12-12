import OMAStatements.S_mo_278816
import Mathlib

/-!
Every part is elementary algebra over a commutative ring. Part 1 uses the explicit
isomorphism (x, y) ↦ (x t⁻¹, y). Part 2 is definitional unfolding. Part 3 follows from the
hypotheses. For Part 4c, any additive, homogeneous E' with [H, E'] = 2E' and [E', F] = H is
computed on the four basis vectors (using that 2 and 3 are non-zero-divisors) and then on
all vectors by linearity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_278816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ hK
    refine ⟨fun x y => ⟨fun h => (hK x y h).symm, ?_⟩, fun x y => ?_, fun t t_inv ht => ?_⟩
    · rintro (h | h)
      · rw [h, mul_zero]
      · rw [h, zero_mul]
    · rw [Prod.mk.injEq, and_comm]
    · refine ⟨fun p => (p.1 * t_inv, p.2), fun q => (q.1 * t, q.2), ?_, ?_, ?_, ?_⟩
      · intro p hp
        show p.1 * t_inv * p.2 = 1
        linear_combination t_inv * hp + ht
      · intro q hq
        show q.1 * t * q.2 = t
        linear_combination t * hq
      · intro p _
        show (p.1 * t_inv * t, p.2) = p
        refine Prod.ext ?_ rfl
        show p.1 * t_inv * t = p.1
        linear_combination p.1 * ht
      · intro q _
        show (q.1 * t * t_inv, q.2) = q
        refine Prod.ext ?_ rfl
        show q.1 * t * t_inv = q.1
        linear_combination q.1 * ht
  · intro K _ canX canY varX varY NO TO TinvO
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, ?_, fun p => ⟨?_, ?_⟩, fun a => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl,
      fun p => ?_, fun p => ?_, fun _ hp => ⟨hp, hp⟩, fun _ => rfl, fun _ => rfl⟩
    · intro h heq
      exact h (congrArg Prod.snd heq)
    · exact Prod.ext rfl (sub_add_cancel p.2 p.1)
    · exact Prod.ext rfl (add_sub_cancel_right p.2 p.1)
    · exact Prod.ext rfl (add_zero a)
    · exact Prod.ext rfl (add_zero b)
    · constructor
      · rintro ⟨q, rfl⟩
        rfl
      · intro h
        exact ⟨(p.2, 0), Prod.ext h.symm rfl⟩
    · constructor
      · intro h
        exact congrArg Prod.snd h
      · intro h
        exact Prod.ext rfl h
  · intro R V _ _ _ N Wm1 W0 _ hWm1 hW0 hW0' hWm1'
    refine ⟨fun w => ⟨hWm1' w, ?_⟩, fun v => ⟨hW0 v, fun h => ?_⟩⟩
    · rintro ⟨v, rfl⟩
      exact hWm1 v
    · have := hW0' v 0 (by rw [h, map_zero])
      rwa [sub_zero] at this
  · intro K _ h2 h3 Gr H F E addGr subGr smulGr
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun E' hadd hsmul hHE hEF => ?_⟩
    · refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp only [H, E, subGr, smulGr] <;> ring
    · refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp only [H, F, subGr, smulGr] <;> ring
    · refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp only [H, E, F, subGr] <;> ring
    · intro v1 v0
      refine ⟨?_, rfl, rfl, rfl, Prod.ext rfl (Prod.ext rfl neg_zero), rfl, rfl⟩
      show (v.1 + 0, (0 + v.2.1.1, 0 + v.2.1.2), v.2.2 + 0) = v
      exact Prod.ext (add_zero _) (Prod.ext (Prod.ext (zero_add _) (zero_add _)) (add_zero _))
    · have h0 : E' ((0, (0, 0), 0) : K × (K × K) × K) = (0, (0, 0), 0) := by
        have h := hsmul 0 (0, (0, 0), 0)
        simp only [smulGr, zero_mul] at h
        exact h
      have ha : E' ((1, (0, 0), 0) : K × (K × K) × K) = (0, (0, 0), 0) := by
        have h := hHE (1, (0, 0), 0)
        have hH : H (1, (0, 0), 0) = (1, (0, 0), 0) := Prod.ext rfl (Prod.ext rfl neg_zero)
        rw [hH] at h
        have c1 : (E' (1, (0, 0), 0)).1 - (E' (1, (0, 0), 0)).1 = 2 * (E' (1, (0, 0), 0)).1 :=
          congrArg Prod.fst h
        have c2 : (0 : K) - (E' (1, (0, 0), 0)).2.1.1 = 2 * (E' (1, (0, 0), 0)).2.1.1 :=
          congrArg (fun w => w.2.1.1) h
        have c3 : (0 : K) - (E' (1, (0, 0), 0)).2.1.2 = 2 * (E' (1, (0, 0), 0)).2.1.2 :=
          congrArg (fun w => w.2.1.2) h
        have c4 : -(E' (1, (0, 0), 0)).2.2 - (E' (1, (0, 0), 0)).2.2 =
            2 * (E' (1, (0, 0), 0)).2.2 :=
          congrArg (fun w => w.2.2) h
        have e1 : (E' (1, (0, 0), 0)).1 = 0 := h2 _ (by linear_combination -c1)
        have e2 : (E' (1, (0, 0), 0)).2.1.1 = 0 := h3 _ (by linear_combination -c2)
        have e3 : (E' (1, (0, 0), 0)).2.1.2 = 0 := h3 _ (by linear_combination -c3)
        have e4 : (E' (1, (0, 0), 0)).2.2 = 0 := h2 _ (h2 _ (by linear_combination -c4))
        exact Prod.ext e1 (Prod.ext (Prod.ext e2 e3) e4)
      have hb : E' ((0, (1, 0), 0) : K × (K × K) × K) = (0, (0, 0), 0) := by
        have h := hHE (0, (1, 0), 0)
        have hH : H (0, (1, 0), 0) = (0, (0, 0), 0) := Prod.ext rfl (Prod.ext rfl neg_zero)
        rw [hH, h0] at h
        have c1 : (E' (0, (1, 0), 0)).1 - 0 = 2 * (E' (0, (1, 0), 0)).1 := congrArg Prod.fst h
        have c2 : (0 : K) - 0 = 2 * (E' (0, (1, 0), 0)).2.1.1 := congrArg (fun w => w.2.1.1) h
        have c3 : (0 : K) - 0 = 2 * (E' (0, (1, 0), 0)).2.1.2 := congrArg (fun w => w.2.1.2) h
        have c4 : -(E' (0, (1, 0), 0)).2.2 - 0 = 2 * (E' (0, (1, 0), 0)).2.2 :=
          congrArg (fun w => w.2.2) h
        have e1 : (E' (0, (1, 0), 0)).1 = 0 := by linear_combination -c1
        have e2 : (E' (0, (1, 0), 0)).2.1.1 = 0 := h2 _ (by linear_combination -c2)
        have e3 : (E' (0, (1, 0), 0)).2.1.2 = 0 := h2 _ (by linear_combination -c3)
        have e4 : (E' (0, (1, 0), 0)).2.2 = 0 := h3 _ (by linear_combination -c4)
        exact Prod.ext e1 (Prod.ext (Prod.ext e2 e3) e4)
      have hc : E' ((0, (0, 1), 0) : K × (K × K) × K) = (0, (0, 0), 0) := by
        have h := hHE (0, (0, 1), 0)
        have hH : H (0, (0, 1), 0) = (0, (0, 0), 0) := Prod.ext rfl (Prod.ext rfl neg_zero)
        rw [hH, h0] at h
        have c1 : (E' (0, (0, 1), 0)).1 - 0 = 2 * (E' (0, (0, 1), 0)).1 := congrArg Prod.fst h
        have c2 : (0 : K) - 0 = 2 * (E' (0, (0, 1), 0)).2.1.1 := congrArg (fun w => w.2.1.1) h
        have c3 : (0 : K) - 0 = 2 * (E' (0, (0, 1), 0)).2.1.2 := congrArg (fun w => w.2.1.2) h
        have c4 : -(E' (0, (0, 1), 0)).2.2 - 0 = 2 * (E' (0, (0, 1), 0)).2.2 :=
          congrArg (fun w => w.2.2) h
        have e1 : (E' (0, (0, 1), 0)).1 = 0 := by linear_combination -c1
        have e2 : (E' (0, (0, 1), 0)).2.1.1 = 0 := h2 _ (by linear_combination -c2)
        have e3 : (E' (0, (0, 1), 0)).2.1.2 = 0 := h2 _ (by linear_combination -c3)
        have e4 : (E' (0, (0, 1), 0)).2.2 = 0 := h3 _ (by linear_combination -c4)
        exact Prod.ext e1 (Prod.ext (Prod.ext e2 e3) e4)
      have hd : E' ((0, (0, 0), 1) : K × (K × K) × K) = (1, (0, 0), 0) := by
        have h := hHE (0, (0, 0), 1)
        have hH : H (0, (0, 0), 1) = smulGr (-1) (0, (0, 0), 1) := by
          refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp only [H, smulGr] <;> ring
        rw [hH, hsmul] at h
        have g := hEF (1, (0, 0), 0)
        have hF : F (1, (0, 0), 0) = (0, (0, 0), 1) := rfl
        rw [hF] at g
        have c2 : (0 : K) - -1 * (E' (0, (0, 0), 1)).2.1.1 = 2 * (E' (0, (0, 0), 1)).2.1.1 :=
          congrArg (fun w => w.2.1.1) h
        have c3 : (0 : K) - -1 * (E' (0, (0, 0), 1)).2.1.2 = 2 * (E' (0, (0, 0), 1)).2.1.2 :=
          congrArg (fun w => w.2.1.2) h
        have c4 : -(E' (0, (0, 0), 1)).2.2 - -1 * (E' (0, (0, 0), 1)).2.2 =
            2 * (E' (0, (0, 0), 1)).2.2 :=
          congrArg (fun w => w.2.2) h
        have d1 : (E' (0, (0, 0), 1)).1 - 0 = 1 := congrArg Prod.fst g
        have e1 : (E' (0, (0, 0), 1)).1 = 1 := by linear_combination d1
        have e2 : (E' (0, (0, 0), 1)).2.1.1 = 0 := by linear_combination -c2
        have e3 : (E' (0, (0, 0), 1)).2.1.2 = 0 := by linear_combination -c3
        have e4 : (E' (0, (0, 0), 1)).2.2 = 0 := h2 _ (by linear_combination -c4)
        exact Prod.ext e1 (Prod.ext (Prod.ext e2 e3) e4)
      rintro ⟨a, ⟨b, c⟩, d⟩
      have hdec : ((a, (b, c), d) : K × (K × K) × K) =
          addGr (smulGr a (1, (0, 0), 0)) (addGr (smulGr b (0, (1, 0), 0))
            (addGr (smulGr c (0, (0, 1), 0)) (smulGr d (0, (0, 0), 1)))) := by
        refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp only [addGr, smulGr] <;> ring
      rw [hdec, hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul, ha, hb, hc, hd]
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp only [addGr, smulGr, E] <;> ring
