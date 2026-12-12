import OMAStatements.S_mo_280608
import Mathlib

/-!
Part 1: evaluate the three indicial identities at 0, 1, 2 (resp. 0, -1, -2) to read off
the nine coefficients and the Fuchs relation; the converse is a polynomial identity.
Part 3: the sliding window satisfies the four-term recurrence by definition, the
denominators are the non-vanishing indicial values, and uniqueness is strong induction.
Part 4: the first Frobenius coefficient depends affinely on the accessory parameter.
Part 5 is arithmetic.
-/

open OMA.S_mo_280608 in
theorem OMA.solution : type_of% @OMA.S_mo_280608.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ E α β γ
    obtain ⟨a0, a1, b0, b1, b2, c0, c1, c2, c3⟩ := E
    constructor
    · rintro ⟨h0, h1, hinf⟩
      have p0 : (0 : K) * (0 - 1) * (0 - 2) + a0 * 0 * (0 - 1) + b0 * 0 + c0 =
          (0 - α 0) * (0 - α 1) * (0 - α 2) := h0 0
      have p1 : (1 : K) * (1 - 1) * (1 - 2) + a0 * 1 * (1 - 1) + b0 * 1 + c0 =
          (1 - α 0) * (1 - α 1) * (1 - α 2) := h0 1
      have p2 : (2 : K) * (2 - 1) * (2 - 2) + a0 * 2 * (2 - 1) + b0 * 2 + c0 =
          (2 - α 0) * (2 - α 1) * (2 - α 2) := h0 2
      have q0 : (0 : K) * (0 - 1) * (0 - 2) + a1 * 0 * (0 - 1) + b1 * 0 + c1 =
          (0 - β 0) * (0 - β 1) * (0 - β 2) := h1 0
      have q1 : (1 : K) * (1 - 1) * (1 - 2) + a1 * 1 * (1 - 1) + b1 * 1 + c1 =
          (1 - β 0) * (1 - β 1) * (1 - β 2) := h1 1
      have q2 : (2 : K) * (2 - 1) * (2 - 2) + a1 * 2 * (2 - 1) + b1 * 2 + c1 =
          (2 - β 0) * (2 - β 1) * (2 - β 2) := h1 2
      have r0 : (0 : K) * (0 + 1) * (0 + 2) - (a0 + a1) * 0 * (0 + 1) +
          (b0 + b1 + b2) * 0 - (c0 + c1 + c2 + c3) =
          (0 - γ 0) * (0 - γ 1) * (0 - γ 2) := hinf 0
      have r1 : (-1 : K) * (-1 + 1) * (-1 + 2) - (a0 + a1) * (-1) * (-1 + 1) +
          (b0 + b1 + b2) * (-1) - (c0 + c1 + c2 + c3) =
          (-1 - γ 0) * (-1 - γ 1) * (-1 - γ 2) := hinf (-1)
      have r2 : (-2 : K) * (-2 + 1) * (-2 + 2) - (a0 + a1) * (-2) * (-2 + 1) +
          (b0 + b1 + b2) * (-2) - (c0 + c1 + c2 + c3) =
          (-2 - γ 0) * (-2 - γ 1) * (-2 - γ 2) := hinf (-2)
      have hc0 : c0 = -(α 0 * α 1 * α 2) := by linear_combination p0
      have hc1 : c1 = -(β 0 * β 1 * β 2) := by linear_combination q0
      have hb0 : b0 = (α 0 * α 1 + α 1 * α 2 + α 2 * α 0) - (α 0 + α 1 + α 2) + 1 := by
        linear_combination p1 - p0
      have hb1 : b1 = (β 0 * β 1 + β 1 * β 2 + β 2 * β 0) - (β 0 + β 1 + β 2) + 1 := by
        linear_combination q1 - q0
      have ha0' : 2 * (a0 - (3 - (α 0 + α 1 + α 2))) = 0 := by
        linear_combination p2 - 2 * hb0 - hc0
      have ha0 : a0 = 3 - (α 0 + α 1 + α 2) :=
        sub_eq_zero.mp ((mul_eq_zero.mp ha0').resolve_left two_ne_zero)
      have ha1' : 2 * (a1 - (3 - (β 0 + β 1 + β 2))) = 0 := by
        linear_combination q2 - 2 * hb1 - hc1
      have ha1 : a1 = 3 - (β 0 + β 1 + β 2) :=
        sub_eq_zero.mp ((mul_eq_zero.mp ha1').resolve_left two_ne_zero)
      have hF' : 2 * ((α 0 + α 1 + α 2) + (β 0 + β 1 + β 2) + (γ 0 + γ 1 + γ 2) - 3) = 0 := by
        linear_combination r2 - 2 * r1 + r0 + 2 * ha0 + 2 * ha1
      have hF : (α 0 + α 1 + α 2) + (β 0 + β 1 + β 2) + (γ 0 + γ 1 + γ 2) = 3 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hF').resolve_left two_ne_zero)
      have hb2 : b2 = (γ 0 * γ 1 + γ 1 * γ 2 + γ 2 * γ 0) - (α 0 * α 1 + α 1 * α 2 + α 2 * α 0) -
          (β 0 * β 1 + β 1 * β 2 + β 2 * β 0) + 2 := by
        linear_combination -(r1 - r0) - hb0 - hb1 + hF
      have hc3 : c3 = α 0 * α 1 * α 2 + β 0 * β 1 * β 2 + γ 0 * γ 1 * γ 2 - c2 := by
        linear_combination -r0 - hc0 - hc1
      have hE : Fuchsian3.mk a0 a1 b0 b1 b2 c0 c1 c2 c3 =
          Fuchsian3.mk (3 - sym1 α) (3 - sym1 β) (sym2 α - sym1 α + 1) (sym2 β - sym1 β + 1)
            (sym2 γ - sym2 α - sym2 β + 2) (-sym3 α) (-sym3 β) c2
            (sym3 α + sym3 β + sym3 γ - c2) := by
        rw [Fuchsian3.mk.injEq]
        exact ⟨ha0, ha1, hb0, hb1, hb2, hc0, hc1, rfl, hc3⟩
      exact ⟨hF, hE⟩
    · rintro ⟨hF0, hE0⟩
      have hF : (α 0 + α 1 + α 2) + (β 0 + β 1 + β 2) + (γ 0 + γ 1 + γ 2) = 3 := hF0
      have hE : Fuchsian3.mk a0 a1 b0 b1 b2 c0 c1 c2 c3 =
          Fuchsian3.mk (3 - (α 0 + α 1 + α 2)) (3 - (β 0 + β 1 + β 2))
            ((α 0 * α 1 + α 1 * α 2 + α 2 * α 0) - (α 0 + α 1 + α 2) + 1)
            ((β 0 * β 1 + β 1 * β 2 + β 2 * β 0) - (β 0 + β 1 + β 2) + 1)
            ((γ 0 * γ 1 + γ 1 * γ 2 + γ 2 * γ 0) - (α 0 * α 1 + α 1 * α 2 + α 2 * α 0) -
              (β 0 * β 1 + β 1 * β 2 + β 2 * β 0) + 2)
            (-(α 0 * α 1 * α 2)) (-(β 0 * β 1 * β 2)) c2
            (α 0 * α 1 * α 2 + β 0 * β 1 * β 2 + γ 0 * γ 1 * γ 2 - c2) := hE0
      rw [Fuchsian3.mk.injEq] at hE
      obtain ⟨ha0, ha1, hb0, hb1, hb2, hc0, hc1, -, hc3⟩ := hE
      refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
      · change r * (r - 1) * (r - 2) + a0 * r * (r - 1) + b0 * r + c0 =
          (r - α 0) * (r - α 1) * (r - α 2)
        rw [ha0, hb0, hc0]
        ring
      · change r * (r - 1) * (r - 2) + a1 * r * (r - 1) + b1 * r + c1 =
          (r - β 0) * (r - β 1) * (r - β 2)
        rw [ha1, hb1, hc1]
        ring
      · change r * (r + 1) * (r + 2) - (a0 + a1) * r * (r + 1) + (b0 + b1 + b2) * r -
          (c0 + c1 + c2 + c3) = (r - γ 0) * (r - γ 1) * (r - γ 2)
        rw [ha0, ha1, hb0, hb1, hb2, hc0, hc1, hc3]
        linear_combination r ^ 2 * hF
  · intro K _ E r
    change -(r * (r - 1) * (r - 2) + (E.a0 + E.a1) * r * (r - 1) +
        (E.b0 + E.b1 + E.b2) * r + (E.c0 + E.c1 + E.c2 + E.c3)) =
      (-r) * (-r + 1) * (-r + 2) - (E.a0 + E.a1) * (-r) * (-r + 1) +
        (E.b0 + E.b1 + E.b2) * (-r) - (E.c0 + E.c1 + E.c2 + E.c3)
    ring
  · intro K _ E α hα hne
    have hu : ∀ m, frobeniusSeries E α m = (frobeniusStep E α m).1 := fun _ => rfl
    have stS : ∀ m, frobeniusStep E α (m + 1) =
        ((frobeniusStep E α m).2.1, (frobeniusStep E α m).2.2,
          -(polyP1 E (α + ((m + 2 : ℕ) : K)) * (frobeniusStep E α m).2.2 +
            polyP2 E (α + ((m + 1 : ℕ) : K)) * (frobeniusStep E α m).2.1 +
            polyP3 E (α + ((m : ℕ) : K)) * (frobeniusStep E α m).1) /
            polyP0 E (α + ((m + 3 : ℕ) : K))) := fun _ => rfl
    have link1 : ∀ m, (frobeniusStep E α m).2.1 = frobeniusSeries E α (m + 1) :=
      fun m => (congrArg Prod.fst (stS m)).symm
    have link2 : ∀ m, (frobeniusStep E α m).2.2 = frobeniusSeries E α (m + 2) :=
      fun m => (congrArg (fun p : K × K × K => p.2.1) (stS m)).symm.trans (link1 (m + 1))
    have rec3 : ∀ m, frobeniusSeries E α (m + 3) =
        -(polyP1 E (α + ((m + 2 : ℕ) : K)) * frobeniusSeries E α (m + 2) +
          polyP2 E (α + ((m + 1 : ℕ) : K)) * frobeniusSeries E α (m + 1) +
          polyP3 E (α + ((m : ℕ) : K)) * frobeniusSeries E α m) /
          polyP0 E (α + ((m + 3 : ℕ) : K)) := by
      intro m
      have h1 : (frobeniusStep E α (m + 1)).2.2 =
          -(polyP1 E (α + ((m + 2 : ℕ) : K)) * (frobeniusStep E α m).2.2 +
            polyP2 E (α + ((m + 1 : ℕ) : K)) * (frobeniusStep E α m).2.1 +
            polyP3 E (α + ((m : ℕ) : K)) * (frobeniusStep E α m).1) /
            polyP0 E (α + ((m + 3 : ℕ) : K)) :=
        congrArg (fun p : K × K × K => p.2.2) (stS m)
      rw [link2 m, link1 m, ← hu m, link2 (m + 1)] at h1
      exact h1
    have u0 : frobeniusSeries E α 0 = 1 := rfl
    have u1 : frobeniusSeries E α 1 = -(polyP1 E α * 1) / polyP0 E (α + 1) := rfl
    have u2 : frobeniusSeries E α 2 =
        -(polyP1 E (α + 1) * frobeniusSeries E α 1 + polyP2 E α * frobeniusSeries E α 0) /
          polyP0 E (α + 2) := rfl
    have d1 : polyP0 E (α + 1) ≠ 0 := by
      have h := hne 1 le_rfl
      rw [Nat.cast_one] at h
      exact h
    have d2 : polyP0 E (α + 2) ≠ 0 := by
      have h := hne 2 (by norm_num)
      rw [Nat.cast_ofNat] at h
      exact h
    have d3 : ∀ m : ℕ, polyP0 E (α + ((m + 3 : ℕ) : K)) ≠ 0 := fun m => hne (m + 3) (by omega)
    refine ⟨u0, ?_, ?_⟩
    · intro m
      rcases m with _ | _ | _ | m
      · change polyP0 E α * frobeniusSeries E α 0 = 0
        rw [u0, mul_one]
        exact hα
      · change polyP0 E (α + 1) * frobeniusSeries E α 1 + polyP1 E α * frobeniusSeries E α 0 = 0
        rw [u1, u0]
        linear_combination (-(polyP1 E α)) * (mul_inv_cancel₀ d1)
      · change polyP0 E (α + 2) * frobeniusSeries E α 2 +
          polyP1 E (α + 1) * frobeniusSeries E α 1 + polyP2 E α * frobeniusSeries E α 0 = 0
        rw [u2]
        linear_combination (-(polyP1 E (α + 1) * frobeniusSeries E α 1 +
          polyP2 E α * frobeniusSeries E α 0)) * (mul_inv_cancel₀ d2)
      · change polyP0 E (α + ((m + 3 : ℕ) : K)) * frobeniusSeries E α (m + 3) +
          polyP1 E (α + ((m + 2 : ℕ) : K)) * frobeniusSeries E α (m + 2) +
          polyP2 E (α + ((m + 1 : ℕ) : K)) * frobeniusSeries E α (m + 1) +
          polyP3 E (α + ((m : ℕ) : K)) * frobeniusSeries E α m = 0
        rw [rec3 m]
        linear_combination (-(polyP1 E (α + ((m + 2 : ℕ) : K)) * frobeniusSeries E α (m + 2) +
          polyP2 E (α + ((m + 1 : ℕ) : K)) * frobeniusSeries E α (m + 1) +
          polyP3 E (α + ((m : ℕ) : K)) * frobeniusSeries E α m)) * (mul_inv_cancel₀ (d3 m))
    · intro v hv0 hv
      have key : ∀ m, v m = frobeniusSeries E α m := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          rcases m with _ | _ | _ | m
          · exact hv0.trans u0.symm
          · have h := hv 1
            change polyP0 E (α + 1) * v 1 + polyP1 E α * v 0 = 0 at h
            rw [hv0] at h
            change v 1 = frobeniusSeries E α 1
            rw [u1, eq_div_iff d1]
            linear_combination h
          · have h := hv 2
            change polyP0 E (α + 2) * v 2 + polyP1 E (α + 1) * v 1 + polyP2 E α * v 0 = 0 at h
            rw [ih 1 (by omega), ih 0 (by omega)] at h
            change v 2 = frobeniusSeries E α 2
            rw [u2, eq_div_iff d2]
            linear_combination h
          · have h := hv (m + 3)
            change polyP0 E (α + ((m + 3 : ℕ) : K)) * v (m + 3) +
              polyP1 E (α + ((m + 2 : ℕ) : K)) * v (m + 2) +
              polyP2 E (α + ((m + 1 : ℕ) : K)) * v (m + 1) +
              polyP3 E (α + ((m : ℕ) : K)) * v m = 0 at h
            rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)] at h
            change v (m + 3) = frobeniusSeries E α (m + 3)
            rw [rec3 m, eq_div_iff (d3 m)]
            linear_combination h
      funext m
      exact key m
  · intro K _ α β γ lam₁ lam₂ hF0 hne hlam
    have hF : (α 0 + α 1 + α 2) + (β 0 + β 1 + β 2) + (γ 0 + γ 1 + γ 2) = 3 := hF0
    have hI : ∀ lam r, indicial0 (fuchsianFromExponents α β γ lam) r = rootPoly α r := by
      intro lam r
      simp only [indicial0, fuchsianFromExponents, rootPoly, sym1, sym2, sym3]
      ring
    have hI1 : ∀ lam r, indicial1 (fuchsianFromExponents α β γ lam) r = rootPoly β r := by
      intro lam r
      simp only [indicial1, fuchsianFromExponents, rootPoly, sym1, sym2, sym3]
      ring
    have hIinf : ∀ lam r, indicialInf (fuchsianFromExponents α β γ lam) r = rootPoly γ r := by
      intro lam r
      simp only [indicialInf, fuchsianFromExponents, rootPoly, sym1, sym2, sym3]
      linear_combination r ^ 2 * hF
    have hExp : ∀ lam, HasExponents (fuchsianFromExponents α β γ lam) α β γ :=
      fun lam => ⟨hI lam, hI1 lam, hIinf lam⟩
    have hR : rootPoly α (α 0 + 1) ≠ 0 := by
      have h := hne 1 le_rfl
      rw [Nat.cast_one] at h
      exact h
    have hP : polyP1 (fuchsianFromExponents α β γ lam₁) (α 0) -
        polyP1 (fuchsianFromExponents α β γ lam₂) (α 0) = -(lam₁ - lam₂) := by
      simp only [polyP1, fuchsianFromExponents]
      ring
    have s1 : ∀ lam, frobeniusSeries (fuchsianFromExponents α β γ lam) (α 0) 1 =
        -(polyP1 (fuchsianFromExponents α β γ lam) (α 0) * 1) / rootPoly α (α 0 + 1) := by
      intro lam
      have h : frobeniusSeries (fuchsianFromExponents α β γ lam) (α 0) 1 =
          -(polyP1 (fuchsianFromExponents α β γ lam) (α 0) * 1) /
            polyP0 (fuchsianFromExponents α β γ lam) (α 0 + 1) := rfl
      have h' : polyP0 (fuchsianFromExponents α β γ lam) (α 0 + 1) = rootPoly α (α 0 + 1) :=
        hI lam _
      rw [h, h']
    have hdiff : frobeniusSeries (fuchsianFromExponents α β γ lam₁) (α 0) 1 -
        frobeniusSeries (fuchsianFromExponents α β γ lam₂) (α 0) 1 =
        (lam₁ - lam₂) / rootPoly α (α 0 + 1) := by
      rw [s1, s1, div_sub_div_same]
      congr 1
      linear_combination (-1 : K) * hP
    have hneq : frobeniusSeries (fuchsianFromExponents α β γ lam₁) (α 0) ≠
        frobeniusSeries (fuchsianFromExponents α β γ lam₂) (α 0) := by
      intro h
      rw [h, sub_self] at hdiff
      rcases div_eq_zero_iff.mp hdiff.symm with h' | h'
      · exact hlam (sub_eq_zero.mp h')
      · exact hR h'
    exact ⟨hExp lam₁, hExp lam₂, hdiff, hneq⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hO : ∀ n, odeParamCount (n + 1) = odeParamCount n + (n + 2) := fun _ => rfl
      have key : ∀ n, 2 * odeParamCount n = n * n + 3 * n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [hO, mul_add, ih]
          ring
      intro n hn
      rcases n with _ | _ | k
      · omega
      · rfl
      · have e1 : 3 * (k + 1 + 1) - 1 = 3 * k + 5 := by omega
        have e2 : k + 1 + 1 - 1 = k + 1 := by omega
        have e3 : k + 1 + 1 - 2 = k := by omega
        rw [key, e1, e2, e3]
        ring
    · intro n _
      change 3 * ((n : ℤ) ^ 2 - (n : ℤ)) - 2 * ((n : ℤ) ^ 2 - 1) = ((n : ℤ) - 1) * ((n : ℤ) - 2)
      ring
    · intro n _
      have e : charVarDim n = ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
        change 3 * ((n : ℤ) ^ 2 - (n : ℤ)) - 2 * ((n : ℤ) ^ 2 - 1) =
          ((n : ℤ) - 1) * ((n : ℤ) - 2)
        ring
      rw [e]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h' | h'
        · left
          omega
        · right
          omega
      · rintro (h | h)
        · rw [h]
          norm_num
        · rw [h]
          norm_num
    · change 3 * (((3 : ℕ) : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) - 2 * (((3 : ℕ) : ℤ) ^ 2 - 1) = 2
      norm_num
    · norm_num
