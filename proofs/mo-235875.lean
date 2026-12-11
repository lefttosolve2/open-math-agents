import OMAStatements.S_mo_235875

/-!
# Every countable configuration of signed weights can be erased

Source: https://mathoverflow.net/questions/235875
Solution: @cesaregardito
-/

namespace OMA.S_mo_235875

@[simp] private theorem mirror_twice (f : Config) : mirror (mirror f) = f := by
  apply Subtype.ext
  funext x
  exact congrArg f.val (neg_neg x)

@[simp] private theorem mirror_smul (r : ℝ) (f : Config) :
    mirror (r • f) = r • mirror f := rfl

private theorem apart_swap {f g : Config} (h : Apart f g) : Apart g f :=
  fun x => (h x).symm

private theorem apart_zero (f : Config) : Apart f 0 :=
  fun _ => Or.inr rfl

private theorem apart_scale {f g : Config} (h : Apart f g) (r s : ℝ) :
    Apart (r • f) (s • g) := by
  intro x
  change r * f.val x = 0 ∨ s * g.val x = 0
  rcases h x with hf | hg
  · exact Or.inl (by rw [hf, mul_zero])
  · exact Or.inr (by rw [hg, mul_zero])

private theorem whole_reflection {R : Config → Config → Prop} (K : DotClasses R)
    (f : Config) : R f (mirror f) := by
  simpa using K.reflectPart 0 f (apart_swap (apart_zero f))

/-- Fold two mirror copies together before and after reciprocal reweighting.
Their supports are disjoint at the moment the reweighting rule is applied. -/
private theorem scale_mirror_pair {R : Config → Config → Prop} (K : DotClasses R)
    (f : Config) (hf : Apart f (mirror f)) :
    R (f + f) ((2 : ℝ) • f + (2 : ℝ)⁻¹ • f) := by
  have h₁ : R (f + mirror f) (f + f) := by
    simpa using K.reflectPart f (mirror f) hf
  have h₂ := K.reweight f (mirror f) 2 hf (whole_reflection K f) (by norm_num)
  have h₃ := K.reflectPart ((2 : ℝ) • f) ((2 : ℝ)⁻¹ • mirror f)
    (apart_scale hf 2 (2 : ℝ)⁻¹)
  exact K.equiv.trans (K.equiv.symm h₁) (K.equiv.trans h₂ (by simpa using h₃))

/-- A configuration disjoint from its reflection can be erased. For each
weight w, fold 5w and -4w together to get w. On the reflected side change
the pair of weights -2w, -2w to -4w, -w. Folding now gives 5w - 5w. -/
private theorem erase_separated {R : Config → Config → Prop} (K : DotClasses R)
    (f : Config) (hf : Apart f (mirror f)) : R f 0 := by
  have hm : Apart (mirror f) (mirror (mirror f)) := by
    simpa using apart_swap hf
  have hpair := scale_mirror_pair K ((-2 : ℝ) • mirror f)
    (by simpa using apart_scale hm (-2) (-2))
  have hscale : R ((-4 : ℝ) • mirror f) ((-5 : ℝ) • mirror f) := by
    have h₄ : (-2 : ℝ) • mirror f + (-2 : ℝ) • mirror f = (-4 : ℝ) • mirror f := by
      rw [← add_smul]
      exact congrArg (fun c : ℝ => c • mirror f) (by norm_num : (-2 : ℝ) + -2 = -4)
    have h₅ : (2 : ℝ) • ((-2 : ℝ) • mirror f) + (2 : ℝ)⁻¹ • ((-2 : ℝ) • mirror f)
        = (-5 : ℝ) • mirror f := by
      rw [smul_smul, smul_smul, ← add_smul]
      exact congrArg (fun c : ℝ => c • mirror f)
        (by norm_num : (2 : ℝ) * -2 + (2 : ℝ)⁻¹ * -2 = -5)
    rw [h₄, h₅] at hpair
    exact hpair
  have hcontext := K.inContext _ _ ((5 : ℝ) • f) hscale
    (apart_scale hf 5 (-4)) (apart_scale hf 5 (-5))
  have fold (r : ℝ) : R ((5 : ℝ) • f + r • mirror f) ((5 + r) • f) := by
    simpa [← add_smul] using K.reflectPart ((5 : ℝ) • f) (r • mirror f) (apart_scale hf 5 r)
  have hstart := K.equiv.symm (fold (-4))
  have hend := fold (-5)
  norm_num at hstart hend
  exact K.equiv.trans hstart (K.equiv.trans hcontext hend)

private noncomputable def keep (f : Config) (p : ℝ → Prop) [DecidablePred p] : Config :=
  ⟨fun x => if p x then f.val x else 0, by
    have h : (Function.support f.val).Countable := f.property
    refine h.mono ?_
    intro x hx hz
    apply hx
    simp [hz]⟩

private theorem erase_union {R : Config → Config → Prop} (K : DotClasses R)
    {f g : Config} (hf : R f 0) (hg : R g 0) (h : Apart f g) : R (f + g) 0 := by
  have hremove : R (f + g) f := by
    simpa using K.inContext g 0 f hg h (apart_zero f)
  exact K.equiv.trans hremove hf

theorem erase_all (R : Config → Config → Prop) (K : DotClasses R) (f : Config) : R f 0 := by
  classical
  let pos := keep f (fun x => 0 < x)
  let neg := keep f (fun x => x < 0)
  let center := dot 0 (f.val 0)
  have hpos : Apart pos (mirror pos) := by
    intro x
    by_cases hx : 0 < x
    · exact Or.inr (if_neg (by change ¬ 0 < -x; linarith))
    · exact Or.inl (if_neg hx)
  have hneg : Apart neg (mirror neg) := by
    intro x
    by_cases hx : x < 0
    · exact Or.inr (if_neg (by change ¬ -x < 0; linarith))
    · exact Or.inl (if_neg hx)
  have hpn : Apart pos neg := by
    intro x
    by_cases hx : 0 < x
    · exact Or.inr (if_neg (not_lt_of_ge hx.le))
    · exact Or.inl (if_neg hx)
  have hc : R center 0 := by
    have h : Apart (dot 1 (f.val 0)) (mirror (dot 1 (f.val 0))) := by
      intro x
      by_cases hx : x = 1
      · exact Or.inr (if_neg (by change -x ≠ 1; linarith))
      · exact Or.inl (if_neg hx)
    exact K.equiv.trans (K.moveDot 0 1 (f.val 0)) (erase_separated K _ h)
  have hdisj : Apart (pos + neg) center := by
    intro x
    by_cases hx : x = 0
    · subst x
      left
      change (if 0 < (0 : ℝ) then f.val 0 else 0) + (if (0 : ℝ) < 0 then f.val 0 else 0) = 0
      simp
    · exact Or.inr (if_neg hx)
  have hsum : pos + neg + center = f := by
    apply Subtype.ext
    funext x
    change (if 0 < x then f.val x else 0) + (if x < 0 then f.val x else 0) +
      (if x = 0 then f.val 0 else 0) = f.val x
    rcases lt_trichotomy x 0 with h | h | h
    · simp [h, not_lt_of_ge h.le, h.ne]
    · simp [h]
    · simp [h, not_lt_of_ge h.le, h.ne']
  rw [← hsum]
  exact erase_union K (erase_union K (erase_separated K pos hpos)
    (erase_separated K neg hneg) hpn) hc hdisj

end OMA.S_mo_235875

theorem OMA.solution : type_of% @OMA.S_mo_235875.main := by
  intro R K f
  have h := OMA.S_mo_235875.erase_all R K f
  exact ⟨h, 0, h, fun x hx => False.elim (hx rfl)⟩
