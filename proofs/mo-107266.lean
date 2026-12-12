import OMAStatements.S_mo_107266

open OMA.S_mo_107266

namespace OMA.P_mo_107266

lemma prefix_cast (a : ℕ → Fin 2) (n : ℕ) :
    ((binaryPrefix a n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i := by
  simp only [binaryPrefix, Real.ofDigitsTerm]
  push_cast
  rfl

lemma cut_iff (a : ℕ → Fin 2) (q : ℚ) :
    (∃ n, q < binaryPrefix a n) ↔ (q : ℝ) < Real.ofDigits a := by
  constructor
  · rintro ⟨n, hn⟩
    have h1 : ((q : ℚ) : ℝ) < ((binaryPrefix a n : ℚ) : ℝ) := by exact_mod_cast hn
    rw [prefix_cast] at h1
    have h2 : ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i ≤ Real.ofDigits a :=
      Real.summable_ofDigitsTerm.sum_le_tsum _ (fun _ _ ↦ Real.ofDigitsTerm_nonneg)
    linarith
  · intro h
    have ht := Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat (f := Real.ofDigitsTerm a)
    obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds h)).exists
    refine ⟨n, ?_⟩
    rw [← prefix_cast] at hn
    exact_mod_cast hn

lemma rel_iff (a b : ℕ → Fin 2) :
    binarySetoid a b ↔ Real.ofDigits a = Real.ofDigits b := by
  change (∀ q : ℚ, (∃ n, q < binaryPrefix a n) ↔ (∃ n, q < binaryPrefix b n)) ↔ _
  simp only [cut_iff]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have := (h q).2 hq2
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have := (h q).1 hq2
      linarith
  · intro h q
    rw [h]

noncomputable def psi : BinaryInterval → unitInterval :=
  Quotient.lift (fun a ↦ (⟨Real.ofDigits a, Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩ :
    unitInterval)) (fun a b h ↦ Subtype.ext ((rel_iff a b).1 h))

lemma psi_cont : Continuous psi :=
  Continuous.quotient_lift (Continuous.subtype_mk Real.continuous_ofDigits _) _

lemma psi_bij : Function.Bijective psi := by
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
    apply Quotient.sound
    exact (rel_iff a b).2 (congrArg Subtype.val hxy)
  · intro t
    obtain ⟨a, -, ha⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) t.2
    exact ⟨Quotient.mk binarySetoid a, Subtype.ext ha⟩

instance : CompactSpace BinaryInterval := Quotient.compactSpace

noncomputable def e : BinaryInterval ≃ₜ unitInterval :=
  psi_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective psi psi_bij)

lemma e_left : e leftEndpoint = 0 := by
  apply Subtype.ext
  change Real.ofDigits (fun _ ↦ (0 : Fin 2)) = 0
  simp [Real.ofDigits, Real.ofDigitsTerm]

lemma e_right : e rightEndpoint = 1 := by
  apply Subtype.ext
  change Real.ofDigits (fun _ ↦ (1 : Fin 2)) = 1
  exact Real.ofDigits_const_last_eq_one 1

end OMA.P_mo_107266

open OMA.P_mo_107266 in
theorem OMA.solution : type_of% @OMA.S_mo_107266.main := by
  intro X Y _ _ f g
  constructor
  · rintro ⟨F⟩
    refine ⟨F.toContinuousMap.comp
      ((e : C(BinaryInterval, unitInterval)).prodMap (ContinuousMap.id X)), ?_, ?_⟩
    · intro x
      change F (e leftEndpoint, x) = f x
      rw [e_left]
      exact F.apply_zero x
    · intro x
      change F (e rightEndpoint, x) = g x
      rw [e_right]
      exact F.apply_one x
  · rintro ⟨h, h0, h1⟩
    refine ⟨⟨h.comp ((e.symm : C(unitInterval, BinaryInterval)).prodMap (ContinuousMap.id X)),
      ?_, ?_⟩⟩
    · intro x
      change h (e.symm 0, x) = f x
      rw [← e_left, Homeomorph.symm_apply_apply]
      exact h0 x
    · intro x
      change h (e.symm 1, x) = g x
      rw [← e_right, Homeomorph.symm_apply_apply]
      exact h1 x
