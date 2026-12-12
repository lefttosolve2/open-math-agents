import OMAStatements.S_mo_107266
import Mathlib

/-!
The binary expansion map `Real.ofDigits` (base 2) is a continuous surjection from the Cantor
space onto `[0, 1]`. A rational lies below some finite binary prefix of `a` exactly when it lies
below `ofDigits a`, so the setoid of the statement is the kernel of `ofDigits`. Hence `ofDigits`
descends to a continuous bijection from the (compact) quotient onto the (Hausdorff) unit
interval, i.e. a homeomorphism, which sends the two endpoints to `0` and `1`. Transporting along
this homeomorphism turns homotopies into the maps of the statement and back.
-/

open OMA.S_mo_107266 in
theorem OMA.solution : type_of% @OMA.S_mo_107266.main := by
  intro X Y _ _ f g
  have hterm : ∀ (a : ℕ → Fin 2) (n : ℕ),
      ((binaryPrefix a n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i := by
    intro a n
    simp [binaryPrefix, Real.ofDigitsTerm]
  have hlt : ∀ (a : ℕ → Fin 2) (q : ℚ),
      (∃ n, q < binaryPrefix a n) ↔ (q : ℝ) < Real.ofDigits a := by
    intro a q
    have hs : HasSum (Real.ofDigitsTerm a) (Real.ofDigits a) :=
      Real.summable_ofDigitsTerm.hasSum
    constructor
    · rintro ⟨n, hn⟩
      have h1 : ((q : ℚ) : ℝ) < ((binaryPrefix a n : ℚ) : ℝ) := by exact_mod_cast hn
      rw [hterm] at h1
      exact h1.trans_le (Summable.sum_le_tsum (Finset.range n)
        (fun i _ => Real.ofDigitsTerm_nonneg) Real.summable_ofDigitsTerm)
    · intro h
      have ht := hs.tendsto_sum_nat
      obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds h)).exists
      refine ⟨n, ?_⟩
      rw [← hterm] at hn
      exact_mod_cast hn
  have hrel : ∀ a b : ℕ → Fin 2,
      binarySetoid.r a b ↔ Real.ofDigits a = Real.ofDigits b := by
    intro a b
    constructor
    · intro h
      have h' : ∀ q : ℚ, (q : ℝ) < Real.ofDigits a ↔ (q : ℝ) < Real.ofDigits b :=
        fun q => ((hlt a q).symm.trans (h q)).trans (hlt b q)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hlt'
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt'
        exact lt_irrefl _ (((h' q).mpr h2).trans h1)
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt'
        exact lt_irrefl _ (((h' q).mp h2).trans h1)
    · intro h q
      rw [hlt, hlt, h]
  let ψ₀ : (ℕ → Fin 2) → unitInterval :=
    fun a => ⟨Real.ofDigits a, Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩
  have hψ₀ : ∀ a b : ℕ → Fin 2, binarySetoid.r a b → ψ₀ a = ψ₀ b :=
    fun a b hab => Subtype.ext ((hrel a b).mp hab)
  let ψ : BinaryInterval → unitInterval := Quotient.lift ψ₀ hψ₀
  have hψc : Continuous ψ :=
    Continuous.quotient_lift (Real.continuous_ofDigits.subtype_mk _) hψ₀
  have hinj : Function.Injective ψ := by
    intro u v
    refine Quotient.inductionOn₂ u v (fun a b hab => ?_)
    exact Quotient.sound ((hrel a b).mpr (congrArg Subtype.val hab))
  have hsurj : Function.Surjective ψ := by
    intro t
    obtain ⟨a, -, ha⟩ := Real.ofDigits_SurjOn (b := 2) one_lt_two t.2
    exact ⟨Quotient.mk _ a, Subtype.ext ha⟩
  let e : BinaryInterval ≃ₜ unitInterval :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hinj, hsurj⟩) hψc
  have he0 : e leftEndpoint = 0 := by
    apply Subtype.ext
    show Real.ofDigits (fun _ => (0 : Fin 2)) = 0
    simp [Real.ofDigits, Real.ofDigitsTerm]
  have he1 : e rightEndpoint = 1 := by
    apply Subtype.ext
    show Real.ofDigits (fun _ => (1 : Fin 2)) = 1
    exact Real.ofDigits_const_last_eq_one 1
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨fun p => H (e p.1, p.2), (map_continuous H).comp
      ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩, fun x => ?_, fun x => ?_⟩
    · show H (e leftEndpoint, x) = f x
      rw [he0]
      exact H.apply_zero x
    · show H (e rightEndpoint, x) = g x
      rw [he1]
      exact H.apply_one x
  · rintro ⟨h, hl, hr⟩
    refine ⟨⟨⟨fun p => h (e.symm p.1, p.2), (map_continuous h).comp
      ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
      fun x => ?_, fun x => ?_⟩⟩
    · show h (e.symm 0, x) = f x
      rw [← he0, e.symm_apply_apply]
      exact hl x
    · show h (e.symm 1, x) = g x
      rw [← he1, e.symm_apply_apply]
      exact hr x
