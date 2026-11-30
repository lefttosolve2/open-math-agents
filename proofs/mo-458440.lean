import OMAStatements.S_mo_458440

open OMA.S_mo_458440

private abbrev FinGrpIdx := Σ n : ℕ, Group (Fin n)

private def FinGrp (α : FinGrpIdx) : Type := Fin α.1

private instance (α : FinGrpIdx) : Group (FinGrp α) := α.2

private instance (α : FinGrpIdx) : Fintype (FinGrp α) := inferInstanceAs (Fintype (Fin α.1))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458440.main) := by
  rintro ⟨S, g, hScov, hSuni⟩
  let _ : Group S := g
  have hFG : CoversFinite (FreeGroup ℕ) := by
    intro H _ _
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin H
    refine ⟨FreeGroup.lift fun k => if h : k < n then e.symm ⟨k, h⟩ else 1, fun y => ?_⟩
    refine ⟨FreeGroup.of (e y).val, ?_⟩
    rw [FreeGroup.lift_apply_of, dif_pos (e y).isLt, Fin.eta, e.symm_apply_apply]
  obtain ⟨s₁, hs₁⟩ := hSuni (FreeGroup ℕ) hFG
  have : Countable S := hs₁.countable
  have : Nonempty S := ⟨1⟩
  obtain ⟨e, he⟩ := exists_surjective_nat S
  let G₂ := ∀ α : FinGrpIdx, FinGrp α
  have hG₂ : CoversFinite G₂ := by
    intro H _ _
    obtain ⟨n, ⟨eH⟩⟩ := Finite.exists_equiv_fin H
    let α₀ : FinGrpIdx := ⟨n, eH.symm.group⟩
    let iso : FinGrp α₀ ≃* H := eH.symm.mulEquiv
    have : ∀ α, Nonempty (FinGrp α) := fun _ => ⟨1⟩
    exact ⟨iso.toMonoidHom.comp (Pi.evalMonoidHom FinGrp α₀),
      iso.surjective.comp (Function.surjective_eval α₀)⟩
  obtain ⟨φ, hφ⟩ := hSuni G₂ hG₂
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  have hp : ∀ k, Nat.Prime (p k) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have hp_strict : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp_ge : ∀ k, k + 2 ≤ p k := by
    intro k
    induction k with
    | zero => exact (hp 0).two_le
    | succ k ih =>
      have hlt : p k < p (k + 1) := hp_strict (Nat.lt_succ_self k)
      omega
  let d : ℕ → ℕ := fun k => p k * (k + 1).factorial
  let P : ℕ → ℕ := fun k => ∏ j ∈ Finset.range k, d j
  have hP_coprime : ∀ k, Nat.Coprime (P k) (p k) := by
    intro k
    refine Nat.Coprime.prod_left fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    · exact (Nat.coprime_primes (hp j) (hp k)).mpr (hp_strict hjk).ne
    · have hge := hp_ge k
      exact ((hp k).coprime_factorial_of_lt (by omega)).symm
  have hπ_ex : ∀ k, ∃ f : S →* Multiplicative (ZMod (p k)), Function.Surjective f := fun k => by
    have : NeZero (p k) := ⟨(hp k).ne_zero⟩
    exact hScov (Multiplicative (ZMod (p k)))
  let π : (k : ℕ) → S →* Multiplicative (ZMod (p k)) := fun k => Classical.choose (hπ_ex k)
  have hπ_surj : ∀ k, Function.Surjective (π k) := fun k => Classical.choose_spec (hπ_ex k)
  let ψ : (k : ℕ) → G₂ →* Multiplicative (ZMod (p k)) := fun k => (π k).comp φ
  have hψ_surj : ∀ k, Function.Surjective (ψ k) := fun k => (hπ_surj k).comp hφ
  have hstep : ∀ k (b : Multiplicative (ZMod (p k))),
      ∃ g : G₂, b * (ψ k g) ^ P k ≠ π k (e k) := by
    intro k b
    let y : Multiplicative (ZMod (p k)) := Multiplicative.ofAdd (1 : ZMod (p k))
    have hy_ne : y ^ P k ≠ 1 := by
      intro h1
      have hcast : (P k : ZMod (p k)) = 0 := by
        have h2 : Multiplicative.ofAdd (P k : ZMod (p k)) =
            Multiplicative.ofAdd (0 : ZMod (p k)) := by
          have hpow : Multiplicative.ofAdd (P k : ZMod (p k)) = y ^ P k := by
            rw [← mul_one (P k : ZMod (p k)), ← nsmul_eq_mul (P k) (1 : ZMod (p k)),
              ofAdd_nsmul]
          rw [hpow, h1, ofAdd_zero]
        exact Multiplicative.ofAdd.injective h2
      have hdvd : p k ∣ P k := (ZMod.natCast_eq_zero_iff (P k) (p k)).mp hcast
      have hle : p k ∣ 1 := by
        rw [← (hP_coprime k).gcd_eq_one]
        exact Nat.dvd_gcd hdvd dvd_rfl
      exact (hp k).not_dvd_one hle
    by_cases hbe : b = π k (e k)
    · obtain ⟨g, hg⟩ := hψ_surj k y
      refine ⟨g, ?_⟩
      rw [hg, hbe]
      intro hmul
      exact hy_ne (mul_left_cancel (hmul.trans (mul_one _).symm))
    · refine ⟨1, ?_⟩
      rw [map_one, one_pow, mul_one]
      exact hbe
  let chooseNext : (k : ℕ) → Multiplicative (ZMod (p k)) → G₂ :=
    fun k b => Classical.choose (hstep k b)
  let aFn : ℕ → ℕ → G₂ :=
    Nat.rec (fun _ => 1) fun k prev =>
      Function.update prev k (chooseNext k (∏ i ∈ Finset.range k, ψ k (prev i) ^ P i))
  let a : ℕ → G₂ := fun k => aFn (k + 1) k
  have haFn_eq : ∀ n k, k < n → aFn n k = a k := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · rfl
      · change Function.update (aFn n) n _ k = a k
        rw [Function.update_of_ne (Nat.ne_of_lt hlt), ih k hlt]
  have ha_ne : ∀ k, (∏ i ∈ Finset.range k, ψ k (a i) ^ P i) * ψ k (a k) ^ P k ≠ π k (e k) := by
    intro k
    have hprod : ∏ i ∈ Finset.range k, ψ k (a i) ^ P i =
        ∏ i ∈ Finset.range k, ψ k (aFn k i) ^ P i :=
      Finset.prod_congr rfl fun i hi => by rw [haFn_eq k i (Finset.mem_range.mp hi)]
    have hak : a k = chooseNext k (∏ i ∈ Finset.range k, ψ k (aFn k i) ^ P i) := by
      change Function.update (aFn k) k
        (chooseNext k (∏ i ∈ Finset.range k, ψ k (aFn k i) ^ P i)) k = _
      exact Function.update_self k _ (aFn k)
    rw [hprod, hak]
    exact Classical.choose_spec (hstep k (∏ i ∈ Finset.range k, ψ k (aFn k i) ^ P i))
  let yCoord : (α : FinGrpIdx) → ℕ → FinGrp α := fun α =>
    Nat.rec (a α.1 α) (fun m prev => a (α.1 - (m + 1)) α * prev ^ d (α.1 - (m + 1)))
  let x : ℕ → G₂ := fun k α => if k < α.1 then yCoord α (α.1 - k) else a k α
  have hx_rec : ∀ k, x k = a k * (x (k + 1)) ^ d k := by
    intro k
    funext α
    rw [Pi.mul_apply, Pi.pow_apply]
    by_cases hlt : k < α.1
    · have hsub : α.1 - k = (α.1 - (k + 1)) + 1 := by omega
      have hback : α.1 - ((α.1 - (k + 1)) + 1) = k := by omega
      change (if k < α.1 then yCoord α (α.1 - k) else a k α) =
        a k α * (if k + 1 < α.1 then yCoord α (α.1 - (k + 1)) else a (k + 1) α) ^ d k
      rw [if_pos hlt, hsub]
      change a (α.1 - ((α.1 - (k + 1)) + 1)) α *
          (yCoord α (α.1 - (k + 1))) ^ d (α.1 - ((α.1 - (k + 1)) + 1)) =
        a k α * (if k + 1 < α.1 then yCoord α (α.1 - (k + 1)) else a (k + 1) α) ^ d k
      rw [hback]
      by_cases hlt1 : k + 1 < α.1
      · rw [if_pos hlt1]
      · rw [if_neg hlt1]
        have hzero : α.1 - (k + 1) = 0 := by omega
        have heq1 : α.1 = k + 1 := by omega
        rw [hzero]
        change a k α * (a α.1 α) ^ d k = a k α * (a (k + 1) α) ^ d k
        rw [heq1]
    · change (if k < α.1 then yCoord α (α.1 - k) else a k α) = a k α * (x (k + 1) α) ^ d k
      rw [if_neg hlt]
      have hpos : 0 < α.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.isLt ((1 : FinGrp α) : Fin α.1))
      have hdvd : α.1 ∣ d k := dvd_mul_of_dvd_right (Nat.dvd_factorial hpos (by omega)) (p k)
      obtain ⟨q, hq⟩ := hdvd
      have hcard : Fintype.card (FinGrp α) = α.1 := Fintype.card_fin α.1
      have hpow1 : (x (k + 1) α) ^ α.1 = 1 := by
        rw [← hcard]
        exact pow_card_eq_one
      rw [hq, pow_mul, hpow1, one_pow, mul_one]
  have htel : ∀ k m, ψ k (x 0) =
      (∏ i ∈ Finset.range m, ψ k (a i) ^ P i) * ψ k (x m) ^ P m := by
    intro k m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_mul, P, pow_one]
    | succ m ih =>
      rw [ih, Finset.prod_range_succ, mul_assoc]
      congr 1
      have hPm : d m * P m = P (m + 1) := by
        rw [show P (m + 1) = P m * d m from Finset.prod_range_succ d m, mul_comm]
      rw [hx_rec m, map_mul, map_pow, mul_pow, ← pow_mul, hPm]
  obtain ⟨k, hk⟩ := he (φ (x 0))
  have h1 := htel k (k + 1)
  have htail : ψ k (x (k + 1)) ^ P (k + 1) = 1 := by
    have hdvd : p k ∣ P (k + 1) := by
      rw [show P (k + 1) = P k * d k from Finset.prod_range_succ d k]
      exact dvd_mul_of_dvd_right (dvd_mul_right (p k) (k + 1).factorial) (P k)
    obtain ⟨q, hq⟩ := hdvd
    have hpk : ψ k (x (k + 1)) ^ p k = 1 := by
      rw [← ofAdd_toAdd (ψ k (x (k + 1))), ← ofAdd_nsmul,
        nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
    rw [hq, pow_mul, hpk, one_pow]
  rw [htail, mul_one, Finset.prod_range_succ] at h1
  apply ha_ne k
  rw [← h1]
  change π k (φ (x 0)) = π k (e k)
  rw [hk]
