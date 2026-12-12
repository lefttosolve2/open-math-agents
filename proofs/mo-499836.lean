import OMAStatements.S_mo_499836

namespace OMA

open OMA.S_mo_499836

/-!
## Section 1: Roots of Unity in `ℚ` Are Always `S`-Units in `ℤ[1/N]`
-/

private lemma rat_pow_gt_one {u : ℚ} (hu : 1 < u) : ∀ n : ℕ, 1 ≤ n → 1 < u ^ n
  | 0, h => by omega
  | 1, _ => by simpa using hu
  | n + 2, _ => by
    have ih := rat_pow_gt_one hu (n + 1) (by omega)
    have hpos : (0 : ℚ) < u := lt_trans (by decide) hu
    have h1 : 1 < u * u ^ (n + 1) := by
      have hdiff : 0 < u * (u ^ (n + 1) - 1) := Rat.mul_pos hpos (sub_pos.mpr ih)
      have hmul : u < u * u ^ (n + 1) := sub_pos.mp (by
        have : u * u ^ (n + 1) - u = u * (u ^ (n + 1) - 1) := by ring
        rw [this]; exact hdiff)
      exact lt_trans hu hmul
    simpa [pow_succ'] using h1

private lemma rat_pow_lt_one {u : ℚ} (h0 : 0 ≤ u) (hu : u < 1) : ∀ n : ℕ, 1 ≤ n → u ^ n < 1
  | 0, h => by omega
  | 1, _ => by simpa using hu
  | n + 2, _ => by
    have ih := rat_pow_lt_one h0 hu (n + 1) (by omega)
    by_cases hz : u = 0
    · rw [hz]; simp [pow_succ']
    · have hpos : (0 : ℚ) < u := lt_of_le_of_ne h0 (Ne.symm hz)
      have hdiff : 0 < u * (1 - u ^ (n + 1)) := Rat.mul_pos hpos (sub_pos.mpr ih)
      have hmul : u * u ^ (n + 1) < u := sub_pos.mp (by
        have : u - u * u ^ (n + 1) = u * (1 - u ^ (n + 1)) := by ring
        rw [this]; exact hdiff)
      have h1 : u * u ^ (n + 1) < 1 := lt_trans hmul hu
      simpa [pow_succ'] using h1

private lemma rat_sq_nonneg (q : ℚ) : 0 ≤ q ^ 2 := by
  by_cases h : 0 ≤ q
  · have : q ^ 2 = q * q := by ring
    rw [this]
    exact mul_nonneg h h
  · have hneg : 0 ≤ -q := by
      have hlt : q < 0 := lt_of_not_ge h
      exact le_of_lt (neg_pos.mpr hlt)
    have : q ^ 2 = (-q) * (-q) := by ring
    rw [this]
    exact mul_nonneg hneg hneg

private lemma rat_root_of_unity {q : ℚ} {n : ℕ} (hn : 1 ≤ n) (hq : q ^ n = 1) :
    q = 1 ∨ q = -1 := by
  set u := q ^ 2
  have hun : u ^ n = 1 := by
    calc u ^ n = (q ^ 2) ^ n := rfl
      _ = (q ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 ^ 2 := by rw [hq]
      _ = 1 := by ring
  have hu1 : u = 1 := by
    rcases lt_trichotomy u 1 with hlt | heq | hgt
    · exact absurd hun (ne_of_lt (rat_pow_lt_one (rat_sq_nonneg q) hlt n hn))
    · exact heq
    · exact absurd hun (ne_of_gt (rat_pow_gt_one hgt n hn))
  have hfac : (q - 1) * (q + 1) = 0 := by
    have hq2 : q ^ 2 = 1 := hu1
    calc (q - 1) * (q + 1) = q ^ 2 - 1 := by ring
      _ = 1 - 1 := by rw [hq2]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right
    have : q = (q + 1) - 1 := by ring
    rw [this, h2]; ring

lemma part1_proof :
    ∀ N n : ℕ, 1 ≤ N → 1 ≤ n →
      ∀ q : ℚ, q ^ n = 1 → (q = 1 ∨ q = -1) ∧ isSUnit N q := by
  intro N n _ hn q hq
  have hpm := rat_root_of_unity hn hq
  refine ⟨hpm, ?_⟩
  rcases hpm with rfl | rfl
  · refine ⟨by decide, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · refine ⟨by decide, ⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-!
## Section 2: Eisenstein Integers `ℤ[ω] ⊂ ℚ(ω)` (Non-Unit `3`, Yet `μ_3(ℤ[ω]) ≃ μ_3(ℚ(ω))`)
-/

private lemma eisNorm_mul (x y : ℚ × ℚ) :
    eisNorm (eisMul x y) = eisNorm x * eisNorm y := by
  unfold eisNorm eisMul
  ring

private lemma int_sq_nonneg (t : ℤ) : 0 ≤ t ^ 2 := by
  by_cases h : 0 ≤ t
  · have : t ^ 2 = t * t := by ring
    rw [this]; exact Int.mul_nonneg h h
  · have : t ^ 2 = (-t) * (-t) := by ring
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)

private lemma eisInt_norm_nonneg (a b : ℤ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  have h1 : 0 ≤ (2 * a - b) ^ 2 := int_sq_nonneg (2 * a - b)
  have h2 : 0 ≤ b ^ 2 := int_sq_nonneg b
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  omega

private lemma eisInt_unit_norm_one (z : ℤ × ℤ) (hz : isEisIntUnit z) :
    eisNorm (eisEmbed z) = 1 := by
  rcases hz with ⟨w, hw⟩
  have hmul : eisMul (eisEmbed z) (eisEmbed w) = (1, 0) := by
    rcases z with ⟨a, b⟩
    rcases w with ⟨c, d⟩
    unfold eisIntMul at hw
    have h1 : a * c - b * d = 1 := congrArg Prod.fst hw
    have h2 : a * d + b * c - b * d = 0 := congrArg Prod.snd hw
    unfold eisMul eisEmbed
    apply Prod.ext
    · dsimp only; exact_mod_cast h1
    · dsimp only; exact_mod_cast h2
  have hn := congrArg eisNorm hmul
  rw [eisNorm_mul] at hn
  have hn1 : eisNorm (1, 0) = 1 := by unfold eisNorm; ring
  rw [hn1] at hn
  have hz_int : (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2) * (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2) = 1 := by
    have hcast : (((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2) * (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2) : ℤ) : ℚ) =
        ((1 : ℤ) : ℚ) := by
      unfold eisNorm eisEmbed at hn
      push_cast
      exact hn
    exact Int.cast_injective hcast
  have hnz : 0 ≤ z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 := eisInt_norm_nonneg z.1 z.2
  have hnw : 0 ≤ w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2 := eisInt_norm_nonneg w.1 w.2
  have hz1 : z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = 1 := by
    set u := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2
    set v := w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2
    have hnat : u.toNat * v.toNat = 1 := by
      have hu : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hnz
      have hv : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hnw
      have hmul : ((u.toNat * v.toNat : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := by
        push_cast; rw [hu, hv]; exact hz_int
      exact Int.ofNat.inj hmul
    have hu1 : u.toNat = 1 := by
      rcases hu_cases : u.toNat with _ | _ | k
      · simp [hu_cases] at hnat
      · rfl
      · rcases hv_cases : v.toNat with _ | v'
        · simp [hv_cases] at hnat
        · rw [hu_cases, hv_cases] at hnat
          simp [Nat.mul_succ, Nat.succ_mul] at hnat
          omega
    omega
  unfold eisNorm eisEmbed
  dsimp only
  exact_mod_cast hz1

lemma part2_proof :
    (∀ z : ℤ × ℤ, isEisIntUnit z → eisNorm (eisEmbed z) = 1) ∧
    eisNorm (eisEmbed (3, 0)) = 9 ∧
    (¬ isEisIntUnit (3, 0)) ∧
    (∀ x : ℚ × ℚ, eisPow x 3 = (1, 0) ↔
      x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, -1)) ∧
    (∀ x : ℚ × ℚ, eisPow x 3 = (1, 0) →
      ∃! z : ℤ × ℤ, isEisIntUnit z ∧ eisEmbed z = x) := by
  have hnorm3 : eisNorm (eisEmbed (3, 0)) = 9 := by unfold eisNorm eisEmbed; ring
  have hnot3 : ¬ isEisIntUnit (3, 0) := by
    intro hu
    have h1 := eisInt_unit_norm_one (3, 0) hu
    rw [hnorm3] at h1
    exact absurd h1 (by decide)
  have hcube : ∀ x : ℚ × ℚ, eisPow x 3 = (1, 0) ↔
      x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, -1) := by
    intro ⟨a, b⟩
    constructor
    · intro h
      have h1 : a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 1 := by
        have hf := congrArg Prod.fst h
        unfold eisPow eisMul at hf
        dsimp only at hf
        calc a ^ 3 - 3 * a * b ^ 2 + b ^ 3 =
              a * (a * (a * 1 - b * 0) - b * (a * 0 + b * 1 - b * 0)) -
              b * (a * (a * 0 + b * 1 - b * 0) + b * (a * 1 - b * 0) -
                b * (a * 0 + b * 1 - b * 0)) := by ring
          _ = 1 := hf
      have h2 : 3 * a * b * (a - b) = 0 := by
        have hs := congrArg Prod.snd h
        unfold eisPow eisMul at hs
        dsimp only at hs
        calc 3 * a * b * (a - b) =
              a * (a * (a * 0 + b * 1 - b * 0) + b * (a * 1 - b * 0) -
                b * (a * 0 + b * 1 - b * 0)) +
              b * (a * (a * 1 - b * 0) - b * (a * 0 + b * 1 - b * 0)) -
              b * (a * (a * 0 + b * 1 - b * 0) + b * (a * 1 - b * 0) -
                b * (a * 0 + b * 1 - b * 0)) := by ring
          _ = 0 := hs
      have hfac : a = 0 ∨ b = 0 ∨ a - b = 0 := by
        rcases mul_eq_zero.mp h2 with h3ab | hab
        · rcases mul_eq_zero.mp h3ab with h3a | hb
          · left; exact (mul_eq_zero.mp h3a).resolve_left (by decide)
          · right; left; exact hb
        · right; right; exact hab
      rcases hfac with rfl | rfl | hab
      · have hb3 : b ^ 3 = 1 := by
          calc b ^ 3 = 0 ^ 3 - 3 * 0 * b ^ 2 + b ^ 3 := by ring
            _ = 1 := h1
        rcases rat_root_of_unity (by omega) hb3 with rfl | rfl
        · right; left; rfl
        · exact absurd hb3 (by decide)
      · have ha3 : a ^ 3 = 1 := by
          calc a ^ 3 = a ^ 3 - 3 * a * 0 ^ 2 + 0 ^ 3 := by ring
            _ = 1 := h1
        rcases rat_root_of_unity (by omega) ha3 with rfl | rfl
        · left; rfl
        · exact absurd ha3 (by decide)
      · have haeq : a = b := sub_eq_zero.mp hab
        subst haeq
        have hna3 : (-a) ^ 3 = 1 := by
          calc (-a) ^ 3 = a ^ 3 - 3 * a * a ^ 2 + a ^ 3 := by ring
            _ = 1 := h1
        rcases rat_root_of_unity (by omega) hna3 with hneg | hpos
        · have ha : a = -1 := by
            have : a = -(-a) := by ring
            rw [this, hneg]
          subst ha; right; right; rfl
        · rw [hpos] at hna3
          exact absurd hna3 (by decide)
    · rintro (h | h | h) <;> (rw [h]; simp only [eisPow, eisMul]; apply Prod.ext <;> ring)
  refine ⟨eisInt_unit_norm_one, hnorm3, hnot3, hcube, ?_⟩
  intro x hx
  have huniq : ∀ z₁ z₂ : ℤ × ℤ, eisEmbed z₁ = x → eisEmbed z₂ = x → z₁ = z₂ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
    have heq : eisEmbed (a₁, b₁) = eisEmbed (a₂, b₂) := h₁.trans h₂.symm
    unfold eisEmbed at heq
    have ha : a₁ = a₂ := Int.cast_injective (congrArg Prod.fst heq)
    have hb : b₁ = b₂ := Int.cast_injective (congrArg Prod.snd heq)
    exact Prod.ext ha hb
  rcases (hcube x).mp hx with rfl | rfl | rfl
  · refine ⟨(1, 0), ⟨⟨(1, 0), rfl⟩, rfl⟩, fun z ⟨_, hz⟩ => huniq z (1, 0) hz rfl⟩
  · refine ⟨(0, 1), ⟨⟨(-1, -1), rfl⟩, rfl⟩, fun z ⟨_, hz⟩ => huniq z (0, 1) hz rfl⟩
  · refine ⟨(-1, -1), ⟨⟨(0, 1), rfl⟩, rfl⟩, fun z ⟨_, hz⟩ => huniq z (-1, -1) hz rfl⟩

/-!
## Section 3: General `G`-Equivariant Cartier Dual Bijection
-/

private lemma hom_iterAdd {M A : Type} {zeroM : M} {addM : M → M → M}
    {oneA : A} {mulA : A → A → A} {ψ : M → A}
    (hhom : isAddToMulHom addM mulA ψ) (h0 : ψ zeroM = oneA) (x : M) :
    ∀ k : ℕ, ψ (iterAdd zeroM addM k x) = iterMul oneA mulA k (ψ x)
  | 0 => h0
  | k + 1 => by
    simp only [iterAdd, iterMul]
    rw [hhom, hom_iterAdd hhom h0 x k]

lemma part3_proof :
    ∀ {G M A R : Type}
      (invG : G → G) (actM : G → M → M) (actA : G → A → A) (actR : G → R → R)
      (zeroM : M) (addM : M → M → M)
      (oneA : A) (mulA : A → A → A)
      (oneR : R) (mulR : R → R → R)
      (ι : R → A) (n : ℕ),
      (∀ g x, actM g (actM (invG g) x) = x) →
      (∀ g x, actM (invG g) (actM g x) = x) →
      (ι oneR = oneA) →
      (∀ r₁ r₂, ι (mulR r₁ r₂) = mulA (ι r₁) (ι r₂)) →
      (∀ r₁ r₂, ι r₁ = ι r₂ → r₁ = r₂) →
      (∀ g r, ι (actR g r) = actA g (ι r)) →
      (∀ x, iterAdd zeroM addM n x = zeroM) →
      (∀ a : A, iterMul oneA mulA n a = oneA → ∃ r : R, ι r = a) →
      ((∀ φ₁ φ₂ : M → R, (∀ x, ι (φ₁ x) = ι (φ₂ x)) → φ₁ = φ₂) ∧
       (∀ φ : M → R,
         isAddToMulHom addM mulR φ → isGEquivariant actM actR φ →
         isAddToMulHom addM mulA (fun x => ι (φ x)) ∧
         isCartierGInvariant invG actM actA (fun x => ι (φ x))) ∧
       (∀ ψ : M → A,
         isAddToMulHom addM mulA ψ → ψ zeroM = oneA →
         isCartierGInvariant invG actM actA ψ →
         ∃ φ : M → R,
           isAddToMulHom addM mulR φ ∧
           isGEquivariant actM actR φ ∧
           (∀ x, ι (φ x) = ψ x))) := by
  intro G M A R invG actM actA actR zeroM addM oneA mulA oneR mulR ι n
    hact1 hact2 _ hιmul hιinj hιeq htors hsurj
  refine ⟨?_, ?_, ?_⟩
  · intro φ₁ φ₂ heq
    funext x
    exact hιinj _ _ (heq x)
  · intro φ hhom heq
    constructor
    · intro x y
      dsimp only
      rw [hhom, hιmul]
    · intro g x
      dsimp only
      rw [← hιeq, ← heq, hact1]
  · intro ψ hhom h0 hinv
    have hex : ∀ x : M, ∃ r : R, ι r = ψ x := by
      intro x
      apply hsurj (ψ x)
      rw [← hom_iterAdd hhom h0 x n, htors x, h0]
    let φ : M → R := fun x => Classical.choose (hex x)
    have hφ : ∀ x : M, ι (φ x) = ψ x := fun x => Classical.choose_spec (hex x)
    refine ⟨φ, ?_, ?_, hφ⟩
    · intro x y
      apply hιinj
      rw [hφ, hhom, hιmul, hφ, hφ]
    · intro g x
      apply hιinj
      rw [hφ, hιeq, hφ]
      have h := hinv g (actM g x)
      rw [hact2] at h
      exact h.symm

/-!
## Section 4: Characteristic-`p` Stalk Collapse
-/

private lemma prime_dvd_of_dvd_pow {p : ℤ}
    (hprime : ∀ u v : ℤ, p ∣ u * v → p ∣ u ∨ p ∣ v) {y : ℤ} :
    ∀ k : ℕ, 1 ≤ k → p ∣ y ^ k → p ∣ y
  | 0, h, _ => by omega
  | 1, _, hdvd => by simpa using hdvd
  | k + 2, _, hdvd => by
    rw [pow_succ'] at hdvd
    rcases hprime y (y ^ (k + 1)) hdvd with hy | hrest
    · exact hy
    · exact prime_dvd_of_dvd_pow hprime (k + 1) (by omega) hrest

lemma part4_proof :
    (∀ p : ℕ, 2 ≤ p →
      (∀ u v : ℤ, (p : ℤ) ∣ u * v → (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v) →
      ∀ x : ℤ,
      (p : ℤ) ∣ (x ^ p - 1) - (x - 1) ^ p →
      (p : ℤ) ∣ x ^ p - 1 →
      (p : ℤ) ∣ x - 1) ∧
    (∀ x : Fin 2, (x.val ^ 2) % 2 = 1 → x.val = 1) ∧
    (∀ x : Fin 3, (x.val ^ 3) % 3 = 1 → x.val = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hprime x hfrob hxp
    have hpow : (p : ℤ) ∣ (x - 1) ^ p := by
      have heq : (x - 1) ^ p = (x ^ p - 1) - ((x ^ p - 1) - (x - 1) ^ p) := by ring
      rw [heq]
      exact Int.dvd_sub hxp hfrob
    exact prime_dvd_of_dvd_pow hprime p (by omega) hpow
  · decide
  · decide

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_499836.main :=
  ⟨OMA.part1_proof, OMA.part2_proof, OMA.part3_proof, OMA.part4_proof⟩
