import OMAStatements.S_mo_256091

-- Proof of mo-256091:
-- Can the transcendence degree differ from the Krull dimension for the pluricanonical ring of a variety?

namespace OMA.P_mo_256091

open OMA.S_mo_256091

private def polyPow {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → (ℕ → R)
  | 0 => polyOne
  | m + 1 => polyMul (polyPow f m) f

private lemma polyCauchy_zero_of_all {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    ∀ k : ℕ, (∀ i, i ≤ k → f i * g (n - i) = 0) → polyCauchy f g n k = 0
  | 0, h => h 0 (le_refl 0)
  | k + 1, h => by
    simp only [polyCauchy]
    rw [polyCauchy_zero_of_all f g n k (fun i hi => h i (by omega)), h (k + 1) (le_refl _), zero_add]

private lemma isFinSupp_polyZero {R : Type*} [CommRing R] : isFinSupp (polyZero (R := R)) :=
  ⟨0, fun _ _ => rfl⟩

private lemma isFinSupp_polyOne {R : Type*} [CommRing R] : isFinSupp (polyOne (R := R)) :=
  ⟨0, fun n hn => by simp [polyOne, show n ≠ 0 by omega]⟩

private lemma isFinSupp_polyMono {R : Type*} [CommRing R] (d : ℕ) (c : R) :
    isFinSupp (polyMono d c) :=
  ⟨d, fun n hn => by simp [polyMono, show n ≠ d by omega]⟩

private lemma isFinSupp_polyAdd {R : Type*} [CommRing R] {f g : ℕ → R}
    (hf : isFinSupp f) (hg : isFinSupp g) : isFinSupp (polyAdd f g) := by
  rcases hf with ⟨N₁, hN₁⟩
  rcases hg with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  simp only [polyAdd, hN₁ n (by omega), hN₂ n (by omega), add_zero]

private lemma isFinSupp_polyMul {R : Type*} [CommRing R] {f g : ℕ → R}
    (hf : isFinSupp f) (hg : isFinSupp g) : isFinSupp (polyMul f g) := by
  rcases hf with ⟨N₁, hN₁⟩
  rcases hg with ⟨N₂, hN₂⟩
  refine ⟨N₁ + N₂, fun n hn => ?_⟩
  apply polyCauchy_zero_of_all
  intro i _
  by_cases hi : N₁ < i
  · rw [hN₁ i hi, zero_mul]
  · rw [hN₂ (n - i) (by omega), mul_zero]

private lemma polyCauchy_mono {R : Type*} [CommRing R] (d : ℕ) (c : R) (u : ℕ → R) (n : ℕ) :
    ∀ k : ℕ, polyCauchy (polyMono d c) u n k = if d ≤ k then c * u (n - d) else 0
  | 0 => by
    simp only [polyCauchy, polyMono]
    by_cases hd : d = 0
    · subst hd
      simp
    · have hne : (0 : ℕ) ≠ d := by omega
      have hnot : ¬ d ≤ 0 := by omega
      simp [hne, hnot]
  | k + 1 => by
    simp only [polyCauchy, polyCauchy_mono d c u n k]
    by_cases hdk : d ≤ k
    · have hne : k + 1 ≠ d := by omega
      have hle : d ≤ k + 1 := by omega
      simp [polyMono, hdk, hne, hle]
    · by_cases hdeq : k + 1 = d
      · subst hdeq
        simp [polyMono, hdk]
      · have hnot : ¬ d ≤ k + 1 := by omega
        simp [polyMono, hdk, hdeq, hnot]

private lemma polyMul_mono {R : Type*} [CommRing R] (d : ℕ) (c : R) (u : ℕ → R) (n : ℕ) :
    polyMul (polyMono d c) u n = if d ≤ n then c * u (n - d) else 0 :=
  polyCauchy_mono d c u n n

private lemma exists_min_nonzero_aux {K : Type*} [Field K] (g : ℕ → K) :
    ∀ n : ℕ, g n ≠ 0 → ∃ n₀ : ℕ, n₀ ≤ n ∧ g n₀ ≠ 0 ∧ ∀ m : ℕ, m < n₀ → g m = 0
  | 0, h0 => ⟨0, le_refl 0, h0, fun _ hm => by omega⟩
  | n + 1, hn => by
    by_cases hex : ∃ m : ℕ, m ≤ n ∧ g m ≠ 0
    · rcases hex with ⟨m, hm_le, hm_ne⟩
      rcases exists_min_nonzero_aux g m hm_ne with ⟨n₀, hn₀_le, hn₀_ne, hmin⟩
      exact ⟨n₀, by omega, hn₀_ne, hmin⟩
    · refine ⟨n + 1, le_refl _, hn, fun m hm => ?_⟩
      by_contra hne
      exact hex ⟨m, by omega, hne⟩

private lemma polyMul_vanish_below {R : Type*} [CommRing R] {f g : ℕ → R} {d₁ d₂ : ℕ}
    (hf : ∀ i, i < d₁ → f i = 0) (hg : ∀ j, j < d₂ → g j = 0) :
    ∀ n, n < d₁ + d₂ → polyMul f g n = 0 := by
  intro n hn
  apply polyCauchy_zero_of_all
  intro i _
  by_cases hi : i < d₁
  · rw [hf i hi, zero_mul]
  · rw [hg (n - i) (by omega), mul_zero]

private lemma polyPow_vanish_below {R : Type*} [CommRing R] {h : ℕ → R} (h0 : h 0 = 0) :
    ∀ m : ℕ, ∀ n, n < m → polyPow h m n = 0
  | 0, _, hn => by omega
  | m + 1, n, hn => by
    have ih := polyPow_vanish_below h0 m
    have hh1 : ∀ j, j < 1 → h j = 0 := fun j hj => by
      have : j = 0 := by omega
      subst this
      exact h0
    exact polyMul_vanish_below ih hh1 n hn

private lemma polyCauchy_eq_single {R : Type*} [CommRing R] (f g : ℕ → R) (n d : ℕ)
    (hother : ∀ i, i ≠ d → f i * g (n - i) = 0) :
    ∀ k : ℕ, polyCauchy f g n k = if d ≤ k then f d * g (n - d) else 0
  | 0 => by
    simp only [polyCauchy]
    by_cases hd : d = 0
    · subst hd
      simp
    · have hnot : ¬ d ≤ 0 := by omega
      simp only [hnot, ↓reduceIte]
      exact hother 0 (by omega)
  | k + 1 => by
    simp only [polyCauchy, polyCauchy_eq_single f g n d hother k]
    by_cases hdk : d ≤ k
    · have hle : d ≤ k + 1 := by omega
      simp [hdk, hle, hother (k + 1) (by omega)]
    · by_cases hdeq : k + 1 = d
      · subst hdeq
        simp [hdk]
      · have hnot : ¬ d ≤ k + 1 := by omega
        simp [hdk, hnot, hother (k + 1) hdeq]

private lemma exists_max_nonzero_poly {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ N : ℕ, (∀ n, N < n → f n = 0) → f ≠ polyZero →
      ∃ d : ℕ, f d ≠ 0 ∧ ∀ n, d < n → f n = 0
  | 0, hN, hne => by
    have h0 : f 0 ≠ 0 := by
      intro h0
      apply hne
      funext n
      by_cases hn : n = 0
      · subst hn; exact h0
      · exact hN n (by omega)
    exact ⟨0, h0, hN⟩
  | N + 1, hN, hne => by
    by_cases htop : f (N + 1) = 0
    · apply exists_max_nonzero_poly f N _ hne
      intro n hn
      by_cases hEq : n = N + 1
      · subst hEq; exact htop
      · exact hN n (by omega)
    · exact ⟨N + 1, htop, hN⟩

private lemma polyMul_ne_zero_of_ne_zero {k : Type*} [Field k] {f g : ℕ → k}
    (hf : isFinSupp f) (hg : isFinSupp g) (hf0 : f ≠ polyZero) (hg0 : g ≠ polyZero) :
    polyMul f g ≠ polyZero := by
  rcases hf with ⟨N₁, hN₁⟩
  rcases hg with ⟨N₂, hN₂⟩
  rcases exists_max_nonzero_poly f N₁ hN₁ hf0 with ⟨d₁, hd₁_ne, hd₁_max⟩
  rcases exists_max_nonzero_poly g N₂ hN₂ hg0 with ⟨d₂, hd₂_ne, hd₂_max⟩
  intro hzero
  have hval : polyMul f g (d₁ + d₂) = f d₁ * g d₂ := by
    unfold polyMul
    rw [polyCauchy_eq_single f g (d₁ + d₂) d₁]
    · simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    · intro i hi
      by_cases hlt : d₁ < i
      · rw [hd₁_max i hlt, zero_mul]
      · rw [hd₂_max (d₁ + d₂ - i) (by omega), mul_zero]
  have h0 : polyMul f g (d₁ + d₂) = 0 := congrFun hzero (d₁ + d₂)
  rw [hval] at h0
  exact mul_ne_zero hd₁_ne hd₂_ne h0

private lemma part1_field_collapse (F : Type) [Field F] (P : F → Prop) (hP : isPrimeInRing P) :
    (∀ a : F, P a ↔ a = 0) ∧
    ¬ ∃ Q : F → Prop, isPrimeInRing Q ∧ (∀ a, P a → Q a) ∧ (∃ a, Q a ∧ ¬ P a) := by
  have hchar : ∀ (R : F → Prop), isPrimeInRing R → ∀ a : F, R a ↔ a = 0 := by
    intro R hR a
    constructor
    · intro ha
      by_contra hne
      have h1 : R (a * a⁻¹) := hR.2.2.2.1 a a⁻¹ ha
      rw [mul_inv_cancel₀ hne] at h1
      exact hR.2.1 h1
    · rintro rfl
      exact hR.1
  refine ⟨hchar P hP, ?_⟩
  rintro ⟨Q, hQ, _, a, haQ, haP⟩
  have ha0 : a = 0 := (hchar Q hQ a).mp haQ
  exact haP ((hchar P hP a).mpr ha0)

private lemma part2_graded_B_height_one (k K : Type) [Field k] [Field K] (ι : k →+* K) :
    inGradedB ι polyZero ∧
    inGradedB ι polyOne ∧
    (∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyAdd f g)) ∧
    (∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyMul f g)) ∧
    isPrimeInB ι (inMPlus (K := K)) ∧
    (inMPlus (polyMono (R := K) 1 1) ∧ polyMono (R := K) 1 1 ≠ polyZero) ∧
    (∀ g : ℕ → K, inMPlus g → g ≠ polyZero →
      ∃ (n : ℕ) (c : K) (u : ℕ → K),
        1 ≤ n ∧ c ≠ 0 ∧ inGradedB ι u ∧ u 0 = 1 ∧ g = polyMul (polyMono n c) u) ∧
    (∀ P : (ℕ → K) → Prop, isPrimeInB ι P →
      (∀ f, P f → inMPlus f) → (∃ g, P g ∧ g ≠ polyZero) →
      ∀ h, inMPlus h → P h) := by
  have hB0 : inGradedB ι polyZero := ⟨⟨0, (map_zero ι).symm⟩, isFinSupp_polyZero⟩
  have hB1 : inGradedB ι polyOne := ⟨⟨1, (map_one ι).symm⟩, isFinSupp_polyOne⟩
  have hBadd : ∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyAdd f g) := by
    rintro f g ⟨⟨cf, hcf⟩, hsf⟩ ⟨⟨cg, hcg⟩, hsg⟩
    refine ⟨⟨cf + cg, ?_⟩, isFinSupp_polyAdd hsf hsg⟩
    simp only [polyAdd, hcf, hcg, map_add]
  have hBmul : ∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyMul f g) := by
    rintro f g ⟨⟨cf, hcf⟩, hsf⟩ ⟨⟨cg, hcg⟩, hsg⟩
    refine ⟨⟨cf * cg, ?_⟩, isFinSupp_polyMul hsf hsg⟩
    simp only [polyMul, polyCauchy, hcf, hcg, map_mul]
  have hMsub : ∀ f, inMPlus f → inGradedB ι f := fun f ⟨hf0, hsf⟩ =>
    ⟨⟨0, by rw [hf0, map_zero]⟩, hsf⟩
  have hMprime : isPrimeInB ι (inMPlus (K := K)) := by
    refine ⟨hMsub, ⟨rfl, isFinSupp_polyZero⟩, ?_, ?_, ?_, ?_⟩
    · intro ⟨h10, _⟩
      exact one_ne_zero h10
    · rintro f g ⟨hf0, hsf⟩ ⟨hg0, hsg⟩
      exact ⟨by simp [polyAdd, hf0, hg0], isFinSupp_polyAdd hsf hsg⟩
    · rintro f g ⟨hf0, hsf⟩ ⟨_, hsg⟩
      exact ⟨by simp [polyMul, polyCauchy, hf0], isFinSupp_polyMul hsf hsg⟩
    · rintro f g ⟨_, hsf⟩ ⟨_, hsg⟩ ⟨hfg0, _⟩
      simp only [polyMul, polyCauchy] at hfg0
      rcases mul_eq_zero.mp hfg0 with hf0 | hg0
      · left; exact ⟨hf0, hsf⟩
      · right; exact ⟨hg0, hsg⟩
  have hX : inMPlus (polyMono (R := K) 1 1) ∧ polyMono (R := K) 1 1 ≠ polyZero := by
    refine ⟨⟨by simp [polyMono], isFinSupp_polyMono 1 1⟩, ?_⟩
    intro hEq
    have h1 := congrFun hEq 1
    simp [polyMono, polyZero] at h1
  have hfac : ∀ g : ℕ → K, inMPlus g → g ≠ polyZero →
      ∃ (n : ℕ) (c : K) (u : ℕ → K),
        1 ≤ n ∧ c ≠ 0 ∧ inGradedB ι u ∧ u 0 = 1 ∧ g = polyMul (polyMono n c) u := by
    intro g ⟨hg0, ⟨N, hN⟩⟩ hgne
    have hex : ∃ m : ℕ, g m ≠ 0 := by
      by_contra hall
      apply hgne
      funext m
      by_contra hne
      exact hall ⟨m, hne⟩
    rcases hex with ⟨m, hm⟩
    rcases exists_min_nonzero_aux g m hm with ⟨n, _, hn_ne, hmin⟩
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hn_ne hg0
    let c : K := g n
    let u : ℕ → K := fun j => c⁻¹ * g (j + n)
    have hu0 : u 0 = 1 := by
      dsimp only [u, c]
      rw [Nat.zero_add, inv_mul_cancel₀ hn_ne]
    have huB : inGradedB ι u := by
      refine ⟨⟨1, by rw [hu0, map_one]⟩, ⟨N, fun j hj => ?_⟩⟩
      dsimp only [u]
      rw [hN (j + n) (by omega), mul_zero]
    refine ⟨n, c, u, hn1, hn_ne, huB, hu0, ?_⟩
    funext j
    rw [polyMul_mono]
    by_cases hnj : n ≤ j
    · simp only [hnj, ↓reduceIte]
      dsimp only [u, c]
      rw [Nat.sub_add_cancel hnj, mul_inv_cancel_left₀ hn_ne]
    · simp only [hnj, ↓reduceIte]
      exact hmin j (by omega)
  refine ⟨hB0, hB1, hBadd, hBmul, hMprime, hX, hfac, ?_⟩
  intro P hP hPsub ⟨g, hgP, hgne⟩ h hhM
  rcases hfac g (hPsub g hgP) hgne with ⟨n, c, u, hn1, hcne, huB, hu0, hgeq⟩
  have hmonoB : inGradedB ι (polyMono n c) :=
    ⟨⟨0, by simp [polyMono, show (0 : ℕ) ≠ n by omega]⟩, isFinSupp_polyMono n c⟩
  have hmonoP : P (polyMono n c) := by
    rw [hgeq] at hgP
    rcases hP.2.2.2.2.2 (polyMono n c) u hmonoB huB hgP with h1 | h2
    · exact h1
    · exfalso
      have hu0' : u 0 = 0 := (hPsub u h2).1
      rw [hu0] at hu0'
      exact one_ne_zero hu0'
  have hpowB : ∀ t : ℕ, inGradedB ι (polyPow h t) := by
    intro t
    induction t with
    | zero => exact hB1
    | succ t ih => exact hBmul _ _ ih (hMsub h hhM)
  have hpow_prime : ∀ t : ℕ, 1 ≤ t → P (polyPow h t) → P h := by
    intro t
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
      intro _ htP
      by_cases ht0 : t = 0
      · subst ht0
        have h1 : polyPow h 1 = h := by
          funext j
          change polyMul polyOne h j = h j
          have h1' : polyOne = polyMono (R := K) 0 1 := rfl
          rw [h1', polyMul_mono]
          simp
        rw [h1] at htP
        exact htP
      · rcases hP.2.2.2.2.2 (polyPow h t) h (hpowB t) (hMsub h hhM) htP with h1 | h2
        · exact ih (by omega) h1
        · exact h2
  let hp : ℕ → K := polyPow h (n + 1)
  have hhp_van : ∀ j, j < n + 1 → hp j = 0 := polyPow_vanish_below hhM.1 (n + 1)
  rcases (hpowB (n + 1)).2 with ⟨Np, hNp⟩
  let q : ℕ → K := fun j => c⁻¹ * hp (j + n)
  have hqB : inGradedB ι q := by
    refine ⟨⟨0, ?_⟩, ⟨Np, fun j hj => ?_⟩⟩
    · dsimp only [q]
      rw [Nat.zero_add, hhp_van n (by omega), mul_zero, map_zero]
    · dsimp only [q, hp]
      rw [hNp (j + n) (by omega), mul_zero]
  have hhp_eq : hp = polyMul (polyMono n c) q := by
    funext j
    rw [polyMul_mono]
    by_cases hnj : n ≤ j
    · simp only [hnj, ↓reduceIte]
      dsimp only [q]
      rw [Nat.sub_add_cancel hnj, mul_inv_cancel_left₀ hcne]
    · simp only [hnj, ↓reduceIte]
      exact hhp_van j (by omega)
  have hhpP : P hp := by
    rw [hhp_eq]
    exact hP.2.2.2.2.1 (polyMono n c) q hmonoP hqB
  exact hpow_prime (n + 1) (by omega) hhpP

private lemma part3_deg1_obstruction (k K : Type) [Field k] [Field K] (ι : k →+* K) :
    (∀ f g : ℕ → K, polyMul f g 1 = f 0 * g 1 + f 1 * g 0) ∧
    (∀ f g : ℕ → K, inMPlus f → inMPlus g → polyMul f g 1 = 0) ∧
    (∀ V : K → Prop, V 0 → (∀ a b, V a → V b → V (a + b)) →
      (∀ (c : k) (a : K), V a → V (ι c * a)) →
      V (polyZero (R := K) 1) ∧
      V (polyOne (R := K) 1) ∧
      (∀ f g, inGradedB ι f → inGradedB ι g → V (f 1) → V (g 1) → V (polyAdd f g 1)) ∧
      (∀ f g, inGradedB ι f → inGradedB ι g → V (f 1) → V (g 1) → V (polyMul f g 1))) := by
  have hdeg1 : ∀ f g : ℕ → K, polyMul f g 1 = f 0 * g 1 + f 1 * g 0 := fun f g => rfl
  refine ⟨hdeg1, ?_, ?_⟩
  · intro f g hf hg
    rw [hdeg1, hf.1, hg.1]
    ring
  · intro V hV0 hVadd hVsmul
    refine ⟨hV0, ?_, ?_, ?_⟩
    · simp only [polyOne, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      exact hV0
    · intro f g _ _ hfV hgV
      exact hVadd _ _ hfV hgV
    · rintro f g ⟨⟨cf, hcf⟩, _⟩ ⟨⟨cg, hcg⟩, _⟩ hfV hgV
      rw [hdeg1, hcf, hcg]
      have h1 : V (ι cf * g 1) := hVsmul cf (g 1) hgV
      have h2 : V (ι cg * f 1) := hVsmul cg (f 1) hfV
      rw [mul_comm (f 1) (ι cg)]
      exact hVadd _ _ h1 h2

private lemma bivCauchy_zero_of_all {k : Type*} [Field k] (f g : ℕ → ℕ → k) (n : ℕ) :
    ∀ m : ℕ, (∀ i, i ≤ m → polyMul (f i) (g (n - i)) = polyZero) →
      bivCauchy f g n m = polyZero
  | 0, h => h 0 (le_refl 0)
  | m + 1, h => by
    simp only [bivCauchy]
    rw [bivCauchy_zero_of_all f g n m (fun i hi => h i (by omega)), h (m + 1) (le_refl _)]
    funext j
    simp [polyAdd, polyZero]

private lemma bivCauchy_isFinSupp {k : Type*} [Field k] (f g : ℕ → ℕ → k)
    (hf : ∀ i, isFinSupp (f i)) (hg : ∀ j, isFinSupp (g j)) (n : ℕ) :
    ∀ m : ℕ, isFinSupp (bivCauchy f g n m)
  | 0 => isFinSupp_polyMul (hf 0) (hg n)
  | m + 1 => isFinSupp_polyAdd (bivCauchy_isFinSupp f g hf hg n m)
      (isFinSupp_polyMul (hf (m + 1)) (hg (n - (m + 1))))

private lemma isBivFinSupp_zero {k : Type*} [Field k] : isBivFinSupp (bivZero (k := k)) :=
  ⟨⟨0, fun _ _ => rfl⟩, fun _ => isFinSupp_polyZero⟩

private lemma isBivFinSupp_add {k : Type*} [Field k] {f g : ℕ → ℕ → k}
    (hf : isBivFinSupp f) (hg : isBivFinSupp g) : isBivFinSupp (bivAdd f g) := by
  rcases hf with ⟨⟨N₁, hN₁⟩, hsf⟩
  rcases hg with ⟨⟨N₂, hN₂⟩, hsg⟩
  refine ⟨⟨max N₁ N₂, fun n hn => ?_⟩, fun n => isFinSupp_polyAdd (hsf n) (hsg n)⟩
  funext j
  simp only [bivAdd, polyAdd, hN₁ n (by omega), hN₂ n (by omega), polyZero, add_zero]

private lemma isBivFinSupp_mul {k : Type*} [Field k] {f g : ℕ → ℕ → k}
    (hf : isBivFinSupp f) (hg : isBivFinSupp g) : isBivFinSupp (bivMul f g) := by
  rcases hf with ⟨⟨N₁, hN₁⟩, hsf⟩
  rcases hg with ⟨⟨N₂, hN₂⟩, hsg⟩
  refine ⟨⟨N₁ + N₂, fun n hn => ?_⟩, fun n => bivCauchy_isFinSupp f g hsf hsg n n⟩
  apply bivCauchy_zero_of_all
  intro i _
  by_cases hi : N₁ < i
  · rw [hN₁ i hi]
    funext j
    exact polyCauchy_zero_of_all _ _ j j (fun _ _ => by simp [polyZero])
  · rw [hN₂ (n - i) (by omega)]
    funext j
    exact polyCauchy_zero_of_all _ _ j j (fun _ _ => by simp [polyZero])

private lemma bivCauchy_eq_single {k : Type*} [Field k] (f g : ℕ → ℕ → k) (n d : ℕ)
    (hother : ∀ i, i ≠ d → polyMul (f i) (g (n - i)) = polyZero) :
    ∀ m : ℕ, bivCauchy f g n m = if d ≤ m then polyMul (f d) (g (n - d)) else polyZero
  | 0 => by
    simp only [bivCauchy]
    by_cases hd : d = 0
    · subst hd; simp
    · have hnot : ¬ d ≤ 0 := by omega
      simp only [hnot, ↓reduceIte]
      exact hother 0 (by omega)
  | m + 1 => by
    simp only [bivCauchy, bivCauchy_eq_single f g n d hother m]
    by_cases hdm : d ≤ m
    · have hle : d ≤ m + 1 := by omega
      simp only [hdm, hle, ↓reduceIte, hother (m + 1) (by omega)]
      funext j
      simp [polyAdd, polyZero]
    · by_cases hdeq : m + 1 = d
      · subst hdeq
        simp only [hdm, ↓reduceIte, le_refl]
        funext j
        simp [polyAdd, polyZero]
      · have hnot : ¬ d ≤ m + 1 := by omega
        simp only [hdm, hnot, ↓reduceIte, hother (m + 1) hdeq]
        funext j
        simp [polyAdd, polyZero]

private lemma exists_max_nonzero_biv {k : Type*} [Field k] (f : ℕ → ℕ → k) :
    ∀ N : ℕ, (∀ n, N < n → f n = polyZero) → f ≠ bivZero →
      ∃ d : ℕ, f d ≠ polyZero ∧ ∀ n, d < n → f n = polyZero
  | 0, hN, hne => by
    have h0 : f 0 ≠ polyZero := by
      intro h0
      apply hne
      funext n
      by_cases hn : n = 0
      · subst hn; exact h0
      · exact hN n (by omega)
    exact ⟨0, h0, hN⟩
  | N + 1, hN, hne => by
    by_cases htop : f (N + 1) = polyZero
    · apply exists_max_nonzero_biv f N _ hne
      intro n hn
      by_cases hEq : n = N + 1
      · subst hEq; exact htop
      · exact hN n (by omega)
    · exact ⟨N + 1, htop, hN⟩

private lemma bivMul_ne_zero_of_ne_zero {k : Type*} [Field k] {f g : ℕ → ℕ → k}
    (hf : isBivFinSupp f) (hg : isBivFinSupp g) (hf0 : f ≠ bivZero) (hg0 : g ≠ bivZero) :
    bivMul f g ≠ bivZero := by
  rcases hf with ⟨⟨N₁, hN₁⟩, hsf⟩
  rcases hg with ⟨⟨N₂, hN₂⟩, hsg⟩
  rcases exists_max_nonzero_biv f N₁ hN₁ hf0 with ⟨d₁, hd₁_ne, hd₁_max⟩
  rcases exists_max_nonzero_biv g N₂ hN₂ hg0 with ⟨d₂, hd₂_ne, hd₂_max⟩
  intro hzero
  have hval : bivMul f g (d₁ + d₂) = polyMul (f d₁) (g d₂) := by
    unfold bivMul
    rw [bivCauchy_eq_single f g (d₁ + d₂) d₁]
    · simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    · intro i hi
      by_cases hlt : d₁ < i
      · rw [hd₁_max i hlt]
        funext j
        exact polyCauchy_zero_of_all _ _ j j (fun _ _ => by simp [polyZero])
      · rw [hd₂_max (d₁ + d₂ - i) (by omega)]
        funext j
        exact polyCauchy_zero_of_all _ _ j j (fun _ _ => by simp [polyZero])
  have h0 : bivMul f g (d₁ + d₂) = polyZero := congrFun hzero (d₁ + d₂)
  rw [hval] at h0
  exact polyMul_ne_zero_of_ne_zero (hsf d₁) (hsg d₂) hd₁_ne hd₂_ne h0

private lemma part4_biv_prime_chain (k : Type) [Field k] :
    isPrimeInBiv (bivIdealZero (k := k)) ∧
    isPrimeInBiv (bivIdealX (k := k)) ∧
    isPrimeInBiv (bivIdealXY (k := k)) ∧
    (∀ f, bivIdealZero (k := k) f → bivIdealX (k := k) f) ∧
    (∃ f, bivIdealX (k := k) f ∧ ¬ bivIdealZero (k := k) f) ∧
    (∀ f, bivIdealX (k := k) f → bivIdealXY (k := k) f) ∧
    (∃ f, bivIdealXY (k := k) f ∧ ¬ bivIdealX (k := k) f) := by
  have h0 : isPrimeInBiv (bivIdealZero (k := k)) := by
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
    · rintro f rfl; exact isBivFinSupp_zero
    · intro hEq
      have h1 := congrFun (congrFun hEq 0) 0
      simp [bivOne, bivZero, polyOne, polyZero] at h1
    · rintro f g rfl rfl
      funext n j
      simp [bivAdd, polyAdd, bivZero, polyZero]
    · rintro f g rfl _
      funext n
      apply bivCauchy_zero_of_all
      intro i _
      funext j
      exact polyCauchy_zero_of_all _ _ j j (fun _ _ => by simp [bivZero, polyZero])
    · intro f g hf hg hfg
      by_contra hboth
      have hf0 : f ≠ bivZero := fun h => hboth (Or.inl h)
      have hg0 : g ≠ bivZero := fun h => hboth (Or.inr h)
      exact bivMul_ne_zero_of_ne_zero hf hg hf0 hg0 hfg
  have hX : isPrimeInBiv (bivIdealX (k := k)) := by
    refine ⟨fun _ hf => hf.1, ⟨isBivFinSupp_zero, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro ⟨_, h10⟩
      have h1 := congrFun h10 0
      simp [bivOne, polyOne, polyZero] at h1
    · rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
      refine ⟨isBivFinSupp_add hf hg, ?_⟩
      funext j
      simp [bivAdd, polyAdd, hf0, hg0, polyZero]
    · rintro f g ⟨hf, hf0⟩ hg
      refine ⟨isBivFinSupp_mul hf hg, ?_⟩
      simp only [bivMul, bivCauchy, hf0]
      funext j
      exact polyCauchy_zero_of_all _ _ j j (fun _ _ => by simp [polyZero])
    · rintro f g hf hg ⟨_, hfg0⟩
      simp only [bivMul, bivCauchy] at hfg0
      by_contra hboth
      have hf0 : f 0 ≠ polyZero := fun h => hboth (Or.inl ⟨hf, h⟩)
      have hg0 : g 0 ≠ polyZero := fun h => hboth (Or.inr ⟨hg, h⟩)
      exact polyMul_ne_zero_of_ne_zero (hf.2 0) (hg.2 0) hf0 hg0 hfg0
  have hXY : isPrimeInBiv (bivIdealXY (k := k)) := by
    refine ⟨fun _ hf => hf.1, ⟨isBivFinSupp_zero, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro ⟨_, h10⟩
      simp [bivOne, polyOne] at h10
    · rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
      exact ⟨isBivFinSupp_add hf hg, by simp [bivAdd, polyAdd, hf0, hg0]⟩
    · rintro f g ⟨hf, hf0⟩ hg
      exact ⟨isBivFinSupp_mul hf hg, by simp [bivMul, bivCauchy, polyMul, polyCauchy, hf0]⟩
    · rintro f g hf hg ⟨_, hfg0⟩
      simp only [bivMul, bivCauchy, polyMul, polyCauchy] at hfg0
      rcases mul_eq_zero.mp hfg0 with hf0 | hg0
      · left; exact ⟨hf, hf0⟩
      · right; exact ⟨hg, hg0⟩
  refine ⟨h0, hX, hXY, ?_, ?_, ?_, ?_⟩
  · rintro f rfl
    exact ⟨isBivFinSupp_zero, rfl⟩
  · let fx : ℕ → ℕ → k := fun n => if n = 1 then polyOne else polyZero
    refine ⟨fx, ⟨⟨⟨1, fun n hn => by simp [fx, show n ≠ 1 by omega]⟩, fun n => ?_⟩, by simp [fx]⟩, ?_⟩
    · by_cases hn : n = 1
      · subst hn; simpa [fx] using isFinSupp_polyOne
      · simpa [fx, hn] using isFinSupp_polyZero
    · intro hEq
      have h1 := congrFun (congrFun hEq 1) 0
      simp [fx, bivZero, polyOne, polyZero] at h1
  · rintro f ⟨hf, hf0⟩
    exact ⟨hf, by rw [hf0]; rfl⟩
  · let fy : ℕ → ℕ → k := fun n => if n = 0 then polyMono 1 1 else polyZero
    refine ⟨fy, ⟨⟨⟨0, fun n hn => by simp [fy, show n ≠ 0 by omega]⟩, fun n => ?_⟩, by simp [fy, polyMono]⟩, ?_⟩
    · by_cases hn : n = 0
      · subst hn; simpa [fy] using isFinSupp_polyMono 1 (1 : k)
      · simpa [fy, hn] using isFinSupp_polyZero
    · intro ⟨_, hfy0⟩
      have h1 := congrFun hfy0 1
      simp [fy, polyMono, polyZero] at h1

end OMA.P_mo_256091

theorem OMA.solution : type_of% @OMA.S_mo_256091.main := by
  exact ⟨OMA.P_mo_256091.part1_field_collapse,
    OMA.P_mo_256091.part2_graded_B_height_one,
    OMA.P_mo_256091.part3_deg1_obstruction,
    OMA.P_mo_256091.part4_biv_prime_chain⟩
