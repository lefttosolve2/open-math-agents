import OMAStatements.S_mo_453777
import Mathlib

lemma OMA.int_zero_of_pow_dvd (b : ℕ) (hb : 1 < b) (z : ℤ)
    (h : ∀ N : ℕ, (b : ℤ) ^ N ∣ z) : z = 0 := by
  by_contra hz
  have h1 := h z.natAbs
  have h2 : b ^ z.natAbs ∣ z.natAbs := by
    have h5 : ((b ^ z.natAbs : ℕ) : ℤ) ∣ z := by
      push_cast
      exact h1
    exact Int.natCast_dvd.mp h5
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h2
  have h4 : z.natAbs < b ^ z.natAbs := Nat.lt_pow_self hb
  omega

lemma OMA.specker_key {R : Type} [CommRing R] (μ : (ℕ → R) →ₗ[R] R)
    (hμ : ∀ i : ℕ, μ (Pi.single i 1) = 0) (q : R) (w : ℕ → R) (N : ℕ) :
    ∃ r : R, μ (fun n => q ^ n * w n) = q ^ N * r := by
  have hs : ∀ (i : ℕ) (r : R), μ (Pi.single i r) = 0 := by
    intro i r
    have h0 : (Pi.single i r : ℕ → R) = r • (Pi.single i 1 : ℕ → R) := by
      funext n
      by_cases h : n = i
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]
    rw [h0, map_smul, hμ, smul_zero]
  have hz : ∀ (M : ℕ) (v : ℕ → R),
      μ v = μ (fun n => if n < M then 0 else v n) := by
    intro M v
    induction M with
    | zero => simp
    | succ M ih =>
      rw [ih]
      have h0 : (fun n => if n < M then (0 : R) else v n)
          = Pi.single M (v M) + (fun n => if n < M + 1 then (0 : R) else v n) := by
        funext n
        rcases lt_trichotomy n M with h | h | h
        · have h' : n < M + 1 := by omega
          simp only [Pi.add_apply, Pi.single_eq_of_ne h.ne, if_pos h, if_pos h', add_zero]
        · subst h
          simp
        · have h1 : ¬ n < M := by omega
          have h2 : ¬ n < M + 1 := by omega
          simp only [Pi.add_apply, Pi.single_eq_of_ne h.ne', if_neg h1, if_neg h2, zero_add]
      rw [h0, map_add, hs, zero_add]
  rw [hz N]
  refine ⟨μ (fun n => if n < N then 0 else q ^ (n - N) * w n), ?_⟩
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  funext n
  by_cases h : n < N
  · simp [h]
  · have h1 : n = N + (n - N) := by omega
    simp only [Pi.smul_apply, if_neg h, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, ← h1]

lemma OMA.prespeck {R : Type} [CommRing R]
    (h2 : ∀ z : R, (∀ N : ℕ, ∃ r : R, z = 2 ^ N * r) → z = 0)
    (h3 : ∀ z : R, (∀ N : ℕ, ∃ r : R, z = 3 ^ N * r) → z = 0) :
    OMA.S_mo_453777.Prespeckerian R := by
  intro μ hμ
  have hcop : ∀ n : ℕ, IsCoprime ((2 : R) ^ n) ((3 : R) ^ n) := by
    intro n
    apply IsCoprime.pow
    exact ⟨-1, 1, by ring⟩
  choose a b hab using hcop
  apply LinearMap.ext
  intro v
  have hv : v = (fun n => (2 : R) ^ n * (a n * v n))
      + (fun n => (3 : R) ^ n * (b n * v n)) := by
    funext n
    have h0 := hab n
    rw [Pi.add_apply]
    calc v n = (a n * 2 ^ n + b n * 3 ^ n) * v n := by rw [h0, one_mul]
      _ = 2 ^ n * (a n * v n) + 3 ^ n * (b n * v n) := by ring
  have e2 := h2 _ (fun N => OMA.specker_key μ hμ 2 (fun n => a n * v n) N)
  have e3 := h3 _ (fun N => OMA.specker_key μ hμ 3 (fun n => b n * v n) N)
  rw [LinearMap.zero_apply, hv, map_add, e2, e3, add_zero]

lemma OMA.not_speck {R : Type} [CommRing R] (μ : (ℕ → R) →ₗ[R] R)
    (hμ : ∀ i : ℕ, μ (Pi.single i 1) ≠ 0) : ¬ OMA.S_mo_453777.Speckerian R := by
  intro h
  obtain ⟨x, hx⟩ := h μ
  obtain ⟨i, hi⟩ : ∃ i, i ∉ x.support := Infinite.exists_notMem_finset x.support
  apply hμ i
  rw [hx, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hne : j ≠ i := by
    rintro rfl
    exact hi hj
  simp [Pi.single_eq_of_ne hne]

noncomputable def OMA.diagMap {R : Type} [CommRing R] (e : R ≃+* (ℕ → ℤ)) :
    (ℕ → R) →ₗ[R] R where
  toFun v := e.symm (fun n => e (v n) n)
  map_add' x y := by
    apply e.injective
    funext n
    simp
  map_smul' r x := by
    apply e.injective
    funext n
    simp

theorem OMA.solution : type_of% @OMA.S_mo_453777.main := by
  refine ⟨ℕ → ℤ, Pi.commRing, OMA.prespeck ?_ ?_, ?_⟩
  · intro z hz
    funext j
    show z j = 0
    apply OMA.int_zero_of_pow_dvd 2 (by norm_num)
    intro N
    obtain ⟨r, hr⟩ := hz N
    rw [hr]
    exact ⟨r j, by simp⟩
  · intro z hz
    funext j
    show z j = 0
    apply OMA.int_zero_of_pow_dvd 3 (by norm_num)
    intro N
    obtain ⟨r, hr⟩ := hz N
    rw [hr]
    exact ⟨r j, by simp⟩
  · refine OMA.not_speck (OMA.diagMap (RingEquiv.refl (ℕ → ℤ))) ?_
    intro i h
    have h2 := congrArg (fun z : ℕ → ℤ => z i) h
    simp [OMA.diagMap] at h2
