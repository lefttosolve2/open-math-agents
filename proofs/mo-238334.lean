import OMAStatements.S_mo_238334

/- Crux: reflection of the localization relation.
∀ {R U X Y : Type} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]
  (S : Submonoid R) (j : U →ₗ[R] X) (f : X →ₗ[R] Y),
  (∀ x : X, f x = 0 ↔ ∃ u : U, j u = x) →
  (∀ u : U, ∃ s : S, (s : R) • u = 0) →
  ∀ a b : X × S,
    (∃ t : S, (t : R) • ((b.2 : R) • f a.1 - (a.2 : R) • f b.1) = 0) →
    ∃ t : S, (t : R) • ((b.2 : R) • a.1 - (a.2 : R) • b.1) = 0
-/

open OMA.S_mo_238334

private theorem zpRel_C_mul_of_coeff_zero (p : ℕ) (s : Polynomial ℤ)
    (hs : s.coeff 0 = 0) : zpRel p (Polynomial.C (p : ℤ) * s) 0 := by
  constructor
  · simp [hs]
  · intro n _
    exact ⟨s.coeff n, by simp⟩

private theorem natCast_not_dvd_one (p : ℕ) (hp : 2 ≤ p) : ¬ (p : ℤ) ∣ 1 := by
  intro hd
  have hdNat : p ∣ (1 : ℕ) := Int.natCast_dvd_natCast.mp hd
  have hpOne : p = 1 := Nat.dvd_one.mp hdNat
  omega

private theorem isLocZero_of_zero_mem {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {S : Submonoid R} (hzero : (0 : R) ∈ S) :
    isLocZero (M := M) S := by
  intro m
  exact ⟨⟨0, hzero⟩, zero_smul R m⟩

theorem OMA.solution : type_of% @OMA.S_mo_238334.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R H_rel H_X H_F H_rel' _ _ _ _ _ _ _ _ _
      S j iStar δ hexact₁ hexact₂ hloc₁ hloc₂
    refine ⟨?preserve, ?reflect, ?lift⟩
    case reflect =>
      intro a b ⟨t, ht⟩
      let d : H_X := (b.2 : R) • a.1 - (a.2 : R) • b.1
      change (t : R) • ((b.2 : R) • iStar a.1 - (a.2 : R) • iStar b.1) = 0 at ht
      have hker : iStar ((t : R) • d) = 0 := by
        simpa only [d, map_smul, map_sub] using ht
      obtain ⟨u, hu⟩ := (hexact₁ _).mp hker
      obtain ⟨v, hv⟩ := hloc₁ u
      refine ⟨v * t, ?_⟩
      change ((v : R) * (t : R)) • d = 0
      rw [mul_smul, ← hu, ← map_smul, hv, map_zero]
    case preserve =>
      intro a b ⟨t, ht⟩
      refine ⟨t, ?_⟩
      change (t : R) • ((b.2 : R) • iStar a.1 - (a.2 : R) • iStar b.1) = 0
      simpa only [map_smul, map_sub, map_zero] using congrArg iStar ht
    case lift =>
      intro y
      obtain ⟨t, ht⟩ := hloc₂ (δ y.1)
      have hker : δ ((t : R) • y.1) = 0 := by
        simpa only [map_smul] using ht
      obtain ⟨x, hx⟩ := (hexact₂ _).mp hker
      refine ⟨(x, y.2 * t), 1, ?_⟩
      change (1 : R) • ((y.2 : R) • iStar x - ((y.2 : R) * (t : R)) • y.1) = 0
      rw [hx, mul_smul, sub_self, smul_zero]
  · intro p hp
    refine ⟨?_, ?_, zpRel_C_mul_of_coeff_zero p Polynomial.X (by simp)⟩
    · intro h
      have hzero : (p : ℤ) = 0 := by simpa using h.1
      omega
    · intro h
      apply natCast_not_dvd_one p hp
      simpa using h.2 1 le_rfl
  · intro p hp
    refine ⟨zpRel_C_mul_of_coeff_zero p, ?_⟩
    intro k h
    cases k with
    | zero => simpa using h.1
    | succ k =>
        apply natCast_not_dvd_one p hp
        simpa only [Polynomial.coeff_X_pow_self, Polynomial.coeff_zero, sub_zero] using
          h.2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  · intro R _ p q a b hcoprime x y hpx hqy S hxS hyS
    have hbezout : (a : R) * (p : R) + (b : R) * (q : R) = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
        congrArg (fun z : ℤ => (z : R)) hcoprime
    have hp : (p : R) * (x * y) = 0 := by rw [← mul_assoc, hpx, zero_mul]
    have hq : (q : R) * (x * y) = 0 := by rw [mul_left_comm, hqy, mul_zero]
    have hxy : x * y = 0 := calc
      x * y = 1 * (x * y) := (one_mul _).symm
      _ = 0 := by
        rw [← hbezout]
        simp only [add_mul, mul_assoc, hp, hq, mul_zero, add_zero]
    obtain ⟨r₁, hr₁⟩ := hxS
    obtain ⟨r₂, hr₂⟩ := hyS
    have hzero : (0 : R) ∈ S := by
      have hprod := S.mul_mem hr₁ hr₂
      rwa [mul_mul_mul_comm r₁ x r₂ y, hxy, mul_zero] at hprod
    exact ⟨hzero, isLocZero_of_zero_mem hzero⟩
  · intro R _ p u hpu x hpx S hxS
    have hx : x = 0 := calc
      x = (u * (p : R)) * x := by rw [hpu, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
    obtain ⟨r, hr⟩ := hxS
    have hzero : (0 : R) ∈ S := by simpa only [hx, mul_zero] using hr
    exact ⟨hx, hzero, isLocZero_of_zero_mem hzero⟩
