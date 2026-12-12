import OMAStatements.S_oeis_a393928

namespace OMA.R_oeis_a393928_R1

private theorem prime_block_nth {f : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (hmono : StrictMono f) (hpr : ∀ i < k, (f i).Prime)
    (hgap : ∀ i, i + 1 < k → ∀ q, f i < q → q < f (i + 1) → ¬ q.Prime) :
    ∃ n : ℕ, ∀ i < k, Nat.nth Nat.Prime (n + i) = f i := by
  have hmono' : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨n, _, hn⟩ := Nat.exists_lt_card_nth_eq (hpr 0 hk)
  refine ⟨n, ?_⟩
  intro i
  induction i with
  | zero => simpa using fun _ : 0 < k => hn
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    obtain ⟨m, _, hm⟩ := Nat.exists_lt_card_nth_eq (hpr (i + 1) hi)
    have hlt : n + i < m := hmono'.lt_iff_lt.mp (by rw [hprev, hm]; exact hmono (by omega))
    have hle : m ≤ n + i + 1 := by
      by_contra! h
      have hl := hmono' (show n + i < n + i + 1 by omega)
      have hr := hmono' h
      rw [hprev] at hl
      rw [hm] at hr
      exact hgap i hi _ hl hr (Nat.prime_nth_prime _)
    have heq : n + (i + 1) = m := by omega
    change Nat.nth Nat.Prime (n + (i + 1)) = f (i + 1)
    rw [heq, hm]

private theorem choose_affine_residue {ℓ A b r : ℕ} (hℓ : ℓ.Prime) (hA : ¬ ℓ ∣ A) :
    ∃ t : ℕ, ((A * t + b : ℕ) : ZMod ℓ) = (r : ZMod ℓ) := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hAn : (A : ZMod ℓ) ≠ 0 := fun h => hA ((ZMod.natCast_eq_zero_iff A ℓ).mp h)
  let z : ZMod ℓ := ((r : ZMod ℓ) - (b : ZMod ℓ)) / (A : ZMod ℓ)
  refine ⟨z.val, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp [z]
  rw [mul_div_cancel₀ _ hAn, sub_add_cancel]

private theorem good_residues {p d b : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) (hb : p ∣ b) :
    (Finset.range (p - 1)).image (fun i => (b + d * (i + 1)) % p) = Finset.Icc 1 (p - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hdc : (d : ZMod p) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff d p).mp h)
  have hbc : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hb
  ext a
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, by have := Nat.mod_lt (b + d * (i + 1)) hp.pos; omega⟩
    by_contra! hz
    have hzero : p ∣ b + d * (i + 1) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hdvd : p ∣ d * (i + 1) := (Nat.dvd_add_iff_right hb).mpr hzero
    have hle := Nat.le_of_dvd (by omega : 0 < i + 1) ((hp.dvd_mul.mp hdvd).resolve_left hd)
    omega
  · rintro ⟨ha, hap⟩
    have hpa : a < p := by have := hp.two_le; omega
    have hac : (a : ZMod p) ≠ 0 := by
      intro h
      have hz := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hpa, ZMod.val_zero] at hz
      omega
    let z : ZMod p := (a : ZMod p) / (d : ZMod p)
    have hz : z ≠ 0 := div_ne_zero hac hdc
    have hzval : 0 < z.val := by
      by_contra! h
      have heq : z.val = 0 := by omega
      apply hz
      rw [← ZMod.natCast_zmod_val z, heq, Nat.cast_zero]
    have hzp := ZMod.val_lt z
    refine ⟨z.val - 1, by omega, ?_⟩
    have hzsucc : z.val - 1 + 1 = z.val := by omega
    rw [hzsucc, ← ZMod.val_natCast p]
    have hcast : ((b + d * z.val : ℕ) : ZMod p) = (a : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_mul, hbc, zero_add, ZMod.natCast_zmod_val]
      exact mul_div_cancel₀ _ hdc
    rw [hcast, ZMod.val_natCast_of_lt hpa]

/-- The equal-spacing, common-slope case of the qualitative prime tuple conjecture. -/
def H1 : Prop :=
  ∀ A b d k : ℕ, 0 < A → 0 < d →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ ℓ ∣ A * t + b + d * i) →
    ∀ bound : ℕ, ∃ t : ℕ, bound < t ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k →
      (A * t + b + d * i).Prime

/-- An arithmetic progression preserving the chosen nonzero residue classes and
covering every intervening off-progression offset by a proper divisor. -/
def H2 : Prop :=
  ∀ p d k : ℕ, p.Prime → ¬ p ∣ d → 0 < d → k < p →
    ∃ A b bound : ℕ, 0 < A ∧ p ∣ A ∧ p ∣ b ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ A → ∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ ℓ ∣ b + d * i) ∧
      (∀ t j : ℕ, bound < t → 0 < j → j < d * k → ¬ d ∣ j → ¬ (A * t + b + j).Prime)

/-- Combine divisibility covering with simultaneous primality, then identify the
block in the enumeration of all primes. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393928.main := by
  intro htuple hcover p hp
  let k := p - 1
  let d := k.factorial
  have hk : 0 < k := Nat.sub_pos_of_lt hp.one_lt
  have hkp : k < p := by dsimp [k]; have := hp.two_le; omega
  have hd : 0 < d := Nat.factorial_pos _
  have hpd : ¬ p ∣ d := fun h => (not_le_of_gt hkp) (hp.dvd_factorial.mp h)
  obtain ⟨A, b, bound, hA, hpA, hpb, hfixed, hgap⟩ := hcover p d k hp hpd hd hkp
  have hadm : ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ ℓ ∣ A * t + b + d * i := by
    intro ℓ hℓ
    by_cases hℓA : ℓ ∣ A
    · exact ⟨0, by simpa using hfixed ℓ hℓ hℓA⟩
    by_cases hℓd : ℓ ∣ d
    · obtain ⟨t, ht⟩ := choose_affine_residue (r := 1) hℓ hℓA
      let : Fact ℓ.Prime := ⟨hℓ⟩
      have hdz := (ZMod.natCast_eq_zero_iff d ℓ).mpr hℓd
      refine ⟨t, fun i _ _ h => ?_⟩
      have hz := (ZMod.natCast_eq_zero_iff _ ℓ).mpr h
      rw [Nat.cast_add, ht, Nat.cast_mul, hdz, zero_mul, add_zero, Nat.cast_one] at hz
      exact one_ne_zero hz
    · have hkℓ : k < ℓ := lt_of_not_ge fun h => hℓd (hℓ.dvd_factorial.mpr h)
      obtain ⟨t, ht⟩ := choose_affine_residue (r := 0) hℓ hℓA
      have htz : ℓ ∣ A * t + b := (ZMod.natCast_eq_zero_iff _ ℓ).mp (by simpa using ht)
      refine ⟨t, fun i hi hik h => ?_⟩
      have hdiv : ℓ ∣ d * i := (Nat.dvd_add_iff_right htz).mpr h
      exact (not_le_of_gt (hik.trans_lt hkℓ)) (Nat.le_of_dvd (by omega) ((hℓ.dvd_mul.mp hdiv).resolve_left hℓd))
  obtain ⟨t, ht, hprime⟩ := htuple A b d k hA hd hadm bound
  let c := A * t + b
  let f : ℕ → ℕ := fun i => c + d * (i + 1)
  have hcp : p ∣ c := dvd_add (dvd_mul_of_dvd_left hpA _) hpb
  have hpr : ∀ i < k, (f i).Prime := fun i hi => hprime (i + 1) (by omega) (by omega)
  have hf : StrictMono f := by
    intro i j hij
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) hd) c
  have hfgap : ∀ i, i + 1 < k → ∀ q, f i < q → q < f (i + 1) → ¬ q.Prime := by
    intro i hi q hl hr
    change c + d * (i + 1) < q at hl
    change q < c + d * (i + 1 + 1) at hr
    let j := q - c
    have hq : q = c + j := by dsimp [j]; omega
    rw [hq] at hl hr ⊢
    have hjlo : d * (i + 1) < j := by omega
    have hjhi : j < d * (i + 1 + 1) := by omega
    have hjk : j < d * k := hjhi.trans_le (Nat.mul_le_mul_left d (by omega))
    have hjd : ¬ d ∣ j := by
      rintro ⟨u, huj⟩
      rw [huj] at hjlo hjhi
      have hu := Nat.lt_of_mul_lt_mul_left hjlo
      have hu' := Nat.lt_of_mul_lt_mul_left hjhi
      omega
    exact hgap t j ht (by omega) hjk hjd
  obtain ⟨n, hn⟩ := prime_block_nth hk hf hpr hfgap
  refine ⟨f 0, hpr 0 hk, n, by simpa using hn 0 hk, ?_⟩
  have heq := Finset.image_congr (s := Finset.range (p - 1))
    (f := fun i => Nat.nth Nat.Prime (n + i) % p)
    (g := fun i => (c + d * (i + 1)) % p) fun i hi =>
      congrArg (· % p) (hn i (Finset.mem_range.mp hi))
  exact heq.trans (good_residues hp hpd hcp)

end OMA.R_oeis_a393928_R1
