import OMAStatements.S_oeis_a226014

/-!
The least odd-part return orbit injects into the positive odd residues.
If it has the maximum size, every positive odd residue is coprime to the
modulus, which forces primality. For the Mersenne branch, a modular-power
certificate through exponent 128 and Lucas–Lehmer tests handle the finite
range. Exponents divisible by four are excluded by reduction modulo five.
-/

namespace OMA.R_oeis_a226014_R1

private def step (n t : ℕ) : ℕ := (t + n) / 2 ^ (t + n).factorization 2

private def Returns (n : ℕ) : Set ℕ := {k | 0 < k ∧ (step n)^[k] 1 = 1}

private noncomputable def period (n : ℕ) : ℕ := sInf (Returns n)

private theorem orbit {n : ℕ} (hn : 1 < n) (ho : Odd n) (i : ℕ) :
    let t := (step n)^[i] 1
    0 < t ∧ t < n ∧ Odd t ∧ n.Coprime t := by
  induction i with
  | zero => simpa using (show 0 < (1 : ℕ) ∧ 1 < n ∧ Odd (1 : ℕ) ∧ n.Coprime 1 from
      ⟨by decide, hn, by decide, Nat.coprime_one_right _⟩)
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    let t := (step n)^[i] 1
    change 0 < step n t ∧ step n t < n ∧ Odd (step n t) ∧ n.Coprime (step n t)
    have hn' : t + n ≠ 0 := by omega
    have hp : 0 < step n t := Nat.ordCompl_pos 2 hn'
    have hodd : Odd (step n t) := by
      have hnot : ¬2 ∣ step n t := Nat.not_dvd_ordCompl Nat.prime_two hn'
      rw [Nat.odd_iff]
      rw [Nat.dvd_iff_mod_eq_zero] at hnot
      omega
    have hd : 2 ∣ t + n := by
      obtain ⟨a, ha⟩ := ih.2.2.1
      obtain ⟨b, hb⟩ := ho
      exact ⟨a + b + 1, by omega⟩
    have he := (Nat.prime_two.dvd_iff_one_le_factorization hn').mp hd
    have h2 : 2 ≤ 2 ^ (t + n).factorization 2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he
    have hc : step n t < n := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      have hmul := Nat.mul_le_mul_left n h2
      omega
    have hcop : n.Coprime (t + n) := Nat.coprime_add_self_right.mpr ih.2.2.2
    exact ⟨hp, hc, hodd, hcop.of_dvd_right (Nat.ordCompl_dvd (t + n) 2)⟩

/-- An orbit containing half the residues forces the modulus to be prime. -/
theorem prime_of_full_period {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hfull : n - 1 = period n * 2) : n.Prime := by
  have hpos : 0 < period n := by omega
  have hne : (Returns n).Nonempty := by
    by_contra hn'
    have hempty := Set.not_nonempty_iff_eq_empty.mp hn'
    simp [period, hempty] at hpos
  have hret : 0 < period n ∧ (step n)^[period n] 1 = 1 := Nat.sInf_mem hne
  let f : Fin (period n) → Fin (period n) := fun i =>
    ⟨((step n)^[i.val] 1) / 2, by
      have h := orbit hn ho i.val
      have hodd := Nat.odd_iff.mp h.2.2.1
      have hlt := h.2.1
      obtain ⟨k, hk⟩ := ho
      omega⟩
  have hcollision {i j : ℕ} (hij : i < j) (hj : j < period n)
      (he : (step n)^[i] 1 = (step n)^[j] 1) : False := by
    have h := congrArg ((step n)^[period n - j]) he
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show period n - j + j = period n by omega, hret.2] at h
    have hle : period n ≤ period n - j + i :=
      Nat.sInf_le (show period n - j + i ∈ Returns n from ⟨by omega, h⟩)
    omega
  have hf : Function.Injective f := by
    intro i j h
    have he : ((step n)^[i.val] 1) / 2 = ((step n)^[j.val] 1) / 2 := congrArg Fin.val h
    have hi := (orbit hn ho i.val).2.2.1
    have hj := (orbit hn ho j.val).2.2.1
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    have hval : (step n)^[i.val] 1 = (step n)^[j.val] 1 := by omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (hcollision hlt j.isLt hval).elim
    · exact heq
    · exact (hcollision hgt i.isLt hval.symm).elim
  refine Nat.prime_def_lt.mpr ⟨by omega, ?_⟩
  intro d hd hdn
  have hdodd : Odd d := by
    rw [Nat.odd_iff] at ho ⊢
    by_contra h
    have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    have htwo := Nat.mod_eq_zero_of_dvd (hd2.trans hdn)
    omega
  let j : Fin (period n) := ⟨d / 2, by
    obtain ⟨a, ha⟩ := ho
    have hodd := Nat.odd_iff.mp hdodd
    omega⟩
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf j
  have hv : ((step n)^[i.val] 1) / 2 = d / 2 := congrArg Fin.val hi
  have hold := orbit hn ho i.val
  obtain ⟨a, ha⟩ := hold.2.2.1
  obtain ⟨b, hb⟩ := hdodd
  have hval : (step n)^[i.val] 1 = d := by omega
  have hcop : n.Coprime d := hval ▸ hold.2.2.2
  simpa using hcop.of_dvd_left hdn

private def powBits {n : ℕ} : ℕ → ZMod n → ℕ → ZMod n
  | 0, _, _ => 1
  | k + 1, a, e => powBits k (a * a) (e / 2) * if e % 2 = 0 then 1 else a

private theorem powBits_eq {n k e : ℕ} (a : ZMod n) (he : e < 2 ^ k) :
    powBits k a e = a ^ e := by
  induction k generalizing a e with
  | zero =>
    have hz : e = 0 := Nat.lt_one_iff.mp he
    simp [powBits, hz]
  | succ k ih =>
    have hdiv : e / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using he)
    have hbit : (if e % 2 = 0 then (1 : ZMod n) else a) = a ^ (e % 2) := by
      by_cases h : e % 2 = 0
      · simp [h]
      · rw [if_neg h, show e % 2 = 1 by omega, pow_one]
    rw [powBits, ih (a * a) hdiv, hbit, ← pow_two, ← pow_mul, ← pow_add]
    congr 1
    omega

private def smallCheck (k : ℕ) : Bool :=
  decide (k ≤ 1) || (powBits k (10 : ZMod (mersenne k)) (mersenne k - 1) != 1) ||
    decide (k ∈ [2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem smallChecked : (List.range 129).all smallCheck = true := by decide +kernel

private theorem small_mersenne {k : ℕ} (hklo : 1 < k) (hk : k ≤ 128)
    (h : (10 : ZMod (mersenne k)) ^ (mersenne k - 1) = 1) : (mersenne k).Prime := by
  have ht := List.all_eq_true.mp smallChecked k (List.mem_range.mpr (by omega))
  have hb : mersenne k - 1 < 2 ^ k := by
    unfold mersenne
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    omega
  have hm : k ∈ [2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127] := by
    simpa [smallCheck, not_le.mpr hklo, powBits_eq (10 : ZMod (mersenne k)) hb, h] using ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  all_goals exact lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)

private theorem no_five {n : ℕ} (hn : 1 < n) (h : (10 : ZMod n) ^ (n - 1) = 1) : ¬5 ∣ n := by
  intro hd
  have hm := congrArg (ZMod.castHom hd (ZMod 5)) h
  rw [map_pow, map_ofNat, map_one] at hm
  rw [show (10 : ZMod 5) = 0 by decide, zero_pow (by omega : n - 1 ≠ 0)] at hm
  exact (by decide : (0 : ZMod 5) ≠ 1) hm

private theorem exponent_not_four {n k : ℕ} (h : n + 1 = 2 ^ k) (hfive : ¬5 ∣ n) : ¬4 ∣ k := by
  rintro ⟨j, rfl⟩
  have hc : (2 : ℕ) ^ 4 ≡ 1 [MOD 5] := by decide
  have hcon := hc.pow j
  rw [← pow_mul, ← h, one_pow] at hcon
  have hm : (n + 1) % 5 = 1 := hcon
  exact hfive (Nat.dvd_of_mod_eq_zero (by omega))

/-- The odd-part orbit has size at most one quarter of the preceding even integer. -/
def H1 : Prop := ∀ n x : ℕ, 1 < n → Odd n → orderOf (10 : ZMod n) ∣ n - 1 →
  2 ≤ x → n - 1 = period n * 2 ^ x → n.Prime

/-- The large Mersenne exponents that pass the base-ten and modulo-five tests. -/
def H2 : Prop := ∀ k : ℕ, 128 < k → ¬4 ∣ k →
  (10 : ZMod (mersenne k)) ^ (mersenne k - 1) = 1 → (mersenne k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226014.main := by
  intro h₁ h₂ n hn ho h10 h
  rcases h with ⟨x, hx, he⟩ | ⟨k, hk, he⟩
  · change n - 1 = period n * 2 ^ x at he
    by_cases hx' : x = 1
    · exact prime_of_full_period hn ho (by simpa [hx'] using he)
    · exact h₁ n x hn ho h10 (by omega) he
  · have hp : (10 : ZMod n) ^ (n - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp h10
    have h4 := exponent_not_four he (no_five hn hp)
    have hm : n = mersenne k := by unfold mersenne; omega
    subst n
    by_cases hb : k ≤ 128
    · have hklo : 1 < k := by
        by_contra! hkl
        interval_cases k
        norm_num [mersenne] at hn
      exact small_mersenne hklo hb hp
    · exact h₂ k (by omega) h4 hp

end OMA.R_oeis_a226014_R1
