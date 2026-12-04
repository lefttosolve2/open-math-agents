import OMAReductions.R_oeis_a241492_R1

open OMA.S_oeis_a241492

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma smallPrimes_cover : ∀ q < 33, q.Prime → q ∈ smallPrimes := by decide +kernel
private lemma smallPrimes_ge2 : ∀ q ∈ smallPrimes, 2 ≤ q := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 1089) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 33 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private lemma isPrimeB_complete (p : ℕ) (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun q hq => ?_⟩
  by_cases hlt : p < q * q
  · exact Or.inl hlt
  · right
    intro hmod
    have hq2 := smallPrimes_ge2 q hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · omega
    · nlinarith

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powMod fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 1 then (sq * (a % m)) % m else sq

private lemma powMod_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powMod fuel a e m = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro a e m he
    have : e = 0 := by omega
    subst this; simp [powMod]
  | succ fuel ih =>
    intro a e m he
    simp only [powMod]
    split_ifs with he0 hodd
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih a (e / 2) m hlt]
      have heq : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_add, pow_one]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih a (e / 2) m hlt]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]

private def stripOne : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, q => if q ≤ 1 then n else if n % q = 0 then stripOne fuel (n / q) q else n

private lemma stripOne_dvd_preserved : ∀ (fuel n q r : ℕ), r.Prime → q.Prime → r ≠ q → r ∣ n →
    r ∣ stripOne fuel n q := by
  intro fuel
  induction fuel with
  | zero => intro n q r _ _ _ h; exact h
  | succ fuel ih =>
    intro n q r hr hq hne hdvd
    simp only [stripOne]
    split_ifs with hq1 hmod
    · exact hdvd
    · apply ih (n / q) q r hr hq hne
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [← hmul] at hdvd
      rcases hr.dvd_mul.mp hdvd with hrq | hrdiv
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq) hne
      · exact hrdiv
    · exact hdvd

private def stripAll : ℕ → List ℕ → ℕ
  | n, [] => n
  | n, q :: qs => stripAll (stripOne 11 n q) qs

private lemma stripAll_eq_one_mem : ∀ (qs : List ℕ) (n r : ℕ),
    (∀ q ∈ qs, q.Prime) → r.Prime → r ∣ n → stripAll n qs = 1 → r ∈ qs := by
  intro qs
  induction qs with
  | nil =>
    intro n r _ hr hdvd h1
    simp only [stripAll] at h1
    rw [h1] at hdvd
    exact absurd hdvd hr.not_dvd_one
  | cons q tl ih =>
    intro n r hqs hr hdvd h1
    simp only [stripAll] at h1
    by_cases hrq : r = q
    · subst hrq; exact List.mem_cons_self ..
    · right
      have hq : q.Prime := hqs q (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, x.Prime := fun x hx => hqs x (List.mem_cons_of_mem q hx)
      exact ih (stripOne 11 n q) r htl hr (stripOne_dvd_preserved 11 n q r hr hq hrq hdvd) h1

private lemma prim_root_of_check (p g : ℕ) (qs : List ℕ)
    (hp : p.Prime) (hp1000 : p ≤ 1000) (hg0 : 0 < g) (hglt : g < p)
    (hstrip : stripAll (p - 1) qs = 1)
    (hqs : ∀ q ∈ qs, q.Prime ∧ powMod 11 g ((p - 1) / q) p ≠ 1) :
    IsPrimitiveRootMod g p := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold IsPrimitiveRootMod
  have hg_ne0 : (g : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h0
    have := Nat.le_of_dvd hg0 hdvd
    omega
  have hflt : (g : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg_ne0
  have hd_dvd : orderOf (g : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hp_sub_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hd_le : orderOf (g : ZMod p) ≤ p - 1 := Nat.le_of_dvd hp_sub_pos hd_dvd
  by_contra hne
  have hd_lt : orderOf (g : ZMod p) < p - 1 := by omega
  rcases hd_dvd with ⟨c, hc⟩
  have hc2 : 2 ≤ c := by nlinarith
  set q := c.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqc : q ∣ c := Nat.minFac_dvd c
  have hqp : q ∣ p - 1 := by rw [hc]; exact dvd_mul_of_dvd_right hqc _
  have hqmem : q ∈ qs := stripAll_eq_one_mem qs (p - 1) q (fun x hx => (hqs x hx).1) hq hqp hstrip
  have hd_div : orderOf (g : ZMod p) ∣ (p - 1) / q := by
    rcases hqc with ⟨c', hc'⟩
    refine ⟨c', ?_⟩
    have hmul : q * (orderOf (g : ZMod p) * c') = p - 1 := by rw [hc, hc']; ring
    rw [← hmul, Nat.mul_div_right _ hq.pos]
  have hpow1 : (g : ZMod p) ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_div
  have hmod1 : g ^ ((p - 1) / q) % p = 1 := by
    have hcast : ((g ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hpow1
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast
  have hlt11 : (p - 1) / q < 2 ^ 11 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hne1 := (hqs q hqmem).2
  rw [powMod_eq 11 g ((p - 1) / q) p hlt11] at hne1
  exact hne1 hmod1

private def witnesses : List (ℕ × List ℕ) := [
  (0, []), (0, []), (0, []), (1, [2, 5]), (0, []), (1, [2, 3]), (0, []), (0, []),
  (0, []), (2, [2]), (0, []), (1, [2, 3]), (0, []), (0, []), (0, []), (4, [2, 11]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 7]), (0, []), (3, [2, 3, 5]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 3]), (0, []), (0, []),
  (0, []), (2, [2, 5]), (0, []), (3, [2, 3, 7]), (0, []), (0, []), (0, []), (4, [2, 23]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 13]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 29]), (0, []), (1, [2, 3, 5]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 3, 11]), (0, []), (0, []), (0, []), (6, [2, 5, 7]),
  (0, []), (4, [2, 3]), (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 13]),
  (0, []), (0, []), (0, []), (1, [2, 41]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 11]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (7, [2, 3]), (0, []), (0, []), (0, []), (1, [2, 5]), (0, []), (2, [2, 3, 17]),
  (0, []), (0, []), (0, []), (1, [2, 53]), (0, []), (2, [2, 3]), (0, []), (0, []),
  (0, []), (2, [2, 7]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 7]),
  (0, []), (0, []), (0, []), (1, [2, 5, 13]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 17]), (0, []), (1, [2, 3, 23]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 37]), (0, []), (2, [2, 3, 5]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 13]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 3]), (0, []), (0, []), (0, []), (4, [2, 83]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 43]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 89]), (0, []), (1, [2, 3, 5]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (6, [2, 5, 19]),
  (0, []), (5, [2, 3]), (0, []), (0, []), (0, []), (1, [2, 7]), (0, []), (2, [2, 3, 11]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 3, 5, 7]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 37]),
  (0, []), (0, []), (0, []), (1, [2, 113]), (0, []), (2, [2, 3, 19]), (0, []), (0, []),
  (0, []), (2, [2, 29]), (0, []), (0, []), (0, []), (0, []), (0, []), (6, [2, 7, 17]),
  (0, []), (6, [2, 3, 5]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (2, [2, 5]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2]), (0, []), (0, []), (0, []), (0, []), (0, []), (4, [2, 131]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 67]), (0, []), (2, [2, 3, 5]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 23]), (0, []), (0, []),
  (0, []), (3, [2, 5, 7]), (0, []), (3, [2, 3, 47]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 73]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (5, [2, 3, 17]), (0, []), (0, []), (0, []), (10, [2, 5, 31]),
  (0, []), (4, [2, 3, 13]), (0, []), (0, []), (0, []), (1, [2, 79]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (6, [2, 3, 5, 11]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (4, [2, 3, 7]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 173]), (0, []), (1, [2, 3, 29]), (0, []), (0, []),
  (0, []), (3, [2, 11]), (0, []), (0, []), (0, []), (0, []), (0, []), (6, [2, 179]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 61]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 3, 31]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 3, 7]), (0, []), (0, []), (0, []), (4, [2, 191]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 97]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 11]), (0, []), (0, []),
  (0, []), (2, [2, 5]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (6, [2, 3, 17]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 11, 19]), (0, []), (1, [2, 3, 5, 7]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (6, [2, 5, 43]),
  (0, []), (4, [2, 3]), (0, []), (0, []), (0, []), (0, []), (0, []), (5, [2, 3, 73]),
  (0, []), (0, []), (0, []), (1, [2, 13, 17]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 7]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (5, [2, 3, 19]), (0, []), (0, []), (0, []), (1, [2, 5, 23]), (0, []), (4, [2, 3, 7, 11]),
  (0, []), (0, []), (0, []), (1, [2, 233]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (12, [2, 239]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3]),
  (0, []), (0, []), (0, []), (1, [2, 5, 7]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (6, [2, 3, 83]), (0, []), (0, []), (0, []), (4, [2, 251]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 127]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 5, 13]), (0, []), (1, [2, 3, 29]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 3, 5]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 3, 7, 13]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 139]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 281]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 71]), (0, []), (3, [2, 3, 5, 19]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (5, [2, 3]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 293]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 37]), (0, []), (0, []), (0, []), (0, []), (0, []), (6, [2, 13, 23]),
  (0, []), (6, [2, 3, 5]), (0, []), (0, []), (0, []), (0, []), (0, []), (3, [2, 3, 101]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 3, 17]), (0, []), (0, []),
  (0, []), (3, [2, 7, 11]), (0, []), (1, [2, 3, 103]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (3, [2, 3, 5, 7]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 5]), (0, []), (7, [2, 3, 107]), (0, []), (0, []), (0, []), (4, [2, 17, 19]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 163]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 7, 47]), (0, []), (1, [2, 3, 5, 11]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (4, [2, 3, 7]), (0, []), (0, []), (0, []), (1, [2, 13]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (2, [2, 11, 31]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (3, [2, 3, 5, 23]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 5, 7]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 3, 59]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (10, [2, 359]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (4, [2, 3, 11]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 61]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (3, [2, 3, 41]), (0, []), (0, []), (0, []), (4, [2, 7, 53]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (3, [2, 3, 5]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 3, 7]), (0, []), (0, []),
  (0, []), (2, [2, 5, 19]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (6, [2, 3]), (0, []), (0, []), (0, []), (1, [2, 193]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 3, 131]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 199]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 101]), (0, []), (8, [2, 3, 5]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 5, 41]), (0, []), (2, [2, 3, 137]),
  (0, []), (0, []), (0, []), (1, [2, 7, 59]), (0, []), (1, [2, 3, 23]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (10, [2, 419]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 3, 71]), (0, []), (0, []),
  (0, []), (2, [2, 107]), (0, []), (1, [2, 3, 11, 13]), (0, []), (0, []), (0, []), (4, [2, 431]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (1, [2, 3, 73]), (0, []), (0, []),
  (0, []), (2, [2, 5, 11]), (0, []), (1, [2, 3, 7]), (0, []), (0, []), (0, []), (4, [2, 443]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 3, 151]), (0, []), (0, []), (0, []), (6, [2, 5, 7, 13]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (5, [2, 3, 17]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 29]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (5, [2, 3, 13]), (0, []), (0, []), (0, []), (1, [2, 5, 47]), (0, []), (0, []),
  (0, []), (0, []), (0, []), (1, [2, 11, 43]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 7, 17]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 7, 23]),
  (0, []), (0, []), (0, []), (2, [2, 5, 97]), (0, []), (0, []), (0, []), (0, []),
  (0, []), (2, [2, 61]), (0, []), (0, []), (0, []), (0, []), (0, []), (4, [2, 491]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (2, [2, 3, 5, 11]),
  (0, []), (0, []), (0, []), (0, []), (0, []), (10, [2, 3, 83]), (0, []), (0, []),
  (0, [])
]

private def checkFrom : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | p, (k, qs) :: rest =>
    (!isPrimeB p ||
      (decide (0 < k ∧ k * (k + 1) < p ∧ stripAll (p - 1) qs = 1) &&
        qs.all (fun q => decide (q < 1089) && isPrimeB q &&
          decide (powMod 11 (k * (k + 1)) ((p - 1) / q) p ≠ 1)))) &&
      checkFrom (p + 1) rest

private lemma checkFrom_sound : ∀ (i : ℕ) (L : List (ℕ × List ℕ)),
    checkFrom i L = true →
    ∀ p : ℕ, i ≤ p → p < i + L.length → p ≤ 1000 → p.Prime →
      ∃ k : ℕ, k * (k + 1) < p ∧ IsPrimitiveRootMod (k * (k + 1)) p := by
  intro i L
  induction L generalizing i with
  | nil => intro _ p h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨k, qs⟩
    intro h p h1 h2 hp1000 hp
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true] at h
    rcases h with ⟨hnow, hrest⟩
    by_cases hpi : p = i
    · subst hpi
      rcases hnow with hnp | ⟨⟨hk0, hlt, hstrip⟩, hqs⟩
      · have := isPrimeB_complete p hp
        rw [this] at hnp; cases hnp
      · refine ⟨k, hlt, prim_root_of_check p (k * (k + 1)) qs hp hp1000 (by positivity) hlt hstrip ?_⟩
        intro q hq
        obtain ⟨⟨hqlt, hqp⟩, hne⟩ := hqs q hq
        exact ⟨isPrimeB_sound q hqlt hqp, hne⟩
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hrest p (by omega) (by omega) hp1000 hp

private lemma witnesses_ok : checkFrom 8 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 993 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a241492_R1.H1 := by
  intro p hle hp hgt
  have h := checkFrom_sound 8 witnesses witnesses_ok p (by omega)
  rw [witnesses_len] at h
  exact h (by omega) hle hp
