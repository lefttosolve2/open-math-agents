import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H3_R1

/-!
# A gap from the successor budget when 17 and 19 are absent

Credit: @para1lel. Adapted from @ChristFollower873461's prefix-supplier
argument (PR #94050, desk note 377441, via the LTS Wiki).
Source: https://github.com/lefttosolve2/open-math-agents/blob/f4a4ed2c3b6af1fcb8875bf575531749edd27df9/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R2.H1.lean

The fixed primes use four factors of 3 and leave only 5, 11 and 13 as
possible suppliers. The distinguished prime is always beyond the range
searched, so one more factor of 3 stays reserved throughout. The kernel
checks that every branch terminates by depth 14. Only the lower edge of
the forbidden interval is needed, giving a uniform bound in this case.
-/


namespace OMA.GapWithoutNineteen
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_mul_le two_pow_of_no_odd_prime)

def core : Finset ℕ := {5, 7, 11, 13, 23, 137, 547}

abbrev cost (p : ℕ) : ℕ := (p + 1).factorization 3

def parents (p : ℕ) : Finset ℕ := (p + 1).primeFactors.filter (3 < ·)

def supplier (p : ℕ) : ℕ :=
  if h : (parents p).Nonempty then (parents p).min' h else 1

theorem parent_spec (p : ℕ) (hne : supplier p ≠ 1) :
    (supplier p).Prime ∧ 3 < supplier p ∧ supplier p ∣ p + 1 := by
  by_cases h : (parents p).Nonempty
  · simp only [supplier, dif_pos h]
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp (Finset.min'_mem (parents p) h)
    exact ⟨Nat.prime_of_mem_primeFactors hm, hlt, Nat.dvd_of_mem_primeFactors hm⟩
  · simp [supplier, h] at hne

theorem no_supplier (p : ℕ) (h : supplier p = 1) :
    ∀ q, q.Prime → 3 < q → ¬ q ∣ p + 1 := by
  intro q hq hq3 hdiv
  have hmem : q ∈ parents p := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq, hdiv, by omega⟩, hq3⟩
  have hne : (parents p).Nonempty := ⟨q, hmem⟩
  have hlt := (Finset.mem_filter.mp (Finset.min'_mem (parents p) hne)).2
  simp only [supplier, dif_pos hne] at h
  omega

structure Conditions (P : Finset ℕ) (q0 : ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ 3 < p
  fixed : core ⊆ P
  no17 : 17 ∉ P
  no19 : 19 ∉ P
  val3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 7
  valGt3 : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P.erase 547 then 1 else 0
  hq0P : q0 ∈ P
  hq0Mod3 : q0 % 3 = 2
  hq0Mod2 : q0 % 2097152 = 1
  geLower : 2 ^ 256 * 4374 * (∏ p ∈ P, p) ≤ (2 ^ 256 + 1) * 2188 * (∏ p ∈ P, (p + 1))

theorem budget {P q0} (C : Conditions P q0) : ∑ p ∈ P \ core, cost p ≤ 3 := by
  have hle : ∑ p ∈ P, cost p ≤ 7 := C.val3
  have hs := Finset.sum_sdiff (f := cost) C.fixed
  have hc : ∑ p ∈ core, cost p = 4 := by decide +kernel
  omega

theorem q0_cost_pos {P q0} (C : Conditions P q0) : 1 ≤ cost q0 := by
  have hd : 3 ∣ q0 + 1 := ⟨q0 / 3 + 1, by have := C.hq0Mod3; omega⟩
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : q0+1 ≠ 0)).mp (by simpa using hd)

theorem q0_large {P q0} (C : Conditions P q0) : 2097152 < q0 := by
  have hgt := (C.primes q0 C.hq0P).2
  have := C.hq0Mod2
  omega

theorem q0_not_in_core {P q0} (C : Conditions P q0) : q0 ∉ core := by
  have hgt : 3 < q0 := (C.primes q0 C.hq0P).2
  have hbig : 2097153 ≤ q0 := by have := C.hq0Mod2; omega
  intro hm
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

def ab (p : ℕ) : ℚ := ((p : ℚ) + 1) / p
def loss (p : ℕ) : ℚ := 1 / ((p : ℚ) + 1)
def pathWeight (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)
def upper : ℚ := 4374 / 2188
def lower : ℚ := upper * ((2 : ℚ) ^ 256 / ((2 : ℚ) ^ 256 + 1))

structure Divisors (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3 < p
  step : ∀ q, q.Prime → 3 < q → ∀ p ∈ P, q ∣ p + 1 → q ∈ P
  single : ∀ q, q.Prime → 3 < q → ∀ p ∈ P, ∀ r ∈ P, q ∣ p + 1 → q ∣ r + 1 → p = r
  sq : ∀ q, q.Prime → 3 < q → ∀ p ∈ P, ¬ q * q ∣ p + 1
  no547 : ∀ p ∈ P, ¬ 547 ∣ p + 1

theorem divisors {P q0} (C : Conditions P q0) : Divisors P := by
  refine ⟨C.primes, ?_, ?_, ?_, ?_⟩
  · intro q hq hgt p hp hdiv
    have hv : 1 ≤ (p + 1).factorization q :=
      (hq.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hdiv)
    have hsum : (p + 1).factorization q ≤ ∑ x ∈ P, (x + 1).factorization q :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization q) (fun x _ => Nat.zero_le _) hp
    have hcap := C.valGt3 q hgt
    split_ifs at hcap with hm
    · exact Finset.mem_of_mem_erase hm
    · omega
  · intro q hq hgt p hp r hr hdp hdr
    by_contra hne
    have hv1 : 1 ≤ (p + 1).factorization q :=
      (hq.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hdp)
    have hv2 : 1 ≤ (r + 1).factorization q :=
      (hq.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hdr)
    have hsub : ({p, r} : Finset ℕ) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : ∑ x ∈ ({p, r} : Finset ℕ), (x + 1).factorization q ≤
        ∑ x ∈ P, (x + 1).factorization q :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hne] at hsum
    have hcap := C.valGt3 q hgt
    split_ifs at hcap <;> omega
  · intro q hq hgt p hp hsq
    have hv2 : 2 ≤ (p + 1).factorization q :=
      (hq.pow_dvd_iff_le_factorization (by omega)).mp (by simpa [pow_two] using hsq)
    have hsum : (p + 1).factorization q ≤ ∑ x ∈ P, (x + 1).factorization q :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization q) (fun x _ => Nat.zero_le _) hp
    have hcap := C.valGt3 q hgt
    split_ifs at hcap <;> omega
  · intro p hp hdiv
    have hq547 : Nat.Prime 547 := by norm_num
    have hv1 : 1 ≤ (p + 1).factorization 547 :=
      (hq547.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hdiv)
    have hsum : (p + 1).factorization 547 ≤ ∑ x ∈ P, (x + 1).factorization 547 :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization 547) (fun x _ => Nat.zero_le _) hp
    have hcap := C.valGt3 547 (by decide)
    split_ifs at hcap with hm
    · exact absurd rfl (Finset.mem_erase.mp hm).1
    · omega

theorem mass_lower {P q0} (C : Conditions P q0) : lower ≤ ∏ p ∈ P, ab p := by
  have pos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by
    have := (C.primes p hp).2; exact_mod_cast (show 0 < p by omega)
  have hge : (2 : ℚ) ^ 256 * 4374 * (∏ p ∈ P, (p : ℚ)) ≤
      ((2 : ℚ) ^ 256 + 1) * 2188 * (∏ p ∈ P, ((p : ℚ) + 1)) := by
    have h := (Nat.cast_le (α := ℚ)).mpr C.geLower
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_prod] at h
    exact h
  simp only [ab, Finset.prod_div_distrib, lower, upper]
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) pos).mpr
  linarith

theorem mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0 < K → (∀ r ∈ R, K < r ∧ ∃ j : ℕ, r + 1 = 2 ^ j) →
    (∑ r ∈ R, 2 * pathWeight r) ≤ 4 / (K : ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r ∈ R := Finset.min'_mem _ _
      obtain ⟨hkr, j, hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 2 * K < s ∧ ∃ e : ℕ, s + 1 = 2 ^ e := by
        intro s hs
        obtain ⟨hne, hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_, e, he⟩ := prop s hsR
        have hlt : r < s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2 : ℕ) ^ j < 2 ^ e := by omega
        have je : j < e := by
          by_contra! h
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) h)
        have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ e by omega)
        rw [pow_succ, ← hj, ← he] at le
        exact ⟨by omega, e, he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (2 * K) (by omega) rest
      have kr : (K : ℚ) + 1 ≤ r := by exact_mod_cast (show K + 1 ≤ r by omega)
      have kpos : 0 < (K : ℚ) := by exact_mod_cast hk
      have root : 2 * pathWeight r ≤ 2 / (K : ℚ) := by
        unfold pathWeight; rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2; linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      have half : 4 / (2 * (K : ℚ)) = 2 / K := by field_simp; ring
      rw [half] at tail
      refine (add_le_add tail root).trans_eq ?_
      simp only [div_eq_mul_inv]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]; positivity

structure Prefix (P Q : Finset ℕ) (q0 : ℕ) (F : List ℕ) (x b : ℕ) : Prop where
  sub : Q ⊆ P
  init : core ⊆ Q
  free : F.toFinset ⊆ Q
  cut : ∀ p ∈ P \ Q, x < p
  available : ∀ p ∈ P \ Q, ∀ s ∈ Q, s.Prime → 3 < s → s ∣ p + 1 → s ∈ F
  remaining : ∑ p ∈ P \ Q, cost p ≤ b
  qwit : q0 ∈ P \ Q

theorem charged_sum {T F : Finset ℕ} (g : ℕ → ℕ) (v w r : ℕ → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : w 1 = 0)
    (hparent : ∀ p ∈ T, g p ≠ 1 → g p ∈ T ∪ F)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, g p ≠ 1 → g p = g q → p = q)
    (hlocal : ∀ p ∈ T, v p + w p ≤ r p + w (g p)) :
    (∑ p ∈ T, v p) ≤ (∑ p ∈ T, r p) + ∑ s ∈ F, w s := by
  classical
  let S := T.filter (fun p => g p ≠ 1)
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hfilter : ∑ p ∈ T, w (g p) = ∑ p ∈ S, w (g p) := by
    symm; apply Finset.sum_subset hST; intro p hp hn
    have eq : g p = 1 := by by_contra h; exact hn (Finset.mem_filter.mpr ⟨hp, h⟩)
    rw [eq, hw1]
  have hsub : S.image g ⊆ T ∪ F := by
    intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hparent p (hST hp) (Finset.mem_filter.mp hp).2
  have himage : ∑ p ∈ S.image g, w p = ∑ p ∈ S, w (g p) := by
    apply Finset.sum_image; intro p hp q hq eq
    exact hinj p (hST hp) q (hST hq) (Finset.mem_filter.mp hp).2 eq
  have hmass : ∑ p ∈ T, w (g p) ≤ (∑ p ∈ T, w p) + ∑ s ∈ F, w s := by
    rw [hfilter, ← himage]
    calc _ ≤ ∑ p ∈ T ∪ F, w p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
      _ ≤ _ := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun p _ _ => hw p))
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib] at h
  linarith

theorem loss_sum {P Q q0 F x b K} (D : Divisors P) (S : Prefix P Q q0 F x b)
    (hk : 0 < K) (cut : ∀ p ∈ P \ Q, K < p) :
    (∑ p ∈ P \ Q, loss p) ≤ (2 * ((F.length : ℚ) + b) + 4) / K := by
  classical
  let T := P \ Q
  let w (p : ℕ) : ℚ := if p = 1 then 0 else if p ∈ T then pathWeight p else 2 / (K : ℚ)
  let pure (p : ℕ) : Prop := supplier p = 1 ∧ cost p = 0
  let r (p : ℕ) : ℚ := (cost p : ℚ) * (2 / (K : ℚ)) + if pure p then 2 * pathWeight p else 0
  have kpos : 0 < (K : ℚ) := by exact_mod_cast hk
  have ps {p : ℕ} (hp : p ∈ T) := D.prime p (Finset.mem_sdiff.mp hp).1
  have wk (p : ℕ) : 0 ≤ w p := by
    dsimp only [w]; split
    · rfl
    · split
      · rename_i h; have gt : 3 < (p : ℚ) := by exact_mod_cast (ps h).2
        unfold pathWeight; exact one_div_nonneg.mpr (by linarith)
      · positivity
  have inside {p : ℕ} (hp : p ∈ T) : w p = pathWeight p := by
    have g := (ps hp).2; simp [w, hp, show p ≠ 1 by omega]
  have pospath {p : ℕ} (hp : p ∈ T) : 0 ≤ pathWeight p := inside hp ▸ wk p
  have rootpos (p : ℕ) (hp : p ∈ T) : 0 ≤ r p := by
    dsimp only [r]; split <;> have := pospath hp <;> positivity
  have ht (p : ℕ) (hp : p ∈ T) (hne : supplier p ≠ 1) : supplier p ∈ T ∪ F.toFinset := by
    obtain ⟨pr, gt, dv⟩ := parent_spec p hne
    by_cases qin : supplier p ∈ Q
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (S.available p hp _ qin pr gt dv))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨D.step _ pr gt p (Finset.mem_sdiff.mp hp).1 dv, qin⟩)
  have inj (p : ℕ) (hp : p ∈ T) (q : ℕ) (hq : q ∈ T) (hn : supplier p ≠ 1)
      (he : supplier p = supplier q) : p = q := by
    obtain ⟨pr, gt, dv⟩ := parent_spec p hn
    exact D.single _ pr gt p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1 dv
      (he ▸ (parent_spec q (he ▸ hn)).2.2)
  have edge (p : ℕ) (hp : p ∈ T) : loss p + w p ≤ r p + w (supplier p) := by
    have gt : 3 < (p : ℚ) := by exact_mod_cast (ps hp).2
    have pk : (K : ℚ) + 1 ≤ p := by exact_mod_cast (show K + 1 ≤ p from cut p hp)
    have one : loss p ≤ pathWeight p := by
      unfold loss pathWeight; apply one_div_le_one_div_of_le (by linarith) (by linarith)
    have kk : 2 * pathWeight p ≤ 2 / (K : ℚ) := by
      rw [pathWeight, mul_one_div]; apply (div_le_div_iff₀ (by linarith) kpos).2; linarith
    rw [inside hp]
    by_cases hs : supplier p = 1
    · by_cases hz : cost p = 0
      · simp [w, r, pure, hs, hz]; linarith
      · have c1 : 1 ≤ (cost p : ℚ) := by exact_mod_cast (show 1 ≤ cost p by omega)
        have c := le_mul_of_one_le_left (by positivity : 0 ≤ 2 / (K : ℚ)) c1
        simp [w, r, pure, hs, hz]; linarith
    · have non := rootpos p hp
      have bound : 2 * pathWeight p ≤ w (supplier p) := by
        by_cases hT : supplier p ∈ T
        · rw [inside hT]; obtain ⟨pr, hq, dv⟩ := parent_spec p hs
          have two := two_mul_le pr (by omega) (ps hp).1 (by have := (ps hp).2; omega) dv
          have le : 2 * (supplier p : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast two
          have gq : 3 < (supplier p : ℚ) := by exact_mod_cast hq
          rw [pathWeight, pathWeight, mul_one_div]
          apply (div_le_div_iff₀ (by linarith) (by linarith)).2; linarith
        · simpa [w, hs, hT] using kk
      linarith
  have charge := charged_sum (T := T) (F := F.toFinset) supplier loss w r wk (by simp [w]) ht inj edge
  have free (p : ℕ) (hp : p ∈ F.toFinset) : w p ≤ 2 / (K : ℚ) := by
    have ht : p ∉ T := fun h => (Finset.mem_sdiff.mp h).2 (S.free hp)
    by_cases h : p = 1 <;> simp [w, h, ht]
    positivity
  have fsum := Finset.sum_le_sum free
  simp only [Finset.sum_const, nsmul_eq_mul] at fsum
  have card : (F.toFinset.card : ℚ) ≤ F.length := by exact_mod_cast List.toFinset_card_le F
  have fbound := fsum.trans (mul_le_mul_of_nonneg_right card (by positivity))
  let R := T.filter pure
  have hR (p : ℕ) (hp : p ∈ R) : K < p ∧ ∃ j : ℕ, p + 1 = 2 ^ j := by
    obtain ⟨hT, hs, hz⟩ := Finset.mem_filter.mp hp
    refine ⟨cut p hT, two_pow_of_no_odd_prime ?_⟩
    intro q hq hn hd
    by_cases h3 : q = 3
    · subst q
      have hpos : 1 ≤ cost p := (Nat.prime_three.pow_dvd_iff_le_factorization
        (by omega : p+1 ≠ 0)).mp (by simpa using hd)
      omega
    · have := hq.two_le
      exact no_supplier p hs q hq (by omega) hd
  have ms := mersenne_sum R K hk hR
  have rs : ∑ p ∈ T, r p =
      ((∑ p ∈ T, cost p) : ℚ) * (2 / (K : ℚ)) + ∑ p ∈ R, 2 * pathWeight p := by
    simp only [r, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_filter, R]
  have ncost : ((∑ p ∈ T, cost p) : ℚ) ≤ b := by exact_mod_cast S.remaining
  have cbound := mul_le_mul_of_nonneg_right ncost (by positivity : 0 ≤ 2 / (K : ℚ))
  rw [rs] at charge
  change (∑ p ∈ T, loss p) ≤ _
  refine (charge.trans (add_le_add (add_le_add cbound ms) fbound)).trans_eq ?_
  simp only [div_eq_mul_inv]; ring

theorem loss_product (T : Finset ℕ) :
    1 - (∑ p ∈ T, loss p) ≤ ∏ p ∈ T, (1 - loss p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    have lo (p : ℕ) : 0 ≤ loss p := by unfold loss; positivity
    have hi : loss q ≤ 1 := by
      unfold loss; apply (div_le_iff₀ (by positivity)).2; simp
    have sum := Finset.sum_nonneg (s := T) (fun p _ => lo p)
    have bound := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hi)
    nlinarith [mul_nonneg (lo q) sum]

def allowance (F : List ℕ) (b : ℕ) : ℕ := 2 * (F.length + b) + 4

theorem tail_bound {P Q q0 F x b K} (D : Divisors P) (S : Prefix P Q q0 F x b)
    (hk : allowance F b < K) (cut : ∀ p ∈ P \ Q, K < p) :
    (∏ p ∈ P \ Q, ab p) ≤ (K : ℚ) / ((K : ℚ) - (allowance F b : ℚ)) := by
  have kpos : 0 < (K : ℚ) := by exact_mod_cast (show 0 < K by omega)
  have slack : 0 < (K : ℚ) - (allowance F b : ℚ) := by
    exact_mod_cast (sub_pos.mpr (show (allowance F b : ℚ) < K by exact_mod_cast hk))
  have sum : (∑ p ∈ P \ Q, loss p) ≤ (allowance F b : ℚ) / K := by
    simpa [allowance] using loss_sum D S (by omega : 0 < K) cut
  have prodPos : 0 < ∏ p ∈ P \ Q, ab p := Finset.prod_pos fun p hp => by
    have pos : (0 : ℚ) < p := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab; positivity
  have inv : (∏ p ∈ P \ Q, (1 - loss p)) = (∏ p ∈ P \ Q, ab p)⁻¹ := by
    rw [← Finset.prod_inv_distrib]; apply Finset.prod_congr rfl; intro p hp
    have pos : 0 < (p : ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold loss ab; field_simp; ring
  have lo := (sub_le_sub_left sum 1).trans (loss_product (P \ Q))
  rw [inv, ← one_div, le_div_iff₀ prodPos] at lo
  apply (le_div_iff₀ slack).2
  field_simp at lo; linarith

def subsetProducts : List ℕ → List ℕ
  | [] => [1]
  | s :: ss => let rest := subsetProducts ss; rest ++ rest.map (s * ·)

theorem subset_complete (F : List ℕ) (U : Finset ℕ) (h : U ⊆ F.toFinset) :
    (∏ s ∈ U, s) ∈ subsetProducts F := by
  classical
  induction F generalizing U with
  | nil =>
    have : U = ∅ := Finset.subset_empty.mp (by simpa using h)
    simp [this, subsetProducts]
  | cons s ss ih =>
    simp only [subsetProducts, List.mem_append, List.mem_map]
    by_cases hs : s ∈ U
    · right
      have sub : U.erase s ⊆ ss.toFinset := by
        intro r hr; obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr; simpa [hne] using h hr
      exact ⟨_, ih _ sub, by rw [mul_comm, Finset.prod_erase_mul U (fun x => x) hs]⟩
    · left; apply ih; intro r hr
      have hne : r ≠ s := fun he => hs (he ▸ hr); simpa [hne] using h hr

def doubles (cap : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | u, t + 1 => if cap < u then [] else u :: doubles cap (2 * u) t

theorem doubles_complete {cap u e t : ℕ} (he : e < t) (hc : 2 ^ e * u ≤ cap) :
    2 ^ e * u ∈ doubles cap u t := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u ≤ cap := (Nat.le_mul_of_pos_left u (by positivity : 0 < 2 ^ e)).trans hc
    rw [doubles, if_neg (by omega : ¬ cap < u)]
    cases e with
    | zero => simp
    | succ e =>
      apply List.mem_cons_of_mem
      have eq : 2 ^ (e + 1) * u = 2 ^ e * (2 * u) := by rw [pow_succ]; ring
      rw [eq] at hc ⊢; exact ih (by omega) hc

def aboveDoubles (x K u : ℕ) : List ℕ :=
  if K + 1 < u then []
  else
    let j := if x + 1 < u then 0 else ((x + 1) / u).log2 + 1
    doubles (K + 1) (2 ^ j * u) ((K + 1).log2 + 1 - j)

theorem above_complete {x K u e : ℕ} (hu : 0 < u) (hlo : x + 1 < 2 ^ e * u) (hhi : 2 ^ e * u ≤ K + 1) :
    2 ^ e * u ∈ aboveDoubles x K u := by
  let j := if x + 1 < u then 0 else ((x + 1) / u).log2 + 1
  have hj : j ≤ e := by
    dsimp only [j]; split
    · omega
    · rename_i h; have hd : 0 < (x + 1) / u := Nat.div_pos (by omega) hu
      by_contra! bad
      have bound := (Nat.le_log2 hd.ne').mp (show e ≤ ((x + 1) / u).log2 by omega)
      have := (Nat.le_div_iff_mul_le hu).mp bound; omega
  have el : e ≤ (K + 1).log2 := (Nat.le_log2 (by omega)).mpr ((Nat.le_mul_of_pos_right _ hu).trans hhi)
  have heq : 2 ^ (e - j) * (2 ^ j * u) = 2 ^ e * u := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  have block := doubles_complete (by omega : e - j < (K + 1).log2 + 1 - j)
    (heq ▸ hhi : 2 ^ (e - j) * (2 ^ j * u) ≤ K + 1)
  have us : u ≤ K + 1 := (Nat.le_mul_of_pos_left u (by positivity : 0 < 2 ^ e)).trans hhi
  dsimp only [aboveDoubles]
  rw [if_neg (by omega : ¬ K + 1 < u), ← heq]; exact block

def shifts (F : List ℕ) (b x K : ℕ) : List (ℕ × ℕ) :=
  (subsetProducts F).flatMap fun d =>
    (List.range b).flatMap fun v =>
      (aboveDoubles x K (2 * 3 ^ v * d)).map fun y => (y - 1, v)

theorem shift_complete {P Q q0 F x b K p} {C : Conditions P q0} (D : Divisors P)
    (S : Prefix P Q q0 F x b) (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p ≤ r) (lim : p ≤ K) (hne : p ≠ q0) :
    (p, cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime, pgt⟩ := D.prime p pP
  have hq0 := S.qwit
  have hpair : ({p, q0} : Finset ℕ) ⊆ P \ Q := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hsum2 : ∑ r ∈ ({p, q0} : Finset ℕ), cost r ≤ b :=
    (Finset.sum_le_sum_of_subset hpair).trans S.remaining
  rw [Finset.sum_pair hne] at hsum2
  have hq0c := q0_cost_pos C
  have nz : p + 1 ≠ 0 := by omega
  let U := parents p
  have sub : U ⊆ F.toFinset := by
    intro q hq
    obtain ⟨hm, gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have inP := D.step q pr gt p pP dv
    have two := two_mul_le pr (by omega) prime (by omega) dv
    have inQ : q ∈ Q := by
      by_contra hn; have := least q (Finset.mem_sdiff.mpr ⟨inP, hn⟩); omega
    exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)
  have ones (q : ℕ) (hq : q ∈ U) : (p + 1).factorization q = 1 := by
    obtain ⟨hm, gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have ge : 1 ≤ (p + 1).factorization q := (pr.pow_dvd_iff_le_factorization nz).mp (by simpa using dv)
    have lt : ¬ 2 ≤ (p + 1).factorization q := fun hh =>
      D.sq q pr gt p pP (by simpa [pow_two] using (pr.pow_dvd_iff_le_factorization nz).mpr hh)
    omega
  have not2 : 2 ∉ U := by simp [U, parents]
  have not3 : 3 ∉ U := by simp [U, parents]
  have ext : (p + 1).primeFactors ⊆ insert 2 (insert 3 U) := by
    intro q hq; have gt := (Nat.prime_of_mem_primeFactors hq).two_le
    by_cases e2 : q = 2; · simp [e2]
    by_cases e3 : q = 3; · simp [e3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, by omega⟩))
  have big := Finset.prod_subset (f := fun q => q ^ (p + 1).factorization q) ext (by
    intro q _ hq; have z : (p + 1).factorization q = 0 := Finsupp.notMem_support_iff.mp hq; simp [z])
  have fac := (Nat.prod_primeFactors_pow_factorization nz).trans big
  rw [Finset.prod_insert (by simp [not2]), Finset.prod_insert not3] at fac
  have expo : (∏ q ∈ U, q ^ (p + 1).factorization q) = ∏ q ∈ U, q :=
    Finset.prod_congr rfl fun q hq => by rw [ones q hq, pow_one]
  rw [expo] at fac
  have even : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := prime.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
  have epos : 1 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (by simpa using even)
  obtain ⟨e, ee⟩ : ∃ e, (p + 1).factorization 2 = e + 1 := ⟨(p + 1).factorization 2 - 1, by omega⟩
  rw [ee, pow_succ] at fac
  let u := 2 * 3 ^ (cost p) * (∏ q ∈ U, q)
  have eq : 2 ^ e * u = p + 1 := by dsimp [u]; rw [fac]; ring
  have nonzero : u ≠ 0 := by intro z; rw [z, mul_zero] at eq; omega
  have low := S.cut p hp
  apply List.mem_flatMap.mpr
  refine ⟨_, subset_complete F U sub, List.mem_flatMap.mpr ⟨cost p, List.mem_range.mpr (by omega), ?_⟩⟩
  exact List.mem_map.mpr ⟨_, above_complete (by omega : 0 < u) (by omega : x + 1 < 2 ^ e * u)
    (by omega : 2 ^ e * u ≤ K + 1), by change (2 ^ e * u - 1, cost p) = (p, cost p); simp [eq]⟩

structure State where
  cut : ℕ
  free : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ

def advance (s : State) (z : ℕ × ℕ) : State :=
  ⟨z.1, (s.free.filter (fun i => !(decide (i ∣ z.1 + 1)))) ++ [z.1],
    s.budget - z.2, s.num * (z.1 + 1), s.den * z.1⟩

structure Fits {P q0} (_C : Conditions P q0) (Q : Finset ℕ) (s : State) : Prop where
  pref : Prefix P Q q0 s.free s.cut s.budget
  positive : 0 < s.den
  ratio : (∏ q ∈ Q, ab q) = (s.num : ℚ) / s.den

theorem can_advance {P q0 Q s p} {C : Conditions P q0} (D : Divisors P) (H : Fits C Q s)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p ≤ r) (hne : p ≠ q0) :
    Fits C (insert p Q) (advance s (p, cost p)) := by
  obtain ⟨pP, pQ⟩ := Finset.mem_sdiff.mp hp
  have pg := (D.prime p pP).2
  have old {r : ℕ} (hr : r ∈ P \ insert p Q) : r ∈ P \ Q ∧ r ≠ p := by
    rw [Finset.sdiff_insert] at hr
    exact ⟨(Finset.mem_erase.mp hr).2, (Finset.mem_erase.mp hr).1⟩
  constructor
  · constructor
    · exact Finset.insert_subset pP H.pref.sub
    · exact H.pref.init.trans (Finset.subset_insert _ _)
    · intro q hq
      simp only [advance, List.mem_toFinset, List.mem_append, List.mem_filter, List.mem_singleton] at hq
      rcases hq with h | eq
      · exact Finset.mem_insert_of_mem (H.pref.free (List.mem_toFinset.mpr h.1))
      · exact eq ▸ Finset.mem_insert_self _ _
    · intro q hq
      exact lt_of_le_of_ne (least q (old hq).1) (old hq).2.symm
    · intro r hr q hq pr gt dv
      simp only [advance, List.mem_append, List.mem_filter, List.mem_singleton]
      rcases Finset.mem_insert.mp hq with eq | qin
      · exact Or.inr eq
      · left
        refine ⟨H.pref.available r (old hr).1 q qin pr gt dv, ?_⟩
        have no : ¬ q ∣ p + 1 := fun hd => (old hr).2
          (D.single q pr gt r (Finset.mem_sdiff.mp (old hr).1).1 p pP dv hd)
        simp [no]
    · change ∑ r ∈ P \ insert p Q, cost r ≤ s.budget - cost p
      rw [Finset.sdiff_insert]
      have eq := Finset.sum_erase_add (P \ Q) cost hp
      have := H.pref.remaining; omega
    · rw [Finset.sdiff_insert]; exact Finset.mem_erase.mpr ⟨hne.symm, H.pref.qwit⟩
  · exact Nat.mul_pos H.positive (by omega)
  · rw [Finset.prod_insert pQ, H.ratio]
    change ab p * ((s.num : ℚ) / s.den) = ((s.num * (p + 1) : ℕ) : ℚ) / ((s.den * p : ℕ) : ℚ)
    push_cast
    have pp : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have den : 0 < (s.den : ℚ) := by exact_mod_cast H.positive
    unfold ab; field_simp

def lowNum : ℕ := 4374 * 2 ^ 256
def lowDen : ℕ := 2188 * (2 ^ 256 + 1)
def threshold (s : State) : ℕ := min 2097152 (max s.cut
  (allowance s.free s.budget * lowNum * s.den / (lowNum * s.den - lowDen * s.num) + 1))
def adequate (s : State) (k : ℕ) : Bool := decide
  (allowance s.free s.budget < k ∧ s.num * lowDen * k < lowNum * s.den * (k - allowance s.free s.budget))

theorem least_below {P q0 Q s k} {C : Conditions P q0} (D : Divisors P)
    (H : Fits C Q s) (valid : adequate s k = true) :
    ∃ p ∈ P \ Q, (∀ r ∈ P \ Q, p ≤ r) ∧ p ≤ k := by
  have facts := of_decide_eq_true valid
  change allowance s.free s.budget < k ∧
    s.num * lowDen * k < lowNum * s.den * (k - allowance s.free s.budget) at facts
  obtain ⟨hk, num⟩ := facts
  have existsSmall : ∃ p ∈ P \ Q, p ≤ k := by
    by_contra! no
    have bd := tail_bound D H.pref hk no
    have eq := Finset.prod_sdiff (f := ab) H.pref.sub
    rw [H.ratio] at eq
    have pos : 0 < (s.den : ℚ) := by exact_mod_cast H.positive
    have ck : (allowance s.free s.budget : ℚ) < k := by exact_mod_cast hk
    have cross : (s.num : ℚ) * lowDen * k < (lowNum : ℚ) * s.den * ((k : ℚ) - allowance s.free s.budget) := by
      rw [← Nat.cast_sub hk.le]; exact_mod_cast num
    have marker : lower = (lowNum : ℚ) / lowDen := by norm_num [lower, upper, lowNum, lowDen]
    have rat : (k : ℚ) / ((k : ℚ) - allowance s.free s.budget) * ((s.num : ℚ) / s.den) < lower := by
      rw [marker, div_mul_div_comm]
      apply (div_lt_div_iff₀ (mul_pos (sub_pos.mpr ck) pos) (by norm_num [lowDen])).2
      linarith
    have h := (mul_le_mul_of_nonneg_right bd (by positivity : 0 ≤ (s.num : ℚ) / s.den)).trans_lt rat
    rw [eq] at h
    exact (not_lt_of_ge (mass_lower C)) h
  obtain ⟨p, hp, lim⟩ := existsSmall
  let q := (P \ Q).min' ⟨p, hp⟩
  exact ⟨q, Finset.min'_mem _ _, fun r hr => Finset.min'_le _ r hr, (Finset.min'_le _ p hp).trans lim⟩

-- The verified thresholds determine all possible small successors. Filtering
-- by the original hypotheses removes the two forbidden primes and repetitions.
private def keep (p : ℕ) : Bool :=
  decide (p ≠ 17 ∧ p ≠ 19 ∧ p ∉ core) &&
    !([3,5,7,11,13,17,19,23,29,31,37].any (fun r => decide (1 < r ∧ r < p ∧ r ∣ p)))

private theorem keep_prime {p : ℕ} (hp : p.Prime) (h₁ : p ≠ 17) (h₂ : p ≠ 19)
    (h₃ : p ∉ core) : keep p = true := by
  have no (r : ℕ) : decide (1 < r ∧ r < p ∧ r ∣ p) = false := by
    apply decide_eq_false
    rintro ⟨h,lt,dv⟩
    rcases (Nat.dvd_prime hp).mp dv with h | h <;> omega
  simp [keep,h₁,h₂,h₃,no]

private def branches (s : State) : List State :=
  ((shifts s.free s.budget s.cut (threshold s)).filter (fun z => keep z.1)).map (advance s)

private def walk : ℕ → State → Bool
  | 0, _ => false
  | d + 1, s => adequate s (threshold s) && (branches s).all (walk d)

private theorem walk_sound {P q0} (C : Conditions P q0) (d : ℕ) (s : State)
    (h : walk d s = true) (Q : Finset ℕ) (fit : Fits C Q s) : False := by
  induction d generalizing s Q with
  | zero => simp [walk] at h
  | succ d ih =>
    rw [walk, Bool.and_eq_true_iff, List.all_eq_true] at h
    have D := divisors C
    obtain ⟨p,hp,least,lim⟩ := least_below D fit h.1
    have hne : p ≠ q0 := ne_of_lt (lt_of_le_of_lt (lim.trans (min_le_left _ _)) (q0_large C))
    refine ih (advance s (p,cost p)) (h.2 _ ?_) (insert p Q) (can_advance D fit hp least hne)
    obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
    apply List.mem_map.mpr
    refine ⟨(p,cost p), List.mem_filter.mpr ⟨shift_complete (C := C) D fit.pref hp least lim hne, ?_⟩,rfl⟩
    exact keep_prime (D.prime p pP).1 (fun e => C.no17 (e ▸ pP)) (fun e => C.no19 (e ▸ pP))
      (fun hcore => pQ (fit.pref.init hcore))

def initial : State := ⟨3, [5, 11, 13], 3, 14635966464, 8626602985⟩

theorem start {P q0} (C : Conditions P q0) : Fits C core initial := by
  let D := divisors C
  constructor
  · constructor
    · exact C.fixed
    · exact Finset.Subset.rfl
    · decide
    · intro p hp; exact (D.prime p (Finset.mem_sdiff.mp hp).1).2
    · intro p hp q hq pr gt dv
      obtain ⟨pP, pc⟩ := Finset.mem_sdiff.mp hp
      have fixed (s t : ℕ) (hs : s.Prime) (hg : 3 < s) (ht : t ∈ core) (hd : s ∣ t + 1) (h : s ∣ p + 1) : False :=
        pc ((D.single s hs hg p pP t (C.fixed ht) h hd) ▸ ht)
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim (D.no547 p pP dv)
    · exact budget C
    · exact Finset.mem_sdiff.mpr ⟨C.hq0P, q0_not_in_core C⟩
  · decide
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem checked : walk 14 initial = true := by decide +kernel

private lemma factorization_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  have hne : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hcongr : ∑ p ∈ S, p.factorization r = ∑ p ∈ S, if r = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hS p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r <;> simp [h, Ne.symm]
  rw [hcongr, Finset.sum_ite_eq S r (fun _ => (1 : ℕ))]

end OMA.GapWithoutNineteen

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H3_R1.H1 := by
  intro P hP hbase hdvd hq h11 h13 h17 h19 _
  by_contra! hge
  obtain ⟨a, ha⟩ := hdvd
  obtain ⟨q0, hq0P, _, hq0Mod3, hq0Mod2, _⟩ := hq
  have hlhs_ne : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hpe_ne : (∏ p ∈ P.erase 547, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP p (Finset.mem_of_mem_erase hp)).1.ne_zero
  have hrhs_ne : 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (by decide)) hpe_ne
  have hle := (Nat.factorization_le_iff_dvd hlhs_ne hrhs_ne).mpr ha
  have h3not : 3 ∉ P.erase 547 := fun h => by have := (hP 3 (Finset.mem_of_mem_erase h)).2; omega
  have hval3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 7 := by
    have h3 := hle 3
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (mul_ne_zero (by positivity) (by decide)) hpe_ne,
      Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      OMA.GapWithoutNineteen.factorization_prod_primes
        (fun p hp => (hP p (Finset.mem_of_mem_erase hp)).1) 3] at h3
    simp [h3not] at h3; exact h3
  have hvalGt3 : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P.erase 547 then 1 else 0 := by
    intro r hr; have hrr := hle r
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (mul_ne_zero (by positivity) (by decide)) hpe_ne,
      Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      OMA.GapWithoutNineteen.factorization_prod_primes
        (fun p hp => (hP p (Finset.mem_of_mem_erase hp)).1) r] at hrr
    simpa [show r ≠ 2 by omega, show r ≠ 3 by omega] using hrr
  have hcore : OMA.GapWithoutNineteen.core ⊆ P := by
    intro p hp
    simp only [OMA.GapWithoutNineteen.core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | exact hbase (by decide)
  let C : OMA.GapWithoutNineteen.Conditions P q0 :=
    ⟨hP, hcore, h17, h19, hval3, hvalGt3, hq0P, hq0Mod3, hq0Mod2, hge⟩
  exact OMA.GapWithoutNineteen.walk_sound C 14 _ OMA.GapWithoutNineteen.checked _ (OMA.GapWithoutNineteen.start C)

