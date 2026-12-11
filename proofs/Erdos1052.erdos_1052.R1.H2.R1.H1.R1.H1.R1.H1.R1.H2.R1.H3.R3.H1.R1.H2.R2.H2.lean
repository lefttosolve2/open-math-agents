import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R2.H2

Certified prefix-supplier search closing the subcase `11 ∈ P`, `13 ∉ P`, `19 ∈ P` for the
seven-unit Fermat-seed support gap (`{5, 7, 23, 137, 547} ⊆ P` with a prime `q₀ ∈ P`
satisfying `q₀ < 2 ^ 258`, `q₀ % 3 = 2`, and `q₀ % 2097152 = 1`), adapted from the
`SeparateSuppliers` prefix-loss framework.
-/

namespace OMA.FermatGapH2
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_mul_le two_pow_of_no_odd_prime)

def core : Finset ℕ := {5, 7, 11, 19, 23, 137, 547}

def cost (p : ℕ) : ℕ :=
  if 243 ∣ p + 1 then 5 else if 81 ∣ p + 1 then 4 else if 27 ∣ p + 1 then 3
  else if 9 ∣ p + 1 then 2 else if 3 ∣ p + 1 then 1 else 0

def isFermatCand (p : ℕ) : Bool := decide (p % 3 = 2 ∧ p % 2097152 = 1)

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
  no13 : 13 ∉ P
  val3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 7
  valGt3 : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P.erase 547 then 1 else 0
  hq0P : q0 ∈ P
  hq0Lt : q0 < 2 ^ 258
  hq0Mod3 : q0 % 3 = 2
  hq0Mod2 : q0 % 2097152 = 1
  ltUpper : 2188 * (∏ p ∈ P, (p + 1)) < 4374 * (∏ p ∈ P, p)
  geLower : 2 ^ 256 * 4374 * (∏ p ∈ P, p) ≤ (2 ^ 256 + 1) * 2188 * (∏ p ∈ P, (p + 1))

theorem cost_le_val3 (p : ℕ) : cost p ≤ (p + 1).factorization 3 := by
  have divcost : 3 ^ (cost p) ∣ p + 1 := by
    unfold cost
    split_ifs <;> first | assumption | simpa using ‹_› | decide
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp divcost

theorem budget {P q0} (C : Conditions P q0) : ∑ p ∈ P \ core, cost p ≤ 3 := by
  have hle : ∑ p ∈ P, cost p ≤ 7 :=
    (Finset.sum_le_sum fun p _ => cost_le_val3 p).trans C.val3
  have hs := Finset.sum_sdiff (f := cost) C.fixed
  have hc : ∑ p ∈ core, cost p = 4 := by decide
  omega

theorem q0_cost_pos {P q0} (C : Conditions P q0) : 1 ≤ cost q0 := by
  have h3 : 3 ∣ q0 + 1 := ⟨q0 / 3 + 1, by have := C.hq0Mod3; omega⟩
  unfold cost
  split_ifs <;> omega

theorem q0_isFermatCand {P q0} (C : Conditions P q0) : isFermatCand q0 = true :=
  decide_eq_true ⟨C.hq0Mod3, C.hq0Mod2⟩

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

theorem mass_interval {P q0} (C : Conditions P q0) :
    lower ≤ ∏ p ∈ P, ab p ∧ (∏ p ∈ P, ab p) < upper := by
  have pos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by
    have := (C.primes p hp).2; exact_mod_cast (show 0 < p by omega)
  have hlt : 2188 * (∏ p ∈ P, ((p : ℚ) + 1)) < 4374 * (∏ p ∈ P, (p : ℚ)) := by
    have h := (Nat.cast_lt (α := ℚ)).mpr C.ltUpper
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_prod] at h
    exact h
  have hge : (2 : ℚ) ^ 256 * 4374 * (∏ p ∈ P, (p : ℚ)) ≤
      ((2 : ℚ) ^ 256 + 1) * 2188 * (∏ p ∈ P, ((p : ℚ) + 1)) := by
    have h := (Nat.cast_le (α := ℚ)).mpr C.geLower
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_prod] at h
    exact h
  simp only [ab, Finset.prod_div_distrib, lower, upper]
  constructor
  · rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (by positivity) pos).mpr
    linarith
  · apply (div_lt_div_iff₀ pos (by norm_num)).mpr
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

structure Prefix (P Q : Finset ℕ) (q0 : ℕ) (F : List ℕ) (x b : ℕ) (qseen : Bool) : Prop where
  sub : Q ⊆ P
  init : core ⊆ Q
  free : F.toFinset ⊆ Q
  cut : ∀ p ∈ P \ Q, x < p
  available : ∀ p ∈ P \ Q, ∀ s ∈ Q, s.Prime → 3 < s → s ∣ p + 1 → s ∈ F
  remaining : ∑ p ∈ P \ Q, cost p ≤ b
  four : b ≤ 4
  qwit : qseen = true ∨ q0 ∈ P \ Q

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

theorem loss_sum {P Q q0 F x b qseen K} (D : Divisors P) (S : Prefix P Q q0 F x b qseen)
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
    by_cases h : p = 1 <;> simp [w, h, ht] <;> positivity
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
      unfold cost at hz; split_ifs at hz <;> omega
    · have := hq.two_le
      exact no_supplier p hs q hq (by omega) hd
  have ms := mersenne_sum R K hk hR
  have rs : ∑ p ∈ T, r p =
      ((∑ p ∈ T, cost p) : ℚ) * (2 / (K : ℚ)) + ∑ p ∈ R, 2 * pathWeight p := by
    simp only [r, Finset.sum_add_distrib, ← Finset.sum_mul, Nat.cast_sum, Finset.sum_filter, R]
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

theorem tail_bound {P Q q0 F x b qseen K} (D : Divisors P) (S : Prefix P Q q0 F x b qseen)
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

def shifts (F : List ℕ) (b x K : ℕ) (qseen : Bool) : List (ℕ × ℕ) :=
  (subsetProducts F).flatMap fun d =>
    (List.range (b + 1)).flatMap fun v =>
      ((aboveDoubles x K (2 * 3 ^ v * d)).map fun y => (y - 1, v)).filter fun z =>
        qseen || isFermatCand z.1 || decide (z.2 + 1 ≤ b)

theorem exact_three {p : ℕ} (h : cost p ≤ 4) :
    (p + 1).factorization 3 = cost p := by
  have nz : p + 1 ≠ 0 := by omega
  have no243 : ¬ 243 ∣ p + 1 := by intro hd; simp [cost, hd] at h
  have not5 : ¬ 5 ≤ (p + 1).factorization 3 := fun hh =>
    no243 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
  by_cases h81 : 81 ∣ p + 1
  · have ge : 4 ≤ (p + 1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp h81
    simp [cost, no243, h81]; omega
  · have not4 : ¬ 4 ≤ (p + 1).factorization 3 := fun hh =>
      h81 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
    by_cases h27 : 27 ∣ p + 1
    · have ge : 3 ≤ (p + 1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp h27
      simp [cost, no243, h81, h27]; omega
    · have not3 : ¬ 3 ≤ (p + 1).factorization 3 := fun hh =>
        h27 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
      by_cases h9 : 9 ∣ p + 1
      · have ge : 2 ≤ (p + 1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp h9
        simp [cost, no243, h81, h27, h9]; omega
      · have not2 : ¬ 2 ≤ (p + 1).factorization 3 := fun hh =>
          h9 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
        by_cases h3 : 3 ∣ p + 1
        · have ge : 1 ≤ (p + 1).factorization 3 :=
            (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp (by simpa using h3)
          simp [cost, no243, h81, h27, h9, h3]; omega
        · simp [cost, no243, h81, h27, h9, h3, Nat.factorization_eq_zero_of_not_dvd h3]

theorem shift_complete {P Q q0 F x b qseen K p} {C : Conditions P q0} (D : Divisors P)
    (S : Prefix P Q q0 F x b qseen) (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p ≤ r) (lim : p ≤ K) :
    (p, cost p) ∈ shifts F b x K qseen := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime, pgt⟩ := D.prime p pP
  have hcost : cost p ≤ b := (Finset.single_le_sum (f := cost)
    (fun i _ => Nat.zero_le (cost i)) hp).trans S.remaining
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
  rw [expo, exact_three (hcost.trans S.four)] at fac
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
  have hguard : (qseen || isFermatCand p || decide (cost p + 1 ≤ b)) = true := by
    cases hqs : qseen
    · cases hfc : isFermatCand p
      · simp only [Bool.false_or]
        have hq0 : q0 ∈ P \ Q := S.qwit.resolve_left (by simp [hqs])
        have hne : p ≠ q0 := by
          rintro rfl; rw [q0_isFermatCand C] at hfc; exact Bool.noConfusion hfc
        have hpair : ({p, q0} : Finset ℕ) ⊆ P \ Q := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> assumption
        have hsum2 : ∑ r ∈ ({p, q0} : Finset ℕ), cost r ≤ b :=
          (Finset.sum_le_sum_of_subset hpair).trans S.remaining
        rw [Finset.sum_pair hne] at hsum2
        have hq0c := q0_cost_pos C
        exact decide_eq_true (by omega)
      · simp
    · simp
  apply List.mem_flatMap.mpr
  refine ⟨_, subset_complete F U sub, List.mem_flatMap.mpr ⟨cost p, List.mem_range.mpr (by omega), ?_⟩⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨_, above_complete (by omega : 0 < u) (by omega : x + 1 < 2 ^ e * u)
    (by omega : 2 ^ e * u ≤ K + 1), by change (2 ^ e * u - 1, cost p) = (p, cost p); simp [eq]⟩, hguard⟩

structure State where
  cut : ℕ
  free : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
  qseen : Bool
  deriving DecidableEq

def advance (s : State) (z : ℕ × ℕ) : State :=
  ⟨z.1, (s.free.filter (fun i => !(decide (i ∣ z.1 + 1)))) ++ [z.1],
    s.budget - z.2, s.num * (z.1 + 1), s.den * z.1, s.qseen || isFermatCand z.1⟩

structure Fits {P q0} (_C : Conditions P q0) (Q : Finset ℕ) (s : State) : Prop where
  pref : Prefix P Q q0 s.free s.cut s.budget s.qseen
  posNum : 0 < s.num
  positive : 0 < s.den
  ratio : (∏ q ∈ Q, ab q) = (s.num : ℚ) / s.den

theorem can_advance {P q0 Q s p} {C : Conditions P q0} (D : Divisors P) (H : Fits C Q s)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p ≤ r) :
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
    · exact (Nat.sub_le _ _).trans H.pref.four
    · change (s.qseen || isFermatCand p) = true ∨ q0 ∈ P \ insert p Q
      rcases H.pref.qwit with hqs | hq0
      · left; simp [hqs]
      · by_cases heq : q0 = p
        · left; subst heq; simp [q0_isFermatCand C]
        · right; rw [Finset.sdiff_insert]; exact Finset.mem_erase.mpr ⟨heq, hq0⟩
  · exact Nat.mul_pos H.posNum (by omega)
  · exact Nat.mul_pos H.positive (by omega)
  · rw [Finset.prod_insert pQ, H.ratio]
    change ab p * ((s.num : ℚ) / s.den) = ((s.num * (p + 1) : ℕ) : ℚ) / ((s.den * p : ℕ) : ℚ)
    push_cast
    have pp : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have den : 0 < (s.den : ℚ) := by exact_mod_cast H.positive
    unfold ab; field_simp

def lowNum : ℕ := 4374 * 2 ^ 256
def lowDen : ℕ := 2188 * (2 ^ 256 + 1)
def above (s : State) : Bool :=
  decide (4374 * s.den ≤ 2188 * s.num) ||
    (!s.qseen && decide (4374 * s.den * 2 ^ 258 ≤ 2188 * s.num * (2 ^ 258 + 1)))
def threshold (s : State) : ℕ := max s.cut
  (allowance s.free s.budget * lowNum * s.den / (lowNum * s.den - lowDen * s.num) + 1)
def adequate (s : State) (k : ℕ) : Bool := decide
  (allowance s.free s.budget < k ∧ s.num * lowDen * k < lowNum * s.den * (k - allowance s.free s.budget))

theorem impossible_above {P q0 Q s} {C : Conditions P q0} (D : Divisors P)
    (H : Fits C Q s) (high : above s = true) : False := by
  have den : 0 < (s.den : ℚ) := by exact_mod_cast H.positive
  have numPos : 0 < (s.num : ℚ) := by exact_mod_cast H.posNum
  have mass := (mass_interval C).2
  have h1le : ∀ p ∈ P, (1 : ℚ) ≤ ab p := fun p hp => by
    have pos : (0 : ℚ) < p := by exact_mod_cast (D.prime p hp).1.pos
    unfold ab; apply (le_div_iff₀ pos).2; linarith
  unfold above at high
  rcases Bool.or_eq_true_iff.mp high with h1 | h2
  · have test : 4374 * s.den ≤ 2188 * s.num := of_decide_eq_true h1
    have qt : upper ≤ (s.num : ℚ) / s.den := by
      unfold upper; apply (div_le_div_iff₀ (by norm_num) den).2
      exact_mod_cast (by linarith : 4374 * s.den ≤ s.num * 2188)
    have hq := Finset.prod_le_prod_of_subset_of_one_le (f := ab) H.pref.sub
      (fun p _ => by unfold ab; positivity) (fun p hp _ => h1le p hp)
    rw [H.ratio] at hq
    exact (not_lt_of_ge (qt.trans hq)) mass
  · obtain ⟨hqs, hd⟩ := Bool.and_eq_true_iff.mp h2
    have hqsf : s.qseen = false := by simpa using hqs
    have test : 4374 * s.den * 2 ^ 258 ≤ 2188 * s.num * (2 ^ 258 + 1) := of_decide_eq_true hd
    have hq0 : q0 ∈ P \ Q := H.pref.qwit.resolve_left (by simp [hqsf])
    obtain ⟨hq0P, hq0Q⟩ := Finset.mem_sdiff.mp hq0
    have hsub : insert q0 Q ⊆ P := Finset.insert_subset hq0P H.pref.sub
    have hq := Finset.prod_le_prod_of_subset_of_one_le (f := ab) hsub
      (fun p _ => by unfold ab; positivity) (fun p hp _ => h1le p hp)
    rw [Finset.prod_insert hq0Q, H.ratio] at hq
    have hq0pos : (0 : ℚ) < q0 := by exact_mod_cast (D.prime q0 hq0P).1.pos
    have hq0lt : (q0 : ℚ) < 2 ^ 258 := by exact_mod_cast C.hq0Lt
    have hab_gt : ((2 : ℚ) ^ 258 + 1) / 2 ^ 258 < ab q0 := by
      unfold ab; rw [div_lt_div_iff₀ (by positivity) hq0pos]; linarith
    have hrat_pos : 0 < (s.num : ℚ) / s.den := div_pos numPos den
    have hstep1 : (((2 : ℚ) ^ 258 + 1) / 2 ^ 258) * ((s.num : ℚ) / s.den) <
        ab q0 * ((s.num : ℚ) / s.den) := mul_lt_mul_of_pos_right hab_gt hrat_pos
    have hstep0 : upper ≤ (((2 : ℚ) ^ 258 + 1) / 2 ^ 258) * ((s.num : ℚ) / s.den) := by
      unfold upper; rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
      have tq : (4374 : ℚ) * s.den * 2 ^ 258 ≤ 2188 * s.num * (2 ^ 258 + 1) := by
        exact_mod_cast test
      linarith
    exact (not_lt_of_ge (hstep0.trans (hstep1.le.trans hq))) mass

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
    exact (not_lt_of_ge (mass_interval C).1) h
  obtain ⟨p, hp, lim⟩ := existsSmall
  let q := (P \ Q).min' ⟨p, hp⟩
  exact ⟨q, Finset.min'_mem _ _, fun r hr => Finset.min'_le _ r hr, (Finset.min'_le _ p hp).trans lim⟩

def properFactor (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ d ∣ q)

def smallFactors : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]

def keep (factor : ℕ → ℕ) (s : State) (q : ℕ) : Bool :=
  decide (s.cut < q ∧ q ≠ 13 ∧ q ∉ core) && !(smallFactors.any (properFactor q)) &&
    !(properFactor q (factor q))

theorem keep_prime {P q0 Q s p} {C : Conditions P q0} (D : Divisors P) (H : Fits C Q s)
    (hp : p ∈ P \ Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP, pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d = false := by
    apply decide_eq_false; rintro ⟨gt, lt, dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq | eq <;> omega
  have pc : p ∉ core := fun hh => pQ (H.pref.init hh)
  have h : s.cut < p ∧ p ≠ 13 ∧ p ∉ core :=
    ⟨H.pref.cut p hp, fun eq => C.no13 (eq ▸ pP), pc⟩
  simp [keep, h, no]

def branches (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  ((shifts s.free s.budget s.cut k s.qseen).filter (fun z =>
    decide (z.2 = cost z.1) && keep factor s z.1)).map (advance s)

def impossible (s : State) : Prop :=
  ∀ {P q0}, ∀ C : Conditions P q0, ∀ Q, ¬ Fits C Q s

theorem branch_sound {s : State} {k : ℕ} (factor : ℕ → ℕ) (valid : adequate s k = true)
    (next : ∀ t ∈ branches factor s k, impossible t) : impossible s := by
  intro P q0 C Q fit
  obtain ⟨p, hp, least, lim⟩ := least_below (divisors C) fit valid
  apply next (advance s (p, cost p)) _ C (insert p Q) (can_advance (divisors C) fit hp least)
  apply List.mem_map.mpr
  refine ⟨(p, cost p), List.mem_filter.mpr ⟨shift_complete (C := C) (divisors C) fit.pref hp least lim, ?_⟩, rfl⟩
  simp [keep_prime (divisors C) fit hp factor]

def walk (factor : ℕ → ℕ) (stop : State → Bool) : ℕ → State → Bool
  | 0, s => stop s || above s
  | d + 1, s => stop s || above s ||
    (let k := threshold s; adequate s k && (branches factor s k).all (walk factor stop d))

theorem walk_sound (factor : ℕ → ℕ) (stop : State → Bool)
    (saved : ∀ s, stop s = true → impossible s) (d : ℕ) (s : State) :
    walk factor stop d s = true → impossible s := by
  induction d generalizing s with
  | zero =>
    intro h; rcases Bool.or_eq_true_iff.mp h with hs | ha
    · exact saved s hs
    · intro P q0 C Q fit; exact impossible_above (divisors C) fit ha
  | succ d ih =>
    intro h; rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with hs | ha
      · exact saved s hs
      · intro P q0 C Q fit; exact impossible_above (divisors C) fit ha
    · obtain ⟨valid, cont⟩ := Bool.and_eq_true_iff.mp h
      exact branch_sound factor valid (fun t ht => ih t (List.all_eq_true.mp cont t ht))

def initial : State := ⟨3, [7, 11, 19], 3, 20908523520, 12608112055, false⟩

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
      · exact False.elim (fixed 5 19 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · decide
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim (D.no547 p pP dv)
    · exact budget C
    · decide
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨C.hq0P, q0_not_in_core C⟩)
  · decide
  · decide
  · decide +kernel

def witness (n : ℕ) : ℕ := (if n < 11001637117 then (if n < 342091201 then (if n < 31981561 then (if n < 8863741 then (if n < 2096767 then (if n < 744241 then (if n < 401767 then (if n < 167527 then 233 else (if n < 296671 then 233 else 241)) else (if n < 613351 then (if n < 495553 then 383 else 277) else (if n < 613693 then 577 else 307))) else (if n < 1186687 then (if n < 998911 then 751 else (if n < 1056031 then 967 else 739)) else (if n < 1340137 then (if n < 1195903 then 523 else 331) else (if n < 1998847 then 571 else 991)))) else (if n < 4165087 then (if n < 2799541 then (if n < 2278621 then 233 else (if n < 2459647 then 349 else 389)) else (if n < 3958081 then (if n < 2948767 then 1597 else 1571) else (if n < 3997687 then 1249 else 317))) else (if n < 6960721 then (if n < 4388863 then 1487 else (if n < 6950017 then 223 else 757)) else (if n < 7735423 then (if n < 7246111 then 2579 else 1453) else (if n < 7991293 then 787 else 2647))))) else (if n < 15470401 then (if n < 11198167 then (if n < 9742423 then (if n < 8878501 then 881 else (if n < 8880127 then 1553 else 241)) else (if n < 10721791 then (if n < 9813631 then 929 else 719) else (if n < 10743463 then 419 else 509))) else (if n < 12753847 then (if n < 11795071 then 293 else (if n < 12254533 then 3331 else 2719)) else (if n < 14500351 then (if n < 13585591 then 409 else 1997) else (if n < 15349981 then 313 else 1201)))) else (if n < 19634701 then (if n < 16775071 then (if n < 15879397 then 379 else (if n < 15990661 then 929 else 223)) else (if n < 17727103 then (if n < 16775167 then 1447 else 1531) else (if n < 17727487 then 937 else 457))) else (if n < 23635033 then (if n < 20062297 then (if n < 19638271 then 1709 else 607) else (if n < 22443703 then 3659 else 3463)) else (if n < 25507687 then (if n < 23635207 then 2411 else 1259) else (if n < 27639511 then 941 else 1559)))))) else (if n < 102829057 then (if n < 63930367 then (if n < 37969951 then (if n < 33550207 then (if n < 33288223 then 467 else (if n < 33339391 then 887 else 491)) else (if n < 35169853 then (if n < 33791941 then 761 else 2293) else (if n < 36460141 then 241 else 5441))) else (if n < 45088423 then (if n < 40440247 then 257 else (if n < 44736511 then 2633 else 2731)) else (if n < 61767877 then (if n < 61399927 then 1213 else 233) else (if n < 61881607 then 239 else 7489)))) else (if n < 76545463 then (if n < 67096573 then (if n < 63955327 then 3109 else (if n < 63963127 then 5821 else 619)) else (if n < 70252543 then (if n < 67570423 then 397 else 1499) else (if n < 75943927 then 2609 else 439))) else (if n < 85278943 then (if n < 78706687 then (if n < 78508711 then 4987 else 223) else (if n < 80854321 then 337 else 1087)) else (if n < 89456701 then (if n < 85950463 then 859 else 6607) else (if n < 89456767 then 7951 else 1033))))) else (if n < 178913341 then (if n < 134193151 then (if n < 126911353 then (if n < 108633661 then 8123 else (if n < 123509887 then 8263 else 419)) else (if n < 134084953 then (if n < 132313927 then 1123 else 349) else (if n < 134085073 then 251 else 2081))) else (if n < 135170143 then (if n < 134216671 then 1381 else (if n < 134863933 then 229 else 223)) else (if n < 151879807 then (if n < 141761173 then 349 else 9007) else (if n < 157018111 then 313 else 613)))) else (if n < 266565631 then (if n < 247526431 then (if n < 190566367 then 617 else (if n < 204061567 then 577 else 503)) else (if n < 255821311 then (if n < 255819847 then 1361 else 4861) else (if n < 255852031 then 491 else 9013))) else (if n < 289536133 then (if n < 284128321 then (if n < 281009023 then 4073 else 1051) else (if n < 284155903 then 283 else 4337)) else (if n < 323417287 then (if n < 306182143 then 701 else 839) else (if n < 324122503 then 977 else 2647))))))) else (if n < 2147090431 then (if n < 927501823 then (if n < 536870911 then (if n < 494143021 then (if n < 408122881 then (if n < 378793501 then 263 else (if n < 381765121 then 6637 else 2333)) else (if n < 467606023 then (if n < 408123007 then 3373 else 3793) else (if n < 490293151 then 3347 else 947))) else (if n < 533131231 then (if n < 494146591 then 443 else (if n < 511640671 then 2549 else 353)) else (if n < 536305687 then (if n < 533426701 then 10781 else 1117) else (if n < 536803327 then 2027 else 5197)))) else (if n < 682063831 then (if n < 641841217 then (if n < 607551481 then 233 else (if n < 607584253 then 389 else 421)) else (if n < 647043967 then (if n < 643176223 then 1619 else 10177) else (if n < 664019071 then 521 else 337))) else (if n < 721418911 then (if n < 715653247 then (if n < 682229773 then 1607 else 10531) else (if n < 716682751 then 10333 else 229)) else (if n < 816246271 then (if n < 762281983 then 487 else 911) else (if n < 889659391 then 281 else 5639))))) else (if n < 1556325817 then (if n < 1073733631 then (if n < 1015414783 then (if n < 935214277 then 223 else (if n < 988079101 then 269 else 29387)) else (if n < 1066746367 then (if n < 1023283783 then 2137 else 2423) else (if n < 1073545183 then 29123 else 1483))) else (if n < 1167325183 then (if n < 1136647711 then 8941 else (if n < 1158144901 then 331 else 9199)) else (if n < 1256620543 then (if n < 1215168511 then 271 else 571) else (if n < 1330251193 then 389 else 23203)))) else (if n < 1976157181 then (if n < 1781965183 then (if n < 1645641721 then 22741 else (if n < 1768928767 then 227 else 709)) else (if n < 1870654231 then (if n < 1870429447 then 2857 else 23593) else (if n < 1883454877 then 6917 else 10091))) else (if n < 2042376703 then (if n < 2030814073 then (if n < 2029655071 then 1721 else 701) else (if n < 2032559377 then 19219 else 8443)) else (if n < 2132510791 then (if n < 2045771263 then 14923 else 659) else (if n < 2145359263 then 5939 else 34183)))))) else (if n < 5731104031 then (if n < 4093632511 then (if n < 2906157607 then (if n < 2430076927 then (if n < 2311488721 then 7247 else (if n < 2311543543 then 20441 else 1319)) else (if n < 2863136383 then (if n < 2862613471 then 883 else 1123) else (if n < 2866502641 then 743 else 1619))) else (if n < 3291458047 then (if n < 3137160703 then 2879 else (if n < 3265128007 then 4561 else 857)) else (if n < 4061394943 then (if n < 3536272897 then 2377 else 2267) else (if n < 4084737823 then 3217 else 23789)))) else (if n < 4294967293 then (if n < 4234045693 then (if n < 4093640167 then 53281 else (if n < 4093640701 then 3833 else 241)) else (if n < 4261404481 then (if n < 4234102783 then 467 else 23671) else (if n < 4294436863 then 3931 else 21407))) else (if n < 4898422783 then (if n < 4538138623 then (if n < 4502716927 then 9241 else 10859) else (if n < 4860408823 then 2543 else 36979)) else (if n < 5174676607 then (if n < 5026483711 then 1129 else 439) else (if n < 5726273023 then 34759 else 11351))))) else (if n < 8521264897 then (if n < 7075715071 then (if n < 6581059711 then (if n < 5771345791 then 59863 else (if n < 6098167423 then 677 else 12239)) else (if n < 6582916063 then (if n < 6582894463 then 1297 else 1951) else (if n < 7072205311 then 911 else 1429))) else (if n < 7904632831 then (if n < 7420018687 then 48337 else (if n < 7482579463 then 929 else 383)) else (if n < 8123302777 then (if n < 7906345471 then 4159 else 569) else (if n < 8187280351 then 271 else 14303)))) else (if n < 9720823807 then (if n < 9092106367 then (if n < 8521777213 then 3079 else (if n < 8589868927 then 821 else 761)) else (if n < 9719600101 then (if n < 9318483583 then 2861 else 25999) else (if n < 9720823711 then 55889 else 14071))) else (if n < 9797894143 then (if n < 9796826881 then (if n < 9721283071 then 3011 else 14813) else (if n < 9797874871 then 1511 else 389)) else (if n < 10995979177 then (if n < 10370580511 then 277 else 17957) else (if n < 10995979261 then 3607 else 587)))))))) else (if n < 176026193887 then (if n < 59393441791 then (if n < 22932021247 then (if n < 17067941887 then (if n < 14233636831 then (if n < 13062885343 then (if n < 11540594437 then 11981 else (if n < 12196335103 then 59393 else 77017)) else (if n < 13165789183 then (if n < 13062931423 then 769 else 2971) else (if n < 13165832191 then 1163 else 3511))) else (if n < 16374437887 then (if n < 14233636861 then 311 else (if n < 16366108663 then 19483 else 3109)) else (if n < 16936182751 then (if n < 16374562807 then 10267 else 10289) else (if n < 17043554431 then 35527 else 331)))) else (if n < 19441639423 then (if n < 17298028543 then (if n < 17161773361 then 60539 else (if n < 17262582751 then 311 else 1993)) else (if n < 18152943607 then (if n < 18010867711 then 2179 else 88289) else (if n < 18186502111 then 65437 else 11821))) else (if n < 20105934847 then (if n < 19441647487 then 241 else (if n < 19593635077 then 3911 else 5399)) else (if n < 22752864577 then (if n < 21952820737 then 7537 else 14821) else (if n < 22924416127 then 499 else 1129))))) else (if n < 34359670783 then (if n < 32749059583 then (if n < 26324238847 then (if n < 23078404357 then 101663 else (if n < 26121961471 then 557 else 49391)) else (if n < 29930553343 then (if n < 29692925881 then 18257 else 389) else (if n < 31607640391 then 439 else 148193))) else (if n < 32749125631 then (if n < 32749121407 then 67931 else (if n < 32749121533 then 2953 else 2389)) else (if n < 34091033671 then (if n < 33872365567 then 353 else 54347) else (if n < 34323564031 then 74887 else 37997)))) else (if n < 40211873791 then (if n < 36305887231 then (if n < 34595981311 then 33773 else (if n < 36013932511 then 331 else 85847)) else (if n < 37041205063 then (if n < 36371953663 then 677 else 19009) else (if n < 38885132287 then 52081 else 3499))) else (if n < 52242048031 then (if n < 48404198593 then (if n < 46162509823 then 58921 else 857) else (if n < 49802426053 then 283 else 1747)) else (if n < 56934518911 then (if n < 52651065343 then 12653 else 499) else (if n < 56934547447 then 577 else 263)))))) else (if n < 82975361023 then (if n < 72043470847 then (if n < 65497751551 then (if n < 63237062653 then (if n < 59827434577 then 28123 else (if n < 59860649983 then 142469 else 115831)) else (if n < 65355805183 then (if n < 64849182721 then 373 else 277) else (if n < 65363904967 then 5743 else 1171))) else (if n < 67745644543 then (if n < 65498242687 then 74381 else (if n < 67741962367 then 2143 else 1709)) else (if n < 68719345663 then (if n < 68279074813 then 281 else 1951) else (if n < 69191958727 then 20897 else 7069)))) else (if n < 74543088121 then (if n < 72177680383 then (if n < 72122055223 then 21563 else (if n < 72175595551 then 1399 else 121369)) else (if n < 72610742263 then (if n < 72610709503 then 14519 else 107881) else (if n < 72745453567 then 283 else 95087))) else (if n < 79765196767 then (if n < 77766590431 then (if n < 77766589951 then 17137 else 5333) else (if n < 78374540311 then 7699 else 431)) else (if n < 82327116007 then (if n < 79795351423 then 1319 else 1093) else (if n < 82794825727 then 8089 else 1459))))) else (if n < 144055730047 then (if n < 119707142143 then (if n < 104487845887 then (if n < 91018709503 then 373 else (if n < 104484096127 then 49177 else 4219)) else (if n < 118720299001 then (if n < 105297126943 then 229 else 911) else (if n < 118720299007 then 1151 else 2237))) else (if n < 135412921927 then (if n < 119721985021 then 4903 else (if n < 130996237303 then 883 else 15641)) else (if n < 137421651967 then (if n < 136364168977 then 7993 else 569) else (if n < 137438953471 then 28627 else 223)))) else (if n < 149086176247 then (if n < 145490904967 then (if n < 145172165407 then 52639 else (if n < 145189611871 then 911 else 33179)) else (if n < 147938786353 then (if n < 145490907103 then 1367 else 257) else (if n < 148225125343 then 83269 else 5651))) else (if n < 169986420511 then (if n < 156765997951 then (if n < 156764061703 then 211933 else 2273) else (if n < 165929288191 then 359 else 50077)) else (if n < 170272152823 then (if n < 170272135741 then 463 else 281) else (if n < 176026025983 then 2017 else 4391))))))) else (if n < 2488631558143 then (if n < 576347766781 then (if n < 298172352487 then (if n < 261857736703 then (if n < 237440598007 then (if n < 210621169663 then 797 else (if n < 210653315071 then 8731 else 20441)) else (if n < 253467052087 then (if n < 252861237247 then 269 else 839) else (if n < 259946150413 then 337 else 3823))) else (if n < 274827567103 then (if n < 261992480767 then 853 else (if n < 273114472447 then 54493 else 433)) else (if n < 274877120383 then (if n < 274841993473 then 677 else 4507) else (if n < 290946848767 then 1511 else 461)))) else (if n < 455476151167 then (if n < 321694990333 then (if n < 311078351431 then 2309 else (if n < 321694982143 then 42649 else 28297)) else (if n < 369364281343 then (if n < 340544305663 then 7211 else 14057) else (if n < 418013806591 then 277 else 78079))) else (if n < 546228944383 then (if n < 505896501247 then (if n < 478829938687 then 21589 else 16553) else (if n < 522878449663 then 1993 else 679961)) else (if n < 549751611391 then (if n < 549684510853 then 487 else 1451) else (if n < 553515858823 then 18583 else 206489))))) else (if n < 1327605776383 then (if n < 780254609401 then (if n < 627059834887 then (if n < 580755539743 then 4079 else (if n < 622157888383 then 499 else 1097)) else (if n < 702490263613 then (if n < 679945682047 then 66499 else 271) else (if n < 738732261031 then 36389 else 1543))) else (if n < 1045628275807 then (if n < 836027596927 then 195427 else (if n < 957234816007 then 55589 else 409)) else (if n < 1090919547391 then (if n < 1083915697663 then 479 else 2267) else (if n < 1099371118591 then 353 else 1423)))) else (if n < 1915318841341 then (if n < 1561130688511 then (if n < 1465473609661 then 929 else (if n < 1465658114047 then 647 else 2801)) else (if n < 1821904604671 then (if n < 1561130893303 then 806999 else 593) else (if n < 1900590136897 then 757 else 10433))) else (if n < 2091497849863 then (if n < 1915551646207 then (if n < 1915540283911 then 33181 else 2857) else (if n < 2022889889791 then 257 else 613)) else (if n < 2199006478303 then (if n < 2198740140823 then 8837 else 24169) else (if n < 2199023255551 then 26627 else 13367)))))) else (if n < 17454712758271 then (if n < 4398012956671 then (if n < 3830637682687 then (if n < 2954929044127 then (if n < 2552486296231 then 937 else (if n < 2816419102207 then 1637 else 2729)) else (if n < 3344110387711 then (if n < 3343491074047 then 211969 else 11273) else (if n < 3643783237111 then 733 else 521))) else (if n < 4182997796863 then (if n < 3831099866623 then 257 else (if n < 3831110826247 then 84463 else 3541)) else (if n < 4397241073663 then (if n < 4363678189567 then 2731 else 42643) else (if n < 4398012891133 then 401 else 4421)))) else (if n < 7287622074367 then (if n < 5016448778503 then (if n < 4778607116287 then 311 else (if n < 4977061789663 then 172619 else 1151)) else (if n < 5016521799391 then (if n < 5016473895007 then 1482541 else 719) else (if n < 5448708890623 then 241 else 479))) else (if n < 10209945184927 then (if n < 8796023816191 then (if n < 8727373541407 then 9007 else 24023) else (if n < 8796093022207 then 20333 else 431)) else (if n < 13481812164607 then (if n < 11817512353663 then 1668449 else 2221) else (if n < 15324443304991 then 253343 else 2803))))) else (if n < 94557729412087 then (if n < 35184095264767 then (if n < 20588479374367 then (if n < 18358821624061 then 521 else (if n < 18622978162687 then 171811 else 409)) else (if n < 23450529824767 then (if n < 20588479381471 then 21617 else 907) else (if n < 24978084063871 then 15823 else 229))) else (if n < 66920208015391 then (if n < 38250645443077 then 31013 else (if n < 45062705635327 then 653 else 401)) else (if n < 70355857178623 then (if n < 67070073503743 then 293 else 227431) else (if n < 70359885807487 then 269 else 7129)))) else (if n < 281439543229951 then (if n < 180250822541311 then (if n < 140737488355327 then 1613 else (if n < 153002581772311 then 2351 else 463)) else (if n < 243139159752703 then (if n < 215707297475671 then 8237137 else 7789) else (if n < 268279526458897 then 341219 else 277))) else (if n < 756463999557631 then (if n < 562945524236287 then (if n < 321054329280511 then 1279661 else 3329) else (if n < 612010327089247 then 3229 else 15731)) else (if n < 1125896685617023 then (if n < 799298690043817 then 6481 else 307) else (if n < 1191870602412031 then 2339 else 2293)))))))))

def savedStates : List State → Prop
  | [] => True
  | s :: ss => impossible s ∧ savedStates ss

theorem saved_mem (front : List State) (saved : savedStates front) (t : State) (hm : t ∈ front) :
    impossible t := by
  induction front with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with eq | hr
    · subst t; exact @saved.1
    · exact @ih saved.2 hr

theorem replay (front : List State) (saved : savedStates front) (s : State)
    (completed : walk witness (fun t => front.contains t) 25 s = true) : impossible s := by
  intro P q0 C Q fit
  exact walk_sound witness (fun t => front.contains t)
    (fun t ht => @saved_mem front saved t (List.contains_iff_mem.mp ht)) 25 s completed C Q fit

private def state0 : State := ⟨37, [7, 11, 31, 37], 3, 25424764600320, 14461504527085, false⟩
private def state1 : State := ⟨31, [7, 11, 19, 31], 3, 669072752640, 390851473705, false⟩
private def state2 : State := ⟨524287, [127, 487, 1201, 4327, 9343, 16381, 524287], 1, 1751666149000097708887061447413101921675485403138458910720, 876233669582747194535647219569860189559055162708400829365, false⟩
private def state3 : State := ⟨1201, [73, 127, 487, 541, 1201], 1, 615608308462682932134269412892999680, 308106079276820042284174544515932545, false⟩
private def state4 : State := ⟨8191, [43, 61, 73, 127, 223, 4327, 8191], 1, 13845508345123751844796828523597660160, 6927595334687740668273953609013655385, false⟩
private def state5 : State := ⟨524287, [61, 223, 4327, 5503, 18541, 262111, 524287], 1, 194178315636136414416328461370034811098692689188911841280, 97133606573615055733367286654870329398648934103807178235, false⟩
private def state6 : State := ⟨524221, [61, 223, 4327, 5503, 18541, 524221], 1, 194153871496976286770165517189640786635930784057597624320, 97121378885280501198010884072087957450192629008218595505, false⟩
private def state7 : State := ⟨1048573, [223, 4327, 5503, 18541, 499711, 1048447, 1048573], 1, 406986107175915106507863464450785142465922199069917732816762238402560, 203586196488980728046385280401986283343253027515052914496403672264785, false⟩
private def state8 : State := ⟨499711, [223, 4327, 5503, 8191, 18541, 499711], 1, 706095894467603619790635547946352816080307156418560, 353210891878017757309347834982811974006887645314405, false⟩
private def state9 : State := ⟨18541, [61, 223, 4327, 5503, 8191, 18541], 1, 1413005680207006475311050260842951172035706880, 706830331687751034716761958377566181266547355, false⟩
private def state10 : State := ⟨31231, [73, 127, 223, 4327, 5503, 8191, 31231], 1, 2380055733158517216962286794663307680132628480, 1190605581626673456946183739932569408723129305, false⟩
private def state11 : State := ⟨524287, [223, 4327, 5503, 9343, 15493, 131071, 524287], 1, 92549401079657741653198182540424356309278019606093496320, 46295914768543158030661126395947708714686292621338219715, false⟩
private def state12 : State := ⟨524287, [61, 127, 223, 4327, 8191, 12553, 524287], 1, 572113583267477465009141517291758955277667228712960, 286187893368553132367332159223848773164696519749595, false⟩
private def state13 : State := ⟨12553, [61, 127, 223, 4327, 8191, 12553], 1, 1091220060858683519380839380820768271022161920, 545861128291476104437707132207834207532699685, false⟩
private def state14 : State := ⟨4327, [43, 61, 73, 127, 223, 4327], 1, 1690125530410614238866800356884480, 845756969196403451138316885485735, false⟩
private def state15 : State := ⟨131071, [43, 61, 73, 127, 541, 1783, 131071], 1, 91313814741962193312819009560437063680, 45679006119277333855978748057093569865, false⟩
private def state16 : State := ⟨228223, [43, 61, 73, 127, 131071, 138493, 228223], 1, 199864652445705394188746706575600265529354903974051840, 99978091449671872607404779710152043357728868402699045, false⟩
private def state17 : State := ⟨524287, [43, 73, 127, 1783, 131071, 138493, 499711, 524287], 1, 229437486411259885486096067522103673641103573126805937192960, 114771334358050884078400994832919609741209012085118388792155, false⟩
private def state18 : State := ⟨138493, [43, 61, 73, 127, 1783, 131071, 138493], 1, 875738977696059109422088415660054444446486364160, 438071935999754067764444336066706875984142125915, false⟩
private def state19 : State := ⟨2215903, [43, 127, 1783, 131071, 149503, 499711, 1048573, 2215903], 1, 575487978699575489034647370043632210292634330084616465330682961917378560, 287875650053262992066448317417665931744489443837091946940165760523121595, false⟩
private def state20 : State := ⟨524287, [43, 127, 1783, 69247, 131071, 149503, 499711, 524287], 1, 247677314312742775280613647369738671884988148199560954511360, 123895495083012724992405276299206316674055518573223588770505, false⟩
private def state21 : State := ⟨149503, [43, 61, 127, 1783, 69247, 131071, 149503], 1, 945358500162257000989500675082247459547182530560, 472898042845279056652594149704179114325324747465, false⟩
private def state22 : State := ⟨131071, [43, 61, 73, 127, 1783, 69247, 131071], 1, 6323299043251397962526090774041145785712640, 3163134136741597537524960366709558432441655, false⟩
private def state23 : State := ⟨74167, [43, 61, 1783, 69247, 74167], 1, 3578082606810529205967980198128385167196160, 1789870905995331267523813318871053247925935, false⟩
private def state24 : State := ⟨7995391, [127, 1783, 69247, 100447, 524287, 4194271, 7995391], 1, 11167379762914214854789027112793262007147224860996640930852912496640, 5586243514103308987383581918968876135670853444560847017724229061495, false⟩
private def state25 : State := ⟨524287, [61, 127, 1783, 69247, 100447, 131071, 524287], 1, 333008203833156002140557549801772161110252329484943360, 166580311092880174166460777534519557442009480973318295, false⟩
private def state26 : State := ⟨69247, [43, 61, 73, 127, 1783, 69247], 1, 48242943140040572834213949386910597120, 24132982404510513672169742862338415305, false⟩
private def state27 : State := ⟨1783, [43, 61, 73, 127, 541, 1783], 1, 696669118819901987555076672061440, 348505818367734539722583546757815, false⟩
private def state28 : State := ⟨4431871, [43, 127, 223, 131071, 149503, 499423, 524287, 4431871], 1, 270550320953488184373548056196181052665997437362601570980509777920, 135337032381214783044921402125605732858261250269642243165989932855, false⟩
private def state29 : State := ⟨499423, [43, 127, 223, 541, 131071, 149503, 499423], 1, 116436978499744297639408315893498921017170006344990720, 58245241351881804861437983102174900371592204824866615, false⟩
private def state30 : State := ⟨131071, [43, 73, 127, 223, 541, 15607, 131071], 1, 1559440130045655618059465922410357006008320, 780085135631210427849409919309418273621335, false⟩
private def state31 : State := ⟨524287, [43, 73, 127, 223, 69247, 499423, 524287], 1, 215727415645074195283972256501311357090030730933698560, 107913053432898077405415670087758776432635587295431095, false⟩
private def state32 : State := ⟨15607, [43, 73, 127, 223, 541, 15607], 1, 11897583999982113785243728045733314560, 5951622674971659847330148692765129385, false⟩
private def state33 : State := ⟨33554167, [43, 223, 18541, 249727, 524287, 2215903, 33554167], 1, 5238131839237723262551760914607579270420811787754090909273810585776919559536640, 2620263536573417913738375490981045549108195527066711371032567730273412367725365, false⟩
private def state34 : State := ⟨524287, [43, 223, 18541, 69247, 131071, 249727, 524287], 1, 16796640140131372461896712012685387828781527093161712680960, 8402166404651394549369559177637558046093718283041995923315, false⟩
private def state35 : State := ⟨131071, [43, 223, 1951, 18541, 69247, 131071], 1, 128287771523910541386380005077462357572730224640, 64173642303541754262075892372700455171005224435, false⟩
private def state36 : State := ⟨1951, [43, 73, 127, 223, 541, 1951], 1, 762274730906081098490756538040320, 381343158516797581042490465353055, false⟩
private def state37 : State := ⟨2795521, [223, 271, 131071, 149503, 262111, 1048573, 1994623, 2795521], 1, 5437200942333392703565089789095326039472016641070487290136796262166302722450573450280960, 2719843550937841042398164083149678319491542127337984807668638153981838134912823738780935, false⟩
private def state38 : State := ⟨67108351, [127, 271, 149503, 524221, 524287, 1994623, 9817351, 67108351], 1, 458317388314547219530385303493779466179571826907553578966313114075097697267155358900551680, 229263477511399597517046503036403978187638513286542188119164649605259065505351926587290895, false⟩
private def state39 : State := ⟨524287, [127, 223, 271, 5503, 15583, 131071, 149503, 524221, 524287], 1, 348766174261384857915287511547723296212484499815439508835735259054080, 174462932046298028406916756716436370236447024635802480618608519511865, false⟩
private def state40 : State := ⟨149503, [127, 223, 271, 5503, 8191, 15583, 131071, 149503], 1, 4841303313470567615948671165888999801941835319869440, 2421778480703611179104973899966922091671344606492045, false⟩
private def state41 : State := ⟨2096893, [223, 271, 5503, 15583, 74167, 131071, 2096893], 1, 5280188425935527510432824199241867888173435925669413016840437760, 2641301463944977999728169752692654079282208096517669540419853855, false⟩
private def state42 : State := ⟨607576063, [223, 271, 5503, 131071, 1048447, 1994623, 607576063], 1, 3051649425224883194612100715438512626342631052816314500365294845233725440, 1526522395364959718027544109665868056296397165046586251074701677295085515, false⟩
private def state43 : State := ⟨568328191, [223, 5503, 74167, 131071, 1048447, 1994623, 568328191], 1, 2854520615966689990284211296590967033386093167044435325378439133077176320, 1427912922038132271406591329156936202207850246773883840118890612255377355, false⟩
private def state44 : State := ⟨1048447, [223, 271, 5503, 15583, 74167, 131071, 1048447], 1, 2518099830480476128231958410507096633484303892170712023040, 1259626248904916941268901061090219710439306200420178588235, false⟩
private def state45 : State := ⟨1994623, [223, 271, 5503, 74167, 524221, 1048573, 1994623], 1, 2760884967125489942830118431433299270570656779317659971309346062978651258880, 1381073691829598209027744076883410131538336513778073817836831871208688088765, false⟩
private def state46 : State := ⟨15583, [73, 127, 223, 271, 5503, 8191, 15583], 1, 247058359802512662048855830437567534202880, 123588452831817227797131785394068094573965, false⟩
private def state47 : State := ⟨1048447, [223, 487, 5503, 18541, 34687, 524287, 1048447], 1, 5604969643205002305961895106755015915188881764092508897280, 2803769387377744389757354511815294051217638895621440357865, false⟩
private def state48 : State := ⟨8191, [73, 127, 223, 271, 487, 5503, 8191], 1, 15853334176239262195126785834032824320, 7930979454008677905225680895467374355, false⟩
private def state49 : State := ⟨34687, [127, 223, 5503, 9343, 15583, 34687], 1, 9775111063946215986625029787092797058271150080, 4889833355381954874781771086800637979145305715, false⟩
private def state50 : State := ⟨8191, [127, 223, 271, 487, 6277, 8191], 1, 18082709294772908441316490091943690240, 9046476109905955153752789202407542945, false⟩
private def state51 : State := ⟨487, [43, 73, 127, 223, 271, 487], 1, 351602735657786484543706890240, 175950451683321242879089311635, false⟩
private def state52 : State := ⟨271, [43, 61, 73, 127, 223, 271], 1, 720497409134808369966612480, 361294561978072367308191605, false⟩
private def state53 : State := ⟨131071, [5503, 8191, 15583, 16333, 34303, 131071], 1, 1320673430219401366255179449487334114643491550931525304320, 660644462684716160332455796876572244648972296636354164615, false⟩
private def state54 : State := ⟨8191, [67, 487, 5503, 8167, 8191], 1, 1153902886872696219911508523992156733440, 577313948056122163247157988938828064445, false⟩
private def state55 : State := ⟨487, [7, 43, 67, 73, 487], 1, 3065732558400063516180480, 1535986200216068432249495, false⟩
private def state56 : State := ⟨1951, [67, 73, 1201, 1951], 1, 8873505368754078242249040199680, 4441535129803924145419703720135, false⟩
private def state57 : State := ⟨67, [7, 37, 43, 61, 67], 1, 84895119583519703040, 43205147540605564745, false⟩
private def state58 : State := ⟨61, [7, 17, 37, 43, 61], 1, 1248457640934113280, 644852948367247235, false⟩
private def state59 : State := ⟨31, [7, 11, 19, 17, 31], 1, 12043309547520, 6644475052985, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
theorem checkedInitial : impossible initial := by
  have checked0 : impossible state0 := replay [] True.intro state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [state0] ⟨checked0, True.intro⟩ state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [state2] ⟨checked2, True.intro⟩ state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [] True.intro state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [] True.intro state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [] True.intro state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [state7] ⟨checked7, True.intro⟩ state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [state5, state6, state8] ⟨checked5, ⟨checked6, ⟨checked8, True.intro⟩⟩⟩ state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [] True.intro state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state12] ⟨checked12, True.intro⟩ state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [state4, state9, state10, state11, state13] ⟨checked4, ⟨checked9, ⟨checked10, ⟨checked11, ⟨checked13, True.intro⟩⟩⟩⟩⟩ state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [] True.intro state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state16, state17] ⟨checked16, ⟨checked17, True.intro⟩⟩ state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [] True.intro state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [state19] ⟨checked19, True.intro⟩ state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state20] ⟨checked20, True.intro⟩ state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [state18, state21] ⟨checked18, ⟨checked21, True.intro⟩⟩ state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [] True.intro state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [] True.intro state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [state24] ⟨checked24, True.intro⟩ state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state22, state23, state25] ⟨checked22, ⟨checked23, ⟨checked25, True.intro⟩⟩⟩ state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [state15, state26] ⟨checked15, ⟨checked26, True.intro⟩⟩ state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state28] ⟨checked28, True.intro⟩ state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [state29] ⟨checked29, True.intro⟩ state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state30, state31] ⟨checked30, ⟨checked31, True.intro⟩⟩ state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [state33] ⟨checked33, True.intro⟩ state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [state34] ⟨checked34, True.intro⟩ state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [state32, state35] ⟨checked32, ⟨checked35, True.intro⟩⟩ state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [] True.intro state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [state38] ⟨checked38, True.intro⟩ state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [state37, state39] ⟨checked37, ⟨checked39, True.intro⟩⟩ state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [state41, state42, state43] ⟨checked41, ⟨checked42, ⟨checked43, True.intro⟩⟩⟩ state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [] True.intro state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state40, state44, state45] ⟨checked40, ⟨checked44, ⟨checked45, True.intro⟩⟩⟩ state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [] True.intro state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [state46, state47] ⟨checked46, ⟨checked47, True.intro⟩⟩ state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [] True.intro state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [state48, state49, state50] ⟨checked48, ⟨checked49, ⟨checked50, True.intro⟩⟩⟩ state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [state14, state27, state36, state51] ⟨checked14, ⟨checked27, ⟨checked36, ⟨checked51, True.intro⟩⟩⟩⟩ state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [state53] ⟨checked53, True.intro⟩ state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [state54] ⟨checked54, True.intro⟩ state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [] True.intro state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [state55, state56] ⟨checked55, ⟨checked56, True.intro⟩⟩ state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [state3, state52, state57] ⟨checked3, ⟨checked52, ⟨checked57, True.intro⟩⟩⟩ state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state58] ⟨checked58, True.intro⟩ state59 (by decide +kernel)
  intro P q0 C Q fit
  exact replay [state1, state59] ⟨checked1, ⟨checked59, True.intro⟩⟩ initial (by decide +kernel) C Q fit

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

end OMA.FermatGapH2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2.H2 := by
  intro P hP hbase hdvd hq h11 h13 h19 hlt
  by_contra! hge
  obtain ⟨a, ha⟩ := hdvd
  obtain ⟨q0, hq0P, hq0Lt, hq0Mod3, hq0Mod2, _⟩ := hq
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
      OMA.FermatGapH2.factorization_prod_primes
        (fun p hp => (hP p (Finset.mem_of_mem_erase hp)).1) 3] at h3
    simp [h3not] at h3; exact h3
  have hvalGt3 : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P.erase 547 then 1 else 0 := by
    intro r hr; have hrr := hle r
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (mul_ne_zero (by positivity) (by decide)) hpe_ne,
      Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      OMA.FermatGapH2.factorization_prod_primes
        (fun p hp => (hP p (Finset.mem_of_mem_erase hp)).1) r] at hrr
    simpa [show r ≠ 2 by omega, show r ≠ 3 by omega] using hrr
  have hcore : OMA.FermatGapH2.core ⊆ P := by
    intro p hp
    simp only [OMA.FermatGapH2.core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | exact hbase (by decide)
  let C : OMA.FermatGapH2.Conditions P q0 :=
    ⟨hP, hcore, h13, hval3, hvalGt3, hq0P, hq0Lt, hq0Mod3, hq0Mod2, hlt, hge⟩
  exact OMA.FermatGapH2.checkedInitial C OMA.FermatGapH2.core (OMA.FermatGapH2.start C)
