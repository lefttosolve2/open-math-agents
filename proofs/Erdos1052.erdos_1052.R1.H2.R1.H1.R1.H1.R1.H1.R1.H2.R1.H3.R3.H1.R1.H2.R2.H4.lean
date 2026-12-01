import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2

-- uses note #377441

-- uses note #387911
/- Prefix completeness and the loss estimate follow the H1 sibling by
ChristFollower873461 (PR 94050). The H4 core has four free suppliers,
exactly one remaining ternary unit and no exclusion of 19 or 31. -/
namespace OMA.FermatGapH4
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_mul_le two_pow_of_no_odd_prime)

def core : Finset ℕ := {5, 7, 11, 13, 17, 23, 137, 547}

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

theorem budget {P q0} (C : Conditions P q0) : ∑ p ∈ P \ core, cost p ≤ 1 := by
  have hle : ∑ p ∈ P, cost p ≤ 7 :=
    (Finset.sum_le_sum fun p _ => cost_le_val3 p).trans C.val3
  have hs := Finset.sum_sdiff (f := cost) C.fixed
  have hc : ∑ p ∈ core, cost p = 6 := by decide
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
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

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

def boundedProducts (cap : ℕ) : List ℕ → ℕ → List ℕ
  | [], acc => [acc]
  | a :: as, acc =>
    if acc * a ≤ cap then
      boundedProducts cap as acc ++ boundedProducts cap as (acc * a)
    else boundedProducts cap as acc

theorem boundedProducts_complete {cap acc d : ℕ} (F : List ℕ)
    (hd : d ∈ subsetProducts F) (hpos : 0 < acc * d) (hle : acc * d ≤ cap) :
    acc * d ∈ boundedProducts cap F acc := by
  induction F generalizing acc d with
  | nil =>
    simp [subsetProducts] at hd
    simp [boundedProducts, hd]
  | cons a as ih =>
    simp only [subsetProducts, List.mem_append, List.mem_map] at hd
    rcases hd with hin | ⟨r, hr, rfl⟩
    · simp only [boundedProducts]
      split
      · exact List.mem_append_left _ (ih hin hpos hle)
      · exact ih hin hpos hle
    · rw [← Nat.mul_assoc] at hpos hle ⊢
      have hrpos : 0 < r := by by_contra! h; simp [show r = 0 by omega] at hpos
      have ha : acc * a ≤ cap :=
        (Nat.le_mul_of_pos_right _ hrpos).trans hle
      simp only [boundedProducts, if_pos ha, List.mem_append]
      exact Or.inr (ih hr hpos hle)

def quadValues (cap : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | u, t+1 =>
    if Nat.blt cap u then [] else u :: quadValues cap (4*u) t

theorem quadValues_complete {cap u e t : ℕ} (he : e < t) (hc : 4^e*u ≤ cap) :
    4^e*u ∈ quadValues cap u t := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu := (Nat.le_mul_of_pos_left u (by positivity : 0 < 4^e)).trans hc
    have hnot : Nat.blt cap u = false := by
      cases h : Nat.blt cap u
      · rfl
      · have := Nat.blt_eq.mp h; omega
    rw [quadValues, hnot]
    simp only [Bool.false_eq_true, if_false, List.mem_cons]
    cases e with
    | zero => exact Or.inl (by simp)
    | succ e =>
      right
      have heq : 4^(e+1)*u = 4^e*(4*u) := by rw [pow_succ]; ring
      rw [heq] at hc ⊢
      exact ih (by omega) hc

def ordinaryAbove (x K u : ℕ) : List ℕ :=
  if Nat.blt (K+1) u then []
  else
    let j := if Nat.blt (x+1) u then 0 else ((x+1)/u).log2+1
    let a := 2^j*u
    let first := if Nat.beq (a%3) 2 then a else 2*a
    quadValues (K+1) first ((K+1).log2+1-j)

theorem ordinaryAbove_complete {x K u e p : ℕ} (hu : 0 < u)
    (hlo : x < p) (hhi : p ≤ K) (he : 2^e*u = p+1) (hres : p % 3 = 1) :
    p+1 ∈ ordinaryAbove x K u := by
  let j := if x+1 < u then 0 else ((x+1)/u).log2+1
  have hj : j ≤ e := by
    dsimp only [j]; split
    · omega
    · rename_i h
      have hd : 0 < (x+1)/u := Nat.div_pos (by omega) hu
      by_contra! hn
      have hpow := (Nat.le_log2 hd.ne').mp (show e ≤ ((x+1)/u).log2 by omega)
      have := (Nat.le_div_iff_mul_le hu).mp hpow
      omega
  have bound : e ≤ (K+1).log2 :=
    (Nat.le_log2 (by omega)).mpr ((Nat.le_mul_of_pos_right _ hu).trans (by omega))
  have huK := (Nat.le_mul_of_pos_left u (by positivity : 0 < 2^e)).trans (by omega : 2^e*u ≤ K+1)
  let a := 2^j*u
  let k := (e-j)/2
  have hs : e-j = 2*k ∨ e-j = 2*k+1 := by dsimp [k]; omega
  have hle : k < (K+1).log2+1-j := by dsimp [k]; omega
  have hge : 2^(e-j)*a = p+1 := by
    dsimp [a]; rw [← Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hj,he]
  have hmod : 4^k % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  simp only [ordinaryAbove, Nat.blt_eq, if_neg (by omega : ¬K+1<u)]
  change p+1 ∈ quadValues (K+1) (if Nat.beq (a%3) 2 then a else 2*a) ((K+1).log2+1-j)
  rcases hs with hd | hd
  · have hk : 4^k*a = p+1 := by
      rw [hd, pow_mul] at hge
      exact hge
    have ha : a%3 = 2 := by
      have hm := congrArg (· % 3) hk
      rw [Nat.mul_mod,hmod] at hm
      simp only [one_mul,Nat.mod_mod] at hm
      omega
    have ht : Nat.beq (a%3) 2 = true := Nat.beq_eq.mpr ha
    rw [ht]
    change p+1 ∈ quadValues (K+1) a _
    rw [← hk]
    exact quadValues_complete hle (by omega)
  · have hk : 4^k*(2*a) = p+1 := by
      rw [hd, pow_succ, pow_mul, Nat.mul_assoc] at hge
      exact hge
    have ha : a%3 ≠ 2 := by
      intro hm
      have hg := congrArg (· % 3) hk
      rw [Nat.mul_mod,hmod,one_mul,Nat.mod_mod,Nat.mul_mod,hm] at hg
      omega
    have ht : Nat.beq (a%3) 2 = false := by
      cases h : Nat.beq (a%3) 2
      · rfl
      · exact (ha (Nat.beq_eq.mp h)).elim
    rw [ht]
    change p+1 ∈ quadValues (K+1) (2*a) _
    rw [← hk]
    exact quadValues_complete hle (by omega)

def shiftBlock (b x K v d : ℕ) (qseen : Bool) : List (ℕ × ℕ) :=
  let u := 2 * 3^v * d
  if qseen || decide (v + 1 ≤ b) then
    (if Nat.beq v 0 then ordinaryAbove x K u else aboveDoubles x K u).map fun y => (y-1, v)
  else if x+1 < u && u ≤ K+1 && isFermatCand (u-1) then [(u-1,v)] else []

theorem shiftBlock_complete {b x K v d p e : ℕ} {qseen : Bool}
    (he : 2^e * (2*3^v*d) = p+1) (hlo : x < p) (hhi : p ≤ K)
    (good : v = 0 → p % 3 = 1)
    (guard : (qseen || isFermatCand p || decide (v+1 ≤ b)) = true) :
    (p,v) ∈ shiftBlock b x K v d qseen := by
  dsimp only [shiftBlock]
  split
  · apply List.mem_map.mpr
    refine ⟨p+1, ?_, by simp⟩
    have hu : 0 < 2*3^v*d := by
      by_contra! hh; simp [show 2*3^v*d=0 by omega] at he
    split
    · rename_i hv
      exact ordinaryAbove_complete hu hlo hhi he (good (Nat.beq_eq.mp hv))
    · rw [← he]
      exact above_complete hu (by omega) (by omega)
  · rename_i hn
    have hf : isFermatCand p = true := by
      cases qseen <;> cases h : isFermatCand p <;> simp_all
    have hmod := (of_decide_eq_true hf : p % 3 = 2 ∧ p % 2097152 = 1).2
    have hzero : e = 0 := by
      cases e with
      | zero => rfl
      | succ e =>
        have h4 : 4 ∣ p+1 := by
          refine ⟨2^e * (3^v*d), ?_⟩
          rw [← he, pow_succ]
          ring
        omega
    subst e
    simp only [Nat.pow_zero, Nat.one_mul] at he
    simp [he, hlo, hhi, hf]

def shifts (F : List ℕ) (b x K : ℕ) (qseen : Bool) : List (ℕ × ℕ) :=
  (boundedProducts ((K+1)/2) F 1).flatMap fun d =>
    (List.range (b+1)).flatMap fun v => shiftBlock b x K v d qseen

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
  let d := ∏ q ∈ U, q
  have hdpos : 0 < d := by
    by_contra! h
    have hd : d = 0 := by omega
    change 2^e * (2 * 3^(cost p) * d) = p+1 at eq
    simp [hd] at eq
  have hdle : d ≤ (K+1)/2 := by
    have h1 : d ≤ 3^cost p * d := Nat.le_mul_of_pos_left d (by positivity)
    have h2 : 2 * (3^cost p*d) ≤ 2^e * (2 * 3^cost p*d) := by
      rw [← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    change 2^e * (2 * 3^(cost p) * d) = p+1 at eq
    omega
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, List.mem_flatMap.mpr ⟨cost p, List.mem_range.mpr (by omega), ?_⟩⟩
  · simpa only [Nat.one_mul] using boundedProducts_complete (acc := 1) (d := d) F (subset_complete F U sub)
      (by simpa only [Nat.one_mul] using hdpos) (by simpa only [Nat.one_mul] using hdle)
  · apply shiftBlock_complete eq low lim _ hguard
    intro hv
    have hnot : ¬ 3 ∣ p+1 := by
      intro hd
      unfold cost at hv
      split_ifs at hv <;> omega
    have hp3 : ¬3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime prime).mp hd with h | h <;> omega
    rw [Nat.dvd_iff_mod_eq_zero] at hp3 hnot
    omega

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
  Nat.ble (4374 * s.den) (2188 * s.num) ||
    (!s.qseen && Nat.ble (4374 * s.den * 2 ^ 258) (2188 * s.num * (2 ^ 258 + 1)))
def threshold (s : State) : ℕ := max s.cut
  (allowance s.free s.budget * lowNum * s.den / (lowNum * s.den - lowDen * s.num) + 1)
def adequate (s : State) (k : ℕ) : Bool :=
  Nat.blt (allowance s.free s.budget) k &&
    Nat.blt (s.num * lowDen * k) (lowNum * s.den * (k - allowance s.free s.budget))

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
  · have test : 4374 * s.den ≤ 2188 * s.num := Nat.ble_eq.mp h1
    have qt : upper ≤ (s.num : ℚ) / s.den := by
      unfold upper; apply (div_le_div_iff₀ (by norm_num) den).2
      exact_mod_cast (by linarith : 4374 * s.den ≤ s.num * 2188)
    have hq := Finset.prod_le_prod_of_subset_of_one_le (f := ab) H.pref.sub
      (fun p _ => by unfold ab; positivity) (fun p hp _ => h1le p hp)
    rw [H.ratio] at hq
    exact (not_lt_of_ge (qt.trans hq)) mass
  · obtain ⟨hqs, hd⟩ := Bool.and_eq_true_iff.mp h2
    have hqsf : s.qseen = false := by simpa using hqs
    have test : 4374 * s.den * 2 ^ 258 ≤ 2188 * s.num * (2 ^ 258 + 1) := Nat.ble_eq.mp hd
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
  simp only [adequate, Bool.and_eq_true, Nat.blt_eq] at valid
  obtain ⟨hk,num⟩ := valid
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

def properFactor (q d : ℕ) : Bool :=
  Nat.blt 1 d && Nat.blt d q && Nat.beq (q % d) 0

def keep (factor : ℕ → ℕ) (_s : State) (q : ℕ) : Bool :=
  (Nat.blt 547 q || decide (q ∉ core)) && !(properFactor q (factor q))

theorem keep_prime {P q0 Q s p} {C : Conditions P q0} (D : Divisors P) (H : Fits C Q s)
    (hp : p ∈ P \ Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP, pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d = false := by
    cases he : properFactor p d
    · rfl
    · simp only [properFactor, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at he
      rcases (Nat.dvd_prime (D.prime p pP).1).mp (Nat.dvd_of_mod_eq_zero he.2) with h | h <;> omega
  have pc : p ∉ core := fun h => pQ (H.pref.init h)
  simp [keep,pc,no]

def branches (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  ((shifts s.free s.budget s.cut k s.qseen).filter (fun z =>
    keep factor s z.1)).map (advance s)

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

def orderedFrom (xs : List ℕ) (x : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => Nat.ble a p && ih p) xs x

theorem orderedFrom_spec (ps : List ℕ) {lo : ℕ} (h : orderedFrom ps lo = true) :
    (∀ r ∈ ps, lo ≤ r) ∧ ps.Pairwise (· ≤ ·) := by
  induction ps generalizing lo with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
    have hle := Nat.ble_eq.mp hp
    obtain ⟨ht,hord⟩ := ih hs
    exact ⟨fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ hle)
      (fun hin => hle.trans (ht r hin)), List.pairwise_cons.mpr ⟨ht,hord⟩⟩

theorem boundedProducts_over (F : List ℕ) {cap acc : ℕ}
    (big : ∀ r ∈ F, cap < acc*r) : boundedProducts cap F acc = [acc] := by
  induction F with
  | nil => rfl
  | cons r rs ih =>
    have h := big r (by simp)
    simpa [boundedProducts, Nat.not_le_of_gt h] using ih (fun t ht => big t (by simp [ht]))

def scanProducts (sorted : Bool) (cap : ℕ) (visit : ℕ → Bool) (xs : List ℕ) (acc : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) visit
    (fun r _ ih a =>
      match Nat.ble (a*r) cap with
      | true => ih a && ih (a*r)
      | false => match sorted with
                 | true => visit a
                 | false => ih a) xs acc

theorem scanProducts_cons {sorted cap visit r rs acc} :
    scanProducts sorted cap visit (r::rs) acc =
      match Nat.ble (acc*r) cap with
      | true => scanProducts sorted cap visit rs acc && scanProducts sorted cap visit rs (acc*r)
      | false => match sorted with
                 | true => visit acc
                 | false => scanProducts sorted cap visit rs acc := rfl

theorem scanProducts_sound {sorted : Bool} (F : List ℕ) {cap acc : ℕ} {visit : ℕ → Bool}
    (ord : sorted = true → F.Pairwise (· ≤ ·))
    (h : scanProducts sorted cap visit F acc = true) {d : ℕ} (hd : d ∈ boundedProducts cap F acc) :
    visit d = true := by
  induction F generalizing acc with
  | nil =>
    simp only [boundedProducts,List.mem_singleton] at hd
    subst d; exact h
  | cons r rs ih =>
    have hrest (hs : sorted = true) := (List.pairwise_cons.mp (ord hs)).2
    cases he : Nat.ble (acc*r) cap with
    | true =>
      have hl := Nat.ble_eq.mp he
      simp only [scanProducts_cons,he,Bool.and_eq_true] at h
      simp only [boundedProducts,if_pos hl,List.mem_append] at hd
      exact hd.elim (ih hrest h.1) (ih hrest h.2)
    | false =>
      have hn : ¬acc*r ≤ cap := fun h => by have := Nat.ble_eq.mpr h; simp [he] at this
      simp only [boundedProducts,if_neg hn] at hd
      cases hs : sorted with
      | false =>
        apply ih hrest _ hd
        simpa only [scanProducts_cons,he,hs] using h
      | true =>
        have hbig (t : ℕ) (ht : t ∈ rs) : cap < acc*t := by
          have hm := Nat.mul_le_mul_left acc ((List.pairwise_cons.mp (ord hs)).1 t ht)
          omega
        rw [boundedProducts_over rs hbig, List.mem_singleton] at hd
        subst d
        simpa only [scanProducts_cons,he,hs] using h

def scanDoubles (cap : ℕ) (visit : ℕ → Bool) (u t : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih a =>
      match Nat.blt cap a with
      | true => true
      | false => visit a && ih (2*a)) t u

theorem scanDoubles_succ {cap visit u t} :
    scanDoubles cap visit u (t+1) =
    match Nat.blt cap u with
    | true => true
    | false => visit u && scanDoubles cap visit (2*u) t := rfl

theorem scanDoubles_eq {cap u t : ℕ} (visit : ℕ → Bool) :
    scanDoubles cap visit u t = (doubles cap u t).all visit := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    cases he : Nat.blt cap u with
    | true => simp [scanDoubles_succ,he,doubles,Nat.blt_eq.mp he]
    | false =>
      have hn : ¬cap<u := fun h => by have := Nat.blt_eq.mpr h; simp [he] at this
      simp [scanDoubles_succ,he,doubles,hn,ih]

def scanAbove (x K u : ℕ) (visit : ℕ → Bool) : Bool :=
  match Nat.blt (K+1) u with
  | true => true
  | false =>
    let j := if x+1 < u then 0 else ((x+1)/u).log2+1
    scanDoubles (K+1) visit (2^j*u) ((K+1).log2+1-j)

theorem scanAbove_eq (x K u : ℕ) (visit : ℕ → Bool) :
    scanAbove x K u visit = (aboveDoubles x K u).all visit := by
  cases he : Nat.blt (K+1) u with
  | true => simp [scanAbove,he,aboveDoubles,Nat.blt_eq.mp he]
  | false =>
    have hn : ¬K+1<u := fun h => by have := Nat.blt_eq.mpr h; simp [he] at this
    simp [scanAbove,he,aboveDoubles,hn,scanDoubles_eq]

def scanQuad (cap : ℕ) (visit : ℕ → Bool) (u t : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih a => match Nat.blt cap a with
                    | true => true
                    | false => visit a && ih (4*a)) t u

theorem scanQuad_eq {cap u t : ℕ} (visit : ℕ → Bool) :
    scanQuad cap visit u t = (quadValues cap u t).all visit := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    change (match Nat.blt cap u with
            | true => true | false => visit u && scanQuad cap visit (4*u) t) = _
    cases he : Nat.blt cap u <;> simp [he,quadValues,ih]

def scanOrdinary (x K u : ℕ) (visit : ℕ → Bool) : Bool :=
  match Nat.blt (K+1) u with
  | true => true
  | false =>
    let j := if Nat.blt (x+1) u then 0 else ((x+1)/u).log2+1
    let a := 2^j*u
    let first := if Nat.beq (a%3) 2 then a else 2*a
    scanQuad (K+1) visit first ((K+1).log2+1-j)

theorem scanOrdinary_eq (x K u : ℕ) (visit : ℕ → Bool) :
    scanOrdinary x K u visit = (ordinaryAbove x K u).all visit := by
  cases he : Nat.blt (K+1) u <;> simp [scanOrdinary,ordinaryAbove,he,scanQuad_eq]

def scanBlock (b x K v d : ℕ) (qseen : Bool) (visit : ℕ × ℕ → Bool) : Bool :=
  let u := 2*3^v*d
  if qseen || decide (v+1 ≤ b) then
    if Nat.beq v 0 then scanOrdinary x K u (fun y => visit (y-1,v))
    else scanAbove x K u (fun y => visit (y-1,v))
  else if x+1 < u && u ≤ K+1 && isFermatCand (u-1) then visit (u-1,v) else true

theorem scanBlock_eq (b x K v d : ℕ) (qseen : Bool) (visit : ℕ × ℕ → Bool) :
    scanBlock b x K v d qseen visit = (shiftBlock b x K v d qseen).all visit := by
  dsimp only [scanBlock,shiftBlock]
  split
  · split <;> simp [scanAbove_eq, scanOrdinary_eq, List.all_map, Function.comp_def]
  · split <;> simp

def scanRange (visit : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i ih => ih && visit i) n

theorem scanRange_sound {n : ℕ} {visit : ℕ → Bool} (h : scanRange visit n = true) :
    ∀ i < n, visit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    by_cases he : i = n
    · exact he ▸ hb
    · exact ih ha i (by omega)

def bindNatResult (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n

theorem bindNatResult_eq (n : ℕ) (f : ℕ → Bool) : bindNatResult n f = f n := by
  cases n <;> rfl

def freeAfter (p : ℕ) (xs : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [p] (fun a _ ih =>
    match Nat.beq ((p+1) % a) 0 with | true => ih | false => a :: ih) xs

theorem freeAfter_eq (p : ℕ) (xs : List ℕ) :
    freeAfter p xs = (xs.filter (fun i => !(decide (i ∣ p+1)))) ++ [p] := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change (match Nat.beq ((p+1)%a) 0 with
            | true => freeAfter p as | false => a :: freeAfter p as) = _
    cases he : Nat.beq ((p+1)%a) 0
    · have hn : ¬ a ∣ p+1 := fun h => by
        have := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)
        simp [he] at this
      simp [hn,ih]
    · have hy := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp he)
      simp [hy,ih]

def nextWith (factor : ℕ → ℕ) (s : State) (rec : State → Bool) (p v : ℕ) : Bool :=
  bindNatResult p fun q =>
    match keep factor s q with
    | false => true
    | true =>
      bindNatResult (s.num*(q+1)) fun num =>
      bindNatResult (s.den*q) fun den =>
      rec ⟨q, freeAfter q s.free, s.budget-v, num, den, s.qseen || isFermatCand q⟩

theorem nextWith_eq (factor : ℕ → ℕ) (s : State) (rec : State → Bool) (z : ℕ × ℕ) :
    nextWith factor s rec z.1 z.2 =
    match keep factor s z.1 with | false => true | true => rec (advance s z) := by
  simp only [nextWith,bindNatResult_eq,advance,freeAfter_eq]

def scanBranches (factor : ℕ → ℕ) (s : State) (k : ℕ) (rec : State → Bool) : Bool :=
  scanProducts (orderedFrom s.free 0) ((k+1)/2) (fun d =>
    bindNatResult d fun d =>
      scanRange (fun v => scanBlock s.budget s.cut k v d s.qseen (fun z =>
        nextWith factor s rec z.1 z.2)) (s.budget+1)) s.free 1

theorem scanBranches_sound {factor s k rec} (h : scanBranches factor s k rec = true) :
    ∀ t ∈ branches factor s k, rec t = true := by
  intro t ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hm,hkeep⟩ := List.mem_filter.mp hz
  obtain ⟨d,hd,hb⟩ := List.mem_flatMap.mp hm
  obtain ⟨v,hv,hsub⟩ := List.mem_flatMap.mp hb
  have hprod := scanProducts_sound _ (fun hs => (orderedFrom_spec _ hs).2) h hd
  rw [bindNatResult_eq] at hprod
  have hblock := scanRange_sound hprod v (List.mem_range.mp hv)
  rw [scanBlock_eq] at hblock
  have hc := List.all_eq_true.mp hblock z hsub
  change keep factor s z.1 = true at hkeep
  simpa only [nextWith_eq, hkeep] using hc

def walk (factor : ℕ → ℕ) (stop : State → Bool) (depth : ℕ) (s : State) : Bool :=
  Nat.rec (motive := fun _ => State → Bool) (fun t => stop t || above t)
    (fun _ ih t => stop t || above t ||
      (let k := threshold t
       adequate t k && (Nat.ble k t.cut || scanBranches factor t k ih))) depth s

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
      rcases Bool.or_eq_true_iff.mp cont with doneAlready | todo
      · intro P q0 C Q fit
        obtain ⟨p, hp, _, hle⟩ := least_below (divisors C) fit valid
        have hcut := fit.pref.cut p hp
        have hdone : threshold s ≤ s.cut := Nat.ble_eq.mp doneAlready
        omega
      · exact branch_sound factor valid (fun t ht => ih t (scanBranches_sound todo t ht))

def initial : State := ⟨3, [5, 11, 13, 17], 1, 263447396352, 146652250745, false⟩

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
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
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

private def factorBucketBlock0 (k : Nat) : Nat :=
  (if k < 2 then (if k < 1 then 0x140100c0114c0301c0100c01014030340700c05044030040b00c01100030040500c07004030140100c0101c030041500c01014030045c00c050480301c0100c0d02c030040500c01124030140100c0b034030041500c07014030041f00c0501c030042400c01130030040500c010bc030140100c010400302c0700c01014030040d00c05004030041100c07004030040500c0101c030141700c01038030040e00c0b0140301c0100c05040030040700c01034030040500c0103c030140b00c07004030041b00c010140302c2300c05038030342a00c010840301c0500c01040030140700c0102c030040f00c01014030042300c05004030041800c0101c030040500c0d07c030140100c010380301c0b00c01014030040700c050040302c1e00c01044030040500c07004030140100c0101c030349400c01014030044700c050040301c0d00c0b038030040500c0108c030140100c010c8030041600c07014030040b00c0501c030044f00c010500302c0500c01034030140100c01038030040700c01014030040f00c0502c030050000c07004030340500c0b01c030140100c01054030040d00c010140301c0100c05004030040700c012c8030040500c01060030140100c07004030040e00c01014030041200c05034030041100c0102c0301c0500c010c0030140700c0b050030040e00c01014030341400c05004030041600c0101c030040500c0103c030140100c010ac0301c0100c01014030040700c05044030041400c0d048030040500c0702c030140100c0101c030041d00c0b014030041e00c050040301c0100c0107c030040500c01128030140b00c01098030041000c070140302c0d00c0501c030041000c01070030040500c0103c030140100c0102c030040700c0d014030045000c05004030042b00c07034030040500c0101c030141500c01040030040b00c010140301c0100c050380302c0700c010b4030040500c01044030140d00c07004030040e00c01014030041b00c05004030045800c0b04c0301c0500c0d050030140700c0106c030041100c01014030040b00c05004030041200c0101c0302c0500c010a8030140e00c0110c0301c0100c01014030040700c0502c030040d00c01088030040500c07004030140100c0101c030042c00c01014030041000c050040301c0b00c01038030040500c01034030140100c01064030041400c07014030041900c0501c030045200c0102c030340500c01054030140100c0b0a8030040700c01014030043600c05004030041200c07004030040500c0101c030141400c0d0800302c0e00c010140301c0100c05034030040700c0107c030040500c0102c030140e00c07004030043600c0b014030342300c05004030043b00c010500301c0500c01038030140700c010cc030044200c010140302c0f00c05004030040f00c0d01c030040500c01060030141000c0102c0301c0100c01014030040700c05004030045200c0108c030040500c07004030140100c0101c030040b00c01014030040d00c050440301c0100c0104c030040500c01068030140100c01040030041d00c07014030041000c0501c030040f00c0b034030040500c01058030140100c01064030040700c01014030040b00c0503c030342000c070040302c0500c0101c030140d00c010c4030041200c010140301c0100c0502c030040700c010d0030040500c0b038030140100c07004030045f00c01014030043a00c05004030040b00c010540301c0500c010a8030140700c01074030341000c01014030041300c05004030040d00c0101c030040500c01070030140100c0b0380301c0100c01014030040700c05004030041500c01050030040500c07034030141200c0101c0302c0f00c01014030041600c050040301c0100c010ac030340500c0102c030140100c010b8030040d00c07014030040f00c0501c030043000c0108c030040500c01138030140b00c0d038030040700c010140302c4300c05034030041800c07004030040500c0101c030141000c0102c030041b00c010140301c0100c05004030040700c010cc030040500c01158030141500c07004030040b00c01014030041a00c050380302c1800c0d04c0301c0500c01044030140700c01034030040e00c01014030041000c05004030041600c0b01c030040500c010ac030140100c0103c0301c0100c01014030040700c05004030041000c010600302c0500c07004030141200c0101c030041200c0d014030041000c0502c0301c0100c01034030040500c0b074030140100c01190030041f00c07014030042000c0501c030340b00c01054030040500c01060030140d00c0103c030040700c01014030041300c05038030040e00c0702c030040500c0d01c030140100c0b04c030048b00c010140301c0100c05004030040700c0103c030040500c01040030140100c070040302c4000c01014030041000c05004030040d00c010540301c0500c0102c030140700c0105c030041400c0b014030044400c05004030041100c0101c030040500c01034030140b00c010400301c0100c010140302c0700c05004030040f00c01094030340500c07004030140100c0101c030040d00c01014030041100c050040301c0100c01038030040500c01054030140e00c0d058030040b00c07014030043100c0501c0302c0e00c010c4030040500c010ac030140100c01038030040700c01014030341700c05004030048600c07004030040500c0101c030140100c01098030043500c010140301c0b00c05004030040700c0d0040302c0500c01040030140100c07034030040f00c01014030042800c0502c030041e00c010600301c0500c0b09c030140700c010c4030040e00c01014030040d00c05004030040b00c0101c030040500c01058030140100c010540301c0100c0d014030040700c05004030041800c0102c030040500c07004030140100c0b01c030043000c01014030041000c050e80301c0100c01040030040500c0105c030140d00c010380302c0f00c07014030041900c0501c030041300c0103c030040500c0d02c030140100c010c8030040700c0b014030046100c05004030043700c07004030040500c0101c030140b00c01088030341500c010140301c0100c05004030040700c01054030040500c0103c030143900c0702c030042800c01014030041d00c05004030042b00c010840301c0500c01034030140700c01050030040b00c01014030041a00c050040302c3f00c0101c030340500c01040030140100c0107c0301c0d00c01014030040700c05004030041b00c0b054030040500c07004030140100c0d01c030040f00c01014030040b00c050340301c0100c0104c0302c0500c0108c030140100c01094030041000c07014030343200c0501c030041e00c0103c030040500c0b08c030140100c01038030040700c01014030042300c05004030040b00c07004030040500c0101c030140100c01034030041500c010140301c0100c05004030040700c0102c030040500c01004030140100c07004030041200c01014030040d00c05058030043400c011000301c0500c01094030140700c011940302c1500c0d014030041800c05004030041900c0101c030040500c0102c030141800c0104c0301c0100c0b014030040700c05004030340f00c01050030040500c07004030140b00c0101c030040e00c010140302c3f00c050040301c0100c01038030040500c0d054030140100c0102c030040e00c0701403004bc00c0501c030042200c01038030040500c01040030140100c0105c030340700c01014030041f00c050040302c0d00c07004030040500c0101c030140100c01038030042800c010140301c0100c05004030040700c0b004030040500c01034030141000c07004030041000c01014030040b00c05004030040e00c010600301c0500c0107c030140700c01074030040d00c01014030049c00c0502c030041100c0101c030040500c0b044030140e00c0d0940301c0100c01014030040700c05034030040b00c01004030040500c07004030140100c0101c030041300c01014030341200c050380301c0100c0102c030040500c011b0030140100c0b094030041e00c07014030041a00c0501c030043d00c0d03c030040500c01058030140100c010340302c0700c01014030040e00c05004030041100c07004030040500c0101c030140100c010d0030040e00c0b0140301c0d00c05004030040700c0107c030040500c01150030140b00c07004030040e00c0d0140302c3600c05004030041d00c010340301c0500c01054030140700c0102c030040f00c01014030041000c05004030341c00c0101c030040500c01038030140d00c011580301c0b00c01014030040700c050380302c1000c01104030040500c07004030140100c0101c030042100c01014030042000c050040301c0100c0b040030040500c01040030140100c01090030341f00c07014030040b00c0501c030040d00c010400302c0500c01078030140100c0105c030040700c01014030040f00c0502c030043100c07004030040500c0b01c030140100c01080030041200c010140301c0100c0503c030040700c01068030340500c01004030140100c07004030040d00c01014030043900c05004030041100c0102c0301c0500c010a8030140700c0b218030041400c01014030041400c05034030046f00c0101c030040500c0115c030140100c010400301c0100c01014030340700c05038030041000c01048030040500c0702c030140100c0101c030041a00c0b014030041900c050040301c0100c0d078030040500c01090030140b00c01034030043a00c070140302c6300c0501c030041c00c01080030040500c01100030140100c0102c030040700c01014030040d00c05004030041a00c07004030040500c0101c030141300c01050030040b00c0d0140301c0100c050040302c0700c01034030040500c01050030140100c07004030042d00c01014030041800c05004030347200c0b0740301c0500c01038030140700c01038030041000c01014030040b00c05004030041100c0101c0302c0500c0d044030140100c010800301c0100c01014030040700c0502c030041200c0104c030040500c07004030140100c0101c030340e00c01014030041500c050040301c0b00c0103c030040500c01060030140100c01038030041500c07014030041b00c0501c030041500c0102c030040500c01034030140100c0b0c8030040700c01014030040f00c0505c030041b00c07004030340500c0101c030140100c010380302c0d00c010140301c0100c05004030040700c0103c030040500c0102c030140f00c07004030040f00c0b014030041f00c05034030040e00c010480301c0500c01038030140700c0103c030040e00c010140302c1100c05004030042400c0101c030040500c0109c030140100c0102c0301c0100c01014030040700c05004030040e00c0d004030040500c07004030140100c0101c030040b00c01014030042200c050040301c0100c01038030040500c01054030140100c0108803004e100c07014030040d00c0501c030040f00c0b0c8030040500c01004030140100c01088030040700c0d014030040b00c05004030040e00c070340302c0500c0101c030140e00c0105003 else 0x40500c01064030140100c0103c030340700c01014030045900c05004030040d00c0702c030040500c0101c030140100c0b184030043e00c010140301c0100c05004030040700c010c4030040500c01034030140100c070040302c2500c01014030041500c05004030040e00c010380301c0500c0102c030140700c010a4030040d00c0b014030043000c05004030041900c0101c030040500c01048030140b00c0d0540301c0100c010140302c0700c05034030041900c01054030040500c07004030140100c0101c030045000c01014030340f00c050040301c0100c01038030040500c01044030140100c01038030040b00c07014030041a00c0501c0302c1200c0d03c030040500c01050030140100c01034030040700c01014030041000c05004030041500c07004030040500c0101c030140100c01084030041000c010140301c0b00c05060030040700c010cc0302c0500c01038030140100c07004030041e00c0d014030041400c0502c030041000c010340301c0500c0b058030140700c01038030040e00c01014030042200c05004030340b00c0101c030040500c0104c030140d00c011a40301c0100c01014030040700c05040030040f00c0102c030040500c07004030140100c0b01c030045500c01014030041300c050040301c0100c0103c030040500c012e4030140100c010780302c5c00c07014030042700c0501c030040d00c01184030040500c0102c030140100c010b4030040700c0b014030043b00c05004030041000c07004030040500c0101c030140b00c010e4030040f00c010140301c0100c05004030040700c01044030340500c0106c030141000c0702c030040d00c01014030041300c05004030048a00c010540301c0500c01060030140700c0d144030040b00c01014030041100c050340302c5a00c0101c030040500c01038030140100c010380301c0100c01014030340700c05004030041400c0b078030040500c07004030140100c0101c030040f00c01014030040b00c050380301c0100c0d03c0302c0500c01074030140100c01034030041200c07014030042800c0501c030046100c01038030040500c0b040030140100c0107c030040700c01014030040d00c05050030040b00c07004030040500c0101c030140100c0103c030047000c0d0140301c0100c05004030040700c0102c030040500c0108c030141100c07004030041200c01014030043600c05004030343500c011300301c0500c010a4030140700c0113c0302c1500c01014030044700c05004030040e00c0101c030040500c0d02c030141300c0103c0301c0100c0b014030040700c05038030041f00c010cc030040500c07004030140b00c0101c030341200c010140302c1600c050040301c0d00c010d0030040500c01038030140f00c0102c030048000c07014030042700c0501c030040100c01048030040500c01034030140100c0107c030040700c01014030040e00c0503c0302c3400c07004030340500c0101c030140100c0109c030040d00c010140301c0100c05038030040700c0b088030040500c0103c030141500c07004030041b00c01014030040b00c05034030046300c010500301c0500c0104c030140700c01074030040e00c01014030341a00c0502c030041000c0101c030040500c0b040030140100c010400301c0100c01014030040700c05048030040b00c0d06c030040500c07004030140100c0101c030041500c01014030043d00c0505c0301c0100c0102c030040500c01044030140100c0b03c030041900c07014030040d00c0501c030042a00c01038030040500c010a0030140100c012080302c0700c0d014030041000c05004030043f00c07034030040500c0101c030140100c01048030040e00c0b0140301c0100c05004030340700c01044030040500c014a0030140b00c07004030046300c010140302c1400c05004030041000c010500301c0500c0d05c030140700c0102c030042500c01014030040e00c05004030041f00c0101c030040500c01038030140100c010bc0301c0b00c01014030040700c050540302c0d00c0104c030040500c07004030140100c0101c030041500c01014030042200c050040301c0100c0b158030040500c01034030140100c01040030040e00c07014030040b00c0501c030041200c010a80302c0500c0103c030140100c0108c030040700c01014030041600c0502c030040f00c07004030040500c0b01c030140f00c0d0ec030040e00c010140301c0100c05034030040700c010fc030040500c01138030140100c07004030041000c01014030342300c0505c030043d00c0102c0301c0500c01054030140700c0b204030041000c01014030040e00c05004030041500c0d01c030040500c01038030140100c010340301c0100c01014030040700c05040030043200c01168030040500c0702c030140100c0101c030041300c0b014030040d00c050040301c0100c01050030040500c01044030140b00c0103c030041100c070140302c3400c0501c030041600c01034030040500c01038030140100c0102c030040700c01014030041900c05004030341000c07004030040500c0101c030140d00c01044030040b00c010140301c0100c050440302c0700c01130030040500c0d094030140100c07004030041300c01014030041300c05004030041000c0b0e40301c0500c01040030140700c010f0030341000c01014030040b00c05004030040d00c0101c0302c0500c01080030140100c010d40301c0100c01014030040700c0502c030041900c0104c030040500c07034030141000c0101c030040e00c01014030042700c050380301c0b00c0103c030340500c0112c030140100c01044030040d00c07014030040e00c0501c030041a00c0102c030040500c0113c030140100c0b06c030040700c01014030041600c05034030042300c07004030040500c0101c030140e00c010380302c5700c010140301c0100c05004030040700c01058030040500c0102c030140100c07004030040f00c0b014030040f00c05038030044800c0d1600301c0500c0103c030140700c01034030041000c010140302c6d00c05004030048600c0101c030040500c0105c030140100c0102c0301c0100c01014030040700c05004030045300c0103c030040500c07004030140e00c0101c030040b00c0d014030043800c0504c0301c0100c01034030040500c01058030140e00c01038030047d00c07014030047200c0501c030341700c0b13c030040500c01150030140d00c01050030040700c01014030040b00c05004030041000c070040302c0500c0d01c030143000c0106c030041400c010140301c0100c0502c030040700c01078030040500c0b07c030141600c07004030342200c01014030045b00c05004030040b00c010440301c0500c01120030140700c01060030041c00c01014030045000c05004030041000c0101c030040500c01034030140100c0b1400301c0100c01014030040700c05004030040f00c0107c030340500c07004030140100c0101c0302c0d00c01014030044a00c050040301c0100c010f4030040500c0102c030140100c0d0cc030049000c07014030041200c0501c030046200c01038030040500c012b4030140b00c01068030040700c010140302c2400c05004030041d00c07004030040500c0101c030140100c0102c030040f00c010140301c0100c05004030040700c0d064030040500c01090030140f00c07034030040b00c01014030042400c050040302c0f00c010480301c0500c01078030140700c010f0030040e00c01014030040d00c05004030041200c0b01c030040500c01140030140100c010b80301c0100c0d014030040700c05004030040e00c010340302c0500c07004030140100c0101c030041100c01014030044000c0502c0301c0100c01128030040500c0b040030140d00c010c0030041f00c07014030045e00c0501c030040b00c01050030040500c0d110030140100c0107c030040700c01014030041200c05004030040f00c0702c030040500c0101c030140100c0b06c030341300c010140301c0100c05048030040700c01048030040500c01078030141000c070040302c1b00c01014030042000c05004030045500c010640301c0500c0102c030140700c0108c030045400c0b014030041500c05004030041100c0101c030340500c01038030140b00c010dc0301c0d00c010140302c0700c05004030041400c01048030040500c07004030140100c0d01c030042900c01014030045100c050340301c0100c0103c030040500c01068030140100c01040030040b00c07014030341e00c0501c0302c2000c01088030040500c0103c030140100c01058030040700c01014030040e00c05050030040e00c07004030040500c0101c030140100c01034030040100c010140301c0b00c05004030040700c010480302c0500c01130030140100c07004030040e00c01014030040d00c0502c030041a00c010400301c0500c0b108030140700c010d0030044200c0d014030043300c05004030040b00c0101c030040500c01054030140100c011a40301c0100c01014030040700c05004030343000c0102c030040500c07004030140d00c0b01c030046000c01014030042600c050400301c0100c01048030040500c0d188030141500c010d40302c2a00c07014030041200c0501c030041200c0103c030040500c0102c030140100c01038030340700c0b014030041100c05038030040d00c07004030040500c0101c030140b00c0108c030041e00c010140301c0100c05004030040700c01068030040500c01034030140e00c0702c030041700c01014030041f00c05004030041700c0105c0301c0500c01058030140700c01054030040b00c01014030041400c050040302c2700c0101c030040500c0103c030140100c0d0980301c0100c01014030040700c05034030041800c0b054030040500c07004030140f00c0101c030043400c01014030340b00c050040301c0100c011800302c0500c01110030140100c0105c030041100c07014030041400c0501c030040f00c0d03c030040500c0b044030140100c01034030040700c01014030041000c05040030040b00c07004030040500c0101c030140100c01054030041c00c010140301c0d00c05004030040700c0102c030040500c010e4030141100c07004030041200c0d014030041800c05004030040f00c010340301c0500c0104c030140700c0110c0302c1000c01014030045400c05004030341000c0101c030040500c0102c030140d00c010e80301c0100c0b014030040700c05004030043100c01064030040500c07004030140b00c0101c030041900c010140302c1700c050500301c0100c01070030040500c0106c030140100c0102c030341c00c07014030043700c0501c030040d00c0103c030040500c0108c030140100c0103c030040700c01014030041d00c050040302c1200c07004030040500c0101c030141000c01038030040f00c010140301c0100c05038030040700c0b08c030340500c01088030141400c07004030040d00c01014030040b00c05004030041100c0104c0301c0500c01048030140700c0d0f0030040f00c01014030041000c0502c030040e00c0101c030040500c0b03c03) else (if k < 3 then 0x41100c0102c0301c0500c01050030140700c0b0cc030042900c01014030040d00c05004030041a00c0101c030040500c01040030140100c010ac0301c0100c0d014030040700c0503c030042100c01034030040500c0702c030140100c0101c030048400c0b014030041300c050040301c0100c01038030040500c01384030140b00c01054030041d00c070140302c2f00c0501c030042b00c01038030040500c0d0a4030140100c0102c030040700c01014030040e00c05004030040e00c07004030040500c0101c030140100c010d4030340b00c010140301c0100c050040302c0700c01300030040500c0105c030141500c07004030041200c01014030041e00c05004030041b00c0b0040301c0500c01034030140700c01038030040e00c01014030040b00c05004030040f00c0101c0302c0500c01064030141200c010540301c0d00c01014030040700c0502c030042100c01038030040500c07004030140100c0d01c030043900c01014030041600c050340301c0b00c01038030040500c01164030140100c01060030043d00c07014030342b00c0501c030045e00c0102c030040500c01038030140100c0b1a4030040700c01014030042200c0504003004ca00c07004030040500c0101c030140e00c010340302c1200c010140301c0100c05004030040700c01080030040500c0102c030140100c07004030040f00c0b014030040d00c05004030041400c011d80301c0500c0104c030140700c01078030041300c0d0140302c5900c05004030044100c0101c030040500c010a8030140e00c0102c0301c0100c01014030040700c05004030341800c01054030040500c07004030140d00c0101c030040b00c01014030041000c051080301c0100c01038030040500c0d038030140100c01294030043e00c07014030040e00c0501c030042000c0b0ec030040500c0104c030140100c010a0030340700c01014030040b00c05098030040d00c070040302c0500c0101c030140100c01038030043a00c010140301c0100c0502c030040700c01038030040500c0b034030141000c07004030042000c01014030041900c05004030040b00c0104c0301c0500c01210030140700c01174030040d00c01014030041800c05004030040e00c0101c030040500c0114c030140100c0b1280301c0100c01014030040700c05034030040f00c0103c030040500c07004030140100c0101c0302c0e00c0101403034ca00c050040301c0100c0107c030040500c0102c030140100c01060030043600c07014030047f00c0501c030040f00c0d054030040500c0103c030140b00c01034030040700c010140302c3d00c05004030041800c07004030040500c0101c030140100c0102c030041100c010140301c0d00c05004030040700c0105c030040500c01050030140100c07004030040b00c0d014030042900c050040302c1000c010340301c0500c01178030140700c01038030041700c01014030040e00c05004030342200c0b01c030040500c0108c030140d00c010400301c0100c01014030040700c05048030041400c011b00302c0500c07004030140100c0101c030042100c01014030044900c0502c0301c0100c01044030040500c0b058030140100c01138030341500c07014030041c00c0501c030040b00c01038030040500c01078030140100c0103c030040700c01014030041600c05004030044000c0702c030040500c0101c030140e00c0b050030041800c010140301c0100c05038030040700c01060030340500c010b4030141000c070040302c0d00c01014030040e00c05004030041500c010380301c0500c0102c030140700c0d060030041000c0b014030040f00c05034030042b00c0101c030040500c01038030140b00c010600301c0100c010140302c0700c05004030041c00c010f8030040500c07004030140100c0101c030041000c01014030042400c050040301c0100c0d048030040500c01048030141000c01034030040b00c07014030041700c0501c0302c1200c01038030040500c01040030140100c010e4030040700c01014030040d00c05004030043d00c07004030040500c0101c030140e00c01038030041a00c0d0140301c0b00c05004030040700c010340302c0500c01060030141200c07004030045900c01014030043c00c0502c030340f00c010580301c0500c0b0bc030140700c0103c030040e00c01014030047600c05004030040b00c0101c030040500c0d03c030140100c010bc0301c0100c01014030040700c0503c030040e00c0102c030040500c07004030140100c0b01c030341100c01014030042d00c050380301c0d00c01044030040500c01104030140100c011440302c7b00c07014030051d00c0501c030040e00c01038030040500c0102c030140100c01060030040700c0b014030040f00c05004030042400c07004030340500c0101c030140b00c01038030040d00c010140301c0100c05004030040700c0121c030040500c0110c030140100c0702c030048600c01014030041000c05034030041000c010400301c0500c0106c030140700c010cc030040b00c01014030341400c050040302c1300c0101c030040500c01060030140e00c0105c0301c0100c01014030040700c05004030040e00c0b068030040500c07004030140e00c0101c030041b00c01014030040b00c050040301c0100c010980302c0500c01280030140100c01044030040e00c07014030040d00c0501c030041000c010e0030040500c0b1ec030140100c01038030040700c0d014030041300c05004030040b00c07034030040500c0101c030140100c01038030042100c010140301c0100c05004030340700c0102c030040500c01094030140d00c07004030048200c01014030040f00c05004030041900c010440301c0500c0d040030140700c010900302c0e00c01014030042400c05004030041000c0101c030040500c0102c030141700c010c80301c0100c0b014030040700c05004030040d00c01104030040500c07004030140b00c0101c030043c00c010140302c8100c050040301c0100c01378030040500c01034030140100c0102c030046200c07014030041000c0501c030041300c0103c030340500c01104030140100c0104c030040700c01014030042e00c050380302c6300c07004030040500c0101c030141100c0d0a803004ad00c010140301c0100c05034030040700c0b054030040500c01080030140100c07004030041000c01014030340b00c05004030043500c010ec0301c0500c010c0030140700c01048030040e00c01014030041500c0502c03004e600c0d01c030040500c0b0cc030141800c010340301c0100c01014030040700c05038030040b00c01040030040500c07004030140100c0101c030048f00c01014030040d00c050040301c0100c0102c030040500c01234030140100c0b134030041400c07014030040f00c0501c030043600c01034030040500c0106c030140100c0103c0302c0700c01014030041300c05054030341700c07004030040500c0101c030140d00c0118c030041100c0b0140301c0100c0503c030040700c01068030040500c0d07c030140b00c07004030040e00c010140302c1200c05004030041e00c011980301c0500c0125c030140700c0102c030341100c01014030045300c05004030040d00c0101c030040500c01044030140100c010500301c0b00c01014030040700c050040302c1400c01074030040500c07034030140100c0101c030042000c01014030040100c050040301c0100c0b138030340500c01038030140100c01040030040d00c07014030040b00c0501c030043000c012c40302c0500c01040030140100c0d064030040700c01014030041f00c0502c030040e00c07004030040500c0b01c030140f00c011d0030040f00c010140301c0100c05004030040700c01068030040500c0105c030140100c07004030041c00c01014030043800c05004030042a00c0d02c0301c0500c010a4030140700c0b034030042300c01014030041d00c05004030040f00c0101c030040500c01038030140100c010640301c0100c01014030040700c05004030042000c0103c030040500c0702c030140100c0101c030041500c0b014030041800c050380301c0100c01034030040500c01084030140b00c01038030040f00c070140302c1100c0501c030341200c01048030040500c01090030140d00c0102c030040700c01014030041100c05004030042c00c07004030040500c0d01c030140100c01038030040b00c010140301c0100c050040302c0700c0103c030040500c010d0030140e00c07004030341700c01014030040f00c05004030040d00c0b1480301c0500c01064030140700c01040030043900c01014030040b00c05004030041000c0101c0302c0500c01034030140100c010480301c0100c01014030040700c0502c030041300c010c8030340500c07004030140100c0101c030040d00c01014030040f00c0507c0301c0b00c0111c030040500c01194030140100c0d04c030041d00c07014030041000c0501c030042300c0102c030040500c0104c030140100c0b060030040700c01014030340e00c05004030043700c07004030040500c0101c030141600c010380302c1200c010140301c0100c05004030040700c0d158030040500c0102c030140e00c07034030041500c0b014030041800c05004030043d00c0105c0301c0500c0106c030140700c01090030040e00c010140302c0d00c05004030045300c0101c030040500c01038030140100c0102c0301c0100c0d014030040700c05004030042300c01034030040500c07004030140100c0101c030040b00c01014030041a00c050380301c0100c010f8030040500c01088030140d00c01190030041700c07014030040f00c0501c030041600c0b0a0030040500c0d050030140100c0108c030040700c01014030040b00c05044030042300c070040302c0500c0101c030140f00c0105c030342e00c010140301c0100c0502c030040700c01044030040500c0b0b4030141200c07004030040e00c01014030043100c05004030040b00c0105c0301c0500c01034030140700c01084030041700c01014030041200c05004030043700c0101c030340500c01040030140100c0b06c0301c0d00c01014030040700c05004030042a00c01064030040500c07004030140100c0d01c0302c1200c01014030040f00c050340301c0100c0103c030040500c0102c030140100c010dc030041800c07014030340100c0501c030047d00c0114c030040500c01048030140b00c01044030040700c010140302c1300c05040030043500c07004030040500c0101c030141300c0102c030043100c010140301c0100c05004030040700c010a8030040500c01100030140100c07004030040b00c01014030040d00c050040302c1a00c010fc0301c0500c01038030140700c01194030041500c0d014030042b00c05004030042500c0b01c030040500c0109c030140f00c010380301c0100c01014030040700c05004030340e00c010440302c0500c07004030140d00c0101c030042400c01014030041100c0502c0301c0100c01038030040500c0b0ac030140100c0105c030041400c07014030043400c0501c030040b00c0103803 else (if k < 4 then 0x4a400c050040301c0100c01038030340500c01044030140100c0129c0302c0d00c07014030041d00c0501c030049800c0105c030040500c0102c030140100c0d03c030040700c0b014030041300c05034030043800c07004030040500c0101c030140b00c012dc030041600c010140301c0100c05004030040700c01508030040500c010a8030140100c0702c030040e00c01014030041f00c05004030044400c0d03c0301c0500c010a0030140700c01034030040b00c01014030042500c050040302c3f00c0101c030040500c01044030140100c011640301c0100c01014030040700c05040030040f00c0b07c030040500c07004030140100c0101c030045700c0d014030040b00c050040301c0100c010340302c0500c010a4030142000c01088030040f00c07014030041f00c0501c030341500c01058030040500c0b04c030140d00c0103c030040700c01014030041700c050fc030040b00c07004030040500c0d01c030140100c01120030042000c010140301c0100c05004030040700c0102c030040500c011dc030140e00c07004030343600c01014030043300c05004030040d00c010380301c0500c010bc030140700c011980302c2600c01014030041c00c05004030040e00c0101c030040500c0102c030141100c0112c0301c0100c0b014030040700c05044030041000c010dc030340500c07004030140b00c0101c030040d00c010140302c0e00c050040301c0100c01040030040500c011c4030140e00c0d02c030041b00c07014030043700c0501c03004b700c0105c030040500c0108c030140100c01078030040700c0101403034f200c050600302c1100c07004030040500c0101c030140100c01064030041b00c010140301c0100c05004030040700c0b04c030040500c010d8030141000c07034030043800c01014030040b00c05004030044000c010400301c0500c01070030140700c01040030040e00c01014030040d00c0502c030041f00c0101c030040500c0b128030140100c010800301c0100c0d014030040700c0503c030040b00c01034030040500c07004030140100c0101c030045a00c01014030040f00c050380301c0100c0102c030040500c01004030140d00c0b044030040e00c07014030040f00c0501c030042b00c011e4030040500c0d0c8030140100c010380302c0700c01014030042900c05038030041a00c07004030040500c0101c030140100c01040030341900c0b0140301c0100c05004030040700c010cc030040500c0103c030140b00c07004030040f00c010140302c1f00c05004030040e00c010380301c0500c01034030140700c0102c030042700c01014030044900c05004030042100c0101c030340500c01090030141000c010500301c0b00c01014030040700c050380302c1800c01040030040500c07004030140100c0d01c030041400c01014030041c00c050340301c0100c0b044030040500c01038030140100c010f8030044200c07014030340b00c0501c030041f00c010480302c0500c01038030140100c01050030040700c01014030040e00c0502c030042600c07004030040500c0b01c030140e00c01034030041300c010140301c0100c05004030040700c0103c030040500c010c0030140100c07004030041100c01014030040d00c05004030047200c0102c0301c0500c010ec030140700c0b0fc03004da00c0d014030043800c05004030041700c0101c030040500c01094030140100c010480301c0100c01014030040700c05004030340e00c01204030040500c0702c030140d00c0101c030044800c0b014030046b00c050400301c0100c01048030040500c0d218030140b00c01040030040e00c070140302c0f00c0501c030044900c0103c030040500c0103c030140100c0102c030340700c01014030045000c05004030040d00c07004030040500c0101c030140100c010b8030040b00c010140301c0100c050040302c0700c01038030040500c01034030140f00c07004030047400c01014030049500c05004030041300c0b0740301c0500c010e4030140700c0108c030040d00c01014030040b00c05004030040f00c0101c0302c0500c01278030140e00c0d0800301c0100c01014030040700c0502c030040e00c0112c030040500c07004030140e00c0101c030041f00c01014030342f00c050040301c0b00c01044030040500c01270030140100c010a0030041000c07014030045700c0501c030042400c0d02c030040500c01080030140100c0b034030040700c01014030042b00c0504c030041d00c07004030040500c0101c030140100c010f80302c0100c010140301c0d00c05004030040700c0103c030040500c0102c030140100c07004030041a00c0b014030042900c05050030043100c010340301c0500c010d8030140700c01038030041b00c010140302c1400c05004030342d00c0101c030040500c010ac030140d00c0102c0301c0100c01014030040700c05004030040e00c010c4030040500c07004030140100c0101c030040b00c01014030041f00c050c00301c0100c01188030040500c01070030140100c01054030342400c07014030046c00c0501c030040d00c0b088030040500c01184030140100c01298030040700c01014030040b00c05004030042d00c070040302c0500c0101c030140100c01064030043200c010140301c0100c0502c030040700c01134030340500c0b04c030140100c07004030040d00c01014030042d00c05004030040b00c010380301c0500c01048030140700c0d160030041000c01014030040f00c05034030040e00c0101c030040500c01050030140e00c0b3640301c0100c01014030340700c05004030041100c01050030040500c07004030140100c0101c0302c8900c01014030041700c050040301c0100c0d150030040500c0102c030140100c01034030041000c07014030042200c0501c030048c00c01264030040500c01094030140b00c01044030040700c010140302c0d00c05004030043f00c07004030040500c0101c030140100c0102c030048e00c0d0140301c0100c05004030040700c01034030040500c01068030140100c07004030040b00c01014030056f00c050040302c8c00c010740301c0500c01044030140700c01454030041100c01014030044f00c05004030043a00c0b01c030040500c0d088030140100c0105c0301c0100c01014030040700c05044030041300c0106c0302c0500c07004030140100c0101c03034cb00c01014030045600c0502c0301c0d00c01038030040500c0b1dc030140f00c010b003004da00c07014030041b00c0501c030040b00c0104c030040500c01034030140100c01084030040700c01014030046400c05004030041c00c0702c030340500c0101c030141000c0b304030040d00c010140301c0100c05004030040700c01038030040500c01044030140100c070040302c0e00c01014030042100c05034030048d00c012d40301c0500c0102c030140700c0112c030041000c0b014030341400c05004030042800c0101c030040500c0116c030140b00c010440301c0100c010140302c0700c0500403004ef00c0d1c8030040500c07004030140100c0101c030050b00c01014030042f00c050040301c0100c01070030040500c01038030140100c0109c030040b00c07014030040d00c0501c0302c1c00c01038030040500c01274030140100c0104c030040700c0d014030041500c05004030040f00c07034030040500c0101c030140100c0103c030042b00c010140301c0b00c05038030340700c010d40302c0500c01118030140d00c07004030040e00c01014030041800c0502c030040f00c010380301c0500c0b120030140700c01100030045f00c01014030044f00c05004030040b00c0101c030040500c010b4030140100c010840301c0100c01014030040700c05054030040d00c0102c030040500c07004030140f00c0b01c030044200c01014030041000c050040301c0100c01054030040500c01034030140100c010600302c0f00c07014030048800c0501c030044800c01140030340500c0102c030140100c01064030040700c0b014030040e00c05040030041100c07004030040500c0101c030140b00c0d054030041900c010140301c0100c05034030040700c01100030040500c01078030140e00c0702c030041000c01014030341300c05004030043300c010a00301c0500c010f4030140700c010e8030040b00c01014030041100c050040302c4f00c0d01c030040500c0104c030141000c010340301c0100c01014030040700c05004030047300c0b0dc030040500c07004030140100c0101c030043600c01014030040b00c050380301c0100c010480302c0500c01090030140100c0103c030051200c07014030043f00c0501c030045b00c01034030040500c0b05c030140100c01164030040700c01014030043700c0511c030340b00c07004030040500c0101c030140d00c01038030049c00c010140301c0100c05004030040700c0102c030040500c0d1f0030141000c07004030041000c01014030042600c05004030042200c012ac0301c0500c01060030140700c010580302c3d00c01014030041200c05004030040d00c0101c030040500c0102c030142300c011d80301c0100c0b014030040700c05004030041000c01058030040500c07034030140b00c0101c030042600c010140302c1100c050040301c0100c01048030340500c010a0030140100c0102c030040d00c07014030040e00c0501c030041500c01058030040500c010c8030140100c0d0b8030040700c01014030041700c050340302c1a00c07004030040500c0101c030140100c010b8030041c00c010140301c0100c05004030040700c0b050030040500c01038030140100c07004030043800c01014030040b00c05004030042b00c0d03c0301c0500c0105c030140700c01034030040f00c01014030046200c0502c030044000c0101c030040500c0b048030140100c010ac0301c0100c01014030040700c05040030040b00c01060030040500c07004030140100c0101c030040f00c0d014030044a00c050040301c0100c0102c030040500c01040030140f00c0b158030040e00c07014030041500c0501c030341800c01040030040500c0116c030140d00c010580302c0700c0101403004d200c05040030040e00c07004030040500c0d01c030140100c011c8030042800c0b0140301c0100c05004030040700c010a0030040500c01038030140b00c07004030342000c010140302c7500c05004030040d00c010400301c0500c011b0030140700c0102c030041000c01014030041300c05004030042500c0101c030040500c01034030140e00c010700301c0b00c01014030040700c050040302c3800c0107c030340500c07004030140100c0101c030040d00c01014030041900c050400301c0100c0b05c030040500c01058030140100c0d0b8030043700c07014030040b00c0501c030041900c010380302c0500c01038030140100c0107c030040700c01014030342700c0502c030041200c07004030040500c0b01c030140100c01040030040f00c010140301c0100c05004030040700c0d1c0030040500c010b4030140100c07034030041500c01014030042200c0500403 else 0x103c030040500c07004030140b00c0d01c030041500c010140302c2b00c050340301c0100c010ac030040500c0116c030140100c0102c030040e00c07014030341100c0501c030040e00c01114030040500c0105c030140100c0105c030040700c01014030045100c050040302c4b00c07004030040500c0101c030141900c01034030042200c010140301c0100c05038030040700c0b080030040500c0113c030140100c07004030042200c01014030040b00c05004030042100c010e40301c0500c010b0030140700c01058030040e00c0d014030047700c0502c030040f00c0101c030040500c0b060030140100c010840301c0100c01014030040700c05044030340b00c01058030040500c07004030140d00c0101c030041500c01014030041100c050040301c0100c0102c030040500c0d0a8030140100c0b190030041e00c07014030042600c0501c030041700c01074030040500c01044030140100c010500302c0700c01014030041100c05044030040d00c07004030040500c0101c030140e00c0106c030044b00c0b0140301c0100c05004030040700c01444030040500c01034030140b00c07004030041200c010140302c3400c05004030041600c010700301c0500c01104030140700c0102c030040d00c01014030063d00c05004030041d00c0101c030040500c010a4030140f00c0d0400301c0b00c01014030040700c050340302c8800c01038030040500c07004030140100c0101c030041800c01014030341100c050040301c0100c0b118030040500c01040030140100c01044030041a00c07014030040b00c0501c030041100c0d0b40302c0500c01180030140100c01034030040700c01014030041600c0502c030043b00c07004030040500c0b01c030140100c0106c030041200c010140301c0d00c05004030040700c01234030040500c0103c030140100c07004030040e00c0d014030046100c05004030043300c0102c0301c0500c0107c030140700c0b06c03004eb00c01014030043000c05004030341200c0101c030040500c01208030140d00c010ac0301c0100c01014030040700c05004030045800c012b0030040500c0702c030140100c0101c030041400c0b014030041400c050400301c0100c01064030040500c01094030140b00c01184030344b00c070140302c2300c0501c030040d00c01044030040500c01050030140100c0102c030040700c01014030042a00c05004030042600c07004030040500c0101c030140f00c01038030040b00c010140301c0100c050040302c0700c01038030340500c01040030140100c07004030040d00c0101403004b600c05004030042200c0b0400301c0500c010bc030140700c0d03c030042500c01014030040b00c05034030043100c0101c0302c0500c0105c030140100c0107c0301c0100c01014030340700c0502c030043000c01040030040500c07004030140100c0101c030041200c01014030041500c050380301c0b00c0d038030040500c011d4030140100c01034030040e00c07014030058700c0501c030042800c0102c030040500c010b0030140100c0b07c030040700c01014030040d00c05004030041a00c07004030040500c0101c030140100c0105c0302c1300c0d0140301c0100c05004030040700c01034030040500c0102c030140e00c07004030043900c0b014030042200c05004030342600c010740301c0500c01038030140700c010ec030041100c010140302c1700c05004030040e00c0101c030040500c0d080030140100c0102c0301c0100c01014030040700c05004030047300c01054030040500c07004030140e00c0101c030340b00c01014030042900c0504c0301c0d00c01068030040500c01164030140100c011d4030040e00c07014030041e00c0501c030040100c0b040030040500c01034030140100c01070030040700c01014030040b00c05004030041e00c070040302c0500c0101c030141000c01044030040d00c010140301c0100c0502c030040700c01054030040500c0b038030141500c07004030049400c01014030040e00c05034030040b00c010d80301c0500c01074030140700c011a8030044200c01014030341400c05004030042200c0101c030040500c01038030140100c0b0440301c0100c01014030040700c05004030042d00c0d03c030040500c07004030140100c0101c0302c0100c01014030041600c050040301c0100c01084030040500c0102c030140100c01050030042600c07014030040d00c0501c030041d00c0103c030040500c01068030140b00c0106c030040700c0d0140302c2700c05004030042400c07034030040500c0101c030140e00c0102c030041f00c010140301c0100c05004030340700c01038030040500c010a4030140d00c07004030040b00c01014030041e00c050040302c2800c014040301c0500c0d0c0030140700c01090030040e00c01014030041d00c05004030041400c0b01c030040500c0103c030141200c0105c0301c0100c01014030040700c05004030040d00c010500302c0500c07004030140100c0101c030041500c01014030041c00c0502c0301c0100c01038030040500c0b034030140100c01054030041c00c07014030041500c0501c030040b00c010bc030340500c01060030140100c01090030040700c01014030041200c05004030041a00c0702c030040500c0101c030140f00c0b0a0030041b00c010140301c0100c05034030040700c010a0030040500c01188030140100c070040302c1400c01014030340e00c0503c030041100c010400301c0500c0102c030140700c01068030041600c0b014030043100c05004030040e00c0d01c030040500c0108c030140b00c010340301c0100c010140302c0700c05004030042900c01078030040500c07004030140100c0101c030041d00c01014030040d00c050040301c0100c01038030040500c010a4030140100c01100030040b00c07014030048d00c0501c0302c2100c01034030040500c0103c030140100c01048030040700c01014030043f00c05004030341100c07004030040500c0101c030140d00c012bc030042f00c010140301c0b00c05004030040700c010580302c0500c0d068030140f00c07004030042100c01014030040e00c0502c030042b00c0106c0301c0500c0b0c4030140700c01040030341a00c01014030048c00c05004030040b00c0101c030040500c0103c030140100c010480301c0100c01014030040700c05004030040e00c0102c030040500c07034030140100c0b01c030042900c0101403)))

private def factorBucket (i : Nat) : Nat :=
  let k := i / 3276
  (factorBucketBlock0 k >>> ((i % 3276) * 10)) % 1024

private def factorIndexBlock0 (k : Nat) : Nat :=
  (if k < 3 then (if k < 1 then 0x6c40086f07c0000280001a0000000000000009800000014158022e25080480e001714e700a004040000000060580000a0006b10a80001a5680500026e0000701300000000000026188008000000c8000d20e8002cd802018004000000020500080101a0040005b0480001e80001200c000138460000400a0020240183400c050581280020000582701e02005025b9a504000000000000182200006c000000cc001d70060040780c80007e10c00000e421b01000000006002003ae20580c0003a400c1180a008000000010015880000000114c28801000458000020000241a00100001054012014c640300100026c001770b0000068120b2a2a0b00b03c0003c80000403c1100000152340012000d600018201a00000004000000cf800000000018040e005400000036004000000040080880a24e000010020280100a00500a0000000a0320038f01200600002803004000058000000000000400001c0100000c0000f8000143980001b14003c000430e45f80008d04801c2780003400805da9030014040030120801e806018008032a20000840e800002004018450625800f0018e801400815aea000010050014340528954800846800214a1c0085605c0000202a0000040b8014720000080000e0000482704a02c0780002a0081700c0222400000c0000000a00701002c040002be09c060007a06000300200000c0680d6a877c0001601428006803e06004050040140401f0041fe00000800b0e404030100003240780b2140003a80115c014068010000008f00001a00010000006002d80000001fc4880000203006000262000000a22100a34a808000000009200000040095102c050ae0006100000000000000008002001a780045b0000000001100c0000080000000000aef0024ac4f8c400d9f80080e36a04400800000000310f3000024018000000000280000600000825944000070020500380280500c16c0036b060000000200000241080c0000244ed610000140c800006000000430020580800302800a4b80313a0000000000e0000b00047c000013f3804028110580140000039200000003c0b3780000282100b940320023e20081b8000060027b80002c00016cbf0001f801813698030000290000380001006c944000073e0000010000f3a30a380000001c000000060080080457c000000030120200100a0000d40300100e00000000008001b8177930cc8000000000140000b10c00c8297c00400437000001286a780203e008018000000000508e00c02cc4001a080d83f1b80b01b00181604a02c025640f4038038d90000080005506e0000080401a04403000000024008010000040005879060400035030c980004701c0007900100207c02dc30062f19ee9c00022c008860022a0058de022000018180019e163801010052000000080840000e00000000000000000000008300045983a0509e80700700000000001024000ce01c03201c004480160380001e000cd0040000001bc178030240640006f8600d01200386e0200002900083c0080009a01800800020e08000010000000180103400001800006008000150080105b80a00000800001076020058000000340100c0f60fc3f815004018100129da02c010080480000280200000001001016b18022030063782806d00c0000080b04604083004002001aab167e20341c0000060080000099e0064f919440c8c0101a01208c1a0150000005a0140164c40c96717dd0c000000200000b00000800c0386600000c0663c00000cf380307e0842e00000a003130000401bc0280601001451af605ba88016341e2106a500101c024000040261180280004e01c0007100201007800004024c90000f4008390051fa00c1000d00cb79fe0610720202b8071a807c230c10a4010050090480140684f0540024880a02e000000020f20042180600e0c01b80bd7a0280c00000004c00001000000000030ea0d00000000000000000026000820004120b40000b000024000031c7b0400000000000000340000000200b0240000600077c00c000088c6000050cb00001c0c03cda40000300001c000000000001b6388060020034a00e80600001524002002df0010020603001800000000000cbe00000000572000000041f0000088060004580000500e00000230000000001a6288000000000164481f0150000280054bbee7cc038036a17780001500002c6588b37c0000500001a0000080001a000000000000000000210808c0680901207c000000140000002800802c9131e0000200080002c00c008005243480886500210c01804012000000060023d416004272098588410020005d00100b89c0000000000009814024004000660ce02fa1002006a8000001028000069c100001c005e300a0000a000001b9c0e800091abc010000161b0c58030000000002a01218c970f6042000030050100280000000400000829000a0c0583000c0140884a0040000481000000e572fc9fe034008004d40b80003701ccee9480b0000003a802006054000100080000100a962000048311ba0005580000601000800000004068000008900000001e0d0010000000b812810000000009f70000700080200219c0180001a0000002b00e00c000f10362224f02d0000000485701b9541780c05a3b4000001840300284e00200402800000000048010020200480404a4600480a000000400298e81440380d00600000746002000000040312a4000460000040000189a000088060000140000300602c0080021e004208000000240000644000c0000201001e17043034086eb0270166fc5e8020000240c0080042a00180022e0000780c16a1840d80b1140141e012008026e802912c0340788904426c000001e2068000010000001e800000000d800028e058018070020040000002a3dc058140041600d800008004028060000000110820200c0000000002c02829018000128290e6000050ee03a011d600107b2b4b90000000040200aa5800000c720002002d002056004208a7b4821800003006008000d85280000040d00000000000000000000030000005e000000001b26de0a4010090d80000600485408c0b00109b0009340380029a0080100c0040018a8000160740600d040c981b0000000002a15e00000004800000000fb8000000cc138031380141b00217200c0084f5580a400392e7e0000e0f608a01f5f02900c0880000f0002a00700401000000802c66add198c0008abea28001ca0000581333e01d1d02e0000000102401e000018000041f8388de0381180600400603a8f37503a00401000164000008000000c00902500002c0d800e440b00195d000004100001100040f80000600c0080202a14c0003c01c0000380000000c300000000003300201600002012010790538180140080000065600c0d18c000000000001f4000000000040080072d0000080000000000c000000060000080000000c1501909a1d6f003ce6e0042f00003200824c8102cfa80580001e0000000000a00000003000014000000020016001701a000000120000041200300400002800002024cb84b01c0014e01200400000009000000000060100d94b800016004001630020990e80001200c1a0050409600000fcc62ac0081e00163c000000020f8038062a8000000a30720102928800200000012000234000000c400001929001c04540340000041203482b8240a800000000550000040000087000073e0100000c0007b800000ba8088000003300000116201c1b000ada1e40c81700000400000034030000020042500167d0180103b85a00400c040030200004400511e1042dde982e000000030106447400030c004040000081c0008010012bc0000000a0000100102e05efe0210006380200307000d9038e014cf80100800604c0a80400000c330000000000003e044000000c20000040000000001000801000002c7359000fdc27828088000049905e63f8070000140440a71f010000000030020200001300801c00001000009528000000280000900205c0600900200002cc62fc0004627b0121b4010030085d80100d04003327800010390000a40002580380105400c4880d0020b00080000001020802006000051ea04200000186006b4809003000ab80f80f000008000bf02a0000200020a00000000018004023b400a028000bc03e020000ff00e0342a9590240000000004e29c080000000000e00007600004012042058000230520200800101a0580980d00000010000000000000018840003100000000000002000024000006a86d40400000e0155a8360040003d800000008258001460140600a006000000000009114880b0220ec020007140f801000000000008002061400002e0041500e8000560000001001800014001002720000000aa010001320100e40026d0560000000c00013006800000fa03200000239005000ded5a42e9494fc0182801701eda80000503c000588020120000202d00c0640000304e0000001f0000442680000a0017f81202a0f2b5005250000000008940a406800000001de00000a00004010006000e06c900813c0c1980c200c00e5e11000802000000000088136f74ac0000001c0045ee600460181100003a0002b8ef0760035d000018000000035e60000c8001441f69c0b4000000e88030002d8019d10000ec0e8010280a76b8000000001d80000000000804382000000000ba014000000000000080000401400801030000008040176400080500a000218020020080000000160c000010000000004e0000100001069f368b78010012ac01051094078b3815000064028006f00000001622000000000062000000030080000880b00e0032216f538009a300000a00c0008e30c0b400016b4a17c040030060000000c002418000220220002680301a000000057a40740b80c0000340000600016c300055dc02c02005078000090150e800c008010001b0118020000100067c0000040080a0d4000078020553b807005000000001a100000e42aab08c00af981700c004008020000000000004a02005800000184000000000102500012e00000000008bf406f0d0140000000100000c2f01901c0017392300002800003000058000026220042c88a00c0a865002012e980800300b3a80002a0102661d0060340bc000000000180100540e0680000000004c03800004048028290101d06800b1d400800000150a6a7800301a72f040000000080000000001c00000000000008070000193980500200000001000080000023540029f801000c6c0b000000004018000000306680112802c00081000003390000000003682a00403003033013a3c120700000080296605a25000080003b340280500200016800b0c4140180c1428860980002a05801a4500001004d051d405c06000010000028050000001480b00002c01800014004000020041b3368057b0010020f4000002af829a8400404800294558c2000002000008030020000280f05e000020030120140503e00c0000291650c0000b82e0026ac0d964d4c0022908800000435008002000001b516001001a4308751804002000d900580094c00c052df06a0098d0040090cc0407401000c0208e0040e1188003b263c058110480000200000003c068000000080100002e0000a80b002001cb0146ae0080000001c0100100a01600c280047e0324958067600000002c0b41d54a801 else (if k < 2 then 0x5500057f42c0980a1a407c0001406400001802016004000090442b8460290001a0000050000030a0010000000304822e000158020000000700005400000004052be40494b0020a400805a5e0000281000000c01cb000c01806800000000114a50002ac0980001000c6200251400001817208014020000000014917701e0040001806e02400000000000000000000040000000203014118000420008090a6078050003263c00289b00000014000008000000000dc2ac0006d0100000101402c054028170240200202c01c0101b85abda0fc019a000401c010000080008f2af0000062700502604c0300e0120004e0000000100005d016008002de02049c00815002038d88031680400019e022004010010080000d80007600e5f2e10003fc098250040480d001054000000370000300100a000004000190020000000c00041028800004000005220000b00c0b700800000809988150000580080080284c000334070000360100100000002c060000000000000000564935e860020001780002404c558bc0020680dc563a0030005ad052348148007ba5600000000e00001801000000228098480290d8060980001f00001c0100569db2e1545f8140380d80080001016c0016b00a00292001004000140520120080c0000060f0012140060100a00022200c0097e0000a004a5c04a00c0001171800c0281600c0001d803000004050ab000ddc0005f0000101580000000001807000002c983e01b81c0003600007c00d1000000401803000006a20003e80018200000008c15008018000040000000100042fda0f04020000000323b80000011c4b04500450405000000058000000000884201300054df588f0000000000000e7d000002002000000020008240039400000831c8735c0001000b0000000000000401c0d2050000000000400200022dd80000041bad301e1040500785005996002002000000040040100080000000000001000000074f40060001b98116c05800000d7214a34ce80f400dde81109c00003bf900289abd87a05a0280000a00200c058000ea01c220150000181200900209845811008110000000040001580106000400004ca2050059800360210f000016000210091fc000000030041e46181a01a0141b04102e0181b8000000880481067dbd4000010000580800000e0a40400d6f8000002a210a0443e0000047d93780000c00e9bbc700045400000004b1400001000088000000000000201118e0a80a000000d9400803000020000051cc0007000102805c0000053a000ab80100c0000000000003003000002020002d70360040000003a28c019d50000600100100000eaa82200002c019ea0001283e31e0000000e80001202c00000042028030080020000900000094c4200002a02001ec601a000000055d60800002301000082097024bc0048020000040005600010001000028000000000f00010f8010a200000006001168d684902e0580000800000000000098000038070363d40084e0400a40000005400003800000030000050000000c0150000000080204a0340015700400001801070060048c93e60442300508c0f02e00e00e0337603562600c3782a006004000000060000781500003432000000ab80008f00a17c008160540200002be2a05400800160098000030060844080a0140b802389002154002800322b42a00001600417807d600800203700000c0001f0000000004c102538994fb000000001ef0000440000000e00002018002004078060040140004208a000020040000000038100c0000c69700e0380d808002c9c000004765f400002cec00c0100037610d4f000000000000002680000125a00600009000004002ed0000340e400000002d36be8010000040003901c018008000000035000001d99000002bc400006105e160000000000200000000000000028170060000000000004420002a860682200000c01c000a4000000000010240080000200001001800ccc65c010090040000023a00000c001059d3ce80101802402001d000000048080500156c001ef00a000238010240540034900403a08800002008000070600000000b00e0000000c04200c1d805004000000bc0f20300071b0000380782904200825801001c3000012004f680600000401f558200006740000001800018000128fd400000001b1c000ba00022c0000000601562000e000040002a000000000001040000000000000407000000000000000000040c01600a005d58010000a83b801002770040000b203800000cee000048000000022203f00407c00000346000000000080010024f018006038000461b0090030000875b801000000078000000000000300000102d6600c008000050000002d8010000240000400400000001000000010033e20000700f02200002807000000000000000000b800008c00000040040040000a0000000980000000036800422000000000000000000000e00000000004190020290c800000818000000000002e60180106e0000c00400000402802000036005543a40060ac178000020024e14f000014260000000000000401e034004ec00003c000000000080112e00003c008120060462e0000e000007800024054030050160001700028e023060000000040c0000000001980100003401c0718a00c0000501a000018090320000280000404414e4d0040005181000c0003480001801c00000a76068433530100380b000026000000000184040037302a068018000000040700227c00c0080200000402819000000d780007e0441280e00a0036404a088dbc0800300573c0101200a11c0d8040300f80b80900000400000dbfcc4810000020000181600048402e960720980006ec060080180200000c7400d00204cde0000720740d8000520400083100000c00000000250008150040040800000201801849b42040003cb00a0740cca81b8bb5eb3c301f0a40400002200006001006008000100043a8088540f00080000104200000000002000000050060015501d0a60000000400001000baf0540d4038190360001f0000000000001f0000480000001400059805000000000000020080e020008364060000185980000c1cc5180049d000000608020000151480000c0380104c0000081c4548103200000201c0100b0000b60382e80306e065ce80001000c00018032010000013fc0140705100a978000082560300000000c01c0000031c0011780a04800005a9601188c008001ba02404800002000029bcbf0000000000000005e97a00a28804000000008c9800c5a08c0187d000008250010220040100006c1840042ab8c0514e034098008d400000000413885cd4008020000c401440000004000018029e60040004c00400000005014024068000980080080604a000008000863440280000200c3e8080040080000400480c000660620040089a3060200c002000064b001201403c0002000e018098200100000000000016486825016000020080020001983700200404000090000e080b011890028011e40180c8000046300606a10a00401a0b00e0000900100202c000030260000000230a01c0a00000000c0100006751cf20010000600200d00002c090010300000484500000403005025baf2d0000520a80280009c014ad00100600c000040097100000100179c0080c00c0f8000010040000000000a009316e901e00004800000114110010000080700029a0000000901e00c0002147e00401009148ae80380500004800024054024080000080000402d0006b40100200000c90ade00000c060305a20140003403a00018047006004228000060d42f80600000000744de804c0780174e1b0008002e800400000000000000ec7aa0e03b316066004a080571e0ac11802a0204c0282100080c1000000051c0300929a014010450f400002d3d0028700000000000c0280003213c00022df81000005200a0001500c0c06140051501e0a5af80000000400aa1da2044019cf00400018e3f000004ee800000010e62590000d24000302e0000501e01e008c6800018008000030200140c80901e000040010040004fd1308e00aea81911e0000f0040000000180101a12c000341d008c9800411000000003000030000180008669180f37e0008581f0040040101000c1d5f78d91f0ac81a1d500204c0301700001c1f03d00000c090020123a01280e066008000260002a0000130082500e0001e8eb40405d0000480df1028a03809805d860001500902000855804294c7647ae30040100082300a0148f017e80004038c521000401d2a026014000000560a800000088014179770001140f00001c0101380d7200280088347818c1980300a0280380402c7a4ad01000c106f880db740000000200200802005016002460bb00014c0880300061ac10060143e8001b1028de41000144e00119800036000a08000000000400d0a00000000007201400004000000000000439ac0000b00008401a8e0c64cc0005e0000018180000000001808008b640000000000e605df1b8018005e100000000000000000000090000d83b800ab84b000385000064090040161280c00b000000000040000001c800000000000001e407004801000000028000000042f000000000118000ae0f8000090000000281d0000280004c016000028000004413f820000000058060000000186500005cdf8034be00c000380f402ee1030b4c0447300433c0265b8140ee000008350002cc0300048001800010bed24c010020020ec0003700e054aa8870320340181c0020100a0030100000080001c0545400385a01c0980c004006200170080040080000a0940286100004c0202a0254a2698fa0000040001600147c0000c0040108d0000004340380000006000169030000558000003941f8000ad524068000000000080600a0140000400c0bc07094a4e1941687d0077640080100000800000084001a400003c0580000001200801002000008050223c6000030480000000000400001400000002410000080080380180baae00004800000000050240200000002e0040004c8fd002001c30010040100783a0000304b0014ce0002d08900000c0004a0000000300f05600c001c7000110001a2cce01c0480407a0000000000000410000000000038020063fb8c83c00c0580b002000000c700e011c8c018041081e40000004405c0072613e00000800014098088000002300001103936c05e8a06401c016790040780200000000002a12002adc028120001c8000cd00e0000380a026d980000916008439802007ce00180001000800b7e000008008030766fc0380000072c04003005090003f6004000ac80c0000241d318138bc802810002ed98b8000000002a9750080ec0201e00001022805972050005460000102be74004008008a5046987700ca3f00000300000e1f0150020071e80000006a0080d00d0060100402d06a1dc0387900a0006d8140080380d801006024020010742a400033002058030e034e0039580003200003802000018006a50040000acfa004904059bc00aad00582400005c014651d39ec0780a00603c0145e0100599500000003c438040500000d000010000bd8000180005cc0501203c021858de09c0000108e0d001a8d0260ec0180300200089000000000008180000000c0b70020000400100cc1c040000780246d000004221b682502803800e810005a80206c else 0x100668119c0005a00031adb800000000000630000000200002000c02001000000170000060044300000000011959c440283f013d160040880f022000000060080240080000932806000012ab8bc001000048008300b0004000150000e40500b00000001057c700480534b0016c40480000e0100a00000005e060030000000380002c00811825871cd004800dcc000010038c8318008000000181203a030004130010002fc000000120000001b2f21142703d0d460c08800010028000050075f00e81818e0000982c00001003c4100002c008000140000c800058002b784b01e0002a011dfe00402043c02000200040440000f80500002c0380300809801001000168018e20100002c00556205c031ae01e0400000c00811c050a00021cc05807000000018440000041002e096000250170000c37700c01a00dc38370140500300f00a0180800400207c06001004034038f1000060678000000100560400400c4a00c28601800002b6a004000013ea0002800d01e0000380500d4203080c0540000080300387c0000f0018d40280000200003000015af000800000bd403802086000048560560c00401d0040500000507c010002bf00c060003bf01805c00801000004000000060001880034c0000500114400c00712000014680000c001c0000138c01439e6800a0001181301000000800000000390280160dc030000060000000d00000000000002000060210080080000000038402800000028000020000d80180000003c0032205002003009864ebc0000000400001000008338001c200800800000a18019418000820100000a000060b1e7f0c20000d80900001c0000e00600000010018000000001d20300000049c024000000fe000020810aea6c0000100000002000014010018010000000205a006014040dd006008010100ec000e68050e405c000000007b000d2e006000000060002000004d04e0640100700000000d509ac0082d8030711e000000054000484d102401b0a80100002c020000221a00c17200e0185c00069c028000090020056e00001401474800026790001f08b000c00000242104032fb01001002c8a00200400009000088000170100001e002000000f10000080005181400181800801070010038000002d00202884c0000000200200c000710000000400000000c038180280280600701e00000000004000000030060dc0000001200c020020000002288c0020600ca3f0a6016ce00102201c7105d2280000000a00403e598c7a3000d660000062740088b00001800805068000d48000206c804000000048000021d4018000010000000000a0a12200000101c004020040740200c802e3003809026016000020c200008c0180002200c0000600a088000000000000000502a000003b1000088000170440a0498001ac0040001f03e000001fb0020000180124816003802000026008050060000002779c00400728c620100280a00000cd50000015f800046018031830310001440083101773803875020001170020120000005b0000000000101a0002003d000000208130ca0001e2aa00e02401800034014000000060000064500801c048060000040000300000000577006a107d0000b600005003004044020000020001b00003c000168000100007f01a0884bc000040000940301605e0000105e9240104707f00004b2d80000c03949f3d0000000000026e000000007b0004008520aa010020120b6004000000140040300e01392c0f0030000740000200b08807006000000000b300002c1a0000ac02f728000000175b3e30020200000300a02dbe86300e00000a1c00c024048080d600c0001203c0102c018016004323330046c4118000000041180c00200000d3601e0043382c00200000001022030008140373380980067917c05815000024082ef0880180000700000000002000984000000100000600406400c020004a1238000000003ec008040000480f0037225e40000004a00000000026804138002e004c051960041c00000000a0d00580000029c00003014000020470000c02d8200020000280000000001872016010003c260001000004000000008000000500000804a1b4005a70440140002400001405002032000010060a00d8000300000140012d04c24c018090000600000300d18402004033958000110000a8100000de000000000140164b00a0164d4110000320200000e0000d4960920220641e000000000000ef0de0640680000000001801b9340c1423317e000029440522d80006712e00803000000014002e60000ec000241a8004004e7000384388010880900400d00d3e4003fe0000bb14005a1ecd8128020bc0c03a800c14038000000000058500c0040010700091256000800032e300300001911c0080101000d98802062000000260006e80000f008000000000000440680100000004800006008000000000388891e32e01c011e10140028201600001014000000009fa000006000748530220840022400012c0380006403400000076034050000000452a0000aa00cd08000060001504a0000000180b0020016600502c000010040085180000e00000004000022000000011460000100c0122781a00a04c0b00000001c004005e53720340400704c0180e84e02603c0c8050e602c0be0c000004102e80140140100000c00c0000f08a12c0200003a0100684b000034328000120140a00a0180c8013fd03000000849000000070cd01c00c00000000078140000000000a00d02a000000000027780003301800005800008000b38000012b003001db203c000020140000000101800c044dd006010000000000000000000000c040000600080004302001400000084000138060e6010a080001009d9a8000aa000000022fa0000000001600c430cb00c1b89400100c0000000200c004cc820000000000000502340a00136a04c0000300e004044de0627f0040000020000388a00201a540140400480000706159c0200000a03c01cb60000199280400370400736004025b100300601405000000000020000000000003c02602009804000003588e10300440000ed9c00c3983300809403800000098003ae001b4c0e80150a00c0200201a004048622a2528168092c80100582700ed10040060000a9c2000000018004b800409000000002000000265626940000b05227c009ae08800c000030000f025d84000000108400000040008e2dc0000084904640c004f6004001680010000a001000000000049a20002541d8572060180080000402d6500a22ea6c96818c7a0387900600e368590070000370b00001a05c00000040001bfac102c0640106340000800d5d28e0180300a0540050209d0981f80105f004134181060060180403d0200140280b07a018000001ea0641a8000000018204104a0000f8025360000480200002c2601d0080c8000000680000c041006044528010000500001802d86003800000008000a130c330aa0000000000000105af840700c00a1ec0c802002078158032a77702d0572a40000000200200e5a8000040c02f8070200000073c1401741c01b000020010070000040590300e0000e00007000c030020220b80000001347026800000000000040000080000403a064093800180000000d0013800c81e01a0000200042000800000000090010000080000880000001404800700220060000023480000103c07f8500003200003047001180418120340000080acae000007249cc0180000c4d400002800008015f282a0000040001600004800000c56010000000000d8040183f1440015090047fc050026460083000100000003805af60000000000a000b52bd5ee0000003e00a3781105b000008040000600340280000aecc0c8020200071004406c39c038000a4010008000c801800002b3400048c820000140002e09c00000065366004000c80000240000201202c000210120080382b54a07400c8301a000038bc06f5d01f000000000000000000080000000000c0002c0062400980003006c36ccd006038078000e80ece0003010f180680101a024000010020140080002e00c990003600e000034314040000001fc0000000200000001000b68cd80000000200000000000000170008ce0005430d0b2038010690000000680012801005000000240010010000000b00502a174000000361dc010010001c8268001c016c008010300000100701e0000600200400c00000424038038001547580043d060000000000020031c80004c1203e80000001008800002960000b40000000001600400000d9100602c00324002000668160040040380000606800000000000170790360b80a0070000000006102e0580001c000d6c00000000000000290ea00001005004010150030ce21002800046e0c3f0382420005d80009033c00001088008000000000249d000004de80105b0060000000d0060dd2d802000000018050000000db2d0000005f801140890010d2000074e9808003464058200083c000000000038060f004800003c1d088bb010002005010000240040087180109a000e213b160000088002f80080001657c001d9004b98000001630000000400002811c022f80d800000809000008000000000200080203600003007081be0008189380000000b23e0000001000017004816018020ba0040420001e812004018000090121f406000000000018000170c4005ee008088028030000025d8ee00c05c000250004580403600001400000449c9c000040d20040000000000003a2f0000001edfd0c80021f0bf0000003c82e39a0280028c0f00800b6370000b41d001011b7000001000000000090002cc05801008001b9008000174010000120581d80004001c0001005a0000000006fa200066900c00800000004010000d50000f0010007ea2780000e000000000030240140000a024024088090e00640480031000c100100cc0200008100200804804000650000000181a8018080040000185f02a0043b000496000050000018400a81001a07acc0090010fc000040049b0020020043552900500000c0010601400001000000794000008600040400100001004d2d4341447f0000020040000005ebd0003301140e0018010207bc00000034024ad8000040600000101001807000002db007000214064018010000980e80101207400038000014018060ae0000000006a0000100700a0540000000401c0a00600002c1400000a14800000a0411c09000001cd742800001c58000000020000283b07000407884010000000000004c53e0004bc001f100e0011d40f032004000000030180a47b80100601c00004030000020000000002580315800c000000f80040a800040030000009de0001f01800608c000000000345d800026a18020020040000057a260000030000fe0000000000003818000000000148380040000000100a00000000010208000000460140183300a00808000008000030140080656a0040000000480101214400012000000000029ae0cc5e8030f60c40000500807c0110100002000004000034010000060041d00001005803800306048000001a0004290a10040380080400e0980000002accc000000480010a8b40005a40b001e5c05c00c6a00a0004181d000018003e6df40039980000600800a230189a1f580a00004c32ad40000440582f000032e381f01400000000b46158015d200000400000)) else (if k < 4 then 0x3b01840001a4ae000008000441800d1e00008c80300300805003837006024001ee0bc024002602240480001e01000c0994a4fa06ca21c800600c000002f80100180400a01c0200002600e7281a000000342560000480a8010820101e01803407401802000020019b40000000800019a0743182a08e0000013e00c060018010040000005200e0080135613c0a0100132401e0000000020000207c0080603000000202c000007f4350018000000000f0000020000200000000003818000008030000154500500700e00c09e5c03e0001c01f02400308b6705200c0000401200005001022214018010000100010600400b4d000030044058000000000c00600a000238001060000480700000326000a2e00c1e80102e280010000020bc0000220c0000f802098d48038000003780000301f54801bb504212408045c3202a4d8340120000426600c0d401800000060d40d700200cc2807632001851d1d4805004084004000208010040002280002c000027410160247000eabc0040005f008000008060100000101fb3c0009e19a0160443581c02407c0004306e0f26c806000024189b4000edc090000380240000000602c0180001001c1d80320800406004058000000000380011780008e0000000201401803010000000030070000016d000004000002cf01600006cf2000c536200600002803e4000a02c08000134014000250000fc0e89603fba0040032e401800000000038004d50002a0000080001500d08100000001034bb6000000004c80082503601a000070000860200000000808a980a6000004008167742e00122d000060002a30400980180102293c2981f0160ac44000008f34000030040000283a01005c008000040000e02e8f814c0516e1e4044081a900202c00bbf25d9cc0005edc40000eec10000000015900001c0000267400166800031cc8000002740000380003c024000090060085382a0240dc0183c01e000010070000100081a01e0201707300000c0580003c0ec0003a07604c0000000009c098000040280d9480180680486c0040032500e140000078000000341780004c00c0000a190000e51220000306500305800c178016d80200480a0000000280d07806c38a0b00402c00015a4000d8256c002014031ac9740240036101a15c000000081340d00f00cf4f62809030000010000f60900554c16c0000004a5242c003802050000000014800080300b0020100180f0220000280000000cef0000201740000000c10c0800d032000738080022180780733c0601b00e00040d1a84f0000000001100001d190030100000043600c000030213dc0540c0002c20000200774800003000036024488000000240115c8580000161d0361680001d0000002200000001c0001d738000b40d70060341a02601a03095802012210000020000900a80039a0c04c30f0c0000001630000bc0700001000c158c2002004048090c20200180000001c000070060000601b1d6000020090082b4000060000040000b01e0037b8000000200000b0000280000000e00049806000000000000001400c80003404c00000030500020000040a8000176520000000a00000000003e4146a7c0000000000080000c008001810000d800000000000121c30000000004f01002400000022001d180000002c0101301000c2e8030000000683b0020002c807013bf671800002000008210014c80c0000320000300000001400007000000010140041c80200d004000038030260163f8060860000100000002c830048ba0000681c00a050000021b40700030e0240000000900000005b6900a0100000303200401000bf42900080501c0000005ed5000400006004038000290180001f9fe7120200600d000018060000080000a00d0440d2f40df01a008000fc00000008800838054009e00200101b87a0ce0056e80602c02409003e3a02000649013a278400b00603c005560080000000000003c170010e60940081a00a0300a32000a000028110000200300900c0a625001026011e22ce0080001ff0901e0380000006a00c008000060001f8648da06c0000e000e940080602c008002137b634c1900202006406002006083788000583542f80000221f5600301001c000340029204801d01000008002002058000101ec00000004576fe0330000040000000e000004060020040000000232a2140000900000003edd0142ee2a8040080021280037006800002020020008280620032711e000ee0010000000040c6b50fe0000080324616c0382b00822deb80001400c0380000673c00001000000010000120080f00f00c018000000060080b05800601001802044000ea80000000c0001100c0000000001e000013e4000004000010000000f6590180010401f1500e00800d00e01000163012128050770420880501e0240031b0000240910604d2d00742500632e3e91adf3000cec060000480000021100e0001393e00000000002008290038110140041b81b000000000000000341b937001a380881000200000000000000010000000000510a00541c0000000797400001012000000000080094b80303e02e5502000000000aad000000000000140040380102a0100004601401c070490000000000002e18400002d940900361c0000189c8003e4001714fd001bf8050250080243f0030000051680100600001800012000e000700000000010000110018140083ec0380900000c1300000000c08800000000078000222a807800000000000600c0000a55eb00003c40000b0200000000000000005bd016000178001520000001e0020000000000013c9100a03e05c0000201a0000000504a024000010000002b8200000580000000000000000006020038010000280000000004c0180006e0000d000a7e00000000004000a300000000c0001b080000028009be0000004d0000000000e004000000160e40280e00013e0000180001216c01003000008000000000003503773e000000006a2008058000120880104046edd00101c00cced828050000003d800000f24000000ee86000001e600000000001800019000000000030000563e80380024a000020320000280600028c000000000140001e02a00183408800000014810050020000d8127d8040000040004ec000080940000081235d28c020570000140080202c3d80008714a3b0680040220000262a000001a10060000000e973d320057c0e801200b42013008000005400720080000002000c0000000429b718000061b80180218e834050014040080800020003a852150020600068700060802000140000038000040315e000008a180000500600000000002027570014155e000001092020168d7038000030110100102103a40c000008013b60012335200437400000002000000000080400d802002000498004080280380000000c03004000040000056e20002c001020000d9c86000000020b700003c0100b00020c000313b0000010000000031f0240005b40700005b6ac0201156b290000000f2000260001080041a80000001412343002004020070009dc030240400600004d0060000680217807c2b8010480082d800232ce40a00e03e00634002004020000a1e7200401008045a6c06802000018169c800200c4680003c18800002000058088040080182b0000bc0317757902e010000030004b81a08a00002e2c8f90186e00000040200000000000090000030000000000700e0183cf14006030020000000004e801000034000000120048d89e5c40c0010020000000000e10400001004004900108050800040007c00000000000bfc280000002ca1505000000000069daa0060080d20000000c0002c00106818e9100046805838006a44039037e4000090600f41401c0000140d8002c100a01c0200400001803002001198038000ea0040524a080724018340121140b01d9a0004230050200040080000800001919042895260000000000001b1241540008100200b2c01709e000000050000000d00612e083568000020006e00613a0000004800da7c0380000e0902780003c0a00000003c0fc000000f00342ebaa02c0080680c02c000018000060000000004a0080080868a000000030060040e80200c0d45806407c018018021532d14901404e0b40005b02200800001e0c004028ef006000008d50a390b7780004dc14040100580041a00f00d75c018000a61940000700800c6e8470c0004000010c20000280400a05c198020000033a92e1b802003bfb0200019e0de148012c2803044000038ba00e0404e81f1f404c0056500e0080400e0180084500082800c4400200d4e40084b8a203c19800004254148038421340e8007722a00b00a20c6dc000f217817407801002038004090000080200689601ec40e73cc3cc2980d2220133700200a038050030ca00402800e1c2dc0100a0000017200001a024000000020000001a0000024203400004800000002130028000000000200000d6e00080093400000142014000000010000940a0080196d8011d20000040580000200000051d300144e004016028010000120000500001e004000000291f402801356083960060c005c05a916ac1d00083184e0440002201202c7b0000020000d00b34c05c158020000041784700801800000004000000000860000001435c024000030000000000202a0000c80040e00169b4a0000004b0000140ec000530020040000000618c0180434203c1b80e0000000b0050001680000000000c078000000102705600038c1c004070000000074f00070000602000338822004fb4008017940440000300007000000000000001da000018000040260000000504e0bc3e81200001c0000206e00665800000030350040000000080702e0001f80000404402801002034050000000100000401e008038004f00000380d12c0000082901801800005001afc028000000014780f798000110480000341c8740002840012504e020000000000240011d01e0001d80061c0002704101e0a49a809b662fc0280001000c01800014001ea00200145800000000130018000be0040000402ed040485500a3ccd180327e000000000b8016cb00044003400002002074078000000e0000010be008280610000100000503000000007000000128018fc000e3015000004008028320000100000000043802000000003f12901fc021040106c82351d00400405000000c48d200e00016c0005600014c00128082000000070020181306300c0280680000805c006250121e4008a420f9bc0000c00e01010003010000000a3002068480000060000f8023b802c0000000000000002004008040010000001d8000020000000200c0324580700000207800716008070120001840586a00801400030b2a014000030001dc01000b000000b88100001838804016010001280000446780b0000008c85604e0b80002a01c1bc3c00000605263889066000100000000040000108e00001000000030008020000008680042c0080002c00000028b0300ea7c00015110acc000000c001407019044030050000010480c0c60340000005476078801c6f00000004009015a481481f02a684008010041e80000002a2cc0000200001000000a780000400101203c00007de400000001008000055fb006054874060000e4cc83f0005e40000010214c0413400000002846004024000000e600c1680b01c01800000 else (if k < 5 then 0x203c00200000000bc80b00600022cd74018e6002086f94500000000000000a0000000000e028000020080b8e604b000a903c000001360344a709600275dd301001400800000058e860e03004e660310000a01c11106c0647a000000018010000000200318700e004000003120000b8019eab0c020020060181c80008c00000032000014170180000000002318a0415c00002e01003870000002b18000300141c800c24078148cc1220140180301474405490056004008030e61700086000401dee0020012540003407e008178013beea4030051100080980305c01000060142050109400980040d1fd21a0300180056003c4b80000801801034d8054c0002b00a1c8000000000103e00000000c0500500c0000f00033c0087ef2a00000c0000526c058000180066d66505b0700f4116e4b72000021cea420d68900006e0000100200001408802039904038234a8c7c0100000c0040f04a0000dc33c510020080c89601002624903028018000610000280001f000046df800000004008000040200500505801c0601902e008000240004740181f0020480d00001c177098000000100015d004000c88070420b4018210000ac130000000000000a6b80000104001000000800000000000187b20b8190010000000001f010000000020000000a80009800005d0e16a00000002004030080060000000000254e0281400000162c0280001200875800008000030000060000e0040000040e8000000019092c00000e3d800012044172a500600c4a00d006000008130000340281a0003e00084e0000000000000daa57f09f0000640300000400003816000014000050000480022a25608800003000001a800f000002ce810002050018000000000042e00000c00806000248003386021080000400c0340500001c03000000df60500402e01006c0080841200001d6b0000146d00a002000001b00120000500000400c001d801a0dcee8000060000180000800000099c740168301f0040000100000007c000030540140041b0000001b800005c100880200005915800c1e0280380a0da00c0e80000200400805db4000000040000000000278a05c00047cca000028dc0060ec001240522bc032d6002000000070080000480402c0020d0370000314c8005051300301000113c1c006000002f8000026026a88000000040581200e00000006002008000931e00500780201600000000000090000730100000001000a00002801000001810fb000084000030000578100f02e0d800ddd168010cb004000010000000060280085b0180008e8430000040383300e0000000000000000805004000000020ba0140100600014c00056000000060000000151b80600000c09e2902cf44000000142dc0b00000c00800b2e7fe000030003d0088960000022af1d80104a0000000e0100c000337014fb400000012040000010020004f016000005228000000440182400000000652000004028010000000580004a02003001ca800806e6140d11401002000024000120000000e86e007a0c005d10000000001300206c00009c3c00000000d42084020400081c80000000242c240040040880e803000000329760580000100004400c0b00701c0004b0050000000280c2540081d80800005c0000003a0d4008060020080400100000c9f0009b80300b4fc0b0954000410040140003d040008000e202c04c000255e23d45408c01e0c000001000000002c902a1240b8210d6020005ae0040000400000603c00000004a601904f3a8024080010020000181200200000000072020000010000000785700000001ae00007ac030000080000e80c009aec0000400203400011001d140a08d004714058000004bc04b2f014025e0800000000000000000031600104a08f4680001400003446000440010080000001a81c0080040000005e0000800bbd40000014c01a0000702c92e1fc3e0035740080002a0043800100000029001000022fdc0e0004ba18c028011a00740b00200029c03a8b002104031c600c0200000010a0000080001a018020010140080000a01007802000000c240080201c000000430000041a00f0360000000901eda800036014028000270000080be320040000000003a00000c766b40242a800000054058020080044f00048400400000000632b980001ee78008000040029307e002498098000000000885f0001c48980703402c0199000200c05000000000000040160a800000000000178000240040380000000c000007dc0458900502c00c0000000000c0280011e008000000000600393b000014018000006c802875000080000000040003fd89014000000000000900900000000c3a8000160080000003205429c1e03200000806a621d8000020000d4000010080ac660020a014d9e80007202c0006f017acc018010a01500000b0078bc0303f010e9c18f3e00a01c0e8b002002c00091ad00008c80400602c080000c88ac030430a4124ac00400c04060806014134ac8005cb0400c00200e00038800008164021170362421cba6000050030ea09003401927008834000010040184204800827c01802014000028290400040c80000110c0380000c0f00900050c05c0288d0230f00080a12801801800000e70000040040c4080030a20000003f00200c398020fc0878b8130000236c0b100602ca700600000000000000338090e0012000058080001040400000000800008002000000110100000007a00000026809000018058040460000101f0000098f00100d9e83f8010380000080046c0300a00000e000068000f20000004700a008051240fa00d375ac000e6000800006008178020000640c00e1200241800501001c0380300e290dc80a0a330400f2f33601afa099000030108000060000000000a0000089601a06000008000010090351520000180100200114000096078033a2023ad00113d0761ec8c80205c0003684a00200009004009583678020000000501e03e084008070009d4f900000bbe452817096018c161b8d60186701b01602c508410140001a00f0062bc000154ec00ab80a50ba00401000006014010d700007c098071502f16100100e0040cdbb020008053630180042880a00005c0080c735c940800500204802800002010000140001201080e002000008600320000001f15e0000084400006007801004034018000000640e8000121180100c0041a802001002e20000009fc0139d80000006c0000000600002008000000005ca02a00b6a82b0001540000100e0001981304d5393500071a044004b202400c00470120001b7841016010058000240702480000005c0081e00a0008e00000fbb41dc99018004048000020ac030000060200005d006000000002840300001c6383c801000000685b400300c1501700c000070008030001f8ce00e00400c04012006000c980000015804011208000001bb01667817c57294044000000040580301d000608b1800000000b50000000000000004c000030031880005a26800401c170030000009a01c05c000000000000280200000200000000004000000010000280001e044000003bb0640000000100202002800018000018150000000c0000000000189109000c06002000004368021b604c07011002aa40a000008148000080000080900d00200c0100d04a0080280011e01c0800004600400006000030000030000a4000010ac000249be37800000000000000040082840f2b40000003142600304498c035af00e08c08800aa8048010010080000e822042004008000fc0001e0310000140039736c000a702500850800001492ae00880907b82f750d60061c80180900004802007004002a20010060402080300c0081200200e4600e809004e540f8470151cebb0000080900d80000a1500000442609801001000020288001240000000000000000019000000030080020ac07d8a0020540800007c0900000b000018186b90007b4000020120000c000002cfc00033000000010000000000c0040000000000000413c000082700f43b9d70000000903d2222cc000000000013a02b000020002940100000580000a0000500409e19801000040101e78940000040300100000407802088000028030000000000048794c045d400c020030000000285700097a1ac018080000001680d0300580000e0060000000f000000000990aa0040000000000c000000fa0d01171c630000000000000040001d002008000db000001b68030024380000023600c0000004e00000820054004438000020100060500c032fca6000c1142580300a004000000060080980c01400000002000000000c90010ec1980001403400002bea000010030000011880900200c7c00400c06006594000000010000028b80181403c0f40080500e0080a9220f200000000780000000000000000feb200400800001002000000020ce00000646001b6c3f0000015fc0300012a04801006000028028051ce0440ed990280015b07a010000000a2360070000050000140101c00800c0200002400c090c400002c269f900167c0000b0000001f80200816c0700000adc40400000000003800000e4c16000bd8000038030261a00200904e0041103769c00800800000784038030040400000900a010018000083eaff8220380006e8006dcb2c098005200080c8000100000000005200c3c80000003c088050241dc26800c61634040020000240101402c002a98580c8000228480008f40200101a000000121442b400000000000058000013141480004a000068000001a0000020000241401625c01c0005500001c030000e8e6c078000da0000080003200c0002e000018004940005ac000038be0440b00b030004090002c40040017c00000000011014894003e90089e4860008f20100621704e00000800a3600000ca00000014080402a000386700b00000086c02c0043181301f03a5c83d0002d4800000320100080905c9942280005a9ff6b00302e22a70806c424e6710fc008012e58090040080080428c4000400707c184000000500880b01732200010800022001e080800803000001000000750040001500000000600400a388d8000008000040500800200c0080800f0460680000302209809003054014eb801000000000037320c80001701e050078020840000003c5b01100280400e0f40d8c891a0382015e74200b5383700000c1c80411a0000180000179800000002000000090ae0240482004401807801000038498000340040053400003c020000c0000000001de020b2000c2e0f80000400001400001020058000020000002e85906006800056000000065c01ba028006b8004b5c000010000080009609400c00856070040a000300a1a401000002a1c020030000281896c02e00c0000354c0000100501c0012102e0180d006800b4191c0180420c08400b100000000cf110340280000203a00a5b02d03c0001315a01a0981e13acc42a00980001e1980010900801c02828262058030040120ec01006008028db81c00607802802028044000040288ac080050000002980b0000044a00001a034018100053240980e0000b804021004008db80000a08ead00305e1d4060010020280001462636402800000000078030000549300b0000000000000f0d01e803000005bb003024000002b1d980600103800014c00021058000000010c80013480035e0240000000008b70805 else 0x1ca00006bde02200c0c0001ba00002061006000050470ce1857d0000000380007e35b168000010000080000109040eb90010f000c000000000540000000790c000050b00000001f01a0100200eb90010098000160000400000401802000000508034b10000000000700037c0380803600001eaa01c030008040c000800000004ea00680003e0140000a00e0c82c0d00000040000101107c00808014014040010000000900001e10cc686d00215c0300d034f7c07002025630d5800a2201c23000006c30012e40060240007a01e528000260000280380000006c2c00009e0000000000021c0f0000000125e0030009d4000020b00040080000000317012458018000210000fc0000056e5b400035000888010001501a4020100300e000000002c0c004621a13900004200000379a2b02e000e400103a02c00000000000008000069c0000000001dc0600007c4cc0200d014f9c04000000034078282960021027100c01841065000bc81a81100aab00c08d00e27800000000001a1809590080000002480000080a00201c018000083d801007000cb3658010000000100008c088007290000035187306c0080c0270000040100014691c06003d8413800000d0400001013006000000054680183b00003c07832800002034ea00309652c0480401a0b40617d00421801014a100000100000a6bc0042b01200cebf0f0000042f80200c0000780900004c13031d27534040180542c0010080000010256e0340390001a012000e40000003fc0000c000004008121c8025e50010e16c80dd330080000100f0022387c831016084028001660f41400d000000000120000000100000a5e00280006c00c0501800600086800000030b081ec900001880237c01c00007000b6c00008000003010330a600c00000052018000090020000980000e0080e00900007c00011030008048980000480235e0640140000000400001800001c1c24000096d80138000860000800116600800803000154148010420000100700c02c181fa0000256680002400c030b87c03b40100900203c0480800001001000000160038000002f400000004018000000000301200000a04400004008000224350000000001302e0030d0000000281e012019c4c028a800000003805000000110000000000000bb780340280000025b4800244600c00000000004000f60000069f115a740fc000051e400c0082e0100000b00010e02c001bd03c4300680468e002f78240016888a02f0433c403cc80000300000a00000d6a8043620780000a2060753900c00203c0a00031e018030000560140380f0120180e80800000c008110040140a027002000220a80000001802d0000100300008a0000005000016802cc300200a373a0064000080000080390e000000000010050043b00000a0dc0240280b0041680603c000038040000020045b804cd80495007a0100040003700513400000000000000010007d40182a02200c0480100603400001004000258200020000103c4420242480d0140020500b008000060030080000002103601400000014010081220020076a5250000000000101c0100180301000c0180900000404800e340000017f0015040100800a0000080f4d200800000056000000000920186f800001150005a80a40380b17300000025d58041308000004b887000001008008010000f0000000075d34d40002b0000000101500800c02800002018008020200bc020002925400100800e1497d0000060080185200003c1480a02412019d5900e1f80908100200407b28000008006f0000c2c0380400c008000010029480a4d200002d3780102e01000048000000020110000009acd4)))

private def factorIndex (i : Nat) : Nat :=
  let k := i / 2978
  (factorIndexBlock0 k >>> ((i % 2978) * 11)) % 2048

private def factorOfIndexBlock0 (k : Nat) : Nat :=
  (if k < 1 then 0x61bb000610900060f500060df00060bf00060ad0006085000602f00060230005f570005f330005f110005e9f0005e850005e730005e450005e130005dd70005d950005d670005d470005d130005ced0005cd10005cbf0005c6f0005c330005c0f0005c090005beb0005ba30005abb0005a0d00059ff00058f10005873000585d0005827000571f000570100056f300056b9000568f0005689000564b00056390005633000561500055d90005563000554f00054eb00054c5000549d000541100053b9000539f0005345000531d000529300051a700051a100051710005135000510700050c900050830005045000501d0004ffd0004fd90004fbb0004faf0004f910004f850004f6d0004f630004f3f0004f070004ecd0004eb30004e950004e530004e4f0004dd70004db10004d8d0004d590004c8d0004c730004c5d0004be30004bdd0004bb50004bad0004b770004b490004b3b0004ac30004a5d0004a4100049d300049970004945000491f00048ef00048a1000489b000489700047f30004771000474b0004717000470f00046c700046b10004681000467b000467900046450004639000462500045ef000458f000454900045410004531000451100044fb00044f900044db00044ad000445300043cf00043bd00043af00043a5000431f00042850004283000411500040a9000406d000403f0004031000401b0003ffd0003f910003f670003f3b0003f0d0003ee70003ebd0003e650003e630003e0f0003dcf0003d910003d6f0003d430003d190003d030003c710003c530003c4f0003c010003bf30003be30003bb90003b9f0003b590003b390003b210003af30003aa90003a870003a4b0003a1500039fb00039e5000399b00039830003979000394d000393d000392f00038ff00038e100038c900038b7000385700038530003835000383300037f700037df0003745000373f00036d1000368b000366b000364f000363b00036350003631000360500035ef00035dd00035bd00035a1000357b000353b000351d000348b00034690003463000345500034370003419000341300033eb00033c100033b900033ad00033a10003379000335b0003325000329f000327b000327700032630003229000320900031ff00031d500031b1000319f00031990003191000317f000314b0003143000311900030df00030d100030bf00030b900030a90003071000303b000302300030010002fe70002fdd0002fcf0002fc30002f830002f810002f4b0002f450002f110002f050002eeb0002ecd0002ec10002eb10002e3f0002e2d0002e190002e030002e010002da90002d9d0002d610002d490002ccf0002ccb0002cb30002cad0002c810002c570002c2f0002bf30002beb0002ba30002b990002b6f0002b6d0002b4f0002b3f0002b270002abb0002a9d0002a970002a6b0002a550002a1300029bf00029830002975000296f0002965000292300029210002911000290500028db00028d900028d500028c100028bd000289f0002881000285d000285b000283d0002831000281b00028130002807000280300027c100027af00027a7000279500027730002755000274d00026f500026ef00026cb00026c300026b3000268f000267b000266f000263f000261500025f900025f700025e100025d90002597000258d0002573000254f000253100025190002513000250700024dd0002485000246b000245f000244d0002441000243d0002419000240b00023e300023d500023c900023b1000238f0002383000236b0002363000235300023510002335000232f000230b000230900022f700022ed00022db00022a3000229f000229d00022730002263000224b0002231000222b00022250002221000221b00021f500021f100021e500021c100021b500021af00021970002185000217d000215b000214f000213500020ff00020ed00020e300020c500020a100020650002063000205f00020330002029000201d000201b00020110001fbb0001fb50001faf0001fa50001f9d0001f910001f7b0001f510001f490001f390001f0f0001f0d0001edd0001ec70001ead0001e8f0001e890001e710001e170001e130001ddb0001dc50001db70001d7d0001d7b0001d710001d690001d230001d1b0001cf90001cb70001ca30001c810001c730001c550001c4f0001c3d0001c2d0001c270001bef0001bd70001bc50001ba70001b9d0001b7f0001b730001b6b0001b470001b3b0001b370001b310001b2f0001afb0001af30001acf0001ab90001aad0001aa70001a930001a890001a870001a7d0001a7b0001a6b0001a690001a510001a210001a050001a0300019ed00019db00019cf00019b500019b100019ab00019a300019810001951000191b000191500018f500018df00018d900018d700018c1000189d000188f000187f000187d0001877000187100018670001855000184d000184300018370001835000180700017f300017e100017cb00017c900017bf000179f000179b000177b00017770001763000175d00017410001733000170f00016f900016f700016ed00016e100016db00016d300016cf00016bd00016af00016a9000169f00016930001675000166f00016690001655000164f0001645000163d000163900016330001625000161b000161900016150001613000160f000160900015c500015c100015bb0001597000158f000157d00015670001565000155f0001541000153d00015250001517000150b00014e300014cb00014bd00014b700014b1000149f0001499000148d0001471000146b000144d00014450001433000142100013ff00013f300013ed00013eb00013df00013d900013c300013af000139f000139d00013870001381000137b000136d000135d0001357000134f00013370001319000130d000130700012fd00012d100012cd00012c100012bf00012b500012b300012af000128f000127d00012790001271000125f0001253000124100012310001223000121f000121d000120d00011fb00011f500011ef00011d100011c300011ab00011a700011a500011a1000119b000118d00011830001181000116f0001169000116300011470001145000112d0001127000110b000110500010f100010c900010af00010a500010930001091000108700010850001079000107300010690001051000103f000103d000102b00010250001021000100f00010030000ffd0000ffb0000fef0000fd90000fd30000fd10000fb50000fad0000fa10000f950000f7f0000f6b0000f5b0000f530000f4f0000f4d0000f470000f430000f290000f250000f0d0000f0b0000ef90000eef0000eed0000ed50000ed10000ec30000eb90000eb70000eb10000e9b0000e950000e8f0000e710000e6b0000e5d0000e570000e3b0000e350000e2f0000e270000e210000e1d0000e170000e090000dff0000dfd0000df30000ddb0000dd30000dbd0000db70000da30000d8d0000d8b0000d870000d850000d790000d690000d550000d4f0000d3f0000d3d0000d2d0000d2b0000d210000d1f0000d130000d0f0000d030000cfb0000cf10000ce50000ce30000cc70000cbb0000cb90000cb30000c9d0000c910000c890000c830000c770000c730000c6d0000c610000c5f0000c5b0000c410000c310000c250000c110000c0b0000c070000bf50000be90000be10000bdd0000bcf0000bcb0000bc30000bb90000bb70000b9b0000b990000b930000b8d0000b890000b7b0000b6f0000b650000b5d0000b510000b3f0000b2d0000b230000b1b0000b150000b110000b030000af30000af10000aed0000ae70000ad90000acf0000ac10000ab50000aa90000a9f0000a970000a930000a8b0000a850000a810000a7b0000a750000a6f0000a670000a630000a490000a3d0000a390000a310000a210000a1f0000a1300009fd00009f700009f500009ef00009eb00009e300009d900009c700009ad00009a9000099b000098f000098900009850000977000096b000095f00009590000955000094f000094d000094900009430000935000092f000092b00009250000923000091d0000907000090500008f900008f500008ef00008e100008dd00008db00008cb00008c300008bf00008ad00008a5000089f00008710000869000085f000085d0000859000085300008510000841000083f00008330000829000082700008230000815000080f000080500007f700007ed00007eb00007e100007db00007d300007cf00007cd00007c900007c300007bb00007b5000079f000079d000078d000078b00007790000773000076d0000761000075700007550000751000074f000074b00007370000727000071f0000713000070900006fd00006fb00006f700006f100006df00006d900006d300006cd00006c500006bb00006b900006ad00006a300006a1000069d0000683000067f00006790000665000065b00006550000653000064d000064900006470000641000063d000062f000062b0000623000061f00006170000611000060d000060700005fb00005f300005e700005db00005d500005d100005cf00005cb00005c900005bf00005b300005ad00005ab00005a700005950000593000058f000058100005770000565000055d00005570000551000052f00005290000527000051b000051700005150000511000050b0000509000050300004ff00004fd00004eb00004e100004d500004cf00004cd00004c700004c100004bd00004b100004a900004a3000049d0000493000048b0000481000047f00004690000463000045d0000455000044f000044900004450000443000043f000042d00004270000425000041b0000419000040f0000409000040700003fd00003fb00003f500003f100003e500003df00003d700003d100003cb00003c700003b900003b300003ad00003a900003a10000397000038f000038b000037700003730000371000036d000035f000035b000035900003550000347000033d000033b00003370000335000032b0000329000031d00003130000305000030100002f900002f500002ef00002e700002e300002dd00002d700002cf00002c500002bd00002b300002ab00002a500002a100002950000293000028d0000287000028300002810000277000026b00002690000265000025f000025900002570000251000024b0000241000023b00002390000233000022d0000223000021d000020b000020900001fd00001f700001f300001eb00001e700001df00001d300001cf00001cd00001c900001c100001bb00001b700001b100001af00001a500001a300001990000191000018d0000185000017f000017b0000175000016f00001670000161000015d000015b0000151000014b000013d0000139000013700001330000125000011b00001190000115000010f000010d0000107000010100000fb00000f100000ef00000e900000e500000e300000df00000d300000c700000c500000c100000bf00000b500000b300000ad00000a700000a3000009d00000970000095000008b00000890000083000007f0000071000006d000006b00000670000065000006100000590000053000004f000004900000470000043000003d000003b0000035000002f000002b00000290000025000001f000001d0000017000001300000110000001 else 0x822a985640fff35892ee713f1ff311b157b0f0152f0dc5c3d0c76f8d0b5f9510ad11db08bf58b07f3a65074b5890744c5b05fd03b05415ad052a56f04dfb3304c294704b76c104b2b4b046b1bd0386be10374b8d0349ceb0347a59031338502e938502bad1f02ba6f30270cfd024995902473a502465cf024322d023fe6d02344a50220af3021ad2902189f302019f101eef9301e33df01c9f7901b344f01b1aa501afd2b01a6c0901a2d51019f6d50192dd9015e6cb015782301565c501540d3015407b014788d01295b901245a10111ec9010b90b00f71f900f50d100f47b900f2cff00f021b00ed4fd00e8de700e74b500e476f00dc8bf00d154b00c6a0900c0a6300bbbd700bac7100b527900b2fab00adf2d00adb7300a5ac100a423700a2619009f935009ea55009c9f1009a67f0093a3d009398f00937610093055008f49d008f221008ef6d008ef4f008cdef008cdaf008b645008a2b10089f75008886100881110086b090084db7008484d0083c2700814f1007ff0f007d41d007c66d0079f3300752cf00745b70073db30072593007177100708d3006e093006c5db006984b0066eb700648230063751006247f00621af0060ab1005f74d005ea39005e8b5005db45005d883005cb8b005bfd9005bddb005adb5005a7a50059945005830700574bb0055eaf005536f0054e5300535f3005284f00511070050383004fa03004f463004d7a9004d3a1004d059004cc99004c7c9004becf004b781004b64d004b641004ad2f004a84f004a16d0049df500499db004995b00487d900473f9004674100461f3004581d00453370044f170044e2d0043c2d0043b5300435b9004247b004170b003fdd9003ea95003ea5b003e767003dcb5003da41003d651003ba9b003b2ed003b2b500395ed0038fa70038f7d0038d490038b9700384fd00380dd0037ccf0036c3500366e90035a3b003530300342550033ebf0033d450033cf10033acf003360500334b5003294100320e90031edf0031d6f0031c61003191f003182f0030cfb003047f0030203002f9ad002f8a3002f705002f4d7002f35d002f18f002f023002f01b002ef87002ebe5002eab9002ea71002e37f002e285002df97002dabb002d6b9002d589002d2db002ca13002c94b002c8c7002c5e1002c225002c20f002b90f002aec3002a9bf002a23f0029c650029b4b0029825002941f0028b8f0028aa100289cd002875700286c100280930027c170027a6d002782f0026fd50026ddf002682500267530025fbb0025c91002573f002563f0024dc30024709002421d002382b0023719002366f002261b00220090021d0100217b7002102b0020fcf0020f690020437002030900202930020197001ffff001fd2d001f6cd001f271001efdf001e0a9001da19001d66f001caa5001ca03001c9ab001c8e9001c805001c051001bceb001b565001b3b3001b385001b2d5001aef1001aeb5001abe1001a6a1001a569001a3cb0019f9d0019e890019cc90019b790019b670019ad500199f9001979b00196bb00195e900195df0018f730018ead0018dcf0018941001880900185d10018445001831100179f500179b9001773b00175eb00173ff00173d5001714f00170350016fd90016e070016bfb0016bd300168d10016333001626100161050015f3d0015ef90015dbd0015daf0015d1b0015c8b0015c190015aab0015a910015221001514f00150b90014f570014e1300147830014651001447700143c9001430b00142e1001428b0013e1f0013cc90013c0d0013a8f0013a810013a59001381d00133c300132670013265001316f00130270012e2f0012e050012cd90012ca10012c1f0012b7b001297d001292f00128a1001285d00126890012487001228d00121f700120d30011f330011ae5001197500118270011813001169500112eb00111fd0010fd90010f3f0010f070010ec10010e4d0010e070010c5b0010b5f001095b00108f500108b300106010010489001013b001001b000ff9d000ff8f000fd85000fd55000fd31000fcb5000fca7000fb17000fb0f000fa21000f9e9000f755000f5db000f5b7000f547000f30b000f2ff000f281000f23b000ef45000ee0f000ec21000e903000e6ef000e56d000e431000e357000e2f3000e287000e1ef000e183000e02d000e017000dfc3000dea1000dd23000dbaf000db25000da15000da0f000d96f000d855000d67b000d5df000d565000d4dd000d355000d2e9000d2b3000d279000cf9d000cf3b000cd93000cc2f000cb87000cb63000c9df000c8e3000c8d1000c895000c83f000c829000c773000c5d7000c5a7000c499000c3ef000c3e9000c37f000c347000c18b000c115000c037000c013000beb5000beb1000bd71000bd67000bc83000bbf9000babf000ba61000b9b7000b91d000b89f000b855000b7d3000b755000b6e1000b69b000b647000b633000b5ed000b5d5000b52d000b43d000b3f9000b387000b31d000b2bd000b1d3000b1b9000b165000b141000b11f000b051000add1000ad45000acf7000acab000ac61000ac27000ab0d000aabf000aa8d000aa47000a913000a897000a87d000a855000a82b000a81d000a72d000a693000a691000a5f7000a52b000a529000a44b000a421000a349000a2d7000a2c5000a213000a17d000a0ab000a099000a0210009f430009f3b0009efb0009da50009cf10009c670009b170009af30009a4f0009a1b00098bf000976f00095570009497000944f00093c700093a700092d500092ad000917b0009073000906d00090430008f150008ef70008ee70008e010008df50008dd30008dad0008c6f0008c1d0008a5b0008a4f000896300089090008843000872f00086d10008699000862f000860f000850d00083ed00083d5000835d0008353000834100082fd00082f900082c70008261000823f000821500081b300081af00081a7000819b00080e100080ab000803f0007fcf0007fc30007f130007efb0007edf0007eb90007e9b0007e790007e6b0007dfb0007dcb0007db70007d1d0007c8b0007c1b0007bf10007be90007b9b0007a1500079a3000792500078970007877000786d000782b00076df000760f00075910007439000742d00073e500073bd0007385000736100072c700072a3000712100070ff00070cf00070570006fe90006fe30006fd30006fbf0006faf0006fa30006f8f0006f170006db70006db10006d7f0006d390006cfd0006cb30006caf0006c910006c650006be10006b9f0006b110006ae100069b500069a3000699700069590006859000680300067e500067bd0006781000671f000665b00065ff00064c700063e50006377000630500062830006221000620900061ff)

private def factorOfIndex (i : Nat) : Nat :=
  let k := i / 1170
  (factorOfIndexBlock0 k >>> ((i % 1170) * 28)) % 268435456

def witness (n : Nat) : Nat :=
  let bucket := factorBucket (n % 15015)
  if Nat.blt bucket 14 then bucket else
  factorOfIndex (factorIndex ((n + bucket - 14) % 15859))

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

theorem replay (front : List State) (saved : savedStates front) (s : State) (depth : Nat)
    (completed : walk witness (fun t => front.contains t) depth s = true) : impossible s := by
  intro P q0 C Q fit
  exact walk_sound witness (fun t => front.contains t)
    (fun t ht => @saved_mem front saved t (List.contains_iff_mem.mp ht)) depth s completed C Q fit

private def prefix0 : State := ⟨1048573, [103, 127, 5023, 5503, 8191, 34303, 1015423, 1048573], 1, 579614058312883377008063497959205924544646813964350714622897029120, 289939579966987740902828799057224423622943290540097529701741450235, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert0 : impossible prefix0 :=
  replay [] True.intro prefix0 10 (by decide +kernel)

private def prefix1 : State := ⟨1015423, [103, 127, 5023, 5503, 8191, 34303, 524287, 1015423], 1, 552764095154832541154046827366696031510076364628868076666880, 276508721821931082435680490587898433035128017353200520804695, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert1 : impossible prefix1 :=
  replay [prefix0] ⟨cert0, True.intro⟩ prefix1 13 (by decide +kernel)

private def prefix2 : State := ⟨262111, [67, 103, 127, 5023, 5503, 63463, 131071, 262111], 1, 65993626157492323702670207016100268104288647135538981109760, 33012096360265207999116180819771038906939754592619389545695, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert2 : impossible prefix2 :=
  replay [] True.intro prefix2 13 (by decide +kernel)

private def prefix3 : State := ⟨68071, [103, 5023, 5503, 7933, 8191, 68071], 1, 2060374807523428634627238494637504912242843320320, 1030677455249248011165028204855628474749352783615, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert3 : impossible prefix3 :=
  replay [] True.intro prefix3 13 (by decide +kernel)

private def prefix4 : State := ⟨63463, [67, 103, 127, 5023, 5503, 8191, 63463], 1, 1920901791994753714713583614756061401906507939840, 960906749459873169669406721874994489474492452095, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert4 : impossible prefix4 :=
  replay [prefix2] ⟨cert2, True.intro⟩ prefix4 14 (by decide +kernel)

private def prefix5 : State := ⟨55207, [127, 5023, 5503, 7933, 8191, 55207], 1, 1671012639172544483201618621635141779220573716480, 835900901587243245323084898201358599190367691455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert5 : impossible prefix5 :=
  replay [] True.intro prefix5 15 (by decide +kernel)

private def prefix6 : State := ⟨7933, [67, 103, 127, 5023, 5503, 7933], 1, 3694773131706315144264827301275558215680, 1848518153323739297821941547586792448215, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert6 : impossible prefix6 :=
  replay [prefix3, prefix4, prefix5, prefix1] ⟨cert3, cert4, cert5, cert1, True.intro⟩ prefix6 14 (by decide +kernel)

private def prefix7 : State := ⟨5023, [43, 67, 103, 127, 3967, 5023], 1, 84609115585720528853063832698880, 42343500002685568545113882912285, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert7 : impossible prefix7 :=
  replay [prefix6] ⟨cert6, True.intro⟩ prefix7 18 (by decide +kernel)

private def prefix8 : State := ⟨524221, [43, 157, 2143, 3967, 52321, 131071, 524221], 1, 7292049375901600040243880302123589194236617185182539180933120, 3647701763750442752523195290064321787063737163597443075140135, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert8 : impossible prefix8 :=
  replay [] True.intro prefix8 17 (by decide +kernel)

private def prefix9 : State := ⟨262111, [43, 157, 2143, 3967, 52321, 131071, 262111], 1, 13910231497155022185722614278156180385860603303910440960, 6958328193167467065461313625482996268870833414909824435, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert9 : impossible prefix9 :=
  replay [prefix8] ⟨cert8, True.intro⟩ prefix9 17 (by decide +kernel)

private def prefix10 : State := ⟨131071, [43, 157, 2143, 8191, 52321, 126943, 131071], 1, 6736892729729455867508437411969914246210354450813419520, 3369988500388223965002825274634364812462163763401375155, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert10 : impossible prefix10 :=
  replay [] True.intro prefix10 14 (by decide +kernel)

private def prefix11 : State := ⟨1048573, [43, 103, 2143, 3967, 16381, 131071, 638047, 1048573], 1, 222782694054736074177502045227435867455084510456834797118423040, 111442315182568368598244722403866313929255717985861272693158245, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert11 : impossible prefix11 :=
  replay [] True.intro prefix11 13 (by decide +kernel)

private def prefix12 : State := ⟨672901, [43, 103, 127, 3967, 16381, 131071, 524287, 672901], 1, 224068513993081274391481261507846160124155879245259735040, 112085635313703979131922148597098112587666745426346801395, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert12 : impossible prefix12 :=
  replay [] True.intro prefix12 15 (by decide +kernel)

private def prefix13 : State := ⟨566911, [127, 157, 2143, 3967, 16381, 131071, 524287, 566911], 1, 188775080776763468421588024591896119090603769664362250240, 94430799777868121036611800522408925094756498082772490345, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert13 : impossible prefix13 :=
  replay [] True.intro prefix13 15 (by decide +kernel)

private def prefix14 : State := ⟨699007, [103, 157, 2143, 3967, 16381, 131071, 524287, 699007], 1, 232761507365523888247977467215250554606860958712368988160, 116434131742598506081975662578019293158380161004715996265, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert14 : impossible prefix14 :=
  replay [] True.intro prefix14 12 (by decide +kernel)

private def prefix15 : State := ⟨524287, [43, 127, 2143, 3967, 16381, 131071, 517471, 524287], 1, 172312137685766654315054185237951690100144138588981821440, 86195541084673245819778669011769870187222932381609041545, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert15 : impossible prefix15 :=
  replay [] True.intro prefix15 13 (by decide +kernel)

private def prefix16 : State := ⟨524287, [43, 103, 127, 157, 2143, 16381, 126943, 524287], 1, 322501149801528888989394799474315210262920078295040, 161324723281452351735975833386704556888025705836535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert16 : impossible prefix16 :=
  replay [] True.intro prefix16 13 (by decide +kernel)

private def prefix17 : State := ⟨131071, [43, 103, 127, 157, 2143, 3967, 16381, 131071], 1, 635124838120606111729177431533422631756759040, 317709129633419116070904394421080365757604585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert17 : impossible prefix17 :=
  replay [prefix12, prefix13, prefix14, prefix11, prefix15] ⟨cert12, cert13, cert14, cert11, cert15, True.intro⟩ prefix17 16 (by decide +kernel)

private def prefix18 : State := ⟨26161, [43, 157, 2143, 3967, 8191, 26161], 1, 7738435920075107954516247227271342981120, 3871123372046136053614356621205275536435, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert18 : impossible prefix18 :=
  replay [prefix10, prefix9] ⟨cert10, cert9, True.intro⟩ prefix18 18 (by decide +kernel)

private def prefix19 : State := ⟨1034941, [127, 2143, 3967, 5503, 131071, 524287, 1034941], 1, 7313974504442429808875237273452814556746548353777197383680, 3658664353085957134874914062717031676679379121497397648585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert19 : impossible prefix19 :=
  replay [] True.intro prefix19 13 (by decide +kernel)

private def prefix20 : State := ⟨517471, [127, 2143, 3967, 5503, 131071, 517471], 1, 13479305382788359834245474134692346088998830080, 6742762884016669575675176325965887503382314755, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert20 : impossible prefix20 :=
  replay [prefix19] ⟨cert19, True.intro⟩ prefix20 16 (by decide +kernel)

private def prefix21 : State := ⟨131071, [103, 127, 157, 2143, 3967, 5503, 131071], 1, 26048376304009414681848436504182537584640, 13030223691794650474471373904945180509405, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert21 : impossible prefix21 :=
  replay [prefix20] ⟨cert20, True.intro⟩ prefix21 14 (by decide +kernel)

private def prefix22 : State := ⟨7933, [43, 103, 127, 157, 2143, 7933], 1, 286473531495707944500980675531243520, 143312212218227312466684533590640105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert22 : impossible prefix22 :=
  replay [] True.intro prefix22 16 (by decide +kernel)

private def prefix23 : State := ⟨8191, [43, 103, 127, 157, 2143, 3967, 8191], 1, 295789156795165046805146671786229760, 147973065710260924797001514514172835, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert23 : impossible prefix23 :=
  replay [prefix18, prefix17, prefix16] ⟨cert18, cert17, cert16, True.intro⟩ prefix23 16 (by decide +kernel)

private def prefix24 : State := ⟨1048573, [127, 157, 2143, 5503, 13183, 16381, 253951, 1048573], 1, 12371540096900873571043640081151430073706922323252436386447360, 6188598870084721699780451160184117417789201603909581073659845, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert24 : impossible prefix24 :=
  replay [] True.intro prefix24 11 (by decide +kernel)

private def prefix25 : State := ⟨63487, [157, 2143, 5503, 16381, 52321, 63487], 1, 584121049196939408189523841758511481046880802800926720, 292196881497412115337834211706057577018587524029914105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert25 : impossible prefix25 :=
  replay [] True.intro prefix25 14 (by decide +kernel)

private def prefix26 : State := ⟨13183, [31, 127, 157, 2143, 5503, 8191, 13183], 1, 5409239434098729258529009999860486635520, 2706040150163047353947211223851624321245, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert26 : impossible prefix26 :=
  replay [prefix24] ⟨cert24, True.intro⟩ prefix26 14 (by decide +kernel)

private def prefix27 : State := ⟨262111, [103, 157, 2143, 5503, 7873, 131071, 262111], 1, 110989335711252159236897214515328671744757155758080, 55520337263881771555275148294675692575909903600195, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert27 : impossible prefix27 :=
  replay [] True.intro prefix27 14 (by decide +kernel)

private def prefix28 : State := ⟨7873, [103, 157, 2143, 5503, 7873], 1, 394361471010350664209693841461084160, 197298284670158464513291345687958045, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert28 : impossible prefix28 :=
  replay [prefix27] ⟨cert27, True.intro⟩ prefix28 18 (by decide +kernel)

private def prefix29 : State := ⟨16381, [31, 43, 103, 127, 2143, 5023, 16381], 1, 6135177586766837307190486338876745973760, 3069192014911801381978245961153574325815, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert29 : impossible prefix29 :=
  replay [] True.intro prefix29 18 (by decide +kernel)

private def prefix30 : State := ⟨3967, [43, 103, 127, 157, 2143, 3967], 1, 36107074804097295752581380833280, 18065323612533381125259615982685, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert30 : impossible prefix30 :=
  replay [prefix22, prefix23, prefix21] ⟨cert22, cert23, cert21, True.intro⟩ prefix30 13 (by decide +kernel)

private def prefix31 : State := ⟨5023, [31, 43, 103, 127, 2143, 5023], 1, 45716215679381253493187716055040, 22874242628120789864426279576765, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert31 : impossible prefix31 :=
  replay [prefix29] ⟨cert29, True.intro⟩ prefix31 13 (by decide +kernel)

private def prefix32 : State := ⟨2143, [31, 43, 103, 127, 157, 2143], 1, 9099565222806778163452968960, 4553900582942621912089643555, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert32 : impossible prefix32 :=
  replay [prefix30, prefix31, prefix28, prefix26, prefix25] ⟨cert30, cert31, cert28, cert26, cert25, True.intro⟩ prefix32 14 (by decide +kernel)

private def prefix33 : State := ⟨103, [31, 43, 67, 79, 103], 1, 209859582535831388160, 106575652636074837215, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert33 : impossible prefix33 :=
  replay [prefix32, prefix7] ⟨cert32, cert7, True.intro⟩ prefix33 17 (by decide +kernel)

private def prefix34 : State := ⟨50647, [43, 127, 8191, 34687, 40063, 50647], 1, 894230512709699135490969770322611142302336286720, 447324443566713733505782454722169195238357154445, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert34 : impossible prefix34 :=
  replay [] True.intro prefix34 13 (by decide +kernel)

private def prefix35 : State := ⟨524221, [13, 43, 271, 15583, 131071, 318007, 524221], 1, 1133920677810487166053240413109070601119636757938221634027520, 567221550407357415275546993491682658347594037767640611196935, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert35 : impossible prefix35 :=
  replay [] True.intro prefix35 14 (by decide +kernel)

private def prefix36 : State := ⟨450943, [43, 127, 313, 15583, 131071, 262111, 450943], 1, 3067269946362957337214728256630433965146294799176826880, 1534345902885262791724894138375295989362348254989659515, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert36 : impossible prefix36 :=
  replay [] True.intro prefix36 17 (by decide +kernel)

private def prefix37 : State := ⟨318007, [13, 43, 271, 15583, 131071, 262111, 318007], 1, 2163054350657712125880333929344954239081222760468316160, 1082027523520342403825003182802067559955808786308905235, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert37 : impossible prefix37 :=
  replay [prefix35] ⟨cert35, True.intro⟩ prefix37 13 (by decide +kernel)

private def prefix38 : State := ⟨262111, [13, 43, 127, 271, 313, 15583, 131071, 262111], 1, 6801886589827023615381795204350061127648432619520, 3402527376819825990701472555013152414744986073605, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert38 : impossible prefix38 :=
  replay [prefix36, prefix37] ⟨cert36, cert37, True.intro⟩ prefix38 13 (by decide +kernel)

private def prefix39 : State := ⟨318007, [13, 43, 271, 8191, 15583, 131071, 318007], 1, 8252404890496093753358617420587207907616678215680, 4128127104624919991244179690291775469002860567885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert39 : impossible prefix39 :=
  replay [] True.intro prefix39 10 (by decide +kernel)

private def prefix40 : State := ⟨131071, [13, 127, 271, 8191, 15583, 107671, 131071], 1, 2794121340876630168460004323505905039586749317120, 1397703740741775370910866966555471283723336279405, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert40 : impossible prefix40 :=
  replay [] True.intro prefix40 14 (by decide +kernel)

private def prefix41 : State := ⟨131071, [13, 43, 127, 271, 313, 8191, 15583, 131071], 1, 25950305937259734828553424506890417560616960, 12981246024851402614546785732049217372582555, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert41 : impossible prefix41 :=
  replay [prefix38, prefix39] ⟨cert38, cert39, True.intro⟩ prefix41 15 (by decide +kernel)

private def prefix42 : State := ⟨16381, [13, 43, 127, 271, 313, 487, 16381], 1, 208123220733641097658890816353615216640, 104111596847376773621574010698818457935, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert42 : impossible prefix42 :=
  replay [] True.intro prefix42 14 (by decide +kernel)

private def prefix43 : State := ⟨34687, [13, 43, 127, 313, 487, 8191, 34687], 1, 440689676523534513221316361718606069760, 220457784008604978121698169166101938245, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert43 : impossible prefix43 :=
  replay [prefix34] ⟨cert34, True.intro⟩ prefix43 14 (by decide +kernel)

private def prefix44 : State := ⟨15583, [13, 43, 127, 271, 313, 8191, 15583], 1, 197985122201993826511790653281329479680, 99039803044543816821011403987527503205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert44 : impossible prefix44 :=
  replay [prefix41, prefix40] ⟨cert41, cert40, True.intro⟩ prefix44 12 (by decide +kernel)

private def prefix45 : State := ⟨524221, [13, 541, 5503, 15493, 40063, 131071, 524221], 1, 868243295837411544707575230157535915554636690940720933146460160, 434321948211041699007707724847135589535345130318972775667766985, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert45 : impossible prefix45 :=
  replay [] True.intro prefix45 12 (by decide +kernel)

private def prefix46 : State := ⟨131071, [13, 541, 5503, 8191, 15493, 40063, 131071], 1, 6318868119191850875261632446955415769853447309885440, 3160909886544123608349490097518613512545087669206435, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert46 : impossible prefix46 :=
  replay [prefix45] ⟨cert45, True.intro⟩ prefix46 12 (by decide +kernel)

private def prefix47 : State := ⟨69247, [13, 313, 5503, 8191, 15493, 69247], 1, 83326337344691640921316497944179935430720880640, 41683386766094586930052429591011598786829391965, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert47 : impossible prefix47 :=
  replay [] True.intro prefix47 13 (by decide +kernel)

private def prefix48 : State := ⟨318007, [13, 541, 5503, 16381, 31231, 131071, 318007], 1, 1656251160457614416616577003936377938267826781288692449280, 828506857492774947225082064382811728997040346538857847805, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert48 : impossible prefix48 :=
  replay [] True.intro prefix48 15 (by decide +kernel)

private def prefix49 : State := ⟨101503, [127, 541, 5503, 16381, 40063, 101503], 1, 5173874522760102860101534878269204735338526005002240, 2588148968231504055163623361291453013677219780144235, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert49 : impossible prefix49 :=
  replay [] True.intro prefix49 15 (by decide +kernel)

private def prefix50 : State := ⟨131071, [13, 61, 127, 541, 5503, 16381, 40063, 131071], 1, 6681018299251381246839813008004622508179887300280320, 3342081252919337044366681552149513196217716459644395, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert50 : impossible prefix50 :=
  replay [] True.intro prefix50 18 (by decide +kernel)

private def prefix51 : State := ⟨56263, [61, 127, 5503, 16381, 40063, 56263], 1, 2867895611488950458314477837237335821534982140067840, 1434608094338188158533944229986709958410307246980435, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert51 : impossible prefix51 :=
  replay [] True.intro prefix51 14 (by decide +kernel)

private def prefix52 : State := ⟨40063, [13, 61, 127, 541, 5503, 16381, 40063], 1, 50972124475489664053648475708043079438628290560, 25498250970232446875103429073933312450639092245, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert52 : impossible prefix52 :=
  replay [prefix49, prefix50, prefix51] ⟨cert49, cert50, cert51, True.intro⟩ prefix52 16 (by decide +kernel)

private def prefix53 : State := ⟨16381, [13, 61, 127, 313, 541, 5503, 16381], 1, 1272267483912980832009995899262257374167040, 636453859427213310912897912635931219595115, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert53 : impossible prefix53 :=
  replay [prefix52, prefix48] ⟨cert52, cert48, True.intro⟩ prefix53 13 (by decide +kernel)

private def prefix54 : State := ⟨40063, [43, 61, 541, 26407, 40063], 1, 6017415838243648404919259415892710087720960, 3010219273865662825740474053653306696244555, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert54 : impossible prefix54 :=
  replay [] True.intro prefix54 15 (by decide +kernel)

private def prefix55 : State := ⟨16777183, [13, 61, 2503, 131071, 699007, 4431871, 16777183], 1, 15404433378753713099823828262855922762675349673686911822950563840, 7705739166384931061790629966172406483673559905368874131023158255, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert55 : impossible prefix55 :=
  replay [] True.intro prefix55 12 (by decide +kernel)

private def prefix56 : State := ⟨4431871, [13, 61, 2503, 131071, 524287, 699007, 4431871], 1, 918177530791443492532705623473875160615473352005134581760, 459298749163368550118969910870758606118414510074121151985, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert56 : impossible prefix56 :=
  replay [prefix55] ⟨cert55, True.intro⟩ prefix56 14 (by decide +kernel)

private def prefix57 : State := ⟨4194271, [13, 61, 541, 2503, 524287, 699007, 4194271], 1, 868952512262919434566733037592019200388680595256649973760, 434674976765386666731960846116190559166295351462868435985, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert57 : impossible prefix57 :=
  replay [] True.intro prefix57 13 (by decide +kernel)

private def prefix58 : State := ⟨4431871, [13, 61, 127, 524287, 861031, 4194271, 4431871], 1, 4743734758855564108573463145073760012852092305902747746440314880, 2372952326870802359457926114907304918973895779716021700240000855, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert58 : impossible prefix58 :=
  replay [] True.intro prefix58 15 (by decide +kernel)

private def prefix59 : State := ⟨4194271, [13, 43, 61, 127, 541, 2503, 1048573, 4194271], 1, 1303505841984038069923917220060448436968332789453978337280, 652051330547207386042103126713455349083313637158818644915, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert59 : impossible prefix59 :=
  replay [] True.intro prefix59 15 (by decide +kernel)

private def prefix60 : State := ⟨1048573, [13, 43, 61, 127, 541, 2503, 131071, 1048573], 1, 310782381777824153970919678089653803322324539146240, 155462374879259682085898390140612122841684201416365, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert60 : impossible prefix60 :=
  replay [prefix59] ⟨cert59, True.intro⟩ prefix60 12 (by decide +kernel)

private def prefix61 : State := ⟨699007, [13, 61, 541, 2503, 131071, 524287, 699007], 1, 207176003907929536893824014654275926880440895406080, 103635405715411967117041518327306594916326425131535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert61 : impossible prefix61 :=
  replay [prefix56, prefix57] ⟨cert56, cert57, True.intro⟩ prefix61 11 (by decide +kernel)

private def prefix62 : State := ⟨861031, [13, 61, 127, 541, 131071, 524287, 861031], 1, 255197607175958479746673970806915671742984036024320, 127657229496338207569814573483354422384038297409655, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert62 : impossible prefix62 :=
  replay [prefix58] ⟨cert58, True.intro⟩ prefix62 10 (by decide +kernel)

private def prefix63 : State := ⟨499711, [13, 43, 127, 541, 2503, 131071, 499711], 1, 282492659203822187803181099454307737261834240, 141311155405821461618363629702532818620721265, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert63 : impossible prefix63 :=
  replay [] True.intro prefix63 13 (by decide +kernel)

private def prefix64 : State := ⟨524287, [13, 43, 61, 127, 541, 2503, 131071, 524287], 1, 296385740804010164252517874837306478438645760, 148260898267702565377802394435687475113019505, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert64 : impossible prefix64 :=
  replay [prefix60, prefix61, prefix62] ⟨cert60, cert61, cert62, True.intro⟩ prefix64 11 (by decide +kernel)

private def prefix65 : State := ⟨112501, [43, 127, 313, 8191, 31231, 112501], 1, 214575618109148942202205380235216331620283842560, 107338660069232782341610105272691915943826017285, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert65 : impossible prefix65 :=
  replay [] True.intro prefix65 16 (by decide +kernel)

private def prefix66 : State := ⟨107671, [13, 127, 4327, 8191, 31231, 107671], 1, 205363335345578611089543809893923777872564060160, 102730294560176024279815305151207645101711905735, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert66 : impossible prefix66 :=
  replay [] True.intro prefix66 12 (by decide +kernel)

private def prefix67 : State := ⟨131071, [13, 127, 313, 4327, 8191, 20983, 131071], 1, 167964900474339055715409633651260342285547601920, 84021047172520602489424351454894149352462402855, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert67 : impossible prefix67 :=
  replay [] True.intro prefix67 13 (by decide +kernel)

private def prefix68 : State := ⟨71551, [61, 127, 4327, 8191, 40063, 71551], 1, 175063826851968652076332428106295679497923461120, 87573573416063753407088135431694743682401819055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert68 : impossible prefix68 :=
  replay [] True.intro prefix68 16 (by decide +kernel)

private def prefix69 : State := ⟨40063, [13, 43, 61, 127, 4327, 8191, 40063], 1, 2446665737533103925485415196029400708546560, 1223932208020345675211920664025586556196305, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert69 : impossible prefix69 :=
  replay [prefix68] ⟨cert68, True.intro⟩ prefix69 13 (by decide +kernel)

private def prefix70 : State := ⟨31231, [13, 43, 127, 313, 4327, 8191, 31231], 1, 1907304919993857373221857213518127069921280, 954112941833697321282567312936702037704785, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert70 : impossible prefix70 :=
  replay [prefix65, prefix66] ⟨cert65, cert66, True.intro⟩ prefix70 11 (by decide +kernel)

private def prefix71 : State := ⟨5503, [13, 61, 127, 313, 541, 5503], 1, 9480288691542320410814931177308160, 4743398240126178851873681716755065, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert71 : impossible prefix71 :=
  replay [prefix53, prefix47, prefix46] ⟨cert53, cert47, cert46, True.intro⟩ prefix71 14 (by decide +kernel)

private def prefix72 : State := ⟨2503, [13, 43, 61, 127, 541, 2503], 1, 4312980175076666117129467236188160, 2157500598770820582634894664190065, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert72 : impossible prefix72 :=
  replay [prefix63, prefix64] ⟨cert63, cert64, True.intro⟩ prefix72 13 (by decide +kernel)

private def prefix73 : State := ⟨4327, [13, 43, 61, 127, 313, 4327], 1, 7454703753087783927690229312389120, 3729726364714878410332077192149585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert73 : impossible prefix73 :=
  replay [prefix69, prefix70, prefix67] ⟨cert69, cert70, cert67, True.intro⟩ prefix73 13 (by decide +kernel)

private def prefix74 : State := ⟨3301, [43, 61, 313, 541, 3301], 1, 5687484240456530159249800644526080, 2845349371371345882252412020172355, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert74 : impossible prefix74 :=
  replay [prefix54] ⟨cert54, True.intro⟩ prefix74 14 (by decide +kernel)

private def prefix75 : State := ⟨487, [13, 43, 127, 271, 313, 487], 1, 1550828140243074597366855106560, 775928620665471027183788844485, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert75 : impossible prefix75 :=
  replay [prefix42, prefix43, prefix44] ⟨cert42, cert43, cert44, True.intro⟩ prefix75 13 (by decide +kernel)

private def prefix76 : State := ⟨313, [13, 43, 61, 127, 271, 313], 1, 3177926516891546306079621120, 1593282588635464121527287155, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert76 : impossible prefix76 :=
  replay [prefix75, prefix71, prefix72, prefix73, prefix74] ⟨cert75, cert71, cert72, cert73, cert74, True.intro⟩ prefix76 13 (by decide +kernel)

private def prefix77 : State := ⟨15583, [43, 79, 103, 127, 271, 15583], 1, 50662803287611863070183973191680, 25343469947101068490879573086665, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert77 : impossible prefix77 :=
  replay [] True.intro prefix77 15 (by decide +kernel)

private def prefix78 : State := ⟨54001663, [43, 127, 631, 1951, 34687, 524287, 33554167, 54001663], 1, 148886958889608421605647032185651456706738403183077382911344267755520, 74477518776781342765901155582928198448078976215352215949779393359585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert78 : impossible prefix78 :=
  replay [] True.intro prefix78 10 (by decide +kernel)

private def prefix79 : State := ⟨4194271, [43, 103, 127, 631, 1951, 34687, 524287, 4194271], 1, 82168061697262927177037067454037359563218670594293760, 41102818535992457565517711838486308425898499223727385, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert79 : impossible prefix79 :=
  replay [prefix78] ⟨cert78, True.intro⟩ prefix79 12 (by decide +kernel)

private def prefix80 : State := ⟨11184127, [103, 631, 1951, 34687, 131071, 524287, 11184127], 1, 219103129108957603894707168049804100958893868570378240, 109601678709957872644581361087787212890254088118666745, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert80 : impossible prefix80 :=
  replay [] True.intro prefix80 11 (by decide +kernel)

private def prefix81 : State := ⟨524287, [43, 103, 127, 631, 1951, 34687, 131071, 524287], 1, 19590541981364805901247479289382605506561966080, 9799752695043419360722688600351839074275004935, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert81 : impossible prefix81 :=
  replay [prefix79, prefix80] ⟨cert79, cert80, True.intro⟩ prefix81 11 (by decide +kernel)

private def prefix82 : State := ⟨524287, [127, 271, 823, 1951, 5503, 8191, 10111, 524287], 1, 2561373001784936541302585557864961174570123919360, 1281276285124180206173649673392725497026962108345, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert82 : impossible prefix82 :=
  replay [] True.intro prefix82 15 (by decide +kernel)

private def prefix83 : State := ⟨1397761, [79, 823, 8191, 15607, 34687, 131071, 524287, 1397761], 1, 25124963482444031366117386550543258491834966891013461803458887680, 12568237527575527168605157768948167864295430595426675591537560705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert83 : impossible prefix83 :=
  replay [] True.intro prefix83 12 (by decide +kernel)

private def prefix84 : State := ⟨1048447, [79, 127, 823, 5503, 15607, 34687, 131071, 524287, 1048447], 1, 18845996466667057623360086834628483446572011091265381374592286720, 9427313346898345806860093998459250009706202506353598178744993535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert84 : impossible prefix84 :=
  replay [] True.intro prefix84 12 (by decide +kernel)

private def prefix85 : State := ⟨1397761, [79, 823, 8191, 34687, 131071, 499423, 1397761], 1, 23933429264557128755553836175190956743290303239016546531163504640, 11972196317540493098486694708130090655099243037229182878752406945, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert85 : impossible prefix85 :=
  replay [] True.intro prefix85 12 (by decide +kernel)

private def prefix86 : State := ⟨524287, [79, 127, 823, 5503, 8191, 15607, 34687, 131071, 524287], 1, 17975137027937539699975665778968993642576466444940885360640, 8991692805547963613668687113854348393105424028447406667905, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert86 : impossible prefix86 :=
  replay [prefix83, prefix84] ⟨cert83, cert84, True.intro⟩ prefix86 11 (by decide +kernel)

private def prefix87 : State := ⟨499423, [79, 127, 823, 5503, 8191, 34687, 131071, 499423], 1, 17122678442078929571381849109641667711162775378795922718720, 8565267107567383192467592605695888392292561487428239075745, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert87 : impossible prefix87 :=
  replay [prefix85] ⟨cert85, True.intro⟩ prefix87 12 (by decide +kernel)

private def prefix88 : State := ⟨262111, [79, 127, 823, 5503, 15607, 34687, 262111], 1, 68561335744260059521766695378131711355570627679354880, 34296595106385278869017021035329756040865977169688415, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert88 : impossible prefix88 :=
  replay [] True.intro prefix88 15 (by decide +kernel)

private def prefix89 : State := ⟨131071, [79, 127, 823, 5503, 8191, 15607, 34687, 131071], 1, 34284853034854010963393527563035952839997227563745280, 17150325690982159797341317091315154472846788168402815, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert89 : impossible prefix89 :=
  replay [prefix86, prefix87] ⟨cert86, cert87, True.intro⟩ prefix89 14 (by decide +kernel)

private def prefix90 : State := ⟨33554167, [127, 823, 5503, 16381, 34687, 249727, 524287, 2588671, 33554167], 1, 1716481812586775950481911227689883980174313072467616883162166663253886271397990236160, 858633342206628703176572285064842735701265869364614599969491403485465259986635310435, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert90 : impossible prefix90 :=
  replay [] True.intro prefix90 13 (by decide +kernel)

private def prefix91 : State := ⟨1685503, [79, 127, 5503, 16381, 34687, 131071, 249727, 524287, 1685503], 1, 7941250607138298073100979950028411840782727745593041342100199408926720, 3972441139539665206042579491258463289463909279634994794360306990214315, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert91 : impossible prefix91 :=
  replay [] True.intro prefix91 10 (by decide +kernel)

private def prefix92 : State := ⟨524287, [79, 127, 823, 5503, 16381, 34687, 131071, 249727, 524287], 1, 4711499116666764405840021708657120861643002772816345343648071680, 2356828281848009292206883933910804839542800742351093290465995605, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert92 : impossible prefix92 :=
  replay [prefix91, prefix90] ⟨cert91, cert90, True.intro⟩ prefix92 13 (by decide +kernel)

private def prefix93 : State := ⟨16381, [79, 127, 271, 823, 1951, 5503, 16381], 1, 7914669248733496066063822939604104689745920, 3959314483690858994233120560125543893388885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert93 : impossible prefix93 :=
  replay [prefix92] ⟨cert92, True.intro⟩ prefix93 19 (by decide +kernel)

private def prefix94 : State := ⟨8191, [79, 127, 271, 823, 1951, 5503, 8191], 1, 483132050343883290566708762031748546560, 241701635046142420745566238943015926585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert94 : impossible prefix94 :=
  replay [prefix93, prefix88, prefix89, prefix82] ⟨cert93, cert88, cert89, cert82, True.intro⟩ prefix94 14 (by decide +kernel)

private def prefix95 : State := ⟨210943, [43, 127, 8191, 10111, 31231, 69247, 131071, 210943], 1, 17885491541239252242189734517838101326105025509389762560, 8946907162195963576187112250813124981972210467919414765, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert95 : impossible prefix95 :=
  replay [] True.intro prefix95 13 (by decide +kernel)

private def prefix96 : State := ⟨69247, [43, 103, 127, 8191, 10111, 31231, 69247], 1, 646880078852438964390557024875243504580689920, 323594550932578553781679529151916788720705005, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert96 : impossible prefix96 :=
  replay [prefix95] ⟨cert95, True.intro⟩ prefix96 15 (by decide +kernel)

private def prefix97 : State := ⟨2215903, [43, 61, 10111, 26161, 131071, 262111, 524287, 2215903], 1, 21627813297790919293935429338688909572626404968832985771632922460160, 10818856122555803689740617952843879723974840045315223510313516960355, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert97 : impossible prefix97 :=
  replay [] True.intro prefix97 12 (by decide +kernel)

private def prefix98 : State := ⟨524287, [43, 61, 10111, 26161, 69247, 131071, 262111, 524287], 1, 9760266373358646987385477592300437912755428470201319990231040, 4882369003767675611134881785368709606862231805866603145676285, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert98 : impossible prefix98 :=
  replay [prefix97] ⟨cert97, True.intro⟩ prefix98 11 (by decide +kernel)

private def prefix99 : State := ⟨262111, [43, 61, 10111, 26161, 69247, 131071, 262111], 1, 18616230723111433005114512619591594529639107647326126080, 9312397606211246151697222676451465717941188329801431555, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert99 : impossible prefix99 :=
  replay [prefix98] ⟨cert98, True.intro⟩ prefix99 14 (by decide +kernel)

private def prefix100 : State := ⟨499711, [43, 8191, 10111, 26161, 69247, 131071, 499711], 1, 35491522277146641168095254433834982318989659995195310080, 17753957369959398978718065403101122750964702593456219555, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert100 : impossible prefix100 :=
  replay [] True.intro prefix100 16 (by decide +kernel)

private def prefix101 : State := ⟨2096893, [43, 61, 541, 10111, 52321, 131071, 2096893], 1, 117979166291249982353588660186160999529877618478788725828485120, 59016586615255623936615323350584166654369150366128992852680265, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert101 : impossible prefix101 :=
  replay [] True.intro prefix101 16 (by decide +kernel)

private def prefix102 : State := ⟨524287, [43, 61, 541, 8191, 10111, 52321, 131071, 524287], 1, 28135320574904799236342533597271506089121193149731962880, 14074093285945855485871739040669135411980417154382966205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert102 : impossible prefix102 :=
  replay [] True.intro prefix102 10 (by decide +kernel)

private def prefix103 : State := ⟨262111, [43, 61, 541, 10111, 52321, 262111], 1, 107314628934974414550178541194298726681616014376960, 53682158560816698962711130954163654557605133425315, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert103 : impossible prefix103 :=
  replay [] True.intro prefix103 15 (by decide +kernel)

private def prefix104 : State := ⟨131071, [43, 61, 541, 8191, 10111, 52321, 131071], 1, 53663865232286070320782725519698154619448076533760, 26844253788375175211042308965641214472188738523715, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert104 : impossible prefix104 :=
  replay [prefix102, prefix101] ⟨cert102, cert101, True.intro⟩ prefix104 15 (by decide +kernel)

private def prefix105 : State := ⟨69247, [43, 61, 8191, 10111, 26161, 69247], 1, 541869768920898699615322518083571995608350720, 271062631582312047180126097856081941331445155, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert105 : impossible prefix105 :=
  replay [prefix99, prefix100] ⟨cert99, cert100, True.intro⟩ prefix105 14 (by decide +kernel)

private def prefix106 : State := ⟨264007, [43, 103, 127, 10111, 16381, 264007], 1, 1293602227998126845049573386414335826665144320, 647098210476663653966951236572978509273368655, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert106 : impossible prefix106 :=
  replay [] True.intro prefix106 9 (by decide +kernel)

private def prefix107 : State := ⟨16381, [43, 61, 103, 127, 541, 10111, 16381], 1, 4899859958782032533292829711275172823040, 2451064594789773202858072841148069972665, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert107 : impossible prefix107 :=
  replay [prefix106] ⟨cert106, True.intro⟩ prefix107 14 (by decide +kernel)

private def prefix108 : State := ⟨26161, [43, 61, 541, 8191, 10111, 26161], 1, 7825060202762515879380235069367663984640, 3914431406159285560098287259463687110365, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert108 : impossible prefix108 :=
  replay [prefix105, prefix103, prefix104] ⟨cert105, cert103, cert104, True.intro⟩ prefix108 17 (by decide +kernel)

private def prefix109 : State := ⟨20983, [103, 127, 541, 8191, 10111, 20983], 1, 6276319214691867334795308183457345044480, 3139654990078371962369265760686768343595, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert109 : impossible prefix109 :=
  replay [] True.intro prefix109 13 (by decide +kernel)

private def prefix110 : State := ⟨69247, [79, 127, 8191, 13183, 20983, 69247], 1, 566659784263736584906205906481893489277665280, 283467342238984021152834227241166753421666645, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert110 : impossible prefix110 :=
  replay [] True.intro prefix110 16 (by decide +kernel)

private def prefix111 : State := ⟨1294177, [43, 13183, 15493, 69247, 131071, 524287, 1294177], 1, 37211015548429841639407133320645419542380071042642532462755840, 18614027513901930756691403569026857616389371236232804088893055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert111 : impossible prefix111 :=
  replay [] True.intro prefix111 13 (by decide +kernel)

private def prefix112 : State := ⟨524287, [43, 79, 8191, 13183, 15493, 69247, 131071, 524287], 1, 28752625642245380186811345364119479347029597970791137280, 14382907062868472207968000952749784315738396862432885215, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert112 : impossible prefix112 :=
  replay [prefix111] ⟨cert111, True.intro⟩ prefix112 13 (by decide +kernel)

private def prefix113 : State := ⟨499711, [43, 79, 127, 13183, 16381, 69247, 131071, 499711], 1, 28975486790801169920050655742802984169724340179472220160, 14494438101334620331119148896962662121347036929253686215, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert113 : impossible prefix113 :=
  replay [] True.intro prefix113 14 (by decide +kernel)

private def prefix114 : State := ⟨69247, [43, 61, 79, 127, 13183, 16381, 69247], 1, 442385655061405486748640162027562864151101440, 221297170719954117643071890408309230701059015, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert114 : impossible prefix114 :=
  replay [prefix113] ⟨cert113, True.intro⟩ prefix114 14 (by decide +kernel)

private def prefix115 : State := ⟨15493, [43, 79, 541, 8191, 13183, 15493], 1, 6042135093272322387875877711790221557760, 3022525746410006108225047466591312077985, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert115 : impossible prefix115 :=
  replay [prefix112] ⟨cert112, True.intro⟩ prefix115 13 (by decide +kernel)

private def prefix116 : State := ⟨31231, [43, 127, 541, 16273, 16381, 31231], 1, 246286560968220083253430792607535286777282560, 123200979617279951385485834787117338539823945, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert116 : impossible prefix116 :=
  replay [] True.intro prefix116 14 (by decide +kernel)

private def prefix117 : State := ⟨26161, [43, 61, 79, 541, 16381, 26161], 1, 12677030878328276813291832565900026839040, 6341835710047992954205325249458476763415, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert117 : impossible prefix117 :=
  replay [] True.intro prefix117 15 (by decide +kernel)

private def prefix118 : State := ⟨10111, [43, 61, 103, 127, 541, 8191, 10111], 1, 299100229445857192851472940500254720, 149628508319991038572619061177465965, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert118 : impossible prefix118 :=
  replay [prefix107, prefix108, prefix109, prefix96] ⟨cert107, cert108, cert109, cert96, True.intro⟩ prefix118 11 (by decide +kernel)

private def prefix119 : State := ⟨13183, [43, 61, 79, 127, 541, 8191, 13183], 1, 389966121935737859034198897107927040, 195089766114374627781904567649345645, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert119 : impossible prefix119 :=
  replay [prefix115, prefix114, prefix110] ⟨cert115, cert114, cert110, True.intro⟩ prefix119 13 (by decide +kernel)

private def prefix120 : State := ⟨16273, [43, 61, 127, 541, 8191, 16273], 1, 481364431764426419745339263617597440, 240817398466147183334213231385708995, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert120 : impossible prefix120 :=
  replay [prefix116] ⟨cert116, True.intro⟩ prefix120 17 (by decide +kernel)

private def prefix121 : State := ⟨16381, [43, 61, 79, 103, 127, 541, 16381], 1, 484558935797273786915825723029585920, 242415645810480981392352174972611015, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert121 : impossible prefix121 :=
  replay [prefix117] ⟨cert117, True.intro⟩ prefix121 17 (by decide +kernel)

private def prefix122 : State := ⟨13183, [61, 79, 127, 541, 5503, 13183], 1, 262008488175573874038602383994388480, 131068121465926453019633846389250285, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert122 : impossible prefix122 :=
  replay [] True.intro prefix122 14 (by decide +kernel)

private def prefix123 : State := ⟨26161, [61, 79, 541, 5503, 26161], 1, 519923093723404406295351605738864640, 260098090394455126863888421102114595, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert123 : impossible prefix123 :=
  replay [] True.intro prefix123 15 (by decide +kernel)

private def prefix124 : State := ⟨210943, [61, 127, 541, 6793, 8191, 131071, 210943], 1, 5556257071943181694199864611467441072525803520, 2779416181717573034851148365469938672376238635, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert124 : impossible prefix124 :=
  replay [] True.intro prefix124 13 (by decide +kernel)

private def prefix125 : State := ⟨137413, [61, 103, 6793, 8191, 131071, 137413], 1, 3619479621529886459566426140208713912413061120, 1810574021315506385317364645161587171829527785, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert125 : impossible prefix125 :=
  replay [] True.intro prefix125 12 (by decide +kernel)

private def prefix126 : State := ⟨262111, [61, 103, 127, 541, 6793, 131071, 262111], 1, 6904020278562894608190396091099789111811112960, 3453613321163417538092609611230005714127552395, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert126 : impossible prefix126 :=
  replay [] True.intro prefix126 15 (by decide +kernel)

private def prefix127 : State := ⟨69247, [61, 103, 127, 6793, 8191, 69247], 1, 13915937275197951754607630029714851102720, 6961179197814717763873322857750490625365, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert127 : impossible prefix127 :=
  replay [] True.intro prefix127 13 (by decide +kernel)

private def prefix128 : State := ⟨8191, [43, 61, 79, 103, 127, 541, 8191], 1, 29578741044883029356356105666560, 14798586521609241279064292471315, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert128 : impossible prefix128 :=
  replay [prefix118, prefix119, prefix120, prefix121] ⟨cert118, cert119, cert120, cert121, True.intro⟩ prefix128 16 (by decide +kernel)

private def prefix129 : State := ⟨6793, [61, 103, 127, 541, 6793], 1, 24531001789420813164927170641920, 12272835824843312905467432396245, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert129 : impossible prefix129 :=
  replay [prefix127, prefix124, prefix125, prefix126] ⟨cert127, cert124, cert125, cert126, True.intro⟩ prefix129 14 (by decide +kernel)

private def prefix130 : State := ⟨4327, [43, 61, 79, 103, 127, 4327], 1, 15627049712189178595496731607040, 7817541677329164572642069774555, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert130 : impossible prefix130 :=
  replay [] True.intro prefix130 12 (by decide +kernel)

private def prefix131 : State := ⟨631, [43, 61, 103, 127, 271, 631], 1, 4210246595627016762194657280, 2107246805787117064170915815, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert131 : impossible prefix131 :=
  replay [prefix81] ⟨cert81, True.intro⟩ prefix131 14 (by decide +kernel)

private def prefix132 : State := ⟨541, [43, 61, 79, 103, 127, 541], 1, 3610686162705447919477063680, 1806688624296086104146537965, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert132 : impossible prefix132 :=
  replay [prefix128, prefix129, prefix130, prefix122, prefix123] ⟨cert128, cert129, cert130, cert122, cert123, True.intro⟩ prefix132 15 (by decide +kernel)

private def prefix133 : State := ⟨271, [43, 61, 79, 103, 127, 271], 1, 6661782588017431585751040, 3339535349900344000270865, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert133 : impossible prefix133 :=
  replay [prefix131, prefix132, prefix77, prefix94] ⟨cert131, cert132, cert77, cert94, True.intro⟩ prefix133 19 (by decide +kernel)

private def prefix134 : State := ⟨524287, [43, 487, 823, 5023, 8191, 34687, 131071, 524287], 1, 324401822085785882858570739290732660374132278763192320, 162275635798809944763900866950675468786789691250993005, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert134 : impossible prefix134 :=
  replay [] True.intro prefix134 14 (by decide +kernel)

private def prefix135 : State := ⟨2503, [43, 61, 103, 271, 2503], 1, 6465491498615850959718989168640, 3234351109397798186667939953885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert135 : impossible prefix135 :=
  replay [] True.intro prefix135 14 (by decide +kernel)

private def prefix136 : State := ⟨1048573, [43, 61, 823, 4327, 5023, 131071, 262111, 1048573], 1, 12355397727700331225898638545740094298081853411632028085534064640, 6180529678868219686081350696136642233273741777848420385964193045, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert136 : impossible prefix136 :=
  replay [] True.intro prefix136 13 (by decide +kernel)

private def prefix137 : State := ⟨524221, [43, 61, 823, 4327, 5023, 131071, 524221], 1, 11781564647165313548464574506423816930672414411510870179840, 5893487283522701632969351284476524328884809305842880465195, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert137 : impossible prefix137 :=
  replay [] True.intro prefix137 12 (by decide +kernel)

private def prefix138 : State := ⟨283111, [61, 4327, 5023, 8191, 131071, 283111], 1, 24274992318428880836880560007185304054773324678430720, 12143096118007924970423936086650136959268712612665295, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert138 : impossible prefix138 :=
  replay [] True.intro prefix138 16 (by decide +kernel)

private def prefix139 : State := ⟨262111, [43, 61, 823, 4327, 5023, 131071, 262111], 1, 22474380409760203784779300575755723587854791312670720, 11242371601905878690417498124791880388013470093420295, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert139 : impossible prefix139 :=
  replay [prefix137, prefix136] ⟨cert137, cert136, True.intro⟩ prefix139 16 (by decide +kernel)

private def prefix140 : State := ⟨499711, [43, 823, 4327, 5023, 8191, 131071, 499711], 1, 42847018004982949859982121571358976870704483108126720, 21433426126946173744204624778959583308501356882592295, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert140 : impossible prefix140 :=
  replay [] True.intro prefix140 13 (by decide +kernel)

private def prefix141 : State := ⟨131071, [43, 61, 823, 4327, 5023, 8191, 131071], 1, 85743424222317954861964734829980022234215874560, 42891643623906965714592283898012217678821072345, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert141 : impossible prefix141 :=
  replay [prefix138, prefix139, prefix140] ⟨cert138, cert139, cert140, True.intro⟩ prefix141 14 (by decide +kernel)

private def prefix142 : State := ⟨5023, [43, 61, 541, 823, 5023], 1, 18450736276126696264652896579092480, 9232987654943213420403604616291135, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert142 : impossible prefix142 :=
  replay [] True.intro prefix142 18 (by decide +kernel)

private def prefix143 : State := ⟨313, [43, 61, 103, 271, 313], 1, 2582065294974381373689692160, 1292189815979943342655988795, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert143 : impossible prefix143 :=
  replay [prefix135] ⟨cert135, True.intro⟩ prefix143 15 (by decide +kernel)

private def prefix144 : State := ⟨487, [43, 103, 157, 271, 487], 1, 4012891286457000351466782720, 2010531758409688204068583205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert144 : impossible prefix144 :=
  replay [prefix134] ⟨cert134, True.intro⟩ prefix144 17 (by decide +kernel)

private def prefix145 : State := ⟨271, [43, 61, 103, 157, 271], 1, 8223137882084017113661440, 4128401967987039433405715, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert145 : impossible prefix145 :=
  replay [prefix143, prefix144, prefix142, prefix141] ⟨cert143, cert144, cert142, cert141, True.intro⟩ prefix145 15 (by decide +kernel)

private def prefix146 : State := ⟨103, [17, 43, 61, 79, 103], 1, 191342560547375677440, 97031564340306941345, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert146 : impossible prefix146 :=
  replay [prefix145, prefix133] ⟨cert145, cert133, True.intro⟩ prefix146 19 (by decide +kernel)

private def prefix147 : State := ⟨4194271, [67, 79, 127, 1663, 167863, 524287, 4194271], 1, 27054077308144254475738174444263669184012034475294720, 13533225928315261042097690411095907819351295162470315, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert147 : impossible prefix147 :=
  replay [] True.intro prefix147 11 (by decide +kernel)

private def prefix148 : State := ⟨131071, [67, 79, 127, 1663, 20983, 131071], 1, 73290662976924042865095382589767680, 36662390155258664253545459525719565, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert148 : impossible prefix148 :=
  replay [prefix147] ⟨cert147, True.intro⟩ prefix148 14 (by decide +kernel)

private def prefix149 : State := ⟨6343, [67, 79, 127, 5503, 6343], 1, 559163383307831137581599293440, 279800545128277057606343136515, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert149 : impossible prefix149 :=
  replay [] True.intro prefix149 18 (by decide +kernel)

private def prefix150 : State := ⟨33554167, [67, 79, 127, 71551, 249727, 1048573, 2096893, 33554167], 1, 102014349650829588452703669299098883901994621169374666822992199580158168808061665280, 51030498251106701803843430781825120537515916315265184786536424175914789886122488565, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert150 : impossible prefix150 :=
  replay [] True.intro prefix150 10 (by decide +kernel)

private def prefix151 : State := ⟨249727, [67, 79, 127, 8191, 71551, 131071, 249727], 1, 599743879050077384756905237000274024563998720, 300010426317189684858612775491324417463448645, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert151 : impossible prefix151 :=
  replay [prefix150] ⟨cert150, True.intro⟩ prefix151 12 (by decide +kernel)

private def prefix152 : State := ⟨131071, [67, 79, 127, 1951, 8191, 71551, 131071], 1, 2401588444427847036603445496701507338240, 1201353583381811677786594062681746136635, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert152 : impossible prefix152 :=
  replay [prefix151] ⟨cert151, True.intro⟩ prefix152 14 (by decide +kernel)

private def prefix153 : State := ⟨2588671, [13, 43, 68071, 131071, 249727, 524287, 2096893, 2588671], 1, 1702483352270859046100656216298280747926121347536181198813469805117440, 851631016127193668321912203107110943194429482920790537711497436553015, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert153 : impossible prefix153 :=
  replay [] True.intro prefix153 12 (by decide +kernel)

private def prefix154 : State := ⟨2096893, [13, 43, 79, 68071, 131071, 249727, 524287, 2096893], 1, 657666692524529583547338641704426342126820758881844126568939520, 328983874786403397079780398168446644318428059386762758848651465, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert154 : impossible prefix154 :=
  replay [prefix153] ⟨cert153, True.intro⟩ prefix154 13 (by decide +kernel)

private def prefix155 : State := ⟨1048573, [13, 43, 79, 68071, 131071, 249727, 1048447, 1048573], 1, 328873178351989220026652309981609536423533545531519868516433920, 164511784118886070622648161565078715591547620939817141997329865, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert155 : impossible prefix155 :=
  replay [] True.intro prefix155 14 (by decide +kernel)

private def prefix156 : State := ⟨1294177, [13, 43, 68071, 131071, 249727, 524287, 1294177], 1, 387147525618827754140765406288492058283725536076108922880, 193662501606968229531338783972342560879476119554488361955, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert156 : impossible prefix156 :=
  replay [] True.intro prefix156 18 (by decide +kernel)

private def prefix157 : State := ⟨1048573, [13, 43, 79, 8191, 68071, 131071, 249727, 1048573], 1, 313676194100221680070592256346151202943334858315834327040, 156909966950056674894055838363864568825651292759497754295, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert157 : impossible prefix157 :=
  replay [] True.intro prefix157 13 (by decide +kernel)

private def prefix158 : State := ⟨524287, [13, 43, 79, 8191, 68071, 131071, 249727, 524287], 1, 299145500556204597930706136473106526523960024104960, 149641433595998251808940186676430318943603633470915, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert158 : impossible prefix158 :=
  replay [prefix156, prefix157, prefix154, prefix155] ⟨cert156, cert157, cert154, cert155, True.intro⟩ prefix158 15 (by decide +kernel)

private def prefix159 : State := ⟨524221, [13, 43, 79, 1951, 68071, 131071, 524221], 1, 313940586739666521593976499595136638213916941352960, 157042403289174301427552904218522588328980680009385, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert159 : impossible prefix159 :=
  replay [] True.intro prefix159 12 (by decide +kernel)

private def prefix160 : State := ⟨262111, [13, 43, 79, 1951, 68071, 131071, 262111], 1, 598869537599846098778716840565898871497031680, 299572896334130646096880712940768470414158685, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert160 : impossible prefix160 :=
  replay [prefix159] ⟨cert159, True.intro⟩ prefix160 16 (by decide +kernel)

private def prefix161 : State := ⟨131071, [13, 43, 79, 1951, 8191, 68071, 131071], 1, 2284784891953997141598693842959875440640, 1142923785473065403958173113454866336835, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert161 : impossible prefix161 :=
  replay [prefix160, prefix158] ⟨cert160, cert158, True.intro⟩ prefix161 12 (by decide +kernel)

private def prefix162 : State := ⟨4194271, [13, 43, 67, 80263, 249727, 262111, 524287, 4194271], 1, 387773618285930011227581230367628934276250285766928602790625280, 193975487885219717311973590340867724435339679313636827850770595, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert162 : impossible prefix162 :=
  replay [] True.intro prefix162 14 (by decide +kernel)

private def prefix163 : State := ⟨249727, [13, 43, 67, 8191, 80263, 131071, 249727], 1, 672767256094524418746201950226268927599575040, 336539487183919102120261592420234122777721885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert163 : impossible prefix163 :=
  replay [prefix162] ⟨cert162, True.intro⟩ prefix163 12 (by decide +kernel)

private def prefix164 : State := ⟨88321, [67, 127, 1951, 8191, 88321], 1, 22617040528035153852900528221061120, 11313904408171467589251588957768635, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert164 : impossible prefix164 :=
  replay [] True.intro prefix164 16 (by decide +kernel)

private def prefix165 : State := ⟨80263, [13, 43, 67, 1951, 8191, 80263], 1, 20553589603294916202635900422717440, 10281676039821407175146344408661405, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert165 : impossible prefix165 :=
  replay [prefix163] ⟨cert163, True.intro⟩ prefix165 14 (by decide +kernel)

private def prefix166 : State := ⟨131071, [13, 43, 67, 79, 127, 1951, 8191, 131071], 1, 33564239216623533047342429236101120, 16790171812858124663339353226114885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert166 : impossible prefix166 :=
  replay [] True.intro prefix166 11 (by decide +kernel)

private def prefix167 : State := ⟨111487, [43, 79, 127, 1951, 8191, 111487], 1, 28549269880545993441635992055316480, 14281464892311142391083569005499845, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert167 : impossible prefix167 :=
  replay [] True.intro prefix167 16 (by decide +kernel)

private def prefix168 : State := ⟨34303, [13, 43, 79, 127, 1951, 8191, 34303], 1, 8784390732475690289734151401635840, 4394208205449506376899007665428805, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert168 : impossible prefix168 :=
  replay [] True.intro prefix168 10 (by decide +kernel)

private def prefix169 : State := ⟨8191, [13, 43, 67, 79, 127, 1951, 8191], 1, 256074823124874367121447976960, 128099822331851627464041269435, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert169 : impossible prefix169 :=
  replay [prefix164, prefix165, prefix166, prefix167, prefix168, prefix161, prefix152] ⟨cert164, cert165, cert166, cert167, cert168, cert161, cert152, True.intro⟩ prefix169 11 (by decide +kernel)

private def prefix170 : State := ⟨10111, [13, 43, 67, 127, 1951, 10111], 1, 316092359794766796915537346560, 158126883603632255559629016635, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert170 : impossible prefix170 :=
  replay [] True.intro prefix170 13 (by decide +kernel)

private def prefix171 : State := ⟨80263, [13, 2143, 8191, 20983, 80263], 1, 473719133176741228638352232942791557120, 236971653039608433325634639133694139195, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert171 : impossible prefix171 :=
  replay [] True.intro prefix171 12 (by decide +kernel)

private def prefix172 : State := ⟨1048447, [13, 43, 79, 2143, 15493, 131071, 524287, 1048447], 1, 313980112129148111436495894906613987539435745443840, 157062003628127336221723873412382685025782758904985, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert172 : impossible prefix172 :=
  replay [] True.intro prefix172 10 (by decide +kernel)

private def prefix173 : State := ⟨1048573, [13, 43, 79, 2143, 8191, 15493, 131071, 1048573], 1, 314017845516143243919977191530536426575448946769920, 157080878986116003311585294359793436564309025495115, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert173 : impossible prefix173 :=
  replay [] True.intro prefix173 12 (by decide +kernel)

private def prefix174 : State := ⟨524287, [13, 43, 79, 2143, 8191, 15493, 131071, 524287], 1, 299471325358194313343623999384436793755566080, 149804428481484840170007519132948718462433255, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert174 : impossible prefix174 :=
  replay [prefix172, prefix173] ⟨cert172, cert173, True.intro⟩ prefix174 13 (by decide +kernel)

private def prefix175 : State := ⟨131071, [13, 43, 61, 79, 127, 2143, 16381, 131071], 1, 603932911126732625107619119261789716480, 302106766259127226374206585626419854705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert175 : impossible prefix175 :=
  replay [] True.intro prefix175 15 (by decide +kernel)

private def prefix176 : State := ⟨15493, [13, 43, 79, 2143, 8191, 15493], 1, 4357881339939111979672801671905280, 2179962133803767030956298689443815, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert176 : impossible prefix176 :=
  replay [prefix174] ⟨cert174, True.intro⟩ prefix176 11 (by decide +kernel)

private def prefix177 : State := ⟨20983, [13, 79, 127, 2143, 8191, 20983], 1, 5902012523382104413415132972974080, 2952439518079419325537727709326765, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert177 : impossible prefix177 :=
  replay [prefix171] ⟨cert171, True.intro⟩ prefix177 11 (by decide +kernel)

private def prefix178 : State := ⟨5503, [13, 61, 79, 127, 2143, 5503], 1, 188973249339847093154941501440, 94531383920841515757589995515, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert178 : impossible prefix178 :=
  replay [] True.intro prefix178 13 (by decide +kernel)

private def prefix179 : State := ⟨8191, [13, 43, 61, 79, 127, 2143, 8191], 1, 281262510645353813067819909120, 140706263073889306845433336955, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert179 : impossible prefix179 :=
  replay [prefix176, prefix177, prefix175] ⟨cert176, cert177, cert175, True.intro⟩ prefix179 12 (by decide +kernel)

private def prefix180 : State := ⟨262111, [43, 61, 127, 2053, 34303, 131071, 262111], 1, 317562419060303055864588715766711315878379520, 158856200489098726819557655938466622928752615, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert180 : impossible prefix180 :=
  replay [] True.intro prefix180 16 (by decide +kernel)

private def prefix181 : State := ⟨34303, [43, 61, 127, 2053, 8191, 34303], 1, 9243411149848907712660833493319680, 4623941284360756838428325339377415, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert181 : impossible prefix181 :=
  replay [prefix180] ⟨cert180, True.intro⟩ prefix181 15 (by decide +kernel)

private def prefix182 : State := ⟨31231, [43, 67, 127, 2053, 8191, 31231], 1, 8415642987175871201079266314813440, 4209844918866303146108358705480455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert182 : impossible prefix182 :=
  replay [] True.intro prefix182 13 (by decide +kernel)

private def prefix183 : State := ⟨4194271, [43, 67, 10111, 16381, 26407, 31231, 524287, 4194271], 1, 17058461590470645383710090557422922046741905190278018586933985280, 8533131700688892672810365950639788083275986483130495451487823565, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert183 : impossible prefix183 :=
  replay [] True.intro prefix183 11 (by decide +kernel)

private def prefix184 : State := ⟨131071, [43, 61, 10111, 16381, 26407, 34303, 131071], 1, 8520367376345194828860411746862789428591706305986560, 4262153480921673616540358487666247450678518031197485, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert184 : impossible prefix184 :=
  replay [] True.intro prefix184 14 (by decide +kernel)

private def prefix185 : State := ⟨16381, [43, 61, 67, 3301, 10111, 16381], 1, 71757635466480411869025527367613808640, 35898086776219043548932466362058237835, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert185 : impossible prefix185 :=
  replay [prefix183, prefix184] ⟨cert183, cert184, True.intro⟩ prefix185 15 (by decide +kernel)

private def prefix186 : State := ⟨130783, [79, 5503, 8191, 26407, 130783], 1, 8234413837777618772479031644465423429140480, 4119140977332302105407549083468211063017455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert186 : impossible prefix186 :=
  replay [] True.intro prefix186 14 (by decide +kernel)

private def prefix187 : State := ⟨26407, [61, 67, 79, 5503, 8191, 26407], 1, 62961935999645360078289635157706014720, 31495997012855662474538350423741702385, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert187 : impossible prefix187 :=
  replay [prefix186] ⟨cert186, True.intro⟩ prefix187 16 (by decide +kernel)

private def prefix188 : State := ⟨10111, [61, 67, 3301, 5503, 10111], 1, 2942996052316049732908162995978240, 1472290397639196404940877302751655, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert188 : impossible prefix188 :=
  replay [] True.intro prefix188 20 (by decide +kernel)

private def prefix189 : State := ⟨8191, [43, 61, 67, 79, 3301, 8191], 1, 433175751003245471431875624960, 216738858799304060614454244185, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert189 : impossible prefix189 :=
  replay [prefix185] ⟨cert185, True.intro⟩ prefix189 20 (by decide +kernel)

private def prefix190 : State := ⟨6793, [61, 67, 3301, 6793], 1, 359252447792486539661640990720, 179746925628576789617139260255, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert190 : impossible prefix190 :=
  replay [] True.intro prefix190 14 (by decide +kernel)

private def prefix191 : State := ⟨5503, [13, 61, 67, 79, 127, 5503], 1, 88140508087615248673013760, 44111705049389414725893605, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert191 : impossible prefix191 :=
  replay [prefix149] ⟨cert149, True.intro⟩ prefix191 19 (by decide +kernel)

private def prefix192 : State := ⟨1663, [43, 61, 67, 79, 127, 1663], 1, 26647130352069726343004160, 13330504360736797508479205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert192 : impossible prefix192 :=
  replay [prefix148] ⟨cert148, True.intro⟩ prefix192 12 (by decide +kernel)

private def prefix193 : State := ⟨1951, [13, 43, 67, 79, 127, 1951], 1, 31259133682235640517754880, 15639094412385743799785285, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert193 : impossible prefix193 :=
  replay [prefix169, prefix170] ⟨cert169, cert170, True.intro⟩ prefix193 14 (by decide +kernel)

private def prefix194 : State := ⟨3301, [43, 61, 67, 79, 3301], 1, 52877899292388363211898880, 26460610279490179540282535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert194 : impossible prefix194 :=
  replay [prefix189, prefix190, prefix188, prefix187] ⟨cert189, cert190, cert188, cert187, True.intro⟩ prefix194 16 (by decide +kernel)

private def prefix195 : State := ⟨2053, [43, 61, 67, 127, 2053], 1, 32892551528336068454645760, 16456720055678078944622855, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert195 : impossible prefix195 :=
  replay [prefix181, prefix182] ⟨cert181, cert182, True.intro⟩ prefix195 14 (by decide +kernel)

private def prefix196 : State := ⟨1663, [43, 61, 67, 157, 1663], 1, 32892551528336068454645760, 16479442398706119754576655, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert196 : impossible prefix196 :=
  replay [] True.intro prefix196 19 (by decide +kernel)

private def prefix197 : State := ⟨487, [13, 43, 67, 157, 487], 1, 9646373284752404691025920, 4825910071058256356271095, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert197 : impossible prefix197 :=
  replay [] True.intro prefix197 18 (by decide +kernel)

private def prefix198 : State := ⟨16381, [43, 103, 127, 1279, 2143, 15583, 16381], 1, 58308363720235999805734133821707458099281920, 29168530437463931019323625580165536244966865, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert198 : impossible prefix198 :=
  replay [] True.intro prefix198 16 (by decide +kernel)

private def prefix199 : State := ⟨15583, [43, 103, 127, 1279, 2143, 8191, 15583], 1, 3559294574547430094355642401520416194560, 1780631856264204323260095572929951544165, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert199 : impossible prefix199 :=
  replay [prefix198] ⟨cert198, True.intro⟩ prefix199 18 (by decide +kernel)

private def prefix200 : State := ⟨5503, [103, 127, 487, 1279, 2143, 5503], 1, 153452325607934714748793457297326080, 76768959617511527807356549208489915, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert200 : impossible prefix200 :=
  replay [] True.intro prefix200 17 (by decide +kernel)

private def prefix201 : State := ⟨262111, [103, 127, 487, 2557, 5503, 34303, 131071, 262111], 1, 1767586889354077660635815287545886953899074960616325120, 884209346911849955802810022660806882284793874668125105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert201 : impossible prefix201 :=
  replay [] True.intro prefix201 15 (by decide +kernel)

private def prefix202 : State := ⟨210943, [127, 487, 2557, 5503, 8191, 34303, 131071, 210943], 1, 1422528723552933700269966350323829422549469190621757440, 711598415425626414865885653826579526116039671376318865, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert202 : impossible prefix202 :=
  replay [] True.intro prefix202 16 (by decide +kernel)

private def prefix203 : State := ⟨26161, [67, 487, 2557, 5503, 8191, 26161], 1, 39238294166753997268311102171551505831690240, 19628426169855497283805266828267298315542335, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert203 : impossible prefix203 :=
  replay [] True.intro prefix203 15 (by decide +kernel)

private def prefix204 : State := ⟨8191, [67, 103, 127, 487, 2557, 5503, 8191], 1, 1499820127159773613191311909317005803520, 750293420353025392141174528048136474735, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert204 : impossible prefix204 :=
  replay [prefix203, prefix201, prefix202] ⟨cert203, cert201, cert202, True.intro⟩ prefix204 15 (by decide +kernel)

private def prefix205 : State := ⟨3210301, [43, 127, 5113, 8191, 34303, 131071, 524287, 3210301], 1, 16928096926483994571604263115728223465809305891560413977714695864320, 8467922430537101357151575888343728873952193028177325450412815252485, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert205 : impossible prefix205 :=
  replay [] True.intro prefix205 15 (by decide +kernel)

private def prefix206 : State := ⟨4194271, [43, 103, 127, 487, 5113, 34303, 524287, 1048447, 4194271], 1, 14446065185986973172163194687967722506186268592921362683721657876480, 7226336689010682624763492465609483766312837927996391371706873972695, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert206 : impossible prefix206 :=
  replay [] True.intro prefix206 14 (by decide +kernel)

private def prefix207 : State := ⟨10471423, [43, 103, 127, 487, 8191, 34303, 1048573, 4194271, 10471423], 1, 151289053069800389370056687682709459315831719581728664716859408809470197760, 75679122064678191606666722255709167205134425011254495231961142587932005115, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert207 : impossible prefix207 :=
  replay [] True.intro prefix207 13 (by decide +kernel)

private def prefix208 : State := ⟨1048573, [43, 103, 127, 487, 5113, 8191, 34303, 131071, 1048573], 1, 3444650532898550469154510166830563966346741777215178848337920, 1723113536031574277645189334692169769929829883006970482784155, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert208 : impossible prefix208 :=
  replay [prefix207] ⟨cert207, True.intro⟩ prefix208 12 (by decide +kernel)

private def prefix209 : State := ⟨524287, [43, 103, 127, 487, 5113, 8191, 34303, 131071, 524287], 1, 3285081008015219211190159365796371039475270011668398080, 1643293825066613652692935384271929345815532044985871735, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert209 : impossible prefix209 :=
  replay [prefix208, prefix206, prefix205] ⟨cert208, cert206, cert205, True.intro⟩ prefix209 11 (by decide +kernel)

private def prefix210 : State := ⟨274423, [43, 103, 127, 487, 5113, 262111, 274423], 1, 3438549131537959781104797112993008244963293721673072640, 1720066653105767189219724827865522733470716905193926415, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert210 : impossible prefix210 :=
  replay [] True.intro prefix210 14 (by decide +kernel)

private def prefix211 : State := ⟨131071, [43, 103, 127, 487, 5113, 8191, 34303, 131071], 1, 6265794769316137716656035167305700377417125724160, 3134340208829541172474113194246527847944984416905, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert211 : impossible prefix211 :=
  replay [prefix209] ⟨cert209, True.intro⟩ prefix211 17 (by decide +kernel)

private def prefix212 : State := ⟨274423, [43, 103, 127, 487, 5113, 8191, 274423], 1, 13118625364492887701077391012212368166903055646720, 6562359661005326709751688513131927822452002797265, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert212 : impossible prefix212 :=
  replay [] True.intro prefix212 17 (by decide +kernel)

private def prefix213 : State := ⟨130513, [43, 103, 127, 5113, 8191, 130513], 1, 11868950964822481745554551239405081248323694755840, 5937290449463963358894427152514697245732995059585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert213 : impossible prefix213 :=
  replay [] True.intro prefix213 17 (by decide +kernel)

private def prefix214 : State := ⟨1048447, [43, 67, 127, 487, 40903, 131071, 210943, 524287, 1048447], 1, 866325647986273540068901096588829936074914200598754158466522152960, 433361056868821305332921929193340603505703142022839967122698055935, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert214 : impossible prefix214 :=
  replay [] True.intro prefix214 16 (by decide +kernel)

private def prefix215 : State := ⟨524287, [43, 67, 127, 487, 8191, 40903, 131071, 210943, 524287], 1, 826293386020359178584823564534273455693476644143299580395520, 413336159928753008337972190481102624649317649840993361727105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert215 : impossible prefix215 :=
  replay [prefix214] ⟨cert214, True.intro⟩ prefix215 16 (by decide +kernel)

private def prefix216 : State := ⟨522061, [43, 103, 127, 8191, 40903, 131071, 522061], 1, 1018152930474003890882753295980463602873570102367770577469440, 509310384201022652087842892427544039180664927431611898663355, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert216 : impossible prefix216 :=
  replay [] True.intro prefix216 12 (by decide +kernel)

private def prefix217 : State := ⟨90166183, [67, 1048573, 3210301, 10389361, 33554167, 90166183], 1, 731392961800093364837232668000607087615676143561644043382674570971790406653321416801797363397035991897210880, 365863697763756448271856477903567624685214568975438100225729325638260482281721115951312075815703046046790905, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert217 : impossible prefix217 :=
  replay [] True.intro prefix217 12 (by decide +kernel)

private def prefix218 : State := ⟨10389361, [43, 67, 262111, 1048573, 3210301, 4194271, 10389361], 1, 241746732204753110911386820245936155718198044892429301312514127005058132776106873720133386240, 120928641104101276316106505394383231895924739739127400702590684712007649045034776432515142105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert218 : impossible prefix218 :=
  replay [prefix217] ⟨cert217, True.intro⟩ prefix218 14 (by decide +kernel)

private def prefix219 : State := ⟨16777183, [43, 67, 103, 127, 487, 40903, 524221, 4194271, 16777183], 1, 37874325348223027377368334778273668448249247746022338429336244483633631209717760, 18945822904061923282197011591970512512091973879661701532897980952867796115423005, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert219 : impossible prefix219 :=
  replay [] True.intro prefix219 12 (by decide +kernel)

private def prefix220 : State := ⟨10389361, [43, 67, 103, 487, 524221, 524287, 4194271, 10389361], 1, 23453880970040329065914174711839297737739521785128549226669127766672456474951680, 11732302949331105664940867996144904412328361789841356269376718385349168517594835, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert220 : impossible prefix220 :=
  replay [] True.intro prefix220 13 (by decide +kernel)

private def prefix221 : State := ⟨4194271, [43, 67, 103, 127, 487, 40903, 524221, 524287, 4194271], 1, 2257490014308898762591405970052761443651643073475401976239650496986480640, 1129261265378217742644698552311822104586447789218350990920107443118895235, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert221 : impossible prefix221 :=
  replay [prefix219, prefix220] ⟨cert219, cert220, True.intro⟩ prefix221 10 (by decide +kernel)

private def prefix222 : State := ⟨5900287, [103, 127, 487, 40903, 131071, 524221, 524287, 5900287], 1, 3175721851502864778949224453786179750106923396172215959189841515181506560, 1588587281011324311208279218754406644206837914599170276113066605671797795, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert222 : impossible prefix222 :=
  replay [] True.intro prefix222 12 (by decide +kernel)

private def prefix223 : State := ⟨524287, [43, 67, 103, 127, 487, 40903, 131071, 262111, 524287], 1, 1026724685208246667443611926137778197145823299784248613928960, 513598243198804320449003895930143640933604331584705873319585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert223 : impossible prefix223 :=
  replay [prefix218] ⟨cert218, True.intro⟩ prefix223 16 (by decide +kernel)

private def prefix224 : State := ⟨262111, [43, 67, 103, 127, 487, 40903, 131071, 262111], 1, 1958321924606793722998832561755710977832457160538193920, 979612775443229224544960862905514805695362142461487455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert224 : impossible prefix224 :=
  replay [prefix223, prefix221, prefix222] ⟨cert223, cert221, cert222, True.intro⟩ prefix224 13 (by decide +kernel)

private def prefix225 : State := ⟨261031, [43, 103, 127, 8191, 40903, 131071, 261031], 1, 1950252901904378964342842987960172552060042873006981120, 975576387052514269573561121071185243066739188392950055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert225 : impossible prefix225 :=
  replay [prefix216] ⟨cert216, True.intro⟩ prefix225 14 (by decide +kernel)

private def prefix226 : State := ⟨272287, [43, 103, 487, 8191, 40903, 131071, 272287], 1, 2034350049625101671224156545962561922888094003054510080, 1017644523835743466942149541522308906907276198573928735, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert226 : impossible prefix226 :=
  replay [] True.intro prefix226 13 (by decide +kernel)

private def prefix227 : State := ⟨131071, [43, 67, 103, 127, 487, 8191, 40903, 131071], 1, 7471317317050702459249605366239283122605821788160, 3737396658069402751296057254008854285761994507905, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert227 : impossible prefix227 :=
  replay [prefix224, prefix225, prefix226, prefix215] ⟨cert224, cert225, cert226, cert215, True.intro⟩ prefix227 15 (by decide +kernel)

private def prefix228 : State := ⟨40903, [43, 67, 103, 127, 487, 8191, 40903], 1, 57001627479940051721569865159906640034529280, 28514291170963849755445958709469327965469055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert228 : impossible prefix228 :=
  replay [prefix227] ⟨cert227, True.intro⟩ prefix228 11 (by decide +kernel)

private def prefix229 : State := ⟨34303, [43, 103, 127, 487, 5113, 8191, 34303], 1, 47804220346955396397827416742749789256417280, 23913300492325084667654272831110831899848055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert229 : impossible prefix229 :=
  replay [prefix211, prefix212, prefix210] ⟨cert211, cert212, cert210, True.intro⟩ prefix229 13 (by decide +kernel)

private def prefix230 : State := ⟨131071, [43, 67, 103, 127, 487, 5113, 8191, 131071], 1, 182654931474934051908116696808118597755863040, 91372189278766905882112736327625217851062135, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert230 : impossible prefix230 :=
  replay [] True.intro prefix230 10 (by decide +kernel)

private def prefix231 : State := ⟨8191, [43, 67, 103, 127, 487, 5113, 8191], 1, 1393546535300705352082189154114674360320, 697119799793752286029043314902802434185, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert231 : impossible prefix231 :=
  replay [prefix228, prefix229, prefix230, prefix213] ⟨cert228, cert229, cert230, cert213, True.intro⟩ prefix231 11 (by decide +kernel)

private def prefix232 : State := ⟨5113, [43, 67, 103, 127, 487, 5113], 1, 170110661047449383799095355726888960, 85108020973477266027230291161372535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert232 : impossible prefix232 :=
  replay [prefix231] ⟨cert231, True.intro⟩ prefix232 20 (by decide +kernel)

private def prefix233 : State := ⟨2557, [43, 67, 103, 127, 487, 2557], 1, 33263719407010047672877464944640, 16645417753467096817373418963695, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert233 : impossible prefix233 :=
  replay [prefix232, prefix204] ⟨cert232, cert204, True.intro⟩ prefix233 17 (by decide +kernel)

private def prefix234 : State := ⟨1994623, [127, 859, 13183, 16381, 131071, 274423, 524287, 1994623], 1, 310849009124619376639471793820413364129833629731878343765693249733263360, 155495700554264488291583861936083499646226875780474156936302749497117635, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert234 : impossible prefix234 :=
  replay [] True.intro prefix234 14 (by decide +kernel)

private def prefix235 : State := ⟨1759231, [127, 13183, 15583, 16381, 131071, 274423, 524287, 1759231], 1, 274164716768835828308599135870356239273595161845276003126207278722580480, 137145143108135858255766312239294398573630883082246284927632350725206595, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert235 : impossible prefix235 :=
  replay [] True.intro prefix235 12 (by decide +kernel)

private def prefix236 : State := ⟨16381, [67, 127, 859, 13183, 15583, 16381], 1, 240902745258325786510817610724199936494141440, 120511710171647360428805439541884946807065365, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert236 : impossible prefix236 :=
  replay [prefix234, prefix235] ⟨cert234, cert235, True.intro⟩ prefix236 18 (by decide +kernel)

private def prefix237 : State := ⟨13183, [67, 127, 487, 859, 8191, 13183], 1, 943617285827897051888103050843258880, 472104096146528252623079415129833255, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert237 : impossible prefix237 :=
  replay [prefix236] ⟨cert236, True.intro⟩ prefix237 17 (by decide +kernel)

private def prefix238 : State := ⟨68071, [487, 6871, 8191, 13183, 68071], 1, 441415469933384050974024406426759932590161920, 220810564368718320905864044657238085052092455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert238 : impossible prefix238 :=
  replay [] True.intro prefix238 11 (by decide +kernel)

private def prefix239 : State := ⟨131071, [487, 6871, 8191, 34303, 52321, 131071], 1, 3027204861834627686735925083250482635470595945691873280, 1514302216317002843258467780587553056594100487374699055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert239 : impossible prefix239 :=
  replay [] True.intro prefix239 12 (by decide +kernel)

private def prefix240 : State := ⟨219871, [103, 8191, 15583, 68071, 131071, 219871], 1, 15036928954067043351671049045133662958181050395949793280, 7521963658728111523011635302413989601284599321017943655, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert240 : impossible prefix240 :=
  replay [] True.intro prefix240 18 (by decide +kernel)

private def prefix241 : State := ⟨68071, [103, 6871, 8191, 15583, 68071], 1, 521770227809606875787257004684058464008273920, 261009711337156762093308003329571499610616455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert241 : impossible prefix241 :=
  replay [prefix240] ⟨cert240, True.intro⟩ prefix241 15 (by decide +kernel)

private def prefix242 : State := ⟨34303, [103, 127, 6871, 8191, 15583, 34303], 1, 262939327400116850790428726769919225956925440, 131530550865985344861787610556834645460518815, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert242 : impossible prefix242 :=
  replay [] True.intro prefix242 13 (by decide +kernel)

private def prefix243 : State := ⟨34303, [103, 127, 487, 6871, 16381, 34303], 1, 276403494704101273719764078666890192481157120, 138266184543137132399470117983155254269958205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert243 : impossible prefix243 :=
  replay [] True.intro prefix243 17 (by decide +kernel)

private def prefix244 : State := ⟨26161, [67, 487, 6871, 8191, 26161], 1, 12867755070352846635203603265705455124480, 6437211905224679990406593867842121083535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert244 : impossible prefix244 :=
  replay [prefix239] ⟨cert239, True.intro⟩ prefix244 16 (by decide +kernel)

private def prefix245 : State := ⟨15583, [67, 103, 127, 6871, 8191, 15583], 1, 7664975728781391405970986671231320719360, 3834374569745659121994799596444469739105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert245 : impossible prefix245 :=
  replay [prefix241, prefix242] ⟨cert241, cert242, True.intro⟩ prefix245 17 (by decide +kernel)

private def prefix246 : State := ⟨13183, [67, 127, 487, 6871, 8191, 13183], 1, 6484537988209308540575044165394875023360, 3243827244622795623773178661357084295105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert246 : impossible prefix246 :=
  replay [prefix238] ⟨cert238, True.intro⟩ prefix246 13 (by decide +kernel)

private def prefix247 : State := ⟨8191, [67, 103, 127, 487, 859, 8191], 1, 71572913063402385610444709560320, 35811582807140123843061474256985, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert247 : impossible prefix247 :=
  replay [prefix237] ⟨cert237, True.intro⟩ prefix247 19 (by decide +kernel)

private def prefix248 : State := ⟨110281, [43, 127, 15583, 16381, 20479, 110281], 1, 39541933473605483740258214319458556124944232611840, 19780219669850031149102540378812049016964213310465, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert248 : impossible prefix248 :=
  replay [] True.intro prefix248 15 (by decide +kernel)

private def prefix249 : State := ⟨34303, [5, 43, 127, 823, 15583, 16381, 34303], 1, 600576146318430797999061578363586818422603776, 300437245897155442469042581378100795037002105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert249 : impossible prefix249 :=
  replay [] True.intro prefix249 16 (by decide +kernel)

private def prefix250 : State := ⟨131071, [43, 127, 823, 8191, 19477, 34303, 131071], 1, 58497251667743448005996526614707492156841058631680, 29262089489004015761323195578370241290917192861755, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert250 : impossible prefix250 :=
  replay [] True.intro prefix250 13 (by decide +kernel)

private def prefix251 : State := ⟨274423, [43, 127, 823, 8191, 19477, 274423], 1, 122475050290442107968121267850604925748054128066560, 61265958021537556112867036188043859631629947255315, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert251 : impossible prefix251 :=
  replay [] True.intro prefix251 12 (by decide +kernel)

private def prefix252 : State := ⟨262111, [43, 67, 127, 823, 38953, 131071, 262111], 1, 17411238435207177555286564387373735526931820731076444160, 8709623646729221113296097130862679846553802529266137555, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert252 : impossible prefix252 :=
  replay [] True.intro prefix252 11 (by decide +kernel)

private def prefix253 : State := ⟨131071, [43, 67, 127, 823, 8191, 38953, 131071], 1, 66426712379468233256342954108830330266953900359680, 33228760512642434362907688463523773693411579557005, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert253 : impossible prefix253 :=
  replay [prefix252] ⟨cert252, True.intro⟩ prefix253 13 (by decide +kernel)

private def prefix254 : State := ⟨34303, [43, 127, 823, 8191, 19477, 34303], 1, 446298611967036804244968617360744416479805440, 223253728811133017687537255215648322595518405, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert254 : impossible prefix254 :=
  replay [prefix250, prefix251] ⟨cert250, cert251, True.intro⟩ prefix254 11 (by decide +kernel)

private def prefix255 : State := ⟨19477, [43, 67, 127, 823, 8191, 19477], 1, 13010104126837593407327676578846327439360, 6508285829552313724383793114761050712635, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert255 : impossible prefix255 :=
  replay [prefix254, prefix253] ⟨cert254, cert253, True.intro⟩ prefix255 13 (by decide +kernel)

private def prefix256 : State := ⟨9739, [43, 67, 127, 823, 8191, 9739], 1, 667938398543874802717305502559109120, 334152376112969847737525959581098255, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert256 : impossible prefix256 :=
  replay [prefix255] ⟨cert255, True.intro⟩ prefix256 15 (by decide +kernel)

private def prefix257 : State := ⟨15583, [5, 43, 67, 127, 823, 8191, 15583], 1, 1068701437670199684347688804094574592, 534664388229634370807461446570721235, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert257 : impossible prefix257 :=
  replay [prefix249, prefix248] ⟨cert249, cert248, True.intro⟩ prefix257 12 (by decide +kernel)

private def prefix258 : State := ⟨1073733343, [127, 487, 823, 5503, 2096893, 10485751, 16777183, 140509183, 1073733343], 1, 279184876724566704404053486724828092428446821699663251348999955064574037669646198618110840664759463358538711040, 139656266845184564986788705326538104434573957227501507054715738329889375101692216897393782425593660472818655095, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert258 : impossible prefix258 :=
  replay [] True.intro prefix258 13 (by decide +kernel)

private def prefix259 : State := ⟨4194271, [67, 127, 487, 823, 5503, 524287, 1310719, 2096893, 4194271], 1, 313491386975148526945610403112721300777522312146730880969452814084341760, 156817395514795055845314251976099714868427309161464855621357931466627705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert259 : impossible prefix259 :=
  replay [prefix258] ⟨cert258, True.intro⟩ prefix259 17 (by decide +kernel)

private def prefix260 : State := ⟨1685503, [5, 67, 487, 131071, 524287, 1048447, 1397761, 1685503], 1, 64068659256245667237371302971819299911427174619858757876174553088, 32048988901845152656851881464632259261864020777475911947148033395, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert260 : impossible prefix260 :=
  replay [] True.intro prefix260 11 (by decide +kernel)

private def prefix261 : State := ⟨2096893, [5, 67, 487, 823, 131071, 524287, 1397761, 2096893], 1, 79706240496887579119385335765320081749122027534395712046962311168, 39871362130685491328157892498569941447975964516315780767279014745, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert261 : impossible prefix261 :=
  replay [] True.intro prefix261 12 (by decide +kernel)

private def prefix262 : State := ⟨2147477503, [5, 67, 487, 823, 5503, 4194271, 532610821, 2147477503], 1, 286849027288864686700168111799608352121715414552475848199504764004100673211660915070468096, 143490094302510717684198947761566313148622599464109122727330636775790383833483576779683305, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert262 : impossible prefix262 :=
  replay [] True.intro prefix262 10 (by decide +kernel)

private def prefix263 : State := ⟨532610821, [5, 67, 487, 823, 5503, 1048573, 4194271, 532610821], 1, 133574869471072553177333824959876437486404241537738524407613428486979239253377024, 66817973227685411372711804264971763547560944792868045578464267979709952674406935, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert263 : impossible prefix263 :=
  replay [prefix262] ⟨cert262, True.intro⟩ prefix263 10 (by decide +kernel)

private def prefix264 : State := ⟨2147477503, [5, 67, 127, 487, 823, 5503, 2096893, 4194271, 2147477503], 1, 538571533735874196525747859850298633477100873764213240487826144854602059159175168, 269408897913680799369637568369205764125138943551635280664586115826945213029165205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert264 : impossible prefix264 :=
  replay [] True.intro prefix264 7 (by decide +kernel)

private def prefix265 : State := ⟨665845759, [67, 487, 823, 5503, 1048573, 2096893, 4194271, 665845759], 1, 166989210143888330878680973279427461622676757915968662885084811658442684938321920, 83532782933506851428935806768127155668311609246039561023186824376084859977609365, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert265 : impossible prefix265 :=
  replay [] True.intro prefix265 8 (by decide +kernel)

private def prefix266 : State := ⟨2147483647, [5, 67, 127, 487, 823, 5503, 1048573, 2096893, 4194271, 2147483647], 1, 538573074605800475022895485474436915595656693247092632423076683899985226383753216, 269409668700926053065238833558906827270672061089336992852052232074820821508305045, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert266 : impossible prefix266 :=
  replay [] True.intro prefix266 6 (by decide +kernel)

private def prefix267 : State := ⟨1078722559, [67, 127, 487, 5503, 1048573, 2096893, 4194271, 1078722559], 1, 270535669189803339199122915371985828573746007411106711721308661407280176583147520, 135329685814555195833956554679570535493810142801098558746198681616974658174857365, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert267 : impossible prefix267 :=
  replay [] True.intro prefix267 8 (by decide +kernel)

private def prefix268 : State := ⟨4194271, [5, 67, 127, 487, 823, 5503, 1048573, 2096893, 4194271], 1, 250792631230224145121358095423521900361243958234364461350756084499873792, 125453653198843685101756136240746343280849235304718012063191386003984235, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert268 : impossible prefix268 :=
  replay [prefix263, prefix264, prefix265, prefix266, prefix267] ⟨cert263, cert264, cert265, cert266, cert267, True.intro⟩ prefix268 9 (by decide +kernel)

private def prefix269 : State := ⟨1685503, [5, 67, 127, 487, 5503, 131071, 1048447, 1048573, 1685503], 1, 48063068183967330831543121534547691656608806220117428561694949376, 24042525467354202368540221041375343847045769526192424468959181735, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert269 : impossible prefix269 :=
  replay [] True.intro prefix269 17 (by decide +kernel)

private def prefix270 : State := ⟨1048573, [5, 67, 127, 487, 823, 5503, 131071, 1048447, 1048573], 1, 28515546794292585975199774983950018307051663015998436409344, 14264302980982058393571664388242170940689971792510855494745, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert270 : impossible prefix270 :=
  replay [prefix269, prefix268] ⟨cert269, cert268, True.intro⟩ prefix270 10 (by decide +kernel)

private def prefix271 : State := ⟨1310719, [67, 127, 487, 823, 5503, 131071, 524287, 1048447, 1310719], 1, 35644501479356896403509765707487471552240238407903944376320, 17830416135957937688233302188109354382775657143477884709235, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert271 : impossible prefix271 :=
  replay [prefix259] ⟨cert259, True.intro⟩ prefix271 14 (by decide +kernel)

private def prefix272 : State := ⟨1685503, [5, 67, 127, 487, 5503, 131071, 524287, 1048447, 1685503], 1, 45836601121110508968888339339472170449208931577663978471424, 22928804639595147279722271164120517929648931954372680270195, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert272 : impossible prefix272 :=
  replay [] True.intro prefix272 10 (by decide +kernel)

private def prefix273 : State := ⟨357826687, [5, 67, 487, 8191, 131071, 1048573, 1685503, 357826687], 1, 64096374952431113462858158118791652817614241901195927423008727444382737533763584, 32062841536155443538551130053334819889655035909592772986650151600068320184301735, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert273 : impossible prefix273 :=
  replay [] True.intro prefix273 9 (by decide +kernel)

private def prefix274 : State := ⟨2795521, [5, 67, 487, 8191, 131071, 1048573, 1685503, 2795521], 1, 179126870918110818673363340966875150513128416797116953509651933632135168, 89604388663597479353324840339074038627127428060145701169153299066450905, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert274 : impossible prefix274 :=
  replay [prefix273] ⟨cert273, True.intro⟩ prefix274 11 (by decide +kernel)

private def prefix275 : State := ⟨1397761, [5, 67, 487, 823, 8191, 131071, 1048573, 1397761], 1, 38016141685886179913421731817997597867420364768274636865536, 19016780437161308985821050741691058390390506780668708944935, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert275 : impossible prefix275 :=
  replay [prefix274] ⟨cert274, True.intro⟩ prefix275 12 (by decide +kernel)

private def prefix276 : State := ⟨1048447, [5, 67, 127, 487, 823, 5503, 131071, 524287, 1048447], 1, 27194596465573804018791019979467370263855162359545856, 13603538314435006807891929687529786615419214296487565, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert276 : impossible prefix276 :=
  replay [prefix270, prefix271, prefix272, prefix260, prefix261] ⟨cert270, cert271, cert272, cert260, cert261, True.intro⟩ prefix276 13 (by decide +kernel)

private def prefix277 : State := ⟨1310719, [67, 127, 487, 823, 5503, 8191, 131071, 524287, 1310719], 1, 33997395654679007832062024733212778842861294416035840, 17006502127392169263904901428598063977268910248661005, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert277 : impossible prefix277 :=
  replay [] True.intro prefix277 15 (by decide +kernel)

private def prefix278 : State := ⟨441127, [5, 127, 487, 5503, 8191, 131071, 441127], 1, 21823802890659486535793776924420216099524575232, 10916915629883769284067093541086499632532844795, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert278 : impossible prefix278 :=
  replay [] True.intro prefix278 12 (by decide +kernel)

private def prefix279 : State := ⟨524287, [5, 67, 127, 487, 823, 5503, 8191, 131071, 524287], 1, 25937954448455053582810992991037581514634166272, 12974941331736374664519932516884293259858833395, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert279 : impossible prefix279 :=
  replay [prefix276, prefix277, prefix275] ⟨cert276, cert277, cert275, True.intro⟩ prefix279 13 (by decide +kernel)

private def prefix280 : State := ⟨262111, [5, 67, 127, 487, 823, 5503, 131071, 262111], 1, 12967394097124959954638967504247365123679715328, 6486666362894279087011472784816444029004836435, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert280 : impossible prefix280 :=
  replay [] True.intro prefix280 14 (by decide +kernel)

private def prefix281 : State := ⟨1048447, [5, 67, 127, 487, 823, 5503, 131071, 1048447], 1, 51869576388499839818555870016989460494718861312, 25946739694928554032222675152215840971489306995, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert281 : impossible prefix281 :=
  replay [] True.intro prefix281 12 (by decide +kernel)

private def prefix282 : State := ⟨262111, [5, 127, 823, 5503, 261031, 262111], 1, 25824774291692524313959647869634233192171962368, 12918349653032757546380906169125292408962787035, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert282 : impossible prefix282 :=
  replay [] True.intro prefix282 16 (by decide +kernel)

private def prefix283 : State := ⟨262111, [5, 67, 127, 487, 823, 5503, 262111], 1, 98933365609168700825797786745051308621824, 49489714451665731450980558512687352877485, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert283 : impossible prefix283 :=
  replay [] True.intro prefix283 13 (by decide +kernel)

private def prefix284 : State := ⟨131071, [5, 67, 127, 487, 823, 5503, 8191, 131071], 1, 49472721955213648954030977232051051167744, 24747783812561392261337650021618489987085, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert284 : impossible prefix284 :=
  replay [prefix278, prefix279, prefix280, prefix281] ⟨cert278, cert279, cert280, cert281, True.intro⟩ prefix284 12 (by decide +kernel)

private def prefix285 : State := ⟨110281, [5, 127, 487, 5503, 8191, 110281], 1, 41625600606268857070529512261238510321664, 20822381355395799986057765501400833855435, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert285 : impossible prefix285 :=
  replay [] True.intro prefix285 11 (by decide +kernel)

private def prefix286 : State := ⟨261031, [5, 127, 823, 5503, 8191, 261031], 1, 98525722941691049299382126227087020785664, 49285797440903882501615369706442279831685, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert286 : impossible prefix286 :=
  replay [prefix282] ⟨cert282, True.intro⟩ prefix286 13 (by decide +kernel)

private def prefix287 : State := ⟨110059, [67, 127, 487, 823, 8191, 110059], 1, 41541807391287339812321848710323628933120, 20780465080961419924243810024561568840465, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert287 : impossible prefix287 :=
  replay [] True.intro prefix287 10 (by decide +kernel)

private def prefix288 : State := ⟨15583, [5, 67, 127, 823, 5503, 15583], 1, 718033778434665412921103415251042304, 359206217608067139855141049991292755, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert288 : impossible prefix288 :=
  replay [] True.intro prefix288 15 (by decide +kernel)

private def prefix289 : State := ⟨8191, [5, 67, 127, 487, 823, 5503, 8191], 1, 377446914331158820755241220337303552, 188812047001711990152952598375067635, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert289 : impossible prefix289 :=
  replay [prefix283, prefix284, prefix285, prefix286, prefix287] ⟨cert283, cert284, cert285, cert286, cert287, True.intro⟩ prefix289 12 (by decide +kernel)

private def prefix290 : State := ⟨8191, [5, 43, 67, 127, 487, 823, 8191], 1, 68576837632841355515123768229888, 34310748137690712366518734940045, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert290 : impossible prefix290 :=
  replay [prefix256, prefix257] ⟨cert256, cert257, True.intro⟩ prefix290 15 (by decide +kernel)

private def prefix291 : State := ⟨1279, [43, 67, 103, 127, 487, 1279], 1, 13003799611810026455386030080, 6509744917273014007576620635, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert291 : impossible prefix291 :=
  replay [prefix233, prefix200, prefix199] ⟨cert233, cert200, cert199, True.intro⟩ prefix291 15 (by decide +kernel)

private def prefix292 : State := ⟨859, [67, 103, 127, 487, 859], 1, 8736927864184861524712488960, 4372064803704080557082343335, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert292 : impossible prefix292 :=
  replay [prefix247, prefix244, prefix245, prefix246, prefix243] ⟨cert247, cert244, cert245, cert246, cert243, True.intro⟩ prefix292 16 (by decide +kernel)

private def prefix293 : State := ⟨823, [5, 43, 67, 127, 487, 823], 1, 8371196000102704530654756864, 4188835079683886261325690995, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert293 : impossible prefix293 :=
  replay [prefix290, prefix288, prefix289] ⟨cert290, cert288, cert289, True.intro⟩ prefix293 11 (by decide +kernel)

private def prefix294 : State := ⟨2557, [43, 67, 127, 823, 1951, 2557], 1, 109637219165505117129804124457533440, 54881104436268529256760636032223905, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert294 : impossible prefix294 :=
  replay [] True.intro prefix294 17 (by decide +kernel)

private def prefix295 : State := ⟨1279, [43, 61, 67, 127, 823, 1279], 1, 21957235410105454506635427840, 11001067899210863507670551915, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert295 : impossible prefix295 :=
  replay [prefix294] ⟨cert294, True.intro⟩ prefix295 16 (by decide +kernel)

private def prefix296 : State := ⟨823, [5, 43, 61, 67, 127, 823], 1, 17154090164144886333308928, 8601304065059314704980885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert296 : impossible prefix296 :=
  replay [prefix295] ⟨cert295, True.intro⟩ prefix296 15 (by decide +kernel)

private def prefix297 : State := ⟨79, [13, 43, 61, 67, 79], 1, 125108597280976404480, 63117619522335583205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert297 : impossible prefix297 :=
  replay [prefix191, prefix192, prefix193, prefix194, prefix195, prefix178, prefix179, prefix196, prefix197] ⟨cert191, cert192, cert193, cert194, cert195, cert178, cert179, cert196, cert197, True.intro⟩ prefix297 14 (by decide +kernel)

private def prefix298 : State := ⟨67, [5, 13, 43, 61, 67], 1, 1563857466012205056, 798957209143488395, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert298 : impossible prefix298 :=
  replay [prefix297, prefix296, prefix291, prefix292, prefix293] ⟨cert297, cert296, cert291, cert292, cert293, True.intro⟩ prefix298 17 (by decide +kernel)

private def prefix299 : State := ⟨61, [5, 13, 17, 43, 61], 1, 22997903911944192, 11924734464828185, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert299 : impossible prefix299 :=
  replay [prefix298, prefix146, prefix76] ⟨cert298, cert146, cert76, True.intro⟩ prefix299 18 (by decide +kernel)

private def prefix300 : State := ⟨1281463, [127, 2143, 15583, 16381, 131071, 144847, 1048573, 1281463], 1, 363725943611683814906160945422068715017669899464122595450357183420563563533479644632186880, 181946134987506842988086251061819531913239355671199342136664015251983445019969240509557755, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert300 : impossible prefix300 :=
  replay [] True.intro prefix300 10 (by decide +kernel)

private def prefix301 : State := ⟨131071, [11, 127, 823, 2143, 15583, 16381, 20023, 131071], 1, 22251906642749662916837946534652869670009972225615567131770880, 11131227921168528721019990993403799302042522932107864067426135, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert301 : impossible prefix301 :=
  replay [prefix300] ⟨cert300, True.intro⟩ prefix301 18 (by decide +kernel)

private def prefix302 : State := ⟨61, [5, 11, 13, 17, 61], 1, 522679634362368, 277319406158795, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert302 : impossible prefix302 :=
  replay [prefix301] ⟨cert301, True.intro⟩ prefix302 24 (by decide +kernel)

private def prefix303 : State := ⟨3967, [17, 19, 43, 1663, 3967], 1, 48983695500128173424640, 24503432901467112007415, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert303 : impossible prefix303 :=
  replay [] True.intro prefix303 14 (by decide +kernel)

private def prefix304 : State := ⟨3967, [13, 17, 19, 43, 3967], 1, 29437317007288565760, 14734475587172045705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert304 : impossible prefix304 :=
  replay [] True.intro prefix304 18 (by decide +kernel)

private def prefix305 : State := ⟨1663, [17, 19, 31, 43, 1663], 1, 12344681325637140480, 6176816965330756745, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert305 : impossible prefix305 :=
  replay [prefix303] ⟨cert303, True.intro⟩ prefix305 18 (by decide +kernel)

private def prefix306 : State := ⟨210943, [11, 127, 271, 607, 991, 131071, 210943], 1, 10180719045128099007540253260156764160, 5092702897226363777639629394902210355, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert306 : impossible prefix306 :=
  replay [] True.intro prefix306 12 (by decide +kernel)

private def prefix307 : State := ⟨524287, [11, 31, 127, 271, 1213, 8191, 13183, 524287], 1, 25516166030008799370640242493585159618560, 12763918522365776154161611894477208842055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert307 : impossible prefix307 :=
  replay [] True.intro prefix307 10 (by decide +kernel)

private def prefix308 : State := ⟨1048447, [11, 31, 1213, 26161, 34687, 131071, 524287, 1048447], 1, 241365530670290965835622555175146485291649268130764554240, 120737991363777468138174131675845585727917634148174485015, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert308 : impossible prefix308 :=
  replay [] True.intro prefix308 12 (by decide +kernel)

private def prefix309 : State := ⟨1048573, [11, 31, 1213, 8191, 26161, 34687, 131071, 1048573], 1, 241394537408693305924683041190620851647583704371555205120, 120752501383751616531927378087529873578235025129218514885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert309 : impossible prefix309 :=
  replay [] True.intro prefix309 14 (by decide +kernel)

private def prefix310 : State := ⟨131071, [11, 31, 1213, 8191, 26161, 34687, 131071], 1, 439094943127406423969662612950860219295989760, 219648567833490837537552688476420180704234135, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert310 : impossible prefix310 :=
  replay [prefix308, prefix309] ⟨cert308, cert309, True.intro⟩ prefix310 11 (by decide +kernel)

private def prefix311 : State := ⟨8126431, [11, 271, 1213, 52321, 524221, 1048573, 4194271, 8126431], 1, 433054739064586143844045348530439127118248188741898654939089137395686049545687777935360, 216626389105810142673620543128364323175837704205387620627197276330208158061378954571855, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert311 : impossible prefix311 :=
  replay [] True.intro prefix311 13 (by decide +kernel)

private def prefix312 : State := ⟨4194271, [11, 271, 1213, 52321, 253951, 524221, 1048573, 4194271], 1, 53289652711618843773509130271494196606610156676620028930173677377191619833364480, 26657014512989791296280069704445201488308668861568826539866920217523308579298705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert312 : impossible prefix312 :=
  replay [prefix311] ⟨cert311, True.intro⟩ prefix312 11 (by decide +kernel)

private def prefix313 : State := ⟨524221, [11, 271, 1213, 52321, 131071, 253951, 524221], 1, 23110923298977559593736543022349615561446412859992848015032320, 11560783302480651567064935628061506188710833045085055599625605, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert313 : impossible prefix313 :=
  replay [prefix312] ⟨cert312, True.intro⟩ prefix313 17 (by decide +kernel)

private def prefix314 : State := ⟨1048447, [1213, 52321, 131071, 190783, 253951, 524287, 1048447], 1, 17638998048130083614015251153588383381788747757297710224868722606080, 8823539680963445186355563938304377276132994941513874095582128008585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert314 : impossible prefix314 :=
  replay [] True.intro prefix314 15 (by decide +kernel)

private def prefix315 : State := ⟨253951, [1213, 8191, 52321, 131071, 190783, 253951], 1, 32089067661231907594218595725606435890608655122217041920, 16051930566794562061081567218953570755692008800960768265, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert315 : impossible prefix315 :=
  replay [prefix314] ⟨cert314, True.intro⟩ prefix315 15 (by decide +kernel)

private def prefix316 : State := ⟨190783, [31, 1213, 8191, 52321, 131071, 190783], 1, 126358790878716874032173779791481996167026269224960, 63208770852623388216945659670383541532390141409015, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert316 : impossible prefix316 :=
  replay [prefix315] ⟨cert315, True.intro⟩ prefix316 11 (by decide +kernel)

private def prefix317 : State := ⟨131071, [11, 31, 271, 1213, 8191, 52321, 131071], 1, 662313353733630042520199701188160412650045440, 331312385551246118453665471611115987967429705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert317 : impossible prefix317 :=
  replay [prefix316, prefix313] ⟨cert316, cert313, True.intro⟩ prefix317 15 (by decide +kernel)

private def prefix318 : State := ⟨34687, [11, 31, 1213, 8191, 26161, 34687], 1, 3350028557795764343030262855154878382080, 1675798367552630540222876826120348366185, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert318 : impossible prefix318 :=
  replay [prefix310] ⟨cert310, True.intro⟩ prefix318 13 (by decide +kernel)

private def prefix319 : State := ⟨260045791, [11, 103, 271, 16381, 308101, 524287, 67108351, 260045791], 1, 46112379979765016126058417152935483239833132947316209122771717069501270557982720, 23066732434227755149303903571358755448503566075616857773281436084395225814064535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert319 : impossible prefix319 :=
  replay [] True.intro prefix319 10 (by decide +kernel)

private def prefix320 : State := ⟨65011447, [11, 103, 271, 16381, 131071, 308101, 524287, 65011447], 1, 171783312380272041720151379790012885578806692151061201453627251454115840, 85930930444558296586509537537957439777306901053902415634837879203571345, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert320 : impossible prefix320 :=
  replay [] True.intro prefix320 8 (by decide +kernel)

private def prefix321 : State := ⟨8126431, [11, 103, 271, 16381, 131071, 308101, 524287, 8126431], 1, 2642354810806122049768086688209327156946368771097994947807150080, 1321781538635162152082379239120111259441847234286331384607358135, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert321 : impossible prefix321 :=
  replay [prefix320, prefix319] ⟨cert320, cert319, True.intro⟩ prefix321 11 (by decide +kernel)

private def prefix322 : State := ⟨16777183, [11, 103, 271, 16381, 131071, 253951, 308101, 16777183], 1, 5455195201803140413334701834216850916649041917112570839260200960, 2728845019382270723785128744724328008201429250757885723536080055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert322 : impossible prefix322 :=
  replay [] True.intro prefix322 10 (by decide +kernel)

private def prefix323 : State := ⟨1048573, [11, 103, 127, 271, 1213, 16381, 131071, 507901, 1048573], 1, 562050991511378257487277291895704793840165287750750756730306560, 281154125396657570972655345650372928597992633282088034928542205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert323 : impossible prefix323 :=
  replay [] True.intro prefix323 12 (by decide +kernel)

private def prefix324 : State := ⟨308101, [11, 103, 271, 16381, 131071, 253951, 308101], 1, 620185074556286078888024932399611676638921495674880, 310234962828697623491059100658130528032154325418455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert324 : impossible prefix324 :=
  replay [prefix321, prefix322] ⟨cert321, cert322, True.intro⟩ prefix324 13 (by decide +kernel)

private def prefix325 : State := ⟨4194271, [11, 127, 271, 1213, 16381, 210943, 253951, 4194271], 1, 1780945218905368209522669396319788139189053734197835857920, 890880059458803564071122848544346672102386182339307759115, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert325 : impossible prefix325 :=
  replay [] True.intro prefix325 16 (by decide +kernel)

private def prefix326 : State := ⟨524287, [31, 103, 127, 1213, 16381, 131071, 190783, 524287], 1, 792842683738939296556028336341416981872605648650240, 396603431955852402414793028120838426596537186710805, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert326 : impossible prefix326 :=
  replay [] True.intro prefix326 15 (by decide +kernel)

private def prefix327 : State := ⟨210943, [11, 31, 127, 271, 1213, 16381, 131071, 210943], 1, 1672023327614416605159313810119648339484999680, 836397687275451398412585858500076233336582315, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert327 : impossible prefix327 :=
  replay [prefix325] ⟨cert325, True.intro⟩ prefix327 13 (by decide +kernel)

private def prefix328 : State := ⟨253951, [11, 103, 127, 271, 1213, 16381, 131071, 253951], 1, 2012921287613472417861698179173168874719805440, 1006926179495352574289142523581976455876982955, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert328 : impossible prefix328 :=
  replay [prefix324, prefix323] ⟨cert324, cert323, True.intro⟩ prefix328 13 (by decide +kernel)

private def prefix329 : State := ⟨190783, [31, 103, 127, 1213, 16381, 131071, 190783], 1, 1512227408864859192955071137125810588593684480, 756462456547372722220449921742935504020769515, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert329 : impossible prefix329 :=
  replay [prefix326] ⟨cert326, True.intro⟩ prefix329 11 (by decide +kernel)

private def prefix330 : State := ⟨290047, [31, 127, 271, 1213, 16381, 131071, 290047], 1, 2299032075469822832094056488914516466791874560, 1150048306894198204042681153204285571223390635, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert330 : impossible prefix330 :=
  replay [] True.intro prefix330 11 (by decide +kernel)

private def prefix331 : State := ⟨131071, [11, 31, 103, 127, 271, 1213, 16381, 131071], 1, 7926384858608998621242196081043539230720, 3965041206749934334927377815334361573205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert331 : impossible prefix331 :=
  replay [prefix327, prefix328, prefix329, prefix330] ⟨cert327, cert328, cert329, cert330, True.intro⟩ prefix331 14 (by decide +kernel)

private def prefix332 : State := ⟨18127, [31, 127, 271, 1213, 8191, 18127], 1, 66918808538936804074536005837783040, 33475464864046302839523524966007785, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert332 : impossible prefix332 :=
  replay [] True.intro prefix332 21 (by decide +kernel)

private def prefix333 : State := ⟨26161, [11, 31, 271, 1213, 8191, 26161], 1, 96576007777783796789387190243164160, 48312000679004541765585862891583255, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert333 : impossible prefix333 :=
  replay [prefix318, prefix317] ⟨cert318, cert317, True.intro⟩ prefix333 13 (by decide +kernel)

private def prefix334 : State := ⟨16381, [11, 31, 103, 127, 271, 1213, 16381], 1, 60473517292854298562944000862453760, 30251094496493765477698177440733355, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert334 : impossible prefix334 :=
  replay [prefix331] ⟨cert331, True.intro⟩ prefix334 14 (by decide +kernel)

private def prefix335 : State := ⟨8191, [11, 31, 103, 127, 271, 1213, 8191], 1, 3691461194778067303317299527680, 1846718423569609027391378880455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert335 : impossible prefix335 :=
  replay [prefix332, prefix333, prefix334, prefix307] ⟨cert332, cert333, cert334, cert307, True.intro⟩ prefix335 12 (by decide +kernel)

private def prefix336 : State := ⟨991, [11, 103, 127, 271, 607, 991], 1, 368214892137690764012421120, 184194479408962881177354035, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert336 : impossible prefix336 :=
  replay [prefix306] ⟨cert306, True.intro⟩ prefix336 14 (by decide +kernel)

private def prefix337 : State := ⟨131071, [103, 127, 3343, 7933, 8191, 69247, 131071], 1, 2590136293616163064563274618550728893902188707840, 1295663016511434340252644284090800083651878683205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert337 : impossible prefix337 :=
  replay [] True.intro prefix337 13 (by decide +kernel)

private def prefix338 : State := ⟨69247, [103, 127, 3343, 7933, 8191, 69247], 1, 19761171673707298771387288044362860823838720, 9885199750604133181654555806324816959143355, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert338 : impossible prefix338 :=
  replay [prefix337] ⟨cert337, True.intro⟩ prefix338 14 (by decide +kernel)

private def prefix339 : State := ⟨8191, [103, 127, 541, 3343, 7933, 8191], 1, 285368121443323977174608480307920240640, 142752751030429234214544396238462560965, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert339 : impossible prefix339 :=
  replay [prefix338] ⟨cert338, True.intro⟩ prefix339 16 (by decide +kernel)

private def prefix340 : State := ⟨3967, [103, 127, 541, 3343, 3967], 1, 4390594373849824670084109434880, 2196899076007891851405816661655, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert340 : impossible prefix340 :=
  replay [prefix339] ⟨cert339, True.intro⟩ prefix340 16 (by decide +kernel)

private def prefix341 : State := ⟨524287, [19, 127, 7933, 8191, 13183, 131071, 190387, 524287], 1, 63707864779643885399648352490808308243571263502595297116160, 31868546039539377472313488224816664867490805593274129405545, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert341 : impossible prefix341 :=
  replay [] True.intro prefix341 12 (by decide +kernel)

private def prefix342 : State := ⟨524287, [19, 127, 4327, 8191, 13183, 131071, 349051, 524287], 1, 116800205984958387537649729676353665194418958485345156464640, 58427034743166598801853568669922219944967530257517205182785, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert342 : impossible prefix342 :=
  replay [] True.intro prefix342 15 (by decide +kernel)

private def prefix343 : State := ⟨1015423, [11, 127, 13183, 131071, 262111, 524287, 657703, 1015423], 1, 58575808166481976334713757008765661715337752908096966972486175047024640, 29301309221297511682746870101777813700219263475446468634004316160262565, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert343 : impossible prefix343 :=
  replay [] True.intro prefix343 12 (by decide +kernel)

private def prefix344 : State := ⟨1015423, [11, 19, 127, 4327, 13183, 131071, 262111, 524287, 1015423], 1, 89061048992376473816053660930700834593278667771667751712755548160, 44550973952220853003174487727405551898378543925520285955825526355, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert344 : impossible prefix344 :=
  replay [] True.intro prefix344 11 (by decide +kernel)

private def prefix345 : State := ⟨23065723, [19, 127, 4327, 7933, 13183, 131071, 1048573, 23065723], 1, 1112043564498933136479949187997061159295010463969319357504503269795186585108480, 556276052481656683759508472131472118495306655922670773777218923932283830624215, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert345 : impossible prefix345 :=
  replay [] True.intro prefix345 11 (by decide +kernel)

private def prefix346 : State := ⟨13393927, [11, 19, 4327, 7933, 131071, 524221, 1048573, 13393927], 1, 645747405794072039829602264714998817257758781543196202444006373760533329346560, 323021343783044583572643356187467956571813820535448639047888701783488970654035, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert346 : impossible prefix346 :=
  replay [] True.intro prefix346 10 (by decide +kernel)

private def prefix347 : State := ⟨1048573, [11, 19, 127, 4327, 7933, 13183, 131071, 524221, 1048573], 1, 48211951400221954293736853349890996670861511391071850053547127755243520, 24117000472157611697647997946193670950410123971516989681061327404837205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert347 : impossible prefix347 :=
  replay [prefix345, prefix346] ⟨cert345, cert346, True.intro⟩ prefix347 14 (by decide +kernel)

private def prefix348 : State := ⟨1015423, [11, 19, 127, 4327, 13183, 131071, 524221, 524287, 1015423], 1, 46687761224881579856799282240413852912157729776599212138364138967531520, 23354556116207167782177133130948265821719898675180169824048813251344455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert348 : impossible prefix348 :=
  replay [] True.intro prefix348 13 (by decide +kernel)

private def prefix349 : State := ⟨524287, [11, 19, 127, 4327, 7933, 13183, 131071, 524221, 524287], 1, 45978587491414010164029294403533748377187982337032817954237972480, 22999829742094839079060778740434543851892165802015681961161814585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert349 : impossible prefix349 :=
  replay [prefix347, prefix348] ⟨cert347, cert348, True.intro⟩ prefix349 10 (by decide +kernel)

private def prefix350 : State := ⟨349051, [19, 127, 4327, 13183, 131071, 262111, 349051], 1, 58392974073656869648491756334168266089324077694913462927360, 29209895541118014329084338802300997339234778515065397707105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert350 : impossible prefix350 :=
  replay [] True.intro prefix350 11 (by decide +kernel)

private def prefix351 : State := ⟨524287, [11, 19, 127, 4327, 7933, 13183, 131071, 262111, 524287], 1, 87708237142687659358114108914798975199796998861232107683840, 43874300613853392136256996076911348175468296390292800099885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert351 : impossible prefix351 :=
  replay [prefix344, prefix343] ⟨cert344, cert343, True.intro⟩ prefix351 15 (by decide +kernel)

private def prefix352 : State := ⟨500953, [11, 127, 4327, 7933, 131071, 262111, 500953], 1, 83804687937885196125192061075790797848203860793170298142720, 41921624063560031720859664564860411573327909106284056420315, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert352 : impossible prefix352 :=
  replay [] True.intro prefix352 10 (by decide +kernel)

private def prefix353 : State := ⟨262111, [11, 19, 127, 4327, 7933, 13183, 131071, 262111], 1, 167290186200499838558414666967008543395608899805511680, 83683746905518145855718329992754632816507554813094355, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert353 : impossible prefix353 :=
  replay [prefix350, prefix351, prefix352, prefix349] ⟨cert350, cert351, cert352, cert349, True.intro⟩ prefix353 14 (by decide +kernel)

private def prefix354 : State := ⟨524287, [11, 19, 127, 4327, 7933, 8191, 13183, 131071, 524287], 1, 334621219717859767420469527968192891587554170969784320, 167388246253890115776358092857267906251428960975666035, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert354 : impossible prefix354 :=
  replay [] True.intro prefix354 11 (by decide +kernel)

private def prefix355 : State := ⟨500953, [11, 127, 4327, 7933, 8191, 131071, 500953], 1, 319728543286401218277652534320408061623290275886530560, 159938438537718873762870175478558364865755001149452165, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert355 : impossible prefix355 :=
  replay [] True.intro prefix355 15 (by decide +kernel)

private def prefix356 : State := ⟨131071, [11, 19, 127, 4327, 7933, 8191, 13183, 131071], 1, 638239325938910994378031783996949942755802480640, 319268351597293306483582642440624898674636145805, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert356 : impossible prefix356 :=
  replay [prefix353, prefix354, prefix355, prefix342, prefix341] ⟨cert353, cert354, cert355, cert342, cert341, True.intro⟩ prefix356 13 (by decide +kernel)

private def prefix357 : State := ⟨131071, [4327, 7933, 8191, 52321, 53503, 131071], 1, 3545503310026249731652051923430965587279761808308316405760, 1773577330059374811990712237409718667039925454118580621405, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert357 : impossible prefix357 :=
  replay [] True.intro prefix357 16 (by decide +kernel)

private def prefix358 : State := ⟨52321, [11, 19, 4327, 7933, 8191, 52321], 1, 505570491253794912466599599515274607291027947520, 252909639072190996796883182394890865643836046685, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert358 : impossible prefix358 :=
  replay [prefix357] ⟨cert357, True.intro⟩ prefix358 15 (by decide +kernel)

private def prefix359 : State := ⟨13697023, [127, 4327, 16381, 63463, 131071, 210943, 1048573, 13697023], 1, 79945334704953848827640554104670116491091273433177402927719406209727211765760, 39990947092286411732528790174219867255038930225830191005928110438998857794195, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert359 : impossible prefix359 :=
  replay [] True.intro prefix359 12 (by decide +kernel)

private def prefix360 : State := ⟨1048573, [11, 19, 127, 4327, 16381, 63463, 131071, 210943, 1048573], 1, 5836693774133260540949665716046793558300786611250546317778183509770240, 2919681677711018790910170054779047042195879369249083615171567605529965, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert360 : impossible prefix360 :=
  replay [prefix359] ⟨cert359, True.intro⟩ prefix360 12 (by decide +kernel)

private def prefix361 : State := ⟨210943, [11, 19, 127, 4327, 16381, 63463, 131071, 210943], 1, 10616904377028521754271228424394230198058923217256993259520, 5310895357776849405819931960948500918950745182398681803215, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert361 : impossible prefix361 :=
  replay [prefix360] ⟨cert360, True.intro⟩ prefix361 11 (by decide +kernel)

private def prefix362 : State := ⟨290047, [19, 127, 4327, 16381, 63463, 131071, 290047], 1, 14598243518414217412122939083542066522331019423728365731840, 7302490558288740748021284448771610558486922002243214806735, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert362 : impossible prefix362 :=
  replay [] True.intro prefix362 10 (by decide +kernel)

private def prefix363 : State := ⟨53503, [103, 127, 4327, 7933, 16381, 53503], 1, 323727514358672968472866552742752386016125911040, 161939781753696240093366636829096502374079926055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert363 : impossible prefix363 :=
  replay [] True.intro prefix363 13 (by decide +kernel)

private def prefix364 : State := ⟨63463, [11, 19, 103, 127, 4327, 16381, 63463], 1, 383990785198467801868308965745851477013446000640, 192086132916562145768374238324672473135454728655, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert364 : impossible prefix364 :=
  replay [prefix361, prefix362] ⟨cert361, cert362, True.intro⟩ prefix364 14 (by decide +kernel)

private def prefix365 : State := ⟨13183, [11, 19, 127, 4327, 7933, 8191, 13183], 1, 4869379622947013812088255187965011159941120, 2435842799683326643449600921947836658563955, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert365 : impossible prefix365 :=
  replay [prefix356] ⟨cert356, True.intro⟩ prefix365 11 (by decide +kernel)

private def prefix366 : State := ⟨7933, [11, 19, 103, 127, 4327, 7933], 1, 45085459060548706536971297661911040, 22557869458828241821571803965685235, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert366 : impossible prefix366 :=
  replay [prefix365, prefix363, prefix364, prefix358] ⟨cert365, cert363, cert364, cert358, True.intro⟩ prefix366 14 (by decide +kernel)

private def prefix367 : State := ⟨607, [11, 31, 103, 127, 271, 607], 1, 371184367074285044367360, 185867284973726418947885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert367 : impossible prefix367 :=
  replay [prefix336, prefix335] ⟨cert336, cert335, True.intro⟩ prefix367 14 (by decide +kernel)

private def prefix368 : State := ⟨16381, [103, 127, 373, 991, 1213, 16381], 1, 82485877587453263239855617176386928640, 41262381265562527499899584515590404215, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert368 : impossible prefix368 :=
  replay [] True.intro prefix368 16 (by decide +kernel)

private def prefix369 : State := ⟨373, [19, 31, 103, 127, 373], 1, 839438330143325552640, 421457517737101310465, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert369 : impossible prefix369 :=
  replay [prefix368] ⟨cert368, True.intro⟩ prefix369 20 (by decide +kernel)

private def prefix370 : State := ⟨131071, [11, 823, 7933, 8191, 9661, 69247, 131071], 1, 35384343091118447562830956290462807130549861752860835840, 17700595068723784829420237385193654832278885784189842415, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert370 : impossible prefix370 :=
  replay [] True.intro prefix370 14 (by decide +kernel)

private def prefix371 : State := ⟨63463, [11, 541, 823, 8191, 9661, 63463], 1, 247412374625005602630306723600166737673376980008960, 123765867155400338242306604159868095943318078572585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert371 : impossible prefix371 :=
  replay [] True.intro prefix371 12 (by decide +kernel)

private def prefix372 : State := ⟨4327, [11, 151, 823, 3967, 4327], 1, 5560388415773495002070382500904960, 2782490475107928602729148741008705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert372 : impossible prefix372 :=
  replay [] True.intro prefix372 18 (by decide +kernel)

private def prefix373 : State := ⟨127, [11, 17, 19, 31, 103, 127], 1, 2244487513752207360, 1129912916185258205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert373 : impossible prefix373 :=
  replay [prefix369, prefix367, prefix340, prefix366] ⟨cert369, cert367, cert340, cert366, True.intro⟩ prefix373 15 (by decide +kernel)

private def prefix374 : State := ⟨34851847, [11, 19, 1663, 16381, 131071, 1015423, 34851847], 1, 1641703556844805088108471950438949871306884523609983853527040, 821227157150530998431970611422926899828542363008210919713455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert374 : impossible prefix374 :=
  replay [] True.intro prefix374 12 (by decide +kernel)

private def prefix375 : State := ⟨33548287, [11, 19, 127, 1663, 34303, 131071, 1015423, 33548287], 1, 1580299091619299280764922199627624242483965222756926347018240, 790510883405407929679947810157144039323602849107470352750055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert375 : impossible prefix375 :=
  replay [] True.intro prefix375 9 (by decide +kernel)

private def prefix376 : State := ⟨20856223, [11, 127, 1663, 16381, 131071, 1015423, 20856223], 1, 982436774174843989734203686876851891490734045624872227307520, 491443013714237844315964930102066347746870956016942165865095, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert376 : impossible prefix376 :=
  replay [] True.intro prefix376 11 (by decide +kernel)

private def prefix377 : State := ⟨1015423, [11, 19, 127, 1663, 16381, 34303, 131071, 1015423], 1, 47105208218651851348269163530121842357021771804180480, 23563375483386318045983921925943462905381811271242265, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert377 : impossible prefix377 :=
  replay [prefix374, prefix375, prefix376] ⟨cert374, cert375, cert376, True.intro⟩ prefix377 10 (by decide +kernel)

private def prefix378 : State := ⟨1509331, [19, 127, 1663, 7933, 16381, 131071, 1509331], 1, 70017448997733199234197530420047054795246502821232640, 35024746417714543399807724332033224390665599053631205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert378 : impossible prefix378 :=
  replay [] True.intro prefix378 11 (by decide +kernel)

private def prefix379 : State := ⟨622477, [11, 127, 1663, 7933, 274423, 524287, 622477], 1, 31697688448880702831203498429680036781698510969567455477760, 15856115510624961848790839524188692257427646489355300946285, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert379 : impossible prefix379 :=
  replay [] True.intro prefix379 10 (by decide +kernel)

private def prefix380 : State := ⟨524287, [11, 19, 127, 1663, 7933, 16381, 274423, 524287], 1, 50921781089260508533961840305488767123815638415441920, 25472612659784958880072419582070811061979232147300705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert380 : impossible prefix380 :=
  replay [prefix379] ⟨cert379, True.intro⟩ prefix380 12 (by decide +kernel)

private def prefix381 : State := ⟨131071, [11, 19, 127, 1663, 7933, 16381, 34303, 131071], 1, 46389693584799897725747238129216802396852715520, 23205477405363398353182783850615421263238878055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert381 : impossible prefix381 :=
  replay [prefix377, prefix378] ⟨cert377, cert378, True.intro⟩ prefix381 12 (by decide +kernel)

private def prefix382 : State := ⟨34303, [11, 19, 127, 1663, 7933, 16381, 34303], 1, 353925274542235547834375290902838153052160, 177045093158390478085791546952532759063705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert382 : impossible prefix382 :=
  replay [prefix381, prefix380] ⟨cert381, cert380, True.intro⟩ prefix382 12 (by decide +kernel)

private def prefix383 : State := ⟨53503, [67, 127, 1663, 7933, 16381, 53503], 1, 552017778950203205204361461184277417820160, 276140384784227786171008516357209579575705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert383 : impossible prefix383 :=
  replay [] True.intro prefix383 13 (by decide +kernel)

private def prefix384 : State := ⟨4194271, [11, 19, 31, 2143, 8191, 524287, 1689607, 4194271], 1, 20887343359538493810840096837975746099284813063127040, 10448448038383521988280105471581167184710413358576695, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert384 : impossible prefix384 :=
  replay [] True.intro prefix384 11 (by decide +kernel)

private def prefix385 : State := ⟨12069367, [19, 31, 127, 1663, 8191, 131071, 524287, 12069367], 1, 53668569195242489108723390309031824893946726543523840, 26846559388124889277982287565097839653508662788412295, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert385 : impossible prefix385 :=
  replay [] True.intro prefix385 11 (by decide +kernel)

private def prefix386 : State := ⟨4194271, [19, 31, 127, 1663, 8191, 524287, 1508671, 4194271], 1, 18650568700504293619932996633978144527665717428879360, 9329548558046993473381996524585794849171578971972335, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert386 : impossible prefix386 :=
  replay [] True.intro prefix386 8 (by decide +kernel)

private def prefix387 : State := ⟨1508671, [19, 31, 127, 1663, 8191, 131071, 524287, 1508671], 1, 4446676014455975582874214317521168042431610880, 2224355211679692006878429296672960533349318385, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert387 : impossible prefix387 :=
  replay [prefix385, prefix386] ⟨cert385, cert386, True.intro⟩ prefix387 10 (by decide +kernel)

private def prefix388 : State := ⟨1170751, [19, 31, 127, 2143, 8191, 131071, 524287, 1170751], 1, 3450686986486368359458618016816473380571054080, 1726132528847715039756797855535875759114643185, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert388 : impossible prefix388 :=
  replay [] True.intro prefix388 11 (by decide +kernel)

private def prefix389 : State := ⟨3405823, [11, 19, 31, 127, 2143, 8191, 131071, 524287, 3405823], 1, 10038362142505798863879616048920649834388520960, 5021479262283535422860724904556787041424787505, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert389 : impossible prefix389 :=
  replay [] True.intro prefix389 11 (by decide +kernel)

private def prefix390 : State := ⟨4194271, [11, 19, 31, 127, 1663, 2143, 8191, 524287, 4194271], 1, 12362242223958748899650153667581916100826234880, 6183951675379849863477190536959877169489954385, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert390 : impossible prefix390 :=
  replay [] True.intro prefix390 8 (by decide +kernel)

private def prefix391 : State := ⟨1689607, [11, 19, 31, 2143, 8191, 131071, 524287, 1689607], 1, 4979968719133736155127778274269228628778680320, 2491123734823887628691638063344301592508069545, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert391 : impossible prefix391 :=
  replay [prefix384] ⟨cert384, True.intro⟩ prefix391 10 (by decide +kernel)

private def prefix392 : State := ⟨2923051, [19, 127, 1663, 8191, 131071, 524287, 2923051], 1, 8615434778008452691818790240197263082211246080, 4309689604861189351686351520026032156757343685, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert392 : impossible prefix392 :=
  replay [] True.intro prefix392 8 (by decide +kernel)

private def prefix393 : State := ⟨2096893, [19, 31, 127, 1663, 131071, 1508671, 2096893], 1, 18646140091282374894434509673731588249095591029637120, 9327339910719334540275506841634839837374400699820205, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert393 : impossible prefix393 :=
  replay [] True.intro prefix393 10 (by decide +kernel)

private def prefix394 : State := ⟨1048447, [11, 19, 31, 127, 1663, 2143, 131071, 1048447], 1, 5894101842316029842692540847223566499840, 2948403998937441296807383817688267302735, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert394 : impossible prefix394 :=
  replay [prefix393] ⟨cert393, True.intro⟩ prefix394 12 (by decide +kernel)

private def prefix395 : State := ⟨524287, [11, 19, 31, 127, 1663, 2143, 8191, 131071, 524287], 1, 2947410712504756224596343219414934487040, 1474380571827583354408236982531619241935, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert395 : impossible prefix395 :=
  replay [prefix387, prefix388, prefix389, prefix390, prefix391, prefix392] ⟨cert387, cert388, cert389, cert390, cert391, cert392, True.intro⟩ prefix395 12 (by decide +kernel)

private def prefix396 : State := ⟨1689607, [11, 19, 2143, 253951, 262111, 524287, 1689607], 1, 2529037274262314836492401174361433605296222571069440, 1265097103492840031932864677767911063040834390103095, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert396 : impossible prefix396 :=
  replay [] True.intro prefix396 13 (by decide +kernel)

private def prefix397 : State := ⟨524287, [11, 19, 127, 1663, 2143, 253951, 262111, 524287], 1, 1496818951059840410611456133234119159767367680, 748752285882362011954770948373148941168469585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert397 : impossible prefix397 :=
  replay [prefix396] ⟨cert396, True.intro⟩ prefix397 13 (by decide +kernel)

private def prefix398 : State := ⟨507901, [11, 19, 127, 1663, 2143, 8191, 507901], 1, 5532129963252581545774089017945028034560, 2767342370410221488827189074073248407405, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert398 : impossible prefix398 :=
  replay [] True.intro prefix398 12 (by decide +kernel)

private def prefix399 : State := ⟨262111, [11, 19, 127, 1663, 2143, 253951, 262111], 1, 2854955579871826955054199472873915023360, 1428134372743100652800414559913079937455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert399 : impossible prefix399 :=
  replay [prefix397] ⟨cert397, True.intro⟩ prefix399 14 (by decide +kernel)

private def prefix400 : State := ⟨253951, [11, 19, 127, 1663, 2143, 8191, 253951], 1, 10892120848613672609625654196961280, 5448586181972907099665464478457905, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert400 : impossible prefix400 :=
  replay [prefix398, prefix399] ⟨cert398, cert399, True.intro⟩ prefix400 13 (by decide +kernel)

private def prefix401 : State := ⟨131071, [11, 19, 31, 127, 1663, 2143, 8191, 131071], 1, 5621739792832863282387434424238080, 2812163131696157551890924212371505, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert401 : impossible prefix401 :=
  replay [prefix394, prefix395] ⟨cert394, cert395, True.intro⟩ prefix401 8 (by decide +kernel)

private def prefix402 : State := ⟨3967, [11, 19, 67, 127, 1663, 3967], 1, 9689865582570809579274240, 4848830478106596652816145, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert402 : impossible prefix402 :=
  replay [prefix382, prefix383] ⟨cert382, cert383, True.intro⟩ prefix402 14 (by decide +kernel)

private def prefix403 : State := ⟨3343, [31, 67, 127, 1663, 3343], 1, 8166056075634270976081920, 4086120566753302901528705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert403 : impossible prefix403 :=
  replay [] True.intro prefix403 19 (by decide +kernel)

private def prefix404 : State := ⟨274423, [11, 13, 127, 8191, 37657, 131071, 274423], 1, 554151373891625929354673342221930569431777280, 277203094326567094813890067185642707398788335, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert404 : impossible prefix404 :=
  replay [] True.intro prefix404 13 (by decide +kernel)

private def prefix405 : State := ⟨37657, [11, 13, 127, 8191, 34303, 37657], 1, 15406230728556703843647944927477760, 7706744359501614157096249017629495, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert405 : impossible prefix405 :=
  replay [prefix404] ⟨cert404, True.intro⟩ prefix405 13 (by decide +kernel)

private def prefix406 : State := ⟨53503, [13, 127, 991, 8191, 34303, 53503], 1, 21888973628464015148190016607354880, 10949728960523006671989818923181105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert406 : impossible prefix406 :=
  replay [] True.intro prefix406 15 (by decide +kernel)

private def prefix407 : State := ⟨13697023, [13, 67, 127, 16381, 2029567, 4194271, 13697023], 1, 2985778906177896357901686431710023971222573024154746880, 1493572195806610155927318418816511372127113094084908045, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert407 : impossible prefix407 :=
  replay [] True.intro prefix407 12 (by decide +kernel)

private def prefix408 : State := ⟨33548287, [11, 13, 19, 67, 127, 2029567, 4194271, 33548287], 1, 7313104704261381614651244832213203150806963024623042560, 3658224760237341647755459668487270836216321646084590605, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert408 : impossible prefix408 :=
  replay [] True.intro prefix408 12 (by decide +kernel)

private def prefix409 : State := ⟨33554167, [11, 13, 19, 67, 127, 16381, 2029567, 33554167], 1, 7314386470283571984660413387091872775752556222779228160, 3658865936390097094520559838962463955689663220015890805, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert409 : impossible prefix409 :=
  replay [] True.intro prefix409 8 (by decide +kernel)

private def prefix410 : State := ⟨4194271, [11, 13, 19, 67, 127, 16381, 2029567, 4194271], 1, 217987418739858845096693006576466827481836421120, 109043563393783463452409944760734604309791484915, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert410 : impossible prefix410 :=
  replay [prefix407, prefix408, prefix409] ⟨cert407, cert408, cert409, True.intro⟩ prefix410 11 (by decide +kernel)

private def prefix411 : State := ⟨1649023, [11, 19, 67, 127, 16381, 131071, 1649023], 1, 42227775815716127051622562352508205793280, 21123548092992224921646930327747644584685, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert411 : impossible prefix411 :=
  replay [] True.intro prefix411 12 (by decide +kernel)

private def prefix412 : State := ⟨2029567, [11, 13, 19, 67, 127, 16381, 131071, 2029567], 1, 51972647157804464063535461356933176360960, 25998215993621648065279984235814663456365, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert412 : impossible prefix412 :=
  replay [prefix410] ⟨cert410, True.intro⟩ prefix412 11 (by decide +kernel)

private def prefix413 : State := ⟨131071, [11, 13, 19, 67, 127, 991, 16381, 131071], 1, 25607738768942190684685342573854720, 12809735275367429636607209437192595, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert413 : impossible prefix413 :=
  replay [prefix411, prefix412] ⟨cert411, cert412, True.intro⟩ prefix413 10 (by decide +kernel)

private def prefix414 : State := ⟨16381, [11, 13, 19, 67, 127, 991, 16381], 1, 195371542121446156957133045760, 97731269887064488991517646445, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert414 : impossible prefix414 :=
  replay [prefix413] ⟨cert413, True.intro⟩ prefix414 13 (by decide +kernel)

private def prefix415 : State := ⟨34303, [11, 13, 19, 127, 991, 8191, 34303], 1, 409109106393241909916828958720, 204656354980524581275626019535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert415 : impossible prefix415 :=
  replay [prefix405, prefix406] ⟨cert405, cert406, True.intro⟩ prefix415 14 (by decide +kernel)

private def prefix416 : State := ⟨8191, [11, 13, 19, 67, 127, 991, 8191], 1, 11925988409317919482183680, 5966135760152889871895345, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert416 : impossible prefix416 :=
  replay [prefix414, prefix415] ⟨cert414, cert415, True.intro⟩ prefix416 12 (by decide +kernel)

private def prefix417 : State := ⟨3017341, [19, 8191, 26407, 126943, 131071, 524287, 3017341], 1, 354162949955939610432781520407060824830788556355308882973771694080, 177162514020907512826411460245798984708758119746089882736543995065, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert417 : impossible prefix417 :=
  replay [] True.intro prefix417 11 (by decide +kernel)

private def prefix418 : State := ⟨16777183, [11, 19, 2143, 126943, 1048447, 4194271, 13520383, 16777183], 1, 77606007070506796653482585561046287913353822526939658231814843955620330204037120, 38820748357024543969584589763562195863290616563505310432133660844762098299160595, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert418 : impossible prefix418 :=
  replay [] True.intro prefix418 10 (by decide +kernel)

private def prefix419 : State := ⟨4194271, [11, 19, 2143, 26407, 126943, 524287, 1048447, 4194271], 1, 342126917894667121876731970734545532108244580250055974057431531520, 171141710044112792183069489185909927072778207379473866620677266355, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert419 : impossible prefix419 :=
  replay [prefix418] ⟨cert418, True.intro⟩ prefix419 13 (by decide +kernel)

private def prefix420 : State := ⟨13520383, [11, 19, 2143, 8191, 126943, 1048573, 4194271, 13520383], 1, 4626243210828457673477999478815728576509864016082560736906768621072547840, 2314179546540176679132737935607263334805213906440415149349372977823192935, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert420 : impossible prefix420 :=
  replay [] True.intro prefix420 12 (by decide +kernel)

private def prefix421 : State := ⟨1508671, [19, 8191, 26407, 126943, 131071, 524287, 1508671], 1, 117375806241367273061118534261963285842568908779750151946240, 58714780338353375646442168865169360940231190225463374121965, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert421 : impossible prefix421 :=
  replay [prefix417] ⟨cert417, True.intro⟩ prefix421 12 (by decide +kernel)

private def prefix422 : State := ⟨126943, [11, 19, 2143, 8191, 26407, 126943], 1, 1132149852509749893266707743860060816670720, 566339947220965879327522985449706495805395, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert422 : impossible prefix422 :=
  replay [prefix421, prefix420, prefix419] ⟨cert421, cert420, cert419, True.intro⟩ prefix422 13 (by decide +kernel)

private def prefix423 : State := ⟨8191, [11, 19, 2143, 3301, 3967, 8191], 1, 337719567327621196636342305423360, 168946567623177258867591248004395, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert423 : impossible prefix423 :=
  replay [prefix422] ⟨cert422, True.intro⟩ prefix423 17 (by decide +kernel)

private def prefix424 : State := ⟨3301, [11, 19, 31, 2143, 3301], 1, 10389499274457537639874560, 5199364283577127553925035, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert424 : impossible prefix424 :=
  replay [prefix423] ⟨cert423, True.intro⟩ prefix424 14 (by decide +kernel)

private def prefix425 : State := ⟨3301, [11, 19, 31, 67, 3301], 1, 4845848542191015690240, 2426208251785873800245, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert425 : impossible prefix425 :=
  replay [] True.intro prefix425 20 (by decide +kernel)

private def prefix426 : State := ⟨1663, [11, 19, 31, 67, 127, 1663], 1, 2442002414962401607680, 1222291524604637421935, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert426 : impossible prefix426 :=
  replay [prefix402, prefix403, prefix400, prefix401] ⟨cert402, cert403, cert400, cert401, True.intro⟩ prefix426 13 (by decide +kernel)

private def prefix427 : State := ⟨991, [11, 13, 19, 67, 127, 991], 1, 1455809131996816343040, 728376969863617369295, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert427 : impossible prefix427 :=
  replay [prefix416] ⟨cert416, True.intro⟩ prefix427 14 (by decide +kernel)

private def prefix428 : State := ⟨2143, [11, 13, 19, 31, 127, 2143], 1, 3146426188509248225280, 1575087635133937459535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert428 : impossible prefix428 :=
  replay [prefix424] ⟨cert424, True.intro⟩ prefix428 13 (by decide +kernel)

private def prefix429 : State := ⟨131071, [571, 3967, 4831, 16381, 34303, 131071], 1, 11532741522582398319943101589046769180443934720, 5769088166351049673437836056236633970047584585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert429 : impossible prefix429 :=
  replay [] True.intro prefix429 15 (by decide +kernel)

private def prefix430 : State := ⟨4831, [67, 571, 3967, 4831], 1, 19112654245022011219519733760, 9562933234813359174349971395, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert430 : impossible prefix430 :=
  replay [prefix429] ⟨cert429, True.intro⟩ prefix430 18 (by decide +kernel)

private def prefix431 : State := ⟨1048447, [67, 73063, 131071, 154591, 253951, 524287, 1048447], 1, 340247719766414444817191563050733691856464878842740171886013804707840, 170201795121025374434424400050138818334736807258386822057343822966745, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert431 : impossible prefix431 :=
  replay [] True.intro prefix431 15 (by decide +kernel)

private def prefix432 : State := ⟨154591, [31, 67, 8191, 73063, 131071, 154591], 1, 2437399808742671664216487517403113106814170908590080, 1219266491170281659761497318071184392224085789580455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert432 : impossible prefix432 :=
  replay [prefix431] ⟨cert431, True.intro⟩ prefix432 13 (by decide +kernel)

private def prefix433 : State := ⟨63487, [67, 4831, 8191, 9133, 63487], 1, 104524483963987406171471604300175261040640, 52287168468042276501860935978933668000095, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert433 : impossible prefix433 :=
  replay [] True.intro prefix433 15 (by decide +kernel)

private def prefix434 : State := ⟨66463, [4831, 8191, 9133, 66463], 1, 109424069149799315835759335751745976401920, 54738168095696659523102105753427762790655, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert434 : impossible prefix434 :=
  replay [] True.intro prefix434 14 (by decide +kernel)

private def prefix435 : State := ⟨9133, [31, 67, 4831, 8191, 9133], 1, 1646365989856152440956899009264353280, 823588584561284617352543607020865185, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert435 : impossible prefix435 :=
  replay [prefix433, prefix434, prefix432] ⟨cert433, cert434, cert432, True.intro⟩ prefix435 14 (by decide +kernel)

private def prefix436 : State := ⟨8191, [31, 67, 4567, 4831, 8191], 1, 180245893349699194324162361425920, 90177223755752175336969627397445, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert436 : impossible prefix436 :=
  replay [prefix435] ⟨cert435, True.intro⟩ prefix436 14 (by decide +kernel)

private def prefix437 : State := ⟨2143, [31, 151, 571, 2143], 1, 2137209988544906857021440, 1069335677077820643295805, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert437 : impossible prefix437 :=
  replay [] True.intro prefix437 14 (by decide +kernel)

private def prefix438 : State := ⟨3967, [67, 151, 571, 3967], 1, 3955433411635350004039680, 1979493528216385670534045, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert438 : impossible prefix438 :=
  replay [prefix430] ⟨cert430, True.intro⟩ prefix438 18 (by decide +kernel)

private def prefix439 : State := ⟨991, [11, 13, 67, 151, 991], 1, 1728773344246219407360, 866023011412647423335, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert439 : impossible prefix439 :=
  replay [] True.intro prefix439 18 (by decide +kernel)

private def prefix440 : State := ⟨151, [11, 13, 31, 67, 151], 1, 1742715064764334080, 873888003443640185, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert440 : impossible prefix440 :=
  replay [prefix439, prefix437, prefix438, prefix436] ⟨cert439, cert437, cert438, cert436, True.intro⟩ prefix440 19 (by decide +kernel)

private def prefix441 : State := ⟨155383, [61, 271, 8191, 9133, 131071, 155383], 1, 133710657802781879183056216008190083373829833359360, 66886084487881444392569581659979055728925126077265, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert441 : impossible prefix441 :=
  replay [] True.intro prefix441 11 (by decide +kernel)

private def prefix442 : State := ⟨131071, [61, 271, 8191, 9133, 19423, 131071], 1, 860517542364605616942904134326507770258391040, 430459474253177274171367406086760171504766455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert442 : impossible prefix442 :=
  replay [prefix441] ⟨cert441, True.intro⟩ prefix442 13 (by decide +kernel)

private def prefix443 : State := ⟨8191, [61, 271, 607, 4567, 8191], 1, 37004123800269371020192272875520, 18513813743415409626040919680595, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert443 : impossible prefix443 :=
  replay [prefix442] ⟨cert442, True.intro⟩ prefix443 14 (by decide +kernel)

private def prefix444 : State := ⟨262111, [11, 13, 487, 19423, 34687, 131071, 262111], 1, 159978854834318810286883329807267570519197614080, 80026282395072807567264155425226540939994874745, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert444 : impossible prefix444 :=
  replay [] True.intro prefix444 14 (by decide +kernel)

private def prefix445 : State := ⟨131071, [11, 13, 487, 8191, 19423, 34687, 131071], 1, 610345405148634210897949463615811448995840, 305314475146303694111518232448186230032295, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert445 : impossible prefix445 :=
  replay [prefix444] ⟨cert444, True.intro⟩ prefix445 13 (by decide +kernel)

private def prefix446 : State := ⟨34687, [11, 13, 487, 8191, 19423, 34687], 1, 4656565896214555442031474789549342720, 2329382358769702635300853983323437145, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert446 : impossible prefix446 :=
  replay [prefix445] ⟨cert445, True.intro⟩ prefix446 11 (by decide +kernel)

private def prefix447 : State := ⟨50647, [11, 271, 8191, 19423, 50647], 1, 6799058738222866813538115058264965120, 3401165518050253102605654905105143745, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert447 : impossible prefix447 :=
  replay [] True.intro prefix447 12 (by decide +kernel)

private def prefix448 : State := ⟨19423, [11, 13, 271, 487, 8191, 19423], 1, 134241406140871639818711796285440, 67154333288255041811077751991335, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert448 : impossible prefix448 :=
  replay [prefix446, prefix447] ⟨cert446, cert447, True.intro⟩ prefix448 16 (by decide +kernel)

private def prefix449 : State := ⟨15583, [11, 13, 271, 607, 8191, 15583], 1, 107702742653384659953398096855040, 53877669548003826213356567434535, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert449 : impossible prefix449 :=
  replay [] True.intro prefix449 13 (by decide +kernel)

private def prefix450 : State := ⟨16381, [11, 13, 271, 487, 607, 16381], 1, 113217808659378047956658600017920, 56636726231524781954758001100245, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert450 : impossible prefix450 :=
  replay [] True.intro prefix450 11 (by decide +kernel)

private def prefix451 : State := ⟨8191, [11, 13, 271, 487, 607, 8191], 1, 6911110283199734339925442560, 3457464515690420728573225145, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert451 : impossible prefix451 :=
  replay [prefix448, prefix449, prefix450] ⟨cert448, cert449, cert450, True.intro⟩ prefix451 12 (by decide +kernel)

private def prefix452 : State := ⟨16381, [61, 541, 607, 9151, 16381], 1, 1150827472518525243925086092195266560, 575751397995633787064441156519451785, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert452 : impossible prefix452 :=
  replay [] True.intro prefix452 17 (by decide +kernel)

private def prefix453 : State := ⟨33554167, [11, 13, 61, 4327, 155383, 524287, 1048447, 33554167], 1, 1016691778702822650008986643865111046843708329330729277221906074786856960, 508578358649413563279085664713575205342340374747466750437704627457462715, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert453 : impossible prefix453 :=
  replay [] True.intro prefix453 11 (by decide +kernel)

private def prefix454 : State := ⟨7995391, [11, 13, 4327, 131071, 155383, 524287, 1048447, 7995391], 1, 57759843413665688261463711707114639646790276673523526443907153920, 28893132785794655400772827024589102571609598216726193143924410045, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert454 : impossible prefix454 :=
  replay [] True.intro prefix454 16 (by decide +kernel)

private def prefix455 : State := ⟨4194271, [11, 13, 61, 4327, 155383, 524287, 1048447, 4194271], 1, 30300014552672641145773205995306188096921620268776423758202142720, 15156935907525690126030715192946831472297922781020513799007575645, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert455 : impossible prefix455 :=
  replay [prefix453] ⟨cert453, True.intro⟩ prefix455 11 (by decide +kernel)

private def prefix456 : State := ⟨4194271, [11, 13, 61, 4327, 8191, 155383, 1048573, 4194271], 1, 30303655936731399188884898157392823370869600639909628103475855360, 15158757433958927320620312826508004617688686012991618284726620055, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert456 : impossible prefix456 :=
  replay [] True.intro prefix456 11 (by decide +kernel)

private def prefix457 : State := ⟨5766463, [13, 61, 4327, 131071, 155383, 1048573, 5766463], 1, 41662758406595445191044826222112454754121382872740688661126840320, 20840907482825763503132289487847549152577635878209511533470183415, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert457 : impossible prefix457 :=
  replay [] True.intro prefix457 15 (by decide +kernel)

private def prefix458 : State := ⟨1048573, [11, 13, 61, 4327, 8191, 131071, 155383, 1048573], 1, 7225009712467717684710218640420273976239404750075729018880, 3614157843868201964207919046363004349906976924712689829705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert458 : impossible prefix458 :=
  replay [prefix456, prefix457] ⟨cert456, cert457, True.intro⟩ prefix458 14 (by decide +kernel)

private def prefix459 : State := ⟨1048447, [11, 13, 61, 4327, 131071, 155383, 524287, 1048447], 1, 7224141532230775959635714134730934974394035548666472693760, 3613723554707287661200412465705442369436291260393168156995, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert459 : impossible prefix459 :=
  replay [prefix454, prefix455] ⟨cert454, cert455, True.intro⟩ prefix459 11 (by decide +kernel)

private def prefix460 : State := ⟨524287, [11, 13, 61, 4327, 8191, 131071, 155383, 524287], 1, 6890319340807341861146870550309538455311122295685120, 3446739372335738154814132202872860878457653329537085, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert460 : impossible prefix460 :=
  replay [prefix458, prefix459] ⟨cert458, cert459, True.intro⟩ prefix460 12 (by decide +kernel)

private def prefix461 : State := ⟨190387, [13, 61, 8191, 19423, 131071, 190387], 1, 16102848508845299704954250036136763983585607680, 8055140952455495741696489098508644581944456495, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert461 : impossible prefix461 :=
  replay [] True.intro prefix461 13 (by decide +kernel)

private def prefix462 : State := ⟨131071, [11, 13, 61, 4327, 8191, 19423, 131071], 1, 84579114801590960065520148518482068111360, 42309301330739471401390268760517496372885, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert462 : impossible prefix462 :=
  replay [prefix461, prefix460] ⟨cert461, cert460, True.intro⟩ prefix462 14 (by decide +kernel)

private def prefix463 : State := ⟨33548287, [11, 13, 61, 607, 4327, 131071, 33548287], 1, 2393104979108434806591144269105841496268199690240, 1197099649253095698907879298488455921055436383265, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert463 : impossible prefix463 :=
  replay [] True.intro prefix463 9 (by decide +kernel)

private def prefix464 : State := ⟨31981567, [11, 13, 607, 4327, 16381, 131071, 31981567], 1, 2281345910124981255095983694912204432313302384640, 1141194560493189415365206831947084265905473784865, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert464 : impossible prefix464 :=
  replay [] True.intro prefix464 12 (by decide +kernel)

private def prefix465 : State := ⟨35446783, [11, 13, 61, 607, 16381, 131071, 35446783], 1, 2528530674464854992520574141364013467884134072320, 1264843462691570371906647110885647456119508708385, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert465 : impossible prefix465 :=
  replay [] True.intro prefix465 11 (by decide +kernel)

private def prefix466 : State := ⟨31975711, [11, 13, 607, 4327, 131071, 31975711], 1, 2280928183212726925032184381491505176130627829760, 1140985601521721628398533852752291148812082380545, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert466 : impossible prefix466 :=
  replay [] True.intro prefix466 10 (by decide +kernel)

private def prefix467 : State := ⟨131071, [11, 13, 61, 607, 4327, 16381, 131071], 1, 71333147584414286850975652441812872724480, 35682884471958156877216392553469449008095, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert467 : impossible prefix467 :=
  replay [prefix463, prefix464, prefix465, prefix466] ⟨cert463, cert464, cert465, cert466, True.intro⟩ prefix467 11 (by decide +kernel)

private def prefix468 : State := ⟨19423, [11, 13, 61, 4327, 8191, 19423], 1, 645287435925223999523316562793594880, 322796814938006663574629542465667435, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert468 : impossible prefix468 :=
  replay [prefix462] ⟨cert462, True.intro⟩ prefix468 15 (by decide +kernel)

private def prefix469 : State := ⟨4327, [11, 13, 61, 607, 4327], 1, 4055315020372519576519311360, 2028971770998046816161014795, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert469 : impossible prefix469 :=
  replay [prefix468, prefix467] ⟨cert468, cert467, True.intro⟩ prefix469 13 (by decide +kernel)

private def prefix470 : State := ⟨607, [11, 13, 61, 541, 607], 1, 936995152581450918789120, 468909584238051032161085, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert470 : impossible prefix470 :=
  replay [prefix469, prefix452] ⟨cert469, cert452, True.intro⟩ prefix470 17 (by decide +kernel)

private def prefix471 : State := ⟨487, [11, 13, 19, 271, 487], 1, 1387568078934465576960, 695395882065766466585, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert471 : impossible prefix471 :=
  replay [prefix451] ⟨cert451, True.intro⟩ prefix471 16 (by decide +kernel)

private def prefix472 : State := ⟨16381, [11, 17, 61, 1663, 4831, 16381], 1, 1714534683883194662595339107696640, 857664496821784342166227880493365, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert472 : impossible prefix472 :=
  replay [] True.intro prefix472 13 (by decide +kernel)

private def prefix473 : State := ⟨113143, [11, 4831, 8191, 15607, 113143], 1, 3066598205681286495099601608278055510343680, 1534018878367729909389937655276100239277815, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert473 : impossible prefix473 :=
  replay [] True.intro prefix473 18 (by decide +kernel)

private def prefix474 : State := ⟨16381, [11, 1951, 4831, 14143, 16381], 1, 28447559474989965841781866474902650880, 14230625650722800722130084631905145515, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert474 : impossible prefix474 :=
  replay [] True.intro prefix474 12 (by decide +kernel)

private def prefix475 : State := ⟨14143, [11, 1951, 4831, 8191, 14143], 1, 1736513214197898049187026399395840, 868727528888517228626462647695815, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert475 : impossible prefix475 :=
  replay [prefix474, prefix473] ⟨cert474, cert473, True.intro⟩ prefix475 20 (by decide +kernel)

private def prefix476 : State := ⟨8191, [11, 13, 17, 1951, 4831, 8191], 1, 122773841501548221803381391360, 61424558360214751370039075705, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert476 : impossible prefix476 :=
  replay [prefix475] ⟨cert475, True.intro⟩ prefix476 15 (by decide +kernel)

private def prefix477 : State := ⟨1951, [11, 13, 17, 151, 1951], 1, 3101622764677040701440, 1552272913101956150105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert477 : impossible prefix477 :=
  replay [prefix476] ⟨cert476, True.intro⟩ prefix477 15 (by decide +kernel)

private def prefix478 : State := ⟨1663, [11, 17, 61, 151, 1663], 1, 2644006291200100270080, 1323131652736316287865, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert478 : impossible prefix478 :=
  replay [prefix472] ⟨cert472, True.intro⟩ prefix478 18 (by decide +kernel)

private def prefix479 : State := ⟨271, [11, 13, 19, 61, 271], 1, 2843377210931281920, 1427917622311635455, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert479 : impossible prefix479 :=
  replay [prefix471, prefix470, prefix443] ⟨cert471, cert470, cert443, True.intro⟩ prefix479 14 (by decide +kernel)

private def prefix480 : State := ⟨103, [11, 17, 19, 31, 103], 1, 17535058701189120, 8896952095946915, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert480 : impossible prefix480 :=
  replay [prefix373, prefix372, prefix371, prefix370] ⟨cert373, cert372, cert371, cert370, True.intro⟩ prefix480 20 (by decide +kernel)

private def prefix481 : State := ⟨127, [11, 13, 17, 19, 31, 127], 1, 21581610709155840, 10970028312478235, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert481 : impossible prefix481 :=
  replay [] True.intro prefix481 21 (by decide +kernel)

private def prefix482 : State := ⟨61, [11, 13, 17, 19, 61], 1, 10453592687247360, 5269068717017105, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert482 : impossible prefix482 :=
  replay [prefix479, prefix477, prefix478] ⟨cert479, cert477, cert478, True.intro⟩ prefix482 16 (by decide +kernel)

private def prefix483 : State := ⟨8191, [19, 43, 67, 103, 127, 8191], 1, 1719169700133530731806720, 860128748469032558921405, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert483 : impossible prefix483 :=
  replay [] True.intro prefix483 14 (by decide +kernel)

private def prefix484 : State := ⟨151, [43, 67, 103, 151], 1, 249208254261299773440, 124853224750060721915, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert484 : impossible prefix484 :=
  replay [] True.intro prefix484 16 (by decide +kernel)

private def prefix485 : State := ⟨18541, [541, 571, 8191, 18541], 1, 24291813165783609792015190437396480, 12151877499964519076505214103670035, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert485 : impossible prefix485 :=
  replay [] True.intro prefix485 18 (by decide +kernel)

private def prefix486 : State := ⟨262111, [11, 73, 541, 131071, 210943, 262111], 1, 13486358617230741688706979424672532932853760, 6746283736314936300305421032935570179709595, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert486 : impossible prefix486 :=
  replay [] True.intro prefix486 13 (by decide +kernel)

private def prefix487 : State := ⟨131071, [11, 73, 103, 541, 8191, 131071], 1, 243916187150179115982619850833920, 122015284624019356466798518131515, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert487 : impossible prefix487 :=
  replay [prefix486] ⟨cert486, True.intro⟩ prefix487 14 (by decide +kernel)

private def prefix488 : State := ⟨103, [11, 17, 73, 103], 1, 1540893283366993920, 775182826166213465, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert488 : impossible prefix488 :=
  replay [prefix487] ⟨cert487, True.intro⟩ prefix488 15 (by decide +kernel)

private def prefix489 : State := ⟨43, [13, 17, 37, 43], 1, 8809680934010880, 4433150887770605, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert489 : impossible prefix489 :=
  replay [] True.intro prefix489 16 (by decide +kernel)

private def prefix490 : State := ⟨73, [11, 13, 17, 73], 1, 14816281570836480, 7526046855982655, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert490 : impossible prefix490 :=
  replay [prefix488, prefix485] ⟨cert488, cert485, True.intro⟩ prefix490 19 (by decide +kernel)

private def prefix491 : State := ⟨31, [11, 13, 17, 19, 31], 1, 168606333665280, 86378175688805, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert491 : impossible prefix491 :=
  replay [prefix480, prefix481, prefix482, prefix440, prefix425, prefix426, prefix427, prefix428, prefix304, prefix305] ⟨cert480, cert481, cert482, cert440, cert425, cert426, cert427, cert428, cert304, cert305, True.intro⟩ prefix491 20 (by decide +kernel)

private def prefix492 : State := ⟨43, [13, 17, 19, 43], 1, 231833708789760, 119814888858665, false⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
private theorem cert492 : impossible prefix492 :=
  replay [prefix484, prefix483] ⟨cert484, cert483, True.intro⟩ prefix492 19 (by decide +kernel)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
theorem checkedInitial : impossible initial :=
  replay [prefix491, prefix492, prefix489, prefix490, prefix302, prefix299, prefix33] ⟨cert491, cert492, cert489, cert490, cert302, cert299, cert33, True.intro⟩ initial 19 (by decide +kernel)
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

end OMA.FermatGapH4

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2.H4 := by
  intro P hP hbase hdvd hq h11 h13 h17 hlt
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
      OMA.FermatGapH4.factorization_prod_primes
        (fun p hp => (hP p (Finset.mem_of_mem_erase hp)).1) 3] at h3
    simp [h3not] at h3; exact h3
  have hvalGt3 : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P.erase 547 then 1 else 0 := by
    intro r hr; have hrr := hle r
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (mul_ne_zero (by positivity) (by decide)) hpe_ne,
      Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      OMA.FermatGapH4.factorization_prod_primes
        (fun p hp => (hP p (Finset.mem_of_mem_erase hp)).1) r] at hrr
    simpa [show r ≠ 2 by omega, show r ≠ 3 by omega] using hrr
  have hcore : OMA.FermatGapH4.core ⊆ P := by
    intro p hp
    simp only [OMA.FermatGapH4.core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | exact hbase (by decide)
  let C : OMA.FermatGapH4.Conditions P q0 :=
    ⟨hP, hcore, hval3, hvalGt3, hq0P, hq0Lt, hq0Mod3, hq0Mod2, hlt, hge⟩
  exact OMA.FermatGapH4.checkedInitial C OMA.FermatGapH4.core (OMA.FermatGapH4.start C)
