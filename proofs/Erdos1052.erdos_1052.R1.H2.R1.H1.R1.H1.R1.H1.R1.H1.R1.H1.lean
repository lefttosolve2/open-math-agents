import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @alanaut24
/-!
Complete odd-exponent case for the sole repeated odd prime power3^5.
Cancel the forced chain31,61 and the seed's factor3, leaving the virtual3^4
ledger and residual ratio243/128. A proof-guided forest certificate excludes
every exponent at least128. Its51,041 states use checked source windows,
distinct-source capacity, mixed charged-root weights and a finite Mersenne tail.

Credit: @aroth01 PR38177 identified the complete odd-case finite search and
split it into four targets because of certificate size. The path and tail
bounds derive from @adammcarter; the spent-ledger checker adapts @gregplumbly
PR41247 and @aroth01. The current exact integer/rational search was separately
replayed. Lossless bounded syntax decoding merely supplies untrusted guidance;
every decoded proper divisor, interval, and rational gap is checked in Lean.
Terminal source guards use checked short membership and force candidate normalization.
The unused low-bound instruction rejects, and no emitted node uses that instruction.
The primitive W and terminal checkers use untrusted residue-bucket products, accepting
a gcd only after checking it is a strict proper divisor. Primitive Boolean
loops follow @kleinebossie's accepted Wall6 proof (commit7f2f7139).
The packed chunks and all state boundaries were independently reconstructed.
-/

namespace Erdos1052Sole3FiveOddCertificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def upOk (X : List ℕ) : Bool := decide (2 * 243 * X.prod ≤ 256 * succProd X)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 5 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 5 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 5 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 5 == 0 then 3 else 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 256 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 256 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 256 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 256 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

end Erdos1052Sole3FiveOddCertificate

namespace G0
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem other_factor_below_of_ne {N L c q r : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hrc : r ≠ c)
    (hr : r.Prime) (hr2 : r ≠ 2) (hodd : 2 ∣ q + 1)
    (hcd : c ∣ q + 1) (hrd : r ∣ q + 1)
    (hroom : L < 2 * c * N) (hqL : q < L) : r < N := by
  by_contra hrN
  have hcr : Nat.Coprime c r := (Nat.coprime_primes hc hr).mpr (Ne.symm hrc)
  have h2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  have h2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have hprod : 2 * (c * r) ∣ q + 1 :=
    (h2c.mul_right h2r).mul_dvd_of_dvd_of_dvd hodd
      (hcr.mul_dvd_of_dvd_of_dvd hcd hrd)
  have hle := Nat.le_of_dvd (show 0 < q + 1 by omega) hprod
  have hlarge : 2 * c * N ≤ q + 1 := calc
    2 * c * N ≤ 2 * c * r := Nat.mul_le_mul_left _ (by omega : N ≤ r)
    _ = 2 * (c * r) := by ring
    _ ≤ q + 1 := hle
  omega

end G0

namespace G1
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd subProds mem_subProds dvd_of_primes mem_opens prod_mul_dvd)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def rejected (X Y F : List ℕ) (N L p : ℕ) : Bool :=
  decide (p < N) || decide (L ≤ p) || decide (p ∈ X) || decide (p ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < p) && p % f == 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rejected_false {P : Finset ℕ} {X Y F : List ℕ} {N L p : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (h : St P X Y N) (hp : p ∈ P)
    (hpX : p ∉ X) (hpL : p < L) : rejected X Y F N L p ≠ true := by
  intro hc
  have hpN : N ≤ p := by
    by_contra hh
    exact hpX (h.2.2.2 p hp (by omega))
  simp only [rejected, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (((hlo | hhi) | hx) | hy) | hf
  · omega
  · omega
  · exact hpX hx
  · exact h.2.2.1 p hy hp
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨f, _, ⟨hf1, hfp⟩, hfd⟩ := hf
    rcases (Nat.dvd_prime (hP p hp)).mp (Nat.dvd_of_mod_eq_zero hfd) with hh | hh <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem factorization {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ X) :
    ∃ i j d, 0 < i ∧ j < 5 ∧ d ∈ subProds (opens X) ∧
      p + 1 = 2 ^ i * (3 ^ j * d) ∧ ¬ 3 ^ 5 ∣ 3 ^ j * succProd X ∧
      ¬ 2 ∣ d ∧ ¬ 3 ∣ d := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := by
    intro c hc hcd
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    refine mem_opens (hknown c hc hc2 hcz hcp) fun x hx hcx => ?_
    have hpx := C.s3 c hc hc2 hcz p hp x (h.1 x hx) hcp hcx
    exact hpX (hpx.symm ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 0 < i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := by
    intro hh
    have hmul := prod_mul_dvd h.1 h.2.1 (T := {p})
      (Finset.singleton_subset_iff.mpr hp)
      (by intro q hq; have hqp := Finset.mem_singleton.mp hq; subst q; exact hpX)
    rw [Finset.prod_singleton] at hmul
    exact C.led (hh.trans ((Nat.mul_dvd_mul_right hjdvd _).trans hmul))
  refine ⟨i, j, d, hi1, hjL, hmem, ?_, hled, ?_, hd⟩
  · rw [hiu, hjd]
  · intro h2
    exact hu (by rw [hjd]; exact h2.mul_left _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def threeWindowOk (X Y F : List ℕ) (N L : ℕ) : Bool :=
  (List.range 5).all (fun j => (List.range (Nat.log2 L + 1)).all (fun i =>
    decide (i = 0) || decide (j = 0) ||
      ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
      rejected X Y F N L (2 ^ i * 3 ^ j - 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem exponent_in_window {i w p L : ℕ} (hpL : p < L)
    (hval : p + 1 = 2 ^ i * w) : i < Nat.log2 L + 1 := by
  have hw : 0 < w := by
    by_contra hh
    have : w = 0 := by omega
    simp only [this, mul_zero] at hval
    omega
  have hpow : 2 ^ i ≤ L := by
    have hle : 2 ^ i ≤ 2 ^ i * w := by
      simpa using Nat.mul_le_mul_left (2 ^ i) (show 1 ≤ w by omega)
    omega
  have := (Nat.le_log2 (by omega : L ≠ 0)).mpr hpow
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : 3 ∣ p + 1)
    (hpure : ∀ r, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 3)
    (hcheck : threeWindowOk X Y F N L = true) : L ≤ p := by
  by_contra hpL
  have hpL' : p < L := by omega
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ X :=
    fun r hr hr2 hr3 hrp => (hr3 (hpure r hr hr2 hrp)).elim
  obtain ⟨i, j, d, hi, hj, hdmem, hval, hled, hd2, hd3⟩ := factorization C h hp hpX hknown
  have hd1 : d = 1 := by
    by_contra hh
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hh
    have hrp : r ∣ p + 1 := hrd.trans ⟨2 ^ i * 3 ^ j, by rw [hval]; ring⟩
    have hr2 : r ≠ 2 := fun he => hd2 (he ▸ hrd)
    exact hd3 ((hpure r hr hr2 hrp) ▸ hrd)
  subst d
  simp only [mul_one] at hval
  have hj0 : j ≠ 0 := by
    intro he
    rw [he, pow_zero, mul_one] at hval
    have h3pow : 3 ∣ 2 ^ i := hval ▸ hp3
    exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3pow)
  have hiRange := exponent_in_window hpL' hval
  simp only [threeWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * 3 ^ j - 1 = p := by omega
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ((h0 | h1) | hbudget) | hrejected
  · omega
  · exact hj0 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

end G1

namespace G2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem composite_of_factor {q f : ℕ}
    (hf : 1 < f) (hfq : f < q) (hd : f ∣ q) : ¬ q.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem exponent_alternatives (k : ℕ) (hp : (2 ^ k - 1).Prime) :
    k ∈ ([2,3,5,7,13,17,19,31,61] : List ℕ) ∨ 89 ≤ k := by
  by_cases h89 : 89 ≤ k
  · exact Or.inr h89
  have hk : k ≤ 88 := by omega
  interval_cases k
  · norm_num at hp
  · norm_num at hp
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 47) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 233) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 223) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 13367) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 431) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 2351) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 127) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 6361) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 179951) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 193707721) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 228479) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 439) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 127) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 2687) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 167) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def supportedPrimes : List ℕ :=
  [7,31,127,8191,131071,524287,2147483647,2305843009213693951]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mersenne_alternatives {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hpow : ∃ k, q + 1 = 2 ^ k) :
    q ∈ supportedPrimes ∨ 618970019642690137449562111 ≤ q := by
  obtain ⟨k, hk⟩ := hpow
  have he : q = 2 ^ k - 1 := by omega
  obtain hsmall | hlarge := exponent_alternatives k (he ▸ hq)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hsmall
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at hk
      omega
    · have hqv : q = 7 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 31 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 127 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 8191 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 131071 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 524287 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 2147483647 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 2305843009213693951 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
  · have hle : (2 : ℕ) ^ 89 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlarge
    right
    norm_num at hle
    omega

end G2

namespace G3
open scoped BigOperators
open G2 (supportedPrimes mersenne_alternatives)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def cutoff : ℕ := 618970019642690137449562111
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def weight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def survivors (X Y : List ℕ) (N : ℕ) : Finset ℕ :=
  supportedPrimes.toFinset.filter (fun q => N ≤ q ∧ q ∉ X ∧ q ∉ Y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem supported_ge (q : ℕ) (hq : q ∈ supportedPrimes) : 7 ≤ q := by
  simp only [supportedPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem survivor_ge {X Y : List ℕ} {N q : ℕ} (hq : q ∈ survivors X Y N) : 7 ≤ q :=
  supported_ge q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_le_weight {q : ℕ} (hq : 2 ≤ q) : (1 : ℚ) ≤ weight q := by
  have hqQ : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem supported_product_bound (β : ℕ → ℚ) (R : Finset ℕ)
    (X Y : List ℕ) (N : ℕ) (hN : 5 ≤ N)
    (hprime : ∀ q ∈ R, q.Prime)
    (hpow : ∀ q ∈ R, ∃ k, q + 1 = 2 ^ k)
    (hRN : ∀ q ∈ R, N ≤ q)
    (hRX : ∀ q ∈ R, q ∉ X) (hRY : ∀ q ∈ R, q ∉ Y)
    (hβ : ∀ q ∈ R, 0 ≤ β q ∧ β q ≤ weight q) :
    ∏ q ∈ R, β q ≤ (∏ q ∈ survivors X Y N, weight q) *
      (((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3)) := by
  classical
  have hsmall : ∏ q ∈ R.filter (fun q => q < cutoff), β q ≤
      ∏ q ∈ survivors X Y N, weight q := by
    have hsub : R.filter (fun q => q < cutoff) ⊆ survivors X Y N := by
      intro q hq
      obtain ⟨hqR, hlt⟩ := Finset.mem_filter.mp hq
      have hknown : q ∈ supportedPrimes := by
        obtain hs | hl := mersenne_alternatives (hprime q hqR)
          (hN.trans (hRN q hqR)) (hpow q hqR)
        · exact hs
        · exact (not_lt_of_ge hl hlt).elim
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hknown, hRN q hqR, hRX q hqR, hRY q hqR⟩
    have hle : ∏ q ∈ R.filter (fun q => q < cutoff), β q ≤
        ∏ q ∈ R.filter (fun q => q < cutoff), weight q :=
      Finset.prod_le_prod
        (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)
    refine hle.trans (Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_)
    · intro q hq
      exact zero_le_one.trans (one_le_weight (hprime q (Finset.mem_filter.mp hq).1).two_le)
    · intro q hq _
      exact one_le_weight (by have := survivor_ge hq; omega)
  have htail : ∏ q ∈ R.filter (fun q => ¬ q < cutoff), β q ≤
      ((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3) := by
    have hmem : ∀ q ∈ R.filter (fun q => ¬ q < cutoff), q ∈ R ∧ cutoff ≤ q := by
      intro q hq
      obtain ⟨hqR, hqcut⟩ := Finset.mem_filter.mp hq
      exact ⟨hqR, by omega⟩
    have hle : ∏ q ∈ R.filter (fun q => ¬ q < cutoff), β q ≤
        ∏ q ∈ R.filter (fun q => ¬ q < cutoff), weight q :=
      Finset.prod_le_prod (fun q hq => (hβ q (hmem q hq).1).1)
        (fun q hq => (hβ q (hmem q hq).1).2)
    apply hle.trans
    refine tail_bound _ _ cutoff rfl (by norm_num [cutoff])
      (fun q hq => (hmem q hq).2) ?_
    intro q hq q' hq' hlt
    obtain ⟨k, hk⟩ := hpow q (hmem q hq).1
    obtain ⟨k', hk'⟩ := hpow q' (hmem q' hq').1
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => q < cutoff) β]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
    (Finset.prod_nonneg fun q hq => zero_le_one.trans
      (one_le_weight (by have := survivor_ge hq; omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem supported_product_ratio (X Y : List ℕ) (N : ℕ) :
    (∏ q ∈ survivors X Y N, weight q) =
      ((∏ q ∈ survivors X Y N, (q + 1) : ℕ) : ℚ) /
        ((∏ q ∈ survivors X Y N, (q - 1) : ℕ) : ℚ) := by
  calc
    (∏ q ∈ survivors X Y N, weight q) =
        ∏ q ∈ survivors X Y N, (((q + 1 : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have h1 : 1 ≤ q := by have := survivor_ge hq; omega
      simp only [weight, Nat.cast_add, Nat.cast_one, Nat.cast_sub h1]
    _ = _ := by simp only [Finset.prod_div_distrib, Nat.cast_prod]

end G3

namespace G4
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound B_step B_anti one_add_le_B two_mul_le)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def gamma (c : ℕ) : ℚ := 2 * ((c : ℚ) + 1) / (2 * (c : ℚ) - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def mixed (c : ℕ) : ℚ :=
  if c % 3 = 2 then gamma c else ((c : ℚ) + 1) / ((c : ℚ) - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem four_mul_le_of_two_mod_three {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hc3 : c % 3 = 2) (hd : c ∣ p + 1) : 4 * c ≤ p + 1 := by
  have hcodd : c % 2 = 1 := hc.eq_two_or_odd.resolve_left hc2
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have htwo := two_mul_le hc hc2 hp hp2 hd
  obtain ⟨k, hk⟩ := hd
  have hkeven : k % 2 = 0 := by
    have hmod := congrArg (fun n : ℕ => n % 2) hk
    norm_num [Nat.add_mod, Nat.mul_mod, hcodd, hpodd] at hmod
    omega
  by_contra hlt
  have hklo : 2 ≤ k :=
    Nat.le_of_mul_le_mul_left (show c * 2 ≤ c * k by omega) hc.pos
  have hkhi : k < 4 := by
    by_contra hge
    have hmul := Nat.mul_le_mul_left c (show 4 ≤ k by omega)
    omega
  have hk2 : k = 2 := by omega
  rw [hk2] at hk
  have hpmod : p % 3 = 0 := by
    have hmod := congrArg (fun n : ℕ => n % 3) hk
    norm_num [Nat.add_mod, Nat.mul_mod, hc3] at hmod
    omega
  have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero hpmod
  rcases (Nat.dvd_prime hp).mp h3 with h | h
  · norm_num at h
  · have := hc.two_le
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_one_le {c : ℕ} (hc : 2 ≤ c) : (1 : ℚ) ≤ gamma c := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  unfold gamma
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_nonneg {c : ℕ} (hc : 2 ≤ c) : (0 : ℚ) ≤ gamma c :=
  le_trans (by norm_num) (gamma_one_le hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_le_B {c : ℕ} (hc : 2 ≤ c) :
    gamma c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  unfold gamma
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_add_le_gamma {c : ℕ} (hc : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ gamma c := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℚ) < c := by linarith
  have he : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / c := by
    field_simp [hc0.ne']
  rw [he]
  unfold gamma
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    gamma b ≤ gamma a := by
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold gamma
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_step {c p : ℕ} (hc : 2 ≤ c) (hp : 4 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ gamma c := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpq : 4 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have hc0 : (0 : ℚ) < c := by linarith
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hc1 : (0 : ℚ) < 2 * (c : ℚ) - 1 := by linarith
  have he : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / c := by
    field_simp [hc0.ne']
  rw [he, gamma, div_mul_div_comm, div_le_div_iff₀ (mul_pos hc0 hp1) hc1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 4 * c)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_le_B {c : ℕ} (hc : 2 ≤ c) :
    mixed c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  unfold mixed
  split_ifs
  · exact gamma_le_B hc
  · exact le_rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_add_le_mixed {c : ℕ} (hc : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ mixed c := by
  unfold mixed
  split_ifs
  · exact one_add_le_gamma hc
  · exact one_add_le_B hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_nonneg {c : ℕ} (hc : 2 ≤ c) : (0 : ℚ) ≤ mixed c := by
  have hweight : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  exact hweight.trans (one_add_le_mixed hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_step {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : (1 + 1 / (c : ℚ)) * mixed p ≤ mixed c := by
  have hupper : (1 + 1 / (c : ℚ)) * mixed p ≤
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    mul_le_mul_of_nonneg_left (mixed_le_B hp.two_le) (by positivity)
  by_cases hc3 : c % 3 = 2
  · have he : mixed c = gamma c := by simp only [mixed, if_pos hc3]
    rw [he]
    exact hupper.trans (gamma_step hc.two_le
      (four_mul_le_of_two_mod_three hc hc2 hp hp2 hc3 hd))
  · have he : mixed c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      simp only [mixed, if_neg hc3]
    rw [he]
    exact hupper.trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_path_bound (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hgd : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hginj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), mixed q := by
  refine path_bound g mixed P.card P rfl
    (fun p hp => (hP p hp).1.pos) ?_ hginj
    (fun p hp => one_add_le_mixed (hP p hp).1.two_le) ?_
  · intro p hp hg
    have htwo := two_mul_le (hP (g p) hg).1 (hP (g p) hg).2
      (hP p hp).1 (hP p hp).2 (hgd p hp hg)
    have := (hP (g p) hg).1.two_le
    omega
  · intro p hp hg
    exact mixed_step (hP (g p) hg).1 (hP (g p) hg).2
      (hP p hp).1 (hP p hp).2 (hgd p hp hg)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_eq_gamma_of_three_dvd {q : ℕ} (hq : 3 ∣ q + 1) :
    mixed q = gamma q := by
  have hmod := Nat.mod_eq_zero_of_dvd hq
  have hq3 : q % 3 = 2 := by omega
  simp only [mixed, if_pos hq3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem charged_product_bound {R : Finset ℕ} {J E : ℕ} (hJ : 2 ≤ J)
    (hRJ : ∀ q ∈ R, J ≤ q) (hR3 : ∀ q ∈ R, 3 ∣ q + 1)
    (hcard : R.card ≤ E) :
    ∏ q ∈ R, mixed q ≤ (gamma J) ^ E := by
  calc
    (∏ q ∈ R, mixed q) ≤ ∏ _q ∈ R, gamma J := by
      apply Finset.prod_le_prod
      · intro q hq
        exact mixed_nonneg (hJ.trans (hRJ q hq))
      · intro q hq
        rw [mixed_eq_gamma_of_three_dvd (hR3 q hq)]
        exact gamma_anti hJ (hRJ q hq)
    _ = (gamma J) ^ R.card := by rw [Finset.prod_const]
    _ ≤ (gamma J) ^ E := pow_le_pow_right₀ (gamma_one_le hJ) hcard

end G4

namespace G5
open scoped BigOperators
variable {w : ℕ → ℚ}
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_le_list (hw : ∀ q, 2 ≤ q → 1 ≤ w q)
    (l : List ℕ) (hl : ∀ h ∈ l, 2 ≤ h) :
    1 ≤ (l.map w).prod := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le
      (hw _ (hl x List.mem_cons_self))
      (ih fun h hh => hl h (List.mem_cons_of_mem x hh))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem take_mono (hw : ∀ q, 2 ≤ q → 1 ≤ w q)
    (l : List ℕ) (hl : ∀ h ∈ l, 2 ≤ h)
    {k n : ℕ} (hkn : k ≤ n) :
    ((l.take k).map w).prod ≤ ((l.take n).map w).prod := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [List.take_add, List.map_append, List.prod_append]
  have h0 : (0 : ℚ) ≤ ((l.take k).map w).prod :=
    zero_le_one.trans (one_le_list hw _ fun h hh => hl h (List.mem_of_mem_take hh))
  have h1 := one_le_list hw ((l.drop k).take d)
    (fun h hh => hl h (List.mem_of_mem_drop (List.mem_of_mem_take hh)))
  exact le_mul_of_one_le_right h0 h1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem list_bound (hw : ∀ q, 2 ≤ q → 1 ≤ w q)
    (hanti : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → w b ≤ w a)
    (L : ℕ) (hL : 2 ≤ L) (good : ℕ → Prop) :
    ∀ hs : List ℕ, hs.Pairwise (· < ·) →
    (∀ h ∈ hs, 2 ≤ h ∧ h < L) → ∀ lb : ℕ,
    (∀ u, good u → lb ≤ u → u < L → u ∈ hs) →
    ∀ R : Finset ℕ, (∀ q ∈ R, good q ∧ 2 ≤ q ∧ lb ≤ q) →
    ∏ q ∈ R, w q ≤ ((hs.take R.card).map w).prod * (w L) ^ (R.card - hs.length) := by
  intro hs
  induction hs with
  | nil =>
    intro _ _ lb hcover R hR
    simp only [List.take_nil, List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.sub_zero]
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod
      (fun q hq => zero_le_one.trans (hw _ (hR q hq).2.1)) ?_
    intro q hq
    have hLq : L ≤ q := by
      by_contra hh
      have := hcover q (hR q hq).1 (hR q hq).2.2 (by omega)
      simp at this
    exact hanti hL hLq
  | cons h t ih =>
    intro hpw hpos lb hcover R hR
    rcases R.eq_empty_or_nonempty with hR0 | hne
    · subst hR0
      simp
    · have hmR : R.min' hne ∈ R := R.min'_mem hne
      have hcard : R.card = (R.erase (R.min' hne)).card + 1 :=
        (Finset.card_erase_add_one hmR).symm
      rw [← Finset.mul_prod_erase R w hmR, hcard, List.take_succ_cons,
        List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_add_right, mul_assoc]
      have hpw' := List.pairwise_cons.mp hpw
      have hh := hpos h (List.mem_cons.mpr (Or.inl rfl))
      have hhm : h ≤ R.min' hne := by
        by_cases hmL : R.min' hne < L
        · have := hcover _ (hR _ hmR).1 (hR _ hmR).2.2 hmL
          rcases List.mem_cons.mp this with he | ht
          · omega
          · exact (hpw'.1 _ ht).le
        · omega
      have hih := ih hpw'.2
        (fun x hx => hpos x (List.mem_cons_of_mem h hx)) (max lb (h + 1))
        (fun u hu hlb huL => by
          rcases List.mem_cons.mp (hcover u hu (by omega) huL) with he | ht
          · omega
          · exact ht)
        (R.erase (R.min' hne)) (fun x hx => by
          have hxR := Finset.mem_of_mem_erase hx
          have hle : R.min' hne ≤ x := R.min'_le x hxR
          have hne' : x ≠ R.min' hne := Finset.ne_of_mem_erase hx
          have hlbm := (hR _ hmR).2.2
          exact ⟨(hR x hxR).1, (hR x hxR).2.1, by omega⟩)
      exact mul_le_mul (hanti hh.1 hhm) hih
        (Finset.prod_nonneg fun x hx => zero_le_one.trans
          (hw _ (hR x (Finset.mem_of_mem_erase hx)).2.1))
        (zero_le_one.trans (hw _ hh.1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_bound (hw : ∀ q, 2 ≤ q → 1 ≤ w q)
    (hanti : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → w b ≤ w a)
    {L lb n : ℕ} {hs : List ℕ} {good : ℕ → Prop}
    {R : Finset ℕ} (hL : 2 ≤ L) (hpw : hs.Pairwise (· < ·))
    (hpos : ∀ h ∈ hs, 2 ≤ h ∧ h < L)
    (hcover : ∀ q, good q → lb ≤ q → q < L → q ∈ hs)
    (hR : ∀ q ∈ R, good q ∧ 2 ≤ q ∧ lb ≤ q) (hcard : R.card ≤ n) :
    ∏ q ∈ R, w q ≤ ((hs.take n).map w).prod * (w L) ^ (n - hs.length) := by
  have h := list_bound hw hanti L hL good hs hpw hpos lb hcover R hR
  have ht := take_mono hw hs (fun q hq => (hpos q hq).1) hcard
  have hp := pow_le_pow_right₀ (hw _ hL)
    (Nat.sub_le_sub_right hcard hs.length)
  exact h.trans (mul_le_mul ht hp (pow_nonneg (zero_le_one.trans (hw _ hL)) _)
    (zero_le_one.trans (one_le_list hw _ fun q hq => (hpos q (List.mem_of_mem_take hq)).1)))

end G5

namespace G6
open scoped BigOperators
open G4
  (mixed gamma mixed_path_bound mixed_nonneg mixed_le_B mixed_eq_gamma_of_three_dvd
   gamma_anti gamma_one_le charged_product_bound)
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd mem_opens prod_mul_dvd pow_mul_dvd ledgerLeft)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound tail_bound two_mul_le B_step B_anti B_nonneg
   one_add_le_B two_pow_of_no_odd_prime)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def β (n : ℕ) : ℚ := ((n : ℚ) + 1) / ((n : ℚ) - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_le_β {n : ℕ} (hn : 2 ≤ n) : 1 ≤ β n := by
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  unfold β
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem individual_open_bound {R O : Finset ℕ} {g f : ℕ → ℕ}
    (hF : ∀ c ∈ O, 2 ≤ f c) (hfloor : ∀ q ∈ R, f (g q) ≤ q)
    (hgO : ∀ q ∈ R, g q ∈ O) (hinj : Set.InjOn g R) :
    ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ∏ c ∈ O, β (f c) := by
  classical
  have hsub : R.image g ⊆ O := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    exact hgO q hq
  have h1 : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ∏ q ∈ R, β (f (g q)) := by
    refine Finset.prod_le_prod ?_ (fun q hq => B_anti (hF _ (hgO q hq)) (hfloor q hq))
    intro q hq
    have hq2 : (2 : ℚ) ≤ q := by
      exact_mod_cast (hF _ (hgO q hq)).trans (hfloor q hq)
    exact div_nonneg (by linarith) (by linarith)
  have h2 : ∏ c ∈ R.image g, β (f c) ≤ ∏ c ∈ O, β (f c) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun c hc => zero_le_one.trans (one_le_β (hF c (hsub hc))))
      (fun c hc _ => one_le_β (hF c hc))
  rw [Finset.prod_image hinj] at h2
  exact h1.trans h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def mersenneTail (X Y : List ℕ) (N : ℕ) : ℚ :=
  (∏ q ∈ G3.survivors X Y N, β q) *
    (((G3.cutoff : ℚ) + 1) /
      ((G3.cutoff : ℚ) - 3))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem finite_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N J : ℕ} {A : ℚ} (h : St P X Y N)
    (hN : 5 ≤ N) (hJ2 : 2 ≤ J) (hA0 : 0 ≤ A)
    (hsourceProduct : ∀ (R : Finset ℕ) (g : ℕ → ℕ),
      (∀ q ∈ R, q ∈ P ∧ q ∉ X) →
      (∀ q ∈ R, g q ∈ opens X) →
      (∀ q ∈ R, g q ≠ 3 ∧ g q ∣ q + 1) → Set.InjOn g R →
      ∏ q ∈ R, β q ≤ A)
    (hthree : ∀ q ∈ P, q ∉ X → 3 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → J ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      A * (gamma J) ^ ledgerLeft X * mersenneTail X Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := mixed_path_bound g (P.filter (fun p => p ∉ X))
    (fun p hp => C.hP p (hQP p hp)) (fun p _ _ => (hg p).1)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    have hqx := C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx
    exact hQX q (hRQ q hq) (hqx.symm ▸ hx)
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ mixed q := fun q hq =>
    mixed_nonneg (C.hP q (hRP q hq)).1.two_le
  have hBJ1 : (1 : ℚ) ≤ gamma J := gamma_one_le hJ2
  have hβB : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      mixed q ≤ gamma J := by
    intro q hq
    obtain ⟨hq1, hq3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq1
    rw [mixed_eq_gamma_of_three_dvd hq3]
    refine gamma_anti hJ2 (hthree q (hRP q hqR) (hQX q (hRQ q hqR)) hq3 ?_)
    intro c hc hc2 hcd
    have hz := (hg q).2.1 (not_not.mp hgq) c hc hc2 hcd
    simpa only [Finset.mem_singleton] using hz
  have hinjA : Set.InjOn g (R.filter (fun q => g q ≠ 1)) := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      mixed q ≤ mersenneTail X Y N := by
    let T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1)
    have hTR : ∀ q ∈ T, q ∈ R := fun q hq =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    refine G3.supported_product_bound mixed T X Y N hN
      (fun q hq => (C.hP q (hRP q (hTR q hq))).1) hpow
      (fun q hq => hQN q (hRQ q (hTR q hq)))
      (fun q hq => hQX q (hRQ q (hTR q hq)))
      (fun q hq hqY => hY q hqY (hRP q (hTR q hq))) ?_
    intro q hq
    exact ⟨hβ0 q (hTR q hq), mixed_le_B (C.hP q (hRP q (hTR q hq))).1.two_le⟩
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), mixed q ≤ A := by
    apply le_trans (Finset.prod_le_prod
      (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => mixed_le_B (C.hP q (hRP q (Finset.mem_filter.mp hq).1)).1.two_le))
    apply hsourceProduct (R.filter (fun q => g q ≠ 1)) g
    · intro q hq
      have hqR := (Finset.mem_filter.mp hq).1
      exact ⟨hRP q hqR, hQX q (hRQ q hqR)⟩
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      exact hA q hqR h1
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      exact ⟨(hgp q (hRP q hqR) h1).2.2.1, (hg q).1⟩
    · exact hinjA
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      mixed q ≤
      (gamma J) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβB q hq)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    mixed
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    mixed
  have hBfinal := hprodB.trans (pow_le_pow_right₀ hBJ1 hcardB)
  have hRbound : ∏ q ∈ R, mixed q ≤
      A * (gamma J) ^ ledgerLeft X * mersenneTail X Y N := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (mul_le_mul hprodA hBfinal ?_ ?_) hprodC ?_ ?_
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact hA0
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact mul_nonneg hA0
        (pow_nonneg (zero_le_one.trans hBJ1) _)
  exact hpath.trans hRbound

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem individual_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N J : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hN : 5 ≤ N) (hJ2 : 2 ≤ J) (hF2 : ∀ c ∈ opens X, 2 ≤ f c)
    (hsource : ∀ q ∈ P, q ∉ X → ∀ c ∈ opens X, c ≠ 3 → c ∣ q + 1 → f c ≤ q)
    (hthree : ∀ q ∈ P, q ∉ X → 3 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → J ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      (∏ c ∈ (opens X).toFinset, β (f c)) *
      (gamma J) ^ ledgerLeft X * mersenneTail X Y N := by
  classical
  refine finite_tail C h hN hJ2 ?_ ?_ hthree
  · exact Finset.prod_nonneg fun c hc =>
      zero_le_one.trans (one_le_β (hF2 c (List.mem_toFinset.mp hc)))
  · intro R g hRP hgO hgd hinj
    refine individual_open_bound
      (fun c hc => hF2 c (List.mem_toFinset.mp hc)) ?_
      (fun q hq => List.mem_toFinset.mpr (hgO q hq)) hinj
    intro q hq
    exact hsource q (hRP q hq).1 (hRP q hq).2 (g q)
      (hgO q hq) (hgd q hq).1 (hgd q hq).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y hs : List ℕ} {N J L : ℕ} (h : St P X Y N)
    (hN : 5 ≤ N) (hJ2 : 2 ≤ J) (hL : 2 ≤ L)
    (hpw : hs.Pairwise (· < ·)) (hpos : ∀ q ∈ hs, 2 ≤ q ∧ q < L)
    (hcover : ∀ q ∈ P, q ∉ X → N ≤ q → q < L →
      (∃ c ∈ opens X, c ≠ 3 ∧ c ∣ q + 1) → q ∈ hs)
    (hthree : ∀ q ∈ P, q ∉ X → 3 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → J ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      (((hs.take (opens X).length).map β).prod *
        (β L) ^ ((opens X).length - hs.length)) *
      (gamma J) ^ ledgerLeft X * mersenneTail X Y N := by
  classical
  refine finite_tail C h hN hJ2 ?_ ?_ hthree
  · apply mul_nonneg
    · exact zero_le_one.trans (G5.one_le_list
        (fun q hq => one_le_β hq) _
        (fun q hq => (hpos q (List.mem_of_mem_take hq)).1))
    · exact pow_nonneg (zero_le_one.trans (one_le_β hL)) _
  · intro R g hRP hgO hgd hinj
    have hcard : R.card ≤ (opens X).length := by
      refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ hinj).trans
        (List.toFinset_card_le _)
      intro q hq
      exact List.mem_toFinset.mpr (hgO q hq)
    refine G5.capacity_bound
      (fun q hq => one_le_β hq) (fun {a b} ha hab => B_anti ha hab)
      (lb := N)
      (good := fun q => q ∈ P ∧ q ∉ X ∧ ∃ c ∈ opens X, c ≠ 3 ∧ c ∣ q + 1)
      hL hpw hpos ?_ ?_ hcard
    · intro q hq hqN hqL
      exact hcover q hq.1 hq.2.1 hqN hqL hq.2.2
    · intro q hq
      have hqP := (hRP q hq).1
      have hqX := (hRP q hq).2
      have hqN : N ≤ q := by
        by_contra hlt
        exact hqX (h.2.2.2 q hqP (by omega))
      exact ⟨⟨hqP, hqX, g q, hgO q hq, hgd q hq⟩,
        (C.hP q hqP).1.two_le, hqN⟩

end G6

namespace Erdos1052Sole3FiveOddCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩

end Erdos1052Sole3FiveOddCertificate

namespace G1
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd subProdsLe mem_subProdsLe)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sharedSourceWindowOk (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := opens X
  let S := succProd X
  (subProdsLe L O).all (fun d => decide (d = 1) ||
    (List.range 5).all (fun j => ((3 ^ j * S) % 3 ^ 5 == 0) ||
      (List.range (Nat.log2 L + 1)).all (fun i => decide (i = 0) ||
        (O.all (fun c => decide (¬ c ∣ 2 ^ i * (3 ^ j * d) ∨
          f c ≤ 2 ^ i * (3 ^ j * d) - 1))) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc5 : c ≠ 3)
    (hcd : c ∣ p + 1) (hroom : f c < 2 * c * N) (hupper : f c ≤ L)
    (hcheck : sharedSourceWindowOk X Y F N L f = true) : f c ≤ p := by
  by_contra hpF
  have hpF' : p < f c := by omega
  have hpL : p < L := by omega
  have hcX : c ∈ X := (List.mem_filter.mp hcO).1
  have hc := (C.hP c (h.1 c hcX)).1
  have hc2 := (C.hP c (h.1 c hcX)).2
  have htwo : 2 ∣ p + 1 := by
    rcases (C.hP p hp).1.eq_two_or_odd with h2 | hodd
    · exact absurd h2 (C.hP p hp).2
    · exact ⟨(p + 1) / 2, by omega⟩
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr5 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := G0.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpF'
      exact h.2.2.2 r (C.s1 r hr hr2 hr5 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (3 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h5d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp
        (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h5d with h5 | hdd
      · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc (show Nat.Prime 3 by norm_num)).mp
          (hc.dvd_of_dvd_pow h5))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hdL : d ≤ L := by
    have hmul : d ≤ (2 ^ i * 3 ^ j) * d := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right d (show 1 ≤ 2 ^ i * 3 ^ j by
          have hpos : 0 < 2 ^ i * 3 ^ j := by positivity
          omega)
    rw [mul_assoc] at hmul
    omega
  have hdBound := mem_subProdsLe L (opens X)
    (fun r hr => (C.hP r (h.1 r (List.mem_filter.mp hr).1)).1.pos) d hd hdL
  have hiRange := exponent_in_window hpL hval
  simp only [sharedSourceWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck d hdBound
  rcases Bool.or_eq_true_iff.mp hchk with h1 | hrest
  · exact hd1 (of_decide_eq_true h1)
  simp only [List.all_eq_true] at hrest
  have hjchk := hrest j (List.mem_range.mpr hj)
  rcases Bool.or_eq_true_iff.mp hjchk with hbudget | his
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  simp only [List.all_eq_true] at his
  have hic := his i (List.mem_range.mpr hiRange)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hic
  have hv : 2 ^ i * (3 ^ j * d) - 1 = p := by omega
  rcases hic with (h0 | hall) | hrejected
  · omega
  · rcases hall c hcO with hnot | hle
    · exact hnot (hval ▸ hcd)
    · omega
  · rw [hv] at hrejected
    exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL hrejected

end G1

namespace G1
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProds)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityWindowOk (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
        decide ((2 ^ i * (3 ^ j * d) - 1) ∈ hs) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_cover {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc5 : c ≠ 3)
    (hcd : c ∣ p + 1) (hroom : L < 2 * c * N)
    (hpL' : p < L) (hcheck : capacityWindowOk X Y F hs N L = true) : p ∈ hs := by
  by_contra hpHs
  have hcX : c ∈ X := (List.mem_filter.mp hcO).1
  have hc := (C.hP c (h.1 c hcX)).1
  have hc2 := (C.hP c (h.1 c hcX)).2
  have htwo : 2 ∣ p + 1 := by
    rcases (C.hP p hp).1.eq_two_or_odd with h2 | hodd
    · exact absurd h2 (C.hP p hp).2
    · exact ⟨(p + 1) / 2, by omega⟩
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr5 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := G0.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpL'
      exact h.2.2.2 r (C.s1 r hr hr2 hr5 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (3 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h5d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h5d with h3 | hdd
      · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc (show Nat.Prime 3 by norm_num)).mp (hc.dvd_of_dvd_pow h3))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hiRange := exponent_in_window hpL' hval
  simp only [capacityWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck d hd j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * (3 ^ j * d) - 1 = p := by omega
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (((h0 | h1) | hbudget) | hmember) | hrejected
  · omega
  · exact hd1 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact hpHs hmember
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

end G1

namespace G7
open scoped BigOperators
open G4 (gamma)
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd ledgerLeft weight_list balance_q)
open G6 (β mersenneTail individual_tail capacity_tail)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem ratio_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} {T : ℚ} (h : St P X Y N)
    (hTail : ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤ T)
    (hgap : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) * T < 2) : False := by
  have hXP := h.1
  have hXn := h.2.1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X)
    (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplit
  have hbal := balance_q C
  rw [← hsplit] at hbal
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcoef : (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hSq
  have hnonneg : (0 : ℚ) ≤ ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) :=
    Finset.prod_nonneg fun q hq => by positivity
  have hchain := mul_le_mul hcoef hTail hnonneg (by positivity)
  nlinarith only [hbal, hchain, hgap]

end G7

namespace G8
open Erdos1052Sole3FiveOddCertificate (opens)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def chargedFloor (N code : ℕ) : ℕ :=
  if code = 0 then 4096 * N else N + code - 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sourceFloor (X : List ℕ) (N : ℕ) (codes : List ℕ) (c : ℕ) : ℕ :=
  let code := codes.getD ((opens X).idxOf c) 0
  if code = 0 then min (4096 * N) (2 * c * N - 1) else N + code - 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sourceLimit (X : List ℕ) (N : ℕ) (codes : List ℕ) : ℕ :=
  ((opens X).map (sourceFloor X N codes)).foldl max 2

end G8

namespace G9
open scoped BigOperators
open G6 (β)
open G4 (gamma)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem beta_cast {n : ℕ} (hn : 2 ≤ n) :
    β n = ((n + 1 : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ) := by
  simp only [β, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_cast {n : ℕ} (hn : 2 ≤ n) :
    gamma n = ((2 * (n + 1) : ℕ) : ℚ) / ((2 * n - 1 : ℕ) : ℚ) := by
  simp only [gamma, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ 2 * n)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem beta_prod {ι : Type*} (F : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ F, 2 ≤ f i) :
    (∏ i ∈ F, β (f i)) =
      ((∏ i ∈ F, (f i + 1) : ℕ) : ℚ) /
      ((∏ i ∈ F, (f i - 1) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i hi => beta_cast (hf i hi)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem beta_list : ∀ (L : List ℕ), (∀ n ∈ L, 2 ≤ n) →
    (L.map β).prod = (((L.map (fun n => n + 1)).prod : ℕ) : ℚ) /
      (((L.map (fun n => n - 1)).prod : ℕ) : ℚ)
  | [], _ => by simp
  | n :: L, h => by
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [beta_cast (h n List.mem_cons_self),
        beta_list L (fun q hq => h q (List.mem_cons_of_mem n hq)), div_mul_div_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem positive_beta_den {ι : Type*} (F : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ F, 2 ≤ f i) : 0 < ∏ i ∈ F, (f i - 1) :=
  Finset.prod_pos fun i hi => by have := hf i hi; omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gap_of_nat {k a b S Pi u v : ℕ}
    (hb : 0 < b) (hPi : 0 < Pi) (hv : 0 < v)
    (h : (2 ^ k + 1) * a * S * u < 2 * 2 ^ k * b * Pi * v) :
    (1 + 1 / (2 : ℚ) ^ k) * ((a : ℚ) / b) * ((S : ℚ) / Pi) *
      ((u : ℚ) / v) < 2 := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hPiq : (Pi : ℚ) ≠ 0 := by exact_mod_cast hPi.ne'
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have he : (1 + 1 / (2 : ℚ) ^ k) * ((a : ℚ) / b) * ((S : ℚ) / Pi) *
      ((u : ℚ) / v) =
      (((2 ^ k + 1) * a * S * u : ℕ) : ℚ) /
      ((2 ^ k * b * Pi * v : ℕ) : ℚ) := by
    push_cast
    field_simp [hbq, hPiq, hvq] <;> ring
  rw [he, div_lt_iff₀ (show (0 : ℚ) < ((2 ^ k * b * Pi * v : ℕ) : ℚ) by
    exact_mod_cast (show 0 < 2 ^ k * b * Pi * v by positivity))]
  have h' : (2 ^ k + 1) * a * S * u < 2 * (2 ^ k * b * Pi * v) := by
    simpa only [mul_assoc] using h
  exact_mod_cast h'

end G9

namespace G10
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe mem_subProdsLe)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def memL (v : ℕ) : List ℕ → Bool
  | [] => false
  | a :: t => Nat.beq a v || memL v t

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem memL_true (v : ℕ) : ∀ l : List ℕ, memL v l = true ↔ v ∈ l
  | [] => by simp [memL]
  | a :: t => by
      simp only [memL, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, memL_true v t]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def hasFactor (v : ℕ) : List ℕ → Bool
  | [] => false
  | f :: t => (Nat.blt 1 f && Nat.blt f v && Nat.beq (v % f) 0) || hasFactor v t

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem hasFactor_true (v : ℕ) : ∀ F : List ℕ,
    hasFactor v F = true ↔ ∃ f ∈ F, 1 < f ∧ f < v ∧ v % f = 0
  | [] => by simp [hasFactor]
  | a :: t => by
      simp only [hasFactor, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
        Nat.beq_eq, hasFactor_true v t, List.mem_cons]
      aesop

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro hf he
    have ht : Nat.beq a b = true := Nat.beq_eq.mpr he
    rw [ht] at hf
    cases hf
  · intro hn
    cases h : Nat.beq a b with
    | false => rfl
    | true => exact (hn (Nat.beq_eq.mp h)).elim

end G10

namespace G11
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd subProds subProdsLe mem_subProds mem_subProdsLe
   mem_opens dvd_of_primes prod_mul_dvd pow_window)
open G10 (memL memL_true hasFactor_true)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factor (hint : ℕ → ℕ) (F : List ℕ) (v : ℕ) : Bool :=
  G10.hasFactor v (F.take 16) ||
    (let g := Nat.gcd v (hint v)
     (Nat.blt 1 g && Nat.blt g v) || G10.hasFactor v F)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem factor_sound {hint : ℕ → ℕ} {F : List ℕ} {v : ℕ}
    (h : factor hint F v = true) : ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold factor at h
  rcases Bool.or_eq_true_iff.mp h with hsmall | hlarge
  · obtain ⟨f, _, hf1, hfv, hmod⟩ := (hasFactor_true v (F.take 16)).mp hsmall
    exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩
  · dsimp only at hlarge
    rcases Bool.or_eq_true_iff.mp hlarge with hg | hfull
    · simp only [Bool.and_eq_true, Nat.blt_eq] at hg
      exact ⟨Nat.gcd v (hint v), hg.1, hg.2, Nat.gcd_dvd_left v (hint v)⟩
    · obtain ⟨f, _, hf1, hfv, hmod⟩ := (hasFactor_true v F).mp hfull
      exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def candOk (hint : ℕ → ℕ) (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  Nat.ble N' v || memL v X || memL v Y || factor hint F v

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def winOk (hint : ℕ → ℕ) (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  let S := succProd X
  let O := opens X
  Nat.blt N' (2 * N) &&
    (subProdsLe N O).all (fun d => (List.range 5).all (fun j =>
      Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 || Nat.blt N (3 ^ j * d) ||
        candOk hint X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def upOk (X : List ℕ) : Bool := Nat.ble (2 * 243 * X.prod) (256 * succProd X)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : upOk X = true) : False :=
  Erdos1052Sole3FiveOddCertificate.up_kill C h
    (by simpa only [upOk, Erdos1052Sole3FiveOddCertificate.upOk, Nat.ble_eq,
      decide_eq_true_eq] using hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem extend (hint : ℕ → ℕ) {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk hint X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdle : d ≤ N := by
    have ht : 1 ≤ (3 : ℕ) ^ j := by
      have ht0 : 0 < (3 : ℕ) ^ j := by positivity
      omega
    have hmul := Nat.mul_le_mul_right d ht
    have hdu : d ≤ 3 ^ j * d := by simpa only [one_mul] using hmul
    exact hdu.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.pos) d hmem hdle
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 5 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (Nat.blt_eq.mp h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, Nat.ble_eq, memL_true] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := factor_sound h1
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

end G11

namespace G12
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def bucket (k : ℕ) : ℕ := (if Nat.blt k 128 then (if Nat.blt k 64 then (if Nat.blt k 32 then (if Nat.blt k 16 then (if Nat.blt k 8 then (if Nat.blt k 4 then (if Nat.blt k 2 then (if Nat.blt k 1 then 2088123145231 else 29748155345287720630024119146458927503096058274648138131) else (if Nat.blt k 3 then 1148672672963974483636712636999505273986030314517558739497834743001 else 527584632664920508328549635354926941151919790333521)) else (if Nat.blt k 6 then (if Nat.blt k 5 then 10335400254767349516773176213114027577309602800566347759434451 else 175999139573774931863984225775644173384209347544319386061951785287926569749994287256676734923) else (if Nat.blt k 7 then 47799908952989402598927995958680551994707 else 5184756673494143346183829649374363106755144124058988603))) else (if Nat.blt k 12 then (if Nat.blt k 10 then (if Nat.blt k 9 then 4127442838520189450866017881230556633449372582927328592188848411 else 32722850056099396814216633127489269187183469) else (if Nat.blt k 11 then 31471219703262084653363980016725537 else 13930489054671173933201236611424251935990225133939769040363971606397)) else (if Nat.blt k 14 then (if Nat.blt k 13 then 2108327913586388618425047992785741903227467648260314836906193377219311 else 331943395972485453263768191837251972169448100797375840567101925712101) else (if Nat.blt k 15 then 2039395631779959543073142303777634833063 else 5939161185523318783836757696045260309582094867)))) else (if Nat.blt k 24 then (if Nat.blt k 20 then (if Nat.blt k 18 then (if Nat.blt k 17 then 954935369132391322892682223077011894416027825687838571754818594114322994236980801724253003 else 8937242445018172795159972101803305244285785595669262181190121993558064328751725866738494674123) else (if Nat.blt k 19 then 5711830150021166274159619866611102786132820386246342998535305094893526558374042627 else 1924222844504334616761822185531267676182891)) else (if Nat.blt k 22 then (if Nat.blt k 21 then 1659339059393520464535814186070382425999248936931540108267 else 624168965979925964365703384778925938873653) else (if Nat.blt k 23 then 4184101683166110767112074717224360404478567444231014732419706004745825731 else 24144259551719129509602524645428203045153654116107314576553))) else (if Nat.blt k 28 then (if Nat.blt k 26 then (if Nat.blt k 25 then 1211636407748709229548663436763441877886953361635161743664039493386196510237119 else 3730762912237597183958256577457456826871341728085086607346755098809590349171284305067950768033) else (if Nat.blt k 27 then 6170407336654618514093241853316029635839457629779261972600088575295269451 else 676161190806112222410529910688504723493939019631656623187682122920249)) else (if Nat.blt k 30 then (if Nat.blt k 29 then 49717347845183928391032972793885318183754004014810537621 else 11574991744499189057070359249037418693854307) else (if Nat.blt k 31 then 4370583583921606688905573293379736615262542520037439851 else 449183675108049008347185156877086719961536277558532856223613))))) else (if Nat.blt k 48 then (if Nat.blt k 40 then (if Nat.blt k 36 then (if Nat.blt k 34 then (if Nat.blt k 33 then 174604566607740459220174347390764113907090689028037261661397927089 else 29685036375754980665170993290538891) else (if Nat.blt k 35 then 50100968892827287101850149807394942381313507875490084505323761 else 22379030869553822689341274483532586640305255761790431523974942867523918527)) else (if Nat.blt k 38 then (if Nat.blt k 37 then 11853002225752052449484106574226829801958603641124973 else 2174798457904936973327835306198953829863741238094256859939534316009) else (if Nat.blt k 39 then 701489323364549316992035163015476252804190411200829675141281933591806328700005605795409 else 7468834794173372605991626777177003106764109))) else (if Nat.blt k 44 then (if Nat.blt k 42 then (if Nat.blt k 41 then 408324804834986204486143266365535638065220565399305707 else 495655251762693172946252263213983842339393781965976098657955679969) else (if Nat.blt k 43 then 8761894446228040873501166746546577387259789107 else 20687975802787687732564919762303135644634721864248886596462633791219106556783715117)) else (if Nat.blt k 46 then (if Nat.blt k 45 then 1686385262921816372212321154788510094641401649536910569086879826297121 else 1931967168480069242704672530115581300867746891309263413343319236828141) else (if Nat.blt k 47 then 19859949407361591143990527504889776980600993347210573858271661922726640286239681861445437404595239 else 45045078712496668128265772516392135601640670534154054747)))) else (if Nat.blt k 56 then (if Nat.blt k 52 then (if Nat.blt k 50 then (if Nat.blt k 49 then 118136158007065742831931225187665092591693 else 149004310786843328149854281005845829745845762686135396917006231) else (if Nat.blt k 51 then 45325545142608631456432680845669278609493356511 else 3717568480813873736046627038184067062632133537678552921735079)) else (if Nat.blt k 54 then (if Nat.blt k 53 then 308529751592788739944658315048236083960194633409957957357739 else 9704543897851801938890824330778274936004495266742547) else (if Nat.blt k 55 then 23221026331338119265793897084499861932611377063320927532362525528273 else 14306870012778947703430918630732421696750862419))) else (if Nat.blt k 60 then (if Nat.blt k 58 then (if Nat.blt k 57 then 56121415964531058605453855056658211057531637 else 2463859512030661627593914726523050883770635925063236294215159948163633) else (if Nat.blt k 59 then 2106202898165521426242792574418058840461618286993314728720750750022575591 else 1151563036213444231099851197482912297008823511493277076444383)) else (if Nat.blt k 62 then (if Nat.blt k 61 then 126301015330334996645094006406040098562678493461429663573 else 35585705411001415679938328863037747002646244853862156986145375850692609) else (if Nat.blt k 63 then 150839271600331607558245039438278534977501881975452691 else 61196294154967561529552922157448319053548545130866533364277317137848836426649)))))) else (if Nat.blt k 96 then (if Nat.blt k 80 then (if Nat.blt k 72 then (if Nat.blt k 68 then (if Nat.blt k 66 then (if Nat.blt k 65 then 243165625092589134905911381308920067787 else 86040000082497881467761724464352402325872626691833744571) else (if Nat.blt k 67 then 529843578684847769405570876057957 else 2162414721232233011741638743386472306872797011406261962031)) else (if Nat.blt k 70 then (if Nat.blt k 69 then 52222924594512134071979922063860891591291445088829687 else 154716687832414098337270759182674545678890647802809) else (if Nat.blt k 71 then 37160512760701154174742896093486042917811 else 127057565710645181840395998431646045982692248512157))) else (if Nat.blt k 76 then (if Nat.blt k 74 then (if Nat.blt k 73 then 966306410807475095672956969795166201904702041061505273543098961523 else 10897761735576555254675165815605979853010760919225865247) else (if Nat.blt k 75 then 189010245767617778651080508782223996790382181790025364179731179 else 249294224992590417118463791652235256475978321)) else (if Nat.blt k 78 then (if Nat.blt k 77 then 3116772433423333488975778653657084911487669889776829234759041731 else 1574825039750044351813412890210066768855383261625653929) else (if Nat.blt k 79 then 1731797582662378660817749539107180404912089279005875705863109174970627 else 17617550422438001519228301834301807119529217815263955824519227)))) else (if Nat.blt k 88 then (if Nat.blt k 84 then (if Nat.blt k 82 then (if Nat.blt k 81 then 8033483851737621618094847746151819225037772846947301381 else 24100952925708125337097095290718474505158963300647) else (if Nat.blt k 83 then 2425497236800110905188596225297429705050418925939008234755647 else 17550439042478377067058878349818184071)) else (if Nat.blt k 86 then (if Nat.blt k 85 then 86640004349331906433894173184397445169831 else 23763417635141426351123017897342328273450246889305262641) else (if Nat.blt k 87 then 59905097471211972680712742820975195657768287037 else 4336403343802573008802978885840359138773914867))) else (if Nat.blt k 92 then (if Nat.blt k 90 then (if Nat.blt k 89 then 3796529288896711674151943036285624483969853395751683 else 71394995510468511151486195156248050243238112105257411101160827) else (if Nat.blt k 91 then 1062345705802027564778239922405650563544631 else 3275219920380131388842552268286355597)) else (if Nat.blt k 94 then (if Nat.blt k 93 then 159555267275837511376039314916021225612417824141329930513788113850676014267 else 275814702402418038725414629249955282693006778589645034908448177) else (if Nat.blt k 95 then 2810234301590793553913661033511555067611360248572834474836900295461439 else 41556863340298457360209123420864062398684344711967867907923007933196143030165139))))) else (if Nat.blt k 112 then (if Nat.blt k 104 then (if Nat.blt k 100 then (if Nat.blt k 98 then (if Nat.blt k 97 then 486083381865765624537496874786874854870088104848304081469969977 else 324135067766943502581079378706118089273971678049705648522045783853649) else (if Nat.blt k 99 then 4972987303091962798753121690056358670276721705645734936337 else 1320815451014651959450150214855571390739071362961087055054502157043)) else (if Nat.blt k 102 then (if Nat.blt k 101 then 5244575742513442935354193762464302952494417407469 else 144170250172627494907147072392696830584815902009550983715520156293917) else (if Nat.blt k 103 then 12414724884258475221359950409337741349495174558022322846234509 else 1875121138389108329058537698965741187380745864555808595638970818135836937220643))) else (if Nat.blt k 108 then (if Nat.blt k 106 then (if Nat.blt k 105 then 239575300948627728300412637326211418433421 else 10834631140298739460427843334500682416234357820395711513062910808205018100495979881) else (if Nat.blt k 107 then 55754471429947838454114028752207320326890454351873912899687716663804950187461 else 3773642066511645231493199415504439030501491117815508577459784478530038723)) else (if Nat.blt k 110 then (if Nat.blt k 109 then 128146142429210972663043899722580660607808465353798289995506883346583 else 1315915226271361472928466807243242081854249860531911041995976292258925542964231) else (if Nat.blt k 111 then 3556649638530459759237848398836296416895064895296436877760599 else 3404841992616598976784669102447833415315546087753208010017053097)))) else (if Nat.blt k 120 then (if Nat.blt k 116 then (if Nat.blt k 114 then (if Nat.blt k 113 then 796892514840359755371254381986225609202325313660280347 else 9896009642494836551614122019875251682260775931979450224356504661) else (if Nat.blt k 115 then 18628880566402375585954580814182708723496024389 else 2938002855611995340040380333546312065500678601575715139)) else (if Nat.blt k 118 then (if Nat.blt k 117 then 3963051460061420612714449883056378247597 else 94205948938719403267960385471590120555681084647199525654841334395747101466069895443) else (if Nat.blt k 119 then 5921780335126677651590977754341 else 9569137044772603871764423650574433079913902553))) else (if Nat.blt k 124 then (if Nat.blt k 122 then (if Nat.blt k 121 then 124496035674389947390707216750062062957153283582178949 else 1863077538149033564515244224226523573641710677749234216863493) else (if Nat.blt k 123 then 58697396102264477143281735548563553336762859095426554483811 else 34544342311628595311185600759555273394973309602819)) else (if Nat.blt k 126 then (if Nat.blt k 125 then 37887221864126597910698295788446892252755886248831 else 2236160223619180332984701094171642482581796750904052122136231) else (if Nat.blt k 127 then 107106031103714444266092637580046513202616907624450826493903 else 169640678195765880238761539580111861059374041727044011294579136837240427246585279))))))) else (if Nat.blt k 192 then (if Nat.blt k 160 then (if Nat.blt k 144 then (if Nat.blt k 136 then (if Nat.blt k 132 then (if Nat.blt k 130 then (if Nat.blt k 129 then 896899307751468669697523729662490879086382167628881312936979939995193 else 15805443141783336631166369033843848138937265171956169224091974791875942714413) else (if Nat.blt k 131 then 202043187477702133526082222224484002812145066165917997 else 3473511880190317043166606955654657939712878745725728140791)) else (if Nat.blt k 134 then (if Nat.blt k 133 then 88296928763691427201217649557968870941205229067572217726381299377457 else 1869285966458644786677171982923977609453) else (if Nat.blt k 135 then 11298027108648294375243584747738565265524565117 else 8776929194476817348798938545060403))) else (if Nat.blt k 140 then (if Nat.blt k 138 then (if Nat.blt k 137 then 1878274449322215689097070621 else 64639335880456437228416080792372416386310547361) else (if Nat.blt k 139 then 27336124402813014576106610872896683154512049070072758556797908247957160980388477 else 7686222065366582618767507832970095783579982955234446479901999205690718411)) else (if Nat.blt k 142 then (if Nat.blt k 141 then 1630677616281565669289489532406933631712151381939 else 25238464137322212949296529753629030727973500257359786443107428574692193055404838693) else (if Nat.blt k 143 then 244485821573962668018717958666613857137310526511494831319484775318202593233735437799 else 23496473034038776454156816323561513123840943)))) else (if Nat.blt k 152 then (if Nat.blt k 148 then (if Nat.blt k 146 then (if Nat.blt k 145 then 32501157849459492276292589822338760914153649126723 else 4598055937479407405004588529569484274859894791332528004914135111) else (if Nat.blt k 147 then 3149504949762917527169589758759468089234191974375858166083 else 15927868601853793248513434369080569935913837997111)) else (if Nat.blt k 150 then (if Nat.blt k 149 then 165769726484398426217255012560120658712574825659952513607423440584383399253583753 else 253089050653891011498476837171880994241) else (if Nat.blt k 151 then 1197640093749311241278689767655722939651880727375648383964100859 else 126442339844879283324840253934466566269043620826356452389235641438680920721))) else (if Nat.blt k 156 then (if Nat.blt k 154 then (if Nat.blt k 153 then 29561794821779551584983879835414064406578512398467 else 5121969556449430305366888943650576484851937180681661) else (if Nat.blt k 155 then 2442393296177073042955679852734559121134385011286293806741 else 54847918980610906472906227060538082284480454622155565907)) else (if Nat.blt k 158 then (if Nat.blt k 157 then 212534078848222047540848772727945813040973573547965261273984104992155583604453441 else 2580532870132700273728279117121781953971431056040053574643887851) else (if Nat.blt k 159 then 3314851819853337304237537710633348929433206204449888609 else 87267372822672208861701892233322141207761655672739739641))))) else (if Nat.blt k 176 then (if Nat.blt k 168 then (if Nat.blt k 164 then (if Nat.blt k 162 then (if Nat.blt k 161 then 45186620277734946123909636842306033712757258687 else 1319008474250362888749538057515762867402155625707) else (if Nat.blt k 163 then 7358340688172556345267077501664340642620798223878885780294172698209 else 1301939631936388101581505878970019731022302090253154474208073849282825852067)) else (if Nat.blt k 166 then (if Nat.blt k 165 then 32874572053953102084822128640720262793475558895555837 else 71428256141282592620643203701652268921289713922090365529) else (if Nat.blt k 167 then 499495580149618026209712008361423670424424012066700275201165682655426559877 else 1897536403970378849921127496417693826569051070237947087))) else (if Nat.blt k 172 then (if Nat.blt k 170 then (if Nat.blt k 169 then 2032415756205816693168366670089722991468574505408604161 else 1362429101166541797600788620609765698921311) else (if Nat.blt k 171 then 5249500367960327654106597844970089854812114335116799 else 2907041917360577117788161111448632358110790868861)) else (if Nat.blt k 174 then (if Nat.blt k 173 then 23405080677908166397399097055662357 else 1183693099740856921281217162194025204365209849) else (if Nat.blt k 175 then 64372623856668288007418924589421217132235373630864042258720264874808127 else 27589946991377789609155297331)))) else (if Nat.blt k 184 then (if Nat.blt k 180 then (if Nat.blt k 178 then (if Nat.blt k 177 then 1403017748338627920573301562883092980779600351229 else 426023215233068148538240096741410088945940083204768612673223744519619346593) else (if Nat.blt k 179 then 2058945997924680110283379718891665119214155637 else 9956169619790664766321852198230808703541919)) else (if Nat.blt k 182 then (if Nat.blt k 181 then 168207233282606679440606299735351506831860800429 else 2280809270754520369021693414394767872180831696539) else (if Nat.blt k 183 then 133549782630340783354315588502190986267325633061 else 1833751969616559273059044600069628807951711352775124330792376795353))) else (if Nat.blt k 188 then (if Nat.blt k 186 then (if Nat.blt k 185 then 50711692539852185448492917 else 3172449458078401045280733721648180588919597352995966249283097397681) else (if Nat.blt k 187 then 8234799280161711247378292963777420804116673884706647 else 187784579355924641142762012287583345278621)) else (if Nat.blt k 190 then (if Nat.blt k 189 then 7423559115912367598802228440474467307390270543013188591827 else 348136295617135400145023618004737356990859) else (if Nat.blt k 191 then 1658194881472448362317561100068677883341552686621 else 137517483990173407067960785802991678721028606642687635531203278858092382761)))))) else (if Nat.blt k 224 then (if Nat.blt k 208 then (if Nat.blt k 200 then (if Nat.blt k 196 then (if Nat.blt k 194 then (if Nat.blt k 193 then 425768445168819047369480617922799806594134488322388752915569138218982599 else 711646173053316976595889280175872563809934142210242052052111789) else (if Nat.blt k 195 then 633608632263781713786498561404552558255963325779012565884388103528687951252853431511830551202029427 else 1774514317440687099317106101032434504204028985087)) else (if Nat.blt k 198 then (if Nat.blt k 197 then 40497011680763380896824945495329 else 372601069336287426157848439547955917) else (if Nat.blt k 199 then 168521188178338753161045535258822591427149304712028420586228226915874934420813 else 9552562753978021843052787556137140212284386285600873008301503))) else (if Nat.blt k 204 then (if Nat.blt k 202 then (if Nat.blt k 201 then 4257822420334983213221810843 else 4975568691829605377947302188370337912175854815887653) else (if Nat.blt k 203 then 8997594665493927056553407131626421070344963806784953340624411 else 2978460249167380706694750387525211687526406687633425309)) else (if Nat.blt k 206 then (if Nat.blt k 205 then 564214784489702735459158389268704815422478503877899453219316870549411876413967 else 44745720814443339438263310713051199547027549) else (if Nat.blt k 207 then 3503653932595566527470324039250450207917866835128462479 else 114967897681441720920695549383094657)))) else (if Nat.blt k 216 then (if Nat.blt k 212 then (if Nat.blt k 210 then (if Nat.blt k 209 then 93011153113397287372074825658866083620622970134969803573 else 28479461302647154431043479909008484827389296952531951610859592779394429088143353828247) else (if Nat.blt k 211 then 1047021263383036762035579425065885566554025001274971214320298311888664546584819223 else 1281865864444089206536154780557339873296264680276753)) else (if Nat.blt k 214 then (if Nat.blt k 213 then 75784010135278369217089645172830265153 else 505588499909517571959386627841066318009720519741073828404221358859556478465470138081) else (if Nat.blt k 215 then 1763544032675334953390243307475797774421701250003645974000182745039234979018253821153 else 2914751747905064257691370729151470969413260594151567))) else (if Nat.blt k 220 then (if Nat.blt k 218 then (if Nat.blt k 217 then 21269476301613124147680379301072235247247998802402150759983879 else 30629680485627365511260910597908713) else (if Nat.blt k 219 then 105728843362761053873595400525680898806384721852711 else 3008198117452106065539212033511680968676770651919653640606269475118430687)) else (if Nat.blt k 222 then (if Nat.blt k 221 then 4440734295771514754069568987168386808265051531276627786622679821485788607896493 else 112745374821379624175880015338032756417873) else (if Nat.blt k 223 then 83763649633748835839271025062519961 else 4478655886020801770757700031903030939875293128814569))))) else (if Nat.blt k 240 then (if Nat.blt k 232 then (if Nat.blt k 228 then (if Nat.blt k 226 then (if Nat.blt k 225 then 167979542055368619551332895195696949197243676812749047128157124412746730675453 else 294098307439352086866095226167340862034418575321517106883720041) else (if Nat.blt k 227 then 37519453214821931 else 19690631948500610711267810337314023638924585272167)) else (if Nat.blt k 230 then (if Nat.blt k 229 then 62447537612028199176807929780077511394646401393388783 else 86254307661009741157123458230312734397622444899573779) else (if Nat.blt k 231 then 23538152275173143587401275760913491252642418015609 else 749378998422669758327893641157756714719097310312472617))) else (if Nat.blt k 236 then (if Nat.blt k 234 then (if Nat.blt k 233 then 946497432063656130170172502660941807963764881982063 else 30752971853339094388014372518773266650851668889) else (if Nat.blt k 235 then 90961701255796426283412047459832309924388173716410042642081030728881 else 143790381365337805047653065348777551658249870388105122460702547856272408817)) else (if Nat.blt k 238 then (if Nat.blt k 237 then 306000299092481512522469602165104686006663675783951 else 24993430777984476902010832871153893555144993460709926502038577631936700204733747587117) else (if Nat.blt k 239 then 1196990365864974880065929407572239103256546635388153946193947 else 13875472585972912183266937789480935665047)))) else (if Nat.blt k 248 then (if Nat.blt k 244 then (if Nat.blt k 242 then (if Nat.blt k 241 then 477443028429463633084592484925148467971710885343056703274462079 else 85197841347931333597405504827060763376451387117537403380867263081) else (if Nat.blt k 243 then 190820672914286266713871602469176550819768947180553354765211 else 135800720396621815082771434468812434843625652965132377039)) else (if Nat.blt k 246 then (if Nat.blt k 245 then 25670862357618951043820187804871754818210159792934106911758163533 else 1397908787217194220089574714986758629873798259) else (if Nat.blt k 247 then 1073927549216775129563050781857448140097153349468840736356482487577 else 117060056637652031098579530189420710431060688749))) else (if Nat.blt k 252 then (if Nat.blt k 250 then (if Nat.blt k 249 then 830200287677947671121352135810368300589177960882838953833 else 131873213428956118231812780461235279813896579) else (if Nat.blt k 251 then 2973872604354425033344584259011299 else 75340948804076384646276648740299973394314161162908132337477679)) else (if Nat.blt k 254 then (if Nat.blt k 253 then 4234744024760923252195828494200024174015250845701934203935697120331 else 3739429483313646816328583271183712616047940431692496454532814346619436679) else (if Nat.blt k 255 then 855176832623503968718593114511108575563942530680640777182365560595913453633628196894231231 else (if Nat.blt k 256 then 60524728710893133588993353928364745994230801896916070328448485997 else 676274040594847)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def witness (q : ℕ) : ℕ := bucket (q % 257)
end G12

namespace G13
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe mem_subProdsLe)
open G10 (memL memL_true beq_false_iff)
open G12 (witness)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def rejected (X Y F : List ℕ) (N L q : ℕ) : Bool :=
  Nat.blt q N || Nat.ble L q || memL q X || memL q Y ||
    G11.factor witness F q

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rejected_implies {X Y F : List ℕ} {N L q : ℕ}
    (h : rejected X Y F N L q = true) :
    G1.rejected X Y (List.range L) N L q = true := by
  simp only [rejected, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, memL_true] at h
  rcases h with (((hN | hL) | hX) | hY) | hf
  · simp [G1.rejected, hN]
  · simp [G1.rejected, hL]
  · simp [G1.rejected, hX]
  · simp [G1.rejected, hY]
  · by_cases hqL : L ≤ q
    · simp [G1.rejected, hqL]
    · obtain ⟨d, hd1, hdq, hd⟩ := G11.factor_sound hf
      have hdL : d < L := hdq.trans (lt_of_not_ge hqL)
      have hfactor : (List.range L).any
          (fun f => decide (1 < f) && decide (f < q) && q % f == 0) = true :=
        List.any_eq_true.mpr ⟨d, List.mem_range.mpr hdL, by
          simp [hd1, hdq, Nat.mod_eq_zero_of_dvd hd]⟩
      simp only [G1.rejected, hfactor, Bool.or_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sharedWindow (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := opens X
  let S := succProd X
  (subProdsLe L O).all (fun d => Nat.beq d 1 ||
    (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      (List.range (Nat.log2 L + 1)).all (fun i => Nat.beq i 0 ||
        (O.all (fun c => !(Nat.beq ((2 ^ i * (3 ^ j * d)) % c) 0) ||
          Nat.ble (f c) (2 ^ i * (3 ^ j * d) - 1))) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_old_of_fast {X Y F : List ℕ} {N L : ℕ} {f : ℕ → ℕ}
    (h : sharedWindow X Y F N L f = true) :
    G1.sharedSourceWindowOk X Y (List.range L) N L f = true := by
  simp only [sharedWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Nat.ble_eq, Bool.not_eq_true', beq_false_iff] at h
  simp only [G1.sharedSourceWindowOk, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
  intro d hd
  rcases h d hd with he | hj
  · exact Or.inl he
  · right
    intro j hje
    rcases hj j hje with he | hi
    · exact Or.inl he
    · right
      intro i hie
      rcases hi i hie with hg | hr
      · exact Or.inl hg
      · exact Or.inr (rejected_implies hr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def threeWindow (X Y F : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (List.range 5).all (fun j => (List.range (Nat.log2 L + 1)).all (fun i =>
    Nat.beq i 0 || Nat.beq j 0 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rejected X Y F N L (2 ^ i * 3 ^ j - 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_old_of_fast {X Y F : List ℕ} {N L : ℕ}
    (h : threeWindow X Y F N L = true) :
    G1.threeWindowOk X Y (List.range L) N L = true := by
  simp only [threeWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [G1.threeWindowOk, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  intro j hj i hi
  rcases h j hj i hi with hg | hr
  · exact Or.inl hg
  · exact Or.inr (rejected_implies hr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityWindow (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (subProdsLe L (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      Nat.beq i 0 || Nat.beq d 1 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
        memL (2 ^ i * (3 ^ j * d) - 1) hs ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_old_of_fast (X Y F hs : List ℕ) (N L : ℕ)
    (hpos : ∀ c ∈ opens X, 1 ≤ c) (h : capacityWindow X Y F hs N L = true) :
    G1.capacityWindowOk X Y (List.range L) hs N L = true := by
  simp only [capacityWindow, List.all_eq_true] at h
  simp only [G1.capacityWindowOk, List.all_eq_true]
  intro d hd j hj i hi
  by_cases hdL : d ≤ L
  · have hh := h d (mem_subProdsLe L (opens X) hpos d hd hdL) j hj i hi
    simp only [Bool.or_eq_true, Nat.beq_eq, memL_true] at hh
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases hh with hg | hr
    · exact Or.inl hg
    · exact Or.inr (rejected_implies hr)
  · by_cases hi0 : i = 0
    · simp [hi0]
    · have hi1 : 1 ≤ i := by omega
      have hpow : 2 ≤ 2 ^ i := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1
      have hthree : 1 ≤ 3 ^ j := by
        have : 0 < (3 : ℕ) ^ j := by positivity
        omega
      have hmul : 2 * d ≤ 2 ^ i * (3 ^ j * d) := by
        have hh := Nat.mul_le_mul_right d (Nat.mul_le_mul hpow hthree)
        simpa only [mul_one, mul_assoc] using hh
      have hLq : L ≤ 2 ^ i * (3 ^ j * d) - 1 := by omega
      have hr : G1.rejected X Y (List.range L) N L
          (2 ^ i * (3 ^ j * d) - 1) = true := by
        simp [G1.rejected, hLq]
      simp only [hr, Bool.or_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : f c < 2 * c * N) (hu : f c ≤ L)
    (hcheck : sharedWindow X Y F N L f = true) : f c ≤ p :=
  G1.shared_source_bound C f h hp hpX hc hc3 hd hr hu
    (shared_old_of_fast hcheck)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : 3 ∣ p + 1)
    (hpure : ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3)
    (hcheck : threeWindow X Y F N L = true) : L ≤ p :=
  G1.three_bound C h hp hpX hp3 hpure
    (three_old_of_fast hcheck)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_cover {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : L < 2 * c * N) (hpL : p < L)
    (hcheck : capacityWindow X Y F hs N L = true) : p ∈ hs :=
  G1.capacity_cover C h hp hpX hc hc3 hd hr hpL
    (capacity_old_of_fast X Y F hs N L
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1.pos) hcheck)

end G13

namespace G14
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe)
open G10 (memL memL_true beq_false_iff)
open G12 (witness)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def rowAll (N L w : ℕ) (g : ℕ → Bool) : Bool :=
  let lo := Nat.log2 (N / w) + 1
  let hi := Nat.log2 (L / w) + 1
  (List.range (hi - lo)).all (fun k => g (2 ^ (k + lo) * w - 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem exponent_bounds {N L w i : ℕ} (hN : 0 < N) (hi : 0 < i)
    (hlo : N ≤ 2 ^ i * w - 1) (hhi : 2 ^ i * w - 1 < L) :
    Nat.log2 (N / w) + 1 ≤ i ∧ i < Nat.log2 (L / w) + 1 := by
  have hw : 0 < w := by
    by_contra hh
    have : w = 0 := by omega
    simp only [this, mul_zero, Nat.zero_sub] at hlo
    omega
  have hpow : 0 < (2 : ℕ) ^ i := by positivity
  have hdivlo : N / w < 2 ^ i :=
    (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  have hdivhi : 2 ^ i ≤ L / w :=
    (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hquot : L / w ≠ 0 := by omega
  have hibound := (Nat.le_log2 hquot).mpr hdivhi
  refine ⟨?_, by omega⟩
  by_cases hz : N / w = 0
  · simp only [hz, Nat.log2_zero]
    omega
  · have hlog := Nat.log2_self_le hz
    by_contra hh
    have hle : i ≤ Nat.log2 (N / w) := by omega
    have hp := Nat.pow_le_pow_right (by norm_num : 0 < 2) hle
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rowAll_true {N L w i : ℕ} {g : ℕ → Bool}
    (hN : 0 < N) (hi : 0 < i)
    (hlo : N ≤ 2 ^ i * w - 1) (hhi : 2 ^ i * w - 1 < L)
    (h : rowAll N L w g = true) : g (2 ^ i * w - 1) = true := by
  obtain ⟨hil, hih⟩ := exponent_bounds hN hi hlo hhi
  have hk : i - (Nat.log2 (N / w) + 1) <
      (Nat.log2 (L / w) + 1) - (Nat.log2 (N / w) + 1) := by omega
  have hh := List.all_eq_true.mp h _ (List.mem_range.mpr hk)
  simpa only [Nat.sub_add_cancel hil] using hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def skips (X Y : List ℕ) (N L q : ℕ) : Bool :=
  Nat.blt q N || Nat.ble L q || memL q X || memL q Y

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem skips_hash {X Y F : List ℕ} {N L q : ℕ}
    (h : skips X Y N L q = true) :
    G13.rejected X Y F N L q = true := by
  change (skips X Y N L q || G11.factor witness F q) = true
  simp only [h, Bool.true_or]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem factor_hash {X Y F : List ℕ} {N L q : ℕ}
    (h : G11.factor witness F q = true) :
    G13.rejected X Y F N L q = true := by
  simp only [G13.rejected, h, Bool.or_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem below_hash {X Y F : List ℕ} {N L q : ℕ} (h : q < N) :
    G13.rejected X Y F N L q = true := by
  apply skips_hash
  simp only [skips, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
  exact Or.inl (Or.inl (Or.inl h))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem above_hash {X Y F : List ℕ} {N L q : ℕ} (h : L ≤ q) :
    G13.rejected X Y F N L q = true := by
  apply skips_hash
  simp only [skips, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
  exact Or.inl (Or.inl (Or.inr h))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sharedWindow (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := opens X
  let S := succProd X
  (subProdsLe L O).all (fun d => Nat.beq d 1 ||
    (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rowAll N L (3 ^ j * d) (fun q => skips X Y N L q ||
        O.all (fun c => !(Nat.beq ((q + 1) % c) 0) || Nat.ble (f c) q) ||
        G11.factor witness F q)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_hash_of_bounded {X Y F : List ℕ} {N L : ℕ} {f : ℕ → ℕ}
    (hN : 0 < N) (h : sharedWindow X Y F N L f = true) :
    G13.sharedWindow X Y F N L f = true := by
  simp only [sharedWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [G13.sharedWindow, List.all_eq_true,
    Bool.or_eq_true, Nat.beq_eq]
  intro d hd
  rcases h d hd with hd1 | hj
  · exact Or.inl hd1
  · right
    intro j hjmem
    rcases hj j hjmem with hj0 | hrow
    · exact Or.inl hj0
    · right
      intro i _
      by_cases hi0 : i = 0
      · exact Or.inl (Or.inl hi0)
      let q := 2 ^ i * (3 ^ j * d) - 1
      by_cases hql : q < N
      · exact Or.inr (below_hash hql)
      by_cases hqh : L ≤ q
      · exact Or.inr (above_hash hqh)
      have hh := rowAll_true hN (by omega : 0 < i) (by omega : N ≤ q)
        (by omega : q < L) hrow
      simp only [Bool.or_eq_true, List.all_eq_true] at hh
      rcases hh with (hskip | hsources) | hfactor
      · exact Or.inr (skips_hash hskip)
      · left; right
        have hqeq : 2 ^ i * (3 ^ j * d) - 1 + 1 = 2 ^ i * (3 ^ j * d) := by
          dsimp only [q] at hql
          omega
        simpa only [hqeq] using hsources
      · exact Or.inr (factor_hash hfactor)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def threeWindow (X Y F : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (List.range 5).all (fun j => Nat.beq j 0 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
    rowAll N L (3 ^ j) (G13.rejected X Y F N L))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_hash_of_bounded {X Y F : List ℕ} {N L : ℕ}
    (hN : 0 < N) (h : threeWindow X Y F N L = true) :
    G13.threeWindow X Y F N L = true := by
  simp only [threeWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [G13.threeWindow, List.all_eq_true,
    Bool.or_eq_true, Nat.beq_eq]
  intro j hj i _
  rcases h j hj with (hj0 | hledger) | hrow
  · exact Or.inl (Or.inl (Or.inr hj0))
  · exact Or.inl (Or.inr hledger)
  · by_cases hi0 : i = 0
    · exact Or.inl (Or.inl (Or.inl hi0))
    let q := 2 ^ i * 3 ^ j - 1
    by_cases hql : q < N
    · exact Or.inr (below_hash hql)
    by_cases hqh : L ≤ q
    · exact Or.inr (above_hash hqh)
    exact Or.inr (rowAll_true hN (by omega : 0 < i) (by omega : N ≤ q)
      (by omega : q < L) hrow)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityWindow (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (subProdsLe L (opens X)).all (fun d => Nat.beq d 1 ||
    (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rowAll N L (3 ^ j * d) (fun q => memL q hs ||
        G13.rejected X Y F N L q)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_hash_of_bounded {X Y F hs : List ℕ} {N L : ℕ}
    (hN : 0 < N) (h : capacityWindow X Y F hs N L = true) :
    G13.capacityWindow X Y F hs N L = true := by
  simp only [capacityWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [G13.capacityWindow, List.all_eq_true,
    Bool.or_eq_true, Nat.beq_eq]
  intro d hd j hj i _
  rcases h d hd with hd1 | hjall
  · exact Or.inl (Or.inl (Or.inl (Or.inr hd1)))
  rcases hjall j hj with hledger | hrow
  · exact Or.inl (Or.inl (Or.inr hledger))
  by_cases hi0 : i = 0
  · exact Or.inl (Or.inl (Or.inl (Or.inl hi0)))
  let q := 2 ^ i * (3 ^ j * d) - 1
  by_cases hql : q < N
  · exact Or.inr (below_hash hql)
  by_cases hqh : L ≤ q
  · exact Or.inr (above_hash hqh)
  have hh := rowAll_true hN (by omega : 0 < i) (by omega : N ≤ q)
    (by omega : q < L) hrow
  rcases Bool.or_eq_true_iff.mp hh with hmem | hr
  · exact Or.inl (Or.inr hmem)
  · exact Or.inr hr

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : f c < 2 * c * N) (hu : f c ≤ L)
    (hN : 0 < N) (hcheck : sharedWindow X Y F N L f = true) : f c ≤ p :=
  G13.shared_source_bound C f h hp hpX hc hc3 hd hr hu
    (shared_hash_of_bounded hN hcheck)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : 3 ∣ p + 1)
    (hpure : ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3)
    (hN : 0 < N) (hcheck : threeWindow X Y F N L = true) : L ≤ p :=
  G13.three_bound C h hp hpX hp3 hpure
    (three_hash_of_bounded hN hcheck)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_cover {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : L < 2 * c * N) (hpL : p < L)
    (hN : 0 < N) (hcheck : capacityWindow X Y F hs N L = true) : p ∈ hs :=
  G13.capacity_cover C h hp hpX hc hc3 hd hr hpL
    (capacity_hash_of_bounded hN hcheck)

end G14

namespace G15
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe)
open G10 (memL)
open G12 (witness)
open G14 (skips)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def withNat (q : ℕ) (f : ℕ → Bool) : Bool :=
  match q with
  | 0 => f 0
  | n + 1 => f (n + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem withNat_eq (q : ℕ) (f : ℕ → Bool) : withNat q f = f q := by
  cases q <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def rowAll (N L w : ℕ) (g : ℕ → Bool) : Bool :=
  G14.rowAll N L w (fun q => withNat q g)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rowAll_eq (N L w : ℕ) (g : ℕ → Bool) :
    rowAll N L w g = G14.rowAll N L w g := by
  have he : (fun q => withNat q g) = g := funext (fun q => withNat_eq q g)
  rw [rowAll, he]

end G15

namespace G16
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe)
open G10 (memL memL_true)
open G12 (witness)
open G15 (rowAll)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def base : List ℕ := [3,31,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def baseOk (Y : List ℕ) : Bool := base.all (fun q => memL q Y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem baseOk_sound {Y : List ℕ} (h : baseOk Y = true) :
    ∀ q ∈ base, q ∈ Y := by
  intro q hq
  exact (memL_true q Y).mp (List.all_eq_true.mp h q hq)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def skips (X Y : List ℕ) (N L q : ℕ) : Bool :=
  Nat.blt q N || Nat.ble L q ||
    (Nat.beq q N && (memL N X || memL N Y)) || memL q base

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem skips_sound {X Y : List ℕ} {N L q : ℕ}
    (hb : baseOk Y = true) (h : skips X Y N L q = true) :
    G14.skips X Y N L q = true := by
  simp only [skips, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
    Nat.ble_eq, Nat.beq_eq, memL_true] at h
  simp only [G14.skips, Bool.or_eq_true,
    Nat.blt_eq, Nat.ble_eq, memL_true]
  rcases h with ((hlo | hhi) | ⟨he, hm⟩) | hbase
  · exact Or.inl (Or.inl (Or.inl hlo))
  · exact Or.inl (Or.inl (Or.inr hhi))
  · subst q
    rcases hm with hx | hy
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hy
  · exact Or.inr (baseOk_sound hb q hbase)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def rejected (X Y F : List ℕ) (N L q : ℕ) : Bool :=
  skips X Y N L q || G11.factor witness F q

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rejected_sound {X Y F : List ℕ} {N L q : ℕ}
    (hb : baseOk Y = true) (h : rejected X Y F N L q = true) :
    G13.rejected X Y F N L q = true := by
  rcases Bool.or_eq_true_iff.mp h with hs | hf
  · exact G14.skips_hash (skips_sound hb hs)
  · exact G14.factor_hash hf

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rowAll_mono {N L w : ℕ} {g h : ℕ → Bool}
    (himp : ∀ q, g q = true → h q = true)
    (hg : rowAll N L w g = true) :
    G14.rowAll N L w h = true := by
  rw [G15.rowAll_eq] at hg
  apply List.all_eq_true.mpr
  intro k hk
  exact himp _ (List.all_eq_true.mp hg k hk)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sharedWindow (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  baseOk Y &&
  (let O := opens X
   let S := succProd X
   (subProdsLe L O).all (fun d => Nat.beq d 1 ||
     (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
       rowAll N L (3 ^ j * d) (fun q => skips X Y N L q ||
         O.all (fun c => !(Nat.beq ((q + 1) % c) 0) || Nat.ble (f c) q) ||
         G11.factor witness F q))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_interval {X Y F : List ℕ} {N L : ℕ} {f : ℕ → ℕ}
    (h : sharedWindow X Y F N L f = true) :
    G14.sharedWindow X Y F N L f = true := by
  have hh := h
  simp only [sharedWindow, Bool.and_eq_true] at hh
  obtain ⟨hb, hh⟩ := hh
  simp only [G14.sharedWindow, List.all_eq_true, Bool.or_eq_true]
  simp only [List.all_eq_true, Bool.or_eq_true] at hh
  intro d hd
  rcases hh d hd with hd1 | hj
  · exact Or.inl hd1
  · right
    intro j hjmem
    rcases hj j hjmem with hledger | hrow
    · exact Or.inl hledger
    · right
      apply rowAll_mono (hg := hrow)
      intro q hq
      simp only [Bool.or_eq_true] at hq ⊢
      rcases hq with (hs | ho) | hf
      · exact Or.inl (Or.inl (skips_sound hb hs))
      · exact Or.inl (Or.inr ho)
      · exact Or.inr hf

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
abbrev threeWindow := G14.threeWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityWindow (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  baseOk Y &&
  (let S := succProd X
   (subProdsLe L (opens X)).all (fun d => Nat.beq d 1 ||
     (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
       rowAll N L (3 ^ j * d) (fun q => memL q hs || rejected X Y F N L q))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_interval {X Y F hs : List ℕ} {N L : ℕ}
    (h : capacityWindow X Y F hs N L = true) :
    G14.capacityWindow X Y F hs N L = true := by
  have hh := h
  simp only [capacityWindow, Bool.and_eq_true] at hh
  obtain ⟨hb, hh⟩ := hh
  simp only [G14.capacityWindow, List.all_eq_true, Bool.or_eq_true]
  simp only [List.all_eq_true, Bool.or_eq_true] at hh
  intro d hd
  rcases hh d hd with hd1 | hj
  · exact Or.inl hd1
  · right
    intro j hjmem
    rcases hj j hjmem with hledger | hrow
    · exact Or.inl hledger
    · right
      apply rowAll_mono (hg := hrow)
      intro q hq
      simp only [Bool.or_eq_true] at hq ⊢
      rcases hq with hm | hr
      · exact Or.inl hm
      · exact Or.inr (rejected_sound hb hr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : f c < 2 * c * N) (hu : f c ≤ L)
    (hN : 0 < N) (hcheck : sharedWindow X Y F N L f = true) : f c ≤ p :=
  G14.shared_source_bound C f h hp hpX hc hc3 hd hr hu hN
    (shared_interval hcheck)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : 3 ∣ p + 1)
    (hpure : ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3)
    (hN : 0 < N) (hcheck : threeWindow X Y F N L = true) : L ≤ p :=
  G14.three_bound C h hp hpX hp3 hpure hN hcheck

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_cover {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : L < 2 * c * N) (hpL : p < L)
    (hN : 0 < N) (hcheck : capacityWindow X Y F hs N L = true) : p ∈ hs :=
  G14.capacity_cover C h hp hpX hc hc3 hd hr hpL hN
    (capacity_interval hcheck)

end G16

namespace G17
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd ledgerLeft)
open G6 (β mersenneTail individual_tail capacity_tail)
open G4 (gamma)
open G9
open G3 (survivors cutoff survivor_ge)
open G16
open G8 (sourceFloor sourceLimit chargedFloor)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def mersenneNum (X Y : List ℕ) (N : ℕ) : ℕ :=
  (∏ q ∈ survivors X Y N, (q + 1)) * (cutoff + 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def mersenneDen (X Y : List ℕ) (N : ℕ) : ℕ :=
  (∏ q ∈ survivors X Y N, (q - 1)) * (cutoff - 3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mersenne_den_pos (X Y : List ℕ) (N : ℕ) : 0 < mersenneDen X Y N := by
  apply Nat.mul_pos
  · apply Finset.prod_pos
    intro q hq
    have := survivor_ge hq
    omega
  · norm_num [cutoff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mersenne_ratio (X Y : List ℕ) (N : ℕ) :
    mersenneTail X Y N = (mersenneNum X Y N : ℚ) / (mersenneDen X Y N : ℚ) := by
  have hcut : 3 ≤ cutoff := by norm_num [cutoff]
  rw [mersenneTail, beta_prod (survivors X Y N) (fun q => q)
    (fun q hq => by have := survivor_ge hq; omega)]
  simp only [mersenneNum, mersenneDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hcut, Nat.cast_ofNat]
  rw [div_mul_div_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def tailNum (X Y : List ℕ) (N J u : ℕ) : ℕ :=
  u * (2 * (J + 1)) ^ ledgerLeft X * mersenneNum X Y N
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def tailDen (X Y : List ℕ) (N J v : ℕ) : ℕ :=
  v * (2 * J - 1) ^ ledgerLeft X * mersenneDen X Y N

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem tail_ratio (X Y : List ℕ) (N J u v : ℕ) (hJ : 2 ≤ J) :
    ((u : ℚ) / v) * gamma J ^ ledgerLeft X * mersenneTail X Y N =
      (tailNum X Y N J u : ℚ) / (tailDen X Y N J v : ℚ) := by
  rw [gamma_cast hJ, mersenne_ratio, div_pow, div_mul_div_comm, div_mul_div_comm]
  simp only [tailNum, tailDen, Nat.cast_mul, Nat.cast_pow]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def gapOk (X Y : List ℕ) (N J u v : ℕ) : Bool :=
  Nat.blt ((2 ^ 128 + 1) * 256 * succProd X * tailNum X Y N J u)
    (2 * 2 ^ 128 * 243 * X.prod * tailDen X Y N J v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gap_of_check {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N J u v : ℕ} (h : St P X Y N)
    (hJ : 2 ≤ J) (hv : 0 < v) (hg : gapOk X Y N J u v = true) :
    (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      (((u : ℚ) / v) * gamma J ^ ledgerLeft X * mersenneTail X Y N) < 2 := by
  have hPi : 0 < X.prod := List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  have hJpos : 0 < 2 * J - 1 := by omega
  have hden : 0 < tailDen X Y N J v := by
    unfold tailDen
    exact Nat.mul_pos (Nat.mul_pos hv (pow_pos hJpos _)) (mersenne_den_pos X Y N)
  have hh := gap_of_nat (k := 128) (a := 256) (b := 243)
    (by norm_num) hPi hden (Nat.blt_eq.mp hg)
  rw [← tail_ratio X Y N J u v hJ] at hh
  exact hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def individualNum (X : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ c ∈ (opens X).toFinset, (f c + 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def individualDen (X : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ c ∈ (opens X).toFinset, (f c - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def individualOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  Nat.ble 5 N && Nat.ble 2 J &&
    (opens X).all (fun c => Nat.ble 2 (f c) && Nat.blt (f c) (2 * c * N) && Nat.ble (f c) L) &&
    sharedWindow X Y F N L f && threeWindow X Y F N J &&
    gapOk X Y N J (individualNum X f) (individualDen X f)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem individualOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F codes : List ℕ} {N jcode : ℕ} (h : St P X Y N)
    (hcheck : individualOk X Y F N codes jcode = true) : False := by
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  simp only [individualOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hN, hJ⟩, hrooms⟩, hshared⟩, hthree⟩, hg⟩ := hcheck
  have hf : ∀ c ∈ (opens X).toFinset, 2 ≤ f c :=
    fun c hc => (hrooms c (List.mem_toFinset.mp hc)).1.1
  have hden : 0 < individualDen X f := positive_beta_den _ _ hf
  have hgap := gap_of_check C h hJ hden hg
  have hr : (∏ c ∈ (opens X).toFinset, β (f c)) =
      (individualNum X f : ℚ) / (individualDen X f : ℚ) := beta_prod _ _ hf
  rw [← hr] at hgap
  refine G7.ratio_contradiction C h ?_ hgap
  refine individual_tail C f h hN hJ (fun c hc => (hrooms c hc).1.1) ?_ ?_
  · intro q hq hqX c hc hc3 hd
    exact shared_source_bound C f h hq hqX hc hc3 hd
      (hrooms c hc).1.2 (hrooms c hc).2 (by omega) hshared
  · intro q hq hqX hq3 hpure
    exact three_bound C h hq hqX hq3 hpure (by omega) hthree

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityNum (X hs : List ℕ) (L : ℕ) : ℕ :=
  ((hs.take (opens X).length).map (fun q => q + 1)).prod *
    (L + 1) ^ ((opens X).length - hs.length)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityDen (X hs : List ℕ) (L : ℕ) : ℕ :=
  ((hs.take (opens X).length).map (fun q => q - 1)).prod *
    (L - 1) ^ ((opens X).length - hs.length)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_ratio (X hs : List ℕ) (L : ℕ) (hL : 2 ≤ L)
    (hpos : ∀ q ∈ hs, 2 ≤ q) :
    ((hs.take (opens X).length).map β).prod * β L ^ ((opens X).length - hs.length) =
      (capacityNum X hs L : ℚ) / (capacityDen X hs L : ℚ) := by
  rw [beta_list _ (fun q hq => hpos q (List.mem_of_mem_take hq)),
    beta_cast hL, div_pow, div_mul_div_comm]
  simp only [capacityNum, capacityDen, Nat.cast_mul, Nat.cast_pow]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityOk (X Y F : List ℕ) (N : ℕ) (offsets : List ℕ) (ldelta jcode : ℕ) : Bool :=
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  Nat.ble 5 N && Nat.ble 2 J && Nat.ble 2 L &&
    decide (hs.Pairwise (· < ·)) && hs.all (fun q => Nat.ble 2 q && Nat.blt q L) &&
    (opens X).all (fun c => Nat.blt L (2 * c * N)) &&
    capacityWindow X Y F hs N L && threeWindow X Y F N J &&
    gapOk X Y N J (capacityNum X hs L) (capacityDen X hs L)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacityOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F offsets : List ℕ} {N ldelta jcode : ℕ} (h : St P X Y N)
    (hcheck : capacityOk X Y F N offsets ldelta jcode = true) : False := by
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  simp only [capacityOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hJ⟩, hL⟩, hpw⟩, hpos⟩, hroom⟩, hcap⟩, hthree⟩, hg⟩ := hcheck
  have hpos' : ∀ q ∈ hs, 2 ≤ q := fun q hq => (hpos q hq).1
  have hden : 0 < capacityDen X hs L := by
    apply Nat.mul_pos
    · apply List.prod_pos
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have := hpos' p (List.mem_of_mem_take hp)
      omega
    · exact pow_pos (by omega : 0 < L - 1) _
  have hgap := gap_of_check C h hJ hden hg
  rw [← capacity_ratio X hs L hL hpos'] at hgap
  refine G7.ratio_contradiction C h ?_ hgap
  refine capacity_tail C h hN hJ hL hpw hpos ?_ ?_
  · intro q hq hqX _ hqL hsource
    obtain ⟨c, hc, hc3, hd⟩ := hsource
    exact capacity_cover C h hq hqX hc hc3 hd (hroom c hc) hqL (by omega) hcap
  · intro q hq hqX hq3 hpure
    exact three_bound C h hq hqX hq3 hpure (by omega) hthree

end G17

namespace G18
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd ledgerLeft incl excl)
open G17 (individualOk_false capacityOk_false)
open G11 (upOk up_kill)
open G12 (witness)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  G11.winOk witness X Y F N N'

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def subsetProduct : ℕ → List ℕ → ℕ
  | _, [] => 1
  | mask, q :: qs => (if mask % 2 = 1 then q else 1) * subsetProduct (mask / 2) qs

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def candidate (X : List ℕ) (code : ℕ) : ℕ :=
  let z := code - 1
  2 ^ (z % 128) * (3 ^ ((z / 128) % 5) * subsetProduct (z / 640) (opens X)) - 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def floorOffset (X : List ℕ) (N code : ℕ) : ℕ :=
  if code = 0 then 0 else candidate X code + 1 - N

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityLimit (X hs : List ℕ) (N : ℕ) : ℕ :=
  if hs.length = (opens X).length ∧ hs ≠ [] then hs.getLast! + 1
  else ((opens X).map (fun c => 2 * c * N - 1)).foldl min (4096 * N)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def individualOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  G17.individualOk X Y F N
    (codes.map (floorOffset X N)) (floorOffset X N jcode)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let hs := codes.map (candidate X)
  G17.capacityOk X Y F N (hs.map (fun q => q - N))
    (capacityLimit X hs N - N) (floorOffset X N jcode)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
inductive Certificate where
  | hole
  | u
  | l
  | w : ℕ → Certificate → Certificate
  | d : Certificate → Certificate
  | b : Certificate → Certificate → Certificate
  | t : List ℕ → ℕ → Certificate
  | c : List ℕ → ℕ → Certificate

open Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def check (F : List ℕ) (holes : List (List ℕ × List ℕ × ℕ)) : Certificate → List ℕ → List ℕ → ℕ → Bool
  | hole, X, Y, N => decide ((X,Y,N) ∈ holes)
  | u, X, _, _ => upOk X
  | l, _, _, _ => false
  | w next child, X, Y, N => winOk X Y F N next && check F holes child X Y next
  | d child, X, Y, N => winOk X Y F N (2 * N - 1) && check F holes child X Y (2 * N - 1)
  | b t1 t2, X, Y, N => decide (N ∉ X) && check F holes t1 (N :: X) Y N && check F holes t2 X (N :: Y) N
  | t codes jcode, X, Y, N => individualOk X Y F N codes jcode
  | c codes jcode, X, Y, N => capacityOk X Y F N codes jcode

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (F : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ (cert : Certificate) (X Y : List ℕ) (N : ℕ),
      check F holes cert X Y N = true → St P X Y N → False
  | hole, X, Y, N, h, hs => by
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using h) hs
  | u, _, _, _, h, hs => up_kill C hs (by simpa only [check] using h)
  | l, _, _, _, h, _ => by simp only [check, Bool.false_eq_true] at h
  | w code child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F holes hholes child X Y code h.2 (G11.extend witness C hs h.1)
  | d child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F holes hholes child X Y (2 * N - 1) h.2 (G11.extend witness C hs h.1)
  | b t1 t2, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F holes hholes t1 (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F holes hholes t2 X (N :: Y) N h.2 (excl hs hy)
  | t _ _, _, _, _, h, hs => individualOk_false C hs (by simpa only [check, individualOk] using h)
  | c _ _, _, _, _, h, hs => capacityOk_false C hs (by simpa only [check, capacityOk] using h)

end G18

namespace G18
open Erdos1052Sole3FiveOddCertificate (Ctx St)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
inductive CodeTree where
  | leaf : ℕ → CodeTree
  | branch : CodeTree → CodeTree → CodeTree

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def readCode : ℕ → CodeTree → ℕ → Option (ℕ × ℕ)
  | _, CodeTree.leaf value, bits => some (value, bits)
  | 0, CodeTree.branch _ _, _ => none
  | fuel + 1, CodeTree.branch left right, bits =>
      readCode fuel (if bits % 2 = 0 then left else right) (bits / 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def readCodes (book : CodeTree) : ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, bits => some ([], bits)
  | n + 1, bits => do
      let (value, rest) ← readCode 32 book bits
      let (values, final) ← readCodes book n rest
      return (value :: values, final)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def parse (book : CodeTree) : ℕ → ℕ → Option (Certificate × ℕ)
  | 0, _ => none
  | fuel + 1, bits => do
      let tag := bits % 8
      let rest := bits / 8
      if tag = 0 then return (Certificate.u, rest)
      else if tag = 1 then return (Certificate.l, rest)
      else if tag = 2 then
        let (code, rest) ← readCode 32 book rest
        let (child, rest) ← parse book fuel rest
        return (Certificate.w code child, rest)
      else if tag = 3 then
        let (child, rest) ← parse book fuel rest
        return (Certificate.d child, rest)
      else if tag = 4 then
        let (left, rest) ← parse book fuel rest
        let (right, rest) ← parse book fuel rest
        return (Certificate.b left right, rest)
      else if tag = 5 then
        let (codes, rest) ← readCodes book (rest % 32) (rest / 32)
        let (code, rest) ← readCode 32 book rest
        return (Certificate.t codes code, rest)
      else if tag = 6 then
        let (codes, rest) ← readCodes book (rest % 32) (rest / 32)
        let (code, rest) ← readCode 32 book rest
        return (Certificate.c codes code, rest)
      else return (Certificate.hole, rest)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def packedCheck (book : CodeTree) (fuel bits : ℕ) (F : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  match parse book fuel bits with
  | none => false
  | some (cert, rest) => (rest == 0) && check F holes cert X Y N

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem packed_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (book : CodeTree) (fuel bits : ℕ) (F : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (X Y : List ℕ) (N : ℕ)
    (hcheck : packedCheck book fuel bits F holes X Y N = true)
    (h : St P X Y N) : False := by
  cases hp : parse book fuel bits with
  | none => simp only [packedCheck, hp, Bool.false_eq_true] at hcheck
  | some value =>
      obtain ⟨cert, rest⟩ := value
      simp only [packedCheck, hp, Bool.and_eq_true] at hcheck
      exact sound C F holes hholes cert X Y N hcheck.2 h

end G18

namespace G18
open CodeTree
open Erdos1052Sole3FiveOddCertificate (Ctx St)
private abbrev cl : ℕ → CodeTree := leaf
private abbrev cb : CodeTree → CodeTree → CodeTree := branch
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def codebook : CodeTree := (cb (cb (cb (cb (cb (cb (cb (cl 25604) (cb (cb (cb (cl 21123) (cl 2565)) (cb (cl 3202) (cl 11743))) (cl 12806))) (cb (cl 30722) (cb (cl 51206) (cb (cb (cb (cl 5252) (cl 12807)) (cb (cl 20498) (cl 21128))) (cb (cb (cl 84483) (cl 1685503)) (cb (cl 3348481) (cl 38273023))))))) (cb (cb (cb (cb (cb (cb (cl 100646911) (cb (cl 3846) (cl 5766))) (cb (cb (cl 7591) (cl 15823)) (cb (cl 17923) (cl 25616)))) (cb (cb (cb (cl 32002) (cl 42245)) (cb (cl 76333) (cl 102405))) (cb (cb (cl 122896) (cl 196583)) (cb (cl 1127263) (cl 1606783))))) (cb (cb (cb (cb (cl 2607167) (cl 8096383)) (cb (cl 9355231) (cl 26788351))) (cb (cb (cl 32316733) (cl 49938431)) (cb (cb (cl 67) (cl 571)) (cb (cl 1645) (cl 3206))))) (cb (cb (cb (cb (cl 5767) (cl 9151)) (cb (cl 10378) (cl 18301))) (cb (cb (cl 20503) (cl 23485)) (cb (cl 33283) (cl 56827)))) (cb (cb (cb (cl 60727) (cl 61443)) (cb (cl 62722) (cl 64003))) (cb (cb (cl 71689) (cl 84490)) (cb (cl 126583) (cl 131063))))))) (cb (cb (cb (cb (cb (cb (cl 156971) (cl 283111)) (cb (cl 391711) (cl 487741))) (cb (cb (cl 962431) (cl 1132447)) (cb (cl 2097023) (cl 3636991)))) (cb (cb (cb (cl 5342431) (cl 5766463)) (cb (cl 8386571) (cl 12582873))) (cb (cb (cl 14546173) (cl 27257983)) (cb (cl 41945983) (cl 48201721))))) (cb (cb (cb (cb (cl 72555877) (cl 77416381)) (cb (cl 192390205) (cl 232783871))) (cb (cb (cl 335567863) (cl 411410431)) (cb (cl 769653313) (cl 2430205927)))) (cl 13183))) (cb (cl 786431) (cb (cl 41606) (cl 2569))))) (cb (cl 12802) (cb (cl 2574) (cb (cl 20490) (cb (cl 61456) (cl 1568767))))))) (cb (cb (cb (cb (cb (cb (cb (cl 12810) (cl 23170)) (cb (cl 25609) (cl 82562))) (cb (cl 46083) (cl 372871))) (cl 524221)) (cl 652)) (cb (cb (cl 67108351) (cb (cb (cl 12050431) (cl 2571)) (cl 61448))) (cb (cb (cb (cl 51205) (cl 71682)) (cb (cb (cl 127) (cl 1411)) (cb (cl 5260) (cl 30852)))) (cb (cb (cb (cl 92166) (cl 6749383)) (cb (cl 11184127) (cl 134216665))) (cb (cb (cb (cl 5250) (cl 5251)) (cb (cl 5259) (cl 7810))) (cb (cb (cl 12812) (cl 30738)) (cb (cl 30851) (cl 40984)))))))) (cb (cb (cb (cb (cb (cb (cb (cl 51332) (cl 87043)) (cb (cl 102404) (cl 102408))) (cb (cb (cl 23863711) (cl 100663097)) (cb (cl 2147466685) (cl 4537665631)))) (cb (cl 1412) (cl 5138))) (cl 46084)) (cb (cl 61446) (cb (cb (cl 42246) (cl 43523)) (cl 5762)))) (cb (cb (cb (cb (cl 2019967) (cb (cl 823) (cl 20486))) (cb (cb (cl 23047) (cl 43528)) (cb (cl 66562) (cl 92170)))) (cb (cb (cb (cl 94207) (cl 150343)) (cb (cl 1935781) (cl 9623293))) (cb (cl 6406) (cl 10262)))) (cb (cb (cb (cl 51212) (cl 4811263)) (cb (cb (cb (cb (cb (cb (cb (cl 2199006445567) (cl 2364629256823)) (cb (cl 2377368714751) (cl 3158550781951))) (cl 93)) (cl 23)) (cl 5137)) (cl 135)) (cl 30723))) (cb (cl 61452) (cb (cb (cl 2693) (cl 10251)) (cb (cl 23050) (cl 40974))))))))) (cb (cb (cb (cb (cl 4194271) (cb (cb (cb (cb (cl 62439127) (cb (cl 5253) (cl 10885))) (cb (cb (cl 11527) (cl 12241)) (cb (cl 20512) (cl 21890)))) (cb (cb (cb (cl 30850) (cl 30853)) (cb (cl 39551) (cl 60733))) (cb (cb (cl 71685) (cl 122884)) (cb (cl 143362) (cl 281887))))) (cb (cb (cb (cb (cl 3901951) (cl 4886663)) (cb (cl 9492991) (cl 13394173))) (cb (cb (cl 384826657) (cl 536866801)) (cb (cl 620677663) (cb (cl 37) (cl 257))))) (cb (cb (cb (cb (cl 1415) (cl 1418)) (cb (cl 2584) (cl 2699))) (cb (cb (cl 2700) (cl 3203)) (cb (cl 3843) (cl 5139)))) (cb (cb (cb (cl 6277) (cl 7694)) (cb (cl 10376) (cl 15241))) (cb (cb (cl 15495) (cl 20501)) (cb (cl 23171) (cl 25611)))))))) (cb (cb (cb (cb (cb (cb (cb (cl 35227) (cl 37585)) (cb (cl 40975) (cl 46211))) (cb (cb (cl 48961) (cl 61455)) (cb (cl 66564) (cl 71551)))) (cb (cb (cb (cl 82566) (cl 243871)) (cb (cl 286726) (cl 851863))) (cb (cb (cl 1127311) (cl 1398013)) (cb (cl 1924861) (cl 2926271))))) (cb (cb (cb (cb (cl 4226941) (cl 4431805)) (cb (cl 4813531) (cl 6697081))) (cb (cb (cl 7803901) (cl 7804333)) (cb (cl 10124287) (cl 12534733)))) (cb (cb (cb (cl 12581361) (cl 19246321)) (cb (cl 19246585) (cl 22364161))) (cb (cb (cl 34275325) (cl 78161407)) (cb (cl 78190591) (cl 100650623)))))) (cb (cb (cb (cb (cb (cl 143182847) (cl 155170303)) (cb (cl 178913341) (cl 201326143))) (cb (cb (cl 290258431) (cl 738197503)) (cb (cl 1238662141) (cl 2477324281)))) (cb (cb (cb (cl 2669551393) (cb (cl 113) (cl 617))) (cb (cb (cl 1031) (cl 1213)) (cb (cl 1422) (cl 1523)))) (cb (cb (cb (cl 1627) (cl 2577)) (cb (cl 2582) (cl 3301))) (cb (cb (cl 4327) (cl 4573)) (cb (cl 5255) (cl 5263)))))) (cb (cb (cb (cb (cb (cl 6601) (cl 10375)) (cb (cl 10390) (cl 11529))) (cb (cb (cl 15391) (cl 15494)) (cb (cl 15497) (cl 16002)))) (cb (cb (cb (cl 19423) (cl 21251)) (cb (cl 23051) (cl 28411))) (cb (cb (cl 32893) (cl 38845)) (cb (cl 40978) (cl 40987))))) (cb (cb (cb (cb (cl 41610) (cl 46096)) (cb (cl 46215) (cl 52813))) (cb (cb (cl 60901) (cl 61457)) (cb (cl 61464) (cl 68605)))) (cb (cb (cb (cl 71690) (cl 79101)) (cb (cl 81942) (cl 84489))) (cb (cb (cl 84491) (cl 92163)) (cb (cl 92169) (cl 97981)))))))) (cb (cb (cb (cb (cb (cb (cb (cl 100447) (cl 101785)) (cb (cl 112643) (cl 122891))) (cb (cb (cl 122904) (cl 131317)) (cb (cl 133123) (cl 152461)))) (cb (cb (cb (cl 164484) (cl 166404)) (cb (cl 174082) (cl 240607))) (cb (cb (cl 266242) (cl 286723)) (cb (cl 305471) (cl 500953))))) (cb (cb (cb (cb (cl 731567) (cl 744727)) (cb (cl 1491481) (cl 1696951))) (cb (cb (cl 1737691) (cl 2212831)) (cb (cl 3029947) (cl 3555247)))) (cb (cb (cb (cl 6059891) (cl 6514687)) (cb (cl 6647623) (cl 8387569))) (cb (cb (cl 9773325) (cl 10125181)) (cb (cl 10196887) (cl 12535807)))))) (cb (cb (cb (cb (cb (cl 13942633) (cl 14433791)) (cb (cl 16906223) (cl 19254121))) (cb (cb (cl 20393773) (cl 20859637)) (cb (cl 24097921) (cl 26997529)))) (cb (cb (cb (cl 33546283) (cl 40500733)) (cb (cl 44736505) (cl 74928661))) (cb (cb (cl 79691773) (cl 92263333)) (cb (cl 100382767) (cl 100401145))))) (cb (cb (cb (cb (cl 129254461) (cl 133144765)) (cb (cl 135133183) (cl 153064063))) (cb (cb (cl 153970573) (cl 155170153)) (cb (cl 161521783) (cl 200765533)))) (cb (cb (cb (cl 201325001) (cl 249755647)) (cb (cl 283185151) (cl 286365693))) (cb (cb (cl 303775741) (cl 357826687)) (cb (cl 436204183) (cl 612366631))))))) (cl 647)))) (cb (cb (cb (cl 650) (cl 2147483647)) (cb (cb (cb (cb (cb (cb (cb (cl 615890941) (cl 763576831)) (cb (cl 822820861) (cl 861511711))) (cb (cb (cl 882819967) (cl 1036842241)) (cb (cl 1082097133) (cl 1190069245)))) (cb (cb (cb (cl 1539306625) (cl 1645641721)) (cb (cl 1971051391) (cl 2477314591))) (cb (cb (cl 2863132543) (cl 3221200127)) (cb (cl 4797497311) (cl 4898908381))))) (cl 12805)) (cl 10256)) (cb (cb (cl 12808) (cl 21126)) (cb (cl 42243) (cl 67108333))))) (cb (cb (cb (cl 33548287) (cb (cb (cb (cb (cb (cl 5021287171) (cl 5339102785)) (cb (cl 8588296201) (cl 10678205569))) (cb (cb (cl 12296180551) (cl 17179869169)) (cb (cl 18152947711) (cl 24628953085)))) (cl 2578)) (cl 5133))) (cl 51204)) (cl 2570)))) (cb (cb (cb (cb (cl 33554167) (cb (cl 1287) (cl 1294))) (cb (cl 6402) (cb (cb (cl 25612) (cl 2690)) (cl 1296)))) (cb (cl 15362) (cb (cb (cb (cl 5131) (cb (cl 776) (cl 5763))) (cb (cb (cl 6403) (cl 51214)) (cb (cb (cl 140) (cl 10385)) (cb (cl 11650) (cl 12931))))) (cb (cb (cb (cb (cl 46089) (cl 65521)) (cb (cl 71686) (cl 87047))) (cb (cb (cl 102412) (cl 104641)) (cb (cl 132071) (cl 4050205)))) (cb (cb (cb (cl 4431871) (cl 9492985)) (cb (cl 13394431) (cl 16907767))) (cl 771)))))) (cb (cb (cl 15366) (cb (cl 12804) (cb (cb (cl 35842) (cb (cb (cl 76985287) (cl 108003121)) (cl 10257))) (cl 25608)))) (cb (cb (cl 10246) (cb (cl 16381) (cb (cb (cl 61447) (cl 92164)) (cl 15363)))) (cb (cb (cl 61444) (cb (cl 15374) (cl 61445))) (cb (cb (cl 2147477503) (cb (cb (cl 153976831) (cl 133)) (cl 5142))) (cb (cl 23043) (cl 4811647))))))))) (cl 0)) (cb (cb (cb (cb (cb (cb (cl 20500) (cb (cl 2564) (cb (cb (cb (cl 40973) (cl 71684)) (cb (cl 84484) (cl 1265657))) (cb (cb (cl 4534951) (cl 9623161)) (cb (cl 19396213) (cl 2147467225)))))) (cb (cb (cb (cb (cb (cb (cl 653) (cl 1922)) (cb (cl 2691) (cl 3181))) (cb (cb (cl 12809) (cl 21765)) (cb (cl 38167) (cl 51216)))) (cb (cb (cb (cl 83203) (cl 143366)) (cb (cl 2797273) (cl 3137533))) (cb (cb (cl 13498765) (cl 22368223)) (cb (cl 8589934585) (cb (cl 131) (cl 136)))))) (cb (cb (cb (cb (cb (cl 383) (cl 1414)) (cb (cl 7621) (cl 10383))) (cb (cb (cl 11010) (cl 15499)) (cb (cl 16447) (cl 17924)))) (cb (cb (cb (cl 20491) (cl 25447)) (cb (cl 25615) (cl 34303))) (cb (cb (cl 35848) (cl 40982)) (cb (cl 41605) (cl 43650))))) (cb (cb (cb (cb (cl 51335) (cl 61577)) (cb (cl 66567) (cl 69247))) (cb (cb (cl 71687) (cl 81952)) (cb (cl 84488) (cl 87051)))) (cb (cb (cb (cl 102411) (cl 122885)) (cb (cl 143367) (cl 143374))) (cb (cb (cl 190753) (cl 252151)) (cb (cl 1460167) (cl 3145213))))))) (cb (cb (cb (cb (cb (cb (cl 3871561) (cl 4579327)) (cb (cl 6802427) (cl 8863741))) (cb (cb (cl 8999383) (cl 9281491)) (cb (cl 9685063) (cl 13393927)))) (cb (cb (cb (cl 17897807) (cl 50138623)) (cb (cl 66584065) (cl 153970591))) (cb (cb (cl 307953661) (cl 428613565)) (cb (cl 541048567) (cl 3078240391))))) (cb (cl 645) (cl 25603))) (cb (cb (cl 11523) (cl 20504)) (cb (cl 61450) (cb (cl 30729) (cl 10255))))))) (cb (cb (cb (cl 30728) (cb (cl 147) (cl 643))) (cl 30726)) (cb (cb (cb (cl 61442) (cb (cl 21763) (cl 25610))) (cb (cb (cl 2795521) (cb (cl 83204) (cl 4294967293))) (cb (cb (cb (cl 367) (cl 774)) (cb (cl 2698) (cl 10247))) (cb (cb (cl 42247) (cl 42248)) (cb (cl 61449) (cl 92162)))))) (cl 642)))) (cb (cb (cb (cl 524287) (cb (cl 5134) (cl 11522))) (cb (cb (cb (cb (cb (cb (cl 122888) (cl 122892)) (cb (cl 25161727) (cl 49209343))) (cb (cb (cl 4261412863) (cl 8588877823)) (cl 11525))) (cl 1410)) (cl 16777183)) (cb (cb (cl 42242) (cb (cb (cl 20495) (cl 20502)) (cb (cl 30736) (cl 102406)))) (cl 21762)))) (cb (cb (cb (cb (cl 20506) (cb (cl 15372) (cl 23048))) (cb (cb (cb (cb (cb (cb (cl 549686607871) (cl 258)) (cl 2702)) (cl 1471)) (cl 5503)) (cb (cl 37591) (cl 61460))) (cb (cb (cl 87042) (cl 528383)) (cb (cb (cl 7685) (cl 12932)) (cb (cl 15490) (cl 15492)))))) (cb (cb (cb (cb (cb (cl 18541) (cl 43525)) (cb (cl 84486) (cl 87048))) (cb (cb (cl 2113471) (cl 3348541)) (cb (cl 4194289) (cl 64627231)))) (cb (cb (cb (cb (cl 5135) (cl 6361)) (cb (cl 7690) (cl 7812))) (cb (cb (cl 7814) (cl 14207)) (cb (cl 15376) (cl 15378)))) (cb (cb (cb (cl 15491) (cl 15496)) (cb (cl 20620) (cl 26573))) (cb (cb (cl 38183) (cl 46093)) (cb (cl 46212) (cl 50893)))))) (cb (cb (cb (cb (cb (cl 53147) (cl 66563)) (cb (cl 66943) (cl 71688))) (cb (cb (cl 79103) (cl 92165)) (cb (cl 290047) (cl 292351)))) (cb (cb (cb (cl 548893) (cl 580093)) (cb (cl 783421) (cl 1012663))) (cb (cb (cl 2195383) (cl 2405485)) (cb (cl 5062591) (cl 9773303))))) (cb (cb (cb (cb (cl 10102783) (cl 12855967)) (cb (cl 19354093) (cl 36074431))) (cb (cb (cl 37464331) (cl 46137211)) (cb (cl 53995063) (cl 89501023)))) (cb (cb (cb (cl 90166183) (cl 145103071)) (cb (cl 268433329) (cl 1231764991))) (cb (cb (cb (cl 271) (cl 443)) (cb (cl 541) (cl 1033))) (cb (cb (cl 1295) (cl 1300)) (cb (cl 1419) (cl 2063))))))))) (cb (cb (cb (cb (cb (cb (cb (cb (cl 2287) (cl 2701)) (cb (cl 2704) (cl 3253))) (cb (cb (cl 3325) (cl 3847)) (cb (cl 5261) (cl 5265)))) (cb (cb (cb (cl 6143) (cl 6532)) (cb (cl 7698) (cl 7813))) (cb (cb (cl 7816) (cl 10263)) (cb (cl 10272) (cl 10382))))) (cb (cb (cb (cb (cl 12814) (cl 16643)) (cb (cl 17293) (cl 24571))) (cb (cb (cl 30735) (cl 36607)) (cb (cl 40976) (cl 41608)))) (cb (cb (cb (cl 56821) (cl 61573)) (cb (cl 66569) (cl 81944))) (cb (cb (cl 82567) (cl 83210)) (cb (cl 84492) (cl 92174)))))) (cb (cb (cb (cb (cb (cl 113641) (cl 121465)) (cb (cl 122882) (cl 122890))) (cb (cb (cl 123022) (cl 128006)) (cb (cl 143364) (cl 168964)))) (cb (cb (cb (cl 194911) (cl 263167)) (cb (cl 274423) (cl 305341))) (cb (cb (cl 553207) (cl 850351)) (cb (cl 1236727) (cl 1540093))))) (cb (cb (cb (cb (cl 1566847) (cl 2125471)) (cb (cl 2451811) (cl 3079627))) (cb (cb (cl 4007623) (cl 4216063)) (cb (cl 4946905) (cl 5242903)))) (cb (cb (cb (cl 5852927) (cl 6152191)) (cb (cl 8453881) (cl 8849533))) (cb (cb (cl 8863609) (cl 9893809)) (cb (cl 10046207) (cl 11956285))))))) (cb (cb (cb (cb (cb (cb (cl 15607801) (cl 18036581)) (cb (cl 18036733) (cl 19245049))) (cb (cb (cl 26787853) (cl 26788345)) (cb (cl 33546251) (cl 36070961)))) (cb (cb (cb (cl 37425181) (cl 64815103)) (cb (cl 73269247) (cl 76938571))) (cb (cb (cl 108163063) (cl 144286783)) (cb (cl 197096191) (cl 200548351))))) (cb (cb (cb (cb (cl 283639741) (cl 290236927)) (cb (cl 312246271) (cl 465567741))) (cb (cb (cl 465567743) (cl 721329463)) (cb (cl 1231764607) (cl 1442658925)))) (cb (cb (cb (cl 2610429847) (cl 6156480781)) (cb (cb (cl 11) (cl 71)) (cb (cl 260) (cl 273)))) (cb (cb (cb (cl 373) (cl 505)) (cb (cl 545) (cl 547))) (cb (cb (cl 601) (cl 607)) (cb (cl 655) (cl 658))))))) (cb (cb (cb (cb (cb (cb (cl 761) (cl 780)) (cb (cl 887) (cl 1141))) (cb (cb (cl 1297) (cl 1465)) (cb (cl 2425) (cl 2581)))) (cb (cb (cb (cl 2694) (cl 3045)) (cb (cl 3289) (cl 3330))) (cb (cb (cl 3547) (cl 4127)) (cb (cl 4285) (cl 4321))))) (cb (cb (cb (cb (cl 4783) (cl 4849)) (cb (cl 4937) (cl 5123))) (cb (cb (cl 5254) (cl 5768)) (cb (cl 6410) (cl 6577)))) (cb (cb (cb (cl 7819) (cl 8962)) (cb (cl 9781) (cl 10267))) (cb (cb (cl 10268) (cl 10370)) (cb (cl 10371) (cl 10373)))))) (cb (cb (cb (cb (cb (cl 11013) (cl 11651)) (cb (cl 11652) (cl 12933))) (cb (cb (cl 12935) (cl 15501)) (cb (cl 18127) (cl 18685)))) (cb (cb (cb (cl 20510) (cl 20622)) (cb (cl 20623) (cl 21129))) (cb (cb (cl 21130) (cl 21772)) (cb (cl 21892) (cl 23173))))) (cb (cb (cb (cb (cl 23175) (cl 25734)) (cb (cl 26881) (cl 30744))) (cb (cb (cl 30781) (cl 32887)) (cb (cl 33289) (cl 41111)))) (cb (cb (cb (cl 41609) (cl 41612)) (cb (cl 42249) (cl 42373))) (cb (cb (cl 51215) (cl 51220)) (cb (cl 56263) (cl 56325))))))))) (cb (cb (cb (cb (cb (cb (cb (cb (cl 56328) (cl 61472)) (cb (cl 61572) (cl 61583))) (cb (cb (cl 66566) (cl 71693)) (cb (cl 76543) (cl 77689)))) (cb (cb (cb (cl 79087) (cl 82563)) (cb (cl 83205) (cl 84494))) (cb (cb (cl 87049) (cl 91463)) (cb (cl 94291) (cl 100441))))) (cb (cb (cb (cb (cl 102535) (cl 112501)) (cb (cl 121801) (cl 122902))) (cb (cb (cl 123522) (cl 124162)) (cb (cl 128005) (cl 143369)))) (cb (cb (cb (cl 162947) (cl 165124)) (cb (cl 165127) (cl 166402))) (cb (cb (cl 168962) (cl 245776)) (cb (cl 246247) (cl 250882)))))) (cb (cb (cb (cb (cb (cl 264141) (cl 335161)) (cb (cl 372121) (cl 427621))) (cb (cb (cl 441127) (cl 551233)) (cb (cl 974431) (cl 994183)))) (cb (cb (cb (cl 1263103) (cl 1572541)) (cb (cl 1714477) (cl 1742947))) (cb (cb (cl 1756483) (cl 1783423)) (cb (cl 2289241) (cl 2443183))))) (cb (cb (cb (cb (cl 2526205) (cl 2796025)) (cb (cl 2982961) (cl 3288733))) (cb (cb (cl 3401471) (cl 3528991)) (cb (cl 3555613) (cl 3633085)))) (cb (cb (cb (cl 4578493) (cl 4838113)) (cb (cl 5360941) (cl 5853645))) (cb (cb (cl 6290653) (cl 6971317)) (cb (cl 7210297) (cl 8396221))))))) (cb (cb (cb (cb (cb (cb (cl 8421463) (cl 9018487)) (cb (cl 10046143) (cl 10098943))) (cb (cb (cl 10108927) (cl 11705807)) (cb (cl 11705853) (cl 11707231)))) (cb (cb (cb (cl 12118087) (cl 12581305)) (cb (cl 12582881) (cl 13028863))) (cb (cb (cl 14510953) (cl 15608665)) (cb (cl 16192765) (cl 16773131))))) (cb (cb (cb (cb (cl 16776191) (cl 16777153)) (cb (cl 16781441) (cl 18137881))) (cb (cb (cl 18313951) (cl 18985981)) (cb (cl 19352641) (cl 19515007)))) (cb (cb (cb (cl 20059903) (cl 20248573)) (cb (cl 21369721) (cl 23227283))) (cb (cb (cl 24952831) (cl 24969085)) (cb (cl 25162713) (cl 25162721)))))) (cb (cb (cb (cb (cb (cl 26922241) (cl 31215601)) (cb (cl 33546281) (cl 34271143))) (cb (cb (cl 38792425) (cl 41388791)) (cb (cl 42346861) (cl 49136161)))) (cb (cb (cb (cl 49929287) (cl 52625407)) (cb (cl 57735163) (cl 57741311))) (cb (cb (cl 67620861) (cl 72148861)) (cb (cl 73203583) (cl 96391681))))) (cb (cb (cb (cb (cl 107990125) (cl 108829387)) (cb (cl 110104831) (cl 116391047))) (cb (cb (cl 116391713) (cl 122228863)) (cb (cl 124381183) (cl 124869343)))) (cb (cb (cb (cl 124878253) (cl 129620863)) (cb (cl 134912671) (cl 135244201))) (cb (cb (cl 144297721) (cl 146407165)) (cb (cl 156322813) (cl 167775463)))))))) (cb (cb (cb (cb (cb (cb (cb (cl 178913281) (cl 179002045)) (cb (cl 195002323) (cl 200800771))) (cb (cb (cl 216006649) (cl 218190487)) (cb (cl 248735743) (cl 266289529)))) (cb (cb (cb (cl 270488401) (cl 288595441)) (cb (cl 292814329) (cl 299843581))) (cb (cb (cl 306128125) (cl 309665521)) (cb (cl 310340305) (cl 312744127))))) (cb (cb (cb (cb (cl 323141689) (cl 333714431)) (cb (cl 402603647) (cl 402652285))) (cb (cb (cl 428605663) (cl 435344383)) (cb (cl 464412163) (cl 465534463)))) (cb (cb (cb (cl 532610821) (cl 536740543)) (cb (cl 572731391) (cl 577175485))) (cb (cb (cl 595034623) (cl 607551103)) (cb (cl 607551487) (cl 615907321)))))) (cb (cb (cb (cb (cb (cl 646283383) (cl 805203967)) (cb (cl 805300007) (cl 834142207))) (cb (cb (cl 912961303) (cl 998954623)) (cb (cl 1073473087) (cl 1215102961)))) (cb (cb (cb (cl 1224512503) (cl 1231781881)) (cb (cl 1335016831) (cl 1442576383))) (cb (cb (cl 1476395005) (cl 1527277567)) (cb (cl 1542443527) (cl 1577046271))))) (cb (cb (cb (cb (cl 1714422271) (cl 1723023421)) (cb (cl 1759174783) (cl 1862268607))) (cb (cb (cl 1997909245) (cl 2068071391)) (cb (cl 2322071551) (cl 2344326373)))) (cb (cb (cb (cl 2457969937) (cl 2477324287)) (cb (cl 3154092541) (cl 3291283447))) (cb (cb (cl 4260888607) (cl 4954648561)) (cb (cl 5420391181) (cl 6857818111))))))) (cb (cl 262141) (cl 12803)))))))) (cb (cb (cb (cb (cl 1292) (cl 1284)) (cl 2566)) (cb (cb (cb (cb (cl 5140) (cb (cl 40986) (cl 1397761))) (cb (cb (cb (cl 71683) (cl 84482)) (cb (cl 4811581) (cl 33292033))) (cl 10882))) (cb (cb (cb (cl 2562) (cb (cb (cb (cb (cb (cl 9909297121) (cl 11540610727)) (cb (cl 12346452991) (cl 16547569663))) (cb (cb (cl 17042530303) (cl 27859789823)) (cb (cl 38883294847) (cl 49257906169)))) (cl 6405)) (cl 1283))) (cl 20492)) (cb (cl 8388541) (cb (cl 745741) (cb (cl 10886) (cl 12930)))))) (cl 646))) (cb (cb (cb (cl 1048573) (cb (cb (cb (cb (cl 61453) (cb (cl 10249) (cl 21125))) (cb (cb (cl 24481) (cl 35846)) (cb (cl 40992) (cl 46094)))) (cb (cb (cb (cl 122898) (cl 122900)) (cb (cl 803497) (cl 2215903))) (cl 41604))) (cb (cl 51202) (cb (cb (cb (cl 4424767) (cl 2449165183)) (cl 773)) (cl 25605))))) (cb (cl 5130) (cb (cl 1290) (cb (cb (cb (cl 149503) (cl 407221)) (cb (cl 1674271) (cl 16158367))) (cl 46086))))) (cb (cb (cb (cl 10254) (cb (cb (cb (cl 2885156863) (cb (cb (cb (cb (cl 68718952447) (cl 92341796863)) (cb (cl 204547555327) (cl 614079655807))) (cl 151)) (cl 5264))) (cl 649)) (cl 11524))) (cb (cb (cl 43524) (cl 2097145)) (cb (cb (cb (cl 5146) (cl 20488)) (cb (cl 20497) (cl 23045))) (cb (cb (cl 524281) (cl 9677047)) (cb (cb (cl 51331) (cl 770047)) (cb (cl 2419057) (cl 3145327))))))) (cb (cb (cb (cb (cb (cb (cl 5978143) (cl 50200573)) (cb (cb (cl 253) (cl 1293)) (cb (cl 2941) (cl 5257)))) (cb (cb (cb (cl 5765) (cl 6007)) (cb (cl 7687) (cl 8647))) (cb (cb (cl 10379) (cl 12553)) (cb (cl 15371) (cl 20630))))) (cb (cb (cb (cb (cl 21769) (cl 61458)) (cb (cl 64002) (cl 102402))) (cb (cb (cl 108631) (cl 121453)) (cb (cl 138493) (cl 152671)))) (cb (cb (cb (cl 316391) (cl 757487)) (cb (cl 833023) (cl 907223))) (cb (cb (cl 9068941) (cl 9676321)) (cb (cl 12484543) (cl 33722383)))))) (cl 131071)) (cb (cb (cb (cl 20493) (cl 1209631)) (cb (cb (cb (cb (cl 67631071) (cl 141819871)) (cb (cl 201293821) (cl 214306783))) (cl 75181)) (cb (cl 6291437) (cl 2025103)))) (cb (cl 30732) (cb (cb (cb (cl 103) (cl 10244)) (cb (cl 25732) (cl 102416))) (cl 2567))))))))) (cb (cb (cb (cb (cb (cb (cl 648) (cb (cb (cl 11526) (cl 30730)) (cb (cb (cb (cl 122894) (cl 2419261)) (cl 654)) (cb (cb (cl 96195103) (cl 11528)) (cl 15367))))) (cl 5126)) (cb (cb (cl 23044) (cb (cb (cb (cl 32761) (cl 33282)) (cb (cl 52321) (cl 16777081))) (cb (cb (cb (cl 25614) (cl 35844)) (cb (cl 66047) (cl 82564))) (cb (cb (cl 102410) (cl 1572607)) (cb (cl 25100287) (cl 45083263)))))) (cb (cb (cb (cb (cb (cb (cl 775) (cl 1117)) (cb (cl 1298) (cl 5262))) (cb (cb (cl 6407) (cl 7689)) (cb (cl 7811) (cl 16642)))) (cb (cb (cb (cl 87050) (cl 92168)) (cb (cl 102407) (cl 263503))) (cb (cb (cl 572311) (cl 2926823)) (cb (cl 3902167) (cl 7273087))))) (cb (cb (cb (cb (cl 12058531) (cl 33554161)) (cb (cl 33815533) (cl 306151423))) (cb (cb (cb (cl 19) (cl 301)) (cb (cl 1420) (cl 4831))) (cb (cb (cl 5890) (cl 6531)) (cb (cl 12811) (cl 12936))))) (cb (cb (cb (cb (cl 20487) (cl 20621)) (cb (cl 21250) (cl 21891))) (cb (cb (cl 25613) (cl 26365)) (cb (cl 30481) (cl 40983)))) (cb (cb (cb (cl 41105) (cl 46091)) (cb (cl 50221) (cl 51334))) (cb (cb (cl 51336) (cl 56323)) (cb (cl 61575) (cl 66045))))))) (cb (cb (cb (cb (cb (cb (cl 66565) (cl 76231)) (cb (cl 83208) (cl 87052))) (cb (cb (cl 87172) (cl 92295)) (cb (cl 102414) (cl 122889)))) (cb (cb (cb (cl 122895) (cl 125442)) (cb (cl 128004) (cl 133126))) (cb (cb (cl 154591) (cl 212587)) (cb (cl 571903) (cl 720763))))) (cb (cb (cb (cb (cl 807973) (cl 1008607)) (cb (cl 1221503) (cl 1305511))) (cb (cb (cl 1700563) (cl 1723807)) (cb (cl 1816543) (cl 2254621)))) (cb (cb (cb (cl 2324353) (cl 2546101)) (cb (cl 2926843) (cl 4226297))) (cb (cb (cl 4647631) (cl 5840671)) (cb (cl 6059903) (cl 6291441)))))) (cb (cb (cb (cb (cb (cl 8388577) (cl 13631383)) (cb (cl 16773141) (cl 20250367))) (cb (cb (cl 20856223) (cl 26788861)) (cb (cl 33816511) (cl 33816571)))) (cb (cb (cb (cl 38508241) (cl 44728321)) (cb (cl 54302431) (cl 92915231))) (cb (cb (cl 100401085) (cl 108003325)) (cb (cl 136030207) (cl 154832761))))) (cb (cb (cb (cb (cl 180332365) (cl 200555743)) (cb (cl 218103805) (cl 219149407))) (cb (cb (cl 310339423) (cl 310340605)) (cb (cl 312670207) (cl 536866657)))) (cb (cb (cb (cl 805300211) (cl 1079301373)) (cb (cl 1610407423) (cl 1744827031))) (cb (cb (cl 2147205121) (cl 2269117951)) (cb (cl 3996104191) (cl 4294148101)))))))))) (cb (cb (cb (cl 7682) (cb (cl 43522) (cl 10248))) (cb (cb (cb (cl 134216701) (cb (cl 1289) (cl 1291))) (cl 7686)) (cb (cb (cb (cl 5125) (cl 7688)) (cb (cl 10883) (cl 26161))) (cb (cb (cl 41603) (cl 83202)) (cb (cl 98047) (cl 1202743)))))) (cb (cb (cl 1288) (cb (cb (cb (cl 4534471) (cb (cb (cb (cl 4898330365) (cl 5770313725)) (cb (cl 11450451967) (cl 16415272903))) (cl 733))) (cl 54001663)) (cb (cb (cl 2580) (cl 7683)) (cb (cl 17922) (cl 268433401))))) (cb (cb (cb (cb (cb (cl 5258) (cl 9397)) (cb (cl 21127) (cl 21767))) (cb (cb (cl 25731) (cl 40972)) (cb (cl 51207) (cl 81940)))) (cl 20494)) (cb (cb (cb (cb (cl 4746493) (cl 6697087)) (cb (cl 11182081) (cl 33810431))) (cl 10253)) (cl 5136)))))) (cb (cb (cb (cb (cl 5128) (cb (cb (cb (cl 5144) (cl 9343)) (cb (cl 30733) (cl 566911))) (cb (cb (cl 699007) (cl 3145721)) (cl 5124)))) (cl 5132)) (cb (cl 2572) (cb (cl 25606) (cb (cb (cb (cb (cb (cb (cl 137437872127) (cb (cl 807452803063) (cl 13))) (cl 43)) (cl 18793)) (cl 21768)) (cl 10884)) (cb (cb (cl 2405791) (cl 1073733343)) (cb (cb (cl 33023) (cl 61451)) (cb (cl 61579) (cl 563663)))))))) (cb (cb (cb (cb (cb (cb (cb (cl 8454143) (cl 9623167)) (cb (cl 17137663) (cl 12314476543))) (cb (cb (cb (cl 47) (cl 73)) (cb (cl 751) (cl 10245))) (cb (cb (cl 10887) (cl 15373)) (cb (cl 20625) (cl 25111))))) (cb (cb (cb (cb (cl 25733) (cl 30855)) (cb (cl 30857) (cl 30859))) (cb (cb (cl 37081) (cl 43529)) (cb (cl 43534) (cl 74167)))) (cb (cb (cb (cl 83206) (cl 84487)) (cb (cl 121951) (cl 393143))) (cb (cb (cl 404113) (cl 1144621)) (cb (cl 2531313) (cl 3371005)))))) (cb (cb (cl 43526) (cl 210943)) (cb (cb (cb (cb (cl 9621943) (cl 12581357)) (cb (cl 39093311) (cl 72564391))) (cl 5127)) (cl 6404)))) (cb (cb (cb (cl 10266) (cb (cl 5764) (cl 33554365))) (cl 770)) (cb (cl 15368) (cb (cl 61454) (cb (cb (cb (cl 109051903) (cl 384303103)) (cl 30367)) (cl 30727)))))) (cl 1286)))) (cb (cb (cb (cb (cb (cl 30724) (cl 15364)) (cb (cb (cb (cb (cb (cl 35843) (cl 87046)) (cb (cl 9622525) (cl 22368253))) (cb (cb (cl 38708191) (cl 67096573)) (cb (cl 307945471) (cb (cl 1667977213) (cl 137))))) (cb (cl 8191) (cb (cl 1416) (cl 20496)))) (cb (cl 262111) (cb (cb (cl 504991) (cl 24100861)) (cl 21766))))) (cb (cb (cl 23042) (cl 25602)) (cb (cb (cb (cl 30725) (cl 42244)) (cb (cb (cl 1285) (cl 1413)) (cb (cl 3844) (cl 10384)))) (cb (cb (cb (cl 51211) (cb (cl 51203) (cl 133122))) (cb (cb (cl 6290681) (cl 36077567)) (cb (cl 50200543) (cl 66572383)))) (cb (cb (cb (cb (cl 2563) (cl 3204)) (cb (cl 6408) (cl 9661))) (cb (cb (cl 10888) (cl 11530)) (cb (cl 21770) (cl 23052)))) (cb (cb (cb (cl 30731) (cl 35845)) (cb (cl 97927) (cl 195071))) (cb (cb (cl 909151) (cl 1572861)) (cb (cl 5853647) (cl 9018367))))))))) (cb (cb (cb (cb (cb (cb (cb (cb (cl 18040831) (cl 27591793)) (cb (cl 48228331) (cl 77585077))) (cb (cb (cl 89456671) (cb (cl 2695) (cl 5122))) (cb (cb (cl 7692) (cl 8807)) (cb (cl 9887) (cl 10372))))) (cb (cb (cb (cb (cl 10381) (cl 10386)) (cb (cl 12721) (cl 13723))) (cb (cb (cl 17926) (cl 20507)) (cb (cl 20626) (cl 23054)))) (cb (cb (cb (cl 23172) (cl 25735)) (cb (cl 28162) (cl 41110))) (cb (cb (cl 42370) (cl 46210)) (cb (cl 48991) (cl 51333)))))) (cb (cb (cb (cb (cb (cl 56322) (cl 61582)) (cb (cl 64004) (cl 69151))) (cb (cb (cl 71811) (cl 74161)) (cb (cl 75169) (cl 76367)))) (cb (cb (cb (cl 92292) (cl 97533)) (cb (cl 113653) (cl 131041))) (cb (cb (cl 225527) (cl 262127)) (cb (cl 300685) (cl 451103))))) (cb (cb (cb (cb (cl 783487) (cl 819493)) (cb (cl 909247) (cl 1644367))) (cb (cb (cl 2254525) (cl 2473453)) (cb (cl 3213565) (cl 3289087)))) (cb (cb (cb (cl 3401213) (cl 6267367)) (cb (cl 9069901) (cl 12534271))) (cb (cb (cl 18562981) (cl 37125967)) (cb (cl 39845887) (cl 66113041))))))) (cb (cb (cb (cb (cb (cb (cl 68538103) (cl 80785423)) (cb (cl 92274421) (cl 108604861))) (cb (cb (cl 149921791) (cl 151887871)) (cb (cl 216006241) (cl 539650687)))) (cb (cb (cb (cl 619331071) (cl 647954431)) (cb (cl 763641853) (cl 1241355325))) (cb (cb (cl 1296032767) (cl 3942102781)) (cb (cl 8522825725) (cb (cl 17) (cl 29)))))) (cb (cb (cb (cb (cb (cl 41) (cl 263)) (cb (cl 311) (cl 777))) (cb (cb (cl 778) (cl 1093)) (cb (cl 1421) (cl 1531)))) (cb (cb (cb (cl 2143) (cl 2161)) (cb (cl 2575) (cl 2586))) (cb (cb (cl 2697) (cl 3061)) (cb (cl 3845) (cl 4933))))) (cb (cb (cb (cb (cl 6091) (cl 6121)) (cb (cl 6505) (cl 9871))) (cb (cb (cl 11531) (cl 12815)) (cb (cl 13441) (cl 18053)))) (cb (cb (cb (cl 20233) (cl 20499)) (cb (cl 20631) (cl 20632))) (cb (cb (cl 25736) (cl 25738)) (cb (cl 26407) (cl 30737))))))) (cb (cb (cb (cb (cb (cb (cl 30740) (cl 32003)) (cb (cl 35847) (cl 40970))) (cb (cb (cl 41106) (cl 43532)) (cb (cl 43651) (cl 43653)))) (cb (cb (cb (cl 53762) (cl 61561)) (cb (cl 61576) (cl 65983))) (cb (cb (cl 66568) (cl 71694)) (cb (cl 81937) (cl 82568))))) (cb (cb (cb (cb (cl 83207) (cl 92167)) (cb (cl 95083) (cl 106291))) (cb (cb (cl 113647) (cl 122897)) (cb (cl 123019) (cl 128003)))) (cb (cb (cb (cl 146407) (cl 153602)) (cb (cl 155383) (cl 182927))) (cb (cb (cl 207517) (cl 242911)) (cb (cl 313931) (cl 418303)))))) (cb (cb (cb (cb (cb (cl 425173) (cl 618823)) (cb (cl 622477) (cl 670321))) (cb (cb (cl 882247) (cl 906943)) (cb (cl 1244953) (cl 1777807)))) (cb (cb (cb (cl 2680471) (cl 2920333)) (cb (cl 3393901) (cl 3401125))) (cb (cb (cl 5011927) (cl 5062625)) (cb (cl 6275065) (cl 6514303))))) (cb (cb (cb (cb (cl 7255477) (cl 7273981)) (cb (cl 7699423) (cl 9158653))) (cb (cb (cl 9294367) (cl 9627061)) (cb (cl 9770623) (cl 9773641)))) (cb (cb (cb (cl 10684861) (cl 11707293)) (cb (cl 12119781) (cl 13520383))) (cb (cb (cl 16908285) (cl 18588733)) (cb (cl 19243885) (cl 19246333))))))))) (cb (cb (cb (cb (cb (cb (cb (cb (cl 24966167) (cl 25165745)) (cb (cl 29092351) (cl 30797677))) (cb (cb (cl 31215487) (cl 44736445)) (cb (cl 46131667) (cl 47727421)))) (cb (cb (cb (cl 48195841) (cl 50323453)) (cb (cl 55183585) (cl 58039633))) (cb (cb (cl 64638973) (cl 67108729)) (cb (cl 67633021) (cl 80822263))))) (cb (cb (cb (cb (cl 83891965) (cl 89456701)) (cb (cl 105239551) (cl 116377277))) (cb (cb (cl 125837947) (cl 134193145)) (cb (cl 144283847) (cl 149857327)))) (cb (cb (cb (cl 161570845) (cl 178315021)) (cb (cl 178913401) (cl 199753471))) (cb (cb (cl 200802169) (cl 205695487)) (cb (cl 219429697) (cl 223085311)))))) (cb (cb (cb (cb (cb (cl 249679201) (cl 288573565)) (cb (cl 290206141) (cl 303792127))) (cb (cb (cl 307941181) (cl 324009571)) (cb (cl 357826681) (cl 360664729)))) (cb (cb (cb (cl 384780409) (cl 401096701)) (cb (cl 402587641) (cl 432012481))) (cb (cb (cl 492762847) (cl 580516861)) (cb (cl 607551481) (cl 612302845))))) (cb (cb (cb (cb (cl 648019141) (cl 715653373)) (cb (cl 799014911) (cl 931135487))) (cb (cb (cl 1025956573) (cl 1032814591)) (cb (cl 1073733313) (cl 1224733261)))) (cb (cb (cb (cl 1431308287) (cl 1604445943)) (cb (cl 1610600063) (cl 1744817023))) (cb (cb (cl 2130434143) (cl 2146946173)) (cb (cl 3510875167) (cl 3569314303))))))) (cb (cb (cb (cb (cb (cb (cl 4643298271) (cl 4643299327)) (cb (cl 4965421303) (cl 7992208381))) (cb (cb (cl 9075331261) (cl 10654279681)) (cb (cl 11540627449) (cl 12883310591)))) (cb (cb (cb (cl 17176592401) (cl 17177755645)) (cb (cl 18150662521) (cl 19708239871))) (cb (cb (cl 24628758577) (cl 98507423743)) (cb (cl 137422045183) (cl 274842779647))))) (cb (cb (cb (cb (cb (cl 7) (cl 167)) (cb (cl 281) (cl 523))) (cb (cb (cl 765) (cl 1081)) (cb (cl 1103) (cl 1417)))) (cb (cb (cb (cl 1741) (cl 1923)) (cb (cl 2065) (cl 2185))) (cb (cb (cl 2207) (cl 2467)) (cb (cl 2705) (cl 2818))))) (cb (cb (cb (cb (cl 3972) (cl 3974)) (cb (cl 4129) (cl 4943))) (cb (cb (cl 5143) (cl 5268)) (cb (cl 5269) (cl 5270)))) (cb (cb (cb (cl 5881) (cl 6409)) (cb (cl 6536) (cl 7103))) (cb (cb (cl 7691) (cl 7693)) (cb (cl 7699) (cl 7820))))))) (cb (cb (cb (cb (cb (cb (cl 8263) (cl 8964)) (cb (cl 10261) (cl 10270))) (cb (cb (cl 10396) (cl 10889)) (cb (cl 10890) (cl 11656)))) (cb (cb (cb (cl 12813) (cl 12816)) (cb (cl 12940) (cl 13933))) (cb (cb (cl 14082) (cl 15375)) (cb (cl 15505) (cl 20618))))) (cb (cb (cb (cb (cl 21131) (cl 21253)) (cb (cl 21771) (cl 25105))) (cb (cb (cl 26863) (cl 28163)) (cb (cl 28168) (cl 28351)))) (cb (cb (cb (cl 28413) (cl 30741)) (cb (cl 30742) (cl 30748))) (cb (cb (cl 30858) (cl 31362)) (cb (cl 31363) (cl 33284)))))) (cb (cb (cb (cb (cb (cl 33286) (cl 33290)) (cb (cl 34585) (cl 35850))) (cb (cb (cl 35852) (cl 35853)) (cb (cl 36253) (cl 39103)))) (cb (cb (cb (cl 40968) (cl 42252)) (cb (cl 42253) (cl 42254))) (cb (cb (cl 43533) (cl 43536)) (cb (cl 43652) (cl 46969))))) (cb (cb (cb (cb (cl 48648) (cl 49141)) (cb (cl 51224) (cl 51330))) (cb (cb (cl 52201) (cl 52729)) (cb (cl 53145) (cl 53761)))) (cb (cb (cb (cl 56324) (cl 56701)) (cb (cl 56773) (cl 68071))) (cb (cb (cl 69169) (cl 70453)) (cb (cl 71691) (cl 71692))))))))) (cb (cb (cb (cb (cb (cb (cb (cb (cl 76365) (cl 81932)) (cb (cl 81933) (cl 81934))) (cb (cb (cl 82565) (cl 83209)) (cb (cl 83211) (cl 83212)))) (cb (cb (cb (cl 83214) (cl 87054)) (cb (cl 92172) (cl 97921))) (cb (cb (cl 98281) (cl 102413)) (cb (cl 102420) (cl 104401))))) (cb (cb (cb (cb (cl 106289) (cl 106293)) (cb (cl 107521) (cl 110281))) (cb (cb (cl 112757) (cl 113401)) (cb (cl 113533) (cl 113545)))) (cb (cb (cb (cl 122893) (cl 123121)) (cb (cl 123127) (cl 133125))) (cb (cb (cl 133130) (cl 137413)) (cb (cl 137803) (cl 143365)))))) (cb (cb (cb (cb (cb (cl 152563) (cl 157951)) (cb (cl 166406) (cl 166407))) (cb (cb (cl 168967) (cl 168970)) (cb (cl 168972) (cl 174091)))) (cb (cb (cb (cl 184331) (cl 184334)) (cb (cl 204811) (cl 208807))) (cb (cb (cl 223087) (cl 245778)) (cb (cl 245780) (cl 246271))))) (cb (cb (cb (cb (cl 256002) (cl 262633)) (cb (cl 264127) (cl 275605))) (cb (cb (cl 315901) (cl 365851)) (cb (cl 381505) (cl 429727)))) (cb (cb (cb (cl 504301) (cl 652621)) (cb (cl 853387) (cl 882253))) (cb (cb (cl 1097785) (cl 1133821)) (cb (cl 1237441) (cl 1280791))))))) (cb (cb (cb (cb (cb (cb (cl 1323367) (cl 1560573)) (cb (cl 1566973) (cl 1764493))) (cb (cb (cl 2097013) (cl 2195569)) (cb (cl 2289247) (cl 2443005)))) (cb (cb (cb (cl 2530783) (cl 2646733)) (cb (cl 3394051) (cl 3428953))) (cb (cb (cl 3471487) (cl 3528985)) (cb (cl 3553933) (cl 4194045))))) (cb (cb (cb (cb (cl 4198111) (cl 4235263)) (cb (cl 4250941) (cl 4425661))) (cb (cb (cl 4499863) (cl 4826071)) (cb (cl 4886863) (cl 5852541)))) (cb (cb (cb (cl 6841951) (cl 8015245)) (cb (cl 8079865) (cl 8432125))) (cb (cb (cl 8949943) (cl 9652141)) (cb (cl 9676225) (cl 9695687)))))) (cb (cb (cb (cb (cb (cl 10104823) (cl 11532925)) (cb (cl 12482321) (cl 12550129))) (cb (cb (cl 13394161) (cl 13605883)) (cb (cl 13605887) (cl 13683901)))) (cb (cb (cb (cl 13942783) (cl 14009123)) (cb (cl 14434943) (cl 14435327))) (cb (cb (cl 14515583) (cl 14521711)) (cb (cl 15426181) (cl 15487903))))) (cb (cb (cb (cb (cl 15548311) (cl 16775137)) (cb (cl 16776167) (cl 17727217))) (cb (cb (cl 17969053) (cl 17981503)) (cb (cl 18563071) (cl 19546605)))) (cb (cb (cb (cl 20092285) (cl 20250361)) (cb (cl 20393983) (cl 23411711))) (cb (cb (cl 23414461) (cl 24117061)) (cb (cl 24236173) (cl 25068541)))))))) (cb (cb (cb (cb (cb (cb (cb (cl 25711933) (cl 27040765)) (cb (cl 27803071) (cl 28018245))) (cb (cb (cl 28018247) (cl 29092345)) (cb (cl 33816569) (cl 34851847)))) (cb (cb (cb (cl 35401501) (cl 35454433)) (cb (cl 35795613) (cl 36275773))) (cb (cb (cl 36627901) (cl 37125961)) (cb (cl 40496303) (cl 41776351))))) (cb (cb (cb (cb (cl 46828927) (cl 48100487)) (cb (cl 48472345) (cl 53575705))) (cb (cb (cl 57189367) (cl 61595551)) (cb (cl 61948063) (cl 67092501)))) (cb (cb (cb (cl 67444765) (cl 67631065)) (cb (cl 76546045) (cl 81001465))) (cb (cb (cl 81001471) (cl 82776821)) (cb (cl 83552701) (cl 89157511)))))) (cb (cb (cb (cb (cb (cl 90166525) (cl 93657853)) (cb (cl 99876861) (cl 105250813))) (cb (cb (cl 111212287) (cl 116067253)) (cb (cl 123191101) (cl 124854271)))) (cb (cb (cb (cl 134339551) (cl 135262141)) (cb (cl 139407391) (cl 149857321))) (cb (cb (cl 154821151) (cl 159383545)) (cb (cl 161644525) (cl 167105401))))) (cb (cb (cb (cb (cl 184548841) (cl 195591937)) (cb (cl 201301245) (cl 205709311))) (cb (cb (cl 206868553) (cl 206871967)) (cb (cl 215980249) (cl 217209721)))) (cb (cb (cb (cl 217658773) (cl 246382201)) (cb (cl 249708541) (cl 251675893))) (cb (cb (cl 257060191) (cl 268503071)) (cb (cl 268679101) (cl 270266365))))))) (cb (cb (cb (cb (cb (cb (cl 270477223) (cl 272060413)) (cb (cl 281421823) (cl 288587743))) (cb (cb (cl 290257567) (cl 309615937)) (cb (cl 318767089) (cl 323485663)))) (cb (cb (cb (cl 334210801) (cl 356586007)) (cb (cl 369097681) (cl 374587327))) (cb (cb (cl 399506941) (cl 400504843)) (cb (cl 402650111) (cl 416112583))))) (cb (cb (cb (cb (cl 420117541) (cl 432013297)) (cb (cl 436380973) (cl 440419327))) (cb (cb (cl 446170621) (cl 492764401)) (cb (cl 499511293) (cl 503351791)))) (cb (cb (cb (cl 540954445) (cl 572731387)) (cb (cl 575949481) (cl 580473853))) (cb (cb (cl 599687161) (cl 619231873)) (cb (cl 620681209) (cl 637534177)))))) (cb (cb (cb (cb (cb (cl 646971325) (cl 721329457)) (cb (cl 738195361) (cl 802193401))) (cb (cb (cl 805304569) (cl 832225165)) (cb (cl 840235081) (cl 857227129)))) (cb (cb (cb (cl 864026593) (cl 880838653)) (cb (cl 889837567) (cl 910237183))) (cb (cb (cl 923856253) (cl 991067647)) (cb (cl 1073733601) (cl 1231017133))))) (cb (cb (cb (cb (cl 1238557183) (cl 1292566783)) (cb (cl 1295908861) (cl 1431306745))) (cb (cb (cl 1604386801) (cl 1610407933)) (cb (cl 1610600005) (cl 1645340401)))) (cb (cb (cb (cl 1664450329) (cl 1820474365)) (cb (cl 1847712511) (cl 1857847951))) (cb (cb (cl 2073684481) (cl 2146960063)) (cb (cl 2308485911) (cl 2430205951))))))))))) (cb (cb (cb (cb (cb (cb (cb (cb (cb (cb (cl 2591817727) (cl 3060809473)) (cb (cl 3086983363) (cl 3221219327))) (cb (cb (cl 3446046847) (cl 3489633463)) (cb (cl 3531467041) (cl 3724065977)))) (cb (cb (cb (cl 4327993343) (cl 4328487671)) (cb (cl 4860411853) (cl 4898049901))) (cb (cb (cl 4929054847) (cl 5769609343)) (cb (cl 5994134527) (cl 6441271103))))) (cb (cb (cb (cb (cl 7063622143) (cl 8655628831)) (cb (cl 9061924831) (cl 9594994621))) (cb (cb (cl 9796099801) (cl 10696165321)) (cb (cl 11450458111) (cl 13341374401)))) (cb (cb (cb (cl 14470926367) (cl 18123849661)) (cb (cl 18473427457) (cl 19189989241))) (cb (cb (cl 19818594241) (cl 27648641023)) (cb (cl 34359738337) (cl 37966308541)))))) (cb (cb (cb (cb (cb (cl 38379978481) (cl 39637188481)) (cb (cl 40491050461) (cl 51395453023))) (cb (cb (cl 51539607551) (cl 55286443543)) (cb (cl 55287578623) (cl 79274376961)))) (cb (cb (cb (cl 137437904893) (cl 157729755103)) (cb (cl 158548754173) (cl 206158036927))) (cb (cb (cl 238370683885) (cl 274875744253)) (cb (cl 274875809785) (cl 313496591623))))) (cb (cb (cb (cb (cl 369300078463) (cl 854004334591)) (cb (cl 1576252996897) (cl 2117831362687))) (cb (cb (cb (cl 5) (cl 59)) (cb (cl 132) (cl 227))) (cb (cb (cl 261) (cl 381)) (cb (cl 563) (cl 660))))) (cb (cb (cb (cb (cl 779) (cl 883)) (cb (cl 1233) (cl 1301))) (cb (cb (cl 1302) (cl 1424)) (cb (cl 1425) (cl 1924)))) (cb (cb (cb (cl 1926) (cl 2205)) (cb (cl 2281) (cl 2706))) (cb (cb (cl 2708) (cl 2929)) (cb (cl 3205) (cl 3208)))))))) (cb (cb (cb (cb (cb (cb (cb (cl 3332) (cl 3849)) (cb (cl 3850) (cl 3971))) (cb (cb (cl 4111) (cl 4567)) (cb (cl 5145) (cl 5152)))) (cb (cb (cb (cl 5892) (cl 6412)) (cb (cl 6414) (cl 6533))) (cb (cb (cl 6534) (cl 6967)) (cb (cl 7042) (cl 7696))))) (cb (cb (cb (cb (cl 7704) (cl 8221)) (cb (cl 8322) (cl 8963))) (cb (cb (cl 8965) (cl 10242)) (cb (cl 10265) (cl 10393)))) (cb (cb (cb (cl 10891) (cl 11653)) (cb (cl 12938) (cl 14083))) (cb (cb (cl 15377) (cl 15379)) (cb (cl 15380) (cl 15384)))))) (cb (cb (cb (cb (cb (cl 15500) (cl 15502)) (cb (cl 17927) (cl 19321))) (cb (cb (cl 19561) (cl 20484)) (cb (cl 20485) (cl 20489)))) (cb (cb (cb (cl 20613) (cl 20627)) (cb (cl 20635) (cl 21252))) (cb (cb (cl 21893) (cl 23055)) (cb (cl 23056) (cl 23067))))) (cb (cb (cb (cb (cl 24323) (cl 24327)) (cb (cl 25617) (cl 25618))) (cb (cb (cl 25743) (cl 26242)) (cb (cl 26246) (cl 26882)))) (cb (cb (cb (cl 26884) (cl 28164)) (cb (cl 28387) (cl 30739))) (cb (cb (cl 30854) (cl 30863)) (cb (cl 30865) (cl 31364))))))) (cb (cb (cb (cb (cb (cb (cl 32004) (cl 33285)) (cb (cl 33288) (cl 34591))) (cb (cb (cl 35849) (cl 35970)) (cb (cl 35972) (cl 36601)))) (cb (cb (cb (cl 37369) (cl 40990)) (cb (cl 40993) (cl 41112))) (cb (cb (cl 42371) (cl 43531)) (cb (cl 43535) (cl 43539))))) (cb (cb (cb (cb (cl 46098) (cl 46213)) (cb (cl 46216) (cl 47362))) (cb (cb (cl 48642) (cl 50209)) (cb (cl 51338) (cl 51842)))) (cb (cb (cb (cl 53725) (cl 55207)) (cb (cl 55717) (cl 56767))) (cb (cb (cl 60961) (cl 61462)) (cb (cl 61468) (cl 62082)))))) (cb (cb (cb (cb (cb (cl 62084) (cl 62088)) (cb (cl 62723) (cl 62724))) (cb (cb (cl 62728) (cl 65773)) (cb (cl 65785) (cl 66570)))) (cb (cb (cb (cl 72643) (cl 73201)) (cb (cl 73213) (cl 76343))) (cb (cb (cl 76802) (cl 81935)) (cb (cl 82570) (cl 82690))))) (cb (cb (cb (cb (cl 84485) (cl 87045)) (cb (cl 87053) (cl 87055))) (cb (cb (cl 87056) (cl 92182)) (cb (cl 97283) (cl 103682)))) (cb (cb (cb (cl 104962) (cl 104964)) (cb (cl 105625) (cl 107522))) (cb (cb (cl 111433) (cl 112649)) (cb (cl 124163) (cl 125443))))))))) (cb (cb (cb (cb (cb (cb (cb (cb (cl 125446) (cl 128007)) (cb (cl 143370) (cl 154723))) (cb (cb (cl 163866) (cl 165122)) (cb (cl 165126) (cl 165463)))) (cb (cb (cb (cl 166405) (cl 168971)) (cb (cl 168974) (cl 174088))) (cb (cb (cl 174092) (cl 184330)) (cb (cl 184332) (cl 195967))))) (cb (cb (cb (cb (cl 204814) (cl 204816)) (cb (cl 216967) (cl 225283))) (cb (cb (cl 245772) (cl 256004)) (cb (cl 256007) (cl 272287)))) (cb (cb (cb (cl 286722) (cl 286729)) (cb (cl 301927) (cl 304921))) (cb (cb (cl 313941) (cl 389821)) (cb (cl 391933) (cl 393165)))))) (cb (cb (cb (cb (cb (cl 492487) (cl 492511)) (cb (cl 492541) (cl 524253))) (cb (cb (cl 603853) (cl 855241)) (cb (cl 867871) (cl 1048507)))) (cb (cb (cb (cl 1049527) (cl 1056765)) (cb (cl 1102465) (cl 1127325))) (cb (cb (cl 1160185) (cl 1224703)) (cb (cl 1263607) (cl 1441525))))) (cb (cb (cb (cb (cl 1508671) (cl 1514973)) (cb (cl 1700701) (cl 1776967))) (cb (cb (cl 1818493) (cl 2017213)) (cb (cl 2099053) (cl 2204929)))) (cb (cb (cb (cl 2254649) (cl 2267641)) (cb (cl 2320369) (cl 2401261))) (cb (cb (cl 2474881) (cl 2489905)) (cb (cl 2991103) (cl 3017341))))))) (cb (cb (cb (cb (cb (cb (cl 3029945) (cl 3080185)) (cb (cl 3121087) (cl 3121145))) (cb (cb (cl 3133693) (cl 3305047)) (cb (cl 3401401) (cl 3405823)))) (cb (cb (cb (cl 3485893) (cl 3559447)) (cb (cl 3566845) (cl 3628483))) (cb (cb (cl 3636985) (cl 3849721)) (cb (cl 3897727) (cl 3940351))))) (cb (cb (cb (cb (cl 4034425) (cl 4509241)) (cb (cl 4802521) (cl 4810969))) (cb (cb (cl 4838521) (cl 4886009)) (cb (cl 4949761) (cl 5223037)))) (cb (cb (cb (cl 5953951) (cl 5965921)) (cb (cl 6034681) (cl 6034687))) (cb (cb (cl 6059893) (cl 6427129)) (cb (cl 6463537) (cl 6578173)))))) (cb (cb (cb (cb (cb (cl 6696961) (cl 6742009)) (cb (cl 6881551) (cl 6915823))) (cb (cb (cl 6971791) (cl 7266169)) (cb (cl 7699441) (cl 8100409)))) (cb (cb (cb (cl 8388089) (cl 8388091)) (cb (cl 8470525) (cl 8501881))) (cb (cb (cl 8851321) (cl 9059551)) (cb (cl 9295261) (cl 9605041))))) (cb (cb (cb (cb (cl 9621937) (cl 9772017)) (cb (cl 9807247) (cl 9899521))) (cb (cb (cl 10444957) (cl 10446073)) (cb (cl 10721881) (cl 11681341)))) (cb (cb (cb (cl 11705081) (cl 11931841)) (cb (cl 12119785) (cl 12119805))) (cb (cb (cl 12304381) (cl 12854257)) (cb (cl 13028605) (cl 13029373)))))))) (cb (cb (cb (cb (cb (cb (cb (cl 13156345) (cl 13393921)) (cb (cl 13604853) (cl 13789417))) (cb (cb (cl 15277783) (cl 15278023)) (cb (cl 15398881) (cl 16030489)))) (cb (cb (cb (cl 16792441) (cl 16842925)) (cb (cl 16864249) (cl 17564353))) (cb (cb (cl 17727481) (cl 17998765)) (cb (cl 18139801) (cl 18710461))))) (cb (cb (cb (cb (cl 18985969) (cl 19391373)) (cb (cl 19541245) (cl 19544023))) (cb (cb (cl 19544033) (cl 19614487)) (cb (cl 20892145) (cl 21443761)))) (cb (cb (cb (cl 21443767) (cl 22288213)) (cb (cl 23065723) (cl 23065849))) (cb (cb (cl 23411705) (cl 23863681)) (cb (cl 23928577) (cl 23928823)))))) (cb (cb (cb (cb (cb (cl 24374767) (cl 24948607)) (cb (cl 25069465) (cl 25071613))) (cb (cb (cl 25162609) (cl 25165761)) (cb (cl 26788321) (cl 27209705)))) (cb (cb (cb (cl 27211765) (cl 27502591)) (cb (cl 27589591) (cl 28867581))) (cb (cb (cl 28870653) (cl 29021905)) (cb (cl 29031143) (cl 29031165))))) (cb (cb (cb (cb (cl 29043421) (cl 29094283)) (cb (cl 29094431) (cl 30555565))) (cb (cb (cl 30797617) (cl 30975805)) (cb (cl 31096621) (cl 31453727)))) (cb (cb (cb (cl 31459487) (cl 33546261)) (cb (cl 33550273) (cl 33584881))) (cb (cb (cl 36081661) (cl 37126141)) (cb (cl 37177465) (cl 37971961))))))) (cb (cb (cb (cb (cb (cb (cl 38487769) (cl 38490097)) (cb (cl 38492641) (cl 38492665))) (cb (cb (cl 38705281) (cl 38708185)) (cb (cl 38782745) (cl 38782747)))) (cb (cb (cb (cl 38790643) (cl 39091111)) (cb (cl 39190111) (cl 40184831))) (cb (cb (cl 40787545) (cl 41780863)) (cb (cl 42887533) (cl 44576425))))) (cb (cb (cb (cb (cl 46131697) (cl 49938169)) (cb (cl 50331489) (cl 53577721))) (cb (cb (cl 53995057) (cl 54515965)) (cb (cl 62193241) (cl 64121983)))) (cb (cb (cb (cl 67088257) (cl 67092491)) (cb (cl 67633141) (cl 69703693))) (cb (cb (cl 72147967) (cl 74251933)) (cb (cl 74850361) (cl 76980193)))))) (cb (cb (cb (cb (cb (cl 78176191) (cl 78182221)) (cb (cl 83221321) (cl 84693721))) (cb (cb (cl 85775065) (cl 89472889)) (cb (cl 89473009) (cl 96944689)))) (cb (cb (cb (cl 98418685) (cl 100277245)) (cb (cl 100646905) (cl 103423381))) (cb (cb (cl 104228863) (cl 106229911)) (cb (cl 106626943) (cl 107151409))))) (cb (cb (cb (cb (cl 108827321) (cl 108838831)) (cb (cl 108844927) (cl 114131053))) (cb (cb (cl 124862431) (cl 127255423)) (cb (cl 134176513) (cl 134889529)))) (cb (cb (cb (cl 135241721) (cl 135249791)) (cb (cl 135262129) (cl 135266281))) (cb (cb (cl 139407385) (cl 140012701)) (cb (cl 143381311) (cl 144295933)))))))))) (cb (cb (cb (cb (cb (cb (cb (cb (cb (cl 145111753) (cl 146538493)) (cb (cl 148504063) (cl 149700721))) (cb (cb (cl 151895047) (cl 153092089)) (cb (cl 153877141) (cl 155023123)))) (cb (cb (cb (cl 156364441) (cl 159354367)) (cb (cl 160479223) (cl 162002941))) (cb (cb (cl 165553641) (cl 167783929)) (cb (cl 178945777) (cl 184526665))))) (cb (cb (cb (cb (cl 185830461) (cl 199753721)) (cb (cl 200554489) (cl 200802289))) (cb (cb (cl 201326193) (cl 205668223)) (cb (cl 208461823) (cl 208608577)))) (cb (cb (cb (cl 214302817) (cl 216326125)) (cb (cl 217654641) (cl 217654643))) (cb (cb (cl 217677661) (cl 222424573)) (cb (cl 224190991) (cl 227791477)))))) (cb (cb (cb (cb (cb (cl 230939647) (cl 232134505)) (cb (cl 232175263) (cl 232754553))) (cb (cb (cl 232782093) (cl 246337477)) (cb (cl 249723391) (cl 249738685)))) (cb (cb (cb (cl 249756505) (cl 254510845)) (cb (cl 259241725) (cl 268386289))) (cb (cb (cl 269779057) (cl 270499581)) (cb (cl 270524257) (cl 270524281))))) (cb (cb (cb (cb (cl 270532561) (cl 278814769)) (cb (cl 286762621) (cl 288591865))) (cb (cb (cl 290223505) (cl 290223511)) (cb (cl 299367391) (cl 299401441)))) (cb (cb (cb (cl 306184177) (cl 307754281)) (cb (cl 307754287) (cl 307941145))) (cb (cb (cl 308868607) (cl 309642301)) (cb (cl 310046245) (cl 310506271))))))) (cb (cb (cb (cb (cb (cb (cl 312645625) (cl 312645631)) (cb (cl 312728881) (cl 312728887))) (cb (cb (cl 312762367) (cl 323289049)) (cb (cl 323968577) (cl 324005881)))) (cb (cb (cb (cl 324009977) (cl 331107281)) (cb (cl 332946247) (cl 335550925))) (cb (cb (cl 357826561) (cl 358004089)) (cb (cl 358050943) (cl 369053329))))) (cb (cb (cb (cb (cl 371660921) (cl 371669951)) (cb (cl 390004645) (cl 394192381))) (cb (cb (cl 399434297) (cl 399507441)) (cb (cl 401111485) (cl 401531065)))) (cb (cb (cb (cl 401604337) (cl 401604577)) (cb (cl 402602489) (cl 402650001))) (cb (cb (cl 402651967) (cl 402652385)) (cb (cl 411390973) (cl 411418621)))))) (cb (cb (cb (cb (cb (cl 413743933) (cl 416940031)) (cb (cl 428559721) (cl 435309281))) (cb (cb (cl 436207609) (cl 438859393)) (cb (cl 442665451) (cl 444849145)))) (cb (cb (cb (cl 445865983) (cl 448381981)) (cb (cl 461881247) (cl 461928127))) (cb (cb (cl 464269009) (cl 465509105)) (cb (cl 465566707) (cl 495584437))))) (cb (cb (cb (cb (cl 497471485) (cl 499358401)) (cb (cl 499417081) (cl 499431497))) (cb (cb (cl 499446781) (cl 499477369)) (cb (cl 499513009) (cl 503351785)))) (cb (cb (cb (cl 509021689) (cl 517017121)) (cb (cl 518483449) (cl 532579057))) (cb (cb (cl 536772577) (cl 539558113)) (cb (cl 540532729) (cl 541048513)))))))) (cb (cb (cb (cb (cb (cb (cb (cl 544120825) (cl 557627281)) (cb (cl 557629537) (cl 562843645))) (cb (cb (cl 567279481) (cl 580412281)) (cb (cl 585628657) (cl 585628663)))) (cb (cb (cb (cl 607584253) (cl 612228103)) (cb (cl 614695303) (cl 615508567))) (cb (cb (cl 615882289) (cl 615882361)) (cb (cl 616131871) (cl 619284601))))) (cb (cb (cb (cb (cl 619331041) (cl 620092489)) (cb (cl 620678845) (cl 620680609))) (cb (cb (cl 621012541) (cl 625340413)) (cb (cl 625457773) (cl 625488253)))) (cb (cb (cb (cl 646283377) (cl 646578097)) (cb (cl 646578103) (cl 648011761))) (cb (cb (cl 667428863) (cl 671101849)) (cb (cl 713260087) (cl 738106657)))))) (cb (cb (cb (cb (cb (cl 749174653) (cl 749266943)) (cb (cl 769560817) (cl 799013881))) (cb (cb (cl 799014881) (cl 802222969)) (cb (cl 803062129) (cl 803208673)))) (cb (cb (cb (cl 803209153) (cl 805204977)) (cb (cl 805300001) (cl 805300003))) (cb (cb (cl 805304831) (cl 822686581)) (cb (cl 822781945) (cl 857119441))))) (cb (cb (cb (cb (cl 857211325) (cl 870618431)) (cb (cl 870688765) (cl 872408365))) (cb (cb (cl 872761945) (cl 877718785)) (cb (cl 896763961) (cl 928538017)))) (cb (cb (cb (cl 928824325) (cl 931068925)) (cb (cl 931135481) (cl 985525693))) (cb (cb (cl 991168873) (cl 994942969)) (cb (cl 998862993) (cl 998893561))))))) (cb (cb (cb (cb (cb (cb (cl 999026017) (cl 1006703591)) (cb (cl 1018043377) (cl 1073545153))) (cb (cb (cl 1081065457) (cl 1082097025)) (cb (cl 1115254561) (cl 1115259073)))) (cb (cb (cb (cl 1151898961) (cl 1154383871)) (cb (cl 1160947705) (cl 1161033721))) (cb (cb (cl 1215102205) (cl 1224605689)) (cb (cl 1229390605) (cl 1231764577))))) (cb (cb (cb (cb (cl 1240184977) (cl 1240184983)) (cb (cl 1241361217) (cl 1250915545))) (cb (cb (cl 1250976505) (cl 1275068353)) (cb (cl 1293942649) (cl 1296023521)))) (cb (cb (cb (cl 1296023551) (cl 1296038287)) (cb (cl 1342203697) (cl 1426557823))) (cb (cb (cl 1476213313) (cl 1476390721)) (cb (cl 1498349305) (cl 1527153661)))))) (cb (cb (cb (cb (cb (cl 1551229663) (cl 1572357151)) (cb (cl 1598029761) (cl 1606417345))) (cb (cb (cl 1606418305) (cl 1610283007)) (cb (cl 1610416127) (cl 1610600421)))) (cb (cb (cb (cl 1610609137) (cl 1645563889)) (cb (cl 1714238881) (cl 1714552831))) (cb (cb (cl 1728053185) (cl 1741270207)) (cb (cl 1741377529) (cl 1744816729))))) (cb (cb (cb (cb (cl 1745523889) (cl 1755437569)) (cb (cl 1765639933) (cl 1779675133))) (cb (cb (cl 1793527921) (cl 1857648649)) (cb (cl 1862036431) (cl 1916416297)))) (cb (cb (cb (cl 1982135293) (cl 1989885937)) (cb (cl 1997787121) (cl 1998052033))) (cb (cb (cl 2013407181) (cl 2065629181)) (cb (cl 2147090305) (cl 2147467201))))))))) (cb (cb (cb (cb (cb (cb (cb (cb (cl 2164194271) (cl 2321649151)) (cb (cl 2395211647) (cl 2997067763))) (cb (cb (cl 3077869721) (cl 3084522247)) (cb (cl 3153539071) (cl 3209166847)))) (cb (cb (cb (cl 3220676611) (cl 3220827647)) (cb (cl 3428908927) (cl 4026814367))) (cb (cb (cl 4293924223) (cl 4310687713)) (cb (cl 4311534463) (cl 4617535487))))) (cb (cb (cb (cb (cl 4618452991) (cl 4644143017)) (cb (cl 4644143101) (cl 4688652745))) (cb (cb (cl 4689194977) (cl 4860411901)) (cb (cl 4954629181) (cl 4954648573)))) (cb (cb (cb (cl 4965146623) (cl 4966041727)) (cb (cl 5220859693) (cl 5348082661))) (cb (cb (cl 5726265085) (cl 5994135527)) (cb (cl 6169774111) (cl 6205329407)))))) (cb (cb (cb (cb (cb (cl 6308185081) (cl 6441353221)) (cb (cl 6441664507) (cl 6442400253))) (cb (cb (cl 6442438653) (cl 6582566893)) (cb (cl 6582566911) (cl 6674236507)))) (cb (cb (cb (cl 6857817853) (cl 6910533803)) (cb (cl 6979266925) (cl 7021750333))) (cb (cb (cl 7062934081) (cl 8521777213)) (cb (cl 8621375425) (cl 8621391871))))) (cb (cb (cb (cb (cl 8656975343) (cl 8657042431)) (cb (cl 9076342783) (cl 9236905981))) (cb (cb (cl 9286596541) (cl 9797816761)) (cb (cl 9858109693) (cl 9909258361)))) (cb (cb (cb (cl 9909297145) (cl 10042574341)) (cb (cl 10441719385) (cl 11539218685))) (cb (cb (cl 11988269053) (cl 12614156287)) (cb (cl 12616370161) (cl 12784138007))))))) (cb (cb (cb (cb (cb (cb (cl 12882706441) (cl 12882796543)) (cb (cl 12882804607) (cl 12883329013))) (cb (cb (cl 12884800505) (cl 12884877305)) (cb (cl 12884877307) (cl 13165133785)))) (cb (cb (cb (cl 13165133791) (cl 13348473013)) (cb (cl 13715635705) (cl 13715635711))) (cb (cb (cl 13715636221) (cl 13822725247)) (cb (cl 13956919807) (cl 14043500665))))) (cb (cb (cb (cb (cl 14898167743) (cl 15856492543)) (cb (cl 17043554425) (cl 17314084861))) (cb (cb (cl 18324048187) (cl 18471673711)) (cb (cl 18473811961) (cl 18983154271)))) (cb (cb (cb (cl 19592199601) (cl 19592200063)) (cb (cl 19861779967) (cl 19864184671))) (cb (cb (cl 20245525231) (cl 20883438769)) (cb (cl 22900903933) (cl 23081254897)))))) (cb (cb (cb (cb (cb (cl 23082543103) (cl 23976538105)) (cb (cl 23976538111) (cl 24432064927))) (cb (cb (cl 24592361101) (cl 25232740321)) (cb (cl 25232740327) (cl 25765412881)))) (cb (cb (cb (cl 25766621181) (cl 25766658025)) (cb (cl 25769601009) (cl 25769754613))) (cb (cb (cl 26682748801) (cl 27431271421)) (cb (cl 27431272441) (cl 27431272447))))) (cb (cb (cb (cb (cl 28087001329) (cl 29796335485)) (cb (cl 31712985085) (cl 33091115041))) (cb (cb (cl 34355511289) (cl 34628169721)) (cb (cl 34628169727) (cl 36247699321)))) (cb (cb (cb (cl 36301325041) (cl 36947623921)) (cb (cl 37153079167) (cl 39184399201))) (cb (cb (cl 39417020287) (cl 39723540991)) (cb (cl 39728369341) (cl 41766877537)))))))) (cl 10264)))) (cl 644)))) (cb (cb (cb (cb (cb (cb (cb (cb (cb (cb (cb (cb (cb (cl 45801807865) (cl 45801807871)) (cb (cl 49184722201) (cl 49251846271))) (cb (cb (cl 49257517153) (cl 49352355967)) (cb (cl 50456625151) (cl 51530825761)))) (cb (cb (cb (cl 51530825767) (cl 51533242361)) (cb (cl 51533316049) (cl 51539202017))) (cb (cb (cl 51539509225) (cl 53365497601)) (cb (cl 54862542841) (cl 54865689607))))) (cb (cb (cb (cb (cl 56174002657) (cl 59592670969)) (cb (cl 63425970169) (cl 63937667071))) (cb (cb (cl 66178158853) (cl 68711022577)) (cb (cl 68719476673) (cl 73895247841)))) (cb (cb (cb (cl 75932617081) (cl 76759956991)) (cb (cl 78368798401) (cl 78368798407))) (cb (cb (cl 78650589727) (cl 79274377087)) (cb (cl 79447081981) (cl 79456738687)))))) (cb (cb (cb (cb (cb (cl 83533755073) (cl 83533755103)) (cb (cl 91603615729) (cl 98369444401))) (cb (cb (cl 98515034305) (cl 98515034311)) (cb (cl 98704711933) (cl 100931600383)))) (cb (cb (cb (cl 106730995201) (cl 106730995207)) (cb (cl 109731379213) (cl 110572887085))) (cb (cb (cl 119185341937) (cl 119185341943)) (cb (cl 127875334141) (cl 137422045153))))) (cb (cb (cb (cb (cl 147790495681) (cl 158548753921)) (cb (cl 158894163961) (cl 183207231457))) (cb (cb (cl 183207329791) (cl 184683593725)) (cb (cl 195475668991) (cl 197030068621)))) (cb (cb (cb (cl 201863200765) (cl 206132150143)) (cb (cl 213474207061) (cl 274842255487))) (cb (cb (cl 295580991361) (cl 311066329087)) (cb (cl 317788327921) (cl 390951337981))))))) (cl 5129)) (cl 30734)) (cb (cl 3842) (cl 21124))) (cb (cl 21764) (cl 23046))) (cb (cb (cl 46082) (cb (cb (cl 46090) (cl 772)) (cb (cl 2696) (cb (cl 20624) (cl 46087))))) (cb (cl 7684) (cl 21122)))) (cb (cb (cl 1282) (cb (cb (cb (cb (cl 87044) (cl 122886)) (cb (cl 4039933) (cl 32319487))) (cl 41602)) (cl 163))) (cb (cb (cl 40980) (cb (cl 536866807) (cb (cb (cl 833988607) (cb (cb (cb (cb (cb (cl 394026594823) (cl 409095110653)) (cb (cl 426948414121) (cl 427002166783))) (cb (cb (cl 459162852991) (cl 549685559293)) (cb (cl 549751619569) (cl 594342178687)))) (cb (cb (cb (cl 788053189645) (cl 1099503239137)) (cb (cl 1099503239167) (cl 1188684357373))) (cb (cb (cl 1576106379289) (cl 1614905606125)) (cb (cl 1708008669181) (cl 2029627174417))))) (cl 191))) (cl 15365)))) (cl 10250)))) (cb (cb (cb (cl 10260) (cb (cb (cl 4193785) (cl 51210)) (cl 1048447))) (cb (cb (cb (cb (cl 15370) (cl 780287)) (cb (cl 5591041) (cl 1073733613))) (cb (cb (cb (cl 2573) (cl 5256)) (cb (cl 43530) (cl 51209))) (cb (cb (cl 421885) (cl 18137887)) (cb (cb (cl 1663) (cl 6530)) (cb (cl 10259) (cl 23049)))))) (cb (cb (cb (cb (cb (cl 30856) (cl 41607)) (cb (cl 42250) (cl 46092))) (cb (cb (cl 48767) (cl 51213)) (cb (cl 70457) (cl 81946)))) (cb (cb (cb (cl 92171) (cl 128002)) (cb (cl 133124) (cl 133127))) (cb (cb (cl 299005) (cl 731711)) (cb (cl 786271) (cl 44728351))))) (cl 2096893)))) (cb (cb (cl 2568) (cb (cb (cb (cl 2692) (cl 10258)) (cb (cb (cb (cl 310377607) (cl 381820927)) (cl 656)) (cl 46088))) (cl 2576))) (cb (cb (cb (cb (cb (cl 10380) (cl 15369)) (cb (cl 15493) (cl 25607))) (cb (cb (cl 25730) (cl 40977)) (cb (cl 43527) (cl 46085)))) (cb (cb (cb (cl 143363) (cl 2373247)) (cl 651)) (cl 51208))) (cl 10252)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,53,47,59,79,61,97,73,67,83,71,113,107,131,89,151,101,103,167,109,127,157,173,163,139,149,181,211,283,137,197,313,269,223,233,179,191,281,229,227,271,563,199,251,277,239,193,307,379,317,241,293,373,311,331,257,367,347,349,409,821,419,337,509,449,401,389,677,383,647,557,541,443,709,263,457,467,421,479,569,941,397,487,353,491,359,653,673,503,829,577,761,619,431,839,1013,641,751,683,463,1187,461,1877,631,743,439,1129,433,739,1289,719,997,1123,1571,887,1063,857,991,1681,1033,547,983,2153,607,661,659,3529,523,1153,2633,521,499,919,593,1201,643,617,1777,1171,1151,937,1447,1607,1109,3149,1091,1237,1051,1021,1493,859,1823,773,1367,1319,2543,1307,1223,1103,1381,1867,947,3571,571,1087,1499,811,1733,971,883,877,1277,10909,1009,3361,787,1321,587,809,733,769,613,853,967,1543,1019,2099,863,2551,1931,1531,2137,5669,1987,2609,4603,3779,1511,7949,1031,1283,701,1451,1423,2011,2053,4591,11071,2683,827,3391,599,3137,2531,2503,1097,4889,1567,3557,1811,1789,4241,5051,7817,2969,2017,727,1723,1399,1217,1213,5969,3673,4507,881,1721,7247,6101,3023,7829,9403,6199,3299,5059,2207,3931,1483,3079,1627,3869,2251,11183,1453,2111,2113,1409,1487,2579,2389,2887,2351,911,2339,3109,1889,1093,1609,2803,1429,1901,2789,13841,2287,2663,601,2357,1373,1693,2341,3389,929,1873,1291,1847,2213,1667,7741,1747,2267,2081,2293,10357,8321,4253,7213,1783,1549,3067,3623,823,2953,6571,3271,1663,1061,5003,3163,2677,1621,5197,953,46141,3569,4271,3019,1601,1699,6089,2069,3517,6091,9007,2699,1999,2767,2437,2939,37831,1933,4219,2243,5693,1117,10993,4987,2971,5371,8629,5879,4217,2617,3889,4999,6229,17957,104347,1583,6689,16381,6971,12899,10331,1973,4243,14639,5237,6113,797,3313,2273,8123,2749,1039,9263,1361,1669,1951,6803,1759,2027,20333,10513,2129,4817,1523,3727,3127,29959,12619,6599,10939,2269,2879,3259,9857,757,9901,12241,5623,6197,3461,2063,1279,17359,2963,14387,9173,12659,5527,5671,2707,7193,3701,7349,12433,11251,4723,977,8297,1801,2477,3631,17291,3037,3929,7129,2447,3217,10159,2689,7879,8737,2801,7681,2161,3089,1697,5923,3511,6827,5737,19801,8627,72313,2473,106397,1439,9377,77863,2659,15083,6361,10867,15131,32233,1259,12809,2837,19991,4289,70901,2237,14327,691,1249,3767,1297,5779,7237,110023,6247,1597,11887,2309,3181,10691,2671,6563,4423,4099,1741,22577,12907,22739,3671,1753,6133,3257,4871,3677,6427,1303,8467,2687,6421,8233,5987,2621,7559,39503,4993,3301,1979,3119,6869,8501,9167,3541,3307,11701,4937,5351,4049,3911,15661,1997,907,2777,7591,3011,3499,1301,6451,3659,3547,13381,1181,9001,3877,9949,16693,1163,15349,6131,1229,4307,8923,6397,1613,1831,3329,4327,40591,3919,9293,3539,1553,8941,33601,23879,21407,36857,2297,13043,12347,3583,31883,1709,12757,6221,2039,20323,1879,102061,2029,3373,20897,3469,14447,40993,64811,16649,25799,5113,4451,93179,28627,439063,9241,71719,1427,3167,725723,241807,958289,513053,13291,326449,90703,196579,1027003,197341,18041,20921,24169,8221,40357,255847,80513,468371,17729,519427,65437,58439,258443,24109,18583,857419,92369,75937,33773,127033,66587,2861,42821,6277,210437,3719,5483,50459,11633,596707,43661,159407,23227,58741,107881,2372141,36979,2851,212671,3821,2393,25097,9967,13729,114769,72053,194309,194989,27617,5701,9619,11351,421559,12449,402559,10243,32203,18719,577007,559201,716173,122011,107057,22073,35107,9479,9133,4691,3457,4001,50423,8831,8363,21841,149867,66499,28867,53173,8237,4159,303529,28961,13217,5023,7013,99497,5399,172969,4597,4877,5179,55813,7481,7057,60737,27103,5647,85037,48341,45659,13199,58549,97973,7151,8677,27239,39779,41687,125743,213589,8669,6163,1433,30829,7937,26849,700751,44843,2311333,31013,1389587,16349,14633,1657,16139,386303,172259,7187,196171,195281,9719,47387,145687,6343,113089,287801,4127,598487,1579051,390211,76283,6389,59567,4261,114901,267727,1871447,1861,117353,8107219,11621,13093,77617,16223,16883,4673,23917,4153,16069,4951,10139,11813,18427,12437,76387,11003,21227,4991303,13187,3041,5147,3559,82699,101483,287219,472541,17837,32423,2557,66697,3169,11321,752299,704303,25939,8017,3463,22147,236507,227569,2719,3881,12697,4909,78191,348731,9791,280373,7867,38639,3229,24337,184879,21997,5119,96289,51839,1801913,135617,2203,30097,141443,28031,16067,16799,24413,12823,6521,9811,20359,234463,15443,1212121,46489,18379,63391,15551,188273,230353,20879,2927,7669,51349,104119,24181,2239,3851,4621,28771,382253,9461,13963,29851,24821,12037,88747,19571,3413,13619,28591,26489,36709,9199,50817757,8009,7811,3643,38651,39181,6733,77471,10333,8821,2087,55243,65269,1185697,14891,19301,446123,2833,2684611,10133,28597,75917,73061,79159,4561,426193,11347909,93893,15991,18401,12868027,18947,6761,1913,17609,2198003,675187,127597,523793,55163,22613,182803,80527,99089,145177,11393,4457,24023,42643,74887,6011,1076297,72221,544171,177091,4643,2417,73523,70667,173267,11437,80447,13171,49739,147229,332467,13789,288853,42509,47857,182239,7333,38327,78203,2207017,9029,14009,3251,25469,80683,6607,198571,9721,26561,10009,2347,15601,7351,21157,7759,16603,2549,10663,8219,23537,21023,72953,6857,38047,4363,3923,5309,158017,80909,1742249,1457419,56671,378823,2539,4441,245899,35797,11119,2819,180751,96527,3433,623221,27793,122131,64717,29423,16451,117731,38449,42461,11959,182027,5107,10837,2383,7877,4549,47293,170123,36319,43013,20549,89491,3761,41243,27917,5087,3847,3833,13553,94613,24419,3798107,208213,224131,134339,387853,3331,13177,606311,118799,2741,6313,47148307,4463,8329,29153,8089,11471,3527,35879,73277,19717,16561,892439,156371,32839,6203,1430279,119653,284413,89273,3337777,4337,9103,4073,7019,15173,26189,11069,207497,5749,11597,4733,207811,8273,10937,89527,44101,27138301,19458107,2617067,18713,3175591,13367,3623821,13331,244753,4177,81071,537001,99793,12683863,21304891,40801,6299,1279661,2467,15277,1312093,816401,24671,10321,361223,40093,8263,153269,78157,201491,14281,16763,11681,12917,10949,60337,30011,8707,18517,28069,12301,9277,303469,6961,17231,10979,11987,292661,17387,84463,2441,59729,37783,453571,22201,9497,7253,376793,372943,923453,32141,58271,6959,3061,7069,13997,225263,1029481,32299,1811683,26227,191071,254489,211969,1192417,31469,13261,370571,15331,1049,211663,5813,1238771,1457891,11467,8191,195479,41947,23563,51169,400739,4447,13691,245591,100769,20399,4481,6997057,15731,125107,150779,317197,9349,16703,4229,38279,8039,12539,54979,81343,554923,2481851,27449,5689,16273,1619,54101,9281,24077,58733,9551,9623,94837,37699,9109,116969,5233,65899,7181,11093,35747,12997,30029,2600453,3863,40063,5939,4013,158129,27647,68389,10099,7517,44917,39241,2131,146743,4799,43711,9817,36793,109537,19379,34883,18587,3359,2141,11047,22699,36307,1559,18131,14411,4021,24421,17539,13207,14057,199877,18223,9787,196663,49789,3739,13921,19813,57571,108803,41759,354479,104311,13667,194101,1833157,4099517,172517,4679,81841,20509,2843,19501,26177,15451,41357,597187,93103,38377,31387,102533,16453,1074299,192601,34231,3491,2784871,77659,3253,29311,7331,3449,115259,4651,5639,79433,66467,426311,6529,1564363,21613,69557,6151,44273,2377,245527,49787,155377,28979,10501,130469,19237,186859,17093,36973,30431,2658203,34651,3733,2647,4057,18371,8563,8927,7703,9907,111871,14533,6493,95189,2472227,8311,92683,50441,3917,2371,3386857,1238921,14549,4903,56210591,2116651,38611,198277,22367,4259,36877,8389,42043,38543,426077,25747,49363,31019,21323,1090613,2065429,152791,30931,7873,2423,24229,33127,26021,3607,5867,63421,12979,55667,136739,26683,13613,242483,40693,26017,10667,53693,21937,21433,142591,111577,40177,33391,100361,14081,6047,2143,29297,10337,32309,188983,4339,22937,75781,220543,16937,86263,22973,3691,19997,10223,4201,29759,13931,9851,1489,83857,58099,109609,9689,305593,143999,39341,357083,888157,142433,101627,434459,10643483,12479,62539,58073,524047,19427,245983,42403,3209,7951,12161,15347,553193,30089,4397,1143193,16447,36947,44179,379087,44089,46811,148303,9431,473953,76949,118163,1471,57367,52009,25147,14983,26893,14369,6547,6271,93239,12713,10589,59671,5591,14759,53549,5081,19609,25573,59159,181943,39239,747463,29287,7477,273181,6841,28123,139267,35363,12373,66089,580529,62299,6791,100999,136751,58189,37139,1671437,2209853,1481,7121,21193,2711,2221,50129,6793,273929,64927,23869,3343,597781,139949,22093,585551,47059,43133,172607,8779,109819,3581,56053,107981,3637,24989,70373,9397,21821,5171,443867,3221,35023,67189,723263,317771,22921,1396819,14879,6577,727241,8623,21061,4973,89519,12959,173431,3518413,495589,26627,7757,12022303,5416303,2441809,543637,304961,14946797,5347,224633,160639,629143,94021,165367,5857,25943,12391,1993,16103,12263,14767,11131,188677,100343,6691,26993,4513,4297,159779,113279,757291,8243,5839,504677,10079,94151,27739,92639,17431,8269,12071,9437,55949,9283,6217,36017,12473,12569,51353,16477,5413,188311,5431,15439,4027,17389,12547,4493,95723,421501,33721,39521,24767,2399,6121,40699,6553,7541,37379,5437,4919,79697,4129,6863,89293,6673,22159,7027,24517,72481,36313,13469,12583,48299,2797,9539,267199,114599,126547,112691,6373,18553,23081,8819,2521,26879,116141,109097,17191,14713,34513,14813,31271,290141,5333,158663,2601817,264553,816691,2083,169843,5573471,13241,19447,54181,8807,17317,7699,5717,37199,2729,6269,64279,64499,14071,1025029,440651,420191,342569,130769,38851,12781,189353,21871,334861,11927,7657613,560137,32801,5827,10889,51203,71261,162709,927541,7547,12853,857431,1104119,22079,389927,175811,600239,55889,134047,1700269,37633,6581,41491,54367,5303,8641,53149,104971,27953,129527,67559,20231,15541,8069,1949,49823,53197,3203,7489,69539,22109,9209,115553,64301,24907,3001,163811,68743,121351,36187,1069,25037,35753,2731,5507,1871,4091,102539,28547,401839,41941,987809,235747,39047,5323,28409,406037,223759,665747,2167519,3467,6829,5903,1046849,9679,23549,140831,18217,29429,28163,594899,11833,74959,22441,219649,6653,8429,43499,22247,5443,10487,18521,40361,5279,12829,8377,784313,5227,193811,3943,225629,6737,81749,224629,15497,44483,167329,42293,281033,373777,10399,4759,181609,17747,3947,2713,8837,43607,58693,134867,8521,20357,1459,2179,6659,618757,3769,632447,29473,98143,250673,14783,33613,8419,5189,2693]
private def x0 : List ℕ := [73,37,19,17,13,11,7,5]
private def y0 : List ℕ := [67,43,3,31,61]
private def z0 : ℕ := 12451121811892391618004934255298170754258352170382137979893330471395250304549611970871265054117379129825340773893321542151120735258160292280201277911688999578791789938979233360500507938719040714863795328887864879468555544346147355428717392874265632628157180837050601751604557339650300374566332001420006809589831354961070444124545272735859125330492361962206194823657311812132056524443950593275423410137005544845843091846728720715399478240639020317387856275579838824235442313279408737377583343728151702381702049886700028852870646467231490435957711428626233383533457202817695994186030448798072782615228833921318874198007067914814383647905348800455537209951787565162605432888878792388441202842303370951598925262246933290272599309040796942429990811278770860797262492070120410751535857705617926900904833155733930222691624663943896658053455619899587598310406952001210210389603692947657167806722525411195294889311693350714855796616160437566067074558885156075591733054299850559097094973242025578687897014072797744234631287052130644375546246018743083407825860208589742309692420906720533005046692769578577535140181646069642215597395963005068935519500705932335790720228286647062093582341397161219279639032418147416811366635714704792641919408079590597733486092132511120146510767899469161624019967230952851030158301140689757291807938865863245268097469451506739732222808083257069554734583658121832262461259669014909143604009912602109162210646713432192938188034150893579915007120978582256275888835928912865607057448755089499218107829267751908884811558946432250140053592807971814258173253283208346704492939341584014821522113771649379049878877319611617047241852869761466317388219625972457231333518716012033771532858397391732867021656214436081489758774478074896534488728979516319427298621530356882464535849640017234978589221845097491254150201384480431417970435098111772530489261090550477313394052660081685542768083105636411519533487113352377848707355790056905915708857396149119430165578201143190266049166013228843640493890833544961541204973125463862418149449770214863748921007727697069899242095575975940592482208407654774581689575836537943133540549923738330801658904563533844140095511127255115143676319601480124117056986558646096755493741091313011744297540271149566927567785574623444358287125239804935911677950252968480732616306606497034702166793194580810805457739189568473116180992836928430150316724661313352954913416616305404740283651325033663177943083455887661907717928849810641366267784862350998012723731171235534589805460013006787575609180593241009187763283779985529908432002130379103252775482698074806497671807649053367125773936187858245611619704726358381275268095459342801584411213621845412148538718705324266278259736306965121038188901995559248202037068181783982008905254911203309209467091435104801866829375325642149905239984748722956173684533408095074165205725352694467445536297580915878081938203496605271946318643755479169118052027287920481286783730762136429919657191065625024096008486941815466099257270603751367362259300727866345243802020854109426279879548001358043213742336201691931069458665960322878045005297992507941685943538226469304726067912582912746622218930556465839226092678873129400399164018117578098456113979087497883597831929747379603922102756714167548538508137899416710308493569614983856116250768629526570194795610765788433651679439676347362975045469113497447072197083662006922109441174544310169190097484012824679200761902167086716963309102045105867367207809135993840322047952873216862893109653895576067752064297625007627954604214838627267883009964788478454395115161377506390910431387853112969566075606267308568882591917745443970407472498777409781553661333179417260563181697711367935994450006101501013453492327895669229551683234705813042785167197538836169804794458588877094748218946718891532090138965267721151771272441574707842212543313586715437478124043862282989471124323354706234520354422162850997916252196150911858143344035216644273949559880773080321811399263786730278793190904655100237542846490120070660869243506777172530907604592740886849136852639555349653592617499379450588838723259092733194605143818522061742994792851966279117524782683918702409228645821435097527673191357878196302091003290205609637493954878154183490832926571777605576472059938593650381627338450825038871572629516580003223721178682660040689352087596712630015763199462033793743397644066997517236757946076856994450841633341447026506009414035028025236964574016601338990535678943596262452207876728440654503377744979781767564000419759875295882329173545606637961630591965369069542249487778692794083110548435758191971543849993466999686284850539366363560299243515124926839364173372579344062116505892351216739345745709219925122678784901835055304077086246955500596349279336731990146563534147244499809575619986352110160202202251533701802239493769073428092141305121077890864330469095102201639323631116225876615616772756287405543888255529733898452280393664323114219135341963782419819799030094910804334606662759802214409440706629604073424607633648001873359669205442236132093115835901465893388150974558017085564409938806191814993446888608085068862757661236089244321800583001082679906580579464584344181777027265372057614773854071592039497096058130377327062541337705003633995289515656074149366402291045415523077948788091572163030569563488406259049272875856086240074614472048063361093096834203292510400170499884676391612153212258834919614115959442556159141495994578576191808102619173986017090233183973975509056865907993165624577582109547388125704061364497912019734782975723266893221483265964843687100212480186332631173648217529968422744013882141117930142817518667552217540474618529103457957845924589071455207112765247536844226445340427488292323159315903763674178012154633177357947624815285150201979042443395693973610290321810907114009433638670209975720954430149668508076172767841075959627116040300083758608513949473557558422323661810404733302115312136786911450274886240692761379701478268823321404290430886984992243620115657088937255717764234404436297099815858207264443169567597896581001450825504345286985558049608107730462709759145349939225717947720879060310693261298759383270502587665486683085197010964780014134397827311199764780351470998392970313884033990856872204596140890281163284730352002424310575485884921657157386396689897238455919902918958927435891449840444357178592279043313496167634596739360015835372807924747180179819493210806814754077219117947952651476023825852872003594345369859673978530716299767427221121663591364396007529940240164183843855148364799790280338046416300234103805983225667860853014168117044281060014958636000033923489631368215593910932164880571965805863693342153823287380270774725024084188495912422966020042789245034147399460208549920049009064579539264010748805015749530114989292525971471711533478957702507921562084002431757662091000820801137321111368845221178712567933044978314501707464066233499221001942664318533739611618430945662232750987175743572672596445999156003003347250604523996487591060946051733629297872442017245599588058851238340682595331191467411020729870725427468726404976870814636151945300279499475509998380860142271384055145334262797717169882838671307056628316641780999719520019712254644798485089474791578839518176332945631180686018707377245925281445206147014131862750397865574992628981227108451919194989209453052148201979839040097295279342803310067912904666285415339455491299961740665152185779235743335474260892511142590832393206445774202503057342978493688923939824523239814875547559257761009349178295356570069728412062075589432392300973557776465390046602789651746110054991107643018999541352235526717746587456998685186051536906330908636721270613503873946824302091681374946515738058763297163602037078627765349740640473286489441099670439937944125384394754488453564059295869058354159483281406227427908144197069479556086396127489873389565741119687077682050451494549817563861204611242014365051837011366892568186820213232758722415141667305247600775544269837493377388298292465776538239352633067818085355663267764540834562005450441597835431459423835134357000623664846674216671408699047047777996722491222154204718665802260196657890956625823218354229122508618107690628876499054692934164993315370718789701165536491343733562977577363324806684851403289832864743256466016306322098092884997959953049815492417345886743917390963781084764171756617883685136339485822551812525256862461237092912979893917086549664782597865818131653684651064666564517603349736532924527443000687096907745058221161988893237678887294379550719158978636702574993613477992329522008119116070966085894101304094944811919408791906634392833106726768663623185242019503177827618760346987090520111259873933844948321594407563511449896248195287448043280264734914481840275792370009351939660560365106021831349495524073990662412640912246242304517230357873860631786887737887216212342028733755494850532722193263258711326842440478466718189914397131533553219539346579391213314568748355350163555988110936624461687898435759514995194518840639792027276961405139448991186513017093284949405310398533509544765489289945482404935587727369085541744877257099159286879282660878802779448039761726024539689047437353866037210477206531263585560841908871523206858878491277464692981250311011951447303354872167689993941351172957982226259380771378623531524366956604082015926069434776708873720909700997166258468747479791996359184746632812057821401629639078955440000130438287264669039557731413951912456277365529691850168511954247220991124836689891817172072537141182337335139210248005027413274004568055109988998847083732889876506504992790839089379873373160047164106149733196235595804430892374866810437611893751039905318985710179598478166651294642591100665549485799606636772353598752393169003013285427181249141228058043910077499992103200449668797689523593015156627504055232541042462187542427660824328007239050331264136455045363088040956416932904499276066355218865450187379394713586309031721849440524643183604180778094458507175069030987800716336137918689439421671099188921535526170078510169870050857164838028343887107685694014737210298766625586799980023710169897781391936244670695539877505122080242280407634547203558182655028499102021560652116865080876987912500526756905282500632220315055546340660229667693504808537322278628113985581895086228067953337541835671234261038202115968707908151011823529127427724828730948258576030261577356390491727711384656549779247529726426757343921049970738710294746421900417676340965914397165169382319215423612207677614428638598326154851328376038953952394413495818111380525885514110770772013102600673325138518988657268411790868989955803962339298326730725609235738520030585813178945191031572874582737386794972960642808625651923193036681575210031512355704453784296660092203451258140337238326575569949788053850571894839132459516953170986964292992427770017101972333007859367287973336905646037494560263293031886655778390418612481094217815466423794497155398112770944612243723896902033291517438457149584004657447529639206791042388411545295405839830166600241839793345257466475289103895119248562613224205449739456417413392777567248852513073814550382724391179947039189357355620116341347720170951721786183649378821131573560408294121674381535433063088130477273661311305064084274083145507071676593169106078523631765832861497676628012273204358459703128629389786241113032414099388975854307731381048730782494699424211404011029889110925037932207243281674412712039611550099474037910938788743426003081425314555987188111129527545896127398375854228976501245452850740721818070468744129008177443395051916155967348700558856837229057915959314288100437684086540672262677393971930499792381697144592799600345629624578223651291173468058306113102995553015358107929269397752406362180996515206376309521753375621343127359734184113030816760109074416880629316359356774380718800869908437231999554681212346665349846304930481217367776634609974617895838687344087673115669283698544433378715526796404783446675029772465792210936147267778189528830084276135861454349442728619710335277871277476121773069808952812855701667450544814955280835358241699994139549221147067647276022259760344529544972541059357669431113040053471843805390245781330452
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c0 : packedCheck codebook 256 z0 factors [] x0 y0 103 = true := by decide +kernel
private theorem k0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 103 → False := by
  apply packed_sound C codebook 256 z0 factors [] ?_ x0 y0 103 c0
  intro X Y N hh
  simp at hh
private def x1 : List ℕ := [3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y1 : List ℕ := [1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z1 : ℕ := 336150527986015245571686025314503308808848657587083832192035762393306429073539073269142334908008191403356027870540156756581895182377178028515921289570077022527525510167471539228056920301299587761530035123463822331348399983946937052468125044114571409292041246064058159147547328237142101283349743148175417817046187633941903918687013129679665322066357330951238237633445785824803869518089835888067356581899728987425849294418938277867003190865133168307678607875727293870216805780586624820850706843045811705814703858252516500427074363169529948578107586173843987001804462538035715271441076334699574562496481530335888543272989477448775248623474386028842473713924896330578963068279937417870245008162848121595665565995506171793506540657479724848908651143388795992409041063342976662580674467784470359511586241221107619805789596470606556922091236818883105152205803325617021517030898943004274000035996904882819401453117281892174700924234056025557837206874590207969013786771076497391582581313131853482166615800316451507157104744019592010313390378186642428086616985283781063349495351825810619522370737554138361853911752896930407321537811668873545174042931983414673826455866729839096661794428262953643187078806918724762540266466968979763017820533794708341752258871675131326071978477080578226351478780961061655387854086476735864631388299602557808292555874696739556413368937165123358276850130287839693153474523839332841933675811720541832527254551916398205843501966633578574168319191907887329338624236078955457183709604042531657986829347024007123902093969231342153163437291202858214549822321031496768855580102586652552648259693281465758167435906622968511722842571536015295237565463016637234979036810655782989405323148291375120542423321545800238320846693449804798731847015422219212151252207435682725102231984817334483085484195914972750781705318809951588188662176597271399179630146084669102439149132273419443818975098770719885714286817696921603005010123188076659131387287087488561860176031290270978792681222068437497960574597753914563540053639347650920753674478917391373472615959204434456729259716778804380204147685344660353830674691224466992605618868454975417974889212739918933425907220076797311656099712787899947091460734905362132452569483606217066931266804136241461429216871911513698809979405494552058131728226746983772952734350186111243227843623650537000898366619412734093092036862965270195403294071511371646631080568862655255529004534422657632826258480711401232110000074036554011844766214584187582500866813784996386085853030430524184227384207883530864711403819603023107486953707216327880106864551666032656546676132854284131756946964015984004103897040093338554521679375485912489086709775117305343664337900470702904603607538528522793070621711802298527011371208238067155455342406484097576673739018812077646271840088222189597479090011503725362156240968553698405626421972356539515227743901888732741190079805698639135762788089769163768424336537006665070388381263193515103355153542703310528991910380613977471442714821611809613752502032838820680110185927654467740210758530508870545258536132710836162917934678536283233344914030700240256185213526746192875796743506162573216302773946414108190300952473199768424802330412291463468479479352209117123001501358231810657882390731306696798224682476415945557260804978447079476865202733264031891390021292297027239132009012445319796813320790894459782849123091059230779484290955534775307650806150109761035823201794159528753030501313277351645678887116879490739829949382467113580485389755336189580448877112431460356811230200091611392486206064965133910267038720268896820020200966872654055170839122375046495790096307836459411320223580231686243543474432278235986380711010296788006103294402416052129849410162743752686553813188932335441721942465326373804727646011984932443124716184353540789925905487727307343580982953356959548248788649666062952174064275345486579173074891757598642917004097911790907434590948610774441176722706215795813953930866589262464345565013115254916199159270296197935816795330193848496635385733288817282756924503913602335818130391409573179905526278089584854824119317737625523743038387589777397979699298857479470537068345360534220761663606798667141406463507797496308594049913269894268571310061881612428664852740348890107945777174672032594630528181868271138351592430114763049303848837078451360669510961039232736655628184901180953681479478413493503815606919669974695820036365984781649888970426226977580220519970342328651379683678219312491678070392023549259518664466333842331471113365232974422139010267839327342558280593691470279103513281873094868967952649703256149667679922613801996059704319625077678956866620272154230327410761636972261472070752370966327149850794800941528989734989306543688109373737838490168543315872810422296289245949021628384821125668018624477082466242924370113121728850387640451173888076630108614273824075262185426403723040426892750717007933051893799298797517075947888376330009636677704392514321211835230248913863292350268460478161014217735173417911168691613408228129578102772320149647710295324070375505741459633415372384032396048982011108391001283065307884759204475586067340376806553422586330559264504923635644025598699587177129126826124540807573525027488868357413544377574748437328555799282694733493587771336886581169624239446689679727860148852310298998066038693216549245703314659525624286893527244280589694406579366679257789215502198807844622902811410689674741334013290014265254063674148850807876109612862044034116696577842845105528727798420833063084902301100068104912092424626858896440777660330104361889685350807638514474890126077988321037208428517106513439516206356855912224905978098500986828458672921498742681234754038424473086396276872613326143006586169022481749164308583921890277634707816505741624093071114005821729800152840891089073803289932008624940693891579279763682351829896539204486637409625794238017500489106965056895060123845257701604146992271312757723024748120691253654831942135209390781248702969475137206257970890767868819509602499059350827405967671840729255287446823046136681912114343919773452429532093953712990463699938867656355167731151531453759632459615044298939894275986974798776471856874455048761381516546942999490651632248359513097802507085319398904589388474911575594037602951763927419614105434105613479734836370255619428818637329520627035629099397826918531108135303860132875635220864248671069326766276451368345362429091331399439451169435620710179499397749292635980319691519652412631883640233239727836888747752390771276643279214475899864380421542371847066596458744473109506204809440606633820696646498191483554320584927980902683152168891665259130918686728100372362381239737156023029437028910978351364747424672692439581429717934343011672620958331423188581385285881619071935420566986495385964015144996352072660167836825098165422071569734360305800699454675047217962129707643207584193416923084548771567531682381741895799720552810220101635295779785511185808127215218884233483917005444958997825081585458388612285606463089735251342051867808703072442390283158287772638307227504966896910640903244222751935678350549032372450421400002847272722611974889495886392385878540814387667371837053094640822428380278569839655389593695999112108857610360945446136456788448388965100549364007955912003554099477355935977330649674324034169042050221135160571189675694169967306210917327567615561471699394262899569465213909025681847133427373336441592804941513912924960766544726376829080875516193942071745449215893847480967040202288389344313544573616607008458465313932370070880932604965733415357329037225895486082657840275210333456425385128542991512826891118616834747221216667721624294076643261012864919593672251258266408544881209852184830819982394579451405125579057782226280778442378902917916707949439533928128680332314201908529172453360096562155001612145066606400348136576447868591348309069156229400589962442906141399764207945199977204404486017284492593444208649843419421532506465993095711196594307418520543180853158486759720762388844874574914240860206923087005428768557925740594769255376181284904185364919616267145763203764246275051272994769176065100308318550151477415724679843024183568332285228643945105425701585300105816899124681381503268932857718750057369675295216319602598983015141203019804871548632548941721668495773916219893948746601215601228064066601190522267359288209907797660222277565873873675562804388898393654686884619520842042948152519015911602818736438556636754494173298150483127989621533573035306682137659270927837419250176242686685876495466639228688220129822458765471765576393696474026616248442808938372880531858547868106551271452465240447797851007628969436869595860795991869324142560879401259965013171565860120658714667698321052697592251499864496612382503477985494118643740563425404976843310662856767039139628860648709605645836499346419351079808402842200242334185684798458088039146751203350977123970072129785669970884649563839610175109308668156827308851215405917519131238148851229941595806197888149473270383572573121012295855410658441351253772116379536329685086920640100390924751704374615339393574002639074014000795038458096737894610396777634252996922189382384163950944694927439813526252399992692257348475183286925578230221745697642010273547327965977078243080455070852956888448552441027529641340819095124629556139268983618651720052668834844921465231108435464273567941440800686450492115493865170376737159985445700268192756093732687569557858620939729868422128796432973274329626840023734239702823909020609291491593114474701436281232585347110550968929181812730463013387344500348137315271246791670932872718131871484083606097026947837552992955433024003199282604186834622028664852061039530193111085620005972252317111578062042574584630864029974340835595352922277272995052858454797448705867657127171457840094302632117465059995255427882110454678586983667626313850848778049057078514044144909213172016764668603690193941078811479001512552810473678449738629679224529138817646762684128855940700261215335891299600795326346179744588082946415720864129308917911259394064067349747410588836807896597695404063976600913524680940052665704676050020646671693863142112910246816521056945550210805950371962486834477324083983990691932979895708122993617543476990359450048980704305240092896423197409445099715900873644945440174950048303451234596075721595719246988725064737980066612942973021478278257585142669460992440801717739081321469584109854601265957422390462823665212795524413952713345992506095674031402266581844437383201352568745478020585515998959580655734083456477485811919294357670304084822397610662867559605943331215887169149906336029238206764802879917738487378250612129752730908991850497316947148647289153387399206027163452737165059128760410457927425839021616461286635222345714802259490271962807537597545769602994075490341907127103495812186540350773112216881938114429901977639160997176123683099473573591455852285769108393422702222518250318527162767094183506680039706398114092536372086435977526550615757976844822143917291775276469489312703857793981951613308799944434071512351014363212075105748571599592694445860226497920904169005191921679969472548125327295506909044171185756468662695456088037078427233517584441242844890637076660648204321613933488164631825394776566935211863731601456870484230532299026129649582512769280377225857888042256539324818297539081180985813206445614374257035870322287305109241699508906221423551734890951698388332147499475138342208913481532877404826059534063957011240773187848585533862669430380120455732165516712845078140412366373109614531155954041199898832636584598001039046574830509950287353897845376730929929502290447483943924660147889569437059857578946731519613051849674826492566692686012472987624560341545798621795740904507967663312471529516194157901717083327391373449805568801867934956703986223688890975095408682352531825490497601953561255706169142842403916739118903876586107041173311060553525186251518390799798011974258476225667116891749624469564222910132640309826771074358115610577746036838277170056117017100244964307864731670467854175156449082667804661697217063335872238958109836702948867116987532167110997318067443163548078534158566818067640120251431264745859462425981200318946184230311526297626495335128052507350731566718332702459619019934453014022341961607684899558157909198931581504107409618812515926555538790168605392048260757114533103395680637262739447569135864263800172503603306022286231475998774378266769071684844143271098960513650269427255804541777224691581974206871564663791799452717453082245450625201148218763208389105743371854689613610594532911018167246631973477043557852223479021948534136371799179169051242562579908819969461677475594827743745479440275406006851715606611066606484118327809674726333088946232416712867532598192920682870816179844393747485024874820283370635458505459586818086501805149260467165177818499912536167018092643765415873136821906769628453457376256179411022587222022594104889589515085764025828509554644011411289729392199989154382009593368562165896450024477890477604251472874885071040110298251703495418687409978338529051260301264911701305128445677782757658731405908555124921574579357954785658094624858909276878309651279628825882624141025511638821367677471851067467148662424980104605371189780245349657684400559168238107795513812421138200499547005490036481890469715876732150174947412601500220504766775394174912171836887347533922428479375050038555021755892724102135967213575170492273734122917667364756538521026047471443753584345171749250519925771765056146667387635625155370868874645150634428310005785810767772288512046300312673901195806237213854241521001645414820757266883686536994381311429207878867112882314887513386728444960626545557947259671078092128449266611352419136519483759561731586658440012983418431100537784063752560888155980246763742041301444823226420690648812632741261703118585750269642521386373276306746655029924047104134294407129982151551205540917745027536355764372672201399860912429851491713653095777755344197004251052374279468143495101407430810589143454499059566769656835350655560478904760587851568334314974506311399076779555993124660152026296979975289949453937847431136320740618855843423584060592146056686443766307035694802800705798054395265206056640551979062075774441296236632027866062599175931693709596256096551617934446143440644064019610588461804689669924973426445872540109050264254103766643730821413394502573005151672886254896750033425809346232272896226992763284358943635871564270680272953675927473582868312104102118511904961314524511713870562782286525402053921158881198604896589652912323868772661519619168238595234254711304170394568610660624507588631066807415865413653263843366051788656335715805922985870098004885893669413328309928590654633246418530458395911947267737070587859155475916823171852351052266166609018378453686525262725025398545721951489801715804234880120262910675935390654222543000251979827575093907323108462199578369980852840530963950459658815705898700846081169207088640925765569830817711586683711734247980616707556558974370978841319038851179788892146360394959579465493881932005799824507128892870156038737091498761551835845921988945965387353008153643044686338982709304964086118867463711143386807330934518634779504246875849117207763463812185977793748987109050810300072975531798849494895218360964350516255085181499894833969230409123695627898949965647801977624341582088510259635282067540484010055027131414596299501773815314467696343062271445233253832666880708470401265751582356949492763006520907516927599142941472780418133563715062258491827901164637550735374899867585781566761033433117039019202802889029482996389448060631103547943468814007650538373164917143422075867155976824633921181232219416848978695587208201699060477456685549013993117698356650426895966883017348704131305576545805653558250734226043838442467257276917620212111158812510802339999271076165199811905444149366360980259619604031237990820842504618456424741884699267358100232795336058324
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c1 : packedCheck codebook 256 z1 factors [] x1 y1 5503 = true := by decide +kernel
private theorem k1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1 y1 5503 → False := by
  apply packed_sound C codebook 256 z1 factors [] ?_ x1 y1 5503 c1
  intro X Y N hh
  simp at hh
private def x2 : List ℕ := [383,367,73,43,37,23,19,13,11,7,5]
private def y2 : List ℕ := [311,257,191,137,127,103,47,17,3,31,61]
private def z2 : ℕ := 1989278009230155202851503472385882502286180177325533575868085992340059796709714500607213055408401090475359311201957234130337096385481729102264983447251798542273972851695576438244278498432779528876475551118983338741955084519602309234128746635637520949590470965415554923143197721205805199345722903296906289736027949574237879168362696513162119144818170632083059661269543839788082533674928828735540207958225418271090702433036368123532046260240271028197107794659655733168068131633103225881288377568842300815203400191811912909759101058475388277037748728686544671243630813106052126813361567765351659447938662892475369252377325961954394093718939876546368690700259257452139907860112046271802994896182833590688861178478304489829929228148443714325215494957776157883508391150149822735959197962819055904613261640573361445565932640676045114228380694860602652888018426106684075668637470321107501313769805257978044906505655195827511884385678655278363745055932075361003096922664794118881142045827137715764285766166621032036048509086887140085635231971878931859069021428115145263870650267098097531878446906890416173772031937412261576438541472846840759641362540087147959984277238148312229997663120635303437113584699039522558083734583815710658837717480113553658536114946366500623398622157819635977449710037368438733436515265752838499081755948552110475002671230216250761005454448064491899381144890956345874289271187180878479750690253951260265180358713336051796654370590988855340692251708247868848600051972881563278187769481151183550107721926388845235372877161420080653366193380142913008550837609721470338005513635332593550382244535140880431196236017023031392812702695806827266702134304019180937791870308428870789101367384664941155132448089712323063724351959509642991664041652524231018591190314004393961124002084403022046915842341460142129407632290229391029604014741659826570612652666378330853986970649966869146922185404747871486700599501265578271199750436127927960370626801796340192590724703085063462137080579726450919185876388701182912055876698200421407583858633468472449204239018729901666922304880076746885867612741188876605091493010216441156061796765711562750604102522422351494321392368044873839950682463549461499552523309613846069349413830757170616655911557234084752528354324244483373335059330610659153502913773273023955778624196445396859008046382797021479758471613085109725729400717177911207065600191898188594466647219040122071619002293954958951482620627963167677898038039410367541594972588790174006358844361302731142312532628674195926956899561199354333965725949935565926149663668364972092908949844168933224265943137315865244213014683267634259738923307383404191607952648929786750533166291835430722952275068773025672185124660505408818446638928713328244210693967225056351558456969596718901263122654535232225371144821293339186691621349436604851724509037593358538927400329883882529713185727672428430259249007089371428020966394324042307697136825112908760891182472731230222277673803083477655654519584286265342945366273826862191290764240605670445046730698253290068459396663124986974836819032574100767244309169134735651641570780386225499463766868544161756984649824725975125611501763584583984456468729402369761327149061136886517241989110300180242454871285186453658590430271385988679812492799367694148367968397521469833145107684509054579564434119085275128796285150890162501466826865586643759426650889431739876974065644753176867937515600925480410868778509284286625542703006272660687715868756950469685084040410484257750096116734172696189178557260302985456430705485068821532784470131374121436425734231535017098555584903437270639779788254304092602923787457283560765629700814193231432914138076141403299211452253008717079591228342754633298576872730852820984116645535993154927451118730905109736665653261927274055517582262747177491400907697881843675513418139177762418732400967462795431680379117578939986367849333069573980501290479551803472742935439823401349218012879186681543155672259498252394119027546988745019880297410338494945706383440103604712977887795941868952098847867827418647226063204207646283036432869444538933197893853404155001681320459567685858247212452038370167173866567429365636893421976061301327286356545183652178653725565872669853110570688440905555459188594857727077768156542483151780696876464437675033991383099700871307622168103855504527928870573380070064815725744923108019715315209122604110768590163246490187862603334388721172118882722534900157783922862591537020893709667584613098579116379573165545593295223323555508439808058613960102009236755855591100202979032244256607235305931021733038727332742264536541706991914778586936675004554721945040942347909967000142505067287761659507300992536907616379882464762869098210094015505705128749456194212457591208126769745906435477091173306193078484680290076414045465545271148327654614166964185632418225922003643858882306480394287713804816016330455444526203980476028315434078623292316585238487782752556080390398515483172780422045124403864459138324610972759561532306554239467354841924534915990249276554880459876848617320088818535477648667308574635140866098901346533677901152600935806904000368087229439376003569891483179877805138510272291277760394682582648789703326423538029217533454391208410383794557496766283697110454004604907857564022168259893813269132396389672486938203130842165893538581482343243585445433016056518087443703961697953568335195886316168816292356217736424281316735248210865438176084278330787274213552896754786415639577910535554399103125741540793343691721414551425519674892517603460035263194594439407717424883665295675591090457503454437776518970286510380951681600202967523423299914725942865606548177579794232255712484731260636301682007164725444980326063686658217557026946357491930100638890613078585677517157758085931568731523906120349455053510748548476207315366687451347245293470662013103287351012714334514604622729177699886592081183625487263508905104187285251295601541379588458399606375180681979802722913101112154683316829402846545843808305476498394128388082253372616988171893185505757359498318227948899399752856332359360816054694547044804893491076857532421174485290661844853351268062778441464400174284176566613379963853363901590118199957289413487633367839756271360740075399094279836775159768392086738261917535718335613757389356790593283451895265117264426561457671351406551155757903959205206981804456057663951390814215876637869606538789099804356391175939587414234029699345428589796405680636250913742679302171929654168036779442614777455128648943114404138848044781278490397734867426364835166182197558510763208743099062914885716862763501538442773748193364675001318651676631958478658912244816484772865943776000152010644108789847339227198897133197043538628543914725892791293088514147374468354571806759944284707586060059453117302147370643651315329960810428605493228381291920671382599769222977243834394242104427100327015487526312120306766684478030533038574310505228112669913452968826626241377343691301309343120042902007844621606311956978436896097881885540697611119837605052635717299460018435234739143050004147523560243699862658885483325146186898957641990912507441993220281851015370036885606312418692117593159299338144966671648379462998184513932535436900384535757872822760286107995315654983452522793252149599943211870865511145193161974650521349110891317282583490383346727160925745504859913750400645238957885265531837803042985763425316866257103417028516903109490325150282695531365602721304167314252611300455092673143878882222203297114128192105974061516970357325705553756135059343846573937813206910042867524504788318287948882504534447794014225805777752344355009741282749847461643971772731693854284685370406989226719920758948804891153432159134196665553466881226211426138965405393536431821592623222123891180650791487309080181064626030973282990183407971244301250392399029143267553126071008643427971218098513295139842811819547180475751006681944838782366343958063591208751548701035558343321682784741267900545591631745500031279091351821923775613679820813400223895448037298003511723578974408538136525205066779440253956057207625773504181154364443937899773704004757550831350479255401393941518519183655438165581345066099898560565134471364485101931508636332983650165375361076027826354893963747515114521662843131590941245114670215723061276844537572911232740654107347516116627023409903433085916253476774442002456398133463861492901216184231116460595868985757326397125036203093250782962936676811971777755862524819760536481919669654014070221819801426210625164769893072336225730533340586875382588990808244083987662133571733850035126475739545660938250003626756996669403044554294894308652490528072259324735890072903022057330119384880775457626517610763722164114123513714210826301359086431277278639320084623439488762990714249585647246504503412631277380521043634671854601655828671837333558798852237759239289142409809222503579398198086875408875308786864839459444762433382109084201043385404085006392155622459698556733536779437195924640612108215080128108530433164773341583459825142507288971741218983552812172083496772858065016665226362180389917320942181014264925469860852620314385498407118979459946880908547208193058615494407977709423395634427304492700735687529736955771362231042376555368773195717759883760727629532240570010218269063791311077327075407506282765696595269665388712445583140408228246833377873527091569282120807722621587639844861835419692591715987139892324349762561744810738898666637341329015601104225367869107412001414945367596213111416988621449793451195628439031961617709061582325544512429303084508157400550155396939266070179101120237425389789029901497923048946537569721511725451588889260573750157036957691939523553466142392700703961831918503381539501931130956024047850151206841666209427670423548329699357149075328542075314839996632915166841771456653345865078058388768475174650680946955653757717614213327733141894809033716428427048221744795595724218748383208998199026571945763104821332318657792745844318170384417688680898175640301542266736821933864289313802440712810588904455757095125164659985947290188788806220509774446107792322723069492341461347023835829023988150362941207790526798349440603759223964971913663163328857136569543953870815688480298673808893671329320914051231622743412572698469947284875897439881848561167564461865203268418903955294215007426172611826358121959698084957941345391808820255791188895298326159622506166852912092391693212946081207610698862164566193224201960910111575264259146705951698260247194471065892195324792744170481326803384536611717751724492660457536717813866142681387261592794488221462581795236470635422098421947254358967325419957953138399102492619101983276097572684883311421437868932912307028921335339314254040614616140598992090438380253763965359793124457284944420707093225342892786897384490675728104706007500128357170179532762023993865633794002156925901304979018510520435715620112926167442828373079086793133546505731204566638188538523608112347051929482587580486690407215059795749559153097515146292094272879463086369439465758936961371866122223450783714701336074196541960575402943673752928470151366947241852449003733716153763763168051067558107575685413630124901375678932122174324100432713326831747260270120970625804672216947510775008229687314215768572582966364907628228758421680739007570534108680593685260835264007792548744805894170914243448412372
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c2 : packedCheck codebook 256 z2 factors [(x1,y1,5503)] x2 y2 733 = true := by decide +kernel
private theorem k2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2 y2 733 → False := by
  apply packed_sound C codebook 256 z2 factors [(x1,y1,5503)] ?_ x2 y2 733 c2
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k1 C
private def x3 : List ℕ := [210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y3 : List ℕ := [196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z3 : ℕ := 13115950119776098467063115596455961840757243669244099763007134440145233597715401810153436950465341925771322573961644739101638512485093365858999045542672718448931343474248772275039451564478058265530336197995121219415849790419235818234206093290773892546365573167530181973015641689045502298383149698937630974535508978529341666071395895901695277619339754641503234975014269020531997178180107939895207699145244968240872419432973946159354532553725667351066922586247299786145995732676968434051153952131395549296126889708244207796034715074306355145057593659709745325476577516666639762654794417074681618003900257143680656014810908422598117111231933400552536266004290673687344212443918736748727920445098896745176767212567910381797848118621276793863002426764600798538586027330682101228604187736473023905788421488746808831163844051093036711987515745001276352802198250815193502129732010451330177282580220647212785896790503804387703053277848898466642750292505917219121233496735737839925107239080931695230969751516204869838270533281122733958754811352487584295173089688446218927823089360189789571911366270266103974232809491157496917453958634014621853559900725747861244475994835431360170913220561874216598998735164235448290221486126005163614093678652719329472880818023186954819153000128962729401284749389680945574283185642228831876177339465323993145216836890122221857773638892083265222983738550339738184104303767109715784960546941725674257705947804930294196053329880964304346902339048719861532981826892410003042507486512434310532101210805326551195599552173639416530326900980329597751390904957698824258358352306764862538723107479410791271207827756477224622484684363368557881460613618087992592911708587186400607531628820374166957360826079740958429259927391764841337678017627565055870821156240251272572454867016278362382964415449837229777621472292645610316521434821654326943700285652567876107998388872671416038997624138584893076984116298842017612290616332374192819666732064051043094899079204766403894069301545280867000299519261396531899412942599946855979873128131913208322650774001572864794072637152037745653112860310837487043211195338534213860484529933099171019891265629416178834210658001372527386793194002097214191141449847408815287604659540971314548096223910812231772267516763602479152522217013383316922798345788585025700813306842979562247903022263773117347855140764037242642842608427810699559838505915703013905203034999382212708476270503292012044227559575141151069029497316171913729417006317772470380998990759037810061083430920463193819654717226250003889604112229433463055711802251923806724132190505153269603902248167604890264609370247832962328307996788605239226326557053417723847519381071492061011194006376881274835504245599090538994928861114485154770397276111273803088427884799155222897024226373976034410412092821658787200844943060344162567064201388363338346308982928502689451306278061549022589861730145996926921848990686214713441421302994784510924098696036415555608859774636424645709858750404980580499963516746494164212678789550558334680905243037177018660816419980957486643366248262101624775574934242825150381766100059141224706956990911070865234444530410907956619585282291279228941707322346156833047665838136033127537353939819710029421767891819382405040683616650734482330505293098808743515430727134715367979707402533381100096268396956629733150290698205226444170574446636637679510537334775712114597729617540165890310996360598408534448450899048058920015721043982099837567946235488565492693932901810158694312472360864858875803552813766779696201174448166875347531320776543775783992696650609605381843650531556475962615256419773383963781054985372933945501363463827251492514983116976859988004493617362141948852472548263125331901208629473797696154965325004656557384672255282708463970219708408748395747702907073590578305489162232271619573149005692769942090625862397264419834690178735075871817150753493694451525056095687297735049073654043861603999092489219127378416081150061943767881803102762951589885674989208451893294763597869071031597474409428181604648250206515312092545267723148845504944078369462412923052131169699972168208750574300246696415505724318318029526378735117963943890819882225937582610383822352029015999812331238737955029055875213024163052670455193577815426632322793640390714823773151098164517830660230375091521673667941174398190109606675977045890843235722974963340116312523859978677559657444722185180635360923257489717170999379830845791894298419694255769585735227193579144535285183556386267997109641445491246161112818540328529680814860974607197079025471880953448112301864395926912239970363366665146269652794672284329148604817907573696048201309448608767419912216350203910178752788334139180734979057334163447507144364457069429271552608255900688421043788781826766120377234335706451163220207178956333527263617432489632936087350160148410568304731763018325059508080279322444389123817178557845660471789650167436498641460521346818762878463836845675652970090072606438086670839608104650034572119006267189819900810085566494542396248983745791136075876632960926264195341192064374653293308321807838237249642956005957439174749232474578637756641582762491082512779084553679393958009586852014042745488847916698922293057086657810074939386074404666311080951645337523715560552909655866937172210269489706278902945814831338604082196796272260946180344571090684191738405467596909209673459006958613212056023342198792078233566899603112536350555272598079809146209239033395666518425047292557159271656589669490340581542493288796814108810164780234869703360080376944870119510164175502826664052826663609773982829859918816453950171241498618129049619315711733835511074775751821463026976263391030092749779760552827996819271844660256002447997444063899164073131901311293250604477968020151420944288777232664386791459168129141162376050931300156967318955197571988439808162947840747209130691451337876613071549378322050141423697232838513540365266196581570415190691365580471123972429533257018020238272271798517915388639324065010024788098113380997739710513477667823379920810583636975379500753772158565888737194563708982795062307533760613855299463698869676133878625161230307123827112052881649839113829863155259147181643911473761613939659726413650129500188883791458068637442718685430977450870768008108309863606734595143878397025752035843171626810680645352795244101209328457744781508457524679265860997305519269810198837790204628260044360117073809012547030342292123032846001504924181804830242321396708808001069655585959675696009708221841401334880872279071460644525977161755396303877678062449877496754768164461358877008889949447031717937253857628088669584769735515813821514129802633441001179884713880366213801188391235051604353440147431410541521466252597898859107717329850096202191090035911490905720637520525631386595704218339590093864350594259198449569576396131390129000375174868434576646950215581801403457993605967983399836382552077846319896532838866481371053901078819042848121342638645046459345924840749668691419915330737252082671250310922621127688112631726020318665316183378214380482822875714170524210806570030351489091193951498116744523508545704048358595060124985687670617293310813754640807929204747175096540309262511688404496781226672016174698189420065872512572710136236246483107710365662994610126423815763860210011201384623427005602835058010253396254804193404575335624304666414368145355752327363628495654901787579936522295143604666544476471898466391596865115033728096113261580567750696777342381325982426642625269446009858556514693325362472779084082423595793136889872389851777555281560222236453033152354622631892018498311823701515885679395458729839054710652310734684369969389114424838495733765267430501717806832759047793678768384439543856431570272373490789039429068854784008564849797623227606737708769235610323159135889977759062429129024974437970149265392510044659812455855728772582238742591936138295781929338594680071663606001031633096940310789767135835384804929854701234150028266844504025253212617677598204092803272875330252817001759010049412573727110781646224223868894560200670387933621611724512450825696009950175579999414416582204800550912493150380285492751003331335709133958233479817627027856068103856887115465993974499381110465560885960870960706810501120666448012555689028893809250414733864568251292737805741402771300889941248848414094888701142805261044835983498969940051713559565915465961822056303397778118435123306698173136601683833939688847169959907533216029641733663479923631142548299722302045462327051950428687123196801671554483706511591006118670571314297873330450533985455054804090048013870951753071615487220075672336244629052883495122856453560571967549524410711801143691831924321064982602260247567913333720276556346722527437766887702871847453561817020626627993031709221685808134999268453609008339103475379954703427005259859364834975393482417064935840042604142156012467274164390002543893756491170792078595134117841336843183258903476559529774402524337534128414843361957695545557358742097844323680729167273585876377771441790124748714452681425619992758498219064405074152767257857433026906264980460261652223418968143667263766023953293740751552411091558442423532956607000647506922301532160953608629295301677635081987678132332338940333059758799833948602524533665929325245058972182436249611278736183520659163949581360163059128519486905438263283462960728147469492728921260393704907558905474605275956271838605287912212337566729504745216122544954329461377822562167902923585686057309256856763010739355727717378223659567853278233224845588383801832880176921092437343760483040650205491306585501758758599437975472825778615849305392305294898084585550765082516510619656001017009259243892789141616781730131616561459196737258751788093319992244620924466582496406206376627888378936702306821666398931064582477171614815543022267877427055764374637851910961153114242946437192078306767920819649361291870306062772647619517953375169770563430014625045937912618396412881956920659737202874953004501053459612818176878970274473874790306725786705685628723945015957559307406827371650143166065455096563582305810814684037970626184113830254634271969216492205074822339228218175980686979312786905796600355281076121411715358898329005837030389276628921792917909613783018020178528312650093384889531463907487918427422433174755175502946855129094618293111146838188057413640724326899814178782888528319172210872605368945485100024142783903689293752910684327405622930118606978948755561299322428838029821062286693175634943568692574814638246402875019632456849619836003577056023013741493421542837715586225967153544377963199997598143675314922761311379392025431492690945802666235172267632393709835114122271571750434796255229956400080292320638728120346557384524962616634987884274194838884264481991841981544400272495763746013686663394156071667049712037538589425215024168312374817520453572424391326565728851488072390827682915579817417843060411404702325096137313546663204306729767663231843657252977255594344726278554714331247394287377931196261885959687239924997110860728696779809540659861110557075726153161893986422726461117360352512228802578979427194088207370245900313352296260149547599070366087296590628842523542621513717266089856570979350240056570865878589755073295214412760458896401424310507225833754679585300640952063829673703458592063340049632922920349410683264995198447451197396355986065082010278029879514748281069597154204547456124320221306158077241718024567241798836664009785720377913329901094442162684877138266572838377715832336977044377242509244083460508445012465953093428289507653661615715875895709529555603653033047161360616256797385476805499108021895875099634733880905812633627989594992250963586567281417801862796346997587670718467756387817434639802294932069525916393607059115030318472470470614628354883571980704476044091293242430727370689627404669692109462605974679644695959029002927827206972508633384850724240435806973737002103684894610994404530282267805591377358940187668873076719709465984158271808606844614525602911330618426624793407680286386673156095093516140823144634527244900471847037706813716006605418997020438388207792607411199030763023405345631221416384486345183839268514182128430488142041462409315586075277849753729015785206584243360668484901336637617476485333362097398768489475119552659264574816967794473350642093248491495778276017029243134595911847056507104745750855656390066453627120565444486708112415265447493351695817431946929113059933199183073741404996686827044129840472046054422391567669661852324542637400503749903905426824788630964144389911373554486497338745369968444157249928582874570474200534943100867314428774935836975693786186936414330113452113470510987481701853282640605031239743877253702411961001490460733279743478971265325571819204277800981452558510377704156712255814132997567169584010395894217868544693232446374396439644752267009198716538737690930845626432100185020077742605224320904107551802786174206658117367598988015580561890657395628452006512966441092924661830611733888370207166948151924339750042432106194347717245466867833436880805614638118991922259396816772359872486503380409796222431397477593919278270860596432728810466263947192205654595745775710651570334434535921534331094746390417122761937335288215654491319222335510309858499022269329329611178818555306996152220006001660552110765805022635343834352359061689867006427256046321719755597388838476589885621951319748648699328093689681855128313124405172052477234642010619715649486915078390819875214835767878806576496349333418115756510699058875659570168426352828060238537916456081695327575212633896910761845793673290973571616585703926821685703856170456650385302865696303238260331981789733782818247562993212938001291557715520799622485918703409415195625319192611657599424125337580264898472777176261336776471598125176837364238926427219470027993169953114220650711140609375225953503737703653284345505869354852049087147210756725416802185969179789211553828856091300208465141508114342348488332098589975163625889988841335205666158768425423263426538271638985194529396722273661766008410097500116139035342061719983765552355072505842461692640897241848976766129081541505590877580850947890589709006025849418759368900524524425918461735097261306847213390517110959976305737961809817916642508044102524555200344199498149119988076568607695759358529543809238161243333819783244140794233167904489063631204229567611882456013609175197711445540376488268453877076440632251543117881585154890913576991885158179908836450548476302681660464376527778600717175911802909114645860512216677924950676128950650674302867598909505495721266517547590277573159597983980419431930717270051773088771109239274137497817418124730135558931855607425898191077138527218391192911161090279009453789520556855970016892064493278786984365981782695693987613375005483529424758258788874755087037599210275430311626647764474627347559811482774705832095921038165777783088946746967419112244267933461370087760244384705771261939275141425154160177229092992205714707295320399486791265252787936929933421810095059280352035348
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c3 : packedCheck codebook 256 z3 factors [] x3 y3 262111 = true := by decide +kernel
private theorem k3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 262111 → False := by
  apply packed_sound C codebook 256 z3 factors [] ?_ x3 y3 262111 c3
  intro X Y N hh
  simp at hh
private def x4 : List ℕ := [131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y4 : List ℕ := [210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z4 : ℕ := 707505937566015185777924581651035974993470777982029584931078714632277776251852743397958234245760868126323666221962587814773833246522786674598619088360183686927907644054256485792077937707408738908293683033443057343693111619846650579165748513558181071142062050452740797969019996372327783147054094497337724447218191752462170501131608771763286860291899453053720730148734202397732899625379528085400681539783622238184916810194018743349923471138701602318749688458086468206891743836045479568625255885296901936053898020539112422392214581363088251990146731312126832528639383416455185809506545884378742105618803798050979784466728871063132937097759956221987295943094300506223315737200392397150235142991261333393961896243890681996223978901599585997712974837566548275992935651697491710790414347753495773137182553047210771870499656297833397916224763770652993999913825315259071326980112636827484030137459940806033490055002237334119826756190950557797331712676083454002688133240423658885589281773404287193778402542586034421892661074201684933352092818183448976622595895612283638919471546395310716315186048449008226541619505152895252697810910144372326737094444070244542153494585804193801383511084123188592846349472592945357620104825478910667696912162283027305071103561036618354689269138886294009167559806827237104764153925112958023159018090077603284125079436794380421818107643613232211152108280255631230991169330565469576439024301398333113992546753351060926593035102413171831883265537711511174577028545056331429340743103838794778701008304490229686110217783314964379963268946282028381889376795071572707284974174386284516506757345681408319833517076202321184311528590957799413919839943057954996174615808585470120280943882360461563348133668199444588138088036588700166424237987716683142444456422141884775275351708934468902685397918825238206724616418857039987698162983120235830295433926250584687667164666578394891503074232882634995196033050038355416371253208726807109027046061294140418571805528495851304298458607623076380072403918478198729688203918496956630243463278341430045487782592966782739106536520010012501977581647628201487095596178774124298817698941764695642322943333568231138172098631230498846286143475391866689821926953130626226766893801817912136971304318382423571753592639041598550238594444046296206612330650746319430331727949458281684622310733831124903489703406225694493901961183658382845404101647440858388605417041138227053392281618195173154207904171133124380870063977052270230182131534046097683308761317487950166573001466094553657499699879385561967228667926635949270288364773329741036738059671120004917172914354120054888899016611752215247045357351631085529639508905876925565779464964484017658395856640042183501189936166796229401262263219057648635331533012738896686583968903920066675715159592442516237566914680940288101860479282353682399079001480480255486115754706415029110220950778803475286792910200053967615735760556837477396300059191735712997633207727834219913991344315973008900275615336201655833789392418810046082446762456032227060229979605306285243509397488318576243901968042528399180892330659624762479423607633286903097600140600438694207576303707434063273623306165842577294242334316796608727071143293552425138019005631585667100288361996910220942121467725458551685060828190981611494896123915090324678553425292040554082304574312201264321714190481006068254444269845360368225272291488289146510953499327179258613812793342807154491021321965617424052989737799625261066779359457632754681396050005535523095853248812723609459118206086715710498991971024338862911046335232741878763215869222848550762064068991047414515305865344335567704208455104704407825777018869529093938133190390399657218886175277193007478358560612421167178269603866333189019563097503798619624862865382904011047064323960808361889886257537426343653792485568020384659918659766173130665002945047030765231995480495961767267645756555495034482999995672482129932824389233856307574995535922561287367810053999216048457239212563165068016092037292517279404908187751003932735563884687056464744236321222506653908833830469017427952581940232850367018144379221624615410892994983247756397506274685606123790099266507667027947054902379044702175143322630617672721929438812068530667414602041575755863349681388911695212125840566518801285028007520205122391889266262803781370597650658772256403189433543112214575626622231905247838301373623793549279232872283591041193540729489206960648817054097329960525732129622849489836938556207067465944282618533606370532910022295057557887304847247586357018852825311923970264044245178467446856019985770428951568872741446496024410044251464575829208967681843123826590420947516450622261116209695445974392195917145649861444801878714298737318801618280614119429610406492023625835955551199829143695034474873720665230574809475822277772858919316004296891479438432963823862842315281391832880367686201125965128844787868318507440424528362645578478849898036810015093990372934428740924073938376245251451777117681169887992534424740888290911923250160854228471960979452682138258187538700515886177760693157217689782292291966081853620388638045673259389335828021500482642705587340788080551075634036638150448403216727609426928525605973434773317438671959774455666251538267217677851934386765189812513312481497310244698717074463397804668742181665939397777997829070170118955350354728732389598918186412710061126138347559332710553255355056187234504300003903961676373751119456910620657669132434471122014281207478122186535189101310466800771073095625908792592197173970595596959815877539905987417588403604685453639483928023355519469775820099356351710801478957988475414323181834564278912502071761650521821338059041544419429736911662395437025220219043009788926480532643919997114670443615916929759484083922380385867188204037479591592333438683954273544724615065074976010824026078393605697505101820812046978879713130942734408626481387961607924474327650501139610475930251567257539947331523116141615743401198958238289565239510453815696435454341522145698983680570903937632720438324667945499796802540404028941528949085150365154437638026469993708454141943770638094374270748383141576691729666141595555180064418784988410435330372241886181614300789055443564014538270962150056060446593777758170954122511749216554438213402843266118336572711569792085842027234065175700775556703116449110038328621815048904020777481448380586131581438643004149081508838550138830115302734622949106755663698093798816998058443377840839990528040169770802439225855452347539739574551627737910286268336868708914893911823453059392917226144610011111993978761772554810560201923109173511570035806439362258136230406305226527418449581073018659615885574484440111699046347071768396523671900270287820572492577766486376354493577906482167520220512637872430515775852032528315660796289968959727256585633800265552007293545487105625900317635201201042212718420079339929154445097933215918376578266670430783787389304616991357132292849835121347690678654833442069670263788944979005194597945342712155725856303489233589840301645006977669586233157931123183445385600213678677997650864543606497134720181382485786871119702892309630693234267215874492890400890211604412457401282494126891441542697857946318174169999933827682079394254947443541909334985806948390566659290615001315181628064966124841466456481064538455330554154188505159960070645952610873389691986956951291419079229282136266362033777608889734161588563867108467454785201132346204457827402042431211462147847889801161860967428734437499823191489883707833763147863249489778037117304743530113869193445720129828221357170384453553496442142865575008580374967149912895956690701466628075803888271792126151132593993350975144669665278216496712272313755699729257274244287236127135803618415707784891332862542042673373149183740301392545558224494526768191447522517785621711555804033736185517367174838587475095846455444545605052176066074884290617265980126778609435967451758878597532168696279821889346821190344269296910776448839180712220481387499648561067597928335914841336816457509035851894869840270105069765767687538469842118753640951944695550259309666036473466682701029767000250470386291101537689828743135563731800445476694198993675463409552902034421108037913531765179078403915332457814439162383447115605492212676381216173882200790646118414943026730527857725519204493369973517632087474563556080496026960597895675964580654276787734524061300335360962127187190917928355794600063050578399536992459844420656609032456839354172965731909814852602100768797472193431342348149518956603176103041397612867598483522392615702227009927025229369332443356965664428832875115699094166845305502046568613524748643212777309360844030047555089053815518257972313266338935010101764438058587402531997461074132595480184462155659561022754468843956367132489264402563104139199364279974012133319077547859894577096143622173134391486199547785279778631902761215388142349782948568766311535354915528553623792321084426587935608130593516476844772014067585987978685181131169935957436937281641614163878838714210364528803107684112029533747988981848285899360532113216256046623793142112005003394759091941292392561011668122018155382978982876854069258879280857937655527602058686112420265877235974428546815765337862071682105203032859712518281347773532483714890539397465896141360249993371597919038684346003311181659732979588168858035391324341518023015827584356248831165665593498895767102532146075245504822932972435073653111426007716024818321879905046528760983517282893964460706583181802040005827832368536567613611211470344685707581264599896518762262814040165347962702384974696592540005524049739039619554417268015209562743597038911016933236511925167602913146080615705020692561718467311421428976874672015234540102520438928036015831231162068954378954090358030581619268175691092315513079866198723675139054404457718656720091896776221421517188910081709789376666464117341300939550550897299042706170932375517767086240680197294895570253450215354451179269915983486660289757118587011409673582401487002495789141230691657571201168405663331847004187906648108685525245528279779755718926504597665166707996868258321943881056222068178396738332004602607855513398387660106061739379432670784251240718706888864855716093086233276977098994636636992586939637812349858618609153370710702977748355074422978536482466104136988322039150485472737378722190965369134156623267244208069402960612231614694299733489856037171993340057262319926849934217079306316173860567103220441326051696166841552883863452804801330961385340608794240956730538826116495275842832149092808686778740709460620996398979488998390317112819834536514577444938891535974236027809080505662347971870517422565328825808042479878335770019842687038606047305626465811867466581707672301420840434672048538539459424485376060144833445466518354050283972465527778216104979372201053187284197003603553867387851816111725982550987358273111585382577101148851712440990876892939243644653366833902186875778049999827018862472940552416362311253374757379483319163162278826376341111393354952448458484365362276334316741791557497568888849318665287448984345295417110960066786690422308153739038696398763874550550884113336075912108900836491061811746570058414752222982641940301678448817838527339427810500048464176809315366438057781600342797276030719828846850151479312402262932697671068200727577670036874163043764409094655080031820755287239282381453964969221932678378068726697637187820883319396894577849063488854969421159824284998953979521979045287250257534491130177827633597449951533917237411378960924078589415262973973382935828204444582854443842493226802447233164530992261237565839451090471747957750720057725038438274818776151629144644807918504537010049895620957379637380283667869038107884230326421059433482668354961905451804757603110259507165087008231667247596568290890464500858831774270483399898587714131392303238463244350445469389188016327475597424231208935774905813336508549242154966503135335026949844754974249847157702132131103135477148123115922298154074590373050137175009396903253986491861509941244381326791750251232094336091321701790333098579894070386751772762783141990844011122550550642337619543210732448802506470868090384482963271048299454296613649036809264615724855379892559816522884095707806428922487718560779840819709251611432732863589540586310088889917592927829276054135416241929020861691652737707863624792228591959588415498590714757540424750098097905718934034084802239527677719703471979070735959122055693587137245015889527175197506473575376109230359601673966843452437157796035037318821434925900907747707056408935360484203705912934603668566397540564990559309386331173228635480099606341243590030895508505829086174696599672036936910524054673656199250837001798933848224001889994697732370069959934704795887337878521032003158065645494417022415028864806818990461295638967449752428331503901071942009781014458607212208467058049717167766786559464906407069592733419291191577159030802339400982785863111747308822083102546147709398508664905284650929033004591767102650269566691369870944862835846527130192188118364628099631306310496309520145701654092537405242432890412118059028077779512445774626194031732286173352720798705140279476328712216037986025369163148009003345407636000797537225684333198506030290135874719424140458138481063554122141261624180868712650565620963587981621972156537031144754841256528704429832936024969587505647559761827446523279652366452519199937797137502298218645309746587352841633523671468018187018485717056383703448218531464877639778107186393012434917136566917665961073364489984007781569090212064814422243831678985883999493236688949563898950761190706360141811887297826496245695892107880211323941558214983914431026742249649689373803164322913721477676596350283923421824742674151283210747037646539571075122372437875754513067481588598594054603115376528636511235840796601388326406246598533005029791130692304270952956732705188631724704094269781469926892424305060356624525266116119080896891422948721718071332366649563761721362292329844451889721591117851455237586772601017876230076831474614180793203435217718700593956111183861590390299525047089103168600108691303627473865007527415408515733158284030330596106838272981497659099886031456252559449869844630256565859694714585507728624764378518812055234620151281101698645794801383918574730059397471002403587945187869963946184367277464753149863026710370969777318627199876485905776321428118734472364783889521105617298375022096128312258504533330535939391910830040793539764438605619866327563829134123966597959722032449143757938899805747410147049011877125661136134468584183839517812577550855539349984184548084180502569297879928601775538336689016201912573867655576010451601437286616225879442370227247740074060944725172053545098355703884590725091777487474908487268680779247936068178403833777685711956962079281849780704418764266252922289548406983464704785583945845196832439212255579366160950708312627285321689302129257351590818029063309106674974759285972118011477963335564314881501778261114848004126216483405644461084560700110425038259135084220818046599968595786878351308092793046909612439862435080619932769167681247746388493780857372540024437936830606457968954641408823246194517992170207028983135511456577200874281747357741734851748796724583603066936239424923879460273962282756367120192470018900508593497163555056182810516087209089077256315236898349723356067024349203123087393300
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c4 : packedCheck codebook 256 z4 factors [] x4 y4 262111 = true := by decide +kernel
private theorem k4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 y4 262111 → False := by
  apply packed_sound C codebook 256 z4 factors [] ?_ x4 y4 262111 c4
  intro X Y N hh
  simp at hh
private def x5 : List ℕ := [8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y5 : List ℕ := [121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z5 : ℕ := 95137408050074725158019097379149432169401281887605487664502419932800172860251874976874266223603477440450380908161770488645199114148521517083824554970167628291230984782254346857083465309807478704148381099050212898672028104834635092449876660577507146794052967997868462623741387780378618281964590432113497460025038457239517572419880791559629236640496258965673407563653368498781846460588228271387058840751769022706966177402566313798880127117753314102723411886783819715748117389275454562181342080863612341890307820894112877886417988322968903336662237344607451648133906366609669114933587309834610767369335111041228421764394262556595470699033651647381316195163679266525940912634890203373856415779890345761110949602451900678683519628952165862454189387090986558664993975235917914844539279865976297694156492473790431377826619746018971252064277502355491759062358416822357351202143272246444062486646231432529264905608701648289059187649651589462032709949825752722791432059597905575208796651586668206715926058330727162588977674559690005199488623183450713296797311989799763043043611505520692973755065653425207992436048785268891585803411855525705502493879907644268228242758129823606173641219321384944957968419276953394199427780514219520308528314315221731542129983150036830164021234015124955005794208585057816239582586155893482063148401148347127971016849428547836129843391856206484107007156587492481974623542255187954216238559007067773546441777403490289628415262453243829549907573130438881379061774043896418310487053635714837589931036208303123870770920105147773382847263078411959634078840881502023991433187584107843724229124024620953356124689344993917414455827645491348508924479850496219085144593370751822250078688322866419641300756375578776980161930631586419353976218311254418418388435893077042655203379088498810812706889240399695590038823071857086240705789119326306334067917963139165648681704770796356196758481856516176243091470781331377457157277963828366815464023382380577133943809014972605134086349378456847032853035096942982907719678138242391117027478711462242431756726191572978285294217384407629359757294444734527578834155109344784540301376355732502985197187635712463911056687906390047421953150549372481568114247755782286331287967218367813227936657418768119785829182592113328490449191512106476535612238390452270294104213915065947779264527490972929068716732304401211230688313356242886840150686358877435966585329790779682667018170855774609290548371344844723139764601774178297991350026545248374489916775994546761372738604776336795561881936274722366191755879518468239317231051418318598298657497027473540792719844753656980901273957153332666220335105511667519613417357833720775552919580332560590538181248311973411395277982960030167276093263203886907331460680399006394942065801443623709073920467977245664308248575319686640800968389864039550097076277727743276216646645377155600595328692660477681006287426418513481317615690308270197811308549712950265877417225852402355864132589823731538395104037338349961136874127205178478337569142936939268934784226755136862251930418729408933682062706230224089596670567428680359998002871950781103358362843990898963610179594589410395421140951793084250555620579706082388122780042878181416484125068989431589716599513812887643302714176263131016174380313614490719911279743896064759096346144328210639416939127891034971475647234806446388574322490531572728967781083034434127782726946229530378470813090267274644119066257082568225487890616437093992358262164029473976927401149100336936219102876193625598000472623305441683613618829350876956453020660818454303764297450264025274243895824673630306450729007390256026765258446087113260009860272565078929999354994949787205462622847455216355645512965353430877476522484674584788401192932524677237183585697439431388213912391199419933707502002485713066684460263561483768475893683803952676169820106214845667226566174687531060056556208184708991035931241126075087982155968897426474578437010882260396340831995441703875632167211712320321237453074256757214965133116812779590906902649836515562657199607296717860074519496092594742606459866325017754591060420777968861257284900430324164815560725396818880156587944555557326900204624520006153620593832675448898879859393399050079916127566189392943539055248464376969840674015873183671971874657861060528416762159203894448798545217209573814435804363143673949551669970254131697840720483092692993388491799444762676342754678151013662111174128869802298797149651579230761084032428915098215512910618254984278370792855741528989924149907024572517740345697431425706574138195506592866719637729019922871484369194508902772018070912033855565231006749041651299061009131618634447867129905439774029347814832509028654961571695173526639093037565342111060357165552288095849934875218451790681603487719027750331479002123440010040087616978449331979804783195060697403696170752793901330555267061240238460774650140076427116518232121229682934242731016948150508633851947343658828188521719132872452289084767455709583590347317564172522577880671009532720525307360475562136234569326549463061196935188321377880360400157415979839591542299835016822679288508170173811776724200173608357186554007777771854435712372464237605908575151859065537655471960848229606410814355763503499789006619396057936982486194726191424062494264108504978169309617763723151112329627670758912284862687656607011600331405968771424874576812395982258627248839558940665366515724251828313092940706054327642000901066404426554581642163030153289403347465580173878638126303817524583121911042123853104056445068142317694701515970194133475354569580029379817395888258425875684836433136465785763746889002536391233181006416256952096460232246245808409730053143587606278352260089873453311371707289243615015234980035419896678651611074707805766088151400943108926411141256522060148164450953128873707356748735351479434051141527101247337923976558088665569025373681255322559287518973441182075909312944314070292267612973871461084977428470866061560226543637605160991611713615551572766486777019936426659739657538669106193494498922171920562272397955638774642072381045283159203785433249906235729644844263611289742726800355475727755079526011157057366978624067564916867947100160273334312132288049054111545451345712526247301876101852663677902229724403965249786873815131194565607812903105746302125901746826945126575103502756115502774125989516658873127100571666532760037506659806882322005634932604129865809360880031332489947115629772955033546957891390672686099451052853177082292099861096355157384412826891609135995883603790285021496879177860656962055288602566464725272409038942856990705093728947041987873634825269267916983441140991388638226082483840454118254653510327733516956500813881490408066472631489744171221411132291653137521677019526571542211684460636209751207479200006153479476578244515709645038353553388943069412952814443189813919946555289414704834059852051099901221715342851998883453275001954479882498465172842830182997608645877022859500129214145599079578819966336331973316077501799686012715327497501372062669711441846439504623596711430039574670161307553238819633098292425104448352175576400165405127263716893590512875956539717076537303862743862220940570947722385554448105729603267327541482824948699863839700036606638972858891207810713581866153864592324959655284709866850581163740880903579219280382970146193997229089485597484097435312963573932139504591152953785350042723946574381538758180693984030406044647282815218656915775975963863566549740665350539854952530109374714313240037006711636636368717696152889223827119144767958092998064333216870186576431596600263021446341316790269933623332146983495901871647985240571227223373414895611082773962784777531654102452979670400626554143575665250120249861278920867840571601524659144108651480380961731249887168670323173132210172722623729081589021819211497669369234103474072373643338156137591035630162573735966332268157577673274870522563525680386141890102380069680842948535801382696723417694350096485540527224534568027905015970003885372242388168564093527610709489001748574598711271605560506134525444821840129274777678147214739884575252986470487119869008825520631857355274888925146514388301103707263909908789153848937085382596852209052018005760018174682346304667670558769011211324783214030443569275386195754558374754286242771511878476247419939385777970233079891803607897401066377173339993134291950063447969467303500306343759372815985223237109096304253564766450901679098839918227516630458338577708918924879204723954730435806089587464220062132761299763983196743994958818064602035355277239429265276573956184363431608663571929739271157315335567444721286079713601091034989196047367345573296349404497562575673419415818455485302829661967498901584919403844010628622313215695443133034130818630589541168304136928123333061008298932305752741962809000898250892948959174855524824889974020133670695035157496059157995433324894564063396670616428771933664691507013433183487902420260374900292345869988397060626299977665326035640835701752779071900327541035635000148610031014089295117873170884499087064699085926003749667553715088129798613509760903044572900024526670235266258080765866273024014764499666703361255599480297081919377706221014045193737441751974115699864625878963775961030803733120181461423018404529853352093074661559369995857297712707828018120810378507949066833440445949450792005651995195025922650939692946835898353440303408170674090274447640037416266366489197245941684717229452411945614945251950498230885539285693201457304926478582200739260751597730927583967538885085697100655148159219119351856991470683077992122516321225687175695794019825189815882809580543621680529888639259819953164362851556767683772456666440023383835196533162225684567588677341804279612146158030713069268747900623755744427633288247923763708416103354249047915139470431894432269468730805393314718485072254777410229747527546846349867151009166259854160161815291964422467690391383515419940596964144943158455114880569036448412801289862603943644903400334521893932311326920239292886912422052764376828358405626315567699790665774802610060353109923631894202826610361586709788296057648248403107862892251711011561953013970287346813077376409423989704324864000526158167118135845973019494485539347567239863038460109661920441340817542051792709558890434363335793500442125234899564390063468736689620742328866383521546959816483940239248337706196491387914860034464818502379136916731062217283282719421436425939339038596290012469657930113767317029552996974647031457509136305477778695480234116466272225577516846517982874773835696193541321550112297214903799791610440389716094512030578115430757723323390812243878200928420621340681394637932725377287697220358303925224851532076630833834529417073529136942263316885636568490980465927531423108287803413885400763833430010674440064140181059202798535829937019566468979316008798167204620583899940236125414820914093337037670783485131337953303366023471194309264458491553834425844373540568203232307147849675863206138987328680452722343746559329981254195272812474048376312188594891485172735820170699859939293763344803740381550101769936208613957492299781386831318718287969851854440950623479849240253908490760663095956524409941050128102058352389869109412849879344676941525281559538123379292224014300757997250157727759477366875035827558876411801316128442982937751420169368602392152497147156703859584584592716389430323834618493999537705667831705487884214282620981943321151203155513524163612966731606216318563534826890298633605350261258784666650087044264074994035861638854265795337320918227220827827038303407316765444766845113575343300499581366750872917372431400551016101239011842873410728206787880806507808246824808579817328084079451927255575623393104387897143185456890775547249976186718598931258737681317888177681895556724262429096313228496624875390329023394205842854042781008470354992750311327564296185338577626396286420562328793982755745912637203713466933590815764090460515464209881955606073412271574678107489525915217051768151304648447626239839714222440192841227086940093831211325986983943780168564750074443183931432405735658361769421949572024484802777268573420506562933486586276506239106980522007643916823040345898563595240050564395709208987280826778834853543681237848482813011697317369003247794991485661281240674530661118673613765176837481294656358108822783112531171971856955283739184955497135606863763718514697249634170989294140998742665888540120925125967712398024556859861250941668150170308277106230989826293252444903551098902088253896798818112267019303562720444917688613866904075799262328625243151088540166635615855293514861965055280774449515999449940744532783880553238245630419805513426465966693987774179209617142928285537120762271953228257299104328173105756373480620999622589628550882738696990489973579043441122326382267337373651280953970752847416933168703494586382246225721211546321148232041421841128666519538161473267868639834733799013362537751083304466620066181163537461954291761398741899343392810170226542583975325314924443122924668096295600414439803063738414468472281353901234244853155882022525367125650436190496404141134910436966114617310831685599295641184983076113152820030013622678043588021123596000005967203769201996394369718336861503224674019995385559477047933268482439472998713180731907760487470994342989742369111816577950936175826952075783418333153782077100308433924802163874393236008610890585785260397943358037609841232986054480294458819115825712497499121978430528574894508203011925355666982327897657916921573675082683598070994762316564
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c5 : packedCheck codebook 256 z5 factors [(x3,y3,262111),(x4,y4,262111)] x5 y5 131071 = true := by decide +kernel
private theorem k5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 131071 → False := by
  apply packed_sound C codebook 256 z5 factors [(x3,y3,262111),(x4,y4,262111)] ?_ x5 y5 131071 c5
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k3 C
  · exact k4 C
private def x6 : List ℕ := [8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y6 : List ℕ := [79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z6 : ℕ := 2181858474574709513035084711529916919892080294266679046415122160778321198469122351942071587733248981110722494708076413199163144051775430057584398660322059453410592137912909800418116677291812672542670815382478250390958607574721742722991926420178581224347797822850719291824655762570997420181702713222254192339954333513648228324583670637085574211483714093103306642479840435483169893030088546498592387166133834359795719601247881409826363685372537563847354534783918147721079172184387653277916874405719557878403104584259650974360985075009483375907910597291288080313026731956225596175361679998470983297025145185971414027970928513814096097848562365511266001551821996240717748082312266818823939064301398018791342559215268640245211961329576451808870954572660444081848419827719975706565926167620459623034313844219564161257765249044876924093414611173790049767214144317015482007098623396845215347642476970064254621039246279519049416050683034971111383458129016123588132292286755850063275251386651868385151840132477815530462490091935547845902808189120723999019992867280902139792656372205339332946389800502139107975220210080919313540479591310534220139904459512670410576633905327643900603518806677280990257128890608635646070700329934217226573361392258901706624236783571726962571012525901004520864949862692281539698535941420287822478494852271906105730924293965331254292797453992005063242637949968801527097020606944579282317037658006970341024379394405783368605876750489435210825682195867673226944592673083080493653234836146691443048358480259623452210598956261397876009955011225711955247209361400607324468383170858974879632335239605286426376326467753519481362102231465946622040832646033177311707427883738549950671077983385090795440693635788529966856578855899898068550962928236939875614534903023223608809764358277917803791363932259664623260060113726988619525811126409434483789507688593950311079459317066792225985343368318725958960910739929171469971044873422976698898885099562876662279835858032530035321557942920148115028740804504033174235895880599346827499887443849419358039025819588731447034865632708490985518631529872595596352671248503030234949182273642715118701529254587128202911742916856353248524055577787550503273669371990896190992886593595014119984102773826118887808692363422079331209711091264072174643427606702089046945845672015362768047784653592857994537770010077330865377300491749948878072890821014054673049822020185263515656733985212808194860382830466487936251201906464374856868666615879196697658786162342802030440748907952914163472282067999041837997231670010005260805466219840089741984197889736637717716232280060506936894028182004604922571611280228980248129833346031389246045959805459032896586874704310637136441846394742576099707463087549472861601787105464106927544121345223812857091317683903777363958921900500114110970881303881580795660175507034450519082511477578881450593697037448882669579675124391849087701592408505466553010001950524638854781974428799854375054588702800872749316343268623157012609836964453886541580464050438833940825798731164282332920870348974486573804284464566731464453081920404001675001601336209864573185848070734631814291593029803359429714947662040508531265983165715876847103877854561607077820628847540827851402149572647580533762037904517892429296046580903160770924410054150502915240967086324351297017669617054215135256648398716741736644613333349364057086251540743015807974094943122719594452966039853938554239242071065827643074195396759788205465200129169256857331514729565284855627384709930031779060885658969220626066140981745630384737330587875458134518869215299258853603786565873409596296914429139485715785212822769950128436338800824632276108703216104840542294414390168464866958774640985678729815721285116592504970867660603865515572568949091752256688681709230780141905825831704457957028463716629761863209905459535480214091491782141925787519767216502586048441268211014558549034813983401102788952280960556530729665786095042464002357037884224918942229001606038108587828837215036788202193684214017275770391797700302963317310140804197642346151183153162438068944078948224330546625466531100571376620748926342103526738629351051310833612711304678155361707447289368153825993842666582325235615974556551472945463169174555943079795810956922486729139702139947686656480414685988432852609716463787089619297940199910186952639037174472976304675821077235255638768613215807520543942762841393164427204400743453418805009438535703038077981953240147964560956362167552414097917068773775504356877745210791792189931365233015006699493158583986825167559950855243341275168298784219467866195246714252574088919661240886234129138880581615487166118510822469320784567611023986946741964398417668528545803141001069428551883509248287374966571795309024935999622532878931061746913445837874781672190616393646099050965978500989153730689654333763669440602491021640070521808961576395831778003211742128514507135329816596518535459620007506289947733055161108837427884304273008013960001011342651287194509056618798000548173687422566489080343390599484129629698361232612744521035714448738884496982055268953784597649147968886437979421349288061880290115913032929398086695374694682150538932374661758604777515246403567134456086901795990322937729632386203802531187037709151117237805328765164988482383864056947564705651385591445355085493271390739316785802963130964738458194034014746294201593306863075260769013871388051552162436036729614687349495670977406308498921755697254452609093082017528205148677416182431046304228808916155530602789688992196317396039809254542515464091809080485054147390959758003286813603613663591074104815759558882061772697323339055709845748279559324769843032952642995030992991337578300999937847747859993576203357842296733828404168155204940620926633083421727226075630887807686942437586887478758656888337065257709880294398998510694315389475518809304096749939065141839089865385112412157943678499976225923235421738978313971093253738425850115407251475413016791272201381874606614557942649307412763427779464533636957378361043392404789794718579346468526059066387657263984373686383169948525126989739563587451598338143078339237239282621198668074796222678510124455559887493856761877627202248382071098897147459023923858048136730999902377108570788105002659628913446326353298127194000906159834713925516348546430370013420571038154549076361032207907554873813717137003010072206690985307835886057956500924313332418202214704931027292974410315388772187180859613893091232611640421933620710038063577574600596471118404380611778402462508864756028805390858983197276755548052902708193001751768587558800329039711506855963152918549871898214402454695827532413161803771913856333961820678201457080900467295797816493209279894131070262833593221833702321890108487211033098096020848456359086668666342955952445885873486629113687987437528720441388113302023092035204763493652563817551008037404639211318821027293340228376338000406142062557112859583527121582872139862536747612175106865630967489373359873058516278903291080358365818038015970472505403306861111712675637406900897216362718627599179111485545090377943743301921467987343114753221143290783837218500650174584607105979898888255514751186084815669125388532774475328513052972900536415652028800554787065835688533413611353578427284555103421037453072559181660030055505587285901231182827804971328704800551619755221872624076825501662102653091452868081419336701108653612069298221131131234385092153366307095569868596496046323283065413884912010310713316404125653026297009738473991118151568785528876852386157368779529896319267432371097716095001443046290168892995735099709038937008587521796017904000172204708703291081488211933876638621007569008273809693008779690032445669329514166732331602809404931663636444964139686726071523380811150372329331122992771054537513953987818262351565306410916923238533890658564624665112148916056158311818809975279947663170081040999820346784847709828471100927498088911711785467371224447104012242965908923049986656634468410539417786949531487387886148496588231360416501712641804280720726050724580734617258392872964618279096152096721156888887940208652289212249544371413537042074019703784276710320269066382453672558222350992975310978504007321611776017188959139640549519237081023804663963384548627765416373856082764936956813875277317985785343652291174254639122152250442500629140251719670934249242647560431562023899770458985242728137805631389725836516740947712931075718464783221828846393769357553621180193187262106641430042873657951522998382738946502617130118502724789220034167149681376505585753271825061136219733558576103508378716189073153963202727343428794971405099806567779802700049584783119425320412718579433335486181307038077854409157472074802470375525359448997376242515523088130203633320060568257647993465466683326679555218870244460631643949420134927457616408643380026601530839373127126535397846526631430006068877941094353670685200008626082841779163498882911830863013420851331529823770702603916927216792253281928148039416812401970338952750106019206103804586235575471178826066854168428114029479243852696729173171569828452078011955470364544740374928940244855287154970962663424894232964055301801260018144388162263736705268171003168879776320821160420594343488767122129884727298536606947539288998962346924309108751925496826013328948071168228934735360095593497843739613676087216960084769565136900004039106351204972565276941150042613774713316225273209108869669868903185743858394199074508639440524897327143553457495519736091428604771966290310401547902157818467485662664114222101113757327320301197149045184666717531612252429129462950011120398947815233498043439186303646732257219378685405023954885428883163559638442601860264265827145985375145430266142231977936715526412092710394199286792270257504495919077295803811527666792853286981710500206342319461850405418373571087936792064573700706776803046129588447194348067286304342019776534757075798874518363552276637392907254550167100286405225207747822871885824129573384367955736867950598208305852357680959350958411356351033582440571353179969962980644168861420989065529356705832062967416565442523998560661980192842808927367570773957029070064612948734560996538156198305893233788672224115994306765252539766652472874751084896744015150402738316553551465533785346734386076070370024520059497084719246620005870053542646456129284125326704252569936917104126378204080336666330731740421636309537431541948196081021007145246771061664712012463614751197241241650090654549828314301946834676473833146525944753122098276718423892
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c6 : packedCheck codebook 256 z6 factors [(x5,y5,131071)] x6 y6 91463 = true := by decide +kernel
private theorem k6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6 y6 91463 → False := by
  apply packed_sound C codebook 256 z6 factors [(x5,y5,131071)] ?_ x6 y6 91463 c6
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k5 C
private def x7 : List ℕ := [8191,6143,367,127,103,43,37,23,19,13,11,7,5]
private def y7 : List ℕ := [26161,24571,16381,13183,11743,9397,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z7 : ℕ := 203252477351696951798485883336800057556596459483260918800094759606127036594321340611249877777184624611804513807001373421969306768556214067621159176720897795413951384366263175302583593685732698193223855987960526709574576872582797099032700685121210698783298927208290204067180698547671489749762554148217249912053372591142567687249169806555181786305809122886719679008343790866097645142779849942471378888199347494465337475879826662034365705734972271740488258093260789654858587696550092863213341636482470282026503358770685410534100113970146242961305782898040863892140887799231815745916989763675546718518350833397502702886922643981786306681735014702182614187588822344008586143463153808646060588968317964949233679843168532755919868105640589531526637293346689525770088095001247173775599614364295307628581017182008283177584919933694607303456866050570785025721871874536932594717726142778888824776754545292316378174240290605934547924564010637640034633173469579470196069296183800440555807203388429328731911063056774361404561800534932578372551239785692208073305287265032076754145946495966879209607127156339158301398271762173035950685846295278496164115188242669867938009575621438434935633967486604046352926693219960057593557544628838267308846049945321492101760539741765271572291458763422963931729055033709140314446450650702530594469925961599223538721548780170970931725713235289622869385633310723435564570551582765415825446203282829768281039703216660189731684407122806538423965952358153319151848166914954126698673130434347689234586290906247096925112597803930118905359618154555124734210015694055015343622510786689754659814159967008156259795989805020151309659553988019089488330754244452405956975321083508532752780942295221819082764984481293253508502547518022992594538948759864339948347365826420037340578805817141963972362854433853805731434841246894201526647863559540189182045775887331516963754022462315438593011037972633273687217041656925150270918806118896654935929268915316222009352756011849676691013183149981528724685482217845702665811301765227097360617443524131588075923584257438994404739173039015794758943070746886209303079017352991989567309502387493596167904542890641298444773170956795282552844966114490695337277582533900756589574005729014906772574356652006030326952272165462355358623096824754973620213844625645764057395756186419779842676190912107612916359176413831297825259331438846499436363444788517870328945682513253154672848732603605073856511057596847594793611319303983934612554920471083963180559791179328762176801595964521463868162716435148325919521205428078914825416977917078473936670932055421340792772596616377092771105147906377188492818754808469492907585317416599933859207881136605392132649698746716909358945886099381473939908696442023469375036384060500103565906070137980958460362089783366128434906262489791864120496128613673616932791783707317347793339690198081470934677137537399942059734875682620410747800026323586272190436573356673910636183578607993605493066846117067352161513224884769590396756820429017113669308288050294972557990427445149319492441748464429842100365683259515695018612522512121133656463673923235871684723959954772824341513377474616159862374698504624442359876060927696672638252514415772833821874804598678208341105098336232660062083316038272435135345623316731342945363241737986902159052826180124359570053491210327360595627642874779297536367211214200051009423509425987997813570455804955245681387812321161087795778711326106540117042145928151046455897578935082471602221335288243936939946037931819709889366201077452453095812659887535497115104907744125707337225247025405436005382322786934486094768898523494477649709585383359926093139235768246669036564020891897966325460918300411123891803282050003304772950656966512975015470201497780810564709644584603283134005343094936296321905289851584812498330919684403887865494924790195820231412364577601758391558419895036000896545282292849658423805725851774228899832024616128384569992397771530395460969830843372870999810397762110947125654380356882637368669424428460964172857800757696521323650899401585032483295318717626010054872799207175481931320499624185454711470420039632523207869515546170825277590972266761041091025137536285462345463007760311847583805173298490897495709555795993552428907465085687899923475390259797696216666319471587159871242244386967776072460626175392461624377379852563343658288621134508706471953840671991310608492085982997518649831894885637411652073444832557499991620324070092739088310165472645538563696223106255025566234676939560783671080809092415440470079040996183967969163999882545152832353117433048146985382913426017885442082743342523105097609904864214071022873661257924456432906966350744073225216457311823091913101089250353491266226766703490519446442286799754005159016034676808899818418401499795727140228954831729074952216897489808502374640641163098229139267171135486347797953587378497195531432766211507215050780059470562092128196694720440777569364998231621886071892214183710140520928665290165825715826446829504680040669362724474364536142589871793790163717201546836120736526337962752728515247278129049971985300735283485789532777860656334141985430502038385935906686151047322027357200458169735466500790552775494733818651056732571633248591750037703196101794679766755497109237957567244541380043839721110179153672165543674991411134607588678634953448106910170689970859951129311662652465606895708679771506963444084274571452804416279518179036759919217052918018383833422131636688526439364359230739925346499617595800629792029503032081082403032826787496525908349801362252756567590991506676442433714341193170062670755556862797636244455131532327422302860062509388492948838367033552144263307169818587221532549936815944126956226298254416020432987589611855194317392041486627669346815008442574228100980967180162912121601805639866637256748179970488847690602913424176517183814865791545724574209100763115485432524631640947050518108276122636128930655354333768681632019798711721332351384065221037333178856718622361380304731065719781141837720260626235066506098631878723080419875607509746667320883372466124962374321582086245058342764246110569383655226876204733505525763849010345069003195449104376532360620320784773756110511971114964495420597199913982460923628987380796084537558763969232663655958258861048601001780862076019111914927042416193124610462410459187408504568521690447750830402876562478857154973631589679518343214567656025960328064281410692567234502791003023371922537764957195069545484362177472530926347649233396373782410350367090259733392592010816481942012195295616732163629173863669231795819740337581267926584978470142656524138241687984813702098475044397991842270684564265403408808260719692733429719363220340906197885103736333601577877122417671958027609025068226328996792777268521272697494335300462672040329149747926037415887158672947928597761566646203562461342597402993158796083096127109426191997615817486478540785484254657994083102003122752051839242635723069699535314847872194292936812521322691793916139674229369546574927468309777732302293262781001527393518531730437102879109231972725337695739113243785077640397313158929106819009796127071585546726245246788243481142665530599804667526502555153456329290360771683810597764279148019246574806914990078197244209957036817910992703100013100065314331580206464777408142833279949163330081968986189152720430956782905968144083719018222553866920620015001588340535370380996502309997293642559591070032459174968346484137790784448060307718810202628749689034950491194313105692127310250291482243695729163505578626208021084098660407098424247452801149912478092853182291349982793596518013349606802158305679847666525353183395393461566094435188660049342505304709016454927714688149275085637159296740386249805988120021527476229401835234646508939318376949441371809227416365247967215030765495750785189472795178746401412588362454297527586174907515045318769925528972692736456451258422893715984708697111648838021537025907483408113462848585222409676463237316959281740246422611942903502828212434711349030319949750574451201960537536975701114250422979005029282455261982912042651923621875816201530826309753774965506978243500430545830381917111605374023975070274705381154085102667136776418828122292889273149209842413913854756092686228190772653256159524422846664237184533647587490450667116351519206066327747487869651840773495305603591510616050196851983468781545573531957369015703893286499315546424267566141715259573994011292729388198244357658064413314205206353247034702644580562935834486866470867770080906032696392818157848557378198379562151797543245797969766447989276457312403071923430737845534967255593624992191000398409046385611883740332228913961056706390995740045562945252462956272308967345723878514500692398669076413798714762620405371095528145344276747388519390256092456247092478291287058814560833310237007997601826838434213618650784927519555715114579498160963821127472920033470215476639686283595170321164486019391566163003815009344933808960828454051898102413953101259200221385756400506371757319482119612435385993767302062931420814520904297791351770551048529571018684354661983006122315281111710013213227306625109067264559249045352013577791120858057334278618499560910650965140429177722101139384784987259734615252510177994025684590207648446122173742563006995901978194528113233734490005000315054460798472300637302575517029816996666676968153537873754930932077352214853626198164949717965948655895236845757012405191471213236663991692076218125928006341116404392945663057509978059459022109014114188504024082625603886529348003377361837505034986034805536615209425746688093320273695045614371778726485570243579374004332893413140357346773758270978667920140641071949012148630845743788844262387494781588688672874071647043773196965576603849665603489098327284004241167430897675970498683157781153622169590372033937745664027920831708426941705201095890394662197117101605994203727653836688520335925972228525223345487108565759930871340825559325545009828871794376485317128213136923697032227593095231721600258494281273516280728758616221454597853468912099471664100586626191114747227439728704891349883150391266407216656546464576720765486104731732564671377734975880066634342297676261442186291141114959310456464270032445179707792562043548401229943640737810698143574372681699851028031360590053435476784069767196655611638981119205327147432732934608701154170681403731357426112140407879385807552279205052307441471435669121728974285665290703933571655202141165136355845207065546870967914588058732803978689151239151018939651466767865334693572931072687788861789980558389471028756133215269871331000711546276203725839450919408983202313252221349559779431288291039781688898303045483005913713735564680055592134590306931631030665260642261426014246430587274102162946671064224105887523974868150215754424749381424714138975649125716844100869239172733729217071471280656724648513137691656600604166930240300285935703206641638842288883617827200621868067846337268198517025788281034387682882092403100588470731631778603950715228359271062620098392731521634693660949664198833253297283584101010521531377773229992495834903583886654185577390099357849361254646186328842617058641811933752487606983456234447232925415685872038352801059916491302047987569840402360780885259695196670328126284542480321003458830224131239489453808954522530952403156064366565268503473030640707497878678122727261766604846034502081006760495056805116698891087286735885865214997843799826116876728790684206493639550131273770395822132865237543116829090258060070618852855289323004474305702879450754744530409571281856093717911631192456430595312797277094931223951449015476468384657621053930977552544464419746083887052708745950430621344179500560302148748504704767360330018581317859687359665669653988234359691828028449313698141851601308728295901380932305235388165488566930664876367998156991635156894937606159520293405267461018051987523398591962771782174029672030329803657346977163985110361527059325810754670905263273995512397521679934192113052704189503383766714907354235304965689699716191533663927153014238249598206665851159195203656580807147667463735433343217994034961847686932077931750903812784024964421567876873922887943076118797271279263806824445502124810068
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c7 : packedCheck codebook 256 z7 factors [] x7 y7 37591 = true := by decide +kernel
private theorem k7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7 y7 37591 → False := by
  apply packed_sound C codebook 256 z7 factors [] ?_ x7 y7 37591 c7
  intro X Y N hh
  simp at hh
private def x8 : List ℕ := [7621,367,127,103,43,37,23,19,13,11,7,5]
private def y8 : List ℕ := [7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z8 : ℕ := 4675551826074293246784085374362407503782345821209454438736658223832198515177668232334639341701824466589174342267056713007357605060344009763765246912126476944997874150231322296366246457268661450799638754181356289792019528599194745023744547848762254786562857128715492050861295548589898000892140962291862388146889723613068409017324499546592437725375443059386971720820096601330304244144385504422303647642666075439250637648915277433571678725249065184038906919370318881650687847735493958339344132694882735724666224769986287768297324419094577171173264594699890308065354248922836204505939157090899087839976436198422509265670924193500076829555414438767452365645302413525364111968540779108743131261811963681919923863861304692611829258491537698629308185499191862887245799886504069074856458372332382016755119055837981488673102000525114226937576479472886628402250083277891671427757067001123581263085419372291261328645272294675449144773151031155500392907478123939295880073114270411631779013880546139837914647223677789890642985553447761155411685286535577748244110147163251363358200028168720930556436212553594028171041428678316453243763231072058455116853827062632411795641232825017724317509850885927122479252246166828862879189365654080699566811533334586361148595447527786706931300298712282972300823562825471891894905307354911726263574709881024841338707760049812719333596268726679157932203442295115784707245318425006355839274450044089617070277041275372708556510207148488754445648875777513677685062514412617595545671050823692010870724918568133962101240337350741413060650426131638261946917794699648832712319251339905035149071536082365239642898072139703256176091661987916977194697638833338094754529654758013793085525599709603542241211470811957553933359043012877227235187499133629655840811613352057707395303140299170985766332307998845955116657252110738184935859852894959126063419769068080868305744467446204598285522443168722783603068887112334424280591385663297958112545974810680997361532898182681369933153112899654986509601640524502221566659152253600041336052934664044163859953000705374956003632098397867649945260889381480294805728839547985006475960815294065913029772894780339787431388833358257029120060170220412564252286825285942492163236537196272626039982250391716665907488174822602510438156571029818922060373775544811800887594929937436393028552421763165178816532424963298413953601024188885201472253836415853891721271176008833376137022747590764085098887084493071242647583577900273524230900730047097251039807940077394743695949538946198131803784377106851585984904535163968879055758548380821751205112491959081456569572888172212105573635204898561778312238204969574773081931597934398522766846445731172714593659291420295158746648841238618203981034052495650042077357977136772497915309500068986897764653222572925239550371723751424067140611582964094193856951594075832714513209510521802705078626043096190738210258345691834452903215310424818553406987022967592846261160440612895555544288587415291924814529905311005178691731388416798373995782708407182448299017093179348052515170306904094417634988568969531150734205976946789508726198914750829492626545652515714045247504399887005041487912469713968421746377573695250940425739868550879465770772557363239981622728507325537940582515581950253745994622646513580096645530734272126268708974897846306341800096837118394903554911123505190503670506033698681858196851986277175966029882104052265632559635856376751952486451965551453167178076696292784537070984749295469260332056374102300303769489354634726703700316058701411636215822497291897302091738366873930793161892471898912237795989596119417139871540950356685765532738131002490205877664171049373752431036041340281102545992468713173084998566296927444865357302025727723337675897149141520904246479273755126098177254684946293408704362121224146010015867735052408539780595194437168618963496821406971316204061279171456771816700055867525319216457662223664875694610367837381629233785340272141001191805754765301186323158992325187298272505911471926179614327441361935968494897002308027963066713319222924283028571987265279911051233624993934420541401966599733679843758221782901293709882924971628655589522877520774434812686367250527323397864519478579553753661533288811216234704435469041230549150662112350123692708897254531700692149952493195070038065810943905560862351538528013184482804420057746893537300524449621235501775552107386208222957355707604902847836966134267525614265304943608912832568589507685494448319209988658141378342068690699890298971430848818130581361239460180003927602540874131768575428153083078800817683676115911520025784006521383470695059217344577579049413129729796364329016932582507299202178475576691122531852953544930789545451124039246776815525313751942832957339901553734799586548355347527149940978142787508935012960168918904329943066773628738744672637180448910059002733804297488789203665641216772179920878384158800771097392095672452377304353606504607550364085420928115599542123657701207537624980306436159270981057785827491418302105663383489536023680563636695744263363686739589461787669872986343669778704401931678730689983902621589602123113568493389190929184145694745512276150711920765580223610053264913064314076819831358379173533407746193991687800289803853295989565318405786873779448368110344015379402495004369206888878713762129425953786390407520221463870427926436883097401490296834436781433340184123983899199872345430971735153453617567121690883914754045004134880962640593116721790134368975156663880982957343906588546674057701688693003804968861598625181149760881776479091362418188970495636529165727357448489846801890663380027759475742591909477677683022597054496196634879167181552925992103377963947595694145207571400222060244774439801512052944389444858862722313805055660256802066869263783498781826770003625092276083053138370282429820637900613830546580516368777787497090381335586232977437362841418567100504034592176235992868267225889773447261209678792851181334862449097152246906290707093651311315732439880722449578328159051182366249868553990442733150924240392677379367801201821490633280713952527353490857998663108278695922445038942499650346011552620790342215281993295926396044953307692057089461595621206476041726540683735512513601019310382346481483651129429900490878251953171018684250921873522157467899751962737154031320731785657616922542953023207652995902267634765612740889259659453318342601362095155292194041940561439555759886664415006296544284759321717706124305708112282343223553816914601344524402961211345944584185306415034254894523633597726733723685914900076792115825123459880925365189274420552245358326136617306502327233333222211343785521612345469033244267478363644045235073335659255722202664859623037666479033959059812771144996659370583658911696899548764942888959953586595401491161229504580976583583394339408456846490593455273816487773938965670385747434559120712925920569494400174645673960178705671987167107634336008130731133270966958248697474890261673727452936191135089781839521770474710989853842686524738131156826166474277617762647842097428169097807824225361415777276493070235550913048025618331992479803773375545027125059614414163393028502583189508719431723988162058787470347618252509561774180356911351528561221631105307188783469152629760357348186336789855169799921272632380909348409505025490947828790959908046301507831434033467812926669899321039185137843881250653623082991385832366563836447170395507399024479855047223866642775842395171654881064254470419118576632559567323930355325931048292299082810060674974098537533649833483076579167545780177867917328131572247741219781099806268998320250221872800781766339091449945164922133107712990318101546235256472543733685250184821692266335509939860166708039964174504103939713461550087293683657833126404744043050061129465481126526763108821656891798512453561818267791164254701398563473715648721876640882319374810960421931262878331977639816469221082141348278318103670591014178532827697417484959765191655647273085309648845997299539251838875658868356559568418027555758801873956329115392195697249018820312977276873501751813237160555169418177467633635954358629558822763666427067673090049259898193228912704670519835115471968417135718085587454167362420355963815572590114047384009491856586215995636255483952288117214818522188636244641142151540694733627137356351090808533298333492753534179387080935722931503478501306632186978234410807609444949699335628508789367904171626814514168551317592473443608419995101725863687839602640861823763977656770243175202351705298666199702851722005529399309669374916602408312034940814741975119154890077327314991428323026454472467221001576783763226568744722601549861382783983116509500857765989776617968188355997938651034683386953683069560844229019459618049302048383643044614812800139995050472704785055450653074980002036155949436598712284447405106589668445109281890604115459975478303079647865792063176591632605537101487182390759362284845632672135927545741147680773459634774669043286379214134795585346069285110902255770903441039154740829005816892084711777837450747807737342163782140617808104047182010051228303003441679695657000225729960728049287286376594277393464556771441007648205113474912864552803297450486299786058190183333984732531221076951611267645712013205142075303471732884697154578536700493927864520579115367897540147474460630669282822182672604055861015315984420739831942549530353327456824969330504940109518810900753900434854898432325379158102250183758573959110717444809687840742537755215265442260932820044902742515136511449260886142651113633313109598866110845019800633978791573772738862712801104394255050151496056896676081877685992403815949039088983699994951872332754643838472579370530537129001031449103987737914509918198032863826058458514160995430580807007560030011757526609095792826238175800994027204369418955779553841905387011141003565848148395656934188667166155968492320252213909775475199804719951288533044333168779496663539390013104913943847305979265659079188184759916776096991627870451176867245573994630762570169288378351562433552198153866228217994395834637742133229052297755356558007776008208953408717921491747586524696735314893864848028828543126771569903646737699999613598261939297821863305875160418987113315454166008840962826298937121989020165892165732400796618380268582186752791199026523717225988621054639372935814473088827025773366359139170187741855386287976750386070117418257885591488240712967949150518934920944935217875960268640391731044662179447347198808432382317009203384151860389917506602452
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c8 : packedCheck codebook 256 z8 factors [] x8 y8 8191 = true := by decide +kernel
private theorem k8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8 y8 8191 → False := by
  apply packed_sound C codebook 256 z8 factors [] ?_ x8 y8 8191 c8
  intro X Y N hh
  simp at hh
private def x9 : List ℕ := [9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y9 : List ℕ := [11743,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z9 : ℕ := 23772595713856956986765209498931431672593754801689201459584460588327621926804113022688694835290578232714462909083683901582801433318587656379475892223599249891060641294492925643711004760279011583183450792565762056469233849135007147057118631948129610880895738508597760857386678173454956624404260778024860561316134431388465090301277735013599673551389592682479935583468211103989905944487310798537988208153155517637241230321534426242972988375600778713144087416010706604139408502533029450792908981114215880086077822073429550680071781148078202137597067355225066958250554163368156192313643011711533969080358750091489424007675021918061742023442116831211903462115981864679610155610041998410807664210530185360203109360905765223040193234643470656004688550614271902206044417357932181031776260035544415131117130110175273728170723881603480355481992207794052289765215762886154457021346026618236169453015083021329697254445099016182953101215599389625901709680306299536654247948981182537545294818244211208394615312559320085091967279996155966421882273051365675170473124512860926518174677136770245901528950062612529196050868288106339073555307193636365540593170807897240784521568119953689353613540370132394407710989423701073873646689631591380562631431513558430651359955849129149359927496873511135764406250998372799206648313396790980883404559029063067191242472352496614594915993703774062358567832425443256454927629755522465168006602069396838227830270346474165737584460801930913580236258302797049773956172949185681192181162358052088843382458905747562262323372411152576510241327141724264441371949098917213909612101087651052277622027797051069643988547671481916957366339982195005694128847822877909664361686695814897937593289348145453072978450244426820771180874416905669451442090711670120645012403700542685082148048182947978716724185549854895135562072763529629904767662927533675500107467553377455541902084803652805658196435172247916028767790929602463898741468774687351711944009943683906739372159365649455619185033548885652277017436251329850731982494519536201666408232462174205494443650468635382502582801572037486005716624234158880212406330356461448408277409154251865347286313430914886012752238490752772387896521662716657978169684720538980690591864102388269577013030436303591526260799600225931833949469282160885693592129273450936940314016454570253655614275106710913474640047212509449533216882571558394088125873260547046072353624524800843642216154012010196962551551096375298337907581870979248734066374909423138232275560920881810437489480199014918977926859647343898623624357026519400637421736580794252077045917697894007513602530551771069220783785053338635199605549490020580645986111774341507590457247699053208856413721085375913279712976395287342665166262256861969072049689989627190677695594476001299590964202010065689250263040749830209375429027213441838395131238415562776603058561128821200242277743702644805601095591500146824108545724651270264256715069995315112893939319264626514054077068820361991315476676057153966662712910385594737867624287137208870676469417870782703805401118690600565502334790451434151404856094492167480753854081616768348597584799563205682295648954690891638159301658921209470292332708889437900009972783726222666068657967928101319516404917526939630157733029751801179470810379659743767199443772110371936800728033061853601587951743112680172804401451865659698729678084411649630227250509228832869462011337538769590938774943212600132148211721447654981475629726932257758232041619934254842008743912568186222838934486363367924783756481318859344314710149084054772653417767309649134156170638445736446226331687387603889178636023612367087768401689817901539246085554340097231633166848996766570558022408723616469371047429078892101690533342309859075084524853568211655464022954817988593353950669969577980488026609287136227263256030246099668824585767154967462189002376192103983326347024313675074571102581268210403956343971116289096910005979827550625802120295949935200935530932987824850967315000741589000764686491550993239910526435826303828231650946686593516622873291285018904171621557206562678866769676093477110742250731403641087892899418159426599850337924240276151350697621315171014778381637472354437027589937501126637256258780234183115319858758109519147224031127772150437067693046633623481669243899566753065270457964691062740138636290355628636816871206064976978503543391200512289243215051952616903316976512125743967510195566911751260176086841815306865858619118603904033291232558226639604728858145840492030956946842390788460087628881667826398452949153368922676264089617577029423977347156629903549515100051218877148876593638996814728975512024283522345233091221203040462971099814179822850546682715391824052068860480440489460490089028004505985965966018349217476901771909186336681562279309883440293158444801777769377385942011347079038530893406912417644334709614191154268606854163900333647066062054806457659069391849330766288483538995335073181433494286954444205724674600789355407677923961814505832946641710722704094279500410718905118092847284089518184497374412529398270842236750525847617933735056362949059777928580845521433431480440999394216156270530409400028968400885072724693771379444389336091450414295952647530664890046314647145128528791674590904878534950699699370199271611087037282093489029874134674130320092824913856396896758526707100085643666058463364438680580836669144016783690226235718029477872380179517454072043793713496993727939129549312941895332812615449901141137858847578167664006491282304051027341029754936289912624405796620692571743726512040067429213106495320304221296271069425341587881414776492058575058255648316396120299656346753943544422310105043246740511176863038016382022426594236426883273746451395384936012566941355603376128411567488760133322193716807313158820636923914856297458777932430042342194464150669124215386408438000052305341143307223722085680746894752683876305251456014912872792307806787667137528906477107769664934906978746703387114065172461854474885392620109505932830084391393287534191035711744941202136238426455502071980508008923589060350663769705595259483122003268542814456306659789989883995655379323864780731981005454408794846664955488889633394704626127155716537292110865962341646076975566319401071524308420650291991972564800216315256492319946278431242884489684230417506108822191690055761078827251736900941356372892535938714924378323222399517659839074607556425558625035897748610053776197731709927860484044857973913962684739247887238556313920900129356160329843900598109491398504248914833226478537112578936182597663404518569202821791060291339897199473425498487388278554593468367580272329180873546684187776723463401546985159896810734117190215320583460349287370686984450456297521428221629165915779496942632712995494449596802102980479657400541235063092597552735005276889169549551784340642251765809130966369335587143409227199366373634769170850246658518342340642782061999938647419960935331936578386910127463784196956831256684698033435462795218806467518572377028105871543028349377652723655134369980157431671596386594506990985405267483143897905358657302010121199429023690912168680846448577475687422039024395545165240150656342849903692494117064242997863922451521155809716582010964816988250749482668344666724653654274241708079731578498832006023531313870029883164292992998333158821110165638732726647780645777934642495544583013183331403188154955917079221303443227503651746643743627279768173568235544122344678888732276026038668123528846501644277410072880182125255781805618667274191385085021566528630101638100375346014201045808655449183698199184415418607287228106463649916400089895224359366935614096975221199975857423954613319384144656542540867423998414483803663362201836762716967733445876682993913185069469320257160003436883772110923430343863293738000442496571792415590556922502060358147333987106922987134103891545498604833245779495629527203947023708719069936860602960231808905062538647942325722703173412365777513677974989059103231536114094702381782058879691567184431933043023504051430830509175323763277933625770939046003033333071949566407483222626817028696531961938800657833998547765360954375946664425043403865318310412895833692411488197841688166502043629865539758126578759740100879770971373394361891612100913338532884874482848776951389507679473608735247867519268560252617608753363530342760461013887083397271382127197690603679101034437354627328006563468075203260868382108644039649495678390125016314329197954849894687653332388567129055246015096540872862485935332420464413375050430501976880500197370514923870084590432613276452034722704713554455982240273889876962660848303172250711525762677991284540441273999621595937931771243582079885721363280602435790896973067228994056815465585133224462831344190033195139329670369702533967714352188125987597307688380286327857346325392936478636864204263889278775624525779190786867188850085465860464343601079564947555823076967931931934390211504415649581723487295672626373304476490326999192518798723082154339724562413871004901704533382503808319039666028228096686468072125496347584672878349743595599651445671821959152900048170736263978408276400808586332492836995961725596743229164632281996298470744538022804208173167683934906882669369213044761714373577298292074479867397062600808918824707027454415065059691050768731199322372299754048132113479211629931886745718933714362664983938940935767996612291458351824916837432250492065332471966094180511764645553405512445018964955408522300179171405402730972989715435980596385278557752398024707658695763838065254507538799203586939652979785437731134251795839470851935027431681139235391037386196779313910125893249963848672102068056756791695881356143981464313174875063468101229448675596147914946277205116606492681155859862917433970405501581805894998969902513767210431550433763679255333665556230102979671925939645684290678819456847361156633268174378976419307335743187639227437009221795628982608644421028883971333822772371606807642390591361374919635961052082095823828329811826202603009013536534738029166361577143873223857945047415712444132287592509827316556645128289310453830841685247881917902007755970488001274427263470303015881933878511614957804071538375370973537237036757821836205971168504423051186094754666625975193446577071106872526523092564563263582273041067047552901227738070922362079647862341878581598160302514892238638822512667106249683278573570625575846541015116692637172312996418217103990729366205488040944436895896860696675830024140451104829563206216121557422102379060731003760464023595319030882300240480659591396868544377961750905391122176032286674178889919261314367862650829397457323232290237362022290760782354021092524978452438152138185279381174338659901080257266599478332611359037817168569335555338460016412178735587594062091000278816365092272459872017903400175060747630632781903536045663892671941233238643699045373509445794408116234985052565668949657236108346955453733187537312019604235554038963846795000241966223259719280878259512407588911825860664014269052260477858219687220848987932929637649704379662186110312407558194955783156445419636299417384173900231310701708545543960167415073813487880235403193421087710322480108620055327295259919473325385441790095311359888217432801929229197983734216558067564904474203735388252296992400150384468433434669750254604363532832454279480192414110304054135013080029075920867165570042750102879520524314380899790892524396087985113614695601101611727515640497900521922798753764201566770453476432559228831406851752784093009909864859013134656218330727705590027932208332560473322069811450274330584152681077771656513182796323928552063605845588426773590235675408067469878212550297148604621162342084482371633246048837164878319659038345563213908724817501478314370561909415079505479283976837898822503626335983042754636114682573328775066921729603725875262899536680413445386393758163241266587071077091636155367272129967474483975349287005329111684151164776087867105007978867756762123514106176684404149388107733092576829563054821369355291323606335687470359501803930574886416148
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c9 : packedCheck codebook 256 z9 factors [] x9 y9 13183 = true := by decide +kernel
private theorem k9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9 y9 13183 → False := by
  apply packed_sound C codebook 256 z9 factors [] ?_ x9 y9 13183 c9
  intro X Y N hh
  simp at hh
private def x10 : List ℕ := [11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y10 : List ℕ := [9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z10 : ℕ := 1679118400161344958457074868653014722531582694287681465996584036117420442778990442142805662014558271413913075563439745065446542429189443548621007481389854742952315504891169778290959447104102081953100383557298834583788318410449639393516260092692285420488758555816102341961647608428414367464420241398545144246993132113385709360086464822962343129636177932244180587157965568170258026328688916284551160404683685876628557262951528663303239534389095393511417599132327186645891871993469035185950929486022257362130372848214529656075782480391608408909037966238022753817555892833799058338524260189934514701498610560811840068277370611073220106268249495031251784486422708604972021828932656951153796316638051944299644075524991812872527591432360031870164597759255999887140537424974336099730378107959487889394421176612855828325254243583679581722561424778561477254418488362822553820305367237269977903522708857868807467776267804744825880346629731082316737434713895117687227308960465389207000411594983578543338046404722898661989004677721496137827151922474839856121021694200154770757441072288865847110164906201663290776589851856140218585404080793374320169992362639743298508152453245106131338429795690938859110900491501425983501077594647609690849051605642331249993571937886051366210455513266199769415806326471317556194303493351386397762556511108161596795079376395818648761292062145327508042931671517187063390667564890444380729921356602769340646722352427150962345893503234280501957021395693988197135931854591900454188042123949060403393118981087076646547216120600379017751255701648566097599868942177565983613563626967071427861426312422069329701683388493702373795624714253834305653913111550113159810343473203103451414820590994504017019484839428888119002211640680946525849651822863151292906033277676674518752090554465026320360007318803398592288280451956313451030201788201285709209868070536842333890744330721715027345402477528362338556028496887424623722010455848114709901523928077766661024811649014000991545648076939572568468650111149812057256852029525439525091192868452121783140165718401551652219105751529913756115795532852891702381798711772987204968225289459630934884163496341767757230946051314435758883432148751954496856840051415701381494877940858323190644850799435014046021714550662577806432079653049848215701786336721067383814911794039337593950945292781088435464938599525152540731218489675711653278032351542698427931553166072572310970488325067471117068650536679242716393246745780603530635377711637324754619508923234953380959242499776492192565745417518093132674497447185653129753412623762232438579059106150079475363318400904537930568447080953393767211357833148839726162354266793242732083878328476033773868259638743956119853029504946050310424447476024184779645561665021247240967494706639266673699874877232222259793544411276974602138168216083529454942488686900428009240759238253970052028306972278270646537054741972481966969190832729993581103737920025901170677978439117766000326268809672529128923499781908074620034606718645864415522808814004747640325578048935934704181155859639412016609609991621172039753551430790934151366975659726972843859270380773931395225363434763001897025901365526307132977130308549484154433572016612199600291396419876225914441663981203131723897903134552205869456893362566704342985581040725042182224431691052424808601259800345189753783816108078414535998140381773626217278380607896225033918761303520469893732026394717238510640098358366243811231085563800359044456055638150673534074393249188215861827646479242578662416200231254231469908071647666452243707388686346355867791054120549429227468132051150498561334627131143919934663720049911644653465439380280866737243183458602260414205010865673211693839548201654737565533880749699441355392956722836041622462649405162066566271009332405661874141416274391569997550506540947517339424780610894871058322811774920870805440670100233071628329085682324773636394908208520229620961185533190740507045804092856908934135651452068408931698724814898191767629415342959952419641708884157643046627850802410416149774115739628199862309497671827871265619036912198499369145408085643314027990851394263787491304787853180016004866537069213552266503252755198626369187564609827506423594412555185051470618709506625102280434026995940281662585139539645397205825464512782916203683747989272024319548257853150811899092049275319563343915324725824677336780400723230717348183484059545797667131573615948641368122158678210228211503703844942065002291568742649118268268418018266642514724668037941429151464621497699732890001801011949814960902457966258624459476544008589268879694567093830492485973557612710867981281594882980276337609962501634663693145176716874115476213596400904003652660406890501917030554154069215062879449545297598349685978903054221630527181576720381929530341070045817247448444045938176311808977372572489267201446510040233674866899505770318471365782542852892453889644655761660570519474880068930411887703003180462565863115755869094935933309093017107806609200724975713343898917907726332266512552617806206791670877236262466499604744496050490159048597190790944736571123738027477342335970592431678360849768639873792948444103954554490005684051450143989553193893209068849930889016708728381419569796847694119878933559320447238779267846921135479530671500115659859998136608253449717209590824744651238841370438924611445701723075542739651468339097166942780678235458951159958003497465459617698254634632700004494895335069664171381053060924294690468923277432132810320019893066413724342330520323538732577327506998425103034576958997269596916039133448129943421384705239831518270795900748737723268464776375463552774986024771024114220873939476774158877652021347358463755064925260201512491208621652440333996605769398144592025270341460643766521998942754885776299171472689577042385986312498764918570720871973059946260040487132944000657479875816877759482563380931125622488808170660263813222744387131832160733582389371614519491070853636899459205323268720252790165247590137924805609410354862095574809734099705494598071891380362536170002589492604003349476494307213982733527771468402700194445328871813484007429015696373271956584951393617591306445927396081194666221353426729398720027865774298788573788569569375500654934768496939055743871498177658517615560615855752365444139567862889827508974306570174982021257163669941024585078793064950037350435389718875355266834005625129429542635630265957308871873458075975990690991997928502285435882026056610907097998209153515885957225780980706419101478546882927449448571003581191265318049686949314845992746412921577934772684535866159379472886493058422586932797009686943390373782420427041653630474737439460381579980849933869860608917560427802988373982230187418993529563346682151676607053370020119822822880694190688701722486935792877297906720952012450389670666523739252708826958443366173571693092493720012965046226899567393727543564077747312994974489695589410465100286551478401605242771480245453432769992010326465746499484287120529363129707152147911208995719455702842707135599435366320919311111320186720447268312403685566404787252851696283905149621137460127812724333985426757545064279364067162036359730915822429144647363272669492725389572025287677967696741477317466990138235454336487194919658706094211522063484594033552731457917633286080632347990788062245816759285732402462896871764412851257226455216736095569603592208667044994189509128822047768067228043851227889946015567158467224210721333202939559108378323319819616730471490622600056235507610028826363921100077141088509762253285040055208524649807759860158113264131743039310380651206332784655853521615089828388147572011944375292040182174664093340460476404159137109393102518814946835360750459363517395655312486795531752186580765424418659384924052097644543997040280500953027021104503743489654212747089652861051623974429731563316149193744909077887547353308906616124994360522908165248570373652104288759268045747243182623383357842435244003783014375437995116389160898770015383912628000127980018395801650782866133506279104451900514462763269202258213326236086344361671657446474024464006971832928483833327086787191655201848538479808371905771170444604851182941190039308713850312586779626379497239894662526429177716851019575042332060612242641298167104892767510521136511440126926026786181941972233431001314170740468842234086702868421091647507557462642889503258434778815227118227047225253803050120283531743533704374191596745669554646635204018164339475715729011290766095221722997739159774104386711490684513701001062778476678328579862196342089526783617634929942473997286988205268567555494495178499469247526526912778630787057532126485381491916071677337869813193245189663860617113721424261637994790643514114581516996775844521313044510034404083838056069809359150777735103589180148463606363717820904145725346074347642951961081270494826294497511217656368906716593822302427427039709008242215304865976548833491942891262960425261305093717150573777579947530808027406940829115170728716364439046368503527052698895223206041383689608683000711298723079799464892253758694265602483720575213679041212948083497957184133948459325405058756572829520340350613459664253984964416877283084944849735378477372662627645942983122413198348997915825582082163190612289744018813736109917190098297330260064652344590005396632171319948575478070323957643458486029588027592186244207382130197915529516104285701888333394998340611352707437477446451102602209087345395519263200100940861640538691008270064943571754570649196155094926884133053281806227854700581491621320296619988645426119415635307774496360586531435043802355086046024807735719687891624712295653411150057451160820665165143080780684874114136644400444685505658867714678501321314366284324030258879915711900482228638939911234377127355610953536390175248906126491767387316181324876045940000818463530112847940036756296788237638767556286293417850414740167891253144060266221507866925105344754573161235589604297739484896924688115368543123841384761421077137755212409201845530955358846029670225532881139324186546886584658876824035073060466058267709758401391882723779736966397903262006318659993034066457033789439816774360512109442100305017036946677657630989790237241281138413033957705334198617581144764391576220537784353549592631967459390399936062799983158084043206441923831454980557189499762425549304568516022023679673583679254070289065607795347595612922171949586974310291979487385452034422991179626799564563821392723972560790423568846795064724007318704266024273043645866031502217237056514453475952024253659682878268974341403130158060813195018811540915092080568108929499169899896351219989777083771780655742849937847490579683820803001246408837864622461786283160172875608803767530398584385656074697608796193989803737522669716138746552174994761631605716992030776102944339745828227662660892557063645580217839472080148557633638182629361008914592270550894633540211711386870363286204970302631941597329914597078978230455834570339861142003429480399195387433619004171701763991145119832588603869896739956578758526815511695218839083019000921857547129717792079323534478488747146339389669785405767341012197712019104159720465522500368370447329335480823925521123213323681637381112600840922311101284959559840860678729199840752285508710200364435121396440651774607115729431374207234353230480293805444143135364497772665658154029577862545040548245987077112706858112201584807698630768778098751689253895886092867098315059979052320910168356527533278272139690540517006524793016242232347697763692724640834588341386362207847693923288254345125439895368310545177896376499407308522676644938487082269746556256691931940990065862633226339040110382510639902272908883368276374867745385900932165356811177577832146119164777374307023359838437326733814934837244736266251393405268981388486980090714233040317329123344699614509306678544729492025002986077303363085258283486430191853291314172389360648962842065909786971743198403831792829748351967237907349439654817694310425916943873350958905203227157453735577608993092284076641449538144830534867466265289806765217086109120196234435884003744045382722702367947170172651578512812594502345125427388369565043931602924976550915627652511444767575751290505385606549728856267693511149185893861483437050455724495014754623037227919280346296757007851378381701979837143061669058417864025520146808764080093177239174012771194362785672358217382202438187991561782429314918186510515382977504700138191544527829602806301516221937859058926718366563034558181430279033191637896488815664837131755807900782915620501867388337711568355986323208475506467963570220931683934424665350650787099278592995749317433895761285251990358206086012012186633677354990858834104169673652051917924053416025166331426968889853465682952699572754688433227243706498763919510403062765980775778244458123940691389205033739966250814509588385748124080686515325336124237915301001553555496667511090518140544540095606080269058739393975858670043211711891555868634894463968733626320783076729401789475735064868706199244013228509898604053002272117433410797741837098320851300365982376767046640494583781128284546854881383132195723279599364628607048653918172419434441735371849752261801114611103931925447343132458446681287328782020221826212082552156350249898916816138517796333607998270033767711540674374521449106997886821471360474297756297887237781089688291958483832497584072602458627343599014052141962085692416981279198286833898361132929030557263942278981802475515732359802725825350841396077559702483520274688066798003844885805462498773114006800519188361538802300075842436474047919812524462828126592119344467367023164031718791394211620327411460142712576068418672040849624521487192824556136188790459984123062104970545643385315338685271054162275469973758954839217462844132483065751987662790587519797614728490250166301926433084508680199452814473230197533354078082192523792944532652621006709102050543567335980191255687034943624121695953691660020463286447228181684040317986066424806469957578552180329710652121645703483773667471896808667201805557707831960872043187641499670499013824768308167443982837915412639615421050926810718521134125064972696417353324965295462232005777847617984943448331021929323584690485111590106179615229407525767437884683968688078569419518108082970524706000698699146258877692799565773658563730171827481109867585542522927257027564907590981330155587275785686456783061593286104219319362759804395154043697048726627804867165280356577000264568012737215224880270088652456160921571951137453502977186740341351081617814980659627687524126429416917374834865719967271147557618069033488265897112889541450005210204277382517111619103867210401225345649298650577033932494071104035423011855873666878248406286598500558810746907228353237460305888455688271488219546868405327227040984083872277031088549028784490819128159374393990763576569206036521578732616824449668348563666571181639001266706930606512479632589801788114566907509461529014929764780906079609731219620074122522396951708892934931124614513990482095702506044685864255375756977251753998421452723460826982209872089305014623295826731279667859980575403977828950970627056456453137564631344013498503443966468823591146764787876655003834340150848241412468926441140283586140875747212767488018146676451164241752423467566607082990450903642418631006338500316498342758167405070427783080202674912642846272855850170174565342545007341372793328624935023479591536043482296549248071456926500555641212296384458106483202825411037186574246688515561955052064595845974506440311140421810264881254634751438249361796530446034142364021897441033913711063488436116343095498097217394586229491803789700496197968314469029456460708159630408421261247914747148976214043582472646453346418775555951310486516848423509246914262598316785572313279515088964078186843525412310881732668330927214447245309542350719858836131975040161364
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c10 : packedCheck codebook 256 z10 factors [] x10 y10 13183 = true := by decide +kernel
private theorem k10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10 y10 13183 → False := by
  apply packed_sound C codebook 256 z10 factors [] ?_ x10 y10 13183 c10
  intro X Y N hh
  simp at hh
private def x11 : List ℕ := [8191,367,127,103,43,37,23,19,13,11,7,5]
private def y11 : List ℕ := [8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z11 : ℕ := 30507464292660186300959665152671696596912284045221004848287423986365921070009199201747984208548402997432892933254324455482427956809155464492070782610313091022443355608932898213946391304982129775953355929596791890121420931377363399758663733339889245389153738781346567248453311697155852322737253199146427587501410124092962439793138484352195224357928931171735768341177515109714996810047751909829369189882819436850396042989608365140506516128265719595316019725312546627694442538552319657332070711442929596500045456687570861689963861281837675147017186978985289474758389179207103644912059147442491144143929300399250003420477292621990216607267142096773246445898854381033535778093463379783922375018527146353969057814281501205455814804480201689802206893421058874722399979548794161376266632499334085144393098519912049137112820372867413662131642676786255814047596272666331302624727327659965729390762593993607731293492865476018259278375691352685430308945110588856887080487909132071504738051936750622200588142018593689401574495204245611934264105442439184995085790309861806677354823941235369413673679997055907672735353680322015237710584226592716391758971849395672027893071643757276876688415832075611451773351958968212149931076436822290324666676344858745527528323633473222589574889642960742227143492260748093821036752306116678212471483314261109188538983485678696454409345505339511043101266172280232954759403286319474542611043612366167999170383623664157501505502193863284386351361273035061234634950618920380987271654068253653651025758766405136235177527198738528672988145913541902722478259015593749808554066496189299673327167035918884176817424454555485731702179980882056146572064450848338917954243307836520165040869976430700308059390871905117477603631366866074336711351284074049540000737247646568462204154994924878126501859048055910036887749751500103284692160760746163120203899646327851662969296532774056869153386647143008329002641044089160171082187315669416979047887494656888657204970668200300232343124375691299898338225143636847367108741606773535696671501051776799276176597272259629872499280709073216082428790439297784009638536377087761019112550954984956082617363808122378857877061371254595556164532400117633577504141244693326810449802916414879281316261637257177491847668495530406739813435446431588166769385513350344432818924589749234488879474056794325891386138404582007292445536536152627615552838375160376537925167134870138170672868300019627231648622912998443068188491878616984232914112460568834773004532748764853672993947985181122668061656304308889585513855456143231202856671052969697618471576462283197555498082456230320265948118559590109594646006547179653252152545348848922927023576781575183782396352161093575275472180948764742570338099128819211932090971767583965691642025508517685457798148751585427024341386607128650560985138539722965304287384471609374701035154887268894827527982744014474986980123003241020810478441591200582365696129852388151210520120096661180377168429836586190283600417654230152248153080096843818466869044421527172726801491765793380017374168875404373894852679322320914065914099383099344139955920768393809102995338833665720972934705243291031671519287375431297931071095900837993571380610859481471089583240094310044506118473042136359360122228632495855608857606018895902722307305599065497657621673278565405228537364534728949988920488586135996077419783522146416630384210585703380055329602699752002341897341142257939113169317328239799828211172528442136733870166789025941560215134773853579761347835176633044221178338923872519409612508045040359336330433591223974603881588295304834468110755433082612741146097998585977827207496527529892156342211499475863556337027444838042363456852846108646356019301270421171111301938645417558048608090082549392224776525429817080539415715043873027323634542648870682885946651409987800887039123823391155580643685005137617072444583650791394740004089454806263238762545799675464994317345233931285570498789497859468673863975208516603961916223594522655230491433036613780059204514845238346657634987276835696734830188929188240709459918464352444184635841234286223709429485692717757718280877986513853979904919137499188749402912594450827788862397353780615920281986360483489232532899191041144108356122032517359497827784328180611129806550021578436627371450170552612043203122184359595136648172675178750793593258121232536478966482040206482742046501563117710583991308679793000029818706820588677771164530017032463189453043270402137418635247192656059417020652557593946309333507844457486589190795498141751580074909384888364891722815202458444875175845038089931998417022496221811713042981440206325252838054141570589505468186803436608511313950108268650470179697697379183947652550878831213379281165919565283250016621499813593458300790033382727840876502849318782683428685252878461115633521906673737474593702490073542241490453447633594945893834845872087675740416471763604278359041854882485121518256072156883143416999318608603624430235581252358994321421504244943115923269917969879932768014017308143906926876021754250785704393912658763497696033191832802210178100986482441323733782317280661123178220355429600072850662423885790280639582230897477794945195997973490111875909724865246949825037943451438556454827343783980429407124149263289732201695969924638759019003990145506333206957926012457095380884174707617598521545942594725116908807170238581689360961222508628570406553580277914084673165608539122288385615109074747828484257403978195838724110092069253984787836923802229586513825061123162232635474517379808433565655295204069729066547571037128229849313311388060651042553410278933122193747349500237772071715652637991248828343905007425757294199889779188257185460584880068073112690572767221308225523563546164024620385610346645222681513054337679160690057481010490630117215221017512920834587984961545216094302542597440356917351708095297589818438951325907092499606841315327422292489174370775873727881296266296742136560687130909729701526344040036323630175787549928719749197235027603831646314730350498391890557483266359261710726941871477321748692246207370332792860396328355840685477608610595311992545846507564195969008102645392238698624041386855015860655067248973160634606655394977006638300016490475991332964459724494789768851320114605291346296555451776019936002663552030038305250718963042088606948344167600174107417407489983185681123847287367070184543561261502961693902112305044464451164644783342315978625641072732140127184063439642814435019133800419704207738464749710226900460903246189382517119987650276413279423863168136568430779130055437427630493474418501900838343665452522616811153346550994201304220302328080336140170294522918266309727491948669955301348623719288602541004296025925303605942308063346694988250252902182186785343165467056290051883333117887281146408364994003761727651972441784136516228301109001166014871037569299220186522541633396645045438362847990109719490246937320271425168459096411390746175190935468099025321158968425166381455688294042087691037784837217096989252128934619105531630305711146121788548856464583222541929956105897826266328318454014859341749784425618883561880738861540407274756429805370411306933426957930606627877196573873640543730876584810348428471299889096660317746966637554205738566137809408272922284054775386965993292138336981417113458150994636556282843159974749096348244015243879517823484647834594940196777221485425096021140254184225446624258411103563128768352460493347666145261279153150502568346299266858412297138235814805112385320955128370009728216099968482706478981198337695243516036184730074200893602594414336832728892944225971369010676350790603067832771063209479737544810402554478905447639624219814743639603232510126077694822440157404694042872483491472576256243039159635852655982567097099209790983848133846008518099912925734067145929688480212273554351640280101272236487238046279005819606059155465157294864970181152013957910776631665533615810959765616567844111477716725097726126707960195726601073084323179852987443097009821423324892224719147696972401823112154965321245156775495132199627468081411366553103861334204450233689638981769741824742268216823612872051709729524627120009754823398267713522275220180785150878010758950484417348888091269994824899989234923043049063918468160990512613631009808373746555104819749351520635029315118652742230616330675029652630637092728967440224600075934192259946321384735090787538966264959452069730938671171389892731843198878715312895913225046103830157148172226875162608306452966985197720183859517805704878892737643159061987058805420278977301953277811125023727831068484465847426309192033712319672087051624986126980951113018111585138802852585866903440222029118991510361576236894823495261839392524855690698610895942456756875520987755785655816900156512687838543190739179623826921622782460225673278684198069161327127682918250314684193162695053575453350272633478654735403606755630691019509792604118004461578126039067521367955969804937348322298316823290008500960846234465201406834312326728449142353004508315773028594022878678283168569780416598164308045676133114496660053615603254897921906616521129657312346274143402358251411406472352154195602180258286649101621701387601641385261022044642249229517093506545124263759468527994416159515232764387987730849003706270504907315890075743720695076410579749491375218328486023710489821797583360536793322033270550653570970296797047100018157860843743312819759615948536704827374109762121471249352138618603125557650959028820691128289483279019229884747824804478768679793102606741365257435201723322837671821956084925693896727504496413197721496087875988790577729243165456389202439661118064072260912619842295176829228231157785017391222286879040186390603184641980739149757588689097352290380004091515741102073761609507603907686970091403909732968655532538055962659057234034374444056494603976844117432599362966112408997873333373383115963296960318880574096695671065617254258546731130059466462869823421872595326279321916556658700937837263595553087733004199309630698906570147668040531293795305520917367593038798426858825430592893059488769868503687340742500713366954984651197262724163573577019281794289594752435140930220385754425218277025048464507914205086498468614201257825636243475996081000787457973562992500555586247498811684438054969529400547717554776113919389075431396867418278733012951551164730846764278106269147044586989514006290474517280987825414866313981821502960308869429998148824386958233352070536545874671374660930440375433636234459503835335500882989907284822193808911026821408450368403906018205722242570290046233186919948525639084922549416842616954653808577936472138870438866799375733586107977814377162965439609396688189464265632514404225764026190394176329483195784237318054361871996423309972167675103793889561762698460477482829352735718840926276562731873118572235537649724634830282903113545704369235496026206771116591406779040162242327246789892422944898326325307058740135037548897602717150258767761482261130351665837018212849020087078799695491516587190509247749726395107290791999181141318985746953827786097346926185616175952722731216530367427779216135112232875251760253792821123484942692860329600488175525635464450120412808333540533127216895977494751222678426744573055205104645913255746942704983887679713375519752194954531192066967663305937772703766479877311801393198822422267138746082763300452549493079625087920547155369209091495611370110099484932205526541804854347045516494675749228993961931674395760638555491807386265716242323550225183879315825792894603103300267486785184128598487003258018023184369952823496719987045426949763979921370633019053279400690156910909512359067425725843290369269451987829497485159768615248983729821661710751322545435412348149755491304024422749192453304342550591385182323111833182912132036304387336920378511848607658793733597846523554459556608949996735159684717830236108179028916319343775745049167164516989431608020230417922048934657099485601418462305250991041155917751723263090732221903273196233506910323802377004408662177917237387409741068936625000006904802489397912031173039223169112175285474204183315002815974978479306906815373897198794473775024278691907978909091217503864012577799763827176267654361716640229152265441817818188608804992958644972777746391306282749659412303902134483350563158655233771379361109077755721313700365902698922471462130897216622276093574020478751339486434383683393793697627094582684194823668025409469566138365607192943619102606932981021348618701461747440951634960855319362699531117382423311830245656922511146047690791984887802052362095072627613671927433399506576787215886636844820760213196406529477841001482846257613815598687047995783259274157856936259655475336367363410456171375139642661561110825213371746512721309862111715257933160347504200440949033326390024364540742774449689786733233909508024035008601496485847485713428123438163372851992609834864677940984070394959976335157478629209470686453305201506755430956180726518283130750835893951087785656017499114345832239761574042690464360556041918376140235111344665246895710080785187196683590450167011682769185166685173877559585356033700780573876195662998128820614062181299561523496390031065890773070025228607680221378597954293317792260399249108274292742170608770566955048360504464492387707613053388621775094910258192313449361014139197562440964174679104777829750103948457473415030350804484982363457150949121354118629555943667178944203934412334663834578240996127834617103307606256266674040561396507629804956440382612712458435307840012033904942106367262373746402382136545435196509522180809614489209788760749217375462447672034851557120677395628823745991524911302272735519910531359918737636824394151396410690435308192477965404788581208197951461394678668476130398788360264578009709375865359810727870385310483195533984336831192362230484323962090651231505998849177261508520615124218572888859048335286183536548763763514298517817716828027779422503467678107236086654925930228212348178298204429326845547662823828927086639965151539189765720406798354676758658470168534767508595028736857113280225846313668996539911732055798338545296995075675523780911968641309305612315588647383986758984868635134914973482059541101610452
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c11 : packedCheck codebook 256 z11 factors [(x9,y9,13183),(x10,y10,13183)] x11 y11 9397 = true := by decide +kernel
private theorem k11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 y11 9397 → False := by
  apply packed_sound C codebook 256 z11 factors [(x9,y9,13183),(x10,y10,13183)] ?_ x11 y11 9397 c11
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k9 C
  · exact k10 C
private def x12 : List ℕ := [367,127,103,43,37,23,19,13,11,7,5]
private def y12 : List ℕ := [6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z12 : ℕ := 576388703755738398813448295606304163159357732433341648760776219505370694989006645600125147273248613509916456233934612765537915007759253308233211248170734372991378666035743505613344640592670506634766902704129816631193619133008236831494778529700748931841357058492608286137797988804258546466760812754267495757351127565886471294230080826176342886061433569860056791332165925189237702959472950158342999252249036188113376483105574877401950854110147901353284302601514244586156973518289799804236072290055260710539934260536640614681620005476518564582781118632332608880880106603364791729422088234772177250523614365003693935509222888578410844233239396842022528812924562751796137184710986547036219993676572595405518108072040344553978382543058761723113454302235519517581216342159061094468597202380744305422974238034660184639850585681812955788260165415828310761990148341261757591102368262374631946965643371002642330570571682469590049061879343015293959701253226850088105359108328791962962677281884856520594610967489091470354036172483607324000613491121403840898652884396481655833983271492294494705832887782734484777799085468203486337878330556515331853600782138232409661616404864555550838172681436361395034575911616631865939963038830969790995661692143309784361745198148327824302818402369643347182739609417062359875634818137127565486474346361271579102333248064364325095627734968617822780475222445539417026513695200209082830718577596533852318534228671363894804919272632559711376500311386070487163904301846003636234600361189333267474975312424608663564142872548958572955689770115996750347610472444740506141658922469880399034562163682896905559296257105203985613483389357749231320890360597474582434339182330568414244076865494212168155057301252853866460997122430239124510177645688444407222140375115115529569905251310071498387424618355095617176948206405777090817962441877123573179224143784826383528546149366233092430691049509646462070229905145264855421315044971281685340386667449839958645538992367418998617217986115239519372976339607197359072076920706255533246354085545296630039764976493370215824470326654743371331930051433878014614734695990691534802704603868133879280354991266974542377756696155029814157494821494481053355588299452465121047419946425194912060669950679497154956634935072749440660062764460150542060728903273708196904319906135963391797370626407252491164056566664079662968130535318171246632180245123021124693577971752385494490239758748682261507323877363523304685825695816011960299252719028987652124491006910439316622936650025672632775342898083483006699785538775652095536275970986783652534230047383026058370914802830872951829673206457444198053427561903902406450627084242300193662956467710973871924600527816294709099868608589628396248140080965857621882424735548969635131600621686549779817611079919811718750726462717014020132246542520275919491468969912306949110964235623127971723009257637099463233261760601317070639949986736413279720589706115823443750454236657522813327516775565965239116211666396852666868554887357501505138184966766531425386110329568015975364665910036989601271178727693169100609292423374964327475868463901461223640799596188056079196366684821175030489923456926698282277700959806407688055543875081506491766485056040527096204003971043332653478212097747192996806382939363031748052387684045437554793139745805862373666037964055840818523752283303110854491349604588951164898801178121375677946257654927979717169289739556083622189143885827734623673113061245556871926180799402683051436063728350637034570210767113659961588326284581998667784197560388689941002283353188728076081097571655102546291658060771172213170397435909844284528348171788960169446515453101330720002222612127846801260917004662177721040498418207678208768042101776316947205482516089250881434613803890207426013002376091282611232500749567938669895874248127190847671402468131339245658173272425806462211612153793255072762115846687628901126872179324109454157532582653705551090392657043708963228490981851107743687460602406928418648193118765964520055036361573004605176821452526147610869913842123851776732569713037140863900223993215091008511703652906942323555378932849127161519722245108894844837453113582606691741935687229819685424289965818067607758186983461407820477201242178109397125779707124505076215738952537634672910020638277331302082713329756233403559859964416123150609345434553936131090490076796450953159009677573000473233852770088410841229449966459807893801014551866268295993633155995307664294734210478246705773431931976640761351970556485045619707490967101799870139117873074863755932179406720870889270492495642917286074592493592930314333065464389725207011205023763500748831684673195904076064839698533012196236205114071062763840086132733193422217352393804452483942698788434832199597211020051511549493810120466772533672452793079521944098120691031541564782157634531436477747369462650978835675059539113905574866103838907725216341643772922799044526684922164229164283216054912607075134152399190181870880229679585501623036593424776509675495284064629776085853481895099089232034545438368686372765297213010853525148187769753755040505540407922425065166635770353303500355404026046931332847696330074109055310170851472748341405791174636215972417682875848176656694156076435550396768469350669914819105353924518423088962230229906654703300737462859754489458957767830660305512360870988367189923378242991717145910538648317550361193551842679019133658563227389531216105367633374761808015870675765732274444681344286226874467300022954507415720423586876762601831034131184274382733985162147463284942382658763246063531957046443833456253049406683054012654017011931213556071284830760007640437902847314121582647789149819675917471319088116573827845119068447540300038636234427443493998270506755477276809349916579639915200937486383258973073740389152511954113860230757385177348278996956687057177073313876910421999988097594797616318173416502256136765562382387742833950144751782893604860277180493474148257111145634525298950221920789255699022525695685635241239215625584584298703749478196702324811636243147125012321417278062341022389859091865259021547130961785232959609051116392378799755331662222440610052064051288479819734605944559637128415225078445073622330962241255599753122293616633766101715393692382791722583130801075083815911042047886765961640900603734853092371735783227341035731080593305933166403160572247640619240595139479516353804997292480143929119330294620919896206205527120388160206941438888671674902024693720936411711528126602068421563844718514178853067073668038403419106830278024034783082106263128266790291146734223316722077185443011712168187933768099643556266596542828632149863493984066249731252244147131132282506259973410209750382882379369752626550731158187423545094207153421472378519007405876560654838997060132043839298979783565398318634975050416569779727970162338894740311505894301201814283155239459095205982535191530584703296195774047264937938611301110952442617016084257355830003414496123158334108556583710167817457609239850673410724127078210172089531009727882258506274911038493669089950745188999568322959766101079494945748318761100633321835545573699889412286174358842412226942825551004497292283296986108746754114198489354970085469767718429966269890764633789587572541904977062385776077282864867749853003898349468742643416299605202424257997219127252236720792448911442794316622525604994198510147848053714109495064415604462963353326896865232540649870969837685414636588624099214222063185917065246433739277992051793069606383884110146815841390999797131206062238462526355030386336508994082902387749697244981732479258846823633340317171391408618957146278003906815783101280262208619667432398265707857322269887361734090361194388821897394818963468369239630376554586605817324088777570157390145636873662234679596037949285502627437717965561872395617397994158559340424670433864666220490302521935359223751717573130604470148498179457828034159907434746512588679626886978685739401671894095705000521042700439038906315985120858338510853779186166916150570324876044552955140618083826306243457168198055425748669380966020674549058827986058804875015750414891291307934220294088066719355527379024912654968493763752482461382475428507426540554781548043000451272418629422438482488782741099776408101864085395059394704307602244405428125431003127592979598155843860065856791400926465159246166351830179441062463100790688984437787572949291528530664469571184255331714235502257371631880989140900930899207611216963363337616924694041146585410015688408569408096271331287057987553329589338224437893592082781983171511576558430794376180577475931555885594828956087916161648290358843818913341074215570175589945213367041661713085952484127768978600476896412846823439313266370737762641454839418654036456375757728722542613936384973354548573524912615443451874796559433174406261635927280592172346011168399174929902940706370131191874311148006840054128399358716718014950260412359191572611618584598690218381944291009109916119481005515603890017860872189535180627301553294672623661849403125116920257455108561201806866330437302208802274523861042781418479356224657341349599793925136963562534890422828599815854594848445661652946836172636667886021878133919723196608517297172136358027824268157233468725863776949408147269101632347590907206053062236947391196772051429110783626583207107617132006219567296205688790086870562897491256976952536208478664650765018499688159151365547130631081459307140702510563451185051327796618067999106878055832618712823320263911739988255614630637899266890013081282656850399121926816109992074878036049727453540249512571969984888226098974346699710391163256393747808239827336094252186319846155936450335636323599286794900763997610931075893865786412489329644846627798480200620016109147795515383113695870442443050789117480830243892123529532154916947454090714705484644158005015879412936399980491197167513728917230075905692726981621198019583265733056439613703370139104486418458256157627071709793929370870355305727879654879647897963925791694096869353941318891156149766417574132357492783102516028674884093999537718787771048323486270591249468945085869847430945710108928771229550451986334010568235202486665382716039842163455966509081905668299410906905339423048527400874983601108142498963284521463059672969692066519865743778145445311015639318968874309469227886844954573738266113154152825315750033862675098836940471526640138457543212569873727736995049829502048378539939989404780309447602687851984942207419564046141496449282118197416921797309597622224533702666986627842955763271366643841607557007978025626310625372289095938551900291014716074865130953054289732514960158691523775677440427961749215815649542558726563835620649637658432552950638043512638721449833732028277985466884631944922156963402159086003081319502148785500244309426137242778482334090889160649514881136846468487348073397280742917756731501198363777796113974766464301527650267392874616120506562277192217774765315004866899651780361077166173689722428382360259914588568179246303479587548724222667289817993959752013723151757558330097620633120803315034249266898915075885455739423072888500405498062394714207557889769417665014408592510860521533012419220510431002333178003718471361596658787807281451054785337237823746776902524333961260145902886953844098953906358528178427980152290355283518121528975115948043667025930843427422605428919668180896368526812888333862424540351101945780756646377638894285333638749792522652478318025397897970333166484802351709135126616263003577965533030689905344379816153724111297432437047837462862165211246684898730292000438700158897923542968653099944434127836093170990093629460356290576853843014873442140458442828980509548244431980951327635928492532953633515340618626487268349268401465655652538726992752613242628596026459416682296173864708180372280075667943347608661701150311239041295648672815411839556556918519510848704250604864233541321105691389604970468378076786274217103246066643097787647963830416339016491869730489221095741945228017888117531027489125908591910838081179743990778641543020786763405222353807006956224682779258662910361430366966061847357166323335718499409701359421018012146292578441358784697789725722110950444733873273158620259774542787323013419768205518027392924127799042735455484492850597697425629900032257991312814082165285588058757601840494754159993841385750292103985657345957532948604930785429275211097490824553612174540432959409882954265936638018852234883413041086306404756076782716934831496789851517420961288643371241897825973943299409506085645358332981168446066874359416811472374657063117629266013833302952861013732790096825431230954818883959127318046693284086667278320253976277344618959708615173396489175175080587556251814267564027366390733997128133536441657256460944284241823291530616965529614909071411045004028944333527499342487726038631472039073611010001862331418328289358895898300556160692444095915940956310953495476261541581366134702810860542106852343433213834665739137111678954232821516845392651417473859934297306441782500503976980679676516028916467621154473485912291192423662780436948
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c12 : packedCheck codebook 256 z12 factors [(x8,y8,8191),(x11,y11,9397)] x12 y12 7103 = true := by decide +kernel
private theorem k12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12 y12 7103 → False := by
  apply packed_sound C codebook 256 z12 factors [(x8,y8,8191),(x11,y11,9397)] ?_ x12 y12 7103 c12
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k8 C
  · exact k11 C
private def x13 : List ℕ := [367,127,103,43,37,23,19,13,11,7,5]
private def y13 : List ℕ := [4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z13 : ℕ := 4307206450047805317625508495832325026421279245400187925840439746805277537116655210674325671089389129545652569178858700318045105802722801117207757158426683796427097014511575228541500735630968784153425535291162162533061025084300095529814718294333257234719914044095271587642160841925533554633365970012321225109267937883003753220797367928617008409468336547827617010351942225131576832636555052059337371984546970436715370930178306689893489937089405713256906452183683881473801016762207932136893846467017716312706948102791599723946080135292474930545285859718896131825305604032178549482878500091160122776674844502543181806906667445879371774551926269053250638294017974868817904613546444324846299109291211239627852053615587812170525828822927977743506041569141251492963737153817029692627316576073360528375911493205746903335344823227500536236374204432838600261578574535131185551573308583083881777938532719192803870317825377180001489276115544595031721436892138451346019728140122140478574966921332612918667418736308423143843508832770204453945272321288092290286278805154124781929121701996532516351609594963641479114839416349862723063658405314396928524657403929273515581928015893931892618911418158752065942260444020850357697329152950524955243419956515280326167648064366111214278638027930579292126800851274801690798954577241808439117946745618000115737122987983909295421886967218526244485467700287956270056173295075585868648315259893728127158759933861330077911062248219496282863863407418820184427034919438405174124291912765547173134043714796723108348967647905630456079062262051404589393801639286432333073392042952540618752614733034273690545662637497745978286924581177062815386438508630999890203647335232703931740242945449663979342251049196096793161514656532722593113003075895060791464808413466676141788214143285507608642648022602316389549626328017684776693214898743465429696765428613834505731096736800029324746330170950891962444942349372338431116582424610745984482551322042718366525203489853796442767250000763106441010165960904045445477342227580546342416723037879340641484664345314684438327637831116600681234444860162437290175017037891730975236166478210233179663582430758348768332077384012169522568154287030785647964507323276737971883358365901616949999783307356627740168736100707080376796794550375104306650309419543657063723196508265532280908083749397805946991659705450321529803736045246648121055464114415395501964606347831536639958079663569287814323792008719444204714410869266809878479027724905097828781671303348266931594633447131409672364426017814206532754544126275049652567933718208209616964638793012854785186843669901964702135947053104842407439663167195437179948248817025306740609952829091408564183860641599895486058120553738934235610579546483414900571175526801121287931927457957302443760304311244407711590579075522794627919539877958013278317713708680178079886901844977819123619133860773448926701703970629652635362196246683636366717715197530187039426578335251400525902485802436583343951010501767841353407003664371726476268677031093030659843341058111067194067093565111066716654498074667151794717496231433116382716682572025544279740534303978554098375876508772296820019682958172572522173480047551007915111476661380658768127022799450251930754077655095256665287449377426570526622407613889631145521822317991073018314299209784188526254409660364989920787913090433128282032839832519713229765162173342034118553156778392737898285827604656777148218728453059451667787349272731535590721590916605850760321991506089238074989973824414645695682616640036052419631113795762034665626683884124759713673619048608174566775628163641844037519963698933915450469194137268047032159483578385375938290494471623815251469632736787899669494073246461740813700085124296298458081426501531966879311093244594310473801601761288684111114793882818103304953896081156009136121981591536285598285078494180284249259792950988771473587275033379708036897038488203923290011316656268999004419161722362885871727097064104369533165406155338103789711143038978253564910627874571135243011269171489898503122196804953336655320470699771712112598008194350827292171989703654428401889755519566506284260046013796401505818656564310885109674013891299861026702627604577211086221890952608129350979477247566658628616169851401147708879035445178585541948133961896129029987202961230354617997186508908289254459151507959759292741732056477948917885095652064589172913119862761517758911320196997797063425371164625175243389398106751308765088588335358371049026621162599025146942502502354897986770588455690800862745971928533596165624073431283741279765909673008254562593117511101207970860245627529117351583049590311990564884686596420808672470688667860305044491994729695888902947828447701659854983957678782825476622700695167921830638500147651712436279662201720940472642606929026723790756391217401811924978170293573506308911242805416802777808252168287302505685944407827062931895321419288577573421494596711455607461683280973302174659183648678970672969556065787340491014025816703205721347939517937658208811178636186228009684270911674696896274800619835474715982045715520751258923721576461648063551028492148696859940857615562559812309117399671910228470514365790918137249068781848744271882483650221347558738504603206197363498838294215467557593532660413506418735466723398735184163454195900216007942760612981234470779009655823917715795644925545101878287993322908140355478948655663484453984849033615502591390070033826167898059450962150363733643260440239053512321781286722436917791132160032059721030494138584298223101428657186613887540639803213915578434932553492751074199686367734729471269269818317031024232573916284303248653127891136583848990919493288948918283879697642901915522681471250881857719078093298512973025988533917209018368269831727916699370136366835054761758263719688444824639285478207034921851088541920317970151171004596884086244337232045181288493077576186471332915164317576338970397206952227360270207974735427963101092769453565932000096891671536500452530664661776901397839948505497412767505986368020258704033786704786619336459744829739332712565889611142542182077236599823535323117891467365427987463874733561029780298613468165291437920064706614381190765074558237435514011207718723615939668171322802653663703845959715896625753156628079857807023442639483710824470308920243251498049493109565298527103189729030271896737917836542813433570321909344692361012199604511123660346893233886349660418905747190654001112413338506459664461934410421472317298497923033710620126735843989779968799920176086896725588133550128920172433567799819759723222886923480480660734315098939446800468577272917539682252470488333387409277231455480919349921188439880941296714681709674397024721997027271893324992848567341245603546248922149930736412972517043611049964508970765664537204324520486930224425554501222289418971727229271441402169011289268876847331580870629714123070119190643104545598252115039803773308383607858116794129470400778045746640585008910123041407546836425321998873818601276885513320141459831411594051040486096840039815300634777937867700477652916742249006729476073880483570127315785116610368580412272960394914996669893206951009290789877653131551830859479072676759743175374172644409499210679017976403044364206928240792718300589803011532804644234464200405771078055449669947258861992228344034642650750746203168416556902518880580042546744349180702013923736504473310950277189748122219934867598880683704956248576143911344340223571735752133633916377887725921078345184747985217225974409154548722066678220765949590347002551534213749292728335392639874674876740335743753091200593327867358846060970083920371011980680883717456109757254268270297275597146770173129896421417168506646241776386822174353230748765880508177233335507186270334409985732724094121970372869378022314811551273281863074886214270126598306332832031841227501971676518650386324751400394507414674380610786650216944489925950371216492719180496263665227528295763747684055204086363776756752098723313751465864227193355602192715728179999245071922865623413155024343563443250869868579257710395176191253290725061227387651670791638129160401467157400076396527912481532592993365398099920239778068920144623092936762252271835157810090142750097026932385288897688532487436291989255077482650391437749891815137770498657340228612283261167148542222590027238552037749509514365367987085837206558942354920937583678256787723165871842128234346991136827478132062207786064141819386480841264638745893310439847113142187446302437016382321654373121989029956268602969719645949418011225286648434288973828360578474028264528132222618999339041996481027905459793980350278020924494029174550190130553357291136692166974625799862968782903775212969774874964644018972617970998167395500262091560674256887492910782912271644535274084229531224671839264371475375219990174150559339363662927905455831255895454619072875320788628339440610873374270729043494972987031903468278046524959475197808342688035780072610344457862321826143743090763205266757914713254425555921689061487697373920724703139222627091476070488340666831045425491872123800663295504616116904095453730972686212760453375548187743113401412184021804542239403760778395929379421719288620854380703089451329309122115257793766634519080331216552006835388143628463081352897099779531390361452724323934573678766995927156755894370674168063722931383779122720442776521633460066861049663266038941728914698803680012718191129168141543999812192455424029874382817832611819537953566031915672316350402083696522944206583978981363223838673194744140510349366888815396071278416897640858897069826199778465999044840849031657282839743250513830134007782825674718551493309609171491415907332978535665799805042717210513441572119681828398175127111594647407060203376557333100676596192292157516166990243260046427042629549295380204879703032930877516721833845640024653601955460328089453945165538124342262095120587496515508918614127947256530096378865788171689858594994472592483512709373678329838218523998649305301536864056254051634088521965980592410445067600491132376738019319909428800274793594759303041815722549767319439692317687519308089413363612363274186709121605154703505226712345344581207199067926507045146727434490639020535815546196875915940199259618234369475329113474580889751686835801609904425700001362587304972938349481437384588536647402107272497711066877462113674934915618596994193910936645770029985532564058582260357183529720646799497727351214071293848619850187975264382996958971533817412392951059312870763828165439695810981666616827353104888134651881217670639924002172866139986455572356097176824686399985151109041748
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c13 : packedCheck codebook 256 z13 factors [(x6,y6,91463),(x7,y7,37591),(x12,y12,7103)] x13 y13 5503 = true := by decide +kernel
private theorem k13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13 y13 5503 → False := by
  apply packed_sound C codebook 256 z13 factors [(x6,y6,91463),(x7,y7,37591),(x12,y12,7103)] ?_ x13 y13 5503 c13
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k6 C
  · exact k7 C
  · exact k12 C
private def x14 : List ℕ := [8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y14 : List ℕ := [9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z14 : ℕ := 689747960542649491139863836386449937350886842765576015251800637239242803965769568769086413438970599259462635634038520863775031380143352028896775712791913526387459062686140862918819449691181828435610038120950381561517890627525715045617378812212523250344100929554823597315495943451381374896843127876729951998389070565371745949518194596224536337280685609485092942720998054608003204170916473009629037929734389258255210902061282911898571126373072676961375022209810080084282583519812275227187418175705109636979659951801893303220121612592339296953324803125646944073398165424894262020170182826769051323318436196727305225481849742140495302381916911959614773062271500185858078540411457838723761773538005750204968015758097934180275393407910248849419199099670481615636091631219965790975917979055882357765263607530965862645739418459746710119462230776730901344030133162459215644733022997642887814181117175742590546898952844568653908571599640390390361020727641101356903783882885396047882995045992630879057860475771285451637348227184922423309526981691663681478051984023186234937852517637524252313316961727120088990504934646078045518379886024429662732212770774053441851606728252649791230943755101066024942477723566316247438408862284004440028508644552372253659719717101796189601096498919867803928193668853247535526178715988811529296073487375895059537162905216016265178439705308431283211884916283256848690356692881050058635426648261441179066758473405527646616150791403793508424723447585537190512449279691863929674493097588846100664823013598602238323093024051361542280327013917989108677666298413828888903592647181277299158628854076367632129726296590720319217470484036427059482758724305745135071022328602505330851547256473440722028607185743487896001002897976640892358099237763386859715796087085533764201026300324022072573671403990198186495332423736667683201041205051727337272245122324367751205784964536676434980986982484113243293223285909393200316887460914337165727922060793724945612626317456266298037713559174654978373425051468078577606299812546341469675607341830222365939031060893442679139210340124425772739150807219640904374928889010062701210875276072029653821048006191128723700906681571178297896960562230384320219466534174384368515390226345506744721819319946722628939792278747593819374771589932437733508147025341159192703711825144632867669075451604265641420561868103540480598961521327160714877431108338331829387839940240145013880938289084328947425417758336760854202750164067181878986584161586947080073345958423984273122828598165449477670951647570565277071131709655609851073631966235000223288173010150864094729972450719987307071929121877625587074554076788769862604988333109425770069696135430679274728938492229740856609473938377372917358944369054920776436987342557334424954818182392515878649401511794175305287588254479393728948275659428225412318655983330481378172517491567459189192087667143686072994811911701783588233886375115950265588845646293411353667901635422219414823581420280564709135077902618075754555783255700405021127613553999769285844808083689026936246815289765360488369460005450597812936007924273090596803673214173037020487940980310909363218682674743357822781050418241621184110316613363522868609420787933324197153646564358430933497561076594485095111386085303278364858285866706496032873556220654152450361139467264129960254816663883676252393814390994759021634461039737872449323803391760878604248388066853872311951282827642857477141373785412415459456570679257614861391869342018155111045252464259168273318550196794925599671843893469558637703825061781782699526613614197365848573313417895453769983387085262058993957080871515780524161493366127390870448155861108377221138579334968159759154750275564494225204800575749864132622883174890396356883369519858738992877077265694977888169372277517904060575221419549424312500112767835733739262004809695336487019089614899358066699097504321666011637679009784297988438433279612592433193026629338498495644748610242750106713146398373767698594104651155676029321349301293888723606842101262378639146093426949250433077068351426280715320188934758767712554974937509801637251931990134427313972273544226164782996788434333322193924946314926666972799661968353389544687805333960009842974242384627744682374909014148047765426231980861173560380131971632582966896830959741360124344997044566521845430770734765170145366000612861514423234144062364908169864695431454798778253579434880464449714171359265782657449959836277918633520955182701115326651234010336725708246925830688088441143704802519169963726731855234447293082268872507399672236614353938445608392251475899083745598664536579537935987199679321331043223933871533221038113417755586274991997328811731830526400972470888013263639724002143708787492991297159148377818785220430996286293969866035227366614965455421236832401508976350088462684275797370368018683223041786738489651827007550152840945866023451840054458332712426084547866335942872608728942048535120339691553254358255554974980440512161387359545783505079502607903244536543079283324661127959347909363999375982248200949283966709112326627423095452542760221968191724129016454575287307297365170508968119711534667499568908501673476719495493579905897287635529995187878016505535118548022003149353857761562313704419537892235653120066183209625050195220784425974816961858853159022682082937308602267700135698397172087917648485407973348870662503495436177192017561061977235156146107794805573159069975622170324884545388321618533610719167397256980084099658445415778181898664569195966248330676991075129408375442876337540029535626116101997906145399483042643921769751576013170874073153820391977352597267377592187488867674402942313291068614149065997486272343490198090068844336054985637674253745769290766133017344913641455184942500053852417072263052585340031055293166621575848522053009874532689393372102874405855443196149841036608743489809777748950075563813008714768087201055438829128737119179746278260215452791594252867539223472084208427584891793846482502787539185756267726502735693010811667610488526947690559263778447408338504217195164273336573317969627818048733404699589314104296366145725365983270361159247438328118324555656065720835427759593644720471236352874109146800909326427950886884307874459957434275243679402393664187742124175288700477370262205819985273564213580889380497359641478781608522559363174829933105308581531489134896760667208665851842706988434246186904942727123242460499024367748054855690367715640743333997111531825250665962102301877843730374598298120518292555264609827426915245190193678541419075600829689784999535698185059615586577214048193319439458906036056199890627383238357522501749288265918842408719541251474513976187829916286407199532906493248922102563892446165691453336903028755484059101644834188016797528557183313494496726887462795118698997051436205566989938354752967181251622563139226340971082222180711129436279649488076339473323124072443881558341318888417754039189991036188657331505202240135439445896266724964608538680206950579993353794473991947970851931418425026136400032304093860988478067058618214755123938620445801511973525134474849361145602782262823119647806547829441255300094061855931459683781670956348060066956586353154559614999620921015980904592137819371072621670661270426985987881933312301056248482694639963672931337914834699650856636372397174059846892473195067393036913870500698838754406557137082348009003733765644259654177940942382713445270051449309998095349030171075563571838389337856314594548376178186722308893967052760841633490124810456326092713367356225582063633659583116001693052811881092848770186033676080755228673381964104506799801712306247682377774916979401512071303634816602483631808822470802489065127057773256684573464331150092329880413358560585396419108674026329804774088151390377517414670802275867766871797057613404506551307757948152116769025516661506424595439594334791056357302405208571882248581047328341449099056548228237948413898263572310098719260816790413266769537170019167785006192499168028635427808248769323081106403825733258524435965637495384238741362320267851807953900713823092571286637505936259585592573864235426714739850133508588208585916815682522166520879663298448271636202117496770283893662346870483861753254652390458568753642019836710030357723072035208427006264490817959125418950794664997847183830220004619723685724936396196317103094345723149571190395492217403137924690061806261913271406344442538961604187487567925249093424204464713812522577053103030452867333273306984065284164794757304794152496784509156790531631387938446441876480345653872330751747329525141209132817084157629149545114382584234837229796869822852035200037303326902884244008634365382909822922165815690963637695898158014887982996873578455842142592643768596638657632145130334444707916747770051919180800828032254197530746147115558043847823172507852939263949665817592154759265886531677085284418527623421898764684962792012137189436896933096506850183485665576538291160486767334178066599640659421714223401053611562978304285123953284825450017790486735713703100131509177932875668762715083572305802605241902001325953035178131969429108246913815625315759839520391446028412463685184199912665910798206271060865928366776374832373315109443835438384583541511186245215398821884551395689275483054844809818956240707362192019502975992781390545027393664864568326127649835851781078040355851187679525547874241698926339761043431169909948783066641639406559148674367535220535321546429257038586286531330874655989541393035215740173691978202805063442179370921415322601696161493439846374386452100909980374929965110826143700501240764866744594994000521694004185041996515903931388893707724693435449178161352136778307817197081560631552983484137701357877605966418720768079833662097686095771573176029338739776692883677307978426990186869335177456194600682685648584980987734862785729296026463155875803716706610134389745501493268737403224514308971665823923692608443326061048726756821973196453469212397292220628774374995518892382629322937950909343816888467115117605018575592272677944621744159264169443845058922040222336754104468065111980334446397253931666553863380452551132814597723432466384522247177625940123184274237798497086086646456217449991165102645992881214101210755142762964516942477336122768228614345469034108338583073554624952774659546596033261654912517710848173611051913282795097127452740637517193435726898516099209499589723585299455171406981717517119770207614433135296286367981870315898416048994738666546156750995174560952559122894853594908841075684453986892961206018149217096411963066741526095308746033978118538074238971088310550760351175856445497549058922389068617247613075874072635010552503888048658729776736044035150763537250855177872188493425214306824758102269758120689594287961132554776299736717948479348228332204497806559375251314905058118604165762595803533844649595600046837598441147420787827322472222319466315090157392765993051268513449811985704274457191018038367938790786235627578076222627136340202249523059942248388403586726207201703278962077716532590396777702858113146298157992625613814869303998597420317973484132899687319569126846509839973956324346900595576351711681302511802573329201648211619704872874771092569722071525675314466546441337079237947221046481029109565099703256595790612999542027163785995794405329121025294454379791760890850720395598062407045907879353944420354904814629308742884674072203404448214290052586190963838969612353558109581198030910250750663417219192612000643145807250258005194797005739558790086917235449080990648501962972962273372431960452667662288901093930253162121611096871189424616694274485519114569479919055678883402708520565108846324763332003174931733053693810571116912821667377123543340707041460630892237060761678802347453682045066529408317606703806272574256787181454199481470947236988497959094530195076172806924970312351748603754453195869482032169589672350538839002134214862083006812697256361786891269107979322533965680604423300136772462099126463418808710009115617220533551042210792964080162757329798379710923032084095344303271521501416713152849913645803313742917105765291192328478555916195789701755774010357153593669908642465574101627167609301143956877664805726670012451560178037634579226643590486299958566880467458978260370211982702574280113775285865920640893579554045934556557403259514236503473498957000794998055304380848125193081236893065550207328077836782892678050596020100833158315301590071464175522738139425863840711550685981362916946874339679277240084257097597501091514604350741299973355174840641425758296992844914061671542920147360900056028863520807217887492860567973490133426297531558799673035111352341788549150910733141785902981589061866786774672678308869417557066663199754764397960020004579573554517463745608816396895690626639293154796870871524803541037107533296766002667165215828634040789588912541042132184492439297881377499326178172963423591431308253964669228254078072238505905340674095173582936819242879935147899198745495254744038118360445683792304073638616308785824927266938754248060987474139942357452375453785944379705787853206519433198014293501094303816048939249315013652433936988588222127068035181353536274787823245679196942932627581055997456965796601196515601731654933873653204829181300858588721384263671940223833682412812301697663752500895336366147253871013973202065391658459045830149639283377115548504669981073891005627730295437056629740258648661542914802923974420309786945778708943856370199954437312193951632789089667257218227344753823625487865868775665540250854508950508121310735083667789892826362741737614165865193736457502826835499661602634866689610191004572062990011369757610597281326949795554278241279175198652640467061327453644669869840874026371724247031481991893119408563403404812681645488592693676443033823608024480407810906594507086790591099864204247904395952270993576219932678499438194660676720429079473528003969161453546102691030018829507738048261172941915845780241566151158243179782973497463498286927263466225056117893034805201854678305817436329534863870785437997192588147756707571291567041739136896697670581972909592765829622413876994279779736408018888184949595045176917471038735097536785175246532310528470526135051115339316715524171972717198060074870750045592909932415353286296113647832065392102107705158594513156189676501165862424637072269124635258958138223339432668577959194403514383671848623247010769767274105280838855315500340432964153154195895105319237689796386976651047005014063536610163982920600082503217474964805199238182608878293128450574429765676569471894739791194508471592037765720035958670701719272959111734695090090892143824822987452036869219834667270359373720046260417303188263315428553743558235267730344607488468276313795996204040619327842652215866799748523562909474293254881720015578219069725469479116185906614997243552885321988624099875336552830139044654835633029262383164158871522415884207475890222037284777265465252261586416481822886581398946234241741236307017872737601420798724800665317369415882513309947793901414141918174139363472829907964558118118473718694577128662199669746351441584503291140575852665767138208298621213935254953275223609346331676620126388777343823334985147924010418693818073821478749006808709023177810369851388509780987598606284539948346110543917387197925136063473151037268066589335446807237767561502889962074328623611594189746764381047349047348429550925478595932821495471002621705984290580
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c14 : packedCheck codebook 256 z14 factors [] x14 y14 13183 = true := by decide +kernel
private theorem k14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14 y14 13183 → False := by
  apply packed_sound C codebook 256 z14 factors [] ?_ x14 y14 13183 c14
  intro X Y N hh
  simp at hh
private def x15 : List ℕ := [383,127,103,43,37,23,19,13,11,7,5]
private def y15 : List ℕ := [1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z15 : ℕ := 2262248558734927616628738419035088741437013626751511917837171812360875309806769081910382362689536231506375379781746716868113742726062065119744386607981290974766163870515206338768713526219556013449685852670408421426093492633299244128577789401211272943414450022806538785766941300960563510519729440355612477802961843131685294614816960380567597285835921309488787007544662537149622833309339481132184039043208822124734489945340610289839428321215150534033714018728168555030325820707749390228399630086031404836662803184685707225739513031905619203236489688813474264762407724690191427704517622496536855741201977610372950688309496051260540634715754289748373330997309940419751324153313820938777137792731230179746942425818133736430362127199467179326036329768745501324288327505845631388480866291378277844470033352231657599406427584908882603145676159233193397020632084355384575816024374012017739246955624255673587966269767091885442199386446944585311385600075269791388643625393199183808477423954876441685343707980971794033030941749115226116828866337117534210456433962862840276179325501018197017618405937322787500410917049467807124634530939055154801300264469956005513181374900826022686961872953719793602045270658189328599658439760246310374425883298779725281005185274841035922040470519794274759390327820033213507375353263305720887958887726162530559914583622986011047199502110038049034538191320279582429380307309995439637394028516793205976672805503416003048068478661580319588748825263953062821595104382894664744481507536118729195299903556264900284507889784952033613144557709786059996331921248588747433488976519375325548568378325816681069411214485335524440008522573712922623712841538461072217567689168584064676185261942314727799491505018772965197232413162825671471251702363835366224026016707225912367112558017610785006858071603763153440359990918882870396652786549280591808241925726960200643726184454449593619729035560842164174054928868501572103309323395868281904908543397765816075073981530494388948670587736434348572196819619756450828648756336334839685674111439597942188036334199808973866045914484799853518799590901954180285822398070219147680771729788715980716543103388826584770113516836451910199120098224325312313336547021408796798499878191935470833504109924825425438959850971795611070262943129378811957678405985986944048158278242027438114799489294575417829109752633044175646062041612755620396635070622676755136378416910479536750287498150155161570611389625962322623052629207189755752895222882422541194643360764973754855796769817941042103624629940269751204074349244602837397433867494766752969330938624595855586039895417080838052363144028951869936878519290410295151919281691984080642913471828577564063682523905575540612381238199638632690061849629877117687516868338767658351197483168908477289525295650093991728183209598588814354159968077910700530055776829407620900901921100940379522259428382515047876113310882698698874567216561921737157469191248470971005048584057206249813584600396548290553003104670415638309229756513023130538229657641578550985895726705448620261633233812356143872720321326296812609398642674890006143169233522948505442226543883804819715767681952866193377708329065075368890062657653116902827249013797470025842509226015328541077611608716891849367348254716568891462835420738512763412049299971109587637356544675476891573200042689154447597778778999250288995084845196700167160439393642644312471267565733348697849241413792101407507649271882471155668105233183078184723220846980571213106461232505253526306785176507022570390713753957174494718745501418517876114479322916707633837598129892685390297029718277963076847632983039381852026924322957369194550015159699462542962087862096913852495921772199562178329512895827185586023725195519479877094124003990663805059885723408758029788131740156077709352919696631943235157672958276607338894152616833829472373733699724834822468965995803419671851574401361710539742939852657313752755754131855189047538014998412387637267303679834042930652626514977217519306199984981390707010827765767764385584596502054558160994731498314100185792528744556034153647742836548144156300233396038360742813415852479562465766137648282088358534966059806953920166557666075515549797556384048868823762962952452275214131528133520908284459859686958050478417419200545599244582835352219030139193278264679166492911981767657285903349417816755377533243139911769457532596311976552114969023570380615395546236323296188449320740709252524629216430706586161633118309270713775891774756887742301083131789329535937002175828498641440172430891589015236134053936859157883159489531247819683162081305974056076839323407326533639922514268662369152015699491800471888967120141229868175147593240434455901908458802158471236385696621799409532998639057338949267942977018693857423609058797931458305064496148064756271060280305123496675241459422495612843314749742559131478497233646673392188960237105066781285317639076442835746485459080159862081455195650237650825530813402187386504753024525498353793286689797421969037178924187948237073569726401903655479027491326706286857961146759996224031025081665220762714372123206446067462441537208894147504681772945507747532740893942826812808135491732562832180850982194077420699582365564324976886135904761996927707594654610879008008719301775577060341812337486605040962512185520291226200442150696891429945652364405617551824682498305345502861105352004423650687514946481130557000046398674609732063108937668663360984897203530002345487542000152160261363246608118333342339324926747923209581547738488355171810614478910080992015442748594983585635425167459131947209603980252781636973172970362432491713059143392405583372404063987257739761200104554666593809804028715880506813867173012905427857179631395793216595586147913945521762546562861194807184173888820678311677489997865312559088001063075360728136573004838992909012861153776401321654861617155500425109301914745658162242657605043005931840549814988586149469058571223753048806121362637274795964259024538712577143140490673984275575677309263362479584787462702384629933021867013245630279634589523681786352899339474082076276368803715181797962216346505430128891532805472939943951100707146646802412637502154612470136674304613380426497831204541105456782980472979263633236159371466435451419468273243053070771261320110336346210200603413289482058499987574960785654117636649418558334645230621629072708016247085836913373502706518705727281282914596789194546705048698486516454150228359431223296535460455553048455977605625574268417679737047106089956997131267804740072013596725713651835344292448648908766105342519028643520904190161720829614317186242698692024251997786459555214968820402397723128358462875897736431010908952053374247160766658017280299725668525016886175294103299504915590744222198090186136133707365726417412972175043413653463859252060664316359196829893413585326448400442975961720295391230521597194175000947141038854422461624974595932804393779228621775263319564113497153901930997022856852795364978334886753037623927604564545139402185564425585573741010411430103704471312327206750277869736699227038420913311670961117282377180012944350694525837539056382501267326674945518828668796025736154871791958864344976021492589640121756290400527995283174821884289357999493702586216727569788471561844074400563453694499490680688895474415485855332256141557514942486306850484603446161719461037613810703758816642293126449180615427481111146047608185728151679717565185422324987187745772993869151674159834814314789134831568420245284368383186857336831039699642357188740837153623739993406388700849889822962961171290593425141741540468605423794800464401051396295915669960903417478633648662682956693169452964051209810211394842063443119080454778786513123655866161133328150201780730974143559207327957767053425377848632977633788210532761907816499451549264158865718537010870943190194053629698765015017314016330842216052087082956821537286052991174418418183617164723329845067005618030841922755780751275230512961852113773245447401976731977806009482594501927015693968995581805104309705240934579797976454541382450601420518443496750252184527428280118678902672348214427610547524012593778777506272709329597327006520329864963190076577997391619467895279568536321451782782549868561247914080099783567454783579172396034564562731985153848486055008518659873458139864729278082727114947257660980512849850227614607857539095014295828943187044789255513618418423081427881603945310124864499255799084645077308543901756600916008288577148061743033014783371655943679413486244867262089732596502521493595903060066365658936853782229704449635933845664394426833321567876525574545127396444763157999611995337258275661895684631886361337898861559119273057329476095014769856334247055091346293683491552225038482901049161858702454177093935845349026820523741785884544864010228544590582087008644676614755151434391678545287675779214897968290550412826206803905802131494766198408079447994845981265616437923695431101081489007314103634897533970745384889666005510129289522495583715753516606236606420467531444062414417917858190152680364026595372608747251264749652663645242148519215556742614582185388006024407756701095993146361386799528446320696685942011413024086363859154854849815838341737041570478376413698085162988813788724055872280859803560519748566878569099599619342702587535100785258769249118761610383513578125054398947310122031116963526030169715549976272866389066033439177838483155065761171755501013979608273435813279698173913584480581023867503469623843595546501752596158352543552984856148100760710346300489510803924822853562785391078746793492473115390686290205560262252868313108261773532755110073872445076325350130510540688055336470709336804536793787270641682287395323718215721758694406826341705577017391205500572465283783431455872382059395591630033557155464412242068262632106846955105095066506450887473493574601140222070348746627162330802983565875491633241079200916376846085034469731146874641541925645998987994715792318439670170327450045360336707349121079557287837464198399066973773767727239907092834578130932704255103775733336616906377218860303759835837286025983718059016465011538919143726383761416619251304245210007927303319694984747185897720046416442686539816855510029744849057416353071343312872483970521217839050814202853197412227500071650248516127979527513186663170225257709020039375833202278016733797133615768902707495175254212679988515783232158118769501249361621840674516845055552243738630347791058343368855720100760780482480868139287157150884327302724345659189233980151043884192246351758648373518880549685368329863416834931459087963543017833020403521309603906186082246515097193926118166412000996884401971635341951124737919669028679075129895892611028657234102610368483829804306568665864765479574881228946345443646746613201064263579224403555463627044264338602414869109572069092757202550644894212483001332182432915896604540907521746702368372153050519089132409477502519693550613070258602922637933958212719784168765661305847576508708636532387098008700173479092189957944742836023645808900241339957441613205577954230031420820412268404536319150085882856570075499139163647824980243636199571346055842765139876013243358870404093546543578307698689129662451597239379793863038018798740838202231161237133296401680750605518048935284686316842822117547305652376346117272049750027737099939724652335019870426683565023546327731102078560098325188088414337331995448451081454571790575994827135859018759490870818079948663566419322850224203402663391982644894555094196388999086799175455135809641392739914197808224761740163948827038591325172758033613423949105310177989231770345636195120081772506289679981016151043894872171480620819831090864603821825102138904735423704544696021780874323256314458270425707293132054080500218141909055320628357066656708682663901490876220642131199590768743120991995412953861712042965378212215965648819108200670795412009772928857782193817584877180547982731149505669160395944890745112045117555707421212010359498055758521813288099479627320772596894241863989290331971722722522010593821182507497730533259489548236122537941119085897271323632191644197682493769504969348210411402191670233818347860041123160054038424494910010966568547858029513596437978727235477222518312117233680786446656681247831009587392681547446530135734441727207298186456220844480465168250530866094406329997758935680581704490895827616295837301736505588520580468635611337252291456108544039727502107531650984938381411382771225491673065935417944134034163691807978292128442020566096605056327863721334970591759879006620743097712245157614263575347865139745655592618661761798588340511674146209379416958433796141205078127671765351151343913682126192629694308060186703739831134716027986575235711963189574556856055266301933658796267073632532940348171071395630213248538218200020264486019420191292477543417362416945937500215930650144631038586561948029859498009960416511617794216721783806401416449732013626797557933898723988277179440758792894305876
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c15 : packedCheck codebook 256 z15 factors [(x14,y14,13183)] x15 y15 3181 = true := by decide +kernel
private theorem k15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15 y15 3181 → False := by
  apply packed_sound C codebook 256 z15 factors [(x14,y14,13183)] ?_ x15 y15 3181 c15
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k14 C
private def x16 : List ℕ := [127,103,43,37,23,19,13,11,7,5]
private def y16 : List ℕ := [443,383,367,257,191,137,73,47,17,3,31,61]
private def z16 : ℕ := 8132962023825058868072914678545120243443262726754378699160817190174420802670278911087456586280500942392370582560822877126669393073865507144016943228767380729262307908906583753867059764269245715686262215443030104518347579367467150233303137089465324543185274132200087342716066718538380393077844523533208381220920234043129872980059449574771058420553420749944484814064196273881273983705025092438219284686661239887164015479271351059856685545636635919633690808267626790047926229686262997330557539790284510292921406041629427152525091319685504378983087467922085858820834789061978899788068912377219436393116040956966864875393070156322177893058838889638310715177371872674246196521539757817650478221648319763043852759585178241651088365104734196668196950940703479462875751823247168375302576892921719961158124534530101830261059926523787960582726609742753063357639964440356727843561130281846906075116306275894921751585114548335035554199074440486323352101231429566819235964300773007886008630319711673249562703206731846447888400970677261159980128390522278860771949383356966617910336938235778354865974798012119307278119075595909310480194299471287158356285909467504239682546184400734237464717456634061111654765857858473970930732249268601342187088145924748087211453284804462123544224526693091798018931383470255751894706045445486671458317543867482755914087720002562271670221844006385054726999611731888078117757910504139293134327605583122085766387882134377764766366355023288979839286502005853732599114195837372419906199689617262455853718260903619401978227794609502648782568643811123610967050963147221490150619441083743697701599190890918251847342125088099455941588969694747803376682640741481965615276950375910465784888574565629504588124292992289321453452718378911302650901134265910255122760119184461889453980072873075376213333810438746357007795987306052385367266013672292529190382656234021531717132309879366175731633284299062065886895489666948337698156666914590210918730993525035741670883713879894594348946137964010488054935172754562471743212658131652275872953332214892836339508788984845293851846996815887467284464261006065992155391824611437469710656194627273069264253944086275381518786448322572762012804649844419120263422976350609246124712797113045274644260138941581549532396759252895605593701811778772849835999923450945614643374449648604887797929616034024436285894205377803988629587615582226107641020990232112177742433104010197794305076098481883729166748183030027120534201801058759074387587429191104555196055026674174604628415710260496426698805696665275151541749285652899140697917355133757727878643857043080298814621510183528520503290783518175216213694757566481476634726928309852699202671587518763599132328120761531155818420807175374635685221902112959565249532438447845957546174702749804150047204813467905746599406153179117535101468395193950696775035055434392916459287472803108208576123280784851646016192803708638371686858514327138206650104263314065287508680060495905177852010314733275582546639382058859160836575923996060678423334725137368086921956491785841036674185890173339821441757764814206884270647595522895829217857811427289277369664015211969195831727395521495837108276506553529889145516343956847804186639764947005336286238808055267947388202320443344992060516956496550866176797281377613716960731117021314705674751093464652977562997472287362250293414758729508406890735313000101403175356935824113893827260783928130455565947759464254050794061947600173527884575848799481685062450865271719859604042003328097149525709638329469894788622352348967083565844375341730491133686337130520446489303651939899087934253451176343893584927631276049367460089580129322467167920277047045739549253543565346175109280557731730412986874681922851599427929472242839078443171390565039510424782256949029163613808527900550987005014759805048059042273526959959847890563226360559214940049799194318273190857204603760798909655238433827992351456148980341994040132868010134602583236516465126092033131223750596083200536019738873651420934411169601973135542943481787275580990497940003877584021796750377276127460512274292045319041477304756675333481325907114209529764250037941583218898644410069706604683396265333772370033227526008330113282627173757470673616212777880745488747236591378710371616766181524274108899109478593606629265302931873786559702366843054778212695664468359517030286570039272235540291392958599026600110915908472712070632935552464107137743827765718500897104000257414082116466183787959278851085054567213019830287309644546196420872797594771939881220446727785524299245917920369506475407829516879820440324077240995585606741173335587849591252519416326198351418932182374676931924250541725504377101457751048523753423913029745887287856447030190311387578343654236562408153630679326014411323996150621654192990071669766205007094008548670456127154085218400844291635385649945300774490399089661800166615036821367568488925829191241048373084091112445777799521428038758316166488311335269895250991203063782678114942575244886298064554510794830162104905646925332068563633578866037698402725163963476882316932504318996708250535511128016106698364102441863899500226977573746565253225841200890104755584245492997206429275465085573925416328469048022796220530744568994414169530468036494412277085296250386296860293922573333128961213688644416788218791629198293768254562641997692968965019098972634408325163234871773852680390836730595095495466573213144828639812835908153720191155930096584804112255898015397511571994135215125157831378852567448569682560911780116001771496810607347547438032534389412518880969747778292626030750250513239366446819017461889647803597918771450588375043723891780422750702160688966048618537794450637616913018624319442855877194089719356951777732955218789033290968666508705694492993773121535583234146251073862765979117348980448049497361239861685210734078140235266636476538180635078607181417840576162925133193426731675461283587362289225355762698053940630221274256764549442969208843492163412050835359098374953754334969572196494058838246167931943457899934566262835464655661829504598540518917351301028987216535918070076886124179343286058060185484229626570320915868704115773868405115721018871943743314769590153129317267039490253151762583046041554695620237530274442800134281248220847041515001202544903815722735180167896769415837018356158945773789424705758991526785623520706905550880363616486035736113338239348700211747611349111952902809501945831670726102439980245363499210088039294749633068921735591860309018933362518456894327363852788541332477817901572245335106723995067651155917160037853078139501554014343096123866648835893657033556044586415254582563098358113479042282111500790191785067087363361827096451081217295428183636869815469995930117575122722228535065075661516306463991539861699327116180819240741715098869693695084657495042237413611668022037514989514783950868958114052119138446498099461578041833921843151393183772084642284968326815826717498624817726821228972156704774288760817646966751411142886040857348563080838453593800091005086328809519867810851390971432399898237413389327965739840809248794923630377782691550732436308386582142919613211420200353845978554793009461933731268831992867015911041004646738034049480763869978613126107201707938900446125848561062353533738543883700427303655749916843096919377552682888511474214871295442434321194299844715027260922426822510905528869750212107644072980826245889226436543336150486832493412412375664556357480010081482850540500503858711408796665546880513828103322044654599663403923455439060599533590174505671952332759808362026628387685911647646211304566217373936853131471420613389315822382421484887078684604414177499020709044644056949407354731048226622539172272335609138280431848946089572156865624018332834184857038696906377691665418137197621590158087877353133348918971678975484539948959717383614061743683681296464683586541465700145403943903437542619825088851690861166918050433044845186830126735563306041916921168658153629135177344112695655407109209101826996108223910714912837150813930219886812471118446314483789466724085805595212918380150986880166423614687144506137477830759540461228914414570297731153618058683742194664890305499360942847954077064883222825237646988155390717035341129718020235036861649915446119422741517075743645345343941169649458395654276899542181863865738952291972960502594275296365512729470602033192602038823021724117356431089829049794039436254269511520380089568091960966470117586208303390551608761192563902460537596860175476437581259605490262830105668377084466779829515025891040294889771148872315222784093591273240975984531986572330611456655928531299881423919980316580173060387812034881917192924326955487631288818466709530858154975662661821557994609932044239881433347703761317011834805604942255201931722195602210208446971979889681135950208570138880953196570911873918732326156282915009369771940642496505585483782623922787422035848815291177415952793627412679999210753477296041864897755500422865810573360785586969455604231549217797118410942502310007732868324399718331579501682017614195515939964239962051281861016313704047602843496578847369907460288895213282870298626781547517401032035447911433157776067537380216783170018211872874765818558385612497043091051642184465114429252607326625232577120525657981060474815602193214171110257157374147301769136528479602694306857442682306170372330429537486907955539390287650269605642913987403101736300539300464676780620355846317730528060331369399156917291485904330906751949568444294851925377778588057010754727050858872370837941784715505753637892634234566751232622055186882298283548617927140422695861534437372761890851836758193162294518350243506249211829651383568410318093036693460226555942500406617474582259357680997956719333724583541799332722339120095587875569414439866535660863948891687044351217311844524892205373135640481517958130575922757785057478911635053961653913834454737995395037126789578451721219924389342978097223285353482109924994297598566038288854335398264099745484847323023505480336605406470598253771725351666617602367067501969847048142449026701972382632428268728236484901940286671196341756971799188815141787819198069081059798076391418709328614683358915450756063177349196780300114586105788296060320807239498162461241884263619408750031946924912666211999484643803200878720683241955829602961889241696989524733628114573192701229713082049877453273216621417528918431811791050533046847895043227772725841774636570208984662593438485024154775580798724985719392913000211601876355865388963102406226050331878333335237019262534842013089329493650931962141011405891055567860754471800701849418946968288144173038776812900741392200258710270229752631752258435000677270203929762313211217640836669968809531318960411251102774758118262721063285809863177014456048677298359141896241915692823933132919271005048863216419789460673998987169764669499678245780601578479138620526827904163097743963475159212618075443529339009629043650257268004526634243681071889269850720511481200807750290600735417792277136451940873070918348532159969055389324421789344185949462255433117559437885022395048385058138078013031584166174910912920912936302117249714412460203073358560832184788178638603950236888191604280019118928347293915893680528484062740312964969228857977455814823718596436254699833830927025732550511386808003993551499483389099925975243506354719763777412681408791775761804229150258912017164136327227948323742632948564802312055405876004043984991135336923630107425928971317881973750102541300044988660977541346284209947028386269853905049385242095193779729313489006328902903625447445701105296219107981615951823485399120326656915892546474503473137859003853085538591551136795677763803066374455579714826034363277854985937887680815321763443941857245089475195005440139601589851628031523410033966141252888982190239888183762496100038050694877274389691464830300241815583278873863354495186842006360304609127044814954622065625928415146207422005233309163395909874787224358675491832390814831724256086348912489718785501294757580622873128434730445905645745881889208689070864140480261351877165207792987518671423936131700088600466651857566256193991284006972693287305240296635125514762853911573312364280768483751082097305901579584251373716913355189742255739590559792234192657558005377439076193983450034362344570075681357617678595895922052914742754132290653077537864798363255290781275871207597377976017940250654102966891171260550120273877691495817619351799333040850342874668783441923626267911745010478486046392817635466296063726837873019694572016098565282840213064696130523028874190433531072482366075599164153461795324370089765071008825130186941047577232938599693424820312445585226604864779430327066218035474324279882626549588376095345277238867977311475694201470405461826428627726765335472056024260832278011936467844911675908736222256957630371443577718249220340464949883514998295301197463546975253221872153729655305601803090778299473756039763101622552296088860537336210432516157018658834196972010444303486033886178751311020479014211202282694718641170167138940279790816059059888711039364747291951504020476496353746128614100382664879887812892312878710712022071204928109103111052689421822845084900978217170680417024395054420436016552621190898045877117054544931060209170685310423702998216467990547237118080747323040839737859097186264426162288138836376892840081548362950867821676010545208549599410840153926491887404957253456071073907057723000532423398777859945235139852435268494156413462516057180959091459792800057841107969323451587690103861096135234959759952440338492844699828567676137016730036065825920170795348087151268735631649299733155152164263819747772280162545964516822899104099217040540481488154505852361535594044017714027461932055813893437624865592100267134582849441856714705471574727271729136743635439538676751013352974694782059426095427454405644481157380265875747079094503592737696160112779787896256472566929493769097604737448532327556271925841015753818643564290112682269527702636174949531634944376293922300386234949469790458478421552369142325607809009315498982502655434002757917855633855292063799913157975509990905734104875699236688673752378423345010010589342545888396547802144138382353643008891837810050717993318759099494350966188858466407150648659723734201382109537990281459838548308373664585355463156564281023404101161882953491093689757269722926678621132210273158451529990341053195283995903196823435814479075900656537737408528539893399181073510662421113441449622959690202444701629412901661115051662822812560327730674374880483714574113906084327929504156117190987706963985892625115659494904570576339477508327457840461920814050009208691197522748564664227979940204513068762852756588190016153060929842565566045934407459945260842727186447207946084660705471428814303732863843177674385252170312547171874263725264223247621191413609462263730040551294545498381294780259233554852334669290872184418003683916204181286192599462689925529253267379506367344887796731027032219049124559220441192094930215345658255377875875456122384416602084893825631431726030481755987393906082212450673981739106278491618576036408691921295497216229317090896138352551837259668494064370444084983741913508345761004899380802938428661701325027537833083110841791233131102962014433269900745316116701077900430005987690025787077024327666064623901552195163274196832907981943130425812195028723730948657087482095613178620188170346464529852263908658076083751096101984701962711210642642797608823243843912719233092016248048083635044146495479562363734551210472552746920819040919126544292294072107468063686184383056499651290332042413887618008961679439747143534911261317048691354162774237185934418688025239956019512765512045930513447733608375952234473614129911775079746595050401755562313230802344281777625709554901562173270736273137619759757080259488691935758043917684226023926867769172320786339025528572587998450917693515942540760985250217831453113388533532790228
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c16 : packedCheck codebook 256 z16 factors [] x16 y16 617 = true := by decide +kernel
private theorem k16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16 y16 617 → False := by
  apply packed_sound C codebook 256 z16 factors [] ?_ x16 y16 617 c16
  intro X Y N hh
  simp at hh
private def x17 : List ℕ := [127,73,47,37,23,19,13,11,7,5]
private def y17 : List ℕ := [1033,751,571,367,103,43,17,3,31,61]
private def z17 : ℕ := 19919898411199235712155054435903334671150539958670348445048968269166286799219739413692113463832984795442587818316432958991870033359608932797232176279184656058798854687169124971092352432339992403715461568405849565334659628728678526275167910710112845167435962552430738664291776690774871964634662172420404027910323184891550656722145195419212261884969502540567731667315945489339496234290171200421580419445439447621534566124686797540154644908643091526640508033434575981603081643167942085174194710370926970061122260954499728952091035622010694801129448941122707860233933261366448943124583305064879947409355647779095561542867706364679620201344000225848298525627523259177059543835981895680108708161348132177522340321090417164768222863492545074668029834926890685384995883662367229120730576376580594360060424566774083321782911165882693529219553327804915528962444282758684575487080982854161237777821004898225700261931467438405260906627663172544384751629021656891478816882754459321312846264780160134456489364124231557512311636227247824453308364436094390201344772521668280910181617677157395585164643297033770536667055184970239994414094199438829395847950417758838034081440482163461440113534591355378621759021789079763350368665942025473310398136007495265683330609300563559413803340062678499969551615747480160611001384432291560505226138561624414799484033245044217917875131547336288923967923365994348640376804691878668854269678390148815354225559862396684718152913095338904032076337570811187655058019741759400246385305711453184396128150343871218532927566000726578454559025793539028604322183303227839338221218326746615646692925283516477212099080111505342347615953099164827657164074133149218715351171786340912537821573285149208755238109334657273367156358111366755429897223108401630610683829350098238195962336490455215910257827110484821654673251434534756673341208286598028997515087178188994863928736604586371272065781853857957087456150552041105107452696076320760146031878796538895128421595589990115130304765820581823397894017625610772935731026971316936152137238861086338385758271014370924619983727286418451962234661860358297201656183015781026888655912084327979169124837504235672680474299451329765804495476550070083676039674861064237981300269592127149546550326263126628637517140534966395411002564592566685802572802700784042412905845766893205990384898631784230476799749634446050946599123668012875612675812196301298227641961242954315922271377302540105029152976900959503626306897514503176849334361679699603508548727254714317538964119515379244403960656411899979213444733162565874081089289667883389063903611195072404356428785970199625337590225765713250732154457811729187575276095156694078649686314394405459017377313247261809203823131136162097286735425621099017299096585025481421602195616481534073498041766636918953121790767599602189266297546617102948096593095096233025507818954492294424130524661465804980394024770838668048058833187069827870493790299553000358950889648693691897316765123678640745818210370369735536594969974598367308263651070030564918220817547923146642555708450136488612674704539383673504483709997418875737313958741670233302968955455989794040989570134423025596440298454871314938392821903001784865621774746112278387832702442334563587020735072132912414376995136702924947301206009614846406774194663076751073719768073019728989200733843353105289938677252959433362261515365324044043806852346936036846362737318409470420987228520944868712669060100911718169334601505825534857491546201801318167346608670783561898085774995357129302191792533378223667364514747649784797316333682215758850283103120895975594162259610281592918508642223622104073332645447374567784667448795140002459644851574518361863818443855722841247333119107419927525272024383084553074276943645051670336059278979514781242757162840196353758632217957339535018259217123086410719513525116300360658966160542777114865963305926748605313363746900617520533963826893485292996727445730340034908989379650985461594528191148201514956858300512883502717284243322102297887394491446112201445116648900757038608826575864469725691966178539734503729746389991380427138680364987494512349541853653000939636377489556066281053146739125517070542254282515541897447209460201486727436365089318964738474396940611982895468942035430428238115736221913881971380532045817754313120860006498510745063881727541361287738728012571650079579628474311148046182456937281935766048095586365480325728562669416241613042920964773995741632627161788445335032632348117759674379328767011012502265380845861778284762014836410223754995496077063614425967454114649030440330450606513893897587184113455553709151178652266818758818252204343564690179746214729541941937578476911933248652868591973450402912411066827478033302210880708671441577459316465375452829475721051299209245048082643671542555445241909803039098277568309884660729738528806255562814077269249626921002747429935382288889952115504437624993533143785764798298134973030637726752033519924553677985315445897877192681929052399350460371432558352784548478205388260295818126330576879792786730300972930969539198527446731146857071017860991481832670998474239869202833251773465780055410591523603632770174752225266055591492813782489420714960555242049469520745500524822154256413418776675952192686342524494190799559336966651056063596154711187526940031897458904379554399530610293764581708478952625415889986640112724863586195557305140432070522599854215422163247094676140343515299827335456674081421213378251483322735886865625382480445532924183126902881606361911359433017737038595466502259595093940545321206581394259575651889432929966731447613918731056655915362859796085633576465885490078039851452410254980363260845648964981554919373565722748339664620372926977977432361943695148962453708591560495550764549287974130616214389595407192172816754210697169552883338770691002909939093401625568546382743757795354957114325866163501719399382723266811408456468190906647495070511496847878255452050612371718323750784347741665043993700896960800876034105868920455600469828592340677647949330621410670038237483401204991230514047466200815963402722859550254542393551655863579366180838911066067214539945993798343279275916244969513878486165227651816083093659205936275910890128014575022055218507777930164811738585058225992606877128464933080527456259348698944665629829997865152838641842408071722562085806022993588820279047892154685719359140192201201373870271410532178811690126645268461971535696649335675711117620049301580018057514198745700082610785659288071028597112659018369725126643325828196866967221229474450302414817560930651079901612265631610369313889607176125198596967636063951482607763498099875815120809969339409200275177189675711690116244588317635263215847221175402552300714605293180631657328104095231788865092284022096698604022900512494091844529137337978091049111853968073803600770471065444813591224405384861045181527822212895671510112633892983541959719300309045346570179893085666372484163196251144466475588144463134807843045351283998721452065242156897620750693405090626178700869280044510164138940722235282863058983731166267875409506272269313877839928737735321762295055149934680249011723414699067961118180719174362552522892545858288939974055594150300300230325801719930810723520322866157277734226213110477632326946477320617665849105486511901312877275166882266533681072986138072698172887068497266391767968567673562062238516635560961660867999413028628814138942321750295002331201247064787661342011721677809082247149601981605349185992258512602952152808594225283175929839850328827728207782182395430937748516605152637754053225066641387460308772753595794742438079182477346754577255105464053076836387539235041193567343035377918764227180454361798689537129951667685785071922115174101133548064742311952596229952296872788157344598855436569848770933260515452512875974856993556341768163827593105861058414671416631431659504641290150038730398486520433820714015509416373019506534638620317129169881372560049909782331524839627384079341098649160782846391818625645138506687995341484776025540315806211814929087826070876846323441660122014707949930230132287805540227121568060446807063372370604077447764456926045576999746423938433350132558608794926176556824793010928502726684241666066832641453958577530873546069565462134565845135815302166572780361634276602858383158320685415996144800786084036698723952344810524448913193309226195955061630828463404465266427127098153417653155144273703630804698152345995329481804126903218195504920374646087195241555222559940536170866588259397284092996350614138761619554563763385418790613160268575088420743268831927127237917068645210415169795281334959180622955159432403147306466519551423108551226394044374267243176206231688969741255727418795632232615177152999471693800180934641332702140724501723278793167676366612764987145086631815728117005917390752801082832861356315359270388379135815222768651459429594831083414490937955877265137809694546559748470285475585052987124872954823779782989397003931063589858409530248579683059898818199800864970850771522271663606934542480671610022548690938687944742358221596264402463897843942490464171613168631172897011467408072009291071475407654261127111124453398178446097948495815125721102452947961791121179023264416958519240240981575589692221485213054856168343947998829038006785096344872936544943182551383702918449905740128242985436973970404165963260615275517247847142890400041148864532126995907310178005572988691865911869133223521916757144915976076250851170113234114179556441366716629585790635770483501567621427032332389200054513522753760169182391594239443346065240959020676792544592836698509037970980180770562949775052100172975697397104583736080048149583595813840746952025767116306525765869329199888221904823362643866534376796360391973135180982114342286672605553798822402009802889749894810565962197163083349232443751445765275814545591488661863714753346319436388688237528695266949579380989931883961156399592961700486906275053610788821760854504700305849638280065758272438698771823466529018909269088119636036158585371264526258898569838003852178432921601200658974299354104392892317887867734439788815450509915921126964954149705150760975513956205868006734615101162133855336335328539231852086353819361776739773743182415566341378153583394034768197165360463529707580690624748560118266452820192677444171929798049743422274905229491188111447819034835073950065200228300124717780271587667284095147134438072792712265615532212438667178932335782196645821557803861089496786296919468290534983901673384457270305165403264874521398510028438196237117276096074075317301363947993982000114908853661888358952982752891474451889496660979103273882201988082829151651159299325259149105555584658005211304560918103850895617055666418748072476387376608201331896011368566739634774956638813557850402804281688290427602316902549330132698501403737232610277287230130140123053802480182190871460979565672575175101357690509869516863922875432494573748651986162737005174315193774548403815244535804196451612440127055590405883585707215602793318101724527539380830953263212011380361210735622580827564335704889963970363671873578233237315125823377940751825122983388467441544279414746225480937580647550984718719721594957332306254773744231187614399146428644012484675282587767065303111425595838099250365134227560505770042876837401324273291309167436199629046786914665951063827937202565833033821531097635238734524501556986020237616935464518696538475610877981857867205624431802885568566770203277041672511542950786950883967853292714274456367229015382328378931067234672408808658627257505557508160226535005572460142606180927269813034559103384006333936879089232462210686822921515040358217318336788543407153629397452668005323197294063463164149321553574186291004947847335810284016145648873564110606079607145569884463275670387083212893020904312683619188056858074550778788858939797546704681919666739271352886823829557601511679892591605652157947715168623464405680770782076058409081293437436259654899448710779929599124818949047700472870858250347127687163817526769212501880298424263155935289353507667027863306873983273606110680197430813062016559165919155913117873802652067920697851086210758488063479558523247720837619455897463131663908353980549987847330581884239743998509919031198300749178084704471772610570189304964329140095820501085825354737264546374197908089660048839600782323392502693369678054259438803413629455212206175441541808301033283144237825259033741974424131038942844482422738679500696292586485405541035790637048507374911462643047330831661270196614619855788473888019082848711129644049201882270344651732687352122077066444664118612334449283175107007263677995055318620126825388970609390314578246174496418060033552561174197274658728251631205621382378745472540507057208679148200832194088953273899390604539879109053069511653258986129692646017675082515296564391654021494071658207583453433779977168990459245060516626289417299271975601803280418345896717911852694171901089475284964978204363207696207052632452880001297677213952911914987449598410611306198657926579252979505315557180030138813096619509418683259872631802086295529935980405347951332269126671488263611000932212388721091742622903392480146676435392746723511160108851301587931127088085014923335149000876394159682935150546976318566722753204693848893408184049200974328721129109634794037688738409185433040139350320919756455886166683875520883584288143942526652990625133750593623634940279035088302503577181633609288591871651969954535127923997218750944911976445021755330057047566525829513259885693370957613385234120635584227722936880925313683419729315229706175793504254012822140277271036130444850668097656135161030332837902406999273422355540189807735438849481278290432652567123570042748681163762392492174832032752570332474708264282825604281538265376558173470741915376858221306055104340303535848127615175121299795311786493743175901992474764421779123827049777283021820235851004014826025363035151683148197150419896046589615413519425249779864600537856349094292491521517859328491954997624830076497841419463463646609263702415958504698453694540020644057154193297692969541666605475845994050160424978021110924478738618161333956839207505518838943613939809826275758854772006828771557732470265931179973408468097165955605086072213321127124346863665573723758812077865709823838962837304261514106798858315775604369508093977277820557450529211276076321569149336790751662802077266454564767435022053120700045446225255592205736005041915018564972850746936924452777186081584906349153800788492363561137299152160607240415618633859349108561710919697840855223645790191665335923011478050756958767941835935435973490263658954015623674722366792447337938023462295817390031141191320483452593996897712879152433243600632482381566043289048509472677657759445789878895273200908743410271116070047492746617595639416111864012934320501969466828346338310956121057095224772261070600980625807971162614624015326312426785044510972458309779020253566790673503570703787413769271091818696578844925020954776831136919970026779655226707501687591955464039977085754448431863364836542645010790149467947101445964060799745318031471922591217330734480178967614658458819883266247236480731085537792759641657408090858322480140606550658025692640938077035687955771547999559574996762990946655497220848944756503196108684950744539365082768903019018064666933846128489273107433028919568910168749899734064601733822823630229912810618562653005048808874016438126006666580241536980
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c17 : packedCheck codebook 256 z17 factors [] x17 y17 1471 = true := by decide +kernel
private theorem k17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17 y17 1471 → False := by
  apply packed_sound C codebook 256 z17 factors [] ?_ x17 y17 1471 c17
  intro X Y N hh
  simp at hh
private def x18 : List ℕ := [37,23,19,13,11,7,5]
private def y18 : List ℕ := [43,17,3,31,61]
private def z18 : ℕ := 24072613319260896724993044281855597969782696113300296414169109697796261238892630218304713239454226143902540491771094828928879607349066422552589785191362763314199893606570203929681607569062147196731100813627608020218525110556201204016475161340378289767682008124160106138497287455487781439626659341797864938825751567900888563416782506537952998236279127817149297223473228532097352582625944947650530406038140520750666713409593242611263147062018746638698815145760023568733718530614789172800169645818655368217608133771077683914673948058834955300805075587252235603064128443934322942059169963063770549062920721094782313217777265138322673541965855355775394141714474084189757035207439768148741253640973525591971442873859124764282116738515910647345499672727709710206781812218392045088366793147703828950336361684536956483743829998119402572766644052234910935674390851063149761952485581241167484679636085765378879628329275942382937289640629727140336658596772553936007689740030910431703856336988072488213343958983842859092416286960538372338987889946578799899423432319126446198599137205015824635358667542624631218816158236644862053333817819729320646504432562284462687870151609497241208043785954858801956494920951684622632777577545225621770404987520113207762349343644597050606824337490707002099030105751892487949144212475455026077120088129838742650146476412027597517824160600505280788644104443772349953857233248301550204768004519494001091132184913016580743979886230610352175464188073282013632341114436904438700953686910755277986973047605342963001041588550045906600710096157316924894130979529470221901775671743145618504988770743562927926192991256997650603615848301228223967454160902577789241820276997509810056799821306923215460580800296476288342807569141181070062450755878750611132756372705415584610886561646403585834574876717963470258508270606474369478788244300771454762219594153690374925843520674136205827002141989911956323229059455533746667164900928270601199003207857190595152838713696302886565373216038031906177636470290044327323528033722868401134269381728730322400368898338566589724689783901401174592483833338232659612847300408103059253104618615107089737047946148563268841482504244502685379174834136582152473354718587173495055007250313919775670890659676739519500097935184936974091323181966204642400773735062382665156975986001199831740760274442027014780975249076692983771386057686450553363742011190067878192025169382874007063204945845242734890370300471220156979127019217519154405337712574607850011759219281185868176486318720858680322135922655547652026928866846624722017527633159842557533410443957766665573884330224424705373022217213124732298602162761161562013139195941027344649648095910347062363576253055114874698138305268137206154825972423271724661061688206906418972700631692273790095116236332063762490409743355902574518111420139868412975623402429184013436696399874681345678513289764944410513047722655564193590537290795609494522422088177975340992149178301230905331830792072813053823941644879228083653606922526527565589764837080256842070921479086622304658065907875162128686753503299954014572195842175788994230407880055281608065528324141773845630177751132261756640344943374141873487171370780191626190143882677924276139114163873186991968497816713807026353157101899979859510873184620081133908459661054566672044309359665239484759785842416200408357682537282183738326098211991441556612087692267845556479092936731920779920931705496797580476615541375818207491637059802622381661867901732026412656589485042121321246737138452687230179438601023034051853639798361221797895572015375261220360017779071715126724468384995138955831322035426829934462846584922067182243916385527794635207862688719579933615777894022254437004005778194599268080016021245196383997126038571519623948287313536920995241931892882446528743702653470116487784787917657380337039220817019692479123567148448586109436226448361143999150453444483827311961368175137985720806843186056447813417105309514808087419455066739291446954208773709179869989973870063777282817315139935718068196677118113869039641817416380902146860859541365016048322752264630366378644232791952541751686468487051530909397137461656548373506433477019578702129621426003030068559275368927721887295847525622423390876427927001221129667728214560902270362272629155744534177307160228710169862433503537405807828411087695811258254538217190778201794986439403551496681175125071504149393510466476259401430590205919953294866086933194072776578035215307970170456917466296400140439398604450918115685425848837692477034878035098032353782441463846697817874762941463249611568786009180671801078736235679805755716453034132032676589542683243730534973511158142318626446454323863582729813026879942176752370220500298539715235450459082611712987207217005143545622751533495878718961358583878256054169318880663726143341215361099681334377386074475341629744516723748231114233963323064681624407939749013066697963914727557933304603914116535355823854348511049505299914062727106135863070352837051923006539630438172193871058859892466320002421889142141067339675894473133648846418463030251199214872372191877315781349400143490796864634455586557614458588199154409957302942465218057949427136921462689578759803461966864951060433064297153175784745170929268081049008772212419813761830485371987272234960488227105852815410232405773216751691791794746510200088724882932391216508174581516159126041724772749864250551407598780278675807726379094785419147146102155922823623345789099796965062433313005575430808069760998708865934799444972991527273484339141365021385274285104088076801182133664918376353978348099219603329102586480579947499583126050990856724018108696326050955959035031179751498887858275316557383798515332833879886182875672435984962755066393134091242501941258742177238938012164045365027565894308819031139192582606025830438569092204572077329537925634882516474098844231692173595317784448747598597516141729909222678021621657304051469891981218075221847271519694486260705360420966524485179410465109298360164383302741874803891324728442041660980261271125845780782505621756951647913633193919545538281783949998483493438072062260351200052080394044469389879710937437901762559879529893928195881117240453853529745208915185669506035443952340443650947797356927310203036328649642905718393412135571926536434055418839609051138155312758924167376259173266604716162436894701874362178344775446820148594663209144969266740132501399441772088533778132712258797953396804426051901452430571511318977493779548539642576180732194202470786884757740379059682650918769194033307990309831228025310519000568714325334538339574381625541757333999094706439437696849457686929093787393150871203243352578916153209086800591332888774060313242937653665148109096693719534519323886674945148771237026262356893627726779639540908716073455496387542976171724719783964033839891033731618952406221931442013181311356983888550561812488580227081006024991455021652877995935838939917592706122049720179072419229946893827123088914078150844395592382716210791762280636029310012563546045700843050251908856719966061938416678265071697810485580079351853558686661027498092652493462515533849830026861728023314414547731404737181601547721441192279133086538222718370398922673221319419256623409075590227826358273055332812006411904611595176989303366631379924311326765546605715220840211129442800222587904103165424765984955205270975089724505435360367084526626383608610310806531451070823507278483375814450409925486744048423767375208543799408145328281472189514847112395381401904684193166295171150416827173203356716008241028742505454713735646295531680687365381357918458432863191048134694890708467728048222009553742383650915366488315331339266189225408858165599719434614179730747644872893493728906516649929164490700554066155780088232810875856455428924975829966946796462980676171763398862310485858413889654552829365176276982717523394047680712280547032910716392694870375591479143283284208425709763719089362592930927813990255556593950434362532604546175017173023353672415387639317071615645898918711875500050953476829666667180028372601948013839401555645078672021941882725591519146418736046759572915811942600482143911517109375605971136024585150593675769802904793968833333786168476458616532279039865619729143490348027087889085437276032759409697565668906273706212261827920311842811595058831722649042256563859967159004357827987979611288954058019371947093682868873775941137084528635890919751639369999897277812328240570185393012849676811486697965577088166176002388694198693081846392159166152812315886073975020323309259338708637961638875852868685313827278139360355052167665276846669954350166884954928507365296098527909937255606805978408632829215427929500549192851673162066520258206511563963332874085606484366860663682160959888738551805258850183418886297274579652267030122674819105457990509162364932176523895075354187595504393862446334639142544441670308241011001346148650745729125816299281963214417326021021137047305673937036188726425766287809745749618100678350488376806570913692715737275994121802686229192941780510676831908813302586592023776703754820905342497577864213662764037186905689247654045087696891335324227431586433458931019890470580024356924679180104812413844334881258120803395591282781152734119578593812624433524519106987216335959455561506669315775475196864312893842249853495258867129125220359229178375416142238495808346693958470343475869900808907283136320280516239675365650836080256367226348546240569903900333889174648742024702952693766907558130214253892358812752778275950954756975626815018570833168470739798253485378499688955206239176279648147027938527852314959882987895815422493478493822542027363342378928560172285142879849986722750667178498410074843020420722588457719503706147034781122867062276430594939918593180797181562291826980501039961305565779841635962970268683293203626030387410647811369901858040665868651225201746789295981697958293632702958392794551707199011889330210764872767217674250468739477046439882040162367402166840182724044686723203938072300394280220413740475033852363198071986877490389983517137622998120417649611067104654363728501633405324150664555653696469705845423700518110007397982547134058706372919494300931039648951946506406996435766205669012734546766275917154879113337452694884449954080438739050267425830012015294762873308085857407392074922776411619439560022052082066415907954924076933440459088084810013555736591891329299563344374586317087125457898024997369685955965368396007637688162002213129343077554817369494812552125190147547424040431562949125935176489503547645015749120702431654047227107036613270868080614225795492993392676197592971600485385104558106807189632604621343302118004799169007639720327358178454406163510675602679223175861034442891538349738636077463306920527332419070636002699483597007525123337119518339659437187857865667592539546188252996666009354856222465969573551096563217224269458447108252259380198312537303658740580964388292698419267827205596405576206465366902552348277210655120804661604338612501501187788329688839384771361684889061093734174961644179541578125110683629349549318326179254901192969043360306416215275754143000240428407526604548085547135255777923665604692131404570039772470544830326726355453753026193970755713399241908769687425871717051531343279567654776214165333242542788584318413174314997016487490923149468644956733169522692507826226411728560309911778370525466877368926380955483616645866451947708699285007178416797776620524599647969100383190592459130823620655966154442540394161836751499738431381268766033466215239377316089751227401445321166226179461764814754767142733083561415127418215195494033976954276157858802641918680404936964485496284933499381629035417831908372604102025246434568456409704243548745516549767918577663483994216727008705867671861438877962988313636731531062638653376387839957800880012990834811523141299030425221693460051820860756609655357298745486491781668517071526513316118677427348888000381029591499077640053946760245243363449124824785877514355778868947855475538561745265642649845415813659495954448643392425880597429620230991645055176014220121985408014661249181077040783463841824271623914698483419216745691502099732183286425658709725475215304135794917292649844302757102368350004840767717897122405243438084794662458595946089924586671801172981284128981817230631570152777234520282086358336149571121197872782333395492749576358132785691875478326378627592922711818590692964719697097543055994545106121956018886077382038300587827116673124015878340254442007364218025801692170559134053437194455594325811836748811548548821760619788026393106178300769477216847424571170881812780792284378534432870932084673898891672195234902331935206805683667768168579164310423340157100685498904797657545443168417653916233297865454498813271393044801496014509275928518699083939426708501726415503841561755276862062561287485568647686371941793807255025740903846352308755188564766567999630083544274484395387402865636106679505451071771901541804175745733083711898682554196111644532680686219875732834044747316755714660254400395920223361039096915389883695887900964263251640764299092236760062351495572086070474328666295141511024730081344168548854749705354319145890733712220079925780406693804149198418443486828193570673570575066626847592246633454156063755062856946152666941461324720224215650548550418495932029202405621072408598088998587738008780747046035593175958327655073259597133035995958823942178022945191961005152755891625575309037957063133409721629444677335898849612666485996122956132337514998375465778893680127533909342004917304433684937293074228267597605656244971656748789007621325576704673446295393066152124163698191494921097385856968302173768083052525451383045489347960581946940059656173950777695081766827944777404669899758270556315844812849652991819642489510187369719957199885059559843023668611529518672303055274095648069110169481314145647561874466042133639436130964360462550208042927314360083480188841841940723855183382445140990787222382282579800027008932144552331005382535656032759575058099764528354658264872374163350533200791305294552666072773646758173508695120022147381378176775666737787900320826625518757590874351465423184089997604031892471350780338536637353927338129406983291454636860009943806459129328924363378976425870458392973085341742059560454446723673032620131390925142536421494579217911022671053245786229220686868207915622374189907730104595872239222156775893046301915930792501738782290969370888802725145430615966573213902966909811069565006125684008758137478311706605156519890462380366588632361212330790156406477182166416332085003362142417140936741644120752790358947482835653377939145241442414302892507107881124187760090831080938790351710190654414389042529161244882616932366118328967206754347106826216542614523596932273307294606684961224074528460902271783427109525281889404399703374333848644750878974469261198059272967022101879914376399540813707806835646160207281985365594137637309261777389184367131727840420793495117770241774825552570835224728832082703054063965840429248822365101185235948660180987641667724069593973369238308041241328785145792020022006788703520555685434172000295494535602580606836778054142737680440072019118307268363502687958505325438699977516619922235001167531066544635889333115023690409508648334263251367815142386208627237616135873097886398239521577394528802133754193865562595583841026884398225246370325484497442977890036625285324841725960825863226584017336626566273799427349593738365642081705285177209515756031824256620526772727707589687590533169451512196248198107654034375019079111189891750038080599860812840193511871298376791382276399459145270708844604999500883314036155961612027972021908189016480810062248612200263696687256168723136598248322846799530964917126680880380183448912093913489889932068036102851310800757275509115142774775966905446513835495832101451657841122810612290487165135599899232453620028238075398131401630579393232771234282092351832671375479590012704701168664132686268638426317026672832341695878785496251281635691779622612
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c18 : packedCheck codebook 256 z18 factors [(x17,y17,1471)] x18 y18 47 = true := by decide +kernel
private theorem k18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18 y18 47 → False := by
  apply packed_sound C codebook 256 z18 factors [(x17,y17,1471)] ?_ x18 y18 47 c18
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k17 C
private def x19 : List ℕ := [37,23,19,13,11,7,5]
private def y19 : List ℕ := [17,3,31,61]
private def z19 : ℕ := 863880442590442938024915470716352364529356299625089900308933436279604571487546435612301784360319062588788695460019513692886741623977519173049363603439322956837356022114357126774667101727390367241392179021642971017426055741274723404313679579076237531080083559104033511872656865330171296474026328915075200840267075935683550850671440265026542386262130671960705202352552063318045533382407328930450368430374708540783527782586984045734126090252114311906331257275567515643471673469828132079401881460793349876889243747402082303479889653171562197970415001983298665039869120280654422115074959831053137573987962731507448012877497972608983524199214711873681521274656167826052488488907286453160448358640741880911181644584914230885518822660231685994842590035758287452926998024273730771032678696796440776987075228370793944331583526708513832206853606123852441576424786933247460319131639023821435317141973086004334498318842732023103223284760578797572125166290233513643791680456982208826278951878502615130175214466578882416631318474970236424349314285827839956145190095172999971766976726617211347961145078198261910170909110633962986254124528836161747692968712691989480032645535916642982180474675803796199411721694058957782512417675313207694889662638720053465256693396076667479278966286502342836027066335312256939955014181005698209195245032281277446657809810639488476704459462289857815455139503141571772381131475718110077141675709127727870633624639511483232325853792815557758480071240496375700013306157393845755101520911343620056270466908018595134814168274215100674250684809347924004063033604656548173707876299244312022581625070985547297731338343863783501902908718877309408602589678360046274551476530908548863936562979201116394754550688459198323707409020973804060761884628387754079441931102264007758197836665383890548036665631414820799206802399552164242193199235682932536807567268192167943532773835798019254340780390234556740192422786612269006442759621174412314866454183374772930109484932376013568916308388406048404907348500538356369235252778257837575625883343096506572048391655844211447378253221049280292222460452331499479306644304911687520011978291287778017043065857702356108067226206100244353578554700744603946150924969922071730826743796043994315376828837780679287762063412180385825958595284467868429992399971193995805187852632186602365732529742362159759768649172243903010849023714389244734943272976702600830966172519353843804729874040080849296398459560263498426187963691419648360935480586807544540645284268007580484536384250702879744380722549522978884766063140855713991640961312434656373774968628751432356210580333934743757470138204872970576429971862192103586435626970661570950768842573180860083759858076851391496491825313760245606290923198676343154605259707539993154493227381689296476158144529925642579805984290133465856883526239301401263803048632439075733129578159121353141236042819540057360451406819303608748467381603249816246379106279541395948295545761278733961814625126352220961805195816325161231875674953319463420520392151876896447112875020364409884807171144884443278290273679967546513325840014741707991024616320291243018260568583927919264715349040781752161737319039311380301140742112769627574861534377019408787874420937899924500172777998729055925726245697322691846948507740474121097958916809316214322052372614877360471063432690676081900983586764485859995459907020885139872001455272685184107315476940030931192364701759474944400411576823054540274430052088263408625586300673430226188960417565644577362182681627737427095882636273810981967877456259774735545128453523269500959958513647140991754894414468555569553968962279472138147180641366873363436115607286854033510684637493173739846234440699916631182269571493347438100927070086222908435781135884731318449932741461351188559590142259107033409250139925451204721626127141132250938658114284698425055011238597471623398312832022589128440870200143993045414077752191916235226724869748693335842367000542976309714295659651234941323552571010132659961146895986910395637534970589782296954706549006624211564711974669922917333884400589175995098228533563638686563441680348865929997274732110349921259563541346459546660376791873008207250004728336858481906004875903007456170275518836533098740965568004467446193333095848201242701078184638438926031767169491714951745007699637622663475036029443511631119360068669723666079416478186882465908349643304239299101604419779470567342422432329880688988761226645496927143040144211249364678835944857679000211076528632447556076680548090728298556624662505396015524847645130149299034558198023724007999142184503821841548213028065622639975449083636875733389957116490267248343142879117418127078849726201986357852385666089267318450346120343174331994553550207458659307941209924918699208256857718321776092794976710579157885633482810597906857557973475646216600431479589559757415620501915677155075673746081209817879739945977287433629537133531433440012958348099074090768047440325472827478016252729759162433404844504468940378976955439691267297513297165178022034897564029369246873194042358514456750813840576194595218003033025817127652484669620717289998686195994769065515773752476735443143902723871049317964335350677871300635133912347409402094188945485395208968063103388487083143926842665985055820346444567154496106107899396438472660073818280720895733893751076254284839473601039669852425336086914773940330569245112294256792585362571097325029393985506574607952566200653044675179715349478734144796412141440901572961419728675158989698700693976250776135773858349929233873435060181722786168807671682451655013258445996861108627443780073118240851774699917389555918779908995303776033960431319914267128759765767571358856223483862018835734194940595181975309088724777726831407917482869519874607882975560029162575025566928497787128235805611017797003389073414561052065328490947168095070322313510750830256490148864801363020695279469820268468560494873573624302335902932189120152473397139815520025339351302766034092780977669077271212025254917888094895282990524206487090590772325975060875815607704100372682476840618028555112567398731382540509235656803705607065041358265207894542158182712769366382364261430511381256575432644254505349668344617999215021955899907919801648018278802802974254614380320430779011302329293336167930632741870024802677336992879576551207190007735174530421748555675889230567546918414540973597897257473064968951453901595862809911607013549654647795157822491206429939058767333119555554278525872641720327831833460018851796907319765016217455828521206436978131757518824974112553506824268526690101534908195574659324438296158900779615707391782275620351309338727029814416961646719616970270418033838468682229550476806126306702473671991215245087822732889072522119439828690488190730710433288640137631861704778488819654344980805483847937057713989350946787848622564898998803047980425883496491307621878140046083537248406686265726170961012708783910280735021269264888039753809364009633215378857585836436153474741591364993826407739364953086719508744537485099325620799868092006480549897091566563499028307219611506657128447563719936201703907354724850522842812360062765652749584935678411895552253786514715363963741373083462195374449047326742689562305895969720802269653301986317960281239858354378459949132110305563370346724688689029987325783990624985502811550851753755476671305912012921299138078296523481661608077025218181990892813196554529873172207147516834197551850260478708419836028323789518555001279204475154418820333845870568427609625549164379331947726701415192400176872722516141263773944510940729145695984765171729603155288528185826748926374665740949888655640906529571074448584864616011334518116399344348132665077648674964340860211201119678046694310362680661427585998768929474068861715602921110080074369292757520962237409477860531526853176437875392464565749746864537523925680980081397286442970192697411015621063741634514509701989371202741624746221723973245734792364399925125733960219345063660354493868112033046199742859761644062005685485388522477524118032528725736892081364396346712791673719324178436341627207136998596232908956938148789038044036565250780236227259231558496797105892958419019749854529120881750510351759190853567160934416699772155425186622130602340586483720020886214811274620721795306897258988947472374539306340600111626221183399279399140133396358249967990880489113174263224377728230056360346604734266217523957599428207924027848646479462469549676858950056742496279451039338244911559059584544852924125760281069872943155689865177543087502587492639699477516987931428693775800900702612389630708809229120345815631837319686491084405825344681887407225014197175351074733279534951858696942601641030756922992644542953310581979256869140073092460065904031114559536990045054827162533423810558494512271170121765997206687730959270122228310969547114479346560622643139112697072346555286905996732222024957026224909654495922514396431328985066789032760458856933136319332412369079425187689677251526604749226700341901534815439145597865755589598042527345248414370393600740911166005341311211792917439151260826651160231911170685653811482508305413096467190126904750110465642587712976237340182936376541131176892718896774313284712499207395779356561628303958169392945218097966611530042419923039180467112345515023320763751661437789507772263169981244168791842854389439743537198062833530577437882322948427464256061464876340934195929998883137426382951394642292558940783865942692982359789615073962828163985789065689390353353309960378875946237745790300956932145649448573333577520140316641100170546183347597026311621693458932219639339555367543993902723192864093167640581910663282907777176926089099494525462452784374145331009785555923448611272167158867749526286025855261260189474106524224980523318289828723563282159196060031887192419532903598445469310048632760458864470214297024628675393918990929940442603330417556820777271690446083834472808514209464542184813700427493327974184106983908810260876771853587612786633598992363033155025244737730339493739381527332149239975613639857920103241682505020961398572295285209777997970904327465423773620224541557656315880618197122593663685191046368868183816060061440559938445074389685703236208255850820548217808987276237428875553114709158663327279641667620696387409699482696735026374645321569897048035970834584478430467891993475630272361500575798550830788471059556969884427961783891708256997271512013701476221032854476331864732841628789197266099461948375662001453908556389363856751736523884244
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c19 : packedCheck codebook 256 z19 factors [(x2,y2,733),(x13,y13,5503),(x15,y15,3181),(x16,y16,617),(x18,y18,47)] x19 y19 43 = true := by decide +kernel
private theorem k19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19 y19 43 → False := by
  apply packed_sound C codebook 256 z19 factors [(x2,y2,733),(x13,y13,5503),(x15,y15,3181),(x16,y16,617),(x18,y18,47)] ?_ x19 y19 43 c19
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k2 C
  · exact k13 C
  · exact k15 C
  · exact k16 C
  · exact k18 C
private def x20 : List ℕ := [127,103,47,43,23,19,13,11,7,5]
private def y20 : List ℕ := [37,17,3,31,61]
private def z20 : ℕ := 39759280185598583411591297611523933805974310722875276257486236648405303934866605612911116726258177788784923165972543330211370492245270541358818762117243203832205302028503566027994171975583050411427782973470822951968501414601596495549560356834991437916056696357055431649201159200915563950561193647957141559443559777599497745589019699317844022623500180974466811740043802172887809576819152785508766255054629880487724014347108526940355116994352688005093398459921154295067209563142891112616651289778410744418102475345170253762129156670266659924277277387186750616614220531112512802638461370131712272162741504971701213011367260276530443229677650289575068797333331371714166693886875448487484681621038997351113069590435324844165460036757803369350417523257435704181364307652568792415234412372158727456469917483929075982315395684225528933034331331513052415239183773933744126244385652296791588222820744764513215286574190814778793457667016608838788276853263748292228016046164437884340668142452795202975284492066066688186598569608810946400342253092962129574633129390490091651693340253744559852415661986158377938923671776342642385319825662479572201202074185006284200205740518043356015856265235951265125953278342901235283234389251486943301134830630528746816978280313655073516041445524787873515570290378725045386335582106313820798183168807952937045831396657747426993544062924644919846248278760648810196712098649447898390521587123437520940671492180248444742728938103541557645874745673353327064696098120105891438821999417736562740659035643017684696795399635859887392145382838642516303658470683458055829881297739274579696283272999362261169195430815251825461091133987030375598606654310113607416669420253167532163832701002142885060262956750466218989349694246701142472489712849187719551342721446211043718695151745298993359738329328045543770956924125742224981807770194691508681100055637531011786393622325505628685937329365890906206770585547524800689574297734630395807446711326674284422054640676415543197036143720708421866734946469091307936464260667796059222251613439907028846195874149333022520056586866666454336800673704730478882389551072715171822065958347196664331673042864034140731053851861665892337597049904673501014558368326627502432703968584495910383508884502473308641269422401880540275745230634275467966716249106471257662846502945789455810038547239789442629744283402594524728652485683555746018887327631575607293502811038359361482609759680977815925278226700086185144904440356557426767250316933048455809448637043228436815607383089553841557629280260294957238192854889403363229674788028386125243349710978522124014657661271206625444708217002354538627181289603017439279531833665243567075149482369521776118587412810942033429806805882944292964497561775069047132030523375440424419134162508265149499560132031828074880435910362769295473086311812561960236726505229317683438733656000974883533471787711658493951567179029512595865687709826362253931570558869330764433508935716303848616422046633189107930056091504737226550959938998195633117770131173487856708385248725911845324527651541587761744130093614491547030160456643918961648110545168659802730936899328597892033649520821972848568852672895582954628122399772305337906496168500627713448138720444398071087189343862832956325447789258576009859342524921935569139012128225207807193434818487443388270849809563451791616693833081358576371076247185635721022187839747319076436594943928658310060744521463633730165464307334951279476807413045210192884614600745021367307322405859491519815175637181006489855225657318215241452570395914018941289019372411944591011699415845885501876439323914758346900806363006169167924561066363894031116859758171434246642956717989314793450826990059320962302400990686926419267709334088439976837871063422114764403280496855169316437882602506162134692452644860081603653507566330154165580185148588917165022821690834256094846570592823980331000192403330247966562080013956071989041191946664428215293371312062525074414771689537464984239049867975231303374071642855550790897972052530501516927699669870072901116303762577074483893960923562739860800649856188102278367223427710643903332419431217685774559296243731307957153171640942127699924357204099016080923930363941733761470681919191104975575178428063538069178723874027568889860608043046797896690228213933852600528529634329638269363571524867953727758377994709976947443338379425729287328196965240398800260075678076007101877986595320101025406255969482698398199054766705571301534434527346952387984644181546667097271012793978075089121429289147423628924780172851132756326139444620534556332680318532500635004872094564774574755353633005955146143380215588156018690107630688701700082548009113612454901153235139829164472871932116401919650382181533943089712698508195506363220314608743607804232143459860707795528444855169356684681949786721464935604069194363194391753804840646123899645640809099348591111225301596090438032082859675870694526822675627737435182570031498784829283576079972778870273938242998552730886760408324067799098330902648999388710587293179930895479718936486153863623355359725767051360665418662923723922242608853208227390870184077509965811120760993228445811571655000469556511888190476477129109038339576004065757454985858077163065509414128618040718045097143025361799788294968302456851207990146008870910158001897834427386230261396553275713534869411440216400895009576708639562197473903453410414777608743356877864586115847257679257117229863052719912083646329966840899945820453745985399440978513691445588143919090079256246878274779111093474151308023843690362751510964212139132704651943303804248982178150638842404084386585877706840166501912835922637252097311628378966631006986614612693160971721822684737392386379932617740298012600923498282287783842176313709755659302248892871681230486398318885355060761123386504960252187134356443979595021207478598103293871033390325342639703971851132432075074437584541384109017552187163299551262335022938937863829292166022294423341409750323644848254377796241530117066780263037902105608787037970143533520386941117435548700325536464836888059859652519250638022986472697929451592548296854625286753832029816708895882202013640341750205859287846919504922732368558719739335154115842349525827433171211981593477320628571332532412040868620971631117225761784889454512796745224981559242236542072849517275889953350486027121256680183446704287378489729656667671187255276654626770838390921520273549036463972386256273953050900681376478433854479416659592619590982743762416732185609309575404234572996235238444806670949646591718473101118237260989552423752541632237833631903378327019134659074253779666988187465038618492852088815055216325407050990927771768852829503021322149442813246211424520053386859218894350460333184125782882824611235725882361637197136130632307623661718966123482334096077594626403571979037976066104204450379545725524342307352455157348374945146102934557631182617437151260732299942005480456900181531746645844083344434567580245167893807586457939542804575922037361139963699579317635905753626445839168704089473458275397794614887720660523536078461978034658978389975623881781815754382143475657594447186483746143400429105624334938138414412158052852396964606404517832125566277531886879881939553895548945283179072495408148295798300225026541914855621093185430131269044361007080902997240790128198990836573676131270165320897295166390237101022506422939043545660382688456438661698920446429577359169630353803147994516881762382443369316423269447266384279112119255895583267314567680195692030489124274017959823979878742865373850475717912044126876105672579051136858133265015952103534146445757711792505062059710471310362753529363102837478094402547548820738645724634564002675030664717487814655130330999738595417853496144289063957775087049633720880775373490662736535425562131684336647049917997362186550587488341449151902534977575654984811130571733349474839822854190242482188850049327060049014914168386893858291849342936725609469227675251825449754886450127161955463781384736833791064920882698667167247829557641583879568093275840308319316190165722901958893823020059281501233424236399847203228663443194727924095991890649544001789539281265850764583784563335874889756706030635694151643759398507622637865533757368150752153098832056871198567267477647088442583521064067380047794257207535119190146804786806568648283438990315457672370274457750273492293716403639795031093911510652987230248321044643120972044488645765323597150260683942653824970932450829833291755390492298404615986681863341056805861540908694896501318103719890699114811877162296372563621642900300724062544865266071760222913645526618678525630200989791553904758204687685693108724060892704623281372393486855573653834201655083926077429206389116980829373377438261129534212972570692465064986289242619879960469955920964458898530173972205614144786808896295602511986850491569233385880175023168764334349327959943678801971963553945522632540777629065376069414378497039805895629608545059653849133668911268732899994324064981798033286250427320797636258915501560358439754339084161385394929910900421485831719810308195332337217302584835600963855587223011687940457951042860096156222845936955748461197740976162635514963545425665509040242785661340396336774677850981286603818597100712719192951718431391282686274745084928446448868774639864916230785163466472470855268460678246626607422229375094954580053606027689023738540872799250321603651450094786305911780630400803755410301715064667581712356617501198053306355010338373002706040125253601842883914349994077201097010552830551819252170068366480590646665114044479541994242901435062520607240948799546890895533283610653174306471888811546904346277068476966595514097878554804587268689878691049792566761711545435618732390728956301696607471108579693351147101978531439544116433014975930343703484774113533781662282802373078869368812247443773346415784411817037507748847234524236922307554310250020016469494387387234576157717066743029752651459100882214899265961459121071374981693146085807300177535720421612898832263214536898160404019190676975690220042559412258669553979532989752114861367365916088912755284914871803890609890212371844372130449164090515883900907379757152087682161071097199918594785056662465835378984820023491067387500847434503121699014471593749092672220824131813126016925562914054682295883439697669240374868648490458972142370941252661701574659222053983258782123443356190225466977339184553813966032070848835476231634742040315956553540098728178592444763896085940897043653372305295608920288198005819569031456613688785165164295146699033773010886484786572770650366381360622333076292520011810158199599691397678488419791219367500820326572650577079953111109428072164888949683121810202978753718977382692256114805227265667335197060204149044113037262311971140635127363204022245585626605080433269007476485150909621645741242982697533636303005985969702442820711136921206332595907571860732904295664846668094603791752336670957797445687002120240932183737831355238110158767988078341804984190384716563907363898588741219683438147471610867394607997393248602150592059633411748654215326951368418987835864606046082737523178504270109940885575328265250817252818676393041949727564846203295243224648455746020081634514069957589896874234792996226898158768761066608861412020834249812020588653341036417439040023069680725328203738029778325076706320227972292575282145991083426825712218021340577527460142702844545458904490369603172863240147211631954583354891578723223810841974889511344401730006455705847335216403741435993063228061032539604677806609265041821626710646153483044319794994893375324721893756887366628613776021059166683202910572204574951546489876476400041491874171443079825988030049219789966299195642712830900390390016647159137958156249462539650311190198613262420521883581232976997788944183460895021650406749362446502604218108436003829685238593681960629360692845436964647979974975530822949437076965149761057060883741162807819107490031019393308202347784245799734063341190394476313531504237269361864688592541105265651557282488739074282811026004355390262443237067010308890166230074207283052479108110280180172107100726740155071662031362413934779261370517750649387768390137581816151856769462226703024421189772480530284611024172385996846444296789702898505007349834835374668565497864185473608481293219804653326317178733425150158269031771787495430543831075696186492776079070034786338489633070582394668509346535202126035100863068564758273258071829148981493438752660578814390247250793091173154855634739136143216898474488307610166459400297151364590066927471182827504110743446184290324498122700173111157609216968963060843017248347389855962792221859217312136169902013718960497041961514619339052036722584868620278076129901757685248239061646483188711767389597934070406727380709363517773023803789130496999732108988859774428706846285935650763978979545502738226149270722533588
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c20 : packedCheck codebook 256 z20 factors [] x20 y20 151 = true := by decide +kernel
private theorem k20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20 y20 151 → False := by
  apply packed_sound C codebook 256 z20 factors [] ?_ x20 y20 151 c20
  intro X Y N hh
  simp at hh
private def x21 : List ℕ := [13,11,7,5]
private def y21 : List ℕ := [3,31,61]
private def z21 : ℕ := 164175601387980561536678084410721963679053978698945710719727561275689822608859127845423425698648592630280933837935066261365001023478419102583680006820895779065645095393568488012587353020499746863348075238751579980596395359369589963507458997589664148607469986656947092348648173111791401217688921362160431749877885190392802227010868570847962849120621939363992473348940014877821883191916589802049155825346956075679699497080210980629727933921320001901234436087606784613335118394106440629961751627320592683478679306462269195006798658362896917743952422800404462945078260828947638574836819276392416292455943001955688738753643748118065543094898581738844992127683382830752984981568109058157776772299801221214525532085899347165573370117777649270580139215828301902835098192264306602968013464246721208027683324014251424769743848858652835348596039737882564092522372152291521033578411996025440591956740089738287508238560453801896224373001465734619411857177676949415255228328653152230857654555166039200339964789926252870143477129260166783186523596339663062295840501475692663350216788985687817442495503246403186964392539262708955940768722589590763279574296883729372418194680831806440770804477266660001649550872855633028372403021592932884925346525009279775333574961118767956583638626873989820861466882230557100682814784359419736469055973151897804999238707492070101239316208493275448759973610087431971129246331203962619150057671477143825577087404671254432784825635240141772422075488055319467732444810931322641859107857326270860828436229966666698975523592385467964117607619175038449802288600307437339797077572466109277105123880663828263682294635899203207739078508328317135018162781718029629335601896225725966939957442675356161724628272213761001727475616924977040499740837550107308836858693196608759760382878781775334117731888380344417953593268421977036344531912228703161431899539719869804381154578731099140956154606359831460075202881944290596198747110994331602756470640638901999097552539438357611082911911755854186171258433731776457081919856533813197352411534349749319602589852171437709869530019365375433051738808869102807144697816518315469536711808099508197592864434221541735797476293352653569126212035347568575180113181789358405902245001204247748101516923840861844907238248572113284181793366682729761953839916641932576783438451817336868766973228190351359308823159859480996648601404422206787341271736913948800015932843151578331053760562842789160817060281917721998722382316685798231018027573595880096929307924713061047855234816653860535874530945624148963620448660677259130151688258811001157532903843467381281767989533148541462183872461459717169073162981481828814021449232788143455009683430694425995204112029386696404174861575945694102216333215012805970073820928951894886567761824835308299750700607356487875404150026843911134938475258642072610097460878052064729080552723071194178818768941355005502659039815174459993219816715348135400888197661362401333282227975791105722705275016659256339792744636755787031427625917662234353423295854937001016259575007793077293732840773035653966993598323886235382916188649906892178578683658271524566953059109676939638623989503784337427570069471349318170514102038136361499986331090291393375763605385446346639184721843320913347589212683294762961971339063874666481935970052906290021759516731049536978225577697401527811271192389327170181360619479095078206907307665000516202133985894495995437169134557959009694476579693842886440062277774844989430884414432257979022555400342855665349982253765716165314407522970466092072239260037370287183191564921649567615066771493087766640486006051809377342880648594520130883352420402329252908444581686093779209650507747427212675899169904000952506439049149873860214856635145275922591417162807885166665531050897060756783421727395662313561163563917044549469468112906856650006933056682122641205733133448612473107035309411910708709838930619826129136656305870655714809890944981631304373957773195669887880735393227210251729818518028321295748241472871795042070345971087064374025672691389543783571365292802536573335141811104461931458206233999851404366852627149022393358724292778352768433234910593917791373861313331630932517963757075532938858580456951601346353588703029365450644068709267298951006538726201394104548320992660024741119682205943162898080825030103410210892722571551347872079890985822263994124981200393633874257250573078384183740679288197652939011942268834587880521959147934170504059422049852017718500252068736521796931416416691908024835228943366376573702917007481329503095302988153213429186044330077200897722207449367108864155942690989628587187534698709865114993938021167168460785965229026307921932729111784932966994871359197482242340909153293565665233233901494056981372587355335227850463313769351218293528020492400838543208443348779398647534002107146025472455866894144559653618058334046294543930332472179459745475154388441323385743025155468655948230621381354399016058771161543591624651705476509462892807004041203168960423141469846143620069687399061435744840152098048685622287025613040214679536467883834043808710750812264176793907007317652874443188367032350649824677892450317865098535779865841832412099160888145926393709891838638721033510814483169375757642471968048366704599077365333612784784658291472895011089741738717622628816331834430871013212118510191743581358993413465395442224208900661154747197090038362428059532037711798350443496349349131107334519685274797559496343714425019483063275147560592218551124943618293433870040255083839069215508608359286435325150229941346311275832417518296529616186683899325835716984686491112405701797047335511319941763407575167172543724207486905503745575728491772062711620480902922262817994570112121321660798248262296922913083751237693091867712828954712443538462616259833338195878432716714799025026444710830799084776716812455963924284695652634184697865294392875404714258683860198762355079400033024509320536853968480008777554111986803132951979916736224433239829656100371058024360451286066492378137495705172428796587493094119359898101545792139928368840618436707283102959927493937264570804324416461946367589881635535326583183773122482090595566350729229154061467127228399984259636797313703211097931616850546648891442428281804777782202731112485155920183504015774905370214836943175543724827378061922863459056434862302622446804153569991557936127902707630923543886361498939771190474824883588663851015756006987898589642797032203385297732375426449409436217410171667763226952819136459084134434660938149204187580595942711772088265652887821754572017969692548375971804334126004593569788347300055774934444306930067991070851809433171838699131800785362910822425555937204011984545786665595785081840203414981928691657897332690385512185216456226018141348879188818296126085433329485930591954640755629704183087208191388869607410959212492452298972170343607320506207433844943095738249164718025767058784634723935306320243070295931761006239502358381996171036796568603602748773402975264350352573567506576528155291985389946916170968519189910883661100683707881272959524659725007808896708085076843610342720574294232548488341901062360545579642908063959432362328635580510304931252804541960696414284089262378774450945100672307431657911577005502679595966387220629049897961443650478643608493780831470042286828701365682101278696442950025976496353878377406686970403180139003559995443321916206708937010094409568437155895029635203152494335917271311369987108730861507959055424059849322124609904670629128573459650989583475760544981506458953003358874992543791155074019691127939054801816045154447402658733349629119379575771457525037056540655930751897475123885074366024500016479685576388226217046152497029144469238916960223106295695629091178910882308776674151384438597436826450536691911779076858002006046063719022852339713719288060706009453287805298986013158040834544681642347279383750986250145423420826213214030556675123065560802662135667571225205005338124206775928510811429235837523032264313620287529485346944559959625778795597549188022028528291226604947343109090204667585855629303222043438134430167843069935007518385581138814498260343187442292221728040039133695842864926793981899384303664744466303715266748280668931969018510986964407527500935272043657729270453571442115000812751479132817427146696035985008013266971408713400167033185863991959505176374501582625837599852711131285053518048516431289646407986408640616510982437513615922970495188287809112713338174313473738024785771814916529654432358589394677972518148580796821530171154500737622129329879051008163981850685399928381569338763496096881802902204231079739448862678453823112685175627738907117507622744443172004209070342289236197775606933272803082020845352571514556164235536389769173570443595615162834651130341258194599360643359249784267077104151294499418260926404563572423242324014449349323312486480378097103690155720913883708221588423931913914420916950989809190577221923246743884318752229993888610933957123200779775368497357995868632926003237364774024663902810410201380167167433243477346965167018274450342170752875053060909709358818528921827388241501030628129548010526335973699845921016000857674336331072761082459797047727663674100473130790817694228060797887446524788152539325596392289463748897768598637488093329461543184137344229349426092499986480191362016158719926122065516029231068498001858601092969702452178233035097518521199753759343928521262240994523858308407003661339525838167373338114974053981951763843212943011266930840279701756446375463501066073046261476851600774082053573018555426589789530844324223156177885911264349492702525505724667675909376723496342524044815954980046244871509502746581559163280135932373524067055261356093247470009609478731097553253538354222698878218274959012477284242157549998911344635405672461916997679614118833191437284771816880366647339405568621567183025976991502347159421343332235817667496471149128165189685611616124312176957391014172419093382929004811045172903397795406640548607169509201052476685291781081593537626812055414602050506239615703591526032734370263069159162146257586192727470621722305768142123322990019611740126092892670903636678353889101856498809354236625926144712031866638783553779965728440273268146583016504219500540483861830755403961295787289082508358438412120350224771095548019542077382289275656957452983447439101947751119508568432542752864595591105070480398940719497002788113680853575059321903017725119267620904547568719998540457620294860751221666140520862652354828326399808009745068440263951919101344915051881924940064126964765931991798249530837931839673662738579112260371102031951811352257794287147621051192402132116955247579062709248913151506323537910289977627506475603762015387074832004253732578591950226004720035064081023087345241028911128791774285911237935254748138522272017474945584248316368830357373639964171118405692370496899860804921748829598637857672323135316277309411697912551684832066392944369893905090678392002234580950729983959707519871873436049083469134653159006868815900812691331681818583234440179653322720722120418342874885722608236947302160901960117404028298561947225292480947907381248376177570872013678294236010997829891261474276396216621245319225799992705979649133759897906580229025278244452199652924368460788396658529371737272013859995626805634869073295040708862470042186530551972449050129029529211421476465085574857805972811331605703750460821813328898699254988539947747802535416082919695744344070648169459893902560681956808632594055952787287389004448053970221942716288161882812682117017874708662001909615155014273287655852050234527423790922356800578716329921467523088828043712326723176257718600161492
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c21 : packedCheck codebook 256 z21 factors [(x0,y0,103),(x19,y19,43),(x20,y20,151)] x21 y21 17 = true := by decide +kernel
private theorem k21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21 y21 17 → False := by
  apply packed_sound C codebook 256 z21 factors [(x0,y0,103),(x19,y19,43),(x20,y20,151)] ?_ x21 y21 17 c21
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k0 C
  · exact k19 C
  · exact k20 C
private def x22 : List ℕ := []
private def y22 : List ℕ := [3,31,61]
private def z22 : ℕ := 22794708373702487283971465936765089935811091396800227657764080188435544567894223389802765104051243485822704565953260805858690833969923063952345591237484485597721078154467664307001451588089434434994505541880663111417595474407485859592565040524851945402618198782890541885326059160129271090723184708674447607267708278662816002119926555501527142998599537761697116528508494857183004490341948111992188937809147184181078916388956514372185732172164579899380383500833028852005870750968271295313998610242713192829389924859749888572544276110704752912628166875096354347344455104032651668395788654917250242672304488957111768366168369336636539783520956517557168152532841573979468996536980711004933770734345499400495300271799057337854939959741407291379659593141173257173594152801414291173124258553935987723601460377035182442556264900790531621525966386371870646469673113195648245633583762365780699882052800289599106651904700152078721588734695346489633838314685280333143536726153674205183357725118683772621262820805424303437371721612300785835867178455000304886568554035231073376462598867924746853734320768190842910818787770
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c22 : packedCheck codebook 256 z22 factors [(x21,y21,17)] x22 y22 3 = true := by decide +kernel
private theorem k22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22 y22 3 → False := by
  apply packed_sound C codebook 256 z22 factors [(x21,y21,17)] ?_ x22 y22 3 c22
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k21 C
theorem root_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P [] [3,31,61] 3 → False := k22 C
end G18

namespace Erdos1052Sole3FiveOddCertificate
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3,31,61] : List ℕ), y ∉ P) : False := by
  apply G18.root_kill C
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
end Erdos1052Sole3FiveOddCertificate


/-!
Cancellation/context wrapper for sole repeated odd prime 3^5 and odd a.
The fixed chain {31,61} cancels to ratio243/128. The binary seed consumes
one factor of3; the virtual kernel is2^(a-7)*81, leaving budget4.
The search and source framework credit @adammcarter, @aroth01 and @gregplumbly.
-/

namespace Erdos1052ThreeFiveOddCancellation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

def fixedPrimes : Finset ℕ := {31, 61}

theorem fixed_forced {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) :
    fixedPrimes ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 5) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by simp) 61 h61 (by norm_num)
  simp [fixedPrimes, Finset.insert_subset_iff, h31, h61]

theorem fixed_cancel {a : ℕ} {P : Finset ℕ}
    (hW : fixedPrimes ⊆ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 128 * ∏ p ∈ P \ fixedPrimes, (p + 1) =
      2 ^ a * 243 * ∏ p ∈ P \ fixedPrimes, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at E
  have hnum : (∏ p ∈ fixedPrimes, (p + 1)) = 1984 := by decide
  have hden : (∏ p ∈ fixedPrimes, p) = 1891 := by decide
  rw [hnum, hden, pow_succ] at E
  nlinarith only [E]

theorem residual_normalize {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha7 : 7 ≤ a)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, a = 7 + d ∧ 2 ^ a + 1 = 3 * t ∧
      t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 81) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha7
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, had, ht, ?_⟩
  rw [ht, had, pow_add] at E
  norm_num only [show (2 : ℕ) ^ 7 = 128 by norm_num] at E
  nlinarith only [E]

theorem residual_facts {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha7 : 7 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ Q)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, had, ht, Et⟩ := residual_normalize ha ha7 E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 81 → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h3
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc3 : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow (show c ∣ 3 ^ 4 by simpa using h3))
      simp [hc3]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 81) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hQ hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    exact S1 c hc hc2 (by simp [hc2, hc3]) p hp hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact S3 c hc hc2 (by simp [hc2, hc3]) p hp p' hp' hd hd'
  · intro c hc hc2 hc3 p hp
    exact S6 c hc hc2 (by simp [hc2, hc3]) p hp
  · intro hd
    have hh : 3 ^ 5 ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et] at hh
    have h3rhs : 3 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 3 ^ 4 * 3 ∣ 3 ^ 4 * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3 ^ 4)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h32 | h3prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h32)
      omega
    · obtain ⟨q, hqQ, h3q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp h3prod
      have hqeq : 3 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h3q
      subst q
      exact h3 hqQ

theorem residual_excluded {P : Finset ℕ} (h3 : 3 ∉ P) :
    ∀ y ∈ ([3, 31, 61] : List ℕ), y ∉ P \ fixedPrimes := by
  intro y hy hmem
  obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact h3 hyP
  all_goals exact hyW (by simp [fixedPrimes])

/-- Context wrapper for the complete finite certificate. Concatenate this file
after Sole3FiveOddCertificateUnchecked.lean for checking. -/
theorem excluded_branch {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 1) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) : False := by
  have hW := fixed_forced ha hP E
  let Q := P \ fixedPrimes
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have EQ : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q := fixed_cancel hW E
  obtain ⟨s1, s3, s6, led⟩ := residual_facts ha (by omega : 7 ≤ a) hQ h3Q EQ
  have E256 : (2 ^ a + 1) * 256 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 243 * ∏ q ∈ Q, q := by
    rw [pow_succ]
    nlinarith only [EQ]
  have C : Erdos1052Sole3FiveOddCertificate.Ctx Q a :=
    { hP := hQ, E := E256, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  exact Erdos1052Sole3FiveOddCertificate.forest_contradiction C (residual_excluded h3)

end Erdos1052ThreeFiveOddCancellation

/-
Append after the certificate and cancellation helpers, with canonical import:
OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

Exact registered target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.
The three supplementary exponent sieves are unnecessary for the contradiction.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hS he hm ha _ _ _ => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hnlarge : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  norm_num only [show (3 : ℕ) ^ 5 = 243 by norm_num,
    show (1 : ℕ) + 243 = 244 by norm_num] at E
  have h3not : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    simp
  exact (Erdos1052ThreeFiveOddCancellation.excluded_branch ha
    (by omega : 128 ≤ padicValNat 2 n) hP h3not E).elim
