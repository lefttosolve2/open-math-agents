import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R4
import Mathlib

/- Reconstruction of natural power roots from chosen p-adic branches. -/

namespace BealLayers.RootGluing

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

abbrev Branches := (p : Nat.Primes) → ℤ_[p.val]

def modulus (L : List Nat.Primes) (k : Nat.Primes → ℕ) : ℕ :=
  (L.map fun p => p.val ^ k p).prod

private theorem prime_powers_pairwise (L : List Nat.Primes) (hL : L.Nodup)
    (k : Nat.Primes → ℕ) :
    L.Pairwise (fun p q => (p.val ^ k p).Coprime (q.val ^ k q)) := by
  apply hL.pairwise_of_forall_ne
  intro p _ q _ hpq
  exact ((Nat.coprime_primes p.property q.property).mpr
    (fun e => hpq (Subtype.ext e))).pow (k p) (k q)

private noncomputable def residue (z : Branches) (k : Nat.Primes → ℕ) (p : Nat.Primes) : ℕ :=
  (PadicInt.toZModPow (k p) (z p)).val

/-- The least nonnegative CRT representative for the chosen local roots
at independently assigned prime-power precisions. -/
noncomputable def representative (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) : ℕ :=
  (Nat.chineseRemainderOfList (residue z k) (fun p => p.val ^ k p) L
    (prime_powers_pairwise L hL k)).val

theorem representative_spec (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) :
    representative L hL z k < modulus L k ∧
    ∀ p ∈ L, ((representative L hL z k : ℕ) : ZMod (p.val ^ k p)) =
      PadicInt.toZModPow (k p) (z p) := by
  constructor
  · exact Nat.chineseRemainderOfList_lt_prod _ _ _ _ fun p _ => pow_ne_zero _ p.property.ne_zero
  · intro p hp
    have e := (Nat.chineseRemainderOfList (residue z k) (fun q => q.val ^ k q) L
        (prime_powers_pairwise L hL k)).prop p hp
    calc
      _ = ((residue z k p : ℕ) : ZMod (p.val ^ k p)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
      _ = _ := ZMod.natCast_zmod_val _

/-- The full product divides the exact integer error of the reconstructed root. -/
theorem modulus_dvd_power_error (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r : ℕ}
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val])) :
    (modulus L k : ℤ) ∣ (N : ℤ) - (representative L hL z k : ℤ)^r := by
  have congruence : (representative L hL z k)^r ≡ N [MOD modulus L k] := by
    apply (Nat.modEq_list_map_prod_iff (s := fun p : Nat.Primes => p.val ^ k p)
      (prime_powers_pairwise L hL k)).mpr
    intro p hp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, (representative_spec L hL z k).2 p hp,
      ← map_pow, roots p hp, map_natCast]
  exact_mod_cast Nat.modEq_iff_dvd.mp congruence

/-- An Archimedean error smaller than the CRT modulus turns the finite
precisions into a unique positive natural root. -/
theorem crt_height_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val]))
    (gap : |(N : ℤ) - (representative L hL z k : ℤ)^r| < (modulus L k : ℤ)) :
    (representative L hL z k)^r = N ∧ ∃! c : ℕ, 0 < c ∧ c^r = N := by
  have zero := Int.eq_zero_of_abs_lt_dvd (modulus_dvd_power_error L hL z k roots) gap
  have e : (representative L hL z k)^r = N := by
    exact_mod_cast (sub_eq_zero.mp zero).symm
  refine ⟨e, representative L hL z k, ⟨?_, e⟩, ?_⟩
  · by_contra! h
    have hz : representative L hL z k = 0 := by omega
    rw [hz, zero_pow hr.ne'] at e
    omega
  · intro c hc
    exact Nat.pow_left_injective hr.ne' (hc.2.trans e.symm)

def agreesAt (S : Set Nat.Primes) (z : Branches) (b n : ℕ) : Prop :=
  ∀ p ∈ S, PadicInt.toZModPow n (z p) = PadicInt.toZModPow n (b : ℤ_[p.val])

private theorem agreesAt_mono {S : Set Nat.Primes} {z : Branches} {b n m : ℕ}
    (h : m ≤ n) (hn : agreesAt S z b n) : agreesAt S z b m := by
  intro p hp
  have e := congrArg (ZMod.cast : ZMod (p.val ^ n) → ZMod (p.val ^ m)) (hn p hp)
  simpa only [PadicInt.cast_toZModPow m n h] using e

/-- Bounded representatives at every precision are equivalent to one natural
number realizing all the chosen p-adic branches exactly. -/
theorem bounded_approximants_iff (S : Set Nat.Primes) (z : Branches) (B : ℕ) :
    (∀ n : ℕ, ∃ b ≤ B, agreesAt S z b n) ↔
      ∃ b ≤ B, ∀ p ∈ S, z p = (b : ℤ_[p.val]) := by
  classical
  constructor
  · intro H
    by_contra none
    have excludes (b : Fin (B+1)) : ∃ n, ¬ agreesAt S z b.val n := by
      by_contra! all
      apply none
      refine ⟨b.val, by omega, fun p hp => PadicInt.ext_of_toZModPow.mp ?_⟩
      exact fun n => all n p hp
    choose n hn using excludes
    let maxN := Finset.univ.sup n
    obtain ⟨b, hb, hmax⟩ := H maxN
    let t : Fin (B+1) := ⟨b, by omega⟩
    exact hn t (agreesAt_mono (Finset.le_sup (s := Finset.univ) (f := n)
      (Finset.mem_univ t)) hmax)
  · rintro ⟨b, hb, h⟩ n
    exact ⟨b, hb, fun p hp => congrArg (PadicInt.toZModPow n) (h p hp)⟩

private theorem representative_smallest (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {b : ℕ}
    (hmatch : ∀ p ∈ L, PadicInt.toZModPow (k p) (z p) = (b : ZMod (p.val ^ k p))) :
    representative L hL z k ≤ b := by
  have all : b ≡ representative L hL z k [MOD modulus L k] := by
    apply (Nat.modEq_list_map_prod_iff (s := fun p : Nat.Primes => p.val ^ k p)
      (prime_powers_pairwise L hL k)).mpr
    intro p hp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    exact ((representative_spec L hL z k).2 p hp |>.trans (hmatch p hp)).symm
  have eq : b % modulus L k = representative L hL z k % modulus L k := all
  rw [Nat.mod_eq_of_lt (representative_spec L hL z k).1] at eq
  rw [← eq]
  exact Nat.mod_le _ _

/-- Once the derivative is nonzero at the selected precision, the residue
of an integral power root distinguishes its exact p-adic branch. -/
theorem local_branch_of_derivative {p : ℕ} [Fact p.Prime] (k : ℕ)
    {z : ℤ_[p]} {b N r : ℕ} (zp : z^r = (N : ℤ_[p])) (bp : b^r = N)
    (res : PadicInt.toZModPow k z = (b : ZMod (p^k)))
    (sep : ¬ p^k ∣ r*b^(r-1)) : z = (b : ℤ_[p]) := by
  let D := r*b^(r-1)
  have size : (p : ℝ)^(-(k : ℤ)) < ‖(D : ℤ_[p])‖ := by
    apply lt_of_not_ge
    intro h
    apply sep
    have hd := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (k := (D : ℤ)) (n := k)).mp
      (by simpa only [Int.cast_natCast] using h)
    exact_mod_cast hd
  have distance : ‖z - (b : ℤ_[p])‖ ≤ (p : ℝ)^(-(k : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, res, sub_self]
  let F : Polynomial ℤ_[p] := Polynomial.X^r - Polynomial.C (N : ℤ_[p])
  have root (x : ℤ_[p]) : F.aeval x = x^r-(N : ℤ_[p]) := by simp [F]
  have db : F.derivative.aeval (b : ℤ_[p]) = (D : ℤ_[p]) := by
    simp [F, D, Polynomial.derivative_X_pow]
  have rb : F.aeval (b : ℤ_[p]) = 0 := by
    rw [root, ← Nat.cast_pow, bp, sub_self]
  have normD : 0 < ‖(D : ℤ_[p])‖ := (norm_nonneg _).trans_lt (distance.trans_lt size)
  obtain ⟨w, _, _, _, unique⟩ := hensels_lemma (F := F) (a := (b : ℤ_[p]))
    (by rw [rb, norm_zero, db]; exact sq_pos_of_pos normD)
  exact (unique z (by rw [root, zp, sub_self]) (by rw [db]; exact distance.trans_lt size)).trans
    (unique _ rb (by rw [sub_self, norm_zero, db]; exact normD)).symm

/-- With one sufficiently large collection of prime-power precisions, checking
the size of the *computed* CRT representative decides whether all the given
local roots are the same natural power root of height at most H. -/
theorem finite_exact_branch_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r H : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val]))
    (outsize : N < modulus L k) (boxsize : H^r < modulus L k)
    (separate : ∀ p ∈ L, r*H^(r-1) < p.val^(k p)) :
    representative L hL z k ≤ H ↔
      ∃ b ≤ H, b^r = N ∧ ∀ p ∈ L, z p = (b : ℤ_[p.val]) := by
  constructor
  · intro inside
    let c := representative L hL z k
    have cp : c^r < modulus L k := (Nat.pow_le_pow_left inside r).trans_lt boxsize
    have g : |(N : ℤ) - (c : ℤ)^r| < (modulus L k : ℤ) := by
      have h1 : (N : ℤ) < (modulus L k : ℤ) := by exact_mod_cast outsize
      have h2 : (c : ℤ)^r < (modulus L k : ℤ) := by exact_mod_cast cp
      have h3 : 0 ≤ (c : ℤ)^r := by positivity
      rw [abs_lt]
      omega
    have e : c^r = N := (crt_height_gluing L hL z k hN hr roots g).1
    have hc : 0 < c := by
      by_contra! h
      have hz : c = 0 := by omega
      rw [hz, zero_pow hr.ne'] at e
      omega
    refine ⟨c, inside, e, ?_⟩
    intro p hp
    apply local_branch_of_derivative (k p) (roots p hp) e ((representative_spec L hL z k).2 p hp).symm
    exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hr (pow_pos hc _))
      ((Nat.mul_le_mul_left r (Nat.pow_le_pow_left inside _)).trans_lt (separate p hp))
  · rintro ⟨b, hb, _, branches⟩
    apply (representative_smallest L hL z k (b := b) ?_).trans hb
    intro p hp
    rw [branches p hp, map_natCast]

/-- A sufficient number of base-p digits, computed from integer input alone. -/
def separatingPrecision (N r H : ℕ) (p : Nat.Primes) : ℕ :=
  Nat.log p.val (max N (max (H^r) (r*H^(r-1)))) + 1

theorem logarithmic_branch_test (L : List Nat.Primes) (nonempty : L ≠ [])
    (hL : L.Nodup) (z : Branches) {N r H : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val])) :
    representative L hL z (separatingPrecision N r H) ≤ H ↔
      ∃ b ≤ H, b^r = N ∧ ∀ p ∈ L, z p = (b : ℤ_[p.val]) := by
  let k := separatingPrecision N r H
  let T := max N (max (H^r) (r*H^(r-1)))
  have digits (p : Nat.Primes) : T < p.val ^ k p :=
    Nat.lt_pow_succ_log_self p.property.one_lt T
  have total : T < modulus L k := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil L nonempty
    apply (digits p).trans_le
    apply List.single_le_prod ?_ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.one_le_pow _ _ q.property.pos
  exact finite_exact_branch_gluing L hL z k hN hr roots
    ((le_max_left ..).trans_lt total)
    (((le_max_left ..).trans (le_max_right ..)).trans_lt total)
    (fun p _ => ((le_max_right ..).trans (le_max_right ..)).trans_lt (digits p))

/-- Even for an actual integer power, the plus branch at one place and the
minus branch at another cannot be the same signed integer when a is positive. -/
theorem mixed_sign_branches (p q : Nat.Primes) {a : ℕ} (ha : 0 < a) (d : ℕ) :
    (a : ℤ_[p.val])^(2*d) = ((a^(2*d) : ℕ) : ℤ_[p.val]) ∧
    (-(a : ℤ_[q.val]))^(2*d) = ((a^(2*d) : ℕ) : ℤ_[q.val]) ∧
    ¬ ∃ c : ℤ, (c : ℤ_[p.val]) = (a : ℤ_[p.val]) ∧
      (c : ℤ_[q.val]) = -(a : ℤ_[q.val]) := by
  refine ⟨by push_cast; rfl, ?_, ?_⟩
  · push_cast
    simp [pow_mul]
  · rintro ⟨c, hp, hq⟩
    have plus : c = (a : ℤ) := by exact_mod_cast hp
    have minus : c = -(a : ℤ) := by
      apply Int.cast_injective (α := ℤ_[q.val])
      simpa only [Int.cast_neg, Int.cast_natCast] using hq
    omega

end BealLayers.RootGluing

/- Exact roots-of-unity ambiguity for powers in the p-adic integers. -/
namespace BealLayers.RootGluing

variable {p : ℕ} [hp : Fact p.Prime]

private theorem reduction_close (x y : ℤ_[p]) :
    PadicInt.toZMod x = PadicInt.toZMod y ↔ ‖x-y‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, map_sub, sub_eq_zero]

/-- Simple finite-field roots of 1 lift with their specified residue. -/
theorem lift_residue_unity {d : ℕ} (primeToP : ¬p ∣ d) (u : (ZMod p)ˣ) (ud : u^d=1) :
    ∃ z : ℤ_[p], z^d=1 ∧ PadicInt.toZMod z=(u : ZMod p) := by
  let a : ℤ_[p] := (u.val.val : ℕ)
  have red : PadicInt.toZMod a = (u : ZMod p) := by
    dsimp [a]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have vpow : (u : ZMod p)^d=1 := congrArg Units.val ud
  have fa : ‖a^d-1‖<1 := (reduction_close _ _).mp (by rw [map_pow,red,vpow,map_one])
  have au : ‖a‖=1 := by
    have pos := PadicInt.norm_le_one a
    by_contra h
    have small : ‖a-0‖<1 := by simpa using lt_of_le_of_ne pos h
    have zero := (reduction_close _ _).mpr small
    rw [red,map_zero] at zero
    exact u.ne_zero zero
  let F : Polynomial ℤ_[p] := Polynomial.X^d - 1
  have ev (x : ℤ_[p]) : F.aeval x = x^d-1 := by simp [F]
  have der : ‖F.derivative.aeval a‖=1 := by
    simp [F, Polynomial.derivative_X_pow, norm_mul, norm_pow, au,
      PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr primeToP)]
  obtain ⟨z, eq, dist, _, _⟩ := hensels_lemma (F:=F) (a:=a)
    (by simpa only [der,ev,one_pow] using fa)
  exact ⟨z,sub_eq_zero.mp ((ev z).symm.trans eq),
    ((reduction_close _ _).mpr (by simpa only [der] using dist)).trans red⟩

/-- Every divisor d of p−1 is realized as the exact order of a p-adic unit. -/
theorem exists_padic_exact_order {d : ℕ} (divides : d ∣ p-1) : ∃ z : ℤ_[p], orderOf z=d := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out] at hg
  have pos : 0<p-1 := by have := hp.out.two_le; omega
  let a := (p-1)/d
  have da : a ∣ p-1 := ⟨d, (Nat.div_mul_cancel divides).symm⟩
  have ap : 0<a := Nat.div_pos (Nat.le_of_dvd pos divides) (Nat.pos_of_dvd_of_pos divides pos)
  let u := g^a
  have hu : orderOf u=d := by
    rw [show u=g^a from rfl,orderOf_pow_of_dvd ap.ne' (hg ▸ da),hg]
    exact Nat.div_div_self divides pos.ne'
  have dp : ¬p∣d := by
    intro pd
    have h := pd.trans divides
    have := Nat.le_of_dvd pos h
    omega
  obtain ⟨z,zd,rz⟩ := lift_residue_unity dp u (hu ▸ pow_orderOf_eq_one u)
  refine ⟨z, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one zd) ?_⟩
  rw [←hu]
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val,Units.val_one,←rz,←map_pow,pow_orderOf_eq_one,map_one]

private theorem principal_prime_torsion {q : ℕ} (qp : q.Prime)
    (allowed : p≠2 ∨ q≠2) {z : ℤ_[p]} (red : PadicInt.toZMod z=1) (eq : z^q=1) : z=1 := by
  by_contra neq
  have hxy : (p : ℤ_[p]) ∣ z-1 :=
    (PadicInt.norm_lt_one_iff_dvd _).mp ((reduction_close _ _).mp (by simpa using red))
  have pr : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have hx : ¬ (p : ℤ_[p]) ∣ z := by
    intro hd
    exact pr.not_dvd_one (by simpa using (dvd_sub hd hxy))
  have geom : (∑ i ∈ Finset.range q, z^i*(1 : ℤ_[p])^(q-1-i))=0 := by
    apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range q,z^i*(1 : ℤ_[p])^(q-1-i))*(z-1)=0 by
      rw [geom_sum₂_mul,eq,one_pow,sub_self])).resolve_right
    exact sub_ne_zero.mpr neq
  by_cases ep : q=p
  · subst q
    have odd : Odd p := hp.out.odd_of_ne_two (allowed.elim id id)
    have h := emultiplicity_geom_sum₂_eq_one pr odd hxy hx
    rw [geom] at h
    simpa using h
  · have nd : ¬ (p : ℤ_[p]) ∣ (q : ℤ_[p]) := by
      intro hd
      have dvd : p∣q := PadicInt.norm_natCast_lt_one_iff.mp ((PadicInt.norm_lt_one_iff_dvd _).mpr hd)
      exact ep (((Nat.prime_dvd_prime_iff_eq hp.out qp).mp dvd).symm)
    have h := not_dvd_geom_sum₂ pr hxy hx nd
    exact h (geom ▸ dvd_zero _)

private theorem principal_torsion {r : ℕ} (hr : 0<r) (allowed : p≠2 ∨ Odd r)
    {z : ℤ_[p]} (red : PadicInt.toZMod z=1) (eq : z^r=1) : z=1 := by
  induction r using Nat.strong_induction_on generalizing z with
  | h r ih =>
    by_cases one : r=1
    · simpa [one] using eq
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨d, e⟩ := qd
    have dp : 0<d := Nat.pos_of_dvd_of_pos (show d∣r from ⟨q,e.trans (mul_comm ..)⟩) hr
    have small : d<r := by rw [e]; nlinarith [qp.two_le]
    have aq : p≠2 ∨ q≠2 := allowed.imp_right (fun odd hq => odd.not_two_dvd_nat ⟨d,by simpa [hq] using e⟩)
    have ad : p≠2 ∨ Odd d := allowed.imp_right (fun odd =>
      (Nat.odd_mul.mp (e ▸ odd)).2)
    have zd : (z^d)^q=1 := by rw [←pow_mul,mul_comm,←e,eq]
    have lift := principal_prime_torsion qp aq (z:=z^d) (by rw [map_pow,red,one_pow]) zd
    exact ih d small dp ad red lift

/-- Classification of the ambiguity of an r-th root of unity. -/
theorem padic_unity_iff {r : ℕ} (hr : 0<r) :
    (∀ z : ℤ_[p], z^r=1 → z=1) ↔ r.Coprime (p-1) ∧ (p≠2 ∨ Odd r) := by
  constructor
  · intro H
    constructor
    · change r.gcd (p-1)=1
      obtain ⟨z,zo⟩ := exists_padic_exact_order (p:=p) (Nat.gcd_dvd_right r (p-1))
      obtain ⟨t,ht⟩ := Nat.gcd_dvd_left r (p-1)
      have eq : z^r=1 := by conv_lhs => rw [ht,←zo,pow_mul,pow_orderOf_eq_one,one_pow]
      exact zo ▸ orderOf_eq_one_iff.mpr (H z eq)
    · by_cases e : Odd r
      · exact Or.inr e
      · obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp e
        have eq : (-1 : ℤ_[p])^r=1 := by rw [ht,←two_mul,pow_mul]; norm_num
        have bad := H (-1) eq
        have : (-1:ℤ)=1 := by exact_mod_cast bad
        omega
  · rintro ⟨co, allowed⟩ z eq
    have rz := congrArg (PadicInt.toZMod (p:=p)) eq
    rw [map_pow,map_one] at rz
    have nz : PadicInt.toZMod z≠0 := by intro h; rw [h,zero_pow hr.ne'] at rz; exact zero_ne_one rz
    have red := (pow_eq_one_iff_of_coprime co).mp ⟨rz,ZMod.pow_card_sub_one_eq_one nz⟩
    exact principal_torsion hr allowed red eq

/-- The power map is injective on the full ring (including roots of nonunit
targets) precisely when its kernel of roots of unity is trivial. -/
theorem padic_power_injective_iff {r : ℕ} (hr : 0<r) :
    Function.Injective (fun x : ℤ_[p] => x^r) ↔ r.Coprime (p-1) ∧ (p≠2 ∨ Odd r) := by
  constructor
  · intro inj
    apply (padic_unity_iff hr).mp
    intro z hz
    exact inj (by simpa only [one_pow] using hz)
  · intro marks x y eq
    change x^r=y^r at eq
    by_cases zero : y=0
    · rw [zero,zero_pow hr.ne'] at eq
      rw [zero]
      by_contra h
      exact pow_ne_zero r h eq
    have yn : (y : ℚ_[p])≠0 := by
      intro h
      apply zero
      exact Subtype.ext h
    have powers : (x : ℚ_[p])^r=(y : ℚ_[p])^r := by
      exact congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) eq
    have normeq : ‖(x : ℚ_[p])‖ = ‖(y : ℚ_[p])‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hr.ne').mp
      simpa only [norm_pow] using congrArg norm powers
    let u : ℤ_[p] := ⟨(x : ℚ_[p])/(y : ℚ_[p]), by rw [norm_div,normeq,div_self (norm_ne_zero_iff.mpr yn)]⟩
    have ur : u^r=1 := by
      apply Subtype.ext
      change ((x : ℚ_[p])/(y : ℚ_[p]))^r=1
      rw [div_pow, powers, div_self (pow_ne_zero _ yn)]
    have unity := (padic_unity_iff hr).mpr marks u ur
    have ratio : (x : ℚ_[p])/(y : ℚ_[p])=1 := congrArg Subtype.val unity
    exact Subtype.ext ((div_eq_one_iff_eq yn).mp ratio)

end BealLayers.RootGluing

namespace BealLayers.RootGluing

variable {p : ℕ} [hp : Fact p.Prime]

/-- Reduction on the roots of unity is injective at depth one, except
that the dyadic sign for an even exponent requires depth two. -/
theorem root_of_unity_eq_one_of_digit {r k : ℕ} (hr : 0<r) (hk : 1≤k)
    (dyadic : p=2 → Even r → 2≤k) {z : ℤ_[p]}
    (eq : z^r=1) (red : PadicInt.toZModPow k z=1) : z=1 := by
  induction r using Nat.strong_induction_on generalizing z with
  | h r ih =>
    by_cases one : r=1
    · simpa [one] using eq
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨d,fac⟩ := qd
    have dp : 0<d := Nat.pos_of_dvd_of_pos (show d∣r from ⟨q,fac.trans (mul_comm ..)⟩) hr
    have small : d<r := by rw [fac]; nlinarith [qp.two_le]
    let u := z^d
    have ur : u^q=1 := by dsimp only [u]; rw [←pow_mul,mul_comm,←fac,eq]
    have ud : PadicInt.toZModPow k u=1 := by simp [u,red]
    have done : u=1 := by
      by_cases same : q=p
      · subst q
        by_cases two : p=2
        · have depth := dyadic two (by rw [fac,two]; exact even_two_mul d)
          have roots : u=1 ∨ u= -1 := by
            apply sq_eq_one_iff.mp
            simpa [two] using ur
          rcases roots with yes|neg
          · exact yes
          · rw [neg,map_neg,map_one] at ud
            have dvd := (ZMod.natCast_eq_zero_iff 2 (p^k)).mp (by
              norm_num; linear_combination -ud)
            have upper := Nat.le_of_dvd (by decide : 0<2) dvd
            have lower := Nat.pow_le_pow_right (by decide : 0<2) depth
            rw [two] at upper
            omega
        · apply (padic_unity_iff hp.out.pos).mpr ⟨?_,Or.inl two⟩ u ur
          apply hp.out.coprime_iff_not_dvd.mpr
          intro dv
          have ge := hp.out.two_le
          have bd : p≤p-1 := Nat.le_of_dvd (by omega) dv
          omega
      · have sep : ¬p^k∣q*1^(q-1) := by
          simpa using (fun h : p^k∣q => same (((Nat.prime_dvd_prime_iff_eq hp.out qp).mp
            ((dvd_pow_self p (by omega : k≠0)).trans h)).symm))
        exact local_branch_of_derivative k (by simpa using ur : u^q=((1:ℕ):ℤ_[p]))
          (by simp : (1:ℕ)^q=1) (by simpa using ud) sep
    exact ih d small dp (fun atTwo ed => dyadic atTwo (fac ▸ ed.mul_left q)) done red

private theorem residue_iff_divides {k : ℕ} (z : ℤ_[p]) (b : ℕ) :
    PadicInt.toZModPow k z=(b:ZMod (p^k)) ↔ (p:ℤ_[p])^k∣z-(b:ℤ_[p]) := by
  rw [←Ideal.mem_span_singleton,←PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero]

/-- Knowing the integer root, its local valuation plus one normalized digit
selects its branch. Two normalized digits suffice in the even dyadic case. -/
theorem branch_iff_normalized_digit {b N r k : ℕ} (hr : 0<r) (hb : 0<b) {z : ℤ_[p]}
    (zp : z^r=(N:ℤ_[p])) (bp : b^r=N)
    (digits : b.factorization p + (if p=2 ∧ Even r then 2 else 1) ≤ k) :
    z=(b:ℤ_[p]) ↔ PadicInt.toZModPow k z=(b:ZMod (p^k)) := by
  constructor
  · rintro rfl; exact map_natCast _ _
  intro res
  let e := b.factorization p
  let s := k-e
  have sk : 1 ≤ s := by dsimp only [s,e]; split at digits <;> omega
  have dy : p=2 → Even r → 2 ≤ s := by
    intro two ev
    rw [if_pos ⟨two,ev⟩] at digits
    dsimp only [s,e]; omega
  have es : e+s=k := by dsimp only [s,e]; split at digits <;> omega
  have bn : (b:ℤ_[p])≠0 := by exact_mod_cast hb.ne'
  let B := PadicInt.unitCoeff bn
  have orderB : (b:ℤ_[p]).valuation=e := by
    apply Int.ofNat_inj.mp
    rw [←PadicInt.valuation_coe,PadicInt.coe_natCast,Padic.valuation_natCast,
      show e=b.factorization p from rfl,Nat.factorization_def b hp.out]
  have bfac : (b:ℤ_[p])=(B:ℤ_[p])*(p:ℤ_[p])^e := by
    simpa only [B,orderB] using PadicInt.unitCoeff_spec bn
  obtain ⟨t,zt⟩ := (residue_iff_divides z b).mp res
  rw [←es,pow_add] at zt
  let y := (B⁻¹:ℤ_[p]ˣ)*t
  let u : ℤ_[p] := 1+(p:ℤ_[p])^s*y
  have mult : z=u*(b:ℤ_[p]) := by
    have inv : ((B⁻¹:ℤ_[p]ˣ):ℤ_[p])*(B:ℤ_[p])=1 := B.inv_mul
    calc z = (b:ℤ_[p])+(p:ℤ_[p])^e*(p:ℤ_[p])^s*t := by linear_combination zt
         _ = u*(b:ℤ_[p]) := by
           rw [bfac,show u=1+(p:ℤ_[p])^s*y from rfl,add_mul,one_mul]
           dsimp only [y]
           linear_combination -((p:ℤ_[p])^e*(p:ℤ_[p])^s*t)*inv
  have up : u^r=1 := by
    apply mul_right_cancel₀ (pow_ne_zero r bn)
    rw [one_mul,←mul_pow,←mult,zp,←Nat.cast_pow,bp]
  have reduce : PadicInt.toZModPow s u=1 := by
    simpa only [Nat.cast_one] using (residue_iff_divides (k:=s) u 1).mpr ⟨y,by simp [u]⟩
  rw [root_of_unity_eq_one_of_digit hr sk dy up reduce,one_mul] at mult
  exact mult

/-- Least residue precision that distinguishes a known positive integer
root from all other local roots of the same positive power. -/
def optimalBranchDepth (p b r : ℕ) : ℕ :=
  if r.Coprime (p-1) ∧ (p≠2 ∨ Odd r) then 0
  else b.factorization p + (if p=2 ∧ Even r then 2 else 1)

private theorem base_pow_dvd (b p : ℕ) [Fact p.Prime] :
    (p:ℤ_[p])^(b.factorization p)∣(b:ℤ_[p]) := by
  obtain ⟨a,eq⟩ := Nat.ordProj_dvd b p
  exact ⟨(a:ℤ_[p]),by exact_mod_cast eq⟩

/-- Below the least separating precision a different exact root has the
same residue. The dyadic collision is already witnessed by the sign pair. -/
theorem branch_collision_below_optimal {b N r k : ℕ} (hr : 0<r) (hb : 0<b) (bp : b^r=N)
    (low : k<optimalBranchDepth p b r) :
    ∃ z : ℤ_[p], z^r=(N:ℤ_[p]) ∧ PadicInt.toZModPow k z=(b:ZMod (p^k)) ∧ z≠(b:ℤ_[p]) := by
  have bn : (b:ℤ_[p])≠0 := by exact_mod_cast hb.ne'
  have bpz : (b:ℤ_[p])^r=(N:ℤ_[p]) := by rw [←Nat.cast_pow,bp]
  unfold optimalBranchDepth at low
  split at low
  · omega
  rename_i amb
  by_cases exceptional : p=2 ∧ Even r
  · rw [if_pos exceptional] at low
    refine ⟨-(b:ℤ_[p]),(exceptional.2.neg_pow _).trans bpz,?_,?_⟩
    · apply (residue_iff_divides _ _).mpr
      apply (pow_dvd_pow (p:ℤ_[p]) (show k≤b.factorization p+1 by omega)).trans
      obtain ⟨a,ha⟩ := base_pow_dvd b p
      refine ⟨-a,?_⟩
      rw [pow_succ,ha]
      have cast : (p:ℤ_[p])=2 := by exact_mod_cast exceptional.1
      linear_combination ((p:ℤ_[p])^(b.factorization p)*a)*cast
    · intro eq
      exact mul_ne_zero (two_ne_zero : (2:ℤ_[p])≠0) bn
        (show (2:ℤ_[p])*(b:ℤ_[p])=0 by linear_combination -eq)
  · rw [if_neg exceptional] at low
    have no := mt (padic_unity_iff (p:=p) hr).mp amb
    push Not at no
    obtain ⟨t,tp,nt⟩ := no
    refine ⟨t*(b:ℤ_[p]),by rw [mul_pow,tp,one_mul,bpz],?_,?_⟩
    · apply (residue_iff_divides _ _).mpr
      have bd := (pow_dvd_pow (p:ℤ_[p]) (show k≤b.factorization p by omega)).trans
        (base_pow_dvd b p)
      exact dvd_sub (dvd_mul_of_dvd_right bd _) bd
    · intro eq
      apply nt
      exact mul_right_cancel₀ bn (eq.trans (one_mul _).symm)

/-- The threshold is both sufficient for every exact local branch and
necessary. In particular it equals zero at every injective place. -/
theorem optimal_branch_depth_iff {b N r k : ℕ} (hr : 0<r) (hb : 0<b) (bp : b^r=N) :
    optimalBranchDepth p b r≤k ↔
      ∀ z : ℤ_[p], z^r=(N:ℤ_[p]) → PadicInt.toZModPow k z=(b:ZMod (p^k)) → z=(b:ℤ_[p]) := by
  constructor
  · intro depth z zp res
    unfold optimalBranchDepth at depth
    split at depth
    · rename_i injective
      apply (padic_power_injective_iff hr).mpr injective
      simpa only [←Nat.cast_pow,bp] using zp
    · exact (branch_iff_normalized_digit hr hb zp bp depth).mpr res
  · intro test
    by_contra! low
    obtain ⟨z,zp,res,ne⟩ := branch_collision_below_optimal hr hb bp low
    exact ne (test z zp res)

end BealLayers.RootGluing

/- Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- One digit beyond the order of the output determines the exact order of any
integer representative of a local power root. -/
theorem multiplicity_of_root_congruence {N p r x : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hx : x^r ≡ N [MOD p^(N.factorization p + 1)]) :
    N.factorization p = r * x.factorization p := by
  let e := N.factorization p
  have cut : ¬ p^(e+1) ∣ x^r := fun dv => Nat.pow_succ_factorization_not_dvd hN.ne' hp ((hx.dvd_iff dvd_rfl).mp dv)
  have xnz : x^r ≠ 0 := fun hz => cut (hz ▸ dvd_zero _)
  have low : e ≤ (x^r).factorization p :=
    (hp.pow_dvd_iff_le_factorization xnz).mp ((hx.dvd_iff (pow_dvd_pow p (Nat.le_succ e))).mpr
      ((hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl))
  have high : ¬ e+1 ≤ (x^r).factorization p :=
    fun h => cut ((hp.pow_dvd_iff_le_factorization xnz).mpr h)
  have eq : e = (x^r).factorization p := by omega
  simpa only [e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using eq

theorem power_iff_precision_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors,
       ∃ x : ℕ, x^r ≡ N [MOD p^(N.factorization p + 1)] := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    exact ⟨c, Nat.ModEq.refl _⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    obtain ⟨x,hx⟩ := roots p hp
    exact ⟨x.factorization p, multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩

/-- At every lower precision the zero residue passes, even at a prime whose
order rules out an integer root. -/
theorem zero_root_below_output_order {N p r k : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hr : 0 < r) (hk : k ≤ N.factorization p) : 0^r ≡ N [MOD p^k] := by
  rw [zero_pow hr.ne']
  exact ((hp.pow_dvd_iff_le_factorization hN.ne').mpr hk).zero_modEq_nat

theorem nonpower_has_precision_witness {N r : ℕ} (hN : 0 < N) (no : ¬∃ c : ℕ, N = c^r) :
    ∃ p ∈ N.primeFactors, ¬ r ∣ N.factorization p ∧
      ∀ x : ℕ, ¬ x^r ≡ N [MOD p^(N.factorization p+1)] := by
  have hm := mt (power_iff_factorization hN).2 no
  push_neg at hm
  obtain ⟨p,hp,mark⟩ := hm
  exact ⟨p,hp,mark,fun x hx => mark ⟨x.factorization p,
    multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.RootGluing

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The least depth for a prescribed local branch, computed from the
target and exponent before an ordinary root is known. -/
def outputBranchDepth (q N r : ℕ) : ℕ :=
  if r.Coprime (q-1) ∧ (q≠2 ∨ Odd r) then 0
  else N.factorization q / r + (if q=2 ∧ Even r then 2 else 1)

private theorem depth_at_power {q b N r : ℕ} (hr : 0<r) (bp : b^r=N) :
    outputBranchDepth q N r=optimalBranchDepth q b r := by
  have val : N.factorization q=r*b.factorization q := by
    rw [←bp,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  simp only [outputBranchDepth,optimalBranchDepth,val,Nat.mul_div_cancel_left _ hr]

/-- At a power, each smaller depth admits an indistinguishable different
exact local branch; at this depth every matching exact branch is the integer. -/
theorem optimal_output_branch_depth_iff {q b N r k : ℕ} [Fact q.Prime]
    (hr : 0<r) (hb : 0<b) (bp : b^r=N) :
    outputBranchDepth q N r≤k ↔ ∀ z : ℤ_[q], z^r=(N:ℤ_[q]) →
      PadicInt.toZModPow k z=(b:ZMod (q^k)) → z=(b:ℤ_[q]) := by
  rw [depth_at_power hr bp]
  exact optimal_branch_depth_iff hr hb bp

/-- Finite congruences on the prime support determine the unique positive
integer root. A prescribed family on any set of primes matches it exactly
when every member passes its least universally separating depth. -/
theorem sharp_support_branch_gluing {N r : ℕ} (np : 0<N) (rp : 0<r)
    (support : ∀ q∈N.primeFactors, ∃ x : ℕ, x^r≡N [MOD q^(N.factorization q+1)])
    (S : Set Nat.Primes) (z : Branches) (roots : ∀ q∈S, (z q)^r=(N:ℤ_[q.val])) :
    ∃! b : ℕ, 0<b ∧ b^r=N ∧
      ((∀ q∈S, z q=(b:ℤ_[q.val])) ↔ ∀ q∈S,
       PadicInt.toZModPow (outputBranchDepth q.val N r) (z q)=(b:ZMod (q.val^outputBranchDepth q.val N r))) := by
  obtain ⟨b,eq⟩ := (LocalGlobal.power_iff_precision_roots np).mpr support
  have bp : 0<b := by by_contra! low; rw [Nat.le_zero.mp low,zero_pow rp.ne'] at eq; omega
  refine ⟨b,⟨bp,eq.symm,?_,?_⟩,fun a h => Nat.pow_left_injective rp.ne' (h.2.1.trans eq)⟩
  · intro common q hq
    rw [common q hq,map_natCast]
  · intro tests q hq
    exact (optimal_output_branch_depth_iff rp bp eq.symm).mp le_rfl (z q) (roots q hq) (tests q hq)

/-- The height gap certifies the ordinary root, and the sharp, target-based
precision at each prime certifies the chosen branches simultaneously. -/
theorem sharp_crt_branch_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r : ℕ} (np : 0<N) (rp : 0<r)
    (roots : ∀ q∈L, (z q)^r=(N:ℤ_[q.val]))
    (gap : |(N:ℤ)-(representative L hL z k:ℤ)^r|<(modulus L k:ℤ))
    (depth : ∀ q∈L, outputBranchDepth q.val N r≤k q) :
    (representative L hL z k)^r=N ∧ ∀ q∈L, z q=(representative L hL z k:ℤ_[q.val]) := by
  have eq := (crt_height_gluing L hL z k np rp roots gap).1
  have bp : 0<representative L hL z k := by
    by_contra! low
    rw [Nat.le_zero.mp low,zero_pow rp.ne'] at eq
    omega
  exact ⟨eq,fun q hq => (optimal_output_branch_depth_iff rp bp eq).mp
    (depth q hq) _ (roots q hq) ((representative_spec L hL z k).2 q hq).symm⟩

/-- A finite family has a common ordinary root of the prescribed height
exactly when its least CRT representative fits the height bound. -/
theorem sharp_crt_bounded_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r H : ℕ} (np : 0<N) (rp : 0<r)
    (roots : ∀ q∈L, (z q)^r=(N:ℤ_[q.val]))
    (out : N < modulus L k) (box : H^r < modulus L k)
    (depth : ∀ q∈L, outputBranchDepth q.val N r≤k q) :
    representative L hL z k≤H ↔ ∃ b≤H, b^r=N ∧ ∀ q∈L, z q=(b:ℤ_[q.val]) := by
  let a := representative L hL z k
  obtain ⟨small,spec⟩ := representative_spec L hL z k
  constructor
  · intro fit
    have high : (a:ℤ)^r<(modulus L k:ℤ) := by exact_mod_cast (Nat.pow_le_pow_left fit r).trans_lt box
    have highN : (N:ℤ)<(modulus L k:ℤ) := by exact_mod_cast out
    have low : 0≤(a:ℤ)^r := by positivity
    have gap : |(N:ℤ)-(a:ℤ)^r|<(modulus L k:ℤ) := by rw [abs_lt]; omega
    exact ⟨a,fit,sharp_crt_branch_gluing L hL z k np rp roots gap depth⟩
  · rintro ⟨b,bh,_,eq⟩
    have pw : L.Pairwise (fun p q : Nat.Primes => (p.val^k p).Coprime (q.val^k q)) :=
      hL.pairwise_of_forall_ne fun p _ q _ ne =>
        ((Nat.coprime_primes p.property q.property).mpr (fun h => ne (Subtype.ext h))).pow _ _
    have rem : b≡a [MOD modulus L k] := by
      apply (Nat.modEq_list_map_prod_iff (s:=fun p : Nat.Primes => p.val^k p) pw).mpr
      intro q hq
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [eq q hq,map_natCast] using (spec q hq).symm
    change b%modulus L k = a%modulus L k at rem
    have sm : a < modulus L k := small
    rw [Nat.mod_eq_of_lt sm] at rem
    change a≤H
    rw [←rem]
    exact (Nat.mod_le b _).trans bh

end BealLayers.RootGluing

namespace BealLayers.RootGluing

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Even knowing the prescribed residues at every other place cannot
compensate for a missing distinguishing digit at one place. -/
theorem exact_family_depth_iff (S : Set Nat.Primes) (k : Nat.Primes → ℕ)
    {N b r : ℕ} (rp : 0<r) (bp : 0<b) (eq : b^r=N) :
    (∀ q∈S, outputBranchDepth q.val N r≤k q) ↔
      ∀ z : Branches, (∀ q∈S, (z q)^r=(N:ℤ_[q.val])) →
        (∀ q∈S, PadicInt.toZModPow (k q) (z q)=(b:ZMod (q.val^k q))) →
        ∀ q∈S, z q=(b:ℤ_[q.val]) := by
  classical
  constructor
  · intro depths z roots digits q hq
    exact (optimal_output_branch_depth_iff rp bp eq).mp (depths q hq) _ (roots q hq) (digits q hq)
  · intro glue q hq
    apply (optimal_output_branch_depth_iff rp bp eq).mpr
    intro w root digit
    let z : Branches := Function.update (fun t : Nat.Primes => (b:ℤ_[t.val])) q w
    have roots (t : Nat.Primes) (_ : t∈S) : (z t)^r=(N:ℤ_[t.val]) := by
      by_cases same : t=q
      · subst t; simpa only [z,Function.update_self] using root
      · simp only [z,Function.update_of_ne same,←Nat.cast_pow,eq]
    have digits (t : Nat.Primes) (_ : t∈S) : PadicInt.toZModPow (k t) (z t)=(b:ZMod (t.val^k t)) := by
      by_cases same : t=q
      · subst t; simpa only [z,Function.update_self] using digit
      · simp only [z,Function.update_of_ne same,map_natCast]
    simpa only [z,Function.update_self] using glue z roots digits q hq

end BealLayers.RootGluing

namespace BealLayers.RootGluing

/-- Mixed signs at two and three for the sixth power of twelve give
the least CRT representative 84, with no common signed integer branch. -/
theorem mixed_sixth_power_twelve :
    let P : Nat.Primes := ⟨2,by decide⟩
    let Q : Nat.Primes := ⟨3,by decide⟩
    let z : Branches := fun p => if p.val=2 then -12 else 12
    let k : Nat.Primes → ℕ := fun p => if p.val=2 then 4 else 2
    (-12:ℤ_[2])^6=((12^6:ℕ):ℤ_[2]) ∧ (12:ℤ_[3])^6=((12^6:ℕ):ℤ_[3]) ∧
    optimalBranchDepth 2 12 6=4 ∧ optimalBranchDepth 3 12 6=2 ∧
    PadicInt.toZModPow 3 (-12:ℤ_[2])=PadicInt.toZModPow 3 (12:ℤ_[2]) ∧
    modulus [P,Q] k=144 ∧ representative [P,Q] (by decide) z k=84 ∧
    ¬∃ c : ℤ, (c:ℤ_[2])= -12 ∧ (c:ℤ_[3])=12 := by
  dsimp only
  let P : Nat.Primes := ⟨2,by decide⟩
  let Q : Nat.Primes := ⟨3,by decide⟩
  let z : Branches := fun p => if p.val=2 then -12 else 12
  let k : Nat.Primes → ℕ := fun p => if p.val=2 then 4 else 2
  let c := representative [P,Q] (by decide) z k
  have sz : c<144 := (representative_spec [P,Q] (by decide) z k).1
  have at2 := (representative_spec [P,Q] (by decide) z k).2 P (by simp)
  have at3 := (representative_spec [P,Q] (by decide) z k).2 Q (by simp)
  change (c:ZMod 16)=PadicInt.toZModPow 4 (-12:ℤ_[2]) at at2
  change (c:ZMod 9)=PadicInt.toZModPow 2 (12:ℤ_[3]) at at3
  have m2 : c≡84 [MOD 16] := (ZMod.natCast_eq_natCast_iff ..).mp <|
    at2.trans (by rw [map_neg,map_ofNat]; decide)
  have m3 : c≡84 [MOD 9] := (ZMod.natCast_eq_natCast_iff ..).mp <|
    at3.trans (by rw [map_ofNat]; decide)
  have crt : c≡84 [MOD 144] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (16:ℕ).Coprime 9)).mp ⟨m2,m3⟩
  change c%144=84%144 at crt
  have out : c=84 := by simpa only [Nat.mod_eq_of_lt sz,show 84%144=84 from rfl] using crt
  have ord (q t : ℕ) (qq : q.Prime) (hit : q^t∣12) (miss : ¬q^(t+1)∣12) :
      Nat.factorization 12 q=t := by
    have low := (qq.pow_dvd_iff_le_factorization (by decide : 12≠0)).mp hit
    have high := mt (qq.pow_dvd_iff_le_factorization (by decide : 12≠0)).mpr miss
    omega
  refine ⟨by norm_num,by norm_num,?_,?_,?_,rfl,out,?_⟩
  · rw [optimalBranchDepth,if_neg (by decide),if_pos (by decide),
        ord 2 2 Nat.prime_two (by decide) (by decide)]
  · rw [optimalBranchDepth,if_neg (by decide),if_neg (by decide),
        ord 3 1 Nat.prime_three (by decide) (by decide)]
  · rw [map_neg,map_ofNat]; decide
  · rintro ⟨w,h2,h3⟩
    have neg : w= -12 := Int.cast_injective (α:=ℤ_[2]) (by simpa using h2)
    have pos : w=12 := Int.cast_injective (α:=ℤ_[3]) (by simpa using h3)
    omega

end BealLayers.RootGluing

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R4.H1 := by
  classical
  intro N r np rp
  dsimp only
  by_cases power : ∃ b:ℕ, N=b^r
  · right
    obtain ⟨b,bp⟩ := power
    have hb : 0<b := by
      by_contra! h
      rw [Nat.le_zero.mp h,zero_pow rp.ne'] at bp
      omega
    have root : Nat.nthRoot r N=b := by rw [bp,Nat.nthRoot_pow rp.ne']
    rw [root]
    refine ⟨hb,bp.symm,?_,?_⟩
    · intro q hq k
      exact BealLayers.RootGluing.optimal_output_branch_depth_iff rp hb bp.symm
    · exact fun S k => BealLayers.RootGluing.exact_family_depth_iff S k rp hb bp.symm
  · left
    obtain ⟨q,hit,miss,fin⟩ := BealLayers.LocalGlobal.nonpower_has_precision_witness np power
    refine ⟨q,hit,miss,fun k hk => BealLayers.LocalGlobal.zero_root_below_output_order np
      (Nat.prime_of_mem_primeFactors hit) rp hk,fin,?_⟩
    rintro hq ⟨z,hz⟩
    exact miss ⟨z.valuation,BealLayers.LocalGlobal.multiplicity_of_local_root hz⟩
