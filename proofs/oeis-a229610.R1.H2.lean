import OMAReductions.R_oeis_a229610_R1

open OMA.S_oeis_a229610 OMA.R_oeis_a229610_R1

namespace PrimePath

/-- Base-16 exponentiation, reducing modulo the candidate prime after each digit. -/
private def modPow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e =>
    let v := modPow m a k (e / 16)
    (v ^ 16 * a ^ (e % 16)) % m

private theorem cast_modPow (m a k e : ℕ) (he : e < 16 ^ k) :
    (modPow m a k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, modPow]
  | succ k ih =>
    have h : e / 16 < 16 ^ k := by rw [pow_succ] at he; omega
    simp only [modPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ h, ← pow_mul, ← pow_add]
    congr 1
    omega

/-- The index records the product, while the list records its prime divisors. -/
private inductive Factors : ℕ → List ℕ → Prop
  | one : Factors 1 []
  | mul {q n qs} (e : ℕ) (hq : Nat.Prime q) (hs : Factors n qs) :
      Factors (q ^ e * n) (q :: qs)

private theorem Factors.contains {n qs} (hs : Factors n qs) {r : ℕ}
    (hr : r.Prime) (hd : r ∣ n) : r ∈ qs := by
  induction hs with
  | one => exact (hr.not_dvd_one hd).elim
  | mul e hq hs ih =>
    rcases hr.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)))
    · exact List.mem_cons.mpr (.inr (ih h))

private theorem digit_bound (e : ℕ) : e < 16 ^ (e.log2 / 4 + 1) := by
  calc
    e < 2 ^ (e.log2 + 1) := Nat.lt_log2_self
    _ ≤ 2 ^ (4 * (e.log2 / 4 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul]; rfl

private def residue (p a e : ℕ) := modPow p a (e.log2 / 4 + 1) e % p

private theorem residue_eq_one (p a e : ℕ) :
    residue p a e = 1 % p ↔ (a : ZMod p) ^ e = 1 := by
  rw [← cast_modPow p a (e.log2 / 4 + 1) e (digit_bound e), ← Nat.cast_one (R := ZMod p)]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).symm

private theorem certify (p a : ℕ) {n qs} (hs : Factors n qs) (hn : n = p - 1)
    (hfull : residue p a (p - 1) = 1 % p)
    (hproper : qs.all (fun q => residue p a ((p - 1) / q) != 1 % p) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) ((residue_eq_one ..).mp hfull)
  intro q hq hd
  have hm := hs.contains hq (hn.symm ▸ hd)
  exact fun h => (bne_iff_ne.mp (List.all_eq_true.mp hproper q hm)) ((residue_eq_one ..).mpr h)

private def eligible (ss : List ℕ) (q : ℕ) : Prop :=
  q.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, q ≠ step^[k] s

private noncomputable def pick (ss : List ℕ) := sInf {q | eligible ss q}

private theorem pick_eq {ss q} (hq : eligible ss q) (hl : ∀ p, eligible ss p → q ≤ p) :
    pick ss = q :=
  le_antisymm (csInf_le' (s := {p | eligible ss p}) hq)
    (le_csInf ⟨q, hq⟩ fun p hp => hl p hp)

private theorem avoids {q s : ℕ} (h0 : q ≠ s) (h1 : q ≠ step s) (h2 : q < 9 * s) :
    ∀ k : ℕ, q ≠ step^[k] s := by
  have grow (x n : ℕ) : x ≤ step^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := (step_mem (step^[n] x)).2
      omega
  intro k
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | k + 2 =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have := grow (step (step s)) k
    have := (step_mem s).2
    have := (step_mem (step s)).2
    omega

private theorem pick0 : pick [] = 2 :=
  pick_eq ⟨Nat.prime_two, by simp⟩ fun _ hp => hp.1.two_le

private theorem pick1 : pick [2] = 3 := by
  apply pick_eq
  · refine ⟨Nat.prime_three, ?_⟩
    intro s hs
    obtain rfl : s = 2 := by simpa using hs
    exact avoids (by decide) (by have := (step_mem 2).2; omega) (by decide)
  · intro p hp
    have h := hp.1.two_le
    have ne : p ≠ 2 := hp.2 2 (by simp) 0
    omega

private theorem pick2 : pick [2, 3] = 5 := by
  apply pick_eq
  · refine ⟨by decide, ?_⟩
    intro s hs
    have h : s = 2 ∨ s = 3 := by simpa using hs
    have hg := (step_mem s).2
    rcases h with rfl | rfl <;> exact avoids (by decide) (by omega) (by decide)
  · intro p hp
    have h := hp.1.two_le
    have h2 : p ≠ 2 := hp.2 2 (by simp) 0
    have h3 : p ≠ 3 := hp.2 3 (by simp) 0
    have h4 : p ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hp.1)
    omega

private theorem pick3 : pick [2, 3, 5] ≤ 13 := by
  apply csInf_le' (s := {q | eligible [2, 3, 5] q})
  refine ⟨by decide, ?_⟩
  intro s hs
  have h : s = 2 ∨ s = 3 ∨ s = 5 := by simpa using hs
  rcases h with rfl | rfl | rfl
  · exact avoids (by decide) (by have := @step_upper 2 7 (by decide) (by decide); omega) (by decide)
  · exact avoids (by decide) (by have := @step_upper 3 11 (by decide) (by decide); omega) (by decide)
  · exact avoids (by decide) (by have := (step_mem 5).2; omega) (by decide)

private theorem starts_succ (r : ℕ) : starts (r+1) = starts r ++ [pick (starts r)] := rfl

private theorem first0 : T 0 0 ≤ 2 := by
  change (starts 1).getD 0 0 ≤ 2
  rw [starts_succ]
  change pick [] ≤ 2
  exact pick0.le

private theorem first1 : T 1 0 ≤ 3 := by
  change (starts 2).getD 1 0 ≤ 3
  rw [starts_succ, starts_succ]
  change pick [pick []] ≤ 3
  rw [pick0, pick1]

private theorem first2 : T 2 0 ≤ 5 := by
  change (starts 3).getD 2 0 ≤ 5
  rw [starts_succ, starts_succ, starts_succ]
  change pick [pick [], pick [pick []]] ≤ 5
  rw [pick0, pick1, pick2]

private theorem first3 : T 3 0 ≤ 13 := by
  change (starts 4).getD 3 0 ≤ 13
  rw [starts_succ, starts_succ, starts_succ, starts_succ]
  change pick [pick [], pick [pick []], pick [pick [], pick [pick []]]] ≤ 13
  simpa only [pick0, pick1, pick2] using pick3

private theorem advance {r k p q : ℕ} (h : T r k ≤ p) (hq : q.Prime) (hlt : 3*p < q) :
    T r (k+1) ≤ q := by
  rw [succ_eq]
  exact step_upper hq (lt_of_le_of_lt (Nat.mul_le_mul_left 3 h) hlt)

private abbrev Candidate := {p : ℕ // Nat.Prime p}

private def node {p : ℕ} (hp : p.Prime) : Candidate := ⟨p, hp⟩

/-- Check the strict gap at each edge and the claimed final entry. -/
private def follows (last b : ℕ) : List Candidate → Bool
  | [] => b == last
  | x :: xs => decide (3*b < x.val) && follows last x.val xs

private theorem follow {r k b last : ℕ} (xs : List Candidate) (hb : T r k ≤ b)
    (h : follows last b xs = true) : T r (k + xs.length) ≤ last := by
  induction xs generalizing k b with
  | nil =>
    have he : b = last := by simpa [follows] using h
    simpa [he] using hb
  | cons x xs ih =>
    obtain ⟨hlt, ht⟩ : 3*b < x.val ∧ follows last x.val xs = true := by simpa [follows] using h
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length]
      using ih (advance hb x.property hlt) ht

/- Prime factors are certified before the primes that use them in the Lucas test. -/
private theorem p7 : Nat.Prime 7 :=
  by norm_num

private theorem p23 : Nat.Prime 23 :=
  by norm_num

private theorem p71 : Nat.Prime 71 :=
  by norm_num

private theorem p223 : Nat.Prime 223 :=
  by norm_num

private theorem p673 : Nat.Prime 673 :=
  by norm_num

private theorem p2 : Nat.Prime 2 :=
  by norm_num

private theorem p1013 : Nat.Prime 1013 :=
  by norm_num

private theorem p2027 : Nat.Prime 2027 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p1013 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p761 : Nat.Prime 761 :=
  by norm_num

private theorem p6089 : Nat.Prime 6089 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p761 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p3 : Nat.Prime 3 :=
  by norm_num

private theorem p4567 : Nat.Prime 4567 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p761 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p18269 : Nat.Prime 18269 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p4567 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p1523 : Nat.Prime 1523 :=
  by norm_num

private theorem p54829 : Nat.Prime 54829 :=
  certify _ 2 (.mul 2 p2 (.mul 2 p3 (.mul 1 p1523 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p13 : Nat.Prime 13 :=
  by norm_num

private theorem p19 : Nat.Prime 19 :=
  by norm_num

private theorem p37 : Nat.Prime 37 :=
  by norm_num

private theorem p164503 : Nat.Prime 164503 :=
  certify _ 3 (.mul 1 p2 (.mul 2 p3 (.mul 1 p13 (.mul 1 p19 (.mul 1 p37 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p29 : Nat.Prime 29 :=
  by norm_num

private theorem p67 : Nat.Prime 67 :=
  by norm_num

private theorem p127 : Nat.Prime 127 :=
  by norm_num

private theorem p493523 : Nat.Prime 493523 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p29 (.mul 1 p67 (.mul 1 p127 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p5 : Nat.Prime 5 :=
  by norm_num

private theorem p1627 : Nat.Prime 1627 :=
  by norm_num

private theorem p1480571 : Nat.Prime 1480571 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p5 (.mul 1 p7 (.mul 1 p13 (.mul 1 p1627 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p31 : Nat.Prime 31 :=
  by norm_num

private theorem p199 : Nat.Prime 199 :=
  by norm_num

private theorem p111043 : Nat.Prime 111043 :=
  certify _ 2 (.mul 1 p2 (.mul 2 p3 (.mul 1 p31 (.mul 1 p199 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p4441721 : Nat.Prime 4441721 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p5 (.mul 1 p111043 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1332517 : Nat.Prime 1332517 :=
  certify _ 5 (.mul 2 p2 (.mul 1 p3 (.mul 1 p111043 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p13325171 : Nat.Prime 13325171 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p5 (.mul 1 p1332517 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p43 : Nat.Prime 43 :=
  by norm_num

private theorem p269 : Nat.Prime 269 :=
  by norm_num

private theorem p39975553 : Nat.Prime 39975553 :=
  certify _ 5 (.mul 7 p2 (.mul 3 p3 (.mul 1 p43 (.mul 1 p269 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1601 : Nat.Prime 1601 :=
  by norm_num

private theorem p3203 : Nat.Prime 3203 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p1601 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p19219 : Nat.Prime 19219 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p3203 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p922513 : Nat.Prime 922513 :=
  certify _ 5 (.mul 4 p2 (.mul 1 p3 (.mul 1 p19219 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p119926691 : Nat.Prime 119926691 :=
  certify _ 6 (.mul 1 p2 (.mul 1 p5 (.mul 1 p13 (.mul 1 p922513 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p139 : Nat.Prime 139 :=
  by norm_num

private theorem p521 : Nat.Prime 521 :=
  by norm_num

private theorem p144839 : Nat.Prime 144839 :=
  certify _ 7 (.mul 1 p2 (.mul 1 p139 (.mul 1 p521 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p359780077 : Nat.Prime 359780077 :=
  certify _ 2 (.mul 2 p2 (.mul 3 p3 (.mul 1 p23 (.mul 1 p144839 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p617 : Nat.Prime 617 :=
  by norm_num

private theorem p11 : Nat.Prime 11 :=
  by norm_num

private theorem p3037 : Nat.Prime 3037 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p23 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p72889 : Nat.Prime 72889 :=
  certify _ 7 (.mul 3 p2 (.mul 1 p3 (.mul 1 p3037 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1079340313 : Nat.Prime 1079340313 :=
  certify _ 5 (.mul 3 p2 (.mul 1 p3 (.mul 1 p617 (.mul 1 p72889 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p191 : Nat.Prime 191 :=
  by norm_num

private theorem p283 : Nat.Prime 283 :=
  by norm_num

private theorem p108107 : Nat.Prime 108107 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p191 (.mul 1 p283 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p41513089 : Nat.Prime 41513089 :=
  certify _ 11 (.mul 7 p2 (.mul 1 p3 (.mul 1 p108107 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3238020943 : Nat.Prime 3238020943 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p13 (.mul 1 p41513089 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1831 : Nat.Prime 1831 :=
  by norm_num

private theorem p277 : Nat.Prime 277 :=
  by norm_num

private theorem p23269 : Nat.Prime 23269 :=
  certify _ 6 (.mul 2 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p277 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p9714062893 : Nat.Prime 9714062893 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p19 (.mul 1 p1831 (.mul 1 p23269 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p47 : Nat.Prime 47 :=
  by norm_num

private theorem p149 : Nat.Prime 149 :=
  by norm_num

private theorem p1993 : Nat.Prime 1993 :=
  by norm_num

private theorem p1781743 : Nat.Prime 1781743 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p3 (.mul 1 p149 (.mul 1 p1993 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p167483843 : Nat.Prime 167483843 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p47 (.mul 1 p1781743 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p29142188683 : Nat.Prime 29142188683 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p29 (.mul 1 p167483843 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3823 : Nat.Prime 3823 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 2 p7 (.mul 1 p13 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p17 : Nat.Prime 17 :=
  by norm_num

private theorem p113 : Nat.Prime 113 :=
  by norm_num

private theorem p23053 : Nat.Prime 23053 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p17 (.mul 1 p113 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p10928320757 : Nat.Prime 10928320757 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p31 (.mul 1 p3823 (.mul 1 p23053 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p87426566057 : Nat.Prime 87426566057 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p10928320757 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p116929 : Nat.Prime 116929 :=
  certify _ 19 (.mul 6 p2 (.mul 2 p3 (.mul 1 p7 (.mul 1 p29 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1229 : Nat.Prime 1229 :=
  by norm_num

private theorem p2459 : Nat.Prime 2459 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p1229 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p4919 : Nat.Prime 4919 :=
  certify _ 13 (.mul 1 p2 (.mul 1 p2459 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p560767 : Nat.Prime 560767 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p19 (.mul 1 p4919 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p262279698173 : Nat.Prime 262279698173 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p116929 (.mul 1 p560767 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p14430001 : Nat.Prime 14430001 :=
  certify _ 17 (.mul 4 p2 (.mul 1 p3 (.mul 4 p5 (.mul 1 p13 (.mul 1 p37 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p786839094529 : Nat.Prime 786839094529 :=
  certify _ 7 (.mul 8 p2 (.mul 1 p3 (.mul 1 p71 (.mul 1 p14430001 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p509 : Nat.Prime 509 :=
  by norm_num

private theorem p311 : Nat.Prime 311 :=
  by norm_num

private theorem p13063 : Nat.Prime 13063 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p311 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p52253 : Nat.Prime 52253 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p13063 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p17975033 : Nat.Prime 17975033 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p43 (.mul 1 p52253 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2360517283627 : Nat.Prime 2360517283627 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p43 (.mul 1 p509 (.mul 1 p17975033 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p661 : Nat.Prime 661 :=
  by norm_num

private theorem p31729 : Nat.Prime 31729 :=
  certify _ 7 (.mul 4 p2 (.mul 1 p3 (.mul 1 p661 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3229 : Nat.Prime 3229 :=
  certify _ 6 (.mul 2 p2 (.mul 1 p3 (.mul 1 p269 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1549921 : Nat.Prime 1549921 :=
  certify _ 17 (.mul 5 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p3229 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p7081551850897 : Nat.Prime 7081551850897 :=
  certify _ 11 (.mul 4 p2 (.mul 2 p3 (.mul 1 p31729 (.mul 1 p1549921 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p103 : Nat.Prime 103 :=
  by norm_num

private theorem p13001 : Nat.Prime 13001 :=
  certify _ 3 (.mul 3 p2 (.mul 3 p5 (.mul 1 p13 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p104009 : Nat.Prime 104009 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p13001 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p227 : Nat.Prime 227 :=
  by norm_num

private theorem p141649 : Nat.Prime 141649 :=
  certify _ 11 (.mul 4 p2 (.mul 1 p3 (.mul 1 p13 (.mul 1 p227 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p21244655552723 : Nat.Prime 21244655552723 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p7 (.mul 1 p103 (.mul 1 p104009 (.mul 1 p141649 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p337 : Nat.Prime 337 :=
  by norm_num

private theorem p79 : Nat.Prime 79 :=
  by norm_num

private theorem p173 : Nat.Prime 173 :=
  by norm_num

private theorem p8528209 : Nat.Prime 8528209 :=
  certify _ 11 (.mul 4 p2 (.mul 1 p3 (.mul 1 p13 (.mul 1 p79 (.mul 1 p173 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p63733966658209 : Nat.Prime 63733966658209 :=
  certify _ 29 (.mul 5 p2 (.mul 2 p3 (.mul 1 p7 (.mul 1 p11 (.mul 1 p337 (.mul 1 p8528209 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p389 : Nat.Prime 389 :=
  by norm_num

private theorem p859 : Nat.Prime 859 :=
  by norm_num

private theorem p668303 : Nat.Prime 668303 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p389 (.mul 1 p859 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p163 : Nat.Prime 163 :=
  by norm_num

private theorem p239 : Nat.Prime 239 :=
  by norm_num

private theorem p701227 : Nat.Prime 701227 :=
  certify _ 2 (.mul 1 p2 (.mul 2 p3 (.mul 1 p163 (.mul 1 p239 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p191201899974649 : Nat.Prime 191201899974649 :=
  certify _ 13 (.mul 3 p2 (.mul 1 p3 (.mul 1 p17 (.mul 1 p668303 (.mul 1 p701227 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p463 : Nat.Prime 463 :=
  by norm_num

private theorem p941 : Nat.Prime 941 :=
  by norm_num

private theorem p967 : Nat.Prime 967 :=
  by norm_num

private theorem p573605699929657 : Nat.Prime 573605699929657 :=
  certify _ 5 (.mul 3 p2 (.mul 1 p3 (.mul 1 p17 (.mul 1 p47 (.mul 1 p71 (.mul 1 p463 (.mul 1 p941 (.mul 1 p967 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p263 : Nat.Prime 263 :=
  by norm_num

private theorem p743 : Nat.Prime 743 :=
  by norm_num

private theorem p1733 : Nat.Prime 1733 :=
  by norm_num

private theorem p1720817099880313 : Nat.Prime 1720817099880313 :=
  certify _ 5 (.mul 3 p2 (.mul 1 p3 (.mul 2 p7 (.mul 1 p29 (.mul 1 p149 (.mul 1 p263 (.mul 1 p743 (.mul 1 p1733 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1171 : Nat.Prime 1171 :=
  by norm_num

private theorem p1223 : Nat.Prime 1223 :=
  by norm_num

private theorem p1753 : Nat.Prime 1753 :=
  by norm_num

private theorem p5162451299671681 : Nat.Prime 5162451299671681 :=
  certify _ 26 (.mul 7 p2 (.mul 3 p3 (.mul 1 p5 (.mul 1 p7 (.mul 1 p17 (.mul 1 p1171 (.mul 1 p1223 (.mul 1 p1753 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p89 : Nat.Prime 89 :=
  by norm_num

private theorem p107 : Nat.Prime 107 :=
  by norm_num

private theorem p197 : Nat.Prime 197 :=
  by norm_num

private theorem p653 : Nat.Prime 653 :=
  by norm_num

private theorem p15487353899584321 : Nat.Prime 15487353899584321 :=
  certify _ 7 (.mul 6 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p13 (.mul 1 p89 (.mul 1 p107 (.mul 1 p197 (.mul 1 p653 (.mul 1 p1013 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p457 : Nat.Prime 457 :=
  by norm_num

private theorem p827 : Nat.Prime 827 :=
  by norm_num

private theorem p1663 : Nat.Prime 1663 :=
  by norm_num

private theorem p46462061701658881 : Nat.Prime 46462061701658881 :=
  certify _ 17 (.mul 8 p2 (.mul 4 p3 (.mul 1 p5 (.mul 1 p23 (.mul 1 p31 (.mul 1 p457 (.mul 1 p827 (.mul 1 p1663 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p73 : Nat.Prime 73 :=
  by norm_num

private theorem p479 : Nat.Prime 479 :=
  by norm_num

private theorem p619 : Nat.Prime 619 :=
  by norm_num

private theorem p1279 : Nat.Prime 1279 :=
  by norm_num

private theorem p139386185112615937 : Nat.Prime 139386185112615937 :=
  certify _ 14 (.mul 10 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p73 (.mul 1 p149 (.mul 1 p479 (.mul 1 p619 (.mul 1 p1279 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1637 : Nat.Prime 1637 :=
  by norm_num

private theorem p1867 : Nat.Prime 1867 :=
  by norm_num

private theorem p418158555349411841 : Nat.Prime 418158555349411841 :=
  certify _ 6 (.mul 11 p2 (.mul 1 p5 (.mul 1 p31 (.mul 1 p283 (.mul 1 p1523 (.mul 1 p1637 (.mul 1 p1867 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1093 : Nat.Prime 1093 :=
  by norm_num

private theorem p1201 : Nat.Prime 1201 :=
  by norm_num

private theorem p1933 : Nat.Prime 1933 :=
  by norm_num

private theorem p1254475666138316801 : Nat.Prime 1254475666138316801 :=
  certify _ 21 (.mul 14 p2 (.mul 2 p5 (.mul 1 p17 (.mul 1 p71 (.mul 1 p1093 (.mul 1 p1201 (.mul 1 p1933 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p181 : Nat.Prime 181 :=
  by norm_num

private theorem p257 : Nat.Prime 257 :=
  by norm_num

private theorem p3763426998426501121 : Nat.Prime 3763426998426501121 :=
  certify _ 23 (.mul 15 p2 (.mul 1 p3 (.mul 1 p5 (.mul 2 p11 (.mul 1 p13 (.mul 1 p181 (.mul 1 p257 (.mul 1 p269 (.mul 1 p389 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p157 : Nat.Prime 157 :=
  by norm_num

private theorem p659 : Nat.Prime 659 :=
  by norm_num

private theorem p883 : Nat.Prime 883 :=
  by norm_num

private theorem p1511 : Nat.Prime 1511 :=
  by norm_num

private theorem p11290280995357458433 : Nat.Prime 11290280995357458433 :=
  certify _ 7 (.mul 21 p2 (.mul 1 p3 (.mul 1 p13 (.mul 1 p157 (.mul 1 p659 (.mul 1 p883 (.mul 1 p1511 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p101 : Nat.Prime 101 :=
  by norm_num

private theorem p313 : Nat.Prime 313 :=
  by norm_num

private theorem p613 : Nat.Prime 613 :=
  by norm_num

private theorem p33870842986912284673 : Nat.Prime 33870842986912284673 :=
  certify _ 5 (.mul 20 p2 (.mul 2 p3 (.mul 1 p11 (.mul 1 p101 (.mul 1 p113 (.mul 1 p149 (.mul 1 p313 (.mul 1 p613 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p61 : Nat.Prime 61 :=
  by norm_num

private theorem p131 : Nat.Prime 131 :=
  by norm_num

private theorem p431 : Nat.Prime 431 :=
  by norm_num

private theorem p773 : Nat.Prime 773 :=
  by norm_num

private theorem p1103 : Nat.Prime 1103 :=
  by norm_num

private theorem p101612528961498120193 : Nat.Prime 101612528961498120193 :=
  certify _ 5 (.mul 20 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p61 (.mul 1 p131 (.mul 1 p431 (.mul 1 p773 (.mul 1 p1103 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p331 : Nat.Prime 331 :=
  by norm_num

private theorem p811 : Nat.Prime 811 :=
  by norm_num

private theorem p304837586891223072769 : Nat.Prime 304837586891223072769 :=
  certify _ 14 (.mul 21 p2 (.mul 2 p3 (.mul 1 p199 (.mul 1 p331 (.mul 1 p463 (.mul 1 p653 (.mul 1 p811 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p293 : Nat.Prime 293 :=
  by norm_num

private theorem p757 : Nat.Prime 757 :=
  by norm_num

private theorem p914512760686321336321 : Nat.Prime 914512760686321336321 :=
  certify _ 7 (.mul 25 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p11 (.mul 1 p17 (.mul 1 p71 (.mul 1 p293 (.mul 1 p617 (.mul 1 p757 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p59 : Nat.Prime 59 :=
  by norm_num

private theorem p2743538282132750204929 : Nat.Prime 2743538282132750204929 :=
  certify _ 11 (.mul 33 p2 (.mul 1 p3 (.mul 1 p7 (.mul 2 p59 (.mul 1 p101 (.mul 1 p181 (.mul 1 p239 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p137 : Nat.Prime 137 :=
  by norm_num

private theorem p379 : Nat.Prime 379 :=
  by norm_num

private theorem p1811 : Nat.Prime 1811 :=
  by norm_num

private theorem p8230614846513275207681 : Nat.Prime 8230614846513275207681 :=
  certify _ 3 (.mul 27 p2 (.mul 1 p5 (.mul 1 p13 (.mul 1 p79 (.mul 1 p127 (.mul 1 p137 (.mul 1 p379 (.mul 1 p1811 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p367 : Nat.Prime 367 :=
  by norm_num

private theorem p1321 : Nat.Prime 1321 :=
  by norm_num

private theorem p24691844541293380239361 : Nat.Prime 24691844541293380239361 :=
  certify _ 14 (.mul 29 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p11 (.mul 1 p13 (.mul 1 p47 (.mul 1 p367 (.mul 1 p941 (.mul 1 p1321 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p74075533626524229959681 : Nat.Prime 74075533626524229959681 :=
  certify _ 3 (.mul 31 p2 (.mul 1 p5 (.mul 1 p17 (.mul 1 p37 (.mul 1 p181 (.mul 1 p277 (.mul 1 p283 (.mul 1 p773 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1361 : Nat.Prime 1361 :=
  by norm_num

private theorem p222226600882359049912321 : Nat.Prime 222226600882359049912321 :=
  certify _ 31 (.mul 30 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p7 (.mul 1 p11 (.mul 2 p19 (.mul 1 p23 (.mul 1 p101 (.mul 1 p157 (.mul 1 p1361 .one)))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p53 : Nat.Prime 53 :=
  by norm_num

private theorem p1049 : Nat.Prime 1049 :=
  by norm_num

private theorem p666679802677482296967169 : Nat.Prime 666679802677482296967169 :=
  certify _ 14 (.mul 32 p2 (.mul 1 p3 (.mul 2 p53 (.mul 1 p131 (.mul 1 p311 (.mul 1 p431 (.mul 1 p1049 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p41 : Nat.Prime 41 :=
  by norm_num

private theorem p911 : Nat.Prime 911 :=
  by norm_num

private theorem p1259 : Nat.Prime 1259 :=
  by norm_num

private theorem p1721 : Nat.Prime 1721 :=
  by norm_num

private theorem p2000039408053951792152577 : Nat.Prime 2000039408053951792152577 :=
  certify _ 11 (.mul 33 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p41 (.mul 1 p137 (.mul 1 p911 (.mul 1 p1259 (.mul 1 p1721 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p211 : Nat.Prime 211 :=
  by norm_num

private theorem p1499 : Nat.Prime 1499 :=
  by norm_num

private theorem p1879 : Nat.Prime 1879 :=
  by norm_num

private theorem p6000118224726291388563457 : Nat.Prime 6000118224726291388563457 :=
  certify _ 5 (.mul 38 p2 (.mul 2 p3 (.mul 1 p7 (.mul 1 p11 (.mul 1 p53 (.mul 1 p211 (.mul 1 p1499 (.mul 1 p1879 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p349 : Nat.Prime 349 :=
  by norm_num

private theorem p719 : Nat.Prime 719 :=
  by norm_num

private theorem p1451 : Nat.Prime 1451 :=
  by norm_num

private theorem p18000354674551814765936641 : Nat.Prime 18000354674551814765936641 :=
  certify _ 14 (.mul 36 p2 (.mul 3 p3 (.mul 1 p5 (.mul 2 p73 (.mul 1 p349 (.mul 1 p719 (.mul 1 p1451 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p397 : Nat.Prime 397 :=
  by norm_num

private theorem p1181 : Nat.Prime 1181 :=
  by norm_num

private theorem p54001064026207891822215169 : Nat.Prime 54001064026207891822215169 :=
  certify _ 11 (.mul 38 p2 (.mul 2 p3 (.mul 3 p7 (.mul 1 p13 (.mul 1 p53 (.mul 1 p197 (.mul 1 p397 (.mul 1 p1181 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p569 : Nat.Prime 569 :=
  by norm_num

private theorem p769 : Nat.Prime 769 :=
  by norm_num

private theorem p162003192088663041261961217 : Nat.Prime 162003192088663041261961217 :=
  certify _ 5 (.mul 40 p2 (.mul 1 p23 (.mul 1 p47 (.mul 1 p181 (.mul 1 p569 (.mul 1 p769 (.mul 1 p1721 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p983 : Nat.Prime 983 :=
  by norm_num

private theorem p1213 : Nat.Prime 1213 :=
  by norm_num

private theorem p486009576281455953853808641 : Nat.Prime 486009576281455953853808641 :=
  certify _ 43 (.mul 41 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p7 (.mul 1 p19 (.mul 1 p53 (.mul 1 p983 (.mul 1 p1213 (.mul 1 p1753 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p353 : Nat.Prime 353 :=
  by norm_num

private theorem p601 : Nat.Prime 601 :=
  by norm_num

private theorem p977 : Nat.Prime 977 :=
  by norm_num

private theorem p1458028728852515242723246081 : Nat.Prime 1458028728852515242723246081 :=
  certify _ 29 (.mul 44 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p19 (.mul 1 p23 (.mul 1 p61 (.mul 1 p353 (.mul 1 p601 (.mul 1 p977 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p709 : Nat.Prime 709 :=
  by norm_num

private theorem p1741 : Nat.Prime 1741 :=
  by norm_num

private theorem p1801 : Nat.Prime 1801 :=
  by norm_num

private theorem p4374086186854888856692457473 : Nat.Prime 4374086186854888856692457473 :=
  certify _ 5 (.mul 44 p2 (.mul 2 p3 (.mul 2 p17 (.mul 1 p43 (.mul 1 p709 (.mul 1 p1741 (.mul 1 p1801 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p13122258560722486071081828353 : Nat.Prime 13122258560722486071081828353 :=
  certify _ 3 (.mul 46 p2 (.mul 1 p29 (.mul 1 p53 (.mul 1 p59 (.mul 1 p79 (.mul 1 p173 (.mul 1 p379 (.mul 1 p397 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p577 : Nat.Prime 577 :=
  by norm_num

private theorem p727 : Nat.Prime 727 :=
  by norm_num

private theorem p39366775682298414446160117761 : Nat.Prime 39366775682298414446160117761 :=
  certify _ 3 (.mul 47 p2 (.mul 1 p5 (.mul 1 p7 (.mul 1 p17 (.mul 1 p43 (.mul 1 p67 (.mul 1 p389 (.mul 1 p577 (.mul 1 p727 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1163 : Nat.Prime 1163 :=
  by norm_num

private theorem p1481 : Nat.Prime 1481 :=
  by norm_num

private theorem p118100327052643666050353725441 : Nat.Prime 118100327052643666050353725441 :=
  certify _ 23 (.mul 50 p2 (.mul 2 p3 (.mul 1 p5 (.mul 2 p7 (.mul 1 p71 (.mul 1 p389 (.mul 1 p1163 (.mul 1 p1481 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p354300981173260125382723502081 : Nat.Prime 354300981173260125382723502081 :=
  certify _ 3 (.mul 51 p2 (.mul 1 p5 (.mul 1 p7 (.mul 1 p11 (.mul 2 p17 (.mul 1 p19 (.mul 1 p293 (.mul 1 p389 (.mul 1 p653 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1553 : Nat.Prime 1553 :=
  by norm_num

private theorem p1062902943552825538414001520641 : Nat.Prime 1062902943552825538414001520641 :=
  certify _ 6 (.mul 55 p2 (.mul 1 p5 (.mul 2 p13 (.mul 1 p29 (.mul 1 p509 (.mul 1 p1523 (.mul 1 p1553 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p647 : Nat.Prime 647 :=
  by norm_num

private theorem p1307 : Nat.Prime 1307 :=
  by norm_num

private theorem p3188708830828334378787910189057 : Nat.Prime 3188708830828334378787910189057 :=
  certify _ 5 (.mul 54 p2 (.mul 3 p3 (.mul 1 p61 (.mul 1 p73 (.mul 1 p647 (.mul 1 p1307 (.mul 1 p1741 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1367 : Nat.Prime 1367 :=
  by norm_num

private theorem p9566126493430164582960721821697 : Nat.Prime 9566126493430164582960721821697 :=
  certify _ 5 (.mul 59 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p17 (.mul 1 p19 (.mul 1 p769 (.mul 1 p1367 (.mul 1 p1481 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p151 : Nat.Prime 151 :=
  by norm_num

private theorem p28698379481478867589755672985601 : Nat.Prime 28698379481478867589755672985601 :=
  certify _ 3 (.mul 58 p2 (.mul 2 p5 (.mul 1 p13 (.mul 1 p19 (.mul 1 p41 (.mul 1 p53 (.mul 1 p151 (.mul 1 p157 (.mul 1 p313 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p83 : Nat.Prime 83 :=
  by norm_num

private theorem p97 : Nat.Prime 97 :=
  by norm_num

private theorem p1787 : Nat.Prime 1787 :=
  by norm_num

private theorem p86095138450557751267600921264129 : Nat.Prime 86095138450557751267600921264129 :=
  certify _ 17 (.mul 62 p2 (.mul 2 p3 (.mul 1 p7 (.mul 1 p43 (.mul 1 p83 (.mul 1 p97 (.mul 1 p479 (.mul 1 p1787 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1291 : Nat.Prime 1291 :=
  by norm_num

private theorem p258285415359325193828878407172097 : Nat.Prime 258285415359325193828878407172097 :=
  certify _ 3 (.mul 60 p2 (.mul 1 p13 (.mul 1 p53 (.mul 1 p173 (.mul 1 p983 (.mul 1 p1291 (.mul 1 p1481 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p347 : Nat.Prime 347 :=
  by norm_num

private theorem p1187 : Nat.Prime 1187 :=
  by norm_num

private theorem p774856246095279780349279387779073 : Nat.Prime 774856246095279780349279387779073 :=
  certify _ 7 (.mul 62 p2 (.mul 2 p3 (.mul 1 p11 (.mul 1 p97 (.mul 1 p107 (.mul 1 p347 (.mul 1 p397 (.mul 1 p1187 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2324568738442844191545198584528897 : Nat.Prime 2324568738442844191545198584528897 :=
  certify _ 10 (.mul 64 p2 (.mul 1 p7 (.mul 2 p11 (.mul 1 p13 (.mul 1 p17 (.mul 1 p29 (.mul 1 p31 (.mul 1 p53 (.mul 1 p71 (.mul 1 p199 .one)))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1063 : Nat.Prime 1063 :=
  by norm_num

private theorem p6973706215373856224824700121907201 : Nat.Prime 6973706215373856224824700121907201 :=
  certify _ 33 (.mul 68 p2 (.mul 1 p3 (.mul 2 p5 (.mul 1 p7 (.mul 1 p13 (.mul 1 p23 (.mul 1 p37 (.mul 1 p43 (.mul 1 p89 (.mul 1 p1063 .one)))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p547 : Nat.Prime 547 :=
  by norm_num

private theorem p20921118648646411429330874114506753 : Nat.Prime 20921118648646411429330874114506753 :=
  certify _ 5 (.mul 67 p2 (.mul 2 p3 (.mul 1 p11 (.mul 1 p31 (.mul 1 p227 (.mul 1 p547 (.mul 1 p601 (.mul 1 p619 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p109 : Nat.Prime 109 :=
  by norm_num

private theorem p62763355964665335853954431409192961 : Nat.Prime 62763355964665335853954431409192961 :=
  certify _ 3 (.mul 68 p2 (.mul 1 p5 (.mul 1 p7 (.mul 1 p17 (.mul 1 p59 (.mul 1 p109 (.mul 1 p137 (.mul 1 p227 (.mul 1 p1787 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p188290067919209017361809509376327681 : Nat.Prime 188290067919209017361809509376327681 :=
  certify _ 7 (.mul 76 p2 (.mul 5 p3 (.mul 1 p5 (.mul 1 p11 (.mul 1 p13 (.mul 1 p17 (.mul 1 p29 (.mul 1 p47 (.mul 1 p619 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p409 : Nat.Prime 409 :=
  by norm_num

private theorem p439 : Nat.Prime 439 :=
  by norm_num

private theorem p564870203799894593290353287614169089 : Nat.Prime 564870203799894593290353287614169089 :=
  certify _ 46 (.mul 71 p2 (.mul 4 p3 (.mul 4 p7 (.mul 1 p13 (.mul 1 p17 (.mul 1 p31 (.mul 1 p409 (.mul 1 p439 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1847 : Nat.Prime 1847 :=
  by norm_num

private theorem p1694610611430693199380823388138242049 : Nat.Prime 1694610611430693199380823388138242049 :=
  certify _ 3 (.mul 73 p2 (.mul 1 p11 (.mul 1 p19 (.mul 1 p71 (.mul 1 p79 (.mul 1 p173 (.mul 1 p479 (.mul 1 p1847 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3163 : Nat.Prime 3163 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p17 (.mul 1 p31 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p9491 : Nat.Prime 9491 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p5 (.mul 1 p13 (.mul 1 p73 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p28477 : Nat.Prime 28477 :=
  certify _ 2 (.mul 2 p2 (.mul 2 p3 (.mul 1 p7 (.mul 1 p113 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p42719 : Nat.Prime 42719 :=
  certify _ 19 (.mul 1 p2 (.mul 1 p13 (.mul 1 p31 (.mul 1 p53 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p85439 : Nat.Prime 85439 :=
  certify _ 7 (.mul 1 p2 (.mul 1 p42719 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p433 : Nat.Prime 433 :=
  by norm_num

private theorem p256337 : Nat.Prime 256337 :=
  certify _ 3 (.mul 4 p2 (.mul 1 p37 (.mul 1 p433 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p991 : Nat.Prime 991 :=
  by norm_num

private theorem p384509 : Nat.Prime 384509 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p97 (.mul 1 p991 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p769019 : Nat.Prime 769019 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p384509 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p997 : Nat.Prime 997 :=
  by norm_num

private theorem p2307059 : Nat.Prime 2307059 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p13 (.mul 1 p89 (.mul 1 p997 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p52433 : Nat.Prime 52433 :=
  certify _ 3 (.mul 4 p2 (.mul 1 p29 (.mul 1 p113 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p314599 : Nat.Prime 314599 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p52433 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p6921179 : Nat.Prime 6921179 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p11 (.mul 1 p314599 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p20763541 : Nat.Prime 20763541 :=
  certify _ 6 (.mul 2 p2 (.mul 4 p3 (.mul 1 p5 (.mul 1 p7 (.mul 1 p1831 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p10099 : Nat.Prime 10099 :=
  certify _ 2 (.mul 1 p2 (.mul 3 p3 (.mul 1 p11 (.mul 1 p17 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p62290633 : Nat.Prime 62290633 :=
  certify _ 7 (.mul 3 p2 (.mul 1 p3 (.mul 1 p257 (.mul 1 p10099 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p4933 : Nat.Prime 4933 :=
  certify _ 2 (.mul 2 p2 (.mul 2 p3 (.mul 1 p137 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p186871907 : Nat.Prime 186871907 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p13 (.mul 1 p31 (.mul 1 p47 (.mul 1 p4933 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p8623 : Nat.Prime 8623 :=
  certify _ 3 (.mul 1 p2 (.mul 2 p3 (.mul 1 p479 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p16253 : Nat.Prime 16253 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p17 (.mul 1 p239 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p32507 : Nat.Prime 32507 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p16253 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p560615723 : Nat.Prime 560615723 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p8623 (.mul 1 p32507 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p631 : Nat.Prime 631 :=
  by norm_num

private theorem p13883 : Nat.Prime 13883 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p11 (.mul 1 p631 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p27767 : Nat.Prime 27767 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p13883 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p1681847191 : Nat.Prime 1681847191 :=
  certify _ 3 (.mul 1 p2 (.mul 2 p3 (.mul 1 p5 (.mul 1 p673 (.mul 1 p27767 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2003 : Nat.Prime 2003 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p7 (.mul 1 p11 (.mul 1 p13 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p4007 : Nat.Prime 4007 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p2003 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p32057 : Nat.Prime 32057 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p4007 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p192343 : Nat.Prime 192343 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p3 (.mul 1 p32057 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p5045541577 : Nat.Prime 5045541577 :=
  certify _ 5 (.mul 3 p2 (.mul 1 p3 (.mul 1 p1093 (.mul 1 p192343 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p421 : Nat.Prime 421 :=
  by norm_num

private theorem p1039 : Nat.Prime 1039 :=
  by norm_num

private theorem p85199 : Nat.Prime 85199 :=
  certify _ 7 (.mul 1 p2 (.mul 1 p41 (.mul 1 p1039 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p15136624739 : Nat.Prime 15136624739 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p211 (.mul 1 p421 (.mul 1 p85199 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2549 : Nat.Prime 2549 :=
  certify _ 2 (.mul 2 p2 (.mul 2 p7 (.mul 1 p13 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p5209 : Nat.Prime 5209 :=
  certify _ 17 (.mul 3 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p31 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p45409874221 : Nat.Prime 45409874221 :=
  certify _ 7 (.mul 2 p2 (.mul 2 p3 (.mul 1 p5 (.mul 1 p19 (.mul 1 p2549 (.mul 1 p5209 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3931 : Nat.Prime 3931 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p131 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p206281 : Nat.Prime 206281 :=
  certify _ 7 (.mul 3 p2 (.mul 3 p3 (.mul 1 p5 (.mul 1 p191 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p4865343667 : Nat.Prime 4865343667 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p3931 (.mul 1 p206281 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p136229622677 : Nat.Prime 136229622677 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p7 (.mul 1 p4865343667 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p587 : Nat.Prime 587 :=
  by norm_num

private theorem p31699 : Nat.Prime 31699 :=
  certify _ 2 (.mul 1 p2 (.mul 3 p3 (.mul 1 p587 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p480810433 : Nat.Prime 480810433 :=
  certify _ 5 (.mul 6 p2 (.mul 1 p3 (.mul 1 p79 (.mul 1 p31699 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p408688868051 : Nat.Prime 408688868051 :=
  certify _ 2 (.mul 1 p2 (.mul 2 p5 (.mul 1 p17 (.mul 1 p480810433 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1979 : Nat.Prime 1979 :=
  by norm_num

private theorem p39581 : Nat.Prime 39581 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p5 (.mul 1 p1979 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p179301931 : Nat.Prime 179301931 :=
  certify _ 7 (.mul 1 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p151 (.mul 1 p39581 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1226066604179 : Nat.Prime 1226066604179 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p13 (.mul 1 p263 (.mul 1 p179301931 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p419 : Nat.Prime 419 :=
  by norm_num

private theorem p5867 : Nat.Prime 5867 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p7 (.mul 1 p419 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p6089734789 : Nat.Prime 6089734789 :=
  certify _ 7 (.mul 2 p2 (.mul 1 p3 (.mul 1 p67 (.mul 1 p1291 (.mul 1 p5867 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3678199812557 : Nat.Prime 3678199812557 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p151 (.mul 1 p6089734789 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p829 : Nat.Prime 829 :=
  by norm_num

private theorem p607 : Nat.Prime 607 :=
  by norm_num

private theorem p3643 : Nat.Prime 3643 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p607 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p369742643 : Nat.Prime 369742643 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p31 (.mul 1 p1637 (.mul 1 p3643 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1839099906283 : Nat.Prime 1839099906283 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p829 (.mul 1 p369742643 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p11034599437699 : Nat.Prime 11034599437699 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p1839099906283 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1248041 : Nat.Prime 1248041 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p5 (.mul 1 p41 (.mul 1 p761 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1649910203 : Nat.Prime 1649910203 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p661 (.mul 1 p1248041 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p290384195729 : Nat.Prime 290384195729 :=
  certify _ 3 (.mul 4 p2 (.mul 1 p11 (.mul 1 p1649910203 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p33103798313107 : Nat.Prime 33103798313107 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p19 (.mul 1 p290384195729 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p307 : Nat.Prime 307 :=
  by norm_num

private theorem p3917 : Nat.Prime 3917 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p11 (.mul 1 p89 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p31337 : Nat.Prime 31337 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p3917 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p1190807 : Nat.Prime 1190807 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p19 (.mul 1 p31337 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p16671299 : Nat.Prime 16671299 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p7 (.mul 1 p1190807 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p99311394939373 : Nat.Prime 99311394939373 :=
  certify _ 2 (.mul 2 p2 (.mul 2 p3 (.mul 2 p7 (.mul 1 p11 (.mul 1 p307 (.mul 1 p16671299 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1061 : Nat.Prime 1061 :=
  by norm_num

private theorem p1087 : Nat.Prime 1087 :=
  by norm_num

private theorem p1097 : Nat.Prime 1097 :=
  by norm_num

private theorem p297934184821153 : Nat.Prime 297934184821153 :=
  certify _ 5 (.mul 5 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p223 (.mul 1 p1061 (.mul 1 p1087 (.mul 1 p1097 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p683 : Nat.Prime 683 :=
  by norm_num

private theorem p893802554474849 : Nat.Prime 893802554474849 :=
  certify _ 3 (.mul 5 p2 (.mul 2 p29 (.mul 1 p257 (.mul 1 p431 (.mul 1 p439 (.mul 1 p683 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p281 : Nat.Prime 281 :=
  by norm_num

private theorem p701 : Nat.Prime 701 :=
  by norm_num

private theorem p2681407663445377 : Nat.Prime 2681407663445377 :=
  certify _ 5 (.mul 7 p2 (.mul 2 p3 (.mul 1 p19 (.mul 1 p281 (.mul 1 p569 (.mul 1 p701 (.mul 1 p1093 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p887 : Nat.Prime 887 :=
  by norm_num

private theorem p8044222990397057 : Nat.Prime 8044222990397057 :=
  certify _ 3 (.mul 7 p2 (.mul 1 p29 (.mul 1 p61 (.mul 1 p103 (.mul 1 p239 (.mul 1 p887 (.mul 1 p1627 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1109 : Nat.Prime 1109 :=
  by norm_num

private theorem p24132668972425217 : Nat.Prime 24132668972425217 :=
  certify _ 5 (.mul 13 p2 (.mul 1 p7 (.mul 1 p59 (.mul 1 p71 (.mul 1 p157 (.mul 1 p577 (.mul 1 p1109 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p593 : Nat.Prime 593 :=
  by norm_num

private theorem p739 : Nat.Prime 739 :=
  by norm_num

private theorem p72398006917789697 : Nat.Prime 72398006917789697 :=
  certify _ 5 (.mul 11 p2 (.mul 1 p11 (.mul 1 p13 (.mul 2 p31 (.mul 1 p587 (.mul 1 p593 (.mul 1 p739 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p241 : Nat.Prime 241 :=
  by norm_num

private theorem p1117 : Nat.Prime 1117 :=
  by norm_num

private theorem p217194020757626881 : Nat.Prime 217194020757626881 :=
  certify _ 7 (.mul 13 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p11 (.mul 1 p59 (.mul 1 p67 (.mul 1 p151 (.mul 1 p241 (.mul 1 p1117 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1871 : Nat.Prime 1871 :=
  by norm_num

private theorem p651582062288674817 : Nat.Prime 651582062288674817 :=
  certify _ 3 (.mul 13 p2 (.mul 1 p13 (.mul 2 p103 (.mul 1 p241 (.mul 1 p1279 (.mul 1 p1871 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1583 : Nat.Prime 1583 :=
  by norm_num

private theorem p1954746186951294977 : Nat.Prime 1954746186951294977 :=
  certify _ 3 (.mul 19 p2 (.mul 1 p31 (.mul 1 p409 (.mul 2 p431 (.mul 1 p1583 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1009 : Nat.Prime 1009 :=
  by norm_num

private theorem p1297 : Nat.Prime 1297 :=
  by norm_num

private theorem p1429 : Nat.Prime 1429 :=
  by norm_num

private theorem p5864238561222623233 : Nat.Prime 5864238561222623233 :=
  certify _ 5 (.mul 15 p2 (.mul 2 p3 (.mul 3 p7 (.mul 1 p31 (.mul 1 p1009 (.mul 1 p1297 (.mul 1 p1429 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p919 : Nat.Prime 919 :=
  by norm_num

private theorem p17592715685245747201 : Nat.Prime 17592715685245747201 :=
  certify _ 19 (.mul 18 p2 (.mul 1 p3 (.mul 2 p5 (.mul 1 p7 (.mul 2 p11 (.mul 1 p23 (.mul 1 p151 (.mul 1 p331 (.mul 1 p919 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p233 : Nat.Prime 233 :=
  by norm_num

private theorem p1613 : Nat.Prime 1613 :=
  by norm_num

private theorem p1619 : Nat.Prime 1619 :=
  by norm_num

private theorem p52778147055831613441 : Nat.Prime 52778147055831613441 :=
  certify _ 34 (.mul 18 p2 (.mul 4 p3 (.mul 1 p5 (.mul 1 p19 (.mul 1 p43 (.mul 1 p233 (.mul 1 p1613 (.mul 1 p1619 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p487 : Nat.Prime 487 :=
  by norm_num

private theorem p158334441169667227649 : Nat.Prime 158334441169667227649 :=
  certify _ 3 (.mul 26 p2 (.mul 1 p41 (.mul 1 p337 (.mul 1 p487 (.mul 1 p521 (.mul 1 p673 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p475003323561308848129 : Nat.Prime 475003323561308848129 :=
  certify _ 11 (.mul 22 p2 (.mul 3 p3 (.mul 1 p71 (.mul 1 p101 (.mul 1 p457 (.mul 1 p1093 (.mul 1 p1171 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p179 : Nat.Prime 179 :=
  by norm_num

private theorem p691 : Nat.Prime 691 :=
  by norm_num

private theorem p1667 : Nat.Prime 1667 :=
  by norm_num

private theorem p1425009970756190208001 : Nat.Prime 1425009970756190208001 :=
  certify _ 14 (.mul 23 p2 (.mul 1 p3 (.mul 3 p5 (.mul 3 p13 (.mul 1 p179 (.mul 1 p691 (.mul 1 p1667 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p373 : Nat.Prime 373 :=
  by norm_num

private theorem p1319 : Nat.Prime 1319 :=
  by norm_num

private theorem p1531 : Nat.Prime 1531 :=
  by norm_num

private theorem p4275029912290204844033 : Nat.Prime 4275029912290204844033 :=
  certify _ 3 (.mul 24 p2 (.mul 1 p37 (.mul 1 p41 (.mul 1 p223 (.mul 1 p373 (.mul 1 p1319 (.mul 1 p1531 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p599 : Nat.Prime 599 :=
  by norm_num

private theorem p12825089737296067952641 : Nat.Prime 12825089737296067952641 :=
  certify _ 11 (.mul 27 p2 (.mul 3 p3 (.mul 1 p5 (.mul 2 p29 (.mul 2 p67 (.mul 1 p313 (.mul 1 p599 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p271 : Nat.Prime 271 :=
  by norm_num

private theorem p503 : Nat.Prime 503 :=
  by norm_num

private theorem p38475269212904903147521 : Nat.Prime 38475269212904903147521 :=
  certify _ 71 (.mul 28 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p47 (.mul 1 p53 (.mul 1 p107 (.mul 1 p263 (.mul 1 p271 (.mul 1 p503 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1699 : Nat.Prime 1699 :=
  by norm_num

private theorem p115425807654803925368833 : Nat.Prime 115425807654803925368833 :=
  certify _ 5 (.mul 30 p2 (.mul 1 p3 (.mul 1 p241 (.mul 1 p331 (.mul 1 p419 (.mul 1 p631 (.mul 1 p1699 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p167 : Nat.Prime 167 :=
  by norm_num

private theorem p523 : Nat.Prime 523 :=
  by norm_num

private theorem p809 : Nat.Prime 809 :=
  by norm_num

private theorem p346277423014947435053057 : Nat.Prime 346277423014947435053057 :=
  certify _ 3 (.mul 31 p2 (.mul 1 p7 (.mul 1 p17 (.mul 1 p127 (.mul 1 p151 (.mul 1 p167 (.mul 1 p523 (.mul 1 p809 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1747 : Nat.Prime 1747 :=
  by norm_num

private theorem p1901 : Nat.Prime 1901 :=
  by norm_num

private theorem p1038832269052399300116481 : Nat.Prime 1038832269052399300116481 :=
  certify _ 11 (.mul 35 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p17 (.mul 1 p19 (.mul 1 p1747 (.mul 1 p1879 (.mul 1 p1901 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3116496807331659471912961 : Nat.Prime 3116496807331659471912961 :=
  certify _ 11 (.mul 34 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p173 (.mul 1 p211 (.mul 1 p311 (.mul 1 p887 (.mul 1 p1201 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p449 : Nat.Prime 449 :=
  by norm_num

private theorem p9349490422507849050488833 : Nat.Prime 9349490422507849050488833 :=
  certify _ 10 (.mul 37 p2 (.mul 4 p3 (.mul 1 p11 (.mul 1 p37 (.mul 1 p47 (.mul 1 p277 (.mul 1 p353 (.mul 1 p449 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1303 : Nat.Prime 1303 :=
  by norm_num

private theorem p28048471268926523988508673 : Nat.Prime 28048471268926523988508673 :=
  certify _ 3 (.mul 37 p2 (.mul 2 p11 (.mul 1 p19 (.mul 1 p23 (.mul 1 p83 (.mul 1 p127 (.mul 1 p281 (.mul 1 p1303 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1153 : Nat.Prime 1153 :=
  by norm_num

private theorem p84145413828473898454220801 : Nat.Prime 84145413828473898454220801 :=
  certify _ 3 (.mul 39 p2 (.mul 2 p5 (.mul 1 p7 (.mul 1 p349 (.mul 1 p1153 (.mul 1 p1307 (.mul 1 p1663 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p252436241495151823512666113 : Nat.Prime 252436241495151823512666113 :=
  certify _ 3 (.mul 44 p2 (.mul 1 p89 (.mul 1 p307 (.mul 2 p631 (.mul 1 p1319 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p443 : Nat.Prime 443 :=
  by norm_num

private theorem p1493 : Nat.Prime 1493 :=
  by norm_num

private theorem p757308724623096734149509121 : Nat.Prime 757308724623096734149509121 :=
  certify _ 39 (.mul 44 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p19 (.mul 1 p43 (.mul 1 p47 (.mul 1 p113 (.mul 1 p443 (.mul 1 p1493 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1709 : Nat.Prime 1709 :=
  by norm_num

private theorem p2271926174003474601502310401 : Nat.Prime 2271926174003474601502310401 :=
  certify _ 22 (.mul 43 p2 (.mul 2 p3 (.mul 2 p5 (.mul 1 p7 (.mul 1 p37 (.mul 1 p59 (.mul 1 p113 (.mul 1 p389 (.mul 1 p1709 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1051 : Nat.Prime 1051 :=
  by norm_num

private theorem p6815778522347921097676029953 : Nat.Prime 6815778522347921097676029953 :=
  certify _ 3 (.mul 45 p2 (.mul 1 p11 (.mul 1 p37 (.mul 1 p97 (.mul 1 p131 (.mul 1 p157 (.mul 1 p227 (.mul 1 p1051 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p571 : Nat.Prime 571 :=
  by norm_num

private theorem p677 : Nat.Prime 677 :=
  by norm_num

private theorem p20447335568690567828645871617 : Nat.Prime 20447335568690567828645871617 :=
  certify _ 3 (.mul 48 p2 (.mul 1 p11 (.mul 2 p19 (.mul 1 p37 (.mul 1 p571 (.mul 1 p677 (.mul 1 p1279 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p61342006709125425508271521793 : Nat.Prime 61342006709125425508271521793 :=
  certify _ 5 (.mul 49 p2 (.mul 1 p19 (.mul 2 p29 (.mul 1 p127 (.mul 1 p271 (.mul 1 p347 (.mul 1 p571 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p823 : Nat.Prime 823 :=
  by norm_num

private theorem p184026020132964680712427929601 : Nat.Prime 184026020132964680712427929601 :=
  certify _ 17 (.mul 53 p2 (.mul 1 p3 (.mul 2 p5 (.mul 1 p43 (.mul 1 p79 (.mul 1 p139 (.mul 1 p701 (.mul 1 p823 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p733 : Nat.Prime 733 :=
  by norm_num

private theorem p787 : Nat.Prime 787 :=
  by norm_num

private theorem p552078060473196680589455917057 : Nat.Prime 552078060473196680589455917057 :=
  certify _ 7 (.mul 51 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p13 (.mul 1 p41 (.mul 1 p73 (.mul 1 p331 (.mul 1 p733 (.mul 1 p787 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p563 : Nat.Prime 563 :=
  by norm_num

private theorem p1656234181463349267547713175553 : Nat.Prime 1656234181463349267547713175553 :=
  certify _ 3 (.mul 53 p2 (.mul 3 p7 (.mul 1 p83 (.mul 1 p181 (.mul 1 p241 (.mul 1 p263 (.mul 1 p563 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p929 : Nat.Prime 929 :=
  by norm_num

private theorem p1579 : Nat.Prime 1579 :=
  by norm_num

private theorem p4968702545492123667456973602817 : Nat.Prime 4968702545492123667456973602817 :=
  certify _ 5 (.mul 54 p2 (.mul 1 p3 (.mul 1 p41 (.mul 1 p43 (.mul 1 p73 (.mul 1 p487 (.mul 1 p929 (.mul 1 p1579 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1657 : Nat.Prime 1657 :=
  by norm_num

private theorem p14906107637822280758209848279041 : Nat.Prime 14906107637822280758209848279041 :=
  certify _ 3 (.mul 58 p2 (.mul 1 p5 (.mul 1 p101 (.mul 1 p179 (.mul 1 p379 (.mul 1 p911 (.mul 1 p1657 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p461 : Nat.Prime 461 :=
  by norm_num

private theorem p44718322915300852158082886664193 : Nat.Prime 44718322915300852158082886664193 :=
  certify _ 5 (.mul 61 p2 (.mul 1 p3 (.mul 1 p101 (.mul 1 p191 (.mul 1 p397 (.mul 1 p461 (.mul 1 p1831 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p134154968763399869688914473123841 : Nat.Prime 134154968763399869688914473123841 :=
  certify _ 3 (.mul 59 p2 (.mul 1 p5 (.mul 1 p7 (.mul 1 p103 (.mul 1 p151 (.mul 1 p389 (.mul 1 p991 (.mul 1 p1109 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1283 : Nat.Prime 1283 :=
  by norm_num

private theorem p1777 : Nat.Prime 1777 :=
  by norm_num

private theorem p402464906292554451239902904320001 : Nat.Prime 402464906292554451239902904320001 :=
  certify _ 3 (.mul 61 p2 (.mul 4 p5 (.mul 1 p347 (.mul 1 p353 (.mul 1 p1283 (.mul 1 p1777 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p229 : Nat.Prime 229 :=
  by norm_num

private theorem p857 : Nat.Prime 857 :=
  by norm_num

private theorem p1949 : Nat.Prime 1949 :=
  by norm_num

private theorem p1207394718880981461809967218556929 : Nat.Prime 1207394718880981461809967218556929 :=
  certify _ 3 (.mul 62 p2 (.mul 2 p7 (.mul 1 p61 (.mul 2 p229 (.mul 1 p857 (.mul 1 p1949 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1873 : Nat.Prime 1873 :=
  by norm_num

private theorem p3622184157443260988753808979918849 : Nat.Prime 3622184157443260988753808979918849 :=
  certify _ 14 (.mul 70 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p163 (.mul 1 p233 (.mul 1 p1307 (.mul 1 p1873 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p10866552473376008503145937869209601 : Nat.Prime 10866552473376008503145937869209601 :=
  certify _ 3 (.mul 66 p2 (.mul 2 p5 (.mul 1 p11 (.mul 1 p17 (.mul 1 p79 (.mul 1 p263 (.mul 1 p1061 (.mul 1 p1429 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1823 : Nat.Prime 1823 :=
  by norm_num

private theorem p32599657421727358220628431732736001 : Nat.Prime 32599657421727358220628431732736001 :=
  certify _ 7 (.mul 68 p2 (.mul 1 p3 (.mul 3 p5 (.mul 1 p13 (.mul 1 p17 (.mul 1 p463 (.mul 1 p1579 (.mul 1 p1823 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p97798972279001194730287773857611777 : Nat.Prime 97798972279001194730287773857611777 :=
  certify _ 15 (.mul 72 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p23 (.mul 1 p89 (.mul 1 p151 (.mul 1 p1637 (.mul 1 p1949 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p643 : Nat.Prime 643 :=
  by norm_num

private theorem p293396916992260827048168647263518721 : Nat.Prime 293396916992260827048168647263518721 :=
  certify _ 21 (.mul 74 p2 (.mul 4 p3 (.mul 1 p5 (.mul 1 p97 (.mul 1 p607 (.mul 1 p643 (.mul 1 p1013 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p467 : Nat.Prime 467 :=
  by norm_num

private theorem p880190751024582274684112490643587073 : Nat.Prime 880190751024582274684112490643587073 :=
  certify _ 5 (.mul 73 p2 (.mul 1 p3 (.mul 1 p41 (.mul 1 p43 (.mul 1 p103 (.mul 1 p337 (.mul 1 p467 (.mul 1 p1087 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2640572253131038574222512007663321089 : Nat.Prime 2640572253131038574222512007663321089 :=
  certify _ 7 (.mul 73 p2 (.mul 3 p3 (.mul 1 p19 (.mul 1 p53 (.mul 1 p151 (.mul 1 p337 (.mul 1 p397 (.mul 1 p509 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p491 : Nat.Prime 491 :=
  by norm_num

private theorem p4447 : Nat.Prime 4447 :=
  certify _ 3 (.mul 1 p2 (.mul 2 p3 (.mul 1 p13 (.mul 1 p19 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p13367 : Nat.Prime 13367 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p41 (.mul 1 p163 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p40111 : Nat.Prime 40111 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p7 (.mul 1 p191 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p557 : Nat.Prime 557 :=
  by norm_num

private theorem p3343 : Nat.Prime 3343 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p3 (.mul 1 p557 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p120349 : Nat.Prime 120349 :=
  certify _ 6 (.mul 2 p2 (.mul 2 p3 (.mul 1 p3343 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3761 : Nat.Prime 3761 :=
  certify _ 3 (.mul 4 p2 (.mul 1 p5 (.mul 1 p47 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p30089 : Nat.Prime 30089 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p3761 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p361069 : Nat.Prime 361069 :=
  certify _ 6 (.mul 2 p2 (.mul 1 p3 (.mul 1 p30089 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1289 : Nat.Prime 1289 :=
  by norm_num

private theorem p2579 : Nat.Prime 2579 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p1289 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p36107 : Nat.Prime 36107 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p7 (.mul 1 p2579 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1083211 : Nat.Prime 1083211 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p36107 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3249641 : Nat.Prime 3249641 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p5 (.mul 1 p137 (.mul 1 p593 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p9748927 : Nat.Prime 9748927 :=
  certify _ 3 (.mul 1 p2 (.mul 2 p3 (.mul 1 p11 (.mul 1 p53 (.mul 1 p929 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3371 : Nat.Prime 3371 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p5 (.mul 1 p337 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p29246797 : Nat.Prime 29246797 :=
  certify _ 2 (.mul 2 p2 (.mul 2 p3 (.mul 1 p241 (.mul 1 p3371 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p28843 : Nat.Prime 28843 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p19 (.mul 1 p23 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p87740407 : Nat.Prime 87740407 :=
  certify _ 5 (.mul 1 p2 (.mul 2 p3 (.mul 2 p13 (.mul 1 p28843 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1566793 : Nat.Prime 1566793 :=
  certify _ 5 (.mul 3 p2 (.mul 2 p3 (.mul 1 p47 (.mul 1 p463 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p65805307 : Nat.Prime 65805307 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p1566793 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p263221229 : Nat.Prime 263221229 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p65805307 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p7311701 : Nat.Prime 7311701 :=
  certify _ 2 (.mul 2 p2 (.mul 2 p5 (.mul 1 p11 (.mul 2 p17 (.mul 1 p23 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p789663709 : Nat.Prime 789663709 :=
  certify _ 2 (.mul 2 p2 (.mul 3 p3 (.mul 1 p7311701 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p324697 : Nat.Prime 324697 :=
  certify _ 5 (.mul 3 p2 (.mul 1 p3 (.mul 1 p83 (.mul 1 p163 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1298789 : Nat.Prime 1298789 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p324697 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p2368991137 : Nat.Prime 2368991137 :=
  certify _ 5 (.mul 5 p2 (.mul 1 p3 (.mul 1 p19 (.mul 1 p1298789 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p13451 : Nat.Prime 13451 :=
  certify _ 2 (.mul 1 p2 (.mul 2 p5 (.mul 1 p269 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2286671 : Nat.Prime 2286671 :=
  certify _ 21 (.mul 1 p2 (.mul 1 p5 (.mul 1 p17 (.mul 1 p13451 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p7106973469 : Nat.Prime 7106973469 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p37 (.mul 1 p2286671 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p46349827 : Nat.Prime 46349827 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p37 (.mul 1 p281 (.mul 1 p743 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p21320920421 : Nat.Prime 21320920421 :=
  certify _ 3 (.mul 2 p2 (.mul 1 p5 (.mul 1 p23 (.mul 1 p46349827 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1433 : Nat.Prime 1433 :=
  by norm_num

private theorem p1954613 : Nat.Prime 1954613 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p11 (.mul 1 p31 (.mul 1 p1433 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p11727679 : Nat.Prime 11727679 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p1954613 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p63962761267 : Nat.Prime 63962761267 :=
  certify _ 2 (.mul 1 p2 (.mul 3 p3 (.mul 1 p101 (.mul 1 p11727679 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p383 : Nat.Prime 383 :=
  by norm_num

private theorem p541 : Nat.Prime 541 :=
  by norm_num

private theorem p821 : Nat.Prime 821 :=
  by norm_num

private theorem p2664967 : Nat.Prime 2664967 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p3 (.mul 1 p541 (.mul 1 p821 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p191888283869 : Nat.Prime 191888283869 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p47 (.mul 1 p383 (.mul 1 p2664967 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3797 : Nat.Prime 3797 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p13 (.mul 1 p73 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p318949 : Nat.Prime 318949 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p3797 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3189491 : Nat.Prime 3189491 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p5 (.mul 1 p318949 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p575664851609 : Nat.Prime 575664851609 :=
  certify _ 15 (.mul 3 p2 (.mul 1 p7 (.mul 1 p11 (.mul 1 p293 (.mul 1 p3189491 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p12241 : Nat.Prime 12241 :=
  certify _ 7 (.mul 4 p2 (.mul 2 p3 (.mul 1 p5 (.mul 1 p17 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p43174863871 : Nat.Prime 43174863871 :=
  certify _ 15 (.mul 1 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p89 (.mul 1 p1321 (.mul 1 p12241 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1726994554841 : Nat.Prime 1726994554841 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p5 (.mul 1 p43174863871 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2903 : Nat.Prime 2903 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p1451 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p3361 : Nat.Prime 3361 :=
  certify _ 22 (.mul 5 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p7 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p201661 : Nat.Prime 201661 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p3361 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p5180983664551 : Nat.Prime 5180983664551 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 2 p5 (.mul 1 p59 (.mul 1 p2903 (.mul 1 p201661 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p401 : Nat.Prime 401 :=
  by norm_num

private theorem p6449 : Nat.Prime 6449 :=
  certify _ 3 (.mul 4 p2 (.mul 1 p13 (.mul 1 p31 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p25648433983 : Nat.Prime 25648433983 :=
  certify _ 5 (.mul 1 p2 (.mul 2 p3 (.mul 1 p19 (.mul 1 p29 (.mul 1 p401 (.mul 1 p6449 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p15542950993699 : Nat.Prime 15542950993699 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p101 (.mul 1 p25648433983 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p18047 : Nat.Prime 18047 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p7 (.mul 1 p1289 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p10303 : Nat.Prime 10303 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p17 (.mul 1 p101 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p10014517 : Nat.Prime 10014517 :=
  certify _ 2 (.mul 2 p2 (.mul 5 p3 (.mul 1 p10303 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p46628852981143 : Nat.Prime 46628852981143 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p43 (.mul 1 p18047 (.mul 1 p10014517 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1327 : Nat.Prime 1327 :=
  by norm_num

private theorem p5309 : Nat.Prime 5309 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p1327 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p2409377 : Nat.Prime 2409377 :=
  certify _ 3 (.mul 5 p2 (.mul 1 p17 (.mul 1 p43 (.mul 1 p103 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p139886558943449 : Nat.Prime 139886558943449 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p1367 (.mul 1 p5309 (.mul 1 p2409377 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1231 : Nat.Prime 1231 :=
  by norm_num

private theorem p419659676836667 : Nat.Prime 419659676836667 :=
  certify _ 7 (.mul 1 p2 (.mul 1 p7 (.mul 1 p23 (.mul 1 p37 (.mul 1 p113 (.mul 1 p131 (.mul 1 p1231 (.mul 1 p1933 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1487 : Nat.Prime 1487 :=
  by norm_num

private theorem p1258979030518753 : Nat.Prime 1258979030518753 :=
  certify _ 5 (.mul 5 p2 (.mul 3 p3 (.mul 1 p29 (.mul 1 p79 (.mul 1 p619 (.mul 1 p691 (.mul 1 p1487 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3776937091694593 : Nat.Prime 3776937091694593 :=
  certify _ 5 (.mul 15 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p19 (.mul 1 p479 (.mul 1 p683 (.mul 1 p883 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p11330811275435329 : Nat.Prime 11330811275435329 :=
  certify _ 11 (.mul 6 p2 (.mul 1 p3 (.mul 1 p59 (.mul 2 p107 (.mul 1 p167 (.mul 1 p541 (.mul 1 p967 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1439 : Nat.Prime 1439 :=
  by norm_num

private theorem p33992433826830337 : Nat.Prime 33992433826830337 :=
  certify _ 7 (.mul 11 p2 (.mul 1 p3 (.mul 2 p11 (.mul 1 p13 (.mul 1 p67 (.mul 2 p191 (.mul 1 p1439 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p751 : Nat.Prime 751 :=
  by norm_num

private theorem p1877 : Nat.Prime 1877 :=
  by norm_num

private theorem p101977301481169921 : Nat.Prime 101977301481169921 :=
  certify _ 67 (.mul 10 p2 (.mul 1 p3 (.mul 1 p5 (.mul 2 p13 (.mul 1 p29 (.mul 2 p31 (.mul 1 p751 (.mul 1 p1877 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p305931904445104129 : Nat.Prime 305931904445104129 :=
  certify _ 14 (.mul 14 p2 (.mul 2 p3 (.mul 1 p23 (.mul 1 p307 (.mul 1 p379 (.mul 1 p389 (.mul 1 p1993 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p917795713358233601 : Nat.Prime 917795713358233601 :=
  certify _ 3 (.mul 19 p2 (.mul 2 p5 (.mul 1 p11 (.mul 1 p101 (.mul 1 p211 (.mul 1 p281 (.mul 1 p1063 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p317 : Nat.Prime 317 :=
  by norm_num

private theorem p1399 : Nat.Prime 1399 :=
  by norm_num

private theorem p2753387140141744129 : Nat.Prime 2753387140141744129 :=
  certify _ 17 (.mul 16 p2 (.mul 3 p3 (.mul 1 p11 (.mul 1 p307 (.mul 1 p317 (.mul 1 p1039 (.mul 1 p1399 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p641 : Nat.Prime 641 :=
  by norm_num

private theorem p8260161420476055553 : Nat.Prime 8260161420476055553 :=
  certify _ 5 (.mul 15 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p11 (.mul 1 p59 (.mul 1 p83 (.mul 1 p509 (.mul 1 p641 (.mul 1 p683 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p24780484261602263041 : Nat.Prime 24780484261602263041 :=
  certify _ 37 (.mul 17 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p7 (.mul 2 p11 (.mul 1 p17 (.mul 1 p19 (.mul 1 p29 (.mul 1 p67 (.mul 1 p131 (.mul 1 p181 .one))))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p74341452789228503041 : Nat.Prime 74341452789228503041 :=
  certify _ 13 (.mul 20 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p43 (.mul 1 p61 (.mul 2 p79 (.mul 1 p179 (.mul 1 p1613 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1019 : Nat.Prime 1019 :=
  by norm_num

private theorem p223024358380488622081 : Nat.Prime 223024358380488622081 :=
  certify _ 14 (.mul 20 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p113 (.mul 1 p313 (.mul 1 p397 (.mul 1 p991 (.mul 1 p1019 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p669073075156656586753 : Nat.Prime 669073075156656586753 :=
  certify _ 5 (.mul 22 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p31 (.mul 1 p89 (.mul 1 p107 (.mul 1 p227 (.mul 1 p263 (.mul 1 p431 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2007219225573254496257 : Nat.Prime 2007219225573254496257 :=
  certify _ 3 (.mul 23 p2 (.mul 1 p23 (.mul 1 p43 (.mul 1 p283 (.mul 1 p449 (.mul 1 p1361 (.mul 1 p1399 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1783 : Nat.Prime 1783 :=
  by norm_num

private theorem p6021657677328147283969 : Nat.Prime 6021657677328147283969 :=
  certify _ 29 (.mul 26 p2 (.mul 2 p3 (.mul 1 p7 (.mul 1 p11 (.mul 1 p17 (.mul 1 p67 (.mul 1 p103 (.mul 1 p619 (.mul 1 p1783 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p839 : Nat.Prime 839 :=
  by norm_num

private theorem p1999 : Nat.Prime 1999 :=
  by norm_num

private theorem p18064973032883163758593 : Nat.Prime 18064973032883163758593 :=
  certify _ 5 (.mul 26 p2 (.mul 3 p3 (.mul 1 p13 (.mul 1 p19 (.mul 1 p41 (.mul 1 p587 (.mul 1 p839 (.mul 1 p1999 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p54194919100711276904449 : Nat.Prime 54194919100711276904449 :=
  certify _ 7 (.mul 34 p2 (.mul 1 p3 (.mul 1 p19 (.mul 1 p59 (.mul 1 p467 (.mul 1 p1097 (.mul 1 p1831 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p162584757303087313453057 : Nat.Prime 162584757303087313453057 :=
  certify _ 5 (.mul 33 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p47 (.mul 1 p71 (.mul 1 p433 (.mul 1 p541 (.mul 1 p1153 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p487754271910644919828481 : Nat.Prime 487754271910644919828481 :=
  certify _ 3 (.mul 35 p2 (.mul 1 p5 (.mul 2 p7 (.mul 1 p19 (.mul 1 p31 (.mul 1 p107 (.mul 1 p829 (.mul 1 p1109 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1463262815862630614302721 : Nat.Prime 1463262815862630614302721 :=
  certify _ 3 (.mul 33 p2 (.mul 1 p5 (.mul 1 p47 (.mul 1 p59 (.mul 1 p211 (.mul 1 p241 (.mul 1 p307 (.mul 1 p787 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1033 : Nat.Prime 1033 :=
  by norm_num

private theorem p4389788447803112654110721 : Nat.Prime 4389788447803112654110721 :=
  certify _ 3 (.mul 36 p2 (.mul 1 p5 (.mul 1 p7 (.mul 1 p13 (.mul 1 p127 (.mul 1 p661 (.mul 1 p1033 (.mul 1 p1619 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1597 : Nat.Prime 1597 :=
  by norm_num

private theorem p13169365344023346486968321 : Nat.Prime 13169365344023346486968321 :=
  certify _ 3 (.mul 38 p2 (.mul 1 p5 (.mul 1 p37 (.mul 1 p43 (.mul 1 p61 (.mul 1 p211 (.mul 1 p293 (.mul 1 p1597 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p499 : Nat.Prime 499 :=
  by norm_num

private theorem p1483 : Nat.Prime 1483 :=
  by norm_num

private theorem p39508096034136571565309953 : Nat.Prime 39508096034136571565309953 :=
  certify _ 5 (.mul 38 p2 (.mul 1 p3 (.mul 1 p41 (.mul 1 p73 (.mul 1 p97 (.mul 1 p223 (.mul 1 p499 (.mul 1 p1483 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1129 : Nat.Prime 1129 :=
  by norm_num

private theorem p118524288105398462178131969 : Nat.Prime 118524288105398462178131969 :=
  certify _ 6 (.mul 42 p2 (.mul 2 p7 (.mul 1 p13 (.mul 1 p167 (.mul 1 p457 (.mul 1 p491 (.mul 1 p1129 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p355572864378258419875840001 : Nat.Prime 355572864378258419875840001 :=
  certify _ 6 (.mul 41 p2 (.mul 4 p5 (.mul 1 p11 (.mul 1 p13 (.mul 1 p17 (.mul 1 p23 (.mul 1 p103 (.mul 1 p167 (.mul 1 p269 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1066718593161711095484776449 : Nat.Prime 1066718593161711095484776449 :=
  certify _ 11 (.mul 44 p2 (.mul 1 p3 (.mul 1 p137 (.mul 1 p163 (.mul 1 p379 (.mul 1 p1367 (.mul 1 p1747 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3200155779556715891469058049 : Nat.Prime 3200155779556715891469058049 :=
  certify _ 7 (.mul 45 p2 (.mul 1 p23 (.mul 1 p43 (.mul 1 p383 (.mul 1 p443 (.mul 1 p631 (.mul 1 p859 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p9600467339031772650736189441 : Nat.Prime 9600467339031772650736189441 :=
  certify _ 22 (.mul 45 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p31 (.mul 1 p79 (.mul 1 p103 (.mul 1 p163 (.mul 1 p227 (.mul 1 p1949 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p28801402021583612377720422401 : Nat.Prime 28801402021583612377720422401 :=
  certify _ 3 (.mul 47 p2 (.mul 2 p5 (.mul 1 p7 (.mul 2 p31 (.mul 1 p37 (.mul 1 p109 (.mul 1 p181 (.mul 1 p1667 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p86404206067425553099354275841 : Nat.Prime 86404206067425553099354275841 :=
  certify _ 11 (.mul 51 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p7 (.mul 1 p43 (.mul 1 p101 (.mul 1 p181 (.mul 1 p397 (.mul 1 p1171 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1453 : Nat.Prime 1453 :=
  by norm_num

private theorem p259212618214574863980504809473 : Nat.Prime 259212618214574863980504809473 :=
  certify _ 5 (.mul 50 p2 (.mul 1 p3 (.mul 1 p13 (.mul 1 p73 (.mul 1 p163 (.mul 1 p557 (.mul 1 p613 (.mul 1 p1453 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1021 : Nat.Prime 1021 :=
  by norm_num

private theorem p777637854678025132603474968577 : Nat.Prime 777637854678025132603474968577 :=
  certify _ 7 (.mul 52 p2 (.mul 3 p3 (.mul 1 p41 (.mul 1 p283 (.mul 1 p461 (.mul 1 p1021 (.mul 1 p1171 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2332913564098778613656856821761 : Nat.Prime 2332913564098778613656856821761 :=
  certify _ 41 (.mul 56 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p7 (.mul 1 p13 (.mul 1 p47 (.mul 1 p619 (.mul 1 p701 (.mul 1 p1163 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p6998740692323033179561622765569 : Nat.Prime 6998740692323033179561622765569 :=
  certify _ 7 (.mul 55 p2 (.mul 1 p3 (.mul 1 p13 (.mul 1 p179 (.mul 1 p229 (.mul 1 p257 (.mul 1 p431 (.mul 1 p1097 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1997 : Nat.Prime 1997 :=
  by norm_num

private theorem p20996222077944146872409090162689 : Nat.Prime 20996222077944146872409090162689 :=
  certify _ 11 (.mul 57 p2 (.mul 2 p3 (.mul 1 p109 (.mul 1 p197 (.mul 1 p227 (.mul 1 p1663 (.mul 1 p1997 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p62988666235774104546173276651521 : Nat.Prime 62988666235774104546173276651521 :=
  certify _ 17 (.mul 59 p2 (.mul 5 p3 (.mul 1 p5 (.mul 1 p7 (.mul 1 p11 (.mul 1 p37 (.mul 1 p223 (.mul 1 p353 (.mul 1 p401 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p853 : Nat.Prime 853 :=
  by norm_num

private theorem p188965998742174554262032510615553 : Nat.Prime 188965998742174554262032510615553 :=
  certify _ 5 (.mul 60 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p17 (.mul 1 p29 (.mul 1 p67 (.mul 1 p439 (.mul 1 p631 (.mul 1 p853 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p566897996343371104356496866017281 : Nat.Prime 566897996343371104356496866017281 :=
  certify _ 17 (.mul 61 p2 (.mul 3 p3 (.mul 1 p5 (.mul 1 p41 (.mul 1 p331 (.mul 1 p379 (.mul 1 p523 (.mul 1 p677 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1700693989192327062924664753881089 : Nat.Prime 1700693989192327062924664753881089 :=
  certify _ 3 (.mul 68 p2 (.mul 2 p7 (.mul 1 p337 (.mul 1 p463 (.mul 1 p709 (.mul 1 p1063 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p5102081967635936982833569988608001 : Nat.Prime 5102081967635936982833569988608001 :=
  certify _ 3 (.mul 66 p2 (.mul 3 p5 (.mul 1 p11 (.mul 1 p19 (.mul 1 p103 (.mul 1 p139 (.mul 1 p223 (.mul 1 p829 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p15306245902933046094393544632434689 : Nat.Prime 15306245902933046094393544632434689 :=
  certify _ 7 (.mul 66 p2 (.mul 1 p3 (.mul 1 p13 (.mul 1 p19 (.mul 1 p23 (.mul 1 p29 (.mul 1 p577 (.mul 1 p773 (.mul 1 p941 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p45918737710294874079653299180535809 : Nat.Prime 45918737710294874079653299180535809 :=
  certify _ 7 (.mul 68 p2 (.mul 1 p3 (.mul 2 p29 (.mul 1 p173 (.mul 1 p419 (.mul 1 p563 (.mul 1 p1511 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1373 : Nat.Prime 1373 :=
  by norm_num

private theorem p137756213160880798990242704586178561 : Nat.Prime 137756213160880798990242704586178561 :=
  certify _ 17 (.mul 69 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p7 (.mul 2 p11 (.mul 1 p13 (.mul 1 p23 (.mul 1 p101 (.mul 1 p443 (.mul 1 p1373 .one)))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1277 : Nat.Prime 1277 :=
  by norm_num

private theorem p413268639503827523308691700892827649 : Nat.Prime 413268639503827523308691700892827649 :=
  certify _ 11 (.mul 71 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p97 (.mul 1 p131 (.mul 1 p293 (.mul 1 p1277 (.mul 1 p1753 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1427 : Nat.Prime 1427 :=
  by norm_num

private theorem p1239805919011479649582588833436794881 : Nat.Prime 1239805919011479649582588833436794881 :=
  certify _ 3 (.mul 72 p2 (.mul 1 p5 (.mul 1 p7 (.mul 1 p19 (.mul 1 p61 (.mul 1 p67 (.mul 1 p139 (.mul 1 p487 (.mul 1 p1427 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p193 : Nat.Prime 193 :=
  by norm_num

private theorem p3719417757269541964097431787274240001 : Nat.Prime 3719417757269541964097431787274240001 :=
  certify _ 11 (.mul 74 p2 (.mul 2 p3 (.mul 4 p5 (.mul 1 p17 (.mul 1 p83 (.mul 1 p191 (.mul 1 p193 (.mul 1 p673 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1151 : Nat.Prime 1151 :=
  by norm_num

private theorem p3457 : Nat.Prime 3457 :=
  certify _ 7 (.mul 7 p2 (.mul 3 p3 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p10391 : Nat.Prime 10391 :=
  certify _ 19 (.mul 1 p2 (.mul 1 p5 (.mul 1 p1039 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p31177 : Nat.Prime 31177 :=
  certify _ 7 (.mul 3 p2 (.mul 2 p3 (.mul 1 p433 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p93553 : Nat.Prime 93553 :=
  certify _ 5 (.mul 4 p2 (.mul 1 p3 (.mul 1 p1949 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p280673 : Nat.Prime 280673 :=
  certify _ 3 (.mul 5 p2 (.mul 2 p7 (.mul 1 p179 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p42101 : Nat.Prime 42101 :=
  certify _ 2 (.mul 2 p2 (.mul 2 p5 (.mul 1 p421 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p842021 : Nat.Prime 842021 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p5 (.mul 1 p42101 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p90217 : Nat.Prime 90217 :=
  certify _ 22 (.mul 3 p2 (.mul 2 p3 (.mul 1 p7 (.mul 1 p179 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2526077 : Nat.Prime 2526077 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p7 (.mul 1 p90217 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p7069 : Nat.Prime 7069 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p19 (.mul 1 p31 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p28277 : Nat.Prime 28277 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p7069 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p3789119 : Nat.Prime 3789119 :=
  certify _ 11 (.mul 1 p2 (.mul 1 p67 (.mul 1 p28277 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p7578239 : Nat.Prime 7578239 :=
  certify _ 7 (.mul 1 p2 (.mul 1 p3789119 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p1973 : Nat.Prime 1973 :=
  by norm_num

private theorem p3947 : Nat.Prime 3947 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p1973 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p1420921 : Nat.Prime 1420921 :=
  certify _ 7 (.mul 3 p2 (.mul 2 p3 (.mul 1 p5 (.mul 1 p3947 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p22734737 : Nat.Prime 22734737 :=
  certify _ 3 (.mul 4 p2 (.mul 1 p1420921 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p1217933 : Nat.Prime 1217933 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p43 (.mul 1 p73 (.mul 1 p97 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p68204249 : Nat.Prime 68204249 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p7 (.mul 1 p1217933 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p17051063 : Nat.Prime 17051063 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p7 (.mul 1 p1217933 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p204612757 : Nat.Prime 204612757 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p17051063 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2341 : Nat.Prime 2341 :=
  certify _ 7 (.mul 2 p2 (.mul 2 p3 (.mul 1 p5 (.mul 1 p13 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p21851 : Nat.Prime 21851 :=
  certify _ 6 (.mul 1 p2 (.mul 2 p5 (.mul 1 p19 (.mul 1 p23 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p613838293 : Nat.Prime 613838293 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p2341 (.mul 1 p21851 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p112507 : Nat.Prime 112507 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p17 (.mul 1 p1103 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p7425463 : Nat.Prime 7425463 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p112507 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p29701853 : Nat.Prime 29701853 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p7425463 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p1841514887 : Nat.Prime 1841514887 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p31 (.mul 1 p29701853 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p11657 : Nat.Prime 11657 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p31 (.mul 1 p47 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p93257 : Nat.Prime 93257 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p11657 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p5524544681 : Nat.Prime 5524544681 :=
  certify _ 3 (.mul 3 p2 (.mul 1 p5 (.mul 1 p1481 (.mul 1 p93257 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2273 : Nat.Prime 2273 :=
  certify _ 3 (.mul 5 p2 (.mul 1 p71 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p33757 : Nat.Prime 33757 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p29 (.mul 1 p97 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p607627 : Nat.Prime 607627 :=
  certify _ 2 (.mul 1 p2 (.mul 2 p3 (.mul 1 p33757 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p16573634053 : Nat.Prime 16573634053 :=
  certify _ 5 (.mul 2 p2 (.mul 1 p3 (.mul 1 p2273 (.mul 1 p607627 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1031 : Nat.Prime 1031 :=
  by norm_num

private theorem p2063 : Nat.Prime 2063 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p1031 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p4127 : Nat.Prime 4127 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p2063 .one)) rfl (by decide +kernel) (by decide +kernel)

private theorem p148573 : Nat.Prime 148573 :=
  certify _ 5 (.mul 2 p2 (.mul 2 p3 (.mul 1 p4127 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p891439 : Nat.Prime 891439 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p148573 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p99841169 : Nat.Prime 99841169 :=
  certify _ 6 (.mul 4 p2 (.mul 1 p7 (.mul 1 p891439 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p49720902163 : Nat.Prime 49720902163 :=
  certify _ 7 (.mul 1 p2 (.mul 1 p3 (.mul 1 p83 (.mul 1 p99841169 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2347 : Nat.Prime 2347 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p17 (.mul 1 p23 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p281641 : Nat.Prime 281641 :=
  certify _ 11 (.mul 3 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p2347 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1912342391 : Nat.Prime 1912342391 :=
  certify _ 11 (.mul 1 p2 (.mul 1 p5 (.mul 1 p7 (.mul 1 p97 (.mul 1 p281641 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p149162706499 : Nat.Prime 149162706499 :=
  certify _ 7 (.mul 1 p2 (.mul 1 p3 (.mul 1 p13 (.mul 1 p1912342391 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3527 : Nat.Prime 3527 :=
  certify _ 5 (.mul 1 p2 (.mul 1 p41 (.mul 1 p43 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p63487 : Nat.Prime 63487 :=
  certify _ 3 (.mul 1 p2 (.mul 2 p3 (.mul 1 p3527 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p447488119501 : Nat.Prime 447488119501 :=
  certify _ 6 (.mul 2 p2 (.mul 1 p3 (.mul 3 p5 (.mul 1 p37 (.mul 1 p127 (.mul 1 p63487 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p11551 : Nat.Prime 11551 :=
  certify _ 7 (.mul 1 p2 (.mul 1 p3 (.mul 2 p5 (.mul 1 p7 (.mul 1 p11 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p60343 : Nat.Prime 60343 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p89 (.mul 1 p113 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1342464358519 : Nat.Prime 1342464358519 :=
  certify _ 3 (.mul 1 p2 (.mul 2 p3 (.mul 1 p107 (.mul 1 p11551 (.mul 1 p60343 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p17971 : Nat.Prime 17971 :=
  certify _ 3 (.mul 1 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p599 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p46747 : Nat.Prime 46747 :=
  certify _ 2 (.mul 1 p2 (.mul 2 p3 (.mul 2 p7 (.mul 1 p53 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p4027393075579 : Nat.Prime 4027393075579 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p17 (.mul 1 p47 (.mul 1 p17971 (.mul 1 p46747 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p540149 : Nat.Prime 540149 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p7 (.mul 1 p101 (.mul 1 p191 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p12082179226867 : Nat.Prime 12082179226867 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p151 (.mul 1 p3527 (.mul 1 p540149 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3911 : Nat.Prime 3911 :=
  certify _ 13 (.mul 1 p2 (.mul 1 p5 (.mul 1 p17 (.mul 1 p23 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p36246537680629 : Nat.Prime 36246537680629 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p31 (.mul 1 p61 (.mul 1 p107 (.mul 1 p347 (.mul 1 p3911 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2521 : Nat.Prime 2521 :=
  certify _ 17 (.mul 3 p2 (.mul 2 p3 (.mul 1 p5 (.mul 1 p7 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p574789 : Nat.Prime 574789 :=
  certify _ 2 (.mul 2 p2 (.mul 1 p3 (.mul 1 p19 (.mul 1 p2521 .one)))) rfl (by decide +kernel) (by decide +kernel)

private theorem p591193 : Nat.Prime 591193 :=
  certify _ 13 (.mul 3 p2 (.mul 3 p3 (.mul 1 p7 (.mul 1 p17 (.mul 1 p23 .one))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p5911931 : Nat.Prime 5911931 :=
  certify _ 2 (.mul 1 p2 (.mul 1 p5 (.mul 1 p591193 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p108739613041889 : Nat.Prime 108739613041889 :=
  certify _ 3 (.mul 5 p2 (.mul 1 p574789 (.mul 1 p5911931 .one))) rfl (by decide +kernel) (by decide +kernel)

private theorem p326218839139649 : Nat.Prime 326218839139649 :=
  certify _ 3 (.mul 6 p2 (.mul 1 p7 (.mul 3 p13 (.mul 1 p373 (.mul 1 p449 (.mul 1 p1979 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p978656517450977 : Nat.Prime 978656517450977 :=
  certify _ 3 (.mul 5 p2 (.mul 1 p7 (.mul 1 p13 (.mul 1 p59 (.mul 1 p73 (.mul 1 p173 (.mul 1 p367 (.mul 1 p1229 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p863 : Nat.Prime 863 :=
  by norm_num

private theorem p2935969552365121 : Nat.Prime 2935969552365121 :=
  certify _ 7 (.mul 6 p2 (.mul 5 p3 (.mul 1 p5 (.mul 1 p41 (.mul 1 p863 (.mul 2 p1033 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p8807908657340641 : Nat.Prime 8807908657340641 :=
  certify _ 11 (.mul 5 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p29 (.mul 1 p53 (.mul 1 p71 (.mul 1 p283 (.mul 1 p367 (.mul 1 p1619 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p26423725974632449 : Nat.Prime 26423725974632449 :=
  certify _ 39 (.mul 11 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p11 (.mul 1 p23 (.mul 1 p31 (.mul 1 p71 (.mul 1 p739 (.mul 1 p1493 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p79271177936645633 : Nat.Prime 79271177936645633 :=
  certify _ 3 (.mul 9 p2 (.mul 1 p7 (.mul 1 p113 (.mul 1 p281 (.mul 1 p523 (.mul 1 p673 (.mul 1 p1979 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p237813533812899841 : Nat.Prime 237813533812899841 :=
  certify _ 7 (.mul 14 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p641 (.mul 1 p1019 (.mul 1 p1021 (.mul 1 p1451 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p713440601456422913 : Nat.Prime 713440601456422913 :=
  certify _ 3 (.mul 12 p2 (.mul 1 p59 (.mul 1 p61 (.mul 1 p101 (.mul 1 p433 (.mul 1 p839 (.mul 1 p1319 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2140321804476456961 : Nat.Prime 2140321804476456961 :=
  certify _ 14 (.mul 13 p2 (.mul 3 p3 (.mul 1 p5 (.mul 1 p61 (.mul 1 p79 (.mul 1 p419 (.mul 1 p739 (.mul 1 p1297 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p359 : Nat.Prime 359 :=
  by norm_num

private theorem p6420965413906481153 : Nat.Prime 6420965413906481153 :=
  certify _ 3 (.mul 16 p2 (.mul 2 p11 (.mul 1 p13 (.mul 1 p359 (.mul 1 p419 (.mul 1 p547 (.mul 1 p757 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p19262896241999872001 : Nat.Prime 19262896241999872001 :=
  certify _ 3 (.mul 18 p2 (.mul 3 p5 (.mul 1 p7 (.mul 1 p11 (.mul 1 p79 (.mul 1 p233 (.mul 1 p241 (.mul 1 p1721 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p881 : Nat.Prime 881 :=
  by norm_num

private theorem p57788688728064000001 : Nat.Prime 57788688728064000001 :=
  certify _ 17 (.mul 21 p2 (.mul 1 p3 (.mul 6 p5 (.mul 1 p7 (.mul 1 p19 (.mul 1 p29 (.mul 1 p173 (.mul 1 p881 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p173366066208366919681 : Nat.Prime 173366066208366919681 :=
  certify _ 33 (.mul 20 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p13 (.mul 1 p23 (.mul 1 p29 (.mul 1 p67 (.mul 1 p71 (.mul 1 p353 (.mul 1 p757 .one)))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p520098198631848345601 : Nat.Prime 520098198631848345601 :=
  certify _ 17 (.mul 21 p2 (.mul 3 p3 (.mul 2 p5 (.mul 2 p7 (.mul 2 p13 (.mul 1 p79 (.mul 1 p463 (.mul 1 p1213 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1560294596126741364737 : Nat.Prime 1560294596126741364737 :=
  certify _ 5 (.mul 27 p2 (.mul 1 p7 (.mul 1 p11 (.mul 1 p17 (.mul 1 p73 (.mul 1 p163 (.mul 1 p673 (.mul 1 p1109 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p4680883788560612720641 : Nat.Prime 4680883788560612720641 :=
  certify _ 29 (.mul 27 p2 (.mul 8 p3 (.mul 1 p5 (.mul 2 p7 (.mul 1 p71 (.mul 1 p431 (.mul 1 p709 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p907 : Nat.Prime 907 :=
  by norm_num

private theorem p14042651366560494518273 : Nat.Prime 14042651366560494518273 :=
  certify _ 5 (.mul 26 p2 (.mul 1 p19 (.mul 1 p41 (.mul 1 p83 (.mul 1 p907 (.mul 1 p1877 (.mul 1 p1901 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1951 : Nat.Prime 1951 :=
  by norm_num

private theorem p42127954103499642372097 : Nat.Prime 42127954103499642372097 :=
  certify _ 7 (.mul 31 p2 (.mul 3 p3 (.mul 1 p29 (.mul 1 p47 (.mul 1 p199 (.mul 1 p1373 (.mul 1 p1951 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p126383862322254789476353 : Nat.Prime 126383862322254789476353 :=
  certify _ 7 (.mul 29 p2 (.mul 3 p3 (.mul 1 p83 (.mul 1 p131 (.mul 1 p691 (.mul 1 p991 (.mul 1 p1171 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p379151586967696913203201 : Nat.Prime 379151586967696913203201 :=
  certify _ 53 (.mul 32 p2 (.mul 2 p3 (.mul 2 p5 (.mul 1 p17 (.mul 1 p19 (.mul 1 p593 (.mul 1 p1259 (.mul 1 p1627 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1931 : Nat.Prime 1931 :=
  by norm_num

private theorem p1137454760912861790208001 : Nat.Prime 1137454760912861790208001 :=
  certify _ 3 (.mul 34 p2 (.mul 3 p5 (.mul 1 p353 (.mul 1 p647 (.mul 1 p1201 (.mul 1 p1931 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3412364282959844905844737 : Nat.Prime 3412364282959844905844737 :=
  certify _ 5 (.mul 35 p2 (.mul 1 p3 (.mul 1 p13 (.mul 1 p29 (.mul 1 p269 (.mul 1 p359 (.mul 1 p857 (.mul 1 p1061 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1549 : Nat.Prime 1549 :=
  by norm_num

private theorem p10237092850364253372153857 : Nat.Prime 10237092850364253372153857 :=
  certify _ 3 (.mul 36 p2 (.mul 1 p67 (.mul 1 p719 (.mul 1 p1399 (.mul 1 p1427 (.mul 1 p1549 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1301 : Nat.Prime 1301 :=
  by norm_num

private theorem p30711278553752822341435393 : Nat.Prime 30711278553752822341435393 :=
  certify _ 5 (.mul 38 p2 (.mul 1 p3 (.mul 1 p7 (.mul 1 p13 (.mul 1 p311 (.mul 1 p577 (.mul 1 p1301 (.mul 1 p1753 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p92133835662250501390467073 : Nat.Prime 92133835662250501390467073 :=
  certify _ 5 (.mul 39 p2 (.mul 4 p3 (.mul 1 p43 (.mul 1 p109 (.mul 1 p463 (.mul 1 p523 (.mul 1 p1823 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1459 : Nat.Prime 1459 :=
  by norm_num

private theorem p276401506997134742228303873 : Nat.Prime 276401506997134742228303873 :=
  certify _ 3 (.mul 40 p2 (.mul 2 p7 (.mul 1 p71 (.mul 1 p191 (.mul 1 p199 (.mul 1 p1303 (.mul 1 p1459 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p829204521047513404561948673 : Nat.Prime 829204521047513404561948673 :=
  certify _ 3 (.mul 43 p2 (.mul 1 p17 (.mul 1 p37 (.mul 1 p47 (.mul 1 p107 (.mul 1 p271 (.mul 1 p277 (.mul 1 p397 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2487613563217034325490925569 : Nat.Prime 2487613563217034325490925569 :=
  certify _ 14 (.mul 44 p2 (.mul 1 p3 (.mul 1 p89 (.mul 1 p607 (.mul 1 p857 (.mul 2 p1009 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p7462840690053629785355059201 : Nat.Prime 7462840690053629785355059201 :=
  certify _ 7 (.mul 47 p2 (.mul 1 p3 (.mul 2 p5 (.mul 1 p19 (.mul 1 p199 (.mul 1 p269 (.mul 1 p389 (.mul 1 p1787 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p22388522071674521043326730241 : Nat.Prime 22388522071674521043326730241 :=
  certify _ 22 (.mul 48 p2 (.mul 4 p3 (.mul 1 p5 (.mul 1 p409 (.mul 1 p433 (.mul 1 p859 (.mul 1 p1291 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p67165566218532430189655228417 : Nat.Prime 67165566218532430189655228417 :=
  certify _ 3 (.mul 48 p2 (.mul 1 p59 (.mul 1 p103 (.mul 1 p107 (.mul 1 p353 (.mul 1 p701 (.mul 1 p1483 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p201496698660190117763953459201 : Nat.Prime 201496698660190117763953459201 :=
  certify _ 41 (.mul 54 p2 (.mul 1 p3 (.mul 2 p5 (.mul 2 p23 (.mul 1 p29 (.mul 1 p67 (.mul 1 p373 (.mul 1 p389 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p604490096064391349556480049153 : Nat.Prime 604490096064391349556480049153 :=
  certify _ 5 (.mul 56 p2 (.mul 2 p3 (.mul 1 p7 (.mul 1 p43 (.mul 1 p59 (.mul 1 p167 (.mul 1 p467 (.mul 1 p673 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1193 : Nat.Prime 1193 :=
  by norm_num

private theorem p1813470288606712580853108572161 : Nat.Prime 1813470288606712580853108572161 :=
  certify _ 11 (.mul 58 p2 (.mul 1 p3 (.mul 1 p5 (.mul 1 p13 (.mul 1 p23 (.mul 1 p47 (.mul 1 p127 (.mul 1 p197 (.mul 1 p1193 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p5440410866171634686276338188289 : Nat.Prime 5440410866171634686276338188289 :=
  certify _ 13 (.mul 57 p2 (.mul 2 p3 (.mul 2 p11 (.mul 1 p89 (.mul 1 p317 (.mul 1 p709 (.mul 1 p1733 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1217 : Nat.Prime 1217 :=
  by norm_num

private theorem p16321232599472117138028849266689 : Nat.Prime 16321232599472117138028849266689 :=
  certify _ 41 (.mul 57 p2 (.mul 3 p3 (.mul 1 p7 (.mul 1 p47 (.mul 1 p131 (.mul 1 p211 (.mul 1 p379 (.mul 1 p1217 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p48963697799200482152407279599617 : Nat.Prime 48963697799200482152407279599617 :=
  certify _ 3 (.mul 59 p2 (.mul 1 p173 (.mul 1 p503 (.mul 1 p677 (.mul 1 p739 (.mul 1 p1951 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1621 : Nat.Prime 1621 :=
  by norm_num

private theorem p146891093406526788285135744663553 : Nat.Prime 146891093406526788285135744663553 :=
  certify _ 10 (.mul 61 p2 (.mul 2 p3 (.mul 2 p17 (.mul 1 p47 (.mul 1 p563 (.mul 1 p571 (.mul 1 p1621 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p440673280238748837791000671813633 : Nat.Prime 440673280238748837791000671813633 :=
  certify _ 20 (.mul 62 p2 (.mul 1 p3 (.mul 2 p7 (.mul 1 p11 (.mul 2 p13 (.mul 1 p17 (.mul 1 p71 (.mul 1 p211 (.mul 1 p1373 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p1567 : Nat.Prime 1567 :=
  by norm_num

private theorem p1322019840907645318195793895620609 : Nat.Prime 1322019840907645318195793895620609 :=
  certify _ 3 (.mul 63 p2 (.mul 2 p7 (.mul 1 p11 (.mul 1 p83 (.mul 1 p1129 (.mul 1 p1567 (.mul 1 p1811 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p3966059524633824949810917283987457 : Nat.Prime 3966059524633824949810917283987457 :=
  certify _ 3 (.mul 64 p2 (.mul 1 p7 (.mul 1 p29 (.mul 1 p137 (.mul 1 p173 (.mul 1 p181 (.mul 1 p239 (.mul 1 p1033 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p11898178575172031240997644638617601 : Nat.Prime 11898178575172031240997644638617601 :=
  certify _ 11 (.mul 66 p2 (.mul 1 p3 (.mul 2 p5 (.mul 1 p97 (.mul 1 p223 (.mul 1 p307 (.mul 2 p569 .one))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p35694535728895463450320228933697537 : Nat.Prime 35694535728895463450320228933697537 :=
  certify _ 3 (.mul 68 p2 (.mul 1 p139 (.mul 1 p751 (.mul 1 p769 (.mul 1 p941 (.mul 1 p1601 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p107083607197094190931300205499252737 : Nat.Prime 107083607197094190931300205499252737 :=
  certify _ 3 (.mul 69 p2 (.mul 1 p281 (.mul 1 p307 (.mul 1 p991 (.mul 1 p1427 (.mul 1 p1487 .one)))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p321250821605263729062246559858556929 : Nat.Prime 321250821605263729062246559858556929 :=
  certify _ 7 (.mul 72 p2 (.mul 1 p3 (.mul 1 p11 (.mul 1 p109 (.mul 1 p239 (.mul 1 p347 (.mul 1 p457 (.mul 1 p499 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p963752465009257097256943304690368513 : Nat.Prime 963752465009257097256943304690368513 :=
  certify _ 10 (.mul 72 p2 (.mul 3 p3 (.mul 1 p13 (.mul 1 p61 (.mul 1 p79 (.mul 1 p131 (.mul 1 p571 (.mul 1 p1613 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p2891257395058924743458320963545858049 : Nat.Prime 2891257395058924743458320963545858049 :=
  certify _ 21 (.mul 76 p2 (.mul 2 p3 (.mul 1 p17 (.mul 1 p43 (.mul 1 p97 (.mul 1 p157 (.mul 1 p617 (.mul 1 p619 .one)))))))) rfl (by decide +kernel) (by decide +kernel)

private theorem p8673772185390300753264396768620052481 : Nat.Prime 8673772185390300753264396768620052481 :=
  certify _ 26 (.mul 76 p2 (.mul 2 p3 (.mul 1 p5 (.mul 1 p11 (.mul 1 p23 (.mul 1 p37 (.mul 1 p157 (.mul 1 p997 (.mul 1 p1741 .one))))))))) rfl (by decide +kernel) (by decide +kernel)

private def row0 : List Candidate :=
  [node p7, node p23, node p71, node p223, node p673, node p2027, node p6089, node p18269,
   node p54829, node p164503, node p493523, node p1480571, node p4441721, node p13325171,
   node p39975553, node p119926691, node p359780077, node p1079340313, node p3238020943,
   node p9714062893, node p29142188683, node p87426566057, node p262279698173, node p786839094529,
   node p2360517283627, node p7081551850897, node p21244655552723, node p63733966658209,
   node p191201899974649, node p573605699929657, node p1720817099880313, node p5162451299671681,
   node p15487353899584321, node p46462061701658881, node p139386185112615937,
   node p418158555349411841, node p1254475666138316801, node p3763426998426501121,
   node p11290280995357458433, node p33870842986912284673, node p101612528961498120193,
   node p304837586891223072769, node p914512760686321336321, node p2743538282132750204929,
   node p8230614846513275207681, node p24691844541293380239361, node p74075533626524229959681,
   node p222226600882359049912321, node p666679802677482296967169,
   node p2000039408053951792152577, node p6000118224726291388563457,
   node p18000354674551814765936641, node p54001064026207891822215169,
   node p162003192088663041261961217, node p486009576281455953853808641,
   node p1458028728852515242723246081, node p4374086186854888856692457473,
   node p13122258560722486071081828353, node p39366775682298414446160117761,
   node p118100327052643666050353725441, node p354300981173260125382723502081,
   node p1062902943552825538414001520641, node p3188708830828334378787910189057,
   node p9566126493430164582960721821697, node p28698379481478867589755672985601,
   node p86095138450557751267600921264129, node p258285415359325193828878407172097,
   node p774856246095279780349279387779073, node p2324568738442844191545198584528897,
   node p6973706215373856224824700121907201, node p20921118648646411429330874114506753,
   node p62763355964665335853954431409192961, node p188290067919209017361809509376327681,
   node p564870203799894593290353287614169089, node p1694610611430693199380823388138242049]

private theorem bound0 : T 0 75 ≤ 1694610611430693199380823388138242049 :=
  follow row0 first0 (by decide +kernel)

private def row1 : List Candidate :=
  [node p11, node p37, node p113, node p347, node p1049, node p3163, node p9491, node p28477,
   node p85439, node p256337, node p769019, node p2307059, node p6921179, node p20763541,
   node p62290633, node p186871907, node p560615723, node p1681847191, node p5045541577,
   node p15136624739, node p45409874221, node p136229622677, node p408688868051,
   node p1226066604179, node p3678199812557, node p11034599437699, node p33103798313107,
   node p99311394939373, node p297934184821153, node p893802554474849, node p2681407663445377,
   node p8044222990397057, node p24132668972425217, node p72398006917789697,
   node p217194020757626881, node p651582062288674817, node p1954746186951294977,
   node p5864238561222623233, node p17592715685245747201, node p52778147055831613441,
   node p158334441169667227649, node p475003323561308848129, node p1425009970756190208001,
   node p4275029912290204844033, node p12825089737296067952641, node p38475269212904903147521,
   node p115425807654803925368833, node p346277423014947435053057,
   node p1038832269052399300116481, node p3116496807331659471912961,
   node p9349490422507849050488833, node p28048471268926523988508673,
   node p84145413828473898454220801, node p252436241495151823512666113,
   node p757308724623096734149509121, node p2271926174003474601502310401,
   node p6815778522347921097676029953, node p20447335568690567828645871617,
   node p61342006709125425508271521793, node p184026020132964680712427929601,
   node p552078060473196680589455917057, node p1656234181463349267547713175553,
   node p4968702545492123667456973602817, node p14906107637822280758209848279041,
   node p44718322915300852158082886664193, node p134154968763399869688914473123841,
   node p402464906292554451239902904320001, node p1207394718880981461809967218556929,
   node p3622184157443260988753808979918849, node p10866552473376008503145937869209601,
   node p32599657421727358220628431732736001, node p97798972279001194730287773857611777,
   node p293396916992260827048168647263518721, node p880190751024582274684112490643587073,
   node p2640572253131038574222512007663321089]

private theorem bound1 : T 1 75 ≤ 2640572253131038574222512007663321089 :=
  follow row1 first1 (by decide +kernel)

private def row2 : List Candidate :=
  [node p17, node p53, node p163, node p491, node p1481, node p4447, node p13367, node p40111,
   node p120349, node p361069, node p1083211, node p3249641, node p9748927, node p29246797,
   node p87740407, node p263221229, node p789663709, node p2368991137, node p7106973469,
   node p21320920421, node p63962761267, node p191888283869, node p575664851609,
   node p1726994554841, node p5180983664551, node p15542950993699, node p46628852981143,
   node p139886558943449, node p419659676836667, node p1258979030518753, node p3776937091694593,
   node p11330811275435329, node p33992433826830337, node p101977301481169921,
   node p305931904445104129, node p917795713358233601, node p2753387140141744129,
   node p8260161420476055553, node p24780484261602263041, node p74341452789228503041,
   node p223024358380488622081, node p669073075156656586753, node p2007219225573254496257,
   node p6021657677328147283969, node p18064973032883163758593, node p54194919100711276904449,
   node p162584757303087313453057, node p487754271910644919828481,
   node p1463262815862630614302721, node p4389788447803112654110721,
   node p13169365344023346486968321, node p39508096034136571565309953,
   node p118524288105398462178131969, node p355572864378258419875840001,
   node p1066718593161711095484776449, node p3200155779556715891469058049,
   node p9600467339031772650736189441, node p28801402021583612377720422401,
   node p86404206067425553099354275841, node p259212618214574863980504809473,
   node p777637854678025132603474968577, node p2332913564098778613656856821761,
   node p6998740692323033179561622765569, node p20996222077944146872409090162689,
   node p62988666235774104546173276651521, node p188965998742174554262032510615553,
   node p566897996343371104356496866017281, node p1700693989192327062924664753881089,
   node p5102081967635936982833569988608001, node p15306245902933046094393544632434689,
   node p45918737710294874079653299180535809, node p137756213160880798990242704586178561,
   node p413268639503827523308691700892827649, node p1239805919011479649582588833436794881,
   node p3719417757269541964097431787274240001]

private theorem bound2 : T 2 75 ≤ 3719417757269541964097431787274240001 :=
  follow row2 first2 (by decide +kernel)

private def row3 : List Candidate :=
  [node p41, node p127, node p383, node p1151, node p3457, node p10391, node p31177, node p93553,
   node p280673, node p842021, node p2526077, node p7578239, node p22734737, node p68204249,
   node p204612757, node p613838293, node p1841514887, node p5524544681, node p16573634053,
   node p49720902163, node p149162706499, node p447488119501, node p1342464358519,
   node p4027393075579, node p12082179226867, node p36246537680629, node p108739613041889,
   node p326218839139649, node p978656517450977, node p2935969552365121, node p8807908657340641,
   node p26423725974632449, node p79271177936645633, node p237813533812899841,
   node p713440601456422913, node p2140321804476456961, node p6420965413906481153,
   node p19262896241999872001, node p57788688728064000001, node p173366066208366919681,
   node p520098198631848345601, node p1560294596126741364737, node p4680883788560612720641,
   node p14042651366560494518273, node p42127954103499642372097, node p126383862322254789476353,
   node p379151586967696913203201, node p1137454760912861790208001,
   node p3412364282959844905844737, node p10237092850364253372153857,
   node p30711278553752822341435393, node p92133835662250501390467073,
   node p276401506997134742228303873, node p829204521047513404561948673,
   node p2487613563217034325490925569, node p7462840690053629785355059201,
   node p22388522071674521043326730241, node p67165566218532430189655228417,
   node p201496698660190117763953459201, node p604490096064391349556480049153,
   node p1813470288606712580853108572161, node p5440410866171634686276338188289,
   node p16321232599472117138028849266689, node p48963697799200482152407279599617,
   node p146891093406526788285135744663553, node p440673280238748837791000671813633,
   node p1322019840907645318195793895620609, node p3966059524633824949810917283987457,
   node p11898178575172031240997644638617601, node p35694535728895463450320228933697537,
   node p107083607197094190931300205499252737, node p321250821605263729062246559858556929,
   node p963752465009257097256943304690368513, node p2891257395058924743458320963545858049,
   node p8673772185390300753264396768620052481]

private theorem bound3 : T 3 75 ≤ 8673772185390300753264396768620052481 :=
  follow row3 first3 (by decide +kernel)


end PrimePath

open PrimePath in
theorem OMA.solution : OMA.R_oeis_a229610_R1.H2 := by
  have liftBound {r b : ℕ} {u : ℝ} (hb : T r 75 ≤ b) (hu : (b : ℝ)/3^76 < u) :
      (T r 75 : ℝ)/3^76 < u :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)) hu
  intro i
  fin_cases i
  · exact liftBound bound0 (by norm_num)
  · exact liftBound bound1 (by norm_num)
  · exact liftBound bound2 (by norm_num)
  · exact liftBound bound3 (by norm_num)
