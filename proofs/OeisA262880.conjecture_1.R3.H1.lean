import OMAReductions.R_OeisA262880_conjecture_1_R3
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.GroupTheory.SpecificGroups.Cyclic

-- For odd primes, choose a nonzero square modulo the prime and lift only
-- that variable. At 2, the right side is already 1 modulo 8.
private theorem liftOdd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (m a : ℤ)
    (hcp : ¬ (p : ℤ) ∣ m)
    (h₀ : m ^ 2 ≡ a [ZMOD (p : ℤ)]) (k : ℕ) :
    ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ u ^ 2 ≡ a [ZMOD (p : ℤ) ^ (k + 1)] := by
  induction k with
  | zero => exact ⟨m,hcp,by simpa using h₀⟩
  | succ k ih =>
      obtain ⟨u, hu, eq⟩ := ih
      obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp eq
      have htwo : (2 : ZMod p) ≠ 0 := by
        have h := Nat.Prime.two_le (Fact.out : p.Prime)
        intro e
        have d := (ZMod.natCast_eq_zero_iff 2 p).mp e
        have := Nat.le_of_dvd (by decide : 0 < 2) d
        omega
      have hu' : (u : ZMod p) ≠ 0 := by
        rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      let s := ((r : ZMod p) / (2 * (u : ZMod p))).val
      have tEq : (2 * u * (s : ℤ) : ℤ) ≡ r [ZMOD (p : ℤ)] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
        push_cast
        rw [show (s : ZMod p) = (r : ZMod p) / (2 * (u : ZMod p)) from ZMod.natCast_zmod_val _]
        field_simp
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp tEq.symm
      let v := u + (p : ℤ) ^ (k + 1) * (s : ℤ)
      refine ⟨v, ?_, ?_⟩
      · intro h
        apply hu
        have hpd : (p : ℤ) ∣ (p : ℤ) ^ (k + 1) * (s : ℤ) := by
          rw [pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        have hd := dvd_sub h hpd
        simpa only [v, add_sub_cancel_right] using hd
      · apply Int.modEq_iff_dvd.mpr
        have hpow : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * p := by rw [pow_succ]
        refine ⟨-t - (p : ℤ) ^ k * (s : ℤ) ^ 2, ?_⟩
        rw [pow_succ (p : ℤ) (k + 1)]
        dsimp only [v]
        calc a - (u+(p : ℤ)^(k+1)*(s : ℤ)) ^ 2 =
            (a-u^2) - (p : ℤ) ^ (k + 1) * ((2*u*(s : ℤ)) + (p : ℤ) ^ (k + 1)*(s : ℤ)^2) := by ring
          _ = (p : ℤ) ^ (k + 1) * ((r-2*u*(s : ℤ)) - (p : ℤ)^(k+1)*(s : ℤ)^2) := by rw [hr]; ring
          _ = (p : ℤ) ^ (k + 1) * p * (-t - (p : ℤ)^k*(s : ℤ)^2) := by
            have h : r-2*u*(s : ℤ) = -(p : ℤ)*t := by linarith [ht]
            rw [h]
            nth_rw 2 [hpow]
            ring

private theorem twoLift (n : ℕ) (k : ℕ) :
    ∃ u : ℤ, u % 2 = 1 ∧ u ^ 2 ≡ (8 * (n : ℤ) + 1) [ZMOD (2 : ℤ) ^ (k + 3)] := by
  induction k with
  | zero =>
      refine ⟨1, by decide, Int.modEq_iff_dvd.mpr ⟨n, ?_⟩⟩
      norm_num
  | succ k ih =>
      obtain ⟨u, hu, eq⟩ := ih
      obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp eq
      let s := r % 2
      let m : ℤ := 2 ^ (k+2)
      let v := u + m*s
      have hm : m = 2 * 2^ (k+1) := by dsimp [m]; rw [show k+2=(k+1)+1 by omega, pow_succ]; ring
      have hs : s = 0 ∨ s = 1 := Int.emod_two_eq_zero_or_one r
      have hspow : (2 : ℤ) ^ (k+3) = 2*m := by dsimp [m]; rw [show k+3=(k+2)+1 by omega,pow_succ]; ring
      refine ⟨v, ?_, ?_⟩
      · dsimp only [v]
        rw [hm, show (2 : ℤ) * 2^(k+1) * s = 2 * (2^(k+1)*s) by ring, Int.add_emod]
        simp [hu]
      · apply Int.modEq_iff_dvd.mpr
        have hmain : 2 ∣ r - u * s := by
          rcases hs with h | h <;> have hrem : r % 2 = s := rfl <;> rw [h] at hrem ⊢ <;>
            simp only [mul_zero, sub_zero, mul_one] <;> omega
        obtain ⟨t, ht⟩ := hmain
        have next : (2 : ℤ) ^ (k.succ+3) = 4*m := by
          rw [show k.succ+3=(k+3)+1 by omega, pow_succ, hspow]; ring
        refine ⟨t - 2^k * s^2, ?_⟩
        rw [next]
        dsimp only [v]
        calc 8*(n:ℤ)+1 - (u+m*s)^2 =
            (8*(n:ℤ)+1-u^2) - 2*m*(u*s) - m^2*s^2 := by ring
          _ = 2*m*(r-u*s) - m^2*s^2 := by rw [hr,hspow]; ring
          _ = 4*m*(t - 2^k*s^2) := by
            rw [ht]
            have e : m = 4 * 2^k := by dsimp [m]; rw [pow_add]; norm_num; ring
            nth_rw 2 [e]
            ring

open scoped Pointwise
open Finset

private noncomputable def nonzeroPowers (p : ℕ) [Fact p.Prime] (k : ℕ) (c : ZMod p) :
    Finset (ZMod p) :=
  Finset.univ.image fun u : (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range =>
    c * (u.1 : ZMod p)

private theorem nonzeroPowers_card (p : ℕ) [Fact p.Prime] (k : ℕ) (c : ZMod p) (hc : c ≠ 0) :
    (nonzeroPowers p k c).card = (p-1) / (p-1).gcd k := by
  unfold nonzeroPowers
  rw [Finset.card_image_of_injective, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  exact fun _ _ h => Subtype.ext (Units.val_injective (mul_left_cancel₀ hc h))

private theorem nonzeroPowers_spec (p : ℕ) [Fact p.Prime] (k : ℕ) (c : ZMod p) {y : ZMod p}
    (hy : y ∈ nonzeroPowers p k c) : ∃ x : ZMod p, x ≠ 0 ∧ y = c * x^k := by
  classical
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨v, hv⟩ := u.property
  refine ⟨v,Units.ne_zero v,?_⟩
  rw [← hv]
  simp

private theorem zero_not_mem (p : ℕ) [Fact p.Prime] (k : ℕ) (c : ZMod p) (hc : c ≠ 0) :
    0 ∉ nonzeroPowers p k c := by
  intro h
  obtain ⟨x,hx,he⟩ := nonzeroPowers_spec p k c h
  exact mul_ne_zero hc (pow_ne_zero _ hx) he.symm

private theorem baseLarge (p b : ℕ) [Fact p.Prime] (hp : 13 ≤ p) (hb : 1 ≤ b ∧ b ≤ 4) (n : ℕ) :
    ∃ u x y : ℕ, ¬ p ∣ u ∧ Nat.ModEq p (u ^ 2 + 8 * (x ^ 3 + b * y ^ 3)) (8 * n + 1) := by
  classical
  let c : ZMod p := (8 : ℕ)
  let d : ZMod p := (8*b : ℕ)
  have hc : c ≠ 0 := by
    intro e
    have q := Nat.le_of_dvd (show 0 < 8 by decide) ((ZMod.natCast_eq_zero_iff 8 p).mp e)
    omega
  have hb' : (b : ZMod p) ≠ 0 := by
    intro e
    have q := Nat.le_of_dvd (by omega : 0 < b) ((ZMod.natCast_eq_zero_iff b p).mp e)
    omega
  have hd : d ≠ 0 := by simpa [d, c] using mul_ne_zero hc hb'
  let A := nonzeroPowers p 2 1
  let B := insert 0 (nonzeroPowers p 3 c)
  let C := insert 0 (nonzeroPowers p 3 d)
  have lower (k : ℕ) (hk : 0 < k) (c₀ : ZMod p) (hn : c₀ ≠ 0) :
      (p-1) / k ≤ (nonzeroPowers p k c₀).card := by
    rw [nonzeroPowers_card p k c₀ hn]
    exact Nat.div_le_div_left (Nat.gcd_le_right _ hk) (Nat.gcd_pos_of_pos_right _ hk)
  have ha : (p-1)/2 ≤ A.card := lower 2 (by decide) 1 one_ne_zero
  have hbC : (p-1)/3 + 1 ≤ B.card := by
    simpa only [B, Finset.card_insert_of_notMem (zero_not_mem p 3 c hc)] using
      Nat.succ_le_succ (lower 3 (by decide) c hc)
  have hcC : (p-1)/3 + 1 ≤ C.card := by
    simpa only [C, Finset.card_insert_of_notMem (zero_not_mem p 3 d hd)] using
      Nat.succ_le_succ (lower 3 (by decide) d hd)
  have na : A.Nonempty := Finset.card_pos.mp (by omega)
  have nb : B.Nonempty := Finset.card_pos.mp (by omega)
  have nc : C.Nonempty := Finset.card_pos.mp (by omega)
  have h1 := ZMod.cauchy_davenport (Fact.out : p.Prime) na nb
  have h2 := ZMod.cauchy_davenport (Fact.out : p.Prime) (Finset.add_nonempty.mpr ⟨na,nb⟩) nc
  have hodd : p % 2 = 1 := by
    obtain ⟨a,ha⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    omega
  have total : p ≤ (A+B+C).card := by omega
  have hu : A+B+C = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card]
    exact le_antisymm (by simpa using Finset.card_le_univ (A+B+C)) total
  have eval_mem : ((8*n+1 : ℕ) : ZMod p) ∈ A+B+C := by simp [hu]
  obtain ⟨rAB, hrAB, rC, hrC, eval⟩ := Finset.mem_add.mp eval_mem
  obtain ⟨rA, hrA, rB, hrB, hsum⟩ := Finset.mem_add.mp hrAB
  obtain ⟨u, hunit, rfl⟩ := nonzeroPowers_spec p 2 1 hrA
  have convertCube (e : ZMod p) {r : ZMod p}
      (h : r ∈ insert 0 (nonzeroPowers p 3 e)) : ∃ w : ZMod p, r = e * w^3 := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨0,by simp⟩
    · obtain ⟨w, _, h⟩ := nonzeroPowers_spec p 3 e h
      exact ⟨w,h⟩
  obtain ⟨x,rfl⟩ := convertCube c hrB
  obtain ⟨y,rfl⟩ := convertCube d hrC
  refine ⟨u.val,x.val,y.val, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    simpa using hunit
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    simp only [ZMod.natCast_zmod_val] at *
    have eq : rAB + d * y ^ 3 = 8 * (n : ZMod p) + 1 := by push_cast at eval; exact eval
    rw [← eq, ← hsum]
    simp [c,d]
    ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem baseCases :
    ∀ p b m : Fin 13, p.val.Prime → p.val ≠ 2 → 1 ≤ b.val → b.val ≤ 4 → m.val < p.val →
      ∃ u x y : Fin 13, ¬ p.val ∣ u.val ∧
        (u.val ^ 2 + 8 * (x.val ^ 3 + b.val * y.val ^ 3)) % p.val = m.val := by
  decide +kernel

private theorem smallBase (p b n : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h : p < 13)
    (hb : 1 ≤ b ∧ b ≤ 4) :
    ∃ u x y : ℕ, ¬ p ∣ u ∧ Nat.ModEq p (u ^ 2 + 8 * (x ^ 3 + b * y ^ 3)) (8 * n + 1) := by
  have m_lt : (8*n+1) % p < p := Nat.mod_lt _ hp.pos
  obtain ⟨u,x,y,hunit,hs⟩ := baseCases ⟨p,h⟩ ⟨b, by omega⟩
    ⟨(8*n+1)%p,m_lt.trans h⟩ hp h2 hb.1 hb.2 m_lt
  exact ⟨u.val,x.val,y.val,hunit,hs⟩

private theorem abs_square (a : ℤ) : (a.natAbs : ℤ)^2 = a^2 := by
  rw [← Int.natCast_pow, ← Int.natAbs_pow]
  exact Int.natAbs_of_nonneg (sq_nonneg a)

private theorem localWitness (b c n p k : ℕ) (hp : p.Prime) (hb : 1 ≤ b ∧ b ≤ 4) :
    ∃ u x y z : ℕ, u.Coprime p ∧
      Nat.ModEq (p ^ k) (u ^ 2 + 8 * (x ^ 3 + b * y ^ 3 + c * z ^ 3)) (8*n+1) := by
  have cast_dvd (a : ℤ) : p ∣ a.natAbs ↔ (p : ℤ) ∣ a := by
    simpa using (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := a))
  by_cases ht : p = 2
  · subst p
    obtain ⟨u, hu, he⟩ := twoLift n k
    refine ⟨u.natAbs,0,0,0, ?_, ?_⟩
    · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, cast_dvd]
      omega
    · have powerDiv : (2 : ℤ)^k ∣ 2^(k+3) := by
        exact_mod_cast (Nat.pow_dvd_pow 2 (show k ≤ k+3 by omega))
      have hcast := Int.ModEq.of_dvd powerDiv he
      have hcast' : (u.natAbs : ℤ)^2 ≡ (8 * (n : ℤ) + 1) [ZMOD (2 : ℤ)^k] := by
        simpa only [abs_square] using hcast
      simp
      exact_mod_cast Int.natCast_modEq_iff.mp (by exact_mod_cast hcast')
  · let _ : Fact p.Prime := ⟨hp⟩
    have base := if h : 13 ≤ p then baseLarge p b h hb n else smallBase p b n hp ht (by omega) hb
    obtain ⟨u,x,y,hu,he⟩ := base
    let rest : ℤ := 8 * ((x : ℤ)^3 + b * (y : ℤ)^3)
    have e := Int.natCast_modEq_iff.mpr he
    push_cast at e
    have e' : (u : ℤ)^2 ≡ 8 * (n : ℤ)+1-rest [ZMOD (p : ℤ)] := by
      have := e.sub (Int.ModEq.refl rest)
      simpa [rest] using this
    obtain ⟨v,hv,ev⟩ := liftOdd p ht u (8*(n:ℤ)+1-rest)
      (by exact_mod_cast hu) e' k
    use v.natAbs, x, y, 0
    refine ⟨?_,?_⟩
    · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, cast_dvd]
      exact hv
    · have hdiv : (p : ℤ)^k ∣ (p : ℤ)^(k+1) := by
        exact_mod_cast (Nat.pow_dvd_pow p (show k ≤ k+1 by omega))
      have e1 := (Int.ModEq.of_dvd hdiv ev).add (Int.ModEq.refl rest)
      rw [← abs_square v] at e1
      have e2 : ((v.natAbs^2+8*(x^3+b*y^3) : ℕ) : ℤ) ≡
          ((8*n+1 : ℕ) : ℤ) [ZMOD ((p^k : ℕ) : ℤ)] := by
        push_cast
        simpa [rest] using e1
      simpa using Int.natCast_modEq_iff.mp e2

theorem OMA.solution : OMA.R_OeisA262880_conjecture_1_R3.H1 := by
  intro bc hbc n p hp k
  have bound : ∀ bc ∈ OeisA262880.pairs1, 1 ≤ bc.1 ∧ bc.1 ≤ 4 := by decide +kernel
  exact localWitness bc.1 bc.2 n p k hp (bound bc hbc)
