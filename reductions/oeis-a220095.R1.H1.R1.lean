import OMAReductions.R_oeis_a220095_R1
import Mathlib

/- A first new exception must occur within a gap between consecutive primes
whose width is a strict record among lower endpoints at least 127. The finite
branch is a restricted form of Matt Visser's published verification of strong
Andrica (arXiv:1812.02762). The second branch is the unproved infinite tail.
@RicoMinovo supplied the original division between completeness and membership.
-/

namespace OMA.R_oeis_a220095_R1_H1_R1

/-- Strong Andrica only for relative record gaps in the published finite range. -/
def H1 : Prop :=
  let consecutive : ℕ → ℕ → Prop := fun p q => p.Prime ∧ q.Prime ∧ p<q ∧ ∀ a : ℕ, p<a → a<q → ¬ a.Prime
  let recordGap : ℕ → ℕ → Prop := fun p q => ∀ r s : ℕ, 127 ≤ r → r<p → consecutive r s → s-r<q-p
  ∀ p q : ℕ, 127 ≤ p → p < 2^64 → consecutive p q → recordGap p q →
    Real.sqrt q-Real.sqrt p < 1/2

/-- The integer width test past the verified range, restricted to relative records. -/
def H2 : Prop :=
  let consecutive : ℕ → ℕ → Prop := fun p q => p.Prime ∧ q.Prime ∧ p<q ∧ ∀ a : ℕ, p<a → a<q → ¬ a.Prime
  let recordGap : ℕ → ℕ → Prop := fun p q => ∀ r s : ℕ, 127 ≤ r → r<p → consecutive r s → s-r<q-p
  ∀ p q : ℕ, 2^64 ≤ p → consecutive p q → recordGap p q → (q-p)*(q-p-1)<p

theorem main : H1 → H2 → OMA.R_oeis_a220095_R1.H1 := by
  let consecutive : ℕ → ℕ → Prop := fun p q => p.Prime ∧ q.Prime ∧ p<q ∧ ∀ a : ℕ, p<a → a<q → ¬ a.Prime
  let recordGap : ℕ → ℕ → Prop := fun p q => ∀ r s : ℕ, 127 ≤ r → r<p → consecutive r s → s-r<q-p
  let good : ℕ → Prop := fun k => ∃ a : ℕ, a.Prime ∧ (k : ℝ)-Real.sqrt k<a ∧ (a : ℝ)<k
  let listed : ℕ → Prop := fun k => k=1 ∨ k=2 ∨ k=11 ∨ k=29 ∨ k=125 ∨ k=126 ∨ k=127
  have interval_iff (p k : ℕ) (h : p ≤ k) :
      (k : ℝ) - Real.sqrt k < p ↔ (k-p)^2 < k := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left, Nat.cast_add]
    have hs := Real.sq_sqrt (show 0 ≤ (p : ℝ)+d by positivity)
    have h0 := Real.sqrt_nonneg ((p : ℝ)+d)
    constructor
    · intro hl
      have hlt : (d : ℝ) < Real.sqrt ((p : ℝ)+d) := by linarith
      have hsq := sq_lt_sq' (by linarith [show (0:ℝ) ≤ d by positivity]) hlt
      rw [hs] at hsq
      exact_mod_cast hsq
    · intro hl
      have hsq : (d : ℝ)^2 < p+d := by exact_mod_cast hl
      have := Real.lt_sqrt_of_sq_lt hsq
      linarith
  have gap_iff {p k q : ℕ} (h : consecutive p q) (hk : p < k) (hle : k ≤ q) :
      good k ↔ (k-p)*(k-p-1) < p := by
    rcases h with ⟨hp,_,_,consec⟩
    have hl : good k ↔ (k : ℝ)-Real.sqrt k < p := by
      constructor
      · rintro ⟨a,ha,ha1,ha2⟩
        have hak : a < k := by exact_mod_cast ha2
        have hap : a ≤ p := by by_contra! h; exact consec a h (hak.trans_le hle) ha
        exact ha1.trans_le (by exact_mod_cast hap)
      · intro hb
        exact ⟨p,hp,hb,by exact_mod_cast hk⟩
    rw [hl,interval_iff p k hk.le]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k-p≠0 by omega)
    have heq : k=p+(j+1) := by omega
    rw [hj,heq]
    simp only [Nat.succ_sub_one]
    constructor <;> intro hh <;> nlinarith only [hh]
  have gap_test_mono {a b : ℕ} (h : a ≤ b) : a*(a-1) ≤ b*(b-1) :=
    Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  have of_endpoint {p k q : ℕ} (h : consecutive p q) (hk : p < k) (hle : k ≤ q)
      (atUpperPrime : good q) : good k := by
    apply (gap_iff h hk hle).2
    exact (gap_test_mono (Nat.sub_le_sub_right hle p)).trans_lt ((gap_iff h h.2.2.1 le_rfl).1 atUpperPrime)
  have bracket {k : ℕ} (hk : 2 < k) : ∃ p q, consecutive p q ∧ p<k ∧ k≤q := by
    let p := Nat.findGreatest Nat.Prime (k-1)
    have hp : p.Prime := Nat.findGreatest_spec (by omega : 2 ≤ k-1) Nat.prime_two
    have hpk : p < k := by have := Nat.findGreatest_le (P := Nat.Prime) (k-1); dsimp [p]; omega
    have hex : ∃ q : ℕ, k ≤ q ∧ q.Prime := Nat.exists_infinite_primes k
    let q := Nat.find hex
    have hq := Nat.find_spec hex
    change k≤q ∧ q.Prime at hq
    refine ⟨p,q,⟨hp,hq.2,hpk.trans_le hq.1,?_⟩,hpk,hq.1⟩
    intro a hpa haq ha
    by_cases ak : a < k
    · exact hpa.not_ge (Nat.le_findGreatest (by omega : a ≤ k-1) ha)
    · exact haq.not_ge (Nat.find_min' hex ⟨by omega,ha⟩)
  have of_strong_andrica {p q : ℕ} (h : consecutive p q)
      (hgap : Real.sqrt q - Real.sqrt p < 1/2) : good q := by
    have ppos : (0:ℝ) < p := by exact_mod_cast h.1.pos
    have pq : (p:ℝ) < q := by exact_mod_cast h.2.2.1
    have roots : Real.sqrt p < Real.sqrt q := Real.sqrt_lt_sqrt ppos.le pq
    have psq := Real.sq_sqrt ppos.le
    have qsq := Real.sq_sqrt (by linarith : (0:ℝ) ≤ q)
    have hn := Real.sqrt_nonneg (q:ℝ)
    have hp := Real.sqrt_nonneg (p:ℝ)
    have hprod := mul_lt_mul_of_pos_right hgap (by positivity : 0 < Real.sqrt q+Real.sqrt p)
    refine ⟨p,h.1,?_,pq⟩
    nlinarith only [hprod,psq,qsq,roots]
  have prime_below_127 {p k q : ℕ} (h : consecutive p q) (hk : 127<k) (hkq : k ≤ q) : 127 ≤ p := by
    by_contra! small
    exact h.2.2.2 127 small (hk.trans_le hkq) (by decide)
  have tail_iff : (∀ k : ℕ, 127 < k → good k) ↔
      ∀ p q : ℕ, 127 ≤ p → consecutive p q → (q-p)*(q-p-1)<p := by
    constructor
    · intro all p q hp pq
      exact (gap_iff pq pq.2.2.1 le_rfl).1 (all q (hp.trans_lt pq.2.2.1))
    · intro gaps k hk
      obtain ⟨p,q,pq,pk,kq⟩ := bracket (show 2<k by omega)
      apply of_endpoint pq pk kq
      exact (gap_iff pq pq.2.2.1 le_rfl).2 (gaps p q (prime_below_127 pq hk kq) pq)
  have finite_cases (k : ℕ) (hk : 0 < k) (le : k ≤ 127) (outside : ¬ listed k) : good k := by
    have finite : ∀ i : Fin 128, 0 < i.val →
        (i.val=1 ∨ i.val=2 ∨ i.val=11 ∨ i.val=29 ∨ i.val=125 ∨ i.val=126 ∨ i.val=127) ∨
          ∃ p : Fin 128, p.val.Prime ∧ p.val < i.val ∧ (i.val-p.val)^2 < i.val := by decide +kernel
    rcases finite ⟨k,by omega⟩ hk with hl | ⟨p,hp,hpk,hsq⟩
    · exact (outside hl).elim
    · exact ⟨p.val,hp,(interval_iff p.val k hpk.le).2 hsq,by exact_mod_cast hpk⟩
  have catalog_iff : (∀ k : ℕ, 0 < k ∧ ¬ good k → listed k) ↔
      ∀ p q : ℕ, 127 ≤ p → consecutive p q → (q-p)*(q-p-1)<p := by
    rw [← tail_iff]
    constructor
    · intro hl k hk
      by_contra hn
      have inList := hl k ⟨by omega,hn⟩
      dsimp only [listed] at inList
      omega
    · intro ht k hyp
      by_contra outside
      by_cases le : k ≤ 127
      · exact hyp.2 (finite_cases k hyp.1 le outside)
      · exact hyp.2 (ht k (by omega))
  have bounds_from_records (records : ∀ p q : ℕ, 127 ≤ p → consecutive p q → recordGap p q →
      (q-p)*(q-p-1) < p) : ∀ p q : ℕ, 127 ≤ p → consecutive p q → (q-p)*(q-p-1)<p := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro q hp pq
      by_cases rec : recordGap p q
      · exact records p q hp pq rec
      · dsimp only [recordGap] at rec
        push Not at rec
        obtain ⟨r,s,hr,hrp,rs,dom⟩ := rec
        exact (gap_test_mono dom).trans_lt ((ih r hrp s hr rs).trans hrp)
  have catalog_iff_records : (∀ k : ℕ, 0 < k ∧ ¬ good k → listed k) ↔
      ∀ p q : ℕ, 127 ≤ p → consecutive p q → recordGap p q → (q-p)*(q-p-1)<p := by
    rw [catalog_iff]
    exact ⟨fun gaps p q hp pq _ => gaps p q hp pq, bounds_from_records⟩
  intro small large
  apply catalog_iff_records.mpr
  intro p q hp pq rec
  by_cases cut : p < 2^64
  · exact (gap_iff pq pq.2.2.1 le_rfl).1 (of_strong_andrica pq (small p q hp cut pq rec))
  · exact large p q (by omega) pq rec

end OMA.R_oeis_a220095_R1_H1_R1
