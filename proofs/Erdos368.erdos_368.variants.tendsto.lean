import FormalConjectures.ErdosProblems.«368»
import Mathlib.NumberTheory.Pell

open Pell Pell.Solution₁ Finset Filter

namespace SmoothPell
variable {d : ℤ}

private lemma expansion (a : Solution₁ d) (k : ℕ) : ∃ u v : ℤ,
    (a ^ (k + 1)).x = a.x ^ (k + 1) + a.y ^ 2 * u ∧
    (a ^ (k + 1)).y = a.y * ((k + 1 : ℕ) * a.x ^ k + a.y ^ 2 * v) := by
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    refine ⟨u * a.x + d * ((k + 1 : ℕ) * a.x ^ k + a.y ^ 2 * v), u + v * a.x, ?_, ?_⟩
    · rw [pow_succ a, x_mul, hu, hv, pow_succ a.x]; ring
    · rw [pow_succ a, y_mul, hu, hv, pow_succ a.x]; push_cast; ring

private lemma y_dvd_pow (a : Solution₁ d) : ∀ k : ℕ, a.y ∣ (a ^ k).y
  | 0 => by simp
  | k + 1 => let ⟨_, _, _, hy⟩ := expansion a k; ⟨_, hy⟩

private lemma posY {a : Solution₁ d} (hx : 0 < a.x) (hy : 0 < a.y) {n : ℕ} (hn : n ≠ 0) : 0 < (a ^ n).y :=
  let ⟨_, h⟩ := Nat.exists_eq_succ_of_ne_zero hn; h ▸ y_pow_succ_pos hx hy _

private lemma val_power {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) (a : Solution₁ d)
    (hx : 0 < a.x) (hy : 0 < a.y) (hd : (p : ℤ) ∣ a.y) :
    (a ^ n).y.natAbs.factorization p = a.y.natAbs.factorization p + n.factorization p := by
  induction n using Nat.recOnMul generalizing a with
  | zero => contradiction
  | one => simp
  | mul n m ih jh =>
    have ⟨hn, hm⟩ := mul_ne_zero_iff.1 hn
    rw [pow_mul, jh hm _ (x_pow_pos hx n) (posY hx hy hn) (hd.trans (y_dvd_pow a n)),
      ih hn _ hx hy hd, Nat.factorization_mul hn hm, Finsupp.add_apply, add_assoc]
  | prime q hq =>
    have hpz := Nat.prime_iff_prime_int.1 hp
    have hpx : ¬ (p : ℤ) ∣ a.x := fun hh => hpz.not_dvd_one <| a.prop ▸
      dvd_sub (dvd_pow hh (by decide : 2 ≠ 0)) ((dvd_pow hd (by decide : 2 ≠ 0)).mul_left _)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    obtain ⟨_, v, _, hyq⟩ := expansion a k
    rw [Nat.succ_eq_add_one] at hk; rw [← hk] at hyq
    have hxy := posY hx hy hq.ne_zero
    rw [hyq, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.2 hy.ne')
      (Int.natAbs_ne_zero.2 fun h => by rw [hyq, h, mul_zero] at hxy; omega)]
    change a.y.natAbs.factorization p + _ = _; congr 1
    obtain ⟨w, hw⟩ := hd
    have hxn : ¬ (p : ℤ) ∣ a.x ^ k := fun hh => hpx (hpz.dvd_of_dvd_pow hh)
    by_cases he : p = q
    · subst he
      have hz : (p : ℤ) * a.x ^ k + a.y ^ 2 * v = p * (a.x ^ k + p * w ^ 2 * v) := by rw [hw]; ring
      have hnd : ¬ (p : ℤ) ∣ a.x ^ k + p * w ^ 2 * v := fun hh =>
        hxn ((dvd_add_left ⟨w ^ 2 * v, by ring⟩).1 hh)
      rw [hz, Int.natAbs_mul, Int.natAbs_natCast, Nat.factorization_mul hp.ne_zero
        (Int.natAbs_ne_zero.2 fun h => hnd (by rw [h]; exact dvd_zero _)), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd fun hh => hnd (Int.natCast_dvd.2 hh), add_zero]
    · have hnq : ¬ p ∣ q := fun hh => he ((Nat.dvd_prime hq).1 hh |>.resolve_left hp.ne_one)
      have hnd : ¬ (p : ℤ) ∣ (q : ℤ) * a.x ^ k + a.y ^ 2 * v := fun hh =>
        (hpz.dvd_or_dvd ((dvd_add_left ((dvd_pow ⟨w, hw⟩ (by decide : 2 ≠ 0)).mul_right v)).1 hh)).elim
          (fun h => hnq (Int.natCast_dvd_natCast.1 h)) hxn
      rw [Nat.factorization_eq_zero_of_not_dvd fun hh => hnd (Int.natCast_dvd.2 hh),
        Nat.factorization_eq_zero_of_not_dvd hnq]

private lemma bounded_x (d : ℤ) (K : ℕ) : ∃ B : ℕ, ∀ a : Solution₁ d,
    1 < a.x → 0 < a.y → a.y.natAbs.primeFactors ⊆ range K → a.x.natAbs ≤ B := by
  classical
  by_cases hex : ∃ g : Solution₁ d, IsFundamental g
  · obtain ⟨g, hg⟩ := hex
    let rank (p : ℕ) := if he : ∃ k : ℕ, 0 < k ∧ (p : ℤ) ∣ (g ^ k).y then he.choose else 1
    let m := ∏ p ∈ range K, rank p
    have hm : 0 < m := prod_pos fun p _ => by dsimp [rank]; split_ifs with he <;> [exact he.choose_spec.1; decide]
    have hmy := posY hg.x_pos hg.2.1 hm.ne'
    have hgr : ∀ n : ℕ, (n : ℤ) ^ 2 ≤ 4 * (g ^ n).y := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have hy : 0 ≤ (g ^ n).y := by cases n <;> [simp; exact (y_pow_succ_pos hg.x_pos hg.2.1 _).le]
        rw [pow_succ g, y_mul]; push_cast
        nlinarith [mul_le_mul_of_nonneg_left hg.1 hy, Int.mul_pos (x_pow_pos hg.x_pos n) hg.2.1, sq_nonneg ((n : ℤ) - 1)]
    refine ⟨(range (4 * (g ^ m).y.natAbs + 1)).sup fun i => (g ^ i).x.natAbs, fun a hx hy hs => ?_⟩
    obtain ⟨n, rfl⟩ := hg.eq_pow_of_nonneg (by omega) hy.le
    have hn : 0 < n := by cases n <;> [simp at hx; omega]
    have hny := posY hg.x_pos hg.2.1 hn.ne'
    have hdiv : (g ^ n).y.natAbs ∣ (g ^ m).y.natAbs * n := by
      refine (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.2 hny.ne')
        (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 hmy.ne') hn.ne')).1 fun p => ?_
      by_cases hf : p ∈ (g ^ n).y.natAbs.primeFactors
      · obtain ⟨hp, hnp, _⟩ := Nat.mem_primeFactors.1 hf
        have ex : ∃ k : ℕ, 0 < k ∧ (p : ℤ) ∣ (g ^ k).y := ⟨n, hn, Int.natCast_dvd.2 hnp⟩
        obtain ⟨j, hj⟩ := dvd_prod_of_mem rank (hs hf)
        have hd' : (p : ℤ) ∣ (g ^ m).y := by
          dsimp only [m]; rw [hj, pow_mul]
          exact (show (p : ℤ) ∣ (g ^ rank p).y by simpa [rank, dif_pos ex] using ex.choose_spec.2).trans (y_dvd_pow _ _)
        have hbig := posY hg.x_pos hg.2.1 (Nat.mul_ne_zero hn.ne' hm.ne')
        have hh := (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.2 hny.ne')
          (Int.natAbs_ne_zero.2 hbig.ne')).2 (by rw [pow_mul]; exact Int.natAbs_dvd_natAbs.2 (y_dvd_pow _ _)) p
        rw [mul_comm n m, pow_mul, val_power hp n hn.ne' _ (x_pow_pos hg.x_pos _) hmy hd'] at hh
        rwa [Nat.factorization_mul (Int.natAbs_ne_zero.2 hmy.ne') hn.ne', Finsupp.add_apply]
      · simp [Finsupp.notMem_support_iff.1 (show p ∉ (g ^ n).y.natAbs.factorization.support from hf)]
    have hh := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.2 hmy.ne') hn) hdiv
    have hg' : n ^ 2 ≤ 4 * (g ^ n).y.natAbs := by
      have := hgr n; rw [← Int.natAbs_of_nonneg hny.le] at this; exact_mod_cast this
    have hle : n ≤ 4 * (g ^ m).y.natAbs := Nat.le_of_mul_le_mul_right (by nlinarith) hn
    exact le_sup (f := fun i => (g ^ i).x.natAbs) (mem_range.2 (Nat.lt_succ_of_le hle))
  · exact ⟨0, fun a hx _ _ => (hex (IsFundamental.exists_of_not_isSquare
      (d_pos_of_one_lt_x hx) (d_nonsquare_of_one_lt_x hx))).elim⟩

end SmoothPell

theorem OMA.solution : type_of% @Erdos368.erdos_368.variants.tendsto := by
  classical
  rw [tendsto_atTop_atTop]; intro K
  choose B hB using fun e : ℕ => SmoothPell.bounded_x (4 * (e : ℤ)) K
  let D := ∏ t ∈ Icc 1 K, t
  refine ⟨(range (D + 1)).sup B + 1, fun n hn => ?_⟩
  by_contra! hf
  have hN : 0 < n * (n + 1) := Nat.mul_pos (by omega) (by omega)
  have hs {p : ℕ} (hp : p.Prime) (hd : p ∣ n * (n + 1)) : p < K :=
    (Nat.le_maxPrimeFac hN.ne' hp hd).trans_lt hf
  obtain ⟨e, b, -, hb, heq, hsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  have heD : e ≤ D := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact prod_le_prod_of_subset_of_one_le (fun p hp => let ⟨hp, hpe, _⟩ := Nat.mem_primeFactors.1 hp
      mem_Icc.2 ⟨hp.pos, (hs hp (hpe.trans (heq ▸ dvd_mul_left e _))).le⟩)
      (fun _ _ => Nat.zero_le _) fun _ hp _ => (mem_Icc.1 hp).1
  have heqZ : (b : ℤ) ^ 2 * e = (n : ℤ) * (n + 1) := by exact_mod_cast heq
  let a : Solution₁ (4 * (e : ℤ)) := Solution₁.mk (2 * (n : ℤ) + 1) b (by nlinarith only [heqZ])
  have hbound := (hB e a (by change 1 < 2 * (n : ℤ) + 1; omega) (by change 0 < (b : ℤ); exact_mod_cast hb) fun p hp => by
    obtain ⟨hp, hpb, _⟩ := Nat.mem_primeFactors.1 (show p ∈ b.primeFactors from hp)
    exact mem_range.2 (hs hp (hpb.trans (heq ▸ (dvd_pow_self b (by decide : 2 ≠ 0)).mul_right e)))).trans
    (le_sup (f := B) (mem_range.2 (by omega : e < D + 1)))
  change (2 * (n : ℤ) + 1).natAbs ≤ _ at hbound; omega
