import FormalConjectures.ErdosProblems.«368»
import Mathlib.NumberTheory.Pell

/-! Smooth coordinates in a Pell sequence grow at most linearly with their index. -/

section
open Pell Pell.Solution₁ Finset Filter

private lemma expansion {d : ℤ} (a : Solution₁ d) (k : ℕ) : ∃ u v : ℤ,
    (a ^ (k + 1)).x = a.x ^ (k + 1) + a.y ^ 2 * u ∧
    (a ^ (k + 1)).y = a.y * ((k + 1 : ℕ) * a.x ^ k + a.y ^ 2 * v) := by
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    refine ⟨u * a.x + d * ((k + 1 : ℕ) * a.x ^ k + a.y ^ 2 * v), u + v * a.x, ?_, ?_⟩
    · rw [pow_succ a, x_mul, hu, hv, pow_succ a.x]; ring
    · rw [pow_succ a, y_mul, hu, hv, pow_succ a.x]; push_cast; ring

private lemma y_dvd_pow {d : ℤ} (a : Solution₁ d) (k : ℕ) : a.y ∣ (a ^ k).y := by
  cases k with
  | zero => simp
  | succ k => obtain ⟨_, v, _, hy⟩ := expansion a k; exact ⟨_, hy⟩

private lemma posY {d : ℤ} {a : Solution₁ d} (hx : 0 < a.x) (hy : 0 < a.y) {n : ℕ} (hn : n ≠ 0) :
    0 < (a ^ n).y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact y_pow_succ_pos hx hy _

private lemma val_power {d : ℤ} {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) (a : Solution₁ d)
    (hx : 0 < a.x) (hy : 0 < a.y) (hd : (p : ℤ) ∣ a.y) :
    (a ^ n).y.natAbs.factorization p = a.y.natAbs.factorization p + n.factorization p := by
  induction n using Nat.recOnMul generalizing a with
  | zero => contradiction
  | one => simp
  | mul n m ih jh =>
    have ⟨hn, hm⟩ := mul_ne_zero_iff.mp hn
    rw [pow_mul, jh hm _ (x_pow_pos hx n) (posY hx hy hn) (hd.trans (y_dvd_pow a n)),
      ih hn _ hx hy hd, Nat.factorization_mul hn hm, Finsupp.add_apply, add_assoc]
  | prime q hq =>
    have hpz := Nat.prime_iff_prime_int.mp hp
    have hpx : ¬ (p : ℤ) ∣ a.x := fun hh => hpz.not_dvd_one <|
      a.prop ▸ dvd_sub (dvd_pow hh (by decide : 2 ≠ 0)) ((dvd_pow hd (by decide : 2 ≠ 0)).mul_left _)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    obtain ⟨_, v, _, hyq⟩ := expansion a k
    change q = k + 1 at hk; rw [← hk] at hyq
    have hxy := posY hx hy hq.ne_zero
    rw [hyq, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hy.ne')
      (Int.natAbs_ne_zero.mpr fun he => by rw [hyq, he, mul_zero] at hxy; omega), Finsupp.add_apply]
    congr 1
    obtain ⟨w, hw⟩ := hd
    have hxn : ¬ (p : ℤ) ∣ a.x ^ k := fun hh => hpx (hpz.dvd_of_dvd_pow hh)
    clear hk
    by_cases he : p = q
    · subst q
      have hz : (p : ℤ) * a.x ^ k + a.y ^ 2 * v = p * (a.x ^ k + p * w ^ 2 * v) := by rw [hw]; ring
      have hn : ¬ (p : ℤ) ∣ a.x ^ k + p * w ^ 2 * v := fun hh =>
        hxn ((dvd_add_left ⟨w ^ 2 * v, by ring⟩).mp hh)
      rw [hz, Int.natAbs_mul, Int.natAbs_natCast, Nat.factorization_mul hp.ne_zero
        (Int.natAbs_ne_zero.mpr (show a.x ^ k + (p : ℤ) * w ^ 2 * v ≠ 0 from fun hh => hn (hh ▸ dvd_zero _))), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd fun hh => hn (Int.natCast_dvd.mpr hh), add_zero]
    · have hnq : ¬ p ∣ q := fun hh => he ((Nat.dvd_prime hq).mp hh |>.resolve_left hp.ne_one)
      have hn : ¬ (p : ℤ) ∣ (q : ℤ) * a.x ^ k + a.y ^ 2 * v := fun hh =>
        (hpz.dvd_or_dvd ((dvd_add_left ((dvd_pow ⟨w, hw⟩ (by decide : 2 ≠ 0)).mul_right v)).mp hh)).elim
          (fun hq => hnq (Int.natCast_dvd_natCast.mp hq)) hxn
      rw [Nat.factorization_eq_zero_of_not_dvd fun hh => hn (Int.natCast_dvd.mpr hh),
        Nat.factorization_eq_zero_of_not_dvd hnq]

private lemma bounded_x (d : ℤ) (K : ℕ) : ∃ B : ℕ, ∀ a : Solution₁ d,
    1 < a.x → 0 < a.y → a.y.natAbs.primeFactors ⊆ range K → a.x.natAbs ≤ B := by
  classical
  by_cases hex : ∃ g : Solution₁ d, IsFundamental g
  · obtain ⟨g, hg⟩ := hex
    let rk (p : ℕ) := if he : ∃ k : ℕ, 0 < k ∧ (p : ℤ) ∣ (g ^ k).y then he.choose else 1
    let m := ∏ p ∈ range K, rk p
    have hm : 0 < m := prod_pos fun p _ => by dsimp [rk]; split_ifs with h1; exact h1.choose_spec.1; decide
    have hmy := posY hg.x_pos hg.2.1 hm.ne'
    have hgr (n : ℕ) : (n : ℤ) ^ 2 ≤ 4 * (g ^ n).y := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hx := x_pow_pos hg.x_pos n
        have hy : 0 ≤ (g ^ n).y := by cases n with | zero => simp | succ n => exact (y_pow_succ_pos hg.x_pos hg.2.1 n).le
        have := mul_le_mul_of_nonneg_left hg.1 hy; have := Int.mul_pos hx hg.2.1
        rw [pow_succ g, y_mul]; push_cast; nlinarith [sq_nonneg ((n : ℤ) - 1)]
    refine ⟨(range (4 * (g ^ m).y.natAbs + 1)).sup fun i => (g ^ i).x.natAbs, fun a hx hy hs => ?_⟩
    obtain ⟨n, rfl⟩ := hg.eq_pow_of_nonneg (by omega) hy.le
    have hn : 0 < n := by cases n with | zero => simp at hx | succ n => omega
    have hny := posY hg.x_pos hg.2.1 hn.ne'
    have divides : (g ^ n).y.natAbs ∣ (g ^ m).y.natAbs * n := by
      apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hny.ne')
        (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hmy.ne') hn.ne')).mp
      intro p
      by_cases hf : p ∈ (g ^ n).y.natAbs.primeFactors
      swap; · simp [Finsupp.notMem_support_iff.mp (show p ∉ (g ^ n).y.natAbs.factorization.support from hf)]
      obtain ⟨hp, hnp, _⟩ := Nat.mem_primeFactors.mp hf
      have ex : ∃ k : ℕ, 0 < k ∧ (p : ℤ) ∣ (g ^ k).y := ⟨n, hn, Int.natCast_dvd.mpr hnp⟩
      have hd : (p : ℤ) ∣ (g ^ rk p).y := by simpa [rk, dif_pos ex] using ex.choose_spec.2
      obtain ⟨j, hj⟩ : rk p ∣ m := dvd_prod_of_mem rk (hs hf)
      have hd' : (p : ℤ) ∣ (g ^ m).y := by rw [hj, pow_mul]; exact hd.trans (y_dvd_pow _ _)
      have hbig := posY hg.x_pos hg.2.1 (Nat.mul_ne_zero hn.ne' hm.ne')
      have hh := (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hny.ne')
        (Int.natAbs_ne_zero.mpr hbig.ne')).mpr (by rw [pow_mul]; exact Int.natAbs_dvd_natAbs.mpr (y_dvd_pow _ _)) p
      rw [Nat.mul_comm n m, pow_mul, val_power hp n hn.ne' _ (x_pow_pos hg.x_pos _) hmy hd'] at hh
      rwa [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hmy.ne') hn.ne', Finsupp.add_apply]
    have hle : n ≤ 4 * (g ^ m).y.natAbs := by
      have hh := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hmy.ne') hn) divides
      have hg' : n ^ 2 ≤ 4 * (g ^ n).y.natAbs := by
        have hr := hgr n; rw [← Int.natAbs_of_nonneg hny.le] at hr; exact_mod_cast hr
      exact Nat.le_of_mul_le_mul_right (by nlinarith only [hh, hg']) hn
    exact le_sup (f := fun i => (g ^ i).x.natAbs) (mem_range.mpr (Nat.lt_succ_of_le hle))
  · exact ⟨0, fun _ hx _ _ => (hex (IsFundamental.exists_of_not_isSquare
      (d_pos_of_one_lt_x hx) (d_nonsquare_of_one_lt_x hx))).elim⟩

theorem OMA.solution : type_of% @Erdos368.erdos_368.variants.tendsto := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro K
  let D := ∏ t ∈ Icc 1 K, t
  choose B hB using fun e : ℕ => bounded_x (4 * (e : ℤ)) K
  let C := (range (D + 1)).sup B
  refine ⟨C + 1, fun n hn => ?_⟩
  by_contra! hf
  have hN : 0 < n * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
  have hs {p : ℕ} (hp : p.Prime) (hd : p ∣ n * (n + 1)) : p < K :=
    lt_of_le_of_lt (Nat.le_maxPrimeFac hN.ne' hp hd) hf
  obtain ⟨e, b, _, hb, heq, hsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  have heD : e ≤ D := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine prod_le_prod_of_subset_of_one_le (fun p hp => ?_) (fun _ _ => Nat.zero_le _) fun _ hp _ => (mem_Icc.mp hp).1
    obtain ⟨hp, hpe, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hp.pos, (hs hp (hpe.trans (heq ▸ dvd_mul_left e (b ^ 2)))).le⟩
  let a : Solution₁ (4 * (e : ℤ)) := Solution₁.mk (2 * (n : ℤ) + 1) b (by
    have : (b : ℤ) ^ 2 * e = (n : ℤ) * (n + 1) := by exact_mod_cast heq
    nlinarith only [this])
  have hpr : a.y.natAbs.primeFactors ⊆ range K := fun p hp => by
    obtain ⟨hp, hpb, _⟩ := Nat.mem_primeFactors.mp (show p ∈ b.primeFactors from hp)
    exact mem_range.mpr (hs hp (hpb.trans (heq ▸ (dvd_pow_self b (by decide : 2 ≠ 0)).mul_right e)))
  have hbound := (hB e a (by change 1 < 2 * (n : ℤ) + 1; omega) (by change 0 < (b : ℤ); exact_mod_cast hb) hpr).trans
    (le_sup (f := B) (mem_range.mpr (Nat.lt_succ_of_le heD)))
  change (2 * (n : ℤ) + 1).natAbs ≤ C at hbound; omega

end
