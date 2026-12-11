import FormalConjectures.ErdosProblems.«860»

section
open Finset Filter Erdos860 Real

private lemma hsp (n m : ℕ) (hm : 1 ≤ m) : HasPrimeMultiples n m (h n) := by
  refine Nat.sInf_mem (s := {L | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}) ⟨n * n.primeCounting + 1, fun m _ => ?_⟩ m hm
  let g (i : Fin n.primeCounting) := ((m + i * n) / Nat.nth Nat.Prime i + 1) * Nat.nth Nat.Prime i
  have I i : m + i * n < g i ∧ g i ≤ m + (i + 1) * n := by
    have := Nat.lt_succ_iff.1 (Nat.nth_lt_of_lt_count (n := n + 1) i.isLt)
    have := Nat.lt_div_mul_add (a := m + i * n) (Nat.prime_nth_prime i).pos
    have := Nat.div_mul_le_self (m + i * n) (Nat.nth Nat.Prime i)
    dsimp [g]; constructor <;> linarith
  refine ⟨g, StrictMono.injective fun i j e => by linarith [I i, I j, Nat.mul_le_mul_right n (show i.1 + 1 ≤ j from e)],
    fun i => ⟨by have := I i; omega, by linarith [I i, Nat.mul_le_mul_right n (show i.1 + 1 ≤ _ from i.2)], dvd_mul_left ..⟩⟩

private def dg (q p i : ℕ) := (p / q ^ i) % q
private def tm (q p i : ℕ) := dg q p i * q ^ i

private lemma ex (q p d : ℕ) : ∑ i : Fin d, tm q p i + p / q ^ d * q ^ d = p := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, pow_succ, ← Nat.div_div_eq_div_mul]
    simp only [tm, dg, Fin.val_castSucc, Fin.val_last] at *
    linarith [congrArg (· * q ^ d) (Nat.mod_add_div (p / q ^ d) q)]

private def bd (x : ℕ) := (16 * x).primesLE \ x.primesLE

private lemma tg : ∀ᶠ x : ℕ in atTop, (x : ℝ) ≤ #(bd x) * log (16 * x) := by
  have hlim : Tendsto (fun x : ℕ => (16 : ℝ) * x) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hlim.eventually ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound (c := 1 / 16) (by norm_num)),
    (hlim.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually (isLittleO_log_id_atTop.bound (c := 1 / 16) (by norm_num)), eventually_ge_atTop 1] with x hs hl hx
  simp only [norm_eq_abs, id, ← sqrt_eq_rpow] at hs hl
  rw [abs_of_nonneg (sqrt_nonneg _)] at hs; rw [abs_of_pos (by positivity : (0 : ℝ) < 16 * x + 1)] at hl
  have hg := Chebyshev.theta_ge (16 * x)
  rw [Chebyshev.theta_eq_sum_primesLE_log, ← sum_sdiff (Nat.primesLE_mono (by omega : x ≤ 16 * x)), ← Chebyshev.theta_eq_sum_primesLE_log] at hg; push_cast at hg
  have := sum_le_card_nsmul ((16 * x).primesLE \ x.primesLE) (fun p : ℕ => log p) (log (16 * x)) fun p hp => by
    have := Nat.mem_primesLE.1 (mem_sdiff.1 hp).1; exact log_le_log (by exact_mod_cast this.2.pos) (by exact_mod_cast this.1)
  rw [nsmul_eq_mul] at this; unfold bd
  linarith [le_abs_self (log (16 * x + 1)), Chebyshev.theta_le_log4_mul_x x.cast_nonneg,
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) (sqrt_nonneg (16 * x : ℝ)), mul_self_sqrt (by positivity : (0 : ℝ) ≤ 16 * x),
    (by exact_mod_cast hx : (1 : ℝ) ≤ x), mul_le_mul_of_nonneg_right log_two_gt_d9.le x.cast_nonneg,
    mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)) x.cast_nonneg]

private lemma pl (D H C : ℕ) (hH : 0 < H) : ∀ᶠ q : ℕ in atTop, C * q ^ D < #(bd (H * q ^ (D + 1))) := by
  filter_upwards [(tendsto_atTop_mono (fun q => (Nat.le_self_pow D.add_one_ne_zero q).trans (Nat.le_mul_of_pos_left _ hH)) tendsto_id).eventually tg,
    tendsto_natCast_atTop_atTop.eventually (isLittleO_log_id_atTop.bound (c := 1 / (2 * (C + 1) * (D + 1))) (by positivity)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (C + 1) * log (16 * H) + 1), eventually_ge_atTop 1] with q hg hl hq hq1
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq1; push_cast at hg
  rw [← mul_assoc, log_mul (by simp; omega) (pow_pos hq0 _).ne', log_pow, Nat.cast_succ, pow_succ (q : ℝ)] at hg
  simp only [norm_eq_abs, id, abs_of_pos hq0] at hl; have := (le_abs_self _).trans hl; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at this
  have hL : 0 ≤ log (16 * H) + (D + 1) * log q := add_nonneg (log_nonneg (by norm_cast; omega)) (by positivity)
  have := mul_lt_mul_of_pos_left (by linarith : (C + 1) * (log (16 * H) + (D + 1) * log q) < q) (pow_pos hq0 D)
  have := mul_nonneg (pow_pos hq0 D).le hL; have := mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 hH) (by positivity : (0 : ℝ) ≤ q ^ D * q)
  exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (C * q ^ D : ℝ) * _ < #(bd (H * q ^ (D + 1))) * _) hL

private def wt (q p D : ℕ) := ∑ i : Fin (D + 1), i.val * tm q p i

private lemma wb (q p D : ℕ) (hq : 0 < q) : wt q p D ≤ (D + 1) * q ^ (D + 1) := by
  have := ex q p (D + 1); have := Nat.mod_lt p (pow_pos hq (D + 1)); have := Nat.mod_add_div' p (q ^ (D + 1))
  exact (sum_le_sum fun i _ => Nat.mul_le_mul_right _ i.isLt.le).trans (by rw [← mul_sum]; gcongr; linarith)

private lemma ob (q D n : ℕ) (hq : 0 < q) (hn : 16 * ((D + 1) * q ^ (D + 1)) ≤ n)
    (hmany : (D + 1) * (16 * (D + 1) + 1) * q ^ D < #(bd ((D + 1) * q ^ (D + 1)))) : D * ((D + 1) * q ^ (D + 1)) ≤ h n := by
  set X := (D + 1) * q ^ (D + 1)
  have props {p} (hp : p ∈ bd X) : p.Prime ∧ X < p ∧ p ≤ 16 * X := by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hp; rw [Nat.mem_primesLE] at h1 h2; exact ⟨h1.2, not_le.1 fun k => h2 ⟨k, h1.2⟩, h1.1⟩
  have fst {p} (hp : p ∈ bd X) : X - wt q p D < p := (Nat.sub_le ..).trans_lt (props hp).2.1
  obtain ⟨M, hM, modm⟩ : ∃ M, 0 < M ∧ ∀ p ∈ bd X, p ∣ M + (X - wt q p D) := by
    obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset (fun p => p - (X - wt q p D)) id (bd X) (fun p hp => (props hp).1.ne_zero) fun p hp r hr e => (Nat.coprime_primes (props hp).1 (props hr).1).2 e
    exact ⟨m + ∏ p ∈ bd X, p, (prod_pos fun p hp => (props hp).1.pos).trans_le (Nat.le_add_left ..), fun p hp =>
      Nat.modEq_zero_iff_dvd.1 ((((hm p hp).add (dvd_prod_of_mem id hp).modEq_zero_nat).add_right _).trans (by simp [Nat.sub_add_cancel (fst hp).le, Nat.ModEq]))⟩
  by_contra! hs; obtain ⟨a, inj, ha⟩ := hsp n M hM
  choose idx hidx using fun v : bd X => (⟨⟨_, Nat.count_strict_mono (props v.2).1 (Nat.lt_succ_of_le ((props v.2).2.2.trans hn))⟩, Nat.nth_count (props v.2).1⟩ : ∃ i : Fin n.primeCounting, Nat.nth Nat.Prime i = v)
  have exj (v : bd X) : ∃ j : Fin (D + 1), a (idx v) = M + (X - wt q v D) + j * v := by
    obtain ⟨hl, hu, hd⟩ := ha (idx v); rw [hidx] at hd
    have e : (a (idx v) - M) % v = X - wt q v D := by
      have := (Nat.modEq_zero_iff_dvd.2 hd).trans (Nat.modEq_zero_iff_dvd.2 (modm v v.2)).symm
      rw [← Nat.mod_eq_of_lt (fst v.2)]; exact Nat.ModEq.add_left_cancel' M (by rwa [Nat.add_sub_of_le hl.le])
    refine ⟨⟨(a (idx v) - M) / v, Nat.div_lt_of_lt_mul ?_⟩, ?_⟩
    · have := Nat.mul_le_mul_left D (props v.2).2.1.le; rw [Nat.mul_comm, add_one_mul]; omega
    · have := Nat.mod_add_div' (a (idx v) - M) v; rw [e] at this; dsimp only; omega
  choose j hj using exj
  have hc : Function.Injective fun v : bd X => (j v, (⟨v / q ^ (D + 1), Nat.div_lt_of_lt_mul (by have := (props v.2).2.2; have := pow_pos hq (D + 1); dsimp [X] at *; linarith)⟩ : Fin (16 * (D + 1) + 1)),
      fun i : Fin D => (⟨dg q v ((j v).succAbove i), Nat.mod_lt _ hq⟩ : Fin q)) := by
    intro v w e; simp only [Prod.mk.injEq, Fin.mk.injEq, funext_iff] at e; obtain ⟨h1, h2, h3⟩ := e
    have e1 := hj v; have e2 := hj w; rw [← h1] at e2 h3
    have hcn : (j v : ℕ) * v + wt q w D = (j v : ℕ) * w + wt q v D := by
      have f1 := congrArg ((j v).1 * ·) (ex q v (D + 1)); have f2 := congrArg ((j v).1 * ·) (ex q w (D + 1)); rw [h2] at f1
      have hs : ∑ i : Fin (D + 1), ((j v : ℕ) * tm q v i + i * tm q w i) = ∑ i : Fin (D + 1), ((j v : ℕ) * tm q w i + i * tm q v i) :=
        sum_congr rfl fun i _ => by
          by_cases hi : i = j v
          · subst hi; omega
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi; simp only [tm, Fin.mk.inj (h3 l)]
      simp only [sum_add_distrib, ← mul_sum] at hs; unfold wt; linarith
    have := wb q v D hq; have := wb q w D hq
    exact Subtype.ext (by rw [← hidx v, ← hidx w, inj (show a (idx v) = a (idx w) by omega)])
  have := Fintype.card_le_of_injective _ hc; simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at this; linarith

theorem OMA.solution : type_of% @Erdos860.erdos_860.variants.ruzsa := tendsto_atTop.2 fun b => by
  obtain ⟨c, hc⟩ := exists_nat_gt b; let D := 32 * c; let f q := 16 * ((D + 1) * q ^ (D + 1))
  have hf q : q ≤ f q := by dsimp [f]; linarith [Nat.le_self_pow D.add_one_ne_zero q, Nat.zero_le (D * q ^ (D + 1))]
  have hsb : ∀ᶠ q : ℕ in atTop, (q + 1) ^ (D + 1) ≤ 2 * q ^ (D + 1) := by
    filter_upwards [((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow (D + 1)).eventually_le_const (show (1 + 0 : ℝ) ^ (D + 1) < 2 by norm_num), eventually_ge_atTop 1] with q hq hpos
    have hh : (1 + 1 / (q : ℝ)) * q = q + 1 := by field_simp
    exact_mod_cast (by rw [← hh, mul_pow]; gcongr : ((q : ℝ) + 1) ^ (D + 1) ≤ 2 * q ^ (D + 1))
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 ((pl D (D + 1) ((D + 1) * (16 * (D + 1) + 1)) (by omega)).and (hsb.and (eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop (f Q), eventually_ge_atTop 1] with n hn hn1
  let q := Nat.findGreatest (f · ≤ n) n; obtain ⟨hm, hs, hq1⟩ := hQ q (Nat.le_findGreatest ((hf Q).trans hn) hn)
  have hhi : n < f (q + 1) := not_le.1 fun k => Nat.findGreatest_is_greatest (Nat.lt_succ_self q) ((hf _).trans k) k
  have := ob q D n hq1 (Nat.findGreatest_spec (P := (f · ≤ n)) ((hf Q).trans hn) hn) hm
  have := Nat.mul_le_mul_left (D + 1) hs
  have hmul : (D * n : ℝ) ≤ 32 * h n := by exact_mod_cast (by have := Nat.mul_le_mul_left D (show n ≤ 32 * ((D + 1) * q ^ (D + 1)) by dsimp [f] at hhi; linarith); linarith : D * n ≤ 32 * h n)
  rw [le_div_iff₀ (Nat.cast_pos.2 hn1)]; dsimp [D] at hmul; push_cast at hmul; linarith [mul_le_mul_of_nonneg_right hc.le n.cast_nonneg]

end
