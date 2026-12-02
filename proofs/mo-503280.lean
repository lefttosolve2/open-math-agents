import OMAStatements.S_mo_503280
import Mathlib

/-!
Proof for mo-503280 (the union bound sketched in the statement). If M(c) ≥ k ≥ 1 then c is
constant on some k × k block with corner (x, y), x, y < n. The colourings constant (with value b)
on a block B number 2^(n² - |B|) ≤ 2^(n² - k²), so at most 2 n² 2^(n² - k²) colourings have
M ≥ k, and since M ≤ n always, E_n ≤ k + 2 n³ / 2^(k²). With k = ⌊√(4 (log₂ n + 1))⌋ + 1 we get
2^(k²) > n⁴, so E_n ≤ k + 2/n = O(√(log n)), hence E_n / log n → 0 and the limsup is 0.
-/

open OMA.S_mo_503280 Filter

namespace OMA.P503280

variable {n : ℕ}

/-- The `k × k` block with corner `(x, y)`. -/
def blk (n x y k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => x ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < x + k ∧ y ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < y + k)

/-- Colourings with value `b` on `B`. -/
def fix (B : Finset (Fin n × Fin n)) (b : Bool) : Finset (Fin n × Fin n → Bool) :=
  Finset.univ.filter (fun c => ∀ p ∈ B, c p = b)

theorem card_fix (B : Finset (Fin n × Fin n)) (b : Bool) :
    (fix B b).card ≤ 2 ^ (n * n - B.card) := by
  classical
  have h1 : (fix B b).card ≤ (Finset.univ : Finset ({p // p ∉ B} → Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun c q => c q.1) (fun _ _ => Finset.mem_univ _) ?_
    intro c hc d hd hcd
    simp only [fix, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hd
    funext p
    by_cases hp : p ∈ B
    · rw [hc p hp, hd p hp]
    · exact congrFun hcd ⟨p, hp⟩
  refine h1.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

theorem card_blk (x y k : ℕ) (hx : x + k ≤ n) (hy : y + k ≤ n) : k * k ≤ (blk n x y k).card := by
  have : (Finset.univ : Finset (Fin k × Fin k)).card ≤ (blk n x y k).card := by
    refine Finset.card_le_card_of_injOn
      (fun q => ((⟨x + q.1, by omega⟩ : Fin n), (⟨y + q.2, by omega⟩ : Fin n))) ?_ ?_
    · intro q _
      simp only [blk, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      omega
    · intro q _ r _ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      ext <;> omega
  simpa using this

theorem card_fix_blk (x y k : ℕ) (hx : x + k ≤ n) (hy : y + k ≤ n) (b : Bool) :
    (fix (blk n x y k) b).card * 2 ^ (k * k) ≤ 2 ^ (n * n) := by
  have hB := card_blk x y k hx hy
  have hBn : (blk n x y k).card ≤ n * n := by
    have := Finset.card_le_univ (blk n x y k)
    simpa using this
  calc (fix (blk n x y k) b).card * 2 ^ (k * k)
      ≤ 2 ^ (n * n - (blk n x y k).card) * 2 ^ (blk n x y k).card :=
        Nat.mul_le_mul (card_fix _ b) (Nat.pow_le_pow_right (by norm_num) hB)
    _ = 2 ^ (n * n) := by rw [← pow_add, Nat.sub_add_cancel hBn]

theorem M_le (c : Fin n × Fin n → Bool) : M n c ≤ n := by
  apply csSup_le'
  rintro k ⟨_, x, y, hx, _, _⟩
  omega

theorem exists_blk (c : Fin n × Fin n → Bool) (k : ℕ) (hk : 1 ≤ k) (hM : k ≤ M n c) :
    ∃ x ∈ Finset.range n, ∃ y ∈ Finset.range n, ∃ b : Bool, c ∈ fix (blk n x y k) b ∧
      x + k ≤ n ∧ y + k ≤ n := by
  have hne : {k | HasSquare n c k}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : M n c = 0 := by rw [M, h, csSup_empty]; rfl
    omega
  have hbdd : BddAbove {k | HasSquare n c k} := ⟨n, by
    rintro k ⟨_, x, y, hx, _, _⟩; omega⟩
  obtain ⟨_, x, y, hx, hy, b, hb⟩ := Nat.sSup_mem hne hbdd
  refine ⟨x, Finset.mem_range.2 (by unfold M at hM; omega), y,
    Finset.mem_range.2 (by unfold M at hM; omega), b, ?_, by unfold M at hM; omega,
    by unfold M at hM; omega⟩
  simp only [fix, blk, Finset.mem_filter, Finset.mem_univ, true_and]
  intro p hp
  unfold M at hM
  exact hb p hp.1 (by omega) hp.2.2.1 (by omega)

/-- The main union bound, in natural numbers. -/
theorem sum_bound (k : ℕ) (hk : 1 ≤ k) :
    (∑ c : Fin n × Fin n → Bool, M n c) * 2 ^ (k * k) ≤
      k * 2 ^ (n * n) * 2 ^ (k * k) + n * (n * n * 2 * 2 ^ (n * n)) := by
  classical
  set bad := Finset.univ.filter (fun c : Fin n × Fin n → Bool => k ≤ M n c)
  have hsum : ∑ c : Fin n × Fin n → Bool, M n c ≤ k * 2 ^ (n * n) + n * bad.card := by
    have : ∀ c : Fin n × Fin n → Bool, M n c ≤ k + n * (if k ≤ M n c then 1 else 0) := by
      intro c
      have := M_le c
      split_ifs with h <;> omega
    calc ∑ c, M n c ≤ ∑ c : Fin n × Fin n → Bool, (k + n * (if k ≤ M n c then 1 else 0)) :=
          Finset.sum_le_sum fun c _ => this c
      _ = k * 2 ^ (n * n) + n * bad.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
          simp [bad, Fintype.card_prod]; ring
  have hbad : bad ⊆ (Finset.range n).biUnion fun x => (Finset.range n).biUnion fun y =>
      (Finset.univ : Finset Bool).biUnion fun b =>
        if x + k ≤ n ∧ y + k ≤ n then fix (blk n x y k) b else ∅ := by
    intro c hc
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨x, hx, y, hy, b, hcb, hxk, hyk⟩ := exists_blk c k hk hc
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨x, hx, y, hy, b, by rw [if_pos ⟨hxk, hyk⟩]; exact hcb⟩
  have hcard : bad.card * 2 ^ (k * k) ≤ n * n * 2 * 2 ^ (n * n) := by
    calc bad.card * 2 ^ (k * k)
        ≤ (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, ∑ b : Bool,
            (if x + k ≤ n ∧ y + k ≤ n then fix (blk n x y k) b else ∅).card) * 2 ^ (k * k) := by
          apply Nat.mul_le_mul_right
          refine (Finset.card_le_card hbad).trans ?_
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _ => ?_)
          exact Finset.card_biUnion_le
      _ ≤ ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, ∑ b : Bool, 2 ^ (n * n) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun b _ => ?_
          split_ifs with h
          · exact card_fix_blk x y k h.1 h.2 b
          · simp
      _ = n * n * 2 * 2 ^ (n * n) := by simp; ring
  calc (∑ c, M n c) * 2 ^ (k * k) ≤ (k * 2 ^ (n * n) + n * bad.card) * 2 ^ (k * k) :=
        Nat.mul_le_mul_right _ hsum
    _ = k * 2 ^ (n * n) * 2 ^ (k * k) + n * (bad.card * 2 ^ (k * k)) := by ring
    _ ≤ k * 2 ^ (n * n) * 2 ^ (k * k) + n * (n * n * 2 * 2 ^ (n * n)) := by
        gcongr

theorem E_bound (n k : ℕ) (hk : 1 ≤ k) :
    E n ≤ k + 2 * (n : ℝ) ^ 3 / 2 ^ (k * k) := by
  have h := sum_bound (n := n) k hk
  have hR : ((∑ c : Fin n × Fin n → Bool, M n c : ℕ) : ℝ) * 2 ^ (k * k) ≤
      k * 2 ^ (n * n) * 2 ^ (k * k) + n * (n * n * 2 * 2 ^ (n * n)) := by exact_mod_cast h
  rw [E, Nat.cast_sum] at *
  rw [div_le_iff₀ (by positivity), show n ^ 2 = n * n by ring]
  have e : ((k : ℝ) + 2 * (n : ℝ) ^ 3 / 2 ^ (k * k)) * 2 ^ (n * n) * 2 ^ (k * k) =
      k * 2 ^ (n * n) * 2 ^ (k * k) + n * (n * n * 2 * 2 ^ (n * n)) := by
    field_simp
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (k * k))
  rw [e]; exact hR

/-- The block size used for `n`. -/
def kf (n : ℕ) : ℕ := Nat.sqrt (4 * (Nat.log 2 n + 1)) + 1

theorem pow_lt (n : ℕ) (_hn : 1 ≤ n) : (n : ℝ) ^ 4 < 2 ^ (kf n * kf n) := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n ^ 4 < (2 ^ (Nat.log 2 n + 1)) ^ 4 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : 4 * (Nat.log 2 n + 1) < kf n * kf n := Nat.lt_succ_sqrt _
  have h4 : n ^ 4 < 2 ^ (kf n * kf n) := by
    calc n ^ 4 < (2 ^ (Nat.log 2 n + 1)) ^ 4 := h2
      _ = 2 ^ (4 * (Nat.log 2 n + 1)) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (kf n * kf n) := Nat.pow_le_pow_right (by norm_num) h3.le
  exact_mod_cast h4

theorem kf_le (n : ℕ) (hn : 1 ≤ n) : (kf n : ℝ) ≤ Real.sqrt (8 * Real.log n + 4) + 1 := by
  have hL : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast h1)
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    have h4 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h5 : (0 : ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith
  have hs : (Nat.sqrt (4 * (Nat.log 2 n + 1)) : ℝ) ≤ Real.sqrt (8 * Real.log n + 4) := by
    refine Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt ?_)
    push_cast; linarith
  unfold kf; push_cast; linarith

theorem E_nonneg (n : ℕ) : 0 ≤ E n := by
  unfold E; positivity

theorem upper (n : ℕ) (hn : 3 ≤ n) :
    E n / Real.log n ≤ 4 / Real.sqrt (Real.log n) + 3 / Real.log n := by
  have hn1 : 1 ≤ n := by omega
  have ht : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set t := Real.log n with htdef
  have hE := E_bound n (kf n) (by unfold kf; omega)
  have hpow := pow_lt n hn1
  have hnpos : (0 : ℝ) < n := by positivity
  have hfrac : 2 * (n : ℝ) ^ 3 / 2 ^ (kf n * kf n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [pow_pos hnpos 3]
  have hk := kf_le n hn1
  have hsq : Real.sqrt (8 * t + 4) ≤ 4 * Real.sqrt t := by
    rw [show (4 : ℝ) * Real.sqrt t = Real.sqrt (16 * t) by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hE2 : E n ≤ 4 * Real.sqrt t + 3 := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 (by linarith)
  have htt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
  rw [div_le_iff₀ (by linarith)]
  have : (4 / Real.sqrt t + 3 / t) * t = 4 * Real.sqrt t + 3 := by
    field_simp
    nlinarith [htt]
  rw [this]; exact hE2

end OMA.P503280

open OMA.P503280 in
theorem OMA.solution : type_of% @OMA.S_mo_503280.main := by
  have h1 : Tendsto (fun t : ℝ => 4 / Real.sqrt t + 3 / t) atTop (nhds 0) := by
    have := (tendsto_const_nhds (x := (4 : ℝ))).div_atTop Real.tendsto_sqrt_atTop
    have h' := (tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_id
    simpa using this.add h'
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := h1.comp hlog
  have h : Tendsto (fun n : ℕ => E n / Real.log n) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards with n
      exact div_nonneg (E_nonneg n) (Real.log_natCast_nonneg n)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact upper n hn
  exact h.limsup_eq
