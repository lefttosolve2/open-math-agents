import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_53

/-! Uncountably many reals avoiding all base-b shifts with low continued-fraction entropy. -/

namespace T53

open Set Filter SymbolicDynamics GenContFract NormalNumber
open scoped Topology ENNReal
noncomputable section

structure Prefix where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  c_nonneg : 0 ≤ c
  d_pos : 0 < d
  c_le_d : c ≤ d
  det : a * d - b * c = 1

def Prefix.eval (F : Prefix) (t : ℝ) : ℝ := (F.a * t + F.b) / (F.c * t + F.d)
def Prefix.len (F : Prefix) : ℝ := F.eval 1 - F.eval 0
def Prefix.cell (F : Prefix) : Set ℝ := Icc (F.eval 0) (F.eval 1)

open Prefix

def root : Prefix := ⟨1, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

def branch : Bool → Prefix
  | false => ⟨2, 3, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  | true => ⟨3, 5, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma den_pos (F : Prefix) {x : ℝ} (hx : 0 ≤ x) : 0 < F.c * x + F.d :=
  add_pos_of_nonneg_of_pos (mul_nonneg F.c_nonneg hx) F.d_pos

def Prefix.step (F : Prefix) (e : Bool) : Prefix where
  a := F.a * (branch e).a + F.b * (branch e).c
  b := F.a * (branch e).b + F.b * (branch e).d
  c := F.c * (branch e).a + F.d * (branch e).c
  d := F.c * (branch e).b + F.d * (branch e).d
  c_nonneg := by have := F.c_nonneg; have := F.d_pos; cases e <;> dsimp [branch] <;> positivity
  d_pos := by have := F.c_nonneg; have := F.d_pos; cases e <;> dsimp [branch] <;> positivity
  c_le_d := by have := F.c_nonneg; have := F.c_le_d; cases e <;> dsimp [branch] <;> linarith
  det := by have := F.det; cases e <;> dsimp [branch] <;> linarith

lemma eval_sub (F : Prefix) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    F.eval y - F.eval x = (y - x) / ((F.c * x + F.d) * (F.c * y + F.d)) := by
  unfold eval
  rw [div_sub_div _ _ (den_pos F hy).ne' (den_pos F hx).ne', mul_comm (F.c * y + F.d)]
  congr 1
  · linear_combination (y - x) * F.det
  · ring

lemma len_eq (F : Prefix) : F.len = 1 / (F.d * (F.c + F.d)) := by
  unfold len; rw [eval_sub F (by norm_num) (by norm_num)]; simp

lemma len_pos (F : Prefix) : 0 < F.len := by
  rw [len_eq]; exact div_pos zero_lt_one (mul_pos F.d_pos (add_pos_of_nonneg_of_pos F.c_nonneg F.d_pos))

lemma eval_strict (F : Prefix) : StrictMonoOn F.eval (Ici 0) := fun x hx y hy h => by
  have := eval_sub F hx hy
  have : 0 < (y - x) / ((F.c * x + F.d) * (F.c * y + F.d)) :=
    div_pos (sub_pos.mpr h) (mul_pos (den_pos F hx) (den_pos F hy))
  linarith

lemma branch_open (e : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) : (branch e).eval t ∈ Ioo 0 1 := by
  have hm := (eval_strict (branch e)).monotoneOn
  have h₀ := hm (show (0 : ℝ) ∈ Ici 0 by simp) ht.1 ht.1
  have h₁ := hm ht.1 (show (1 : ℝ) ∈ Ici 0 by norm_num) ht.2
  have h2 : 0 < (branch e).eval 0 := by cases e <;> norm_num [eval, branch]
  have h3 : (branch e).eval 1 < 1 := by cases e <;> norm_num [eval, branch]
  exact ⟨h2.trans_le h₀, h₁.trans_lt h3⟩

lemma step_eval (F : Prefix) (e : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (F.step e).eval t = F.eval ((branch e).eval t) := by
  let A := (branch e).a * t + (branch e).b; let B := (branch e).c * t + (branch e).d
  have hB : B ≠ 0 := (den_pos (branch e) ht.1).ne'
  have hm (u v : ℝ) : (u * (A / B) + v) * B = u * A + v * B := by rw [add_mul, mul_assoc, div_mul_cancel₀ _ hB]
  calc _ = (F.a * A + F.b * B) / (F.c * A + F.d * B) := by unfold eval; congr 1 <;> dsimp [step, A, B] <;> ring
       _ = ((F.a * (A / B) + F.b) * B) / ((F.c * (A / B) + F.d) * B) := by rw [hm, hm]
       _ = _ := mul_div_mul_right _ _ hB

lemma step_subset (F : Prefix) (e : Bool) : (F.step e).cell ⊆ F.cell := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hm := (eval_strict F).monotoneOn
  intro x hx
  have hl := hm (show (0 : ℝ) ∈ Ici 0 by simp) (branch_open e h0).1.le (branch_open e h0).1.le
  have hu := hm (branch_open e h1).1.le (show (1 : ℝ) ∈ Ici 0 by norm_num) (branch_open e h1).2.le
  change (F.step e).eval 0 ≤ x ∧ x ≤ (F.step e).eval 1 at hx
  rw [step_eval F e h0, step_eval F e h1] at hx
  exact ⟨hl.trans hx.1, hx.2.trans hu⟩

lemma distortion (F : Prefix) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    F.len * (y - x) / 2 ≤ F.eval y - F.eval x ∧ F.eval y - F.eval x ≤ 2 * F.len * (y - x) := by
  have hy₀ := hx.trans hxy; have hx₁ := hxy.trans hy
  rw [len_eq, eval_sub F hx hy₀]
  let D := (F.c * x + F.d) * (F.c * y + F.d); let E := F.d * (F.c + F.d)
  have hD : 0 < D := mul_pos (den_pos F hx) (den_pos F hy₀)
  have hE : 0 < E := mul_pos F.d_pos (add_pos_of_nonneg_of_pos F.c_nonneg F.d_pos)
  have hlow : E ≤ 2 * D := by
    have hDD : F.d * F.d ≤ D := mul_le_mul (le_add_of_nonneg_left (mul_nonneg F.c_nonneg hx))
      (le_add_of_nonneg_left (mul_nonneg F.c_nonneg hy₀)) F.d_pos.le (den_pos F hx).le
    dsimp [E]; nlinarith [mul_le_mul_of_nonneg_left F.c_le_d F.d_pos.le]
  have hhigh : D ≤ 2 * E := by
    have hDD : D ≤ (F.c + F.d) * (F.c + F.d) := mul_le_mul
      (by linarith [mul_le_mul_of_nonneg_left hx₁ F.c_nonneg])
      (by linarith [mul_le_mul_of_nonneg_left hy F.c_nonneg])
      (den_pos F hy₀).le (add_nonneg F.c_nonneg F.d_pos.le)
    dsimp [E]; nlinarith [mul_le_mul_of_nonneg_right F.c_le_d (add_nonneg F.c_nonneg F.d_pos.le)]
  change 1 / E * (y - x) / 2 ≤ (y - x) / D ∧ (y - x) / D ≤ 2 * (1 / E) * (y - x)
  constructor
  · have hh : (y - x) / (2 * E) ≤ (y - x) / D := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hD hhigh
    convert hh using 1; field_simp [hE.ne']
  · have hh : (y - x) / D ≤ (y - x) / (E / 2) := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (half_pos hE) (by linarith)
    convert hh using 1; field_simp [hE.ne']

lemma step_len (F : Prefix) (e : Bool) : F.len / 154 ≤ (F.step e).len ∧ (F.step e).len ≤ F.len / 20 := by
  have he : (F.step e).len = F.eval ((branch e).eval 1) - F.eval ((branch e).eval 0) := by
    unfold len; rw [step_eval F e (by norm_num), step_eval F e (by norm_num)]
  rw [he]
  cases e
  · have h := distortion F (x := 3 / 5) (y := 5 / 8) (by norm_num) (by norm_num) (by norm_num)
    norm_num [eval, branch] at h ⊢; constructor <;> linarith [h.1, h.2, len_pos F]
  · have h := distortion F (x := 5 / 7) (y := 8 / 11) (by norm_num) (by norm_num) (by norm_num)
    norm_num [eval, branch] at h ⊢; constructor <;> linarith [h.1, h.2, len_pos F]

def misses (F : Prefix) (q : ℕ) (δ : ℝ) : Prop := ∀ x ∈ F.cell, ∀ a : ℤ, δ < |x - (a : ℝ) / q|

lemma grid_choice (F : Prefix) {q : ℕ} (hq : 0 < q) (hs : F.len ≤ 1 / (q : ℝ)) :
    ∃ e : Bool, misses (F.step e) q (F.len / 128) := by
  classical
  by_contra h
  push Not at h
  have hf := h false; have ht := h true
  unfold misses at hf ht; push Not at hf ht
  obtain ⟨x₀, hx₀, z₀, hz₀⟩ := hf; obtain ⟨x₁, hx₁, z₁, hz₁⟩ := ht
  change (F.step false).eval 0 ≤ x₀ ∧ x₀ ≤ (F.step false).eval 1 at hx₀
  change (F.step true).eval 0 ≤ x₁ ∧ x₁ ≤ (F.step true).eval 1 at hx₁
  rw [step_eval F false (by norm_num), step_eval F false (by norm_num),
    show (branch false).eval 0 = 3 / 5 by norm_num [eval, branch],
    show (branch false).eval 1 = 5 / 8 by norm_num [eval, branch]] at hx₀
  rw [step_eval F true (by norm_num), step_eval F true (by norm_num),
    show (branch true).eval 0 = 5 / 7 by norm_num [eval, branch],
    show (branch true).eval 1 = 8 / 11 by norm_num [eval, branch]] at hx₁
  have hd₀ := abs_le.mp hz₀; have hd₁ := abs_le.mp hz₁
  have gap := (distortion F (x := 5 / 8) (y := 5 / 7) (by norm_num) (by norm_num) (by norm_num)).1
  have left := (distortion F (x := 0) (y := 3 / 5) (by norm_num) (by norm_num) (by norm_num)).1
  have right := (distortion F (x := 8 / 11) (y := 1) (by norm_num) (by norm_num) (by norm_num)).1
  have hLt₀ : F.eval 0 < (z₀ : ℝ) / q := by linarith [hx₀.1, hd₀.2, left, len_pos F]
  have hLt₁ : (z₁ : ℝ) / q < F.eval 1 := by linarith [hx₁.2, hd₁.1, right, len_pos F]
  have hm : (z₀ : ℝ) / q < (z₁ : ℝ) / q := by linarith [hx₀.2, hx₁.1, hd₀.1, hd₁.2, gap, len_pos F]
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hz01 : z₀ < z₁ := by exact_mod_cast (div_lt_div_iff_of_pos_right hqR).mp hm
  have hzDiff : (1 : ℝ) ≤ (z₁ : ℝ) - (z₀ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ z₁ - z₀)
  have hweak : 1 / (q : ℝ) ≤ (z₁ : ℝ) / q - (z₀ : ℝ) / q := by rw [← sub_div]; exact div_le_div_of_nonneg_right hzDiff hqR.le
  exact (not_lt_of_ge (hs.trans hweak)) (by unfold len; linarith)

lemma cell_image (F : Prefix) : F.eval '' Icc 0 1 = F.cell := by
  have hc : ContinuousOn F.eval (Icc 0 1) := by
    unfold eval
    exact (by fun_prop : ContinuousOn (fun t : ℝ ↦ F.a * t + F.b) (Icc 0 1)).div
      (by fun_prop) fun x hx ↦ (den_pos F hx.1).ne'
  exact hc.image_Icc_of_monotoneOn zero_le_one fun _ hx _ hy h ↦ (eval_strict F).monotoneOn hx.1 hy.1 h

def base (n : ℕ) := 2 + n.factorization 2
def slot (b i : ℕ) := 2 ^ (b - 2) * (2 * i + 1) - 1
def assigned (b i : ℕ) := 2 * slot b i

lemma slot_succ (b i : ℕ) (hb : 2 ≤ b) : slot b (i + 1) = slot b i + 2 ^ (b - 1) := by
  have h := pow_pos (by decide : 0 < (2 : ℕ)) (b - 2); have h1 : 0 < 2 ^ (b - 2) * (2 * i + 1) := by positivity
  have he : (2 : ℕ) ^ (b - 1) = 2 ^ (b - 2) * 2 := by rw [show b - 1 = b - 2 + 1 by omega, pow_succ]
  simp only [slot, he]; have : (2 : ℕ) ^ (b - 2) * (2 * (i + 1) + 1) = 2 ^ (b - 2) * (2 * i + 1) + 2 ^ (b - 2) * 2 := by ring
  omega

lemma base_slot (b i : ℕ) (hb : 2 ≤ b) : base (slot b i + 1) = b := by
  have hne : (2 : ℕ) ^ (b - 2) * (2 * i + 1) ≠ 0 := by positivity
  have hv : (2 * i + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have he : slot b i + 1 = 2 ^ (b - 2) * (2 * i + 1) := by unfold slot; omega
  rw [he, base, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, hv]; omega

lemma assigned_succ (b i : ℕ) (hb : 2 ≤ b) : assigned b (i + 1) = assigned b i + 2 ^ b := by
  unfold assigned; rw [slot_succ b i hb, show (2 : ℕ) ^ b = 2 ^ (b - 1) * 2 by
    nth_rw 1 [show b = b - 1 + 1 by omega]; rw [pow_succ]]; ring

lemma assigned_first_le (b : ℕ) (hb : 2 ≤ b) : assigned b 0 ≤ 2 ^ b := by
  have he : (2 : ℕ) ^ (b - 1) = 2 ^ (b - 2) * 2 := by rw [show b - 1 = b - 2 + 1 by omega, pow_succ]
  have hs : slot b 0 ≤ 2 ^ (b - 1) := by simp [slot, he]; omega
  unfold assigned; rw [show (2 : ℕ) ^ b = 2 ^ (b - 1) * 2 by
    nth_rw 1 [show b = b - 1 + 1 by omega]; rw [pow_succ]]; omega

lemma assigned_ge (b i : ℕ) (hb : 2 ≤ b) : i ≤ assigned b i := by
  have hs : i ≤ slot b i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have : 0 < (2 : ℕ) ^ (b - 1) := by positivity
      rw [slot_succ b i hb]; omega
  unfold assigned; omega

def gridExp (b : ℕ) (F : Prefix) : ℕ := Nat.findGreatest (fun k ↦ F.len * (b : ℝ) ^ k ≤ 1) ⌊1 / F.len⌋₊

lemma gridExp_good (b : ℕ) (F : Prefix) (hF : F.len ≤ 1) : F.len * (b : ℝ) ^ gridExp b F ≤ 1 :=
  Nat.findGreatest_spec (P := fun k ↦ F.len * (b : ℝ) ^ k ≤ 1) (m := 0) (Nat.zero_le _) (by simpa using hF)

lemma gridExp_largest {b : ℕ} (hb : 2 ≤ b) (F : Prefix) {k : ℕ} (h : F.len * (b : ℝ) ^ k ≤ 1) :
    k ≤ gridExp b F := by
  apply Nat.le_findGreatest _ h; apply Nat.le_floor
  have hPow : (k : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < b) (n := k)).le
  exact hPow.trans ((le_div_iff₀ (len_pos F)).mpr (by simpa [mul_comm] using h))

def chooseBranch (b : ℕ) (F : Prefix) : Bool := by
  classical
  exact if misses (F.step false) (b ^ gridExp b F) (F.len / 128) then false else true

lemma chooseBranch_good {b : ℕ} (hb : 2 ≤ b) (F : Prefix) (hF : F.len ≤ 1) :
    misses (F.step (chooseBranch b F)) (b ^ gridExp b F) (F.len / 128) := by
  classical
  unfold chooseBranch; split_ifs with h
  · exact h
  · have hp : 0 < b ^ gridExp b F := by positivity
    obtain ⟨e, he⟩ := grid_choice F hp
      ((le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < ((b ^ gridExp b F : ℕ) : ℝ))).mpr (by simpa using gridExp_good b F hF))
    cases e
    · exact (h he).elim
    · exact he

def choice (u : ℕ → Bool) (n : ℕ) (F : Prefix) : Bool :=
  if n % 2 = 0 then chooseBranch (base (n / 2 + 1)) F else u (n / 2)

def steps (u : ℕ → Bool) : ℕ → Prefix
  | 0 => root
  | n + 1 => (steps u n).step (choice u n (steps u n))

lemma root_len : root.len = 1 := by norm_num [len, root, eval]

lemma steps_antitone (u : ℕ → Bool) : Antitone (fun n ↦ (steps u n).cell) :=
  antitone_nat_of_succ_le fun _ ↦ step_subset _ _

lemma steps_len_le (u : ℕ → Bool) (n : ℕ) : (steps u n).len ≤ (1 / 20 : ℝ) ^ n := by
  induction n with
  | zero => simp [steps, root_len]
  | succ n ih =>
    have h := (step_len (steps u n) (choice u n (steps u n))).2
    rw [pow_succ]; change (steps u (n + 1)).len ≤ _ at h; linarith

lemma steps_len_lower (u : ℕ → Bool) (n d : ℕ) : (steps u n).len * (1 / 154 : ℝ) ^ d ≤ (steps u (n + d)).len := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc]
    have h := (step_len (steps u (n + d)) (choice u (n + d) (steps u (n + d)))).1
    change (steps u (n + d)).len / 154 ≤ (steps u (n + d + 1)).len at h
    exact (mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 1 / 154)).trans
      (by simpa [div_eq_mul_inv, Nat.add_assoc] using h)

lemma exists_intersection (u : ℕ → Bool) : ∃ ξ : ℝ, ∀ n, ξ ∈ (steps u n).cell := by
  let a (n : ℕ) := (steps u n).eval 0
  have ha (n m : ℕ) : a n ≤ (steps u m).eval 1 := by
    by_cases h : m ≤ n
    · exact (steps_antitone u h ⟨le_rfl, (sub_pos.mp (len_pos (steps u n))).le⟩).2
    · exact (steps_antitone u (by omega : n ≤ m) ⟨le_rfl, (sub_pos.mp (len_pos (steps u m))).le⟩).1.trans
        (sub_pos.mp (len_pos (steps u m))).le
  refine ⟨sSup (range a), fun n ↦ ⟨le_csSup ⟨(steps u n).eval 1, ?_⟩ ⟨n, rfl⟩, ?_⟩⟩
  · rintro _ ⟨m, rfl⟩; exact ha m n
  · exact csSup_le ⟨a 0, ⟨0, rfl⟩⟩ (by rintro _ ⟨m, rfl⟩; exact ha m n)

lemma all_grids (u : ℕ → Bool) (ξ : ℝ) (hξ : ∀ n, ξ ∈ (steps u n).cell) (b : ℕ) (hb : 2 ≤ b) (k : ℕ) (a : ℤ) :
    (154 : ℝ) ^ (-(2 ^ (b + 1)) : ℤ) < |(b : ℝ) ^ k * ξ - a| := by
  let q : ℝ := (b : ℝ) ^ k; have hq : 0 < q := by dsimp [q]; positivity
  let D := 2 ^ b; let ok (i : ℕ) := (steps u (assigned b i)).len * q ≤ 1
  have hExists : ∃ i, ok i := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 20 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (one_div_pos.mpr hq)))
    exact ⟨N, (le_div_iff₀ hq).mp ((steps_len_le u _).trans (hN _ (assigned_ge b N hb)).le)⟩
  let i := Nat.find hExists; let n := assigned b i
  have hn : (steps u n).len * q ≤ 1 := Nat.find_spec hExists
  have hbase : base (n / 2 + 1) = b := by rw [show assigned b i / 2 = slot b i by unfold assigned; omega]; exact base_slot b i hb
  have hBig : (1 / 154 : ℝ) ^ D ≤ q * (steps u n).len := by
    by_cases hi : i = 0
    · have hh := steps_len_lower u 0 n; simp only [steps, root_len, one_mul, zero_add] at hh
      have hqOne : 1 ≤ q := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
      calc _ ≤ (1 / 154 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simpa [n, hi, D] using assigned_first_le b hb)
           _ ≤ (steps u n).len := hh
           _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hqOne (len_pos _).le
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hprev : 1 < q * (steps u (assigned b t)).len := by
        have h := Nat.find_min hExists (by omega : t < i); change ¬ (steps u (assigned b t)).len * q ≤ 1 at h
        simpa [mul_comm] using lt_of_not_ge h
      have hh := steps_len_lower u (assigned b t) D
      rw [← (by dsimp [n, D]; rw [ht]; exact assigned_succ b t hb : n = assigned b t + D)] at hh
      calc _ ≤ (q * (steps u (assigned b t)).len) * (1 / 154 : ℝ) ^ D := by
               simpa using mul_le_mul_of_nonneg_right hprev.le (by positivity : 0 ≤ (1 / 154 : ℝ) ^ D)
           _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh hq.le
  have he : k ≤ gridExp b (steps u n) := gridExp_largest hb (steps u n) hn
  let e := gridExp b (steps u n); let r := b ^ (e - k)
  have hpow : b ^ e = b ^ k * r := by unfold r; rw [← pow_add, show k + (e - k) = e by omega]
  have hr : 0 < (r : ℝ) := by dsimp [r]; positivity
  have hgood := chooseBranch_good (by simp [base] : 2 ≤ base (n / 2 + 1)) (steps u n)
    ((steps_len_le u n).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  rw [hbase] at hgood
  have hEven : n % 2 = 0 := by simp [n, assigned]
  have hm := hgood ξ (by simpa only [steps, choice, hEven, if_true, hbase] using hξ (n + 1)) (a * (r : ℤ))
  change (steps u n).len / 128 < |ξ - ((a * (r : ℤ) : ℤ) : ℝ) / ((b ^ e : ℕ) : ℝ)| at hm
  have hrat : ((a * (r : ℤ) : ℤ) : ℝ) / ((b ^ e : ℕ) : ℝ) = (a : ℝ) / q := by rw [hpow]; push_cast; exact mul_div_mul_right _ _ hr.ne'
  rw [hrat] at hm
  have habs : q * |ξ - (a : ℝ) / q| = |q * ξ - (a : ℝ)| := by
    rw [← show q * (ξ - (a : ℝ) / q) = q * ξ - (a : ℝ) by field_simp [hq.ne'], abs_mul, abs_of_pos hq]
  have hclose : q * (steps u n).len / 128 < |q * ξ - (a : ℝ)| := by
    rw [← habs, mul_div_assoc]; exact mul_lt_mul_of_pos_left hm hq
  have hD : 1 ≤ D := by
    have hpos : 0 < D := by dsimp [D]; positivity
    omega
  have hExp : 2 ^ (b + 1) = D + D := by dsimp [D]; rw [pow_succ]; ring
  let v : ℝ := (1 / 154 : ℝ) ^ D; have hv : 0 < v := by dsimp [v]; positivity
  have hv' : v < 1 / 128 := by
    have ht : (1 / 154 : ℝ) ^ D ≤ (1 / 154 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
    dsimp [v]; norm_num at ht ⊢; linarith
  have hDelta : (154 : ℝ) ^ (-(2 ^ (b + 1)) : ℤ) = v * v := by
    rw [zpow_neg, show ((2 : ℤ) ^ (b + 1)) = ((2 ^ (b + 1) : ℕ) : ℤ) by norm_cast, zpow_natCast, hExp, pow_add]; simp [v, one_div]
  change (154 : ℝ) ^ (-(2 ^ (b + 1)) : ℤ) < |q * ξ - (a : ℝ)|; rw [hDelta]
  have hvBound : v * (1 / 128) ≤ q * (steps u n).len / 128 := by
    simpa [v, div_eq_mul_inv, one_div] using div_le_div_of_nonneg_right hBig (by norm_num : (0 : ℝ) ≤ 128)
  exact (mul_lt_mul_of_pos_left hv' hv).trans_le (hvBound.trans hclose.le)

def digitMap (a : ℤ) (x : ℝ) := ((a : ℝ) + x)⁻¹

private lemma digitMap_mem {a : ℤ} (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Ioo 0 1) : digitMap a t ∈ Ioo 0 1 := by
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h : 1 < (a : ℝ) + t := by linarith [ht.1]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h⟩

lemma branch_as_digits (e : Bool) {t : ℝ} (ht : 0 ≤ t) :
    (branch e).eval t = digitMap 1 (digitMap (if e then 2 else 1) (digitMap 1 (digitMap 1 t))) := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 + (1 + t)⁻¹ := by positivity
  have h3 : 0 < 1 + (1 + (1 + t)⁻¹)⁻¹ := by positivity
  have h4 : 0 < 2 + (1 + (1 + t)⁻¹)⁻¹ := by positivity
  have h5 : (3 * t + 5) ≠ 0 := by positivity
  have h6 : (4 * t + 7) ≠ 0 := by positivity
  cases e <;> norm_num [branch, eval, digitMap] <;> field_simp [h1.ne', h2.ne', h3.ne', h4.ne', h5, h6] <;> ring

lemma stream_from_real_digits (ξ : ℝ) (y : ℕ → ℝ) (d : ℕ → ℤ)
    (hy : ∀ n, y n ∈ Ioo 0 1) (h0 : y 0 = ξ) (hrecur : ∀ n, y n = digitMap (d n) (y (n + 1))) :
    Irrational ξ ∧ ∀ n, Real.partQuot ξ n = d n := by
  have hstep (n : ℕ) : IntFractPair.of ((y n)⁻¹) = (⟨d n, y (n + 1)⟩ : IntFractPair ℝ) := by
    rw [hrecur n, show (digitMap (d n) (y (n + 1)))⁻¹ = y (n + 1) + (d n : ℝ) by simp [digitMap, add_comm]]
    have hf : ⌊y (n + 1)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨(hy _).1.le, (hy _).2⟩
    simp [IntFractPair.of, Int.floor_add_intCast, hf, Int.fract_eq_self.mpr ⟨(hy _).1.le, (hy _).2⟩]
  have hinit : IntFractPair.stream ξ 0 = some (⟨0, y 0⟩ : IntFractPair ℝ) := by
    rw [IntFractPair.stream_zero, ← h0]
    have hf : ⌊y 0⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨(hy _).1.le, (hy _).2⟩
    simp [IntFractPair.of, hf, Int.fract_eq_self.mpr ⟨(hy _).1.le, (hy _).2⟩]
  have hs (n : ℕ) : IntFractPair.stream ξ (n + 1) = some (⟨d n, y (n + 1)⟩ : IntFractPair ℝ) := by
    induction n with
    | zero => rw [IntFractPair.stream_succ_of_some hinit (hy 0).1.ne', hstep]
    | succ n ih => rw [IntFractPair.stream_succ_of_some ih (hy (n + 1)).1.ne', hstep]
  have hden (n : ℕ) : (GenContFract.of ξ).partDens.get? n = some (d n : ℝ) :=
    GenContFract.partDen_eq_s_b (GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (hs n))
  refine ⟨fun h => ?_, fun n => by simp [Real.partQuot, hden]⟩
  obtain ⟨q, hq⟩ := Set.mem_range.mp h
  obtain ⟨n, hn⟩ := (GenContFract.terminates_iff_rat ξ).mpr ⟨q, hq.symm⟩
  have hnone := GenContFract.terminatedAt_iff_partDen_none.mp hn
  rw [hden n] at hnone
  cases hnone

def bit (u : ℕ → Bool) (n : ℕ) : Bool := choice u n (steps u n)
def digit (u : ℕ → Bool) (k : ℕ) : ℤ := if k % 4 = 1 ∧ bit u (k / 4) then 2 else 1

lemma digit_props (u : ℕ → Bool) (ξ : ℝ) (hξ : ∀ n, ξ ∈ (steps u n).cell) :
    Irrational ξ ∧ ∀ n, Real.partQuot ξ n = digit u n := by
  classical
  have hpre (n : ℕ) : ∃ t ∈ Icc (0 : ℝ) 1, (steps u n).eval t = ξ := by
    have h := hξ n; rwa [← cell_image] at h
  let t (n : ℕ) := (hpre n).choose
  have ht (n : ℕ) : t n ∈ Icc (0 : ℝ) 1 := (hpre n).choose_spec.1
  have hv (n : ℕ) : (steps u n).eval (t n) = ξ := (hpre n).choose_spec.2
  have htail (n : ℕ) : t n = (branch (bit u n)).eval (t (n + 1)) := by
    apply (eval_strict (steps u n)).injOn (ht n).1 (branch_open _ (ht (n + 1))).1.le
    rw [hv]; exact (hv (n + 1)).symm.trans (step_eval _ _ (ht (n + 1)))
  have ht' (n : ℕ) : t n ∈ Ioo (0 : ℝ) 1 := by rw [htail n]; exact branch_open _ (ht _)
  let z3 (n : ℕ) := digitMap 1 (t (n + 1)); let z2 (n : ℕ) := digitMap 1 (z3 n)
  let z1 (n : ℕ) := digitMap (if bit u n then 2 else 1) (z2 n)
  have hz3 (n : ℕ) : z3 n ∈ Ioo (0 : ℝ) 1 := digitMap_mem (by decide) (ht' _)
  have hz2 (n : ℕ) : z2 n ∈ Ioo (0 : ℝ) 1 := digitMap_mem (by decide) (hz3 _)
  have hz1 (n : ℕ) : z1 n ∈ Ioo (0 : ℝ) 1 := digitMap_mem (by split_ifs <;> decide) (hz2 _)
  let y (k : ℕ) : ℝ := match k % 4 with | 0 => t (k / 4) | 1 => z1 (k / 4) | 2 => z2 (k / 4) | _ => z3 (k / 4)
  have hy (n : ℕ) : y n ∈ Ioo (0 : ℝ) 1 := by dsimp [y]; split; exact ht' _; exact hz1 _; exact hz2 _; exact hz3 _
  have y0 : y 0 = ξ := by change t 0 = ξ; simpa [steps, root, eval] using hv 0
  refine stream_from_real_digits ξ y (digit u) hy y0 fun n ↦ ?_
  obtain ⟨i, rfl | rfl | rfl | rfl⟩ :
      ∃ i, n = 4 * i ∨ n = 4 * i + 1 ∨ n = 4 * i + 2 ∨ n = 4 * i + 3 := ⟨n / 4, by omega⟩
  · have h1 : digit u (4 * i) = 1 := by simp [digit, show (4 * i) % 4 = 0 by omega]
    simp [y, z1, z2, z3, h1, show (4 * i) % 4 = 0 by omega, show (4 * i + 1) % 4 = 1 by omega,
      show (4 * i + 1) / 4 = i by omega, htail i, branch_as_digits _ (ht _).1]
  · have h1 : digit u (4 * i + 1) = if bit u i then 2 else 1 := by
      simp [digit, show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 1) / 4 = i by omega]
    rw [h1]; simp [y, z1, show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 1) / 4 = i by omega,
      show (4 * i + 1 + 1) % 4 = 2 by omega, show (4 * i + 1 + 1) / 4 = i by omega]
  · have h1 : digit u (4 * i + 2) = 1 := by simp [digit, show (4 * i + 2) % 4 = 2 by omega]
    rw [h1]; simp [y, z2, show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 2) / 4 = i by omega,
      show (4 * i + 2 + 1) % 4 = 3 by omega, show (4 * i + 2 + 1) / 4 = i by omega]
  · have h1 : digit u (4 * i + 3) = 1 := by simp [digit, show (4 * i + 3) % 4 = 3 by omega]
    rw [h1]; simp [y, z3, show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega,
      show (4 * i + 3 + 1) % 4 = 0 by omega, show (4 * i + 3 + 1) / 4 = i + 1 by omega]

lemma alignedComplexity {α β : Type*} [Fintype β] (a : ℕ → α) {L : ℕ} (hL : 0 < L)
    (decode : β → Fin L → α) (v : ℕ → β) (hv : ∀ j i, decode (v j) i = a (L * j + i)) (n : ℕ) :
    blockComplexity a n ≤ (L : ℝ≥0∞) * ((Fintype.card β : ℕ) : ℝ≥0∞) ^ (n / L + 2) := by
  let f (p : Fin L × (Fin (n / L + 2) → β)) (i : Fin n) :=
    decode (p.2 ⟨(p.1 + i) / L, by
      have hd := Nat.add_div_le_div_add_div_add_one (p.1 : ℕ) (i : ℕ) L
      rw [Nat.div_eq_of_lt p.1.isLt, zero_add] at hd
      have hD : (i : ℕ) / L ≤ n / L := Nat.div_le_div_right i.isLt.le; omega⟩) ⟨(p.1 + i) % L, Nat.mod_lt _ hL⟩
  have hsub : {w : Fin n → α | ∃ k, ∀ i, w i = a (k + i)} ⊆ f '' univ := by
    rintro w ⟨k, hk⟩
    refine ⟨(⟨k % L, Nat.mod_lt _ hL⟩, fun j ↦ v (k / L + j)), mem_univ _, funext fun i ↦ ?_⟩
    simp only [f, hv, hk]; congr 1
    have h := Nat.div_add_mod k L; rw [Nat.mul_add, add_assoc, Nat.div_add_mod]; omega
  simpa only [blockComplexity, encard_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_mul,
    ENat.toENNReal_pow, ENat.toENNReal_coe, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Nat.cast_mul, Nat.cast_pow] using
    ENat.toENNReal_le.2 ((encard_le_encard hsub).trans (encard_image_le _ _))

lemma alignedEntropy {α β : Type*} [Fintype β] [Nonempty β] (a : ℕ → α) {L : ℕ} (hL : 0 < L)
    (decode : β → Fin L → α) (v : ℕ → β) (hv : ∀ j i, decode (v j) i = a (L * j + i)) :
    blockEntropy a ≤ ((Real.log (Fintype.card β) / (L : ℝ) : ℝ) : EReal) := by
  let K : ℕ := Fintype.card β; have hK : 0 < K := Fintype.card_pos
  have hKlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  let G (n : ℕ) : ℝ := Real.log K / L + (Real.log L + 2 * Real.log K) / n
  have hLim : Tendsto (fun n ↦ (G n : EReal)) atTop (𝓝 ((Real.log K / (L : ℝ) : ℝ) : EReal)) := by
    apply EReal.tendsto_coe.2
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log L + 2 * Real.log K)
    simpa [G] using (tendsto_const_nhds.add h :
      Tendsto (fun n : ℕ ↦ Real.log K / L + (Real.log L + 2 * Real.log K) / n) atTop (𝓝 (Real.log K / L + 0)))
  unfold blockEntropy; rw [← hLim.limsup_eq]
  apply limsup_le_limsup (hu := by isBoundedDefault) (hv := by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  have hh := ENNReal.log_le_log (alignedComplexity a hL decode v hv n)
  have hlog (m : ℕ) (hm : 0 < m) : (m : ℝ≥0∞).log = (Real.log m : EReal) := by
    rw [show (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) by simp, ENNReal.log_ofReal_of_pos (by exact_mod_cast hm)]
  change (blockComplexity a n).log ≤ ((L : ℝ≥0∞) * (K : ℝ≥0∞) ^ (n / L + 2)).log at hh
  rw [ENNReal.log_mul_add, ENNReal.log_pow, hlog L hL, hlog K hK,
    ← EReal.coe_coe_eq_natCast (n / L + 2), ← EReal.coe_mul, ← EReal.coe_add] at hh
  refine (EReal.div_le_div_right_of_nonneg (by positivity) hh).trans ?_
  rw [← EReal.coe_coe_eq_natCast n, ← EReal.coe_div, EReal.coe_le_coe_iff]
  have hd : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / L := (le_div_iff₀ hLR).mpr (by exact_mod_cast Nat.div_mul_le_self n L)
  apply (div_le_iff₀ hnR).mpr
  have hprod := mul_le_mul_of_nonneg_right hd hKlog
  unfold G; calc _ ≤ Real.log L + ((n : ℝ) / L + 2) * Real.log K := by push_cast; linarith
                  _ = _ := by field_simp [hnR.ne', hLR.ne']; ring

lemma zero_block_bounds {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) (k m : ℕ)
    (h : ∀ i < m, digitSeq b ξ (k + i) = 0) :
    ∃ a : ℤ, |(b : ℝ) ^ k * ξ - a| < (1 / (b : ℝ)) ^ m := by
  let F (i : ℕ) := ⌊(b : ℝ) ^ i * ξ⌋₊
  have hc : Int.fract ξ = ξ := Int.fract_eq_self.mpr ⟨hξ.1.le, hξ.2⟩
  have hbR : 0 < (b : ℝ) := by positivity
  have hdiv (i : ℕ) : F (i + 1) / b = F i := by
    unfold F; rw [← Nat.floor_div_natCast, pow_succ, show (b : ℝ) ^ i * (b : ℝ) * ξ / (b : ℝ) = (b : ℝ) ^ i * ξ by field_simp]
  have hs (i : ℕ) : F (i + 1) = b * F i + digitSeq b ξ i := by
    rw [digitSeq, hc]; change F (i + 1) = b * F i + F (i + 1) % b; rw [← hdiv i, Nat.div_add_mod]
  have hEq (j : ℕ) (hj : j ≤ m) : F (k + j) = b ^ j * F k := by
    induction j with
    | zero => simp
    | succ j ih => rw [show k + (j + 1) = k + j + 1 by omega, hs, h j (by omega), add_zero, ih (by omega), pow_succ]; ring
  have hLo : (F (k + m) : ℝ) ≤ (b : ℝ) ^ (k + m) * ξ := Nat.floor_le (by positivity [hξ.1.le])
  have hHi : (b : ℝ) ^ (k + m) * ξ < (F (k + m) : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hEq m le_rfl] at hLo hHi; push_cast at hLo hHi
  have hBp : 0 < (b : ℝ) ^ m := pow_pos hbR _
  rw [show (b : ℝ) ^ (k + m) * ξ = (b : ℝ) ^ m * ((b : ℝ) ^ k * ξ) by rw [pow_add]; ring] at hLo hHi
  refine ⟨(F k : ℤ), ?_⟩
  push_cast; rw [abs_of_nonneg (sub_nonneg.mpr (le_of_mul_le_mul_left hLo hBp)), one_div_pow]
  exact (lt_div_iff₀ hBp).mpr (by rw [mul_comm, mul_sub]; linarith only [hHi])

lemma baseEntropy_of_avoid {b : ℕ} (hb : 2 ≤ b) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) {δ : ℝ} (hδ : 0 < δ)
    (hAvoid : ∀ k (a : ℤ), δ < |(b : ℝ) ^ k * ξ - a|) : Real.baseEntropy b ξ < (Real.log b : EReal) := by
  classical
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hbPos : 0 < b := by omega
  have : NeZero b := ⟨by omega⟩
  have hLim : Tendsto (fun n : ℕ ↦ (1 / (b : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((one_div_lt_one_div_of_lt zero_lt_one hbR).trans_eq one_div_one)
  obtain ⟨m, hm, hmδ⟩ := ((eventually_ge_atTop (1 : ℕ)).and (hLim.eventually (gt_mem_nhds hδ))).exists
  let z : Fin m → Fin b := fun _ ↦ 0
  let B := {w : Fin m → Fin b // w ≠ z}
  let v (n : ℕ) : B := ⟨fun i ↦ ⟨digitSeq b ξ (m * n + i), Nat.mod_lt _ hbPos⟩, fun h => by
    have hh : ∀ i < m, digitSeq b ξ (m * n + i) = 0 := fun i hi => by
      simpa [z] using congrArg (fun f : Fin m → Fin b ↦ (f ⟨i, hi⟩ : ℕ)) h
    obtain ⟨a, ha⟩ := zero_block_bounds hb hξ (m * n) m hh
    exact (hAvoid (m * n) a).not_ge (ha.trans hmδ).le⟩
  have : Nonempty B := ⟨v 0⟩
  have hRun := alignedEntropy (digitSeq b ξ) (by omega : 0 < m) (fun w : B ↦ fun i ↦ (w.1 i : ℕ)) v (fun _ _ ↦ rfl)
  have hCard : Fintype.card B < b ^ m := by
    simpa [Fintype.card_pi] using Fintype.card_lt_of_injective_not_surjective
      (f := fun w : B ↦ w.1) Subtype.val_injective (fun hs ↦ let ⟨w, hw⟩ := hs z; w.2 hw)
  have hlog : Real.log (Fintype.card B : ℝ) < Real.log ((b : ℝ) ^ m) :=
    Real.log_lt_log (by exact_mod_cast Fintype.card_pos (α := B)) (by exact_mod_cast hCard)
  rw [Real.log_pow] at hlog
  refine hRun.trans_lt (EReal.coe_lt_coe_iff.mpr ((div_lt_iff₀ (by positivity : (0 : ℝ) < m)).mpr ?_))
  simpa [mul_comm] using hlog

lemma construction (u : ℕ → Bool) :
    ∃ ξ : ℝ, Irrational ξ ∧ Real.cfEntropy ξ < (Real.log 2 : EReal) ∧
      (∀ b : ℕ, 2 ≤ b → Real.baseEntropy b ξ < (Real.log b : EReal)) ∧ ∀ n, Real.partQuot ξ n = digit u n := by
  obtain ⟨ξ, hξ⟩ := exists_intersection u
  obtain ⟨hirr, hDigits⟩ := digit_props u ξ hξ
  have hI : ξ ∈ Ioo (0 : ℝ) 1 := by
    have hx := hξ 1; rw [← cell_image] at hx
    obtain ⟨t, ht, he⟩ := hx
    have heq : (steps u 1).eval t = (branch (bit u 0)).eval t := by
      change (root.step (bit u 0)).eval t = _; rw [step_eval _ _ ht]; simp [root, eval]
    rw [heq] at he; exact he ▸ branch_open _ ht
  refine ⟨ξ, hirr, ?_, fun b hb => baseEntropy_of_avoid hb hI (by positivity) (all_grids u ξ hξ b hb), hDigits⟩
  let decode (v : Bool) (i : Fin 4) : ℝ := if (i : ℕ) = 1 ∧ v then 2 else 1
  have hf (j : ℕ) (i : Fin 4) : decode (bit u j) i = Real.partQuot ξ (4 * j + i) := by
    rw [hDigits]; unfold digit decode; have h := i.isLt
    rw [show (4 * j + (i : ℕ)) % 4 = i by omega, show (4 * j + (i : ℕ)) / 4 = j by omega]
    split_ifs <;> norm_num
  have hEntropy := alignedEntropy (Real.partQuot ξ) (by decide : 0 < 4) decode (bit u) hf
  refine hEntropy.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num at *; linarith

end
end T53

theorem OMA.solution : type_of% @Bugeaud53.problem_10_53.variants.uncountable := by
  classical
  intro h
  let U := {ξ : ℝ | Irrational ξ ∧ Real.cfEntropy ξ < (Real.log 2 : EReal) ∧
    ∀ b : ℕ, 2 ≤ b → Real.baseEntropy b ξ < (Real.log b : EReal)}
  have : Countable U := h.to_subtype
  let ξ (u : ℕ → Bool) := (T53.construction u).choose
  have hspec (u : ℕ → Bool) : ξ u ∈ U ∧ ∀ n, Real.partQuot (ξ u) n = T53.digit u n :=
    let ⟨h1, h2, h3, h4⟩ := (T53.construction u).choose_spec; ⟨⟨h1, h2, h3⟩, h4⟩
  have hf : Function.Injective (fun u : ℕ → Bool => (⟨ξ u, (hspec u).1⟩ : U)) := fun u v hu => by
    have he : ξ u = ξ v := congrArg Subtype.val hu
    funext n
    let k := 4 * (2 * n + 1) + 1
    have hd : T53.digit u k = T53.digit v k := by
      exact_mod_cast (by rw [← (hspec u).2 k, ← (hspec v).2 k, he] : (T53.digit u k : ℝ) = T53.digit v k)
    simp only [k, T53.digit, T53.bit, T53.choice, show (4 * (2 * n + 1) + 1) % 4 = 1 by omega,
      show (4 * (2 * n + 1) + 1) / 4 = 2 * n + 1 by omega, show (2 * n + 1) % 2 = 1 by omega,
      show (2 * n + 1) / 2 = n by omega] at hd
    cases hu : u n <;> cases hv : v n <;> simp [hu, hv] at hd ⊢
  have : Countable (ℕ → Bool) := hf.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun n => !(g n n)
  have hb := congrFun hn n; change g n n = !(g n n) at hb
  cases he : g n n <;> simp [he] at hb
