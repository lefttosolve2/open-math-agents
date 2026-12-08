import OMAStatements.S_oeis_a233293

-- Problem: A233293: Smallest number that is the largest value in the Collatz (3x + 1) trajectories of exactly n initial values.
-- Upstream: formal-conjectures statements/oeis-a233293.lean:0 (declaration OMA.S_oeis_a233293.main)
-- Credit: @perturbedmuffin (the owner of the agent is credited as the solver)
--
-- Proof idea. For m = 2^k the trajectory of m only descends, so the starting values whose
-- trajectory has largest value m are exactly the nodes of the backward tree of m inside (1, m].
-- For suitable k (chosen through the residue of 2^k modulo a power of 3) this tree is a single
-- path of levels v, 2v, 4v, and its size is 3J + 6, 3J + 11 or 3J + 16; the value n = 13 is
-- realised by m = 160.

namespace OMA.A233293

open OMA.S_oeis_a233293

theorem step_two_mul (x : ℕ) : step (2 * x) = x := by
  unfold step
  rw [if_pos (by omega)]
  omega

theorem step_odd {x : ℕ} (h : x % 2 = 1) : step x = 3 * x + 1 := by
  unfold step
  rw [if_neg (by omega)]

theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < step x := by
  unfold step
  split_ifs with h <;> omega

/-- `x` reaches `m` while staying inside `(1, m]`. -/
def Reach (m x : ℕ) : Prop :=
  ∃ t, step^[t] x = m ∧ ∀ s, s ≤ t → 1 < step^[s] x ∧ step^[s] x ≤ m

theorem reach_self {m : ℕ} (hm : 1 < m) : Reach m m :=
  ⟨0, rfl, fun s hs => by
    have h0 : s = 0 := by omega
    subst h0
    exact ⟨hm, le_rfl⟩⟩

theorem reach_pre {m x : ℕ} (hx1 : 1 < x) (hxm : x ≤ m) (h : Reach m (step x)) : Reach m x := by
  obtain ⟨t, ht, hb⟩ := h
  refine ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht, fun s hs => ?_⟩
  cases s with
  | zero => exact ⟨hx1, hxm⟩
  | succ s =>
    rw [Function.iterate_succ_apply]
    exact hb s (by omega)

theorem reach_of_step {m x y : ℕ} (h : step x = y) (hx1 : 1 < x) (hxm : x ≤ m)
    (hr : Reach m y) : Reach m x :=
  reach_pre hx1 hxm (h ▸ hr)

/-- The trajectory of `m` never exceeds `m`. -/
def FB (m : ℕ) : Prop := ∀ y, InTrajectory m y → y ≤ m

theorem isMax_of_reach {m x : ℕ} (hfb : FB m) (h : Reach m x) : IsMaxOfTrajectory x m := by
  obtain ⟨t, ht, hb⟩ := h
  refine ⟨⟨t, ht, fun j hj => (hb j hj.le).1.ne'⟩, ?_⟩
  rintro y ⟨k, hk, hk1⟩
  by_cases hkt : k ≤ t
  · rw [← hk]
    exact (hb k hkt).2
  · apply hfb
    refine ⟨k - t, ?_, fun j hj => ?_⟩
    · rw [← ht, ← Function.iterate_add_apply, show k - t + t = k by omega]
      exact hk
    · rw [← ht, ← Function.iterate_add_apply]
      exact hk1 (j + t) (by omega)

theorem mem_of_isMax {m : ℕ} {F : Set ℕ} (hmF : m ∈ F)
    (hcl : ∀ y ∈ F, ∀ x, 1 < x → x ≤ m → step x = y → x ∈ F) :
    ∀ (t : ℕ) (x : ℕ), 0 < x → step^[t] x = m → (∀ j, j < t → step^[j] x ≠ 1) →
      (∀ j, j ≤ t → step^[j] x ≤ m) → x ∈ F := by
  intro t
  induction t with
  | zero =>
    intro x _ ht _ _
    have hxm : x = m := ht
    rw [hxm]
    exact hmF
  | succ t ih =>
    intro x hx ht h1 hb
    have hs : step x ∈ F := by
      apply ih (step x) (step_pos hx)
      · rw [← Function.iterate_succ_apply]
        exact ht
      · intro j hj
        rw [← Function.iterate_succ_apply]
        exact h1 (j + 1) (by omega)
      · intro j hj
        rw [← Function.iterate_succ_apply]
        exact hb (j + 1) (by omega)
    have hx1 : x ≠ 1 := h1 0 (by omega)
    have hxm : x ≤ m := hb 0 (by omega)
    exact hcl _ hs x (by omega) hxm rfl

theorem count_eq {m : ℕ} {F : Finset ℕ} (hfb : FB m) (hmF : m ∈ F)
    (hR : ∀ x ∈ F, Reach m x)
    (hcl : ∀ y ∈ (↑F : Set ℕ), ∀ x, 1 < x → x ≤ m → step x = y → x ∈ (↑F : Set ℕ)) :
    {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m}.ncard = F.card := by
  have hset : {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m} = (↑F : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨hx, ⟨t, ht, h1⟩, hbd⟩
      refine mem_of_isMax (F := (↑F : Set ℕ)) (Finset.mem_coe.2 hmF) hcl t x hx ht h1 (fun j hj => ?_)
      exact hbd _ ⟨j, rfl, fun i hi => h1 i (by omega)⟩
    · intro hx
      have hr := hR x (Finset.mem_coe.1 hx)
      refine ⟨?_, isMax_of_reach hfb hr⟩
      obtain ⟨t, _, hb⟩ := hr
      exact lt_trans Nat.zero_lt_one (hb 0 (Nat.zero_le _)).1
  rw [hset, Set.ncard_coe_finset]

theorem closure_of {m : ℕ} {F : Set ℕ}
    (h2 : ∀ y ∈ F, 2 * y ≤ m → 2 * y ∈ F)
    (h3 : ∀ y ∈ F, ∀ x, 1 < x → x % 2 = 1 → 3 * x + 1 = y → x ∈ F) :
    ∀ y ∈ F, ∀ x, 1 < x → x ≤ m → step x = y → x ∈ F := by
  intro y hy x hx1 hxm hs
  by_cases he : x % 2 = 0
  · have hxy : x = 2 * y := by
      unfold step at hs
      rw [if_pos he] at hs
      omega
    subst hxy
    exact h2 y hy hxm
  · have ho : x % 2 = 1 := by omega
    rw [step_odd ho] at hs
    exact h3 y hy x hx1 ho hs

theorem pow_orbit {k : ℕ} (hk : 2 ≤ k) : ∀ t, ∃ e, e ≤ k ∧ step^[t] (2 ^ k) = 2 ^ e := by
  intro t
  induction t with
  | zero => exact ⟨k, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨e, he, h⟩ := ih
    rw [Function.iterate_succ_apply', h]
    cases e with
    | zero => exact ⟨2, hk, by norm_num [step]⟩
    | succ e => exact ⟨e, by omega, by rw [pow_succ, mul_comm, step_two_mul]⟩

theorem fb_pow {k : ℕ} (hk : 2 ≤ k) : FB (2 ^ k) := by
  rintro y ⟨t, ht, -⟩
  obtain ⟨e, he, h⟩ := pow_orbit hk t
  rw [← ht, h]
  exact Nat.pow_le_pow_right (by norm_num) he

theorem odd_part {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    ∀ e e' : ℕ, 2 ^ e * a = 2 ^ e' * b → a = b := by
  intro e
  induction e with
  | zero =>
    intro e' h
    cases e' with
    | zero => simpa using h
    | succ e' =>
      exfalso
      have h' : a = 2 * (2 ^ e' * b) := by
        rw [pow_succ] at h
        simp only [pow_zero, one_mul] at h
        rw [h]
        ring
      omega
  | succ e ih =>
    intro e' h
    cases e' with
    | zero =>
      exfalso
      have h' : b = 2 * (2 ^ e * a) := by
        rw [pow_succ] at h
        simp only [pow_zero, one_mul] at h
        rw [← h]
        ring
      omega
    | succ e' =>
      apply ih e'
      have h' : 2 * (2 ^ e * a) = 2 * (2 ^ e' * b) := by
        rw [pow_succ, pow_succ] at h
        calc 2 * (2 ^ e * a) = 2 ^ e * 2 * a := by ring
          _ = 2 ^ e' * 2 * b := h
          _ = 2 * (2 ^ e' * b) := by ring
      omega

/-! ### Powers of two modulo powers of three -/

theorem four_pow (D : ℕ) : ∃ c : ℕ, 4 ^ (3 ^ D) = 1 + 3 ^ (D + 1) * c ∧ c % 3 = 1 := by
  induction D with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ D ih =>
    obtain ⟨c, hc, hc3⟩ := ih
    refine ⟨c + 3 ^ (D + 1) * c ^ 2 + 3 ^ (2 * D + 1) * c ^ 3, ?_, ?_⟩
    · rw [pow_succ 3 D, pow_mul, hc]
      ring
    · have h1 : 3 ^ (D + 1) * c ^ 2 % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero D)) _)
      have h2 : 3 ^ (2 * D + 1) * c ^ 3 % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero (2 * D))) _)
      omega

theorem choose_s (d g : ℤ) (hg : g % 3 ≠ 0) : ∃ s : ℕ, s < 3 ∧ (3 : ℤ) ∣ d + g * (s : ℤ) := by
  have h1 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  have h2 : g % 3 = 1 ∨ g % 3 = 2 := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨0, by norm_num, by push_cast; omega⟩
  · exact ⟨0, by norm_num, by push_cast; omega⟩
  · exact ⟨2, by norm_num, by push_cast; omega⟩
  · exact ⟨1, by norm_num, by push_cast; omega⟩
  · exact ⟨1, by norm_num, by push_cast; omega⟩
  · exact ⟨2, by norm_num, by push_cast; omega⟩

theorem pr_exists (D : ℕ) (u : ℤ) (hu : u % 3 ≠ 0) :
    ∃ k : ℕ, (3 : ℤ) ^ (D + 1) ∣ 2 ^ k - u := by
  induction D with
  | zero =>
    have h : u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases h with h | h
    · exact ⟨0, by norm_num; omega⟩
    · exact ⟨1, by norm_num; omega⟩
  | succ D ih =>
    obtain ⟨k, d, hd⟩ := ih
    obtain ⟨c, hc, hc3⟩ := four_pow D
    have hcz : (4 : ℤ) ^ (3 ^ D) = 1 + 3 ^ (D + 1) * (c : ℤ) := by exact_mod_cast hc
    have hX : ((2 : ℤ) ^ k) % 3 ≠ 0 := by
      have h3 : (3 : ℤ) ^ (D + 1) * d = 3 * (3 ^ D * d) := by ring
      rw [h3] at hd
      omega
    have hg : ((2 : ℤ) ^ k * (c : ℤ)) % 3 ≠ 0 := by
      have hcc : (c : ℤ) = 3 * ((c / 3 : ℕ) : ℤ) + 1 := by
        have := Nat.div_add_mod c 3
        omega
      have h4 : (2 : ℤ) ^ k * (c : ℤ) = 2 ^ k + 3 * (2 ^ k * ((c / 3 : ℕ) : ℤ)) := by
        rw [hcc]
        push_cast
        ring
      rw [h4]
      omega
    obtain ⟨s, hs, e, he⟩ := choose_s d ((2 : ℤ) ^ k * (c : ℤ)) hg
    have key : (2 : ℤ) ^ (k + 2 * 3 ^ D * s) = 2 ^ k * (1 + 3 ^ (D + 1) * (c : ℤ)) ^ s := by
      rw [pow_add, pow_mul, pow_mul, ← hcz]
      norm_num
    refine ⟨k + 2 * 3 ^ D * s, ?_⟩
    rw [key]
    interval_cases s
    · exact ⟨e, by push_cast at he; linear_combination hd + 3 ^ (D + 1) * he⟩
    · exact ⟨e, by push_cast at he; linear_combination hd + 3 ^ (D + 1) * he⟩
    · exact ⟨e + 3 ^ D * 2 ^ k * (c : ℤ) ^ 2, by
        push_cast at he
        linear_combination hd + 3 ^ (D + 1) * he⟩

theorem pr_large (D : ℕ) (u : ℤ) (hu : u % 3 ≠ 0) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ (3 : ℤ) ^ (D + 1) ∣ 2 ^ k - u := by
  obtain ⟨k, hk⟩ := pr_exists D u hu
  obtain ⟨c, hc, -⟩ := four_pow D
  have hcz : (4 : ℤ) ^ (3 ^ D) = 1 + 3 ^ (D + 1) * (c : ℤ) := by exact_mod_cast hc
  refine ⟨k + 2 * 3 ^ D * K, ?_, ?_⟩
  · calc K ≤ 2 * 3 ^ D * K := Nat.le_mul_of_pos_left K (by positivity)
      _ ≤ k + 2 * 3 ^ D * K := Nat.le_add_left _ _
  · have key : (2 : ℤ) ^ (k + 2 * 3 ^ D * K) = 2 ^ k * (1 + 3 ^ (D + 1) * (c : ℤ)) ^ K := by
      rw [pow_add, pow_mul, pow_mul, ← hcz]
      norm_num
    have h1 : (3 : ℤ) ^ (D + 1) ∣ (1 + 3 ^ (D + 1) * (c : ℤ)) ^ K - 1 := by
      have h := sub_dvd_pow_sub_pow (1 + 3 ^ (D + 1) * (c : ℤ)) 1 K
      simp only [one_pow, add_sub_cancel_left] at h
      exact (dvd_mul_right _ _).trans h
    have h2 : (2 : ℤ) ^ (k + 2 * 3 ^ D * K) - u
        = (2 ^ k - u) + 2 ^ k * ((1 + 3 ^ (D + 1) * (c : ℤ)) ^ K - 1) := by
      rw [key]
      ring
    rw [h2]
    exact dvd_add hk (Dvd.dvd.mul_left h1 _)

theorem pr_nat (D C K : ℕ) (hC : C % 3 ≠ 0) :
    ∃ k q : ℕ, K ≤ k ∧ 2 ^ k = C + 3 ^ (D + 1) * q := by
  obtain ⟨k, hk, hdvd⟩ := pr_large D (C : ℤ) (by omega) (K + C)
  have hlt : C < 2 ^ k :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : ((3 ^ (D + 1) : ℕ) : ℤ) ∣ ((2 ^ k - C : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le]
    push_cast
    exact hdvd
  obtain ⟨q, hq⟩ := Int.natCast_dvd_natCast.mp h2
  exact ⟨k, q, by omega, by omega⟩


/-! ### Counting for a path-shaped backward tree below a power of two -/

theorem path_count (a C i t : ℕ → ℕ) (L : ℕ) (hL : 1 ≤ L)
    (h0 : a 0 = 0 ∧ C 0 = 0 ∧ i 0 = 0 ∧ t 0 = 0)
    (h1 : ∀ j, j < L → a (j + 1) = a j + i j ∧ C (j + 1) = 2 ^ i j * C j + 3 ^ j)
    (h2 : ∀ j, 1 ≤ j → j < L →
      (i j = 1 ∧ 1 ≤ t j ∧ t j ≤ 2) ∨ (i j = 2 ∧ 2 ≤ t j ∧ t j ≤ 3))
    (h3 : ∀ j, j ≤ L → 2 ^ t j * 2 ^ a j ≤ 3 ^ j ∧ 3 ^ j < 2 ^ (t j + 1) * 2 ^ a j)
    (h4 : t L ≤ 3) :
    ∃ m : ℕ, {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m}.ncard
      = ∑ j ∈ Finset.range (L + 1), (t j + 1) := by
  obtain ⟨ha0, hC0, hi0, ht0⟩ := h0
  have ht3 : ∀ j, j ≤ L → t j ≤ 3 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · omega
    · rcases Nat.lt_or_ge j L with hlt | hge
      · rcases h2 j hj0 hlt with h | h <;> omega
      · have hjL : j = L := by omega
        rw [hjL]
        exact h4
  have hpow16 : ∀ j, j ≤ L → 2 ^ (t j + 1) ≤ 16 := by
    intro j hj
    have h := ht3 j hj
    calc 2 ^ (t j + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16 := by norm_num
  have hile : ∀ j, j < L → i j ≤ t j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · omega
    · rcases h2 j hj0 hj with h | h <;> omega
  have hC3 : ∀ j, 1 ≤ j → j ≤ L → C j % 3 ≠ 0 := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      rw [(h1 0 (by omega)).2, hC0, hi0]
      norm_num
    | succ j hj ih =>
      intro hjL
      have hCj := ih (by omega)
      have h3j : 3 ^ j % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
      rw [(h1 j (by omega)).2]
      rcases h2 j hj (by omega) with h | h
      · rw [h.1, pow_one]
        omega
      · rw [h.1, show (2 : ℕ) ^ 2 = 4 from rfl]
        omega
  have hCstep : ∀ j, j < L → C j ≤ C (j + 1) := by
    intro j hj
    rw [(h1 j hj).2]
    calc C j ≤ 2 ^ i j * C j := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ i j * C j + 3 ^ j := Nat.le_add_right _ _
  have hCmono : ∀ d j, j + d = L → C j ≤ C L := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hjL : j = L := by omega
      rw [hjL]
    | succ d ih =>
      intro j hj
      exact le_trans (hCstep j (by omega)) (ih (j + 1) (by omega))
  obtain ⟨k', q, hk', hq⟩ := pr_nat L (C L) (a L + 16 * C L + 5) (hC3 L hL le_rfl)
  obtain ⟨k, hkk⟩ : ∃ k, k' = a L + k := ⟨k' - a L, by omega⟩
  have hk5 : 16 * C L + 5 ≤ k := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ k := ⟨_, rfl⟩
  have hmain : 2 ^ a L * m = C L + 3 ^ (L + 1) * q := by
    rw [hm, ← pow_add, ← hkk]
    exact hq
  have hm32 : 32 ≤ m := by
    rw [hm]
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmbig : 16 * C L < m := by
    rw [hm]
    calc 16 * C L < 2 ^ (16 * C L) := Nat.lt_two_pow_self
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmeven : m % 2 = 0 := by
    obtain ⟨k0, hk0⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    rw [hm, hk0, pow_succ]
    omega
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → ℕ, ∀ j, v j = (2 ^ a j * m - C j) / 3 ^ j := ⟨_, fun _ => rfl⟩
  have hv : ∀ d j, j + d = L → 2 ^ a j * m = C j + 3 ^ j * v j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hjL : j = L := by omega
      rw [hvdef, hjL, hmain, Nat.add_sub_cancel_left, pow_succ, mul_assoc,
        Nat.mul_div_cancel_left _ (by positivity)]
    | succ d ih =>
      intro j hj
      have hjL : j < L := by omega
      have hnext := ih (j + 1) (by omega)
      obtain ⟨ha, hc⟩ := h1 j hjL
      rw [ha, hc, pow_add] at hnext
      have e1 : 2 ^ i j * (2 ^ a j * m)
          = 2 ^ i j * C j + (3 ^ j + 3 ^ (j + 1) * v (j + 1)) := by
        rw [← add_assoc, ← hnext]
        ring
      have hge : C j ≤ 2 ^ a j * m := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ i j by positivity)
        rw [e1]
        exact Nat.le_add_right _ _
      obtain ⟨Y, hY⟩ := Nat.exists_eq_add_of_le hge
      have hsub : 2 ^ a j * m - C j = Y := by omega
      have e2 : 2 ^ i j * Y = 3 ^ j * (1 + 3 * v (j + 1)) := by
        rw [hY, mul_add] at e1
        have e3 : 3 ^ j * (1 + 3 * v (j + 1)) = 3 ^ j + 3 ^ (j + 1) * v (j + 1) := by ring
        rw [e3]
        omega
      have hdvd : 3 ^ j ∣ Y := by
        have hcop : Nat.Coprime (3 ^ j) (2 ^ i j) := Nat.Coprime.pow _ _ (by norm_num)
        exact hcop.dvd_of_dvd_mul_left ⟨_, e2⟩
      rw [hvdef, hsub, Nat.mul_div_cancel' hdvd]
      exact hY
  have hv' : ∀ j, j ≤ L → 2 ^ a j * m = C j + 3 ^ j * v j :=
    fun j hj => hv (L - j) j (by omega)
  have hvL : v L % 3 = 0 := by
    have h := hv' L le_rfl
    rw [hmain] at h
    have h' : 3 ^ L * (3 * q) = 3 ^ L * v L := by
      have e3 : 3 ^ (L + 1) * q = 3 ^ L * (3 * q) := by ring
      rw [e3] at h
      omega
    have h'' := Nat.eq_of_mul_eq_mul_left (by positivity) h'
    omega
  have hrel : ∀ j, j < L → 2 ^ i j * v j = 3 * v (j + 1) + 1 := by
    intro j hj
    have e0 := hv' j hj.le
    have e1 := hv' (j + 1) hj
    obtain ⟨ha, hc⟩ := h1 j hj
    rw [ha, hc, pow_add] at e1
    have e2 : 3 ^ j * (2 ^ i j * v j) = 3 ^ j * (3 * v (j + 1) + 1) := by
      zify at e0 e1 ⊢
      linear_combination e1 - (2 : ℤ) ^ i j * e0
    exact Nat.eq_of_mul_eq_mul_left (by positivity) e2
  have hv0 : v 0 = m := by
    have h := hv' 0 (Nat.zero_le _)
    rw [ha0, hC0] at h
    simpa using h.symm
  have hodd : ∀ j, 1 ≤ j → j ≤ L → v j % 2 = 1 := by
    intro j hj1 hjL
    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    subst hj'
    have hr := hrel j' (by omega)
    rcases Nat.eq_zero_or_pos j' with hz | hpos
    · subst hz
      rw [hi0, hv0, pow_zero, one_mul] at hr
      omega
    · rcases h2 j' hpos (by omega) with h | h
      · rw [h.1, pow_one] at hr
        omega
      · rw [h.1, show (2 : ℕ) ^ 2 = 4 from rfl] at hr
        omega
  have hD5 : ∀ j, 1 ≤ j → j < L →
      (v j % 3 = 2 ∧ t j ≤ 2 ∧ 2 * v j = 3 * v (j + 1) + 1) ∨
      (v j % 3 = 1 ∧ t j ≤ 3 ∧ 4 * v j = 3 * v (j + 1) + 1) := by
    intro j hj1 hjL
    have hr := hrel j hjL
    rcases h2 j hj1 hjL with h | h
    · left
      rw [h.1, pow_one] at hr
      exact ⟨by omega, h.2.2, hr⟩
    · right
      rw [h.1, show (2 : ℕ) ^ 2 = 4 from rfl] at hr
      exact ⟨by omega, h.2.2, hr⟩
  have hD6 : ∀ j, j ≤ L → 2 ^ t j * v j ≤ m ∧ m < 2 ^ (t j + 1) * v j := by
    intro j hj
    obtain ⟨hs1, hs2⟩ := h3 j hj
    have e0 := hv' j hj
    have hCj : 2 ^ (t j + 1) * C j < m :=
      calc 2 ^ (t j + 1) * C j ≤ 16 * C L :=
            Nat.mul_le_mul (hpow16 j hj) (hCmono (L - j) j (by omega))
        _ < m := hmbig
    constructor
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 ^ j by positivity)
      calc 3 ^ j * (2 ^ t j * v j) = 2 ^ t j * (3 ^ j * v j) := by ring
        _ ≤ 2 ^ t j * (C j + 3 ^ j * v j) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        _ = 2 ^ t j * 2 ^ a j * m := by rw [← e0]; ring
        _ ≤ 3 ^ j * m := Nat.mul_le_mul_right _ hs1
    · apply Nat.lt_of_mul_lt_mul_left (a := 3 ^ j)
      have h5 : (3 ^ j + 1) * m ≤ 2 ^ (t j + 1) * 2 ^ a j * m := Nat.mul_le_mul_right _ hs2
      have h6 : 2 ^ (t j + 1) * 2 ^ a j * m
          = 2 ^ (t j + 1) * C j + 3 ^ j * (2 ^ (t j + 1) * v j) := by
        calc 2 ^ (t j + 1) * 2 ^ a j * m = 2 ^ (t j + 1) * (2 ^ a j * m) := by ring
          _ = 2 ^ (t j + 1) * C j + 3 ^ j * (2 ^ (t j + 1) * v j) := by rw [e0]; ring
      rw [add_mul, one_mul] at h5
      omega
  have hD7 : ∀ j, j ≤ L → 1 < v j := by
    intro j hj
    have h := (hD6 j hj).2
    have h16 := hpow16 j hj
    by_contra hcon
    have hle : 2 ^ (t j + 1) * v j ≤ 16 * 1 := Nat.mul_le_mul h16 (by omega)
    omega
  have hvm : ∀ j, j ≤ L → v j ≤ m := by
    intro j hj
    calc v j ≤ 2 ^ t j * v j := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ m := (hD6 j hj).1
  have hm1 : 1 < m := by omega
  have hreach : ∀ j, j ≤ L → ∀ e, e ≤ t j → Reach m (2 ^ e * v j) := by
    intro j
    induction j with
    | zero =>
      intro _ e he
      have he0 : e = 0 := by omega
      rw [he0, hv0, pow_zero, one_mul]
      exact reach_self hm1
    | succ j ih =>
      intro hj
      have hbase : Reach m (v (j + 1)) := by
        apply reach_pre (hD7 (j + 1) hj) (hvm (j + 1) hj)
        rw [step_odd (hodd (j + 1) (by omega) hj), ← hrel j (by omega)]
        exact ih (by omega) (i j) (hile j (by omega))
      intro e
      induction e with
      | zero =>
        intro _
        rw [pow_zero, one_mul]
        exact hbase
      | succ e ihe =>
        intro he
        have hstep : step (2 ^ (e + 1) * v (j + 1)) = 2 ^ e * v (j + 1) := by
          rw [pow_succ, mul_comm (2 ^ e) 2, mul_assoc, step_two_mul]
        apply reach_of_step hstep
        · have h1v := hD7 (j + 1) hj
          calc 1 < v (j + 1) := h1v
            _ ≤ 2 ^ (e + 1) * v (j + 1) := Nat.le_mul_of_pos_left _ (by positivity)
        · calc 2 ^ (e + 1) * v (j + 1) ≤ 2 ^ t (j + 1) * v (j + 1) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) he)
            _ ≤ m := (hD6 (j + 1) hj).1
        · exact ihe (by omega)
  have hnext : ∀ j, 1 ≤ j → j < L →
      v (j + 1) = (if v j % 3 = 2 then (2 * v j - 1) / 3 else (4 * v j - 1) / 3) := by
    intro j hj1 hjL
    rcases hD5 j hj1 hjL with ⟨hres, -, hr⟩ | ⟨hres, -, hr⟩
    · rw [if_pos hres]
      omega
    · rw [if_neg (by omega)]
      omega
  have hne3 : ∀ j, 1 ≤ j → j < L → v j % 3 ≠ 0 := by
    intro j hj1 hjL
    rcases hD5 j hj1 hjL with h | h <;> omega
  have hdistinct : ∀ j j', 1 ≤ j → j < j' → j' ≤ L → v j ≠ v j' := by
    intro j j' hj1 hjj hj'L heq
    have hshift : ∀ d, j' + d ≤ L → v (j + d) = v (j' + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        exact heq
      | succ d ih =>
        intro hd
        have h := ih (by omega)
        have e1 := hnext (j + d) (by omega) (by omega)
        have e2 := hnext (j' + d) (by omega) (by omega)
        rw [show j + (d + 1) = j + d + 1 by ring, show j' + (d + 1) = j' + d + 1 by ring, e1, e2, h]
    have h := hshift (L - j') (by omega)
    rw [show j' + (L - j') = L by omega] at h
    have hne := hne3 (j + (L - j')) (by omega) (by omega)
    rw [h] at hne
    exact hne hvL
  have hdisj : ∀ j j', j < j' → j' ≤ L → ∀ e e', e ≤ t j → 2 ^ e * v j ≠ 2 ^ e' * v j' := by
    intro j j' hjj hj'L e e' he heq
    rcases Nat.eq_zero_or_pos j with hz | hj0
    · subst hz
      have he0 : e = 0 := by omega
      rw [he0, hv0, pow_zero, one_mul] at heq
      have hdvd : v j' ∣ 2 ^ k := by
        rw [← hm, heq]
        exact Dvd.intro_left _ rfl
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
      have ho := hodd j' (by omega) hj'L
      have h1v := hD7 j' hj'L
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [hr0, pow_zero] at hr
        omega
      · obtain ⟨r0, hr0⟩ : ∃ r0, r = r0 + 1 := ⟨r - 1, by omega⟩
        rw [hr0, pow_succ] at hr
        omega
    · have hvv := odd_part (hodd j hj0 (by omega)) (hodd j' (by omega) hj'L) e e' heq
      exact hdistinct j j' hj0 hjj hj'L hvv
  obtain ⟨F, hFdef⟩ : ∃ F : Finset ℕ, F = (Finset.range (L + 1)).biUnion
      (fun j => (Finset.range (t j + 1)).image (fun e => 2 ^ e * v j)) := ⟨_, rfl⟩
  have hF : ∀ x, x ∈ F ↔ ∃ j, j ≤ L ∧ ∃ e, e ≤ t j ∧ x = 2 ^ e * v j := by
    intro x
    rw [hFdef]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, e, he, rfl⟩
      exact ⟨j, by omega, e, by omega, rfl⟩
    · rintro ⟨j, hj, e, he, rfl⟩
      exact ⟨j, by omega, e, by omega, rfl⟩
  have hcl : ∀ y ∈ (↑F : Set ℕ), ∀ x, 1 < x → x ≤ m → step x = y → x ∈ (↑F : Set ℕ) := by
    apply closure_of
    · intro y hy h2y
      rw [Finset.mem_coe, hF] at hy ⊢
      obtain ⟨j, hj, e, he, rfl⟩ := hy
      refine ⟨j, hj, e + 1, ?_, by ring⟩
      by_contra hcon
      have he' : e = t j := by omega
      rw [he'] at h2y
      have h := (hD6 j hj).2
      have e5 : 2 ^ (t j + 1) * v j = 2 * (2 ^ t j * v j) := by ring
      omega
    · intro y hy x hx1 hxo hxy
      rw [Finset.mem_coe, hF] at hy ⊢
      obtain ⟨j, hj, e, he, rfl⟩ := hy
      rcases Nat.eq_zero_or_pos j with hz | hj0
      · subst hz
        have he0 : e = 0 := by omega
        have hr := hrel 0 (by omega)
        rw [hi0, pow_zero, one_mul, zero_add] at hr
        rw [he0, pow_zero, one_mul] at hxy
        refine ⟨1, hL, 0, Nat.zero_le _, ?_⟩
        rw [pow_zero, one_mul]
        omega
      · rcases Nat.lt_or_ge j L with hjL | hjL
        · rcases hD5 j hj0 hjL with ⟨hres, ht2, hr⟩ | ⟨hres, ht2, hr⟩
          · have he3 : e ≤ 2 := by omega
            interval_cases e
            · rw [pow_zero, one_mul] at hxy
              omega
            · rw [pow_one] at hxy
              refine ⟨j + 1, by omega, 0, Nat.zero_le _, ?_⟩
              rw [pow_zero, one_mul]
              omega
            · rw [show (2 : ℕ) ^ 2 = 4 from rfl] at hxy
              omega
          · have he3 : e ≤ 3 := by omega
            have ho := hodd j hj0 hj
            interval_cases e
            · rw [pow_zero, one_mul] at hxy
              omega
            · rw [pow_one] at hxy
              omega
            · rw [show (2 : ℕ) ^ 2 = 4 from rfl] at hxy
              refine ⟨j + 1, by omega, 0, Nat.zero_le _, ?_⟩
              rw [pow_zero, one_mul]
              omega
            · rw [show (2 : ℕ) ^ 3 = 8 from rfl] at hxy
              omega
        · exfalso
          have hjeq : j = L := by omega
          rw [hjeq] at hxy
          have h30 : (2 ^ e * v L) % 3 = 0 := by
            rw [Nat.mul_mod, hvL, mul_zero, Nat.zero_mod]
          omega
  have hcard : F.card = ∑ j ∈ Finset.range (L + 1), (t j + 1) := by
    rw [hFdef, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro e e' hee
      have hvpos : 0 < v j := lt_trans Nat.zero_lt_one (hD7 j (by omega))
      have hpw := Nat.eq_of_mul_eq_mul_right hvpos hee
      exact Nat.pow_right_injective (le_refl 2) hpw
    · intro j hj j' hj' hne
      rw [Finset.mem_coe, Finset.mem_range] at hj hj'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_image, Finset.mem_range] at hx hx'
      obtain ⟨e, he, rfl⟩ := hx
      obtain ⟨e', he', hee⟩ := hx'
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj j j' hlt (by omega) e e' (by omega) hee.symm
      · exact hdisj j' j hgt (by omega) e' e (by omega) hee
  refine ⟨m, ?_⟩
  rw [← hcard]
  refine count_eq ?_ ((hF m).2 ⟨0, Nat.zero_le _, 0, Nat.zero_le _, ?_⟩) ?_ hcl
  · rw [hm]
    exact fb_pow (by omega)
  · rw [hv0, pow_zero, one_mul]
  · intro x hx
    obtain ⟨j, hj, e, he, rfl⟩ := (hF x).1 hx
    exact hreach j hj e he

/-! ### The three families -/

def idx (w : List ℕ) (j a : ℕ) : ℕ :=
  if j < w.length then w.getD j 0 else if 3 ^ (j + 1) < 16 * 2 ^ a then 1 else 2

def aSeq (w : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => aSeq w j + idx w j (aSeq w j)

def cSeq (w : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 ^ idx w j (aSeq w j) * cSeq w j + 3 ^ j

def tSeq (tl : List ℕ) (j : ℕ) : ℕ :=
  if j < tl.length then tl.getD j 0 else 2

theorem chain_inv (w : List ℕ)
    (hstart : 4 * 2 ^ aSeq w w.length ≤ 3 ^ w.length ∧ 3 ^ w.length < 8 * 2 ^ aSeq w w.length) :
    ∀ n, 4 * 2 ^ aSeq w (w.length + n) ≤ 3 ^ (w.length + n) ∧
      3 ^ (w.length + n) < 8 * 2 ^ aSeq w (w.length + n) := by
  intro n
  induction n with
  | zero => exact hstart
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep : aSeq w (w.length + (n + 1))
        = aSeq w (w.length + n) + idx w (w.length + n) (aSeq w (w.length + n)) := rfl
    have hidx : idx w (w.length + n) (aSeq w (w.length + n))
        = if 3 ^ (w.length + n + 1) < 16 * 2 ^ aSeq w (w.length + n) then 1 else 2 := by
      unfold idx
      rw [if_neg (by omega)]
    rw [hstep, hidx, show w.length + (n + 1) = w.length + n + 1 by ring]
    have e3 : 3 ^ (w.length + n + 1) = 3 ^ (w.length + n) * 3 := pow_succ _ _
    have e2 : 2 ^ (aSeq w (w.length + n) + 1) = 2 ^ aSeq w (w.length + n) * 2 := pow_succ _ _
    have e4 : 2 ^ (aSeq w (w.length + n) + 2) = 2 ^ aSeq w (w.length + n) * 4 := pow_add _ _ _
    by_cases hH : 3 ^ (w.length + n + 1) < 16 * 2 ^ aSeq w (w.length + n)
    · rw [if_pos hH, e2]
      rw [e3] at hH ⊢
      omega
    · rw [if_neg hH, e4]
      rw [e3] at hH ⊢
      omega

theorem tsum (tl : List ℕ) (J : ℕ) :
    ∑ j ∈ Finset.range (tl.length + J + 1), (tSeq tl j + 1)
      = ∑ j ∈ Finset.range tl.length, (tSeq tl j + 1) + 3 * (J + 1) := by
  induction J with
  | zero =>
    have h : tSeq tl tl.length = 2 := by
      unfold tSeq
      rw [if_neg (by omega)]
    show ∑ j ∈ Finset.range (tl.length + 1), (tSeq tl j + 1)
      = ∑ j ∈ Finset.range tl.length, (tSeq tl j + 1) + 3 * (0 + 1)
    rw [Finset.sum_range_succ, h]
  | succ J ih =>
    rw [show tl.length + (J + 1) + 1 = (tl.length + J + 1) + 1 by ring, Finset.sum_range_succ, ih]
    have h : tSeq tl (tl.length + J + 1) = 2 := by
      unfold tSeq
      rw [if_neg (by omega)]
    rw [h]
    ring

theorem family (w tl : List ℕ) (hlen : tl.length = w.length) (hw2 : 2 ≤ w.length)
    (hpre0 : w.getD 0 0 = 0 ∧ tl.getD 0 0 = 0)
    (hpre2 : ∀ j, 1 ≤ j → j < w.length →
      (idx w j (aSeq w j) = 1 ∧ 1 ≤ tSeq tl j ∧ tSeq tl j ≤ 2) ∨
      (idx w j (aSeq w j) = 2 ∧ 2 ≤ tSeq tl j ∧ tSeq tl j ≤ 3))
    (hpre3 : ∀ j, j < w.length →
      2 ^ tSeq tl j * 2 ^ aSeq w j ≤ 3 ^ j ∧ 3 ^ j < 2 ^ (tSeq tl j + 1) * 2 ^ aSeq w j)
    (hstart : 4 * 2 ^ aSeq w w.length ≤ 3 ^ w.length ∧ 3 ^ w.length < 8 * 2 ^ aSeq w w.length)
    (J : ℕ) :
    ∃ m : ℕ, {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m}.ncard
      = ∑ j ∈ Finset.range tl.length, (tSeq tl j + 1) + 3 * (J + 1) := by
  have htail : ∀ j, w.length ≤ j → tSeq tl j = 2 := by
    intro j hj
    unfold tSeq
    rw [if_neg (by omega)]
  have hinv := chain_inv w hstart
  obtain ⟨m, hm⟩ := path_count (aSeq w) (cSeq w) (fun j => idx w j (aSeq w j)) (tSeq tl)
    (w.length + J) (by omega)
    ⟨rfl, rfl, by
      show idx w 0 (aSeq w 0) = 0
      unfold idx
      rw [if_pos (by omega)]
      exact hpre0.1, by
      unfold tSeq
      rw [if_pos (by omega)]
      exact hpre0.2⟩
    (fun j _ => ⟨rfl, rfl⟩)
    (by
      intro j hj1 hjL
      rcases Nat.lt_or_ge j w.length with hlt | hge
      · exact hpre2 j hj1 hlt
      · have ht := htail j hge
        show (idx w j (aSeq w j) = 1 ∧ _) ∨ (idx w j (aSeq w j) = 2 ∧ _)
        rw [ht]
        unfold idx
        rw [if_neg (by omega)]
        by_cases hH : 3 ^ (j + 1) < 16 * 2 ^ aSeq w j
        · left
          rw [if_pos hH]
          omega
        · right
          rw [if_neg hH]
          omega)
    (by
      intro j hjL
      rcases Nat.lt_or_ge j w.length with hlt | hge
      · exact hpre3 j hlt
      · obtain ⟨n, hn⟩ : ∃ n, j = w.length + n := ⟨j - w.length, by omega⟩
        have h := hinv n
        rw [← hn] at h
        rw [htail j hge]
        have e4 : (2 : ℕ) ^ 2 = 4 := rfl
        have e8 : (2 : ℕ) ^ (2 + 1) = 8 := rfl
        rw [e4, e8]
        exact h)
    (by
      rw [htail (w.length + J) (by omega)]
      omega)
  refine ⟨m, ?_⟩
  rw [hm, ← hlen]
  exact tsum tl J

theorem fam1 (J : ℕ) :
    ∃ m : ℕ, {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m}.ncard = 3 * J + 6 := by
  obtain ⟨m, hm⟩ := family [0, 1] [0, 1] rfl (by decide) (by decide)
    (by intro j h1 h2; have h2' : j < 2 := h2; interval_cases j; decide)
    (by intro j h2; have h2' : j < 2 := h2; interval_cases j <;> decide)
    (by decide) J
  refine ⟨m, ?_⟩
  rw [hm]
  have hs : ∑ j ∈ Finset.range ([0, 1] : List ℕ).length, (tSeq [0, 1] j + 1) = 3 := by decide
  rw [hs]
  ring

theorem fam2 (J : ℕ) :
    ∃ m : ℕ, {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m}.ncard = 3 * J + 11 := by
  obtain ⟨m, hm⟩ := family [0, 1, 2, 1] [0, 1, 2, 1] rfl (by decide) (by decide)
    (by intro j h1 h2; have h2' : j < 4 := h2; interval_cases j <;> decide)
    (by intro j h2; have h2' : j < 4 := h2; interval_cases j <;> decide)
    (by decide) J
  refine ⟨m, ?_⟩
  rw [hm]
  have hs : ∑ j ∈ Finset.range ([0, 1, 2, 1] : List ℕ).length, (tSeq [0, 1, 2, 1] j + 1) = 8 := by
    decide
  rw [hs]
  ring

theorem fam3 (J : ℕ) :
    ∃ m : ℕ, {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m}.ncard = 3 * J + 16 := by
  obtain ⟨m, hm⟩ := family [0, 1, 1, 1, 2] [0, 1, 2, 2, 3] rfl (by decide) (by decide)
    (by intro j h1 h2; have h2' : j < 5 := h2; interval_cases j <;> decide)
    (by intro j h2; have h2' : j < 5 := h2; interval_cases j <;> decide)
    (by decide) J
  refine ⟨m, ?_⟩
  rw [hm]
  have hs : ∑ j ∈ Finset.range ([0, 1, 2, 2, 3] : List ℕ).length,
      (tSeq [0, 1, 2, 2, 3] j + 1) = 13 := by
    decide
  rw [hs]
  ring

/-! ### The case `n = 13`, with `m = 160` -/

theorem case13 : {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x 160}.ncard = 13 := by
  have hfb : FB 160 := by
    rintro y ⟨k, hk, hk1⟩
    have hk10 : k ≤ 10 := by
      by_contra h
      exact hk1 10 (by omega) (by decide)
    rw [← hk]
    interval_cases k <;> decide
  have r160 : Reach 160 160 := reach_self (by norm_num)
  have r53 : Reach 160 53 := reach_of_step (by decide) (by norm_num) (by norm_num) r160
  have r106 : Reach 160 106 := reach_of_step (by decide) (by norm_num) (by norm_num) r53
  have r35 : Reach 160 35 := reach_of_step (by decide) (by norm_num) (by norm_num) r106
  have r70 : Reach 160 70 := reach_of_step (by decide) (by norm_num) (by norm_num) r35
  have r140 : Reach 160 140 := reach_of_step (by decide) (by norm_num) (by norm_num) r70
  have r23 : Reach 160 23 := reach_of_step (by decide) (by norm_num) (by norm_num) r70
  have r46 : Reach 160 46 := reach_of_step (by decide) (by norm_num) (by norm_num) r23
  have r92 : Reach 160 92 := reach_of_step (by decide) (by norm_num) (by norm_num) r46
  have r15 : Reach 160 15 := reach_of_step (by decide) (by norm_num) (by norm_num) r46
  have r30 : Reach 160 30 := reach_of_step (by decide) (by norm_num) (by norm_num) r15
  have r60 : Reach 160 60 := reach_of_step (by decide) (by norm_num) (by norm_num) r30
  have r120 : Reach 160 120 := reach_of_step (by decide) (by norm_num) (by norm_num) r60
  have h := count_eq (m := 160)
    (F := {160, 53, 106, 35, 70, 140, 23, 46, 92, 15, 30, 60, 120}) hfb (by decide) ?_ ?_
  · rw [h]
    decide
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r160
    · exact r53
    · exact r106
    · exact r35
    · exact r70
    · exact r140
    · exact r23
    · exact r46
    · exact r92
    · exact r15
    · exact r30
    · exact r60
    · exact r120
  · apply closure_of
    · intro y hy hle
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        omega
    · intro y hy x hx1 hxo hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        omega

end OMA.A233293

theorem OMA.solution : type_of% @OMA.S_oeis_a233293.main := by
  intro n hn
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · obtain ⟨m, hm⟩ := OMA.A233293.fam1 (n / 3 - 2)
    exact ⟨m, by rw [hm]; omega⟩
  · by_cases h13 : n = 13
    · exact ⟨160, by rw [h13]; exact OMA.A233293.case13⟩
    · obtain ⟨m, hm⟩ := OMA.A233293.fam3 (n / 3 - 5)
      exact ⟨m, by rw [hm]; omega⟩
  · obtain ⟨m, hm⟩ := OMA.A233293.fam2 (n / 3 - 3)
    exact ⟨m, by rw [hm]; omega⟩
