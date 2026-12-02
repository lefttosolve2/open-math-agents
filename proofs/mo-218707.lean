import OMAStatements.S_mo_218707

namespace OMA.S_mo_218707

open Filter Topology

open Finset

theorem q1 {n k : ℕ} (hk : k ∈ properQuotients n) :
    2 ≤ n / (k + 2) ∧ n / (k + 2) < n ∧ n / (k + 2) * (k + 2) = n := by
  have hr := mem_filter.mp hk
  exact ⟨hr.2.2, Nat.div_lt_self (by have := mem_range.mp hr.1; omega) (by omega),
    Nat.div_mul_cancel hr.2.1⟩

noncomputable def q8 (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    (p n - 1 - ∑ k ∈ (properQuotients n).attach,
      (↑(n / (k.val + 2)) : ℝ) * q8 p (n / (k.val + 2)) ^ (k.val + 2)) / n
  else if n = 1 then 1 else 0
termination_by n
decreasing_by exact (q1 k.property).2.1

theorem q12 (p : ℕ → ℝ) : ∃! u, WittCoordinates p u := by
  have h : WittCoordinates p (q8 p) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [q8.eq_def]; norm_num
    · rw [q8.eq_def]; norm_num
    · intro n hn
      rw [q8.eq_def p n, dif_pos hn]
      rw [sum_attach (properQuotients n)
        (fun k : ℕ => (↑(n / (k + 2)) : ℝ) * q8 p (n / (k + 2)) ^ (k + 2))]
      field_simp
  refine ⟨q8 p, h, ?_⟩
  intro v hv
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
      rw [hv.2.2 n hn, h.2.2 n hn]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [ih _ (q1 hk).2.1]
    · interval_cases n
      · exact hv.1.trans h.1.symm
      · exact hv.2.1.trans h.2.1.symm

theorem q14 {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (s : Finset ℕ) :
    ∑ k ∈ s, r ^ k ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr']
  exact (summable_geometric_of_lt_one hr hr').sum_le_tsum s (fun k _ => pow_nonneg hr k)

theorem q5 {p u : ℕ → ℝ} (hu : WittCoordinates p u) {n : ℕ}
    (hn : 2 ≤ n) :
    u n = (p n - 1) / n -
      ∑ k ∈ properQuotients n, u (n / (k + 2)) ^ (k + 2) / ((k : ℝ) + 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc
    u n = (p n - 1 - ∑ k ∈ properQuotients n, (↑(n / (k + 2)) : ℝ) *
        u (n / (k + 2)) ^ (k + 2)) / n := by
          rw [eq_div_iff hn0, mul_comm, hu.2.2 n hn]
    _ = _ := by
      rw [sub_div, sum_div]
      congr 1
      apply sum_congr rfl
      intro k hk
      have hmul := congrArg (fun m : ℕ => (m : ℝ)) (q1 hk).2.2
      push_cast at hmul
      rw [← hmul]
      have hd : (↑(n / (k + 2)) : ℝ) ≠ 0 := by
        have := (q1 hk).1
        positivity
      have hk' : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp

theorem q3 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    |u n| ≤ if n = 2 then 1 / 2 else 3 / 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp' := hp n hn
    have hmain : |p n - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos_of_le hp'.2)]
      linarith [hp'.1]
    by_cases hlarge : 6 ≤ n
    · have hpositive : 0 < (n : ℝ) := by positivity
      have hfirst : |(p n - 1) / (n : ℝ)| ≤ 1 / 6 := by
        rw [abs_div, abs_of_pos hpositive]
        apply (div_le_iff₀ hpositive).2
        have hn' : 6 ≤ (n : ℝ) := by exact_mod_cast hlarge
        linarith
      let a : ℕ → ℝ := fun k => if k = 0 then 1 / 8 else (1 / 12) * (1 / 2) ^ k
      have hbound (k : ℕ) (hk : k ∈ properQuotients n) :
          |u (n / (k + 2)) ^ (k + 2) / ((k : ℝ) + 2)| ≤ a k := by
        have hb := q1 hk
        have huv := ih _ hb.2.1 hb.1
        have huv' : |u (n / (k + 2))| ≤ 1 / 2 := by
          split_ifs at huv <;> linarith
        rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < (k : ℝ) + 2)]
        refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) huv' _) (by positivity)).trans ?_
        by_cases hk0 : k = 0
        · subst k
          norm_num [a]
        · dsimp [a]
          rw [if_neg hk0, pow_add]
          have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 2)).2
          have hcoef : (1 / 2 : ℝ) ^ 2 ≤ 1 / 12 * ((k : ℝ) + 2) := by linarith
          calc
            (1 / 2 : ℝ) ^ k * (1 / 2) ^ 2 ≤
                (1 / 2 : ℝ) ^ k * (1 / 12 * ((k : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hcoef (by positivity)
            _ = _ := by ring
      have ha_sum : ∑ k ∈ properQuotients n, a k ≤ 5 / 24 := by
        have hle : ∑ k ∈ properQuotients n, a k ≤
            ∑ k ∈ insert 0 (properQuotients n), a k :=
          sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (by intro k _ _; dsimp [a]; positivity)
        have hgeom := q14 (r := 1 / 2) (by norm_num) (by norm_num)
          (insert 0 (properQuotients n))
        have hzero : (0 : ℕ) ∈ insert 0 (properQuotients n) := mem_insert_self _ _
        rw [← insert_erase hzero, sum_insert (notMem_erase _ _), pow_zero] at hgeom
        refine hle.trans ?_
        rw [← insert_erase hzero, sum_insert (notMem_erase _ _)]
        have hterm : ∑ k ∈ (insert 0 (properQuotients n)).erase 0, a k =
            (1 / 12 : ℝ) * ∑ k ∈ (insert 0 (properQuotients n)).erase 0, (1 / 2 : ℝ) ^ k := by
          rw [mul_sum]
          exact sum_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk))
        rw [hterm]
        norm_num [a] at *
        linarith
      rw [if_neg (by omega), q5 hu hn]
      refine (abs_sub _ _).trans ?_
      have htail := (abs_sum_le_sum_abs
          (fun k => u (n / (k + 2)) ^ (k + 2) / ((k : ℝ) + 2)) (properQuotients n)).trans
          (sum_le_sum hbound)
      linarith [ha_sum]
    · interval_cases n
      · have h := q5 hu (n := 2) (by decide)
        have hq : properQuotients 2 = ∅ := by decide
        simp [hq] at h
        rw [if_pos rfl, h, abs_div]
        norm_num
        linarith
      · have h := q5 hu (n := 3) (by decide)
        have hq : properQuotients 3 = ∅ := by decide
        simp [hq] at h
        rw [if_neg (by decide), h, abs_div]
        norm_num
        linarith
      · have h := q5 hu (n := 4) (by decide)
        have hq : properQuotients 4 = {0} := by decide
        simp [hq] at h
        have h₂ := ih 2 (by decide) (by decide)
        simp at h₂
        rw [if_neg (by decide), h]
        norm_num
        have hu2 : u 2 ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (u 2)]
        have hp4 : p 4 ∈ Set.Icc (0 : ℝ) 1 := hp'
        rw [abs_of_nonpos (by linarith [hp4.2, sq_nonneg (u 2)])]
        linarith [hp4.1]
      · have h := q5 hu (n := 5) (by decide)
        have hq : properQuotients 5 = ∅ := by decide
        simp [hq] at h
        rw [if_neg (by decide), h, abs_div]
        norm_num
        linarith
theorem q19 {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ properQuotients n) (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ k ∈ s, n / (k + 2) = 2 → f k ≤ C) :
    ∑ k ∈ s.filter (fun k => n / (k + 2) = 2), f k ≤ C := by
  have hcard : (s.filter (fun k => n / (k + 2) = 2)).card ≤ 1 := by
    rw [card_le_one]
    intro k hk l hl
    obtain ⟨hk, hdk⟩ := mem_filter.mp hk
    obtain ⟨hl, hdl⟩ := mem_filter.mp hl
    have hkn := (q1 (hs hk)).2.2
    have hln := (q1 (hs hl)).2.2
    rw [hdk] at hkn
    rw [hdl] at hln
    omega
  calc
    _ ≤ ∑ _k ∈ s.filter (fun k => n / (k + 2) = 2), C := by
      apply sum_le_sum
      intro k hk
      exact hf k (mem_filter.mp hk).1 (mem_filter.mp hk).2
    _ = ((s.filter (fun k => n / (k + 2) = 2)).card : ℝ) * C := by simp
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
    _ = C := one_mul C

theorem q6 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * |u n| ≤ 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let f : ℕ → ℝ := fun k => (↑(n / (k + 2)) : ℝ) * |u (n / (k + 2))| ^ (k + 2)
    have hsum : ∑ k ∈ properQuotients n, f k ≤ 1 / 2 + 12 / 5 := by
      rw [← sum_filter_add_sum_filter_not (properQuotients n)
        (fun k => n / (k + 2) = 2) f]
      apply add_le_add
      · refine q19 (subset_refl _) f (by norm_num) ?_
        intro k hk hd
        have h₂ : |u 2| ≤ 1 / 2 := by simpa using q3 hu hp (n := 2) (by decide)
        dsimp [f]
        rw [hd]
        push_cast
        calc
          2 * |u 2| ^ (k + 2) ≤ 2 * (1 / 2 : ℝ) ^ (k + 2) := by
            gcongr
          _ ≤ 2 * (1 / 2 : ℝ) ^ 2 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
          _ = 1 / 2 := by norm_num
      · calc
          _ ≤ ∑ k ∈ (properQuotients n).filter (fun k => ¬ n / (k + 2) = 2),
              4 * (3 / 8 : ℝ) ^ (k + 1) := by
            apply sum_le_sum
            intro k hk
            obtain ⟨hk, hd⟩ := mem_filter.mp hk
            have hb := q1 hk
            have huw := ih _ hb.2.1 hb.1
            have hua := q3 hu hp hb.1
            rw [if_neg hd] at hua
            dsimp [f]
            rw [pow_succ', ← mul_assoc]
            exact mul_le_mul huw (pow_le_pow_left₀ (abs_nonneg _) hua _) (by positivity) (by norm_num)
          _ = (4 * (3 / 8 : ℝ)) * ∑ k ∈ (properQuotients n).filter
              (fun k => ¬ n / (k + 2) = 2), (3 / 8 : ℝ) ^ k := by
            rw [mul_sum]
            apply sum_congr rfl
            intro k _
            rw [pow_succ]
            ring
          _ ≤ (4 * (3 / 8 : ℝ)) * (1 - 3 / 8)⁻¹ :=
            mul_le_mul_of_nonneg_left (q14 (by norm_num) (by norm_num) _) (by norm_num)
          _ = 12 / 5 := by norm_num
    have hmain : |p n - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos_of_le (hp n hn).2)]
      linarith [(hp n hn).1]
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, hu.2.2 n hn]
    refine (abs_sub _ _).trans ?_
    have habs : |∑ k ∈ properQuotients n, (↑(n / (k + 2)) : ℝ) *
        u (n / (k + 2)) ^ (k + 2)| ≤ ∑ k ∈ properQuotients n, f k := by
      simpa only [f, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)] using
        abs_sum_le_sum_abs (fun k => (↑(n / (k + 2)) : ℝ) * u (n / (k + 2)) ^ (k + 2))
          (properQuotients n)
    linarith

theorem q25 (s : Finset ℕ) :
    ∑ k ∈ s, ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k ≤ 6 := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have ha := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hb := (hasSum_geometric_of_norm_lt_one hr).mul_left (2 : ℝ)
  have hs : HasSum (fun k : ℕ => ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) 6 := by
    rw [show (6 : ℝ) = (1 / 2) / (1 - 1 / 2) ^ 2 + 2 * (1 - 1 / 2)⁻¹ by norm_num]
    exact (ha.add hb).congr (fun k => by ring)
  calc
    _ ≤ ∑' k : ℕ, ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k :=
      hs.summable.sum_le_tsum s (fun k _ => by positivity)
    _ = 6 := hs.tsum_eq

theorem q39 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    |u n + (1 - p n) / n| ≤ 96 / (n : ℝ) ^ 2 := by
  rw [q5 hu hn]
  have heq : (p n - 1) / (n : ℝ) + (1 - p n) / n = 0 := by ring
  rw [sub_add_eq_add_sub, heq, zero_sub, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hn0 : 0 < (n : ℝ) := by positivity
  calc
    _ ≤ ∑ k ∈ properQuotients n, (16 / (n : ℝ) ^ 2) * (((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) := by
      apply sum_le_sum
      intro k hk
      have hb := q1 hk
      let d : ℕ := n / (k + 2)
      have hd : 0 < (d : ℝ) := by
        exact_mod_cast (show 0 < d from lt_of_lt_of_le (by decide : 0 < 2) hb.1)
      have hq : 0 < (k : ℝ) + 2 := by positivity
      have hn' : (d : ℝ) * ((k : ℝ) + 2) = n := by exact_mod_cast hb.2.2
      have h1 := q6 hu hp hb.1
      have h2 := q3 hu hp hb.1
      have h2' : |u d| ≤ 1 / 2 := by
        change |u d| ≤ _ at h2
        split_ifs at h2 <;> linarith
      change |u d ^ (k + 2) / ((k : ℝ) + 2)| ≤ _
      rw [abs_div, abs_of_pos hq, abs_pow]
      rw [← hn']
      calc
        |u d| ^ (k + 2) / ((k : ℝ) + 2) =
            ((d : ℝ) * |u d|) ^ 2 * |u d| ^ k / ((d : ℝ) ^ 2 * ((k : ℝ) + 2)) := by
          rw [pow_add]
          field_simp
        _ ≤ 4 ^ 2 * (1 / 2 : ℝ) ^ k / ((d : ℝ) ^ 2 * ((k : ℝ) + 2)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
            (pow_le_pow_left₀ (abs_nonneg _) h2' _) (by positivity) (by norm_num)
        _ = _ := by
          field_simp
          <;> ring
    _ = (16 / (n : ℝ) ^ 2) * ∑ k ∈ properQuotients n, ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k := by
      rw [mul_sum]
    _ ≤ (16 / (n : ℝ) ^ 2) * 6 :=
      mul_le_mul_of_nonneg_left (q25 _) (by positivity)
    _ = _ := by ring

theorem q29 (s : Finset ℕ) (hs : ∀ k ∈ s, k % 2 = 1) :
    ∑ k ∈ s, 4 * (3 / 8 : ℝ) ^ (k + 1) ≤ 36 / 55 := by
  have hi : Set.InjOn (fun k : ℕ => k / 2) s := by
    intro x hx y hy he
    have hox := hs x hx
    have hoy := hs y hy
    dsimp at he
    omega
  let t := s.image (fun k : ℕ => k / 2)
  calc
    _ = ∑ j ∈ t, 4 * (3 / 8 : ℝ) ^ (2 * j + 2) := by
      dsimp [t]
      rw [sum_image hi]
      apply sum_congr rfl
      intro k hk
      have ho := hs k hk
      rw [show 2 * (k / 2) + 2 = k + 1 by omega]
    _ = (4 * (3 / 8 : ℝ) ^ 2) * ∑ j ∈ t, ((3 / 8 : ℝ) ^ 2) ^ j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [pow_add, pow_mul]
      ring
    _ ≤ (4 * (3 / 8 : ℝ) ^ 2) * (1 - (3 / 8 : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (q14 (by norm_num) (by norm_num) _) (by norm_num)
    _ = _ := by norm_num

theorem q30 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {n : ℕ} (hn : 2 ≤ n) : u n < 0 := by
  have hp₁ (n : ℕ) (hn : 2 ≤ n) : p n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hp n hn).1, (hp n hn).2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have h₂ : |u 2| ≤ 1 / 2 := by simpa using q3 hu hp₁ (n := 2) (by decide)
  have hy : - u 2 ^ 3 ≤ 1 / 8 := by
    calc
      _ ≤ |u 2 ^ 3| := neg_le_abs _
      _ = |u 2| ^ 3 := abs_pow _ _
      _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h₂ 3
      _ = _ := by norm_num
  suffices hh : (n : ℝ) * u n < 0 from
    neg_of_mul_neg_right hh (Nat.cast_nonneg n)
  rw [hu.2.2 n hn]
  by_cases hlarge : 7 ≤ n
  · have hsmall : p n ≤ (2 / 3 : ℝ) ^ 6 :=
      (hp n hn).2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    let f : ℕ → ℝ := fun k => -((↑(n / (k + 2)) : ℝ) * u (n / (k + 2)) ^ (k + 2))
    let s := (properQuotients n).filter (fun k => k % 2 = 1)
    have hs : s ⊆ properQuotients n := filter_subset _ _
    have hsodd (k) (hk : k ∈ s) : k % 2 = 1 := (mem_filter.mp hk).2
    have hsplit : ∑ k ∈ properQuotients n, f k ≤ ∑ k ∈ s, f k := by
      rw [← sum_filter_add_sum_filter_not (properQuotients n) (fun k => k % 2 = 1) f]
      suffices ∑ k ∈ (properQuotients n).filter (fun k => ¬ k % 2 = 1), f k ≤ 0 by
        linarith
      apply sum_nonpos
      intro k hk
      have he : Even (k + 2) := ⟨k / 2 + 1, by have := (mem_filter.mp hk).2; omega⟩
      dsimp [f]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (he.pow_nonneg _))
    have hodd : ∑ k ∈ s, f k ≤ 1 / 4 + 36 / 55 := by
      rw [← sum_filter_add_sum_filter_not s (fun k => n / (k + 2) = 2) f]
      apply add_le_add
      · refine q19 hs f (by norm_num) ?_
        intro k hk hd
        dsimp [f]
        rw [hd]
        push_cast
        have hk1 : k ≠ 0 := by have := hsodd k hk; omega
        calc
          -(2 * u 2 ^ (k + 2)) ≤ |2 * u 2 ^ (k + 2)| := neg_le_abs _
          _ = 2 * |u 2| ^ (k + 2) := by rw [abs_mul, abs_pow]; norm_num
          _ ≤ 2 * (1 / 2 : ℝ) ^ (k + 2) := by gcongr
          _ ≤ 2 * (1 / 2 : ℝ) ^ 3 := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
          _ = 1 / 4 := by norm_num
      · refine (sum_le_sum (g := fun k => 4 * (3 / 8 : ℝ) ^ (k + 1)) ?_).trans
          (q29 _ fun k hk => hsodd k (mem_filter.mp hk).1)
        intro k hk
        obtain ⟨hk, hdk⟩ := mem_filter.mp hk
        have hquot := q1 (hs hk)
        have h₁ := q6 hu hp₁ hquot.1
        have h₂' := q3 hu hp₁ hquot.1
        rw [if_neg hdk] at h₂'
        dsimp [f]
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, pow_succ', ← mul_assoc]
        exact mul_le_mul h₁ (pow_le_pow_left₀ (abs_nonneg _) h₂' _) (by positivity) (by norm_num)
    have hsum : - (∑ k ∈ properQuotients n, (↑(n / (k + 2)) : ℝ) *
        u (n / (k + 2)) ^ (k + 2)) ≤ 1 / 4 + 36 / 55 := by
      rw [← sum_neg_distrib]
      exact hsplit.trans hodd
    norm_num at hsmall
    linarith
  · have hpn := (hp n hn).2
    interval_cases n
    · have hq : properQuotients 2 = ∅ := by decide
      simp [hq]
      norm_num at hpn
      linarith
    · have hq : properQuotients 3 = ∅ := by decide
      simp [hq]
      norm_num at hpn
      linarith
    · have hq : properQuotients 4 = {0} := by decide
      simp [hq]
      norm_num at hpn
      linarith [sq_nonneg (u 2)]
    · have hq : properQuotients 5 = ∅ := by decide
      simp [hq]
      norm_num at hpn
      linarith
    · have hq : properQuotients 6 = {0, 1} := by decide
      norm_num [hq]
      norm_num at hpn
      linarith [sq_nonneg (u 3)]
theorem q47 {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ 1) : z.re < 1 := by
  have hr := (Complex.re_le_norm z).trans hz
  by_contra! h
  have hRe : z.re = 1 := le_antisymm hr h
  have hn : ‖z‖ = 1 := le_antisymm hz (by simpa [hRe] using Complex.re_le_norm z)
  have hi := Complex.sq_norm z
  rw [hn, Complex.normSq_apply, hRe] at hi
  have hIm : z.im = 0 := by nlinarith
  apply hz₁
  exact Complex.ext (by simpa using hRe) (by simpa using hIm)

theorem q37 {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ 1) :
    Tendsto (fun N => ∑ n ∈ range N, z ^ n / (n : ℂ)) atTop
      (𝓝 (-Complex.log (1 - z))) := by
  have hz0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz₁.symm
  have hpow (N : ℕ) : ‖∑ n ∈ range N, z ^ (n + 1)‖ ≤ 2 / ‖1 - z‖ := by
    have hg : (∑ n ∈ range N, z ^ (n + 1)) * (1 - z) = z * (1 - z ^ N) := by
      simp_rw [pow_succ' z, ← mul_sum, mul_assoc, geom_sum_mul_neg]
    apply (le_div_iff₀ (norm_pos_iff.mpr hz0)).2
    rw [← norm_mul, hg, norm_mul]
    have hp : ‖z ^ N‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    calc
      _ ≤ 1 * (‖(1 : ℂ)‖ + ‖z ^ N‖) :=
        mul_le_mul hz (norm_sub_le _ _) (norm_nonneg _) (by norm_num)
      _ ≤ 2 := by
        rw [norm_one, one_mul]
        linarith only [hp]
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ha : Antitone a := by
    unfold a
    intro m n hmn
    apply inv_le_inv₀ (by positivity) (by positivity) |>.mpr
    gcongr
  have ha0 : Tendsto a atTop (𝓝 0) := by
    unfold a
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop
  have hc := ha.cauchySeq_series_mul_of_tendsto_zero_of_bounded ha0 hpow
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  let f : ℕ → ℂ := fun n => z ^ n / (n : ℂ)
  have hf0 : f 0 = 0 := by simp [f]
  have hf : Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 l) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [sum_range_succ', hf0, a, f, Complex.real_smul, div_eq_mul_inv, mul_comm] using hl
  have hab := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hf
  have hab' : Tendsto (fun r : ℝ => ∑' n, f n * ((r : ℂ)) ^ n) (𝓝[<] (1 : ℝ)) (𝓝 l) := by
    exact Filter.tendsto_map'_iff.mp hab
  have hq : Tendsto (fun r : ℝ => 1 - z * (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 - z)) := by
    simpa using (show Continuous (fun r : ℝ => (1 : ℂ) - z * (r : ℂ)) by fun_prop)
      |>.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hslit : 1 - z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
    simpa using sub_pos.mpr (q47 hz hz₁)
  have hlim : Tendsto (fun r : ℝ => -Complex.log (1 - z * (r : ℂ))) (𝓝[<] (1 : ℝ))
      (𝓝 (-Complex.log (1 - z))) :=
    ((continuousAt_clog hslit).tendsto.comp hq).neg
  have hh : (fun r : ℝ => ∑' n, f n * ((r : ℂ)) ^ n) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun r : ℝ => -Complex.log (1 - z * (r : ℂ))) := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
    have hlt : ‖z * (r : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h := abs_lt.mpr hr
      nlinarith [norm_nonneg z, abs_nonneg r, mul_le_mul_of_nonneg_right hz (abs_nonneg r)]
    rw [← (Complex.hasSum_taylorSeries_neg_log hlt).tsum_eq]
    apply tsum_congr
    intro n
    dsimp [f]
    rw [mul_pow]
    ring
  exact (tendsto_nhds_unique (hab'.congr' hh) hlim) ▸ hf
def q27 (v : ℕ × ℕ) : ℕ := (v.1 + 2) * (v.2 + 2)

theorem q31 {n : ℕ} (v : ℕ × ℕ) (hv : q27 v = n) :
    v.2 ∈ properQuotients n := by
  have hdiv : n / (v.2 + 2) = v.1 + 2 := by
    rw [← hv, q27, Nat.mul_div_cancel _ (by omega : 0 < v.2 + 2)]
  have hle : v.2 + 2 ≤ n := by
    rw [← hv, q27]
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨?_, ?_⟩⟩
  · exact ⟨v.1 + 2, by rw [← hv, q27, Nat.mul_comm]⟩
  · omega

def q43 (n : ℕ) :
    {v : ℕ × ℕ // q27 v = n} ≃ {k // k ∈ properQuotients n} where
  toFun v := ⟨v.val.2, q31 v.val v.property⟩
  invFun k := ⟨(n / (k.val + 2) - 2, k.val), by
    unfold q27
    dsimp
    rw [Nat.sub_add_cancel (q1 k.property).1]
    exact (q1 k.property).2.2⟩
  left_inv v := by
    rcases v with ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    apply Prod.ext
    · change n / (b + 2) - 2 = a
      rw [← hab, q27, Nat.mul_div_cancel _ (by omega : 0 < b + 2)]
      omega
    · rfl
  right_inv _ := rfl

noncomputable def q9 (u : ℕ → ℝ) (z : ℂ) (v : ℕ × ℕ) : ℂ :=
  ((u (v.1 + 2) : ℂ) * z ^ (v.1 + 2)) ^ (v.2 + 2) / ((v.2 : ℂ) + 2)

noncomputable def q15 (u : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ properQuotients n, ((u (n / (k + 2)) : ℂ) ^ (k + 2) / ((k : ℂ) + 2)) * z ^ n

theorem q42 (u : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    (∑' v : {v : ℕ × ℕ // q27 v = n}, q9 u z v) = q15 u z n := by
  rw [← (q43 n).symm.tsum_eq (fun v => q9 u z v), tsum_fintype]
  unfold q15
  conv_rhs => rw [← sum_coe_sort]
  apply sum_congr rfl
  intro k _
  have hk := q1 k.property
  change ((u (n / (k.val + 2) - 2 + 2) : ℂ) * z ^ (n / (k.val + 2) - 2 + 2)) ^
    (k.val + 2) / ((k.val : ℂ) + 2) =
    ((u (n / (k.val + 2)) : ℂ) ^ (k.val + 2) / ((k.val : ℂ) + 2)) * z ^ n
  rw [Nat.sub_add_cancel hk.1, mul_pow, ← pow_mul, hk.2.2]
  ring

theorem q40 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    |u n| ≤ 1 / 2 := by
  have h := q3 hu hp hn
  split_ifs at h <;> linarith

theorem q20 (u : ℕ → ℝ) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(u n : ℂ) * z ^ n‖ ≤ |u n| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

theorem q24 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (q9 u z) := by
  have hbase := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have ha : Summable (fun n : ℕ => 16 / ((n : ℝ) + 2) ^ 2) := by
    simpa [Nat.cast_add, div_eq_mul_inv] using
      (((summable_nat_add_iff 2).mpr hbase).mul_left (16 : ℝ))
  have hb : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_two
  refine (ha.mul_of_nonneg hb (fun _ => by positivity) (fun _ => by positivity)).of_norm_bounded ?_
  rintro ⟨i, j⟩
  have hn : 2 ≤ i + 2 := by omega
  have harg := q20 u (i + 2) hz
  have hhalf := harg.trans (q40 hu hp hn)
  have h4 : ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ ≤ 4 / ((i : ℝ) + 2) := by
    refine harg.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    simpa [Nat.cast_add, mul_comm] using q6 hu hp hn
  have hd : 1 ≤ ‖((j : ℂ) + 2)‖ := by
    have hc : ((j : ℂ) + 2) = ((j : ℝ) + 2 : ℝ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  change ‖((u (i + 2) : ℂ) * z ^ (i + 2)) ^ (j + 2) / ((j : ℂ) + 2)‖ ≤
    (16 / ((i : ℝ) + 2) ^ 2) * (1 / 2 : ℝ) ^ j
  rw [norm_div, norm_pow, pow_add]
  calc
    _ ≤ ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ ^ j * ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ ^ 2 :=
      div_le_self (by positivity) hd
    _ ≤ (1 / 2 : ℝ) ^ j * (4 / ((i : ℝ) + 2)) ^ 2 := by
      gcongr
    _ = _ := by
      rw [div_pow (4 : ℝ) ((i : ℝ) + 2) 2, show (4 : ℝ) ^ 2 = 16 by norm_num]
      exact mul_comm _ _

theorem q44 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (q15 u z) (∑' i : ℕ, ∑' j : ℕ, q9 u z (i, j)) := by
  have h := q24 hu hp hz
  rw [← h.tsum_prod]
  exact (h.hasSum.tsum_fiberwise q27).congr_fun (fun n => (q42 u z n).symm)
theorem q32 {f : ℕ → ℂ} {a : ℂ}
    (h : Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 a)) :
    Tendsto (fun N => ∑ n ∈ range N, f (n + 2)) atTop (𝓝 (a - f 0 - f 1)) := by
  have h' := ((tendsto_add_atTop_iff_nat 2).mpr h).sub_const (f 0 + f 1)
  convert h' using 1
  · funext N
    rw [add_comm N 2, sum_range_add]
    norm_num [Finset.sum_range_succ]
    ring
  · congr 1
    ring

noncomputable def q2 (p : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (p n : ℂ) * z ^ n / (n : ℂ)

theorem q21 {p : ℕ → ℝ} (h1 : p 1 = 1)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable (q2 p z) := by
  apply (summable_nat_add_iff 1).mp
  refine (summable_geometric_of_lt_one (show 0 ≤ (2 / 3 : ℝ) by norm_num) (by norm_num)).of_norm_bounded ?_
  intro n
  have hp' : p (n + 1) ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ n) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [h1]
    · simpa using hp (n + 1) (by omega)
  have hnorm : 1 ≤ ‖((n + 1 : ℕ) : ℂ)‖ := by
    norm_cast
    omega
  have hpow : ‖z ^ (n + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  unfold q2
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp'.1]
  calc
    _ ≤ p (n + 1) * ‖z ^ (n + 1)‖ := div_le_self (mul_nonneg hp'.1 (norm_nonneg _)) hnorm
    _ ≤ p (n + 1) := mul_le_of_le_one_right hp'.1 hpow
    _ ≤ _ := hp'.2

theorem q45 (u : ℕ → ℝ) (z : ℂ) (i : ℕ)
    (hv : ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ < 1) :
    Complex.log (1 - (u (i + 2) : ℂ) * z ^ (i + 2)) =
      -((u (i + 2) : ℂ) * z ^ (i + 2)) - ∑' j : ℕ, q9 u z (i, j) := by
  let w := (u (i + 2) : ℂ) * z ^ (i + 2)
  have h := Complex.hasSum_taylorSeries_neg_log (z := w) hv
  have hs := q32 h.tendsto_sum_nat
  have ht : Tendsto (fun N => ∑ j ∈ range N, q9 u z (i, j)) atTop
      (𝓝 (-Complex.log (1 - w) - w)) := by
    simpa [q9, w, Nat.cast_add] using hs
  have hs' : Summable fun j : ℕ => q9 u z (i, j) := by
    simpa [q9, w, Nat.cast_add] using (summable_nat_add_iff 2).mpr h.summable
  have he := tendsto_nhds_unique hs'.hasSum.tendsto_sum_nat ht
  change Complex.log (1 - w) = -w - ∑' j : ℕ, q9 u z (i, j)
  rw [he]
  ring

theorem q33 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (z : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (u n : ℂ) * z ^ n + z ^ n / (n : ℂ) + q15 u z n = q2 p z n := by
  have h : (u n : ℂ) = ((p n : ℂ) - 1) / (n : ℂ) -
        ∑ k ∈ properQuotients n, (u (n / (k + 2)) : ℂ) ^ (k + 2) / ((k : ℂ) + 2) := by
    exact_mod_cast q5 hu hn
  rw [q15, ← sum_mul, q2, h]
  ring

theorem q38 {p u : ℕ → ℝ} (hu : WittCoordinates p u) (h1 : p 1 = 1)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ 1) :
    Tendsto (wittPartial u z) atTop (𝓝 (Complex.exp (-(∑' n, q2 p z n)))) := by
  have hp₁ (n : ℕ) (hn : 2 ≤ n) : p n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hp n hn).1, (hp n hn).2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  let R (i : ℕ) := ∑' j : ℕ, q9 u z (i, j)
  let G := ∑' n : ℕ, q2 p z n
  have hR : Tendsto (fun N => ∑ i ∈ range N, R i) atTop (𝓝 (∑' i, R i)) :=
    (q24 hu hp₁ hz).prod.hasSum.tendsto_sum_nat
  have hT : Tendsto (fun N => ∑ i ∈ range N, q15 u z (i + 2)) atTop (𝓝 (∑' i, R i)) := by
    have h₀ : properQuotients 0 = ∅ := by decide
    have h₁ : properQuotients 1 = ∅ := by decide
    simpa [q15, h₀, h₁] using q32 (q44 hu hp₁ hz).tendsto_sum_nat
  have hG : Tendsto (fun N => ∑ i ∈ range N, q2 p z (i + 2)) atTop (𝓝 (G - z)) := by
    simpa [q2, h1, G] using q32 (q21 h1 hp hz).hasSum.tendsto_sum_nat
  have hH : Tendsto (fun N => ∑ i ∈ range N, z ^ (i + 2) / ((i + 2 : ℕ) : ℂ)) atTop
      (𝓝 (-Complex.log (1 - z) - z)) := by
    simpa using q32 (q37 hz hz₁)
  have harg (i : ℕ) : ‖(u (i + 2) : ℂ) * z ^ (i + 2)‖ < 1 :=
    ((q20 u (i + 2) hz).trans (q40 hu hp₁ (by omega))).trans_lt
      (by norm_num)
  have hL : Tendsto (fun N => ∑ i ∈ range N, Complex.log (wittFactor u z (i + 1))) atTop
      (𝓝 (-Complex.log (1 - z) - G)) := by
    have hmain := ((hH.sub hG).add hT).sub hR
    convert hmain using 1
    · funext N
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      change Complex.log (1 - (u (i + 2) : ℂ) * z ^ (i + 2)) = _
      rw [q45 u z i (harg i)]
      have hbal := q33 hu z (n := i + 2) (by omega)
      dsimp [R]
      linear_combination -hbal
    · congr 1
      ring
  have hz0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz₁.symm
  have hfac (i : ℕ) : wittFactor u z (i + 1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    simpa [← he] using harg i
  have hprod : Tendsto (fun N => ∏ i ∈ range N, wittFactor u z (i + 1)) atTop
      (𝓝 (Complex.exp (-Complex.log (1 - z) - G))) := by
    refine (Complex.continuous_exp.tendsto _ |>.comp hL).congr ?_
    intro N
    change Complex.exp (∑ i ∈ range N, Complex.log (wittFactor u z (i + 1))) = _
    rw [Complex.exp_sum]
    exact prod_congr rfl fun i _ => Complex.exp_log (hfac i)
  apply (tendsto_add_atTop_iff_nat 1).mp
  convert hprod.const_mul (1 - z) using 1
  · funext N
    simp [wittPartial, prod_range_succ', wittFactor, hu.2.1, mul_comm]
  · congr 1
    change Complex.exp (-G) = (1 - z) * Complex.exp (-Complex.log (1 - z) + (-G))
    rw [Complex.exp_add, Complex.exp_neg (Complex.log (1 - z)), Complex.exp_log hz0, ← mul_assoc,
      mul_inv_cancel₀ hz0, one_mul]
theorem q16 {u : ℕ → ℝ} {z : ℂ}
    (h : ∃ i : ℕ, wittFactor u z i = 0) : Tendsto (wittPartial u z) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ := h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with N hN
  exact (prod_eq_zero (mem_range.mpr hN) hi).symm

theorem q28 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {n : ℕ} (hn : 384 ≤ n) : 1 / (2 * (n : ℝ)) ≤ |u n| := by
  have hp₁ (n : ℕ) (hn : 2 ≤ n) : p n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hp n hn).1, (hp n hn).2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hpn := (hp n (by omega)).2.trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 4 ≤ n - 1 by omega))
  have hquarter : p n ≤ 1 / 4 := hpn.trans (by norm_num)
  have hnR : (384 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hErr : 96 / (n : ℝ) ^ 2 ≤ (1 / 4) / n := by
    apply (div_le_div_iff₀ (by positivity) hn0).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hnR) hn0.le]
  have h := (abs_le.mp ((q39 hu hp₁ (show 2 ≤ n by omega)).trans hErr)).2
  have hP : (3 / 4 : ℝ) / n ≤ (1 - p n) / n := by
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hidentity : (3 / 4 : ℝ) / n = (1 / 4) / n + 1 / (2 * (n : ℝ)) := by
    rw [div_mul_eq_div_div]
    ring
  linarith [neg_le_abs (u n)]

theorem q22 {p u : ℕ → ℝ} (hu : WittCoordinates p u)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    {z : ℂ} (hz : 1 < ‖z‖) : ∀ᶠ i in atTop, 2 ≤ ‖wittFactor u z i‖ := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) / ‖z‖ ^ n) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_pow_const_div_const_pow_of_one_lt 1 hz).const_mul 2
  have hva : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) / ‖z‖ ^ n < 1 / 3 :=
    ht.eventually_lt_const (by norm_num)
  have hvb : ∀ᶠ n : ℕ in atTop, 384 ≤ n := eventually_ge_atTop _
  have hh : ∀ᶠ n : ℕ in atTop, 3 ≤ ‖(u n : ℂ) * z ^ n‖ := by
    filter_upwards [hva, hvb] with n hn hnlarge
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hz0 : 0 < ‖z‖ := by linarith
    have hh := (div_lt_iff₀ (pow_pos hz0 _)).1 hn
    have hh' : 3 ≤ 1 / (2 * (n : ℝ)) * ‖z‖ ^ n := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact hh'.trans (mul_le_mul_of_nonneg_right (q28 hu hp hnlarge) (by positivity))
  have ht' : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    exact tendsto_add_atTop_nat 1
  filter_upwards [ht'.eventually hh] with i hi
  let w := (u (i + 1) : ℂ) * z ^ (i + 1)
  have hg : ‖w‖ ≤ ‖1 - w‖ + 1 := by
    have he := norm_sub_le (1 : ℂ) (1 - w)
    simpa [add_comm] using he
  change 3 ≤ ‖w‖ at hi
  change 2 ≤ ‖1 - w‖
  linarith

theorem q34 (f : ℕ → ℂ) (h0 : ∀ i, f i ≠ 0)
    (h : ∀ᶠ i in atTop, 2 ≤ ‖f i‖) :
    Tendsto (fun N => ‖∏ i ∈ range N, f i‖) atTop atTop := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  let c := ‖∏ i ∈ range K, f i‖
  have hc : 0 < c := by
    apply norm_pos_iff.mpr
    exact prod_ne_zero_iff.mpr (fun i _ => h0 i)
  have lower (n : ℕ) : c * (2 : ℝ) ^ n ≤ ‖∏ i ∈ range (K + n), f i‖ := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
      have hnext := hK (K + n) (by omega)
      change c * (2 : ℝ) ^ (n + 1) ≤ ‖∏ i ∈ range (K + n + 1), f i‖
      rw [prod_range_succ, norm_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hnext (by norm_num) (norm_nonneg _)
  apply (tendsto_add_atTop_iff_nat K).mp
  apply tendsto_atTop_mono (f := fun n => c * (2 : ℝ) ^ n)
    (fun n => by simpa [Nat.add_comm n K] using lower n)
  exact Tendsto.const_mul_atTop hc (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem q10 {v : ℕ → ℂ} {a : ℂ}
    (h : Tendsto v atTop (𝓝 a)) (ht : Tendsto (fun n => ‖v n‖) atTop atTop) : False := by
  have he := h.norm.eventually_lt_const (show ‖a‖ < ‖a‖ + 1 by linarith)
  have hg := ht.eventually_ge_atTop (‖a‖ + 1)
  have he' : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [he, hg] with n hn hm using (not_lt_of_ge hm hn)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he'
  exact hN N le_rfl

theorem q18 {u : ℕ → ℝ} (h1 : u 1 = 1)
    (hn : ∀ n : ℕ, 2 ≤ n → u n < 0) {x : ℝ} (hx : 1 < x) (i : ℕ) :
    wittFactor u x i ≠ 0 := by
  rcases i.eq_zero_or_pos with rfl | hi
  · simp [wittFactor, h1, sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hx) : (1 : ℂ) ≠ x)]
  · have hprod : u (i + 1) * x ^ (i + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hn _ (by omega)).le (by positivity)
    have hne : (1 : ℝ) ≠ u (i + 1) * x ^ (i + 1) := by linarith
    exact sub_ne_zero.mpr (by exact_mod_cast hne)

theorem q35 {p u : ℕ → ℝ} {f : ℂ → ℂ} (hu : WittCoordinates p u)
    (h1 : p 1 = 1)
    (hp : ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)))
    (hf : ∀ z, ‖z‖ ≤ 1 → f z = Complex.exp (-(∑' n, q2 p z n)))
    (hzeros : ∀ z, f z = 0 → ∃ x : ℝ, 1 < x ∧ z = x) : OrdinaryConvergence u f := by
  have hneg : ∀ n : ℕ, 2 ≤ n → u n < 0 := fun _ h => q30 hu hp h
  refine ⟨hneg, ?_⟩
  intro z
  have hout (h : 1 < ‖z‖) (h0 : ∀ i, wittFactor u z i ≠ 0) :
      Tendsto (fun N => ‖wittPartial u z N‖) atTop atTop :=
    q34 _ h0 (q22 hu hp h)
  refine ⟨⟨?_, ?_⟩, ⟨?_, q16⟩, hout⟩
  · intro ht
    have hfac0 : ∀ i, wittFactor u z i ≠ 0 := by
      intro i hi
      have hz := tendsto_nhds_unique ht (q16 ⟨i, hi⟩)
      obtain ⟨x, hx, rfl⟩ := hzeros z hz
      exact q18 hu.2.1 hneg hx i hi
    refine ⟨not_lt.mp (fun h => q10 ht (hout h hfac0)), ?_⟩
    intro he
    exact hfac0 0 (by simp [wittFactor, he, hu.2.1])
  · rintro ⟨hz, hz1⟩
    rw [hf z hz]
    exact q38 hu h1 hp hz hz1
  · intro ht
    by_contra! hfac
    by_cases hz : 1 < ‖z‖
    · exact q10 ht (hout hz hfac)
    have hz1 : z ≠ 1 := fun he => hfac 0 (by simp [wittFactor, he, hu.2.1])
    have hh := q38 hu h1 hp (not_lt.mp hz) hz1
    exact Complex.exp_ne_zero _ (tendsto_nhds_unique hh ht)
theorem q13 : 0 < squareScale := by
  unfold squareScale
  positivity

theorem q0 (j : ℕ) : 0 < reciprocalSquare j := by
  unfold reciprocalSquare
  exact inv_pos.mpr (mul_pos q13 (by positivity))

theorem q11 (j : ℕ) : reciprocalSquare j ≤ 2 / 3 := by
  have hscale : (3 / 2 : ℝ) ≤ squareScale := by
    unfold squareScale
    have h := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
      (show 0 ≤ Real.pi + 3 by positivity)
    nlinarith
  have hj : 1 ≤ ((j : ℝ) + 1) ^ 2 := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [sq_nonneg (j : ℝ)]
  rw [reciprocalSquare, ← one_div]
  apply (div_le_iff₀ (mul_pos q13 (by positivity))).mpr
  have hmul := mul_le_mul hscale hj (by norm_num : (0 : ℝ) ≤ 1) q13.le
  nlinarith

theorem q4 : HasSum reciprocalSquare 1 := by
  have hb : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) squareScale := by
    have h := (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      (g := squareScale) 1).2 (by simpa [squareScale] using hasSum_zeta_two)
    simpa [Nat.cast_add] using h
  have hmul : HasSum (fun j : ℕ => squareScale⁻¹ * (1 / ((j : ℝ) + 1) ^ 2)) 1 := by
    simpa only [inv_mul_cancel₀ q13.ne'] using hb.mul_left squareScale⁻¹
  apply hmul.congr_fun
  intro j
  unfold reciprocalSquare
  rw [mul_inv_rev, div_eq_mul_inv, one_mul, mul_comm]

theorem q7 {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    reciprocalSquare j ^ n ≤ reciprocalSquare j * (2 / 3 : ℝ) ^ (n - 1) := by
  calc
    _ = reciprocalSquare j * reciprocalSquare j ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (q0 j).le (q11 j) _) (q0 j).le

theorem q23 {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun j : ℕ => reciprocalSquare j ^ n) :=
  (q4.summable.mul_right ((2 / 3 : ℝ) ^ (n - 1))).of_norm_bounded
    (fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (q0 j).le _)]
      exact q7 hn j)

theorem q26 : squaresGhost 1 = 1 := by
  simpa [squaresGhost] using q4.tsum_eq

theorem q17 (n : ℕ) (hn : 2 ≤ n) :
    squaresGhost n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)) := by
  refine ⟨tsum_nonneg (fun j => pow_nonneg (q0 j).le _), ?_⟩
  unfold squaresGhost
  have h := (q23 (by omega : 1 ≤ n)).tsum_le_tsum
    (q7 (by omega))
    (q4.summable.mul_right ((2 / 3 : ℝ) ^ (n - 1)))
  simpa [tsum_mul_right, q4.tsum_eq] using h

set_option maxHeartbeats 800000 in
theorem q46 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    sineValue z = Complex.exp (-(∑' n, q2 squaresGhost z n)) := by
  let a (j : ℕ) := (reciprocalSquare j : ℂ) * z
  let B (v : ℕ × ℕ) := a v.1 ^ (v.2 + 1) / ((v.2 + 1 : ℕ) : ℂ)
  have ha (j : ℕ) : ‖a j‖ ≤ reciprocalSquare j := by
    dsimp [a]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (q0 j)]
    exact mul_le_of_le_one_right (q0 j).le hz
  have hbpos (n : ℕ) : 1 ≤ ‖((n + 1 : ℕ) : ℂ)‖ := by norm_cast; omega
  have hb : Summable B := by
    have hg := summable_geometric_of_lt_one (show 0 ≤ (2 / 3 : ℝ) by norm_num) (by norm_num)
    refine (q4.summable.mul_of_nonneg hg
      (fun j => (q0 j).le) (fun _ => by positivity)).of_norm_bounded ?_
    rintro ⟨j, n⟩
    change ‖a j ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖ ≤ reciprocalSquare j * (2 / 3 : ℝ) ^ n
    rw [norm_div, norm_pow]
    calc
      _ ≤ ‖a j‖ ^ (n + 1) := div_le_self (by positivity) (hbpos n)
      _ ≤ reciprocalSquare j ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) (ha j) _
      _ ≤ _ := by simpa using q7 (n := n + 1) (by omega) j
  have harg (j : ℕ) : ‖a j‖ < 1 :=
    ((ha j).trans (q11 j)).trans_lt (by norm_num)
  have hr (j : ℕ) : (∑' n : ℕ, B (j, n)) = -Complex.log (1 - a j) := by
    simpa [B, Nat.cast_add] using (Complex.hasSum_taylorSeries_neg_log' (harg j)).tsum_eq
  have hc (n : ℕ) : (∑' j : ℕ, B (j, n)) = q2 squaresGhost z (n + 1) := by
    calc
      _ = ∑' j : ℕ, ((reciprocalSquare j ^ (n + 1) : ℝ) : ℂ) *
          (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) := by
        apply tsum_congr
        intro j
        simp only [B, a, mul_pow, Complex.ofReal_pow]
        ring
      _ = _ := by rw [tsum_mul_right, ← Complex.ofReal_tsum, q2, squaresGhost, mul_div_assoc]
  have hs : (∑' n : ℕ, q2 squaresGhost z (n + 1)) = ∑' n : ℕ, q2 squaresGhost z n := by
    simpa [q2] using (q21 q26 q17 hz).sum_add_tsum_nat_add 1
  have hlog_eq : (∑' j : ℕ, -Complex.log (1 - a j)) = ∑' n : ℕ, q2 squaresGhost z n := by
    calc
      _ = ∑' j : ℕ, ∑' n : ℕ, B (j, n) := tsum_congr (fun j => (hr j).symm)
      _ = ∑' n : ℕ, ∑' j : ℕ, B (j, n) :=
        (Summable.tsum_comm (f := fun j n => B (j, n)) hb).symm
      _ = ∑' n : ℕ, q2 squaresGhost z (n + 1) := tsum_congr hc
      _ = _ := hs
  have hlog_summable : Summable (fun j : ℕ => Complex.log (1 - a j)) := by
    exact ((hb.prod.congr hr).neg.congr fun j => neg_neg _)
  have hfac (j : ℕ) : 1 - a j ≠ 0 := by
    intro he
    have he' : a j = 1 := (sub_eq_zero.mp he).symm
    simpa [he'] using harg j
  rw [tsum_neg] at hlog_eq
  calc
    sineValue z = Complex.exp (∑' j : ℕ, Complex.log (1 - a j)) :=
      (Complex.cexp_tsum_eq_tprod hfac hlog_summable).symm
    _ = _ := congrArg Complex.exp (neg_eq_iff_eq_neg.mp hlog_eq)

theorem q36 (z : ℂ) (hz : sineValue z = 0) :
    ∃ x : ℝ, 1 < x ∧ z = x := by
  have hs : Summable (fun j : ℕ => -((reciprocalSquare j : ℂ) * z)) :=
    ((Complex.summable_ofReal.mpr q4.summable).mul_right z).neg
  have hlog : Summable (fun j : ℕ => Complex.log (1 - (reciprocalSquare j : ℂ) * z)) := by
    simpa [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hs
  have hzero : ∃ j : ℕ, 1 - (reciprocalSquare j : ℂ) * z = 0 := by
    by_contra! h
    unfold sineValue at hz
    rw [← Complex.cexp_tsum_eq_tprod h hlog] at hz
    exact Complex.exp_ne_zero _ hz
  obtain ⟨j, hj⟩ := hzero
  refine ⟨(reciprocalSquare j)⁻¹, ?_, ?_⟩
  · exact (one_lt_inv₀ (q0 j)).mpr ((q11 j).trans_lt (by norm_num))
  · push_cast
    apply mul_left_cancel₀ (show (reciprocalSquare j : ℂ) ≠ 0 by exact_mod_cast (q0 j).ne')
    rw [mul_inv_cancel₀ (by exact_mod_cast (q0 j).ne')]
    exact (sub_eq_zero.mp hj).symm

theorem q41 (n : ℕ) (hn : 2 ≤ n) :
    expGhost n ∈ Set.Icc (0 : ℝ) ((2 / 3) ^ (n - 1)) := by
  simp [expGhost, show n ≠ 1 by omega, pow_nonneg (by norm_num : 0 ≤ (2 / 3 : ℝ))]

theorem q48 (z : ℂ) :
    Complex.exp (-z) = Complex.exp (-(∑' n, q2 expGhost z n)) := by
  rw [tsum_eq_single 1]
  · simp [expGhost, q2]
  · intro n hn
    simp [expGhost, q2, hn]

theorem solution :
    (∃! u : ℕ → ℝ, WittCoordinates squaresGhost u) ∧
    (∀ u, WittCoordinates squaresGhost u → OrdinaryConvergence u sineValue) ∧
    (∃! u : ℕ → ℝ, WittCoordinates expGhost u) ∧
    (∀ u, WittCoordinates expGhost u → OrdinaryConvergence u (fun z => Complex.exp (-z))) := by
  refine ⟨q12 _, ?_, q12 _, ?_⟩
  · intro u hu
    exact q35 hu q26 q17 (fun _ => q46) q36
  · intro u hu
    exact q35 hu (by simp [expGhost]) q41
      (fun z _ => q48 z) (fun z hz => (Complex.exp_ne_zero _ hz).elim)

end OMA.S_mo_218707

theorem OMA.solution : type_of% @OMA.S_mo_218707.main := by
  exact OMA.S_mo_218707.solution
