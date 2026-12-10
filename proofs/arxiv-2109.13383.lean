import OMAStatements.S_arxiv_2109_13383

open OMA.S_arxiv_2109_13383

private theorem syl_ge (k : ℕ) : 2 ≤ syl k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [syl]
    have h : 1 ≤ syl k - 1 := by omega
    have hh := Nat.mul_le_mul ih h
    omega

private theorem syl_step (k : ℕ) :
    syl (k+1) - 1 = (syl k - 1) * syl k := by
  rw [syl, Nat.add_sub_cancel, mul_comm]

private theorem syl_prod (k : ℕ) :
    (∏ j ∈ Finset.range k, syl j) = syl k - 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Finset.prod_range_succ, ih, syl_step]

private theorem syl_sum (k D : ℕ) (h : (syl k - 1) ∣ D) :
    (∑ j ∈ Finset.range k, D / syl j) + D / (syl k - 1) = D := by
  induction k with
  | zero => simp [syl]
  | succ k ih =>
    rw [syl_step] at h
    obtain ⟨q, hq⟩ := h
    have hk := syl_ge k
    have hp : 0 < syl k - 1 := by omega
    have hs : 0 < syl k := by omega
    have hps : 0 < (syl k - 1) * syl k := Nat.mul_pos hp hs
    have hprev : (syl k - 1) ∣ D := ⟨syl k * q, by rw [hq, mul_assoc]⟩
    have he := ih hprev
    have h1 : D / (syl k - 1) = syl k * q :=
      Nat.div_eq_of_eq_mul_right hp (by rw [hq, mul_assoc])
    have h2 : D / syl k = (syl k - 1) * q :=
      Nat.div_eq_of_eq_mul_right hs (by rw [hq]; ac_rfl)
    have h3 : D / (syl (k+1)-1) = q :=
      Nat.div_eq_of_eq_mul_right (by rw [syl_step]; exact hps) (by rw [syl_step, hq])
    have h4 : syl k * q = (syl k - 1) * q + q := by
      have hh : syl k - 1 + 1 = syl k := by omega
      calc
        syl k * q = (syl k - 1 + 1) * q := by rw [hh]
        _ = _ := by ring
    rw [Finset.sum_range_succ, h2, h3]
    rw [h1, h4] at he
    omega

private theorem syl_bound (k : ℕ) : 2 ^ (2 ^ k) ≤ syl (k+1) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [syl_step]
    rw [pow_succ (2 : ℕ) k, pow_mul, pow_two]
    have hh : 2 ^ (2 ^ k) ≤ syl (k+1) := by omega
    exact Nat.mul_le_mul ih hh

private theorem weights (x : ℕ) (hx : 2 ≤ x) :
    (x-1)*(3*x-4) + (x-1)*(3*x-5) + (3*x^2+7-9*x) = (3*x-4)^2 := by
  let u := x - 2
  have hu : x = u+2 := by dsimp [u]; omega
  rw [hu]
  have h1 : u+2-1 = u+1 := by omega
  have h2 : 3*(u+2)-4 = 3*u+2 := by omega
  have h3 : 3*(u+2)-5 = 3*u+1 := by omega
  have h4 : 3*(u+2)^2+7-9*(u+2) = 3*u^2+3*u+1 := by
    have hh : 3*(u+2)^2+7 = 9*(u+2)+(3*u^2+3*u+1) := by ring
    omega
  rw [h1,h2,h3,h4]
  ring

private theorem c_bound (x : ℕ) (hx : 3 ≤ x) :
    (x-1)^2 < 3*x^2+7-9*x := by
  let u := x - 2
  have hu : x = u+2 := by dsimp [u]; omega
  have hup : 1 ≤ u := by dsimp [u]; omega
  rw [hu]
  have h1 : u+2-1 = u+1 := by omega
  have h2 : 3*(u+2)^2+7-9*(u+2) = 3*u^2+3*u+1 := by
    have hh : 3*(u+2)^2+7 = 9*(u+2)+(3*u^2+3*u+1) := by ring
    omega
  rw [h1,h2]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13383.main := by
  intro n hn
  have ht : 2 ≤ t n := syl_ge _
  have hd : (t n - 1) ∣ d n := ⟨(3*t n-4)^2, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    apply dvd_trans _ hd
    change syl j ∣ syl (n-1)-1
    rw [← syl_prod]
    exact Finset.dvd_prod_of_mem syl (Finset.mem_range.mpr hj)
  · have hh := syl_sum (n-1) (d n) hd
    change (∑ j ∈ Finset.range (n-1), d n / syl j) + d n / (t n-1) = d n at hh
    have hp : 0 < t n-1 := by omega
    have he : d n / (t n-1) = (3*t n-4)^2 := Nat.mul_div_cancel_left _ hp
    rw [he] at hh
    have hw : a n + b n + c n = (3*t n-4)^2 := weights (t n) ht
    omega
  · intro hn2
    let k := n-2
    have hk : n-1 = k+1 := by dsimp [k]; omega
    have htk : t n = syl (k+1) := by unfold t; rw [hk]
    have hb := syl_bound k
    rw [← htk] at hb
    have h3 : 3 ≤ t n := by
      rw [htk, syl]
      have hs := syl_ge k
      have hp : 1 ≤ syl k - 1 := by omega
      have hh := Nat.mul_le_mul hs hp
      omega
    have hh := c_bound (t n) h3
    have hm := Nat.mul_le_mul hb hb
    rw [← pow_two, ← pow_two] at hm
    rw [hk, pow_succ (2 : ℕ) k, pow_mul]
    exact lt_of_le_of_lt hm hh
