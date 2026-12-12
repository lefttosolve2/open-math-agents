import OMAReductions.R_oeis_a364198_R1

-- A364198: all levels are reached within a cubic horizon.
-- Source: https://oeis.org/A364198
-- Credit: @DoyeonKim3604

open OMA.S_oeis_a364198


private theorem chain_error (n : ℕ) (x : ℕ → ℕ)
    (h : ∀ i < n, b (x i) = i ∧
      x i < x (i+1) ∧ b (x (i+1)-1) < n ∧
      x (i+1) ≤ x i + b (x (i+1)-1)^2 + 1 ∧
      (b (x (i+1)-1)^2 ≤ x (i+1)-1 →
       x (i+1) = x i + b (x (i+1)-1)^2 + 1)) :
    |((x n : ℝ) - x 0) - ((n : ℝ)^3 / 3 - n^2 / 2 + 7*n/6)| ≤
      2*n * (∑ i ∈ Finset.range n,
        if b (x (i+1)-1)^2 ≤ x (i+1)-1 then
          |(b (x (i+1)-1) : ℝ) - i| else (n : ℝ)) := by
  let F := fun i : ℕ => (i : ℝ)^3 / 3 - i^2 / 2 + 7*i/6
  have F0 : F 0 = 0 := by norm_num [F]
  have tel : (∑ i ∈ Finset.range n, ((x (i+1) : ℝ) - x i - ((i : ℝ)^2+1))) =
      (x n : ℝ) - x 0 - F n := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => (x i : ℝ))]
    have eq : ∀ i : ℕ, (i : ℝ)^2+1 = F (i+1) - F i := by
      intro i
      simp only [F, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [eq]
    rw [Finset.sum_range_sub, F0, sub_zero]
  change |(x n : ℝ) - x 0 - F n| ≤ _
  rw [← tel, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro i hi
  have hin := Finset.mem_range.mp hi
  obtain ⟨_,up,near,cap,step⟩ := h i hin
  have bi : (i : ℝ) < n := by exact_mod_cast hin
  have bv : (b (x (i+1)-1) : ℝ) < n := by exact_mod_cast near
  split
  next ordinary =>
    have exactStep : (x (i+1) : ℝ) = x i + (b (x (i+1)-1) : ℝ)^2 + 1 := by
      exact_mod_cast step ordinary
    rw [exactStep, show (x i : ℝ) + (b (x (i+1)-1) : ℝ)^2 + 1 - x i -
      ((i : ℝ)^2 + 1) = ((b (x (i+1)-1) : ℝ) + i) * ((b (x (i+1)-1) : ℝ) - i) by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b (x (i+1)-1) + i)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  next reflected =>
    have hi2 := pow_le_pow_left₀ (Nat.cast_nonneg _) bi.le 2
    have hb2 := pow_le_pow_left₀ (Nat.cast_nonneg _) bv.le 2
    have uc : (x (i+1) : ℝ) ≤ x i + (b (x (i+1)-1) : ℝ)^2 + 1 := by
      exact_mod_cast cap
    have lc : (x i : ℝ)+1 ≤ x (i+1) := by exact_mod_cast up
    rw [abs_le]
    constructor <;> nlinarith


private theorem comparison (q C k i u v : ℝ)
    (hq : 1 < q) (hc : 1 ≤ C) (hcut : 3*q^2 ≤ (q-1)*C)
    (hi : 0 ≤ i) (hk : 0 ≤ k) (hu : 3*u ≤ q^4*(i+C)^3)
    (hv : v ≤ u + k^2 + 1)
    (hl : C ≤ k → k^3 ≤ 3*q*(v-1)) :
    3*v ≤ q^4*(i+1+C)^3 := by
  have qp : 0 < q := by linarith
  have cp : 0 < C := by linarith
  have q2 : 1 ≤ q^2 := one_le_pow₀ hq.le
  have q4 : 1 ≤ q^4 := one_le_pow₀ hq.le
  have km : k ≤ q^2*(i+C) := by
    by_contra! bad
    have ck : C ≤ k :=
      le_trans (show C ≤ i+C by linarith) (le_trans (le_mul_of_one_le_left
        (by positivity : 0 ≤ i+C) q2) bad.le)
    have h1 : 3*q^2*k^2 ≤ (q-1)*k*k^2 := by
      exact mul_le_mul_of_nonneg_right
        (hcut.trans (mul_le_mul_of_nonneg_left ck (by linarith))) (sq_nonneg _)
    have h2 : k^3 ≤ q^6*(i+C)^3 := by
      have h3 := mul_le_mul_of_nonneg_left (hl ck) qp.le
      have h4 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 3*q^2)
      have h5 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ q^2)
      linarith only [h1,h3,h4,h5]
    have h3 := pow_lt_pow_left₀ bad (by positivity) (by decide : (3 : ℕ) ≠ 0)
    linarith
  have sq := pow_le_pow_left₀ hk km 2
  have h6 := mul_le_mul_of_nonneg_left (show 1 ≤ i+C by linarith) (by positivity : 0 ≤ q^4)
  linarith

private theorem tab_size (n : ℕ) : (tab n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

private theorem old_entry {m n : ℕ} (h : m ≤ n) : (tab n).getD m 0 = b m := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ n ih =>
    by_cases e : m = n+1
    · subst m; rfl
    · have l : m < (tab n).length := by rw [tab_size]; omega
      rw [tab, List.getD_eq_getElem?_getD, List.getElem?_append_left l,
        ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

private theorem step (m : ℕ) :
    b (m+1) = (tab m).getD (((m : ℤ) - (b m : ℤ)^2).natAbs) 0 + 1 := by
  have l : (tab m).length ≤ m+1 := (tab_size m).le
  unfold b
  rw [tab, List.getD_append_right _ _ _ _ l, tab_size, Nat.sub_self]
  rfl

theorem OMA.solution : OMA.R_oeis_a364198_R1.H1 := by
  let prev := fun t : ℕ =>
    let j := (((t-1 : ℕ) : ℤ) - (b (t-1) : ℤ)^2).natAbs
    if j < t then j else 0
  have b0 : b 0 = 0 := rfl
  have back : ∀ t : ℕ, 0 < t → prev t < t ∧ b t = b (prev t) + 1 ∧
      t ≤ prev t + b (t-1)^2 + 1 ∧
      (b (t-1)^2 ≤ t-1 → t = prev t + b (t-1)^2 + 1) := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    let j := ((m : ℤ) - ((b m ^ 2 : ℕ) : ℤ)).natAbs
    have hj : (((m : ℤ) - (b m : ℤ)^2).natAbs) = j := by
      simp [j]
    have hp : prev (m+1) = (if j < m+1 then j else 0) := by
      simp only [prev, Nat.add_sub_cancel, hj]
    rw [hp, step, hj, Nat.succ_sub_one]
    split
    next e =>
      rw [old_entry (by omega : j ≤ m)]
      dsimp [j] at *
      have hc : ((b m ^ 2 : ℕ) : ℤ) = (b m : ℤ)^2 := by simp
      omega
    next e =>
      rw [List.getD_eq_default _ _ (by rw [tab_size]; omega : (tab m).length ≤ j), b0]
      dsimp [j] at *
      have hc : ((b m ^ 2 : ℕ) : ℤ) = (b m : ℤ)^2 := by simp
      omega
  have descend : ∀ t n : ℕ, n ≤ b t → ∃ k ≤ t, b k = n := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro n ht
      by_cases e : n = b t
      · exact ⟨t, le_rfl, e.symm⟩
      have hpos : 0 < t := by
        by_contra! h
        obtain rfl : t = 0 := by omega
        omega
      obtain ⟨h1, h2, _⟩ := back t hpos
      obtain ⟨k, hk, eq⟩ := ih _ h1 n (by omega)
      exact ⟨k, by omega, eq⟩
  have cap : ∀ t m : ℕ, (∀ i ≤ t, b i ≤ m) → t ≤ b t * (m^2 + 1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro m bound
      by_cases e : t = 0
      · subst t; simp
      obtain ⟨h1,h2,h3,_⟩ := back t (by omega)
      have ip := ih _ h1 m (fun i hi => bound i (by omega))
      have sq := Nat.pow_le_pow_left (bound (t-1) (by omega)) 2
      rw [h2, Nat.add_mul, Nat.one_mul]
      omega
  intro n
  let M := (n-1)*((n-1)^2+1)+1
  have hit : ∃ k ≤ M, b k = n := by
    by_contra h
    have hb : ∀ i ≤ M, b i ≤ n-1 := by
      intro i hi
      by_contra! e
      obtain ⟨k, hk, eq⟩ := descend i n (by omega)
      exact h ⟨k, by omega, eq⟩
    have u := (cap M (n-1) hb).trans (Nat.mul_le_mul_right _ (hb M le_rfl))
    dsimp [M] at u
    omega
  obtain ⟨k, hk, he⟩ := hit
  have root : b (a n) = n := Nat.sInf_mem (s := {i | b i = n}) ⟨k,he⟩
  have early : ∀ t < a n, b t < n := by
    intro t ht
    by_contra! he'
    obtain ⟨s, hs, eq⟩ := descend t n he'
    have le : a n ≤ s := Nat.sInf_le (s := {i | b i = n}) eq
    omega
  refine ⟨root, le_trans (Nat.sInf_le (s := {i | b i = n}) he) hk, early, ?_⟩
  have track : ∀ s ≤ n, b (prev^[s] (a n)) = n-s ∧ prev^[s] (a n) ≤ a n := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨root,le_rfl⟩
    | succ s ih =>
      intro hs
      obtain ⟨h1,h2⟩ := ih (by omega)
      have pos : 0 < prev^[s] (a n) := by
        by_contra! h
        have e : prev^[s] (a n) = 0 := by omega
        rw [e,b0] at h1
        omega
      obtain ⟨p,q,_⟩ := back _ pos
      rw [Function.iterate_succ_apply']
      omega
  let x := fun i : ℕ => prev^[n-i] (a n)
  have levels : ∀ i ≤ n, b (x i) = i ∧ x i ≤ a n := by
    intro i hi
    obtain ⟨p,q⟩ := track (n-i) (by omega)
    exact ⟨by dsimp [x]; omega,q⟩
  have x0 : x 0 = 0 := by
    by_contra h
    have hh := (back (x 0) (by omega)).2.1
    have hz := (levels 0 (by omega)).1
    omega
  have xn : x n = a n := by simp [x]
  have chain : ∀ i < n, b (x i) = i ∧
      x i < x (i+1) ∧ b (x (i+1)-1) < n ∧
      x (i+1) ≤ x i + b (x (i+1)-1)^2 + 1 ∧
      (b (x (i+1)-1)^2 ≤ x (i+1)-1 →
       x (i+1) = x i + b (x (i+1)-1)^2 + 1) := by
    intro i hi
    obtain ⟨h1,h2⟩ := levels (i+1) hi
    have pos : 0 < x (i+1) := by
      by_contra! h
      have e : x (i+1) = 0 := by omega
      rw [e,b0] at h1
      omega
    have eq : prev (x (i+1)) = x i := by
      dsimp [x]
      rw [← Function.iterate_succ_apply' prev (n-(i+1)) (a n), show (n-(i+1)).succ = n-i by omega]
    have q := back _ pos
    rw [eq] at q
    have near : b (x (i+1)-1) < n := early (x (i+1)-1) (by omega)
    exact ⟨(levels i hi.le).1,q.1,near,q.2.2⟩
  refine ⟨x0, xn, chain, ?_, ?_⟩
  · have e := chain_error n x chain
    rw [x0,xn,Nat.cast_zero,sub_zero] at e
    exact e
  · intro q C hq cp hcut low
    have bound : ∀ i ≤ n, 3*(x i : ℝ) ≤ q^4*((i : ℝ)+C)^3 := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [x0,Nat.cast_zero,mul_zero]
        positivity
      | succ i ih =>
        intro inp
        obtain ⟨_,ltx,ltb,jump,_⟩ := chain i inp
        let k := b (x (i+1)-1)
        have vpos : 1 ≤ x (i+1) := by omega
        have jl : x (i+1) ≤ x i + k^2 + 1 := jump
        rw [Nat.cast_succ]
        apply comparison q C k i (x i) (x (i+1)) hq (by exact_mod_cast cp)
          hcut (by positivity) (by positivity) (ih (by omega)) (by exact_mod_cast jl)
        intro ck
        have fa : a k ≤ x (i+1)-1 := Nat.sInf_le (s := {u | b u = k}) rfl
        have far : (a k : ℝ) ≤ (x (i+1) : ℝ)-1 := by
          rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub vpos]
          exact_mod_cast fa
        exact (low k (by exact_mod_cast ck) ltb).trans
          (mul_le_mul_of_nonneg_left far (by linarith))
    simpa only [xn] using bound n le_rfl
