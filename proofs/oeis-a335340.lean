import OMAStatements.S_oeis_a335340

namespace A335340

open Finset

def q0 {m : ℕ} (s : Fin m → Bool) : ℕ := ∑ i, if s i = true then 1 else 0

def q1 {m : ℕ} (s : Fin (m + 1) → Bool) : ℕ :=
  ∑ i : Fin m, if (s i.castSucc = true ∧ s i.succ = false) then 1 else 0

def q2 {m : ℕ} (u : Fin m → Bool) (x : Bool) : Fin (m + 1) → Bool :=
  @Fin.snoc m (fun _ => Bool) u x

def q3 {m : ℕ} (x : Bool) (u : Fin m → Bool) : Fin (m + 1) → Bool :=
  @Fin.cons m (fun _ => Bool) x u

theorem q4 {m : ℕ} (u : Fin m → Bool) (x : Bool) (i : Fin m) :
    q2 u x i.castSucc = u i := by
  simp [q2]

theorem q5 {m : ℕ} (u : Fin m → Bool) (x : Bool) :
    q2 u x (Fin.last m) = x := by
  simp [q2]

theorem q6 {m : ℕ} (x : Bool) (u : Fin m → Bool) (i : Fin m) :
    q3 x u i.succ = u i := by
  simp [q3]

theorem q7 {m : ℕ} (x : Bool) (u : Fin m → Bool) :
    q3 x u 0 = x := by
  simp [q3]

theorem q8 {m : ℕ} (x : Bool) (u : Fin (m + 1) → Bool) :
    q3 x u (Fin.last (m + 1)) = u (Fin.last m) := by
  rw [← Fin.succ_last, q6]

theorem q9 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℕ) :
    ∑ s, F s = ∑ u : Fin m → Bool, (F (q2 u true) + F (q2 u false)) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 1) => Bool))
    (fun x => F (q2 x.2 x.1)) F (fun x => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]

theorem qa {m : ℕ} (F : (Fin (m + 1) → Bool) → ℕ) :
    ∑ s, F s = ∑ u : Fin m → Bool, (F (q3 true u) + F (q3 false u)) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Bool))
    (fun x => F (q3 x.1 x.2)) F (fun x => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]

theorem qb {m : ℕ} (p : (Fin (m + 1) → Bool) → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ u : Fin m → Bool,
      ((if p (q2 u true) then 1 else 0) + (if p (q2 u false) then 1 else 0)) := by
  rw [Finset.card_filter, q9]

theorem qc {m : ℕ} (p : (Fin (m + 1) → Bool) → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ u : Fin m → Bool,
      ((if p (q3 true u) then 1 else 0) + (if p (q3 false u) then 1 else 0)) := by
  rw [Finset.card_filter, qa]

theorem qd {m : ℕ} (u : Fin m → Bool) (x : Bool) :
    q0 (q2 u x) = q0 u + if x = true then 1 else 0 := by
  simp only [q0, Fin.sum_univ_castSucc, q4, q5]

theorem qe {m : ℕ} (u : Fin (m + 1) → Bool) (x : Bool) :
    q1 (q2 u x) =
      q1 u + if (u (Fin.last m) = true ∧ x = false) then 1 else 0 := by
  simp only [q1, Fin.sum_univ_castSucc, Fin.succ_castSucc, Fin.succ_last,
    q4, q5]

theorem qf {m : ℕ} (x : Bool) (u : Fin m → Bool) :
    q0 (q3 x u) = (if x = true then 1 else 0) + q0 u := by
  simp only [q0, Fin.sum_univ_succ, q7, q6]

theorem qg {m : ℕ} (x : Bool) (u : Fin (m + 1) → Bool) :
    q1 (q3 x u) =
      (if (x = true ∧ u 0 = false) then 1 else 0) + q1 u := by
  simp only [q1, Fin.sum_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ,
    q7, q6]

theorem qh {m : ℕ} (s : Fin m → Bool) : q0 s ≤ m := by
  unfold q0
  calc (∑ i, if s i = true then 1 else 0) ≤ ∑ _i : Fin m, 1 :=
        Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)
    _ = m := by simp

theorem qi {m : ℕ} (s : Fin (m + 1) → Bool) :
    (univ.filter fun i => s i = true ∧ s (finRotate (m + 1) i) = false).card
      = q1 s + if (s (Fin.last m) = true ∧ s 0 = false) then 1 else 0 := by
  simp only [Finset.card_filter, q1, Fin.sum_univ_castSucc, finRotate_succ_apply,
    Fin.coeSucc_eq_succ, Fin.last_add_one]

theorem qj {m : ℕ} (s : Fin m → Bool) :
    (univ.filter fun i => s i = true).card = q0 s :=
  Finset.card_filter _ _

def cnt_N (m a d : ℕ) (e : Bool) : ℕ :=
  (univ.filter fun s : Fin (m + 1) → Bool =>
    q0 s = a ∧ q1 s = d ∧ s (Fin.last m) = e).card

theorem qk (m a d : ℕ) (e : Bool) :
    cnt_N m a d e = ∑ s : Fin (m + 1) → Bool,
      if (q0 s = a ∧ q1 s = d ∧ s (Fin.last m) = e) then 1 else 0 :=
  Finset.card_filter _ _

theorem ql (m a d : ℕ) (e : Bool) :
    cnt_N (m + 1) a d e = ∑ u : Fin (m + 1) → Bool,
      ((if (q0 u + 1 = a ∧ q1 u = d ∧ true = e) then 1 else 0) +
       (if (q0 u = a ∧
          q1 u + (if u (Fin.last m) = true then 1 else 0) = d ∧ false = e)
        then 1 else 0)) := by
  unfold cnt_N
  rw [qb]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [qd, qe, q5]
  simp

theorem qm (m a d : ℕ) :
    cnt_N (m + 1) (a + 1) d true = cnt_N m a d true + cnt_N m a d false := by
  rw [ql, qk, qk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases h : u (Fin.last m) with _ | _ <;> simp [h]

theorem qn (m d : ℕ) : cnt_N (m + 1) 0 d true = 0 := by
  rw [ql]
  simp

theorem qo (m a d : ℕ) :
    cnt_N (m + 1) a (d + 1) false = cnt_N m a (d + 1) false + cnt_N m a d true := by
  rw [ql, qk, qk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases h : u (Fin.last m) with _ | _ <;> simp [h]

theorem qp (m a : ℕ) :
    cnt_N (m + 1) a 0 false = cnt_N m a 0 false := by
  rw [ql, qk]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases h : u (Fin.last m) with _ | _ <;> simp [h]

theorem qq (m a d : ℕ) (e : Bool) (h : m + 1 < a) : cnt_N m a d e = 0 := by
  unfold cnt_N
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  have := qh s
  omega

theorem qr (a d : ℕ) (e : Bool) :
    cnt_N 0 a d e = if (d = 0 ∧ a = (if e = true then 1 else 0)) then 1 else 0 := by
  unfold cnt_N
  rw [qb]
  simp only [qd, q5]
  rcases e with _ | _ <;> simp [q0, q1] <;> split_ifs <;> omega

def qs : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | a + 1, b, d => a.choose d * b.choose d

def qt : ℕ → ℕ → ℕ → ℕ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => 0
  | a + 1, b, d + 1 => a.choose d * b.choose (d + 1)

theorem qu : ∀ m a b d : ℕ, a + b = m + 1 →
    cnt_N m a d true = qs a b d ∧ cnt_N m a d false = qt a b d := by
  intro m
  induction m with
  | zero =>
    intro a b d h
    have ha : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases d with _ | d <;>
      simp [qr, qs, qt]
  | succ m ih =>
    intro a b d h
    constructor
    · rcases a with _ | a
      · simp [qn, qs]
      · have h0 := ih a b d (by omega)
        rw [qm, h0.1, h0.2]
        rcases a with _ | a <;> rcases d with _ | d <;>
          simp [qs, qt, Nat.choose_succ_succ] <;> ring
    · rcases b with _ | b
      · have h1 : ∀ d' e, cnt_N m a d' e = 0 := fun d' e => qq m a d' e (by omega)
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rcases d with _ | d
        · rw [qp, h1]
          simp [qt]
        · rw [qo, h1, h1]
          simp [qt]
      · have ih1 := fun d' => ih a b d' (by omega)
        rcases d with _ | d
        · rw [qp, (ih1 0).2]
          rcases a with _ | a <;> simp [qt]
        · rw [qo, (ih1 (d + 1)).2, (ih1 d).1]
          rcases a with _ | a <;> simp [qs, qt, Nat.choose_succ_succ] <;> ring

theorem qv (m a d : ℕ) :
    (univ.filter fun s : Fin (m + 1) → Bool => q0 s = a ∧ q1 s = d).card
      = cnt_N m a d true + cnt_N m a d false := by
  rw [qk, qk, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rcases h : s (Fin.last m) with _ | _ <;> simp [h]

theorem qw (m a d : ℕ) :
    (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        q0 s = a ∧ q1 s = d ∧ (s (Fin.last (m + 1)) = true ∧ s 0 = false)).card
      = cnt_N m a d true := by
  rw [qc, qk]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [qf, qg, q7, q8]
  simp

theorem qx (m a k : ℕ) :
    (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        q0 s = a ∧ q1 s +
          (if (s (Fin.last (m + 1)) = true ∧ s 0 = false) then 1 else 0) = k + 1).card
      + (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        q0 s = a ∧ q1 s = k + 1 ∧
          (s (Fin.last (m + 1)) = true ∧ s 0 = false)).card
      = (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        q0 s = a ∧ q1 s = k ∧
          (s (Fin.last (m + 1)) = true ∧ s 0 = false)).card
      + (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        q0 s = a ∧ q1 s = k + 1).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rcases h1 : s (Fin.last (m + 1)) with _ | _ <;> rcases h2 : s 0 with _ | _ <;> simp

theorem qy (n k : ℕ) :
    OMA.S_oeis_a335340.T (n + 1) k =
      (univ.filter fun s : Fin (2 * n + 1 + 1) → Bool =>
        q0 s = n + 1 ∧ q1 s +
          (if (s (Fin.last (2 * n + 1)) = true ∧ s 0 = false) then 1 else 0) = k).card := by
  simp only [← qi, ← qj]
  rfl

theorem T_eq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    OMA.S_oeis_a335340.T n k = 2 * (n.choose k * (n - 1).choose (k - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 := qx (2 * n) (n + 1) k
  rw [← qy, qw, qw, qv] at h1
  have c1 := qu (2 * n) (n + 1) n (k + 1) (by omega)
  have c2 := qu (2 * n) (n + 1) n k (by omega)
  have c3 := qu (2 * n + 1) (n + 1) (n + 1) (k + 1) (by omega)
  rw [c1.1, c2.1, c3.1, c3.2] at h1
  simp only [qs, qt, Nat.choose_succ_succ] at h1
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
  nlinarith [h1]

open Polynomial

theorem qz (p : ℝ[X]) (hp : p.Splits) : (derivative p).Splits := by
  rw [splits_iff_card_roots] at hp ⊢
  have h1 := card_roots_le_derivative p
  have h2 := natDegree_derivative_le p
  have h3 := card_roots' (derivative p)
  by_cases h0 : p.natDegree = 0
  · rw [derivative_of_natDegree_zero h0]
    simp
  · omega

theorem qA (p : ℝ[X]) (hp : p.Splits) (k : ℕ) :
    (derivative^[k] p).Splits := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact qz _ ih

noncomputable def qB (m : ℕ) : ℝ[X] :=
  derivative^[m] ((X + C 1) ^ (m + 1) * (X - C 1) ^ m)

theorem qC (m : ℕ) : (qB m).Splits :=
  qA _ (((Splits.X_add_C 1).pow _).mul ((Splits.X_sub_C 1).pow _)) m

theorem qD (m k : ℕ) (hk : k ≤ m) :
    m.choose k * ((m + 1).descFactorial (m - k) * m.descFactorial k) =
      m.factorial * (m.choose k * (m + 1).choose (k + 1)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h1 : (m + 1).choose (m - k) = (m + 1).choose (k + 1) := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ m + 1)]
    congr 1
    omega
  rw [h1, ← Nat.choose_mul_factorial_mul_factorial hk]
  ring

theorem qE (m : ℕ) :
    qB m = ∑ k ∈ Finset.range (m + 1),
      ((m.factorial * (m.choose k * (m + 1).choose (k + 1)) : ℕ) : ℝ[X]) *
        ((X + C 1) ^ (k + 1) * (X - C 1) ^ (m - k)) := by
  unfold qB
  rw [iterate_derivative_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  rw [iterate_derivative_X_add_pow, iterate_derivative_X_sub_pow, ← qD m k hk']
  have e : m + 1 - (m - k) = k + 1 := by omega
  rw [e]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem qF (m : ℕ) : qB m ≠ 0 := by
  intro h
  have h1 : eval 1 (qB m) = (m.factorial : ℝ) * 2 ^ (m + 1) := by
    rw [qE, eval_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp
      norm_num
    · intro k hk
      have : m - k ≠ 0 := by
        have := Finset.mem_range.mp hk
        omega
      simp [this]
  rw [h, eval_zero] at h1
  have h2 : (m.factorial : ℝ) * 2 ^ (m + 1) ≠ 0 := by positivity
  exact h2 h1.symm

theorem qG (m : ℕ) (y : ℂ) (hy : aeval y (qB m) = 0) : ∃ r : ℝ, y = (r : ℂ) := by
  have hroot : ((qB m).map (algebraMap ℝ ℂ)).IsRoot y := by
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact hy
  obtain ⟨r, hr⟩ := (qC m).mem_range_of_isRoot (qF m) hroot
  exact ⟨r, hr.symm⟩

theorem qH (m : ℕ) (y : ℂ) :
    aeval y (qB m) = ∑ k ∈ Finset.range (m + 1),
      ((m.factorial * (m.choose k * (m + 1).choose (k + 1)) : ℕ) : ℂ) *
        ((y + 1) ^ (k + 1) * (y - 1) ^ (m - k)) := by
  rw [qE, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul, map_pow, map_add, map_sub, aeval_X, map_one, map_natCast]

theorem qI (m k : ℕ) (hk : k ≤ m) (z y : ℂ) (h1 : (z - 1) * (y - 1) = 2)
    (h2 : (z - 1) * (y + 1) = 2 * z) :
    (z - 1) ^ (m + 1) * ((y + 1) ^ (k + 1) * (y - 1) ^ (m - k)) = 2 * 2 ^ m * z ^ (k + 1) := by
  have e : m + 1 = (k + 1) + (m - k) := by omega
  have h3 : (2 : ℂ) ^ (k + 1) * 2 ^ (m - k) = 2 * 2 ^ m := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  calc (z - 1) ^ (m + 1) * ((y + 1) ^ (k + 1) * (y - 1) ^ (m - k))
      = ((z - 1) * (y + 1)) ^ (k + 1) * ((z - 1) * (y - 1)) ^ (m - k) := by
        rw [mul_pow, mul_pow, e, pow_add]
        ring
    _ = (2 * z) ^ (k + 1) * 2 ^ (m - k) := by rw [h1, h2]
    _ = 2 * 2 ^ m * z ^ (k + 1) := by
        rw [mul_pow]
        linear_combination z ^ (k + 1) * h3

theorem qJ (m : ℕ) (z : ℂ)
    (hz : ∑ k ∈ Finset.range (m + 1),
      ((2 * ((m + 1).choose (k + 1) * m.choose k) : ℕ) : ℂ) * z ^ (k + 1) = 0) :
    z.im = 0 := by
  by_cases hz1 : z = 1
  · simp [hz1]
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  set y : ℂ := (z + 1) / (z - 1) with hy
  have h1 : (z - 1) * (y - 1) = 2 := by
    rw [hy]
    field_simp
    ring
  have h2 : (z - 1) * (y + 1) = 2 * z := by
    rw [hy]
    field_simp
    ring
  have hK : (z - 1) ^ (m + 1) * aeval y (qB m) = 0 := by
    have : (z - 1) ^ (m + 1) * aeval y (qB m) = (m.factorial : ℂ) * 2 ^ m *
        ∑ k ∈ Finset.range (m + 1),
          ((2 * ((m + 1).choose (k + 1) * m.choose k) : ℕ) : ℂ) * z ^ (k + 1) := by
      rw [qH, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m := by
        have := Finset.mem_range.mp hk
        omega
      have hp := qI m k hk' z y h1 h2
      push_cast
      linear_combination ((m.factorial : ℂ) * (m.choose k : ℂ) * ((m + 1).choose (k + 1) : ℂ)) * hp
    rw [this, hz, mul_zero]
  have hK0 : aeval y (qB m) = 0 := by
    rcases mul_eq_zero.mp hK with h | h
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h) hz1'
    · exact h
  obtain ⟨r, hr⟩ := qG m y hK0
  rw [hr] at h1 h2
  have hr1 : r - 1 ≠ 0 := by
    intro h
    have h4 : ((r : ℂ) - 1) = 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h, Complex.ofReal_zero]
    rw [h4, mul_zero] at h1
    norm_num at h1
  have h3 : z.im * (r - 1) = 0 := by
    have h5 := congrArg Complex.im h2
    simp at h5
    linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · exact absurd h hr1

theorem qK (f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = ∑ j ∈ Finset.range (m + 1), f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    exact (Finset.sum_range_succ (fun j => f (j + 1)) (m + 1)).symm

theorem qL (n : ℕ) (hn : 1 ≤ n) (z : ℂ)
    (hz : Polynomial.aeval z
      (∑ k ∈ Finset.Icc 1 n,
        Polynomial.C (((2 * (n.choose k * (n - 1).choose (k - 1)) : ℕ) : ℚ)) * Polynomial.X ^ k : Polynomial ℚ) = 0) :
    z.im = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  apply qJ m z
  rw [map_sum] at hz
  simp only [map_mul, map_pow, aeval_X, map_natCast, Nat.add_sub_cancel] at hz
  rw [qK] at hz
  simpa using hz

theorem qM
    (hT : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n →
      OMA.S_oeis_a335340.T n k = 2 * (n.choose k * (n - 1).choose (k - 1))) :
    type_of% @OMA.S_oeis_a335340.main := by
  intro n hn z hz
  apply qL n hn z
  have h : OMA.S_oeis_a335340.rowPoly n = ∑ k ∈ Finset.Icc 1 n,
      C (((2 * (n.choose k * (n - 1).choose (k - 1)) : ℕ) : ℚ)) * X ^ k := by
    unfold OMA.S_oeis_a335340.rowPoly
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [hT n k hn hk.1 hk.2]
  rw [← h]
  exact hz

end A335340

theorem OMA.solution : type_of% @OMA.S_oeis_a335340.main :=
  A335340.qM A335340.T_eq
