import OMAStatements.S_oeis_a025486
namespace A025486Scratch

def ceilRoot (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.sqrt (k - 1) + 1

def q0 (k : ℕ) : ℕ := ceilRoot k ^ 2 - k

theorem q1 {u k : ℕ} (hu : 0 < u) (hk : k ≤ u ^ 2) :
    q0 k < 2 * u := by
  by_cases hz : k = 0
  · simp [q0, ceilRoot, hz, hu]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hz
    have hr : Nat.sqrt (k - 1) < u := by
      apply (Nat.sqrt_lt').2
      omega
    have hlo : (Nat.sqrt (k - 1)) ^ 2 < k := by
      have h := Nat.sqrt_le' (k - 1)
      omega
    have hbound : (Nat.sqrt (k - 1) + 1) ^ 2 < k + 2 * u := by
      nlinarith
    simp only [q0, ceilRoot, if_neg hz]
    omega

theorem q2 (u : ℕ) :
    q0 (u ^ 2 + 1) = 2 * u := by
  have hn : u ^ 2 + 1 ≠ 0 := by omega
  simp only [q0, ceilRoot, if_neg hn, Nat.add_sub_cancel,
    Nat.sqrt_eq']
  simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem q3
    (depth : ℕ → ℕ)
    (hbase : ∀ k, k ≤ 2 → depth k = 0)
    (hstep : ∀ k, 2 < k → depth k = depth (q0 k) + 1)
    {u n : ℕ} (hu : 2 ≤ u)
    (hdepth : depth (2 * u) = n)
    (hminimal : ∀ k, k < 2 * u → depth k ≠ n) :
    IsLeast {k : ℕ | depth k = n + 1} (u ^ 2 + 1) := by
  have hu2 : 2 < u ^ 2 + 1 := by nlinarith
  constructor
  · change depth (u ^ 2 + 1) = n + 1
    rw [hstep _ hu2, q2, hdepth]
  · intro k hk
    change depth k = n + 1 at hk
    by_contra h
    have hkb : k ≤ u ^ 2 := by omega
    by_cases hkbase : k ≤ 2
    · rw [hbase k hkbase] at hk
      omega
    · have hkt : 2 < k := by omega
      rw [hstep k hkt] at hk
      have hfx : q0 k < 2 * u := q1 (by omega) hkb
      have hne := hminimal (q0 k) hfx
      omega

theorem q4 {k : ℕ} (hk : 2 < k) : q0 k < k := by
  by_cases hsmall : k < 5
  · interval_cases k <;> norm_num [q0, ceilRoot, Nat.sqrt]
  · have hk5 : 5 ≤ k := by omega
    have hk0 : k ≠ 0 := by omega
    have hr : 2 ≤ Nat.sqrt (k - 1) := (Nat.le_sqrt').2 (by omega)
    have hlo : Nat.sqrt (k - 1) ^ 2 < k := by
      have hh := Nat.sqrt_le' (k - 1)
      omega
    simp only [q0, ceilRoot, if_neg hk0]
    have hbound : (Nat.sqrt (k - 1) + 1) ^ 2 < k + k := by nlinarith
    omega

def Reaches (k : ℕ) : Prop := ∃ n, (q0^[n]) k ≤ 2

theorem q5 (k : ℕ) : Reaches k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k ≤ 2
    · exact ⟨0, by simpa using hk⟩
    · have hlt : q0 k < k := q4 (by omega)
      obtain ⟨n, hn⟩ := ih (q0 k) hlt
      exact ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩

noncomputable def hit (k : ℕ) : ℕ := sInf {n : ℕ | (q0^[n]) k ≤ 2}

theorem q6 (k : ℕ) : (q0^[hit k]) k ≤ 2 :=
  Nat.sInf_mem (q5 k)

theorem q7 {k n : ℕ} (h : (q0^[n]) k ≤ 2) : hit k ≤ n :=
  Nat.sInf_le h

theorem q8 {k : ℕ} (h : k ≤ 2) : hit k = 0 := by
  have h' : hit k ≤ 0 := q7 (n := 0) (by simpa using h)
  omega

theorem q9 {k : ℕ} (hk : 2 < k) : hit k = hit (q0 k) + 1 := by
  have hupper : hit k ≤ hit (q0 k) + 1 := by
    apply q7
    simpa [Function.iterate_succ_apply] using q6 (q0 k)
  have hpos : 0 < hit k := by
    by_contra h
    have hzero : hit k = 0 := Nat.eq_zero_of_not_pos h
    have hs := q6 k
    simp [hzero] at hs
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hle : hit (q0 k) ≤ j := by
    apply q7
    have hs := q6 k
    simpa [hj, Function.iterate_succ_apply] using hs
  omega

theorem qa {u n : ℕ} (hu : 2 ≤ u)
    (hdepth : hit (2 * u) = n)
    (hminimal : ∀ k, k < 2 * u → hit k ≠ n) :
    IsLeast {k : ℕ | hit k = n + 1} (u ^ 2 + 1) := by
  exact q3 hit (fun _ h => q8 h) (fun _ h => q9 h)
    hu hdepth hminimal

theorem qb {u n : ℕ} (hu : 2 ≤ u)
    (hdepth : hit (2 * u) = n)
    (hminimal : ∀ k, k < 2 * u → hit k ≠ n) :
    sInf {k : ℕ | hit k = n + 1} = u ^ 2 + 1 :=
  (qa hu hdepth hminimal).csInf_eq

theorem qc : IsLeast {k : ℕ | hit k = 3} 10 := by
  have f3 : q0 3 = 1 := by norm_num [q0, ceilRoot, Nat.sqrt]
  have f4 : q0 4 = 0 := by norm_num [q0, ceilRoot, Nat.sqrt]
  have f5 : q0 5 = 4 := by norm_num [q0, ceilRoot, Nat.sqrt]
  have f6 : q0 6 = 3 := by norm_num [q0, ceilRoot, Nat.sqrt]
  have f7 : q0 7 = 2 := by norm_num [q0, ceilRoot, Nat.sqrt]
  have f8 : q0 8 = 1 := by norm_num [q0, ceilRoot, Nat.sqrt]
  have f9 : q0 9 = 0 := by norm_num [q0, ceilRoot, Nat.sqrt]
  have f10 : q0 10 = 6 := by norm_num [q0, ceilRoot, Nat.sqrt]
  have h3 : hit 3 = 1 := by rw [q9 (k := 3) (by omega), f3, q8 (by omega)]
  have h4 : hit 4 = 1 := by rw [q9 (k := 4) (by omega), f4, q8 (by omega)]
  have h5 : hit 5 = 2 := by rw [q9 (k := 5) (by omega), f5, h4]
  have h6 : hit 6 = 2 := by rw [q9 (k := 6) (by omega), f6, h3]
  have h7 : hit 7 = 1 := by rw [q9 (k := 7) (by omega), f7, q8 (by omega)]
  have h8 : hit 8 = 1 := by rw [q9 (k := 8) (by omega), f8, q8 (by omega)]
  have h9 : hit 9 = 1 := by rw [q9 (k := 9) (by omega), f9, q8 (by omega)]
  have h10 : hit 10 = 3 := by rw [q9 (k := 10) (by omega), f10, h6]
  constructor
  · exact h10
  · intro k hk
    by_contra h
    have hlt : k < 10 := by omega
    interval_cases k <;> simp_all [q8]

theorem qd : sInf {k : ℕ | hit k = 3} = 10 :=
  qc.csInf_eq

theorem qe {u : ℕ} (hu : 2 ≤ u) (hodd : u % 2 = 1) :
    4 ≤ u ^ 2 + 1 ∧ (u ^ 2 + 1) % 4 = 2 := by
  have hres : u % 4 = 1 ∨ u % 4 = 3 := by omega
  constructor
  · nlinarith
  · rcases hres with h | h <;> simp [Nat.add_mod, Nat.pow_mod, h]

noncomputable def qf (n : ℕ) : ℕ := sInf {k : ℕ | hit k = n}

theorem qg (n : ℕ) :
    IsLeast {k : ℕ | hit k = n + 3} (qf (n + 3)) ∧
      4 ≤ qf (n + 3) ∧ qf (n + 3) % 4 = 2 := by
  induction n with
  | zero =>
    have h3 : qf 3 = 10 := qd
    change IsLeast {k : ℕ | hit k = 3} (qf 3) ∧
      4 ≤ qf 3 ∧ qf 3 % 4 = 2
    rw [h3]
    exact ⟨qc, by omega, by decide⟩
  | succ n ih =>
    let m := qf (n + 3)
    let u := m / 2
    have hm : 2 * u = m := by dsimp [u, m] at *; omega
    have hu : 2 ≤ u := by dsimp [u, m] at *; omega
    have hodd : u % 2 = 1 := by dsimp [u, m] at *; omega
    have hdepth : hit (2 * u) = n + 3 := by rw [hm]; exact ih.1.1
    have hminimal : ∀ k, k < 2 * u → hit k ≠ n + 3 := by
      intro k hk hhit
      have hle : m ≤ k := ih.1.2 hhit
      omega
    have hnext := qa hu hdepth hminimal
    have hnext_eq : qf (n + 3 + 1) = u ^ 2 + 1 := hnext.csInf_eq
    have hindex : n + 1 + 3 = n + 3 + 1 := by omega
    change IsLeast {k : ℕ | hit k = n + 1 + 3} (qf (n + 1 + 3)) ∧
      4 ≤ qf (n + 1 + 3) ∧ qf (n + 1 + 3) % 4 = 2
    rw [hindex, hnext_eq]
    exact ⟨hnext, qe hu hodd⟩

theorem qh (n : ℕ) :
    qf (n + 4) = (qf (n + 3) / 2) ^ 2 + 1 := by
  have ih := qg n
  let m := qf (n + 3)
  let u := m / 2
  have hm : 2 * u = m := by dsimp [u, m] at *; omega
  have hu : 2 ≤ u := by dsimp [u, m] at *; omega
  have hdepth : hit (2 * u) = n + 3 := by rw [hm]; exact ih.1.1
  have hminimal : ∀ k, k < 2 * u → hit k ≠ n + 3 := by
    intro k hk hhit
    have hle : m ≤ k := ih.1.2 hhit
    omega
  have hnext := qb hu hdepth hminimal
  have hindex : n + 4 = n + 3 + 1 := by omega
  change sInf {k : ℕ | hit k = n + 4} = u ^ 2 + 1
  rw [hindex]
  exact hnext

end A025486Scratch

namespace A025486Greedy

def step (k : ℕ) : ℕ := k - (Nat.sqrt k) ^ 2

def qi (y : ℕ) : ℕ := y + ((y + 1) / 2) ^ 2

theorem qj (y : ℕ) : step (qi y) = y := by
  let s := (y + 1) / 2
  have hbound : y ≤ s + s := by
    dsimp [s]
    omega
  have hs : Nat.sqrt (s ^ 2 + y) = s := Nat.sqrt_add_eq' s hbound
  unfold step qi
  change y + s ^ 2 - (Nat.sqrt (y + s ^ 2)) ^ 2 = y
  rw [Nat.add_comm y (s ^ 2), hs]
  omega

theorem qk (y k : ℕ) (h : step k = y) : qi y ≤ k := by
  let s := Nat.sqrt k
  have hs : s ^ 2 ≤ k := Nat.sqrt_le' k
  have htop : k < (s + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have heq : s ^ 2 + y = k := by
    change k - s ^ 2 = y at h
    omega
  have hy : y ≤ s + s := by nlinarith
  have hhalf : (y + 1) / 2 ≤ s := by omega
  unfold qi
  have hsq : ((y + 1) / 2) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hhalf 2
  omega

theorem ql : StrictMono qi := by
  intro m n hmn
  have hhalf : (m + 1) / 2 ≤ (n + 1) / 2 := by omega
  have hsq := Nat.pow_le_pow_left hhalf 2
  dsimp [qi]
  omega

theorem qm (k : ℕ) (hk : 0 < k) : step k < k := by
  have hs : 0 < Nat.sqrt k := Nat.sqrt_pos.mpr hk
  have hsq : 0 < (Nat.sqrt k) ^ 2 := pow_pos hs 2
  have hle := Nat.sqrt_le' k
  dsimp [step]
  omega

def qn : ℕ → ℕ
  | 0 => 0
  | k + 1 => qn (step (k + 1)) + 1
termination_by k => k
decreasing_by
  exact qm _ (by omega)

theorem qo (k : ℕ) (hk : 0 < k) :
    qn k = qn (step k) + 1 := by
  cases k with
  | zero => omega
  | succ k => rw [qn]

def first : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | t + 2 => qi (first (t + 1))

theorem qp (t : ℕ) : 0 < first (t + 1) := by
  induction t with
  | zero => simp [first]
  | succ t ih =>
    rw [first]
    dsimp [qi]
    omega

theorem qq (t : ℕ) :
    qn (first t) = t ∧ ∀ k, qn k = t → first t ≤ k := by
  induction t with
  | zero =>
    constructor
    · simp [first, qn]
    · intro k _
      exact Nat.zero_le k
  | succ t ih =>
    cases t with
    | zero =>
      constructor
      · norm_num [first, qn, step]
      · intro k hk
        cases k with
        | zero => simp [qn] at hk
        | succ k => simp [first]
    | succ t =>
      have hp : 0 < first (t + 1) := qp t
      have hpp : 0 < qi (first (t + 1)) := by
        dsimp [qi]
        omega
      constructor
      · rw [first, qo _ hpp, qj, ih.1]
      · intro k hk
        have hkpos : 0 < k := by
          cases k with
          | zero => simp [qn] at hk
          | succ k => omega
        have hstep : qn (step k) = t + 1 := by
          rw [qo _ hkpos] at hk
          omega
        have hmin := ih.2 (step k) hstep
        have hmono := ql.monotone hmin
        have hkmin := qk (step k) k rfl
        rw [first]
        exact le_trans hmono hkmin

theorem qr (t k : ℕ) :
    (step^[t]) k = 0 ↔ qn k ≤ t := by
  induction t generalizing k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    constructor
    · intro hk
      subst k
      simp [qn]
    · intro hk
      by_contra h
      have hp : 0 < k := Nat.pos_of_ne_zero h
      have hh := qo k hp
      omega
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    by_cases hk : k = 0
    · subst k
      simp [step, qn]
    · have hp : 0 < k := Nat.pos_of_ne_zero hk
      rw [qo k hp]
      omega

theorem qs (k : ℕ) :
    sInf {t : ℕ | (step^[t]) k ≤ 0} = qn k := by
  apply IsLeast.csInf_eq
  constructor
  · exact Nat.le_zero.mpr ((qr _ _).2 le_rfl)
  · intro t ht
    exact (qr _ _).1 (Nat.eq_zero_of_le_zero ht)

theorem qt : first 4 = 7 := by
  norm_num [first, qi]

theorem qu (t : ℕ) :
    sInf {k : ℕ | (∃ j : ℕ, (step^[j]) k ≤ 0) ∧
      sInf {j : ℕ | (step^[j]) k ≤ 0} = t} = first t := by
  apply IsLeast.csInf_eq
  constructor
  · constructor
    · exact ⟨qn (first t), Nat.le_zero.mpr ((qr _ _).2 le_rfl)⟩
    · rw [qs]
      exact (qq t).1
  · intro k hk
    apply (qq t).2 k
    have hhit : sInf {j : ℕ | (step^[j]) k ≤ 0} = t := hk.2
    rw [qs] at hhit
    exact hhit

end A025486Greedy

namespace A025486Compare

def cpred (x : ℕ) : ℕ := (x / 2) ^ 2 + 1
def gpred (y : ℕ) : ℕ := y + ((y + 1) / 2) ^ 2

theorem qv {x : ℕ} (hx : x % 4 = 2) : cpred x % 4 = 2 := by
  unfold cpred
  have h : (x / 2) % 4 = 1 ∨ (x / 2) % 4 = 3 := by omega
  rw [pow_two, Nat.add_mod, Nat.mul_mod]
  rcases h with h | h <;> norm_num [h]

theorem qw {x y : ℕ} (hxy : x = y + 3) (hx : x % 2 = 0) :
    cpred x = gpred y + 3 := by
  unfold cpred gpred
  have hh : x / 2 = (y + 1) / 2 + 1 := by omega
  rw [hh]
  have hy : y + 1 = 2 * ((y + 1) / 2) := by omega
  nlinarith

theorem qx (a b : ℕ → ℕ) (ha : a 3 = 10) (hb : b 4 = 7)
    (hstepA : ∀ n, 3 ≤ n → a (n + 1) = cpred (a n))
    (hstepB : ∀ n, 4 ≤ n → b (n + 1) = gpred (b n)) :
    ∀ n, 3 ≤ n → a n = b (n + 1) + 3 := by
  have aux : ∀ k, a (k + 3) = b (k + 4) + 3 ∧ a (k + 3) % 4 = 2 := by
    intro k
    induction k with
    | zero => simp [ha, hb]
    | succ k ih =>
      have hA := hstepA (k + 3) (by omega)
      have hB := hstepB (k + 4) (by omega)
      have h : a (k + 3 + 1) = b (k + 4 + 1) + 3 := by
        rw [hA, hB]
        exact qw ih.1 (by omega)
      have hm : a (k + 3 + 1) % 4 = 2 := by
        rw [hA]
        exact qv ih.2
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using And.intro h hm
  intro n hn
  have h := aux (n - 3)
  have h1 : n - 3 + 3 = n := by omega
  have h2 : n - 3 + 4 = n + 1 := by omega
  simpa only [h1, h2] using h.1

end A025486Compare

namespace A025486Bridge

open OMA.S_oeis_a025486

lemma qy (n : ℕ) : leastInput complement 2 n = A025486Scratch.qf n := by
  unfold leastInput A025486Scratch.qf
  apply congrArg sInf
  ext k
  change ((∃ t, (A025486Scratch.q0^[t]) k ≤ 2) ∧
    A025486Scratch.hit k = n) ↔ A025486Scratch.hit k = n
  exact ⟨And.right, fun h => ⟨A025486Scratch.q5 k, h⟩⟩

lemma qz (n : ℕ) : leastInput subtractSquare 0 n = A025486Greedy.first n := by
  change sInf {k : ℕ | (∃ j : ℕ, (A025486Greedy.step^[j]) k ≤ 0) ∧
    sInf {j : ℕ | (A025486Greedy.step^[j]) k ≤ 0} = n} = A025486Greedy.first n
  exact A025486Greedy.qu n

lemma qA (n : ℕ) (hn : 3 ≤ n) :
    A025486Scratch.qf (n + 1) = A025486Compare.cpred (A025486Scratch.qf n) := by
  have h := A025486Scratch.qh (n - 3)
  have h1 : n - 3 + 3 = n := by omega
  have h2 : n - 3 + 4 = n + 1 := by omega
  simpa only [h1, h2, A025486Compare.cpred] using h

lemma qB (n : ℕ) (hn : 4 ≤ n) :
    A025486Greedy.first (n + 1) = A025486Compare.gpred (A025486Greedy.first n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  change A025486Greedy.first ((m + 3) + 2) =
    A025486Compare.gpred (A025486Greedy.first ((m + 3) + 1))
  rfl

theorem result : ∀ n : ℕ, 3 ≤ n →
    leastInput complement 2 n = leastInput subtractSquare 0 (n + 1) + 3 := by
  intro n hn
  rw [qy, qz]
  exact A025486Compare.qx A025486Scratch.qf A025486Greedy.first
    A025486Scratch.qd A025486Greedy.qt qA qB n hn

end A025486Bridge

theorem OMA.solution : type_of% @OMA.S_oeis_a025486.main := by
  exact A025486Bridge.result
