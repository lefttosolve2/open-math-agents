import OMAReductions.R_oeis_a229607_R1

-- Step oeis-a229607.R1.H2: hypothesis H2 of reduction oeis-a229607.R1
-- Credit: @KHudali17
-- Upper bounds only: `step` is monotone, and `step p ≤ q` as soon as every number in
-- `(q, 2p - 1]` has an explicit proper divisor (kernel-checked list). Rows start at
-- 2, 11, 17, 29 (Bertrand makes rows strictly increasing). The ratio at column 24/25
-- is already below the bound; `ratio_antitone` carries it to column 36.

namespace OMA.P_oeis_a229607_R1_H2
open OMA.S_oeis_a229607

/-- Walking down from `n` to `q`: each number in `(q, n]` gets a proper divisor. -/
def chk : ℕ → List ℕ → ℕ → Bool
  | n, [], q => Nat.beq n q
  | n, d :: ds, q => Nat.blt 1 d && Nat.blt d n && Nat.beq (n % d) 0 && chk (n - 1) ds q

theorem chk_sound : ∀ (ds : List ℕ) (n q : ℕ), chk n ds q = true →
    q ≤ n ∧ ∀ m, q < m → m ≤ n → ¬ m.Prime := by
  intro ds
  induction ds with
  | nil =>
    intro n q h
    have : n = q := Nat.eq_of_beq_eq_true h
    subst this
    exact ⟨le_rfl, fun m h1 h2 => absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)⟩
  | cons d ds ih =>
    intro n q h
    simp only [chk, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)
    obtain ⟨hq, hm⟩ := ih (n - 1) q h4
    refine ⟨by omega, fun m hm1 hm2 => ?_⟩
    rcases Nat.lt_or_ge m n with hlt | hge
    · exact hm m hm1 (by omega)
    · have : m = n := le_antisymm hm2 hge
      subst this
      exact Nat.not_prime_of_dvd_of_lt hdvd (by omega) h2

theorem step_le {p q : ℕ} (ds : List ℕ) (h : chk (2 * p - 1) ds q = true) : step p ≤ q := by
  obtain ⟨_, hm⟩ := chk_sound ds _ _ h
  by_contra hlt
  push_neg at hlt
  have hne : step p ≠ 0 := by omega
  exact hm (step p) hlt (Nat.findGreatest_le _) (Nat.findGreatest_of_ne_zero rfl hne)

theorem step_mono {x p : ℕ} (h : x ≤ p) : step x ≤ step p :=
  Nat.findGreatest_mono_right _ (by omega)

theorem step_eq {p q : ℕ} (ds : List ℕ) (hq : q.Prime) (hle : q ≤ 2 * p - 1)
    (h : chk (2 * p - 1) ds q = true) : step p = q :=
  le_antisymm (step_le ds h) (Nat.le_findGreatest hle hq)

def chainOK : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | p, (q, ds) :: L => chk (2 * p - 1) ds q && chainOK q L

def chainEnd : ℕ → List (ℕ × List ℕ) → ℕ
  | p, [] => p
  | _, (q, _) :: L => chainEnd q L

theorem chain_sound : ∀ (L : List (ℕ × List ℕ)) (p x : ℕ), chainOK p L = true → x ≤ p →
    step^[L.length] x ≤ chainEnd p L := by
  intro L
  induction L with
  | nil => intro p x _ hx; simpa [chainEnd] using hx
  | cons a L ih =>
    obtain ⟨q, ds⟩ := a
    intro p x h hx
    simp only [chainOK, Bool.and_eq_true] at h
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih q (step x) h.2 ((step_mono hx).trans (step_le ds h.1))

/-- Bertrand: a prime `p ≥ 2` is followed by a strictly larger one. -/
theorem lt_step {p : ℕ} (hp : 2 ≤ p) : p < step p := by
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hq2 : q ≠ 2 * p := by
    rintro rfl
    have := (Nat.prime_mul_iff.mp hq)
    omega
  exact lt_of_lt_of_le h1 (Nat.le_findGreatest (by omega) hq)

theorem orbit_strictMono {s : ℕ} (hs : 2 ≤ s) : StrictMono (fun k => step^[k] s) := by
  have hge : ∀ k, 2 ≤ step^[k] s := by
    intro k
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_of_lt (lt_of_le_of_lt ih (lt_step ih))
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [Function.iterate_succ_apply']
  exact lt_step (hge k)

theorem not_in_orbit {s v j : ℕ} (hs : 2 ≤ s) (hj : v < step^[j] s)
    (hsmall : ∀ k < j, step^[k] s ≠ v) : ∀ k, v ≠ step^[k] s := by
  intro k
  rcases Nat.lt_or_ge k j with hk | hk
  · exact (hsmall k hk).symm
  · exact ne_of_lt (lt_of_lt_of_le hj ((orbit_strictMono hs).monotone hk))

theorem starts_length : ∀ r, (starts r).length = r := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih => simp [starts, ih]

theorem starts_succ (r : ℕ) : starts (r + 1) = starts r ++ [start r] := by
  have h : start r = sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s} := by
    simp [start, starts, List.getD_append_right, starts_length]
  rw [h]; rfl

theorem start_def (r : ℕ) :
    start r = sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s} := by
  simp [start, starts, List.getD_append_right, starts_length]

theorem s2 : step 2 = 3 := step_eq [] (by norm_num) (by norm_num) (by decide)
theorem s3 : step 3 = 5 := step_eq [] (by norm_num) (by norm_num) (by decide)
theorem s5 : step 5 = 7 := step_eq [3, 2] (by norm_num) (by norm_num) (by decide)
theorem s7 : step 7 = 13 := step_eq [] (by norm_num) (by norm_num) (by decide)
theorem s13 : step 13 = 23 := step_eq [5, 2] (by norm_num) (by norm_num) (by decide)
theorem s23 : step 23 = 43 := step_eq [3, 2] (by norm_num) (by norm_num) (by decide)
theorem s11 : step 11 = 19 := step_eq [3, 2] (by norm_num) (by norm_num) (by decide)
theorem s19 : step 19 = 37 := step_eq [] (by norm_num) (by norm_num) (by decide)
theorem s17 : step 17 = 31 := step_eq [3, 2] (by norm_num) (by norm_num) (by decide)

theorem least_eq {S : Set ℕ} {a : ℕ} (ha : a ∈ S) (hl : ∀ b ∈ S, a ≤ b) : sInf S = a :=
  le_antisymm (Nat.sInf_le ha) (le_csInf ⟨a, ha⟩ hl)

theorem start0 : start 0 = 2 := by
  rw [start_def]
  apply least_eq (a := 2)
  · exact ⟨Nat.prime_two, by simp [starts]⟩
  · intro b hb
    exact hb.1.two_le

theorem starts1 : starts 1 = [2] := by rw [starts_succ, start0]; rfl

theorem start1 : start 1 = 11 := by
  rw [start_def, starts1]
  apply least_eq
  · refine ⟨by norm_num, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    exact not_in_orbit (j := 4) le_rfl (by simp [s2, s3, s5, s7])
      (by intro k hk; interval_cases k <;> simp [s2, s3, s5, s7])
  · rintro b ⟨hb, ho⟩
    simp only [List.mem_singleton, forall_eq] at ho
    by_contra hlt
    push_neg at hlt
    interval_cases b <;> norm_num at hb
    · exact ho 0 rfl
    · exact ho 1 (by simp [s2])
    · exact ho 2 (by simp [s2, s3])
    · exact ho 3 (by simp [s2, s3, s5])

theorem starts2 : starts 2 = [2, 11] := by rw [starts_succ, starts1, start1]; rfl

theorem start2 : start 2 = 17 := by
  rw [start_def, starts2]
  apply least_eq
  · refine ⟨by norm_num, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨not_in_orbit (j := 5) le_rfl (by simp [s2, s3, s5, s7, s13])
      (by intro k hk; interval_cases k <;> simp [s2, s3, s5, s7, s13]), ?_⟩
    exact not_in_orbit (j := 1) (by norm_num) (by simp [s11])
      (by intro k hk; interval_cases k <;> simp)
  · rintro b ⟨hb, ho⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ho
    by_contra hlt
    push_neg at hlt
    interval_cases b <;> norm_num at hb
    · exact ho.1 0 rfl
    · exact ho.1 1 (by simp [s2])
    · exact ho.1 2 (by simp [s2, s3])
    · exact ho.1 3 (by simp [s2, s3, s5])
    · exact ho.2 0 rfl
    · exact ho.1 4 (by simp [s2, s3, s5, s7])

theorem starts3 : starts 3 = [2, 11, 17] := by rw [starts_succ, starts2, start2]; rfl

theorem start3 : start 3 = 29 := by
  rw [start_def, starts3]
  apply least_eq
  · refine ⟨by norm_num, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨not_in_orbit (j := 6) le_rfl (by simp [s2, s3, s5, s7, s13, s23])
      (by intro k hk; interval_cases k <;> simp [s2, s3, s5, s7, s13, s23]), ?_, ?_⟩
    · exact not_in_orbit (j := 2) (by norm_num) (by simp [s11, s19])
        (by intro k hk; interval_cases k <;> simp [s11])
    · exact not_in_orbit (j := 1) (by norm_num) (by simp [s17])
        (by intro k hk; interval_cases k <;> simp)
  · rintro b ⟨hb, ho⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ho
    by_contra hlt
    push_neg at hlt
    interval_cases b <;> norm_num at hb
    · exact ho.1 0 rfl
    · exact ho.1 1 (by simp [s2])
    · exact ho.1 2 (by simp [s2, s3])
    · exact ho.1 3 (by simp [s2, s3, s5])
    · exact ho.2.1 0 rfl
    · exact ho.1 4 (by simp [s2, s3, s5, s7])
    · exact ho.2.2 0 rfl
    · exact ho.2.1 1 (by simp [s11])
    · exact ho.1 5 (by simp [s2, s3, s5, s7, s13])

def cert0 : List (ℕ × List ℕ) := [
  (3, []),
  (5, []),
  (7, [3, 2]),
  (13, []),
  (23, [5, 2]),
  (43, [3, 2]),
  (83, [5, 2]),
  (163, [3, 2]),
  (317, [5, 2, 17, 2, 3, 2, 11, 2]),
  (631, [3, 2]),
  (1259, [13, 2]),
  (2503, [3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 23, 2, 3, 2]),
  (5003, [5, 2]),
  (9973, [3, 2, 7, 2, 73, 2, 3, 2, 13, 2, 5, 2, 3, 2, 97, 2, 7, 2, 3, 2, 5, 2, 67, 2, 3, 2, 17, 2, 11, 2, 3, 2]),
  (19937, [5, 2, 7, 2, 3, 2, 127, 2]),
  (39869, [3, 2, 13, 2]),
  (79699, [3, 2, 5, 2, 71, 2, 3, 2, 13, 2, 61, 2, 3, 2, 7, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 79, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2]),
  (159389, [7, 2, 5, 2, 3, 2, 19, 2]),
  (318751, [3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 17, 2, 3, 2, 19, 2, 151, 2, 3, 2, 23, 2, 5, 2, 3, 2]),
  (637499, [769, 2]),
  (1274989, [3, 2, 5, 2, 43, 2, 3, 2]),
  (2549951, [359, 2, 5, 2, 3, 2, 19, 2, 1093, 2, 3, 2, 5, 2, 13, 2, 3, 2, 401, 2, 1307, 2, 3, 2, 7, 2]),
  (5099893, [3, 2, 7, 2, 11, 2, 3, 2]),
  (10199767, [5, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 571, 2, 2887, 2, 3, 2])]

theorem cert0_ok : chainOK 2 cert0 = true := by decide +kernel

theorem cert0_len : cert0.length = 24 := by decide +kernel

theorem cert0_end : chainEnd 2 cert0 = 10199767 := by decide +kernel

theorem row0 : (T 0 36 : ℝ) / 2^37 < 0.303977 := by
  have hT : T 0 24 ≤ 10199767 := by
    have h := chain_sound cert0 2 (start 0) cert0_ok (by rw [start0])
    rw [cert0_len, cert0_end] at h
    exact h
  have hT' : (T 0 24 : ℝ) ≤ 10199767 := by exact_mod_cast hT
  have ha := OMA.R_oeis_a229607_R1.ratio_antitone 0 (show 24 ≤ 36 by norm_num)
  simp only at ha
  calc (T 0 36 : ℝ) / 2^37 = (T 0 36 : ℝ) / 2^(36+1) := by norm_num
    _ ≤ (T 0 24 : ℝ) / 2^(24+1) := ha
    _ ≤ (10199767 : ℝ) / 2^(24+1) := by gcongr
    _ < 0.303977 := by norm_num

def cert1 : List (ℕ × List ℕ) := [
  (19, [3, 2]),
  (37, []),
  (73, []),
  (139, [5, 2, 11, 2, 3, 2]),
  (277, []),
  (547, [7, 2, 19, 2, 3, 2]),
  (1093, []),
  (2179, [5, 2, 37, 2, 3, 2]),
  (4357, []),
  (8713, []),
  (17419, [5, 2, 7, 2, 3, 2]),
  (34819, [11, 2, 5, 2, 3, 2, 61, 2, 29, 2, 3, 2, 5, 2, 97, 2, 3, 2]),
  (69623, [83, 2, 5, 2, 3, 2, 179, 2, 7, 2, 3, 2, 5, 2]),
  (139241, [3, 2, 13, 2]),
  (278479, [3, 2]),
  (556957, []),
  (1113899, [19, 2, 1021, 2, 3, 2, 73, 2, 5, 2, 3, 2, 53, 2]),
  (2227789, [3, 2, 5, 2, 769, 2, 3, 2]),
  (4455569, [7, 2, 5, 2, 3, 2, 499, 2]),
  (8911103, [3, 2, 5, 2, 7, 2, 3, 2, 83, 2, 367, 2, 3, 2, 13, 2, 79, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 569, 2, 3, 2, 5, 2]),
  (17822183, [3, 2, 7, 2, 67, 2, 3, 2, 37, 2, 5, 2, 3, 2, 241, 2, 7, 2, 3, 2, 5, 2]),
  (35644363, [3, 2]),
  (71288717, [5, 2, 11, 2, 3, 2, 179, 2]),
  (142577423, [3, 2, 173, 2, 7537, 2, 3, 2, 5, 2]),
  (285154817, [3, 2, 89, 2, 12109, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 1409, 2, 3, 2, 5, 2, 5987, 2, 3, 2, 37, 2])]

theorem cert1_ok : chainOK 11 cert1 = true := by decide +kernel

theorem cert1_len : cert1.length = 25 := by decide +kernel

theorem cert1_end : chainEnd 11 cert1 = 285154817 := by decide +kernel

theorem row1 : (T 1 36 : ℝ) / 2^37 < 4.249138 := by
  have hT : T 1 25 ≤ 285154817 := by
    have h := chain_sound cert1 11 (start 1) cert1_ok (by rw [start1])
    rw [cert1_len, cert1_end] at h
    exact h
  have hT' : (T 1 25 : ℝ) ≤ 285154817 := by exact_mod_cast hT
  have ha := OMA.R_oeis_a229607_R1.ratio_antitone 1 (show 25 ≤ 36 by norm_num)
  simp only at ha
  calc (T 1 36 : ℝ) / 2^37 = (T 1 36 : ℝ) / 2^(36+1) := by norm_num
    _ ≤ (T 1 25 : ℝ) / 2^(25+1) := ha
    _ ≤ (285154817 : ℝ) / 2^(25+1) := by gcongr
    _ < 4.249138 := by norm_num

def cert2 : List (ℕ × List ℕ) := [
  (31, [3, 2]),
  (61, []),
  (113, [11, 2, 7, 2, 3, 2, 5, 2]),
  (223, [3, 2]),
  (443, [5, 2]),
  (883, [3, 2]),
  (1759, [5, 2, 41, 2, 3, 2]),
  (3517, []),
  (7027, [13, 2, 79, 2, 3, 2]),
  (14051, [13, 2]),
  (28099, [3, 2]),
  (56197, []),
  (112363, [71, 2, 167, 2, 3, 2, 11, 2, 5, 2, 3, 2, 41, 2, 109, 2, 3, 2, 5, 2, 103, 2, 3, 2, 37, 2, 313, 2, 3, 2]),
  (224717, [5, 2, 17, 2, 3, 2, 11, 2]),
  (449419, [3, 2, 79, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2]),
  (898823, [907, 2, 5, 2, 3, 2, 251, 2, 43, 2, 3, 2, 5, 2]),
  (1797641, [3, 2, 173, 2]),
  (3595271, [3, 2, 17, 2, 7, 2, 3, 2, 11, 2]),
  (7190537, [3, 2, 41, 2]),
  (14381041, [3, 2, 29, 2, 769, 2, 3, 2, 5, 2, 401, 2, 3, 2, 7, 2, 1319, 2, 3, 2, 1627, 2, 1171, 2, 3, 2, 223, 2, 5, 2, 3, 2]),
  (28762081, []),
  (57524111, [103, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 263, 2, 1933, 2, 3, 2, 4049, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 67, 2, 3, 2, 113, 2, 7, 2, 3, 2, 229, 2]),
  (115048217, [3, 2, 11, 2]),
  (230096423, [3, 2, 181, 2, 1109, 2, 3, 2, 5, 2])]

theorem cert2_ok : chainOK 17 cert2 = true := by decide +kernel

theorem cert2_len : cert2.length = 24 := by decide +kernel

theorem cert2_end : chainEnd 17 cert2 = 230096423 := by decide +kernel

theorem row2 : (T 2 36 : ℝ) / 2^37 < 6.857408 := by
  have hT : T 2 24 ≤ 230096423 := by
    have h := chain_sound cert2 17 (start 2) cert2_ok (by rw [start2])
    rw [cert2_len, cert2_end] at h
    exact h
  have hT' : (T 2 24 : ℝ) ≤ 230096423 := by exact_mod_cast hT
  have ha := OMA.R_oeis_a229607_R1.ratio_antitone 2 (show 24 ≤ 36 by norm_num)
  simp only at ha
  calc (T 2 36 : ℝ) / 2^37 = (T 2 36 : ℝ) / 2^(36+1) := by norm_num
    _ ≤ (T 2 24 : ℝ) / 2^(24+1) := ha
    _ ≤ (230096423 : ℝ) / 2^(24+1) := by gcongr
    _ < 6.857408 := by norm_num

def cert3 : List (ℕ × List ℕ) := [
  (53, [3, 2, 5, 2]),
  (103, [3, 2]),
  (199, [5, 2, 7, 2, 3, 2]),
  (397, []),
  (787, [13, 2, 7, 2, 3, 2]),
  (1571, [11, 2]),
  (3137, [3, 2, 43, 2]),
  (6271, [3, 2]),
  (12541, []),
  (25073, [7, 2, 31, 2, 3, 2, 5, 2]),
  (50131, [3, 2, 41, 2, 7, 2, 3, 2, 181, 2, 5, 2, 3, 2]),
  (100237, [7, 2, 107, 2, 3, 2, 5, 2, 29, 2, 3, 2, 17, 2, 7, 2, 3, 2, 11, 2, 59, 2, 3, 2]),
  (200467, [7, 2, 307, 2, 3, 2]),
  (400931, [13, 2]),
  (801859, [3, 2]),
  (1603711, [109, 2, 5, 2, 3, 2]),
  (3207397, [7, 2, 23, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 7, 2, 3, 2, 1061, 2, 53, 2, 3, 2]),
  (6414787, [7, 2, 1999, 2, 3, 2]),
  (12829573, []),
  (25659107, [5, 2, 1571, 2, 3, 2, 11, 2, 7, 2, 3, 2, 47, 2, 191, 2, 3, 2, 13, 2, 5, 2, 3, 2, 79, 2, 97, 2, 3, 2, 5, 2, 29, 2, 3, 2, 7, 2]),
  (51318209, [3, 2, 7, 2]),
  (102636403, [3, 2, 5, 2, 11, 2, 3, 2, 37, 2, 41, 2, 3, 2]),
  (205272803, [5, 2]),
  (410545549, [3, 2, 13, 2, 1013, 2, 3, 2, 7, 2, 5, 2, 3, 2, 1489, 2, 331, 2, 3, 2, 5, 2, 7, 2, 3, 2, 53, 2, 13, 2, 3, 2, 13831, 2, 137, 2, 3, 2, 4273, 2, 5, 2, 3, 2, 23, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2])]

theorem cert3_ok : chainOK 29 cert3 = true := by decide +kernel

theorem cert3_len : cert3.length = 24 := by decide +kernel

theorem cert3_end : chainEnd 29 cert3 = 410545549 := by decide +kernel

theorem row3 : (T 3 36 : ℝ) / 2^37 < 12.235211 := by
  have hT : T 3 24 ≤ 410545549 := by
    have h := chain_sound cert3 29 (start 3) cert3_ok (by rw [start3])
    rw [cert3_len, cert3_end] at h
    exact h
  have hT' : (T 3 24 : ℝ) ≤ 410545549 := by exact_mod_cast hT
  have ha := OMA.R_oeis_a229607_R1.ratio_antitone 3 (show 24 ≤ 36 by norm_num)
  simp only at ha
  calc (T 3 36 : ℝ) / 2^37 = (T 3 36 : ℝ) / 2^(36+1) := by norm_num
    _ ≤ (T 3 24 : ℝ) / 2^(24+1) := ha
    _ ≤ (410545549 : ℝ) / 2^(24+1) := by gcongr
    _ < 12.235211 := by norm_num

end OMA.P_oeis_a229607_R1_H2

open OMA.P_oeis_a229607_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a229607_R1.H2 := by
  intro i
  fin_cases i
  · simpa using row0
  · simpa using row1
  · simpa using row2
  · simpa using row3
