import OMAReductions.R_oeis_a210642_R1_H2_R1

-- The modular recurrence retains only the current factorial residue and whether
-- every positive index processed so far avoids the target residue.
private def factorialScan (m target : ℕ) : ℕ → ℕ × Bool
  | 0 => (1 % m, true)
  | n + 1 =>
    let previous := factorialScan m target n
    let value := ((n + 1) * previous.1) % m
    (value, previous.2 && decide (value ≠ target))

private theorem factorialScan_value (m target n : ℕ) :
    (factorialScan m target n).1 = n.factorial % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [factorialScan, ih, Nat.mul_mod_mod, Nat.factorial_succ]

private theorem factorialScan_avoids (m target n : ℕ)
    (ok : (factorialScan m target n).2 = true) :
    ∀ k : ℕ, 0 < k → k ≤ n → k.factorial % m ≠ target := by
  induction n with
  | zero => intro k hk hkn; omega
  | succ n ih =>
    change ((factorialScan m target n).2 &&
      decide (((n + 1) * (factorialScan m target n).1) % m ≠ target)) = true at ok
    rcases Bool.and_eq_true_iff.mp ok with ⟨prior, current⟩
    intro k hk hkn
    rcases Nat.lt_or_eq_of_le hkn with less | rfl
    · exact ih prior k hk (by omega)
    · have h := of_decide_eq_true current
      simpa only [factorialScan_value, Nat.mul_mod_mod, Nat.factorial_succ] using h

private def witnessModulus : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 23,
  0, 0, 0, 0, 0, 31, 0, 0, 0, 31, 0, 31, 0, 0, 0, 0,
  0, 41, 0, 59, 0, 0, 0, 43, 0, 0, 0, 0, 0, 53, 0, 0,
  0, 67, 0, 61, 0, 0, 0, 59, 0, 67, 0, 0, 0, 0, 0, 79,
  0, 79, 0, 0, 0, 79, 0, 0, 0, 0, 0, 83, 0, 83, 0, 0,
  0, 89, 0, 0, 0, 97, 0, 101, 0, 0, 0, 97, 0, 97, 0, 139,
  0, 0, 0, 113, 0, 0, 0, 0, 0, 109, 0, 0, 0, 0, 0, 131,
  0, 0, 0, 127, 0, 137, 0, 131, 0, 157, 0, 157, 0, 131, 0, 0,
  0, 137, 0, 0, 0, 137, 0, 139, 0, 0, 0, 0, 0, 167, 0, 149,
  0, 167, 0, 157, 0, 0, 0, 0, 0, 157, 0, 179, 0, 0, 0, 163,
  0, 173, 0, 0, 0, 181, 0, 0, 0, 193, 0, 181, 0, 0, 0, 179,
  0, 199, 0, 0, 0, 0, 0, 197, 0, 191, 0, 199, 0, 193, 0, 0,
  0, 0, 0, 211, 0, 0, 0, 0, 0, 229, 0, 211, 0, 211, 0, 211,
  0, 229, 0, 0, 0, 227, 0, 229, 0, 223, 0, 227, 0, 227, 0, 0,
  0, 233, 0, 0, 0, 0, 0, 239, 0, 0, 0, 257, 0, 241, 0, 0,
  0, 0, 0, 257, 0, 269, 0, 251, 0, 271, 0, 0, 0, 257, 0, 281,
  0, 0, 0, 271, 0, 271, 0, 0, 0, 269, 0, 271, 0, 0, 0, 0,
  0, 277, 0, 307, 0, 0, 0, 293, 0, 0, 0, 0, 0, 313, 0, 311,
  0, 293, 0, 313, 0, 0, 0, 307, 0, 353, 0, 311, 0, 307]

private def eligible (n : ℕ) : Prop :=
  7 ≤ n ∧ n ≤ 301 ∧ n % 2 = 1 ∧ ¬ n.Prime

private instance (n : ℕ) : Decidable (eligible n) := by
  unfold eligible
  infer_instance

private def rowCheck (n : ℕ) : Bool :=
  if eligible n then
    let m := witnessModulus[n]?.getD 0
    let target := (factorialScan m 0 n).1
    decide (1 < m ∧ m < 2 * n) && (factorialScan m target (n - 1)).2
  else true

-- Each block verifies the eligible moduli and compares every candidate residue.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block0 : ∀ i : Fin 32, rowCheck (0 + i.val) = true := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block1 : ∀ i : Fin 32, rowCheck (32 + i.val) = true := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block2 : ∀ i : Fin 32, rowCheck (64 + i.val) = true := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block3 : ∀ i : Fin 32, rowCheck (96 + i.val) = true := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block4 : ∀ i : Fin 32, rowCheck (128 + i.val) = true := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block5 : ∀ i : Fin 32, rowCheck (160 + i.val) = true := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block6 : ∀ i : Fin 32, rowCheck (192 + i.val) = true := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block7 : ∀ i : Fin 32, rowCheck (224 + i.val) = true := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block8 : ∀ i : Fin 32, rowCheck (256 + i.val) = true := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block9 : ∀ i : Fin 32, rowCheck (288 + i.val) = true := by decide

private theorem checkedRow (n : ℕ) (hn : n ≤ 301) : rowCheck n = true := by
  let i : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  have decomposition : n = n / 32 * 32 + i.val := by
    change n = n / 32 * 32 + n % 32
    omega
  have blockBound : n / 32 ≤ 9 := by omega
  generalize equation : n / 32 = b at decomposition blockBound
  rw [decomposition]
  interval_cases b
  · exact block0 i
  · exact block1 i
  · exact block2 i
  · exact block3 i
  · exact block4 i
  · exact block5 i
  · exact block6 i
  · exact block7 i
  · exact block8 i
  · exact block9 i

theorem OMA.solution : OMA.R_oeis_a210642_R1_H2_R1.H1 := by
  intro n hn hupper hodd hprime
  have justified : eligible n := ⟨hn, hupper, Nat.odd_iff.mp hodd, hprime⟩
  have certificate := checkedRow n hupper
  rw [rowCheck, if_pos justified] at certificate
  rcases Bool.and_eq_true_iff.mp certificate with ⟨bounds, fit⟩
  obtain ⟨mlo, mhi⟩ := of_decide_eq_true bounds
  refine ⟨witnessModulus[n]?.getD 0, mlo, mhi, ?_⟩
  intro k hk hkn
  have distinct := factorialScan_avoids _ _ _ fit k hk (by omega)
  change k.factorial % (witnessModulus[n]?.getD 0) ≠ n.factorial % (witnessModulus[n]?.getD 0)
  simpa only [factorialScan_value] using distinct
