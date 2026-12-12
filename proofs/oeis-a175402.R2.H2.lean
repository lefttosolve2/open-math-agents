import OMAReductions.R_oeis_a175402_R2

-- Credit: @sunidhiashtekar
open OMA.R_oeis_a175402_R2
open OMA.S_oeis_a175402

-- The digit-fold identity also appears in upstream reduction R1.
private theorem fold_power (l : List ℕ) (b : ℕ) : l.foldl (· ^ ·) b = b ^ l.prod := by
  induction l generalizing b with
  | nil => simp
  | cons d ds ih => simp [ih, pow_mul]

private def pair (n : ℕ) : ℕ × ℕ :=
  match (Nat.digits 10 n).reverse with
  | [] => (0, 1)
  | b :: ds => (b, ds.prod)

private theorem pair_spec (n : ℕ) : step n = (pair n).1 ^ (pair n).2 := by
  unfold pair step
  cases (Nat.digits 10 n).reverse <;> simp [fold_power]

/-- Repeated squaring with a fixed number of binary digits. -/
private def modPower (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel+1, e =>
    let x := modPower m b fuel (e/2)
    (x*x % m * (if e%2 = 1 then b else 1)) % m

private theorem modPower_spec {m b fuel e : ℕ} (h : e < 2^fuel) : modPower m b fuel e = b^e % m := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [modPower, this]
  | succ fuel ih =>
    rw [pow_succ] at h
    rw [modPower, ih (by omega)]
    have he : e = e/2 + e/2 + e%2 := by omega
    conv_rhs => rw [he, pow_add, pow_add]
    rcases Nat.mod_two_eq_zero_or_one e with hh | hh <;> simp [hh]

/-- Scan the low digits, stopping at the true beginning of the number. -/
private def hasZero : ℕ → ℕ → Bool
  | 0, _ => false
  | w+1, n => n != 0 && (n % 10 == 0 || hasZero w (n/10))

private theorem hasZero_sound {w n : ℕ} (h : hasZero w n = true) : 0 ∈ Nat.digits 10 n := by
  induction w generalizing n with
  | zero => simp [hasZero] at h
  | succ w ih =>
    simp only [hasZero, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h.1]
    rcases h.2 with he | he
    · simp [he]
    · exact .tail _ (ih he)

private def suffixZero (b e : ℕ) : Bool :=
  hasZero 192 (modPower (10^192) b (e.log2 + 1) e)

private theorem suffix_collapse {b e : ℕ} (h : suffixZero b e = true) : step (b^e) = 1 := by
  unfold suffixZero at h
  rw [modPower_spec (by rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) _)] at h
  exact zero_in_suffix (hasZero_sound h)

private def small (b e : ℕ) : Bool := b ≤ 1 || (e ≤ 3 && b^e < 10)

private theorem small_sound {b e : ℕ} (h : small b e = true) : b^e < 10 := by
  simp [small] at h
  rcases h with h | h
  · calc b^e ≤ 1^e := Nat.pow_le_pow_left h e
         _ < 10 := by simp
  · exact h.2

/-- A true result supplies a certified stopping time within the given fuel. -/
private def stops : ℕ → ℕ → ℕ → Bool
  | 0, b, e => small b e
  | k+1, b, e => small b e || suffixZero b e ||
      (e ≤ 86 && let p := pair (b^e); stops k p.1 p.2)

private def Reaches (k n : ℕ) : Prop := ∃ t ≤ k, step^[t] n < 10

private theorem stops_sound {k b e : ℕ} (h : stops k b e = true) : Reaches k (b^e) := by
  induction k generalizing b e with
  | zero => exact ⟨0, le_rfl, small_sound h⟩
  | succ k ih =>
    simp only [stops, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (hs | hz) | ⟨_, ht⟩
    · exact ⟨0, Nat.zero_le _, small_sound hs⟩
    · exact ⟨1, by omega, by simp [suffix_collapse hz]⟩
    · obtain ⟨t, htk, hev⟩ := ih ht
      refine ⟨t+1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, pair_spec (b^e)]
      exact hev


private abbrev modulus : ℕ := 10^192

/-- Along a prime-power direction each new residue costs just one small exponentiation. -/
private def along (p : ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count+1, e, r => test e r && along p test count (e*p) (r^p % modulus)

private theorem along_sound {p : ℕ} {test : ℕ → ℕ → Bool} (b : ℕ) {count e : ℕ}
    (h : along p test count e (b^e % modulus) = true) {i : ℕ} (hi : i < count) :
    test (e*p^i) (b^(e*p^i) % modulus) = true := by
  induction count generalizing i e with
  | zero => omega
  | succ n ih =>
    simp only [along, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have modEq : (b^e % modulus)^p % modulus = (b^(e*p)) % modulus := by
        rw [pow_mul]
        exact (Nat.mod_modEq (b^e) modulus).pow p
      have step := h.2
      rw [modEq] at step
      have heq : e*p^(i+1) = (e*p)*p^i := by rw [pow_succ', Nat.mul_assoc]
      rw [heq]
      exact ih step (by omega)

private def leaf (e r : ℕ) : Bool := e ≤ 86 || hasZero 192 r

private def checkBox (b : ℕ) : Bool :=
  along 2 (along 3 (along 5 (along 7 leaf 7) 8) 12) 17 1 (b % modulus)

private theorem readBox {b : ℕ} (h : checkBox b = true)
    (u : Fin 17) (v : Fin 12) (w : Fin 8) (z : Fin 7) :
    let e := 2^u.val * 3^v.val * 5^w.val * 7^z.val
    leaf e (b^e % modulus) = true := by
  unfold checkBox at h
  have start : along 2 (along 3 (along 5 (along 7 leaf 7) 8) 12) 17 1
      (b^1 % modulus) = true := by simpa using h
  have hu := along_sound b start u.isLt
  simp only [one_mul] at hu
  exact along_sound b (along_sound b (along_sound b hu v.isLt) w.isLt) z.isLt

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem smallTable : ∀ b : Fin 10, ∀ e : Fin 87, stops 3 b.val e.val = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem allBoxes : ∀ b : Fin 10, 2 ≤ b.val → checkBox b.val = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a175402_R2.H2 := by
  intro b u v w z
  let e := 2^u.val * 3^v.val * 5^w.val * 7^z.val
  change Reaches 3 (b.val^e)
  by_cases hb : b.val < 2
  · refine ⟨0, by decide, ?_⟩
    change b.val^e < 10
    calc b.val^e ≤ 1^e := Nat.pow_le_pow_left (by omega) _
         _ < 10 := by simp
  have certified := readBox (allBoxes b (by omega)) u v w z
  change leaf e (b.val^e % modulus) = true at certified
  simp only [leaf, Bool.or_eq_true, decide_eq_true_eq] at certified
  rcases certified with he | hz
  · exact stops_sound (smallTable b ⟨e, by omega⟩)
  · have h : suffixZero b.val e = true := by
      unfold suffixZero
      rwa [modPower_spec (by rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) _)]
    exact ⟨1, by decide, by simp [suffix_collapse h]⟩
