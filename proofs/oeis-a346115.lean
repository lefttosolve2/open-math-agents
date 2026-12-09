import OMAStatements.S_oeis_a346115

namespace OMA.S_oeis_a346115

private def bound : ℕ := 15697403475

private def representations : Finset (ℕ × ℕ) :=
  {(13780596525, 86700), (13195420077, 92208), (11468350875, 103530),
   (10710751443, 107124), (9221086875, 112710), (4878327597, 122148)}

private def expected (y : ℕ) : Bool :=
  decide (y = 86700 ∨ y = 92208 ∨ y = 103530 ∨
    y = 107124 ∨ y = 112710 ∨ y = 122148)

private def bit (mask index : ℕ) : Bool := (mask / 2 ^ index) % 2 == 1

private structure Sieve where
  modulus : ℕ
  squares : ℕ
  permitted : ℕ

private def passes (s : Sieve) (y : ℕ) : Bool :=
  bit s.permitted (y % s.modulus)

private def residue (m y : ℕ) : ℕ :=
  (bound ^ 2 % m + (m - y ^ 4 % m)) % m

private def Certified (s : Sieve) : Prop :=
  0 < s.modulus ∧
  (∀ x : Fin s.modulus, bit s.squares (x.val ^ 2 % s.modulus) = true) ∧
  (∀ y : Fin s.modulus, bit s.squares (residue s.modulus y.val) = true →
    bit s.permitted y.val = true)

private instance (s : Sieve) : Decidable (Certified s) := by
  unfold Certified
  infer_instance

private theorem passes_of_solution {s : Sieve} (h : Certified s) {x y : ℕ}
    (heq : x ^ 2 + y ^ 4 = bound ^ 2) : passes s y = true := by
  let m := s.modulus
  let rx : Fin m := ⟨x % m, Nat.mod_lt x h.1⟩
  let ry : Fin m := ⟨y % m, Nat.mod_lt y h.1⟩
  have hsum : (x ^ 2 % m + y ^ 4 % m) % m = bound ^ 2 % m := by
    rw [← Nat.add_mod, heq]
  have hres : x ^ 2 % m = residue m y := by
    unfold residue
    calc
      x ^ 2 % m = (x ^ 2 % m + y ^ 4 % m + (m - y ^ 4 % m)) % m := by
        rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.mod_lt _ h.1).le,
          Nat.add_mod_right, Nat.mod_mod]
      _ = ((x ^ 2 % m + y ^ 4 % m) % m + (m - y ^ 4 % m)) % m :=
        (Nat.mod_add_mod _ _ _).symm
      _ = _ := by rw [hsum]
  have hbit := h.2.1 rx
  change bit s.squares ((x % m) ^ 2 % m) = true at hbit
  rw [← Nat.pow_mod, hres] at hbit
  have hry : residue m y = residue m (y % m) := by
    unfold residue
    conv_lhs => rw [Nat.pow_mod y 4 m]
  exact h.2.2 ry (hry ▸ hbit)

private def firstSieve : Sieve := ⟨48, 77343031827, 4467856773185⟩

private def sieves : List Sieve :=
  [⟨41, 1870503675703, 1310605808179⟩,
   ⟨77, 3709318360636061764115, 53499604955438856473269⟩,
   ⟨89, 526807005835216593886842679, 204653150594450103776070229⟩,
   ⟨101, 1550432784880709368503235994227, 1389796621245294728972820370531⟩,
   ⟨109, 473022961816146413042658758988475, 484006958696482281897657051393787⟩,
   ⟨67, 61808106872519771731, 59789278589110180813⟩,
   ⟨59, 156326468341437115, 323470329195580387⟩,
   ⟨37, 96068509339, 80489901907⟩,
   ⟨47, 4626135339999, 138766302882943⟩,
   ⟨31, 303908791, 1672107463⟩,
   ⟨43, 3678700564051, 7222970407063⟩,
   ⟨61, 1662926210933060155, 32069996540453761⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem firstCertified : Certified firstSieve := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem certified_of_mem {s : Sieve} (hs : s ∈ sieves) : Certified s := by
  simp only [sieves, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem firstPermitted :
    ∀ r : Fin 48, bit firstSieve.permitted r.val = true → r.val % 6 = 0 := by
  decide +kernel

private theorem six_dvd {x y : ℕ} (heq : x ^ 2 + y ^ 4 = bound ^ 2) : 6 ∣ y := by
  have hfirst := passes_of_solution firstCertified heq
  have hrem := firstPermitted ⟨y % 48, Nat.mod_lt _ (by decide)⟩ hfirst
  rw [Nat.mod_mod_of_dvd y (by decide : 6 ∣ 48)] at hrem
  exact Nat.dvd_iff_mod_eq_zero.mpr hrem

private def good (i : ℕ) : Bool :=
  let y := 6 * i
  if y = 0 ∨ bound ≤ y ^ 2 then true
  else !(sieves.all fun sieve => passes sieve y) || expected y

private def audit (start : ℕ) : ℕ → Bool
  | 0 => good start
  | n + 1 => audit start n && audit (start + 2 ^ n) n

private theorem audit_sound {start count i : ℕ} (h : audit start count = true)
    (hlo : start ≤ i) (hhi : i < start + 2 ^ count) : good i = true := by
  induction count generalizing start with
  | zero =>
    have heq : start = i := by norm_num at hhi; omega
    subst i
    exact h
  | succ n ih =>
    simp only [audit, Bool.and_eq_true] at h
    rw [pow_succ] at hhi
    by_cases hleft : i < start + 2 ^ n
    · exact ih h.1 hlo hleft
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem audit_first : audit 0 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem audit_second : audit 8192 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem audit_third : audit 16384 13 = true := by decide +kernel

private theorem audit_complete {i : ℕ} (hi : i < 24576) : good i = true := by
  by_cases h₁ : i < 8192
  · exact audit_sound audit_first (Nat.zero_le _) h₁
  by_cases h₂ : i < 16384
  · exact audit_sound audit_second (by omega) h₂
  · exact audit_sound audit_third (by omega) hi

private theorem expected_correct {x y : ℕ} (hy : expected y = true)
    (heq : x ^ 2 + y ^ 4 = bound ^ 2) : (x, y) ∈ representations := by
  have hcases := of_decide_eq_true hy
  simp only [representations, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have unique_x {u : ℕ} (hu : u ^ 2 + y ^ 4 = bound ^ 2) : x = u :=
    Nat.pow_left_inj (by decide : 2 ≠ 0) |>.mp (by omega)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨unique_x (by norm_num [bound]), rfl⟩
  · exact Or.inr (Or.inl ⟨unique_x (by norm_num [bound]), rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨unique_x (by norm_num [bound]), rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨unique_x (by norm_num [bound]), rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨unique_x (by norm_num [bound]), rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨unique_x (by norm_num [bound]), rfl⟩))))

private theorem valid_iff (p : ℕ × ℕ) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 4 = bound ^ 2 ↔
      p ∈ representations := by
  obtain ⟨x, y⟩ := p
  change (0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 4 = bound ^ 2) ↔ (x, y) ∈ representations
  constructor
  · rintro ⟨hx, hy, heq⟩
    have hxp : 0 < x ^ 2 := pow_pos hx _
    have hy4 : y ^ 4 < bound ^ 2 := by omega
    have hy2 : y ^ 2 < bound := by
      by_contra! h
      have hh : bound ^ 2 ≤ (y ^ 2) ^ 2 := Nat.pow_le_pow_left h _
      rw [← pow_mul] at hh
      exact (not_lt_of_ge hh) hy4
    have hyBound : y < 131072 := by
      by_contra! h
      have hh := Nat.pow_le_pow_left h 2
      have hnum : bound ≤ 131072 ^ 2 := by norm_num [bound]
      exact (not_le_of_gt hy2) (hnum.trans hh)
    obtain ⟨i, rfl⟩ := six_dvd heq
    have hgood := audit_complete (i := i) (by omega)
    have hpasses : (sieves.all fun s => passes s (6 * i)) = true := by
      apply List.all_eq_true.mpr
      intro s hs
      exact passes_of_solution (certified_of_mem hs) heq
    have hw : expected (6 * i) = true := by
      simpa only [good, if_neg (show ¬ (6 * i = 0 ∨ bound ≤ (6 * i) ^ 2) by omega),
        hpasses, Bool.not_true, Bool.false_or] using hgood
    exact expected_correct hw heq
  · intro h
    simp only [representations, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num [bound]

end OMA.S_oeis_a346115

open OMA.S_oeis_a346115 in
theorem OMA.solution : type_of% @OMA.S_oeis_a346115.main := by
  refine ⟨bound, by norm_num [bound], le_rfl, ?_⟩
  have hset :
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 4 = bound ^ 2} =
        (representations : Set (ℕ × ℕ)) := Set.ext valid_iff
  rw [hset, Set.ncard_coe_finset]
  decide +kernel
