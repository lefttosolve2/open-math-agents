import OMAStatements.S_mo_181495
import Mathlib

/-!
# mo-181495: a prime p ≡ 1 (mod 4) is a sum of two squares in exactly 8 ways

Existence comes from `Nat.Prime.sq_add_sq`. For uniqueness, if a²+b² = c²+d² = p then
p divides (ad−bc)(ad+bc); combined with (ac+bd)² + (ad−bc)² = p² this pins (c, d) to one of
the 8 sign/swap images of (a, b), which are distinct since a, b > 0 and a ≠ b.
-/

theorem OMA.aux181495 (A B c d P : ℤ) (hP : 0 < P) (h1 : A ^ 2 + B ^ 2 = P)
    (h2 : c ^ 2 + d ^ 2 = P) (hdvd : P ∣ A * d - B * c) :
    (c = A ∧ d = B) ∨ (c = -A ∧ d = -B) ∨ (c = -B ∧ d = A) ∨ (c = B ∧ d = -A) := by
  obtain ⟨k, hk⟩ := hdvd
  have hP0 : P ≠ 0 := hP.ne'
  have z : ∀ x : ℤ, x * P = 0 → x = 0 := fun x hx => (mul_eq_zero.mp hx).resolve_right hP0
  have hid : (A * c + B * d) ^ 2 + (A * d - B * c) ^ 2 = P ^ 2 := by
    have : (A * c + B * d) ^ 2 + (A * d - B * c) ^ 2 = (A ^ 2 + B ^ 2) * (c ^ 2 + d ^ 2) := by ring
    rw [this, h1, h2]; ring
  rw [hk] at hid
  have hk2 : k ^ 2 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have : P ^ 2 * 1 < P ^ 2 * k ^ 2 := mul_lt_mul_of_pos_left hcon (by positivity)
    nlinarith [sq_nonneg (A * c + B * d)]
  have hk1 : -1 ≤ k := by nlinarith
  have hk3 : k ≤ 1 := by nlinarith
  interval_cases k
  · have hs0 : (A * c + B * d) ^ 2 = 0 := by linear_combination hid
    have hs : A * c + B * d = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hs0
    have e1 := z (d + A) (by linear_combination d * hk + c * hs - A * h2)
    have e2 := z (c - B) (by linear_combination c * hk - d * hs + B * h2)
    right; right; right; constructor <;> linarith
  · have hsq : (A * c + B * d - P) * (A * c + B * d + P) = 0 := by linear_combination hid
    rcases mul_eq_zero.mp hsq with hsP | hsN
    · have e1 := z (c - A) (by linear_combination (-c) * hsP - d * hk + A * h2)
      have e2 := z (d - B) (by linear_combination (-d) * hsP + c * hk + B * h2)
      left; constructor <;> linarith
    · have e1 := z (c + A) (by linear_combination c * hsN + d * hk - A * h2)
      have e2 := z (d + B) (by linear_combination d * hsN - c * hk - B * h2)
      right; left; constructor <;> linarith
  · have hs0 : (A * c + B * d) ^ 2 = 0 := by linear_combination hid
    have hs : A * c + B * d = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hs0
    have e1 := z (d - A) (by linear_combination (-d) * hk - c * hs + A * h2)
    have e2 := z (c + B) (by linear_combination (-c) * hk + d * hs - B * h2)
    right; right; left; constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_181495.main := by
  intro p hp hp4
  haveI := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      have hb2 : b ^ 2 = p := by simpa using hab
      rcases hp.eq_one_or_self_of_dvd b ⟨b, by rw [← hb2]; ring⟩ with h | h
      · subst h; have := hp.two_le; simp at hb2; omega
      · rw [h] at hb2; nlinarith [hp.two_le]
    · exact h0
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      have ha2 : a ^ 2 = p := by simpa using hab
      rcases hp.eq_one_or_self_of_dvd a ⟨a, by rw [← ha2]; ring⟩ with h | h
      · subst h; have := hp.two_le; simp at ha2; omega
      · rw [h] at ha2; nlinarith [hp.two_le]
    · exact h0
  have hne : a ≠ b := by
    intro h; subst h
    generalize a ^ 2 = t at hab
    omega
  set A : ℤ := (a : ℤ) with hAdef
  set B : ℤ := (b : ℤ) with hBdef
  have hA : 0 < A := by omega
  have hB : 0 < B := by omega
  have hAB : A ≠ B := by omega
  have hP : (p : ℤ) = A ^ 2 + B ^ 2 := by rw [hAdef, hBdef]; exact_mod_cast hab.symm
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hset : {x : ℤ × ℤ | x.1 ^ 2 + x.2 ^ 2 = (p : ℤ)} =
      {(A, B), (-A, -B), (-B, A), (B, -A), (A, -B), (-A, B), (B, A), (-B, -A)} := by
    ext ⟨c, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have hdvd : (p : ℤ) ∣ (A * d - B * c) * (A * d + B * c) :=
        ⟨A ^ 2 - c ^ 2, by linear_combination A ^ 2 * h + c ^ 2 * hP⟩
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h1 | h1
      · rcases OMA.aux181495 A B c d p hp0 hP.symm h h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          omega
      · have h1' : (p : ℤ) ∣ A * (-d) - B * c := by
          have : A * (-d) - B * c = -(A * d + B * c) := by ring
          rw [this]; exact dvd_neg.mpr h1
        rcases OMA.aux181495 A B c (-d) p hp0 hP.symm (by rw [neg_sq]; exact h) h1' with
          ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> linear_combination (-1 : ℤ) * hP
  rw [hset]
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_singleton]
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
  all_goals omega
