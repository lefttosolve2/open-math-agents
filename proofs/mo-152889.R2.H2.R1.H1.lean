import OMAReductions.R_mo_152889_R2_H2_R1

/-!
# An integral transfer for two ternary forms of discriminant 232

Source: https://mathoverflow.net/questions/152889
Credit: @czm111111

For odd multiples of 3 congruent to 2 or 3 modulo 5, both forms represent
n simultaneously. In particular this deals with the nonsquare classes
modulo 5 of the second hypothesis of the discriminant 232 reduction.

First try ten direct changes of variables in each direction. We check
their domains locally modulo 6 and 5. On any representation left over,
a rotation and its inverse both act integrally. If there is no transfer,
we can repeat this on both images. The trace relation off the rotation
axis then forces divisibility by every power of 5. This argument uses
no bound on the number of representations.
-/

namespace JagyFive

open OMA.S_mo_152889

/-- Two neighbouring values in S with sum equal to -2/5 of the given
value force every element of S to vanish. -/
lemma trace_descent (S : ℤ → Prop)
    (step : ∀ a, S a → ∃ b c, S b ∧ S c ∧ 5 * (b + c) = -2 * a)
    (a : ℤ) (ha : S a) : a = 0 := by
  have powers (k : ℕ) : ∀ u, S u → (5 : ℤ) ^ k ∣ u := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro u hu
      obtain ⟨b, c, hb, hc, h⟩ := step u hu
      have ht := dvd_add (ih u hu) (dvd_mul_of_dvd_right (dvd_add (ih b hb) (ih c hc)) (2 : ℤ))
      rw [pow_succ', show u = 5 * (u + 2 * (b + c)) by omega]
      exact mul_dvd_mul_left (5 : ℤ) ht
  by_contra h
  have le := Int.natAbs_le_of_dvd_ne_zero (powers a.natAbs a ha) h
  rw [Int.natAbs_pow] at le
  exact Nat.lt_two_pow_self.not_ge
    ((Nat.pow_le_pow_left (show 2 ≤ (5 : ℤ).natAbs from by decide) _).trans le)

/-- A linear functional off the axis vanishes on every representation
if the two neighbours exist throughout that level set. -/
lemma vanish (Q F : ℤ → ℤ → ℤ → ℤ) (n : ℤ)
    (step : ∀ x y z, Q x y z = n →
      ∃ a b c d e f, Q a b c = n ∧ Q d e f = n ∧
        5 * (F a b c + F d e f) = -2 * F x y z)
    (x y z : ℤ) (h : Q x y z = n) : F x y z = 0 := by
  refine trace_descent (fun u => ∃ i j k, Q i j k = n ∧ F i j k = u) ?_ _ ⟨x,y,z,h,rfl⟩
  rintro _ ⟨i,j,k,hijk,rfl⟩
  obtain ⟨a,b,c,d,e,f,habc,hdef,hs⟩ := step i j k hijk
  exact ⟨_, _, ⟨a,b,c,habc,rfl⟩, ⟨d,e,f,hdef,rfl⟩, hs⟩

/-- Clear the common denominator of an integral image. -/
lemma image_of_scaled (Q : ℤ → ℤ → ℤ → ℤ) (m : ℤ) (hm : m ≠ 0)
    (scale : ∀ u v w, Q (m*u) (m*v) (m*w) = m^2 * Q u v w)
    (n a b c : ℤ) (h : Q a b c = m^2 * n)
    (ha : m ∣ a) (hb : m ∣ b) (hc : m ∣ c) : n ∈ Rep Q := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  obtain ⟨w, rfl⟩ := hc
  rw [scale] at h
  exact ⟨u, v, w, mul_left_cancel₀ (pow_ne_zero _ hm) h⟩

lemma scale₁ (m x y z : ℤ) : Q₁ (m*x) (m*y) (m*z) = m^2 * Q₁ x y z := by
  unfold Q₁
  ring

lemma scale₂ (m x y z : ℤ) : Q₂ (m*x) (m*y) (m*z) = m^2 * Q₂ x y z := by
  unfold Q₂
  ring

lemma residue (x m : ℤ) (hm : 0 < m) : x % m ∈ Finset.Ico 0 m := by
  exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩

/- Local domain tests for Q₁. The last clause records the possible
denominator-15 and denominator-30 transfers or the exceptional line. -/
lemma tableA6 :
    ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, ∀ z ∈ Finset.Ico (0 : ℤ) 6,
    Q₁ x y z % 6 = 3 →
    2 ∣ (x + y + z) ∨ 2 ∣ y ∨ 3 ∣ (x + y + 2*z) ∨ 6 ∣ (3*x + 2*y + z) ∨
    (2 ∣ (5*x + z) ∧ ¬ 2 ∣ y ∧
      (3 ∣ (x + 3*y + z) ∨ (3 ∣ (x + 4*y + 13*z) ∧ 6 ∣ (x + 22*y + 25*z)))) := by
  decide +kernel

lemma tableA5 :
    ∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, ∀ z ∈ Finset.Ico (0 : ℤ) 5,
    (Q₁ x y z % 5 = 2 ∨ Q₁ x y z % 5 = 3) →
    5 ∣ (x + 4*z) ∨ 5 ∣ y ∨ 5 ∣ (5*x + z) ∨
    ((5 ∣ (x + 3*y + z) ∨ (5 ∣ (x + 2*y) ∧ 5 ∣ (y - z))) ∧
      (5 ∣ (x + 4*y + 13*z) ∨ 5 ∣ (x + 22*y + 25*z))) := by
  decide +kernel

lemma modA (x y z m : ℤ) :
    Q₁ (x % m) (y % m) (z % m) ≡ Q₁ x y z [ZMOD m] := by
  unfold Q₁
  have hx := Int.mod_modEq x m
  have hy := Int.mod_modEq y m
  have hz := Int.mod_modEq z m
  gcongr

set_option maxHeartbeats 2400000 in
lemma exceptionalA (x y z : ℤ) (h₆ : Q₁ x y z % 6 = 3)
    (h₅ : Q₁ x y z % 5 = 2 ∨ Q₁ x y z % 5 = 3)
    (hne : Q₁ x y z ∉ Rep Q₂) : ¬ 2 ∣ y ∧ 5 ∣ (x + 2*y) ∧ 5 ∣ (y - z) := by
  have t₆ := tableA6 _ (residue x 6 (by decide)) _ (residue y 6 (by decide))
    _ (residue z 6 (by decide)) (Eq.trans (modA x y z 6) h₆)
  have t₅ := tableA5 _ (residue x 5 (by decide)) _ (residue y 5 (by decide))
    _ (residue z 5 (by decide)) (by rw [show Q₁ (x%5) (y%5) (z%5) % 5 = _ from modA x y z 5]; exact h₅)
  have fail0 : ¬ 2 ∣ (x + y + z) := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 2 (by decide) (scale₂ _) _ (x + y + 3*z) (x - y - z) (-x - y + z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail1 : ¬ 2 ∣ y := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 2 (by decide) (scale₂ _) _ (2*x + y) (-y + 2*z) (-y - 2*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail2 : ¬ 3 ∣ (x + y + 2*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 3 (by decide) (scale₂ _) _ (x + y - 4*z) (-2*x - 2*y - z) (2*x - y + z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail3 : ¬ 6 ∣ (3*x + 2*y + z) := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 6 (by decide) (scale₂ _) _ (3*x - 2*y - 7*z) (3*x + 4*y + 5*z) (-3*x + 2*y - 5*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail4 : ¬ 5 ∣ (x + 4*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 5 (by decide) (scale₂ _) _ (x + 5*y + 4*z) (x - 6*z) (-4*x - z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail5 : ¬ 5 ∣ y := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 5 (by decide) (scale₂ _) _ (5*x - y) (3*y + 5*z) (2*y - 5*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail6 : ¬ 10 ∣ (5*x + z) := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 10 (by decide) (scale₂ _) _ (5*x + 10*y - z) (-5*x + 9*z) (-5*x - 11*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail7 : ¬ 15 ∣ (x + 3*y + z) := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 15 (by decide) (scale₂ _) _ (16*x + 3*y + z) (-3*x - 9*y + 12*z) (-2*x - 6*y - 17*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail8 : ¬ 15 ∣ (x + 4*y + 13*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 15 (by decide) (scale₂ _) _ (4*x + 16*y + 7*z) (10*x - 5*y - 5*z) (-7*x + 2*y - 16*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail9 : ¬ 30 ∣ (x + 22*y + 25*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₂ 30 (by decide) (scale₂ _) _ (11*x + 32*y + 5*z) (5*x - 10*y + 35*z) (-23*x + 4*y - 5*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  rcases t₆ with h | h | h | h | ⟨hpar, hp, hc⟩
  · exact (fail0 (by omega)).elim
  · exact (fail1 (by omega)).elim
  · exact (fail2 (by omega)).elim
  · exact (fail3 (by omega)).elim
  rcases t₅ with h | h | h | ⟨hfirst, hsecond⟩
  · exact (fail4 (by omega)).elim
  · exact (fail5 (by omega)).elim
  · exact (fail6 (by omega)).elim
  rcases hc with h | ⟨h, h'⟩
  · rcases hfirst with hh | ⟨h₁,h₂⟩
    · exact (fail7 (by omega)).elim
    · exact ⟨by omega, by omega, by omega⟩
  · rcases hsecond with hh | hh
    · exact (fail8 (by omega)).elim
    · exact (fail9 (by omega)).elim

/- Local domain tests for Q₂. The last clause records the possible
denominator-15 and denominator-30 transfers or the exceptional line. -/
lemma tableB6 :
    ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, ∀ z ∈ Finset.Ico (0 : ℤ) 6,
    Q₂ x y z % 6 = 3 →
    2 ∣ (y + z) ∨ 2 ∣ (x + z) ∨ 3 ∣ (x + 2*y) ∨ 6 ∣ (3*x + 3*y + 2*z) ∨
    (2 ∣ (x + 5*y + 6*z) ∧ 2 ∣ (x - y) ∧
      (3 ∣ (x + 13*y + 12*z) ∨ (3 ∣ (x + 6*y + 11*z) ∧ 6 ∣ (x + 3*y + 20*z)))) := by
  decide +kernel

lemma tableB5 :
    ∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, ∀ z ∈ Finset.Ico (0 : ℤ) 5,
    (Q₂ x y z % 5 = 2 ∨ Q₂ x y z % 5 = 3) →
    5 ∣ (y + z) ∨ 5 ∣ (y + 4*z) ∨ 5 ∣ (x + 5*y + 6*z) ∨
    ((5 ∣ (x + 13*y + 12*z) ∨ (5 ∣ (3*x - y) ∧ 5 ∣ (x - z))) ∧
      (5 ∣ (x + 6*y + 11*z) ∨ 5 ∣ (x + 3*y + 20*z))) := by
  decide +kernel

lemma modB (x y z m : ℤ) :
    Q₂ (x % m) (y % m) (z % m) ≡ Q₂ x y z [ZMOD m] := by
  unfold Q₂
  have hx := Int.mod_modEq x m
  have hy := Int.mod_modEq y m
  have hz := Int.mod_modEq z m
  gcongr

set_option maxHeartbeats 2400000 in
lemma exceptionalB (x y z : ℤ) (h₆ : Q₂ x y z % 6 = 3)
    (h₅ : Q₂ x y z % 5 = 2 ∨ Q₂ x y z % 5 = 3)
    (hne : Q₂ x y z ∉ Rep Q₁) : 2 ∣ (x - y) ∧ 5 ∣ (3*x - y) ∧ 5 ∣ (x - z) := by
  have t₆ := tableB6 _ (residue x 6 (by decide)) _ (residue y 6 (by decide))
    _ (residue z 6 (by decide)) (Eq.trans (modB x y z 6) h₆)
  have t₅ := tableB5 _ (residue x 5 (by decide)) _ (residue y 5 (by decide))
    _ (residue z 5 (by decide)) (by rw [show Q₂ (x%5) (y%5) (z%5) % 5 = _ from modB x y z 5]; exact h₅)
  have fail0 : ¬ 2 ∣ (y + z) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 2 (by decide) (scale₁ _) _ (2*x + y + z) (-2*y - 2*z) (y - z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail1 : ¬ 2 ∣ (x + z) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 2 (by decide) (scale₁ _) _ (x + 2*y - z) (-2*y - 2*z) (x + z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail2 : ¬ 3 ∣ (x + 2*y) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 3 (by decide) (scale₁ _) _ (x - y + 3*z) (-3*y - 3*z) (-2*x - y)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail3 : ¬ 6 ∣ (3*x + 3*y + 2*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 6 (by decide) (scale₁ _) _ (3*x - 3*y + 4*z) (6*y + 6*z) (3*x + 3*y - 2*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail4 : ¬ 5 ∣ (y + z) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 5 (by decide) (scale₁ _) _ (5*x + y + z) (5*y + 5*z) (2*y - 3*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail5 : ¬ 5 ∣ (y + 4*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 5 (by decide) (scale₁ _) _ (y - 6*z) (5*x + 3*y + 2*z) (-4*y - z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail6 : ¬ 10 ∣ (x + 5*y + 6*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 10 (by decide) (scale₁ _) _ (7*x - 5*y + 2*z) (6*x + 10*y - 4*z) (-3*x - 5*y - 8*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail7 : ¬ 15 ∣ (x + 13*y + 12*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 15 (by decide) (scale₁ _) _ (6*x + 18*y - 3*z) (5*x - 10*y - 15*z) (7*x + y + 9*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail8 : ¬ 15 ∣ (x + 6*y + 11*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 15 (by decide) (scale₁ _) _ (x - 9*y - 19*z) (9*x - 6*y + 9*z) (7*x + 12*y + 2*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  have fail9 : ¬ 30 ∣ (x + 3*y + 20*z) := by
    intro h
    apply hne
    exact image_of_scaled Q₁ 30 (by decide) (scale₁ _) _ (11*x - 27*y - 20*z) (-6*x + 12*y - 30*z) (17*x + 21*y + 10*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  rcases t₆ with h | h | h | h | ⟨hpar, hp, hc⟩
  · exact (fail0 (by omega)).elim
  · exact (fail1 (by omega)).elim
  · exact (fail2 (by omega)).elim
  · exact (fail3 (by omega)).elim
  rcases t₅ with h | h | h | ⟨hfirst, hsecond⟩
  · exact (fail4 (by omega)).elim
  · exact (fail5 (by omega)).elim
  · exact (fail6 (by omega)).elim
  rcases hc with h | ⟨h, h'⟩
  · rcases hfirst with hh | ⟨h₁,h₂⟩
    · exact (fail7 (by omega)).elim
    · exact ⟨by omega, by omega, by omega⟩
  · rcases hsecond with hh | hh
    · exact (fail8 (by omega)).elim
    · exact (fail9 (by omega)).elim

/-- Forward direction. On the exceptional line both matrices below are
integral after division by 5. The linear functional 2x + 9y vanishes
on their common axis, and cannot be zero when y is odd. -/
lemma forward (n : ℤ) (h₆ : n % 6 = 3) (h₅ : n % 5 = 2 ∨ n % 5 = 3)
    (ha : n ∈ Rep Q₁) : n ∈ Rep Q₂ := by
  by_contra hne
  obtain ⟨i,j,k,hijk⟩ := ha
  have exc (x y z : ℤ) (h : Q₁ x y z = n) :=
    exceptionalA x y z (by rw [h]; exact h₆) (by rw [h]; exact h₅) (by rw [h]; exact hne)
  have odd := (exc i j k hijk).1
  have zero : 2*i + 9*j = 0 := by
    refine vanish Q₁ (fun x y _ => 2*x + 9*y) n ?_ i j k hijk
    intro x y z h
    obtain ⟨_,hx,hy⟩ := exc x y z h
    obtain ⟨a,ha⟩ : 5 ∣ 4*x + 3*y + 5*z := by omega
    obtain ⟨b,hb⟩ : 5 ∣ -3*x - y + 5*z := by omega
    obtain ⟨c,hc⟩ : 5 ∣ x - 3*y := by omega
    obtain ⟨d,hd⟩ : 5 ∣ 3*x - 3*y + 4*z := by omega
    obtain ⟨e,he⟩ : 5 ∣ x - y - 7*z := by omega
    obtain ⟨f,hf⟩ : 5 ∣ 2*x + 3*y + z := by omega
    refine ⟨a,b,c,d,e,f,?_,?_,?_⟩
    · apply mul_left_cancel₀ (show (5 : ℤ)^2 ≠ 0 by decide)
      rw [← scale₁, ← ha, ← hb, ← hc, ← h]
      unfold Q₁
      ring
    · apply mul_left_cancel₀ (show (5 : ℤ)^2 ≠ 0 by decide)
      rw [← scale₁, ← hd, ← he, ← hf, ← h]
      unfold Q₁
      ring
    · omega
  omega

/-- The reverse rotation has axis (4,2,-1). Every vector on it has
value 87 z², represented by Q₁ at (2z,0,3z). -/
lemma backward (n : ℤ) (h₆ : n % 6 = 3) (h₅ : n % 5 = 2 ∨ n % 5 = 3)
    (hb : n ∈ Rep Q₂) : n ∈ Rep Q₁ := by
  by_contra hne
  obtain ⟨i,j,k,hijk⟩ := hb
  have plane (u v : ℤ) : u*(i - 2*j) + v*(j + 2*k) = 0 := by
    refine vanish Q₂ (fun x y z => u*(x - 2*y) + v*(y + 2*z)) n ?_ i j k hijk
    intro x y z h
    obtain ⟨hp,hx,hy⟩ :=
      exceptionalB x y z (by rw [h]; exact h₆) (by rw [h]; exact h₅) (by rw [h]; exact hne)
    obtain ⟨a,ha⟩ : 10 ∣ 7*x + 11*y + 10*z := by omega
    obtain ⟨b,hb⟩ : 10 ∣ 3*x - y - 10*z := by omega
    obtain ⟨c,hc⟩ : 10 ∣ -5*x + 5*y := by omega
    obtain ⟨d,hd⟩ : 10 ∣ 5*x + 5*y - 10*z := by omega
    obtain ⟨e,he⟩ : 10 ∣ 5*x + 5*y + 10*z := by omega
    obtain ⟨f,hf⟩ : 10 ∣ x - 9*y - 4*z := by omega
    refine ⟨a,b,c,d,e,f,?_,?_,?_⟩
    · apply mul_left_cancel₀ (show (10 : ℤ)^2 ≠ 0 by decide)
      rw [← scale₂, ← ha, ← hb, ← hc, ← h]
      unfold Q₂
      ring
    · apply mul_left_cancel₀ (show (10 : ℤ)^2 ≠ 0 by decide)
      rw [← scale₂, ← hd, ← he, ← hf, ← h]
      unfold Q₂
      ring
    · have s : 5 * ((a - 2*b) + (d - 2*e)) = -2 * (x - 2*y) := by omega
      have t : 5 * ((b + 2*c) + (e + 2*f)) = -2 * (y + 2*z) := by omega
      linear_combination u*s + v*t
  have h₁ := plane 1 0
  have h₂ := plane 0 1
  apply hne
  refine ⟨2*k, 0, 3*k, ?_⟩
  rw [← hijk, show i = -4*k by omega, show j = -2*k by omega]
  unfold Q₁ Q₂
  ring

end JagyFive

theorem OMA.solution : OMA.R_mo_152889_R2_H2_R1.H1 := by
  intro n h₆ h₅
  exact ⟨JagyFive.forward n h₆ h₅, JagyFive.backward n h₆ h₅⟩
