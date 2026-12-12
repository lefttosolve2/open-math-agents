import OMAReductions.R_mo_152889_R2_H2_R1

/-!
# A two-way transfer on all multiples of 25

Source: https://mathoverflow.net/questions/152889
Credit: @czm111111

Each nonsingular conic Q = 0 over the field with five elements has
six projective points. Two lines admit a direct denominator-5 map.
For the others we use the stronger divisibility of the value by 25
to obtain the integrality conditions for denominator-25 maps.
The two finite certificates check every lift, including imprimitive
vectors. The changes of variables themselves work over the integers.
-/

namespace JagyTwentyFive

open OMA.S_mo_152889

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

lemma residue (x : ℤ) : x % 25 ∈ Finset.Ico (0 : ℤ) 25 := by
  exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

/- Each linear divisibility condition makes the corresponding
change of variables integral. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
lemma coverA :
    ∀ x ∈ Finset.Ico (0 : ℤ) 25, ∀ y ∈ Finset.Ico (0 : ℤ) 25, ∀ z ∈ Finset.Ico (0 : ℤ) 25,
    25 ∣ Q₁ x y z →
    5 ∣ (x + 4*z) ∨ 5 ∣ y ∨ 25 ∣ (x + 13*y + z) ∨
    25 ∣ (x + 19*y + 3*z) ∨ 25 ∣ (x + 17*y + 15*z) ∨ 25 ∣ (5*x + z) := by
  decide +kernel

set_option maxHeartbeats 900000 in
lemma transferA (x y z : ℤ) (h : 25 ∣ Q₁ x y z) :
    Q₁ x y z ∈ Rep Q₂ := by
  have eq : Q₁ (x % 25) (y % 25) (z % 25) ≡ Q₁ x y z [ZMOD 25] := by
    unfold Q₁
    have hx := Int.mod_modEq x 25
    have hy := Int.mod_modEq y 25
    have hz := Int.mod_modEq z 25
    gcongr
  rcases coverA _ (residue x) _ (residue y) _ (residue z) (eq.dvd_iff.mpr h)
    with h₁ | h₂ | h₃ | h₄ | h₅ | h₆
  · exact image_of_scaled Q₂ 5 (by decide) (scale₂ _) _ (x + 5*y + 4*z) (x - 6*z) (-4*x - z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₂ 5 (by decide) (scale₂ _) _ (5*x - y) (3*y + 5*z) (2*y - 5*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₂ 25 (by decide) (scale₂ _) _ (14*x + 7*y + 39*z) (5*x + 15*y - 20*z) (-17*x + 4*y + 8*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₂ 25 (by decide) (scale₂ _) _ (16*x + 4*y - 27*z) (-9*x - 21*y - 2*z) (-14*x + 9*y - 17*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₂ 25 (by decide) (scale₂ _) _ (23*x + 16*y + 20*z) (-4*x - 18*y + 15*z) (-11*x + 13*y + 10*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₂ 25 (by decide) (scale₂ _) _ (5*x - 25*y + 6*z) (-15*x - 28*z) (-10*x + 23*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/- Each linear divisibility condition makes the corresponding
change of variables integral. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
lemma coverB :
    ∀ x ∈ Finset.Ico (0 : ℤ) 25, ∀ y ∈ Finset.Ico (0 : ℤ) 25, ∀ z ∈ Finset.Ico (0 : ℤ) 25,
    25 ∣ Q₂ x y z →
    5 ∣ (y + z) ∨ 5 ∣ (y + 4*z) ∨ 25 ∣ (x + 10*y + 11*z) ∨
    25 ∣ (x + 16*y + 6*z) ∨ 25 ∣ (x + 8*y + 5*z) ∨ 25 ∣ (x + 3*y + 12*z) := by
  decide +kernel

set_option maxHeartbeats 900000 in
lemma transferB (x y z : ℤ) (h : 25 ∣ Q₂ x y z) :
    Q₂ x y z ∈ Rep Q₁ := by
  have eq : Q₂ (x % 25) (y % 25) (z % 25) ≡ Q₂ x y z [ZMOD 25] := by
    unfold Q₂
    have hx := Int.mod_modEq x 25
    have hy := Int.mod_modEq y 25
    have hz := Int.mod_modEq z 25
    gcongr
  rcases coverB _ (residue x) _ (residue y) _ (residue z) (eq.dvd_iff.mpr h)
    with h₁ | h₂ | h₃ | h₄ | h₅ | h₆
  · exact image_of_scaled Q₁ 5 (by decide) (scale₁ _) _ (5*x + y + z) (5*y + 5*z) (2*y - 3*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₁ 5 (by decide) (scale₁ _) _ (y - 6*z) (5*x + 3*y + 2*z) (-4*y - z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₁ 25 (by decide) (scale₁ _) _ (3*x + 5*y + 33*z) (-16*x + 15*y - z) (-12*x - 20*y - 7*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₁ 25 (by decide) (scale₁ _) _ (3*x - 2*y - 32*z) (19*x + 29*y + 14*z) (-12*x + 8*y + 3*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₁ 25 (by decide) (scale₁ _) _ (6*x + 23*y + 30*z) (23*x + 9*y - 10*z) (x - 17*y + 5*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact image_of_scaled Q₁ 25 (by decide) (scale₁ _) _ (24*x + 22*y + 13*z) (-4*x + 13*y - 23*z) (3*x - 16*y - 14*z)
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

end JagyTwentyFive

theorem OMA.solution : OMA.R_mo_152889_R2_H2_R1.H2 := by
  intro n hn
  constructor
  · rintro ⟨x,y,z,rfl⟩
    exact JagyTwentyFive.transferA x y z hn
  · rintro ⟨x,y,z,rfl⟩
    exact JagyTwentyFive.transferB x y z hn
