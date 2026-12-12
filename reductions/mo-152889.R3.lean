import OMAStatements.S_mo_152889

/-!
Both discriminant-232 lattices split into two index-29 sublattices on the
zero locus modulo 29. After dividing the norm by 29, all four sublattices
have the same integral form, x² + xy + y² + yz + 3z².

The modulo-18 covers recover the earlier results of Oceanswave (PR 183893);
the modulo-29 descent and three-square criterion give the further restriction.
-/
namespace OMA.R_mo_152889_R3
open OMA.S_mo_152889

private def common (x y z : ℤ) := x^2 + x*y + y^2 + y*z + 3*z^2

private theorem scale29_0 (k : ℤ) : 29*k ∈ Rep Q₁ ↔ k ∈ Rep common := by
  constructor
  · rintro ⟨x,y,z,h⟩
    have fac : 29 ∣ 3 * (x+18*y+9*z) * (x+21*y+11*z) := by
      refine ⟨k + (4*x*y + 2*x*z + 39*y^2 + 40*y*z + 10*z^2), ?_⟩
      unfold Q₁ at h
      linarith only [h]
    have prime : Prime (29:ℤ) := by norm_num
    rcases prime.dvd_mul.mp fac with hab | hb
    · have ha := (prime.dvd_mul.mp hab).resolve_left (by decide : ¬(29:ℤ) ∣ 3)
      obtain ⟨w,hw⟩ := ha
      refine ⟨((-2)*w + (1)*y + (1)*z),((-8)*w + (5)*y + (2)*z),((3)*w + (-2)*y + (-1)*z),?_⟩
      have hx : x = 29*w - 18*y - 9*z := by omega
      rw [hx] at h
      unfold Q₁ at h
      unfold common
      linarith only [h]
    · obtain ⟨w,hw⟩ := hb
      refine ⟨((-7)*w + (5)*y + (3)*z),((-1)*w + (1)*y),((-3)*w + (2)*y + (1)*z),?_⟩
      have hx : x = 29*w - 21*y - 11*z := by omega
      rw [hx] at h
      unfold Q₁ at h
      unfold common
      linarith only [h]
  · rintro ⟨x,y,z,rfl⟩
    exact ⟨((-2)*x + (-2)*y + (3)*z),((-2)*x + (-1)*y + (-4)*z),((1)*x + (-1)*y + (-2)*z), by unfold Q₁ common; ring⟩

private theorem scale29_1 (k : ℤ) : 29*k ∈ Rep Q₂ ↔ k ∈ Rep common := by
  constructor
  · rintro ⟨x,y,z,h⟩
    have fac : 29 ∣ 3 * (x+14*y+3*z) * (x+16*y+7*z) := by
      refine ⟨k + (3*x*y + 1*x*z + 23*y^2 + 15*y*z + 2*z^2), ?_⟩
      unfold Q₂ at h
      linarith only [h]
    have prime : Prime (29:ℤ) := by norm_num
    rcases prime.dvd_mul.mp fac with hab | hb
    · have ha := (prime.dvd_mul.mp hab).resolve_left (by decide : ¬(29:ℤ) ∣ 3)
      obtain ⟨w,hw⟩ := ha
      refine ⟨((-9)*w + (4)*y + (1)*z),((1)*w),((2)*w + (-1)*y),?_⟩
      have hx : x = 29*w - 14*y - 3*z := by omega
      rw [hx] at h
      unfold Q₂ at h
      unfold common
      linarith only [h]
    · obtain ⟨w,hw⟩ := hb
      refine ⟨((-3)*w + (2)*y + (1)*z),((-6)*w + (3)*y + (1)*z),((4)*w + (-2)*y + (-1)*z),?_⟩
      have hx : x = 29*w - 16*y - 7*z := by omega
      rw [hx] at h
      unfold Q₂ at h
      unfold common
      linarith only [h]
  · rintro ⟨x,y,z,rfl⟩
    exact ⟨((-3)*x + (-2)*y + (2)*z),((2)*y + (-1)*z),((1)*x + (1)*y + (4)*z), by unfold Q₂ common; ring⟩

private theorem signed_three {a b c k : ℤ} (h : a^2+b^2+c^2=2*k) (hk : k%4 ≠ 2) :
    ∃ A B C : ℤ, A^2+B^2+C^2=2*k ∧ 4 ∣ B+C-A := by
  have check : ∀ i j l : Fin 8,
      (((i:ℕ):ℤ)^2 + ((j:ℕ):ℤ)^2 + ((l:ℕ):ℤ)^2)%2 = 0 →
      (((i:ℕ):ℤ)^2 + ((j:ℕ):ℤ)^2 + ((l:ℕ):ℤ)^2)%8 ≠ 4 →
      4 ∣ ((j:ℕ):ℤ)+l-i ∨ 4 ∣ ((j:ℕ):ℤ)+l+i ∨
      4 ∣ -((j:ℕ):ℤ)+l-i ∨ 4 ∣ ((j:ℕ):ℤ)-l-i := by decide +kernel
  let r (x : ℤ) : Fin 8 := ⟨(x%8).toNat,by omega⟩
  have hr (x : ℤ) : x ≡ ((r x : ℕ):ℤ) [ZMOD 8] := by
    change x%8 = _%8; dsimp [r]; omega
  have hm := (((hr a).pow 2).add ((hr b).pow 2)).add ((hr c).pow 2)
  change _ % 8 = _ % 8 at hm
  rw [h] at hm
  have ha := hr a; have hb := hr b; have hc := hr c
  change _ % 8 = _ % 8 at ha hb hc
  rcases check (r a) (r b) (r c) (by omega) (by omega) with u|u|u|u
  · exact ⟨a,b,c,h,by omega⟩
  · exact ⟨-a,b,c,by linarith only [h],by omega⟩
  · exact ⟨a,-b,c,by linarith only [h],by omega⟩
  · exact ⟨a,b,-c,by linarith only [h],by omega⟩

private theorem common_three (k : ℤ) : k ∈ Rep common ↔
    k%4 ≠ 2 ∧ ∃ a b c : ℤ, a^2+b^2+c^2 = 2*k := by
  constructor
  · rintro ⟨x,y,z,rfl⟩
    constructor
    · have check : ∀ x y z : Fin 4, common x y z % 4 ≠ 2 := by decide +kernel
      let r (j : ℤ) : Fin 4 := ⟨(j%4).toNat,by omega⟩
      have hr (j : ℤ) : j ≡ ((r j : ℕ) : ℤ) [ZMOD 4] := by
        change j%4 = _%4; dsimp [r]; omega
      have hm : common x y z ≡ common (r x) (r y) (r z) [ZMOD 4] := by
        unfold common; gcongr <;> apply hr
      change _ % 4 = _ % 4 at hm
      exact hm ▸ check (r x) (r y) (r z)
    · exact ⟨x+y-z,x+z,y+2*z,by unfold common; ring⟩
  · rintro ⟨hk,a,b,c,h⟩
    obtain ⟨A,B,C,hN,z,hz⟩ := signed_three h hk
    refine ⟨B-z,C-2*z,z,?_⟩
    have hA : A=B+C-4*z := by omega
    rw [hA] at hN
    unfold common
    linarith only [hN]

/-- The exact three-square criterion on all multiples of 29, for both forms. -/
theorem multiple29 (k : ℤ) :
    (29*k ∈ Rep Q₁ ↔ k%4 ≠ 2 ∧ ∃ a b c : ℤ, a^2+b^2+c^2=2*k) ∧
    (29*k ∈ Rep Q₂ ↔ k%4 ≠ 2 ∧ ∃ a b c : ℤ, a^2+b^2+c^2=2*k) :=
  ⟨(scale29_0 k).trans (common_three k), (scale29_1 k).trans (common_three k)⟩


private theorem map18 (Q : ℤ → ℤ → ℤ → ℤ)
    (hom : ∀ x y z, Q (18*x) (18*y) (18*z) = 324 * Q x y z)
    {n A B C : ℤ} (hn : Q A B C = 324*n)
    (ha : 18 ∣ A) (hb : 18 ∣ B) (hc : 18 ∣ C) : n ∈ Rep Q := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  obtain ⟨z,rfl⟩ := hc
  exact ⟨x,y,z,by rw [hom] at hn; omega⟩

private def exceptional (n : ℤ) : Prop :=
  n % 18 = 1 ∨ n % 18 = 3 ∨ n % 18 = 7 ∨ n % 18 = 13 ∨ n % 18 = 15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem local0 : ∀ r s t : Fin 18,
    (9*(r:ℕ) + 9*(s:ℕ) + 9*(t:ℕ)) % 18 = 0 ∨
    (9*(s:ℕ)) % 18 = 0 ∨
    (9*(r:ℕ) + 6*(s:ℕ) + 3*(t:ℕ)) % 18 = 0 ∨
    (6*(r:ℕ) + 6*(s:ℕ) + 12*(t:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 14*(s:ℕ) + 14*(t:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 6*(s:ℕ) + 14*(t:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 2*(s:ℕ) + 2*(t:ℕ)) % 18 = 0 ∨
    (1*(r:ℕ) + 4*(s:ℕ) + 13*(t:ℕ)) % 18 = 0 ∨
    exceptional (Q₁ r s t) := by
  unfold exceptional
  decide +kernel

private theorem move0 (x y z : ℤ) (h : ¬ exceptional (Q₁ x y z)) : Q₁ x y z ∈ Rep Q₂ := by
  let r (v : ℤ) : Fin 18 := ⟨(v%18).toNat, by omega⟩
  have hr (v : ℤ) : v % 18 = ((r v : ℕ) : ℤ) := by dsimp [r]; omega
  have hx := hr x; have hy := hr y; have hz := hr z
  have hscale : ∀ a b c, Q₂ (18*a) (18*b) (18*c) = 324 * Q₂ a b c := by
    intros; unfold Q₂; ring
  rcases local0 (r x) (r y) (r z) with e|e|e|e|e|e|e|e|e
  · exact map18 Q₂ hscale (A := (9*x + 9*y + 27*z)) (B := (9*x + (-9)*y + (-9)*z)) (C := ((-9)*x + (-9)*y + 9*z))
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₂ hscale (A := (18*x + 9*y)) (B := ((-9)*y + 18*z)) (C := ((-9)*y + (-18)*z))
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₂ hscale (A := (9*x + (-6)*y + (-21)*z)) (B := (9*x + 12*y + 15*z)) (C := ((-9)*x + 6*y + (-15)*z))
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₂ hscale (A := (6*x + 6*y + (-24)*z)) (B := ((-12)*x + (-12)*y + (-6)*z)) (C := (12*x + (-6)*y + 6*z))
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₂ hscale (A := (16*x + 4*y + 22*z)) (B := ((-12)*x + 6*y + 6*z)) (C := ((-2)*x + (-14)*y + 4*z))
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₂ hscale (A := (4*x + (-6)*y + (-26)*z)) (B := ((-8)*x + 12*y + (-2)*z)) (C := (14*x + 6*y + 8*z))
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₂ hscale (A := (14*x + 14*y + (-4)*z)) (B := ((-12)*x + 6*y + 6*z)) (C := ((-4)*x + (-4)*y + (-22)*z))
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₂ hscale (A := (19*x + 4*y + 13*z)) (B := ((-3)*x + 6*y + (-21)*z)) (C := (1*x + (-14)*y + (-5)*z))
      (by unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  · have hm (u : ℤ) : u ≡ ((r u : ℕ) : ℤ) [ZMOD 18] := by
      change u%18 = _%18; rw [hr u]; omega
    have ht : Q₁ x y z ≡ Q₁ (r x) (r y) (r z) [ZMOD 18] := by
      unfold Q₁; gcongr <;> apply hm
    change _%18 = _%18 at ht
    exact False.elim (h (by unfold exceptional at *; rwa [ht]))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem local1 : ∀ r s t : Fin 18,
    (9*(r:ℕ) + 9*(t:ℕ)) % 18 = 0 ∨
    (9*(s:ℕ) + 9*(t:ℕ)) % 18 = 0 ∨
    (9*(r:ℕ) + 9*(s:ℕ) + 6*(t:ℕ)) % 18 = 0 ∨
    (6*(r:ℕ) + 12*(s:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 8*(s:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 6*(s:ℕ) + 16*(t:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 16*(t:ℕ)) % 18 = 0 ∨
    (1*(r:ℕ) + 15*(s:ℕ) + 8*(t:ℕ)) % 18 = 0 ∨
    exceptional (Q₂ r s t) := by
  unfold exceptional
  decide +kernel

private theorem move1 (x y z : ℤ) (h : ¬ exceptional (Q₂ x y z)) : Q₂ x y z ∈ Rep Q₁ := by
  let r (v : ℤ) : Fin 18 := ⟨(v%18).toNat, by omega⟩
  have hr (v : ℤ) : v % 18 = ((r v : ℕ) : ℤ) := by dsimp [r]; omega
  have hx := hr x; have hy := hr y; have hz := hr z
  have hscale : ∀ a b c, Q₁ (18*a) (18*b) (18*c) = 324 * Q₁ a b c := by
    intros; unfold Q₁; ring
  rcases local1 (r x) (r y) (r z) with e|e|e|e|e|e|e|e|e
  · exact map18 Q₁ hscale (A := (9*x + 18*y + (-9)*z)) (B := ((-18)*y + (-18)*z)) (C := (9*x + 9*z))
      (by unfold Q₂ Q₁; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₁ hscale (A := (18*x + 9*y + 9*z)) (B := ((-18)*y + (-18)*z)) (C := (9*y + (-9)*z))
      (by unfold Q₂ Q₁; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₁ hscale (A := (9*x + (-9)*y + 12*z)) (B := (18*y + 18*z)) (C := (9*x + 9*y + (-6)*z))
      (by unfold Q₂ Q₁; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₁ hscale (A := (6*x + (-6)*y + 18*z)) (B := ((-18)*y + (-18)*z)) (C := ((-12)*x + (-6)*y))
      (by unfold Q₂ Q₁; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₁ hscale (A := (8*x + (-4)*y + 18*z)) (B := (6*x + (-12)*y + (-18)*z)) (C := (8*x + 14*y))
      (by unfold Q₂ Q₁; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₁ hscale (A := (6*x + (-18)*y + (-6)*z)) (B := (2*x + 6*y + (-20)*z)) (C := (10*x + 12*y + 8*z))
      (by unfold Q₂ Q₁; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₁ hscale (A := (6*x + (-18)*y + (-6)*z)) (B := (16*x + 18*y + 2*z)) (C := ((-4)*x + (-14)*z))
      (by unfold Q₂ Q₁; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₁ hscale (A := (3*x + 9*y + 24*z)) (B := ((-14)*x + 6*y + (-4)*z)) (C := ((-7)*x + (-15)*y + (-2)*z))
      (by unfold Q₂ Q₁; ring) (by omega) (by omega) (by omega)
  · have hm (u : ℤ) : u ≡ ((r u : ℕ) : ℤ) [ZMOD 18] := by
      change u%18 = _%18; rw [hr u]; omega
    have ht : Q₂ x y z ≡ Q₂ (r x) (r y) (r z) [ZMOD 18] := by
      unfold Q₂; gcongr <;> apply hm
    change _%18 = _%18 at ht
    exact False.elim (h (by unfold exceptional at *; rwa [ht]))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem local2 : ∀ r s t : Fin 18,
    (9*(r:ℕ) + 9*(s:ℕ)) % 18 = 0 ∨
    (9*(s:ℕ)) % 18 = 0 ∨
    (9*(r:ℕ) + 6*(s:ℕ)) % 18 = 0 ∨
    (6*(r:ℕ) + 6*(s:ℕ) + 6*(t:ℕ)) % 18 = 0 ∨
    (3*(r:ℕ) + 6*(s:ℕ) + 12*(t:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 6*(s:ℕ) + 8*(t:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 8*(t:ℕ)) % 18 = 0 ∨
    (1*(r:ℕ) + 6*(s:ℕ) + 4*(t:ℕ)) % 18 = 0 := by
  decide +kernel

private theorem move2 (x y z : ℤ) : Q₃ x y z ∈ Rep Q₄ := by
  let r (v : ℤ) : Fin 18 := ⟨(v%18).toNat, by omega⟩
  have hr (v : ℤ) : v % 18 = ((r v : ℕ) : ℤ) := by dsimp [r]; omega
  have hx := hr x; have hy := hr y; have hz := hr z
  have hscale : ∀ a b c, Q₄ (18*a) (18*b) (18*c) = 324 * Q₄ a b c := by
    intros; unfold Q₄; ring
  rcases local2 (r x) (r y) (r z) with e|e|e|e|e|e|e|e
  · exact map18 Q₄ hscale (A := (18*x)) (B := ((-9)*x + 9*y + (-18)*z)) (C := (9*x + 9*y + 18*z))
      (by unfold Q₃ Q₄; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₄ hscale (A := (18*x)) (B := (9*y + 18*z)) (C := (9*y + (-18)*z))
      (by unfold Q₃ Q₄; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₄ hscale (A := (18*x + 12*y)) (B := ((-9)*x + (-12)*y + (-18)*z)) (C := (9*x + (-6)*y + 18*z))
      (by unfold Q₃ Q₄; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₄ hscale (A := (6*x + 6*y + 24*z)) (B := (12*x + (-6)*y + (-6)*z)) (C := ((-12)*x + (-12)*y + 6*z))
      (by unfold Q₃ Q₄; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₄ hscale (A := (6*x + (-6)*y + 24*z)) (B := ((-15)*x + 6*y + (-6)*z)) (C := (15*x + 12*y + 6*z))
      (by unfold Q₃ Q₄; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₄ hscale (A := (20*x + 6*y + 8*z)) (B := ((-8)*x + 12*y + (-14)*z)) (C := (2*x + (-12)*y + (-10)*z))
      (by unfold Q₃ Q₄; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₄ hscale (A := (2*x + 18*y + 8*z)) (B := (10*x + (-14)*z)) (C := ((-16)*x + (-10)*z))
      (by unfold Q₃ Q₄; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₄ hscale (A := (16*x + 6*y + (-8)*z)) (B := ((-1)*x + 12*y + 14*z)) (C := (7*x + (-12)*y + 10*z))
      (by unfold Q₃ Q₄; ring) (by omega) (by omega) (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem local3 : ∀ r s t : Fin 18,
    (9*(r:ℕ) + 9*(s:ℕ) + 9*(t:ℕ)) % 18 = 0 ∨
    (9*(s:ℕ) + 9*(t:ℕ)) % 18 = 0 ∨
    (9*(r:ℕ) + 6*(s:ℕ) + 6*(t:ℕ)) % 18 = 0 ∨
    (6*(r:ℕ) + 12*(t:ℕ)) % 18 = 0 ∨
    (3*(r:ℕ) + 12*(s:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 16*(s:ℕ) + 8*(t:ℕ)) % 18 = 0 ∨
    (2*(r:ℕ) + 4*(s:ℕ) + 14*(t:ℕ)) % 18 = 0 ∨
    (1*(r:ℕ) + 14*(s:ℕ) + 10*(t:ℕ)) % 18 = 0 := by
  decide +kernel

private theorem move3 (x y z : ℤ) : Q₄ x y z ∈ Rep Q₃ := by
  let r (v : ℤ) : Fin 18 := ⟨(v%18).toNat, by omega⟩
  have hr (v : ℤ) : v % 18 = ((r v : ℕ) : ℤ) := by dsimp [r]; omega
  have hx := hr x; have hy := hr y; have hz := hr z
  have hscale : ∀ a b c, Q₃ (18*a) (18*b) (18*c) = 324 * Q₃ a b c := by
    intros; unfold Q₃; ring
  rcases local3 (r x) (r y) (r z) with e|e|e|e|e|e|e|e
  · exact map18 Q₃ hscale (A := (18*x)) (B := (18*y + 18*z)) (C := ((-9)*x + (-9)*y + 9*z))
      (by unfold Q₄ Q₃; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₃ hscale (A := (18*x)) (B := (18*y + 18*z)) (C := (9*y + (-9)*z))
      (by unfold Q₄ Q₃; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₃ hscale (A := (18*x + 12*y + 12*z)) (B := ((-18)*y + (-18)*z)) (C := ((-9)*x + (-12)*y + 6*z))
      (by unfold Q₄ Q₃; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₃ hscale (A := (6*x + 18*y + (-6)*z)) (B := ((-18)*y + (-18)*z)) (C := (12*x + 6*z))
      (by unfold Q₄ Q₃; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₃ hscale (A := (6*x + 6*y + (-18)*z)) (B := (18*y + 18*z)) (C := ((-15)*x + (-6)*y))
      (by unfold Q₄ Q₃; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₃ hscale (A := (16*x + 2*y + 10*z)) (B := (6*x + 12*y + (-12)*z)) (C := ((-4)*x + (-14)*y + (-16)*z))
      (by unfold Q₄ Q₃; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₃ hscale (A := (2*x + 22*y + 14*z)) (B := ((-6)*x + (-12)*y + 12*z)) (C := ((-14)*x + (-10)*y + (-8)*z))
      (by unfold Q₄ Q₃; ring) (by omega) (by omega) (by omega)
  · exact map18 Q₃ hscale (A := (20*x + 10*y + 2*z)) (B := ((-6)*x + (-12)*y + 12*z)) (C := ((-5)*x + (-16)*y + (-14)*z))
      (by unfold Q₄ Q₃; ring) (by omega) (by omega) (by omega)

/-- Forward transfer on the residual discriminant-232 classes. -/
def H1 : Prop := ∀ n : ℤ, ¬ 29 ∣ n →
  (n % 18 = 1 ∨ n % 18 = 3 ∨ n % 18 = 7 ∨ n % 18 = 13 ∨ n % 18 = 15) →
  n ∈ Rep Q₁ → n ∈ Rep Q₂

/-- Reverse transfer on the same residual classes. -/
def H2 : Prop := ∀ n : ℤ, ¬ 29 ∣ n →
  (n % 18 = 1 ∨ n % 18 = 3 ∨ n % 18 = 7 ∨ n % 18 = 13 ∨ n % 18 = 15) →
  n ∈ Rep Q₂ → n ∈ Rep Q₁

theorem main : H1 → H2 → type_of% @OMA.S_mo_152889.main := by
  intro forward backward
  constructor
  · ext n
    by_cases h29 : 29 ∣ n
    · obtain ⟨k,rfl⟩ := h29
      exact (multiple29 k).1.trans (multiple29 k).2.symm
    by_cases h18 : exceptional n
    · exact ⟨forward n h29 h18,backward n h29 h18⟩
    constructor
    · rintro ⟨x,y,z,rfl⟩
      exact move0 x y z h18
    · rintro ⟨x,y,z,rfl⟩
      exact move1 x y z h18
  · ext n
    constructor
    · rintro ⟨x,y,z,rfl⟩
      exact move2 x y z
    · rintro ⟨x,y,z,rfl⟩
      exact move3 x y z

end OMA.R_mo_152889_R3
