import OMAStatements.S_mo_244329
import Mathlib

open OMA.S_mo_244329

namespace OMA.P_mo_244329

variable {k : Type} [Field k]

lemma scale (g : ℕ) (f : Fin (2*g+3) → k) (x z t : k) :
    evalBinaryForm g f (t*x,t*z) = t^(2*g+2) * evalBinaryForm g f (x,z) := by
  unfold evalBinaryForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have he : i.val + (2*g+2-i.val) = 2*g+2 := by omega
  simp only [Prod.fst, Prod.snd, mul_pow]
  have ht : t^i.val * t^(2*g+2-i.val) = t^(2*g+2) := by rw [← pow_add, he]
  calc
    _ = (t^i.val * t^(2*g+2-i.val)) * (f i * x^i.val * z^(2*g+2-i.val)) := by ring
    _ = _ := by rw [ht]

lemma ne_neg (h2 : (2 : k) ≠ 0) {y : k} (hy : y ≠ 0) : y ≠ -y := by
  intro h
  apply hy
  apply (mul_eq_zero.mp (show (2:k)*y = 0 by linear_combination h)).resolve_left h2

lemma scale_unique {x z t s : k} (h : x ≠ 0 ∨ z ≠ 0)
    (hx : s*x = t*x) (hz : s*z = t*z) : t = s := by
  rcases h with h | h
  · exact mul_right_cancel₀ h hx.symm
  · exact mul_right_cancel₀ h hz.symm

lemma even_not (h2 : (2 : k) ≠ 0) (g : ℕ) (hg : Even g)
    (p : k × k × k) (hp : p.1 ≠ 0 ∨ p.2.1 ≠ 0) (hy : p.2.2 ≠ 0) :
    ¬ WProjEq g p (sl2ActWProj (mat2NegOne k) p) := by
  rintro ⟨t, ht, hx, hz, hy'⟩
  simp [sl2ActWProj, mat2NegOne] at hx hz hy'
  have h : t = -1 := scale_unique hp (by simpa using hx) (by simpa using hz)
  rw [h, hg.add_one.neg_one_pow, neg_one_mul] at hy'
  exact ne_neg h2 hy hy'

def U (x : k) : Mat2 k := ⟨1,x,0,1⟩
def L (x : k) : Mat2 k := ⟨1,0,x,1⟩
def D (x : k) : Mat2 k := ⟨x,0,0,x⁻¹⟩

lemma uSL (x : k) : IsSL2 (U x) := by simp [IsSL2,U]
lemma lSL (x : k) : IsSL2 (L x) := by simp [IsSL2,L]
lemma dSL {x : k} (h : x ≠ 0) : IsSL2 (D x) := by simp [IsSL2,D,h]
lemma mSL {A B : Mat2 k} (ha : IsSL2 A) (hb : IsSL2 B) : IsSL2 (mat2Mul A B) := by
  unfold IsSL2 at *
  simp only [mat2Mul]
  linear_combination (A.a*A.d-A.b*A.c)*hb + ha

lemma char_ne {χ : Mat2 k → k} (hχ : IsSL2Char χ) {A : Mat2 k} (ha : IsSL2 A) : χ A ≠ 0 := by
  let B : Mat2 k := ⟨A.d,-A.b,-A.c,A.a⟩
  have hb : IsSL2 B := by
    simp only [B, IsSL2] at *
    linear_combination ha
  have hab : mat2Mul A B = mat2One k := by
    simp only [mat2Mul, B, mat2One, Mat2.mk.injEq]
    unfold IsSL2 at ha
    repeat' apply And.intro
    all_goals try ring
    all_goals linear_combination ha
  have he := hχ.2 A B ha hb
  rw [hab,hχ.1] at he
  exact fun hz => by simp [hz] at he

lemma char_trivial (h2 : (2:k) ≠ 0) (h3 : (3:k) ≠ 0)
    (χ : Mat2 k → k) (hχ : IsSL2Char χ) (A : Mat2 k) (ha : IsSL2 A) : χ A = 1 := by
  have hu : ∀ x : k, χ (U x) = 1 := by
    intro x
    have he : mat2Mul (D 2) (U (x/3)) = mat2Mul (U x) (mat2Mul (U (x/3)) (D 2)) := by
      simp [mat2Mul,U,D,Mat2.mk.injEq]
      field_simp
      ring
    have hh := congrArg χ he
    rw [hχ.2 _ _ (dSL h2) (uSL _), hχ.2 _ _ (uSL _) (mSL (uSL _) (dSL h2)),
      hχ.2 _ _ (uSL _) (dSL h2)] at hh
    apply mul_right_cancel₀ (mul_ne_zero (char_ne hχ (uSL (x/3))) (char_ne hχ (dSL h2)))
    rw [← hh, one_mul]
    ring
  have hl : ∀ x : k, χ (L x) = 1 := by
    intro x
    have hi : (2:k)⁻¹ ≠ 0 := inv_ne_zero h2
    have he : mat2Mul (D ((2:k)⁻¹)) (L (x/3)) = mat2Mul (L x) (mat2Mul (L (x/3)) (D ((2:k)⁻¹))) := by
      simp [mat2Mul,L,D,Mat2.mk.injEq]
      field_simp
      ring
    have hh := congrArg χ he
    rw [hχ.2 _ _ (dSL hi) (lSL _), hχ.2 _ _ (lSL _) (mSL (lSL _) (dSL hi)),
      hχ.2 _ _ (lSL _) (dSL hi)] at hh
    apply mul_right_cancel₀ (mul_ne_zero (char_ne hχ (lSL (x/3))) (char_ne hχ (dSL hi)))
    rw [← hh, one_mul]
    ring
  have hd : ∀ x : k, x ≠ 0 → χ (D x) = 1 := by
    intro x hx
    have he : mat2Mul (mat2Mul (mat2Mul (U (x-1)) (L 1)) (U (x⁻¹-1))) (L (-x)) = D x := by
      simp only [mat2Mul,U,L,D,Mat2.mk.injEq]
      repeat' apply And.intro
      all_goals field_simp <;> ring
    rw [← he, hχ.2 _ _ (mSL (mSL (uSL _) (lSL _)) (uSL _)) (lSL _),
      hχ.2 _ _ (mSL (uSL _) (lSL _)) (uSL _), hχ.2 _ _ (uSL _) (lSL _), hu, hl, hu, hl]
    simp
  have hmain : ∀ B : Mat2 k, IsSL2 B → B.a ≠ 0 → χ B = 1 := by
    rintro ⟨a,b,c,d⟩ hb hab
    change a ≠ 0 at hab
    change a*d-b*c=1 at hb
    have he : mat2Mul (mat2Mul (L (c/a)) (D a)) (U (b/a)) = (⟨a,b,c,d⟩ : Mat2 k) := by
      simp only [mat2Mul,L,D,U,Mat2.mk.injEq]
      repeat' apply And.intro
      all_goals field_simp <;> try ring
      all_goals linear_combination -hb
    rw [← he, hχ.2 _ _ (mSL (lSL _) (dSL hab)) (uSL _), hχ.2 _ _ (lSL _) (dSL hab), hl, hd _ hab, hu]
    simp
  by_cases h : A.a = 0
  · have hc : A.c ≠ 0 := by
      intro hc
      simp [IsSL2,h,hc] at ha
    have hh := hmain (mat2Mul (U 1) A) (mSL (uSL _) ha) (by simpa [mat2Mul,U,h] using hc)
    rwa [hχ.2 _ _ (uSL _) ha, hu, one_mul] at hh
  · exact hmain A ha h

end OMA.P_mo_244329

open OMA.P_mo_244329

theorem OMA.solution : type_of% @OMA.S_mo_244329.main := by
  intro k _ _ h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g f
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p q ⟨t, ht, hx, hz, hy⟩ ⟨hp, he⟩
      refine ⟨?_, ?_⟩
      · rcases hp with hp | hp
        · exact Or.inl (hx.symm ▸ mul_ne_zero ht hp)
        · exact Or.inr (hz.symm ▸ mul_ne_zero ht hp)
      · rw [hx,hz,hy,mul_pow,he,scale,← pow_mul]
        rw [show (g+1)*2 = 2*g+2 by omega]
    · intro p hp
      simpa [OnHyperellCurve,hyperellInv] using hp
    · intro p
      simp [hyperellInv]
    · rintro p hp hy ⟨t, ht, hx, hz, hy'⟩
      have h : t = 1 := scale_unique hp (by simpa [hyperellInv] using hx) (by simpa [hyperellInv] using hz)
      have he : -p.2.2 = p.2.2 := by simpa [h,hyperellInv] using hy'
      exact ne_neg h2 hy he.symm
  · intro g f p
    have h : Even (2*g+2) := ⟨g+1, by omega⟩
    simpa [h.neg_one_pow (α := k)] using scale g f p.1 p.2 (-1:k)
  · intro g
    refine ⟨⟨?_, ?_⟩, ?_, ?_, even_not h2 g⟩
    · intro h p
      refine ⟨-1, by simp, ?_, ?_, ?_⟩ <;> simp [sl2ActWProj,mat2NegOne,h.add_one.neg_one_pow (α := k)]
    · intro h
      by_contra hn
      exact even_not h2 g (Nat.not_odd_iff_even.mp hn) (1,0,1) (Or.inl one_ne_zero) one_ne_zero (h (1,0,1))
    · intro h A p
      refine ⟨-1, by simp, ?_, ?_, ?_⟩ <;> simp [sl2ActWProj,mat2Mul,mat2NegOne,h.add_one.neg_one_pow (α := k)] <;> ring
    · intro h p
      refine ⟨-1, by simp, ?_, ?_, ?_⟩ <;> simp [sl2ActWProj,mat2NegOne,hyperellInv,h.add_one.neg_one_pow (α := k)]
  · intro h3
    refine ⟨char_trivial h2 h3, ?_⟩
    intro g hg χ hχ p hp hy
    have hc : χ (mat2NegOne k) = 1 := char_trivial h2 h3 χ hχ _ (by simp [IsSL2,mat2NegOne])
    have he : sl2TwistedAct χ (mat2NegOne k) p = sl2ActWProj (mat2NegOne k) p := by
      simp [sl2TwistedAct,sl2ActWProj,hc]
    rw [he]
    refine ⟨?_,even_not h2 g hg p hp hy⟩
    refine ⟨-1, by simp, ?_, ?_, ?_⟩ <;> simp [sl2ActWProj,mat2NegOne,hyperellInv,hg.add_one.neg_one_pow (α := k)]
