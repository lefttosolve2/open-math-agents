import OMAStatements.S_mo_280608
import Mathlib.Tactic

open OMA.S_mo_280608

namespace OMA.P_mo_280608

variable {K : Type*} [Field K]

lemma expand (x : Fin 3 → K) (r : K) :
    rootPoly x r = r^3 - sym1 x * r^2 + sym2 x * r - sym3 x := by
  unfold rootPoly sym1 sym2 sym3
  ring

lemma family (a b g : Fin 3 → K) (l : K)
    (h : sym1 a + sym1 b + sym1 g = 3) :
    HasExponents (fuchsianFromExponents a b g l) a b g := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  all_goals rw [expand]
  · simp only [indicial0, fuchsianFromExponents]
    ring
  · simp only [indicial1, fuchsianFromExponents]
    ring
  · simp only [indicialInf, fuchsianFromExponents]
    linear_combination r^2 * h

lemma localCoeffs [CharZero K] (a b c : K) (x : Fin 3 → K)
    (h : ∀ r : K, r*(r-1)*(r-2) + a*r*(r-1) + b*r + c = rootPoly x r) :
    a = 3 - sym1 x ∧ b = sym2 x - sym1 x + 1 ∧ c = -sym3 x := by
  have h0 := h 0
  have hp := h 1
  have hm := h (-1)
  rw [expand] at h0 hp hm
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (hp + hm - 2*h0)/2
  · linear_combination hp - h0
  · linear_combination h0

lemma classify [CharZero K] (E : Fuchsian3 K) (a b g : Fin 3 → K) :
    HasExponents E a b g ↔
      sym1 a + sym1 b + sym1 g = 3 ∧ E = fuchsianFromExponents a b g E.c2 := by
  constructor
  · rintro ⟨ha, hb, hg⟩
    obtain ⟨a0, b0, c0⟩ := localCoeffs _ _ _ a ha
    obtain ⟨a1, b1, c1⟩ := localCoeffs _ _ _ b hb
    have h0 := hg 0
    have hp := hg 1
    have hm := hg (-1)
    rw [expand] at h0 hp hm
    simp only [indicialInf] at h0 hp hm
    have h : sym1 a + sym1 b + sym1 g = 3 := by
      linear_combination (hp + hm - 2*h0)/2 + a0 + a1
    have b2 : E.b2 = sym2 g - sym2 a - sym2 b + 2 := by
      linear_combination h0 - hm - b0 - b1 + h
    have c3 : E.c3 = sym3 a + sym3 b + sym3 g - E.c2 := by
      linear_combination -h0 - c0 - c1
    refine ⟨h, ?_⟩
    cases E
    simp only [fuchsianFromExponents, Fuchsian3.mk.injEq]
    exact ⟨a0, a1, b0, b1, b2, c0, c1, trivial, c3⟩
  · rintro ⟨h, he⟩
    rw [he]
    exact family a b g _ h

lemma step (E : Fuchsian3 K) (a : K) (m : ℕ) :
    frobeniusStep E a (m+1) =
      ((frobeniusStep E a m).2.1, (frobeniusStep E a m).2.2,
        -(polyP1 E (a + (m+2 : ℕ)) * (frobeniusStep E a m).2.2 +
          polyP2 E (a + (m+1 : ℕ)) * (frobeniusStep E a m).2.1 +
          polyP3 E (a + (m : ℕ)) * (frobeniusStep E a m).1) /
          polyP0 E (a + (m+3 : ℕ))) := by
  simp only [frobeniusStep]

lemma series_one (E : Fuchsian3 K) (a : K) (m : ℕ) :
    frobeniusSeries E a (m+1) = (frobeniusStep E a m).2.1 := by
  simp only [frobeniusSeries, step]

lemma series_two (E : Fuchsian3 K) (a : K) (m : ℕ) :
    frobeniusSeries E a (m+2) = (frobeniusStep E a m).2.2 := by
  rw [show m+2 = (m+1)+1 from rfl, series_one, step]

lemma series_three (E : Fuchsian3 K) (a : K) (m : ℕ) :
    frobeniusSeries E a (m+3) =
      -(polyP1 E (a + (m+2 : ℕ)) * frobeniusSeries E a (m+2) +
        polyP2 E (a + (m+1 : ℕ)) * frobeniusSeries E a (m+1) +
        polyP3 E (a + (m : ℕ)) * frobeniusSeries E a m) /
        polyP0 E (a + (m+3 : ℕ)) := by
  rw [show m+3 = (m+1)+2 from rfl, series_two, step, series_two, series_one]
  rfl

lemma solved (d t : K) (h : d ≠ 0) : d * (-t / d) + t = 0 := by
  rw [mul_comm d, div_mul_cancel₀ _ h, neg_add_cancel]

lemma residual (E : Fuchsian3 K) (a : K) (h0 : indicial0 E a = 0)
    (hn : ∀ m : ℕ, 1 ≤ m → indicial0 E (a + (m : K)) ≠ 0) (m : ℕ) :
    frobeniusResidual E a (frobeniusSeries E a) m = 0 := by
  have h (n : ℕ) (hn' : 1 ≤ n) : polyP0 E (a + (n : K)) ≠ 0 := hn n hn'
  rcases m with _ | _ | _ | m
  · simp [frobeniusResidual, polyP0, h0]
  · exact solved (polyP0 E (a+1)) (polyP1 E a * 1) (by simpa using h 1 (by omega))
  · have hn2 : polyP0 E (a+2) ≠ 0 := by simpa using h 2 (by omega)
    let t := polyP1 E (a+1) * frobeniusSeries E a 1 + polyP2 E a * frobeniusSeries E a 0
    change polyP0 E (a+2) * (-t / polyP0 E (a+2)) + _ + _ = 0
    rw [add_assoc]
    exact solved _ t hn2
  · rw [frobeniusResidual, series_three]
    linear_combination solved (polyP0 E (a + (m+3 : ℕ)))
      (polyP1 E (a + (m+2 : ℕ)) * frobeniusSeries E a (m+2) +
        polyP2 E (a + (m+1 : ℕ)) * frobeniusSeries E a (m+1) +
        polyP3 E (a + (m : ℕ)) * frobeniusSeries E a m) (h (m+3) (by omega))

lemma uniqueSeries (E : Fuchsian3 K) (a : K)
    (hn : ∀ m : ℕ, 1 ≤ m → indicial0 E (a + (m : K)) ≠ 0)
    (u v : ℕ → K) (h0 : v 0 = u 0)
    (hu : ∀ m, frobeniusResidual E a u m = 0)
    (hv : ∀ m, frobeniusResidual E a v m = 0) : v = u := by
  funext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have cancel (n : ℕ) (h : 1 ≤ n) {x y : K} :
        polyP0 E (a + (n : K)) * x = polyP0 E (a + (n : K)) * y → x = y :=
      mul_left_cancel₀ (hn n h)
    rcases m with _ | _ | _ | m
    · exact h0
    · have p := hv 1
      have q := hu 1
      simp only [frobeniusResidual, h0] at p q
      apply cancel 1 (by omega)
      simp only [Nat.cast_one]
      change polyP0 _ _ * _ = polyP0 _ _ * _
      linear_combination p - q
    · have p := hv 2
      have q := hu 2
      simp only [frobeniusResidual, h0, ih 1 (by omega)] at p q
      apply cancel 2 (by omega)
      norm_num only [Nat.cast_ofNat]
      change polyP0 _ _ * _ = polyP0 _ _ * _
      linear_combination p - q
    · have p := hv (m+3)
      have q := hu (m+3)
      simp only [frobeniusResidual, ih (m+2) (by omega), ih (m+1) (by omega),
        ih m (by omega)] at p q
      apply cancel (m+3) (by omega)
      change polyP0 _ _ * _ = polyP0 _ _ * _
      linear_combination p - q

lemma count (n : ℕ) (hn : 1 ≤ n) :
    2 * odeParamCount n = 2 * (3 * n - 1) + (n - 1) * (n - 2) := by
  rcases n with _ | _ | n
  · omega
  · decide
  · clear hn
    induction n with
    | zero => decide
    | succ n ih =>
      rw [odeParamCount]
      have h (k : ℕ) : 3 * (k+2) - 1 = 3*k+5 := by omega
      rw [h] at ih ⊢
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h₂ : n + 1 + 1 - 2 = n := by omega
      have h₃ : n + 1 + 1 + 1 - 2 = n + 1 := by omega
      simp only [h₂, h₃] at ih ⊢
      nlinarith

end OMA.P_mo_280608

open OMA.P_mo_280608

theorem OMA.solution : type_of% @OMA.S_mo_280608.main := by
  refine ⟨@classify, ?_, ?_, ?_, count, ?_, ?_, ?_, ?_⟩
  · intros
    unfold polyP3 indicialInf
    ring
  · intro K _ E a h0 hn
    refine ⟨rfl, residual E a h0 hn, fun v hv h => ?_⟩
    exact uniqueSeries E a hn _ v hv (residual E a h0 hn) h
  · intro K _ a b g l₁ l₂ h hn hl
    dsimp only
    have h₁ := family a b g l₁ h
    have h₂ := family a b g l₂ h
    have hd : rootPoly a (a 0 + 1) ≠ 0 := by simpa using hn 1 (by omega)
    have he :
        frobeniusSeries (fuchsianFromExponents a b g l₁) (a 0) 1 -
          frobeniusSeries (fuchsianFromExponents a b g l₂) (a 0) 1 =
          (l₁-l₂) / rootPoly a (a 0+1) := by
      simp only [series_one, frobeniusStep, polyP0, h₁.1, h₂.1, ← sub_div]
      simp only [polyP1, fuchsianFromExponents]
      congr 1
      ring
    refine ⟨h₁, h₂, he, fun eq => ?_⟩
    have hz := div_ne_zero (sub_ne_zero.mpr hl) hd
    rw [eq, sub_self] at he
    exact hz he.symm
  · intro n _
    unfold charVarDim
    ring
  · intro n _
    have h : charVarDim n = ((n : ℤ)-1)*((n : ℤ)-2) := by
      unfold charVarDim
      ring
    rw [h, mul_eq_zero]
    omega
  · decide
  · decide
