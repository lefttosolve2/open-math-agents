import OMAReductions.R_oeis_a309791_R2
import Mathlib

namespace MapCylinders

open OMA.S_oeis_a309791

private def two (i : ℕ) : ℤ := 2^(i/2)
private def three (i : ℕ) : ℤ := 3^((i+1)/2)
private def slopeNum (i : ℕ) : ℤ := 8 * two i
private def slopeDen (i : ℕ) : ℤ := 3 * three i
private def shift (i : ℕ) : ℤ := three i - 3 * two i

-- For a word w, the composite is (scale w * x + offset w) / modulus w.
private def scale (w : List ℕ) : ℤ :=
  w.foldr (fun i a => a * slopeNum i) 1
private def modulus (w : List ℕ) : ℤ :=
  w.foldr (fun i d => slopeDen i * d) 1
private def offset (w : List ℕ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0
    (fun i tail c => scale tail * shift i + slopeDen i * c) w

private def follows (w : List ℕ) : ℕ → Prop :=
  List.rec (motive := fun _ => ℕ → Prop) (fun _ => True)
    (fun i _ next x => ∃ y, MapsTo i x y ∧ next y) w

private theorem step_eq {i x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    MapsTo i x y ↔ slopeDen i * (y : ℤ) = slopeNum i * x + shift i := by
  have ha : (i+3)/2 = (i+1)/2 + 1 := by omega
  have hb : (i+2)/2 = i/2 + 1 := by omega
  constructor
  · rintro ⟨_,_,e⟩
    have e' := congrArg (Nat.cast : ℕ → ℤ) e
    push_cast [Nat.cast_sub (show 2 ≤ 6*y by omega),
      Nat.cast_sub (show 9 ≤ 24*x by omega)] at e'
    rw [ha, hb, pow_succ, pow_succ (2:ℤ)] at e'
    unfold slopeDen slopeNum shift two three
    linarith only [e']
  · intro e
    refine ⟨hx,hy,?_⟩
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 2 ≤ 6*y by omega),
      Nat.cast_sub (show 9 ≤ 24*x by omega)]
    rw [ha, hb, pow_succ, pow_succ (2:ℤ)]
    unfold slopeDen slopeNum shift two three at e
    linarith only [e]

private theorem den_pos (i : ℕ) : 0 < slopeDen i := by unfold slopeDen three; positivity

private theorem num_pos (i x : ℕ) (hx : 0 < x) :
    0 < slopeNum i * (x : ℤ) + shift i := by
  have h : (1:ℤ) ≤ x := by exact_mod_cast hx
  have ht : 0 < two i := by unfold two; positivity
  have hu : 0 < three i := by unfold three; positivity
  unfold slopeNum shift
  nlinarith [mul_nonneg (sub_nonneg.mpr h) ht.le]

private theorem coprime_scale (i : ℕ) (w : List ℕ) : IsCoprime (slopeDen i) (scale w) := by
  have h : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
  have hden : IsCoprime (slopeDen i) 2 := h.mul_left h.pow_left
  induction w with
  | nil => exact ⟨0,1,by simp [scale]⟩
  | cons j w ih =>
    change IsCoprime (slopeDen i) (scale w * slopeNum j)
    apply ih.mul_right
    exact (show IsCoprime (slopeDen i) (2^3:ℤ) from hden.pow_right).mul_right hden.pow_right

theorem exact_word (w : List ℕ) (x : ℕ) (hx : 0 < x) :
    follows w x ↔ modulus w ∣ scale w * (x : ℤ) + offset w := by
  induction w generalizing x with
  | nil => simp [follows, modulus, scale, offset]
  | cons i w ih =>
    let d := slopeDen i
    let a := slopeNum i * (x : ℤ) + shift i
    let out := scale (i::w) * (x : ℤ) + offset (i::w)
    have shape : out = scale w * a + d * offset w := by
      dsimp [out, a, d, scale, offset]; ring
    constructor
    · rintro ⟨y,step,tail⟩
      have e : d * (y:ℤ) = a := (step_eq hx step.2.1).mp step
      obtain ⟨h,hh⟩ := (ih y step.2.1).mp tail
      refine ⟨h,?_⟩
      change out = (d * modulus w) * h
      rw [shape, ← e]
      linear_combination d * hh
    · rintro ⟨h,hh⟩
      change out = (d * modulus w) * h at hh
      have hd : d ∣ scale w * a := by
        refine ⟨modulus w * h - offset w, ?_⟩
        linear_combination hh - shape
      obtain ⟨z,hz⟩ := (coprime_scale i w).dvd_of_dvd_mul_left hd
      have hzpos : 0 < z := by
        have hpos := num_pos i x hx
        change 0 < a at hpos
        rw [hz] at hpos
        exact pos_of_mul_pos_right hpos (den_pos i).le
      let y := z.toNat
      have hy : (y:ℤ) = z := Int.toNat_of_nonneg hzpos.le
      have hyp : 0 < y := by omega
      refine ⟨y,(step_eq hx hyp).mpr ?_,(ih y hyp).mpr ⟨h,?_⟩⟩
      · change d * (y:ℤ) = a
        rw [hy, hz]
      · apply mul_left_cancel₀ (ne_of_gt (den_pos i))
        change d * (scale w * (y:ℤ) + offset w) = d * (modulus w * h)
        rw [hy]
        rw [shape, hz] at hh
        linear_combination hh

end MapCylinders

theorem OMA.solution : OMA.R_oeis_a309791_R2.H2 := by
  with_unfolding_all exact MapCylinders.exact_word
