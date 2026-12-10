import OMAReductions.R_oeis_a337082_R1_H2_R1

/-!
A bit at position `n` records a representation of `n`. Shifting adds a candidate
summand to every represented number; bitwise union combines alternatives.
Two shifts by squares, then one shift by a verified binary-form seed, cover the
whole interval. Only the interval mask and the short list of seeds are computed;
the extraction of the four witnesses is proved for arbitrary set bits.
-/
namespace FourSquareInterval

private def spread {α : Type} (f : α → ℕ) (bits : ℕ) : List α → ℕ
  | [] => 0
  | a :: as => (bits <<< f a) ||| spread f bits as

private theorem spread_sound {α : Type} (f : α → ℕ) (bits : ℕ) (as : List α) (n : ℕ)
    (h : (spread f bits as).testBit n = true) :
    ∃ a ∈ as, ∃ m : ℕ, n = f a + m ∧ bits.testBit m = true := by
  induction as with
  | nil => simp [spread] at h
  | cons a as ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hs
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ⟨a, List.mem_cons_self, n - f a, by omega, ha.2⟩
    · obtain ⟨b, hb, m, hn, hm⟩ := ih hs
      exact ⟨b, List.mem_cons_of_mem a hb, m, hn, hm⟩

private abbrev Seed := ℕ × ℕ × ℕ
private def seeds : List Seed :=
  [(10,14,2),(3,1,0),(0,2,4),(5,7,0),(8,16,8),(2,3,1),(4,1,3),
   (0,4,6),(0,1,2),(9,14,6),(0,16,10),(8,12,5),(4,7,5),(0,8,8),
   (0,32,12),(1,2,2),(2,4,4)]

private def valid (a : Seed) : Bool := decide
  (2*(a.1 : ℤ)^2 + 4*(a.2.1 : ℤ)^2 - 7*(a.1 : ℤ)*a.2.1 = 2^a.2.2)
private theorem seed_valid (a : Seed) (h : a ∈ seeds) :
    2*(a.1 : ℤ)^2 + 4*(a.2.1 : ℤ)^2 - 7*(a.1 : ℤ)*a.2.1 = 2^a.2.2 := by
  have hs : seeds.all valid = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hs a h)

private def sq (z : ℕ) := z^2
private def offset (a : Seed) := a.1^2 + a.2.1^2
private def squares := spread sq 1 (List.range 35)
private def twoSquares := spread sq squares (List.range 35)
private def covered := spread offset twoSquares seeds

set_option maxRecDepth 8192 in
private theorem covers (n : ℕ) (lo : 300 < n) (hi : n ≤ 1200) : covered.testBit n = true := by
  have mask : ((covered >>> 301) &&& (2^900 - 1)) = 2^900 - 1 := by decide +kernel
  have h := congrArg (fun u : ℕ => u.testBit (n - 301)) mask
  have small : n - 301 < 900 := by omega
  simpa [small, show 301 + (n - 301) = n by omega] using h

end FourSquareInterval

open FourSquareInterval in
theorem OMA.solution : OMA.R_oeis_a337082_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨⟨x,y,k⟩, hseed, v, hn, hv⟩ := spread_sound _ _ _ _ (covers n lo hi)
  obtain ⟨z, _, t, hv', ht⟩ := spread_sound _ _ _ _ (show twoSquares.testBit v = true from hv)
  obtain ⟨w, _, r, ht', hr⟩ := spread_sound _ _ _ _ (show squares.testBit t = true from ht)
  have hform := seed_valid (x,y,k) hseed
  have hr0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hr
  change n = x^2+y^2+v at hn
  change v = z^2+t at hv'
  change t = w^2+r at ht'
  rcases le_total z w with h | h
  · exact ⟨x,y,z,w,k,h,by omega,hform⟩
  · exact ⟨x,y,w,z,k,h,by omega,hform⟩
