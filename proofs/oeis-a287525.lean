import OMAStatements.S_oeis_a287525

namespace A9

open OMA.S_oeis_a287525

inductive Blk where
  | P | A | B | C | D | E

def bex : Blk → List Bool
  | .P => [false, false]
  | .A => [true, false, false, false]
  | .B => [true, true, false, false, false]
  | .C => [true, false, false, true, true, false, false, false]
  | .D => [true, false, true, false, false, true, true, false, false, false]
  | .E => [true, false, false, true, false, true, false, false, true, true, false, false, false]

def bimg : Blk → List Blk
  | .P => [.A]
  | .A => [.P, .B]
  | .B => [.C]
  | .C => [.P, .D]
  | .D => [.P, .E]
  | .E => [.P, .A, .E]

def blen : Blk → ℕ
  | .P => 2
  | .A => 4
  | .B => 5
  | .C => 8
  | .D => 10
  | .E => 13

def bexpand : List Blk → List Bool
  | [] => []
  | x :: l => bex x ++ bexpand l

def bstep : List Blk → List Blk
  | [] => []
  | x :: l => bimg x ++ bstep l

def bwt (f : Blk → ℕ) : List Blk → ℕ
  | [] => 0
  | x :: l => f x + bwt f l

def bup (f : Blk → ℕ) : Blk → ℕ := fun x => bwt f (bimg x)

def bg : ℕ → Blk → ℕ
  | 0 => blen
  | n + 1 => bup (bg n)

def bit : ℕ → List Blk → List Bool
  | 0, l => bexpand l
  | n + 1, l => OMA.S_oeis_a287525.rewrite (bit n l)

theorem bexpand_append (a b : List Blk) :
    bexpand (a ++ b) = bexpand a ++ bexpand b := by
  induction a with
  | nil => rfl
  | cons x l ih =>
    show bex x ++ bexpand (l ++ b) = (bex x ++ bexpand l) ++ bexpand b
    rw [ih, List.append_assoc]

theorem bwt_append (f : Blk → ℕ) (a b : List Blk) :
    bwt f (a ++ b) = bwt f a + bwt f b := by
  induction a with
  | nil =>
    show bwt f b = 0 + bwt f b
    omega
  | cons x l ih =>
    show f x + bwt f (l ++ b) = (f x + bwt f l) + bwt f b
    rw [ih]
    omega

theorem rw_bex (x : Blk) (w : List Bool) :
    OMA.S_oeis_a287525.rewrite (bex x ++ w)
      = bexpand (bimg x) ++ OMA.S_oeis_a287525.rewrite w := by
  cases x <;> simp [bex, bimg, bexpand, OMA.S_oeis_a287525.rewrite]

theorem rw_nil : OMA.S_oeis_a287525.rewrite ([] : List Bool) = [] := by
  simp [OMA.S_oeis_a287525.rewrite]

theorem rw_bexpand (l : List Blk) :
    OMA.S_oeis_a287525.rewrite (bexpand l) = bexpand (bstep l) := by
  induction l with
  | nil =>
    show OMA.S_oeis_a287525.rewrite ([] : List Bool) = []
    exact rw_nil
  | cons x l ih =>
    show OMA.S_oeis_a287525.rewrite (bex x ++ bexpand l) = bexpand (bimg x ++ bstep l)
    rw [rw_bex, ih, bexpand_append]

theorem bwt_step (f : Blk → ℕ) (l : List Blk) :
    bwt f (bstep l) = bwt (bup f) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show bwt f (bimg x ++ bstep l) = bwt f (bimg x) + bwt (bup f) l
    rw [bwt_append, ih]

theorem bex_length (x : Blk) : (bex x).length = blen x := by
  cases x <;> rfl

theorem len_bexpand (l : List Blk) : (bexpand l).length = bwt blen l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show (bex x ++ bexpand l).length = blen x + bwt blen l
    rw [List.length_append, ih, bex_length]

theorem bit_step (n : ℕ) (l : List Blk) : bit (n + 1) l = bit n (bstep l) := by
  induction n with
  | zero =>
    show OMA.S_oeis_a287525.rewrite (bexpand l) = bexpand (bstep l)
    exact rw_bexpand l
  | succ n ih =>
    show OMA.S_oeis_a287525.rewrite (bit (n + 1) l)
      = OMA.S_oeis_a287525.rewrite (bit n (bstep l))
    rw [ih]

theorem len_bit (n : ℕ) : ∀ l : List Blk, (bit n l).length = bwt (bg n) l := by
  induction n with
  | zero => exact len_bexpand
  | succ n ih =>
    intro l
    rw [bit_step, ih, bwt_step]
    rfl

theorem word_eq (n : ℕ) : word n = bit n [Blk.P] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show OMA.S_oeis_a287525.rewrite (word n) = OMA.S_oeis_a287525.rewrite (bit n [Blk.P])
    rw [ih]

theorem bgs (m k : ℕ) (h : k = m + 1) :
    bg k Blk.P = bg m Blk.A ∧
    bg k Blk.A = bg m Blk.P + bg m Blk.B ∧
    bg k Blk.B = bg m Blk.C ∧
    bg k Blk.C = bg m Blk.P + bg m Blk.D ∧
    bg k Blk.D = bg m Blk.P + bg m Blk.E ∧
    bg k Blk.E = bg m Blk.P + (bg m Blk.A + bg m Blk.E) := by
  subst h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bg, bup, bwt, bimg]

theorem bg_rec (n : ℕ) :
    bg (n + 6) Blk.P + bg (n + 3) Blk.P
      = bg (n + 5) Blk.P + bg (n + 4) Blk.P + bg (n + 2) Blk.P + bg (n + 1) Blk.P := by
  have h0 := bgs n (n + 1) rfl
  have h1 := bgs (n + 1) (n + 2) rfl
  have h2 := bgs (n + 2) (n + 3) rfl
  have h3 := bgs (n + 3) (n + 4) rfl
  have h4 := bgs (n + 4) (n + 5) rfl
  have h5 := bgs (n + 5) (n + 6) rfl
  omega

theorem bg_vals :
    bg 0 Blk.P = 2 ∧ bg 1 Blk.P = 4 ∧ bg 2 Blk.P = 7 ∧
    bg 3 Blk.P = 12 ∧ bg 4 Blk.P = 19 ∧ bg 5 Blk.P = 31 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem ref_rec (n : ℕ) :
    reference (n + 6) = reference (n + 5) + reference (n + 4) - reference (n + 3)
      + reference (n + 2) + reference (n + 1) := by
  first
    | rfl
    | rw [reference]
    | simp only [reference]

theorem key (n : ℕ) :
    reference n = ((bg n Blk.P : ℕ) : ℤ) ∧
    reference (n + 1) = ((bg (n + 1) Blk.P : ℕ) : ℤ) ∧
    reference (n + 2) = ((bg (n + 2) Blk.P : ℕ) : ℤ) ∧
    reference (n + 3) = ((bg (n + 3) Blk.P : ℕ) : ℤ) ∧
    reference (n + 4) = ((bg (n + 4) Blk.P : ℕ) : ℤ) ∧
    reference (n + 5) = ((bg (n + 5) Blk.P : ℕ) : ℤ) := by
  induction n with
  | zero =>
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := bg_vals
    have r0 : reference 0 = 2 := by simp only [reference]
    have r1 : reference 1 = 4 := by simp only [reference]
    have r2 : reference 2 = 7 := by simp only [reference]
    have r3 : reference 3 = 12 := by simp only [reference]
    have r4 : reference 4 = 19 := by simp only [reference]
    have r5 : reference 5 = 31 := by simp only [reference]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r0, v0]; rfl
    · rw [r1, v1]; rfl
    · rw [r2, v2]; rfl
    · rw [r3, v3]; rfl
    · rw [r4, v4]; rfl
    · rw [r5, v5]; rfl
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    show reference (n + 6) = ((bg (n + 6) Blk.P : ℕ) : ℤ)
    have hr := ref_rec n
    have hg := bg_rec n
    omega

end A9

theorem OMA.solution : type_of% @OMA.S_oeis_a287525.main := by
  intro n
  rw [A9.word_eq, A9.len_bit]
  have hw : A9.bwt (A9.bg n) [A9.Blk.P] = A9.bg n A9.Blk.P := Nat.add_zero _
  rw [hw]
  exact (A9.key n).1.symm
