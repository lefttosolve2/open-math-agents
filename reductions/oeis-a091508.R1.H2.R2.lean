import OMAReductions.R_oeis_a091508_R1

-- Reduction oeis-a091508.R1.H2.R2
-- Credit: @billylubanski
/-!
Every four updates include a nontrivial division. This gives an exponential
range of seeds trapped by one finite coalescence certificate. The two regular
solutions force the image of any successful run to be exactly the pair
{1, t+2} at its final zero-based index t.

The reverse direction uses factorial scaling (compare the observation
a(k!)=k by Sam Chapman at https://oeis.org/A091508). By varying the factor
one realizes an entire interval of possible inputs at any chosen time.
-/

namespace OMA.R_oeis_a091508_R1_H2_R2
open OMA.S_oeis_a091508 Finset

/-- A trap for every orbit. -/
def H1 : Prop := ∀ n k : ℕ, 0 < n → n < 2^(k/4) → 1 ≤ b n k ∧ b n k ≤ 6*(k+1)

/-- At arbitrarily late starting indices a finite run of the update maps
sends the whole indicated interval into at most two distinct states. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k ≥ B, ∃ h : ℕ,
    ((Icc 1 (6*(k+1))).image (fun x => (List.range h).foldl
      (fun z j => if Nat.gcd (k+j+2) z = 1 then z+(k+j+2)
        else z / Nat.gcd (k+j+2) z) x)).card ≤ 2

end OMA.R_oeis_a091508_R1_H2_R2

namespace OMA.R_oeis_a091508_R1_H2_R2
open OMA.S_oeis_a091508 Finset

lemma scaled (k x : ℕ) : b ((k+1).factorial*x) k = x := by
  induction k generalizing x with
  | zero => simp [b]
  | succ k ih =>
    rw [b, Nat.factorial_succ (k+1),mul_comm (k+2),mul_assoc,ih]
    have hg : Nat.gcd (k+2) ((k+2)*x) = k+2 := Nat.gcd_eq_left (dvd_mul_right _ _)
    rw [if_neg (show Nat.gcd (k+2) ((k+2)*x) ≠ 1 by omega),hg]
    exact Nat.mul_div_cancel_left x (by omega)

lemma run_eq (k h x : ℕ) :
    (List.range h).foldl
      (fun z j => if Nat.gcd (k+j+2) z = 1 then z+(k+j+2)
        else z / Nat.gcd (k+j+2) z) x = b ((k+1).factorial*x) (k+h) := by
  induction h with
  | zero => simpa using (scaled k x).symm
  | succ h ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih]
    exact (show _ = b ((k+1).factorial*x) (k+h+1) by rw [b])

lemma run_image (k h : ℕ) :
    (Icc 1 (6*(k+1))).image (fun x => (List.range h).foldl
      (fun z j => if Nat.gcd (k+j+2) z = 1 then z+(k+j+2)
        else z / Nat.gcd (k+j+2) z) x) =
    (Icc 1 (6*(k+1))).image (fun x => b ((k+1).factorial*x) (k+h)) := by
  exact image_congr (fun x _ => run_eq k h x)

lemma future {n m k t : ℕ} (ht : k ≤ t) (he : b n k = b m k) : b n t = b m t := by
  induction t,ht using Nat.le_induction with
  | base => exact he
  | succ t _ ih => simp only [b,ih]

lemma from_low {n j : ℕ} (h : b n j = 1) : b n (j+1) = j+3 := by
  rw [b,h,if_pos (Nat.gcd_one_right _)]
  omega

lemma from_high {n j : ℕ} (h : b n j = j+2) : b n (j+1) = 1 := by
  rw [b,h,if_neg (show Nat.gcd (j+2) (j+2) ≠ 1 by rw [Nat.gcd_self];omega),Nat.gcd_self,Nat.div_self (by omega)]

lemma regular {n j t : ℕ} (h : b n j = 1) (ht : j ≤ t) :
    b n t = 1 ∨ b n t = t+2 := by
  induction t,ht using Nat.le_induction with
  | base => exact Or.inl h
  | succ t _ ih =>
    rcases ih with h|h
    · exact Or.inr (from_low h)
    · exact Or.inl (from_high h)

lemma two_extremes (k t : ℕ) (ht : k ≤ t) :
    (b ((k+1).factorial*1) t = 1 ∧ b ((k+1).factorial*(k+2)) t = t+2) ∨
    (b ((k+1).factorial*1) t = t+2 ∧ b ((k+1).factorial*(k+2)) t = 1) := by
  induction t,ht using Nat.le_induction with
  | base => exact Or.inl ⟨scaled _ _,scaled _ _⟩
  | succ t _ ih =>
    rcases ih with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inr ⟨from_low h1,from_high h2⟩
    · exact Or.inl ⟨from_high h1,from_low h2⟩

/-- Every orbit has an arbitrary positive starting state at every fixed
late index after factorial scaling. Thus the finite coalescence condition
is necessary for the original tail conjecture as well. -/
lemma necessary (h : OMA.R_oeis_a091508_R1.H2) : H2 := by
  intro B
  let k := B+300
  have hk : 300 < (k+1).factorial := by
    have h := Nat.self_le_factorial (k+1)
    dsimp [k] at *
    omega
  let u := Icc 1 (6*(k+1))
  have hex : ∀ x ∈ u, ∃ j, b ((k+1).factorial*x) j = 1 := by
    intro x hx
    have hx' := (mem_Icc.mp hx).1
    have hg := Nat.le_mul_of_pos_right (k+1).factorial hx'
    exact h _ (by omega) (by omega)
  choose! J hJ using hex
  let t := k+u.sup J
  refine ⟨k,by dsimp [k];omega,u.sup J,?_⟩
  rw [run_image]
  have hc : u.image (fun x => b ((k+1).factorial*x) t) ⊆ ({1,t+2} : Finset ℕ) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hj : J x ≤ t := (le_sup (f:=J) hx).trans (Nat.le_add_left _ _)
    simpa only [mem_insert,mem_singleton] using regular (hJ x hx) hj
  exact (card_le_card hc).trans (by simp)

/-- One finite certificate covers all the exponentially many indicated
seeds. The times t and t+1 below are zero-based. -/
lemma covered (h1 : H1) {k t : ℕ} (ht : k ≤ t)
    (hcard : ((Icc 1 (6*(k+1))).image (fun x => b ((k+1).factorial*x) t)).card ≤ 2)
    (n : ℕ) (hn : 0 < n) (hex : n < 2^(k/4)) : b n t = 1 ∨ b n (t+1) = 1 := by
  let u := Icc 1 (6*(k+1))
  let s := u.image (fun x => b ((k+1).factorial*x) t)
  have he : b n t ∈ s := mem_image.mpr
    ⟨b n k,mem_Icc.mpr (h1 n k hn hex),future ht (scaled k _)⟩
  have hlow : b ((k+1).factorial*1) t ∈ s := mem_image.mpr
    ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,rfl⟩
  have hhigh : b ((k+1).factorial*(k+2)) t ∈ s := mem_image.mpr
    ⟨k+2,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
  have hs : ({1,t+2} : Finset ℕ) ⊆ s := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases two_extremes k t ht with ⟨hl,hh⟩|⟨hl,hh⟩ <;>
      rw [hl] at hlow <;> rw [hh] at hhigh <;>
      rcases hy with rfl|rfl <;> assumption
  have hh : ({1,t+2} : Finset ℕ) = s := eq_of_subset_of_card_le hs
    (by simpa [show (1:ℕ) ≠ t+2 by omega] using (show s.card ≤ 2 from hcard))
  rw [← hh,mem_insert,mem_singleton] at he
  rcases he with h|h
  · exact Or.inl h
  · exact Or.inr (from_high h)

theorem main : H1 → H2 → OMA.R_oeis_a091508_R1.H2 := by
  intro h1 h2 n _ hn
  obtain ⟨k,hk,h,hcard⟩ := h2 (4*n)
  rw [run_image] at hcard
  have hex : n < 2^(k/4) := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ k/4))
  rcases covered h1 (Nat.le_add_right k h) hcard n hn hex with ha|ha
  · exact ⟨_,ha⟩
  · exact ⟨_,ha⟩

end OMA.R_oeis_a091508_R1_H2_R2
