import OMAReductions.R_oeis_a262922_R2_H2_R2_H1_R1
import Mathlib

/-!
A262922. There cannot be at most two dividing residues in the presence
of a reset. Parity forces the extremal pattern of two blocks of four.
In that pattern the two intercepts at the reset disagree.
-/
namespace TwoDivisions
open OMA.S_oeis_a262922

variable {R u T N : ℕ}

private def g (R u n : ℕ) := (sequence R u n).gcd (n+2)

private lemma add_step {n : ℕ} (h : g R u n = 1) :
    sequence R u (n+1) = sequence R u n + (n+2) + R := by
  unfold g at h
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h]

private lemma divide_step {n : ℕ} (h : g R u n ≠ 1) :
    sequence R u (n+1) * g R u n = sequence R u n := by
  unfold g at h
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_neg h]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

private lemma pos (hu : 0 < u) (n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    by_cases h : g R u n = 1
    · rw [add_step h]; omega
    · have h' := divide_step h
      by_contra! hzero
      rw [show sequence R u (n+1) = 0 by omega, zero_mul] at h'
      omega

private lemma parity_hit (R u n : ℕ) (he : 2 ∣ n) :
    ∃ i < 3, g R u (n+i) ≠ 1 := by
  by_contra! hc
  have odd (x : ℕ) (hx : 2 ∣ x) (h : g R u x = 1) : ¬ 2 ∣ sequence R u x := by
    intro hy
    have hd : 2 ∣ g R u x := Nat.dvd_gcd hy (by omega)
    rw [h] at hd
    omega
  have h₀ : g R u n = 1 := hc 0 (by decide)
  have ho := odd n he h₀
  have ho' := odd (n+2) (by omega) (hc 2 (by decide))
  have ha := add_step h₀
  have hb : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := add_step (hc 1 (by decide))
  omega

private lemma four_hit (R u n : ℕ) : ∃ i < 4, g R u (n+i) ≠ 1 := by
  by_cases h : 2 ∣ n
  · obtain ⟨i,hi,hi'⟩ := parity_hit R u n h
    exact ⟨i,by omega,hi'⟩
  · obtain ⟨i,hi,hi'⟩ := parity_hit R u (n+1) (by omega)
    exact ⟨1+i,by omega,by rwa [← Nat.add_assoc]⟩

private lemma same_residue {x i j : ℕ} (hi : i < T) (hj : j < T)
    (h : (x+i) % T = (x+j) % T) : i = j :=
  (Nat.ModEq.add_left_cancel' x (show x+i ≡ x+j [MOD T] from h)).eq_of_lt_of_lt hi hj

private lemma pattern {x : ℕ} (ht : 7 ≤ T) (hn : N ≤ x)
    (hw : ∃ w ≥ N, w % T = x % T ∧ g R u w ≠ 1)
    (few : ∀ n m l : ℕ, N ≤ n → N ≤ m → N ≤ l →
      n % T ≠ m % T → n % T ≠ l % T → m % T ≠ l % T →
      g R u n = 1 ∨ g R u m = 1 ∨ g R u l = 1) :
    T = 8 ∧ ∀ z ≥ N, g R u z ≠ 1 → z % T = x % T ∨ z % T = (x+4) % T := by
  obtain ⟨w, hnw, hw, hgw⟩ := hw
  obtain ⟨i, hi, hgi⟩ := four_hit R u (x+1)
  have hwi : w % T ≠ (x+1+i) % T := by
    rw [hw, Nat.add_assoc]
    intro h
    have := same_residue (x:=x) (i:=0) (j:=1+i) (by omega) (by omega) h
    omega
  have two (z : ℕ) (hz : N ≤ z) (hg : g R u z ≠ 1) :
      z % T = x % T ∨ z % T = (x+1+i) % T := by
    by_contra! he
    have h := few w (x+1+i) z hnw (by omega) hz hwi (by rw [hw]; exact Ne.symm he.1)
      (Ne.symm he.2)
    exact h.elim hgw fun h => h.elim hgi hg
  have upper : T ≤ 8 := by
    by_contra! ht'
    obtain ⟨j,hj,hgj⟩ := four_hit R u (x+5)
    rcases two (x+5+j) (by omega) hgj with a | b
    · rw [Nat.add_assoc] at a
      have := same_residue (x:=x) (i:=5+j) (j:=0) (by omega) (by omega) a
      omega
    · rw [Nat.add_assoc, Nat.add_assoc x 1] at b
      have := same_residue (x:=x) (i:=5+j) (j:=1+i) (by omega) (by omega) b
      omega
  have h8 : T = 8 := by
    by_contra ht'
    have h7 : T = 7 := by omega
    subst T
    have cover (v : ℕ) (hvn : N ≤ v) : ∃ j < 3, (v+j)%7 = x%7 ∨ (v+j)%7 = (x+1+i)%7 := by
      by_cases hv : 2 ∣ v
      · obtain ⟨j,hj,hgj⟩ := parity_hit R u v hv
        exact ⟨j,hj,two _ (by omega) hgj⟩
      · obtain ⟨j,hj,hgj⟩ := parity_hit R u (v+7) (by omega)
        have hh := two _ (by omega) hgj
        exact ⟨j,hj,by omega⟩
    obtain ⟨j,hj,hj'⟩ := cover (x+1) (by omega)
    obtain ⟨k,hk,hk'⟩ := cover (x+4) (by omega)
    omega
  subst T
  obtain ⟨j,hj,hgj⟩ := four_hit R u (x+4)
  have h := two _ (by omega) hgj
  have he : i = 3 := by omega
  subst i
  exact ⟨rfl,two⟩

private lemma lane {x : ℕ} (hu : 0 < u) (hx : N ≤ x)
    (tail : ∀ n ≥ N, sequence R u (n+2*T) + sequence R u n = 2 * sequence R u (n+T))
    (noReset : ¬ (sequence R u x < sequence R u (x+T) ∧
        T * sequence R u x = (sequence R u (x+T) - sequence R u x) * (x+2))) :
    g R u (x+T) = g R u x := by
  let a := sequence R u
  let s (n : ℕ) := a (n+T) - a n
  have aff (n : ℕ) (hn : N ≤ n) (k : ℕ) : a (n+k*T) = a n + k*s n :=
    A262922.affine_of_second_differences tail hn k
  have recEq (k : ℕ) :
      a (x+1) + k * s (x+1) =
        if (a x + k*s x).gcd (x+2+k*T) = 1 then a x + k*s x + (x+2+k*T) + R
        else (a x + k*s x) / (a x + k*s x).gcd (x+2+k*T) := by
    rw [← aff (x+1) (by omega), ← aff x hx, show x+1+k*T=x+k*T+1 by omega,
      show x+2+k*T=x+k*T+2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R u _
  rcases A262922.affine_lane_gcd_or_reset (T:=T) (c:=a (x+1)) (pos hu (x+1))
      (show 0 < x+2 by omega) recEq with ⟨d,hd⟩ | ⟨hs,_,he⟩
  · have hg (k : ℕ) : g R u (x+k*T) = d := by
      change (a (x+k*T)).gcd (x+k*T+2) = d
      rw [aff _ hx, show x+k*T+2 = x+2+k*T by omega]
      exact hd k
    simpa using (hg 1).trans (hg 0).symm
  · exact (noReset ⟨Nat.sub_pos_iff_lt.mp hs,he⟩).elim

private lemma block {x : ℕ} (hs : ∀ i : ℕ, 1 ≤ i → i ≤ 7 → i ≠ 4 → g R u (x+i) = 1)
    (hd : g R u (x+4) ≠ 1) :
    (sequence R u (x+8)) * g R u (x+4) =
      sequence R u (x+1) + 3*x + 12 + 3*R + (3*x + 24 + 3*R)*g R u (x+4) := by
  have h1 := add_step (hs 1 (by decide) (by decide) (by decide))
  have h2 := add_step (hs 2 (by decide) (by decide) (by decide))
  have h3 := add_step (hs 3 (by decide) (by decide) (by decide))
  have h5 := add_step (hs 5 (by decide) (by decide) (by decide))
  have h6 := add_step (hs 6 (by decide) (by decide) (by decide))
  have h7 := add_step (hs 7 (by decide) (by decide) (by decide))
  have h4 : sequence R u (x+5) * g R u (x+4) = sequence R u (x+4) := divide_step hd
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h5 h6 h7
  rw [h7,h6,h5]
  linear_combination h4 + h3 + h2 + h1

private lemma arithmetic {x R d c a b s : ℕ} (hr : 4 ≤ R) (hd : 2 ≤ d)
    (ha : a*d = c+3*x+12+3*R+(3*x+24+3*R)*d)
    (hb : b*d = c+3*(x+8)+12+3*R+(3*(x+8)+24+3*R)*d)
    (hs : b = a+s) (hp : 8*a = s*(x+10)) : False := by
  have hd' : s*d = 24+24*d := by
    rw [hs] at hb
    linear_combination hb - ha
  have hh : 18 + 6*d = c+3*R+3*R*d := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 8 by decide)
    linear_combination 8 * ha - d * hp - (x+10) * hd'
  nlinarith

end TwoDivisions

open TwoDivisions OMA.S_oeis_a262922

theorem OMA.solution : OMA.R_oeis_a262922_R2_H2_R2_H1_R1.H1 := by
  intro R u T N hR hu hT hbound _ tail _ uniq hex few
  obtain ⟨n,hn,hflat,hpos,hprop⟩ := hex
  cases n with
  | zero => omega
  | succ x =>
    simp only [Nat.add_sub_cancel] at hn hflat hpos hprop
    have hx : N ≤ x := by omega
    have hw : ∃ w ≥ N, w % T = x % T ∧ g R u w ≠ 1 := by
      by_cases h : g R u x = 1
      · refine ⟨x+T, by omega, by simp, ?_⟩
        intro h'
        have he := add_step h
        have he' := add_step h'
        rw [show x+1+T=x+T+1 by omega] at hflat
        omega
      · exact ⟨x,hx,rfl,h⟩
    obtain ⟨h8,htwo⟩ := pattern (by omega) hx hw few
    subst T
    have middle (y : ℕ) (hy : N ≤ y) (hmod : y % 8 = x % 8) :
        (∀ i : ℕ, 1 ≤ i → i ≤ 7 → i ≠ 4 → g R u (y+i) = 1) ∧ g R u (y+4) ≠ 1 := by
      have adds (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 7) (hne : i ≠ 4) : g R u (y+i) = 1 := by
        by_contra h
        have := htwo (y+i) (by omega) h
        omega
      refine ⟨adds, ?_⟩
      obtain ⟨j,hj,hgj⟩ := four_hit R u (y+1)
      rw [Nat.add_assoc] at hgj
      have h := htwo _ (by omega) hgj
      have he : 1+j=4 := by omega
      rwa [he] at hgj
    obtain ⟨ha,h4⟩ := middle x hx rfl
    obtain ⟨hb,h12⟩ := middle (x+8) (by omega) (by omega)
    have hda := block ha h4
    have hdb := block hb h12
    have hfix : g R u (x+4+8) = g R u (x+4) := by
      apply lane hu (by omega) tail
      intro hr
      have := uniq x (x+4) hx (by omega) ⟨hpos,hprop⟩ hr
      omega
    rw [show x+8+4=x+4+8 by omega, hfix, show x+8+1=x+1+8 by omega,hflat] at hdb
    have hdpos : 0 < g R u (x+4) := Nat.gcd_pos_of_pos_right _ (by omega)
    have htail := tail x hx
    let s := sequence R u (x+8) - sequence R u x
    have hplus : sequence R u (x+8+8) = sequence R u (x+8) + s := by
      dsimp [s]
      rw [show x+8+8=x+2*8 by omega]
      omega
    have hp : 8*sequence R u (x+8) = s*(x+10) := by
      change 8 * sequence R u x = s*(x+2) at hprop
      rw [show x+10 = x+2+8 by omega,mul_add,← hprop]
      dsimp [s]
      omega
    exact arithmetic hR (by omega) hda hdb hplus hp
