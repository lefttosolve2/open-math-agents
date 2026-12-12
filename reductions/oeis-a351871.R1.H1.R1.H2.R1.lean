import OMAReductions.R_oeis_a351871_R1_H1_R1

-- Reduction oeis-a351871.R1.H1.R1.H2.R1 of step oeis-a351871.R1.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a351871_R1_H1_R1_H2_R1

open OMA.S_oeis_a351871

private abbrev out (a b : ℕ) : ℕ := a.gcd b + (a + b) / a.gcd b

private def gAt (a b j : ℕ) : ℕ := (st a b j).1.gcd (st a b j).2

private def peak (a b j : ℕ) : ℕ := max (st a b j).1 (st a b j).2

private theorem odd_states {a b : ℕ} (ha : Odd a) (hb : Odd b) (j : ℕ) :
    Odd (st a b j).1 ∧ Odd (st a b j).2 := by
  induction j with
  | zero => exact ⟨ha, hb⟩
  | succ j ih =>
    obtain ⟨hx, hy⟩ := ih
    refine ⟨hy, ?_⟩
    let x := (st a b j).1
    let y := (st a b j).2
    let g := x.gcd y
    change Odd (g + (x + y) / g)
    have hg : Odd g := hx.of_dvd_nat (Nat.gcd_dvd_left x y)
    have hxq : Odd (x / g) := hx.of_dvd_nat
      ⟨g, (Nat.div_mul_cancel (Nat.gcd_dvd_left x y)).symm⟩
    have hyq : Odd (y / g) := hy.of_dvd_nat
      ⟨g, (Nat.div_mul_cancel (Nat.gcd_dvd_right x y)).symm⟩
    rw [Nat.add_div_of_dvd_right (show g ∣ x from Nat.gcd_dvd_left x y)]
    rw [Nat.odd_iff] at hg hxq hyq ⊢
    omega

private theorem state_shift (a b i p : ℕ) :
    st a b (i + p) = st (st a b i).1 (st a b i).2 p := by
  induction p with
  | zero => simp [st]
  | succ p ih => rw [Nat.add_succ, st, st, ih]

private theorem odd_not_dvd_eight {d : ℕ} (hd : Odd d) (h : 3 ≤ d) : ¬ d ∣ 8 := by
  intro hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 8) hdiv
  interval_cases d <;> norm_num at *

private theorem odd_gcd_cycle_three {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hab : a.gcd b = 1) : st a b 3 ≠ (a, b) := by
  let c := a + b + 1
  have hc : Odd c := by
    rw [Nat.odd_iff] at ha hb ⊢
    dsimp [c]
    omega
  have h₀ : out a b = c := by simp [out, hab, c, Nat.add_comm]
  intro h
  change (out b (out a b), out (out a b) (out b (out a b))) = (a, b) at h
  rw [h₀] at h
  have h₁ : out b c = a := congrArg Prod.fst h
  have h₂ : out c a = b := by simpa only [h₁] using congrArg Prod.snd h
  let g := b.gcd c
  let f := c.gcd a
  have hga : g ∣ b := Nat.gcd_dvd_left _ _
  have hgc : g ∣ c := Nat.gcd_dvd_right _ _
  have hfa : f ∣ a := Nat.gcd_dvd_right _ _
  have hfc : f ∣ c := Nat.gcd_dvd_left _ _
  have hgOdd := hb.of_dvd_nat hga
  have hfOdd := ha.of_dvd_nat hfa
  change g + (b + c) / g = a at h₁
  change f + (c + a) / f = b at h₂
  have hg3 : 3 ≤ g := by
    have hg1 := Nat.odd_iff.mp hgOdd
    by_contra! hlt
    have he : g = 1 := by omega
    simp only [he, Nat.div_one] at h₁
    dsimp [c] at h₁
    omega
  have hf3 : 3 ≤ f := by
    have hf1 := Nat.odd_iff.mp hfOdd
    by_contra! hlt
    have he : f = 1 := by omega
    simp only [he, Nat.div_one] at h₂
    dsimp [c] at h₂
    omega
  have hprodG := Nat.div_mul_cancel (Nat.dvd_add hga hgc)
  have hprodF := Nat.div_mul_cancel (Nat.dvd_add hfc hfa)
  have hgEq : (g + 1) * a + 1 = g ^ 2 + 2 * c := by
    have hcEq : c = a + b + 1 := rfl
    nlinarith only [hprodG, congrArg (fun t => t * g) h₁, hcEq]
  have hfEq : (f + 1) * b + 1 = f ^ 2 + 2 * c := by
    have hcEq : c = a + b + 1 := rfl
    nlinarith only [hprodF, congrArg (fun t => t * f) h₂, hcEq]
  have hg5 : 5 ≤ g := by
    by_contra! hlt
    have he : g = 3 := by have := Nat.odd_iff.mp hgOdd; omega
    rw [he] at hgEq
    have hdiff : 8 = 4 * a - 2 * c := by omega
    apply odd_not_dvd_eight hfOdd hf3
    rw [hdiff]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hfa _) (dvd_mul_of_dvd_right hfc _)
  have hf5 : 5 ≤ f := by
    by_contra! hlt
    have he : f = 3 := by have := Nat.odd_iff.mp hfOdd; omega
    rw [he] at hfEq
    have hdiff : 8 = 4 * b - 2 * c := by omega
    apply odd_not_dvd_eight hgOdd hg3
    rw [hdiff]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hga _) (dvd_mul_of_dvd_right hgc _)
  have hcop : f.Coprime g :=
    (Nat.Coprime.of_dvd_left hfa (show a.Coprime b from hab)).of_dvd_right hga
  have hne : f ≠ g := by
    intro he
    rw [he, Nat.Coprime, Nat.gcd_self] at hcop
    omega
  have hlarge : f * g ≤ c := Nat.le_of_dvd hc.pos (hcop.mul_dvd_of_dvd_of_dvd hfc hgc)
  have linear {u v : ℕ} (hu : 5 ≤ u) (hv : u ≤ v)
      (he : (u + 1) * v + 1 = u ^ 2 + 2 * c) : 3 * v + 3 ≤ 3 * u + c := by
    have hs : v + 1 - u + u = v + 1 := Nat.sub_add_cancel (by omega)
    have hmul : (u + 1) * (v + 1 - u) = 2 * c := by
      nlinarith only [he, congrArg (fun t => (u + 1) * t) hs]
    have hle := Nat.mul_le_mul_right (v + 1 - u) (show 6 ≤ u + 1 by omega)
    omega
  have hA := linear hg5 (show g ≤ a by rw [← h₁]; exact Nat.le_add_right _ _) hgEq
  have hB := linear hf5 (show f ≤ b by rw [← h₂]; exact Nat.le_add_right _ _) hfEq
  have hfg : 7 ≤ f ∨ 7 ≤ g := by
    have := Nat.odd_iff.mp hfOdd
    have := Nat.odd_iff.mp hgOdd
    omega
  have hsmall : f * g + 3 ≤ 3 * (f + g) := by
    have hcEq : c = a + b + 1 := rfl
    omega
  rcases hfg with hf | hg
  · have hm := Nat.mul_le_mul (show 4 ≤ f - 3 by omega) (show 2 ≤ g - 3 by omega)
    have hf' : f - 3 + 3 = f := Nat.sub_add_cancel (by omega)
    have hg' : g - 3 + 3 = g := Nat.sub_add_cancel (by omega)
    nlinarith only [hm, hsmall, congrArg (fun t => t * g) hf',
      congrArg (fun t => (f - 3) * t) hg', hf']
  · have hm := Nat.mul_le_mul (show 2 ≤ f - 3 by omega) (show 4 ≤ g - 3 by omega)
    have hf' : f - 3 + 3 = f := Nat.sub_add_cancel (by omega)
    have hg' : g - 3 + 3 = g := Nat.sub_add_cancel (by omega)
    nlinarith only [hm, hsmall, congrArg (fun t => t * g) hf',
      congrArg (fun t => (f - 3) * t) hg', hf']

private theorem growth_one {a b i : ℕ} (h : gAt a b i = 1) :
    peak a b i < peak a b (i + 1) := by
  let x := (st a b i).1
  let y := (st a b i).2
  change x.gcd y = 1 at h
  change max x y < max y (out x y)
  simp only [out, h, Nat.div_one]
  omega

private theorem growth_two {a b i : ℕ} (h : gAt a b i = 1) :
    peak a b i < peak a b (i + 2) := by
  let x := (st a b i).1
  let y := (st a b i).2
  change x.gcd y = 1 at h
  change max x y < max (out x y) _
  simp only [out, h, Nat.div_one]
  omega

private theorem growth_without_double {a b : ℕ} (p : ℕ) :
    ∀ i : ℕ, gAt a b i = 1 → gAt a b (i + p) = 1 →
      (∀ t < p, gAt a b (i + t) ≠ 1 → gAt a b (i + t + 1) = 1) →
      0 < p → peak a b i < peak a b (i + p) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro i hi hend hstep hp
    by_cases hone : p = 1
    · subst p
      exact growth_one hi
    by_cases hnext : gAt a b (i + 1) = 1
    · have htail : peak a b (i + 1) < peak a b (i + p) := by
        have he : i + 1 + (p - 1) = i + p := by omega
        rw [← he] at hend ⊢
        refine ih (p - 1) (by omega) (i + 1) hnext hend ?_ (by omega)
        intro t ht hbad
        simpa only [Nat.add_assoc, Nat.add_comm 1 t] using hstep (1 + t) (by omega)
          (by simpa only [Nat.add_assoc] using hbad)
      exact (growth_one hi).trans htail
    · have hnext₂ : gAt a b (i + 2) = 1 := by
        simpa only [Nat.add_assoc] using hstep 1 (by omega) hnext
      by_cases htwo : p = 2
      · subst p
        exact growth_two hi
      have htail : peak a b (i + 2) < peak a b (i + p) := by
        have he : i + 2 + (p - 2) = i + p := by omega
        rw [← he] at hend ⊢
        refine ih (p - 2) (by omega) (i + 2) hnext₂ hend ?_ (by omega)
        intro t ht hbad
        simpa only [Nat.add_assoc] using hstep (2 + t) (by omega)
          (by simpa only [Nat.add_assoc] using hbad)
      exact (growth_two hi).trans htail

def H1 : Prop := ∀ a b p : ℕ, Odd a → Odd b → a.gcd b = 1 → 4 ≤ p →
  (∃ j < p, gAt a b j ≠ 1 ∧ gAt a b (j + 1) ≠ 1) →
  (∃ j < p, gAt a b j = 1 ∧ gAt a b (j + 1) = 1) → st a b p ≠ (a, b)

def H2 : Prop := ∀ a b p : ℕ, Odd a → Odd b → a.gcd b = 1 → 4 ≤ p →
  (∃ j < p, gAt a b j ≠ 1 ∧ gAt a b (j + 1) ≠ 1) →
  (∀ j < p, gAt a b j = 1 → gAt a b (j + 1) ≠ 1) → st a b p ≠ (a, b)

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H1_R1.H2 := by
  intro h₁ h₂ x y _ _ hx hy i j hi hsame
  change gAt x y i = 1 at hi
  by_contra hne
  let lo := min i j
  let p := max i j - lo
  have hp : 0 < p := by dsimp [p, lo]; omega
  have hbase : st x y lo = st x y i := by
    rcases le_total i j with hij | hji
    · rw [show lo = i from min_eq_left hij]
    · rw [show lo = j from min_eq_right hji, ← hsame]
  have he : st x y (lo + p) = st x y lo := by
    have hmax : lo + p = max i j := by dsimp [p, lo]; omega
    rw [hmax]
    rcases le_total i j with hij | hji
    · rw [max_eq_right hij, show lo = i from min_eq_left hij, hsame]
    · rw [max_eq_left hji, show lo = j from min_eq_right hji, hsame]
  let a := (st x y lo).1
  let b := (st x y lo).2
  obtain ⟨ha, hb⟩ := odd_states hx hy lo
  have hg : a.gcd b = 1 := by dsimp [a, b]; rw [hbase]; exact hi
  have hpCycle : st a b p = (a, b) := by
    rw [state_shift] at he
    exact he.trans (Prod.eta _).symm
  have hg₀ : gAt a b 0 = 1 := hg
  have hgₚ : gAt a b p = 1 := by simp only [gAt, hpCycle]; exact hg
  have hpeak : peak a b p = peak a b 0 := by simp only [peak, hpCycle, st]
  have hp4 : 4 ≤ p := by
    by_contra! hlt
    interval_cases p
    · exact (Nat.ne_of_lt (growth_one hg₀)) hpeak.symm
    · exact (Nat.ne_of_lt (growth_two hg₀)) hpeak.symm
    · exact odd_gcd_cycle_three ha hb hg hpCycle
  have hdouble : ∃ t < p, gAt a b t ≠ 1 ∧ gAt a b (t + 1) ≠ 1 := by
    by_contra! h
    have hgt := growth_without_double p 0 hg₀ (by simpa using hgₚ) (by simpa using h) hp
    exact (Nat.ne_of_lt (by simpa using hgt : peak a b 0 < peak a b p)) hpeak.symm
  by_cases hadj : ∃ t < p, gAt a b t = 1 ∧ gAt a b (t + 1) = 1
  · exact h₁ a b p ha hb hg hp4 hdouble hadj hpCycle
  · push Not at hadj
    exact h₂ a b p ha hb hg hp4 hdouble hadj hpCycle

end OMA.R_oeis_a351871_R1_H1_R1_H2_R1
