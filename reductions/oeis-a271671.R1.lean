import OMAStatements.S_oeis_a271671

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/239292
-- Specialize the general moment pencil of shubhamphal to dimension eight.
-- Each row has been cleared of denominators. State zero counts unscaled walks.
-- The second task is a local annihilator of arbitrary twenty-step trajectories.
-- Its certificate uses http://www.koutschan.de/data/fcc1/fcc8_rec.txt

namespace OMA.R_oeis_a271671_R1

def H1 : Prop :=
  ∃ w : ℕ → Fin 21 → ℚ, (∀ n, w n 0 = (OMA.S_oeis_a271671.a n : ℚ)) ∧
    ∀ n : ℕ,
      let u := w n
      let v := w (n+1)
      let t : ℚ := ↑(n+1 : ℕ)
      t*v 0=t*(-112*u 1-168*u 2-28*u 5) ∧
      t*v 1=-v 1+t*(-4*u 0+21*u 2) ∧
      t*v 2=-v 2+t*(32*u 1+64*u 2+10*u 3+12*u 5+10*u 6+u 9) ∧
      t*v 3=-v 3+t*(144*u 2+64*u 3+3*u 4+60*u 6+12*u 7+6*u 10) ∧
      t*v 4=-v 4+t*(320*u 3+32*u 4+140*u 7+6*u 8+15*u 11) ∧
      t*v 5=-4*v 1-6*v 2-v 5+t*(-24*u 5-15*u 6-6*u 9) ∧
      t*v 6=-12*v 2-4*v 3-2*v 6+t*(-16*u 5-56*u 6-6*u 7-4*u 9-8*u 10) ∧
      t*v 7=-20*v 3-2*v 4-3*v 7+t*(-96*u 6-56*u 7-u 8-24*u 10-6*u 11) ∧
      t*v 8=-28*v 4-4*v 8+t*(-240*u 7-24*u 8-60*u 11) ∧
      4*t*v 9=-24*v 5-15*v 6-8*v 9+t*(-60*u 9-20*u 10-15*u 12) ∧
      4*t*v 10=-48*v 6-9*v 7-12*v 10+t*(-32*u 9-108*u 10-6*u 11-8*u 12-15*u 13) ∧
      4*t*v 11=-72*v 7-3*v 8-16*v 11+t*(-192*u 10-92*u 11-48*u 13-7*u 14) ∧
      3*t*v 12=-24*v 9-8*v 10-9*v 12+t*(-32*u 12-6*u 13-8*u 15) ∧
      3*t*v 13=-40*v 10-4*v 11-12*v 13+t*(-16*u 12-48*u 13-u 14-4*u 15-6*u 16) ∧
      3*t*v 14=-56*v 11-15*v 14+t*(-96*u 13-32*u 14-24*u 16) ∧
      8*t*v 15=-80*v 12-15*v 13-32*v 15+t*(-60*u 15-6*u 16-15*u 17) ∧
      8*t*v 16=-120*v 13-5*v 14-40*v 16+t*(-32*u 15-76*u 16-8*u 17-7*u 18) ∧
      5*t*v 17=-60*v 15-6*v 16-25*v 17+t*(-24*u 17-u 18-6*u 19) ∧
      5*t*v 18=-84*v 16-30*v 18+t*(-16*u 17-24*u 18-4*u 19) ∧
      12*t*v 19=-168*v 17-7*v 18-72*v 19+t*(-28*u 19-7*u 20) ∧
      t*v 20=-16*v 19-7*v 20

def H2 : Prop :=
  ∃ p : Fin 21 → Polynomial ℚ, (∀ i, (p i).natDegree ≤ 109) ∧ p 20 ≠ 0 ∧
    ∀ (n : ℕ) (z : ℕ → Fin 21 → ℚ), (∀ k : ℕ, k < 20 →
      let u := z k
      let v := z (k+1)
      let t : ℚ := ↑(n+k+1 : ℕ)
      t*v 0=t*(-112*u 1-168*u 2-28*u 5) ∧
      t*v 1=-v 1+t*(-4*u 0+21*u 2) ∧
      t*v 2=-v 2+t*(32*u 1+64*u 2+10*u 3+12*u 5+10*u 6+u 9) ∧
      t*v 3=-v 3+t*(144*u 2+64*u 3+3*u 4+60*u 6+12*u 7+6*u 10) ∧
      t*v 4=-v 4+t*(320*u 3+32*u 4+140*u 7+6*u 8+15*u 11) ∧
      t*v 5=-4*v 1-6*v 2-v 5+t*(-24*u 5-15*u 6-6*u 9) ∧
      t*v 6=-12*v 2-4*v 3-2*v 6+t*(-16*u 5-56*u 6-6*u 7-4*u 9-8*u 10) ∧
      t*v 7=-20*v 3-2*v 4-3*v 7+t*(-96*u 6-56*u 7-u 8-24*u 10-6*u 11) ∧
      t*v 8=-28*v 4-4*v 8+t*(-240*u 7-24*u 8-60*u 11) ∧
      4*t*v 9=-24*v 5-15*v 6-8*v 9+t*(-60*u 9-20*u 10-15*u 12) ∧
      4*t*v 10=-48*v 6-9*v 7-12*v 10+t*(-32*u 9-108*u 10-6*u 11-8*u 12-15*u 13) ∧
      4*t*v 11=-72*v 7-3*v 8-16*v 11+t*(-192*u 10-92*u 11-48*u 13-7*u 14) ∧
      3*t*v 12=-24*v 9-8*v 10-9*v 12+t*(-32*u 12-6*u 13-8*u 15) ∧
      3*t*v 13=-40*v 10-4*v 11-12*v 13+t*(-16*u 12-48*u 13-u 14-4*u 15-6*u 16) ∧
      3*t*v 14=-56*v 11-15*v 14+t*(-96*u 13-32*u 14-24*u 16) ∧
      8*t*v 15=-80*v 12-15*v 13-32*v 15+t*(-60*u 15-6*u 16-15*u 17) ∧
      8*t*v 16=-120*v 13-5*v 14-40*v 16+t*(-32*u 15-76*u 16-8*u 17-7*u 18) ∧
      5*t*v 17=-60*v 15-6*v 16-25*v 17+t*(-24*u 17-u 18-6*u 19) ∧
      5*t*v 18=-84*v 16-30*v 18+t*(-16*u 17-24*u 18-4*u 19) ∧
      12*t*v 19=-168*v 17-7*v 18-72*v 19+t*(-28*u 19-7*u 20) ∧
      t*v 20=-16*v 19-7*v 20) →
      ∑ i : Fin 21, (p i).eval (n : ℚ) * z i.val 0 = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271671.main := by
  rintro ⟨w, hw, hstep⟩ ⟨p, hp, htop, hkill⟩
  refine ⟨p, hp, htop, ?_⟩
  intro n
  have h := hkill n (fun j => w (n+j)) (by
    intro k _
    exact hstep (n+k))
  simpa only [hw] using h

end OMA.R_oeis_a271671_R1
