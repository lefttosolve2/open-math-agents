import OMAReductions.R_oeis_a048820_R1

/-! Each surviving Stern–Brocot interval has endpoints a/b and c/d.
The dyadic ordinate interval is [j/2^n,(j+1)/2^n]. A cell is discarded
when its ordinate interval misses the range of (4+x)/(12-5x) on the cell.
The witnesses below the seed depth are finite integer computations.
Credit: @Oceanswave. -/

namespace OMA.R_oeis_a048820_R1_H3_R1
open Set OMA.S_oeis_a048820

/-- A singleton frontier eventually returns to a singleton at a greater depth. -/
def H1 : Prop :=
  let layer : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Nat.rec [(0,1,1,1,0)] fun n prev =>
      (prev.flatMap fun (a,b,c,d,j) =>
        [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]).filter fun (a,b,c,d,j) =>
        decide (j*(12*d-5*c) ≤ 2^(n+1)*(4*d+c) ∧
          2^(n+1)*(4*b+a) ≤ (j+1)*(12*b-5*a))
  ∀ n : ℕ, 90 ≤ n → (layer n).length=1 → ∃ m : ℕ, n < m ∧ (layer m).length=1

/-- Every crossing belongs to the dyadic ordinate range of some surviving cell. -/
def H2 : Prop :=
  let layer : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Nat.rec [(0,1,1,1,0)] fun n prev =>
      (prev.flatMap fun (a,b,c,d,j) =>
        [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]).filter fun (a,b,c,d,j) =>
        decide (j*(12*d-5*c) ≤ 2^(n+1)*(4*d+c) ∧
          2^(n+1)*(4*b+a) ≤ (j+1)*(12*b-5*a))
  ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f → ∀ x ∈ Icc (0:ℝ) 1,
    f x = (4+x)/(12-5*x) → ∀ n : ℕ, ∃ u ∈ layer n,
      (u.2.2.2.2:ℝ) ≤ 2^n*f x ∧ 2^n*f x ≤ u.2.2.2.2+1

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro returns covers f hf x hx cx y hy cy
  let layer : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Nat.rec [(0,1,1,1,0)] fun n prev =>
      (prev.flatMap fun (a,b,c,d,j) =>
        [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]).filter fun (a,b,c,d,j) =>
        decide (j*(12*d-5*c) ≤ 2^(n+1)*(4*d+c) ∧
          2^(n+1)*(4*b+a) ≤ (j+1)*(12*b-5*a))
  change ∀ n : ℕ, 90 ≤ n → (layer n).length=1 → ∃ m : ℕ, n < m ∧ (layer m).length=1 at returns
  change ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f → ∀ x ∈ Icc (0:ℝ) 1,
    f x = (4+x)/(12-5*x) → ∀ n : ℕ, ∃ u ∈ layer n,
      (u.2.2.2.2:ℝ) ≤ 2^n*f x ∧ 2^n*f x ≤ u.2.2.2.2+1 at covers
  have seed : (layer 90).length=1 := by decide +kernel
  have often (N : ℕ) : ∃ n : ℕ, N≤n ∧ 90≤n ∧ (layer n).length=1 := by
    induction N with
    | zero => exact ⟨90,by decide,by decide,seed⟩
    | succ N ih =>
      obtain ⟨n,hn,lo,len⟩ := ih
      obtain ⟨m,lt,len'⟩ := returns n lo len
      exact ⟨m,by omega,by omega,len'⟩
  have same : f x = f y := by
    by_contra ne
    have gap : 0 < |f x-f y| := abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨N,hN⟩ := exists_nat_gt (1/|f x-f y|)
    obtain ⟨n,hn,_,len⟩ := often N
    obtain ⟨u,one⟩ := List.length_eq_one_iff.mp len
    obtain ⟨ux,hux,lx,ux'⟩ := covers f hf x ⟨hx.1.le,hx.2.le⟩ cx n
    obtain ⟨uy,huy,ly,uy'⟩ := covers f hf y ⟨hy.1.le,hy.2.le⟩ cy n
    rw [one,List.mem_singleton] at hux huy
    subst ux
    subst uy
    have ab : (2:ℝ)^n*|f x-f y| ≤ 1 := by
      rw [← abs_of_nonneg (show 0≤(2:ℝ)^n by positivity),← abs_mul,mul_sub]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have far : (1:ℝ)/|f x-f y| < 2^n :=
      hN.trans_le (by exact_mod_cast (hn.trans Nat.lt_two_pow_self.le))
    exact (not_lt_of_ge ab) ((div_lt_iff₀ gap).mp far)
  rw [cx,cy] at same
  have cross := (div_eq_div_iff (show 12-5*x≠0 by linarith [hx.2])
    (show 12-5*y≠0 by linarith [hy.2])).mp same
  nlinarith

end OMA.R_oeis_a048820_R1_H3_R1
