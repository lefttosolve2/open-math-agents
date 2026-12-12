import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1

-- Credit: @Cameron64
/- On 3N consecutive starts, use fourth moments of differences of adjacent
prime log sums. The first step removes every repeated position and the
long-interval lower bound. The second asks for signed cancellation in
the contribution from four distinct positions. -/

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1
open Filter Finset

def H1 : Prop := ∀ᶠ N : ℕ in atTop,
  let S := Icc (N^2) (N^2+3*N-1)
  let h := fun j : ℕ => 2^j * (N/2)
  let w := fun j : ℕ => 5*((j:ℝ)+1)*((j:ℝ)+2)/(h j:ℝ)
  let z := fun (x r t : ℕ) => if (x+t).Prime then
    (if t ≤ r then -Real.log (x+t:ℕ) else Real.log (x+t:ℕ)) else 0
  let F := fun (x r : ℕ) =>
    let T := Ioc 0 (r+r)
    ∑ i ∈ T, z x r i * ∑ j ∈ T.erase i, z x r j *
      ∑ k ∈ (T.erase i).erase j, z x r k * ∑ l ∈ ((T.erase i).erase j).erase k, z x r l
  let C := ∑ j ∈ range (Nat.log 2 (128*N)+1), (∑ x ∈ S, F x (h j)) * (w j)^4
  (((S.filter (fun x => (Ioc x (x+N)).filter Nat.Prime = ∅)).card):ℝ) ≤ 2*C + (N:ℝ)/16

def H2 : Prop := ∀ᶠ N : ℕ in atTop,
  let S := Icc (N^2) (N^2+3*N-1)
  let h := fun j : ℕ => 2^j * (N/2)
  let w := fun j : ℕ => 5*((j:ℝ)+1)*((j:ℝ)+2)/(h j:ℝ)
  let z := fun (x r t : ℕ) => if (x+t).Prime then
    (if t ≤ r then -Real.log (x+t:ℕ) else Real.log (x+t:ℕ)) else 0
  let F := fun (x r : ℕ) =>
    let T := Ioc 0 (r+r)
    ∑ i ∈ T, z x r i * ∑ j ∈ T.erase i, z x r j *
      ∑ k ∈ (T.erase i).erase j, z x r k * ∑ l ∈ ((T.erase i).erase j).erase k, z x r l
  let C := ∑ j ∈ range (Nat.log 2 (128*N)+1), (∑ x ∈ S, F x (h j)) * (w j)^4
  C ≤ (N:ℝ)/5

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Andrica.andrica_conjecture.ferreira_large_n.R3.lean#L360-L379 (via LTS Wiki)
lemma andrica_of_occupied_start {n m : ℕ} (hlo : m ^ 2 ≤ n.nth Nat.Prime)
    (occupied : ∃ x ∈ Finset.Ico (n.nth Nat.Prime) (n.nth Nat.Prime + m),
      ((Finset.Ioc x (x + m)).filter Nat.Prime).Nonempty) :
    Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  let p := n.nth Nat.Prime
  let q := (n + 1).nth Nat.Prime
  obtain ⟨x, hx, a, ha⟩ := occupied
  change x ∈ Finset.Ico p (p + m) at hx
  obtain ⟨hpx, hxp⟩ := Finset.mem_Ico.mp hx
  obtain ⟨ha', hprime⟩ := Finset.mem_filter.mp ha
  obtain ⟨hxa, hax⟩ := Finset.mem_Ioc.mp ha'
  have hqa : q ≤ a := by
    by_contra! h
    exact (not_le_of_gt (hpx.trans_lt hxa)) (Nat.le_nth_of_lt_nth_succ h hprime)
  have hshort : q < p + 2 * m := by omega
  change Real.sqrt q - Real.sqrt p < 1
  rw [sub_lt_iff_lt_add', Real.sqrt_lt' (by positivity)]
  have hqs : (q : ℝ) < p + 2 * (m : ℝ) := by exact_mod_cast hshort
  have hms : (m : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by exact_mod_cast hlo)
  nlinarith only [hqs, hms, Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Andrica.andrica_conjecture.ferreira_large_n.R3.lean#L383-L396 (via LTS Wiki)
lemma eventual_andrica_of_occupied_start
    (h : ∀ᶠ m : ℕ in atTop, ∀ p : ℕ, p.Prime → m ^ 2 ≤ p → p < (m + 1) ^ 2 →
      ∃ x ∈ Finset.Ico p (p + m), ((Finset.Ioc x (x + m)).filter Nat.Prime).Nonempty) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((M + 1) ^ 2)] with n hn
  let p := n.nth Nat.Prime
  let m := p.sqrt
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hnp : n ≤ p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
  have hm : M + 1 ≤ m := Nat.le_sqrt'.2 (hn.trans hnp)
  have hlo : m ^ 2 ≤ p := Nat.sqrt_le' p
  have hhi : p < (m + 1) ^ 2 := Nat.lt_succ_sqrt' p
  exact andrica_of_occupied_start hlo (hM m (by omega) p hp hlo hhi)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Andrica.andrica_conjecture.ferreira_large_n.R3.lean#L399-L417 (via LTS Wiki)
theorem eventual_andrica_of_local_window_count
    (h : ∀ᶠ m : ℕ in atTop,
      ((Finset.Icc (m ^ 2) (m ^ 2 + 3 * m - 1)).filter (fun x =>
        (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card < m) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  apply eventual_andrica_of_occupied_start
  filter_upwards [h] with m hcount
  intro p _ hlo hhi
  by_contra hn
  have htop : p ≤ m ^ 2 + 2 * m := by nlinarith
  have sub : Finset.Ico p (p + m) ⊆ (Finset.Icc (m ^ 2) (m ^ 2 + 3 * m - 1)).filter
      (fun x => (Finset.Ioc x (x + m)).filter Nat.Prime = ∅) := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo.trans hl, by omega⟩, ?_⟩
    exact Finset.not_nonempty_iff_eq_empty.mp (fun hne => hn ⟨x, hx, hne⟩)
  have hcard := Finset.card_le_card sub
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
  omega

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1.H1
  apply eventual_andrica_of_local_window_count
  filter_upwards [h1,h2,eventually_ge_atTop (1:ℕ)] with N ha hb hn
  dsimp only at ha hb
  have hlt : (((Icc (N^2) (N^2+3*N-1)).filter (fun x =>
      (Ioc x (x+N)).filter Nat.Prime = ∅)).card:ℝ) < (N:ℝ) :=
    ha.trans_lt (by linarith only [hb,show 0 < (N:ℝ) by positivity])
  exact_mod_cast hlt

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1
