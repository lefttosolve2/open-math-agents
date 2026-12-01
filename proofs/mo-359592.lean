import OMAStatements.S_mo_359592

-- Problem: Double Diophantine approximation
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_359592.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO359592

open OMA.S_mo_359592

noncomputable def top (n : ℕ) : ℝ := (((n : ℝ) - 1) / n) ^ 2

theorem greatest_below {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∃ z, IsGreatest {x | ProductAt n x ∧ x ≤ a} z := by
  let S : Set ℝ := {x | ProductAt n x ∧ x ≤ a}
  let f : Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1) → ℝ :=
    fun v => ((v.1.val : ℝ) / v.2.1.val) * ((v.2.2.1.val : ℝ) / v.2.2.2.val)
  have hfin : S.Finite := by
    apply (Set.finite_range f).subset
    intro x hx
    obtain ⟨p, q, r, s, hp, hq, hr, hs, he⟩ := hx.1
    exact ⟨(⟨p, by omega⟩, ⟨q, by omega⟩, ⟨r, by omega⟩, ⟨s, by omega⟩), he.symm⟩
  have hzero : ProductAt n 0 :=
    ⟨0, 1, 0, 1, by decide, hn, by decide, hn, by norm_num⟩
  have hne : S.Nonempty := ⟨0, hzero, ha.le⟩
  refine ⟨sSup S, ?_, ?_⟩
  · change sSup S ∈ S
    exact hne.csSup_mem hfin
  · intro x hx
    exact le_csSup hfin.bddAbove hx

theorem factor_le {p q n : ℕ} (hp : p < q) (hq : q ≤ n) :
    (p : ℝ) / q ≤ ((n : ℝ) - 1) / n := by
  have hQ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hstep : (p : ℝ) + 1 ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hp)
  have hqn : (q : ℝ) ≤ n := by exact_mod_cast hq
  apply (div_le_div_iff₀ hQ hN).2
  nlinarith [mul_le_mul_of_nonneg_right hstep hN.le]

theorem product_le_top {n : ℕ} {x : ℝ} (hx : ProductAt n x) : x ≤ top n := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, rfl⟩ := hx
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [top, pow_two]
  exact mul_le_mul (factor_le hp hq) (factor_le hr hs) (by positivity)
    (div_nonneg (sub_nonneg.mpr hN) (Nat.cast_nonneg n))

theorem grid_product {n p : ℕ} (hn : 0 < n) (hp : p < n) :
    ProductAt n ((p : ℝ) / n * (((n : ℝ) - 1) / n)) := by
  refine ⟨p, n, n-1, n, hp, le_rfl, by omega, le_rfl, ?_⟩
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]

theorem top_product {n : ℕ} (hn : 0 < n) : ProductAt n (top n) := by
  have h := grid_product hn (show n-1 < n by omega)
  simpa only [top, pow_two, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] using h

theorem top_lt_one {n : ℕ} (hn : 0 < n) : top n < 1 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let b := ((n : ℝ) - 1) / n
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hN1) hN.le
  have hb1 : b < 1 := (div_lt_iff₀ hN).2 (by linarith)
  change b ^ 2 < 1
  nlinarith [mul_pos (sub_pos.mpr hb1) (show 0 < 1 + b by linarith)]

theorem error_lt_gap {n : ℕ} (hn : 0 < n) {a z : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hz : IsGreatest {x | ProductAt n x ∧ x ≤ a} z) : a - z < 1 - top n := by
  by_cases ht : top n ≤ a
  · have htz : top n ≤ z := hz.2 ⟨top_product hn, ht⟩
    linarith
  have hat : a < top n := lt_of_not_ge ht
  have hn2 : 1 < n := by
    by_contra! h
    have hn1 : n = 1 := by omega
    subst n
    norm_num [top] at hat
    linarith
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) < n := by exact_mod_cast hn2
  let h := ((n : ℝ) - 1) / (n : ℝ) ^ 2
  have hh : 0 < h := div_pos (sub_pos.mpr hN1) (sq_pos_of_pos hN)
  have htop : ((n : ℝ) - 1) * h = top n := by
    dsimp [h, top]
    field_simp [ne_of_gt hN]
  have hy : a / h < (n : ℝ) - 1 := (div_lt_iff₀ hh).2 (by rwa [htop])
  let p := ⌊a / h⌋₊
  have hfloor : (p : ℝ) ≤ a / h := Nat.floor_le (div_nonneg ha.le hh.le)
  have hceil : a / h < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpR : (p : ℝ) < n := by linarith
  have hp : p < n := by exact_mod_cast hpR
  have hgrid : (p : ℝ) * h = (p : ℝ) / n * (((n : ℝ) - 1) / n) := by
    dsimp [h]
    field_simp [ne_of_gt hN]
  have hprod : ProductAt n ((p : ℝ) * h) := by
    rw [hgrid]
    exact grid_product hn hp
  have hle : (p : ℝ) * h ≤ a := (le_div_iff₀ hh).1 hfloor
  have hlt : a < ((p : ℝ) + 1) * h := (div_lt_iff₀ hh).1 hceil
  have hmax : (p : ℝ) * h ≤ z := hz.2 ⟨hprod, hle⟩
  have hid : 1 - top n - h = 1 / (n : ℝ) := by
    dsimp [h, top]
    field_simp [ne_of_gt hN]
    ring
  have hgap : h ≤ 1 - top n := by linarith [one_div_pos.mpr hN]
  linarith [show a - z < h by nlinarith only [hlt, hmax]]

theorem gap_le_upper {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ upperBounds (Errors n)) :
    1 - top n ≤ u := by
  by_contra! h
  let m := max (u + top n) (top n)
  have hm : m < 1 := max_lt (by linarith) (top_lt_one hn)
  have hTm : top n ≤ m := le_max_right _ _
  have hum : u + top n ≤ m := le_max_left _ _
  have ht0 : 0 ≤ top n := sq_nonneg _
  let a := (m + 1) / 2
  have hma : m < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hmax : IsGreatest {x | ProductAt n x ∧ x ≤ a} (top n) :=
    ⟨⟨top_product hn, hTm.trans hma.le⟩, by intro x hx; exact product_le_top hx.1⟩
  have he : a - top n ∈ Errors n :=
    ⟨a, by linarith, ha1, top n, hmax, rfl⟩
  have := hu he
  linarith

end MO359592

theorem OMA.solution : type_of% @OMA.S_mo_359592.main := by
  intro n hn
  refine ⟨fun _ ha _ => MO359592.greatest_below hn ha, ?_, ?_⟩
  · intro e he
    obtain ⟨a, ha, ha1, z, hz, rfl⟩ := he
    exact (MO359592.error_lt_gap hn ha ha1 hz).le
  · intro u hu
    exact MO359592.gap_le_upper hn hu
