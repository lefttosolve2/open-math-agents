import OMAStatements.S_mo_214358

-- Credit: @para1lel

namespace OMA.R_mo_214358_R1

open Filter OMA.S_mo_214358

private theorem residue_preserves {n p q z : ℕ} {f : ℕ → ℕ}
    (hpq : p ∣ q) (hz : z ∈ Finset.Icc 1 n)
    (h : ∀ t ∈ Finset.Icc 1 n, f t = f ((t - 1) % p + 1)) :
    f z = f ((z - 1) % q + 1) := by
  have hz' : (z - 1) % q + 1 ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc] at hz ⊢
    have := Nat.mod_le (z - 1) q
    omega
  calc
    f z = f ((z - 1) % p + 1) := h z hz
    _ = f (((z - 1) % q + 1 - 1) % p + 1) := by
      simp [Nat.mod_mod_of_dvd _ hpq]
    _ = f ((z - 1) % q + 1) := (h _ hz').symm

private theorem count_residues {n q : ℕ} (hq : 0 < q) (P : ℕ → Prop)
    [DecidablePred P] (h : ∀ z ∈ Finset.Icc 1 n, P z → P ((z - 1) % q + 1)) :
    ((Finset.Icc 1 n).filter P).card ≤
      ((n - 1) / q + 1) * ((Finset.Icc 1 (min n q)).filter P).card := by
  rw [← Finset.card_range ((n - 1) / q + 1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun z => ((z - 1) / q, (z - 1) % q + 1)) ?_ ?_
  · intro z hz
    obtain ⟨hIn, hP⟩ := Finset.mem_filter.mp hz
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIn
    have hdiv := Nat.div_le_div_right (c := q) (show z - 1 ≤ n - 1 by omega)
    have hmod := Nat.mod_lt (z - 1) hq
    have hrem := Nat.mod_le (z - 1) q
    have hBlock : (z - 1) / q < (n - 1) / q + 1 := by omega
    have hResidue : (z - 1) % q + 1 ∈ Finset.Icc 1 (min n q) :=
      Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hBlock,
      Finset.mem_filter.mpr ⟨hResidue, h z hIn hP⟩⟩
  · intro x hx y hy hxy
    have hx1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hy1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    have hdiv := congrArg Prod.fst hxy
    have hmod := congrArg Prod.snd hxy
    change (x - 1) / q = (y - 1) / q at hdiv
    change (x - 1) % q + 1 = (y - 1) % q + 1 at hmod
    have hSame : x - 1 = y - 1 := by
      rw [← Nat.mod_add_div (x - 1) q, ← Nat.mod_add_div (y - 1) q, hdiv,
        Nat.add_right_cancel hmod]
    omega

private theorem count_fibers (A : Finset (ℕ × ℕ)) (B : Finset ℕ)
    (P : (ℕ × ℕ) × ℕ → Prop) [DecidablePred P] :
    ((A ×ˢ B).filter P).card = ∑ xy ∈ A, (B.filter fun z => P (xy, z)).card := by
  rw [← Finset.card_sigma]
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn (fun t => ⟨t.1, t.2⟩) ?_ ?_
    · intro t ht
      obtain ⟨hIn, hP⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp hIn).1,
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hIn).2, hP⟩⟩
    · intro x _ y _ hxy
      injection hxy with h1 h2
      exact Prod.ext h1 h2
  · refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2)) ?_ ?_
    · intro t ht
      obtain ⟨hxy, hFiber⟩ := Finset.mem_sigma.mp ht
      obtain ⟨hz, hP⟩ := Finset.mem_filter.mp hFiber
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxy, hz⟩, hP⟩
    · intro x _ y _ hxy
      exact Sigma.ext (congrArg Prod.fst hxy) (heq_of_eq (congrArg Prod.snd hxy))

private theorem fraction_le_one (n : ℕ) (op : ℕ → ℕ → ℕ) : distribFraction n op ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, distribFraction]
  unfold distribFraction
  have hPos : 0 < (n : ℝ) ^ 3 := by positivity
  apply (div_le_iff₀ hPos).2
  rw [one_mul]
  have hCard := Finset.card_filter_le (s :=
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ Finset.Icc 1 n))
    (p := fun t => op t.1.1 (op t.1.2 t.2) = op (op t.1.1 t.1.2) (op t.1.1 t.2))
  calc
    _ ≤ (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ Finset.Icc 1 n).card : ℝ) := by
      exact_mod_cast hCard
    _ = (n : ℝ) ^ 3 := by simp [Finset.card_product, Nat.card_Icc, Nat.cast_mul, pow_succ]

/-- Each row repeats with the period given by its first visit to the last element. -/
def H1 : Prop :=
  ∀ n (op : ℕ → ℕ → ℕ), 1 ≤ n → IsBadLaver n op →
    ∃ p : ℕ → ℕ, p n = n ∧
      (∀ x ∈ Finset.Icc 1 (n - 1),
        p x = sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ op x j = n}) ∧
      ∀ x ∈ Finset.Icc 1 n, 0 < p x ∧ p x ≤ n ∧
        ∀ z ∈ Finset.Icc 1 n, op x z = op x ((z - 1) % p x + 1)

/-- A weighted count on the first joint period of each row pair is small cofinally.
Each matching residue is charged at most one occurrence in every block. -/
def H2 : Prop :=
  ∀ op : ℕ → ℕ → ℕ → ℕ, (∀ n, 1 ≤ n → IsBadLaver n (op n)) →
    ∀ p : ℕ → ℕ → ℕ,
      (∀ n, 1 ≤ n → p n n = n ∧ ∀ x ∈ Finset.Icc 1 (n - 1),
        p n x = sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ op n x j = n}) →
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n : ℕ, max 1 M ≤ n ∧
        let budget := ∑ xy ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
          let q := (p n xy.1).lcm (p n xy.2)
          ((n - 1) / q + 1) * ((Finset.Icc 1 (min n q)).filter (fun z =>
            op n xy.1 (op n xy.2 z) = op n (op n xy.1 xy.2) (op n xy.1 z))).card
        (budget : ℝ) ≤ ε * (n : ℝ) ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_214358.main := by
  classical
  intro hRows hBudget op hOp
  let p : ℕ → ℕ → ℕ := fun n => if hn : 1 ≤ n then (hRows n (op n) hn (hOp n hn)).choose
    else fun _ => 0
  have hp n (hn : 1 ≤ n) : p n n = n ∧
      (∀ x ∈ Finset.Icc 1 (n - 1), p n x = sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ op n x j = n}) ∧
      ∀ x ∈ Finset.Icc 1 n, 0 < p n x ∧ p n x ≤ n ∧
        ∀ z ∈ Finset.Icc 1 n, op n x z = op n x ((z - 1) % p n x + 1) := by
    simp only [p, dif_pos hn]
    exact (hRows n (op n) hn (hOp n hn)).choose_spec
  have hNonneg : ∀ n : ℕ, 0 ≤ distribFraction n (op n) := by
    intro n
    unfold distribFraction
    positivity
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) ?_
  · have hBound : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·)
        (fun n => distribFraction n (op n)) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall hNonneg)⟩
    apply liminf_le_of_frequently_le _ hBound
    apply frequently_atTop.mpr
    intro M
    obtain ⟨n, hLarge, hSmall⟩ := hBudget op hOp p
      (fun n hn => ⟨(hp n hn).1, (hp n hn).2.1⟩) ε hε M
    have hn := (le_max_left 1 M).trans hLarge
    refine ⟨n, (le_max_right 1 M).trans hLarge, ?_⟩
    unfold distribFraction
    have hnReal : 0 < (n : ℝ) ^ 3 := by positivity
    apply (div_le_iff₀ hnReal).2
    rw [count_fibers]
    refine le_trans ?_ hSmall
    exact_mod_cast Finset.sum_le_sum fun xy hxy => by
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨hxPos, _, hxRep⟩ := (hp n hn).2.2 xy.1 hx
      obtain ⟨hyPos, _, hyRep⟩ := (hp n hn).2.2 xy.2 hy
      let q := (p n xy.1).lcm (p n xy.2)
      have hq : 0 < q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hxPos.ne' hyPos.ne')
      apply count_residues hq
      intro z hz hEq
      have hX := residue_preserves (Nat.dvd_lcm_left (p n xy.1) (p n xy.2)) hz hxRep
      have hY := residue_preserves (Nat.dvd_lcm_right (p n xy.1) (p n xy.2)) hz hyRep
      exact (congrArg (op n xy.1) hY.symm).trans
        (hEq.trans (congrArg (op n (op n xy.1 xy.2)) hX))
  · exact le_liminf_of_le (isCoboundedUnder_ge_of_le (atTop : Filter ℕ)
      (fun n => fraction_le_one n (op n))) (Eventually.of_forall hNonneg)

end OMA.R_mo_214358_R1
