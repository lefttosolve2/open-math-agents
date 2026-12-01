import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2.R3
-- Credit: @joffewilliam
-- The lines give at least as many joined pairs between A0 and A1. Cauchy–Schwarz yields an anchor
-- with many common neighbours in total, and a linear number of points share linearly many.

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R3.H1 := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_ge (3 / η ^ 2)
  refine ⟨η ^ 2 / 3, by positivity, N + 1, ?_⟩
  intro n hn A0 A1 hdis h0 h1 D hD huniq
  have hnN : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnN
  have hbig : 1 ≤ η ^ 2 / 3 * (n : ℝ) := by
    have h : 3 / η ^ 2 ≤ (n : ℝ) := hN.trans (le_trans (by linarith) hnN)
    rw [div_le_iff₀ (by positivity)] at h
    have e : η ^ 2 / 3 * (n : ℝ) = ((n : ℝ) * η ^ 2) / 3 := by ring
    rw [e]
    linarith
  obtain ⟨adj, hadj⟩ : ∃ adj : ℝ × ℝ → ℝ × ℝ → Prop, ∀ u q, adj u q ↔
      ∃ l ∈ D, u.2 = l.1 * u.1 + l.2 ∧ q.2 = l.1 * q.1 + l.2 :=
    ⟨fun u q => ∃ l ∈ D, u.2 = l.1 * u.1 + l.2 ∧ q.2 = l.1 * q.1 + l.2, fun _ _ => Iff.rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ × ℝ → ℝ, ∀ u q, f u q = if adj u q then 1 else 0 :=
    ⟨fun u q => if adj u q then 1 else 0, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ × ℝ → ℝ × ℝ → ℕ, ∀ u v,
      c u v = (A1.filter fun q => adj u q ∧ adj v q).card :=
    ⟨fun u v => (A1.filter fun q => adj u q ∧ adj v q).card, fun _ _ => rfl⟩
  have hcf : ∀ u v, (c u v : ℝ) = ∑ q ∈ A1, f u q * f v q := by
    intro u v
    rw [hc, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hf, hf, ite_zero_mul_ite_zero, mul_one]
  have hedges : (D.card : ℝ) ≤ ∑ q ∈ A1, ∑ u ∈ A0, f u q := by
    set E := (A0 ×ˢ A1).filter (fun e => adj e.1 e.2) with hE
    have hsum : (E.card : ℝ) = ∑ q ∈ A1, ∑ u ∈ A0, f u q := by
      rw [hE, ← Finset.sum_boole, Finset.sum_product, Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => (hf u q).symm
    have hsub : D ⊆ E.biUnion (fun e => D.filter fun l =>
        e.1.2 = l.1 * e.1.1 + l.2 ∧ e.2.2 = l.1 * e.2.1 + l.2) := by
      intro l hl
      obtain ⟨c0, c1⟩ := huniq l hl
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 <
        (A0.filter fun p => p.2 = l.1 * p.1 + l.2).card by omega)
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 <
        (A1.filter fun p => p.2 = l.1 * p.1 + l.2).card by omega)
      obtain ⟨haA, hal⟩ := Finset.mem_filter.1 ha
      obtain ⟨hqA, hql⟩ := Finset.mem_filter.1 hq
      refine Finset.mem_biUnion.2 ⟨(a, q), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨haA, hqA⟩, (hadj a q).2 ⟨l, hl, hal, hql⟩⟩,
        Finset.mem_filter.2 ⟨hl, hal, hql⟩⟩
    have hone : ∀ e ∈ E, (D.filter fun l =>
        e.1.2 = l.1 * e.1.1 + l.2 ∧ e.2.2 = l.1 * e.2.1 + l.2).card ≤ 1 := by
      intro e he
      obtain ⟨hp, _⟩ := Finset.mem_filter.1 he
      obtain ⟨haA, hqA⟩ := Finset.mem_product.1 hp
      refine Finset.card_le_one.2 fun l hl m hm => ?_
      obtain ⟨_, l1, l2⟩ := Finset.mem_filter.1 hl
      obtain ⟨_, m1, m2⟩ := Finset.mem_filter.1 hm
      have hx : e.1.1 - e.2.1 ≠ 0 := by
        intro h
        have hx : e.1.1 = e.2.1 := sub_eq_zero.1 h
        have hy : e.1.2 = e.2.2 := by rw [l1, l2, hx]
        have : e.1 = e.2 := Prod.ext hx hy
        exact Finset.disjoint_left.1 hdis haA (this ▸ hqA)
      have slope : (l.1 - m.1) * (e.1.1 - e.2.1) = 0 := by
        linear_combination -l1 + l2 + m1 - m2
      have s : l.1 = m.1 := sub_eq_zero.1 ((mul_eq_zero.1 slope).resolve_right hx)
      have t : l.2 = m.2 := by
        have h := l1.symm.trans m1
        rw [s] at h
        linarith
      exact Prod.ext s t
    have h := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul E _ 1 hone))
    rw [smul_eq_mul, Nat.mul_one] at h
    rw [← hsum]
    exact_mod_cast h
  have hDpos : (0 : ℝ) < D.card := lt_of_lt_of_le (mul_pos hη (pow_pos hn0 2)) hD
  have hA0 : A0.Nonempty := by
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (show 0 < D.card by exact_mod_cast hDpos)
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 <
      (A0.filter fun p => p.2 = l.1 * p.1 + l.2).card by
        rw [(huniq l hl).1]
        exact Nat.one_pos)
    exact ⟨a, (Finset.mem_filter.1 ha).1⟩
  obtain ⟨u0, hu0, hmax⟩ := A0.exists_max_image (fun u => ∑ v ∈ A0, (c u v : ℝ)) hA0
  have htot : (η * (n : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ v ∈ A0, (c u0 v : ℝ) := by
    have cs := sq_sum_le_card_mul_sum_sq (s := A1) (f := fun q => ∑ u ∈ A0, f u q)
    have expand : ∑ q ∈ A1, (∑ u ∈ A0, f u q) ^ 2
        = ∑ u ∈ A0, ∑ v ∈ A0, (c u v : ℝ) := by
      have a : ∀ q ∈ A1, (∑ u ∈ A0, f u q) ^ 2 = ∑ u ∈ A0, ∑ v ∈ A0, f u q * f v q :=
        fun q _ => by rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl a, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => (hcf u v).symm
    have bound : ∑ u ∈ A0, ∑ v ∈ A0, (c u v : ℝ)
        ≤ (A0.card : ℝ) * ∑ v ∈ A0, (c u0 v : ℝ) := by
      have h := Finset.sum_le_card_nsmul A0 (fun u => ∑ v ∈ A0, (c u v : ℝ)) _ hmax
      rwa [nsmul_eq_mul] at h
    rw [expand] at cs
    have s0 : 0 ≤ ∑ v ∈ A0, (c u0 v : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have c0 : (A0.card : ℝ) ≤ n := by exact_mod_cast h0
    have c1 : (A1.card : ℝ) ≤ n := by exact_mod_cast h1
    calc (η * (n : ℝ) ^ 2) ^ 2 ≤ (∑ q ∈ A1, ∑ u ∈ A0, f u q) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hη.le (sq_nonneg _)) (hD.trans hedges) 2
      _ ≤ (A1.card : ℝ) * ∑ u ∈ A0, ∑ v ∈ A0, (c u v : ℝ) := cs
      _ ≤ (n : ℝ) * ((n : ℝ) * ∑ v ∈ A0, (c u0 v : ℝ)) := by
          refine mul_le_mul c1 (bound.trans (mul_le_mul_of_nonneg_right c0 s0))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hn0.le
      _ = (n : ℝ) ^ 2 * ∑ v ∈ A0, (c u0 v : ℝ) := by ring
  have hS : η ^ 2 * (n : ℝ) ^ 2 ≤ ∑ v ∈ A0, (c u0 v : ℝ) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hn0 2)
    refine le_trans (le_of_eq ?_) htot
    ring
  set B := (A0.erase u0).filter (fun v => η ^ 2 / 3 * (n : ℝ) ≤ (c u0 v : ℝ)) with hB
  have hupper : ∑ v ∈ A0, (c u0 v : ℝ)
      ≤ (n : ℝ) * B.card + n + (n : ℝ) * (η ^ 2 / 3 * (n : ℝ)) := by
    have each : ∀ v ∈ A0, (c u0 v : ℝ) ≤ (if v ∈ B then (n : ℝ) else 0)
        + (if v = u0 then (n : ℝ) else 0) + η ^ 2 / 3 * (n : ℝ) := by
      intro v hv
      have cn : (c u0 v : ℝ) ≤ n := by
        have : c u0 v ≤ n := by
          rw [hc]
          exact (Finset.card_filter_le _ _).trans h1
        exact_mod_cast this
      have d0 : 0 ≤ η ^ 2 / 3 * (n : ℝ) := by positivity
      have i1 : 0 ≤ (if v ∈ B then (n : ℝ) else 0) := by
        split_ifs
        · exact hn0.le
        · exact le_rfl
      have i2 : 0 ≤ (if v = u0 then (n : ℝ) else 0) := by
        split_ifs
        · exact hn0.le
        · exact le_rfl
      by_cases e : v = u0
      · rw [if_pos e] at i2 ⊢
        linarith
      · by_cases b : v ∈ B
        · rw [if_pos b]
          linarith
        · have : (c u0 v : ℝ) < η ^ 2 / 3 * (n : ℝ) := not_le.1 fun h =>
            b (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨e, hv⟩, h⟩)
          linarith
    have h := Finset.sum_le_sum each
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_mem, Finset.sum_ite_eq' A0 u0, if_pos hu0, Finset.sum_const,
      nsmul_eq_mul] at h
    have hBA : A0 ∩ B = B := Finset.inter_eq_right.2 fun v hv =>
      Finset.mem_of_mem_erase (Finset.mem_filter.1 hv).1
    rw [hBA] at h
    have c0 : (A0.card : ℝ) ≤ n := by exact_mod_cast h0
    have m := mul_le_mul_of_nonneg_right c0 (show 0 ≤ η ^ 2 / 3 * (n : ℝ) by positivity)
    have e : (B.card : ℝ) * n = (n : ℝ) * B.card := mul_comm _ _
    linarith
  refine ⟨u0, hu0, B, fun v hv => Finset.mem_of_mem_erase (Finset.mem_filter.1 hv).1, ?_,
    fun v hv => Finset.ne_of_mem_erase (Finset.mem_filter.1 hv).1, fun v hv => ?_⟩
  · have h := hS.trans hupper
    refine le_of_mul_le_mul_left ?_ hn0
    have m := mul_le_mul_of_nonneg_left hbig hn0.le
    have e1 : η ^ 2 * (n : ℝ) ^ 2 = 3 * ((n : ℝ) * (η ^ 2 / 3 * (n : ℝ))) := by ring
    rw [e1] at h
    rw [mul_one] at m
    linarith
  · have h := (Finset.mem_filter.1 hv).2
    rw [hc] at h
    refine h.trans (Nat.cast_le.2 (Finset.card_le_card fun q hq => ?_))
    obtain ⟨hqA, a1, a2⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2 ⟨hqA, (hadj u0 q).1 a1, (hadj v q).1 a2⟩
