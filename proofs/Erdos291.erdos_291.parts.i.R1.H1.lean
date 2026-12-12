import OMAReductions.R_Erdos291_erdos_291_parts_i_R1

-- Step Erdos291.erdos_291.parts.i.R1.H1: hypothesis H1 of reduction Erdos291.erdos_291.parts.i.R1
-- Credit: @ehsanmok
-- Lemmas OMA.steiner and OMA.numDvd reuse the merged proof of Erdos291.erdos_291.variants.steinerberger_generalization (by Value-DD).

-- Steinerberger's harmonic-denominator criterion. @Value-DD supplied the prime-power decomposition, reused by @ehsanmok in the merged H1. LocalSymmetry replaces the rational numerator argument with a direct integer double count and cancellation. OpenAI Codex, gpt-6.2-astra.
open Finset

private theorem transfer {p D d : ℕ} (hp : p.Prime) (hD : ¬ p ∣ D)
    (hdiv : ∀ j ∈ Icc 1 d, j ∣ D)
    (hs : p ∣ ∑ j ∈ Icc 1 d, D / j) :
    p ∣ ∑ j ∈ Icc 1 d, d.factorial / j := by
  have eq : D * (∑ j ∈ Icc 1 d, d.factorial / j) =
      d.factorial * (∑ j ∈ Icc 1 d, D / j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have h := mem_Icc.mp hj
    obtain ⟨a,ha⟩ := hdiv j hj
    obtain ⟨b,hb⟩ := Nat.dvd_factorial h.1 h.2
    rw [ha, hb, Nat.mul_div_cancel_left _ h.1, Nat.mul_div_cancel_left _ h.1]
    ac_rfl
  exact (hp.dvd_mul.mp (eq ▸ dvd_mul_of_dvd_right hs _)).resolve_left hD

theorem OMA.solution : OMA.R_Erdos291_erdos_291_parts_i_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  obtain ⟨n, hbn, hn1, hn⟩ := h (b + 1)
  refine ⟨n, ?_, by omega⟩
  change Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpL : p ∣ Erdos291.L n := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpn : p ≤ n := by
    by_contra hlt
    have he : (Erdos291.L n).factorization p = Nat.log p n := Nat.factorization_lcmUpto n hp
    have h1 : 1 ≤ Nat.log p n :=
      le_of_le_of_eq ((hp.dvd_iff_one_le_factorization (Nat.lcmUpto_ne_zero n)).1 hpL) he
    rw [Nat.log_of_lt (by omega)] at h1
    omega
  let e := Nat.log p n
  let b := p ^ e
  let J := Icc 1 (n / b)
  let L := Erdos291.L n
  let D := L / b
  have hb0 : 0 < b := pow_pos hp.pos _
  have hlcm (j : ℕ) (hj : j ∈ Icc 1 n) : j ∣ L := dvd_lcm (f := id) hj
  have hL0 : L ≠ 0 := Nat.lcmUpto_ne_zero n
  have he : L.factorization p = e := Nat.factorization_lcmUpto n hp
  have hD : ¬ p ∣ D := by have := Nat.not_dvd_ordCompl hp hL0; rwa [he] at this
  have hm (j : ℕ) (hj : j ∈ J) : b * j ∈ Icc 1 n := by
    have := mem_Icc.1 hj
    exact mem_Icc.2 ⟨Nat.mul_pos hb0 this.1, (Nat.mul_le_mul_left b this.2).trans (Nat.mul_div_le n b)⟩
  have hdiv (t : ℕ) (ht : t ∈ Icc 1 n \ J.image (b * ·)) : p ∣ L / t := by
    obtain ⟨ht, hB⟩ := mem_sdiff.1 ht
    have h := mem_Icc.1 ht
    have hLt := hlcm t ht
    rw [hp.dvd_iff_one_le_factorization ((Nat.div_pos (Nat.le_of_dvd (by omega) hLt) (by omega)).ne'),
      Nat.factorization_div hLt, Finsupp.coe_tsub, Pi.sub_apply, he]
    by_contra! hc
    obtain ⟨j, rfl⟩ := (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega : e ≤ t.factorization p)
    exact hB (mem_image.2 ⟨j, mem_Icc.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h),
      (Nat.le_div_iff_mul_le hb0).2 (by rw [mul_comm]; exact h.2)⟩, rfl⟩)
  apply hn p hp hpn
  apply transfer hp hD (fun j hj => Nat.dvd_div_of_mul_dvd (hlcm _ (hm j hj)))
  have hs := hpg.trans (Nat.gcd_dvd_left _ _)
  change p ∣ ∑ t ∈ Icc 1 n, L / t at hs
  rw [← sum_sdiff (image_subset_iff.2 hm), sum_image] at hs
  · simpa only [D, Nat.div_div_eq_div_mul] using
      (Nat.dvd_add_right (Finset.dvd_sum hdiv : p ∣ ∑ t ∈ _, L / t)).mp hs
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hb0
