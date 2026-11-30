import OMAReductions.R_Erdos770_erdos_770_parts_ii_R1
import Mathlib

-- Step Erdos770.erdos_770.parts.ii.R1.H1: hypothesis H1 of reduction Erdos770.erdos_770.parts.ii.R1
-- Credit: @shenxicao
-- liminf h = top iff every natural M is eventually <= h n. Apply the hypothesis with M + 2: for n >= N
-- a prime p > M + 2 divides i^n - 1 for all 2 <= i <= M + 2, hence divides the gcd defining any
-- candidate m < M; so no such m has gcd 1 and h n = sInf (...) >= M.

open Set ENat Filter

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R1.H1 := by
  intro hyp
  rw [ENat.eq_top_iff_forall_ge]
  intro M
  refine le_liminf_of_le (by isBoundedDefault) ?_
  obtain ⟨N, hN⟩ := hyp (M + 2) (by omega)
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨p, hp, hpM, hdiv⟩ := hN n hn
  unfold Erdos770.h
  apply le_sInf
  rintro m ⟨hm2, hgcd⟩
  by_contra hlt
  push_neg at hlt
  have hmtop : m ≠ ⊤ := ne_top_of_lt hlt
  have hk : m.toNat < M := by
    have := ENat.natCast_toNat hmtop
    rw [← this] at hlt
    exact_mod_cast hlt
  have hpd : p ∣ ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id := by
    apply Finset.dvd_gcd
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    rw [Finset.mem_Icc] at hi
    have hmod := hdiv i hi.1 (by omega)
    have hdm := Nat.div_add_mod (i ^ n) p
    rw [hmod] at hdm
    exact Dvd.intro _ (Nat.sub_eq_of_eq_add hdm.symm).symm
  rw [hgcd] at hpd
  exact hp.one_lt.ne' (Nat.dvd_one.mp hpd)
