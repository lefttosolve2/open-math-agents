import OMAStatements.S_oeis_a368609

open Finset
open OMA.S_oeis_a368609

private lemma aux_divisor_split {p e d : ℕ} (hp : p.Prime)
    (he3p : e < 3 * p) (heodd : e % 2 = 1)
    (hd : d ∣ p * e) : d ≤ p ∨ e ≤ d := by
  by_contra h
  have hpd : p < d := by omega
  have hde : d < e := by omega
  have he3d : e < 3 * d := by omega
  have htwo : ¬ 2 ∣ e := by
    intro he
    obtain ⟨q, hq⟩ := he
    omega
  by_cases hpdvd : p ∣ d
  · obtain ⟨c, hc⟩ := hpdvd
    have hc2 : 2 ≤ c := by
      by_contra hn
      have hcle : c ≤ 1 := by omega
      have hle : p * c ≤ p := by
        calc
          p * c ≤ p * 1 := Nat.mul_le_mul_left p hcle
          _ = p := by ring
      omega
    have hpc : p * c < p * 3 := by
      calc
        p * c = d := hc.symm
        _ < e := hde
        _ < 3 * p := he3p
        _ = p * 3 := by ring
    have hc3 : c < 3 := by nlinarith
    have hcval : c = 2 := by omega
    obtain ⟨q, hq⟩ := hd
    have heq : p * e = p * (2 * q) := by
      calc
        p * e = d * q := hq
        _ = p * (2 * q) := by rw [hc, hcval]; ring
    apply htwo
    exact ⟨q, Nat.eq_of_mul_eq_mul_left hp.pos heq⟩
  · obtain ⟨q, hq⟩ := hd
    have hpq : p ∣ d * q := ⟨e, hq.symm⟩
    have hpq' : p ∣ q := by
      rcases hp.dvd_mul.mp hpq with h | h
      · exact False.elim (hpdvd h)
      · exact h
    obtain ⟨c, hc⟩ := hpq'
    have heq : e = d * c := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * e = d * q := hq
        _ = p * (d * c) := by rw [hc]; ring
    have hd0 : 0 < d := by omega
    have hc2 : 2 ≤ c := by
      by_contra hn
      have hcle : c ≤ 1 := by omega
      have hle : d * c ≤ d := by
        calc
          d * c ≤ d * 1 := Nat.mul_le_mul_left d hcle
          _ = d := by ring
      omega
    have hdc : d * c < d * 3 := by
      calc
        d * c = e := heq.symm
        _ < 3 * d := he3d
        _ = d * 3 := by ring
    have hc3 : c < 3 := by nlinarith
    have hcval : c = 2 := by omega
    apply htwo
    refine ⟨d, ?_⟩
    calc
      e = d * c := heq
      _ = 2 * d := by rw [hcval]; ring

private lemma aux_noMiddle {p e : ℕ} (hp : p.Prime)
    (he2p : 2 * p < e) (he3p : e < 3 * p) (heodd : e % 2 = 1) :
    NoMiddle (p * e) := by
  have he0 : 0 < e := by omega
  refine ⟨Nat.mul_pos hp.pos he0, ?_⟩
  intro d hd hbad
  rcases aux_divisor_split hp he3p heodd hd with hdp | hed
  · have hdd : d ^ 2 ≤ p ^ 2 := by nlinarith
    have hpe : 2 * p ^ 2 < p * e := by nlinarith
    have hlt : 2 * d ^ 2 < p * e := by nlinarith
    exact (not_le_of_gt hlt) hbad.1
  · have hpe : 2 * (p * e) ≤ e ^ 2 := by nlinarith
    have hed2 : e ^ 2 ≤ d ^ 2 := by nlinarith
    have hle : 2 * (p * e) ≤ d ^ 2 := by omega
    exact (not_lt_of_ge hle) hbad.2

private lemma aux_width_zero {p e k : ℕ} (hp : p.Prime)
    (he3p : e < 3 * p) (heodd : e % 2 = 1)
    (hlow : 2 * p ≤ k) (hhigh : k < e) : width (p * e) k = 0 := by
  unfold width
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro d hd hd'
  have hdk := (mem_Icc.mp hd).2
  rcases hd' with ⟨hkd, hdn⟩
  rcases aux_divisor_split hp he3p heodd hdn with hdp | hed
  · omega
  · omega

private lemma aux_width_one {p e : ℕ} (hp : p.Prime)
    (he2p : 2 * p < e) (he3p : e < 3 * p) (heodd : e % 2 = 1) :
    width (p * e) (2 * p - 1) = 1 := by
  have hf :
      ((Icc 1 (2 * p - 1)).filter
        fun d => 2 * p - 1 < 2 * d ∧ d ∣ p * e) = {p} := by
    ext d
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨_, hdk⟩, hkd, hdn⟩
      rcases aux_divisor_split hp he3p heodd hdn with hdp | hed
      · omega
      · omega
    · intro h
      subst d
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      exact ⟨e, rfl⟩
  unfold width
  rw [hf]
  exact card_singleton p

private lemma aux_inRow_le {n k : ℕ} (hk : InRow n k) : k ≤ 2 * n := by
  calc
    k ≤ k * (k + 1) := by nlinarith [hk.1]
    _ ≤ 2 * n := hk.2

private lemma aux_inRow_lt {p e k : ℕ} (hp0 : 0 < p)
    (he2p : 2 * p < e) (hk : InRow (p * e) k) : k < e := by
  have he0 : 0 < e := by omega
  by_contra h
  have hek : e ≤ k := by omega
  have hlt : 2 * (p * e) < e * e := by
    calc
      2 * (p * e) = (2 * p) * e := by ring
      _ < e * e := mul_lt_mul_of_pos_right he2p he0
  have hle : e * e ≤ k * (k + 1) := by
    calc
      e * e ≤ k * k := Nat.mul_le_mul hek hek
      _ ≤ k * (k + 1) := by nlinarith
  have hcontra : 2 * (p * e) < k * (k + 1) := lt_of_lt_of_le hlt hle
  exact (not_le_of_gt hcontra) hk.2

private lemma aux_inRow_two {p e : ℕ} (hp0 : 0 < p)
    (he2p : 2 * p < e) : InRow (p * e) (2 * p) := by
  refine ⟨by omega, ?_⟩
  have h : (2 * p) * (2 * p + 1) ≤ (2 * p) * e :=
    Nat.mul_le_mul_left (2 * p) (by omega)
  convert h using 1
  all_goals ring

private lemma aux_inRow_last {p e : ℕ} (hp0 : 0 < p)
    (he2p : 2 * p < e) : InRow (p * e) (2 * p - 1) := by
  refine ⟨by omega, ?_⟩
  have hsub : 2 * p - 1 + 1 = 2 * p := by omega
  rw [hsub]
  have h : (2 * p - 1) * (2 * p) ≤ e * (2 * p) :=
    Nat.mul_le_mul_right (2 * p) (by omega)
  convert h using 1
  all_goals ring

private lemma aux_ceil_shift (r p : ℕ) (hp0 : 0 < p) :
    ⌈(r : ℝ) + ((p : ℝ) + 1) / (2 * (p : ℝ))⌉ = (r : ℤ) + 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : 1 ≤ p := hp0
  have hpR1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hf0 : 0 < ((p : ℝ) + 1) / (2 * (p : ℝ)) := by positivity
  have hf1 : ((p : ℝ) + 1) / (2 * (p : ℝ)) ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < 2 * (p : ℝ))).mpr
    linarith
  rw [Int.ceil_eq_iff]
  constructor
  · push_cast
    linarith
  · push_cast
    linarith

private lemma aux_hasGap (r p : ℕ) (hp : p.Prime) (hpmin : 2 * r + 3 ≤ p) :
    HasGap (p * (2 * p + 2 * r + 1)) (2 * (r : ℤ)) := by
  let e := 2 * p + 2 * r + 1
  have hp0 : 0 < p := hp.pos
  have he2p : 2 * p < e := by dsimp [e]; omega
  have he3p : e < 3 * p := by dsimp [e]; omega
  have heodd : e % 2 = 1 := by dsimp [e]; omega
  have htwo : InRow (p * e) (2 * p) := aux_inRow_two hp0 he2p
  have hsIn : InRow (p * e) (2 * p - 1) := aux_inRow_last hp0 he2p
  have hsw : width (p * e) (2 * p - 1) = 1 :=
    aux_width_one hp he2p he3p heodd
  let A : Finset ℕ :=
    (Icc 1 (2 * (p * e))).filter fun k => k * (k + 1) ≤ 2 * (p * e)
  have htwo_mem : 2 * p ∈ A := by
    simp only [A, mem_filter, mem_Icc]
    exact ⟨⟨by omega, aux_inRow_le htwo⟩, htwo.2⟩
  have hAne : A.Nonempty := ⟨2 * p, htwo_mem⟩
  let t := A.max' hAne
  have htmem : t ∈ A := by
    dsimp [t]
    exact max'_mem A hAne
  have htIn : InRow (p * e) t := by
    have ht := mem_filter.mp htmem
    exact ⟨(mem_Icc.mp ht.1).1, ht.2⟩
  have htG : IsGreatest {k | InRow (p * e) k} t := by
    refine ⟨htIn, ?_⟩
    intro k hk
    have hkmem : k ∈ A := by
      simp only [A, mem_filter, mem_Icc]
      exact ⟨⟨hk.1, aux_inRow_le hk⟩, hk.2⟩
    simpa only [t] using (le_max' A k hkmem)
  have hlowt : 2 * p ≤ t := by
    simpa only [t] using (le_max' A (2 * p) htwo_mem)
  have hhight : t < e := aux_inRow_lt hp0 he2p htIn
  have hwt : width (p * e) t = 0 :=
    aux_width_zero hp he3p heodd hlowt hhight
  have hsG :
      IsGreatest {k | InRow (p * e) k ∧ width (p * e) k = 1} (2 * p - 1) := by
    refine ⟨⟨hsIn, hsw⟩, ?_⟩
    intro k hk
    have hklt : k < e := aux_inRow_lt hp0 he2p hk.1
    by_contra h
    have hlow : 2 * p ≤ k := by omega
    have hw0 : width (p * e) k = 0 :=
      aux_width_zero hp he3p heodd hlow hklt
    have hw1 : width (p * e) k = 1 := hk.2
    omega
  refine ⟨t, 2 * p - 1, htG, hwt, hsG, ?_⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hcast : (((2 * p - 1 : ℕ) : ℝ) + 1) = 2 * (p : ℝ) := by
    have hle : 1 ≤ 2 * p := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hexpr :
      (((p * e : ℕ) : ℝ) + 1) / (((2 * p - 1 : ℕ) : ℝ) + 1) -
          (((2 * p - 1 : ℕ) : ℝ) + 1) / 2 =
        (r : ℝ) + ((p : ℝ) + 1) / (2 * (p : ℝ)) := by
    rw [hcast]
    dsimp [e]
    push_cast
    field_simp [ne_of_gt hpR]
    ring
  rw [hexpr, aux_ceil_shift r p hp0]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a368609.main := by
  intro r
  obtain ⟨p, hpmin, hp⟩ := Nat.exists_infinite_primes (2 * r + 3)
  let e := 2 * p + 2 * r + 1
  have he2p : 2 * p < e := by dsimp [e]; omega
  have he3p : e < 3 * p := by dsimp [e]; omega
  have heodd : e % 2 = 1 := by dsimp [e]; omega
  refine ⟨p * e, aux_noMiddle hp he2p he3p heodd, ?_⟩
  simpa only [e] using aux_hasGap r p hp hpmin
