import OMAReductions.R_oeis_a069581_R1

-- Credit: @billylubanski
-- Track the numerator before cancellation. If a bounded subsequence exists,
-- a maximal common divisor of numerator and denominator is attained.
-- From that time onwards the selected odd denominators are pairwise coprime:
-- any repeated factor would increase the common divisor. Thus a recurrent
-- obstruction need only be excluded in that much sparser class of chains.
namespace OMA.R_oeis_a069581_R1_H2_R1

open OMA.S_oeis_a069581

-- Exclude escape of the unreduced numerators to infinity.
def H1 : Prop :=
  ∀ a b d : ℕ → ℕ,
    (∀ i, 0 < a i ∧ a i < b i ∧ Odd (b i) ∧ Odd (d i) ∧ 3 ≤ d i ∧
      a i * d i = b i + a (i+1) ∧ b (i+1) = b i * d i ∧ a (i+1) < 2 * a i) →
    (∀ i, d i ^ 2 < 2 * (d i + d (i+1))) →
    ∃ M : ℕ, ∀ t : ℕ, ∃ i ≥ t, a i ≤ M

-- In the pairwise coprime regime, exclude infinitely many returns to a
-- single odd value. No monotonicity of the numerators is required.
def H2 : Prop :=
  ∀ a b d : ℕ → ℕ,
    (∀ i, 0 < a i ∧ a i < b i ∧ Odd (b i) ∧ Odd (d i) ∧ 3 ≤ d i ∧
      a i * d i = b i + a (i+1) ∧ b (i+1) = b i * d i ∧ a (i+1) < 2 * a i) →
    (∀ i, d i ^ 2 < 2 * (d i + d (i+1))) →
    (∀ i j, i < j → Nat.Coprime (d i) (d j)) →
    ∀ v : ℕ, Odd v → ∃ t : ℕ, ∀ i ≥ t, a i ≠ v

lemma nextStep (a b : ℕ) (ha : 0 < a) (hb : a < b) (ho : Odd b)
    (hne : oddGreedyStep ((a : ℚ) / b) ≠ 0) :
    ∃ d c : ℕ, Odd d ∧ 3 ≤ d ∧ a * d = b + c ∧ 0 < c ∧ c < 2 * a ∧
      c < b * d ∧ oddGreedyStep ((a : ℚ) / b) = (c : ℚ) / (b * d : ℕ) := by
  let S := {x : ℕ | Odd x ∧ (1 : ℚ) / x ≤ (a : ℚ) / b}
  have hbp : 0 < b := by omega
  have hbr : 0 < (b : ℚ) := by exact_mod_cast hbp
  have hs : S.Nonempty := by
    refine ⟨b, ho, div_le_div_of_nonneg_right ?_ hbr.le⟩
    exact_mod_cast ha
  let d := sInf S
  have hd : d ∈ S := Nat.sInf_mem hs
  obtain ⟨hdo, hdle⟩ := hd
  have hdp : 0 < d := by obtain ⟨k,hk⟩ := hdo; omega
  have hdr : 0 < (d : ℚ) := by exact_mod_cast hdp
  have hlow : b ≤ a * d := by
    have h := (div_le_div_iff₀ hdr hbr).mp hdle
    rw [one_mul] at h
    exact_mod_cast h
  have hthree : 3 ≤ d := by
    have h1 : d ≠ 1 := by intro h; rw [h, mul_one] at hlow; omega
    obtain ⟨k,hk⟩ := hdo
    omega
  have hbound : a * d < b + 2 * a := by
    by_contra! h
    have hp : 0 < d - 2 := by omega
    have hmem : d - 2 ∈ S := by
      refine ⟨?_, (div_le_div_iff₀ (by exact_mod_cast hp : 0 < ((d-2:ℕ):ℚ)) hbr).mpr ?_⟩
      · obtain ⟨k,hk⟩ := hdo
        exact ⟨k-1, by omega⟩
      · rw [one_mul]
        have hle : b ≤ a * (d - 2) := by rw [Nat.mul_sub]; omega
        exact_mod_cast hle
    have : d ≤ d - 2 := Nat.sInf_le hmem
    omega
  let c := a * d - b
  have heq : a * d = b + c := by unfold c; omega
  have hq : oddGreedyStep ((a : ℚ) / b) = (c : ℚ) / (b * d : ℕ) := by
    have hpos : 0 < (a : ℚ) / b := by positivity
    rw [oddGreedyStep, if_neg hpos.not_ge]
    change (a : ℚ) / b - 1 / (d : ℚ) = _
    have hcast : (a : ℚ) * d = b + (c : ℚ) := by exact_mod_cast heq
    rw [Nat.cast_mul]
    field_simp
    linarith
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; rw [hq, h] at hne; simp at hne)
  exact ⟨d, c, hdo, hthree, heq, hc, by omega, by nlinarith, hq⟩

lemma tailCoprime (a b d : ℕ → ℕ)
    (ha : ∀ i, 0 < a i) (he : ∀ i, a i * d i = b i + a (i+1))
    (hb : ∀ i, b (i+1) = b i * d i)
    (small : ∃ M : ℕ, ∀ t : ℕ, ∃ i ≥ t, a i ≤ M) :
    ∃ t : ℕ, ∀ i j, t ≤ i → i < j → Nat.Coprime (d i) (d j) := by
  classical
  obtain ⟨M, hM⟩ := small
  have persist {g t : ℕ} (hg : g ∣ a t ∧ g ∣ b t) :
      ∀ i ≥ t, g ∣ a i ∧ g ∣ b i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hg
    | succ i _ ih =>
      have hd := dvd_mul_of_dvd_left ih.1 (d i)
      rw [he] at hd
      exact ⟨(Nat.dvd_add_right ih.2).mp hd, by rw [hb]; exact dvd_mul_of_dvd_left ih.2 _⟩
  let P := fun g : ℕ => ∃ t, g ∣ a t ∧ g ∣ b t
  have bound (g : ℕ) (h : P g) : g ≤ M := by
    obtain ⟨t, ht⟩ := h
    obtain ⟨i, hi, hiM⟩ := hM t
    exact (Nat.le_of_dvd (ha i) (persist ht i hi).1).trans hiM
  have hone : P 1 := ⟨0, one_dvd _, one_dvd _⟩
  let g := Nat.findGreatest P M
  have hg : P g := Nat.findGreatest_spec (bound 1 hone) hone
  have hgpos : 0 < g := Nat.le_findGreatest (bound 1 hone) hone
  obtain ⟨t, ht⟩ := hg
  refine ⟨t, ?_⟩
  intro i j hi hij
  let p := Nat.gcd (d i) (d j)
  have hid := (persist ht i hi).2
  have hjd := (persist ht j (hi.trans hij.le)).1
  have hbi : g * p ∣ b (i+1) := by
    rw [hb]
    exact mul_dvd_mul hid (Nat.gcd_dvd_left _ _)
  have hbj : g * p ∣ b j := by
    have grow : ∀ k ≥ i+1, g * p ∣ b k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hbi
      | succ k _ ih => rw [hb]; exact dvd_mul_of_dvd_left ih _
    exact grow j hij
  have hp : P (g * p) := by
    have hm : g * p ∣ a j * d j := mul_dvd_mul hjd (Nat.gcd_dvd_right _ _)
    rw [he] at hm
    exact ⟨j+1, (Nat.dvd_add_right hbj).mp hm, by rw [hb]; exact dvd_mul_of_dvd_left hbj _⟩
  have hle : g * p ≤ g := Nat.le_findGreatest (bound _ hp) hp
  have hpl : p ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hle : g*p ≤ g*1) hgpos
  have hpz : p ≠ 0 := by
    intro hz
    obtain ⟨k, hk, _⟩ := hp
    rw [hz, mul_zero, zero_dvd_iff] at hk
    exact (ha k).ne' hk
  change p = 1
  omega

lemma oddEscape (a : ℕ → ℕ) (oddNext : ∀ i, ¬ Odd (a i) → Odd (a (i+1)))
    (bound : ∀ i, a (i+1) < 2 * a i)
    (esc : ∀ v : ℕ, Odd v → ∃ t : ℕ, ∀ i ≥ t, a i ≠ v) :
    ∀ M : ℕ, ∃ t : ℕ, ∀ i ≥ t, M < a i := by
  have avoid : ∀ L : ℕ, ∃ t : ℕ, ∀ i ≥ t, Odd (a i) → L < a i := by
    intro L
    induction L with
    | zero =>
      refine ⟨0, fun i _ hi => ?_⟩
      obtain ⟨k,hk⟩ := hi
      omega
    | succ L ih =>
      obtain ⟨t, ht⟩ := ih
      by_cases hv : Odd (L+1)
      · obtain ⟨u, hu⟩ := esc (L+1) hv
        refine ⟨max t u, fun i hi hodd => ?_⟩
        have := ht i (by omega) hodd
        have := hu i (by omega)
        omega
      · refine ⟨t, fun i hi hodd => ?_⟩
        have := ht i hi hodd
        have hne : a i ≠ L+1 := fun eq => hv (eq ▸ hodd)
        omega
  intro M
  obtain ⟨t, ht⟩ := avoid (2 * M)
  refine ⟨t, fun i hi => ?_⟩
  by_cases ho : Odd (a i)
  · have := ht i hi ho
    omega
  · have := ht (i+1) (by omega) (oddNext i ho)
    have := bound i
    omega

theorem main : H1 → H2 → OMA.R_oeis_a069581_R1.H2 := by
  intro h1 h2 m n hn hm hmn
  by_contra! never
  let V := {p : ℕ × ℕ // 0 < p.1 ∧ p.1 < p.2 ∧ Odd p.2 ∧
    ∀ k : ℕ, Nat.iterate oddGreedyStep k ((p.1 : ℚ) / p.2) ≠ 0}
  have advance : ∀ x : V, ∃ y : V, ∃ d : ℕ, Odd d ∧ 3 ≤ d ∧
      x.val.1 * d = x.val.2 + y.val.1 ∧ y.val.2 = x.val.2 * d ∧ y.val.1 < 2 * x.val.1 := by
    rintro ⟨⟨a,b⟩, ha, hb, hodd, hnone⟩
    obtain ⟨d, c, hd, hd3, heq, hc, hc2, hcb, hq⟩ :=
      nextStep a b ha hb hodd (hnone 1)
    have hnxt : ∀ k : ℕ, Nat.iterate oddGreedyStep k ((c : ℚ) / (b * d : ℕ)) ≠ 0 := by
      intro k
      rw [← hq]
      exact hnone (k+1)
    exact ⟨⟨(c,b*d), hc, hcb, hodd.mul hd, hnxt⟩, d, hd, hd3, heq, rfl, hc2⟩
  choose G D step using advance
  let start : V := ⟨(m,n), by exact (show 0 < m by omega), hmn, hn, never⟩
  let z : ℕ → V := fun i => G^[i] start
  let a : ℕ → ℕ := fun i => (z i).val.1
  let b : ℕ → ℕ := fun i => (z i).val.2
  let d : ℕ → ℕ := fun i => D (z i)
  have ad (i : ℕ) : Odd (d i) ∧ 3 ≤ d i ∧ a i * d i = b i + a (i+1) ∧
      b (i+1) = b i * d i ∧ a (i+1) < 2 * a i := by
    have h : z (i+1) = G (z i) := Function.iterate_succ_apply' G i start
    unfold a b
    rw [h]
    exact step (z i)
  have ha (i : ℕ) : 0 < a i := (z i).property.1
  have hab (i : ℕ) : a i < b i := (z i).property.2.1
  have hb (i : ℕ) : Odd (b i) := (z i).property.2.2.1
  have he (i : ℕ) := (ad i).2.2.1
  have hp (i : ℕ) := (ad i).2.2.2.1
  have small (i : ℕ) := (ad i).2.2.2.2
  have grow (i : ℕ) : d i ^ 2 < 2 * (d i + d (i+1)) := by
    apply Nat.lt_of_mul_lt_mul_left (a := a i)
    calc
      a i * d i ^ 2 = b (i+1) + a (i+1) * d i := by rw [pow_two, ← mul_assoc, he, hp, add_mul]
      _ < a (i+1) * (d i + d (i+1)) := by rw [mul_add, he (i+1)]; have := ha (i+1+1); omega
      _ ≤ a i * (2 * (d i + d (i+1))) := by
        rw [← mul_assoc, mul_comm (a i) 2]
        exact Nat.mul_le_mul_right _ (small i).le
  have returns := h1 a b d (fun i => ⟨ha i, hab i, hb i, ad i⟩) grow
  obtain ⟨t, ht⟩ := tailCoprime a b d ha he hp returns
  have avoids := h2 (fun i => a (t+i)) (fun i => b (t+i)) (fun i => d (t+i))
    (fun i => ⟨ha _, hab _, hb _, ad (t+i)⟩) (fun i => grow (t+i))
    (fun i j hij => ht (t+i) (t+j) (by omega) (by omega))
  have oddNext (i : ℕ) (h : ¬ Odd (a i)) : Odd (a (i+1)) := by
    have heven : Even (a i) := Nat.not_odd_iff_even.mp h
    have hmul := heven.mul_right (d i)
    rw [he] at hmul
    obtain ⟨k,hk⟩ := hmul
    obtain ⟨l,hl⟩ := hb i
    exact ⟨k-l-1, by omega⟩
  obtain ⟨M,hM⟩ := returns
  obtain ⟨u,hu⟩ := oddEscape (fun i => a (t+i)) (fun i => oddNext (t+i))
    (fun i => small (t+i)) avoids M
  obtain ⟨j, hj, hjM⟩ := hM (t+u)
  have hj' : M < a (t+(j-t)) := hu (j-t) (by omega)
  rw [Nat.add_sub_of_le (by omega : t ≤ j)] at hj'
  omega

end OMA.R_oeis_a069581_R1_H2_R1
