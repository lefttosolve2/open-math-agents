import OMAStatements.S_oeis_a358214
import Mathlib
namespace OMA.P_oeis_a358214

open OMA.S_oeis_a358214

private theorem q0 (i : ℕ) : (p i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem q1 : StrictMono p :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem p_zero : p 0 = 2 := Nat.nth_prime_zero_eq_two

private theorem p_one : p 1 = 3 := Nat.nth_prime_one_eq_three

private theorem p_two : p 2 = 5 := Nat.nth_prime_two_eq_five

private theorem p_pos (i : ℕ) : 0 < p i := (q0 i).pos

private theorem p_ge (i : ℕ) : 2 ≤ p i := (q0 i).two_le

private theorem q2 : baseProduct 0 = 1 := by simp [baseProduct]

private theorem q3 (i : ℕ) : baseProduct (i + 1) = baseProduct i * p i := by
  simp [baseProduct, Finset.prod_range_succ]

private theorem q4 : baseProduct 1 = 2 := by
  rw [q3 0, q2, p_zero, one_mul]

private theorem q5 (i : ℕ) : 0 < baseProduct i :=
  Finset.prod_pos fun j _ => p_pos j

private theorem q6 : StrictMono baseProduct := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [q3]
  have hp := p_ge i
  have hi := q5 i
  nlinarith

private theorem q7 {i j : ℕ} (h : i ≤ j) : baseProduct i ∣ baseProduct j := by
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.range_mono h

private theorem q8 {i j : ℕ} (h : i < j) : p i ∣ baseProduct j :=
  Finset.dvd_prod_of_mem p (Finset.mem_range.mpr h)

private theorem q9 {y i : ℕ} (h : y < baseProduct i) : digit y i = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

private theorem qa {y i : ℕ} (h : baseProduct (i + 1) ∣ y) :
    digit y i = 0 := by
  rw [q3] at h
  obtain ⟨c, rfl⟩ := h
  rw [digit, show baseProduct i * p i * c = (p i * c) * baseProduct i by ring,
    Nat.mul_div_left _ (q5 i), Nat.mul_mod_right]

private theorem qb {i j q r : ℕ} (hji : j < i) :
    digit (q * baseProduct i + r) j = digit r j := by
  obtain ⟨c, hc⟩ := q7 (Nat.succ_le_of_lt hji)
  rw [q3] at hc
  unfold digit
  rw [show q * baseProduct i + r = r + (q * c * p j) * baseProduct j by rw [hc]; ring,
    Nat.add_mul_div_right _ _ (q5 j), Nat.add_mod,
    show q * c * p j % p j = 0 from Nat.mul_mod_left _ _, Nat.add_zero, Nat.mod_mod]

private theorem qc {i j q r : ℕ} (hij : i ≤ j) (hr : r < baseProduct i) :
    digit (q * baseProduct i + r) j = digit (q * baseProduct i) j := by
  obtain ⟨c, hc⟩ := q7 hij
  have div_eq : ∀ v < baseProduct i, (q * baseProduct i + v) / baseProduct i = q := by
    intro v hv
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (q5 i), Nat.div_eq_of_lt hv,
      Nat.zero_add]
  have hq := div_eq 0 (q5 i)
  rw [Nat.add_zero] at hq
  simp only [digit, hc, ← Nat.div_div_eq_div_mul, div_eq r hr, hq]

private theorem qd {x i q : ℕ} (hq : q < p i)
    (h : p i ∣ x → q = 0) : Clear x (q * baseProduct i) := by
  intro j hd
  rcases lt_trichotomy j i with hj | heq | hj
  · exact qa ((q7 (Nat.succ_le_of_lt hj)).trans (dvd_mul_left _ _))
  · subst j
    simpa [digit, Nat.mul_div_left _ (q5 i), Nat.mod_eq_of_lt hq] using h hd
  · apply q9
    calc
      q * baseProduct i < p i * baseProduct i := Nat.mul_lt_mul_of_pos_right hq (q5 i)
      _ = baseProduct (i + 1) := by rw [q3, Nat.mul_comm]
      _ ≤ baseProduct j := q6.monotone (Nat.succ_le_of_lt hj)

private theorem qe (x : ℕ) : Clear x 0 := by
  intro i _
  exact q9 (q5 i)

private theorem qf (i : ℕ) : 1 < p i := p_ge i

private theorem qg {x i : ℕ} (h : ¬p i ∣ x) : Clear x (baseProduct i) := by
  simpa using qd (x := x) (q := 1) (qf i) (fun hd => (h hd).elim)

private theorem qh {x y : ℕ} (hxy : x ≤ y) (h : Clear x y) : next x ≤ y :=
  Nat.sInf_le (s := {v : ℕ | x ≤ v ∧ Clear x v}) ⟨hxy, h⟩

private theorem qi (x : ℕ) : x ≤ next x ∧ Clear x (next x) := by
  apply Nat.sInf_mem (s := {v : ℕ | x ≤ v ∧ Clear x v})
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact ⟨0, le_rfl, qe _⟩
  · have hp : x < p x := by
      have h := Nat.add_two_le_nth_prime x
      change x + 2 ≤ p x at h
      omega
    exact ⟨baseProduct x, q6.id_le x, qg fun hd =>
      (not_le_of_gt hp) (Nat.le_of_dvd hx hd)⟩

private theorem qj : next 0 = 0 :=
  Nat.eq_zero_of_le_zero (qh (le_refl 0) (qe 0))

private theorem qk {x y i j : ℕ} (hji : j ≤ i)
    (hy : y < baseProduct i) (h : ∀ k, j ≤ k → k < i → p k ∣ x)
    (hc : Clear x y) : y < baseProduct j := by
  induction i with
  | zero => simpa [Nat.eq_zero_of_le_zero hji] using hy
  | succ i ih =>
    rcases eq_or_lt_of_le hji with rfl | hji
    · exact hy
    · apply ih (Nat.le_of_lt_succ hji) _ (fun k hkj hki => h k hkj (hki.trans i.lt_succ_self))
      have ha : y / baseProduct i < p i := by
        apply (Nat.div_lt_iff_lt_mul (q5 i)).2
        simpa [q3, Nat.mul_comm] using hy
      have hb := hc i (h i (Nat.le_of_lt_succ hji) i.lt_succ_self)
      rw [digit, Nat.mod_eq_of_lt ha] at hb
      exact (Nat.div_eq_zero_iff_lt (q5 i)).mp hb

private def ql (x : ℕ) : Prop := ∀ z < x, gap z < gap x

private theorem qm {x : ℕ} (hx : 0 < x) (hrec : ql x) :
    ∃ i, next x = baseProduct i := by
  classical
  let y := next x
  have hy : x < y := by
    have hz := hrec 0 hx
    have hgap : gap 0 = 0 := by simp [gap, qj]
    rw [hgap, gap] at hz
    omega
  have hypos : 0 < y := hx.trans hy
  have hex : ∃ i : ℕ, ¬ baseProduct (i + 1) ∣ y := by
    refine ⟨y, ?_⟩
    exact fun hd => (not_le_of_gt ((Nat.lt_succ_self y).trans_le
      (q6.id_le (y + 1)))) (Nat.le_of_dvd hypos hd)
  let i := Nat.find hex
  have hi : ¬ baseProduct (i + 1) ∣ y := Nat.find_spec hex
  have hd : baseProduct i ∣ y := by
    by_cases hz : i = 0
    · simp [hz, q2]
    · have hlt : i - 1 < i := by omega
      have hmin := not_not.mp (Nat.find_min hex hlt)
      simpa [show i - 1 + 1 = i by omega] using hmin
  obtain ⟨t, ht⟩ := hd
  let q := t - 1
  let b := baseProduct i
  have hb : 0 < b := q5 i
  have htpos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
    omega
  have htq : t = q + 1 := by omega
  have hyt : y = (q + 1) * b := by simpa [b, ← htq, Nat.mul_comm] using ht
  have htmod : t % p i ≠ 0 := by
    intro h
    apply hi
    rw [q3, ht]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)
  have hdigit : digit y i = t % p i := by
    rw [digit, ht, Nat.mul_div_right _ hb]
  have hallowed : ¬p i ∣ x := fun h => htmod (hdigit ▸ (qi x).2 i h)
  have hdiv : q / p i = t / p i := by
    have htdecomp := Nat.div_add_mod' t (p i)
    have htrem : t % p i - 1 < p i := by
      have := Nat.mod_lt t (p_pos i)
      omega
    have hq : q = t / p i * p i + (t % p i - 1) := by omega
    rw [hq, Nat.add_comm, Nat.add_mul_div_right _ _ (p_pos i), Nat.div_eq_of_lt htrem,
      Nat.zero_add]
  have hblock : Clear x (q * b) := by
    intro j hj
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact qa ((q7 (Nat.succ_le_of_lt hji)).trans (dvd_mul_left _ _))
    · exact (hallowed hj).elim
    · obtain ⟨c, hc⟩ := q7 (Nat.succ_le_of_lt hij)
      rw [q3] at hc
      have hquot (u : ℕ) : (u * b) / baseProduct j = (u / p i) / c := by
        rw [hc, show baseProduct i * p i * c = b * (p i * c) by simp [b, Nat.mul_assoc],
          ← Nat.div_div_eq_div_mul, Nat.mul_div_left _ hb, ← Nat.div_div_eq_div_mul]
      have he : digit (q * b) j = digit y j := by
        rw [digit, digit, hyt, hquot, hquot, ← htq, hdiv]
      rw [he]
      exact (qi x).2 j hj
  have hxb : q * b < x := by
    by_contra! h
    have hl := qh h hblock
    change y ≤ q * b at hl
    rw [hyt, Nat.add_mul, Nat.one_mul] at hl
    omega
  let r := x - q * b
  have hrpos : 0 < r := by omega
  have hxr : x = q * b + r := by omega
  have hrlt : r < b := by
    rw [hyt, Nat.add_mul, Nat.one_mul] at hy
    omega
  have hnext_r : b ≤ next r := by
    by_contra! hz
    have hgood : Clear x (q * b + next r) := by
      intro j hj
      by_cases hji : j < i
      · rw [qb hji]
        apply (qi r).2 j
        have hd := (q8 hji).trans (dvd_mul_left b q)
        exact (Nat.dvd_add_iff_right hd).2 (hxr ▸ hj)
      · rw [qc (Nat.le_of_not_gt hji) hz]
        exact hblock j hj
    have hxmin : x ≤ q * b + next r := by
      rw [hxr]
      exact Nat.add_le_add_left (qi r).1 _
    have hle := qh hxmin hgood
    change y ≤ _ at hle
    rw [hyt, Nat.add_mul, Nat.one_mul] at hle
    omega
  have hgap : gap x ≤ gap r := by
    unfold gap
    change y - x ≤ next r - r
    rw [hyt, Nat.add_mul, Nat.one_mul]
    omega
  have : q = 0 := by
    by_contra hq
    have hmul := Nat.mul_pos (Nat.pos_of_ne_zero hq) hb
    exact (not_lt_of_ge hgap) (hrec r (by omega))
  exact ⟨i, by simpa [this, b] using hyt⟩

private noncomputable def qn (i : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ baseProduct i ≤ next x}

private theorem qo (i : ℕ) : 0 < qn i ∧ baseProduct i ≤ next (qn i) :=
  Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ baseProduct i ≤ next x})
    ⟨baseProduct i, q5 i, (qi _).1⟩

private theorem qp {i u : ℕ} (hu : 0 < u) (hn : baseProduct i ≤ next u) :
    qn i ≤ u :=
  Nat.sInf_le (s := {x : ℕ | 0 < x ∧ baseProduct i ≤ next x}) ⟨hu, hn⟩

private theorem qq {i j u : ℕ} (hji : j ≤ i) (hu : baseProduct j ≤ u)
    (hd : ∀ k, j ≤ k → k < i → p k ∣ u) : qn i ≤ u := by
  apply qp ((q5 j).trans_le hu)
  by_contra! hn
  exact (not_lt_of_ge (hu.trans (qi u).1))
    (qk hji hn hd (qi u).2)

private theorem qr {d L : ℕ} (hd : 0 < d) (hL : 0 < L) :
    ∃ u, d ∣ u ∧ L ≤ u ∧ u < L + d := by
  refine ⟨d * ((L - 1) / d + 1), dvd_mul_right _ _, ?_, ?_⟩
  all_goals
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.div_add_mod (L - 1) d
    have hm := Nat.mod_lt (L - 1) hd
    omega

private theorem qs {j i : ℕ} (hj : 2 ≤ j) (hji : j < i) :
    p j + 2 ≤ p i := by
  have hpj : 5 ≤ p j := p_two ▸ q1.monotone hj
  have hlt := q1 hji
  have ho := (q0 j).eq_two_or_odd
  have hi := (q0 i).eq_two_or_odd
  omega

private theorem qt (i : ℕ) : ¬ p i ∣ qn i := by
  classical
  let x := qn i
  have hx : 0 < x := (qo i).1
  intro hpi
  change p i ∣ x at hpi
  obtain ⟨d, hxd⟩ := hpi
  have hd : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hxd
    omega
  have hforbid (k : ℕ) (hk : k < i) (hxk : p k ∣ x) : p k ∣ d := by
    rw [hxd] at hxk
    rcases (q0 k).dvd_mul.mp hxk with h | h
    · exact ((ne_of_lt (q1 hk)) ((Nat.prime_dvd_prime_iff_eq (q0 k) (q0 i)).mp h)).elim
    · exact h
  let allowed := (Finset.range i).filter fun j => ¬p j ∣ x
  by_cases ha : allowed.Nonempty
  · let j := allowed.max' ha
    have hjmem : j ∈ allowed := Finset.max'_mem allowed ha
    have hji : j < i := Finset.mem_range.mp (Finset.mem_filter.mp hjmem).1
    have hjallowed : ¬p j ∣ x := (Finset.mem_filter.mp hjmem).2
    have hupper (k : ℕ) (hjk : j < k) (hki : k < i) : p k ∣ d := by
      apply hforbid k hki
      by_contra hn
      have hkm : k ∈ allowed := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki, hn⟩
      exact (not_le_of_gt hjk) (Finset.le_max' allowed k hkm)
    have hprodpos : 0 < d * p j := Nat.mul_pos hd (p_pos j)
    have hprodlt : d * p j < x := by
      rw [hxd, Nat.mul_comm (p i) d]
      exact Nat.mul_lt_mul_of_pos_left (q1 hji) hd
    have hsmall : (p j - 1) * baseProduct j < x := by
      by_contra! h
      have hq : p j - 1 < p j := by have := p_pos j; omega
      have hg := qd (x := x) (i := j) hq (fun h => (hjallowed h).elim)
      have hc := qh h hg
      have hilo := (qo i).2
      change baseProduct i ≤ next x at hilo
      have hlt : (p j - 1) * baseProduct j < baseProduct i := by
        calc
          (p j - 1) * baseProduct j < p j * baseProduct j :=
            Nat.mul_lt_mul_of_pos_right hq (q5 j)
          _ = baseProduct (j + 1) := by rw [q3, Nat.mul_comm]
          _ ≤ baseProduct i := q6.monotone (Nat.succ_le_of_lt hji)
      omega
    have hex : ∃ u, d * p j ∣ u ∧ baseProduct j ≤ u ∧ u < x := by
      by_cases hj : 2 ≤ j
      · have hpj : 5 ≤ p j := p_two ▸ q1.monotone hj
        have hroom : baseProduct j + d * p j ≤ x := by
          by_contra! hnr
          have hlow : 2 * d + d * p j ≤ x := by
            calc
              2 * d + d * p j = d * (p j + 2) := by ring
              _ ≤ d * p i := Nat.mul_le_mul_left d (qs hj hji)
              _ = x := by rw [hxd, Nat.mul_comm]
          have htwod : 2 * d ≤ baseProduct j := by omega
          have hcoef : p j ≤ 2 * (p j - 2) := by omega
          have hdp : d * p j ≤ baseProduct j * (p j - 2) := by
            calc
              d * p j ≤ d * (2 * (p j - 2)) := Nat.mul_le_mul_left d hcoef
              _ = (2 * d) * (p j - 2) := by ring
              _ ≤ baseProduct j * (p j - 2) := Nat.mul_le_mul_right _ htwod
          have heq : baseProduct j + baseProduct j * (p j - 2) =
              (p j - 1) * baseProduct j := by
            calc
              baseProduct j + baseProduct j * (p j - 2) =
                baseProduct j * (1 + (p j - 2)) := by simp [Nat.mul_add]
              _ = (p j - 1) * baseProduct j := by
                rw [show 1 + (p j - 2) = p j - 1 by omega, Nat.mul_comm]
          omega
        obtain ⟨u, hdu, hu, hux⟩ := qr hprodpos (q5 j)
        exact ⟨u, hdu, hu, hux.trans_le hroom⟩
      · have hcases : j = 0 ∨ j = 1 := by omega
        refine ⟨d * p j, dvd_refl _, ?_, hprodlt⟩
        rcases hcases with h | h
        · rw [h, q2]
          exact Nat.succ_le_of_lt (h ▸ hprodpos)
        · rw [h, q4, p_one]
          omega
    obtain ⟨u, hu, hju, hux⟩ := hex
    have htu := qq hji.le hju (fun k hjk hki => by
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact (dvd_mul_left _ _).trans hu
      · exact ((hupper k hlt hki).trans (dvd_mul_right _ _)).trans hu)
    exact (not_le_of_gt hux) htu
  · have hcancel : ∀ k < i, p k ∣ d := by
      intro k hk
      apply hforbid k hk
      by_contra hn
      exact ha ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hn⟩⟩
    have htd := qq (Nat.zero_le i)
      (show baseProduct 0 ≤ d by rw [q2]; omega) (fun k _ hk => hcancel k hk)
    have hdx : d < x := by
      rw [hxd]
      simpa using Nat.mul_lt_mul_of_pos_right (qf i) hd
    exact (not_le_of_gt hdx) htd

private theorem qu (i : ℕ) : next (qn i) = baseProduct i := by
  have hu : qn i ≤ baseProduct i :=
    qp (q5 i) (qi (baseProduct i)).1
  exact le_antisymm (qh hu (qg (qt i)))
    (qo i).2

private theorem qv (i : ℕ) : firstStart i = qn i := by
  have hmem : next (firstStart i) = baseProduct i :=
    Nat.sInf_mem (s := {x : ℕ | next x = baseProduct i}) ⟨qn i, qu i⟩
  have hpos : 0 < firstStart i := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, qj] at hmem
    exact (q5 i).ne hmem
  exact le_antisymm
    (Nat.sInf_le (s := {x : ℕ | next x = baseProduct i}) (qu i))
    (qp hpos hmem.ge)

private theorem qw (j : ℕ) (hj : 0 < j) :
    baseProduct j ≤ a (j + 1) := by
  have hbound : qn (j + 1) ≤ baseProduct (j + 1) - baseProduct j := by
    obtain ⟨u, hdu, hu, huu⟩ := qr (p_pos j) (q5 j)
    have htu : qn (j + 1) ≤ u :=
      qq j.le_succ hu (fun k hjk hk => by
        have : k = j := by omega
        simpa [this] using hdu)
    by_cases hj1 : j = 1
    · have ht : qn (1 + 1) ≤ 3 :=
        qq (j := 1) (by omega)
          (by rw [q4]; omega) (fun k hk hk' => by
            have : k = 1 := by omega
            simp [this, p_one])
      rw [hj1, q3, q4, p_one]
      simpa using (ht.trans (by decide : 3 ≤ 2 * 3 - 2))
    · have hj2 : 2 ≤ j := by omega
      have hpj : 5 ≤ p j := p_two ▸ q1.monotone hj2
      have hPj : 2 ≤ baseProduct j := q4 ▸
        q6.monotone (show 1 ≤ j by omega)
      have hmul : p j ≤ baseProduct j * (p j - 2) := by
        calc
          p j ≤ 2 * (p j - 2) := by omega
          _ ≤ baseProduct j * (p j - 2) := Nat.mul_le_mul_right _ hPj
      have heq : baseProduct j * (p j - 2) + (baseProduct j + baseProduct j) =
          baseProduct (j + 1) := by
        rw [q3, ← Nat.mul_two, ← Nat.mul_add,
          show p j - 2 + 2 = p j by omega]
      omega
  rw [a, qv]
  have hlt : baseProduct j < baseProduct (j + 1) := q6 j.lt_succ_self
  omega

private theorem qx (i : ℕ) : gap (qn i) = a i := by
  rw [gap, qu, a, qv]

private theorem qy : gap 0 = 0 := by simp [gap, qj]

private theorem qz : qn 1 = 2 := by
  have hup : qn 1 ≤ 2 :=
    qp (by decide) (by rw [q4]; exact (qi 2).1)
  have hp := (qo 1).1
  have hn := (qo 1).2
  by_contra h
  have h1 : qn 1 = 1 := by omega
  have hc : Clear 1 1 := fun i hi =>
    ((show ¬ p i ≤ 1 by have := p_ge i; omega) (Nat.le_of_dvd (by decide) hi)).elim
  have hl := qh (le_refl 1) hc
  rw [h1, q4] at hn
  omega

private theorem a_one : a 1 = 0 := by
  rw [a, qv, q4, qz]

private theorem qA (i : ℕ) : a i < baseProduct i := by
  rw [a, qv]
  have hp := q5 i
  have ht := (qo i).1
  omega

private theorem qB (j : ℕ) (hj : 0 < j) :
    ql (qn (j + 1)) := by
  have hprev : ∀ x < qn (j + 1), gap x < baseProduct j := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · rw [qy]
        exact q5 _
      by_cases hrec : ql x
      · obtain ⟨i, hi⟩ := qm hxpos hrec
        have hlt : baseProduct i < baseProduct (j + 1) := by
          by_contra! hn
          exact (not_le_of_gt hx) (qp hxpos (hi ▸ hn))
        have hij : i ≤ j := Nat.le_of_lt_succ (q6.lt_iff_lt.mp hlt)
        rw [gap, hi]
        have hle := q6.monotone hij
        have hp := q5 j
        omega
      · unfold ql at hrec
        push Not at hrec
        obtain ⟨z, hzx, hzg⟩ := hrec
        exact hzg.trans_lt (ih z hzx (hzx.trans hx))
  intro x hx
  rw [qx]
  exact (hprev x hx).trans_le (qw j hj)

theorem result :
    StrictMono (fun i : ℕ => a (i + 1)) ∧
      Set.range (fun i : ℕ => a (i + 1)) =
        {v : ℕ | ∃ x : ℕ, gap x = v ∧ ∀ z < x, gap z < gap x} := by
  refine ⟨strictMono_nat_of_lt_succ ?_, Set.ext ?_⟩
  · intro i
    exact (qA (i + 1)).trans_le (qw (i + 1) (by omega))
  · intro v
    constructor
    · rintro ⟨i, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact ⟨0, qy.trans a_one.symm, fun z hz => (Nat.not_lt_zero z hz).elim⟩
      · exact ⟨qn (i + 1), qx _, qB i hi⟩
    · rintro ⟨x, hxv, hrec⟩
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · exact ⟨0, a_one.trans (qy.symm.trans hxv)⟩
      obtain ⟨i, hi⟩ := qm hx hrec
      have hip : 0 < i := by
        by_contra! hn
        have h0 := hrec 0 hx
        rw [qy, gap, hi, Nat.eq_zero_of_le_zero hn, q2] at h0
        omega
      have hle : qn i ≤ x := qp hx hi.ge
      have heq : qn i = x := by
        by_contra hn
        have ht := hrec _ (lt_of_le_of_ne hle hn)
        rw [qx, a, qv, gap, hi] at ht
        omega
      refine ⟨i - 1, ?_⟩
      change a (i - 1 + 1) = v
      rw [show i - 1 + 1 = i by omega, ← qx, heq, hxv]

end OMA.P_oeis_a358214

theorem OMA.solution : type_of% @OMA.S_oeis_a358214.main := by
  exact OMA.P_oeis_a358214.result
