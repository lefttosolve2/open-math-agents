import OMAReductions.R_oeis_a137051_R1_H3_R1

/-!
Proof of `oeis-a137051.R1.H3.R1.H1`:
decimal trailing-digit lifting modulo `10^7` (adapting the `SquarePalette` residue-lifting
framework from `proofs/oeis-a137051.R1.H1.lean`) combined with 3-digit leading-interval
exclusion forcing `9 ∈ Nat.digits 10 (r^4)`.
-/

namespace MixedSquarePalette
open OMA.S_oeis_a137051

private def atPos (k n : ℕ) : ℕ := n / 10 ^ k % 10
private def allowed (d : ℕ) : Bool := [1, 4, 5, 8, 9].contains d
private def is145 (d : ℕ) : Bool := [1, 4, 5].contains d
private def ok (k r : ℕ) : Bool := allowed (atPos k (r ^ 2)) && allowed (atPos k (r ^ 4))

private def roots : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (roots k).flatMap fun a =>
      ((List.range 10).map (fun d => a + 10 ^ k * d)).filter (ok k)

private lemma stable (k depth n e : ℕ) (h : k < depth) :
    atPos k ((n % 10 ^ depth) ^ e) = atPos k (n ^ e) := by
  have eq := ((Nat.mod_modEq n (10 ^ depth)).pow e).of_dvd
    (Nat.pow_dvd_pow 10 (by omega : k + 1 ≤ depth))
  change _ % (10 ^ (k + 1)) = _ % (10 ^ (k + 1)) at eq
  rw [pow_succ] at eq
  simpa only [atPos, Nat.mod_mul_right_div_self] using congrArg (fun v : ℕ => v / 10 ^ k) eq

private lemma cover (k r : ℕ) (h : ∀ i < k, ok i r = true) : r % 10 ^ k ∈ roots k := by
  induction k with
  | zero => simp [roots, Nat.mod_one]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨r % 10 ^ k, ih (fun i hi => h i (by omega)), List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · apply List.mem_map.mpr
      exact ⟨(r / 10 ^ k) % 10, List.mem_range.mpr (Nat.mod_lt _ (by decide)),
        by rw [pow_succ, Nat.mod_mul]⟩
    · simpa only [ok, stable k (k + 1) r 2 (by omega), stable k (k + 1) r 4 (by omega)]
        using h k (by omega)

private lemma atPos_mem (k n : ℕ) (hn : 10 ^ k ≤ n) : atPos k n ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by simp at hn; omega)]
    simp [atPos]
  | succ k ih =>
    have hdiv : 10 ^ k ≤ n / 10 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by simpa [pow_succ] using hn)
    have pos : 0 < 10 ^ (k + 1) := by positivity
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega)]
    apply List.mem_cons_of_mem
    simpa only [atPos, Nat.div_div_eq_div_mul, pow_succ'] using ih (n / 10) hdiv

private def low (k n : ℕ) : Finset ℕ := ((List.range k).map (fun i => atPos i n)).toFinset

private lemma low_subset (k n : ℕ) (hn : 10 ^ k ≤ n) : low k n ⊆ (Nat.digits 10 n).toFinset := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  apply List.mem_toFinset.mpr
  exact atPos_mem i n
    (le_trans (Nat.pow_le_pow_right (by decide) (by have := List.mem_range.mp hi; omega)) hn)

private lemma low_mod (k r e : ℕ) : low k ((r % 10 ^ k) ^ e) = low k (r ^ e) := by
  unfold low
  congr 1
  exact List.map_congr_left (fun i hi => stable i k r e (List.mem_range.mp hi))

private lemma root_mem (k r : ℕ) (hr : 10 ^ k ≤ r ^ 2) (hs : 10 ^ k ≤ r ^ 4)
    (a : UsesDigits (r ^ 2)) (b : UsesDigits (r ^ 4)) : r % 10 ^ k ∈ roots k := by
  apply cover
  intro i hi
  have le := Nat.pow_le_pow_right (n := 10) (by decide) (Nat.le_of_lt hi)
  have a' := a _ (atPos_mem i _ (le.trans hr))
  have b' := b _ (atPos_mem i _ (le.trans hs))
  simpa [ok, allowed, Finset.mem_insert, Finset.mem_singleton] using And.intro a' b'

private def clean (n : ℕ) : Bool := (Nat.digits 10 n).all allowed

private lemma clean_of {n : ℕ} (h : UsesDigits n) : clean n = true := by
  apply List.all_eq_true.mpr
  intro d hd
  simpa [allowed, Finset.mem_insert, Finset.mem_singleton] using h d hd

private lemma allowed_of_mem {n d : ℕ} (h : UsesDigits n) (hd : d ∈ Nat.digits 10 n) :
    allowed d = true := by
  simpa [allowed, Finset.mem_insert, Finset.mem_singleton] using h d hd

private def smallPred (r : ℕ) : Bool :=
  !(decide (0 < r) && clean (r ^ 2) && clean (r ^ 4) &&
    decide ((Nat.digits 10 (r ^ 2)).toFinset.card ≤ 3)) ||
  decide (r = 1 ∨ r = 3 ∨ r = 21)

private lemma small_check : (List.range 100 ++ roots 4).all smallPred = true := by decide

private def sevenPred (a : ℕ) : Bool :=
  !(decide ((low 7 (a ^ 2)).card ≤ 3)) ||
  (decide (({1, 4, 5} : Finset ℕ) ⊆ low 7 (a ^ 2)) &&
   decide (({1, 4, 5, 8} : Finset ℕ) ⊆ low 7 (a ^ 4)))

private lemma seven_check : (roots 7).all sevenPred = true := by decide

private def q145List : List ℕ :=
  ([1, 4, 5] : List ℕ).flatMap fun a =>
    ([1, 4, 5] : List ℕ).flatMap fun b =>
      ([1, 4, 5] : List ℕ).map fun c => 100 * a + 10 * b + c

private def leadPred (q : ℕ) : Bool :=
  (List.range ((q + 1) ^ 2 / 1000 + 1 - q ^ 2 / 1000)).all fun i =>
    let y := q ^ 2 / 1000 + i
    !(allowed (y % 10) && allowed (y / 10 % 10) &&
      (!(decide (100 ≤ y)) || allowed (y / 100 % 10))) ||
    decide (y % 10 = 9 ∨ y / 10 % 10 = 9)

private lemma lead_check : q145List.all leadPred = true := by decide

private lemma exists_top3 (x : ℕ) (hx : 100 ≤ x) :
    ∃ k : ℕ, 100 ≤ x / 10 ^ k ∧ x / 10 ^ k < 1000 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hlt : x < 1000
    · exact ⟨0, by simpa using hx, by simpa using hlt⟩
    · obtain ⟨k, hlo, hhi⟩ := ih (x / 10) (by omega) (by omega)
      refine ⟨k + 1, ?_, ?_⟩
      · simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hlo
      · simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hhi

private lemma mem_145_of_digits {x d : ℕ} (hx : (Nat.digits 10 x).toFinset = {1, 4, 5})
    (hd : d ∈ Nat.digits 10 x) : d ∈ ([1, 4, 5] : List ℕ) := by
  have hmem : d ∈ ({1, 4, 5} : Finset ℕ) := hx ▸ List.mem_toFinset.mpr hd
  simpa [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma nine_mem_sq_of_digits_145 (x : ℕ) (hx : 100 ≤ x)
    (h145 : (Nat.digits 10 x).toFinset = {1, 4, 5}) (hsq : UsesDigits (x ^ 2)) :
    9 ∈ Nat.digits 10 (x ^ 2) := by
  obtain ⟨k, hq_lo100, hq_hi1000⟩ := exists_top3 x hx
  set q : ℕ := x / 10 ^ k
  have hpk_pos : 0 < 10 ^ k := by positivity
  have hq_mul : q * 10 ^ k ≤ x := Nat.div_mul_le_self x (10 ^ k)
  have hq_lt : x < (q + 1) * 10 ^ k := by
    have h := Nat.lt_mul_div_succ x hpk_pos
    simpa [q, mul_comm] using h
  have h10k : 10 ^ k ≤ x := by nlinarith
  have h10k1 : 10 ^ (k + 1) ≤ x := by
    rw [pow_succ]
    nlinarith
  have h10k2 : 10 ^ (k + 2) ≤ x := by
    rw [show 10 ^ (k + 2) = 100 * 10 ^ k by ring]
    nlinarith
  have hd0 : q % 10 ∈ ([1, 4, 5] : List ℕ) := mem_145_of_digits h145 (atPos_mem k x h10k)
  have hd1 : q / 10 % 10 ∈ ([1, 4, 5] : List ℕ) := by
    have hmem := atPos_mem (k + 1) x h10k1
    rw [atPos, pow_succ, ← Nat.div_div_eq_div_mul] at hmem
    exact mem_145_of_digits h145 hmem
  have hd2 : q / 100 % 10 ∈ ([1, 4, 5] : List ℕ) := by
    have hmem := atPos_mem (k + 2) x h10k2
    rw [atPos, show 10 ^ (k + 2) = 10 ^ k * 100 by ring, ← Nat.div_div_eq_div_mul] at hmem
    exact mem_145_of_digits h145 hmem
  have hq_mem : q ∈ q145List :=
    List.mem_flatMap.mpr ⟨q / 100 % 10, hd2,
      List.mem_flatMap.mpr ⟨q / 10 % 10, hd1,
        List.mem_map.mpr ⟨q % 10, hd0, by omega⟩⟩⟩
  have hx2_lo : q ^ 2 * 10 ^ (2 * k) ≤ x ^ 2 := by
    calc q ^ 2 * 10 ^ (2 * k)
        = (q * 10 ^ k) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k 2]
      _ ≤ x ^ 2 := Nat.pow_le_pow_left hq_mul 2
  have hx2_hi : x ^ 2 < (q + 1) ^ 2 * 10 ^ (2 * k) := by
    calc x ^ 2
        < ((q + 1) * 10 ^ k) ^ 2 := Nat.pow_lt_pow_left hq_lt (by decide : 2 ≠ 0)
      _ = (q + 1) ^ 2 * 10 ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  set y : ℕ := x ^ 2 / 10 ^ (2 * k + 3)
  have hpow3 : 10 ^ (2 * k + 3) = 1000 * 10 ^ (2 * k) := by ring
  have hy_lo : q ^ 2 / 1000 ≤ y := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    calc (q ^ 2 / 1000) * 10 ^ (2 * k + 3)
        = ((q ^ 2 / 1000) * 1000) * 10 ^ (2 * k) := by rw [hpow3]; ring
      _ ≤ q ^ 2 * 10 ^ (2 * k) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ x ^ 2 := hx2_lo
  have hy_hi : y < (q + 1) ^ 2 / 1000 + 1 := by
    refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
    have hlt1000 : (q + 1) ^ 2 < 1000 * ((q + 1) ^ 2 / 1000 + 1) :=
      Nat.lt_mul_div_succ _ (by decide : 0 < 1000)
    calc x ^ 2
        < (q + 1) ^ 2 * 10 ^ (2 * k) := hx2_hi
      _ ≤ (1000 * ((q + 1) ^ 2 / 1000 + 1)) * 10 ^ (2 * k) :=
          Nat.mul_le_mul_right _ hlt1000.le
      _ = ((q + 1) ^ 2 / 1000 + 1) * 10 ^ (2 * k + 3) := by rw [hpow3]; ring
  have hy_ge10 : 10 ≤ y := by
    have hq2 : 10000 ≤ q ^ 2 := by nlinarith
    omega
  have hy_mul : y * 10 ^ (2 * k + 3) ≤ x ^ 2 := Nat.div_mul_le_self _ _
  have hp2k3_pos : 0 < 10 ^ (2 * k + 3) := by positivity
  have hmem3 : y % 10 ∈ Nat.digits 10 (x ^ 2) :=
    atPos_mem (2 * k + 3) (x ^ 2) (by nlinarith)
  have hmem4 : y / 10 % 10 ∈ Nat.digits 10 (x ^ 2) := by
    have hm := atPos_mem (2 * k + 4) (x ^ 2) (by
      rw [show 10 ^ (2 * k + 4) = 10 * 10 ^ (2 * k + 3) by ring]
      nlinarith)
    rwa [atPos, show 10 ^ (2 * k + 4) = 10 ^ (2 * k + 3) * 10 by ring,
      ← Nat.div_div_eq_div_mul] at hm
  have hy0_al : allowed (y % 10) = true := allowed_of_mem hsq hmem3
  have hy1_al : allowed (y / 10 % 10) = true := allowed_of_mem hsq hmem4
  have hy2_al : (!(decide (100 ≤ y)) || allowed (y / 100 % 10)) = true := by
    by_cases hy100 : 100 ≤ y
    · have hm := atPos_mem (2 * k + 5) (x ^ 2) (by
        rw [show 10 ^ (2 * k + 5) = 100 * 10 ^ (2 * k + 3) by ring]
        nlinarith)
      rw [atPos, show 10 ^ (2 * k + 5) = 10 ^ (2 * k + 3) * 100 by ring,
        ← Nat.div_div_eq_div_mul] at hm
      have hm_y : y / 100 % 10 ∈ Nat.digits 10 (x ^ 2) := hm
      simp [hy100, allowed_of_mem hsq hm_y]
    · simp [hy100]
  have hlead_q := List.all_eq_true.mp lead_check q hq_mem
  have hi_lt : y - q ^ 2 / 1000 < (q + 1) ^ 2 / 1000 + 1 - q ^ 2 / 1000 := by omega
  have hlead_y := List.all_eq_true.mp hlead_q (y - q ^ 2 / 1000) (List.mem_range.mpr hi_lt)
  have hy_add : q ^ 2 / 1000 + (y - q ^ 2 / 1000) = y := by omega
  dsimp only at hlead_y
  rw [hy_add] at hlead_y
  simp only [hy0_al, hy1_al, hy2_al, Bool.and_self,
    Bool.not_true, Bool.false_or, decide_eq_true_eq] at hlead_y
  rcases hlead_y with h9_0 | h9_1
  · rwa [← h9_0]
  · rwa [← h9_1]

theorem classify : OMA.R_oeis_a137051_R1_H3_R1.H1 := by
  intro r hr ha hb hc
  by_cases h : r < 10000
  · have hmem : r ∈ List.range 100 ++ roots 4 := by
      by_cases h' : r < 100
      · exact List.mem_append_left _ (List.mem_range.mpr h')
      · have h100 : 100 ≤ r := by omega
        have h2 := Nat.pow_le_pow_left h100 2
        have h4 := Nat.pow_le_pow_left h100 4
        have hm := root_mem 4 r (by norm_num at *; omega) (by norm_num at *; omega) ha hb
        exact List.mem_append_right _ (by simpa [Nat.mod_eq_of_lt h] using hm)
    have hsp := List.all_eq_true.mp small_check r hmem
    simp only [smallPred, hr, clean_of ha, clean_of hb, hc, decide_true,
      Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hsp
    rcases hsp with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · have h10000 : 10000 ≤ r := by omega
    refine Or.inr (Or.inr (Or.inr ⟨h10000, ?_⟩))
    have h2 : 10 ^ 7 ≤ r ^ 2 := (by decide : 10 ^ 7 ≤ 10000 ^ 2).trans (Nat.pow_le_pow_left h10000 2)
    have h4 : 10 ^ 7 ≤ r ^ 4 := (by decide : 10 ^ 7 ≤ 10000 ^ 4).trans (Nat.pow_le_pow_left h10000 4)
    have hrm := root_mem 7 r h2 h4 ha hb
    have hsev := List.all_eq_true.mp seven_check (r % 10 ^ 7) hrm
    have hlow2_sub : low 7 ((r % 10 ^ 7) ^ 2) ⊆ (Nat.digits 10 (r ^ 2)).toFinset := by
      rw [low_mod]
      exact low_subset 7 (r ^ 2) h2
    have hlow4_sub : low 7 ((r % 10 ^ 7) ^ 4) ⊆ (Nat.digits 10 (r ^ 4)).toFinset := by
      rw [low_mod]
      exact low_subset 7 (r ^ 4) h4
    have hlow2_card : (low 7 ((r % 10 ^ 7) ^ 2)).card ≤ 3 :=
      (Finset.card_le_card hlow2_sub).trans hc
    simp only [sevenPred, hlow2_card, decide_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, decide_eq_true_eq] at hsev
    rcases hsev with ⟨h145_low, h1458_low⟩
    have h145_sub : ({1, 4, 5} : Finset ℕ) ⊆ (Nat.digits 10 (r ^ 2)).toFinset :=
      h145_low.trans hlow2_sub
    have h145_eq : (Nat.digits 10 (r ^ 2)).toFinset = {1, 4, 5} :=
      (Finset.eq_of_subset_of_card_le h145_sub
        (hc.trans (by decide : 3 ≤ ({1, 4, 5} : Finset ℕ).card))).symm
    have h1458_sub : ({1, 4, 5, 8} : Finset ℕ) ⊆ (Nat.digits 10 (r ^ 4)).toFinset :=
      h1458_low.trans hlow4_sub
    have hr2_100 : 100 ≤ r ^ 2 := by omega
    have hsq_eq : (r ^ 2) ^ 2 = r ^ 4 := by ring
    have h9_mem : 9 ∈ Nat.digits 10 (r ^ 4) := by
      rw [← hsq_eq]
      exact nine_mem_sq_of_digits_145 (r ^ 2) hr2_100 h145_eq (by rwa [hsq_eq])
    have hr4_sub : (Nat.digits 10 (r ^ 4)).toFinset ⊆ {1, 4, 5, 8, 9} :=
      fun d hd => hb d (List.mem_toFinset.mp hd)
    have hr4_eq : (Nat.digits 10 (r ^ 4)).toFinset = {1, 4, 5, 8, 9} := by
      refine Finset.Subset.antisymm hr4_sub (fun d hd => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact h1458_sub (by decide)
      · exact h1458_sub (by decide)
      · exact h1458_sub (by decide)
      · exact h1458_sub (by decide)
      · exact List.mem_toFinset.mpr h9_mem
    exact ⟨h145_eq, hr4_eq⟩

end MixedSquarePalette

theorem OMA.solution : OMA.R_oeis_a137051_R1_H3_R1.H1 := MixedSquarePalette.classify
