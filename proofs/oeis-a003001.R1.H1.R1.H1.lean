import OMAReductions.R_oeis_a003001_R1_H1_R1

-- Proof of oeis-a003001.R1.H1.R1.H1
-- Characterization of reduced numbers of persistence 0 and 1 and the exact
-- digit-product image of reduced numbers with persistence in [3, 11].

namespace OMA.P_oeis_a003001_R1_H1_R1_H1

open OMA.S_oeis_a003001

private lemma p10_of_lt_ten {n : ℕ} (hn : n < 10) : p10 n = n := by
  by_cases h0 : n = 0
  · subst h0; simp [p10]
  · simp only [p10, h0, ↓reduceIte]
    rw [Nat.digits_of_lt 10 n h0 hn]
    simp

private lemma p10_le (n : ℕ) : p10 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h10 : n < 10
    · rw [p10_of_lt_ten h10]
    · have hn0 : n ≠ 0 := by omega
      have hdiv_lt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      have hdiv_pos : 0 < n / 10 := by omega
      have hdig : Nat.digits 10 n = (n % 10) :: Nat.digits 10 (n / 10) :=
        Nat.digits_def' (by decide : 1 < 10) (by omega)
      have hp : p10 n = (n % 10) * p10 (n / 10) := by
        simp only [p10, hn0, ↓reduceIte, Nat.ne_of_gt hdiv_pos, hdig, List.prod_cons]
      have hsub := ih (n / 10) hdiv_lt
      have hmod : n % 10 ≤ 9 := by omega
      calc p10 n = (n % 10) * p10 (n / 10) := hp
        _ ≤ 9 * (n / 10) := Nat.mul_le_mul hmod hsub
        _ ≤ n := by omega

private lemma p10_lt_of_ge_ten {n : ℕ} (hn : 10 ≤ n) : p10 n < n := by
  have hn0 : n ≠ 0 := by omega
  have hdiv_pos : 0 < n / 10 := by omega
  have hdig : Nat.digits 10 n = (n % 10) :: Nat.digits 10 (n / 10) :=
    Nat.digits_def' (by decide : 1 < 10) (by omega)
  have hp : p10 n = (n % 10) * p10 (n / 10) := by
    simp only [p10, hn0, ↓reduceIte, Nat.ne_of_gt hdiv_pos, hdig, List.prod_cons]
  have hsub := p10_le (n / 10)
  have hmod : n % 10 ≤ 9 := by omega
  calc p10 n = (n % 10) * p10 (n / 10) := hp
    _ ≤ 9 * (n / 10) := Nat.mul_le_mul hmod hsub
    _ < n := by omega

private lemma p10_iter_lt_ten (n : ℕ) : ∃ k : ℕ, p10^[k] n < 10 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h10 : n < 10
    · exact ⟨0, by simpa using h10⟩
    · obtain ⟨k, hk⟩ := ih (p10 n) (p10_lt_of_ge_ten (by omega))
      exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

private lemma p10_iter_lt_ten_mono {n k m : ℕ} (hk : p10^[k] n < 10) (hkm : k ≤ m) :
    p10^[m] n < 10 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [p10_of_lt_ten ih]
    exact ih

private lemma persistence_le_iff {n k : ℕ} : persistence n ≤ k ↔ p10^[k] n < 10 := by
  constructor
  · intro h
    have hmem : persistence n ∈ {j : ℕ | p10^[j] n < 10} := Nat.sInf_mem (p10_iter_lt_ten n)
    exact p10_iter_lt_ten_mono hmem h
  · intro h
    exact Nat.sInf_le h

private lemma persistence_eq_zero_iff {n : ℕ} : persistence n = 0 ↔ n < 10 := by
  rw [← Nat.le_zero, persistence_le_iff]
  simp

private lemma persistence_succ_of_ge_ten {n : ℕ} (hn : 10 ≤ n) :
    persistence n = persistence (p10 n) + 1 := by
  apply le_antisymm
  · rw [persistence_le_iff, Function.iterate_succ_apply]
    exact persistence_le_iff.mp le_rfl
  · by_contra hlt
    have hle : persistence n ≤ persistence (p10 n) := by omega
    have hpos : persistence n ≠ 0 := by
      intro h0
      have := persistence_eq_zero_iff.mp h0
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hm_lt : p10^[m] (p10 n) < 10 := by
      have hspec : p10^[persistence n] n < 10 := Nat.sInf_mem (p10_iter_lt_ten n)
      rw [hm, Function.iterate_succ_apply] at hspec
      exact hspec
    have := persistence_le_iff.mpr hm_lt
    omega

private lemma isReduced_of_lt_ten {n : ℕ} (hn : n < 10) : IsReduced n := by
  intro m hm
  rw [p10_of_lt_ten hn] at hm
  rw [← hm]
  exact p10_le m

private lemma p10_zero_of_zero_mem_digits {n : ℕ} (h0 : 0 ∈ Nat.digits 10 n) : p10 n = 0 := by
  by_cases hn : n = 0
  · simp [p10, hn]
  · simp only [p10, hn, ↓reduceIte]
    exact List.prod_eq_zero h0

private lemma zero_not_mem_digits_of_p10_pos {n : ℕ} (hp : 0 < p10 n) : 0 ∉ Nat.digits 10 n := by
  intro h0
  have := p10_zero_of_zero_mem_digits h0
  omega

private lemma smooth_of_digit {d : ℕ} (hd0 : d ≠ 0) (hd10 : d < 10) :
    ∃ a b c e : ℕ, d = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e := by
  interval_cases d
  · exact absurd rfl hd0
  · exact ⟨0, 0, 0, 0, by decide⟩
  · exact ⟨1, 0, 0, 0, by decide⟩
  · exact ⟨0, 1, 0, 0, by decide⟩
  · exact ⟨2, 0, 0, 0, by decide⟩
  · exact ⟨0, 0, 1, 0, by decide⟩
  · exact ⟨1, 1, 0, 0, by decide⟩
  · exact ⟨0, 0, 0, 1, by decide⟩
  · exact ⟨3, 0, 0, 0, by decide⟩
  · exact ⟨0, 2, 0, 0, by decide⟩

private lemma smooth_of_prod_digits :
    ∀ L : List ℕ, (∀ d ∈ L, d ≠ 0 ∧ d < 10) →
      ∃ a b c e : ℕ, L.prod = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e
  | [], _ => ⟨0, 0, 0, 0, by simp⟩
  | d :: rest, h => by
    obtain ⟨a1, b1, c1, e1, hd⟩ := smooth_of_digit (h d (by simp)).1 (h d (by simp)).2
    obtain ⟨a2, b2, c2, e2, hr⟩ := smooth_of_prod_digits rest (fun x hx => h x (by simp [hx]))
    refine ⟨a1 + a2, b1 + b2, c1 + c2, e1 + e2, ?_⟩
    rw [List.prod_cons, hd, hr]
    ring

private lemma smooth_of_p10_pos {n : ℕ} (hp : 0 < p10 n) :
    ∃ a b c e : ℕ, p10 n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e := by
  have hn0 : n ≠ 0 := by
    intro h0; subst h0; simp [p10] at hp
  have h0not : 0 ∉ Nat.digits 10 n := zero_not_mem_digits_of_p10_pos hp
  simp only [p10, hn0, ↓reduceIte]
  apply smooth_of_prod_digits
  intro d hd
  exact ⟨fun h => h0not (h ▸ hd), Nat.digits_lt_base (by decide) hd⟩

private lemma exists_p10_eq_smooth (a b c e : ℕ) :
    ∃ n : ℕ, p10 n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e := by
  let L : List ℕ :=
    List.replicate a 2 ++ List.replicate b 3 ++ List.replicate c 5 ++ List.replicate e 7
  by_cases hL : L = []
  · have ha : a = 0 := by
      have : L.length = 0 := by simp [hL]
      simp [L] at this; omega
    have hb : b = 0 := by
      have : L.length = 0 := by simp [hL]
      simp [L] at this; omega
    have hc : c = 0 := by
      have : L.length = 0 := by simp [hL]
      simp [L] at this; omega
    have he : e = 0 := by
      have : L.length = 0 := by simp [hL]
      simp [L] at this; omega
    subst ha; subst hb; subst hc; subst he
    exact ⟨1, by rw [p10_of_lt_ten (by decide)]; simp⟩
  · let n := Nat.ofDigits 10 L
    have hlt : ∀ d ∈ L, d < 10 := by
      intro d hd
      simp only [L, List.mem_append, List.mem_replicate] at hd
      rcases hd with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
    have hne0 : ∀ d ∈ L, d ≠ 0 := by
      intro d hd
      simp only [L, List.mem_append, List.mem_replicate] at hd
      rcases hd with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
    have hlast : L.getLast hL ≠ 0 := hne0 _ (List.getLast_mem hL)
    have hdig : Nat.digits 10 n = L := Nat.digits_ofDigits 10 (by decide) L hlt (fun h => hlast)
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, Nat.digits_zero] at hdig
      exact hL hdig.symm
    refine ⟨n, ?_⟩
    simp only [p10, hn0, ↓reduceIte, hdig, L, List.prod_append, List.prod_replicate]

private lemma exists_reduced_p10_eq {P : ℕ} (hex : ∃ m : ℕ, p10 m = P) :
    ∃ n : ℕ, IsReduced n ∧ p10 n = P := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro m hm
  rw [Nat.find_spec hex] at hm
  exact Nat.find_min' hex hm

private lemma list_prod_pos : ∀ L : List ℕ, (∀ d ∈ L, 0 < d) → 0 < L.prod
  | [], _ => by simp
  | d :: rest, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (h d (by simp)) (list_prod_pos rest fun x hx => h x (by simp [hx]))

private lemma p10_of_mixed_digits {P : ℕ} (h0 : 0 ∉ Nat.digits 10 P) (h5 : 5 ∈ Nat.digits 10 P)
    (heven : ∃ d ∈ Nat.digits 10 P, Even d) :
    10 ≤ p10 P ∧ p10^[10] P < 10 := by
  have hP0 : P ≠ 0 := by
    intro h; subst h; simp at h5
  have hpos : 0 < p10 P := by
    simp only [p10, hP0, ↓reduceIte]
    exact list_prod_pos _ fun d hd => Nat.pos_of_ne_zero (fun h => h0 (h ▸ hd))
  have h5_dvd : 5 ∣ p10 P := by
    simp only [p10, hP0, ↓reduceIte]
    exact List.dvd_prod h5
  obtain ⟨d, hd_mem, hd_even⟩ := heven
  have h2_dvd : 2 ∣ p10 P := by
    simp only [p10, hP0, ↓reduceIte]
    exact dvd_trans (even_iff_two_dvd.mp hd_even) (List.dvd_prod hd_mem)
  have h10_dvd : 10 ∣ p10 P := by omega
  have h10_le : 10 ≤ p10 P := Nat.le_of_dvd hpos h10_dvd
  have hzero_mem : 0 ∈ Nat.digits 10 (p10 P) := by
    have hdig := Nat.digits_def' (by decide : 1 < 10) hpos
    rw [hdig]
    have hmod : p10 P % 10 = 0 := Nat.mod_eq_zero_of_dvd h10_dvd
    simp [hmod]
  have hp2 : p10^[2] P = 0 := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact p10_zero_of_zero_mem_digits hzero_mem
  have hp10 : p10^[10] P < 10 := by
    apply p10_iter_lt_ten_mono (k := 2) _ (by decide)
    rw [hp2]; decide
  exact ⟨h10_le, hp10⟩

theorem main : OMA.R_oeis_a003001_R1_H1_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · rintro ⟨_, h0⟩
      exact persistence_eq_zero_iff.mp h0
    · intro hlt
      exact ⟨isReduced_of_lt_ten hlt, persistence_eq_zero_iff.mpr hlt⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hred h1
    have h10 : 10 ≤ n := by
      by_contra hlt
      have := persistence_eq_zero_iff.mpr (by omega : n < 10)
      omega
    have hp_lt : p10 n < 10 := by
      have := persistence_le_iff.mp (show persistence n ≤ 1 by omega)
      simpa using this
    have hle := hred (p10 n) (p10_of_lt_ten hp_lt)
    omega
  · ext P
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨n, ⟨_, hlo, hhi⟩, rfl⟩
      have hn10 : 10 ≤ n := by
        by_contra hlt
        have := persistence_eq_zero_iff.mpr (by omega : n < 10)
        omega
      have hpers : persistence n = persistence (p10 n) + 1 := persistence_succ_of_ge_ten hn10
      have hp_ge2 : 2 ≤ persistence (p10 n) := by omega
      have hp_le10 : persistence (p10 n) ≤ 10 := by omega
      have h10_p : 10 ≤ p10 (p10 n) := by
        by_contra hlt
        have hle1 : persistence (p10 n) ≤ 1 := persistence_le_iff.mpr (by simpa using (show p10 (p10 n) < 10 by omega))
        omega
      have hiter10 : p10^[10] (p10 n) < 10 := persistence_le_iff.mp hp_le10
      have hP_pos : 0 < p10 n := lt_of_lt_of_le (by omega) (p10_le (p10 n))
      obtain ⟨a, b, c, e, hsmooth⟩ := smooth_of_p10_pos hP_pos
      have h0not : 0 ∉ Nat.digits 10 (p10 n) := zero_not_mem_digits_of_p10_pos (by omega)
      by_cases h5 : 5 ∈ Nat.digits 10 (p10 n)
      · by_cases hev : ∃ d ∈ Nat.digits 10 (p10 n), Even d
        · exact Or.inl ⟨⟨a, b, c, e, hsmooth⟩, h0not, h5, hev⟩
        · right; right
          have hodd_digs : ∀ d ∈ Nat.digits 10 (p10 n), Odd d := by
            intro d hd
            exact Nat.not_even_iff_odd.mp fun he => hev ⟨d, hd, he⟩
          have hmod_mem : (p10 n) % 10 ∈ Nat.digits 10 (p10 n) := by
            rw [Nat.digits_def' (by decide : 1 < 10) hP_pos]
            simp
          have hmod_odd : Odd ((p10 n) % 10) := hodd_digs _ hmod_mem
          have hP_odd : Odd (p10 n) := by
            rcases hmod_odd with ⟨k, hk⟩
            refine ⟨5 * (p10 n / 10) + k, ?_⟩
            omega
          have ha0 : a = 0 := by
            by_contra ha_ne
            have h2dvd : 2 ∣ p10 n := by
              rw [hsmooth]
              have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha_ne
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2a _) _) _
            rcases hP_odd with ⟨k, hk⟩
            omega
          subst ha0
          refine ⟨⟨b, c, e, ?_⟩, h5, hodd_digs, h10_p, hiter10⟩
          simpa using hsmooth
      · right; left
        exact ⟨⟨a, b, c, e, hsmooth⟩, h0not, h5, h10_p, hiter10⟩
    · intro hR
      have hcore : (∃ a b c e : ℕ, P = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e) ∧
          10 ≤ p10 P ∧ p10^[10] P < 10 := by
        rcases hR with ⟨hs, h0, h5, hev⟩ | ⟨hs, _, _, h10p, hit⟩ | ⟨⟨b, c, e, hP⟩, _, _, h10p, hit⟩
        · exact ⟨hs, p10_of_mixed_digits h0 h5 hev⟩
        · exact ⟨hs, h10p, hit⟩
        · exact ⟨⟨0, b, c, e, by simpa using hP⟩, h10p, hit⟩
      obtain ⟨⟨a, b, c, e, rfl⟩, h10p, hit⟩ := hcore
      obtain ⟨n, hred, hn_eq⟩ := exists_reduced_p10_eq (exists_p10_eq_smooth a b c e)
      refine ⟨n, ⟨hred, ?_, ?_⟩, hn_eq⟩
      · have hP10 : 10 ≤ p10 n := by rw [hn_eq]; exact le_trans h10p (p10_le _)
        have hn10 : 10 ≤ n := le_trans hP10 (p10_le n)
        rw [persistence_succ_of_ge_ten hn10, hn_eq]
        have hpers_ge2 : 2 ≤ persistence (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e) := by
          by_contra hlt
          have hle1 : persistence (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e) ≤ 1 := by omega
          have := persistence_le_iff.mp hle1
          simp only [Function.iterate_one] at this
          omega
        omega
      · have hP10 : 10 ≤ p10 n := by rw [hn_eq]; exact le_trans h10p (p10_le _)
        have hn10 : 10 ≤ n := le_trans hP10 (p10_le n)
        rw [persistence_succ_of_ge_ten hn10, hn_eq]
        have hle10 : persistence (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e) ≤ 10 :=
          persistence_le_iff.mpr hit
        omega

end OMA.P_oeis_a003001_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a003001_R1_H1_R1.H1 :=
  OMA.P_oeis_a003001_R1_H1_R1_H1.main
