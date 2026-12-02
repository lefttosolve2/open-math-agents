import OMAReductions.R_oeis_a374645_R1

namespace OMA.P_oeis_a374645_R1_H2

open OMA.S_oeis_a374645

private lemma tab_length (N : ℕ) : (tab N).length = N + 3 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [tab, ih]

private lemma tab_getD_eq_of_le {M N i : ℕ} (hMN : M ≤ N) (hi : i < (tab M).length) :
    (tab N).getD i 0 = (tab M).getD i 0 := by
  induction N with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; rfl
  | succ K ih =>
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · rfl
    · have hMK : M ≤ K := by omega
      have hiK : i < (tab K).length := by
        have h1 := tab_length M
        have h2 := tab_length K
        omega
      rw [tab, List.getD_eq_getElem?_getD, List.getElem?_append_left hiK]
      rw [← List.getD_eq_getElem?_getD]
      exact ih hMK

private lemma tab_subset_of_le {M N : ℕ} (hMN : M ≤ N) :
    ∀ x ∈ tab M, x ∈ tab N := by
  induction hMN with
  | refl => exact fun _ hx => hx
  | @step K _ ih =>
    intro x hx
    rw [tab]
    exact List.mem_append_left _ (ih x hx)

private lemma a_eq_tab_getD {n N : ℕ} (hn : 1 ≤ n) (h : n ≤ N + 3) :
    a n = (tab N).getD (n - 1) 0 := by
  unfold a
  by_cases hle : n - 1 ≤ N
  · exact (tab_getD_eq_of_le hle (by rw [tab_length]; omega)).symm
  · have hlt : N ≤ n - 1 := by omega
    exact tab_getD_eq_of_le hlt (by rw [tab_length]; omega)

private lemma getLastD_eq_getElem (l : List ℕ) (h : l ≠ []) :
    l.getLastD 0 = l[l.length - 1]'(by have := List.length_pos_of_ne_nil h; omega) := by
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simpa [List.getLastD] using ih (List.cons_ne_nil y ys)

private lemma getLastD_append_singleton (l : List ℕ) (v : ℕ) :
    (l ++ [v]).getLastD 0 = v := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [List.getLastD] using ih

private lemma tab_getLastD_eq (N : ℕ) : (tab N).getLastD 0 = a (N + 3) := by
  have hlen : (tab N).length = N + 3 := tab_length N
  have hne : tab N ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [getLastD_eq_getElem (tab N) hne,
    a_eq_tab_getD (N := N) (by omega) (le_refl (N + 3)),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp [hlen]

private lemma mem_tab_iff (N x : ℕ) : x ∈ tab N ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ N + 3 ∧ a n = x := by
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hlen := tab_length N
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [a_eq_tab_getD (N := N) (by omega) (by omega), Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · rintro ⟨n, hn1, hn2, rfl⟩
    rw [a_eq_tab_getD (N := N) hn1 hn2]
    have hi : n - 1 < (tab N).length := by rw [tab_length]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi

private lemma mem_tab_dropLast_iff (N x : ℕ) :
    x ∈ (tab N).dropLast ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ N + 2 ∧ a n = x := by
  have hlen := tab_length N
  have hdl : (tab N).dropLast.length = N + 2 := by
    rw [List.length_dropLast, hlen]; omega
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi' : i < (tab N).length := by omega
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [a_eq_tab_getD (N := N) (by omega) (by omega), Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    simp [List.getElem_dropLast]
  · rintro ⟨n, hn1, hn2, rfl⟩
    rw [a_eq_tab_getD (N := N) hn1 (by omega)]
    have hi : n - 1 < (tab N).dropLast.length := by omega
    have hi' : n - 1 < (tab N).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    simpa [List.getElem_dropLast] using List.getElem_mem hi

private lemma a_step_eq_sInf (N : ℕ) :
    a (N + 4) = sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m} := by
  rw [a_eq_tab_getD (by omega) (show N + 4 ≤ (N + 1) + 3 by omega)]
  rw [tab, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [tab_length]; omega)]
  have hlen := tab_length N
  have hidx : N + 4 - 1 - (tab N).length = 0 := by omega
  change ([sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}][N + 4 - 1 - (tab N).length]?).getD 0 = _
  rw [hidx]
  rfl

private lemma exists_pow_not_mem (l : List ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ k : ℕ, 1 ≤ k ∧ q ^ k ∉ l := by
  let M := l.foldr max 0
  have hle : ∀ x ∈ l, x ≤ M := by
    intro x hx
    induction l with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)
  refine ⟨M + 1, by omega, fun hmem => ?_⟩
  have h1 := hle (q ^ (M + 1)) hmem
  have h2 : M + 1 < q ^ (M + 1) := by
    calc M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
      _ ≤ q ^ (M + 1) := Nat.pow_le_pow_left hq (M + 1)
  omega

private lemma tab_invariant (N : ℕ) :
    (tab N).Nodup ∧ (∀ x ∈ tab N, 1 ≤ x) ∧
    ∃ t ∈ (tab N).dropLast, 1 < Nat.gcd t ((tab N).getLastD 0) ∧
      ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ ¬ q ∣ (tab N).getLastD 0 := by
  induction N with
  | zero =>
    refine ⟨by decide, by decide, 6, by decide, by decide, 3, Nat.prime_three, by decide, by decide⟩
  | succ N ih =>
    rcases ih with ⟨hnodup, hpos, t, ht_mem, hgcd, q, hq, hqt, hqx⟩
    set Sset : Set ℕ := {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}
    have hne : Sset.Nonempty := by
      obtain ⟨k, hk1, hkmem⟩ := exists_pow_not_mem (tab N) hq.two_le
      refine ⟨q ^ k, Nat.one_le_pow k q hq.pos, hkmem, ?_, t, ht_mem, hgcd, ?_⟩
      · exact (hq.coprime_iff_not_dvd.mpr hqx).symm.pow_right k
      · have hdvd : q ∣ Nat.gcd (q ^ k) t := Nat.dvd_gcd (dvd_pow_self q (by omega)) hqt
        have hposg : 0 < Nat.gcd (q ^ k) t :=
          Nat.gcd_pos_of_pos_left t (pow_pos hq.pos k)
        have := Nat.le_of_dvd hposg hdvd
        have := hq.two_le
        omega
    have hm_mem : sInf Sset ∈ Sset := Nat.sInf_mem hne
    rcases hm_mem with ⟨hm1, hm_not, hm_cop, t', ht'_mem, hgt'x, hgm_t'⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [tab, List.nodup_append]
      exact ⟨hnodup, List.nodup_singleton _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hm_not (heq ▸ hx)⟩
    · intro x hx
      rw [tab, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hpos x hx
      · exact hm1
    · have hlast : (tab (N + 1)).getLastD 0 = sInf Sset := by
        rw [tab, getLastD_append_singleton]
      have hdl : (tab (N + 1)).dropLast = tab N := by
        rw [tab, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
        simp
      rw [hlast, hdl]
      have ht'_in : t' ∈ tab N := List.dropLast_subset _ ht'_mem
      let p := (Nat.gcd t' ((tab N).getLastD 0)).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ Nat.gcd t' ((tab N).getLastD 0) := Nat.minFac_dvd _
      have hpt' : p ∣ t' := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpx : p ∣ (tab N).getLastD 0 := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpm : ¬ p ∣ sInf Sset := by
        intro hpm
        have := Nat.dvd_gcd hpx hpm
        rw [hm_cop.gcd_eq_one] at this
        exact hp.not_dvd_one this
      refine ⟨t', ht'_in, by rwa [Nat.gcd_comm], p, hp, hpt', hpm⟩

private lemma a_step_spec (N : ℕ) :
    1 ≤ a (N + 4) ∧ a (N + 4) ∉ tab N ∧ Ok (tab N) (a (N + 4)) ∧
    ∀ m : ℕ, 1 ≤ m → m ∉ tab N → Ok (tab N) m → a (N + 4) ≤ m := by
  have hinv := tab_invariant N
  rcases hinv with ⟨_, _, t, ht_mem, hgcd, q, hq, hqt, hqx⟩
  set Sset : Set ℕ := {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}
  have hne : Sset.Nonempty := by
    obtain ⟨k, hk1, hkmem⟩ := exists_pow_not_mem (tab N) hq.two_le
    refine ⟨q ^ k, Nat.one_le_pow k q hq.pos, hkmem, ?_, t, ht_mem, hgcd, ?_⟩
    · exact (hq.coprime_iff_not_dvd.mpr hqx).symm.pow_right k
    · have hdvd : q ∣ Nat.gcd (q ^ k) t := Nat.dvd_gcd (dvd_pow_self q (by omega)) hqt
      have hposg : 0 < Nat.gcd (q ^ k) t :=
        Nat.gcd_pos_of_pos_left t (pow_pos hq.pos k)
      have := Nat.le_of_dvd hposg hdvd
      have := hq.two_le
      omega
  have hm := Nat.sInf_mem hne
  rw [← a_step_eq_sInf N] at hm
  refine ⟨hm.1, hm.2.1, hm.2.2, fun m hm1 hmn hok => ?_⟩
  rw [a_step_eq_sInf N]
  exact Nat.sInf_le ⟨hm1, hmn, hok⟩

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  have hmem : a n ∈ tab (n - 1) := (mem_tab_iff (n - 1) (a n)).mpr ⟨n, hn, by omega, rfl⟩
  exact (tab_invariant (n - 1)).2.1 (a n) hmem

private lemma a_injective {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    have hnodup := (tab_invariant (j - 1)).1
    have hi_lt : i - 1 < (tab (j - 1)).length := by rw [tab_length]; omega
    have hj_lt : j - 1 < (tab (j - 1)).length := by rw [tab_length]; omega
    have hget : (tab (j - 1))[i - 1] = (tab (j - 1))[j - 1] := by
      have ha_i := a_eq_tab_getD hi (show i ≤ (j - 1) + 3 by omega)
      have ha_j := a_eq_tab_getD hj (show j ≤ (j - 1) + 3 by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt] at ha_i
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt] at ha_j
      simpa using ha_i.symm.trans (h.trans ha_j)
    have hfin_eq : (⟨i - 1, hi_lt⟩ : Fin (tab (j - 1)).length) = ⟨j - 1, hj_lt⟩ :=
      List.nodup_iff_injective_getElem.mp hnodup hget
    simp only [Fin.mk.injEq] at hfin_eq
    omega

private def InRange (x : ℕ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ a n = x

private lemma inRange_of_infinitely_ok {m : ℕ} (hm : 1 ≤ m)
    (hinf : Set.Infinite {N : ℕ | Ok (tab N) m}) : InRange m := by
  by_contra hnot
  have hfin : {n : ℕ | 1 ≤ n ∧ a n < m}.Finite := by
    refine Set.Finite.of_finite_image (f := a) (Set.finite_lt_nat m |>.subset ?_) ?_
    · rintro _ ⟨n, ⟨_, hlt⟩, rfl⟩; exact hlt
    · intro i hi j hj hij
      exact a_injective hi.1 hj.1 hij
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  obtain ⟨N, hN_ok, hN_gt⟩ := hinf.exists_gt N₀
  have hm_not : m ∉ tab N := by
    intro hmem
    obtain ⟨n, hn1, _, rfl⟩ := (mem_tab_iff N m).mp hmem
    exact hnot ⟨n, hn1, rfl⟩
  have hle := (a_step_spec N).2.2.2 m hm hm_not hN_ok
  have hnot_lt : ¬ a (N + 4) < m := by
    intro hlt
    have hmem : N + 4 ∈ {n : ℕ | 1 ≤ n ∧ a n < m} := ⟨by omega, hlt⟩
    have := hN₀ hmem
    omega
  have heq : a (N + 4) = m := by omega
  exact hnot ⟨N + 4, by omega, heq⟩

private def InfPrime (p : ℕ) : Prop :=
  p.Prime ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ p ∣ a n}

private lemma exists_infPrime : ∃ p : ℕ, InfPrime p := by
  by_contra hno
  push_neg at hno
  have hfin : ∀ p : ℕ, p.Prime → {n : ℕ | 1 ≤ n ∧ p ∣ a n}.Finite := by
    intro p hp
    have := hno p
    unfold InfPrime at this
    simpa [hp] using this
  have hfin2 := hfin 2 Nat.prime_two
  obtain ⟨N₂, hN₂⟩ := hfin2.bddAbove
  have hfin2_vals : (a '' {n : ℕ | 1 ≤ n ∧ 2 ∣ a n}).Finite := hfin2.image a
  obtain ⟨B₂, hB₂⟩ := hfin2_vals.bddAbove
  have hfin_small : ({n : ℕ | 1 ≤ n ∧ ∃ r : ℕ, r.Prime ∧ r ≤ B₂ ∧ r ∣ a n}).Finite := by
    have hsub : {n : ℕ | 1 ≤ n ∧ ∃ r : ℕ, r.Prime ∧ r ≤ B₂ ∧ r ∣ a n} ⊆
        ⋃ r ∈ (Finset.range (B₂ + 1)).filter Nat.Prime, {n : ℕ | 1 ≤ n ∧ r ∣ a n} := by
      rintro n ⟨hn1, r, hrp, hrle, hrd⟩
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨r, ⟨by omega, hrp⟩, hn1, hrd⟩
    refine Set.Finite.subset ?_ hsub
    exact (Finset.finite_toSet _).biUnion fun r hr =>
      hfin r (Finset.mem_filter.mp hr).2
  obtain ⟨N₃', hN₃'⟩ := hfin_small.bddAbove
  let N₃ := max N₂ N₃' + 1
  have hstep_prime : ∀ N : ℕ, N₃ ≤ N →
      (a (N + 4)).Prime ∧ ∃ t ∈ tab N, a (N + 4) ∣ t := by
    intro N hN
    have hspec := a_step_spec N
    set m := a (N + 4)
    set x := a (N + 3)
    have hx_eq : (tab N).getLastD 0 = x := tab_getLastD_eq N
    have h2x : ¬ 2 ∣ x := by
      intro h2
      have : N + 3 ≤ N₂ := hN₂ ⟨by omega, h2⟩
      omega
    rcases hspec.2.2.1 with ⟨hcop, t, ht_dl, hgtx, hgmt⟩
    rw [hx_eq] at hcop hgtx
    let q := (Nat.gcd m t).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ Nat.gcd m t := Nat.minFac_dvd _
    have hqm : q ∣ m := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqt : q ∣ t := hqd.trans (Nat.gcd_dvd_right _ _)
    have hqgt : B₂ < q := by
      by_contra hle
      have : N + 4 ≤ N₃' := hN₃' ⟨by omega, q, hq, by omega, hqm⟩
      omega
    have hqx : ¬ q ∣ x := by
      intro hqx
      have := Nat.dvd_gcd hqx hqm
      rw [hcop.gcd_eq_one] at this
      exact hq.not_dvd_one this
    have h2q_not : 2 * q ∉ tab N := by
      intro hmem
      obtain ⟨n, hn1, _, heq⟩ := (mem_tab_iff N (2 * q)).mp hmem
      have h2d : 2 ∣ a n := by rw [heq]; exact dvd_mul_right 2 q
      have hle : a n ≤ B₂ := hB₂ ⟨n, ⟨hn1, h2d⟩, rfl⟩
      omega
    have h2q_ok : Ok (tab N) (2 * q) := by
      refine ⟨?_, t, ht_dl, ?_, ?_⟩
      · rw [hx_eq]
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2x).symm).mul_right
          ((hq.coprime_iff_not_dvd.mpr hqx).symm)
      · rwa [hx_eq]
      · have hd : q ∣ Nat.gcd (2 * q) t := Nat.dvd_gcd (dvd_mul_left q 2) hqt
        have hp : 0 < Nat.gcd (2 * q) t := Nat.gcd_pos_of_pos_left t (by have := hq.pos; omega)
        have := Nat.le_of_dvd hp hd
        have := hq.two_le
        omega
    have hm_le : m ≤ 2 * q := hspec.2.2.2 (2 * q) (by have := hq.pos; omega) h2q_not h2q_ok
    rcases hqm with ⟨k, hk⟩
    have hm_pos : 1 ≤ m := hspec.1
    have hk_cases : k = 1 ∨ k = 2 := by
      have hqpos := hq.pos
      have hk1 : 1 ≤ k := by
        by_contra h
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hk2 : k ≤ 2 := by
        by_contra h
        have : 3 ≤ k := by omega
        nlinarith
      omega
    rcases hk_cases with rfl | rfl
    · simp only [mul_one] at hk
      rw [hk]
      exact ⟨hq, t, List.dropLast_subset _ ht_dl, hqt⟩
    · exfalso
      have h2m : 2 ∣ a (N + 4) := by change 2 ∣ m; rw [hk]; exact dvd_mul_left 2 q
      have hle : a (N + 4) ≤ B₂ := hB₂ ⟨N + 4, ⟨by omega, h2m⟩, rfl⟩
      change m ≤ B₂ at hle
      omega
  let P₀ : Finset ℕ := (tab N₃).toFinset.biUnion Nat.primeFactors
  have hP₀ : ∀ k : ℕ, ∀ x ∈ tab (N₃ + k), ∀ q ∈ x.primeFactors, q ∈ P₀ := by
    intro k
    induction k with
    | zero =>
      intro x hx q hq
      exact Finset.mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr hx, hq⟩
    | succ k ih =>
      intro x hx q hq
      rw [Nat.add_succ, tab, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih x hx q hq
      · have heq : sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab (N₃ + k) ∧ Ok (tab (N₃ + k)) m} =
            a (N₃ + k + 4) := (a_step_eq_sInf (N₃ + k)).symm
        rw [heq] at hq
        obtain ⟨hp, t, ht_mem, hdt⟩ := hstep_prime (N₃ + k) (by omega)
        have hq_eq : q = a (N₃ + k + 4) := by
          have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
          exact (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqd
        subst hq_eq
        have ht_ne : t ≠ 0 := by
          have := (tab_invariant (N₃ + k)).2.1 t ht_mem
          omega
        exact ih t ht_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hdt, ht_ne⟩)
  have hsub : Set.range (fun k : ℕ => a (N₃ + k + 4)) ⊆ (P₀ : Set ℕ) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨hp, _, _⟩ := hstep_prime (N₃ + k) (by omega)
    have hmem : a (N₃ + k + 4) ∈ tab (N₃ + (k + 1)) :=
      (mem_tab_iff _ _).mpr ⟨N₃ + k + 4, by omega, by omega, rfl⟩
    have hpf : a (N₃ + k + 4) ∈ (a (N₃ + k + 4)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_refl _, hp.ne_zero⟩
    exact hP₀ (k + 1) _ hmem _ hpf
  have hinf_range : (Set.range (fun k : ℕ => a (N₃ + k + 4))).Infinite := by
    refine Set.infinite_range_of_injective fun i j hij => ?_
    have := a_injective (by omega) (by omega) hij
    omega
  exact hinf_range (P₀.finite_toSet.subset hsub)

private lemma mem_tab_dropLast_eventually {t : ℕ} (ht : InRange t) :
    ∃ N_t : ℕ, ∀ N ≥ N_t, t ∈ (tab N).dropLast := by
  rcases ht with ⟨n, hn1, rfl⟩
  exact ⟨n, fun N hN => (mem_tab_dropLast_iff N (a n)).mpr ⟨n, hn1, by omega, rfl⟩⟩

private lemma infPrime_of_shared_term {p q t : ℕ} (hp : InfPrime p) (hq : q.Prime)
    (ht : InRange t) (hpt : p ∣ t) (hqt : q ∣ t) : InfPrime q := by
  by_cases hpq : q = p
  · rwa [hpq]
  by_contra hnq
  have hfinq : {n : ℕ | 1 ≤ n ∧ q ∣ a n}.Finite := by
    unfold InfPrime at hnq
    simpa [hq] using hnq
  obtain ⟨Nq, hNq⟩ := hfinq.bddAbove
  have hfin_pow : {k : ℕ | 1 ≤ k ∧ InRange (q ^ k)}.Finite := by
    have hsub : {k : ℕ | 1 ≤ k ∧ InRange (q ^ k)} ⊆
        (fun k => q ^ k) ⁻¹' (a '' {n : ℕ | 1 ≤ n ∧ q ∣ a n}) := by
      rintro k ⟨hk1, n, hn1, heq⟩
      exact ⟨n, ⟨hn1, by rw [heq]; exact dvd_pow_self q (by omega)⟩, heq⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.preimage ?_ (hfinq.image a)
    intro i _ j _ hij
    exact Nat.pow_right_injective hq.two_le hij
  obtain ⟨k0, hk0⟩ := hfin_pow.bddAbove
  let k := k0 + 1
  have hqk_not : ¬ InRange (q ^ k) := by
    intro hmem
    have : k ≤ k0 := hk0 ⟨by omega, hmem⟩
    omega
  obtain ⟨Nt, hNt⟩ := mem_tab_dropLast_eventually ht
  have hinf_N : Set.Infinite {N : ℕ | Ok (tab N) (q ^ k)} := by
    have hinf_p : Set.Infinite {n : ℕ | max (Nq + 1) (Nt + 3) ≤ n ∧ p ∣ a n} := by
      refine (hp.2.diff (Set.finite_lt_nat (max (Nq + 1) (Nt + 3)))).mono ?_
      rintro n ⟨⟨_, hpn⟩, hge⟩
      simp only [Set.mem_setOf_eq] at hge ⊢
      exact ⟨by omega, hpn⟩
    refine Set.Infinite.mono ?_ (hinf_p.image (f := fun n => n - 3)
      (by intro i hi j hj hij; dsimp only at hij; simp only [Set.mem_setOf_eq] at hi hj; omega))
    rintro N ⟨n, ⟨hnge, hpn⟩, rfl⟩
    dsimp only
    have hNge : Nt ≤ n - 3 := by omega
    have hnq_an : ¬ q ∣ a n := by
      intro hqa
      have := hNq ⟨by omega, hqa⟩
      omega
    have hlast : (tab (n - 3)).getLastD 0 = a n := by
      rw [tab_getLastD_eq]
      congr 1; omega
    refine ⟨?_, t, hNt (n - 3) hNge, ?_, ?_⟩
    · rw [hlast]
      exact (hq.coprime_iff_not_dvd.mpr hnq_an).symm.pow_right k
    · rw [hlast]
      have hd : p ∣ Nat.gcd t (a n) := Nat.dvd_gcd hpt hpn
      have hpos : 0 < Nat.gcd t (a n) := Nat.gcd_pos_of_pos_right t (a_pos (by omega))
      have := Nat.le_of_dvd hpos hd
      have := hp.1.two_le
      omega
    · have hd : q ∣ Nat.gcd (q ^ k) t := Nat.dvd_gcd (dvd_pow_self q (by omega)) hqt
      have hpos : 0 < Nat.gcd (q ^ k) t := Nat.gcd_pos_of_pos_left t (pow_pos hq.pos k)
      have := Nat.le_of_dvd hpos hd
      have := hq.two_le
      omega
  exact hqk_not (inRange_of_infinitely_ok (Nat.one_le_pow k q hq.pos) hinf_N)

private lemma exists_shared_prime {p : ℕ} (hp : InfPrime p) :
    ∃ t₀ q₀ : ℕ, InRange t₀ ∧ q₀.Prime ∧ q₀ ≠ p ∧ p ∣ t₀ ∧ q₀ ∣ t₀ := by
  have hex : ∃ n : ℕ, 1 ≤ n ∧ p ∣ a n := by
    obtain ⟨n, hn⟩ := hp.2.nonempty
    exact ⟨n, hn⟩
  let n₀ := Nat.find hex
  have hn₀ : 1 ≤ n₀ ∧ p ∣ a n₀ := Nat.find_spec hex
  have hmin : ∀ m < n₀, ¬ (1 ≤ m ∧ p ∣ a m) := fun m hm => Nat.find_min hex hm
  by_cases hle : n₀ ≤ 3
  · have h1 : a 1 = 1 := rfl
    have h2 : a 2 = 6 := by rw [a_eq_tab_getD (by omega) (show 2 ≤ 0 + 3 by omega)]; rfl
    have h3 : a 3 = 2 := by rw [a_eq_tab_getD (by omega) (show 3 ≤ 0 + 3 by omega)]; rfl
    have hne1 : n₀ ≠ 1 := by
      intro h; rw [h, h1] at hn₀; exact hp.1.not_dvd_one hn₀.2
    have hne3 : n₀ ≠ 3 := by
      intro h; rw [h, h3] at hn₀
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp hn₀.2
      subst hp2
      exact hmin 2 (by omega) ⟨by omega, by rw [h2]; decide⟩
    have hn0_eq : n₀ = 2 := by omega
    rw [hn0_eq, h2] at hn₀
    have hp23 : p = 2 ∨ p = 3 := by
      have hle6 : p ≤ 6 := Nat.le_of_dvd (by decide) hn₀.2
      have h2p : 2 ≤ p := hp.1.two_le
      by_contra h
      have h456 : p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases h456 with h4 | h5 | h6
      · have := hp.1; rw [h4] at this; norm_num at this
      · have := hn₀.2; rw [h5] at this; norm_num at this
      · have := hp.1; rw [h6] at this; norm_num at this
    rcases hp23 with hp2 | hp3
    · exact ⟨6, 3, ⟨2, by omega, h2⟩, Nat.prime_three, by omega, by rw [hp2]; decide, by decide⟩
    · exact ⟨6, 2, ⟨2, by omega, h2⟩, Nat.prime_two, by omega, by rw [hp3]; decide, by decide⟩
  · let N := n₀ - 4
    have hN_eq : N + 4 = n₀ := by omega
    have hspec := a_step_spec N
    rw [hN_eq] at hspec
    rcases hspec.2.2.1 with ⟨_, t, ht_dl, _, hgat⟩
    let q₀ := (Nat.gcd (a n₀) t).minFac
    have hq₀ : q₀.Prime := Nat.minFac_prime (by omega)
    have hq₀d : q₀ ∣ Nat.gcd (a n₀) t := Nat.minFac_dvd _
    have hq₀a : q₀ ∣ a n₀ := hq₀d.trans (Nat.gcd_dvd_left _ _)
    have hq₀t : q₀ ∣ t := hq₀d.trans (Nat.gcd_dvd_right _ _)
    have hne : q₀ ≠ p := by
      intro hqp
      rw [hqp] at hq₀t
      obtain ⟨i, hi1, hi2, rfl⟩ := (mem_tab_dropLast_iff N t).mp ht_dl
      exact hmin i (by omega) ⟨hi1, hq₀t⟩
    exact ⟨a n₀, q₀, ⟨n₀, hn₀.1, rfl⟩, hq₀, hne, hn₀.2, hq₀a⟩

private lemma pow_inRange_of_infPrime {p : ℕ} (hp : InfPrime p) :
    ∀ k : ℕ, 1 ≤ k → InRange (p ^ k) := by
  intro k hk1
  by_contra hnot
  have hfin_ok : {N : ℕ | Ok (tab N) (p ^ k)}.Finite := by
    by_contra hinf
    exact hnot (inRange_of_infinitely_ok (Nat.one_le_pow k p hp.1.pos) hinf)
  obtain ⟨N₀, hN₀⟩ := hfin_ok.bddAbove
  obtain ⟨t₀, q₀, ht₀_rng, hq₀, hq₀p, hpt₀, hq₀t₀⟩ := exists_shared_prime hp
  obtain ⟨Nt₀, hNt₀⟩ := mem_tab_dropLast_eventually ht₀_rng
  have hW_inf : Set.Infinite {N : ℕ | N₀ + 1 ≤ N ∧ p ∣ a (N + 4)} := by
    have hsub : Set.Infinite {n : ℕ | N₀ + 5 ≤ n ∧ p ∣ a n} := by
      refine (hp.2.diff (Set.finite_lt_nat (N₀ + 5))).mono ?_
      rintro n ⟨⟨_, hpn⟩, hge⟩
      simp only [Set.mem_setOf_eq] at hge ⊢
      exact ⟨by omega, hpn⟩
    refine Set.Infinite.mono ?_ (hsub.image (f := fun n => n - 4)
      (by intro i hi j hj hij; dsimp only at hij; simp only [Set.mem_setOf_eq] at hi hj; omega))
    rintro N ⟨n, ⟨hn, hpn⟩, rfl⟩
    dsimp only
    have : n - 4 + 4 = n := by omega
    exact ⟨by omega, this.symm ▸ hpn⟩
  have hchoose : ∀ N : ℕ, N₀ + 1 ≤ N → p ∣ a (N + 4) →
      ∃ u : ℕ, u.Prime ∧ u ≠ p ∧ InRange (u * p) ∧ ∀ e : ℕ, 1 ≤ e → Ok (tab N) (u ^ e) := by
    intro N hN hpa
    have hspec := a_step_spec N
    set m := a (N + 4)
    set x := a (N + 3)
    have hx_eq : (tab N).getLastD 0 = x := tab_getLastD_eq N
    rcases hspec.2.2.1 with ⟨hcop, t, ht_dl, hgtx, hgmt⟩
    rw [hx_eq] at hcop hgtx
    have hpx : ¬ p ∣ x := by
      intro hpx
      have := Nat.dvd_gcd hpx hpa
      rw [hcop.gcd_eq_one] at this
      exact hp.1.not_dvd_one this
    let u := (Nat.gcd m t).minFac
    have hu : u.Prime := Nat.minFac_prime (by omega)
    have hud : u ∣ Nat.gcd m t := Nat.minFac_dvd _
    have hum : u ∣ m := hud.trans (Nat.gcd_dvd_left _ _)
    have hut : u ∣ t := hud.trans (Nat.gcd_dvd_right _ _)
    have hux : ¬ u ∣ x := by
      intro hux
      have := Nat.dvd_gcd hux hum
      rw [hcop.gcd_eq_one] at this
      exact hu.not_dvd_one this
    have hup : u ≠ p := by
      intro hup
      rw [hup] at hut
      have hok : Ok (tab N) (p ^ k) := by
        refine ⟨?_, t, ht_dl, ?_, ?_⟩
        · rw [hx_eq]; exact (hp.1.coprime_iff_not_dvd.mpr hpx).symm.pow_right k
        · rwa [hx_eq]
        · have hd : p ∣ Nat.gcd (p ^ k) t := Nat.dvd_gcd (dvd_pow_self p (by omega)) hut
          have hpos : 0 < Nat.gcd (p ^ k) t := Nat.gcd_pos_of_pos_left t (pow_pos hp.1.pos k)
          have := Nat.le_of_dvd hpos hd
          have := hp.1.two_le
          omega
      have : N ≤ N₀ := hN₀ hok
      omega
    have hup_ok : Ok (tab N) (u * p) := by
      refine ⟨?_, t, ht_dl, ?_, ?_⟩
      · rw [hx_eq]
        exact ((hu.coprime_iff_not_dvd.mpr hux).symm).mul_right
          ((hp.1.coprime_iff_not_dvd.mpr hpx).symm)
      · rwa [hx_eq]
      · have hd : u ∣ Nat.gcd (u * p) t := Nat.dvd_gcd (dvd_mul_right u p) hut
        have hpos : 0 < Nat.gcd (u * p) t := Nat.gcd_pos_of_pos_left t (mul_pos hu.pos hp.1.pos)
        have := Nat.le_of_dvd hpos hd
        have := hu.two_le
        omega
    have hup_rng : InRange (u * p) := by
      by_cases hmem : u * p ∈ tab N
      · obtain ⟨n, hn1, _, heq⟩ := (mem_tab_iff N (u * p)).mp hmem
        exact ⟨n, hn1, heq⟩
      · have hle : m ≤ u * p := hspec.2.2.2 (u * p) (mul_pos hu.pos hp.1.pos) hmem hup_ok
        have hdvd : u * p ∣ m :=
          (Nat.coprime_primes hu hp.1 |>.mpr hup).mul_dvd_of_dvd_of_dvd hum hpa
        have hge : u * p ≤ m := Nat.le_of_dvd hspec.1 hdvd
        have heq : m = u * p := le_antisymm hle hge
        exact ⟨N + 4, by omega, heq⟩
    refine ⟨u, hu, hup, hup_rng, fun e he1 => ?_⟩
    refine ⟨?_, t, ht_dl, ?_, ?_⟩
    · rw [hx_eq]; exact (hu.coprime_iff_not_dvd.mpr hux).symm.pow_right e
    · rwa [hx_eq]
    · have hd : u ∣ Nat.gcd (u ^ e) t := Nat.dvd_gcd (dvd_pow_self u (by omega)) hut
      have hpos : 0 < Nat.gcd (u ^ e) t := Nat.gcd_pos_of_pos_left t (pow_pos hu.pos e)
      have := Nat.le_of_dvd hpos hd
      have := hu.two_le
      omega
  have hpow_from_pair : ∀ {r t_r : ℕ}, r.Prime → r ≠ p → InRange t_r → p ∣ t_r → r ∣ t_r →
      (∀ e : ℕ, 1 ≤ e → InRange (r ^ e)) → False := by
    intro r t_r hr hrp htr_rng hptr hrtr hr_pows
    obtain ⟨Ntr, hNtr⟩ := mem_tab_dropLast_eventually htr_rng
    have hinf_M : Set.Infinite {M : ℕ | Ok (tab M) (p ^ k)} := by
      have hinf_idx : Set.Infinite {n : ℕ | 1 ≤ n ∧ ∃ e : ℕ, 1 ≤ e ∧ a n = r ^ e} := by
        have hsub : Set.range (fun e : ℕ => r ^ (e + 1)) ⊆
            a '' {n : ℕ | 1 ≤ n ∧ ∃ e : ℕ, 1 ≤ e ∧ a n = r ^ e} := by
          rintro _ ⟨e, rfl⟩
          obtain ⟨n, hn1, hn_eq⟩ := hr_pows (e + 1) (by omega)
          exact ⟨n, ⟨hn1, e + 1, by omega, hn_eq⟩, hn_eq⟩
        have hinf_r : (Set.range (fun e : ℕ => r ^ (e + 1))).Infinite :=
          Set.infinite_range_of_injective fun i j hij => by
            have := Nat.pow_right_injective hr.two_le hij
            omega
        by_contra hfin
        exact hinf_r ((Set.not_infinite.mp hfin).image a |>.subset hsub)
      have hinf_big : Set.Infinite {n : ℕ | Ntr + 3 ≤ n ∧ ∃ e : ℕ, 1 ≤ e ∧ a n = r ^ e} := by
        refine (hinf_idx.diff (Set.finite_lt_nat (Ntr + 3))).mono ?_
        rintro n ⟨⟨_, hre⟩, hge⟩
        simp only [Set.mem_setOf_eq] at hge ⊢
        exact ⟨by omega, hre⟩
      refine Set.Infinite.mono ?_ (hinf_big.image (f := fun n => n - 3)
        (by intro i hi j hj hij; dsimp only at hij; simp only [Set.mem_setOf_eq] at hi hj; omega))
      rintro M ⟨n, ⟨hnge, e, he1, haneq⟩, rfl⟩
      have hlast : (tab (n - 3)).getLastD 0 = r ^ e := by
        rw [tab_getLastD_eq]
        have : n - 3 + 3 = n := by omega
        rw [this, haneq]
      refine ⟨?_, t_r, hNtr (n - 3) (by omega), ?_, ?_⟩
      · rw [hlast]
        exact ((Nat.coprime_primes hr hp.1).mpr hrp).pow e k
      · rw [hlast]
        have hd : r ∣ Nat.gcd t_r (r ^ e) := Nat.dvd_gcd hrtr (dvd_pow_self r (by omega))
        have hpos : 0 < Nat.gcd t_r (r ^ e) := Nat.gcd_pos_of_pos_right t_r (pow_pos hr.pos e)
        have := Nat.le_of_dvd hpos hd
        have := hr.two_le
        omega
      · have hd : p ∣ Nat.gcd (p ^ k) t_r := Nat.dvd_gcd (dvd_pow_self p (by omega)) hptr
        have hpos : 0 < Nat.gcd (p ^ k) t_r := Nat.gcd_pos_of_pos_left t_r (pow_pos hp.1.pos k)
        have := Nat.le_of_dvd hpos hd
        have := hp.1.two_le
        omega
    exact hnot (inRange_of_infinitely_ok (Nat.one_le_pow k p hp.1.pos) hinf_M)
  let f : {N : ℕ // N₀ + 1 ≤ N ∧ p ∣ a (N + 4)} → ℕ :=
    fun x => Classical.choose (hchoose x.1 x.2.1 x.2.2)
  have hf_spec : ∀ x, (f x).Prime ∧ f x ≠ p ∧ InRange (f x * p) ∧
      ∀ e : ℕ, 1 ≤ e → Ok (tab x.1) ((f x) ^ e) :=
    fun x => Classical.choose_spec (hchoose x.1 x.2.1 x.2.2)
  by_cases hfin_img : (Set.range f).Finite
  · have : Infinite {N : ℕ // N₀ + 1 ≤ N ∧ p ∣ a (N + 4)} := hW_inf.to_subtype
    have : Finite (Set.range f) := hfin_img.to_subtype
    obtain ⟨u, hu_inf⟩ := Finite.exists_infinite_fiber (f := fun x => (⟨f x, Set.mem_range_self x⟩ : Set.range f))
    have hu_inf' : Set.Infinite ((fun x => (⟨f x, Set.mem_range_self x⟩ : Set.range f)) ⁻¹' {u}) :=
      Set.infinite_coe_iff.mp hu_inf
    obtain ⟨x₀, hx₀⟩ := hu_inf'.nonempty
    have hux₀ : f x₀ = u.1 := congrArg Subtype.val hx₀
    have hsp₀ := hf_spec x₀
    rw [hux₀] at hsp₀
    refine hpow_from_pair hsp₀.1 hsp₀.2.1 hsp₀.2.2.1 (dvd_mul_left p u.1) (dvd_mul_right u.1 p) ?_
    intro e he1
    apply inRange_of_infinitely_ok (Nat.one_le_pow e u.1 hsp₀.1.pos)
    have hinf_sub : ({x | f x = u.1}).Infinite :=
      hu_inf'.mono fun x hx => by
        have hx' : (⟨f x, Set.mem_range_self x⟩ : Set.range f) = u := hx
        exact congrArg Subtype.val hx'
    refine Set.Infinite.mono ?_ (hinf_sub.image (f := Subtype.val)
      (by intro _ _ _ _ h; exact Subtype.ext h))
    rintro N ⟨x, hx, rfl⟩
    have hsp := (hf_spec x).2.2.2 e he1
    rwa [hx] at hsp
  · have hinf_img : (Set.range f).Infinite := hfin_img
    have hq₀_pows : ∀ e : ℕ, 1 ≤ e → InRange (q₀ ^ e) := by
      intro e he1
      apply inRange_of_infinitely_ok (Nat.one_le_pow e q₀ hq₀.pos)
      have hinf_u : (Set.range f \ {q₀}).Infinite := hinf_img.diff (Set.finite_singleton q₀)
      have hinf_idx : Set.Infinite {n : ℕ | 1 ≤ n ∧ ∃ u : ℕ, u.Prime ∧ u ≠ p ∧ u ≠ q₀ ∧ a n = u * p} := by
        have hsub : (fun u => u * p) '' (Set.range f \ {q₀}) ⊆
            a '' {n : ℕ | 1 ≤ n ∧ ∃ u : ℕ, u.Prime ∧ u ≠ p ∧ u ≠ q₀ ∧ a n = u * p} := by
          rintro _ ⟨u, ⟨⟨x, rfl⟩, hne⟩, rfl⟩
          have hsp := hf_spec x
          obtain ⟨n, hn1, hn_eq⟩ := hsp.2.2.1
          exact ⟨n, ⟨hn1, f x, hsp.1, hsp.2.1, hne, hn_eq⟩, hn_eq⟩
        have hinf_prod : ((fun u => u * p) '' (Set.range f \ {q₀})).Infinite :=
          hinf_u.image (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hp.1.pos hij)
        by_contra hfin
        exact hinf_prod ((Set.not_infinite.mp hfin).image a |>.subset hsub)
      have hinf_big : Set.Infinite {n : ℕ | Nt₀ + 3 ≤ n ∧ ∃ u : ℕ, u.Prime ∧ u ≠ p ∧ u ≠ q₀ ∧ a n = u * p} := by
        refine (hinf_idx.diff (Set.finite_lt_nat (Nt₀ + 3))).mono ?_
        rintro n ⟨⟨_, hu⟩, hge⟩
        simp only [Set.mem_setOf_eq] at hge ⊢
        exact ⟨by omega, hu⟩
      refine Set.Infinite.mono ?_ (hinf_big.image (f := fun n => n - 3)
        (by intro i hi j hj hij; dsimp only at hij; simp only [Set.mem_setOf_eq] at hi hj; omega))
      rintro M ⟨n, ⟨hnge, u, hu, hup, huq₀, haneq⟩, rfl⟩
      have hlast : (tab (n - 3)).getLastD 0 = u * p := by
        rw [tab_getLastD_eq]
        have : n - 3 + 3 = n := by omega
        rw [this, haneq]
      refine ⟨?_, t₀, hNt₀ (n - 3) (by omega), ?_, ?_⟩
      · rw [hlast]
        have h1 : Nat.Coprime u q₀ := (Nat.coprime_primes hu hq₀).mpr huq₀
        have h2 : Nat.Coprime p q₀ := (Nat.coprime_primes hp.1 hq₀).mpr hq₀p.symm
        exact (h1.mul_left h2).pow_right e
      · rw [hlast]
        have hd : p ∣ Nat.gcd t₀ (u * p) := Nat.dvd_gcd hpt₀ (dvd_mul_left p u)
        have hpos : 0 < Nat.gcd t₀ (u * p) := Nat.gcd_pos_of_pos_right t₀ (mul_pos hu.pos hp.1.pos)
        have := Nat.le_of_dvd hpos hd
        have := hp.1.two_le
        omega
      · have hd : q₀ ∣ Nat.gcd (q₀ ^ e) t₀ := Nat.dvd_gcd (dvd_pow_self q₀ (by omega)) hq₀t₀
        have hpos : 0 < Nat.gcd (q₀ ^ e) t₀ := Nat.gcd_pos_of_pos_left t₀ (pow_pos hq₀.pos e)
        have := Nat.le_of_dvd hpos hd
        have := hq₀.two_le
        omega
    exact hpow_from_pair hq₀ hq₀p ht₀_rng hpt₀ hq₀t₀ hq₀_pows

private lemma inRange_of_shared_coprime {p q t m : ℕ} (hp : InfPrime p) (hq : q.Prime)
    (ht : InRange t) (hpt : p ∣ t) (hqt : q ∣ t) (hm1 : 1 ≤ m) (hqm : q ∣ m) (hpm : ¬ p ∣ m) :
    InRange m := by
  obtain ⟨Nt, hNt⟩ := mem_tab_dropLast_eventually ht
  apply inRange_of_infinitely_ok hm1
  have hp_pows := pow_inRange_of_infPrime hp
  have hinf_idx : Set.Infinite {n : ℕ | 1 ≤ n ∧ ∃ e : ℕ, 1 ≤ e ∧ a n = p ^ e} := by
    have hsub : Set.range (fun e : ℕ => p ^ (e + 1)) ⊆
        a '' {n : ℕ | 1 ≤ n ∧ ∃ e : ℕ, 1 ≤ e ∧ a n = p ^ e} := by
      rintro _ ⟨e, rfl⟩
      obtain ⟨n, hn1, hn_eq⟩ := hp_pows (e + 1) (by omega)
      exact ⟨n, ⟨hn1, e + 1, by omega, hn_eq⟩, hn_eq⟩
    have hinf_r : (Set.range (fun e : ℕ => p ^ (e + 1))).Infinite :=
      Set.infinite_range_of_injective fun i j hij => by
        have := Nat.pow_right_injective hp.1.two_le hij
        omega
    by_contra hfin
    exact hinf_r ((Set.not_infinite.mp hfin).image a |>.subset hsub)
  have hinf_big : Set.Infinite {n : ℕ | Nt + 3 ≤ n ∧ ∃ e : ℕ, 1 ≤ e ∧ a n = p ^ e} := by
    refine (hinf_idx.diff (Set.finite_lt_nat (Nt + 3))).mono ?_
    rintro n ⟨⟨_, hpe⟩, hge⟩
    simp only [Set.mem_setOf_eq] at hge ⊢
    exact ⟨by omega, hpe⟩
  refine Set.Infinite.mono ?_ (hinf_big.image (f := fun n => n - 3)
    (by intro i hi j hj hij; dsimp only at hij; simp only [Set.mem_setOf_eq] at hi hj; omega))
  rintro M ⟨n, ⟨hnge, e, he1, haneq⟩, rfl⟩
  have hlast : (tab (n - 3)).getLastD 0 = p ^ e := by
    rw [tab_getLastD_eq]
    have : n - 3 + 3 = n := by omega
    rw [this, haneq]
  refine ⟨?_, t, hNt (n - 3) (by omega), ?_, ?_⟩
  · rw [hlast]
    exact (hp.1.coprime_iff_not_dvd.mpr hpm).pow_left e
  · rw [hlast]
    have hd : p ∣ Nat.gcd t (p ^ e) := Nat.dvd_gcd hpt (dvd_pow_self p (by omega))
    have hpos : 0 < Nat.gcd t (p ^ e) := Nat.gcd_pos_of_pos_right t (pow_pos hp.1.pos e)
    have := Nat.le_of_dvd hpos hd
    have := hp.1.two_le
    omega
  · have hd : q ∣ Nat.gcd m t := Nat.dvd_gcd hqm hqt
    have hpos : 0 < Nat.gcd m t := Nat.gcd_pos_of_pos_left t (by omega)
    have := Nat.le_of_dvd hpos hd
    have := hq.two_le
    omega

private lemma all_primes_infPrime {r : ℕ} (hr : r.Prime) : InfPrime r := by
  obtain ⟨p, hp⟩ := exists_infPrime
  obtain ⟨t₀, q₀, ht₀, hq₀, hq₀p, hpt₀, hq₀t₀⟩ := exists_shared_prime hp
  have hq₀_inf : InfPrime q₀ := infPrime_of_shared_term hp hq₀ ht₀ hpt₀ hq₀t₀
  by_cases hrp : r = p
  · rwa [hrp]
  by_cases hrq : r = q₀
  · rwa [hrq]
  have hnot_pr : ¬ p ∣ q₀ * r := by
    intro h
    rcases hp.1.dvd_mul.mp h with h1 | h2
    · exact hq₀p ((Nat.prime_dvd_prime_iff_eq hp.1 hq₀).mp h1).symm
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hp.1 hr).mp h2).symm
  have hq₀r : InRange (q₀ * r) :=
    inRange_of_shared_coprime hp hq₀ ht₀ hpt₀ hq₀t₀ (mul_pos hq₀.pos hr.pos)
      (dvd_mul_right q₀ r) hnot_pr
  exact infPrime_of_shared_term hq₀_inf hr hq₀r (dvd_mul_right q₀ r) (dvd_mul_left r q₀)

private lemma mul_primes_inRange {q r : ℕ} (hq : q.Prime) (hr : r.Prime) :
    InRange (q * r) := by
  obtain ⟨p, hp⟩ := exists_infPrime
  obtain ⟨t₀, q₀, ht₀, hq₀, hq₀p, hpt₀, hq₀t₀⟩ := exists_shared_prime hp
  have hq₀_inf : InfPrime q₀ := infPrime_of_shared_term hp hq₀ ht₀ hpt₀ hq₀t₀
  have hq_inf : InfPrime q := all_primes_infPrime hq
  obtain ⟨s, hsgt, hs⟩ := Nat.exists_infinite_primes (max (max q r) (max p q₀) + 1)
  have hsq : s ≠ q := by omega
  have hsr : s ≠ r := by omega
  have hsp : s ≠ p := by omega
  have hsq₀ : s ≠ q₀ := by omega
  have hs_inf : InfPrime s := all_primes_infPrime hs
  -- First show `q * s ∈ InRange`:
  have hqs_rng : InRange (q * s) := by
    by_cases hqq₀ : q = q₀
    · subst hqq₀
      have hnp : ¬ p ∣ q * s := by
        intro h
        rcases hp.1.dvd_mul.mp h with h1 | h2
        · exact hq₀p ((Nat.prime_dvd_prime_iff_eq hp.1 hq).mp h1).symm
        · exact hsp ((Nat.prime_dvd_prime_iff_eq hp.1 hs).mp h2).symm
      exact inRange_of_shared_coprime hp hq ht₀ hpt₀ hq₀t₀ (mul_pos hq.pos hs.pos)
        (dvd_mul_right q s) hnp
    · by_cases hqp : q = p
      · subst hqp
        have hnq₀ : ¬ q₀ ∣ q * s := by
          intro h
          rcases hq₀.dvd_mul.mp h with h1 | h2
          · exact hq₀p ((Nat.prime_dvd_prime_iff_eq hq₀ hq).mp h1)
          · exact hsq₀ ((Nat.prime_dvd_prime_iff_eq hq₀ hs).mp h2).symm
        exact inRange_of_shared_coprime hq₀_inf hq ht₀ hq₀t₀ hpt₀ (mul_pos hq.pos hs.pos)
          (dvd_mul_right q s) hnq₀
      · have hnp : ¬ p ∣ q₀ * q := by
          intro h
          rcases hp.1.dvd_mul.mp h with h1 | h2
          · exact hq₀p ((Nat.prime_dvd_prime_iff_eq hp.1 hq₀).mp h1).symm
          · exact hqp ((Nat.prime_dvd_prime_iff_eq hp.1 hq).mp h2).symm
        have hq₀q : InRange (q₀ * q) :=
          inRange_of_shared_coprime hp hq₀ ht₀ hpt₀ hq₀t₀ (mul_pos hq₀.pos hq.pos)
            (dvd_mul_right q₀ q) hnp
        have hnq₀ : ¬ q₀ ∣ q * s := by
          intro h
          rcases hq₀.dvd_mul.mp h with h1 | h2
          · exact hqq₀ ((Nat.prime_dvd_prime_iff_eq hq₀ hq).mp h1).symm
          · exact hsq₀ ((Nat.prime_dvd_prime_iff_eq hq₀ hs).mp h2).symm
        exact inRange_of_shared_coprime hq₀_inf hq hq₀q (dvd_mul_right q₀ q) (dvd_mul_left q q₀)
          (mul_pos hq.pos hs.pos) (dvd_mul_right q s) hnq₀
  have hns : ¬ s ∣ q * r := by
    intro h
    rcases hs.dvd_mul.mp h with h1 | h2
    · exact hsq ((Nat.prime_dvd_prime_iff_eq hs hq).mp h1)
    · exact hsr ((Nat.prime_dvd_prime_iff_eq hs hr).mp h2)
  exact inRange_of_shared_coprime hs_inf hq hqs_rng (dvd_mul_left s q) (dvd_mul_right q s)
    (mul_pos hq.pos hr.pos) (dvd_mul_right q r) hns

end OMA.P_oeis_a374645_R1_H2

theorem OMA.solution : OMA.R_oeis_a374645_R1.H2 := by
  intro m hm1
  by_cases hm_eq : m = 1
  · subst hm_eq
    exact ⟨1, le_refl 1, rfl⟩
  · have hm2 : 2 ≤ m := by omega
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    obtain ⟨r, hrgt, hr⟩ := Nat.exists_infinite_primes (m + 1)
    have hqr : q ≠ r := by
      have := Nat.le_of_dvd (by omega) hqm
      omega
    have hrm : ¬ r ∣ m := by
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hr_inf := OMA.P_oeis_a374645_R1_H2.all_primes_infPrime hr
    have hqr_rng := OMA.P_oeis_a374645_R1_H2.mul_primes_inRange hq hr
    exact OMA.P_oeis_a374645_R1_H2.inRange_of_shared_coprime hr_inf hq hqr_rng
      (dvd_mul_left r q) (dvd_mul_right q r) hm1 hqm hrm
