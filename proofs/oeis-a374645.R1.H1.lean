import OMAReductions.R_oeis_a374645_R1

open OMA.S_oeis_a374645 hiding main

private lemma sum_bound {m : ℕ} {l : List ℕ} (hm : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    rw [List.mem_cons] at hm
    simp only [List.sum_cons]
    rcases hm with rfl | hm
    · omega
    · have h := ih hm
      omega

private lemma power_bound {q : ℕ} (hq : 2 ≤ q) (e : ℕ) : e < q ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (q ^ e) hq
    omega

private lemma last_append (l : List ℕ) (x : ℕ) : (l ++ [x]).getLastD 0 = x := by
  simp

private lemma drop_append (l : List ℕ) (x : ℕ) : (l ++ [x]).dropLast = l := by
  simp

private lemma witness (B : List ℕ) (x t q : ℕ) (ht : t ∈ B) (hg : 1 < t.gcd x)
    (hq : q.Prime) (hqt : q ∣ t) (hqx : ¬ q ∣ x) :
    {m : ℕ | 1 ≤ m ∧ m ∉ B ++ [x] ∧ Ok (B ++ [x]) m}.Nonempty := by
  let e := (B ++ [x]).sum + 1
  have he : e ≠ 0 := by simp [e]
  have hdiv : q ∣ q ^ e := dvd_pow_self q he
  refine ⟨q ^ e, ?_, ?_, ?_⟩
  · exact Nat.succ_le_of_lt (pow_pos hq.pos _)
  · intro hm
    have hb := sum_bound hm
    have hp := power_bound hq.two_le e
    have hs : (B ++ [x]).sum < e := by simp [e]
    exact (not_lt_of_ge hb) (hs.trans hp)
  · unfold Ok
    rw [last_append, drop_append]
    refine ⟨?_, t, ht, hg, ?_⟩
    · exact (hq.coprime_iff_not_dvd.mpr hqx).symm.pow_right e
    · have hle : q ≤ (q ^ e).gcd t := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hq.pos _)) (Nat.dvd_gcd hdiv hqt)
      exact (show 1 < q from hq.two_le).trans_le hle

private lemma inv (n : ℕ) : (tab n).Nodup ∧ ∃ B x t q,
    tab n = B ++ [x] ∧ t ∈ B ∧ 1 < t.gcd x ∧ q.Prime ∧ q ∣ t ∧ ¬ q ∣ x := by
  induction n with
  | zero => exact ⟨by decide, [1,6], 2, 6, 3, rfl, by decide, by decide,
      by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨hnd, B, x, t, q, htAB, ht, hg, hq, hqt, hqx⟩ := ih
    let m := sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m}
    have hn : {m : ℕ | 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m}.Nonempty := by
      rw [htAB]
      exact witness B x t q ht hg hq hqt hqx
    have hm : 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m := Nat.sInf_mem hn
    have ha : tab (n+1) = tab n ++ [m] := by rfl
    have hup : (tab n ++ [m]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a h₁ b h₂ hab
      simp only [List.mem_singleton] at h₂
      subst b
      subst a
      exact hm.2.1 h₁
    have hmOK := hm.2.2
    rw [htAB, Ok, last_append, drop_append] at hmOK
    obtain ⟨hc, u, hu, hgx, hgm⟩ := hmOK
    let p := (u.gcd x).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : u.gcd x ≠ 1)
    have hpd : p ∣ u.gcd x := Nat.minFac_dvd _
    have hpu := dvd_trans hpd (Nat.gcd_dvd_left u x)
    have hpx := dvd_trans hpd (Nat.gcd_dvd_right u x)
    have hpm : ¬ p ∣ m := by
      intro hd
      have hd' := Nat.dvd_gcd hpx hd
      rw [hc.gcd_eq_one] at hd'
      exact hp.not_dvd_one hd'
    have hgm' : 1 < u.gcd m := by simpa only [Nat.gcd_comm u m] using hgm
    refine ⟨ha ▸ hup, tab n, m, u, p, ha, ?_, hgm', hp, hpu, hpm⟩
    rw [htAB]
    exact List.mem_append_left _ hu

private lemma tab_len (n : ℕ) : (tab n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tab, List.length_append, ih]
    change n + 3 + 1 = n + 1 + 3
    omega

private lemma tab_prefix {m n : ℕ} (hm : m ≤ n) : tab m <+: tab n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, tab]
    exact ih.trans (List.prefix_append _ _)

private lemma a_index {i n : ℕ} (hin : i - 1 ≤ n) :
    a i = (tab n).getD (i-1) 0 := by
  obtain ⟨tail, ht⟩ := tab_prefix hin
  have hib : i - 1 < (tab (i-1)).length := by rw [tab_len]; omega
  unfold a
  simp only [List.getD_eq_getElem?_getD]
  rw [← ht, List.getElem?_append_left hib]

theorem OMA.solution : OMA.R_oeis_a374645_R1.H1 := by
  intro i j hi hj he
  let n := max (i-1) (j-1)
  have h₁ : i - 1 ≤ n := le_max_left _ _
  have h₂ : j - 1 ≤ n := le_max_right _ _
  rw [a_index h₁, a_index h₂] at he
  have hi' : i - 1 < (tab n).length := by rw [tab_len]; omega
  have hj' : j - 1 < (tab n).length := by rw [tab_len]; omega
  have hh : (tab n)[i-1]'hi' = (tab n)[j-1]'hj' := by
    simpa [List.getD_eq_getElem?_getD, getElem?_def, hi', hj'] using he
  have hnd := (inv n).1
  have hij : i - 1 = j - 1 := by
    first
    | exact (List.getElem_inj hnd).mp hh
    | exact hnd.eq_of_getElem_eq hi' hj' hh
    | exact (List.nodup_iff_injective_getElem.mp hnd) hh
    | exact?
  omega
