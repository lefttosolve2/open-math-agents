import OMAStatements.S_oeis_a384225

-- Problem: A384225 (Conjecture 2: T(n,k) = A384222(n,k) / A001511(n))
-- Upstream: formal-conjectures statements/oeis-a384225.lean:0 (declaration OMA.S_oeis_a384225.main)
-- Credit: @SSmurf

open OMA.S_oeis_a384225

private lemma sameBlock {L : List ℕ} (hs : L.Pairwise (· < ·)) {x : ℕ}
    (hx : x ∈ L) (hy : 2 * x ∈ L) {B : List ℕ}
    (hb : B ∈ L.splitBy (fun a b => decide (b ≤ 2 * a))) : x ∈ B ↔ 2 * x ∈ B := by
  have hc := List.isChain_getLast_head_splitBy (fun a b => decide (b ≤ 2 * a)) L
  have hf := List.flatten_splitBy (fun a b => decide (b ≤ 2 * a)) L
  generalize L.splitBy _ = P at *
  rw [← hf] at hs hx hy
  obtain ⟨hin, hbt⟩ := List.pairwise_flatten.mp hs
  rw [List.pairwise_iff_getElem] at hbt
  rw [List.isChain_iff_getElem] at hc
  -- Across a cut, every element of the later block exceeds twice each earlier element.
  have gap (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h : i < j)
      (a : ℕ) (ha : a ∈ P[i]) (b : ℕ) (hb : b ∈ P[j]) : 2 * a < b := by
    have hn : i + 1 < P.length := by omega
    obtain ⟨u, v, hgap⟩ := hc i hn
    have hgap' : 2 * P[i].getLast u < P[i + 1].head v := by simpa using hgap
    have hl := ((hin _ (List.getElem_mem hi)).imp LT.lt.le).rel_getLast ha
    obtain rfl | hl' := eq_or_lt_of_le (show i + 1 ≤ j by omega)
    · have := ((hin _ (List.getElem_mem hn)).imp LT.lt.le).rel_head hb
      omega
    · have := hbt _ _ hn hj hl' _ (List.head_mem v) _ hb
      omega
  obtain ⟨X, hX, hx⟩ := List.mem_flatten.mp hx
  obtain ⟨Y, hY, hy⟩ := List.mem_flatten.mp hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hX
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hY
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := gap _ _ hi hj h _ hx _ hy
      omega
    · exact h
    · have := hbt _ _ hj hi h _ hy _ hx
      omega
  subst j
  by_cases h : i = k
  · subst k
    simp [hx, hy]
  · rcases lt_or_gt_of_ne h with h | h
    · have := hbt i k hi hk h
      grind
    · have := hbt k i hk hi h
      grind

theorem OMA.solution : type_of% @OMA.S_oeis_a384225.main := by
  intro n hn k hk
  have hn0 : n ≠ 0 := by omega
  simp only [T, A384222, A001511, List.getElem?_eq_getElem hk, Option.getD_some]
  have hb := List.getElem_mem hk
  generalize (blocks n)[k] = B at hb ⊢
  unfold blocks at hb
  let L := n.divisors.sort (· ≤ ·)
  have hs : L.Pairwise (· < ·) := n.divisors.sortedLT_sort.pairwise
  have hm (d : ℕ) : d ∈ L ↔ d ∣ n := by simp [L, hn0]
  have hf := List.flatten_splitBy (fun a b => decide (b ≤ 2 * a)) L
  have hp := hs
  rw [← hf, List.pairwise_flatten] at hp
  have hnd : B.Nodup := (hp.1 B hb).imp LT.lt.ne
  have dvd {d : ℕ} (h : d ∈ B) : d ∣ n := by
    rw [← hm, ← hf]
    exact List.mem_flatten.mpr ⟨B, hb, h⟩
  -- Removing a factor of two preserves block membership at every step.
  have tower (o i : ℕ) (h : 2 ^ i * o ∣ n) : 2 ^ i * o ∈ B ↔ o ∈ B := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc] at h ⊢
      have h' := (dvd_mul_left (2 ^ i * o) 2).trans h
      exact (sameBlock hs ((hm _).2 h') ((hm _).2 h) hb).symm.trans (ih h')
  let e := n.factorization 2
  let odds := B.toFinset.filter Odd
  have hi (i : ℕ) : 2 ^ i ∣ n ↔ i ≤ e :=
    Nat.prime_two.pow_dvd_iff_le_factorization hn0
  have hlen := List.toFinset_card_of_nodup hnd
  have hcnt : B.countP (fun d => decide (Odd d)) = odds.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
      List.toFinset_filter]
    simp [odds]
  -- The odd part and its exponent index the divisors in this block.
  let f (p : ℕ × ℕ) := 2 ^ p.2 * p.1
  have himg : B.toFinset = (odds ×ˢ Finset.range (e + 1)).image f := by
    ext d
    simp only [odds, f, List.mem_toFinset, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
      Finset.mem_range, Prod.exists]
    constructor
    · intro hd
      have h := dvd hd
      obtain ⟨i, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_of_dvd_of_pos h hn).ne'
      have bound := (hi _).1 ((dvd_mul_right ..).trans h)
      exact ⟨o, i, ⟨⟨(tower _ _ h).1 hd, ho⟩, Nat.lt_succ_of_le bound⟩, rfl⟩
    · rintro ⟨o, i, ⟨⟨ho, hodd⟩, h⟩, rfl⟩
      have hc := (Nat.coprime_two_right.mpr hodd).symm.pow_left i
      exact (tower _ _ (hc.mul_dvd_of_dvd_of_dvd ((hi i).2 (by omega)) (dvd ho))).2 ho
  have inj : Set.InjOn f ↑(odds ×ˢ Finset.range (e + 1)) := by
    rintro ⟨o,i⟩ ha ⟨p,j⟩ hb h
    simp [odds] at ha hb
    change 2 ^ i * o = 2 ^ j * p at h
    have core (a t : ℕ) (h : Odd a) :=
      Nat.ordCompl_pow_mul_of_not_dvd t Nat.prime_two (show ¬2 ∣ a by
        simpa [← even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr h))
    have he : o = p := calc
      o = _ := (core o i ha.1.2).symm
      _ = _ := congrArg (fun d => d / 2 ^ d.factorization 2) h
      _ = p := core p j hb.1.2
    subst p
    have : i = j := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (Nat.eq_of_mul_eq_mul_right ha.1.2.pos h)
    exact Prod.ext rfl this
  rw [hcnt, ← hlen, himg, Finset.card_image_of_injOn inj, Finset.card_product, Finset.card_range]
  exact (Nat.mul_div_cancel _ (Nat.succ_pos _)).symm
