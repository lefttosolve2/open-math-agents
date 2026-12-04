import OMAStatements.S_oeis_a285902

namespace OMA.S_oeis_a285902
open Finset

lemma twice_sum (s k : ℕ) :
    2 * (∑ i ∈ range k, (s + i)) + k = k * (2*s+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    nlinarith

lemma start_factor {m k s : ℕ} (hs : s ∈ partitionStarts m k) :
    1 ≤ s ∧ s ≤ m ∧ 2*m + k = k * (2*s+k) := by
  simp only [partitionStarts, mem_filter, mem_Icc] at hs
  exact ⟨hs.1.1, hs.1.2, by simpa [hs.2] using twice_sum s k⟩

lemma start_card {m k : ℕ} (hk : 1 ≤ k) :
    (partitionStarts m k).card = if (partitionStarts m k).Nonempty then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    suffices he : partitionStarts m k = {s} by rw [he, card_singleton]
    ext t
    simp only [mem_singleton]
    refine ⟨fun ht => ?_, fun e => e.symm ▸ hs⟩
    have e : k * (2*t+k) = k * (2*s+k) :=
      (start_factor ht).2.2.symm.trans (start_factor hs).2.2
    have ef := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) e
    omega
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]

lemma half_iff (m k : ℕ) : k ≤ halfLength m ↔ k*(k+1) ≤ 2*m := by
  have hs := Nat.sqrt_le (8*m+1)
  have ht := Nat.lt_succ_sqrt (8*m+1)
  have hpos : 1 ≤ Nat.sqrt (8*m+1) := by
    by_contra! h
    have : Nat.sqrt (8*m+1) = 0 := by omega
    simp [this] at ht
  have he : k ≤ halfLength m ↔ 2*k+1 ≤ Nat.sqrt (8*m+1) := by
    unfold halfLength
    omega
  rw [he]
  constructor
  · intro h
    have hz := Nat.mul_le_mul h h
    nlinarith
  · intro h
    by_contra! hc
    have hh : Nat.sqrt (8*m+1) + 1 ≤ 2*k+1 := by omega
    have hz := Nat.mul_le_mul hh hh
    nlinarith

lemma start_bound {m k s : ℕ} (hs : s ∈ partitionStarts m k) : k ≤ halfLength m := by
  rcases start_factor hs with ⟨h, _, e⟩
  apply (half_iff m k).2
  have hm := Nat.mul_le_mul_left k (show k+2 ≤ 2*s+k by omega)
  nlinarith

lemma half_le (m : ℕ) : halfLength m ≤ m := by
  have h := (half_iff m (halfLength m)).1 le_rfl
  by_contra! hc
  have hp : 1 ≤ halfLength m := by omega
  have hm := Nat.mul_le_mul_left (halfLength m) (show 2 ≤ halfLength m+1 by omega)
  omega

lemma odd_start {m q A : ℕ} (hq : Odd q) (hA : Even A)
    (hlt : q < A) (he : q*A = 2*m) : (partitionStarts m q).Nonempty := by
  have hqp : 1 ≤ q := by rcases hq with ⟨r, hr⟩; omega
  obtain ⟨s, hspos, hseq⟩ : ∃ s : ℕ, 1 ≤ s ∧ 2*s+q = A+1 := by
    use (A+1-q)/2
    rcases hq with ⟨r, hr⟩
    rcases hA with ⟨a, ha⟩
    omega
  have hsm : s ≤ m := by
    have h₁ := Nat.mul_le_mul_right A hqp
    omega
  refine ⟨s, ?_⟩
  simp only [partitionStarts, mem_filter, mem_Icc]
  refine ⟨⟨hspos,hsm⟩, ?_⟩
  have hsum := twice_sum s q
  rw [hseq, Nat.mul_add, he, Nat.mul_one] at hsum
  omega

lemma odd_partner {m k : ℕ} (hk : 1 ≤ k) (ev : Even k)
    (hs : (partitionStarts m k).Nonempty) :
    ∃ q : ℕ, Odd q ∧ 1 ≤ q ∧ q ≤ k ∧
      (partitionStarts m q).Nonempty ∧ k = 2 ^ (2*m).factorization 2 * q := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨hsp, _, he⟩ := start_factor hs
  let d := 2*s+k-1
  have hd : Odd d := by
    obtain ⟨v,hv⟩ := ev
    refine ⟨s+v-1, ?_⟩
    dsimp [d]
    omega
  have hdpos : d ≠ 0 := by dsimp [d]; omega
  have hdk : k < d := by dsimp [d]; omega
  have he' : 2*m = k*d := by
    have hh : d+1 = 2*s+k := by dsimp [d]; omega
    rw [← hh, Nat.mul_add, Nat.mul_one] at he
    omega
  obtain ⟨a,q,hq,hkq⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hkq
    exact (Nat.not_even_iff_odd.mpr (hkq.symm ▸ hq)) ev
  have hqp : 1 ≤ q := by rcases hq with ⟨r,hr⟩; omega
  have hqk : q ≤ k := by
    rw [hkq]
    have := Nat.mul_le_mul_right q (Nat.two_pow_pos a : 1 ≤ 2^a)
    simpa using this
  have hf : (2*m).factorization 2 = a := by
    rw [he', hkq, Nat.factorization_mul (by positivity) hdpos,
      Nat.factorization_mul (by positivity) (by omega : q ≠ 0)]
    have hz (x : ℕ) (hx : Odd x) : x.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun h => (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr h)
    simp [hz q hq, hz d hd, Nat.factorization_pow, Nat.prime_two]
  refine ⟨q, hq, hqp, hqk, ?_, by simpa [hf] using hkq⟩
  apply odd_start (A := 2^a*d) hq
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    refine ⟨2^b*d, ?_⟩
    rw [pow_succ]
    ring
  · have hh := Nat.mul_le_mul_right d (Nat.two_pow_pos a : 1 ≤ 2^a)
    omega
  · rw [he',hkq]
    ring

lemma start_sign {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ) ^ (k-1) = if Even k then -1 else 1 := by
  split_ifs with he
  · apply Odd.neg_one_pow
    rcases he with ⟨a,ha⟩
    exact ⟨a-1, by omega⟩
  · apply Even.neg_one_pow
    rcases Nat.not_even_iff_odd.mp he with ⟨a,ha⟩
    exact ⟨a, by omega⟩

def signedPrefix (m j : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 j, (-1 : ℤ) ^ (k-1) * ((partitionStarts m k).card : ℤ)

lemma prefix_nonneg (m j : ℕ) : 0 ≤ signedPrefix m j := by
  classical
  let E := (Icc 1 j).filter fun k => Even k ∧ (partitionStarts m k).Nonempty
  let O := (Icc 1 j).filter fun k => ¬ Even k ∧ (partitionStarts m k).Nonempty
  let D := 2 ^ (2*m).factorization 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hp (k : ℕ) (hk : k ∈ E) : k / D ∈ O ∧ k = D * (k / D) := by
    rcases mem_filter.mp hk with ⟨hkj,hek,hn⟩
    obtain ⟨hq1,hq2⟩ := mem_Icc.mp hkj
    obtain ⟨q,hqo,hqp,hqk,hqs,he⟩ := odd_partner hq1 hek hn
    change k = D * q at he
    have hdiv : k / D = q := by rw [he, Nat.mul_comm, Nat.mul_div_cancel _ hD]
    rw [hdiv]
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp,hqk.trans hq2⟩,Nat.not_even_iff_odd.mpr hqo,hqs⟩,he⟩
  have hcard : E.card ≤ O.card := by
    apply card_le_card_of_injOn (fun k : ℕ => k / D)
    · intro k hk
      exact (hp k hk).1
    · intro a ha b hb hab
      exact (hp a ha).2.trans ((congrArg (fun x => D * x) hab).trans (hp b hb).2.symm)
  have he : signedPrefix m j = (O.card : ℤ) - (E.card : ℤ) := by
    unfold signedPrefix
    calc
      _ = ∑ k ∈ Icc 1 j,
          ((if ¬ Even k ∧ (partitionStarts m k).Nonempty then (1:ℤ) else 0) -
          (if Even k ∧ (partitionStarts m k).Nonempty then (1:ℤ) else 0)) := by
        apply sum_congr rfl
        intro k hk
        have h := (mem_Icc.mp hk).1
        rw [start_sign h, start_card h]
        by_cases a : Even k <;> by_cases b : (partitionStarts m k).Nonempty <;> simp [a,b]
      _ = _ := by
        rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
        simp [E,O]
  omega

lemma width_left {m j : ℕ} (hj : j ≤ halfLength m) : (width m j : ℤ) = signedPrefix m j := by
  by_cases hz : j = 0
  · subst j
    simp [width,signedPrefix]
  · have hin : 1 ≤ j ∧ j ≤ 2*halfLength m := by omega
    have hmin : min j (2*halfLength m+1-j) = j := min_eq_left (by omega)
    simp only [width, if_pos hin, hmin]
    exact Int.toNat_of_nonneg (prefix_nonneg m j)

lemma width_drop {m k : ℕ} (hk : 1 ≤ k) (hkL : k ≤ halfLength m) :
    width m (k-1) - width m k = if Even k then (partitionStarts m k).card else 0 := by
  classical
  have he : Icc 1 k = insert k (Icc 1 (k-1)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hn : k ∉ Icc 1 (k-1) := by simp only [mem_Icc]; omega
  have hs : signedPrefix m k =
      (-1 : ℤ) ^ (k-1) * ((partitionStarts m k).card : ℤ) + signedPrefix m (k-1) := by
    unfold signedPrefix
    rw [he, sum_insert hn]
  rw [← width_left hkL, ← width_left (show k-1 ≤ halfLength m by omega), start_sign hk] at hs
  by_cases ev : Even k <;> simp [ev] at hs ⊢ <;> omega

lemma width_zero_col (m : ℕ) : width m 0 = 0 := by simp [width]

lemma width_symm_col {m j : ℕ} (hj : j ≤ 2*halfLength m+1) :
    width m (2*halfLength m+1-j) = width m j := by
  by_cases hin : 1 ≤ j ∧ j ≤ 2*halfLength m
  · have hr : 1 ≤ 2*halfLength m+1-j ∧ 2*halfLength m+1-j ≤ 2*halfLength m := by omega
    have he : 2*halfLength m+1-(2*halfLength m+1-j) = j := by omega
    simp only [width, if_pos hin, if_pos hr, he, min_comm (2*halfLength m+1-j) j]
  · have hr : ¬(1 ≤ 2*halfLength m+1-j ∧ 2*halfLength m+1-j ≤ 2*halfLength m) := by omega
    simp only [width, if_neg hin, if_neg hr]

lemma mem_parts {m h l r : ℕ} : (l,r) ∈ subparts m h ↔
    1 ≤ l ∧ r ≤ 2*halfLength m ∧ l ≤ r ∧
      (∀ j ∈ Icc l r, h ≤ width m j) ∧ width m (l-1) < h ∧ width m (r+1) < h := by
  simp only [subparts, mem_filter, product_eq_sprod, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hl,_⟩,⟨_,hr⟩⟩,hlr,hj,ha,hb⟩
    exact ⟨hl,hr,hlr,hj,ha,hb⟩
  · rintro ⟨hl,hr,hlr,hj,ha,hb⟩
    exact ⟨⟨⟨hl,hlr.trans hr⟩,⟨hl.trans hlr, hr⟩⟩,hlr,hj,ha,hb⟩

lemma reflect_mem_parts {m h l r : ℕ} (hp : (l,r) ∈ subparts m h) :
    reflectSubpart m (l,r) ∈ subparts m h := by
  rcases mem_parts.mp hp with ⟨hl,hr,hlr,hj,ha,hb⟩
  let t := 2*halfLength m+1
  change (t-r,t-l) ∈ subparts m h
  apply mem_parts.mpr
  have ht : t = 2*halfLength m+1 := rfl
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro j hjmem
    rw [mem_Icc] at hjmem
    have hh := hj (t-j) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [width_symm_col (by omega : j ≤ 2*halfLength m+1)] at hh
    exact hh
  · have he : t-r-1 = 2*halfLength m+1-(r+1) := by omega
    rwa [he, width_symm_col (by omega : r+1 ≤ 2*halfLength m+1)]
  · have he : t-l+1 = 2*halfLength m+1-(l-1) := by omega
    rwa [he, width_symm_col (by omega : l-1 ≤ 2*halfLength m+1)]

lemma extend_part {m h r : ℕ} (hr : 1 ≤ r) (hwa : h ≤ width m r)
    (hh : 1 ≤ h) : ∃ l : ℕ, 1 ≤ l ∧ l ≤ r ∧
      (∀ j ∈ Icc l r, h ≤ width m j) ∧ width m (l-1) < h := by
  classical
  let P := fun l : ℕ => 1 ≤ l ∧ l ≤ r ∧ ∀ j ∈ Icc l r, h ≤ width m j
  have hex : ∃ l, P l := by
    refine ⟨r, hr, le_rfl, fun j hj => ?_⟩
    have he : j = r := le_antisymm (mem_Icc.mp hj).2 (mem_Icc.mp hj).1
    simpa [he] using hwa
  let l := Nat.find hex
  have hp : P l := Nat.find_spec hex
  rcases hp with ⟨hl,hlr,hj⟩
  refine ⟨l,hl,hlr,hj,?_⟩
  by_contra! hb
  have hl' : 1 ≤ l-1 := by
    by_contra! hn
    have hz : l-1 = 0 := by omega
    rw [hz, width_zero_col] at hb
    omega
  have hprev : P (l-1) := by
    refine ⟨hl', by omega, fun j hjm => ?_⟩
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hjm
    by_cases he : j = l-1
    · simpa [he] using hb
    · exact hj j (mem_Icc.mpr ⟨by omega,hj2⟩)
  have hmin := Nat.find_min' hex hprev
  change l ≤ l-1 at hmin
  omega

lemma layer_card (m h : ℕ) (hh : 1 ≤ h) :
    ((subparts m h).filter fun p =>
      p.1 < (reflectSubpart m p).1 ∧ reflectSubpart m p ∈ subparts m h).card =
    ((Icc 1 (halfLength m)).filter fun k => h ≤ width m (k-1) ∧ width m k < h).card := by
  classical
  refine card_bij (fun p _ => p.2+1) ?_ ?_ ?_
  · rintro ⟨l,r⟩ hp
    rcases mem_filter.mp hp with ⟨hp,hlt,hrefl⟩
    rcases mem_parts.mp hp with ⟨hl,hr,hlr,hj,ha,hb⟩
    change l < 2*halfLength m+1-r at hlt
    change (2*halfLength m+1-r,2*halfLength m+1-l) ∈ subparts m h at hrefl
    have hrl : r < halfLength m := by
      by_contra! hn
      have hrc := (mem_parts.mp hrefl).2.2.2.1 (r+1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      omega
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩, ?_, hb⟩
    simpa using hj r (mem_Icc.mpr ⟨hlr,le_rfl⟩)
  · rintro ⟨l,r⟩ hp ⟨l',r'⟩ hp' he
    change r+1 = r'+1 at he
    have er : r' = r := by omega
    subst r'
    rcases mem_parts.mp (mem_filter.mp hp).1 with ⟨hl,_,hlr,hj,ha,_⟩
    rcases mem_parts.mp (mem_filter.mp hp').1 with ⟨hl',_,hlr',hj',ha',_⟩
    have el : l = l' := by
      rcases lt_trichotomy l l' with hab | e | hab
      · have := hj (l'-1) (mem_Icc.mpr ⟨by omega,by omega⟩)
        omega
      · exact e
      · have := hj' (l-1) (mem_Icc.mpr ⟨by omega,by omega⟩)
        omega
    subst l'
    rfl
  · intro k hkm
    rcases mem_filter.mp hkm with ⟨hkr,hka,hkb⟩
    obtain ⟨hk,hkL⟩ := mem_Icc.mp hkr
    have hk1 : 1 ≤ k-1 := by
      by_contra! hn
      have hz : k-1 = 0 := by omega
      rw [hz, width_zero_col] at hka
      omega
    obtain ⟨l,hl,hlr,hj,ha⟩ := extend_part hk1 hka hh
    have he : k-1+1 = k := by omega
    have hp : (l,k-1) ∈ subparts m h :=
      mem_parts.mpr ⟨hl,by omega,hlr,hj,ha,by simpa [he] using hkb⟩
    refine ⟨(l,k-1), mem_filter.mpr ⟨hp,?_,reflect_mem_parts hp⟩,he⟩
    change l < 2*halfLength m+1-(k-1)
    omega

lemma mirror_as_drops (m : ℕ) : mirrorPairCount m =
    ∑ k ∈ Icc 1 (halfLength m), (width m (k-1) - width m k) := by
  classical
  let M := (Icc 1 (2*halfLength m)).sup (width m)
  unfold mirrorPairCount
  change (∑ h ∈ Icc 1 M, _) = _
  calc
    _ = ∑ h ∈ Icc 1 M, ∑ k ∈ Icc 1 (halfLength m),
          if h ≤ width m (k-1) ∧ width m k < h then 1 else 0 := by
      apply sum_congr rfl
      intro h hh
      rw [layer_card m h (mem_Icc.mp hh).1, ← sum_filter]
      simp
    _ = ∑ k ∈ Icc 1 (halfLength m), ∑ h ∈ Icc 1 M,
          if h ≤ width m (k-1) ∧ width m k < h then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hk1,hkL⟩ := mem_Icc.mp hk
      have hl : width m (k-1) ≤ M := by
        by_cases he : k-1 = 0
        · simp [he,width_zero_col]
        · exact le_sup (f := width m) (mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [← sum_filter]
      have he : ((Icc 1 M).filter fun h => h ≤ width m (k-1) ∧ width m k < h) =
          Ioc (width m k) (width m (k-1)) := by
        ext h
        simp only [mem_filter,mem_Icc,mem_Ioc]
        omega
      rw [he]
      simp

lemma individual_count (m : ℕ) :
    (∑ k ∈ (Icc 1 m).filter (fun k => Even k), (partitionStarts m k).card) = mirrorPairCount m := by
  classical
  rw [sum_filter, mirror_as_drops]
  calc
    _ = ∑ k ∈ Icc 1 (halfLength m), if Even k then (partitionStarts m k).card else 0 := by
      symm
      apply sum_subset
      · intro k hk
        obtain ⟨h1,h2⟩ := mem_Icc.mp hk
        exact mem_Icc.mpr ⟨h1,h2.trans (half_le m)⟩
      · intro k hk hnot
        have hem : partitionStarts m k = ∅ := by
          apply not_nonempty_iff_eq_empty.mp
          rintro ⟨s,hs⟩
          exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,start_bound hs⟩)
        simp [hem]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      exact (width_drop (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).symm

end OMA.S_oeis_a285902

open OMA.S_oeis_a285902 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285902.main := by
  intro n hn
  unfold a285902
  exact Finset.sum_congr rfl fun m _ => individual_count m