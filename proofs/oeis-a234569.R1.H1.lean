import OMAReductions.R_oeis_a234569_R1

namespace OMA.Proof_oeis_a234569_R1_H1

private theorem count_mul_le_sum (s : Multiset ℕ) (j : ℕ) : s.count j * j ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.sum_cons]
      by_cases h : j = a
      · subst h
        rw [Multiset.count_cons_self, Nat.add_mul, Nat.one_mul]
        omega
      · rw [Multiset.count_cons_of_ne h]
        omega

private theorem multiset_sum_eq_double_sum (n : ℕ) (s : Multiset ℕ)
    (hpos : ∀ x ∈ s, 0 < x) (hsum : s.sum ≤ n) :
    s.sum = ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
      if m ≤ s.count j then j else 0 := by
  induction s using Multiset.induction_on with
  | empty =>
      simp only [Multiset.sum_zero, Multiset.count_zero]
      symm
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hnot : ¬ (m ≤ 0) := by omega
      simp only [hnot, ite_false]
  | cons a s ih =>
      have ha_pos : 0 < a := hpos a (Multiset.mem_cons_self a s)
      have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.sum_cons] at hsum ⊢
      have hs_sum : s.sum ≤ n := by omega
      have ha_mem : a ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨ha_pos, by omega⟩
      have hc_le : s.count a ≤ s.sum := by
        have h1 := count_mul_le_sum s a
        have h2 : s.count a * 1 ≤ s.count a * a := Nat.mul_le_mul_left _ ha_pos
        omega
      have hm_mem : s.count a + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [ih hs_pos hs_sum]
      symm
      conv_lhs => rw [← Finset.add_sum_erase _ _ ha_mem]
      conv_rhs => rw [← Finset.add_sum_erase _ _ ha_mem]
      have herase :
          ∑ j ∈ (Finset.Icc 1 n).erase a,
            ∑ m ∈ Finset.Icc 1 n, (if m ≤ (a ::ₘ s).count j then j else 0) =
          ∑ j ∈ (Finset.Icc 1 n).erase a,
            ∑ m ∈ Finset.Icc 1 n, (if m ≤ s.count j then j else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ a := (Finset.mem_erase.mp hj).1
        apply Finset.sum_congr rfl
        intro m _
        rw [Multiset.count_cons_of_ne hne]
      rw [herase]
      have hinner :
          ∑ m ∈ Finset.Icc 1 n, (if m ≤ (a ::ₘ s).count a then a else 0) =
          a + ∑ m ∈ Finset.Icc 1 n, (if m ≤ s.count a then a else 0) := by
        rw [Multiset.count_cons_self]
        rw [← Finset.add_sum_erase _ _ hm_mem, ← Finset.add_sum_erase _ _ hm_mem]
        have h1 : (if s.count a + 1 ≤ s.count a + 1 then a else 0) = a := if_pos le_rfl
        have h2 : (if s.count a + 1 ≤ s.count a then a else 0) = 0 := if_neg (by omega)
        have h3 :
            ∑ m ∈ (Finset.Icc 1 n).erase (s.count a + 1),
              (if m ≤ s.count a + 1 then a else 0) =
            ∑ m ∈ (Finset.Icc 1 n).erase (s.count a + 1),
              (if m ≤ s.count a then a else 0) := by
          apply Finset.sum_congr rfl
          intro m hm
          have hne : m ≠ s.count a + 1 := (Finset.mem_erase.mp hm).1
          by_cases hle : m ≤ s.count a
          · rw [if_pos (by omega), if_pos hle]
          · rw [if_neg (by omega), if_neg hle]
        rw [h1, h2, h3, Nat.zero_add]
      rw [hinner, Nat.add_assoc]

private theorem sum_replicate_nat (m j : ℕ) : (Multiset.replicate m j).sum = m * j := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Multiset.replicate_succ, Multiset.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_add_nat (s t : Multiset ℕ) : (s + t).sum = s.sum + t.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.cons_add, Multiset.sum_cons, Multiset.sum_cons, ih, Nat.add_assoc]

private theorem card_partition_filter (n j m : ℕ) (hj : 0 < j) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => m ≤ p.parts.count j)).card =
      if j * m ≤ n then Fintype.card (Nat.Partition (n - j * m)) else 0 := by
  by_cases hjm : j * m ≤ n
  · rw [if_pos hjm, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun p =>
          have hle : Multiset.replicate m j ≤ p.1.parts := by
            rw [Multiset.le_iff_count]
            intro a
            rw [Multiset.count_replicate]
            by_cases ha : j = a
            · subst ha; rw [if_pos rfl]; exact p.2
            · rw [if_neg ha]; exact Nat.zero_le _
          have hadd : (p.1.parts - Multiset.replicate m j) + Multiset.replicate m j = p.1.parts :=
            Multiset.sub_add_cancel hle
          { parts := p.1.parts - Multiset.replicate m j
            parts_pos := fun {i} hi => by
              have hmem : i ∈ (p.1.parts - Multiset.replicate m j) + Multiset.replicate m j :=
                Multiset.mem_add.mpr (Or.inl hi)
              rw [hadd] at hmem
              exact p.1.parts_pos hmem
            parts_sum := by
              have hs := congrArg Multiset.sum hadd
              rw [sum_add_nat, sum_replicate_nat, p.1.parts_sum] at hs
              have hcomm : m * j = j * m := Nat.mul_comm m j
              omega }
        invFun := fun q =>
          ⟨{ parts := q.parts + Multiset.replicate m j
             parts_pos := fun {i} hi => by
               rcases Multiset.mem_add.mp hi with hi | hi
               · exact q.parts_pos hi
               · rw [Multiset.eq_of_mem_replicate hi]
                 exact hj
             parts_sum := by
               rw [sum_add_nat, sum_replicate_nat, q.parts_sum]
               have hcomm : m * j = j * m := Nat.mul_comm m j
               omega },
           by
             rw [Multiset.count_add, Multiset.count_replicate_self]
             omega⟩
        left_inv := fun p => by
          apply Subtype.ext
          apply Nat.Partition.ext
          have hle : Multiset.replicate m j ≤ p.1.parts := by
            rw [Multiset.le_iff_count]
            intro a
            rw [Multiset.count_replicate]
            by_cases ha : j = a
            · subst ha; rw [if_pos rfl]; exact p.2
            · rw [if_neg ha]; exact Nat.zero_le _
          exact Multiset.sub_add_cancel hle
        right_inv := fun q => by
          apply Nat.Partition.ext
          exact Multiset.add_sub_cancel_right }
  · rw [if_neg hjm]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter] at hp
    have h1 := count_mul_le_sum p.parts j
    rw [p.parts_sum] at h1
    have h2 : m * j ≤ p.parts.count j * j := Nat.mul_le_mul_right j hp.2
    have h3 : j * m = m * j := Nat.mul_comm j m
    omega

private theorem mul_partition_card (n : ℕ) :
    n * Fintype.card (Nat.Partition n) =
      ∑ k ∈ Finset.Icc 1 n, (∑ j ∈ k.divisors, j) * Fintype.card (Nat.Partition (n - k)) := by
  have hstep1 :
      n * Fintype.card (Nat.Partition n) =
        ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
          ∑ p : Nat.Partition n, if m ≤ p.parts.count j then j else 0 := by
    calc
      n * Fintype.card (Nat.Partition n)
          = ∑ _p : Nat.Partition n, n := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
      _ = ∑ p : Nat.Partition n, ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
            if m ≤ p.parts.count j then j else 0 := by
              apply Finset.sum_congr rfl
              intro p _
              have h := multiset_sum_eq_double_sum n p.parts (fun _ hx => p.parts_pos hx) p.parts_sum.le
              rwa [p.parts_sum] at h
      _ = ∑ j ∈ Finset.Icc 1 n, ∑ p : Nat.Partition n, ∑ m ∈ Finset.Icc 1 n,
            if m ≤ p.parts.count j then j else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
            ∑ p : Nat.Partition n, if m ≤ p.parts.count j then j else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              exact Finset.sum_comm
  have hstep2 :
      ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
        ∑ p : Nat.Partition n, (if m ≤ p.parts.count j then j else 0) =
      ∑ jm ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun jm => jm.1 * jm.2 ≤ n),
        jm.1 * Fintype.card (Nat.Partition (n - jm.1 * jm.2)) := by
    have hinner :
        ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
          ∑ p : Nat.Partition n, (if m ≤ p.parts.count j then j else 0) =
        ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
          if j * m ≤ n then j * Fintype.card (Nat.Partition (n - j * m)) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm,
        card_partition_filter n j m hjpos]
      split_ifs <;> simp
    rw [hinner, Finset.sum_filter, Finset.sum_product]
  have hstep3 :
      ∑ jm ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun jm => jm.1 * jm.2 ≤ n),
        jm.1 * Fintype.card (Nat.Partition (n - jm.1 * jm.2)) =
      ∑ kj ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun kj => kj.2 ∣ kj.1),
        kj.2 * Fintype.card (Nat.Partition (n - kj.1)) := by
    refine Finset.sum_nbij (fun jm : ℕ × ℕ => (jm.1 * jm.2, jm.1)) ?_ ?_ ?_ ?_
    · intro jm hjm
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hjm ⊢
      refine ⟨⟨⟨Nat.mul_pos hjm.1.1.1 hjm.1.2.1, hjm.2⟩, hjm.1.1⟩, dvd_mul_right _ _⟩
    · intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha hb
      have h1 : a.1 = b.1 := congrArg Prod.snd h
      have h2 : a.1 * a.2 = b.1 * b.2 := congrArg Prod.fst h
      rw [h1] at h2
      have h3 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left hb.1.1.1 h2
      exact Prod.ext h1 h3
    · intro kj hkj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hkj
      have hmul : kj.2 * (kj.1 / kj.2) = kj.1 := Nat.mul_div_cancel' hkj.2
      have hq_pos : 1 ≤ kj.1 / kj.2 := by
        rcases Nat.eq_zero_or_pos (kj.1 / kj.2) with hq0 | hpos
        · rw [hq0, Nat.mul_zero] at hmul
          have hk1 : 1 ≤ kj.1 := hkj.1.1.1
          omega
        · exact hpos
      have hq_le : kj.1 / kj.2 ≤ n := (Nat.div_le_self kj.1 kj.2).trans hkj.1.1.2
      refine ⟨(kj.2, kj.1 / kj.2), ?_, Prod.ext hmul rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hkj.1.2, ⟨hq_pos, hq_le⟩⟩, hmul.le.trans hkj.1.1.2⟩
    · intro _ _
      rfl
  have hstep4 :
      ∑ kj ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun kj => kj.2 ∣ kj.1),
        kj.2 * Fintype.card (Nat.Partition (n - kj.1)) =
      ∑ k ∈ Finset.Icc 1 n, (∑ j ∈ k.divisors, j) * Fintype.card (Nat.Partition (n - k)) := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkle : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_filter, Finset.sum_mul]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hjk⟩
      exact ⟨hjk, by omega⟩
    · rintro ⟨hjk, _⟩
      have hjpos : 0 < j := Nat.pos_of_dvd_of_pos hjk hkpos
      exact ⟨⟨hjpos, (Nat.le_of_dvd hkpos hjk).trans hkle⟩, hjk⟩
  rw [hstep1, hstep2, hstep3, hstep4]

private theorem partition_zero_card : Fintype.card (Nat.Partition 0) = 1 := by
  rw [← Fintype.card_fin 1]
  refine Fintype.card_congr
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, fun {i} hi => by simp at hi, rfl⟩
      left_inv := fun p => by
        apply Nat.Partition.ext
        have hp_pos : ∀ x ∈ p.parts, 0 < x := fun _ hx => p.parts_pos hx
        have hp_sum : p.parts.sum = 0 := p.parts_sum
        change (0 : Multiset ℕ) = p.parts
        generalize p.parts = ms at hp_pos hp_sum ⊢
        induction ms using Multiset.induction_on with
        | empty => rfl
        | cons a s _ =>
            have ha := hp_pos a (Multiset.mem_cons_self a s)
            rw [Multiset.sum_cons] at hp_sum
            omega
      right_inv := fun i => Fin.ext (by omega) }

private def listGetN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetN xs k

private def listGetL {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetL d xs k

private def triGet (t : List (List (List ℕ))) (i : ℕ) : ℕ :=
  listGetN (listGetL [] (listGetL [] t (i / 64)) ((i / 8) % 8)) (i % 8)

private def sumSeg (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumSeg f lo m + f (lo + m)

private theorem sumSeg_eq (f : ℕ → ℕ) (lo m : ℕ) :
    sumSeg f lo m = ∑ i ∈ Finset.range m, f (lo + i) := by
  induction m with
  | zero => simp [sumSeg]
  | succ m ih => rw [sumSeg, Finset.sum_range_succ, ih]

private def sumBlocks (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => sumBlocks f lo b + sumSeg f (lo + 20 * b) 20

private theorem sumBlocks_eq (f : ℕ → ℕ) (lo b : ℕ) :
    sumBlocks f lo b = ∑ i ∈ Finset.range (20 * b), f (lo + i) := by
  induction b with
  | zero => simp [sumBlocks]
  | succ b ih =>
      rw [sumBlocks, ih, sumSeg_eq, show 20 * (b + 1) = 20 * b + 20 by omega,
        Finset.sum_range_add]
      exact congrArg (fun x => (∑ i ∈ Finset.range (20 * b), f (lo + i)) + x)
        (Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc])

private def sumFast (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  sumBlocks f 0 (n / 20) + sumSeg f (20 * (n / 20)) (n % 20)

private theorem sumFast_eq (f : ℕ → ℕ) (n : ℕ) :
    sumFast f n = ∑ i ∈ Finset.range n, f i := by
  rw [sumFast, sumBlocks_eq, sumSeg_eq]
  have h0 : ∑ i ∈ Finset.range (20 * (n / 20)), f (0 + i) =
      ∑ i ∈ Finset.range (20 * (n / 20)), f i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.zero_add]
  rw [h0, ← Finset.sum_range_add, show 20 * (n / 20) + n % 20 = n by omega]

private def checkRange (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => checkRange p lo m && p (lo + m)

private theorem checkRange_sound {p : ℕ → Bool} {lo len : ℕ}
    (h : checkRange p lo len = true) {k : ℕ} (hlo : lo ≤ k) (hhi : k < lo + len) :
    p k = true := by
  induction len with
  | zero => omega
  | succ m ih =>
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hk : k = lo + m
      · subst hk; exact h.2
      · exact ih h.1 (by omega)

private def divSumFast (k : ℕ) : ℕ :=
  sumFast (fun d => if d ≠ 0 ∧ d ∣ k then d else 0) (k + 1)

private theorem divSumFast_eq_divisors_sum {k : ℕ} (hk : 1 ≤ k) :
    divSumFast k = ∑ j ∈ k.divisors, j := by
  rw [divSumFast, sumFast_eq, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨_, _, hdk⟩
    exact ⟨hdk, by omega⟩
  · rintro ⟨hdk, _⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hdk), by omega, hdk⟩

private def pTbl : List (List (List ℕ)) := [
  [
    [1, 1, 2, 3, 5, 7, 11, 15],
    [22, 30, 42, 56, 77, 101, 135, 176],
    [231, 297, 385, 490, 627, 792, 1002, 1255],
    [1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842],
    [8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185],
    [37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754],
    [147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276],
    [526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499]
  ],
  [
    [1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205],
    [5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650],
    [15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673],
    [44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419],
    [118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950],
    [304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203],
    [761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665],
    [1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295]
  ],
  [
    [4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076],
    [10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757],
    [22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582],
    [49686288421, 54770336324, 60356673280, 66493182097, 73232243759, 80630964769, 88751778802, 97662728555],
    [107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102],
    [228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830],
    [476715857290, 522115831195, 571701605655, 625846753120, 684957390936, 749474411781, 819876908323, 896684817527],
    [980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652]
  ],
  [
    [1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125],
    [3972999029388, 4328363658647, 4714566886083, 5134205287973, 5590088317495, 6085253859260, 6622987708040, 7206841706490],
    [7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287],
    [15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615],
    [29454549941750, 31946390696157, 34643126322519, 37561133582570, 40718063627362, 44132934884255, 47826239745920, 51820051838712],
    [56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585],
    [105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445, 156618412527946, 169296722391554, 182973889854026],
    [197726516681672, 213636919820625, 230793554364681, 249291451168559, 269232701252579, 290726957916112, 313891991306665, 338854264248680]
  ],
  [
    [365749566870782, 394723676655357, 425933084409356, 459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615],
    [670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606],
    [1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175, 1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075],
    [2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053],
    [3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605, 6039763882095515, 6486674127079088],
    [6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025, 9253082936723602, 9930972392403501, 10657331232548839, 11435542077822104],
    [12269218019229465, 13162217895057704, 14118662665280005, 15142952738857194, 16239786535829663, 17414180133147295, 18671488299600364, 20017426762576945],
    [21458096037352891, 23000006655487337, 24650106150830490, 26415807633566326, 28305020340996003, 30326181989842964, 32488293351466654, 34800954869440830]
  ],
  [
    [37274405776748077, 39919565526999991, 42748078035954696, 45772358543578028, 49005643635237875, 52462044228828641, 56156602112874289, 60105349839666544],
    [64325374609114550, 68834885946073850, 73653287861850339, 78801255302666615, 84300815636225119, 90175434980549623, 96450110192202760, 103151466321735325],
    [110307860425292772, 117949491546113972, 126108517833796355, 134819180623301520, 144117936527873832, 154043597379576030, 164637479165761044, 175943559810422753],
    [188008647052292980, 200882556287683159, 214618299743286299, 229272286871217150, 244904537455382406, 261578907351144125, 279363328483702152, 298330063062758076],
    [318555973788329084, 340122810048577428, 363117512048110005, 387632532919029223, 413766180933342362, 441622981929358437, 471314064268398780, 502957566506000020],
    [536679070310691121, 572612058898037559, 610898403751884101, 651688879997206959, 695143713458946040, 741433159884081684, 790738119649411319, 843250788562528427],
    [899175348396088349, 958728697912338045, 1022141228367345362, 1089657644424399782, 1161537834849962850, 1238057794119125085, 1319510599727473500, 1406207446561484054],
    [1498478743590581081, 1596675274490756791, 1701169427975813525, 1812356499739472950, 1930656072350465812, 2056513475336633805, 2190401332423765131, 2332821198543892336]
  ],
  [
    [2484305294265418180, 2645418340688763701, 2816759503217942792, 2998964447736452194, 3192707518433532826, 3398704041358160275, 3617712763867604423, 3850538434667429186],
    [4098034535626594791, 4361106170762284114, 4640713124699623515, 4937873096788191655, 5253665124416975163, 5589233202595404488, 5945790114707874597, 6324621482504294325],
    [6727090051741041926, 7154640222653942321, 7608802843339879269, 8091200276484465581, 8603551759348655060, 9147679068859117602, 9725512513742021729, 10339097267123947241],
    [10990600063775926994, 11682316277192317780, 12416677403151190382, 13196258966925435702, 14023788883518847344, 14902156290309948968, 15834420884488187770, 16823822787139235544],
    [17873792969689876004, 18987964267331664557, 20170183018805933659, 21424521360255636320, 22755290216580025259, 24167053021441363961, 25664640213837714846, 27253164546230421739],
    [28938037257084798150, 30724985147095051099, 32620068617410232189, 34629700713903575934, 36760667241831527309, 39020148000237259665, 41415739207102358378, 43955477170518116534],
    [46647863284229267991, 49501890409405150715, 52527070729108240605, 55733465144636286656, 59131714309169618645, 62733071376043079215, 66549436566966297367, 70593393646562135510],
    [74878248419470886233, 79418069346443402240, 84227730407729499781, 89322956321353645667, 94720370257893471820, 100437544171752847604, 106493051905239118581, 112906525199196103354]
  ],
  [
    [119698712782720205954, 126891542690981418000, 134508188001572923840, 142573136155347404229, 151112262071917313678, 160152905244553715585, 169723951046458040965, 179855916453958267598],
    [190581040442651931034, 201933379285114688629, 213948907032733069132, 226665621435831345565, 240123655613925192081, 254365395758574199975, 269435605212954994471, 285381555241961986287],
    [302253162872576636605, 320103136152993290544, 338987127249525432549, 358963893768162876613, 380095468763120598477, 402447339861711475160, 426088638015652413417, 451092336355096099864],
    [477535459708164115593, 505499305314204629558, 535069675351607262125, 566337121865805599675, 599397204782301852926, 634350763653787028583, 671304203896731807232, 710369798236628238005],
    [751666004194993125591, 795317798414758232180, 841457028742823649455, 890222784951928088294, 941761789114997698055, 996228806608573411012, 1053787078862455346513, 1114608778936426484248],
    [1178875491155735802646, 1246778716001272919665, 1318520401612270233223, 1394313503224447816939, 1474382572040363953132, 1558964374994977806173, 1648308547066172438760, 1742678277747760981187],
    [1842351033503159891466, 1947619317987658064007, 2058791472042884901563, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ]
]

private def sigTbl : List (List (List ℕ)) := [
  [
    [0, 1, 3, 4, 7, 6, 12, 8],
    [15, 13, 18, 12, 28, 14, 24, 24],
    [31, 18, 39, 20, 42, 32, 36, 24],
    [60, 31, 42, 40, 56, 30, 72, 32],
    [63, 48, 54, 48, 91, 38, 60, 56],
    [90, 42, 96, 44, 84, 78, 72, 48],
    [124, 57, 93, 72, 98, 54, 120, 72],
    [120, 80, 90, 60, 168, 62, 96, 104]
  ],
  [
    [127, 84, 144, 68, 126, 96, 144, 72],
    [195, 74, 114, 124, 140, 96, 168, 80],
    [186, 121, 126, 84, 224, 108, 132, 120],
    [180, 90, 234, 112, 168, 128, 144, 120],
    [252, 98, 171, 156, 217, 102, 216, 104],
    [210, 192, 162, 108, 280, 110, 216, 152],
    [248, 114, 240, 144, 210, 182, 180, 144],
    [360, 133, 186, 168, 224, 156, 312, 128]
  ],
  [
    [255, 176, 252, 132, 336, 160, 204, 240],
    [270, 138, 288, 140, 336, 192, 216, 168],
    [403, 180, 222, 228, 266, 150, 372, 152],
    [300, 234, 288, 192, 392, 158, 240, 216],
    [378, 192, 363, 164, 294, 288, 252, 168],
    [480, 183, 324, 260, 308, 174, 360, 248],
    [372, 240, 270, 180, 546, 182, 336, 248],
    [360, 228, 384, 216, 336, 320, 360, 192]
  ],
  [
    [508, 194, 294, 336, 399, 198, 468, 200],
    [465, 272, 306, 240, 504, 252, 312, 312],
    [434, 240, 576, 212, 378, 288, 324, 264],
    [600, 256, 330, 296, 504, 252, 456, 224],
    [504, 403, 342, 228, 560, 230, 432, 384],
    [450, 234, 546, 288, 420, 320, 432, 240],
    [744, 242, 399, 364, 434, 342, 504, 280],
    [480, 336, 468, 252, 728, 288, 384, 432]
  ],
  [
    [511, 258, 528, 304, 588, 390, 396, 264],
    [720, 324, 480, 360, 476, 270, 720, 272],
    [558, 448, 414, 372, 672, 278, 420, 416],
    [720, 282, 576, 284, 504, 480, 504, 336],
    [819, 307, 540, 392, 518, 294, 684, 360],
    [570, 480, 450, 336, 868, 352, 456, 408],
    [620, 372, 702, 308, 672, 416, 576, 312],
    [840, 314, 474, 624, 560, 318, 648, 360]
  ],
  [
    [762, 432, 576, 360, 847, 434, 492, 440],
    [630, 384, 864, 332, 588, 494, 504, 408],
    [992, 338, 549, 456, 756, 384, 780, 400],
    [660, 576, 522, 348, 840, 350, 744, 560],
    [756, 354, 720, 432, 630, 576, 540, 360],
    [1170, 381, 546, 532, 784, 444, 744, 368],
    [744, 546, 684, 432, 896, 374, 648, 624],
    [720, 420, 960, 380, 840, 512, 576, 384]
  ],
  [
    [1020, 576, 582, 572, 686, 390, 1008, 432],
    [855, 528, 594, 480, 1092, 398, 600, 640],
    [961, 402, 816, 448, 714, 726, 720, 456],
    [1080, 410, 756, 552, 728, 480, 936, 504],
    [882, 560, 720, 420, 1344, 422, 636, 624],
    [810, 558, 864, 496, 756, 672, 792, 432],
    [1240, 434, 768, 720, 770, 480, 888, 440],
    [1080, 741, 756, 444, 1064, 540, 672, 600]
  ],
  [
    [1016, 450, 1209, 504, 798, 608, 684, 672],
    [1200, 458, 690, 720, 1008, 462, 1152, 464],
    [930, 768, 702, 468, 1274, 544, 864, 632],
    [900, 528, 960, 620, 1008, 702, 720, 480],
    [1512, 532, 726, 768, 931, 588, 1092, 488],
    [930, 656, 1026, 492, 1176, 540, 840, 936],
    [992, 576, 1008, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ]
]

private def sigProp (k : ℕ) : Bool :=
  decide (triGet sigTbl k = divSumFast k)
private theorem sig_chk_1_21 : checkRange sigProp 1 20 = true := by decide
private theorem sig_chk_21_41 : checkRange sigProp 21 20 = true := by decide
private theorem sig_chk_41_61 : checkRange sigProp 41 20 = true := by decide
private theorem sig_chk_61_81 : checkRange sigProp 61 20 = true := by decide
private theorem sig_chk_81_101 : checkRange sigProp 81 20 = true := by decide
private theorem sig_chk_101_121 : checkRange sigProp 101 20 = true := by decide
private theorem sig_chk_121_141 : checkRange sigProp 121 20 = true := by decide
private theorem sig_chk_141_161 : checkRange sigProp 141 20 = true := by decide
private theorem sig_chk_161_181 : checkRange sigProp 161 20 = true := by decide
private theorem sig_chk_181_201 : checkRange sigProp 181 20 = true := by decide
private theorem sig_chk_201_221 : checkRange sigProp 201 20 = true := by decide
private theorem sig_chk_221_241 : checkRange sigProp 221 20 = true := by decide
private theorem sig_chk_241_261 : checkRange sigProp 241 20 = true := by decide
private theorem sig_chk_261_281 : checkRange sigProp 261 20 = true := by decide
private theorem sig_chk_281_301 : checkRange sigProp 281 20 = true := by decide
private theorem sig_chk_301_321 : checkRange sigProp 301 20 = true := by decide
private theorem sig_chk_321_341 : checkRange sigProp 321 20 = true := by decide
private theorem sig_chk_341_361 : checkRange sigProp 341 20 = true := by decide
private theorem sig_chk_361_381 : checkRange sigProp 361 20 = true := by decide
private theorem sig_chk_381_401 : checkRange sigProp 381 20 = true := by decide
private theorem sig_chk_401_421 : checkRange sigProp 401 20 = true := by decide
private theorem sig_chk_421_441 : checkRange sigProp 421 20 = true := by decide
private theorem sig_chk_441_461 : checkRange sigProp 441 20 = true := by decide
private theorem sig_chk_461_481 : checkRange sigProp 461 20 = true := by decide
private theorem sig_chk_481_499 : checkRange sigProp 481 18 = true := by decide

private theorem sigTbl_eq_divisors {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 498) :
    triGet sigTbl k = ∑ j ∈ k.divisors, j := by
  rw [← divSumFast_eq_divisors_sum hk1]
  have hp : sigProp k = true := by
    by_cases h0 : k < 21
    · exact checkRange_sound sig_chk_1_21 (by omega) (by omega)
    by_cases h1 : k < 41
    · exact checkRange_sound sig_chk_21_41 (by omega) (by omega)
    by_cases h2 : k < 61
    · exact checkRange_sound sig_chk_41_61 (by omega) (by omega)
    by_cases h3 : k < 81
    · exact checkRange_sound sig_chk_61_81 (by omega) (by omega)
    by_cases h4 : k < 101
    · exact checkRange_sound sig_chk_81_101 (by omega) (by omega)
    by_cases h5 : k < 121
    · exact checkRange_sound sig_chk_101_121 (by omega) (by omega)
    by_cases h6 : k < 141
    · exact checkRange_sound sig_chk_121_141 (by omega) (by omega)
    by_cases h7 : k < 161
    · exact checkRange_sound sig_chk_141_161 (by omega) (by omega)
    by_cases h8 : k < 181
    · exact checkRange_sound sig_chk_161_181 (by omega) (by omega)
    by_cases h9 : k < 201
    · exact checkRange_sound sig_chk_181_201 (by omega) (by omega)
    by_cases h10 : k < 221
    · exact checkRange_sound sig_chk_201_221 (by omega) (by omega)
    by_cases h11 : k < 241
    · exact checkRange_sound sig_chk_221_241 (by omega) (by omega)
    by_cases h12 : k < 261
    · exact checkRange_sound sig_chk_241_261 (by omega) (by omega)
    by_cases h13 : k < 281
    · exact checkRange_sound sig_chk_261_281 (by omega) (by omega)
    by_cases h14 : k < 301
    · exact checkRange_sound sig_chk_281_301 (by omega) (by omega)
    by_cases h15 : k < 321
    · exact checkRange_sound sig_chk_301_321 (by omega) (by omega)
    by_cases h16 : k < 341
    · exact checkRange_sound sig_chk_321_341 (by omega) (by omega)
    by_cases h17 : k < 361
    · exact checkRange_sound sig_chk_341_361 (by omega) (by omega)
    by_cases h18 : k < 381
    · exact checkRange_sound sig_chk_361_381 (by omega) (by omega)
    by_cases h19 : k < 401
    · exact checkRange_sound sig_chk_381_401 (by omega) (by omega)
    by_cases h20 : k < 421
    · exact checkRange_sound sig_chk_401_421 (by omega) (by omega)
    by_cases h21 : k < 441
    · exact checkRange_sound sig_chk_421_441 (by omega) (by omega)
    by_cases h22 : k < 461
    · exact checkRange_sound sig_chk_441_461 (by omega) (by omega)
    by_cases h23 : k < 481
    · exact checkRange_sound sig_chk_461_481 (by omega) (by omega)
    exact checkRange_sound sig_chk_481_499 (by omega) (by omega)
  exact decide_eq_true_eq.mp hp

private def convFast (n : ℕ) : ℕ :=
  sumFast (fun i => triGet sigTbl (i + 1) * triGet pTbl (n - 1 - i)) n

private theorem convFast_eq_sum (n : ℕ) :
    convFast n = ∑ k ∈ Finset.Icc 1 n, triGet sigTbl k * triGet pTbl (n - k) := by
  rw [convFast, sumFast_eq]
  refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h
    dsimp only at h
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
    refine ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    dsimp only
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have hsub : n - 1 - i = n - (i + 1) := by omega
    rw [hsub]

private def convProp (n : ℕ) : Bool :=
  decide (n * triGet pTbl n = convFast n)
private theorem conv_chk_1_11 : checkRange convProp 1 10 = true := by decide
private theorem conv_chk_11_21 : checkRange convProp 11 10 = true := by decide
private theorem conv_chk_21_31 : checkRange convProp 21 10 = true := by decide
private theorem conv_chk_31_41 : checkRange convProp 31 10 = true := by decide
private theorem conv_chk_41_51 : checkRange convProp 41 10 = true := by decide
private theorem conv_chk_51_61 : checkRange convProp 51 10 = true := by decide
private theorem conv_chk_61_71 : checkRange convProp 61 10 = true := by decide
private theorem conv_chk_71_81 : checkRange convProp 71 10 = true := by decide
private theorem conv_chk_81_91 : checkRange convProp 81 10 = true := by decide
private theorem conv_chk_91_101 : checkRange convProp 91 10 = true := by decide
private theorem conv_chk_101_111 : checkRange convProp 101 10 = true := by decide
private theorem conv_chk_111_121 : checkRange convProp 111 10 = true := by decide
private theorem conv_chk_121_131 : checkRange convProp 121 10 = true := by decide
private theorem conv_chk_131_141 : checkRange convProp 131 10 = true := by decide
private theorem conv_chk_141_151 : checkRange convProp 141 10 = true := by decide
private theorem conv_chk_151_161 : checkRange convProp 151 10 = true := by decide
private theorem conv_chk_161_171 : checkRange convProp 161 10 = true := by decide
private theorem conv_chk_171_181 : checkRange convProp 171 10 = true := by decide
private theorem conv_chk_181_191 : checkRange convProp 181 10 = true := by decide
private theorem conv_chk_191_201 : checkRange convProp 191 10 = true := by decide
private theorem conv_chk_201_211 : checkRange convProp 201 10 = true := by decide
private theorem conv_chk_211_221 : checkRange convProp 211 10 = true := by decide
private theorem conv_chk_221_231 : checkRange convProp 221 10 = true := by decide
private theorem conv_chk_231_241 : checkRange convProp 231 10 = true := by decide
private theorem conv_chk_241_251 : checkRange convProp 241 10 = true := by decide
private theorem conv_chk_251_261 : checkRange convProp 251 10 = true := by decide
private theorem conv_chk_261_271 : checkRange convProp 261 10 = true := by decide
private theorem conv_chk_271_281 : checkRange convProp 271 10 = true := by decide
private theorem conv_chk_281_291 : checkRange convProp 281 10 = true := by decide
private theorem conv_chk_291_301 : checkRange convProp 291 10 = true := by decide
private theorem conv_chk_301_311 : checkRange convProp 301 10 = true := by decide
private theorem conv_chk_311_321 : checkRange convProp 311 10 = true := by decide
private theorem conv_chk_321_331 : checkRange convProp 321 10 = true := by decide
private theorem conv_chk_331_341 : checkRange convProp 331 10 = true := by decide
private theorem conv_chk_341_351 : checkRange convProp 341 10 = true := by decide
private theorem conv_chk_351_361 : checkRange convProp 351 10 = true := by decide
private theorem conv_chk_361_371 : checkRange convProp 361 10 = true := by decide
private theorem conv_chk_371_381 : checkRange convProp 371 10 = true := by decide
private theorem conv_chk_381_391 : checkRange convProp 381 10 = true := by decide
private theorem conv_chk_391_401 : checkRange convProp 391 10 = true := by decide
private theorem conv_chk_401_411 : checkRange convProp 401 10 = true := by decide
private theorem conv_chk_411_421 : checkRange convProp 411 10 = true := by decide
private theorem conv_chk_421_431 : checkRange convProp 421 10 = true := by decide
private theorem conv_chk_431_441 : checkRange convProp 431 10 = true := by decide
private theorem conv_chk_441_451 : checkRange convProp 441 10 = true := by decide
private theorem conv_chk_451_461 : checkRange convProp 451 10 = true := by decide
private theorem conv_chk_461_471 : checkRange convProp 461 10 = true := by decide
private theorem conv_chk_471_481 : checkRange convProp 471 10 = true := by decide
private theorem conv_chk_481_491 : checkRange convProp 481 10 = true := by decide
private theorem conv_chk_491_499 : checkRange convProp 491 8 = true := by decide

private theorem conv_eq_all {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 498) :
    n * triGet pTbl n = convFast n := by
  have hp : convProp n = true := by
    by_cases h0 : n < 11
    · exact checkRange_sound conv_chk_1_11 (by omega) (by omega)
    by_cases h1 : n < 21
    · exact checkRange_sound conv_chk_11_21 (by omega) (by omega)
    by_cases h2 : n < 31
    · exact checkRange_sound conv_chk_21_31 (by omega) (by omega)
    by_cases h3 : n < 41
    · exact checkRange_sound conv_chk_31_41 (by omega) (by omega)
    by_cases h4 : n < 51
    · exact checkRange_sound conv_chk_41_51 (by omega) (by omega)
    by_cases h5 : n < 61
    · exact checkRange_sound conv_chk_51_61 (by omega) (by omega)
    by_cases h6 : n < 71
    · exact checkRange_sound conv_chk_61_71 (by omega) (by omega)
    by_cases h7 : n < 81
    · exact checkRange_sound conv_chk_71_81 (by omega) (by omega)
    by_cases h8 : n < 91
    · exact checkRange_sound conv_chk_81_91 (by omega) (by omega)
    by_cases h9 : n < 101
    · exact checkRange_sound conv_chk_91_101 (by omega) (by omega)
    by_cases h10 : n < 111
    · exact checkRange_sound conv_chk_101_111 (by omega) (by omega)
    by_cases h11 : n < 121
    · exact checkRange_sound conv_chk_111_121 (by omega) (by omega)
    by_cases h12 : n < 131
    · exact checkRange_sound conv_chk_121_131 (by omega) (by omega)
    by_cases h13 : n < 141
    · exact checkRange_sound conv_chk_131_141 (by omega) (by omega)
    by_cases h14 : n < 151
    · exact checkRange_sound conv_chk_141_151 (by omega) (by omega)
    by_cases h15 : n < 161
    · exact checkRange_sound conv_chk_151_161 (by omega) (by omega)
    by_cases h16 : n < 171
    · exact checkRange_sound conv_chk_161_171 (by omega) (by omega)
    by_cases h17 : n < 181
    · exact checkRange_sound conv_chk_171_181 (by omega) (by omega)
    by_cases h18 : n < 191
    · exact checkRange_sound conv_chk_181_191 (by omega) (by omega)
    by_cases h19 : n < 201
    · exact checkRange_sound conv_chk_191_201 (by omega) (by omega)
    by_cases h20 : n < 211
    · exact checkRange_sound conv_chk_201_211 (by omega) (by omega)
    by_cases h21 : n < 221
    · exact checkRange_sound conv_chk_211_221 (by omega) (by omega)
    by_cases h22 : n < 231
    · exact checkRange_sound conv_chk_221_231 (by omega) (by omega)
    by_cases h23 : n < 241
    · exact checkRange_sound conv_chk_231_241 (by omega) (by omega)
    by_cases h24 : n < 251
    · exact checkRange_sound conv_chk_241_251 (by omega) (by omega)
    by_cases h25 : n < 261
    · exact checkRange_sound conv_chk_251_261 (by omega) (by omega)
    by_cases h26 : n < 271
    · exact checkRange_sound conv_chk_261_271 (by omega) (by omega)
    by_cases h27 : n < 281
    · exact checkRange_sound conv_chk_271_281 (by omega) (by omega)
    by_cases h28 : n < 291
    · exact checkRange_sound conv_chk_281_291 (by omega) (by omega)
    by_cases h29 : n < 301
    · exact checkRange_sound conv_chk_291_301 (by omega) (by omega)
    by_cases h30 : n < 311
    · exact checkRange_sound conv_chk_301_311 (by omega) (by omega)
    by_cases h31 : n < 321
    · exact checkRange_sound conv_chk_311_321 (by omega) (by omega)
    by_cases h32 : n < 331
    · exact checkRange_sound conv_chk_321_331 (by omega) (by omega)
    by_cases h33 : n < 341
    · exact checkRange_sound conv_chk_331_341 (by omega) (by omega)
    by_cases h34 : n < 351
    · exact checkRange_sound conv_chk_341_351 (by omega) (by omega)
    by_cases h35 : n < 361
    · exact checkRange_sound conv_chk_351_361 (by omega) (by omega)
    by_cases h36 : n < 371
    · exact checkRange_sound conv_chk_361_371 (by omega) (by omega)
    by_cases h37 : n < 381
    · exact checkRange_sound conv_chk_371_381 (by omega) (by omega)
    by_cases h38 : n < 391
    · exact checkRange_sound conv_chk_381_391 (by omega) (by omega)
    by_cases h39 : n < 401
    · exact checkRange_sound conv_chk_391_401 (by omega) (by omega)
    by_cases h40 : n < 411
    · exact checkRange_sound conv_chk_401_411 (by omega) (by omega)
    by_cases h41 : n < 421
    · exact checkRange_sound conv_chk_411_421 (by omega) (by omega)
    by_cases h42 : n < 431
    · exact checkRange_sound conv_chk_421_431 (by omega) (by omega)
    by_cases h43 : n < 441
    · exact checkRange_sound conv_chk_431_441 (by omega) (by omega)
    by_cases h44 : n < 451
    · exact checkRange_sound conv_chk_441_451 (by omega) (by omega)
    by_cases h45 : n < 461
    · exact checkRange_sound conv_chk_451_461 (by omega) (by omega)
    by_cases h46 : n < 471
    · exact checkRange_sound conv_chk_461_471 (by omega) (by omega)
    by_cases h47 : n < 481
    · exact checkRange_sound conv_chk_471_481 (by omega) (by omega)
    by_cases h48 : n < 491
    · exact checkRange_sound conv_chk_481_491 (by omega) (by omega)
    exact checkRange_sound conv_chk_491_499 (by omega) (by omega)
  exact decide_eq_true_eq.mp hp

private theorem partition_card_eq_pTbl (n : ℕ) (hn : n ≤ 498) :
    OMA.S_oeis_a234569.P n = triGet pTbl n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | m
      · change Fintype.card (Nat.Partition 0) = 1
        exact partition_zero_card
      · have hm1 : 1 ≤ m + 1 := by omega
        have hmul_lhs : (m + 1) * OMA.S_oeis_a234569.P (m + 1) =
            ∑ k ∈ Finset.Icc 1 (m + 1), (∑ j ∈ k.divisors, j) * OMA.S_oeis_a234569.P (m + 1 - k) :=
          mul_partition_card (m + 1)
        have hsum_eq :
            ∑ k ∈ Finset.Icc 1 (m + 1), (∑ j ∈ k.divisors, j) * OMA.S_oeis_a234569.P (m + 1 - k) =
            ∑ k ∈ Finset.Icc 1 (m + 1), triGet sigTbl k * triGet pTbl (m + 1 - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_Icc.mp hk
          rw [sigTbl_eq_divisors hk'.1 (by omega), ih (m + 1 - k) (by omega) (by omega)]
        have hrhs : (m + 1) * triGet pTbl (m + 1) =
            ∑ k ∈ Finset.Icc 1 (m + 1), triGet sigTbl k * triGet pTbl (m + 1 - k) := by
          rw [conv_eq_all hm1 hn, convFast_eq_sum]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1) (hmul_lhs.trans (hsum_eq.trans hrhs.symm))

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
      if e = 0 then 1 % m
      else
        let h := powModFuel fuel a (e / 2) m
        let h2 := (h * h) % m
        if e % 2 = 0 then h2 else (h2 * a) % m

private theorem powModFuel_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m
  | 0, a, e, m, hlt => by
      have he : e = 0 := by omega
      subst he
      simp [powModFuel]
  | fuel + 1, a, e, m, hlt => by
      rw [powModFuel]
      by_cases he : e = 0
      · subst he
        simp
      · simp only [he, ite_false]
        have hlt2 : e / 2 < 2 ^ fuel := by
          rw [pow_succ'] at hlt
          omega
        have h1 : powModFuel fuel a (e / 2) m = a ^ (e / 2) % m := powModFuel_eq fuel a (e / 2) m hlt2
        have hsq : (powModFuel fuel a (e / 2) m * powModFuel fuel a (e / 2) m) % m = a ^ (2 * (e / 2)) % m := by
          rw [h1, ← Nat.mul_mod, ← pow_add, two_mul]
        by_cases hev : e % 2 = 0
        · simp only [hev, ite_true]
          rw [hsq]
          have heq : 2 * (e / 2) = e := by omega
          rw [heq]
        · simp only [hev, ite_false]
          rw [hsq]
          have hmul : (a ^ (2 * (e / 2)) % m * a) % m = (a ^ (2 * (e / 2)) * a) % m := by
            calc
              (a ^ (2 * (e / 2)) % m * a) % m
                  = (a ^ (2 * (e / 2)) % m % m * (a % m)) % m := Nat.mul_mod _ _ _
              _ = (a ^ (2 * (e / 2)) % m * (a % m)) % m := by rw [Nat.mod_mod]
              _ = (a ^ (2 * (e / 2)) * a) % m := (Nat.mul_mod _ _ _).symm
          rw [hmul, ← pow_succ]
          have heq : 2 * (e / 2) + 1 = e := by omega
          rw [heq]

private theorem nat_pow_mod (a b m : ℕ) : a ^ b % m = (a % m) ^ b % m := by
  induction b with
  | zero => simp
  | succ b ih =>
      calc
        a ^ (b + 1) % m = (a ^ b * a) % m := by rw [pow_succ]
        _ = (a ^ b % m * (a % m)) % m := Nat.mul_mod _ _ _
        _ = ((a % m) ^ b % m * (a % m % m)) % m := by rw [ih, Nat.mod_mod]
        _ = ((a % m) ^ b * (a % m)) % m := (Nat.mul_mod _ _ _).symm
        _ = (a % m) ^ (b + 1) % m := by rw [pow_succ]

private def sqMod : ℕ → ℕ → ℕ → ℕ
  | 0, a, m => a % m
  | k + 1, a, m =>
      let h := sqMod k a m
      (h * h) % m

private theorem sqMod_eq : ∀ (k a m : ℕ), sqMod k a m = a ^ (2 ^ k) % m
  | 0, a, m => by simp [sqMod]
  | k + 1, a, m => by
      rw [sqMod, sqMod_eq k a m, ← Nat.mul_mod, ← pow_add, pow_succ, mul_two]

private theorem pow_mod_72 (a e m r2 s2 r1 s1 r0 : ℕ)
    (he : e < 2 ^ 72)
    (h_r2 : powModFuel 24 a (e / 2 ^ 48) m = r2)
    (h_s2 : sqMod 24 r2 m = s2)
    (h_r1 : powModFuel 24 a ((e / 2 ^ 24) % 2 ^ 24) m = r1)
    (h_s1 : sqMod 24 ((s2 * r1) % m) m = s1)
    (h_r0 : powModFuel 24 a (e % 2 ^ 24) m = r0) :
    a ^ e % m = (s1 * r0) % m := by
  have hq2 : e / 2 ^ 48 < 2 ^ 24 := by
    by_contra h
    have hge : 2 ^ 24 ≤ e / 2 ^ 48 := Nat.le_of_not_lt h
    have h1 : 2 ^ 48 * 2 ^ 24 ≤ 2 ^ 48 * (e / 2 ^ 48) := Nat.mul_le_mul_left _ hge
    rw [show 2 ^ 48 * 2 ^ 24 = 2 ^ 72 by decide] at h1
    have h2 : 2 ^ 48 * (e / 2 ^ 48) ≤ e := Nat.mul_div_le e (2 ^ 48)
    exact absurd (h1.trans h2) (Nat.not_le_of_gt he)
  have hq1 : (e / 2 ^ 24) % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
  have hq0 : e % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
  have hr2 : a ^ (e / 2 ^ 48) % m = r2 := by
    rw [← powModFuel_eq 24 a (e / 2 ^ 48) m hq2, h_r2]
  have hs2 : a ^ (e / 2 ^ 48 * 2 ^ 24) % m = s2 := by
    rw [pow_mul, nat_pow_mod, hr2, ← sqMod_eq 24 r2 m, h_s2]
  have hr1 : a ^ ((e / 2 ^ 24) % 2 ^ 24) % m = r1 := by
    rw [← powModFuel_eq 24 a ((e / 2 ^ 24) % 2 ^ 24) m hq1, h_r1]
  have ht1 : a ^ (e / 2 ^ 48 * 2 ^ 24 + (e / 2 ^ 24) % 2 ^ 24) % m = (s2 * r1) % m := by
    rw [pow_add, Nat.mul_mod, hs2, hr1]
  have hs1 : a ^ ((e / 2 ^ 48 * 2 ^ 24 + (e / 2 ^ 24) % 2 ^ 24) * 2 ^ 24) % m = s1 := by
    rw [pow_mul, nat_pow_mod, ht1, ← sqMod_eq 24 ((s2 * r1) % m) m, h_s1]
  have hr0 : a ^ (e % 2 ^ 24) % m = r0 := by
    rw [← powModFuel_eq 24 a (e % 2 ^ 24) m hq0, h_r0]
  have h1 : e / 2 ^ 48 * 2 ^ 24 + (e / 2 ^ 24) % 2 ^ 24 = e / 2 ^ 24 := by
    have hd : e / 2 ^ 24 / 2 ^ 24 = e / 2 ^ 48 := by
      rw [Nat.div_div_eq_div_mul, show 2 ^ 24 * 2 ^ 24 = 2 ^ 48 by decide]
    rw [← hd, Nat.mul_comm]
    exact Nat.div_add_mod (e / 2 ^ 24) (2 ^ 24)
  have he_eq : e = (e / 2 ^ 48 * 2 ^ 24 + (e / 2 ^ 24) % 2 ^ 24) * 2 ^ 24 + e % 2 ^ 24 := by
    rw [h1, Nat.mul_comm]
    exact (Nat.div_add_mod e (2 ^ 24)).symm
  rw [he_eq, pow_add, Nat.mul_mod, hs1, hr0]

private def checkPow72 (a e m r2 s2 r1 s1 r0 : ℕ) : Bool :=
  decide (e < 2 ^ 72) &&
  decide (powModFuel 24 a (e / 2 ^ 48) m = r2) &&
  decide (sqMod 24 r2 m = s2) &&
  decide (powModFuel 24 a ((e / 2 ^ 24) % 2 ^ 24) m = r1) &&
  decide (sqMod 24 ((s2 * r1) % m) m = s1) &&
  decide (powModFuel 24 a (e % 2 ^ 24) m = r0)

private theorem checkPow72_sound {a e m r2 s2 r1 s1 r0 : ℕ}
    (h : checkPow72 a e m r2 s2 r1 s1 r0 = true) :
    a ^ e % m = (s1 * r0) % m := by
  simp only [checkPow72, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact pow_mod_72 a e m r2 s2 r1 s1 r0 h1 h2 h3 h4 h5 h6

private structure PrattFac where
  q : ℕ
  e : ℕ
  r2 : ℕ
  s2 : ℕ
  r1 : ℕ
  s1 : ℕ
  r0 : ℕ

private def prodPow : List PrattFac → ℕ
  | [] => 1
  | f :: rest => f.q ^ f.e * prodPow rest

private theorem prime_dvd_prodPow {p : ℕ} (hp : p.Prime) :
    ∀ (fac : List PrattFac), (∀ x ∈ fac, x.q.Prime) → p ∣ prodPow fac → ∃ x ∈ fac, p = x.q
  | [], _, hd => by
      simp only [prodPow] at hd
      have hle := Nat.le_of_dvd (by decide) hd
      have hp2 := hp.two_le
      omega
  | f :: rest, hpr, hd => by
      rcases hp.dvd_mul.mp hd with h1 | h2
      · have hq : f.q.Prime := hpr f List.mem_cons_self
        have hpq : p ∣ f.q := hp.dvd_of_dvd_pow h1
        rcases hq.eq_one_or_self_of_dvd p hpq with h1' | h2'
        · exact absurd h1' hp.ne_one
        · exact ⟨f, List.mem_cons_self, h2'⟩
      · obtain ⟨x, hx, rfl⟩ :=
          prime_dvd_prodPow hp rest (fun y hy => hpr y (List.mem_cons_of_mem _ hy)) h2
        exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

private theorem prime_of_totient_ge {n : ℕ} (hn : 2 ≤ n) (htot : n - 1 ≤ n.totient) : n.Prime := by
  by_contra hnp
  have hlt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (fun h => hnp (h ▸ Nat.minFac_prime (by omega)))
  have hm_pos : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
  have hnotcop : ¬ n.Coprime n.minFac := by
    intro hc
    have hd : n.minFac ∣ Nat.gcd n n.minFac := Nat.dvd_gcd (Nat.minFac_dvd n) dvd_rfl
    rw [hc.gcd_eq_one] at hd
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hsub : (Finset.range n).filter n.Coprime ⊆ ((Finset.range n).erase 0).erase n.minFac := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range]
    refine ⟨fun h => hnotcop (h ▸ hx.2), fun h => ?_, hx.1⟩
    rw [h, Nat.coprime_zero_right] at hx
    omega
  have hcard : n.totient ≤ (((Finset.range n).erase 0).erase n.minFac).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have h0in : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hmin : n.minFac ∈ (Finset.range n).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hlt⟩
  rw [Finset.card_erase_of_mem hmin, Finset.card_erase_of_mem h0in, Finset.card_range] at hcard
  omega

private theorem prime_of_pratt (n g r2 s2 r1 s1 r0 : ℕ) (fac : List PrattFac) (hn : 2 ≤ n)
    (hprod : prodPow fac = n - 1)
    (hpr : ∀ x ∈ fac, x.q.Prime)
    (hferm : checkPow72 g (n - 1) n r2 s2 r1 s1 r0 = true)
    (hferm1 : (s1 * r0) % n = 1)
    (hnot1 : fac.all (fun f => checkPow72 g ((n - 1) / f.q) n f.r2 f.s2 f.r1 f.s1 f.r0 &&
      decide ((f.s1 * f.r0) % n ≠ 1)) = true) :
    n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have hferm_eq : g ^ (n - 1) % n = 1 := (checkPow72_sound hferm).trans hferm1
  have hpow1 : (g : ZMod n) ^ (n - 1) = 1 := by
    have hmod : g ^ (n - 1) ≡ 1 [MOD n] := by
      change g ^ (n - 1) % n = 1 % n
      rw [hferm_eq, h1mod]
    have hcast : ((g ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa only [Nat.cast_pow, Nat.cast_one] using hcast
  have hmul : (g : ZMod n) * (g : ZMod n) ^ (n - 2) = 1 := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    exact hpow1
  let u : (ZMod n)ˣ := ⟨(g : ZMod n), (g : ZMod n) ^ (n - 2), hmul, by rw [mul_comm]; exact hmul⟩
  have hu_pow : u ^ (n - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hpow1
  have hdvd : orderOf u ∣ n - 1 := orderOf_dvd_iff_pow_eq_one.mpr hu_pow
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hord_le : orderOf u ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
  have hord_eq : orderOf u = n - 1 := by
    by_contra hne
    have hlt : orderOf u < n - 1 := by omega
    let m := (n - 1) / orderOf u
    have hm_eq : orderOf u * m = n - 1 := Nat.mul_div_cancel' hdvd
    have hm_ne1 : m ≠ 1 := by
      intro h1
      rw [h1, Nat.mul_one] at hm_eq
      omega
    obtain ⟨p, hp_prime, hp_m⟩ := Nat.exists_prime_and_dvd hm_ne1
    obtain ⟨r, hr⟩ := hp_m
    have hp_dvd : p ∣ n - 1 := ⟨orderOf u * r, by rw [← hm_eq, hr]; ring⟩
    have hp_prod : p ∣ prodPow fac := hprod.symm ▸ hp_dvd
    obtain ⟨x, hx_mem, rfl⟩ := prime_dvd_prodPow hp_prime fac hpr hp_prod
    have hord_dvd_q : orderOf u ∣ (n - 1) / x.q := by
      have hdiv : (n - 1) / x.q = orderOf u * r := by
        rw [← hm_eq, hr, show orderOf u * (x.q * r) = x.q * (orderOf u * r) by ring]
        exact Nat.mul_div_cancel_left _ hp_prime.pos
      exact ⟨r, hdiv⟩
    have hu_q : u ^ ((n - 1) / x.q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_q
    have hg_q : (g : ZMod n) ^ ((n - 1) / x.q) = 1 := by
      have hv := congrArg Units.val hu_q
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hv
    have hcast : ((g ^ ((n - 1) / x.q) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using hg_q
    have hmod_q : g ^ ((n - 1) / x.q) % n = 1 := by
      have hme := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      change g ^ ((n - 1) / x.q) % n = 1 % n at hme
      rwa [h1mod] at hme
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnot1
    have hfx := hnot1 x hx_mem
    have hpow_q := checkPow72_sound hfx.1
    rw [hpow_q] at hmod_q
    exact hfx.2 hmod_q
  have hcard_dvd : orderOf u ∣ Fintype.card (ZMod n)ˣ := orderOf_dvd_card
  rw [hord_eq, ZMod.card_units_eq_totient] at hcard_dvd
  have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  exact prime_of_totient_ge hn (Nat.le_of_dvd htot_pos hcard_dvd)

private theorem prime_357377 : Nat.Prime 357377 := by
  apply prime_of_pratt 357377 3 1 1 1 1 1 [⟨2, 10, 1, 1, 1, 1, 357376⟩, ⟨349, 1, 1, 1, 1, 1, 179760⟩] (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · dsimp only; norm_num
  · dsimp only; norm_num
  · cases hx

private theorem prime_1158011 : Nat.Prime 1158011 := by
  apply prime_of_pratt 1158011 2 1 1 1 1 1 [⟨2, 1, 1, 1, 1, 1, 1158010⟩, ⟨5, 1, 1, 1, 1, 1, 712458⟩, ⟨7, 1, 1, 1, 1, 1, 82684⟩, ⟨71, 1, 1, 1, 1, 1, 508384⟩, ⟨233, 1, 1, 1, 1, 1, 652901⟩] (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · cases hx

private theorem prime_4784593081 : Nat.Prime 4784593081 := by
  apply prime_of_pratt 4784593081 13 1 1 2061154430 1102056124 2978139749 [⟨2, 3, 1, 1, 4686092734, 4533151353, 1230858462⟩, ⟨3, 1, 1, 1, 3639955444, 1577964575, 1701529761⟩, ⟨5, 1, 1, 1, 1580607845, 1965203046, 2699667034⟩, ⟨103, 1, 1, 1, 169, 1539023097, 525642371⟩, ⟨521, 1, 1, 1, 1, 1, 1738529231⟩, ⟨743, 1, 1, 1, 1, 1, 588228077⟩] (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · cases hx

private theorem prime_7935913663 : Nat.Prime 7935913663 := by
  apply prime_of_pratt 7935913663 3 1 1 3622606794 51635391 252105938 [⟨2, 1, 1, 1, 2267688601, 2907584298, 5184447548⟩, ⟨3, 1, 1, 1, 4052760413, 5908752941, 2413859053⟩, ⟨3701, 1, 1, 1, 1, 1, 7024850586⟩, ⟨357377, 1, 1, 1, 1, 1, 7396861182⟩] (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | hx
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · exact prime_357377
  · cases hx

private theorem prime_190461927913 : Nat.Prime 190461927913 := by
  apply prime_of_pratt 190461927913 5 1 1 12344738411 46367251496 157361924823 [⟨2, 3, 1, 1, 163555083734, 187518732510, 67891101507⟩, ⟨3, 1, 1, 1, 64616756050, 124560836471, 93506322591⟩, ⟨7935913663, 1, 1, 1, 1, 1, 155820801014⟩] (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  · dsimp only; norm_num
  · dsimp only; norm_num
  · exact prime_7935913663
  · cases hx

private theorem prime_790738119649411319 : Nat.Prime 790738119649411319 := by
  apply prime_of_pratt 790738119649411319 7 178764885248524343 674473585176359101 402296162103367857 540620399871267625 678305707732404223 [⟨2, 1, 622338921693089810, 449512256571093684, 725388745617371209, 287143914095204233, 180988026991264256⟩, ⟨7, 1, 567209470026586740, 188361148179475610, 36535022539520113, 462174141004211729, 671552782611128043⟩, ⟨11, 1, 97850247948161396, 685044135061746874, 720467244337122224, 437919099113906886, 282853181738212687⟩, ⟨26959, 1, 1, 1, 465288348450673676, 272528692173765517, 614199215293404872⟩, ⟨190461927913, 1, 1, 1, 1, 1, 46690691971402799⟩] (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · exact prime_190461927913
  · cases hx

private theorem prime_2058791472042884901563 : Nat.Prime 2058791472042884901563 := by
  apply prime_of_pratt 2058791472042884901563 2 1260662255860474551220 321887243752812450851 1973308190855479667760 1666387143532599004416 1399634442594523353936 [⟨2, 1, 1679569094108155953881, 1350293870860256527524, 537535927327279437476, 1344355502208849048458, 25947138823399600133⟩, ⟨47, 1, 555577078061364257446, 1190015486449639725267, 1172530296106115153700, 1472314351352635604669, 1248943510717879691777⟩, ⟨59, 1, 1598254027353168432418, 1323098550924676798952, 171812843009116273435, 747764882866910152954, 2049459368134565240144⟩, ⟨67, 1, 291287166855959277639, 304006959154590491169, 800317282342398525118, 1245868799772070342537, 1333008038772528195447⟩, ⟨1158011, 1, 64, 368219675478085145386, 751088713835148072850, 579003603130435022278, 1089955750608199206086⟩, ⟨4784593081, 1, 1, 1, 6279477659947378557, 91211577718674242719, 2013078278534872320397⟩] (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · exact prime_1158011
  · exact prime_4784593081
  · cases hx

private def compTbl : List (List (List ℕ)) := [
  [
    [0, 0, 1, 0, 2, 0, 2, 0],
    [2, 3, 2, 2, 2, 7, 2, 3],
    [2, 3, 2, 5, 2, 3, 2, 2],
    [2, 5, 2, 3, 2, 2, 2, 2],
    [2, 3, 2, 5, 2, 0, 2, 3],
    [2, 2, 2, 2, 2, 3, 2, 2],
    [2, 7, 2, 3, 2, 3, 2, 5],
    [2, 3, 2, 2, 2, 17, 2, 3]
  ],
  [
    [2, 5, 2, 2, 2, 3, 2, 2],
    [2, 11, 2, 3, 2, 7, 2, 2],
    [2, 3, 2, 5, 2, 5, 2, 3],
    [2, 3, 2, 7, 2, 3, 2, 5],
    [2, 2, 2, 3, 2, 2, 2, 3],
    [2, 3, 2, 2, 2, 2, 2, 3],
    [2, 2, 2, 5, 2, 3, 2, 7],
    [2, 11, 2, 3, 2, 5, 2, 2]
  ],
  [
    [2, 3, 2, 2, 2, 7, 2, 3],
    [2, 2, 2, 3, 2, 3, 2, 11],
    [2, 5, 2, 3, 2, 11, 2, 11],
    [2, 3, 2, 5, 2, 463, 2, 3],
    [2, 7, 2, 3, 2, 3, 2, 7],
    [2, 13, 2, 3, 2, 103, 2, 5],
    [2, 3, 2, 3, 2, 2, 2, 3],
    [2, 5, 2, 11, 2, 3, 2, 317]
  ],
  [
    [2, 23, 2, 3, 2, 3, 2, 2],
    [2, 3, 2, 7, 2, 5, 2, 3],
    [2, 11, 2, 5, 2, 3, 2, 5],
    [2, 7, 2, 3, 2, 13, 2, 3],
    [2, 3, 2, 3, 2, 2, 2, 3],
    [2, 3, 2, 5, 2, 3, 2, 3],
    [2, 3, 2, 3, 2, 5, 2, 13],
    [2, 3, 2, 3, 2, 11, 2, 3]
  ],
  [
    [2, 2, 2, 7, 2, 3, 2, 2],
    [2, 5, 2, 3, 2, 2, 2, 3],
    [2, 3, 2, 5, 2, 167, 2, 3],
    [2, 2, 2, 2, 2, 3, 2, 7],
    [2, 17, 2, 3, 2, 2, 2, 5],
    [2, 3, 2, 13, 2, 7, 2, 3],
    [2, 5, 2, 5, 2, 3, 2, 2],
    [2, 7, 2, 3, 2, 3, 2, 11]
  ],
  [
    [2, 3, 2, 17, 2, 5, 2, 3],
    [2, 7, 2, 3, 2, 3, 2, 5],
    [2, 2, 2, 3, 2, 11, 2, 7],
    [2, 3, 2, 7, 2, 2, 2, 3],
    [2, 2, 2, 5, 2, 3, 2, 2],
    [2, 19, 2, 3, 2, 5, 2, 0],
    [2, 3, 2, 7, 2, 2, 2, 3],
    [2, 13, 2, 5, 2, 3, 2, 3]
  ],
  [
    [2, 5, 2, 3, 2, 2, 2, 17],
    [2, 3, 2, 5, 2, 3, 2, 3],
    [2, 2, 2, 13, 2, 3, 2, 11],
    [2, 2, 2, 3, 2, 7, 2, 5],
    [2, 3, 2, 7, 2, 23, 2, 3],
    [2, 5, 2, 7, 2, 3, 2, 2],
    [2, 3, 2, 3, 2, 19, 2, 903500267],
    [2, 3, 2, 17, 2, 5, 2, 3]
  ],
  [
    [2, 2, 2, 11, 2, 3, 2, 5],
    [2, 2, 2, 3, 2, 3, 2, 7],
    [2, 3, 2, 3, 2, 7, 2, 3],
    [2, 11, 2, 5, 2, 3, 2, 2],
    [2, 13, 2, 3, 2, 5, 2, 13],
    [2, 3, 2, 7, 2, 17, 2, 3],
    [2, 7, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ]
]

private def isInS499 (m : ℕ) : Bool :=
  decide (m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 37 ∨ m = 367 ∨ m = 499)

private def notInSProp (m : ℕ) : Bool :=
  if isInS499 m then true
  else if m < 2 then true
  else if 1 < triGet compTbl m ∧ triGet compTbl m < m ∧ m % triGet compTbl m = 0 then true
  else if m = 2 then decide (triGet pTbl 1 = 1)
  else decide (1 < triGet compTbl m ∧ triGet compTbl m < triGet pTbl (m - 1) ∧
    triGet pTbl (m - 1) % triGet compTbl m = 0)
private theorem notins_chk_0_25 : checkRange notInSProp 0 25 = true := by decide
private theorem notins_chk_25_50 : checkRange notInSProp 25 25 = true := by decide
private theorem notins_chk_50_75 : checkRange notInSProp 50 25 = true := by decide
private theorem notins_chk_75_100 : checkRange notInSProp 75 25 = true := by decide
private theorem notins_chk_100_125 : checkRange notInSProp 100 25 = true := by decide
private theorem notins_chk_125_150 : checkRange notInSProp 125 25 = true := by decide
private theorem notins_chk_150_175 : checkRange notInSProp 150 25 = true := by decide
private theorem notins_chk_175_200 : checkRange notInSProp 175 25 = true := by decide
private theorem notins_chk_200_225 : checkRange notInSProp 200 25 = true := by decide
private theorem notins_chk_225_250 : checkRange notInSProp 225 25 = true := by decide
private theorem notins_chk_250_275 : checkRange notInSProp 250 25 = true := by decide
private theorem notins_chk_275_300 : checkRange notInSProp 275 25 = true := by decide
private theorem notins_chk_300_325 : checkRange notInSProp 300 25 = true := by decide
private theorem notins_chk_325_350 : checkRange notInSProp 325 25 = true := by decide
private theorem notins_chk_350_375 : checkRange notInSProp 350 25 = true := by decide
private theorem notins_chk_375_400 : checkRange notInSProp 375 25 = true := by decide
private theorem notins_chk_400_425 : checkRange notInSProp 400 25 = true := by decide
private theorem notins_chk_425_450 : checkRange notInSProp 425 25 = true := by decide
private theorem notins_chk_450_475 : checkRange notInSProp 450 25 = true := by decide
private theorem notins_chk_475_500 : checkRange notInSProp 475 25 = true := by decide

private theorem checkNotInS_all {m : ℕ} (hm : m < 500) : notInSProp m = true := by
  by_cases h0 : m < 25
  · exact checkRange_sound notins_chk_0_25 (by omega) (by omega)
  by_cases h1 : m < 50
  · exact checkRange_sound notins_chk_25_50 (by omega) (by omega)
  by_cases h2 : m < 75
  · exact checkRange_sound notins_chk_50_75 (by omega) (by omega)
  by_cases h3 : m < 100
  · exact checkRange_sound notins_chk_75_100 (by omega) (by omega)
  by_cases h4 : m < 125
  · exact checkRange_sound notins_chk_100_125 (by omega) (by omega)
  by_cases h5 : m < 150
  · exact checkRange_sound notins_chk_125_150 (by omega) (by omega)
  by_cases h6 : m < 175
  · exact checkRange_sound notins_chk_150_175 (by omega) (by omega)
  by_cases h7 : m < 200
  · exact checkRange_sound notins_chk_175_200 (by omega) (by omega)
  by_cases h8 : m < 225
  · exact checkRange_sound notins_chk_200_225 (by omega) (by omega)
  by_cases h9 : m < 250
  · exact checkRange_sound notins_chk_225_250 (by omega) (by omega)
  by_cases h10 : m < 275
  · exact checkRange_sound notins_chk_250_275 (by omega) (by omega)
  by_cases h11 : m < 300
  · exact checkRange_sound notins_chk_275_300 (by omega) (by omega)
  by_cases h12 : m < 325
  · exact checkRange_sound notins_chk_300_325 (by omega) (by omega)
  by_cases h13 : m < 350
  · exact checkRange_sound notins_chk_325_350 (by omega) (by omega)
  by_cases h14 : m < 375
  · exact checkRange_sound notins_chk_350_375 (by omega) (by omega)
  by_cases h15 : m < 400
  · exact checkRange_sound notins_chk_375_400 (by omega) (by omega)
  by_cases h16 : m < 425
  · exact checkRange_sound notins_chk_400_425 (by omega) (by omega)
  by_cases h17 : m < 450
  · exact checkRange_sound notins_chk_425_450 (by omega) (by omega)
  by_cases h18 : m < 475
  · exact checkRange_sound notins_chk_450_475 (by omega) (by omega)
  exact checkRange_sound notins_chk_475_500 (by omega) (by omega)

private theorem not_prime_of_dvd_wit {n d : ℕ} (hd1 : 1 < d) (hd2 : d < n) (hmod : n % d = 0) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private theorem mem_S_iff_le_499 {m : ℕ} (hm : m < 500) :
    m ∈ OMA.S_oeis_a234569.S ↔ isInS499 m = true := by
  constructor
  · intro hmem
    by_contra hnot
    have hfalse : isInS499 m = false := Bool.eq_false_iff.mpr hnot
    have hchk := checkNotInS_all hm
    simp only [notInSProp, hfalse, Bool.false_eq_true, ite_false] at hchk
    by_cases hm2 : m < 2
    · have hp : m.Prime := hmem.1
      have := hp.two_le
      omega
    · simp only [hm2, ite_false] at hchk
      by_cases hd_m : 1 < triGet compTbl m ∧ triGet compTbl m < m ∧ m % triGet compTbl m = 0
      · exact not_prime_of_dvd_wit hd_m.1 hd_m.2.1 hd_m.2.2 hmem.1
      · simp only [hd_m, ite_false] at hchk
        by_cases hm_eq2 : m = 2
        · subst hm_eq2
          have hp1 : OMA.S_oeis_a234569.P 1 = 1 := by
            rw [partition_card_eq_pTbl 1 (by decide)]
            rfl
          have hpr1 : (OMA.S_oeis_a234569.P 1).Prime := hmem.2
          rw [hp1] at hpr1
          exact Nat.not_prime_one hpr1
        · simp only [hm_eq2, ite_false, decide_eq_true_eq] at hchk
          have hpv : OMA.S_oeis_a234569.P (m - 1) = triGet pTbl (m - 1) :=
            partition_card_eq_pTbl (m - 1) (by omega)
          exact not_prime_of_dvd_wit hchk.1 hchk.2.1 hchk.2.2 (hpv ▸ hmem.2)
  · intro hin
    simp only [isInS499, decide_eq_true_eq] at hin
    rcases hin with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      rw [partition_card_eq_pTbl 2 (by decide)]
      have hv : triGet pTbl 2 = 2 := rfl
      rw [hv]
      norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [partition_card_eq_pTbl 4 (by decide)]
      have hv : triGet pTbl 4 = 5 := rfl
      rw [hv]
      norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [partition_card_eq_pTbl 6 (by decide)]
      have hv : triGet pTbl 6 = 11 := rfl
      rw [hv]
      norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [partition_card_eq_pTbl 36 (by decide)]
      have hv : triGet pTbl 36 = 17977 := rfl
      rw [hv]
      norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [partition_card_eq_pTbl 366 (by decide)]
      have hv : triGet pTbl 366 = 790738119649411319 := rfl
      rw [hv]
      exact prime_790738119649411319
    · refine ⟨by norm_num, ?_⟩
      rw [partition_card_eq_pTbl 498 (by decide)]
      have hv : triGet pTbl 498 = 2058791472042884901563 := rfl
      rw [hv]
      exact prime_2058791472042884901563

private def inSBit (i : ℕ) : ℕ :=
  if isInS499 i then 1 else 0

private theorem count_S_eq [DecidablePred (· ∈ OMA.S_oeis_a234569.S)] :
    ∀ n : ℕ, n ≤ 500 →
      Nat.count (· ∈ OMA.S_oeis_a234569.S) n = ∑ i ∈ Finset.range n, inSBit i
  | 0, _ => by simp [Nat.count_zero]
  | n + 1, hn => by
      rw [Nat.count_succ, Finset.sum_range_succ, count_S_eq n (by omega)]
      congr 1
      dsimp only [inSBit]
      by_cases h : n ∈ OMA.S_oeis_a234569.S
      · have hb : isInS499 n = true := (mem_S_iff_le_499 (by omega)).mp h
        simp only [h, hb, ite_true]
      · have hb : isInS499 n = false := Bool.eq_false_iff.mpr (fun ht => h ((mem_S_iff_le_499 (by omega)).mpr ht))
        simp only [h, hb, Bool.false_eq_true, ite_false]

private theorem a5_eq : OMA.S_oeis_a234569.a 5 = 367 := by
  classical
  have hmem : 367 ∈ OMA.S_oeis_a234569.S := (mem_S_iff_le_499 (by decide)).mpr (by decide)
  have hcnt : Nat.count (· ∈ OMA.S_oeis_a234569.S) 367 = 4 := by
    rw [count_S_eq 367 (by decide), ← sumFast_eq]
    rfl
  have hnth : Nat.nth (· ∈ OMA.S_oeis_a234569.S) (Nat.count (· ∈ OMA.S_oeis_a234569.S) 367) = 367 :=
    Nat.nth_count hmem
  rw [hcnt] at hnth
  change Nat.nth (· ∈ OMA.S_oeis_a234569.S) 4 = 367
  exact hnth

private theorem a6_eq : OMA.S_oeis_a234569.a 6 = 499 := by
  classical
  have hmem : 499 ∈ OMA.S_oeis_a234569.S := (mem_S_iff_le_499 (by decide)).mpr (by decide)
  have hcnt : Nat.count (· ∈ OMA.S_oeis_a234569.S) 499 = 5 := by
    rw [count_S_eq 499 (by decide), ← sumFast_eq]
    rfl
  have hnth : Nat.nth (· ∈ OMA.S_oeis_a234569.S) (Nat.count (· ∈ OMA.S_oeis_a234569.S) 499) = 499 :=
    Nat.nth_count hmem
  rw [hcnt] at hnth
  change Nat.nth (· ∈ OMA.S_oeis_a234569.S) 5 = 499
  exact hnth

end OMA.Proof_oeis_a234569_R1_H1

theorem OMA.solution : OMA.R_oeis_a234569_R1.H1 :=
  ⟨OMA.Proof_oeis_a234569_R1_H1.a5_eq, OMA.Proof_oeis_a234569_R1_H1.a6_eq⟩
