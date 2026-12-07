import OMAStatements.S_oeis_a241151
import Mathlib

open OMA.S_oeis_a241151 Multiset

namespace A241151Proof

lemma rawSplit_iff (P Q : Multiset ℕ) : rawSplit P Q ↔ ∃ x ∈ P, 2 ≤ x ∧ Q = 1 ::ₘ (x - 1) ::ₘ P.erase x :=
  ⟨fun ⟨k, _, hP, hQ⟩ => ⟨k + 2, by simp [hP], by omega, by rw [hQ, hP, erase_cons_head]; simp⟩,
   fun ⟨x, hx, h2, hQ⟩ => ⟨x - 2, P.erase x, by rw [show x - 2 + 2 = x by omega, cons_erase hx], by rw [hQ, show x - 2 + 1 = x - 1 by omega]⟩⟩

def spl {n} (p : Nat.Partition n) (x : ℕ) : Nat.Partition n :=
  if h : x ∈ p.parts ∧ 2 ≤ x then
    ⟨1 ::ₘ (x - 1) ::ₘ p.parts.erase x,
     fun hi => by
       simp only [mem_cons] at hi
       rcases hi with rfl | rfl | hi
       · norm_num
       · omega
       · exact p.parts_pos (mem_of_mem_erase hi),
     by rw [sum_cons, sum_cons]; have := p.parts_sum; have := sum_erase h.1; omega⟩
  else p

def mrg {n} (p : Nat.Partition n) (y : ℕ) : Nat.Partition n :=
  if h : 1 ∈ p.parts ∧ y ∈ p.parts.erase 1 then
    ⟨(y + 1) ::ₘ (p.parts.erase 1).erase y,
     fun hi => by
       simp only [mem_cons] at hi
       rcases hi with rfl | hi
       · omega
       · exact p.parts_pos (mem_of_mem_erase (mem_of_mem_erase hi)),
     by rw [sum_cons]; have := p.parts_sum; have := sum_erase h.1; have := sum_erase h.2; omega⟩
  else p

lemma spl_p {n} (p : Nat.Partition n) {x} (hx : x ∈ p.parts) (h2 : 2 ≤ x) : (spl p x).parts = 1 ::ₘ (x - 1) ::ₘ p.parts.erase x := congrArg Nat.Partition.parts (dif_pos ⟨hx, h2⟩)
lemma mrg_p {n} (p : Nat.Partition n) {y} (h1 : 1 ∈ p.parts) (hy : y ∈ p.parts.erase 1) : (mrg p y).parts = (y + 1) ::ₘ (p.parts.erase 1).erase y := congrArg Nat.Partition.parts (dif_pos ⟨h1, hy⟩)

def Ss {n} (p : Nat.Partition n) := p.parts.toFinset.filter (2 ≤ ·)
def Sm {n} (p : Nat.Partition n) := if 1 ∈ p.parts then (p.parts.erase 1).toFinset else ∅
def NF {n} (p : Nat.Partition n) := (Ss p).image (spl p) ∪ (Sm p).image (mrg p)
def T s := riordanStart s + s
def val s j := if j = 0 then s else if j = 1 then 2 * s else 2 * s + 1

lemma T_s s : T (s + 1) = T s + s + 2 := by simp only [T, riordanStart]; ring

lemma deg_eq {n} (p : Nat.Partition n) : graphDegree p = val (Ss p).card (count 1 p.parts) := by
  classical
  have adj (q : Nat.Partition n) : (partitionGraph n).Adj p q ↔ (∃ x ∈ p.parts, 2 ≤ x ∧ q = spl p x) ∨ (1 ∈ p.parts ∧ ∃ y ∈ p.parts.erase 1, q = mrg p y) := by
    show rawSplit p.parts q.parts ∨ rawSplit q.parts p.parts ↔ _; rw [rawSplit_iff, rawSplit_iff]
    refine or_congr ⟨fun ⟨x, hx, h2, hq⟩ => ⟨x, hx, h2, Nat.Partition.ext (by rw [spl_p p hx h2]; exact hq)⟩,
        fun ⟨x, hx, h2, hq⟩ => ⟨x, hx, h2, hq ▸ spl_p p hx h2⟩⟩
      ⟨fun ⟨x, hx, h2, hp⟩ => by
        have h1 : 1 ∈ p.parts := by rw [hp]; simp
        have he1 : p.parts.erase 1 = (x - 1) ::ₘ q.parts.erase x := by rw [hp, erase_cons_head]
        have hy : x - 1 ∈ p.parts.erase 1 := by rw [he1]; simp
        exact ⟨h1, x - 1, hy, Nat.Partition.ext (by rw [mrg_p p h1 hy, he1, erase_cons_head, show x - 1 + 1 = x by omega, cons_erase hx])⟩,
       fun ⟨h1, y, hy, hq⟩ => ⟨y + 1, by rw [hq, mrg_p p h1 hy]; simp, by have := p.parts_pos (mem_of_mem_erase hy); omega, by
        rw [hq, mrg_p p h1 hy, erase_cons_head, Nat.add_sub_cancel, cons_erase hy, cons_erase h1]⟩⟩
  have mNF q : q ∈ NF p ↔ (partitionGraph n).Adj p q := by
    rw [adj]; by_cases h1 : 1 ∈ p.parts
    · simp only [NF, Ss, Sm, if_pos h1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, mem_toFinset]
      exact ⟨fun h => h.elim (fun ⟨x, ⟨hx, h2⟩, e⟩ => .inl ⟨x, hx, h2, e.symm⟩) fun ⟨y, hy, e⟩ => .inr ⟨h1, y, hy, e.symm⟩,
        fun h => h.elim (fun ⟨x, hx, h2, e⟩ => .inl ⟨x, ⟨hx, h2⟩, e.symm⟩) fun ⟨_, y, hy, e⟩ => .inr ⟨y, hy, e.symm⟩⟩
    · simp only [NF, Ss, Sm, if_neg h1, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_filter, mem_toFinset]
      exact ⟨fun ⟨x, ⟨hx, h2⟩, e⟩ => .inl ⟨x, hx, h2, e.symm⟩, fun h => h.elim (fun ⟨x, hx, h2, e⟩ => ⟨x, ⟨hx, h2⟩, e.symm⟩) fun ⟨h', _⟩ => (h1 h').elim⟩
  have hdeg : graphDegree p = (NF p).card := by
    unfold graphDegree
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      show (partitionGraph n).neighborSet p = ↑(NF p) by ext q; simp [mNF], Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have sinj : Set.InjOn (spl p) (Ss p) := fun x hx x' hx' h => by
    simp only [Ss, Finset.coe_filter, mem_toFinset, Set.mem_setOf_eq] at hx hx'
    have h' := congrArg Nat.Partition.parts h; rw [spl_p p hx.1 hx.2, spl_p p hx'.1 hx'.2, cons_inj_right] at h'
    by_contra hne; have hc := congrArg (count x) h'
    rw [count_cons, count_cons, count_erase_self, count_erase_of_ne hne] at hc; have := count_pos.2 hx.1; split_ifs at hc <;> omega
  have minj : Set.InjOn (mrg p) (Sm p) := fun y hy y' hy' h => by
    by_cases h1 : 1 ∈ p.parts
    · simp only [Sm, if_pos h1, Finset.mem_coe, mem_toFinset] at hy hy'
      have h' := congrArg Nat.Partition.parts h; rw [mrg_p p h1 hy, mrg_p p h1 hy'] at h'
      by_contra hne; have hc := congrArg (count y) h'
      rw [count_cons, count_cons, count_erase_self, count_erase_of_ne hne] at hc; have := count_pos.2 hy; split_ifs at hc <;> omega
    · simp [Sm, if_neg h1] at hy
  have disj : Disjoint ((Ss p).image (spl p)) ((Sm p).image (mrg p)) := Finset.disjoint_left.2 fun _ hq hq' => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq; obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hq'
    simp only [Ss, Finset.mem_filter, mem_toFinset] at hx
    by_cases h1 : 1 ∈ p.parts
    · simp only [Sm, if_pos h1, mem_toFinset] at hy
      have hc : (mrg p y).parts.card = (spl p x).parts.card := by rw [he]
      rw [mrg_p p h1 hy, spl_p p hx.1 hx.2] at hc
      simp only [card_cons, card_erase_of_mem hy, card_erase_of_mem h1, card_erase_of_mem hx.1, Nat.pred_eq_sub_one] at hc
      have := card_pos_iff_exists_mem.2 ⟨1, h1⟩; omega
    · simp [Sm, if_neg h1] at hy
  rw [hdeg, NF, Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn sinj, Finset.card_image_of_injOn minj, val]
  by_cases h1 : 1 ∈ p.parts
  · have hset : Sm p = if 2 ≤ count 1 p.parts then insert 1 (Ss p) else Ss p := by
      ext z; simp only [Sm, if_pos (count_pos.2 h1), mem_toFinset, ← count_pos]
      by_cases hz1 : z = 1
      · subst hz1; rw [count_erase_self]; split_ifs <;> simp [Ss] <;> omega
      · rw [count_erase_of_ne hz1, count_pos]
        have hp : z ∈ p.parts → 1 ≤ z := fun h => p.parts_pos h
        split_ifs <;> simp only [Finset.mem_insert, hz1, false_or, Ss, Finset.mem_filter, mem_toFinset] <;>
          exact ⟨fun h => ⟨h, by have := hp h; omega⟩, (·.1)⟩
    have hc := count_pos.2 h1
    rw [hset]; split_ifs <;> simp_all [Ss] <;> omega
  · simp [Sm, if_neg h1, count_eq_zero.2 h1]

lemma T_le_sum (A : Finset ℕ) (hA : ∀ x ∈ A, 2 ≤ x) : T A.card ≤ A.sum id := by
  induction A using Finset.induction_on_max with
  | empty => simp [T, riordanStart]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, T_s]
    have h2 : ∀ x ∈ s, 2 ≤ x := fun x hx => hA x (Finset.mem_insert_of_mem hx)
    have hcard := Finset.card_le_card (show s ⊆ Finset.Ico 2 a from fun x hx => Finset.mem_Ico.2 ⟨h2 x hx, hlt x hx⟩)
    rw [Nat.card_Ico] at hcard; have := ih h2; have := hA a (Finset.mem_insert_self ..); simp only [id] at *; omega

lemma stats_bd {n} (p : Nat.Partition n) : count 1 p.parts + T (Ss p).card ≤ n := by
  have hsum := Finset.sum_multiset_count p.parts
  rw [← Finset.sum_filter_add_sum_filter_not p.parts.toFinset (2 ≤ ·)] at hsum
  have hone : ∑ m ∈ p.parts.toFinset.filter (¬ 2 ≤ ·), p.parts.count m • m = count 1 p.parts := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b hb hb1; simp only [Finset.mem_filter, mem_toFinset] at hb; have := p.parts_pos hb.1; omega
    · intro h; simp only [Finset.mem_filter, mem_toFinset, not_and, not_le] at h
      by_cases h1 : 1 ∈ p.parts
      · have := h h1; omega
      · simp [count_eq_zero.2 h1]
  have hbig : (Ss p).sum id ≤ ∑ m ∈ p.parts.toFinset.filter (2 ≤ ·), p.parts.count m • m :=
    Finset.sum_le_sum fun m hm => by simp only [Ss, Finset.mem_filter, mem_toFinset] at hm; have := count_pos.2 hm.1; simp only [id, smul_eq_mul]; nlinarith
  have := T_le_sum (Ss p) fun _ hx => (Finset.mem_filter.1 hx).2; have := p.parts_sum
  rw [hone] at hsum; simp only [Ss] at *; omega

def A1 n := (Finset.Icc 1 n).filter fun t => T t + 1 ≤ n
def A2 n := (Finset.range (n + 1)).filter fun t => T t + 2 ≤ n
def E n := (A1 n).image (2 * ·) ∪ (A2 n).image (2 * · + 1)

lemma range_eq n (hn : 2 ≤ n) : Set.range (@graphDegree n) = ↑(E n) := by
  have T_add t d : T t + d * (t + 2) ≤ T (t + d) := by
    induction d with | zero => simp | succ d ih => rw [show t + (d + 1) = (t + d) + 1 by ring, T_s]; nlinarith
  have smr m : ((Multiset.range m).map (· + 2)).sum = T m := by
    induction m with | zero => rfl | succ m ih => rw [Multiset.range_succ, map_cons, sum_cons, ih, T_s]; ring
  have bld s j (hs : 1 ≤ s) (h : j + T s ≤ n) : ∃ p : Nat.Partition n, (Ss p).card = s ∧ count 1 p.parts = j := by
    have hT : T s = T (s - 1) + (s - 1) + 2 := by rw [← T_s, Nat.sub_add_cancel hs]
    let p : Nat.Partition n :=
      ⟨replicate j 1 + (Multiset.range (s - 1)).map (· + 2) + {n - j - T (s - 1)},
       fun hi => by simp only [mem_add, mem_replicate, mem_map, mem_range, mem_singleton] at hi; rcases hi with (⟨_, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;> omega,
       by simp only [sum_add, sum_replicate, smul_eq_mul, mul_one, smr, sum_singleton]; omega⟩
    refine ⟨p, ?_, ?_⟩
    · have hset : Ss p = insert (n - j - T (s - 1)) ((Finset.range (s - 1)).image (· + 2)) := by
        ext z; simp only [Ss, p, Finset.mem_filter, mem_toFinset, mem_add, mem_replicate, mem_map, mem_range, mem_singleton, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h', h2⟩ => h'.elim (fun h'' => h''.elim (fun ⟨_, e⟩ => by omega) .inr) (.inl ·),
          fun h' => h'.elim (fun e => ⟨.inr e, by omega⟩) fun ⟨a, ha, e⟩ => ⟨.inl (.inr ⟨a, ha, e⟩), by omega⟩⟩
      rw [hset, Finset.card_insert_of_notMem (by simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]; intro _ _ _; omega),
        Finset.card_image_of_injective _ (add_left_injective 2), Finset.card_range]; omega
    · simp only [p, count_add, count_replicate_self, count_singleton, count_eq_zero.2 (by simp : 1 ∉ (Multiset.range (s - 1)).map (· + 2))]; split_ifs <;> omega
  ext v; simp only [Set.mem_range, Finset.mem_coe, E, Finset.mem_union, Finset.mem_image, A1, A2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨p, rfl⟩; rw [deg_eq]; have hb := stats_bd p; set s := (Ss p).card; set j := count 1 p.parts
    have hz : s = 0 → j = n := fun h0 => by
      have hall : ∀ m ∈ p.parts, m = 1 := fun m hm => by
        have := p.parts_pos hm; by_contra hne
        have hm' : m ∈ Ss p := Finset.mem_filter.2 ⟨mem_toFinset.2 hm, by omega⟩
        rw [Finset.card_eq_zero.1 h0] at hm'; simp at hm'
      have hr := eq_replicate_of_mem hall; have hs := p.parts_sum
      rw [hr, sum_replicate, smul_eq_mul, mul_one] at hs; dsimp [j]; rw [hr, count_replicate_self]; exact hs
    have hTs : s ≤ T s := by simp only [T]; omega
    simp only [val]; split_ifs with h0 h1
    · have hs1 : 1 ≤ s := by by_contra hc; have := hz (by omega); omega
      obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' s
      · left; refine ⟨t, ⟨⟨by omega, by simp only [T] at *; omega⟩, ?_⟩, by omega⟩
        have := T_add t t; rw [show t + t = s by omega] at this; nlinarith
      · right; refine ⟨t, ⟨by simp only [T] at *; omega, ?_⟩, by omega⟩
        have := T_add t (t + 1); rw [show t + (t + 1) = s by omega] at this; nlinarith
    · have hs1 : 1 ≤ s := by by_contra hc; have := hz (by omega); omega
      exact .inl ⟨s, ⟨⟨hs1, by omega⟩, by omega⟩, rfl⟩
    · exact .inr ⟨s, ⟨by omega, by omega⟩, rfl⟩
  · rintro (⟨t, ⟨⟨ht1, _⟩, hT⟩, rfl⟩ | ⟨t, ⟨_, hT⟩, rfl⟩)
    · obtain ⟨p, hp1, hp2⟩ := bld t 1 ht1 (by omega); exact ⟨p, by rw [deg_eq, hp1, hp2]; simp [val]⟩
    · by_cases ht : t = 0
      · subst ht
        let ones : Nat.Partition n := ⟨replicate n 1, fun hi => by rw [mem_replicate] at hi; omega, by simp⟩
        have hs : (Ss ones).card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun _ hz => by simp only [Ss, ones, Finset.mem_filter, mem_toFinset, mem_replicate] at hz; omega)
        exact ⟨ones, by rw [deg_eq, hs]; simp only [ones, count_replicate_self, val]; split_ifs <;> omega⟩
      · obtain ⟨p, hp1, hp2⟩ := bld t 2 (by omega) (by omega); exact ⟨p, by rw [deg_eq, hp1, hp2]; simp [val]⟩

end A241151Proof

open A241151Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a241151.main := fun n hn => by
  rw [range_eq n hn, Set.ncard_coe_finset, E, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1; obtain ⟨_, _, hb⟩ := Finset.mem_image.1 h2; omega),
    Finset.card_image_of_injective _ fun _ _ h => by omega, Finset.card_image_of_injective _ fun _ _ h => by omega]
  have hr r (hr' : r ∈ Finset.Icc 1 n) : riordanRow n r = (if T r + 1 ≤ n then 1 else 0) + (if T r + 2 ≤ n then 1 else 0) := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by simp only [Finset.mem_Icc] at hr'; omega⟩
    rw [riordanRow, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero fun c hc => by rw [Finset.mem_range] at hc; rw [show riordanEntry (m + 1) c = 0 by rw [riordanEntry, if_neg]; omega]; simp,
      zero_add, show riordanEntry (m + 1) m = 1 by rw [riordanEntry, if_pos (by omega)],
      show riordanEntry (m + 1) (m + 1) = 1 by rw [riordanEntry, if_pos (by omega)],
      show riordanStart (m + 1) + m + 2 = T (m + 1) + 1 by simp only [T]; omega,
      show riordanStart (m + 1) + (m + 1) + 2 = T (m + 1) + 2 by simp only [T]]
  rw [riordanPartialSum, show riordanRow n 0 = 1 by simp [riordanRow, riordanStart, riordanEntry]; omega,
    Finset.sum_congr rfl hr, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have hA2 : A2 n = insert 0 ((Finset.Icc 1 n).filter fun t => T t + 2 ≤ n) := by
    ext t; simp only [A2, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => if ht : t = 0 then .inl ht else .inr ⟨⟨by omega, by omega⟩, h2⟩,
      fun h => h.elim (fun e => ⟨by omega, by simp [e, T, riordanStart]; omega⟩) fun ⟨⟨_, _⟩, h2⟩ => ⟨by omega, h2⟩⟩
  rw [hA2, Finset.card_insert_of_notMem (by simp)]; simp only [A1, Nat.cast_id]; ring
