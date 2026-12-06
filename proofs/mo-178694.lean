import OMAStatements.S_mo_178694
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Bounds

namespace OMA.S_mo_178694
open Multiset

theorem mem_configurations (C : ℕ) : ∀ (n : ℕ) (k : Multiset ℕ),
    k ∈ configurations n C ↔ card k = n ∧ ∀ a ∈ k, a ≤ C
  | 0, k => by
    simp only [configurations, Finset.mem_singleton, Multiset.card_eq_zero]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | n+1, k => by
    simp only [configurations, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      mem_configurations C n]
    constructor
    · rintro ⟨a, ha, k', ⟨hc, hk⟩, rfl⟩
      refine ⟨by simp [hc], ?_⟩
      intro b hb
      rcases Multiset.mem_cons.1 hb with rfl | hb
      · omega
      · exact hk b hb
    · rintro ⟨hc, hk⟩
      obtain ⟨a, k', rfl⟩ : ∃ a k', k = a ::ₘ k' := by
        rcases Multiset.empty_or_exists_mem k with h | ⟨a, ha⟩
        · subst h; simp at hc
        · exact ⟨a, k.erase a, (Multiset.cons_erase ha).symm⟩
      refine ⟨a, by have := hk a (by simp); omega, k', ⟨by simpa using hc, fun b hb => hk b (by simp [hb])⟩, rfl⟩

theorem mem_states (N C B : ℕ) (s : Multiset ℕ) :
    s ∈ states N C B ↔ card s = N+1 ∧ (∀ a ∈ s, a ≤ C) ∧ s.sum = B := by
  simp [states, mem_configurations, and_assoc]

theorem sort_decomp (s : Multiset ℕ) (hs : s ≠ 0) :
    s = minimum s ::ₘ (donors s : Multiset ℕ) ∧ ∀ a ∈ s, minimum s ≤ a := by
  have h1 : ((s.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = s := Multiset.sort_eq _ _
  have h2 := Multiset.pairwise_sort s (· ≤ ·)
  unfold minimum donors
  generalize s.sort (· ≤ ·) = l at h1 h2
  subst h1
  cases l with
  | nil => simp at hs
  | cons x l =>
    simp only [List.headD_cons, List.tail_cons, Multiset.cons_coe, true_and]
    intro a ha
    simp only [Multiset.mem_coe, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_rfl
    · exact List.rel_of_pairwise_cons h2 ha

theorem ways_pos : ∀ (l : List ℕ) (k : Multiset ℕ),
    Multiset.Rel (fun a j => j ≤ a) (l : Multiset ℕ) k → 0 < ways l k
  | [], k, h => by
    have h' : Multiset.Rel (fun a j : ℕ => j ≤ a) 0 k := by simpa using h
    have : k = 0 := Multiset.rel_zero_left.1 h'
    subst this; simp [ways]
  | a :: as, k, h => by
    rw [← Multiset.cons_coe] at h
    obtain ⟨j, k', hj, hrel, rfl⟩ := Multiset.rel_cons_left.1 h
    have ih := ways_pos as k' hrel
    simp only [ways]
    have hmem : j ∈ Finset.range (a+1) := Finset.mem_range.2 (by omega)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => if i ∈ j ::ₘ k' then
      a.choose i * ways as ((j ::ₘ k').erase i) else 0) (fun _ _ => Nat.zero_le _) hmem)
    simp only [Multiset.mem_cons_self, if_true, Multiset.erase_cons_head]
    exact Nat.mul_pos (Nat.choose_pos hj) ih

def T (C n R : ℕ) : Finset (Multiset ℕ) := (configurations n C).filter (fun k => k.sum = R)

theorem mem_T (C n R : ℕ) (k : Multiset ℕ) :
    k ∈ T C n R ↔ card k = n ∧ (∀ a ∈ k, a ≤ C) ∧ k.sum = R := by
  simp [T, mem_configurations, and_assoc]

theorem T_filter (C n R j : ℕ) (hjC : j ≤ C) (hjR : j ≤ R) :
    (T C (n+1) R).filter (fun k => j ∈ k) = (T C n (R-j)).image (j ::ₘ ·) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_image, mem_T]
  constructor
  · rintro ⟨⟨hc, hb, hs⟩, hj⟩
    refine ⟨k.erase j, ⟨?_, fun a ha => hb a (Multiset.mem_of_mem_erase ha), ?_⟩,
      Multiset.cons_erase hj⟩
    · rw [Multiset.card_erase_of_mem hj, hc]; rfl
    · have := Multiset.sum_erase hj  -- j + (k.erase j).sum = k.sum ?
      omega
  · rintro ⟨k', ⟨hc, hb, hs⟩, rfl⟩
    refine ⟨⟨by simp [hc], ?_, by simp [hs]; omega⟩, by simp⟩
    intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact hjC
    · exact hb a ha

theorem sum_ways (C : ℕ) : ∀ (d : List ℕ), (∀ a ∈ d, a ≤ C) → ∀ R,
    ∑ k ∈ T C d.length R, ways d k = d.sum.choose R
  | [], _, R => by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · have : T C 0 0 = {0} := by
        ext k; simp [mem_T]; intro h; simp [h]
      simp [this, ways]
    · have : T C 0 R = ∅ := by
        ext k; simp [mem_T]; intro h; simp [h]; omega
      simp [this, Nat.choose_eq_zero_of_lt hR]
  | a :: as, hd, R => by
    have haC : a ≤ C := hd a (by simp)
    have ih := sum_ways C as (fun b hb => hd b (by simp [hb]))
    simp only [ways, List.length_cons, List.sum_cons]
    rw [Finset.sum_comm]
    have key : ∀ j ∈ Finset.range (a+1), (∑ k ∈ T C (as.length+1) R,
        (if j ∈ k then a.choose j * ways as (k.erase j) else 0)) =
        if j ≤ R then a.choose j * as.sum.choose (R-j) else 0 := by
      intro j hj
      have hjC : j ≤ C := by simp at hj; omega
      split_ifs with hjR
      · rw [← Finset.sum_filter, T_filter C _ R j hjC hjR, Finset.sum_image
          (fun x _ y _ h => Multiset.cons_inj_right j |>.1 h)]
        simp only [Multiset.erase_cons_head]
        rw [← Finset.mul_sum, ih]
      · apply Finset.sum_eq_zero
        intro k hk
        rw [mem_T] at hk
        rw [if_neg]
        intro hjk
        have := Multiset.le_sum_of_mem hjk
        omega
    rw [Finset.sum_congr rfl key, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have e1 : ∑ j ∈ Finset.range (a+1), (if j ≤ R then a.choose j * as.sum.choose (R-j) else 0)
        = ∑ j ∈ Finset.range (a+R+1), (if j ≤ R then a.choose j * as.sum.choose (R-j) else 0) := by
      apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
      intro j _ hj
      simp at hj
      simp [Nat.choose_eq_zero_of_lt (show a < j by omega)]
    have e2 : ∑ j ∈ Finset.range (R.succ), a.choose j * as.sum.choose (R-j)
        = ∑ j ∈ Finset.range (a+R+1), (if j ≤ R then a.choose j * as.sum.choose (R-j) else 0) := by
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (show R.succ ≤ a+R+1 by omega))]
      · apply Finset.sum_congr rfl
        intro j hj; simp at hj; simp [show j ≤ R by omega]
      · intro j _ hj
        simp at hj
        simp [show ¬ j ≤ R by omega]
    rw [e1, ← e2]

theorem state_facts {N C B : ℕ} (s : State N C B) :
    card s.val = N+1 ∧ (∀ a ∈ s.val, a ≤ C) ∧ s.val.sum = B := (mem_states N C B s.val).1 s.2

theorem donors_facts {N C B : ℕ} (s : State N C B) :
    s.val = minimum s.val ::ₘ (donors s.val : Multiset ℕ) ∧ (∀ a ∈ s.val, minimum s.val ≤ a) ∧
    (donors s.val).length = N ∧ (∀ a ∈ donors s.val, a ≤ C) ∧
    minimum s.val + (donors s.val).sum = B ∧ minimum s.val ≤ C := by
  obtain ⟨hc, hb, hs⟩ := state_facts s
  have hne : s.val ≠ 0 := by intro h; rw [h] at hc; simp at hc
  obtain ⟨h1, h2⟩ := sort_decomp s.val hne
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · have := congrArg Multiset.card h1
    rw [hc] at this; simp at this; omega
  · intro a ha; exact hb a (by rw [h1]; simp [ha])
  · have := congrArg Multiset.sum h1
    rw [hs] at this; simp at this; omega
  · have := Multiset.mem_cons_self (minimum s.val) (donors s.val : Multiset ℕ)
    rw [← h1] at this
    exact hb _ this

theorem total_eq {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) :
    total s = (B - minimum s.val).choose (B - C) := by
  obtain ⟨-, -, hlen, hdC, hsum, -⟩ := donors_facts s
  unfold total weight
  rw [Finset.sum_coe_sort (states N C B) (fun t => if C ∈ t then ways (donors s.val) (t.erase C) else 0)]
  change (∑ t ∈ T C (N+1) B, _) = _
  rw [← Finset.sum_filter, T_filter C N B C le_rfl hCB, Finset.sum_image
    (fun x _ y _ h => Multiset.cons_inj_right C |>.1 h)]
  simp only [Multiset.erase_cons_head]
  have := sum_ways C (donors s.val) hdC (B-C)
  rw [hlen] at this
  rw [this]
  congr 1; omega

theorem removal : ∀ (E : Multiset ℕ) (R : ℕ), R ≤ E.sum →
    ∃ E', Multiset.Rel (fun a j => j ≤ a) E E' ∧ E'.sum + R = E.sum := by
  intro E
  induction E using Multiset.induction_on with
  | empty => intro R hR; exact ⟨0, Multiset.Rel.zero, by simp at hR ⊢; omega⟩
  | cons a E ih =>
    intro R hR
    simp only [Multiset.sum_cons] at hR
    obtain ⟨E', h1, h2⟩ := ih (min R E.sum) (min_le_right _ _)
    refine ⟨(a - (R - min R E.sum)) ::ₘ E', Multiset.Rel.cons (by omega) h1, ?_⟩
    simp only [Multiset.sum_cons]
    omega

theorem rel_bound (D k : Multiset ℕ) (C : ℕ) (h : Multiset.Rel (fun a j => j ≤ a) D k)
    (hD : ∀ a ∈ D, a ≤ C) : ∀ j ∈ k, j ≤ C := by
  intro j hj
  have h' : Multiset.Rel (flip (fun a j : ℕ => j ≤ a)) k D := Multiset.rel_flip.2 h
  obtain ⟨b, hb, hjb⟩ := Multiset.exists_mem_of_rel_of_mem h' hj
  exact le_trans hjb (hD b hb)

theorem decomp {N C B : ℕ} (hC : 0 < C) (hBN : B ≤ N*C) (s : State N C B) :
    minimum s.val < C ∧
    count C s.val = count C (donors s.val : Multiset ℕ) ∧
    (donors s.val : Multiset ℕ) = replicate (count C (donors s.val : Multiset ℕ)) C +
      (donors s.val : Multiset ℕ).filter (· ≠ C) ∧
    count C (donors s.val : Multiset ℕ) * C + ((donors s.val : Multiset ℕ).filter (· ≠ C)).sum
      + minimum s.val = B := by
  obtain ⟨h1, h2, hlen, hdC, hsum, hxC⟩ := donors_facts s
  obtain ⟨hc, hb, hs⟩ := state_facts s
  have hx : minimum s.val < C := by
    by_contra hcon
    have := Multiset.card_nsmul_le_sum (s := s.val) (a := minimum s.val) h2
    rw [hc, hs, smul_eq_mul] at this
    have : (N+1) * C ≤ B := le_trans (Nat.mul_le_mul_left _ (by omega)) this
    nlinarith
  have hD : (donors s.val : Multiset ℕ) = replicate (count C (donors s.val : Multiset ℕ)) C +
      (donors s.val : Multiset ℕ).filter (· ≠ C) := by
    rw [← Multiset.filter_eq', Multiset.filter_add_not]
  refine ⟨hx, ?_, hD, ?_⟩
  · conv_lhs => rw [h1]
    rw [Multiset.count_cons_of_ne (by omega)]
  · have := congrArg Multiset.sum hD
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_coe] at this
    omega

theorem count_le {N C B : ℕ} (hC : 0 < C) (hBN : B ≤ N*C) (s : State N C B) :
    count C s.val ≤ B / C := by
  obtain ⟨-, e1, -, e3⟩ := decomp hC hBN s
  rw [Nat.le_div_iff_mul_le hC, e1]
  omega

theorem stepA {N C B : ℕ} (hC : 0 < C) (hBN : B ≤ N*C) (s : State N C B)
    (hF : (count C s.val + 1) * C ≤ B) :
    ∃ t : State N C B, 0 < weight s t ∧ count C s.val + 1 ≤ count C t.val := by
  obtain ⟨hx, e1, e2, e3⟩ := decomp hC hBN s
  obtain ⟨-, -, hlen, hdC, hsum, -⟩ := donors_facts s
  set D : Multiset ℕ := (donors s.val : Multiset ℕ) with hDdef
  set F := count C D
  set E := D.filter (· ≠ C)
  rw [e1] at hF
  obtain ⟨E', hrel, hsE⟩ := removal E (C - minimum s.val) (by
    have : F * C + C ≤ B := by nlinarith
    omega)
  have hEC : ∀ a ∈ E, a ≤ C := fun a ha => hdC a (Multiset.mem_filter.1 ha).1
  have hE'C := rel_bound E E' C hrel hEC
  have hcardE : card E' = card E := (Multiset.card_eq_card_of_rel hrel).symm
  have hcardD : card D = N := by rw [hDdef, Multiset.coe_card, hlen]
  have hcard2 : card D = F + card E := by
    conv_lhs => rw [e2]
    simp
  let tv : Multiset ℕ := C ::ₘ (replicate F C + E')
  have htv : tv ∈ states N C B := by
    rw [mem_states]
    refine ⟨?_, ?_, ?_⟩
    · simp [tv]; omega
    · intro a ha
      simp only [tv, Multiset.mem_cons, Multiset.mem_add] at ha
      rcases ha with rfl | ha | ha
      · exact le_rfl
      · rw [Multiset.eq_of_mem_replicate ha]
      · exact hE'C a ha
    · simp only [tv, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      omega
  refine ⟨⟨tv, htv⟩, ?_, ?_⟩
  · unfold weight
    simp only [tv, Multiset.mem_cons_self, if_true, Multiset.erase_cons_head]
    apply ways_pos
    rw [← hDdef, e2]
    exact Multiset.Rel.add (Multiset.rel_refl_of_refl_on fun _ _ => le_rfl) hrel
  · simp only [tv, Multiset.count_cons_self, Multiset.count_add, Multiset.count_replicate_self]
    omega

theorem packed_eq (N C B : ℕ) (hq : 1 ≤ B / C) :
    packed N C B = C ::ₘ (replicate (B/C - 1) C + (B%C ::ₘ replicate (N - B/C) 0)) := by
  unfold packed
  have : replicate (B/C) C = C ::ₘ replicate (B/C-1) C := by
    rw [← Multiset.replicate_succ]; congr 1; omega
  rw [this, Multiset.cons_add]

theorem packed_mem (N C B : ℕ) (hC : 0 < C) (hBN : B ≤ N*C) :
    packed N C B ∈ states N C B := by
  have hq : B / C ≤ N := Nat.div_le_of_le_mul (by linarith [mul_comm N C])
  rw [mem_states]
  refine ⟨?_, ?_, ?_⟩
  · simp [packed]; omega
  · intro a ha
    simp only [packed, Multiset.mem_add, Multiset.mem_cons] at ha
    rcases ha with ha | rfl | ha
    · rw [Multiset.eq_of_mem_replicate ha]
    · exact (Nat.mod_lt _ hC).le
    · rw [Multiset.eq_of_mem_replicate ha]; omega
  · simp only [packed, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    have := Nat.div_add_mod B C
    rw [mul_comm] at this
    omega

theorem stepB {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hBN : B ≤ N*C) (s : State N C B)
    (hF : B / C ≤ count C s.val) (a : State N C B) (ha : a.val = packed N C B) :
    0 < weight s a := by
  obtain ⟨hx, e1, e2, e3⟩ := decomp hC hBN s
  obtain ⟨-, -, hlen, hdC, hsum, -⟩ := donors_facts s
  have hF' := count_le hC hBN s
  have hq : 1 ≤ B / C := (Nat.one_le_div_iff hC).2 hCB
  set D : Multiset ℕ := (donors s.val : Multiset ℕ) with hDdef
  set E := D.filter (· ≠ C)
  have hcardD : card D = N := by rw [hDdef, Multiset.coe_card, hlen]
  have hcard2 : card D = count C D + card E := by
    conv_lhs => rw [e2]
    simp
  unfold weight
  rw [ha, packed_eq N C B hq]
  simp only [Multiset.mem_cons_self, if_true, Multiset.erase_cons_head]
  apply ways_pos
  rw [← hDdef, e2, show count C D = (B/C - 1) + 1 by omega, Multiset.replicate_succ,
    Multiset.cons_add, ← Multiset.add_cons]
  refine Multiset.Rel.add (Multiset.rel_refl_of_refl_on fun _ _ => le_rfl)
    (Multiset.Rel.cons (Nat.mod_lt _ hC).le ?_)
  rw [Multiset.rel_replicate_right]
  exact ⟨by omega, fun _ _ => Nat.zero_le _⟩

end OMA.S_mo_178694

namespace OMA.S_mo_178694.UrnMix
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem iter_formula (K : V → V → ℝ) : ∀ (n : ℕ) (g : V → ℝ) (x : V),
    (step K)^[n] g x = ∑ y, power K n x y * g y
  | 0, g, x => by simp [power]
  | n+1, g, x => by
    rw [Function.iterate_succ_apply, iter_formula K n]
    have hp : ∀ z, power K (n+1) x z = ∑ y, power K n x y * K y z := by
      intro z
      unfold power
      rw [Function.iterate_succ_apply, iter_formula K n]
      congr 1; ext y; congr 1
      simp [step]
    simp only [hp, step, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _; ring

variable {K : V → V → ℝ} (hK0 : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y, K x y = 1)
include hK0 hK1
omit [DecidableEq V] in
theorem step_bounds (g : V → ℝ) (lo hi : ℝ) (hg : ∀ y, lo ≤ g y ∧ g y ≤ hi) (x : V) :
    lo ≤ step K g x ∧ step K g x ≤ hi := by
  unfold step
  constructor
  · calc lo = ∑ y, K x y * lo := by rw [← Finset.sum_mul, hK1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y).1 (hK0 x y)
  · calc ∑ y, K x y * g y ≤ ∑ y, K x y * hi :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y).2 (hK0 x y)
      _ = hi := by rw [← Finset.sum_mul, hK1, one_mul]

omit [DecidableEq V] in
theorem iter_bounds (n : ℕ) : ∀ (g : V → ℝ) (lo hi : ℝ), (∀ y, lo ≤ g y ∧ g y ≤ hi) →
    ∀ x, lo ≤ (step K)^[n] g x ∧ (step K)^[n] g x ≤ hi := by
  induction n with
  | zero => intro g lo hi hg x; exact hg x
  | succ n ih =>
    intro g lo hi hg x
    rw [Function.iterate_succ_apply]
    exact ih _ lo hi (step_bounds hK0 hK1 g lo hi hg) x

theorem power_nonneg (n : ℕ) (x y : V) : 0 ≤ power K n x y :=
  (iter_bounds hK0 hK1 n _ 0 1 (fun z => by by_cases h : z = y <;> simp [h]) x).1

theorem power_le_one (n : ℕ) (x y : V) : power K n x y ≤ 1 :=
  (iter_bounds hK0 hK1 n _ 0 1 (fun z => by by_cases h : z = y <;> simp [h]) x).2

omit hK0 in
theorem power_sum (n : ℕ) (x : V) : ∑ y, power K n x y = 1 := by
  have h := iter_formula K n (fun _ => (1:ℝ)) x
  have hfix : (step K)^[n] (fun _ => (1:ℝ)) = fun _ => 1 := by
    apply Function.iterate_fixed
    ext z; simp [step, hK1]
  rw [hfix] at h; simpa using h.symm

theorem contract (a : V) (m : ℕ) (β : ℝ) (hmin : ∀ x, β ≤ power K m x a)
    (g : V → ℝ) (c w : ℝ) (hg : ∀ y, c ≤ g y ∧ g y ≤ c + w) :
    ∃ c', ∀ x, c' ≤ (step K)^[m] g x ∧ (step K)^[m] g x ≤ c' + (1-β)*w := by
  refine ⟨β * g a + (1-β)*c, fun x => ?_⟩
  rw [iter_formula]
  have hs := power_sum hK1 m x
  have hnn := power_nonneg hK0 hK1 m x
  have e1 : ∑ y, power K m x y * g y = c + ∑ y, power K m x y * (g y - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]; ring
  have e2 : ∑ y, power K m x y * g y = (c+w) + ∑ y, power K m x y * (g y - (c+w)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]; ring
  have s1 := Finset.add_sum_erase Finset.univ (fun y => power K m x y * (g y - c)) (Finset.mem_univ a)
  have s2 := Finset.add_sum_erase Finset.univ (fun y => power K m x y * (g y - (c+w)))
    (Finset.mem_univ a)
  have r1 : 0 ≤ ∑ y ∈ Finset.univ.erase a, power K m x y * (g y - c) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hnn y) (by linarith [(hg y).1])
  have r2 : ∑ y ∈ Finset.univ.erase a, power K m x y * (g y - (c+w)) ≤ 0 :=
    Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (hnn y) (by linarith [(hg y).2])
  have ha1 := (hg a).1
  have ha2 := (hg a).2
  have hb := hmin x
  constructor
  · rw [e1, ← s1]
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ g a - c by linarith)]
  · rw [e2, ← s2]
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ (c + w) - g a by linarith)]

theorem band (a : V) (m : ℕ) (β : ℝ) (hmin : ∀ x, β ≤ power K m x a) (t : ℕ) :
    ∀ (g : V → ℝ) (c w : ℝ), 0 ≤ w → (∀ y, c ≤ g y ∧ g y ≤ c + w) →
    ∃ c', ∀ x, c' ≤ (step K)^[m*t] g x ∧ (step K)^[m*t] g x ≤ c' + (1-β)^t*w := by
  have hβ1 : β ≤ 1 := le_trans (hmin a) (power_le_one hK0 hK1 m a a)
  induction t with
  | zero => intro g c w _ hg; exact ⟨c, by simpa using hg⟩
  | succ t ih =>
    intro g c w hw hg
    obtain ⟨c1, h1⟩ := ih g c w hw hg
    obtain ⟨c2, h2⟩ := contract hK0 hK1 a m β hmin _ c1 _ h1
    refine ⟨c2, fun x => ?_⟩
    rw [show m*(t+1) = m + m*t by ring, Function.iterate_add_apply]
    rw [pow_succ]
    have := h2 x
    constructor
    · exact this.1
    · nlinarith [this.2]

theorem band_unif (a : V) (m : ℕ) (β : ℝ) (hmin : ∀ x, β ≤ power K m x a) (t : ℕ)
    (g : V → ℝ) (c w : ℝ) (hw : 0 ≤ w) (hg : ∀ y, c ≤ g y ∧ g y ≤ c + w) :
    ∃ c', ∀ n, m*t ≤ n → ∀ x, c' ≤ (step K)^[n] g x ∧ (step K)^[n] g x ≤ c' + (1-β)^t*w := by
  obtain ⟨c', h⟩ := band hK0 hK1 a m β hmin t g c w hw hg
  refine ⟨c', fun n hn x => ?_⟩
  rw [show n = (n - m*t) + m*t by omega, Function.iterate_add_apply]
  exact iter_bounds hK0 hK1 _ _ _ _ h x

theorem lim_exists (a : V) (m : ℕ) (β : ℝ) (hβ : 0 < β) (hmin : ∀ x, β ≤ power K m x a)
    (g : V → ℝ) (c w : ℝ) (hw : 0 ≤ w) (hg : ∀ y, c ≤ g y ∧ g y ≤ c + w) :
    ∃ L, ∀ t n, m*t ≤ n → ∀ x, |(step K)^[n] g x - L| ≤ (1-β)^t * w := by
  have hβ1 : β ≤ 1 := le_trans (hmin a) (power_le_one hK0 hK1 m a a)
  have hT : Filter.Tendsto (fun t:ℕ => (1-β)^t * w) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1-β) (by linarith)
      (by linarith)).mul_const w
  have hc : CauchySeq (fun n => (step K)^[n] g a) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨t, ht⟩ := (hT.eventually (gt_mem_nhds hε)).exists
    obtain ⟨c', hb⟩ := band_unif hK0 hK1 a m β hmin t g c w hw hg
    refine ⟨m*t, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hb n hn a
    have h2 := hb (m*t) le_rfl a
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun t n hn x => ?_⟩
  obtain ⟨c', hb⟩ := band_unif hK0 hK1 a m β hmin t g c w hw hg
  have l1 : c' ≤ L := ge_of_tendsto hL
    (Filter.eventually_atTop.2 ⟨m*t, fun k hk => (hb k hk a).1⟩)
  have l2 : L ≤ c' + (1-β)^t*w := le_of_tendsto hL
    (Filter.eventually_atTop.2 ⟨m*t, fun k hk => (hb k hk a).2⟩)
  have := hb n hn x
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

omit hK0 hK1 [DecidableEq V] in
theorem tendsto_of_bound (m : ℕ) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (w : ℝ) (u : ℕ → ℝ) (L : ℝ)
    (h : ∀ t n, m*t ≤ n → |u n - L| ≤ (1-β)^t * w) :
    Filter.Tendsto u Filter.atTop (nhds L) := by
  have hT : Filter.Tendsto (fun t:ℕ => (1-β)^t * w) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1-β) (by linarith)
      (by linarith)).mul_const w
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t, ht⟩ := (hT.eventually (gt_mem_nhds hε)).exists
  exact ⟨m*t, fun n hn => by rw [Real.dist_eq]; linarith [h t n hn]⟩

omit hK0 hK1 in
theorem power_succ (n : ℕ) (x z : V) : power K (n+1) x z = ∑ y, power K n x y * K y z := by
  unfold power
  rw [Function.iterate_succ_apply, iter_formula K n]
  congr 1; ext y; congr 1
  simp [step]

omit hK0 hK1 [DecidableEq V] in
theorem invariance (q : V → ℝ) (hq : stationary K q) (n : ℕ) :
    ∀ g : V → ℝ, ∑ x, q x * (step K)^[n] g x = ∑ x, q x * g x := by
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    simp only [Function.iterate_succ_apply]
    rw [ih]
    simp only [step, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← hq.2 y, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _; ring

theorem markov (a : V) (m : ℕ) (β : ℝ) (hβ : 0 < β) (hmin : ∀ x, β ≤ power K m x a) :
    ∃ p, stationary K p ∧ (∀ q, stationary K q → q = p) ∧
      ∀ x y, Filter.Tendsto (fun n => power K n x y) Filter.atTop (nhds (p y)) := by
  have hβ1 : β ≤ 1 := le_trans (hmin a) (power_le_one hK0 hK1 m a a)
  have hL : ∀ y, ∃ L, ∀ t n, m*t ≤ n → ∀ x, |power K n x y - L| ≤ (1-β)^t * 1 := by
    intro y
    exact lim_exists hK0 hK1 a m β hβ hmin _ 0 1 zero_le_one
      (fun z => by by_cases h : z = y <;> simp [h])
  choose p hp using hL
  have hT : ∀ x y, Filter.Tendsto (fun n => power K n x y) Filter.atTop (nhds (p y)) :=
    fun x y => tendsto_of_bound m β hβ hβ1 1 _ _ (fun t n hn => hp y t n hn x)
  have hstat : stationary K p := by
    refine ⟨⟨fun y => ge_of_tendsto' (hT a y) (fun n => power_nonneg hK0 hK1 n a y), ?_⟩, ?_⟩
    · have h1 := tendsto_finsetSum Finset.univ (fun y _ => hT a y)
      simp only [power_sum hK1] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · intro y
      have h1 := tendsto_finsetSum Finset.univ (fun x _ => (hT a x).mul_const (K x y))
      simp only [← power_succ] at h1
      exact tendsto_nhds_unique h1 ((hT a y).comp (Filter.tendsto_add_atTop_nat 1))
  refine ⟨p, hstat, ?_, hT⟩
  intro q hq
  funext y
  have h1 : ∀ n, q y = ∑ x, q x * power K n x y := by
    intro n
    have := invariance q hq n (fun z => if z = y then 1 else 0)
    rw [show (∑ x, q x * (step K)^[n] (fun z => if z = y then (1:ℝ) else 0) x)
      = ∑ x, q x * power K n x y from rfl] at this
    rw [this]; simp
  have h2 := tendsto_finsetSum Finset.univ (fun x _ => (hT x y).const_mul (q x))
  simp only [← Finset.sum_mul, hq.1.2, one_mul, ← h1] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

end OMA.S_mo_178694.UrnMix

namespace OMA.S_mo_178694
open Multiset

theorem kernel_nonneg {N C B : ℕ} (s t : State N C B) : 0 ≤ kernel s t := by
  unfold kernel; positivity

theorem total_pos {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) : 0 < total s := by
  rw [total_eq hCB s]
  obtain ⟨-, -, -, -, -, hxC⟩ := donors_facts s
  exact Nat.choose_pos (by omega)

theorem kernel_sum {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) : ∑ t, kernel s t = 1 := by
  unfold kernel
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have := total_pos hCB s
  unfold total at this ⊢
  rw [div_self]
  exact_mod_cast this.ne'

theorem kernel_lb {N C B : ℕ} (hCB : C ≤ B) (s t : State N C B) (h : 0 < weight s t) :
    (1:ℝ)/2^B ≤ kernel s t := by
  unfold kernel
  have hpos := total_pos hCB s
  have hle : total s ≤ 2^B := by
    rw [total_eq hCB s]
    exact le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : (1:ℝ) ≤ weight s t := by exact_mod_cast h
  have h2 : (total s : ℝ) ≤ 2^B := by exact_mod_cast hle
  have h3 : (0:ℝ) < total s := by exact_mod_cast hpos
  rw [div_le_div_iff₀ (by positivity) h3]
  nlinarith

theorem power_succ' {V : Type*} [Fintype V] [DecidableEq V] (K : V → V → ℝ) (n : ℕ) (x z : V) :
    UrnMix.power K (n+1) x z = ∑ y, K x y * UrnMix.power K n y z := by
  unfold UrnMix.power
  rw [Function.iterate_succ_apply']
  rfl

theorem minor {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hBN : B ≤ N*C) (a : State N C B)
    (ha : a.val = packed N C B) : ∀ (n : ℕ) (s : State N C B),
    B/C + 1 ≤ count C s.val + n → ((1:ℝ)/2^B)^n ≤ UrnMix.power kernel n s a := by
  have hK0 : ∀ x y : State N C B, 0 ≤ kernel x y := kernel_nonneg
  have hK1 : ∀ x : State N C B, ∑ y, kernel x y = 1 := kernel_sum hCB
  have hca : count C a.val = B / C := by
    rw [ha]; unfold packed
    rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_cons_of_ne
      (Nat.mod_lt _ hC).ne', Multiset.count_replicate]
    simp; omega
  intro n
  induction n with
  | zero =>
    intro s hs
    have := count_le hC hBN s
    omega
  | succ n ih =>
    intro s hs
    rw [power_succ']
    have hterm : ∀ t, kernel s t * UrnMix.power kernel n t a ≤
        ∑ y, kernel s y * UrnMix.power kernel n y a := fun t =>
      Finset.single_le_sum (f := fun y => kernel s y * UrnMix.power kernel n y a)
        (fun y _ => mul_nonneg (hK0 s y) (UrnMix.power_nonneg hK0 hK1 n y a)) (Finset.mem_univ t)
    by_cases hF : B / C ≤ count C s.val
    · have hw := stepB hC hCB hBN s hF a ha
      have hk := kernel_lb hCB s a hw
      have hp : ((1:ℝ)/2^B)^n ≤ UrnMix.power kernel n a a := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [UrnMix.power]
        · exact ih a (by omega)
      refine le_trans ?_ (hterm a)
      rw [pow_succ']
      exact mul_le_mul hk hp (by positivity) (hK0 s a)
    · have hF' : (count C s.val + 1) * C ≤ B := by
        have : count C s.val + 1 ≤ B / C := by omega
        have := Nat.mul_le_mul_right C this
        exact le_trans this (Nat.div_mul_le_self B C)
      obtain ⟨t, hw, ht⟩ := stepA hC hBN s hF'
      have hk := kernel_lb hCB s t hw
      have hp := ih t (by omega)
      refine le_trans ?_ (hterm t)
      rw [pow_succ']
      exact mul_le_mul hk hp (by positivity) (hK0 s t)

end OMA.S_mo_178694

open OMA.S_mo_178694 in
theorem OMA.solution : type_of% @OMA.S_mo_178694.main := by
  refine ⟨?_, ?_⟩
  · intro N C B hBC s t
    unfold kernel weight
    rw [if_neg]
    · simp
    · intro hC
      have := Multiset.le_sum_of_mem hC
      rw [(state_facts t).2.2] at this
      omega
  · intro N C B hC hCB hBN
    have hK0 : ∀ x y : State N C B, 0 ≤ kernel x y := kernel_nonneg
    have hK1 : ∀ x : State N C B, ∑ y, kernel x y = 1 := kernel_sum hCB
    let a : State N C B := ⟨packed N C B, packed_mem N C B hC hBN⟩
    have hmin : ∀ s, blockMass C B ≤ UrnMix.power kernel (B/C+1) s a :=
      fun s => minor hC hCB hBN a rfl (B/C+1) s (by omega)
    have hβ : 0 < blockMass C B := by unfold blockMass; positivity
    have hβ1 : blockMass C B ≤ 1 := le_trans (hmin a) (UrnMix.power_le_one hK0 hK1 _ a a)
    obtain ⟨p, hp, huniq, hT⟩ := UrnMix.markov hK0 hK1 a (B/C+1) (blockMass C B) hβ hmin
    set f : State N C B → ℝ := fun z => (minimum z.val : ℝ) with hf
    have hfb : ∀ z, (0:ℝ) ≤ f z ∧ f z ≤ 0 + C := by
      intro z
      refine ⟨by positivity, ?_⟩
      have := (donors_facts z).2.2.2.2.2
      simp only [hf, zero_add]; exact_mod_cast this
    refine ⟨fun s => ⟨total_eq hCB s, hK0 s, hK1 s⟩, ⟨a, rfl, hmin⟩, p, hp, huniq, ?_, ?_, ?_⟩
    · intro s t r
      obtain ⟨c', hb⟩ := UrnMix.band_unif hK0 hK1 a (B/C+1) (blockMass C B) hmin t f 0 C
        (by positivity) hfb
      have hn : (B/C+1)*t ≤ (B/C+1)*t + r := by omega
      have hinv := UrnMix.invariance p hp ((B/C+1)*t + r) f
      have hsum1 := hp.1.2
      have lo : c' ≤ ∑ z, p z * f z := by
        rw [← hinv]
        calc c' = ∑ z, p z * c' := by rw [← Finset.sum_mul, hsum1, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hb _ hn z).1 (hp.1.1 z)
      have hi : ∑ z, p z * f z ≤ c' + (1 - blockMass C B)^t * C := by
        rw [← hinv]
        calc ∑ z, p z * (UrnMix.step kernel)^[(B/C+1)*t + r] f z
            ≤ ∑ z, p z * (c' + (1 - blockMass C B)^t * C) := Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hb _ hn z).2 (hp.1.1 z)
          _ = _ := by rw [← Finset.sum_mul, hsum1, one_mul]
      have := hb _ hn s
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    · intro s
      have e : (fun j : ℕ => (UrnMix.step kernel)^[j] f s) =
          fun j => ∑ z, UrnMix.power kernel j s z * f z :=
        funext fun j => UrnMix.iter_formula _ j f s
      rw [e]
      exact tendsto_finsetSum Finset.univ (fun z _ => (hT s z).mul_const (f z))
    · intro h L U hLU
      have hinv := UrnMix.invariance p hp h f
      have hsum1 := hp.1.2
      have hz : ∀ z : State N C B, C ∉ z.val → p z = 0 := by
        intro z hz
        rw [← hp.2 z]
        apply Finset.sum_eq_zero
        intro x _
        unfold kernel weight
        rw [if_neg hz]; simp
      constructor
      · rw [← hinv]
        calc L = ∑ z, p z * L := by rw [← Finset.sum_mul, hsum1, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun z _ => by
            by_cases hc : C ∈ z.val
            · exact mul_le_mul_of_nonneg_left (hLU z hc).1 (hp.1.1 z)
            · rw [hz z hc]; simp
      · rw [← hinv]
        calc ∑ z, p z * (UrnMix.step kernel)^[h] f z ≤ ∑ z, p z * U :=
            Finset.sum_le_sum fun z _ => by
              by_cases hc : C ∈ z.val
              · exact mul_le_mul_of_nonneg_left (hLU z hc).2 (hp.1.1 z)
              · rw [hz z hc]; simp
          _ = U := by rw [← Finset.sum_mul, hsum1, one_mul]
