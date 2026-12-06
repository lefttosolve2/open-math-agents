import OMAStatements.S_mo_450427

-- Reduction mo-450427.R2 of Hamiltonian paths in the prime sum graph
-- Credit: @rongou
-- uses note #882020
-- uses note #644447

/-!
The necessity proof, reversal symmetry and cases through order six are from
@jagraj28's merged reduction mo-450427.R1. Explicit paths below certify every
admissible pair for orders seven through twenty.

The strong induction first constructs paths ending at the greatest label n.
At odd orders this uses Bertrand's postulate, as observed in note 882020.
At even orders, n has two neighbors on the single interior path from 1 to 2,
so an extension can avoid any prescribed start. When 2n−1 is prime the
last two labels can additionally be appended in descending order.

A path ending at n can be rotated to end at b if every possible predecessor
of b is adjacent to n. This is the suffix reversal used in the computational
search of note 644447. The two remaining conjectures require a neighbor
witnessing the failure of that condition at their interior endpoints.
-/
namespace OMA.R_mo_450427_R2
open OMA.S_mo_450427

private lemma odd_iff_even_comm {a b : ℕ} : (Odd a ↔ Even b) ↔ (Odd b ↔ Even a) := by
  simp only [Nat.odd_iff, Nat.even_iff]
  omega

private lemma admissible_symm {n a b : ℕ} : Admissible n a b ↔ Admissible n b a := by
  unfold Admissible
  rw [Finset.pair_comm a b, odd_iff_even_comm]
  tauto

private lemma getElem_congr_idx {xs : List ℕ} {i j : ℕ} (hij : i = j) (hi : i < xs.length) :
    xs[i]'hi = xs[j]'(hij ▸ hi) := by
  subst hij
  rfl

private lemma getElem_zero_of_head {xs : List ℕ} {x : ℕ} (h0 : 0 < xs.length)
    (hh : xs.head? = some x) : xs[0]'h0 = x := by
  cases xs with
  | nil => simp at h0
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact hh

private lemma hasPrimeSumPath_symm {n a b : ℕ} (h : HasPrimeSumPath n a b) :
    HasPrimeSumPath n b a := by
  rcases h with ⟨l, hperm, hhead, hlast, hchain⟩
  refine ⟨l.reverse, (List.reverse_perm l).trans hperm, ?_, ?_, ?_⟩
  · rw [List.head?_reverse]
    exact hlast
  · rw [List.getLast?_reverse]
    exact hhead
  · rw [List.isChain_iff_getElem] at hchain ⊢
    intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hk : l.length - 1 - (i + 1) + 1 < l.length := by omega
    have hstep := hchain (l.length - 1 - (i + 1)) hk
    have hidx : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
    rw [getElem_congr_idx hidx hk, Nat.add_comm] at hstep
    exact hstep

private lemma nodup_range_one (n : ℕ) : (List.range' 1 n).Nodup :=
  ((List.isChain_lt_range' 1 n (by decide : 0 < 1)).pairwise).imp ne_of_lt

private lemma path_list_props {n a b : ℕ} (hn : 2 ≤ n) {l : List ℕ}
    (hperm : l.Perm (List.range' 1 n)) (hhead : l.head? = some a)
    (hlast : l.getLast? = some b) :
    l.length = n ∧ l.Nodup ∧ (∀ x : ℕ, x ∈ l ↔ 1 ≤ x ∧ x ≤ n) ∧
      (∃ h0 : 0 < l.length, l[0]'h0 = a) ∧
      (∃ hn1 : n - 1 < l.length, l[n - 1]'hn1 = b) := by
  have hlen : l.length = n := hperm.length_eq.trans (by simp)
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (nodup_range_one n)
  have hmem : ∀ x : ℕ, x ∈ l ↔ 1 ≤ x ∧ x ≤ n := by
    intro x
    rw [hperm.mem_iff, List.mem_range']
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hx
      exact ⟨x - 1, by omega, by omega⟩
  have h0 : 0 < l.length := by omega
  have hfirst : l[0]'h0 = a := getElem_zero_of_head h0 hhead
  have hn1 : n - 1 < l.length := by omega
  have hlast_eq : l[n - 1]'hn1 = b := by
    have hrev_len : 0 < l.reverse.length := by simp [hlen]; omega
    have hrev_head : l.reverse.head? = some b := by
      rw [List.head?_reverse]
      exact hlast
    have hrev0 : l.reverse[0]'hrev_len = b := getElem_zero_of_head hrev_len hrev_head
    rw [List.getElem_reverse] at hrev0
    have hidx : l.length - 1 - 0 = n - 1 := by omega
    rw [getElem_congr_idx hidx] at hrev0
    exact hrev0
  exact ⟨hlen, hnodup, hmem, ⟨h0, hfirst⟩, ⟨hn1, hlast_eq⟩⟩

private lemma list_sum_add_eq_length :
    ∀ (xs ys : List ℕ) (hlen : xs.length = ys.length),
      (∀ (i : ℕ) (hi : i < xs.length), xs[i]'hi + ys[i]'(hi.trans_eq hlen) = 1) →
      xs.sum + ys.sum = xs.length
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hsum => by
    simp only [List.length_cons] at hlen ⊢
    have h0 : x + y = 1 := hsum 0 (Nat.zero_lt_succ _)
    have htail : xs.sum + ys.sum = xs.length :=
      list_sum_add_eq_length xs ys (Nat.succ.inj hlen) fun i hi =>
        hsum (i + 1) (Nat.succ_lt_succ hi)
    simp only [List.sum_cons]
    omega

private lemma parity_alternates_of_chain {n a b : ℕ} (hn : 2 ≤ n) {l : List ℕ}
    (hperm : l.Perm (List.range' 1 n)) (hhead : l.head? = some a)
    (hlast : l.getLast? = some b) (hchain : l.IsChain (fun x y => (x + y).Prime)) :
    ∀ (i : ℕ) (hi : i < l.length), (l[i]'hi) % 2 = (a + i) % 2 := by
  obtain ⟨hlen, hnodup, hmem, ⟨_, hfirst⟩, _⟩ := path_list_props hn hperm hhead hlast
  rw [List.isChain_iff_getElem] at hchain
  intro i
  induction i with
  | zero =>
    intro hi
    rw [hfirst, Nat.add_zero]
  | succ i ih =>
    intro hi
    have hi_prev : i < l.length := by omega
    have hprime : (l[i]'hi_prev + l[i + 1]'hi).Prime := hchain i hi
    have hne : l[i]'hi_prev ≠ l[i + 1]'hi := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    have hli_ge : 1 ≤ l[i]'hi_prev := (hmem _).mp (List.getElem_mem hi_prev) |>.1
    have hli1_ge : 1 ≤ l[i + 1]'hi := (hmem _).mp (List.getElem_mem hi) |>.1
    have hsum_ne_two : l[i]'hi_prev + l[i + 1]'hi ≠ 2 := by omega
    have hsum_odd : (l[i]'hi_prev + l[i + 1]'hi) % 2 = 1 :=
      hprime.eq_two_or_odd.resolve_left hsum_ne_two
    have hprev := ih hi_prev
    omega

private lemma parity_cond_of_hasPrimeSumPath {n a b : ℕ} (hn : 2 ≤ n)
    (hpath : HasPrimeSumPath n a b) :
    (Odd n ∧ Odd a ∧ Odd b) ∨ (Even n ∧ (Odd a ↔ Even b)) := by
  rcases hpath with ⟨l, hperm, hhead, hlast, hchain⟩
  obtain ⟨hlen, _, _, _, ⟨hn1, hlast_eq⟩⟩ := path_list_props hn hperm hhead hlast
  have halt := parity_alternates_of_chain hn hperm hhead hlast hchain
  have hb_par : b % 2 = (a + (n - 1)) % 2 := by
    have h := halt (n - 1) hn1
    rwa [hlast_eq] at h
  rcases Nat.even_or_odd n with hEven_n | hOdd_n
  · right
    refine ⟨hEven_n, ?_⟩
    have hn_mod : n % 2 = 0 := Nat.even_iff.mp hEven_n
    simp only [Nat.odd_iff, Nat.even_iff]
    omega
  · left
    have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hOdd_n
    have ha_odd : a % 2 = 1 := by
      by_contra ha_not
      have ha_even : a % 2 = 0 := by omega
      let xs : List ℕ := l.map (· % 2)
      let ys : List ℕ := (List.range' 1 n).map (· % 2)
      have hxs_len : xs.length = n := by simp [xs, hlen]
      have hys_len : ys.length = n := by simp [ys]
      have hlen_eq : xs.length = ys.length := hxs_len.trans hys_len.symm
      have hsum_eq : xs.sum = ys.sum := (hperm.map (· % 2)).sum_eq
      have hpair : ∀ (i : ℕ) (hi : i < xs.length),
          xs[i]'hi + ys[i]'(hi.trans_eq hlen_eq) = 1 := by
        intro i hi
        have hi_n : i < n := by simpa [hxs_len] using hi
        have hi_l : i < l.length := by omega
        have hxi : xs[i]'hi = (a + i) % 2 := by
          simp only [xs, List.getElem_map]
          exact halt i hi_l
        have hyi : ys[i]'(hi.trans_eq hlen_eq) = (1 + i) % 2 := by
          simp [ys]
        rw [hxi, hyi]
        omega
      have htot := list_sum_add_eq_length xs ys hlen_eq hpair
      rw [← hsum_eq, hxs_len] at htot
      omega
    have hb_odd : b % 2 = 1 := by omega
    exact ⟨hOdd_n, Nat.odd_iff.mpr ha_odd, Nat.odd_iff.mpr hb_odd⟩

private lemma five_neighbor_unique {x : ℕ} (hx1 : 1 ≤ x) (hx5 : x ≤ 5) (hne : x ≠ 5)
    (hp : (5 + x).Prime) : x = 2 := by
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with rfl | rfl | rfl | rfl
  · exact absurd hp (by decide)
  · rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

private lemma not_five_one_three_of_hasPrimeSumPath {n a b : ℕ}
    (hpath : HasPrimeSumPath n a b) :
    ¬ (n = 5 ∧ ({a, b} : Finset ℕ) = {1, 3}) := by
  rintro ⟨rfl, hpair⟩
  have ha_mem : a ∈ ({1, 3} : Finset ℕ) := hpair ▸ Finset.mem_insert_self a {b}
  have hb_mem : b ∈ ({1, 3} : Finset ℕ) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
  rcases hpath with ⟨l, hperm, hhead, hlast, hchain⟩
  obtain ⟨hlen, hnodup, hmem, ⟨h0, hfirst⟩, ⟨hn1, hlast_eq⟩⟩ :=
    path_list_props (by decide : 2 ≤ 5) hperm hhead hlast
  rw [List.isChain_iff_getElem] at hchain
  have h5_in : 5 ∈ l := (hmem 5).mpr ⟨by decide, by decide⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp h5_in
  have hk_ne_0 : k ≠ 0 := by
    intro hk0
    subst hk0
    rw [hfirst] at hk_eq
    omega
  have hk_ne_4 : k ≠ 4 := by
    intro hk4
    subst hk4
    rw [hlast_eq] at hk_eq
    omega
  have hk1_lt : k - 1 + 1 < l.length := by omega
  have hk2_lt : k + 1 < l.length := by omega
  have hk_pred_lt : k - 1 < l.length := by omega
  let u : ℕ := l[k - 1]'hk_pred_lt
  let v : ℕ := l[k + 1]'hk2_lt
  have huv_ne : u ≠ v := by
    intro huv
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp huv
    omega
  have hu_prime : (5 + u).Prime := by
    have hp := hchain (k - 1) hk1_lt
    have hidx : k - 1 + 1 = k := by omega
    simpa only [u, hidx, hk_eq, Nat.add_comm] using hp
  have hv_prime : (5 + v).Prime := by
    have hp := hchain k hk2_lt
    simpa only [v, hk_eq] using hp
  have hu_b := (hmem u).mp (List.getElem_mem hk_pred_lt)
  have hv_b := (hmem v).mp (List.getElem_mem hk2_lt)
  have hu_ne5 : u ≠ 5 := by
    intro hu5
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (hu5.trans hk_eq.symm)
    omega
  have hv_ne5 : v ≠ 5 := by
    intro hv5
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (hv5.trans hk_eq.symm)
    omega
  have hu2 : u = 2 := five_neighbor_unique hu_b.1 hu_b.2 hu_ne5 hu_prime
  have hv2 : v = 2 := five_neighbor_unique hv_b.1 hv_b.2 hv_ne5 hv_prime
  exact huv_ne (hu2.trans hv2.symm)

private lemma six_neighbor_cases {x : ℕ} (hx1 : 1 ≤ x) (hx6 : x ≤ 6) (hne : x ≠ 6)
    (hp : (6 + x).Prime) : x = 1 ∨ x = 5 := by
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr rfl

private lemma four_neighbor_cases_six {x : ℕ} (hx1 : 1 ≤ x) (hx6 : x ≤ 6) (hne : x ≠ 4)
    (hp : (4 + x).Prime) : x = 1 ∨ x = 3 := by
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6) with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hp (by decide)
  · exact Or.inr rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

private lemma not_six_one_two_of_hasPrimeSumPath {n a b : ℕ}
    (hpath : HasPrimeSumPath n a b) :
    ¬ (n = 6 ∧ ({a, b} : Finset ℕ) = {1, 2}) := by
  rintro ⟨rfl, hpair⟩
  have ha_mem : a ∈ ({1, 2} : Finset ℕ) := hpair ▸ Finset.mem_insert_self a {b}
  have hb_mem : b ∈ ({1, 2} : Finset ℕ) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have h1_mem : 1 ∈ ({a, b} : Finset ℕ) := hpair.symm ▸ Finset.mem_insert_self 1 {2}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem h1_mem
  rcases hpath with ⟨l, hperm, hhead, hlast, hchain⟩
  obtain ⟨hlen, hnodup, hmem, ⟨h0, hfirst⟩, ⟨hn1, hlast_eq⟩⟩ :=
    path_list_props (by decide : 2 ≤ 6) hperm hhead hlast
  rw [List.isChain_iff_getElem] at hchain
  obtain ⟨k₆, hk₆_lt, hk₆_eq⟩ := List.mem_iff_getElem.mp ((hmem 6).mpr ⟨by decide, by decide⟩)
  obtain ⟨k₄, hk₄_lt, hk₄_eq⟩ := List.mem_iff_getElem.mp ((hmem 4).mpr ⟨by decide, by decide⟩)
  have hk₆_ne0 : k₆ ≠ 0 := by intro h; subst h; rw [hfirst] at hk₆_eq; omega
  have hk₆_ne5 : k₆ ≠ 5 := by intro h; subst h; rw [hlast_eq] at hk₆_eq; omega
  have hk₄_ne0 : k₄ ≠ 0 := by intro h; subst h; rw [hfirst] at hk₄_eq; omega
  have hk₄_ne5 : k₄ ≠ 5 := by intro h; subst h; rw [hlast_eq] at hk₄_eq; omega
  have hk₆_adj1 : l[k₆ - 1]'(by omega) = 1 ∨ l[k₆ + 1]'(by omega) = 1 := by
    let u := l[k₆ - 1]'(by omega)
    let v := l[k₆ + 1]'(by omega)
    have huv : u ≠ v := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp h
      omega
    have hu_b := (hmem u).mp (List.getElem_mem (by omega))
    have hv_b := (hmem v).mp (List.getElem_mem (by omega))
    have hu_ne : u ≠ 6 := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hk₆_eq.symm)
      omega
    have hv_ne : v ≠ 6 := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hk₆_eq.symm)
      omega
    have hu_p : (6 + u).Prime := by
      have hp := hchain (k₆ - 1) (by omega)
      have hidx : k₆ - 1 + 1 = k₆ := by omega
      simpa only [u, hidx, hk₆_eq, Nat.add_comm] using hp
    have hv_p : (6 + v).Prime := by
      have hp := hchain k₆ (by omega)
      simpa only [v, hk₆_eq] using hp
    have hu_c := six_neighbor_cases hu_b.1 hu_b.2 hu_ne hu_p
    have hv_c := six_neighbor_cases hv_b.1 hv_b.2 hv_ne hv_p
    change u = 1 ∨ v = 1
    omega
  have hk₄_adj1 : l[k₄ - 1]'(by omega) = 1 ∨ l[k₄ + 1]'(by omega) = 1 := by
    let u := l[k₄ - 1]'(by omega)
    let v := l[k₄ + 1]'(by omega)
    have huv : u ≠ v := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp h
      omega
    have hu_b := (hmem u).mp (List.getElem_mem (by omega))
    have hv_b := (hmem v).mp (List.getElem_mem (by omega))
    have hu_ne : u ≠ 4 := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hk₄_eq.symm)
      omega
    have hv_ne : v ≠ 4 := fun h => by
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hk₄_eq.symm)
      omega
    have hu_p : (4 + u).Prime := by
      have hp := hchain (k₄ - 1) (by omega)
      have hidx : k₄ - 1 + 1 = k₄ := by omega
      simpa only [u, hidx, hk₄_eq, Nat.add_comm] using hp
    have hv_p : (4 + v).Prime := by
      have hp := hchain k₄ (by omega)
      simpa only [v, hk₄_eq] using hp
    have hu_c := four_neighbor_cases_six hu_b.1 hu_b.2 hu_ne hu_p
    have hv_c := four_neighbor_cases_six hv_b.1 hv_b.2 hv_ne hv_p
    change u = 1 ∨ v = 1
    omega
  have hk₆_ne_k₄ : k₆ ≠ k₄ := fun h => by
    subst h
    omega
  rcases h1_mem with h1a | h1b
  · have hl0 : l[0]'h0 = 1 := hfirst.trans h1a.symm
    have hk₆_eq1 : k₆ = 1 := by
      rcases hk₆_adj1 with h | h
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl0.symm)
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl0.symm)
        omega
    have hk₄_eq1 : k₄ = 1 := by
      rcases hk₄_adj1 with h | h
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl0.symm)
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl0.symm)
        omega
    exact hk₆_ne_k₄ (hk₆_eq1.trans hk₄_eq1.symm)
  · have hl5 : l[5]'hn1 = 1 := hlast_eq.trans h1b.symm
    have hk₆_eq4 : k₆ = 4 := by
      rcases hk₆_adj1 with h | h
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl5.symm)
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl5.symm)
        omega
    have hk₄_eq4 : k₄ = 4 := by
      rcases hk₄_adj1 with h | h
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl5.symm)
        omega
      · have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hl5.symm)
        omega
    exact hk₆_ne_k₄ (hk₆_eq4.trans hk₄_eq4.symm)

private lemma admissible_of_hasPrimeSumPath {n a b : ℕ} (hn : 2 ≤ n)
    (hpath : HasPrimeSumPath n a b) : Admissible n a b :=
  ⟨parity_cond_of_hasPrimeSumPath hn hpath,
    not_five_one_three_of_hasPrimeSumPath hpath,
    not_six_one_two_of_hasPrimeSumPath hpath⟩

private lemma hasPrimeSumPath_of_admissible_lt_le_six {n a b : ℕ}
    (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n)
    (hab : a < b) (hAdm : Admissible n a b) :
    HasPrimeSumPath n a b := by
  have ha_b := Finset.mem_Icc.mp ha
  have hb_b := Finset.mem_Icc.mp hb
  rcases hAdm with ⟨hpar, hnot5, hnot6⟩
  simp only [Nat.odd_iff, Nat.even_iff] at hpar
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with rfl | rfl | rfl | rfl | rfl
  · have hab_eq : a = 1 ∧ b = 2 := by omega
    rcases hab_eq with ⟨rfl, rfl⟩
    exact ⟨[1, 2], by decide⟩
  · have hab_eq : a = 1 ∧ b = 3 := by omega
    rcases hab_eq with ⟨rfl, rfl⟩
    exact ⟨[1, 2, 3], by decide⟩
  · rcases (by omega : (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨
        (a = 3 ∧ b = 4)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨[1, 4, 3, 2], by decide⟩
    · exact ⟨[1, 2, 3, 4], by decide⟩
    · exact ⟨[2, 1, 4, 3], by decide⟩
    · exact ⟨[3, 2, 1, 4], by decide⟩
  · rcases (by omega : (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 5) ∨ (a = 3 ∧ b = 5)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ hnot5
    · exact ⟨[1, 4, 3, 2, 5], by decide⟩
    · exact ⟨[3, 4, 1, 2, 5], by decide⟩
  · rcases (by omega : (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 6) ∨
        (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 6) ∨
        (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ hnot6
    · exact ⟨[1, 6, 5, 2, 3, 4], by decide⟩
    · exact ⟨[1, 4, 3, 2, 5, 6], by decide⟩
    · exact ⟨[2, 5, 6, 1, 4, 3], by decide⟩
    · exact ⟨[2, 3, 4, 1, 6, 5], by decide⟩
    · exact ⟨[3, 2, 5, 6, 1, 4], by decide⟩
    · exact ⟨[3, 4, 1, 2, 5, 6], by decide⟩
    · exact ⟨[4, 3, 2, 1, 6, 5], by decide⟩
    · exact ⟨[5, 2, 3, 4, 1, 6], by decide⟩

private lemma iff_of_le_six {n a b : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n) (hab : a ≠ b) :
    HasPrimeSumPath n a b ↔ Admissible n a b := by
  refine ⟨admissible_of_hasPrimeSumPath hn2, fun hAdm => ?_⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hasPrimeSumPath_of_admissible_lt_le_six hn2 hn6 ha hb hlt hAdm
  · exact hasPrimeSumPath_symm
      (hasPrimeSumPath_of_admissible_lt_le_six hn2 hn6 hb ha hgt (admissible_symm.mp hAdm))

/-- Extend an ordered listing at its last vertex by the new label. -/
lemma extend_top {n a b : ℕ} (h : HasPrimeSumPath n a b) (hp : (b+(n+1)).Prime) :
    HasPrimeSumPath (n+1) a (n+1) := by
  obtain ⟨l,hl,hh,ht,hc⟩ := h
  have hne : l ≠ [] := by rintro rfl; simp at hh
  refine ⟨l++[n+1], ?_, ?_, ?_, ?_⟩
  · simpa [List.range'_1_concat,Nat.add_comm] using hl.append_right [n+1]
  · simpa only [List.head?_append_of_ne_nil _ hne] using hh
  · simp
  · apply List.isChain_append.mpr
    exact ⟨hc,by simp,by simpa [ht] using hp⟩

/-- An interior occurrence of the largest label in a Hamilton path supplies two different
neighbors. In particular at least one differs from an arbitrary prescribed start. -/
lemma choose_neighbor {n x y : ℕ} (hn : 2 ≤ n) (hx : x<n) (hy : y<n)
    (h : HasPrimeSumPath n x y) (a : ℕ) :
    ∃ c, 1 ≤ c ∧ c < n ∧ c ≠ a ∧ (c+n).Prime := by
  obtain ⟨l,hp,hh,ht,hc⟩ := h
  obtain ⟨hl,hnod,hm,⟨_,hfirst⟩,⟨_,hlast⟩⟩ := path_list_props hn hp hh ht
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ((hm n).mpr ⟨by omega,le_rfl⟩)
  have j0 : j ≠ 0 := by rintro rfl; omega
  have jt : j ≠ n-1 := by rintro rfl; omega
  have jp : j-1 < l.length := by omega
  have js : j+1 < l.length := by omega
  let u := l[j-1]'jp
  let v := l[j+1]'js
  have huv : u ≠ v := fun e => by have := (List.Nodup.getElem_inj_iff hnod).mp e; omega
  have ub := (hm u).mp (List.getElem_mem jp)
  have vb := (hm v).mp (List.getElem_mem js)
  have un : u ≠ n := fun e => by have := (List.Nodup.getElem_inj_iff hnod).mp (e.trans he.symm); omega
  have vn : v ≠ n := fun e => by have := (List.Nodup.getElem_inj_iff hnod).mp (e.trans he.symm); omega
  rw [List.isChain_iff_getElem] at hc
  by_cases e : u=a
  · refine ⟨v,vb.1,by omega,by omega,?_⟩
    simpa only [v,he,Nat.add_comm] using hc j js
  · refine ⟨u,ub.1,by omega,e,?_⟩
    have hs := hc (j-1) (by omega)
    simpa only [u,show j-1+1=j by omega,he] using hs

/-- A uniform prime strictly between an even order and twice that order minus one. -/
lemma even_top_neighbor {n : ℕ} (hn : 6 ≤ n) (hpar : Even n) :
    ∃ c, 0 < c ∧ c ≤ n-2 ∧ Odd c ∧ (c+n).Prime := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.bertrand (n-1) (by omega)
  have oddp := hp.eq_two_or_odd.resolve_left (by omega)
  rw [Nat.even_iff] at hpar
  refine ⟨p-n,by omega,by omega,Nat.odd_iff.mpr (by omega),?_⟩
  simpa only [show p-n+n=p by omega] using hp

/-- Insert the largest two labels in decreasing order at the end of a path. -/
lemma extend_two {n a b : ℕ} (h : HasPrimeSumPath n a b)
    (hp : (b+(n+2)).Prime) (hq : ((n+2)+(n+1)).Prime) : HasPrimeSumPath (n+2) a (n+1) := by
  obtain ⟨l,hl,hh,ht,hc⟩ := h
  have hne : l ≠ [] := by rintro rfl; simp at hh
  refine ⟨l++[n+2,n+1], ?_, ?_, ?_, ?_⟩
  · have sw : ([n+2,n+1]:List ℕ).Perm [n+1,n+2] := List.Perm.swap ..
    have pa := (hl.append_right [n+2,n+1]).trans (sw.append_left (List.range' 1 n))
    simpa [List.range'_1_concat,List.append_assoc,show 1+(n+1)=n+2 by omega,show 1+n=n+1 by omega] using pa
  · simpa only [List.head?_append_of_ne_nil _ hne] using hh
  · simp
  · exact List.isChain_append.mpr ⟨hc,by simpa using hq,by simpa [ht] using hp⟩

/-- Reverse the suffix that starts at the desired endpoint. The prime-sum neighbors
of that endpoint all join the old endpoint, so the predecessor still joins the suffix. -/
lemma rotate_end {n a b : ℕ} (hn : 2 ≤ n) (h : HasPrimeSumPath n a n)
    (hb : 0 < b) (hbn : b ≤ n) (hab : a ≠ b)
    (common : ∀ u : ℕ, 0 < u → u < n → u ≠ b → (u+b).Prime → (u+n).Prime) :
    HasPrimeSumPath n a b := by
  obtain ⟨l,hp,hh,ht,hc⟩ := h
  obtain ⟨_,nodup,mem,_⟩ := path_list_props hn hp hh ht
  obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp ((mem b).mpr ⟨hb,hbn⟩)
  have left_ne : left ≠ [] := by rintro rfl; simp at hh; exact hab hh.symm
  have rev_ne : (b::right).reverse ≠ [] := by simp
  have oldend : (b::right).getLast? = some n := by
    simpa only [List.getLast?_append_cons] using ht
  obtain ⟨hc₁,hc₂,link⟩ := List.isChain_append.mp hc
  refine ⟨left++(b::right).reverse, ((List.reverse_perm _).append_left left).trans hp, ?_, ?_, ?_⟩
  · simpa only [List.head?_append_of_ne_nil _ left_ne] using hh
  · rw [List.getLast?_append_of_ne_nil _ rev_ne, List.getLast?_reverse]; rfl
  · refine List.isChain_append.mpr ⟨hc₁, List.isChain_reverse.mpr ?_, ?_⟩
    · simpa only [Nat.add_comm] using hc₂
    · intro u hu v hv
      have e : v = n := by
        change (b::right).reverse.head? = some v at hv
        rw [List.head?_reverse,oldend] at hv
        exact (Option.some.inj hv).symm
      subst v
      have inleft := List.mem_of_mem_getLast? hu
      have bound := (mem u).mp (List.mem_append_left _ inleft)
      have dis := (List.nodup_append.mp nodup).2.2 u inleft
      have ne := dis n (List.mem_of_getLast? oldend)
      exact common u bound.1 (by omega) (dis b (by simp)) (link u hu b (by simp))

/-- At even orders above the finite base, one of 1, 3, 5 witnesses a neighbor of
2 that cannot also be a neighbor of n, since its sum with n is divisible by 3. -/
lemma two_witness {n : ℕ} (hn : 21 ≤ n) :
    ∃ u : ℕ, 0 < u ∧ u < n ∧ u ≠ 2 ∧ (u+2).Prime ∧ ¬(u+n).Prime := by
  have h (u : ℕ) (hu : (u+n)%3=0) : ¬(u+n).Prime := by
    intro hp
    have dvd : 3 ∣ u+n := Nat.dvd_of_mod_eq_zero hu
    have eqn := (Nat.dvd_prime hp).mp dvd
    omega
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with r | r | r
  · exact ⟨3,by decide,by omega,by decide,by decide,h 3 (by omega)⟩
  · exact ⟨5,by decide,by omega,by decide,by decide,h 5 (by omega)⟩
  · exact ⟨1,by decide,by omega,by decide,by decide,h 1 (by omega)⟩

/-- A finite family of lists supplies every canonical pair covered by its endpoint table.
Both the endpoint lookup and each entire listing are checked as natural-number data. -/
private lemma certified_paths (n : ℕ) (paths : List (List ℕ))
    (valid : paths.all (fun l => decide (l.Perm (List.range' 1 n) ∧
      l.IsChain (fun x y : ℕ => (x+y).Prime))) = true)
    (covers : ∀ a b : Fin (n+1), 0<a.val → a.val<b.val →
      (if n%2=1 then a.val%2=1 ∧ b.val%2=1 else a.val%2≠b.val%2) →
      paths.any (fun l => l.head? == some a.val && l.getLast? == some b.val) = true) :
    ∀ a b : ℕ, 0<a → a<b → b≤n → Admissible n a b → HasPrimeSumPath n a b := by
  intro a b ha hab hb hAdm
  have hpar := hAdm.1
  simp only [Nat.odd_iff,Nat.even_iff] at hpar
  have hcover := covers ⟨a,by omega⟩ ⟨b,by omega⟩ ha hab (by simp only; split <;> omega)
  obtain ⟨l,hl,he⟩ := List.any_eq_true.mp hcover
  have hv := List.all_eq_true.mp valid l hl
  simp only [decide_eq_true_eq] at hv
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  exact ⟨l,hv.1,he.1,he.2,hv.2⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_7 : ∀ a b : ℕ, 0<a → a<b → b≤7 → Admissible 7 a b → HasPrimeSumPath 7 a b := by
  apply certified_paths 7 [
    [1, 2, 5, 6, 7, 4, 3],
    [1, 2, 3, 4, 7, 6, 5],
    [1, 4, 3, 2, 5, 6, 7],
    [3, 2, 1, 4, 7, 6, 5],
    [3, 4, 1, 2, 5, 6, 7],
    [5, 6, 1, 2, 3, 4, 7]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_8 : ∀ a b : ℕ, 0<a → a<b → b≤8 → Admissible 8 a b → HasPrimeSumPath 8 a b := by
  apply certified_paths 8 [
    [1, 4, 7, 6, 5, 8, 3, 2],
    [1, 2, 3, 8, 5, 6, 7, 4],
    [1, 2, 5, 8, 3, 4, 7, 6],
    [1, 2, 3, 4, 7, 6, 5, 8],
    [2, 1, 4, 7, 6, 5, 8, 3],
    [2, 1, 6, 7, 4, 3, 8, 5],
    [2, 1, 4, 3, 8, 5, 6, 7],
    [3, 8, 5, 2, 1, 6, 7, 4],
    [3, 8, 5, 2, 1, 4, 7, 6],
    [3, 2, 1, 4, 7, 6, 5, 8],
    [4, 7, 6, 1, 2, 3, 8, 5],
    [4, 1, 2, 3, 8, 5, 6, 7],
    [5, 8, 3, 2, 1, 4, 7, 6],
    [5, 2, 1, 6, 7, 4, 3, 8],
    [6, 1, 2, 5, 8, 3, 4, 7],
    [7, 4, 3, 2, 1, 6, 5, 8]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_9 : ∀ a b : ℕ, 0<a → a<b → b≤9 → Admissible 9 a b → HasPrimeSumPath 9 a b := by
  apply certified_paths 9 [
    [1, 2, 5, 6, 7, 4, 9, 8, 3],
    [1, 6, 7, 4, 3, 2, 9, 8, 5],
    [1, 6, 5, 2, 3, 8, 9, 4, 7],
    [1, 2, 3, 4, 7, 6, 5, 8, 9],
    [3, 8, 9, 2, 1, 4, 7, 6, 5],
    [3, 4, 1, 2, 9, 8, 5, 6, 7],
    [3, 8, 5, 2, 1, 6, 7, 4, 9],
    [5, 6, 1, 2, 3, 8, 9, 4, 7],
    [5, 8, 3, 2, 1, 6, 7, 4, 9],
    [7, 4, 1, 6, 5, 2, 3, 8, 9]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_10 : ∀ a b : ℕ, 0<a → a<b → b≤10 → Admissible 10 a b → HasPrimeSumPath 10 a b := by
  apply certified_paths 10 [
    [1, 6, 5, 8, 3, 4, 7, 10, 9, 2],
    [1, 6, 7, 10, 3, 2, 5, 8, 9, 4],
    [1, 2, 5, 8, 3, 4, 9, 10, 7, 6],
    [1, 6, 5, 2, 3, 4, 7, 10, 9, 8],
    [1, 6, 7, 4, 3, 2, 5, 8, 9, 10],
    [2, 5, 8, 9, 4, 1, 6, 7, 10, 3],
    [2, 1, 6, 7, 4, 3, 10, 9, 8, 5],
    [2, 5, 6, 1, 4, 3, 8, 9, 10, 7],
    [2, 5, 8, 3, 4, 1, 6, 7, 10, 9],
    [3, 8, 5, 2, 9, 10, 1, 6, 7, 4],
    [3, 8, 5, 2, 1, 4, 9, 10, 7, 6],
    [3, 2, 5, 6, 1, 4, 7, 10, 9, 8],
    [3, 8, 5, 2, 9, 4, 1, 6, 7, 10],
    [4, 7, 6, 1, 2, 3, 10, 9, 8, 5],
    [4, 1, 6, 5, 2, 3, 8, 9, 10, 7],
    [4, 7, 6, 1, 10, 3, 2, 5, 8, 9],
    [5, 8, 3, 2, 1, 4, 9, 10, 7, 6],
    [5, 6, 7, 4, 1, 2, 3, 10, 9, 8],
    [5, 6, 7, 4, 1, 2, 3, 8, 9, 10],
    [6, 5, 8, 3, 2, 1, 4, 9, 10, 7],
    [6, 5, 8, 3, 2, 1, 4, 7, 10, 9],
    [7, 6, 5, 2, 1, 4, 3, 10, 9, 8],
    [7, 6, 1, 4, 3, 2, 5, 8, 9, 10],
    [8, 5, 2, 3, 4, 1, 6, 7, 10, 9],
    [9, 8, 3, 2, 5, 6, 1, 4, 7, 10]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_11 : ∀ a b : ℕ, 0<a → a<b → b≤11 → Admissible 11 a b → HasPrimeSumPath 11 a b := by
  apply certified_paths 11 [
    [1, 4, 7, 10, 9, 2, 5, 6, 11, 8, 3],
    [1, 6, 7, 4, 3, 10, 9, 2, 11, 8, 5],
    [1, 4, 3, 10, 9, 2, 5, 8, 11, 6, 7],
    [1, 4, 7, 10, 3, 2, 5, 6, 11, 8, 9],
    [1, 6, 5, 2, 3, 4, 7, 10, 9, 8, 11],
    [3, 8, 11, 2, 9, 4, 1, 10, 7, 6, 5],
    [3, 4, 1, 10, 9, 2, 5, 8, 11, 6, 7],
    [3, 4, 7, 10, 1, 2, 5, 6, 11, 8, 9],
    [3, 8, 5, 2, 9, 4, 1, 10, 7, 6, 11],
    [5, 6, 11, 8, 3, 2, 1, 4, 9, 10, 7],
    [5, 8, 11, 2, 3, 4, 1, 6, 7, 10, 9],
    [5, 6, 7, 4, 1, 2, 3, 10, 9, 8, 11],
    [7, 4, 1, 10, 3, 2, 5, 6, 11, 8, 9],
    [7, 6, 5, 8, 3, 4, 1, 10, 9, 2, 11],
    [9, 8, 5, 2, 3, 4, 1, 10, 7, 6, 11]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_12 : ∀ a b : ℕ, 0<a → a<b → b≤12 → Admissible 12 a b → HasPrimeSumPath 12 a b := by
  apply certified_paths 12 [
    [1, 4, 3, 10, 9, 8, 5, 6, 7, 12, 11, 2],
    [1, 6, 7, 10, 3, 2, 5, 12, 11, 8, 9, 4],
    [1, 4, 7, 10, 3, 2, 9, 8, 5, 12, 11, 6],
    [1, 4, 3, 10, 9, 2, 5, 6, 7, 12, 11, 8],
    [1, 4, 3, 2, 9, 8, 5, 6, 11, 12, 7, 10],
    [1, 4, 7, 6, 5, 2, 3, 10, 9, 8, 11, 12],
    [2, 5, 8, 9, 4, 1, 6, 11, 12, 7, 10, 3],
    [2, 3, 8, 9, 4, 1, 10, 7, 6, 11, 12, 5],
    [2, 3, 4, 9, 10, 1, 6, 5, 8, 11, 12, 7],
    [2, 3, 4, 1, 10, 7, 6, 5, 12, 11, 8, 9],
    [2, 3, 8, 5, 6, 1, 4, 9, 10, 7, 12, 11],
    [3, 8, 9, 10, 7, 6, 5, 2, 11, 12, 1, 4],
    [3, 4, 7, 10, 1, 12, 5, 2, 9, 8, 11, 6],
    [3, 4, 9, 10, 7, 6, 1, 2, 5, 12, 11, 8],
    [3, 4, 7, 6, 1, 12, 5, 2, 11, 8, 9, 10],
    [3, 4, 7, 10, 1, 6, 5, 2, 9, 8, 11, 12],
    [4, 3, 8, 9, 2, 11, 6, 1, 10, 7, 12, 5],
    [4, 3, 10, 9, 8, 5, 2, 1, 6, 11, 12, 7],
    [4, 3, 8, 5, 2, 11, 6, 1, 12, 7, 10, 9],
    [4, 3, 8, 9, 2, 5, 6, 1, 10, 7, 12, 11],
    [5, 8, 11, 12, 7, 4, 3, 2, 9, 10, 1, 6],
    [5, 6, 11, 12, 7, 4, 1, 2, 3, 10, 9, 8],
    [5, 6, 7, 12, 1, 4, 3, 2, 11, 8, 9, 10],
    [5, 6, 7, 4, 1, 10, 3, 2, 9, 8, 11, 12],
    [6, 5, 12, 11, 8, 3, 2, 1, 4, 9, 10, 7],
    [6, 5, 8, 11, 2, 3, 4, 1, 12, 7, 10, 9],
    [6, 5, 8, 3, 2, 9, 4, 1, 10, 7, 12, 11],
    [7, 4, 3, 10, 9, 2, 1, 6, 5, 12, 11, 8],
    [7, 4, 3, 8, 9, 2, 5, 6, 11, 12, 1, 10],
    [7, 4, 1, 6, 5, 2, 3, 10, 9, 8, 11, 12],
    [8, 3, 4, 7, 10, 1, 6, 5, 12, 11, 2, 9],
    [8, 3, 2, 5, 6, 1, 4, 9, 10, 7, 12, 11],
    [9, 4, 3, 8, 5, 2, 1, 6, 11, 12, 7, 10],
    [9, 4, 7, 10, 1, 6, 5, 2, 3, 8, 11, 12],
    [10, 3, 8, 9, 2, 5, 6, 1, 4, 7, 12, 11],
    [11, 6, 5, 8, 3, 2, 1, 4, 9, 10, 7, 12]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_13 : ∀ a b : ℕ, 0<a → a<b → b≤13 → Admissible 13 a b → HasPrimeSumPath 13 a b := by
  apply certified_paths 13 [
    [1, 2, 5, 8, 9, 4, 13, 6, 11, 12, 7, 10, 3],
    [1, 12, 7, 6, 11, 2, 3, 4, 13, 10, 9, 8, 5],
    [1, 12, 5, 6, 11, 2, 3, 8, 9, 4, 13, 10, 7],
    [1, 2, 3, 4, 13, 10, 7, 6, 5, 12, 11, 8, 9],
    [1, 12, 5, 2, 3, 8, 9, 4, 7, 10, 13, 6, 11],
    [1, 4, 3, 10, 7, 12, 5, 2, 9, 8, 11, 6, 13],
    [3, 8, 9, 2, 11, 12, 1, 4, 7, 10, 13, 6, 5],
    [3, 4, 13, 10, 9, 8, 5, 2, 1, 6, 11, 12, 7],
    [3, 8, 5, 2, 11, 12, 1, 4, 7, 6, 13, 10, 9],
    [3, 8, 5, 2, 9, 4, 13, 6, 1, 10, 7, 12, 11],
    [3, 4, 7, 10, 9, 8, 5, 2, 1, 12, 11, 6, 13],
    [5, 12, 11, 6, 13, 4, 1, 2, 3, 8, 9, 10, 7],
    [5, 8, 3, 2, 11, 12, 1, 4, 7, 6, 13, 10, 9],
    [5, 8, 3, 2, 9, 4, 13, 6, 1, 10, 7, 12, 11],
    [5, 6, 7, 12, 11, 8, 3, 2, 1, 4, 9, 10, 13],
    [7, 4, 13, 10, 3, 8, 5, 6, 1, 12, 11, 2, 9],
    [7, 12, 5, 6, 13, 4, 1, 2, 3, 10, 9, 8, 11],
    [7, 4, 3, 10, 9, 8, 5, 2, 1, 12, 11, 6, 13],
    [9, 8, 3, 2, 5, 12, 1, 4, 7, 10, 13, 6, 11],
    [9, 4, 3, 8, 5, 2, 11, 6, 1, 12, 7, 10, 13],
    [11, 6, 5, 8, 3, 2, 9, 4, 1, 12, 7, 10, 13]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_14 : ∀ a b : ℕ, 0<a → a<b → b≤14 → Admissible 14 a b → HasPrimeSumPath 14 a b := by
  apply certified_paths 14 [
    [1, 12, 11, 6, 7, 4, 13, 10, 3, 8, 5, 14, 9, 2],
    [1, 12, 7, 6, 13, 10, 3, 14, 5, 2, 11, 8, 9, 4],
    [1, 12, 7, 4, 13, 10, 3, 14, 5, 2, 9, 8, 11, 6],
    [1, 12, 11, 2, 5, 6, 7, 4, 13, 10, 3, 14, 9, 8],
    [1, 12, 7, 4, 13, 6, 11, 2, 3, 8, 5, 14, 9, 10],
    [1, 2, 11, 6, 5, 8, 3, 14, 9, 4, 13, 10, 7, 12],
    [1, 12, 5, 2, 11, 6, 7, 4, 13, 10, 3, 8, 9, 14],
    [2, 11, 8, 5, 14, 9, 4, 13, 6, 1, 12, 7, 10, 3],
    [2, 11, 8, 3, 14, 9, 4, 13, 6, 1, 10, 7, 12, 5],
    [2, 11, 12, 1, 6, 5, 8, 3, 14, 9, 4, 13, 10, 7],
    [2, 11, 8, 3, 14, 5, 12, 1, 4, 7, 6, 13, 10, 9],
    [2, 1, 12, 5, 6, 7, 4, 13, 10, 3, 14, 9, 8, 11],
    [2, 11, 6, 1, 12, 5, 8, 3, 14, 9, 4, 7, 10, 13],
    [3, 14, 9, 8, 5, 2, 11, 12, 1, 6, 7, 10, 13, 4],
    [3, 14, 5, 8, 11, 2, 9, 4, 13, 10, 1, 12, 7, 6],
    [3, 14, 5, 2, 9, 4, 13, 10, 1, 6, 7, 12, 11, 8],
    [3, 14, 9, 8, 5, 2, 11, 12, 1, 4, 7, 6, 13, 10],
    [3, 14, 5, 8, 11, 2, 9, 4, 1, 6, 13, 10, 7, 12],
    [3, 8, 5, 2, 11, 12, 1, 6, 7, 4, 13, 10, 9, 14],
    [4, 13, 6, 7, 12, 1, 10, 3, 14, 9, 2, 11, 8, 5],
    [4, 13, 6, 1, 10, 3, 14, 9, 2, 5, 8, 11, 12, 7],
    [4, 13, 10, 7, 6, 1, 12, 11, 2, 3, 8, 5, 14, 9],
    [4, 13, 6, 7, 12, 1, 10, 3, 2, 5, 14, 9, 8, 11],
    [4, 7, 6, 1, 12, 11, 2, 5, 8, 3, 14, 9, 10, 13],
    [5, 14, 3, 8, 11, 2, 9, 4, 13, 10, 1, 12, 7, 6],
    [5, 14, 3, 2, 9, 4, 13, 10, 1, 6, 7, 12, 11, 8],
    [5, 14, 3, 8, 9, 2, 11, 12, 1, 4, 7, 6, 13, 10],
    [5, 14, 3, 8, 11, 2, 9, 4, 1, 6, 13, 10, 7, 12],
    [5, 8, 3, 2, 11, 12, 1, 6, 7, 4, 13, 10, 9, 14],
    [6, 13, 4, 1, 10, 3, 14, 9, 2, 5, 8, 11, 12, 7],
    [6, 13, 4, 7, 10, 1, 12, 11, 2, 3, 8, 5, 14, 9],
    [6, 13, 4, 7, 12, 1, 10, 3, 2, 5, 14, 9, 8, 11],
    [6, 7, 4, 1, 12, 11, 2, 5, 8, 3, 14, 9, 10, 13],
    [7, 12, 11, 6, 5, 14, 3, 2, 1, 4, 13, 10, 9, 8],
    [7, 12, 1, 4, 13, 6, 11, 2, 3, 8, 5, 14, 9, 10],
    [7, 4, 13, 6, 1, 10, 3, 14, 5, 2, 9, 8, 11, 12],
    [7, 12, 5, 6, 11, 8, 3, 2, 1, 4, 13, 10, 9, 14],
    [8, 11, 2, 3, 14, 5, 12, 1, 4, 7, 6, 13, 10, 9],
    [8, 3, 14, 5, 2, 9, 4, 13, 6, 1, 10, 7, 12, 11],
    [8, 11, 6, 5, 12, 7, 4, 1, 2, 3, 14, 9, 10, 13],
    [9, 14, 3, 8, 5, 2, 11, 12, 1, 4, 7, 6, 13, 10],
    [9, 14, 5, 8, 11, 2, 3, 4, 1, 6, 13, 10, 7, 12],
    [9, 8, 3, 2, 11, 12, 1, 4, 7, 10, 13, 6, 5, 14],
    [10, 13, 6, 7, 12, 1, 4, 3, 2, 5, 14, 9, 8, 11],
    [10, 7, 4, 1, 12, 11, 2, 3, 8, 9, 14, 5, 6, 13],
    [11, 8, 5, 14, 3, 2, 9, 4, 1, 6, 13, 10, 7, 12],
    [11, 8, 3, 2, 5, 12, 1, 6, 7, 4, 13, 10, 9, 14],
    [12, 7, 4, 1, 6, 11, 2, 5, 8, 3, 14, 9, 10, 13],
    [13, 4, 3, 8, 9, 10, 7, 6, 1, 2, 11, 12, 5, 14]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_15 : ∀ a b : ℕ, 0<a → a<b → b≤15 → Admissible 15 a b → HasPrimeSumPath 15 a b := by
  apply certified_paths 15 [
    [1, 10, 13, 4, 7, 6, 11, 12, 5, 2, 9, 8, 15, 14, 3],
    [1, 12, 7, 6, 11, 2, 15, 8, 3, 4, 13, 10, 9, 14, 5],
    [1, 12, 11, 6, 13, 10, 3, 2, 5, 8, 9, 14, 15, 4, 7],
    [1, 10, 13, 4, 7, 6, 11, 12, 5, 2, 3, 8, 15, 14, 9],
    [1, 12, 7, 6, 13, 10, 3, 4, 9, 2, 5, 14, 15, 8, 11],
    [1, 6, 7, 10, 3, 14, 5, 12, 11, 2, 9, 8, 15, 4, 13],
    [1, 12, 7, 4, 13, 6, 11, 2, 5, 8, 3, 10, 9, 14, 15],
    [3, 14, 15, 8, 9, 2, 11, 12, 1, 4, 7, 10, 13, 6, 5],
    [3, 10, 13, 4, 1, 6, 11, 2, 9, 8, 15, 14, 5, 12, 7],
    [3, 14, 15, 8, 5, 2, 11, 12, 1, 4, 7, 6, 13, 10, 9],
    [3, 8, 15, 14, 5, 2, 9, 4, 13, 6, 1, 10, 7, 12, 11],
    [3, 10, 7, 4, 1, 12, 11, 2, 9, 8, 15, 14, 5, 6, 13],
    [3, 14, 5, 8, 9, 2, 11, 12, 1, 6, 7, 10, 13, 4, 15],
    [5, 12, 11, 6, 13, 10, 1, 2, 3, 8, 9, 14, 15, 4, 7],
    [5, 14, 15, 8, 3, 2, 11, 12, 1, 4, 7, 6, 13, 10, 9],
    [5, 12, 7, 6, 13, 10, 1, 2, 3, 4, 9, 14, 15, 8, 11],
    [5, 6, 7, 12, 11, 8, 15, 14, 3, 2, 1, 4, 9, 10, 13],
    [5, 14, 3, 8, 9, 2, 11, 12, 1, 6, 7, 10, 13, 4, 15],
    [7, 10, 13, 4, 1, 6, 11, 12, 5, 2, 3, 8, 15, 14, 9],
    [7, 12, 1, 6, 13, 10, 3, 4, 9, 2, 5, 14, 15, 8, 11],
    [7, 6, 11, 12, 1, 10, 3, 2, 5, 8, 9, 14, 15, 4, 13],
    [7, 12, 11, 6, 13, 4, 1, 10, 3, 2, 5, 8, 9, 14, 15],
    [9, 8, 15, 14, 3, 2, 5, 12, 1, 4, 7, 10, 13, 6, 11],
    [9, 10, 7, 4, 1, 12, 11, 2, 3, 8, 15, 14, 5, 6, 13],
    [9, 14, 3, 8, 5, 2, 11, 12, 1, 6, 7, 10, 13, 4, 15],
    [11, 6, 7, 12, 1, 10, 3, 2, 5, 8, 9, 14, 15, 4, 13],
    [11, 8, 3, 14, 5, 2, 9, 10, 13, 6, 1, 12, 7, 4, 15],
    [13, 4, 7, 6, 1, 10, 3, 14, 9, 2, 5, 12, 11, 8, 15]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_16 : ∀ a b : ℕ, 0<a → a<b → b≤16 → Admissible 16 a b → HasPrimeSumPath 16 a b := by
  apply certified_paths 16 [
    [1, 12, 11, 6, 5, 8, 9, 14, 15, 4, 7, 10, 13, 16, 3, 2],
    [1, 12, 7, 6, 11, 2, 5, 8, 9, 10, 13, 16, 3, 14, 15, 4],
    [1, 12, 11, 2, 5, 8, 9, 14, 15, 4, 3, 10, 7, 16, 13, 6],
    [1, 12, 11, 6, 5, 2, 9, 14, 15, 4, 7, 10, 13, 16, 3, 8],
    [1, 12, 7, 6, 11, 2, 5, 8, 9, 14, 3, 4, 15, 16, 13, 10],
    [1, 6, 11, 2, 5, 8, 9, 14, 15, 4, 3, 10, 13, 16, 7, 12],
    [1, 12, 5, 6, 11, 2, 9, 8, 15, 4, 7, 10, 13, 16, 3, 14],
    [1, 12, 7, 6, 11, 2, 5, 8, 15, 14, 3, 4, 9, 10, 13, 16],
    [2, 11, 8, 5, 12, 1, 6, 7, 10, 9, 14, 15, 4, 13, 16, 3],
    [2, 11, 12, 1, 6, 7, 10, 13, 16, 3, 4, 9, 8, 15, 14, 5],
    [2, 11, 12, 5, 6, 1, 10, 13, 16, 3, 8, 9, 14, 15, 4, 7],
    [2, 11, 8, 5, 12, 1, 6, 7, 10, 13, 4, 3, 16, 15, 14, 9],
    [2, 5, 12, 1, 6, 7, 10, 13, 16, 3, 4, 9, 14, 15, 8, 11],
    [2, 11, 6, 5, 12, 1, 10, 7, 16, 3, 8, 9, 14, 15, 4, 13],
    [2, 11, 8, 5, 12, 1, 6, 7, 16, 13, 4, 3, 10, 9, 14, 15],
    [3, 14, 9, 8, 15, 2, 5, 12, 11, 6, 1, 10, 7, 16, 13, 4],
    [3, 14, 5, 8, 11, 12, 7, 10, 9, 2, 1, 4, 15, 16, 13, 6],
    [3, 14, 5, 12, 11, 2, 9, 10, 1, 6, 7, 4, 13, 16, 15, 8],
    [3, 14, 9, 8, 5, 2, 11, 12, 1, 6, 7, 4, 15, 16, 13, 10],
    [3, 14, 5, 8, 11, 2, 9, 10, 1, 6, 13, 4, 15, 16, 7, 12],
    [3, 8, 5, 12, 11, 2, 9, 10, 1, 6, 7, 4, 13, 16, 15, 14],
    [3, 14, 15, 8, 5, 2, 9, 4, 13, 10, 1, 6, 11, 12, 7, 16],
    [4, 13, 6, 7, 12, 11, 8, 9, 10, 1, 2, 3, 16, 15, 14, 5],
    [4, 13, 6, 11, 12, 1, 10, 9, 2, 5, 8, 3, 14, 15, 16, 7],
    [4, 13, 10, 7, 6, 1, 12, 11, 2, 5, 8, 3, 16, 15, 14, 9],
    [4, 13, 6, 7, 12, 1, 10, 9, 2, 5, 14, 3, 16, 15, 8, 11],
    [4, 7, 6, 11, 12, 1, 10, 9, 2, 5, 8, 3, 14, 15, 16, 13],
    [4, 13, 16, 7, 6, 1, 10, 3, 14, 9, 2, 5, 12, 11, 8, 15],
    [5, 12, 11, 8, 9, 14, 15, 2, 1, 4, 3, 10, 7, 16, 13, 6],
    [5, 12, 11, 6, 7, 10, 13, 16, 1, 2, 3, 4, 9, 14, 15, 8],
    [5, 12, 7, 6, 11, 8, 9, 14, 3, 2, 1, 4, 15, 16, 13, 10],
    [5, 14, 9, 8, 11, 2, 15, 4, 3, 10, 1, 6, 13, 16, 7, 12],
    [5, 12, 11, 6, 7, 10, 13, 16, 1, 2, 3, 4, 9, 8, 15, 14],
    [5, 12, 7, 6, 11, 8, 15, 14, 3, 2, 1, 4, 9, 10, 13, 16],
    [6, 11, 12, 5, 8, 9, 14, 15, 2, 1, 4, 3, 10, 13, 16, 7],
    [6, 11, 8, 5, 12, 7, 10, 13, 4, 1, 2, 3, 16, 15, 14, 9],
    [6, 13, 10, 7, 12, 1, 16, 3, 4, 9, 2, 5, 14, 15, 8, 11],
    [6, 11, 12, 5, 8, 9, 14, 15, 2, 1, 4, 3, 10, 7, 16, 13],
    [6, 11, 8, 5, 12, 7, 16, 13, 4, 1, 2, 3, 10, 9, 14, 15],
    [7, 12, 11, 6, 5, 14, 9, 2, 15, 4, 1, 10, 13, 16, 3, 8],
    [7, 12, 11, 6, 13, 16, 1, 4, 3, 2, 5, 8, 15, 14, 9, 10],
    [7, 6, 11, 8, 5, 14, 9, 2, 15, 4, 3, 10, 13, 16, 1, 12],
    [7, 12, 5, 6, 11, 8, 9, 2, 15, 4, 1, 10, 13, 16, 3, 14],
    [7, 12, 11, 6, 13, 10, 1, 4, 3, 2, 5, 8, 9, 14, 15, 16],
    [8, 11, 12, 5, 14, 15, 2, 3, 4, 1, 6, 7, 16, 13, 10, 9],
    [8, 5, 12, 7, 6, 13, 10, 1, 16, 3, 4, 9, 14, 15, 2, 11],
    [8, 11, 6, 5, 12, 7, 10, 1, 16, 3, 2, 9, 14, 15, 4, 13],
    [8, 11, 12, 5, 14, 9, 2, 3, 4, 1, 6, 7, 10, 13, 16, 15],
    [9, 14, 3, 8, 5, 2, 11, 12, 1, 6, 7, 4, 15, 16, 13, 10],
    [9, 14, 5, 8, 11, 2, 15, 4, 3, 10, 1, 6, 13, 16, 7, 12],
    [9, 8, 5, 12, 11, 2, 15, 4, 1, 6, 7, 10, 13, 16, 3, 14],
    [9, 14, 15, 8, 3, 2, 5, 12, 11, 6, 1, 4, 7, 10, 13, 16],
    [10, 13, 6, 7, 12, 1, 16, 3, 4, 9, 2, 5, 14, 15, 8, 11],
    [10, 7, 6, 11, 12, 1, 16, 3, 2, 5, 8, 9, 14, 15, 4, 13],
    [10, 13, 16, 7, 4, 1, 6, 11, 12, 5, 2, 3, 8, 9, 14, 15],
    [11, 6, 5, 8, 9, 14, 15, 2, 1, 4, 3, 10, 13, 16, 7, 12],
    [11, 12, 5, 6, 7, 10, 13, 16, 1, 2, 3, 4, 9, 8, 15, 14],
    [11, 12, 7, 6, 13, 10, 1, 4, 3, 2, 5, 8, 9, 14, 15, 16],
    [12, 11, 6, 5, 8, 9, 14, 15, 2, 1, 4, 3, 10, 7, 16, 13],
    [12, 11, 8, 5, 14, 9, 2, 3, 4, 1, 6, 7, 10, 13, 16, 15],
    [13, 6, 5, 12, 11, 8, 9, 2, 15, 4, 1, 10, 7, 16, 3, 14],
    [13, 6, 7, 10, 1, 12, 11, 2, 5, 8, 3, 4, 9, 14, 15, 16],
    [14, 5, 8, 9, 2, 11, 12, 1, 6, 7, 4, 3, 10, 13, 16, 15],
    [15, 14, 3, 8, 5, 2, 9, 4, 13, 10, 1, 6, 11, 12, 7, 16]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_17 : ∀ a b : ℕ, 0<a → a<b → b≤17 → Admissible 17 a b → HasPrimeSumPath 17 a b := by
  apply certified_paths 17 [
    [1, 10, 13, 16, 7, 4, 9, 8, 15, 14, 5, 6, 11, 12, 17, 2, 3],
    [1, 12, 11, 6, 17, 2, 9, 8, 15, 4, 7, 10, 13, 16, 3, 14, 5],
    [1, 10, 13, 16, 3, 4, 9, 8, 15, 14, 5, 2, 11, 6, 17, 12, 7],
    [1, 10, 13, 4, 7, 16, 3, 8, 15, 14, 5, 6, 11, 12, 17, 2, 9],
    [1, 12, 17, 6, 5, 2, 9, 14, 15, 4, 7, 10, 13, 16, 3, 8, 11],
    [1, 10, 7, 16, 3, 4, 9, 8, 15, 14, 5, 2, 11, 12, 17, 6, 13],
    [1, 16, 13, 4, 7, 10, 3, 8, 9, 14, 5, 6, 11, 12, 17, 2, 15],
    [1, 12, 11, 6, 5, 2, 9, 8, 15, 4, 7, 10, 13, 16, 3, 14, 17],
    [3, 8, 11, 12, 17, 14, 9, 2, 15, 4, 1, 10, 7, 16, 13, 6, 5],
    [3, 10, 13, 16, 1, 4, 9, 8, 15, 14, 5, 2, 11, 6, 17, 12, 7],
    [3, 8, 11, 2, 5, 14, 15, 4, 13, 16, 1, 6, 17, 12, 7, 10, 9],
    [3, 8, 5, 12, 17, 14, 9, 2, 15, 4, 1, 10, 7, 16, 13, 6, 11],
    [3, 10, 7, 16, 1, 4, 9, 8, 15, 14, 5, 2, 11, 12, 17, 6, 13],
    [3, 8, 11, 2, 5, 14, 9, 4, 13, 10, 1, 6, 17, 12, 7, 16, 15],
    [3, 14, 5, 8, 9, 2, 11, 12, 1, 10, 7, 4, 15, 16, 13, 6, 17],
    [5, 12, 11, 6, 17, 14, 9, 8, 15, 2, 1, 4, 3, 10, 13, 16, 7],
    [5, 8, 11, 12, 17, 14, 15, 2, 3, 4, 1, 6, 7, 16, 13, 10, 9],
    [5, 8, 9, 14, 15, 2, 17, 12, 1, 4, 3, 10, 7, 16, 13, 6, 11],
    [5, 6, 11, 8, 9, 10, 7, 12, 17, 14, 3, 2, 1, 4, 15, 16, 13],
    [5, 8, 11, 12, 17, 14, 9, 2, 3, 4, 1, 6, 7, 10, 13, 16, 15],
    [5, 12, 11, 6, 7, 10, 13, 16, 1, 2, 3, 4, 9, 8, 15, 14, 17],
    [7, 10, 13, 4, 1, 16, 3, 8, 15, 14, 5, 6, 11, 12, 17, 2, 9],
    [7, 12, 17, 6, 5, 8, 9, 14, 15, 4, 13, 10, 1, 16, 3, 2, 11],
    [7, 10, 9, 4, 1, 16, 3, 8, 15, 14, 5, 2, 11, 12, 17, 6, 13],
    [7, 16, 13, 4, 1, 10, 3, 8, 9, 14, 5, 6, 11, 12, 17, 2, 15],
    [7, 12, 11, 6, 5, 8, 9, 14, 15, 4, 13, 10, 1, 16, 3, 2, 17],
    [9, 8, 5, 12, 17, 14, 15, 2, 3, 4, 1, 10, 7, 16, 13, 6, 11],
    [9, 10, 7, 4, 1, 16, 3, 8, 15, 14, 5, 2, 11, 12, 17, 6, 13],
    [9, 8, 11, 2, 5, 14, 17, 12, 1, 6, 7, 4, 3, 10, 13, 16, 15],
    [9, 14, 5, 8, 11, 12, 7, 6, 13, 10, 1, 4, 3, 16, 15, 2, 17],
    [11, 6, 17, 12, 5, 8, 9, 14, 15, 2, 1, 4, 3, 10, 7, 16, 13],
    [11, 8, 5, 12, 17, 14, 9, 2, 3, 4, 1, 6, 7, 10, 13, 16, 15],
    [11, 12, 5, 6, 7, 10, 13, 16, 1, 2, 3, 4, 9, 8, 15, 14, 17],
    [13, 16, 7, 4, 1, 10, 3, 8, 9, 14, 5, 6, 11, 12, 17, 2, 15],
    [13, 6, 11, 12, 5, 8, 9, 14, 15, 4, 7, 10, 1, 16, 3, 2, 17],
    [15, 14, 5, 8, 9, 2, 11, 12, 1, 4, 3, 10, 7, 16, 13, 6, 17]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_18 : ∀ a b : ℕ, 0<a → a<b → b≤18 → Admissible 18 a b → HasPrimeSumPath 18 a b := by
  apply certified_paths 18 [
    [1, 18, 11, 12, 17, 6, 5, 8, 9, 14, 15, 4, 7, 10, 13, 16, 3, 2],
    [1, 18, 13, 10, 7, 16, 3, 8, 9, 14, 5, 6, 11, 12, 17, 2, 15, 4],
    [1, 18, 11, 12, 17, 2, 5, 8, 9, 14, 15, 4, 3, 10, 7, 16, 13, 6],
    [1, 18, 11, 12, 5, 6, 17, 2, 9, 14, 15, 4, 7, 10, 13, 16, 3, 8],
    [1, 18, 13, 16, 7, 4, 3, 8, 15, 14, 5, 6, 11, 12, 17, 2, 9, 10],
    [1, 18, 11, 6, 17, 2, 5, 8, 9, 14, 15, 4, 3, 10, 13, 16, 7, 12],
    [1, 18, 5, 12, 17, 6, 11, 2, 9, 8, 15, 4, 7, 10, 13, 16, 3, 14],
    [1, 18, 13, 10, 7, 4, 3, 8, 9, 14, 5, 6, 11, 12, 17, 2, 15, 16],
    [1, 10, 13, 16, 7, 4, 3, 8, 9, 14, 15, 2, 5, 6, 17, 12, 11, 18],
    [2, 17, 14, 9, 8, 15, 4, 7, 10, 13, 6, 5, 12, 11, 18, 1, 16, 3],
    [2, 17, 12, 11, 18, 1, 6, 7, 10, 13, 16, 3, 4, 9, 8, 15, 14, 5],
    [2, 17, 12, 11, 6, 5, 18, 1, 10, 13, 16, 3, 8, 9, 14, 15, 4, 7],
    [2, 17, 14, 15, 8, 3, 4, 7, 16, 13, 6, 5, 12, 11, 18, 1, 10, 9],
    [2, 17, 12, 5, 18, 1, 6, 7, 10, 13, 16, 3, 4, 9, 14, 15, 8, 11],
    [2, 17, 6, 11, 18, 5, 12, 1, 10, 7, 16, 3, 8, 9, 14, 15, 4, 13],
    [2, 17, 14, 9, 8, 3, 4, 7, 10, 13, 6, 5, 12, 11, 18, 1, 16, 15],
    [2, 9, 14, 15, 8, 3, 4, 7, 10, 13, 16, 1, 6, 5, 18, 11, 12, 17],
    [3, 8, 9, 10, 7, 16, 13, 18, 1, 6, 11, 12, 5, 2, 17, 14, 15, 4],
    [3, 8, 11, 18, 5, 12, 17, 14, 9, 2, 15, 4, 1, 10, 7, 16, 13, 6],
    [3, 10, 9, 14, 15, 4, 7, 16, 13, 18, 1, 2, 5, 6, 17, 12, 11, 8],
    [3, 8, 9, 14, 15, 4, 7, 16, 13, 18, 5, 2, 11, 6, 17, 12, 1, 10],
    [3, 8, 11, 18, 5, 14, 17, 2, 9, 10, 1, 6, 13, 4, 15, 16, 7, 12],
    [3, 8, 9, 10, 7, 4, 15, 16, 13, 18, 1, 2, 5, 6, 11, 12, 17, 14],
    [3, 8, 15, 14, 9, 4, 7, 10, 13, 18, 5, 2, 11, 6, 17, 12, 1, 16],
    [3, 8, 11, 12, 5, 14, 17, 2, 9, 10, 1, 6, 7, 4, 15, 16, 13, 18],
    [4, 7, 12, 17, 6, 11, 18, 13, 10, 1, 16, 3, 2, 9, 8, 15, 14, 5],
    [4, 9, 10, 13, 16, 3, 8, 15, 14, 17, 2, 1, 6, 5, 18, 11, 12, 7],
    [4, 7, 10, 13, 16, 3, 8, 15, 14, 17, 6, 1, 12, 5, 18, 11, 2, 9],
    [4, 7, 12, 17, 6, 13, 18, 1, 10, 9, 2, 5, 14, 3, 16, 15, 8, 11],
    [4, 7, 10, 9, 8, 3, 16, 15, 14, 17, 2, 1, 6, 5, 12, 11, 18, 13],
    [4, 7, 16, 13, 10, 3, 8, 9, 14, 17, 6, 1, 12, 5, 18, 11, 2, 15],
    [4, 7, 12, 11, 6, 13, 18, 1, 10, 9, 2, 5, 8, 3, 16, 15, 14, 17],
    [5, 18, 11, 8, 9, 14, 17, 12, 7, 10, 13, 4, 3, 2, 15, 16, 1, 6],
    [5, 18, 11, 12, 17, 6, 7, 10, 13, 16, 1, 2, 3, 4, 9, 14, 15, 8],
    [5, 18, 13, 6, 7, 12, 11, 8, 9, 4, 1, 16, 15, 2, 17, 14, 3, 10],
    [5, 18, 11, 8, 9, 14, 17, 2, 15, 4, 3, 10, 1, 6, 13, 16, 7, 12],
    [5, 18, 11, 8, 9, 2, 15, 4, 3, 10, 13, 16, 1, 6, 7, 12, 17, 14],
    [5, 18, 13, 6, 7, 10, 1, 12, 11, 8, 3, 4, 9, 2, 17, 14, 15, 16],
    [5, 8, 11, 12, 17, 6, 7, 10, 13, 16, 3, 14, 9, 2, 15, 4, 1, 18],
    [6, 17, 12, 11, 18, 5, 8, 9, 14, 15, 2, 1, 4, 3, 10, 13, 16, 7],
    [6, 17, 14, 5, 8, 11, 12, 7, 10, 3, 2, 15, 16, 1, 18, 13, 4, 9],
    [6, 17, 12, 7, 10, 13, 18, 1, 16, 3, 4, 9, 2, 5, 14, 15, 8, 11],
    [6, 17, 12, 7, 10, 1, 16, 3, 4, 9, 14, 15, 2, 5, 8, 11, 18, 13],
    [6, 17, 14, 5, 8, 9, 2, 11, 12, 7, 4, 3, 10, 1, 18, 13, 16, 15],
    [6, 7, 12, 11, 18, 5, 8, 9, 14, 15, 4, 13, 10, 1, 16, 3, 2, 17],
    [7, 10, 9, 4, 3, 14, 15, 16, 13, 18, 1, 2, 5, 6, 17, 12, 11, 8],
    [7, 12, 17, 6, 11, 18, 13, 16, 1, 4, 3, 2, 5, 8, 15, 14, 9, 10],
    [7, 10, 9, 4, 13, 16, 1, 18, 11, 6, 17, 2, 3, 8, 15, 14, 5, 12],
    [7, 10, 9, 4, 3, 8, 15, 16, 13, 18, 1, 2, 5, 6, 11, 12, 17, 14],
    [7, 10, 13, 18, 1, 4, 3, 8, 9, 14, 5, 6, 11, 12, 17, 2, 15, 16],
    [7, 10, 13, 16, 1, 4, 3, 8, 9, 14, 15, 2, 5, 6, 17, 12, 11, 18],
    [8, 11, 18, 5, 12, 17, 14, 15, 2, 3, 4, 1, 6, 7, 16, 13, 10, 9],
    [8, 9, 10, 3, 14, 15, 2, 17, 12, 5, 18, 1, 4, 7, 16, 13, 6, 11],
    [8, 9, 10, 3, 4, 7, 16, 15, 14, 17, 2, 1, 6, 5, 12, 11, 18, 13],
    [8, 9, 14, 17, 2, 3, 4, 7, 10, 13, 6, 5, 12, 11, 18, 1, 16, 15],
    [8, 9, 14, 15, 2, 3, 4, 7, 10, 13, 16, 1, 6, 5, 18, 11, 12, 17],
    [9, 8, 3, 14, 15, 4, 7, 16, 13, 18, 5, 2, 11, 6, 17, 12, 1, 10],
    [9, 8, 11, 18, 5, 14, 17, 2, 15, 4, 3, 10, 1, 6, 13, 16, 7, 12],
    [9, 8, 15, 4, 3, 10, 7, 16, 13, 18, 1, 2, 5, 6, 11, 12, 17, 14],
    [9, 8, 15, 14, 3, 4, 7, 10, 13, 18, 5, 2, 11, 6, 17, 12, 1, 16],
    [9, 8, 11, 12, 5, 14, 17, 2, 15, 4, 3, 10, 1, 6, 7, 16, 13, 18],
    [10, 7, 12, 17, 6, 13, 18, 1, 16, 3, 4, 9, 2, 5, 14, 15, 8, 11],
    [10, 7, 16, 3, 4, 9, 8, 15, 14, 17, 2, 1, 6, 5, 12, 11, 18, 13],
    [10, 7, 16, 13, 4, 3, 8, 9, 14, 17, 6, 1, 12, 5, 18, 11, 2, 15],
    [10, 7, 12, 11, 6, 13, 18, 1, 16, 3, 4, 9, 2, 5, 8, 15, 14, 17],
    [11, 18, 5, 8, 9, 14, 17, 2, 15, 4, 3, 10, 1, 6, 13, 16, 7, 12],
    [11, 18, 5, 8, 9, 2, 15, 4, 3, 10, 13, 16, 1, 6, 7, 12, 17, 14],
    [11, 18, 13, 6, 7, 10, 1, 12, 17, 2, 5, 8, 3, 4, 9, 14, 15, 16],
    [11, 8, 5, 12, 17, 6, 7, 10, 13, 16, 3, 14, 9, 2, 15, 4, 1, 18],
    [12, 17, 6, 7, 10, 1, 16, 3, 4, 9, 14, 15, 2, 5, 8, 11, 18, 13],
    [12, 17, 14, 5, 8, 9, 2, 11, 18, 1, 6, 7, 4, 3, 10, 13, 16, 15],
    [12, 7, 6, 11, 18, 5, 8, 9, 14, 15, 4, 13, 10, 1, 16, 3, 2, 17],
    [13, 18, 5, 6, 17, 12, 11, 8, 9, 2, 15, 4, 1, 10, 7, 16, 3, 14],
    [13, 18, 11, 6, 7, 10, 1, 12, 17, 2, 5, 8, 3, 4, 9, 14, 15, 16],
    [13, 10, 7, 16, 1, 4, 3, 8, 9, 14, 15, 2, 5, 6, 17, 12, 11, 18],
    [14, 17, 12, 5, 8, 9, 2, 11, 18, 1, 6, 7, 4, 3, 10, 13, 16, 15],
    [14, 9, 8, 15, 2, 3, 4, 7, 10, 13, 16, 1, 6, 5, 18, 11, 12, 17],
    [15, 8, 3, 14, 9, 4, 7, 10, 13, 18, 5, 2, 11, 6, 17, 12, 1, 16],
    [15, 8, 11, 12, 5, 14, 17, 2, 9, 4, 3, 10, 1, 6, 7, 16, 13, 18],
    [16, 7, 12, 11, 6, 13, 18, 1, 10, 3, 4, 9, 2, 5, 8, 15, 14, 17],
    [17, 12, 11, 6, 5, 8, 9, 14, 15, 2, 1, 4, 3, 10, 7, 16, 13, 18]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_19 : ∀ a b : ℕ, 0<a → a<b → b≤19 → Admissible 19 a b → HasPrimeSumPath 19 a b := by
  apply certified_paths 19 [
    [1, 16, 7, 10, 13, 4, 19, 18, 11, 6, 17, 12, 5, 2, 9, 8, 15, 14, 3],
    [1, 18, 19, 12, 11, 6, 17, 2, 9, 8, 15, 4, 7, 10, 13, 16, 3, 14, 5],
    [1, 16, 13, 6, 17, 12, 11, 18, 19, 10, 3, 2, 5, 8, 9, 14, 15, 4, 7],
    [1, 10, 19, 18, 13, 4, 7, 16, 3, 8, 15, 14, 5, 6, 11, 12, 17, 2, 9],
    [1, 18, 19, 12, 17, 6, 5, 2, 9, 14, 15, 4, 7, 10, 13, 16, 3, 8, 11],
    [1, 16, 7, 6, 17, 12, 11, 18, 19, 10, 3, 2, 5, 8, 9, 14, 15, 4, 13],
    [1, 16, 7, 4, 13, 6, 17, 12, 19, 10, 3, 14, 9, 2, 5, 18, 11, 8, 15],
    [1, 6, 7, 12, 11, 18, 19, 10, 13, 16, 3, 4, 9, 2, 5, 8, 15, 14, 17],
    [1, 18, 11, 12, 17, 6, 5, 2, 9, 8, 15, 14, 3, 4, 7, 16, 13, 10, 19],
    [3, 8, 9, 14, 15, 2, 17, 6, 11, 12, 7, 16, 1, 4, 13, 10, 19, 18, 5],
    [3, 16, 13, 10, 19, 4, 9, 8, 15, 14, 17, 2, 1, 6, 5, 18, 11, 12, 7],
    [3, 8, 11, 2, 15, 14, 17, 6, 5, 12, 7, 16, 1, 4, 13, 18, 19, 10, 9],
    [3, 8, 9, 14, 15, 2, 17, 6, 5, 12, 7, 16, 1, 4, 13, 10, 19, 18, 11],
    [3, 16, 7, 10, 19, 4, 9, 8, 15, 14, 17, 2, 1, 6, 5, 12, 11, 18, 13],
    [3, 8, 9, 14, 17, 2, 5, 6, 11, 12, 7, 16, 1, 10, 13, 18, 19, 4, 15],
    [3, 14, 9, 8, 15, 2, 5, 6, 11, 18, 13, 16, 1, 4, 7, 10, 19, 12, 17],
    [3, 8, 9, 10, 7, 4, 13, 16, 15, 14, 17, 2, 1, 6, 5, 12, 11, 18, 19],
    [5, 6, 17, 12, 11, 8, 9, 14, 15, 2, 3, 16, 1, 4, 13, 18, 19, 10, 7],
    [5, 8, 11, 18, 19, 12, 17, 14, 15, 2, 3, 4, 1, 6, 7, 16, 13, 10, 9],
    [5, 8, 9, 14, 15, 2, 17, 6, 7, 12, 19, 4, 3, 10, 1, 16, 13, 18, 11],
    [5, 18, 19, 10, 7, 6, 11, 12, 17, 14, 9, 8, 3, 2, 1, 4, 15, 16, 13],
    [5, 8, 9, 14, 17, 2, 3, 16, 7, 6, 11, 12, 1, 10, 13, 18, 19, 4, 15],
    [5, 14, 9, 8, 15, 2, 3, 16, 7, 4, 13, 6, 11, 18, 1, 10, 19, 12, 17],
    [5, 18, 11, 8, 9, 14, 15, 2, 17, 12, 1, 6, 7, 4, 3, 16, 13, 10, 19],
    [7, 10, 19, 4, 13, 16, 3, 8, 15, 14, 17, 6, 1, 12, 5, 18, 11, 2, 9],
    [7, 6, 17, 12, 19, 18, 5, 8, 9, 14, 15, 4, 13, 10, 1, 16, 3, 2, 11],
    [7, 16, 15, 4, 19, 10, 3, 8, 9, 14, 17, 2, 1, 6, 5, 12, 11, 18, 13],
    [7, 16, 13, 4, 19, 10, 3, 8, 9, 14, 17, 6, 1, 12, 5, 18, 11, 2, 15],
    [7, 6, 11, 12, 19, 18, 5, 8, 9, 14, 15, 4, 13, 10, 1, 16, 3, 2, 17],
    [7, 10, 9, 4, 13, 16, 3, 8, 15, 14, 17, 2, 1, 6, 5, 12, 11, 18, 19],
    [9, 8, 15, 14, 17, 2, 3, 16, 7, 4, 13, 6, 5, 12, 1, 10, 19, 18, 11],
    [9, 8, 11, 18, 19, 10, 3, 4, 7, 16, 15, 14, 5, 2, 1, 12, 17, 6, 13],
    [9, 8, 11, 2, 17, 14, 3, 16, 7, 6, 5, 12, 1, 10, 13, 18, 19, 4, 15],
    [9, 14, 15, 8, 3, 2, 5, 6, 11, 18, 13, 16, 1, 4, 7, 10, 19, 12, 17],
    [9, 8, 11, 18, 5, 12, 17, 14, 15, 2, 3, 4, 1, 6, 7, 16, 13, 10, 19],
    [11, 18, 19, 10, 7, 6, 17, 12, 1, 16, 3, 2, 5, 8, 9, 14, 15, 4, 13],
    [11, 8, 9, 14, 17, 2, 3, 16, 7, 6, 5, 12, 1, 10, 13, 18, 19, 4, 15],
    [11, 6, 7, 12, 19, 18, 5, 8, 9, 14, 15, 4, 13, 10, 1, 16, 3, 2, 17],
    [11, 18, 13, 6, 17, 12, 5, 8, 9, 14, 15, 2, 1, 4, 3, 16, 7, 10, 19],
    [13, 16, 7, 4, 19, 10, 3, 8, 9, 14, 17, 6, 1, 12, 5, 18, 11, 2, 15],
    [13, 6, 7, 16, 15, 14, 3, 4, 9, 8, 5, 2, 11, 18, 1, 10, 19, 12, 17],
    [13, 18, 11, 6, 17, 12, 5, 8, 9, 14, 15, 2, 1, 4, 3, 16, 7, 10, 19],
    [15, 14, 9, 8, 3, 2, 5, 6, 11, 18, 13, 16, 1, 4, 7, 10, 19, 12, 17],
    [15, 8, 9, 14, 17, 2, 3, 4, 7, 10, 13, 16, 1, 6, 5, 12, 11, 18, 19],
    [17, 12, 7, 6, 11, 18, 5, 8, 9, 14, 15, 2, 1, 4, 3, 16, 13, 10, 19]]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma paths_20 : ∀ a b : ℕ, 0<a → a<b → b≤20 → Admissible 20 a b → HasPrimeSumPath 20 a b := by
  apply certified_paths 20 [
    [1, 16, 15, 8, 3, 14, 5, 18, 11, 20, 9, 4, 13, 6, 7, 10, 19, 12, 17, 2],
    [1, 16, 7, 6, 13, 10, 19, 18, 5, 12, 11, 8, 15, 2, 3, 14, 17, 20, 9, 4],
    [1, 16, 7, 10, 13, 18, 19, 4, 15, 8, 3, 14, 5, 12, 11, 2, 9, 20, 17, 6],
    [1, 16, 15, 14, 3, 20, 9, 2, 17, 6, 5, 12, 7, 4, 13, 10, 19, 18, 11, 8],
    [1, 16, 7, 6, 13, 18, 19, 4, 15, 8, 3, 14, 5, 12, 11, 2, 17, 20, 9, 10],
    [1, 16, 7, 6, 13, 10, 19, 18, 5, 8, 11, 20, 3, 4, 9, 2, 15, 14, 17, 12],
    [1, 16, 15, 8, 3, 20, 9, 2, 17, 6, 11, 12, 7, 4, 13, 10, 19, 18, 5, 14],
    [1, 18, 13, 6, 7, 10, 19, 4, 15, 8, 5, 12, 11, 2, 9, 14, 17, 20, 3, 16],
    [1, 16, 13, 6, 7, 10, 19, 4, 15, 8, 3, 14, 5, 12, 17, 2, 9, 20, 11, 18],
    [1, 16, 7, 6, 13, 10, 19, 18, 11, 12, 17, 2, 5, 8, 3, 4, 15, 14, 9, 20],
    [2, 15, 8, 5, 14, 9, 20, 17, 6, 11, 12, 7, 16, 1, 4, 13, 18, 19, 10, 3],
    [2, 15, 8, 9, 14, 17, 20, 3, 16, 7, 4, 13, 6, 11, 12, 1, 10, 19, 18, 5],
    [2, 15, 16, 13, 4, 19, 10, 1, 18, 5, 6, 11, 8, 3, 14, 9, 20, 17, 12, 7],
    [2, 15, 8, 5, 14, 17, 20, 3, 16, 7, 4, 13, 6, 11, 12, 1, 18, 19, 10, 9],
    [2, 15, 8, 5, 14, 9, 20, 17, 6, 7, 12, 19, 4, 3, 10, 1, 16, 13, 18, 11],
    [2, 15, 16, 7, 4, 19, 10, 1, 18, 5, 12, 11, 8, 3, 14, 9, 20, 17, 6, 13],
    [2, 17, 14, 5, 8, 9, 20, 3, 16, 7, 6, 11, 12, 1, 10, 13, 18, 19, 4, 15],
    [2, 15, 14, 5, 8, 9, 20, 3, 16, 7, 4, 13, 6, 11, 18, 1, 10, 19, 12, 17],
    [2, 15, 8, 5, 14, 9, 20, 17, 12, 11, 18, 1, 6, 7, 4, 3, 16, 13, 10, 19],
    [3, 20, 9, 8, 15, 14, 17, 2, 5, 6, 11, 12, 7, 16, 1, 10, 13, 18, 19, 4],
    [3, 20, 17, 14, 5, 8, 9, 2, 11, 12, 7, 10, 19, 18, 1, 4, 15, 16, 13, 6],
    [3, 20, 9, 14, 15, 16, 7, 4, 13, 10, 19, 18, 1, 2, 5, 6, 17, 12, 11, 8],
    [3, 20, 9, 8, 11, 2, 15, 14, 17, 6, 5, 12, 7, 16, 1, 4, 13, 18, 19, 10],
    [3, 20, 17, 14, 5, 8, 9, 2, 11, 6, 7, 10, 19, 18, 13, 4, 15, 16, 1, 12],
    [3, 20, 17, 2, 9, 8, 15, 16, 7, 4, 13, 10, 19, 12, 1, 6, 11, 18, 5, 14],
    [3, 20, 17, 14, 15, 8, 9, 2, 5, 6, 11, 12, 7, 4, 1, 10, 19, 18, 13, 16],
    [3, 20, 11, 8, 5, 14, 9, 2, 15, 16, 13, 4, 19, 10, 7, 6, 17, 12, 1, 18],
    [3, 8, 9, 14, 15, 16, 7, 4, 13, 10, 19, 18, 1, 2, 5, 6, 11, 12, 17, 20],
    [4, 19, 18, 13, 6, 7, 10, 1, 12, 11, 8, 9, 20, 17, 2, 3, 16, 15, 14, 5],
    [4, 19, 10, 13, 16, 15, 8, 3, 14, 9, 20, 17, 2, 1, 6, 5, 18, 11, 12, 7],
    [4, 19, 10, 7, 12, 1, 16, 13, 18, 5, 6, 11, 8, 15, 2, 3, 14, 17, 20, 9],
    [4, 19, 18, 13, 6, 7, 10, 1, 12, 5, 8, 9, 20, 17, 14, 3, 16, 15, 2, 11],
    [4, 19, 18, 1, 10, 7, 16, 15, 8, 3, 14, 9, 20, 11, 2, 5, 12, 17, 6, 13],
    [4, 19, 18, 13, 16, 7, 10, 1, 6, 5, 12, 11, 8, 3, 2, 9, 20, 17, 14, 15],
    [4, 19, 12, 7, 6, 13, 10, 1, 16, 15, 14, 3, 20, 9, 8, 5, 18, 11, 2, 17],
    [4, 7, 10, 13, 16, 15, 8, 3, 14, 9, 20, 17, 2, 1, 6, 5, 12, 11, 18, 19],
    [5, 8, 11, 18, 13, 16, 7, 12, 19, 10, 1, 4, 15, 2, 3, 14, 9, 20, 17, 6],
    [5, 14, 15, 16, 3, 20, 9, 2, 17, 6, 7, 4, 13, 10, 1, 12, 19, 18, 11, 8],
    [5, 8, 9, 14, 15, 2, 3, 20, 17, 6, 11, 12, 7, 16, 1, 4, 13, 18, 19, 10],
    [5, 8, 11, 18, 19, 10, 7, 6, 13, 16, 1, 4, 15, 2, 3, 14, 9, 20, 17, 12],
    [5, 8, 15, 16, 3, 20, 9, 2, 11, 18, 13, 4, 19, 10, 1, 6, 7, 12, 17, 14],
    [5, 8, 15, 14, 3, 20, 9, 2, 17, 6, 11, 12, 7, 4, 1, 10, 19, 18, 13, 16],
    [5, 8, 11, 20, 9, 14, 15, 2, 17, 6, 13, 16, 3, 4, 1, 10, 7, 12, 19, 18],
    [5, 8, 9, 14, 15, 2, 17, 6, 11, 12, 7, 16, 1, 18, 13, 4, 19, 10, 3, 20],
    [6, 13, 16, 15, 4, 19, 10, 1, 18, 5, 8, 3, 14, 9, 2, 11, 20, 17, 12, 7],
    [6, 7, 10, 13, 16, 1, 4, 19, 18, 5, 12, 11, 8, 15, 2, 3, 14, 17, 20, 9],
    [6, 7, 12, 17, 20, 9, 8, 5, 14, 15, 2, 3, 16, 1, 4, 13, 10, 19, 18, 11],
    [6, 7, 16, 15, 4, 19, 10, 1, 12, 17, 14, 3, 20, 9, 2, 5, 8, 11, 18, 13],
    [6, 7, 16, 13, 4, 19, 10, 1, 18, 5, 12, 11, 8, 3, 2, 9, 20, 17, 14, 15],
    [6, 7, 12, 19, 10, 13, 16, 1, 18, 5, 14, 15, 4, 3, 2, 9, 8, 11, 20, 17],
    [6, 7, 10, 13, 16, 1, 18, 5, 12, 11, 8, 15, 2, 17, 14, 3, 20, 9, 4, 19],
    [7, 16, 15, 14, 3, 20, 9, 4, 13, 10, 19, 18, 1, 2, 5, 6, 17, 12, 11, 8],
    [7, 16, 13, 6, 1, 18, 19, 4, 15, 8, 3, 14, 5, 12, 11, 2, 17, 20, 9, 10],
    [7, 16, 13, 6, 17, 20, 11, 18, 19, 10, 1, 4, 3, 2, 9, 8, 15, 14, 5, 12],
    [7, 16, 15, 8, 3, 20, 9, 4, 13, 10, 19, 18, 1, 2, 5, 6, 11, 12, 17, 14],
    [7, 6, 13, 10, 19, 18, 1, 4, 15, 8, 5, 12, 11, 2, 9, 14, 17, 20, 3, 16],
    [7, 16, 13, 6, 1, 10, 19, 4, 15, 8, 3, 14, 5, 12, 17, 2, 9, 20, 11, 18],
    [7, 16, 13, 6, 17, 12, 11, 18, 19, 10, 1, 4, 3, 2, 5, 8, 15, 14, 9, 20],
    [8, 15, 14, 5, 2, 17, 20, 3, 16, 7, 4, 13, 6, 11, 12, 1, 18, 19, 10, 9],
    [8, 15, 14, 5, 18, 19, 12, 17, 20, 9, 2, 3, 4, 1, 10, 7, 16, 13, 6, 11],
    [8, 15, 16, 7, 4, 19, 10, 3, 14, 9, 20, 17, 2, 1, 6, 5, 12, 11, 18, 13],
    [8, 5, 14, 9, 20, 17, 2, 3, 16, 7, 6, 11, 12, 1, 10, 13, 18, 19, 4, 15],
    [8, 15, 14, 5, 2, 9, 20, 3, 16, 7, 4, 13, 6, 11, 18, 1, 10, 19, 12, 17],
    [8, 15, 14, 5, 18, 11, 12, 17, 20, 9, 2, 3, 4, 1, 6, 7, 16, 13, 10, 19],
    [9, 20, 17, 14, 3, 8, 15, 2, 5, 6, 11, 12, 7, 16, 1, 4, 13, 18, 19, 10],
    [9, 20, 17, 14, 5, 8, 11, 2, 15, 16, 3, 4, 7, 6, 1, 10, 13, 18, 19, 12],
    [9, 20, 17, 2, 15, 8, 3, 16, 7, 4, 13, 10, 19, 12, 1, 6, 11, 18, 5, 14],
    [9, 20, 17, 14, 15, 8, 3, 2, 5, 6, 11, 12, 7, 4, 1, 10, 19, 18, 13, 16],
    [9, 20, 11, 8, 5, 14, 15, 2, 17, 6, 13, 16, 3, 4, 1, 10, 7, 12, 19, 18],
    [9, 8, 11, 18, 19, 10, 13, 4, 3, 14, 15, 16, 7, 6, 1, 2, 5, 12, 17, 20],
    [10, 19, 18, 13, 6, 7, 12, 1, 16, 15, 4, 3, 8, 5, 2, 9, 14, 17, 20, 11],
    [10, 19, 18, 1, 16, 7, 4, 15, 8, 3, 14, 9, 20, 11, 2, 5, 12, 17, 6, 13],
    [10, 19, 18, 13, 16, 7, 4, 1, 6, 5, 12, 11, 8, 3, 2, 9, 20, 17, 14, 15],
    [10, 19, 12, 7, 6, 13, 16, 1, 18, 5, 14, 15, 4, 3, 2, 9, 8, 11, 20, 17],
    [10, 7, 12, 17, 20, 9, 14, 3, 4, 13, 16, 15, 8, 5, 2, 1, 6, 11, 18, 19],
    [11, 20, 17, 6, 7, 16, 13, 18, 19, 10, 1, 4, 3, 2, 9, 8, 15, 14, 5, 12],
    [11, 20, 17, 6, 5, 8, 9, 2, 15, 16, 7, 12, 1, 18, 13, 4, 19, 10, 3, 14],
    [11, 20, 17, 6, 7, 12, 19, 18, 13, 10, 1, 4, 3, 2, 5, 8, 9, 14, 15, 16],
    [11, 20, 17, 6, 13, 16, 7, 12, 19, 10, 1, 4, 3, 2, 9, 8, 15, 14, 5, 18],
    [11, 8, 9, 14, 15, 2, 17, 6, 5, 12, 7, 16, 1, 18, 13, 4, 19, 10, 3, 20],
    [12, 19, 18, 5, 6, 7, 10, 1, 16, 15, 8, 11, 2, 17, 14, 3, 20, 9, 4, 13],
    [12, 19, 18, 5, 8, 11, 20, 17, 14, 9, 2, 3, 4, 1, 6, 7, 10, 13, 16, 15],
    [12, 19, 18, 5, 14, 15, 8, 11, 20, 9, 2, 3, 4, 1, 10, 7, 16, 13, 6, 17],
    [12, 7, 10, 13, 16, 1, 18, 5, 6, 11, 8, 15, 2, 17, 14, 3, 20, 9, 4, 19],
    [13, 16, 15, 8, 3, 20, 9, 4, 7, 10, 19, 18, 1, 2, 5, 6, 11, 12, 17, 14],
    [13, 18, 19, 10, 7, 4, 1, 6, 5, 12, 11, 8, 15, 2, 9, 14, 17, 20, 3, 16],
    [13, 16, 7, 6, 1, 10, 19, 4, 15, 8, 3, 14, 5, 12, 17, 2, 9, 20, 11, 18],
    [13, 16, 7, 6, 17, 12, 11, 18, 19, 10, 1, 4, 3, 2, 5, 8, 15, 14, 9, 20],
    [14, 17, 20, 9, 8, 3, 2, 5, 6, 11, 12, 7, 16, 1, 10, 13, 18, 19, 4, 15],
    [14, 15, 8, 5, 2, 9, 20, 3, 16, 7, 4, 13, 6, 11, 18, 1, 10, 19, 12, 17],
    [14, 15, 8, 5, 18, 11, 12, 17, 20, 9, 2, 3, 4, 1, 6, 7, 16, 13, 10, 19],
    [15, 8, 3, 14, 5, 2, 9, 20, 17, 6, 11, 12, 7, 4, 1, 10, 19, 18, 13, 16],
    [15, 8, 5, 14, 9, 20, 11, 2, 17, 6, 13, 16, 3, 4, 1, 10, 7, 12, 19, 18],
    [15, 8, 9, 14, 17, 2, 3, 16, 7, 4, 13, 10, 19, 12, 1, 6, 5, 18, 11, 20],
    [16, 7, 6, 13, 10, 19, 12, 1, 18, 5, 14, 15, 4, 3, 2, 9, 8, 11, 20, 17],
    [16, 7, 10, 13, 18, 1, 4, 15, 8, 3, 14, 9, 20, 11, 2, 5, 6, 17, 12, 19],
    [17, 20, 11, 6, 13, 16, 7, 12, 19, 10, 1, 4, 3, 2, 9, 8, 15, 14, 5, 18],
    [17, 14, 9, 8, 15, 2, 3, 16, 7, 4, 13, 10, 19, 12, 1, 6, 5, 18, 11, 20],
    [18, 13, 10, 7, 16, 1, 4, 15, 8, 3, 14, 9, 20, 11, 2, 5, 6, 17, 12, 19],
    [19, 18, 11, 8, 5, 12, 17, 6, 7, 10, 13, 16, 1, 2, 3, 4, 15, 14, 9, 20]]
  · decide +kernel
  · decide +kernel

lemma small_canonical {n a b : ℕ} (hn : 7≤n) (hn' : n≤20) (ha : 0<a) (hab : a<b)
    (hb : b≤n) (hA : Admissible n a b) : HasPrimeSumPath n a b := by
  interval_cases n
  · exact paths_7 a b ha hab hb hA
  · exact paths_8 a b ha hab hb hA
  · exact paths_9 a b ha hab hb hA
  · exact paths_10 a b ha hab hb hA
  · exact paths_11 a b ha hab hb hA
  · exact paths_12 a b ha hab hb hA
  · exact paths_13 a b ha hab hb hA
  · exact paths_14 a b ha hab hb hA
  · exact paths_15 a b ha hab hb hA
  · exact paths_16 a b ha hab hb hA
  · exact paths_17 a b ha hab hb hA
  · exact paths_18 a b ha hab hb hA
  · exact paths_19 a b ha hab hb hA
  · exact paths_20 a b ha hab hb hA

/-- At odd orders it suffices to connect two interior odd labels, each of which
has a prime-sum neighbor that does not also join the greatest label. -/
def H1 : Prop := ∀ n a b : ℕ, 21 ≤ n → Odd n → 0 < a → a < b → b < n →
  Odd a → Odd b →
  (∃ u : ℕ, 0 < u ∧ u < n ∧ u ≠ a ∧ (u+a).Prime ∧ ¬(u+n).Prime) →
  (∃ u : ℕ, 0 < u ∧ u < n ∧ u ≠ b ∧ (u+b).Prime ∧ ¬(u+n).Prime) → HasPrimeSumPath n a b

/-- At even orders both labels are interior. When the two largest labels join,
the odd label is also strictly below the second largest. The even label has
a prime-sum neighbor that does not also join the greatest label. -/
def H2 : Prop := ∀ n a b : ℕ, 21 ≤ n → Even n → 0 < a → a < n → 0 < b → b < n →
  Odd a → Even b → (a+1 ≠ n ∨ ¬ (2*n-1).Prime) →
  (∃ u : ℕ, 0 < u ∧ u < n ∧ u ≠ b ∧ (u+b).Prime ∧ ¬(u+n).Prime) → HasPrimeSumPath n a b

theorem main : H1 → H2 → type_of% @OMA.S_mo_450427.main := by
  intro h1 h2
  have all_paths (n : ℕ) :
      ∀ a b : ℕ, 2 ≤ n → 0 < a → a ≤ n → 0 < b → b ≤ n → a ≠ b →
        Admissible n a b → HasPrimeSumPath n a b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hn ha han hb hbn hab ad
      by_cases h6 : n ≤ 6
      · exact (iff_of_le_six hn h6 (Finset.mem_Icc.mpr ⟨ha,han⟩) (Finset.mem_Icc.mpr ⟨hb,hbn⟩) hab).mpr ad
      by_cases h20 : n ≤ 20
      · rcases lt_or_gt_of_ne hab with lt | gt
        · exact small_canonical (by omega) h20 ha lt hbn ad
        · exact hasPrimeSumPath_symm (small_canonical (by omega) h20 hb gt han (admissible_symm.mp ad))
      have hn21 : 21 ≤ n := by omega
      have top (d : ℕ) (hd : 0<d) (hdn : d<n) (hdo : Odd d) : HasPrimeSumPath n d n := by
        have neighbor : ∃ c, 1 ≤ c ∧ c<n ∧ c≠d ∧ (c+n).Prime := by
          rcases Nat.even_or_odd n with en | on
          · have seed := h2 n 1 2 hn21 en (by decide) (by omega) (by decide) (by omega)
              (by decide) (by decide) (Or.inl (by omega)) (two_witness hn21)
            exact choose_neighbor hn (by omega) (by omega) seed d
          · obtain ⟨p,hp,hl,hu⟩ := Nat.bertrand n (by omega)
            have op := hp.eq_two_or_odd.resolve_left (by omega)
            simp only [Nat.odd_iff] at op hdo on
            exact ⟨p-n, by omega, by omega, by omega, by simpa only [show p-n+n=p by omega] using hp⟩
        obtain ⟨c,hc,hcn,hcd,hp⟩ := neighbor
        have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
        have adm : Admissible (n-1) d c := by
          unfold Admissible
          simp only [Nat.odd_iff,Nat.even_iff] at hdo ⊢
          refine ⟨by omega,fun e => by omega,fun e => by omega⟩
        have old := ih (n-1) (by omega) d c (by omega) hd (by omega) hc (by omega) (Ne.symm hcd) adm
        have eqn : n-1+1=n := by omega
        simpa only [eqn] using extend_top old (show (c+(n-1+1)).Prime by simpa only [eqn] using hp)
      have rotate (u v : ℕ) (up : 0<u) (ul : u<n) (ou : Odd u) (vp : 0<v) (vl : v≤n)
          (huv : u≠v) (hw : ¬ ∃ k : ℕ, 0<k ∧ k<n ∧ k≠v ∧ (k+v).Prime ∧ ¬(k+n).Prime) :
          HasPrimeSumPath n u v := by
        apply rotate_end hn (top u up ul ou) vp vl huv
        intro k kp kl kne hp
        by_contra h
        exact hw ⟨k,kp,kl,kne,hp,h⟩
      have ep (o e : ℕ) (en : Even n) (ho : Odd o) (he : Even e) (op : 0<o) (epos : 0<e)
          (om : o≤n) (em : e≤n) : HasPrimeSumPath n o e := by
        have oln : o<n := by simp only [Nat.odd_iff,Nat.even_iff] at ho en; omega
        by_cases eqe : e=n
        · subst e; exact top o op oln ho
        by_cases rest : o+1 ≠ n ∨ ¬ (2*n-1).Prime
        · by_cases w : ∃ k : ℕ, 0<k ∧ k<n ∧ k≠e ∧ (k+e).Prime ∧ ¬(k+n).Prime
          · exact h2 n o e hn21 en op oln epos (by omega) ho he rest w
          · have ne : o ≠ e := by simp only [Nat.odd_iff,Nat.even_iff] at ho he; omega
            exact rotate o e op oln ho epos em ne w
        push Not at rest
        obtain ⟨c,hc,hcn,hco,hp⟩ := even_top_neighbor (by omega) en
        have hepar := Nat.even_iff.mp he
        have hcpar := Nat.odd_iff.mp hco
        have hnpar := Nat.even_iff.mp en
        have adm : Admissible (n-2) e c := by
          unfold Admissible
          simp only [Nat.odd_iff,Nat.even_iff]
          refine ⟨by omega,fun h => by omega,fun h => by omega⟩
        have old := ih (n-2) (by omega) e c (by omega) epos (by omega) hc hcn (by omega) adm
        have t : n-2+2=n := by omega
        have u : n-2+1=o := by omega
        apply hasPrimeSumPath_symm
        simpa only [t,u] using extend_two old (by simpa only [t] using hp)
          (show ((n-2+2)+(n-2+1)).Prime by simpa only [show (n-2+2)+(n-2+1)=2*n-1 by omega] using rest.2)
      rcases ad.1 with ⟨on,oa,ob⟩ | ⟨en,hpar⟩
      · have oddcase (u v : ℕ) (up : 0<u) (hlt : u<v) (hv : v≤n) (ou : Odd u) (ov : Odd v) :
            HasPrimeSumPath n u v := by
          rcases lt_or_eq_of_le hv with lt | rfl
          · by_cases wu : ∃ k : ℕ, 0<k ∧ k<n ∧ k≠u ∧ (k+u).Prime ∧ ¬(k+n).Prime
            · by_cases wv : ∃ k : ℕ, 0<k ∧ k<n ∧ k≠v ∧ (k+v).Prime ∧ ¬(k+n).Prime
              · exact h1 n u v hn21 on up hlt lt ou ov wu wv
              · exact rotate u v up (by omega) ou (by omega) hv (by omega) wv
            · exact hasPrimeSumPath_symm (rotate v u (by omega) lt ov up (by omega) (by omega) wu)
          · exact top u up hlt ou
        rcases lt_or_gt_of_ne hab with lt | gt
        · exact oddcase a b ha lt hbn oa ob
        · exact hasPrimeSumPath_symm (oddcase b a hb gt han ob oa)
      · by_cases oa : Odd a
        · exact ep a b en oa (hpar.mp oa) ha hb han hbn
        · have ob : Odd b := by simp only [Nat.odd_iff,Nat.even_iff] at hpar oa ⊢; omega
          have ea : Even a := by simp only [Nat.odd_iff,Nat.even_iff] at oa ⊢; omega
          exact hasPrimeSumPath_symm (ep b a en ob ea hb ha hbn han)
  intro n a b hn ha hb hab
  obtain ⟨ap,an⟩ := Finset.mem_Icc.mp ha
  obtain ⟨bp,bn⟩ := Finset.mem_Icc.mp hb
  exact ⟨admissible_of_hasPrimeSumPath hn, all_paths n a b hn ap an bp bn hab⟩

end OMA.R_mo_450427_R2
