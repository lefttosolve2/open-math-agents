import OMAStatements.S_oeis_a376839

-- Problem: oeis-a376839
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a376839.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A376839

open OMA.S_oeis_a376839 Classical

theorem tab_len (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

theorem at_succ (n : ℕ) : a (n+1) = next (tab n) := by
  simp [a, tab, List.getD, tab_len]

theorem a_one : a 1 = 1 := by
  rw [show 1 = 0 + 1 by rfl, at_succ]
  simp [tab, next]

def Seen (n v : ℕ) := ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = v

theorem mem_tab (n v : ℕ) : v ∈ tab n ↔ Seen n v := by
  induction n with
  | zero => simp [Seen, tab]
  | succ n ih =>
    rw [tab, List.mem_append, List.mem_singleton, ih, ← at_succ]
    constructor
    · rintro (⟨i, hi, hin, hv⟩ | rfl)
      · exact ⟨i, hi, by omega, hv⟩
      · exact ⟨n+1, by omega, le_rfl, rfl⟩
    · rintro ⟨i, hi, hin, rfl⟩
      rcases Nat.lt_or_eq_of_le hin with h | rfl
      · exact Or.inl ⟨i, hi, by omega, rfl⟩
      · exact Or.inr rfl

theorem list_bound (l : List ℕ) : ∃ B : ℕ, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max x B, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left _ _
    · exact (hB y hy).trans (le_max_right _ _)

noncomputable def gap (x : ℕ) := sInf {p : ℕ | p.Prime ∧ ¬p ∣ x}

theorem gap_spec {x : ℕ} (hx : 0 < x) : (gap x).Prime ∧ ¬gap x ∣ x := by
  apply Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬p ∣ x})
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (x+1)
  exact ⟨p, hprime, fun hd => by have := Nat.le_of_dvd hx hd; omega⟩

theorem gap_le {x p : ℕ} (hp : p.Prime) (hn : ¬p ∣ x) : gap x ≤ p :=
  Nat.sInf_le (show p ∈ {k : ℕ | k.Prime ∧ ¬k ∣ x} from ⟨hp, hn⟩)

theorem next_form {n : ℕ} (hn : 1 ≤ n) :
    a (n+1) = if KernelPrimorial (a n) then sInf {q : ℕ | q.Prime ∧ q ∉ tab n}
      else sInf {m : ℕ | 1 ≤ m ∧ gap (a n) ∣ m ∧ m ∉ tab n} := by
  classical
  rw [at_succ]
  simp [next, tab_len, show n ≠ 0 by omega, a, gap]

theorem prime_available (n : ℕ) : ({q : ℕ | q.Prime ∧ q ∉ tab n} : Set ℕ).Nonempty := by
  obtain ⟨B, hB⟩ := list_bound (tab n)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (B+1)
  exact ⟨p, hprime, fun hm => by have := hB _ hm; omega⟩

theorem multiple_available (n p : ℕ) (hp : 0 < p) :
    ({m : ℕ | 1 ≤ m ∧ p ∣ m ∧ m ∉ tab n} : Set ℕ).Nonempty := by
  obtain ⟨B, hB⟩ := list_bound (tab n)
  have ht : B < p * (B+1) := by nlinarith [Nat.mul_le_mul_right (B+1) hp]
  exact ⟨p * (B+1), by omega, dvd_mul_right _ _, fun hm => (Nat.not_le_of_gt ht) (hB _ hm)⟩

theorem fresh_step {n : ℕ} (hn : 1 ≤ n) (ha : 0 < a n) :
    0 < a (n+1) ∧ a (n+1) ∉ tab n := by
  classical
  rw [next_form hn]
  split_ifs with hk
  · obtain ⟨h, h'⟩ := Nat.sInf_mem (prime_available n)
    exact ⟨h.pos, h'⟩
  · obtain ⟨h, _, h'⟩ := Nat.sInf_mem (multiple_available n _ (gap_spec ha).1.pos)
    exact ⟨h, h'⟩

theorem a_pos {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i = 0
    · subst i; simp [a_one]
    · exact (fresh_step (by omega : 1 ≤ i) (ih (by omega))).1

theorem not_seen_next {n : ℕ} (hn : 1 ≤ n) : ¬Seen n (a (n+1)) :=
  fun hs => (fresh_step hn (a_pos hn)).2 ((mem_tab _ _).mpr hs)

theorem a_inj_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro he
  exact not_seen_next (by omega : 1 ≤ n) ⟨i, hi, by omega, he⟩

theorem a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : a i = a j → i = j := by
  intro he
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (a_inj_lt hi h he)
  · exact h
  · exact False.elim (a_inj_lt hj h he.symm)

theorem kernel_step {n : ℕ} (hn : 1 ≤ n) (hk : KernelPrimorial (a n)) :
    (a (n+1)).Prime ∧ ∀ q : ℕ, q.Prime → ¬Seen n q → a (n+1) ≤ q := by
  classical
  rw [next_form hn, if_pos hk]
  exact ⟨(Nat.sInf_mem (prime_available n)).1, fun q hp hs =>
    Nat.sInf_le (show q ∈ {k : ℕ | k.Prime ∧ k ∉ tab n} from ⟨hp, fun h => hs ((mem_tab _ _).mp h)⟩)⟩

theorem multi_step {n : ℕ} (hn : 1 ≤ n) (hk : ¬KernelPrimorial (a n)) :
    gap (a n) ∣ a (n+1) ∧
      ∀ t : ℕ, 0 < t → gap (a n) ∣ t → ¬Seen n t → a (n+1) ≤ t := by
  classical
  rw [next_form hn, if_neg hk]
  exact ⟨(Nat.sInf_mem (multiple_available n _ (gap_spec (a_pos hn)).1.pos)).2.1,
    fun t ht hd hs => Nat.sInf_le (show t ∈ {m : ℕ | 1 ≤ m ∧ gap (a n) ∣ m ∧ m ∉ tab n}
      from ⟨ht, hd, fun h => hs ((mem_tab _ _).mp h)⟩)⟩

def prodLt (q : ℕ) := ((Finset.range q).filter Nat.Prime).prod id

theorem prodLt_pos (q : ℕ) : 0 < prodLt q := by
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

theorem dvd_prodLt {p q : ℕ} (hp : p.Prime) : p ∣ prodLt q ↔ p < q := by
  classical
  unfold prodLt
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨r, hr, hd⟩
    obtain ⟨hrq, hrp⟩ := Finset.mem_filter.mp hr
    have he : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp hd
    simpa [he] using Finset.mem_range.mp hrq
  · intro h
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hp⟩, dvd_rfl⟩


def Frequent (P : ℕ → Prop) := ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ P i

def UsedFactor (h n : ℕ) := 1 ≤ n ∧ ¬KernelPrimorial (a n) ∧ gap (a n) = h

def Occurs (v : ℕ) := ∃ i : ℕ, 1 ≤ i ∧ a i = v

theorem escape (B : ℕ) : ∃ N : ℕ, ∀ i ≥ N, B < a i := by
  induction B with
  | zero => exact ⟨1, fun i hi => a_pos hi⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hs : Occurs (B+1)
    · obtain ⟨j, hj, he⟩ := hs
      refine ⟨max N (j+1), ?_⟩
      intro i hi
      have h₁ := hN i ((le_max_left _ _).trans hi)
      have h₂ : j < i := (le_max_right N (j+1)).trans hi
      have h₃ := a_inj_lt hj h₂
      omega
    · refine ⟨max N 1, ?_⟩
      intro i hi
      have h₁ := hN i ((le_max_left _ _).trans hi)
      have h₂ : 1 ≤ i := (le_max_right _ _).trans hi
      exact lt_of_le_of_ne h₁ (fun he => hs ⟨i, h₂, he.symm⟩)

theorem all_multiples {h : ℕ} (hf : Frequent (UsedFactor h)) {t : ℕ}
    (ht : 0 < t) (hd : h ∣ t) : Occurs t := by
  by_contra hm
  obtain ⟨N, hN⟩ := escape t
  obtain ⟨i, hi, hip, hk, he⟩ := hf N
  have hseen : ¬ Seen i t := fun ⟨j, hj, _, hjt⟩ => hm ⟨j, hj, hjt⟩
  have hle := (multi_step hip hk).2 t ht (he ▸ hd) hseen
  have hgt := hN (i+1) (by omega)
  omega

theorem bounded_frequent (P : ℕ → ℕ → Prop) (B : ℕ)
    (hf : Frequent (fun i => ∃ h ≤ B, P h i)) : ∃ h ≤ B, Frequent (P h) := by
  induction B with
  | zero =>
    refine ⟨0, le_rfl, fun N => ?_⟩
    obtain ⟨i, hi, h, hh, hv⟩ := hf N
    obtain rfl : h = 0 := by omega
    exact ⟨i, hi, hv⟩
  | succ B ih =>
    by_cases hs : Frequent (P (B+1))
    · exact ⟨B+1, le_rfl, hs⟩
    · unfold Frequent at hs
      push Not at hs
      obtain ⟨N, hN⟩ := hs
      have hf' : Frequent (fun i => ∃ h ≤ B, P h i) := by
        intro K
        obtain ⟨i, hi, h, hh, hv⟩ := hf (max N K)
        have hne : h ≠ B+1 := fun he => hN i ((le_max_left _ _).trans hi) (he ▸ hv)
        exact ⟨i, (le_max_right _ _).trans hi, h, by omega, hv⟩
      obtain ⟨h, hh, hv⟩ := ih hf'
      exact ⟨h, by omega, hv⟩

theorem pow_size (k : ℕ) : k < 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^k := by positivity
    by_cases hk : k = 0
    · subst k; decide
    · omega

theorem smooth_kernel {q x : ℕ} (h : ∀ p : ℕ, p.Prime → (p ∣ x ↔ p < q)) :
    KernelPrimorial x := by
  intro p hp hd r hr hrp
  exact (h r hr).2 (hrp.trans ((h p hp).1 hd))

theorem large_smooth_multiple {h : ℕ} (hh : h.Prime) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ h ∣ m ∧ KernelPrimorial m := by
  let D := prodLt (h+1)
  have hD : 0 < D := prodLt_pos _
  have hpD : h ∣ D := (dvd_prodLt hh).2 (by omega)
  refine ⟨D * 2^B, ?_, dvd_mul_of_dvd_left hpD _, smooth_kernel (q := h+1) ?_⟩
  · have := pow_size B
    have := Nat.mul_le_mul_right (2^B) hD
    simpa only [Nat.one_mul] using lt_of_lt_of_le (pow_size B)
      (show (2:ℕ)^B ≤ D * 2^B by simpa using Nat.mul_le_mul_right (2^B) hD)
  · intro p hp
    constructor
    · intro hd
      rcases hp.dvd_mul.mp hd with h₁ | h₂
      · exact (dvd_prodLt hp).1 h₁
      · have he : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h₂)
        have := hh.two_le
        omega
    · exact fun hl => dvd_mul_of_dvd_left ((dvd_prodLt hp).2 hl) _

theorem index_after {N m : ℕ} (hm : Occurs m) (B : ℕ)
    (hB : ∀ x ∈ tab N, x ≤ B) (hlt : B < m) : ∃ i : ℕ, N < i ∧ a i = m := by
  obtain ⟨i, hi, he⟩ := hm
  refine ⟨i, ?_, he⟩
  by_contra! h
  exact (not_le_of_gt hlt) (hB _ ((mem_tab _ _).2 ⟨i, hi, h, he⟩))

theorem frequent_prime : Frequent (fun i => (a i).Prime) := by
  by_contra hf
  unfold Frequent at hf
  push Not at hf
  obtain ⟨N, hN⟩ := hf
  obtain ⟨B, hB⟩ := list_bound (tab N)
  have hf : Frequent (fun n => ∃ h ≤ B, UsedFactor h n) := by
    intro K
    let i := max K (N+1)
    have hK : K ≤ i := le_max_left _ _
    have hi : N+1 ≤ i := le_max_right _ _
    have hip : 1 ≤ i := by omega
    have hnp := hN (i+1) (by omega)
    have hk : ¬KernelPrimorial (a i) := fun hk => hnp (kernel_step hip hk).1
    let h := gap (a i)
    have hprime : h.Prime := (gap_spec (a_pos hip)).1
    obtain ⟨hd, hmin⟩ := multi_step hip hk
    have hs : Seen i h := by
      by_contra hnot
      have hle := hmin h hprime.pos dvd_rfl hnot
      have hge := Nat.le_of_dvd (a_pos (by omega : 1 ≤ i+1)) hd
      have he : a (i+1) = h := le_antisymm hle hge
      exact hnp (he ▸ hprime)
    obtain ⟨j, hj, _, he⟩ := hs
    have hjN : j ≤ N := by
      by_contra! h
      exact hN j (by omega) (he ▸ hprime)
    exact ⟨i, hK, h, hB h ((mem_tab _ _).2 ⟨j, hj, hjN, he⟩), hip, hk, rfl⟩
  obtain ⟨h, _, hh⟩ := bounded_frequent UsedFactor B hf
  obtain ⟨j, _, hj, _, hgap⟩ := hh 1
  have hprime : h.Prime := hgap ▸ (gap_spec (a_pos hj)).1
  obtain ⟨m, hm, hd, hk⟩ := large_smooth_multiple hprime B
  obtain ⟨i, hi, he⟩ := index_after (all_multiples hh (by omega : 0 < m) hd) B hB hm
  exact hN (i+1) (by omega) (kernel_step (by omega : 1 ≤ i) (he ▸ hk)).1

theorem frequent_two : Frequent (UsedFactor 2) := by
  intro N
  obtain ⟨K, hK⟩ := escape 2
  obtain ⟨i, hi, hp⟩ := frequent_prime (max (N+1) K)
  have hiN : N+1 ≤ i := (le_max_left _ _).trans hi
  have hgt := hK i ((le_max_right _ _).trans hi)
  have hn : ¬2 ∣ a i := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have hk : ¬KernelPrimorial (a i) := fun hk => hn (hk _ hp dvd_rfl _ Nat.prime_two hgt)
  have hip : 1 ≤ i := by omega
  have hle := gap_le Nat.prime_two hn
  have hge := (gap_spec (a_pos hip)).1.two_le
  exact ⟨i, by omega, hip, hk, by omega⟩

theorem frequent_odd {q : ℕ} (hq : q.Prime) (hodd : 2 < q) : Frequent (UsedFactor q) := by
  intro N
  obtain ⟨B, hB⟩ := list_bound (tab N)
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (max q B + 1)
  have hrq : q < r := by omega
  have hrB : B < r := by omega
  let m := prodLt q * r
  have hm : r ≤ m := by simpa [m] using Nat.mul_le_mul_right r (prodLt_pos q)
  have h2 : 2 ∣ m := dvd_mul_of_dvd_left ((dvd_prodLt Nat.prime_two).2 hodd) _
  have hn : ¬q ∣ m := by
    intro h
    rcases hq.dvd_mul.mp h with hd | hd
    · exact (lt_irrefl q) ((dvd_prodLt hq).1 hd)
    · have := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hd
      omega
  have hk : ¬KernelPrimorial m := fun hk => hn (hk r hrp (dvd_mul_left _ _) q hq hrq)
  have hgap : gap m = q := by
    apply le_antisymm (gap_le hq hn)
    by_contra! hl
    have spec := gap_spec (show 0 < m by omega)
    exact spec.2 (dvd_mul_of_dvd_left ((dvd_prodLt spec.1).2 hl) _)
  obtain ⟨i, hi, he⟩ := index_after (all_multiples frequent_two (by omega : 0 < m) h2) B hB (by omega)
  exact ⟨i, by omega, by omega, he ▸ hk, he ▸ hgap⟩

theorem a_bij : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun i hi => a_pos hi, fun i hi j hj he => a_inj hi hj he, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases he : m = 1
  · exact ⟨1, (show 1 ≤ (1:ℕ) from le_rfl), a_one.trans he.symm⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
  have hf : Frequent (UsedFactor p) := by
    rcases eq_or_lt_of_le hp.two_le with he | hl
    · simpa [← he] using frequent_two
    · exact frequent_odd hp hl
  exact all_multiples hf hm hd

private theorem earlier_product_bound {q x : ℕ} (hq : q.Prime) (hx : 0 < x)
    (h : ∀ p, p.Prime → p ≤ q → p ∣ x) :
    q * ((Finset.range q).filter Nat.Prime).prod id ≤ x := by
  classical
  let s := (Finset.range q).filter Nat.Prime
  have hsub : s ⊆ x.primeFactors := by
    intro p hp
    obtain ⟨hpq, hpp⟩ := Finset.mem_filter.mp hp
    exact hpp.mem_primeFactors (h p hpp (Finset.mem_range.mp hpq).le) hx.ne'
  have hprod : s.prod id ∣ x :=
    (Finset.prod_dvd_prod_of_subset s x.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd x)
  have hcop : q.Coprime (s.prod id) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hpq, hpp⟩ := Finset.mem_filter.mp hp
    exact (Nat.coprime_primes hq hpp).mpr (Finset.mem_range.mp hpq).ne'
  exact Nat.le_of_dvd hx (hcop.mul_dvd_of_dvd_of_dvd (h q hq le_rfl) hprod)

private theorem count_prime_successors {k q P : ℕ} (hP : 0 < P) (hq : q.Prime)
    (hinj : ∀ {i j}, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
    (hseen : ∀ t, 1 ≤ t → t < q → ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = t * P)
    (hnext : ∀ {i t}, 1 ≤ i → i ≤ k → 1 ≤ t → t < q → a i = t * P →
      (a (i+1)).Prime ∧ a (i+1) < q) : False := by
  classical
  have hq2 := hq.two_le
  have hex (s : Fin (q-1)) := hseen (s.val+1) (by omega) (by have := s.isLt; omega)
  let j (s : Fin (q-1)) := (hex s).choose
  have hj (s : Fin (q-1)) : 1 ≤ j s ∧ j s ≤ k ∧ a (j s) = (s.val+1)*P :=
    (hex s).choose_spec
  have hs (s : Fin (q-1)) : (a (j s+1)).Prime ∧ a (j s+1) < q :=
    hnext (hj s).1 (hj s).2.1 (by omega) (by have := s.isLt; omega) (hj s).2.2
  let f (s : Fin (q-1)) : Fin (q-2) := ⟨a (j s+1)-2, by
    have := (hs s).1.two_le
    have := (hs s).2
    omega⟩
  have hf : Function.Injective f := by
    intro u v huv
    have he : a (j u+1)-2 = a (j v+1)-2 := congrArg Fin.val huv
    have hu := (hs u).1.two_le
    have hv := (hs v).1.two_le
    have ha : a (j u+1) = a (j v+1) := by omega
    have he' := hinj (by omega) (by omega) ha
    have hij : j u = j v := by omega
    have hp : (u.val+1)*P = (v.val+1)*P := (hj u).2.2.symm.trans ((congrArg a hij).trans (hj v).2.2)
    have := Nat.mul_right_cancel hP hp
    apply Fin.ext
    omega
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

theorem prime_order_of_steps (gap : ℕ → ℕ) (prodLt : ℕ → ℕ)
    (prod_def : ∀ q, prodLt q = ((Finset.range q).filter Nat.Prime).prod id)
    (prod_pos : ∀ q, 0 < prodLt q)
    (dvd_prod : ∀ {p q}, Nat.Prime p → (p ∣ prodLt q ↔ p < q))
    (seen : ℕ → ℕ → Prop)
    (seen_def : ∀ n v, seen n v ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = v)
    (first : a 1 = 1) (positive : ∀ {i}, 1 ≤ i → 0 < a i)
    (injective : ∀ {i j}, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
    (gp : ∀ {x}, 0 < x → (gap x).Prime)
    (gl : ∀ {x p}, p.Prime → ¬p ∣ x → gap x ≤ p)
    (kp : ∀ {n}, 1 ≤ n → KernelPrimorial (a n) →
      (a (n+1)).Prime ∧ ∀ q, q.Prime → ¬seen n q → a (n+1) ≤ q)
    (mp : ∀ {n}, 1 ≤ n → ¬KernelPrimorial (a n) →
      gap (a n) ∣ a (n+1) ∧ ∀ t, 0 < t → gap (a n) ∣ t → ¬seen n t → a (n+1) ≤ t) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j := by
  classical
  have earlier (m : ℕ) : 1 ≤ m → (a m).Prime → ∀ q, q.Prime → q < a m → seen (m-1) q := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hr q hq hqr
      have hm1 : m ≠ 1 := by
        rintro rfl
        exact Nat.not_prime_one (first ▸ hr)
      obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
      change seen (k+1) q
      by_contra hmiss
      have hprev {i : ℕ} (hi : 1 ≤ i) (hib : i ≤ k+1) (hpi : (a i).Prime) : a i < q := by
        rcases lt_trichotomy (a i) q with h | he | hg
        · exact h
        · exact (hmiss ((seen_def _ _).mpr ⟨i, hi, hib, he⟩)).elim
        · obtain ⟨t, ht, hti, he⟩ := (seen_def _ _).mp (ih i (by omega) hi hpi q hq hg)
          exact (hmiss ((seen_def _ _).mpr ⟨t, ht, by omega, he⟩)).elim
      have hk1 : 1 ≤ k+1 := by omega
      have hnk : ¬KernelPrimorial (a (k+1)) := by
        intro hk
        exact (not_le_of_gt hqr) ((kp hk1 hk).2 q hq hmiss)
      have hgap := (Nat.prime_dvd_prime_iff_eq (gp (positive hk1)) hr).mp ((mp hk1 hnk).1)
      have hall (p : ℕ) (hp : p.Prime) (hle : p ≤ q) : p ∣ a (k+1) := by
        by_contra hn
        have := gl hp hn
        omega
      have h2 := hall 2 Nat.prime_two hq.two_le
      have hxc : ¬(a (k+1)).Prime := by
        intro hp
        have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
        apply hnk
        rw [← he]
        intro p hpp hd r hrr hrp
        have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hd
        have := hrr.two_le
        omega
      have hk : 1 ≤ k := by
        by_contra! hk
        have : k = 0 := by omega
        simp [this, first] at h2
      have hkn : ¬KernelPrimorial (a k) := fun hh => hxc (kp hk hh).1
      obtain ⟨hd, hmin⟩ := mp hk hkn
      have hg := gp (positive hk)
      have hdlt : gap (a k) < a (k+1) := by
        have := Nat.le_of_dvd (positive hk1) hd
        exact lt_of_le_of_ne this (fun he => hxc (he ▸ hg))
      have hgs : seen k (gap (a k)) := by
        by_contra hn
        exact (not_le_of_gt hdlt) (hmin _ hg.pos (dvd_refl _) hn)
      obtain ⟨b, hb, hbk, heb⟩ := (seen_def _ _).mp hgs
      have hgl : gap (a k) < q := by
        rw [← heb]
        exact hprev hb (by omega) (heb.symm ▸ hg)
      have hgd : gap (a k) ∣ prodLt q := (dvd_prod hg).mpr hgl
      have hbound : q * prodLt q ≤ a (k+1) := by
        rw [prod_def]
        exact earlier_product_bound hq (positive hk1) hall
      apply count_prime_successors (k := k) (prod_pos q) hq injective
      · intro t ht htq
        apply (seen_def _ _).mp
        by_contra hn
        have := hmin (t*prodLt q) (Nat.mul_pos ht (prod_pos q)) (dvd_mul_of_dvd_right hgd _) hn
        have := Nat.mul_lt_mul_of_pos_right htq (prod_pos q)
        omega
      · intro i t hi hik ht htq he
        have hki : KernelPrimorial (a i) := by
          rw [he]
          intro p hpp hdv s hsp hsp'
          have hpq : p < q := by
            rcases hpp.dvd_mul.mp hdv with h | h
            · exact lt_of_le_of_lt (Nat.le_of_dvd ht h) htq
            · exact (dvd_prod hpp).mp h
          exact dvd_mul_of_dvd_right ((dvd_prod hsp).mpr (hsp'.trans hpq)) _
        have hpp := (kp hi hki).1
        exact ⟨hpp, hprev (by omega) (by omega) hpp⟩
  intro i j hi hj hpi hpj hlt
  obtain ⟨k, hk, hkj, he⟩ := (seen_def _ _).mp (earlier j hj hpj _ hpi hlt)
  have := injective hk hi he
  omega

theorem prime_order :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j :=
  prime_order_of_steps gap prodLt (fun _ => rfl) prodLt_pos (@dvd_prodLt)
    Seen (fun _ _ => Iff.rfl) a_one (@a_pos) (@a_inj) (fun hx => (gap_spec hx).1)
    (@gap_le) (@kernel_step) (@multi_step)

end A376839

theorem OMA.solution : type_of% @OMA.S_oeis_a376839.main :=
  ⟨A376839.a_bij, A376839.prime_order⟩
