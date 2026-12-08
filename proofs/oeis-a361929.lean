import OMAStatements.S_oeis_a361929

namespace A361929Proof
open OMA.S_oeis_a361929

lemma list_pos (l : List ℕ) (h : ∀ x ∈ l, 0 < x) {i : ℕ} (hi : i < l.length) :
    0 < l.getD i 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => exact h x (by simp)
    | succ i => exact ih (fun y hy => h y (by simp [hy])) (by simpa using hi)

lemma list_bound (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => change x ≤ x + l.sum; omega
    | succ i =>
      change l.getD i 0 ≤ x + l.sum
      have := ih i
      omega

lemma next_least (k : ℕ) (l : List ℕ) (hlen : l.length = k + 1)
    (hpos : ∀ x ∈ l, 0 < x) :
    IsLeast {m : ℕ | 1 < m ∧ ∀ i : ℕ, i < (k + 1).gcd (l.headD 0) →
      Nat.Coprime m (l.getD i 0)} (next k l) := by
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (l.sum + 1)
  have hok : 1 < p ∧ ∀ i : ℕ, i < (k + 1).gcd (l.headD 0) →
      Nat.Coprime p (l.getD i 0) := by
    refine ⟨hp.one_lt, ?_⟩
    intro i hi
    have hg : (k + 1).gcd (l.headD 0) ≤ k + 1 := Nat.gcd_le_left _ (by omega)
    have hpos' := list_pos l hpos (i := i) (by omega)
    have hbound := list_bound l i
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd hpos' hd
    omega
  unfold next
  exact ⟨Nat.sInf_mem ⟨p, hok⟩, fun _ hm => Nat.sInf_le hm⟩

lemma terms_good (k : ℕ) : (terms k).length = k + 1 ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    rw [terms]
    refine ⟨by simp [ih.1], ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have h := (next_least k (terms k) ih.1 ih.2).1.1
      omega
    · exact ih.2 x hx

lemma a_head (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  simp [a]

lemma a_first : a 1 = 2 := by rw [a_head 0, terms]; rfl

lemma terms_get (k i : ℕ) (hi : i ≤ k) : (terms k).getD i 0 = a (k + 1 - i) := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [a_first, terms]
    rfl
  | succ k ih =>
    cases i with
    | zero => rw [Nat.sub_zero, a_head, terms]; rfl
    | succ i =>
      rw [terms]
      change (terms k).getD i 0 = a (k + 1 + 1 - (i + 1))
      rw [ih i (by omega), show k + 1 + 1 - (i + 1) = k + 1 - i by omega]

def look (a : ℕ → ℕ) (n : ℕ) : ℕ := n.gcd (a n)

def window (a : ℕ → ℕ) (n : ℕ) : Set ℕ := Set.Icc (n + 1 - look a n) n

def allowed (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | 1 < m ∧ ∀ i ∈ window a n, Nat.Coprime m (a i)}

def IsA361929 (a : ℕ → ℕ) : Prop :=
  a 1 = 2 ∧ ∀ n, 1 ≤ n → IsLeast (allowed a n) (a (n + 1))

lemma isSeq_a : IsA361929 a := by
  refine ⟨a_first, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  rw [a_head, terms]
  change IsLeast (allowed a (k+1)) (next k (terms k))
  have h := next_least k (terms k) (terms_good k).1 (terms_good k).2
  convert h using 1
  ext m
  change (1 < m ∧ ∀ j, j ∈ window a (k+1) → Nat.Coprime m (a j)) ↔
    (1 < m ∧ ∀ i, i < (k+1).gcd ((terms k).headD 0) → Nat.Coprime m ((terms k).getD i 0))
  rw [← a_head k]
  change (1 < m ∧ ∀ j, j ∈ window a (k+1) → _) ↔ (1 < m ∧ ∀ i, i < look a (k+1) → _)
  have hl : look a (k+1) ≤ k+1 := Nat.gcd_le_left _ (by omega)
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h i hi
    rw [terms_get k i (by omega)]
    exact h _ ⟨by omega, by omega⟩
  · intro h j hj
    have hjl : k+1+1-look a (k+1) ≤ j := hj.1
    have hju : j ≤ k+1 := hj.2
    have hc := h (k+1-j) (by omega)
    rwa [terms_get k _ (by omega), show k+1-(k+1-j) = j by omega] at hc

variable {a : ℕ → ℕ}

lemma step (ha : IsA361929 a) (n : ℕ) (hn : 1 ≤ n) : IsLeast (allowed a n) (a (n + 1)) :=
  ha.2 n hn

lemma value_prime (ha : IsA361929 a) (n : ℕ) (hn : 1 ≤ n) : Nat.Prime (a n) := by
  rcases n with _ | n
  · omega
  by_cases h : n = 0
  · subst n
    simpa [ha.1] using Nat.prime_two
  have hs := step ha n (by omega)
  have ht : 1 < a (n + 1) := hs.1.1
  have hd := Nat.minFac_dvd (a (n + 1))
  have hp := Nat.minFac_prime (show a (n + 1) ≠ 1 by omega)
  have hm : (a (n + 1)).minFac ∈ allowed a n :=
    ⟨hp.one_lt, fun i hi => (hs.1.2 i hi).coprime_dvd_left hd⟩
  have he := le_antisymm (hs.2 hm) (Nat.le_of_dvd (by omega) hd)
  rwa [← he] at hp

lemma look_pos {n : ℕ} (hn : 1 ≤ n) : 0 < look a n := by
  exact Nat.gcd_pos_of_pos_left _ (by omega)

lemma look_le {n : ℕ} (hn : 1 ≤ n) : look a n ≤ n := by
  exact Nat.gcd_le_left _ (by omega)

lemma prime_allowed (ha : IsA361929 a) {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) :
    p ∈ allowed a n ↔ ∀ i ∈ window a n, a i ≠ p := by
  have hl := look_le (a := a) hn
  unfold allowed
  simp only [Set.mem_ofPred_eq, hp.one_lt, true_and]
  apply forall_congr'
  intro i
  apply forall_congr' ?_
  intro hi
  have hlow : n + 1 - look a n ≤ i := hi.1
  have hpi := value_prime ha i (by omega)
  rw [hp.coprime_iff_not_dvd]
  exact not_congr (hpi.dvd_iff_eq hp.ne_one)

lemma value_ne (ha : IsA361929 a) {n i : ℕ} (hn : 1 ≤ n) (hi : i ∈ window a n) : a (n + 1) ≠ a i := by
  exact Ne.symm ((prime_allowed ha hn (value_prime ha (n+1) (by omega))).mp (step ha n hn).1 i hi)

lemma adj_ne (ha : IsA361929 a) {n : ℕ} (hn : 1 ≤ n) : a (n + 1) ≠ a n := by
  apply value_ne ha hn
  have h := look_pos (a := a) hn
  exact ⟨by omega, le_rfl⟩

lemma smaller_present (ha : IsA361929 a) {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p)
    (he : p < a (n + 1)) : ∃ i ∈ window a n, a i = p := by
  by_contra! hh
  exact (not_le_of_gt he) ((step ha n hn).2 ((prime_allowed ha hn hp).mpr hh))

lemma output_eq (ha : IsA361929 a) {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p)
    (hf : ∀ i ∈ window a n, a i ≠ p)
    (ht : ∀ q, Nat.Prime q → q < p → ∃ i ∈ window a n, a i = q) : a (n+1) = p := by
  have hs := step ha n hn
  have hle := hs.2 ((prime_allowed ha hn hp).mpr hf)
  apply le_antisymm hle
  by_contra! hlt
  obtain ⟨i,hi,he⟩ := ht _ (value_prime ha _ (by omega)) hlt
  exact value_ne ha hn hi he.symm

lemma bounded_of_missing (ha : IsA361929 a) {p : ℕ} (hp : Nat.Prime p)
    (hm : ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = p) : ∀ n : ℕ, 1 ≤ n → a n < p := by
  intro n hn
  have hne : a n ≠ p := fun he => hm ⟨n, hn, he⟩
  by_cases h : n = 1
  · subst n
    rw [ha.1] at hne ⊢
    have := hp.two_le
    omega
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  have ht : 1 ≤ t := by omega
  apply lt_of_le_of_ne _ hne
  apply (step ha t ht).2
  apply (prime_allowed ha ht hp).mpr
  intro i hi h
  have hl := look_le (a := a) ht
  have hil : t+1-look a t ≤ i := hi.1
  exact hm ⟨i, by omega, h⟩

lemma look_formula (ha : IsA361929 a) {n : ℕ} (hn : 1 ≤ n) :
    look a n = if a n ∣ n then a n else 1 := by
  by_cases h : a n ∣ n
  · rw [if_pos h]
    exact Nat.gcd_eq_right h
  · rw [if_neg h, look, Nat.gcd_comm]
    exact (value_prime ha n hn).coprime_iff_not_dvd.mpr h

lemma no_max_dvd (ha : IsA361929 a) {m n : ℕ}
    (hb : ∀ j, 1 ≤ j → a j ≤ m) (hm : 2 < m)
    (hn : 1 ≤ n) (he : a n = m) : ¬ m ∣ n := by
  intro hd
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    rw [ha.1] at he
    omega
  obtain ⟨t, rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
  have ht : 1 ≤ t := by omega
  have hlt : a t < m := by
    have hne := adj_ne ha ht
    rw [he] at hne
    exact lt_of_le_of_ne (hb t ht) (Ne.symm hne)
  have hl : look a t ≤ a t := Nat.gcd_le_right _ (value_prime ha t ht).pos
  have hg : look a (t+1) = m := by
    rw [look_formula ha (by omega), he, if_pos hd]
  have hbound := hb (t+1+1) (by omega)
  have hp := value_prime ha (t+1+1) (by omega)
  rcases lt_or_eq_of_le hbound with hlt' | he'
  · obtain ⟨i, hi, hie⟩ := smaller_present ha ht hp (by omega : a (t+1+1) < a (t+1))
    have hil : t+1-look a t ≤ i := hi.1
    have hiu : i ≤ t := hi.2
    exact value_ne ha (by omega : 1 ≤ t+1) ⟨by rw [hg]; omega, by omega⟩ hie.symm
  · exact adj_ne ha (by omega : 1 ≤ t+1) (he'.trans he.symm)

def chart (b n : ℕ) : ℕ :=
  (if b = 2 then [0,2,3,2,3,2,3,5,2,3,7,2,3,5,2,3,7,2,3,5,2,3,7,2,3,5,11]
   else if b = 3 then [0,3,2,5,2,3,2,5,2,3,7,2,3,5,2,3,7,2,3,5,2,3,7,2,3,5,11]
   else if b = 5 then [0,5,2,3,7,2,3,5,2,3,7,2,3,5,2,3,7,2,3,5,2,3,7,2,3,5,11]
   else [0,7,2,3,5,2,3,7,11,2,3,2,3,5,2,3,7,2,3,5,2,3,7,2,3,5,11]).getD n 0

abbrev seed (b : ℕ) : Prop := b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7

abbrev certificate (b : ℕ) : Prop :=
  chart b 1 = b ∧ chart b 26 = 11 ∧
  (∀ i : Fin 25,
    let t := i.val + 1
    let w := t.gcd (chart b t)
    let p := chart b (t+1)
    Nat.Prime p ∧ (chart b t ≤ 10 ∨ w = 1) ∧ p ≤ 11 ∧
    (∀ j : Fin 26, t+1-w ≤ j.val+1 → j.val+1 ≤ t → chart b (j.val+1) ≠ p) ∧
    (∀ q : Fin 11, Nat.Prime q.val → q.val < p →
      ∃ j : Fin 26, t+1-w ≤ j.val+1 ∧ j.val+1 ≤ t ∧ chart b (j.val+1) = q.val)) ∧
  (∀ i : Fin 26, 11 ≤ i.val+1 → chart b (i.val+1) = chart 2 (i.val+1)) ∧
  (∀ i : Fin 26, ∃ j : Fin 26, 11 ≤ j.val+1 ∧ chart b (i.val+1) = chart 2 (j.val+1))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma cert {b : ℕ} (hb : seed b) : certificate b := by
  rcases hb with rfl | rfl | rfl | rfl <;> decide

lemma translated {s t w : ℕ} (hw : w ≤ t) (hg : look a (s+t) = w) (q : ℕ) :
    (∃ j ∈ window a (s+t), a j = q) ↔
    ∃ i : ℕ, t+1-w ≤ i ∧ i ≤ t ∧ a (s+i) = q := by
  constructor
  · rintro ⟨j, hj, he⟩
    have h1 : s+t+1-w ≤ j := by simpa [window, hg] using hj.1
    have h2 : j ≤ s+t := hj.2
    refine ⟨j-s, by omega, by omega, ?_⟩
    rwa [show s+(j-s)=j by omega]
  · rintro ⟨i, hi, hi', he⟩
    refine ⟨s+i, ⟨?_, by omega⟩, he⟩
    change s+t+1-look a (s+t) ≤ s+i
    rw [hg]
    omega

lemma realize (ha : IsA361929 a) {s b : ℕ} (hb : seed b) (hstart : a (s+1) = b)
    (hg : ∀ t : ℕ, 1 ≤ t → (a (s+t) ≤ 10 ∨ t.gcd (a (s+t)) = 1) →
      look a (s+t) = t.gcd (a (s+t))) :
    ∀ n, 1 ≤ n → n ≤ 26 → a (s+n) = chart b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h26
    have hc := cert hb
    by_cases h : n = 1
    · subst n
      exact hstart.trans hc.1.symm
    obtain ⟨t, rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
    have ht : 1 ≤ t := by omega
    have ht' := ih t (by omega) ht (by omega)
    have hcstep := hc.2.2.1 (⟨t-1, by omega⟩ : Fin 25)
    dsimp at hcstep
    rw [show t-1+1=t by omega] at hcstep
    obtain ⟨hp, hl, hple, hf, hsmall⟩ := hcstep
    have hlook : look a (s+t) = t.gcd (chart b t) := by
      rw [hg t ht (by rw [ht']; exact hl), ht']
    have hw : t.gcd (chart b t) ≤ t := Nat.gcd_le_left _ (by omega)
    rw [← Nat.add_assoc]
    apply output_eq ha (by omega) hp
    · intro i hi he
      obtain ⟨j, hj, hj', hjv⟩ := (translated hw hlook _).mp ⟨i, hi, he⟩
      have hj1 : 1 ≤ j := by omega
      have h := hf (⟨j-1, by omega⟩ : Fin 26)
      dsimp at h
      rw [show j-1+1=j by omega] at h
      exact h hj hj' ((ih j (by omega) hj1 (by omega)).symm.trans hjv)
    · intro q hq hlt
      obtain ⟨j, hj, hj', hjv⟩ := hsmall ⟨q, by omega⟩ hq hlt
      apply (translated hw hlook _).mpr
      exact ⟨j.val+1, hj, hj', (ih _ (by omega) (by omega) (by omega)).trans hjv⟩

lemma initial_chart (ha : IsA361929 a) (n : ℕ) (hn : 1 ≤ n) (h26 : n ≤ 26) :
    a n = chart 2 n := by
  simpa only [Nat.zero_add] using
    realize ha (s := 0) (b := 2) (Or.inl rfl) (by simpa using ha.1)
      (fun t _ _ => by simp [look]) n hn h26

lemma short_output (ha : IsA361929 a) {n : ℕ} (hn : 1 ≤ n) (hw : look a n = 1) :
    a (n+1) ≤ 3 := by
  by_contra! h
  obtain ⟨i, hi, h2⟩ := smaller_present ha hn Nat.prime_two (by omega)
  obtain ⟨j, hj, h3⟩ := smaller_present ha hn Nat.prime_three h
  have hi' : i = n := by simpa [window, hw] using hi
  have hj' : j = n := by simpa [window, hw] using hj
  rw [hi', ← hj'] at h2
  omega

lemma seed_output (ha : IsA361929 a) {n : ℕ} (hn : 1 ≤ n) (hw : look a n ≤ 3) :
    seed (a (n+1)) := by
  have hle : a (n+1) ≤ 7 := by
    by_contra! h
    obtain ⟨i, hi, h2⟩ := smaller_present ha hn Nat.prime_two (by omega)
    obtain ⟨j, hj, h3⟩ := smaller_present ha hn Nat.prime_three (by omega)
    obtain ⟨k, hk, h5⟩ := smaller_present ha hn Nat.prime_five (by omega)
    obtain ⟨l, hl, h7⟩ := smaller_present ha hn Nat.prime_seven h
    have hi' : n+1-look a n ≤ i ∧ i ≤ n := hi
    have hj' : n+1-look a n ≤ j ∧ j ≤ n := hj
    have hk' : n+1-look a n ≤ k ∧ k ≤ n := hk
    have hl' : n+1-look a n ≤ l ∧ l ≤ n := hl
    have hij : i ≠ j := by rintro rfl; omega
    have hik : i ≠ k := by rintro rfl; omega
    have hil : i ≠ l := by rintro rfl; omega
    have hjk : j ≠ k := by rintro rfl; omega
    have hjl : j ≠ l := by rintro rfl; omega
    have hkl : k ≠ l := by rintro rfl; omega
    omega
  have hsmall : ∀ q : Fin 8, Nat.Prime q.val → seed q.val := by decide
  exact hsmall ⟨a (n+1), by omega⟩ (value_prime ha _ (by omega))

lemma shifted_look_small (ha : IsA361929 a) {s t m : ℕ} (ht : 1 ≤ t)
    (hs : (m-1).factorial ∣ s) (hlt : a (s+t) < m) :
    look a (s+t) = t.gcd (a (s+t)) := by
  have hp := value_prime ha (s+t) (by omega)
  have hd : a (s+t) ∣ s := dvd_trans (hp.dvd_factorial.mpr (by omega)) hs
  have hdvd : a (s+t) ∣ s+t ↔ a (s+t) ∣ t := by
    constructor
    · intro h
      have hsub := Nat.dvd_sub h hd
      rwa [show s+t-s=t by omega] at hsub
    · exact fun h => dvd_add hd h
  rw [look_formula ha (by omega : 1 ≤ s+t)]
  by_cases h : a (s+t) ∣ t
  · rw [if_pos (hdvd.mpr h), Nat.gcd_eq_right h]
  · rw [if_neg (fun h' => h (hdvd.mp h')), Nat.gcd_comm]
    have hh : (a (s+t)).gcd t = 1 := hp.coprime_iff_not_dvd.mpr h
    exact hh.symm

lemma max_shift (ha : IsA361929 a) {s t m : ℕ} (ht : 1 ≤ t)
    (hs : (m-1).factorial ∣ s) (hb : ∀ j, 1 ≤ j → a j ≤ m) (hm : 2 < m)
    (he : a (s+t) = a t) : look a (s+t) = look a t := by
  rcases lt_or_eq_of_le (hb (s+t) (by omega)) with hl | hl
  · rw [shifted_look_small ha ht hs hl, he, look]
  · have ht' := he.symm.trans hl
    have hd := no_max_dvd ha hb hm (by omega : 1 ≤ s+t) hl
    have hd' := no_max_dvd ha hb hm ht ht'
    rw [look_formula ha (by omega : 1 ≤ s+t), look_formula ha ht, hl, ht', if_neg hd, if_neg hd']

lemma shifted_seed (ha : IsA361929 a) {s m : ℕ} (hs : (m-1).factorial ∣ s)
    (hs2 : 2 ≤ s) (hb : ∀ j, 1 ≤ j → a j ≤ m) (hm : 2 < m) : seed (a (s+1)) := by
  have hnot : ¬ a (s-1) ∣ s-1 := by
    rcases lt_or_eq_of_le (hb (s-1) (by omega)) with hl | hl
    · have hp := value_prime ha (s-1) (by omega)
      have hd : a (s-1) ∣ s := dvd_trans (hp.dvd_factorial.mpr (by omega)) hs
      intro h
      have h1 := Nat.dvd_sub hd h
      rw [show s-(s-1)=1 by omega, Nat.dvd_one] at h1
      exact hp.ne_one h1
    · rw [hl]
      exact no_max_dvd ha hb hm (by omega) hl
  have hl : look a (s-1) = 1 := by rw [look_formula ha (by omega), if_neg hnot]
  have hsmall := short_output ha (by omega) hl
  rw [show s-1+1=s by omega] at hsmall
  apply seed_output ha (by omega)
  exact le_trans (Nat.gcd_le_right _ (value_prime ha s (by omega)).pos) hsmall

lemma shifted_chart (ha : IsA361929 a) {s m : ℕ} (hs : (m-1).factorial ∣ s)
    (hs2 : 2 ≤ s) (hb : ∀ j, 1 ≤ j → a j ≤ m) (hm : 11 ≤ m) :
    ∃ b, seed b ∧ ∀ n, 1 ≤ n → n ≤ 26 → a (s+n) = chart b n := by
  have hseed := shifted_seed ha hs hs2 hb (by omega)
  refine ⟨a (s+1), hseed, realize ha hseed rfl ?_⟩
  intro t ht h
  rcases lt_or_eq_of_le (hb (s+t) (by omega)) with hl | hl
  · exact shifted_look_small ha ht hs hl
  · have hd := no_max_dvd ha hb (by omega) (by omega : 1 ≤ s+t) hl
    rw [look_formula ha (by omega : 1 ≤ s+t), hl, if_neg hd]
    rcases h with h | h
    · omega
    · simpa only [hl] using h.symm

lemma cover {u v : ℕ → ℕ} {b c : ℕ} (hb : seed b) (hc : seed c)
    (hu : ∀ i, 1 ≤ i → i ≤ 26 → u i = chart b i)
    (hv : ∀ i, 1 ≤ i → i ≤ 26 → v i = chart c i) :
    ∀ i, 1 ≤ i → i < 11 → ∃ j, 11 ≤ j ∧ j ≤ 26 ∧ u i = v j := by
  intro i hi hil
  have hh := (cert hb).2.2.2.2 (⟨i-1, by omega⟩ : Fin 26)
  dsimp at hh
  rw [show i-1+1=i by omega] at hh
  obtain ⟨j, hj, hrep⟩ := hh
  have hj' := (cert hc).2.2.2.1 j hj
  refine ⟨j.val+1, hj, by have := j.isLt; omega, ?_⟩
  rw [hu i hi (by omega), hv _ (by omega) (by have := j.isLt; omega), hj']
  exact hrep

lemma transfer {u v : ℕ → ℕ} {lo t q : ℕ} (hl : 1 ≤ lo) (ht : 26 ≤ t)
    (he : ∀ j, 11 ≤ j → j ≤ t → u j = v j)
    (hc : ∀ i, 1 ≤ i → i < 11 → ∃ j, 11 ≤ j ∧ j ≤ 26 ∧ u i = v j) :
    (∃ i, lo ≤ i ∧ i ≤ t ∧ u i = q) → ∃ i, lo ≤ i ∧ i ≤ t ∧ v i = q := by
  rintro ⟨i, hi, hi', hq⟩
  by_cases h : 11 ≤ i
  · exact ⟨i, hi, hi', (he i h hi').symm.trans hq⟩
  · obtain ⟨j, hj, hj', heq⟩ := hc i (by omega) (by omega)
    exact ⟨j, by omega, by omega, heq.symm.trans hq⟩

lemma synchronized (ha : IsA361929 a) {s m : ℕ} (hs : (m-1).factorial ∣ s)
    (hs2 : 2 ≤ s) (hb : ∀ j, 1 ≤ j → a j ≤ m) (hm : 11 ≤ m) :
    ∀ n, 11 ≤ n → a (s+n) = a n := by
  obtain ⟨b, hseed, hchart⟩ := shifted_chart ha hs hs2 hb hm
  have hseed2 : seed 2 := Or.inl rfl
  have hcr := cover (u := fun i => a (s+i)) (v := a) hseed hseed2 hchart (initial_chart ha)
  have hcl := cover (u := a) (v := fun i => a (s+i)) hseed2 hseed (initial_chart ha) hchart
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n ≤ 26
    · have hh := (cert hseed).2.2.2.1 (⟨n-1, by omega⟩ : Fin 26)
      dsimp at hh
      rw [show n-1+1=n by omega] at hh
      exact (hchart n (by omega) h).trans ((hh hn).trans (initial_chart ha n (by omega) h).symm)
    obtain ⟨t, rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
    have ht : 1 ≤ t := by omega
    have h26 : 26 ≤ t := by omega
    have he (i) (hi : 11 ≤ i) (hi' : i ≤ t) := ih i (by omega) hi
    have hw := look_le (a := a) ht
    have hg := max_shift ha ht hs hb (by omega) (he t (by omega) le_rfl)
    have horig (q : ℕ) :
        (∃ i ∈ window a t, a i = q) ↔ ∃ i, t+1-look a t ≤ i ∧ i ≤ t ∧ a i = q := by
      simpa only [Nat.zero_add] using
        (translated (s := 0) (a := a) hw (by simp only [Nat.zero_add]) q)
    have hmemo (q : ℕ) :
        (∃ i ∈ window a (s+t), a i = q) ↔ ∃ i ∈ window a t, a i = q := by
      rw [translated hw hg, horig]
      exact ⟨transfer (by omega) h26 he hcr,
        transfer (by omega) h26 (fun i hi hi' => (he i hi hi').symm) hcl⟩
    rw [← Nat.add_assoc]
    apply output_eq ha (by omega) (value_prime ha (t+1) (by omega))
    · intro i hi hq
      obtain ⟨j, hj, heq⟩ := (hmemo _).mp ⟨i, hi, hq⟩
      exact value_ne ha ht hj heq.symm
    · intro q hq hlt
      exact (hmemo q).mpr (smaller_present ha ht hq hlt)

lemma shift_exists {m : ℕ} (hp : Nat.Prime m) (n : ℕ) :
    ∃ s, 2 ≤ s ∧ (m-1).factorial ∣ s ∧ m ∣ s+n := by
  have hlt : m-1 < m := by have := hp.pos; omega
  let d := (m-1).factorial
  let z := Nat.chineseRemainder (hp.coprime_factorial_of_lt hlt) ((m-1)*n) 0
  let k := (m*d)*2
  have hd : d ∣ k := dvd_trans (dvd_mul_left d m) (dvd_mul_right (m*d) 2)
  have hm : m ∣ k := dvd_trans (dvd_mul_right m d) (dvd_mul_right (m*d) 2)
  have hk : 0 < m*d := Nat.mul_pos hp.pos (Nat.factorial_pos _)
  refine ⟨z.val+k, by dsimp only [k]; omega, dvd_add (Nat.modEq_zero_iff_dvd.mp z.prop.2) hd, ?_⟩
  have h := (z.prop.1.add (Nat.modEq_zero_iff_dvd.mpr hm)).add_right n
  rw [Nat.add_zero, show (m-1)*n+n=m*n by
    calc
      _ = (m-1+1)*n := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [show m-1+1=m by omega]] at h
  exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m n)))

lemma all_prime (ha : IsA361929 a) (p : ℕ) (hp : p.Prime) : ∃ n, 1 ≤ n ∧ a n = p := by
  by_contra hm
  classical
  have hbound := bounded_of_missing ha hp hm
  let S := (Finset.range p).filter (fun x => ∃ n : ℕ, 1 ≤ n ∧ a n = x)
  have hmem (n : ℕ) (hn : 1 ≤ n) : a n ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbound n hn), n, hn, rfl⟩
  have hS : S.Nonempty := ⟨a 1, hmem 1 le_rfl⟩
  let m := S.max' hS
  have hmax (n : ℕ) (hn : 1 ≤ n) : a n ≤ m := Finset.le_max' S _ (hmem n hn)
  have h11 : 11 ≤ m := by
    have h := hmax 26 (by omega)
    rw [initial_chart ha 26 (by omega) le_rfl, (cert (Or.inl rfl : seed 2)).2.1] at h
    exact h
  obtain ⟨n, hn, he⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hn11 : 11 ≤ n := by
    by_contra! ht
    have he' := initial_chart ha n hn (by omega)
    have hsmall : ∀ i : Fin 10, chart 2 (i.val+1) < 11 := by decide
    have hlt := hsmall ⟨n-1, by omega⟩
    dsimp at hlt
    rw [show n-1+1=n by omega] at hlt
    omega
  have hprime : Nat.Prime m := by
    have h := value_prime ha n hn
    rw [he] at h
    exact h
  obtain ⟨s, hs2, hs, hd⟩ := shift_exists hprime n
  have he' := (synchronized ha hs hs2 hmax h11 n hn11).trans he
  exact no_max_dvd ha hmax (by omega) (by omega : 1 ≤ s+n) he' hd

end A361929Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a361929.main := by
  exact A361929Proof.all_prime A361929Proof.isSeq_a
