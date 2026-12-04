import OMAStatements.S_oeis_a399300

open OMA.S_oeis_a399300

namespace OMA

lemma missed (s : Finset ℕ) {r : ℕ} (h : s.card < r) :
    ∃ b < r, ∀ p ∈ s, p % r ≠ b := by
  classical
  by_contra! hc
  have hs : Finset.range r ⊆ s.image (· % r) := by
    intro b hb
    obtain ⟨p, hp, he⟩ := hc b (Finset.mem_range.mp hb)
    exact Finset.mem_image.mpr ⟨p, hp, he⟩
  have hi := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_range] at hi
  omega

lemma permits_of_set (s : Finset ℕ) {n : ℕ} (hc : s.card = n)
    (hn : 0 < n) (hp : ∀ p ∈ s, Nat.Prime p ∧ Odd p)
    (hr : ∀ r, Nat.Prime r → r ≤ n → ∃ b < r, ∀ p ∈ s, p % r ≠ b) :
    ∃ q ∈ s, CongruencePermits n q := by
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨s.max' hs, s.max'_mem hs, s, hc, s.max'_mem hs,
    fun p h => ⟨(hp p h).1, (hp p h).2, Finset.le_max' s p h⟩, hr⟩

lemma permits_nonempty {n : ℕ} (hn : 0 < n) :
    ∃ q, CongruencePermits n q := by
  classical
  obtain ⟨s, hs, hc⟩ := (Nat.infinite_setOfPred_prime.sdiff (Set.finite_le_nat (n+2))).exists_subset_card_eq n
  have hp (p) (h : p ∈ s) : Nat.Prime p ∧ n + 2 < p := by
    have hh := hs (show p ∈ (↑s : Set ℕ) from h)
    exact ⟨hh.1, lt_of_not_ge hh.2⟩
  obtain ⟨q, _, hq⟩ := permits_of_set s hc hn
    (fun p h => ⟨(hp p h).1, (hp p h).1.odd_of_ne_two (by have := (hp p h).2; omega)⟩) (by
      intro r hr hle
      refine ⟨0, hr.pos, fun p hm he => ?_⟩
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero he) hr.one_lt
        (by have := (hp p hm).2; omega) (hp p hm).1)
  exact ⟨q, hq⟩

lemma shift_admissible (s : Finset ℕ) {q r : ℕ} (hr : 0 < r)
    (hle : ∀ p ∈ s, p ≤ q) (hb : ∃ b < r, ∀ p ∈ s, p % r ≠ b) :
    ∃ a < r, ∀ c ∈ s.image (q - ·), (a + c) % r ≠ 0 := by
  obtain ⟨b, hbr, hb⟩ := hb
  let d := b + r - q % r
  have hd : d + q % r = b + r := by
    dsimp [d]
    have := Nat.mod_lt q hr
    omega
  have he : Nat.ModEq r (d % r + q) b :=
    ((Nat.mod_modEq d r).add (Nat.mod_modEq q r).symm).trans (by rw [hd]; simp [Nat.ModEq])
  refine ⟨d % r, Nat.mod_lt _ hr, ?_⟩
  intro c hc h0
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
  have ha : Nat.ModEq r (d % r + (q - p)) 0 := by simpa [Nat.ModEq] using h0
  have hf := ha.add (Nat.ModEq.refl (n := r) p)
  rw [Nat.add_assoc, Nat.sub_add_cancel (hle p hp), Nat.zero_add] at hf
  have hg := hf.symm.trans he
  exact hb p hp (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hbr] using hg)

lemma odd_goldbach {N p : ℕ} (he : Even N) (hp : Nat.Prime p)
    (hc : Nat.Prime (N-p)) (hN : 4 < N) : Odd p := by
  apply hp.odd_of_ne_two
  intro h
  subst p
  have hev : Even (N - 2) := by
    rw [Nat.even_iff] at he ⊢
    omega
  have := hc.even_iff.mp hev
  omega

lemma attain_from_HL (hl : HardyLittlewoodPrimeTuples) {n : ℕ} (hn : 0 < n) :
    ∃ N, Attains n N := by
  classical
  let q := a398545 n
  have hq : CongruencePermits n q := Nat.sInf_mem (permits_nonempty hn)
  obtain ⟨s, hs, hqs, hp, hmod⟩ := hq
  obtain ⟨t, ht, hprime⟩ := hl (s.image (q - ·)) (by
    intro r hr
    apply shift_admissible s hr.pos (fun p h => (hp p h).2.2)
    by_cases hh : r ≤ n
    · exact hmod r hr hh
    · exact missed s (by omega)) (2*q + n + 4)
  let N := t+q
  have hhalf : q ≤ N/2 := by dsimp [N]; omega
  have hpr (p) (h : p ∈ s) : Nat.Prime (N-p) := by
    have hh := hprime (q-p) (Finset.mem_image_of_mem _ h)
    convert hh using 1
    dsimp [N]
    have := (hp p h).2.2
    omega
  have he : Even N := by
    have ho := (hp q hqs).2.1
    have htodd : Odd t := by
      have h := hpr q hqs
      simpa [N] using h.odd_of_ne_two (by dsimp [N]; omega)
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at ho htodd
    dsimp [N]
    omega
  let A := (Finset.range q).filter (fun p => p ≤ N / 2 ∧ Nat.Prime p ∧ Nat.Prime (N - p))
  have hlow : n ≤ A.card + 1 := by
    have hsub : s ⊆ insert q A := by
      intro p hm
      have h := hp p hm
      rcases lt_or_eq_of_le h.2.2 with hh | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh,
          h.2.2.trans hhalf, h.1, hpr p hm⟩)
      · exact Finset.mem_insert_self _ _
    have hh := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [A])] at hh
    omega
  have hhigh : A.card < n := by
    by_contra! hc
    obtain ⟨u, hu, huc⟩ := Finset.exists_subset_card_eq hc
    have hmem (p) (h : p ∈ u) := Finset.mem_filter.mp (hu h)
    obtain ⟨m, hmu, hm⟩ := permits_of_set u huc hn (by
      intro p h
      have hh := (hmem p h).2
      exact ⟨hh.2.1, odd_goldbach he hh.2.1 hh.2.2 (by dsimp [N]; omega)⟩) (by
      intro r hr hrn
      refine ⟨N % r, Nat.mod_lt _ hr.pos, fun p h hh => ?_⟩
      have hm := hmem p h
      have hd : r ∣ N-p := (show Nat.ModEq r p N from hh).dvd'
      exact Nat.not_prime_of_dvd_of_lt hd hr.one_lt
        (by have := Finset.mem_range.mp hm.1; dsimp [N]; omega) hm.2.2.2)
    exact (Nat.notMem_of_lt_sInf (s := {x | CongruencePermits n x})
      (Finset.mem_range.mp (hmem m hmu).1)) hm
  exact ⟨N, he, hhalf, (hp q hqs).1, hpr q hqs, by change A.card + 1 = n; omega⟩

def pool (q : ℕ) : Finset ℕ := (Finset.range (q+1)).filter (fun p => Nat.Prime p ∧ p % 2 = 1)

def permitsSmall (n q : ℕ) : Prop :=
  ∃ s ∈ (pool q).powersetCard n, q ∈ s ∧
    ∀ r ∈ Finset.range (n+1), Nat.Prime r →
      ∃ b ∈ Finset.range r, ∀ p ∈ s, p % r ≠ b

instance (n q : ℕ) : Decidable (permitsSmall n q) := by
  unfold permitsSmall
  infer_instance

lemma permitsSmall_iff (n q : ℕ) : permitsSmall n q ↔ CongruencePermits n q := by
  simp only [permitsSmall, CongruencePermits, Finset.mem_powersetCard, Finset.mem_range]
  constructor
  · rintro ⟨s, ⟨hsub, hc⟩, hq, hr⟩
    exact ⟨s, hc, hq, fun p hp => by
      have hh := Finset.mem_filter.mp (hsub hp)
      exact ⟨hh.2.1, Nat.odd_iff.mpr hh.2.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp hh.1)⟩,
      fun r hp hl => hr r (Nat.lt_succ_of_le hl) hp⟩
  · rintro ⟨s, hc, hq, hs, hr⟩
    exact ⟨s, ⟨fun p hp => by
      obtain ⟨hpr, ho, hl⟩ := hs p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl), hpr, Nat.odd_iff.mp ho⟩,
      hc⟩, hq, fun r hl hp => hr r hp (Nat.lt_succ_iff.mp hl)⟩

lemma identify (n q : ℕ) (hp : permitsSmall n q)
    (hn : ∀ x ∈ Finset.range q, ¬ permitsSmall n x) : a398545 n = q := by
  have hq : CongruencePermits n q := (permitsSmall_iff _ _).mp hp
  have hle : a398545 n ≤ q := Nat.sInf_le (s := {x | CongruencePermits n x}) hq
  apply le_antisymm hle
  by_contra! hc
  exact hn _ (Finset.mem_range.mpr hc) ((permitsSmall_iff _ _).mpr
    (Nat.sInf_mem (s := {x | CongruencePermits n x}) ⟨q, hq⟩))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma q10 : a398545 10 = 43 := identify _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma q11 : a398545 11 = 47 := identify _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma q12 : a398545 12 = 53 := identify _ _ (by decide +kernel) (by decide +kernel)

def gbQuick (m : ℕ) : Bool := if m ≤ 10000 then decide (Nat.Prime m) else (m.gcd (Nat.factorial 10000) == 1)

lemma gbQuick_of_prime {m : ℕ} (hp : Nat.Prime m) : gbQuick m = true := by
  by_cases h : m ≤ 10000
  · simp [gbQuick, h, hp]
  · have hc := hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))
    have he : m.gcd (Nat.factorial 10000) = 1 := hc
    simp [gbQuick, h, he]

def gbFails (f : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], _ => false
  | p::ps, k => if f p then gbFails f ps k else
      match k with
      | 0 => true
      | j+1 => gbFails f ps j

lemma gbFails_false (f : ℕ → Bool) (ps : List ℕ) (k : ℕ)
    (h : ps.length - (ps.filter f).length ≤ k) : gbFails f ps k = false := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    cases hp : f p with
    | true =>
      simp [gbFails, hp]
      apply ih
      simpa [hp] using h
    | false =>
      have hle : (ps.filter f).length ≤ ps.length := List.length_filter_le _ _
      simp [hp] at h
      cases k with
      | zero => omega
      | succ k =>
        simp [gbFails, hp]
        exact ih _ (by omega)

def gbLeaf (n q N : ℕ) (ps : List ℕ) : Bool :=
  !(gbQuick (N-q)) || gbFails (fun p => gbQuick (N-p)) ps (ps.length-n)

def gbWheel (B n q : ℕ) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | rs, a, m, ps =>
    if B < a || ps.length < n || !(ps.contains q) then true else
    match rs with
    | [] => (List.range (B/m+1)).all (fun k => gbLeaf n q (a+m*k) ps)
    | r::rs => (List.range r).all (fun j =>
        let b := a+m*j
        gbWheel B n q rs b (m*r) (ps.filter (fun p => b%r != p%r)))

def gbPool (q : ℕ) : List ℕ := (List.range (q+1)).filter (fun p => decide (Nat.Prime p ∧ p % 2 = 1))

lemma gb_card_le {s : Finset ℕ} {ps : List ℕ} (h : ∀ p ∈ s, p ∈ ps) : s.card ≤ ps.length :=
  (Finset.card_le_card (show s ⊆ ps.toFinset from fun p hp => List.mem_toFinset.mpr (h p hp))).trans
    (List.toFinset_card_le ps)

lemma gbLeaf_false {n q N : ℕ} {ps : List ℕ} {s : Finset ℕ}
    (hcard : s.card = n) (hq : q ∈ s)
    (hs : ∀ p ∈ s, p ∈ ps ∧ p ≤ q ∧ Nat.Prime (N-p)) : gbLeaf n q N ps = false := by
  have hp (p) (hm : p ∈ s) : gbQuick (N-p) = true := gbQuick_of_prime (hs p hm).2.2
  have hh := gb_card_le (s := s) (ps := ps.filter (fun p => gbQuick (N-p)))
    (fun p hm => List.mem_filter.mpr ⟨(hs p hm).1, hp p hm⟩)
  rw [hcard] at hh
  simp [gbLeaf, hp q hq, gbFails_false _ _ _ (by omega :
    ps.length - (ps.filter (fun p => gbQuick (N-p))).length ≤ ps.length - n)]

lemma gbWheel_false {B n q N : ℕ} {s : Finset ℕ} (rs : List ℕ)
    (hN : N ≤ B) (hlarge : q+17 < N)
    (hr : ∀ r ∈ rs, 1 < r ∧ r ≤ 17) (hcard : s.card = n) (hq : q ∈ s)
    (a m k : ℕ) (ps : List ℕ) (hm : 0 < m) (hrep : N = a+m*k)
    (hs : ∀ p ∈ s, p ∈ ps ∧ p ≤ q ∧ Nat.Prime (N-p)) : gbWheel B n q rs a m ps = false := by
  induction rs generalizing a m k ps with
  | nil =>
    have hna : ¬ B < a := by omega
    have hnc : ¬ ps.length < n := by
      have := gb_card_le (fun p hp => (hs p hp).1)
      omega
    simp [gbWheel, hna, hnc, (hs q hq).1]
    refine ⟨k, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le hm).mpr (show k*m ≤ B by rw [Nat.mul_comm]; omega)
    · rw [← hrep, gbLeaf_false hcard hq hs]
  | cons r rs ih =>
    have hna : ¬ B < a := by omega
    have hnc : ¬ ps.length < n := by
      have := gb_card_le (fun p hp => (hs p hp).1)
      omega
    simp [gbWheel, hna, hnc, (hs q hq).1]
    obtain ⟨hr1, hrL⟩ := hr r (by simp)
    have hr0 : 0 < r := by omega
    let b := a+m*(k%r)
    have hrep' : N = b+(m*r)*(k/r) := by
      rw [hrep]
      dsimp [b]
      have hh := congrArg (fun x => a+m*x) (Nat.mod_add_div k r)
      rw [← hh]
      ring
    refine ⟨k%r, Nat.mod_lt _ hr0, ?_⟩
    change gbWheel B n q rs b (m*r) (ps.filter (fun p => b%r != p%r)) = false
    have he : Nat.ModEq r b N := by
      rw [hrep']
      exact Nat.modEq_of_dvd' (Nat.le_add_right _ _) (by
        rw [Nat.add_sub_cancel_left]
        exact ⟨m*(k/r), by ring⟩)
    have hs' (p) (hp : p ∈ s) : p ∈ ps.filter (fun p => b%r != p%r) ∧ p ≤ q ∧ Nat.Prime (N-p) := by
      obtain ⟨hps, hle, hpr⟩ := hs p hp
      refine ⟨List.mem_filter.mpr ⟨hps, ?_⟩, hle, hpr⟩
      simp only [bne_iff_ne]
      intro hc
      have hd : r ∣ N-p := ((show Nat.ModEq r p b from hc.symm).trans he).dvd'
      exact Nat.not_prime_of_dvd_of_lt hd hr1 (by omega) hpr
    exact ih (fun j hj => hr j (List.mem_cons_of_mem _ hj)) b (m*r) (k/r) _
      (Nat.mul_pos hm hr0) hrep' hs'

def gbSmall (n q N : ℕ) : Prop :=
  Even N ∧ q ≤ N / 2 ∧ Nat.Prime q ∧ Nat.Prime (N-q) ∧
    ((Finset.range q).filter
      (fun p => p ≤ N / 2 ∧ Nat.Prime p ∧ Nat.Prime (N - p))).card + 1 = n

instance (n q N : ℕ) : Decidable (gbSmall n q N) := by unfold gbSmall; infer_instance

lemma gb_witness {n q N : ℕ} (hN : 4 < N) (h : gbSmall n q N) :
    ∃ s : Finset ℕ, s.card = n ∧ q ∈ s ∧
      ∀ p ∈ s, p ∈ gbPool q ∧ p ≤ q ∧ Nat.Prime (N-p) := by
  classical
  obtain ⟨he, _, hq, hpr, hcard⟩ := h
  let A := (Finset.range q).filter (fun p => p ≤ N / 2 ∧ Nat.Prime p ∧ Nat.Prime (N - p))
  have hA : q ∉ A := by simp [A]
  refine ⟨insert q A, ?_, Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem hA]
    exact hcard
  · intro p hp
    have haux : Nat.Prime p ∧ p ≤ q ∧ Nat.Prime (N-p) := by
      rcases Finset.mem_insert.mp hp with rfl | hm
      · exact ⟨hq, le_rfl, hpr⟩
      · have hh := Finset.mem_filter.mp hm
        exact ⟨hh.2.2.1, (Finset.mem_range.mp hh.1).le, hh.2.2.2⟩
    refine ⟨?_, haux.2⟩
    simp [gbPool, Nat.lt_succ_of_le haux.2.1, haux.1,
      Nat.odd_iff.mp (odd_goldbach he haux.1 haux.2.2 hN)]

lemma gbBound {n q N : ℕ} (hq : q ≤ 53) (heq : a398545 n = q) (hN : N ≤ 10^8)
    (hs : ∀ M ∈ Finset.range 101, ¬ gbSmall n q M)
    (hw : gbWheel (10^8) n q [3,5,7,11,13,17] 0 2 (gbPool q) = true) : ¬ Attains n N := by
  intro h
  have h' : gbSmall n q N := by simpa only [Attains, gbSmall, heq] using h
  by_cases hl : N < 101
  · exact hs N (Finset.mem_range.mpr hl) h'
  obtain ⟨s, hc, hqs, hss⟩ := gb_witness (by omega : 4 < N) h'
  obtain ⟨k, hk⟩ := h'.1
  have hw' := gbWheel_false [3,5,7,11,13,17] hN (by omega : q+17 < N)
    (by simp <;> decide) hc hqs 0 2 k (gbPool q) (by decide) (by omega) hss
  rw [hw] at hw'
  contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gb10 {N : ℕ} (hN : N ≤ 10^8) : ¬ Attains 10 N :=
  gbBound (by decide) q10 hN (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gb11 {N : ℕ} (hN : N ≤ 10^8) : ¬ Attains 11 N :=
  gbBound (by decide) q11 hN (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gb12 {N : ℕ} (hN : N ≤ 10^8) : ¬ Attains 12 N :=
  gbBound (by decide) q12 hN (by decide +kernel) (by decide +kernel)

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a399300.main := by
  constructor
  · intro n hn N hN
    rcases hn with rfl | rfl | rfl
    · exact OMA.gb10 hN
    · exact OMA.gb11 hN
    · exact OMA.gb12 hN
  · classical
    intro hl n hn
    let h := OMA.attain_from_HL hl hn
    exact ⟨h, Nat.find_spec h, fun _ hN => Nat.find_min' h hN⟩
