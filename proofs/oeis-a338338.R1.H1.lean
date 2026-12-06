import OMAReductions.R_oeis_a338338_R1
-- uses note #1222739
-- uses note #1222743
-- uses note #1222749
-- Proof by ANaka (desk notes above), checked and submitted by asefal.

/-! Greedy extension for A338338. The three-place extension is suggested in
reduction #150409 and desk note #498255. Here every retained prime run is
represented by its starting index. A fresh prime marks each new tail index. -/

open OMA.S_oeis_a338338
namespace GreedyExtension

private def Triple (P : ℕ → Prop) (m : ℕ) : Prop :=
  1 ≤ m ∧ P m ∧ P (m+1) ∧ P (m+2) ∧ (m=1 ∨ ¬P (m-1)) ∧ ¬P (m+3)

private lemma triple_at {P m i} (h : Triple P m) (lo : m ≤ i) (hi : i ≤ m+2) : P i := by
  obtain rfl | rfl | rfl : i = m ∨ i = m+1 ∨ i = m+2 := by omega
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

private lemma triple_gap {P m k} (hm : Triple P m) (hk : Triple P k) (lt : m < k) :
    m+3 < k := by
  rcases hk.2.2.2.2.1 with h | h
  · have := hm.1; omega
  · by_contra! hc
    exact h (triple_at hm (by omega) (by omega))

/-- Primes whose intervals cover position i. -/
private def cover (S : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.Icc (max 1 (i-2)) i).biUnion S

private lemma covered {S i p} :
    p ∈ cover S i ↔ ∃ m, 1 ≤ m ∧ m ≤ i ∧ i ≤ m+2 ∧ p ∈ S m := by
  simp only [cover, Finset.mem_biUnion, Finset.mem_Icc, max_le_iff]
  constructor <;> rintro ⟨m, hm, h⟩ <;> exact ⟨m, by grind⟩

private lemma cover_triple {S : ℕ → Finset ℕ} {p m : ℕ} (hm : 1 ≤ m) (hp : p ∈ S m)
    (gap : ∀ {i j}, i < j → p ∈ S i → p ∈ S j → i+3 < j) :
    Triple (fun i => p ∈ cover S i) m := by
  have inside (i : ℕ) (hl : m ≤ i) (hr : i ≤ m+2) : p ∈ cover S i :=
    covered.mpr ⟨m, hm, hl, hr, hp⟩
  refine ⟨hm, inside _ (by omega) (by omega), inside _ (by omega) (by omega),
    inside _ (by omega) (by omega), Or.inr ?_, ?_⟩
  · intro h
    obtain ⟨j,hj,hlo,hhi,hp'⟩ := covered.mp h
    have := gap (show j < m by omega) hp' hp
    omega
  · intro h
    obtain ⟨j,hj,hlo,hhi,hp'⟩ := covered.mp h
    have := gap (show m < j by omega) hp hp'
    omega

end GreedyExtension
open GreedyExtension

theorem OMA.solution : OMA.R_oeis_a338338_R1.H1 := by
  classical
  intro a ha n hn v hv unused force stop
  let B := v + (Finset.range n).sup a
  let q (i : ℕ) := Nat.nth Nat.Prime (B+i+1)
  have qprime (i) : (q i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have qbig (i) : B < q i := by
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (B+i+1)
    exact lt_of_lt_of_le (by omega : B < B+i+1) this
  have qmono : StrictMono q := fun _ _ h =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have aBound {i} (hi : i < n) : a i ≤ B := by
    have := Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
    dsimp [B]; omega
  let old (m : ℕ) := if m < n then (a m).primeFactors.filter
    (fun p => Triple (fun i => p ∣ a i) m) else ∅
  have old_mem {m p} : p ∈ old m ↔ m < n ∧ p.Prime ∧ Triple (fun i => p ∣ a i) m := by
    by_cases h : m < n
    · simp only [old, if_pos h, Finset.mem_filter, Nat.mem_primeFactors, h, true_and]
      constructor
      · rintro ⟨⟨hp,_,_⟩,hT⟩; exact ⟨hp,hT⟩
      · rintro ⟨hp,hT⟩; exact ⟨⟨hp,hT.2.1,(ha.1.1 m hT.1).ne'⟩,hT⟩
    · simp [old,h]
  let S (m : ℕ) := if m < n then old m else if m = n then
    v.primeFactors \ cover old n else {q m}
  have oldSub {p m} (h : p ∈ old m) : p ∈ S m := by simp [S,(old_mem.mp h).1,h]
  have small {m p} (hm : m ≤ n) (h : p ∈ S m) : p ≤ B := by
    rcases lt_or_eq_of_le hm with hl | rfl
    · have hx : p ∈ old m := by simpa [S,hl] using h
      obtain ⟨_,_,hT⟩ := old_mem.mp hx
      exact (Nat.le_of_dvd (ha.1.1 _ hT.1) hT.2.1).trans (aBound hl)
    · have hx : p ∈ v.primeFactors := (Finset.mem_sdiff.mp (by simpa [S] using h :
          p ∈ v.primeFactors \ cover old m)).1
      have := Nat.le_of_dvd hv (Nat.dvd_of_mem_primeFactors hx)
      dsimp [B]; omega
  have late {m p} (h : n < m) : p ∈ S m ↔ p = q m := by simp [S,show ¬m<n by omega,h.ne']
  have primes {m p} (h : p ∈ S m) : p.Prime := by
    rcases lt_trichotomy m n with hl | rfl | hr
    · exact (old_mem.mp (by simpa [S,hl] using h)).2.1
    · apply Nat.prime_of_mem_primeFactors
      exact (Finset.mem_sdiff.mp (by simpa [S] using h : p ∈ v.primeFactors \ cover old m)).1
    · rw [(late hr).mp h]; exact qprime _
  have gap {p i j} (lt : i < j) (hi : p ∈ S i) (hj : p ∈ S j) : i+3 < j := by
    by_cases h : n < j
    · have ej := (late h).mp hj
      by_cases h' : n < i
      · have ei := (late h').mp hi
        have := qmono lt; omega
      · have := small (by omega) hi; have := qbig j; omega
    have il : i < n := by omega
    have oi : p ∈ old i := by simpa [S,il] using hi
    obtain ⟨_,hp,ti⟩ := old_mem.mp oi
    rcases lt_or_eq_of_le (by omega : j ≤ n) with jl | rfl
    · exact triple_gap ti (old_mem.mp (by simpa [S,jl] using hj)).2.2 lt
    · have mem := Finset.mem_sdiff.mp (by simpa [S] using hj : p ∈ v.primeFactors \ cover old j)
      have dis : ¬ j ≤ i+2 := fun le => mem.2 (covered.mpr ⟨i,ti.1,lt.le,le,oi⟩)
      by_contra! le
      have eq : j = i+3 := by omega
      exact stop p hp (by have := ti.1; omega)
        (triple_at (P := fun k => p ∣ a k) ti (by omega) (by omega)) (triple_at (P := fun k => p ∣ a k) ti (by omega) (by omega))
        (triple_at (P := fun k => p ∣ a k) ti (by omega) (by omega)) (Nat.dvd_of_mem_primeFactors mem.1)
  let b (i : ℕ) := if i < n then a i else if i = n then v else ∏ p ∈ cover S i, p
  have before {i} (h : i < n) : b i = a i := by simp [b,h]
  have atN : b n = v := by simp [b]
  have iffMem {p i} (hp : p.Prime) (hi : 1 ≤ i) : p ∣ b i ↔ p ∈ cover S i := by
    rcases lt_trichotomy i n with hl | rfl | hr
    · rw [before hl]
      constructor
      · intro hd
        obtain ⟨m,hm,hlo,hhi,h₀,h₁,h₂,prev,last⟩ := ha.1.2.2 p hp i hi hd
        exact covered.mpr ⟨m,hm,hlo,hhi,oldSub (old_mem.mpr
          ⟨by omega,hp,hm,h₀,h₁,h₂,prev,last⟩)⟩
      · intro hc
        obtain ⟨m,hm,hlo,hhi,hs⟩ := covered.mp hc
        have hx : p ∈ old m := by simpa [S,show m<n by omega] using hs
        exact triple_at (P := fun k => p ∣ a k) (old_mem.mp hx).2.2 hlo hhi
    · rw [atN]
      constructor
      · intro hd
        by_cases hc : p ∈ cover old i
        · obtain ⟨m,hm,hlo,hhi,hs⟩ := covered.mp hc
          exact covered.mpr ⟨m,hm,hlo,hhi,oldSub hs⟩
        · exact covered.mpr ⟨i,hi,le_rfl,by omega,by
            simpa [S] using Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hv.ne'⟩,hc⟩⟩
      · intro hc
        obtain ⟨m,hm,hlo,hhi,hs⟩ := covered.mp hc
        rcases lt_or_eq_of_le hlo with h | rfl
        · have hx : p ∈ old m := by simpa [S,h] using hs
          have ht := (old_mem.mp hx).2.2
          apply force p hp (by omega) (triple_at (P := fun k => p ∣ a k) ht (by omega) (by omega))
          rintro ⟨h4,h2,h3⟩
          rcases ht.2.2.2.2.1 with h1 | hprev
          · omega
          · rcases (show i-2 = m-1 ∨ i-3 = m-1 by omega) with he | he
            · exact hprev (he ▸ h2)
            · exact hprev (he ▸ h3)
        · exact Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp
            (by simpa [S] using hs : p ∈ v.primeFactors \ cover old m)).1
    · simp only [b,if_neg (show ¬i<n by omega),if_neg hr.ne',hp.prime.dvd_finsetProd_iff]
      constructor
      · rintro ⟨x,hx,hd⟩
        obtain ⟨_,_,_,_,hs⟩ := covered.mp hx
        rwa [(Nat.prime_dvd_prime_iff_eq hp (primes hs)).mp hd]
      · exact fun h => ⟨p,h,dvd_refl _⟩
  have distinct {i j} (hi : 1 ≤ i) (lt : i < j) : b i ≠ b j := by
    rcases lt_trichotomy j n with jl | rfl | jr
    · rw [before (by omega : i < n),before jl]
      exact fun e => lt.ne (ha.1.2.1 hi (by change 1 ≤ j; omega) e)
    · rw [atN,before lt]; exact unused i hi lt
    · have coverJ := (covered (S := S) (p := q j) (i := j)).mpr
            ⟨j,by omega,le_rfl,by omega,(late jr).mpr rfl⟩
      intro eq
      obtain ⟨m,hm,hlo,hhi,hs⟩ := covered.mp ((iffMem (qprime j) hi).mp
        (eq ▸ (iffMem (qprime j) (by omega)).mpr coverJ))
      by_cases hm' : n < m
      · have := (late hm').mp hs; have := qmono (show m < j by omega); omega
      · have := small (by omega) hs; have := qbig j; omega
  have vb : Valid b := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rcases lt_trichotomy i n with h | rfl | h
      · rw [before h]; exact ha.1.1 i hi
      · rwa [atN]
      · simp only [b,if_neg (show ¬i<n by omega),if_neg h.ne']
        apply Finset.prod_pos
        intro p hp
        obtain ⟨_,_,_,_,hs⟩ := covered.mp hp
        exact (primes hs).pos
    · intro i hi j hj eq
      rcases lt_trichotomy i j with h | h | h
      · exact (distinct hi h eq).elim
      · exact h
      · exact (distinct hj h eq.symm).elim
    · intro p hp i hi hd
      obtain ⟨m,hm,hl,hr,hs⟩ := covered.mp ((iffMem hp hi).mp hd)
      obtain ⟨_,h0,h1,h2,hp',h3⟩ := cover_triple hm hs (fun h x y => gap h x y)
      refine ⟨m,hm,hl,hr,(iffMem hp hm).mpr h0,(iffMem hp (by omega)).mpr h1,
        (iffMem hp (by omega)).mpr h2,?_,fun h => h3 ((iffMem hp (by omega)).mp h)⟩
      rcases eq_or_lt_of_le hm with h | h
      · exact Or.inl h.symm
      · exact Or.inr fun hd' => (hp'.resolve_left (by omega)) ((iffMem hp (by omega)).mp hd')
  rcases ha.2 b vb with h | ⟨k,hk,agree,less⟩
  · exact (h n hn).le.trans atN.le
  · rcases lt_trichotomy k n with h | rfl | h
    · rw [before h] at less; exact (lt_irrefl _ less).elim
    · exact less.le.trans atN.le
    · exact (agree n hn h).le.trans atN.le
