import OMAReductions.R_oeis_a362631_R1

-- Reduction oeis-a362631.R1.H1.R2 of step oeis-a362631.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a362631_R1_H1_R2

-- The indexed greedy rule, injectivity and escape below are from @JohnnyHBomb, PR #261973.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/837055d8e83bbcb61f0967ffdab3e9c39956aae1/reductions/oeis-a362631.R1.H1.R1.lean#L16-L135
open OMA.S_oeis_a362631

lemma young (i : ℕ) (hi : i ≤ 3) : a i = i := by simp [a, hi]

lemma head_step (k : ℕ) : a (k+4) = next (terms k) := by
  simp [a, show ¬ k+4 ≤ 3 by omega, show k+4-3 = k+1 by omega, terms]

lemma history (k : ℕ) :
    (∃ l, terms k = a (k+3) :: a (k+2) :: l) ∧
    ∀ v, v ∈ terms k ↔ ∃ i, 0 < i ∧ i ≤ k+3 ∧ a i = v := by
  induction k with
  | zero =>
    constructor
    · exact ⟨[1], by rw [young 3 le_rfl, young 2 (by decide)]; rfl⟩
    · intro v
      constructor
      · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl)
        · exact ⟨3, by decide, by decide, young 3 le_rfl⟩
        · exact ⟨2, by decide, by decide, young 2 (by decide)⟩
        · exact ⟨1, by decide, by decide, young 1 (by decide)⟩
      · rintro ⟨i, hi, hi', rfl⟩
        rw [young i hi']
        simp [terms]
        omega
  | succ k ih =>
    have recEq : terms (k+1) = a (k+4) :: terms k := by rw [head_step]; rfl
    constructor
    · obtain ⟨l, hl⟩ := ih.1
      exact ⟨a (k+2) :: l, by rw [recEq, hl]⟩
    · intro v
      rw [recEq, List.mem_cons, ih.2]
      constructor
      · rintro (rfl | ⟨i,h,t,hv⟩)
        · exact ⟨k+4, by omega, le_rfl, rfl⟩
        · exact ⟨i,h,by omega,hv⟩
      · rintro ⟨i,h,t,rfl⟩
        by_cases hi : i = k+4
        · exact Or.inl (by rw [hi])
        · exact Or.inr ⟨i,h,by omega,rfl⟩

/-- An indexed specification of a greedy turn, including the fallback d = 1. -/
lemma rule (i : ℕ) (hi : 4 ≤ i) :
    0 < a i ∧ (∀ j, 0 < j → j < i → a j ≠ a i) ∧
    ∃ d : ℕ, 0 < d ∧ (d = 1 ∨ d.Prime ∧ d ∣ a (i-2) ∧ ¬ d ∣ a (i-1)) ∧
      (∀ p : ℕ, p.Prime → a (i-2) ≠ 0 → p ∣ a (i-2) → (¬ p ∣ a (i-1)) → p ≤ d) ∧
      d ∣ a i ∧ ∀ v : ℕ, 0 < v → d ∣ v → v < a i → ∃ j, 0 < j ∧ j < i ∧ a j = v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨⟨l, hl⟩, mem⟩ := history k
  let S := (a (k+2)).primeFactors.filter (fun p => ¬ p ∣ a (k+3))
  let d := if h : S.Nonempty then S.max' h else 1
  have hspec : d = 1 ∨ d.Prime ∧ d ∣ a (k+2) ∧ ¬ d ∣ a (k+3) := by
    by_cases h : S.Nonempty
    · have hmem : d ∈ S := by simp only [d, dif_pos h]; exact Finset.max'_mem _ h
      obtain ⟨hfac, hh⟩ := Finset.mem_filter.mp hmem
      exact Or.inr ⟨(Nat.mem_primeFactors.mp hfac).1, (Nat.mem_primeFactors.mp hfac).2.1, hh⟩
    · exact Or.inl (by simp [d,h])
  have hd : 0 < d := hspec.elim (fun e => by omega) (fun r => r.1.pos)
  let U := {v : ℕ | 0 < v ∧ v ∉ terms k ∧ d ∣ v}
  have he : a (k+4) = sInf U := by
    rw [head_step]
    unfold U
    rw [hl]
    by_cases h : (a (k+2)).primeFactors.filter (fun p => ¬ p ∣ a (k+3)) |>.Nonempty <;>
      simp [next,d,S,h]
  have hne : U.Nonempty := by
    let w := (terms k).toFinset.sup id
    have hw : w < d * (w+1) := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hd)
    refine ⟨d*(w+1), by omega, ?_, dvd_mul_right _ _⟩
    intro hm
    exact hw.not_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr hm))
  have ok : a (k+4) ∈ U := he.symm ▸ Nat.sInf_mem hne
  obtain ⟨hpos, hnew, hdiv⟩ := ok
  refine ⟨hpos, fun j hj hj' hjv => hnew ((mem _).mpr ⟨j,hj,by omega,hjv⟩),
    d,hd,hspec,?_,hdiv,?_⟩
  · intro p hp hz hy hx
    have hm : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hy,hz⟩,hx⟩
    have hs : S.Nonempty := ⟨p,hm⟩
    rw [show d = S.max' hs by simp [d, hs]]
    exact Finset.le_max' _ _ hm
  · intro v hv hvd hlt
    have hv' : v ∈ terms k := by
      by_contra h
      have hc : a (k+4) ≤ v := he.trans_le (Nat.sInf_le (s := U) ⟨hv,h,hvd⟩)
      omega
    obtain ⟨j,hj,hj',hjv⟩ := (mem v).mp hv'
    exact ⟨j,hj,by omega,hjv⟩

lemma positive {j : ℕ} (hj : 0 < j) : 0 < a j := by
  by_cases h : j ≤ 3
  · rwa [young j h]
  · exact (rule j (by omega)).1

lemma distinct {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (he : a i = a j) : i = j := by
  have aux (s t : ℕ) (hs : 0 < s) (hlt : s < t) : a s ≠ a t := by
    by_cases h : t ≤ 3
    · rw [young t h, young s (by omega)]
      omega
    · exact (rule t (by omega)).2.1 s hs hlt
  rcases lt_trichotomy i j with h|h|h
  · exact (aux _ _ hi h he).elim
  · exact h
  · exact (aux _ _ hj h he.symm).elim

lemma escape (B : ℕ) : ∃ N, ∀ j : ℕ, N < j → B < a j := by
  induction B with
  | zero => exact ⟨0, fun _ hj => positive hj⟩
  | succ B ih =>
    obtain ⟨n, h⟩ := ih
    by_cases ex : ∃ i : ℕ, 0 < i ∧ a i = B+1
    · obtain ⟨i,hi,he⟩ := ex
      refine ⟨max i n, fun j hj => ?_⟩
      have := h j (by omega)
      have hn : a j ≠ B+1 := fun e => (show i ≠ j by omega)
        (distinct hi (by omega) (he.trans e.symm))
      omega
    · refine ⟨n, fun j hj => ?_⟩
      have := h j hj
      have hn : a j ≠ B+1 := fun e => ex ⟨j,by omega,e⟩
      omega

/-- A fixed smoothness bound is attained arbitrarily late. -/
def H1 : Prop := ∃ B : ℕ, ∀ N : ℕ, ∃ i > N, ∀ p : ℕ, p.Prime → p ∣ a i → p ≤ B

/-- For fixed p < q, on a full grid of mixed powers a rigid window cannot
persist. The last condition tests whether both q's are carried across. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ x y : ℕ, 0 < x → 0 < y → ∃ i > 0, a i = p^x * q^y) →
    ∀ N : ℕ, ∃ i > N, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a i = p^x * q^y ∧
      ¬ (p ∣ a (i-2) ∧ ¬ p ∣ a (i-1) ∧ ¬ p ∣ a (i+1) ∧ p ∣ a (i+2) ∧
         q ∣ a (i+1) ∧ (q ∣ a (i-2) → q ∣ a (i-1)))

/-- For downward propagation we only need q = 2. Allow p to vary among all
large primes. One failure across the entire family suffices per cutoff. -/
def H3 : Prop := ∀ B : ℕ,
    (∀ p : ℕ, p.Prime → B < p → ∀ x y : ℕ, 0 < x → 0 < y → ∃ i > 0, a i = p^x * 2^y) →
    ∀ N : ℕ, ∃ p i x y : ℕ, p.Prime ∧ B < p ∧ N < i ∧ 0 < x ∧ 0 < y ∧ a i = p^x * 2^y ∧
      ¬ (p ∣ a (i-2) ∧ ¬ p ∣ a (i-1) ∧ ¬ p ∣ a (i+1) ∧ p ∣ a (i+2))

/-- A recurrent choice is enough to fill a whole column. A bounded prime
factor set on a subsequence gives one such column by finite pigeonhole. -/
lemma first_column (h : H1) :
    ∃ p : ℕ, p.Prime ∧ ∀ m : ℕ, 0 < m → p ∣ m → ∃ i > 0, a i = m := by
  classical
  obtain ⟨B,hB⟩ := h
  by_contra missing
  have holes : ∀ p : ℕ, ∃ m : ℕ, (0 < m ∧ p ∣ m ∧ ¬ ∃ i > 0, a i = m) ∨ ¬ p.Prime := by
    intro p
    by_cases hp : p.Prime
    · by_contra bad
      exact missing ⟨p,hp,fun m hm hd => by
        by_contra hno
        exact bad ⟨m,.inl ⟨hm,hd,hno⟩⟩⟩
    · exact ⟨0,.inr hp⟩
  choose f hf using holes
  let M := (Finset.range (B+3)).sup f
  obtain ⟨N,hN⟩ := escape M
  obtain ⟨i,hi,hs⟩ := hB (N+3)
  obtain ⟨d,_,hd,_,hdv,hmin⟩ := (rule i (by omega)).2.2
  have force (p : ℕ) (hp : p.Prime) (hb : p < B+3) (hdp : d ∣ p) : False := by
    obtain ⟨hpos,hdiv,hn⟩ := (hf p).resolve_right (not_not.mpr hp)
    have hle : f p ≤ M := Finset.le_sup (f := f) (Finset.mem_range.mpr hb)
    obtain ⟨j,hj,_,he⟩ := hmin _ hpos (hdp.trans hdiv) (hle.trans_lt (hN i (by omega)))
    exact hn ⟨j,hj,he⟩
  rcases hd with rfl | ⟨hp,_,_⟩
  · exact force 2 Nat.prime_two (by omega) (one_dvd _)
  · exact force d hp (by have := hs d hp hdv; omega) (dvd_refl _)

/-- The cutoff is independent of p and the two exponents. If a multiple of
q is missing, both turns touching the mixed term must choose p. -/
theorem forced_window {q m : ℕ} (hq : q.Prime) (hm : 0 < m) (hqm : q ∣ m)
    (miss : ¬ ∃ j > 0, a j = m) :
    ∃ N : ℕ, ∀ i > N, ∀ p x y : ℕ, p.Prime → 0 < y → a i = p^x * q^y →
      p ∣ a (i-2) ∧ ¬ p ∣ a (i-1) ∧ ¬ p ∣ a (i+1) ∧ p ∣ a (i+2) ∧
      (p < q → q ∣ a (i+1) ∧ (q ∣ a (i-2) → q ∣ a (i-1))) := by
  obtain ⟨N,hN⟩ := escape m
  refine ⟨N+3, ?_⟩
  intro i hi p x y hp hy he
  have key (j : ℕ) (hj : i ≤ j) (d : ℕ) (hd : d.Prime) (hdv : d ∣ a i)
      (hmin : ∀ v : ℕ, 0 < v → d ∣ v → v < a j → ∃ k, 0 < k ∧ k < j ∧ a k = v) : d = p := by
    rw [he] at hdv
    rcases hd.dvd_mul.mp hdv with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hd hp).mp (hd.dvd_of_dvd_pow h)
    obtain ⟨k,hk,_,hk'⟩ := hmin _ hm ((hd.dvd_of_dvd_pow h).trans hqm) (hN _ (by omega))
    exact (miss ⟨k,hk,hk'⟩).elim
  have noFree (j : ℕ) (hj : i ≤ j) (d : ℕ)
      (hmin : ∀ v : ℕ, 0 < v → d ∣ v → v < a j → ∃ k, 0 < k ∧ k < j ∧ a k = v) : d ≠ 1 := by
    rintro rfl
    obtain ⟨k,hk,_,hk'⟩ := hmin _ hm (one_dvd _) (hN _ (by omega))
    exact miss ⟨k,hk,hk'⟩
  obtain ⟨d,_,hd,hmax,hdv,hmin⟩ := (rule i (by omega)).2.2
  obtain ⟨hd',hl,hl'⟩ := hd.resolve_left (noFree i le_rfl d hmin)
  have de := key i le_rfl d hd' hdv hmin
  subst d
  obtain ⟨e,_,he',hmax',hev,hmin'⟩ := (rule (i+2) (by omega)).2.2
  obtain ⟨he'',hr,hr'⟩ := he'.resolve_left (noFree _ (by omega) e hmin')
  rw [show i+2-2 = i by omega] at hr hmax'
  rw [show i+2-1 = i+1 by omega] at hr' hmax'
  have ee := key (i+2) (by omega) e he'' hr hmin'
  subst e
  refine ⟨hl,hl',hr',hev,fun hlt => ⟨?_,?_⟩⟩
  · by_contra hno
    have hdq : q ∣ a i := he.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self q hy.ne') _
    exact hlt.not_ge (hmax' q hq (positive (by omega)).ne' hdq hno)
  · intro hdq
    by_contra hno
    exact hlt.not_ge (hmax q hq (positive (by omega)).ne' hdq hno)

lemma grid {p q : ℕ} (hq : q.Prime)
    (full : ∀ m : ℕ, 0 < m → p ∣ m → ∃ i > 0, a i = m) (hp : p.Prime)
    (x y : ℕ) (hx : 0 < x) (_hy : 0 < y) : ∃ i > 0, a i = p^x * q^y :=
  full _ (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
    (dvd_mul_of_dvd_left (dvd_pow_self p hx.ne') _)

lemma upward (h2 : H2) {s : ℕ} (hs : s.Prime)
    (full : ∀ m : ℕ, 0 < m → s ∣ m → ∃ i > 0, a i = m)
    (p : ℕ) (hp : p.Prime) (hsp : s < p) (v : ℕ) (hv : 0 < v) (hd : p ∣ v) :
    ∃ i > 0, a i = v := by
  by_contra miss
  obtain ⟨N,hN⟩ := forced_window hp hv hd miss
  obtain ⟨i,hi,x,y,_,hy,he,fail⟩ := h2 s p hs hp hsp (grid hp full hs) N
  obtain ⟨h,k,l,t,u⟩ := hN i hi s x y hs hy he
  exact fail ⟨h,k,l,t,u hsp⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a362631_R1.H1 := by
  intro h1 h2 h3 m hm
  by_cases one : m = 1
  · exact ⟨1,by decide,(young 1 (by decide)).trans one.symm⟩
  obtain ⟨s,hs,full⟩ := first_column h1
  have even (v : ℕ) (hv : 0 < v) (hd : 2 ∣ v) : ∃ i > 0, a i = v := by
    by_contra miss
    obtain ⟨N,hN⟩ := forced_window Nat.prime_two hv hd miss
    obtain ⟨p,i,x,y,hp,_,hi,_,hy,he,fail⟩ := h3 s
      (fun p hp hsp => grid Nat.prime_two (upward h2 hs full p hp hsp) hp) N
    obtain ⟨h,k,l,t,_⟩ := hN i hi p x y hp hy he
    exact fail ⟨h,k,l,t⟩
  have hq := Nat.minFac_prime one
  rcases hq.two_le.eq_or_lt with h | h
  · exact even m hm (h.symm ▸ Nat.minFac_dvd m)
  · exact upward h2 Nat.prime_two even _ hq h m hm (Nat.minFac_dvd m)

end OMA.R_oeis_a362631_R1_H1_R2
