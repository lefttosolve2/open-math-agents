import OMAReductions.R_oeis_a260577_R1

namespace OMA.DivisorMajority
open OMA.S_oeis_a260577

private instance (n : ℕ) : Decidable (P n) := by unfold P; infer_instance

/-- Initial values also tabulated by Peter J. C. Moses (OEIS A260577). -/
private def terms : List ℕ :=
  [4,15,16,20,21,24,27,28,30,32,33,36,39,42,45,48,52,54,55,56,57,63,64,66,68]

private def term (i : ℕ) : ℕ := terms[i]?.getD 0

private theorem ranks : ∀ i : Fin 25, P (term i) ∧ Nat.count P (term i) = i.val := by
  decide +kernel

private theorem nth_prefix {i : ℕ} (hi : i < 25) : Nat.nth P i = term i := by
  obtain ⟨hp,rank⟩ := ranks ⟨i,hi⟩
  have h := Nat.nth_count hp
  simpa only [rank] using h

private theorem majority : ∀ x : Fin 26, 6 ≤ x.val →
    x.val ≤ 2 * ((Finset.range x.val).filter fun i => 3 ∣ term i).card := by
  decide +kernel

/-- In every prefix of lengths six through twenty-five, at least half the
entries are divisible by three. -/
theorem finite_majority : OMA.R_oeis_a260577_R1.H1 := by
  intro x hx h25
  have eq : ((Finset.range x).filter fun i => 3 ∣ Nat.nth P i) =
      ((Finset.range x).filter fun i => 3 ∣ term i) := by
    apply Finset.filter_congr
    intro i hi
    rw [nth_prefix (lt_of_lt_of_le (Finset.mem_range.mp hi) h25)]
  rw [eq]
  exact majority ⟨x,by omega⟩ hx

end OMA.DivisorMajority

namespace OMA.DivisorMajority
open OMA.S_oeis_a260577

private theorem d_prime {p : ℕ} (hp : p.Prime) : d p = 2 := by
  simp [d,hp.divisors,hp.ne_one.symm]

private theorem four_divisors {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    4 ≤ d (a*b) := by
  have ax : a < a*b := by nlinarith
  have bx : b < a*b := by nlinarith
  have cx : 1 < a*b := by omega
  have h : ({1,a,b,a*b} : Finset ℕ) ⊆ (a*b).divisors := by
    intro n hn
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> simp
  have card : ({1,a,b,a*b} : Finset ℕ).card = 4 := by
    simp [hab,ne_of_lt ha,ne_of_lt hb,ne_of_lt cx,ne_of_lt ax,ne_of_lt bx]
  exact card ▸ Finset.card_le_card h

/-- A composite number with fewer than four divisors is the square of a prime. -/
private theorem small_composite {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) (hd : d n < 4) :
    ∃ r, r.Prime ∧ n = r*r := by
  let r := n.minFac
  have pr : r.Prime := Nat.minFac_prime (by omega)
  have lt : r < n := (Nat.not_prime_iff_minFac_lt hn).mp hc
  obtain ⟨s,fac⟩ := Nat.minFac_dvd n
  change n = r*s at fac
  have hs : 1 < s := by by_contra! le; interval_cases s <;> simp_all
  have er : r=s := by
    by_contra ne
    exact (not_lt_of_ge (four_divisors pr.one_lt hs ne)) (fac ▸ hd)
  exact ⟨r,pr,by simpa only [← er] using fac⟩

private theorem two_primes_factors {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (ha : 1 < a) (ab : a < b) (h : a*b=p*q) : a=p ∧ b=q := by
  have div : p ∣ a*b := h ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp div with ⟨c,ac⟩ | ⟨c,bc⟩
  · have h' : c*b=q := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h,ac]; ring)
    have db : b ∣ q := h' ▸ dvd_mul_left b c
    have eq := (hq.eq_one_or_self_of_dvd b db).resolve_left (by omega)
    subst b
    exact ⟨Nat.eq_of_mul_eq_mul_right hq.pos h,rfl⟩
  · have h' : a*c=q := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h,bc]; ring)
    have da : a ∣ q := h' ▸ dvd_mul_right a c
    have eq := (hq.eq_one_or_self_of_dvd a da).resolve_left (by omega)
    subst a
    have ep : b = p := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [Nat.mul_comm] using h)
    omega

/-- Among products of two distinct primes, the only member for which adding
four gives a composite is 21, where it gives 25. -/
theorem semiprime_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q) :
    P (p*q) ↔ (p*q+4).Prime ∨ (p=3 ∧ q=7) := by
  have dd : d (p*q)=4 := by
    change (p*q).divisors.card = 4
    rw [(Nat.coprime_primes hp hq).mpr (by omega) |>.card_divisors_mul]
    change d p * d q = 4
    rw [d_prime hp,d_prime hq]
  change (0 < p*q ∧ d (p*q + d (p*q)) < d (p*q)) ↔ _
  rw [dd]
  constructor
  · rintro ⟨_,hd⟩
    by_cases prime : (p*q+4).Prime
    · exact Or.inl prime
    obtain ⟨r,hr,sq⟩ := small_composite (by omega) prime hd
    have p2 := hp.two_le
    have q2 := hq.two_le
    have r4 : 4 ≤ r := by
      by_contra! h
      interval_cases r <;> nlinarith
    have diff : (r-2)*(r+2) = p*q := by
      have e : r-2+2=r := by omega
      nlinarith only [sq, congrArg (fun v : ℕ => v*(r+2)) e]
    obtain ⟨left,right⟩ := two_primes_factors hp hq pq (by omega) (by omega) diff
    have cover : 3 ∣ p ∨ 3 ∣ r ∨ 3 ∣ q := by omega
    have toThree {s : ℕ} (pr : s.Prime) (div : 3∣s) : s=3 :=
      ((pr.eq_one_or_self_of_dvd 3 div).resolve_left (by decide)).symm
    rcases cover with a | b | c
    · have eq := toThree hp a
      exact Or.inr ⟨eq,by omega⟩
    · have := toThree hr b
      omega
    · have := toThree hq c
      omega
  · rintro (prime | ⟨rfl,rfl⟩)
    · exact ⟨Nat.mul_pos hp.pos hq.pos,by rw [d_prime prime]; decide⟩
    · decide +kernel

end OMA.DivisorMajority

theorem OMA.solution : OMA.R_oeis_a260577_R1.H1 := OMA.DivisorMajority.finite_majority
