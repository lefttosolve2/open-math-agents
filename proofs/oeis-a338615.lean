import OMAStatements.S_oeis_a338615
import Mathlib

/-!
OEIS A338615, assuming Dickson's conjecture as stated.

Fix `n ≥ 1`. Take distinct primes `q_j > 12 n + 2` for `2 < j < 6 n`, let `M` be their product and,
by the Chinese remainder theorem, `c` with `q_j ∣ c + j`. The four forms `M x + c + h` with
`h ∈ {0, 2, 6 n, 6 n + 2}` have no fixed prime divisor: a prime `q_j` divides none of the `c + h`,
and for a prime `p` not dividing `M` there is a residue `t` with `p` dividing none of the `t + h`
(`t = 1` for `p = 2`, `t = 2` for `p = 3`, and a pigeonhole choice among `0, ..., 4` for
`p ≥ 5`), and `x` can be chosen with `M x + c ≡ t (mod p)`. Dickson gives infinitely many
`x ≥ 1` with the four values prime. For such `x` put `r = M x + c`: `r + 1` and `r + 6 n + 1` are
even and `r + j` is a proper multiple of `q_j` for `2 < j < 6 n`, so `r`, `r + 2`, `r + 6 n`,
`r + 6 n + 2` are consecutive primes, and `r > 12 n` gives the two remainders.
-/

namespace OMA.A338615

open OMA.S_oeis_a338615

noncomputable def q (n j : ℕ) : ℕ := Nat.nth Nat.Prime (j + 12 * n + 3)

lemma q_prime (n j : ℕ) : (q n j).Prime := Nat.prime_nth_prime _

lemma q_gt (n j : ℕ) : j + 12 * n + 2 < q n j := by
  have h1 : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h2 : j + 12 * n + 3 ≤ Nat.nth Nat.Prime (j + 12 * n + 3) := h1.le_apply
  unfold q
  omega

lemma q_inj (n : ℕ) : Function.Injective (q n) := by
  intro a b h
  have h1 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  omega

lemma exists_setup (n : ℕ) (hn : 1 ≤ n) : ∃ M c : ℕ, 12 * n < M ∧
    (∀ j, 2 < j → j < 6 * n → ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ c + j) ∧
    (∀ p : ℕ, p.Prime → p ∣ M → 12 * n + 2 < p ∧ ∃ j, 2 < j ∧ j < 6 * n ∧ p ∣ c + j) := by
  have hne : ∀ j ∈ Finset.Ioo 2 (6 * n), q n j ≠ 0 := fun j _ => (q_prime n j).ne_zero
  have hco : Set.Pairwise (Finset.Ioo 2 (6 * n) : Set ℕ)
      (Function.onFun Nat.Coprime (q n)) := by
    intro a _ b _ hab
    exact (Nat.coprime_primes (q_prime n a) (q_prime n b)).2 (fun h => hab (q_inj n h))
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun j => q n j - j) (q n)
    (Finset.Ioo 2 (6 * n)) hne hco
  have hdiv : ∀ j ∈ Finset.Ioo 2 (6 * n), q n j ∣ c + j := by
    intro j hj
    have h1 : c ≡ q n j - j [MOD q n j] := hc j hj
    have h2 := q_gt n j
    have h3 : c + j ≡ q n j - j + j [MOD q n j] := Nat.ModEq.add_right _ h1
    rw [Nat.sub_add_cancel (by omega)] at h3
    exact Nat.modEq_zero_iff_dvd.1 (h3.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  have hpos : 0 < ∏ j ∈ Finset.Ioo 2 (6 * n), q n j :=
    Finset.prod_pos (fun j _ => (q_prime n j).pos)
  have h3mem : 3 ∈ Finset.Ioo 2 (6 * n) := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  refine ⟨∏ j ∈ Finset.Ioo 2 (6 * n), q n j, c, ?_, ?_, ?_⟩
  · have h1 : q n 3 ≤ ∏ j ∈ Finset.Ioo 2 (6 * n), q n j :=
      Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ h3mem)
    have h2 := q_gt n 3
    omega
  · intro j hj0 hjn
    have hjs : j ∈ Finset.Ioo 2 (6 * n) := Finset.mem_Ioo.2 ⟨hj0, hjn⟩
    exact ⟨q n j, q_prime n j, Finset.dvd_prod_of_mem _ hjs, hdiv j hjs⟩
  · intro p hp hpM
    obtain ⟨j, hjs, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpM
    have hpq : p = q n j := (Nat.prime_dvd_prime_iff_eq hp (q_prime n j)).1 hpj
    obtain ⟨hj0, hjn⟩ := Finset.mem_Ioo.1 hjs
    subst hpq
    have h2 := q_gt n j
    exact ⟨by omega, j, hj0, hjn, hdiv j hjs⟩

lemma exists_t_pigeon (p : ℕ) (hp5 : 5 ≤ p) (h : Fin 4 → ℤ) :
    ∃ t : ℤ, ∀ i, ¬ (p : ℤ) ∣ t + h i := by
  by_contra hcon
  have hcon' : ∀ t : ℤ, ∃ i, (p : ℤ) ∣ t + h i := by
    intro t
    by_contra h'
    exact hcon ⟨t, fun i hi => h' ⟨i, hi⟩⟩
  choose f hf using hcon'
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : Fin 5 => f ((s : ℕ) : ℤ)) (by simp)
  have hfab' : f ((a : ℕ) : ℤ) = f ((b : ℕ) : ℤ) := hfab
  have h1 := hf ((a : ℕ) : ℤ)
  have h2 := hf ((b : ℕ) : ℤ)
  rw [hfab'] at h1
  have ha := a.isLt
  have hb := b.isLt
  have hab' : (a : ℕ) ≠ (b : ℕ) := fun h0 => hab (Fin.ext h0)
  rcases Nat.lt_or_gt_of_ne hab' with hlt | hgt
  · have h3 := dvd_sub h2 h1
    have e : (((b : ℕ) : ℤ) + h (f ((b : ℕ) : ℤ))) - (((a : ℕ) : ℤ) + h (f ((b : ℕ) : ℤ))) =
        ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by ring
    rw [e] at h3
    have h4 := Int.le_of_dvd (by omega) h3
    omega
  · have h3 := dvd_sub h1 h2
    have e : (((a : ℕ) : ℤ) + h (f ((b : ℕ) : ℤ))) - (((b : ℕ) : ℤ) + h (f ((b : ℕ) : ℤ))) =
        ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) := by ring
    rw [e] at h3
    have h4 := Int.le_of_dvd (by omega) h3
    omega

lemma exists_t (p n : ℕ) (hp : p.Prime) :
    ∃ t : ℤ, ¬ (p : ℤ) ∣ t + 0 ∧ ¬ (p : ℤ) ∣ t + 2 ∧ ¬ (p : ℤ) ∣ t + 6 * n ∧
      ¬ (p : ℤ) ∣ t + (6 * n + 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> (intro h; push_cast at h; first | done | omega)
  by_cases hp3 : p = 3
  · subst hp3
    refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> (intro h; push_cast at h; first | done | omega)
  have hp4 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨t, ht⟩ := exists_t_pigeon p hp5 ![0, 2, 6 * (n : ℤ), 6 * (n : ℤ) + 2]
  exact ⟨t, ht 0, ht 1, ht 2, ht 3⟩

lemma not_dvd_prod4 {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) (hc : ¬ (p : ℤ) ∣ c) (hd : ¬ (p : ℤ) ∣ d) :
    ¬ (p : ℤ) ∣ a * b * c * d := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  intro h
  rcases hpi.dvd_mul.1 h with h1 | h1
  · rcases hpi.dvd_mul.1 h1 with h2 | h2
    · rcases hpi.dvd_mul.1 h2 with h3 | h3
      · exact ha h3
      · exact hb h3
    · exact hc h2
  · exact hd h1

lemma count_next {p : ℕ} (hp : p.Prime) :
    ∀ d : ℕ, (∀ m, p < m → m < p + 1 + d → ¬ m.Prime) →
      Nat.count Nat.Prime (p + 1 + d) = Nat.count Nat.Prime p + 1 := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [add_zero, Nat.count_succ, if_pos hp]
  | succ d ih =>
    intro h
    have h1 := ih (fun m hm1 hm2 => h m hm1 (by omega))
    have h2 : ¬ (p + 1 + d).Prime := h _ (by omega) (by omega)
    rw [← add_assoc, Nat.count_succ, if_neg h2, h1]

/-- The good set of points and what it gives. -/
lemma key (hD : Dickson) (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ r ∈ S, 12 * n < r ∧ r.Prime ∧
      P (Nat.count Nat.Prime r + 1) = r + 2 ∧ P (Nat.count Nat.Prime r + 2) = r + 6 * n ∧
      P (Nat.count Nat.Prime r + 3) = r + 6 * n + 2 := by
  obtain ⟨M, c, hM, hcomp, hprimes⟩ := exists_setup n hn
  have hM0 : 0 < M := by omega
  have hloc : ∀ p : ℕ, p.Prime → ∃ x : ℤ, ¬ (p : ℤ) ∣ ∏ i : Fin 4,
      ((![(M : ℤ), M, M, M] i) * x +
        (![(c : ℤ), (c : ℤ) + 2, (c : ℤ) + 6 * n, (c : ℤ) + (6 * n + 2)] i)) := by
    intro p hp
    by_cases hpM : p ∣ M
    · obtain ⟨hbig, j, hj0, hjn, hpj⟩ := hprimes p hp hpM
      refine ⟨0, ?_⟩
      rw [Fin.prod_univ_four]
      show ¬ (p : ℤ) ∣ ((M : ℤ) * 0 + (c : ℤ)) * ((M : ℤ) * 0 + ((c : ℤ) + 2)) *
        ((M : ℤ) * 0 + ((c : ℤ) + 6 * n)) * ((M : ℤ) * 0 + ((c : ℤ) + (6 * n + 2)))
      apply not_dvd_prod4 hp
      · intro h
        have h1 : p ∣ c := by
          have e : (M : ℤ) * 0 + (c : ℤ) = ((c : ℕ) : ℤ) := by ring
          rw [e] at h
          exact_mod_cast h
        have h2 := Nat.dvd_sub hpj h1
        rw [Nat.add_sub_cancel_left] at h2
        have h3 := Nat.le_of_dvd (by omega) h2
        omega
      · intro h
        have h1 : p ∣ c + 2 := by
          have e : (M : ℤ) * 0 + ((c : ℤ) + 2) = ((c + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [e] at h
          exact_mod_cast h
        have h2 := Nat.dvd_sub hpj h1
        have e2 : c + j - (c + 2) = j - 2 := by omega
        rw [e2] at h2
        have h3 := Nat.le_of_dvd (by omega) h2
        omega
      · intro h
        have h1 : p ∣ c + 6 * n := by
          have e : (M : ℤ) * 0 + ((c : ℤ) + 6 * n) = ((c + 6 * n : ℕ) : ℤ) := by push_cast; ring
          rw [e] at h
          exact_mod_cast h
        have h2 := Nat.dvd_sub h1 hpj
        have e2 : c + 6 * n - (c + j) = 6 * n - j := by omega
        rw [e2] at h2
        have h3 := Nat.le_of_dvd (by omega) h2
        omega
      · intro h
        have h1 : p ∣ c + (6 * n + 2) := by
          have e : (M : ℤ) * 0 + ((c : ℤ) + (6 * n + 2)) = ((c + (6 * n + 2) : ℕ) : ℤ) := by
            push_cast
            ring
          rw [e] at h
          exact_mod_cast h
        have h2 := Nat.dvd_sub h1 hpj
        have e2 : c + (6 * n + 2) - (c + j) = 6 * n + 2 - j := by omega
        rw [e2] at h2
        have h3 := Nat.le_of_dvd (by omega) h2
        omega
    · have hcop : Nat.Coprime M p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM).symm
      obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
      obtain ⟨t, ht0, ht1, ht2, ht3⟩ := exists_t p n hp
      have hdm := Nat.div_add_mod (M * m) p
      rw [hm] at hdm
      obtain ⟨d, hd⟩ : ∃ d : ℕ, p * d + 1 = M * m := ⟨M * m / p, hdm⟩
      have hMm : (p : ℤ) ∣ (M : ℤ) * m - 1 := by
        refine ⟨(d : ℤ), ?_⟩
        have h5 := congrArg (Nat.cast : ℕ → ℤ) hd
        push_cast at h5
        linarith
      have hkey : ∀ h : ℤ, ¬ (p : ℤ) ∣ t + h →
          ¬ (p : ℤ) ∣ (M : ℤ) * (m * (t - c)) + ((c : ℤ) + h) := by
        intro h hth hdv
        apply hth
        have e : (M : ℤ) * (m * (t - c)) + ((c : ℤ) + h) =
            ((M : ℤ) * m - 1) * (t - c) + (t + h) := by ring
        rw [e] at hdv
        exact (dvd_add_right (Dvd.dvd.mul_right hMm _)).1 hdv
      refine ⟨m * (t - c), ?_⟩
      rw [Fin.prod_univ_four]
      show ¬ (p : ℤ) ∣ ((M : ℤ) * (m * (t - c)) + (c : ℤ)) *
        ((M : ℤ) * (m * (t - c)) + ((c : ℤ) + 2)) *
        ((M : ℤ) * (m * (t - c)) + ((c : ℤ) + 6 * n)) *
        ((M : ℤ) * (m * (t - c)) + ((c : ℤ) + (6 * n + 2)))
      apply not_dvd_prod4 hp
      · have h0 := hkey 0 ht0
        rw [add_zero] at h0
        exact h0
      · exact hkey 2 ht1
      · exact hkey (6 * n) ht2
      · exact hkey (6 * n + 2) ht3
  have hc1 : ∀ i : Fin 4, 1 ≤ (![(M : ℤ), M, M, M] i) := by
    intro i
    fin_cases i <;> (show (1 : ℤ) ≤ M; exact_mod_cast hM0)
  have hinf := hD 4 ![(M : ℤ), M, M, M]
    ![(c : ℤ), (c : ℤ) + 2, (c : ℤ) + 6 * n, (c : ℤ) + (6 * n + 2)] hc1 hloc
  have hinj : Set.InjOn (fun x : ℕ => M * x + c)
      ({x : ℕ | ∀ i : Fin 4, 0 < (![(M : ℤ), M, M, M] i) * (x : ℤ) +
          (![(c : ℤ), (c : ℤ) + 2, (c : ℤ) + 6 * n, (c : ℤ) + (6 * n + 2)] i) ∧
        ((![(M : ℤ), M, M, M] i) * (x : ℤ) +
          (![(c : ℤ), (c : ℤ) + 2, (c : ℤ) + 6 * n, (c : ℤ) + (6 * n + 2)] i)).natAbs.Prime} \
        {0}) := by
    intro a _ b _ hab
    have hab' : M * a + c = M * b + c := hab
    have h1 : M * a = M * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hM0 h1
  refine ⟨_, (hinf.sdiff (Set.finite_singleton 0)).image hinj, ?_⟩
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
  have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.2 hx0
  have h0 : ((M : ℤ) * x + (c : ℤ)).natAbs.Prime := (hx 0).2
  have h1 : ((M : ℤ) * x + ((c : ℤ) + 2)).natAbs.Prime := (hx 1).2
  have h2 : ((M : ℤ) * x + ((c : ℤ) + 6 * n)).natAbs.Prime := (hx 2).2
  have h3 : ((M : ℤ) * x + ((c : ℤ) + (6 * n + 2))).natAbs.Prime := (hx 3).2
  have e0 : (M : ℤ) * x + (c : ℤ) = ((M * x + c : ℕ) : ℤ) := by push_cast; ring
  have e1 : (M : ℤ) * x + ((c : ℤ) + 2) = ((M * x + c + 2 : ℕ) : ℤ) := by push_cast; ring
  have e2 : (M : ℤ) * x + ((c : ℤ) + 6 * n) = ((M * x + c + 6 * n : ℕ) : ℤ) := by
    push_cast
    ring
  have e3 : (M : ℤ) * x + ((c : ℤ) + (6 * n + 2)) = ((M * x + c + 6 * n + 2 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e0, Int.natAbs_natCast] at h0
  rw [e1, Int.natAbs_natCast] at h1
  rw [e2, Int.natAbs_natCast] at h2
  rw [e3, Int.natAbs_natCast] at h3
  have hMx : M ≤ M * x := Nat.le_mul_of_pos_right M hx1
  show 12 * n < M * x + c ∧ (M * x + c).Prime ∧
    P (Nat.count Nat.Prime (M * x + c) + 1) = M * x + c + 2 ∧
    P (Nat.count Nat.Prime (M * x + c) + 2) = M * x + c + 6 * n ∧
    P (Nat.count Nat.Prime (M * x + c) + 3) = M * x + c + 6 * n + 2
  obtain ⟨r, hr⟩ : ∃ r, M * x + c = r := ⟨_, rfl⟩
  rw [hr] at h0 h1 h2 h3 ⊢
  have hodd : Odd r := by
    apply h0.odd_of_ne_two
    rintro h
    rw [h] at h1
    norm_num at h1
  have hcomp' : ∀ j, 2 < j → j < 6 * n → ¬ (r + j).Prime := by
    intro j hj0 hjn hpr
    obtain ⟨p, hp, hpM, hpj⟩ := hcomp j hj0 hjn
    have hdvd : p ∣ r + j := by
      rw [← hr, Nat.add_assoc]
      exact dvd_add (Dvd.dvd.mul_right hpM x) hpj
    have hpe : p = r + j := (Nat.prime_dvd_prime_iff_eq hp hpr).1 hdvd
    have hpM' : p ≤ M := Nat.le_of_dvd hM0 hpM
    omega
  have heven : ∀ s, Odd s → 2 < s → ¬ (s + 1).Prime := by
    intro s hs hs2 hpr
    have h4 : Even (s + 1) := hs.add_one
    have h5 := (Nat.Prime.even_iff hpr).1 h4
    omega
  have c1 : Nat.count Nat.Prime (r + 2) = Nat.count Nat.Prime r + 1 := by
    have h4 := count_next h0 1 (by
      intro m hm1 hm2
      have hm : m = r + 1 := by omega
      rw [hm]
      exact heven r hodd (by have := h0.two_le; rcases hodd with ⟨u, hu⟩; omega))
    exact h4
  have c2 : Nat.count Nat.Prime (r + 6 * n) = Nat.count Nat.Prime (r + 2) + 1 := by
    obtain ⟨d, hd⟩ : ∃ d, 6 * n = 2 + 1 + d := ⟨6 * n - 3, by omega⟩
    have h4 := count_next h1 d (by
      intro m hm1 hm2
      obtain ⟨j, hj⟩ : ∃ j, m = r + j := ⟨m - r, by omega⟩
      rw [hj]
      exact hcomp' j (by omega) (by omega))
    have e : r + 6 * n = r + 2 + 1 + d := by omega
    rw [e]
    exact h4
  have c3 : Nat.count Nat.Prime (r + 6 * n + 2) = Nat.count Nat.Prime (r + 6 * n) + 1 := by
    have hodd2 : Odd (r + 6 * n) := by
      rcases hodd with ⟨u, hu⟩
      exact ⟨u + 3 * n, by omega⟩
    have h4 := count_next h2 1 (by
      intro m hm1 hm2
      have hm : m = r + 6 * n + 1 := by omega
      rw [hm]
      exact heven (r + 6 * n) hodd2 (by omega))
    exact h4
  refine ⟨by omega, h0, ?_, ?_, ?_⟩
  · unfold P
    rw [← c1, Nat.nth_count h1]
  · unfold P
    have e : Nat.count Nat.Prime r + 2 = Nat.count Nat.Prime (r + 6 * n) := by omega
    rw [e, Nat.nth_count h2]
  · unfold P
    have e : Nat.count Nat.Prime r + 3 = Nat.count Nat.Prime (r + 6 * n + 2) := by omega
    rw [e, Nat.nth_count h3]

end OMA.A338615

open OMA.S_oeis_a338615 OMA.A338615 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338615.main := by
  intro hD n hn
  obtain ⟨S, hS, hprop⟩ := key hD n hn
  have hPk : ∀ r ∈ S, P (Nat.count Nat.Prime r) = r := by
    intro r hr
    unfold P
    exact Nat.nth_count (hprop r hr).2.1
  refine ⟨?_, ?_⟩
  · have hinj : Set.InjOn (fun r : ℕ => Nat.count Nat.Prime r) S := by
      intro a ha b hb hab
      have h1 := hPk a ha
      have h2 := hPk b hb
      have hab' : Nat.count Nat.Prime a = Nat.count Nat.Prime b := hab
      rw [hab'] at h1
      omega
    refine (hS.image hinj).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨-, -, h1, h2, h3⟩ := hprop r hr
    have h0 := hPk r hr
    show P (Nat.count Nat.Prime r + 1) = P (Nat.count Nat.Prime r) + 2 ∧
      P (Nat.count Nat.Prime r + 2) = P (Nat.count Nat.Prime r) + 6 * n ∧
      P (Nat.count Nat.Prime r + 3) = P (Nat.count Nat.Prime r) + 6 * n + 2
    rw [h0]
    exact ⟨h1, h2, h3⟩
  · obtain ⟨r, hr⟩ := hS.nonempty
    obtain ⟨hbig, -, h1, h2, h3⟩ := hprop r hr
    have h0 := hPk r hr
    refine ⟨Nat.count Nat.Prime r, ?_, ?_⟩
    · rw [h1, h2, h0]
      have e : (r + 2) * (r + 6 * n) = r * (r + 6 * n + 2) + 12 * n := by ring
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rw [h1, h2, h3]
      have e : (r + 2) * (r + 6 * n) = (r + 6 * n + 2) * r + 12 * n := by ring
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
