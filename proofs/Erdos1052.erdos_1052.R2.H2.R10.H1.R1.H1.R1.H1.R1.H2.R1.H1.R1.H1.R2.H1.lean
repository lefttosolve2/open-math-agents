import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  classical
  intro a P _ _ _ _ good balance
  let N := 2^a+1
  let R := fun q r : ℕ => r.Prime ∧ r ∉ ({2,3,139} : Finset ℕ) ∧ r ∣ q+1
  have info (p : ℕ) (h : p ∈ P) :
      p.Prime ∧ p ∉ ({2,3,139} : Finset ℕ) ∧ 5 ≤ p := by
    obtain ⟨hp, hn⟩ := good p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
    refine ⟨hp, by tauto, ?_⟩
    have := hp.two_le
    by_contra! hh
    interval_cases p <;> norm_num at *
  have absorb (p : ℕ) (hp : p.Prime) (hn : p ∉ ({2,3,139} : Finset ℕ))
      (hd : p ∣ N*2^21*(∏ q ∈ P, (q+1))) : p ∈ P := by
    change p ∣ (2^a+1)*2^21*_ at hd
    rw [balance] at hd
    rcases hp.dvd_mul.mp hd with hc | hs
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rw [show (1565001 : ℕ) = 3^4*139^2 by decide] at hc
      simp only [hp.dvd_mul] at hc
      rcases hc with (h | h | h)
      · have := (Nat.dvd_prime Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
        have := hp.ne_one
        tauto
      · have := (Nat.dvd_prime Nat.prime_three).1 (hp.dvd_of_dvd_pow h)
        have := hp.ne_one
        tauto
      · have := (Nat.dvd_prime (by norm_num : Nat.Prime 139)).1 (hp.dvd_of_dvd_pow h)
        have := hp.ne_one
        tauto
    · obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finsetProd_iff _).1 hs
      have := (Nat.dvd_prime (good q hq).1).1 h
      rcases this with h | h
      · exact (hp.ne_one h).elim
      · exact h ▸ hq
  let rec trace (p : ℕ) (hm : p ∈ P) :
      p ≤ N ∧ ∃ t, t.Prime ∧ t ∉ ({2,3,139} : Finset ℕ) ∧ t ∣ N ∧
        Relation.ReflTransGen R t p := by
    obtain ⟨hp,hn,hl⟩ := info p hm
    by_cases root : p ∣ N
    · exact ⟨Nat.le_of_dvd (by exact Nat.zero_lt_succ _) root,p,hp,hn,root,.refl⟩
    have hd : p ∣ 2^(a+1)*1565001*(∏ q ∈ P, q) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _
    rw [← balance] at hd
    rcases hp.dvd_mul.mp hd with fixed | hs
    · rcases hp.dvd_mul.mp fixed with h | h
      · exact (root h).elim
      · have := (Nat.dvd_prime Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
        have := hp.ne_one
        omega
    · obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).1 hs
      have hlt : p < q := by
        have hle := Nat.le_of_dvd (by omega : 0 < q+1) hdq
        have hodd := (info q hq).1.odd_of_ne_two (by have := (info q hq).2.2; omega)
        have hodd' := hp.odd_of_ne_two (by omega)
        obtain ⟨k,hk⟩ := hodd
        obtain ⟨j,hj⟩ := hodd'
        by_contra! h
        have eq : p = q := by omega
        rw [← eq] at hdq
        have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 hdq
        exact hp.ne_one (Nat.dvd_one.mp this)
      obtain ⟨hle,t,ht,he,hd,hr⟩ := trace q hq
      exact ⟨by omega,t,ht,he,hd,hr.tail (show R q p from ⟨hp,hn,hdq⟩)⟩
  termination_by P.sup id + 1 - p
  decreasing_by
    have hb : q ≤ P.sup id := Finset.le_sup (f := id) hq
    omega
  dsimp only
  ext p
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hm
    obtain ⟨hb,hr⟩ := trace p hm
    exact ⟨⟨(info p hm).2.2,hb⟩,hr⟩
  · rintro ⟨bounds,t,ht,hn,hd,hr⟩
    clear bounds
    change Relation.ReflTransGen R t p at hr
    induction hr with
    | refl => exact absorb t ht hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
    | @tail q r _ step ih =>
      obtain ⟨hr,he,hdiv⟩ := step
      exact absorb r hr he (dvd_mul_of_dvd_right
        (dvd_trans hdiv (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) ih)) _)
