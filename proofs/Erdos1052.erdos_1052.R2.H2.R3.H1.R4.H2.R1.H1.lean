import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R1.H1 := by
  classical
  intro c n S f hc hS hd
  let T := S.filter (fun q => ∃ p ∈ S,
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ c ∧ q * r ∣ f p) ∧
    ¬ ∃ r ∈ S, r ≠ q ∧ q * r ∣ f p)
  change T.card ≤ c
  have spec (q : T) := Finset.mem_filter.mp q.property
  choose p hp rdata using fun q : T => (spec q).2
  choose r hr using fun q : T => (rdata q).1
  have qdvd (q : T) : q.val ∣ f (p q) :=
    (dvd_mul_right _ _).trans (hr q).2.2.2
  have inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hval : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    have hcop := (Nat.coprime_primes (hS _ (spec i).1).1 (hS _ (spec j).1).1).2 hval
    apply (rdata i).2
    exact ⟨j.val, (spec j).1, Ne.symm hval,
      hcop.mul_dvd_of_dvd_of_dvd (qdvd i) (hij ▸ qdvd j)⟩
  have hsub : Finset.univ.image p ⊆ S := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp q
  have hdprod : (∏ q, r q) ∣ ∏ x ∈ S, f x := by
    apply dvd_trans (Finset.prod_dvd_prod_of_dvd r (fun q => f (p q)) (fun q _ =>
      (dvd_mul_left (r q) q.val).trans (hr q).2.2.2))
    rw [← Finset.prod_image inj.injOn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hcop : (∏ q, r q).Coprime (2 ^ n * ∏ x ∈ S, x) := by
    apply Nat.Coprime.prod_left
    intro q _
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes (hr q).1 Nat.prime_two).2 (hr q).2.1).pow_right n
    · apply Nat.Coprime.prod_right
      intro x hx
      apply (Nat.coprime_primes (hr q).1 (hS x hx).1).2
      intro heq
      exact (hS x hx).2 (heq ▸ (hr q).2.2.1)
  have hrc : (∏ q, r q) ∣ c := hcop.dvd_of_dvd_mul_left (by
    simpa only [mul_right_comm] using hdprod.trans hd)
  have hpow : 2 ^ T.card ≤ ∏ q, r q := by
    simpa using Finset.prod_le_prod' (s := (Finset.univ : Finset T))
      (f := fun _ => 2) (g := r) (fun q _ => (hr q).1.two_le)
  exact (Nat.lt_two_pow_self.le.trans hpow).trans (Nat.le_of_dvd hc hrc)
