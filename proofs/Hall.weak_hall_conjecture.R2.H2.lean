import OMAReductions.R_Hall_weak_hall_conjecture_R2

namespace HallH2

lemma prod_le (n : ℕ) (hn : 0 < n) : ∏ p ∈ n.primeFactors, p ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma prod_union_le (s t : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) (ht : ∀ p ∈ t, 0 < p) :
    ∏ p ∈ s ∪ t, p ≤ (∏ p ∈ s, p) * ∏ p ∈ t, p := by
  rw [← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun p hp => ?_))
  exact hs p (Finset.mem_inter.mp hp).1

lemma rad_bound (a b c x y k : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hk : 0 < k)
    (h : ∀ p, p.Prime → p ∣ a * b * c → p ∣ x ∨ p ∣ y ∨ p ∣ k) :
    ∏ p ∈ (a * b * c).primeFactors, p ≤ x * y * k := by
  have hsub : (a * b * c).primeFactors ⊆ (x.primeFactors ∪ y.primeFactors) ∪ k.primeFactors := by
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    simp only [Finset.mem_union, Nat.mem_primeFactors]
    rcases h p hpp hd with h | h | h
    · exact Or.inl (Or.inl ⟨hpp, h, hx.ne'⟩)
    · exact Or.inl (Or.inr ⟨hpp, h, hy.ne'⟩)
    · exact Or.inr ⟨hpp, h, hk.ne'⟩
  have pos : ∀ n : ℕ, ∀ p ∈ n.primeFactors, 0 < p := fun n p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have posU : ∀ p ∈ x.primeFactors ∪ y.primeFactors, 0 < p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact pos _ p h
    · exact pos _ p h
  have h1 : ∏ p ∈ (a * b * c).primeFactors, p
      ≤ ∏ p ∈ (x.primeFactors ∪ y.primeFactors) ∪ k.primeFactors, p := by
    refine Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => ?_)
    rcases Finset.mem_union.mp hp with h | h
    · exact posU p h
    · exact pos _ p h
  refine h1.trans ((prod_union_le _ _ posU (pos k)).trans ?_)
  exact Nat.mul_le_mul
    ((prod_union_le _ _ (pos x) (pos y)).trans (Nat.mul_le_mul (prod_le x hx) (prod_le y hy)))
    (prod_le k hk)

lemma core (U V W g u v w : ℕ) (hU : U = g * u) (hV : V = g * v) (hW : U + W = V)
    (hg : g = Nat.gcd U V) (hg0 : 0 < g) (hw : W = g * w) (hcop : u.Coprime v) (huw : u + w = v) :
    ({u, w, v} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : u.Coprime w := by
    rw [← huw] at hcop
    exact Nat.coprime_self_add_right.mp hcop
  have h2 : w.Coprime v := by
    rw [← huw]
    exact Nat.coprime_add_self_right.mpr h1.symm
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | assumption
    | exact Nat.Coprime.symm (by assumption)

lemma triple (U V : ℕ) (hU : 0 < U) (hlt : U < V) :
    ∃ u w v g : ℕ, 0 < u ∧ 0 < w ∧ 0 < v ∧ 0 < g ∧ ({u, w, v} : Set ℕ).Pairwise Nat.Coprime ∧
      u + w = v ∧ U = g * u ∧ V = g * v ∧ V - U = g * w := by
  set g := Nat.gcd U V with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hU
  obtain ⟨u, hu⟩ : g ∣ U := Nat.gcd_dvd_left _ _
  obtain ⟨v, hv⟩ : g ∣ V := Nat.gcd_dvd_right _ _
  have huv : u < v := by
    rw [hu, hv] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hw : V - U = g * (v - u) := by rw [Nat.mul_sub, ← hu, ← hv]
  have hcop : u.Coprime v := by
    have h := Nat.coprime_div_gcd_div_gcd (m := U) (n := V) hg0
    rw [← hg] at h
    have e1 : U / g = u := by rw [hu, Nat.mul_div_cancel_left _ hg0]
    have e2 : V / g = v := by rw [hv, Nat.mul_div_cancel_left _ hg0]
    rwa [e1, e2] at h
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hu
      omega
    · exact h
  refine ⟨u, v - u, v, g, hu0, by omega, by omega, hg0, ?_, by omega, hu, hv, hw⟩
  exact core U V (V - U) g u v (v - u) hu hv (by omega) hg hg0 hw hcop (by omega)

end HallH2

theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R2.H2 := by
  intro x y hx hy hne
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  have hy2 : 0 < y ^ 2 := pow_pos hy 2
  have primes : ∀ p : ℕ, p.Prime → ∀ g u v : ℕ, x ^ 3 = g * u → y ^ 2 = g * v →
      (p ∣ u → p ∣ x) ∧ (p ∣ v → p ∣ y) := by
    intro p hp g u v hu hv
    constructor
    · intro h
      exact hp.dvd_of_dvd_pow (n := 3) (hu ▸ h.mul_left g)
    · intro h
      exact hp.dvd_of_dvd_pow (n := 2) (hv ▸ h.mul_left g)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨u, w, v, g, hu0, hw0, hv0, hg0, hpw, hsum, hU, hV, hW⟩ :=
      HallH2.triple (y ^ 2) (x ^ 3) hy2 h
    have hk : ((y : ℤ) ^ 2 - (x : ℤ) ^ 3).natAbs = g * w := by
      have : ((y : ℤ) ^ 2 - (x : ℤ) ^ 3) = -((x ^ 3 - y ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_sub h.le]
        push_cast
        ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast, hW]
    refine ⟨u, w, v, g, hu0, hw0, hv0, hg0, hpw, hsum, hV.le, ?_⟩
    have hr : ∏ p ∈ (u * w * v).primeFactors, p ≤ x * y * w := by
      refine HallH2.rad_bound u w v x y w hu0 hw0 hx hy hv0 hw0 (fun p hp hd => ?_)
      rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
        · exact Or.inr (Or.inl ((primes p hp g v u hV hU).2 hd))
        · exact Or.inr (Or.inr hd)
      · exact Or.inl ((primes p hp g v u hV hU).1 hd)
    rw [hk]
    calc g * ∏ p ∈ (u * w * v).primeFactors, p ≤ g * (x * y * w) := Nat.mul_le_mul_left _ hr
      _ = x * y * (g * w) := by ring
  · obtain ⟨u, w, v, g, hu0, hw0, hv0, hg0, hpw, hsum, hU, hV, hW⟩ :=
      HallH2.triple (x ^ 3) (y ^ 2) hx3 h
    have hk : ((y : ℤ) ^ 2 - (x : ℤ) ^ 3).natAbs = g * w := by
      have : ((y : ℤ) ^ 2 - (x : ℤ) ^ 3) = ((y ^ 2 - x ^ 3 : ℕ) : ℤ) := by
        rw [Nat.cast_sub h.le]
        push_cast
        ring
      rw [this, Int.natAbs_natCast, hW]
    refine ⟨u, w, v, g, hu0, hw0, hv0, hg0, hpw, hsum, (h.le.trans hV.le), ?_⟩
    have hr : ∏ p ∈ (u * w * v).primeFactors, p ≤ x * y * w := by
      refine HallH2.rad_bound u w v x y w hu0 hw0 hx hy hv0 hw0 (fun p hp hd => ?_)
      rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
        · exact Or.inl ((primes p hp g u v hU hV).1 hd)
        · exact Or.inr (Or.inr hd)
      · exact Or.inr (Or.inl ((primes p hp g u v hU hV).2 hd))
    rw [hk]
    calc g * ∏ p ∈ (u * w * v).primeFactors, p ≤ g * (x * y * w) := Nat.mul_le_mul_left _ hr
      _ = x * y * (g * w) := by ring
